import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2563551 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874371) (lf 90119) (lf 90119)) (lf 58827831894059) (lf 5436432455) (lf 68727597867123)) (node (lf 3154255887) (lf 92487031301390908245950482) (lf 119311441649815) (lf 3277077)) (node (lf 118207768879239) (lf 94298575369917379513745432) (lf 14832738461) (lf 85771570872336)) (node (lf 123156108116112) (lf 11953940565911115726914) (lf 132506789159081) (lf 1335397))) (node (node (node (lf 10134610055) (lf 128657893703776) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 132505178579089) (lf 139104933028021)) (node (lf 114908697043081) (lf 3825639475) (lf 66526963769417) (lf 3244331)) (node (lf 119309428007061) (lf 32989308665882) (lf 123709890961617) (lf 138548129792016)) (node (lf 1876137) (lf 127008023060679) (lf 15772442795) (lf 11677491246))) (node (node (node (lf 1138699) (lf 16913309820) (lf 1138699) (lf 1138699)) (lf 26941189316623) (lf 14295916691) (lf 136905574121688)) (node (lf 14161191059) (lf 16443220149) (lf 123709622395033) (lf 3293509)) (node (lf 102814874558603) (lf 33539064504349) (lf 827491) (lf 133051108442136)) (node (lf 100617059377319) (lf 13490512009) (lf 139104127393965) (lf 12214640694))) (node (node (lf 7453250302387237781643) (lf 97318524526737) (lf 16443416787) (lf 139104597410012)) (node (lf 1677910035) (lf 828762948696850582) (lf 14094516378) (lf 3178857)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 128108608643271) (lf 133051376877596)) (node (lf 7046832169) (lf 1679437) (lf 1085497268139327664) (lf 133053390143546)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 5369315398) (lf 68727329415221)) (node (lf 122891) (lf 133602945179827) (lf 118211594469526) (lf 3178789)) (node (lf 819738705199775878) (lf 101717107875993) (lf 139103322218701) (lf 100065222246416)) (node (lf 417827) (lf 1745101) (lf 59930565173323) (lf 15704809578))) (node (node (node (lf 13355901063) (lf 138553498501216) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 132506252353681) (lf 9298276040562678857908)) (node (lf 7674638256168252850316) (lf 3825639445) (lf 136903762043093) (lf 3162419)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 123709555343520) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 126457260597382) (lf 68726792478797) (lf 15369355310))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 26391433494542) (lf 16309182611) (lf 136904768684216)) (node (lf 12013756563) (lf 31339772698647) (lf 8265118743802991411352) (lf 3342667)) (node (lf 12550627467) (lf 68723570860061) (lf 1876195) (lf 10940022812)) (node (lf 127005875364007) (lf 15638143177) (lf 1974507) (lf 16107618358))) (node (node (lf 112709673787531) (lf 132503030800529) (lf 14564368533) (lf 1139544861982818492)) (node (lf 47832447000599) (lf 35737953558581) (lf 68725987057741) (lf 3178861)) (node (lf 8117414155484147122316) (lf 1135011022027194524) (lf 15504007367) (lf 11678277678)) (node (lf 11342766217) (lf 6241787981) (lf 63228563054643) (lf 14362001472)))) (node (node (node (node (lf 89070240874630) (lf 128657222615126) (lf 89070240874630) (lf 89070240874630)) (lf 102816082649227) (lf 1712209) (lf 112434676543674628493180980)) (node (lf 3154239495) (lf 133603213631667) (lf 53332287348809) (lf 3309861)) (node (lf 396347555212083220) (lf 136901614182553) (lf 139103053652125) (lf 123154966773776)) (node (lf 1466531) (lf 1630279) (lf 59380809351210) (lf 16241680498))) (node (node (node (lf 110510650499207) (lf 15705350250) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 63227757764691) (lf 66528305946681)) (node (lf 1812111379) (lf 12416622771) (lf 123709622509721) (lf 3211577)) (node (lf 1946378259) (lf 103366643826842) (lf 106993846205060452603936802) (lf 10201096216)) (node (lf 56628540153895) (lf 7047028807) (lf 13429788191944442740780) (lf 133052584837166))) (node (node (node (lf 11476770955) (lf 136355146301546) (lf 11476770955) (lf 11476770955)) (lf 792729753094504590) (lf 6241820755) (lf 68727329366077)) (node (lf 46732801187861) (lf 30239925518358) (lf 9150593986187708924056) (lf 3342675)) (node (lf 414364153013288972) (lf 68723839311917) (lf 1892455) (lf 10469507100)) (node (lf 8486322021408760414342) (lf 1663051) (lf 1925295) (lf 12482773050))) (node (node (lf 112711552868493) (lf 63225610018867) (lf 1761367) (lf 3195139)) (node (lf 3691175943) (lf 66524816023607) (lf 12839492372788570325020) (lf 3285391)) (node (lf 213006) (lf 4362567728) (lf 66527500754985) (lf 12483584058)) (node (lf 15637881001) (lf 14027432139) (lf 63228495937586) (lf 15435874368)))) (node (node (node (node (lf 4764852231) (lf 138552827412566) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 53331750395921) (lf 136905641320629)) (node (lf 95667109314694) (lf 8929061901273753084066) (lf 48934106505241) (lf 3260711)) (node (lf 119307817394327) (lf 33539064487963) (lf 53332488683600) (lf 128652524994576)) (node (lf 1384611) (lf 6912925767) (lf 15906726059) (lf 16912769148))) (node (node (node (lf 110512261177481) (lf 16242221170) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488486540) (lf 12470512450370236071954) (lf 66528238829624)) (node (lf 3422773267) (lf 12685090997) (lf 136904298930389) (lf 3178821)) (node (lf 3959644171) (lf 35738222026805) (lf 1053968771944571042) (lf 15369175064)) (node (lf 56628540137479) (lf 3837319128084159971336) (lf 139104127639725) (lf 12214337590))) (node (node (node (lf 13624270987) (lf 16913399932) (lf 13624270987) (lf 13624270987)) (lf 35737416622097) (lf 5973385237) (lf 68726725247036)) (node (lf 117108525703317) (lf 100617327796375) (lf 120960373571738) (lf 3342685)) (node (lf 121508719763613) (lf 139100906021045) (lf 57181517660230) (lf 15369207836)) (node (lf 2751782921) (lf 15772262603) (lf 16175177937) (lf 15369453626))) (node (node (lf 1171471) (lf 63225878470707) (lf 48384350765078) (lf 3293443)) (node (lf 84023517546404981246148614) (lf 66524816023605) (lf 15101304989) (lf 3252619)) (node (lf 123705863938193) (lf 680003) (lf 136904835915977) (lf 14362001443)) (node (lf 32438747504683) (lf 14832771277) (lf 134156727894194) (lf 16643981376))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1966147) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 5436432399) (lf 66528306159701)) (node (lf 139279) (lf 92487031319405306755432466) (lf 118761685926086) (lf 3211543)) (node (lf 118209782161559) (lf 94300641405253634983526424) (lf 16980353181) (lf 9663963152)) (node (lf 1335331) (lf 1679561) (lf 136904835670185) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 16107962464) (lf 11208351879) (lf 11208351879)) (lf 3288702989) (lf 132506252353737) (lf 9298276040563618513076)) (node (lf 6493974569610265067656) (lf 4094074931) (lf 53332287234073) (lf 3309867)) (node (lf 6789122479188201341064) (lf 32989308600346) (lf 123709823844560) (lf 85772107743256)) (node (lf 1482925) (lf 118210990497927) (lf 129207851638955) (lf 117659421818926))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 25841409253391) (lf 16309215443) (lf 136905574121656)) (node (lf 10403111059) (lf 1499191) (lf 136904298930329) (lf 3342661)) (node (lf 10537361547) (lf 68723570860085) (lf 860261) (lf 136349643374616)) (node (lf 100616656707719) (lf 14564335817) (lf 8855504637150434525356) (lf 15369420854))) (node (node (lf 9887797121270329483274) (lf 132503030849709) (lf 14295916693) (lf 139104597409980)) (node (lf 1677910023) (lf 101167352037526) (lf 1810525) (lf 3211625)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 128108608643239) (lf 136349911810076)) (node (lf 7046897705) (lf 5436448843) (lf 1990771) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 14362124374) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 5369315342) (lf 68727597867061)) (node (lf 3154239499) (lf 102816485367955) (lf 1777753) (lf 3195173)) (node (lf 963853893275631750) (lf 136901614297257) (lf 123709890863261) (lf 102264245534736)) (node (lf 811043) (lf 1876173) (lf 59930565173291) (lf 1966115))) (node (node (node (lf 13356032135) (lf 15435874405) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 1080987069898653896) (lf 2039929)) (node (lf 7674638256168252850312) (lf 7852204085) (lf 119311441764505) (lf 3277107)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 1013430876934635680) (lf 100065759117336)) (node (lf 1368103) (lf 1646665) (lf 68726792478765) (lf 126455514972206))) (node (node (node (lf 5033385995) (lf 138553901154406) (lf 5033385995) (lf 5033385995)) (lf 25841342136334) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 14161240211) (lf 30790016974886) (lf 9150593986187843240088) (lf 3162451)) (node (lf 837755303000948874) (lf 35738221977629) (lf 1908965) (lf 95667980976156)) (node (lf 127005875298439) (lf 14564270217) (lf 1974503) (lf 133053121708086))) (node (node (lf 112711552835723) (lf 1080961229026328744) (lf 16443482325) (lf 1139544861982818492)) (node (lf 3691175955) (lf 66524279136309) (lf 53332555702301) (lf 3244397)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 1044962122311188646) (lf 12214255651)) (node (lf 15637749927) (lf 7315529805) (lf 63779392733266) (lf 15033172032)))) (node (node (node (node (lf 1105927) (lf 16107880534) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 6510223437) (lf 112434676557187076642734132)) (node (lf 385039) (lf 133602945163411) (lf 66526963769431) (lf 3326245)) (node (lf 396347555212083208) (lf 1116994424494424216) (lf 9298167940976408625308) (lf 9664503824)) (node (lf 1859747) (lf 5839069255) (lf 59380809154602) (lf 16643981347))) (node (node (node (lf 92919001325703) (lf 1966181) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 63227623530515) (lf 66527500640313)) (node (lf 1812127763) (lf 12685058227) (lf 136903762043081) (lf 3326265)) (node (lf 1946378251) (lf 103366643761306) (lf 106994141352965631956762658) (lf 117657945423896)) (node (lf 30239724199943) (lf 5973352521) (lf 139104396091627) (lf 136351119769646))) (node (node (node (lf 13624254603) (lf 138554169589866) (lf 13624254603) (lf 13624254603)) (lf 1450033) (lf 7852433491) (lf 68727262249052)) (node (lf 10182981059645284720658) (lf 101717107957927) (lf 14832787659) (lf 3178845)) (node (lf 414364153013239820) (lf 68723839311901) (lf 57731273482311) (lf 117658213859356)) (node (lf 1384489) (lf 7181279307) (lf 1892527) (lf 117660227125306))) (node (node (lf 112711552966797) (lf 63225878454323) (lf 48934106587159) (lf 3227907)) (node (lf 5838659591) (lf 66524279136297) (lf 15101305045) (lf 3277173)) (node (lf 180238) (lf 4362534960) (lf 13282128667113555558440) (lf 524323)) (node (lf 15637749897) (lf 14832738507) (lf 134706483585203) (lf 15704342592)))) (node (node (node (node (lf 2617434119) (lf 15033213024) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 53331750363153) (lf 139104664576213)) (node (lf 1187857) (lf 8929043885775664726162) (lf 66526426882073) (lf 3309863)) (node (lf 119307280507017) (lf 33539064422427) (lf 6510313560) (lf 16107307024)) (node (lf 1482915) (lf 5839052807) (lf 130307900334283) (lf 100067235512366))) (node (node (node (lf 110512261243017) (lf 16643981413) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 14430150867) (lf 66527433523256)) (node (lf 5570256915) (lf 12416622741) (lf 123709622493337) (lf 3195205)) (node (lf 10404224881745549475850) (lf 35738222026797) (lf 1089997568963535010) (lf 126454038577176)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 139104396091597) (lf 12214362166))) (node (node (node (lf 11476885643) (lf 136355683172466) (lf 11476885643) (lf 11476885643)) (lf 35737416605713) (lf 7852499029) (lf 139104664527069)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 14765670554) (lf 3318163)) (node (lf 121506572181645) (lf 103916399599773) (lf 57181517660198) (lf 126454307012636)) (node (lf 7046766631) (lf 13758980235) (lf 16175177905) (lf 126456320278586))) (node (node (lf 1140973579) (lf 63225610002451) (lf 48384350666774) (lf 3326211)) (node (lf 100615582834835) (lf 35737953443865) (lf 16980353237) (lf 3187075)) (node (lf 123705863905425) (lf 811075) (lf 136904835915945) (lf 14362632278)) (node (lf 58827026571307) (lf 15906513101) (lf 134156727763122) (lf 16912449600))))) (node (node (node (node (node (lf 1138823) (lf 16241279043) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 5436399631) (lf 66528306159669)) (node (lf 3154255887) (lf 102816619602099) (lf 118761685926038) (lf 3244315)) (node (lf 118209782145171) (lf 101717107974297) (lf 139103322218709) (lf 10939924496)) (node (lf 319523) (lf 1745097) (lf 8855486620552901755048) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 133055940280416) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 123709085524113) (lf 9150688575524852891828)) (node (lf 7674566190327676371080) (lf 7852171315) (lf 66526963769369) (lf 3178801)) (node (lf 7969714099905612644488) (lf 32438948806682) (lf 123709823844512) (lf 10200834072)) (node (lf 1876141) (lf 127008023044231) (lf 1062978719843958954) (lf 123156980039726))) (node (node (node (lf 2885804043) (lf 16108011622) (lf 2885804043) (lf 2885804043)) (lf 26391433527334) (lf 14430134419) (lf 136905573990584)) (node (lf 12013723795) (lf 31339772796967) (lf 136903761928345) (lf 3211591)) (node (lf 12550643867) (lf 33539064438813) (lf 893029) (lf 138548666662936)) (node (lf 127005875314855) (lf 15638077641) (lf 9298226494919463764140) (lf 126456051843126))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 14832836821) (lf 139104597278908)) (node (lf 3691192343) (lf 100617260679318) (lf 68725987057749) (lf 3309929)) (node (lf 8117414157133615939732) (lf 851282596235411612) (lf 15638257831) (lf 138548935098396)) (node (lf 11879653543) (lf 6241755211) (lf 64329148555347) (lf 138550948364346)))) (node (node (node (node (lf 1335435) (lf 15369683030) (lf 1335435) (lf 1335435)) (lf 102815948431499) (lf 5369282574) (lf 66528305913909)) (node (lf 3154239495) (lf 133603213615283) (lf 53332287348821) (lf 3227941)) (node (lf 963870385950048390) (lf 136901614297241) (lf 139103322218653) (lf 9664200720)) (node (lf 1368227) (lf 1876181) (lf 58830516477995) (lf 1966243))) (node (node (node (lf 84122371432583) (lf 15436914790) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 1080978823225868432) (lf 66528306077785)) (node (lf 7674638256168252833928) (lf 4094074901) (lf 123709622509769) (lf 3309875)) (node (lf 7969822190145161560200) (lf 102816351084699) (lf 1859683) (lf 102264782405656)) (node (lf 30239724216359) (lf 5436416071) (lf 59930564993069) (lf 128654538260526))) (node (node (node (lf 5033517067) (lf 16108044394) (lf 5033517067) (lf 5033517067)) (lf 11879702699) (lf 1744981) (lf 2072701)) (node (lf 14161436819) (lf 30790016974870) (lf 9150562459341049888920) (lf 3277139)) (node (lf 1286173) (lf 68723839311925) (lf 1941733) (lf 100066027552796)) (node (lf 6715398561535624495238) (lf 15638012041) (lf 1974447) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 1466419) (lf 14832803989) (lf 3162371)) (node (lf 5838659603) (lf 35737953558569) (lf 68725987057693) (lf 3309933)) (node (lf 1812127759) (lf 35738154893360) (lf 1908841) (lf 12215148598)) (node (lf 12416589993) (lf 5436448781) (lf 63779392733234) (lf 827456)))) (node (node (node (node (lf 1006706695) (lf 133055269191766) (lf 1006706695) (lf 1006706695)) (lf 129205167022219) (lf 6510223433) (lf 139104933028083)) (node (lf 96216999387275) (lf 133603213598867) (lf 53332287348761) (lf 3162407)) (node (lf 84122774184073) (lf 1531963) (lf 1843297) (lf 15369109520)) (node (lf 827445) (lf 6912811079) (lf 58830449360938) (lf 16644333688))) (node (node (node (lf 92919001391241) (lf 1966309) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 63227757748243) (lf 66528238960728)) (node (lf 3422740499) (lf 12148170901) (lf 119311441666201) (lf 3277117)) (node (lf 3959660571) (lf 102816283967642) (lf 106994141370980030466244642) (lf 123155503644696)) (node (lf 56628540203047) (lf 7047094345) (lf 132507057873101) (lf 138550143057966))) (node (node (node (lf 10403045515) (lf 16242311282) (lf 10403045515) (lf 10403045515)) (lf 35737416622125) (lf 6241853525) (lf 68727262249020)) (node (lf 86321931657363) (lf 101717107957911) (lf 14832787611) (lf 3244381)) (node (lf 103914654638235) (lf 95509714816837451367415836) (lf 57731273482279) (lf 123155772080156)) (node (lf 3288670247) (lf 7181262859) (lf 131957100691630) (lf 123157785346106))) (node (node (lf 918828891648401546) (lf 63225475784723) (lf 48934106488855) (lf 3260675)) (node (lf 5838921751) (lf 66524279136281) (lf 15101305037) (lf 3309941)) (node (lf 88521223381137) (lf 581699) (lf 13282196222757233557544) (lf 1335360)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 133605898215603) (lf 1966144)))) (node (node (node (node (lf 4764917767) (lf 15369764960) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 132506252353741) (lf 139104664576181)) (node (lf 79724190736521) (lf 8929061900174174208146) (lf 66526963769429) (lf 3326247)) (node (lf 119307817394325) (lf 32439015923739) (lf 6510313552) (lf 133050571571216)) (node (lf 1417385) (lf 6912794631) (lf 130307900137643) (lf 102266258800686))) (node (node (node (lf 900812294115631238) (lf 16644874360) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349415) (lf 133605092925651) (lf 136905641238745)) (node (lf 5570453523) (lf 16443187381) (lf 136903762026649) (lf 3227973)) (node (lf 102814874558611) (lf 35738222026781) (lf 1089999767986790562) (lf 128653061865496)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 139104396091565) (lf 117659958689846))) (node (node (node (lf 13624369291) (lf 138554706460786) (lf 13624369291) (lf 13624369291)) (lf 35737416572945) (lf 14564368595) (lf 139104664395965)) (node (lf 954862087519248530) (lf 101167352135846) (lf 14765605018) (lf 3162467)) (node (lf 121508719730837) (lf 139100906021037) (lf 57181517430822) (lf 128653330300956)) (node (lf 3825606697) (lf 15772246155) (lf 16175145169) (lf 128655343566906))) (node (node (lf 1140973575) (lf 63225878437907) (lf 47834259308566) (lf 3350935)) (node (lf 118207768879251) (lf 66524816023593) (lf 14832803997) (lf 3219847)) (node (lf 88521156264080) (lf 696397) (lf 136905372803273) (lf 15033172003)) (node (lf 58827831877675) (lf 15906611405) (lf 133605831098546) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 5033746447) (lf 68727329415253)) (node (lf 3154239499) (lf 100617462112403) (lf 118761685827734) (lf 3326235)) (node (lf 118209782145159) (lf 136901614297269) (lf 123709890928797) (lf 95667175669776)) (node (lf 352291) (lf 1876169) (lf 1925227) (lf 15704342563))) (node (node (node (lf 11208417415) (lf 136354475212896) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 132505178546321) (lf 9298262528114529304756)) (node (lf 7674638247921714299016) (lf 4094107701) (lf 123709622509781) (lf 3211569)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 123709823778976) (lf 10939990040)) (node (lf 1876149) (lf 117661167575174) (lf 1941613) (lf 11677769774))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 26391433527310) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 14161207443) (lf 31339772796951) (lf 9150593986187843240136) (lf 3244363)) (node (lf 12550627475) (lf 68723570860077) (lf 958565) (lf 10469269532)) (node (lf 100617059360903) (lf 14027399305) (lf 9298240007367613317292) (lf 128655075131446))) (node (node (lf 95117487743115) (lf 132503030833297) (lf 16443449557) (lf 139104060407996)) (node (lf 5838675991) (lf 1515577) (lf 53332555767837) (lf 3342697)) (node (lf 8117414157133615939724) (lf 1135011022429913260) (lf 128108608413863) (lf 11677319203)) (node (lf 12416524455) (lf 7315497035) (lf 64329148555315) (lf 548928)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 4966629390) (lf 112434528969722038816768052)) (node (lf 122887) (lf 102816619585683) (lf 66526426882133) (lf 3260709)) (node (lf 1253401) (lf 136901614280857) (lf 139103053717661) (lf 117657408552976)) (node (lf 1400995) (lf 125358554317000) (lf 59380809351242) (lf 16241279011))) (node (node (node (lf 92918464454791) (lf 15704342629) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 1728595) (lf 66528306077753)) (node (lf 1204243) (lf 7852236853) (lf 136904298930391) (lf 3326259)) (node (lf 1269787) (lf 103366643826858) (lf 63229100089443) (lf 10201071640)) (node (lf 56628003282983) (lf 5973286983) (lf 13429720636300764741676) (lf 16107552814))) (node (node (node (lf 9597722763) (lf 133056611369066) (lf 9597722763) (lf 9597722763)) (lf 11745452199) (lf 5973385299) (lf 68727329366109)) (node (lf 7748434236364146507923) (lf 30790016876566) (lf 9150593986187843141784) (lf 3293523)) (node (lf 414364153013288980) (lf 35738221912093) (lf 2007269) (lf 102265050841116)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 1925351) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 32439284441139) (lf 9003002018649834406036) (lf 3187075)) (node (lf 47832446984211) (lf 35737953558553) (lf 12839366271999003951132) (lf 3342701)) (node (lf 213014) (lf 4362567736) (lf 66527500755017) (lf 12482723875)) (node (lf 15637815465) (lf 7315628109) (lf 63779392602162) (lf 1876032)))) (node (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (lf 8633859947400709554314) (lf 6510223377) (lf 136905641320661)) (node (lf 96216999387271) (lf 6863008549520194945170) (lf 66526426882121) (lf 3211559)) (node (lf 101715631349911) (lf 33539064487979) (lf 53332555800657) (lf 126453501706256)) (node (lf 10773348927599370633250) (lf 56630687899719) (lf 15906726091) (lf 16912449571))) (node (node (node (lf 110511187435657) (lf 16241279077) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 12470386349580669698066) (lf 66528238960696)) (node (lf 5570224147) (lf 16443154611) (lf 136903762043033) (lf 3350935)) (node (lf 3959644179) (lf 1548349) (lf 133606435250403) (lf 10201374744)) (node (lf 56628003266567) (lf 7047159881) (lf 139104127639757) (lf 102266795671606))) (node (node (node (lf 11476787339) (lf 16644964472) (lf 11476787339) (lf 11476787339)) (lf 35737416622121) (lf 7852466261) (lf 68727262117948)) (node (lf 99516339658901) (lf 101717107859607) (lf 14765670602) (lf 3293533)) (node (lf 121506840682651) (lf 103916399665309) (lf 56631493189671) (lf 10469810204)) (node (lf 3825541159) (lf 12175328511995280900106) (lf 16175177961) (lf 12483076154))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 48384350765126) (lf 3285391)) (node (lf 47832446984199) (lf 35737953542169) (lf 16980386013) (lf 3342709)) (node (lf 123705863938201) (lf 614467) (lf 136905372803303) (lf 1335363)) (node (lf 1400875) (lf 13758980237) (lf 134156727894226) (lf 16241279040)))) (node (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 123709085556881) (lf 139104933028053)) (node (lf 114908697059469) (lf 1482805) (lf 53332287332377) (lf 3162411)) (node (lf 119307280490633) (lf 32989308665898) (lf 6510280784) (lf 136349106503696)) (node (lf 1482921) (lf 98531217821732469624815622) (lf 15772442827) (lf 11677466670))) (node (node (node (lf 900812294652502150) (lf 16912449637) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189349391) (lf 16309199059) (lf 136905641107641)) (node (lf 12013707411) (lf 12685058197) (lf 136904298930377) (lf 3260741)) (node (lf 10537361555) (lf 68723839311931) (lf 1876069) (lf 16107372568)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 132507057627309) (lf 123157516910646))) (node (node (node (lf 13624500363) (lf 138555109113976) (lf 13624500363) (lf 13624500363)) (lf 11215841098488869093392) (lf 14832804051) (lf 139104127525053)) (node (lf 1237015) (lf 101167352135830) (lf 120960373571738) (lf 3342691)) (node (lf 121508719730829) (lf 139100906021021) (lf 56631426072614) (lf 16107405340)) (node (lf 3288670217) (lf 128656552321162) (lf 16175145137) (lf 16107651130))) (node (node (lf 1140973575) (lf 92484965266054652776169490) (lf 119311441748119) (lf 3178765)) (node (lf 100615582834823) (lf 66524816023577) (lf 16980353229) (lf 83572547584016)) (node (lf 123156108116120) (lf 827477) (lf 136905372803241) (lf 1876003)) (node (lf 32438747488267) (lf 8707854109071898132620) (lf 2007157) (lf 1876035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3a430c4430905 0xe442ac48638786 0x219e252873a90cb 0x215c41184a50e7d) (w 0x2124433881e90d3 0x21ae25a838e90cf 0x1a42436c2ff0c71 0x21be0cb86c10db6)) (q (w 0x79c16f48718702 0x21d617382de90e7 0x218a43bc44309ad 0x6d4122487987e2) (w 0x21f6148832e90f7 0xb7a43fc33d0ebd 0x404243488181be 0x21140e287c89107))) (q (q (w 0x221e1008246910b 0x42444c4930a3d 0x1aa2445c191052a 0xa0434486a98df6) (w 0xbc41654281832e 0x223e19f836c911b 0x1952448c2bd0c51 0x121a305c60b0686)) (q (w 0xa5a449c3bb0786 0xcfc1b748958562 0x1fac27b87fa912f 0x149c22e88789133) (w 0x226e26e84db0a4a 0xe0436a86f90d79 0x12dc32444ef89de 0x227e30a85fa913b)))) (q (q (q (w 0x48a450c77b0021 0x108c29448a38612 0x4fc0a18010914b 0x42453c1450ee2) (w 0x1dd400848a98f32 0x1dc63b880108eeb 0x22ae2848505071d 0x1982435c4ab10d5)) (q (w 0x42456c54d0a9e 0xbc440b476d8eda 0xb92457c7e90f7a 0x13fc1c748b18392) (w 0x1ef424987cc9167 0xbc441348b58f7e 0x1a2a45bc7bf0fd6 0x22e60cb86b10dfa))) (q (q (w 0x1aaa45dc30d05bd 0x19de34782830cee 0x1dee406877b0351 0x198a45ec6b90701) (w 0x6a245fc54d0a9e 0x1a4a3ccc8410f32 0x21ba33ec1970cfa 0x1912154c3810552)) (q (w 0x153c2fc46938c2a 0xcba460c54910df 0x231619888c380b6 0xb92463c4450909) (w 0x17e2464c18d0322 0x107429148cb8c2a 0x187c2be88ab071e 0x1902466c6450c92))))) (q (q (q (q (w 0x15dc40748cf8c2a 0x57406e48d19026 0x1d92236c2bf08da 0xdc2469c33f067a) (w 0xcf43ad48d586a6 0xcf43f048d78fb6 0xd4c3da48d98ec2 0x22e418148db8e96)) (q (w 0x1da400843039076 0x22e646480108ed3 0x372464c52f1041 0x14040b148dd856a) (w 0x15242a785f691bf 0x73e0c681ce91c3 0x238e3ed81350eb5 0x23962a5854f0c85))) (q (q (w 0x239e07d828f05bd 0x23a63d184930f65 0xd24475c2010645 0x23be12c837291db) (w 0x136c27083f307bd 0x23ce2a685c491e3 0x23d615882b90661 0x1a2447bc6fb0cd9)) (q (w 0x80c47cc1970006 0x180c31c48fb83f6 0x23fe100824a91fb 0x1fca480c3cb0079) (w 0x91a481c85105e2 0x19b4001490584b2 0x17fc32a466d8cde 0x241e30085ee8cdf)))) (q (q (q (w 0x1d0a484c33706dd 0x1eca485c2ef05e2 0x1e7a486c7e30402 0x92a487c79b05e2) (w 0x180432b4911836a 0x24560da855e9227 0x14ee0c985490a75 0x198248bc2f106e5)) (q (w 0xcdc33249198bfe 0x16cc330491b8bfe 0x22ce27d88b2923b 0x1114270491f89ae) (w 0x169c48c4921828e 0x135419949198bd6 0x24960a384da9247 0x199c33082c10c49))) (q (q (w 0x24a613c8320924f 0x199a495c52f0b29 0x6d4165492d8b4e 0x24c62358666925f) (w 0x1ae4365c6fb0d95 0x24d62b685589267 0x1fe249bc2590e35 0xef41d4493985ea)) (q (w 0x138249dc489090a 0x21cc0e7493d8886 0x24fe27a84dc90e7 0x135a4a0c4f5071d) (w 0xd243a8494389ea 0x9c01584888693 0x251e232838e928b 0x136a4a4c3bd0909)))))) (q (q (q (q (q (w 0x119c1c7494b87e6 0x129c256838e929b 0x254625f838e929f 0x14ea4a9c26d05c9) (w 0x255e2d289558b9e 0x190432482bd0c4d 0x256e279894092b3 0x1fca4aec49b0c71)) (q (w 0x163a4afc7f10a5e 0x17fc32049199232 0x7c42c249618ada 0x73a4b1c6410c8a) (w 0x21cc172496583ce 0x1c9e393801092cf 0xe0400188f70d71 0x174c2e885388d73))) (q (q (w 0x9bc13b88f891ef 0x1974160862892d3 0x6660cc801092d7 0x25624b6c423071d) (w 0x17e24b7c6410a9e 0xa4417249718a5a 0x25d6148833492e7 0x14924bbc2530bc1)) (q (w 0x199a4bcc5270786 0x119c330497b866e 0x10742ec838f12fb 0x26062c1864092ff) (w 0xe3a29cc5490a71 0xe9a01cc1a10072 0x110c24243a7877a 0x13fc1ec84dc9307)))) (q (q (q (w 0x261e4358882930b 0x136c4c4c46b0bed 0x13dc332498b887e 0x19040f88644931b) (w 0x25264a48488931f 0x138233bc677032d 0xca40a5494b9296 0x39c0b749918192)) (q (w 0x265614885fc9327 0x12124cbc6010c71 0x1741ef4999895e 0xdba4cdc4db09ae) (w 0x17cc312499d86a6 0x5e4216499f856e 0xe241c285230a4a 0x17161fe85c49343))) (q (q (w 0x268e2ca831d0be1 0xfa2d1c5a30669 0xe3a4d2c01f0782 0x25424d3c4c10976) (w 0x10744b649518972 0xadc160832e92db 0x26ae04181709353 0xe3a4d6c13502dd)) (q (w 0x24c0b849af8876 0x26ce14885f89363 0x26d62fd826d0599 0x11ea4dbc08302e5) (w 0x3d40b749b981ea 0x25d24dec12f1377 0x105428f49bf842a 0x270e252851a9383))))) (q (q (q (q (w 0x73a4e2c4e30a35 0x264c39441e583ca 0x272603c8172938f 0x146a4e5c39908f5) (w 0x30c4b349cd89da 0x1b0e3618380939f 0x1ca24e8c12f02dd 0x39416649d38206)) (q (w 0x275e19f865893ab 0x14944ecc17b0859 0x5ca4edc5c90a46 0x277e04189dd81ea) (w 0x12124f0c3a90905 0x19124f1c4830052 0x3d416649e5861a 0xbe01780a693cf))) (q (q (w 0x258a4f0c9e313c1 0x12bc29149e9895e 0xb7c01381ce93d7 0x24d432449ed85ba) (w 0x27be1868728926b 0x148a4f8c46112c5 0x27c24f9c3fd07f6 0x11da4f8c38f12a2)) (q (w 0x31c16f49f58732 0x27be4f7879a93ef 0xcc235ec6bd0701 0x15dc32049f98582) (w 0x27f6230864093f7 0x1e7a4ffc6150cc1 0x12bc4f04a01933a 0x2816245851a9407)))) (q (q (q (w 0x236c3cf4a0789c6 0xf644a14a098cae 0x282e45989fe9287 0x195a0f5c1eb0b09) (w 0x20c3834a0d8bfe 0x1b063608380941f 0x18a2508c2ff0e51 0x284e2fb85fd056e)) (q (w 0x18d250ac2ff06dd 0x76c2ba4a178916 0x1ca250cc5590abe 0x122c252848501fa) (w 0x105c041840a9437 0x24ce4998380943b 0x138250fc4a913c1 0x17243d74a218292))) (q (q (w 0x2896208851e9447 0x1982237c0d908dd 0xbfc4e94a2789f6 0x1982487c79f121e) (w 0x138c28e49d38a0a 0x28ae136831e9453 0x1032516c33f063d 0x5cc06f84870722)) (q (w 0x28c61778372945f 0x2372517c083145d 0x64c29c48dd817e 0xa760c8829c8a73) (w 0x18920e6c18d0399 0x153c31346258a9e 0x14f60c9853c8c4f 0x85a14dc1910535))))))) (q (q (q (q (q (q (w 0x6340e84217831e 0x188e2a7862283a3 0xa5a14cc1910531 0x153c44842978322) (w 0x18a62a786289123 0x16122e1c54d0b85 0x15342e345858a96 0x22560c888948b8f)) (q (w 0x267a47bc19311ed 0x11ac4b5499f8a9e 0x81e0c3820692d7 0x18422b9c5430ae5) (w 0xdd41cf46118a8e 0xf5e1bb83d6873f 0x15d2104c1870411 0x151c30945758a86))) (q (q (w 0x183e2a3860e8c27 0x9fa141c1890505 0x6140dd427f8312 0x16c62a285b08377) (w 0x10e22d7c5450b5d 0xde421b443986f2 0x6fe0c281be886f 0x14ca0dec1850379)) (q (w 0x62c29845338316 0x14d60c585348a63 0xc0a140c1890501 0x141c4d043038f26) (w 0x23ee0c388fa9343 0x2332290c52112fd 0x19e400148cd91ca 0x19ee33d80028cf3)))) (q (q (q (w 0xa338c6710005 0x19d400146738ce6 0x19d634481968007 0x65a344c68b032d) (w 0x1a3c0cb468b8d1a 0x65e34881968d1b 0xe02347c6bb0701 0x1bec36e43818d7e)) (q (w 0x1a5637d86948d23 0x19c234fc6fb0d3d 0x1bf434446718dfa 0x1a3e37e868e8d13) (w 0x1a2a339c6f90ce5 0x1be435e468b8df2 0x1a6637886988d77 0x1a32001c6f10005))) (q (q (w 0x1bc41c0468d8de2 0x1af636d86ce8703 0x19e235fc6db0dad 0x1b6c36046798db6) (w 0x1a1e35b86868d83 0x1aba34ec6b70d39 0x1adc35946af8d6e 0x19ee35b867a8d67)) (q (w 0x420c6c18d0021 0x64c008419b8336 0x60e0c180108327 0x420c7c18f0021) (w 0x1ddc00841918322 0x1b3e3c080108d6f 0x4236bc7850021 0x1e3400846db8f22))))) (q (q (q (q (w 0x1bc63a480108dbb 0x4237cc7950021 0x1c1400846fb8f12 0x2600481a88023) (w 0x6a2006c00d0351 0xdec299400f801e 0x14c61bd85308353 0x6a2299c37b0a69)) (q (w 0x150429841a98a82 0x14ce2a085328a63 0x23da29ac5490a79 0x11844cf453d8a92) (w 0x1c162a7896a8dfb 0x2252290c4230a41 0x13cc4cd474985aa 0x288c3d4838f087e))) (q (q (w 0x3400481908eef 0x1e1619e836e8f03 0x1e262b7857110e1 0x259a3c6c05b042d) (w 0xda23c8c007018e 0x8ac10b47958456 0x25ae19a88f78662 0x1ab24bfc00b0196)) (q (w 0x5540a5499f8cf2 0x1ea450986670652 0x1e8a0aac5fd0192 0x5544f584c3138e) (w 0xfd41f885270a46 0x252c26b812f07b6 0x55627a83890a72 0x271e19e81350641)))) (q (q (q (w 0x28ce291841d0f5d 0x28cc51ac48b13e9 0x110c3d1842f09ea 0x288c3bb81550f56) (w 0x1dde073847882ab 0x17f24c4c45f1311 0x170a519c5f908c2 0x28e63328a37846e)) (q (w 0x3b433d49d393a6 0x19f251dc17301e6 0x185c4fd4a3d86a2 0x10a4507840a947f) (w 0x231410b4a418822 0x290e0bc8526918b 0x19f2522c50b083e 0x94c1b94a4783c2))) (q (q (w 0x292e33d86d09493 0x3400780090ed1 0xcbc2e0878c949b 0x25c23c6c6670662) (w 0x24243cf497184da 0x21d61368874949f 0x1eba528c3f50ccd 0x5560aa8a538b96)) (q (w 0x1d2c19f81450f39 0x295617f899d06de 0x11e4097842f09b5 0x2966073899314af) (w 0x23de14888f712e9 0x27ac22183f109ad 0xe942444a5b89ea 0x28fe25c8a3e94bb)))))) (q (q (q (q (q (w 0x1fe03f839d0819 0xe3a52fc8db0cad 0x1dda530c7a909e6 0x118433247778936) (w 0x299606f816e94c7 0x265a440c26d1101 0x17aa533c79f05fe 0x1b043764a698bfe)) (q (w 0x15ca535c2270b5e 0x1ca2536c6890dc6 0x1da24ecc49b13b2 0x29be24289e30186) (w 0x29c626b84db00ba 0x1ea41c78a738876 0x29643944a7594c2 0x1e8c4ec842d02f6))) (q (q (w 0x2984292852314ea 0x4bc4d549d98f66 0x13741e88a4094b3 0x148c214870714b2) (w 0x27664ec8a611483 0x29543da89091319 0x1ca426d879f05fe 0x276422e84bb08ce)) (q (w 0x1ecc53087a9071e 0x266c2ee89fc93b3 0x2956173899c93fb 0x187c51cca390cc1) (w 0x264c09784da94eb 0x17242e7872913e2 0x12e453987a313b6 0x1ea41c78a6113b2)))) (q (q (q (w 0x27c609784dc93b7 0x17743d74a7787a2 0x12e43208a610a46 0x11843d4838f13b2) (w 0xe3c53089db1336 0x26ec4f745dd8f52 0x276e30f866093b3 0x195c17385ff0c89)) (q (w 0x298619f837093df 0x18923c8c0cd0f21 0x9b41984a798582 0x29f6012848894f7) (w 0x199a533ca670e51 0xe7a53cc66114f2 0x1ea45264a7f8d8a 0xe7e00c839e949b))) (q (q (w 0x15ca540c08f0d71 0x2a0e31c863503c6 0xe3a542c36f0f3d 0x11ba543c50f0a22) (w 0x1bba237c61b087a 0x11944be4a898cfa 0x2a2e1338a4c92fb 0x29e2546ca050f49)) (q (w 0x1b141cf497d92fa 0x145c347840b0812 0x89c2d7439f8942 0x16ba362c6530cae) (w 0xdcc3cf45af8dd6 0xe944414a8f84a6 0x65c1a8879e9107 0x11ec00b840e9523))))) (q (q (q (q (w 0xaac3084a938736 0x10f42fb4a958c76 0x2a5431a4a978c36 0x2a662088976952b) (w 0x17e254dc103090d 0x2242074a9d8c3a 0x104c361867b07aa 0x1eb4079851f082a)) (q (w 0x1d9c3d087a70b66 0x5416481ba953f 0x10342ae863b03b2 0xe0420a856f0772) (w 0x7663d087a70d32 0x15bc15386c11521 0x265c31a865503c6 0x76436684390c02))) (q (q (w 0x169c54f87b509d2 0x11443b387a10f4e 0xe6423b847b016e 0xfa41f284088773) (w 0x2a462e4899a8d33 0x157a54fca790712 0x14bc1788a930376 0x135c3d6879f07a2)) (q (w 0x11dc21787b30b92 0x2a863d1839911d2 0x102402380170cf5 0x1a5c5504aa3881a) (w 0x18d40f1856f0d1e 0x2a7c3da8601132e 0x76436684390bc6 0x114405b83b90d32)))) (q (q (q (w 0xe6423b847b085e 0x138c3d987a10f4e 0x65a0ecc8e90f46 0xdcc14f834f05fa) (w 0x9a43cf8a4d06e2 0xee63b387a704a6 0x11dc23d80b70871 0x10e455186d09543)) (q (w 0x2a9623b847b016e 0x29e2553c3f507bd 0x2a7e54f866108c2 0x2aa634786e31505) (w 0x764555c5cb0f55 0x2ab64998aa083b3 0x1c1c1dcc2670771 0x2ac6163827e955f))) (q (q (w 0x1b5635d86d509e1 0x10da0ecc1d90f5d 0x2ace2f685eb017a 0xf741ec886b14dd) (w 0x2ad63d484d709b6 0x137422281430ed1 0x8941b84ab789ae 0x65c1a886551573)) (q (w 0x1d9c3d3879f05f2 0x102402383d69577 0x1b0455d4abd881a 0x180431a85710ade) (w 0x13a43d087a7132e 0xfdc0524abb89ca 0x7c394817510d6 0x37c33d848901c2)))))))) (q (q (q (q (q (q (q (w 0x5c40b780790112 0x1ea420884150d86 0x13a43b387a10f4e 0x4c276874b09ca) (w 0x29bc4d587070a3e 0x4bc02e813f0ed2 0x138c22184d709b6 0x2aa255fc4ed0e96)) (q (w 0x1e843d384151576 0x147c30084e509d2 0x7643d98abf0f62 0x2b0620181709577) (w 0xf4426e812f0a3e 0x172c3d5852f0b1e 0x2a7c2d385b30f5a 0x178c55d87b509c6))) (q (q (w 0xee42f04a9f8f5e 0x15b42e4899b0b76 0x1b5436086f5152a 0x1ed427187a10f4e) (w 0x7c0ba80a48773 0xe0c1fb848909a2 0x5bc4cd807901be 0x4fc3b485c902e2)) (q (w 0xee422684e70e96 0x104c20b87af0e0e 0x14543d98411082a 0x135c02e8a6f025e) (w 0x1ec422184e309b6 0x76455d8a9f0a3e 0x29760838a5c8773 0xe7c1e88883156d)))) (q (q (q (w 0x11c43d087a70f56 0x122c2528729093a 0x11143b4439f89c6 0xf643d48ab5130e) (w 0x40455b4a6f87ba 0x2af41c8848714de 0x145c1cf852f0f5a 0x1e843d386bb0d8e)) (q (w 0x129439484a1093a 0x1d2c27484e30916 0x22f43658ab309da 0x1e843d384e90c02) (w 0xe7e24e84a108e2 0x121a537ca530f55 0x293c3324a9f8722 0x1b2c55985ff0c62))) (q (q (w 0x14bc3d087a7117a 0xfbc1f2858e949f 0x11c452787b2956b 0x1eb42978ab50f5a) (w 0xe7c3da8a6f1446 0x127425081d909c6 0x29c21cfc7b30772 0xe7c3d84a4f8886)) (q (w 0x7641dc848b149e 0xe7e28d81d989c6 0xee636086ed0d89 0x19b427e81310e95) (w 0x136c4a5808f071e 0x1da4097840f0082 0x120c4f18a650722 0x1e843d48a1b090a))))) (q (q (q (q (w 0x1472362c48b0ece 0x161c1dc8a6f8826 0x127425087a10f4e 0x24cc55943b98c02) (w 0xee43d6852f0b52 0x18042e587ab0ca6 0x12843d087a70f62 0x1b121dcc49d0926)) (q (w 0x37c28e81730806 0x16a445e848b090a 0x12843d087a70ca6 0x122c24183a1093a) (w 0x17fc31889b48d8b 0x14e44c48a129267 0x288c3d689330d8a 0x121406f81030f36))) (q (q (w 0x19341dc8443149e 0x23a424581d90f52 0x1ecc1cf84a50e52 0x2acc05e8a4a83b3) (w 0x18b40dc85eb0bda 0x1e6c2ac855f0082 0x278c08183910ed2 0x1e8450d84850906)) (q (w 0x1274249848b0ece 0x163a1dcc4a50e52 0x1b0c33a83d30b5a 0x6c4020867b0cda) (w 0x4043cd876904f6 0xe441ce84870206 0x18b430285590ab6 0x10bc22285eb0be2)))) (q (q (q (w 0x1d9c3d087a70772 0x1ca424e84a10916 0x172c3d5852f094a 0x23a43d885c90f5a) (w 0x2aba1dcc7b3073e 0x20c04785e10cf2 0x5bc0b9865b0262 0x172402085390bee)) (q (w 0xefc3b483a10e96 0x22cc28180df0776 0x286c242848313c6 0x1ed41dc8443149e) (w 0x1d9c3d087a903b2 0x1ecc1cf88e90916 0x50c49e41d98f5e 0x5241ee84dc873f))) (q (q (w 0x16b646e81288773 0x85a362c3d10815 0xcc23b4c33506ba 0x22435c48e9828a) (w 0xccc159829a9267 0x50419949b5866a 0x112a538c2151437 0x250c557c4dd0196)) (q (w 0x2ade1c484f507b2 0x148c24584c114cd 0x1e943d987a912da 0x149a533c38503b2) (w 0x169c2f04abb92da 0x23541b582530caa 0x5dc2b6874b0f3e 0x122c26686350c72)))))) (q (q (q (q (q (w 0x18043d48abb0a46 0x177420e83890f66 0x7643d285dd09ea 0x299c3d84ac38f62) (w 0x138c27c8a0894cf 0x18040ec87a514ce 0x1ed456187b30f62 0x10bc4fa87aa9413)) (q (w 0x122c2e4899b0b96 0x55421183830a46 0x2b0e217847694cf 0x2674562c6310cad) (w 0x10bc23b879f11b6 0x1eac29c83991426 0x13e43a585c90b96 0x1ecc3d48a6709c6))) (q (q (w 0x5541c287a30f6a 0x1ebc0ec87a51412 0x25fe066897e9413 0x28444cb4a678896) (w 0x1eba508c48b0962 0x28245088ac79482 0x1ec43cf81d90f4a 0x297a508c7b30f6a)) (q (w 0x1e9450884e309f2 0x1ec4300879f03b2 0x2b1a508c7b30f6a 0x28245088155095a) (w 0x267252fc1d90f4a 0x13e4242874b121e 0x1e7c3da87b30886 0x28245088155095a)))) (q (q (q (w 0x243e0ec87a514be 0x9b4504c42f0bdd 0x297e1e884dc9423 0x29e4564c5bb0f5d) (w 0x1e942ee8389121e 0x2b1c3d24acb83b2 0xf7c26e4acd83b2 0x112c00580cb159f)) (q (w 0xcdc4c64ad19336 0xbfc31c836f0bfe 0x7643d287b30f3e 0x2b2c2608729121e) (w 0x2b3424581d90f4a 0x7643d2890f09ee 0x2b3614882dc9597 0x246e31c891b06dd))) (q (q (w 0x1ecc3cf8ad385fe 0x1304394848b121e 0x1e9456581551482 0x1e9427b87af03b2) (w 0xdba0ecc90f03b2 0x13f41c7490f85ce 0x1a841034acb8a02 0xe8c24346a18d16)) (q (w 0x193e327858e95ab 0x1ca256bc4ed0a39 0x16ec3304ad9892a 0x10bc1e8891895b7) (w 0xa7248cc4db09ba 0x2b7617282e30562 0x146c173848b0c89 0x2a3c2f04adf86de))))) (q (q (q (q (w 0x1904324865b05ce 0x104424587af0afa 0x764271851d0a36 0x10d4076847c951f) (w 0x1054209893295c3 0x11dc204840f0862 0x24ce1cc8a9315c2 0x2a4e25984a9071d)) (q (w 0x1466272848d0a31 0x2b8e26284bd071d 0x103c24680891501 0x10541cc8ae11266) (w 0x13a428e49338826 0x2b9623589589503 0xfe623283f910c5 0x218e1c2857d12b1))) (q (q (w 0x135a573c1350645 0x2a3c4594aaf955e 0x2ba609f84da951f 0x19041c484611521) (w 0x19b2575c7a912b2 0x5cc0b780b90112 0xf8430388bd15db 0xe3c06f85eb0be2)) (q (w 0x120c5398487085e 0xe641ce83950f46 0x2bac2b685590722 0x1e843d387a910c6) (w 0x14bc3da81d90ece 0x1eb43d88a530f56 0x10043278ab294e7 0x1b2c327ca190732)))) (q (q (q (w 0x139436088bd0dca 0x147c28d84150826 0x1ebc539848b0a5e 0x1e9c3da8a530f56) (w 0x1ec40ec862b0f42 0x29ce51187ad0f4a 0x24ce1cc89330811 0x137c097899313b1)) (q (w 0x17ac217893307a2 0x15b432486410bfe 0x1e843d383990ab2 0x25842ac44df8ece) (w 0x121c21783910bd6 0x4bc0b780df090a 0x76426f87a31232 0x137e2e587ab0a5e))) (q (q (w 0x9c0f382d70399 0x1eba0e6c4870ad6 0x288c3d68a7309be 0x190a26fc7a50f62) (w 0x1a6a4b0c621060e 0x76c00d81bb0cf2 0x2b844dc847b07aa 0xe6449985590abe)) (q (w 0x14bc3b387a10f4e 0x19ec22886c283b7 0x38404485eb082a 0x17fc28f851b01c6) (w 0x1e9c330816f02e2 0x4bc56487670f42 0x12dc48c83e10e52 0x14bc0ed87a31526))))))) (q (q (q (q (q (q (w 0x137c2458a530f56 0x1ec40ec87a914e6 0x137e51187ad0f4a 0x1b044dcc6e51431) (w 0x76c1e98491091a 0x1e843d383991266 0x2bb20edc52f0ece 0xe441ce848701be)) (q (w 0xf8420a8559117a 0xe3c28e86070ada 0x117c2f585f112b2 0x1e8c43189e1085e) (w 0x1eac29787af03b6 0x1e843d387a914a6 0x1ec40ec862b0ece 0x28143da84e30f5a))) (q (q (w 0x73432441db89c6 0x2a3c0ed46078742 0x1e943d48a2309be 0x16e41ae866683b7) (w 0x18841ac866489bf 0x199c19585a49267 0x27661ec89850b6e 0xcbc19980c90535)) (q (w 0x25564aa89d894a7 0x29ce1c283c512b1 0x2adc20f8a2f0e0d 0xe141e88aae951f) (w 0x2adc1cc85dd0812 0x2b1c0ed4ab78f46 0x23c33d86c8958f 0x2b842068abd0112)))) (q (q (q (w 0x218c3d74abd8732 0x76c56384f50bba 0x2a3a563c7a903b2 0x2b1c27b85230822) (w 0x173c3d54a8f83b6 0x13dc2918411156e 0x1c1c51781db158e 0x104454785dd084a)) (q (w 0x76c56384f70a46 0x2ade081817c951f 0xfc43838a2f155d 0x148c2088389083e) (w 0x2b260ed8ac709ee 0x1eac575c52f0bd5 0x190432485ff039a 0xf141dd842f15a2))) (q (q (w 0x2b242ee899b070a 0x148c54787ad0a6a 0x7643d88ac709ee 0x10bc4a541cd83b6) (w 0x39c0b78479025e 0x254426187290916 0x73425787a30f52 0xb920e6c1db03b2)) (q (w 0xb0431341db851e 0x2a3e07289d08bbb 0x189a563c30b0c91 0x1e92564c585033e) (w 0x243c16f4aed8a36 0x2bc622485fc95df 0x146a579c2370cc9 0x3940b74af5892a))))) (q (q (q (q (w 0xff41fa84d695ef 0x2bee27f89fe95f3 0x2bf62218af91525 0x278457fc5770f5d) (w 0x147a580c483077e 0x2c0e1868729092a 0xcc2582c4e313e1 0x2afc28d4b078522)) (q (w 0x2afe0e6848b0f4a 0x14e41cc8ac30bed 0x14645524ac38f56 0x2bb42728aac8a33) (w 0xe6428c84150826 0x2afc3d187af1556 0x1d9c3d087a70f6a 0x122c3d281cd0bc6))) (q (q (w 0x2a9621789f48a33 0x2afe5498afd15f5 0x2bfc32182e71509 0x2a342718665066e) (w 0x7640e685190c2a 0x288c55f87a31586 0x1ea424585190c2a 0x1e6a28cc1d9039a)) (q (w 0x2a2a542c2d5059a 0x105c2f0870703da 0x9b41654a8b8822 0x2b0e2218b00951b) (w 0x14e42fe826d1509 0xb9c51187af0b96 0x121406f8ac30c92 0x73428c81d90886)))) (q (q (q (w 0x2b0e1a6836e950b 0x1e7c3cd81b10cfa 0x8643618729061a 0x1244246849507c2) (w 0xac423b838f149a 0x17e4173842f087e 0x1e9c3d486450bee 0x1e940ec87670f42)) (q (w 0xe640e687b50a32 0x146c0ba8ad895db 0x1c4054879f11b6 0x105c03c87070bbe) (w 0x1624204840f0822 0x194c32b838f149a 0x2bb42ff86170c32 0x14e41cc85590aba))) (q (q (w 0x15dc2bf857d0f56 0x15b451187ad0f5e 0x1e940e681d90f52 0x1c654287a30f6a) (w 0x194c2d38a8b0a39 0x190432485ff0c32 0x7640e680710f5e 0x1c63da85190f4a)) (q (w 0xf441ff8421141d 0x1d2c0398409081a 0x16fc3d287b509da 0x185c1c78619149a) (w 0x15b41cc855d15da 0x15dc3d585c90a72 0x138c52787a30afe 0x15f40e6851900e2)))))) (q (q (q (q (q (w 0x16263d481d90f5e 0x162420a85171559 0x1ebc2bb87ab0732 0x13942f187a10f4e) (w 0x1e8c3d287b509d2 0x76403884e3149e 0xa0a2c4c519039a 0x75416582cf01de)) (q (w 0xdbc19f834d0cfa 0x29343cf821906e6 0x1b0c39486af0622 0x1e6c28f8491092a) (w 0x1d9c3d087a71606 0xb9c32086190bc6 0x293c3d185890c92 0x1ed427284e909c6))) (q (q (w 0x1e940ec851900e2 0xe645554589839a 0x145c1c086cd1542 0x1e8c3d78589082a) (w 0x138c27284e9149e 0x178c3d087a700e2 0x73428c87b50f4a 0x162603680a280e3)) (q (w 0x27fa2efc5bd0cc5 0x22cc383c38f0b76 0x14e42fb8767887e 0x1ebc2bb857d0b92) (w 0x1c430a86410f52 0x1c60ec81cd0a32 0x19e228cca010e95 0xa444f6474b8166)))) (q (q (q (w 0xa444ea879a8f43 0xcfc3ce833104da 0x564394879f0cae 0x1c40e6817702ae) (w 0xb9c52088a50a32 0x15f432086490bfe 0x7340aa84bf0f5e 0x55e3da81d900e2)) (q (w 0x290228cc0e702e5 0x138c3d78155097e 0x76403881cd02ae 0xf1427b852282af) (w 0x12fc0ab86150c82 0x7640e6807102aa 0x97c34486a680e3 0x55e53a838e82ab))) (q (q (w 0xe3a0e6c3c50c81 0x28ea0ecc8b313b6 0x1372353c1710266 0x16dc53c479d9596) (w 0x37c0b947a5871e 0x1ea637e86688f4f 0x1eae2b881b10ab5 0xa023d6c12f02e1)) (q (w 0x1bd430747af8542 0xfcc4a3460f8d82 0xabc22b860e8deb 0x111c08284848f6b) (w 0x276e30b85f691b7 0x1ed632c87b50ca5 0x28061c18389098d 0xcd2507c3c9098d))))) (q (q (q (q (w 0x1aac13f4a23852a 0x293610285949483 0x29e2527c44915d1 0x28da53ac3890b76) (w 0x28de332866107f6 0x2a162bd830b0c85 0x170a545c2f90cf9 0x22ac3d24aab8712)) (q (w 0x2ab632d86408f4b 0x190256cc6210c89 0x189a574c66107f2 0x2bee3218aed88ce) (w 0x63203ac3f700e9 0xcca57ec027018e 0x11641544aff8422 0x53c0ee822307da))) (q (q (w 0xcf41b8414f82a2 0xaa617f87cc82a3 0x19ea1f6c2130669 0x2b0a22cc1370272) (w 0xaac32b4b0185f2 0x19d2581c34d06de 0xe3a584c25504ae 0x16c2585c50b0a0e)) (q (w 0xbdc1b74b0d87d6 0x65a588c339161f 0xcd2589c25504ae 0x1db258ac3330566) (w 0x2c5e3e1800f001a 0x2c5a58cc1450665 0x11742fb4b178012 0xacc3324b1b88ce)))) (q (q (q (w 0x25062328940963b 0x2c7e26e80cb09ad 0x132e2658385099d 0xcc2267c7c3162d) (w 0x4f40b24b17852a 0x222c5784b2186be 0x18642fc4b238eda 0x3241974619851a)) (q (w 0x22cc26d4b258666 0xe3c23284da964f 0x2cae0d582489653 0x258a572cae50c81) (w 0x191a4acc9591592 0xacc1b44ac98bfe 0xcd2597c22f165b 0x3140c84b3185b2))) (q (q (w 0x17dc15b82969667 0x16ac32a4b358bfa 0x2ce6222893a966f 0x17f259dc4430bf9) (w 0x2cf622185f7056e 0x17f259fc21d11f1 0x2d062218b3d052e 0x2ca25a1c2111369)) (q (w 0x1224242894b077a 0x2ca64a58b28968b 0x9125a3c1c905c5 0xff42e34b498402) (w 0x2d2e1d0838e8b8f 0x67c0f3829d05bd 0x23e25a6cadd039e 0x20f20d7c1b7035e))))))))) (q (q (q (q (q (q (q (q (w 0x9e41654b4f91ca 0xdec2a088f896a3 0xf241df848696a7 0x2d5e11e831e96ab) (w 0x2ca25acc65d0bb9 0x2ca624484850742 0x13723b4c7690661 0x2d6e510844b08be)) (q (w 0x207a5aec45f0895 0x298c5934b5f836a 0xc7a531c38509f6 0x199a1a1c26f0686) (w 0x6ac4a94b618b82 0x2d8e29785ec92a7 0xa5a5b2c6151365 0xfcc15985a5064e))) (q (q (w 0x16de2db86610cc6 0x198c26983270b49 0x197c49143278cc2 0x199419484dc8b4b) (w 0xc9c2cb85990b4a 0xe3c1e48643112a 0x17e42fb80cd0b6e 0xa5a2cccb1b0c2a)) (q (w 0x16640d3854d064e 0x18542fc85f7019a 0x16e41ae8662864f 0x2254158854b0f02) (w 0xc9c322898f0c82 0x18542fc85f7019a 0x1f244888844864f 0x16961cc840c8b33)))) (q (q (q (w 0x5ca2ccc0930b31 0x16e607285b78126 0x5c2491cb5f0f7d 0xf6449f4b5f80f2) (w 0x2d9e04989dc927f 0x4d43af4b6980e2 0x1d525b6c7df16d7 0x16dc0384b6f826a)) (q (w 0x2dce06f85b696e3 0x21145bac399081d 0x3400486da96ef 0x243b84b799072) (w 0x7425bdc7d9001a 0x2dea0e8c2510ba6 0x11ac3124b7b801e 0x1dd25bec6670cc6))) (q (q (w 0x1fbc004800d001e 0x17e451988908fdf 0x2dfe20b851c9123 0x2e063f883990fd1) (w 0x18925c1c2b9065d 0x2bcc33049319262 0x2e1637e84d515e7 0x2e1e2b585cf0a69)) (q (w 0x9425c1c2b11705 0x188a5c4c1ed03ce 0x63417246239262 0x2e2e29e85f89263) (w 0x2e363b184a50e45 0x18fe242863f0bed 0x7425c7c4471275 0x71c1724b899712))))) (q (q (q (q (w 0x1c84300871c9723 0x2e4e02b83328e43 0x2e562e485cb0a71 0x1f125cbc6150cc5) (w 0xff42e14b998a5e 0x14925cdc6630cca 0x278c0844b9d8916 0x10941c74b9f890a)) (q (w 0xf240f5441f883e 0x19225d0c6430c8a 0x189c233838503d6 0x50c26e4ba39742) (w 0x124c31c4ba587ba 0x2ea61cc8a18974f 0x2c625d5c0370249 0x2d45584b1986be))) (q (q (w 0x1740a54ab18542 0x18841ac8662975b 0x2ec64b68522975f 0x136a5d9c427071d) (w 0xd843324bb5828a 0x2ee61008590976f 0x157a5ddc4e30ccd 0x124c5a74bbd8a5e)) (q (w 0x126c39a4b4f903a 0x12544134bbf8926 0x1cca5dfcbbf0e86 0xa725e0c809094a) (w 0xadc2f98bc3819a 0x2efc5e08816978b 0x2f0615b82dc977f 0x2f1e24183bf13c1)))) (q (q (q (w 0x2f263a084951049 0xb8c16e80c50539 0x14142e1866a9797 0x269c45245c38712) (w 0xefc324466b8706 0xa2c1984bcd8906 0x226e27c889a8517 0x4b25e7c94f0a51)) (q (w 0x2b8c1878bd181ae 0x2506256894097a7 0x1d25acc46b16b1 0x15342e2407580a6) (w 0x7ae2a581ea8b8b 0x1e02513c61b144d 0x41c5c84781801e 0x11be255846e9723))) (q (q (w 0x2d4a255c38710c5 0x12cc5e648638316 0x284e4708a1296a7 0x298a307c5470c1d) (w 0x23945d04a63871a 0x2f360d38bd29743 0x1e220d7c185035d 0x143c23747898a86)) (q (w 0x276627f89d888df 0x25525a1c00b1685 0x1f645bd495589fe 0x28cc31485f896f7) (w 0x29f60108a7c9467 0x52a5e9c1c715b9 0x136a5eac005000e 0x14bc2ad4bd789c6)))))) (q (q (q (q (q (w 0x2f6e1cc855c97b3 0x73a5eec2b305bd 0x212a5efc29d000e 0x32c2fe4be18732) (w 0x1a24358830097c7 0x2f961b286648d63 0x24006800f0df1 0x180440c4be7907a)) (q (w 0x10bc0674be9902a 0x2fb608182de97d7 0x199a448c2911121 0x71429c4bef8b7a) (w 0x2fc61488acd1466 0x177e2de86230bbd 0x2102311c4f70ccd 0x2fce41e88390c02))) (q (q (w 0x1be4454860116f1 0x2fcc004800d001e 0x944169832e97eb 0x34007819297ef) (w 0x1e025fcc5490012 0x11843134bfb850a 0x2164300885497fb 0x1ad634686b497ff)) (q (w 0x17da600c6010f99 0x110c4f14c038886 0x4cc098867a980b 0x301e071867a8263) (w 0x2882604c14509b9 0xd6c1994c0b87ba 0x54a606c33517f6 0x9c16f406380c6)))) (q (q (q (w 0xb7a607c291159a 0x9e01381c317f6 0x251a189c10f0625 0x30462428489077a) (w 0x2e6c5be8aab0c49 0xb8a555c2bd0c4b 0x1922609c0230042 0x2df260ac3c50786)) (q (w 0x138260bc6250466 0x41416f4c1987a2 0x30760e482dc9837 0x2fea5ebc42f17ad) (w 0x307e16f82e3038a 0x278a610c2790599 0x1186576862708c2 0x26ca576c3590661))) (q (q (w 0x17c49e49f993f2 0x704171405b80b6 0x30961058b249847 0x309e0078009031d) (w 0x1cca614c6150c85 0x1f1a615c0f501ca 0x1d02616c7b70402 0x1f4a617c8251386)) (q (w 0x1ef2618c72d01ce 0x30ce615872b01ce 0x1b5a008c00d0021 0x20b4006800f0012) (w 0x2de60078b78986b 0x212261bc1b50491 0x2d1261cc7cd036a 0xf244304b458886))))) (q (q (q (q (w 0xf0c4304c3b877e 0x15845e34c3d8776 0xe3c37a898910c2 0x136c4a5893d1876) (w 0x9641b846f58886 0x3106049840e987f 0x3d41674c438732 0x9140228b3e988b)) (q (w 0x17fc4b84c478492 0x25c631b888d0ab6 0xdba624c28d1539 0x9dc1684c4b85de) (w 0x313e0498248989b 0x1992628c0870cf1 0x314e40c87530a06 0x31562a7854b0c81))) (q (q (w 0x17ea62bc9370fe9 0x3142424c598522 0x3176040870e98b7 0x28f262fc4e50d81) (w 0x13943614a3d869a 0x12844e04c6189d2 0x317e2748c5e9383 0x72c631c0ff05c5)) (q (w 0x319e457836e98cb 0x19f2145c13d0515 0x2282634c2f305d6 0x2b1428d428b8516) (w 0x270433e8c61158b 0xdba635cb0106de 0x5d40554ac5958a 0x31be09c866c98db)))) (q (q (q (w 0x204a638c4c30c89 0x1a2c2d74c738afe 0x1494283841e8b5f 0x1a2e52289a70a52) (w 0x5ba63ac5cd1025 0x94263bc321058e 0x4bc44d4c798356 0x31f6078866c98f7)) (q (w 0xb9c4578c731851 0x31fe1298a3098e7 0x5bc640c3190599 0x32161fd89a69907) (w 0x2822309c4530c25 0x107c2954a098bfe 0x5ae234816a990f 0x149429384bb083d))) (q (q (w 0x322630a866488d3 0x234645c0f102e5 0x2c2409b81390cda 0x32361b7837118ee) (w 0xdba647c33f121d 0x91a646cc8d05d2 0x1ff46464c918126 0x1ef4646c7791016)) (q (w 0x20643f4833f0f46 0x19be2d3866e9927 0x324e63a8c930fa5 0x156c2af83b10ae9) (w 0xbcc0d682ca992b 0x92c0b682d0992f 0x6cc0d688629933 0x31be09b8c6e9937))))))) (q (q (q (q (q (q (w 0x6cc0d68c9d8cea 0xc7c1a18c99068e 0x3ac63e4343864a 0x327e100831e98fb) (w 0x2542650c9510a51 0x328e29385290a16 0x1f4c3de8c8d0fd1 0x204a646cc750f46)) (q (w 0x184c2f84ca58b96 0x1bdc29886138bda 0xba433a867d0d22 0x21c4b44ca785da) (w 0x92c122801704ae 0x32a644682cf062e 0x32a2655c33b036a 0xcec3bc880b0ffa))) (q (q (w 0x16441f385b09953 0x173c4088cad8b2a 0x202c33e86ef062e 0x32be19c87790676) (w 0x1654192804b0e95 0xb342e788110402 0x19d434881a9195e 0x32a40d981ad032e)) (q (w 0x203c19c833b0bc6 0x323440b88af1956 0x1e8c649864d0fd2 0x1de43e987bd18ea) (w 0x10da0d4c7fd1016 0x17b42f88603016e 0x31bc192474b8d7a 0x1a443a585310402)))) (q (q (q (w 0x325c0d981970cea 0x205413c82cd16a2 0x202c3fe8cab0352 0x31d43d187bd0ef2) (w 0x1f4c64683390676 0x6a645788170fd2 0x314a3a5c5031911 0x2dc629c5ef0bfe)) (q (w 0x9240ff80170cf2 0xbb41b58197048a 0x205413c8b5105a2 0x202c3fe81b50e96) (w 0xcec19b864d0ef2 0x325e19e87530672 0xb2c1b58b49194d 0x24b2653c2790676))) (q (q (w 0x24b602585930a06 0x24b433c80bb18a5 0x184c2988201064a 0x19d433e86910dee) (w 0x329c0d981ad032e 0x325c3a5881504f2 0x19343bc880b0ffa 0x1d4c19c833b066e)) (q (w 0x32340d4862b067a 0x1e8c3de87d30fd2 0x31420d4cc9318ea 0x7e41224531811a) (w 0x1a46066829683f3 0x290a3a5c5c91025 0x32144be492d8852 0x290e27b85270a4a))))) (q (q (q (q (w 0xb32628c1770a49 0x22ac2924c539866 0x1f4c44b8818990b 0x298412a8c6a991b) (w 0x1de440587fd067e 0x205c63a87a305fa 0x206464688090fa6 0x324e62f8b12991b)) (q (w 0x17825d9c4211765 0x31b2337c6430cde 0x22842648c13005a 0x13745e283db0c8a) (w 0xe3c56582931296 0x19bc2bf857d13da 0x1d4c5d981a9101a 0x203409781351316))) (q (q (w 0x225c17383230fa6 0x94c38785cb172a 0x20441008247120a 0x31d43d180930b92) (w 0x1f4c40c833f191a 0x99c3bd49059026 0x2e43d74bc584d2 0x2b7a3d7c323063e)) (q (w 0x10542044adf941a 0x1b2436183d7072a 0xec462f86e48d93 0x14bc5de855b192a) (w 0x2b7e19f8ade9827 0x1654609804b035d 0x9cc12b82550646 0x80464f8a6104fa)))) (q (q (q (w 0x203c408852f15be 0x1ff440985cb0b92 0x18ac19f88091016 0x1f4c63a87a3102a) (w 0x1fa44828c8d1032 0x2e8415b8ba2920b 0x2e8629785f095bf 0x2282524c2e71491)) (q (w 0xf245434ba381f6 0x304e3498c291912 0x1912636c8b30cc9 0x258431085850792) (w 0x18841598b9a8b0b 0xdc0944c8d8346 0x2a761448a9c992f 0xdba653c4510a35))) (q (q (w 0x115c3084ca98f5e 0x16c2308c6370c76 0x1bbc2d84a899512 0x165433e8cab87ce) (w 0x28143244caf9772 0x32ce3108b9a9963 0xc342bc84c50c91 0x32de63a87a2996b)) (q (w 0x24ac33e8cab1771 0x95465482730a5e 0x203c64f837104ae 0x6a416187791016) (w 0x32dc65287d30402 0x1f4c0498886994b 0x5cc00d8c6e9957 0x2c24049824b02e2)))))) (q (q (q (q (q (w 0x1de440587fd1956 0x32dc3e982010672 0x1d2c408864d194a 0x24163f48905194b) (w 0x19f4655c6e71929 0x329665287e8996f 0x2f2a65cc5311625 0x18845e54cbb8382)) (q (w 0x24ac2718a5e997b 0x32a41918913025e 0x2984100825704aa 0x17243d1880f1022) (w 0xb0c40585cd0b96 0x205c3e9833f0352 0x32a640c87e91026 0x27b265fc9510a49))) (q (q (w 0xb9c337857f1456 0x964387842906de 0x20441008c9104a6 0x17342e585c90f46) (w 0x32a419f89050352 0x204c3e987e91032 0x11a60bd84688cdf 0xdba337cca50cdd)) (q (w 0xbc43a6490585e2 0xa0e4cf82829457 0x245a4cfc4170a3d 0x2044ee4c9184b2) (w 0x286e1088a1a994b 0x3c004800d1261 0x514606493197f6 0xcc43ca8334981b)))) (q (q (q (w 0x19cc342813a8f2b 0x32a609789b08d0b 0x1f22660c08902e1 0x1c22661c4cf0afe) (w 0x2e41414cc5882e 0x9741b942838312 0xd5635a8354998f 0x4a235ac3991229)) (q (w 0xba433a4cc9806a 0x22404786849997 0x333e2c18648999b 0x1c6a01ec3cd0079) (w 0x24c03843cd882e 0x2bee57d864899a3 0x1322669c4930a35 0x191432184650792))) (q (q (w 0x335e037838e99ab 0x92a66ccc330b6d 0xaa43954cdb8126 0x24e439742a99216) (w 0x39c2db490b9216 0x309e0068c269273 0x1886310830f0c89 0xe3c66ec5bb0ccd)) (q (w 0x9a43c04a87950e 0xb9c4774cdf84ce 0xc24182893099c3 0x238441c493185be) (w 0x2316462832e99c7 0x2fba5bcc83916f1 0xbc43844ce586ba 0x24143e44ce78e3e))))) (q (q (q (q (w 0x17c2ce8aa699d3 0x2a9e0c682dc8b3b 0x1032675c36f0fdd 0x23543fa4ced8126) (w 0x33c642c875f19df 0x1d4a679c48b1399 0x1fa440c8cf5933a 0x1d7c1a9885899ef)) (q (w 0x33ee33686e899f3 0xdba67ec9170f9d 0x139c3614cff8696 0x6141254d0189d6) (w 0xd2c33e4d03830e 0x2cae59582e29a0b 0x24c2683c337121d 0x4d40b8493197f6))) (q (q (w 0x1edc3a680931a13 0x343609a89ba9a17 0x2cae0b980df1655 0x147c28d84151a01) (w 0x2db40b84d0f8d4e 0x2fbe1b18bee9a23 0x2a82689c2e71655 0x27343a74d15875a)) (q (w 0x343e0498d0e9a2f 0x5c468cc31b048d 0x18d268dc3710126 0x2caa68ec5470a86) (w 0x2a2c1b74b2b99c2 0x147c28d84151a02 0x347e68487509517 0x29aa690c4110815)))) (q (q (q (w 0x29ae329865707d6 0x2bb2691ccf906dd 0x3182576c00d17f6 0x3c0084d25947a) (w 0xd4c61f40118012 0x34a619b82389a4f 0x1f22695c06f02c5 0x2045954d2d93ba)) (q (w 0x34be06b81229657 0xb8a553c191154d 0x8fc1914d3183d2 0x243648688509a67) (w 0x344e0498d1306e5 0x14c269acd1b00e1 0x15fc44e4d378172 0x3e269dc3111a73))) (q (q (w 0x35c09340f98d06 0x2cae12c8b2a8d07 0x34f65848695037d 0x157a5edc1b517b5) (w 0x11433c4d3f8732 0x350e1fc81629a83 0x1d8a6a2c3570ef5 0xbc45f34a2b9456)) (q (w 0x9545454be7899e 0x2400786dc9517 0x200c438400f801a 0x218a6a3c78b1066) (w 0x8d40b14d498122 0x2d5c5a8436786ce 0x33444a4b5784f2 0x28a44ac5f70bf2)))))))) (q (q (q (q (q (q (q (w 0x1a608d8ae300d2 0x1ae208dcd310255 0x10540db8d318862 0x2ef423b83d507a6) (w 0x124c62185a515c2 0x37c5b84d4b8732 0x8a61148c2696e3 0x17e26a6c1b517b1)) (q (w 0x80442642c18582 0x16b45f64d4f8fbe 0x354624585ad8206 0x2112007c835001d) (w 0x12943f14d538732 0x355e27189c29aab 0x426acc30715b1 0x129442f40118e2a))) (q (q (w 0x35543964d5b8e8a 0x2164276875e9aab 0x1454434851a9abb 0x358649c872e9abf) (w 0x232a52bca5702dd 0x168447b4d638f02 0x1224015893a8b43 0x2c6c50948f785c6)) (q (w 0x359e2bf81f49acb 0x35a66aa89ad1719 0x1c726b5c38909a1 0x265c42a4d6d882e) (w 0x8044294d6f90b2 0xac5a64d718fca 0x215a6b9c79115ba 0xef42684d6f9ade)))) (q (q (q (w 0xe9a268c4850912 0x73a1d3c0290902 0x2f7c5e5402b8056 0x327c38c448193da) (w 0x2ffc5b14bdf8e16 0x24626bac855109a 0x125440949198a5e 0x12543e94d778e7e)) (q (w 0xf1c01f44958e5a 0x1c7a01fc0a30152 0x152c37a40a3810a 0x1bd614289f8878f) (w 0x29ca4e9c50513a5 0xae45ee49f9870e 0x177e0d185de94e7 0x1a2a2d7c5450b5d))) (q (q (w 0x1514544468b82ea 0x25a60c489689513 0x2b7a5eec19f17e1 0xe1c3354adf91ca) (w 0x186e30d89d28cd7 0x1a24e9c3c313f1 0x105c2d240698232 0x215c6ba88448233)) (q (w 0x117c1c48ace93f3 0x21c2567c8f10896 0x2f0c47b48718c06 0x15b42f04bc385be) (w 0x135c1498bac97e3 0x26b26bac5fd09b6 0x5ac2924d7981ce 0x10bc5da416b8a0e))))) (q (q (q (q (w 0x149c43c8aae8a0f 0x149425d8aba9af7 0x35fe27b85269afb 0x6426c0c4f71159) (w 0x124c3ea4d83851e 0xc52047d38fa6 0x1cfc6bc875e9483 0x1f526bcc8130fbe)) (q (w 0x206268bc7e51a2e 0x1d526c2c8290926 0x15541224b8d971a 0x32ee0cf8cba9b0f) (w 0x110c6ba89891425 0x1ae03583fe9aeb 0x215c40984931045 0x362e3e987e29b13))) (q (q (w 0xe442f889530abd 0x254e2428487085e 0x254a60dc28f1835 0x21a46b74d8d8a5e) (w 0x17ec23384d09b1f 0x111c46d8293020a 0x231e08288c689a3 0x236e3ba82ff0e4d)) (q (w 0x1cfa0e7c1e9039d 0x36463fa81e985fe 0x364e28a8bbf1ade 0x28cc566824f1351) (w 0xa4429e8b8b1122 0x14e437a8a32849f 0x25ca37ac291137e 0x25d2439c29110e6)))) (q (q (q (w 0x1e4406189950b42 0x93c439810b0016 0xf742ea45a19b26 0x364e4e284dc9717) (w 0x1f7c39f833f1429 0x16846cac7f510b2 0x14546c88d8e8b43 0xa3c08289669b1f)) (q (w 0x1b744e886f49b23 0x93c268896701be 0x168428a8d8f0522 0x25940ed44d19b2a) (w 0x13720edc0fb11ce 0x1d7c27181411716 0x1b7442c89cd0a36 0xdc22d0c4d103b6))) (q (q (w 0x317c51e89659626 0x17aa5c5c51b18c2 0x14bc271875f0a0e 0x2114426851b139a) (w 0x21645ff88550ba2 0x28444b345a18b42 0x18046c7c103090a 0x36563fd87f70fd2)) (q (w 0x36526cbc1031171 0x36226cac4930916 0x14545ff88551b1e 0x363e2d0848b09a2) (w 0x2baa6c6c1031b19 0x40c242884d085e 0x2ffc42a8d890ba2 0x16842458d8f108a)))))) (q (q (q (q (q (w 0x2a9a2d0c4d10a2a 0x1bd2448c1931122 0x93c0ed88910292 0x2e2a127c4d10b42) (w 0x2ffc31a85a18ade 0x1e2c4018859108a 0x35bc68e82fd05f2 0xb826c7c0710fea)) (q (w 0x35cc2424d9985ce 0x124c3378103090e 0x93c2688d8f0916 0x40c23d866e9ae7) (w 0x2ae43c44d8f81be 0x13a427286350caa 0x1e2c6b7891305f2 0x21545ff88451006))) (q (q (w 0x1f7c3fa8859067e 0xcfc3f04ab9849e 0x366e318860106de 0x367617280cd15b9) (w 0x2ef46cfc5d11099 0x36740d5884510aa 0x40c24284870722 0x2ae424584930cde)) (q (w 0x2ae612784d11ae6 0x353c1ee81430f39 0x2e2c3d786dd0756 0x1d7c12b8255149e) (w 0x2984580836f09c6 0x1e2c2f1851b139a 0xcfc41a88331006 0x35ce16180710fbe)))) (q (q (q (w 0x5d404a80650151 0x94c52786dd079a 0x298427184110ebe 0x35cc28d851f139a) (w 0x13443fa88590fbe 0x260a6b9cab9049e 0x122c249866f0206 0x13441278ab91ae6)) (q (w 0x26cc32e84dc849f 0xcc419a853900be 0xd7457644d1937e 0xa4426849bf8666) (w 0x2ae602f8d9289a3 0x2bb2664c3091991 0xcd24dfc9bf041a 0x2bb607d818f1666))) (q (q (w 0xccc198828f031d 0xc2401d85ac9ae7 0x60201dc9bf1166 0x46e184811b1992) (w 0xcca0c0c1031745 0x1cfc17f8ab91212 0x2e8e3fa851510d2 0xf7442680931a95)) (q (w 0x200c3c5881316b6 0x332642a800b1066 0xcdc3af8a8b06e1 0x1e2c55c83331632) (w 0x1c40e988331006 0x2132545c835137e 0x23745de835f14e2 0x121c094843b0722))))) (q (q (q (q (w 0x2a2c4b3848b090a 0x332417181ab039e 0xc245b8887310aa 0x93c03889bf1746) (w 0x29c642288350fea 0xcdc50a81db0e7d 0x1fd453886dd1ae6 0x29c60a386dc83b7)) (q (w 0x76e0ed8a8b8292 0x48a55cc5e31699 0x19ba5d1c0d502ea 0x33262458493090a) (w 0x73e0f281cf014d 0x79606181810e4d 0x103a6a5c4790cdd 0x1654049824b0aae))) (q (q (w 0xf441ee884d1a9e 0xcf469981508aaf 0x2db4699c75f02e2 0x1c42ab84dd0a06) (w 0x76c12787df0fea 0x50c6994557908a 0x4bc3ef87f500e2 0x19ba2abc1db0aae)) (q (w 0xf442228d339886 0x146c27184dd09b6 0x6042228cc89b27 0x60624988691b12) (w 0x32a436e85151b26 0x21140ed80710aae 0x155e4e4825083b7 0x272606f81031ad1)))) (q (q (q (w 0x1cf43a0852f1345 0xf441ee842f0886 0x140c0b784dd09b6 0x37c08189c91aaa) (w 0x364e6cb87269ad3 0x2a9c0cc819b0625 0x140c26d43139b26 0x49c4808122954f)) (q (w 0x364e6c4851a9203 0xb8c6cbc0790f4d 0xdc4173825304a2 0x26fc19b81c106de) (w 0x1cfa6d0c2110666 0x1b546c7845b10da 0x146c28f83e9080a 0x270441988030fea))) (q (q (w 0x12946b48d8890db 0x37c4d6817310da 0x21b63ef864d0a2a 0x22f400b80b50cd9) (w 0x26b427381710642 0x1e2c3af8b6d067a 0x363e3ef88331006 0x1cfc0ba80370149)) (q (w 0x116c1c7863905fe 0x363c0a686d5089a 0x14c1ed83cd1382 0x10441f484dd00b2) (w 0x200c28d851f09c6 0x363e02088351066 0x21544a9852f1b3d 0x363c2458d89168a))))))) (q (q (q (q (q (q (w 0x193428a8da110da 0x21b642288350fea 0x70439f8aed05b5 0xdbc00782e705fe) (w 0xa3c19b835906ba 0x1fd40ed824f1ae6 0x27d440942db8dba 0x138c26d842f088a)) (q (w 0x1b7428a81810a36 0x76c127886d05b6 0x76e0a48181908a 0xbf405a821b11f1) (w 0xdbc190832305f2 0x50c3af833d02a2 0x1f7c0b78171002e 0x1e2c3fa804103b6))) (q (q (w 0x60409788331006 0x65c00b8d4083b7 0xbf410d8171049f 0x5441b7832305f2) (w 0x4fc3af833d02de 0x1b7405781470fbe 0x200c3c587f503b6 0x215c0c0812f1066)) (q (w 0x76e06f89ac8303 0x2bc216dc5030ec5 0x41459c486d8526 0xc8406f887492a7) (w 0x17c243ac16f06de 0x1cba576c1890316 0x29a578c4a51b2a 0x36441894b39806a)))) (q (q (q (w 0x18d417e85a09a83 0x168630089971602 0x2dc60058b711699 0x331a6c7c5c90301) (w 0xc943b74cc785fa 0x24ea6cac1870312 0x8943c44d9f8f22 0x298458086350caa)) (q (w 0xfa42728601067e 0x324a6d0c51f0a36 0x298458089130942 0x34526d1c33f0b42) (w 0x95c5898b8b0d7a 0x146c53084e51602 0x361a6d2c4930a3e 0x2e9c31a8bb906d6))) (q (q (w 0x199433385ff0b4e 0x2e9e1008493066e 0x195a6c3c5cd00e1 0xdbc589863118be) (w 0x128419f8a611602 0x36a62e487f29b4f 0x2d6e02f800b16b5 0x141a57fcaff1ae5)) (q (w 0x146c2f5875109c6 0x1fc43f9852f139a 0x18040c085c90fee 0x2bac3f945078fee) (w 0x10bc6d5c5c90fe2 0x1fa43978103090a 0x141c2458493094a 0x6043fb87fb0c02))))) (q (q (q (q (w 0x20143c78c6a8a0f 0x2e2a6d6c60118d7 0x17bc1da88050f1e 0x347428f8dad0c6a) (w 0xbe41b8825704aa 0x2f8423b4b8b86de 0xcdc1368b8b1032 0x36b602f8333066a)) (q (w 0x1adc36d85a11151 0x25fc6d686d70306 0x136c26e8d1d085e 0x36b6038851b09c6) (w 0x36b46d7c5cd0301 0x2d6c1994dad8a0e 0x168436d4b5b9ae6 0x1b3c36b81830d6e))) (q (q (w 0x6042e48dac9ae7 0x21745d088529b5b 0xcdc1368b8b1096 0x10bc02f8333066a) (w 0x146c27184db09ba 0x36b42838d4100e2 0x6042e481810b9a 0x195c64983709717)) (q (w 0x202c5f48b01066e 0x36145ad87790ffa 0x2e8625084930a2a 0x30bc5f4c2691671) (w 0x356a6d6cb790e3a 0x241c5fa872117d2 0x10445958dad0bde 0x137421784e30a3a)))) (q (q (q (w 0x15c136828509c2 0xcc4106805f00a2 0x2e2c0c085150666 0x17bc63540518a0e) (w 0x10bc02f833504da 0x138c2a284db09ba 0x356a390c6570caa 0x212c42e88531b1a)) (q (w 0x95412b86310e42 0x14419b837106de 0x141c0388ba11a82 0x6042e68b8b0916) (w 0x1fca028c1810b92 0x146c2e484e31232 0x1b22283c7f10fee 0x62c1bd852f0cfa))) (q (q (w 0x310c40a47218be2 0x343c3ad47218e42 0x1c843c18801101e 0x10402f833504da) (w 0x6443b4472187a2 0x112c22687209003 0x1c8602f8b19085e 0x2cae38e8b390e81)) (q (w 0x17bc0c5837b10e1 0xe3c1d58b2b0be2 0x95412c87210876 0xcdc136837104a6) (w 0x17c0298333066a 0xbfc40089bf00b2 0x10bc4bf82f905fa 0x29d4456891b1a3a)))))) (q (q (q (q (q (w 0xfa420884db09ba 0x141c28d851f09c6 0x17240c0805100e2 0x36346d447218302) (w 0x1fc43fb87e90e5e 0x172440848018916 0x2c243658ab30a5e 0xdc41b7863105f2)) (q (w 0x1de440a880b066e 0x12742498b5b101e 0x1cf4081811a90e3 0x23745fd85f10a5e) (w 0xcc42ef88bf04da 0x9b45f6873c8237 0x18c42f585ef0a5e 0x46c19b836f05ce))) (q (q (w 0xdc2d6411b8916 0x35b44df88b30612 0x138c28a8839185e 0xec43345ad8a06) (w 0x14742d6811b105a 0x10bc22f84e30a06 0x122c28a84e109ba 0x2caa01dc5c9094a)) (q (w 0x26fc2f789270bb2 0x136c456842f0876 0x2f1c20885e08237 0x138c269865f0a3a) (w 0x94c12c86310236 0xcdc136837106de 0x17c0298333066a 0x21c46a0803b00b2)))) (q (q (q (w 0x124c25280711002 0x60402887210916 0x236a01dc1810b9a 0x43c1ee866f088a) (w 0x154c18087f308ee 0x241c2f582730a5e 0x1374361842f0d66 0x13941da857109b6)) (q (w 0x147c31a84e309d2 0x1fb43f389970a36 0xb0c57887d10c02 0x1463f887f70ff6) (w 0x168208dc03b16e1 0x214a180c9070312 0xc04269cd711256 0x29845808c928603))) (q (q (w 0x154e3c187db1096 0x1f8442e878f1b49 0xdd41d685530602 0x147c28d866f08ee) (w 0x35cc45443019a3a 0x46c18084450b43 0x136c26e842f07a2 0x144038851b09c6)) (q (w 0xe642a9411b8076 0x10bc23b8375075a 0x147c2718d1d09b6 0xc06038866f0a36) (w 0x137422283dd0b41 0x46c18089c509b6 0x46e01d805100e2 0x1f6c3f08aeb0fb9))))) (q (q (q (q (w 0xc066cd8657067e 0x17ac243862d10c9 0x214c3a2852f0206 0x138c180884b10ba) (w 0x122c27084dd085e 0x14bc6d187dc8b43 0x17ac0c4837b0a82 0x1e3c6d345ad920e)) (q (w 0x17663f08837100a 0x16b41bd85410aa5 0x366c18085d90bd6 0x134c42e43018942) (w 0xcfc6aa437b9096 0x332427181031226 0x1764180842f09b6 0x12942d083d106f6))) (q (q (w 0x1c9a1bdc4930cde 0x3324270810307ba 0x124c33788c7094a 0x17241bd44d38916) (w 0xec02880710236 0x3344fb40518302 0x6042e680508237 0x1d0448c873c80a3)) (q (w 0x40c6a5437b8e76 0x1e445a645a181be 0xade15b8b1c8b5b 0xbfc1bd85a10b59) (w 0x138c26d891b085e 0x1442e485070a36 0x219a1bdc03b0302 0xc4c5a681031ad2)))) (q (q (q (w 0x141e24588c70a2a 0x136c66485031391 0x19ba2d0c4930cde 0xdec24984a50a0e) (w 0x6042e680510076 0x14637a88908077 0x19bc1cc85531701 0x347423b83ad06ea)) (q (w 0x19bc249851b0a3e 0x110c0288daf00e2 0xec26d842f0892 0x11243828c5886f7) (w 0x14614880510662 0x272429c84fd1425 0x19bc221848509a6 0x14428d848b0926))) (q (q (w 0x1461bd84e30076 0xa442e484d10ed1 0xcdc12c8bde86f7 0x1bf404986650492) (w 0xb7c0d581cf04da 0xb9c26d807105c6 0x1640298b811236 0x11e406f847709ba)) (q (w 0x10bc1bd84430cde 0x366448d41cf89b6 0x1dd4268c18d0322 0x172420880df039e) (w 0x19bc249851f08f2 0x136c21784490886 0x60401d805106f6 0x39f))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,131953476337832),(8,810742502202146832),(19,68915671629080378624761991),(21,1035937327380496551),(23,62870636635062723996123271),(28,954875282531164297),(29,614091407983961818724626800737),(30,1049431081818857606),(31,435805674616520401644369838214),(40,623996741686974282867581853793),(45,133605092581515),(49,5435913577717680563729572114333706),(52,5050884557557899726109563908374667),(53,71334740861516989502693515),(56,1425454),(58,111611974123661),(63,56630217678855),(81,1116971880478531599),(124,118477903405421912725274630),(140,463924093771718670),(141,116010826260627),(152,15089733908563463725062),(167,1115162498626862568999740453831568170053509146),(168,35738087718941),(170,247603725700719154157431570448),(171,626472924366164552817562976456),(181,8301994203254759858316),(192,9150666050926625734753),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,99515601338502),(212,117660227911766),(215,2089335797133173826439968242941962),(221,10846928735012546469894),(222,10847144907794660253702),(223,10847144912192706764806),(230,1121530462131069129),(231,5030607100621357910911960772190305),(232,55012618834602977764950150),(236,9335174027361922941128),(237,10133921821),(242,55314075418151553732362264),(244,1080947481573335097),(245,1080992019110232231),(252,265738769448411174),(259,10994736874783114616842),(260,10994736881380184383498),(267,1053937981860438154),(276,1026919682966642856),(295,16616688715104353277841031299877453839),(319,11289668611578937106450),(320,282280554095039643588122443794),(321,282270278373146871828672757766),(325,529895163227562166648887623766),(331,837769598330101906),(332,1089973376620331187),(333,1089971177462849682),(334,1089973376486105234),(340,1116992773347090489),(347,139102986346675),(352,1094498966950027442),(365,1139547059998621724),(384,2810223327230622275735240226180935241899188271),(385,614054529363309102598229131288),(393,9150553435094935224454),(403,9335174031210683580598),(417,2535548808413768866215935795871778),(420,702630265642000443),(426,2515266397298923014271456770277404),(435,5111711970866114490478215791067284),(445,626471111014310582080238895258),(448,14794739153262386675778),(463,1094492920508293259),(467,14564253847),(476,129207381745803),(483,133606300901530),(486,131951059804241),(491,1486246156249423882),(502,1058448728716075162),(508,125359158403281),(527,1026944424327389329),(539,1522263958689046546),(540,1522279351851835410),(556,15089733922307694616582),(560,9298262528113656627335),(564,1026944424863801489),(566,121508719665298),(567,9335146994218279608473),(576,599232499111769452597506064552),(586,7896044216647773003834),(597,9298280542513911234761),(613,1117015867454570648),(615,819754099772031030),(616,42041297949942162331831735830945923137),(623,1139539913106481325),(631,247617025508219547944967749660),(652,5838675982),(656,9335137994166656245969),(664,14942159963120948363279),(665,194621209395299),(666,16242262243),(668,15705358563),(669,16242229475),(670,1859759),(683,792729753094504470),(697,1621353597059530792),(698,1621361843598065704),(706,626472924366146514227314466984),(708,53199119357155448965939336),(716,1080990366620311594),(718,15906463915),(720,5132063711458826708681858491359321),(721,8670992143371883397274),(722,56630687957006),(727,32947139636544433371283490),(728,1639378441399271468),(731,385046),(732,3691372569),(737,626471413208890032881357258924),(738,1135037413930541228),(739,1135039063399309484),(750,1135041812513849533),(751,9335169527061702738093),(771,616564265785070719723181252782),(773,563016481123033141),(775,297140974714950986839901093940),(776,112434676561689027270869044),(777,112434676557185976996626482),(780,1121529913046163637),(781,76473524289237686672859340),(784,1139547609419391129),(785,139104060448956),(786,626472622208523650349258932396),(787,1135041812513849524),(788,1135043461982617780),(799,75264598406562216347639958),(807,32887555836044991548041888464164121765243184095304),(821,1085491218744606873),(822,14351864145614343323654),(823,14362820694),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(827,2312442300355490579888528234397714),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(833,65288783476248604570755222),(834,163425615864559321056148537350),(835,3350811),(836,14499591230488700059682),(837,1026944420635943057),(838,14794739135668052885538),(839,14499591248083033849922),(840,950361788171845811),(841,1139547611231617208),(842,3186983),(844,6241755206),(846,3350823),(847,3186987),(848,2150183021712667094620374800023562),(851,15089828501748160110606),(852,3186995),(855,3350835),(856,2028399433919380983149711151349784),(858,463924643527843887),(859,80273610948675),(860,2028448957264014187361744988487686),(861,14647165200672710262850),(862,3318099),(863,3318109),(864,14942313105852063088706),(865,15052993570294320398402),(866,13623754766),(868,8275485592711739674375548742156298),(869,3187027),(871,80273610948709),(874,307039356319737415769300418588),(875,1035908187906162790),(877,1089951383434608754),(878,131951194357894),(888,702641815480746012),(892,1116972981198831736),(893,1053922586415644778),(894,136355885244595),(898,136355885326525),(899,626472924476876542457211945160),(932,837771247530205330),(933,15772336214),(947,76473745663681218561597640),(948,76473192009122789901680778),(950,819735405792378934),(952,837749804301860922),(954,80273610948672),(955,66526292623385),(957,963869287847886934),(960,1026919683100868776),(962,35738087784477),(964,2454431560583041301546289728946210),(966,626468390156340608628134658222),(970,9298001285247925452954),(972,1135006073687965820),(974,1026931779137937562),(976,73450729886136926427529384),(978,626472622208501129055070486728),(979,1237006),(980,76473708738656327737770163),(981,544992186337779753),(982,1269774),(983,2312442300960211771139970346336296),(986,20771621605574722358532351492748804162),(1001,8265105217604838694970),(1015,98967590600768),(1072,133605160050886),(1073,29922832695026112912244742),(1076,1117024664016846937),(1077,1026940026482163865),(1078,133605830877331),(1079,133606032556210),(1081,73450729886136376067539078),(1082,824194469963718682),(1083,133605428486346),(1084,1026940026280878283),(1085,463901001410535466),(1086,1094478076094898346),(1087,1080949676838461499),(1088,101167351095319),(1089,1040450275608043655),(1090,1080956830509482038),(1091,481917598943272974),(1092,66526963753040),(1093,1094477525801844870),(1094,544971292731129894),(1095,562985691509096496),(1097,118211527385238),(1098,9003105606937009922230),(1099,68723839295544),(1100,121504357154880),(1101,1026944420837302426),(1102,1121523864993988761),(1103,1139547611231568050),(1104,963850593868234838),(1105,55314591967526261657600136),(1106,1085491219751575712),(1107,86322065752122),(1108,1134987379708313724),(1109,1139536065151606984),(1110,16980418780),(1111,1117010367546572857),(1112,1040432131183337622),(1113,139103523545288),(1114,9150593984536427307062),(1115,1117015865104793657),(1116,824241204979908742),(1117,1121496924475826326),(1118,14315123807345938333762),(1119,16980418748),(1120,16309330098),(1121,846779546229497995),(1122,8633923006042299809964),(1123,118761685704851),(1124,8634085096041432768608),(1125,1139547611231699122),(1126,9335174030110500782264),(1127,1139547611231748312),(1128,1121524414682021974),(1129,1134992872366907451),(1130,68723839205405),(1131,8486340029205837258813),(1132,8929061886975671803965),(1135,7563885732483294199948),(1136,16309330130),(1137,1035930179346415643),(1138,16711983288),(1139,842274297670213779),(1140,103366643826845),(1141,481918149437284378),(1142,4612167936026263920666),(1143,35737886384145),(1144,128656954572938),(1145,1135037413930401964),(1146,102816753819802),(1147,8486470663287348846742),(1148,2028404384168011861222355525255174),(1149,2170465435547780508135207559380998),(1150,544998782736703544),(1151,481917598876090382),(1152,455612715245090992391564951686),(1153,1117021357562339383),(1154,66524816048183),(1155,563016481592983602),(1156,12684107832),(1157,136349642858551),(1158,9150639005139001606187),(1159,12415672380),(1160,463901001343385614),(1161,563016481593065532),(1162,463924642386993199),(1163,66524816007216),(1165,9335043359741414219832),(1166,1139544862318485724),(1167,1139536064144818376),(1168,118211057508499),(1169,8486511180284925698087),(1170,120960373448851),(1172,517946946456313882),(1173,517972787932512298),(1174,1085491220019650705),(1175,463901551636135983),(1176,68915671624570731414888598),(1177,1139547609687875765),(1178,9187451427388851503174),(1179,1080943079768596527),(1180,5838856217),(1181,1035946125889290374),(1182,133605092835482),(1183,129207717437594),(1184,1026944424931434711),(1185,129207717478605),(1186,118211594215559),(1187,1026942225639637192),(1188,118211594494102),(1189,14094540954),(1190,1103507267595632840),(1191,1026944424662982860),(1192,1121521666642092236),(1193,1035946124077326470),(1194,1139543762403958971),(1195,1090000867967975594),(1196,5111783787408652626005325860470984),(1197,125359426871496),(1198,544999332425170969),(1199,1053968764360220736),(1200,1139547610493149365),(1201,75264635363109006095352008),(1202,122105197422659253173608482),(1203,8486326530506415587462),(1204,2028404386284037923462673126735878),(1205,8633918497494601515146),(1206,1085492869623087313),(1207,9298280542513307254996),(1208,601675432936124829964601581606),(1209,1094477526070509718),(1210,1094477526070542490),(1211,1085497268139327537),(1212,123709823721632),(1213,139104060407869),(1214,9335169527061367455961),(1215,1053958323832209555),(1216,1121530462131003561),(1217,133605160050838),(1218,139103993176218),(1219,8412683683694915035271),(1220,133605831188693),(1221,133605831123098),(1222,139104597319868),(1223,136905573990569),(1224,851278746333962378),(1225,5838684185),(1226,1094498968359362743),(1227,563016481593032760),(1228,1121520016703504534),(1229,128657626120396),(1230,68723839270941),(1231,6510280721),(1232,1080987620124303517),(1233,34760565358550211042435099),(1234,109412682498185),(1235,1026944424662892697),(1236,134702725243050),(1237,213009),(1238,3959660566),(1239,1026938926702100680),(1240,385050),(1241,1099011914909311159),(1242,8929066404872709161106),(1243,180241),(1244,122105935463580980715520070),(1245,5838921754),(1246,10402586679),(1247,76472970648196653763477643),(1248,8120967241),(1249,66526963793945),(1250,14831853656),(1251,35738087735325),(1253,56630755123222),(1254,68725987016733),(1255,69519986937908556828139654),(1256,1269782),(1257,1135044011537080521),(1258,30790016974873),(1259,563009333223759931),(1260,1139539913509281979),(1261,1121529913046376658),(1262,5838921742),(1263,5838921745),(1264,1035946675981140168),(1265,118761685926023),(1266,1121530462130856089),(1267,47832514355250),(1268,616567892894588977933727752392),(1269,1121520017039089872),(1270,8486331036855090659496),(1271,9187451394952519974969),(1272,14765604891),(1273,130307229155533),(1274,56630755123282),(1276,76171477310785264868442162),(1277,1121530463808970968),(1278,616566985978818295483183276236),(1279,1139547611231781084),(1280,1117015867454570701),(1281,9187514500331140169928),(1282,14563418204),(1283,14832836705),(1284,134704335314994),(1285,9335174031210750705864),(1286,134698563764284),(1287,9150634522432981614804),(1288,116010490167411),(1289,9298276039463033012434),(1290,66524816048153),(1291,119305132736616),(1292,108807751447820059793752134),(1293,846779546028187787),(1294,6510166033),(1295,9187514494833447813320),(1296,115462278439051),(1297,1094477525197996179),(1298,14026547288),(1299,139104530301141),(1300,14831853648),(1301,9150404801458388541468),(1302,562985691509047338),(1303,118761684860945),(1304,35737819283481),(1305,9298276039463032750258),(1306,119303924539474),(1307,9335151511563212128465),(1308,9335151511563212128460),(1309,15089828501748159987722),(1310,123617277192009961460531234),(1311,9187573055923462873301),(1312,1338782651207984607975840436797446),(1313,76473708765682324487798937),(1314,123708816728209),(1315,123616539322239865447612450),(1316,12416589889),(1317,12507189738243388162054),(1318,481939041164943371),(1319,133605428011155),(1320,1139531665762771132),(1321,8929070911221921120426),(1322,101713214709789),(1323,120952185348118),(1324,1269777),(1325,1121529912979284173),(1326,1040449725516931207),(1327,14765211723),(1328,68723839295536),(1329,139102516641946),(1330,1237018),(1331,73148646126798443791212718),(1332,134697892724818),(1333,2535588434585796994196948690468930),(1334,259998239548003133278107533346),(1335,6510313549),(1336,1080966725309120646),(1337,103916131229846),(1338,9335169527061703000269),(1339,14764564507),(1340,9335169527061367455956),(1341,103366643630131),(1342,118211594018951),(1343,14462706768234112671750),(1344,68725986951245),(1345,13282200732404309229640),(1346,1121530463137489065),(1347,76473450448206100000374941),(1348,37480722140563735033741346),(1349,131953945960582),(1350,98410049232934),(1351,10402324505),(1352,132505916817612),(1353,1121521666105204940),(1354,112434676561689027271131220),(1355,1139544311555875029),(1356,1085497268138287153),(1357,972895730301067417),(1358,1139544311555612853),(1359,118761685434439),(1360,12470512452569527910470),(1361,123615616849935886723506194),(1362,116005389664343),(1363,139102315061402),(1364,2454458794962264474872131665592386),(1365,5132063722038993922395282962063532),(1366,9335174027911947329752),(1367,1089992070465749194),(1368,1378133375638200343),(1369,12470521474612927840340),(1370,58830449516621),(1371,7932924198948072251536),(1372,569508639874179046496250413171),(1373,8892357587952868163744),(1374,284758249370278387237243076642),(1375,9335174031210213744855),(1376,5436432410),(1377,68723839270965),(1378,4612231007314788229180),(1379,1121523865061089449),(1380,1121523865061097589),(1381,125359158263965),(1382,1094477526137757862),(1383,8929278091646307811466),(1384,8929278094948869767372),(1385,9335043359741414219801),(1386,972895730502123655),(1387,68725986951197),(1388,1139547609419415733),(1389,1139544862318362829),(1390,8929061901822569136274),(1391,623997044361407791257462661287),(1392,63227757641747),(1393,1121521666105114777),(1394,76171514204269013838307544),(1395,32989308600349),(1396,76473745668182069678473425),(1398,7718191139),(1399,824256598410534972),(1401,139104597278893),(1402,53332488675353),(1403,3691200537),(1404,15906521293),(1405,9298280542513306992820),(1406,116009685147786),(1407,6936818045462168944774),(1408,68727597441077),(1409,68725651284021),(1410,13556752411),(1411,1094478076094898330),(1412,117269494144196338226946082),(1413,1026944424931295389),(1414,1639378441399312428),(1415,35738154868761),(1416,35738087759897),(1417,122105197422654854925770786),(1418,102816485294234),(1419,1094478076094660755),(1420,139100771664029),(1421,133605831155925),(1423,14765605011),(1424,76472675500278829288685715),(1425,73450582312183234219262006),(1426,103366643761299),(1427,1139536064144801946),(1428,8523422700980447428758),(1430,1135011021960085660),(1431,1135011021960126620),(1432,6899906535768877908119),(1433,98416425255046),(1434,8966135548799832473746),(1435,563013732276863021),(1437,133605831139506),(1438,133605831139509),(1439,16616688737389691836617105506075492358),(1440,8966135551548611543186),(1441,8929066404873044705419),(1442,1094500068206264470),(1443,1040432681274695830),(1444,481917598943272998),(1445,8523422700980582056135),(1446,599232499111764944048062873734),(1447,1031447472318914647),(1448,517946396499173414),(1449,1121514518809747640),(1450,128107534688406),(1451,34758831188952601950822447),(1452,134706416558269),(1454,1089992620221554834),(1455,1171482),(1456,1139531665762648237),(1457,522480785875066930),(1458,9335174031210079281335),(1459,5838921775),(1460,11677655095),(1461,131951864799259),(1462,131953878859803),(1463,1008892084880891931),(1465,1237039),(1466,56630687907854),(1467,1080990360245190670),(1468,1089970077414260850),(1469,837768498281513018),(1470,9335169527061367193780),(1471,6510313489),(1472,126458199072832),(1473,102816753819818),(1474,9335169510015111635099),(1475,1089998668676251814),(1476,55919534564749182701256838),(1478,9150593952648576835612),(1479,8966153565944704819334),(1480,968374537145409671),(1481,846779544618786955),(1482,1974499),(1483,1139547611231781052),(1484,8486321992267675230262),(1485,9335151511563211866284),(1486,123709823385689),(1487,7969961829223346929810),(1489,55616380669045303061651592),(1490,129207381500043),(1491,344402311548310322555118065367459662618671),(1492,108807751447820059793875016),(1493,65289410570967669760229521),(1494,914332989407846546),(1495,1139547610761617589),(1496,8892357587952868196564),(1497,1085492868750647441),(1498,120960373448861),(1499,1139544860908757149),(1500,486447590205251631),(1501,139104060145757),(1502,517972787932479526),(1503,1117015867252736089),(1504,1103483076057931942),(1505,599232500181689616621871988886),(1506,8892294512816187121750),(1507,1049465171511795922),(1508,8929233021562488823895),(1509,8929061902373466046630),(1510,75263159357832243644145800),(1511,8412728725739174199456),(1512,65288783476248604570755208),(1513,73146875099735434166681735),(1514,102265051635847),(1515,10335526995),(1516,517972787999858726),(1517,468430991934283823),(1518,623996742166819330510323900585),(1520,1135033558256771143),(1521,1094498966211616915),(1522,76473561092627450245251228),(1523,74960116241692341310070841),(1525,6567734527056520831059),(1526,968375087236792473),(1527,1139543211641249949),(1528,1085497266528452713),(1529,1135043461781430389),(1530,76171477310752275358351477),(1531,465521978879489530049099808910),(1532,124806650757288),(1533,8412557571359201657000),(1534,1135041812513841332),(1535,1135040163111444597),(1536,9150404784419448447030),(1537,134156727894231),(1538,133605160050823),(1539,123615100178949695544115210),(1540,120959836577949),(1541,129206710657163),(1542,8412557571358597644445),(1543,1094477526137757831),(1544,8412710711340798935190),(1545,76473745663674069051441309),(1546,136903225057464),(1547,626472622208523650349258932401),(1548,14094123083),(1549,968376736571383955),(1550,1040432681274720431),(1551,69823878640316744065187990),(1552,517946396499173398),(1553,828762948495548566),(1554,846779546028318867),(1555,1026919682631098536),(1556,1139547611231748280),(1557,117657945169943),(1558,8633913996085943459883),(1560,963872585039691799),(1561,117659959230487),(1562,1035926881885814886),(1563,463901001410535438),(1564,9150620988537844391975),(1565,133606300901577),(1566,133605092892873),(1567,35738154819601),(1568,4966629423),(1569,56630687907887),(1570,47832514355238),(1571,136123914136696357036982884273683326713862),(1572,1139544311555645621),(1573,35738154885145),(1574,265742617134940179),(1575,3221610534),(1576,1013430876934217881),(1577,7896026202246511779890),(1578,16711983320),(1579,131951059410991),(1581,972895731106341011),(1582,963849490866233359),(1583,122408351372412926619615298),(1584,123315045737123898500644930),(1585,828762947891437703),(1586,1040432681274515591),(1587,9150548930941524910140),(1588,123617129618052973334986786),(1590,1139544861445783740),(1591,14351864159359312551942),(1592,1121530462734844057),(1593,76473524172115505299767353),(1594,14362730582),(1595,270248417060904986),(1596,792729753094307879),(1597,1026944420837302299),(1598,14351864157160289263626),(1599,97311141584921),(1600,2250768520160596942870),(1601,274752016621166614),(1602,9335079445721628868768),(1603,68917073743777711762178193),(1604,1139547611231649980),(1605,3691102215),(1606,9335174029561348661427),(1607,101713214709819),(1608,544971292731105297),(1610,13282196221657587449894),(1611,65289410679054060817121425),(1612,2029367053930761338907),(1613,245128752427198072621331791882),(1614,2028404386283927211470834052063238),(1615,481918149437308975),(1616,9187505493131415617696),(1617,9187505493131415257245),(1618,47832447180817),(1619,53332220223571),(1620,1269807),(1621,15053083652733704405030),(1622,13429788190844796633130),(1623,168797834445712715574075383027014320848930),(1624,1121523862912901212),(1625,76473745650166568704188588),(1626,1121523314298642585),(1627,2434144198313054525625848377425954),(1628,2028404388097315963414624241598479),(1629,8929061902373466005673),(1630,626472924550667999259517182118),(1631,9187505493132220924064),(1632,213003),(1633,9187527987488173162550),(1634,819734303528853558),(1635,66524815892497),(1636,7748470262960195641433),(1637,960671696029278924051612762146),(1638,19949415999091713996111887),(1639,1121515067961442473),(1640,1425423),(1641,66526963794007),(1642,75264635291046463315312792),(1643,8412670170694258139277),(1644,117659959230511),(1645,3154460710),(1646,1139543211641512124),(1647,8892357563211104788625),(1648,101709188030481),(1649,15369650290),(1650,1139543211641364653),(1651,9150404794861318774800),(1652,1080963974247751740),(1653,810742502201458744),(1654,5369282607),(1655,131949784334365),(1656,138554572505136),(1657,119305401016349),(1658,7895909093814806519864),(1659,1135024764311224376),(1660,1135039057962213437),(1661,13466420430076284846086),(1662,9297978736459637071920),(1663,35737886433309),(1664,123314123386407213708361757),(1665,3154403342),(1666,1012665177679282903948303024157),(1667,12685090881),(1668,3959660558),(1669,837769596718465071),(1670,47832715681821),(1672,131953878859790),(1673,100609676410927),(1674,102158438011449572642660425),(1675,9298167921731196092474),(1676,2250768515762013560846),(1677,35738087718959),(1678,8121000024),(1679,85766202417166),(1680,14026358798),(1681,1135039057962213432),(1682,20771215915288153484462613428554760226),(1683,562985690703568913),(1684,8707655931444491026493),(1685,66498483964537087903039633),(1686,131953609859086),(1687,55617266144289887205113992),(1688,156546505898354161178027518096747805097990),(1689,963872581751488559),(1690,95661874176048),(1691,122406174435908355400884239),(1692,9187564034427402395801),(1693,1121528812796190873),(1694,138851822372180542020913183647253517320198),(1695,56631426211878),(1697,564566249851307184059699069068),(1698,64684505060910222651138134),(1699,72538648572195291275821096),(1700,245127845548352407913040568330),(1701,963872580744921110),(1702,4243233079294842822703),(1703,1080992565912002603),(1704,532378296750379157181982376025),(1705,131956831084615),(1706,9150422813660022513722),(1707,121504155836441),(1708,1139547609419407541),(1710,1135039057962475613),(1711,1117024659184558172),(1712,83568722706479),(1713,626472924476817994559859818664),(1714,9298276039463033053394),(1715,75264524430413293931511944),(1717,9150593986187239162008),(1719,9298276038914215706680),(1720,9298212957725321977899),(1722,623996742166783317106601943196),(1723,1080981568514433113),(1724,1080981570796617880),(1725,599231896087867831312828760224),(1726,8892357587952867737753),(1727,139103322112160),(1728,16980418785),(1729,842273747645841542),(1730,9298167937122211668057),(1731,1974318),(1732,1117024664017354841),(1733,9150593984536695742522),(1735,9150643532928488882273),(1736,69521167570066619963170950),(1737,9150666047630170923100),(1738,12482535450),(1739,1237135),(1742,8929174493463661822102),(1743,69521167552047272040751238),(1744,20771641890458694820800526217441140770),(1746,170161290346347790728073634579533760159778),(1749,8892366535221691695168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c33784430b41 0xdec0e784e30a36 0x173401d80510302 0xe41e7403b8302) (w 0x13b448940398b02 0x1b6c454877506a6 0x5140a381490de2 0x1fec276875080a3)) (q (w 0x35c44e6875c839f 0x73c46983230402 0x361c28a8d170a36 0xdee0978143039f) (w 0x1adc36b81831b41 0x1dc436d88a90eea 0x60c09f81ce8307 0x60e028812f06f6))) (q (q (w 0x1fec3f988ed0ea1 0x234c19141cf8fa2 0x73c18087e51ae2 0x2994664842f1b0e) (w 0xb820e7c143025e 0x1dc44548775191e 0x73c0f28191031a 0x124c252866f118e)) (q (w 0x60402881830916 0xa02028cd8f0076 0xc4c45041838436 0x37c27184d0831b) (w 0x634249816f0a36 0x4bc0a381490eea 0x259a028c0510076 0x2e9c19141cf8b9a)))) (q (q (q (w 0x1dc43ba86d70402 0x29945a641e58df6 0x273a180c5cd025e 0x14401d83010192) (w 0x2f8a028c1810b9a 0x124c52b43018192 0x21cc26a818d01be 0x14e401d89950292)) (q (w 0x1adc6d2418d80a2 0x22a43b887750d9e 0x124c097837b1b2a 0x1bf45c28be48627) (w 0x10bc23c80df039e 0x79402e814309ae 0x124c097851b09c6 0xec2f18313153a))) (q (q (w 0x19bc29c80510302 0x1cba0c6c18d00e2 0x12946aa8b8d02a2 0x178408182530a36) (w 0x196c6088c3b187a 0x35d427184ff1166 0x64402e814309ae 0x2cec601899511c2)) (q (w 0x60428a818d0886 0xec02885390602 0xee6c781810b9a 0x146337849313e9) (w 0x2d120c6c4351a61 0x84419a41cf820a 0xc4e147876883cb 0x135a1bdc4af18a9))))) (q (q (q (q (w 0xfd4557443587b6 0x52426e44d18712 0xefc1d444d387b6 0x154e22289248a0f) (w 0x25f221ac4351335 0xfee257894f07f6 0x2e7a2c0cc33059d 0x6d444645a1822e)) (q (w 0x253c22189428b5b 0x176625388ad0f4a 0x18b61c4843f1335 0x190232dcb4b10c1) (w 0xeec241465f941a 0x1ade1f883de8d67 0x372367c0c101b5 0x376092812b0576))) (q (q (w 0x1ee215dc90b0f71 0x1b5e04987f1186e 0x2b1a378c2f1112d 0x6c416746f58afe) (w 0x3143a446fb85e6 0x1c9e1868bec8e43 0x17da3a4cc5512c5 0x1eba3b8c6410ac2)) (q (w 0x5ec294477585de 0xe8c4c34791884a 0x200617c86748fcf 0x22aa432c10715a9) (w 0x21fc3fa4867895a 0x21fe154837290e3 0x2442448c2a906dd 0x6d438448a98126)))) (q (q (q (w 0x316c5cf48c78e2e 0x194036821691b7 0x2376108818e842f 0x2782470c2f112e1) (w 0x1922476c45f08ca 0x6d43e4490b9492 0x2fe46b14919908a 0x2e44082818e924f)) (q (w 0x243c5a3418f85ca 0x1c1e4568706921f 0x1f124b1c39908f9 0x27f24b8c80f13ce) (w 0x31545d885230712 0x128c36149878b92 0x2f0432249c9893e 0x1aa4e7cbcb060e))) (q (q (w 0x8645bc406b8b7e 0x524598825093ef 0x38433d49fd8422 0x114405d86b89493) (w 0x6c0eb8b3e8d73 0x92412380b30092 0x2b56153817302e2 0xdc2575c0071b3d)) (q (w 0x5ba56ac37315aa 0x2c607081110162 0x19241df81eb05c5 0xefe25b830d090e) (w 0x45406c8bb30149 0x58c08f80ac822b 0xc9258ec06f15e3 0x2b4c3a04b2b8402)))))) (q (q (q (q (q (w 0x122c25c84bb10b6 0xed454a4ad388ca 0xbe433e86f70d86 0x246c1f4825504ae) (w 0x193428f851b06e2 0x122c3c78805106e 0x11943328337089a 0x2a56569882508ce)) (q (w 0x2c4c3658d150d81 0xfa41b782f71612 0x1d0428f851b06e2 0x216c54984bd102a) (w 0xcdc5698825152a 0x201441b88390cca 0x11341c4848b0f1e 0x14aa232c46508ce))) (q (q (w 0xec3fc4a95934e 0x2cbc0ce81d095a7 0xe4467641d1965a 0x2cc62978850965b) (w 0x309a59cccfb0b61 0x1f7a59fc311061e 0xd741994b4b865e 0x2d6e13c87de969b)) (q (w 0x2ce25b8c6e90b61 0xc8a102c20503fa 0xaea59cc227043e 0x13dc56842bb8552) (w 0x2e2e2848a74970b 0x6ac038820319b5 0x5e42924b8d8ba6 0x2f1c3204b9f8a1a)))) (q (q (q (w 0x32124fdc9fb1743 0x16cc4cd48a5914a 0x1b1426b45b38b76 0x2ab655685e08d8b) (w 0x2e9e26b83d1081d 0x2d825e0c1ab189d 0x142c6954bcb86ba 0x19ac5858d7c8a17)) (q (w 0xcc07f88a297bf 0x228e0a2866e8067 0x2f8e4098bc50159 0x1a2a5f2c35b1a89) (w 0x5140d4468b901a 0x27e04f8d4297d3 0x30be03c87a70249 0x2b4627cbb31025))) (q (q (w 0x664095806503da 0x35406c880d021a 0x4360ba8035185e 0x313c05683cf19ad) (w 0x9409581ed03e2 0x30bc06c810d0042 0x43601a8175101a 0x1ff43bc880b15a9)) (q (w 0xd7c4794c2f8fd2 0x178409085c902ca 0x131a62cc19d03ea 0x7c41e4812301b2) (w 0x172410b833283e3 0x27c0568c5902be 0x28040f881f50242 0x359a090c03502ea))))) (q (q (q (q (w 0x94c40981210622 0x8401187a3185e 0xd4345880d012e 0x8603c8be90352) (w 0x48603784210159 0x2b402785cd0131 0x27c06c8bb2809f 0x5d4406804f02ea)) (q (w 0x4340108be9006a 0x3540b140219026 0x99461787a2809f 0x8603c802104a6) (w 0x2aa04fc09315a9 0x5d44098bc5144a 0xd40cf868b1012 0x28a40b2410d8042))) (q (q (w 0x2ac208836f066e 0x5d409682e703da 0x1fa401a868b1012 0x434245802117d2) (w 0x3644068c4e82bf 0xa41e741f182be 0x1bc0958199071e 0x2940f681ef00ca)) (q (w 0x36406a81f10156 0x84086848b02be 0x8601a8175101a 0x292014ca0717a1) (w 0xe3c01b810d989e 0x2284106806107e6 0x5840b380d901aa 0x845f2880d00da)))) (q (q (q (w 0x1860ba88a30352 0x35c0b080650515 0x2f940ba88a30ef6 0x18603081a90042) (w 0x58403688f50ef5 0x845f281751146 0x1b43bd80290352 0x2f94404816502c2)) (q (w 0x1a2c45181a90042 0xa6030802d02ea 0x1dec03681151025 0x84406802901ae) (w 0x1b4086402982ea 0x203406c80d70ef6 0x281c092410d82ea 0xb4014810d02ca))) (q (q (w 0x845f2880900c2 0x5d434588a30352 0x492030cd970053 0x584271809d140a) (w 0x1a2c404817502ca 0xa40d4802117ca 0x10445f1406180c2 0x228204ec02d0a3a)) (q (w 0x59c271809d1726 0x35406b877b00da 0x2f940148be900c2 0x5d434588090042) (w 0xa639980218352 0xbbc32484c30e65 0x2b8c349406185ce 0x1d4c1778028813b))))))) (q (q (q (q (q (q (w 0xa63de88d506e6 0x1e42086c0cd0535 0x11a445581158982 0x586619817282bf) (w 0x32ca0ccc2a30ced 0x26a433141f18346 0x784536420d86b2 0xa2e0bb8bde842f)) (q (w 0x1c3a1e4c2c51929 0xdba1e7c0211922 0x1ccc17789c9147a 0x13a427687530042) (w 0x1ef43fe87791016 0x199468386448843 0x341468046638c3e 0x27041b780210ea6))) (q (q (w 0x198c40b88af177e 0x95c12a84211032 0x1e8c3fe87791016 0x10a4404880d1766) (w 0x108624584e31026 0x245c40c8663102d 0x2ecc3de84210052 0x122c28e84e3101a)) (q (w 0x204c21488090a3e 0x10863f48c750822 0x198e0148c5d186d 0x19de40a8d4d1021) (w 0x171647985c509a1 0x17140d1823714a5 0x6a42d3859103ee 0x172c40788110a5e)))) (q (q (q (w 0x171640985c9102a 0x1fa404280290e1d 0x17142f08253186e 0x203c33b856d1032) (w 0x17243de87a30b96 0x2f12014cc751026 0x2140fb870f041a 0x94c2ed8c37048a)) (q (w 0x8362e5880f036a 0x20222e2c7ad09b9 0x171427184f70a3a 0x163c1e884070802) (w 0xa410685e10b4e 0x20445de852f0352 0x19dc2b68815036a 0x1ef43d185cb101e))) (q (q (w 0xa663a88130b92 0x21412482590fd1 0x6d401484210e1e 0x204c3de85cb101e) (w 0x4c2014cc750f46 0x8360b8817301e2 0x2312210cc730051 0x24240d487bd151a)) (q (w 0x31240da877b0842 0x172c2e48b95101e 0x204c3de8c750f46 0x10863f481a90052) (w 0x171619884d50bf9 0x17122edcbb30bc1 0x2e5440781b5151a 0x199c3d188af0b96))))) (q (q (q (q (w 0xd742de85cd172e 0xa440987bd0842 0x15fc63344218352 0x20622e2c7e91026) (w 0x2f9467b4677933a 0x130c4e688088d17 0xbbc32287330916 0x1a2c1738791915e)) (q (w 0x1fa42e28be50ea6 0x6a421088190f7a 0x1e443de45c5866e 0x1a2e3f484211032) (w 0x19542ad858b1151 0x17244078811036a 0x20643de858b8b96 0xcdc2b688130842))) (q (q (w 0x204c6c385c50bfe 0x1fa421086768b8b 0x19dc1e787528cef 0xb321e7c7e90f7a) (w 0x2c4c0b781731a6e 0x202c6198b0110fe 0x20643de87fd0ef2 0x22bc3f488170842)) (q (w 0x1c3c0108cf48cef 0x1de6210881911de 0x22bc40b83cf0ced 0x59a1e7c8131b0e) (w 0x2b2c0398169023a 0x1d4c1c78733028a 0x1fa4345845d05de 0x9b416582e70c8a)))) (q (q (q (w 0x20343de85f90bee 0x18643bd857d0b8a 0x204c2bf80290352 0x198c1b5858a823b) (w 0x108440c87bd0ada 0x16022c5c8d11026 0x17fc3f4858b0ef2 0x6d43a58539023a)) (q (w 0x234440985770f7a 0x4764098d87079e 0x1ef421086631031 0x844e68752879f) (w 0x192440487330916 0x205c173806105de 0x108440c888d0596 0x1c3c3de81b5023a))) (q (q (w 0x1fa413683cf04b2 0x860108cd8879f 0x1c3c12c8c5d0491 0x863de81b50042) (w 0x26741738cb1115d 0x1fa4010875309da 0x8608e84211032 0x28cc030877919b1)) (q (w 0x8440487e9172a 0x108408e87bd079e 0x2312010c8130052 0x68c2e48b950582) (w 0xa44098021051a 0x203a010c23b0352 0x8640980210b96 0x204c01085cd0f45)))))) (q (q (q (q (q (w 0x5c0fe88f88043 0x5bc0b88323008a 0x123424886c28053 0x88415688f880c3) (w 0x2c408881df002a 0x560b9811306e6 0x2002058c6010ca5 0xdc41b7825b04ba)) (q (w 0x106420d88bc8223 0x47625685d88227 0x6a626b8bad09b5 0x1b720efc95b13d5) (w 0x2bfc592825b8292 0x82c498428d838e 0xab60e08835051a 0x306c17f895d1025))) (q (q (w 0x17fc15e87f510ae 0x1cfc5cd81f10dba 0x84c1058c270422 0x70441a828d055a) (w 0xd74007428d838e 0x70414682ad86b2 0x3c15c82de851b 0xb060e0883517f6)) (q (w 0x21641948a5505bd 0xd6c3af87f5051a 0x2b7c4fc43598582 0xdbc17382df04da) (w 0xd644ba85d1066e 0x724160822b0fea 0x71c57f42c1851a 0x32412d43598582)))) (q (q (q (w 0x1b7212dc1c706b2 0x309209ec13d0282 0x94c67741418582 0xf3e105875f17ee) (w 0x1541e7825b05bd 0xa3442c81410dba 0x71c1ac813d0582 0x2fec4618a70827b)) (q (w 0xb040e08835027a 0xb8c09ec1c706b2 0xb9c1b787f48283 0x2bfa12dc141066e) (w 0x96e12d80050292 0x2a22146cc1713f1 0x242431242c187ce 0x50417387f5050a))) (q (q (w 0x25cc2e885d313f2 0x9421acc26d027a 0xccc146812f16be 0x27e41ac820b06ba) (w 0x4f44b985d30ba2 0x1c6a146c28504da 0xcdc04b833314b2 0xdcc129836f04a2)) (q (w 0x3c10582e70fea 0xa140a0828d0616 0x4f412d828f0dba 0xc14184800e8283) (w 0x4f40a082e484b7 0x10c00a836e827b 0x1e2c401817302de 0x63a00ac7f51066))))) (q (q (q (q (w 0x1e440982510422 0x37c00a81730936 0x4f416a82d705ce 0x3c39f885703da) (w 0x8445c1414184b6 0x204c24d8014851b 0x5041468b83031e 0xb5c17380df10ae)) (q (w 0x96c39f813d05aa 0xc1c185800e8283 0x242419741418282 0x82c09e82d505ce) (w 0xcd20a0c7f50282 0x63e09e80df13a2 0x23c4129807913f9 0x17c4217837102e6))) (q (q (w 0x14bc19b813d01be 0x21542e8884d108a 0xca413685d30fea 0x1fd2146c18f0522) (w 0xcca16bc25306e2 0x37c146835993a2 0xbfc00a428d827a 0x1cfc409849b0fea)) (q (w 0x2ccc07f8107002b 0x84442b80df05ba 0xf3e146813d0282 0x1b7407d8c1b0029) (w 0x215c06f83cf038e 0xa3409e81410422 0x272c2458934802b 0x17f2146c3990a5e)))) (q (q (q (w 0x21541488acd15fa 0x174c29e8845051a 0x540a0813d01be 0x41c36e428d909a) (w 0xa3440943cf820a 0xa362e8813d079e 0x21142e88b631099 0x17fc16e826d10aa)) (q (w 0x155a20cc141159a 0x174c20c864303de 0xa34108813d01be 0x155a00ac141002a) (w 0x20d400a8bfb045e 0xa34108813d01be 0xd6200ac14105ba 0x4f406f80150422))) (q (q (w 0x8440c74015851a 0x5409e82d9051a 0x1f8c17887d0802b 0x5064ee87ca827b) (w 0x213a0c7c2790649 0x65a146c7e11692 0x32740b842d98672 0x3c417482ed0676)) (q (w 0xc960b9837306e2 0x31f419083390ce9 0x31bc665435982da 0x25a41ac816f059a) (w 0xcec1768089011e 0xc961b88373064a 0x2c0a3897f11e1 0x10660ba8baa86b3)))))))) (q (q (q (q (q (q (q (w 0x275220dc9a10855 0xf2c4a3442185de 0x1e922abc123024e 0x2c1225dc4bb0982) (w 0x232440f44c187a2 0x160611d85d48aef 0x162e28d8bd708f1 0xa3c14889d1159d)) (q (w 0x1c42e8810701be 0x32fa2e2cd8316e6 0x17665858a4502f2 0x42a284c5091795) (w 0x1c5a085ca9315c6 0x1fc4425875b1a4e 0x198e6bb88228ca7 0x190c0858b5909a5))) (q (q (w 0x8bc3c081ef0c92 0x52457f8d9713fa 0x14142828f0522 0x1c416a88e50b8a) (w 0xf3441141ef96e6 0x14033803e879b 0xc2c2bf8afa807f 0xb8c60f8ade80cf)) (q (w 0xa443c0830b00ce 0x309a033c1ef050a 0xc822e2c1e711ea 0xb8a321c16f1102) (w 0x2fe443741ef83de 0xa444ba822b0b8a 0xb9458382b903ce 0x1fda0f3c29105be)))) (q (q (q (w 0x8ae3f987f116c6 0x2ec22e2c031014d 0x5fc0564677929e 0x19de27b86768d17) (w 0x1c3e1c2861f18d9 0x23c202818d08ed 0x1cce68086a70112 0x1c620f7c1ef05b9)) (q (w 0xb7612c884d0bb6 0x176e1c2843b164d 0x1d2e1c78a9310c9 0x70e0e1830b03dd) (w 0x35fc23383fb1af5 0xb40bf43fb8a4a 0x1c7a3a9c0a9014e 0xd7c47447798106))) (q (q (w 0x17de30a85f68f23 0x364230dc3890c35 0x13fc53a47a3800e 0x1ff600389528f7b) (w 0x1c3a285c1790a15 0xff4268470f871a 0x1f9e1c187e689a3 0xfa189c00b0625)) (q (w 0xe342ed403f833a 0x202662a8ae48bb7 0x1a82405c38511d9 0x150c10b46a1830e) (w 0x12ee26184ba842f 0x1ae201cc3850071 0x5d458e46b986f2 0x6361bc818c901b))))) (q (q (q (q (w 0x25621bcc3850835 0x61c102441b98aa 0xb7612982dc840b 0x2b1a362c8b30d89) (w 0xc2c171856b074e 0xea1d3c57b038a 0xe1c3f3403b8c56 0x161618385848af7)) (q (w 0x47201cc4270071 0x414575411d895e 0xde61c483788fcf 0xb721dfc103077d) (w 0x12dc60242dd9062 0x7960a481e4902f 0x18e2437c0f512c5 0xd1c59b48818576))) (q (q (w 0x19de21d86769143 0x2aec20e845d1521 0x1752451cd7f115a 0x30fc38545d584a2) (w 0x230e39085fa915f 0x1e023b8c6170ee1 0xd9c0b248c9856e 0x1cb417f87e286cf)) (q (w 0x111c14a85fc91a3 0x23b65498ac691d3 0x1e02479c2a10505 0x232c64489ff046e) (w 0x4f609e87b691eb 0x1f243fa82f110ad 0x1cec497872a91f3 0x322411b89fe925f)))) (q (q (q (w 0x24d619f8c4a9263 0x1f924a3c0fd019d 0x234e469874f06a6 0x85a30ec61d176d) (w 0x2b6c4a749538f12 0xdca4acc8ad1762 0x2d74270495d85f6 0x5d44d2496389ba)) (q (w 0x1f124b4c0a9014e 0x1744038497381ea 0xe7e1ee839e92ff 0x12124d0c9510c91) (w 0x234c3e849a5896e 0x30c0c985fc9353 0xf7424284db1666 0x275643b844313c6))) (q (q (w 0x11e423b839912e5 0x147c20a8c6092e7 0x89433a49f98a36 0xdbc0ee86591606) (w 0x86c350465986e2 0x1a86190831f0092 0x54a0a7c3b3029d 0x1a0433e80d30446)) (q (w 0x21ca069c3810d86 0x30143374153981e 0x226a111c48b0926 0xfbc2774681828a) (w 0x328c21285d889df 0x107c2148378884b 0x2e7c4bc894c86f3 0x253c1bc48738a1a)))))) (q (q (q (q (q (w 0x31c21bcca45179e 0x1d64455494d861a 0x18544c749798a1a 0x264e4c9866e931f) (w 0x1c22321c2e70c85 0x27f60b780f51356 0x2b524ffc98f124d 0x1e2c419880318ae)) (q (w 0x23e41b74a258fea 0x15ac03c85d49453 0xeec1e2817105a6 0x55c4a88523182a) (w 0x137c28481a50a6a 0xccc09785bd0466 0xd74333822d065e 0x137c284899a8467))) (q (q (w 0x199c116832f0dfa 0x13dc579823306ba 0x21f411686228467 0x3192116c35d0466) (w 0x12446804233861a 0x2e3a169c51d0a3e 0x178c255432f800e 0x2c240fc86748777)) (q (w 0x24420fcc2e905da 0x31320ffc1ff0116 0xfac2c740ef81de 0x75c2ad44df87c6) (w 0xae4493450983c6 0x3224349898f18aa 0x914162888e8ad7 0x175619f8201193e)))) (q (q (q (w 0xd92311c8950c89 0x2a744988c8916ca 0x1f7429787da86cb 0x22565cc87c690fb) (w 0x15d24c7c20110f5 0x163435a45758dce 0x29561cc840f1222 0x29f252cc6a30411)) (q (w 0x222c1f64a6d8886 0x45608a895a94e3 0x14722b5c9310ad5 0x254466a4a7d882a) (w 0x1a4e30a809d0d26 0xd4c422857d0cbd 0x256c425875b12a2 0x20b427b84f909ea))) (q (q (w 0x7cc01e465f89c6 0x7ce1868c62807b 0x1c5637f87150515 0x1c74416c08115a9) (w 0x9644164a8d900a 0x2a4622e8124905b 0x2a7642583530eb5 0x2f4a464c8ad1191)) (q (w 0x94c6944abb800e 0x34ba566c37306de 0xff40b34305860a 0x2a42039c0730472) (w 0xac243423988c6 0x25e04b807087fb 0x278a231c8d306dd 0x3fc55d4a919aca))))) (q (q (q (q (w 0x300c382833281ff 0x2b6e22184db166a 0xe14254843d13c1 0x1ace35989e095bf) (w 0x120a323c8c30c8d 0x120e549838f0ee2 0x5cc0b7807d18dd 0xde60bc837880fb)) (q (w 0x21cc0b5806d0b85 0x14342938a45083e 0x19f451e8b0e82d7 0x32722e1c8370f1e) (w 0x256c6be47719622 0xed44a9466b8cd6 0x18ec157822108b6 0xfa41b783730c72))) (q (q (w 0x20143c7851b0a3e 0x1d0425287f705fe 0x230e2818c0890e7 0x16ac589895d0cf9) (w 0x20143c787b51606 0x1ed63fb87b1106e 0x2b6433e857f13ed 0xb9c17d82f70c92)) (q (w 0x5a217dc8370f1e 0xe0c06d83df00ca 0x140c54385531812 0xa7c1a58761028a) (w 0xdcc19b8b130e1e 0x1ed442e82fb06de 0x17244e486c1109e 0x122c24f84a30826)))) (q (q (q (w 0x20143c7851b0a3a 0x1d043d88839106e 0x21cc42a885b0fee 0x1c3c57a88148e1f) (w 0xbec42e470f8e82 0x1b0458987b506e6 0x20dc402878f1392 0x122c42d87f70f62)) (q (w 0x164a17dc4a3093e 0x80417d83e307d6 0x147458885c9109e 0x215438787e10a36) (w 0x21cc3fb87410f62 0xe445b9848685f7 0x1ec404987b1081a 0x122c5e48517102a))) (q (q (w 0x273a251c2fb0a2a 0xa343e582e70356 0x1ec43fb8a3106e6 0x1ed61b587ae8e1f) (w 0x21746ac8bef16f1 0x1ed41b7889711b2 0x1fdc41b87cb0dea 0x11c2c94953862a)) (q (w 0x9dc00b8a8910c6 0x24441678897192a 0x254c17781b50596 0x172c34488470dc6) (w 0x1e3c387825504ae 0x80418a885b106e 0x1fdc3d88b11109e 0xcdc66e885c8e1f))))))) (q (q (q (q (q (q (w 0x254e3fb836f112e 0x95c4a982ef0f69 0x8043fb883704aa 0x21723dac7b1109e) (w 0x298419b88d9150e 0x2a4c25987b506e2 0xc543fb88390952 0x217465e86648953)) (q (w 0x1f2c19b82e70356 0xdc41b9828d14c2 0xc543d887f71462 0x1ec42328ad0851b) (w 0x1dd444b44658fee 0x1ed4232885d067e 0x12a4146825504ae 0x216c41b82010e1e))) (q (q (w 0xa363d8884f0fee 0x20dc40285c313f1 0x1ec412b82550fee 0x16e43e544658fee) (w 0x10bc4fa881511da 0x15fc2f085b30b76 0x21744998ce516f2 0x94c2e5884708ca)) (q (w 0xa343f0885b1072 0x1ec428f841107d2 0x2f040f7446589c6 0x28c41b987cb05ce) (w 0xfa414687e108ca 0xbec27184a30a3e 0x21cc42d87410fee 0xa3642a85c90f62)))) (q (q (q (w 0x257217dc4150d85 0x1e3c546446584ae 0x1fdc38e8259106e 0xa3614687b10947) (w 0x19b458482f719fd 0x20541bc87610266 0x2b540b880e101c6 0x20e404985b71272)) (q (w 0x201441b882d0e3a 0x1d0414688250f1e 0x19aa146c7b10fee 0x96438e885502f6) (w 0xa343fb87b11072 0x20dc402878f013e 0x283a04fc7f70f62 0xcc18481f501b2))) (q (q (w 0x2b4182806d16f2 0x5d404f802d0046 0x5d45784023851a 0x1b6c01180aa8067) (w 0xa340ba80d5023e 0x1b04226838e8047 0xbe40918b13006e 0x59419b836f05ce)) (q (w 0x50401980650046 0x21ac571881510b6 0x16dc06f8839101a 0x1e3c4028ad504a6) (w 0x24c0b8812f106e 0x104414681750f62 0x138c28f84150826 0x1fdc04f88250a36))))) (q (q (q (q (w 0x49c68381648047 0x1b401c8b788067 0x2ac056838f004a 0x5d441c802d0242) (w 0x2de42df83fe8073 0x16401b8035071e 0x1b6c03280a9015a 0x35406c80d70072)) (q (w 0x104427180230066 0x209441c851f0a36 0x94c2db80df10aa 0x20dc3c7880515aa) (w 0x1ec40498171025e 0xa340ba87f7013e 0x1cc0ae806a8047 0xdc01a838f16f2))) (q (q (w 0x2a4056805700b2 0x2ecc01c86db00ca 0x20e406a80d901ae 0x2b2c019403982ea) (w 0x8c24580390832 0x2154146883902ea 0x2b5412985b701be 0x4bc41b878f100a)) (q (w 0x1fdc3d8809302e2 0x3441a580628047 0x1b0c6808b130cfe 0x104c09886790cda) (w 0x310420583ad003a 0x4cc05982550126 0x195c22b80d28067 0x157a01ccb0306a6)))) (q (q (q (w 0x299a02bc24b0b1a 0x1f2c1b782e71aa2 0x15c0d781b50696 0x172c01b884f108e) (w 0xe442e88b30b92 0x147453e84130802 0x1384271845f0a36 0x1f8401983d109ba)) (q (w 0x8c3b081331a12 0x95412b812f0166 0x24c2db8ad502e2 0x20e441b88050f1e) (w 0x1fdc412810f0f62 0x215404d828d013e 0xdba011c7b10946 0x13b44e68ad7029e))) (q (q (w 0xe62ce86668067 0x11ea02bc0e51905 0x18e28f8173080a 0x2722035c4e31235) (w 0x173401140739492 0x72401d402390aa 0x32041b7409b838e 0x126c48d409f82de)) (q (w 0x18bc1b740a985fe 0x34604187a6815b 0x268a069c5d30f3d 0x10bc26e80d787a2) (w 0x4bc08fcaa70a06 0x9d421985f08243 0x1ba4375866d0d76 0x8940f085b11512)))))) (q (q (q (q (q (w 0x9141d880470032 0x16541f38bd90496 0x172439f40198a5e 0x5062e5873e808f) (w 0x29d20a7c3290ccd 0x114432b415d9156 0x9cc3588789067e 0x228428485ed04f2)) (q (w 0x265c30085eb0c6a 0x8c297815d0e8a 0x1ce439b87310e4a 0x71e3a1873b07c2) (w 0xcfc3d782011b0d 0x78c39788a105e2 0x178c39b86390c6a 0x1ce44a7873f038e))) (q (q (w 0x1cf4396848b095a 0x12bc3a18141008e 0x7242ff8c028393 0x1cb40e385390e8a) (w 0x11c39e81410e7e 0x12bc2568739129e 0xb7c15d41c98916 0x9b417385fd08fe)) (q (w 0xcdc2458c9f0c72 0x256433387290bfe 0x72445585bb0b9a 0x12b4245872d038e) (w 0x11c29c873d129e 0x1cfc25787430282 0x54a0e3c739094e 0xaa4173899508fe)))) (q (q (q (w 0x25642ff872f0c72 0x122c455815d0b9a 0x11c29c894f095a 0x1cfc25787430282) (w 0x54e0e38739094e 0x23da0aecbdd0f41 0x14bc2f5842f16e6 0x18e4173815d0046)) (q (w 0x1d0c39e873b0e52 0x122c3a188810b9a 0x11c0e3873f0282 0x24ba0aec4af02a6) (w 0x173413687290576 0x180401189b30bf2 0x1d140ae81c98bfe 0x14e439f81c702a6))) (q (q (w 0x12bc3a180470282 0x14e40e48742808f 0x54e12c86fe8283 0x138c291842906e2) (w 0x20b20aec0470cae 0x1bfc39b87310e4a 0x5741a9872306f2 0x173439787390e52)) (q (w 0x5062e487450282 0x148c5d8843d0d65 0x94c61d85e082bb 0x244c2d3802306e2) (w 0x138c4ad842313ae 0x1cbc19f87430e72 0x5060a0872d0e8a 0x71e5d8843b0d65))))) (q (q (q (q (w 0x11c39c81410a46 0x1ce40e389ea8283 0x1ca20e3c141008e 0x260c06f85cd0b6e) (w 0x71c4ad84ab008e 0x172c0a080470e72 0x11c27b8bb08283 0x1b120e3c1410e72)) (q (w 0xe1439c80830876 0x148c21486ff0822 0x11c0a081c70a0a 0x50661e895a808f) (w 0x225a0e3c50d0a49 0x19220e4c33f13de 0x11c39f41e38e42 0x7d629e8c02808f))) (q (q (w 0xd0a13ac3270045 0x2a4c32d428d8402 0x8a182c50109fa 0x2aac5cd43099676) (w 0xd0e0418708864f 0x3a639f80e90f91 0xde627b88a31149 0x325220cc0e5008d)) (q (w 0x13dc26d44238dc2 0x10f62b68bd88867 0xc8222bc5fd0045 0x8a22fc34104e6) (w 0x1064615447f913e 0x138c1a986588833 0x12a651180228947 0xdc2197c32f0045)))) (q (q (q (w 0x12ae3ef87f510e2 0x16ba04ac09500e1 0xba435044ad844a 0x8a276c1dd04f2) (w 0x178c14e44438886 0xa261448022853b 0x8a282c5fb0045 0x178c31345378a6e)) (q (w 0x16fe44580228b67 0x8a29ac5e30a69 0x178c14d45c38bea 0x17d630a80228537) (w 0x112a21fc43f0045 0x1124011444b8bc6 0x111e22380228893 0x8a2f9c5f30045))) (q (q (w 0x178c14c42918522 0x17e630b80228533 0x8a14ac2950045 0x24f401142938526) (w 0x14ee2f1853a8bf7 0x8a2fec5e312dd 0x284c01146159316 0x186e30d80228c2f)) (q (w 0x29e2313ca5b0045 0x28fc011466b8bc6 0x1aee54b80228cff 0x8a237c46f0045) (w 0x289c01146c59312 0x1bae43080228db7 0x2aba37fcabf0045 0x178c4aa470f8bc6))))))))) (q (q (q (q (q (q (q (q (w 0x1ca62f189d28e3b 0x1e92398c7670045 0x178c4be47418bc6 0x1d9e2f18a748ec3) (w 0x8a3bacb1b0045 0x2d04011478f949e 0x1e8659e80228f3f 0x106a3d2c5e315b9)) (q (w 0x1864011441b8bc6 0x1ec62f18b428c33 0x8a2eec5e30bb9 0x178c40447b59646) (w 0x1f862f18b588f97 0x8a31fc63f0045 0x232c01147f7962e 0x20265198022900b))) (q (q (w 0x8a406cc050045 0x178c5f948159806 0x177e2f185de904b 0x2fd241bc5e317fd) (w 0x26cc01148398bc6 0x213e5cb8022908f 0x2df2230c5e308c1 0x178c31248558bc6)) (q (w 0x216e61480228c4b 0x8a42ecb350045 0x282c011405b80b6 0xf1e1e3802290c3) (w 0x8a439cc3d0045 0x178c4ab488b968a 0x228e61d8022913f 0x8a452c5e31485)))) (q (q (q (w 0x304c01148ab9912 0x23662f18a529197 0x1202476c5e31add 0x178c5e144818bc6) (w 0x24f62f18cba925f 0x1342436c86d0045 0x178c3de44d18bc6 0x254e2f18d9c8f7b)) (q (w 0x8a0e7c1cf0045 0x18b401143018602 0x21de43b80228c5b 0x8a32dc65b0045) (w 0x178c53348e191c2 0x255e2f18b8a92ab 0x8a4acc5e3170d 0x178c567495d92ea))) (q (q (w 0x25d62f18b8492df 0x8a2fbc5f70045 0x1c1c01148cf919e 0x25f62f18bfc8e0f) (w 0x2bea04ec09d0045 0x178c11549898bc6 0x79e0f380228457 0xfea4c5c5e31369)) (q (w 0x178c25d43fb8bc6 0x205e40b80228977 0x8a460c8c10045 0x178c4b1499593b6) (w 0x24c6498802292c7 0x8a493c9270045 0x275401149a393fe 0x187630e80229367))))) (q (q (q (q (w 0x8a47ac8f50045 0xe7c01142238446 0x23a64748022873f 0x8a349c6930045) (w 0x178c55d44838906 0x191e3238022936b 0x8a07fc5e301fd 0x29c4011456b8ad6)) (q (w 0x260e4c18022939f 0x8a086c5e30219 0x2a4401146238c46 0xd961b2802293a7) (w 0x8a4eacadf0045 0x29b401149db95b6 0x5760ae802293df 0x8a0fac1f50045))) (q (q (w 0xc1401141418282 0xc162f183268047 0x11a2193cce70e19 0x21c43ef4115822a) (w 0x178e2628c9688d3 0xcca438c17511bd 0x23c23fbc7f711ba 0x98400648df8886)) (q (w 0x14bc2c849f784ca 0x327c15785ee93ff 0x67c2c24a0b84e6 0x1f6c6a687b68b0b) (w 0x9e41154a0f8fba 0x35343dc4a138f72 0x2caa511c7f10fe6 0xaec4cb4a2784f2)))) (q (q (q (w 0x28fe28d87be9467 0x290e24584e3095e 0x1f0c4338a070f7d 0x244c1a987b890cf) (w 0x290c3e688670f9e 0x1efa433c74d09c6 0x265c4e682a90962 0x290e3e6874d0916)) (q (w 0x1f22154c2a91235 0xa6c3c64a498b9a 0x2a4c38e89330aa6 0x16ec3e445538f86) (w 0x10444bb87c88e3b 0x198431e851f06e2 0x1ee42a983370e3a 0x2a4c25787bf0916))) (q (q (w 0x154e52488670f86 0x154c38ec9cd0f9d 0x122c3a684af0f7e 0x1f0c43582a88aa7) (w 0x1e363dc87cd0916 0x1f3c3c687670f91 0x219c2a987b91486 0x1d9e3de87c88aa7)) (q (w 0x27fc17b82551511 0x1f141b7815108ca 0x1edc19e876b0b96 0x1c461687c707c2) (w 0x1d9c25b872b0f92 0x1d9e2a987cf0e9a 0x1d9c3c6c5c90f91 0x21ac44847679492)))))) (q (q (q (q (q (w 0x1d3419e87c31526 0x1d322a9c5530f6e 0x219e2a9876719e6 0x219c3df84af1485) (w 0x35aa2a9c5530ece 0x154c3dc47678706 0x1f044e087328aa7 0x147c27587bb0ed6)) (q (w 0x1d342a980210f9a 0x22545d447338916 0x843e085cb0f8a 0x1b9431587c90aa6) (w 0x1eec3e084150d82 0x1ccc2e484e709d6 0x1d34245851f0f92 0x1f1461989ca89d7))) (q (q (w 0xf6427f870e8e67 0x13ac50248678712 0x135c22e870e89d7 0x13444d3872a89af) (w 0x1f0c3e687610152 0x1efc27b85530042 0x130c61940a989d6 0x154c27587bf0e1f)) (q (w 0x2a605487b88ec3 0x2e340c647618ec2 0xe6c1c9847912b2 0x18f423d87c50722) (w 0x219c33087c71396 0x2a44a883e109a2 0x13ac3df84f70ec2 0x122c3e1876b0f82)))) (q (q (q (w 0x295a054c5530042 0x122c3e1895109ea 0x1efa1c9c5530042 0x122c1c9839b939a) (w 0xe4e05487cf0e9a 0x1f3c3a6848b0735 0x154c05483930e1e 0x1f2420e85e08727)) (q (w 0x235432a82530b4e 0x269c3dc856d06a6 0x107651987cc8737 0x122c05487cf0726) (w 0x18d427587bf0736 0x1f3c1c987cd1802 0x122c3e1874d0152 0x1f0c14587c88153))) (q (q (w 0x13bc32a43938152 0xaea1cdc6011226 0x122c31589970726 0x17644db87088727) (w 0x12fc2618c3308f3 0x1f0c1c987cd095e 0x1f0c23c43938152 0x12bc61980a9097e)) (q (w 0x122c15487b888f3 0x1f3c23c87cd0a1a 0x2292154c0a90726 0x1f3c15484c302ee) (w 0xaa605487c30726 0x30406d82b50661 0x1174054814502ca 0xad6245841c81b7))))) (q (q (q (q (w 0xe4e0108c330b15 0x58c15a83f71525 0xd7c1ab87cf0d9e 0x30245da845d01b6) (w 0x271405481450f86 0xaa43df848b0726 0x2fc206dc0a9028a 0xdc431a87c904a6)) (q (w 0xd7c3e787b91802 0xfd41fb8167066e 0x14043ce87cd07e2 0x1f0c43584b5096e) (w 0x36c05481450916 0x1f3c173899686af 0x3541e58b210246 0x2ed422e844b098e))) (q (q (w 0x146c2c584e301be 0x51415487bf0916 0x36c3e680210152 0xfdc027439386ae) (w 0x252c280879d0896 0xe4c57184c5097a 0x1f0c0a280db06ae 0x28143df404f8152)) (q (w 0x48206dc4e30552 0xcec191831f0bce 0x19f417d412183fa 0x1f2448e87c70242) (w 0x17fc30186010f9e 0x18ec31a82f905fa 0x2a43dd876b0f82 0x146c1f487cd0f6e)))) (q (q (q (w 0xaa43df848b0a3e 0xcec52383728243 0x1814056862f0d86 0x172444a40ad8c06) (w 0x2a0c22885510bd6 0x1a2433e86e30d86 0x122c3dd876b0f82 0xdc412a8d8685f7)) (q (w 0xbf43e482fb0676 0xed4056863905f2 0x147c28d83e90242 0x1dac3e087cd0f72) (w 0xaa43df848b0f76 0x13e06d804f0f6e 0x156461684010b29 0x1f1c44a856d00e2))) (q (q (w 0x17242f087c50b9a 0x147c20887c90b96 0x2b624582a90f7e 0x26cc25385c90855) (w 0x110c1f8899b071e 0x269a06dc87710e6 0x56c64341218a16 0x28454a40d981b2)) (q (w 0x28601b8b0b00de 0x1bc4d380d90249 0x56e21487c881b3 0x5e40ad84f90a4d) (w 0xbee28c802082b7 0x253c1abc3d910ed 0xbee15487c305f6 0x253c22187ad1295))))))) (q (q (q (q (q (q (w 0x266a1c9c2a90f86 0x13343bb8383085e 0xbec31683930042 0xaa427c87cd0e56) (w 0xbee0ad87090106 0xe4e27c82a90a45 0xd0c4d58a770815 0x10440ad84f90e12)) (q (w 0x13e452f43938726 0x2ec433f815c8803 0x26aa20ec4af09f2 0x56c38487c318f6) (w 0x11e661989b68857 0x1e6a253c4f90a49 0x1f0c0ae85d311de 0xbec15d84f908f2))) (q (q (w 0x1ee40ad87090726 0x5820aec42b02ee 0x56c3e18343083a 0xe4c0ae842b02ee) (w 0x245c3f5415b8f92 0x20b43fc415d99a6 0x201c41d87930e3e 0x99c131807102ba)) (q (w 0x57627b84e304a6 0x28e38f80a30231 0x109c2f0856d17b5 0x209c3d988490146) (w 0x172c2e682c30042 0x109c2f040a38b7a 0x2384042856d0e22 0x2084491881f14aa)))) (q (q (q (w 0x1c466982c30fd6 0x17242e685cb0146 0x16f4161802102ba 0x69445984f709c6) (w 0x6442bd887e810b 0x8a419981490dae 0x1c1442e807104a6 0x172c06285e10b9a)) (q (w 0x228c43988150612 0x2e5404284431822 0x6740d182c31166 0x21627f85bd034a) (w 0x28e42e830109b5 0x18e41788b8108ed 0x352208cc2c30042 0x7fc35a826f04ae))) (q (q (w 0x327c1b688ff01de 0x22dc4108923103e 0x46424987d30fd6 0x19b20aec2c30042) (w 0x3bc1b781f90122 0x1fe43f188ff03fe 0x1e4c42888491872 0x58616188071076)) (q (w 0x4640ae848b1761 0x8640d2802102c2 0x110c16185cd00e2 0x17245ca80a3085e) (w 0x2bcc2ff83370db6 0x21433382c319ca 0x1782042c5cb0b7a 0x8bc0ec857d15d2))))) (q (q (q (q (w 0x24c42fa884f09fe 0x2162de81a5010a 0x192438682e71599 0x178413382290462) (w 0x68c28e8411082e 0x28e2be81a5033a 0x15f42de890b0bc1 0x192467080708233)) (q (w 0x4645d987110b9a 0x15f427d80a30fd6 0x69427184f71166 0x31fc3f540a38b7a) (w 0x2b8c28d85e10e6a 0x13fc051848b07f2 0x138c27b88b30afa 0x2c9a051c1a50b7a))) (q (q (w 0x24a42f7812f085e 0x17340388a0f04f2 0x694161856d0afa 0x2bcc2e585c90bfe) (w 0x33942de8667066e 0xb7208cc0850146 0x9e45098371193e 0x22bc3e8415d8586)) (q (w 0x2ecc2e6807102ba 0x187c2e481190bc2 0xcdc2e5822f0bfe 0x28c3338ce515e6) (w 0x28e04285bd034a 0x4663e8813d06dd 0x24343f985ad1085 0x46413c831f193e)))) (q (q (q (w 0xb0c2e685c900e2 0x28c2ef835d066e 0x19a2042c5cb010a 0xf2430940a392f2) (w 0x1a3433e86f30dce 0x32da08cc2e905da 0xbc431b415d84ae 0xc04062888a82c3)) (q (w 0x1f320ecc79f0612 0x122c4358a931102 0x14e43e188150bfe 0x29a114c4431296) (w 0x105c3e4870919be 0x98e28e822f8f86 0x185c4d085a11941 0x14c13187bf09ee))) (q (q (w 0x1bac3b683c100b2 0x138c4398229101a 0x136c2fd894b071e 0x1e8422183c70c2a) (w 0x14e40ec8309052a 0x53c4a540538f86 0x253c30b84f515f2 0x1dd41848443095e)) (q (w 0x199c2cb899a829f 0x1bac0a785f70ece 0x404184832910ee 0x76426d81490f6a) (w 0x1c7422184890f86 0x122c2218bb50e9a 0x764375814f0f7e 0x302c02942298f86)))))) (q (q (q (q (q (w 0x2a4c406865b0eda 0xa54221888b1296 0x14e3e181d90612 0x2034245814f147d) (w 0x1f0c0ec81490f6a 0x281c406426389c6 0x14c30b84f70f7e 0x276a133c4430d8a)) (q (w 0x14c133876d00b6 0x1f0c0ec8309052a 0x147a029c2630d8a 0xe3c3df83f7045e) (w 0x122c3ba814f10f2 0x27bc40683a3003e 0x136c11481490f6a 0x1e840ec805310ee))) (q (q (w 0x7e22187c30612 0x14e41d28a650911 0x4bc43b801f07b2 0x266a029c44309b6) (w 0x16dc3cd42298a6e 0x37c11485390ba2 0x8a60298443003e 0x266c2e88c410f35)) (q (w 0x14c11484890722 0x14e221887707a2 0x260c1de85690751 0x14c3b680c30912) (w 0x110c43b84db00ba 0x250451f4053803e 0x14c271848b0f86 0x1edc4d6874c80a7)))) (q (q (q (w 0x30c3b68c0b073e 0x146c24f8a6a8453 0x8a42fd422f8a3a 0x37c2b485390b3e) (w 0x14c40686eb1306 0x2aa200fc443003e 0x1f22029c635076a 0x1ccc01042298b96)) (q (w 0x2b8c54985cb0916 0x17aa131c7c90f86 0x14a133c43108b6 0x1eec3e084e51802) (w 0xfa415487bf0916 0xed436a40538f9a 0xad415d88fd0c76 0x2a40a687bb0f82))) (q (q (w 0x1efc28d851f07d2 0x21ac3e6848b0552 0x13a137c2630f86 0x5d4662404f84c6) (w 0x2a413784cb009e 0xaa43df848b0a3e 0x9a4056404f84c6 0x16ec3338361099e)) (q (w 0x2a428887c917de 0x122c4cf8709009e 0x2b615487bf0f9e 0xe0c1c48a870f91) (w 0x2a4056835f0f86 0x14a056c04f0f9e 0xe043668ab30a5e 0x147c3e68635076a))))) (q (q (q (q (w 0x13943dd83e10f82 0x122c3df8c010a36 0xaa40278a0108e2 0x14c3c687c680a7) (w 0x8a444a4053815a 0x1f12131c7c90b92 0x18ac3e382290c9e 0x317c372826300a6)) (q (w 0x147c20a83810d9a 0x122c28d84e50f82 0xf8405682a90f7e 0xffa029c7bb009e) (w 0x1bc02983d90b6a 0x10443e484170e12 0x122c28d851f09c6 0x13c15487bf0152))) (q (q (w 0x14e1598298809f 0x2a646983490ff5 0xcfc19e80a31081 0x15342a78387066e) (w 0x178421480108147 0x6840d3825304b2 0x20d42a6854b034a 0xdb417384808023)) (q (w 0x1fbc0088d86815b 0x98e0d281a70342 0x69c17388e517cd 0xdba134c1a50342) (w 0xbc4137c7d90146 0x6843f7837b107a 0xa7214ac1a5034e 0x1ce426d8bed088a)))) (q (q (q (w 0x244c17382ff09c6 0x20541bd883d06de 0x1f6405185490a9e 0x6846c087990fde) (w 0x190a154c1a7034a 0xaa415ac36f025e 0x6843f787d90146 0x20d2154c1a5034e)) (q (w 0xb761b8826384c6 0x6940d081a70fde 0x2ed4508833085f7 0xd4c3ac84f9028a) (w 0x1e6441c82fb066e 0x6843f782a91b02 0x20541bd81a5034e 0x3022154c5490a9e))) (q (q (w 0x174450d84f907be 0xcdc1a980710eb2 0xe2c48b836f0022 0x1e643f78269107a) (w 0x1f0c14a8d8106f6 0x6940d081a70552 0xb0c134826e8023 0x6940d381a10fde)) (q (w 0x6940d08cea84df 0x29ec1664295834e 0xd4c3ac814501ea 0x36043cc8295066e) (w 0x1fbc161826904de 0x69c0d280110ef6 0x98c1b942698342 0x6940d081a70fde)))))))) (q (q (q (q (q (q (q (w 0xe3408d844a84c7 0xa5627c8bb484df 0xa543ac835305b9 0x1e6413182e704de) (w 0x153c2a488471b02 0x69c0d280110fde 0x4613487c30342 0x1fbc3ec80a305b9)) (q (w 0x440d081a7034a 0xb2c1738b4e8023 0x1c461a81b513ea 0x1f0c3bd85cd0b96) (w 0x211c40a826d085e 0x15240d388c119c6 0x440d2854f0342 0x165420389108147))) (q (q (w 0xda40a2898b03ee 0x6d414d8bbd118a 0x1c40d281a70586 0x27b2131c8310a5e) (w 0x6843f788c51a0e 0x17f2134c1a5034e 0x10bc412899b140e 0x9a413685f10bda)) (q (w 0xd6429782630f86 0x17342e58831186a 0x152c1c6838b0b92 0x6840518011103a) (w 0x1fba051c1a7034a 0x69c0d081a5015a 0x23041368a2c815b 0x17543e180ad04c7)))) (q (q (q (w 0x69c0d087ef067e 0x1c43ec8201034a 0x68413187ee815b 0x1f6410081a5034e) (w 0x19e404788fe84c7 0x9cc0258b13035e 0x327c47585950172 0x2b412a82630a5e)) (q (w 0x172c4188c350402 0xcfc2e680710b92 0x14fc3cc80a30fb2 0x6843f787ff0efe) (w 0x1472051c1a5034e 0x15342a583711532 0x22fc45684e3066e 0x1fbc008881d0146))) (q (q (w 0x460d281a70342 0x2272051c1071369 0x4441a40ad861a 0x217a0afc15f0023) (w 0x2a44d441a19b0a 0x29e11a80a68153 0xa5a0d2c2f1013d 0x441c741a7856e)) (q (w 0x9a6008886a84c7 0x1482137c0111165 0x444a742978022 0xb7600889ae8553) (w 0x27a217dc01112d9 0x444a843018022 0xd2600889a68687 0x22006c0110019))))) (q (q (q (q (w 0x4454940098022 0x55e008815686bb 0x1cc21b6c0110dfd 0x44565437b8022) (w 0xe1e00887408703 0x1e021c5c01115c5 0x4448f438d8022 0xe4e0088b28871f)) (q (w 0x2ec21d1c011083d 0x4401343b58022 0xef60088c10804f 0x21821e4c011183d) (w 0x4444543f98022 0x101e00888a487ff 0x309a20ec0111195 0x44034441f8022))) (q (q (w 0x109e008879c80d3 0x73a215c011137d 0x4432d41cf8022 0x112e008895a8863) (w 0x2eca23cc011167d 0x4460644818022 0xa2e008828a893f 0x77a04ec0110139)) (q (w 0x442ab41df8022 0x19e0088066896b 0x226a085c0110215 0x441fd44bd8022) (w 0x12ee00884ba87f7 0x1d2a25fc0110ced 0x4449344c78022 0x133600889a28997)))) (q (q (q (w 0x1a02267c01111e9 0x444d044d18022 0x1096008842489d7 0x120a277c0110d25) (w 0x440b544838022 0x456008811482d7 0xde2011c0110045 0x4465043798022)) (q (w 0x50600881408a17 0x36a288c01113ed 0x4409040db8022 0x28600880a08243) (w 0x76206cc01101b1 0x440a741d98022 0x460088940829f 0x113c05d8a4b0871))) (q (q (w 0x23c1cc89cb08fa 0x10e60b9816f0086 0x68c183802703dd 0x68e1648372804f) (w 0x1c41bb83751881 0xe0409f8164860f 0x225c2768a6086eb 0x17344014377867e)) (q (w 0x13ec0ab4307860e 0x13ee289899a89db 0x148618380e1180d 0x149e2c3895f0b29) (w 0x119e233850f0cd1 0x85a004c1c30011 0x70e31d86390c0a 0x19f2287c4f90a55)))))) (q (q (q (q (q (w 0xe4a295c25504ae 0x14de3f38445020a 0x14fe21d880b09b5 0x52e26e8b1f0295) (w 0xb44622804311e5 0x152618389bb13ba 0x152e11282571511 0x110c4d989430551)) (q (w 0x215c37887de8a9b 0x153e42c87f50f92 0x6140d187c115a9 0xc1c2db80930492) (w 0x244045866c8aa7 0x12463e408b860e 0x2d2a048c3071362 0x22c12581f7062e))) (q (q (w 0x9b405a82a31612 0x23e416782cb122e 0x1e2c3e4891910ae 0x155e51483371066) (w 0xdcc04682410a91 0x21622a4c0f502e6 0xebc31a441d883a 0x13621d7c56f0ab2)) (q (w 0x9c00444d992a6 0x15a62ce866a8013 0x15be2a185410ab1 0x6140c58d3f0f05) (w 0x2db44d5871a8b2f 0x168609a88748b3f 0x103c338841514fd 0xc1c0b980f10816)))) (q (q (q (w 0x13dc66988228b5b 0x11a41b745b589c6 0x11a462545bd8fea 0x8fc68445d58fea) (w 0x1f7c25583230bb3 0x4bc2efc4690ebe 0x179e038813f028e 0xb7c30fc2e70f09)) (q (w 0x1f7c06480c30fea 0x18be09f875f028e 0x86c0ee824f1a11 0xc8c2de84ab04e6) (w 0x20cc3c5816f0642 0xc1c234875f0fbe 0xbcc4d28856849f 0x19b433a81b116a2))) (q (q (w 0x26ec07880451026 0x2bdc39f816f1a12 0xc840c783450682 0x20cc3c580af04f2) (w 0x1f7c06580c3025e 0x211409f875f028e 0x32e183862f0f92 0x204a0c7c0c3065d)) (q (w 0x1f24097818f1376 0xc82065c0cb0c5e 0x1f7c0b785bd058e 0x22c43e482f388d2) (w 0x324061812f0bce 0x30e09f80cb028e 0xdc41b781dd0f5d 0x32e00a896a8193))))) (q (q (q (q (w 0x4fe42b88690c71 0xbd409f84f90ba9 0x208a09fc73f10ae 0x21645b6822f09f2) (w 0x161c09f847f02de 0x11ac13183ab11e2 0x31439f85050bfe 0x2c1ff80df01fa)) (q (w 0x136c271894b1066 0x31618384490186 0x30c0748d770b15 0x3a63e480c51026) (w 0x44e183807d0225 0x4b40f68231001d 0xdc05580a5179a 0x354089871b02ea))) (q (q (w 0x123403c8b6d0702 0x146c0b9816f0822 0x138c419878b0a3a 0x3a407a838b0fbe) (w 0x30c26d894b1046 0x1f2406288130892 0x13e4686875e814b 0x112406184db014a)) (q (w 0x1f2406288130fbe 0xcfc5538858814b 0x30c3fa890508d2 0x2ae42b87df0892) (w 0x1fd4282833f1419 0x31642c84490526 0x2963e480a50155 0x208a055c0c50fbd)))) (q (q (q (w 0x2ac23f84f71b26 0x30c0e784db09c6 0x29622480a50526 0x1c2df85a308ad) (w 0x30c22484e1014a 0x30c00588f10016 0x1b9c2b940a58892 0x11ec202851e8157)) (q (w 0x39c0b98663018b 0x3a641188130e7e 0x1f7c2348b6d0641 0x208c2e981808227) (w 0x140425a84f9061a 0x2ccc05f817506ce 0x2a9c14380070016 0xf3209fc0cd0186))) (q (q (w 0xb9c2d2890102ee 0x6742e9884506de 0x1c0058b33017e 0x96c61141ed8fea) (w 0x1c6c04181ed001e 0x2a9c42c833f027e 0x2ccc13680c30226 0x1f7c06680070016)) (q (w 0x44e3fa82871026 0x12d4489830d10ad 0xd9c19f84e30a02 0x1d7c553817510b2) (w 0x1c40498a25138e 0x2fc13680c30226 0x334003800b1666 0x1fd414380a50fbe))))))) (q (q (q (q (w 0x1f244ef871a8227 0x7b64d6875e827f 0xdd40f6422f82ea 0x2fc1178123006e) (w 0x3d4003800b1666 0x14c3e487df027e 0x44c05282990562 0x198c28d40539026)) (q (w 0x13e46bc40bf9046 0x2fe26d84e3017e 0x14e02980cd0186 0x24ea089c3930ff9) (w 0x14c06180070726 0x334003800b1666 0x252c1de84da80a7 0x30c003800b1666))) (q (q (w 0x2db41274123819a 0xa3c5b487c8827f 0x2c47885d11026 0x48c02980c3019a) (w 0x192c2f1803c80a7 0x122c33182e70252 0x1fd4411851b06de 0xa3c065403d866e)) (q (w 0x32e412240cb8016 0x18e2091c30711fe 0x4a642b8d89106e 0xcc2117c5b510ad) (w 0x1662118c0c300a6 0xe4c29b833503ee 0x2492122c23b0186 0x22ec06a8795045e)))) (w 0x3d449c87c90e7e 0x33c15f82451026 0x30c11885b701be 0x45f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1121499123834781831),(6,98967590600843),(7,131953476337832),(8,123709890961623),(10,131953946189999),(12,1382802750310584181911351040286974821047517218),(15,118209714733110),(16,14362787926),(17,9187519001731743850610),(19,1121499123834855559),(20,17780452848009836217045239751548026898),(21,1035937327380496551),(23,62870636635062723996123271),(25,20771215915279992976898767254022496282),(28,1139531665628430507),(29,1035928528602734689),(30,338961783775459116242593218990969770262620),(31,53199119357152700186869899),(35,123709487775768),(39,119309226369078),(40,7896044199605745492050),(41,16107593875),(43,274752016621166617),(45,118208976740466),(48,123314123386405015691821122),(49,53332220239894),(51,9298280512273448853676),(52,616559730283776518244101374091),(53,9334597487985141751864),(56,1425454),(57,16617317561419301641822431885672923142),(58,111611974123661),(62,14351864159359312510993),(63,56630217678855),(66,139104395567159),(69,1751926095852224527),(72,14351814613166945746967),(74,79724190720046),(75,79724190687278),(77,824254950284402785),(78,9335174009766783688818),(79,292766415130648598),(80,68007981018575742002372745),(81,7932937721842857205875),(82,16107331698),(83,62871116281949231200190600),(84,138550948626493),(85,1837526379173314600),(86,1121523864993980569),(88,563016481593196636),(95,8855401041162046488728),(97,16107397267),(98,436897548205211663),(100,282280554500904046405469175850),(101,8855491100510008852627),(104,1237009),(105,15502671918),(107,61357228578518425515024411),(108,557121380504172481232485064840),(109,120960709173362),(110,534854175943384603354314457224),(116,131956429471896),(119,391845606865551379),(124,118477903405421912725274630),(127,6863013050369298194547),(133,9187455941986816770182),(134,950359589014364275),(136,117270269065080568549752849),(137,7933045808232504934547),(138,15100747921),(140,168799994745454401910723594452116347125794),(141,116010826260627),(142,9335110970919289037015),(143,626445115898937440784202817563),(144,68010083947400695183999121),(145,17780452845533653648742641614165655570),(148,76171477301769268177559608),(152,15089733908563463725062),(158,1116994974383554617),(159,1080966175620227090),(160,1013431426623348850),(165,990902981179441290),(167,8338941750544317243506),(168,35738087718941),(169,5608458752491461664792),(170,247603725700719154157431570448),(171,76473745650166570851860680),(173,123707273224246),(174,163352651960979809514113675835368307736610),(175,139103321661585),(176,544999333566095415),(181,626470204061668936626499461265),(192,9150666050926625734753),(193,2312442299146564760276648040136722),(198,2332724718724998253256490438705158),(199,1035946122198278258),(200,98416089710726),(201,124804368777350),(203,14905419600110310195234),(204,2312442301262406305528384630046738),(205,99515601338502),(208,9298276029016866521177),(209,292764215570391063),(210,544971292999606294),(211,9335043395481851289746),(212,990907379225952402),(215,2089335797133173826439968242941962),(221,10846928735012546469894),(222,10847144907794660253702),(223,10847144912192706764806),(225,2454456319081743110180823825219618),(227,1139534415279685789),(228,9187451394952520015931),(230,1121530462131069129),(231,968374535534567538),(232,5111635216467800335646038409986182),(236,1017931725769457778),(237,10133921821),(239,1121520016703488200),(241,9187523502580646174871),(242,102816284008587),(243,842273745968218226),(244,1080947481573335097),(245,1080992019110232231),(246,131951864799254),(247,1121499123901980838),(248,9335174029561348718773),(249,1121496923670519943),(250,134154848428146),(252,7869822533871926741820353624195106),(255,463903200903553035),(258,2515288694122941222529935329083398),(259,10994736874783114616842),(260,10994736881380184383498),(262,15089733920108671377422),(267,31738066224962816346259490),(273,6862796847897752903769),(276,15503638582),(277,8634112118189757825074),(278,1139534413333717165),(279,8855383014118616358959),(280,131954013331603),(281,1121523313090437255),(284,7859263322892843270280),(301,1080965627676819609),(305,14228750536),(307,517967839459205205),(308,119311441690777),(311,16980353224),(314,9335174026812032729202),(319,11289668611578937106450),(320,282280554095039643588122443794),(321,282270278373146871828672757766),(324,100617462112370),(325,132506251927705),(326,2535566149850446600698311792255010),(328,102816619585650),(330,123709152518301),(331,1139543211977154769),(333,819754100241612915),(334,837768498751094899),(340,123709622509772),(342,1139542659805175976),(346,824243948322521147),(347,139102986346675),(349,136351656902713),(352,37480722136060135406370850),(361,123314123386403915710349341),(363,16107577404),(364,1000285777286429109445917474850),(365,1139547059998621724),(366,118211661627592),(377,1080966175619735578),(381,132506252378321),(384,75264635363109005894017224),(385,614054529363309102598229131288),(386,626472622134709627167687671923),(387,67),(388,124259243802738),(393,76473192009125538680750227),(402,30225580753349874091950114),(403,1116992772810154000),(407,1035946121862733938),(417,136904298930380),(420,123709622419609),(426,2515266397298923014271456770277404),(427,1058466873141207154),(428,128655411232915),(430,136903762043084),(434,76473745587108477003858034),(435,623988277582909994478114914452),(438,1139547609486778482),(443,309519770349819128640803627054),(444,139104395993248),(445,9335174030109561127026),(448,14832697501),(451,76473708734155476956676211),(453,136903761952921),(454,98968060395688),(455,139102315430088),(461,20771641890457788089524315998233526300),(463,1058464120469282930),(465,123709286916241),(467,1121523315976364201),(471,544999333499256905),(474,1085491220020134100),(476,129207381745803),(477,9298280541962477576307),(478,995413729243398294),(479,9187559539076192723097),(483,128107534303346),(484,8523238036351483216022),(487,1080982120351064202),(491,1486246156249423882),(502,1058448728716075162),(508,1139547610761724018),(509,9335156006915562274931),(510,69521204589650608743833750),(511,118207835979890),(512,123705595478091),(515,9335169517710417797235),(524,123705259122711),(525,623997044287575771271648575603),(526,75264487554943942262751346),(527,98967590625448),(528,35737819299865),(529,14315213889785322340390),(530,1121520013012082833),(531,111064097464474),(533,9334894775043940892811),(536,8523368657785053610098),(537,139103322128538),(538,128657626120331),(539,1522263958689046546),(540,4206321567400582201366),(542,1049401942277414950),(543,14295916658),(545,14430134386),(547,118211661160562),(548,14161174642),(549,15101305032),(555,124258908258418),(556,15089733922307694616582),(559,517946396297633818),(560,9298262513267900473459),(561,1135009371148263480),(562,35737282355225),(563,9335115470120399896733),(564,131953878859837),(566,121508719665298),(567,9335020892325443477618),(572,1121498023584948377),(576,132505379938449),(577,75264155635162102235725938),(586,7896044216647773003834),(591,842273747042107549),(593,117273958526504542933368861),(595,123709554950301),(596,842266599142613106),(597,131953878859824),(598,32947139636544433706827810),(605,9335110970919087186035),(606,123705796829338),(607,9335137992516717666508),(608,6241738779),(611,9187446939189165613191),(613,9335173996571838972018),(614,9335174016363585175666),(615,76473745587108476802629746),(616,123707608793245),(617,120960037904523),(619,990911229396074611),(620,544754674902470905150500421747),(623,58830449418317),(629,1121523865665241272),(630,76473745650166570382098632),(631,76473745564587181741637746),(637,76170960720871012934713500),(643,128108541304966),(644,56631425966121),(645,1121520016233693344),(647,1013428677374115997),(648,810745251450986635),(652,5838675982),(656,1841990940970115082),(659,8486020246692380016682),(661,123616354697173141394153506),(664,14942159963120948363279),(665,194621209395299),(666,15705333875),(668,15705358563),(669,15436898419),(670,1859759),(671,126458267345050),(676,34457595885251622315941935),(677,307042075775556668590215520290),(678,1058469622255902834),(679,1135043461646860470),(681,100059920597039),(683,9150666050926558060591),(692,76473708666594335116320883),(693,1139547609688113266),(695,6913040454),(697,1621353597059530792),(698,1837534625711849512),(699,8634112177563386011744),(701,118210990121095),(704,131957100691503),(706,9335174029561080242357),(708,53199119357155448965939336),(709,693607674835296278),(715,15435751459),(718,15906463915),(719,131953878859920),(720,824194469963718685),(722,56630687957006),(726,2069045965934727234570058742218762),(727,32947139636544433371283490),(728,1639378441399271468),(729,1135041810500321395),(730,1139542661952118871),(731,385046),(732,3691372569),(735,842271545871089778),(737,124808731189362),(738,62871559003791606865297543),(739,1135039063399309484),(748,265739319204208669),(749,139102651064474),(750,1135041810500395123),(751,1080966175619670042),(761,134704335839346),(762,139104933027954),(763,1139547610090717298),(764,136905641074802),(765,118211057238130),(766,9298280537014675341427),(771,616564265785070719723181252782),(773,563016481123033141),(775,297140974714950986839901093940),(776,112434676561689027270869044),(777,112434676557185976996626482),(778,124259109388402),(779,9298276030116244635762),(780,1121520564580032626),(781,9335133493865563725938),(782,1139531664151781490),(783,101709188128797),(784,1139547609419391129),(785,75264635300050911911919730),(786,626472622134709627167352127603),(787,1121520016703463538),(788,1135043461982617780),(790,128657626144882),(799,75263971167721363864731762),(803,616567892599378012461369319538),(809,9298194926835480707119),(812,117270416639048001968898082),(815,9187514500331541938241),(821,9335169523761758765171),(822,14351864145614343323654),(823,14362820694),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(833,65288783476248604570755222),(834,163425615864559321056148537350),(835,3350811),(836,14499591230488700059682),(837,554660008236426882932139982984),(838,14794739135668052885538),(839,14499591248083033849922),(840,950361788171845811),(842,3186983),(844,6241755206),(846,3350823),(847,3186987),(848,2150183024130998385228195511517224),(851,15089828501748160110606),(852,3186995),(855,3350835),(856,2028399433919380983149711151349784),(857,1035946675981140177),(859,128656887865482),(860,2028471242300489109506482273075206),(861,1139534964968824946),(862,3318099),(863,3318109),(864,14942313105852063088706),(865,15052993570294320398402),(866,124259646742642),(868,8275485592711739674375548742156298),(869,3187027),(871,954879131560116373),(874,307039356319737415769300418588),(878,131951194357894),(885,118761685827698),(888,563016478237351991),(890,1121528812863414441),(892,1116972981198831736),(893,544992183451983894),(894,136355885244595),(898,136355885326525),(899,76473745654662473360932978),(906,8892344039765488893968),(912,102266997989527),(915,1121514516997619865),(916,1135044009322422387),(932,9187577558973267247304),(937,554660008236426879083647959175),(948,76473192009122789901680778),(952,16616688747295327807977961454347427846),(955,66526292623385),(956,136349106503695),(962,35738087784477),(964,2454431560583041301546289728946210),(966,15772074038),(967,120956816351346),(968,139100771729565),(970,9298001285247925452954),(976,124259243827314),(977,8486470650642897944723),(978,6863013045421294633075),(979,1237006),(980,76473708738656327737770163),(981,544992186337779753),(982,1269774),(984,6899902034917157068915),(990,1139547061341495411),(997,9298280537015010918515),(1001,8265105217604838694970),(1008,134705007009907),(1015,98967590600768),(1019,6936818041062712983666),(1022,126458267099283),(1024,960678044181140015910979174434),(1026,1139547610090455154),(1028,9298276030114096889970),(1029,126458670014677),(1030,118761685311602),(1034,134155586953330),(1035,1121514514984001650),(1046,3689646088054599073809),(1051,1135039055613829235),(1063,1139547610761625714),(1066,9335169523759611019379),(1069,1139547610493157490),(1073,29922832695026112912244742),(1074,972895730502393991),(1075,1139539912703975539),(1078,124257096065138),(1079,56630687973431),(1080,61963241226527355190780044),(1082,824194469963718682),(1083,120960709116018),(1085,463901001410535466),(1086,8634112156672665083962),(1089,1040450275608043655),(1090,1080956830509482038),(1091,481917598943272974),(1092,66526963753040),(1094,544971292731129894),(1095,562985691509096496),(1097,118211527385238),(1098,8634112154473641828406),(1099,68723839295544),(1100,121504357154880),(1102,1121523864993988761),(1103,1062978718233084019),(1104,563013732276854829),(1107,86322065752122),(1108,56628540203050),(1109,1139547609687883890),(1112,1040432131183337622),(1114,9150593984536427307062),(1115,1117015865104793657),(1116,824241204979908742),(1117,1121496924475826326),(1118,14315123807345938333762),(1121,139101778436253),(1123,8486322008206566809616),(1124,1139531664017686696),(1126,9335174030110500782264),(1127,1139547610493419634),(1128,9150422813657874776121),(1131,8486340029205837258813),(1132,6936818044912748806259),(1133,7969961829223347151000),(1134,842269349062525062),(1135,1053960520640577650),(1137,1035930179346415643),(1139,842274297670213779),(1140,1017931725836279922),(1141,481918149437284378),(1142,9298276037806315470904),(1143,35737886384145),(1144,128656954572938),(1147,8486470663287348846742),(1148,136355549462585),(1149,2170465435547780508135207559380998),(1150,544998782736703544),(1151,481917598876090382),(1153,1117021357562339383),(1154,66524816048183),(1155,563016481592983602),(1156,12684107832),(1158,9150639005139001606187),(1159,8523220017002955939900),(1160,463901001343385614),(1161,563016481593065532),(1162,463924642386993199),(1163,66524816007216),(1164,1080990366620311591),(1165,9335043359741414219832),(1168,118211057508499),(1172,517946946456313882),(1173,517972787932512298),(1174,1085491220019650705),(1175,569517404697096771140521738355),(1176,1139547609687761010),(1178,562985691509088281),(1179,1080943079768596527),(1180,5838856217),(1181,1035946125889290374),(1182,6863017558368448749683),(1183,129207717437594),(1186,118211594215559),(1187,64987511238522682488291475),(1188,118211594494102),(1189,14094540954),(1190,1121530462734835865),(1194,70730056608798486438461555),(1195,9335169526510873321587),(1196,1044962120431878259),(1198,842273747041992818),(1199,1053968764360220736),(1200,1139547610493149365),(1201,963881381267652723),(1202,122105197422659253173608482),(1203,8486326530506415587462),(1204,515043206896254627164032450700),(1207,8634040081488521805939),(1208,8486466144289054720050),(1209,1035927975759634514),(1210,76473192180279369501606003),(1213,139104060407869),(1214,1135041810433212531),(1215,1925166),(1216,1121530462131003561),(1217,118761685434482),(1218,139103993176218),(1219,1121528813467697368),(1220,9298280537012527595635),(1221,6899902032168378056819),(1222,139104597319868),(1223,3948067134974747607087),(1224,851278746333962378),(1225,117660226633753),(1226,1121520566325100658),(1227,563016481593032760),(1228,1121520016703504534),(1229,128657626120396),(1230,68723839270941),(1237,213009),(1238,3959660566),(1240,385050),(1242,6863013050369096867955),(1243,180241),(1244,122105935463580980715520070),(1245,5838921754),(1246,10402586679),(1248,8120967241),(1249,66526963793945),(1250,14831853656),(1251,35738087735325),(1252,123314123386405014953541657),(1253,56630755123222),(1254,68725987016733),(1255,71031291772857637833588850),(1256,1269782),(1257,76171477238713925323776114),(1258,1121522765482598514),(1259,563009333223759931),(1260,1139539913509281979),(1262,5838921742),(1263,5838921745),(1264,1035946675981140168),(1265,118761685926023),(1266,1121530462130856089),(1267,47832514355250),(1269,1121520017039089872),(1271,118207097659506),(1272,14765604891),(1273,130307229155533),(1274,56630755123282),(1276,15053106169082507100226),(1277,9187577559522083528914),(1278,100065222516762),(1279,517973337956999210),(1281,9187514500331140169928),(1283,14832836705),(1284,134704335314994),(1285,4243233067197262110767),(1289,70730646769448624687939643),(1290,66524816048153),(1291,119305132736616),(1292,108807751447820059793752134),(1294,6510166033),(1295,9187514494833447813320),(1296,115462278439051),(1297,70730646769448074193928239),(1298,131951059394574),(1299,4243233054552609906714),(1301,9150404801458388541468),(1302,562985691509047338),(1303,118761684860945),(1304,35737819283481),(1306,119303924539474),(1307,9335151511563212128465),(1308,9335151511563212128460),(1309,15089828501748159987722),(1310,123617277192009961460531234),(1312,1338782651207984607975840436797446),(1314,123708816728209),(1318,481939041164943371),(1320,1139531665762771132),(1324,14905446625006609326090),(1326,1040449725516931207),(1327,14765211723),(1328,68723839295536),(1329,139102516641946),(1332,134697892724818),(1333,2535588434585796994196948690468930),(1335,6510313549),(1337,103916131229846),(1339,14764564507),(1344,68725986951245),(1346,1121530463137489065),(1348,37480722140563735033741346),(1349,131953945960582),(1351,10402324505),(1357,972895730301067417),(1358,9298194926832661831741),(1359,118761685434439),(1360,12470512452569527910470),(1361,123615616849935886723506194),(1362,116005389664343),(1363,139102315061402),(1366,626472924403049029917168238768),(1368,1378133375638200343),(1370,58830449516621),(1371,7932924198948072251536),(1372,569508639874179046496250413171),(1374,284758249370278387237243076642),(1376,5436432410),(1377,68723839270965),(1378,4612231007314788229180),(1379,1121523865061089449),(1380,1121523865061097589),(1385,9150620989088540139584),(1386,30225580753343826241011726),(1387,68725986951197),(1392,63227757641747),(1395,32989308600349),(1398,7718191139),(1399,824256598410534972),(1401,139104597278893),(1403,3691200537),(1404,15906521293),(1408,68727597441077),(1409,68725651284021),(1412,117269494144196338226946082),(1414,1639378441399312428),(1416,35738087759897),(1417,122105197422654854925770786),(1418,102816485294234),(1420,139100771664029),(1429,481917599077490714),(1430,13355319343),(1431,1135011021960126620),(1432,9150638968851158327395),(1436,59927343505434),(1443,1040432681274695830),(1446,1139513521673158810),(1448,517946396499173414),(1449,1121514518809747640),(1450,128107534688406),(1451,34758831188952601950822447),(1453,1080966172868272179),(1456,1139531665762648237),(1459,5838921775),(1461,131951864799259),(1462,131953878859803),(1463,1008892084880891931),(1464,1747464832456163372),(1465,1237039),(1466,56630687907854),(1467,1080990360245190670),(1469,837768498281513018),(1471,6510313489),(1476,55919534564749182701256838),(1480,968374537145409671),(1486,123709823385689),(1487,1139534415279661201),(1488,9187577553474769576146),(1489,55616380669045303061651592),(1490,129207381500043),(1491,120960372490254),(1495,1139547610761617589),(1498,120960373448861),(1500,486447590205251631),(1501,139104060145757),(1502,517972787932479526),(1507,1049465171511795922),(1514,102265051635847),(1516,517972787999858726),(1520,1135033558256771143),(1525,6567734527056520831059),(1536,9150404784419448447030),(1540,120959836577949),(1541,129206710657163),(1548,14094123083),(1550,1040432681274720431),(1552,517946396499173398),(1560,963872585039691799),(1561,117659959230487),(1562,1035926881885814886),(1563,463901001410535438),(1564,9150620988537844391975),(1568,4966629423),(1569,56630687907887),(1571,136123914136696357036982884273683326713862),(1573,35738154885145),(1576,1013430876934217881),(1577,7896026202246511779890),(1579,131951059410991),(1583,122408351372412926619615298),(1584,123315045737123898500644930),(1588,123617129618052973334986786),(1591,14351864159359312551942),(1595,270248417060904986),(1596,792729753094307879),(1598,14351864157160289263626),(1605,3691102215),(1606,9335174029561348661427),(1608,544971292731105297),(1610,13282196221657587449894),(1612,2029367053930761338907),(1613,245128752427198072621331791882),(1615,481918149437308975),(1618,47832447180817),(1619,53332220223571),(1620,1269807),(1621,15053083652733704405030),(1622,13429788190844796633130),(1623,168797834445712715574075383027014320848930),(1626,1121523314298642585),(1627,2434144198313054525625848377425954),(1632,213003),(1633,9187527987488173162550),(1635,66524815892497),(1636,7748470262960195641433),(1638,19949415999091713996111887),(1639,1121515067961442473),(1640,1425423),(1641,66526963794007),(1646,1139543211641512124),(1652,1080963974247751740),(1654,5369282607),(1656,138554572505136),(1660,1135039057962213437),(1662,9297978736459637071920),(1663,35737886433309),(1664,123314123386407213708361757),(1665,3154403342),(1668,3959660558),(1669,837769596718465071),(1672,131953878859790),(1673,100609676410927),(1676,2250768515762013560846),(1677,35738087718959),(1678,8121000024),(1679,85766202417166),(1680,14026358798),(1681,1135039057962213432),(1682,20771215915288153484462613428554760226),(1686,131953609859086),(1689,963872581751488559),(1690,95661874176048),(1692,9187564034427402395801),(1693,1121528812796190873),(1694,138851822372180542020913183647253517320198),(1699,72538648572195291275821096),(1701,963872580744921110),(1702,4243233079294842822703),(1703,1080992565912002603),(1705,131956831084615),(1707,121504155836441),(1710,1135039057962475613),(1711,1117024659184558172),(1712,83568722706479),(1720,9298212957725321977899),(1727,139103322112160),(1731,1974318),(1732,1117024664017354841),(1733,9150593984536695742522),(1749,8892366535221691695168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563551 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc03883ed11e1 0x2dda117c0c30016 0x204c26e85cf07a2 0x9161f680710126) (w 0xb9c18881210251 0xda40ba8ba3024a 0x6740cf80a50186 0xf442b4035806a)) (q (w 0x138c3f0826f0b6a 0x1c01a824502be 0x289406080c7014a 0x8c404989390e7e) (w 0x111440983ed00e2 0x34b201ac0c3045e 0x204c063823114e6 0x1c4049822f088a))) (q (q (w 0x3c1078334807b 0x30c1f68035007a 0xf62e98070806b 0x3d423e8d5316ce) (w 0x10bc01a80cb0f92 0x30c11784451026 0x14bc426403580a6 0x17bc21780be8183)) (q (w 0x17bc06a8bea817f 0xd406180af027e 0x2fc07d8053014a 0x32e01a80a50186) (w 0x59420384410bb9 0x3540bb84f9019e 0x30c05788bb027e 0x3ec0298035014a)))) (q (q (q (w 0x49633c89b88243 0x126c09c808f0bd2 0x5bc0b9847d0932 0x1e2c4228d531396) (w 0x4a618380e71066 0x136c219846b0b65 0x22c460e80c7057a 0x39c2db80710252)) (q (w 0x17fc06581210e7e 0xd43ef80c3015e 0x32e4098053014a 0x4e404785e50249) (w 0x11f405f84990936 0x4a44e5816f02e6 0x1e2c05788451aa6 0xd43ef80c31066))) (q (q (w 0x1cfc40980e7014a 0x16dc03885d3060e 0x2fe409873f01ce 0x101c1b382b90235) (w 0x5dc27c80cf02ca 0x30c057813f01aa 0x3ec0298035014a 0x28605080d88237)) (q (w 0x32c05f894d0235 0x28403a84dc817f 0x13e40b28163046a 0x136a03ac0d502ee) (w 0x7b427c8075018e 0x1d601a87df0186 0x1f2413c84210fe9 0x3d403a80a18e7e))))) (q (q (q (q (w 0xd43ef80bf0f92 0x147203ac813014a 0x6f420983990d32 0x19e433d869b00c2) (w 0x5cc09c808f018a 0x2fe18385b702de 0x2bc16682d103ae 0x1d441188330f16)) (q (w 0x29401a87df04f2 0x96a062c81301ea 0xdc5d182530b12 0x24c5128ad502ea) (w 0x2c00380710132 0x1fd407d88330f16 0x22ec0c04037860e 0x1bc43840999162))) (q (q (w 0xdc1318093144a 0x33c04c844100e2 0x1f2407d813f01aa 0x1d441180e9018a) (w 0xd406180af000e 0x44a01bc053014a 0x1114061800b079e 0x35409f400b806e)) (q (w 0x2bc00580a1128e 0x29401a87df0186 0x2e01b844500a6 0xde19b833f0839) (w 0x216a029c0571895 0x121203ac8050ac6 0xc1c47d409981fa 0x29618386728143)))) (q (q (q (w 0x19e2001c3070005 0xc1c33d40af860e 0x3161838a3a8187 0x1b02063c3070da9) (w 0xc1c45e40cb860e 0x36618386c2819f 0x19b207dc3070d1d 0xc1c3384113860e)) (q (w 0x4861838aa28237 0x2af2092c3070c1d 0xc1c22c4129860e 0x59618381ae82c7) (w 0x4c20cfc3070f11 0xc1c62f4131860e 0x6f61838c46835f 0x1b220f6c30718c1))) (q (q (w 0xc1c298422f860e 0x8d61838c7c8463 0x3402122c30718dd 0xc1c342424f860e) (w 0xa1e1838a6a84b7 0x1a9a141c3070505 0xc1c666428f860e 0xa661838ad48527)) (q (w 0x81215cc3071391 0xc1c0144205860e 0x836183820c8053 0x18215ec3070649) (w 0xc1c4fc4061860e 0xb4e18382d2857f 0x1dc217ac3071059 0xc1c5204325860e)))))) (q (q (q (q (q (w 0xce18380328683 0x6203ec30700f9 0xc1c6924019860e 0x1ce1838072868b) (w 0xe6a146c3070519 0xc1c21c4367860e 0x1c448c82ce860f 0x2a2c1ff43758f92)) (q (w 0x110c4e284da8727 0xb921cdc80d0916 0x3a148c291020e 0x1c413082650f42) (w 0xf6404987530a72 0xe3c38d8ba707ee 0x21644d584ff01b6 0x12244e68391074a))) (q (q (w 0x1cfc2bd810104d2 0x4bc0a2875f15ee 0x122c4f788230736 0x251414887c9101a) (w 0x227438242618886 0x2c542888b8903ea 0x1c6c2db80710fee 0x1644ae8109143a)) (q (w 0xf1c06f805b07a2 0xe4c36e84e109b6 0x110c41182611516 0x7443fb41f58016) (w 0x164038895d03ca 0x203436e85b700b6 0x138426d84330022 0x110c0fa82950016)))) (q (q (q (w 0x14e2130c0df13a2 0x53c00883a50a9a 0x9841c989830912 0x4720a7c44303ea) (w 0x72c3d2411d8022 0x1d5c3a382f48397 0x34641b841f58e02 0x1ee2132c17104c3)) (q (w 0x2142148c7d11252 0x1f1c3f987dd0de2 0x9ec168429590a6 0x20fc01488528727) (w 0x1234063439b8f2e 0x147428f86990922 0xabc11082168757 0x18ec1b78373082a))) (q (q (w 0x1e5c157c8890c72 0xf363e782f11032 0x33a1f6c44309b5 0x23a40ec43f78226) (w 0x14e42e18a5c880f 0xd4417e8674883b 0x1086580837106e6 0xa4a21cc9390e59)) (q (w 0x177a22cc39915c2 0xf54526446b96da 0x16442aa861088ff 0x19f42a586f713fe) (w 0x126619f833906d6 0x11545dc86570b61 0x183431b86390aaa 0x59437480cf05f2))))) (q (q (q (q (w 0x327c47580b90226 0x126e11a867488ab 0x1e2c41987df0672 0xc7c0248320896b) (w 0x35401686dc8a0b 0x3560ba81270256 0xdcc297833b0231 0x213448b8a6106e2)) (q (w 0x19d2093c78b1066 0xe2c096412b8226 0x644ff412d8622 0xd4c01983708623) (w 0xd4e5ad87c88067 0x104c20583e50a39 0xbdc151836e87cb 0x384057440b84fe))) (q (q (w 0x14de02580c28a63 0x55207cc11b01f1 0x223419c833b03aa 0x1cd22a6c905122e) (w 0x12dc3104563808e 0x109e1ed84268b13 0x20221abc38106ad 0x185a2ccc1930322)) (q (w 0x252413145a38a72 0xd8c1b0800c8b67 0x16f633e80d88b6b 0x170e173889d0e7d) (w 0xbbc62580570fbd 0x29436383d680af 0x11ec1d6851e814b 0xf5e27481ed00c2)))) (q (q (q (w 0x260a23dc08f02c5 0xe1421845d581be 0x1652241c35d0906 0xb422eec0490096) (w 0x11d409045df84f2 0x82c038412181da 0x178e0a4842a8417 0x15ac467857904dd)) (q (w 0x1ae035851a8bcb 0x1d522f3c3071091 0x10fc4ca45e98a06 0x272c031881e8c1b) (w 0x2a8436580ce8c1f 0x147c34c84e5082a 0x12c5ba46118a36 0x27d40c6808902e2))) (q (q (w 0x147c0798699082a 0x18861cc89cb0a36 0x1a0a317c0af0d35 0x1dbc310430f861e) (w 0x18f63f187d30fae 0x1b722efc0f50bbd 0x20cc31046438016 0x192e2cb8d89108a)) (q (w 0x193e3e289df0e2d 0x188231ec63d0cdd 0x3d43e080f50ed6 0x198e2cb86208cb7) (w 0x1b8232dc65b0c1d 0x289403846698226 0x19c624980628cdb 0x179a339c0f50f19))))))) (q (q (q (q (q (q (w 0x19de33885e78f26 0x179e30784930bcd 0x14ce29980c30dbd 0x20a2307cd1d1075) (w 0x28ba33cc7bf0de2 0x5840df467b8916 0x36434b85730c06 0x6c061811b0dce)) (q (w 0xcfc494416184ae 0x19fe3fc87cd10be 0x1f8c09e89970fc9 0x331c19d82d88d03) (w 0x44608980af0222 0x2a0216cc9b10079 0xae415f46838826 0x1a0c17b867d0d0b))) (q (q (w 0x225c17b89648d1f 0x1a4e19f80e3015e 0x1a9e139868f0605 0x1f235aca6119f9) (w 0x2bc35146c1846a 0x19ec28f4207840e 0xabc12288008cf7 0x95c12a860f1a06)) (q (w 0x18c4d8826501e6 0x182351c4930126 0x5bc04781630d06 0x2c22361c17300c6) (w 0xdbc079824505f2 0x24c2db89b104ca 0x69607a81a48d8f 0x217c364c0f50d85)))) (q (q (q (w 0x20ec3c987cd104e 0x1b2c66986788d97 0x1b2e66988568cf3 0x50c26d842705b9) (w 0x6c31781be85bb 0x18415f442783aa 0x5b436ac0c50c5f 0x1b5e36186830272)) (q (w 0x1f343b18279138d 0x105c33d46db8fc6 0x19ee17e8154882f 0x20cc426816111fd) (w 0x340c1f28139026e 0xb642db89c104ca 0x1f7c41185510126 0x173c2e9807110ae))) (q (q (w 0x76c48741618b96 0x109c47f41db867e 0x16dc09c8137110e 0xb0c06982d90126) (w 0xafa069c7730aa2 0x1a0c4e080d9093a 0x1b7e2e587f4884f 0x1a6c0df416182c2)) (q (w 0xdc40468231037a 0x34f4091469b84ca 0x80417e82f90d36 0x1b962e588568d37) (w 0x4d419e8c770f09 0x195c1f581248dcf 0xfae19f851d13ae 0xf5c09288a10cf9))))) (q (q (q (q (w 0x124424683eb09d2 0x4bc17682e90b16 0x49607a816f013e 0x185a1ebc5cb0fbd) (w 0x18b43c784350326 0x24c684875e87d7 0x6440c983088caf 0x110c281878f086a)) (q (w 0x110c52e86570dff 0x1c14351866e8e0b 0x173c2a885d300e2 0x25240818d5e8e0b) (w 0x195c1f584e30702 0x1a8c337844314ba 0x154438285d300e2 0xf5c37281610b9e))) (q (q (w 0xfae2e588230b96 0x270424582170c75 0xcfc19c89830f2e 0x27c1b7822101be) (w 0x85e00f82f10d6a 0x1dac17e81630051 0xcfc44b8b0103da 0x105407a80ed01e6)) (q (w 0xa543078063079a 0xfac2a886791112 0x173c372866f0926 0xf361ff866e852b) (w 0x4bc1d286ff05e5 0x27c06f83ff0912 0xbce00f82f10886 0xbcc33781a50f91)))) (q (q (q (w 0xfac372816107ae 0xa520d2c5cf0b96 0x15440d287df042e 0x172c1f586e502c2) (w 0x3220b0c5cb1046 0x58436f41a58402 0x5cc23d816e82c3 0x3c407580c2842f)) (q (w 0x24c6c34295842e 0x1044596848685e7 0xfae27b8523074b 0x12c448d82ff008d) (w 0x16dc06f83eb0916 0x11d467643eb89ee 0x122c29184110b6e 0x914584447582c2))) (q (q (w 0x11ee0b882611a06 0xbe42db80f30126 0x19bc23a860f1236 0x1f7c42b84f707d6) (w 0x5842e585d300e2 0x1a6c00d88fe82c3 0x2164419884d112e 0x24c0b88d03026e)) (q (w 0x215c3ef81610b6e 0x15442e585d300e2 0x1fca1f5c5cf0586 0x173c1f587d101a6) (w 0x13d4008843081a7 0xcfc06443eb89e6 0x216412a88331a9e 0x1c43ef809304ca)))))) (q (q (q (q (q (w 0x28dc6bf40c98ba6 0xde627b837907f6 0x1dac15080b50051 0x1b9c4e389ad0f82) (w 0xdc451581dd026a 0x153a1fdc0a906de 0x1b7c06985cb02c2 0x586051803a81a7)) (q (w 0x3e223ac33d15cd 0x177405984dd1aae 0x1c42db89b1025e 0x4c23883df0b9a) (w 0x21f401d863d000a 0x1f543ee87b70fb6 0x11522a7c76f0fc6 0x23fc4e08499036e))) (q (q (w 0x1d5c12a82570402 0x340c132875d0ec6 0x238c09a813907ca 0x2dbc06989b10126) (w 0x153c6c384559362 0x126606987bd0b92 0x20ec4288a0b1611 0x1400e803b0226)) (q (w 0x13741e883df1882 0x4bc09c813704ca 0x2bb42db89b10126 0x11ea31ec99b085e) (w 0x24c50588ff036e 0x18f4410881b103e 0x266c21785cd00e2 0x17242a784990a06)))) (q (q (q (w 0x19ea24cc0d30f7a 0x117c23a821b1356 0x11540a881350f0a 0x1dac3e687c10e9a) (w 0xbf418e802882a3 0xcdc2d3836f13fe 0x9cc2ff86650cc2 0x10bc2f885eb04fa)) (q (w 0x22540a885031336 0x1f043e6876b0f8e 0x17242a784990f8a 0x29ba0a8c0d30f7a) (w 0x65c33e80cb049e 0xa8c2f6431d8696 0x127418e83550c0a 0x270403587ab0442))) (q (q (w 0x1f6c43e8917120a 0x1dbc3f187d5027a 0x1156161864d0fae 0x6e423f80eb0255) (w 0x27c19c833b0362 0x28ac482888d0a5e 0x1d6c3ae87470eae 0x1b9c13c82c30db6)) (q (w 0x240c29788488373 0x199419b836f120a 0x10bc2f885ef0bfe 0x140c0dc447f9336) (w 0x1ef422a827908fe 0x54606981510b92 0x4bc09a82db09b9 0x35e21780d68373))))) (q (q (q (q (w 0x4bc09a811f0ea9 0xb6e63c8070823f 0x19ba22ac1510fbd 0x2c4407c447f8c96) (w 0x26c423d8139026e 0x58403885b70126 0x1e2c161803b0026 0x12d224cc4711066)) (q (w 0xcec0d889ab0272 0x241404f8b510a9a 0x155c3e488f906a6 0x20cc422847f0932) (w 0x6c642b80d30f16 0x2dd222ac45502a2 0x10bc1e8847d02da 0x1d542818aa709ba))) (q (q (w 0x11fe1cc812f026a 0x54622a81511045 0x195222ac6630cdd 0x6c43ef4499895a) (w 0x6c62e488230b92 0x1472256c6af084d 0xd1424e819f09be 0x1eac340863706a2)) (q (w 0x9fc16182f1120a 0xebc2f680bd095a 0x21f430085eb1602 0x1f8c3ee87e50fb6) (w 0x16c21a2c7d70ede 0x91413286e904aa 0xf9c256c9b10126 0x1c46b88bb90b2a)))) (q (q (q (w 0x1e5c01d80130b9a 0x12d642588530a5e 0x114c33e86d1086d 0x17b419c833b01d6) (w 0x1eac16689e70be2 0x1f3c13c82f1120a 0x1e5c429852f096a 0xd14425885f107e)) (q (w 0x12d606981510362 0x20ec45086a70bd9 0x16ac2c8454d8f26 0x1824181454f83fa) (w 0x1e4c41d854d0d1e 0x9cc0b281228a9b 0x23ac64f8139026e 0x1e4c41d8071121a))) (q (q (w 0xb0c2a6412390a2 0x298419f836f03ba 0x19d436081548a9b 0x1f3433f82e90272) (w 0x153c091823b0a9a 0x14bc530836f03ba 0x20ec3c9884910a2 0x6c41a284b5067e)) (q (w 0x12622a6c0d302a2 0xdbc27482f905fa 0x1e1c19f8a61158a 0x4dc0c4812a8933) (w 0x1c44758c9f0272 0x151411284990b9a 0xdbc17c82fd0caa 0xcfc01d801314c2)))))))) (q (q (q (q (q (q (q (w 0x1dac1d785bc8c7b 0x228444a87c50f82 0x139417882f905fa 0x2b141b7849909d2) (w 0x180431e8601067e 0x6c41a284b50a9a 0xeba24cc0d302a2 0x21344228d470a5e)) (q (w 0x195427484e5044a 0x215c3008b01158a 0xcfc530889703ba 0x34c1a2849910b2) (w 0x16f21a2c1b102a2 0x22840ee8ab508a2 0xdbc4898b01075e 0x180419f8a610bd6))) (q (q (w 0x206c413881f1052 0x15dc41087d50efa 0x34c0a881b1068a 0x184c18b8cac82a3) (w 0xcec33e86ef0dee 0x8942c841b18672 0x1734091434583fa 0x14240d88371068a)) (q (w 0x214429787931076 0x12663f185c91092 0x6c40f081d517b1 0x756297836f06e6) (w 0x20ec2e488510932 0x1f8c06988490f26 0xa2c39d449990ae 0x1ec0b844b58eb6)))) (q (q (q (w 0x38c0708325015e 0x65c33a815500fa 0x298c1a483b480fb 0x26ac09787bd09ee) (w 0x15360af870b0693 0x1ef427b84bf1335 0x1c421c866f097f 0x153619b854d0b9a)) (q (w 0x57c38582f51b0d 0x1dbc2a6836f11a2 0x15362e481510fae 0x6ec319801b1395) (w 0x14bc1cc8bbd0ab2 0x11c344866f0d2e 0x12d439e87370e4a 0xd2438041bb8476))) (q (q (w 0x34c0dd828b02be 0xbfc17e836b1a6a 0xcf419b815105e2 0x32ba0ddc33b0672) (w 0x1d5c1a4c52f0402 0x15663ae875b0e8e 0x1c5c38187130691 0x1564286892d0e32)) (q (w 0x1734038825904ae 0xce419d81bb06e6 0x172424c8151067a 0x11d20ddc54d01a6) (w 0x1c412a85590bb2 0xbf417c83710b9a 0x96438a434986de 0x143449685cd00e2))))) (q (q (q (q (w 0xdbc1b882ff0692 0x544069854d0376 0x16520ddc5c90932 0x35c42328bb90582) (w 0xa2c2e6874500e2 0x1f9405483390676 0xe6a160c8530f2e 0x1d9409a89c704fa)) (q (w 0xbfc17e87450516 0x14bc160836f05f2 0x6ec3f2884b10a6 0x12640a880d30b92) (w 0xb062ff898c8377 0x71a1a4c1bb0fbd 0x11a40e3c4bb02ee 0x24dc03e439b83d2))) (q (q (w 0x1e2c419873f0ae2 0x17fc2458637173e 0x11a428686651236 0xcec19c8337108a) (w 0x2e7448d44bb86e6 0x12ec234850d02ee 0x9f4103439b8736 0x8fc10d8045002e)) (q (w 0x26b468489c7030e 0x71c3af404588ea 0xdbc1b881e9008a 0x6ec24c85870736) (w 0x1161a4815101a6 0x11a40e3c17706f1 0xde617f873f040f 0x1f20b5c17902d5)))) (q (q (q (w 0x5ac49b871b04ba 0x11a43c588330e7e 0xdcc19d8339066e 0x4fa0b5c20706f2) (w 0x71c3af89c704fa 0x5ac1b782ff0e7e 0x12640a88349008a 0x1160dd88590376)) (q (w 0x1f60ee82f700f9 0xb0c09a845f0605 0x1d0c14583fb0ec6 0xd14091823b00fa) (w 0x2984297836f03ba 0x21243f18851067e 0x544069883b0f26 0x1f62e480450c9a))) (q (q (w 0x1aac32a85ab0d19 0xbf4145827f0152 0x1f5c32688d105e2 0x2ad405841238ede) (w 0xd44227819f0b52 0x48c1b789970c6e 0x17ac58085ed017a 0x1dbc3ed87dd10fa)) (q (w 0x99c06c41238c02 0x14bc33e866f075e 0x1cf4392873b008e 0x148c2b68a16808f) (w 0x1fc07c416b8bc2 0x1d1c38081390b4a 0x34240b880b3096a 0x104406982f302e6)))))) (q (q (q (q (q (w 0x12c4337407f8852 0x5ac145807e8377 0x15141f78225008e 0xbfc27186550b4e) (w 0x94c0ee82f105f2 0x1804530836f1226 0x172403e8123067e 0x11e02280d302a2)) (q (w 0xbe40ee878b0b5d 0x89448983ef06de 0x215c300833f0caa 0x11446a3407d94c2) (w 0x211429785eb075e 0x19541f7822500fa 0xdbc48981dd05f2 0x1f7c19f860114c2))) (q (q (w 0x114069804710ae 0xc6c0b08992808b 0x11e5dc89ff00e2 0x2ad402382271511) (w 0x1dcc39782bb1386 0x1fc428487f90fa2 0x11e15380d3008a 0x8740b7849b0d61)) (q (w 0x163c4ff804d0636 0x147203ec2a70a12 0x89c54484df07de 0xa9c023810f00fa) (w 0x14243e887ed0ee6 0x11e06980450fe2 0x1fc43f6816108a9 0x43e53b852680ff)))) (q (q (q (w 0x1fc038820111d6 0xaec25289c309c6 0x1fe43e880d30e5e 0x284a03fc0450fe6) (w 0x334c318866f02c2 0xea091c7d10a36 0x138c4f8829101fe 0x163c03883d10246)) (q (w 0x1fcc4af87d11772 0x23ac0db816281ff 0x18cc03880d917b2 0x48c26f83b3093a) (w 0x1fb43b9851d0a36 0x1fcc4af87f10fa2 0x87c0878b388247 0x9cc115410f8fa2))) (q (q (w 0x2ad40878a890c0a 0x1fc07f812309c6 0x257c3f98509008e 0x1fe43e887730b92) (w 0x11e06980450fe2 0x5bc0cb80e30a61 0x1f4026831b043a 0xa9c284858f13fe)) (q (w 0x1fe44c866680fb 0x1dcc19b807d0b4e 0x27c203ec7fb0fda 0x9cc01440ff89ee) (w 0xa60b78321016a 0x4bc07f80d70865 0x142403e802901af 0x1fac2e4895f0fe6))))) (q (q (q (q (w 0x1f443f68773008e 0x34c02287fb0fe2 0x15c4664863a808f 0x10bc05b80af032e) (w 0x17c406f80170c0a 0xc5c0b781710456 0x27fc026831b043a 0x1f443f687730b1e)) (q (w 0x1f63f9895f0fe2 0x2c3424e80cb0dd9 0x147428d84df0766 0x169c1138bbb01ff) (w 0x1fec3f6833700fa 0x308203ec7f312be 0x33c0b087b9046a 0x137c1d9849d0cde))) (q (q (w 0x1dcc28e851b19a6 0x1f445dc80710fda 0x1fc44ff858f009a 0xec06f89b4809b) (w 0x138c4f8829102de 0x163c03883d1009a 0x1fcc4af87d11772 0x4d42818750809b)) (q (w 0x43e3e88b39021e 0x4d4278844d0cd5 0x48e27187fb0fa2 0x5c400b827d0409) (w 0x48c0b783230642 0x2ad42d886ed0d7e 0x1342d3810f01fe 0x1fe43e887ed00fa)))) (q (q (q (w 0x1fcc069895f008e 0x11e02287fb0b92 0x27fc18b82c10455 0x13619b87f30fe2) (w 0x1342d3807f0ff5 0x172406987d1066e 0x11402387eb0ff6 0x1f606b87d0809b)) (q (w 0x13403e88eb1b0d 0x257c3f980470fd6 0x1fec06987d10b92 0x11e02287f5008a) (w 0x1ee42ae83911535 0x1cbc0cb8c6903ae 0x129433781af03da 0x18d424584930942))) (q (q (w 0x13941a3819f0c6e 0x2c432a860b09d2 0x18043e887ed0ee6 0x1142e487f4809b) (w 0xc6435c891280fb 0x13940cf407f8272 0x37c664851b0c6a 0x16a4009807f02de)) (q (w 0x1fb43b9804d0076 0x9cc30088a10fe2 0xd9a026c42f0fa2 0x4d418c891308a2) (w 0x35e179817080ff 0x1fcc509804d00fe 0x257c2f587f1075e 0x11c300807d0456))))))) (q (q (q (q (q (q (w 0x1143f687d10ff2 0x11602287f501a6 0x13741f683d11a65 0x88c038851b09c6) (w 0x11e3ed803b0b9a 0x1ac29c81d91b15 0x1454023813d0b92 0x11e06987e3008a)) (q (w 0x10fc3378a350769 0x10cc27b842f0886 0x1f6c02280470faa 0x11e3f287df01a6) (w 0x215c6c38c431091 0xf4428183ed0cde 0x4bc42f81b90ec6 0x10bc6a5404d826a))) (q (q (w 0x11ec26d83ed02da 0x146c30782f909c6 0x1c4009822300d6 0x1f609785cd0076) (w 0x140c18c83ed12e1 0x1f1447182f1120a 0x172429c407f825e 0x136a087c1d901ff)) (q (w 0x48e66984e3154a 0x1fc087866f0926 0x1d5203ec12f00fa 0x207a03fc433154e) (w 0x13dc2f44151896a 0x546621815082c3 0x1d3404fc0f5013d 0x27c3df416b9456)))) (q (q (q (w 0x5446c3409f916e 0x1ddc0b084dd07a2 0x1fc21784430cde 0x4bc02280d300fa) (w 0x3fc30b407d826a 0x3fe22183ed09fa 0x3fc33781a10245 0x3fe425812f0a2a)) (q (w 0xfb421787770cdd 0xa2c27c874509b6 0x1f43b280ff1052 0x4bc023804d026a) (w 0x1d7a03ec0d3008a 0xb8a07fc443154e 0x1c447c809b8136 0x18e417382f908f6))) (q (q (w 0x11dc1d680c708b6 0x5b407984db085e 0x162c27183e901be 0x124c4448cd30c1e) (w 0x13409a80ff0cde 0x34c022812f008e 0x11fc40f40c780fa 0x12f40bb873e81ff)) (q (w 0x1ddc0698b6b01fe 0x10bc02284430cde 0x31c097813500fe 0x1140978047009a) (w 0xc1a023c07d01a6 0x2162026cb7502da 0xea023c07d008e 0xfd451c407d820e))))) (q (q (q (q (w 0x1f603e83fe80ff 0x31e06f80f50799 0x207c39d815f0e2d 0x1ee03d811081ff) (w 0x246a088c9b112fd 0x1b2c04d84e305ce 0x35c3ef409b8926 0x25ec1904123808e)) (q (w 0xf7c1848af904da 0x17413781110a72 0xffc2218949071e 0x64202ec16f01be) (w 0x3620a8c457086a 0x102438c871307a6 0x123c29184110746 0xe644fa848b092e))) (q (q (w 0x26ac04480ff0186 0x33420b0c1710b2e 0x291438d409b8136 0x584217899b0352) (w 0x39c0b880171356 0x208c30d84f701da 0x14e443688570136 0x19bc0b880df0222)) (q (w 0x1760b780d700ba 0x48c02e80d710b1 0x176023804501a6 0x3d4337810f0fbd) (w 0x26e02280d30f6e 0x21dc2d983d90a71 0x140c237844303b2 0x3943b1866f0e86)))) (q (q (q (w 0x37c3e686e701ea 0x270422883f681af 0xfa466989730112 0x1efc45a888919a6) (w 0x1dac03d870902be 0x30cc4dd80ed0f82 0x5c400b810f0cde 0x11c0b7809b01ae)) (q (w 0x1ee069804500ba 0xf642cd84670b65 0x9bc1c783370352 0x25240c789050a72) (w 0x7c0ec83ff1306 0x26ec3e4410f8886 0x35c03d810f0cde 0x5bc06f80450136))) (q (q (w 0x1ee02380d300ba 0x252429c835704d1 0x1d1422181d91306 0x3d407287650cde) (w 0x1ec3f287cf0dce 0x34c02e816f01be 0xdba023c047008a 0x30a02ec7cd18ee)) (q (w 0x1ee01d84270026 0x1f5446884f908c5 0xfb41ff807d0206 0x128c12d409b8fc6) (w 0x2cc07984dd0226 0x13418383d10096 0x26c33780d7825e 0x114023864d025e)))))) (q (q (q (q (q (w 0x34c3ed876f0fae 0x43e2e885388137 0xea404989d300e2 0x44622189490912) (w 0x8c40898b130841 0x1c2a043cb01010e 0x17343ef4123822a 0x19bc076808700e2)) (q (w 0x5c406f80170222 0x11c326809b02de 0x1f8c3b787d7008a 0x12c052401781a6) (w 0x26e2d2840f07c6 0x1be427e83dd0b45 0x28542b140a58ec6 0x40c08380a500fa))) (q (q (w 0x73c1ff85fb07da 0x26a03ec12f0886 0xe640b680a581e6 0x209c42487930bce) (w 0x182088c1370b0e 0x1a0c4fa816d018a 0x21243c9883b0bce 0x185430b842f104e)) (q (w 0x4e409781110a72 0xcfc09a807d0cde 0xf4402641118c9a 0x1d8c08884f909ba) (w 0x19bc09787931092 0x193419f813500fa 0x151c2a286548223 0x165c183884482c3)))) (q (q (q (w 0x19d410c838c831f 0xb7c12281c10512 0x63c06f80f305c6 0x165c36380710b9a) (w 0xbe41738a6103ba 0x44419f816106de 0x34c09a807d0cde 0x5c19f80450c9a)) (q (w 0x3104038407d808e 0x14e443b85d107a2 0x274c5ea83810722 0xffc49d89490912) (w 0x110c326816f01be 0x86c0b082808223 0xc8c0ee80ed0542 0x29841b7816f0642))) (q (q (w 0xcfc03e81110cde 0x11406982c3002e 0x2e41494017808e 0x144c0a682cd02e6) (w 0x37c3db876f0c9a 0x13e4054890480fb 0xfb44a5853f00fa 0x1934069844307fe)) (q (w 0x1edc3f18045008e 0x1f60978017027a 0xd4405c86fb0331 0x3d4088c36f059a) (w 0x114023807d0cde 0x1f6c3f1876f0fae 0x5c09e87b701a6 0x1d3a09ec16f00fb))))) (q (q (q (q (w 0xf644e688770a02 0x122c25882690faa 0x37c07289830e5a 0x34c0ec8539027a) (w 0x5c3db8047008a 0x4f44dd866e827b 0x1f600b87b700fa 0xffc08080fd0df1)) (q (w 0x14e4515812f073e 0x76437386f118ee 0x3f619f836f003e 0x1f34080c0f5060d) (w 0x3f433787931092 0x1f419f836f0576 0x1140698047002e 0x7b41d68476827b))) (q (q (w 0x5b426d80c5085e 0x334c444858b09c6 0x1dac0ad809f116a 0x4e40b5813d0de2) (w 0x19bc0b0812f026a 0xcfc1b782bb01fa 0x114023801700fa 0x2d40c1409f81a6)) (q (w 0xc84191816f05f2 0x58404f805d18ee 0xcfc530836f03ba 0x114023801700fa) (w 0x1ec14a87b8802f 0x142023c7fb084e 0x140c55383ed085e 0x4e409b8751008e)))) (q (q (q (w 0x1fb43b9812f026a 0x1fd2023c7f10fa2 0x1464d880710b9a 0x5c02287f9008e) (w 0x13e43a8404781a6 0x144097813509b6 0x1d42028c7d10886 0x4bc09a804d0802)) (q (w 0x454386404d8ee6 0x39c397804d1356 0x1dcc028866f060e 0x11c3f587f10fa2) (w 0x5e0698045002e 0x1c2c396815f0fc9 0x11e6818298808b 0x592026c08f1915))) (q (q (w 0xcba028c139026e 0x145c090405d820a 0x123434181c901b2 0x1ee308848b0922) (w 0x2c2b287a70f49 0x172c2e980710126 0x27e2818d1080fb 0x3442069c4b30c0d)) (q (w 0x3c2e0866706c6 0x9bc0ab8961074e 0x1f400b85d301a6 0x1c404985cf0a6a) (w 0x72a07ec5cb0ba6 0x4160058643079e 0x1042db80e10d25 0x20cc42c81050e7e))))))))) (q (q (q (q (q (q (q (q (w 0x174c03880ad0f16 0xf5c00b80fd00fa 0x2e9406a407d8b96 0x11ac04f830d0716) (w 0x24e406f8c570e7e 0x1c404985b704c2 0x5c33788670ba2 0x2d1c06a866c81c3)) (q (w 0xf7406f816d0716 0x258c361830d07b2 0x20cc42c80e916da 0xb64097800b0f16) (w 0xf5c07080170cde 0x35603e82d90b96 0x32d428183db02ad 0x3a45b6896312de))) (q (q (w 0x38616c812f0016 0x1e2c41986d710b1 0x19bc16c80e101fb 0xf5c00b807d01aa) (w 0xdb42f2407d8b96 0x21640ed807081ab 0x354011875f0cae 0x12cc21840e1802e)) (q (w 0x190a082c383070a 0x29742e580e1086a 0x1a2070c5cf0886 0x52c2cf82e100aa) (w 0xc3430e807509ba 0x132c13588c907ea 0x18b449881570992 0x2a142e783f904de)))) (q (q (q (w 0x5c2e985e50bea 0xe0c04f8a3880ab 0x174c038809300aa 0x15600b85cf0bea) (w 0x1542e782c30191 0xf5c03e80e10b96 0x12cc2be8aac80ab 0xa94544406984de)) (q (w 0xf442f585f10b1e 0x1a426d84dd085e 0x12042e487dd10fa 0x1d6326876f0a7e) (w 0x310c079853700c1 0x95403a866f0c42 0x2cc385825304ae 0xbd414c83e5025e))) (q (q (w 0x1c404989b10b6e 0x1f6c3b787d70b9a 0x141c0f9872c80fb 0x17f424382b90056) (w 0x2c0c245867d0dea 0x1f5c271880b0a36 0xd02015c7e50ede 0x17c46208609073a)) (q (w 0x137421783d10bd6 0x1f7443e85dd09b6 0x95c12a802b0b92 0xa6409780b301be) (w 0x1c404989b10b6e 0x1dbc3eb82c30b9a 0xae3ed87e50d06 0x14bc0948517050d))))) (q (q (q (q (w 0x279437185ff1432 0x123424a849101f6 0x19bc31083990916 0x1f43f286830056) (w 0x18ac3eb876f0fb6 0x238c0b8402b802e 0x95419c855880fb 0x9941b7878504ae)) (q (w 0x12cc2be864905ce 0x1c4326850304de 0x32600b85cd0b92 0xc9428d837f09e1) (w 0x30c07c848b0db2 0x31041c8801d090e 0x95468184dd07a2 0x4e409b80df04ae))) (q (q (w 0x9941f2812f026a 0x11c406489b10b6e 0x24c326802b0586 0x182064c5cd00e2) (w 0x138c281851b0eae 0x210c0df88fe81c3 0x38426e83d116ea 0x165c062811b0d2e)) (q (w 0x4e409b80f304ae 0x9941f2812f026a 0x32433789b10b6e 0x173403880930b92) (w 0x287a064c02b0586 0x12cc1dd40fb8876 0x23fc41783248237 0x1e9400981ab01f2)))) (q (q (q (w 0x95c12a8d031572 0x99409c813701be 0x1c404989b10b6e 0x11c43fe85cd0b92) (w 0x48602a802b0586 0x122c03081c9107d 0x18bc42541298a36 0x6ac26c413d9056)) (q (w 0x2dd404d8bbd07a2 0x4a4271813d0732 0x3b4079812f02c6 0xf940b9817101be) (w 0x2b84061414b8b2e 0x147420984050252 0x21d20abc089011e 0x212c19f86c302da))) (q (q (w 0x18820b5c5971056 0x30c2b7818380c2 0x5ac1cc869915c2 0x52c047808902ae) (w 0x297c5ba414b8b2e 0x4a409e84e302af 0x4840a5866e8253 0x15400b802b0192)) (q (w 0x1f6281807c8057 0x17c2da81c104a1 0x50c03284dd02d2 0x196185893c80bf) (w 0x10ec367805f02fd 0x2bcc281875c80bf 0x17bc2f885ff0a5e 0x10bc173836f0632)))))) (q (q (q (q (q (w 0x22e449d892f001a 0x5cc0b88d0901be 0x174403280a30ffa 0x3c129803e801b) (w 0x12ac0bf871b0c86 0x17c21a40c98a06 0x190c0078511007e 0x3403c80c90e36)) (q (w 0x16142e8829d0e4e 0x1f7c42284170ffa 0x19405180550056 0x2a7c5de400d802e) (w 0xfe28d884d0916 0xe540f082ab1a8d 0x225c272854f0bd6 0x14bc5de8bd914c2))) (q (q (w 0x6ac01f884d10b2 0x24ec3d285d1085e 0x1ff41f2817301be 0x914352403f8146) (w 0x153c43a81dd04be 0x14bc19f8a61112e 0x17e3c5884d10b2 0xfc04785d1082e)) (q (w 0x1f7c422823b001a 0xc92006c0550056 0x954419873f01c6 0x16dc681826504ae) (w 0x1c41df80931362 0xac3ef8017001a 0x20cc0c1400d80aa 0x5cc0b880f302c6)))) (q (q (q (w 0x104c1d5403f87ca 0x20cc09f8183029a 0x60a032c39915c2 0x19419f868302c2) (w 0xfc04780890186 0x211401fc39915c2 0x1f7c006866f0b2e 0x142006c0550056)) (q (w 0x2bba015c8ff04e6 0x10bc2f8826d0632 0x5cc0b880df1276 0x19608785f680a3) (w 0x14e4184872116a5 0x252c28983810ba2 0x1944ea84db07fe 0x216419f82b50886))) (q (q (w 0x15422180650fbe 0x19600b800d0b9a 0x3f41e8809f09b9 0x3260b88b77025e) (w 0x1cfc234830d006d 0xc1c0b680e710ea 0xde00b8597108a 0x19433787df0192)) (q (w 0x19600685cd00aa 0x252c083810b03c5 0x1eb422183ff078e 0x1f7c2e4853908ae) (w 0x27202ec44300ba 0xc3426e87e509fe 0xf44618812f01ae 0x19bc5ba83071362))))) (q (q (q (q (w 0x1f5c3b787db00ba 0xdb44fd405d8126 0xffa04ec4430bea 0x41e04987ad16e6) (w 0x15f4267830b10b5 0x18b41b2870706c2 0x172403e86650a72 0x3840ab407d8bea)) (q (w 0x4a406483e500fa 0x4d4079859702c6 0x26c42db83e5025e 0x24c02e81070cde) (w 0x15400b806500e2 0xdb45d0400d801a 0x208a02ac4430bea 0x196006805d8b96))) (q (q (w 0x26c44108577023d 0x1f542e680710b92 0x24c0158c9e80fb 0xa42a785cd00e2) (w 0x7742e488210aee 0x20a419f8a61112e 0x1f5440d877d00fa 0x340328823103e)) (q (w 0x19bc23f89b08053 0x1c2015c7d5013a 0x19601485cd020e 0x3cc12a81a50135) (w 0xc1c53089b101da 0xcfc032866f0732 0x1c4049802b1052 0x1df43ea82c30b9a)))) (q (q (q (w 0xa402e881f1036 0x34411800d002e 0x162469c8b7a801b 0x28c41b9872d05ce) (w 0xf9409780748053 0x24c4d8825704aa 0xa42e6825300e2 0x1edc20b80850e16)) (q (w 0x7541a281188053 0x23fc38c402b8a5e 0xcdc64f405d918e 0x337413c85b90e7a) (w 0x121c02784b706ba 0x13741e88c410722 0x14fc02e848100d2 0x24c129812f01be))) (q (q (w 0x105c2a989b10b6e 0xa42e680710b92 0x63420982d28053 0x11f404484590186) (w 0x26ec026849115c2 0x196c1cc80f513ba 0x1f5c3b787db0f6e 0x2fc2a0861280cb)) (q (w 0x4dc0eb82e90dee 0x26ec2ef89e7042e 0x12b2034c27901ea 0x16dc1f28bb901e6) (w 0x172404987c7112a 0x165c2e6806900e2 0x1934014866f00ca 0x5c00685cb0c56))))))) (q (q (q (q (q (q (w 0x95c04884228053 0x6d448885530b6e 0x21f42e680710126 0x1dbc3ed87b70b92) (w 0x944b440758c56 0x121c037857f0a0e 0x96027874d0bfa 0x8bc19f84e50cb1)) (q (w 0x1be421882f10a6 0x244403eca2d1095 0xa5411a806f0402 0x174240802504f2) (w 0x4d409c80df1a06 0x26c42db809304a6 0x105c2e680710aa6 0x98c2e483e100ea))) (q (q (w 0x1b0a012c11b01f6 0x3d4034833f02c2 0x58c66080c280bb 0x1b0c0308ae101e6) (w 0x1f3c32d83990d06 0x165c02e87c50f82 0xa4012866f00ca 0x3400b862b0b96)) (q (w 0xaf2014c7df004b 0x297c2d640699066 0x4e409b809f1a06 0x1c44d88093025e) (w 0x1f2423885510ba6 0x1be012800d0052 0x1762ef818500b9 0x1bc33787c90fbe)))) (q (q (q (w 0x9400680170c56 0x1d62178a6880df 0x170a044c9e10e92 0x2d442ad82ef0ada) (w 0x2460c2818b0f06 0x20cc48c81f916a1 0x26e02689b1048a 0x20cc426802b024d)) (q (w 0x26c03885d1108a 0xae00b864d0c56 0x10bc51c8af90cc1 0x2762f685f10bfe) (w 0x1f2401480910055 0x5c037800d004a 0x1f143b5803e8057 0xac337806500ba))) (q (q (w 0x3400b862b00de 0x943e4402b804a 0x4dc095403f801a 0x141417682e90436) (w 0xcfc44b8a2d1252 0x1e2c419885900d2 0xa402ec279009a 0x96012802b007e)) (q (w 0x252a014c05d0fbd 0x191c2fc843113a2 0x260c37580df0ac2 0x252a01fc1d90886) (w 0x12dc1ae872d151e 0xfe00f8443007e 0xb7439f88170325 0x21643af89350046))))) (q (q (q (q (w 0x35437381050016 0x7c0ec85cb007e 0x8e00b8025001a 0x13fc277861f0e99) (w 0x3f43ef403f8a06 0x122c2f280f502de 0x172c3e480f500c6 0x9400680230cde)) (q (w 0x11240d34023802e 0xfc02ec5f7100a 0x1f3a01fc01f0f6e 0x1edc3e0803f00f6) (w 0x14e400f866f0ed6 0x19bc1cc83070ce6 0xfe3e2876b003e 0x18e22186270905))) (q (q (w 0xe84620826f14bd 0x114c21b40658722 0x24aa034c5f10bda 0x31c2db406f87a2) (w 0x14ca03dc9b1025e 0x9c405040918316 0x5cc168808d04f6 0x2fe1508282813f)) (q (w 0x3d4063c1d90cdd 0xb3a064c5390f6e 0x6d404682d1017e 0x2bc52c40438086) (w 0x244461b80490436 0x2fe07580f102da 0x10e0b7804302e5 0x3560ec83070cdd)))) (q (q (q (w 0x38620c80f50375 0x26200cc0191229 0x645dc40fb888a 0x201434885f68033) (w 0x10bc60c859481fb 0x354c48a41058be2 0x43e10980708217 0x1c208fc21100e1)) (q (w 0x14f40384121849a 0x4a611d8966824f 0x1da2095c7b100e1 0x2e4403841438476) (w 0x55e11d87a28297 0x1c20b4c23b12a9 0x8ec189416b83a2 0x5600a807082db))) (q (q (w 0x1c20bfc23b06b1 0x8ec1fe418b83ca 0x63e4e78070831b 0x1c20ccc8dd00e1) (w 0x8ec1ba419f8fee 0x34e11d80d28343 0x2f1a038c0a300e1 0x28e32486451412)) (q (w 0x3bc0c380f70379 0xc5c0da887b05a2 0x151c2a085ec834b 0x28e25b80a2834f) (w 0x8407780f70225 0xb9c177873f0146 0x2d4416881f903fe 0x21143ef891906a6)))))) (q (q (q (q (q (w 0xb0c3fa878b1066 0x8408588448147 0x28c13a852d00aa 0x15600b897f0586) (w 0x11602b82f50089 0x15742f7856d1591 0x121c2428391085e 0x15e25b82d101be)) (q (w 0x5e421240a38042 0x69c1bb88588217 0x1542c387df04f2 0x1e2c04d41798fea) (w 0x5e43ef82c30fea 0x85c0488caa8137 0x31dc09c8845009a 0x9dc16382c50312))) (q (q (w 0x29840ee82e90d42 0x216419f8161112e 0x5c02a862b0b0e 0x1ec3ef87f50136) (w 0x260c01040558136 0xb0c06f80f501c2 0x692048c5b700f7 0xdcc43d82a705da)) (q (w 0x1b243fd409b86e2 0x152070c7730fd6 0x40442540558b92 0xbbc02941798b2e) (w 0x1a0c09e40538e8a 0x1b9c18384b4827b 0x173c02a41a58b2e 0xcfc5ab888e80ab)))) (q (q (q (w 0x6e622484568353 0x3ea0ddc38509d9 0xa43fa40fb896e 0x1fd401288228053) (w 0x3060608844837b 0x6f402a84f7013a 0xa601487df04f2 0x6d44c7836b16a1)) (q (w 0x1f40e0c279193e 0xa203ec2790402 0xac4114029807a 0xa34426402b8fea) (w 0x69c3c581c790b2 0xa401587df04f2 0x1f5c022402b80aa 0xac3fa80290ede))) (q (q (w 0xcec64d809c808b 0x326409c81370672 0x353c5138c9f0a1a 0x11413c884d08d6) (w 0x1543fa802b0c9a 0x69c0e3402b8052 0x1e2c01587df04f2 0x3f2014c0550052)) (q (w 0x1541618805191a 0x5c093802b8052 0x14e401187f4808b 0x208c00b802b00aa) (w 0x7640bc80208057 0xac014809d8586 0x31a015c0550a72 0x5843c5884d024a))))) (q (q (q (q (w 0xa4161802b067e 0x1fd400b862b0fbe 0x1fd401180550a72 0x5dc253402b9046) (w 0x1f7c373875f0986 0x31e00b87f50056 0x31c02989350e7d 0x1163ef87f5008a)) (q (w 0xac02280290121 0x24b2015cd870053 0x22c47f40458a1a 0x327c5848277058a) (w 0xd52045c2e906e2 0xb2c110825704e2 0x21ea048c36f06e6 0x572063c1fb04aa))) (q (q (w 0xdbc1b980910696 0x18ac326887d0232 0x31c0da87d70ede 0x1f743e887db002e) (w 0x281c15b412580aa 0x17d440280fd0c46 0x1541618539024a 0x1f5401585cb002e)) (q (w 0x6d400c41798052 0x1fcc3f8895f0402 0x6613c81a70ee6 0x6cc19c824108f5) (w 0x69c5a8836f06e6 0x5e4015801904f2 0x1cf20e3c0550c9a 0x6d40e085df0146)))) (q (q (q (w 0x6c2051c2790586 0xcec0d9878310c6 0x327c09b81391932 0x28c42182011656) (w 0x28e13c81a70c56 0x26c089836b0a09 0x15c01080f701de 0xb443c3873d03f2)) (q (w 0x69c16181b50382 0x15e17782e704f2 0xba417782ed0145 0x15400c81c705ce) (w 0xac00b81790c9a 0x213c2eb885a8137 0x201407e82b30562 0x15416185390136))) (q (q (w 0xa42e580170052 0x28e092802a8137 0xdbc38b804511ad 0xac00c88ef036a) (w 0x1934014805516a2 0xc7a022c0a30136 0x1a340fe89ff044e 0xaac30985090de6)) (q (w 0x1fcc11587f112be 0x327a077c1a70ee6 0x15c42184b5067a 0x11407782ef0056) (w 0xa402a80a304f2 0x26c00b862b0c9a 0x11427b805c808b 0x5c02a82c30a72)))))))) (q (q (q (q (q (w 0x11601485cb0136 0xdbc1b9834d02b9 0x26e1768cb680bb 0x6d4063805d05d2) (w 0x1f4443e87db0fca 0x1143b787d70fba 0x19445dc40a380aa 0x8ac4af8019193e)) (q (w 0x6a200cc2790fe6 0x1f4429884300ae 0x18ac01580a30032 0x6602a8045002e) (w 0x5bc0ec80d70041 0x15429c82c30192 0x1f443eb876f0032 0x15e02287e50fb6))) (q (q (w 0x1fb40ec80e10041 0x11400c85390586 0x27203ec05700aa 0x6402a8539008a) (w 0x1fc403d80d4813b 0x15429c82c30ee6 0xa2c3b240a38032 0x694010405380a6)) (q (w 0xa4161807b03b2 0x15449a80190a72 0xa4373805300ae 0x11602b80a3008a) (w 0x2082029c0a300f9 0x22a03dc7870d92 0x8403d8c9f0312 0xb0c015853903b2)))) (q (q (q (w 0x225c19f81610032 0x14c02b8055013a 0x28f40554019808a 0xa42e580188057) (w 0xa61c481ba8033 0xfa022cd090e45 0x1ee43df80170046 0x343fa40238032)) (q (w 0x34a011c1bd0046 0x10740a540538af2 0x23dc49d863f12fe 0x1d451c40558886) (w 0xe0c29187290d66 0x17a02bc4af0112 0x15c047808309ee 0x1f7c3fa807100a2))) (q (q (w 0x1f244bf80c1108a 0x14601180170032 0x42c3d280d10e35 0x2b845de813f0356) (w 0x2134028866f1aa6 0x2114011800b12fe 0x14600b80190f92 0x27f402fc1151865)) (q (w 0x1d343378135060e 0x1edc3b5815b003e 0xb5427540718032 0x110c3138309178e) (w 0x15609384af00aa 0x1d63378c31060d 0x1d7a03dc4f706c9 0x1d403d80a90b42))))) (q (q (q (q (w 0x1c408581150b2e 0x1c6011866f0fea 0x2db426181770a1d 0x10344d5873f0822) (w 0xc1c03880e70e36 0x49c3378d53006e 0x1f7c422801700aa 0x643e4878b0fea)) (q (w 0x347a01bc0510046 0x346a028c7d10126 0x1f7c011810b18ae 0x5c3fa846b006e) (w 0x1acc4f54037806e 0xda02ac4af0886 0x42c5124037807a 0xdc00b809308d6))) (q (q (w 0x24c02240238046 0x172c01140379272 0x1c66c38022808b 0xfa03ac67d049d) (w 0x6400687bf004a 0x34e40c682e2801b 0x27d2012c30d096e 0x105403080d9194e)) (q (w 0x9433785a5018a 0x26c41f280df0272 0x24c3f880230b6e 0x1dcc3f687b90fd6) (w 0xfe00c800d0fa2 0x8c14580191a15 0x342408a81f48033 0xdc412c81230126)))) (q (q (w 0x6418688cd0152 0xfc14584c300a2 0x66011801700e2 0x36aa01fc57d0f95) (w 0x13c420a86b908b6 0x1b4c28f851b057e 0x9140b1807307fe 0x38c0978139026a)) (w 0x16dc4d883e501be 0x1fb43b987d10046 0x6439780930fd6 0x14600b8071001a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,1121499123834781831),(5,1966227),(6,1121522766086357057),(7,131953476337832),(8,123709890961623),(10,131953946189870),(11,2031802),(12,15436562585),(15,118209714733110),(16,14362787926),(17,1966266),(18,616566985831221806749401137199),(19,1121499123834855559),(20,1139547611030438101),(21,2535561198696006806133832484716578),(23,62870636635062723996123271),(25,37782621648656803884671002),(26,16107659411),(27,702645110592462895),(28,1139531665628430507),(29,1035928528602734689),(30,1892398),(31,76171514199759366091513971),(33,4206321551456925507606),(34,1892538),(35,450395700086562830),(38,450567),(39,119309226369078),(40,126458871341242),(41,9187519004480523280431),(42,9187514500331475755122),(43,5050914273258769881255407130665058),(45,118208976740466),(46,170161123969741812274840900058752649314338),(47,1013427576117534743),(48,15052993577442018517068),(49,1121523315909517426),(50,9335092951021811613743),(51,9298280512273448853676),(52,12470516961666646032402),(53,9334597490184165007416),(55,914293953456300074),(56,1523758),(57,2028481147634191950828891317288966),(58,2028481148842970277566170609762333),(63,76473561182727483963441355),(66,139104395567159),(67,2535600812171509643803119000346630),(68,616566683599771424287074705506),(72,168799163673626796145271606815309659652124),(74,79724190720046),(75,79724190687278),(76,972895731106128019),(77,163352651960979809514298170300451946545186),(79,2332742053813524014039424399884310),(80,264949393471234821048244518918),(82,2150190459931889127200774024216590),(83,62871116281949231200190600),(86,1121523864993980569),(87,1823976541990764550),(88,563016481593196636),(95,262474420308425731350481559575),(96,1080992568865349731),(97,1841990940500246534),(98,1842020078632157194),(99,3948067138273282482221),(101,1824012830304206920),(103,1747451636638908488),(107,2535583481918945465436432171810843),(109,120960709173362),(110,534854175943384603354314457224),(116,131956429471896),(124,212942008510136900825406062598),(125,136903627317395),(127,9335088385292863995920),(128,513466988207988770),(130,5682115147490138669098),(131,14429339695),(133,136904298438801),(134,950359589014364275),(135,129205167022126),(136,1393961290517341956294181018002773818021732374),(137,1751918947952836614),(138,15100747921),(140,168799994745454401910723594452116347125794),(141,9298280541962410467443),(142,1139539913442271447),(143,102815813951534),(144,11879669806),(147,1859630),(148,8486326530504804843567),(149,6899902023371278147630),(150,75263159303789047847223432),(152,1841990941238583302),(158,123319731795601966051893335),(160,1013431426623348850),(161,76473192009122788559372335),(167,131955825270898),(168,70730499366684499979059314),(169,5608458752491461664792),(170,247603725700719154157431570448),(171,8486470650642897723439),(173,123707273224246),(175,139103321661585),(178,255045873156951779398740230154),(180,70730056608798486437978159),(181,5111635216467800313120342752149550),(182,76473192009125537338515503),(191,128655411011631),(192,9150666050926625734753),(193,1010193832474663917385515892770),(197,102816283713582),(199,71031291678273249297186862),(200,98416089710726),(201,124804368777350),(203,14905419600110310195234),(204,842267148361449518),(205,99515601338502),(207,6936818029516498550830),(208,8855473083354196598806),(209,292764215570391063),(211,7718346802),(215,14942425704640249831496),(220,124256760520818),(223,10847144912192706764806),(225,2454456319081743110180823825219618),(230,1121530462131069129),(239,1121520016703488200),(243,842273745968218226),(244,1080947481573335097),(245,1080992019110232231),(247,1121499123901980838),(248,9335174029561348718773),(260,10994736881380184383498),(261,102815948431406),(262,1842002486446235662),(276,15503638582),(277,8634112118189757825074),(278,1139534413333717165),(279,1010191112391569784469671477258),(280,1823983689890152463),(281,1121523313090437255),(282,1751930493898776586),(284,7859263322892843270280),(295,15052993577442286829597),(301,17530678889124769464139782),(305,14228750536),(306,292766414593712142),(311,16980353224),(319,11289668611578937106450),(327,1842020078632280078),(331,1139543211977154769),(332,3689641575109122867214),(333,819754100241612915),(340,123709622509772),(342,1139542659805175976),(343,299612320694526914469523030050),(347,139102986346675),(348,15052993577442018426905),(349,136351656902713),(351,1837537374155579480),(363,16107577404),(364,1892378),(365,792727002435403815),(378,450395700019347473),(381,132506252378321),(384,75264635363109005894017224),(386,626472622134709627167687671923),(388,124259243802738),(391,75263602079690012673384598),(392,20605366676720917908702815054700265506),(398,16617317549038692286377133996528386077),(403,1116992772810154000),(416,143617366974359995321851920390),(417,136904298930380),(426,2515266397298923014271456770277404),(430,136903762043084),(445,9335174030109561127026),(448,14832697501),(451,76473708734155476956676211),(454,98968060395688),(455,139102315430088),(457,517944196267687955),(465,123709286916241),(466,972895731038994479),(467,1121523315976364201),(471,544999333499256905),(474,1085491220020134100),(476,129207381745803),(478,995413729243398294),(479,9187559539076192723097),(484,8523238036351483216022),(498,6510190606),(501,1040455223813529714),(502,120960708722802),(511,118207835979890),(515,1017931725500735602),(517,92485223538487182730928146),(524,123705259122711),(525,623997044287575771271648575603),(527,98967590625448),(531,1837537375564890209),(533,9334894775043940892811),(537,139103322128538),(538,128657626120331),(539,1522263958689046546),(540,837753099413569583),(542,1049401942277414950),(543,14295916658),(545,14430134386),(547,118211661160562),(549,15101305032),(555,124258908258418),(560,9298262513267900473459),(562,35737282355225),(566,121508719665298),(572,1121498023584948377),(589,247604632505755320172889169930),(591,842273747042107549),(596,842266599142613106),(607,76473708761182023395762291),(608,6241738779),(611,9187446939189165613191),(614,9335174016363585175666),(616,123707608793245),(617,120960037904523),(619,990911229396074611),(629,1121523865665241272),(637,76170960720871012934713500),(645,1121520016233693344),(652,5838675982),(656,1841990940970115082),(661,123616354697173141394153506),(666,15705333875),(668,15705358563),(669,15436898419),(671,126458267345050),(676,34457595885251622315941935),(677,307042075775556668590215520290),(681,100059920597039),(683,9150666050926558060591),(692,76473708666594335116320883),(693,1139547609688113266),(697,1621353597059530792),(698,1837534625711849512),(699,8634112177563386011744),(701,118210990121095),(704,131957100691503),(706,9335174029561080242357),(716,76171477031510404481728626),(718,15906463915),(722,56630687957006),(727,32947139636544433371283490),(729,968390482211733654),(731,385046),(732,3691372569),(735,842271545871089778),(738,62871559003791606865297543),(739,1135039063399309484),(746,118761685139479),(749,139102651064474),(750,58830448975883),(753,1139513522344231051),(761,134704335839346),(762,139104933027954),(763,1139547610090717298),(774,136904366006386),(779,9298276030116244635762),(780,1121520564580032626),(786,626472622134709627167352127603),(787,1121520016703463538),(788,1135043461982617780),(801,16107257990),(807,1035927979517853783),(809,9298194926835480707119),(815,9187514500331541938241),(820,1625818158386462726),(821,9335169523761758765171),(823,14362820694),(824,66526963752982),(826,14315123789751604543522),(827,9150620951152905871382),(833,8389402701),(834,15053106169082507001881),(835,3350811),(837,554660008236426882932139982984),(839,2535548817783165338162096664494105),(842,3186983),(846,3350823),(847,3186987),(852,3186995),(857,1035946675981140177),(859,128656887865482),(860,2028471242300489109506482273075206),(861,1139534964968824946),(862,3318099),(866,124259646742642),(874,309515236545895639705106628618),(878,131951194357894),(885,118761685827698),(890,1121528812863414441),(894,136355885244595),(916,1135044009322422387),(956,136349106503695),(968,139100771729565),(970,9298001285247925452954),(976,124259243827314),(980,76473708738656327737770163),(981,544992186337779753),(1015,98967590600768),(1026,1139547610090455154),(1030,118761685311602),(1034,134155586953330),(1035,1121514514984001650),(1051,1135039055613829235),(1066,9335169523759611019379),(1073,29922832695026112912244742),(1074,972895730502393991),(1079,56630687973431),(1083,120960709116018),(1089,1040450275608043655),(1090,1080956830509482038),(1094,544971292731129894),(1097,118211527385238),(1098,8634112154473641828406),(1103,1062978718233084019),(1107,86322065752122),(1108,56628540203050),(1109,1139547609687883890),(1114,9150593984536427307062),(1117,1121496924475826326),(1121,139101778436253),(1127,1139547610493419634),(1132,6936818044912748806259),(1133,7969961829223347151000),(1135,1053960520640577650),(1139,842274297670213779),(1142,9298276037806315470904),(1144,128656954572938),(1148,136355549462585),(1150,544998782736703544),(1154,66524816048183),(1155,563016481592983602),(1156,12684107832),(1160,463901001343385614),(1161,563016481593065532),(1162,463924642386993199),(1163,66524816007216),(1164,1080990366620311591),(1168,118211057508499),(1180,5838856217),(1183,129207717437594),(1188,118211594494102),(1189,14094540954),(1195,9335169526510873321587),(1196,1044962120431878259),(1199,1053968764360220736),(1201,963881381267652723),(1207,8634040081488521805939),(1209,1035927975759634514),(1210,76473192180279369501606003),(1214,1135041810433212531),(1215,1925166),(1216,1121530462131003561),(1218,139103993176218),(1219,1121528813467697368),(1220,9298280537012527595635),(1221,6899902032168378056819),(1224,851278746333962378),(1228,1121520016703504534),(1229,128657626120396),(1230,68723839270941),(1237,213009),(1240,385050),(1243,180241),(1245,5838921754),(1246,10402586679),(1248,8120967241),(1254,68725987016733),(1257,76171477238713925323776114),(1260,1139539913509281979),(1262,5838921742),(1265,118761685926023),(1269,1121520017039089872),(1273,130307229155533),(1278,100065222516762),(1279,517973337956999210),(1281,9187514500331140169928),(1296,115462278439051),(1297,70730646769448074193928239),(1298,131951059394574),(1308,9335151511563212128460),(1310,123617277192009961460531234),(1320,1139531665762771132),(1348,37480722140563735033741346),(1358,9298194926832661831741),(1363,139102315061402),(1368,1378133375638200343),(1371,7932924198948072251536),(1376,5436432410),(1377,68723839270965),(1379,1121523865061089449),(1385,9150620989088540139584),(1387,68725986951197),(1408,68727597441077),(1409,68725651284021),(1412,117269494144196338226946082),(1417,122105197422654854925770786),(1418,102816485294234),(1420,139100771664029),(1431,1135011021960126620),(1432,9150638968851158327395),(1446,1139513521673158810),(1449,1121514518809747640),(1450,128107534688406),(1456,1139531665762648237),(1464,1747464832456163372),(1466,56630687907854),(1471,6510313489),(1495,1139547610761617589),(1498,120960373448861),(1502,517972787932479526),(1516,517972787999858726),(1520,1135033558256771143),(1536,9150404784419448447030),(1540,120959836577949),(1541,129206710657163),(1561,117659959230487),(1562,1035926881885814886),(1563,463901001410535438),(1564,9150620988537844391975),(1568,4966629423),(1569,56630687907887),(1576,1013430876934217881),(1577,7896026202246511779890),(1608,544971292731105297),(1610,13282196221657587449894),(1618,47832447180817),(1620,1269807),(1621,15053083652733704405030),(1633,9187527987488173162550),(1639,1121515067961442473),(1652,1080963974247751740),(1656,138554572505136),(1660,1135039057962213437),(1663,35737886433309),(1665,3154403342),(1673,100609676410927),(1680,14026358798),(1681,1135039057962213432),(1686,131953609859086),(1693,1121528812796190873),(1702,4243233079294842822703),(1705,131956831084615),(1710,1135039057962475613),(1712,83568722706479),(1731,1974318),(1732,1117024664017354841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563551 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1cbc02885190cdd 0x6400b800d0126 0x13dc01f400d80e2 0x10ec17d83b503be) (w 0x266422184af0046 0x1c400b85b701be 0x42c0a94023801a 0x24c01b893904ca)) (q (w 0x19bc00b8d610872 0x64038800d0046 0xbe42a5400d808a 0x660658b12802f) (w 0x212c4298be11779 0xde18a800c8047 0x1e4428182b70c49 0x2a2201fc00d06be))) (q (q (w 0xd3c2ca83e70696 0x3043d589ff120a 0x211442b875f109a 0xfc3fa87c90f16) (w 0x1ea201fc64d03ee 0x1e442818aa70b3a 0x340a2835f1186 0x82c4bf803e808b)) (q (w 0x127418e403f801a 0x1eac4e0806b069e 0x1d7c47c80c1120a 0x1e2c419884510ae) (w 0x2c643fa88230f92 0xfe4bf803f001a 0x2b5c2ca84030419 0x20cc42c80c1084e)))) (q (q (q (w 0x17aa028c7c90f16 0x23c421780c1106e 0x215c028875f028a 0x47c411800d109a) (w 0x33e2028c00d03ee 0x215c482898b028a 0x1443e480350fea 0xfe006897f007e)) (q (w 0xcd4095810d11e1 0x258a028c00d162a 0x3401a884500de 0x1be297884a806b) (w 0x32038c2850019 0x854006407b841e 0x20e087800c80fb 0x32045c5bf0019))) (q (q (w 0x51c006408f8292 0x28e0a2800c813b 0x32054c32d0019 0xccc00640ab8652) (w 0x32e198800c8193 0x32068c35f0019 0xdc10440d3866a 0x36601b827e81ab)) (q (w 0x32070c0370275 0x47c00640e78416 0x3de1ad800c81df 0x229a07ec32b0019) (w 0x239c006410d806e 0x47e1dc800c821f 0x32091c9d90019 0x288400641258952))))) (q (q (q (q (w 0x4de30c800c826b 0x32095c12b0019 0xdc55841398286 0x4fe5d7800c8277) (w 0x320a1cbb50019 0x302c00641459632 0x5261e4800c828f 0x96a0a5c03706a9)) (q (w 0x55c0064153806e 0x576215800c82af 0x320b0c4d30019 0x5a400641638f2a) (w 0x5e6604800c82d3 0x320c4c8d90019 0x5b4006418d893e 0x5600a800c82db))) (q (q (w 0x320bfc17f0019 0x19c006418b8316 0x6960f7800c80cf 0x320d4c1e70019) (w 0x8b400641b19316 0x6f6268800c8377 0xd020c7c18f0019 0x66400641c1806e)) (q (w 0x67e0cf800c8333 0x32013c0270019 0x248400640098012 0x726461800c838f) (w 0x320e5c0370a91 0xab400641cf969a 0x53e0a7800c83a3 0x320eac0370815)))) (q (q (q (w 0xdc06b400d8bc6 0x44601b811081af 0x10a05fc037017d 0xdc0484043806e) (w 0x2464bf884c806f 0x3440e485030071 0x19741ae89808073 0x137406584ff04de)) (q (w 0x13fc26a83bc8393 0x3f40b7866701be 0x71c14d81c9025e 0x26f401a40fd827e) (w 0x4fc20f80fd0042 0x27fc2ca85a707a2 0x7dc3e488450182 0x244073803f12fe))) (q (q (w 0x14740a98ac0806b 0x5e408284e304f6 0xf44026814d0146 0x552026c59507aa) (w 0x26745818b7f05da 0x1343af8d5d19e2 0x216406089ff0b56 0x1e2c41987f5108a)) (q (w 0x24401a88230f92 0x17c201ac1f712fe 0x3ac05a80b7112a 0x12dc2bd8088809b) (w 0x26ec07280210e7e 0x5bc3e480c10dba 0x14404e808f025e 0xd64bf803f006a)))))) (q (q (q (q (q (w 0xfe0cc808b0371 0x23e44dd80f50221 0x1fd4422885710b2 0x2263e4878b1066) (w 0x24618480a911bd 0x1f2407a86771045 0x354c23e40a98042 0x26ec09788f1085e)) (q (w 0x24401087c901ea 0xd44bf853901de 0x1e844e985988123 0x73a07ec443080e) (w 0x122c2b584cd09aa 0x4dc2fb842f12e6 0x14e40a780210152 0x2a6048803512fe))) (q (q (w 0x16cc1378a51071d 0x135445541119292 0x1e416d413f8156 0x18a43628434829b) (w 0x1e8440a844301fa 0xe341e0812c81fb 0x98c07b81590dd6 0x42423684fb06ba)) (q (w 0xffc1f6894b000a 0x3de22180c911be 0x1fd2084c035029d 0x534168412d920a) (w 0xb5a0a6c0f513ba 0x5343e44155866e 0x34c1368155029b 0xcc3a641558192)))) (q (q (q (w 0x1dac3e087cf0f72 0x55409780a31376 0x1df408040338042 0x8401987bf103e) (w 0xd404880a90212 0x17aa019cd87002a 0xd644a87cf1802 0x512048cb311091)) (q (w 0x111447840398072 0x142054c0830332 0x4ac054810192fe 0x25d44f9866a8213) (w 0x241442b415589ee 0x55401a8d870fea 0x25cc065848b066e 0x23c421780cd0882))) (q (q (w 0x8409580830332 0x33608080330212 0x40627b856909b9 0x1ba084cce90fe9) (w 0x32c1368105120e 0x213442b8109066e 0x10bc21d81011b0e 0x7dc04188f112de)) (q (w 0x4ac06680070362 0x10fc26d40078066 0x51c0c7406f89e6 0x444f186170a72) (w 0x1bc22183ed0866 0x3bc01f40118066 0x1bf46c38a38807f 0x1be27b843302c2))))) (q (q (q (q (w 0x6f40bb82bb18a5 0x9b4008816b02b6 0x34c092819100de 0x67c4bf8539007e) (w 0x34b2037c033000e 0x846c3806f00f2 0x25ca037c0070022 0xf7c1f885230916)) (q (w 0x23c421784f709ba 0x137435b85228107 0x361c04480208197 0x4401080330106) (w 0x1c4bf806f000a 0x198403f84dc800f 0x278a008c4f71b0e 0xb40bd80dd0472))) (q (q (w 0x37c20c84b10e36 0x26ec010816f1356 0x6646c3802d8f92 0x4bc01980a3013a) (w 0x4b43bc406f800e 0x5c420c8115066e 0xb40cd407f8f92 0xcc0b7807f0312)) (q (w 0x1bc04e808f025e 0xb66c380070146 0x199c43b83f51335 0xc2407e899109ee) (w 0x1be04780a30886 0x17e4fe805f02dd 0x8203fc021025e 0x1bc03f405f80be)))) (q (q (q (w 0x1c016897f0a72 0x2d4c50140078066 0x4fc2fb402d8886 0x12bc406406f900a) (w 0x2262bd80a88107 0x224010886f0c9d 0x454065844b0f92 0x4ac478842f0986)) (q (w 0x226019897f00a2 0x122c25789730041 0x2a409085c4813b 0x2a4005896e8153) (w 0x26dc03c871b0746 0x112c044841902e6 0x13e403b87c909e6 0x32c27a805101ce))) (q (q (w 0x4ac478842f013a 0x361c019800712fe 0x1fc06080568017 0x1c005897f09ee) (w 0x1ca420d40518066 0x121426a843b13d6 0x17c0b784af01be 0x1c0198051025e)) (q (w 0x42005cd870016 0x49c4bf85f500de 0x142c08b88da8023 0xffc184802d0282) (w 0x15425786270886 0x10b42f981cc805b 0x137406583f10316 0x1464bf8d8709b6))))))) (q (q (q (q (q (q (w 0x3bc02c816b033d 0x17cc27088f1000a 0x112c0b183c50c82 0x25fc1d1805109f2) (w 0x44093860d026e 0x107c03b802e80a3 0x39c077803f0242 0xc4053402f824e)) (q (w 0x3240b58369165e 0x22a017c163005e 0x58c0178095012e 0x11e4667841e805f) (w 0x9b40a6403181ce 0x5f401880c9165e 0x13d42258163005e 0x144291852909f2))) (q (q (w 0x8400881371b0e 0x1c0058127005a 0x10bc04e40118066 0x1c00883431296) (w 0xe8c4fe40118066 0xbe02a85230042 0x115c045808300bd 0x1834097802f09aa)) (q (w 0x2c008808f024e 0x17a005c033000e 0x44097800b095e 0x361c00a80070066) (w 0x155c3fa4007807a 0x5cc05f81708017 0x1a00ac0930023 0x161c00a400b8016)))) (q (q (q (w 0x1f243c58014805f 0x562c38007108a 0x134078834b0141 0xdcc0d0836f04ae) (w 0xc440638119006e 0x54060884d177a 0x1f2442289190fea 0x1c326878b1066)) (q (w 0xb2a00ac00b0c56 0xba018c27105d2 0x26c02e402f8f16 0xbc060884d018e) (w 0x216448c87f50062 0x1e2c41987c9108a 0x2c3158007002a 0x8aa00ac5c90017))) (q (q (w 0x3c405082710c0a 0x2ef4188809f009a 0x1fcc51181b50ae2 0x1fe43dc87730fda) (w 0x15cc31b402f8fe2 0x218c25086e10c0a 0x3fc025806b046a 0x13407285910b26)) (q (w 0x21540b981710b4e 0xcdc12a8241047a 0x324448289171086 0x6d40d981ad05e2) (w 0xce00381851872 0x95c5ec85430141 0x30dc008804d01e2 0xde0c3803102e6))))) (q (q (q (q (w 0x87441d80910231 0x8fc1b98371122e 0xf64548187006e 0x3c405082310495) (w 0x74c167827b1626 0x30d4178888d122e 0x1e0c41588491086 0x2140198031007a)) (q (w 0xdba019c0070c9a 0x215419b8371002e 0x27fc2ca85a707ce 0x8f402340178c9a) (w 0x7542f6403f8486 0xc07c86050d56 0x741cc804b8142 0x1dac11f8173009a))) (q (q (w 0x15c42af87c70406 0x22543e0803f0ab6 0x1f1c00b85530f8a 0x1dac3e288950f9a) (w 0x5401780070066 0x5e003800b0c9a 0x80c64a82350dc1 0x1fbc18881d3013e)) (q (w 0x257c0da8085122a 0x1ee43b987ed0fe6 0xda019c64d0fe2 0xde0da88a90126) (w 0xfe39d8d3b0041 0x30d42db85b901ea 0x2dc201bc085006e 0x16540db83e70226)))) (q (q (q (w 0x19a2028c24b13fe 0x8f45de8c95073a 0x177412b825500a2 0x16dc04985530166) (w 0x1f1444a87c71362 0x18ac32680370ed6 0x5c31585c90066 0x4200bc00b000e)) (q (w 0xedc01540119a06 0xbc448286370c72 0x9c417582ca8057 0x1eac2a181968067) (w 0x7ec2978d4d015e 0x4402680f10406 0xcc0b98d031222 0x30c6554033836a))) (q (q (w 0x13407881e10406 0x156c0b98c371222 0x24c0194037836a 0x214404980368067) (w 0xce01987930122 0x180448b82570055 0x20ac424884b0fe2 0xce00380330f06)) (q (w 0x244c32a83ef0d71 0x15605e81c10546 0x1540db801d1779 0x17b40b981710bba) (w 0x1f1c0498055875e 0x1f3c44a87cd1802 0x1dac3e087c5006a 0x5c00380150066)))))) (q (q (q (q (q (w 0x2774072803e80af 0x14bc01b403f82e6 0x18ac0498d030022 0x59a01bc0070023) (w 0x2a740ba806d0702 0xbd41b78717066e 0x19142b682e71446 0x12dc242897d0c82)) (q (w 0x394010873b0236 0x5cc4ee8c3501be 0x20ac3c18007007e 0x540038093006e) (w 0xfe0058057002e 0x4ec151836f0f71 0x8640b286090bda 0x6dc00186ab0f82))) (q (q (w 0x30c2ba40598ed6 0x92400e83b103c2 0x2c4a02fcbbd17b2 0x1ee417380471586) (w 0x1640578cc30c92 0x1342ee805f036e 0x1dac315817302e2 0x1f1402787cf0f82)) (q (w 0x172404987c7112a 0x1c00b8057007e 0x3ac1c9400b8016 0x80c0d6849a802f) (w 0x91c124817303f6 0xa7c003803f8126 0xc3a027c82b0f06 0x4cc25b875b02ea)))) (q (q (q (w 0x39411a80210e76 0x5cc4ee817101be 0x5c11840578f06 0x1c5c02b80178482) (w 0x1fc417a8b131612 0x2c14f8033009e 0x210c4158783000e 0xa7c01f404f802a)) (q (w 0x241201fc82b0f06 0x8d442481330296 0x5c0b9817100ae 0x2c2412b82550e2e) (w 0xfc3f882f51626 0x20ac421804f0c9a 0x54005829f0f06 0x440194017800e))) (q (q (w 0x460038017002a 0x193401b803d005d 0x5400b81b50022 0x1340b24011800e) (w 0x9240b9820303f6 0x9540b24017848e 0xa7c315805f0f72 0x152017c7c10ed6)) (q (w 0xbc3e680351802 0x5c400b804d0bba 0xa7c3e7809302e6 0x22543e287c10ed6) (w 0x24c00b402f8f8e 0x1f1c3e287c1053e 0x59400e855e802f 0x5c402685dd015e))))) (q (q (q (q (w 0xc442af403382e6 0x2c4c0198241047e 0x193400b87b904aa 0x1f1444a87c7005e) (w 0x54008876b0f82 0x2e005829f000e 0x2a008c6010055 0x1a005c0071952)) (q (w 0x20cc58940158126 0x80c05787f50062 0x3c4075824b0492 0x5e0038d0302e6) (w 0x215a015c065000d 0x15b424584b70c76 0x1cfc0158959090e 0x37c00b81ab0592))) (q (q (w 0x840b8812f01ca 0x5e426817301ea 0x5a017c1a30491 0x5600580150b96) (w 0x5e3e485cb0015 0x1f444f4015802a 0x173c00a403187ba 0x16dc00340158016)) (q (w 0x20cc00888568067 0x154c42c82570f16 0x173c00540118fea 0x2c24174899c806b) (w 0x31041ea823502a6 0x1cfc25b84870722 0x340c0178833109a 0x3c407280eb01be)))) (q (q (q (w 0x8442c81710fea 0x5401a817313ba 0xbe0038093000e 0xbc00385510021) (w 0x92a008c0150016 0x172c00840158142 0xbd4384400b8016 0x2e00580168023)) (q (w 0x171a00bc0450289 0x1f401880c9046e 0x692017c11f011e 0x32018c30b038a) (w 0x131c5aa8643158e 0x48c2ed835d04c6 0x5cc4d880df025e 0x2c2e7853b0126))) (q (q (w 0x28f43424035800e 0x95401bc68f06de 0x1cfc1f28d1308ca 0x1e2c04988591046) (w 0xefc01a87f51066 0xd600580070b9e 0xf0c1e5857b0d15 0x2614131807710ca)) (q (w 0xf600280170bb6 0x4bc01e807b039d 0x26c4512818104a6 0x24c3fa88230532) (w 0x1c00588330f16 0x109a01ec5cf006a 0x215c14c8b010a56 0x24c42c8823007f)))))))) (q (q (q (q (q (q (q (w 0xf43fa878b1066 0x7aa01ac007006a 0xc2c56381a50b06 0x16140dd800e807b) (w 0xc0201ec4af007a 0x12bc013886508c2 0x55c01e802f0dba 0x2adc4494027800e)) (q (w 0x1acc21d83870746 0x47427b85230a4a 0x2c01a8027002e 0x219413140278b9e) (w 0x4bc49f853f0552 0xbc049864302e2 0x2c2e78035004e 0xbe467f4027800e))) (q (q (w 0x104426b8522805f 0xd662185a507a2 0x204c4228d530149 0x24c2db89b10166) (w 0x161c00380270f16 0x2d8426340278b9e 0x34014826f0c86 0x14c0e881f1001e)) (q (w 0x14d40038581074e 0x43c0ae86dc8053 0x3a40978233061a 0x16041d3802905b2) (w 0x1c01385350016 0xbe403a875e8053 0x122c28d81c30072 0x95c12a802b090e)))) (q (q (q (w 0x37c3c588330532 0x27044d8812f02e6 0x32015c551000e 0xb9c4b782e3110a) (w 0xac4098d89055e 0x1fd43c582c30aa2 0x5cc06f88571046 0x1c4d8812f02da)) (q (w 0xbe424e88fc801b 0x4c0898675019e 0x3406081810bba 0x95412b80b31382) (w 0xa641f281731362 0x208c426802910ae 0x20cc3c580930fea 0x3601380070016))) (q (q (w 0xc3405685670349 0xae4245873f090e 0xa64118833057e 0xae401481030e7d) (w 0x208c3418833057e 0x40df824a8053 0xb0c0c680e103ee 0xdbc51e80288003)) (q (w 0x95c42c878b1066 0x121a014c0070fea 0x12dc05681030ace 0xac347873e8057) (w 0x95c01482e7034a 0x1e2c419800704aa 0x11c41187f510b2 0xa63fa8833000e))))) (q (q (q (q (w 0x4bc4b780410da9 0x204c1f289b102fe 0x2164049878b1066 0x177429086848057) (w 0xf940b989b10e7e 0x1c01480c1077e 0x208c42c878b1066 0x208c015803f109a)) (q (w 0x1e2c04988590fea 0x1c005800d1066 0x7c4007400d804e 0x2622007c1bb03a2) (w 0x69416f856500e2 0x37c0858d2305ce 0x1fd40038173144a 0xc12007c031001e))) (q (q (w 0x6ec0a482e71212 0x12c40f488ec8053 0xae42b84850916 0x3cc4788041015d) (w 0x241c217802b1026 0x2c4c58486a901b2 0x2cc01488591602 0x5cc4d880df025e)) (q (w 0xb0c00788570532 0x1fd43c58833000e 0xa602a85ea801f 0x34049800f0b01) (w 0x3601380070016 0x60c034400f8b96 0xc061826d0d9a 0x17c0d581b705ca)))) (q (q (q (w 0xf9406f80b30bba 0x1fc44af85b71362 0x1dcc3f687f30fd6 0x146a001c62b0126) (w 0x4c4039822f09ce 0x38c01c875d0266 0x208439e884307ca 0x10541274027905e)) (q (w 0x1cc015c51f0a36 0xe43ad81330262 0x207c39d83e501c6 0x14411e805e8063) (w 0x340c059852f0bba 0xe441580308073 0x19343158025004e 0x340c2db80df1362))) (q (q (w 0x292013c0930b92 0x204442180318732 0xac3ad403d8166 0x32406280d100c2) (w 0x6ac12581f70406 0x24e439d830d034a 0xe440f880f07ca 0x16dc326862b007a)) (q (w 0x24c68189b1025e 0x20ac01c882e8057 0x26c412a80270056 0x17243158d130b6e) (w 0x3c00180930c9a 0x1c005800d0b92 0x6ac18581a4804f 0x4a402f8071071a)))))) (q (q (q (q (q (w 0x26c406f80b30bba 0x1fcc3f8895f0b6e 0x24c004862b0ee6 0xa5c2dd85e08057) (w 0xc2c2bf86f509d6 0x37c0948071071a 0x1c68985b704a6 0x172401581bb0012)) (q (w 0x2c01380070376 0xda004c00f001a 0x43ad40278d06 0x674343869d051e) (w 0x22ec4078067027a 0x207c013873b004a 0x2cc06f882b1096 0x95c12a89b10b6e))) (q (q (w 0x60498d031a26 0x214c41080270e79 0x1742ee8164804f 0x9c01c852f069a) (w 0x340c12b82550166 0x38c0e0403786de 0x20bc0d387370bba 0xfe0598541032a)) (q (w 0x17740d281ab00bd 0x9c01b852f05ce 0x2cc31582c3007e 0x95c12a89b10b6e) (w 0x9e0498d031a26 0x6ac4c4843d0079 0xc3445d81a500e2 0x340c0008027004a)))) (q (q (q (w 0x17242db89b101be 0x6fc00a40018126 0x5612b8b090d2a 0x62e480010005) (w 0xb94304826d0455 0x2cc02f81ab02ca 0x16dc4d880df0bba 0x257c3fd802b0432)) (q (w 0x1dcc3f687f30fe2 0x5a2001c0930c56 0x261c4f584db0972 0x172438b84290cbe) (w 0xe940ef4025800e 0x2042013c11b095e 0x16dc4d880b30062 0xae00380931a06))) (q (q (w 0x8f41b7865113fd 0xb94173826d0bda 0x177402f81ab034a 0x9c015852f0072) (w 0x95412c8d03004a 0x344c06f812f0166 0x24c31585b71362 0x400385c90006)) (q (w 0x2c003800f0012 0x16342f64001801a 0x6c06c8c410496 0x2c2400a86a9003a) (w 0x2606a824a8007 0xe0498d030005 0x241a00ac5c90019 0x23404380bb0172))))) (q (q (q (q (w 0x17ba00dc16f02e6 0x21a00ec0b5016e 0x180c1154025811a 0x4e4089826d019e) (w 0xf944e080050026 0x1fe43f6877315a6 0x13dc01a87e88027 0x2cc00987eb097e)) (q (w 0x16dc4d885dd025e 0x1fec2e487f312be 0xa2009c7f1000e 0x18042e487f312be) (w 0x1fb43f887f90026 0x2c16180930ee6 0x40078007001a 0x181430180188027))) (q (q (w 0xa6412a80388033 0x16dc41d88511092 0x9e0498d031362 0x69c2f780191a25) (w 0x4e4478826d085e 0xec1f289c1000a 0x26c409780931a06 0x2841ce8bbc800b)) (q (w 0x95412b805102ca 0x1d5414c85dd005e 0x206c410881f0aee 0x24c6818017000a) (w 0x9c2db89b10166 0xf446908522800b 0x13dc4ba896308ba 0x144ab84bf0866)))) (q (q (q (w 0x26c4097809302da 0xe740254005800e 0x14411e8bbd0046 0x14bc12a82570bba) (w 0x212c41f88530532 0x340c0598027000a 0xb0c04985b71362 0x340058015000e)) (q (w 0x160098001001e 0xdf422885af0161 0x1aa406c8907086e 0x95c5898b090d7a) (w 0x2c04681829904aa 0x59434f8008802b 0x340c14c82551612 0x11cc2aa86348013))) (q (q (w 0x92c06c89070bda 0x2c2402486a9002a 0x2c040b882990012 0xdba004c01b003a) (w 0xd3435685ed0276 0x6dc0b280af0c12 0xa642ee825500be 0x20ec42888490122)) (q (w 0x26c405980931a06 0xc14c40158b6e 0x24c681882b1086 0xe2db89b10166) (w 0x340c004852f0051 0x6dc0e040098c02 0x20bc0d38bd90bba 0xc00485430a82))))))) (q (q (q (q (q (w 0x2cc00a86011602 0x24c2db89b11a06 0x3c00980050b92 0x2c16180070002) (w 0x30cc0194001801a 0x37c09781a88007 0x400385b702e2 0x1a002c0070126)) (q (w 0x140018001020e 0x41f583ec8007 0x402180068013 0x36000814e8017) (w 0x84007c0f50065 0x1f24006c00d0027 0x2c40f40158b92 0x660e58020802f))) (q (q (w 0x1c32f8c510ca5 0x6e00181150986 0x463b587c10021 0x111c04c400f801e) (w 0x5200ec0010006 0x13141bd4015800a 0xc04285f7099a 0x82011c001026e)) (q (w 0x9e06f80f507fe 0xca006c5cb0019 0x40378029804e 0xfcc289402b8a72) (w 0xc240458151026a 0xc40b844301f6 0x2112017c0010c1a 0xbc01080f50016)))) (q (q (q (w 0xae006802b0a72 0x401580a30051 0x22c02d80f68053 0x3ec184802f021a) (w 0x183409b8003102e 0x8c00980010a72 0x5400685390052 0x13142be88ce801b)) (q (w 0xc00085f706f6 0x1f3c06b89b08047 0x14e43e287c90046 0x1ee400f80210452) (w 0x1c006876b0f82 0x62006c0150002 0x400388f9029e 0x172c3e4800d0fea))) (q (q (w 0x9c05581108033 0x110c00385b701be 0x14e400083090d76 0x2122011c019002a) (w 0x5c07a86710016 0x8c010801781ea 0x26c2011c00d0032 0x24c28d8b750982)) (q (w 0x643e287bf000e 0x400f88b50042 0x6ba00fc00d0046 0x10bc5898477072e) (w 0x2c040128143008e 0x273407684e30e9a 0x1f1445a86710a36 0x1ee43df87cd0f9e))))) (q (q (q (q (w 0x8400b876b0f82 0x14e4000801f01fa 0x3400c8015000e 0x36c291400d800a) (w 0x13dc00180010962 0x66047802c802f 0x843dc8ca50e19 0x3400b8012803f)) (q (w 0x1c00b801f0022 0x4e006800302be 0x5cc04083270395 0x44003800101ea) (w 0x5e0038021003e 0x454010800f003d 0xc000800700c6 0x23c0c9400f801a))) (q (q (w 0x3f4441801d0012 0x2600180010962 0x7600681150005 0x540048017802e) (w 0x260078013001a 0x1fc400f85d50015 0x130c00380090f72 0x740008003001a)) (q (w 0xc2400c808a801f 0xe0008003102e 0x4407a800b0035 0x4c00680030042) (w 0x5400380090a72 0x5a001c00f003a 0x14e4009800101fa 0x140048003002a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4091,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1038,(R u39 Z1959 39),Z2966⟩,⟨(R u15 Z308 15),Z1259,Z2205,Z3417⟩,⟨Z547,Z1415,(R u109 Z2364 109),Z3896⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 (R Z1729 u2 2) 34),Z2692,Z4003⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4136,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),Z2053,Z3004⟩,⟨Z392,(R u18 Z1290 18),Z2240,Z3521⟩,⟨Z607,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2472,Z3917⟩,⟨(R u82 Z909 82),Z1780,(R u119 Z2739 119),Z4020⟩⟩,⟨⟨⟨Z194,Z4152,Z194,Z194⟩,Z1135,(R u109 Z2097 109),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2267,Z3639⟩,⟨Z652,Z1506,(R u34 (R u18 Z2551 18) 34),Z3937⟩,⟨Z948,(R u98 Z1829 98),Z2799,Z4042⟩⟩,⟨⟨Z244,Z1211,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z513 15),(R Z1391 u123 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3793⟩,⟨Z718,Z1545,Z2623,Z3958⟩,⟨(R u18 Z983 18),Z1905,(R Z2911 u128 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2972⟩,⟨(R u39 (R u15 Z315 15) 39),Z1265,(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨(R Z559 u79 79),Z1428,Z2369,Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2706,Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2057,Z3017⟩,⟨Z403,(R u18 Z1302 18),Z2252,Z3553⟩,⟨Z615,Z1479,(R (R Z2486 u111 111) u128 128),Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1795 u97 97) u103 103),Z2761,Z4027⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u109 Z2109 109),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z449 65),Z1349,Z2271,Z3670⟩,⟨(R u109 Z664 109),Z1510,(R u98 (R u82 Z2577 82) 98),Z3942⟩,⟨Z961,(R u98 Z1839 98),(R u127 (R u119 Z2834 119) 127),(R Z4046 u56 56)⟩⟩,⟨⟨Z277,Z1227,(R u98 Z2158 98),(R Z3228 u125 125)⟩,⟨Z522,Z1395,Z2343,Z3810⟩,⟨Z722,(R Z1552 u96 96),(R u119 Z2632 119),Z3982⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),Z2932,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4119,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1063,Z2011,Z2990⟩,⟨(R u39 Z319 39),Z1274,Z2228,Z3495⟩,⟨(R (R Z588 u16 16) u140 140),Z1440,Z2375,Z3909⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4012⟩⟩,⟨⟨⟨Z174,Z4144,Z174,Z174⟩,(R u82 Z1114 82),Z2067,Z3087⟩,⟨(R u1 Z411 1),(R u82 Z1316 82),Z2256,Z3582⟩,⟨(R u15 Z619 15),(R (R Z1496 u95 95) u125 125),Z2511,Z3926⟩,⟨Z926,(R u34 Z1802 34),(R Z2779 u56 56),Z4031⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4160,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1176 u95 95),(R u34 Z2122 34),Z3195⟩,⟨Z478,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2275,Z3706⟩,⟨(R (R Z695 u16 16) u142 142),Z1515,Z2594,(R Z3946 u96 96)⟩,⟨Z967,Z1852,(R u127 (R u119 Z2847 119) 127),(R Z4050 u96 96)⟩⟩,⟨⟨Z289,Z1239,Z2170,Z3319⟩,⟨(R u15 Z529 15),Z1401,(R Z2354 u45 45),Z3823⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2656,Z3986⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4123,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2026,Z2995⟩,⟨(R (R Z352 u79 79) u103 103),Z1283,Z2232,Z3503⟩,⟨Z598,Z1453,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3913⟩,⟨(R u82 Z901 82),(R u39 Z1763 39),(R u119 Z2730 119),Z4016⟩⟩,⟨⟨⟨Z186,Z4148,Z186,Z186⟩,Z1126,(R Z2089 u45 45),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),Z2261,Z3632⟩,⟨(R u15 Z632 15),Z1501,(R Z2537 u97 97),Z3933⟩,⟨Z937,(R Z1824 u164 164),Z2788,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4164 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1190,(R u34 Z2132 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z498,Z1381,(R (R u109 Z2324 109) u111 111),Z3749⟩,⟨Z713,Z1533,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3954⟩,⟨(R u18 Z973 18),(R u109 Z1886 109),(R u119 Z2888 119),Z4058⟩⟩,⟨⟨Z300,Z1248,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3325⟩,⟨Z536,Z1407,(R u109 Z2359 109),Z3854⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),Z2681,Z3995⟩,⟨Z1025,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),(R Z4077 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4095 u56 56),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,(R u39 Z1962 39),Z2968⟩,⟨(R u39 (R u15 Z309 15) 39),Z1260,(R (R Z2217 u111 111) u123 123),Z3424⟩,⟨Z548,Z1418,(R u109 Z2365 109),Z3898⟩,⟨Z830,(R u98 Z1735 98),Z2693,Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4137 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1088 18),Z2054,Z3013⟩,⟨Z400,(R u18 Z1293 18),Z2241,Z3524⟩,⟨Z612,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2482 u111 111) u128 128),Z3918⟩,⟨(R u82 Z910 82),Z1781,Z2745,Z4023⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1141,(R u109 Z2102 109),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1341,Z2268,Z3641⟩,⟨(R u109 Z653 109),Z1507,(R u34 (R u18 Z2557 18) 34),Z3938⟩,⟨Z951,(R u98 Z1836 98),Z2802,Z4043⟩⟩,⟨⟨(R Z270 u2 2),Z1212,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z517 15),(R (R Z1392 u95 95) u123 123),Z2329,Z3794⟩,⟨Z719,Z1546,Z2624,Z3959⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2912,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2978⟩,⟨(R u39 Z316 39),Z1267,Z2223,Z3489⟩,⟨(R Z560 u79 79),Z1429,Z2370,Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2707,(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R Z2058 u103 103),Z3071⟩,⟨Z404,(R u18 Z1303 18),Z2253,Z3559⟩,⟨Z616,Z1481,(R Z2487 u128 128),Z3923⟩,⟨Z917,Z1799,Z2762,Z4028⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4157,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2114 u97 97),(R Z3123 u128 128)⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2272,Z3697⟩,⟨(R Z665 u79 79),Z1512,(R u98 (R u82 Z2583 82) 98),Z3943⟩,⟨Z963,(R u98 Z1840 98),(R u127 (R u119 Z2837 119) 127),Z4047⟩⟩,⟨⟨Z283,(R Z1230 u96 96),(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨(R u15 Z524 15),Z1398,Z2344,Z3813⟩,⟨Z723,Z1617,(R Z2644 u123 123),Z3983⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4120 u56 56),Z88,Z88⟩,Z1064,(R u39 Z2013 39),Z2991⟩,⟨(R u39 (R u15 Z320 15) 39),Z1277,Z2229,Z3496⟩,⟨(R (R Z590 u16 16) u140 140),(R Z1446 u96 96),Z2381,Z3910⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1751 39),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4013⟩⟩,⟨⟨⟨Z175,(R Z4145 u56 56),Z175,Z175⟩,(R u82 Z1115 82),Z2074,Z3091⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),Z2257,Z3587⟩,⟨(R u15 Z620 15),(R (R Z1497 u95 95) u125 125),Z2512,Z3929⟩,⟨Z934,(R u34 Z1810 34),Z2781,Z4032⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4161,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1182,(R u34 Z2125 34),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z483 u2 2),Z1369,(R u109 Z2307 109),Z3742⟩,⟨(R (R Z697 u16 16) u142 142),Z1516,Z2597,Z3950⟩,⟨Z970,(R u39 Z1855 39),(R u127 (R u119 Z2850 119) 127),Z4054⟩⟩,⟨⟨Z293,Z1242,Z2174,Z3321⟩,⟨(R u15 Z530 15),Z1403,(R u109 Z2356 109),Z3847⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R Z2670 u56 56),(R Z3987 u96 96)⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2948,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4133,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2029,Z2997⟩,⟨Z353,Z1285,Z2233,Z3505⟩,⟨Z600,Z1455,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z3914 u56 56)⟩,⟨(R u82 Z903 82),(R u39 Z1764 39),Z2732,Z4017⟩⟩,⟨⟨⟨Z187,Z4149,Z187,Z187⟩,Z1129,(R u109 Z2091 109),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z424 1),(R u82 Z1328 82),Z2262,Z3633⟩,⟨(R Z643 u45 45),Z1502,(R Z2538 u97 97),Z3934⟩,⟨Z938,(R u98 Z1826 98),Z2793,Z4036⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4165,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1196,(R u34 Z2134 34),Z3220⟩,⟨(R Z509 u66 66),(R Z1388 u95 95),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3756⟩,⟨Z715,Z1534,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3955⟩,⟨(R u18 Z974 18),(R u109 Z1887 109),(R u119 Z2889 119),Z4059⟩⟩,⟨⟨(R u15 Z302 15),Z1251,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3327⟩,⟨Z541,Z1411,(R u109 Z2361 109),Z3866⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),Z2682,Z3996⟩,⟨Z1027,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4097,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R u39 Z1965 39),Z2969⟩,⟨(R u39 Z310 39),Z1262,(R (R Z2219 u111 111) u123 123),Z3445⟩,⟨Z554,Z1423,Z2367,Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z2696,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2055,Z3015⟩,⟨Z401,(R u18 Z1297 18),Z2242,Z3545⟩,⟨Z613,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2484 u111 111) u128 128),Z3920⟩,⟨(R u82 Z912 82),Z1792,(R Z2751 u125 125),Z4025⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4154 u56 56),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u109 Z2103 109),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z446 65),Z1343,Z2269,Z3644⟩,⟨(R u109 Z654 109),Z1508,(R u34 (R u18 Z2560 18) 34),Z3939⟩,⟨Z952,(R u98 Z1837 98),Z2804,Z4044⟩⟩,⟨⟨Z275,Z1214,(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z518 15),(R (R Z1393 u95 95) u123 123),Z2341,Z3799⟩,⟨Z720,(R Z1547 u96 96),(R u119 Z2627 119),Z3960⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2920,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4117,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1057,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2981⟩,⟨(R u15 Z317 15),Z1268,Z2224,Z3491⟩,⟨(R Z564 u79 79),Z1430,Z2371,(R Z3903 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2719,(R Z4010 u56 56)⟩⟩,⟨⟨⟨Z172,Z4142,Z172,Z172⟩,(R u82 Z1109 82),(R Z2060 u103 103),Z3085⟩,⟨Z405,(R u18 Z1305 18),Z2254,Z3560⟩,⟨Z617,Z1490,Z2488,Z3924⟩,⟨Z922,(R u34 Z1800 34),Z2763,Z4029⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4158 u56 56),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u119 Z1159 119),Z2117,Z3177⟩,⟨(R u65 Z452 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2273,Z3703⟩,⟨Z671,Z1513,(R u98 (R u82 Z2586 82) 98),Z3944⟩,⟨Z964,(R u98 Z1841 98),(R u127 (R u119 Z2841 119) 127),Z4048⟩⟩,⟨⟨Z287,Z1235,(R u98 Z2161 98),Z3317⟩,⟨(R u15 Z525 15),Z1399,Z2345,Z3816⟩,⟨(R u15 Z735 15),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2647,Z3984⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4121,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1069,(R u39 Z2016 39),Z2992⟩,⟨Z329,Z1280,Z2230,Z3498⟩,⟨Z593,Z1447,Z2435,Z3911⟩,⟨(R u18 Z898 18),(R u39 Z1752 39),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4014⟩⟩,⟨⟨⟨Z184,(R Z4146 u56 56),Z184,Z184⟩,(R u82 Z1119 82),Z2080,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),Z2258,Z3602⟩,⟨(R u15 Z621 15),(R (R Z1499 u95 95) u125 125),Z2513,Z3931⟩,⟨Z935,(R u34 Z1811 34),Z2782,Z4033⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4162 u56 56),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1184,(R u34 Z2128 34),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z486,Z1370,(R u109 Z2309 109),Z3745⟩,⟨Z700,Z1525,Z2598,Z3952⟩,⟨(R u18 Z971 18),(R u39 Z1868 39),(R u119 (R Z2855 u103 103) 119),Z4056⟩⟩,⟨⟨(R Z296 u66 66),Z1245,Z2179,Z3323⟩,⟨(R u15 Z531 15),Z1404,(R u109 Z2357 109),Z3848⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),(R Z2673 u56 56),(R Z3988 u96 96)⟩,⟨Z1021,(R u98 Z1937 98),Z2958,(R (R Z4075 u56 56) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),Z2051,Z2998⟩,⟨Z380,Z1286,Z2235,Z3506⟩,⟨Z604,Z1464,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3915⟩,⟨(R u82 Z906 82),(R u39 Z1765 39),Z2736,Z4018⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4150,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1130,Z2093,Z3111⟩,⟨(R u1 Z426 1),(R u82 Z1329 82),Z2265,Z3635⟩,⟨Z650,Z1503,(R Z2539 u97 97),Z3935⟩,⟨Z940,(R u98 Z1827 98),Z2794,Z4039⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4166,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1199,(R u98 Z2145 98),Z3222⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3765⟩,⟨Z716,Z1535,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3956⟩,⟨(R u18 Z981 18),(R u109 Z1898 109),(R u119 Z2891 119),Z4060⟩⟩,⟨⟨(R u15 Z305 15),Z1254,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3328⟩,⟨Z542,Z1412,(R u109 Z2362 109),Z3868⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1723 34),Z2690,Z3999⟩,⟨Z1032,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,(R u39 Z1971 39),Z2971⟩,⟨(R u15 Z314 15),Z1264,(R (R Z2221 u111 111) u123 123),Z3449⟩,⟨Z558,Z1424,Z2368,Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z2700,Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),Z2056,Z3016⟩,⟨Z402,(R u18 Z1299 18),Z2250,Z3546⟩,⟨Z614,Z1478,(R (R Z2485 u111 111) u128 128),Z3921⟩,⟨(R u82 Z914 82),(R (R Z1794 u97 97) u103 103),Z2753,Z4026⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2106,(R Z3121 u123 123)⟩,⟨(R u65 Z447 65),Z1344,Z2270,Z3665⟩,⟨(R u109 Z663 109),Z1509,(R u34 (R u18 Z2561 18) 34),Z3941⟩,⟨Z960,(R u98 Z1838 98),Z2805,Z4045⟩⟩,⟨⟨Z276,Z1224,(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z519 15),Z1394,Z2342,Z3800⟩,⟨Z721,(R Z1548 u96 96),Z2630,Z3981⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2921,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2989⟩,⟨(R u39 (R u15 Z318 15) 39),Z1273,Z2226,Z3493⟩,⟨Z565,Z1436,Z2374,Z3907⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4011⟩⟩,⟨⟨⟨Z173,Z4143,Z173,Z173⟩,(R u82 Z1113 82),Z2064,Z3086⟩,⟨Z406,(R u18 Z1306 18),Z2255,Z3561⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2499,(R Z3925 u96 96)⟩,⟨Z924,(R u34 Z1801 34),(R Z2776 u56 56),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u119 Z1168 119),(R u34 Z2119 34),Z3194⟩,⟨Z455,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2274,Z3704⟩,⟨(R (R Z694 u16 16) u142 142),Z1514,(R u98 (R u82 Z2587 82) 98),Z3945⟩,⟨Z966,Z1850,(R u127 (R u119 Z2843 119) 127),Z4049⟩⟩,⟨⟨Z288,Z1236,Z2166,Z3318⟩,⟨Z528,Z1400,(R Z2351 u45 45),Z3817⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2655,Z3985⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1072,(R u39 Z2020 39),Z2994⟩,⟨Z332,Z1282,Z2231,Z3500⟩,⟨Z597,Z1452,Z2446,Z3912⟩,⟨(R u18 (R Z900 u2 2) 18),Z1754,(R u119 Z2729 119),Z4015⟩⟩,⟨⟨⟨Z185,Z4147,Z185,Z185⟩,(R u82 Z1120 82),(R Z2086 u45 45),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2259,Z3613⟩,⟨(R u15 Z630 15),Z1500,Z2525,Z3932⟩,⟨Z936,(R u34 Z1813 34),Z2787,Z4034⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4163 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1187,(R u34 Z2131 34),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z497,Z1375,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3747⟩,⟨Z701,Z1532,Z2610,Z3953⟩,⟨(R u18 Z972 18),(R Z1877 u45 45),(R u119 Z2886 119),Z4057⟩⟩,⟨⟨(R Z298 u66 66),Z1247,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3324⟩,⟨Z532,Z1406,(R u109 Z2358 109),Z3849⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),Z2678,Z3991⟩,⟨Z1023,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125),(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),Z2052,Z3003⟩,⟨Z383,Z1288,Z2236,Z3517⟩,⟨Z606,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3916⟩,⟨(R u82 Z907 82),Z1770,(R u119 Z2738 119),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4151,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1132,(R u109 Z2096 109),Z3113⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),Z2266,Z3637⟩,⟨(R u109 Z651 109),Z1504,Z2541,(R Z3936 u56 56)⟩,⟨Z941,(R u98 Z1828 98),Z2795,Z4041⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1205 u56 56),(R u98 Z2148 98),Z3223⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),(R (R u109 Z2327 109) u125 125),Z3774⟩,⟨Z717,Z1536,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3957 u56 56)⟩,⟨(R u18 Z982 18),(R (R Z1901 u97 97) u103 103),(R u119 Z2892 119),(R Z4061 u56 56)⟩⟩,⟨⟨(R u39 Z307 39),Z1256,Z2200,Z3372⟩,⟨Z546,Z1413,(R u109 Z2363 109),Z3895⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1726 34),Z2691,Z4002⟩,⟨Z1037,Z1955,Z2965,Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
