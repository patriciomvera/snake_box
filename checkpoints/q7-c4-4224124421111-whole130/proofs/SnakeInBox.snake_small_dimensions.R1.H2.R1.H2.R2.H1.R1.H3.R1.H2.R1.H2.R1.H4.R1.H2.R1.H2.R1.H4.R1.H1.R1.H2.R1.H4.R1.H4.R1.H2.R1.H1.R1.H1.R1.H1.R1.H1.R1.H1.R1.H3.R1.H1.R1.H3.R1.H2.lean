import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2572876 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 786467) (lf 141841429446674) (lf 141841429446674)) (lf 7315267629) (lf 114912656949392) (lf 1121530463204868280)) (node (node (lf 5570256915) (lf 14362165334) (lf 5570256915) (lf 5570256915)) (lf 12148170901) (lf 66526426882133) (lf 3195173)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 139103053717661) (lf 3490135)) (node (lf 105563922071704) (lf 13490512007) (lf 68726792233005) (lf 3473791))) (node (node (node (lf 84122371432583) (lf 105565330604086) (lf 84122371432583) (lf 84122371432583)) (lf 4362477613) (lf 133605361377491) (lf 139104597410012)) (node (node (lf 117108257235091) (lf 917600) (lf 117108257235091) (lf 117108257235091)) (lf 101717107957911) (lf 136903762043081) (lf 3309875)) (node (lf 120407060603027) (lf 68723839311931) (lf 106390194929471084095471648) (lf 3162467)) (node (lf 1417385) (lf 13490512009) (lf 64329148555347) (lf 1179754))) (node (node (node (lf 147339658756109) (lf 12483035194) (lf 147339658756109) (lf 147339658756109)) (lf 63225878454323) (lf 7852433429) (lf 3195139)) (node (node (lf 5838921751) (lf 16241279082) (lf 5838921751) (lf 5838921751)) (lf 66524279136281) (lf 12765570287955625000986) (lf 3522875)) (node (lf 121506840682651) (lf 1581121) (lf 1612345298024710182) (lf 3178861)) (node (lf 3825541159) (lf 119860459298954) (lf 68727329415253) (lf 10201382936))) (node (node (node (lf 114910844559497) (lf 133053792796736) (lf 114910844559497) (lf 114910844559497)) (lf 133603213598867) (lf 12617996333166656897094) (lf 3277079)) (node (lf 84628054252200188107210772) (lf 136901614297257) (lf 53332555816989) (lf 3260741)) (node (lf 1288081172622163990) (lf 614467) (lf 59930565173323) (lf 3342709)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 1135041812513849524) (lf 10469818396)))) (node (node (node (node (lf 1204363) (lf 1335398) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 63227623530515) (lf 68727329366109)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 16443154581) (lf 66526426882121) (lf 3326245)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 1135028616360984732) (lf 3490139)) (node (lf 352291) (lf 1646665) (lf 139104127393965) (lf 10470162460))) (node (node (node (lf 110511187370119) (lf 12214599734) (lf 110511187370119) (lf 110511187370119)) (lf 7583834161) (lf 981902380739747986) (lf 8658067577)) (node (node (lf 954848893111279762) (lf 835685) (lf 954848893111279762) (lf 954848893111279762)) (lf 101167352135830) (lf 136903761928345) (lf 3424567)) (node (lf 120409073868947) (lf 68723570860077) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 1368103) (lf 15638143177) (lf 1666395641519816754) (lf 16912613500))) (node (node (node (lf 95118293049483) (lf 12483166266) (lf 95118293049483) (lf 95118293049483)) (lf 63225610002451) (lf 14295916693) (lf 3293443)) (node (node (lf 100615582834823) (lf 16643981424) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023593) (lf 121510733439131) (lf 3326269)) (node (lf 121506840682645) (lf 35737953509409) (lf 62129454243881) (lf 3285391)) (node (lf 7046897705) (lf 7315497035) (lf 112434528969722038816768052) (lf 136349643374616))) (node (node (node (lf 936845489248239752) (lf 14630469699) (lf 936845489248239752) (lf 936845489248239752)) (lf 8929061900174174208146) (lf 119311441748167) (lf 3522841)) (node (lf 101715094462613) (lf 136901614280857) (lf 68725987057749) (lf 3211591)) (node (lf 6509830173) (lf 696393) (lf 1630362445917470794) (lf 3449251)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 66528306077753) (lf 136349911810076)))) (node (node (node (node (lf 10134560903) (lf 1335408) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 63228026183699) (lf 14020102025498824900700)) (node (node (lf 14161207443) (lf 14630600794) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 66526426865689) (lf 3162411)) (node (lf 6107144219) (lf 12550815914) (lf 778331) (lf 3318163)) (node (lf 1400995) (lf 5973352521) (lf 62129722695729) (lf 12483428410))) (node (node (node (lf 900812294652502150) (lf 12214730806) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751733905) (lf 1744981) (lf 8658034801)) (node (node (lf 1677910035) (lf 16643981413) (lf 1677910035) (lf 1677910035)) (lf 35737953558581) (lf 1117012018962432152) (lf 3178809)) (node (lf 981886983818403986) (lf 35738221912093) (lf 827491) (lf 3211625)) (node (lf 6912663591) (lf 1663051) (lf 134156727894226) (lf 100065759117336))) (node (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (lf 92487031319405306755432466) (lf 16443482325) (lf 3482023)) (node (node (lf 118209782145159) (lf 138555109113976) (lf 118209782145159) (lf 118209782145159)) (lf 94300641436780481642561560) (lf 990912328639266970) (lf 3440961)) (node (lf 990879889489084564) (lf 11806492703664302850080) (lf 66528037642281) (lf 3482023)) (node (lf 11342766217) (lf 7315628109) (lf 136905641320661) (lf 100066027552796))) (node (node (node (lf 1204243) (lf 917571) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 118761685926086) (lf 3522845)) (node (lf 119307817394327) (lf 136901614182553) (lf 68725987057693) (lf 3342667)) (node (lf 53328528777241) (lf 1745097) (lf 1941613) (lf 3375485)) (node (lf 102266125508770) (lf 13960298694) (lf 13872528070710125199416) (lf 12482723875)))) (node (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (lf 401447) (lf 120410953392339) (lf 139104597410012)) (node (node (lf 7748434236364146507923) (lf 138553095848026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828630) (lf 66526426767385) (lf 3457327)) (node (lf 6107389979) (lf 102816283967642) (lf 53332555735073) (lf 3473761)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 13577380161132188991536) (lf 14630912090))) (node (node (node (lf 11476885643) (lf 105565599039546) (lf 11476885643) (lf 11476885643)) (lf 105564995911824) (lf 6241853525) (lf 8657969217)) (node (node (lf 47832447000599) (lf 16241279078) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558553) (lf 51133398278171) (lf 3359035)) (node (lf 51131384569877) (lf 68723570745373) (lf 57731273482279) (lf 3391851)) (node (lf 92370185240710) (lf 14698520779) (lf 2007157) (lf 117657945423896))) (node (node (node (lf 97316510998665) (lf 12885729344) (lf 97316510998665) (lf 97316510998665)) (lf 133603213615283) (lf 1761367) (lf 3244301)) (node (lf 963870386017198214) (lf 106115288719529) (lf 1810525) (lf 3547567)) (node (lf 2214813719) (lf 12953518240) (lf 136904835670185) (lf 3506547)) (node (lf 15637815465) (lf 15906480331) (lf 139104933028053) (lf 117658213859356))) (node (node (node (lf 1812127763) (lf 119861129461846) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 118761685827734) (lf 3473695)) (node (lf 119307817394325) (lf 9150449853405299277976) (lf 121510733455517) (lf 3277139)) (node (lf 106113677893785) (lf 56630687899719) (lf 68726792478797) (lf 3359103)) (node (lf 3288703019) (lf 1513262256791060552) (lf 136905641107641) (lf 14362001443))))) (node (node (node (node (node (lf 1138823) (lf 1335392) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 1728595) (lf 136904768684216)) (node (node (lf 5570453523) (lf 14362214486) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 53332287348809) (lf 3227941)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 139103053652125) (lf 3211609)) (node (lf 105563922071696) (lf 118210990497927) (lf 110016382146554406048989228) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 7583703085) (lf 120410953375891) (lf 139104597410012)) (node (node (lf 99516339626131) (lf 16241279072) (lf 99516339626131) (lf 99516339626131)) (lf 101717107859607) (lf 119311441666201) (lf 3326259)) (node (lf 102814874558603) (lf 33539064504349) (lf 106390194929471083827036192) (lf 3309923)) (node (lf 1482921) (lf 14564335817) (lf 64329148555315) (lf 1179760))) (node (node (node (lf 86321394720907) (lf 12483076154) (lf 86321394720907) (lf 86321394720907)) (lf 63225475784723) (lf 14564368595) (lf 3227907)) (node (node (lf 10256777044238889312274) (lf 16643981418) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 35737953542169) (lf 12765570287955624935450) (lf 3244349)) (node (lf 86322065875085) (lf 35738222010417) (lf 1908841) (lf 3244397)) (node (lf 3825606697) (lf 1679437) (lf 68727329415221) (lf 10201415704))) (node (node (node (lf 114910844690577) (lf 136352327729216) (lf 114910844690577) (lf 114910844690577)) (lf 6863008549520194945170) (lf 12617996333166656897046) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 68725718605909) (lf 3293509)) (node (lf 1318945) (lf 680003) (lf 59930565173291) (lf 3252619)) (node (lf 1400875) (lf 15906611405) (lf 1135043461982617780) (lf 10469851164)))) (node (node (node (node (lf 1335435) (lf 868387) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 63228026216531) (lf 68727329366077)) (node (node (lf 14161191059) (lf 14630518874) (lf 14161191059) (lf 14161191059)) (lf 1098979476296319124) (lf 66526426882073) (lf 3162407)) (node (lf 1269787) (lf 1414162721943142426) (lf 6510338139) (lf 3178845)) (node (lf 417827) (lf 5436416071) (lf 16913375436) (lf 1179683))) (node (node (node (lf 92919001391241) (lf 12214640694) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 1089988771796639890) (lf 8658067569)) (node (node (lf 954862087250813074) (lf 868453) (lf 954862087250813074) (lf 954862087250813074)) (lf 101167352037526) (lf 1117012018962530504) (lf 3473719)) (node (lf 120409073868939) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 3691323431) (lf 14564270217) (lf 1666395641519685682) (lf 85772107743256))) (node (node (node (lf 112710479093899) (lf 133053390143546) (lf 112710479093899) (lf 112710479093899)) (lf 63225878437907) (lf 14832836821) (lf 3326211)) (node (node (lf 118207768879239) (lf 16912449648) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023577) (lf 121510733373595) (lf 3350935)) (node (lf 121506572181645) (lf 11806492703664571351088) (lf 66527500755017) (lf 3375473)) (node (lf 7046766601) (lf 6241787981) (lf 112434676543674628493180980) (lf 138548666662936))) (node (node (node (lf 936845490254913676) (lf 786499) (lf 936845490254913676) (lf 936845490254913676)) (lf 8929061901273685835922) (lf 119311441748119) (lf 3244315)) (node (lf 119307280507029) (lf 106115288604825) (lf 53332555767837) (lf 3342663)) (node (lf 4362346521) (lf 696397) (lf 1630362445917470762) (lf 3506553)) (node (lf 7181131819) (lf 1712331) (lf 66528305946681) (lf 138548935098396)))) (node (node (node (node (lf 11208302727) (lf 16241279011) (lf 11208302727) (lf 11208302727)) (lf 1062946280693907596) (lf 102157552558725185994768402) (lf 14020102025498824900668)) (node (node (lf 12013756563) (lf 14630649946) (lf 12013756563) (lf 12013756563)) (lf 31339772698647) (lf 66526963769417) (lf 3309867)) (node (lf 50031738724379) (lf 12550815898) (lf 778327) (lf 3375457)) (node (lf 1466531) (lf 7047094345) (lf 62129722499121) (lf 12886081600))) (node (node (node (lf 10403029131) (lf 133053121708086) (lf 10403029131) (lf 10403029131)) (lf 105564995944616) (lf 5973385299) (lf 8658034785)) (node (node (lf 30238247673875) (lf 16912449637) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 1117012018828214424) (lf 3211577)) (node (lf 981886983818403978) (lf 68723839311917) (lf 860261) (lf 3309929)) (node (lf 10847144912192706764834) (lf 58829979623499) (lf 134156727894194) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 117660629778496) (lf 112711552966797) (lf 112711552966797)) (lf 102816619602099) (lf 14832803989) (lf 3514795)) (node (lf 819738705199775878) (lf 106115288719541) (lf 120960977617050) (lf 3473729)) (node (lf 990879889489084556) (lf 106115288670369) (lf 108807456308923179341512744) (lf 3506545)) (node (lf 15637749927) (lf 7315496973) (lf 136905641320629) (lf 102265050841116))) (node (node (node (lf 1543675923) (lf 16241279043) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 972895731106496662) (lf 3359007)) (node (lf 101715094462601) (lf 7084382990303170461848) (lf 105181121517887267174711324) (lf 3178833)) (node (lf 53330676293661) (lf 1745101) (lf 68727060930667) (lf 3391869)) (node (lf 94569476931722) (lf 1712209) (lf 13872528070710125068344) (lf 12483584058)))) (node (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 352295) (lf 133605092925651) (lf 16980541676)) (node (node (lf 1220629) (lf 827488) (lf 1220629) (lf 1220629)) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 50031738707987) (lf 35738222026805) (lf 53332287299617) (lf 3490145)) (node (lf 1384611) (lf 14027399367) (lf 13577380161132188794928) (lf 1179744))) (node (node (node (lf 13624369291) (lf 12482797626) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 7852466261) (lf 8657838145)) (node (node (lf 3691175955) (lf 16643981414) (lf 3691175955) (lf 3691175955)) (lf 66524816023607) (lf 51133398212635) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 95507501207548606221221916) (lf 1612345848116297798) (lf 3441003)) (node (lf 100066766635142) (lf 13758980235) (lf 68727597867123) (lf 119856968712216))) (node (node (node (lf 114908697043081) (lf 12885737536) (lf 114908697043081) (lf 114908697043081)) (lf 102816619585683) (lf 48934106587207) (lf 3178773)) (node (lf 963870385950048390) (lf 106115288719513) (lf 53332555817045) (lf 3178821)) (node (lf 270363) (lf 12953452704) (lf 16644907208) (lf 3228021)) (node (lf 12416524425) (lf 13758980237) (lf 139104933028021) (lf 119857237147676))) (node (node (node (lf 3422740499) (lf 14362083414) (lf 3422740499) (lf 3422740499)) (lf 4094074901) (lf 118211594469526) (lf 3490079)) (node (lf 101715094446217) (lf 1531963) (lf 139103053766861) (lf 3293523)) (node (lf 106113677893777) (lf 1468220762355195970) (lf 68726792478765) (lf 3383707)) (node (lf 4094009387) (lf 1513271052884082760) (lf 136905574121688) (lf 14362632278))))) (node (node (node (node (node (lf 1204359) (lf 1335397) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 50033618231379) (lf 1121530463204868280)) (node (node (lf 10134659219) (lf 133055269191766) (lf 10134659219) (lf 10134659219)) (lf 12416622741) (lf 66526963769431) (lf 3260709)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 1135028616763703500) (lf 3359067)) (node (lf 1335331) (lf 14430036103) (lf 110016824868412175078228012) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 4362477609) (lf 133605092909203) (lf 1056863)) (node (node (lf 99516339658901) (lf 16643981408) (lf 99516339658901) (lf 99516339658901)) (lf 828762948696850582) (lf 136903762043033) (lf 3359031)) (node (lf 120407060603019) (lf 68723570860085) (lf 1859683) (lf 3342691)) (node (lf 1482925) (lf 15638077641) (lf 64329148424243) (lf 16241524850))) (node (node (node (lf 95117487743115) (lf 12483084346) (lf 95117487743115) (lf 95117487743115)) (lf 32439284424723) (lf 14832804051) (lf 3260675)) (node (node (lf 100615582834835) (lf 16912449642) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023605) (lf 12765570287405265141786) (lf 3277117)) (node (lf 121506572230805) (lf 35738222010401) (lf 66528037642343) (lf 3309933)) (node (lf 3288670217) (lf 5436448843) (lf 68727597867093) (lf 10201464856))) (node (node (node (lf 792721505079361672) (lf 138551351017536) (lf 792721505079361672) (lf 792721505079361672)) (lf 8929061901273753084066) (lf 12617996333166656798742) (lf 3424537)) (node (lf 88520954929301) (lf 106115288703129) (lf 68725718605901) (lf 3342661)) (node (lf 2214830105) (lf 811075) (lf 59930564976683) (lf 3375481)) (node (lf 3959791659) (lf 14832738445) (lf 2039929) (lf 10469900316)))) (node (node (node (node (lf 1335443) (lf 1335402) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 50033618214931) (lf 68727329235005)) (node (node (lf 10403111059) (lf 14630559834) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 66526963769429) (lf 3309863)) (node (lf 1946378259) (lf 102816351084699) (lf 794719) (lf 3244381)) (node (lf 811043) (lf 5973286983) (lf 15906472108) (lf 1335440))) (node (node (node (lf 110511187435657) (lf 12214648886) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 1089990970819895442) (lf 8658067553)) (node (node (lf 954862087519248530) (lf 917605) (lf 954862087519248530) (lf 954862087519248530)) (lf 100617260679318) (lf 977398781112287384) (lf 3506487)) (node (lf 837755303000948874) (lf 35738221977629) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 6912548903) (lf 15638012041) (lf 1666395090623021106) (lf 10200834072))) (node (node (node (lf 95118293082253) (lf 136351925076026) (lf 95118293082253) (lf 95118293082253)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3350935)) (node (node (lf 118209782161559) (lf 136355683172466) (lf 118209782161559) (lf 118209782161559)) (lf 94298575369917379513745432) (lf 120410684874907) (lf 3375425)) (node (lf 720662262378037388) (lf 11806492703664571351072) (lf 66527500754985) (lf 3408241)) (node (lf 11879653543) (lf 7315529805) (lf 112434676557187076642734132) (lf 10469269532))) (node (node (node (lf 936845490254913672) (lf 835651) (lf 936845490254913672) (lf 936845490254913672)) (lf 1482805) (lf 119311441649815) (lf 3391773)) (node (lf 88520954929289) (lf 136902151184553) (lf 68725987057741) (lf 3162443)) (node (lf 6509830169) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 3187075)) (node (lf 10994736881380184383522) (lf 1712327) (lf 66527500640313) (lf 12214255651)))) (node (node (node (node (lf 13355786375) (lf 16241680498) (lf 13355786375) (lf 13355786375)) (lf 3288686631) (lf 102158438002440724053245970) (lf 14020102025498824769596)) (node (node (lf 14161240211) (lf 133055537627226) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 53332287234073) (lf 3359023)) (node (lf 3959644179) (lf 12550750362) (lf 53332555800657) (lf 3408225)) (node (lf 1859747) (lf 5436416009) (lf 62129454063665) (lf 1179715))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 97318323159184) (lf 6241820755) (lf 8658034753)) (node (node (lf 3691192343) (lf 868454) (lf 3691192343) (lf 3691192343)) (lf 66524279136309) (lf 1794139) (lf 3277113)) (node (lf 981886983751221386) (lf 68723839311901) (lf 893029) (lf 3342697)) (node (lf 100616656707719) (lf 1486237360156401730) (lf 134156727763122) (lf 105563317338136))) (node (node (node (lf 918828891648401546) (lf 119859653066816) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945179827) (lf 16443416725) (lf 3547567)) (node (lf 963853893275631750) (lf 101717107974297) (lf 120960977551514) (lf 3506497)) (node (lf 990878240020267148) (lf 106115221553312) (lf 108807751456828358694338600) (lf 3391859)) (node (lf 12416589993) (lf 14027432139) (lf 139104664576213) (lf 105563585773596))) (node (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 118761685926038) (lf 3408159)) (node (lf 119307280507017) (lf 9150449853405433594024) (lf 105181121531399715324264476) (lf 3244369)) (node (lf 53330676293657) (lf 14228750536) (lf 62129722712141) (lf 3416479)) (node (lf 102266058326154) (lf 62128917192781) (lf 13872528070709319761976) (lf 12885426211)))) (node (node (node (node (lf 891803995751907463) (lf 16912769148) (lf 891803995751907463) (lf 891803995751907463)) (lf 166029477363750) (lf 118211795902611) (lf 16980541660)) (node (node (lf 10182981059645553156114) (lf 835680) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1396146124410372118) (lf 136903762043093) (lf 3162419)) (node (lf 10404369013426366930962) (lf 35738222026797) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 1417379) (lf 14564270279) (lf 13577380161131920359472) (lf 1179749))) (node (node (node (lf 13624500363) (lf 117660227125306) (lf 13624500363) (lf 13624500363)) (lf 32439284441139) (lf 7852499029) (lf 3162371)) (node (node (lf 5838659603) (lf 16912449638) (lf 5838659603) (lf 5838659603)) (lf 31339772715033) (lf 50033349713947) (lf 3473723)) (node (lf 85837127663781805736280076) (lf 95509714816837451367415836) (lf 1612345848116297766) (lf 3457387)) (node (lf 1384489) (lf 120410282221707) (lf 66528306159701) (lf 10201333784))) (node (node (node (lf 97317584773261) (lf 12885770304) (lf 97317584773261) (lf 97317584773261)) (lf 133603213631667) (lf 48934106587159) (lf 3277077)) (node (lf 1253401) (lf 136902151184567) (lf 53332555817037) (lf 3195205)) (node (lf 270359) (lf 106115221553312) (lf 16644907176) (lf 3277173)) (node (lf 15637881001) (lf 14832771277) (lf 1135043461982863572) (lf 10469769244))) (node (node (node (lf 5570224147) (lf 14362124374) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 1777753) (lf 3522847)) (node (lf 119307280490633) (lf 33539064487979) (lf 121510733389981) (lf 3359063)) (node (lf 106113677861009) (lf 1468229558448218178) (lf 68727060930637) (lf 3408255)) (node (lf 7315234859) (lf 14027432081) (lf 136905574121656) (lf 14630469667))))) (node (node (node (node (node (lf 1335431) (lf 835619) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 63227757764691) (lf 2072701)) (node (node (lf 10403094675) (lf 136353804124246) (lf 10403094675) (lf 10403094675)) (lf 16443187381) (lf 53332287348761) (lf 3309861)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 995415378645057692) (lf 3391835)) (node (lf 319523) (lf 117661167575174) (lf 110016824881924623227781164) (lf 10201727000))) (node (node (node (lf 92919001325703) (lf 119858981978166) (lf 92919001325703) (lf 92919001325703)) (lf 7583703081) (lf 133605361344659) (lf 25636634718)) (node (node (lf 117108525703317) (lf 16912449632) (lf 117108525703317) (lf 117108525703317)) (lf 101167352135846) (lf 136903762026649) (lf 3408183)) (node (lf 120409073885339) (lf 33539064438813) (lf 63229100089443) (lf 3359079)) (node (lf 98967590600866) (lf 14027399305) (lf 1666395641519816786) (lf 16644178040))) (node (node (node (lf 112709673787531) (lf 12483117114) (lf 112709673787531) (lf 112709673787531)) (lf 63225878470707) (lf 16443416787) (lf 3285391)) (node (node (lf 118207768879251) (lf 16241279088) (lf 118207768879251) (lf 118207768879251)) (lf 35737953443865) (lf 121510733439179) (lf 3309885)) (node (lf 121506572230797) (lf 35738221944865) (lf 62129454243913) (lf 3342701)) (node (lf 7046832169) (lf 6241755211) (lf 68727597867061) (lf 133051108442136))) (node (node (node (lf 936836693155217544) (lf 14362001475) (lf 936836693155217544) (lf 936836693155217544)) (lf 8929043885775664726162) (lf 12617996332616565440534) (lf 3490073)) (node (lf 84122774184073) (lf 136902151184565) (lf 68725718605853) (lf 3162439)) (node (lf 4362346525) (lf 630857) (lf 58830516477995) (lf 3424633)) (node (lf 7181017131) (lf 15906480269) (lf 66528306077785) (lf 133051376877596)))) (node (node (node (node (lf 89070240874630) (lf 917539) (lf 89070240874630) (lf 89070240874630)) (lf 15906250925) (lf 63227757748243) (lf 68726792364093)) (node (node (lf 12013723795) (lf 14630568026) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 53332287332377) (lf 3326247)) (node (lf 3959660571) (lf 102816283967642) (lf 6376087639) (lf 3277149)) (node (lf 1368227) (lf 7047028807) (lf 62129722695761) (lf 12214992950))) (node (node (node (lf 900812294115631238) (lf 12214681654) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751766673) (lf 1089990970954113170) (lf 8658067521)) (node (node (lf 1237015) (lf 16241279077) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 1117012018962530456) (lf 3522871)) (node (lf 981870491076804746) (lf 68723839311925) (lf 1859746) (lf 3178857)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 134706483585203) (lf 10939990040))) (node (node (node (lf 112710479126669) (lf 138550948364346) (lf 112710479126669) (lf 112710479126669)) (lf 92487031301390908245950482) (lf 14564368533) (lf 3449251)) (node (node (lf 118209782145171) (lf 138554706460786) (lf 118209782145171) (lf 118209782145171)) (lf 94300641405253634983526424) (lf 120960977617098) (lf 3408193)) (node (lf 8117288054694580748428) (lf 11806492703664571285536) (lf 66528037642313) (lf 3457393)) (node (lf 12416524455) (lf 5436448781) (lf 139104933028083) (lf 10940022812))) (node (node (node (lf 7674638256168252833928) (lf 868419) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639475) (lf 118211661586583) (lf 3490077)) (node (lf 101715631349911) (lf 136902151184537) (lf 53332555702301) (lf 3244363)) (node (lf 6510092321) (lf 1679561) (lf 1630361895557480490) (lf 3219847)) (node (lf 102815948431499) (lf 1663175) (lf 13872528070710125199448) (lf 12215148598)))) (node (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (lf 401451) (lf 102158438020455122562727954) (lf 14020102025498287898684)) (node (node (lf 14161436819) (lf 136354072559706) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828646) (lf 66526963769369) (lf 3440943)) (node (lf 6107127827) (lf 102816283967642) (lf 53332555800609) (lf 3440993)) (node (lf 368681) (lf 7047159881) (lf 13577380161132188991568) (lf 14362476630))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (lf 105564995944592) (lf 7852433491) (lf 8657969249)) (node (node (lf 5838675991) (lf 917606) (lf 5838675991) (lf 5838675991)) (lf 35737953558569) (lf 51133398278219) (lf 3309881)) (node (lf 1286173) (lf 68723570810909) (lf 958565) (lf 3359083)) (node (lf 100066833784994) (lf 1486246156249423938) (lf 133605831098546) (lf 10201096216))) (node (node (node (lf 918828892453707914) (lf 12885688384) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816485367955) (lf 9003002018649834406036) (lf 3383707)) (node (lf 963870386017198226) (lf 136901614297269) (lf 120410617757850) (lf 3522881)) (node (lf 990879889489035404) (lf 12953518256) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 11879653513) (lf 14832738507) (lf 139104664576181) (lf 10469531676))) (node (node (node (lf 3422724115) (lf 16912449603) (lf 3422724115) (lf 3422724115)) (lf 3825639445) (lf 972895731106496662) (lf 3440927)) (node (lf 119309428007063) (lf 9150418326558640242840) (lf 139103053766869) (lf 3162451)) (node (lf 88521223381137) (lf 1630279) (lf 62129722712109) (lf 3473789)) (node (lf 1417261) (lf 62128917192777) (lf 136905641238713) (lf 12886237248)))) (node (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 133605361361107) (lf 16980476124)) (node (node (lf 86321931657363) (lf 868448) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957927) (lf 119311441764505) (lf 3277107)) (node (lf 102814874558611) (lf 35738222026781) (lf 106390194929471084095537184) (lf 3539297)) (node (lf 1482915) (lf 15638012103) (lf 1990771) (lf 1179750))) (node (node (node (lf 909820593553113227) (lf 119859250413626) (lf 909820593553113227) (lf 909820593553113227)) (lf 63225610018867) (lf 6241820693) (lf 3187075)) (node (node (lf 47832446984211) (lf 917610) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 12765570287955625001034) (lf 3506491)) (node (lf 88521223397525) (lf 95509714830349899516968988) (lf 1612345848116068390) (lf 3539307)) (node (lf 3288670247) (lf 14698504331) (lf 66528306159669) (lf 10201374744))) (node (node (node (lf 114910844559501) (lf 12885819456) (lf 114910844559501) (lf 114910844559501)) (lf 133602945163411) (lf 47834326425623) (lf 3211543)) (node (lf 48932092846103) (lf 101717107875993) (lf 68725987057755) (lf 3227973)) (node (lf 221207) (lf 581699) (lf 15638003880) (lf 3309941)) (node (lf 15637749897) (lf 15906513101) (lf 1117027414004367540) (lf 10469810204))) (node (node (node (lf 3422773267) (lf 14362132566) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 53332287348821) (lf 3178789)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 139103053766813) (lf 3424599)) (node (lf 88521156264080) (lf 14430052551) (lf 68727060930605) (lf 3441023)) (node (lf 4094042157) (lf 14027399313) (lf 136905573990584) (lf 14631067738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1612469c42108e1 0x8a43c948d58a6a 0xd7c1b2853a91af 0x61c0c6853c91b3) (w 0x23761d1837491b7 0x19ca393c77b0e4d 0x237e36686738ef6 0x1da434b48e182c2)) (q (w 0x22742a288a48d2f 0x239624b87c091c7 0x1dec36648e78a8a 0x228424b87c491d3) (w 0x4640b048eb9192 0x2134285816f11db 0x195436b48ef912e 0x2272478c3510daf))) (q (q (w 0xc4a472c8bb11ca 0x1da43b348f38216 0x2102368c6d111eb 0xe8c25948f78232) (w 0x23ee251837491f3 0x1c5a34ac77b0d29 0x23fe3b388fd8ed2 0x5bc480c50d0a45)) (q (w 0x24162a285ee9207 0x241e44781191089 0x189a484c6730e25 0x1d9232bc6570ef2) (w 0x1d9c2f9490b8ef6 0x1dec3bc47678c9e 0x189c487c713121b 0x1ae2489c5231223)))) (q (q (q (w 0x1c4434346b98ef6 0x24561b681990dc6 0x1504396c6510e59 0x24364868764922f) (w 0x246e48289198c4e 0xaa2485c90b0d49 0x1dec3a5491d855e 0x247e313859d0ef2)) (q (w 0x24861fe83ff06e9 0x1d0a491c6550cf9 0xdb42c286df0ec6 0x24960d8821c8b0b) (w 0xd42493c1e30629 0x13843f249298452 0x1e0c313492b9126 0x189c32a8784925b))) (q (q (w 0x1f9233ec67d125f 0x2bc1544931863e 0x15040d482ac9267 0x24de0658478926b) (w 0x24e628685111115 0x167249dc16f0f35 0xd44291893d8bda 0x24fe36687130e96)) (q (w 0x25060c98261001d 0x93c33f876d0d39 0xaec14b469d8332 0x2516190834a9287) (w 0x184a4a3c2870bc5 0x252631485c7064a 0x252e11385510b31 0x11e24a6c0130061))))) (q (q (q (q (w 0x98a1cdc39b0746 0x82c30d494f84fe 0x254e3b186de92a3 0x16d24aac4a50c05) (w 0xb940d349578b9e 0x256e3fd800e92b3 0x1c6a4aec2df01fd 0x258636a895f8e3a)) (q (w 0x1482327c64f0d51 0x1dd436749639212 0x49400746cf8ee6 0x1dec38249658242) (w 0x1afa4b3c7130e0b 0x1dd435d49698ca6 0x1c224b5c6750d77 0x259441f496992d2))) (q (q (w 0x1ffc00749658fe6 0x49c08f81230fff 0x2074007496592ca 0x1fde3fb800e92db) (w 0x3a4b7c803001d 0x193437247f38fe6 0x1dfe3bf862692e3 0xd6a497c92f0d5d)) (q (w 0x25624b9c61f041e 0xee426a495985d6 0x127c47d497589f6 0x1a66328869891f7) (w 0x4c24bbc2af0535 0x1a92098c1330012 0x242c14d41338ef6 0xa6c09986cc8d4b)))) (q (q (q (w 0x14c429a856892f3 0x25f632986ac92f7 0x1bfa4bfc67b0536 0x119433b89818ed2) (w 0x1bf63bd86fc9307 0x36a3bdc64f0ced 0x1fbc0074985811a 0x1a6e32a869a8fdf)) (q (w 0x214c41282bb110d 0x262627d8374930f 0x20a441284851069 0x263637e87129317) (w 0x4224c7c7750ee5 0x194c33d499185de 0x19ee25285fe8ca7 0x22924c9c1d3034d))) (q (q (w 0x265641488570576 0x664359876f0d01 0x944323869e932f 0x1fec0d346478d0a) (w 0x266636d836c8ff7 0x25640c881930621 0x207640e81a692b3 0x19360cc864d0d11)) (q (w 0x17fa344c3bf09a9 0x81c188499b8b9e 0x174c4c9499d86ae 0x264e0c785ff0c06) (w 0x11d24cfc961069d 0x64c15649a18846 0x173c2d949a3831e 0x269e3ba8706934b)))))) (q (q (q (q (q (w 0x22924d4c5cf0bf5 0x22924d5c62d0c52 0x1aa24d6c6310c6e 0xefc26746978d2e) (w 0x22e4205888e8d53 0xc8418f87ea935f 0xd3c47487789363 0x26ce19a87798c4e)) (q (w 0x26d6422831f0fc1 0x26de3f183351189 0xb3a4dcc5450a7d 0x3a167c8b1132e) (w 0x51405649a39346 0x21ea4ddc08708a6 0x22724dec5130a1a 0x149c44f49bf8a1a))) (q (q (w 0x270e28688a31383 0x200a4e2c2810159 0x44444548038a1a 0x107423a49c78fba) (w 0x63c0dc49c9893e 0x211408787e08373 0x1e0e38e87829397 0x26b445086331191)) (q (w 0x27361298310935b 0x273e062825b0551 0x222a4e8c6510e9d 0x274e3ee88a709ce) (w 0x27561b883730801 0x275e19581eb0611 0x27660d081a505ed 0x1d5a4edc3131081)))) (q (q (q (w 0x49c0bf47578ed2 0x277e01a806493bb 0x6da39bc8e90e6d 0xe1400e48e9839e) (w 0x209c0d8888e93c3 0xebc20c837493c7 0x279e0ee83ae93cb 0xd324f4c27f0625)) (q (w 0x1db431e49eb8d9a 0x664000867f13db 0x17ca4f8c1e713df 0x125c2f949f38b7a) (w 0x1d563ba875493eb 0x21724fbc6cd069d 0x15a24fcc8c30576 0x18f400049fb8762))) (q (q (w 0x263c3a6463d8c7e 0x27f62dd85aa8c7f 0x27fe14d890b0be9 0x1f22500c4450a11) (w 0x6da501c2b90576 0x7ac42641b7831e 0x195632a86c0940b 0x27d2360c5bb0c29)) (q (w 0x6c42a049f58582 0x282635c8770940f 0xd42505c4f10c21 0x15142fa4a0d8576) (w 0x194632886d2941f 0x1d3a369c5b90c31 0x1872328c3510ca2 0x14343de4a118b72))))) (q (q (q (q (w 0x285628688289427 0x133c4c4c4f71311 0x200e401800e942f 0x11ca50cc44d0bbd) (w 0x1872239c8fb018e 0x15c43694a1b8506 0x136450846d38b4e 0x287e09484d2943b)) (q (w 0x1cf2510c50d113d 0x288e35e873d8ea2 0x1862512c247060d 0x1dd439c4a278ae2) (w 0x15aa514c6a70e73 0x10aa511c3091446 0x149c2b74a2b888e 0x28be2b8861e945b))) (q (q (w 0x187a518c6550609 0x1db437b4a3388a2 0x14ea51ac6db0def 0x1db43764a378a86) (w 0x28e62ec861c8ddb 0x1e8a51dc21f0b35 0x235c3d14a3d8452 0x283e3128a0e91af)) (q (w 0xaa251fc5730c2d 0xb044314a418476 0x29161bf84789487 0x166a523c42109ad) (w 0x1da43954a498ae6 0xfc41bf83748e57 0x293619587d49497 0x293e00b801b08f5)))) (q (q (q (w 0xfc2528c44b06e9 0x23423a4a538036 0x16ec2fd886294ab 0xee41ba4a578b72) (w 0xb04155882094b3 0xe1423d4a5b855e 0x1a5e34b821c94bb 0x20e252fc1a105f1)) (q (w 0x11141ba4a6183d6 0x180c14385e094c7 0x68411b4a658bf6 0x131c1f842378472) (w 0x299e11d83188473 0x29a642d852710b9 0x15a2535c3b907e1 0x7742af46d38da6))) (q (q (w 0x6e2536c5fb0bfe 0x29c61548a6f839e 0x1ebc0074a73855a 0x44f686da8f5f) (w 0x253c1ac46db86da 0x8f412289ee93db 0x66e0cd800e94eb 0xd6c1ac81d505ed)) (q (w 0x288e0f58a2294ef 0xab253cc5250b65 0x163430c4a7b84ba 0xa7253ec375089a) (w 0x15642fd46978d2e 0x267e4cf851e94ff 0x24da540c71d0ea5 0x11442d8493791f6))))))) (q (q (q (q (q (q (w 0x2a1620f84d31507 0x7762fd81dd0bfd 0x2a1e23d839d08e9 0x1a2323c6470331) (w 0x147a544c3dd07ca 0x134a545c1611212 0x582546c4d707ae 0x16da547c513016e)) (q (w 0x1dd433a4a9184ba 0x189c48685f29527 0x147a54ac5bb121b 0x269c3be4a979222) (w 0x137c31384bf1533 0xc2254dc50b0c5a 0x16bc2ef496b92d6 0xc0c2d64a9d8506))) (q (q (w 0x15cc2b44a9f8ade 0x541d080309543 0xd62552c1db1547 0x2a4c3834aa782f2) (w 0x46426188ed0e0f 0xdb44a986f49527 0x101436d43f987f2 0x1e043134405881a)) (q (w 0x148a3a8c7510deb 0x43c0b047819212 0x2aa626f84c292a7 0x259e26089670a3d) (w 0xedc32586cb0de1 0x2a0438d4aab8002 0x151c1fb85968e37 0x24be49782989503)))) (q (q (q (w 0x5824bec97d0e01 0x1dec14c4aad8cfa 0x1bfc47e851e955f 0x1e063c081608dff) (w 0x23f6060898302c1 0xd724c1c4970a3d 0x136454b4ab18462 0x2ad60e681b89567)) (q (w 0x1dd43bec77d0c4d 0x1e0c38047738ee6 0x23b23c1c4650c4e 0x13c454b4ab78cfa) (w 0x2aee3b986109573 0xdb255ec4df152d 0x8407f46e58dca 0x1e0e0608782957f))) (q (q (w 0x1e12380c71d0e01 0x189c1858ac18caa 0x1abe36c86ae9587 0x2b1605c82c1125d) (w 0x2b1e238801908e9 0xd72564c175152d 0x8c0344acb855e 0x2b36357829c8047)) (q (w 0x2b3e00d80190555 0x165c3a7c7510e9d 0xaa400b81b88ea3 0x4645614ad1854e) (w 0x2b56060816095a7 0x1d7a56bc9190be9 0xdb42e586e30e22 0x2b6e2a2853a95b3))))) (q (q (q (q (w 0x1c5e38b898108c5 0xdb256ec2d9054d 0x30414c46df8dbe 0x2b862e7861895bf) (w 0x2a9a571c1190615 0x74c2af4ae585de 0x186a574c60315cf 0x1b8c1b64aeb8b9e)) (q (w 0x2bb628886268dc7 0x16c42db82830bc5 0xdb44b8868e95df 0x161610085848d1f) (w 0xdb24b8c8ff0bdd 0x129c2ff4a35946a 0x1c2638e870895e3 0x189a579c12b09ad))) (q (q (w 0x29c22b4ac19582 0x2b06560830688af 0x148257ac2af06b1 0x243e26f8aed121e) (w 0x1302576c9110a41 0xd4254cc6271532 0x5c1534af78572 0xb742ff4af98552)) (q (w 0x25360e8894c95f7 0x14ba4e2c0891389 0x64c134452f832a 0x99e0c9826684d3) (w 0x7ca0f8c19103e1 0x64c13541f38322 0x9960c9826484d7 0x7d2131c19304c5)))) (q (q (q (w 0x64c4a741f58322 0x6ee0c781ba929f 0x2412474c18f11d1 0x14cc2a949058c62) (w 0x172e29b85ca8aa7 0xeda481c63b1205 0xd841da43b786c2 0x7b60c481ec876b)) (q (w 0x155a2aac5330aa9 0x14dc2e645578a66 0x172629b85c88b9b 0x93a128c18b04a1) (w 0x62c126424f8316 0x161e29a8586849b 0x105a2c1c5350b05 0xd8c209441786c6))) (q (q (w 0x10561b184148827 0xdf20d9c1870365 0xd7c1bd437d86be 0x14ae0c6852a86f7) (w 0x14b2294c18d0a51 0x31c4e4452d831a 0x27d631989f49393 0x2aa2476c51111d9)) (q (w 0x18c44a54aa98a16 0x27b60c989ec9297 0xb3a34ec18b0d39 0xb2c52d42cf902e) (w 0x2aae1b08aaa94b7 0x267a4f8c18913e1 0x142c55e499f8c76 0x10161b18404957b)))))) (q (q (q (q (q (w 0x259a3c0c50d0f01 0x18bc4d949678a16 0x243e286890e9367 0x249fc635127d) (w 0x192c00046498c92 0x190632080008c97 0x2321c6430001 0x19fc0cc40018c8a)) (q (w 0x19fe34081988c8b 0x662340c6830331 0x1a1c0cc46838d0a 0x1a1636e836c8333) (w 0x189a1b6c6e106d9 0x1dd433646278f0a 0x19963b486648cdb 0x19ba333c71d0ccd))) (q (q (w 0x1b64334466f8e3a 0x19c636c86708cd3 0x1b9a343c76d0e41 0x1db434546d98eda) (w 0x1a463b686908d17 0x19fa320c76f0c81 0x1dbc342467f8ede 0x1b763b1875a8d0b)) (q (w 0x1a02321c7630c85 0x1d8c36f46818ec6 0x63a480008dbf 0xdb2341c7490d05) (w 0x1c4437d436d8e92 0x192638886488dc3 0x1a8a371c7110dc5 0x1b2c36446a38d96)))) (q (q (q (w 0x192e365864a8d93 0x3a0c7c18f001d 0x654007419f833e 0x6160c2800e832b) (w 0x3a0c8c191001d 0x67400741938326 0x1b2e402800e833b 0x3a373c809001d)) (q (w 0x204400746fb902a 0x1c763e7800e8e23 0x3a390c819001d 0x1e340074749901a) (w 0x1e00381a6801f 0x69a005c00b034d 0xd94295400d801a 0x14a61b28528834f))) (q (q (w 0x69a295c3650a59 0x14c429441a78a62 0x14ae298852a8a53 0x1632296c4471539) (w 0x18bc4a2475b87be 0x1da62898ad48ec7 0x2af23b6c5111525 0x144c3c1476f8c5a)) (q (w 0x1e0e316890e8eeb 0x16c23c2c2a1129d 0x4c0dc478d8a5e 0x2c00381928f9f) (w 0x20261d883f0900b 0x16ca406c31f0699 0x2452408c429012e 0x153448a48158722))))) (q (q (q (q (w 0xe40f948198a96 0xc4c18881a5121f 0x140488a72928b 0xc4c01c812e9527) (w 0x2af604a8312953b 0xfc256ac6570d99 0x1d3c2cd4afd86ee 0x2c0632486a095ff)) (q (w 0x2c0e4968653151d 0x2a0a582c1110ed1 0x111c2db4a83888a 0xccc3264b078b66) (w 0x2c2e04884289613 0x184a586c1c70c99 0x2b541a8463f8c7e 0xd4436885f4961f))) (q (q (w 0x2c4620185b48da3 0xc4c1888589121d 0x7a448a4b138c3e 0x29e611d8a78962b) (w 0xd5a48ec23b1239 0x15cc57f4b17855e 0x2c66066847495ff 0x134a58dc1cd054d)) (q (w 0x2c76231810b0806 0xd6a58fc25d0625 0x1dcc30a4b21843e 0x2c9656a834c9647) (w 0x187251dc5711475 0x2bc5564b27888e 0x24ce11d89329653 0x1cca595c5b90b4d)))) (q (q (q (w 0x1b8c3a247338dc6 0x154a2c1c2030b06 0x24522a9c67f0e62 0xdf2596c57f0afa) (w 0x1352597c64b0dd6 0x100c23a4b318216 0x2cd619087789667 0x130259bc2dd0c05)) (q (w 0x2a4a59cc11109ce 0x8ec1894a93812e 0x2cf616d8aa69677 0x55c0a980870155) (w 0x2d060b9899e967f 0xdd251aca350829 0x187c5a1c5010a06 0x175420d8456968b))) (q (q (w 0x2d1e0ef810688af 0xd325a4c64d0e8d 0x70c2f84b4b82ea 0x18425a6c5510b3a) (w 0x2442164b4f8ae6 0x172a5a8c47908e2 0x16c25a9c5f504f2 0x17ba5aac5d50836)) (q (w 0x33423c4b5396a6 0x2d662eb85b296af 0x9325adc2c90331 0x1c342794b5d8522) (w 0x20c20944f38dbe 0x19a5afc5a90b4e 0xf442c24b6187b6 0x16162a285970b3a)))))))) (q (q (q (q (q (q (q (w 0x15a25b1c37708f1 0x1cd25b2c3d1078e 0x16ec5a74b678c9a 0x2dae4e2810496d3) (w 0x2d0238bc7170a3d 0x258c0b04b41863e 0x2db611d829892c7 0xd425b7c1230629)) (q (w 0x2542154b718d9a 0x17ac30a4b7389aa 0x2dde04b8abc96eb 0x8b41a54b798856) (w 0x171c2e28b2d0592 0x165a5bdc6170c2a 0x2bc5994b7d8afa 0x8ec20185aa96ff))) (q (q (w 0x2e0e12e82a69703 0x1d825c2ca111219 0x13e41ba4b878c9a 0xb741ab4b8989fa) (w 0x100c1d886d29717 0x9a2369c4d309aa 0x2e3615682ab04fe 0x2e3e250849d06e9)) (q (w 0x2e4625484a706e9 0x23725c9c2ef06b9 0x17fa5cac44b07ba 0x2dcc2674b978bc2) (w 0x2e66177835896e7 0xd325cdc2ef0c05 0x4842694b9d8642 0x2e86190834e973f)))) (q (q (q (w 0x2e8e2ed82d70bf9 0x99a5d2c5db0c39 0x2e9e18883150126 0x2ea63bf87570b4d) (w 0x14fa5d5c25b0559 0x100c23b4bad8a86 0x2ec61298312975f 0x41a5d9c10b1559)) (q (w 0x25a42604bb58056 0x157c0d185e092d3 0x2ee60b18066976f 0x18725ddc4270b6d) (w 0x2d40b04bbd89b2 0xf8c1ec84ce977f 0x2f0e1ee83749783 0x16c25e2c04d00c9))) (q (q (w 0x97456848119022 0x2f260ec855e978f 0x2dca5e5c1590981 0xd9c1be4bcd8772) (w 0xddc293853a86cf 0x2f462ec8a6c979f 0xdc45e84bd386ea 0x266437683b697a3)) (q (w 0x16b413985cc876f 0x28e41ba4bd58b4e 0x2f5e1b98bcc9473 0x1352302c5b90c09) (w 0x8fc2d44bd99712 0xdf42304bdb8b86 0xdc41bf8b5097bb 0x266050809897bf))))) (q (q (q (q (w 0x1ba2050c8ff0a3d 0xdc428348ff8d0a 0x2f8e0be835897c3 0x2f96115822d0c99) (w 0x2f9e2a681af0a79 0x1a725f4c5a50531 0x5ec1ac4beb84de 0x2fbe16e835897db)) (q (w 0x2fc6371875f0b91 0x134a5f9c3d714a1 0x8bc4ac4bf58126 0x2fc25fbc35906b6) (w 0x11d25fcc27d0876 0x16c25fdc425019e 0x2ffe20d8bfd8ba2 0x2fe630b8bf90c21))) (q (q (w 0x3006322807f0c79 0x300e1b783730955 0x298a602c0c111d9 0x175430e4a6387ae) (w 0x1a7e34f824c8bab 0x1d7a603c23b0b59 0x109c5cf4c098dc6 0x302e221842c973f)) (q (w 0x148a606c7650bdd 0x1c043ac497192e2 0xec451785688eb3 0x303e1ef8374945f) (w 0xd42608c3730b19 0x1b3429185f50b2a 0x1dfc32b895f11ea 0x1c6c2ce4c13925a)))) (q (q (q (w 0x30562e7861c8e37 0x118260bc40b08c5 0x10942384c198816 0x25041894c1b86fe) (w 0x10841bf8470983b 0x30861ec83f0983f 0x17fa611c23b054d 0x11342fe4c258bb6)) (q (w 0x30a632a8308984f 0x10aa615c6af0535 0x4b42694c2d812e 0x30c6107861a985f) (w 0x1782619c21f06ad 0x30de2fe8c35889a 0x30e62e385c51659 0x17c261dc1130981))) (q (q (w 0x2440c74c3d932a 0xe1423c4c3f802e 0x191434881ec9883 0xcd4278899e9887) (w 0x311e1658834988b 0x80c16482750331 0x312e19586169893 0x31362a785511659)) (q (w 0xd32627c1150c95 0x1852628c2c5065e 0x314e197834d04f2 0x315611082250c89) (w 0x2d0262bc1170c91 0xb0c1a64b4189c2 0x8940cc4c598636 0xc7c4fb4c5b8442)))))) (q (q (q (q (q (w 0x2c3f749f78cae 0xb243264c5d801a 0x3186093831498bf 0x16c262ec00718b9) (w 0xdd4631c44d0886 0x319e221842898cb 0x31a626a8095099d 0x2c2a635c16306b5)) (q (w 0xdc42584b0b8886 0x30245a944af895e 0x8c4175835c8963 0x31b617283589813) (w 0xc4a637c22f06b5 0x47c0a84c7184c2 0x31d631d892c98e7 0x19c03581d71545))) (q (q (w 0x28e0518c7298ef 0x1b4611485450da1 0x31e60a9808702ad 0x2eea63dc8f51209) (w 0x16ca63ec7ef1282 0x184263fc2590ba6 0x24c1884c818bce 0x44c4eb4c83862a)) (q (w 0xb941758c5c8227 0x288e1958a22990b 0x28fa643c38507e1 0x282619589d71412) (w 0x2caa644c37f07e1 0x2cae39d861d0eae 0x283a645c98909a5 0x1a964df81b10d4a)))) (q (q (q (w 0x26f406780d11005 0x1ce43aa86d2941f 0x1cec395853c8da7 0x32365ca83f08e77) (w 0x29b2647c471099e 0x99a532ca65176e 0x1a043774bb78506 0x11c461f84788d03)) (q (w 0x4ac0948802987f 0x2e243ee8a091082 0x133c453810b09b2 0xdfc1f78a1709ae) (w 0x26f4312847b14ba 0x288428688a11272 0x321c5ca8ac69923 0x132c046812b1006))) (q (q (w 0x324e6488939137a 0x229450982c10d49 0x11f45c788fb0d4b 0xfbc5078471142a) (w 0x26f454684d7077e 0x2bc28688a11272 0x11b46474a139922 0x24e42658c91137a)) (q (w 0x28244534c8f9426 0xdfc5c489890fba 0x324c4208c8f08e2 0x24e44de862509b2) (w 0x42c510850d1142 0x2e3c3524c8f9426 0x285456380cb08fa 0x133c50788030772))))) (q (q (q (q (w 0x284c0468c8f0d52 0x26f44508c91015e 0x229a352c50d1272 0x284e2b885730c3e) (w 0x166429e82150ad5 0x18944e8872d0e7a 0x32461fe879a991f 0x14341f883a306ea)) (q (w 0x13344de84690832 0x1cea649c9390d4a 0x284c00e85690352 0x2e3c40183ab11c6) (w 0xec41dc83bf06ea 0x28844df89c309aa 0x1084211850d1926 0x11ac23489390832))) (q (q (w 0x143445086a5137a 0x284e1ff879a8e77 0x26f41bf83f10a1a 0x1a9423783f09927) (w 0x2cac4534c95937a 0x15c40f58a230ad6 0x4941f488410fba 0xe1440180330256)) (q (w 0x108c2018c9508f2 0x324c1ba810b1146 0x26fc51084211386 0x1a9420c873b09aa) (w 0x32442868939137a 0x10642868c9306ea 0x288e49c89bd0d4a 0x2a844534b2b87d6)))) (q (q (q (w 0x1ca439c86d31923 0x26fc4e181b10a7a 0x2cac1d785431142 0x11e45078011142a) (w 0x28841ba880306fe 0xec41dc83bf099a 0x1064211873b1446 0x24e435284211146)) (q (w 0x2622369c50d137a 0x1a9436984c71912 0x1dda394c9bd1272 0x238c2b98b69191e) (w 0x11a453288a1114a 0x106431283f106fe 0x270c51084d91146 0x1b4c26389bf0842))) (q (q (w 0x229c4de89390d4a 0xdd2312c50d0e52 0x106436983dd1426 0x189449c89bd0d4a) (w 0x25e41a846258a1a 0x1b4e04781928d4b 0x135c26a84451785 0x16c414182628e53)) (q (w 0x15ec309473b8b6e 0x200e21085b68eef 0x10842d882830b6d 0x25e60fd89ee9273) (w 0x108449c82630b6d 0x1a9615c86a4937b 0x11e24dfc1eb113d 0x270e1c28a5d0886))))))) (q (q (q (q (q (q (w 0x2102507c2291141 0x193c14e49bf937e 0x73c13482a89427 0x28565c681b90346) (w 0x27ba510c9051149 0xf8c2834a23835a 0x299a595c61d0c36 0x299e10e829d03c6)) (q (w 0x150c2dc863f0b31 0x191231fc6030bfe 0x23fc1bd4bc38d22 0x1d542d548ff86be) (w 0x323e34d821c9913 0x2bda649c247052d 0x14c44f74af78452 0xe7c23c4c9586ca))) (q (q (w 0x8541824c978752 0x190c32c80409933 0x82c108803e8083 0x2d8e23e8b628cb3) (w 0x156a64dc5bb0be1 0x12cc23a4c9d992e 0x32860f1803e993f 0x2bcc215844509a9)) (q (w 0xc140d48c229947 0x308e34d8655043a 0x2272652c4450855 0x2c9c6454ca78362) (w 0xc12593c37109ee 0x15aa654c23d064a 0x17ea655c1eb0a4e 0xe7c1c34a37946e)))) (q (q (q (w 0x32be1ce8386995b 0x20a2658c5270b51 0x3042314ca7994e 0x212408787e49967) (w 0x32de278851e996b 0x189a65cc93b0f25 0x32ee1908a319462 0x32f600580070df5)) (q (w 0x3400580070fe5 0x1324222842c997f 0x186c22885de9983 0x343fb4cc38c3e) (w 0x251a662c0070016 0x17ca4a3c5b3160e 0x2542da40a18142 0x33262228428998f))) (q (q (w 0x25441058a330bbd 0x332e4a881f29467 0x187c666c20b0b19 0x333e665837308a2) (w 0x1faa668c27f0621 0x1eaa669c4df09c2 0x1eea66ac7e9092e 0x1f4a66bc897092e)) (q (w 0x186a66cc84109c2 0x1c940d34cdb8b12 0xc4a66fc64d19bb 0x10b464f4ce184ce) (w 0x338264fc36f06e6 0x13c444c4ce193d2 0x2302671ccd30fb6 0x16ec3d24ce58b76))))) (q (q (q (q (w 0x1bfc60b4ce78f52 0x33a6293882c8dff 0x1632675c2070629 0x16e45884ced87c6) (w 0x274e67189d29623 0x31c2671c2ed06b9 0x33b430e4cc7998e 0x13246644ced8c36)) (q (w 0x11d456380d299df 0xf744c4850699e3 0x2b9a679c4511686 0x33d62fe85ff0752) (w 0x1784226837115d1 0xf2c40a4ae999ea 0x165c0ff81c304ea 0x18ac2cc86130c22))) (q (q (w 0x33de09284d4902b 0x8a467cc5450b31 0x33f6016810099f7 0x2d76137807b16b9) (w 0x187a67fc6d90c89 0x16b2679c61b19e6 0x18ec5644d018eae 0xd5a681c6251593)) (q (w 0x87c4784d0585da 0x342609384d29a0f 0x1d4631585730ea1 0x15aa685cb8f18cd) (w 0x251c1544d0d83d6 0x34463b085ca9a1f 0x2342689c03b0269 0x34564d588a70c66)))) (q (q (q (w 0xa9a68bcb430c45 0xae45874d1985ba 0x1bd268dc1750c76 0x1ef248bc527122e) (w 0x229268ec4850916 0x347668e87c9090e 0x347e43d84970f71 0xa0c2d7809704d1)) (q (w 0x347468f88869a43 0x348e14182a69a3f 0x349644f84870f85 0x349e3e384871145) (w 0x9a2694c52f0b6d 0x34ae15582a7011e 0x187c01983e700a9 0x2efa696c15102ae))) (q (q (w 0xe7c3014bbf82ca 0x180c68f4d2f88e2 0xe840174d3188fa 0x34d608787d09a67) (w 0x3176117823118b9 0xba469bc0a50211 0x83c3ad4d399722 0x2c2e2358b0a8eb7)) (q (w 0x3212660c0951981 0x5e46364c8585b6 0x30260be8c089a77 0x29225d0c62f1741) (w 0x344024a498c56 0x1b0631486c0900b 0x32ca51fc62b147d 0x143c60b4cb38a26)))))) (q (q (q (q (q (w 0x115e24f8456982f 0x314259cc5111671 0x143463a4c518c52 0x32560c68c9498eb) (w 0x2d2a67dc63119f5 0x12846974b4b8c76 0x28d61b18a349a5f 0xeda5f8c53717e1)) (q (w 0x18ac50443b786c2 0x31160b98c449413 0x2a5248dc6311235 0x18c45a64a958c52) (w 0x2cb629a8b2c969b 0x314a626c5331899 0x14d461c4c538c5e 0x288e0c38a229873))) (q (q (w 0x25c240cc5331031 0x144c58149718c66 0x18fe315863e9607 0x35e06b800501b1) (w 0x115a06cc6371501 0x143c60c44578a02 0x30662508bde9503 0x2da2663c261198d)) (q (w 0x142c5a04b698c62 0x2bde31c8af69683 0x32ea59ac62f1669 0x18e43684cbb8c5e) (w 0x161631885848da3 0xf0269ec9d906ad 0x1faa69fc03b0996 0x16ca6a0c8a702d2)))) (q (q (q (w 0x4b26a1cb070bc6 0x134a6a2c003000a 0x80c48a4d4789b2 0x352e293853c9a93) (w 0x1dac278895f0a3d 0x353e16983569a9b 0x6e26a8c7250a55 0x16da6a9c269000a)) (q (w 0x15cc2b54d55812a 0x2c0c74d5790ca 0x19fc35982cc9ab3 0x22f42a288d08d67) (w 0x15565b385549ab7 0x1c9e3a5872715b5 0x2d9e2fe82830551 0x23326aec16306b1))) (q (q (w 0x230a6afc8b90a8a 0x1c826b0c8b50a8a 0x358e003800b001a 0x228c4458c1710f5) (w 0x359e22384749acb 0xc4a6b4c11f0625 0x243c1894d6b811a 0x27360d289cd121f)) (q (w 0x1404681b90549 0x35b606682a8854b 0x350a6b7c25d128d 0x35ce12e8d718a5e) (w 0x6626bac40b0b4d 0x7345c143398672 0x16ec65e4d77978e 0x2c006872112da))))) (q (q (q (q (w 0x340ca4d79800e 0xc426bdc0070016 0x94c4024d7d83c6 0x3606006818e9aff) (w 0x111c2f04d838016 0x232c2dd88c69b0b 0x1fa427388969b0f 0x1b1634186c489cf)) (q (w 0x4ba6c4c5bb1069 0x362e64183150076 0x17c26c6c45114c9 0x10842d84d8f8a8a) (w 0x364e2108ac69b23 0x13526cac10d0c95 0x16e46c84d97824e 0x2c662018b189b33))) (q (q (w 0x366e11782311afd 0xaa26cec25d0621 0x367e12e8b83002e 0x5c0da8d7f0551) (w 0x368e5f286e49b43 0x36962968cc10c39 0x11d423d839d14a1 0x330c60885de9b4f)) (q (w 0x2f042c64c1199da 0x132e2658d8a9b53 0x36ae1d283a30c05 0x16aa6d6c38107e1) (w 0x94c2f047598eb2 0x2341544daf84ba 0x330a6d8c25b061e 0x135a6d9cc11041e)))) (q (q (q (w 0x100c6a34db58762 0x36de1298c109a8f 0x1b026dcc46b1521 0x18523b9c6290ee6) (w 0x1c243b884c11622 0x2cda588c92d0cae 0x3441554c37986e 0x17f461a86029b77)) (q (w 0x122c05c89fe986b 0x91c14c49ff8582 0xe401e8a469b7b 0x2c00687ae9b7f) (w 0x1c3a44dc1800e 0x6426e1c00d0016 0x1f6a6e2c00d000e 0x173c2fe4dc7821e))) (q (q (w 0x371e08c8dc69b93 0x6c46868a29052d 0x1cca514c2470a4e 0x71c2ab83c9086e) (w 0x15bc2d685a9071e 0x28a410e853d0a82 0x1cb434c852703d6 0x1a9c3aa86ab0e7a)) (q (w 0x1cce0d88247052e 0x1ee2514c247108d 0x20ba6e5c0c1016a 0x25ba6e6c81f03d6) (w 0x373e005800d000e 0x55c0a8803300a9 0x3746319891280ab 0x20f26e9c1110fa5))))))))) (q (q (q (q (q (q (q (q (w 0x20926eac7b3016e 0x372e6e587b1016e 0x375e0d880b50f81 0x1b9a6ecc16d0f35) (w 0x376e005800d000e 0x15b265ec00d1979 0x189a6eec5710762 0x6c445d4c8f991e)) (q (w 0x369c2694ddf906a 0x234a6f0c421151a 0x64a6f1c39f0752 0x364c2da808f077e) (w 0x378c1ba8bf308a2 0x134c5468de1148e 0x18ac37a4de38842 0x379e060829a9bcb))) (q (q (w 0x2efa4bcc9790439 0x23542cc4de9821e 0x8a43288cfa9bd7 0x14f42dc8a788ca3) (w 0x193c39585f11286 0x78c10e4a7991ea 0x37be114834e9bdb 0x37c615c816b0699)) (q (w 0x1e46f9c2450539 0x70413c819880f3 0x32c0c84df58a6e 0x11342ee4df7818e) (w 0x37e60b387dc8bbb 0x18726fdc7011ac9 0x222443c87d909fe 0x37fe0ea82329bfb)))) (q (q (q (w 0x8ca700c5731a19 0x380e035806703ae 0x2c3a702c16b0f81 0x7bc6ce4b0f8576) (w 0x297e0d28a5e9c0f 0x1b8a48cc9190be1 0xb2c5a54e0989d2 0x2c261978b089697)) (q (w 0x2df2705c3f50dc9 0x2f943b04b7d87ea 0x383e0f6821c9c1b 0xc845d08519147d) (w 0x1d2c52487710d9a 0x13b427486e49c23 0x9e470685c89c27 0x38262768e089c1b))) (q (q (w 0x34aa70ac0c90555 0x6cc10e4e178b3e 0x386e12b83129c33 0x16641fa81fd11a9) (w 0xc6c62f4e1d8b3a 0x8a41a78929063a 0x3206640851c98bf 0x387e15f82b50c99)) (q (w 0x256a710c07b04a1 0x10c0a64e23823e 0x19143458e189c4b 0x386421e89049c4f) (w 0x1a6c246868b152e 0xc7431386e50c8a 0xb141a781eb18be 0xd42345c9290592))))) (q (q (q (q (w 0x1cf42b54c5f930e 0x38ae3258e129c53 0x38b624684931659 0x195c3b88b75152d) (w 0x2c924f5c65713d6 0x5bc28683210c5e 0x38be08787d896eb 0x38c62b98e291bc9)) (q (w 0x2c92614cc290c4d 0x1b92592c50d02de 0x1343fd4e33878a 0x38de0b7887a9c6b) (w 0x38e656082911559 0x38ee2db8b070851 0x17fa71ec2eb0ff5 0x1b6a71fc5d305ce))) (q (q (w 0xf3c22080730722 0x58428f85210c2a 0x257c3b8813d0276 0x1afc35c866f0ca6) (w 0xcac08784f1060e 0x258a039c62d0a1a 0x18b4286811909be 0x19be1fa8da2879f)) (q (w 0x30ea6d1cd1f1219 0x10dc2e64e4189c2 0x368e3128da29c87 0x2b02722c44d0c39) (w 0x18c46c74e47848e 0x392e08a863c9c93 0x2c943bc8e3918aa 0xac45924e3982de)))) (q (q (q (w 0x8a459a4e399c72 0x393e11488829c9b 0x394610e81eb1101 0x3944729c1b110fd) (w 0x38dc5d086cd0d2a 0x2224412883d1c9e 0xe3c2ab469590a6 0x2b022abc53d0a82)) (q (w 0x189c357824500f2 0x1f640bd879680f3 0xafc0d582969ca3 0xa6c0bd8aca9cab) (w 0x87410f815f0f2e 0x43c3ec887f0362 0x2b2e44081eb0612 0x395e0f58b210439))) (q (q (w 0x396608a82451585 0x19140bd81ab1cad 0x1f6472c863d0f2e 0x32a4565832b0652) (w 0x21f4433888103d6 0x1a6c34a88250ff2 0x18b431386550d5e 0x20f4312888910f6)) (q (w 0x2b2e0af829c8d2b 0x191272bc5730b31 0x2b2c19481ab1c96 0x1abc56183051952) (w 0x2bd272cc6270caa 0x2ec31e4e5b82f6 0x7940d58a749cbb 0x398617383589cbf)))))) (q (q (q (q (q (w 0x2f9a518c1eb1461 0x91453a864b1aa2 0x191434385289aa3 0x219c31d8e389cc7) (w 0x21ec31287f910fa 0x28c271cc82510a6 0x14944d288810476 0x173c2fe85430a7a)) (q (w 0x20943bf872b0362 0x38e671c883c9ccb 0x16b2592c63b1649 0x14a4721c5a91c86) (w 0x191432686870ec2 0x8741128a749ccf 0x1a6c357894305fa 0xc7431d81b10c4e))) (q (q (w 0x214c71c888710fe 0x20f4412862510f6 0x39a6433887d0ff2 0x2042735ce4b1585) (w 0x305428084ff0a5e 0x10f44b34e6d8b9e 0x16e42e68dfd0876 0xc04324807d0b56)) (q (w 0x664326821d0ec2 0xa7415b83450686 0x39b444282471926 0x189c3aa869b0d5e) (w 0x21f443381b10efa 0x18ec31286070ff2 0x1f6418d831d10f6 0x39a443f85e5063e)))) (q (q (q (w 0x209441e88531c72 0x2c5c14d4dfd8d2a 0xc2410e821f02be 0x3542734c1b11c73) (w 0x21f44338e6903ca 0x7ac71c4d518ff2 0x79415a89ee9c73 0x219c1828e55052e)) (q (w 0x39a60d887f910fa 0x38e473482471aa1 0x1aec34d86af0e56 0x1df4313877f00f2) (w 0x1e6319887f0362 0x66429485bf0b51 0x1e441e4d518e46 0x221c6fe8625104a))) (q (q (w 0x219c53a407990f6 0x269271cc7f910fa 0xa5c11d8e698a5e 0x1abc0d88e65055e) (w 0x2892732c8250c4e 0x399444282471596 0x1df431386bb0d5e 0x220c31b88250362)) (q (w 0xdcc5418a389ccb 0x399443f4e6d86e2 0x1a5403c8625107a 0x79410e407990f6) (w 0x172a737c1ff1ccb 0x17c42fa875f091a 0x2c5c71c81c70c92 0x91417e821d043e))))) (q (q (q (q (w 0x181c3fc8867047a 0x21ec44386330b3e 0x2c5e0d88e6f11ea 0x7ac71cc15f1585) (w 0x1abc58b829d1102 0x18cc313877f0d36 0x6c443d8625110e 0x39c604b8262962f)) (q (w 0x16344d285b1034a 0x2bac60a83e30a5e 0x1a5441e8b170b9e 0x2c5e41280791bfa) (w 0x395415a8e5d0c89 0x1abc7378c93053a 0x221c31986270d36 0x91c3fc887d10ce))) (q (q (w 0x1d0436c837a9ce7 0x14fc2ce8e1d07ee 0x2cc1684e1d8c6e 0x152434189790d6a) (w 0x85c13a81b11c3a 0x324c14e8e3903d6 0x1abc395874b1cde 0x189c3bf86570d36)) (q (w 0x39cc2f288830c6e 0x6c458b8885048e 0x20f43fc887d10ce 0x189434a8607104a) (w 0x1e46fe834110f6 0x69c324872280f3 0x1e603c887e8167 0x1a56326843b1a21)))) (q (q (q (w 0x384258bc22713dd 0x220c44082290cae 0x20f443d863b0c4a 0x1c0c24d4d119112) (w 0x7ac182449b8d0a 0xc1403f8bea8d0b 0x149c71847038612 0x3446688885297d7)) (q (w 0x37f667a828315d1 0x16b2708c2870c35 0x3144ad4e1d8a4e 0x37241d48bc89c73) (w 0xea45a14bc99336 0x39be4cd8dc9182a 0x176c2af83a90bfd 0x176c6764ba39746))) (q (q (w 0x2b544944e73834a 0x2d6612a8b5895ab 0x17c42fa843b0b95 0x2d265a485868b97) (w 0x24fc1fa83f70d15 0x39d61e485868d17 0x542717ce2f1079 0x5dc0a94e77814a)) (q (w 0x39ee11487789cf3 0x195c36687650d15 0x390a345c2290c76 0x288c326824b0ec2) (w 0x1a641a8821d0382 0x1df437a86cd0eaa 0x219c44285270cae 0x39f60f587f910fa))))))) (q (q (q (q (q (q (w 0x39b460a84ff1021 0xc6c3ec8e7d0b9e 0x14bc3bc831d063e 0x8a42f2860710fe) (w 0x247a736c8811106 0x1ce42b7491f8a8a 0x220a73ec5270efa 0x1fe443e88670d16)) (q (w 0x21ec3128079051a 0x1a2e440883d110e 0x39fe32687350aad 0x18943458e6d1079) (w 0x3444429887b0c76 0x1a2e429887b02de 0x34aa688c64918b5 0x38dc4294e6d8bb6))) (q (q (w 0x19c07e81569c6f 0x4240a580669d03 0x3a0e02681568297 0x2c41e982050081) (w 0x263c4a9813d0c2e 0x1c7c38a89230ce2 0x1fea020c10f0656 0x1a2c16982d918de)) (q (w 0x4f6345835900f2 0x8163f385bb0fd5 0xf4e432876f10a9 0x225a128cb0104a1) (w 0x412338c8d109be 0x12143b74e858026 0x30459d82989d0f 0x190c335811c9d13)))) (q (q (q (w 0xd7c1b18466823b 0x62c03f82508cd7 0x304557876884a3 0x1b16362833c955f) (w 0x1912745c02b0209 0x15643014e8d8562 0x3a463b4878e9d1f 0xba749c4850f4d)) (q (w 0x33ac1ab4e95875a 0x2a2e0888a8a99d7 0x228274bc4511b5d 0xea42564e998c56) (w 0x3a6e2ff85fd0896 0x2c8a74ec4df0dfd 0x13c1ba4b2389be 0x280c62387b09d3f))) (q (q (w 0x280c52187b4988f 0x37160058dc49487 0x13ca750c0c10f1d 0x173c4084ea3886a) (w 0x1c2422e84c09d4b 0x3a9e1f983e888bb 0x104421983c50db5 0x269c1c884c10986)) (q (w 0x13843be8aed152e 0x21bc4058ea98222 0x3aae46087e31156 0x2a5c496845d1559) (w 0x2a2a756c11108bb 0x12e42314a8b89c2 0x12e654b8aad0e02 0xfd436d4eaf925a))))) (q (q (q (q (w 0x243e48783109d63 0x3ace3d382bb0f1d 0x2b275ac18f054d 0x1e6275bc08708aa) (w 0x3aee3d48eb989be 0x232a75ec4551389 0x224a75fc7e5066a 0x231a760c7e50222)) (q (w 0x224c40788ad1d52 0x1b92761c7e510e2 0x6e2762c4ef09d6 0x46422e4e859d0a) (w 0x3b260878aac9d8f 0x2b0a756cead0fa5 0x85c6144ecb83d6 0x4641908b351d9b))) (q (q (w 0x14dc29985ee9d9f 0x3b4e15782aa9da3 0x1afc1a782170611 0x145426046bf8daa) (w 0x21e406088269dab 0x3b6608b86da9daf 0x184430a83cd0b05 0x2bb408b8eb08b07)) (q (w 0x117623f848308ba 0x3ac624183f71225 0xff476dc04f00cd 0xf142614edd9722) (w 0x13743be8aed134e 0x3b866bf83129dbf 0x1f62771c1ef0629 0x21f43fc88791d52)))) (q (q (q (w 0x388a772c88510ce 0xfcc0334e238246 0x3ba602680669dcf 0x4ba775c04d02a5) (w 0x3672776c003000a 0x24a475f4eef8072 0x54a75fc6d7069a 0x2c247094ef19566)) (q (w 0xc00281349de7 0x3bde3b788369deb 0x19a77cc119103d 0x13c0a74efb805a) (w 0x3bfe053814e9dfb 0x29407f4f0189f2 0x3ad60c98eb49e07 0x31d2782c1d10555))) (q (q (w 0x12e60b7863b0972 0x3442783ca051185 0x3c2611488ad10e2 0x30a5dac2df1769) (w 0x9bc167465f8cbe 0x3c361c98bf09e17 0x3c3e31a8229161d 0x25ba6b4c25b1ad1)) (q (w 0x1672788c123023e 0x18bc7674f13989a 0x3c5602180669d9f 0x17fa73dc6391cf5) (w 0x5cc4d94daf9b5e 0x3c5e01580fe9367 0x323a78cc5250a81 0x174c2ff4f1b8352)))))) (q (q (q (q (q (w 0x137c45e42e985d2 0x1c006871c8ba7 0x5cc4fb4f1d8016 0x3c8627f861e9e3f) (w 0x2c003800d0e21 0x3c7e31d8f1e9e47 0x203c45688711229 0x3c9e26d86e49e4b)) (q (w 0x1f3a794c02d1e29 0x137c44847cf83a2 0x32646494f2b918a 0x11c0324c99848e) (w 0x19207ac0f51722 0x3c140834f2d841e 0x3cbe08d86489e0b 0xa724cbc99705a1))) (q (q (w 0x117454b4f318476 0x3cce20386da88bb 0x57c3258edf0dc9 0x7ac5694f3582ba) (w 0x8ec12e883915a7 0x3ce60b487d49e6f 0x1f52571c1eb15c5 0x2f2c60b4f3b89c2)) (q (w 0x48c3fb4bcb8816 0x3cfe1038dc49e7b 0x352a7a0c1690fa5 0xbbc4aa4f438362) (w 0x21246c7884c9e8b 0x5a43c44f47908a 0x3d2e0d28cec9e93 0x225a7a6c17d06b5)))) (q (q (q (w 0x230c46887e90226 0x43c4eb4f4f909a 0x3d4642688d10fd2 0x186030805907d1) (w 0x3d4e31b862d1195 0x3d5642481eb117d 0x35b223bc47d08ed 0x8d25b5c0cd16d6)) (q (w 0x254a7abc1a3034a 0x5f43cd4f5982d2 0x373c117879a9eb7 0x6942eb8cec9ebb) (w 0x3d7e1758aa68baf 0x1e8a756cec71d59 0x3c41554f618c6e 0x3d960858b289ec7))) (q (q (w 0x3d9e0b7816d0f69 0x3da63dd8ab70f65 0x12e644184b91125 0x3abe24380b71d5d) (w 0x3400580070ffd 0x1e1c1178dc09ed7 0x2a2c3f44f6d82da 0x3b2441f4f6f912e)) (q (w 0x3b267b48eaf0fb6 0x1eac3dd84e11d59 0x1eaa756cec9016e 0x31ba764c16d02d2) (w 0x125c4264f6982f6 0x3dce6e283109ee3 0x3dd63e5849711a1 0x1eca7bbc9d3152d))))) (q (q (q (q (w 0x13c43f44f719ee2 0x3dee7b6835a9ef3 0x36b27becebb0a3d 0x121c4444f7f8782) (w 0x8bc7914f818f96 0x3de67bc88d09f07 0x3e16118817b19c5 0x30da7c3c17b06b9)) (q (w 0x68c0e681d91706 0x5b43c34f8985b2 0x3e3654a8cbc9f17 0x3e3e3e281710fc9) (w 0x5340a984530155 0xfdc08a8e2a9f23 0x3e4e11783549c57 0x1dfc55689811639))) (q (q (w 0x5b426c80b7163b 0x244a7cac16d152e 0x22344498aad1c56 0x137c41f87fd10d2) (w 0x38ae7ca816d016e 0x157a7cbc8051349 0x3e666e4899b0752 0x266c63185590959)) (q (w 0xb745e34dc99b92 0x3540468b1e9f37 0x9746cf82a91f3b 0x2a5c71588989f3f) (w 0x121c0b68f951d5e 0x3e562438f949c57 0x8bc1078f2102fd 0x12c27d0c35906ae)))) (q (q (q (w 0xfdc1e588f5087a 0x2a5c3bf85451236 0x3a8c2314fa39ba2 0x4dc4c083cb07ee) (w 0x244c434888d1126 0x3abc7568a970efe 0x37471586071f2a 0x21a605b848702da)) (q (w 0x3e6c715c9cd1ae1 0x3ab64348ea384ba 0x274c1ac817b1d71 0x3e547578a971132) (w 0x121c0b682dd1d73 0x224c74e88c69f37 0x246c4474e9d9196 0x226444a88970b76))) (q (q (w 0x3e6c7ca8e9d1d5e 0x2dc243816d1d5a 0xc4c0858b029d3b 0x3332581c16d04ba) (w 0xc4c30f8d7f0b12 0x2a5c08584d9062a 0x5b44348e9d155a 0x35274ec0b7090e)) (q (w 0xaa42db81b5084e 0x187a756c2d915ba 0x34840bf84ff1b52 0xd641ab8ced0462) (w 0x1aa46174da98342 0x121c0b68eb8985f 0x30b275cce9d05b2 0x13fc6848313164e)))))))) (q (q (q (q (q (q (q (w 0x3abc3cc8c2d824e 0xd5c1ac823102fe 0xb644348eb91606 0x5b406e84591d3a) (w 0x2c0e6318aee90d3 0x243454b860d1461 0x20f44438d1f1102 0x39441ac4e9d9112)) (q (w 0x2b4475cc23b00e6 0x3e5643e88670ff2 0xb744a3823b1d39 0x4f274ec52f055e) (w 0x1f643cb8f9b82f6 0x3e54756823b00e6 0x21f441e852f1d3a 0x3a7644487f910ce))) (q (q (w 0xcc018822f00d1 0x4b46a2817f172a 0x108452384cf0282 0x2ffc2af8b3714b2) (w 0x20141ac825f1a5e 0x2ffe49c84211006 0x2a0c46983ef099d 0x2ffa7cac42118c6)) (q (w 0x14bc7ca8aef05ba 0x8c40bf4bff8842 0x3e9e1ac83571f4b 0x291c267814117dd) (w 0x34bc7d38a590842 0x10842978f9515de 0x37474e8bff05b2 0x157a74ec86902da)))) (q (q (q (w 0xb7457d85fd0942 0xd5c10681549f2b 0x3eae11783569f53 0x3eac2828fa902fd) (w 0x12cc1b7880506b2 0x344155801b08f2 0x260c7a74fa99dea 0x19d433986bb0e26)) (q (w 0x2c2c57d4f4f93a6 0x3e1c7d34afb9a42 0x125451a4f878462 0x130428f8083091e) (w 0x1aec4d3871315c6 0xf3c33a8673078a 0x137c0b688ed0eda 0x3ae415443cf8232))) (q (q (w 0x20f444083cf015e 0x22243fc886710fa 0x1db62cf816d10f2 0x1e643c88ae30f41) (w 0x3ae67be871f0caa 0x3e9e42781191131 0x3ae47d5c22f1715 0x34bc2af8b3708fa)) (q (w 0x8ec12a880515f6 0x125c3d34afb95a2 0x3eb60b68eb91a5f 0x2a5c7b88f5919a9) (w 0x2fb47a7c9d31e9e 0x374568823b1f5a 0x5b457d8e9d02da 0x2bc4348e9d0eda))))) (q (q (q (q (w 0x2ac7ca8fa895f7 0x6e452e89c31a42 0xaa412f82550556 0x21a406e876d15f6) (w 0xf3c44042559d3a 0x21e4444887d107a 0x1db62978946879f 0x2bee0b680dd1e9d)) (q (w 0x95416e82a10ed9 0x1047b487d88edb 0x347c26f851f0f2e 0x1fe4433883d0ff6) (w 0x5b406e88791112 0x3d3e0af830a8083 0x34bc7be4fa98caa 0x3ea60f58fa89efb))) (q (q (w 0x3a74687823b1f59 0x14bc6874fad8a5e 0x3dde7b48f769a1f 0xc455283ab08f1) (w 0xff46328478954b 0x1a2632c3ed07fe 0x2a964d18aa5008a 0x11e44f083ab0965)) (q (w 0x319455283851386 0x97c14f8805045e 0x1042978fad1a1e 0x3a7443480dd0eda) (w 0x10612a82dd05a6 0x264c297846b0b6d 0x95616c81a115ba 0x11f459b81d91715)))) (q (q (q (w 0x95612a823b1d72 0x5843cc81190f21 0x3df438f8923053f 0x5b405783cf04aa) (w 0x3e1c74e859f10d2 0x95606e804105b2 0xaac1e7c1cd06ad 0x10416c82550edb)) (q (w 0x9561b984b28083 0x35ba4f0c1a31ae1 0x10845854aa58a5e 0x14bc59b8a911f3e) (w 0x2b740e98d730552 0x9744e68ea305b2 0x353a020c0dd0082 0x2b4256ec1a5046a))) (q (q (w 0x43c5044d0f85ba 0x1d2438e8d7189e2 0x35ce3f9896d0e22 0x21f441e80731ca1) (w 0x3e5444487f910ce 0x23c134828317de 0x21a40b68d0f0476 0x3e346b14d0f8082)) (q (w 0x19f414f4e51903a 0x3a767bb8e508cfb 0x2ab2751cf511185 0x1ea275ccf9b1c5e) (w 0x34bc3d287a7152a 0xfc455180689ea3 0xefc022891307e6 0x3a741178f691ae6)))))) (q (q (q (q (q (w 0x28145f540459ca2 0x23ac47288cd1186 0x3440228f75092e 0xb4c7a88eb9019e) (w 0x5b406e8ad1055e 0x343c057804110d2 0x2a8e09284d0808b 0x1aec38989831d45)) (q (w 0x58426c86750ce6 0xfc237810b099e 0x35cc57d83bf07e2 0x174031817b01a2) (w 0xd640f88add1d72 0xa8413481a51a9e 0x2bc6878045011e 0x116020886902da))) (q (q (w 0xaa402ecdfd0555 0x125c728498385ba 0x1cc3f44afb9ac6 0x21d440b88b111a2) (w 0x2a544634beb909a 0x3e6c3ec4d0f9196 0x347c54b879709e2 0x2b746a94d739112)) (q (w 0x243256ec2a90556 0x2b7415787a719ce 0x10402289831a5e 0x8142788d5a95bb) (w 0x1dfc47a890d0bea 0x81448287e09a5f 0x213c0f588c4840b 0x3d5410284f11ca3)))) (q (q (q (w 0x147c3bf8c8f11ea 0x5ec10f891117d6 0x11e423e835906ae 0x8ec0d481b90036) (w 0x3a760b682a90556 0x147c7bc8d2f1a1d 0x3de450488c29a5f 0x125c4758cd5021e)) (q (w 0x24446978f711eea 0xabc1698afb1ed2 0x260c6b98add1d3a 0x21a40b680dd008a) (w 0x6c50a40458082 0x11d423c8a93171a 0x1e442b98caa9223 0x1e843d187a50f52))) (q (q (w 0x3e1c3be879f0e72 0x11416c804101ba 0x260e12989cc808b 0x35624e6cd9b06ad) (w 0x28264e682a7133a 0x2e5a56ecd0f1191 0x30dc2af83710752 0x2e3616e8ad104a6)) (q (w 0x1e7c3d18ce71209 0x27345684b978f4e 0x2bec7b48d2e9957 0x257c65582af05a6) (w 0x1d945cb8b8d125a 0x1040b68b8d0cae 0x3e245c54afb808a 0x339e11883569957))))) (q (q (q (q (w 0x195c3b282d9172e 0x11457d8cab1a1f 0xfd447f4afb8082 0x86c10b85410b36) (w 0x230c29385730ad6 0x195c3a588c91162 0x1dfc395877d0e72 0x356629388c29a5f)) (q (w 0x3dd44728d2f1199 0x10406e8b8d1a5f 0x125c24a848f008a 0xd5a6b9c86915f6) (w 0x32ac6974e9d9f12 0x123c24a84971ae6 0x374020804515f6 0x1324776404190d2))) (q (q (w 0x1c6c040458282 0x286c1344afb8016 0x35ce7d087fa9a5f 0x2d646b98da91d59) (w 0x2adc43c4d738a5e 0x20126c0c83d1ae6 0x36a64018fa11b52 0x16c2618cc3119d9)) (q (w 0x2c2e2e7899b1616 0x3ab63f08a8b111d 0x3b4421e88d90961 0xfd41fb891b0a8a) (w 0x244c49587650e56 0x3ab454b86570efe 0x2c2c33e8bed1ede 0x14bc5ac8d811b52)))) (q (q (q (w 0x2c2e057859f0c0e 0x1b9a6c0cda3110d 0x2c6b18f231236 0x3da44868f6e9b47) (w 0x344401867d1b46 0x16cc54985b91b02 0xb64150852f0b6e 0x2c2c15782d305ba)) (q (w 0x21a40b680dd015e 0xe742594b0b8082 0x173c6c0c47508f6 0x35cc6c8842116aa) (w 0x2b4c43c4d738a5e 0x33d2569c83d1102 0xf045294da38b9e 0x30fc25988f906de))) (q (q (w 0x292a259c003070a 0x31940348047006e 0x12cc1e781b891f3 0x35cc5698b551b46) (w 0xaa4155823b0a5e 0x2c2c020886901ba 0x2b4e2a28ad69497 0x30fe43f8883110e)) (q (w 0x12ce15684b314e5 0x1e8438f8fa90f21 0x3da426c867d0a3e 0x2cac0b68ced0c3a) (w 0x1084259823b1a42 0x14bc61f8b551b02 0x2c2c52582af05ba 0x292e020886901ba))))))) (q (q (q (q (q (q (w 0xf3e15383cf15a1 0x19d435d8ae30476 0x230c6d48cd711da 0x11f44cd8d1f1ee2) (w 0x2c2e2978b59015e 0xcfc26e86df0d85 0xc2472084c104e2 0x19d435d89a715c6)) (q (w 0x335c201811911da 0x358c40185b703ee 0x21d44588f071186 0xb641508d1f1ee2) (w 0x14bc5ac8b0b05ba 0x1b0e3038341015e 0x6e40e688f90f4d 0xdfc1c2894d0e42))) (q (q (w 0x347c12f847916aa 0x11f44cd82a90556 0x348466d48f98a5e 0xdfc21084b306ea) (w 0x358c23c847516aa 0x23e416e82d91a3e 0x125c361852f16b2 0x292c23e848f092a)) (q (w 0x12ce020816d01ba 0x6942c684450c45 0x34841348c9f085a 0x1413446c3812e) (w 0x34ac0e981b915a2 0x23e659b85ff0bb6 0x14ec3ec84eb11fd 0x34343cb858f1f36)))) (q (q (q (w 0xfdc39c872b07ea 0x1dfc4898a970a4e 0x220c41e88810efa 0x292e43e888510fe) (w 0x2b447ca85db04d1 0x2c2e0e68b8a84d3 0x33c13481a31a56 0x297458581b884d3)) (q (w 0xaa41558cf51a42 0x9a60b68a4b04d2 0xa9c26a83bf031d 0x33c5568d2f0216) (w 0x2fd20c7c0af01a2 0x2c2e1548d2f1526 0x36543e9418f831e 0x236421e86e5189e))) (q (q (w 0xfdc2a2891b11b6 0x3dbc4958ead1da2 0x1d9433e8aad17da 0xf2c3bf872b0cae) (w 0x20fa5acc913152e 0x68453e4bf599b2 0x36040dc837f06e6 0x1b0c52e847508f6)) (q (w 0x2d6405782a90556 0x292c54b84d9031e 0x9a60b680dd04d2 0x11d40578c4f1559) (w 0x1b943af8bd50806 0x34342b783c90dc6 0x1df429387390eaa 0x205c4588f071186))))) (q (q (q (q (w 0x3dc447288cd10ea 0x125c47c86c39a3e 0x9a423e848f092a 0x9a6303816d01ba) (w 0x134c237846b13c9 0x38c085801f12ea 0x24b433380af155a 0x28646b385de93cb)) (q (w 0x27964f2861d14fb 0x3ab2632c17b02a1 0x2a5c7b7892b15a6 0x19f4085809b18ca) (w 0x24b43338aad01c2 0x26e0b68a9709b2 0x26c0578a7d1779 0x2a5c1f984d913ca))) (q (q (w 0xabc0b68a4b1226 0xb7416c855d05a6 0x125c361409b84d2 0x26c23e848f092a) (w 0x374259826905ba 0x104303886902da 0xd6c02281908137 0x81c54980458c3e)) (q (w 0x14bc0f98a910416 0x9746ce83130072 0x12ce020809b04d3 0x157653e8da70c39) (w 0x83c18a81410c3d 0x19f66bf817f040e 0xc541508da508e9 0x347c1ab820b0622)))) (q (q (q (w 0x1b0e6d98c111986 0xaa415581cd1afd 0x8c456849e586ae 0x1d542d487970476) (w 0x21fc440877d0a4e 0x282433e4a4b910a 0x2fbc5c582dd15a2 0x16343ad8c208cfb)) (q (w 0x12842368b430c3e 0x8c40ec817f166e 0x344067867d0342 0x19f65c58bef1306) (w 0x83c0bf8c191689 0xaa44f28d9b1f42 0x30c42dc8a4b0cfa 0x19f616e8b8b17de))) (q (q (w 0xa846d2855d187d 0x82c1578311062a 0x304466183570b12 0x28264c1867d1b66) (w 0x21a406e84b30cf9 0x260c36180410136 0x26c2598a0908fa 0x10606e88690082)) (q (w 0x11204dc2230331 0xc4c103820b012a 0x9747038d9d1522 0x1e446b88788808b) (w 0x83c11a44b38f52 0x22b403987e48cfb 0x232c4248871101e 0x21a678d82a68d87)))))) (q (q (q (q (q (w 0x275a504cf130b35 0x1e1a525c6750d76 0x25c50a4a7d8082 0x11e423a82ab0036) (w 0x6e25a2c0cd1ada 0x6c0dc4c3f870a 0x106c0e88b6a993f 0x336606684750556)) (q (w 0x1a0c1b6857f01b1 0x17142e382cd0d6a 0x2df43b2890515ae 0xb3632b874b0a8a) (w 0x1eac03989331eb1 0x1edc3d687bf1d92 0x2b446a98d2a99b7 0x354e5f68a7c9a5f))) (q (q (w 0x1eac66d810f1495 0x1ecc3e587c31aa6 0x15cc67c4a4b8082 0x336e3d487a10f46) (w 0x292a6b3c6570e96 0x12cc3d04d71954e 0x3d24568823b0d86 0x359c5f544b39ae2)) (q (w 0xa9c078823b166e 0x7640e6879f0556 0x12cc1ac8357043e 0x2f8c6b88a4b1e92) (w 0x361c65844b39496 0x3392361c8c7117e 0x336c3cf4a4b8ae6 0x37047b4878697d7)))) (q (q (q (w 0xb6c66dc2d905a6 0x1eea672c0410966 0x2a5c5888d1f17fe 0x43c11d87730f8e) (w 0x1eac278832b00e6 0x1f2c3e48ce51d92 0x1efc3d687b70f66 0x12cc16d82dd05b2)) (q (w 0x2cf46a940738082 0x12ce0208b3d19b6 0x24ce55689331585 0x3b243e18b1183d6) (w 0x1ecc25987ab021e 0x2c041274bff8082 0x2b0c614807b0646 0x167c3e181eb155a))) (q (q (w 0x3b243db87ad051a 0x1ecc25987ab021e 0x288c6474b018082 0x66411387c119b7) (w 0x2b0c03d82410c92 0x1f1c3e18aad03d6 0xb646e081f71602 0x43c3e28bff05a6)) (q (w 0x1edc3d98ec90f56 0x12cc02087bf0f5a 0x368c7b18b929603 0x2ffe16d899b1792) (w 0x5a40878f071265 0x12cc5ff884d0fd2 0x24ce0398b0105b6 0x2d6454b84d91639))))) (q (q (q (q (w 0x2d6624285e5163b 0x32d408787d71f45 0x2f8c3d049cb9396 0x272c56181eb17ff) (w 0x272e32b87651da2 0x2d6405782a90476 0xb6c2598607090a 0x24cc039859f1602)) (q (w 0x22047178b1096b3 0x2c0416d84b316b2 0x20f42428fa29623 0x210c41d8849108a) (w 0x1cc2cf86071622 0x30fc23c4b119266 0x2d6606682ab19b2 0x272e2cf86071395))) (q (q (w 0x20ec4248fa31089 0x2d6423e89cb1086 0x181c5888d6d0476 0x167c58082db0966) (w 0xb6c6ae893300e6 0x5f409e49339602 0x254c47687da827b 0x2c4675588909397)) (q (w 0x57c0578a410615 0x20fa520c9cb03d6 0x20ec3e9884b1d52 0x2c4452087f11086) (w 0x189c32a892d0ca6 0x25d45c888f89483 0x2ab47ac810b0fd2 0x2c4616d892d0ca6)))) (q (q (q (w 0x5f43d081eb1e9d 0x2bc154823b06b2 0x290431386551622 0x26245e64b1185b6) (w 0x129c25284a91722 0x2904588884d11f2 0x2c0449984b305b6 0x4f43cb48f980e6)) (q (w 0x13640578b0a827b 0x17942428a97163a 0x63c23e8ab29617 0x2904585813d168a) (w 0x2c0416d84b300e6 0x28b2039c93311f2 0x3574039413d83d6 0x264a039cb0105b6))) (q (q (w 0xaa47cf852f1b72 0xb7412e8b83133a 0x63c6558b8c831f 0x63e03980410f92) (w 0x2782259c5731575 0x74c1ae80f1166e 0x2e0c5e38d770552 0x63c0e9c2db04ba)) (q (w 0x3a745c648f980e6 0x1e9a499c07305b6 0xb6c47c893317c6 0x27846e048f9831e) (w 0x24ce12e8983133a 0x16ec3e284b30f85 0x1eac27889330f8e 0x1f2c2f280731aa6)))))))))) (q (q (q (q (q (q (w 0x1f12499c8f90082 0x195c3b285f111ce 0x2a943e385bb152a 0x1f2c47c85e500e6) (w 0x24ce0208933055e 0x24ca4c9c1ef16dd 0x2faa0e9c07303a6 0x1d2c1ab89cd043e)) (q (w 0x24cc16d8ad10cae 0x1e5a4e6c8f900e6 0x17940668d0f090a 0x74c4e6893311f2) (w 0x273449982db0eda 0x74c0be8ab083a7 0x74e49982db139a 0x11f40578e850555))) (q (q (w 0x33ca3b6ca97155a 0x42c3b648f99b56 0x186c75e831509b2 0x19f44ce82070c3e) (w 0xd640b18357046a 0x1cc0e98a7d154e 0x3c459b8db28edb 0x6840d1835913ca)) (q (w 0x29f40e68b8303b2 0x74c03983570eda 0x8c44c18dc08edb 0xd643b6817d045e) (w 0x1db6039804106ae 0x2b4a022c52f0089 0x1ebc52e87c11a3e 0x320c1508da50256)))) (q (q (q (w 0x82c3dd8311062a 0x1f1c66187c51d52 0x3da43d58ec9008a 0x1eb43db87c90f0e) (w 0xb7416c8dc10f7e 0x1db415782d305b6 0x106039804103a6 0xd6459b80f113c9)) (q (w 0xefc75a404585b6 0x1f14243888280e7 0x1db6692888083a7 0x24ce3d984871079) (w 0x27363d584870fb1 0x27863c384870f2d 0x34fa520c5bb1235 0xa2475b4a7d87ae))) (q (q (w 0x2c060c38df4954b 0x3902585c2311f05 0x14347ac4b118a16 0x2d1616b8b66963b) (w 0x24a25acc08f1ad5 0x18ac5be49298c72 0x282e3168a0a96cf 0x3d9a5bec63119f1)) (q (w 0x14cc2aa4b839eda 0xa9604982a48aab 0x23f25c6c18b1cbd 0x14d45a445138a26) (w 0x1436286896291fb 0x29d2328c6390ca1 0x18b459149638316 0x2a2e2858a8a94eb))))) (q (q (q (q (w 0x30da37fc50b0dfd 0x132c18a4b2385ba 0x143e2878bca8997 0x28225a4c6331901) (w 0x3b442584a098c52 0x2dee31c8b7a8963 0x2c3a5e3c50b1d51 0x18ac57f4b0f8c6a)) (q (w 0x142e2858a7495ff 0x3d253ac1691515 0x144479b40f581e2 0x2a2e0b48bc68a23) (w 0x22da5e3c8050621 0x1e82361c8c90d86 0x37125e5c5990ae6 0x20147b94bcd8416))) (q (q (w 0x30de7ab8d4e97d7 0x7ca61fc07309a9 0xb4c1ac4c81840e 0x33666608da69957) (w 0x2cba672c573113d 0x153c2318465081e 0x1ef448d85ef016e 0x2004452886b1a3a)) (q (w 0x1dfc4c086570eca 0x10445285bb1eb6 0x343e0bd879a99f3 0x229c4518cf91141) (w 0x210267cc04110f6 0x2ab4085810f163e 0x2dc6878d258fba 0x33e443d81630f7a)))) (q (q (q (w 0x33e60208f5b0082 0x260c18a8ccd1985 0x3594085884112ea 0x1f7405b8a8f021e) (w 0x5f40bd8d1f0f7a 0x24b432987010f36 0x343e0b1804110f6 0x330c18a820b1821)) (q (w 0x354e08787909a7f 0x1e6a67ccd0f19f1 0x2dc6924d0f8082 0x1e6c0be817b0f7a) (w 0x10443d8cf902c6 0xd5c6cd831299f3 0xb74085810f1082 0x1ef405b8aad0fba))) (q (q (w 0x58c687817d02f6 0x33e6020887b19f2 0x1d3e2b9874f16f9 0x343e56b8a951ab5) (w 0x2c8e0d181d91645 0x228468f88e315ad 0xd943474d25914a 0x38042b68e19078a)) (q (w 0x1a3e2b981eb1492 0x15442a2854f0b8a 0x2b5c4868ed11ab6 0x1ce432b87650e96) (w 0x359637a86990efa 0x252c4a4853119bd 0x34924a4c5731c02 0x33e41ac82af05b6)))))) (q (q (q (w 0x19ac4334cdf8082 0x33e612d81928cd7 0x20f641e84851081 0x357a34fc0010d3d) (w 0x1e6a687cad71a1e 0x343c56e4d259e92 0x17d46a687d295bb 0x21143c8854502f6)) (q (w 0x58c42788491082 0x5ec3f04d0f909a 0x227455c8d4d8f3e 0x22226b3c163117a) (w 0x22f26b6c8a7090a 0x1d3c44f4d719f46 0x2274452874f914e 0x35ce10f80411142))) (q (q (w 0x229c2dd88e31231 0xabc02088a31142 0x1046b98357114a 0x35ce0b287dc9233) (w 0x35fe48c825d1c55 0x36a669581cd1a5d 0xdea6b3c8e51acd 0x12d41da46eb8dd6)) (w 0x15242a389149b73 0x1beb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,80274013634694),(17,7674638261116055158919),(32,869295341987176542),(34,75264192429558412059443353),(42,66498447125093785481150608),(46,76171514204242622538997910),(48,71334740848004539675189385),(57,8080588236176491692166),(60,117660227911766),(76,64383048328715367900954771),(77,122105677195626758332022818),(80,2596448045819348736855267885908000),(81,8117409665079062012051),(89,4206317070398024597522),(107,117659959230615),(108,13577312604388663763017),(122,75263638950656313262219403),(137,11585118287072999202845),(142,27203266172774358056132626),(152,119859250954395),(153,3383607),(158,13355960682153647882299),(165,4482947375374922190413203466494088),(194,80273610948643),(199,623980117222821012904692424798),(200,94018043199622),(201,98416089710726),(202,124804368777350),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(211,194621209362531),(217,1324114369164148775),(219,12215189671),(220,11275657350),(221,12215181446),(233,963853890657984601),(238,136905573990569),(246,1342130966965354539),(248,12483657899),(249,11544125578),(250,12483649674),(258,931007080798168448107478188060),(283,12886352016),(284,995415928333795526),(294,11289668611578937106450),(295,11289920813158069854226),(296,4206154918270511505435),(298,1117012018358452376),(305,837769598330101906),(306,1089973376620331187),(307,1089971177462849682),(308,1139544309341053111),(309,1089973376620322962),(335,86446239720610825192603670),(338,828762948025671827),(358,784731264081990537897861501853564735347955843157404696600),(359,614054529363309102598229131288),(372,1121529912375025817),(412,1000293334364073782189368819741),(435,179227241062471),(438,14794739153262386675778),(445,179226167279687),(446,179227241021511),(461,118211527385238),(474,181425459003467),(475,3911160149773751246920),(487,106115221610674),(489,76170370280882236046180384),(508,30226687643574785622474818),(514,30226503189645946920697890),(521,12470404365078758055954),(522,12470512451469814947858),(523,12470512453668838203410),(555,9335146994218279608473),(558,174243349237442104375892343176594781913120),(569,7933045819780329840787),(571,968389381894357081),(589,2434136767347830231678982132613144),(599,136354006220952),(600,511805950012342414503419243233543486767170),(601,38690238436166247341867100),(604,539806538792282755874612060182),(613,995407130629849244),(627,9150566931049000927325),(633,2515266406971510306941989988876316),(645,563013731606028348),(646,38689205310393581574504470),(647,856757874586225719177231654945),(648,601696894284350861488281051200),(649,3247018808627060539418),(660,194620672491619),(661,194621209395299),(662,136355885244595),(663,227),(681,2271889873848535090615370251567138),(682,297137347494716228791800496162),(683,891425031574052344718489354278),(686,626472622208411047165508878486),(705,4237315833064222388369022851401518292576829506),(706,4103505916690493054526937070523963172245274690),(707,13429788193594314162220),(740,13724918087124272185396),(741,7627107077052457967525339045756980),(742,13724936103172250435636),(745,1134963187700703323),(746,139104530170069),(747,16980533429),(750,1135043461982863577),(770,1121523865061097589),(786,95),(787,28992077918),(798,213859441066002),(799,616559428347343398083389521968),(800,216058464321554),(801,218257487577106),(802,14315123789751604543522),(803,2312442300355490579888528234397714),(804,222655534088210),(805,224854557343762),(806,15089887040847405711394),(807,3449143),(808,36574175493948579860906016),(809,3514655),(810,3547451),(811,27717009502),(812,1067464173972308107),(815,14462634693044667080722),(818,3449113),(819,3514649),(820,3547417),(821,1540348726613663766),(822,3416349),(823,153824247165813226898073070772647151149090),(824,9298276025712023183453),(825,3383583),(829,1121530462063755417),(830,130304007536784),(831,14499591230488700059682),(832,12212194965348715659298),(833,14794739135668052885538),(834,1414189110893436978),(835,3187043),(836,120960977158283),(837,117660630597718),(839,275403362341466700853890314273558226395305259729027112),(840,3186987),(842,2515308503280075520234416035397666),(843,2029367054480517152790),(844,3481903),(845,3547439),(846,282280554095039643588122443794),(847,19949416089176902293798930),(849,3350835),(850,316932297130984129881297854486),(852,120960977617035),(855,3547447),(857,2028399433919380983149711151349784),(860,3383611),(861,3416379),(863,129359785358015156426375194),(864,14020088512500852293692),(865,13651725658006848667698),(866,2515266397298923014271456770277404),(868,3350845),(869,80273610948709),(871,3121473),(872,36574175471422335386845216),(873,98416425255046),(875,3547457),(876,3187015),(877,30226244885683271100547090),(878,3252597),(879,14647165200672710262850),(880,3318099),(881,14942313105852063088706),(882,15052993570294320398402),(883,80273610948710),(885,224306144018503),(886,3187019),(890,28455207006),(891,3187027),(893,1089951383434608754),(894,3383639),(895,2596433184796295188168745448374294),(896,3514711),(897,52174511276858908223245567086349860904),(898,3383643),(899,2842911),(900,3514715),(904,80273610948720),(907,2596388618048186536256528225402902),(909,13023977838920633810992),(910,702641815480746012),(912,1116972981198831736),(915,13614242124081880907846),(916,986403230916870298),(917,3449191),(918,3481959),(921,19940752691209069401735408180678557751),(923,2974017),(924,3416427),(925,8966135548799832473746),(926,3481963),(932,80273610948714),(935,623960469890680355909645615152),(936,4612194984016132948048),(938,3416435),(939,3449203),(940,1544798451580682290),(941,15906513073),(945,11806479192865622130736),(947,15532735037343984713784),(948,1288077325875019802),(950,117657945587801),(951,563003285842886688),(953,4612231017210527318076),(954,576509136654090295),(955,114852675792886373519163437),(956,4722789856972772868128),(957,2547999),(958,27918336094),(959,28186771550),(960,38689205292379183065022486),(961,563003285842821152),(962,837771247530205330),(966,16376553682),(983,684627416971264024),(999,1368201),(1015,819735405792378934),(1017,837749804301860922),(1019,864771402066083904),(1021,963869287847886934),(1023,981864992377716826),(1025,1094498968963571890),(1026,98968060395688),(1028,13960265803),(1030,96718788228419618752167965),(1032,9003105606939157643476),(1034,34714767393885933500583382057903757640672481845282),(1036,2454431560583041301546289728946210),(1038,1135006073687965820),(1054,963872582959571002),(1076,55617340012315028457127978),(1129,1094495120471548102),(1130,13429788191944845393964),(1131,12886081585),(1132,196819561537603),(1133,196819561537571),(1134,119311240405196),(1135,2629919),(1136,1445707159580131350),(1137,136347026006112),(1138,136349643227225),(1139,5608355196092069716057),(1140,12416630951),(1141,136349643309145),(1142,1288079525166710806),(1143,708176663915671775896394014742),(1144,15975456864322661515296),(1145,12550815771),(1146,3449209),(1147,102261024579611),(1148,1139547610761797816),(1149,119311441690777),(1150,307042983687456028022492430370),(1151,3689736170494453416007),(1152,12987084341976047943712),(1153,1585320401054597185),(1154,13872496542763753201752),(1155,119859250511899),(1156,2892063),(1157,3088695),(1158,4722911482202540408888),(1159,12550815916),(1160,8929197027404918743190),(1161,4722803383716452892704),(1162,2028448957264014187371642338213922),(1163,38689869460746878073749542),(1164,76171477310759422921801822),(1165,4464634545523806421080),(1166,100615380738099),(1167,38690090848697360352673840),(1168,14228791441),(1169,3547423),(1170,1360143716006101034),(1171,12550619179),(1172,1441214007528063008),(1173,981870488190722141),(1174,28723642462),(1175,4722789852024635015190),(1176,702623118883528763),(1177,7896044216647773003834),(1178,108205613165563492789141574),(1179,968386083359498375),(1180,1094498968963571893),(1181,9664208929),(1182,911162559004888571988586995760),(1183,8356652372349728772538716756770848),(1184,1094477525801844870),(1185,11437526296992653131814),(1186,12550840498),(1187,9298276039463032791218),(1188,4237642543515028428393852329292736487647182882),(1189,1657391190910009385),(1190,109962371203209),(1191,837771247731761298),(1192,139104596893867),(1193,10551960980964577091606),(1194,1121523864993988761),(1195,1139547611231568050),(1196,869297544836251801),(1197,963850593868234838),(1198,55314591967526261657600136),(1199,3514721),(1200,2892097),(1201,30225580726326077036003368),(1202,707150362641645626),(1203,316941969902793790644325449754),(1204,11621872155385632800794),(1205,1292566082363932698),(1206,1134987379708313724),(1207,80273610948704),(1208,299616552193190518950048956448),(1209,1139531664957218976),(1210,139102919434394),(1211,1396217593001721878),(1212,50180385245267462592258009073000398866),(1213,199018786103370),(1214,2810167),(1215,1292563883072208918),(1216,3449175),(1217,12550856885),(1218,963870386218524806),(1219,9150548936445525671993),(1220,139103053766856),(1221,1117010367546597430),(1222,2892119),(1223,3416445),(1224,75263602133733207933354120),(1225,102815948316811),(1226,1116998272918749241),(1227,2434136759790973803798492227059736),(1228,14315123807345938333762),(1229,1139547611231617208),(1230,869297544769192109),(1231,240188780772721979183956623392),(1232,986407080079573139),(1233,824241204979908742),(1234,1139547611231699122),(1235,3416411),(1236,1139547611231748312),(1237,16644055165),(1238,2031745),(1239,1089990963436904531),(1240,1134992872366907451),(1241,4612122919272651816989),(1242,837755299443515453),(1243,1134992875118403645),(1244,13208413754460270542886),(1245,121508115734677),(1246,73450582456316567458594962),(1247,12483035179),(1248,63228831621216),(1249,118211795402887),(1250,116560246309013),(1251,119857237196827),(1252,118211795427475),(1253,86446239585475346231984150),(1254,7895909108658951888924),(1255,842274297670213779),(1256,3481969),(1257,138553096110173),(1258,14295900304),(1259,11585118287070851473434),(1260,1116994424628682904),(1261,97866870423610),(1262,8080516165936191045776),(1263,6494024117452704669832),(1264,963853892805468249),(1265,119858981978151),(1266,7121285486749557293206),(1267,65289669010057027776749704),(1268,102816753819802),(1269,2596457950850820294415752003813408),(1270,7121280982050149761170),(1271,30225580694794831592177682),(1272,32342455320772237928497170),(1273,113643749955256794804297784),(1274,13872496542762679066649),(1275,38689094508320405579890717),(1276,1116998267818156087),(1277,1630414672786972770),(1278,13651153631026661179442),(1279,38690090808156164995727385),(1280,1135028616293875868),(1281,1116976274834137143),(1282,1116994970223206443),(1283,1612345298024710199),(1284,61147023406922231373257586619848196130),(1285,14020088509751603503133),(1286,96718788480624496352821280),(1287,6442983473),(1288,16980344949),(1289,1896045683048497174),(1290,8929061901821495361670),(1291,1139531116342493384),(1292,1117027414004408500),(1293,139102986346675),(1294,16979501149),(1295,990912328639144083),(1296,113648177151315388454928472),(1297,31133529501157608820891666),(1298,11585073225236054728730),(1299,139104597278829),(1300,837732759723499571),(1301,1103514963975757970),(1302,13355960682153647882282),(1303,13356582241031343136866),(1304,4722848419710847377458),(1305,9335169527057608974507),(1306,282280555275775397087943393298),(1307,108208048433055081740124230),(1308,1139547609688015048),(1309,13577871088677286715472),(1310,9664208945),(1311,14020088508102268911676),(1312,37783396492999085888618584),(1313,1116998270905163831),(1314,118761685852310),(1315,1094495120404332698),(1316,13577366650333239574576),(1317,8928787148157150437485),(1318,7084252354570109820987),(1319,118211594215559),(1320,121510599164104),(1321,114362766647431),(1322,972895731106144403),(1323,70125667395848190443806784),(1324,120410751983816),(1325,7084297404314104045593),(1326,118211594076295),(1327,1116998273120706712),(1328,864793390217691179),(1329,121510196502728),(1330,9298280542512233480392),(1331,767614105156092543089925996566),(1332,105560834596928),(1333,120410483564742),(1334,136905573990600),(1335,12416508038),(1336,824256599552082054),(1337,100617260548230),(1338,4722803382067185033238),(1339,9150454355355659141272),(1340,69955552220664109067963232467118645286),(1341,1094477526070509718),(1342,14832722075),(1343,1121530462131003561),(1344,12618090910408166268998),(1345,133605831188693),(1346,1094498968963555482),(1347,118211594494102),(1348,995408229403074696),(1349,316947410364156984900922392605),(1350,120410617782426),(1351,1288077324331466777),(1352,1094498968359362743),(1353,14161469587),(1354,4612231017210527285304),(1355,4722803383716721393696),(1356,4722789871818260496410),(1357,563003285842837578),(1358,8043622687135694553234),(1359,7505387856700126030729720984199195),(1360,13356005721448725102666),(1361,8117553796212875042955),(1362,134700644655253),(1363,106115221397657),(1364,12765709902292852490266),(1365,477423346976571410),(1366,576512431497625622),(1367,3209985700644520198170),(1368,869295894494970001),(1369,8154037394664548139040),(1370,11879637126),(1371,4722789871266356789270),(1372,38690238350587407785787421),(1373,4722929496601989464156),(1374,116011027546259),(1375,55616491349509745386070151),(1376,4722789854223926706202),(1377,4722789853673566847002),(1378,38690090763120168722120729),(1379,118761685926023),(1380,3579091739248066830361),(1381,1396146124410372123),(1382,1950088878576943126),(1383,109413756493959),(1384,101167352135848),(1385,38690090848697360352739384),(1386,4722875441308947120160),(1387,4722911475605470642232),(1388,2515308503280075497729613917339700),(1389,13208413754460270772294),(1390,623996742129448424512479232056),(1391,1396163716999209010),(1392,1139547611231781084),(1393,1414189112973811762),(1394,136902150955161),(1395,15638003879),(1396,9298280542510085734567),(1397,139104933011692),(1398,4722803383716721328160),(1399,9298276039463033012434),(1400,1121530461929537689),(1401,986403780672577675),(1402,12953321529),(1403,11806425149669825052697),(1404,101167352135815),(1405,98967590600871),(1406,13960298567),(1407,4612194984015461744688),(1408,1819518574713471015),(1409,9298276039463033053394),(1410,10551947485560401297437),(1411,133605831123122),(1412,123617277192009961460531234),(1413,869293696008462448),(1414,123616539322239865447612450),(1415,4464535439940503601184),(1416,12765583798204147130397),(1417,1139531665762640050),(1418,145657470096019569166547312004427082432546),(1419,279804674459190739707841757202),(1420,972895729294188627),(1421,828762948696940713),(1422,1288082823701569558),(1423,133603213631642),(1424,12953321521),(1425,76171514204247570341306537),(1426,53330676514872),(1427,139102919499930),(1428,680113918785617946),(1429,1139544860774793372),(1430,2535581007851665260734022372622370),(1431,3763460089247011454994),(1432,120960977551387),(1433,118761685434451),(1434,4612109392530448449568),(1435,1121523865061171383),(1436,1558314196654506013),(1437,12550619187),(1438,106115154288793),(1439,66498742309027761852973196),(1440,29319808829428677921341469),(1441,139103053611165),(1442,1121523862846480534),(1443,70427898814747242860322966),(1444,63145469517485573163278127267844948048),(1445,11806461196059701379097),(1446,113652604392412726822567977),(1447,114852675792886373922201692),(1448,8929206035155875692742),(1449,7627107077052457967525339046019156),(1450,1139544311555875029),(1451,972895730301067417),(1452,12550594707),(1453,1000292125438272184708288053282),(1454,1378133375638200343),(1455,916177787583101432530488442964),(1456,7674768884197953249416),(1457,118207567044679),(1458,1630361895557636173),(1459,13577366650333038387277),(1460,114852565094406983399596124),(1461,534855084556336815274632355976),(1462,1396214294534086678),(1463,102815746990219),(1464,15200693613226860347424),(1465,8929215044004330766538),(1466,563003284097818680),(1467,14161502355),(1468,1089988771796639931),(1469,4237577169922119083631047376055497164277121058),(1470,13577348635934797389872),(1471,118761684885527),(1472,1666447872617250931),(1473,6641625096038661234721),(1474,76472675234545006568734776),(1475,13761721467540317995042),(1476,121510733349021),(1477,136902151168176),(1478,30225580726326077035995175),(1479,136903762043084),(1480,136903761952921),(1481,1121502421899804825),(1482,14832836817),(1483,13873086586891363549272),(1484,136902150979737),(1485,1121523865061171353),(1486,96718788498638895130804256),(1487,1094495670428213395),(1488,11806479192865622065184),(1489,9335173998771600531624),(1490,139104932823221),(1491,1089973926376145066),(1492,4722888963654916227154),(1493,842273746773524627),(1494,1612416766616059942),(1495,972895730300797011),(1496,102816619602074),(1497,698128317295099926),(1498,65288746528717261354746001),(1499,1103514961828012178),(1500,936828446482432033),(1501,1094498968963268755),(1502,16980541533),(1503,10551960978765352484889),(1504,130306826453197),(1505,11031603344631304355874),(1506,6494033124652764766344),(1507,842272097908900008),(1508,1139547611231355057),(1509,111226488643368591788146736),(1510,130304208887976),(1511,13208765036330985783399),(1512,139104932790485),(1513,1139547609419579592),(1514,921139219441970303187357958226),(1515,1089992070801309901),(1516,986399382491603098),(1517,13651153627726985224245),(1518,846849518089057878094811643976),(1519,1089990971088363721),(1520,995415378108162204),(1521,106115221364881),(1522,123616834470152191827386402),(1523,13208413748962376736809),(1524,93696068076206599713513494),(1525,102816418201768),(1526,106115221397649),(1527,136902151168160),(1528,297140974714950986839901093940),(1529,121510599155912),(1530,981886983817895994),(1531,869297543158374545),(1532,4237315833064303522959802078134545244209348674),(1533,1094493471136735379),(1534,1121529913046376658),(1535,106115221364842),(1536,247607957051790787799937204251),(1537,136354006221005),(1538,10551947485560669921312),(1539,1666430276136091730),(1540,106114214731921),(1541,1089990971155439762),(1542,15200693644017212915800),(1543,130306356682952),(1544,1139547061408399532),(1545,2596448044912654372142095438118944),(1546,139104933011676),(1547,12618090910408166268950),(1548,1121529362753708233),(1549,1094493471136882835),(1550,1094477524124123270),(1551,1094495120471548105),(1552,130306088214726),(1553,130873009199294454394388522),(1554,1139547609419415733),(1555,1121523865128444088),(1556,4722789854223926640666),(1557,1950089428668301334),(1558,9335142492817742848157),(1559,8117553796211801292946),(1560,16980541617),(1561,12953518129),(1562,9298280542513306992820),(1563,106115154485392),(1564,2535600817311215543840439949131810),(1565,104575551798932480008347677),(1566,7626800087267668160892827654226016),(1567,66499000581471836478521478),(1568,118761685434503),(1569,262473513614047507931055063074),(1570,37782510954694209209499677),(1571,1116992773347090489),(1572,1000292125770471208420668547106),(1573,114852675792881974466011165),(1574,2535600816102142132265419658395682),(1575,1842008535437951003),(1576,11806479223652350337056),(1577,114859759342597481028821024),(1578,14315123796898967068706),(1579,1824007881293578267),(1580,96718788228419618550841369),(1581,14905419607257672720418),(1582,7121262966551994310710),(1583,53174150398874712499093032052686454816),(1584,120409073991837),(1585,133605831155925),(1586,8117436673482283974801),(1587,981904030141407378),(1588,120960977551507),(1589,12953452577),(1590,106115020095641),(1591,106114483224721),(1592,133603213394067),(1593,8117409653533988520083),(1594,28723388481),(1595,7674741838960152158348),(1596,990879889489027212),(1597,15532703509397612847192),(1598,601707171482019217629267410998),(1599,1121529913046163637),(1600,11879669898),(1601,12550750355),(1602,869296444452053046),(1603,118211460284551),(1604,1878064824006098994),(1605,1139531116342476954),(1606,121510599147718),(1607,576512432571498534),(1608,109417084343102678267330634),(1609,11437499272096421175334),(1610,445884953365118994),(1611,128107534688406),(1612,777520040665260331767880409137),(1613,113643749973274493660758072),(1614,136355079970966),(1615,13356040359),(1616,909811796520558635),(1617,599229175598864247485581377675),(1618,1089992620221554834),(1619,12214599719),(1620,11585118260682304167978),(1621,106115154485408),(1622,128107467563142),(1623,119311374540934),(1624,13651113095330943262770),(1625,1540279456911474743),(1626,102265051283483),(1627,871548477895258300936769241117),(1628,12886081569),(1629,4612109392530448465962),(1630,1089970077414260850),(1631,837768498281513018),(1632,133055739748507),(1633,1139547061408858292),(1634,864790096045736000),(1635,134156727574675),(1636,995415378779332754),(1637,139104596877450),(1638,15906472107),(1639,139102516502666),(1640,102816753819818),(1641,1134992874514653275),(1642,9150287705671201398812),(1643,9150566928848098377817),(1644,8929219545404263325846),(1645,21269737268364250137556009598314692626),(1646,224308023312483),(1647,9150548936995348938846),(1648,8929066406522781909138),(1649,1121502421899878560),(1650,68727060930656),(1651,106115221495953),(1652,819718361281486902),(1653,869297544769151130),(1654,16980541612),(1655,995413179554291858),(1656,7969961829223346929810),(1657,139104060317896),(1658,136905573728423),(1659,990912328102027403),(1660,842273747645841542),(1661,13577348635934797389889),(1662,65289410570967669760229521),(1663,12064621012759039246370),(1664,1896078671618916402),(1665,436899747295928345),(1666,136902151110825),(1667,15975677575339622989856),(1668,990912328639144093),(1669,9187460452737296728210),(1670,1630362445917470779),(1671,41875712382707631765932031854567178296),(1672,30225580753346025398485010),(1673,981896331680506002),(1674,16913465473),(1675,1139544861982654621),(1676,1121502422369714342),(1677,3579091724402445123609),(1678,136349643120727),(1679,136353804386393),(1680,134704335896755),(1681,1103483076057931942),(1682,10470162465),(1683,1089954680358510679),(1684,16309174450),(1685,8929061902373466046630),(1686,76472675432724834878128272),(1687,8929061902373466046632),(1688,1044952773643403353),(1689,896308694488260742),(1690,819740898048262171),(1691,65288783476248604570755208),(1692,75263159357832243644145800),(1693,106115020071065),(1694,9150454355355390812312),(1695,9335169527058078793882),(1696,138548935098401),(1697,9298276039463032750258),(1698,102265051635847),(1699,120406858768467),(1700,18112759891526742782501747786997104674),(1701,13208386729564038815782),(1702,106113677443100),(1703,106115154485424),(1704,549957784193497929607120731413282958934050),(1705,102264245297179),(1706,1094498966211616915),(1707,896344757853309730557782392874),(1708,1116958686003912803),(1709,1135043453861634153),(1710,12953518113),(1711,1117025756146180201),(1712,136347026014313),(1713,1116991675178483832),(1714,2810231476392946470716743101101344967291748400),(1715,623996740321816141121358446686),(1716,102816619405459),(1717,102816283811987),(1718,1135024762164027481),(1719,76171477315281164759933111),(1720,2810068140192210424839516433539537206732406816),(1721,85768349687833),(1722,13651113095330339184727),(1723,1094477526137757873),(1724,76171477310752275358351477),(1725,124806650757288),(1726,12550815787),(1727,76171477090079742645764190),(1728,9150553451042148909206),(1729,810742502202335366),(1730,1135041812513841332),(1731,1135040155125457008),(1732,9150404784419448447030),(1733,981896331747737756),(1734,76171514217785309808754888),(1735,113643749955257346237980728),(1736,1099011914909573335),(1737,1094495120471548039),(1738,1842008533760188443),(1739,990912328102273181),(1740,1094498968963571829),(1741,7121285486199533084817),(1742,133603213631658),(1743,1094477526137757831),(1744,6899911046515666509959),(1745,1139547611231355047),(1746,9335169527059689398427),(1747,995413729243398294),(1748,8929061902373466046641),(1749,136903225057464),(1750,114362766925959),(1751,623997043402050974995499638963),(1752,842274297670353043),(1753,1139547061408399537),(1754,120410617364555),(1755,76473708765659781681012908),(1756,181434116046923),(1757,968375087236694151),(1758,11437499272096421175318),(1759,1094495120404078731),(1760,810742502202212376),(1761,98967590600810),(1762,98967590625448),(1763,119857236893723),(1764,626472924476808980763803721880),(1765,117659959230487),(1766,102266795638827),(1767,98967590600800),(1768,4464548966684519170080),(1769,837755298705260571),(1770,963872585039691799),(1771,83566575018007),(1772,9663946777),(1773,98967590600806),(1774,1630433370859986986),(1775,136351656640551),(1776,1094495120403939478),(1777,1094502817254269082),(1778,233104854622302),(1779,1396163716999208998),(1780,10551960980966120595481),(1781,61151870920151990288516444849520902188),(1782,166037731803174),(1783,11806492730053185994784),(1784,11806492703664571342873),(1785,11437247068317056942099),(1786,18777475348516194467834805788690710562),(1787,968367938397724810),(1788,85768349949985),(1789,129666223359703027364331542),(1790,9298280542510085726375),(1791,105565532856492),(1792,13356005721448725102651),(1793,7674710320360367202444),(1794,83569729347617),(1796,122408351372412926619615298),(1797,1010193227901060127682560852034),(1798,19940793260981850140194676532354359330),(1799,91284894117785883143143462),(1800,139104060121269),(1801,123315045737123898500644930),(1802,828762947891437703),(1803,6863017558368784269427),(1805,102816485163155),(1806,13651108587333000773682),(1807,123617129618052973334986786),(1808,11289920815357093109783),(1809,7896048723000072126550),(1810,5903665253400882323595),(1811,50180425894264476946820392258879422498),(1812,1914089222441812010),(1814,20771641885508748052392930660361502754),(1816,4612194984015730294826),(1817,123314123327853821684154434),(1818,64684172933940255078326358),(1819,117660629778465),(1820,64684283546847403920375894),(1821,8966135553199758000274),(1822,64684652625860011387723862),(1823,1121529912375124149),(1825,921139219441970303187357696050),(1826,139102986641621),(1827,38689869402176441069002778),(1828,13872496542763753201720),(1829,1751936542890541083),(1830,4612194976866689835040),(1831,117653516066865),(1832,138550948364331),(1833,117653515984935),(1834,1396182408629731369),(1835,111225898334040836727963696),(1836,21270183481375530474336865483927928866),(1837,106113409359929),(1838,1751936542622105623),(1840,136902151151776),(1841,262474119626695491017844785186),(1842,1360119526280503334),(1843,4125806661722910743014263376384913609589063714),(1844,139104933011634),(1845,963156039658538677876860207138),(1846,626472924550667999259517182118),(1847,1139547611231355037),(1848,950361788171845811),(1849,16980582581),(1850,13429788193594314154028),(1851,8117382631936224346265),(1852,8117274542246364061836),(1853,508958439301939232),(1854,38689869460746878073782314),(1855,487304290122605574901487157182466651111458),(1856,544759209185847611513826844812),(1857,8117346603139205333137),(1859,4612231007314721300512),(1860,11437823583498474553399),(1861,65288783422201560281809041),(1862,960671696029278924051612762146),(1863,1121515067961442473),(1864,10552357344464720887834),(1865,1116971878935371863),(1866,1049431081818857606),(1867,9298262516566905512115),(1868,8658067552),(1869,9187577548526832779416),(1871,954873082702602381),(1872,100065222516759),(1873,11585690321747621150840),(1874,76473745663672971553325268),(1875,8707854107422428856401),(1879,38689205319406831834234905),(1880,38689795628729638689775648),(1881,1116992772810219577),(1882,828762946549137542),(1885,1135026962529263709),(1886,134702188167317),(1887,130875517834928672752468000),(1888,119857237327899),(1889,599228871227253723670042624032),(1890,123314123386407213708361757),(1891,316941969976585272188394233888),(1892,85772108308513),(1893,4722848419710780194842),(1894,4722789854223926698010),(1895,4612109406824502353952),(1896,1693423836756484184),(1897,100616455241785),(1898,856683827105006567344938033178),(1899,981902378725490711),(1900,247615514018867605335282303003),(1901,7674768860558251925640),(1902,75263638878600918381764744),(1903,38689205319406831163146266),(1904,842273747176325274),(1905,102815948292235),(1906,4908882930624119978442833982570528),(1907,720655664368648273),(1908,7674624745370176069768),(1909,8117346603139205382289),(1910,119857237680263),(1911,1094477526070419595),(1912,3245574296305412597255825357733920),(1913,20771215915288153484462613428554760226),(1914,119859250946183),(1915,76169041687463665823301664),(1916,837769592356388891),(1917,7674750846159474008204),(1918,66498483964537087903039633),(1919,66498779112442267255906444),(1920,66196547657538609962229900),(1921,55617266144289887205113992),(1922,65288783485260751829147798),(1923,136351925076011),(1924,292762566370017298),(1925,614054529363309102048473317400),(1926,2434178864865653283477311055216692),(1927,4464621024277013389344),(1928,842259452384034912),(1930,7674566196924947456136),(1931,55616823422429918951276689),(1932,1612413468081176614),(1934,810742502202245148),(1935,3579091724402713559069),(1936,139104060399773),(1937,98967590600816),(1938,33853022344527157685223464),(1939,1010189298781447905144931418178),(1940,62871558931740610635374731),(1941,1135026959979126877),(1942,8744535901644524716168),(1943,14942272563558670942235),(1944,1396214294466838550),(1945,2332724718724998253256492586385426),(1946,174241189181094296529418552740539504189458),(1948,864776896872185889),(1949,7084252339178893434944),(1950,58035339130936131205513280),(1951,98967926169768),(1952,837755299107913761),(1953,13208386729564038815799),(1954,1121523864994062489),(1955,113648177466575609580175416),(1957,16980541621),(1958,106114684493969),(1961,16912490593),(1962,12483166251),(1963,12148154512),(1966,869293696008650848),(1967,106114214764697),(1968,9664733281),(1970,698140963961028640),(1971,105563317608481),(1972,106114483200145),(1973,981883686357368922),(1976,9150422813660022513722),(1978,9298275989428407902297),(1980,9298275991627162722397),(1981,58337312380965101647962145),(1983,8043717277023533613191),(1984,9298122867041077305433),(1986,1121502421430018193),(1989,83572548182049),(1991,702645112270495777),(1992,54407565547911714012545164),(1993,869295894763405457),(1995,76473745663672969002844328),(1996,1139547611231355048),(1998,73450139590326015885500550),(2001,1427416492866838577283415079489927483971092512),(2002,7121240442505469853848),(2003,1135026965348057115),(2005,1121502422369673361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572876,get4 s2572876 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572876 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d4703c1ad1229 0x15cc6198b7c9c33 0x30cc020889e9867 0x195c3a58041114e) (w 0x25241948c229867 0x201c2cf821f03d6 0x274439e877106ae 0x22d46f286270cae)) (q (w 0x35fc61988bd108a 0x7ac6114c339232 0x30cc02088a09847 0x12440cb868e9867) (w 0x1f046b289490932 0x22a445e8845116a 0x1dc439c874f100e 0x195c3be869b0e96))) (q (q (w 0x35fc14680410c4e 0xb6c15789190b3e 0x343a0cbcc33043e 0xb6c15788411ee2) (w 0x35fc619819706b6 0x1d3e66a87dc8d1f 0x1e6c4a4c4970f0d 0x312c3a74cd582f6)) (q (w 0xd6c2b98cd513a6 0x1dc42f885b91b22 0x1a3c32b8ad30eca 0xabc48c852f19be) (w 0x15140cb8c3305b6 0x2b4c24b889e8d1f 0xb6c157868f0f86 0x3dd4453468f9866)))) (q (q (q (w 0xabc3478ad30e9f 0xd6a347cc3305b6 0x30cc16d868f1ace 0x200c4494197832e) (w 0xcac51881130476 0x189c32a88bf1196 0x1f947b487a28227 0x65c4248f230226)) (q (w 0x337c61982d305b2 0x44e48c8d7f0a5e 0x312c3098d9909cd 0x1e9a0cbc7e90656) (w 0x2292169c35902f6 0x65c16982db031e 0x213466f86570ee2 0x234446488c30ae6))) (q (q (w 0x35fc29789190226 0x63e7ab8da88227 0x133a0cbcb2d1029 0x43c18342d38842) (w 0x1a3e23e8b3289cf 0xc441508da50ab9 0x6841ab8589179a 0x34fc6088cc31b66)) (q (w 0x9a40898cdf1306 0x43c76542698226 0x1f74420889f0476 0x63c0d18bed15a2) (w 0x63e02083531b52 0x32ac6d482d91eb9 0x63e1348041031e 0x343429e85bf1c31))))) (q (q (q (q (w 0x149c2f884910932 0x227c0fb88e315a6 0x226c43588010f7a 0x2284451889d114a) (w 0x1df439c88411b9e 0xb643bf872b11ea 0xd5c6a782af05b6 0x63e0c782690082)) (q (w 0x15dc11d8e6b0c89 0x17c45be82a704ea 0x23d44e881a9035a 0x1dfc37a8c23191e) (w 0x227c47181eb0c4e 0x229444d886b1002 0xb6e42088a1113a 0xb6a1a9cb1b15a1))) (q (q (w 0xd5c10f8c310b72 0x44e08982690082 0x222c16dc23b15c5 0x17c42dc8d910b66) (w 0x189c3bf865511ea 0x2284452889f11c6 0x44c157852f1082 0x63c1348cdf0082)) (q (w 0x220c24288a08227 0x20f4426418f9192 0x12462df881884d3 0x12663bf88f5172d) (w 0x21244228a411095 0x151464d455d909e 0x3dd447587650f8e 0x2b7432b849711ca)))) (q (q (q (w 0x16d42268d80907b 0x10945fd825f019e 0x260e06789a09233 0x1ebc58dc2cb0da1) (w 0x2cce37387f70e22 0x1b403480430301 0x7460e881b8972f 0x217c4328a4110c1)) (q (w 0x29043e34bfb90b6 0xb2c3e287cb0f82 0x44c56e8c2397f6 0x2ec46a14c339a3e) (w 0x29ea5d8c25d0a5e 0x3e74538c25d14e2 0x2cd43c94c9b9866 0x32ae3d488d70f22))) (q (q (w 0x1dbc41f8e4d10a9 0x337e43b8d7099ab 0x195c3b28ed119aa 0x2ace55984d499ab) (w 0x167c66a8d0f877e 0x2dd269fcd1f0226 0x232c42487c50596 0x326c0898d3f10be)) (q (w 0x31dc1f84b759866 0x4940c08dd107e6 0x167c68f8cab19aa 0x2062655c03b0066) (w 0x37441e584e90b8e 0x2b244868ad70442 0x21243e282cb166a 0x203c43888cb116e)))))) (q (q (q (q (q (w 0x32ac5ba4d3f90be 0x347c6198c9b1a7e 0x109c6944b758226 0x33545ba8b3304be) (w 0x326c089859f1a7e 0x2bf25bacd1f1866 0x3d9c5ba4afd87e6 0x308c41e4b758226)) (q (w 0x96c0678a729847 0x1f0c2b988149867 0x23ac46c88db0f7e 0x125c24688e51eea) (w 0x1dc439585ed0bd6 0x1dfc41e8c230e96 0x2ec240ac1130cae 0x3d9c53980af1766))) (q (q (w 0x20f6089881504ba 0x134c267803b1665 0x335426c84211232 0x167c0898d3f152e) (w 0x3d9c41e8b75102a 0x31445f248158226 0x2dec3728517166a 0x2744366877116ce)) (q (w 0x1ed46f283210cae 0x239c3df87ad0f6e 0x124c7b88f7511d6 0x20f440a8497091a) (w 0x29044b648158226 0x2eaa41ec6fb0dce 0x39e248cc9cf14de 0x1dbc10289650086)))) (q (q (q (w 0x136432b87651572 0x21dc48a4205952e 0x2df42de8577122b 0x22f446788c51236) (w 0xfdc76882051036 0x1d9416482c507ea 0x2b746e884990e96 0x81611482fb0cae)) (q (w 0x81224cc0c51231 0x44c5fd883d02de 0x1a22102c8150932 0x1f9444984d90246) (w 0x5bc55c876f152e 0x126410287111196 0x8160898bfb102a 0x38245848c5b0ef1))) (q (q (w 0x29ca41eca971c26 0x246606684751702 0x219443088530b76 0x202c4378b2c92cb) (w 0x2452520c4b3139f 0x80c52089159036 0x17ac16485990a6a 0x9d428a83f50bda)) (q (w 0x8a473d893f1252 0x1234242847d12ca 0x195c3a586cd0926 0x1b92520c77d0eaa) (w 0x1dcc403886d1612 0x15146ad85510afa 0x16742cd85331abe 0x11f44b24a6f8452))))) (q (q (q (q (w 0x146c5374965890a 0x124c2468a410a2e 0x1d544b286570e96 0x63a4b2c1130efa) (w 0x25946c388c71232 0x11f440a877d0eaa 0x35bc75a4205840a 0x14bc71d4919832a)) (q (w 0x33448c8bb10256 0x81412e8a710932 0x16f43714205902a 0xfdc18e81991236) (w 0x21dc45e88cf07ea 0x39346e88e7b1036 0x5bc41e491982de 0x22dc6c385ef0a96))) (q (q (w 0x246440788711196 0x2b7476882c9058a 0x195c3b2855d17f6 0x2cb22aec2050226) (w 0x2454190883b0fe2 0x16641fa85350406 0x17b416482c5127e 0x1d2c36689291cf6)) (q (w 0x8a4249848d0cae 0x1a2c0668910907b 0x44c2ae847d090a 0x21722aec205102a) (w 0x27444a589118ae6 0x216c4328de5059a 0xb3642888590fea 0x39343078cfb1089)))) (q (q (q (w 0x1d2c3b28ed119be 0x167c32b8e7b152e 0xa3408980dd059a 0x44c06e82cd02de) (w 0x2054102855d051a 0x183e0928bd8859b 0x8941108f550e05 0x22b42cf8b35069a)) (q (w 0x195432b86cd0642 0xa340b788490c4e 0x44c166885f1196 0x18f2166c55d040a) (w 0x2d9c26089990236 0x137c49689d10e12 0x20e442a85451bca 0x21643fa885b10ca))) (q (q (w 0x5bc41e491590a2 0x100c249848d122a 0x1a2c06684750842 0x1574166847d090a) (w 0x20f60898815040a 0x8041e481ad1e49 0x171c30b853f0ec6 0x1dc439585e70bd6)) (q (w 0x195c3bf850b0d9a 0x22dc249848d1536 0x224c26f88490642 0xddc41e885f1196) (w 0x11d423c84030842 0x11f4242868b019a 0x2054102855d059a 0x138437f42058226))))))) (q (q (q (q (q (q (w 0x15761df8ca2859b 0x214c43082cd10aa 0x179e01e8ab2859b 0x11bc4c483ff07e1) (w 0x20561df84d709aa 0x16f426e83f71db1 0x246c54b8dd1155a 0x214440a8855107b)) (q (w 0x2bc3c987f510b2 0x216442886071f46 0x1f5453a8854922b 0x245448cc1230256) (w 0x1ed424b87f701aa 0x96c6b54915815e 0x2e5a48ac85b122a 0x296c1f98ab503a2))) (q (q (w 0x216c3c98ad31ba2 0x24543fb87b5092e 0x1f54545885483a3 0x252e091812b122b) (w 0x3abc42a81290625 0x74412d8c3310a6 0x3bc20e8cf670f6a 0x25963ea81770086)) (q (w 0x1fdc48c8b1f059a 0xb3605780cd018a 0x21644288a8b12c9 0x179c18a49198fea) (w 0x1e4c3fb891910aa 0xb34538849910c2 0x21444a545e78f26 0x245248cc7f510b2)))) (q (q (q (w 0x24643fb8129023e 0xb3453888610bce 0x1fd442c88510f26 0x1f540bb8e24859b) (w 0x21542168a8b0892 0x24643fa885910a2 0xb7c74545e790c2 0xc540f78ee0922b)) (q (w 0x2ed40bb8b6a9297 0x10644a582df0056 0x218448c87930bce 0x33423a87f714e2) (w 0x11f424288530932 0x7bc60842cd859a 0x96c129825d0326 0x3cf224cc3150626))) (q (q (w 0x12640b487d5023e 0x81408981d1059a 0x1b44165878683a3 0x20f43e342cd8f3e) (w 0x1eec3db87ad0f7e 0x13645138cfa8933 0x246c54b874b0b72 0xb2c56a45e78cae)) (q (w 0x74410285e70f82 0x1eec54587c6907b 0x1efc3d687b70f56 0x223c54588b89233) (w 0x201c43688a90fc2 0x289e47f853a92cb 0x24fc395852707ea 0x1f1c32b877f0f86))))) (q (q (q (q (w 0x121458f87bf0452 0x2906249848d092e 0x4ac01c8d9d1231 0x246624b8a410246) (w 0x29061bf897506e9 0x24643d74a5b8832 0x347c47288e71866 0x3d9c0e8883d092e)) (q (w 0x7bc6db483d8226 0x2c7c473c3150626 0x29c44734919840a 0x644369831891cf) (w 0x96c4d146d3818a 0xc4a369c6d30626 0x96c0c84a6f84b6 0x1b4a545c3150626))) (q (q (w 0x2592369c83d1232 0x4ac5948a710bce 0x42c0e882050246 0x47c4b24ab38da6) (w 0x3d9453885e70dce 0x4a42f386e695ab 0x8143698ab315aa 0x3b4c49446d383a2)) (q (w 0x24540c14ab38352 0x38e248ac2df1e0a 0x24645454ad5819a 0x6e476986509233) (w 0x112431089150ae2 0x11d42168cc10a5a 0x29c44b28ee514e6 0x24091812b1652)))) (q (q (q (w 0x3b92310c10b0226 0x268c6198129023e 0x24643108ad514e2 0x814369847d090a) (w 0x7440b7883d03a2 0x1ce425d8a2c83a3 0x1df45648aad118e 0xc4c45f81e304ba)) (q (w 0x1b9225dc893062a 0x192c26e84db0a96 0x12ec0588ac915ae 0x22b4438880f1126) (w 0x136456444bb8596 0x12ec18a803d09aa 0x44c42f88eb0f8a 0x12e225dc1d1116e))) (q (q (w 0x3340c78b1f0aba 0x24089885f015e 0x74410284bb11ce 0x3340c744b99516) (w 0x29c40578a7511d6 0x4ac3f288931d86 0x29c476144bb8246 0x1c440468129023e)) (q (w 0x5bc0e884b90976 0x74608981d110be 0x3e8a25ccd0f10a9 0x1b4416587bf0f6e) (w 0x15764da8e7a8977 0x1e4c55b881510a9 0x1262310c0af1072 0x1b4425d82cb0b3e)))))) (q (q (q (q (q (w 0x211455b888e8933 0x3dc455b8cd68da7 0xb3224cc6d30932 0x20544a442cd902a) (w 0x3543108499059a 0x74410286070226 0x12e2166c0af0012 0x12e62428839156e)) (q (w 0x188624285e70da5 0x135420184d90e2d 0x18841df86d389ae 0x33434584850972) (w 0x81408980af059a 0xfdc79342cd83a2 0x148c28f864b0973 0x380a310c4970162))) (q (q (w 0x1c5e0bb80431dd6 0xfcc26c84e10faa 0x2b0a40ac5230a3e 0x3cd44dc807b0436) (w 0x1214246849311fe 0x1e4c31087b5102a 0x1dfc76f87130e56 0x215408c8ab70cae)) (q (w 0x21643fa885b1072 0x167c50a481590a2 0x12ee30384bb107b 0x100c49f87091da9) (w 0x11d408c8657125a 0x11f47b88d1f19ae 0x188225dc2290976 0x1b544af890307ea)))) (q (q (q (w 0x1f0444782cb1252 0x201c43688a911ca 0x2430384990976 0xb1429a8d488933) (w 0xfd446c88db0592 0x24fc395892919f6 0x1dfc73d86cd0e96 0x12ee2a282290cae)) (q (w 0x179e2f3848d0926 0x1e7c26c83f30e2d 0x3baa38bca971ba2 0x19c701802d1686) (w 0x1e7c0bb804311cf 0x1c5c3f0491587e6 0x1afa38bc2291682 0x245426089b50e12))) (q (q (w 0x24fa48ac8450a2a 0x245448cc2290cae 0x121434584750806 0x223c08c871708fa) (w 0x205424c85e7108a 0x8140e882cd0226 0x11d452d84788933 0x343c23e84850d16)) (q (w 0x13fc4da899e8e2f 0x1c5c24c481589b2 0x7441028113059a 0x2d0c77f8374859b) (w 0x10c47383ff07fa 0x3d9c0b487d50933 0xb340b781630f26 0x148a166c2050226))))) (q (q (q (q (w 0x30c2428ec70972 0x188432580010cc2 0x2adc32b8edf0e26 0x4f442e44b98232) (w 0x136426a813d8762 0x2164428851f1f46 0x1df439c86570e26 0x188606689a08a47)) (q (w 0x121424b868b0f6a 0x12e442a852308fa 0x21644288607051a 0x1fdc03888390fea) (w 0x2d0c0a845238226 0x1340a64717805a 0x3fc16a82df001a 0x5a43ea809f0e2e))) (q (q (w 0x58c7b38cb9018a 0x44c42d87f70a46 0x148e16681d1040a 0x12347d185bd1235) (w 0x33ec46c84bb0a6a 0x247c3a5872b07ee 0x151411486570efe 0x27c0bb80fe8977)) (q (w 0x201c14684b891b3 0x1c442288a910da 0x5dc3e048e7911e 0x1e7c49481510596) (w 0x195c73d86cd136a 0x8a440a84d30116 0x2394310868a902b 0x239c40a847d090a)))) (q (q (q (w 0x8142f386e70226 0xb3629182cd03a2 0xb322f3c09f0e2d 0x2172166c52302de) (w 0x3e8c1f983f1179e 0x151442c88511ba2 0x1612291c77f0e56 0x130428a85970ac2)) (q (w 0x124c2468545098a 0x21542108a148c43 0xddc201853b0c42 0x1ed4066847908ea) (w 0x11f424284970d16 0x1d2c384872b0a46 0x181c32b892d0efe 0x216c2a2885910a2))) (q (q (w 0x148e085803b0012 0x1fd442c88510971 0x4f463444b980e2 0x3e8c26c84b910aa) (w 0x21644288607152e 0x1a2a09ec77d0e72 0x12e623e848508ea 0x1fdc0468095027a)) (q (w 0x216c41c828d0a46 0x19c0168d16827b 0x247c5be83f30ae2 0x1aca291c6570e96) (w 0x16e429182270446 0xa3456b891b04f2 0x3742a287f510b2 0x1302291c85b0f26)))))))) (q (q (q (q (q (q (q (w 0x121428b868b1632 0x24b4384852308fa 0x21540b487d502c6 0x3d9c0b487d5024a) (w 0x148e09e810b0066 0x4c446c802b0549 0x3ce2152c08d1ece 0xa943c946218242)) (q (w 0x12e43108ad7055e 0x148c3fb808d012a 0x4f642d8545027a 0xfdc3718b5b1251) (w 0x1b3418e831b09b6 0x39ec54b8dd11dbe 0x42c44782a58cae 0x2114454886d100e))) (q (q (w 0x44c166813d0976 0x148e0e882050c0e 0x12ec29181250ab9 0x44c0e882cd027a) (w 0x223a291c2050c0e 0x14b46c8830b12d2 0x29cc50a81eb0476 0x11d4201852f116a)) (q (w 0x246434580cd0a2a 0x148c23e848511ca 0x42c30384bb108a 0x8140e882cd027a) (w 0xa92291c0090226 0x2114454886d100e 0x1572152c6070976 0x12e4152888f0242)))) (q (q (q (w 0x12ec373808d012a 0xb3409e810b0c0e 0x148c089820503a2 0x744166813d02de) (w 0x336a09ec113040a 0x9c403d831d1e12 0x22fc7aa8ae30612 0x19544568871101e)) (q (w 0xa9642481190c4e 0x2ada166c1770931 0x212442f8893054a 0xc7c7668f1e8933) (w 0x13fc65a84bb8fca 0x217c24c83bf09aa 0x74410288490226 0x2ab2291c13d116e))) (q (q (w 0x42c42f8893054a 0x49425d42a5916e 0x42c424885f054a 0x74409e81130a46) (w 0x22fc7aa8e7c854b 0x134c1d88427118e 0x12ee54b84d909aa 0x63c56a84230971)) (q (w 0x126425d848511d6 0x30a24cc7110226 0x14ec16585a108c2 0xe2c56b85ef16a6) (w 0x19841fd83690a96 0x18f4000875f0de6 0x1cac1e58aad0c92 0x374454b87650e02))))) (q (q (q (q (w 0x203c32b892d0efe 0x12e4085807110e2 0x1c4424c808d012a 0x814303828d054a) (w 0x22dc0e8811310be 0x4f442f816f027a 0x5dc0a640c38226 0x74679d8854827b)) (q (w 0x134a102c16f1e71 0x13fc34442a589fe 0x12660b7885a87f7 0x18f225cc16f0fed) (w 0xec465044bb80f6 0x15cc2938aa10ad6 0x1fa43d388c30086 0x23343be89b30e72))) (q (q (w 0x8a445d88d11762 0x15dc5c345239192 0x230c293856b1c86 0x8ec12e81e3119a) (w 0x24a4189831504ea 0x39ec36687390eaa 0x22c440b86570efa 0x148c303894b037a)) (q (w 0x21a2291c8c91176 0x24a418782af03c6 0x1c8412d86570d9a 0x148e46482290a46) (w 0x25e22aece4d11a1 0x1f2405882c71446 0x21d440b88ef059a 0xc7446482291162)))) (q (q (q (w 0x1e9c42688630636 0x189c34d892d0ca6 0x213478f87e91cf6 0x195c36689290452) (w 0xfec08988631192 0x23241148f1f0fd2 0x1574426811310c6 0x148c42688c91176)) (q (w 0xb36061811310c6 0x8742a48a051bd5 0x192451187450332 0x21d440b81191dbe) (w 0x1d2c72680711162 0xc74313869b0cae 0x8a44268e7b0636 0x39f21fdc11310c6))) (q (q (w 0xec446688c31e0e 0x225c27f8c69173e 0x39343f488d107f6 0x44c43182291e3e) (w 0x148c1668721109a 0x30c43188bb1192 0x152416742cd8226 0xfee03e8a34859f)) (q (w 0x167418e831b1be9 0x1932291c9d1069e 0x148c33c455d863a 0x2eea291c6730d9a) (w 0x1a3c26045a184be 0x18864968709152e 0x21d440b845d110d 0x2bc310445d9162)))))) (q (q (q (q (q (w 0x138422e8621955a 0x48c09587e9112e 0xb3408580c31192 0x2f426d86da88bb) (w 0x225c76f88ef1d8e 0x42c4588875102e 0x2134758892d0ca6 0x8ac1168f0a8cc3)) (q (w 0xc7c78f8ac1164a 0x198409287e9151e 0x42c443892d0ca6 0x42c3104661909a) (w 0x218c166845d0cc2 0x225c14688c90226 0xc6c70346218186 0x1afc1fb821d063a))) (q (q (w 0x19e432985230d32 0x2acc10e45238452 0x1af435c86990d9a 0x8a4539823b15c6) (w 0x3c1c29188ef015e 0x22ec4588875102e 0x137426d884d0216 0x117444b86211186)) (q (w 0x23240898863059a 0x2bc48e45238186 0xc7c5568b251582 0x44c431884d0fd2) (w 0x30c22e8523024a 0x93a22ec2cd0216 0x24c53945238636 0x30c22e8721011a)))) (q (q (q (w 0x30c431816f059a 0x137437240c38226 0x62c0c685ac859b 0x18862058e1c88bb) (w 0x216c430891710b9 0x1af63b7884e8cc3 0x285235fc38b0a7d 0x13c43ea46f39526)) (q (w 0x7e434e471790ca 0x1d16683871e8e43 0x3cca40ac0931aa9 0x33c6f04869881e) (w 0x24566b78d9e91cf 0x297248cca6b06e9 0x247600289c3085a 0x328a49fc12914dd))) (q (q (w 0x19424a4c0090256 0xf645b946518596 0x108c50f496586e6 0x2686114859892d3) (w 0x29b24d1c3bf1291 0x6c44a149b39b1a 0x273e2b989ce942b 0x28564188a15116d)) (q (w 0x1b4516c20d00ad 0xcd451f4a3580ce 0x18fe2b9863e94b7 0x20bc3e889d7103d) (w 0x220c52d888893af 0x2aa535c7d91102 0xa140564a8b8116 0x195a549c101020e))))) (q (q (q (q (w 0x290c41046578c4a 0x2ace0b387889487 0x2b2631281190981 0x24b256ec8ed0e0e) (w 0x2c664af892d8c4a 0x2c967c58dd90f79 0x227c594c16f10b9 0x2cce0b78854965b)) (q (w 0x2cd25a0c07b0d39 0x5943da4b358c4a 0x5ac3d541658faa 0x2a5e3128a9696b7) (w 0x2382590cb211491 0x23863128df1016a 0x222a4f5c62513d5 0x6bc14d4b339666))) (q (q (w 0x23c3c24b75857e 0x302469d881c8f0b 0x2bb63128aec903b 0x2d6a40ecf691039) (w 0x33944504b5b82ce 0x2e063128e4c96f7 0x215a5c3c383126d 0x16da5d5c2051bf2)) (q (w 0x2ec623a873b011e 0x25fe312897f02c1 0x2ece04f80c70201 0xd2a5ddc36f17c1) (w 0x18ec42f434b8452 0x253c69b4bcf8c6e 0x24c442f4be184c6 0x2fee62383509263)))) (q (q (q (w 0x1de2611c23119c5 0x2d6c0b247798c4a 0x1b3e3678dee82cb 0x2d6e3cf81b10f1d) (w 0x326e021804d03e5 0x328641c816f1081 0x28fa651cb7b114d 0xaec53c46cf8d9e)) (q (w 0x32ae10f8dec94f3 0x335645b81b11061 0x336e7a98e99114d 0x1b1266fc16d0f65) (w 0x18943bf4ce384fa 0x2c3e3128b0e8eff 0x33963f281731141 0x20a2683c16f1149))) (q (q (w 0x30c469e4d0f82de 0x2a741884d3f99da 0x2a663128a98953b 0x3e5a6a4c1d51791) (w 0x3bbc58f4d4f9af6 0x28631280a09aab 0x11820b0c62502c1 0x189428f44618c4a)) (q (w 0x130e31284c28a3f 0x12fa260c6250981 0x189429044bf8c4a 0x1476312851c8a43) (w 0x119a232c62508c9 0x189423144678c4a 0x131631284c488c7 0x2a524cfc625133d))))))) (q (q (q (q (q (q (w 0x18944a94a958c4a 0x24be312892e92a7 0x2432562c6251589 0x1894313490d8c4a) (w 0x1df6312877c8c4f 0x2b0a37ac6250de9 0x18945564ac38c4a 0x2f763128bdc955b)) (q (w 0x32ea489c6251225 0x18946224cbb8c4a 0x30ee3128c3a988b 0x245a3a8c6250ea1) (w 0x18945d449178c4a 0x25c631289709753 0x27da68dc6251a35 0x189448d49f78c4a))) (q (q (w 0x2efe3128bbe9237 0x1dca55dc6251575 0x189456047738c4a 0x357e3128de89583) (w 0x37926b2c6251ba1 0x18947184d678c4a 0x28c63128a309adf 0x396257fc62515fd)) (q (w 0x18945a44d718c4a 0x35fe3128e7c9693 0x3b1a647c625191d 0x189476f4d878c4a) (w 0x30a63128c289b1b 0x3aba6ccc6251d9d 0x18947874da98c4a 0x36de3128e7a9b67)))) (q (q (q (w 0x3e8a6e8c6251c8d 0x18940204dd98c4a 0x2b4e3128ad28083 0x272a259c6250965) (w 0x189414f49cb8c4a 0x32de3128cb6853f 0x2ae256bc62515ad 0x18943354ab98c4a)) (q (w 0x44e31281128cd7 0x1982061c6250185 0x189460946618c4a 0x247e312891e9827) (w 0x1b4a55bc625156d 0x18945c246d38c4a 0x2e1631b88c68c4b 0x11926f2c92302c1))) (q (q (w 0xcac3424de98e02 0x219442e87d51072 0x19d44d384c09bd7 0x5844768dd29bdb) (w 0xd5c1738ba69ba7 0x37d60d485569be3 0x1b926fcc043029d 0x17fa703c48f092a)) (q (w 0x166a691c2d71a46 0x1c4c3a5852107a2 0x34462043d187ea 0x38661418cf49883) (w 0x35270ecc970abd 0x55a712c0030012 0xdd407883e707c6 0x20436d4e2b895a))))) (q (q (q (q (w 0x70410e4081886a 0x10fc03a86da9c5f 0x7ac5d088d4887f 0x15560e4855491ab) (w 0x582713ce2f1c4d 0x1d605880e100ea 0x180c1cf8ae70555 0x38c625282e308f2)) (q (w 0x1214496895f0a39 0x71c6474e398c66 0x24140f5853f05a2 0x10cc21b8aab06f6) (w 0x1be420a836b06d2 0x190400086b70dd2 0xa6c122823d0c92 0x130c45c81b1053a))) (q (q (w 0x1c2435787650e5a 0x189c32b86f508b2 0x20cc4c28a99125a 0x218440988730082) (w 0xda631b810b015e 0x55a1b5c0e917d9 0xdac463836909b2 0x212c44a88610f8e)) (q (w 0xc0218123024a 0xb9465e43698f4a 0x8bc1188109130b 0x19c0328157172a) (w 0xb945f64e4186d6 0x1f9c0268231197a 0x261617589849c8f 0x39040268e4706aa)))) (q (q (q (w 0x2341b486fb0022 0x1f9c3d287c710c2 0x26145f687e686d3 0x532720c7e7009a) (w 0xdae3f38e4106d6 0x39060a78b950211 0x1f1c3d2836906d5 0x21840b1816d02d2)) (q (w 0x2ac465e436982de 0x34ec65e436b814a 0xdac4c280ff0056 0x2e54037436b930a) (w 0x3da41b54ab18202 0x391e78b8cbc86d7 0x5a43d2836b0fcd 0xda40b7886102c6))) (q (q (w 0xda40b687c686d3 0xdae02f815686d3 0x189a1b4c3691145 0x195c3b84e4d9246) (w 0x1b3272fc6171cb3 0x3f40374e6b8cae 0x2aa07ec04f029e 0x54c227828101f2)) (q (w 0xc54189803502aa 0x2b0a07cc1230012 0x18d43124e7983d6 0x39ee0ff864c8c4b) (w 0xfc273ecc1710a9 0x102c54c4a7d94fa 0x91c0878aae9d0b 0x3a663808a809d17)))))) (q (q (q (q (q (w 0x131274ec40b0989 0x18e442b47078e0e 0x2e9a5e7cbcf1142 0x13dc30e4cd199a2) (w 0x173c3c64ea98bb2 0x7cc01e89488f1b 0x80c0fe83089293 0x290e6238a429d57)) (q (w 0x7c2623c2470539 0x195c5b849499292 0x6c4293883296e3 0x1302756c53f0a76) (w 0x374c41f4eaf8816 0x39ac1a649cb9396 0x3ac624389129ba7 0x1dfa75bc5f715a1))) (q (q (w 0x1a9275cc5a90eae 0x582352c0b502d6 0x2382761c1671cba 0x195c3a548e182d6) (w 0x14ea765c59d1d8f 0x2dc2314ecd86f2 0x274449e448b8916 0x2a3a49ec6f516e2)) (q (w 0x5ac4944ecf82d6 0x3b5638084669da7 0x184a76cc6af0c4d 0x2f3c4964e599cb2) (w 0x3b862dc8ba89dbf 0x1df2772c22916e1 0x6342b74c899912 0x4445df4eef8312)))) (q (q (q (w 0x3bfe010806c9de3 0x386e4ad8e231c35 0xb943dc816d10f5 0xd6a782c16306b2) (w 0x31bc78287fb0462 0x845dc4f0582c6 0x1e5c7828e369773 0x2e9c1078aea9c6f)) (q (w 0x222417387fb1e7e 0x1e4318862b110e 0x2cf403c4f0583aa 0x3244ae4b3d8d16) (w 0x137c28f495d804e 0x87c5c88c5e9e13 0x55c696806d009e 0x3c241f984d91112))) (q (q (w 0x11f443d87810a3e 0x68409388790212 0x1c4c3668e23004e 0x42c05781610ce6) (w 0x2a9c4298bcf1c6e 0x166c4414c5f967a 0x194033821f07e6 0x388c01385710f2e)) (q (w 0x34b60a18aa7179e 0x14841d883f31b59 0x187c44484df1552 0x388c09388791a5a) (w 0x19e44e88675134e 0x2bc0b086730e26 0x2a9c5e78e370216 0xec47534679828a))))) (q (q (q (q (w 0x222426f8aa90a42 0x19d44d38e370c3e 0x3082696c6730e26 0x19e41ba8d2d07be) (w 0x29c0a1814510f6 0x21e45538bcf18be 0x5847118019024e 0x38dc0858b3d015e)) (q (w 0x19e41758ede8cf3 0x38dc05781610ca6 0x3c2443d46798216 0x1c4c5e78e3708fa) (w 0x14845848e329843 0xd34443848d0926 0xbc478484df1552 0x3084083887b055e))) (q (q (w 0x19cc4d386cd0e26 0x219c3fc887d0cea 0x49c43c810b1c6e 0x2cf47118027037a) (w 0x317e4298bcf0cf2 0xd34628833313dd 0x38dc43387f910fa 0xbc44438e6b0176)) (q (w 0x5840de8825055e 0x185a696ce370216 0x664199834f0402 0x1b5c4c7864918a6) (w 0x3c2426f871f0e2a 0x34b4083847d10f6 0x214c62f81610176 0x219c3fc887d179e)))) (q (q (q (w 0x6f4412810b1c6e 0x21e433c8e23004e 0x12aa62fcb3d024e 0xe761ce8b431c8a) (w 0x1941ce81430201 0x388c013801d0f2e 0xbc40e781d5167a 0x3d7c62f88890cf2)) (q (w 0x19c1d18c0e873b 0x50c0a2861f0f2e 0xe7407f8107014e 0x19e47af8c5f1112) (w 0xe7659e8e23004e 0x2940a18f2d0ff5 0x17e414382f48cf3 0x162446e806e85eb))) (q (q (w 0x2940a187fb041e 0x221c4c3876691bb 0x38ac0b084a90cee 0xbd446e80ff015e) (w 0x42c71b85b9089a 0x23c23b3c47d179e 0x2e4438f821f130e 0x51c281851f00de)) (q (w 0x1d9c30e84d9172a 0x21ec71180211c6e 0x1be23e8853179e 0x10540df85a5052d) (w 0xabc37c864506a2 0x472e84370666 0x314c30b867901fe 0x263c05780bb0c22))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c38a81610dae 0x3c244b386730266 0x1bc44484df1842 0x219c3fc887d08fa) (w 0x49c43c810b1c6e 0x388c010839d104a 0x214c5e7887b167a 0x19e4080406f8ae2)) (q (w 0x42c71b8161015e 0xd4410f8efe8b4b 0xf143728b09056e 0x148421983f30722) (w 0x130c26086171e12 0x8433c461189be 0x55c1438e348ecf 0x136430e87670212))) (q (q (w 0x87c77f83f30a42 0x1d9e5e780211c6e 0xd4415786790211 0x1c4c30888890ece) (w 0x19cc4d3898f0d9a 0x15c403785a50cea 0x38dc43387f910fa 0x209409388790216)) (q (w 0x2cf47118021073a 0x1be4298bcf10f6 0x16960578ee70a19 0x1b544af8ee70a41) (w 0x169408382af06a2 0x51430f888909be 0x21e40858e370286 0x16967118021024e)))) (q (q (q (w 0x2bc1a888df02c1 0x16940848101055e 0x388c010810b1c6e 0x22244af8f088b4b) (w 0xbd41a8861b0daa 0x214c5e78e37055e 0x51c30f42f588fa 0xfcc61080671112)) (q (w 0x2bc0b087810ce6 0x49c43c810b1c6e 0x21ec59e8e230042 0x51e23e806f179e) (w 0x184672e82b70c89 0xcbc0b086d706a2 0x3c244cf86730e3e 0x7dc44484df1842))) (q (q (w 0x2940a287fb0c3e 0x11f417a814701fe 0x219c3fc887d0b4a 0x49c43c810b1c6e) (w 0x388c010839d104a 0x214c5e7887b167a 0x1be4298e4f00de 0x1bc7b48d3b0ff5)) (q (w 0x5160bb806f873a 0x53a0a3c3af1d3d 0x261c60942f5813e 0x19c0278b91110e) (w 0x5dc71b890107e6 0x214c5e7802b10f6 0x3b744c3439d9ebe 0xe7438f86d71252))))) (q (q (q (q (w 0x214c01581771c6e 0x180c4c3439d9ebe 0x16964298e371252 0x24041f9814700cd) (w 0x642d286d512be 0x41c053809f01b6 0x7540ec839d0212 0xac43d81771c6e)) (q (w 0x16920a3cf5f179e 0x24a42ce82af0a86 0x214c5e78e370452 0x1c644e8871f0dae) (w 0x3d7c42983f31206 0xdd40538150873b 0x13c1ce8b950746 0x5dc0a3806d00ca))) (q (q (w 0x220c0a2802b10f6 0xa641388c00828f 0x1484286871f0d5e 0xd340ff815109b2) (w 0x192c166439d86a2 0xa64290807f023a 0x19cc099895f02c2 0xfcc1ce86cd0daa)) (q (w 0x221c0368493091a 0xabc17881d5015e 0x1fe443e81090202 0xbec4128e3710ce) (w 0x6f443d8177026e 0x3d7c4298bcf0056 0x51c23e814500f2 0x51605389208267)))) (q (q (q (w 0x641d742cd8266 0x13c083819b06ea 0x19c0ea81d90086 0x29c04f82cd00da) (w 0x5dc0a3847d0266 0x3b8c4ad41338056 0x1e4026814d013e 0x1b20a3c17700de)) (q (w 0x11f45ca851f0e8a 0x10c70d42cd89b2 0x1bc3fd80a5029a 0x51c03c813302ee) (w 0x1344f487fa828f 0x4cc0bb806f029a 0x261c16642f180f2 0xbc469b8aa710a6))) (q (q (w 0x1fec69c88870c66 0x5440a683e5009a 0x1bc099887b1c6e 0x1be0a3802102ee) (w 0x1fec026892100cd 0x4cc03780a7014a 0x1be0a3802102ee 0x4ce0d181a50465)) (q (w 0x1bd20a3c2e706ad 0x18ac72c42cd8e7a 0x86414d42f18ae6 0x169611486a4873b) (w 0x299a33cc1111559 0x1842352c69b0d5e 0x2ab45b88331065a 0x266a308c2291b6e)))))) (q (q (q (q (q (w 0x38dc5b847199722 0x27c23a2c2290c6e 0x22046478611021a 0x38dc43387f910fa) (w 0xadc15881b10452 0x1ee403787d90e8a 0x20940d888530b4a 0x2ab2037c7970c6e)) (q (w 0x169671b80bb021a 0xa7411d8d7d191d 0x19240cc82231db2 0x21f415982bd0b4a) (w 0x1f640d888670ff2 0xd640be87b902f6 0xd5c65583148b4b 0xa6c08586ab0d32))) (q (q (w 0x5f46e585a512fe 0x18dc3cb806f06b2 0x20940d88e3700f2 0xa0c7a5406f90f6) (w 0x123c6ca8e0a8b4b 0x25c13346118722 0x1be037887e8d57 0x38dc3a2c6391dc9)) (q (w 0x31ba3b3c06f055e 0x237e4ac88dd82fa 0x1fec556810b13d1 0xd6c63782311e0a) (w 0x214c46f8dcb1c6e 0x1fee03c806f0ece 0x21ec3ec86370cf1 0x237c6e587fb02f6)))) (q (q (q (w 0x214c0378e3700f2 0x28cc66846798ece 0x19e633c87968ff7 0x147a46fc8df0f2d) (w 0x136468f887b135a 0x25d4666861f15d6 0x1ab4085895f062a 0x237c6e5829b12fe)) (q (w 0x209471b887f0362 0x1d9c429806f055e 0x237e33c887900f2 0x19e443c89d91291) (w 0x1e403788df19a2 0x2bb43088a968cf3 0x1f6443d8637155a 0x371430f8f6909b2))) (q (q (w 0x19e417682e7179a 0x21f43dc8dcb0f2e 0x334471b88670ff2 0x1d9c429806f11be) (w 0x1fec4ac461180f2 0x237c30882ef05ca 0x1e43b3885300de 0x83c5758cd080f3)) (q (w 0xb9471e4611840e 0x1d9e0be87968cf3 0x19e43b38c6f0f2d 0x394c412467980de) (w 0x372c76c829a8ecf 0xabc41286790ece 0x1e4444862b00de 0x19e477288528cf3))))) (q (q (q (q (w 0xabc03c88890c56 0x191a037ce3700de 0x9c4323407980f6 0x1d9e0d28ba68cf3) (w 0x29aa3dcc2b304a1 0x1f663ec888909e2 0x155a2a9c1c70aa5 0xb0448647f9851e)) (q (w 0x2096395877e8ff7 0x18742da8cc719dd 0x25421448798626 0x14f2444c4450992) (w 0x1bc4414825904a 0x1f421986da80df 0x24b43848d8d1876 0x2a5c1c8810f155a))) (q (q (w 0xf141da46db95da 0xc240f489ee878b 0x1b920f4c77d0d76 0x3cfa46fc47f0906) (w 0x23c61ad835903aa 0x305a4a4c6bb0ef9 0x261e2438901131a 0x263631684f115d9)) (q (w 0x27ba4cfcde91259 0x3840e281ff04f6 0x716071835100ea 0x2aea13dc3211cbd) (w 0x149c45b49a78b76 0x20360b3880c9467 0x299e08f81230e21 0x1c420e2c1c50699)))) (q (q (q (w 0x1df2067c0cf01a2 0xb342b74a6b979e 0x2a0476b8464859b 0x213415d8838967b) (w 0x6740cd82329803 0x224c08c8848981f 0x30ee7b388569843 0x2b0a566cacd0c4d)) (q (w 0x8a410e4c5f848e 0x331e315892c9957 0x105a200c3a30801 0x105e23284670866) (w 0x9ec309843d0b91 0x334632b87710642 0x212c46081eb191d 0xc1c18d864499df))) (q (q (w 0x3a32696c15f1cba 0x34b4556892f1c96 0x2f3c313865512c6 0xbf41a64d2d8682) (w 0x2f3c0df81c3052e 0xf545b04d378682 0x32045c5826687ab 0x2ada5b0c3150626)) (q (w 0xa1c65e4d7d816a 0x32f61ad835903aa 0x33f26f4c0290209 0x32456a4cfd82ee) (w 0x382e4ac8aa695ab 0x386e1ac827f11e1 0x3fc08183ab14a1 0x388e08f814c94a3))))))) (q (q (q (q (q (q (w 0xdaa715c90902c1 0x248422a806380c6 0x135450084d686d7 0x38ce23589b29403) (w 0x157c1b883a91b5d 0x36be129825d186a 0x118a71ac5271d71 0x1043cd47598eb2)) (q (w 0x2fbc6cd89dc9c7b 0x96c12e835716c2 0x5b43e049dd84a6 0x366c1ae4b61913a) (w 0x30ee0b58c3a9c9f 0x393c729cf670f7a 0xc52727c163164a 0x270444e4e5983e6))) (q (q (w 0x397e74b8e9a9383 0x10ac735c4430bfd 0x336c5564d859b0a 0x134c0858e4f015e) (w 0x97412d82531b0a 0x33e406480d11cbe 0x1b44f04e8d8542 0x132c1f5851f1902)) (q (w 0x42c26984d709b2 0x10ac4968aad12be 0x30b40c08bcf1d52 0x9747278e8d13ba) (w 0x32415080af04b6 0x278667c801101a2 0x260454b8d4708c5 0x8a45244d478efe)))) (q (q (q (w 0x397c6c284d29d1b 0x94c12d8aad0216 0x34412e82a1015e 0x3243de8c3b179e) (w 0x24a26c2c9e119f2 0x22847218db704ea 0x36543ab87611382 0x195c556877f0d9a)) (q (w 0x36143038c2d0fba 0x17945e78c3b10ae 0x200443580af0476 0x97445180c90f7a) (w 0x277467c80d113c2 0x277667c80c90542 0x21543da898710a5 0x150c2ce822910c2))) (q (q (w 0x2f3c4808d3103a6 0x12b430f8a64930f 0xdbc1b983d707b2 0x261c1f983f10782) (w 0x24b44af86f513a2 0x27740648e4f179e 0xa8467c80d10032 0x16b24c3c25d015e)) (q (w 0x102c3bf87571382 0x261c451887b1116 0x9744ee80d10476 0x10243dccf9179e) (w 0xd5c6cd879b1ec2 0xd5a43dc2a110f6 0x2c8c6d749878542 0x261c15089dd84ba))))) (q (q (q (q (w 0x1a410481f2930f 0x2c8e73e885293c3 0xf6430f4d3190c2 0x2e3c5c880d49b0b) (w 0x225465888909c9f 0x1f9c65887e29cbf 0x223a658ce5f0222 0x1d5465887e10222)) (q (w 0x32c65e78a6b155a 0x215c4508ca31341 0x102c72f49a1979e 0x111c2164e5f8b56) (w 0x3ac7478b429cfb 0x3a3e0a681531f22 0x84a07cc50301f1 0x8a44324e9783de))) (q (q (w 0xd418a4e9f9196 0x302c73e85fe9d4f 0x32e40918df89daf 0x32e276cc1631756) (w 0x231a76ec16300ca 0x14ec10c85270b3a 0x174c4474ee38a7e 0x1cac4d08f2b1dc6)) (q (w 0xddc32b877f0e96 0x77c0ec8edc8ba7 0x201401a825d186a 0x94c150887b03de) (w 0x3b8c7478baa9dc7 0xc340f78035100a 0xd6443d825304b6 0x2eaa186c2a102c6)))) (q (q (q (w 0xd6418683150246 0xc360b182a110f6 0x3c45dd855f0c05 0x19f4095817f0c3e) (w 0xd5c4a58f3f16de 0x3e40bf4b6f86b2 0x76459b80451c9e 0xd5c0018b6f0342)) (q (w 0x261c1ab8d9b06b2 0xa8443d825304b6 0xe7c53e894a808b 0x32c207ccdab0ab2) (w 0x180c07c89891686 0x32c207cc5ff0b72 0xd401e815509aa 0x2f3c556810b062a))) (q (q (w 0xc0958c3e873f 0x2bc055839e930f 0x48c7538152966f 0xe7c65880e516df) (w 0x176407c8987166e 0x2bc11d85ff0b72 0x94c1508045061a 0x3e612d887b04ba)) (q (w 0x33ca1cfc46d070d 0xeec1cf83f107be 0xc07c8e4f06de 0x135207cc25b10f6) (w 0x268c0398af31c66 0x2e5a039c0030256 0xe7e0018e4f07fa 0xfcc2e985211341)))))) (q (q (q (q (q (w 0x3341cf8471172e 0x3b7c4af8c350a86 0x3b5c5e786570e96 0x4240bb8cb0873f) (w 0x17fc53285b908aa 0x2bc1cf80d501ea 0x2f2c3d140f58006 0x1cc07a88d70f52)) (q (w 0x15640ef86570e96 0x96c11d8daf03b2 0x150c5e7830d10f6 0x11412982a1186a) (w 0x395a022c0f904ba 0x1f143e187cb0452 0x2014170805c80e7 0x176022825304ba))) (q (q (w 0x582050c6330141 0x352469540f5815e 0x2b0207cc357039a 0xc3605782a90476) (w 0x165c74f82291221 0x361a1cfcbcf0b3a 0xe4c2aa459d89be 0x174e52982aa8aab)) (q (w 0x21043ee810f1559 0x1045f7816302f6 0x30c243dc113015e 0x21ec71e49118b9e) (w 0x734117880490f7 0x21ec15482ab06ae 0xaac70c811305ba 0x44c16e887b0552)))) (q (q (q (w 0x2a243dc0410f36 0x3094145844f010a 0x8bc6c140858bb6 0x5f404283570462) (w 0x5c66d8bed17de 0x21ec16e8d190552 0x336c16e8ba2810b 0x3eac402887b135a)) (q (w 0x339c43d89ad010a 0x21643d89ad05ba 0x3e616c81a301f1 0x3e607c8cdb10f5) (w 0xb663d186310f4d 0x3e6042887b01f2 0xb6604282d910f5 0x30dc6978bc91715))) (q (q (w 0x3e4042887b19b6 0x34ba042c2d905ba 0x345408940f99f32 0xc361868aac85b3) (w 0x8ec2dc89c11d71 0x35dc1a98c311146 0x44c02082dd1716 0x23e453e4041810a)) (q (w 0x327c1078ceb0c3e 0x11415589e5039a 0x2145c582dd06a6 0xf3a020c041135a) (w 0xb6416e8b8b13ba 0xaaa020c0850082 0x26744874045808a 0x6c00c8a7a810b))))) (q (q (q (q (w 0x36745ac81908227 0x145ac8a708323 0x1e242438c4485b3 0x1e6c3c987870f52) (w 0x248416ec8d70f2e 0xb721a9c4cd07e2 0xfc448a892105c6 0x222409384cd0c3e)) (q (w 0x9745488b071c76 0x140c77642dd8226 0xbe46a189370c3e 0xb7462084210bf2) (w 0xb640898d9d179a 0x2a4415681cf163e 0x97415485b3050e 0x14bc0208a71039f))) (q (q (w 0x3441a98eec85bb 0x2a4412e8b070226 0x297c0f941138a5e 0x14bc0938e3a86a7) (w 0x32416c825d0226 0x243c1058aeb01a2 0x6446cf80c906a6 0xb7458f8d551b3a)) (q (w 0x220a089c04104ba 0x248c49487c5151e 0x188442a41918dae 0x217442d885310c2) (w 0x22fc76987c285b3 0x49c44542dd8c42 0x38141b482dd02ca 0x1d5c0c8816f1c6e)))) (q (q (q (w 0x2f3c313877f0dae 0x100c26b41918216 0x35fc44985ad0762 0x22fc45b86210a4e) (w 0x1dfc5b887570452 0xb760f1823b179e 0xb741a9cee5118d 0x3b9444142dd979e)) (q (w 0x59216ecbcf05ba 0x82416e81631f22 0x8ec0d28191062a 0x78c1d88d7e8323) (w 0x2a3a16ec31509ae 0xb74085812702ca 0x1d5c16c85ad0806 0x149c313877f1246))) (q (q (w 0x216c3da885310c2 0xabc171819110ba 0x96c11d8041179e 0x38d443041658226) (w 0x6465e7885d10b6 0x96e1718b911bd1 0x2f5a16cc5591d6d 0x121448242dd89f6)) (q (w 0x33343b3858c879f 0x21ee49f86fa8ab3 0x240247cc4850a3d 0x1141534915890a) (w 0x261e4c38eb4808b 0x27761b884191915 0x1124f2c4fb19b1 0x602532c1b505c2)))))))) (q (q (q (q (q (q (w 0x29c603580690042 0x16c253dc2a51755 0x37461d4b378b9e 0x2e5e3168cb69717) (w 0x2e725e4c0051865 0x18e46f74b9d8c5e 0x2f2e3168f088c73 0x25925f7c6330185)) (q (w 0xdbc5c3496587c6 0xf4631b83d0970f 0x30a367c62b0d9d 0x25c23a4c33979e) (w 0x154e2998552986b 0x12ca61bc16d1b51 0x18b455c44b38c56 0x247e318891e8c57))) (q (q (w 0x3f2040c3630101 0x116459e40fd82ee 0x21a61b188689573 0x235259ec63b1825) (w 0x18ec4f541fd83fa 0x18d631a8a788c77 0xd3e1a08bcf069d 0x2b4a46ac5e517dd)) (q (w 0x2f3c33049eb8c62 0x29e60478c348cc3 0x9ea314c629134d 0xb5c5d1427b8c5e) (w 0x96e064825a8c5f 0x14424d3c0cd1c61 0x12946c94511979e 0xbac172800695a7)))) (q (q (q (w 0x2fbe1c083749747 0x282609c3d90781 0x4fc0564c35890a 0x34ec0bc88f0815b) (w 0x26764ec899c827f 0x1123bbc3290eed 0x348467a4c3b8352 0x3e044c689cc987f)) (q (w 0x27044124c459226 0x26ba412c89d1146 0x26be64487551cbe 0x327e7648d730f79) (w 0x32c63dd80b5104d 0xb0465bc0b5125d 0x336641487bd114a 0x4d4098803302ad))) (q (q (w 0x40c0be802e8263 0x29dc7b34ce7820a 0x35f44204cf382c6 0x345644588290f7a) (w 0x346621282610b6d 0xa6c6a4c26f04a1 0x137c2594d55853a 0x58c0a98baa9ae7)) (q (w 0x22944718c3c9aef 0x218a61ec9ad1142 0x300440f4d839a0e 0x217c15d88c89803) (w 0x138436d4d9b9062 0x36760ed801c8db7 0x36a631984970ff5 0x225c6d7c2bb1739))))) (q (q (q (q (w 0x236606388d89bdf 0x213a5d9c8fb1765 0x26c64d887d3066a 0x154a098c13102a1) (w 0xb1c1a845539032 0x1b8c372819917ca 0x329426b4e058936 0x34ec6924ca589aa)) (q (w 0x1cba718cb251c33 0x9d419c472f8db2 0x183e1df860e8673 0x16541f883770a7d) (w 0x38ce1f989250362 0x119e14e897d08cd 0x2e6a4bec0c11059 0x1040374e359722))) (q (q (w 0x129423a468b8d16 0xa405681069c7b 0x2b612d80c905c6 0x1a2a393c72716f9) (w 0x393e23e84851b26 0x12ca711c09f1c45 0x2bc4974e578b72 0x20bc50688c29cbf)) (q (w 0xa140804a0d90ba 0x4643e94e8f820e 0x371e6e3883f0222 0x7726f6cded02c1) (w 0x7ac61441dd8b9e 0x3ae60208a769d6f 0x353a769cef9104d 0x177c30e4ee383ba)))) (q (q (q (w 0x18e46cd4ee786e2 0x22da77ccbcf069a 0x231c44988bf0c42 0x8a42cd4eff9106) (w 0x83403382369e0b 0x3c2e0b78d989e13 0xb2c3e880410fa9 0x23c23d5c7ab0582)) (q (w 0x3c3e189831504b2 0xadc62a8e650c89 0x2fc6f94e658562 0x7240e0853c9be7) (w 0x106c24f84749e27 0x140628085d49e2f 0x21122eac62d1575 0x20ba78dc8470a4e))) (q (q (w 0x357c3f34ce999d2 0x189c49187a51ed2 0x2e1441987c71096 0x5045954d5f8ece) (w 0x25c4a783150992 0x173c59b89a5088a 0x27641ad8d5f182a 0x6840d2852f05e6)) (q (w 0x141a6afc20f0416 0x18742d884450992 0x3c9e24289129e3f 0x10fa796c1eb1249) (w 0x15147a14f33872a 0x173c38c8e9a9e6b 0x77e0ef8e948e33 0x3ac270ac2e31c29)))))) (q (q (q (q (q (w 0xfc25c5cbcf1716 0x27ee1f9858f13f6 0x2f142fe836b00cd 0x2eac26c82e3009a) (w 0x240428e87b502c6 0x215c0208bcf1716 0x4c42986570e26 0x15144318b45198a)) (q (w 0x27ec0da8543002e 0x6c39681a91a96 0x149c5e786f50e7a 0x10442e885f10c2) (w 0x116c77085fa8037 0x1514431801b08fa 0x6a46a589170a86 0x2174293885f10a6))) (q (q (w 0x2f3c37a872d10c2 0x121c42b401b8082 0x10430182e30f6a 0x1d842e6436b88fa) (w 0x7dc1d8864d1542 0x29fc1ff8cc507e2 0x16e4139843b14da 0xddc22d8ba90b5a)) (q (w 0x150c6a5853b035a 0x21642f28d2306d6 0x2174293885f0fea 0x1cf4396886110b6) (w 0x2f3c3be87550dea 0x215a1b5c47d0082 0x1041b58863090a 0x215c64f851e86d7)))) (q (q (q (w 0x34c430e84d909fe 0xaac43280af0192 0x241415785b90b76 0x1c4c42f885b13d6) (w 0x2f3c43086570eca 0x104729445b8082 0x34c40858d4693f7 0x1ed44fd80b7151e)) (q (w 0x24b4380865310a6 0x385442b8041179e 0x6c1b5845b10c6 0x2f3c42d892d0e02) (w 0x6e02088530fee 0x218a05bc04110ad 0xf0472784d9182a 0xf6c432890115da))) (q (q (w 0x1a42b9859302c6 0xec410f856d00da 0x6a40098a53191e 0x20e442e81eb10be) (w 0x1bd439e86570e26 0x16e41e7436b979e 0x116e570861910c6 0x121c4318e150f69)) (q (w 0x1045e7851f11f2 0xf5c1e084ff040a 0x15cc432845b09b2 0x21741d8856d0ae2) (w 0x2f643ea42058082 0x39e442a810b021e 0x64156823b0a22 0x216c10283f11b5a))))) (q (q (q (q (w 0x20e442e81eb10be 0x1cf432b87650e26 0x1045e781130dea 0x816020811306d6) (w 0x42c394851110a9 0x2484583823b1cf2 0x14bc10283ff07d6 0x44c41c8bcf10ba)) (q (w 0x214c00d80b70082 0x1e4a00dc0410fee 0x6c3c940b78082 0x1a041da401b8082) (w 0x81629a83c90406 0x149c71383310fc1 0x704102856b0a62 0x189c34d8c8f030e))) (q (q (w 0xdae13a86f50e7a 0x103c4f88f130f3d 0x8ec2d485ad0a6e 0xdac0f185670622) (w 0x1df43aa86f50e5a 0xd843bc8b7104ea 0x301a1b5cab30f4a 0x78c4f88311081e)) (q (w 0x1cb42938d7f1e26 0x116e3be87550dea 0x1e5c3d287950f3e 0x25ec3bc8b7104ea) (w 0x49c3cb8ab306d6 0xdae37a873d096a 0xd94713845b0f49 0xb340fb87970a6a)))) (q (w 0xc540f181f30ada 0xa345b8877904ea 0x1cf477786270d36 0x32e40208bcf0dea) (w 0xa341b58ca50762 0x44c020801b179e 0xdae3d0801b147a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,80274013634694),(13,963870935370252352),(17,7674638261116055158919),(32,1581239),(34,1121499123901980838),(42,66498447125093785481150608),(46,9298280512273448853676),(48,71334740848004539675189385),(49,8117508742071639507089),(55,14362787926),(57,111230473248176552771330072),(58,86448526675474819022266387),(60,2312442300355490579888528234397719),(64,30226576958603994689978395),(66,106115422945458),(76,64383048328715367900954771),(77,122105677195626758332022818),(80,36574286124867380446691360),(81,8117409665079062012051),(86,338957130909516878603546831520893894803591),(89,4206317070398024597522),(91,12282101824),(97,1116993321895460961),(103,968374535333167216),(107,117659959230615),(108,13577312604388663763017),(122,157240296472602),(124,76473745406944700699934888),(126,4462667441652123926058495919726737),(137,16308986039),(142,27203266172774358056132626),(152,66498963696978244131782802),(153,12886384817),(158,5792971277609987088524),(159,106114348982425),(162,941338644052091025),(163,136902151151792),(165,4482947375374922190413203466494088),(176,157232310468630),(178,75263528319749061239791789),(194,80273610948643),(199,136353804058713),(200,1089976670725079090),(201,98416089710726),(202,124804368777350),(203,2329668603827925542803029412029136331589442111276283396130),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(211,194621209362531),(217,1324114369164148775),(219,12215189671),(220,11275657350),(221,12215181446),(226,29233222134318968871025431756740292259702865338390),(231,73450582334703984155213959),(232,8043645193034236928064),(233,963853890657984601),(238,1139547611231617193),(239,128102769434758),(244,174242352316368503129464844244816872292370),(246,1342130966965354539),(248,12483657899),(249,11544125578),(250,12483649674),(254,7383589410300383460056998363881504),(258,32946549336235423377457186),(283,12886352016),(284,995415928333795526),(294,11289668611578937106450),(295,11289920813158069854226),(296,4206154918270511505435),(298,1117012018358452376),(301,75263159447916880306798727),(305,837769598330101906),(306,1089973376620331187),(307,1089971177462849682),(308,1117010367815032890),(309,1089973376620322962),(317,563009333223759931),(335,10552519497144875614230),(338,1139531116342124698),(358,576519582752784426),(359,41208502038291017242015732735114838040),(361,1094495670428688586),(364,9187582058722657493170),(365,1414228696466415675),(366,1139543761330290893),(372,1121529912375025817),(376,563013732679901244),(378,66496823744058005826723980),(390,55617339787097661344317466),(412,1000293334364073784938147889181),(421,11806492730053185994808),(423,1441187618913386528),(425,8928800655104251723808),(435,179227241062471),(436,16241279009),(437,66196584672638240434552970),(438,14794739153262386675778),(445,179226167279687),(446,179227241021511),(461,118211527385238),(462,1396146674501820438),(463,13577938650917027774544),(474,181425459003467),(475,3911160149773751246920),(482,181425459044427),(487,113643491678320666228826199),(488,15200626076826045120544),(489,76170370280882236046180384),(490,923349534779777160),(508,30226687643574785622474818),(509,282280555275775397087943393303),(512,119311039037584),(514,30226503189645946920697890),(521,12470404365078758055954),(522,12470512451469814947858),(523,846853145309220564801958363154),(543,247616118186611489771324923925),(555,9335146994218279608473),(557,254552480437536584046449433149986518278196),(558,203417369329699),(560,1540279456911474758),(561,1540279456911474710),(562,1540279456911376406),(563,26297162157928486757777430),(569,7933045819780329840787),(571,968389381894357081),(581,1540297598853333017),(584,20106946762928426961919654196513439778),(588,105559962165281),(589,2434136767347830231678982132613144),(599,136354006220952),(600,511805950012342414503419243233543486767170),(601,563013732679901276),(604,7084207325725359611937),(605,1751936542353670167),(607,1558296054712647754),(608,1558296054712647706),(609,1558296054712582170),(610,1558295504352788506),(613,995407130629849244),(627,1414163272303001629),(633,2515266406971510306941989988876316),(640,139104530112669),(645,563013731606028348),(646,38689205310393581574504470),(647,856757874586225719177231654945),(649,3247018808627060539418),(654,12987084341976316444752),(655,12987084341976316444704),(656,12987084341976316379168),(657,757653760826863226768471777298),(660,194620672491619),(661,194621209395299),(662,136355885244595),(663,227),(681,164715276911536210420766502787198669389858),(682,297137347494756763937762803746),(683,891425031574052344718489354278),(684,1090001415643291830),(686,1012665177679282912195445588002),(705,4237315833064222388369022851401518292576829506),(706,4103505916690493054526937070523963172245274690),(707,13429788193594314162220),(718,38690238350585758451458080),(720,1094498968963309715),(722,16980025523),(740,13724918087124272185396),(741,7627107077052457967525339045756980),(742,13724936103172250435636),(745,7674755362955254218887),(746,563013732344275036),(747,16980533429),(750,1135043461982863577),(755,626446022704158281875865084041),(770,1121523865061097589),(775,120409946300555),(776,76473745411448850015985837),(784,111829881547431942942285874),(786,9335043359741414219832),(787,3539072),(788,563016481593196636),(789,563003285641101341),(791,1139547607204798632),(794,1042418959786412277015595376678),(796,1441214007528095776),(797,37783396411922745173442592),(798,213859441066002),(799,616559428347343398083322413104),(800,216058464321554),(801,218257487577106),(802,14315123789751604543522),(803,2312442300355490579888528234397714),(804,222655534088210),(805,224854557343762),(806,15089887040847405711394),(807,3449143),(808,36574175493948579860709401),(809,3514655),(810,3547451),(811,3383424),(812,1067464173972308107),(815,14462634693044667080722),(816,1089976667638071334),(818,3449113),(819,3514649),(820,3547417),(821,188030850195478),(822,3416349),(823,153824247165813226898073070772647151149090),(824,9298276025712023183453),(825,3383583),(828,2312442301262406305528384630046738),(829,1121530462063755417),(830,130304007536784),(831,14499591230488700059682),(833,14794739135668052885538),(834,1414189110893436978),(835,3187043),(836,120960977158283),(837,14362820694),(839,118207567044691),(840,3186987),(842,2515308503280075520234416035397666),(843,2029367054480517152790),(844,3481903),(845,3547439),(846,282280554095039643588122443794),(847,19949416089176902293798930),(849,3350835),(850,130873119749151757940604950),(852,120960977617035),(853,1089987120515678387),(855,3547447),(857,2028399433919380983149711151349784),(860,3383611),(861,3416379),(862,76169189261416255499747360),(863,13208337187767570735142),(864,14020088512500852293692),(865,13651725658006848667698),(866,2515266397298923014271456770277404),(868,3350845),(869,80273610948709),(871,37783101309053562094321696),(872,36574175471422335386845216),(873,4442347877523953975019148354519062),(875,3547457),(876,3187015),(877,2596396046595079620666413895909405),(878,3252597),(879,14647165200672710262850),(880,3318099),(881,14942313105852063088706),(882,15052993570294320398402),(883,80273610948710),(885,224306144018503),(886,3187019),(889,8929174493463661691014),(890,3473536),(891,3187027),(893,1089951383434608754),(894,3383639),(895,2596433184796295188168745448374294),(896,3514711),(897,52174511276858908223245567086349860904),(898,3383643),(899,1292583126337929242),(900,3514715),(904,80273610948720),(907,9298023790046486437952),(908,76473745663670222505738424),(909,13023977838920633810992),(910,702641815480746012),(912,2312442299146564760276648040136722),(915,36574175493948582075613232),(916,986403230916870298),(917,3449191),(918,3481959),(919,2957639),(921,19940752691209069401735408180678557751),(923,2974017),(924,3416427),(925,8966135548799832473746),(926,3481963),(930,62126769504288),(932,80273610948714),(935,1135043455740772441),(936,563012083009781840),(938,3416435),(939,3449203),(940,35063091916325800731099158),(941,15906513073),(945,11806479192865622130736),(947,1089973926376087722),(948,1288077325875019802),(950,117657945587801),(951,563003285842886688),(953,563016481593065532),(954,576509136654090295),(955,114852675792886373519155245),(956,576496490458251296),(957,2547999),(958,3408000),(959,3440768),(960,38689205292379183065022486),(961,563003285842821152),(962,102266997989527),(966,139104933011666),(981,702645112874147868),(983,684627416971264024),(988,282270278373169392027443617817),(999,1368201),(1004,114857250986259009885618241),(1015,819735405792378934),(1017,837749804301860922),(1019,864771402066083904),(1020,59822521210098784730594229708680224808),(1021,4722911482202137485337),(1023,981864992377716826),(1025,1094498968963571890),(1026,98968060395688),(1028,13960265803),(1030,11806492703664504242205),(1032,9003105606939157643476),(1034,133605830647955),(1036,2454431560583041301546289728946210),(1038,9298028294199628144764),(1042,1089941485547946022),(1054,6863013036624933077107),(1076,34760307054594133097775138),(1084,9335151513211137122482),(1085,73148092602863094747676786),(1092,121510397894811),(1129,1094495120471548102),(1130,100614307520609),(1131,12886081585),(1132,64986551913254707258335368),(1133,196819561537571),(1134,106114483167377),(1135,123314123386405015691821122),(1136,4722659249834464329753),(1137,136347026006112),(1138,136349643227225),(1139,8966104026351018393747),(1140,12416630951),(1141,136349643309145),(1142,1288079525166710806),(1143,708176663915671775896394014742),(1144,106114953076896),(1145,12550815771),(1146,3449209),(1147,102261024579611),(1148,106390195037559124419862560),(1149,119311441690777),(1150,307042983687456028022492430370),(1151,3689736170494453416007),(1152,12987084341976047943712),(1153,1585320401054597185),(1154,13872496542763753201752),(1155,119859250511899),(1156,2892063),(1157,3088695),(1158,576527280542253112),(1159,12550815916),(1160,139104933011633),(1161,576514084523606048),(1162,106390195037559124084260896),(1163,4722884455657577693222),(1164,986404880586965190),(1165,544999334170386520),(1166,1089990971020722311),(1167,544997684231667760),(1168,14228791441),(1169,3547423),(1170,1360143716006101034),(1171,12550619179),(1172,1441214007528063008),(1173,981870488190722141),(1174,3506304),(1175,576491542320398358),(1176,864776897878794299),(1177,7896044216647773003834),(1178,108205613165563492789141574),(1179,968386083359498375),(1180,1094498968963571893),(1181,9664208929),(1182,316949224232465717916732882976),(1183,120409074098323),(1184,1094477525801844870),(1185,11437526296992653131814),(1186,12550840498),(1187,9298276039463032791218),(1188,2580608),(1189,842273746907775115),(1190,109962371203209),(1191,837771247731761298),(1192,139104596893867),(1193,1288061931168702486),(1194,1121523864993988761),(1195,1139547611231568050),(1196,869297544836251801),(1197,963850593868234838),(1198,6752269527285920596103),(1199,3514721),(1200,2892097),(1201,30225580726326077036003368),(1202,1090001416650145997),(1203,316941969902793790644325449754),(1204,990912328974688403),(1205,1292566082363932698),(1206,1134987379708313724),(1207,80273610948704),(1208,36574286156395326617550880),(1209,1139531664957218976),(1210,139102919434394),(1211,1396217593001721878),(1212,50180385245267462592258009073000398866),(1214,100062403944471),(1215,2066283055127843782678),(1216,3449175),(1217,986407080079843475),(1218,8929093428119875035250),(1219,66499000594983187062603910),(1220,139103053766856),(1221,1117010367546597430),(1222,563003285104230429),(1223,3416445),(1224,75263602133733207933354120),(1225,102815948316811),(1226,1116998272918749241),(1227,2434136759790973803798492227059736),(1228,14315123807345938333762),(1229,1139547611231617208),(1230,74960522101592658541912216),(1231,576509136654090262),(1232,1657463214223196256),(1233,1089991520709730443),(1234,1139547611231699122),(1235,136903627563161),(1236,1139547611231748312),(1237,16644055165),(1238,2031745),(1239,1032515140819450774999999897650),(1240,1135009371148263485),(1241,9298280542512569057480),(1242,837755299443515453),(1243,1134992875118403645),(1244,13208413754460270542886),(1245,121508115734677),(1246,73450582456316567458594962),(1247,12483035179),(1248,7718330464),(1249,118211795402887),(1250,116560246309013),(1251,119857237196827),(1252,118211795427475),(1253,10552519497145680920598),(1254,7895909108658951888924),(1255,37783101318056363772248104),(1256,3481969),(1257,138553096110173),(1258,14295900304),(1259,94907539848284712645083162),(1260,1116994424628682904),(1261,97866870423610),(1262,1139531116678127770),(1263,6494024117452704669832),(1264,7674638262215566770312),(1265,119858981978151),(1266,76473487310172899324944534),(1267,65289669010057027776749704),(1268,102816753819802),(1269,544997684231733304),(1270,7121280982050149761170),(1271,30225580694794831592177682),(1272,32342455320772237928497170),(1273,113643749955256794804297784),(1274,13872496542762679066649),(1275,4722659249284238802973),(1276,1116998267818156087),(1277,12282167329),(1278,13651153631026661179442),(1279,38690090808156164995727385),(1280,9298145413631751454874),(1281,1116976274834137143),(1282,1116994970223206443),(1283,1612345298024710199),(1284,61147023406922231373257586619848196130),(1285,14020088509751603503133),(1286,792356585627828932756778647584),(1287,6442983473),(1288,16980344949),(1289,1896045683048497174),(1290,11437801047360073637938),(1291,1139531116342493384),(1292,1117027414004408500),(1293,139102986346675),(1294,16979501149),(1295,990912328639144083),(1296,113648177151315388454928472),(1297,31133529501157608820891666),(1298,11585073225236054728730),(1299,7261360160768999016161786257309768),(1300,837732759723499571),(1301,1103514963975757970),(1302,918831641232777354),(1303,13356582241031343136866),(1304,576519580202524722),(1305,63229435666531),(1306,62871669612204502599942280),(1307,108208048433055081740124230),(1308,1139547609688015048),(1309,13577871088677286715472),(1310,9664208945),(1311,14020088508102268911676),(1312,9335038907827155951770),(1313,1116998272919207993),(1314,118761685852310),(1315,1094495120404332698),(1316,13577366650333239574576),(1317,8928787148157150437485),(1318,7084252354570109820987),(1319,118211594215559),(1320,66800678634040638034854036),(1322,972895731106144403),(1323,70125667395848190443806784),(1324,120410751983816),(1325,114852565058373786924490781),(1326,118211594076295),(1327,1116998273120706712),(1328,864793390217691179),(1329,121510196502728),(1330,1121499123834757255),(1331,842259452384034928),(1332,105560834596928),(1333,3408064),(1334,136905573990600),(1335,102816619380883),(1336,62871226962404327608647815),(1337,100617260548230),(1338,4722803382067185033238),(1339,9150454355355659141272),(1340,118761685672083),(1341,9335038905077034336289),(1342,121509995135131),(1344,12618090910408166268998),(1345,133605831188693),(1346,1094498968963555482),(1347,118211594494102),(1348,995408229403074696),(1349,954879131560116373),(1350,120410617782426),(1352,1094498968359362743),(1353,534854175943384603354314457224),(1354,563016481593032760),(1355,576514084792107040),(1356,576511335945879578),(1357,563003285842837578),(1358,981887535050621074),(1359,7505387856700126030729720984199195),(1360,13356005721448725102666),(1361,8117553796212875042955),(1362,134700644655253),(1363,106115221397657),(1364,12765709902292852490266),(1365,477423346976571410),(1366,70370891874326),(1367,3209985700644520198170),(1368,4482848325663525781442146834940040),(1370,11879637126),(1371,576510784042172438),(1372,103371201177185291808202822),(1373,576529479565672540),(1374,116011027546259),(1375,55616491349509745386070151),(1376,576493741612089370),(1377,576493191252230170),(1378,4722911466257004249113),(1379,118761685926023),(1380,1558296054712647739),(1381,1396146124410372123),(1382,576490992228941846),(1383,109413756493959),(1384,101167352135848),(1385,9187573043827760636039),(1386,824242854582894678),(1387,576527279736946744),(1388,2515308503280075497729613917339700),(1389,13208413754460270772294),(1390,3394610782212584636438),(1391,1396163716999209010),(1392,1139547611231781084),(1393,1414189112973811762),(1394,136902150955161),(1395,15638003879),(1396,9298280542510085734567),(1397,139104933011692),(1398,576514084792041504),(1399,9298276039463033012434),(1400,1121530461929537689),(1401,986403780672577675),(1402,12953321529),(1403,11806425149669825052697),(1404,101167352135815),(1405,98967590600871),(1406,13556654151),(1407,563012083009585200),(1408,1819518574713471015),(1409,9298276039463033053394),(1410,10551947485560401297437),(1411,133605831123122),(1412,123617277192009961460531234),(1413,869293696008462448),(1414,123616539322239865447612450),(1415,544971292731113504),(1416,12765583798204147130397),(1417,1139531665762640050),(1418,145657470096019569166547312004427082432546),(1419,279804674459190739707841757202),(1420,2891904),(1421,36574175471422335386648601),(1422,1288082823701569558),(1423,133603213631642),(1424,111228296568403003400085584),(1425,846816881224440323224990384150),(1426,10201727009),(1427,139102919499930),(1428,105560230600737),(1429,1139544860774793372),(1430,12885770273),(1431,3763460089247011454994),(1432,120960977551387),(1433,119859653066785),(1434,562985691509030944),(1435,1139547611231699154),(1436,1558314196654506013),(1437,12550619187),(1438,36574175444400737622622240),(1439,66498742309027761852973196),(1440,282280554095039643588122443799),(1441,139103053611165),(1443,70427898814747242860322966),(1444,7708187196958688130282974519984208),(1445,11806461196059701379097),(1446,113652604392412726822567977),(1447,114852675792886373922201692),(1448,8929206035155875692742),(1449,7627107077052457967525339046019156),(1450,1139544311555875029),(1451,972895730301067417),(1452,12550594707),(1453,12214992935),(1454,1378133375638200343),(1455,916177787583101432530488442964),(1456,10201382945),(1457,118207567044679),(1458,1630361895557636173),(1459,13577366650333038387277),(1460,114852565094406983399596124),(1461,534855084556336815274632355976),(1462,1396214294534086678),(1463,990894733097410699),(1464,576496490189815840),(1465,8929215044004330766538),(1466,11437526317883373985814),(1467,14161502355),(1468,1089988771796639931),(1469,8389501024),(1470,13577348635934797389872),(1471,118761684885527),(1472,563012080190840864),(1473,6641625096038661234721),(1474,133049564938337),(1475,118210990121095),(1476,121510733349021),(1478,30225580726326077035995175),(1479,136903762043084),(1480,136903761952921),(1481,1121502421899804825),(1482,14832836817),(1483,12987070831177165439005),(1484,136902150979737),(1485,1121523865061171353),(1486,11806479192865622130720),(1487,1094495670428213395),(1488,11806479192865622065184),(1489,869296444452053127),(1490,139104932823221),(1491,1089973926376145066),(1492,576524531696156754),(1493,12886179873),(1494,1612416766616059942),(1495,972895730300797011),(1496,73450582442805770187129014),(1497,64987289796530653948436616),(1498,65288746528717261354746001),(1499,1103514961828012178),(1500,7674534665130150518817),(1501,121510666248348),(1502,16980541533),(1503,1288059731944095769),(1504,130306826453197),(1505,11031603344631304355874),(1506,6494033124652764766344),(1507,842272097908900008),(1508,118210050842771),(1509,12987070831177367224352),(1510,130304208887976),(1511,1572993),(1512,139104932790485),(1513,1139547609419579592),(1514,921139219441970303187357958226),(1515,1089992070801309901),(1516,986399382491603098),(1517,13651153627726985224245),(1518,103375185313602399407587400),(1519,1089990971088363721),(1520,4381461043096104420541146531512456),(1521,106115221364881),(1522,123616834470152191827386402),(1523,13208413748962376736809),(1524,93696068076206599713513494),(1525,102816418201768),(1526,106115221397649),(1527,116561924382855),(1528,297140974714950986839901093940),(1529,121510599155912),(1530,981886983817895994),(1531,869297543158374545),(1532,4237315833064303522959802078134545244209348674),(1533,792356585258758943291015036960),(1534,1121529913046376658),(1535,106115221364842),(1536,9150449853955188408377),(1537,136354006221005),(1538,10551947485560669921312),(1540,106114214731921),(1541,1089990971155439762),(1542,15200693644017212915800),(1543,864788445033218182),(1544,1139547061408399532),(1545,130306759286922),(1546,139104933011676),(1547,12618090910408166268950),(1548,1121529362753708233),(1549,1094493471136882835),(1550,1094477524124123270),(1551,1094495120471548105),(1552,119859250593819),(1553,1121502421430042769),(1554,1139547609419415733),(1555,1121523865128444088),(1556,576493741612023834),(1557,1950089428668301334),(1558,9335142492817742848157),(1559,8117553796211801292946),(1560,16980541617),(1561,1116998272986169441),(1562,36574286124867380379582496),(1563,576514084724989977),(1564,2535600817311215543840439949131810),(1565,1121499123901980711),(1566,13873068541702501728352),(1567,9187428910495662760103),(1568,118761685704839),(1569,262473513614047507931055063074),(1570,623986463087249809726000201760),(1571,11437499272096353927190),(1572,1000292125770471208420668547106),(1573,114852675792881974466011165),(1574,2535600816102142132265419658395682),(1575,1842008535437951003),(1576,11806479223652350337056),(1577,114859759342597481028821024),(1578,14315123796898967068706),(1579,1824007881293578267),(1580,96718788228419618550841369),(1581,14905419607257672720418),(1582,7121262966551994310710),(1583,4722884429266077171738),(1584,120409073991837),(1585,133605831155925),(1586,8117436673482283974801),(1587,981904030141407378),(1588,120960977551507),(1589,12953452577),(1590,106115020095641),(1591,106114483224721),(1592,133603213394067),(1593,8117409653533988520083),(1594,28723388481),(1595,7674741838960152158348),(1596,990879889489027212),(1597,15532703509397612847192),(1598,601707171482019217629267410998),(1599,1121529913046163637),(1600,11879669898),(1601,12550750355),(1602,869296444452053046),(1603,118211460284551),(1604,576524531696025650),(1605,1139531116342476954),(1606,121510599147718),(1607,70371965747238),(1608,109417084343102678267330634),(1609,11437499272096421175334),(1610,445884953365118994),(1611,128107534688406),(1612,777520040665260331767880409137),(1613,94018781454477),(1614,136355079970966),(1615,10470228001),(1616,105565598990369),(1617,16912326752),(1618,8929210537655118545042),(1619,12214599719),(1620,11585118260682304167978),(1621,1360149214235279398),(1622,128107467563142),(1623,119311374540934),(1624,981884784526180375),(1625,1540279456911474743),(1626,102265051283483),(1627,576491542320398361),(1628,12886081569),(1629,562985691509047338),(1630,9039994573341920067698),(1631,837768498281513018),(1632,133055739748507),(1633,1139547061408858292),(1635,28723617905),(1636,995415378779332754),(1637,139104596877450),(1638,15906472107),(1639,139102516502666),(1640,7545373322991838050063339166851124),(1641,1134992874514653275),(1642,12214730791),(1643,9150566928848098377817),(1644,9150404799263593463858),(1645,2064513),(1646,224308023312483),(1647,837753100084658209),(1648,8929066406522781909138),(1649,2515308499047396165929477815418908),(1650,85769423691809),(1651,4381495708741934918596408827347078),(1652,100063276458038),(1653,869297544769151130),(1654,16980541612),(1655,8929061871582508875814),(1656,7969961829223346929810),(1657,9150404814658366873633),(1658,136905573728423),(1659,990912328102027403),(1660,842273747645841542),(1661,13577348635934797389889),(1662,65289410557456870878118033),(1663,12064621012759039246370),(1664,1896078671618916402),(1665,436899747295928345),(1666,136902151110825),(1667,136347495440417),(1668,990912328639144093),(1669,9187460452737296728210),(1670,1630362445917470779),(1671,100059920646177),(1672,30225580753346025398485010),(1673,981896331680506002),(1674,65893320177531413630550048),(1675,1139544861982654621),(1676,1094498968694907027),(1677,436884901674221593),(1678,136349643120727),(1679,136353804386393),(1680,134704335896755),(1681,1121515066753458342),(1682,10470162465),(1683,1089954680358510679),(1684,16309174450),(1685,8929061902373466046630),(1686,2028404388097574244851605074886688),(1687,8929061902373466046632),(1689,896308694488260742),(1690,819740898048262171),(1691,6491138615640113003696900110884896),(1692,75263159357832243644145800),(1693,106115020071065),(1694,9150454355355390812312),(1695,9335169528157993091224),(1696,138548935098401),(1697,9298276039463032750258),(1698,102265051635847),(1699,542264285573855104046893105174),(1700,4206154918270847049755),(1701,13208386729564038815782),(1702,106113677443100),(1703,9335174031206992150696),(1704,549957784193497929607120731413282958934050),(1705,102264245297179),(1706,767557281178026244116104568854),(1707,896344757853309730557782392874),(1708,1116958686003912803),(1709,1135043453861634153),(1710,12953518113),(1711,626469295559329643400231010401),(1712,136347026014313),(1713,1116991675178483832),(1714,544988887132012576),(1715,28455182449),(1716,102816619405459),(1717,102816283811987),(1718,1135024762164027481),(1719,563012083009732650),(1720,2596457944502815885660049914544162),(1721,4612208498113751294043),(1722,13651113095330339184727),(1723,990897481473687585),(1724,76171477310752275358351477),(1725,124806650757288),(1726,4722776342875020197913),(1727,4722884455657577725994),(1728,9150553451042148909206),(1729,136352327729185),(1730,139102986543307),(1731,38689205310399632579715104),(1732,9150404784419448447030),(1733,981896331747737756),(1734,4722803382066446860314),(1735,113643749955257346237980728),(1736,1099011914909573335),(1737,1094495120471548039),(1738,1842008533760188443),(1739,990912328102273181),(1740,562999985562935328),(1741,1116998272918880313),(1742,7305743912039919829127),(1743,1094477526137757831),(1744,6899911046515666509959),(1745,1139547611231355047),(1746,9335169527059689398427),(1747,995413729243398294),(1748,544999333096251417),(1749,136903225057464),(1750,114362766925959),(1751,96718677800160054364004384),(1752,842274297670353043),(1753,544997681681326112),(1754,120410617364555),(1755,62126769537056),(1756,181434116046923),(1757,968375087236694151),(1758,11437499272096421175318),(1759,1094495120404078731),(1760,810742502202212376),(1761,98967590600810),(1762,98967590625448),(1763,119859250954267),(1764,626472924476808980763803721880),(1765,117659959230487),(1766,102266795638827),(1767,98967590600800),(1768,4722884429816101527578),(1769,576496490458316832),(1770,963872585039691799),(1771,83566575018007),(1772,174245177351909006016041879820547385737248),(1773,98967590600806),(1774,1630433370859986986),(1775,136351656640551),(1776,1094495120403939478),(1777,1094502817254269082),(1778,238046415110166),(1779,1396163716999208998),(1780,65289410679054060817121415),(1781,94909974863554933334474802),(1782,3394610782210772647958),(1783,6490985157319089344654892337651744),(1784,75264561364439886183399594),(1785,11437373171306787553299),(1786,891425033308082321392344514600),(1787,968367938397724810),(1788,66496823744058005491163275),(1789,129666223359703027364331542),(1790,9298280542510085726375),(1791,105565532856492),(1792,13356005721448725102651),(1793,7674710320360367202444),(1794,16070165170111809658597839933443613082723850626791959232266272),(1795,123314123386405014953541657),(1796,122408351372412926619615298),(1797,869297543963713689),(1798,19940793260981850140194676532354359330),(1799,91284894117785883143143462),(1800,139104060121269),(1801,123315045737123898500644930),(1802,1121496923670519943),(1803,6863017558368784269427),(1804,869294244153655329),(1805,106114885968032),(1806,128107534418070),(1807,123617129618052973334986786),(1808,11289920815357093109783),(1809,6899802945829683224716),(1810,117657945956491),(1811,50180425894265383714990096123265630242),(1812,1914089222441812010),(1813,194065949999126),(1814,20771641885508748052392930660361502754),(1815,1360118426768850985),(1816,106115019964449),(1817,886456349480706750497300078634),(1818,1121523864255864985),(1819,14362001441),(1820,544988887400505424),(1821,8966135553199758000274),(1822,1121514518809354390),(1823,1121529912375124149),(1824,4239479217460481894408915371786376),(1825,921139219441970303187357696050),(1826,139102986641621),(1827,40212879281571180919325734689263722610),(1828,13872496542763753201720),(1829,1751936542890541083),(1830,2351232),(1831,73450324053236762993762393),(1832,138550948364331),(1833,12886147105),(1834,1396182408629731369),(1835,1103450635766685788),(1836,102815881183370),(1837,106113409359929),(1838,1751936542622105623),(1839,680113916235669554),(1840,136902151151776),(1841,262474119626695491017844785186),(1842,7870322672226120327016601966919714),(1843,4125806661722910743014263376384913609589063714),(1844,139104933011634),(1845,1121530461929758904),(1846,626472924550667999259517182118),(1847,1139547611231355037),(1848,950361788171845811),(1849,16980582581),(1850,13429788193594314154028),(1851,8117382631936224346265),(1852,576519580135342106),(1853,123616354679158742884614178),(1854,1103514964244193426),(1855,487304290122605574901487157182466651111458),(1856,544759209185847611513826844812),(1857,8117346603139205333137),(1858,4722884447410435317786),(1859,4612231007314721300512),(1860,11437823583498474553399),(1861,34759827313132582266470429),(1862,13577366650333239574593),(1863,7969808679346279465096),(1864,10552357344464720887834),(1865,1116971878935371863),(1867,8707705472689860870283),(1868,15827824379233628250182),(1869,9187577548526832779416),(1870,12765664862997775466522),(1871,138551351017521),(1872,100065222516759),(1873,11585690321747621150840),(1874,76473745663672971553325268),(1875,102814673117323),(1876,139104932815061),(1877,1414190210337841178),(1878,108207789899354949592866886),(1879,12765664863547799822362),(1881,1116992772810219577),(1882,828762946549137542),(1883,576519580202524698),(1884,1116998822540869784),(1885,1135026962529263709),(1886,134702188167317),(1887,130875517834928672752468000),(1888,119857237327899),(1889,963203791195391281801801736218),(1890,123314123386407213708361757),(1891,3022976),(1892,85772108308513),(1893,576522881690370096),(1894,13208337187768711700553),(1895,1288077326546059289),(1896,1693423836756484184),(1897,981886985562406939),(1898,1932092074401251350),(1899,9187568539678109270162),(1900,8117432186374928293921),(1901,7674768860558251925640),(1902,864787894874734625),(1903,3506368),(1905,9335174031209408135340),(1906,576522879072927776),(1907,9335169527060293558452),(1908,7674624745370176069768),(1909,8117346603139205382289),(1910,119857237680263),(1911,199018785882147),(1912,1288079524898250777),(1913,20771215915288153484462613428554760226),(1914,119859250946183),(1915,76169041687463665823301664),(1916,96723216019022082289926176),(1917,7674750846159474008204),(1918,66498483964537087903039633),(1919,13651680605516021497906),(1920,66196547657538609962229900),(1921,55617266144289887205113992),(1922,13577380161132188794945),(1923,136351925076011),(1924,7674710323110018809992),(1925,563003285842698299),(1926,2434178864865653283477311055216692),(1927,1094480824873779354),(1928,842259452384034912),(1929,1612345298024603689),(1930,7674566196924947456136),(1931,1094492921246458006),(1932,1612413468081176614),(1933,102262299713594),(1934,810742502202245148),(1935,76473561196232233517809819),(1936,139104060399773),(1937,98967590600816),(1938,33853022344527157685223464),(1939,4722911471756710117408),(1940,62871558931740610635374731),(1941,1135026959979126877),(1942,11142315362309506523184),(1943,14942272563558670942235),(1944,1396214294466838550),(1945,2028471241696026172677569921589257),(1946,108203325485551235583762487),(1951,98967926169768),(1952,837755299107913761),(1953,13208386729564038815799),(1954,1121523864994062489),(1955,113648177466575609580175416),(1958,106114684493969),(1962,12483166251),(1963,12148154512),(1972,106114483200145),(1973,981883686357368922),(1980,9298275991627162722397),(1981,58337312380965101647962145),(1983,8043717277023533613191),(1984,9298122867041077305433),(1986,1121502421430018193),(1989,83572548182049),(1991,702645112270495777),(1993,869295894763405457),(2002,7121240442505469853848),(2003,1135026965348057115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572876 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2324450818f1ac9 0x244c510889c8a23 0x24a22b3c6570eca 0x3240108105055e) (w 0x2eac28885671a3e 0x28ac22684551a12 0x1b5c1f9861d0b72 0x1045e781130c4e)) (q (w 0xff44c48a391242 0xb8c7bc456787fe 0x3240108485020a 0x365c2248c450fb2) (w 0x2bb432b8771099e 0x24b44af890108fa 0x180230cc041179e 0x84171810508aa))) (q (q (w 0xfac30c46818192 0x228230cc3f31242 0x1045e78ca31e0a 0x29c221810092f7) (w 0x2eac06480211a12 0x248430c816313f6 0x2f3c32b874b12f6 0x2bb230cc3f30082)) (q (w 0x186426c8b891756 0x195c3a5856712f6 0x1045e783f307fe 0x227c4e08c908acf) (w 0x78c63046199142 0xec444f889d1afe 0x1045e78127194a 0x5bc5d5811306d2)))) (q (q (q (w 0x3afa4bdc01b0082 0x441558627055e 0x2f3c0108025129a 0x32044f04a218082) (w 0x320464d806a93c3 0x278418a4a53862a 0x944a6804494ff 0x17418a89e102ca)) (q (w 0x4415541658626 0xc544f08025129a 0x8ec3618929055e 0x1d5431386d70626) (w 0x5940208bcf0efa 0x44c00d8a5302ee 0x6c1b58567024e 0xcd43f0402592f6))) (q (q (w 0x292c67d4165917a 0x253646188c5079e 0x2a8443b88b308b5 0x18643ec894d0a4e) (w 0x195c3b887650e96 0x296a22dc6f50e7a 0x1f9c45188cf09e2 0x642e946199182)) (q (w 0x116c0b245d387e2 0xabc567445b84ea 0x440c08a348fb3 0xc02082ab0192) (w 0x115450c810490ef 0x132c773861d06ea 0x278451a82530302 0x6d400b801315a2))))) (q (q (q (q (w 0x44c001804110ee 0x41222ac5d30772 0x3af41ba81810952 0x4c67a8ea9146a) (w 0x29940228ad1002e 0x44c0208c2d08aa 0x159c15785d30772 0xc002836b0036)) (q (w 0x36dc22d8618802f 0xaa46fe823b0d86 0x28d40c080c9003a 0x5c4bd80251442) (w 0x195c3be87710eaa 0x174c1d883b90fb2 0x44c0208bcf055e 0x141b5801b0ace))) (q (q (w 0x3afc31340178006 0x1045e7897b004a 0x14001801b002e 0x2f41968d10804b) (w 0x22b440788830fca 0x42c4948de510e2 0x29c402b8209062a 0x2eac5b88dd3043e)) (q (w 0xc00d8567002e 0x189c36b802505ba 0x44c0028041179e 0x31846668f20802f) (w 0x44c01282dd002e 0x962c6861e802f 0x14001801706d5 0xdbc1d28f7e802f)))) (q (q (q (w 0x35d443e40578006 0x14dc298888d115e 0x116e0208cb886d7 0x1045e788d716e2) (w 0xabc00180050036 0x159e4d7877c8997 0x1e643cf86210f41 0x2f3c3be87550f2e)) (q (w 0x44c3d280170082 0x186411d8af88c33 0x244c6fd44cb8996 0x245444e4619925a) (w 0x1e6a3ecc87f1176 0x1e5c3cc8787186e 0xabc51e8b708f2f 0x229436888a090ef))) (q (q (w 0x1b4645287bd0596 0x203c0ff843d0921 0x2dc42f988c710e2 0xb2c2fa8b1b1696) (w 0x195c3b286270dae 0x12464898a970796 0x12444438c37112d 0x2f3c00180050036)) (q (w 0x3122248c0170082 0x33ec59e83f70dc6 0x1edc3e284db1b6e 0x12443dd87c90f5a) (w 0x1b444898a970796 0x1d2c00180050036 0x1df43aa836b0cae 0x27ec00b8041179e)))))) (q (q (q (q (q (w 0xb2c59e44919a3e 0x22ec45b889d0f82 0x6c4fd8d1f0922 0x12460898003000a) (w 0x2fba368c4df0c51 0x2ed400e8c03089e 0x3c2411981cd12ba 0x10401080c900da)) (q (w 0x840018a7e839b 0x5c0e681771dda 0xb3a0e6c4910996 0x24a448f8ecb04ea) (w 0x1f6428882291b6e 0x1b5c76f895f051a 0x8ce0208bcf0c4e 0x3b2c48f849911c5))) (q (q (w 0xb3e6838bcf0452 0xb3c3ecc16f1141 0x36dc1018f04859f 0xfcc16785110466) (w 0x37432b874b039a 0x6c0208bcf0922 0x1a020e6c003000a 0xff4490855f1722)) (q (w 0x8453289e107fe 0x5dc77442338006 0x176418a8921025e 0x8cc0038dfd19ea) (w 0x367c02282a904a6 0x14064802105c6 0x299426580170006 0x29f46c24233839a)))) (q (q (q (w 0x24841f88a7f0782 0xc6fe8cf50bb2 0x367c00b8acf0996 0x299456880450026) (w 0x24a477f41cd839a 0x1d5431386d70476 0x9740208bcf0efa 0x5c00180050036)) (q (w 0x734157823313f6 0x1f147678882802f 0x3b7c5b886530452 0x1045e783130216) (w 0x8cc00180050036 0x27ec0e682af002e 0x2cd445340178466 0x46456141cd9082))) (q (q (w 0x8ce59a8e511132 0x73411986bd107d 0x28f407e8a70839b 0x394456140fd843e) (w 0x96c0a4810684a7 0x3241ba8509075a 0x84a0a4cb9105c6 0xdd411b83e107be)) (q (w 0x7d40208dab1242 0x28f40e6425b8006 0x1400d8041179e 0x7321d6c0170006) (w 0xf540bb8d4501fa 0x6c0208bcf075a 0xf5c00b8003000a 0x3f623e83db0772))))) (q (q (q (q (w 0x3f40b1806708b5 0xdbc1ed855f0c06 0x174412d85d30026 0xa0c07c8afb15d2) (w 0x324154823b19ea 0xb8c00b8e15036a 0x2b40a484d28027 0x2e441ba83c10c06)) (q (w 0x174412d85d30026 0xa0c07c8afb15d2 0x6d41548cf51a42 0x1406482e31c2a) (w 0x2ab2009c0170006 0xc8412940ad9baa 0x18fa056c10b015a 0xc1c42488470452))) (q (q (w 0x94c42740fd9292 0x3f608580ad01fa 0x1cc4d084871a05 0x134c26c86570e96) (w 0xa0c02b80f901fa 0x17fc2a1855f1a42 0x6c0208bcf0c06 0x5c3458003000a)) (q (w 0x2b4411d801313f6 0x22845c088a680af 0x2b0442440739082 0x134c08580ad1b6e) (w 0x36b42fe83c11a42 0x8ec0018dab0752 0x12b42af8c2681fb 0x13641b780fc8293)))) (q (q (q (w 0xa0c07c8073152e 0x11f40a483a90bfa 0x1045e78ad100ae 0x5c00180050036) (w 0x212202bc01313f6 0x1b5c1148e9f173a 0x3e65e7862716e2 0x316462a8e4b1d9d)) (q (w 0x21c4456880f1092 0x194c36b82290f8a 0x2f3c76f862716e2 0x6c02b82af0082) (w 0x5c3458003000a 0x351a02bc01313f6 0x2e041198f81015a 0x2b634582291b6e))) (q (q (w 0x2b47aa8cbb1195 0x66406c86e2815b 0x340c2b984e90666 0x8a46db83d10586) (w 0x1fc442788471266 0x210c42488450f66 0x1c043a5866b015a 0x3e476f865700e6)) (q (w 0x34ac057823b1b92 0x6d417082ab054e 0x14bc02b81a3037a 0x6c0208bcf13f6) (w 0x4c00b8003000a 0x2b65e78b1880af 0x2a5c1558da31d75 0x29740208bcf0842))))))) (q (q (q (q (q (q (w 0x15c620847d01a2 0x3e452c891c81f3 0x3444e183f30ba6 0x244c02b8c410942) (w 0x310423e8041179e 0x1045e7887700ae 0x244c1f9891881f3 0x270c48e847d0942)) (q (w 0x2f3c62080d1070a 0x84a07ec0570082 0x5520a4c351043e 0x257c28f89d31dea) (w 0xf6460a81490daa 0x24840288c8714c6 0x2ac0fa8007171e 0x44c23e84a10842))) (q (q (w 0x31040688a5d1386 0xb5c17080fd00ae 0x1400182af05c6 0x14607c8041179e) (w 0x29741558c3f0551 0x3f602b80f981a2 0x2e3c2c484fb0c3d 0x34448e8da11bfa)) (q (w 0x367c0228ad11882 0x14407e801714ca 0x2e7439b856c80a3 0x229c65182af03d6) (w 0x44c57080f91082 0x2fcc1dc83d91816 0x2484643889f0762 0x3444e18a5d000a)))) (q (q (q (w 0x1446208b8f0942 0x3f4028879a81fb 0x345c0e8405180ae 0x17e41dc83d907a6) (w 0x2a5c1f980f9190e 0x11f442b8bcf1226 0x6c6208b8f0942 0x1440208003000a)) (q (w 0xee41f98c8680af 0x15c0e7891d1226 0x34442b8bcf0a5e 0x1046208b8f08fa) (w 0xc00280510036 0x4c2528c4080a3 0x321a009c05113f6 0xe1449b892107aa))) (q (q (w 0x3244e181630042 0x15e16a8f0280a3 0x29c080844b00c5 0x2f1402680671242) (w 0x29c1c084aa81f3 0x6d44ae8bb5003a 0x2eac02b80f9000e 0x58c22d802100a2)) (q (w 0x14606480130082 0x15e1c08029075d 0x27ea07cc0d114b9 0x25458f405180a2) (w 0x3f612e8a911c76 0x131426184350829 0x36344968aab0e12 0x1045d541b58c6e))))) (q (q (q (q (w 0x8a449e8d64839b 0x7465818ac6839f 0xb1416485ed032d 0x14742c78628832f) (w 0x1f520fac6570e26 0x163c3098b0917c6 0xabc3e687df0f12 0x9d473d42138392)) (q (w 0x3542119c6130b36 0x15cc2bf8c4d04de 0x384c70482130466 0x246c2f781c90a9e) (w 0x16ec3eb87cd0fbe 0x1d943a587ab09d2 0x1dfc3ab86570ee2 0x387c3e842138c62))) (q (q (w 0x1f542bf82538082 0x384c0cb8b4d0466 0x1dc410984930a2a 0x1f7c32b874b0eca) (w 0x16ec31887d70f9a 0x94c3ea421389d2 0x1f7c3e989b10652 0x1fa2119c6070f9a)) (q (w 0x1f42094253952a 0x9c43e889fd0532 0x7fc3ea864d0082 0x14a41788aff1612) (w 0x1dfc357875716be 0x17c46c785510c4e 0x1c8c37b86570eca 0x14547098e091332)))) (q (q (q (w 0x84c12984850926 0x1f7c66984e909da 0x181c31887d70f9a 0x84e3ee87e90b76) (w 0x154462682711aa1 0x16ec31885f11b1e 0xbec19d42538afe 0x94c0cb82750466)) (q (w 0x15f437286e30d92 0x1d2c3b887570afe 0x195c3bf87730c52 0x18c43eb87cd0fbe) (w 0x195c3b285bb0966 0x1fa4318848d0926 0x3032119c2130fba 0x84c119865703ea))) (q (q (w 0x1fa42dd86310fba 0x7ac49280b28427 0x2cc1118b168167 0x2af454e40b39c02) (w 0x1c445c087f68467 0x27fc452425392da 0x148212dc8290f7a 0x1d8466842d58e36)) (q (w 0x32ec5f285a305af 0x1cf42b98ca90ad6 0xbc431386551ace 0x2f9416b433b8642) (w 0x2b040ac829885af 0x1b5c158823d173a 0x56619086270d5e 0xcec2d18f0d0b31)))))) (q (q (q (q (q (w 0x2744654856b1976 0x189c32a8d670e7a 0xf2c19082f1087a 0x2c5219dc57304f6) (w 0xadc1e5833b0726 0x27443b18aff0b32 0x10f431386d71ace 0x15cc13d832105e2)) (q (w 0x21d440b822904f7 0x213446189ab1162 0x56642689ab02b2 0x16442c98e2d12e1) (w 0xea67638a088677 0x26121d6c3f31641 0x391a1f0c17d18de 0xf860be83e11f26))) (q (q (w 0x19240cc81f71cb1 0xaf445788731026 0x228c5c28cb70566 0x2243d283e10f8e) (w 0x1c4049808f04ae 0x8ec02088330012 0x1a940d888b88567 0xd5c10f80b50c4e)) (q (w 0xacc133827f1066 0x2e1445142bd8082 0x2e5a15ec2bd07c3 0x5f43d24413890a) (w 0x9fc15e87c706b2 0xaf602082b304ce 0x2ab405a8be30f8d 0xda408580411066)))) (q (q (q (w 0x99c13f8b850f4a 0x228c15e80410566 0x31bc4c283588567 0x10563d282bd82fa) (w 0x23c2187c13f061d 0x23cc556444b9cc2 0x20cc05a82b308b7 0x10543e383690082)) (q (w 0x49c18942b387c2 0x3cb40da88c6882b 0x1be40208833043e 0xd6c43988130002) (w 0x2ec3e3817d1172 0x2ab46be869b0182 0x10441983690c4e 0x212c45183e10232))) (q (q (w 0x6d63d288950566 0x5ec7b48cbd0c39 0x32a4059449189fe 0x4543f38491119e) (w 0x1a6439e86bb021e 0xf8437a877d155a 0x21cc40988c7016a 0xda40208833115e)) (q (w 0x212c3d288c103d6 0x1f1a0dac1b50566 0x6d63d281b5057a 0xb2c0ba8bcf1dc9) (w 0x2b2159c1b510c2 0xe4c2a940ad836a 0x2b5c13e81ff087a 0xf2c6e98b71121a))))) (q (q (q (q (w 0x204c056851f1202 0xb2c0ba8bcf10e6 0xacc24b81b510c2 0x13fc6cb40ad8f8e) (w 0x1f9c42588cf077e 0xcc418e83330df6 0x221470280131306 0x125436683d11066)) (q (w 0xb0c23e848f1a4e 0x36dc54b86571a36 0x21cc40982291dca 0x1f1c0ba8bcf115e) (w 0x231c46681b510c2 0x39b430e42b3815a 0x20cc15781a9119e 0x346c1a88cef1742))) (q (q (w 0x189c36b886102ea 0xaf617d81b5179e 0x4c0f18db1130d 0x136402281a9191e) (w 0x6d45e788610452 0xf8415e884a87c3 0x3b9468d82af1066 0x5d45e788c70452)) (q (w 0x23340da88610f8e 0x2b615984d9015a 0x21840ba82b906a5 0xace3e381b5179e) (w 0x7ec4258c3b1955 0x1b9432682bd863a 0x137434c83f7119a 0xb1c16582c309b6)))) (q (q (q (w 0x2a5c37a8913055e 0x204c4638ee51b6e 0x5d45e788af10e6 0xd4e44a81b510c2) (w 0x1b341e882bd1c09 0x195c15782c30d32 0x8a47728db70dea 0x2f3c45788731026)) (q (w 0x123c0da886102ea 0x231c24b88cd092a 0x2b43e383531a4e 0x2dc2056c2b31066) (w 0x228a0bac225058e 0x326c18a40ad815a 0xace0bb812702a6 0x2484016847d0295))) (q (q (w 0x136427c8b89152e 0x18f20a5c1770566 0xadc3228ec3021a 0x268c00b887a8567) (w 0x2a5c016847d16d6 0x233c26c898909ee 0xabc0a587e7066a 0x2f3c05688a31dca)) (q (w 0x6d443083691b6e 0x261c0098454857b 0x3aa446642c7927e 0xb1c1f98921039e) (w 0x233c1598833057a 0x52c3f38331066a 0x24b432988a3015a 0x3b946db8275055e)))))))) (q (q (q (q (q (q (q (w 0x22bc409836910e6 0x52e0da8861179e 0x392c55684bb1cf1 0x230467781c10c8a) (w 0x9d40a5884b063a 0x8a44398ee51b6e 0x2f3c457881306d2 0x2d020a5c1b510c2)) (q (w 0x33bc57181c10526 0x212c55b88af1182 0xc740da8bcf06d2 0x9d43be86bb1096) (w 0xda41148ee51b6e 0x73e0da8861179e 0x221448e89a70185 0x2bc05d80bd1066))) (q (q (w 0x228c5e78117155a 0x225405681b506d2 0x16642b284c28567 0x7242708111043a) (w 0x23040cc833d0382 0x274449687091146 0x36dc13a86f50d32 0x204c1b482291dca)) (q (w 0x6d44308bcf115e 0x73e0e782fb0d8e 0x1b402b809f181d 0x2a5c016847d0212) (w 0x10c21884db06ea 0x150c70186e5009e 0x3c142cc817707ee 0x7dc19882030fce)))) (q (q (q (w 0x36dc05688af10e6 0x195c1e886f513a2 0x3b9415788a30452 0x6d45e7886106d2) (w 0x381421d8b4e815b 0x1e0c707839111be 0xb245e58f0b09be 0x2b40cc81cf0382)) (q (w 0x1bd434c892d12be 0xf44366877d131e 0x36dc13a88a30cae 0x1a4c32588951dca) (w 0x21cc0a582b30c92 0x2f3c45783690452 0x2b640981b510c2 0x244c21883971331))) (q (q (w 0x2b41f989211d96 0xf440a582b30c7a 0x21cc40982290cae 0xda44518bcf115e) (w 0x1e9446381b510c2 0x52e160829a815b 0x2c2417882791ba5 0x33415541b597ca)) (q (w 0x374c17f892e839f 0x80e1a08bcf155a 0xd045e785e91ba5 0xaf61d88a9e8567) (w 0xb1e2b989270ad5 0x1b7c12184090b59 0x23f43a087430c7a 0x8040e385910b0e))))) (q (q (q (q (w 0x1cb46a58c8f071e 0xf243be87550dea 0x34fa121c527059a 0xcac3b9433d8082) (w 0xda62dd82f086a7 0x26621f0c75f17a9 0x1ef2204c4db09ba 0x7ac6b8445582de)) (q (w 0x8f412280b28923 0x124434d873d048e 0x2b2059c6270dea 0x18dc3e244bb9006) (w 0xa1c1188b828997 0x2fb41ad861d0a23 0xd6a2a7c16309fe 0x14460b183590a22))) (q (q (w 0x154e3de84550f6a 0x16d4047825913d9 0x157e02084211b4e 0x15962dd84b30f85) (w 0x1f143e5855f015a 0x157e27e84d90f92 0x145c2468c4d1691 0x16ec54a85f10a36)) (q (w 0x195c3b887650e26 0x13a41d4457d8c5a 0xd5410f85650a32 0x1edc3d6857d055e) (w 0x58c3e287cb0c5a 0x11543da854f015a 0x34244f643a98f7a 0xea42108b9f0b6a)))) (q (q (q (w 0x153c02087c90abe 0x1ed40b185530f7a 0x58c730826d08aa 0x3dea1d4c4550f6a) (w 0xea453b81631f0a 0x11543da81630082 0x1ef47648b250f7a 0x91c69480ac8753)) (q (w 0x1f040d8829d0476 0x2a64357840302ba 0x132c02087b10c4e 0x4643de84550f6a) (w 0x37022a7c3a90f76 0x154e7c28f691cc2 0xd6c3e28a3b0c45 0x137c28c87cb0a22))) (q (q (w 0x195c3a5854f09b2 0xea43dd87bd0996 0x115622a87b502c6 0x2c94637851119d9) (w 0x1872288c7bd02c6 0x1e6a2a7c8890b5e 0x27822afc7a30c6e 0x5ec4908bbb0062)) (q (w 0x1bc05685670abe 0x18dc41445658082 0x33a42d445679062 0x161e3bf892f0eae) (w 0x2704265848701c5 0x1a9c33387550b52 0x161c2b382990d5a 0xfac1f783af003e)))))) (q (q (q (q (q (w 0x2b42b284d71312 0x8ec5bc816300de 0x7bc0208dcb0626 0x187c22888f10b72) (w 0xbbc4a885f90bee 0xabc0d2820b1986 0x81c1ab8ce1000a 0x7e0d080410ece)) (q (w 0x25fa265c4cb0f79 0x1596020863719aa 0x159c2b28ca712fd 0x42c0208dcb155a) (w 0xbbc4788163003e 0xabc0d2820b1986 0x1043b3820706ae 0x81c2e78d3c803f))) (q (q (w 0x29da2b2c04112a2 0x1041ac835b0c22 0x19f469e4587834a 0x684020861f182a) (w 0x17cc4858ade8b1f 0x1e9c3cd84850f1e 0x26b430d823b0b72 0xabc177820f0622)) (q (w 0xd641ad8c6f11e2 0x164e02081a500de 0x2ab22e9caaf0f1d 0x30d441480c1135a) (w 0xc44105861f09b2 0x58c03785d30476 0xbbc157859302fa 0x30d43cd45d98082)))) (q (q (q (w 0xc54105861f09b2 0x58c03785d90216 0x104157859302fa 0xc5408585d28bb3) (w 0x16e443c89510476 0x10400f806f0bb2 0xabc2c9817d02c6 0x164c0be82ef0f4e)) (q (w 0x1e9c47c879a8ba7 0x3a444d686730e26 0x2bac08584d90082 0x81c10783150c3e) (w 0x58c0be85d306ae 0x7c020806f0b26 0x20a456287bc8b27 0x2a5c45245d3952e))) (q (q (w 0x5040bf45d38ba6 0x161c1ab822f0b1e 0x7c2c98565062a 0xbdc2a7878c82ff) (w 0x5fc18a81a1034a 0x7c2c985650622 0x173c676401f8082 0x157c54b417f803e)) (q (w 0x1364301847d0f36 0x341411881d903aa 0x23c40b1801f17d6 0x15960bf8041174e) (w 0x9fc74d45878bb6 0x2a22b2c5870aca 0xa2a043c453010e 0x3e9468240a985ce))))) (q (q (q (q (w 0x50404380a917d6 0x159418983110896 0x243a043c01f0b0e 0x240f940a9803e) (w 0x2e945d380a9176e 0x1040bf80870c3a 0xa1c6764087803e 0x7c020835914ee)) (q (w 0x2a5c66c40a9810e 0x8ec50d84d905cf 0x372c02089ad08b6 0x2a40b18d1f0082) (w 0x151412d444b810e 0x2294653889d1142 0x1042e9425b935a 0xe1c11880228acb))) (q (q (w 0xf7c5e083f10f2e 0x16341b783d907ce 0x14b42b284d90c3e 0x2a40b18d1f19da) (w 0x7c2258beb135a 0x8ec020806f010e 0x2a40b18dcb08b6 0x8e0208087135a)) (q (w 0x21e3e280b91061 0x36a054c6331201 0x300c5e081051dda 0xf66676858d1d7a) (w 0x19dc4148ca71425 0x29f41f981610a1a 0xf7e26c810b015e 0xf7c0828b9514f9)))) (q (q (q (w 0x382c1ec861f1376 0x320c11a81d702c6 0x26b4188854f0476 0x3d5c0208ba702fe) (w 0x25641ac817d06ae 0x144a11ac023003e 0x1043cd878f1d26 0x8d41bb835902c6)) (q (w 0x1040378ba702fe 0xd640be8f570216 0x7c011895906ae 0x5fc01c8c8082ff) (w 0x8c00f895906ae 0x3045ad869682ff 0x78c10f80410f1e 0x5fc189823b062a))) (q (q (w 0x25641ab835902fa 0x104037801f0046 0x1e246a98aac803f 0x3d5431b89be8047) (w 0x227c31b88be82ff 0xd6c4888ba6846b 0x5fc66d89ad1ce6 0xf660f18bcf0082)) (q (w 0xf8c0a0852f1e3d 0x2e9c2e78aeb182a 0x336c4d683151ce6 0x78c0a0cbcf0082) (w 0x32020bfc17f07b2 0x39cc5d38bb70012 0x24445e780411862 0xf64739826487b3))))))) (q (q (q (q (q (q (w 0x2f3c02089ad1222 0x2e3c23a43d999b6 0x1abc14c80b900de 0x2cdc292856b0e7e) (w 0x5043c2894f012e 0x2bac1f18571179a 0x9fc157823b182a 0xbb40208567046a)) (q (w 0x2f3c4d682ef0996 0x25442fc84748283 0x7c6f88beb16b2 0x50413282670d56) (w 0x5fc02089ad05da 0x2f3c1ab827f06b6 0x2b20a0ccdb07b2 0x16dc056417f928e))) (q (q (w 0xf663848ac884cb 0xc4c54e823314a9 0x18dc3ee4233803e 0x39a405643df8fca) (w 0x3c8c31b8dce8897 0x116e5e7822f0462 0x25fc085810f13b5 0xabc26583df016a)) (q (w 0xd5c0b1817d02f6 0x2f3c020856706b6 0x116c0208141194e 0x26b466d8e730abe) (w 0x23cc4bf43df979e 0x132c39980b51092 0xd5c0b1817d055e 0x22dc4d280ad06b6)))) (q (q (q (w 0x22b4438852f19aa 0x157c22d83df0c6e 0x159c11a85e50282 0x26b466d8e730082) (w 0x9041834141979e 0x255c05642358646 0x116e0a08e4c87bf 0x50431344cb8ed2)) (q (w 0xa74292c6af0a27 0x21741b4885e8a9f 0x33943bc455f90ca 0x504424885f1262) (w 0x157e2af88628acb 0x3b24592816d0aa5 0x5041a5455382c6 0x159e0a08eca8697))) (q (q (w 0x1f922c3c16b0f0d 0x358445f42138426 0x1a2c07e806e8b1f 0x102c2dd8ba881fb) (w 0xc8418345938282 0x2b6c42245b78232 0x2e2455145d39092 0x50472f45d9877e)) (q (w 0x91c10d8acc8bb7 0x180a2f6c14118be 0x287454b45f7975a 0x17f60a084970ff6) (w 0x2b2210c4210159 0x16cc056425984b2 0x16c62d880ac8b67 0x177a2dac5b50159))))) (q (q (q (q (w 0x167c2f045df8b3e 0x18464a080ac8bc3 0x99a1a8c14106a1 0x167c21642678b3e) (w 0x188e0a08900885b 0x2b228fc1410a3d 0x5042f945cf8b9e 0x17d60a085f48be7)) (q (w 0x17c22f7c1410bdd 0x106c05645f18282 0x107e20f80ac8837 0x10ba215c59f0855) (w 0x109c056442f8b3e 0x109621280ac884f 0x166a2d7c5af0159 0x5042cb459b8282))) (q (q (w 0x185e0a086168b2f 0x184a2ccc1410b31 0x50429046138282 0x14760a0851c8a43) (w 0x9aa30ac1410c29 0x974056426b8b3e 0x17462e880ac84bb 0x2b2130c2610159)) (q (w 0x5041a6425f84be 0x189e52380ac869b 0x2862314c59f1455 0x5044f9462d8b3e) (w 0x18ce0a08a968c63 0x2b231bca850159 0x504497463f95de 0x19f60a087808cd7)))) (q (q (q (w 0x1dd2340c14112cd 0x167c5a846978282 0x1af65aa80ac8d4f 0x243232bc1410cad) (w 0x115c05646c98282 0x1b560a0877e88af 0x24b237bc1410ef9 0x50437a46fb8282)) (q (w 0x1c6e0a08b528deb 0x2b2399c1411585 0x2c1c05647379506 0x1d060a08aac8e7f) (w 0x2b23a1c14117f1 0x167c5b9476791a6 0x1df640880ac8eeb 0x2b23bfc59f17bd))) (q (q (w 0x306c056478198c6 0x1e3660f80ac8f0b 0x2b23cbc59f1831 0x24e405647a5937a) (w 0x1ede0a089128f57 0x12c23e3cc7f0159 0x31f405644b18282 0x1f5e2cf8cc08f9b)) (q (w 0x2ba23f3c141122d 0x31c405647fb8b3e 0x20460a08ba89007 0x2b2409c9a50159) (w 0x5044fb48339a86 0x21866c980ac9097 0x2bb2438cd910159 0x50428648738282)))))) (q (q (q (q (q (w 0x21de2cf8d788a1b 0x27fa43ccaeb0159 0x167c661487b8282 0x21fe2cf8c1090fb) (w 0x2aea442c59f1b49 0x1cec05648878282 0x22566df80ac8e77 0x2b2451c1411581)) (q (w 0x378405648af9bc6 0x23060a08a309173 0x2b23bcc1410ef1 0x266c05648c7982a) (w 0x233e73780ac919b 0x172a469ce3b0159 0x5046bf45cb8282 0x23ce0a08c8e91e3))) (q (q (w 0x3b42480c1411b0d 0x50453a490b8282 0x160e0a08582921b 0x30a2488c1411b19) (w 0x50437f49138282 0x24560a08c368dff 0x3d1a48bc59f174d 0x5046e849198282)) (q (w 0x175e2eb80ac924f 0x34ba496c1411bb1 0x167c361492f8b3e 0x24ce0a08ad68d87) (w 0x198249bc1411895 0x50406146618b3e 0x16862d080ac8187 0x2ada379c59f0de5)))) (q (q (q (w 0x50436949398282 0x24f62cf89648da7 0x2b248ec59f1239 0x167c4d148e791ce) (w 0x205640a80ac9283 0x2fea470c14111c1 0x2ec405649478282 0xb4e16980ac9293)) (q (w 0x2a6231ac6350159 0x167c4d9494d8282 0x255e60e80ac92a3 0x3ab24aec1411d09) (w 0x5045b849658b3e 0x25c675280ac92cf 0x2b24bdcb370159 0x38fc05649839352))) (q (q (w 0x261e2cf8bb6930b 0x317a406c1411019 0x5040f4499b8282 0x7160a081c483d3) (w 0x1b6a166c1410599 0x167c5eb46db8282 0x23e60a088f89347 0x15624d2c1411a8d)) (q (w 0x5044cf45598b3e 0x16760a0859c933f 0x1772089c1130159 0x167c76b45dd8b3e) (w 0xc360a0830c9353 0xb720c8c59f0321 0x167c60542dd8b3e 0x5042cf88249357))))) (q (q (q (q (w 0x26b656980ac904b 0x39f24d7c1411911 0x5043bb49b38b3e 0x26ee2cf89e48eef) (w 0x32924decbfd0159 0x353c05649bf8b3e 0x276e77180ac9387 0x374a4f2cf0f0159)) (q (w 0x50473c49f38282 0x27ee0a08b4e93ef 0x2b24ffc14119b1 0x393c05641dd83ba) (w 0x284e0a08d149413 0x283250ccd190159 0x14040564a0d8282 0x5d60a081748a03))) (q (q (w 0x3ada38cc7190159 0x5040fa4a1b8282 0xb560a082d483eb 0xdaa13dc14104f5) (w 0x3c5c056436b8b3e 0x5260a08148943b 0x2b2355c59f0d55 0x50416b41d183a2)) (q (w 0x5042cf861885af 0x6d60a081b48b3f 0x90a30cc1411e4d 0x50424842438282) (w 0x2ce0a080b28923 0x8a173c14105cd 0xba405640238282 0x2b607e80ac8283)))) (q (q (q (w 0x212207eceb30f25 0x1cc42b42e99262 0x24c632b877080e7 0x17c2510c5b90c2a) (w 0x91c3354a2b8b76 0x1bd42938e289463 0x222c24288969477 0x211c3f38844948f)) (q (w 0x1a1413e89ae9497 0x1a1628986550482 0x294e4528b110fd1 0x166252ac5451a95) (w 0x18ba2aac59b0aaa 0x3d0c40f462f8346 0x19ba52cc847108a 0x1364319466f87ee))) (q (q (w 0x29967a1882094b7 0x2172538c75d1c85 0x1f8a532c85b14ca 0x91c4fb4a7582d2) (w 0x29fe7418c8494ef 0x20a4541c1690c65 0x2a163e8847d09b2 0x296a547c62b106d)) (q (w 0x1e3a548c82908fa 0x5cc3d8882117ee 0x20a4548816302e2 0x2a5e0b8862a82e7) (w 0x2c4a0b9c1730fa1 0x2e3c5d2896904ce 0x209c270863292d3 0x5c40b9847d12d2))))))))) (q (q (q (q (q (q (q (q (w 0x1f4425287b11052 0x1ec44148171151e 0x2a3e3e8847d094a 0x11f46c4891b1061) (w 0xa0c4a24a99906a 0x2a6441b861d0c5a 0x5ce0b98a8f105a 0x9524a2c1e30599)) (q (w 0xf142b4425586de 0x1bb437a873d19d2 0xf16411882b1332 0x20bc1c4847d0f6e) (w 0x2a3c7228374951f 0x13ac30f857104aa 0x20dc26c84e109de 0x37423e8a970c66))) (q (q (w 0x13be3e8882902e2 0x133c674840317a9 0xfdc1b683b90eba 0x138427588271062) (w 0x18cc3db875709b2 0x208c41586d5152e 0x1f44414817108fa 0x13bc5c783c30bca)) (q (w 0xd4e278835282e3 0xf12277c1690a3d 0x20bc0b487b707ee 0x13ac418861f0ae2) (w 0x20dc54284ef09c2 0x20d432b871306a6 0x1ec447d84a50786 0x5cc40f882902e2)))) (q (q (q (w 0x1d020b8c7d108fa 0x177c5c8810f1b96 0x18742268025034a 0x138441384d91346) (w 0x5c400f881f0fa2 0x1dd46748a2e804b 0x20bc4d18a3906e2 0x1de20b9c6f50e7a)) (q (w 0xb14337864d0662 0x5cc41a8b3d0592 0x208441883f71d8a 0x1fb44158623004a) (w 0x13640b8847d1046 0x1f44270882709d6 0x9432b8712804b 0x2a0a012c7d102d2))) (q (q (w 0x20a401287d108fa 0x5c60858740804b 0x11f441481690c55 0x9601288370fa2) (w 0x305c0b9c9810da9 0xd4e14083128663 0x49c0a8808b0156 0x2a52045c443004a)) (q (w 0xf1623e88351486 0x296c012808b1a11 0x20a423e87b102da 0x2f641ed81528117) (w 0x49c47d84a309fa 0x31ca275c08b004a 0x3424221842b013e 0x20a423e863309b2))))) (q (q (q (q (w 0x136468444ef804a 0x20c42f7840303ea 0x20dc11d8d8913fa 0x5bc410801f082a) (w 0x9423e883509de 0x195c3b2808b1052 0x7d627586d50eae 0x2f6421583db05e9)) (q (w 0x12a42538a8d09fa 0x22c27581f51722 0x1022045c025024e 0x7d6319838b0c7a) (w 0x2b94410816f1206 0x11f441187ed1056 0x195c3898829004a 0x2f40fa8d6485eb))) (q (q (w 0x7c41b41f58662 0x5bc287882109be 0x2ae417a883503ea 0x1bec05e87010e12) (w 0x1fb4415806f0662 0x209c414847d1046 0x1e3c6378e0a85eb 0x20a4012816f1042)) (q (w 0x1e3c0278e80894f 0x359431983f309b2 0x23ec2528835094e 0x20a4012847d05ea) (w 0x13c5d28b3e894f 0x19a275c37304aa 0x113c1ba83ab0746 0x113e01284eb02ae)))) (q (q (q (w 0x36020a1c14306a5 0x5440858741015e 0x113c05189ab0286 0x1ec40b6808b095e) (w 0x113431680251052 0x2e3a051c4d90c3a 0x9426c80a309d6 0x209c3d8891500de)) (q (w 0x11f431988290116 0x28e41487b102da 0x187c5d283e7167d 0x50e5c7849d0a06) (w 0x18b414481a500a9 0x50c12a8a910c3a 0x1bc0b680250146 0x22c41387b1122a))) (q (q (w 0x1ec40b68ef71052 0x11f40458827094e 0x2e6441040559052 0x22e0b6816f0f62) (w 0x1aca051c8291522 0x17bc0e48329064a 0x20ac6c48a950ee6 0x50e41a847d0fda)) (q (w 0x209c251850f00dd 0x50c41b84ff1686 0x1c240b6816f0f62 0x1bec31987650e02) (w 0x11f426c80a30cae 0x15440f8829004a 0xabc50886c88147 0x2a520a1c47d06b2)))))) (q (q (q (q (q (w 0x20840a1883715ea 0x20b2144c83508fa 0x17a423e88311236 0x15741a74353906a) (w 0x20c41fb866f0dca 0x17bc16282c90b7a 0x208c3f6882b0bea 0x1d943668835103e)) (q (w 0x11f448186330796 0x20a40b786570e26 0xc745868966889b 0x16fc15985e90dca) (w 0xd4c36442b38b7a 0xf2c22683930566 0xa240b789030c66 0x20ac41a86570e26))) (q (q (w 0x20a423e88230fda 0x1560518055103e 0xa263d8816d1051 0x2f121a9c1691051) (w 0xd641728c8518ba 0x1e3c0168d0f1042 0xa241a987d11686 0x3ec5e2444d82c6)) (q (w 0xb9453f8c8518ba 0x58c687882106b2 0xd4c3e8444d889a 0x1e3c144844d06a7) (w 0xdcc2298a50889b 0x127669d8c5c889f 0x129e1a98d0f1042 0x3174257cd0f1041)))) (q (q (q (w 0x129c03644eb814a 0xd7441044a782c6 0x13be02f81631a1e 0x58c0848b9500c5) (w 0x13bc03284eb06a6 0x129e1a98163094e 0xd4c0268c85095d 0x317403244eb894e)) (q (w 0x129c257816305ca 0x3cc1ac44a789d6 0x129c0b18d0f1042 0x40c7b48c8481e7) (w 0x3cc68788210146 0x3212051c16306a6 0x113c25544af91ba 0x113e0b184af19ce))) (q (q (w 0x2874490849d00d5 0xac01080a3089e 0x20840b188290116 0x129c01683531a1e) (w 0x3214528408b81e6 0x58c045804f009a 0x3cc687882106a6 0x3ec62e83548117)) (q (w 0x28e1a98163014a 0x13402c8c8506a9 0x2084051808b02ae 0xd4c0b184a71a1e) (w 0x28e144808b8f1e 0x21ca079c17b13c9 0x17ac3a140fb8c12 0x21cc2ea863307ee))))) (q (q (q (q (w 0x3bca144c6570ee2 0xa242cd83930392 0x1de44b383d10b32 0x18ca0e4c6570e96) (w 0x1cb437a4289890a 0x113e587879286a7 0x225a24ec3530a79 0x1fe472144a794a6)) (q (w 0x1a0c326875d0e6a 0x39fa255c2b1056e 0x27cc41c44af844a 0x1ec139864689d7) (w 0x185a277c2970536 0xfd428e450f8b02 0x16f67188cb88b03 0x17ae5d180210211))) (q (q (w 0x191e17282eb0015 0x1c764b781690e39 0x1262323c64706b1 0x12144f547358362) (w 0x754142800a8ebb 0xa6a142c35b06b2 0x144c15786af194e 0x113405a816d06b2)) (q (w 0x14440b18e530082 0xeac23847759ca6 0x222a1d5c06718ee 0x17b23edc7db02d2) (w 0x5a4420810f02ba 0x58c5fb8041089a 0x5740ad85ec8ff3 0x11343fc87d311bb)))) (q (q (q (w 0x2eac0b18bf70082 0x22e2226cd250eea 0x1e9425d8815011e 0xc5444a8c808eeb) (w 0x2841578a4306ae 0x23ec5c788351052 0x21c42dc80a308fa 0x1364546852f0eea)) (q (w 0xdd43c6842109a6 0x14bc2108637151a 0x19dc63d88308f4b 0x25ec41a882d02c2) (w 0x11f405785b90146 0x134c08588710ece 0x2e5a3fcc42108f6 0x42c3fc88371c56))) (q (q (w 0x28c68484d30fa2 0x11f4210847b015e 0x11ee3ba87671052 0x28c0b080af14b9) (w 0x11f428f87130ce6 0x42c09587cd10c2 0x1dd421080a30f4a 0x1f323d2c82909b2)) (q (w 0x134c23d812b070a 0x11ee21087750f4a 0x11ea3d2c42114b9 0xed42b4447b8a5e) (w 0x20bc2b984b519d2 0x266437686f70e72 0x18cc1e584e907ee 0x20a423e80a30f6e))))))) (q (q (q (q (q (q (w 0x20c4376c8231056 0x11f4414876f104e 0x10f440847f98146 0x102c1f04895880e) (w 0x33a444a84f30dc6 0x4dc411882b07ee 0x1edc31983cb004a 0x1d5c414847d0146)) (q (w 0x2e3c03785e50daa 0xe4c76643e18ff2 0xf861f088308ff3 0x103c40c87770499) (w 0x20442d485ef04de 0x1b8c6c48a950d42 0x33a444a87f909e6 0x208c3f6882b105a))) (q (q (w 0x18cc1e58025026e 0x20a423e80a30f6e 0x1b543ab872b11ea 0x20bc41a86f7131e) (w 0x20662058bdc849b 0x50c481c17b0f1d 0x20d431984d9004a 0x20a43b7883707c2)) (q (w 0x50e051847d104e 0x338a4d1c1f51571 0x71c0ff83930566 0x251c5a589330d92) (w 0x1bc47d87b11486 0x20d40a188211346 0x1dbc26e89810d9a 0x1b5432b87b707c2)))) (q (q (q (w 0x20ac23e88270c66 0x4dc05188230fda 0x13ca0a1c829004a 0x290c31889330726) (w 0x4dc411882b078a 0xf2c36a88f5004a 0x11f441486330f6e 0x15448188350146)) (q (w 0x50c25a802511f6 0x93403742b387c2 0xf840a184b50566 0x187c49e82f48287) (w 0xdbc25680250a06 0x1732126c14306e6 0x46c2d588a304fa 0x26643af863d0496))) (q (q (w 0x2a0426d838b0dc6 0x26043db86330816 0x209a08dc6d50eae 0x93440f811b05ba) (w 0x11f40378c030bca 0x28c41187ed1056 0x50c41b83c31052 0x940bb80548237)) (q (w 0x1563c7814304aa 0x20bc6e68ce90599 0x373451d424d8762 0xfa44168571105e) (w 0x1e3c02783f3049a 0x50c41b80250a06 0x20a4051847d0f6e 0x204425b8568849b))))) (q (q (q (q (w 0x209c31986f70e72 0x15c42dc80a312d2 0x20a430e8ce9105e 0x93430f811b08fa) (w 0x50c41b80250a06 0x1bb4413402580aa 0x11f405180250ede 0x1fba012c8311052)) (q (w 0x18b202ac121024a 0x224133411b8bf2 0x22618981510502 0x1b520a1cef71051) (w 0x9c07f424d8eae 0x956052814c804f 0xd32140c6711149 0x3b5437d42b38576))) (q (q (w 0x26c4526886485bb 0xf164988a3e85eb 0xf86159896111f1 0x24921f4c5731475) (w 0xabc18644ad8452 0xaec2428b3c861b 0x15a63378872896f 0x13ba2e6c0d11239)) (q (w 0x12e44b744ef8446 0x44c4a0842e8bf3 0x5ce0b984628c5b 0x2bfa337c92107e1) (w 0x227c4508857141e 0x29b430e80c3114e 0x24841ff8447088a 0x310402083f107e6)))) (q (q (q (w 0x11469046c988d6 0x36ac3018ae7054e 0x1e1c16587a70bfe 0x11ac2c38967055e) (w 0x1e4c02088d7019a 0xa9e02086c907e2 0xa7c364c1190e0d 0x161c18a87990f22)) (q (w 0xefc01e803b016e 0x2de1d88403001e 0xa9a2c3c2cb13e5 0x11ac62080cd016e) (w 0x23b205bc0af0122 0x1d1406746c98d92 0x2443fb87af02d6 0x3342358c410082))) (q (q (w 0x14140aa40cf855e 0x52436686731396 0x106c4098a8b0b16 0x1dfc4d98a6c8293) (w 0x348c170800b0292 0x5262978319055e 0xc4708877f02fd 0x37fc03481db05f2)) (q (w 0x20e20b5ca5f0b1a 0x100c0a488550d92 0x5ac72983190082 0x310402083eb0a5e) (w 0xdc1df83bb0762 0x1d1441c41498076 0x2bc0a4416b9092 0xa8c066846b0122)))))) (q (q (q (q (q (w 0xa9c06780b70542 0x2de15380cf007a 0x22743de8ca30ca1 0x187445288571142) (w 0x26cc4d484450186 0x33e62080410d4e 0x22843de82cb0e89 0x10406188a510ae)) (q (w 0x180c2d782d88293 0x371c3a041db8bfe 0xdd40ed81488543 0x394c62080cf0836) (w 0x10404883bb077e 0x2dc15380cd08d6 0x11ac62080b71d6a 0xabc3a240b78122))) (q (q (w 0x2440648eb50e22 0x260468f8462819f 0x4c00b868b0daa 0x100c05780cf01aa) (w 0x33e05b80910036 0x5bc72980c912dd 0x104048801b019e 0xffc39440cf816e)) (q (w 0x7340928cb907e2 0x215a06ac041077e 0x29b41f980c3059e 0x10c0a7803b07e2) (w 0x2eac0b180031972 0xec0a741498082 0x111c0a441cd806e 0x332421483710892)))) (q (q (q (w 0xa7a06ac0d518ce 0x5c40a7414988b6 0xa840a481770086 0x332421484490c5a) (w 0x33c71280d5015e 0x8a150c091016e 0x1ca151c3bf0cde 0xa9e00180410186)) (q (w 0xa9c25482e303b5 0x49430784d509fe 0x354057841f0546 0x2dc048862d1c4a) (w 0x76e06782a1077e 0x1114151cb310e81 0x2bc0ed842b054f 0x33c15083bf01aa))) (q (q (w 0xb7205bc0b70122 0x33e34583770806 0x11bc04880af0c5a 0x5dc6fc41db816e) (w 0x100c16e895a8543 0x11bc00c81db06ee 0x2de0578091016e 0x1e3c3cf8f430f41)) (q (w 0x7cc0d2826683b7 0x1ea216cc3150626 0x235c3d087a315fe 0xbe66b688d085c3) (w 0x118c3d384850f35 0xc6603786fb0e02 0xbd617a89b11071 0x542282c1511a49))))) (q (q (q (q (w 0x253c0bf458b888a 0xe8c08489e51c6a 0x13fc27e83f1074a 0x10ac0a884c71712) (w 0x3a41ac417f8b16 0x2e8c4b985e28c5b 0x118c23e810905de 0x10ac37d85b30e02)) (q (w 0x49c1f889ed13aa 0x18b40bf8889099a 0x2bc65c8d250b7a 0x4406b806f0806) (w 0x24406d80190a5e 0x329a0bfc163016e 0xa6c2decddf090a 0x144c38086af08c6))) (q (q (w 0x42453682af0df6 0xffc2218449088e 0x37fa316c4031242 0x11242f5c1090bd6) (w 0x11f40b946518886 0x100c05785eb02e7 0x35c008816300de 0x15a376c09101b6)) (q (w 0x3ac3d7c00703b2 0x19441ba86ed014a 0x1b41dc8a2d041a 0x5fc31683f100ce) (w 0x1bc05781630116 0x64008800301ae 0x5fe05b809101b6 0x8341ba80a50f5d)))) (q (q (q (w 0x19c03683b9145a 0x1124075892107e2 0x18b600880190006 0x19c036820d0bd5) (w 0xffc0b887288bd7 0x5cc2f5465187d6 0x100c057862d0ca2 0x36c00880d700de)) (q (w 0x5ce0bf80b70122 0xc54751848500e5 0x9a44a987e88bd7 0x14b461e8313090a) (w 0x27842f5861d0b72 0x195432986570eca 0x1bec38084630a26 0x21922f5c06f0806))) (q (q (w 0x36dc28a885d0966 0xe7e32b874b073e 0xbd41cf8cb50e81 0x150c22583131342) (w 0x180c2dc86290b5e 0x1c0423185eb0bfe 0x131c32b86fb0e96 0x1bc20183f1099a)) (q (w 0xa9c490439f8006 0x3bc0bb839f07d6 0x2bc0b9817d01e2 0x36c00c801101ae) (w 0x5ce0bf80b70122 0xb82153c8890545 0x8a1cfc17909fe 0x60c284844b803e)))))))) (q (q (q (q (q (q (w 0x1ca426a836f073e 0xfcc1f589d5054e 0x12143b88742854f 0x18ac32b857309e2) (w 0xfd43ca879d0f52 0x1ea21cfc7890f42 0x1e8c1cf87a10ea2 0x15c2a1844b0f36)) (q (w 0x1bc20f83750712 0xe7c16c8022873f 0x1ea21cfc0030306 0x1e843d38573118e) (w 0x1d2c24287a30b32 0x15c2a18657134a 0x1e6c46b841f06ea 0x17fc74989a480af))) (q (q (w 0x5e43cd80570c52 0x133426383b9073e 0x3c407782a707e2 0x6406b806f015e) (w 0x5fc05b809101b6 0x113c75140f182e6 0x19543c782d90b16 0xa8c2898a6d099a)) (q (w 0x110c22484450c3a 0x235c215862906e2 0x15c23e89a4854f 0x1e6c26684c707d6) (w 0xb844c1831880af 0xfc41f98401074a 0x1bc201837500ae 0xf741514057883e)))) (q (q (q (w 0xa9c02b83b907e2 0x2bd414d40578006 0x144c357878f16b6 0x5fc0b980f100ae) (w 0x36c00c80d7015e 0xfc200cc0b70122 0x23bc431405793aa 0x5ce0b1850481e3)) (q (w 0x118c4c585bd0539 0x144c11d87010d5e 0x29b4297873f0df6 0x10bc223837100de) (w 0x2bc00c8c670852 0x6605b80910806 0x1e9a031c06306b5 0x29542a188110c0a))) (q (q (w 0x1cac3d081db0a4e 0x6c44bb81b10daa 0x1e7c3c785130d5e 0x2bc337817f8f46) (w 0x11bc23580b70806 0xa8e00c84210832 0x11ac20180af02fd 0x9cc03f869e82ff)) (q (w 0x1d0440885ad153e 0x208c051882f19d2 0x1ce436a87570fda 0x2dc0bf42a78dee) (w 0x29da0bfc0190842 0x1b9c3f98527153e 0xb046ef42e18e92 0x6c42dc87c10bfe))))) (q (q (q (q (w 0x36f414e85ab055e 0xebc2a18a59048e 0xb6417080110196 0x1abc39587570e72) (w 0x144c36a86f7054e 0x100c057817f1242 0xec4237846b0122 0x10641dc8375099a)) (q (w 0x108405b82a3077e 0x1b2440f417f8032 0xa844e542a3904e 0x73402b42a7853e) (w 0x17b45fa40578542 0x15c6e387db0982 0x73615381630146 0x29b44a685450ce1))) (q (q (w 0x210452c88490c3a 0x28c2f6883f108a 0x1cac0e6810b02c2 0x1bec36a86530e12) (w 0x100c057800301a6 0x112404889b30efe 0x11ac23786a7088a 0x73605b801902fe)) (q (w 0x149c36a82471a01 0xb863a486e70fe6 0x1abc18cc97706b9 0x6c40a7851300be) (w 0x321c5b08c9f1ca6 0x28c0b982e10196 0x112420180af02c6 0xdcc1e080b7088a)))) (q (q (q (w 0x64235846f0d4e 0x5fc04881cd026a 0x1edc3c18cd680bf 0x284c30e8a6d1f4e) (w 0x32c1f883f30e82 0xb843f74135815e 0x7341e0805f026a 0x2444d9877f0806)) (q (w 0x11bc353844506e6 0x2dc00c817f08d6 0x1d0408582d880bf 0x17c05b8091015e) (w 0x327c0318e52826b 0x58c06583f1164a 0x1874572887680c7 0x1c7429384b91022))) (q (q (w 0x6740cf896f0dce 0x18c06987490336 0x26cc20183c1026a 0x111422483730122) (w 0x5fc235846f0d4e 0x15a031c0b70032 0xeb476041358246 0x1f8c1d8874b07e2)) (q (w 0x350425f894d1672 0x187409a87db13a6 0x1c2432b81631db2 0xf418a41358df6) (w 0x274a0b9c7410216 0xfc41f985210c3a 0x195c38989c702e6 0x180407e41738e82)))))) (q (q (q (w 0x3bc0bc829b0a86 0x15c3c78b5b03b6 0x1d0408581730542 0x1b54357872b026a) (w 0x18c00180d30a26 0x26cc224844500be 0x24420180af0d4e 0x5fc237846b016e)) (q (w 0x2d6c6aa40578032 0x1abc17d878f0f2a 0xa8402fc5130e82 0xc06980af0246) (w 0x18e02b8091016e 0x17c337803d1b15 0x5fc0578063007b 0x6423780570836))) (w 0x63816e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220456510832658),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,80274013634694),(9,16711606407),(11,117660295028871),(12,14363025559),(13,963870935370252352),(15,139102583791803),(17,837755302261817366),(18,119309226369078),(19,55616823422429918951276679),(30,36225763246255711245153672779738120214),(32,1581239),(34,1121499123901980838),(40,12282028065),(42,8080493645739030790198),(43,14161207411),(46,9298280512273448853676),(47,6899902017872041607190),(48,71334740848004539675189385),(49,66498705447059863419052064),(55,14362787926),(57,1135012671696666656),(58,86448526675474819022266387),(60,2312442300355490579888528234397719),(64,30226576958603994689978395),(66,106115422945458),(67,819738702582046743),(68,66497819980831275630149747),(69,100065826226209),(76,64383048328715367900954771),(77,122105677195626758332022818),(80,36574286124867380446691360),(81,12214255649),(84,12987052816778656350240),(86,1017933376915390550),(89,309519165923802810023391191074),(91,14161469591),(97,136351723864161),(103,963886332090204182),(106,64685316767195107609894945),(107,117659959230615),(108,13577312604388663763017),(120,708176663915698833779585720342),(121,7121285471904203939954),(122,157240296472602),(124,118211594346631),(125,4612212999513684181024),(137,12550856818),(141,1103501218133999731),(142,27203266172774358056132626),(152,66498963696978244131782802),(153,12886384817),(158,5792971277609987088524),(159,106114348982425),(160,1121515066619011186),(161,9297978718315480530976),(162,941338644052091025),(163,136902151151792),(164,981886983012089878),(165,11437526291493953937430),(172,74960263567918360487796791),(176,157232310468630),(178,1134992874849968189),(181,864793386929291296),(184,10402136086),(186,35736879628313),(191,14698569879),(194,80273610948643),(199,136353804058713),(200,864754907847589938),(201,98416089710726),(202,124804368777350),(203,284383374490720373382679385148133515967118628992000034),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(211,194621209362531),(217,1324114369164148775),(218,67959316865511071794822338479277752352),(219,12215189671),(220,11275657350),(221,12215181446),(226,3568508561317665567577734331429801237579767830),(228,170160127251588877270725039001252483317792),(231,968375087236694169),(232,76171477238713925323776114),(233,963853890657984601),(238,1139547609419292786),(239,128102769434758),(244,17780452848009836217045239751548026898),(246,1342130966965354539),(248,12483657899),(249,11544125578),(250,164715775270654772721044123433514182131744),(254,7383589410300383460056998363881504),(257,2398342472750273396758),(258,32946549336235423377457186),(265,1116978477884399644),(281,76472601843925067599593628),(282,11585073224685896048666),(283,12886352016),(284,995415928333795526),(289,168799163856272483143475468785030770507810),(294,371),(295,11289920813158069854226),(296,4206154918270511505435),(297,76169410843047363365789728),(298,6678442016945235763340),(300,102816485367922),(301,1116992773347344471),(302,102816619585650),(303,100617327632498),(304,102816350888050),(305,837769598330101906),(306,124258908258418),(307,819754100241612915),(308,1117010367815032890),(309,837769598262722675),(317,1393959929221801902705929776795895486736629794),(320,1135043460169924701),(322,869289296821133451),(324,544988887400505376),(335,10552519497144875614230),(337,539798078894022058797917536278),(338,1139531116342124698),(339,47524363519221623685128557731665674262),(345,11806461178467179749408),(350,7505387883296789250697935456788507),(355,109414686451030577359183970),(358,58830449360938),(359,1116998266073391137),(361,990912328974811250),(362,34155991763780352531103776),(363,170161124192880507379636556270046649131042),(365,1414228696466415675),(366,47834259308566),(371,74960116115547565909753888),(372,864793393506418749),(376,563013732679901244),(378,1135012671697158205),(380,1135043459901522009),(390,6751778579394756608026),(391,7121285483449277431961),(396,93698872256067711965380630),(408,517963990832963606),(412,1000293334364073784938147889181),(413,1393961290849851801629038911756614519897735200),(414,1139547061542723736),(421,1441214007528095800),(422,1441187618913452064),(423,1441187618913386528),(424,1441187618644951072),(425,359),(435,179227241062471),(436,4612231017211802509372),(437,1666451723256750181),(438,14794739153262386675778),(445,179226167279687),(446,179227241021511),(461,118211527385238),(462,1396146674501820438),(468,986406526094942232),(469,532377693172994132397702389900),(474,181425459003467),(475,3911160149773751246920),(482,563012083009683516),(487,113643491678320666228826199),(488,15200626076826045120544),(489,76170370280882236046180384),(490,923349534779777160),(492,1932094823784398907),(495,1139547609016713330),(496,299610809352780439751368302624),(500,4612203994514123972650),(508,30226687643574785622474818),(509,282280555275775397087943393303),(514,30226503189645946920697890),(516,117269494288334069109948482),(521,106390084357094681826557981),(522,120409074057373),(523,846853145309220564801958363154),(525,118211795902578),(527,120410819158130),(528,120410953375858),(530,118211661160562),(531,120410684416114),(534,981901281160478835),(543,247616118186611489771324923925),(550,139098690838561),(554,7932784578557020217368),(555,9335020892325443477618),(557,287),(558,203417369329699),(560,1540279456911474758),(561,1540279456911474710),(562,1540279456911376406),(563,26297162157928486757777430),(569,7933045819780329840787),(571,968389381894357081),(573,986406528108871734),(581,1540297598853333017),(584,309517352276665844811805638690),(588,105559962165281),(589,2434136767347830231678982132613144),(590,57181517660198),(595,104581233963596472277155899),(597,276899572657911084732245871725231149004965029429477410),(598,11142342383907673399338),(599,3991996744684384869592983271290146467577380898),(600,62476231120297846563851675032787419202),(601,563013732679901276),(603,36574175444400187866800160),(605,1017933926738837618),(608,1558296054712647706),(609,1558296054712582170),(610,1558295504352788506),(613,47832447057946),(627,1414163272303001629),(629,7084387426824400338976),(631,3456774776863756685964740366957459027892944930),(633,2515266406971510306941989988876316),(640,139102516387954),(645,563013731606028348),(646,3579082725447983906838),(647,14020088496555383291949),(648,1139516818797633560),(649,432),(654,1585320401323098192),(655,1585320401323098144),(656,1585320401323032608),(657,757653760826863226768471777298),(658,311),(660,194620672491619),(661,194621209395299),(662,136355885244595),(663,227),(679,30239925518358),(681,1121502420288675873),(682,61146921975065661993044060364001869858),(683,891425031574052344718489354278),(684,1067465274423689331),(686,1012665177679282912195445588002),(687,9298276011418036207676),(690,864793393506418736),(691,62129386946608),(692,153824247165833034845174636128386249146400),(702,20771641890461717135250478100144996385),(704,12987016787981905887309),(705,517249969260297448407461202620828797698114),(706,4103505916690493054526937070523963172245274690),(707,544971293066526745),(711,16643866729),(713,4612231017210795745367),(715,1657386792527921232),(716,1657386792527921200),(717,1657386792527724592),(718,4612122917624860860448),(719,65894352893423178737778710),(720,1017933924591100018),(722,16980025523),(727,134704335839346),(728,134155586912370),(729,134155586650226),(730,134154512908402),(731,11585118278275161350194),(740,13724918087124272185396),(741,931043344219167655751412285492),(742,981902928548782195),(743,139104933027954),(744,136905641074802),(745,13208706492833760591930),(746,563013732344275036),(747,16980025458),(748,986403780538114187),(749,83016886444082),(750,1135043461982658675),(751,1117027411990839411),(752,1135041810500321395),(755,626446022704158281875865084041),(758,517946396431826966),(759,1693419988130267224),(760,1693419988130267192),(761,1693419988130136120),(762,1693419987324829752),(763,108208048306936699987476518),(764,864771402066083873),(766,9334597490181950144537),(770,1121523865061097589),(775,120409946300555),(776,842271545871089778),(777,1711436585663037500),(778,1711436585662906428),(779,1711436585126035516),(780,544988887064903712),(784,111829881547431942942285874),(785,1585320401054597152),(786,9335043359741414219832),(787,986406529451376754),(789,563003285641101341),(791,139104932520117),(792,13872496542212319518776),(793,53332488683552),(794,1042382087290659613793833115686),(795,1017933926604423282),(796,1441214007528095776),(797,37783396411922745173442592),(798,213859441066002),(799,9298276030116244635762),(800,216058464321554),(801,218257487577106),(802,14315123789751604543522),(803,869289296821166219),(804,222655534088210),(805,224854557343762),(806,15089887040847405711394),(807,3449143),(809,3514655),(810,3547451),(811,413),(812,1067464173972308107),(815,14462634693044667080722),(816,864754355071877158),(818,3449113),(819,3514649),(820,3547417),(821,30790016974870),(822,3416349),(823,116561790156945),(825,3383583),(828,2312442301262406305528384630046738),(829,1121530462063755417),(830,3579064711049474424854),(831,14499591230488700059682),(832,29319845736440270149648410),(833,14794739135668052885538),(834,517972786523103285),(835,3187043),(836,120960977158283),(837,14362820694),(839,118207567044691),(840,3186987),(842,2515308503280075520234416035397666),(843,48384350666807),(844,3481903),(845,3547439),(846,282280554095039643588122443794),(847,19949416089176902293798930),(849,3350835),(850,130873119749151757940604950),(852,120960977617035),(853,950359589014364275),(855,3547447),(857,2028399433919380983149711151349784),(860,3383611),(861,3416379),(862,1139534964968824946),(863,13208337187767570735142),(864,14020088512500852293692),(865,13651725657998325841970),(866,2515266397298923014271456770277404),(868,3357676757270472687638),(869,80273610948709),(871,37783101309053562094321696),(872,4612231017211466883163),(873,542278793642921171429886263318),(874,420),(875,3547457),(876,3187015),(877,247617327665806401165731299357),(878,3252597),(879,14647165200672710262850),(880,3318099),(881,14942313105852063088706),(882,15052993570294320398402),(883,80273610948710),(885,224306144018503),(889,7785363769251503063155),(890,424),(891,416),(893,428),(894,3383639),(895,284755528881373903497283764246),(896,3514711),(897,52174511276858908223245567086349860904),(898,3383643),(899,1292583126337929242),(900,3514715),(904,80273610948720),(907,9298023790046486437952),(908,76473745564587181741637746),(909,931043344219167655751412547668),(910,702641815480746017),(912,2312442299146564760276648040136722),(915,36574175493948582075613232),(916,986403230916870298),(917,3449191),(918,3481959),(919,2957639),(921,32438948806682),(922,864744458460389409),(923,124259646742642),(924,3416427),(925,8338874179505261527154),(926,3481963),(927,124259109585010),(928,2147696662),(929,517249969341432039186687935647780430217282),(930,62126769504288),(932,80273610948714),(935,1135043455740772441),(936,563012083009781840),(938,3416435),(939,3449203),(940,35063091916325800731099158),(941,15906513073),(942,4464621029226963460152),(945,11806479192865622130736),(947,986407080079966322),(948,1288077325875019802),(950,117657945587801),(951,563003285842886688),(953,563016481593065532),(954,8338914727845095194738),(955,14020088509751536082989),(956,35738154827808),(957,2547999),(958,9003029041347177382002),(960,124259378307186),(961,563003285842821152),(962,972895730502099058),(966,986407080079990898),(971,1121516168412733555),(978,986406525961560178),(981,1017933926738862194),(987,53332220182560),(988,282270278373169392027443617817),(995,1121520564580032626),(998,559615093345517799776568885302),(999,1368201),(1003,121510196109427),(1004,7516725281),(1011,517972787932479526),(1015,819735405792378934),(1017,837749804301860922),(1019,864771402066083904),(1020,13208332681419567013961),(1021,9298280510623979987059),(1023,981864992377716826),(1025,102814673166450),(1026,98968060395688),(1028,13960265803),(1030,1441187618846343197),(1032,63779392733266),(1033,1139547610090455154),(1034,124255217016946),(1036,846849518568709254457613541448),(1038,9298028294199628144764),(1042,63228898705446),(1049,9298276030114096889970),(1054,6863013036624933077107),(1061,292766414593589277),(1072,986407080079450226),(1076,34760307054594133097775138),(1080,1099002568590942322),(1081,53332488618016),(1084,139104932954226),(1085,4464580488031405129753),(1086,1139547061005746291),(1087,1139547057247584371),(1090,9335169510015111487603),(1091,68727262249052),(1098,517967839459205205),(1105,32989308665882),(1111,1049459124130234482),(1116,986406526230118514),(1120,58827899101234),(1123,139104932823154),(1126,1139547609419415666),(1127,1139547607271710834),(1129,8338910223695174844530),(1130,100614307520609),(1131,12886081585),(1132,64986551913254707258335368),(1133,196819561537571),(1134,63225878470689),(1135,123314123386405015691821122),(1136,292766964819116057),(1137,136347026006112),(1138,136349643227225),(1139,8080642278820318175346),(1140,12416630951),(1141,136349643309145),(1144,517972787932512298),(1145,3221569574),(1146,3449209),(1147,102261024579611),(1148,12987052816778924843040),(1149,119311441690777),(1150,307042983687456028022492430370),(1151,3689736170494453416007),(1152,3579082731498989117472),(1154,13872496542763753201752),(1155,119859250511899),(1156,2892063),(1157,206716307021912),(1158,436899197539819542),(1159,12550815916),(1160,436899196801646618),(1161,32989308600346),(1162,53332421566489),(1163,842273197957398643),(1164,13873068538399537184824),(1165,544999334170386520),(1167,544997684231667760),(1168,14228791441),(1169,3547423),(1170,1360143716006101034),(1171,517946946456313882),(1172,1441214007528063008),(1173,981870488190722141),(1174,20605488388512722794080815482061471776),(1175,6863017558368784285811),(1176,381),(1177,66527433523256),(1178,108205613165563492789141574),(1179,14020088505352482938909),(1180,50031738748950),(1181,9664208929),(1183,120409074098323),(1184,986405978688807027),(1185,11437526296992653131814),(1186,94015425626186),(1188,68312278770055771986509938),(1189,842273746907775115),(1190,50583642456090),(1192,9298280530967361290355),(1193,1288061931168702486),(1194,1121523864993988761),(1195,842257801975742578),(1196,869297544836251801),(1198,517964540790104090),(1199,3514721),(1201,30225580726326077036003368),(1202,108205575988324929412849734),(1203,35737886392352),(1205,1292566082363932698),(1206,1134987379708313724),(1208,76473745587107379573063794),(1210,139102919434394),(1212,50180385245267462592258009073000398866),(1213,1139547610090717298),(1214,100062403944471),(1215,2066283055127843782678),(1216,3449175),(1217,1139547610493419634),(1218,1121515067424546930),(1219,1103481976277581939),(1220,139103053766856),(1221,1117010367546597430),(1222,563003285104230429),(1223,3416445),(1224,75263602133733207933354120),(1225,102815948316811),(1226,1116998272918749241),(1227,2434136759790973803798492227059736),(1228,14315123807345938333762),(1229,517946396431958042),(1230,74960522101592658541912216),(1231,48384350666774),(1234,66194370657973198062354454),(1235,136903627563161),(1238,9187464955233519591538),(1239,63779392602162),(1241,1103501769634365555),(1242,837755299443515453),(1243,1134992875118403645),(1244,13208413754460270542886),(1245,76472712537912401219207283),(1246,1121520566325100658),(1247,8080637785666051260531),(1248,7718330464),(1249,9335173996571838972018),(1250,116560246309013),(1252,118211795427475),(1254,7895909108658951888924),(1255,37783101318056363772248104),(1256,3481969),(1257,138553096110173),(1259,94907539848284712645083162),(1260,1116994424628682904),(1261,9335174016363585175666),(1262,1139531116678127770),(1263,6494024117452704669832),(1264,936842740469153928),(1265,119858981978151),(1266,869297543158382706),(1267,65289669010057027776749704),(1268,102816753819802),(1269,544997684231733304),(1270,7121280982050149761170),(1271,30225580694794831592177682),(1272,32342455320772237928497170),(1273,35738154893344),(1274,13872496542762679066649),(1275,58827831918618),(1276,1116998267818156087),(1277,14020088509751939129436),(1278,13651153631026661179442),(1279,1116992773347344434),(1280,9298145413631751454874),(1281,1116976274834137143),(1282,1116994970223206443),(1283,1612345298024710199),(1284,66195551420748845068066905),(1285,14020088509751603503133),(1286,96723216019022085041291296),(1288,16980344949),(1290,11437801047360073637938),(1291,1139531116342493384),(1292,1017931725836279922),(1293,58827899101210),(1294,968391028141899890),(1295,990912328639144083),(1296,134698563764284),(1297,31133529501157608820891666),(1298,11585073225236054728730),(1299,7261360160768999016161786257309768),(1300,837732759723499571),(1301,13872514559911175979064),(1304,517946396499173398),(1305,63229435666531),(1306,62871669612204502599942280),(1307,108208048433055081740124230),(1308,1139547609688015048),(1309,517973337956999210),(1310,9664208945),(1311,14020088508102268911676),(1312,9335038907827155951770),(1313,1116998272919207993),(1314,118761685852310),(1315,1117012560395837527),(1316,13577366650333239574576),(1317,837732757307605030),(1319,118211594215559),(1322,108203325485551235583762470),(1323,70125667395848190443806784),(1324,13208706526370006368314),(1326,118211594076295),(1328,864793390217691179),(1329,121510196502728),(1330,13208733547967770591296),(1331,842259452384034928),(1332,105560834596928),(1333,3408064),(1334,136905573990600),(1335,102816619380883),(1336,990463861641951598581708652594),(1337,100617260548230),(1338,85769021300769),(1339,517972784979566618),(1340,118761685672083),(1341,9335038905077034336289),(1342,121509995135131),(1344,12618090910408166268998),(1347,118211594494102),(1348,995408229403074696),(1349,954879131560116373),(1350,120410617782426),(1353,534854175943384603354314457224),(1355,563003285641076761),(1357,563003285842837578),(1358,981887535050621074),(1360,13356005721448725102666),(1362,134700644655253),(1363,106115221397657),(1364,12765709902292852490266),(1365,477423346976571410),(1367,3209985700644520198170),(1368,4482848325663525781442146834940040),(1370,11879637126),(1372,103371201177185291808202822),(1375,55616491349509745386070151),(1379,118761685926023),(1380,1558296054712647739),(1381,1396146124410372123),(1386,824242854582894678),(1388,2515308503280075497729613917339700),(1389,13208413754460270772294),(1390,3394610782212584636438),(1391,1396163716999209010),(1393,1414189112973811762),(1394,136902150955161),(1400,1121530461929537689),(1401,986403780672577675),(1402,12953321529),(1403,11806425149669825052697),(1406,13556654151),(1407,563012083009585200),(1408,1819518574713471015),(1410,10551947485560401297437),(1412,123617277192009961460531234),(1413,869293696008462448),(1415,544971292731113504),(1422,1288082823701569558),(1425,846816881224440323224990384150),(1426,10201727009),(1427,139102919499930),(1428,105560230600737),(1429,1139544860774793372),(1430,12885770273),(1431,3763460089247011454994),(1433,119859653066785),(1434,562985691509030944),(1436,1558314196654506013),(1437,12550619187),(1438,36574175444400737622622240),(1440,282280554095039643588122443799),(1441,139103053611165),(1443,70427898814747242860322966),(1451,972895730301067417),(1452,12550594707),(1453,12214992935),(1454,1378133375638200343),(1455,916177787583101432530488442964),(1456,10201382945),(1457,118207567044679),(1458,1630361895557636173),(1459,13577366650333038387277),(1460,114852565094406983399596124),(1462,1396214294534086678),(1463,990894733097410699),(1466,11437526317883373985814),(1467,14161502355),(1469,8389501024),(1470,13577348635934797389872),(1471,118761684885527),(1472,563012080190840864),(1473,6641625096038661234721),(1475,118210990121095),(1476,121510733349021),(1478,30225580726326077035995175),(1479,136903762043084),(1480,136903761952921),(1481,1121502421899804825),(1482,14832836817),(1483,12987070831177165439005),(1484,136902150979737),(1485,1121523865061171353),(1486,11806479192865622130720),(1489,869296444452053127),(1493,12886179873),(1495,972895730300797011),(1497,64987289796530653948436616),(1498,65288746528717261354746001),(1500,7674534665130150518817),(1502,16980541533),(1503,1288059731944095769),(1505,11031603344631304355874),(1506,6494033124652764766344),(1507,842272097908900008),(1508,118210050842771),(1509,12987070831177367224352),(1512,139104932790485),(1513,1139547609419579592),(1516,986399382491603098),(1517,13651153627726985224245),(1520,4381461043096104420541146531512456),(1523,13208413748962376736809),(1524,93696068076206599713513494),(1526,106115221397649),(1528,297140974714950986839901093940),(1529,121510599155912),(1531,869297543158374545),(1535,106115221364842),(1536,9150449853955188408377),(1538,10551947485560669921312),(1540,106114214731921),(1545,130306759286922),(1547,12618090910408166268950),(1552,119859250593819),(1553,1121502421430042769),(1554,1139547609419415733),(1557,1950089428668301334),(1559,8117553796211801292946),(1561,1116998272986169441),(1564,2535600817311215543840439949131810),(1566,13873068541702501728352),(1568,118761685704839),(1569,262473513614047507931055063074),(1571,11437499272096353927190),(1574,2535600816102142132265419658395682),(1575,1842008535437951003),(1576,11806479223652350337056),(1577,114859759342597481028821024),(1579,1824007881293578267),(1581,14905419607257672720418),(1584,120409073991837),(1586,8117436673482283974801),(1588,120960977551507),(1589,12953452577),(1590,106115020095641),(1591,106114483224721),(1594,28723388481),(1596,990879889489027212),(1600,11879669898),(1601,12550750355),(1603,118211460284551),(1605,1139531116342476954),(1606,121510599147718),(1609,11437499272096421175334),(1610,445884953365118994),(1611,128107534688406),(1612,777520040665260331767880409137),(1614,136355079970966),(1615,10470228001),(1616,105565598990369),(1617,16912326752),(1619,12214599719),(1620,11585118260682304167978),(1621,1360149214235279398),(1622,128107467563142),(1623,119311374540934),(1624,981884784526180375),(1625,1540279456911474743),(1626,102265051283483),(1628,12886081569),(1629,562985691509047338),(1631,837768498281513018),(1635,28723617905),(1636,995415378779332754),(1637,139104596877450),(1639,139102516502666),(1642,12214730791),(1643,9150566928848098377817),(1646,224308023312483),(1647,837753100084658209),(1650,85769423691809),(1652,100063276458038),(1653,869297544769151130),(1654,16980541612),(1656,7969961829223346929810),(1657,9150404814658366873633),(1658,136905573728423),(1659,990912328102027403),(1660,842273747645841542),(1661,13577348635934797389889),(1662,65289410557456870878118033),(1663,12064621012759039246370),(1666,136902151110825),(1668,990912328639144093),(1669,9187460452737296728210),(1670,1630362445917470779),(1672,30225580753346025398485010),(1673,981896331680506002),(1678,136349643120727),(1679,136353804386393),(1680,134704335896755),(1682,10470162465),(1686,2028404388097574244851605074886688),(1689,896308694488260742),(1690,819740898048262171),(1691,6491138615640113003696900110884896),(1692,75263159357832243644145800),(1693,106115020071065),(1696,138548935098401),(1700,4206154918270847049755),(1701,13208386729564038815782),(1702,106113677443100),(1707,896344757853309730557782392874),(1708,1116958686003912803),(1709,1135043453861634153),(1710,12953518113),(1711,626469295559329643400231010401),(1713,1116991675178483832),(1716,102816619405459),(1717,102816283811987),(1719,563012083009732650),(1721,4612208498113751294043),(1723,990897481473687585),(1725,124806650757288),(1728,9150553451042148909206),(1729,136352327729185),(1730,139102986543307),(1732,9150404784419448447030),(1738,1842008533760188443),(1740,562999985562935328),(1741,1116998272918880313),(1742,7305743912039919829127),(1747,995413729243398294),(1748,544999333096251417),(1750,114362766925959),(1751,96718677800160054364004384),(1753,544997681681326112),(1754,120410617364555),(1755,62126769537056),(1756,181434116046923),(1757,968375087236694151),(1758,11437499272096421175318),(1760,810742502202212376),(1761,98967590600810),(1762,98967590625448),(1763,119859250954267),(1765,117659959230487),(1766,102266795638827),(1767,98967590600800),(1771,83566575018007),(1773,98967590600806),(1774,1630433370859986986),(1775,136351656640551),(1779,1396163716999208998),(1780,65289410679054060817121415),(1781,94909974863554933334474802),(1782,3394610782210772647958),(1783,6490985157319089344654892337651744),(1785,11437373171306787553299),(1786,891425033308082321392344514600),(1787,968367938397724810),(1792,13356005721448725102651),(1793,7674710320360367202444),(1795,123314123386405014953541657),(1796,122408351372412926619615298),(1798,19940793260981850140194676532354359330),(1799,91284894117785883143143462),(1801,123315045737123898500644930),(1803,6863017558368784269427),(1804,869294244153655329),(1805,106114885968032),(1806,128107534418070),(1807,123617129618052973334986786),(1808,11289920815357093109783),(1809,6899802945829683224716),(1811,50180425894265383714990096123265630242),(1815,1360118426768850985),(1817,886456349480706750497300078634),(1819,14362001441),(1820,544988887400505424),(1822,1121514518809354390),(1824,4239479217460481894408915371786376),(1825,921139219441970303187357696050),(1828,13872496542763753201720),(1829,1751936542890541083),(1832,138550948364331),(1833,12886147105),(1834,1396182408629731369),(1835,1103450635766685788),(1837,106113409359929),(1838,1751936542622105623),(1840,136902151151776),(1841,262474119626695491017844785186),(1842,7870322672226120327016601966919714),(1843,4125806661722910743014263376384913609589063714),(1845,1121530461929758904),(1848,950361788171845811),(1849,16980582581),(1850,13429788193594314154028),(1851,8117382631936224346265),(1855,487304290122605574901487157182466651111458),(1857,8117346603139205333137),(1859,4612231007314721300512),(1860,11437823583498474553399),(1861,34759827313132582266470429),(1862,13577366650333239574593),(1863,7969808679346279465096),(1867,8707705472689860870283),(1868,15827824379233628250182),(1870,12765664862997775466522),(1872,100065222516759),(1873,11585690321747621150840),(1875,102814673117323),(1876,139104932815061),(1877,1414190210337841178),(1879,12765664863547799822362),(1882,828762946549137542),(1884,1116998822540869784),(1885,1135026962529263709),(1888,119857237327899),(1890,123314123386407213708361757),(1892,85772108308513),(1897,981886985562406939),(1901,7674768860558251925640),(1902,864787894874734625),(1909,8117346603139205382289),(1911,199018785882147),(1912,1288079524898250777),(1913,20771215915288153484462613428554760226),(1916,96723216019022082289926176),(1917,7674750846159474008204),(1918,66498483964537087903039633),(1920,66196547657538609962229900),(1923,136351925076011),(1928,842259452384034912),(1929,1612345298024603689),(1930,7674566196924947456136),(1932,1612413468081176614),(1933,102262299713594),(1934,810742502202245148),(1936,139104060399773),(1937,98967590600816),(1938,33853022344527157685223464),(1940,62871558931740610635374731),(1941,1135026959979126877),(1942,11142315362309506523184),(1943,14942272563558670942235),(1944,1396214294466838550),(1945,2028471241696026172677569921589257),(1946,108203325485551235583762487),(1951,98967926169768),(1952,837755299107913761),(1953,13208386729564038815799),(1954,1121523864994062489),(1958,106114684493969),(1962,12483166251),(1963,12148154512),(1972,106114483200145),(1973,981883686357368922),(1989,83572548182049),(1991,702645112270495777),(2003,1135026965348057115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572876 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3945b7841b0079 0x5fc23780af00c6 0xc069801900ae 0x298a01ec091016e) (w 0x19bc02181771df6 0x106c02f80639242 0x4d62e78a6c81fb 0x141c1dd866f00bd)) (q (w 0x5fc057803d01fa 0x6423780570836 0x24405b800301a6 0x371c0318148807b) (w 0x3c5202fc41b0e82 0xa9c14f80e501ce 0x1d04329810b1b8e 0x522072c0af0df6))) (q (q (w 0xf402f80e51242 0x15c20d817f015e 0xc069801908de 0x1ea201ec091016e) (w 0x1e743c587a10166 0xd5202fc7910f2a 0x4c430f80e90eb6 0x3a602f87a281cb)) (q (w 0x248465c8d2501ca 0x6402b841b02fe 0x58c048800301a6 0x39605b803d0146) (w 0x6c414d82af154d 0x1abc65c8d250f3e 0x3bec1ba40fd8a26 0x5ce33783bb006e)))) (q (q (q (w 0x106c05780e501fa 0x34c00c846f00ae 0x28c0b180910006 0x141a072c0b7007a) (w 0x18e33780630776 0x1c243c88ac90f31 0x39426c80630df6 0x15c20d817f0806)) (q (w 0xc069801908de 0x2792031c091016e 0x58c65c8d250246 0x3f6490817281cb) (w 0x58c07e80e500c5 0x24400180d3007a 0x15c20d846f016e 0x32c592403d8032))) (q (q (w 0x2bc0a44063801e 0x6401e806302fe 0x1ee414d40e58122 0x6c43ca8787053a) (w 0x144c3a086af0f1e 0xbec00780cb0f3e 0x244057806301ca 0x6402b803d016e)) (q (w 0x39618a82a280c7 0xc0c137883b04a1 0x249414e829b0d4a 0x1abc08580e50362) (w 0x100c28987410d36 0x42c383816081cb 0x223c3648845062a 0xf6c034821f01ca))))) (q (q (q (q (w 0x321c4f083b10782 0x2dc20180af0022 0x18c490803d02fe 0x39600c80570836) (w 0x24e408589570fe5 0x2bc07287ff0e82 0x15c01e817f0122 0x1c74073815681cb)) (q (w 0xf5c1ea801101a6 0x2441f883c107b6 0xf40bf846f016e 0x15c20d80631242) (w 0x4607281630032 0x661b983b90851 0x1e6a01ec4a71099 0xb7457e805790e6))) (q (q (w 0x276c6af861a80c7 0x3962e788cd0f8e 0x3cc01f81ef1c05 0x526091804302ee) (w 0x48c32c80491d2d 0x78c5ad88f28093 0x48c0bfc03f02e7 0x48c4f288d71d4e)) (q (w 0xdd4025817e839b 0x20140f0855b137a 0x5e411b88d70092 0x5240e680ef01da) (w 0x1844091825919e2 0x14bc4a48ac704ca 0x11c41bf83ed07de 0x1260088ac70376)))) (q (q (q (w 0x1b9c3a481b10fcd 0x311c6e640ed8fde 0x2a077ca4b043a 0x28a0a4cf691a76) (w 0x3bc65381610e6a 0x81c09e89170216 0x87c0a48e030266 0x3c5403580e70056)) (q (w 0x2bc0218cf102ee 0x193c37d865307da 0x3b4289869b0daa 0x2b1c23883770092) (w 0x32e414f40ef8022 0xc52099c6fb0ca6 0x3b4099812302e6 0x235c563847106ee))) (q (q (w 0x3bc0088049015e 0x6c43f387a08267 0x194c3cf829f0146 0x48c187413d8df6) (w 0x33c469d8267027a 0x12407680ef0266 0x2bc2388ac706ee 0x4fc18a40498022)) (q (w 0xdfc251847081db 0x91c3c840ef8bb2 0xa7c05181b1053a 0x193c37d86530f3e) (w 0x2f842da41338daa 0x114c07380a50bc6 0x12209ec153029a 0x34c00880ef0082)))))) (q (q (q (q (q (w 0x126020800301b6 0x12e02581790299 0x48c099852f0e75 0x127c1dd866f0096) (w 0x12423680eb11f6 0x36c057801101de 0x126020800301a6 0x672025c1d706b9)) (q (w 0x16ec17c40d38196 0x33c206dc5f10bea 0x2e40a540eb971e 0x4ce2dc85b081df) (w 0x38320a4c3451d11 0xf144f98779087a 0x3ccc071414b85e2 0x32ba0b9c3cb01c2))) (q (q (w 0xa4c4b3417f88d2 0xd840f582cc833b 0xb720ddc83b06ca 0xd4c2a041cd8182) (w 0x76e1b2835f0362 0x21b20f0c1fb1885 0x6ec43741db83b6 0x8de12685ac8377)) (q (w 0x6ec0ed81131045 0xd8c1b282368377 0xc7c27341bb8376 0x8ec3958934846f) (w 0x20ea126c1bb0daa 0x259c17f82af008a 0x21ac428816f0ef2 0x1cac2a081a90376)))) (q (q (q (w 0x76c41180410daa 0x864436835f06ca 0x150406888d510ea 0x1d0416e872b10ce) (w 0xd8c1b2835f0daa 0x208c020885102de 0x2bc436886b03b6 0xd941af886d049a)) (q (w 0x2eba0ddc1db1046 0x76e29d85ad06ee 0x4b626a8c690259 0x262126c425150d) (w 0x25ac0b04099883a 0x173c5de863284b3 0xa860408462853f 0x1da414e8d491bcd))) (q (q (w 0xa8e0dd89230d5e 0xa6a153cebb0c65 0x193c66a8831010e 0x35ca16cc6d50e8a) (w 0x2154432885d0b76 0xd1c2b442e190c6 0x1b1427082f18376 0x2b62181c22b045a)) (q (w 0xd1e0dd84dd09b6 0x804114822511f9 0xd860b688a686bf 0xd8e32b86cd1df1) (w 0xa6c03d82711a21 0xd8c587864f142a 0x203c4568cd50daa 0xd046cd88c91062))))) (q (q (q (q (w 0x86415143658376 0xa8e060851312ce 0xe7e0dd8c5702c1 0x2cba1d6c3f31011) (w 0x1d0416e8483022e 0xebe0dd840b0662 0x152c29d838d0bdd 0xf061bb89b88777)) (q (w 0xf5626c88c71e55 0x27ca1edc3c306e9 0x121c311430d861a 0x320c293894487d7) (w 0x1dec0b043ed9006 0x4ac38843ef8532 0x5a445044018252 0x27ca214c7e5083b))) (q (q (w 0x244a215c85f05d2 0xba44248565042e 0x111e29785a0885f 0x9040fc81c313dd) (w 0x228c489842b0aca 0xba442488ad101e 0x111c0dd885f19ca 0x4a408580710082)) (q (w 0x38f4464442b8242 0x19140d78c93057e 0x10a43b488830c7a 0xc9c1918bbf0f8a) (w 0x1b5445186530c9e 0x203c03882470df6 0x254046810b115a 0x4843f281291092)))) (q (q (q (w 0x6ec2158831116e 0x24c29784ba811b 0xc8c26588828647 0x23421588310216) (w 0x1c0a046c1210852 0x19541a7834d0386 0x5b4050434f8dae 0x128446488a10582)) (q (w 0x2282050c4d908fa 0x2843c2442b82da 0x16d42dc845106ea 0x22e4063808f0f8a) (w 0x109c04684d3151a 0x21c0e989a4888f 0x20c42238883011a 0x7541068f22810f))) (q (q (w 0x1b40338d390212 0x27c3d18177005a 0x1d041f98cb51712 0x3045c884d910e6) (w 0x134c54688a1010e 0x111c4418427011a 0xb44c840879062 0x27c0b787a310be)) (q (w 0x2e243e288a11722 0x21c0b184290856 0x109c04684d3151a 0xbac7b48f22810f) (w 0x27c0bd810905ca 0x1345584109805a 0xbac07b8b0b1e46 0xd7207bc17b05ca))))))) (q (q (q (q (q (q (w 0x42407b8d3b1616 0x3de0bd809f005a 0x426060842b1349 0x4243e280f70f45) (w 0x109c04684d31712 0x111c0c788a11106 0x254c48488f881ef 0x228407b87e50852)) (q (w 0x109c04684d309b2 0x220c06088c91092 0xa9446540f7888e 0xf8417483210213) (w 0x228407b885f02de 0x109c04684d309b2 0x232422388831092 0x16d41908a2081ef))) (q (q (w 0x109c020825f10be 0x21c07b42e99196 0xba442440879062 0x22840c7863281ef) (w 0x134c26c80f707be 0x21c12f808d11ce 0x10442f87d9084e 0x144ab4087810e)) (q (w 0x21e004808d010e 0x22fc45b8f5511e1 0x135c1d880f7810e 0x22da174c08d012e) (w 0xec404688bf07da 0x25c04682e909ae 0xec453780f6812f 0x1bca07bc08d09ae)))) (q (q (q (w 0x21c5bb8091000a 0x91c51985ac8123 0x1bdc3aa80911062 0x2ddc4248403117e) (w 0x3de07b8091810e 0x203c65a84910211 0x29dc0dd8849115a 0x21c07b8831048e)) (q (w 0x21240468091117e 0x21c0468312810f 0x149c45f4087812e 0x2460d880ee811b) (w 0x19aa04bc0af0e81 0x14bc4b840ef9676 0x9cc1c9834681ef 0x17cc2fa851f1796))) (q (q (w 0x19dc33988f50e26 0x4260b0867d07de 0x27c2174c0c708e9 0x6ec321435d8376) (w 0x60dd800087c3 0x192a1f6c1bb0c91 0x6ec2c244478376 0x112e0dd84f28893)) (q (w 0xdb2227c1bb0dbd 0x6ec371436d8376 0x114e0dd899888a3 0x18f2234c1bb0dc9) (w 0x6ec320446b8376 0x11be0dd874288db 0x3132250c1bb17e1 0x6ec62b44a78376))))) (q (q (q (q (w 0x12fe0dd8c388973 0x12c2263c1bb189d 0x6ec51144b18376 0x139e0dd8d948997) (w 0x25e2279c1bb1c11 0x6ec70945058376 0x14ee0dd8e5c8a0f 0x392a2adc1bb12c5)) (q (w 0x6ec5c645658376 0x16160dd8ec48ad3 0x160a08ec1bb0239 0x6ec12845838376) (w 0x162e0dd8f2e84a3 0x381a2dec1bb1259 0x6ec21f45d98376 0x7a60dd81e8887f))) (q (q (w 0x7122f5c1bb1a59 0x6ec1fc41c58376 0x126e0dd849a87f3 0x1b6a300c1bb11bd) (w 0x6ec13d46038376 0x65e0dd819684f7 0x1a7a19dc1bb0675 0x6ec05946298376)) (q (w 0x90e0dd82428167 0x1022316c1bb1de5 0x6ec2be44098376 0x12460dd84908afb) (w 0x7d20e4c1bb0391 0x6ec0b941f58376 0x1dbc14f88ca82e7 0x2e4c7308b0a8377)))) (q (q (q (w 0x3e3c672885f0f46 0x388414d429f82c6 0x18f679281af052e 0x18f413880b50cd5) (w 0x221c2bc85d90d46 0x10441888ad0a16 0x144c3578495091e 0x176c64b448f89be)) (q (w 0x16cc53685fb0476 0x394465848f0b72 0xbec45b88bf0a5e 0xabc0fb80411062) (w 0x58c0dd81d30f8a 0x3961ab82ef06b6 0x26140728d051e45 0x11f463581ba81cb))) (q (q (w 0x2c2c7c540e581ca 0x58c14f8e6115ca 0x261458587a283a7 0x3940e981bb08fa) (w 0x74e615851281cb 0x35aa14fc83119aa 0x1d02247c7110c22 0x1243f28ec1083a)) (q (w 0x1076057848f0012 0x107421083bf15e5 0x100445c441d891e 0x3b04495894c891f) (w 0x1a3c319450b9126 0x176e495850b02d2 0x123c45080ed0fca 0x335414e45fb883a)))))) (q (q (q (q (q (w 0x1f1405a83130476 0x144c35788310bf6 0x176c45045fb8082 0x123c2fd8a670fca) (w 0x25c3d2841d883a 0x14001812f0852 0x42204bc10b083a 0x5b446488eb0582)) (q (w 0x10441888ad01ca 0x32c450812f8f8a 0x72247c41d015e 0x846048385036e) (w 0x10420e87a3036f 0x1f1405a812e8bb7 0x224c24788a10bb6 0x1044188097024e))) (q (q (w 0x3b428540978216 0x228404b8a5d0806 0x19aa097c41d0196 0x2d4077448f8476) (w 0x224c07288c90582 0x228402088310f8a 0x2db2072c12f012e 0x16e438f85b50d5e)) (q (w 0x10ac16080a10a3e 0x3ac3e288a11192 0x2bc06584d917e6 0x22e42698a8d08fa) (w 0x394210886109ae 0x20c420e8005012e 0x19a40e240978082 0x280c38f86d71246)))) (q (q (q (w 0x3ac41887c50a3e 0x2bc06880cb09b2 0x22b445c84d3151a 0x11f40438421101e) (w 0x147a050c16f10c2 0x199438980e10272 0x23845df86770ce6 0x3960b782b9016a)) (q (w 0x3ae12e80d10559 0x1f14077c0cb14b9 0x42c09387e501ca 0x228404b885f0142) (w 0x3ac418886108fa 0x135a050c421149e 0x100438880e5877e 0x28604384210142))) (q (q (w 0x2284075c16f10bd 0x2a6c2b0846e825f 0x4d41cb88cb09be 0x22fc1b285e50376) (w 0x1cac66a85410a7e 0xf0c37b86d5131e 0xdfc08988b706ea 0x284449885f115a)) (q (w 0xddc04b812f1142 0x11e423a84030836 0x4e61b2885e826b 0x4d423e81bb0226) (w 0x4bc45080a11126 0xddc78c40a1812e 0x129411d847104ca 0x193c39587c5053a))))) (q (q (q (q (w 0x335436a82b91b36 0x25c42f88b7053e 0x20c40508011015e 0xa1c08d40978226) (w 0x12600480488143 0x267208dc04113d9 0x5a430141358082 0x42c020842e8377)) (q (w 0x37ac17a8db6838b 0x29cc11d8d210c3a 0xc0e286f70d76 0x2eac26480b70226) (w 0x111a0e2c041024a 0x19bc067825d817a 0x18cc1fa86010f26 0x136426b841f10e6))) (q (q (w 0xefc313868b09aa 0x217c42c87f50226 0x33e02088570082 0x183c02183a100cd) (w 0x32e45d580d51242 0x10400480cf02c6 0xefc26b841f0c4e 0x394c4908f28819f)) (q (w 0x58c5d5860f1276 0x1a410381f081ab 0x19bc02183a1007e 0xaaa156c3bf1242) (w 0x1e6c15780c319ea 0x28f45398d2112ce 0x33c06a80b70006 0x135c20f82ad0082)))) (q (q (q (w 0x186a067c113077e 0x29cc6908ced0cb2 0x135c05b81130006 0xdbc0678509077e) (w 0xefc26a84d7083e 0x1ca41c383f0816f 0xefc3138003016e 0x227c4fb8840816f)) (q (w 0x8ec284897b0186 0xdbc1b8852f04ca 0x494617810b0006 0x44c05b81c50012) (w 0x213c3678846819f 0x232a06ac8391092 0x1dc430a88650c72 0x35418386b90d9a))) (q (q (w 0x16c413285b90476 0x13645d5810b0a5e 0x285c17a8009185e 0x1040e283bf019e) (w 0x2de05b81250226 0xbd40858db7085d 0x286c42e40cf8082 0xbd406788390082)) (q (w 0x1045d5810b0082 0x3561f4885a819f 0xc26b80111079 0x71605b83bf0012) (w 0x4940e240cf819e 0x30c3cd40cf819e 0xc540f7805d0557 0x8a4393405d8006)))))))) (q (q (q (q (q (q (q (w 0x328c45289c1113a 0x254406188571142 0x19bc1bb837f02fe 0xc539804100ba) (w 0x135457984190022 0x33c4a0812b077e 0x2e3c155405d816e 0x44520866f08f2)) (q (w 0x4ac579897513ba 0x2dc1df80031282 0x7160e280cf80ba 0xdfc53e83a308e1) (w 0x3d2155c7d71312 0x113437d883d0ca6 0xc0e2810b024a 0x33c02e80b70012))) (q (q (w 0x1e742b981c880bb 0x1e843c987a90f16 0x244df87a30f36 0x2de22c88d7077e) (w 0x1e7c02f8527058d 0x1e3c3d187a90f42 0x1bc31386f70e72 0x32e402e83bf016e)) (q (w 0x29041cd83f080bf 0x135426b84450022 0x96c68e86d2816f 0x33e4c18a931b96) (w 0x11146578cad0742 0x1bc26a84ff09ae 0xe9406740f5937e 0x3d41f883a3074e)))) (q (q (q (w 0x60c05b806f137e 0x4422284ff1312 0xc02f84d709aa 0x32e402e83bf0012) (w 0x211c6d788c280bf 0x33e462882f10ba 0xfcc1f88a4101d1 0x244df844500ae)) (q (w 0x135426c84d70f1e 0x1e8202bc05d077e 0x16b207ac79f0a4e 0x1d5c02b80f51676) (w 0xefc26b84030daa 0x3d66578c8c80af 0x1bc3c780c100c5 0x136420180570842))) (q (q (w 0xefc26b805d09aa 0x13fc07680e880af 0x15c0518b251a4a 0xefc02e84d500be) (w 0x17e6e582dc80af 0x229c3ee89371081 0x2da475140639946 0x10a453a817f12a2)) (q (w 0x2624031866f1a82 0xc26c84451712 0x144c32a80e5077e 0x135402b86570ee2) (w 0xd8c2af4063877e 0x2a24018817d05ea 0x7c40d0820700d6 0x5fc4a883e5007e))))) (q (q (q (q (w 0x26243948a010cde 0x18c34484451712 0x15c02e83bf0006 0x12cc42f403f81ca) (w 0x18e432885d14ae 0x5946ef854512c9 0xd946db89b71956 0x3b60be864681d3)) (q (w 0x33a44398e3311c9 0x16b44ff86c305ce 0x18c07683130476 0xc540f781e301d2) (w 0x1cac289869b09b2 0x327a031c6d50eae 0x32740318bab01da 0xfc40bf895106ee))) (q (q (w 0x183c39481ef1312 0xfc4a0831509aa 0xc07284030022 0xfe02b805d077e) (w 0xdc4337837f137d 0x15c1df8009007e 0x248478a8a00807f 0xc1c383a106de)) (q (w 0x135c20f866f0c4e 0x18e1df8057007e 0x1424037817700bd 0x135402e840300c6) (w 0xc1c3836f06ee 0x135c20f866f0c4e 0x17e1df8057007e 0x304380898b08c1)))) (q (q (q (w 0x1bc20182dd0df6 0x260c31384d706ee 0x3d43378cad00be 0x189c26b84d5083e) (w 0xefc0018057007e 0x29dc3c8403f80ba 0x8a02bc78f0f42 0x15c3ba806f1d42)) (q (w 0x4ac092810b00ba 0x2082011c52f007e 0x1f4440f821f1096 0x304034806702fa) (w 0x1d041c383a11b96 0x1cec20f89210cde 0x24001877500de 0xcc092810b077e))) (q (q (w 0xfc095852f0046 0x15d41da405780ba 0x111c68682cd0de2 0x20bc4188dcd103e) (w 0x30405e87ed19d2 0x187a02fc6f70e72 0x343441b85710556 0x33a441789d7103e)) (q (w 0x144c32a81250216 0xfc09586f70e72 0x1bac3f3406380ba 0x29640d884470a8e) (w 0x29dc42488450fe2 0x38744aa88c280d3 0x21742828c091caa 0xc7c11a8217055e)))))) (q (q (q (q (q (w 0x266c6498247124e 0x211c3f187c30362 0x1a440588ab116a 0x1bc03180bb016a) (w 0x195439580af00be 0x1b543a0869b0d5e 0x12d401180570a26 0xfc09581250216)) (q (w 0x19bc692402380ba 0x1cfc20182dd06ee 0x1bc08d80c10e76 0xefc00487751756) (w 0x28c0b1852f024a 0x17401f812b0046 0x1f4c0b4884080af 0x28c03780c10bda))) (q (q (w 0x49402e810b0046 0x17e01f812b00ae 0x1a4031c2490539 0x17b442288470362) (w 0x1b5439585130d5e 0x15c02f845902ba 0x42c02e80230146 0xfe01f80238256)) (q (w 0x207c41b832b1225 0x134a02bcdcd0fa2 0x11ac229405d8842 0xa64318824900bf) (w 0x3962a586be80d3 0x18fa074ca190ee9 0x20746a040ed8a5e 0x21940b788a681eb)))) (q (q (q (w 0xd843e580f50237 0x2d8c4dc40f58f52 0xd4c6a5418393d6 0xe2c1e58080838b) (w 0x5b43b483eb0c66 0x118c32986570e26 0x2e637d87010172 0x72615d8be90be5)) (q (w 0x23cc3a585390b31 0xb2432241ef8cae 0x31443bc89670666 0x10ba0f8c6570d9a) (w 0xa443a04207996a 0x1d5c25542ab9146 0x259c293831d0e5a 0x2cd43bc86f50daa))) (q (q (w 0x203c45688bf161e 0x1abc69b85ea855b 0x195c289899b0d9a 0x203c45688b7055a) (w 0xab418e89f2855b 0x185a156c8491842 0x10fa173c3291d56 0x147c311839509ba)) (q (w 0x199c4af80e301c2 0x5b414c83ef0d5a 0x5cc31142f5816a 0x194c4af81610a3e) (w 0x5ce05a816d0cce 0x110404e846b0cb5 0x9cc0b680e100ee 0xe4c034825080ef))))) (q (q (q (q (w 0x58428f862309ba 0x198c33486730e3e 0x27d42fa827300ee 0xbd40b9876b0d5a) (w 0x1a624b816d016a 0x1de4c181dd1c39 0x19120b9ca6110b9 0xb8c08141dd88d6)) (q (w 0xcae2e885b4860f 0x19546de83450609 0x91c36a85130c9e 0x90e1218a3a86a7) (w 0x56c60b851712b9 0x2d41f7415d82ba 0x42c4a643618582 0xdc626c862486df))) (q (q (w 0x20e21c3c0b107d9 0x10221cbc8550232 0x11b432f439b88d6 0x32c0108e8e874f) (w 0xf960b687c8877f 0xfae02088dd0145 0x100602089d917d9 0x56c48284371299)) (q (w 0x146c28c83f511fe 0x151448f853f01ca 0x1cac32b87650362 0x11643e080e58daa) (w 0xd5410f87bb0f7e 0x10405187c90f8a 0x5b42a981630752 0x1042eb8cf28833)))) (q (q (q (w 0x9fc2da441d8aa6 0x11543d94287850e 0x3922215c16d164a 0x1f040d880e509de) (w 0x1eb43df8459037a 0x10be15783a90f76 0xa1c4f4840306dd 0xbec04b842f05ee)) (q (w 0x144c3b286af0856 0x28c2a987c90cae 0x1f2c26f84190082 0x5b41d487bb083a) (w 0x37041188c6a850f 0x5b476485530802 0x2fb45924231964a 0x14443e5436f9d92))) (q (q (w 0xdbc15787c50afa 0x1f24143823104da 0x8c60b687ad0aa6 0x74a143cca70a9d) (w 0xa140a641d3994e 0x1040e942858086 0x74c0b18af483a7 0x1ef402080a3016a)) (q (w 0x11b437441d38462 0x84e10987ea8463 0x66e06580490335 0x321b7cc0903a5) (w 0x74a1d4c09f1d06 0x3cfc5e344019e9a 0x32c55f4419845e 0x67c0918284883b))))))) (q (q (q (q (q (q (w 0x106417280a5083a 0x1004117836f02c6 0x95c187428583a6 0x74c142811f001a) (w 0xa16200822f06de 0xa2c2ee852f1029 0x31e40a685030126 0x40c02c84a511f6)) (q (w 0x16605280c711b2 0x3f4297817f0e75 0x17741454093893e 0x128c5a1809304d6) (w 0x10c0818157094a 0x107402c819f0092 0x16602082e5014a 0x10405188dd0ee9))) (q (q (w 0x20ca049cd7b197e 0x2964028d7b1732 0x270c6b180e51bb5 0x24c7b583eb014a) (w 0x1c0068dcf0d96 0x16465f8b0b0016 0x28c0e98459050a 0x87c1b781630082)) (q (w 0x373a02cc401045e 0x1dca049cf1d02d2 0x2bc14d40a5866e 0x24a072c1b10306) (w 0x58c604809398de 0x74c636805903a6 0x74c70c805982c6 0x2e8c01380068307)))) (q (q (q (w 0x12400740278196 0x16469281d3018e 0x9c106835a833f 0xbac02580fe84d7) (w 0x2ecc6998472850b 0x254142800d00a6 0xcc135819f001e 0x74c0b1815102ae)) (q (w 0xce0c180591a4a 0x11e2025c2eb0095 0xba029c4a30742 0x74c0b180530096) (w 0x1e7a017c19f00b2 0x11f43d387a313d6 0x3fc08082af05de 0x74c0b1819f005e))) (q (q (w 0xe1453e402f80b2 0x32c1c28479172a 0x60c013820d029a 0x164692803302c6) (w 0x58c1ad81d3005e 0x1c005800e804f 0xbbc0cd8b46801f 0x77a017c4a51736)) (q (w 0xce0838479002a 0x3c019804901a5 0x12941778b9b005e 0x9c04f818302c6) (w 0x3e02c8d2503a6 0x1e7a013c4f30331 0x1abc395802f81ca 0x1e8c3d385130daa))))) (q (q (q (q (w 0xabc00780410146 0x20ca007c0591aba 0x279a019c1950326 0x1341ba80070706) (w 0x2ee465c4007809e 0x12e0078e53001e 0x1a029c00f1ca5 0xefc0838101014e)) (q (w 0x14c0658cb90042 0x2eac00781630096 0x126444e4007801e 0x32e40108eda8097) (w 0x3c0b188fb1756 0x1e0078e53000e 0x394a029c00f1971 0x16600780530042))) (q (q (w 0x58c06581450201 0x32e45d58e5300b2 0x248202cc007001e 0x394c65c8059093e) (w 0x1342003c00f000e 0x17e202cc4230242 0x2eac003805919ee 0xfc2fc4059801e)) (q (w 0x406007800701a7 0x27c5c488fb19f9 0x16427e8101018e 0x3c65c8bab1ca6) (w 0x48453d80f480b3 0x34c0078bab0846 0x54a069c00f000e 0x2bfc09740f58086)))) (q (q (q (w 0x19c03283f3043e 0x3c045968375005a 0x394c0b18043077a 0x1960078cb91756) (w 0x13f45c4802d1765 0x1942fc809f02a2 0x2eac729800702c6 0x17e2032c00f1972)) (q (w 0x34c03281250242 0x1c0078bab00b2 0x1ac0eb803080b3 0x2a1c1ba403180ce) (w 0x34e0ac88d080cb 0xeda080c0950859 0x1514249875116ce 0x4960e08996820f))) (q (q (w 0x98c335829d04da 0x360c2e885b50476 0x2aa428e82e7020e 0x1aec4c7874b0d5e) (w 0x195c289870912be 0x137c05186fb14d6 0x272408d80af019a 0xfcc22b841b143a)) (q (w 0x3745998ca11756 0x215c02589210862 0x1641cb88590fea 0x3c65c8e5310be) (w 0x27244a88130820f 0x394c053816317a2 0x51600780591756 0x2eca0a6c2e110ad)))))) (q (q (q (q (q (w 0x2d0c098815700b6 0x217c0838145029a 0x29c1ff805902c6 0xff447d8bab1242) (w 0x16e0078e531972 0xc1a083c41b0655 0x41c493808b019a 0x46c19085b70476)) (q (w 0x2eac053816317a2 0x394c53586bb0232 0x23ec02d82cf001e 0x328459983fd1242) (w 0x1640078e531972 0x44238405b87e6 0x51653c8a72820f 0x324c0a6c42508e9))) (q (q (w 0x40c05182af0362 0x58c063809f028a 0xb6c5394103800e 0x87c796808b019a) (w 0x17e4021806b165a 0x1aec34d86af0206 0x1c0b18a6b0a26 0x32845d5805b00a6)) (q (w 0x3c02580591666 0x22c0d481ce8207 0x16e42d88f4314aa 0x15144f58905055e) (w 0x14bc09787650e56 0x12c32b86d5165a 0x40c6c1847d001e 0x13641ec408b801e)))) (q (q (q (w 0x27c04a814f0df6 0x100c0bf80fd0bf2 0x2ccc1ba804f0116 0x127c2518bab1942) (w 0x1c00781630206 0x3c729805300b2 0x22e326846880a7 0x46c5368e57025d)) (q (w 0x3c54596802d1686 0x32e45d58e5302c6 0x31c0a640fd89b2 0x129400380fd0bf2) (w 0x254207ec00f1ca6 0x12945d587971686 0x3f607e800f1ca6 0x11d41ba80951df9))) (q (q (w 0x256063809f1392 0x11e44d98377146d 0x39c098410388ea 0x149c36a872b0206) (w 0x2542fc8f15165a 0x32e45d580070f2e 0x3f472984a50096 0x16c029800f02c6)) (q (w 0x1841ba40e780b2 0x55c689820f014e 0xac01680f50016 0x17e40218f1500d6) (w 0x32e45d58e5302c6 0x31c126809480c3 0x3f4073814100c2 0x32e45d58059000e))))) (q (q (q (q (w 0x58c02d8e53094a 0x17e2029c053001e 0x58c0268e231326 0x2eac7298053000e) (w 0x14a026c00f1972 0x3345da4059862a 0x2eac091805880b7 0x12a02cc053001e)) (q (w 0x16c05188f30362 0x32e472981630746 0xf746bb405b801e 0x3904053805b06ea) (w 0x277c033821f03aa 0x2c015805903c6 0x14c0b1812304aa 0x3c65c8bab1ca6))) (q (q (w 0x754558400b809a 0x53c006802b11b2 0x47c063809f04aa 0x1c0b1800b0bf2) (w 0x32e45d58e5300a6 0x262005c04d001e 0xac1ba800d04ae 0x47c063809f19fa)) (q (w 0x13c2fc88fb1766 0x32e4026800b0086 0x3c0b18e531756 0xc2003c053000e) (w 0x132c479400b8756 0x14640ff8616801b 0x11442cb85990332 0x3e2e28b67097e)))) (q (q (q (w 0xfdc71c86090b2d 0xafc15a85ef001e 0x24cc4c7874b0eca 0x3e24286f70cae) (w 0x370a015cbed1651 0x302401582e51ed2 0x5b43e1402b9652 0x9a015c7a10056)) (q (w 0xac53a40278b8e 0x15fc70f85f08057 0x11242cb80fb0a0e 0x202c461858f0926) (w 0x22fc45a802b1156 0x4ac3a440318872 0x26b4457877501d2 0x14e55387e2809b))) (q (q (w 0x1c2424d84331672 0x1bec4438391079a 0xac455876f0f06 0x13444883d501ba) (w 0x10446688c50a5e 0x12945cd85e508b2 0x136177867b0b72 0x1663a08b7f1299)) (q (w 0xd642f0817d1ead 0xf3424d843106ae 0x18ac4c68a0b0722 0x37401588ab118a) (w 0x16e32b87710b72 0xd5c48b81d91e7d 0x2b943f1805b184a 0x19ec2f284590082))))))))) (q (q (q (q (q (q (q (q (w 0x1342528b9b05de 0x1d2402487e280b7 0x2b1c05780c712a6 0x91c4d7840308ea) (w 0x1bec329805b108e 0xbbc33d85b9009a 0x104417802b094a 0x31c0248748809b)) (q (w 0x1912024c475158e 0x8d4193853b1caa 0x91c58e810f124e 0x39540728e6280b7) (w 0x370c2df81f7117e 0xbac17289af0b5a 0x1245538403055e 0x211c123805b0fc6))) (q (q (w 0x10441788ab1016 0x144c32a86af1246 0x1bdc3aa804d1186 0xc5202dc6d50e56) (w 0x16e430e813f0fae 0x1d544fe89af118a 0xc42030c4030dee 0x124030823b027e)) (q (w 0x12602d804d1186 0x273c25382bf0be1 0x13c4249848d0b06 0x16ec315898d1416) (w 0x1d9401588ab1016 0x412030c6570ee2 0x177c23c801505ca 0x333c6fb8749154a)))) (q (q (q (w 0x8cc01c81291996 0x18446283110626 0x104417823b047e 0x1f8c02d804d1186) (w 0x100c4d740158092 0x332c6fb85b908ea 0xe618883130072 0x14b44c38b5908e9)) (q (w 0x18741f1855880cf 0x10401c80670c36 0x13c405280608073 0x1f8c00a8039118a) (w 0x104417805b0092 0x2ffa00ac04d1186 0x22d445f89eb055e 0x5423e804d1186))) (q (q (w 0x1dd4093805c802b 0x18ac26c8f2b0fc6 0xe6462802b0c66 0x1263d0817d17ed) (w 0x114c343852b144d 0xe45b38493091a 0x230c22c88ab118a 0x1d2c2c788bf0a5e)) (q (w 0x22d436a872b0cae 0x16428a80308073 0x1d9430385bd08fa 0x46432b80390e96) (w 0x12442387751122 0x22ac29788b5117e 0x230c020882f0056 0x279200ac015009a))))) (q (q (q (q (w 0x1c7c49187690216 0xac00f88c51796 0x224448687e302f2 0x20bc00a88810182) (w 0x24e442340318082 0x263c66385828073 0x44433a86530a1a 0x2b942dc87e3160a)) (q (w 0x120c46182ef0bfe 0x3cac23e847f090a 0x22ac00f8031118a 0x5444080c10056) (w 0xe44488041105e 0x5444080c10056 0xc64488041105e 0x4444618ae50fc5))) (q (q (w 0x3cac37f8ded090a 0x20bc060802b003e 0x2244018840b0082 0x14a01cc0151102) (w 0x2b7455784e1055e 0xe442382470232 0xac44880310816 0x20bc00a88810182)) (q (w 0xac3a040318082 0x20bc00a88810182 0xf9c2c640398082 0x5e40a9861f0422) (w 0xe4085810f0fc6 0xc9c0924049908e 0x289411a829d11f2 0x19cc35d864f0e26)))) (q (q (q (w 0x2c7474586750cee 0x136427f87e3021e 0xac455880b0092 0x220406080dd0682) (w 0x211c1238031002a 0x492024c041105e 0xb9c14e88f9064a 0x263c3278713144a)) (q (w 0x19d433b86730d76 0x91c0608769155e 0xca4287836c809b 0x14e16889970d6a) (w 0x9d402dc2790c29 0x11fc3ac405380a6 0x18ca030c4070b82 0x54440802b0906))) (q (q (w 0x14c0e0854e80cf 0xd0406e893100ce 0x91c02488c500c2 0x5444080c1108e) (w 0x202c4558041105e 0x1b0419481dc80a7 0x24c402982bf056a 0xd0406e804d022a)) (q (w 0x22044238049118a 0xac020882f002a 0x91c335880b1156 0x10441780c1108e) (w 0x1802026c0151102 0x2204455880b098e 0xe2c0404053802a 0x14c3b440618c46)))))) (q (q (q (q (q (w 0x2204020882f0056 0x13b4423845b002a 0x14e02488c5009a 0x257c659806108c9) (w 0x116c3b486fb0e02 0x2204060802b00a6 0x20bc455880b002a 0x231402684ed0082)) (q (w 0x136447c40498092 0x2b9409388c30112 0x2204020802b02f2 0x1360188049002a) (w 0xb4413b82750275 0x304557829d0382 0x19dc32786750cda 0xfd445f40538ed2))) (q (q (w 0x14c11d808480c3 0xbbc03084510d6e 0x120c461850d08fe 0x1f8c5cb841309e2) (w 0x1da43398713009a 0x3741a0802b1156 0x10441788810182 0x54024801f118a)) (q (w 0xb4419c805a809b 0x30456f829d0382 0x2b9427387e280a7 0x220440584851186) (w 0x111a02dc04d002a 0x1c4c37e8cb3081e 0xac405805b0a3e 0x544408041105e)))) (q (q (q (w 0x2204015828880b7 0xac3194067802a 0x1ac459d80528103 0x1abc4c7846b07da) (w 0x184290871f0e2a 0x1f8c08680810c02 0x16c03388c315ca 0xd0401588ab1016)) (q (w 0x220406e8041105e 0x54024801f118a 0x222029c04d0216 0x136427887e302f2) (w 0x2314026810b00a6 0x540208049003e 0x82401a81f28093 0x5e4093831502a6))) (q (q (w 0x141c2638740806b 0x135400c83750712 0x544053809f09a6 0x30401588ab1016) (w 0x10441780151102 0x1f8c01a884702f2 0x6601884d909e2 0xd622986d906f9)) (q (w 0x30401581710031 0x10441780151102 0x13608589a48033 0x20bc060802b0072) (w 0x1214018c0310082 0x231402488c71186 0x5444084d90032 0x18422386008033))))) (q (q (q (q (w 0x202c3a08873021a 0x20bc060802b1156 0x5444080190082 0x220200ccae50fc6) (w 0x230a018c0150062 0x5444084850032 0x2e434b40158062 0xabc1bb85f68033)) (q (w 0x2bc008829b08e2 0x108c1c287488063 0xe601f847508f2 0x1e8414d8e5b0fc5) (w 0x22d40d880b51de2 0x1abc37d8653105e 0x543e180410a26 0x1db401880388093))) (q (q (w 0x28a43ba403188fa 0x42c440823b0626 0x2d43a08019053a 0x14bc3e188ab1016) (w 0x1cac02488910062 0x6c428986af0daa 0xac4178015116a 0x91c08440198082)) (q (w 0x2d403482f50232 0xb0401588ab1016 0x230c24b8041105e 0xc600a87c30032) (w 0xe4c1e5860d0895 0x27d42fa851f087a 0x19cc12c88f50e26 0x25fc0b085690cee)))) (q (q (q (w 0x125c160867d07de 0x36a44614039816a 0x1f0c020882f0032 0x195c3314049802a) (w 0x159432d809d01c2 0x125c160802b1016 0x20bc05a80191186 0x45400a87c30082)) (q (w 0x231402485c70b8a 0x6446180310072 0x1f0c020882f1156 0x3192024c02b002a) (w 0xa9427f8b271516 0xe408587a10092 0x64461802b1156 0x20bc01888910fc6))) (q (q (w 0xe600a87c30082 0x199c32980750239 0x8ec1b082990d5a 0x2d401c8847082a) (w 0x20bc160802b1016 0x6446184970082 0x22443f180150f86 0x1fc48940318062)) (q (w 0x19740f2809d0cd6 0x112c1b680270c1a 0xe541e5843d0396 0x2a428f89f50bea) (w 0x1c4c3b280e101c6 0x195c24b82c10cc6 0xac455880b096a 0x543e180191186))))))) (q (q (q (q (q (q (w 0xc41368041105e 0xe645188346804f 0x2f2c28f89f50bea 0x198c389876501c6) (w 0x22ac01388910cae 0x10441782c10056 0x1f0c00c88c3092e 0x9e018826d002a)) (q (w 0x22ac40580691121 0x230c020882f0582 0xc600a87c30032 0x211c018848f0829) (w 0x6446182c1004e 0x10441780150f86 0x10441780b50fc6 0x2312013c0150f86))) (q (q (w 0x125c015862b0bfa 0x20bc01380191186 0x5600a87c30082 0x16e42dd861d1189) (w 0x14e4294402789b2 0x13743628b5f1926 0x1b8422887250b0a 0x16aa018c1990c9a)) (q (w 0xc411f829916fe 0x9c2f881c70c5a 0x195c3b288ab1016 0x144c35786f70eaa) (w 0x2174246849308fa 0x7fc2428881002a 0x17c42ca88be804f 0x16fc17888be8063)))) (q (q (q (w 0x27cc01388730062 0x54246885d141a 0x1b3414688ab1016 0x9e2f286570eca) (w 0x316a018c1170e81 0x70c71740398972 0x14e60b88968093 0x229202dc3710c65)) (q (w 0x13fc3ee406187ca 0x26040e4846280cf 0x3a62034c8f50c9e 0xa8203acc7503ea) (w 0x18cc380838b0796 0x222c37d899f0e82 0xcc43fe888d0b3e 0x21620f89bc8103))) (q (q (w 0xe2c40c86d90811 0x18cc3db87011502 0x328c30940898df6 0x6600c889e812b) (w 0x3a7204cc8f71115 0x1bec38489111556 0x26040348052813b 0x311a029c9811646)) (q (w 0x21c38840698182 0x244412e8600814b 0x211408c8089075e 0xeba044c807111e) (w 0x29e403888f12fa 0x240420480bd08d5 0x9a452380f1102e 0x2a63458483090a))))) (q (q (q (q (w 0x2244405807510b9 0x203c03a88928173 0x2c0452a40dd90be 0x114406e875d1236) (w 0x2e429388950ff2 0x1edc1e586d50e56 0xfdc3db40dd8c66 0x38e1f68c5a81c3)) (q (w 0x226441b8c05109d 0x39e24285bc81cb 0x20b441585bd1069 0x3d62a2800e81e3) (w 0x5bc07587f510b2 0x3f616b827a81f7 0x286a081c221069d 0x242c45841058642))) (q (q (w 0x1f440dd88268213 0x20a441587ed103e 0x47e1648966823b 0x1d6345826900e9) (w 0x1ec12783ed0d41 0x286c49c812584e2 0x1674414412b93ee 0x4160828b2c8263)) (q (w 0x210209dc53b0c89 0x4fe4268c01167a 0xcc41c684810069 0x1c2426283c705ba) (w 0xd64ae840b0df6 0x1a744fb880b03b9 0x14cc29a85988283 0x5360f58e26828b)))) (q (q (q (w 0x2f4234855d03d1 0x24e448884db07ee 0x1fb441789010c32 0x265416282c91056) (w 0x20da0a7c1190576 0x1a4a0a8cb35161e 0x91c11b415387da 0x55e42688350fd2)) (q (w 0xfb4282868d0365 0xaac40641598ef2 0x195c366810f063e 0x1364085805c82db) (w 0x1d020b8c6330e82 0xb140ac404d809a 0x202c59e82290592 0x566289869b117e))) (q (q (w 0x5fe0c38cab101d 0x34e6cd82bb01a5 0x102c1c5845d0735 0x1d5c37d87011502) (w 0x60e3db86330daa 0xe9a05cc0b91185 0x100c15e419b8496 0x1fc44218074833f)) (q (w 0xc0a03ac841109a 0xacc48c848d0b7e 0x207c600813f161e 0x159444686448367) (w 0x1d441f41c18232 0x224c2bb80dc80eb 0x1d40c18d0d112e 0x20405c80bd0a4e)))))) (q (q (q (q (q (w 0x1a2c1b580890152 0x1bec32980c30b9a 0x29ac39c86d50eae 0x21240d9883e80eb) (w 0x1b3442187f1109a 0x29da040c6570eca 0x225c46188350232 0x366c15688308113)) (q (w 0x53c165819a8153 0x209c49c874515c6 0x144c32a882f0fda 0x181c04080890152) (w 0x2240548db300ea 0x1d630380750102 0x15dc18d824b0995 0x295467d8db715c6))) (q (q (w 0x226c452889d1142 0x1d4445889f1082 0x1b5439586570e96 0x76a03ac5130caa) (w 0x2bc23e80270a4e 0xb32013cb3d0d16 0xb14164821b040a 0x5ac67d8a551b6e)) (q (w 0x211c42488451e36 0x195c3a587f1109a 0x812040c6d50e56 0xb342b5831b1e26) (w 0x3c1c2938db70e8a 0x205c45d88c31192 0x23f2044c6d50e56 0x1a14755835f023e)))) (q (q (q (w 0x133c26a84030216 0xb342b583b10792 0x81c7aa852709fe 0x181c40788b7117e) (w 0x29ac39c85130caa 0x22a4403814c8153 0x92c39940b9916a 0x1d1c2b2846b03fa)) (q (w 0x236c29a864d0c8a 0xb2405c854519f6 0x1d1418d831d07a2 0x2240548db70452) (w 0x1d2c366828d0102 0x1a6c36a872b0cae 0x12d453587390a26 0x9f467f837a8103))) (q (q (w 0x12dc48c84930456 0x174c5f38b0f0566 0x3c6c40f8c01027e 0x1fc44268849108a) (w 0x195c3b286cd1086 0x16a2044c6d50e56 0x149c12384ff1422 0x22ec461883502ae)) (q (w 0x144c32a86d50eae 0x22dc6d9882c8153 0xb3418d820481bb 0xd8c67d811f835a) (w 0x20bc6748a551b9a 0x151446d86570e96 0x4fe36a872b01ba 0xaec25b80270405))))) (q (q (q (q (w 0xd942a2813f048e 0x20404480a901ba 0x12d436a87570e56 0x47c6db402780ea) (w 0x195c3a58cfb03d6 0x229444e88a114aa 0x270444f88411002 0x1cac03a84b5004e)) (q (w 0x65c2f840278daa 0x1d943b8848d0926 0x16ec32b891b0e96 0x212442788450a8a) (w 0x1d642187f1109a 0x11f417c8b570e9d 0x84064801c8103 0x2042fa82cb0f96))) (q (q (w 0x2066ad88d111aa 0x36c057840308ed 0xaec33585ad167a 0xddc0408837048e) (w 0x295456d87a90352 0x231446585271ab6 0x195c3b288bd11a2 0x20636a87570e56)) (q (w 0x6d42b980d90a0d 0x22ec46188c9147e 0x1dc43a588b1102e 0x202c19d40898cae) (w 0x149c1dd40a9917e 0x2a41b488b71e4a 0x184c27684e90402 0x2242dd8c510c76)))) (q (q (q (w 0xc8459a8b9d0386 0x1d943b8872b0102 0x1d432b86d50d9a 0x10d40454075804e) (w 0xeec3bb81c316ca 0x1ce44f9877318a2 0x1b343b287710e56 0x29ac1908b351022)) (q (w 0x229c2dd86570daa 0x200444d88a5113a 0x1d44e0889f1082 0x39d41664027804e) (w 0x1d8472182fd0ad6 0xc6c18e864d0e8e 0x71203ac6d50eae 0x259c03a81c7037e))) (q (q (w 0xfb203ac52713e6 0x6643b08e430496 0x1d5c18d831d0c9a 0x4ec35940818daa) (w 0x28ec18081fb0e82 0x9d436a872b1e26 0x42c26a83968113 0x1d041c381988153)) (q (w 0x28ec044830103f6 0x9d436a872b1e26 0xa940cf80a88113 0xe5c08787d509fe) (w 0x1b543ab88390216 0x132a054ca6b0e72 0x2164399824b0482 0x34342bb81eb10b6)))))))) (q (q (q (q (q (w 0x1cac2a2853d0152 0x29ac39c8a690daa 0x217c42e883910b6 0x326013886310ca) (w 0x22208fcc4111a9 0x217c2af8e490ae6 0x195c3b28a6910ba 0x216c41c88590fea)) (q (w 0x218c06485bb0c0e 0x9f41814027804e 0x300458782b31232 0x9a4246811f103e) (w 0x210c61085bd08fa 0x20fc422884d0fe2 0x9c32b87650d9a 0x6bc4a140899082))) (q (q (w 0xc6c17f81c10193 0x1ff458782b303fe 0x193c32b86cd0232 0x2e1c1ed413f8daa) (w 0x1a2c56a8453143a 0x1214246849319ae 0xc2b288930b7a 0x3b4c44687fd11aa)) (q (w 0x46444b888f027e 0x22601380890132 0x9a43b389dd1481 0x213442185bd08fa) (w 0x21144248841109e 0xc74006413f804e 0x36dc114814d8636 0x232408a88b11e0e)))) (q (q (q (w 0x304101414f9176 0x26920abc9951052 0x11f43c6418382be 0x17464584d90c66) (w 0x12140c1419b8842 0x4fc0a7819b0d16 0x66e01380890216 0x36dc11481eb0299)) (q (w 0x228444e889b113e 0x42c09f819b022a 0xdc09e414d8112 0x31c061896d02ee) (w 0x1ea421088b90c4e 0x11f417c874f1412 0x232c45988bd0b7a 0x53c0a687eb114e))) (q (q (w 0x9c044813f021e 0x34446a40378216 0x11f408f40899172 0x210c42080c78b7a) (w 0x4f64268849108a 0x53634580e71081 0x21244228843027a 0x9f434a413d909a)) (q (w 0x27ac48c822d0456 0x207c6008b0f09d6 0x195c3b28849027a 0x21343f88843004e) (w 0x304c30f413d908a 0x13643d38921190e 0x100c20d847d0d02 0x30c00180f91882))))) (q (q (q (w 0x1cca001c8a5112e 0x230c4698a050476 0x22920a7c0050a5e 0xe001814f0186) (w 0x1a6c4648f070959 0x234400188350a26 0x4f401b80271176 0xaa42d7861c8007)) (q (w 0x16c31982af09b2 0x2bc08f80f908fa 0x22fa02dc8d50e82 0x4244fb81590b7a) (w 0x234c05e84850476 0x14297805b0d16 0x1d943a0828d11aa 0x9c09e80030cae))) (w 0x5806e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,26910933010),(1,614084153027105075652920352800),(2,42041865944079562525628361584081903648),(3,1761313),(5,532377693172809480414463885446),(6,31133529438105015014473746),(7,20771641885507237005834917158242762785),(8,1728663),(9,16711606407),(10,12952879201),(11,117660295028871),(12,16711688298),(13,963870935370252352),(15,139102583791803),(17,14698111115),(18,119309226369078),(19,1116998273187340320),(21,7114334241),(23,886458767812100947158298460215),(24,50029926727699),(25,76171477031510404481728626),(26,299616249887962148147464192022),(27,74960485203569018073776155),(28,30226503090549710876065819),(30,104581233963612967367802962),(31,1794187),(32,1581239),(34,1121499123901980838),(36,166030081343529),(37,12885737505),(38,8080110801832988901398),(40,12282028065),(41,69955653855569445169670854628402978838),(42,8080493645739030790198),(43,9297996782746332479514),(44,7969961764346053001242),(46,990912328974418034),(47,3689727158896883417106),(48,136349643374625),(49,11437499269896189689875),(50,968390482211733654),(51,1139532216457232412),(52,11437499287489785290790),(55,14362787926),(57,1135012671696666656),(58,33067857354168633469377841093755266830647962124320),(59,9335174016365933805682),(60,2312442300355490579888528234397719),(64,20605468108575070027442318022581485602),(66,1121520566727778418),(67,14698045552),(68,66196621548096044747604065),(69,247613398103517349159771635746),(70,63229435633763),(72,11437526317885521584153),(73,58337312380965101916790817),(74,14020660471852618743868),(75,118210050277488),(76,119859250462747),(77,122105677195626758332022818),(78,2332739577028079424280246563848210),(80,134704738541683),(81,12214255649),(82,120405785362544),(83,65893172301810159049170976),(84,626455695180450689506892840987),(86,1017933376915390550),(89,37783101309057959738138658),(91,9335038907826484879514),(92,747746613513742394649817251884),(97,136351723864161),(99,35726714374722786295161659994768416800),(100,93696215596106098189680681),(103,792357796619728951528634794016),(105,623996740285035259453069795383),(106,58033051545496714509549610),(107,117659959230615),(108,13577312604388663763017),(109,931007081019790585770514645048),(110,819721659480547360),(112,508960090112991264),(113,3689641577308280340498),(114,708177872841491424612241301536),(115,2515318406800869481699318296141856),(116,8338914727844826472562),(117,105560633253921),(118,1135043459768008818),(119,118211594100871),(120,5030488229360820918221381906645024),(121,7121285471904203939954),(122,20771641885506934774380013500949086241),(123,9335174017465378832498),(124,118211594346631),(125,475406758482024972654456791073),(126,1393959929388077116456099580447658356863565858),(128,981901281160552563),(129,71946777714161043026866710741497757728),(130,7084112709995976728602),(131,118761685827735),(132,206724829847640),(137,12550856818),(141,138551351017505),(142,981886985563242550),(143,972895729293926497),(146,4206132398073284149271),(149,282282671080314557489672880154),(150,8117553791813754781834),(151,12885819425),(152,55010736888359453643423776),(153,124258907758706),(154,9150454358104304099480),(156,1116998272918880288),(157,30225174866425209982042135),(158,74960485203569018073989152),(159,614084455258559995803156824096),(160,2312442300657795826272079993585682),(161,9297978718315480530976),(162,202317723639856),(163,136902151151792),(164,767579347320991777959719657505),(165,20771621605576233774097302412956287008),(166,35560621722478482766059955953986912288),(168,76169041795535761282826272),(169,20065828882),(171,614076294639937354777974235168),(174,12618090913706902478881),(176,157232310468630),(178,1134992874849968189),(181,864793386929291296),(182,292766415063351325),(184,66196621237316332162383894),(185,105565599039531),(186,35736879628313),(191,166030618214435),(193,66194370657973198062354459),(194,80273610948643),(199,136353804058713),(200,864754907847589938),(201,98416089710726),(202,124804368777350),(203,34714767393886764328940354632340517085829843591202),(204,14905419600110310195234),(206,2398324453952643661847),(211,194621209362531),(219,64986884067238024915853447),(220,11275657350),(221,3689785713937504026653),(226,517972787999858726),(230,47834259308599),(232,76171477238713925323776114),(238,3689583026114474033170),(240,262473513724754998369123106850),(246,1342130966965354539),(247,4169450606049607680042),(248,960679253881880512021227913248),(249,11544125578),(265,1135043456009134108),(280,21944877074),(284,995415928333795526),(289,2515303549404408924402198767779874),(296,513442246847520795),(297,76169410843047363365789728),(301,1116992773347344471),(303,100617327632498),(304,102816350888050),(305,837769598330101906),(306,124258908258418),(307,819754100241612915),(308,1117010367815032890),(320,1135043460169924701),(323,819707912430960662),(335,100063074779158),(337,34457595885251622315941920),(339,9298140877039728263200),(341,2213875032562933694490),(345,11806461178467179749408),(355,109414686451030577359183970),(358,58830449360938),(359,1116998266073391137),(361,990912328974811250),(362,34155991763780352531103776),(364,6715299437806755446816),(366,47834259308566),(372,972895731106128019),(380,1135043459901522009),(390,6751801097942783492122),(396,93698872256067711965380630),(401,986406526297202802),(408,517963990832963606),(414,1139547061542723736),(421,1441214007528095800),(422,1441187618913452064),(424,1441187618644951072),(425,34759015656392788417978390),(430,3948053620326769426450),(433,9150449851748313432096),(434,1116992770662735904),(435,179227241062471),(436,4612231017211802509372),(437,1666451723256750181),(438,1805998431794724936),(445,179226167279687),(459,981890284365807643),(462,1396146674501820438),(463,14943150779228225798166),(468,544748025146276650297196699793),(470,13288218699),(474,181425459003467),(475,3911160149773751246920),(480,13208765039629923311654),(482,563012083009683516),(487,113643491678320666228826199),(488,15200626076826045120544),(489,76170370280882236046180384),(495,1139547609016713330),(496,26642497554),(500,4612203994514123972650),(501,106110590083105),(502,27179368466),(508,3689781206491062698056),(509,282280555275775397087943393303),(514,30226503189645946920697890),(523,846853145309220564801958363154),(528,120410953375858),(531,120410684416114),(532,10469900321),(534,981901281160478835),(547,27447803922),(551,1787984033285242952),(552,1824012830304206920),(553,1747451636638908488),(560,1540279456911474758),(561,1540279456911474710),(563,26297162157928486757777430),(565,26105626642),(566,26374062098),(567,63140865398124028221031242144504447048),(573,986406528108871734),(581,1540297598853333017),(584,37782879916581337575079970),(590,57181517660198),(592,36272091640008665385730100),(597,276899572657911084732245871725231149004965029429477410),(599,3991996744684384869592983271290146467577380898),(600,7626493056676983223126425174900808),(601,563013732679901276),(604,222657211809819),(605,1017933926738837618),(608,1558296054712647706),(609,1558296054712582170),(610,1558295504352788506),(613,3800479667737160114194),(633,14942425704640249831496),(640,139102516387954),(642,6125535306748698970788585317613586),(649,432),(655,1585320401323098144),(657,757653760826863226768471777298),(658,311),(663,227),(669,213858702868503),(682,61146921975065661993044060364001869858),(683,891425031574052344718489354278),(685,3689614557359917858856),(691,62129386946608),(704,12987016787981905887309),(707,544971293066526745),(709,1824007880823816219),(711,16643866729),(713,4612231017210795745367),(715,1657386792527921232),(716,1657386792527921200),(717,1657386792527724592),(718,4612122917624860860448),(720,1017933924591100018),(722,16980025523),(727,134704335839346),(729,134155586650226),(734,2515318406800869481699318296150048),(740,13724918087124272185396),(741,931043344219167655751412285492),(742,981902928548782195),(743,139104933027954),(744,136905641074802),(746,563013732344275036),(747,16980025458),(748,15052993577442018426905),(755,626446022704158281875865084041),(764,864771402066083873),(766,9334597490181950144537),(770,1121523865061097589),(776,842271545871089778),(777,1711436585663037500),(784,111829881547431942942285874),(788,2140065535520911147026),(789,563003285641101341),(790,2535548817784198423395765091368994),(791,139104932520117),(793,53332488683552),(794,1042382087290659613793833115686),(795,1017933926604423282),(796,1441214007528095776),(799,9298276030116244635762),(802,14315123789751604543522),(807,3449143),(809,3514655),(810,3547451),(811,413),(816,864754355071877158),(825,3383583),(828,2312442301262406305528384630046738),(829,1121530462063755417),(831,14499591230488700059682),(833,14794739135668052885538),(834,517972786523103285),(837,14362820694),(840,3186987),(843,48384350666807),(844,3481903),(845,3547439),(846,282280554095039643588122443794),(852,120960977617035),(853,950359589014364275),(855,3547447),(861,3416379),(862,1139534964968824946),(865,13651725657998325841970),(866,2515266397298923014271456770277404),(869,80273610948709),(871,37783101309053562094321696),(872,4612231017211466883163),(874,420),(875,3547457),(878,3252597),(883,80273610948710),(890,424),(891,416),(893,428),(896,3514711),(898,3383643),(900,3514715),(907,9298023790046486437952),(908,76473745564587181741637746),(909,931043344219167655751412547668),(912,2312442299146564760276648040136722),(917,3449191),(918,3481959),(919,2957639),(921,32438948806682),(923,124259646742642),(924,3416427),(926,3481963),(928,2147696662),(930,62126769504288),(932,80273610948714),(936,563012083009781840),(938,3416435),(939,3449203),(945,11806479192865622130736),(948,1288077325875019802),(951,563003285842886688),(954,8338914727845095194738),(956,35738154827808),(958,9003029041347177382002),(960,124259378307186),(961,563003285842821152),(971,1121516168412733555),(981,1017933926738862194),(998,559615093345517799776568885302),(999,1368201),(1011,517972787932479526),(1015,819735405792378934),(1017,837749804301860922),(1019,864771402066083904),(1021,9298280510623979987059),(1028,13960265803),(1032,63779392733266),(1033,1139547610090455154),(1042,63228898705446),(1076,34760307054594133097775138),(1080,1099002568590942322),(1084,139104932954226),(1085,4464580488031405129753),(1086,1139547061005746291),(1087,1139547057247584371),(1090,9335169510015111487603),(1098,517967839459205205),(1105,32989308665882),(1116,986406526230118514),(1120,58827899101234),(1123,139104932823154),(1127,1139547607271710834),(1130,100614307520609),(1137,136347026006112),(1138,136349643227225),(1140,12416630951),(1144,517972787932512298),(1145,3221569574),(1146,3449209),(1148,12987052816778924843040),(1149,119311441690777),(1151,3689736170494453416007),(1154,13872496542763753201752),(1155,119859250511899),(1159,12550815916),(1160,436899196801646618),(1161,32989308600346),(1162,53332421566489),(1163,842273197957398643),(1165,544999334170386520),(1167,544997684231667760),(1168,14228791441),(1169,3547423),(1170,1360143716006101034),(1172,1441214007528063008),(1175,6863017558368784285811),(1180,50031738748950),(1183,120409074098323),(1185,11437526296992653131814),(1189,842273746907775115),(1190,50583642456090),(1193,1288061931168702486),(1194,1121523864993988761),(1196,869297544836251801),(1198,517964540790104090),(1199,3514721),(1203,35737886392352),(1206,1134987379708313724),(1208,76473745587107379573063794),(1210,139102919434394),(1213,1139547610090717298),(1214,100062403944471),(1216,3449175),(1217,1139547610493419634),(1220,139103053766856),(1221,1117010367546597430),(1222,563003285104230429),(1223,3416445),(1226,1116998272918749241),(1234,66194370657973198062354454),(1235,136903627563161),(1238,9187464955233519591538),(1239,63779392602162),(1242,837755299443515453),(1243,1134992875118403645),(1244,13208413754460270542886),(1245,76472712537912401219207283),(1247,8080637785666051260531),(1248,7718330464),(1250,116560246309013),(1254,7895909108658951888924),(1256,3481969),(1257,138553096110173),(1264,936842740469153928),(1265,119858981978151),(1268,102816753819802),(1269,544997684231733304),(1273,35738154893344),(1275,58827831918618),(1276,1116998267818156087),(1277,14020088509751939129436),(1279,1116992773347344434),(1283,1612345298024710199),(1286,96723216019022085041291296),(1291,1139531116342493384),(1292,1017931725836279922),(1293,58827899101210),(1294,968391028141899890),(1295,990912328639144083),(1301,13872514559911175979064),(1306,62871669612204502599942280),(1308,1139547609688015048),(1309,517973337956999210),(1313,1116998272919207993),(1314,118761685852310),(1315,1117012560395837527),(1316,13577366650333239574576),(1317,837732757307605030),(1322,108203325485551235583762470),(1324,13208706526370006368314),(1330,13208733547967770591296),(1332,105560834596928),(1333,3408064),(1334,136905573990600),(1336,990463861641951598581708652594),(1337,100617260548230),(1339,517972784979566618),(1347,118211594494102),(1350,120410617782426),(1355,563003285641076761),(1358,981887535050621074),(1360,13356005721448725102666),(1363,106115221397657),(1370,11879637126),(1372,103371201177185291808202822),(1381,1396146124410372123),(1389,13208413754460270772294),(1391,1396163716999209010),(1393,1414189112973811762),(1394,136902150955161),(1400,1121530461929537689),(1401,986403780672577675),(1403,11806425149669825052697),(1406,13556654151),(1407,563012083009585200),(1410,10551947485560401297437),(1412,123617277192009961460531234),(1415,544971292731113504),(1422,1288082823701569558),(1426,10201727009),(1429,1139544860774793372),(1430,12885770273),(1433,119859653066785),(1434,562985691509030944),(1440,282280554095039643588122443799),(1441,139103053611165),(1452,12550594707),(1453,12214992935),(1454,1378133375638200343),(1456,10201382945),(1460,114852565094406983399596124),(1466,11437526317883373985814),(1469,8389501024),(1470,13577348635934797389872),(1472,563012080190840864),(1473,6641625096038661234721),(1479,136903762043084),(1482,14832836817),(1483,12987070831177165439005),(1489,869296444452053127),(1493,12886179873),(1503,1288059731944095769),(1505,11031603344631304355874),(1506,6494033124652764766344),(1508,118210050842771),(1512,139104932790485),(1513,1139547609419579592),(1516,986399382491603098),(1517,13651153627726985224245),(1523,13208413748962376736809),(1531,869297543158374545),(1536,9150449853955188408377),(1540,106114214731921),(1547,12618090910408166268950),(1552,119859250593819),(1553,1121502421430042769),(1561,1116998272986169441),(1566,13873068541702501728352),(1568,118761685704839),(1576,11806479223652350337056),(1577,114859759342597481028821024),(1581,14905419607257672720418),(1584,120409073991837),(1591,106114483224721),(1600,11879669898),(1603,118211460284551),(1609,11437499272096421175334),(1610,445884953365118994),(1612,777520040665260331767880409137),(1616,105565598990369),(1617,16912326752),(1619,12214599719),(1620,11585118260682304167978),(1621,1360149214235279398),(1624,981884784526180375),(1625,1540279456911474743),(1626,102265051283483),(1628,12886081569),(1629,562985691509047338),(1631,837768498281513018),(1636,995415378779332754),(1637,139104596877450),(1642,12214730791),(1646,224308023312483),(1647,837753100084658209),(1652,100063276458038),(1653,869297544769151130),(1656,7969961829223346929810),(1658,136905573728423),(1660,842273747645841542),(1661,13577348635934797389889),(1668,990912328639144093),(1669,9187460452737296728210),(1670,1630362445917470779),(1679,136353804386393),(1682,10470162465),(1690,819740898048262171),(1693,106115020071065),(1701,13208386729564038815782),(1702,106113677443100),(1707,896344757853309730557782392874),(1708,1116958686003912803),(1709,1135043453861634153),(1716,102816619405459),(1719,563012083009732650),(1728,9150553451042148909206),(1729,136352327729185),(1730,139102986543307),(1732,9150404784419448447030),(1740,562999985562935328),(1741,1116998272918880313),(1742,7305743912039919829127),(1747,995413729243398294),(1750,114362766925959),(1751,96718677800160054364004384),(1753,544997681681326112),(1754,120410617364555),(1755,62126769537056),(1756,181434116046923),(1757,968375087236694151),(1762,98967590625448),(1765,117659959230487),(1766,102266795638827),(1767,98967590600800),(1771,83566575018007),(1774,1630433370859986986),(1775,136351656640551),(1779,1396163716999208998),(1780,65289410679054060817121415),(1783,6490985157319089344654892337651744),(1785,11437373171306787553299),(1786,891425033308082321392344514600),(1792,13356005721448725102651),(1793,7674710320360367202444),(1799,91284894117785883143143462),(1803,6863017558368784269427),(1805,106114885968032),(1819,14362001441),(1825,921139219441970303187357696050),(1832,138550948364331),(1833,12886147105),(1835,1103450635766685788),(1840,136902151151776),(1842,7870322672226120327016601966919714),(1843,4125806661722910743014263376384913609589063714),(1845,1121530461929758904),(1848,950361788171845811),(1849,16980582581),(1851,8117382631936224346265),(1855,487304290122605574901487157182466651111458),(1859,4612231007314721300512),(1862,13577366650333239574593),(1870,12765664862997775466522),(1876,139104932815061),(1877,1414190210337841178),(1879,12765664863547799822362),(1882,828762946549137542),(1884,1116998822540869784),(1888,119857237327899),(1897,981886985562406939),(1902,864787894874734625),(1909,8117346603139205382289),(1911,199018785882147),(1923,136351925076011),(1928,842259452384034912),(1929,1612345298024603689),(1933,102262299713594),(1936,139104060399773),(1942,11142315362309506523184),(1944,1396214294466838550),(1946,108203325485551235583762487),(1952,837755299107913761),(1953,13208386729564038815799),(1954,1121523864994062489),(1962,12483166251),(1963,12148154512),(1972,106114483200145),(2003,1135026965348057115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2572876 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7402dc2c91681 0x36dc3a289f70636 0x2284146889f1136 0x50429a8cfa829f) (w 0xc6c18e82c90172 0x5066db87450452 0x9c3a08005029d 0x1601b813d0006)) (q (w 0xc6c18e805b0e65 0xd8c6e687451056 0xc01383651b66 0xdc0028741027a) (w 0x22cc06388a6800b 0x9c00188cb117a 0x39c453405b800a 0x232c02d80c78d16))) (q (q (w 0x1445e88b3004e 0xb41ba405b8006 0x2484035806d009e 0x1f2c3d48a1d02ee) (w 0x2d410f868b0fd6 0x20dc0a880e502da 0x1d0432980af00b6 0x9c00180050df6)) (q (w 0x1fca001c13d006e 0xfc210832301f2 0x4fc424814d000b 0xc421884d108a) (w 0x64c25d404f804e 0x168401f842101f2 0x286c350852280b7 0x230c035c3ed13ee)))) (q (q (q (w 0x65402d406d902e 0xc8c50b803b01f2 0x2bc21088b9150e 0x1aa40c9403b8e82) (w 0xa3403640e584ca 0x203c03588be80db 0x1a2c05e806d0282 0x1d043a5869b0076)) (q (w 0xee14686570a26 0x22e407c832312d9 0x232c063803f0842 0x23444598741015e) (w 0x9c027803b117a 0x1dd201dc003006e 0x304345804f8a5e 0x39c414406b906a))) (q (q (w 0x1da44be882b1062 0xc035804f0d16 0x1d0437d8653004e 0x27ca001c0370076) (w 0x2b7a01bc8350556 0x207c600876904a2 0x15cc67d403b804e 0x211c32b874b1092)) (q (w 0x1ae001884d108a 0x2cd44f982c501c5 0x45444b87fd111a 0xc8418683210232) (w 0xa62036c00300d6 0x1912063cb750cf2 0x31c29d82510192 0x11f402c40c7822e))))) (q (q (q (q (w 0x2104064c4df0ede 0x31441598333018e 0x211441f881f1802 0x193c42187f1109a) (w 0xc32b86cd0daa 0x37ba063c02700da 0x286c071ced30232 0x1b3406780c70642)) (q (w 0x1b400186070cae 0x2134628803a818f 0x1da409888268077 0x31c345803b01c6) (w 0x1b5436686530c9e 0xc03686570df6 0x213404488408077 0x2104134818280db))) (q (q (w 0x42c036868b0216 0x22e2036c0270076 0x316c0f84005800a 0x1b3462883ed08d6) (w 0x38e05e80c78cae 0x1d0405780050d16 0xec013800300da 0x1642687f11086)) (q (w 0x1b63f484f901d9 0x1b404485870f79 0x108445c805d019a 0x3c1c081405d8216) (w 0xc842898b35051a 0x226c063406d9162 0x1c0423184851002 0x18fc201815f0df6)))) (q (q (q (w 0x454085852f0c6e 0x43c02e806d0d16 0x184a02ec3210c0e 0x172036c5370a6a) (w 0xc002803b004e 0x226297805a80bb 0x9bc0fc806d0d39 0x244c0e18771017a)) (q (w 0x195c4f987411146 0x174044868b166a 0x9c14680050642 0x20d2002c03b0006) (w 0xc844f9860701a6 0x176001800500d6 0x36bc0ab898b0305 0x195c366810b00ba))) (q (q (w 0x14035804f0d16 0xee01380030076 0x1d04162807b0e41 0xdc15588a31226) (w 0x70c3b8806d0076 0xc8459a865713e6 0x9c001800500d6 0x23ec52283748007)) (q (w 0x12341fd894c800b 0xf4c26f859d0926 0x244449c885910ca 0x14ec410403790aa) (w 0x124c246811f08a6 0x39c2de868b08fa 0x244401b860710be 0x218c42c87f5004e)))))) (q (q (q (q (q (w 0x215449c839710b6 0xc42b80031072 0xee02d8774806f 0x30441085a10035) (w 0xec3458485009a 0x9c01b8863007e 0xc42b80030a5e 0x13d4235870a8007)) (q (w 0x18842c988950496 0x3a741e3889f1382 0x1b544ae87090eae 0x210402581670df6) (w 0x38dc0b788011b06 0x2ccc04c8003000e 0x65a00dc00302de 0x17a013c4890902))) (q (q (w 0x122438d40378912 0x13d438686dd089e 0x13d41b6870e8077 0x15d41e58596809f) (w 0x130c21a803b00b7 0x195c3b2874b098a 0x101201dc6fb0e12 0x4cc482405d8912)) (q (w 0x226c400840300ba 0x1224240804e80bb 0x10f41bc804e80bf 0x253402f890508c2) (w 0x227c01d83b300ba 0x226c0b38e370a5e 0x1c0432b876502de 0x360c2a280070df6)))) (q (q (q (w 0x2df201dc0030096 0x24144f586090692 0x1034272803700bb 0x38dc26284c3086a) (w 0x195c3b2874b000e 0x2cb201bc6fb0e12 0x1d441db405f878a 0x138c02e848907f2)) (q (w 0xc8401b805f09ca 0x1d9445085450076 0x1c71b86570e96 0x21040258b330036) (w 0x26444d88011b06 0xea200dc00302de 0x31473b80ff05be 0x17e4090809f0bce))) (q (q (w 0x2eac729816300a2 0x379a01bc03f1972 0x20a44ca803b994e 0x38dc08d8067006e) (w 0x1c36a864f02ce 0x414001801b02de 0xc0b7884102b6 0x215c0288c328037)) (q (w 0x20e40d88068806f 0x20840038e3710b6 0x17600d8003006e 0x12c42c0805b10b9) (w 0x3ec2a2891b086e 0xde4659805d10be 0x1d2c3b287010c9e 0x1bec36a86970e26))))) (q (q (q (q (w 0x215c242885b0cae 0x20840038e3710c6 0xe00d8003006e 0x6e15b822d06a1) (w 0x22f202dc1150995 0x35bc40d405d9976 0x17e0c4818d1016 0x3432033c4850099)) (q (w 0x1a642088a716f6 0x3372035c5d115e1 0x7ac77782cd088e 0xd52044c6f70e72) (w 0x860108bc51746 0x32fa015c02b113d 0x3da469d80999812 0x27e7a08cdf0f22))) (q (q (w 0x20c46e68d6f106d 0x227a062cce9105e 0x124445e4015802a 0x2b2c0c381b11152) (w 0x193c062824714ee 0xe841f840c58daa 0x262427d8921146a 0x1e3c790812d09ee)) (q (w 0x28ec2b785710762 0x1ce40f5882d19d2 0xfc02080c50dee 0x1e7c775858c819b) (w 0x25d43f084ff1e42 0x2b2c085810f0362 0x193c066824714ee 0x33602080c50daa)))) (q (q (q (w 0x2bc6e589bb016d 0x1f440968b1d1312 0xec43c78f2102fa 0x20a451d856f0ae2) (w 0x194c0f5882d19d2 0x31437b87390df6 0x54066803f0082 0x43c0d88d4c816f)) (q (w 0x2dc1238a771596 0x1b543278015019a 0xcfc1f686c6816f 0x3aac03d8241019b) (w 0x4dc49c8ae31436 0x4744138ed31476 0x7ac1a0882d0fda 0x1041f585130caa))) (q (q (w 0x2b8c4f18aca81a7 0x2dc069824714ee 0x193c32a80c50c0e 0x5402086d50a26) (w 0xffc6d687ee816f 0xfc26b8bd9084e 0x1d040108dca818b 0x5ec062810b00aa)) (q (w 0x34d402b40218082 0x7bc1d8821f0042 0x20dc2b98e010ada 0x1bdc39c80b70eea) (w 0x7ac418878f105a 0x86020852f002a 0x25ec409842704c5 0x181c2eb80e7106a))))))) (q (q (q (q (q (q (w 0x20ac41488310042 0x1043ba868b105a 0x22f2010c52f016e 0x22ca02ac8a90166) (w 0xa7417f855b00da 0x3cb40d882270446 0xb4202bc05f00aa 0x12465486b7090e)) (q (w 0x232c1f689a500ce 0x15c40788a1053e 0x540f580410682 0x1b5432786570ee2) (w 0x30428986550d36 0x194c3b481150216 0x377426a40578df6 0x156a02fc4ff1e42))) (q (q (w 0x32d4036c2270446 0x1f7c79681b1053a 0x42c02b805f0fc2 0x84060876912a6) (w 0x1dd4345801503d6 0x193c37d8653016e 0x1ce4289869b0daa 0x86020852f0dee)) (q (w 0xc6202bc055116d 0x17e79681b1043e 0x56c4fb818b00ae 0x144c34d86d50c9e) (w 0x15e02080a302c6 0x22420b83670769 0x17c37c86ef0dd2 0x91400083e108da)))) (q (q (q (w 0x3040ad89f70316 0x1a6c01081630146 0x1b5428987010c9e 0x12d43ba868b0df6) (w 0x2dc00a852f0082 0x209c3f6812a8003 0x2dc00a80411da6 0x223405940218002)) (q (w 0x4646108fa70ffa 0x14cc298853c8113 0x1b54395805500da 0x1560f588f30316) (w 0x228446580c91125 0x27dc345829500aa 0x194c04487690e82 0x1b456540558df6))) (q (q (w 0x308479681b1111a 0x1b5432789070232 0x156a036c5130d36 0xf42e58533038e) (w 0x100c0ff833f026e 0x99447986c70ebe 0xa5414883ed1026 0x2ec0c5823b047a)) (q (w 0x1b43a089f71436 0x1d9438480550c0e 0xd0401086570df6 0x2dc00a81eb0a5e) (w 0x15dc19f40018002 0x22dc0d381691a1a 0x17c39186c7113a 0x1a6c39c860707da))))) (q (q (q (q (w 0x62c11e82450c9e 0x1b5428986f700ae 0x56c06089f71436 0x58c0038e370146) (w 0x1041a080b70002 0xfd42374001802a 0x223c06488bc8043 0x1561d888f0807b)) (q (w 0x38da02bc49301c1 0x1d0202fc00701ea 0x1b64fb8a1b024a 0x30405d823106f5) (w 0x2de1f482428113 0xa74124823f06b9 0x34e36a864f018b 0x2d43458f450f65))) (q (q (w 0x213405b80d30182 0x292c52a85430a92 0x211c3f8884314b2 0x207c0d886d50e56) (w 0x262070c8450082 0x32442785d718de 0x1dd40be883f02be 0x30405a868b0f66)) (q (w 0x207c3c8852f1082 0x442480e10082 0xa6c13782508133 0x2643a080ed853a) (w 0x207c42281b101c2 0x212402086d50c9e 0x145c25940998002 0x38620185b91966)))) (q (q (q (w 0x4420809f0131 0x8fc1ae80b68003 0xa7452585490492 0x1fc442181b114b2) (w 0x193c423881f108a 0x3b204cc6d50e56 0x2244dc409f8362 0x23ec0838004816f)) (q (w 0x582002c37506fe 0x27e49186af013e 0x90434284bd0615 0xba2076c5130caa) (w 0x39c44bd40f58846 0x36d416640fb9026 0x1b543ab85ad0806 0x40e2a2887a81ff))) (q (q (w 0x41604885450f89 0x38da083c3370941 0x175c07d410f800e 0x4763c5805e81f7) (w 0x1208fca1d0009 0x1412090cb8f17a2 0x6c44928df30312 0x29e053889c824b)) (q (w 0x4ae3cb8b8f17a5 0x1fc442281e11249 0x4944038e66825b 0x9d40968247063a) (w 0x8a46db801b0e8a 0x1abc34d86570d9a 0x49636a87570a26 0x1d1415788cf1655)))))) (q (q (q (q (q (w 0x14c42d4412d8b9e 0x1ec0a941318a6e 0xa6c0c481fb03da 0x6c44928c93052e) (w 0xc6c0d58e668267 0x201c123831d1926 0x8a41a58133108a 0x8a4099834a827b)) (q (w 0x4fe6f9846a8267 0x79473386450362 0xadc15883050312 0x4c4087813d068a) (w 0x150c3024141848e 0xddc201853f135e 0xa74057847908ea 0x1b5439585130d5e))) (q (q (w 0x6c40a6c06f094a 0xabc45e81250f96 0xa343a28b8115ee 0x4c432b86cd0bca) (w 0x53e12386d50eae 0x224a09fc13f1cc9 0x32820a8cb811b32 0x32643b141538002)) (q (w 0xc8436b86af0caa 0x566114859882af 0x22da07ac4a501e9 0x924538408d811a) (w 0x32ac0fd835d0d06 0x15142a486390562 0x20e4424816b0362 0x211478d8a59108e)))) (q (q (q (w 0xa3400087f11086 0x144c34d86570d9a 0x57e36a87570e56 0x299479685911a19) (w 0x216c42f885d14d2 0xabc0a64161851a 0x4f43e181250362 0x1b3414688bf116a)) (q (w 0x91c09886af0cae 0x1ce40af81610eae 0x1a6c36a872b0dee 0x230c2f280010a26) (w 0x1b3445f8db315ee 0x1ce40af81610cae 0x1a6c36a872b0dee 0x324a092c0010a26))) (q (q (w 0x23040d88f2d0686 0x3c844f1413d848e 0x15540cc85710b16 0x8a43a2801b1956) (w 0x4f445b80dd136a 0x23040bf831b063a 0x58409281eb14ee 0x40af82470262)) (q (w 0x195c3a586cd051a 0x1cac28986af0d36 0x1bdc39c86d50eae 0x58441c40dd8c0e) (w 0x1cac289869b0002 0x49637b87390daa 0xd742d682731021 0x152405f8cab08be))))) (q (q (q (q (w 0x212404c81b1140e 0x211478d8a59108e 0x144c34d828d1086 0x49436a87570e56) (w 0x50415d81328133 0x195c36688bf116a 0x144c32a86af0d36 0x181c09286d50eae)) (q (w 0x2fe06e810f0132 0x7ac09e897d06a5 0x3740878099017e 0x144c357869b051a) (w 0xddc1d64099824a 0x281c5508e8d017f 0x3c6c4238849109e 0x1cac32b874b108a))) (q (q (w 0x49437b87390daa 0x53c06740dd8132 0x1b341468001117e 0x37404c81250cae) (w 0x7ac09e805c819f 0x4fc087405d848e 0x22d406781570362 0x4c402e880b118a)) (q (w 0x49404c80dd048e 0x1b5434d86af0eae 0x6240bf405d8a26 0x15cc19985548133) (w 0x26244ba8a38819f 0x22fc1148a0c81bb 0xe0008002824b 0x14bc02e828d01f5)))) (q (q (q (w 0x18cc21d85c88263 0x2ec282413d8966 0xac415b869b027f 0x36dc28981b1013e) (w 0x210c3f888450e8a 0x50600088390452 0xac4199874b0aa9 0x8a43a28db70cae)) (q (w 0x1740a0414d9b66 0x30f20a0c1531092 0x4c4001414f879e 0x21643fa80b28263) (w 0x219442e885f0282 0x22f2059c0010262 0x8a45c088c51e5a 0x316c12283ec82a7))) (q (q (w 0x3d5459a8ca91976 0x2640a988ad1196 0x504289869b0caa 0x2b7a0a9c0b30262) (w 0x229c07e82b1047a 0x200444d88a11946 0xac28986af02de 0x4c400185e5021e)) (q (w 0x54c059805d0282 0x22fc5c088c480bb 0x89411f86c48167 0x27cc4b3829703fe) (w 0x249207ec5130d5e 0x12ba098c1e70442 0x1b341a68967065e 0x50636a872b0cae)))))))) (q (q (q (q (q (q (q (w 0x1e20a9c2b71cfd 0xa5c14d832f044a 0x195c366834d12ce 0x1a2a03cc5130d5e) (w 0x21541cb80c90b3a 0x55e000883910ca 0x21744328a691541 0x4403b415f90be)) (q (w 0x40ab885682c3 0x59e06c802082af 0x15cc26f87830ede 0x21144278841107e) (w 0x1d2c42188471092 0x5ca0b6c6570ee2 0x1a6c02441738002 0x144c6db87450102))) (q (q (w 0x28c41587ed19d2 0xc2f2852f01f6 0x20c440f80011042 0x2e0402e88371b9a) (w 0x4051881f1042 0x29ca07dc05d1062 0xc2c3a0823b015e 0x29ac43286bb0152)) (q (w 0x21740b98a6907d2 0x294000883910b6 0xfc07d80030026 0x18a43af8e4282ef) (w 0x1d5413a818387da 0x1fcc0388a6b1b6e 0x43f88f1b02d6 0x4c05285e500ba)))) (q (q (q (w 0x61e01f80fb0006 0x16e464a82fd0b51 0x6a467a81bd11e6 0x3ad470b892f00e2) (w 0x1d5418d831d055e 0x45358db70e8a 0xfc00980a50452 0x61c00180fb0c5e)) (q (w 0xd720c3c1770c0e 0x1fcc78983e900e2 0x211c4228f1b109e 0x9d436a872b1086) (w 0x320c6c7451b6e 0x2e403888b31ca2 0x634129831d1702 0x36dc3a2869b04ea))) (q (q (w 0x8a402e80010a26 0x4c0528177030e 0x3601f80fb0006 0x6ec2bb824b0199) (w 0x28ec50d89f701da 0x29a41cb8855059a 0x216c42e817310ae 0x20e43fa885910be)) (q (w 0x16b2038c00d0002 0x60c018841100f6 0x29ac6db875504ea 0x212478d816b107e) (w 0x179402e80010fe2 0xe2c1bd40cd8006 0x14fc2b38891013a 0x15240f58301104a))))) (q (q (q (q (w 0x1cac265819911e6 0xfb423686e90daa 0x27632b874b028a 0x2c434589a70f85) (w 0x4544fb8741017a 0x2e2058c0030496 0x1d1413a831d013a 0x1a6c02e82291b6e)) (q (w 0x204184409d8a26 0x23461080750092 0x22b445b8f55117e 0x1a6c04c80b1013a) (w 0x29ac28986bb0e72 0x3ec00185e50002 0x1c60068071019a 0x170422840758c0e))) (q (q (w 0x175406c83f50332 0x9d478984df03ce 0xfa42b98e8d1b6e 0x211478d816b107e) (w 0x26442188471092 0x1d2c34d872b02a2 0x144c36a807300e2 0x340ab80010cae)) (q (w 0xc7402d400d80ea 0x7ac03688f30636 0x61436582291b6e 0x1d243fb87f30dce) (w 0x401f85a1014a 0x14bc001801300ba 0x21741cb806c80b7 0x17400088390fea)))) (q (q (q (w 0xabc735812c80e3 0x5b43a285cf12f6 0x14bc00185e51092 0x1d63c08bd080e7) (w 0x4b47aa8c210e65 0x14bc409823b00ea 0xc02d807100e6 0x3e9c03680b28103)) (q (w 0x26403981510102 0x144c34d805b00e2 0x89c0cc405b80ba 0x176265821d07da) (w 0x263c036c46f0a3d 0x1d341fb83f512be 0x1c62cc82d50ea6 0x1c141cf807d0981))) (q (q (w 0x1ce25c83ed0ce6 0x1c4c3b883d100d9 0x151c0cc807300db 0xccc19780710a92) (w 0x3402d80fa80e3 0x16e13a80ce801b 0xf7a039ccc9118d 0x16ca040c25f084e)) (q (w 0xfc04081950326 0x172040c5cf0026 0x2a44fb824b0482 0x144c34d80010fea) (w 0x28ec2bb85350a4e 0x6a470b409d83d6 0x12c317809d1956 0x7ac07d8e5305c6)))))) (q (q (q (q (q (w 0x144c34d8ca1165a 0x40068003025e 0xfa40758068813b 0x328459681eb0a4e) (w 0x408d8a6b0e72 0x3404e804b001a 0x1d44b840698002 0x16842fc40758102)) (q (w 0x103402e4081807e 0x217c42b84df129a 0x9c4190832910b2 0x4645718a1b0316) (w 0x1d408d80811666 0x29ac28986bb0d36 0x1c009852f0096 0x1a459681eb021e))) (q (q (w 0x3400180011942 0x1cc4bd400181f6 0x3617d80008007 0x17645d83e911a1) (w 0x23142c789f91455 0x195c3b2882f1186 0x1d602e88c880d3 0x20644e8ca31475)) (q (w 0x26fa04ecc610001 0x15604388b700aa 0x2040c081113d 0x1844000408784ae) (w 0x2a60948000814b 0x2058c1270001 0xc5400040b38246 0x2f618b80008173)))) (q (q (q (w 0x7b2066c3130001 0x98400040cf801a 0x3b64ac800081d7 0x207dca1f0001) (w 0x1f34000411595e6 0x48e0068b5c8233 0x2093cd090001 0x2d64000412993d2)) (q (w 0x55e0068e0e82a3 0x20b5c00d0d89 0x33ac000416d9e22 0x5de5e4800082e7) (w 0x20c2c94b0001 0x245c0004187953a 0x64e4878000831b 0x2089c1130001))) (q (q (w 0x1140004135826a 0x65649f8000808b 0x20cbca190001 0x7c0004017802e) (w 0x66e1638000803f 0x2079c0f30001 0x524000419f97ee 0x69e67c80008293)) (q (w 0x20d5c00d0545 0x25c00041ad9ad2 0x25e00686788003 0x3f204fc00d013d) (w 0x3403c40fd801a 0x36006818280f3 0x1ec03e8ce90b59 0x74401941838176))))) (q (q (q (q (w 0xce21080e90f56 0x1944c48d85142d 0x13244634065950e 0x178c39b86a881d3) (w 0x1eac43884210066 0x6be6ac88ba8067 0x6ce41683e9106d 0x20c400087690159)) (q (w 0x11d45e88100815b 0xfd42b9846e8203 0x6d64158831105e 0x22420aacb4302a9) (w 0x224c447889907d2 0x99c13f83568377 0x2b676080ac837f 0x6ce41781b31061))) (q (q (w 0x29a20e0c3e90f3d 0x1740cd83690292 0x176087800700aa 0x1f8a074c0e912f5) (w 0x52676087eb13f6 0x1b9a0cdc1e30171 0x732011c0a90046 0x2ae4523898b0816)) (q (w 0x2a637d870100de 0xa9a0e1cd5710b9 0x44402c41c7890a 0x2841ab41c988fa) (w 0x2423a8c811996 0x7c13386ab011e 0x5f45ad40a1819a 0x68415782f7052e)))) (q (q (q (w 0x2464081f306ae 0x33411d82671c36 0x78c0d986d50c9e 0x16e40a440098142) (w 0x1e5c02c8a6d0222 0x273202cc6570ee2 0x11f402c806f160a 0x5ec04089d30c66)) (q (w 0x1bec32981b302fa 0x1e8a02cc1630376 0x4463d487a10382 0x3ec5468da700dd) (w 0x1aac04782af15be 0x3340b9823b04ce 0x3712047c03f03e6 0x78c02c8c6f1846))) (q (q (w 0x6cc004808f0222 0x1b5432780a103c6 0x356c7a140098172 0x16641b88bd118a) (w 0x208424280c100a5 0x379a029c06f10c6 0x21fa047ccd51b36 0x3252050c87d0416)) (q (w 0x14c42b40fb8062 0xd2029c0070daa 0x377c4f1897d02b6 0x1a641148cab124a) (w 0x14c051810f0dea 0x29ac3aa800706d6 0x1646d980d4806b 0x1a403a81b30272))))))) (q (q (q (q (q (q (w 0x162029c6f50e5a 0x1a40d9805500ba 0x1bd43968a6b0e72 0x14c00386d50c9e) (w 0xd46cd829e80ab 0x14c08780c100aa 0x2840f180090366 0x3cd442e40358172)) (q (w 0x15642d88631042 0xa7424e85a3029d 0x218c06081b10a8a 0x193c32b876510b6) (w 0x2654099405d8daa 0x174051816f113a 0x1b5436686990c9e 0x28c08786570dea))) (q (q (w 0x1bc252847880bb 0x2bc05a80c10f6a 0x15241bb824301a6 0x6c442e8a650cc2) (w 0x216c41087f510b2 0x1cb430380350012 0x2f0c0ab40d58dea 0x15dc07d411183f6)) (q (w 0x16e40ac888f0b52 0x48433d854312ea 0x1d1413a82af12aa 0x3ee32b874b1b6e) (w 0x374490802d13c1 0x1bc0538ea9007e 0x1e7c0ce828f01f6 0x249465588b50f82)))) (q (q (q (w 0x1bd434c874503c6 0x1b3400d8af70452 0x1d5401a80b90cae 0xb606a800914d6) (w 0x209c0f1807f01fd 0x60c01880b90e82 0xb4674882f001a 0x1d5430380350bca)) (q (w 0x1a6404c800914d6 0x36dc3a282750dea 0x66c492402d81aa 0x60c196835c80ff) (w 0x259c14f89f3044a 0x90c09884ab01fa 0x1f9c3aa86990e5a 0x23445f8a6b0dea))) (q (q (w 0x20c445b8cd510be 0x181c016880f115a 0xb601a85e50012 0x34a053c691019d) (w 0x151c067c5490112 0x29940d883e90fce 0x1fd442c886510ba 0x35637a872d10b6)) (q (w 0x3ee45a805b1179 0x36dc3a2809900fe 0x195c3a580d50452 0x1f9a07ec6f50d32) (w 0x3a34550821b017e 0x208467481b3105e 0x1ce407e882d106e 0x179432b874b14d6))))) (q (q (q (q (w 0x8fc1588296817f 0x4c40a9814081fb 0x3f407fc08d117e 0x1b5434c872d0c9e) (w 0x232c66a885f0dea 0x203c4568831116e 0x1794004802d017e 0xfb404d402d806a)) (q (w 0x1bd434c88f30092 0x78c05e40358362 0x92411f80350093 0x6c46f3829d0476) (w 0x193c42d87f510b2 0x12201ac0c10daa 0x329c14e8cab0476 0x43c060803502de))) (q (q (w 0x193c37a86990146 0x31201ac12f0daa 0x29940d883e90a92 0x216c42c886510ba) (w 0x9241ae8b2c8093 0x3f4655829d056e 0x5bc0a28ca71bce 0x43c06080490452)) (q (w 0x1a6432b874b0146 0x1b5432786f50e5a 0x2401a802c8137 0x8fc2df81908013) (w 0x90c069818306ba 0x29940d8854d0fce 0x20843fa885910ba 0x1bd4396885b10c6)))) (q (q (q (w 0x772016c6d50eae 0xd61ae8a3b0af6 0x32aa053c0a70c89 0x36dc49482b70222) (w 0x16940c940bf8452 0xfa400a40c5834a 0x5f452a87c88223 0x6fc05a8f57002a)) (q (w 0x21c13f8359053a 0x4440f180bd0476 0x193c37a872d00b2 0x21e0d880c50daa) (w 0x1b0c5f382490069 0x2324465808d117e 0x9b4043880f115a 0x1b543ab86f50e5a))) (q (q (w 0x1b440404035818a 0x15b41d884d50376 0x13642b986f50e7a 0x22dc45e88b516d2) (w 0x22ec0cd86570ee2 0x1fa01ac0c5006a 0x176203fc147043e 0x2a5c1e8810d088e)) (q (w 0x1f0444e87e1177e 0x201c45488b7117a 0x3d5c0be817b00fe 0xd47308147043e) (w 0x1bec3298657018a 0x22201ac6f50d32 0x3d0c3f3807f871e 0x32ac1a1814501a6)))))) (q (q (q (q (q (w 0x24a404c82b7024a 0x39cc016836306ca 0x195c3a586cd0c0e 0x6c437a872d0d32) (w 0x14cc0c480ce805b 0x1bd43968f43071e 0x4e4040c1b10fce 0x29a029c06900a6)) (q (w 0x32ac0a281fb0102 0x36dc4948099056e 0x1d2c36680d50452 0x6c437a86990cae) (w 0x232c07f885e80d3 0x1794034880f115a 0x9b40d8802d00a6 0xb637a872d0d32))) (q (q (w 0xaec07d8e731175 0x216c1148db71252 0xd40168807116e 0xb632b874b0d9a) (w 0x9fc2d485ff1b11 0x78c05e823b0506 0x1d5c06288370366 0xd667480250daa)) (q (w 0xddc1f988090599 0x295456d891f0436 0xd2029c6f50e5a 0x23ca016c009005a) (w 0x2ec03140358362 0xd60cd803480c7 0x12a040c12906b1 0x12a043c007003e)))) (q (q (q (w 0x2401681630102 0xb401a80a2814f 0x12442f4035814e 0x43c0608de70692) (w 0x193c37a872d0146 0x29c0d880350daa 0x28c0b180090102 0x18c1f64035805a)) (q (w 0x26429985490332 0x17402a8f430262 0x21c73981b1011e 0x1cb43278035003e) (w 0x28c37a86d50d32 0x9b40168007021e 0xa4c28240098012 0x18e4114801b0562))) (q (q (w 0x22a445b885b1252 0x5f40cf402d900e 0x8c01e889c806b 0x2bc3cf87c1036e) (w 0x1da40378741016a 0x8e08586fb0ca6 0x3d0c3f385470111 0x6c43d0878b0093)) (q (w 0x281c03f853c80ab 0x1bd4396880f011a 0x12943d6405d8362 0x151c1bb808908f2) (w 0x2bc00a8f430fce 0xd72031c1b1016a 0x1d45ed85330a92 0x542938f4314aa))))) (q (q (q (q (w 0x1cb402e806300b2 0x1b543ab81830dea 0x194c3b4806f0e82 0x8c0d8810b0df6) (w 0x1b3401640238012 0x1d0437a86990cae 0x3f403440598216 0x1640d8805d01aa)) (q (w 0x42c3a081830046 0x1b543ab864f0012 0x1f0401a802c8047 0x90c3f3402d8f3e) (w 0x1f0c3df87ad00b3 0x1540c6803503c6 0x1bd4396805d018a 0x1560d880b50c0e))) (q (q (w 0x18e0c4817f0fe9 0x2fa024c1b10091 0x124455885d01fa 0x6c402a805d00c6) (w 0x1d040c180b5005a 0x1a6c32b86cd0216 0x1d5c39585130d5e 0x8e00480230daa)) (q (w 0x48c13a80531c85 0x1b344948db70452 0x20c436a87570cae 0x20bc4168ce91042) (w 0x60c1f6875f0d42 0x42c36a87570e82 0x181c01187ed0012 0x4041e48db8805b)))) (q (q (q (w 0x78c05082cd1476 0xb400f80c5031a 0x20bc416802519d2 0x60c1f086ef015e) (w 0x1fb436a87570e82 0x96004810b0046 0x166c1d88afd0a81 0x15cc550821b042e)) (q (w 0x195c3a588310366 0x1bdc39c86d50e56 0x20dc417882d19d2 0x662011c023004a) (w 0x3a1c43140258972 0x305a016c85510ae 0x23e2024c89905f2 0xfdc02d85510c5a))) (q (q (w 0x3a344948db702b2 0x1b5c37d895f0452 0x15cc32b874b0a26 0xe6628803880ab) (w 0x155c1c7872f06f5 0x149c10c87e71a96 0x16e36a872b044a 0x19fc02287311be9)) (q (w 0xccc19782af1e26 0x1cac2f2877912ce 0x1f44d7405d8daa 0x86402c406980f6) (w 0x182c4f94059842e 0x8540228a3b055e 0x19fc39885570352 0x1b5439585e50b86))))))))) (q (q (q (q (q (q (q (w 0x1d602e82250442 0x10401f81950fed 0x604059815480f7 0x2ac21680470016) (w 0x1e5c1b983fd0fee 0x1044d3812b02ee 0x112005c0230026 0x1ed42dc82e319ea)) (q (w 0x214c20589150b4e 0x1b543ab88570016 0x21543c98a691ce6 0x8c020801300f6) (w 0x43403487408017 0x6f40fd850502d6 0x33d40dc8cab0b72 0xabc13a80450352))) (q (q (w 0x18c3a28db70452 0x11e02085130d36 0x14cc29a81591159 0x16a4041881080d3) (w 0x33d413a85b9001a 0x1de44b382af008a 0x22dc45f808d00b2 0x18c0058069008e)) (q (w 0x1794020828d0c0e 0x1d2c289869b0026 0x8c36a87570cae 0x198457e8a488017) (w 0xec41f4821b042e 0x1d2c42f815f10b6 0x219437b87390cae 0x2c011804110ba)))) (q (q (q (w 0x1a402388ca801b 0x11e00986570e96 0x1140dc81a30ff5 0x21a203dc745055e) (w 0x1f9c51d83790af2 0x86410b805b1022 0x22dc046805d00ea 0x1a4023807b117e)) (q (w 0x4c2f2804100c6 0x195c3a585130d36 0x2e011800b001a 0x3601f81a70199) (w 0x18c303805900a5 0x218c42c85130d36 0x4e020885f10ba 0x2954009821b0385))) (q (q (w 0x217442d885f14d2 0x1b54395804110c6 0x14a009c6f70e72 0x227c45289c10452) (w 0x4a023c89d1142 0x29ca009c0230016 0x14e0d38eb502a2 0x2c06180470025)) (q (w 0xabc6dd40138046 0x217c52a89eb0352 0x104431885d10b6 0x22142b189b6808f) (w 0x17a405c809d02b2 0x16b42d581e3035e 0xaa40d4823b043a 0x36dc11482af1b76))))) (q (q (q (q (w 0x1d2c289869b0e8a 0x3442e686d50eae 0x195c00b80f90806 0x8ec26680cc80b3) (w 0x23449085ad190e 0x11f402380590f46 0x31042e684030886 0x1d5c009801701f2)) (q (w 0x2c01186d50e56 0x4e01688648017 0x5e0b180931a49 0x2c941178b831b9d) (w 0x398400b8ae506b6 0xb8c022401782c6 0x24028800c8047 0x360058bab0162))) (q (q (w 0xb60b18c23002d 0x329c4528a551139 0x3494016821302d2 0x1c00f80410056) (w 0x2c421486d50e56 0x2c00680410012 0x10e41e3804e801b 0x3abc74e838d0a2e)) (q (w 0x304659810b05ba 0x1c2438080a30012 0x1b543ab836b0df6 0x43c2058007001a) (w 0x10c76e402b8016 0x8c02987cf156a 0xac011c05105c6 0x2ccc7298cb90c0e)))) (q (q (q (w 0x2c5d58137001a 0x2c04d812e808b 0x2eac65c8023008a 0x380a011c00b1ca6) (w 0xfcc02181850342 0x235416785f902da 0xac0288037035a 0x2ccc65c81630c0e)) (q (w 0x360c5d58137001a 0x215a015c00b0046 0x16ec1e7891b004e 0x1514015811b01b6) (w 0x12c09780231b06 0x195c3b887650e96 0x1c36a875706d6 0x43c289869b00c6))) (q (q (w 0x2c92011c00d0016 0xb41768d25154e 0x17c44b4017802e 0x1ff444788931116) (w 0x238c65381c4804f 0x10e427283b7113a 0x3a740ae818f071a 0x12401383311d5e)) (q (w 0x1c2438080170152 0x1b543ab836b0df6 0x28c0608007003e 0x24085810f0082) (w 0x2c00680230082 0x13c419a86ce8013 0x3600481128017 0x2d4011c09f0a25)))))) (q (q (q (q (q (w 0x259c1108078804f 0xb615c87448057 0x40a01bc7451061 0x217c42d88630362) (w 0x290c16c87b51042 0x2084013885a8087 0x9e00481130f6a 0x42e78871025a)) (q (w 0x116004852f0d7a 0x1145218745004d 0x11600481130002 0x1c644748d9d05e5) (w 0x25d406e83810c3a 0x1cc01f80e9014a 0x173c409897b01d6 0x44c29780d71ce6))) (q (q (w 0x1bc02180450012 0x394c0048113008a 0x2415c81aa8087 0x1f142b9814c808b) (w 0x1143d687cb0f86 0xfc45ca82d2808b 0x2945c783850772 0x10840cb84bb19e2)) (q (w 0x11e01f80090226 0x11600480230089 0x20a42a384f30279 0x2c240ac81990ec2) (w 0x36dc3a582c30666 0x15cc32b82d902ea 0x20c4416882f106e 0x1143f6882b0f62)))) (q (q (q (w 0x11c0378dcb004e 0x10c00481130a5e 0x8c3e040458bca 0x1412016c009005a) (w 0x1a6c16183330996 0x5d43a28db70062 0x20b441388370a26 0xb43f6882b0f62)) (q (w 0xae414f402d8452 0x372c01688310f8a 0x2ec15b85048063 0x50a024c2751bae) (w 0x18c02487b101be 0x32c43a5869b00d2 0x195c28987451b6e 0x8a40048113005a))) (q (q (w 0x44c01380310002 0xb602280430012 0x24089874506c9 0x44c01680271486) (w 0x242013ce530012 0x59c3c1402d8a4a 0x216400483d309be 0x215432b87710e96)) (q (w 0xc6432885d0ae6 0x205c6ef802b11a1 0x2692015c0091162 0x11ec058806f1b96) (w 0x50c54b88270fa2 0x10e41488370f62 0xf8c0088d0b00ed 0x231c43c804712f6))))) (q (q (q (q (w 0x9c00f852f032e 0x5c44ff40458012 0x33c411d80af08fa 0x1af421084bb00ca) (w 0x2400f852f032e 0x1260138041008a 0x1f0445d85fd1139 0x16bc0bd8186809f)) (q (w 0x2bc05a8d810f0e 0x65c35e8049013e 0x3ae419e801f0a5e 0x1140278513018a) (w 0x64a024c009004e 0x20d2027c027026a 0x11f4024882d1236 0x16e402785af19e2))) (q (q (w 0x14bc0cb8045067a 0x104004801f0002 0x12540104045804e 0x1f842788b97131a) (w 0x22743cf80f30ae6 0x42c45488bd116e 0x2405a8741013e 0x195c3b887130a26)) (q (w 0x1dbc01087828093 0x372c02387bb09be 0x1f142b9809f01b2 0x1efc3e587c10f7a) (w 0x179402280410092 0x1d2c28980190a5e 0x2401386570ee2 0x137c0da87828033)))) (q (q (q (w 0x12540378047104e 0x17940218829090e 0x1dc441b87b10a5e 0x11402080190cae) (w 0x223a00cc009004e 0x22f4472889d0ede 0x27c026889c8043 0xcc0378dcb1a3e)) (q (w 0x144c29780450012 0x10e01380410032 0x1dbc0008493016d 0x1eb43e587c90f7a) (w 0x27c6e580b51962 0x1cac02180210362 0x11400486d50a26 0x8601380410032))) (q (q (w 0x1ba011c0090045 0x49c23d84030916 0x1dbc26c87d1104e 0x260424b86330c56) (w 0x20d441b88290daa 0x11400c80210f62 0x6601380410012 0x3a010c4b30f51)) (q (w 0x1eb43e587c5020a 0x1b54016864f0f7e 0x1c00f8b6104b6 0x18402080a3021e) (w 0x3e00c8027002e 0x250c299818b012d 0x31a00cc1b10c6a 0x22f2013c0c9022e))))))) (q (q (q (q (q (q (w 0x22ec44e888f1d0e 0x8e2016c0c10046 0xddc021c983074a 0x37423384a90c3a) (w 0x8ec201806f0182 0x204c4bd80e910e2 0x14bc00780090b9e 0x41a022c85b0362)) (q (w 0xf141c883f50876 0x1c5c315898d0966 0x2442f804510ca 0x1163ea885d0bca) (w 0x2bc06088b900dd 0x1140588023008f 0x116004885710b6 0x12a430e83810085))) (q (q (w 0x3c01f80dd014a 0x25ec07480090b9e 0x10e29780091026 0x39408a83d70a11) (w 0x108407a84bb014a 0x24042800f135a 0x22dc0b286388093 0x30432b80230d9a)) (q (w 0x10c297804900de 0x108454680048093 0x242978085001e 0x22f402a88b6809b) (w 0x22a4403889d116a 0x11c026806f0046 0x2402180490162 0x23a400e4043808a)))) (q (q (q (w 0x12a46f483810052 0xfc06e80110232 0x204c4bd80e9138a 0x3c3e8800b106e) (w 0x21441788291042 0x2e41880090a5e 0x18b2008c4ff118d 0xfdc0ac806d0a92)) (q (w 0x52c32b8aff0e96 0x2c00888370ae6 0x1fb42f288310452 0x20bc41488211056) (w 0x2e0218009105a 0x3ac00184a502c1 0x3c004881312f6 0x217c018885a8007))) (q (q (w 0x4fc011401d90ae 0x1a403180fb0362 0xadc158874b0d32 0x1d146db86570dea) (w 0x2400080298452 0x17942978003003a 0xa401188b68063 0x74018806f0182)) (q (w 0x2c29785e50006 0x15cc03886ce803b 0xc114883709be 0x1fb42f280091062) (w 0x14bc41688271056 0x744108829105e 0x19c431400b8016 0x38c033401d90ae))))) (q (q (q (q (w 0xc61e988568053 0x12ec01f80ef0149 0x14bc00780090842 0x19c01188ba8087) (w 0x8c44e40458182 0x10c03780c1008a 0x16f441840458016 0x20d423d882d1316)) (q (w 0x181c022882b1052 0x22ea022c00b0012 0x8c0d580478576 0x7600480c1003a) (w 0x20a441a8029106d 0x743f6882b1042 0x24022803300de 0x23fa00ec00b0a5e))) (q (q (w 0x16f402b89b9091a 0x1bc08f80010786 0x8c39580af0182 0x218c42d81b10daa) (w 0x3c004885910ae 0x4ea014c6070016 0x22ec15880230262 0x18c6d987450036)) (q (w 0x24000812500d2 0x1a6432b874b0d9a 0x27c023401b8dea 0x6c03780c10356) (w 0x2c00480290a26 0x12342bb808a8037 0xb1402b80f119f6 0xdc00083c30592)))) (q (q (q (w 0x3c00486bd000a 0x20ac3f686070a5e 0x1d2c4168835105e 0x39c41840298cae) (w 0x20d4416802900de 0x6c41588211052 0x6e00580090c0e 0x47c1e1853b08a5)) (q (w 0x1234249806f015e 0x216c01880130046 0x1fd442c885710c6 0x6c005800f0012) (w 0xadc0124013803a 0xac09880c918a6 0x230c46888970502 0x22c445d8817114a))) (q (q (w 0x1bd434c86570d9a 0x22f2012c02d00de 0x201c447803d0072 0xa632b86cd1152) (w 0x6632780090031 0x2ec00c80291139 0xacc1108225073a 0x1bc01282bb161e)) (q (w 0x29ac4c78013005a 0x1b5432786570d9a 0x4e005801d0036 0x209c3b780271315) (w 0x20844148835106e 0x6c00987ed1056 0x2e006800b003a 0x24008850101ed)))))) (q (q (q (q (q (w 0x384097400d800e 0xa7411d85b304ca 0x2cb4297804b0362 0x193c08d88570182) (w 0x2eac00686d51302 0x2c08780a30012 0x16cc2dc80948023 0xa1c6f3823b068a)) (q (w 0x1dc4060852f194e 0x1b54327811b0cae 0x2eac008816f001a 0x2c08780a30012) (w 0x9940d88f30801b 0x32cc201852f0096 0x346c18857090a 0x1b544c0864f0182))) (q (q (w 0x2c004810f0146 0x5bc15d803a8023 0x193c0068d830022 0x2c08780a30daa) (w 0x292005c0090226 0xfc25d80650196 0x2435e800f0842 0x1e9a006c00b003e)) (q (w 0xd64157878f005e 0x3c00f8001006a 0xc36a872b0c9e 0x24297800d0082) (w 0x2df43cf40118016 0x16240768357043e 0x274435e80050ae2 0x7c00087a70dea)))) (q (q (q (w 0x24297800d0006 0xe007800b006a 0x1e643c481c90c65 0x1364002c0070f36) (w 0x440bc80030c3e 0x3400f800f006a 0x2a001c00b0a5e 0x1e7a003c00f006a)) (q (w 0x1c3c780c10046 0x2c020804300de 0x19ec72b87a8801b 0xbbc00380030002) (w 0x2c0048015001e 0x194c01080ac8023 0x443be86fb0b72 0xbbc03580150a5e))) (q (q (w 0x2c020800f0012 0xc00689d3000e 0x274c00380048023 0x1e9a002c003001a) (w 0x14037879b038e 0x2c020800d0022 0x1e9a002c0070006 0x1bc00084790782)) (q (w 0x2d6c01180af0182 0xa9c23e878f0f3e 0x1b54395800d0012 0x104007800515ca) (w 0x1e6c00180070016 0x4743cf4001800e 0x43c3d184850212 0x1e9c3cd86d511ea))))) (w 0x405180170f52 0xc0058041000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h23 h31 h55 h59 h61 h79 h94 h95 h97 h103 h111 h112 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u23 (R u15 (R u7 Z308 7) 15) 23)
  have u5 := (R u23 (R u15 (R u7 Z314 7) 15) 23)
  have u3 := (R u23 (R u15 (R u7 Z317 7) 15) 23)
  have u39 := (R u23 (R u15 (R u7 Z320 7) 15) 23)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have good : Claims4 f s2572876 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3999 u112 112),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u18 Z1089 18),(R (R Z2063 u112 112) u120 120),(R Z3121 u123 123)⟩,⟨⟨(R u1 Z424 1),(R Z4119 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1322 82),Z2226,Z3489⟩,⟨Z613,Z1455,Z2374,Z3722⟩,⟨(R (R Z826 u79 79) u112 112),(R u103 Z1779 103),Z2773,Z3884⟩⟩,⟨⟨⟨Z172,Z4035,Z172,Z172⟩,(R u23 Z1184 23),Z2102,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z489,(R (R Z4137 u112 112) u120 120),Z489,Z489⟩,Z1370,Z2257,Z3560⟩,⟨Z651,Z1504,Z2459,Z3765⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2920,(R (R Z3913 u8 8) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R Z4056 u112 112),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,Z1242,(R u34 Z2137 34),Z3319⟩,⟨⟨(R u15 Z531 15),(R Z4159 u117 117),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1404,(R Z2299 u61 61),Z3596⟩,⟨Z701,Z1606,(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R u18 Z972 18),(R (R Z1903 u97 97) u117 117),Z2971,(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z398,Z4076,Z398,Z398⟩,Z1280,(R Z2191 u59 59),Z3427⟩,⟨Z588,Z1429,Z2333,Z3637⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 (R u1 Z1666 1) 34),Z2706,Z3849⟩,⟨Z1021,(R u98 Z1944 98),(R Z3016 u114 114),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4006 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),Z2074,Z3194⟩,⟨⟨(R u65 Z440 65),Z4123,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1334 82),Z2231,Z3496⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),(R Z2381 u112 112),Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2799,(R Z3896 u8 8)⟩⟩,⟨⟨⟨Z176,(R Z4041 u112 112),Z176,Z176⟩,(R u23 Z1191 23),(R Z2112 u97 97),(R u63 Z3265 63)⟩,⟨⟨(R Z507 u66 66),(R Z4141 u115 115),(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1390 u95 95) u123 123),Z2269,Z3575⟩,⟨Z663,Z1509,Z2511,Z3786⟩,⟨Z917,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),(R Z3917 u8 8)⟩⟩,⟨⟨⟨Z281,(R Z4061 u120 120),Z281,Z281⟩,Z1251,(R u98 Z2152 98),Z3325⟩,⟨⟨Z546,(R Z4163 u120 120),Z546,Z546⟩,Z1412,Z2309,Z3604⟩,⟨Z710,Z1623,Z2654,Z3823⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z2989,Z3938⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4083,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1286,Z2198,Z3439⟩,⟨Z594,Z1436,Z2341,Z3644⟩,⟨(R u15 Z781 15),(R u34 Z1720 34),(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨Z1032,Z1955,Z3086,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4010 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1121 82),Z2083,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z447 65),(R Z4128 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,Z2239,Z3517⟩,⟨(R u15 Z622 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 (R u15 Z2398 15) 63),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2872,(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4046 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1225,Z2117,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z513 15),Z4149,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1395,(R Z2274 u112 112),Z3581⟩,⟨(R Z667 u79 79),Z1514,(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R u23 Z935 23),Z1852,(R (R Z2959 u123 123) u125 125),Z3923⟩⟩,⟨⟨⟨Z289,Z4065,Z289,Z289⟩,Z1260,(R u98 Z2160 98),Z3335⟩,⟨⟨Z558,Z4167,Z558,Z558⟩,Z1420,(R Z2324 u111 111),Z3616⟩,⟨(R Z720 u94 94),(R Z1631 u31 31),Z2665,Z3830⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2994,Z3944⟩⟩,⟨⟨⟨Z406,(R Z4095 u120 120),Z406,Z406⟩,(R u18 Z1293 18),(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨Z598,Z1440,Z2345,Z3670⟩,⟨Z790,(R u98 Z1736 98),Z2753,Z3873⟩,⟨(R (R Z1071 u87 87) u117 117),(R (R u103 (R Z2006 u71 71) 103) u111 111),(R Z3093 u59 59),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u23 (R u7 Z1135 7) 23),Z2091,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,(R (R Z1364 u31 31) u59 59),Z2243,Z3540⟩,⟨(R u15 Z634 15),(R (R Z1499 u95 95) u125 125),Z2450,Z3761⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R Z2881 u55 55),(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4050,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1233 u87 87) u120 120),(R u34 Z2128 34),(R u63 Z3273 63)⟩,⟨⟨Z522,(R Z4155 u115 115),Z522,Z522⟩,Z1400,Z2283,Z3589⟩,⟨Z690,Z1520,Z2598,Z3803⟩,⟨(R (R Z966 u87 87) u115 115),(R u103 Z1880 103),Z2965,Z3929⟩⟩,⟨⟨⟨Z391,Z4071,Z391,Z391⟩,Z1268,Z2170,Z3375⟩,⟨(R Z563 u79 79),Z1425,Z2329,Z3620⟩,⟨(R u15 Z725 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2693,Z3840⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),Z3003,Z3950⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3464⟩,⟨Z604,Z1446,Z2362,Z3703⟩,⟨Z815,Z1754,Z2761,Z3880⟩,⟨(R u18 Z1077 18),(R (R Z2033 u8 8) u39 39),Z3113,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4000 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),Z2064,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4120 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),Z2228,Z3491⟩,⟨Z614,Z1464,Z2375,Z3726⟩,⟨(R (R Z827 u79 79) u112 112),Z1781,Z2776,Z3885⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,(R u23 Z1186 23),Z2103,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z491,(R Z4138 u112 112),Z491,Z491⟩,Z1375,Z2258,Z3561⟩,⟨Z652,Z1506,Z2460,Z3773⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2921,(R (R Z3914 u8 8) u120 120)⟩⟩,⟨⟨⟨Z275,Z4057,Z275,Z275⟩,Z1245,(R u98 Z2145 98),Z3321⟩,⟨⟨(R Z536 u3 3),(R Z4160 u117 117),(R Z536 u3 3),(R Z536 u3 3)⟩,Z1406,(R Z2300 u61 61),Z3601⟩,⟨Z702,Z1617,Z2647,Z3813⟩,⟨(R u18 Z981 18),Z1905,Z2972,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z399,Z4077,Z399,Z399⟩,Z1282,(R Z2193 u59 59),Z3432⟩,⟨Z590,Z1430,Z2335,Z3639⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),Z2707,Z3854⟩,⟨Z1023,(R u98 Z1948 98),(R Z3017 u114 114),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4007 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),Z2076,Z3195⟩,⟨⟨(R u65 Z441 65),(R Z4124 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1337 u94 94),Z2233,Z3498⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u63 Z2385 63),Z3742⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R (R (R Z2800 u114 114) u117 117) u120 120),(R Z3898 u8 8)⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,Z1197,(R Z2114 u97 97),(R u63 Z3266 63)⟩,⟨⟨(R Z509 u66 66),(R Z4143 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1392 u95 95) u123 123),(R Z2270 u112 112),Z3577⟩,⟨Z664,Z1510,Z2512,Z3787⟩,⟨(R u23 Z922 23),(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨Z282,Z4062,Z282,Z282⟩,Z1254,(R u98 Z2154 98),Z3327⟩,⟨⟨Z547,(R Z4164 u120 120),Z547,Z547⟩,Z1413,Z2311,Z3613⟩,⟨Z715,(R Z1628 u31 31),Z2655,Z3826⟩,⟨(R u18 Z986 18),(R u34 Z1916 34),Z2990,Z3939⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z4085 u112 112),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1287,Z2200,Z3445⟩,⟨Z595,Z1437,Z2342,Z3651⟩,⟨(R u15 Z783 15),(R u34 Z1723 34),(R (R Z2722 u55 55) u61 61),Z3863⟩,⟨(R u23 Z1038 23),(R u119 (R u103 Z1987 103) 119),Z3087,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1126 u94 94),Z2086,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z449 65),(R Z4129 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1349,Z2240,Z3524⟩,⟨Z628,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 (R u15 Z2401 15) 63),Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2875,(R Z3903 u8 8)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4047,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1230 u87 87) u120 120),(R u34 Z2119 34),(R u63 Z3270 63)⟩,⟨⟨Z515,Z4151,Z515,Z515⟩,Z1397,(R Z2275 u112 112),Z3582⟩,⟨(R Z668 u79 79),Z1515,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R Z941 u3 3),Z1860,(R (R Z2960 u123 123) u125 125),Z3924⟩⟩,⟨⟨⟨Z293,Z4068,Z293,Z293⟩,Z1262,(R u98 Z2161 98),Z3337⟩,⟨(R Z559 u79 79),Z1421,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R Z721 u94 94),Z1649,Z2670,Z3831⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),Z2995,Z3945⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),(R Z2218 u111 111),Z3460⟩,⟨Z599,Z1441,Z2354,Z3689⟩,⟨Z793,(R u98 Z1739 98),Z2755,Z3874⟩,⟨(R (R Z1072 u87 87) u117 117),Z2011,(R Z3094 u59 59),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 (R u7 Z1141 7) 23),Z2093,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z459,(R Z4133 u112 112),Z459,Z459⟩,(R (R Z1366 u31 31) u59 59),Z2247,Z3543⟩,⟨Z637,Z1501,Z2453,Z3762⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R Z2883 u55 55),(R (R Z3909 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4051,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1235,(R u34 Z2131 34),(R u63 Z3274 63)⟩,⟨⟨(R u15 Z524 15),(R Z4156 u115 115),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1401,Z2285,Z3591⟩,⟨Z694,Z1521,(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R (R Z969 u87 87) u115 115),(R u103 Z1882 103),Z2966,Z3930⟩⟩,⟨⟨⟨Z392,(R Z4073 u115 115),Z392,Z392⟩,Z1273,Z2172,Z3412⟩,⟨(R Z564 u79 79),Z1426,Z2330,Z3632⟩,⟨(R u15 (R u7 Z726 7) 15),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z2694 u114 114) u115 115) u120 120),Z3845⟩,⟨(R u82 Z1010 82),(R u98 Z1938 98),Z3004,Z3951⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4115 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1305 18),(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨Z605,Z1447,Z2363,Z3704⟩,⟨Z817,(R (R Z1768 u3 3) u39 39),Z2762,Z3881⟩,⟨(R u18 Z1081 18),(R (R Z2034 u8 8) u39 39),(R (R Z3118 u123 123) u128 128),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1095 18),Z2065,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4121,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1328 82),Z2229,Z3493⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R Z2376 u112 112),Z3733⟩,⟨Z830,(R u103 Z1790 103),Z2778,Z3886⟩⟩,⟨⟨⟨Z174,Z4039,Z174,Z174⟩,(R u23 Z1187 23),Z2106,(R u63 Z3235 63)⟩,⟨⟨Z497,(R Z4139 u112 112),Z497,Z497⟩,(R Z1388 u95 95),Z2259,Z3572⟩,⟨Z653,Z1507,Z2488,Z3774⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2922,(R Z3915 u8 8)⟩⟩,⟨⟨⟨Z276,(R Z4059 u115 115),Z276,Z276⟩,Z1247,(R u98 Z2148 98),Z3323⟩,⟨⟨Z541,(R Z4161 u117 117),Z541,Z541⟩,Z1407,(R Z2302 u61 61),Z3602⟩,⟨Z704,Z1618,Z2652,Z3816⟩,⟨(R u18 Z982 18),(R u34 Z1906 34),Z2977,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4078,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1283,(R Z2195 u59 59),Z3434⟩,⟨Z592,Z1432,Z2337,Z3641⟩,⟨(R u15 Z778 15),(R u34 (R u1 Z1669 1) 34),Z2710,Z3858⟩,⟨(R u23 Z1025 23),(R u98 Z1949 98),Z3071,(R Z3957 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4008 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),Z2077,Z3196⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2235,Z3505⟩,⟨(R u15 Z619 15),Z1490,(R u63 (R u15 Z2392 15) 63),Z3745⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R (R (R Z2802 u114 114) u117 117) u120 120),(R Z3899 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z4044 u115 115),Z185,Z185⟩,Z1200,(R Z2115 u97 97),(R u63 Z3267 63)⟩,⟨⟨(R Z510 u66 66),(R Z4145 u120 120),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1393 u95 95) u123 123),(R Z2271 u112 112),Z3578⟩,⟨(R Z665 u79 79),Z1512,Z2513,Z3789⟩,⟨(R u23 Z924 23),(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61),Z3920⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,Z1256,(R u98 Z2157 98),Z3328⟩,⟨⟨Z548,Z4165,Z548,Z548⟩,Z1415,Z2320,Z3614⟩,⟨(R Z718 u94 94),(R Z1629 u31 31),Z2656,Z3827⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z2991,Z3941⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z4091 u115 115),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1288,Z2205,Z3452⟩,⟨Z596,Z1438,Z2343,Z3661⟩,⟨(R u15 Z784 15),(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3866⟩,⟨(R Z1048 u5 5),(R u119 (R u103 Z1990 103) 119),Z3091,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1130 23),Z2088,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,Z2241,Z3536⟩,⟨(R u15 Z630 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2446,Z3759⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),Z2878,(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1231 u87 87) u120 120),(R u34 Z2122 34),(R u63 Z3271 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z4153 u115 115) u117 117),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1398,Z2276,Z3585⟩,⟨(R Z670 u79 79),Z1516,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z951,(R (R Z1874 u5 5) u39 39),(R (R Z2961 u123 123) u125 125),Z3925⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4069,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1265,(R u98 Z2163 98),Z3339⟩,⟨(R Z560 u79 79),Z1423,(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R Z722 u94 94),(R (R Z1653 u94 94) u95 95),Z2671,Z3835⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z2997,Z3946⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4099,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3462⟩,⟨Z600,Z1442,Z2355,Z3691⟩,⟨Z796,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2756,Z3875⟩,⟨(R (R Z1075 u87 87) u117 117),Z2025,(R Z3096 u59 59),Z3987⟩⟩⟩,⟨⟨⟨⟨(R Z139 u71 71),Z4016,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2094,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),(R (R Z4135 u112 112) u115 115),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1367 u31 31) u59 59),Z2252,Z3553⟩,⟨(R Z643 u5 5),Z1502,Z2456,Z3763⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R Z2884 u55 55),(R Z3910 u8 8)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4054,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1236,(R u34 Z2134 34),Z3317⟩,⟨⟨(R u15 Z525 15),(R Z4157 u115 115),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1402,Z2294,Z3594⟩,⟨Z695,Z1525,(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z970,Z1887,Z2968,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z393,(R Z4074 u117 117),Z393,Z393⟩,Z1274,Z2174,Z3417⟩,⟨Z565,Z1427,Z2331,Z3633⟩,⟨(R u15 (R u7 Z729 7) 15),(R (R Z1657 u95 95) u128 128),(R (R (R Z2695 u114 114) u115 115) u120 120),Z3847⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R Z3012 u114 114),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4116,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),Z2223,Z3467⟩,⟨Z606,Z1452,Z2364,Z3716⟩,⟨Z820,(R (R Z1769 u3 3) u39 39),Z2767,Z3882⟩,⟨(R u18 Z1083 18),(R u103 Z2041 103),(R (R Z3119 u123 123) u128 128),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4005 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),Z2067,Z3177⟩,⟨⟨(R u65 Z437 65),Z4122,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1329 82),Z2230,Z3495⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),(R Z2377 u112 112),Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1796 u97 97) u115 115),Z2779,(R Z3895 u8 8)⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,(R u23 Z1189 23),Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z498,(R Z4140 u112 112),Z498,Z498⟩,(R (R Z1389 u95 95) u123 123),Z2265,Z3574⟩,⟨Z654,Z1508,Z2499,Z3784⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61),(R Z3916 u8 8)⟩⟩,⟨⟨⟨Z277,(R Z4060 u117 117),Z277,Z277⟩,Z1248,(R u98 Z2151 98),Z3324⟩,⟨⟨Z542,(R Z4162 u120 120),Z542,Z542⟩,Z1411,Z2307,Z3603⟩,⟨Z706,Z1620,Z2653,Z3817⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z2978,Z3937⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4081,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1285,(R Z2196 u59 59),Z3437⟩,⟨Z593,Z1433,Z2339,Z3642⟩,⟨(R u15 Z780 15),(R u34 Z1719 34),Z2719,Z3860⟩,⟨(R u23 Z1027 23),(R u98 Z1950 98),Z3085,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4009 u120 120),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1115 82),Z2080,Z3197⟩,⟨⟨(R u65 Z446 65),(R Z4127 u115 115),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2236,Z3506⟩,⟨(R u15 Z621 15),(R (R Z1494 u94 94) u95 95),(R u63 Z2394 63),Z3746⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2871,(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4045 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1222,(R Z2116 u97 97),(R u63 Z3268 63)⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,Z1394,(R Z2272 u112 112),Z3579⟩,⟨(R Z666 u79 79),Z1513,(R (R (R (R Z2537 u97 97) u114 114) u115 115) u117 117),Z3793⟩,⟨Z926,Z1850,Z2948,Z3921⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,Z1259,(R u98 Z2158 98),Z3333⟩,⟨⟨Z554,Z4166,Z554,Z554⟩,Z1418,(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z719,(R Z1630 u31 31),Z2664,Z3829⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),Z2992,Z3942⟩⟩,⟨⟨⟨Z405,(R Z4093 u117 117),Z405,Z405⟩,(R u18 Z1290 18),Z2211,Z3456⟩,⟨Z597,Z1439,Z2344,Z3665⟩,⟨(R u15 Z787 15),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3868⟩,⟨Z1057,(R u119 (R u103 Z1996 103) 119),(R Z3092 u59 59),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 (R u7 Z1132 7) 23),Z2089,(R Z3201 u61 61)⟩,⟨⟨(R u65 Z452 65),Z4131,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3539⟩,⟨(R u15 Z631 15),(R (R Z1498 u94 94) u125 125),Z2448,Z3760⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),(R Z2880 u55 55),(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4049,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1232 u87 87) u120 120),(R u34 Z2125 34),(R u63 Z3272 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z4154 u115 115) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1399,Z2281,Z3586⟩,⟨Z671,Z1519,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R (R Z965 u87 87) u115 115),(R (R Z1875 u5 5) u39 39),(R (R Z2964 u123 123) u125 125),Z3926⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4070 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1267,Z2166,Z3341⟩,⟨(R Z561 u79 79),Z1424,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R Z723 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2673,Z3837⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),Z2998,Z3947⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4101,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1302 18),(R Z2220 u123 123),Z3463⟩,⟨Z601,Z1444,Z2361,Z3697⟩,⟨Z814,Z1746,Z2757,Z3877⟩,⟨Z1076,Z2028,Z3112,Z3988⟩⟩⟩,⟨⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z1182,Z2096,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z486,(R (R Z4136 u112 112) u117 117),Z486,Z486⟩,Z1369,Z2253,Z3559⟩,⟨Z650,Z1503,Z2458,Z3764⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2912,(R (R Z3912 u8 8) u115 115)⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4055,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1239,(R u34 Z2135 34),Z3318⟩,⟨⟨Z528,(R (R Z4158 u117 117) u120 120),Z528,Z528⟩,Z1403,(R Z2297 u61 61),Z3595⟩,⟨Z698,Z1526,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R u18 Z971 18),(R u103 Z1893 103),Z2969,Z3932⟩⟩,⟨⟨⟨Z395,(R Z4075 u120 120),Z395,Z395⟩,Z1277,Z2185,Z3424⟩,⟨Z575,Z1428,Z2332,Z3635⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2696 u114 114) u115 115) u120 120),Z3848⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R Z3015 u114 114),Z3953⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z4118 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),Z2224,Z3488⟩,⟨Z612,Z1453,Z2365,Z3719⟩,⟨(R (R Z825 u79 79) u112 112),(R u103 Z1777 103),Z2768,Z3883⟩,⟨(R u18 Z1087 18),(R u103 Z2044 103),(R (R Z3120 u123 123) u128 128),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
