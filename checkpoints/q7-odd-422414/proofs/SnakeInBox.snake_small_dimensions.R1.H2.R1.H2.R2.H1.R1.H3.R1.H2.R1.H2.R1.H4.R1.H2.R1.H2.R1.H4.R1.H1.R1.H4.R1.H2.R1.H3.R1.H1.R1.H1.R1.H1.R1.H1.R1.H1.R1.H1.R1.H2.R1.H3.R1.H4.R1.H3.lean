import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094107701) (lf 123710025212113) (lf 3359055)) (node (lf 1187857) (lf 12349472928) (lf 130307900334251) (lf 3219847)) (node (lf 102814874558603) (lf 1504246261309063238) (lf 68727597867123) (lf 16107044899)) (node (lf 1450151) (lf 6510288969) (lf 8658067577) (lf 128658296356966))) (node (node (lf 11208417415) (lf 31339772813337) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 5570256915) (lf 5302181895) (lf 110016824868412175078228012) (lf 11678122000)) (node (lf 8117414155484147122316) (lf 62128917192777) (lf 16712130791) (lf 102266795671606)) (node (lf 102816082649227) (lf 123709622395033) (lf 3514795) (lf 102816082649227))) (node (node (lf 5033385995) (lf 33539064422427) (lf 1612345848116068390) (lf 3506535)) (node (lf 3691192343) (lf 15638077641) (lf 13577380161132188794928) (lf 102264782405656)) (node (lf 6509830169) (lf 679955) (lf 13872528070709319761976) (lf 131953878499386)) (node (lf 96768768688270) (lf 6510321693) (lf 3195173) (lf 96768768688270))) (node (node (lf 9887652997286160605194) (lf 68723570810909) (lf 16175145191) (lf 3391859)) (node (lf 1253401) (lf 6241787981) (lf 1666395641519685682) (lf 10469621788)) (node (lf 319523) (lf 16443482325) (lf 14020102025498824900700) (lf 16241279054)) (node (lf 32439284424723) (lf 139103322218653) (lf 3473723) (lf 32439284424723)))) (node (node (node (lf 9799024774) (lf 30239992635415) (lf 123710025113761) (lf 3490127)) (node (lf 114909770817679) (lf 680003) (lf 129758144512170) (lf 3441021)) (node (lf 33537319477275) (lf 1712209) (lf 68727597867061) (lf 12215238710)) (node (lf 1450121) (lf 5973286937) (lf 8658034785) (lf 138553901154406))) (node (node (lf 13745036271623) (lf 1515703) (lf 15705358563) (lf 3244381)) (node (lf 10403111059) (lf 13423403142) (lf 139104127639757) (lf 123154966773776)) (node (lf 2214780943) (lf 132506252353741) (lf 16577781943) (lf 12214640694)) (node (lf 102266259726474) (lf 6241804363) (lf 3457291) (lf 102266259726474))) (node (node (lf 10403029131) (lf 1414163272302936090) (lf 1044962122311188646) (lf 3441003)) (node (lf 3691175955) (lf 1663051) (lf 132507057660081) (lf 10201374744)) (node (lf 53328528744465) (lf 5973385299) (lf 136905641238713) (lf 639043)) (node (lf 1450159) (lf 6241755165) (lf 3326247) (lf 1450159))) (node (node (lf 1171471) (lf 16980091067) (lf 16712081641) (lf 3539315)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 135806129692851) (lf 128653330300956)) (node (lf 1315106070263595042) (lf 5973368903) (lf 139104664527069) (lf 126458870415456)) (node (lf 92487031319405306755432466) (lf 1135028616360984732) (lf 3350935) (lf 92487031319405306755432466)))) (node (node (node (lf 4764852231) (lf 1396146124410372118) (lf 123709622460577) (lf 3359063)) (node (lf 7674566190327676371080) (lf 1745097) (lf 68727060930667) (lf 3441023)) (node (lf 121506840682651) (lf 53331750412361) (lf 139104933028083) (lf 15033811040)) (node (lf 1908873) (lf 66526963769417) (lf 3187075) (lf 138554169589866))) (node (node (lf 13490069641) (lf 16711622839) (lf 860261) (lf 3490145)) (node (lf 14161240211) (lf 5973286983) (lf 138554573168844) (lf 131951059927056)) (node (lf 157232310468622) (lf 132506252353681) (lf 66528306077785) (lf 133053121708086)) (node (lf 3020251149) (lf 190221686292554) (lf 3391773) (lf 3020251149))) (node (node (lf 11476787339) (lf 102816351084699) (lf 66528037642343) (lf 3244397)) (node (lf 188423) (lf 5302214667) (lf 132506990543024) (lf 133051108442136)) (node (lf 10805813393) (lf 7852499029) (lf 1121531563521802424) (lf 16241279043)) (node (lf 16174686383) (lf 68725987057741) (lf 3309875) (lf 16174686383))) (node (node (lf 43431850270727) (lf 12685090993) (lf 1925227) (lf 3342709)) (node (lf 3959660571) (lf 15906513101) (lf 135805995344051) (lf 138548935098396)) (node (lf 12282355879) (lf 188022394601542) (lf 139104597410012) (lf 136354475212896)) (node (lf 133603213598867) (lf 53332555800609) (lf 3227973) (lf 133603213598867)))) (node (node (node (lf 9597689991) (lf 9076626847213796245654) (lf 1013431976446263456) (lf 3490135)) (node (lf 1812127763) (lf 5302198343) (lf 68726792478765) (lf 3309953)) (node (lf 121508719730829) (lf 53331750412305) (lf 136355885498580) (lf 16107552880)) (node (lf 58826892337163) (lf 136904298930389) (lf 3326211) (lf 136355683172466))) (node (node (lf 1812062219) (lf 16711622809) (lf 57731273252903) (lf 3342691)) (node (lf 29139004497941) (lf 14027399367) (lf 70926084153425) (lf 85772107743256)) (node (lf 2214830105) (lf 696403) (lf 70926620893241) (lf 123157785346106)) (node (lf 7315365933) (lf 1810525) (lf 3473695) (lf 7315365933))) (node (node (lf 13624500363) (lf 102816283967642) (lf 13282160193960349040712) (lf 3441009)) (node (lf 83573018345606) (lf 13691871370) (lf 64329148555347) (lf 11678220316)) (node (lf 123705863905425) (lf 14295916693) (lf 70926889492573) (lf 827470)) (node (lf 16174686353) (lf 139103322218709) (lf 3522871) (lf 16174686353))) (node (node (lf 9961593089371192508422) (lf 103366442483872) (lf 1630362445917470762) (lf 3449251)) (node (lf 221195) (lf 44535523139655) (lf 1108019665060905138) (lf 639011)) (node (lf 15503646887) (lf 1777753) (lf 1139544861982818492) (lf 16107044965)) (node (lf 133053390676114) (lf 12987084341976316444704) (lf 3162439) (lf 133053390676114))))) (node (node (node (node (lf 1138823) (lf 7852204085) (lf 123710025212065) (lf 3408207)) (node (lf 82209907429036952849072140) (lf 103366442483872) (lf 130307900137643) (lf 3375485)) (node (lf 85772310036618) (lf 1504246261309063182) (lf 66528306159669) (lf 16241279011)) (node (lf 1515687) (lf 8120967257) (lf 8658067569) (lf 131956831289446))) (node (node (lf 13355901063) (lf 66524279136309) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 10134659219) (lf 56630151012359) (lf 110016824881924623227781164) (lf 100065222246416)) (node (lf 8117414157133615890572) (lf 62128917192721) (lf 16712130743) (lf 12214362166)) (node (lf 129205167055019) (lf 136904298930329) (lf 3547567) (lf 129205167055019))) (node (node (lf 5033517067) (lf 32439015923739) (lf 1612345298024710182) (lf 3211625)) (node (lf 204823) (lf 15638143177) (lf 13577380161131920359472) (lf 10201096216)) (node (lf 6509830161) (lf 7718199315) (lf 136905775554793) (lf 133053390143546)) (node (lf 96768768655502) (lf 8389369941) (lf 3309861) (lf 96768768655502))) (node (node (lf 86321394720907) (lf 68723570745373) (lf 136904835915977) (lf 3424627)) (node (lf 48930482233367) (lf 7315529805) (lf 1666395090623021106) (lf 123155772080156)) (node (lf 352291) (lf 14832803989) (lf 14020102025498824900668) (lf 16643981390)) (node (lf 63225878470707) (lf 139103053717661) (lf 3506491) (lf 63225878470707)))) (node (node (node (lf 1105927) (lf 1396146674501828646) (lf 123709890961617) (lf 3539279)) (node (lf 114908697043081) (lf 811075) (lf 129758144315562) (lf 3359103)) (node (lf 51131384602653) (lf 53331750412365) (lf 112434528969722038816768052) (lf 12483674170)) (node (lf 1908913) (lf 8120901657) (lf 8657969249) (lf 131957099724906))) (node (node (lf 84122371432583) (lf 12416639129) (lf 16242229475) (lf 3318163)) (node (lf 12013723795) (lf 15436669062) (lf 139104396091597) (lf 9664503824)) (node (lf 1812127759) (lf 123709085556881) (lf 1117028513516142774) (lf 126456051843126)) (node (lf 128654538793098) (lf 6241804315) (lf 3244301) (lf 128654538793098))) (node (node (lf 11476770955) (lf 1414162721943142426) (lf 1108013067185733798) (lf 3457387)) (node (lf 188435) (lf 5302231115) (lf 132506789224625) (lf 126454038577176)) (node (lf 88521223381137) (lf 6241820755) (lf 136904835801273) (lf 15033172035)) (node (lf 11879702673) (lf 8389369885) (lf 3309867) (lf 11879702673))) (node (node (lf 1140973579) (lf 139100906021021) (lf 16175145161) (lf 3178869)) (node (lf 7969822190145161576584) (lf 14832738507) (lf 134706483716307) (lf 131951865233436)) (node (lf 1368103) (lf 5973368855) (lf 139104664527037) (lf 128657893703776)) (node (lf 102816619585683) (lf 1835231) (lf 3547567) (lf 102816619585683)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 1013431976714764496) (lf 3408215)) (node (lf 7674638256168252850312) (lf 1745101) (lf 62129722712141) (lf 3473791)) (node (lf 103914386186381) (lf 62127843434569) (lf 136905641320661) (lf 1425509)) (node (lf 1044936280432230536) (lf 53332287234073) (lf 3227907) (lf 133057014022256))) (node (node (lf 13490135177) (lf 136901614297241) (lf 893029) (lf 3514795)) (node (lf 14161436819) (lf 5973352521) (lf 1974385) (lf 133050571571216)) (node (lf 157232310435854) (lf 1008921229187940496) (lf 66528306077753) (lf 136351656640566)) (node (lf 7315234859) (lf 190221686292506) (lf 3359007) (lf 7315234859))) (node (node (lf 13624270987) (lf 103366643826858) (lf 62129454243913) (lf 3309933)) (node (lf 450583) (lf 7181262859) (lf 132506722107568) (lf 136349643374616)) (node (lf 123705863938193) (lf 14564368595) (lf 1121531562716496056) (lf 16643981379)) (node (lf 132503030849681) (lf 53332555702301) (lf 3408183) (lf 132503030849681))) (node (node (lf 5301739535) (lf 12685090977) (lf 59930565173323) (lf 3252619)) (node (lf 237595) (lf 14027432077) (lf 133605898215603) (lf 1425443)) (node (lf 11745419399) (lf 188022394601494) (lf 139104597409980) (lf 138553498501216)) (node (lf 102266796662930) (lf 53332555735073) (lf 3260741) (lf 102266796662930)))) (node (node (node (lf 10134610055) (lf 1107986675685179542) (lf 1013430876934635680) (lf 3539287)) (node (lf 3422740499) (lf 56630151028807) (lf 68727060930637) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 62127843434513) (lf 138554908754132) (lf 16241770610)) (node (lf 58827831861259) (lf 123709622493337) (lf 3350935) (lf 138554706460786))) (node (node (lf 2885804043) (lf 16711622809) (lf 56631493189671) (lf 3359079)) (node (lf 116558702747794) (lf 14564270279) (lf 70926084153393) (lf 10200834072)) (node (lf 2214830097) (lf 7718215763) (lf 13872528070710125199448) (lf 12483076154)) (node (lf 96218744414351) (lf 6510321749) (lf 3490079) (lf 96218744414351))) (node (node (lf 15944059559947) (lf 1548349) (lf 13282196226605860028488) (lf 3457393)) (node (lf 100065759912082) (lf 1679437) (lf 64329148424243) (lf 100066027552796)) (node (lf 15100813465) (lf 14832836821) (lf 68727329366109) (lf 15435874382)) (node (lf 16174686353) (lf 123709890928797) (lf 3211577) (lf 16174686353))) (node (node (lf 96216999387275) (lf 12617973936) (lf 1630362445917274154) (lf 3473785)) (node (lf 483355) (lf 44535523139599) (lf 1099011914909499570) (lf 15033172003)) (node (lf 15503515783) (lf 6510288981) (lf 3129472) (lf 16241279077)) (node (lf 3825639475) (lf 12987084341976316379168) (lf 3162443) (lf 3825639475))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 123710025179345) (lf 3440975)) (node (lf 114908697059469) (lf 581699) (lf 129207851638955) (lf 3391869)) (node (lf 102265051635858) (lf 1504246261309030414) (lf 68727329415253) (lf 16643981347)) (node (lf 1908903) (lf 6510288921) (lf 8658067553) (lf 133056342933606))) (node (node (lf 13356032135) (lf 66524279136281) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 12013707411) (lf 6912794631) (lf 139104396091627) (lf 102264245534736)) (node (lf 2214813719) (lf 101553310987325458780586000) (lf 16577880295) (lf 12214452278)) (node (lf 129204361715851) (lf 136903761928345) (lf 3383707) (lf 129204361715851))) (node (node (lf 80396297311661228071944203) (lf 1414163272303001642) (lf 1108013067185963206) (lf 3228009)) (node (lf 1677910023) (lf 14564270217) (lf 132507057856721) (lf 10201186328)) (node (lf 18143888220177) (lf 14228807826) (lf 136905775554777) (lf 136351925076026)) (node (lf 96218677297294) (lf 6241820701) (lf 3326245) (lf 96218677297294))) (node (node (lf 112159850864778) (lf 11658617006051033448476) (lf 16712016103) (lf 3473779)) (node (lf 48932092911641) (lf 7315628109) (lf 135806129692899) (lf 10469810204)) (node (lf 417827) (lf 16443416725) (lf 14020102025498824769596) (lf 16912449614)) (node (lf 63225878437907) (lf 139103053652125) (lf 3522875) (lf 63225878437907)))) (node (node (node (lf 1543626759) (lf 1396146674501828630) (lf 123709890961569) (lf 3178833)) (node (lf 114910844559501) (lf 11953940565911115726914) (lf 129207784521898) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 62127843434573) (lf 112434676543674628493180980) (lf 1425475)) (node (lf 1515657) (lf 66526963769429) (lf 14167680481138641338464) (lf 133056611369066))) (node (node (lf 10268844169) (lf 16711622839) (lf 16242262243) (lf 3375457)) (node (lf 14161207443) (lf 1646665) (lf 131957302051020) (lf 126453501706256)) (node (lf 1288047087359016974) (lf 132506252353737) (lf 2039929) (lf 128655075131446)) (node (lf 128655344099466) (lf 6241738779) (lf 3244303) (lf 128655344099466))) (node (node (lf 13624254603) (lf 103916399648939) (lf 1108012517094375590) (lf 3506539)) (node (lf 3691175955) (lf 7181279307) (lf 132506990739664) (lf 128653061865496)) (node (lf 10805813401) (lf 7852433491) (lf 1121531563521933528) (lf 15704342595)) (node (lf 16174686383) (lf 68725987057749) (lf 3326251) (lf 16174686383))) (node (node (lf 43431850270731) (lf 16980091037) (lf 16712016073) (lf 3277173)) (node (lf 7969822190145161560200) (lf 15906480331) (lf 134706483716275) (lf 133051376877596)) (node (lf 56628540137479) (lf 5973270551) (lf 139104664395965) (lf 131956428636256)) (node (lf 133603213631667) (lf 1843297) (lf 3178821) (lf 133603213631667)))) (node (node (node (lf 4764917767) (lf 1107986675685277862) (lf 1013431976714764448) (lf 3424599)) (node (lf 7674638256168252833928) (lf 14228750536) (lf 62129722712109) (lf 3506559)) (node (lf 121508719763613) (lf 44535523123217) (lf 139104664576213) (lf 15436464230)) (node (lf 1400875) (lf 66526963769369) (lf 3260675) (lf 136355548954736))) (node (node (lf 1138699) (lf 1515673) (lf 958565) (lf 3162467)) (node (lf 7748434236364146507923) (lf 7047094345) (lf 62129722695761) (lf 136349106503696)) (node (lf 157231907782670) (lf 1080978823225868432) (lf 66528305946681) (lf 138550679928886)) (node (lf 4094042157) (lf 190221686226970) (lf 3408159) (lf 4094042157))) (node (node (lf 11476885643) (lf 103366643826842) (lf 66527500755017) (lf 3285391)) (node (lf 100615582834835) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 138548666662936)) (node (lf 15100813469) (lf 14832804051) (lf 1121530463204868280) (lf 16912449603)) (node (lf 1450129) (lf 68725987057693) (lf 3424567) (lf 1450129))) (node (node (lf 5301723147) (lf 12685025441) (lf 59930565173291) (lf 3375481)) (node (lf 3959660571) (lf 15906611405) (lf 1108019665061036242) (lf 12214255651)) (node (lf 15503581351) (lf 188022394503190) (lf 139104597278908) (lf 15435874405)) (node (lf 133053390700723) (lf 12987084341976316444752) (lf 3293509) (lf 133053390700723)))) (node (node (node (lf 11208351879) (lf 1107986125593821334) (lf 1859683) (lf 3359067)) (node (lf 5570224147) (lf 6912811079) (lf 68727060930605) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 62128917192781) (lf 138555110105300) (lf 16644423800)) (node (lf 10994520700901422022666) (lf 136903762026649) (lf 3449251) (lf 138555109113976))) (node (node (lf 5033287691) (lf 1531963) (lf 1612345848116297798) (lf 3424615)) (node (lf 1237015) (lf 15638012103) (lf 13577380161132188991568) (lf 11678187544)) (node (lf 6509830173) (lf 7718215763) (lf 13872528070710125199416) (lf 126456320278586)) (node (lf 792729753094504590) (lf 6510321741) (lf 3522847) (lf 792729753094504590))) (node (node (lf 24740957921293) (lf 68723570860077) (lf 136905372803303) (lf 3482023)) (node (lf 100065759912070) (lf 5436448843) (lf 1666395641519816786) (lf 102265050841116)) (node (lf 15100813457) (lf 16443449557) (lf 68727329235005) (lf 15704342606)) (node (lf 1466419) (lf 139103322218701) (lf 3391803) (lf 1466419))) (node (node (lf 96216999387271) (lf 12617973920) (lf 1630361895557480490) (lf 3506553)) (node (lf 3959644179) (lf 44535523106831) (lf 1108019114164240562) (lf 15435874339)) (node (lf 100617059360903) (lf 8120901717) (lf 2023647) (lf 16643981413)) (node (lf 4094074931) (lf 12987084341976047943712) (lf 3342667) (lf 4094074931))))) (node (node (node (node (lf 1204363) (lf 31339772796951) (lf 123710025179297) (lf 3457359)) (node (lf 114908697059465) (lf 614467) (lf 129758144512202) (lf 3416479)) (node (lf 102265051635850) (lf 1504245711217672206) (lf 68727597867093) (lf 16912449571)) (node (lf 1515697) (lf 8120901705) (lf 8658034801) (lf 136354877866086))) (node (node (lf 7305658333200028598407) (lf 1405154423445291032) (lf 133606435250403) (lf 3539291)) (node (lf 14161191059) (lf 98531217785703672605851654) (lf 132507057873101) (lf 9664315408)) (node (lf 2214813711) (lf 101553901350691461164236816) (lf 16577880247) (lf 123157516910646)) (node (lf 129205167022219) (lf 1117012018828214424) (lf 3424519) (lf 129205167022219))) (node (node (lf 9597722763) (lf 1414163272303001626) (lf 1108013067185963174) (lf 3391851)) (node (lf 3691192343) (lf 8560262142083443769480) (lf 132507057856689) (lf 123155503644696)) (node (lf 53328528777241) (lf 1744981) (lf 136905641238745) (lf 138550948364346)) (node (lf 1450033) (lf 8389369933) (lf 3309863) (lf 1450033))) (node (node (lf 112160656171146) (lf 12685107357) (lf 136905372803273) (lf 3506547)) (node (lf 119309428007061) (lf 100344827939109294114947084) (lf 135806129692883) (lf 126454307012636)) (node (lf 811043) (lf 9003002018649834406036) (lf 14020102025498287898684) (lf 15033213024)) (node (lf 92484965266054652776169490) (lf 1008927826794610844) (lf 3326269) (lf 92484965266054652776169490)))) (node (node (node (lf 2617368583) (lf 1396146674501730326) (lf 123709890896033) (lf 3244369)) (node (lf 6493974569610265067656) (lf 1679561) (lf 1941613) (lf 3408255)) (node (lf 85837127663781805736280076) (lf 44535523155985) (lf 112434676557187076642734132) (lf 1425486)) (node (lf 1908921) (lf 53332287332377) (lf 3162371) (lf 136355146301546))) (node (node (lf 110511187435657) (lf 12416639129) (lf 827491) (lf 3440993)) (node (lf 12013756563) (lf 5436416071) (lf 138554371817676) (lf 128652524994576)) (node (lf 157232310468630) (lf 123709085524113) (lf 70926621122617) (lf 131953610063926)) (node (lf 4094009387) (lf 5570650139) (lf 3457297) (lf 4094009387))) (node (node (lf 10403045515) (lf 103916399583387) (lf 1908841) (lf 3539307)) (node (lf 3691175943) (lf 7181295691) (lf 132506990739632) (lf 131951596797976)) (node (lf 123705863938201) (lf 6241853525) (lf 1121531563521933496) (lf 16107044931)) (node (lf 11879702673) (lf 53332555767837) (lf 3277107) (lf 11879702673))) (node (node (lf 1140973575) (lf 138551150198940) (lf 1117024664621465800) (lf 3309941)) (node (lf 1269787) (lf 14832771277) (lf 135805995344083) (lf 136349911810076)) (node (lf 1324087979878400006) (lf 5570617367) (lf 139104127525053) (lf 133055940280416)) (node (lf 133602945163411) (lf 53332555800657) (lf 3195205) (lf 133602945163411)))) (node (node (node (lf 79187223900077411688054791) (lf 1107986675685277846) (lf 1013431976714698912) (lf 3473751)) (node (lf 1204243) (lf 1630279) (lf 68726792478797) (lf 3539327)) (node (lf 121508719730837) (lf 62128917192783) (lf 139104933028053) (lf 15704899690)) (node (lf 58827831877675) (lf 66526426767385) (lf 3293443) (lf 138554572243056))) (node (node (lf 2885787659) (lf 2039993) (lf 1892455) (lf 3309923)) (node (lf 15944596496403) (lf 7047159881) (lf 62129722499121) (lf 138548129792016)) (node (lf 1318945) (lf 1728595) (lf 70926621024313) (lf 12482887738)) (node (lf 7315267629) (lf 190221015138330) (lf 3440927) (lf 7315267629))) (node (node (lf 13624369291) (lf 103366643761306) (lf 66528037642313) (lf 3375473)) (node (lf 100615582834823) (lf 129206375243915) (lf 1990771) (lf 10469269532)) (node (lf 10805780625) (lf 16443416787) (lf 2072701) (lf 15033172046)) (node (lf 1974449) (lf 105181121531399715324264476) (lf 3506487) (lf 1974449))) (node (node (lf 5301723143) (lf 12416589985) (lf 1630362445917470794) (lf 3424633)) (node (lf 221203) (lf 15906480269) (lf 1108019665061036210) (lf 12482723875)) (node (lf 12282290311) (lf 188021991850006) (lf 139104060407996) (lf 15704342629)) (node (lf 133053122240658) (lf 12986944727638820388896) (lf 3342661) (lf 133053122240658)))) (node (node (node (lf 13355835527) (lf 1515577) (lf 63229100089443) (lf 3391835)) (node (lf 3422773267) (lf 6912860231) (lf 110016382146554406048989228) (lf 9663963152)) (node (lf 8117414157133615939724) (lf 62127843418129) (lf 16712130803) (lf 16912859260)) (node (lf 10994736873683535806474) (lf 136904298930377) (lf 3482023) (lf 10994736873683535806474))) (node (node (lf 2885902347) (lf 33539064487963) (lf 1612345848116297766) (lf 3457383)) (node (lf 1677910035) (lf 14564335817) (lf 13577380161132188991536) (lf 100065759117336)) (node (lf 2214797329) (lf 942163) (lf 13872528070710125068344) (lf 128655343566906)) (node (lf 96768768688294) (lf 8389402717) (lf 3178789) (lf 96768768688294))) (node (node (lf 42333143965709) (lf 68723570860061) (lf 132506789404873) (lf 3506545)) (node (lf 100065692762246) (lf 6241755211) (lf 1666395641519816754) (lf 10469531676)) (node (lf 1008894837687255184) (lf 14564368533) (lf 68726792364093) (lf 16107044942)) (node (lf 32439284441139) (lf 123709890863261) (lf 3440955) (lf 32439284441139))) (node (node (lf 79174434898054) (lf 12617908384) (lf 130307900334283) (lf 3187075)) (node (lf 102814874558611) (lf 43435743043599) (lf 2007157) (lf 15704342563)) (node (lf 127005875364007) (lf 5973385241) (lf 2015454) (lf 16912449637)) (node (lf 7852171315) (lf 123710025212121) (lf 3490125) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fa3cfc3170601 0xa523d0c16102ce 0x1a3431d47a3857e 0x1e9e34685b28f4b) (w 0x1ea63b484510ee1 0x9523d5c0fb025d 0x19e433b47ad81de 0x196633c86588f5f)) (q (w 0x11123d8c0fb0e71 0x114438a47b3884e 0x1ede33c862e8f6b 0x1ee629f83fd0cee) (w 0x1cf23ddc4510a75 0x1e9c31647bd81f6 0x1694345857a8f7f 0x1f0e34686748f83))) (q (q (w 0x1a2a3e2c68d0c59 0x1f2631687c78d1a 0x1f361fe87cb8af6 0x1eec21e87a50ce9) (w 0xc8c35647a588a2 0x18ac2e146ad8f06 0x1f3e14681690bea 0x110c3e8c59f0c7d)) (q (w 0x8740c182168fa7 0x1f1e3e38674843b 0x1f5e3dd87d58af6 0x195a3ecc2e90f45) (w 0x130c34587db8d1a 0x168c2de47dd8af6 0x17c433986508fbf 0x712250c28d0942)))) (q (q (q (w 0x1a542bd47e18346 0x15ec2d186968fc7 0x1eaa3f3c5bd0fcb 0x3ec09847e981a6) (w 0x1fb61c187cc8fd7 0x18ea3f7c1f10011 0x1eb23edc4bd0fb6 0x30409947ad84b6)) (q (w 0x129426647f18282 0x1fd633985f08fe7 0x1fde13682670e8d 0x1a0a3fcc26b04a9) (w 0x18cc31845a58b4a 0x1ff632e86068ff7 0x1ffe2bd83050d26 0x1062400c1d70501))) (q (q (w 0x18cc3044803865a 0x16762ce85d4900b 0xfea2d2c5a50b65 0x1a3430e45b38f7e) (w 0x18762d085e28bab 0x16d42eec6870bb9 0x187630e8624900f 0x9f2404c5d50d05)) (q (w 0x1a442bd480b84de 0x1f963f285d8901b 0x203e1ee83d90529 0x41608380070209) (w 0x83c083c5a10bad 0x19e430a48118b76 0xdd440ac5b71027 0x20663468610902f))))) (q (q (q (q (w 0x16742db481b8cea 0x14641788570903b 0x16ec0838210903f 0x1c9c1c187329043) (w 0x206640c862c9047 0x16ea412c6870d09 0x205c09645a18b42 0x20a62f6828c904f)) (q (w 0x166e0b4859b0b89 0x7122e2c5270afd 0x14442a8482b809e 0x20be0c28552905b) (w 0x6fa418c26904a9 0x68c24548338346 0x20de0e8827a906b 0x91c41cc5dd0ba5))) (q (q (w 0x144427b483b8422 0x20fe2138488907b 0x203a420c68d0c01 0x1a1c30f4843865a) (w 0x1cba309c613108b 0x16e2421c7351086 0x212618288478ffa 0x212e2c285810ee1)) (q (w 0x21362c3858b0ee1 0x213e0ba84610895 0x214639385890e65 0x154a429c7d10c2d) (w 0x160c36748558316 0x45c05d48578daa 0x2124099411786c6 0x205c09943638e1e)))) (q (q (q (w 0x45e051811690b3 0x95a42dc4510881 0x1b8a415c1a11056 0x16243c3485d81e6) (w 0x6840e0485f8ed2 0x218e0e481c290c3 0x18cc34a486582e2 0x219e3f381328d2b)) (q (w 0x21343b685890f29 0x3540f58216909b 0xafc16184d283d7 0x167e2cf865a90d3) (w 0x1dca435c3830e39 0x12c2436c6e30796 0x19e4331486f85e2 0x23a439c5df10e3))) (q (q (w 0x12ba025c04b00a2 0x21d626984cf05e2 0x114425e4877831e 0x21ee33f858e90f3) (w 0x16fe0b480010b7e 0x2330c6870cc1 0x8422c7c5910b1e 0x16460f182451072)) (q (w 0x9ea43ec1ad0389 0x179243fc1d704de 0x14042b245a38b46 0x220e20e84869103) (w 0x221602a80570919 0x221e02880530919 0x15d2444c1a30381 0x82a445c4ff04b6)))))) (q (q (q (q (q (w 0x12942b848399072 0x148428f842a911b 0x149c294842a911f 0x224e32e864a9123) (w 0x91a44ac1810381 0x1a1c323489783c6 0x2266114827a8c8f 0x12b244dc1d5011d)) (q (w 0x19e4324489d8992 0x198e26e84770cc6 0x133244fc5a30489 0x19fc2fd48a1891e) (w 0x228e28087648bf7 0x15d2452c44f0a81 0x71c26048a784d2 0x22ae24885669153))) (q (q (w 0x18f2456c4910981 0x1f0c30048af8cf2 0x62c26847c38a7e 0xd7414a48b1899a) (w 0x22d61cf82949167 0x14fa45bc51b0a99 0x63c2a848b98716 0x224c23d48bb8a9a)) (q (w 0x22fe0e38280917b 0xa34000887b0bd9 0x77c0f085be90f7 0x9a413383e89183) (w 0x9fc0c3827c9187 0x231e1968294918b 0x1052464c41d09ed 0xe9c465c41905de)))) (q (q (q (w 0x962466c28f0526 0xafc20a48cf83da 0xd742b848d1882e 0xc6018829491a7) (w 0xff246ac2bb0551 0x171438448d78646 0x18cc32f48d9818e 0x236e1b084f48cbf)) (q (w 0x1c7a416c51f1059 0x1efc1fc48dd8aea 0x30c09748df825e 0x238e0f684fc91c3) (w 0x105a472c6870b69 0x14fa473c15d0656 0x1404474c57b0f8e 0x23b63e583f891d7))) (q (q (w 0xec4477c8450d1d 0x16141df88f18af6 0xb2c168887a91e7 0xb0415c844a91eb) (w 0x23e6403824891ef 0x4ca47dc0f111c2 0x12ba47ec20d103a 0x90c27148ff85ea)) (q (w 0x13fc29d424388fa 0x75c2674901889e 0x241624884769207 0x9f2483c45d09a5) (w 0x239430f4909829a 0x242e17d83b491cb 0x1a1c2de861f026a 0x243634b868f0bd6))))) (q (q (q (q (w 0xc9414687f50c1d 0xd0419c887a8feb 0x24460b78442921f 0x1974489c6930af5) (w 0x244448bc63f122b 0x42cb862b0b8e 0x32c168829f01a2 0x3c229890f06ee)) (q (w 0x181c221843d060a 0x19e432e86150c7a 0xb4414f86910d26 0x14842a749198596) (w 0xe841cd82949237 0x22d61cc88b4923b 0xed2463c329118d 0x133248fc2cf01e6))) (q (q (w 0x1974311492191fe 0x1efc1fe464b8c96 0x3c409749238262 0x30c1c28816924b) (w 0x4ec35c492791c2 0xefc1da49298d36 0x225644a81c49257 0xb542cc85e90bf9)) (q (w 0x197c318492d8002 0x114c19084bc8cbf 0x134c2b584b0925f 0x5e40f9818104ae) (w 0xd1422384f509fa 0xaa414882bd0572 0x24c621384890afa 0x1114499c1850899)))) (q (q (q (w 0x24c4213857d126b 0x109c24682d700ae 0x69c0f94931800e 0x15f4213893109fa) (w 0x77427c4931800e 0x1f963f2820c926f 0x181a083c1070c31 0x24ee1838939922a)) (q (w 0x14fc10684ff126d 0x1a3431986750bae 0xe2c1ba86110c32 0x1c542be80c1053e) (w 0x1c2435e82251262 0x24f63f3812e926f 0xc2418d84d30e31 0xd8c09b8280927f))) (q (q (w 0x6440c68189127e 0x1c3c01686a100e6 0x4bc40e820c805b 0x250611a80ea903b) (w 0x219a4a1c4a50e3d 0x564350894580e6 0xe6c0168941026e 0x1c1f580df01a6)) (q (w 0x1c3c14f89370e12 0x22ea016c9310e2a 0x87c10640df8afa 0x190421e844f0a9e) (w 0xdd430c86330bae 0x24de0ee87090afa 0x24dc1ce80c70d79 0x107406f8379053e))))))) (q (q (q (q (q (q (w 0x15f428984f509f2 0x1c6249bc7150e12 0x161c2c089419286 0x18543db83f89287) (w 0x1c744a1802c8f6f 0xb6498870f126e 0x24c61b988150265 0x24de2c585851281)) (q (w 0x34c40bc817025d 0x25261f683ea928f 0x23d418082e10769 0xe1c1a0894b921e) (w 0x4d41ba837700ee 0x253e0d388ce929b 0x5e44a8c461088d 0x109c27a85150962))) (q (q (w 0xff24a9c57d0526 0x75414049558622 0x37c45a83ea92af 0x10f24acc2930a26) (w 0x18dc21288f508aa 0x24424adc5970c56 0x18ac31b85c7084a 0x34406580010b2e)) (q (w 0x19e42de863d025e 0x3ec34b86910bd6 0x1c4c379870d0af6 0x1c2c01a847109ae) (w 0x1b62488c70f053e 0x109421e495d827a 0x256c183495f8c6e 0x34406581290002)))) (q (q (q (w 0x181c4a6895b853e 0x16f430f86150c7a 0x17ac34386790cba 0x1a5c34786910d26) (w 0x1c74488857b01f6 0x1c2c387829f12b2 0x1c4c379870d129e 0xd41a3847109ae)) (q (w 0xb44a98715040a 0x249e0a089269223 0x22d41ce87110d7a 0x3bc149851301be) (w 0x25364a98715053e 0xa0410b815b01b1 0x145425881d70452 0x15f414981ed09f2))) (q (q (w 0x165c31585c681b3 0x110c2e3c00102de 0x1eac31e80d10196 0x18cc34885bb0cf2) (w 0x36438587e30af6 0x1bcc38689490e22 0x10741028035000e 0x1c3c14f8055091a)) (q (w 0x1a824a7c9530e2a 0xde4039841b0662 0x11441ba81350e32 0x19e431e843d12b6) (w 0x1a442dd86090c32 0x1f8c2bd83db0c66 0x252438880d9020a 0x253438e894f026e))))) (q (q (q (q (w 0x123420e870f053e 0x1c3448880ef00aa 0x11c426b87130de6 0x1c5401a8007068e) (w 0x1c42016c02d12a6 0x144c06f88b5126e 0xb406cc9430e3a 0x1a3c2bd402d8526)) (q (w 0x24463428687020b 0x48436c49378ac6 0x15842b183cb04b6 0x1a2c34686830243) (w 0x1c7438f89430af6 0x144c28a836506c2 0x15c23f84f509fe 0x15f4247802d009a))) (q (q (w 0x1360348866805b 0x15e2bd86950c31 0x1a5614f847f86ea 0xe7435e80c70e1e) (w 0x109c06f871506f2 0x25362be851309ea 0x1fbc27e848104b1 0x1f9c3d5494f8afa)) (q (w 0x256611a895692a7 0x1d403b83871295 0x181c09a837506ee 0x19742de861f0c2a) (w 0x1a4c2f586870cf2 0x3ec34b868f0d22 0x1c3c14f857b01a6 0x1bcc386894f0e16)))) (q (q (q (w 0x2404b83470e26 0x23b24a5c7150e3a 0xf1c487494f87aa 0x1d403b83870ac2) (w 0x4d41ba83770d06 0x1a2c2dd86190d1a 0x34c3f1857b0c66 0x145438f870f053e)) (q (w 0x3bc05784f909fe 0x1bcc38687151296 0x242be848f0e26 0x252e4a6871d005a) (w 0x13f424687ef0351 0xa4c06c494d8afa 0x256e0c084d281b3 0x18cc1c5861906e9))) (q (q (w 0x2f406a87e30d7a 0x35600481ef016a 0xa7c06a80a90439 0x144c1b2871d0e1e) (w 0x252c38481ef09f2 0x2534213871501b2 0xb6401680090afa 0x1c2a016c02d0526)) (q (w 0x9ac36c40a992a6 0xefc1e0871f01ab 0x23761df88dd03df 0x50405487cb07f2) (w 0xd6c38886bd0186 0x37c1bc88b5073a 0x1582054c2930a26 0x8bc10d494b9222)))))) (q (q (q (q (q (w 0xefc476417782ee 0x30c0bb86bc929b 0x35c0bb4961817a 0x23720bbc6bd01af) (w 0x99c48448dd8772 0x1a1c3474963846a 0x17dc14646858d0a 0xefc18b89408bef)) (q (w 0x24224a0c3f907fa 0x34c23f496584da 0x18544b0837492cf 0x25862bd86910cf2) (w 0x5de4b0838b02ed 0x24420d83db00cd 0x1cc35081590056 0xc04183830900d2))) (q (q (w 0xe2c1a086bd11ea 0xdd41bb8379070e 0x1f8c31986090c32 0x1c440bb870901a6) (w 0x1c74387829f1292 0x1c4c379870d0152 0xc2be83470526 0xae38a802d0016)) (q (w 0x246258817b12a1 0xa4c21384f50a2a 0x2a406c802a8153 0x10f2015c57d005a) (w 0x2a6228802d922e 0xac2bf40d98e32 0x5ee3ed843c82ef 0xac3edc51f0afd)))) (q (q (q (w 0x245648a865a922f 0xe6445d4949897a 0xc5c0bd49518e22 0x18cc30c417b88a2) (w 0x25a603b813492c3 0x1a142b3496b81a2 0x69c3f746858af6 0x25be4b3870892db)) (q (w 0xa7c435857f0a4e 0x25ce0ac841892e3 0x25d60f980070351 0x259a4bbc3090601) (w 0xa7c4b74979853e 0x5dc29387150e1e 0x1cc069836292df 0x4dc0ac83090d42))) (q (q (w 0x25ee38784150826 0x92c4bec5a30d2d 0xd0447a497f8af6 0x4d4180837700ee) (w 0x18cc2dd86090c32 0x3cc2bd87e3121a 0x1c4c379870d01a6 0x8d414045bb853e)) (q (w 0xf6c2dd86d88c13 0xe2c35e897b0772 0x1c244b78379070e 0x25c438881770a4e) (w 0x1c3c14f89170e3a 0xae38a802b068e 0x87c35081570501 0x12fc2a08323038e))))) (q (q (q (q (w 0x16ee32b8675097a 0xee41f1895d11d9 0x17662f585d8921b 0x245e06382250fc9) (w 0x1af24aec0f30db1 0xe2c388896f92f6 0xfd24b8c37910d6 0x97c12347cb8f96)) (q (w 0xdd432e861692f7 0x12f432f83f49303 0x4dc10f82808cbf 0x260e06988ed0fca) (w 0x9f24c2c18f0501 0x155c258498782b6 0xde41c5896e9313 0xac292817692df))) (q (q (w 0x162c45a87108057 0x25420bbc7191176 0x129438f89518b0a 0x1c7428f851302ee) (w 0xae149802b1286 0x13d40bbc4ff1295 0x260a4c5c71f0b06 0x22ec2a783790316)) (q (w 0x260e06987e5043e 0x114448b85bb0d79 0x1a344c1871d10d6 0x1c2438c857b0d16) (w 0x160c4c584ed0e2a 0x77438f83bf0e32 0x9f409b87aa8b77 0x10c48780d10452)))) (q (q (q (w 0x92c1da83b304b6 0x179430f892f0ace 0x1a1c32b86830b7a 0x1a5c347868d0bd6) (w 0x1c3407d857b0d16 0xefc2c187130de6 0x7742dd81ed0e16 0x1c5438c82db091e)) (q (w 0xa54254871f094e 0x5dc27c45bb8056 0x160c24783bf0b76 0x12a438f84a70e32) (w 0xdda0bbc02b052a 0x18542b0812f0756 0x19e409b86830b7a 0x1a4420d868d0bd6))) (q (q (w 0x15ec1bc868b0d2e 0x25fa2ddc0d312ce 0x1c240f6870b01f6 0x123427f81950b76) (w 0x11fa2dec1dd09ea 0xde41d186bd0186 0x2a438e45e59176 0x16f420e84ed0bca)) (q (w 0x2a638a87190b06 0x110c1bc89810c7d 0x85c0b5882f017a 0x1c2428e8231042a) (w 0x13f427f841d0b76 0x1c3c14f80a909f2 0xbb424781770e22 0x1c642c182f105ea)))))))) (q (q (q (q (q (q (q (w 0x129c38a84a90e3e 0x197a054c02b052a 0x160c1df886b062e 0x16f64b7896682ef) (w 0x114414f81770e22 0x147c384871d0e1e 0x1c54054857d0a4e 0x1c642c182f5091e)) (q (w 0xa54254871f094e 0x25b44ba40a98056 0x1114223802502f2 0x13f4246851d08ca) (w 0x2a4213852509ea 0xac14a82ed0952 0x2a61ab88ba8057 0x3bc084811d0db1))) (q (q (w 0xecc084c13704b6 0x1a0c31089410ace 0x185434686790c5a 0x1c3c14f83710c22) (w 0x1796069812e82ef 0x17ae17a82f10825 0x2a614a88b50151 0xa3431a867f0bd9)) (q (w 0x10f41898507084a 0x19d432084bd0f76 0x186434686330cae 0xa7c22883710c22) (w 0x4f408d86d88bdb 0x13fc45d4619826e 0x15841bc886b0c7f 0x1a3430c868311da)))) (q (q (q (w 0x2c4053857b0d16 0xac2478345077e 0xbd414987190b16 0x1866254871f05ee) (w 0x14342fa862b0cdd 0x150418e8203051a 0x19d449784bd0a76 0x1f04228858b0cae)) (q (w 0x1c74497c86b1312 0xd1c1a983571176 0x1c342c58619052a 0xac24784d70e26) (w 0x10f230cc7190e2a 0x1c7420e894188a2 0x13fc1bc88bb09ee 0x185431e812106e2))) (q (q (w 0x1a4434686790d06 0x2cc053857b0d16 0xbdc1a2871f0162 0x123c14984a905ea) (w 0xa7c38c802b066e 0x12f2053c7150e1e 0xdc418686150cb2 0x486228829f0bda)) (q (w 0x24fc20d81590d41 0x71c17bc70f0612 0x86a2f6c4bd097e 0x110417b816b030e) (w 0x1a34300863b0602 0x23d438485ed0cae 0x34406580d30d7a 0xddc1c3838b017a))))) (q (q (q (q (w 0x11bc228805706e2 0xd1c1a983550e3a 0x1c3405382950152 0xcdc24787130de6) (w 0x1c3c14f87190056 0x29e38a86190e22 0x1c7438f84a90151 0x1c4405389430b06)) (q (w 0x29e01587190c32 0x1a8435e81db0c11 0x2a609b81430282 0x85217bc81306e5) (w 0x15c1b8446f8452 0xc1c09583b68bdb 0xddc06880cb11ea 0x197430f86150c0e))) (q (q (w 0x1a4434986870cf2 0xe1c2bd86198d1e 0xa7c45d871d0bda 0x1c4c379870d0e1e) (w 0xd5c1a98347066e 0xac05384a7052a 0x22ec38e46598e2a 0xd5c32c8943127f)) (q (w 0x29c253829506a6 0x2b410b40a78056 0x111c0c185528cb3 0xc154496d88ca) (w 0x17c4146497585b2 0x2606069820c8be3 0x9622380250551 0x26262278983888a)))) (q (q (q (w 0x7ca4c5c0fb0491 0x13dc2468575049a 0xd5c1aa82d90122 0x8c10d83450526) (w 0x6140c78003000a 0x24d401589830552 0x1532048c0a7084e 0x25c409040a788ba)) (q (w 0xbd438f870f053e 0x1c4c379870d0952 0x250c38a848f08e2 0x24ba090c7190e3a) (w 0x250c24787130e1a 0x24be38a871d0e32 0x8944b8c15b0d79 0xe2c4b8498d8e12))) (q (q (w 0x197433d898d0a82 0x104c18484bd0cb6 0xd544978711082a 0x48414a834706a6) (w 0x123c26b871908a2 0x1c54015857d066e 0x250c29387090a4a 0x486048851f0e3a)) (q (w 0x5da32dc0d306e5 0x1c54247886b077e 0x16f20bbc71d1286 0x5dc388870f053e) (w 0x1c7c14a835906aa 0x250c09084a5094e 0x147c38a87090e3a 0x2442be85250a4e)))))) (q (q (q (q (q (w 0x15c2015c02b066e 0x8cc10d40918a22 0x5de42a82808243 0x1c7c388880f0121) (w 0x257a1acc5830b16 0x243c2cb84530c56 0xb441a0800d0002 0x1e7c182837106ea)) (q (w 0x1a3432086010c22 0xfd4318862d0c66 0x1a82229c317053e 0x13fc2b045bd82a6) (w 0x10f41bc84b51176 0x1a2c346868312ce 0x15ec34886790c7a 0x215620e843c8cf7))) (q (q (w 0xb2447a8487056e 0x24be182830100ee 0x10f41dc84b50b75 0x18ac31b84250cf6) (w 0xc24189828d0bea 0xddc1a08339125e 0x13fc30a863d0c0e 0x1a4c45d86790cba)) (q (w 0x259c2bd83790d22 0x16ee14f847101a6 0xdd433dc0c30d79 0x257e1bc83a3125f) (w 0x1c2c4b8c0fb0769 0x263e24388e30592 0x10f425a89190601 0x1c342b0898f083a)))) (q (q (q (w 0x1c2414f87130de6 0x187c345868d0d06 0x19e431e868f0d0e 0x1a4c32e86070d22) (w 0xc6c2de841a8d1f 0x220c48c45bd8612 0x1b642de83010592 0x13fc34783b90796)) (q (w 0x1854303895f1176 0x1a4434986790cba 0xa7c1f585bb0af6 0x1c4c379870d0e1e) (w 0xd6414a82db09ae 0x15fc38a802b0e32 0xdd440c83f48b77 0x114e229870e8d1f))) (q (q (w 0xee41ee83790e22 0x1c7c28880911176 0x1bcc38683590b76 0xac23884d70e26) (w 0x1c6414a82db0e2a 0x20662fa828c8b77 0x170c21e862b0536 0x142427a8169083a)) (q (w 0x19043dd84ff0a0e 0x127431886330cfa 0x11442c3865f07ea 0x1f1c2a04883862e) (w 0x107427a47c78af6 0x1eec21e84ff1233 0x1a3433c86750c7a 0x11442c3868b0d22))))) (q (q (q (q (w 0x264628e84f4931f 0x18b41fa83b90ae1 0x1e9431d84ff0d1a 0x1c542288587087a) (w 0x12824c9c719062e 0x263c2bd41b7836e 0x109401644a18b0e 0xa342fa862b0c6e)) (q (w 0xa7c250838706fa 0x1c4c379870d0e1e 0x161c16d847109ae 0x1c5438c871d08a2) (w 0x10f2250c2950b76 0xca4458445b88b6 0x17d623484cc8b77 0x9f24c7c3eb0afd))) (q (q (w 0xca42fa4995880e 0x128414a802b131e 0x3cc06a870a931f 0xce447a40d581f6) (w 0xdc422a80130682 0x184421e84430602 0x18cc34686410c02 0xfd434786310c5a)) (q (w 0x15da22ac29f0b12 0x184636c860184da 0x11541df83c10e3e 0x121c388841d10d6) (w 0xba446382ef0e1e 0x263c38e88b10612 0xac38986f30e1a 0x128625082950e2a)))) (q (q (q (w 0x181c32e85b90261 0x1a3e03983050c83 0x15ea312c6330c49 0x504476497d92fa) (w 0xe7435e88bb06f2 0x12841df85131176 0x113c14f802c931f 0x1c4445a854d0e1e)) (q (w 0x13d420e8293131e 0xb638a84a10a26 0x1c7c048835b1175 0x144c015802d131f) (w 0x144c4a8402d8942 0xac0168513131e 0x1f5c38c402d8942 0x36606c871492a3))) (q (q (w 0x197a4a8c9510e29 0x16416c465f8936 0x265e2448487131f 0xfe449581090ac9) (w 0xefc31786210d12 0x18be4be82468213 0x1a2638a89410e31 0x114444183170cbd)) (q (w 0x5ec2ad87a48cbf 0x15c20bdc29f0cbe 0x1e9628a865f87b2 0x16042c4871f0e22) (w 0x181c03983049107 0xcc432e83090d42 0x15ec06c86931162 0x1a4e38e88830c0f))))))) (q (q (q (q (q (q (w 0x1c640bd89930e3d 0x220c38986f30e1a 0x1c5414f84f5083a 0x25f62b8871e82f7) (w 0x11544c9c3b9077e 0x115638986f30e1a 0x10f41fe87c50c75 0x1c54267844f0152)) (q (w 0x18ee06987088153 0xc2419981d90151 0x1c44435817b1162 0xa4c387829f0d26) (w 0x107438e88830e2a 0x87c4ab40a989ea 0x1a3435086750a82 0x253434581370286))) (q (q (w 0x24342b8417b8af6 0x1c64228817b0e3e 0x2a20bdc8830e2a 0x2a601584a1005a) (w 0x1ffa345c29f01b1 0x1074303468d80e6 0x1c743878997053e 0x113c48146078e2a)) (q (w 0x18cc33e86938a76 0x22c418483f50c62 0x1c4443583bf12a2 0x13fc28a871f0c0e) (w 0x1c7444182930152 0xb601584a1005a 0x2a62bd87c907f5 0x96c13d44a1877e)))) (q (q (q (w 0x36620e80d88c0f 0x1c3c14f8293132e 0xac28f871d0e2a 0xa7c3464631805a) (w 0xcc418486a10e1e 0xac38a86311162 0x15ec47783b28c63 0x105c1ad84188cfb)) (q (w 0x11523e2c57d0d1b 0x21ac0bd47c9883a 0x147c38e86310e22 0x6a20bdc02b005a) (w 0x1f244cb48ef849a 0x99c12a490d8e1e 0x22c4184890c9333 0x1c7438a802b02f6))) (q (q (w 0x18c4388886b0526 0x121a0bdc02d0a3e 0xa7c4b782eb01b2 0x1c5206cc7150e1e) (w 0x203c2b8463192f2 0x1c2406c8630921b 0x231c45849798e1e 0x15f401589791337)) (q (w 0xb428f871d0a4e 0x114a4bcc17b052a 0x1c4c379870d1326 0x1c5438c82db08e2) (w 0x1c3c3e4848688a7 0x114c458830905d2 0xa544bc871110d6 0x1c5401584d702f6))))) (q (q (q (q (w 0x5ee016851f0e3a 0x1c3c229c29f0601 0x14f433b86790c0a 0x104c20a8309131a) (w 0x114427f835d06c2 0x1f5a3e4c7150e32 0x1c643e4829501b2 0x149c384857d0e2a)) (q (w 0xb2427f851f0e3a 0xac0bd84e5090e 0x1f0c18040d9805a 0x105414f898d12de) (w 0x231c1ae83610e1e 0x1c5406c88b10612 0x1c7429387090afa 0x121c16484ff0a3e))) (q (q (w 0xb4015817b09ca 0x1c3c14f879e81b3 0x1eec33b86790c0a 0x1a4a302c2c909fe) (w 0x1c7c08486790cee 0xa5428a836506c2 0x181438c88b105d2 0xb2406c871110d6)) (q (w 0x5ec27f84e5090e 0x147c38e87150056 0x266c38840d9805a 0x161c2c488830e32) (w 0xb428f871d01b2 0xa4c4c7402d8056 0x426232898281b3 0xa5417585771322)))) (q (q (q (w 0x121c02c88ef01b2 0x20fc292842709fa 0x14ea016c02b005a 0x1c744c1886b089e) (w 0x5ee292857e81b3 0x1cc302c15d0d41 0x187c34385b50262 0x4dc36c80f30766)) (q (w 0x19de03981308c3f 0x924385469381e6 0xd642c3871c8f87 0x1f2603986a086b3) (w 0xb401584f3132d 0xdc415b843c89e7 0x1a4433c86150c7a 0x1c3c14f857b0c32))) (q (q (w 0xd5c27984f7083a 0x1bcc3868295068e 0x1c5401683370e26 0x185605280ba89e7) (w 0x29a30cc52711c5 0x58c0cf40a78a42 0x18f62c387ba833f 0x143222cc43108b1)) (q (w 0xa1c16a450d886a 0x143e21a850e85ab 0x7a2285c4350a15 0x5940f341e982ca) (w 0x5be0b0816e83cf 0x127a251c4330945 0x58c0ce449f8866 0xa9e14282a6833b)))))) (q (q (q (q (q (w 0x1082211c1670845 0x59c212442182ce 0x1a4628f882e884b 0x25b23ddc58b11ad) (w 0xa1c496482f8a42 0x238e14388f49107 0x2477c289121d 0x166400045978b2e)) (q (w 0x164e2c980008b33 0x5a000c5950001 0x16a402240178b4e 0x16562e08168808b) (w 0xa320b4c5c302d1 0x17cc14645a78bde 0xb9e2ff82e6851b 0x16322bdc6970af5))) (q (q (w 0x1a1c2d8458d8d32 0x5e33c80168b53 0x1122d7c65d0b5d 0x18cc17340458cba) (w 0x16c633f863485cf 0x16522e0c67f0bf1 0x1a042d345958d02 0x170e33986448b4f)) (q (w 0x17c22c9c6730b25 0x195400045ef8ce6 0xa3632a828c8003 0x20622cbc62b0b2d) (w 0x17a42e445f18c56 0x17362f485cc8b93 0x16622f3c5e90bcd 0xa2c21145998bd2)))) (q (q (q (w 0x108614584208847 0x108a212c28b0849 0x10bc2104423885e 0x109621784248843) (w 0x23ea2f4c2f11139 0x16144a645f38272 0x12862c284a08bf3 0xddc2ffc8530879)) (q (w 0x1c2414f841d018e 0x8b438789970d7a 0x15342a8844f0472 0xcdc27985810e3a) (w 0x243438f871506a6 0xac016829506ae 0x13cc277899689e7 0x1a22279c02d0056))) (q (q (w 0x113c2a6871d0b76 0x22bc1b8843d06f2 0x13dc20e880d1026 0xb427983370056) (w 0xdf42f8462b8e2a 0x18d61b88633870e 0xc1a10cc2190e11 0x1ff41db83770256)) (q (w 0x203448988451026 0x121c1648645820a 0xcdc015862b09d6 0x13cc14983450166) (w 0x1c54387829f005a 0xd642dd87188c57 0x16ee279802b0c56 0xbac14f896f0c61))))) (q (q (q (q (w 0x121c38f870f0b02 0x13bc384890d0e3a 0x15f429384e70a3e 0xac38a84f30b76) (w 0xaa449944e7805a 0xb641498345000a 0x149424380591306 0xb42738427107e)) (q (w 0xb3c22940598056 0x139e422860288a7 0x1c3a277c5dd048d 0x25ea279c30908a6) (w 0x1ff427945bb81ea 0x1c7c2c087151226 0x3ec470462b8826 0x195609b814f0d7a))) (q (q (w 0x23c232ec8450209 0xbd42684673859e 0xd1405984f68cf3 0x1a0619489508cff) (w 0x6aa343c4ab1161 0x2b410e468980aa 0x1a5e0818254815b 0x1c05881ab04b1)) (q (w 0x15943d683b28d33 0x41434188450f5b 0x245426048198f82 0x906120847a90a7) (w 0x3cc48f88e511c1 0x2394098489d8d7a 0x174247ac07311e3 0x206c1b945d18b2e)))) (q (q (q (w 0xd6438c481b8a7e 0x1c5a47dc2f10652 0x1f12487c05909e6 0x1ff435e890f02b6) (w 0x13ec0ee8913122e 0x1c54214835506c2 0x147c38e85270e12 0x245602c857f052a)) (q (w 0x1c5c1ae85150c55 0x15fc28f871d00b2 0x24b60ee89168c57 0xd4c1cd84fb0d7a) (w 0x1ff4315890f0826 0x1c5421489151226 0x147c38e85270e12 0x18ae02c857f052a))) (q (q (w 0xedc0ee833709f5 0x168c42282cf048e 0x13cc30586030e1e 0x77427785b4921f) (w 0xd4c35e84fb11c2 0x1f14209813702b6 0x1c2c36c80f5121e 0x15d412d826904da)) (q (w 0x160438f880f0a2a 0x10a438a87170c56 0x15fc28f871d00b2 0xe447744ef852a) (w 0xec40b683130c57 0x110425e8307076a 0x22bc32b87fd0c4a 0x20343e089130fc6))))))))) (q (q (q (q (q (q (q (q (w 0x124422882cf053e 0x22c438f87190e1e 0xee417a880f05de 0x1c2438a86f30e26) (w 0xb6c28f871d0a4e 0x16438b857f09de 0x243e07985e48f8b 0x4dc1d3814f0db2)) (q (w 0x1ff427984170826 0x1f142bd89130fbe 0x147c29387090e2a 0x1c5c2bf84ef0526) (w 0x1a1c38c47c580b2 0x16042c3871f122b 0x147c38e893391f6 0x13be3e284ef0afe))) (q (q (w 0x13f23e2c35511b5 0x106a1abc4f706ae 0xd7418480730c0a 0x1ff427a8453060e) (w 0x1f143228913066e 0x1b6246dc29f059e 0x1c3c1dc83df123e 0x1c7409086bc929b)) (q (w 0x1c2405e80c302d6 0x259c1ba84410a76 0x1dc47782b3056a 0x114c18384ff00ea) (w 0x1ff43e8896109ea 0x244c3f183370cea 0xa5416d86450f82 0x10a4379871311b6)))) (q (q (q (w 0x1c3c14f82cf0afa 0x16438b84ef0e2a 0x1c7c2c0871c8243 0x91a46dc5150a26) (w 0x35438583b70c3a 0x1c7c2ba825b04d2 0xcdc1a9893f0b02 0xd5c0ee88db09ea)) (q (w 0x15f421482950f8a 0x1c5c277870f059e 0x1f2249fc12100b2 0x13444b6c30703b6) (w 0xd6431187190ffa 0x1c5c16782f5129a 0x1c54387829f00b2 0x188e090893f11f6))) (q (q (w 0x14b42c389151321 0x190418349158526 0x1a8436c807301e6 0x25be09b815d02aa) (w 0x185c26987fd12d9 0x25bc20d895f0a8e 0x144438f85830e32 0x10a427a89150e3a)) (q (w 0x16438b82cf0afa 0x1c54277870f053e 0x188c090893f11f6 0x188e30983b68243) (w 0x1c2c06980fb06ee 0x2cc05686990e12 0xa4c0908337068a 0x1c3c167829f127e))))) (q (q (q (q (w 0x1c5c38a84ef0afa 0x189448f40ad80b2 0x5ec05641218fc6 0x1a6607e819c89df) (w 0x244a257c4af0999 0x1c5c38c89051126 0x172c34c858e922b 0x6cc17285f11052)) (q (w 0xedc01d82a10532 0xc0423b847d0762 0x1ff444986250606 0x1c3438989130fc6) (w 0x197a34cc2cf0de6 0x32c2cc493f895a 0x24d24b6c13301a2 0x201420e8301052e))) (q (q (w 0x29a4b7c7e3122a 0xa6443d49798a26 0x16942b3497b8542 0x97c1e580f511c2) (w 0x5540ad86d90d7a 0x192c48245a5826e 0x1f1436c841d123e 0x192e16783b907b6)) (q (w 0x22724b7c52512dd 0x1b6409b81590796 0xc6c2de841b0d42 0x1c64325896f0612) (w 0xb3c14a80ad0a4a 0x192e02c87170e1e 0xee41ed81210db1 0x1f263e48302913b)))) (q (q (q (w 0x247a4b7c3090662 0x55436c498d8796 0x20144b7841b131a 0x227408287e3108a) (w 0x1c3c16782950c96 0x2462325c0590e2e 0x191c1db8477066e 0x3542478105108a)) (q (w 0x203c28a85750cbe 0x2b4292864b0e3e 0x1c5c38782cf052a 0x157c1da464b80b2) (w 0x197c07d82470e3e 0x11dc0f6848f0e16 0x177442286470e12 0x10740ee8105122e))) (q (q (w 0x13d427c86bd0e3a 0xd4c1cd88b506ba 0xa5438782cf0c96 0x2b429280590e2e) (w 0x192e2de86d88abf 0x48232ec65d1299 0x10744c441218796 0x195c48284bd0cbf)) (q (w 0x124430188410c8e 0xcac0a9841a9083 0x210418180730d42 0x197409086d90b7a) (w 0xb3c2af80ad0a4a 0x210602c87170e1e 0x251232ec65d0e2d 0x2466350889d8186)))))) (q (q (q (q (q (w 0x25360a781530d7a 0x106c09b81210db2 0x210438c83290cba 0x16438b855f0e1e) (w 0x21060a984168cbb 0x159a4c4c3df0656 0x87c412827d04b6 0x1c2406387e5020a)) (q (w 0x19124c7c1dd03da 0x264449a8337052e 0x155c2928915083a 0x24524cec717059e) (w 0x152e2a58983083a 0x4d44af82fd0981 0x1f042d089610cae 0xe8c35e80c30fc6))) (q (q (w 0x71c133870b01f6 0x14942a5828104fa 0x48436c82cf080e 0x267438b87190922) (w 0x2b42af82930e1e 0x152e277865d00b2 0x13e24afc23504f9 0xedc0ee899d866e)) (q (w 0x1c2c28e80fb048e 0x21144af825b04ce 0x267e1d381050bba 0x1cc32787df0265) (w 0x1a840618477027e 0x76c35e848f083a 0x241c1d184cd1306 0x101c292899f08ba)))) (q (q (q (w 0x1c3c09086d9059e 0xca414985570cba 0x2b42a584ef0abe 0x112a090c0590e2e) (w 0xa64477454b82d6 0xdcc1ba807700ea 0x147427c465d8266 0x19063208302933f)) (q (w 0x268e06a89a180e6 0x2696039831b0c81 0x1f26184832b0f91 0xd2c0fd81970f9d) (w 0xedc22b82470492 0x23a429d870b076a 0x13fc12d826901aa 0x1c34389890d0aee))) (q (q (w 0xb3c1ee82db0de6 0x41442285dd0e3a 0x48438f87c10cea 0x16438b870f0abe) (w 0x259c06b8708934f 0x107449a829711aa 0xe9c4d3848f08ee 0xa4c056852506f2)) (q (w 0x157c0828647059e 0x1c6402c87170e1e 0x269e07988e081af 0x56c0aa86bd0db2) (w 0x240426649a9826e 0xde406b84ab121a 0x1c741ee89a90836 0x1f243e086750b42))))) (q (q (q (q (w 0x48438f87e3100a 0x1c3c02c8717059e 0x77446440d78abe 0x1774323824708ee) (w 0x1b6409c88e10b6a 0x96c134826d0e16 0x106c1d186bd0f93 0x1c3c16780ad0a4a)) (q (w 0xbc424780590e2e 0x244288857501aa 0x1c7c2af83dd01ae 0x9cc2a848c98242) (w 0x14442ba88c9080e 0x1c7c1ee84ef01ae 0x157c05685250242 0x1c64248868481af))) (q (q (w 0x4fc4d241218e2e 0x157e22e892089df 0xbda342c0c310b1 0x11da17bc5b70716) (w 0x9a42bb48c98c8e 0x181e10f86069203 0x2382429c49110a5 0x25e438e49ab8fce)) (q (w 0x1c7c2c185810e32 0x25e24d6c35b07b2 0x160438c871d0732 0x4ec4d149798b06) (w 0x106c18483310d42 0x1f2435e891d02b6 0x1c5c38782cf01aa 0x1b64486848f0a4a)))) (q (q (q (w 0x15d402c893f04da 0x25e438f88db135a 0x236e05680d7052a 0x1c642c0855f0e39) (w 0xbd440783590e3e 0x236c47d80ad00b2 0x24cc46d455f81ae 0x56c20d490d81ae)) (q (w 0x1f2435e83a31267 0x123c288857501aa 0x14942c183590e3e 0x35c46d88fb015a) (w 0x1c5c38782cf0abe 0xd66486871d00b2 0x1af4061813f0cb9 0x1a8420d83790746))) (q (q (w 0x1f7c40981db1352 0x107423b864f0c92 0x241c2668983091e 0x1c741ac871908ba) (w 0x1c4c38782cf121a 0x149402c87170de6 0x236c47d82db015a 0x9fa02cc55f01ae)) (q (w 0xd660e380d784b6 0xecc1da834311c5 0x139e27383b08abf 0x1c3c167833f09e6) (w 0x123c2b044f38e2e 0x197640483b28c93 0x30c1d9861306e5 0x19f2309c33f0716))))))) (q (q (q (q (q (q (w 0x1b641dc87c981e6 0x1c6c14a83db067e 0x265c38b480980b2 0x1074247849111f7) (w 0x24362478996920f 0x1a0c26e8561083a 0xecc31085d510e2 0x206e063881a92f3)) (q (w 0x1f224d6c21f04f9 0x232430149af867e 0x107c2488453059e 0x180e38789970e2e) (w 0xeca464c5210afd 0x3cc47089b191ca 0x26ce09b815b0d7a 0x97c07a865d0ac9))) (q (q (w 0x16ec26d83b28cbb 0x23413f44db8aca 0x1382046c267023e 0x2064330811f83ba) (w 0x3ec38585bb820a 0x1c6c280833f12f2 0x12c44cb481980b2 0x18d24dbc42b136b)) (q (w 0x108449a8637052e 0x19844b084dd083a 0x26dc21b81050fc6 0x1c7c2808819078e) (w 0x11c438e870d0e26 0x18d602c871b067e 0x19f240cc0f31355 0xd9408e49b7867e)))) (q (q (q (w 0x35407985750db2 0x123c454436581de 0x26e6134857704fe 0xbfc471838706e1) (w 0x24f409880cb01a2 0xedc3f189610b42 0x13024ddc105108a 0x123c11588bf917e)) (q (w 0x6540f1848b0e12 0x26e43858249048e 0x8ae08581390d7a 0x17bc1c3829906e1) (w 0x8ac16583d70c52 0x25841db82c91376 0x1f8c32b85dd108a 0xd944db87c1020a))) (q (q (w 0x1c34389841b0612 0xcfc1a383ed0de6 0x2054096422b8aae 0x1b6407989ba87af) (w 0x8ac09b862982aa 0x1bcc38986350e1e 0x1c744048295068e 0x16438d833f0e32)) (q (w 0x18d624784868457 0x1c524dac41d1369 0x107c14b89b9926a 0xcfc16786990c8a) (w 0xd1c20d83090e1e 0x1c5c38d8809052a 0x8ae1158059085a 0x4dc387833f0c51))))) (q (q (q (q (w 0xd1c37987130456 0x16438d871d052a 0xbde06182f68457 0x56c35e833f1352) (w 0x26f602c871b0c53 0x2024115857d082a 0x123c25e422b8e3a 0x7400449bf8ae2)) (q (w 0xc0c01c83b69383 0x27164b083729387 0xde44e3c0c30fc6 0xe6c4e5c6bd1393) (w 0x16438d8295067e 0x89440d422b8456 0x273606183729037 0x23ea4e7c29911c5))) (q (q (w 0x25bc247841d08e6 0x1984402856309ba 0x1f0408287e30d06 0x1372239c5010e1e) (w 0x4ec4dd48fb89fe 0x1c4c1b2826d0db2 0xcfc14a83470de6 0x11cc38f49d18e1e)) (q (w 0xcc4350825b13a2 0x1c6c404841b067e 0x4fc498447380b2 0x257a4e8c38b0186) (w 0x1cc4e886bd08e6 0xcc4350833f0e1e 0x16438d88090836 0x14ea115c22b0e3a)))) (q (q (q (w 0x2722239c4dd0cbe 0x1af402c871b067e 0x8ae14a822b0736 0x15fa32fc4a5132d) (w 0x17c432949c98a52 0x4ca0dcc1b9093e 0x224c30b449f80e6 0xa7c20f837108ee)) (q (w 0x8aa4e9c33f059e 0x209a115c71d137a 0x1af2413c29f00e6 0xa7c4dc49bd938e) (w 0x1f9c33b49b9852e 0x16e43fe896e938f 0x1cc4e849d58cee 0x20144b749d78d7a))) (q (q (w 0x2754350496f8fc6 0x4fc47049d58662 0x19da4edc6a113b3 0x1a8436c89dd81e2) (w 0x277e09b815d02aa 0x26e232ec3cb0cb9 0x126c3e749e1883a 0x71c26149e3893a)) (q (w 0x150410f85330502 0x19d429d86570cea 0x279e31f84dc93cb 0x265c406841d10e2) (w 0x132c14049e990de 0x27a64f482370aa6 0x106a3ffc29f0ffd 0x16438d833f13d2)))))) (q (q (q (q (q (w 0xe6440484150afa 0x27a62ab82950456 0x113c4f5c48f1291 0x22342a685710e32) (w 0xc244f4871f0a2e 0x202420a857d0836 0x27a614a822b0732 0x1c7c4f6c4910979)) (q (w 0xedc2228365089e 0x189438c82970e2a 0x25bc322841f0cae 0xb3c34c87c10fc6) (w 0xcfc4f48717085a 0x106c2be83090e1e 0xd1c02c871b082a 0xa5411583991012))) (q (q (w 0x202628b88ba8457 0x25be2bd87df1351 0x55436c83cb1365 0x8ae4b7822a9367) (w 0x136e1e580f509b5 0x1a0c2b2825b12bd 0x184c1d986bd0baa 0x1b6438f80f30a02)) (q (w 0x8ac1dc83df101e 0x175602c871b067e 0x184e07983cb0765 0x25f627f850112f9) (w 0x201426e89e10609 0x25f440687e310e2 0xcac17886a100e6 0xcfc2ea841b0612)))) (q (q (q (w 0x1c6c38e870f0456 0x1a4c35045d580b2 0x4dc2bd815d0fbe 0x1a82349c1550db2) (w 0x25f60a9814f13ae 0x187e36c83cb0c3d 0x26ec42283c50765 0x25f436c80f3020a)) (q (w 0x1bcc389833f1377 0x1c6c38e870f13af 0x17562ea813700b2 0x17542be86931195) (w 0x9522eac70f0456 0x1332349c0ef03ba 0x1ebc29d89e1889e 0xffc2bf49e98c42))) (q (q (w 0x1a0419f847293df 0x20343d7887106f2 0x105c02c871b0456 0x16438d89ef0a02) (w 0x21c43d784728d03 0x14ea4f7c951101a 0x129c266844f0faa 0x11cc38a49f18a02)) (q (w 0x191443887af053e 0x27c438b82cf101a 0x1a04202833f13de 0x14041bc870f0456) (w 0x11ce38e80590e36 0x21c41b9820709c1 0x203447587091026 0x1a0628089510a52))))) (q (q (q (q (w 0xb3c4f4c9e90761 0x105c38b83b905ea 0xcfc340832913e2 0x16438d85010456) (w 0x11cc1bc857d0e3a 0x26e41b844738e1e 0x12a4216880d1026 0x15c2340c22b00b2)) (q (w 0xcfc34049b98a32 0xa4c4dc80590e36 0x1a0611583dd00b2 0x1a042be881f082d) (w 0x164239871f07ba 0xde4387822b0526 0xac25644738baa 0x1f2c14a85151326))) (q (q (w 0x1a0638c83170e36 0xc0c150803b11dd 0xb3c34c847d0f3e 0x191c18b86f30e26) (w 0x1a663f18805020a 0x1a6438b842701b1 0xeec2f886370846 0x1fec29d83f508ae)) (q (w 0x1c4c40687e30f5e 0xc5c38d871d0e1a 0x1c744a884370e1e 0x1c3c34082db0e32) (w 0x15d413686d88d03 0xfd440fc3b90782 0x1c6418b87e30ff6 0x27ce175848693df)))) (q (q (q (w 0x1c3c34084ff13dd 0xee41e086108d03 0x13324f7c4ab0c23 0x12ac4f783f50612) (w 0x11624f7c7e30ff6 0x13d43218429086e 0xad418583370b4e 0x145440f83f50762)) (q (w 0x113c4f78295068e 0x1ebc42287fb0a76 0xb3c40681050fc6 0x1c3c38687130e2e) (w 0x122240fc4b30e36 0x15dc27581ef0352 0x27a20d4c3b91326 0x11524f4c2c905d2))) (q (q (w 0x13ac38a88b10612 0xac38e841d084e 0x6a44f44455805a 0x11544cb848705ae) (w 0x207c015802d066e 0x6a638d870f0e3a 0x91c1b880fd12f5 0xd5c27a81dd066e)) (q (w 0x11dc14a819b083a 0x12ac385825b08f6 0x264c46e8575091e 0x1c4c1dc83bd06a2) (w 0xb3c27f86f30e1a 0x11dc0d984a281fb 0x107432882d788fa 0xc4418584f50bde)))))))) (q (q (q (q (q (q (w 0xec41fa83370672 0x211432387fb01fa 0x4143f185a31026 0x1c4c167857b101a) (w 0x13fc259871f0e1a 0x22344f9899681fb 0x3f438b802b08aa 0x1c7c38781a909fe)) (q (w 0x6a638f86810e36 0x7be1dc81ef0aed 0x149c29286310e11 0x6a6387871b0352) (w 0xedc01f80990b31 0x166222ac2cf08f6 0x138c04d88e31386 0x180424784550842))) (q (q (w 0x17c42fb86d90c6e 0xee41de83bb0782 0xfd414f82990542 0x20143fd837106e6) (w 0x204c43888450c8e 0xc5c40681050fc6 0x1bcc38687130e32 0x17da318c33f0e1e)) (q (w 0xa6415083bd08aa 0x191c1b883730762 0x20340828813108a 0xa5438b8347059e) (w 0x1c4c24784ab094a 0xcfc30886f30e1a 0xfd2308c7110e1e 0x1fec1b883b105f2)))) (q (q (q (w 0x4143f18813108a 0x18c43088681901a 0x18463878711067e 0x1f2a318c07710f5) (w 0x116429d481f862e 0x20343d7841f09b2 0x17bc321865105ae 0xb3c339833d0b4e)) (q (w 0x1c7a16bc1050c8e 0x107c23b44598c22 0x123c2528717059e 0x184625288b08bdf) (w 0x6a246ec33f0d01 0xa520d4c71108b2 0xec21f1c3e307ca 0xb241d843e5866e))) (q (q (w 0x109c19b8459890e 0x21ac0d44993805a 0x76426841a98e22 0xfd418483190d42) (w 0x234a0ecc7e30ff6 0x270e4dc88d386b6 0xeda121c243076d 0xc2c16b49e981f6)) (q (w 0x108216bc3f50622 0x80426f853d08a2 0x17c431b816903fa 0x15842b2849d0936) (w 0x1ebc4128391071a 0x2034082881f10e2 0x12442b049ef8a02 0x20941df850113de))))) (q (q (q (q (w 0xcfc26e49ef820a 0x27bc1f681a893e7 0x1c4c38686f30e3a 0x1b640a686bc93eb) (w 0xfec1fe83c1072a 0xe0c40f49f7826e 0x9b413f49f98e3a 0x26e424784c1038e)) (q (w 0xa44489859f09ae 0x1f8c3fd89f713ea 0xf0436c83b9062e 0x1c744f7871f13f2) (w 0x27be389870d0de6 0x76638f84a503b1 0x14ec2b0844f1141 0x20343d781d90a02))) (q (q (w 0xfd41848105104a 0x5a20ecc7e30ff6 0x15842b282010932 0xcf428088eb0be2) (w 0x76438b867305ae 0x21ac1fa83110616 0x1f8c08287fb104a 0x1c74379870d0e26)) (q (w 0x26e20ecc9ef0e32 0x115438b42d78522 0x1bcc386848f094a 0x115416b81a888ab) (w 0xdc415082990bee 0x1894323833f06e6 0x1c4c3f1810512c2 0xee426b83ed0e1a)))) (q (q (q (w 0xefc38f83bb077a 0x21ac4f7871903b2 0x76614789968353 0xb5e26882c1099d) (w 0x76621381d91325 0x264222ac1db09a5 0xc1a24cc525084e 0x238c2c783b50072)) (q (w 0x10941ba84430026 0xc2c2f888290c6e 0x211440287fb07ea 0x4143f18813115e) (w 0x1a0419c8341101a 0x27be38a8993853e 0xac14882ad0932 0x1c343898471094a))) (q (q (w 0x1c640d4871b0de6 0x21ac340833713f2 0xdd4006830693eb 0xc2c47789f78542) (w 0x11ec1fa803f0622 0x191c40287fb076a 0x4143f18813108a 0x27d438b82cf101a)) (q (w 0x1a043798713091e 0x109c38a49f590d6 0xa3c15689971326 0x1c343898471005a) (w 0x1a0419b871b0de6 0x11f414f84229327 0xe401f89f9860e 0x20a431b89f70b1e)))))) (q (q (q (q (q (w 0xfd4188830b0be2 0x191c40287fb076a 0x4143f18813108a 0x264c38b82cf101a) (w 0x1a041a0833913ea 0x6a4379870d0e26 0x1ecc38b499390d6 0x27ee213848693eb)) (q (w 0x14ec2a082030a19 0xdc41d4879e8a1b 0x108c34c89f48f3f 0x18dc38d87150a4a) (w 0xa7c38687130be2 0xa34336850d089e 0x20143cf82970532 0x20343f188130f5e))) (q (q (w 0xefc1de870d0e26 0x3f406c428d8776 0x108c31b85f1055a 0x1c5c1678477083a) (w 0x1c34389848f094a 0xefc38f83bb077a 0x1c6438a871b0a4a 0x6a44c9886b051a)) (q (w 0x191c40687af0e3a 0x1b641dc8601020a 0x264c1df871f0782 0x129423d871681b3) (w 0x96c3e140fd891e 0xec07e857703de 0xc04183831111de 0xdc41d483ab13ee)))) (q (q (q (w 0x168c4098647100a 0x15ec40681050fc6 0xa3438c80d9053e 0xee438e86f30e26) (w 0x264c1df871f077a 0xc0206cc86b0352 0x166207ec2e105be 0xc14180803d001a)) (q (w 0x19ac227850c8353 0x108c29285b1088a 0xa3620e87150e36 0x1eca300c2ff0269) (w 0x19ae292802b08be 0x85a336c15104fd 0x77410387090a52 0x81e10f80bd09c2))) (q (q (w 0xa0234cc6370841 0x21ae0a887c383b6 0x12f426182e5036d 0xb962e18650836f) (w 0xb2103c20706e5 0x12c22e1c4990522 0x19464fd802b051e 0x264e22682bd088d)) (q (w 0x9524fac26904ad 0x12224fec4f90ada 0x278421e49ff89ca 0x280603a887a93c3) (w 0x109c4fd82eb132d 0x28160fb82589407 0x1fca2d9c5b3025d 0x95a503c2bf0586))))) (q (q (q (q (w 0x27c2080c1a70202 0x1c7419485d506f2 0x69e06c87110456 0x26f24f8c8c7082d) (w 0xdda4dec3790742 0x794471829f01a2 0x137427083b70842 0x4144098871108a)) (q (w 0xf0c2f88637101a 0xab407d8979078e 0x1c343898473051e 0x1b644be84710de6) (w 0xcfc38f85010cba 0x1c6c38e80d90e22 0x197616789e883cb 0x1c5c0828845067e))) (q (q (w 0x12ba0f2c71b03ca 0x27a620989798586 0x1c2a454c8a904fd 0x277c38841e583ca) (w 0x277c4f84a0981b2 0x282e14880d90e22 0x1692345c68b0e29 0x104c16184cd091e)) (q (w 0x16414888c713e2 0xaec4be84188b4b 0x170c22f87b3066e 0xa44463871d0a4a) (w 0x236435e4a0d80b2 0x10641bc83a106ea 0x20343ef88130caa 0x283438a829f0af6)))) (w 0x1c2c38f85a507d2 0x16414888c7051e 0x16960f280d90e22 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(11,127242025229758921382625287),(18,9076843046387410600135),(21,1094505017351143598),(22,1094503916161794222),(24,116561923940489),(34,128451098641342737766514699),(37,6494024117452704669832),(38,78623671582742),(43,2809984),(44,133605763907758),(70,66498631660088516987273361),(72,1139547611231781084),(83,1121530463808970968),(84,576514084792041504),(86,1094501168389357742),(106,139100905914395),(107,11812470845),(108,1116988373690228815),(111,136905574047960),(126,1504253408134668358),(128,1058449279075721355),(130,3408000),(131,2810167),(132,1121531562649469128),(139,121508719681685),(143,1666430276203339858),(144,72544183036800958848532540),(180,1819509228529090594),(183,161631833481222),(187,1121531561642492064),(189,16309346526),(206,1342104577746755594),(207,1342130966025822218),(211,5030634339836321202117079827636303),(212,8296332496021207130562548075782162),(219,4103511361706824287961998168311513385435463746),(220,2271899778577775247328590166507581),(236,104581049577263966633443420),(242,76171477310755574027124815),(243,11289668611578937106450),(244,11289920815357093109778),(245,9076640358562769608851),(247,9335115453625107488861),(259,7505338374159875329131784339865657),(268,74355727109855221684289590),(270,135252212596886),(277,1013422079767593088),(288,109411771653769707727052827),(289,7505387926515887301920928452657211),(326,511817581771443346883382523505098613260372),(339,12027736546106405347334),(362,12175328513094859710474),(363,132506990485680),(370,2990441),(371,129661279064764051601571852),(379,157788039430169),(427,1108019114164265138),(428,10737918001),(433,6419827264106168238094),(434,9335043410324721238043),(491,1544752266119135246),(497,139103053611165),(498,190229672329290),(528,194620672491619),(529,194621209362531),(530,194621209395299),(553,1504261106326700111),(554,132506722107537),(556,12766209877726852776018),(557,7302553858654636807934968194465862),(567,135252212596902),(569,9150598480438936993920),(575,70374650331158),(588,76171477315286115515269330),(591,1288072926284922897),(592,68725986951200),(593,13429788193594314162220),(599,9298244509318241714380),(621,7708172398800220013494624909221917),(627,184174372339786),(631,4169319985712596197393),(633,8634017574483420569692),(645,13724918087124272185396),(646,7627107077052457967525339046019156),(647,13724936103172250435636),(677,1108013067185733671),(687,57491443542417847695524429080333336582),(701,3539072),(710,14905550244087023403104),(711,14351864145614343323654),(712,34758831188952051322503190),(713,14647012050793696149510),(714,1769969632628015138),(715,14942159955973048975366),(716,15089733908562725388294),(717,1842027226665943074),(718,3449143),(719,3481969),(720,3514655),(721,3547451),(722,5111781311226158096848492090622031),(723,14499591248083033849922),(724,3416349),(727,3481873),(728,3187043),(729,38689205310393581574504470),(733,56522004996480516376723538),(734,557139516568277080806150250575),(735,247607957051759257103510880262),(736,3187015),(737,76171477315286115515252910),(738,16309272759),(739,19949268447660420387389446),(740,3350823),(742,3350827),(744,11326598117525976858630),(746,9150598489236774961280),(748,3547447),(750,3416379),(754,157233854021658),(755,3350845),(756,130307833077937),(757,1067476821644869837),(758,70374650429510),(759,896345061893104036627186769999),(760,14942313105852063088706),(761,270248416054059033),(762,136905372827856),(763,15052993570294320398402),(764,68725987016736),(765,3187019),(767,1544791853705740358),(768,10551893435768876777494),(769,4787208277021188042232727465680976),(770,123706736386064),(771,11811659833),(772,11812470937),(776,139104396075216),(777,190223900885021),(778,116560246309013),(780,1094498968359362743),(782,2842939),(783,68008497545425852304080975),(785,188571747696666),(786,3514715),(788,1013405584475496563),(789,247613095872062435605732253702),(791,576493741612089370),(792,16617053865335653605904364093481017354),(793,14942407690241203339330),(794,129207784521837),(797,12215238679),(798,13872496542763753201752),(799,136905708208245),(800,2951834876848168452110),(802,576505837582368838),(803,3416427),(804,14020592919508079771740),(805,557139516568277056614746939420),(808,76171292834334579537559726),(810,10552551015746339315771),(812,9076748444953826705555),(813,188022394601527),(814,1558304300445851707),(815,1139543212648317132),(816,3416435),(817,35063092006408789468790858),(821,73451135939714570174120110),(822,103365905457297),(825,576519582350196815),(827,1288072926284955665),(828,1085489020191482032),(829,11678187543),(830,70374918864922),(831,9076897096180008911059),(832,4722803382616941281359),(834,396355252263264270),(835,139104395854029),(836,128654538793115),(837,72544035462848368903733327),(838,1013431976244936864),(839,2951834874649145196561),(840,1121529912375050407),(841,103366642786331),(842,576517383058481174),(843,6936818042712114741386),(844,222108463186019),(854,8855473062466563088465),(975,846851936346538990522499457094),(976,196819561537571),(977,119311240405196),(978,1139544312227045589),(979,3383583),(980,9150621011627119288416),(981,157234122457110),(982,7708172360418669928653819766079570),(983,3449209),(984,123157785346075),(985,9076892588182737838278),(986,1035923579927928937),(987,12655042948649544515616),(988,316949224343182215555062366240),(989,12987016787981636993041),(990,126456320278555),(991,2892063),(992,3383424),(993,132503500488849),(994,1108019114164330709),(995,576527279736946744),(996,70374918864925),(997,576514084792107088),(998,576514084523606048),(999,247613398103517356856889933858),(1000,3481959),(1001,1914086473058533414),(1002,3088512),(1003,4722911482203815600216),(1004,119311240405195),(1005,16712098014),(1006,576522881690370096),(1007,3547423),(1008,1058448728514674830),(1009,3506304),(1010,576491542320398358),(1011,2351232),(1012,157234122645536),(1013,157234122457102),(1014,576527279267119136),(1015,1094477525801844870),(1016,1288082823433101326),(1017,1139543212648366288),(1018,2028478670243140771177216585777168),(1019,103914385932346),(1020,1139513522008596634),(1021,3514721),(1022,3481935),(1023,576517382521610254),(1024,16174743712),(1025,8892344075504450085024),(1026,3514703),(1027,2580767),(1028,1139547611432943829),(1029,1135009373028090012),(1030,3440768),(1031,139103322218696),(1032,1292563883072208918),(1033,3449175),(1034,2810143),(1035,396355252263272470),(1036,70370891898905),(1037,38690090862199912092065817),(1038,2066283061724913549334),(1039,4722875442960026763343),(1040,1292563332980850710),(1041,1117015865104736310),(1042,3416445),(1043,31133086837835638623092753),(1044,14315123807345938333762),(1045,846779546028261515),(1046,1139547611231617208),(1047,136904701657304),(1048,139100771729562),(1049,1058448728581857446),(1050,1062978718233223343),(1051,132503769120943),(1052,1418664672638681126),(1053,18136064257745605194104854),(1054,9335174032860487893170),(1055,1094504467595583658),(1056,8302034753246813462673),(1057,68010231755555856700014646),(1058,3416411),(1059,2744607),(1060,1292577078822617102),(1061,136354475286653),(1062,136355549806721),(1063,1108018014988058799),(1064,1117015865105063990),(1065,4722929494952654798896),(1066,1612413468148555846),(1067,1135039057694302232),(1068,396355252263239694),(1069,13208413754460270542886),(1070,123155772080155),(1071,1117019166458519654),(1072,842269899086741643),(1073,11745411214),(1074,12282355854),(1075,70370891841550),(1076,132505715417264),(1077,132503500464273),(1078,1135030261869445213),(1079,138554573168849),(1080,3449203),(1081,3039547),(1082,1135039612953886896),(1083,1135039612953501872),(1084,111225898316026438285582416),(1085,2028448957264014187361744988487686),(1086,8633913992245169733770),(1087,1135039609732268188),(1088,114852675792889122835365948),(1089,262466865186225991416331452422),(1090,129207784136843),(1091,129207784038539),(1092,1058448728581857422),(1093,139102985822269),(1094,1139544862318485724),(1095,16712130787),(1096,16577749175),(1097,3481963),(1098,11745443982),(1099,11585073225236054728730),(1100,12617965744),(1101,720655664502898824),(1102,576504185160409105),(1103,1950091627960090666),(1104,132506722107501),(1105,1134973634403524686),(1106,13873000952519625211960),(1107,139104597278907),(1108,111228112100963915572019280),(1109,114852675792884724251983932),(1110,111225898334040836727767088),(1111,3449191),(1112,16175169744),(1113,134704738697416),(1114,136904298930380),(1115,76171514222288910174322900),(1116,13872528070710124806169),(1117,136905708437720),(1118,1914089222441615402),(1119,111227964527011325895606352),(1120,2028404386284037923462672724082694),(1121,995412079573180603),(1122,1540256),(1123,132506252378321),(1124,16711999710),(1125,1013431976446238880),(1126,9150598492535645274264),(1127,1094477526070542490),(1128,1013431976714641568),(1129,139104060383445),(1130,14564253830),(1131,106390195001530327132012561),(1133,1094498418201002158),(1134,4722884450159281504335),(1135,38689205310397979621015574),(1136,157232310468633),(1137,247613398214211335395356065798),(1138,2842911),(1139,1013431976714674321),(1140,576527280542253112),(1141,4722929499351238246456),(1142,576514084792107040),(1143,30226207992195121533763590),(1144,190767415115790),(1145,68725986967626),(1146,1562792503554555921),(1147,1108012515953549478),(1148,1292566082363932698),(1149,1666466560019808338),(1150,2066283061724913516558),(1151,138554371817693),(1152,139104060407995),(1153,16175169768),(1154,13356005721448725102666),(1155,7527055277135720456291),(1156,103366442328217),(1157,12765561274708250542095),(1158,129207784538221),(1159,157233854021661),(1160,3121280),(1161,3473536),(1162,72544183036800958848581706),(1163,576527276448301081),(1164,6420115526371311353881),(1165,1121530463204991160),(1166,123709622419609),(1167,1558304301116940317),(1168,9298244509318241820880),(1169,38689205292379183065022478),(1170,1288061931168702486),(1171,53331011780633),(1172,702645114417455128),(1173,1558314197057093658),(1174,806214710164119577),(1175,1540326740273594438),(1176,396361849333006350),(1177,1013430876934635673),(1178,135255434215622),(1179,576529479565672508),(1180,2744448),(1181,576504187979350030),(1182,70370891874326),(1183,76473561182725834091962572),(1184,13208413754460270772294),(1185,1067482315981070457),(1186,576504185160384529),(1187,396355253806825498),(1188,576522881959002192),(1189,576529479565672540),(1190,68008497545426402261196832),(1191,4722929486155286315037),(1192,72544035462848368903880792),(1193,70372703862806),(1194,106390194929467784688115744),(1195,12349341841),(1196,10738671761),(1197,132506722107559),(1198,11678220315),(1199,12617777305),(1200,3514711),(1201,12550643865),(1202,139100570230937),(1203,70374650331191),(1204,1288072925882269703),(1205,157235464585223),(1206,123623216890462264228954122),(1207,123706736386176),(1208,190221686227003),(1209,8302034751047790174353),(1210,112163810771143),(1211,1504317179809054790),(1212,76171219020326789786992841),(1213,2028448958170856148560897942634506),(1214,68008497545426401791459407),(1215,576493191252230170),(1216,170428060852274),(1217,1108013067185963208),(1218,15637807264),(1219,123707676098713),(1220,1013431975707648145),(1221,172627352576042),(1222,1558314197728223261),(1223,40379093625797830742676425441077329945),(1224,76171477328801312108347602),(1225,1108012517094400166),(1226,1013432526269022392),(1227,129758144512204),(1228,102816283861146),(1229,132506990682324),(1230,1108019665060642899),(1231,76171477328801311168807090),(1232,2951834876848168452113),(1233,626454788043206479384250941457),(1234,4169319985712998858769),(1235,157232310493209),(1236,157245263691937),(1237,70370891874329),(1238,12617777209),(1239,70376462450717),(1240,157786093273114),(1241,1013405584475529298),(1242,1135039063264952419),(1243,70376462450714),(1244,9335169527061367455956),(1245,37388066919377177056755927928944214048),(1246,8302012224801034207314),(1247,911200342475132477885666623568),(1248,91819019985034),(1249,9335169527061367455961),(1250,235851150409750),(1251,576504185160417297),(1252,15503966391),(1253,977376786852610130),(1254,188022394601497),(1255,247613398214211334845600251910),(1256,544980636566429710),(1257,4243237584543737905231),(1258,596755108724429307973885755418),(1259,557125611892002479088656310304),(1260,157231907807249),(1261,1288125160603467801),(1262,10551893426970166534161),(1263,10552551015746338676795),(1264,108207753249116707321823302),(1265,2535581007852255610590876081225762),(1266,1020110954126849412237810663504),(1267,111834825900906169324290130),(1268,5111763977949618982336262236111049),(1269,1067423488015138896),(1270,111225898334040836727963728),(1271,21011026375707517126034746737002830988590625341474),(1272,8892344075504718610592),(1273,203417436708962),(1274,139100771664026),(1275,12619077197076688879623),(1276,7343108839019231020102471215562766),(1277,1094504467595583690),(1278,626472017782421749594963984538),(1279,9113795087927726661802),(1280,16617053865335653605904364093481017350),(1281,1094504467595583709),(1282,8929066404872709161106),(1283,1139543212648243401),(1284,86447346471221400368177211),(1285,47524931483646650506590857367321698363),(1286,343045836853397595382348400175265942315087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c22f895b1325 0xde41d0892e91b3 0x1c444ef841a925f 0x25ac477495b81b2) (w 0xed41d982cb05a2 0x24bc4ad83b912d7 0x4143ef8813108a 0x1c5414f857b101a)) (q (w 0x16942be80fb11b2 0xab438586f30e26 0x79402c8291118e 0x10622d2c0d90e22) (w 0x282c1f4865512f2 0xa44463828f0e16 0x36438881e500b2 0x19562d2857b0fbe))) (q (q (w 0xedc4adc3371321 0x12bc22f80fb0852 0x41442286550afa 0x231c2d28717059e) (w 0x164148828f0e16 0x169606c871103ca 0x19442e182c907c9 0xf944da868a87cb)) (q (w 0x79402c828f0e3a 0x41442280d90e22 0x9041da46558b4a 0x1c5c09082cf0922) (w 0x2114385871f0caa 0x169438c81050c8e 0xb6400383448483 0x109434586510b86)))) (q (q (q (w 0xa3c26b871d08e2 0x17c431b85a50522 0xf1c38687130786 0x164156871f0482) (w 0x170e06c871103ca 0xedc328c41d12b5 0x1c5c07d82cf120a 0xee4468857d0b86)) (q (w 0x21143238a090482 0x1c642bd81050fbe 0x79402c82910b4a 0x1c7c06c87110e16) (w 0x69e0d3871a83cb 0x27c4209815b074d 0x90611583290526 0xee42d2c33f0ce5))) (q (q (w 0x1c440d387170482 0x27c20d3c71b01b2 0x1c44148871d0c52 0xee42dd424181b2) (w 0x140419f82410b87 0x7940d3871d0e36 0x30c24f41a78e3e 0x11cc20385d48483)) (q (w 0x1c744be861e8bab 0x187e19f80d90e22 0x106a32ac0d111c5 0xcb44de861f0b86) (w 0x14040d3833f0baa 0x79438f871d0e36 0x11fa0d3c0d90e22 0xdc22e1c29f018e))))) (q (q (q (q (w 0xb0c490495b853e 0x1af42e187149243 0xfa41bc83a1141a 0xa4414789f10832) (w 0x17143848059065a 0x25e606c8711034e 0x31c33586950e29 0xaec16186bd099a)) (q (w 0x16419683790742 0x1cc06388668cd7 0x54c0a786a10d7a 0x4dc335841307d2) (w 0xa3c2e2870912f2 0x69c02c832d0522 0x27a2335c0d90e22 0x1c4402c832d051e))) (q (q (w 0x227435e497981b2 0x106409b894c913b 0x19ac4bc83e91242 0x1641968291051e) (w 0x19ae06c8711034e 0x1c2419b81ed133d 0x24862be896706e2 0xddc1d880f70ca9)) (q (w 0x1924266494d8766 0x107421e844f0a62 0xdf44a683371322 0x26a420d83b91242) (w 0x22bc4228825125e 0x203408287df1026 0x1c4c38a829f0af6 0x79438f871d0de6)))) (q (q (q (w 0x16419682ad0522 0x1c44335857d034e 0x2364257464981b2 0x19ac2be864908be) (w 0x69c02c828f065a 0x11ca0d3c0d90e22 0x1c7c06c87110c3e 0x18a438e44738e36)) (q (w 0x23aa30fc0d90e22 0x204c1bc8951040e 0x81e280880d10e2 0x187c46883b90f59) (w 0x11cc19f84e103ba 0x21c40f280d90e22 0x4144128845101a 0x1c7438f871b0a02))) (q (q (w 0x1af40ae891888e7 0x4dc06c87110742 0x1a840ad889c8c3f 0x4dc30f8413065e) (w 0x1c44239805911a2 0x1a2412a461f81b2 0x124412d898f04a6 0x192638c87170242)) (q (w 0x484248825b1151 0x244c2cf87190e2e 0x19ae29287b28243 0x114432486898e2a) (w 0xaec16185410d7a 0x1ebc38c83790742 0x1ed2324c059101a 0x21bc09084c303b2)))))) (q (q (q (q (q (w 0x87c32484190612 0x99c13f827d038e 0x21140f2871f0e3a 0x1c64489859f020a) (w 0x187c1f483b9034e 0x11cc02c828f0522 0xfa40aa80d90e22 0x164148828f0c3e)) (q (w 0x48606c871108e6 0x11ce284850713c5 0xb3c33986511209 0x16ea30fc1050c8e) (w 0x1c522ddc501067e 0xae443784450c06 0x107420d83090582 0x140419f84dd040e))) (q (q (w 0x203443887190e3e 0x238c4824207851e 0xce41a08717083a 0x1c541b987b3088a) (w 0x1af414f82a10186 0xe8415d82c3125e 0xab4379871306f2 0xa7c34487168c07)) (q (w 0x1cc1818305059e 0xcbc16082b90d42 0x180c20d86498612 0x1c7c38e82070e36) (w 0x414323880d1026 0x69c38c87e3100a 0x1c4409085d50afa 0x243425f420781b2)))) (q (q (q (w 0x1c543458451083a 0x71c30f871707ca 0x230c2dd827f0e36 0x1c7c38e82070772) (w 0x167c082884503ca 0x15f40d387191226 0x4842ea8291051e 0x1f7c4d480d90e22)) (q (w 0x48606c87110af6 0x9f4075811701d9 0x69e24d84bc822f 0x117c25741e5861a) (w 0xa4c4dc4207851e 0x234420b822b05e2 0xf844d786d887cb 0x1c4409083e50772))) (q (q (w 0x1c421f2c71b01b2 0x1c7438d80d913ae 0x10aa1f2c3e5026e 0x12943f9899708be) (w 0x1c541618444895f 0xee414b829f0836 0x10b416786730c8a 0x15f419684af0e2e)) (q (w 0xcfc09085d5051e 0x1c6c06c871107ca 0xa040c188f68b77 0x130422881c70e2a) (w 0xdca301c309097a 0x187e1bc83a10cf6 0x26e420d848f0c05 0xeca301c2910e3a))))) (q (q (q (q (w 0x180c1dc83e112ba 0x2584312859f0c3e 0x16ec38c87e31226 0xcfc09085d50afa) (w 0x1c6c06c871107ca 0xf9409b89ba87cb 0x1bcc389871b067e 0xf9606c87110e3a)) (q (w 0x89406285c902dd 0x150422083750c72 0x1a2c228829f084a 0x1c74238866b0e2a) (w 0x22bc40983e509ae 0x31638c880d0f5e 0x5be29381ed0429 0x113c38a82a110a9))) (q (q (w 0x1fcc0ec88e3090e 0xce41a082c9094a 0x247c1d983b50e2e 0xee41f086d901e6) (w 0xcb415686f30e26 0xa3423b45bb80b2 0xce414f848f059e 0x187c49784cd0e2e)) (q (w 0xde415d82c3140e 0x211432385bb0836 0x41440988af0f5e 0x135c2ab871d101a) (w 0x1c441f28059065a 0x1622ddc12101b2 0x1d409a45c98c92 0x11dc24988ef01f2)))) (q (q (q (w 0x31414688e30e2e 0xd041b7829f0542 0x187c49786bd0672 0xde41d082bb0586) (w 0x155c38e86f30e26 0x16415684d70242 0x20343d7881307ca 0x1f8c2d081050c8e)) (q (w 0x36438885bb0e32 0x1b64079896a818b 0x31420d83b907c2 0x21143fe85a10b92) (w 0x1c4c08289130fc6 0x16415681210de6 0x31606c871107ca 0x3ac07680a30175))) (q (q (w 0x3a430a89fc8147 0x140118103068a 0xbc16382ab0006 0x25bc06240238522) (w 0xc0a05dc0d90e22 0xbd425840c5908e 0xaec4c140d9890e 0xe7414a40e9888a)) (q (w 0x8e414040ed874a 0x48603a86308207 0xa361ad82ef0f45 0xf961488467116d) (w 0x22da2ddc4a70999 0x61c2a945d588c6 0x129422e84cf0c07 0x8ec2a946158a42))))))) (q (q (q (q (q (q (w 0x1af40db844f0c3f 0xff41a783850702 0x155c386871307f6 0x15dc25482948c63) (w 0x1af413683a5073a 0xff409e81410db2 0x2ec18b87e30ff6 0x1174481439d86f2)) (q (w 0x61c16b4649894a 0x95c05781f68ca3 0x14842ea467b84a6 0x181618d86048bab) (w 0x1a2e406887109b9 0xa843d1c0f711c5 0x2584312894d0766 0x1bcc38987e311e6))) (q (q (w 0x23741bd8381067e 0x1c4438d871f077e 0xc5c0d483768f67 0x29c47187190542) (w 0x137427184ff013e 0xcfc37984370842 0xb2c2f886370bee 0x23ea3dac70d0e26)) (q (w 0x113c31b854d0842 0x1e7c14c81b70be2 0xef41dd863107e2 0x155c238870d0e26) (w 0xc5c19f8521086e 0x1ed20dbc6150e32 0xecc1d8838106f6 0x189443881b711ba)))) (q (q (q (w 0x18b432b880512c2 0xcfc3e087e3101a 0x1c44238871b0176 0x107441741b78f66) (w 0x18fa1f8c4ff09ba 0x26c38484e10a46 0xe042fb81a9019a 0xa7c1b8837707de)) (q (w 0x1bcc3868713067e 0x2ec38883bb077a 0x21c43f18961100a 0x6dc38a871b101a) (w 0x1c6422787f2819b 0x4c18483170882 0xb2c2fb88e30352 0xddc1c0837b0132))) (q (q (w 0xa7c46e83b30762 0x1bcc3868713067e 0x1f8c3128961100a 0x33438d880d115e) (w 0x1c443d981b70e2a 0xa4c23488b6819b 0x2ec06683e50456 0xa44149822a836f)) (q (w 0xddc04d81a88c2b 0x18dc31c85f10532 0x82416885c68353 0x1104180809b0026) (w 0x6a4210829f06ee 0x12f42ad84dd09c2 0xf0c1e586d90b7a 0x1bcc38687130772))))) (q (q (q (q (w 0x106a04dc1e5067e 0xbd417884bd0c0a 0x6a63e08657091e 0xb24243841d13cd) (w 0x8ac0d4833f0762 0x21c404d86250baa 0x20144b0880d115e 0x113c3e086570fc6)) (q (w 0x6dc38c8615116e 0x11c406680bb0e3e 0xc4c47141a98e36 0x18d42b084bd0a0a) (w 0xddc22080990026 0x6a438a842b053e 0x26c1d983b10592 0x258431288af10e2))) (q (q (w 0x203432b8683100a 0x1c6422787c10fc6 0x1bcc38981b7116e 0x33430a80bb08e2) (w 0x4e38d833f0e3e 0x1f8c4b080d306ed 0x148c38a8709053e 0x1c6c19f80130a42)) (q (w 0xfc42b840138176 0x26e115880f0952 0x15320d4c41d132d 0x21c404d846307e2) (w 0x2ec0668521101a 0x4e38d833f0026 0x26e35e80c70e11 0x13840ee82090431)))) (q (q (q (w 0x5ac05e84ff0a92 0x18ea066c33f1176 0x110406681b78a46 0x8ec04d40cd889e) (w 0x3340db85530462 0x2584457887106ee 0x1c5414f87e3101a 0x2ec38d833f0026)) (q (w 0x26e46387f28027 0x33638b85a50e35 0x4c388871f077e 0x82623280ba836f) (w 0x7bc385833f0485 0x1c5420f8477091e 0x18944388647105e 0x1c6c3f1880d020a))) (q (q (w 0x4c38b82cf085a 0x6de05d81b70e22 0x3360db80130199 0x6de1dc83cb0c95) (w 0x6dc33984d90ac1 0x245432b8683097a 0x334167871b0f82 0x4c38b87190922)) (q (w 0x148445b844f08ba 0x1c7c06686150176 0x123c14f89e0836f 0x22bc32388c708ee) (w 0x107c4068105122a 0x1c6c38f81b70e2a 0x18540098717059e 0x10b441740cd819a)))))) (q (q (q (q (q (w 0x128a0dbc0bb0026 0x12d40d9845b05ca 0x11dc23e82b505c6 0x22bc3238301087a) (w 0x1f8c4068105100a 0x6dc38a841f053e 0x1c5c16780cd0aae 0x2ec29687130026)) (q (w 0x237438d40138e36 0x3361df801306f2 0xde440f83b90739 0x192438c41b78026) (w 0x33438f80bb036e 0x6de18484d2819b 0x824066842d01d1 0x1c4400980bb0a42))) (q (q (w 0x7be19f895a819b 0x1c54104c7e312c2 0x4c38d8379019a 0x86646385ba819b) (w 0x33419f83a31395 0x4e38d80130176 0x242066c42701d1 0xae231802b1406)) (q (w 0x4ba048c48f0ae5 0x7b412a422b8182 0xc44185862a8487 0xfd44fb892b060e) (w 0x2584312829f059e 0x1c5438b862d100a 0x117401687c10fc6 0x2ec37987130586)))) (q (q (q (w 0xcdc40f87190026 0xde438883bf0d02 0x33415689ee85cb 0x1c343898471005a) (w 0x4c28f84d70de6 0x1c4434083370176 0x18dc4fc439d86f2 0x23bc2f8803f0072)) (q (w 0x27dc49583110616 0x2584312864707ea 0x1f8c082862d100a 0xe7438b82cf0f82) (w 0xefc340833905ca 0x135c379870d0e26 0xb961bc87110026 0x1c7a1f8c31713d9))) (q (q (w 0x1f4421e42e585ca 0xdc427b8617083a 0xd4c1a2829f0166 0xac0168715066e) (w 0xde428f844f0586 0x25843cf402b8a22 0x1c443f1839d100a 0x33438a829f06f2)) (q (w 0x2ec28f82e50056 0x223438c40cd8026 0xac1ce80cd0772 0x4c17280bb0a22) (w 0x119411b854e8057 0x4c17285110a3e 0xcdc2f640cd8176 0x1c54214829f09ea))))) (q (q (q (q (w 0xb94288802b019a 0x2ec009851f06f2 0x158418488a08057 0xefc316868307ea) (w 0x1c5c24781d8819b 0x189418b83f1097a 0x1f043f187190cae 0x4c05d844f08ba)) (q (w 0xa0a172c711077e 0x130c1fd81c7026e 0x11621cec25b062e 0xb6016833709d6) (w 0xfc600983bf0ca2 0xe041bd82cb0be1 0x18dc19b83710762 0x135c238842509ea))) (q (q (w 0x3c43d4459883a 0xd04188830b0072 0x114c49583070672 0x20141df82cf0ce6) (w 0x136614f87e30c4a 0x1c62016c4670059 0x1594247802d073a 0x116427f85490ac2)) (q (w 0x10f422084d90e2e 0x258431288af053e 0x1c5431686570d06 0xb943e087e3101a) (w 0x1bcc3868713089e 0xefc05d80130a3e 0x147c2a6402d8e22 0xb9601580bb0026)))) (q (q (q (w 0x207c1c282390d79 0x147c2a983f10e32 0x123c009802b0176 0xb417284ff0ac2) (w 0x1c441df87c10d06 0x25da1cec7e30c4a 0x123c06684cd06d2 0x1c641df86830ac2)) (q (w 0x1c5c16786730922 0xb9427f8561073a 0x1f043f18683100a 0x1c7c0168711077e) (w 0xa5c14f8688805b 0xb960c384d2819b 0xb41cec5111175 0x2ec009851f0056))) (q (q (w 0xb633f84f48057 0x22bc14f843d083a 0x1c542278615101a 0xac02c83f188c6) (w 0x116605d80130a3e 0x22bc2b089070879 0xa7c3e0880d0d06 0x1c54227871f051e)) (q (w 0x4c015805908c6 0x116622c84ff0176 0x23bc1bb812b0765 0xc0418282d100ee) (w 0x126c2488717019a 0x20144b086250ac2 0x1c4c3e087e30d06 0x13fc38f82ad0de6)))))))) (q (q (q (q (q (q (q (w 0x1641cf84590a9a 0x2ec009851f0056 0x1c540d4843c8257 0x12d438b80cd03b2) (w 0x22bc2b0848f0922 0x1f8c40686830c4a 0x13fc38f828f0f82 0x1641cf84590a9a)) (q (w 0x2ec009851f0056 0xb942a940cd8256 0x1c6446384670257 0xe7c30a851f019a) (w 0x2ec015801300b2 0x106c49c85c8819b 0xee405d839f02aa 0xac02c83cb0db2))) (q (q (w 0x336066871f0026 0x33428883f10a99 0xac02c851f073e 0x136a009c0bb0026) (w 0x4941d9402b84be 0x33625382948177 0x49641485fb05a9 0xa9a0d4c8fb0aa9)) (q (w 0x7661b98371002a 0xa9e14a84a91371 0x94a172c15712ad 0x34c09943f184d2) (w 0x136611a82e488b3 0x142a26dc15104f9 0xb2275c5f10cde 0x151c016450589fe)))) (q (q (q (w 0x281c46982948a17 0x96c141454d894a 0x169623089028507 0x257a2ddc1f104b1) (w 0x4c38745bd84da 0x79e2e781e68027 0x19ba2e3c1dd09c5 0x60422545c98be2)) (q (w 0x175633a853a8b9f 0x199a2f6c8090529 0x1f9c2f245fb92c2 0x185634382948c0b) (w 0x12b230bc1d709a5 0x168422c462b8526 0x18d619f83728c63 0x26fa31dc33f076d))) (q (q (w 0xcfc1b8463f89fe 0x30c19f89308c93 0x187630e82488c97 0x185a153c80f054d) (w 0x1c642c4871d08d2 0x274c38d46518b16 0x246c2a787150a3e 0xa5411b871706ba)) (q (w 0x240c24784ab094a 0x1c741bc82bf08d2 0x1c7c2c587190b12 0x9ea337c6510b0a) (w 0x8dc2aa867f8ad6 0x19bc23489030992 0x162438e870f0ca2 0x161438f858b0e32))))) (q (q (q (q (w 0x19fc2a746518e22 0x1c72337c1d7046e 0x160c38c858108d2 0x274c38b467f8026) (w 0x1c641bc88b5094e 0x123c2c0871d0b06 0x1c6433f86168d03 0x19fe009871f0b06)) (q (w 0xa8c14d88450abd 0x3cc33b868f0b6a 0x4dc0aa86d90796 0x13ca2afc6f30e26) (w 0x157c20a83b9132e 0x131422e87150856 0xe641a383090e1e 0x1a842c0871d118e))) (q (q (w 0xca446d871b0662 0x1c64328867f065a 0x1316009871f0b06 0xe64279c2370aa5) (w 0x1a1e00985810e3a 0xd84344c2370aa9 0x148438a855f082a 0x1a8438d84c50d0e)) (q (w 0xcb41a3839911b6 0xc2446383290662 0x160438c871d0cfe 0x1944387871f0b06) (w 0x3cc27744c58026 0x57435e86d90d42 0x203a277c15b02aa 0x157e20c8417073e)))) (q (q (q (w 0x103433fc4a90ae1 0x1c52343c8b50a8e 0x1a3c2bf8521053e 0x1b6435080f30636) (w 0x157c09b815502ba 0x1c7426286510e1e 0xa02379c0130b0e 0x15142bf470b8316)) (q (w 0x22d414682f10ae2 0x121c447857e8e1b 0xb2416785eb0e2e 0x10540ae84ef066a) (w 0x1c74386870f101e 0x13be00987190b0e 0x3cc38a829f0d1d 0x5542bf86d90a42))) (q (q (w 0x30447e4713826e 0xb3c27384528f3f 0x265c2b4868889cf 0x1c5419f84e70e2e) (w 0x147c290888f0e36 0x1c4c20a83b90afe 0xa3c160832f0d42 0x1bcc184870d09de)) (q (w 0x1c3c38c85870e3a 0x139e26280130ca2 0xa7c0f7841f0bfd 0x117434387150e2e) (w 0x12ac38d84cd089e 0xde41cf88b500b2 0x15a40c3855489df 0x203c23384cd09a6)))))) (q (q (q (q (q (w 0x1c3c2af84ef0826 0x18a420b44ef8ca2 0xb0c02c880f0e36 0x26a2ffc6170e3a) (w 0x211448f871708d6 0x1a8407986770b6a 0xee41ec880f0db2 0x104c09b815502ba)) (q (w 0x1c3c27785ff0832 0x139c26280130ca2 0xb3c0a289a289df 0x153413687170db2) (w 0xd741cd86bd0aea 0xf6419483090e1e 0x153619886a1118e 0x1c5c22988050c99))) (q (q (w 0x1c542b8888d0bde 0xc243878517014e 0x16438d88c707b2 0x118421540a7865a) (w 0x1c5c4a189971206 0x1b6407989d5059e 0x4dc053871d02aa 0xf6402c854d082a)) (q (w 0x13bc4638329065a 0x194438784c509ce 0x23c44c640a78026 0x139e2d18248898b) (w 0x15c2277c33f1365 0x153625584cd0a8e 0x1c3c061829f06c5 0x3540ea89da86c7)))) (q (q (q (w 0x1c7c11b828104fa 0x3a438a40d58b06 0x133410c8681085a 0x1014387857d08d2) (w 0x35438c8399116a 0xcfc1b9861b0fbe 0xde41cf80590e36 0x101c1d186bd0186)) (q (w 0x3a600980a70ca2 0x1c64074854d0e3d 0xdcc30d87df01aa 0x1af438d80c3067e) (w 0xe7c45a83a300b2 0x101420383ff06f2 0x35605380130ca2 0x1644e184c71309))) (q (q (w 0x1c7c38c86170586 0x35438e85810b0e 0x19441ff8407080a 0x240a06ac0a70026) (w 0x1c52074c4690cde 0xc6c039836308ca 0x56c0ae86bd0d42 0x162c388870f026e)) (q (w 0x8dc38544c78026 0x3542be84f3098e 0x4fc1b144c7814e 0x40c35086bd00e6) (w 0x106c18484cb0662 0x13bc22e87150e1e 0x117423380ad0e36 0x1c44263871901aa))))) (q (q (q (q (w 0x13ca1b1c0130b0a 0xd8428d44cd8afa 0xd8c05682370aa2 0x1c44266845d08ce) (w 0x15f4009871f0b0a 0x131c38c80d5014e 0x15f4263871901d2 0x132c4c240ad814e)) (q (w 0x117c38a40e98836 0xe2c0798059104e 0x1a8436c871b0186 0x5740aa86290d7a) (w 0x161c38c813702b6 0x1c742c487110e1e 0x203a1b1c013015a 0x3541b180e908d6))) (q (q (w 0x160438f85890e22 0x2b438e85870e32 0x4ec36c40e98026 0x1a8413f89d504da) (w 0x231c19884c906ca 0x1c5c16780d50836 0x1c7c07489031286 0x1c3c2c387190b02)) (q (w 0x2b438e85890e22 0x102430b40d58026 0x1c442c3871901aa 0x4c056871d0b12) (w 0x247a06ac0e9014e 0x1a84079813b11ea 0x1fcc22a86d90e2e 0x3541dc840107c2)))) (q (q (q (w 0x1c7c38c870f01d2 0x16242c085870e22 0x4c05380ad0e3a 0x29e1ae851a8027) (w 0x148c2bf40ad8a9e 0x3a607a83b281ab 0x24d21b1c5230aa5 0x68c12c4365884e)) (q (w 0x131e213848c88ab 0x165a264c45713c5 0xa52265c0f701f2 0x104c266c3df07b6) (w 0x17be17184a289df 0x13d22ffc1d1037d 0x70a30bc35d06a6 0x68c12b461b80fa))) (q (q (w 0x193621386168c53 0x1932328c5f30db5 0xf4441464d8a4a 0xe6410c88b48cdf) (w 0x74e0e981c28433 0x1a0621484fb0a55 0x7be19f862303dd 0x123424482ed05b1)) (q (w 0x14362e4850c8c47 0x27ea2e4c1f104a9 0x5d40df46878962 0x95c05782528d13) (w 0x1bce07981308db3 0x22386c2e90665 0x68450247118156 0x1c560bf821a8e27))))))) (q (q (q (q (q (q (w 0x138238bc839048d 0x1984270471d83c6 0x82e0f1820a8e3f 0x113228dc56d0a35) (w 0x1e4a3d9c01d003e 0x21a406647b58646 0x16c02e85be819b 0x185c288802c80bb)) (q (w 0x147c28888bb0a3e 0x1224176848c8c2f 0x1fce18d868e85db 0x1b82404c1a30025) (w 0x1baa40fc73701e2 0x23f241cc74101e2 0xc5c181485581a6 0x227614f83069107))) (q (q (w 0x228617684b10911 0x172a44fc89f0af5 0x1aca0cec19d0b2e 0x13c4e048a9839e) (w 0x22027c1c1037e 0x236612b88d38342 0x236e12b86d9009d 0x15dc2b983610a31)) (q (w 0x23c6294844c91bb 0x111a479c9930551 0x60c0df48f5884e 0xd541a248fb830e) (w 0x61c0c181bc920f 0xc64191875e921b 0xefc1e086f0922b 0x248646384d29233)))) (q (q (q (w 0xc02497c4a5099d 0xb3c1814931859e 0x105c17981229287 0x60c0e1494d87be) (w 0x228e451876092a3 0x255e35b85010d65 0x18d24aec29f0e49 0xbcc03347b78f6e)) (q (w 0x23ba179c08f0126 0x12b24afc2d10596 0x68c311496b85ea 0x25de0d1848c92df) (w 0x2672340c5250d01 0x10b4224497989fe 0xa441f4497d8a4a 0x246443643e9851e))) (q (q (w 0x24661f488d090db 0x10a24c7c2370501 0x13ec27c81a30a4a 0x26762e480b10db2) (w 0x25ae2b9896b0ae9 0x267e0df81a310e9 0x13ea4d1c26904fd 0x5cc30d4907920e)) (q (w 0xcac19782948c37 0x6c01081c29353 0x15f410d82150e22 0xbbc40783e68e23) (w 0x153a1f1c36107c6 0xc5c1fd43e7830a 0x70c02881ac935f 0x61c0c188fb1367))))) (q (q (q (q (w 0x26e622884be936b 0x81a4ddc26904f5 0x15da4dec291118e 0xc0a1f1c57307c6) (w 0xb3c4dfc7e3100a 0x270e03481c09383 0x104a4e5c2371375 0x8c41b149d5918e)) (q (w 0x1f3e14e87ce86c7 0x57a4ebc2cf0769 0x12444a449db81da 0xaec33549498b06) (w 0x119422342bb8586 0x111c0c581c293bf 0xaa4002834493c3 0x206e1c5881a93cf))) (q (q (w 0x212c3b985890f39 0x269c3df83f69097 0x1efe1c283f78782 0x1f4e20f87d31225) (w 0x27a63a2838b0d81 0x27b6399838b0d7d 0x27be1c1838b0d8d 0x27bc36983850ee1)) (q (w 0x27de114828093df 0xa4c19a49f98392 0xb3c3c849fd8522 0x282e1c286cc9413) (w 0x283636883850edd 0x7e2028c051037d 0x2ae10d82150156 0xa4c1ec84ad0af1)))) (q (q (q (w 0x14602881c28af3 0x283e147891d1005 0x21d42a7835d0199 0x17ec27140cd8aa6) (w 0x70a508c33f0c6a 0x28560c58a13830a 0x8aa50bc46910e9 0x8e44c3422b8272)) (q (w 0x28660ba8428930f 0x9f22e6c5cd0bf9 0x1c922fec23904ce 0x146a50dc72f062e) (w 0x147c41e451b86c2 0x17f60a685fc907b 0x2202456c5831159 0x160c45548818b02))) (q (q (w 0x269e09c89a69157 0x13aa4d7c58b135d 0xa1c09244eb886a 0x6760b1819c824b) (w 0x1f5a3dfc1390f7d 0x160447547d78b0e 0x278e21989e291d7 0x13221b2c52506c9)) (q (w 0x10cc23944c98862 0x11ce2c389e48867 0x372011c02307d1 0x79206dc0db000a) (w 0x7c44ce40dd8b06 0x7c6003871283cb 0x12ba046c1510119 0x16b403c44af851e)))))) (q (q (q (q (q (w 0x109c01240798b26 0x10fa012c66b0a4a 0xc6435b45ad883e 0x26cc0df466b8eca) (w 0x267614f84408e27 0x2796034816b0385 0x1e2250ec6390849 0x7e250fc765053e)) (q (w 0x6c10d82130a4e 0x15402741f9800a 0x16542ed822680ab 0x1e24228879c844f) (w 0x176e3e2802c8b2b 0x220238ac5290e29 0x11443cc4a2184be 0x11443c74a238f0a))) (q (q (w 0x23cc2264a258f02 0x23ce31a876e889b 0x11f2513c2cf076d 0x68c46d4a29859e) (w 0x4b416780c49457 0x22660eb8898818b 0x1d8236cc6d90011 0x21ea516c6b30636)) (q (w 0x72413d44938926 0x14f2518c237145f 0x2e402e4a3388a2 0x2de087810d016e) (w 0x94a05cc52709f1 0xe2c31a410d84b6 0x2374315851884a7 0xd6c2a8451992d6)))) (q (q (q (w 0xafc2a9462b8a2e 0x7240df42bf8582 0x23760bf82148583 0x244444045298a52) (w 0x25e42b249118b02 0x1f0431286830766 0x2b41b149798fc6 0x72434440ad88d2)) (q (w 0x28de443807e946b 0x119448d80a70aa5 0x45a053c2370a42 0x56c14084150312) (w 0x6260d18a34822f 0x278c26483870a75 0x56c1404a398b02 0x155251ec2351477))) (q (q (w 0x246a28dc51b081a 0x78c106491b846e 0x2906044807e947f 0x15f411781710435) (w 0x290e3f387ea8437 0xcca522c173037d 0xcce26784d30956 0x240a523c8370025)) (q (w 0x14442a749038ad6 0xe941994a498a3e 0x9b40af89030aaa 0x11a40eb8a47131e) (w 0x11a44818a4682bf 0xe9614f89268667 0xccc48d87810eba 0x1cfc37486cd01e2))))) (q (q (q (q (w 0x24bc13682690ed6 0x11a44c7815f02ae 0x7ba481ca4703ae 0x1dba0f7c6d1059e) (w 0x7be0f783a513a6 0x1d5c37083f70d89 0x1efc36541ef83de 0x3ec0f786e70ed2)) (q (w 0x1cf44e9873683df 0x123c18481ef0e86 0x15541bc84cf09a6 0x4dc13682691236) (w 0x263c0af81571492 0x240c52381d708d2 0x10442aa415f8666 0x57c26784d30ad6))) (q (q (w 0x291c0eb8469131e 0x9a42b9415f846e 0x5ac0ca81be83df 0x16241ca88ec8667) (w 0x1921d2c76f0da2 0x126091811d0092 0x1b72032c5890f99 0x30c360411d81e6)) (q (w 0x34c06186be8247 0x1cb44a1872487ef 0x4fc0a086a88ae7 0x240e06987208f7f) (w 0x11ba493c0d3041d 0x3c4115446f8a4e 0x9e14b802693a7 0x2372523c46509e5)))) (q (q (q (w 0x239430948dd8afa 0x1c7619f871c9493 0xc0c14f82cf0f01 0x73c13f4a4b860a) (w 0x2e2527c15d149b 0xa7c18240b983da 0x187630e83b494a3 0x17c20b9c1730385)) (q (w 0xc740d34a53879a 0xf441e685f6834f 0x25561c8895494ab 0x166a1e8c3d114a5) (w 0xb244b84a538446 0x29664c9829494af 0x21820d2c1a50381 0x224c23c486180f6))) (q (q (w 0x1ece3d9844c94b7 0x277a52ec3a30aa1 0x139c2bd49df82ea 0xde41dc841a89cf) (w 0x10541ed89a894bf 0x262448e8a618832 0x17602e808294c7 0x20e27e83570689)) (q (w 0x1a22532c0690385 0x299e0ba89b39366 0x4d20dec16b0379 0x1552534c249100e) (w 0x33c2c74a6b916a 0x19b60e7866c94db 0x106a537c461125d 0x119c4904a7186f2))))))))) (q (q (q (q (q (q (q (q (w 0x105c1cd89a894e7 0x24bc4da4a75882a 0x161c5194a77831e 0x21a417a829494f3) (w 0x8642a94a7b89a2 0x29b60648a6c8433 0x22d253ec8b50831 0x29fe20b841907be)) (q (w 0x5a4210850309bd 0x2cc0f945038c6e 0x2a0e01e83b69503 0xcc4542c4a509a1) (w 0x109c28a8a58950f 0xcc44204a598a4a 0xd6e1ad8a7a9083 0x241e27d80b1120d))) (q (q (w 0x25c252ec23914b9 0x73453b4a7b859e 0x1c46028871094ef 0x1c4a544c41f09c5) (w 0x12a452c4a8b82e2 0x414323847c94b3 0xa52547c41f151b 0x5c4055446b88d6)) (q (w 0x2a4e45a84149523 0x29d254ac32f101d 0x3342674a7582b2 0x7a62e881e8819b) (w 0x11622e8c3bf0f39 0xcfc2704a9780e6 0x5f60be87109533 0x2a6e142828906ed)))) (q (q (q (w 0x5ac54ec1c30025 0x7a254fc1c700d2 0x285a04fc165013e 0x34c40e41e98346) (w 0x2a8623480cc903b 0x186a551c1a3098d 0x1a422c4aa58396 0x1a9c18b86b0954f)) (q (w 0xcfc3094aa9922a 0x237e07988de9557 0xfe419183830f29 0x11942254aad87f6) (w 0x2ac62c1876c955f 0x70a559c3bf0f6d 0xeca55ac1cb02e2 0x1e3a55bc62506d6))) (q (q (w 0x24f255cc795094a 0x2ade47687e3156e 0x2aee2be822f042d 0xdca46fc3c111bd) (w 0x23b449e89610756 0x3cc3754abd8fc6 0xf4c1e785f6957f 0xf4e3ef86f2879f)) (q (w 0x18ba55bc0fb156d 0x5e40554ac183ba 0x10d4218853a8157 0x2b0e07b887a82f3) (w 0x15842b282e30371 0x211416e83b48373 0x2b161de81050152 0x154a563c0fb0e41))))) (q (q (q (q (w 0x7b455d4ac988d2 0x63c0c184469577 0x78c3174acb8afa 0x1ece2be87b2959b) (w 0x2b262be823b1591 0x1d7a567c29f0885 0x138a568c75d0922 0x1e42569c1e3067e)) (q (w 0x2a0427b4ad5877e 0xa5227bc57d09ea 0x2ec31a4a8188da 0xb4c1db40bb867e) (w 0x3c40984ad781f2 0xf4e1e9862695b3 0x1e443c5815f0f1d 0xb3c07989a495b7))) (q (q (w 0x1e2c519878e95bb 0x50c34e4adf8f02 0x16143cb4ae1827a 0x55c3e14ae38b16) (w 0x2b9e09e892495cb 0x2ba6133814d04fd 0x2af61c280c31579 0x2bae0a0813d0d71)) (q (w 0x1d8a576c4a50b49 0x1d12577c6c5072a 0xe5434d4af181f6 0xfec57783190d6a) (w 0xe543ce4aef87f2 0x207c47043958daa 0xefc335481f8d8a 0xe52335c3fd07f2)))) (q (q (q (w 0xe563358aef077e 0x19ae0ea8151131d 0x2bbe0a181410d35 0x1d92400c2291001) (w 0x2b442b34af395a2 0x9b426d4af58eca 0x14361a8850c89b7 0x2ace3cb8ab30f25)) (q (w 0x2ae21588910155 0x1d1a57bc3170f99 0xc643594af981f6 0x23ac3c943198ec2) (w 0x18f257dc7950f2e 0x1ad435686b112ae 0x2b611480ac8d5b 0x1f1a1f3c51107cd))) (q (q (w 0x11443ad495788a2 0xc74190850c95fb 0x19447687d70cea 0x9e218ec4510f82) (w 0x12444a5450d838e 0x1a7419186ea95ff 0x291e2908a469603 0x45a0fcc01d03f1)) (q (w 0x160c0d34117846a 0x26e62c389b8834f 0x29ca056c15f0159 0x52c5314a738522) (w 0x2b7609d8adc94c7 0x1ee21f3c51f07cd 0x59446047b98b12 0x2de0a280b69183)))))) (q (q (q (q (q (w 0x516213852509e9 0x2b24aac58912a9 0x145449f40ad8a46 0x214e2c18852927f) (w 0x1ab246fc13d11bd 0xf0458043238646 0x27da356c8ed0f9a 0x12443b549f783aa)) (q (w 0x1b1c0a686e29607 0x219c09880c301e2 0x2c163f185a1026e 0xe9a583c0c31249) (w 0xcd4346c4190d1a 0x23ac2ca4b09919a 0x4fc34e4b0b8f8e 0x2c3e09c86ea961b))) (q (q (w 0x1062588c1391249 0x4e45864b13923a 0xe6c4f849299252 0x12444dc4b0d882a) (w 0x2c5e18d8a50962b 0x4a58cc38b0d99 0x2f44334b1b8392 0x2c7e1268b1d8426)) (q (w 0x1440df8069035a 0x4dc009817110ca 0x2c861148b1b04f6 0x2c7a1ebc0f307ad) (w 0x5c443281bf00d2 0xff41918ab2963f 0x1ebc409862d11e6 0xc8e09985b70f4e)))) (q (q (q (w 0x48c10981dd113d 0x27bc12d8323017a 0x68c137814d02a2 0x70c0df8069032a) (w 0x9ec09b801302e2 0x5c441942138452 0x84c0aa826f0026 0x8a458d827b1642)) (q (w 0xe0c39c42139392 0x600081e68647 0x288a0f3c38b0d9d 0x1b2a419c7c71616) (w 0x20e4470489f8716 0x3c449e48f38d9e 0x1b4c3a286ef0186 0x1b3c41c89aa9447))) (q (q (w 0x2c2e44c82129567 0x9cc09b8b1f0025 0x21fc58fcb0b04ea 0x84e1098b0b04e6) (w 0x219402881f900fd 0x84c0a88b2182e2 0x9cc58f801304ea 0x72414042139616)) (q (w 0x2c7e4fc80129617 0x2c7a591c2671189 0x20cc57d42138426 0x2bee09c8b069067) (w 0x1b9a109c5c50425 0x2c9639e86cb160e 0x1b4c3a28b070ddd 0x1ce43dd86a4960f))))) (q (q (q (q (w 0x2ca658786ce964f 0x2cae0e4817f0e25 0x1b8a596c1850e25 0x3cc0624b2f8272) (w 0x1b4409c86ec818b 0x28861e58a209663 0x24f2599c22910fd 0x8a44dd4b35826e)) (q (w 0x146259bc2131636 0x203c2bb4b3984d2 0x9d404889b89677 0x7245454091838e) (w 0x2c9e5938740967b 0x1db4554caa90f99 0x2d0659e8012967f 0x32c1e7806b0b31))) (q (q (w 0x2b9c556813101a2 0x1bbc35a838101e2 0x1c143a9877d0e8a 0x255c59243cf8706) (w 0x1a12556c8f3160e 0x2b9e09b881f053e 0x2b9c52883170d8d 0x20140348b25103e)) (q (w 0x4dc3f188650b42 0x1684479481f93de 0x4c09b87e3103e 0x13fc048481f966e) (w 0x2aa43b487710fae 0x244c2cf89ef026e 0x9ec4f78137167e 0x84c40f84db04da)))) (q (q (q (w 0x1a4432481f8452 0x53400986ad160a 0x55c3f187fb164e 0x1ab659b8137103e) (w 0x1f8c3fd85a1079d 0x2a7c18f84c2879f 0x32c2c7885b1052 0xc7e006806b06da)) (q (w 0x2c141c3837d124a 0x1bec37186a90f52 0x1da43b887670e96 0x168409b83cf0e72) (w 0x167c40688af0fc6 0xe0c3b643cf9226 0x53435683cf0f2a 0xf3e59b881f02ae))) (q (q (w 0x219a1ebc3d704a5 0x77458e46a98246 0x1a40ca86a9048a 0x96c0b88865037e) (w 0x87c27f809104f6 0x2ab45838b250c7a 0x16842d187af0b3e 0x1f8c2bd880d1226)) (q (w 0x2acc0ad8155026e 0x2cdc0ad8155026e 0x2461e782130026 0x167c49e831f0261) (w 0x244c07885a1115e 0x1ae434d87e3101a 0x114436486bb0d86 0xe1c1be889f0716))))))) (q (q (q (q (q (q (w 0xc7e4f481371446 0x24418f81e70f29 0xf3c0aa815b02ba 0xc8c3a24091966e) (w 0xc7e0e387dc83cf 0x246009809113f1 0x2a12191c16b10f9 0x2cf402881f91482)) (q (w 0x2004114817110ca 0x2cdc048801303a2 0x15da048c9c90426 0x9b420b827f0bd2) (w 0x50c3dd41f987c2 0xf3e0b880508427 0x1cda0d2c07b0349 0xa7c3b045e992a6))) (q (q (w 0x5940b384e28d53 0x1b0e19f8a888d5b 0x18d41ba86a90f09 0xf3e0e683ce8d53) (w 0x1b260e68171037d 0x2a0a32cc0b30cb1 0x2c427e47bb867e 0x107c51440af815e)) (q (w 0x7e60aa81f889fb 0x225a028c16b00a1 0x2024244481f90e6 0x21f60e381be90e7) (w 0x4360ca810d0ac5 0x13e2479c38b0d89 0x16043cb46818d02 0x275c3b24a238b0e)))) (q (q (q (w 0x160c3ca4a418f22 0x21e43ad4a838b02 0x2a0c568875f0ec6 0x2a2607d83b290f3) (w 0x1b1a554c7ab11ca 0x22aa3dfcaef0f7e 0x25e21acc8ad06b2 0x75c4c748ad9582)) (q (w 0x2ab647289d692f3 0x22b2177c2ef0cf1 0x106233cc25f01ea 0x8dc0bb48ad865e) (w 0x2ace511879c82ef 0x263a560cb030ed9 0x8d45854ae78392 0x1e2a581c14d15df))) (q (q (w 0xb3c4824a7b94f6 0x25ce1978972960b 0xb5a583c811025d 0x201c12542d7894a) (w 0x1d8c2c3875e900f 0x1e3c2c3878a963b 0x1d5c2c48762964b 0x22b60ae88ac964f)) (q (w 0x2cde3c385870f05 0x2cf62c3831b0d69 0x2cfe09b8a4d0f7d 0x246a5a1c0fb048d) (w 0x184a5a2c42908ca 0x2a0c55943d387a6 0x1b8409c86c49567 0x1c941128956968f))))) (q (q (q (q (w 0x2d263b186c50eb6 0x1ccc5a5c0f30455 0x1b825a6c6d30dde 0x2afc2624b4f8c26) (w 0x160c2b044c58f16 0x13122b0cad10ebe 0x2ab40984b5180e6 0x2d4e03181aa955b)) (q (w 0x2d563ab85850ec9 0x1d943ae8ad108f1 0x2abe0ba8aae96af 0x1eb2560cac10ee5) (w 0x1dca3d6c845104a 0x1a92558cae31562 0x1fcc3514ae380e6 0x72446d47f38e5e))) (q (q (w 0x1d8a5acc2690346 0x73453948a39146 0x57c3cd4b5b901e 0x2d762c585850f26) (w 0x1c6a2a6c54d1169 0x15f43014b5b96b6 0x29cc2338b5b0826 0x12ac2f64467873e)) (q (w 0x203c209857d0bea 0x17d606188168bdb 0x119c407854d0bd9 0x10b413b821888cf) (w 0x148422e844509a6 0x1a1441382970f0a 0x1d840ae86b300e6 0x8660ad86d10186)))) (q (q (q (w 0x15363cd83690c25 0x11741f282a90895 0x5c3c2816b0a42 0x1094005802908b6) (w 0x14b4259898d12be 0x1cc3cd87030ef6 0x30c1bb88af0ec2 0x20a432185b11026)) (q (w 0xc1c182830f0b4e 0xde41c4837f0a9a 0x1acc03987510ef6 0x56c368876102ba) (w 0x3cc10c445b88ce 0x16e442287fd08b6 0x30c09985b50b6e 0x1acc039815b0da2))) (q (q (w 0x25e409b876102ba 0x1bb40aa89788433 0x70400942198432 0x11a4279445b80d2) (w 0x864463839908cf 0x15362ff801289e7 0x1f7c4bc813708b1 0x1cc43c28a510c16)) (q (w 0x1d8427985230a42 0x1acc03982190612 0x8663b082190662 0x162279c3a30c3d) (w 0x13441cf805983a2 0x22d44638429094e 0x169c22e891a8b4f 0x134a22ec51f005a)))))) (q (q (q (q (q (w 0x4a2d3c41104ee 0x16449045ed83a2 0x16622e8547073e 0x248222ec51f08cd) (w 0x164234851f0c06 0x147c28988ba80b3 0x16610c80590732 0xdda10cc0f50c39)) (q (w 0x23fc26a4467902a 0xa7c1bb44d5830e 0x7c00c82c68bff 0x180e42a87248033) (w 0x1afa309c8550e55 0x211c099461d90aa 0x17cc373464394a2 0x57c05348478e7a))) (q (q (w 0x22ee0af8a1690ab 0x9ba423c8470d95 0x57c41b828102aa 0x25ba48dc8bb0346) (w 0x5540e0887f110e 0x57c11b82811236 0x135c45d88550856 0x6140df485580b2)) (q (w 0x1d9419f8b4e9237 0x4bc3d5811c94e7 0x4c0e8885496b7 0x1bac19f83d290ab) (w 0x19840d443d38b06 0x192c20f85b506f2 0x1e243c8833f0de6 0x10ac45086f10daa)))) (q (q (q (w 0x6fc11b8185014e 0x6a60e0806907a6 0x6a25afc2690cf5 0x21540ad8155026e) (w 0x292448741a996be 0x160c375872f067e 0x12540ff87ce9493 0x138c1bb83c906a2)) (q (w 0x107c1d9847909ba 0x211432386611026 0x29c2da85b70f12 0x1e4419f80f3134e) (w 0x1dfc37886d50f2e 0xfdc52487070eaa 0x6a40ca81a31396 0x56c42a8155026e))) (q (q (w 0x160c4e5879a814f 0x29e42a80a70f26 0x1e1451680730c85 0x6a635987930ec2) (w 0x1e441648aa3143d 0x3cc56e89a50d1e 0x1bc435b87650636 0x1a440df44958f2e)) (q (w 0x190e51581a304e6 0x1bac3588b510ebd 0xe7432184950b06 0x29c28f857f080e) (w 0x21540ae8155026e 0xe4c2fb40a78392 0xd6c20c4393871e 0xc2c1de83fa892b))))) (q (q (q (q (w 0x2fe05f859887f7 0x2861a580a110f5 0xd2e2c483830f95 0x1c6a089c1131135) (w 0x1acc3048643839e 0x4dc0a081430da2 0x1a4614b83748d1f 0x4dc3e5ca4d0e35)) (q (w 0x1f3c0c681128f9f 0x9c0044113826e 0x7d40c180b512ce 0xd4c08d80630116) (w 0x105c4d4808d06be 0x161c048873106f2 0x4dc53088b50f32 0x9e347876f1312))) (q (q (w 0x133416286430125 0x36c08980270816 0x22d43cc85870122 0x1dbc4c4813714c2) (w 0xb1434640278d1e 0x1e4c0ed83310126 0x4dc53088b5004e 0x9e347876f1312)) (q (w 0x76c198835b082d 0x25408c87ca80c7 0x23607781348117 0x105c16286430115) (w 0x298445a808b8d1a 0x1a3c3b78989026e 0x36e3f38134816b 0xa341af811b01de)))) (q (q (q (w 0x1a405a89a9010a 0x161c36880c3004e 0x22d43cc80630f26 0x1a3c3b7898914c2) (w 0x132445f4027826e 0x23a43e3865703fe 0x1c0c3a887c10fca 0x1e6c3cc87930b0e)) (q (w 0x1e4c2c380910e62 0x26a41a384db0f32 0x298445a83790612 0x1a3c3b78989026e) (w 0x1cc401382250116 0x18c3c985870122 0x298445a80c30f32 0x1a3c3b781371312))) (q (q (w 0x72438d40278da2 0x9c09f86b280c7 0xa02013cb310da2 0x9c11a813700c6) (w 0x2162d08134804f 0x225202ac00700a9 0x2d6009808b8346 0x247420d411380d2)) (q (w 0xba416c411b82b2 0x16245ae8798858b 0x136e0da859a8817 0x23c22f5c3a70bd5) (w 0x119c09a464382fe 0x129416b8b3a88cf 0x1f3e0348a9c8f97 0x226e0f180f11039)))))))) (q (q (q (q (q (q (q (w 0xa3c14983290c29 0x26e235809a917f 0x23c60c281bf0025 0x1e0a524c7df134d) (w 0xb3c331841f0212 0x12b43c5842d051e 0x1e4c19f875f091e 0x13742fd83768213)) (q (w 0x20bc225841d052e 0x17ee2be85530306 0x127a331c81f0e39 0x26a40ac377102a) (w 0x1e6240fc3d907ba 0x265c28a841d13e6 0xca440f857109fe 0x1e3a40fc8b1118e))) (q (q (w 0x1ff440f8303059e 0x19dc2da85b90cc2 0xc2419886b500e6 0xeda40fc7631162) (w 0x13d43c948e591ca 0x11dc31a8337083a 0x21143238813076e 0x1e2c2da85b7059e)) (q (w 0x1b3c25480c3134e 0x37c1bc83a3116a 0x37e247875f0afa 0x17fa084c4a90211) (w 0x17ec2db87831026 0xd8c39780d30bca 0x42414a88b508da 0x145c2888793067e)))) (q (q (q (w 0x1d7c2be80df09fe 0xbc11980ea81bf 0x1b3c39786b102b2 0x269c4878677017a) (w 0xcac20d402f825e 0x1ac4407829502b2 0x269c33b802f0d9e 0x1074243878a805f)) (q (w 0xedc26e82c9059e 0x1b3a075c8450cc2 0x16d44d3802f0746 0x14443c9833f01d6) (w 0xb62017c4ff0a2e 0x25bc00940eb85d6 0x8ce2d085e48213 0x34c40a43638bc6))) (q (q (w 0x1cc424849e8bf7 0x205647d80128bff 0x243a1b1c363112d 0x4a424c0f311ca) (w 0x147c27a48e582fe 0x2cee31289d69547 0x13ec27c88910d01 0x2d4629089de8d03)) (q (w 0x2d761f081530829 0x1ff41b9895f0605 0x16e415082991026 0x1cc09985ff0b6e) (w 0x2d863f0801296bf 0x4a5b1c0c30bfd 0x103c2574b65906a 0xc2418144af901e))))) (q (q (q (q (w 0x16e41dc87fd0826 0x2d9e1678131155a 0x1eaa095c4690255 0x4a234c0fb11f2) (w 0xcfc1bb4895912a 0x2dae25283e296d3 0xba624382e9132d 0x1a2c27f85711145)) (q (w 0x14f25b6c761067e 0x2db43d7802515fa 0x278a57ec763101a 0x11444ab84bd070e) (w 0x2bf401285090eb6 0xc24174841d16da 0xd1c14886f90e92 0x278e489859f0ec6))) (q (q (w 0x20a41bb80cb0b1d 0x2c02182cd11de 0xaa422b8479120a 0x112c4a4841d052e) (w 0x21e43ae8ad11306 0x2584323859f13c6 0x21bc3f181051226 0x1d243ac83090eca)) (q (w 0xd1c148875f0df2 0x1d6a43ccb1d0ec6 0x2db4216841f1596 0x12b43ae893f0ec2) (w 0x14f2482cb1d0526 0x14c4345463f8c7e 0xa5c3b08649067e 0x260c2258025083a)))) (q (q (q (w 0x167c31f84510eb6 0x203448989610f5e 0x21e4482857d0fc6 0x15f410f818f0306) (w 0xa443af84010612 0x2a7231fcb1d0ec6 0x4a043c193010e 0x27f404381938396)) (q (w 0x5d400940878c7e 0x21c0c0828090f3 0x4a043c63f0812 0x1c2c043490582e2) (w 0x1112043c4090c7e 0x21f2222c9830572 0x120439284c102fe 0x1d845b68ad3091e))) (q (q (w 0x2034438841d084e 0x1c920bfc9130b3e 0x1a409a80d31656 0x123c1f141c5838a) (w 0x139c5ab847904b6 0x1cdc47b81c5032a 0x41432387e30b42 0x5fc0ba875d163a)) (q (w 0x3ec20e83090ebe 0x5fe0098b1d0e6e 0x123c56889010ec9 0x65434441c58802) (w 0x7142608479038e 0x41448986470b3e 0xc2458e875f0eba 0x15f4200817f083a)))))) (q (q (q (q (q (w 0x71c34441c58e1e 0x2db42cf848f0982 0x71421381a31226 0x15f420e817f0e1e) (w 0x10041848b1d0ebe 0x62c565828082ff 0x10242be817f088a 0xc2458e87dc82ff)) (q (w 0x1d7c0bf875b08a2 0x107c5b641c58ec6 0x12f449f848f0ec2 0x244c4a4859f0eca) (w 0x10041848b1d0eba 0x1d7c0bf875b08a2 0xcae4d4832b0ec6 0x2c7419589eb05d1))) (q (q (w 0x5fc3ad84510612 0x11ca195c7630ebe 0x4fc1c581330f4e 0x70c36283f700d2) (w 0xa040c182350452 0x71c387832b0d4e 0x11442048309038a 0x1d8c3af817f0eb6)) (q (w 0x68c09f85e8838b 0x28f447d86c507ee 0x102458e828113f2 0x1a9c0bf81c50852) (w 0x11441848b1d063e 0x5fc3b1875f0eb6 0x21c4d4417f8026 0x54c140408782fe)))) (q (q (q (w 0x269c3e386e1043e 0x5fe3f185a10716 0x1b120e2c29d0879 0x71c228817f09b2) (w 0x5744d1417f8ec6 0x112c1c58690853b 0x63c0c186c507ee 0x1d8c2be84d913ee)) (q (w 0x1f8c4b0815d0502 0x5fe0e3817f0eb6 0x216420d8119168d 0xa5c00f88d500d2) (w 0x112c04980950716 0x60c0c686c507ee 0x9fc26c89f7031e 0x21c3b1857d02ba))) (q (q (w 0xc7e266841a8233 0xb2195c15d0501 0x15f450183d90ad2 0x46419543e3884e) (w 0x1b1208cc1d50eb6 0x203c3708023134e 0x8e2be83ff07c2 0x5fc08c84510fb9)) (q (w 0x46658e87630ebe 0x1b140c8818f0145 0xffc04389a70046 0xf8437083d90806) (w 0x3cc4db87610fce 0xee458e83e10dc2 0x35c2b34023886e 0x1d941dc81c7096e))))) (q (q (q (q (w 0x2d9206bc105104a 0x2d92080c10101d6 0x1b8407983b50592 0x123c3f186250772) (w 0x244c2cf89b915a2 0x1d943b1875f163a 0xf6c461810082ff 0x123c568817f07be)) (q (w 0x244c2cf80d71372 0x1d8c3af80230eca 0x8e2018119163a 0x159c3b0848f1405) (w 0x2c743b1891115ea 0x1eb2080c7650772 0x1d84451833f023e 0x90c392411f8eca))) (q (q (w 0x5fe1d9865b01de 0x2e40ee89810e49 0x14cc0bf83370d02 0x158425f84ff0a62) (w 0x2c743b1875f15a2 0x1f14282894a82ff 0x5fc5018427091e 0x167c080825b023e)) (q (w 0x18942ce8871104a 0x41448980d712c2 0x1d7c3b287e3101a 0x1fd206bc3b9163a) (w 0x189419c83b5059a 0xf8c3ae87e30cfa 0xab407989b70ec2 0x35c1f0880f0dc2)))) (q (q (q (w 0x15f41f680230eb6 0x20458e87490eb2 0x8e20183b90232 0x203c37086790ec9) (w 0xb743fa82ad099a 0x19f41da87610672 0x1f8c07d8625136e 0xfb41dc80230e6e)) (q (w 0x2c743a487590afa 0x9f2011c1190102 0x56439b862f04b6 0x85c36280b903ba) (w 0x14ec05e80c309fe 0x1ebc10f872506ea 0x20343e3896712c2 0x1d8c2be83af0fc6))) (q (q (w 0x35e19f8761066e 0x157412d85750ec9 0x1cdc07d89710c5e 0x13fc10b80b903ba) (w 0x1c941ba853b017a 0x258431287af043e 0x1f8c40687c712ce 0xcfc3b083370afa)) (q (w 0x1b1455d87248203 0x47e05e80c301a6 0xad415780d70201 0x1c9206bc7630566) (w 0xd7405c84f9125a 0x1b8439b81530836 0x168431289a712e2 0x1d8419b857d0fc6))))))) (q (q (q (w 0x152c4934101867e 0xe2c3928b49044a 0x14720bfc7630d8a 0x5fc05c824304d6) (w 0x1cdc0a9841b0586 0x25c4370829701de 0x16744d38375076a 0x20342d089610c4a)) (q (w 0x1d8c1c5857d0fc6 0x40414a86c50186 0xb74170811b0d8a 0x1d8406b87f505b6) (w 0xfb419b833f0672 0x2043b187490eb2 0x4061c589cc81af 0x3e43eb83510cf9))) (q (q (w 0x18342e0858f03b2 0x34415787f5064a 0xde41b983710196 0x56408d841b05b6) (w 0x1f8c4b081010d8a 0x20408c802301ae 0x1be43a4875907da 0x21c58e87630ebe)) (w 0x1c944fc870e8047 0x15e02b815b0cb6 0x15e02b83791265 0x35e1f087c90dc1))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(9,174),(11,127242025229758921382625287),(12,8560262142083443318919),(17,9150666048180531109966),(18,1094503917638443208),(19,133055806062625),(21,940939013525417482116043071517),(22,1108019665061036244),(23,344407132515143165979920366657610528825370),(24,116561923940489),(34,128451098641342737766514699),(36,66498447197151379519078544),(37,6494024117452704669832),(38,78623671582742),(39,792729753094414482),(40,96768768434215),(42,96768768565387),(43,68010194857548167003127886),(44,136905372737650),(46,24846642980786600741089404717030222049638011224070),(49,16241795186),(50,544988887132012576),(60,193138594659002634868287946758),(65,1108019114163978386),(66,235846989168654),(67,9150666048180531634254),(69,129205167054990),(70,157240564826126),(72,136354341511296),(77,9335137998014946902220),(79,282270278373146871828672757766),(80,16617236416925606785221221818539524102),(81,65289816507427531120648328),(83,75263934148117033045467265),(84,576514084792041504),(85,1089995916877168823),(86,136905439977655),(87,1108019114163789971),(90,15772115086),(91,386577386038278515699086004265310388101126),(92,1099011913835569335),(93,12766687193307663761441),(95,123615100178949695544049670),(98,32341717509545088646299662),(102,76171514222288360418246832),(106,16711925943),(107,76472860120824357166137422),(108,9298240006267967611082),(109,70370489188366),(110,13577366650333038239821),(111,42041886280972129760352357338117808154),(116,1558296054108479517),(117,14832722058),(118,136903761952921),(126,1504253408134668358),(128,188024609194009),(129,136901010129049),(130,3408000),(131,2810167),(132,129207784398986),(134,940890953706573412557417971755),(137,15772114959),(139,123709958062233),(142,102265050841115),(143,1094497317547524119),(144,2028448958170856153064497570005007),(145,102264782405655),(146,262473514573395310948597170186),(149,1121531563320475856),(162,1099011915513651410),(175,16980582641),(180,1819509228529090594),(183,1094477526137757862),(185,96768768458887),(187,136905708208288),(188,1693423836756484184),(189,16309346526),(190,8228076619823022727303),(191,51512615483383820020962798139322802254),(196,129208119943343),(201,1450129),(206,19949416044135956002979846),(207,1342130966025822218),(210,1058442681200550027),(211,13577366650333038387277),(212,73148867559747532437585942),(219,132506721845329),(220,4237315833064222388369022851401518292576829506),(222,792729753094307879),(226,1612345848116297801),(233,1085463728604979342),(242,9003105586046356021395),(243,1117015865373171770),(244,76171514199740671709274283),(245,9076640358562769608851),(247,139104597409979),(248,8929066404873044705419),(252,1139539363686498461),(259,9298244509318174605513),(260,576523981134954575),(261,11437499272096421175334),(265,1585329197751664657),(268,3394534208924291514397),(269,1004403333962866838),(270,135252212596886),(275,30225248662413102389936152),(277,1288059731944095769),(281,235848935407642),(288,1288072926284947473),(289,1094478076094898330),(297,1540297600731914262),(321,101166882226237),(326,14832836817),(334,1139534413333659793),(339,76473708765686172778922184),(349,1094503917571219657),(351,1121531561172869304),(352,11745444006),(354,14027415690),(362,12175328513094859710474),(363,1139543212648112304),(370,12349284497),(371,129661279064764051601571852),(372,129758144512209),(374,129207784546474),(375,132505983885488),(377,53198639723788536736989320),(379,157788039430169),(396,1089950282312065105),(398,174245177351909006016041879820547385737248),(399,8302007725051442626717),(401,8633913992243559088167),(405,123707407597713),(409,96768767647783),(421,66526963794000),(427,1108019114164265138),(428,940945656935814670477473579088),(429,1085489020795486384),(433,4243021385370123370522),(434,133606435250374),(457,123314123386405014953541657),(458,871585959133813122043715788832),(462,1139547611433165016),(466,73148276912643758413807648),(487,132503433502859),(488,122408351372412926619615298),(489,72541305142061826987786254),(491,36574248938610618404093966),(498,76171514222288910778302665),(499,1139547611231355047),(500,138553297805468),(504,139100771729578),(507,12215058455),(509,12987084341975443939360),(517,133049564938337),(528,194620672491619),(529,194621209362531),(530,194621209395299),(537,309521584144435491191459954722),(546,1108013067185963217),(550,1108012517094113414),(553,1504261106326700111),(554,1058448728716075162),(556,157233854021646),(557,11812552719),(558,136905507086552),(563,369333654096363534),(564,270248416054083606),(565,132506789249228),(567,133602945155238),(575,70374650331158),(585,153825742750172195952898288657786420150278),(586,72846082666535204345479328),(588,76171477315286115515269330),(591,1288072926284922897),(592,68725986951200),(593,13429788193594314162220),(599,76473487400253688637005985),(610,4868357707967505615151549422739470),(611,1094503917571096746),(612,2535600816102142132265419658395682),(613,1823994135250690054),(614,123709890822301),(618,76171219020335036996649145),(620,1253521),(621,15089887045795744981026),(627,576493741612023834),(629,297140974714950986839901093940),(631,8302034751047790559389),(633,1121531562716569753),(635,9003105606939492958390),(638,13355960682153647923242),(641,67133518578307852735244229908848017442),(645,75264709163597748948902100),(646,103366442352689),(647,13724936103172250435636),(652,9335169527061636006076),(653,616567288136508743590943850657),(660,1040432681274720431),(677,1108013067185733671),(678,16174629030),(687,9335174021314206367904),(697,12323478983611712454670),(700,76473561182725834091962556),(701,3539072),(710,14905550244087023403104),(711,14351864145614343323654),(712,34758831188952051322503190),(713,14647012050793696149510),(714,9298276032309361516649),(715,14942159955973048975366),(716,15089733908562725388294),(717,1842027226665943074),(718,3449143),(720,3514655),(721,3547451),(722,16175169767),(723,8892375602351176097953),(724,3416349),(726,13208386729564038815782),(727,3481873),(728,3187043),(729,38689205310393581574504470),(733,1094477525197996179),(734,139098959618201),(735,247607957051759257103510880262),(737,4722830402015078047769),(738,16309272759),(739,1666430276136091730),(740,1094478076094660755),(742,2711851),(743,1108013067185733809),(744,1135043453593067613),(746,15200693644017212915800),(748,3547447),(749,1108019665061036253),(750,3416379),(754,157233854021658),(755,3350845),(756,837739904669843478),(757,614089896642395531977132933272),(758,1974449),(759,13429788193594314203180),(760,14942313105852063088706),(761,270248416054059033),(762,396355252263272473),(763,15052993570294320398402),(764,68725987016736),(765,3025621850945526956049),(766,136901748301977),(767,2951834874649145163793),(768,10551893435768876777494),(769,6714966154390892969998),(770,70372435427354),(771,11811659833),(772,11812470937),(776,139104396075216),(777,69519949702081959495467022),(778,1139543211104665800),(779,139104933011682),(780,1094498968359362743),(781,96768768483463),(782,55011732854893104223944718),(783,1121531562716496025),(785,129207784259722),(786,3514715),(788,1058449279075868826),(789,9335174032859011391672),(792,235848935407630),(793,14942407690241203339330),(794,188024206589974),(797,190223229730842),(798,13872496542763753201752),(800,2951834876848168452110),(801,1040455772025577647),(802,576505837582368838),(803,3416427),(804,188024206590022),(805,517962337806917646),(806,1094503917571219669),(808,55011880446865041688707097),(810,247613398214211335395356106770),(812,1108001519159402643),(813,188022394601527),(814,1558304300445851707),(815,1139543212648317132),(816,3416435),(817,4280162572047072288794),(821,16711393425),(822,103365838348433),(823,262466865186225991416331493382),(825,576519582350196815),(827,1288072926284955665),(829,1089974476467519658),(830,70374918864922),(831,1139544861915709645),(834,396355252263264270),(835,76171292834334579537576138),(836,127005405601962),(837,576524531696156754),(838,74961702850853658038632600),(839,133048558166049),(841,103366642786331),(842,576517383058481174),(843,6936818042712114741386),(844,222108463186019),(852,1540364128903430166),(854,203417369329699),(865,1666395091227172914),(868,132503433502890),(876,846779545692487814),(889,157232310493198),(901,15637872800),(902,1008921229120831632),(904,8228076619823022727334),(905,1053944579198673062),(906,1040432681274695830),(907,18136064262251954405949466),(910,1666395641519497271),(911,1878064824006098994),(975,2066283061724913541134),(976,196819561537571),(977,247613398214211335395356139526),(978,1139544312227045589),(979,3383583),(980,9150621011627119288416),(981,157234122457110),(983,3449209),(984,123157785346075),(985,1040455773703159951),(986,8929305058264664907793),(987,38689869415704834083127318),(988,36574286124865180886564896),(989,1558308694733742091),(990,126456320278555),(991,123155504037921),(992,3383424),(993,132503500488849),(994,1108019114164330709),(995,576527279736946744),(997,9335137998014946705584),(998,576514084523606048),(999,11812519951),(1000,3481959),(1001,4722884455657577693222),(1002,3088512),(1003,544999334170386520),(1004,119311240405195),(1005,16712098014),(1006,576522881690370096),(1007,3547423),(1008,1058448728514674830),(1009,3506304),(1010,576491542320398358),(1011,2351232),(1012,157234122645536),(1013,157234122457102),(1014,576527279267119136),(1015,1094477525801844870),(1016,1288082823433101326),(1017,594266230294793113664473006106),(1019,103914385932346),(1020,1139513522008596634),(1021,3514721),(1022,3481935),(1023,576517382521610254),(1024,16174735520),(1025,8892344075504450085024),(1026,3514703),(1027,1292565532004139034),(1028,15772115115),(1029,1135009373028090012),(1030,3440768),(1031,139103322218696),(1032,1292563883072208918),(1033,3449175),(1034,1515690),(1035,396355252263272470),(1036,70370891898905),(1037,4722911482201734832153),(1038,252231819058216986),(1039,626472622171612142850963406874),(1040,1292563332980850710),(1041,1117015865104736310),(1042,3416445),(1043,31133086837835638623092753),(1044,14315123807345938333762),(1045,846779546028261515),(1046,1139547611231617208),(1047,136904701657304),(1048,139100771729562),(1049,5111781311528574055189794104475704),(1050,1062978718233223343),(1051,132503769120943),(1052,1080966175620202523),(1053,18136064257745605194104854),(1054,1139547611231699122),(1055,1094504467595583658),(1056,8892344075504718160017),(1057,68010231755555856700014646),(1058,3416411),(1059,69520097519281709097910314),(1060,369335855065858077),(1061,138555109933185),(1062,136355549806721),(1063,1108018014988058799),(1064,1117015865105063990),(1065,563012083009585200),(1066,16712081633),(1067,1135039057694302232),(1069,13208413754460270542886),(1070,123155772080155),(1071,1117019166458519654),(1072,842269899086766219),(1073,11745411214),(1074,12282355854),(1075,70370891841550),(1076,132505715417264),(1077,132503500464273),(1078,138553498763357),(1079,138554573168849),(1080,3449203),(1081,129758144512187),(1082,1135039612953886896),(1083,1135039612953501872),(1084,1892519),(1085,2028448957264014187361744988487686),(1087,1135039609732268188),(1088,14020088512500852293692),(1089,12322934001327489499150),(1090,129207784136843),(1091,129207784038539),(1092,1058448728581857422),(1093,139102985822269),(1094,1139544862318485724),(1095,16712130787),(1096,16577749175),(1097,3481963),(1098,1392782),(1099,11585073225236054728730),(1100,16174776503),(1101,4243016880121228558365),(1102,1504258905692782606),(1103,1035911485299933273),(1104,1135039063265132714),(1106,13873000952519625211960),(1107,139104597278907),(1108,1089968428347703312),(1109,14020088508102268911676),(1110,1013431976446206097),(1111,3449191),(1112,16175169744),(1113,134704738697416),(1114,136904298930380),(1115,76171514222288910174322900),(1116,13872528070710124806169),(1117,136905372811440),(1118,1914089222441615402),(1119,139104395993293),(1120,247607957310063223078939344902),(1121,995412079573180603),(1122,1540256),(1123,132506252378321),(1124,16711999710),(1125,1013431976446238880),(1126,9150598492535645274264),(1127,1094477526070542490),(1128,1013431976714641568),(1129,842269349062525062),(1130,14564253830),(1131,106390195001530327132012561),(1132,6936818041062713081990),(1133,846779546095444138),(1134,8523400165938068603055),(1135,576514084523188246),(1136,157232310468633),(1137,247613398214211335395356065798),(1138,15503646887),(1139,1013431976714674321),(1140,576527280542253112),(1141,563016481593032760),(1142,576514084792107040),(1143,30226207992195121533763590),(1144,15637807274),(1145,83571004612686),(1146,9076892588182737838246),(1148,1292566082363932698),(1149,12416573610),(1150,2066283061724913516558),(1151,138554371817693),(1152,139104060407995),(1153,102266795671575),(1154,1499303),(1155,9003105606939358675099),(1156,103366442328217),(1157,12765561274708250542095),(1158,101716571013262),(1159,157233854021661),(1160,563016481593065532),(1161,3473536),(1162,131947905556497),(1163,576527276448301081),(1164,9298172445125053251740),(1165,128104917229738),(1166,123709622419609),(1167,1558304301116940317),(1168,1085495068646342832),(1169,38689205292379183065022478),(1170,1288061931168702486),(1171,170428060852262),(1172,85772108693537),(1173,1558314197057093658),(1175,1139543212648366256),(1176,1504261104783188038),(1178,135255434215622),(1179,576529479565672508),(1180,2744448),(1181,576504187979350030),(1182,70370891874326),(1184,13208413754460270772294),(1185,1504261104783187982),(1186,576504185160384529),(1187,396355253806825498),(1188,563012083009781840),(1189,576529479565672540),(1190,68010268631032906560807060),(1191,4722929486155286315037),(1192,101716638163086),(1193,70372703862806),(1194,12987052816778052313120),(1195,4722911480553876947000),(1196,10738671761),(1197,1540287703315791951),(1198,100062470922294),(1199,30226208005707572233650182),(1200,3514711),(1201,12550643865),(1202,139100570230937),(1203,70374650331191),(1204,1288072925882269703),(1205,1139544862251368636),(1206,123623216890462264228954122),(1207,1058470169796796554),(1208,190221686227003),(1209,8302034751047320412305),(1210,112163810771143),(1211,1058470170803527855),(1212,16712081568),(1213,2028448958170856148560897942634506),(1214,9113745542284175786150),(1215,576493191252230170),(1216,170428060852274),(1217,1108013067185963208),(1218,15637807264),(1219,136904298692761),(1220,1013431975707648145),(1221,172627352576042),(1222,1558314197728223261),(1223,16711549088),(1224,76171477328801312108347602),(1225,1108012517094400166),(1226,1013432526269022392),(1227,129758144512204),(1228,102816283861146),(1229,132506990682324),(1230,1612345848116142118),(1231,76171219011303095710113958),(1232,2951834876848168452113),(1234,4169319985712998858769),(1235,19193372697),(1236,123709286916241),(1237,70370891874329),(1238,12617777209),(1239,12987016787981905813536),(1240,157786093273114),(1241,8634116660276386717862),(1242,128655344214191),(1243,70376462450714),(1245,139100771778736),(1246,9298244509318174744777),(1247,576504738070741006),(1248,576519581544865806),(1249,96768768688143),(1250,235851150409750),(1251,576504185160417297),(1252,15503966391),(1253,139104932552880),(1255,247613398214211334845600251910),(1256,544980636566429710),(1257,1288061932712206361),(1258,8892344075504718643412),(1259,1558304301116940314),(1260,157231907807249),(1261,75263897389748968135819408),(1262,10551893426970166534161),(1263,1121531562649469103),(1264,9076838540035581329550),(1266,96768767614991),(1267,116562394153159),(1268,1116994972370542650),(1270,1116992773347287094),(1271,136354475475033),(1272,8892344075504718610592),(1273,203417436708962),(1274,139100771664026),(1277,1094504467595583690),(1278,131955691233424),(1279,9113795087927726661802),(1280,16617053865335653605904364093481017350),(1281,1094504467595583709),(1282,8929066404872709161106),(1283,1139543212648243401),(1284,1135035757279961163),(1285,1053925882802741337),(1286,1089994265327452249),(1287,8892344075503443116185),(1288,517967839123357718),(1289,128104917229710),(1290,15637799054),(1291,1135044011470176432),(1292,128658095595687),(1293,1080963972637270070),(1294,224308023345251),(1295,138553901154375),(1296,14020088512500852023325),(1297,138554572284025),(1298,9150639029324163661929),(1299,1558304300445851674),(1300,1630361895557521450),(1301,1058449279075877039),(1302,1089950282312196177),(1303,12617973935),(1304,16711647407),(1305,113643749955257346237980728),(1306,15503581354),(1307,1058470166910853254),(1308,62476251402708055010567875212901515298),(1309,123707407597721),(1310,15100936345),(1311,11437499272096421175318),(1312,12766281934764289785882),(1313,70372703862798),(1314,96768768688263),(1315,16711999704),(1316,29058375705),(1317,12323479009999991726094),(1318,103365838373009),(1319,123707676024977),(1320,1504258905759932430),(1321,123617129618052973334986786),(1322,123315045737123898500644930),(1323,190229135458363),(1324,76473598089726430331855014),(1325,1914089222441812010),(1326,1121531563521876121),(1327,1013424276105830489),(1328,8302034751044568981649),(1329,1013431972486389905),(1330,96768768655375),(1331,1053969318881394863),(1332,2213875024314650247182),(1333,9187577554574885093560),(1334,14351864157160289263626),(1335,1139543212648358064),(1336,1013430876397371481),(1337,1558384020005216334),(1338,1013431976714248337),(1339,1139543209359646895),(1340,13872496542763753201720),(1341,104580938887724695827374139),(1342,9187491980683266064544),(1343,9187491980683265704093),(1344,136904835760332),(1345,136355549028477),(1346,1139543212648169648),(1347,9335137998014946607249),(1348,190221686292539),(1349,1053944579668443311),(1350,576519582752784426),(1351,4722884455657577725994),(1352,9076888057641853968559),(1353,9187491980684071370912),(1354,1139534415615631505),(1355,1288072927828508689),(1356,203417436708914),(1357,22951780374),(1358,11812520078),(1359,3288653839),(1360,9298280544712934228144),(1361,1121530463943147730),(1362,11745239175),(1363,157239759790112),(1364,414376249654509590),(1365,190223901155357),(1366,3948017606372419125262),(1367,1121531562649239727),(1368,138554573062273),(1369,138555110064257),(1370,100617059180686),(1371,576514084791869472),(1372,9335169524304802873450),(1374,70375253999641),(1375,131951865233435),(1376,9298240005718076661856),(1377,2028448957264014187361745592467462),(1378,576514083785015322),(1379,102266795638811),(1380,1121528813333446809),(1382,4722884429816101527578),(1383,1612345298024783910),(1384,1080992561818869838),(1385,1666395090622832695),(1386,1135035756072149085),(1387,190222692925451),(1388,1288061931168702478),(1389,1053910490579599466),(1390,508965587066789905),(1391,7626800101776696917023053826572344),(1392,85771571437601),(1393,837748700830187535),(1394,132503500431505),(1395,16711540896),(1396,102816149643417),(1397,85772108308513),(1398,139104396075239),(1399,11745362073),(1400,136351925075995),(1401,1135039063197065294),(1402,940910601039015798629649203260),(1403,4722875442959758254112),(1404,138550948364315),(1405,157234122432537),(1407,4722929496602325114972),(1408,8855139796093801996316),(1409,11745337497),(1410,13356005721448725102671),(1411,2066283055127843782678),(1412,614090803336760236348923904144),(1413,12349464736),(1414,8892344075504718184601),(1415,1080949679992348697),(1416,1288061930967343126),(1417,8302034746649475285145),(1418,111225787635561995961163824),(1419,12322934004626023915534),(1420,1053925883809448025),(1421,177),(1422,136355549028430),(1423,1499296),(1424,6863017558368515907728),(1425,12550668445),(1426,1117024664687747178),(1427,136354475286606),(1428,1080949682677350433),(1430,1053970418393022639),(1431,1008892084880678937),(1432,1089956881932107809),(1433,1135039609732259996),(1434,88519276183574),(1435,1117024664419311718),(1436,9335169527061636006075),(1437,1932103070188691482),(1438,9150233649832362909775),(1439,1008909682369298465),(1440,15704998071),(1441,172627352576050),(1442,136905574138083),(1443,85772108152865),(1445,157233853997081),(1446,10552654602935479763064),(1447,1558331241366437966),(1448,136904701657263),(1449,8633859946850014077069),(1450,138553498542158),(1451,109417084915129649931599914),(1452,139103993028783),(1453,1288131758478589974),(1454,9335065933273478963345),(1455,247614607176942431679604244497),(1456,129205166981262),(1457,2951834874649145188369),(1458,129758144315579),(1459,557140121030885104059314028558),(1460,188024206442518),(1461,9335137998013873062076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46639b80fb0cf9 0x2d3c38781c915d1 0x35c3b287e30c4a 0x15e02b83b90232) (w 0x1c3a06bcb030025 0x86c38741199606 0x17a43f480bd0e4a 0x168439b86a70276)) (q (w 0x464370411b8fc6 0x2c7401186c50236 0x4ec08f893c8233 0x258c37080f30d4e) (w 0x15c19f87610232 0x8c0438b1d0d8a 0x109c31e875a80af 0x21e05c861909fe))) (q (q (w 0x21c12d826b15e9 0x2c743b1875f0486 0x5fc11288a4810f 0x1d8414b80870e4a) (w 0x94c1ba83370756 0x167441280ef0202 0x41449e89610f5e 0x206437087e3101a)) (q (w 0x4fc1c580c30bd2 0x8c353805701c2 0x2c743b1875f0afa 0x2a2409b8a5e8047) (w 0x2584312812f0c6a 0x15e19f80fb0b42 0x21e2be87b313c1 0x2e616a85cd033d)))) (q (q (q (w 0xedc0d7804305be 0x189412582471512 0x138c33486670b46 0x8c446e404381f6) (w 0x3840f1872481c3 0x10b4238804303ba 0x277c3b0833f083a 0x10e39b80230afa)) (q (w 0xac416f841f0249 0x92c569803b069e 0x196c1bb8a89076e 0x18942ee8661026a) (w 0x175c2e985a112c2 0x3ec06981e30422 0x15f454840e1867e 0x15c204827c8233))) (q (q (w 0x198c38e825b0cce 0x119a02bc73701f6 0x285450880690876 0x13fc2a8854f06f2) (w 0x3ec011857d00ae 0x1d6c07081e3067e 0x1c9406987590e6e 0x8dc3b080430232)) (q (w 0x8a021c0130046 0x7541954057846e 0x5541ce826e81c3 0x7245188281080e) (w 0x10c01180130afa 0x2384362404380ae 0x99c11b827c80af 0x8c4d386e102aa))))) (q (q (q (q (w 0x13cc36241198086 0x1f7c011857d0232 0x26542a941198af6 0x9a411b811b8afa) (w 0x1b1208fc5830eca 0xde41d186350186 0x1d7c08f8118824b 0x2d5a08cc0430046)) (q (w 0x25841bb410d821a 0x464203870a823f 0x191c412810c82b3 0x1d942c18ad1020a) (w 0x1a4046410d8ebe 0x34c38787e108aa 0x10fc0b5816f0e4a 0x15ec40687df115e))) (q (q (w 0x160c08684270eb6 0x20b427f84ed0eca 0x1d7c2be81590aa2 0x46420e844f0046) (w 0xe64285408d8086 0x2024450410d8afa 0x434416804302b3 0x5be0118119011a)) (q (w 0xc241dc81370835 0x34c4a48aff127a 0x2bc04181ed0e4a 0x20e2c1857d01de) (w 0x2be12b825b126d 0x11ec20d83ad1669 0x2bfc32383090772 0x160c06981051292)))) (q (q (q (w 0x186432c834482ff 0x2bc0ca817f0e4a 0x5bc3ae8ad10106 0x13fc28987650b06) (w 0x2340868551105a 0x10c011875f0afa 0x15a041c119089e 0x95409b814f01de)) (q (w 0xee40ee825b0836 0x13fc57f84e10ac6 0x258453981250aa2 0x211433088250b42) (w 0x252408287e30612 0x15f43b2858315a2 0x113c02180230ebe 0x20c3b0833f0232))) (q (q (w 0x62c4dd40578eba 0x15e02b81190086 0x15441ff867f1169 0x2024176408d8afa) (w 0x145c2368295015f 0x21cc02b408d811a 0x2bc02b41258086 0x23409284b10086)) (q (w 0x8c021811900ae 0x10c232842a8087 0x63c08c80230106 0x55413f40238232) (w 0x15e38f81048087 0xf0c1db8ad71585 0xa8414c8845078e 0xb3c32281050ce6)))))) (q (q (q (q (q (w 0x2361148a2e8107 0x2be21a842f0d15 0x4660b1816708f9 0x191405782850105) (w 0x4143238119067e 0x90435c4083859e 0x4dc0ae815b0d3a 0x4d417f8376815f)) (q (w 0x4ec4e34119876e 0x5be133866c824b 0x68c0e888fb0501 0x76645e891282ff) (w 0x85e50784cd1619 0x4a118c3bf07f1 0x1184269417382e6 0x90e13382568483))) (q (q (w 0x24da125c01f0551 0xd12161c4910b06 0xf9c0df40b18162 0x203c1d0897285ab) (w 0xae412542df94ea 0x5d412081c30892 0x53c10b424188c2 0x92e0aa88c4842f)) (q (w 0x2c20ecc2cf03b1 0x15403f432586aa 0xcfc51340558382 0x1c721a7c7250e5a) (w 0x34c32d8a3f0a6a 0x21c440986270bb2 0x15da1ccc33f0c42 0x7e413683e1094a)))) (q (q (q (w 0x75c3e541f98afa 0x1c221f1c7350e5e 0x3cc5b343e783a2 0x1a8c039818f0b4e) (w 0x9fc13d813702ba 0x1b6c2be872507ce 0x1cbc2c0873503f2 0x1cb442887330b0e)) (q (w 0x1ccc2c3858107c6 0x10ac32f43e390a2 0xa54446851507cf 0xb5c53783291086) (w 0xca63978735150a 0x1a8c208807316cd 0x61409b815d09a6 0x4c53b87130502))) (q (q (w 0x7e436d857d01ea 0x9a4392872d0e42 0x1cbc42881d70652 0x1ccc2c087350b0e) (w 0x277436d41f987c6 0x4dc0ae81550d46 0xd2401e887a8653 0x2b140748971013a)) (q (w 0x1684098800d0c4a 0xacc078893d0fc6 0x17da074c0a911da 0x114a1f1c37b0702) (w 0x23e409844119272 0x9ec09b825b08cb 0x103416344678502 0x252a236c40f101e))))) (q (q (q (q (w 0x23bc1b844738a02 0x70c0c1828088fb 0x1ac438c81cf0963 0x12de3af806900e6) (w 0x1ac4270c0730ebd 0x23ba25bc4b702ba 0xa400b42d385a6 0xee455f83b4802f)) (q (w 0x11dc0cc85ee8053 0x17c43c586531452 0x1e4c170842711de 0x10741eb8339076a) (w 0x105c2be8935157e 0x191c40983730052 0x16d42db8783108a 0xa84157829f05f2))) (q (q (w 0x2c3c3428133052e 0x1de4380874f0dd6 0x2a0c18484b70ebe 0xa63ca838b0186) (w 0xa4276c26d1189 0x256435840299566 0x141621e878289e7 0xa43678aef0e31)) (q (w 0xe8c2b6841a8053 0x5da285ca5d130e 0x37c017857107fe 0x15f455f850b1652) (w 0x5da017c6eb0abe 0xed417c85f506f2 0x2ca44d385b5108a 0x1bac1e58abf0d9e)))) (q (q (q (w 0x142e1d1817681bf 0xbc3cb857d01be 0x37e184875f0052 0x1e4c14f8a030f05) (w 0xbd41e984c50d0a 0xe8c45a86cf1652 0x37c20b841906f2 0x1d7c375802f0f2e)) (q (w 0xbe0148309096e 0x1e2c01284270219 0xed4211855908ee 0x23bc41480f90b62) (w 0x204c3c183730672 0xbe43c988450c8e 0x16dc15082af053e 0x4cc342864b0b6a))) (q (q (w 0x12dc3bc87010e9e 0xe7c1bc80c30ebe 0x4fc0bb88b505b6 0x19ac35887970afa) (w 0xbc18484ed14fe 0x142c36740df8052 0xbc53f857d01be 0xa63b683090052)) (q (w 0xe2c342829f0ebd 0x1e54367817b0f06 0x1e4c1eb8794805f 0x1b3c06184b70dd6) (w 0x4dc0aa815b005e 0x109c311402f896e 0x11dc0cc84a281bf 0x1140ca80df0f16))))))) (q (q (q (q (q (q (w 0x194c211803500b6 0xbe43c185b10b1e 0x1e4c41485f10542 0xd0434288270c8e) (w 0x16d42dc83d70672 0xc3c06189d10716 0x8c55f83150cee 0x1bac3bc87010e9e)) (q (w 0x1b3c3ca8a83005e 0x4dc0ae86b102b6 0x1db40148155096e 0xbe20f868a8053) (w 0x85201ac2290e21 0x251c398404582e2 0x1cc4013845880b7 0x43607d874081bf))) (q (q (w 0x23fa0ccc4550025 0xf42c742f58ade 0xbe60f1897e807b 0x1a221e9c5830fc5) (w 0x5c401a44a3839a 0x149447a40358392 0xdd40838a3e896f 0xfc2083c38b018e)) (q (w 0x13c421481ef0902 0x1d320f7c52509ca 0xa1e143828b08ee 0x16043c980590f31) (w 0x3c437643f18b06 0x2540238066898b 0x172c0cf40478126 0x13b60608952833f)))) (q (q (q (w 0x142e1f0814f082d 0x122228bcb590025 0x7343c94489911e 0x1a24215896e8a63) (w 0x22c0d181cb00f6 0x156611a89088a67 0xa9a162c0530589 0xd6a153c39b0742)) (q (w 0x5c4160428d851a 0x4c518824d02e3 0x26ec0c5811a86b7 0x21bc174411b84d2) (w 0x1da40a086ca8abb 0x26240a98a928ac3 0xa7c5b4459f899a 0x23604680128b4f))) (q (q (w 0x23412681710025 0x15f44828214811b 0x176a046c229011a 0x140454c41718afa) (w 0xd601a8012842b 0x16c603487e715b1 0x1dac2e0c2cf0c81 0x2c9c0af8b548b97)) (q (w 0x174e1df8ab68b9b 0xa022ebc31b0609 0x25f22edc15d039e 0x213c34484490902) (w 0x11262d2817508c2 0x2422f4c0c706e9 0x15fc2f7c57d0a46 0x17d406a8b1c8beb))))) (q (q (q (q (w 0xfc61f8879a8c1b 0x1d8a30cc84b0121 0x18be04886238b02 0x17d630685cd0be9) (w 0x4c0e885db1641 0x17d611485f50c1a 0x74459984a51515 0x17d601a85f48c1b)) (q (w 0x17be291884d0bdd 0x17d42f7808d0afd 0x8b41ad80448bdf 0x7244dd40458a46) (w 0x11411480911566 0x4c2f780230bea 0x17d404685c4808b 0x1d943178045015a))) (q (q (w 0x17d400981d11376 0x11601a8229008a 0x2360f685270439 0xfe2056c46b1241) (w 0xd404841ed8706 0x87611a80a28123 0x2a8a116c521155d 0x1614118435b8a22)) (q (w 0xfe60c784d48463 0xa9a083c225020d 0x50455e42a78746 0x13562c18afe88d7) (w 0xf5a291c585129d 0xa2405043d78186 0x9060e682408143 0x2aca293ca231065)))) (q (q (q (w 0x161c4ab45ef846e 0x11ce2c084728beb 0xf5a317cb2515bd 0x162c57b43d78272) (w 0x149e29685268c7b 0x4a2fdc29f0bf5 0x7bc27c463f95de 0x9544538907064a)) (q (w 0xa3c1d341ef84d2 0xe9e0aa8414864b 0xb5c24380890e19 0x9b40d6860d0c22) (w 0x21941e786c91376 0x74444882291132 0xd430c88010afe 0x2464268090835b))) (q (q (w 0x24604881ad0025 0x1d120d6cb3d0051 0x20e42c386ef01e2 0x1ad42c386b0879f) (w 0x18660aa80ae8c1b 0x1a6c34e8a490af5 0x4dc37986188ca7 0x194c03986198fce)) (q (w 0x5740aa815b008a 0xf5c37846538122 0x17c21ebc79d0daa 0x1ad21e2c3c9078a) (w 0x2aaa1e4c6b70b02 0x17142da83f1108a 0x4dc2c086ef0de6 0xf24039803502aa)))))) (q (q (q (q (q (w 0x114048815d0ca6 0xf5c2e283f08cb3 0xd41e480730cb2 0x5540ad80450ca6) (w 0x2d7a1ebc09102ba 0x1de4380838b0186 0x194e2c3860d0d9e 0x22442bf84090c21)) (q (w 0xb2432984a5090e 0x56c09b80450606 0x194e1eb809102ba 0x15dc20185c5095d) (w 0x6b454284a504ea 0x5741f680450612 0x2ba13ac3d70122 0x194c30587df0de6))) (q (q (w 0x2440aa8137008a 0x17043c540af84ea 0x2d02014cabf0052 0xf5c057889904d2) (w 0x1142c380af0052 0x2440aa813707da 0xb24055848c8053 0x1e5456e8b25134a)) (q (w 0x9cc0ae86b5008a 0x9a43a28249032a 0x16d42ee825b07ae 0x1bbc07981370de6) (w 0x2ae014809102aa 0x774055890508dd 0x96c13487451686 0x1bcc2da85dd07ae)))) (q (q (q (w 0x4dc04881550dde 0x2c6c13d40ab8052 0x207a055c2290156 0x3cc1eb8137094a) (w 0x2be04881550dde 0x2ab44d083150789 0x1e3a114c0f3059e 0x12cc2c68229015e)) (q (w 0x1df437786b50156 0xfb402280290ea6 0x2440ae8155026e 0x24430c83d70aae) (w 0x21943504029808a 0x574014806900e6 0xa658f8091008a 0x1163a285810e8d))) (q (q (w 0x24635989d90da1 0x1baa042c0fb0109 0x1d12055c6ef0b0e 0xa2057c7410b0e) (w 0xa02014c03501aa 0x160c37540359636 0x24e458b40d58de2 0x9d649c8a4a8453)) (q (w 0x1b1a1e2c15d0f85 0x22a1ebcaeb165e 0x1582237c96f110e 0x1dc22c6c13715de) (w 0x170639386c7122e 0x1cda305caf91481 0x3ec232461981f6 0x1fac08e813088cb))))) (q (q (q (q (w 0x1a44318012823b 0x14003807e8ca7 0x197e07986da8cb3 0x1cbc333c0c11279) (w 0x199c363466b8d9e 0x2b040ec46678e4e 0x19e655887570ed6 0x275c16781270605)) (q (w 0x83c0fd809e8d03 0xf0407446918422 0x172e2e5875681d3 0x162432082cf1571) (w 0x4c42d087e30b9a 0x8d451745cd8966 0x1cdc27686c48c83 0xefc3b246a18e4a))) (q (q (w 0x1c2e0c784d28d93 0x26ca089c1130265 0x1c360e484291432 0x28a387c0d30e55) (w 0x4dc57740a38066 0x196c4ae870e8e23 0x167a1b8c37306e2 0x13522cfca7f065e)) (q (w 0x2344459471989fe 0x2b238fc3e116ba 0x1ec033474987b6 0x26a40c68093012a) (w 0xf641f081cf0bb6 0x28c40747ad87ba 0xf641f08235123a 0x2b7439647b387ba)))) (q (q (q (w 0x1f0e39786db0d46 0x1b72029c05301d5 0x1eca3e4c0f301f6 0x1eb435e47b38806) (w 0x204c09781011252 0xecc31386210fbe 0x1ecc01483f70772 0x257a1d9c3e10806)) (q (w 0x211415083b50532 0x17941c585b5128e 0x1dec38187310da2 0xecc19f8b310ec2) (w 0xf843d980290772 0x1d1409c8aa88767 0x2d6a310c6ef0da6 0x13e40f7833705ee))) (q (q (w 0x1c84112898085ef 0x7742ee859d1686 0x2d6c17b85b50b6e 0xc402342f78052) (w 0x161c092403183aa 0xbdc34d86b90d9e 0x24a43e4802907ee 0x2dc15085d6808f)) (q (w 0x1bbc369879500e6 0x1ad454d87050efa 0x16a440987fd008e 0x2d6c2da85b70b72) (w 0x1f2401180311252 0x15b42b788c31162 0xee40bb88c504b6 0x1ecc200802907ee)))))))) (q (q (q (q (q (q (q (w 0xf641ee840307fe 0x1882023c57d07c2 0x1f241d98799067e 0xee40bb88c51186) (w 0xffc3d9802907ee 0xf841ec83dd0806 0x4ba023c0470afa 0x19dc35140b79362)) (q (w 0x1f8c06985a10e4a 0x231c3084125927a 0x4a17bc4a50f4a 0x26d413d43b38e1a) (w 0x2a72200c0130392 0xa5416382ab0032 0x63c20084a914b2 0x1024203818d0306))) (q (q (w 0x15dc28a827f04f6 0x19aa00ccb1b008e 0x1cc58b8a51035a 0xaae59b87e2835b) (w 0x183434d84ed0d49 0xaac14f81ad0fe6 0x26a45388816835b 0xaac0d6829f02ba)) (q (w 0x2d6c2dc85a10ffa 0xb1e3e4802907da 0x26a420d83250061 0x4a192c1371252) (w 0x2bc12481950d12 0x16d42d085dd0fc6 0xfdc1928b5b058e 0x266c0118b1b147a)))) (q (q (q (w 0x145400c825b0ad6 0x11c01487c90a22 0x13dc21383b28033 0x22d41ce44018052) (w 0xa7c155439d8afa 0xfdc5ad88170b42 0x18463e48379123a 0xb1c019815b0439)) (q (w 0x7cc0528367052a 0xa7c1bb833709f2 0x16dc2d088130556 0x1fca019c02916b6) (w 0x1c3c26c80a5853e 0x184401983f701a6 0x10a417b84a9073a 0xa427b87c90802))) (q (q (w 0x11c2be80190ae2 0x27f405183348067 0x382051c4d9046a 0x106c0518929102a) (w 0x1c03340a3826e 0x13e40c681f3012a 0x24a41a981d501c2 0x28c202891d064a)) (q (w 0x15c417b84a90902 0x15f400c802909ee 0xecc0198137008e 0x19e00c802909ee) (w 0x29744c781d51251 0x64019813700ce 0x12941d940338afa 0x15c427b80330046))))) (q (q (q (q (w 0x6601480470032 0x57c44d82250ec5 0x1d843928b470d8a 0xa437080230e6e) (w 0x181c44b40338032 0x16742da85dd147e 0x94c39940678b6e 0x16dc409802900ce)) (q (w 0xa5c230854a812b 0x89402d86a9124e 0x25439887990716 0x2c442db859d1026) (w 0xeda02dc0290272 0x2541cc81070c02 0x1bb437786db067e 0x24a202dc02900b6))) (q (q (w 0x19745ad86cd150e 0x1b4419f80670732 0x15f402d86bf0da6 0xa41fb80190f92) (w 0x16e0af8a3d0066 0x192c4a382ff1091 0x27a4390833f0272 0x16c36087430dba)) (q (w 0x643e4802902be 0x1cf202dca3d0066 0xddc1bc829f148e 0x26ac40980af0c6a) (w 0x269c19f81390b6e 0x1f2436087430dba 0xcc01483f70032 0x1caa051c05b147a)))) (q (q (q (w 0x2d6c5238067014a 0x263c09b815d080e 0xa451e83f70f92 0x1b6c0f18916814b) (w 0x25457d80ab0dde 0x28f41fb87c9014a 0x291c0d440958052 0x1e644c7815d080e)) (q (w 0x2cc43c9893d0b0e 0x41e0148a3d07ee 0x2a245ad810b1599 0xcfc03383990b0e) (w 0x1ae436786bf0da6 0x28c08380a5012a 0x28f41fb803300b6 0x2c6c00c87c90052))) (q (q (w 0x225c445871c8033 0x92a019c6610bba 0x2ad4009405b84da 0x28e0ea86a2812b) (w 0x29625287a50135 0x112a00cc05b0031 0x28540094107831e 0x87643380690217)) (q (w 0x46e00c82370235 0x11bc0c4c1890855 0x116a125c0190026 0xaae00982538396) (w 0x2ce2062c0730189 0x46e08d80190496 0x231413d84090e15 0x64134811b03ae)))))) (q (q (q (q (q (w 0x34c32f81308237 0x62125c5a10266 0x60c13d42c784d2 0x1a400981c910c6) (w 0x77432c869685ef 0x60c47e88631056 0x16c494827b043e 0xb1c52786410392)) (q (w 0xa72192c0d30032 0x4a14ec01903aa 0xbde16382f7064a 0xc9625581d70159) (w 0x15d428a85770046 0xd9e023811b058e 0x15dc17b83250f85 0x15d414e80290a2a))) (q (q (w 0xd9c023811b058e 0x6600c851700b6 0xcfc4db869300ad 0x89401486da808f) (w 0xa940b6844280af 0x15e02b86b880b7 0x1f9208dc4d707c9 0x11da14ec93d0d26)) (q (w 0x1bb2163c2dd05c6 0xa8c43d42dd93a6 0xd0c19e8a29007e 0x275c18382c7055e) (w 0xb3c4a18673083e 0x189448988930ffa 0xaec14a403f8fc6 0xefc1a542a38c9a)))) (q (q (q (w 0xb1e338850e8577 0x11ec54784910f11 0x10bc4f9877a85ef 0x2c543c64325886a) (w 0xd0e3c287990f36 0xd9e36a8af911c1 0xe662c4858515b5 0x27a16fc01905bd)) (q (w 0x63c223439d8082 0xfd425a84728767 0x2c02200c7c10c5a 0x10be10f84b305ca) (w 0x158c260820109b5 0x13240fd8502888f 0x10bc2238491093a 0x14ec22b8a5507a2))) (q (q (w 0x1b7c36b86e50fae 0x195c02b83cd0a02 0x21c43e086830cea 0x1b6a0fdc587101a) (w 0x12741e6c02914a6 0xe441f78a55088e 0x1f0432b868303f6 0x161c36f86d70dca)) (q (w 0x9741e641fb8a02 0x97636b86e50dba 0x7ec1c188eb0ddd 0x140a0fdc6e30dde) (w 0x14f451984c903fa 0x7f624e85010b0e 0x80412e823d04c9 0x17dc2f885e703fa))))) (q (q (q (q (w 0x11cc438849d0936 0x1b5c372880d1222 0x140426a85870dbe 0xe443e0867503fb) (w 0x1b8c3778587071a 0x10042ea425d83f6 0x1b8c0fd825d0f82 0x7ee37785010b0e)) (q (w 0x18e4210833b0d15 0x80424e84c90b36 0x1b5c372891108e6 0x140426a85870dbe) (w 0x1f5c2c3853f0a76 0x1bbc2c387d50a02 0x71c0ad82788403 0x1ae429e84c3043e))) (q (q (w 0x161c1cb84570566 0xdf40fe425d84b6 0x244432b867504ba 0x14042c382010f82) (w 0x17da0fec1fb0dde 0xf0c2644201878e 0x143212ec6df0dae 0x9742b184c104b6)) (q (w 0x23ac29d821f0446 0x105420b83790612 0x1a0c33a86570772 0x14040ad85870f82) (w 0x1a6212ec0290db6 0xddc3458633053e 0xf1c041833f0c6a 0x1b6c12e802301a6)))) (q (q (q (w 0x12cc36f86e50052 0x25840fe81fb0a02 0x7ee37785870fc6 0x15c35c838b11d5) (w 0x22820fdc6ef03f6 0x3043d541fd8346 0x59c51486fe84bb 0x59c23c426582c6)) (q (w 0x9b4021427982c6 0x26a438f85788087 0xf8400c84171312 0x250c0e3845a8677) (w 0xf0c4eb439190a6 0x108c31b85f10996 0x1d4438182a1053e 0xd0409043978ef6))) (q (q (w 0xe5c32283070672 0x6541c8830d0626 0x8c16781d9160a 0x12443bd87510e06) (w 0x224c3f18625100a 0x1e6c3c983f11226 0xf0c19c86728243 0x6260c481fc861b)) (q (w 0x22d2189ca0d11d9 0x45a1cbc41511ce 0x96c4d641178746 0xf461c18798879b) (w 0x1f341dd83110bed 0x1fec1fd839311da 0x125420b43ef8fc6 0xe8c1f2831e8803))))))) (q (q (q (q (q (q (w 0x24f404e83b6863f 0xf963f1862501ee 0x10be14f838306e9 0x111e01481a30cf5) (w 0x30449e823f0419 0x281211fc57b0bb2 0x115e0d080070052 0x1f82239c0f30dd9)) (q (w 0x1d8200dc0210036 0x1c6c43086b3093e 0x12565a586d08043 0x20a431b829b0845) (w 0x1b4038858f0b2e 0x250c49886b3068e 0x1c0c1848331118e 0x83a036c77b0ea2))) (q (q (w 0xfc43b74071844a 0x654273429b8816 0x3c412f871b0382 0x1d0c3cd829b0dda) (w 0xa6c09b85b100c6 0x2e212fc7430dda 0xed40d8803700be 0x1774422810f0492)) (q (w 0xe2c2f440378b52 0x2e60aa825e80bf 0x1cc2087c1c904fd 0x155c14d80290c0a) (w 0xb5e16b8b6a8363 0x274a11fc23f0da1 0x96c51844238b42 0x1c6c2da85dd0492)))) (q (q (q (w 0xb7616e86d0893b 0x9fc3b7823902aa 0x8fa254c40b04f6 0x12a413d821f0472) (w 0x1cc211fc06304b6 0x127411f84a98052 0x10c08b82dc847f 0xa43b787310032)) (q (w 0x127411f84e70816 0x6c60d8879b00c6 0x22a411fc9510bb5 0xb7603480810e36) (w 0x1b44398821b0e35 0x2f406180d3093b 0x1f8c2d082dd026a 0x24216ec0190536))) (q (q (w 0x24609b871b15de 0x4661a080cb0231 0x1f8c2d082dd0121 0x1d0a048c0190536) (w 0x3cc07d86ed1646 0x22c2048c1370122 0x28a4247849700da 0x68c3c6812103b2)) (q (w 0x1d843cd871b032a 0xa6c48988930ffa 0x3ec3a180f70032 0x3ec37687430486) (w 0x1272036c0ef01e6 0x24f447085e5017a 0x1f8c2d0809100da 0x12a2036c0190536))))) (q (q (q (q (w 0x86c39840918bca 0x2f406180d30da2 0x1dbc205871b127a 0x3ec3a1412180da) (w 0x1acc0a5860885bb 0x1dbc347812108e6 0x5ac348447380da 0x1a401c806f0386)) (q (w 0x167438d875110ce 0x484069806f901a 0x1b43b7840b0d1e 0x2405e8020893b) (w 0x8bc0f5821b02fa 0x1c6c11e849d0e62 0x1684239868f0afa 0x1b43b7840b0fc6))) (q (q (w 0x1dbc347812105ba 0x15f430f402180da 0x71c261844f07a2 0x1f341bc87c10cae) (w 0x1b43b7840b0d1e 0x5f6010871b0a62 0x7ae45481d10f69 0x7ac0be421b8e36)) (q (w 0x1b43b7871b0042 0x86c50687cc8043 0x1b43b7840b0d1e 0xb8c275417d8042) (w 0x15942b382b3071e 0x1d4405488ed074a 0x102c3e086830da2 0x1dbc34783bf0ede)))) (q (q (q (w 0x13143a141eb80da 0x1fc403488628567 0xa413d87310306 0xb763f185a10e36) (w 0x1b44036876f0816 0xaca171c17d0042 0x484171826904da 0x486036876f0d1e)) (q (w 0x16740ef82210419 0x102c3a1880d03d6 0x4843cd806d0ede 0x7ae01086d10182) (w 0x99c37683d50625 0x1a3c205825b03d6 0x4843cd806d0ede 0xb7401080290e62))) (q (q (w 0x1b44036876f0816 0x1e62010c17d0042 0x28341c1814b0206 0x2a41f683c10dda) (w 0x84013840b0f9a 0x4860a888c480db 0x1d820a5c26b1455 0x52c3a18a4300e6)) (q (w 0x1bb41df879b0e36 0x8401380a90782 0x3ec048414b8816 0x8401387e30b42) (w 0x272c28c40918816 0x1e6c048874304d6 0x2a41e086ed077e 0x52c2058021004e)))))) (q (q (q (q (q (w 0x1b6259806d0d66 0x1f32048c0bf0725 0x84013840b07a2 0x22342a1857e817f) (w 0xefc3cd414b925e 0x1f341c187990296 0x8401380a90772 0x52e03687930816)) (q (w 0x1b43c9815f017d 0x1e4c0a58a16817f 0x1f341e880bf00da 0x18c2058021004e) (w 0x2b943f886d080db 0x134c50a818f00d2 0x1d8418c83170f26 0x102c3f185a10e36))) (q (q (w 0xa4398821b0612 0xb5c542406d80da 0x52e50984d2817f 0x173a0bec4810481) (w 0x116c18241eb8316 0x1f8c2d087e8841b 0x88601088c88437 0x161c3a180270435)) (q (w 0x1cc43c982210f32 0x9a410dc0211392 0x272438d81a30cf6 0x1c6c0c4821b0042) (w 0x68c25141898436 0x169210dc1890e36 0x55414088fb02fa 0x1c6c0e8806d0ede)))) (q (q (q (w 0x29bc137417d8312 0x62438d81d10436 0x97c13f417d82fa 0x5f40c4821b017e) (w 0x2fe38d8189039a 0x86e14688030999 0xa4c1af83310091 0x86c4f88417082a)) (q (w 0x1b43b781890042 0x1c6c0e680bf02fa 0x1dbc05f81550312 0x5d438d404980da) (w 0xa5c2248792817f 0xe2c43383750b0e 0x2d4451e87990da2 0x10b4036876f004e))) (q (q (w 0x204c39880d30092 0x70c03480df0b6e 0x84014871b017e 0x3c4037404980c6) (w 0x2fe0108027127a 0x1bb401080270189 0x1b4435980c10ec2 0x1dbc0aa815b02ba)) (q (w 0x316184878d00da 0xde43cc85f50f25 0x9a420a898f14ee 0x1243c28021101e) (w 0x1dbc140821f04fe 0x21d206fc71b00da 0x5f63e38527089e 0x40c36885c30ec1))))) (q (q (q (q (w 0x1e141bc817d0f32 0xa6c140821f0092 0x1e4c4c284ce82fb 0x10541dc82f51156) (w 0xa6c3e0868302fa 0x9fc12d80df0f36 0x1b43b78021018a 0x2cb2062c0630f1a)) (q (w 0xfc430a835d114e 0x1b4435980c1017e 0x5540ad815d0dda 0x1dbc010828d082e) (w 0x1c6c0e884d300da 0x203c47f40df818a 0x74426880df0826 0x1b43b780210e36))) (q (q (w 0x56c24a40df818a 0x1bb43cd83d30b42 0x106420984ef101e 0x314036876f0042) (w 0xd620bec0df0f26 0x22ac12d8a4d145a 0xa6c3e086570d06 0xee4407840d0f36)) (q (w 0x1e34036876f0e36 0x5f60be80df0f26 0x8401380f31279 0x6a606081a88313) (w 0x9c0ad815d0da2 0x5f420b80df0092 0x84036876f018a 0x37e295857e818b)))) (q (q (q (w 0xa4414781d10159 0x1bb406080be815b 0x106445681550d66 0x8411285f506f2) (w 0x1243c2806d0ede 0x2c4a05fc1c7018a 0x25143b0417d82b6 0x9c45686b30182)) (q (w 0x314147817d0da2 0x886010806d0ede 0x195c3cc80bf0685 0x12405687930f82) (w 0xa3c0be86d10e36 0x84036876f018a 0x2b445a8220815b 0x1b43b780c5051e))) (q (q (w 0x1acc0398a50815b 0x2b4184832f0ec2 0x1243c2806d0ede 0x2b63f18805018a) (w 0x1e3402484530f09 0x1d8418487e3100a 0xf845a586ec817f 0x1dbc147817d0da2)) (q (w 0x1bb2110c02100da 0x105c0aa83f70312 0xa3c05f817d040a 0x84036876f018a) (w 0x1f7c05680bf0442 0x1d82056c0c50af6 0x2d2c2da8845123e 0x6260e88868817f))))))))) (q (q (q (q (q (q (q (q (w 0x157c3cc85870f26 0xfc4010871b0832 0x1aa2110c06d0ede 0x16dc209881306f2) (w 0x12405f8b4b0772 0x3040aa86ed0f1a 0x1dbc147817d0da2 0x2fe110802100da)) (q (w 0xcbc02480270351 0x161c3cc81170da2 0x31405f832d0f26 0x1b43b780ad0042) (w 0xa7c5b186d0815b 0x9c2c38799022e 0xc2402487850042 0x1acc3b0832d0f26))) (q (q (w 0x2fe036876f065e 0x1e4c02482290f09 0x1acc3b0832d00e6 0x2fc036876f065e) (w 0x1c6c0fe80b8817f 0x124215806d0ede 0x6a61348446818b 0x1c6a0fec1dd08a9)) (q (w 0x6a605680c50352 0x30401080271279 0xee452b848c8443 0x22d40d88413032a) (w 0x211411085870f32 0x1bb44e980f10b6a 0x1d0c0ad81550da2 0x8401387930352)))) (q (q (q (w 0x124215806d0ede 0x6a605f828f015a 0xa4450384af13a9 0x1b405c876e8443) (w 0x45408886288173 0xe7c295411187d2 0x2e42bf81110826 0x1dbc01081a90442)) (q (w 0x2b4102804900da 0x200a088c0bf0e36 0x1b43b780210312 0x17d208ac1110e36) (w 0x1b441bc8189844a 0x29f43cc817d0832 0x2fc08881150f26 0x1b43b78021051e))) (q (q (w 0x8aa05fc0490f0a 0x1acc11e80c100de 0x57405c86d10dda 0x84013815b02aa) (w 0x1c6c0e8806d0ede 0x37a037c57b0fbe 0x14b402482050042 0x1d0c57d86ec8173)) (q (w 0x45c36889cb0086 0x724010806d0ede 0x1bc06240df8e36 0x1f7c06f8063131e) (w 0x2e43cc80ad0af6 0x65412d85f280c7 0x6fc3a186ed1462 0x1b4438d89cb0086))))) (q (q (q (q (w 0x84036876f022e 0x1674107816b0392 0x37c36885b7018e 0x1c6c03183f1022e) (w 0x1dbc05c87990042 0xcd4209404380da 0x1be40782ed116a 0x1dbc01083a70989)) (q (w 0x151433f40c580da 0x1d0c0d880c5116a 0x176c03781950346 0x16410f857f101e) (w 0x1e64031804307e2 0x1c6c05680bf0172 0x1b43b78021004e 0x8625480490856))) (q (q (w 0x4d2013c13f093d 0x554140404381f6 0x16628082c28093 0x13e2031c1d110e9) (w 0x24c2036c36106aa 0x107c582406f9272 0x82c1998244815b 0x2e60f185d90b46)) (q (w 0x2fe1dd83bd1051 0x3161de830b07e9 0x162c369815f0d9d 0x37e2c286d50b12) (w 0x44621682410a31 0x248418485cd0b95 0x14540c784cf09a6 0x8dc13f813703de)))) (q (q (q (w 0x944077806904f6 0x4561348a2b11b6 0x1dc435a88d70f29 0x1ebc42689ef1172) (w 0x5f63d3862d0b6e 0x6a6256828f0bd5 0xed40b682cd05a5 0x1df4583829d166e)) (q (w 0xddc1c589ed0e0a 0x203c14b82ad06ea 0x6a448083b908da 0x5f400c817b0c5e) (w 0x145427f818f043e 0x28ac08a896b031a 0x16d4422827b046e 0x4b42db88130f5e))) (q (q (w 0x3bc134827f026e 0x4b601483f700d2 0x4b40ae884d01b5 0x454077806904fe) (w 0xfdc134827b046e 0x161c06d412d8052 0x45409686cf0da6 0x9a413d823701de)) (q (w 0x456034802907ee 0x15fc3dc80190e4d 0x1cbc27f84e90636 0x9ec10f802912d6) (w 0x4b6134827f026e 0x1124342829f0c25 0x27b439986a3025a 0x77430e82370f3e)))))) (q (q (q (q (q (w 0x9ec10f827f026e 0x7c301802904d2 0x20c40ee87ef0c36 0x4dc10f8069022a) (w 0x236c0d08a2b04fe 0x70c014826904f6 0x456134827b0306 0x4b635180730e49)) (q (w 0x5b635a80730ec5 0x9a413d82350229 0x641f5417d8392 0x68c08841a98afe) (w 0x72401489cb0cf6 0x6a2088c26902fa 0x7244e581110a56 0x4c088c17d0052))) (q (q (w 0x1cbc2c5872682fb 0x37e06f86c68353 0x6c635a81430ee1 0xe620f7c8ed0b81) (w 0x188c3b242058b16 0x1cbc2c387328417 0x5ec01042218052 0x1b542c086d28457)) (q (w 0x816102876a84a3 0xa439385850e69 0x1cd42c0873284bf 0x105c1ee8030851b) (w 0x4ec23240319352 0xa6e30680ab015e 0x1d12146c0290519 0x1d1a14ec7390b12)))) (q (q (q (w 0xd6a159c7390b0a 0x7d40598511168a 0x2134558826903e6 0x16043c340b38052) (w 0x16043c741f38f12 0x162c39c41f58f22 0x162c37142c38e82 0x643ed42cd8dd6)) (q (w 0xb5e4038ad885a7 0x5742af8a95072d 0x14445a242dd8032 0x78c16b42e3907a) (w 0x2ac11080af079e 0x1d042c1874685af 0xcc1dc8aa885eb 0xc4e2c386ce8067))) (q (q (w 0x1b4a18cc3371389 0x75c51e43138626 0xcce0788066865b 0x3ec069833f0065) (w 0x1bba019c7e90b6a 0x29da1a1c6e30b12 0x4c426883702fa 0x5ec0d68b1c86ab)) (q (w 0x16e42d080210ffa 0x304492806905ae 0x2ac1e781c3032a 0x23ec1108313015e) (w 0xfb40148a770306 0x56c09b827b0032 0x4c13f815502ba 0x4c0e4817d06aa))))) (q (q (q (q (w 0x6b45188012835b 0xb5e0348464835b 0x223c0ca854f142a 0xb0c42684870916) (w 0x96c1ee82ef05d6 0x15bc2b6801304d2 0xbae0d68273026e 0x223c2a7862b1501)) (q (w 0xd56232829c85df 0x6b4134825b0032 0xd521acc069026e 0x1a40d6826904b6) (w 0xf6404d829a86ab 0x9a4136825b06aa 0x121c1778069026e 0x15b42b7827305d6))) (q (q (w 0x26e0ca8053035a 0x9cc0098a130a35 0x8641664355835a 0x121430b83550586) (w 0x9a4136825b0592 0x57c0ca81ad0772 0x15b417784868433 0xbac0d682730ade)) (q (w 0x24ba10cc09b0432 0xbae009884d142a 0x97403980370b69 0x2bc306831301ea) (w 0x2a140fc829b0156 0x640ad840f0afe 0x65404d821905d6 0x9a4136825b0052)))) (q (q (q (w 0x4dc0d683b908e2 0x704029848a806f 0x14e0d680130ade 0x96c17582d70539) (w 0x176c0ca813704d2 0x9cc02980370026 0x17cc166409b835a 0x37c04d815f0586)) (q (w 0x65401b85db02ae 0x9b412d827300a6 0xde00981ad04d2 0x1a414d4053931e) (w 0x23ec01881c3032a 0x9a4136825b0306 0xf640d680370502 0xc602980130032))) (q (q (w 0x6b41348a770025 0xc601b82810062 0x14c0188a771099 0x9a400980370502) (w 0x13940104031835a 0x3d433184870afe 0xa7412d82c506b2 0xa442881ad04d2)) (q (w 0x223427f884d094a 0x246c0ca8343109a 0x2a1453b892f0502 0x9a413682eb109a) (w 0xde0d680130062 0x22fc57680a507cd 0x27fc2b84053806e 0x12ec25c805c8137))))))) (q (q (q (q (q (q (w 0xeda02dc43f00b6 0x123427d82c9066e 0x26c2b5805b083a 0x2c1c112877d0f2a) (w 0x6fc0e0816b00d2 0x77c0ca8b371536 0x14940b281dd03c2 0x16bc01082470492)) (q (w 0x17744228813115e 0x16d42db85b900ce 0x183406089d301e2 0x7e412d813702ba) (w 0x2ac01480190afe 0xc4c13480af04da 0xc401b8a3d00a6 0x178a018c013035a))) (q (q (w 0x23ec0ca82490846 0xc4c018828101ea 0x7e402980ab015e 0xdc00c8a3d0afe) (w 0x9a4136825b0052 0x178a018c1ad0026 0x6fc0ca82450c62 0x4c4c7813704b6)) (q (w 0x840f18069035a 0x276a01bc0310a3e 0xbb42b58555116a 0xdc0dd81850912) (w 0x6b411b898f04da 0xde018888f0026 0x16e43fe8b170e6d 0x1cf408b81230266)))) (q (q (q (w 0xdc16187410d4a 0x263c09b815f04d2 0x1a4290857d035a 0x15ac53540378062) (w 0x6fc24482ed030a 0x1c840788467032a 0x9a401480370352 0x4c0d6823702be)) (q (w 0xde0348031111e 0xdc36d80330db9 0x263c09b826904da 0x147c0108029035a) (w 0xccc4e940338062 0xb0c16680df07ee 0xa42ed81570352 0x6b4134826d0026))) (q (q (w 0x14e0398b16806f 0x16e43fe805b8e6e 0x9b408b884716b6 0x1d04290857d026e) (w 0x65406985910d4a 0xcc0e1816b0382 0x8401b826904b6 0x4c4c782370a3e)) (q (w 0xb0c018815f035a 0x9a412d80d30b22 0x7040ca81c302d6 0x147c01080370066) (w 0x57c0d6898f046e 0x1afa02ec0130062 0x6a439081170ca2 0xcc0e0819500ba))))) (q (q (q (q (w 0x15f428f8021006e 0x9a4136825b0052 0xc411b898f02be 0x8ca019c013035a) (w 0xa40d4898f026e 0xb0c13682cd01e2 0x57c00c81ad04d2 0x840ca82d4806f)) (q (w 0xdc2f188970492 0x6a416182cd01e2 0x8dc019857f0032 0x96c014803102be) (w 0x4c0d6826904da 0x20ea018c0130392 0x4c389816b01f6 0xc40d6826904b6))) (q (q (w 0x34c01081e31636 0x17ec58e403385a6 0x1d8a01bcb370c1a 0x1ff432d8a4b0a72) (w 0x2c1c2db85b91026 0x1a418480fb0bca 0x246c0e0816b09a6 0x28ec1fb8031037e)) (q (w 0xa0409b8029006e 0x5ec19b85db1636 0xde00980330032 0xfdc01b819508d1) (w 0x28ec0d6825b0052 0x26d458d8281026e 0x4c01881ad04d2 0x6b413489b4806f)))) (q (q (q (w 0x5a02ec0310026 0x8943be88c1054a 0x2a6c0b58069160e 0x66c0cb81bf0382) (w 0x204c1248247032a 0x4bc2da85b70bba 0xc4c30680d301e2 0x96c0558b25166e)) (q (w 0x640bd81ad04da 0xa0409b85db0062 0x4c0198a3d00ba 0x77441d40179636) (w 0x1c4c27d816b01f6 0x2cb426783f70ad6 0x5ec2148037002e 0x6b4134825b0052))) (q (q (w 0x4c51e80190062 0x5d429540179636 0x4c014857f0e26 0x6401881ad04d2) (w 0x5e00b8b1b0066 0x65c04e82030b7d 0x137c21880150336 0x11e413c828709c6)) (q (w 0x224c43885ad0886 0x20ec2f085df0fa2 0x123c12d88970e2e 0x81420f81e302d6) (w 0x133c389817510be 0xc4134884d165a 0x5c0d680131636 0x14dc07886ee8067)))))) (q (q (q (q (q (w 0x6b413687d10b5a 0x80c2cd82c6806f 0x65c1a684350a5e 0x91427184df02c6) (w 0x155c01b85e10cca 0xde20f81ad04b6 0x19a423b83af09c5 0xcc01b80b90c9e)) (q (w 0x81412d81e3083e 0x5d442f816b091e 0x213459684cf0e26 0x4c58d803104d2) (w 0xd0a019c017035a 0x6b4136801701e2 0xa943be88c0806f 0x65c32d83770a72))) (q (q (w 0x92414383370336 0x1774323881309f6 0x2c1c2da85b703ba 0xdc06985e51076) (w 0x5d442f80330042 0x15ac389816b1432 0xa042678137091e 0x4c4268a77165a)) (q (w 0x2c6c0d6826904b6 0xce0188017040a 0x263c09b825b06c5 0x2cc17180211636) (w 0x6b4019801702be 0x57c16680f10062 0x6b413680170066 0x21440af81a8802f)))) (q (q (q (w 0x7e42bf40338052 0xcc00c802902be 0x1760298724806f 0x16e434487fd0e56) (w 0x1afc2f989d9032a 0x88416e86a301e2 0xcc51e80370e5e 0xa400b86db0392)) (q (w 0x6b4136825b0026 0x1d0402d873c802f 0x7244c7815d0d4a 0x5c0af82c30026) (w 0x16e43fe81ad04d2 0x7240188a668067 0xde00981ad04d2 0xdc019849f0e6d))) (q (q (w 0x34c0ae86a5026e 0xb0c00981c9131e 0xa400b872102be 0x4ca019c1ad04d2) (w 0x1cc0b580d31022 0x4dc11287370e26 0x28f414086a50d82 0xa743a28a77078a)) (q (w 0x1c840e48033015e 0x6b41348031002e 0x7ca00bc0130052 0x10240bd85ff053e) (w 0x28fc26980210612 0x55443f821f031e 0x4fc14680d3008a 0x7444258a3d04a2))))) (q (q (q (q (w 0xc600b80131566 0x23ec12d81951315 0x2acc0e8828104fe 0xce00b80450026) (w 0x5741e480310415 0x177400b884b0066 0xc62db859d0b6a 0x5fc019c98510e9)) (q (w 0x5c559803783a2 0x7f410840458026 0x68c0b5801d00aa 0x1674031899f1112) (w 0x2acc0e880d30b6e 0x1140ae828d0026 0x11600b884b0062 0x113c2db88af1339))) (q (q (w 0x2acc022846103e6 0xb3c183405b802e 0x191c02d8a290876 0x7cc2dc87fd0b6a) (w 0x7d40ca8a1500d2 0x744230891b0346 0xc400980451566 0xc600b820b002e)) (q (w 0x176c09b8a970791 0x744425828d0502 0x82c01880131566 0x34c0134045802e) (w 0x63c26983310792 0x944018820b008a 0x744146884b147a 0xc600980171566)))) (q (q (q (w 0x28da022c7db0041 0x8dc04480cd111e 0x5c48d84d3142e 0x7040df801d0062) (w 0xc44bc801303a2 0x16c2f7828080b7 0x8dc0184063802e 0x26e053826e80cf)) (q (w 0x4c014806704f6 0x2ac403181550062 0x4c0e4801700b6 0x5c2f7803480b7) (w 0x18c0aa809a80c7 0x4c55880310052 0x4c0188a31002e 0x7444c7803080c7))) (q (q (w 0x117403140678026 0x27942c8409b8062 0x9142f185a108b2 0x74402d819503c6) (w 0x97c06981370026 0x5c018806710aa 0x19c0f482b280cf 0x9ec12d809b0042)) (q (w 0x74402d8017046e 0xc403188550026 0x16c00b81e880c7 0x26e018801303a2) (w 0x147c00b82371541 0x17cc17a409d8062 0x96c0aa80a701aa 0x654009827b0502)))))))) (q (q (q (q (q (w 0xe8c42b802900b6 0x5c01880631562 0x27400b805b8bde 0x19c15940639636) (w 0x8dc13d825b0136 0x84018801710aa 0x72400b805b00c6 0xc63f380178026)) (q (w 0x5c026405b8bca 0x34c410849e809b 0x1ad413386ef0276 0xb040b5818110c2) (w 0x233c39982570ec6 0x1e3a031c25903ba 0x2912033c0171382 0x96403187ef0392))) (q (q (w 0x18c01481f680c7 0x270a04dc6d9000a 0x156c3ca803f039a 0x1c143be8753015a) (w 0x774406887109be 0x224c20f82cf08ee 0x247a01fc0171226 0x9ac2b886ef0772)) (q (w 0x11dc247803f0f3a 0x189404d8763059e 0x13fc48988930fc6 0x843c3841f09be) (w 0x774406887100c6 0x227201fc78f002e 0x25dc164808b00d2 0x1d8c3f18805007e)))) (q (q (q (w 0x5c031842b0f0e 0xfc0318456807f 0x27bc2fc403f84b2 0xb943ce8771026e) (w 0x23ec13485db0502 0x18e0d181cf1456 0x196400d871503ed 0x23ec045825900fe)) (q (w 0x72c0ba818b096e 0x115c0d1803f0d12 0x1a240ba818b096e 0x13a00dc1a3007e) (w 0x68c00d86590392 0x28f4369401b80c6 0x1f403d8008807f 0x1e1c1a8802e809f))) (q (q (w 0x10b419e86430ce6 0x34c399808d0042 0x5407c858f1052 0x2f41838677052e) (w 0xc5418787fd0b42 0x244c3f1894507ca 0x1c143be875300ce 0xbe00b878f059e)) (q (w 0x1e5436981d10c11 0xbc18d8137027e 0x6c3b1806900ce 0x18e2dd8020805f) (w 0xa4304816f1699 0x72c3f185a1026e 0x1ee00b802f0d6a 0x20a4339834911d9))))) (q (q (q (q (w 0x5407c858f017e 0x1ff42d083070262 0x1f8c43383110616 0x1d4c03480671226) (w 0x1e3c16787050efa 0x13c04b87630036 0x5c03d802f0d6a 0xc1c1b7867280fb)) (q (w 0x1d8c16789130ffa 0x9ac19d407f802e 0x20a425983c30f3a 0x183c03f82e1064e) (w 0x1bbc2c9858f02a6 0x1bcc157801501f2 0x1ff42d083070262 0x19c48987e310ce))) (q (q (w 0xb3c382877d0ea6 0x25c35a87630f1e 0x1ec03e80170ee2 0x1a401786b5009e) (w 0xfc0d8401b8036 0x5c2017c6b5027e 0xc2420d83b90e32 0x76420e81950722)) (q (w 0x224c3fe8491160a 0x40a01fc0171226 0x249c096404f839e 0x1f62be817680f7) (w 0x1f8a03fc4050812 0x1f3c525408d802e 0x1e2c04187968137 0x5c3ee409d802e)))) (q (q (w 0x29e00b8866814b 0x254c0098b0313d1 0x5c3f185a116b6 0xbc225889e8157) (w 0x2314138818f0306 0x8d403f84090afa 0xdcc14b829f0156 0x204c463802306ee)) (w 0xbe00b807f101a 0x15cc02984270e1d 0x34c39786a3025a 0x157))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(9,174),(11,129),(12,16980386015),(13,1116995523670302840),(16,1982578),(17,131956496654414),(18,1094503917638443208),(19,1288072925815160849),(20,183),(21,940939013525417482116043071517),(22,1108019665061036244),(23,4564094346159927141360138581590038),(24,287),(25,1135039612953428128),(26,1507488),(27,1135039609799303328),(30,117570803266390011985125382),(31,4929182674110618491742973124763727),(33,157234122375182),(34,16711925874),(35,6936818015221639438428),(36,123707407597725),(37,6494024117452704669832),(38,9596829718),(39,1121492525221355665),(40,96768768434215),(41,1504264404861575185),(42,6494042137349443420294),(43,702645112874147868),(44,4612231017211802509372),(45,3691249690),(46,12323244758499481534481),(47,1540297597712261145),(49,842266599142613106),(50,544988887132012576),(51,9150638968848809320462),(54,1108019113828720818),(55,576519581544865862),(56,11437526291493953937430),(60,193138594659002634868287946758),(61,11437801060000699039759),(62,136904164704416),(63,136904298979537),(65,576529479498555471),(66,235849203761166),(67,1040455773703233702),(69,129205167054990),(70,428),(72,16617317561419301641822431885672923142),(74,12282110094),(77,100953940049972714617307215),(78,9298240005710761820239),(79,282270278373146871828672757766),(80,2028471242300489109506482273075206),(81,100067436838928),(82,62129386946608),(83,2147663886),(84,576514084792041504),(85,6774926519022675434833499910692887),(88,14228807835),(90,15772115086),(91,414376247842521110),(93,12766687193307663761441),(95,14315123814493904764994),(98,12987084341976047935565),(107,1286297),(108,9298240006267967611082),(109,70370489188366),(110,13577366650333038239821),(112,15101001873),(116,316942876781513336416477904925),(117,14832722058),(118,136903761952921),(126,1504253408134668358),(128,188024609194009),(130,3408000),(131,1108012515215220902),(132,129207784398986),(133,1908878),(134,131953878499355),(135,12617900192),(136,16980074671),(137,1288158698593845270),(138,9335146978822633939096),(140,12766687287315035013139),(141,76171514222288359344644211),(142,1288131758478589966),(143,235850747658262),(144,12617752721),(146,819734305608826906),(149,1121531563320475856),(150,100065222246415),(162,1099011915513651410),(165,1085481871218172046),(172,1135039063265132731),(175,16980582641),(180,1819509228529090594),(182,136349106503695),(183,102816082534545),(184,1099011914909606109),(185,11812323463),(188,1693423836756484184),(190,2072763),(191,1085496715363344544),(196,4464621029226359218201),(201,1450129),(204,129205167079578),(206,19949416044135956002979846),(207,1819512526527094794),(210,1058442681200550027),(211,13577366650333038387277),(219,132506721845329),(220,4237315833064222388369022851401518292576829506),(222,792729753094307879),(226,1612345848116297801),(233,1085463728604979342),(236,576520133112619050),(242,9003105586046356021395),(243,1117015865373171770),(245,135255433986225),(246,12987084355170791555104),(247,5030592233854947294677444023697440),(248,8929066404873044705419),(253,9150287690829002579996),(256,123315045737121698873409602),(259,9298244509318174605513),(260,576523981134954575),(262,12323217768236255404102),(265,1585329197751664657),(266,1666400589724934194),(267,1085491220153868441),(269,72846082666535202197864605),(270,128101694832662),(275,30225248662413102389936152),(276,4722875446257688649742),(277,15503966322),(278,136904701427887),(280,1585335794821431328),(281,235848935407642),(287,1013406684926845070),(288,132506655146159),(289,102815746990234),(293,1932144306169315342),(297,96218677125135),(306,199027308748835),(314,8634112124784478904334),(316,199018853261347),(321,101166882226237),(337,1094503917571219660),(339,9335142501614574313625),(341,11409694735),(349,68727597703248),(351,1121531561172869304),(366,139104932864145),(367,139103321661585),(371,129661279064764051601571852),(372,129758144512209),(374,129207784546474),(377,53198639723788536736989320),(379,7342856267819662037427588050796586),(380,4722884429266077171738),(390,576529478961504335),(396,235859404849174),(398,174245177351909006016041879820547385737248),(399,41875732796355807495243333383950147737),(401,8633913992243559088167),(402,24832262245),(404,86446497957022803459268662),(405,123707407597713),(406,16175079577),(421,66526963794000),(423,12766200841383090503706),(427,1108019114164265138),(434,133606435250374),(435,10552672619532743835680),(440,1540357528612438098),(458,871585959133813122043715788832),(462,282272998751415932072799461382),(467,1013431976714764445),(473,1108012517094269094),(486,10737918009),(489,28723617905),(491,123155772538913),(497,15052993577442018426946),(498,70373710495763),(500,138553297805468),(503,1010197761372883679792179970073),(507,12215058455),(508,9298244509317503516857),(509,12987084341975443939360),(512,8892344075503913009312),(520,576519583088377935),(528,194620672491619),(530,194621209395299),(535,12618117938603604172822),(537,309521584144435491191459954722),(546,1108013067185963217),(550,1108012517094113414),(556,157233854021646),(557,11812552719),(565,8590729241),(567,129207784399023),(574,6936831699055900621963643819474950),(575,70374650331158),(585,153825742750172195952898288657786420150278),(588,76171477315286115515269330),(591,1288072926284922897),(592,68725986951200),(593,132506654728362),(600,96768768606350),(603,1094503917638443174),(611,1094503917571096746),(613,1823994135250690054),(614,123709890822301),(620,1253521),(624,131948911665167),(627,576493741612023834),(630,576493191587692569),(633,1080951881767714832),(638,13355960682153647923242),(642,108207716328554185647472710),(645,9335065933272942092441),(652,9335169527061636006076),(657,563003285641101341),(660,1040432681274720431),(665,1090000314990715025),(678,16174629030),(684,12617752729),(686,1135039063265132753),(688,1035951069798907937),(697,12323478983611712454670),(701,3539072),(710,1035951071342411809),(711,14351864145614343323654),(713,14647012050793696149510),(714,9298276032309361516649),(715,14942159955973048975366),(716,15089733908562725388294),(718,3449143),(719,9187491980680044454033),(720,3514655),(721,3547451),(723,1540294301392166934),(729,38689205310393581574504470),(734,139098959618201),(736,74961665777190734366769202),(738,16309272759),(739,1666430276136091730),(740,1094478076094660755),(744,1135043453593067613),(745,576529478290202656),(747,12322933991431280402446),(748,3547447),(749,123707407589521),(754,157233854021658),(758,1974449),(760,14942313105852063088706),(762,544997684231733304),(763,15052993570294320398402),(766,136901748301977),(773,12766281934768450797660),(780,12482887707),(781,96768768483463),(786,3514715),(794,188024206589974),(797,190223229730842),(798,508960090113040416),(799,1310873),(802,576505837582368838),(803,3416427),(804,188024206590022),(805,517962337806917646),(809,1359887),(810,247613398214211335395356106770),(812,9866182799),(813,188022394601527),(815,100066027552795),(816,3416435),(819,67706561197879582607540250),(822,103365838348433),(823,262466865186225991416331493382),(825,576519582350196815),(827,1288072926284955665),(828,9298240005718076555306),(830,70374918864922),(832,104584406303642404625440801),(835,76171292834334579537576138),(837,576524531696156754),(838,74961702850853658038632600),(842,576517383058481174),(844,222108463186019),(848,6863008534123608916000),(854,203417369329699),(865,1666395091227172914),(868,138544975421518),(904,11745304609),(911,626471714886888559583406825617),(932,8892344074953888759965),(976,196819561537571),(977,247613398214211335395356139526),(980,9150621011627119288416),(981,157234122457110),(983,3449209),(984,123157785346075),(987,38689869415704834083127318),(989,1558308694733742091),(990,126456320278555),(991,123155504037921),(992,3383424),(993,72544183072845150305247286),(994,1108019114164330709),(995,576527279736946744),(996,12483526683),(998,576514084523606048),(1000,3481959),(1001,4722884455657577693222),(1004,119311240405195),(1007,3547423),(1009,3506304),(1010,576491542320398358),(1012,157234122645536),(1014,576527279267119136),(1015,1094477525801844870),(1016,1288082823433101326),(1019,103914385932346),(1020,1139513522008596634),(1021,3514721),(1022,3481935),(1023,576517382521610254),(1025,8892344075504450085024),(1026,3514703),(1028,15772115115),(1029,1135009373028090012),(1030,3440768),(1031,139103322218696),(1033,3449175),(1034,1515690),(1037,4722911482201734832153),(1038,252231819058216986),(1041,1117015865104736310),(1042,3416445),(1044,14315123807345938333762),(1047,136904701657304),(1050,1062978718233223343),(1051,132503769120943),(1055,1094504467595583658),(1056,8892344075504718160017),(1058,3416411),(1069,13208413754460270542886),(1070,123155772080155),(1077,132503500464273),(1078,138553498763357),(1079,138554573168849),(1080,3449203),(1082,1135039612953886896),(1083,1135039612953501872),(1084,1892519),(1085,2028448957264014187361744988487686),(1087,1135039609732268188),(1088,14020088512500852293692),(1089,12322934001327489499150),(1090,129207784136843),(1097,3481963),(1098,1392782),(1103,1035911485299933273),(1109,14020088508102268911676),(1110,1013431976446206097),(1111,3449191),(1112,16175169744),(1115,76171514222288910174322900),(1117,136905372811440),(1122,1540256),(1123,132506252378321),(1124,16711999710),(1125,1013431976446238880),(1126,9150598492535645274264),(1128,1013431976714641568),(1129,842269349062525062),(1130,14564253830),(1132,6936818041062713081990),(1133,846779546095444138),(1135,576514084523188246),(1136,157232310468633),(1137,247613398214211335395356065798),(1138,15503646887),(1140,576527280542253112),(1141,563016481593032760),(1142,576514084792107040),(1143,30226207992195121533763590),(1144,15637807274),(1145,83571004612686),(1149,12416573610),(1153,102266795671575),(1157,12765561274708250542095),(1158,101716571013262),(1159,157233854021661),(1160,563016481593065532),(1161,3473536),(1162,131947905556497),(1163,576527276448301081),(1164,9298172445125053251740),(1166,123709622419609),(1168,1085495068646342832),(1169,38689205292379183065022478),(1171,170428060852262),(1172,85772108693537),(1173,1558314197057093658),(1175,1139543212648366256),(1178,135255434215622),(1180,2744448),(1181,576504187979350030),(1182,70370891874326),(1184,13208413754460270772294),(1185,1504261104783187982),(1190,68010268631032906560807060),(1193,70372703862806),(1194,12987052816778052313120),(1197,1540287703315791951),(1199,30226208005707572233650182),(1200,3514711),(1201,12550643865),(1202,139100570230937),(1203,70374650331191),(1204,1288072925882269703),(1206,123623216890462264228954122),(1208,190221686227003),(1210,112163810771143),(1213,2028448958170856148560897942634506),(1216,170428060852274),(1217,1108013067185963208),(1220,1013431975707648145),(1221,172627352576042),(1222,1558314197728223261),(1224,76171477328801312108347602),(1225,1108012517094400166),(1227,129758144512204),(1228,102816283861146),(1230,1612345848116142118),(1236,123709286916241),(1238,12617777209),(1239,12987016787981905813536),(1242,128655344214191),(1243,70376462450714),(1245,139100771778736),(1246,9298244509318174744777),(1247,576504738070741006),(1252,15503966391),(1255,247613398214211334845600251910),(1259,1558304301116940314),(1260,157231907807249),(1267,116562394153159),(1268,1116994972370542650),(1270,1116992773347287094),(1271,136354475475033),(1274,139100771664026),(1277,1094504467595583690),(1278,131955691233424),(1280,16617053865335653605904364093481017350),(1284,1135035757279961163),(1285,1053925882802741337),(1290,15637799054),(1291,1135044011470176432),(1293,1080963972637270070),(1294,224308023345251),(1295,138553901154375),(1296,14020088512500852023325),(1298,9150639029324163661929),(1300,1630361895557521450),(1306,15503581354),(1308,62476251402708055010567875212901515298),(1309,123707407597721),(1310,15100936345),(1311,11437499272096421175318),(1313,70372703862798),(1315,16711999704),(1319,123707676024977),(1320,1504258905759932430),(1325,1914089222441812010),(1326,1121531563521876121),(1328,8302034751044568981649),(1329,1013431972486389905),(1330,96768768655375),(1332,2213875024314650247182),(1334,14351864157160289263626),(1340,13872496542763753201720),(1341,104580938887724695827374139),(1346,1139543212648169648),(1348,190221686292539),(1350,576519582752784426),(1358,11812520078),(1359,3288653839),(1362,11745239175),(1363,157239759790112),(1364,414376249654509590),(1375,131951865233435),(1376,9298240005718076661856),(1378,576514083785015322),(1379,102266795638811),(1380,1121528813333446809),(1382,4722884429816101527578),(1383,1612345298024783910),(1385,1666395090622832695),(1386,1135035756072149085),(1392,85771571437601),(1393,837748700830187535),(1394,132503500431505),(1395,16711540896),(1399,11745362073),(1400,136351925075995),(1401,1135039063197065294),(1409,11745337497),(1410,13356005721448725102671),(1412,614090803336760236348923904144),(1413,12349464736),(1420,1053925883809448025),(1421,177),(1425,12550668445),(1428,1080949682677350433),(1430,1053970418393022639),(1437,1932103070188691482),(1439,1008909682369298465),(1443,85772108152865),(1446,10552654602935479763064),(1449,8633859946850014077069),(1453,1288131758478589974),(1456,129205166981262),(1458,129758144315579),(1460,188024206442518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f94390812d0085 0xbc19b84f903ba 0x1f8c2d088050156 0x231c01180290612) (w 0x6403f851d005a 0xd400b821f0afa 0x102401a402f8812 0x112c14b8b688157)) (q (w 0x8d40c7818307ee 0x1c82056c0290afa 0x10e107807b0086 0x8421580ad0155) (w 0x5c4068813005e 0x34c096857280f7 0xecc32982748157 0x15f410f804302d6))) (q (q (w 0x1684406859d0046 0x21bc03d82e90156 0x643f18805118e 0x10e00b83090052) (w 0x11142ca80831449 0xa040e384c3089e 0x1ec174809d0086 0xc242be87c10cae)) (q (w 0x231c437802300fe 0xbc01080190812 0x1164563402f802e 0x5c3f185a1024a) (w 0x1bd439488e28087 0x3ec09a811901a6 0x34c3d180da80f7 0x1ec390873b0dee)))) (q (q (q (w 0xc1418182990542 0x1684406881300e6 0x5c3f18625100a 0x276419686c480f7) (w 0xd1c184807b0c32 0x1f8c2d0802f13fa 0x12c203dc0170052 0x36c034801303a2)) (q (w 0x1a9435180fb01a6 0xbc4fe802900f6 0xca017c0170812 0xfc010403383a2) (w 0x1024202808300f7 0x22c35740ad802e 0x4c01b86b1015a 0x1a9c017840900d2))) (q (q (w 0xdca057c0190d6e 0x2ce07b88e306fa 0x36c14c82a1075e 0x201405783050606) (w 0xc2440687e31026 0x1a9c355807f0d6a 0x5c35180d30d3e 0x102400c8036815f)) (q (w 0x5c3ff40b9805e 0x2e605c8012817b 0xbc00c886f16c9 0x3561be88e2819b) (w 0x26fc05c82c90199 0x5c18480af00e6 0x3361b280208173 0x4d43bb88ef0165))))) (q (q (q (q (w 0xa6415082d10596 0xc0c055894304ca 0x16844028893060a 0x20343f189131026) (w 0x1fc18480b900ce 0x19e00b80af00e6 0xbc20480370025 0xbe03380190046)) (q (w 0x7ec37540378052 0x165c265811880cf 0x6540ec84250c6e 0x59c03a807708b6) (w 0x9d2057c0170516 0x8c18480190aba 0x2ce00b80370662 0x15743c184110f15))) (q (q (w 0xc2405781c70982 0x203440987c10cae 0x1f8c05986250b42 0x6401b83310046) (w 0xfc3c140af802e 0xc2400c84110f12 0xcc40118409080a 0x1e2a01fc017006e)) (q (w 0x123c05740b9944a 0xfc05c80af85d2 0x1fc2be844f088a 0x37e26b80370662) (w 0x1102057c4d7015d 0x29414f88af153e 0x9d43c58781101a 0x8c184803f015e)))) (q (q (q (w 0x5c06f80370662 0x6140438012807f 0xfe2be803f088a 0xdc19880190ab9) (w 0x2e44ce8780815f 0x5c16782f681bf 0x37c54f80a48207 0xc2405981030172)) (q (w 0x224c40688af00fe 0x84057809d1226 0x6401b83310046 0x21c5a940b9802e) (w 0x62c047804b05e6 0x6440c282a9003e 0x65405c8445126a 0xdc19784090afa))) (q (q (w 0x62c106401f815e 0x15f42228935052e 0xdc19880230612 0x29423a8a24810f) (w 0x2e422d81c70982 0x27400f80870166 0x1f8c32b8805015e 0x6401f80210f82)) (q (w 0xcc4011807f0612 0x1a2a00fc017006e 0xfe00b833f0a02 0x1cb448b84d90d99) (w 0x841ab81dd0052 0x1e3c3c889a9007e 0x7c01b807f0afa 0xaaa043c0170032)))))) (q (q (q (q (q (w 0xc244a18a29032a 0x7c01b83310046 0x2bc04389131126 0x7e00b8939002e) (w 0x257c47780750605 0xeda043c2a10532 0x462047c0f905a2 0x6d403040a581ee)) (q (w 0x159c17384c101e6 0x16ac1e3849b076a 0x1d42cc85930bee 0x1dd405288e30606) (w 0x8421387830dfa 0x204c2d088050c4a 0x1f8c01f86570d06 0xa1420e87c1101a))) (q (q (w 0x5c1508299053e 0x166410083b080c3 0x1894052808f11c6 0x20343f188130b42) (w 0x1e1c2138021067e 0xa84030877d0e0a 0x5c142829f0532 0x23e12d8a4e80c3)) (q (w 0xdc3a280fb0492 0x250439e40af80fe 0x23c01b40b38e82 0x8421380b31316) (w 0x22bc2d180af007e 0x20d420e880d0af6 0x4c437848b032a 0xd1c03083010592)))) (q (q (q (w 0xcc4011801f1352 0xc2403f80370102 0x14a2030c0170032 0x107427181dd045e) (w 0x4c00f84270042 0x10743a38ad30e6a 0x109c010833f0032 0x40436a8533003e)) (q (w 0x21c42138021067e 0x204c03080130f3a 0x1fc3f18805101a 0x5c00c8037003e) (w 0x1e2450f843c8103 0x1843cb80810b2a 0x201440688af083a 0xdc198801f0fc6))) (q (q (w 0x18600b801900fe 0x238a040c21f0bb5 0xc044b3800b070e 0x23e00b82970552) (w 0x14f43e383870865 0x23c225844f097a 0x4c040892702d6 0x16844028625014a)) (q (w 0x195c33a859d1026 0x1e3c37f87770e9a 0x1cb43e0880d0fc6 0xd1c197857d015a) (w 0xdc19880231352 0x184214830900fe 0x1fe0148017003e 0xc0c05284971401))))) (q (q (q (q (w 0x224c14c82a108ee 0x204c2d088050c4a 0x1f8c489806f059e 0x1c043bc878b101a) (w 0xd1c20e807f0e9e 0xcc4011801f1352 0x5c0308309006e 0x11dc03a849280ff)) (q (w 0xa641508943014a 0x168440286251126 0x1f8c489806f1026 0x1e5c3c88a09101a) (w 0x1fc3bf87070eaa 0x26a41a3841d00c2 0xdc1988023003e 0x7e00b80190612))) (q (q (w 0x8201bc83f0041 0x13d401040618a3e 0x1fe27c802080df 0x82040c4270041) (w 0x135c216408f8fde 0x2be2788020815b 0x1502059c01707f9 0x5c29d40b9802e)) (q (w 0x40e00b84bc81bf 0x12fa08bc0170acd 0x5c2b14119802e 0x59600b85648247) (w 0x14aa0bbc5250041 0x144c010417b89ae 0x64626b842a831f 0x23b20cbc4d7116d)))) (q (q (q (w 0x2644010419b802e 0x6a62e280208347 0x259a0d6c0170fc9 0x126401041b1802e) (w 0x6fe00b86448377 0x23a20e3c0170f81 0x5c2bd41cb802e 0x77e00b880c839b)) (q (w 0x244a082c0170209 0x5c33941e1802e 0x7ce00b881a83d3 0x24f20fac7c50041) (w 0x5c01541f7802e 0x7e64fd80208057 0x822016c02d0041 0x5c3e641fb802e))) (q (q (w 0x806343802083fb 0x1f4a0f8c4d703e1 0x17240104203802e 0x7960f28020840b) (w 0x2a2012c0250041 0x5c2d940a9802e 0x82e26b85188413 0x82106c0171275)) (q (w 0x5c0bc4219898e 0x88600b88de82f3 0x2b120dcc0170371 0x5c273422f802e) (w 0x91e00b87b6848b 0x2b32128c01708d5 0x5c18e425d802e 0x99600b8a4284bf))))))) (q (q (q (q (q (q (w 0xe520a2c1450041 0x5c3e3426f802e 0x9d600b895284e3 0xfea143c0170cf9) (w 0x5c4db428b802e 0xa6600b82f8851b 0x8214dc01709d9 0x5c34a429d896e)) (q (w 0x20e00b8082854b 0x762154c0171519 0x5c07441d9802e 0xaae00b841081d3) (w 0x36a0f6c01703d9 0x5c23f40db802e 0xb0600b85d28567 0xa9a0b8c1710041))) (q (q (w 0x5c11442a789ae 0xb0e00b89228453 0x872092c0170249 0x5c2e0421d802e) (w 0xb1e00b86a0858b 0x11a165c0170ccd 0xa8c0104047802e 0xb3626b83248547)) (q (w 0xc7a169c01707dd 0x5c18642d589ae 0xb8e00b83e485af 0x82172c0170fd9) (w 0x5c062406d80da 0x8608a8020818b 0x106a00bc01703dd 0x2362017c415005e)))) (q (q (q (w 0x71c3414115840a 0xf2c59d808c83df 0x78420f8a5a840b 0xba63ad875d05cf) (w 0x1d0439c863d0e6d 0xbbe09e819a85d7 0xbba17ac3c10db5 0xbbe17a86db06f2)) (q (w 0xd3a17ac2df0d45 0x1c8407a83f7054e 0x2584312863502fa 0x1c9c36d8379011a) (w 0x56c1fb40f585de 0xbde1d183f685df 0xbe604689610c69 0x4f4291430586f2))) (q (q (w 0x1cd436d83790e4e 0xbde07a830505ee 0x2202183c0590e5d 0x98c113430b8796) (w 0x1ca4061830b04c2 0x71c34186db0dea 0x1cd417b873311d6 0x258431a837901ea)) (q (w 0x1c2207ac379011a 0x87c0aa82810392 0x89e07a837911d6 0xe8c130c3f705f1) (w 0x89e1bc82270e66 0x250a130c37904c1 0x1cb40968309100a 0xb7c285808d0e4a))))) (q (q (q (q (w 0x1cd400c8261054e 0x3d2113c0f5044e 0x1eec09840f58bfa 0xabc05f858f01f2) (w 0x32c06880650336 0x23431285a105f2 0xefc0be873480cb 0x3d439980650176)) (q (w 0x2344b086250c92 0xde439186f50e52 0x1afa05dc2270e4e 0x2ec13040f584a2) (w 0x9b433687088177 0x51c35186db04c3 0x4e436d41478292 0x51c39383e10293))) (q (q (w 0xbd439341478d7e 0x51c131c13d0276 0xa9c2de86da854f 0x1b6a0a3c137028e) (w 0x1afa130c26104c6 0x15d20a4c2610292 0x644c4826d0e3e 0x1afc0a481410e4e)) (q (w 0x5260a3813704c2 0x6448e80e71299 0x1afc393802f04fa 0x4dc09f814304da) (w 0x39e0a486a3028e 0x1b6a0a3caef0e11 0x52435180e70276 0x1afc26c86a281cf)))) (q (q (q (w 0x52636d81390276 0x4a0a3c137028d 0x63419542618e22 0xa9e0ee807e84c7) (w 0x1cb434083c7010d 0xa941ba872b028a 0x258431283f70202 0x1bd4394808d100a)) (q (w 0x51c35f80e70e6a 0xd74184822706f2 0x1ccc39289a906a6 0x52400f81370b3e) (w 0x1c84042808c810f 0x4dc13f83f704ce 0x24c03481470292 0x75409b8263010e))) (q (q (w 0x21e09f86a2810b 0x21604281470d7e 0x51c35f813f0145 0x133419780868127) (w 0x52409b84150832 0x5c2043c1470d7e 0x1474395872d0102 0xf6c17c82a500f6)) (q (w 0x8c1fb841b13da 0x1cd409b8087003e 0x2140a3814901ce 0xf7c3a4407b8966) (w 0x4fc35183310836 0x51c35f8149026e 0x1a8c03e859e810f 0x21c397807b027e)))))) (q (q (q (q (q (w 0x52409b80850126 0x1c9a03dc1470d7e 0x51c35f807b0282 0x4c0b7872080f7) (w 0x21603d80c30f56 0x16840428aef0d7d 0x2163848153011a 0x29a043c15314c1)) (q (w 0xfdc026409387ee 0x1cc03d80928147 0x1c9404280e78d46 0x1cac0fc85728203) (w 0x17435141458452 0xf4c402872f010a 0x17639a872b0e5e 0x17400c83e1074d))) (q (q (w 0x4b4049405d844e 0x24e042814f00f6 0x34439980d50761 0x46c052833f03f6) (w 0x15f42d089610c4a 0x29c1568803011a 0x4b41dc83e1099a 0x214049802f0e4a)) (q (w 0x1bd4394872b00ba 0xfa02ec22700f6 0xb5431c87330842 0xfdc041896d029e) (w 0x15f400c801f0e6a 0x17421b87230dea 0x1a8c33b80f9093e 0x1ec04685a1010a)))) (q (q (q (w 0x24c10b83f68127 0x214351812d093e 0x2342d0872500f6 0x138c0ff80008127) (w 0x132c31b842109ba 0x26407c8015075e 0x175c13289430606 0x1a8c096849f0cee)) (q (w 0x1c9403d87230dea 0x21c404688050b42 0x1c94351831b03be 0x10dc049872f010a) (w 0x4b4132400180ba 0x4b403d804280bb 0xbc42bb4043810a 0x24e00c826b0a16))) (q (q (w 0xc243ec82f10289 0x1a8c10b84170e5e 0x1ff409687250736 0xbc000891d03c2) (w 0xa5c06640d5810a 0x8a42eb80ab0e56 0x4b439286a30636 0x46e00f88b08157)) (q (w 0x15cc16b83151051 0x1cbc08d84a70e5a 0x3e42c780d50156 0x49404c80d10ffa) (w 0x24c39a80a703c2 0x247416d8725025a 0x1c8c37a8729005e 0x10c04286a300f6))))) (q (q (q (q (w 0xcdc0d140938002 0x1cb410381e90852 0x11f41be85f68157 0x34440980f90b32) (w 0x77c092830f0132 0x26605e829f014e 0x117c26981810539 0x1ccc05580990e56)) (q (w 0x1ec39186f50e52 0x231c15683b90d46 0x2b2409687250afa 0xf840008085042e) (w 0x24c26683a107b6 0xc0c16482008133 0x2f43fe872b0ae6 0x1c94096831b03c2))) (q (q (w 0xf841ef80990e5e 0x404286a30126 0x53c07340938202 0x21604287250126) (w 0x1c82049c1511645 0x13641eb409984ca 0x2f659f80128157 0xa9a06ac3830be9)) (q (w 0x3b407a40e789fe 0x712076c2270e4e 0x19432440f5856a 0x77c07688130e66) (w 0x1c8c37a872906f2 0x196113872700f6 0x32c414803d0c75 0xeec07d82af002a)))) (q (q (q (w 0x211432482f904ca 0x77c08281fd1026 0x1bd439483790336 0x89c393807b0e46) (w 0x2ec390806505b6 0xf628081f2802b 0x1dc2032c9cf0761 0x47c04640bb8ba2)) (q (w 0xa44231819681db 0x46e0f788aa8203 0x260208fc49105cd 0x99c13f4145843e) (w 0x5261bc81b0828f 0x4a0a7c17b0afd 0x504360416f954a 0x1c60638070832f))) (q (q (w 0x2994053814707ad 0xa439386c70182 0x26d40c18235030e 0x9a401940c19616) (w 0x2a9a019c1d104fe 0x21d40468a150b42 0x74406081370e4e 0x3c411941478052)) (q (w 0x9b439c86e3011a 0x51c01487271376 0x20dc0e880c1026e 0x21dc08889b5028f) (w 0x82088c14703a2 0x8611b82350416 0x8d4162839d0595 0x654469847b0016)))))))) (q (q (q (q (q (q (q (w 0x142428081e511b6 0x1ebc3238a7909fe 0x1dcc56081df020a 0x1d2c11b87710042) (w 0x1dac088876d026e 0x87c0148769047a 0x2e060827304ee 0x99c3b9886d0235)) (q (w 0x1db413d89bb04b6 0x724005876b0222 0x1a40ba81c28017 0x2c060813708b2) (w 0xa4393808d0b42 0x34c13a400b8392 0x4dc01487270043 0x2e060800b0e72))) (q (q (w 0x3b2060c1770895 0x446144828501a6 0x1c8a08dc0190455 0x104a088c1110052) (w 0x6ea0a3c0190ad2 0x1c1a28147105e 0xa5415c82d9005a 0xa8c10c803702ee)) (q (w 0xb6066808105da 0x33417689750431 0xb6040802d0522 0x1bc0dd85470049) (w 0x334040817713ce 0x20441740378236 0x279c0dd4037806e 0x265c1478037806e)))) (q (q (q (w 0x1be08d80cd0102 0x2040378293132d 0xa44230802480df 0x120c08d82930402) (w 0x332012c02d00de 0xde012811b006e 0xaf410081811241 0x2040bb828f1326)) (q (w 0x1bc241811b019a 0x9601b8025005a 0x68c49a88d5105d 0x5dc0018007068a) (w 0x5d401281aa8007 0x26b449340038006 0xb602181cd0bb2 0x202c28e85491305))) (q (q (w 0x5c4201817707d2 0x96c0b2860a806f 0x4140168625104a 0xdc47283b9011a) (w 0x11340b5800300c6 0x7d41a280b1000a 0x5c427f840302ee 0x20bc0d14003804a)) (q (w 0xffc0bb81f50006 0x1d407c81308007 0xde5738012805b 0x4dc03e4063826e) (w 0x154c0c58a3a80df 0x15f411d83eb0746 0x101c10e855280fb 0xa411b828107ee))))) (q (q (q (q (w 0x1f62be807d00c6 0x62c2a98407006d 0x1f603e81870afa 0x114405c408187d6) (w 0xe407e887a8163 0x238c10683b1076e 0x44419f838706fa 0x59c56786fc819b)) (q (w 0xe14059411b82c2 0x13e0ab804e8167 0xc440168a6d017d 0x2340fe819b0b42) (w 0x1a404a41478222 0x55e088897a812b 0x58622c80690115 0x5c615982fd03f9))) (q (q (w 0x2662080c57d0201 0x14047c0ff011e 0x3043c140ff800e 0x5ac22782970872) (w 0x89403880b900be 0x167c043879506f2 0x19d42ec89610d62 0x71c0e6808d027e)) (q (w 0x17e07f87410536 0x1cc06d8b230219 0x298c35880d30ebe 0x1cba02fc05f0d9e) (w 0x17e0aa805f0352 0xf1c20d81570291 0x1412038c3b90786 0x109401281b1056e)))) (q (q (q (w 0x275c53d82ff12be 0x18e40388a89076a 0x25a409b80750b32 0x1d0408687e901b6) (w 0x1f7c06987790e02 0x1f440468625039a 0x1cbc047811103c2 0x8c04b8007000a)) (q (w 0x17c00c8797003e 0x34c17c405f8052 0x17c014872f06f2 0x27432c80b4811f) (w 0xf8455487410ebe 0xa439780d30772 0x35c36786b1027e 0x192a04bc05f067e))) (q (q (w 0x25c017837909c2 0x1b3c02f86b1027e 0x642017c02901ae 0xf406c87950202) (w 0x106c3cb84cd01d6 0x1d7c00f8019013a 0x1c19f808f010e 0x1b3c014872f00be)) (q (w 0x1e0aa802f01ae 0xbe0038abf03ed 0x4dc594813b09e5 0x34c00386eb005e) (w 0x1c014872e800f 0x63c4d48334805f 0x297420c88cb057e 0x56c03083a30472)))))) (q (q (q (q (q (w 0x17e0888596807b 0x25b2047c1110b31 0x4442f840978222 0x2e60888828813b) (w 0x132a060c1110b1d 0x44421940d78222 0x3ae088819c81b3 0x29b207fc1111471)) (q (w 0x4440dc41018222 0x27e088809e821b 0xf8a09dc11104bd 0x44407441498222) (w 0x1e6088807881d3 0x2fa0bac11105a5 0x44404840bf8222 0x44646980128123))) (q (q (w 0x6b208ac1150025 0xbba073c1cb01ce 0xa419441778052 0x3a609e80e88303) (w 0xa92089c0c30225 0x18f43cb41878186 0x11dc0d980ea8317 0x4a075c2cf1452)) (q (w 0xb84050418f8342 0xe400880a1855e 0x1fc42f280b30336 0x16840e3862d0282) (w 0x2344b080c706e6 0x5c60b880a68167 0x55e0ab83c70761 0x6763b182250d89)))) (q (q (q (w 0x238a0d0c3af0b8d 0x2940df838106f6 0x168414f81fb067e 0x68e046862512c2) (w 0x8320d4c1cf047d 0x40405f41ab853e 0x16843fd802d12aa 0x6ce1df87070efe)) (q (w 0x4415880c1017d 0x3dc1d683010606 0xe340cd41b9805a 0xe3405c41bb8172) (w 0x16840168101028e 0x5043694101811a 0x9741e681ac828f 0x19c37841bf83c6))) (q (q (w 0x716005801280cf 0x4a003c0070011 0x6d408b41cb83e2 0x40c08c816907e6) (w 0x141c0d380d9013a 0xd2c2ad8102813b 0x88c06f809d0642 0x9c441286570cea)) (q (w 0x2761c18105038e 0x36626c81410d99 0x36606c81430d5d 0x1ba202fc05f033d) (w 0x1cb4069822112c6 0x9d439f40df8052 0x20941e9810c8207 0x3cc2da85a10412))))) (q (q (q (q (w 0x17f427f86e9121e 0x1e3c11c80610aa2 0xde41bd83830702 0x5f406f879115aa) (w 0x1cb406980d90eee 0x34c06c81030052 0x1ba2030c0290e5a 0xe0c079878f0bfa)) (q (w 0x5f456a8247016e 0xa439680d301b2 0x1ba205bc061067e 0x2b541e0821f12ca) (w 0x78c07d8aa9103a 0x18419f80b70e7e 0xa439680d301b2 0x84205bca0b00c3))) (q (q (w 0x29c2ec80690646 0x2cc15940df839a 0x31c05b87770dfe 0xa439680610d9a) (w 0x2ce07b81f680c3 0xfda05bc08113dd 0x40e4f482750052 0x30c053809502d9)) (q (w 0x1c41d840958716 0x5b405282ff02a6 0x1e743b18705169a 0x23431289610b42) (w 0x169c041869880e3 0x1b5436280d7007e 0x44038838b0d76 0x7dc5b4803906d2)))) (q (q (q (w 0xa44f683f7014e 0x4144b08661059a 0x2dc00c801f011a 0x1bdc4718156807f) (w 0xcfc14d80a501da 0x238401c862512c2 0x29c03b808d0b42 0x23845ad86190086)) (q (w 0x1984166808d0b42 0xfdc00c8367020a 0xe2405b808d0b42 0x4a021c02906fe) (w 0xa5c00c8a1f045a 0x44c116878080e3 0x16842d380830026 0x3b414b808d12c2))) (q (q (w 0x4ac01140d7867e 0xcfc076807101ae 0xde4021801f0afa 0x2dc01483f7007e) (w 0x4c04586cc807f 0x29c04186c100d2 0x1b5436286bf0fd2 0xfdc04685a1007e)) (q (w 0xfe05b80190052 0x294021c2a100c9 0x1d8c3828b69067e 0x1961c5837f01c6) (w 0x140412d804713d1 0x1b54488833f1512 0xee400c80650da6 0xde400f81370836))))))) (q (q (q (q (q (q (w 0x23431289610b42 0x2dc0828661059a 0xde40374047807e 0x76201fc03f008e) (w 0x1e3c0ca80b9092e 0x1dc0b082530182 0x168407c801302da 0x2340fb80b3014e)) (q (w 0x30c081809513da 0x1e743be87630e0a 0x641c5838906fe 0x1f405b4047816e) (w 0x1a6a023c04700cb 0x243c24f86b90126 0x168401489ed07ee 0x11c3628103011a))) (q (q (w 0x3b2023c0b700fa 0x1fc05283370086 0x7742d089610c4a 0xf6c0d6808d0a3a) (w 0x4e401486ef13da 0x15f43be87630e0a 0x106c1dc803f0032 0xde405b801f026e)) (q (w 0xdfc1c580e501c6 0x1332021c065008e 0x263436786b9137a 0xc58c841d160a) (w 0x4dc20d803f004a 0x1b1436a8379003e 0x414323808d0c4a 0x2dc00c8043008e)))) (q (q (q (w 0x9628e807e8007 0x14d413e825b02c9 0x1b40124065843e 0xcdc03281ad03ba) (w 0xc44f829f01da 0x1a0c01489ed07ee 0xfc2be86d3038e 0x11c09b841b0772)) (q (w 0x6436a8379003e 0x1f405b80430d8a 0x258431a8003816e 0x7e0618019811a) (w 0x66a012c1470ee1 0xc64073403f8782 0x31c021c57d011a 0x9443b88727044a))) (q (q (w 0x11e014801f0006 0x1e1a032c2250085 0x1ea036c763030e 0x5ac083406f80ca) (w 0x1ad4070821f124e 0x16842ec8297004e 0x1ccc04681cd0362 0x1d8c03680c30052)) (q (w 0x9e00180470afa 0x1b6042865f03ed 0xc013801f00ca 0x1bc023802907ee) (w 0x7c013802907ee 0x287407a401f8006 0x62013c95f011e 0x5a00cc02907ee))))) (q (q (q (q (w 0x27c1d58b2302aa 0x44111865b0d72 0x1b044b080f301f2 0x7dc05381b10086) (w 0x1b4c0018275011a 0xfdc00c801f0d7e 0x14c36540178052 0x1efc34d80230d9e)) (q (w 0xa040ea81d703d6 0x10c4028297043e 0xc2be808d0362 0x7c00c86bf0da6) (w 0xa41fb8017026e 0x1d6437c80a08007 0x440b8819b03fa 0xdcc0fb80a70072))) (q (q (w 0x1d5c1ba808d12c2 0x5e04682a512c2 0x5c3ad81710ed1 0x460088078802f) (w 0xa00cc2a50ead 0x1843b540038102 0x18ec3378130803f 0x23431285a1045e)) (q (w 0xe624f86a48047 0x2bba021c0850db5 0xe00183eb02b6 0x4a023c5e5069d) (w 0x3a436d40038006 0x1ca437a87270e42 0xe0c160813a80a7 0x196228809c80c3)))) (q (q (q (w 0x1e1c3c783170555 0x5b2037c7630f2a 0x5e00b80a70706 0x1c64d781ed0ec5) (w 0x1e6212808f0c71 0x2a203ec1790ef9 0xc4e4407f9216 0x1c844aa81008103)) (q (w 0x1fec145873b0e8a 0x6cc39a4083811a 0x7dc03f80bb077e 0x1fe04685a10262) (w 0xaea041c0830e71 0x212045c92b05f6 0xc115409381a6 0x276001857e812b))) (q (q (w 0x1e5204fc0690585 0x4ca038c1ed00e2 0x6f400940a1819e 0x189407d807e8153) (w 0x1f24146407f811a 0xc42040b78772 0xc5c0dc89ae8173 0x31e1bc85f48187)) (q (w 0x2942d380d10199 0x20142d081fb053e 0x336046862512c2 0x1d4152838711dd) (w 0xedc0d5812900ee 0x3b41c38654819f 0xf0c06783a912b6 0x16844b080a5078e)))))) (q (q (q (q (q (w 0x35e14f808d0c4a 0x275c16780fd019d 0x3c42d40e1853e 0xe1c1b4813511de) (w 0xebc1bb400f86d6 0x2942071c29f0356 0xb4409480d1004e 0x201408d80e1054a)) (q (w 0x77c457808d0c4a 0xb4400780278682 0x16840e3865701ba 0x77c45784510f42) (w 0x23431283b5050e 0x256c01380ce801f 0x18b41c180cd018a 0x2343128961038e))) (q (q (w 0x31600188c8804f 0x112050c0770141 0xc1404340cf8006 0x186424f82750d4a) (w 0x168406985e516b6 0x203a06ec003011a 0x4b420a8735115a 0x4740c08a2101c3)) (q (w 0x89c39287210db6 0x168406e87330002 0xa40e3808d0d06 0x396001822b0006) (w 0x4b401582dd0e69 0x99434186250b46 0x1b6c0e3808d039a 0x37439080290002)))) (q (q (q (w 0xc11580e50052 0x5d402786c081bb 0x127c009808f0d4a 0xb437b873b0166) (w 0x284069808d0b42 0x37401087390e6e 0x6ea027c08d0b42 0x20c05980c1017e)) (q (w 0x255414580a1005a 0x1bdc3a287390e6e 0x168402780210e76 0xa40e3808d0c5a) (w 0x484096402d81ba 0x14c03f826504da 0xa439087250e4e 0x2540168015148e))) (q (q (w 0x7da00ac0dd0052 0x2c0c371402d958e 0x23cc3b1404f93de 0x20e0f382f880ff) (w 0x87c059c1371615 0x28fa060c1ad017f 0x77c2ce8083017e 0x54014807b01a6)) (q (w 0x8dc05940838026 0x4c00a8083017f 0x4c06980c08107 0x306014807b03c6) (w 0xc20b88d10669 0x306060801481bb 0x4dc09f8aef0d81 0x105404380b681cb))))) (q (q (q (q (w 0x39435282f906f2 0x4dc04180130182 0x54014807b01a6 0x9840cb40158006) (w 0x2de06c876a8107 0x5600180150455 0x924060c21f0505 0x7040b58195041e)) (q (w 0x4dc06d80690386 0x168c0ef859d01a6 0x366014807b039a 0x4c00582c10e69) (w 0x53408740e78052 0x84c03580910d7e 0x39c136866d0d46 0x9d4117862d001a))) (q (q (w 0x2c0e380530132 0x1cbc37a87290026 0x14e0108029158e 0x1ae2b08b030dcd) (w 0x92048c0d3037d 0x87c06a80bf0e22 0x8d436740258166 0x1ac0a080250166)) (q (w 0x4c029800b027a 0x6bc02f400b802a 0xa6406481630076 0x1c9a012c00d04ba) (w 0x68c011403b80b6 0x1ca437a87270196 0x4c400680250e56 0xa404681f70b42)))) (q (q (q (w 0x3ec0058471002a 0x1cbc03087328017 0xa4010872b0e52 0xc0058045002a) (w 0x2c06987268017 0x2e07d802903ee 0x242006c16700f1 0x304107402381f6)) (q (w 0x70c0ca816b048a 0x960ef859d0382 0x1a409b80538392 0xa403d80d301b6) (w 0x2e00580fb0026 0x34c06f80510421 0x78c0e881df0b3a 0xa456340518016))) (q (q (w 0x80c1b681fc80bf 0x70c0a5816b0612 0x17c0fb813100d2 0x144395808d0b42) (w 0x74400f80150052 0x11400b401f8016 0xc00a801f01a6 0x2c0c1fb802c802f)) (q (w 0xb601480f10db6 0x1ccc59681b705c9 0xc01481d1008a 0x5e005801f002e) (w 0x2b9402b88bb0ddd 0x5ac107821f10d6 0x29c2ce806903a6 0x3c406981d103be))))))))) (q (q (q (q (q (q (q (w 0x13641fb401f80b6 0x7c01681f70052 0x5e009800b002e 0x21fa00fc02100bd) (w 0x53a016c2351606 0x146001802902be 0x7dc014802d07ed 0x7c00a800b00a2)) (q (w 0x1b6c2918734805b 0x14601483f71606 0x2a14184809f1429 0x1460e88051125e) (w 0x208c02882a50e49 0x1cac00f802d008a 0x5c00a80290042 0x2e00980030016))) (q (q (w 0xa401d40178f62 0x1b12005c0170016 0x163411a89ef054a 0x1ec06980b3017e) (w 0x50400980178052 0x6200fc00b002a 0x5c11b8139009e 0xa403d80d30166)) (q (w 0x2c00f80130ed2 0xa4481400b802a 0x220a00cc00b002f 0x7e03a81310082) (w 0x7dc39b80c305d5 0x1ce437b873b0032 0x16840e3862d0e82 0x20c005808d100a)))) (q (q (q (w 0x1fda016c00b0e72 0x52c5ad83090942 0x20dc04685a10e72 0x70c0b5820f043e) (w 0x1674053806903a2 0xa4005872103be 0x20c009802d0032 0x1a92005c00b0e72)) (q (w 0x127c03480130352 0x168439b8017014e 0x38200bc00b011a 0x1c94132802b0302) (w 0x34c11380010db6 0x1a0c2d086250b46 0xa40e3808d039a 0x600180170016))) (q (q (w 0x1d4399800d1281 0x77c132803d115e 0xfdc14f80d10196 0x34c395872f0e4a) (w 0x11c400580290002 0x9d40018015002e 0x1fc0584001802e 0x1d7c3ad8763033a)) (q (w 0x74410d80b8801b 0x127c00981550d4a 0x23406985a116b6 0x84001800b0e6e) (w 0x76c20040178002 0x5dc09280198662 0x5c0058ac70002 0x1c8413a80030052))))) (q (q (q (q (w 0x1cda000c029002e 0x2584011873d0b4e 0x34c00a8137011a 0x5e014800100f6) (w 0x3ec06d806900a5 0x6600180188043 0x1ef457880c7010d 0xbc03480db0f92)) (q (w 0x87c30d80090352 0x2c2ed81cf034a 0xa4000807b01a6 0xc00b8045002a) (w 0x8e07286a48013 0x1cc19c86ab11c5 0x36c4b4828712e2 0x29408d82ad0772))) (q (q (w 0x3458480dd01f6 0x16840698137119a 0x19d4046862512c2 0xc0ef88af038e) (w 0x114004802315de 0x403d81370016 0xc00a80170052 0x1a453440098026)) (q (w 0x23ec0e1819501f6 0xa0413f825b0306 0x1ec06981d10046 0x4dc00480190052) (w 0x6009800b0002 0x1d0436081890e89 0xde413a80098e7a 0x298c2cf808707ee)))) (q (q (q (w 0x2c014808502aa 0x24a00bc003002a 0x1862015c00b0052 0xac09782750072) (w 0x5e04685a1002e 0x240e787bd01b1 0x341bc8013054a 0x554531859f010e)) (q (w 0x34c00a81c70cea 0x2c0148085002e 0x8c00940098006 0xac01080128057) (w 0x55400b80d30012 0x260058029010a 0x5e00487c900b5 0x81439a82df07ed))) (q (q (w 0x1c9436d806d0052 0x2c01480170e5a 0x8600487c90002 0x8400b87c30e49) (w 0x5e00480010052 0x634486804b05e5 0x4dc00985db039e 0x1f2406980db00d2)) (q (w 0xa400b807b0012 0x18fc49440218016 0x5c09b80210057 0xf841fc40098012) (w 0xcc40ed80b90502 0x9d4571401782aa 0x1862010c2c7014e 0xb609387bd01c6)))))) (q (q (q (q (q (w 0x4c0e880250045 0xb406d80690047 0x5c04689610042 0x2140aa821701a6) (w 0x2c0148001002a 0x2a000c0030012 0x49200ac0090032 0x5400087c90052)) (q (w 0x5e02e8720802b 0x36c03480190045 0xa400a807b01a6 0x43e480090016) (w 0x57402d80168013 0x43e48009026e 0x62a000c00b0052 0x1b2405d83830462))) (q (q (w 0xc48c400980e2 0xe001868c8017 0x4a00ac17f0025 0x904009401780aa) (w 0x8625180128033 0x4a011c46f0025 0xcc009401b8036 0xb60d48012804b)) (q (w 0x1cd2009ca350025 0x8f4000402f8942 0xe60be80008067 0x201dc17b0139) (w 0x99c000403d9012 0x11612b80008083 0x2025c2550001 0x964000404f84d6)))) (q (q (q (w 0x14e0c7800080a3 0x202ac24d0001 0x72c0004057849e 0x1764fa800080b7) (w 0x202fc1090001 0x664000406196c2 0x1c6121800080d7 0x203ac9990001)) (q (w 0x2d40004015802a 0x8e011800080f3 0x203fc1590001 0x444000401b8036) (w 0x21e59180008107 0x2048c1150001 0xcc0754025804a 0x63fc80008067))) (q (q (w 0x116410880690151 0x24e2ec87df01a6 0x266395811f0e69 0x27e0a6815104dd) (w 0x22017ca1b005d 0x2601c81c70c5a 0x15841fb842f0019 0x1bc052c63f00f6)) (q (w 0x19d44b08009026e 0x2a601e81c7011a 0x2403880ab15c1 0xf433c40718152) (w 0x3fc09140a9832a 0xa94111853506fa 0x96c0ee80d31302 0x1a0c054804500a2))))) (q (q (q (q (w 0x7340e385d90cea 0x1da437d87570ee6 0x1c4393876d0ee2 0x13f43af40718072) (w 0x221402f40a98f06 0x1e4052801a8157 0x25840e38675026e 0x22c3ad401b811a)) (q (w 0x287c248827900ca 0x189406981b101b6 0xe0c0f08893011a 0x1e0c013875e80cb) (w 0xe0c03e80650e02 0x19d400d80b700de 0x1ec01c80ef038e 0x182004c0710012))) (q (q (w 0x4c421f806902d6 0x7340f087df0fa2 0x3bc0e280ab083a 0x6e3b687a90ed2) (w 0x1dcc06b80cd001d 0x1bec3ab801b0072 0x1db43b887690ece 0x2603880ef0012)) (q (w 0x3e055805b00bd 0x107c00081a10551 0x77c438875d0dc2 0x13c022875b032a) (w 0xb8c019401b8dc2 0x282420f801f0142 0x1e5c3c487910eca 0x7343ef819100fe)))) (q (q (q (w 0x784449808d100a 0x9e57982e8803f 0x9c18b80a90f15 0xddc17d8010804f) (w 0x116407b80f90762 0x58c023833f01a6 0x12841df8915004e 0x25843128893003e)) (q (w 0x2340f0802f0fbe 0x460c8807f039a 0x33a00fc06900f1 0x18c00480390022) (w 0x77400040118012 0x179436180ef10ba 0x1fa000c727019e 0x2406780390322))) (q (q (w 0x3a004c011038a 0x5c035400f8322 0x740118089015e 0x1e400a88f109a6) (w 0xf42f6809d0a9a 0xfa008c009001e 0x285a00ac6db1046 0x4dc01240178bda)) (q (w 0x42c5538014803b 0x17b4012809f10ea 0x71c31681cd0fbe 0x71400880090072) (w 0x1dc04b40158022 0xdc43568149011e 0x3e4079801b0516 0x71c316833f01ee))))))) (q (q (q (q (q (w 0x77c43882cd12c2 0x7343ef804701de 0x1daa00dc08d0c4a 0x1f7c00d87690002) (w 0x33c0ef8871039a 0x440048015002e 0xa40048011003a 0x2658d81728003)) (q (w 0x4643a81851539 0x2054024824b0119 0x5644a80691636 0x1a4039802d0d39) (w 0x29c0fb80f3001a 0x24402083f700da 0x2c6c51e81c70cea 0x22006c0010076))) (q (q (w 0x2c6c51e800d0146 0x3cc021400d8002 0x2342d0813108b2 0x4008801b80d2) (w 0xf400680390bda 0x2740578022801b 0x4601d800d00a2 0x1b6c39a898d0e49)) (q (w 0x73200ec0850e5a 0x234312801d0126 0x458d805103ba 0x36006801100ba) (w 0x4639680990e5d 0x1ccc39683070e69 0x3bc00f81308047 0x7200fc031001a)))) (q (q (q (w 0x7dc2f283f705be 0x23431285a1024a 0x400680ef003e 0xf440a8034801b) (w 0x26a00ec00d026e 0xa0400181830612 0x2c6c31f8805168e 0xe4043800b011a)) (q (w 0x20a001c1370002 0xc006400b82de 0x47c3744003803a 0x2afc07986f10dce) (w 0x5c00880d303ee 0x65401b803902aa 0x3c00a80030002 0x18c00180cf0002))) (q (q (w 0x194a000c0290006 0xe4011845910f2 0x1ac2d0804b04b6 0x156405e4003811a) (w 0x71409e80670082 0xc006c06b0072 0x6c54e40038002 0xc00088791636)) (q (w 0x4dc03a802a8007 0x24069804d001f 0x96c01c80230016 0x2603580830096) (w 0x1b3436a80590da5 0x19c0c98a3d0272 0x1ac12d8041001e 0x1ec00680070096))))) (q (q (q (w 0x1402980390006 0x14400080950012 0x2c6c0a2827a8007 0x1764001805503ba) (w 0x85439a4005839a 0x77c00288710e66 0x25401c800303ba 0x4dc46240038002)) (q (w 0x1e0098000800b 0x2b400c40038006 0x260008003007a 0x2400080210005) (w 0x11a001c001012a 0x3bc04685a10c4a 0x15c002803d0006 0x1c00080950006))) (w 0x406280010102 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h95 h96 h97 h103 h107 h109 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1299 18),Z2463,Z3680⟩,⟨Z353,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2733,Z3868⟩,⟨Z652,(R (R Z1979 u47 47) u55 55),Z2966,Z4009⟩,⟨(R u84 (R u82 Z997 82) 84),(R u43 Z2228 43),(R u63 Z3265 63),Z4153⟩⟩,⟨⟨(R u65 Z128 65),Z1397,Z2511,Z3737⟩,⟨(R u1 Z424 1),(R u43 Z1764 43),Z2778,(R Z3900 u23 23)⟩,⟨Z722,Z2028,(R u127 Z3049 127),Z4034⟩,⟨Z1063,Z2267,Z3337,Z1063⟩⟩,⟨⟨(R u1 Z212 1),Z1455,(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨(R u15 Z518 15),(R u98 Z1837 98),(R Z2883 u55 55),Z3924⟩,⟨(R u15 Z784 15),(R u45 (R u43 Z2077 43) 45),(R Z3096 u59 59),Z4061⟩,⟨(R (R Z1179 u95 95) u119 119),(R u45 Z2333 45),Z3489,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z268 u2 2),Z1519,(R u84 Z2680 84),Z3835⟩,⟨Z565,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2160 98),(R Z3198 u61 61),(R Z4111 u103 103)⟩,⟨Z1247,Z2371,Z3594,Z1247⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1355,Z2470,Z3686⟩,⟨Z388,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3876⟩,⟨Z674,Z2011,Z2978,(R Z4017 u23 23)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u43 Z2232 43),(R u63 Z3270 63),Z4157⟩⟩,⟨⟨Z146,(R u96 (R u84 Z1425 84) 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩,⟨(R u65 Z443 65),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2787,Z3909⟩,⟨(R u15 Z729 15),Z2051,(R u127 Z3062 127),Z4042⟩,⟨(R (R Z1070 u81 81) u86 86),(R u45 Z2281 45),Z3366,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1471 u31 31) u61 61),(R Z2643 u119 119),Z3805⟩,⟨(R u15 Z524 15),Z1852,Z2901,Z3932⟩,⟨Z795,(R u34 Z2119 34),Z3112,(R Z4079 u103 103)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R u45 Z2338 45),Z3506,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨Z300,(R u96 Z1530 96),(R u84 Z2691 84),Z3841⟩,⟨Z613,(R u98 Z1932 98),Z2942,Z3956⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u43 Z2172 43),Z3220,Z4135⟩,⟨Z1260,(R Z2380 u109 109),Z3613,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1367 u31 31) u59 59),Z2479,Z3716⟩,⟨Z401,(R u98 Z1736 98),Z2755,Z3883⟩,⟨Z701,Z2016,Z2992,(R Z4025 u23 23)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2240,Z3318,Z4161⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1429 84),(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨(R u65 Z450 65),(R u34 Z1801 34),(R (R Z2805 u86 86) u114 114),Z3914⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2057,Z3085,Z4047⟩,⟨(R u18 Z1082 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3452,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1490,Z2652,Z3813⟩,⟨(R u43 (R u15 Z530 15) 43),(R u45 Z1867 45),(R (R Z2909 u119 119) u128 128),Z3937⟩,⟨(R u96 Z817 96),(R u34 Z2134 34),(R Z3120 u128 128),Z4097⟩,⟨(R u96 Z1217 96),Z2343,Z3560,(R u96 Z1217 96)⟩⟩,⟨⟨Z307,(R u96 Z1643 96),Z2700,Z3849⟩,⟨(R u15 Z621 15),(R u98 Z1943 98),Z2953,Z3960⟩,⟨(R u84 Z948 84),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R Z3224 u125 125) u128 128),Z4139⟩,⟨Z1280,Z2448,Z3635,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1391,(R Z2486 u128 128),Z3722⟩,⟨(R u1 Z417 1),(R u43 Z1751 43),Z2762,Z3891⟩,⟨Z717,Z2020,(R (R Z3015 u90 90) u114 114),(R Z4030 u23 23)⟩,⟨Z1033,Z2261,Z3327,Z4165⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1439 96),Z2604,Z3774⟩,⟨Z471,(R u98 Z1826 98),Z2876,Z3918⟩,⟨(R u15 Z778 15),(R u45 (R u43 Z2065 43) 45),Z3090,Z4056⟩,⟨(R u18 Z1094 18),Z2329,Z3464,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),(R Z2670 u20 20),Z3828⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2920,(R Z3943 u23 23)⟩,⟨Z821,(R u98 Z2152 98),Z3191,(R Z4106 u103 103)⟩,⟨(R u84 Z1227 84),Z2367,Z3579,(R u84 Z1227 84)⟩⟩,⟨⟨(R Z323 u23 23),(R u96 (R Z1653 u95 95) 96),(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R u45 (R u15 Z633 15) 45),Z1959,(R Z2961 u125 125),(R Z3993 u103 103)⟩,⟨(R u84 Z952 84),Z2223,(R Z3229 u128 128),Z4145⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2458 u47 47),Z3642,(R (R Z1286 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1303 18),Z2465,Z3682⟩,⟨Z377,(R (R u96 Z1658 96) u128 128),Z2736,Z3873⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1982 u47 47) u55 55),Z2969,Z4011⟩,⟨(R u84 (R u82 Z998 82) 84),(R u43 Z2229 43),(R u63 Z3266 63),Z4154⟩⟩,⟨⟨(R u65 Z129 65),Z1398,Z2512,Z3738⟩,⟨(R u65 Z434 65),Z1765,Z2779,Z3901⟩,⟨Z723,Z2031,(R u127 Z3051 127),Z4036⟩,⟨Z1064,Z2268,Z3339,Z1064⟩⟩,⟨⟨(R u1 Z213 1),Z1464,(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u43 (R u15 Z519 15) 43),(R u98 Z1839 98),(R Z2884 u55 55),Z3926⟩,⟨(R u15 Z786 15),(R u45 Z2083 45),Z3099,Z4062⟩,⟨(R (R Z1180 u95 95) u119 119),(R u45 Z2335 45),Z3495,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1520,Z2681,Z3837⟩,⟨Z572,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z3952⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2161 98),(R Z3199 u61 61),(R Z4112 u103 103)⟩,⟨Z1248,Z2374,Z3595,Z1248⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1363 u31 31) u59 59),Z2472,Z3688⟩,⟨Z392,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3880⟩,⟨Z687,Z2013,Z2989,(R Z4018 u23 23)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u43 Z2233 43),(R u63 Z3272 63),Z4158⟩⟩,⟨⟨Z172,(R u96 Z1426 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨(R u65 Z446 65),(R (R (R Z1798 u97 97) u103 103) u107 107),Z2793,Z3910⟩,⟨(R u15 Z735 15),Z2052,(R Z3068 u107 107),Z4044⟩,⟨(R (R Z1072 u81 81) u86 86),(R u45 Z2283 45),Z3375,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1473 u31 31) u61 61),(R Z2645 u119 119),Z3806⟩,⟨(R u43 (R u15 Z525 15) 43),(R u45 Z1854 45),Z2904,Z3934⟩,⟨Z814,(R u34 Z2122 34),Z3117,Z4085⟩,⟨(R u84 Z1214 84),(R u45 Z2339 45),Z3524,(R u84 Z1214 84)⟩⟩,⟨⟨(R u15 Z302 15),Z1536,(R u84 Z2692 84),Z3842⟩,⟨Z616,(R u98 Z1936 98),Z2946,Z3957⟩,⟨Z917,(R u43 Z2174 43),Z3221,Z4136⟩,⟨Z1273,(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),Z3620,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1388 u95 95),(R Z2482 u128 128),Z3718⟩,⟨Z404,(R u98 Z1739 98),Z2756,Z3884⟩,⟨Z705,Z2017,Z2994,(R Z4026 u23 23)⟩,⟨(R u84 Z1021 84),Z2241,Z3321,Z4162⟩⟩,⟨⟨(R u84 Z187 84),Z1430,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R u65 Z452 65),(R u34 Z1810 34),Z2859,Z3915⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z2059 u103 103),Z3086,Z4048⟩,⟨(R u18 Z1083 18),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3460,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1495 u95 95) u125 125),Z2653,Z3816⟩,⟨(R u43 (R u15 Z531 15) 43),(R u45 Z1872 45),(R (R Z2910 u119 119) u128 128),Z3938⟩,⟨Z818,(R u98 Z2145 98),(R Z3122 u128 128),Z4099⟩,⟨Z1218,Z2344,Z3574,Z1218⟩⟩,⟨⟨(R u15 Z309 15),(R u96 Z1644 96),Z2706,Z3854⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1944 98),Z2958,(R Z3981 u23 23)⟩,⟨(R u84 Z949 84),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z3225 u125 125) u128 128),Z4140⟩,⟨(R (R Z1282 u81 81) u90 90),Z2450,Z3637,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1392 u95 95),(R Z2487 u128 128),Z3724⟩,⟨(R u1 Z420 1),Z1752,Z2767,Z3895⟩,⟨Z719,Z2021,(R (R Z3016 u90 90) u114 114),(R Z4031 u23 23)⟩,⟨Z1043,Z2262,Z3328,Z4166⟩⟩,⟨⟨(R u1 Z206 1),(R u84 Z1440 84),Z2610,Z3784⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1827 98),Z2877,Z3920⟩,⟨(R u15 Z779 15),(R u43 Z2067 43),(R Z3092 u59 59),Z4057⟩,⟨Z1167,(R u45 Z2330 45),Z3465,Z1167⟩⟩,⟨⟨Z249,Z1500,(R Z2673 u20 20),Z3829⟩,⟨(R (R Z561 u79 79) u107 107),Z1905,Z2922,Z3944⟩,⟨(R u96 Z822 96),(R u98 Z2154 98),Z3194,(R Z4108 u103 103)⟩,⟨(R u96 Z1228 96),Z2368,Z3582,(R u96 Z1228 96)⟩⟩,⟨⟨Z329,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2724 u55 55) u61 61),Z3862⟩,⟨(R u45 (R u15 Z634 15) 45),Z1962,(R Z2963 u125 125),Z3999⟩,⟨(R u84 Z953 84),(R u43 Z2224 43),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4147⟩,⟨(R u18 Z1290 18),(R Z2459 u47 47),Z3661,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,Z2466,Z3683⟩,⟨Z383,(R u34 (R u1 Z1663 1) 34),Z2745,Z3874⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1983 u47 47) u55 55),Z2971,Z4013⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u43 Z2230 43),(R u63 Z3267 63),Z4155⟩⟩,⟨⟨(R u65 Z130 65),Z1404,Z2513,Z3739⟩,⟨(R u65 Z440 65),(R u43 Z1766 43),Z2781,Z3902⟩,⟨(R u15 Z725 15),Z2033,(R u127 Z3055 127),(R Z4038 u103 103)⟩,⟨Z1065,Z2269,Z3341,Z1065⟩⟩,⟨⟨Z218,(R (R Z1469 u31 31) u61 61),(R Z2641 u119 119),Z3795⟩,⟨(R u43 Z521 43),(R u98 Z1840 98),Z2897,(R Z3928 u103 103)⟩,⟨Z788,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3100,Z4063⟩,⟨(R (R Z1181 u95 95) u119 119),(R u45 Z2336 45),Z3496,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1521 u32 32),(R u84 Z2682 84),Z3839⟩,⟨Z584,(R u34 Z1922 34),Z2940,Z3953⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2163 98),(R Z3200 u61 61),(R Z4113 u103 103)⟩,⟨Z1254,Z2375,Z3596,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1364 u31 31) u59 59),Z2474,Z3689⟩,⟨Z395,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3881⟩,⟨Z694,Z2014,Z2990,(R Z4020 u23 23)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2235,(R Z3290 u32 32),Z4159⟩⟩,⟨⟨(R u84 Z184 84),(R u96 Z1427 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩,⟨(R u65 Z447 65),Z1799,(R (R Z2802 u86 86) u114 114),Z3912⟩,⟨(R (R u15 Z746 15) u47 47),Z2054,Z3071,Z4045⟩,⟨(R (R Z1074 u81 81) u86 86),(R u45 Z2285 45),Z3385,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z1478,(R Z2646 u119 119),Z3808⟩,⟨(R u43 Z528 43),(R u45 Z1860 45),(R (R Z2906 u119 119) u128 128),Z3935⟩,⟨(R u96 Z815 96),(R u34 Z2125 34),(R Z3118 u128 128),Z4093⟩,⟨(R u84 Z1215 84),Z2341,Z3525,(R u84 Z1215 84)⟩⟩,⟨⟨Z304,(R u96 Z1542 96),(R u84 Z2693 84),Z3847⟩,⟨Z617,(R u98 Z1937 98),Z2947,Z3958⟩,⟨Z937,(R u43 Z2179 43),Z3222,Z4137⟩,⟨Z1274,Z2435,Z3632,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1389 u95 95),(R Z2484 u128 128),Z3719⟩,⟨Z405,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2757,Z3885⟩,⟨Z713,Z2018,Z2997,(R Z4028 u23 23)⟩,⟨Z1023,Z2242,Z3323,Z4163⟩⟩,⟨⟨Z194,(R u96 (R u84 Z1437 84) 96),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨Z455,(R u34 Z1811 34),Z2871,Z3916⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z2060 u103 103),Z3087,Z4049⟩,⟨(R u18 Z1087 18),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3462,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1496 u95 95) u125 125),Z2655,Z3823⟩,⟨Z541,Z1875,(R Z2911 u128 128),Z3939⟩,⟨(R u96 Z819 96),(R u98 Z2148 98),(R Z3123 u128 128),Z4101⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2345,Z3575,(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨(R u15 Z315 15),(R u96 Z1646 96),Z2707,Z3858⟩,⟨(R u45 Z628 45),(R u98 Z1948 98),(R Z2959 u125 125),Z3983⟩,⟨(R u84 Z950 84),(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R Z3226 u125 125) u128 128),Z4141⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2456 u47 47),Z3639,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1393 u95 95),Z2488,Z3733⟩,⟨(R u1 Z421 1),(R u43 Z1754 43),Z2768,Z3896⟩,⟨Z720,Z2025,(R (R Z3017 u90 90) u114 114),(R Z4032 u23 23)⟩,⟨(R Z1044 u23 23),Z2265,Z3333,Z4167⟩⟩,⟨⟨(R u1 Z207 1),Z1447,(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨Z512,(R u98 Z1828 98),(R Z2880 u55 55),(R Z3922 u23 23)⟩,⟨(R u15 Z781 15),(R u45 Z2070 45),(R Z3093 u59 59),Z4059⟩,⟨(R Z1176 u95 95),(R u45 Z2331 45),Z3467,(R Z1176 u95 95)⟩⟩,⟨⟨Z261,Z1509,Z2678,Z3830⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3945⟩,⟨(R u96 Z823 96),(R u98 Z2157 98),Z3196,(R Z4109 u103 103)⟩,⟨Z1235,Z2369,Z3591,Z1235⟩⟩,⟨⟨Z332,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3863⟩,⟨(R u45 Z637 45),Z1965,(R Z2964 u125 125),Z4005⟩,⟨Z960,(R u43 Z2226 43),(R u127 Z3258 127),Z4149⟩,⟨(R u18 Z1293 18),(R Z2460 u47 47),Z3670,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1344,Z2468,Z3684⟩,⟨Z386,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3875⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1984 u47 47) u55 55),Z2977,Z4015⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u43 Z2231 43),(R u63 Z3269 63),Z4156⟩⟩,⟨⟨Z139,(R (R Z1415 u20 20) u32 32),Z2525,Z3741⟩,⟨(R u65 Z441 65),Z1769,Z2782,(R Z3906 u103 103)⟩,⟨(R u15 Z726 15),Z2037,(R u127 Z3057 127),Z4041⟩,⟨Z1069,(R Z2273 u107 107),Z3343,Z1069⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1470 u31 31) u61 61),(R Z2642 u119 119),Z3803⟩,⟨(R u43 Z522 43),Z1850,Z2898,Z3931⟩,⟨Z790,Z2117,Z3111,Z4064⟩,⟨Z1182,(R u45 Z2337 45),Z3505,Z1182⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u96 Z1529 96),Z2690,Z3840⟩,⟨Z607,Z1929,Z2941,Z3955⟩,⟨(R u18 (R u1 Z840 1) 18),Z2166,(R Z3201 u61 61),Z4133⟩,⟨Z1256,(R Z2377 u109 109),Z3604,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1366 u31 31) u59 59),Z2476,Z3691⟩,⟨Z400,(R u98 Z1735 98),Z2753,Z3882⟩,⟨Z695,Z2015,Z2991,(R (R Z4022 u23 23) u103 103)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2236,Z3317,Z4160⟩⟩,⟨⟨Z185,(R u84 Z1428 84),(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨(R u65 Z449 65),(R u34 Z1800 34),(R (R Z2804 u86 86) u114 114),Z3913⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2055,Z3084,Z4046⟩,⟨(R u18 Z1081 18),(R u45 Z2294 45),Z3395,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1481,Z2647,Z3809⟩,⟨(R u15 Z529 15),(R u45 Z1866 45),(R (R Z2907 u119 119) u128 128),Z3936⟩,⟨Z816,(R u34 Z2128 34),(R Z3119 u128 128),Z4095⟩,⟨(R u96 Z1216 96),Z2342,Z3559,(R u96 Z1216 96)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1551 u86 86) u90 90),(R Z2694 u114 114),Z3848⟩,⟨Z618,(R u98 Z1942 98),Z2952,Z3959⟩,⟨(R (R Z938 u20 20) u23 23),(R u43 Z2185 43),Z3223,Z4138⟩,⟨Z1277,Z2446,Z3633,Z1277⟩⟩⟩,⟨⟨⟨Z113,(R Z1390 u95 95),(R Z2485 u128 128),Z3721⟩,⟨Z406,Z1746,Z2761,Z3886⟩,⟨Z716,Z2019,Z3003,(R Z4029 u23 23)⟩,⟨Z1032,Z2243,Z3325,Z4164⟩⟩,⟨⟨(R u1 Z200 1),(R u96 (R u84 Z1438 84) 96),Z2594,Z3773⟩,⟨Z460,(R u34 Z1813 34),Z2875,Z3917⟩,⟨Z777,Z2064,Z3089,(R Z4053 u103 103)⟩,⟨(R u18 Z1089 18),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3463,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1497 u95 95) u125 125),Z2664,Z3826⟩,⟨Z546,Z1888,Z2912,Z3941⟩,⟨(R u96 Z820 96),(R u98 Z2151 98),Z3177,(R Z4105 u103 103)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2355,Z3578,(R u96 (R u84 Z1226 84) 96)⟩⟩,⟨⟨(R u15 Z318 15),(R u96 Z1649 96),(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1950 98),(R Z2960 u125 125),Z3985⟩,⟨(R u84 Z951 84),(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3227 u125 125) u128 128),Z4143⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2457 u47 47),Z3641,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1394,Z2499,Z3735⟩,⟨(R u1 Z423 1),(R u43 Z1763 43),Z2776,Z3898⟩,⟨Z721,Z2027,(R u127 Z3045 127),(R Z4033 u23 23)⟩,⟨(R Z1046 u23 23),Z2266,Z3335,(R Z1046 u23 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1453,(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨(R u15 Z513 15),(R u98 Z1836 98),(R Z2881 u55 55),Z3923⟩,⟨(R u15 Z782 15),(R u45 (R u43 Z2076 43) 45),(R Z3094 u59 59),Z4060⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2332 45),Z3488,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z262,Z1510,Z2679,Z3831⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3947⟩,⟨(R Z825 u79 79),(R u98 Z2158 98),Z3197,(R Z4110 u103 103)⟩,⟨Z1236,Z2370,Z3593,Z1236⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2732,Z3866⟩,⟨Z650,Z1971,Z2965,Z4007⟩,⟨Z961,(R u43 Z2227 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4151⟩,⟨(R u18 Z1297 18),Z2462,Z3677,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
