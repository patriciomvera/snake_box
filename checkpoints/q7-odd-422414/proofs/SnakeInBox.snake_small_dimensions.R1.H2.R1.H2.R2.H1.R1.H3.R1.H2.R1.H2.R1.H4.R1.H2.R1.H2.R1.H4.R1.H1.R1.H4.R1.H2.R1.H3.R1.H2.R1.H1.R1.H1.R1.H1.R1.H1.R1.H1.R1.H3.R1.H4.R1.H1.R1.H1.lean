import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2049199 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131953073193006) (lf 155655) (lf 155655)) (lf 129204227498123) (lf 16174948553) (lf 68726792364093)) (node (node (lf 1171471) (lf 15435874405) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 51133398294557) (lf 3506479)) (node (lf 5838675991) (lf 136901614297269) (lf 132506789404873) (lf 3359083)) (node (lf 1417379) (lf 13423403142) (lf 132506990739632) (lf 12482723864))) (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 16242073746) (lf 8658067521)) (node (node (lf 95667176464518) (lf 138553901154406) (lf 95667176464518) (lf 95667176464518)) (lf 8929061901273753084066) (lf 1810593) (lf 3522875)) (node (lf 3959660571) (lf 103366643826842) (lf 1630362445917470794) (lf 3473779)) (node (lf 56628540137479) (lf 15638012041) (lf 134156727763122) (lf 100066027552796))) (node (node (node (lf 110512261177481) (lf 827456) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899384334) (lf 16443482325) (lf 3522823)) (node (lf 7674638256168252833928) (lf 12685090997) (lf 860261) (lf 3408207)) (node (lf 102264984453258) (lf 139100906021037) (lf 68726792478797) (lf 3416479)) (node (lf 1384489) (lf 7315497035) (lf 139104664576213) (lf 12214255651))) (node (node (node (lf 11476787339) (lf 827478) (lf 11476787339) (lf 11476787339)) (lf 62126769446957) (lf 48934106505241) (lf 3178789)) (node (lf 14161240211) (lf 101167352135830) (lf 127558852821190) (lf 3490139)) (node (lf 19193315342) (lf 811075) (lf 8855504637150434525356) (lf 9664225296)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 13872528070710125199448) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 1080978823225868432) (lf 14020102025498287898684)) (node (node (lf 3154255887) (lf 16107044965) (lf 3154255887) (lf 3154255887)) (lf 92487031301390908245950482) (lf 68725718491165) (lf 3309875)) (node (lf 5838659591) (lf 1531963) (lf 128108608430249) (lf 3506539)) (node (lf 1876137) (lf 5973286983) (lf 1990771) (lf 737304))) (node (node (node (lf 11208302727) (lf 12482986042) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 7852433491) (lf 3162371)) (node (node (lf 44533509398541) (lf 138554169589866) (lf 44533509398541) (lf 44533509398541)) (lf 3825639475) (lf 14832836817) (lf 3440961)) (node (lf 3959644179) (lf 35738222026805) (lf 130307900334283) (lf 3277173)) (node (lf 96218610196615) (lf 7181279307) (lf 2007157) (lf 10469687324))) (node (node (node (lf 1006739467) (lf 16107044928) (lf 1006739467) (lf 1006739467)) (lf 792729753094504590) (lf 48934106587207) (lf 3277077)) (node (lf 1812127763) (lf 16443220149) (lf 1908965) (lf 3539279)) (node (lf 121508719730829) (lf 851282596235411612) (lf 110016824881924623227781164) (lf 3441023)) (node (lf 3825606697) (lf 7315628109) (lf 139104933028021) (lf 524323))) (node (node (node (lf 13624500363) (lf 16107044950) (lf 13624500363) (lf 13624500363)) (lf 97318524526737) (lf 16711885013) (lf 3309861)) (node (lf 10182981059645284720658) (lf 1515577) (lf 127558852591782) (lf 3514795)) (node (lf 319523) (lf 1876169) (lf 62129722695761) (lf 15369109520)) (node (lf 58827831877675) (lf 183623811153990) (lf 136905641238745) (lf 16912449571)))) (node (node (node (node (lf 89070240874630) (lf 12214550582) (lf 89070240874630) (lf 89070240874630)) (lf 1417261) (lf 63228026200147) (lf 139104127525053)) (node (node (lf 122891) (lf 16643981413) (lf 122891) (lf 122891)) (lf 133602945179827) (lf 16980353229) (lf 3473719)) (node (lf 12215050374) (lf 1414163272303001626) (lf 136904835670185) (lf 3285391)) (node (lf 1026919682631073954) (lf 14027399367) (lf 1666395641519685682) (lf 15704342552))) (node (node (node (lf 13355835527) (lf 128655343566906) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 7852433429) (lf 3293443)) (node (node (lf 114910844559503) (lf 136355683172466) (lf 114910844559503) (lf 114910844559503)) (lf 7852204085) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 6107389979) (lf 68723570860085) (lf 129758144512170) (lf 3424633)) (node (lf 127004935774343) (lf 58829979607051) (lf 68727329415221) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 704579) (lf 2885902347) (lf 2885902347)) (lf 96218677297294) (lf 1540279456911474758) (lf 3375389)) (node (lf 5570256915) (lf 1396146674501828646) (lf 1612345848116297798) (lf 3424599)) (node (lf 8117414157133615939724) (lf 1441187618913452080) (lf 139104127639757) (lf 9663873040)) (node (lf 12416524455) (lf 14832738507) (lf 9150688575524852891828) (lf 737315))) (node (node (node (lf 86321394720907) (lf 827482) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849681) (lf 51133398212635) (lf 3326247)) (node (lf 117110136283283) (lf 66524279136297) (lf 62129454243913) (lf 3359079)) (node (lf 1368227) (lf 125358554317000) (lf 13577380161132188991536) (lf 133050571571216)) (node (lf 90067113590792198824411146) (lf 1712209) (lf 136905574121688) (lf 11677466670)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 63228026183699) (lf 139104060407996)) (node (node (lf 96216999387275) (lf 128658296356966) (lf 96216999387275) (lf 96216999387275)) (lf 133603213631667) (lf 139103053652125) (lf 3391803)) (node (lf 10330573028832560988168) (lf 103916399648923) (lf 9150634525732254580904) (lf 3539313)) (node (lf 56628540153895) (lf 14564335817) (lf 134706483585203) (lf 16912449560))) (node (node (node (lf 7305658333200028598407) (lf 138550948364346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189316623) (lf 14295916693) (lf 3482023)) (node (lf 7674566190327676371080) (lf 12416622771) (lf 1053968771944571042) (lf 3342661)) (node (lf 102814874558603) (lf 68723839311901) (lf 1941613) (lf 3187075)) (node (lf 127005875298439) (lf 15705137290) (lf 112434676557187076642734132) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 16241279043) (lf 10403029131) (lf 10403029131)) (lf 35737416622097) (lf 1777753) (lf 3440927)) (node (lf 10403111059) (lf 101717107957927) (lf 128108608643271) (lf 3359067)) (node (lf 157231907782670) (lf 1441222253865271344) (lf 139104396091565) (lf 95667175669776)) (node (lf 11879653513) (lf 15906513101) (lf 66528306077753) (lf 15704342563))) (node (node (node (lf 112710479126669) (lf 16107044954) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328744) (lf 1558296054712582170) (lf 3359023)) (node (lf 1677910035) (lf 35737953443865) (lf 66528037642281) (lf 3506535)) (node (lf 434211) (lf 6912925767) (lf 132507057856689) (lf 286744)) (node (lf 96218878664843) (lf 7583965201) (lf 2072701) (lf 11677769774))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133052584837166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082649227) (lf 14027399313) (lf 14020102025498824900700)) (node (node (lf 1140973579) (lf 15436914790) (lf 1140973579) (lf 1140973579)) (lf 32439284424723) (lf 68725718605901) (lf 3522863)) (node (lf 47830433718279) (lf 136901614297257) (lf 132506789404841) (lf 3391851)) (node (lf 1482915) (lf 15436669062) (lf 132506990543024) (lf 524312))) (node (node (node (lf 79187223900077411688054791) (lf 12482773050) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12684992683) (lf 1744981) (lf 8658034801)) (node (node (lf 95667109314694) (lf 131957099724906) (lf 95667109314694) (lf 95667109314694)) (lf 8929043885775664726162) (lf 1777873) (lf 3350935)) (node (lf 6107144219) (lf 103366643761306) (lf 1630362445917470762) (lf 3506547)) (node (lf 88858040197222780681601030) (lf 8560262142083443769480) (lf 1099011914909499570) (lf 102265050841116))) (node (node (node (lf 92368641532038) (lf 1876032) (lf 92368641532038) (lf 92368641532038)) (lf 1360112928808026126) (lf 14832803989) (lf 3244301)) (node (lf 1204243) (lf 12416622741) (lf 893029) (lf 3440975)) (node (lf 1286173) (lf 139100906021021) (lf 68727060930637) (lf 3359103)) (node (lf 3288670247) (lf 5167996941) (lf 139104664576181) (lf 12215148598))) (node (node (node (lf 13624270987) (lf 1876054) (lf 13624270987) (lf 13624270987)) (lf 35737416572945) (lf 66526426882073) (lf 3195173)) (node (lf 14161436819) (lf 828762948696850582) (lf 127558852821158) (lf 3539291)) (node (lf 157231907782670) (lf 11953940565911115726914) (lf 9298226494919463764140) (lf 9664380944)) (node (lf 1400875) (lf 5436432455) (lf 13872528070710125199416) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 12214337590) (lf 1204363) (lf 1204363)) (lf 6862972516324592599178) (lf 1728595) (lf 139104664527069)) (node (node (lf 139279) (lf 16108003440) (lf 139279) (lf 139279)) (lf 92487031319405306755432466) (lf 12839492372788570325020) (lf 3359031)) (node (lf 5838921751) (lf 33539064487979) (lf 136905372803273) (lf 3539307)) (node (lf 1482925) (lf 5973352521) (lf 64329148555347) (lf 827416))) (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 6241853525) (lf 3187075)) (node (node (lf 10035244958226898321416) (lf 133057014022256) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4094074931) (lf 120960776274080) (lf 3473729)) (node (lf 6107127827) (lf 35738222026797) (lf 130307900334251) (lf 3342709)) (node (lf 127005338443943) (lf 7181393995) (lf 68727597867123) (lf 10469720092))) (node (node (node (lf 1812062219) (lf 16241279040) (lf 1812062219) (lf 1812062219)) (lf 96768768688294) (lf 48934106587159) (lf 3375385)) (node (lf 3422740499) (lf 16443154581) (lf 1941733) (lf 3342675)) (node (lf 6936696433977169445004) (lf 1135011022429913260) (lf 139104396091627) (lf 3473791)) (node (lf 3288670217) (lf 7315496973) (lf 136905641074869) (lf 1335360))) (node (node (node (lf 9887652997286160605194) (lf 16241279062) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 132503030849709) (lf 16711885001) (lf 3326245)) (node (lf 10182981059645553156114) (lf 31339772813337) (lf 127008761233574) (lf 3162467)) (node (lf 352291) (lf 1745101) (lf 62129722499121) (lf 126453501706256)) (node (lf 32438747488267) (lf 183623811153934) (lf 136905641238713) (lf 16912769148)))) (node (node (node (node (lf 1105927) (lf 12214640694) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 63228026216531) (lf 139104597410012)) (node (node (lf 3154239495) (lf 16644874360) (lf 3154239495) (lf 3154239495)) (lf 133603213615283) (lf 14832738461) (lf 3506487)) (node (lf 48932092846103) (lf 1414163272302936090) (lf 9150666052579048063176) (lf 3375473)) (node (lf 1368103) (lf 14564270279) (lf 1666395090623021106) (lf 16107044888))) (node (node (node (lf 11208417415) (lf 131953878499386) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 14564368595) (lf 3326211)) (node (node (lf 114908697043081) (lf 138554706460786) (lf 114908697043081) (lf 114908697043081)) (lf 4094074901) (lf 106994141352965631956762658) (lf 3178821)) (node (lf 50031738707987) (lf 68723570860061) (lf 129758144315562) (lf 3449251)) (node (lf 100617059360903) (lf 99740291233316286277107722) (lf 68727597867093) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 737347) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 1540279456911474710) (lf 3391773)) (node (lf 10403094675) (lf 1396146674501828630) (lf 1612345848116297766) (lf 3473751)) (node (lf 8117414155484147122316) (lf 11806492703664571351088) (lf 139104127639725) (lf 85771570872336)) (node (lf 11342766217) (lf 15906480331) (lf 9298262528114529304756) (lf 1335386))) (node (node (node (lf 95117487743115) (lf 1876058) (lf 95117487743115) (lf 95117487743115)) (lf 132503030833297) (lf 50033349713947) (lf 3162411)) (node (lf 98966516703378) (lf 66524279136281) (lf 62129454243881) (lf 3408231)) (node (lf 1400995) (lf 1630279) (lf 13577380161132188794928) (lf 136349106503696)) (node (lf 90068884478223274941366282) (lf 7583965261) (lf 136905574121656) (lf 11677491246)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 102158438020455122562727954) (lf 3129472)) (node (node (lf 96216999387271) (lf 131956831289446) (lf 96216999387271) (lf 96216999387271)) (lf 133602945163411) (lf 1135028616360984732) (lf 3440955)) (node (lf 1269787) (lf 103916399583387) (lf 9150666052578913616040) (lf 3359091)) (node (lf 30239724199943) (lf 15638077641) (lf 133605898215603) (lf 10469269532))) (node (node (node (lf 13745036271623) (lf 548928) (lf 13745036271623) (lf 13745036271623)) (lf 25841409253391) (lf 14832836821) (lf 3514795)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 1089997568963535010) (lf 3342667)) (node (lf 85772310036618) (lf 103916399665309) (lf 68727060930667) (lf 3219847)) (node (lf 6715398561535624495238) (lf 1679437) (lf 139104933028083) (lf 138548935098396))) (node (node (node (lf 11476770955) (lf 16643981379) (lf 11476770955) (lf 11476770955)) (lf 62126769446959) (lf 66526426882133) (lf 3473695)) (node (lf 12013723795) (lf 101717107957911) (lf 128108608643239) (lf 3391835)) (node (lf 157231907782670) (lf 581699) (lf 132507057627309) (lf 100065222246416)) (node (lf 15637815465) (lf 14027432077) (lf 66528305946681) (lf 15704809578))) (node (node (node (lf 112711552966797) (lf 16241279066) (lf 112711552966797) (lf 112711552966797)) (lf 1080961228892078224) (lf 1558295504352788506) (lf 3408175)) (node (lf 30238247673875) (lf 66524816023593) (lf 108807456308923179341512744) (lf 3539303)) (node (lf 827445) (lf 5839052807) (lf 132507057660081) (lf 1335320)) (node (lf 129204361732267) (lf 16174948557) (lf 70926889492573) (lf 15369355310))))) (node (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 132505178546321) (lf 14020102025498824900668)) (node (node (lf 25839664226311) (lf 15704342629) (lf 25839664226311) (lf 25839664226311)) (lf 63225878470707) (lf 68725718605853) (lf 3162419)) (node (lf 47832447000599) (lf 101717040857256) (lf 136904835915977) (lf 3441003)) (node (lf 1417385) (lf 1646665) (lf 132506722107568) (lf 548888))) (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 11611234445) (lf 5973385299) (lf 8658034753)) (node (node (lf 1187857) (lf 133056611369066) (lf 1187857) (lf 1187857)) (lf 8929061900174174208146) (lf 1777825) (lf 3375425)) (node (lf 32437539397643) (lf 102816283967642) (lf 1630362445917274154) (lf 3539315)) (node (lf 88859811120682653817520134) (lf 1663051) (lf 1099011914909499570) (lf 10469507100))) (node (node (node (lf 109962438189190) (lf 15435874368) (lf 109962438189190) (lf 109962438189190)) (lf 97318524510375) (lf 16443416725) (lf 3522833)) (node (lf 1812111379) (lf 16443187381) (lf 958565) (lf 3457359)) (node (lf 10478164998020038606868) (lf 139100905971869) (lf 68727060930605) (lf 3383707)) (node (lf 3825541159) (lf 6241787981) (lf 134706483601589) (lf 12482723875))) (node (node (node (lf 11476885643) (lf 15435874390) (lf 11476885643) (lf 11476885643)) (lf 62126769446953) (lf 66526426865689) (lf 3227941)) (node (lf 7748434236364146507923) (lf 101167352037526) (lf 1044962122311188646) (lf 3178845)) (node (lf 10805813393) (lf 1679561) (lf 9298240007367613317292) (lf 9664413712)) (node (lf 32438747504683) (lf 5436399631) (lf 13872528070710125068344) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 8633859947400709554314) (lf 50033618231379) (lf 139104664527037)) (node (node (lf 3154255887) (lf 16241279077) (lf 3154255887) (lf 3154255887)) (lf 102816619602099) (lf 16980353237) (lf 3408183)) (node (lf 10134634630) (lf 33539064487963) (lf 136905372803241) (lf 3244397)) (node (lf 1876141) (lf 7047094345) (lf 1666395641519816786) (lf 1875992))) (node (node (node (lf 10134610055) (lf 15369453626) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 7852466261) (lf 3227907)) (node (node (lf 10035389073414974177288) (lf 136355548954736) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 3557187605) (lf 1859683) (lf 3506497)) (node (lf 3959644171) (lf 35738222026781) (lf 130307900137643) (lf 3252619)) (node (lf 100616656707719) (lf 6107521035) (lf 66528306159669) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 16643981376) (lf 2885804043) (lf 2885804043)) (lf 96768768688270) (lf 48934106488855) (lf 3490073)) (node (lf 5570224147) (lf 1499191) (lf 2007269) (lf 3359063)) (node (lf 8117288054694580748428) (lf 1135011022027194524) (lf 132507057873101) (lf 3506559)) (node (lf 7046832169) (lf 100344827939109294114947084) (lf 139104664330421) (lf 704547))) (node (node (node (lf 9887797121270329483274) (lf 16643981398) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524493969) (lf 136354006204616) (lf 3211559)) (node (lf 99516339626131) (lf 35737953558553) (lf 1908841) (lf 3309923)) (node (lf 417827) (lf 1876173) (lf 70926083956785) (lf 128652524994576)) (node (lf 58827831894059) (lf 183623811121166) (lf 136905641107641) (lf 100067235512366)))) (node (node (node (node (lf 1006706695) (lf 15369420854) (lf 1006706695) (lf 1006706695)) (lf 4094009387) (lf 50033618214931) (lf 139104597409980)) (node (node (lf 122887) (lf 16912449637) (lf 122887) (lf 122887)) (lf 133602810945683) (lf 16980353181) (lf 3522871)) (node (lf 10330573011789929414664) (lf 1414162721943142426) (lf 9150666052579048063144) (lf 3457393)) (node (lf 30239724216359) (lf 15638012103) (lf 134706483716307) (lf 16241279000))) (node (node (node (lf 13355901063) (lf 133053390143546) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 14832804051) (lf 3350935)) (node (node (lf 114910844559501) (lf 138555109113976) (lf 114910844559501) (lf 114910844559501)) (lf 7852236853) (lf 106994141370980030466244642) (lf 3260741)) (node (lf 50031738707979) (lf 68723839311925) (lf 1062978719843958954) (lf 3506553)) (node (lf 127005875364007) (lf 129206375243915) (lf 68727597867061) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 15704342595) (lf 5033517067) (lf 5033517067)) (lf 35737416622125) (lf 1540279456911376406) (lf 3359007)) (node (lf 12013707411) (lf 1396146674501730326) (lf 1612345848116068390) (lf 3490135)) (node (lf 8117414157133615890572) (lf 1441222253865304120) (lf 130307900154029) (lf 9663963152)) (node (lf 15637749927) (lf 13758980237) (lf 9298276040562678857908) (lf 15435874339))) (node (node (node (lf 95118293049483) (lf 15435874394) (lf 95118293049483) (lf 95118293049483)) (lf 132503030800529) (lf 1558296054712647754) (lf 3244331)) (node (lf 116560313360530) (lf 35737953542169) (lf 66527500754985) (lf 3424615)) (node (lf 1466531) (lf 5839069255) (lf 13577380161131920359472) (lf 138548129792016)) (node (lf 90068884532266470469812234) (lf 7583965257) (lf 136905573990584) (lf 11677646894)))) (node (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 133604958691475) (lf 8658067577)) (node (node (lf 79174434898054) (lf 133056342933606) (lf 79174434898054) (lf 79174434898054)) (lf 133603213598867) (lf 1810649) (lf 3473723)) (node (lf 1946378259) (lf 102816351084699) (lf 1925227) (lf 3391859)) (node (lf 56628540203047) (lf 14027399305) (lf 134156727894226) (lf 10940022812))) (node (node (node (lf 40133852274697) (lf 704576) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899417126) (lf 16443449557) (lf 3547567)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 1089999767986790562) (lf 3490125)) (node (lf 102265051635858) (lf 139100906021045) (lf 62129722712141) (lf 3375485)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 136905641320661) (lf 11677319203))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (lf 62125695688721) (lf 48934106603545) (lf 3490079)) (node (lf 14161207443) (lf 100617327796375) (lf 128108608413863) (lf 3440987)) (node (lf 19193348118) (lf 614467) (lf 139104127393965) (lf 102264245534736)) (node (lf 12416524425) (lf 15906611405) (lf 70926621024345) (lf 16107044899))) (node (node (node (lf 918828891648401546) (lf 16643981402) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 1810525) (lf 3440943)) (node (lf 1677910023) (lf 66524816023577) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 10773348927599370633250) (lf 6912794631) (lf 132506789224625) (lf 11677319192)) (node (lf 102815948431499) (lf 14027432081) (lf 68727329366109) (lf 126455514972206))))) (node (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (lf 129204361715851) (lf 16174948497) (lf 14020102025498824769596)) (node (node (lf 1140973575) (lf 15705350250) (lf 1140973575) (lf 1140973575)) (lf 92484965266054652776169490) (lf 68725718556701) (lf 3277107)) (node (lf 5838659603) (lf 136351858458792) (lf 136904835915945) (lf 3457387)) (node (lf 1482921) (lf 5436416071) (lf 1085497268139327664) (lf 704536))) (node (node (node (lf 10134560903) (lf 12482953274) (lf 10134560903) (lf 10134560903)) (lf 15906218155) (lf 6241820755) (lf 8657969217)) (node (node (lf 26939175854093) (lf 136355146301546) (lf 26939175854093) (lf 26939175854093)) (lf 1482805) (lf 1712289) (lf 3408193)) (node (lf 50031738724379) (lf 1548349) (lf 1630361895557480490) (lf 3178869)) (node (lf 100617059377319) (lf 6107537483) (lf 133605831098546) (lf 10469531676))) (node (node (node (lf 1138699) (lf 15704342592) (lf 1138699) (lf 1138699)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3227925)) (node (lf 3422724115) (lf 12685058197) (lf 1876195) (lf 3490127)) (node (lf 10478164998020038606860) (lf 139100905906333) (lf 68726792233005) (lf 3408255)) (node (lf 7046766631) (lf 7315529805) (lf 139104933028053) (lf 12483584058))) (node (node (node (lf 13624369291) (lf 15704342614) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 66526426767385) (lf 3260709)) (node (lf 15944596496403) (lf 100617260679318) (lf 1044962122311188646) (lf 3318163)) (node (lf 10805805200) (lf 1745097) (lf 1974385) (lf 9664503824)) (node (lf 58827026571307) (lf 5033746447) (lf 13872528070709319761976) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 12214517814) (lf 1335443) (lf 1335443)) (lf 8633913990596238000266) (lf 47834460741651) (lf 139104664395965)) (node (node (lf 3154239499) (lf 16242221170) (lf 3154239499) (lf 3154239499)) (lf 100617462112403) (lf 14832803997) (lf 3424567)) (node (lf 12215050386) (lf 1414163272303001642) (lf 132506789159081) (lf 3342701)) (node (lf 1876149) (lf 7047159881) (lf 1666395641519816754) (lf 15435874328))) (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 7852499029) (lf 3260675)) (node (node (lf 114908697059469) (lf 138554572243056) (lf 114908697059469) (lf 114908697059469)) (lf 4094107701) (lf 63229100089443) (lf 3522881)) (node (lf 6107127819) (lf 68723839311931) (lf 129758144512202) (lf 3375481)) (node (lf 127005875314855) (lf 7181262859) (lf 68727329415253) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 16912449600) (lf 5033287691) (lf 5033287691)) (lf 96768768655502) (lf 47834326425623) (lf 3522841)) (node (lf 3422773267) (lf 30239992635415) (lf 1892455) (lf 3408215)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 132507057873069) (lf 3539327)) (node (lf 11879653543) (lf 14027432139) (lf 9298276040563618513076) (lf 1335382))) (node (node (node (lf 9887797121271134789642) (lf 16912449622) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 132503030849705) (lf 51133398278171) (lf 3309863)) (node (lf 117108525670547) (lf 66524816023607) (lf 66528037642343) (lf 3342691)) (node (lf 811043) (lf 1876181) (lf 13577380161132188991568) (lf 131951059927056)) (node (lf 58827026554891) (lf 183623408467982) (lf 136904835801273) (lf 102266258800686)))) (node (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 7315234859) (lf 63227757748243) (lf 139104597278908)) (node (node (lf 385039) (lf 16913309820) (lf 385039) (lf 385039)) (lf 102816619585683) (lf 139103053717661) (lf 3359035)) (node (lf 10330573028832560988180) (lf 103916399648939) (lf 8855486620552901755048) (lf 3482023)) (node (lf 56628003282983) (lf 13490512009) (lf 134706483716275) (lf 16643981336))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 16443416787) (lf 3449251)) (node (lf 6493974569610265067656) (lf 7852171285) (lf 133606435250403) (lf 3293509)) (node (lf 102814874558611) (lf 68723839311917) (lf 129207784521898) (lf 3539321)) (node (lf 127005338427527) (lf 13691871370) (lf 112434676543674628493180980) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 16107044931) (lf 9597722763) (lf 9597722763)) (lf 35737416622121) (lf 1540278906820018198) (lf 3408159)) (node (lf 14161191059) (lf 1396146124410372118) (lf 1612345298024710182) (lf 3539287)) (node (lf 1812127759) (lf 1441222253865304112) (lf 139104396091597) (lf 10939924496)) (node (lf 12416589993) (lf 14832771277) (lf 2039929) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 15704342618) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 1558296054712647706) (lf 3309867)) (node (lf 1237015) (lf 66524816023605) (lf 66528037642313) (lf 3457383)) (node (lf 1859747) (lf 6912811079) (lf 132507057856721) (lf 10469212184)) (node (lf 102816082665643) (lf 5436416017) (lf 136904768684216) (lf 11677679662)))) (node (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 14228807826) (lf 8658067569)) (node (node (lf 95667176464522) (lf 136354877866086) (lf 95667176464522) (lf 95667176464522)) (lf 6863008549520194945170) (lf 1810641) (lf 3506491)) (node (lf 1946378251) (lf 103366643826858) (lf 59930565173291) (lf 3424627)) (node (lf 56628003266567) (lf 15638143177) (lf 134156727894194) (lf 95667980976156))) (node (node (node (lf 110510650499207) (lf 737344) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417102) (lf 14564368533) (lf 3383707)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 827491) (lf 3359055)) (node (lf 102265051635850) (lf 103916399599773) (lf 62129722712109) (lf 3391869)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 136905641320629) (lf 11678277678))) (node (node (node (lf 10403045515) (lf 737366) (lf 10403045515) (lf 10403045515)) (lf 35737416605713) (lf 66526426882121) (lf 3522847)) (node (lf 12013756563) (lf 101167352135846) (lf 127008828350631) (lf 3473755)) (node (lf 19193348110) (lf 680003) (lf 9298240007368016167116) (lf 9664200720)) (node (lf 15637881001) (lf 15906480269) (lf 66527500640313) (lf 16107462768))) (node (node (node (lf 918828892453707914) (lf 16912449626) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284441139) (lf 68725718605909) (lf 3457327)) (node (lf 3691192343) (lf 66524279021593) (lf 136905372803303) (lf 3228009)) (node (lf 1384611) (lf 15436677319) (lf 132506990739664) (lf 12214255640)) (node (lf 129205167038635) (lf 132505178579089) (lf 68727329366077) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22de12e82670fe1 0x22dc3ac825b0ebd 0x1bc245cc575116f 0x1d1432a46f18e8a) (w 0x57445dc6a50cab 0x22fe399867c917b 0x1d1435248c18dea 0x231645d83569187)) (q (w 0x1aba463c13102b9 0x18ec35646af8c7a 0xc82464c65d06b2 0x1ccc39848cb8236) (w 0x1382466c6a90e63 0x1d1433c48cf896e 0x234e27785e091a3 0x18fe31f87430c35))) (q (q (w 0x1d0a46ac2fd0bc9 0x1bc439748d78e8a 0x236627788d309a2 0x1bda34bc7450d2d) (w 0x74417048db8c72 0x235c39748dd85ce 0x19e246fc61b11af 0xba417046799186)) (q (w 0x238e0ea851a91c3 0x1d0c472c7450e25 0x197a473c61b0aea 0x4c40af88e98c7a) (w 0x942475c61b0e9e 0x234438948ed840a 0x23c614c831e91df 0x186a479c25b06b1)))) (q (q (q (w 0x197431d88f58e9a 0x19fc38b865a91ef 0xd5419687aa91f3 0x23f607b82e091f7) (w 0x22e247fc13102bd 0x7b411f490189de 0x5d414e80109207 0x198439c8684920b)) (q (w 0xb42144c17d0512 0x137428c468585de 0xcbc1a94907872a 0x242e16285d49213) (w 0x14ca486c0290089 0x153c487c24d00c6 0x57a488c1fb04d6 0xc9c465491391f2))) (q (q (w 0x88c11386149197 0x245e34b86a4922b 0x15fa48cc355061e 0x1cb4323491b8a96) (w 0x6d427146478c86 0x247e45d8160923b 0xd0c411492186ae 0x142c2f84923909e)) (q (w 0x249e3e78010924b 0x1d2c494c7170d89 0x1b1a495c61b07da 0x24b634086c78dd2) (w 0x1a9a31bc6370d1d 0x42353c73f0e82 0x1b62497c1370272 0x1d0434c49318e8a))))) (q (q (q (q (w 0x4249ac6571267 0x1f2c00847d38fa6 0x1f1e3e380108f97 0x19ac1b186350d71) (w 0x24e63a4861a926f 0x24ee248848d06e1 0x19fa49ec1b50495 0x1aac120893f8c72)) (q (w 0x4fc005813c9283 0x4fe3a2868a827b 0x18ec349468b8d4a 0x251632e82d51287) (w 0x251e26584cd0c25 0x19644a4c7330da1 0x1b324a6c4551297 0x2546397894f8e8a))) (q (q (w 0x184a4a9c6370cb1 0x25561b885d107b2 0x250e32e894305ad 0x1d2a3e1c7c30021) (w 0x19fe30d867f0e2e 0x18f434149578482 0x25664a486c28d07 0x21b24adc3ed08aa)) (q (w 0x257641e880f05de 0x1cfa4afc1b505cd 0x18ec32e49618e82 0x258e0ea81908c77) (w 0x1f3e43187cf0321 0x18524b2c6b306c5 0x6424b3c4cb099a 0x19aa3f5c8970fd6)))) (q (q (q (w 0x94231ac17d0c6a 0xb64008866b80be 0x7dc191831f01be 0x25ae2dd85f492d3) (w 0x17dc26685bf12c5 0x167a4b1c1710bea 0x19418f496d899a 0xb9a4b8c32112df)) (q (w 0x92a4b9c17102ea 0x8142994975840a 0x1a36499868c92ef 0x167a4bcc2d70622) (w 0x12dc298497b8b76 0x25fe3a286be92fb 0x1b3c4c0c7410db5 0x261625b85a69307))) (q (q (w 0x21324c3c95302b1 0x22ba4c4c6210c3a 0x17c24c5c8a109fe 0x189c426498d8b76) (w 0x24a432d498f8c46 0x6ac28184e89323 0x265646d86d29327 0x582347c8bf0d1d)) (q (w 0x1ccc36148bf929a 0x26660da84e8932f 0x21d24cdc1b504a1 0x1eea44ec89d0826) (w 0x1d0a4cec32f065a 0x267e30d83571186 0x104c42549a18672 0xce440349a3907e)))))) (q (q (q (q (q (w 0x13bc26a49a58f3e 0x23264648160934f 0x19ae101866b0645 0x424d4c7bf0021) (w 0x256c41e497392e6 0x131c266859c92b7 0x26b62ad857e9357 0x14620dec1710379)) (q (w 0x26be2c185810736 0x19743a6c6e90e99 0x26ce47b81609363 0x26d626484cd0be5) (w 0x12f24dbc6390e29 0x14ca4dcc0670a66 0x15924ddc2230462 0x1c024dec4cb07b2))) (q (q (w 0x9641ac49bf8e8a 0x23be47785709383 0x2da4e1c7330e3d 0x1c6a4e2c05b00c2) (w 0xf642b1471b8e8a 0x6240ef85850b02 0x1c064618700938f 0x1a9e30386a706a9)) (q (w 0x158a461c72f0bcd 0xb0419045638996 0x8840c849c98572 0x273635283549397) (w 0x8324e7c68f0485 0x274619083250446 0x19844e9c7390c51 0x7bc4eac17d0006)))) (q (q (q (w 0x13b42f149d783ce 0x276e3a0871c93b3 0x1bce38e87410de5 0x1e1a38ec2ef108d) (w 0x18a400149dd85da 0x16ac2c846298c56 0xc3c34682d68c57 0x2786110820e93bf)) (q (w 0xd5233dc7410cf5 0xbbc3cb49e393ba 0x245c18949e585da 0x1fb417787f0922f) (w 0x27a60ce824293cf 0x181a31ec63d0d41 0x12b429746a18b56 0x5dc26384ba93d7))) (q (q (w 0x27b631c86908977 0x27be03280670a6d 0x27c603080630a6d 0x14c2461c4ef1185) (w 0x239435f49f38a96 0x1aaa472c5750d7f 0x185a31cc7150c72 0x184a4fac5a9064e)) (q (w 0x23bc11f49f78a96 0x27e634582d291df 0x1c1a346c68d061d 0x1a7634e89fb8e2e) (w 0x27f630c82c90c25 0x27fe11182290499 0x1bda500c1cf0499 0xa1418849ed93da))))) (q (q (q (q (w 0x28160f685249407 0x7b4292869d0625 0x281e3a087028d3b 0x148438f87330e09) (w 0x14042bf471f8b1a 0x19ee33d87029413 0x2742381c4410c31 0x1dba4e8c32502e6)) (q (w 0x96c505c80104b2 0x22dc5054a0d846e 0x283e179884c9417 0x15ca508c619109d) (w 0x1ccc37a4a138a76 0xcce19987a4942b 0x16a42d585f11099 0x28660c5827a942f))) (q (q (w 0x15fc2c181db0a31 0x287611483489437 0xdc250fc68f0479 0x6141834a2188d6) (w 0x289629988469447 0x17c42fb82c50ba5 0x28a623185e4944f 0xb52515c4af108d)) (q (w 0x17da4f6c4d513da 0xae41824a2d89da 0x17d40ef8516945f 0x27ec2924a318be2) (w 0xb840e881bc9467 0x4251bc2e7146b 0x274c359477b8ef6 0x2752359c3630006)))) (q (q (q (w 0x424e9c27f0506 0x10041b8417f82fe 0x17c42668a269473 0x28f614c83249477) (w 0x184a49bc93702f9 0x16ec3094a3f887a 0x290e31e83109483 0xdc225cc4c70971)) (q (w 0xe02522c1890082 0xa641734a478726 0x292e220859c9493 0x29362f881df0be9) (w 0x24da345c68b06b1 0xbec21883cb043e 0x51c303860905ee 0x194439e8355028a))) (q (q (w 0x4040ae421f8d4a 0x293e14c85a68797 0x1792528c7410cad 0x16ac46bc61b11ae) (w 0x29564c0874694a7 0x1aca52bc61b08ea 0x87a52cc3a7075a 0x87e31283390246)) (q (w 0x296e1cd839109d1 0xc4a52ec4b70b39 0x297e09083cb126a 0x2986169895302c1) (w 0x184c16082310321 0xd52531c5f5149a 0x1482532c6210672 0x13fc2c24a678a76))))))) (q (q (q (q (q (q (w 0x294652886da94d3 0x29ae0988479118e 0x29b620a840d0d65 0x135c26884f30345) (w 0x29c63a5861a94df 0x29d637b8a738e2e 0x18c4373866f14de 0xeb41bc81090006)) (q (w 0x13c45368457020e 0x135c26883ed0036 0x1c5c36886f50d8a 0xde43a4874b0e66) (w 0x161200dc3a7075a 0xd642f3825309da 0x11a451044f185fa 0x28e61fd8a389443))) (q (q (w 0x29be1d5812308f1 0x1c1e38387170dbd 0x29de15f82c9063d 0x11253cc12102b9) (w 0x29ee06080bd004a 0x57a500ca0104a1 0x25c4d8c61b1362 0x29fe1e5877c94fb)) (q (w 0x2a063be82fd0bcd 0x1592541c2990b3d 0x73c19185850c1a 0xafc0dd829f030a) (w 0x2a1e2a985d4950b 0x6bc16c81910bee 0x16742d382bf150a 0xe541c8841f09c6)))) (q (q (q (w 0x14c41c08a4706ce 0x153c28d4a85896e 0x17142de81911513 0x6442fa8a889517) (w 0x167c219829105b2 0x7541b88a8b0b3a 0xafc54381909513 0x141420f859d0b4e)) (q (w 0x7540dd8a8906ce 0x1fec3df84e109d6 0xed40338a85096e 0x1fec3df85370a62) (w 0xa7a542c00b096e 0x16742d382090b8a 0x2c3df84b7150a 0x16a413e85a0950f))) (q (q (w 0x1cbc34985e505a6 0x1b3436a87450dd2 0x1fd41bc846308aa 0xbcc54387fd01fe) (w 0x1fba366c7ed0efa 0x254c1694a898642 0x201a546c15d12a7 0x153c0c84a8f8a96)) (q (w 0x17d45268a310572 0x17cc17482d29523 0x1a4c37c84d109da 0x1fb422a86d50dd2) (w 0x4143be4a9384fa 0x11643fa83791526 0x16742d084ad1522 0x1fb43fd87bf0b7a))))) (q (q (q (q (w 0x2a3c4004a938ffa 0x1b34547c6230c3a 0x1b365438a93100a 0x2a1e229894b02c1) (w 0x572549c8f702b9 0xf1423c494d929a 0x2a565368a5907d2 0x138a54bc2091479)) (q (w 0x2a6e0d78a998a06 0x17142e081910aca 0x12dc542859d0402 0x2a761b587fb0f7e) (w 0x16f42d08a211521 0xdac3fd87bf153f 0x2a8e3668a9d1543 0x134426b84f50345))) (q (q (w 0x1b9c376866f096a 0x42408380030c62 0x1ccc32f86f502ba 0x4c43a787490d62) (w 0x1ef43f987f70c36 0x11c28e85890ff2 0x20143fa83790fde 0x2a9e0e781bc954b)) (q (w 0xb3454b8aa31549 0x2a5e3668a9d0ffa 0x17142e089bb0699 0x24bc14c85a1063e) (w 0x18c4373866e925f 0x134400181c70346 0x1bd4084810709ae 0x1d2432e8733118e)))) (q (q (q (w 0x1fbc47a861b0dd2 0x1ef43f987f7125e 0x12b416680470f7e 0x1fd41bc80650a6e) (w 0x1b3454b8a9d0ffa 0x2a3c54f8804925f 0x1b3454e892f152f 0x1b361b587fb0f7e)) (q (w 0x1d04497c7470c35 0x181439fc73f153b 0x2a8e0988a92953f 0x121419381530f3d) (w 0x1cf4552c6030c0a 0x2a3c30d87430e8a 0x11142208805100e 0x16742d485bd0b82))) (q (q (w 0x17403385290fee 0x26ca366c5390d9a 0x1d3436a4aa98102 0x2aae22a874d8c36) (w 0x1df40828aad86f2 0x12dc54887fd08b2 0x16f42ce85a10fea 0xc92557c7bf0ff6)) (q (w 0x2ac648285a70a56 0x24404a845f1529 0x1b140b1845508ae 0x1c5c32f86db0da2) (w 0x1d2c35887410e66 0x4c43a787470e92 0xde43fb861b0216 0x1ef43f98ab10fde)))))) (q (q (q (q (q (w 0x4406184230ff2 0x1fd43fe88050f7e 0x180c2418a6c952b 0x1cf4048809508be) (w 0x1d140b1845508ae 0x1ba43a1865d0daa 0x1fdc08588f50c36 0x16a42e0880706f2)) (q (w 0x2a5408d80df0b42 0x1ef43f987fd0fea 0x1b3400885390ff2 0x197655788050f7e) (w 0x14dc48282270415 0x1efc54b4a958b4e 0x115254bc36b0ff6 0x1df437484630daa))) (q (q (w 0xa6c07280f711ea 0x28da557c7bf0022 0x1fd41bc8aaf01b2 0x16842de8445100a) (w 0x2a5c32e87ed0536 0x4454a84b70ffa 0xdac1db87bf0d9a 0xd0c3cf465d8d9a)) (q (w 0x2a56080877c8d9b 0xd8a557c73f0c05 0x2a5422a46b98d72 0x1d2439986d11563) (w 0x118c3be4ab38c36 0x1fd41bc8ab3156b 0x2a863fe8aa1100a 0x6442b281b11531)))) (q (q (q (w 0x138401b84e28363 0x17040d881851516 0xdac25b859d0b8a 0x171454b8aa08b8b) (w 0x17163fd87bf0cba 0x13bc32eca7509a1 0x17c2545c80114eb 0x89c29b4a978aee)) (q (w 0x1b5637486d49533 0x58a550c10b1555 0x2412555c109012a 0x2c1054ab78412) (w 0xfc41f44ab9853e 0xc5431e874e9577 0x1ac434a4abd8c36 0x186c169874f0d2b))) (q (q (w 0x2b0608282f3157f 0x2b0e22a87170da5 0x15bc38aca730e29 0x2b1e18f87ee958b) (w 0x28c2564c69505ad 0xb92565c7fb1442 0x17da566c037006a 0xcc0de4acf8606)) (q (w 0x2b4e16f82e115a3 0x180c0ae846f08ad 0x1ccc39e865f0da2 0x1d3c3a487450d62) (w 0x11be085861b0e86 0xa643f781311579 0x16a40f1846f0fda 0x197e13e859d0a6e))))) (q (q (q (q (w 0x1fec51884591565 0x2acc53a88049567 0x187c32f84ad0b2e 0x1bda32fc7fd1002) (w 0x135c22c86f79586 0xb840c9896301ee 0x16fc0c8830305be 0xb840c38ad094eb)) (q (w 0x29d448585d505be 0x16a4256846f0fda 0xde432f85a10b4e 0xf4c29c87bf0fea) (w 0x201c400861f0aaa 0xdc42a687fd0aa2 0x197e3fb87fb0b8a 0xdc0d78ab71571))) (q (q (w 0x175428384e109c6 0x169c29b82bf0322 0x155432f84b70b3a 0x17141b883d30aa2) (w 0x2b1a2e2c7fb0f7e 0x28c232fc327065e 0x42c0ae4a75886e 0xdc45108a749567)) (q (w 0x2ade46f85e694eb 0x2a0255cc2fd0ef9 0x1142540c7f10e5e 0x13bc2684ac3956a) (w 0x167c40284ad158f 0x11442d484591462 0x1cf436886f5154a 0x1d0c3a487450e66)))) (q (q (q (w 0x38407180d70c36 0xf741ef841f100e 0x14e43fd836b0aa2 0x1fdc40085c50816) (w 0x2a963fe87f506f2 0x2b0a568c1d705c9 0x29d4561c8050e9a 0x171420587fb154a)) (q (w 0x2a963fe87f506f2 0x2014403855114e9 0x20045528a8f0c3e 0x197253ac5c50ff6) (w 0x2a44276859f095a 0x55c23d4a8f8be2 0x4240838a5907de 0x1b6c36886c508ae))) (q (q (w 0x1d2c3a087330e2e 0x2b0a548c7470e92 0x102c3df8379151e 0xdc43fa84370866) (w 0x17143fd8a750a9a 0x18843f84a8f8ffa 0x152c4038a8f154b 0x3741704a7594ea)) (q (w 0x13ac01a82e6951f 0x2b560e885f69587 0x64256bc50709c6 0x10dc2df83710aaa) (w 0x2b6e105853695b3 0x167a56ec1af09c5 0x185a56fc5bf0522 0xdc4219843514c6)))))))) (q (q (q (q (q (q (q (w 0xe02531c5510b76 0x2b62570c3b7000a 0xe042cf84e10a0e 0x2b6625b800701c6) (w 0x14dc1db80051509 0x107c1b58565044e 0x298c53a84b715b2 0x298e3df87fb0b8a)) (q (w 0x2a1627180370701 0x2b8e2768ad989c2 0x238e27088e309d5 0x1a62572c1310625) (w 0xb241904a9d953a 0x185c18b829e95cf 0xedc0d8859f0a6e 0x107c1b58437086a))) (q (q (w 0xd40c3818505ca 0x7540ef8005000e 0x1efc56c83810a36 0x12dc53188e30b8a) (w 0x17c20d8c7fb14ea 0xedc56d4a6389fe 0xe040dd84ea95b7 0xa441498adb000a)) (q (w 0x12dc56c85030322 0x15341b884370b3e 0x1fec3df81b10a9e 0x6c653a84b70b8a) (w 0x78c2e2c3a50a65 0x2b6e098831494eb 0x187c403893b1481 0x26943f84ae98ff6)))) (q (q (q (w 0x12445204aeb8c0e 0x75428b4aed900e 0x2bc60b2875895df 0x1682579c08b0eb1) (w 0x53257ac5bf0522 0x12b42684af781ea 0x2964297838f15f3 0xfb41f48095074a)) (q (w 0x13442b4846e95f7 0x1adc37386ed096a 0x103457d83f506c6 0x1bd43628457082a) (w 0x1ccc38b85a90da2 0x11643a4874b1462 0x14740858aa10c36 0x1164558446f86f2))) (q (q (w 0x1fbc098847895f7 0x2bf62978a4f074a 0x13442b4801b07d1 0x1fcc3018afd095a) (w 0x1fb41bc87f90f7a 0x1b6c3a187450e7a 0x1ccc37a87470e82 0x1d2c38b86c50e92)) (q (w 0xfe457884aa95fb 0x27ac00d4af187e2 0x1e7c57883e9074a 0x16a457e847d090a) (w 0x1b443628afb1462 0x1d243a587330e2e 0x1fcc1bc846f0c36 0xeec2c487f90f7a))))) (q (q (q (q (w 0x2ba43fa87fb06e2 0x1fdc3fe81b11002 0x1fec1b881b115da 0x11be35b83628037) (w 0x16a435bc4ad0b39 0x1cbc37a88d309a2 0x1d0c3a487450e66 0x17523a1c4ef0c46)) (q (w 0x234e2ce85a7057e 0x201431187430c35 0x19761bc865c8e87 0x1d0a4f5c2fd06a9) (w 0xde43fa8805156a 0x200400d87fd0fea 0x135c0e384fc8037 0xfec50d41c789a2))) (q (q (w 0x15fc286819089fb 0xf441eb82bb1376 0x16ec52085a10c2a 0x14c42df89ca8e87) (w 0x1bd426884ad0b3a 0x188430d87490e66 0xde4276850d0fe2 0xfec3fa857f0b06)) (q (w 0x6c43df8743100e 0x6c3fd83710ffa 0x48c36687ee8e87 0x28e450d46cd8262) (w 0x6c3fd81b10e86 0x1c5c32d815e8037 0x22c1f687438d8a 0x1b8637486e09397)))) (q (q (q (w 0x28842f884ed0cb9 0x1674256836b0ff6 0x1ff43fa801b0b7a 0x201c2468a408cbb) (w 0x42c1694aed954a 0x6c4576865c95fb 0x2a2c3fe465d8036 0x2bb603483b69517)) (q (w 0x236257fc5310a5e 0x2ae43f848d9956a 0x2a7654e83109603 0x2c0e3fe8ac71001) (w 0x184a4cbc9970de9 0x2c1e2e08b05891a 0xfb2584c61d100e 0xfc43ac86c50116))) (q (q (w 0x1d2c50d84070e2e 0x2c243fd861b1516 0x184c4034717900a 0x2c2e08587ec8e97) (w 0x1fd43fe83790e2d 0x6c32e859d095a 0x236440047178362 0x1b1246cc7fd06f2)) (q (w 0x22c49546c594e6 0x286c20383f10eb2 0x2bfc1bc84ad11b2 0x16a43fe88050ff6) (w 0x201458487f50e2e 0x19740d8801b06d6 0x186c52a84768037 0x1c5e49d86128cbb)))))) (q (q (q (q (q (w 0xfa246cc3791515 0x88c1054a5586f2 0xdac5764a73862e 0x1d0432b8a7e9517) (w 0x1fbc09883150d32 0x2b64283819103fe 0x1fdc30c88d30fea 0x1fec545837107a2)) (q (w 0x167415f827d03c6 0x169c297806914e6 0x6c400d897d096e 0x13fc2bf401b8f7e) (w 0x1b6c0918476862b 0x1a6630d87470e82 0x2baa36dc08b1365 0x11dc36c87450e7a))) (q (q (w 0x1b66403879f0246 0xfb23a2c08b02bd 0xbb41ac474786e6 0xb8401982de8f7f) (w 0x2ba4311880494ff 0x101c57983ec9517 0x166c57f4ae987e2 0x1342575c01b0362)) (q (w 0x1b4437a8451071e 0x186c54887490e66 0x2bac2cf84ad06f2 0x1fcc1b88423086e) (w 0x102c3fd87f90f7a 0x1fdc3fe87f50036 0x1bd60e9890c8da3 0xa9225cc1770971)))) (q (q (q (w 0x5c40dd42a582ea 0x174626685d08377 0x12f22e9c4cd0ba5 0x5d415144bd82ee) (w 0x82e0b9820a8547 0x832107c173041d 0x5c40df420d82e6 0x1cce2648906837f)) (q (w 0xa822e7c4cd0b9d 0x5d414f42a182ea 0x1d26266890a853f 0x15822eac4cd0ba9) (w 0x132428a45618996 0x144e26485128a2b 0x146a28bc4c90a2d 0x132c2b2451b8992))) (q (q (w 0x157e265855e8acb 0x278228cc4c90a31 0x5d4539490782e6 0x7ce0b581f29217) (w 0x16da27dc4c109f5 0xd741d945b7898a 0x7d60b581f48767 0xa2a2dcc4c50b71)) (q (w 0x5b4143428b82da 0x68e0b481a2850f 0x106a2a4c4c30a91 0x5ac0f8441b86be) (w 0x6960b481a483e3 0x12c2259c16f0965 0x5bc25a44b182de 0xa260b68288896b))))) (q (q (q (q (w 0x275a486c1771371 0xd7452c49b982d6 0x27861af8a6c93af 0x26824b4c18112d1) (w 0x251c4aa49a18c42 0x18c6318800292ab 0xa319c6330005 0x18bc001462d8c5a)) (q (w 0x8e32080228007 0x5f2317c66102f9 0x19940be46418cc6 0x198e333817c8cc3) (w 0xd8a0bec66902f9 0x1af41e643638d6a 0x186e3a7861a879b 0x1932329c7410ca5))) (q (q (w 0x1ba41e6464d8dd2 0x19163588644879b 0x8a327c6b10c9d 0x1ce437540238d62) (w 0x199e39c86728ccb 0x1bfa320c73b0c81 0x1cb431646698e5a 0x198639686608c5b)) (q (w 0x198a001c7110005 0x1c441b146638e22 0x18c6373863086c7 0x19c2237c6e708dd) (w 0x1a8c31946718d46 0x5c60b880108c67 0x420c1c1830021 0x5cc008417782ee)))) (q (q (q (w 0x5d60ba801082e7 0x420c0c1810021 0x1f8c00846738fae 0x1ac63ef80108d47) (w 0x4235ac79d0021 0x1f6c00846bd8fce 0x463ab80108dcf 0x642004c0090321)) (q (w 0x3c0c8400d801a 0x6461b084b2801f 0x12d2258c3610961 0x12fc0c844b386c2) (w 0x12c625f84b08323 0x12f2259c4bf0965 0x75439944b5898e 0x1ba63108908897b))) (q (q (w 0x2432375c6231201 0x265426846ff80ca 0x201c55286d08e23 0x6c1b884370e2e) (w 0x2c0a368c7fb0362 0x13b42f8880509fa 0x285422884d108b2 0x167c25689391292)) (q (w 0x1b4420581b10ff6 0x11ba27ec7fd0036 0x1fb2396c45f08b6 0xaf407a473385c6) (w 0x115c0ab83ee8e73 0x2524494873b88f6 0x24bc49c8a711302 0x165429783a50e83))))))) (q (q (q (q (q (q (w 0x1fdc20581b109fa 0x1b441b5841f01c6 0x1ff43fa83790036 0x8842df800e89fb) (w 0x134425685310b3e 0x42c22b86d311b6 0x76c0de82e70fda 0x160c50d857f09da)) (q (w 0x13f4545880107f6 0x1c06e80e306f2 0x6c43fd87f5083e 0xdac3fe801b0816) (w 0x88c00744fd8da2 0x17ac3a482c50c32 0x13ac0ea81bb05c2 0x37407183810b3e))) (q (q (w 0xdac1e8841f000e 0x14bc0348ad9076e 0x6c27e84b712fa 0x295227ec7fb0362) (w 0x29c449485958756 0x1d3e49983108da3 0x6f23abc34f0bc5 0x38c2cf40298052)) (q (w 0x3400481748f3b 0x16743ce841e8faf 0x1f6e09883ca8f3b 0x4c43efc3ab08f5) (w 0x1f9e19683548fc7 0x24063cf82fd14c9 0x295a484c981125d 0xf742c1490d8756)))) (q (q (q (w 0x29565528806932b 0x83252bc38b126d 0x37451b4a5980ca 0x48c3cf4a6d800e) (w 0x2c07089d094e7 0x2bae31f86a49523 0x260430388cb08ed 0x2bb631f892f0e7a)) (q (w 0x11b2581c7150ae5 0x18943f8446d86d6 0xf2a586c8051613 0x1df40918a6f14a2) (w 0x2c462dd8a54961f 0x1a22589ca5102bd 0x18ec1e54b158c62 0x25442294b1791ea))) (q (q (w 0x4042294b198bca 0x11643be874d1637 0xfec5458800963b 0x22c0b04a8b87b2) (w 0x1d3e3a78656963f 0x2aca4acc95907dd 0x155c50d4b218246 0x292a592c8011647)) (q (w 0x10dc2d34a4b886a 0x24043be4b278b3e 0x20143ac81650fe2 0xfc404584ab100e) (w 0xfbc21e85c10b7a 0x1a94494859d0b2a 0x1d0431f8a710816 0x24061bc83ab1496))))) (q (q (q (q (w 0x11f42498a6f0f3d 0x2a4420f4b298fee 0x27841c58ab09657 0x16541f78091012a) (w 0x29c447a89290daa 0x24041b883bb0e82 0x12e43de87f90ff6 0x1ff43fa83790756)) (q (w 0x240627e87ff0fee 0x16f4403861d1009 0x15643eb4ab18b82 0x1fc43108807160a) (w 0x2b2c52685f50572 0x10742198b09100a 0xdc45938ab10b3a 0x240427e84b90ff6))) (q (q (w 0x188c59288d2883b 0x2b2e1b587fb0bae 0x2012592c74307dd 0x12e42ce8acb1622) (w 0x240420e8a8b09fa 0x115c4c1847a9203 0x1fb43f7810b0262 0x107c0718a6d1522)) (q (w 0x10741b589010816 0x1fd43fb83ab06f2 0x107627e87ff0ffa 0x240647a86e114dd) (w 0x158a099c13303e1 0x2a462bf8585045a 0x200453389fb14e1 0x4cc3144acb8ffe)))) (q (q (q (w 0xf2423789650cee 0x1341bd8375042e 0x1484293847508f6 0x27ec37083eb07d2) (w 0x1fe453888f51252 0x4ce1d587bd0fe6 0x15821e4ca5108f5 0x2c14588c6170462)) (q (w 0x2cbe0958630965b 0x18ca598c8b70ae5 0x2cce0b08109020e 0x12b41f4837311c5) (w 0x1fec47a8acb0d8e 0x2cde2de8a62966b 0x2ce61bd83750d65 0x12b4537870714cd))) (q (q (w 0x11f42478a4b0f3e 0x13b45624b3b8756 0x14ec59a85bd0be2 0x2c3a59ac7ff1002) (w 0x2cd4578879f090a 0xdc420e88011676 0x1fdc1d587f50ff6 0xfaa587c4fd0ffe)) (q (w 0xfc42038af395e6 0x1df423184f0966b 0x1cbc59a84f18fe2 0x23d431f86c70d4a) (w 0x10745878b37100a 0xeac3fa87fb06e2 0x2c3e27e87ff0fee 0x11ec290840b0d6d)))))) (q (q (q (q (q (w 0x24bc4c08a070d6f 0x185c58286cd0a72 0x2c3c403893b0b82 0x1fdc1d587fb06e2) (w 0x11e2587c4fd0ffe 0x4c418888070c02 0xa6429c87ef160a 0x260450387ed0a42)) (q (w 0x9f44978ac11266 0x16843be8805095a 0x10cc510843d0b3a 0x1fd43fb83ab161e) (w 0x13f43ff87fb06e2 0x2b0657583588c03 0x2ca2587caf10f3d 0x12144804b299212))) (q (q (w 0x15bc2568ae29203 0x25fc503871314ce 0x12aa571c53b0d82 0x1d641fe8b3b82ca) (w 0x2bc457183eb0116 0x107459489010f3e 0x13f43ff83ab0c02 0x2ca659487fe95c7)) (q (w 0x1df43ac81010db5 0x24043cf8b3d82ca 0x20041fd8b290956 0x1ffc30087f515c6) (w 0x18cc3774ae389fa 0x2cfe36283ea9653 0x2d06193811b02a1 0x2541e58b2f0dd9)))) (q (q (q (w 0x26cc31d81910122 0x1ef43f988f51596 0x1df408087ff0756 0x107426785890fea) (w 0x18cc3654b2f89fa 0x3c00489a89687 0x102c2d049a9801a 0x1c2c4748160968b)) (q (w 0x13b40c984e8968f 0x2a842f382d506e6 0x279e3f689e70216 0x254048837513c1) (w 0x2d260b0845308aa 0x175429381e314ed 0x2cac46985a1095a 0xbec1444b2b8532))) (q (q (w 0x16a42ea85e5054e 0x7a420584150b42 0xc44189847b04fa 0x2cac3f78131065e) (w 0x1cbc31b89e7059a 0x24e44998981140e 0x1fec402892f0c7e 0x17e43ff85890ff2)) (q (w 0xf2a0f4c7f10fea 0x1abc47483571682 0xf7c25685210e16 0x2b64129877d0a72) (w 0x7a427f8a690afe 0xeac480879f0fe2 0xfec252849d0fea 0x10745718459165e))))) (q (q (q (q (w 0x13f43ff860106d6 0x279e04583ea83d3 0x22c1fc874307d5 0x24c44df86b68e87) (w 0xc9c30683550d4a 0xff457946b78a72 0x48c1e5493187e2 0x5f429f8520937f)) (q (w 0x109c56c846f095a 0xbec17b84ed09ee 0x235c2f0847908f6 0x1c5c30c85a90d9a) (w 0x1ef43f987f90ff6 0xeac24883bb083a 0x24bc5038981100a 0x7a4403863f0e5e))) (q (q (w 0x1fc427e87ff0c02 0x11ec225815c884f 0x1fd430c84270d9a 0x200431d892f1302) (w 0x7a440388f50922 0x180427e87ff0756 0x13b43968a80884f 0x12b40c88ad90dda)) (q (w 0x1fe421385390a42 0x107426785890fe6 0x18fc40287f50776 0x1ffc1d5892f140e) (w 0x26a2213c60109fa 0x15fc2e1822903b6 0x155c38b86190b06 0x23d43638931084e)))) (q (q (q (w 0x1ffc1d584910ff6 0x13f430081e9100e 0x141c1298a7a884f 0xba435285f306ae) (w 0x1d0c35b86550eb2 0x10743be87f10796 0x13f43ff83ab0fea 0x1b3419383d907be)) (q (w 0x155c40085bb0c2e 0x180424884271482 0x1fc2225c1e9100e 0x12942fa82e90d6e) (w 0x290430b86cd0896 0x12441d584270b76 0x13f43ff81e9100e 0x9f447041e98c02))) (q (q (w 0x112e29d8b02884f 0x1fda29fc1cf05bd 0x2cdc40241e983d2 0x201c30f861d1002) (w 0x2cda300c43b091a 0x200440286b788d2 0x2c32470c61f0c3a 0x180427e8b2d0d6e)) (q (w 0xdc447088071562 0x13f620e81e90ff6 0x7a4300c6270fe1 0x24c658481e891c3) (w 0x2952540c1011691 0x200427f857f0aae 0x1074498880511c2 0x7a60f484fd1516))))))))) (q (q (q (q (q (q (q (q (w 0x114a27ec41913ad 0x40423b88e19306 0xd52498c41308c6 0x41458c4a8b9602) (w 0x1a6620986989563 0x2b8e3be8123162d 0x1fdc24787f50f3e 0x2992579c7fb06e2)) (q (w 0x2bac1aa4b0195d6 0x182429c85829607 0x24bc4d0896104a6 0x15bc35f83e89613) (w 0x276c13e85909633 0x24c2576c92f15da 0x53a498c77d0246 0x48c30b879f088a))) (q (q (w 0x1142595c11b0d9a 0x4241f389d708be 0x18ec549815f020e 0x260423d88f50daa) (w 0x252c0ad4b2d925e 0x2cde55c8358965f 0x2a4a546c2851519 0xd0c30b4b4181ee)) (q (w 0x89c32f86049697 0x12b457f85390aca 0x201c2c8858d04fa 0x14dc11385648cbf) (w 0x2d3e47187fc969b 0x5c25a8c98108f5 0x9f447e4b53805e 0x2d5617e8a5291fb)))) (q (q (q (w 0x104c58e4b578fe2 0xbcc5584b598fea 0x2d6e1ba89d69563 0x2d762318101150d) (w 0x17925afc54b15fd 0x1abc397835513ea 0x201c58d86d7129e 0x2ad43be82fd16aa)) (q (w 0x26c24a7c4130fe2 0x1bf427d4ab58116 0x2ca425844fb8c82 0x2bcc4a787f48dfb) (w 0x1b4a4a7c1e91006 0x12bc228852113f6 0x2ca620983ab06f2 0x2d3a4a7c94f1009))) (q (q (w 0x2d3e3fd837306f2 0x2d724a7c94f0fed 0x2cd25aac77d0116 0x2a2a59ac8f50d8e) (w 0x18fc35287f1065e 0x2d862568b4e9517 0x15162a28543126d 0x58a49bc9610c09)) (q (w 0xdd422689d70256 0x23a43638ae906f6 0x1fe430d88f5166a 0x101c3ac808b0f7a) (w 0x2ba61bc892a889b 0x13b42b785ff06a9 0x16a42fa85f105d2 0x1c4c39e89c30cbe))))) (q (q (q (q (w 0x200431f89390d4a 0x2d6a5b1c5f90826 0x11445b2c021020e 0x2cd422689b31292) (w 0x22c3de87f91272 0x1fc45b184070eb2 0x104c25583f10846 0x7a440187f50fee)) (q (w 0xdc44a7846915e6 0x14e4562444d8ff6 0x17c4309880109da 0x113440385c713ee) (w 0x11a457984ab07e2 0x11363fd8371129e 0x13b4403853b0add 0x1ff423d84e11656))) (q (q (w 0x1c4c370880106e6 0x23d459a8741095e 0x12d41d581330c7e 0x1fdc209844d0ffe) (w 0x200c25583f10fea 0x11a4579842303d2 0x4ce3fd8371129e 0x185c2a982c11351)) (q (w 0x171c52685f50c26 0xba4532444d8ff6 0x2bc42d4879f0bea 0x270c3f88b630cbe) (w 0x18fc49c86a50e7a 0x2cae20988071002 0x1e7c4d284851611 0x2cac3f88b3d100e)))) (q (q (q (w 0x2bcc22684a70fea 0x1fec1b8894f08d2 0x7a440187f70266 0x20041f988b8889b) (w 0x13b427f896502ca 0x48c56c86290f3e 0x11ec3fe812f0256 0x1b841bd837906ea)) (q (w 0x18fc47a87410e26 0x12d41d587f50826 0x1fcc3fc844d0ffe 0x1fec1b884230f7a) (w 0x200c3fb8133129e 0x2c44309413383d2 0x184a45cc5c7089b 0x13fc56c494f8b8e))) (q (q (w 0xba42d485f495e7 0xcbc4cf4b098c0e 0x124c498879e9623 0x7a4401813308fa) (w 0x48c24284769263 0x16a42d5874a9657 0x16345b083ec8e97 0x24e447a89c30d8e)) (q (w 0xfec3ac808b0e96 0x12ac1f883fd07b2 0x4cc3fa84131262 0x1d2e0f48803100a) (w 0x2cda498c0e314d9 0x1862536c7f1116e 0x2d543ac4b358592 0x121436c4b3782ca)))))) (q (q (q (q (q (w 0x1b663cf85f90b56 0x2cb44c0848108ed 0x1742240c123125e 0x12043cf4b2d8592) (w 0x1fd42098481966e 0x200c40287bd0ff2 0x1d2e3fb874b03d2 0xc82536c16514d9)) (q (w 0x1b725aac11b04fa 0x34c07a4b619386 0x1df25b1c15502a2 0x7a4401845916ae) (w 0x2d3c2284b57900a 0x155c25a89391292 0x2d3e09981e90aa2 0x2cb63098b2d0c31))) (q (q (w 0x200c3fa8413169d 0x7a41b58b2d03d2 0x2d5c40381330922 0x1d2e3a584590fee) (w 0x2d3e57f83d10a5d 0x1aca4d4c7fb1351 0x12641b84b57812a 0x1b343cf8619092e)) (q (w 0x11d224bc7fb0246 0xe9423a46cd8816 0x12dc2058b678a5e 0x18d43874b698036) (w 0x10ee21d8a3e8e1f 0x28fe08d81271511 0x178a21dc43b1659 0x2dae27c85750392)))) (q (q (q (w 0x15fa5b6c2bf0641 0xd9457f4b6f8a06 0x160c1cd858096e3 0x2dd61ac87f096e7) (w 0x2da625b8b7116d1 0xfba5b8c4b711a5 0x2dde1bd84550032 0x16da5bcc4b70a5d)) (q (w 0x2dee2f085e70562 0xfa25bec5c30b3d 0x18ca1dfc3c5077e 0xfb41f4804f0032) (w 0x1c9c2768b7a96ff 0x1ff40c8866509c2 0x2a542294727895a 0x2dee37684b0952b))) (q (q (w 0xfb41f4804f0765 0x19a6334870c8767 0x1fec5b883670035 0x1c361d283ea8037) (w 0x6c411383650ac9 0x6c625b8b790a6e 0x2e06275839509c5 0x2bfa5c1c0910d65)) (q (w 0x2e1625b8b7907a2 0xc8c5c3c2bb0545 0xe7c48d4b89864a 0x4e41914b8b8732) (w 0x20125c7c209171b 0x2a2e3f788071516 0x1ba613282fb0dd1 0x278246cc8d90ff9))))) (q (q (q (q (w 0x11dc1d383ad1556 0x102c4694aab88f2 0x6c1d286cc91a7 0x12b4469401b8362) (w 0x1b3623e8aec8363 0x104c4028b370db1 0x4244eb46d98fea 0x1b6436684aa91a7)) (q (w 0x104c3a58401163a 0x201440185ab0fee 0x1b3654587f5100e 0x87a36cc37908a1) (w 0x4ac469421f890a 0x234e23b845708ea 0x24e4357873109e1 0x1fd4278c8050c36))) (q (q (w 0x1b3636681e90802 0x2ae622c8ab914a5 0x14ec58ec4031661 0x1fc44d289ea9663) (w 0x19940c849a58efa 0xcdc1d5862f1596 0x151400d86090ffe 0x13e42da85b30ffa)) (q (w 0xbf42f388d709de 0x1fcc3fc84590efa 0x1cc440388050f7a 0x24bc4b089811272) (w 0x7a41c285891002 0x2cde29d87fe93d7 0x2cda5c8c8cf0ff9 0x22dc3fe8573119e)))) (q (q (q (w 0x100c1cd83910dd6 0xd4a375c1e907e2 0x16cc2a282fb04ca 0x2cde30486070b6a) (w 0xeac48681b114cd 0x15920d8c92f140e 0x2e4e29b8aff03fe 0x2e3c46c83b7095a)) (q (w 0x6e0d887ff0036 0x2cc20d8ca6d1349 0x197c25587ff07e2 0x201c2d584131572) (w 0x258449c89c31002 0xd9453889b7125e 0x120c540465f8fe2 0x12ac22c89eb0efa))) (q (q (w 0x1fe432f88030dd6 0x1fd440388050f7a 0x24e44a4861b11d2 0x1b344008a71136e) (w 0x197e3f887f70e96 0x1bae2d5841315d9 0xc9c375801b1005 0x197c23e849b166e)) (q (w 0x1fcc3fc87fb0fe2 0x1fd440388050f7a 0x260430d86af1516 0x1b34400892f12c2) (w 0xe141b383650fee 0x2e443ff401b8e96 0xfac1f683ab06f2 0xe6c1c887590116))))))) (q (q (q (q (q (q (w 0x6a32fc3f10806 0x200430d86af0362 0xc8a00dc8050d9a 0x150c2b741b183fe) (w 0x155c59646cd87e6 0x26962d488d68dd7 0x246c57f85010975 0xe7c27049eb8a96)) (q (w 0xdcc1bc84ab0ffa 0xeac486874108fa 0x10044f587ff096a 0x104c00d874b06ca) (w 0x2a2e40187f70fea 0x2a5255cc3f11639 0x14e455c4a9588b2 0x2ae61b38b2d0956))) (q (q (w 0x11f424a8a7308ed 0x1b844db8a951572 0x200447a8a710daa 0x104c00d874b1516) (w 0x120440187f70fea 0x200c3fa87f70826 0x120640287bd0ff2 0xbcc08186710345)) (q (w 0x135422a86ef05fe 0x13bc1bc84b30bce 0x147446787fd11b2 0x25242408589100a) (w 0x200449c8731142a 0x19c614c82de8207 0x13b43fe837b15f1 0x246c5b489d70a5e)))) (q (q (q (w 0x103420a83a50a96 0x29bc23b84790ffe 0x11f424a879f0246 0x1fd41c287bd0ff2) (w 0x1d2e0f484010fee 0x14e41d587270a41 0x15fc3ff840d06f2 0xe7c5c58a9515f6)) (q (w 0x1d2c25584590726 0x28543988981140e 0x201449c892f1292 0x1fdc3fa85890bf2) (w 0x6c24081e90802 0x197e32f81e88e97 0x2784097809102c5 0x275c3ff85210a7a))) (q (q (w 0xde41bd81030e4e 0x1df42068415089e 0xe4c1cf8a9515f6 0x20143de87f908b2) (w 0xe142c4801b0bf2 0x1fdc3fa848103d2 0x281c49c87311292 0x200447a863b125e)) (q (w 0x48c55541038e96 0x12ac23e84950f3e 0x24a431d865f0206 0x24bc53888f51302) (w 0xe1400d87bd0ff2 0x1fdc3fa848103d2 0x7a420084f08037 0xd52081c7f50902))))) (q (q (q (q (w 0x1fda240c8d713ea 0x1abc536879f15c6 0x6c08188010c36 0xfaa00dc7f5100a) (w 0x16a42f941039322 0x198433a81f289e3 0x19d601b81ba83e7 0x1382393c5570c25)) (q (w 0xa9233ac4e30cea 0x1d2e17382e50572 0x201620b810708ad 0x2b6246cc50b06e1) (w 0x2d5a4fac4e10726 0x11045134a6d8122 0xd9c2858a2694e7 0x2a562a6857e9517))) (q (q (w 0x26a2555c505144d 0x15441b84ab983ae 0x2bb6197835495c7 0x27d257dc32f06ad) (w 0xc042f94b1d89fe 0x18c43374b318b92 0xd0430c41a38346 0xcf430b4b378aa6)) (q (w 0x37c1514b578b92 0x289a5b4c31f0646 0x18225c5c3670736 0x1fc419c89a10ad6) (w 0x7c24d0c63f0e7a 0x1632333c62f0cce 0x23225cac9391386 0xa5c1734b978116)))) (q (q (q (w 0x2e6e18085f49733 0x2e7619d828d0641 0x18625cfc11b1525 0x2b5a5d0c553068e) (w 0x17242c689a9095a 0x141c5674ba38b52 0x2e9e0eb85f6974b 0x2ea62a5850d0b02)) (q (w 0x27dc11085c91351 0x14c41e783d10b06 0x152c5d4852f15fe 0x14c411082769753) (w 0x1214255879f02ca 0x1b845b3858308fa 0x13fc28684bb11ea 0xdac2a683fb144e))) (q (q (w 0x6c3fd8a8b0266 0x1fdc4018413100e 0xd9c1b5813284ef 0x115c0658b7e96cf) (w 0x1bb4377846f06ea 0xb3c1d681a296ff 0xfa406581c3003e 0x12c41bc845709aa)) (q (w 0x17f42c6859116fe 0x1e7c57885750ade 0x1fe423e847f090a 0x1b3420987bd0fe6) (w 0x2bc44d0879e8197 0x1c4c29c83dd0ade 0xf8c46941a38c7e 0x11d43de87f907ea)))))) (q (q (q (q (q (w 0x641f643e38826 0x1514314837508ae 0x15bc13282610c5e 0x33c3f883e30aea) (w 0x16342c985af0b62 0x1fcc3fc852f095a 0xe9423b80530f7a 0x4cc0d1841308ea)) (q (w 0x270c06586e11556 0x1b1c36a8939142a 0x13b431f871311ea 0x20045b387fb144e) (w 0x147400d880704ee 0x275a0d1c8030fee 0x11743be43e387ea 0x1fcc3fc83f50d72))) (q (q (w 0x234c0ab83ec91a7 0x1354064801f0c66 0x1ff41bc845108ae 0x11dc23a80530346) (w 0x28544e186cd0196 0x1c4c36386d50dc2 0x13b431f88f51272 0x1fec13b8a271002)) (q (w 0x6c28e87bd0fe6 0x200c209880716ce 0x61c2e940538fee 0x14c3fa40cb8a2e) (w 0x88c256853080a7 0x184c2d48ba30b1a 0x4cc49d85510c32 0x12b457f41a38ff6)))) (q (q (q (w 0x16a45d1858d0aa6 0x68c1b285050be2 0x14c00d89391386 0x68e3fb88030826) (w 0x17242fa83011615 0x4cc28889a884ef 0x1cca366c5510aa6 0x17ac2c8827d059e)) (q (w 0xb3e0c980f70b52 0x11d448a83a50a69 0x184c526847d1352 0x104c13b86cd059e) (w 0x2c2a167c4ed09aa 0xe9423d46cd8606 0x1e7c3f78535024e 0x18645d08b370446))) (q (q (w 0x28fc3cf41278aa6 0x11f424a860f08ee 0x9f436689a9024e 0x17c42fb85a90b22) (w 0x115c167841304ee 0x1b543708a151386 0x12ec1bc88f51272 0x1fdc20981a30ffa)) (q (w 0x1fd4029801b1006 0x49e51c891a80a7 0x68e23e8485161d 0x68c486858b0c05) (w 0x2b2c389873d0ade 0x1fdc1d588030c7e 0x14c3ff88010a76 0x1fec51384ed09fe))))) (q (q (q (q (w 0x68e4038b670036 0x28ea167c3790fe9 0x285416784d109da 0x68c3fe84af1272) (w 0x6c02987ff1006 0x9dc46341a396ce 0x26a45ab87f50fde 0x125c23d42778aba)) (q (w 0x1ffc1d588030826 0x1fd40d187f700a6 0x23d431d86e104ee 0x24ec09987f70036) (w 0x141c28287fb0346 0xc3454442778036 0x9f43f88355064e 0x104c23d85910236))) (q (q (w 0x17dc17485f10b52 0x270c370863f0d4a 0x9dc40188f51272 0x14c3ff87f70756) (w 0x152213bc7f50036 0x15a410b81c70cd2 0x1484293838d078e 0x285450383e909a2)) (q (w 0x23d449c892f0d8e 0x9dc3fe84af059e 0x1ffc1d581a30bf2 0x6c2eb87f900a6) (w 0x13f2029c8030fee 0xfc42c241a38822 0x9de01a8a46838f 0x2a52167c4130db1)))) (q (q (q (w 0x2d64029438d9472 0xb3a029c7f71006 0x270c49c44978e9a 0x14d62df8b9a89fb) (w 0x15a614c81ff063d 0x5722c5c2310c2d 0x8ac0aa466981fe 0xa6419046cd8452)) (q (w 0x16fc14985a08db3 0x12b446d84d08e67 0xde45c847ef8da6 0x1dc05b47f386e6) (w 0x16142a78ab891a7 0x155c52049158afe 0x12b43ce49a186e2 0x28543fa837909a2))) (q (q (w 0x1ff42768b671272 0x14c0f48a3f8a0a 0x2bfc3ff4a898036 0x134429c853b095a) (w 0x24e439e8a150c06 0xd943fa83790c7e 0x14143fe84ed100e 0x16a400d805303d2)) (q (w 0xa645694a899512 0x115c0ab8476952b 0xfb41d6809513c2 0x1ffc3fa87f307d2) (w 0x1b8430185430a76 0x23d439e86c70daa 0x1ef43fc87f70c7e 0x17c42d48807070a)))))))) (q (q (q (q (q (q (q (w 0x14c0f4846b1512 0x15ac5ba47bd8036 0x18fc352873d0c06 0xba42f885a9100e) (w 0x7a42358a890bee 0x15ae3de801b00a6 0x17dc2df89151521 0x1ef651c850b0be2)) (q (w 0x2d9c3fd856b1002 0x14c0f4846b06ca 0x2cf43fa456b8036 0x7a4235839b0956) (w 0x23223f9c01b00a6 0x1fc445b808b0202 0x1d660b287590efa 0x1d6425586c50cbd))) (q (q (w 0x1fcc2fb82e90fea 0x1e7c23e801b08d6 0x1fdc02981e9090a 0x1ef22b5c56b100e) (w 0x11ac1b28b670ff6 0x15ac400465f83d2 0x15ae00d80530cbe 0x15ac2dd8a3f0be1)) (q (w 0x6c02981e908d6 0x14e113820a8037 0x6f22b5c4af09a1 0xdc232fc50d09fe) (w 0x253c1b847599172 0x1e7e15f8ae68efb 0x1ef61b885511659 0x98613082650c69)))) (q (q (q (w 0x66627a819909a5 0x161227ac10b02c1 0x42c46347f383ae 0x22e614e83248ff3) (w 0x1c8a343c687050d 0xdac37549158daa 0x253e2ac89a88dd7 0x114a51fc36b0ac1)) (q (w 0x104c2284a898826 0x2ae627785749557 0x2a1a565c9050641 0x230a543c1010826) (w 0x260c22b48c38c7e 0x24ec3de4ae788ea 0x2bc6305879c8f7b 0x185a585c5c90be9))) (q (q (w 0x2a9400d4b0f8b92 0x2cf60918742954b 0x184a5acc6010035 0xde44e54b678aa2) (w 0x2dfe07f8a6096eb 0x1c225c8c5c30c2d 0x2c4c5374b9b8d8e 0x17a43094b138246)) (q (w 0x290a5d1c5570afe 0x201a521c725050a 0x18044008aa51746 0x128c24e87fb1442) (w 0x180600d8b0d0036 0x1cea403ca550035 0x1be436386d50dc2 0x1ffc1d584af09a2))))) (q (q (q (q (w 0xde44018ba90826 0x142c3fe841d0976 0x1fdc3fa84ed09fe 0x18045ac8801100e) (w 0x15fc0eb894e883b 0x171c2e48a390b0a 0x201c20e85f10bee 0x18043fd8b591002)) (q (w 0x174a00dc01b161a 0x16cc2a2441d887a 0x12dc47145b38b6a 0xcc06e81708b6b) (w 0x1cee10183228c03 0x1fee40f84630efd 0xc923ffc2fd103d 0x12dc29b4807840a))) (q (q (w 0x29560f1824c929f 0x2a9627b84f90a89 0x18ca31cc6391425 0xd52586c129025a) (w 0x181a5acc2f7066a 0xac619a83550562 0x2ea612a82570c5d 0x245e197891715f5)) (q (w 0x2eae095812f0c61 0x123e249848f06e1 0x2eb619482f506a9 0x2ebe12a825702f9) (w 0x2ec619182bb0649 0x2054007800d0f85 0x10cc2ce47c38012 0x26c1274bb3887a)))) (q (q (q (w 0x2ede25684e0976b 0x9325dcc1010efd 0x8141914bbb84e2 0x2efe25b8bb2977b) (w 0x107a5e0c26b0499 0xaec30b4bc38866 0x93c4838250978b 0x22fe08088be920f)) (q (w 0x2f1e234838d1441 0x138a5e4c271049d 0x25641674bcb8356 0xf4c1db42cf86f2) (w 0x1f0a4acc5370a62 0xa7419047c3902a 0x3b409b814e979b 0x544069815481db))) (q (q (w 0x7841d08a7a81a7 0x7540df4bcf8182 0x2de425b8b4c97a3 0x2f4e0d5824a969b) (w 0x2f5619180df063d 0x1f25ebc2290b05 0x2f660a6814f045e 0x13aa5edc12302bd)) (q (w 0x64c1204bdd8326 0x29ce53985f097bf 0x32e51380cb1461 0x2f7a379c6f30b19) (w 0xafc1514bdf8d06 0x2f8e15d834c97c3 0xa7a5f2c0db02e9 0x2f9e2d3859d057e)))))) (q (q (q (q (q (w 0x2e225f4c21513a9 0x18e457d4beb8406 0x6d4172463984ce 0x5cc0b8825097db) (w 0x2fc6113858097df 0x138427581d50375 0x14dc029852e97e7 0x19ee33d852480a7)) (q (w 0x65e0cf819713a9 0x16425fac2850b21 0x1a0c11e4bf793b6 0x2fee15f861497f3) (w 0x8f23dfc25b0f7d 0x4fc16846798cf2 0x8c42b24bfd8d4a 0xbc01884ea97ff))) (q (q (w 0x300e01a84ea9803 0x138a46ac46311a9 0x157430c4c0589fe 0x16ec582879c980f) (w 0x302611a800c960b 0x15fa605c4af0b1d 0x16ec3ce4c0d8a16 0x14c41e98536981f)) (q (w 0x30461fc89ca87a7 0x23be313825b11dd 0xe2609c37907d9 0xfe42ba4c1586fe) (w 0x19fe33f8242982f 0x255a60cc0971365 0x42c2294957833a 0x1efe31387be9837)))) (q (q (q (w 0x1e7260ec1550275 0x75c2f94c1f9766 0x308e2a785309843 0x22ba612c10b14c1) (w 0x28bc2fa4c278c4e 0x307e60f859f149a 0xf4c2988bff0645 0x7c4318867697ff)) (q (w 0x3400486a29853 0x243e346a3911e 0x92a3e3c82d001a 0x34004817302e2) (w 0x92c02f8b529857 0x3c3e34b53849a 0x30b65ea8b528f8f 0xc8a615c00f1855))) (q (q (w 0x30be0fb8c2d985a 0x1742618c22912d1 0x30ce30c86150882 0x2461ac00f0f95) (w 0x30de42181f70406 0x210c004800d1869 0x30e61358b52986b 0x1d262cf8b270e91)) (q (w 0x16042c283d90ac5 0xc9411183209877 0x30fe5c08380987b 0x20f2620c4b709d5) (w 0x138a621c84506f2 0xb0418f4c45896e 0x75c0e8824a988f 0x312e1b984ea9893))))) (q (q (q (q (w 0x1742626c435083d 0x162c30947038e06 0x9440fd89068b17 0x7ec2a98530989f) (w 0x7dc4ff832298a3 0x311e15c8c4698a7 0x16122e7c7030b9d 0x152c2c047039472)) (q (w 0x315e1d583e898ab 0xc1262cc3ab07d5 0xa8c1904c5b949a 0x317e0fe832298bb) (w 0x185262ec9c918b9 0xf6c03f4c618b76 0x2782631c0b7017e 0x1582632c3ad074e))) (q (q (w 0x8144ac4c6787ba 0x2d162d48b4498d3 0x31ae5e680e10b41 0x319e30a8c670c2d) (w 0x31b612582051875 0x31be60081b7049d 0xd4a0d4c1a91769 0x100c1b84bfd97fa)) (q (w 0xcc1274c7187fa 0x31d65f28c73805a 0x308a63bc2e505be 0xe7c5774c7983f6) (w 0x17da63dc5f30bea 0x174c21e836715de 0xf1452b4c7d98f6 0x15bc10c81c9055e)))) (q (q (q (w 0x187c2b886050c06 0x180e1b98bb6878b 0xb2453b80650641 0x8b41254a57857e) (w 0x1841074bb7844e 0x6146248c7f849e 0x15c2640c1d703a2 0x321612d8c8389de)) (q (w 0x27da643c5970975 0x186259ac54b166a 0x13fc2c04c899276 0x32361d58b3e9917) (w 0x26ea647c0810499 0x152c30a4c91874a 0x24bc50385229927 0xeac23c4c9583da))) (q (q (w 0x32662028370992f 0x13424cbc99709a1 0x14ec56246f38de6 0xd1430b4ac58c3e) (w 0x32760f685229937 0xe4e1cf8393119d 0x93a64fc50709c5 0x107a650c4e303b6)) (q (w 0x902651c381000e 0x118c5584ca5925a 0x329e172829e9563 0x32a62a6850106e1) (w 0x2b9a655c47d0c31 0x118c3c04ae78826 0xe6c28d4cad906e 0x166407182a4995f))))))) (q (q (q (q (q (q (w 0x15f41264cb1857e 0x1022659c39b0a2e 0x22a265ac36706d6 0xafc16f4cb78756) (w 0x32ee030824a9973 0xb9416f80db0549 0x243e103890e997b 0x1f265dccbb049d)) (q (w 0x7541274cbf87be 0x143461d4cc183b6 0x12e40d58c2a9987 0x80c5f24cc5898e) (w 0x203a5f2c3210646 0x13245774bb99772 0x2bee3108afa95df 0x3b2509c61f1425))) (q (q (w 0x3c3eb40ed8676 0x1a8630e86a08faf 0x1bfa663c1fb1781 0xda454546ff898e) (w 0x2d6630e8b589517 0x3212654c4cb1951 0x189c31c4c858c46 0x30a60b58c288c73)) (q (w 0x330a63dc9b518f5 0x18745294cc3830a 0x2dae3118b6a94a7 0x1512353c6210d4d) (w 0x130455245458986 0xac631082b0954b 0x65a2d9c4c30b65 0x14050419782d2)))) (q (q (q (w 0x1c088409f813e 0xa7463540a1821e 0x4463108916821f 0x27aa14ec00b17d5) (w 0x1884588491786ca 0x1f1e41687c693d7 0x2c4659385d50b3d 0x1a9a5f5c1b30e95)) (q (w 0x12dc54246a78672 0x12bc2694a85919e 0xdc26e8bd098d7 0x32ec113820e89bb) (w 0xd942b14bd18496 0x33261bc84d48ac7 0x12ca665c193049d 0xf3c1db4ccd8dde))) (q (q (w 0xdb42658afe999f 0x6f2669c4c719a3 0x160266ac2a5000e 0x228266bc4c90996) (w 0xb41724cd986f2 0x14662b1851899b7 0xa6c61a81f90301 0x165443f45638522)) (q (w 0x138c5c0851a8b2b 0x13b41b9899899bb 0x228427788b499bf 0x14bc034820a99c3) (w 0x111407a4ce38a62 0x339e24a861699cb 0x1592674c29105bd 0x229a675c53107a6))))) (q (q (q (q (w 0x2fba676c89909de 0x3c35e4cef801e 0x33c64498009001a 0x289261fcc3f09d5) (w 0x21ba512c3a50756 0x33d64358cf38b56 0x2a4267bc3ab0a4d 0x40a548c57f07be)) (q (w 0xe8402241038756 0x33ee1ef807e99f3 0xc8267ec0d90641 0x14ac2c04a5994b2) (w 0x1d2614c874899ff 0x19c458881af0971 0x104c2c64d018532 0x3416113831e9a07))) (q (q (w 0x5da683cbd50d79 0x131c004800d001e 0x342e14687d69a13 0x174a686c00f02e1) (w 0xfe43b84437886e 0x22bc2d588aa9a1f 0x14f629e86b29a23 0x207a333c2150ccd)) (q (w 0x345640e8d138b56 0x2f5419180670275 0x34660808a889a2f 0x2b1a3fdc7fb101d) (w 0x13bc2f14d1b895e 0x347e1028c2c9a3b 0x348608f811d0c65 0xc94191833f1a15)))) (q (q (q (w 0x349606c83249a47 0xcc1704d2785c2 0xb82694c2990ce2 0x34ae01981ad1a16) (w 0x1742696c4631511 0x28fe6338c33147e 0x17da66dc02f19b5 0x27fa697c39b0732)) (q (w 0x942698c32500be 0x34c418f4d338366 0x34d61148cba9a63 0xb82693c2971a4d) (w 0x27c44764d3781b2 0x33ac11685309a73 0x146628c8c3a9a77 0x342a69ec1b505bd))) (q (q (w 0x34fe17082e5035e 0x1a8630e873f0d41 0x181e23b8b450c0d 0x23d431f86e10e7a) (w 0x17cc20e85f68e7f 0x2a9422f85e0968b 0xb4a552c61d0a8a 0x31246844d41850a)) (q (w 0xc0c6844d43988e 0xcf41904d458602 0x23d436383ee9a8f 0x25064a083529a93) (w 0x1e34006800f0ef5 0x1b9a6a5c78d0012 0x221c007800d0012 0x353604588ea8dcf)))))) (q (q (q (q (q (w 0x353e007800902e5 0xb7a460c8c10481 0x4843d54d51851e 0x35560af88ff1aa7) (w 0x19ee0f6867b1205 0x21d26abc5bb0be5 0x4c46a94d59895e 0x17c425486129aa7)) (q (w 0x13342e38a388953 0x29aa254c5870952 0x3fc3c34d5b8756 0x6744f64d5d8216) (w 0x53c02c807c93db 0x48c3d14d5f82aa 0x1e0408088269ac3 0x2ee66ae8bb89ac7))) (q (q (w 0x23fa6b2cc591031 0x426b3c23f11f2 0x243394d69801a 0x19ce441800d001e) (w 0xfaa351c00f0d45 0x359a441c23f125a 0x2fe430d492d8112 0x359e14288b097f3)) (q (w 0x29c2496c1ed1259 0x25c1f74d6b8c3e 0xb526b7c3791adb 0x1345f44d718216) (w 0x19a26b9c241047a 0x19e41a94d758242 0x35e612d83569aef 0x15926bdc2ed06a9)))) (q (q (q (w 0x33f40b84d7d87be 0xb8401982c914ae 0x295e15f82c505be 0x57a6bfc09702c1) (w 0x23c3184d81812e 0x96404488c8811f 0x2fd62098bf49b07 0x361626684c90be1)) (q (w 0x15e03080571811 0xfac1bc83ab1131 0x22dc424406187da 0x75c13c48b7941a) (w 0x189c31288ac941b 0x361e005829e9813 0x2f405c81d904f1 0x362e1778ac09b13))) (q (q (w 0x288a6c6c2990b41 0x19543254a238316 0x21bc67387a89b1f 0x2a32673c32f065a) (w 0x2eda546c80f1772 0x2240af4d91836a 0x233646683529b27 0x107a130c2610e55)) (q (w 0x162465e4d959262 0x138c6608cdc9b2f 0x366e0d387ce9b33 0x249a698c2031a61) (w 0x2e041b84d9d826e 0x3686511820e9b3f 0x30fa6d1c9fb0a45 0x4c442f4da59802))))) (q (q (q (q (w 0x36a60d9824e9b4f 0x18a26d5c6a513c5 0x94c4f5412d825a 0x36be27f85f29b5b) (w 0x36c619786211605 0x327e25b81ab193d 0x160a6d9c0f71365 0x18fc6d54ca99952)) (q (w 0xcbc3108dab901e 0x368c6b54db5907a 0x101c2c14d6b8a76 0x9bc13587ce9b47) (w 0x36e623e84aa9b6f 0x35026ddcdb5104d 0x99c60b4dbd9772 0x169c593841e9b7f))) (q (q (w 0x370e35b8a389b83 0x181e4b089810c0d 0x57c189808114a9 0x2956040824e92c3) (w 0x25826e2cbb91365 0x371e30d88e90c7a 0x93c0f1819313bd 0x24d40b149df849a)) (q (w 0x2ee416949358626 0xd141a387ce9b93 0x37362818c549b97 0x217a4ecc5a913b1) (w 0x1a9432a8dcf918e 0xbb419383511ba3 0xd626e9c253101e 0x16ec43686251ba2)))) (q (q (q (w 0x21bc24a8dd30c2e 0x3746129880f05da 0xd4435286550cd1 0x37443d4832d0242) (w 0x374640782ed04a6 0x29044fb8cc517a1 0x21b443485bb12f6 0xd1c6d586250c4e)) (q (w 0x2ee46e88327068a 0x21bc24a88270f0e 0xc3455f4dd39b76 0x21b43128dab1526) (w 0x12546e986170b76 0x2ee440782ed10de 0x209c6dd883d0f0e 0x78c0c9824a9b57))) (q (w 0x24cc31b831305aa 0x19a417686570cb2 0x36ac3d4832d0242 0x209c3c38bb91ba2) (w 0x36ae41e8dbb101e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,1425454),(17,130868802688602808906743815),(20,1035923583082487945),(41,8670987639222433071242),(43,584376614251204040031361687691),(48,100953940049925980071526414),(71,122406174417886808991981574),(79,11678122127),(80,1491095),(101,5111783787408652626005325860470984),(105,8117414157133615882380),(118,8117409665079062012051),(129,1292591923034980366),(135,1099011912359174291),(136,4611978784841981575194),(147,9335137998015416795348),(150,117570471193471488425607174),(153,918844286824349742),(158,12483526811),(159,3383607),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,194621209362531),(203,2089335797133173826439968242941962),(204,13208413748962376736809),(209,284756435538809090376894529542),(210,10847144912192706764806),(212,792729753027223687),(216,1058449279075852442),(221,819750800968704134),(222,1035923583082487942),(223,1035927981128999046),(227,132506721845329),(244,133604085973038),(248,10994520702001000833034),(249,2150183021712667094620374800023562),(250,10994736881380184383498),(261,837765199746654346),(262,1053937981860438154),(263,1053944578930204810),(271,68457777383735339923533166142359355421),(304,112736502093620529255030818),(315,14564253847),(323,11289668611578937106450),(324,282280554095039643588122443794),(325,11289920815357093109778),(334,8929066404873044705419),(335,837769598330101906),(336,1089973376620331187),(337,1089971177462849682),(338,1089973376486105234),(344,14020966716625669070901),(359,34760417753075723381850126),(394,1121528814205984976),(409,702630265642000443),(433,14794739153262386675778),(454,8892389116999087325389),(457,1094503917571219657),(473,100957481266341228285886534),(479,183624683593798),(482,34714767393885933500583382057903757640672481845282),(484,1292583126337929242),(485,157236001456153),(486,129661279064764051601571852),(489,129207784546474),(497,2292159900726657648031019934302214),(525,12470512453668838203410),(526,1135041812513890484),(531,100615380738099),(539,1135041812513841332),(541,9335169527061367455961),(549,4722929494952654798896),(550,9335151511563212128460),(566,136354006147272),(567,14942313105852063088706),(576,792358097817877920941605396536),(583,125359158263965),(587,4722884453457749278807),(596,9335174030111239110832),(600,194620672491619),(601,194621209395299),(602,16242262243),(604,15705358563),(605,16242229475),(606,136355079839911),(622,128106460790951),(632,136904768422005),(634,157236001693710),(637,2271889873848535090615370251567138),(638,3039360),(649,1117024664621465800),(650,1117024664621465768),(651,1080992019110232232),(652,5111781311226231937892171847663784),(653,1117024664621220008),(666,1121529912375042229),(670,153825742750172195952898288657786420150278),(671,828762948696940713),(674,2535581007851665260734022372622370),(676,13429788193594314162220),(687,1135039063399416012),(688,1080994218401956012),(689,601694174053664785228046057536),(690,1135039063399170220),(692,8966176069101918019757),(693,13208386729564038815814),(709,139104597278893),(714,100954603655339870280933456),(729,2535600817311215543840439949131810),(730,614091710584585833374241325254),(731,13724936101522781667380),(732,13724936103172250435636),(738,129758144053323),(743,9150688575525389566132),(744,1117027414004367540),(745,1135041812513849524),(746,1135043461982617780),(768,116009685147786),(769,127558851780679),(771,8458366497383761163934009743867930),(781,3539072),(788,14351864145614343323654),(789,13651153631026661179442),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3449143),(796,37783101309046965024546833),(797,3514655),(798,3547451),(799,3383424),(800,14499591230488700059682),(802,3547409),(803,2269453),(806,3514649),(807,3547417),(809,3416349),(810,3383583),(814,576511335945879578),(815,9187564044322335940742),(816,14647165183078376472610),(817,14794739135668052885538),(818,3187043),(819,2028392006581302911773276692037642),(820,157233853972505),(821,846779546028261515),(824,1094477526137757862),(825,1035926881885814886),(826,8560329705972183711912),(828,1445681871819456550),(829,32644945066125572801159182),(831,576486593645559822),(833,3547439),(834,11437526296992653131814),(835,14757656497436332810258),(837,1400689857218936880),(838,1400652473420890154),(839,2548015),(842,3547447),(843,3383611),(844,4722884447410435317789),(846,32644945066126123295170586),(848,563016481593065532),(849,8929251051358054056050),(851,4612208486566060294173),(855,3547457),(856,1080944184179867760),(857,2028448957264014187361744988487686),(858,702641815480746012),(859,1121529914053157077),(860,15052993570294320398402),(862,1116972981198831736),(863,3023183),(866,2744448),(867,3514703),(870,8117364624684741795988),(872,4722848424660730306640),(874,3514711),(876,1094478076094898330),(877,8590114833),(880,3514715),(883,1053941280395296874),(884,96718677800186443045756969),(885,9335169527061703000269),(888,3383655),(889,35063091988392191936053318),(890,13423141001),(891,1616840650576674838),(894,262474119589653374185372729350),(895,1090000867430719627),(896,2974017),(897,1085495068847669424),(899,2974043),(902,183632065593358),(903,13466573562360965169186),(904,1544791853705740358),(906,3022976),(907,1139544861982884040),(909,3383667),(910,1053908840372183095),(911,35063092006408789468790858),(915,1139544862318362829),(918,122408203798455938494070850),(920,3449209),(921,1121529911972421813),(924,116560246251666),(925,846779546028163211),(927,601692661014597148005957599258),(928,4722776358269995270214),(929,62127373238289),(930,19193348113),(931,183631797157902),(932,76171477315281164759933111),(933,8929061901822569136274),(934,2809984),(935,1292566082363998234),(939,930969599633468175431185702961),(940,626472924366164552817562976456),(957,80273610948632),(958,76473745632148873807495368),(974,134156727894228),(975,134702725243034),(990,76473708765686172980248776),(991,11806425149669825175577),(993,819754099772031030),(995,837768498281513018),(997,80273610948672),(999,98967590600790),(1001,80273610948698),(1003,1026919683100868776),(1005,1288079527045980185),(1007,1558304301049856026),(1009,1558304301049856059),(1011,11806492703664504242205),(1013,1135006073687965820),(1015,1544859473737998406),(1017,1085495067505270953),(1020,1288079527045980215),(1021,136351656386614),(1023,9150404751430072582169),(1026,1540294300318351379),(1027,1058448728716075162),(1089,2951812344557387202574),(1102,1089997560506671187),(1115,1080959577744613423),(1116,1094477525197996179),(1117,2629919),(1118,21542158358),(1119,396364600662237198),(1120,1616818657659502606),(1121,4722911480553876947000),(1122,1292603466162077744),(1123,157236270161942),(1124,4722659247634971279374),(1125,102816283074587),(1126,13909421528067460235312),(1127,1094503917638443206),(1128,3383599),(1129,53199119357155448965939336),(1130,113643749955257344492838937),(1131,576527280542253112),(1132,9187564044325960188108),(1133,3481959),(1134,100617260703894),(1135,3088512),(1136,1562797455048327190),(1137,74962256293719262832951494),(1138,12359895052267089952816),(1139,576522881690370096),(1140,3547423),(1141,70374851567630),(1142,1058448728514674830),(1143,34156139369243293977493518),(1144,1094478076094898346),(1145,11806492730053185962031),(1146,3506304),(1147,2351232),(1148,2482463),(1149,96719821529831566045831224),(1150,101167351095319),(1151,157236270161934),(1152,576529478961553437),(1153,11142315338119512449038),(1154,1094477525801844870),(1155,8633913992245169733770),(1156,2842752),(1157,851278747542053002),(1158,576519582350270546),(1159,1062978716488294539),(1160,1085496714558021771),(1161,20334198798),(1162,3039575),(1163,9335142504913780211913),(1164,38688024574646132826062890),(1165,1139543212648366288),(1166,1044962122311065775),(1167,21542125582),(1168,4722659249833994534926),(1169,851266649557827642),(1170,1121530463808848073),(1171,80273610948694),(1172,3481935),(1173,70374113460238),(1174,3948013091778749390865),(1175,3408000),(1176,1035943925054292115),(1177,3416379),(1178,2213875024314650247182),(1179,15385161086953331720252),(1180,3440768),(1181,139103523545288),(1182,1040432131049119914),(1183,3481903),(1184,316932297315487604913977212942),(1185,1292563332980850710),(1186,1292563883072208918),(1187,16980418780),(1188,3449175),(1189,2810143),(1190,396364600662245398),(1191,1094503917571096746),(1192,3088727),(1193,1292563883072307222),(1194,626472622208433566263493066932),(1195,4722830383871055749134),(1196,129207784259722),(1197,3246987283430272843790),(1198,136351656362041),(1199,1040432131183337622),(1200,94911229170088297789612058),(1201,9187573042176412975271),(1202,14315123807345938333762),(1203,16980418748),(1204,56826413437437686706446470),(1205,1139547611231617208),(1206,133606032556210),(1207,846779546229497995),(1208,103366643826827),(1209,824241204979908742),(1210,1058448728581857446),(1211,1062978718233223343),(1212,18136064257745605194104854),(1213,1139547611231699122),(1214,1094504467595583658),(1215,3383631),(1216,3416411),(1217,2842967),(1218,1094503917571162290),(1219,170975803129870),(1220,16644055165),(1221,9298280537558256320614),(1222,1139547611231748312),(1223,16644055153),(1224,2744607),(1225,1085494517078286505),(1226,1085489020191482032),(1227,1508763056686776390),(1228,1044962120432017583),(1229,1040432130981970062),(1230,1134992872366907451),(1231,70373106745392),(1232,626472924476876542457211945160),(1233,133046746112064),(1234,1103452285570842680),(1235,13208413754460270542886),(1236,810743601982406702),(1237,16309330130),(1238,1085495067505434797),(1239,74962293209726508034556072),(1240,8590147598),(1241,8590114830),(1242,16711983288),(1243,3481969),(1244,2170465435547780508135207559380998),(1245,129206173802669),(1246,1135039063399211180),(1247,1288079527045734425),(1248,11806492703664302841873),(1249,3449203),(1250,6494024117452704669832),(1251,76171219020309195453202601),(1252,102816753819802),(1253,43985162944529),(1254,1855553419583389752),(1255,1400645325454360590),(1256,8633918497494601515146),(1257,16616688732438838669006218255830958086),(1258,2028404384168011861222355525255174),(1259,247615514018863101733507317766),(1260,13873055053439984148536),(1261,3416435),(1262,47283362537527),(1263,435807789572207562141324427286),(1264,2028466291749516060052333485178886),(1265,11806492715209779019831),(1266,136343804387383),(1267,183623811153937),(1268,11142297321521912561678),(1269,68723839295536),(1270,31435871654542306642878486),(1271,129207784136843),(1272,129207784038539),(1273,1139543212648317098),(1274,127558852821209),(1275,1139544862318485724),(1276,1445686270402904086),(1277,3481963),(1278,139104060407989),(1279,103915594293390),(1280,96218677321870),(1281,11585073225236054728730),(1282,13355929156954310008879),(1283,3416427),(1284,1085497268072218825),(1285,1080959577744744497),(1286,1080965627274182828),(1287,1116927895785627673),(1288,1062970470955974720),(1289,13577366650333239574576),(1290,3449191),(1291,8560262096448073392192),(1292,1080963428250878096),(1293,74962293209726508034818248),(1294,851282596235452572),(1295,1400645875545751590),(1296,136904500256972),(1297,16644513965),(1298,1062942976655319104),(1299,76171514204269013838266580),(1300,113643749955257344492765209),(1301,1053905541636317248),(1302,136903694680169),(1303,101717040849064),(1304,75264635363109006095352008),(1305,1914089222441615402),(1306,69519986937908557633470598),(1307,8486326530506415587462),(1308,132506453704913),(1309,9298280542513307254996),(1310,1094477526070542490),(1311,626472622208523650349258932396),(1312,1139547611231781084),(1313,13688002049638943612954),(1314,954875282531164297),(1315,14564253830),(1316,1094477526070509718),(1317,133605831188693),(1318,136905573990569),(1319,1094498968359362743),(1320,2842911),(1321,563016481593032760),(1322,96768768655375),(1323,134702725259445),(1324,70729097265498520043225259),(1325,127007620407462),(1326,1099011915513651410),(1327,3210003717241516040217),(1328,252231819058135054),(1329,1121530463808970968),(1330,1441220604597829661),(1331,13356005721448725102666),(1332,1121528813870252208),(1333,414381198463688726),(1334,247613398103517356855681761295),(1335,1558304301117038621),(1336,3473536),(1337,76171514204269013838307544),(1338,129758143275051),(1339,134702725243050),(1340,157234122432534),(1341,62871522110316105037914252),(1342,8590319642),(1343,101167352135815),(1344,6937292216377845716658947809886233),(1345,1099011914909311159),(1346,1094503917638443208),(1347,4243161012903637884942),(1348,12618090910408166268950),(1349,9298280542513911234761),(1350,6715132804070384271386),(1351,950360688727310483),(1352,9298244509318241714317),(1353,8590147606),(1354,73450729886136926427529384),(1355,9187577559523492823249),(1356,1067482319471329453),(1357,1085494518957400233),(1358,576493741612089370),(1359,576529479565672508),(1360,576509136654090295),(1361,70374851567638),(1362,4192710258614144095408718211193115768867061794),(1363,1035925232752582790),(1364,9597616150),(1365,12618090910408166268998),(1366,576517383058546710),(1367,576529479565672540),(1368,38690090862199362336251929),(1369,157236001693722),(1370,8590147601),(1371,576527279736946744),(1372,111225898316026437949849648),(1373,183632468197446),(1374,576493191252230170),(1375,576491542320398358),(1376,70373106712624),(1377,8523413676186859257991),(1378,563012083009781840),(1379,13208413754460270772294),(1380,1950088878576943126),(1381,8965964399367460831366),(1382,109413756493959),(1383,1121523865061089449),(1384,824256049930616982),(1385,8486331036855090659496),(1386,1121523865060974759),(1387,1121523315976634537),(1388,127558852821192),(1389,1414180314733232170),(1390,1044962122311065769),(1391,1121529913046130869),(1392,112163810771143),(1393,9335119983616638746824),(1394,1414180314800414762),(1395,34760011924705551143452694),(1396,576517382991380494),(1397,2629760),(1398,11806492736650255753272),(1399,1080992019110232231),(1400,9335147006313780453588),(1401,1121528813870399688),(1402,1121529911972389045),(1403,544757696995555425099690688652),(1404,1612413468148555846),(1405,1441220604597854256),(1406,1396163716999209010),(1407,129758144512204),(1408,576529476142694429),(1409,70373106745400),(1410,1139547611231781090),(1411,139104530301141),(1412,940909693458729988909940834361),(1413,1139547609419415733),(1414,15089733922307694616582),(1415,1139547609687883957),(1416,9298276039463032750258),(1417,481935743770664974),(1418,11326598117525976858630),(1419,70374582861849),(1420,38689795678274731679236166),(1421,1540279456911474713),(1422,1121528813870399705),(1423,19193315345),(1424,1288079527045947421),(1425,626472622171585122908373622984),(1426,40686628061198),(1427,133605831123122),(1428,34760602292582301121052759),(1429,1558314196654506013),(1430,9335169527061367455956),(1431,188567989174286),(1432,1139547610493149365),(1433,123623216985055448723996682),(1434,1139543212648267957),(1435,1139539913106481325),(1436,2028456387322249135360833805762570),(1437,990910679237238929),(1438,508956790638223377),(1439,70374113493006),(1440,10134487066),(1441,12507189738243388162054),(1442,9298280542513306992820),(1443,24360697870),(1444,6937292216377845716658947809886230),(1445,1139544860908806301),(1446,76171292834334579537576138),(1447,129758144512221),(1448,1878051077896093722),(1449,792729753094414482),(1450,103366642786331),(1451,1139547609687875765),(1452,1441220608355999797),(1453,2028466291749552949036331521163270),(1454,544983389170769934),(1455,1139543212648317132),(1456,3039579),(1457,66498742345067554189582476),(1458,247615514129584100224161562647),(1459,1139544861915709645),(1460,8929070911221921120426),(1461,113652604392412726822567977),(1462,1103485275349622938),(1463,1085497268072218793),(1464,623996742166823858302160109778),(1465,132506990485680),(1466,463918595743891473),(1467,12619077197077225750535),(1468,1094504467595583690),(1469,222108463186019),(1470,1139544311555596466),(1471,252231819058159630),(1472,127008761258150),(1473,2028448957264014187361744988528646),(1474,1094504467595583709),(1475,1089975025887764626),(1476,8929066404872709161106),(1477,76171514204266814009647305),(1478,846779545692643467),(1479,1058449279075721355),(1480,1139544311153000629),(1481,76171182131347189529133243),(1482,576524531696156754),(1483,4722659247634971279377),(1484,842273746773524627),(1485,2974031),(1486,842273747780214938),(1487,10402922518),(1488,1139539913106366621),(1489,76473745654662473696542925),(1490,1121523315305275561),(1491,1121523865061040297),(1492,117269494144196338226946082),(1493,14942272563556993163270),(1494,11806492703664504217625),(1495,122105197422654854925770786),(1496,102816485294234),(1497,133605831155925),(1498,792729752825897095),(1499,130303873360038),(1500,1490967),(1501,1085463728873414798),(1502,1058449279075868826),(1503,1094503917571219669),(1504,1085463729074946190),(1505,14564352146),(1506,1139544860908757171),(1507,9187564045425740382425),(1508,1085463728604979342),(1509,1044962122311000233),(1510,1094478076094660755),(1511,8597119583838905966732),(1512,8744810635517526139046),(1513,1040428282691272873),(1514,103366643761299),(1515,1085497266528559277),(1516,544755278406032920444406988938),(1517,157236269916174),(1518,127008761233447),(1519,1950150451093954574),(1520,1103514961828012178),(1521,1135011021960085660),(1522,6936818041062713122950),(1523,8966135548799832473746),(1524,16616688737389691836617105506075492358),(1525,73146875099735434166681735),(1526,1040432681274695830),(1527,788210208669253766),(1528,1085495065357689003),(1529,8523413684433464967302),(1530,111829918476942290041921591),(1531,1878064824006098994),(1532,576487143736950822),(1533,1139540460714762419),(1534,316932297315487608762469318694),(1535,76171182131347188388020378),(1536,127008760782983),(1537,1040455769877831815),(1538,1121528813870399654),(1539,1139531665762648237),(1540,136355549028417),(1541,13651113095330943262770),(1542,1121528814205796553),(1543,1139547611231699156),(1544,62127104802833),(1545,1504258906229702670),(1546,69520614073150672412409991),(1547,13577380161131920097297),(1548,8590319638),(1549,1540279456911474743),(1550,544750442702745451429784289418),(1551,1121530463943147702),(1552,1121530463204548777),(1553,1085496717980573866),(1554,391843957598208014),(1555,1135039056150757441),(1556,163425616307353245215308726278),(1557,8412526042313250930856),(1558,846779546095444138),(1559,846779546095444141),(1560,56524108186547236784939142),(1561,9335169527061367193780),(1562,98967590600768),(1563,6899893027719043416128),(1564,8892118868581959295122),(1565,9298244509318241452204),(1566,102816283992218),(1567,127008760971398),(1568,1094503917571063974),(1569,15435620416),(1570,1094503917638443174),(1571,102816753819818),(1572,101716571013289),(1573,127008760971335),(1574,14832787602),(1575,6862977020473640075402),(1576,1139539913509036205),(1577,842269349196808334),(1578,1139543212648366256),(1579,1504261105521393734),(1580,1504261105521393678),(1581,9187577545776107536564),(1582,73146948904731627220058258),(1583,846779545893945483),(1584,1139547611231781052),(1585,435806883542358030672054009992),(1586,247615514129579596624601300998),(1587,9335151511563211866284),(1588,1058470169796796554),(1589,13208386729564038815782),(1590,623994626140594960057253593254),(1591,1040455770549117063),(1592,125358554357905),(1593,96768768532615),(1594,806241102067851402),(1595,6789226074625692450954),(1596,1085496717980590253),(1597,9187577558973266985127),(1598,5111783787408652626005323712725159),(1599,70729023428980979902275750),(1600,1053944579802652841),(1601,111225898316026438285582384),(1602,111225640025577860217970735),(1603,134705611301043),(1604,1139540463399272636),(1605,1121528814205984944),(1606,576519582283071502),(1607,96768768688143),(1608,129205301256267),(1609,1139544862318485692),(1610,4722852930459850465327),(1611,1558304301117038618),(1612,8892357580805304320145),(1613,1139544860908757149),(1614,13355929156955920621615),(1615,9187573052624927580329),(1616,8523413671788208767118),(1617,116562394153159),(1618,1508732266602610702),(1619,56221839824645732097507474),(1620,72846451650961772264423600),(1621,139104060145757),(1622,1116994968142667834),(1623,1117024664621293736),(1624,134704335896755),(1625,70428415436174596618125454),(1626,131955691233424),(1627,1135035757280059467),(1628,1103483076057931942),(1629,96768768655499),(1630,8929061902373466046630),(1631,1067447679351627914),(1632,128104850071694),(1633,9298280541963685331113),(1634,70730536080009972552138919),(1635,1085496714558021774),(1636,1612345848116207654),(1637,96768768458791),(1638,224308023345251),(1639,14027415690),(1640,15772459234),(1641,1925349),(1642,599232499111751435999570624679),(1643,16175112368),(1644,1135033558256771143),(1645,101167351849095),(1646,9150666051479267508390),(1647,1040432130981437511),(1648,9298276032309361516649),(1649,8707921672960638042284),(1650,134702255218834),(1651,9002857831983569412155),(1652,1094475876803190950),(1653,9298240006267967209642),(1654,9150639029324163661929),(1655,564555066033151200969620537478),(1656,1116991675178483832),(1657,1134973634403524694),(1658,1135040155125456982),(1659,1630361895557619754),(1660,128104380047494),(1661,1067447680156934282),(1662,846779546229465235),(1663,8892389116999019921579),(1664,5111781311830583955540573393682601),(1665,13651113095330339184727),(1666,1067456478330634413),(1667,74960337634145321691955320),(1668,124806650757288),(1669,8412557571359201657000),(1670,68915413320611904489603206),(1671,1089950282312196177),(1672,9298249016208954138736),(1673,9150404784419448447030),(1674,9150675031733708955702),(1675,914334090999971996),(1676,12618090910408166268953),(1677,108203325485551235583762502),(1678,113643749955257346237980728),(1679,1058449279075877039),(1680,15089733908563463725062),(1681,68915671624569631903293594),(1682,842270998262898835),(1683,842274297670353043),(1684,1094477526137757831),(1685,68915671629080378624761991),(1686,103367622207080622914215958),(1687,136903225057464),(1688,842270998598623371),(1689,824254950485901447),(1690,851276548451647627),(1691,828762948696760467),(1692,8670987630975357599883),(1693,9298240006267967250602),(1694,1040432681274720431),(1695,69823878640316744065187990),(1696,11437499272096421175318),(1697,8375664084311025746090),(1698,1121521114201645228),(1699,1139513522210095258),(1700,70373710807054),(1701,98967590600728),(1702,70374851567633),(1703,8412526040113959207050),(1704,828762948898177171),(1705,10469466139),(1706,157240632238094),(1707,1139547611231748280),(1708,1035891143395270746),(1709,481935743770910742),(1710,450583),(1711,544755279439118145865691332752),(1712,837755298705260571),(1713,12482723863),(1714,100953939833753197487767566),(1715,9150674997644418801715),(1716,564555065922452710034360025104),(1717,563012083009732650),(1718,183623408468015),(1719,1504258906229653551),(1720,1396163716999208998),(1721,3367548648892260790728930442054176270729756678),(1722,1288061932712206361),(1723,316932297315487604913977245734),(1724,11806492730053185994799),(1725,11806492703664571342873),(1726,1135039063398908045),(1727,19193520150),(1728,19193520154),(1729,4722659247634904170513),(1730,16711983320),(1731,837769598330101899),(1732,594274089419844137426158207116),(1733,576527277119430704),(1734,1099011913835569335),(1735,2351385),(1736,1067480117562171565),(1737,157233317101585),(1738,1035944476689227950),(1739,6863017558368784269427),(1740,74962256293718159898493070),(1741,6752319075129434103894),(1742,6899789433930282745942),(1743,8523422707027896008870),(1744,9150639005139740221578),(1745,132506990280849),(1746,127008760971407),(1747,5771845659),(1748,824255500577259655),(1749,8965955389421037936726),(1750,97315168198715),(1751,1121530463808970936),(1752,68723839295544),(1753,10134487054),(1754,100063947440187),(1755,1085466478122491990),(1756,118761215754333),(1757,102266796220502),(1758,11437801044057981911095),(1759,13577380161131920236561),(1760,133605830836370),(1761,9187573055923462897873),(1762,12214861838),(1763,6494042114253323198490),(1764,1396215943801528370),(1765,1139514620849135702),(1766,9335137998015349260457),(1767,157235934617622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049199,get4 s2049199 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049199 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e466e58b910f9d 0x12aa214c4290b71 0x8cc65f45b9880e 0xa146d5886a997f) (w 0x372e407882704fa 0x2ee412989f906a1 0x27e6407878705da 0x27e4530808113bd)) (q (w 0x1e1c4078bb905da 0x54c0b28cbe93bf 0x2c06f80d5029e 0x18642cb8cb117ce) (w 0xc9c4378dab0c2e 0x20f44ef832d0f52 0x277e4138dbb1b96 0x3504349863b1b9d))) (q (q (w 0x2ee417689df10d6 0x20f440788270f0e 0x27e6285870293bf 0xcb4090874f1ae9) (w 0x277c3c384950f52 0x21bc40788271b96 0x185a090c83d1b76 0x94c560474f8b76)) (q (w 0x29866e3882693bf 0x2c0a3a1c7430ec5 0x36d44374cb185d2 0xf741b84cbf904e) (w 0x1a3634682d09a83 0xb46178819505a1 0x4b2178c1ed10cd 0x14ec2b841298252)))) (q (q (q (w 0x35d6094862e825b 0x7ac0cd819513a5 0x33340cc4dab83ca 0x66614189d30c66) (w 0x164a62acc5510d1 0x12c4214c58f0852 0x27642714ccd8e56 0x1a124ecc4b70b3e)) (q (w 0x4d442f4a1f943e 0x13b42778c54826b 0x8412084d504a6 0x15c443440218032) (w 0x138c4f9853909da 0x163a62ac4b712fa 0x1bb40be84b10b5a 0x36ee00c89d29b6b))) (q (q (w 0xa7a047c093011d 0x13c23d409381c6 0x178c0e689d310be 0x167c2d385a90816) (w 0x1f344308851096e 0x24e439888f50dc2 0xb5400c823d04fa 0x1fd4121880f0d2a)) (q (w 0x209c30d86830242 0x33363778ccc8033 0x101c6e5c54b0b05 0x96c12c88690ec6) (w 0x8416a4dcf84a6 0x234409f86f10332 0x35dc35281eb03ca 0x21444338dcf06a6))))) (q (q (q (q (w 0x67431287cd10c2 0x1f34428808e8043 0x27a446889cc811f 0x7b46bb8baf011e) (w 0x218413f82830042 0x860ce86250f9a 0x2ff43468dcf05e1 0x23c1428020811f)) (q (w 0x3212010c19d0c4a 0x8f443488d10e26 0x66629c8dcf0a96 0xb5402782571b75) (w 0x1a54292823d0486 0x24bc30d8a070d06 0x14e40cc8867047b 0x2184428830b0c32))) (q (q (w 0xc9c0ce86250f9a 0xcb43d484950656 0x1a5430d40218042 0x67401081998d0a) (w 0x13e46dd40218c4a 0x27cc2f182d510d2 0x7942d4813f0e62 0x1a9435481e303d6)) (q (w 0xd4c4a08d770b3e 0x21844288dcf096e 0x21ac13e86250f9a 0x14e411e4257850a) (w 0x21a43b184070b06 0x94c12d825904aa 0x95c43381ed1aee 0x18943e6886110a2)))) (q (q (q (w 0x20f44ae802110ca 0x4843fa8cbf10da 0x276212bc827101e 0xa0e3128dcf119a) (w 0xc4a178caeb06a5 0x1c2c3d4863d024a 0x140c64e893b1722 0x161429c85590a02)) (q (w 0x199420381910b06 0x2ea4434876313a6 0x94c12d825904aa 0x36ac141886705e2) (w 0x95c0c9819b032a 0x9f4142827f10d6 0x1f34431886110a2 0x257401088650c4a))) (q (q (w 0x1fd465f886d107a 0x496413880f0242 0x18c46da8c5510d5 0x3240f181eb03ca) (w 0x26dc1698311061e 0x1aac09f86970e36 0x219c6e783530d4a 0x21943e6886110a2)) (q (w 0x6540cd81930042 0x2462047c625011e 0x1894092808f03da 0x32fc436883d12ba) (w 0x209c40781210fea 0x2e040c98018811f 0x218c25b855106e2 0xc2c186832b0c4a)))))) (q (q (q (q (q (w 0x21b44ae802110ca 0x170430c81210fea 0xcb43d484950c2e 0x21ac0478327107a) (w 0x32fc413880f050a 0x2184428823c8033 0x3252092c6250f9a 0x65431786650322)) (q (w 0x14e400c8867024a 0x2184142830b0c32 0x257401086250f9a 0x203c09087f510da) (w 0x1254194832b064e 0x209c047832d0f52 0x367a00cccbf107a 0x163a092c4b70b82))) (q (q (w 0x12c4092886b09fa 0x64c0ca862f0cca 0x1f344318861143e 0x16a443388650c4a) (w 0x18c407d8786827f 0xb44169819b02fa 0x4fc0f5868b0d0a 0x373c30c86170aa2)) (q (w 0x1f34430885110ce 0x8624a80210c4a 0x18c207dc6250331 0x2afc55e80c9026a) (w 0x6540be87cd10a2 0x840f680fb0336 0xcb419487a90032 0x189404783270656)))) (q (q (q (w 0x1f34430883d12ba 0x4843fa880f104e 0x90a00cc86d197e 0x23dc0b14021812e) (w 0x1a6c31b8dc8811f 0x4d62d6817c81f7 0xcb43a784950f51 0x1a4c16a413f864e)) (q (w 0x57449a863b1b56 0x218442880971772 0x4fc6d3880f0f9a 0x20f44ee880e82c7) (w 0x58c07d8310832b 0x203c6d3813f032a 0x369c54640fb907a 0x209c07d886b13ba))) (q (q (w 0x32fc09087f5101e 0x56200cc83d0032 0x23e411f40fb812e 0x56625b8c3e8243) (w 0x58e18083030f9d 0x666110822d0a65 0x160c2c2855b11b1 0x7941ff8c9883cb)) (q (w 0xb7c65d8c74847b 0x31f212bc1b517da 0xc42141cc7b057e 0x195434b88c711fa) (w 0xb4609883570d4a 0xbc616282c10c29 0x164a1ffccbb18ed 0x366c65e44f9895e))))) (q (q (q (q (w 0x71e12981c689fb 0x2b722d6c327133d 0x2bac479466583be 0x10162028a088d0b) (w 0x1522092c5510249 0x96c4cf45498e1e 0x1a362e48c668d17 0x1a4e4978a070a4d)) (q (w 0x4c44b04697895e 0xb0416f469b90be 0x369c53e46a98576 0x18f4129869a8d57) (w 0x188430d89eb11d2 0x20f4413886f065e 0x1bc604b88fe8d37 0x209c43786210d55))) (q (q (w 0x1a6e34d87f5107a 0x1d2a385c50f06e1 0x20407b89070016 0x12a2387c8ff118e) (w 0x2cc46db87cf0ab2 0x219425784d309da 0x12a60c981b5034e 0x1c6e1ab82531b8d)) (q (w 0x10a41d5830b0d2d 0x134c27986350e56 0x12a44328869095e 0x28543878193036a) (w 0x24bc49c88e913b6 0x17e43e688610c36 0x64433886b0bae 0x1004504430b904e)))) (q (q (q (w 0x16ec58287170972 0x1aac3fa442990c6 0xd5c1298a610953 0x21b4312863f0d4a) (w 0x13ce4138da7107a 0x1d8c387c1e31775 0x23fc3a285250102 0x23d4497863b140e)) (q (w 0x209c2a588670756 0x1d5c641472b8a72 0x1d0a3abc62509de 0x219c5e883ab04da) (w 0x6d44318b91024a 0x37c0a747438032 0xb9c3a5816501aa 0x2a4c55a80f70ec6))) (q (q (w 0x21940da8d910e86 0x6439588690eae 0x18fc397871310be 0x16a46d3886d0c4a) (w 0x125430c853919ce 0x20f4413832d0f52 0x13ce27983270d36 0x12a2395c3ab1409)) (q (w 0x20f4436862509e6 0x142c09344a9904e 0x16ec38b8b070852 0x1a9438d442990c6) (w 0x209c6d3883d0c7e 0x17dc2e388d889e7 0x156451081630bea 0x32f238dc8630aae))))))) (q (q (q (q (q (q (w 0x58c27e4743834e 0x154c18544fd8032 0x172424a861909fa 0xca409f8ce70f52) (w 0x13cc193832b065a 0x217c34d883d104e 0x1274492413f8952 0x160a185c6131276)) (q (w 0x171c2e48a391b6e 0x189c434871b0616 0x20f400c8863027e 0x209a09fc4a90d36) (w 0x64c65e43298d56 0x15fc12985eb0482 0x171c2e48a390b06 0x189c43484290616))) (q (q (w 0x20f400c88630652 0x196c49f869b0952 0x4fc3fa809702be 0x28b2185c8271b4e) (w 0x15442b882e91442 0x219c313825b11e6 0x14e438d872b10d2 0x281c4db86a50616)) (q (w 0x57c32b865b0caa 0x12a409f87f5012e 0x209c4318da710be 0x4fe34d883d0032) (w 0x1e82185c0630331 0x2c54145432985de 0x10a627a880a8517 0x2e32254c1b307fd)))) (q (q (q (w 0x5c417344f38406 0x342c0078009001a 0x1a6e5aa82d289fb 0xc8419282230699) (w 0x1aae2058d8c869b 0x8c438dc2270645 0x192600186488eaf 0x1fd61ad835f08ad)) (q (w 0x8e4466c24f0035 0x8e612980810326 0xa2e0b680cf0515 0x14ca46cc0891241) (w 0x314c00d45558aaa 0x16642cd8c1e91f3 0x8c41148c8a8b33 0x23f60ff85548b37))) (q (q (w 0x236248ccc190035 0x48c3a948d984b2 0x250628384e8926b 0x7dc4aec2690499) (w 0x273604b823e92c3 0x1ffe4f287ff0efd 0x274e4f28a0f0f05 0xb924ecc1ff1845)) (q (w 0x4046bf49dd821a 0x9b40d3824e93cb 0x69c568824e93d3 0x28160068d4e93e7) (w 0x16ec4bd8a4d1a11 0x3c006813a92f7 0x287e4a58a88941f 0x298613982750fad))))) (q (q (q (q (w 0x2a36456854b114d 0xc7a56ec3411a09 0x223c3514a5994b2 0x342450285308d47) (w 0x6c61a081b0960b 0x1d6a38dc3410e35 0x2b6258ac77305de 0x96458a4b318a06)) (q (w 0xb7a5c6c35706aa 0x240068b9182e2 0xa6438d8c3297fb 0xd044b383210fae) (w 0xce4457471b830a 0x17c09d4c558f6a 0x1ed4091887898eb 0x2db619d8b6c98ef))) (q (q (w 0x283e5028a0f0649 0x2f6a5efcbdf05c9 0x320e30d8c7b91d2 0x32160ce8ca51825) (w 0x26cc30d80f717bd 0x325613e8a9c97bf 0x178264cc1af1979 0x25ea2f0c4c50982)) (q (w 0xba4172497b8fae 0x329612083590326 0x204265fc4ff0bed 0x1aca673c85f0216) (w 0x6bc3384d058256 0xc7c56e8a049a9f 0x34a40bb8dc095bb 0x4e46ce4d778532)))) (q (q (q (w 0x367603b81509b37 0x367e00280070275 0x31561aa88f318a9 0x369e3ab81ff0a61) (w 0x36ae0068d0b1a8d 0x52a507c7d7141d 0x36d619f8323044a 0x241262fc33f18bd)) (q (w 0x35a25c7c321171e 0x1f5a6b4c009001e 0x1c0a04db7857e 0xd1c6ce4dbb800a) (w 0xd1c24c8c069b3b 0x25ac0ea8cbc8933 0x1f5c5fe4c078bee 0x2e460ba8b9097fb))) (q (q (w 0x1a2a4e7c9cf05ad 0xedc299468b8c4e 0x77c0e884e29b8f 0x2fee5fd8c329b93) (w 0x68e23c81a308ed 0x1f3a619c37909ad 0xca43dc4dcf8676 0x1f0c1778cf08653)) (q (w 0x2400786b49ba3 0xde441746b5801a 0xd1c1a287c69ba7 0x2400786b09bab) (w 0x104c2c94dd7801a 0xa60e980289bb3 0x74e1a5822f0299 0x376e298822319c5)))))) (q (q (q (q (q (w 0x24e2ce80930b3d 0x1e926eec4ad15b1 0x23042694ddf9246 0x378629c83149183) (w 0x312a6f1c3650b69 0x7b456d4c4b8326 0x4bc1d8847a95b7 0x37961108a048763)) (q (w 0x370259ec3ab1679 0x37026f3c7d7001e 0xb242cf4de98fae 0x23fc41c4deb8576) (w 0x2ff60078bfc9bdb 0x34244ac8cd11409 0x33ac2cb832499a3 0xc844b8813a9bdf))) (q (q (w 0x2f7e0448bde9be3 0x37a60078d091bd1 0x3c00680090fa5 0x375e4458dd69be7) (w 0x37ca6fac3791135 0xc045854df390e6 0x35a63b48d689bef 0x2de26fcc0d501e9)) (q (w 0x1dda5bcc94f044e 0xf2c3a84dfb93ca 0x37fe04481609bfb 0x1b8c700c8e902b9) (w 0x364e6c987629c07 0x325a702c09717b5 0x3d2528c15f14a2 0x52e0a581510886)))) (q (q (q (w 0x2922221c94b118d 0x37b443f4e07805a 0x20e4098887e9bdb 0x1f1441286489c13) (w 0x209607b8c188c93 0x22a2705c0970481 0x294a706c83903da 0x61c64c4e0f85d2)) (q (w 0x384608d8d809933 0x343600680091a19 0xc42655c5531955 0x48c4144e138262) (w 0x305a70bc7a31c2b 0x335465e4e198e2a 0x34446054cd595a6 0x1eaa70dc8ab1146))) (q (q (w 0x1dea70eca79118e 0x76c271477b826e 0x244c11f4e1f835e 0x1ad63d786b49227) (w 0x1123d7c63b1c21 0x11605b80bd073a 0x33ea1cec1e119f1 0x8cc6be4cf98466)) (q (w 0x22de11b88b699f7 0x375262fc13918bd 0x189c6df4d7d8686 0xe361b6838c9b7f) (w 0x23ca67ec0db19f9 0x62c38d48f38c4e 0x26be66b89ae8e37 0x199a1b4c3691715))))) (q (q (q (q (w 0xd9c4fc466782d6 0x496266812493f3 0x2b725c5c303180d 0x130c2a44add8996) (w 0x7960c681e48a93 0x31f211ec18d0479 0x61c6804c07936a 0xa0e4da828298fb)) (q (w 0x2e2a1b4c39906d1 0x18946c54399830e 0x112e30f844a9717 0x226a11ec2730479) (w 0x28a2680c8ad1c36 0x1e4c45688691a22 0x37561138a049b17 0x2b2710c2210419))) (q (q (w 0x29e2055c0ab038e 0x32b441340ad8202 0x209e24286a0838f 0x1e6253cc46311ad) (w 0xf2c3ca4e238796 0x2260448bda9c4b 0x389e3ba887f0f76 0x1dc443d80890f6d)) (q (w 0x20e43ed887e8113 0x27943c94e298f32 0x2a241bc88749c57 0xfe46094e2d88aa) (w 0x38c63fa88509c5f 0xfb2719c463156d 0x8c46754e35812e 0x3c0b88c3e9c6f)))) (q (q (q (w 0x38e66848009001a 0x38ee43384630f21 0x38f6266836f0f39 0x5d24bac1a712e9) (w 0x6d466e4e3f852e 0xe00186869c83 0x390e43284630f1d 0x26ba722c2570035)) (q (w 0x22c45f45198a32 0x21bc3ba879919b2 0x391e0f18312935f 0x1d0a724c1fb0499) (w 0x15141e24743830e 0x392e08d8744878b 0x382a303c4850c0d 0x16c41434e4d8d06))) (q (q (w 0x19b400081a4850f 0x60b686410512 0x425f84c31939 0x90c10c82ab0386) (w 0x7b44818adb0626 0x196c4998a07127e 0xb7a000c1310cae 0x14fc5694289834e)) (q (w 0x16c663f824a8a7f 0x6a320c08b0ee5 0x4378466d9afe 0x3645f24001812e) (w 0x281256dc10d1207 0x69c65d4c7f83ee 0x9341128044993b 0xa6451a8a489c9f)))))))) (q (q (q (q (q (q (q (w 0xa5c51a8b989ca3 0xc8c1a08daa946b 0x394c0fe8daa9ca7 0xc8414b817283fb) (w 0x19e41ab4dab8646 0x394e17e87948cf3 0x20fa72ac413107d 0x36ca72bc8470fbe)) (q (w 0x2bac4e04e598102 0x27041748bde9383 0xbf43c44bdf84b2 0x13e620984f89cb7) (w 0x3272591cb2306e1 0x69c1254c9d84de 0x1a942404e5d84de 0x1cec6d544818c7e))) (q (q (w 0x2a3e0718a8e8e77 0x169a5e2c2bf1789 0xc4272fc0df01c2 0x1ab434f8355084e) (w 0x9440eb8c7e8d3f 0x154438b4c7f849e 0x288c1724e6186ca 0x399602183a29cc7)) (q (w 0x15fa733c2790175 0x11b2734c4c90996 0x18e4414446d86ca 0x32663328c988c73) (w 0x10a735c4af0de5 0x10e2c283a303b2 0x63c0c483051369 0x10d422085a29cdb)))) (q (q (q (w 0x11064458370886b 0x202a2d1c3610df9 0x187445746fd93a6 0x2f442c14e6f8c46) (w 0x39ce04b801a9ce3 0x39d630e861f1159 0x2a8c4d9808b0ec9 0x205407f878c9cef)) (q (w 0x39ee09884769cf3 0x99c07f82ed172d 0x59441187810eba 0x6c138875e972f) (w 0x39fe07f8aa29cfb 0x298a740c08d1105 0x67433f4e838b7e 0xf5e1eb89948cff))) (q (q (w 0x2b3a4cac3d10332 0x36145184e858a1a 0x187c31088489463 0x27ae13389ea9d0f) (w 0x299a737ce6f1169 0x189441f4e898756 0x30244244e8b90fa 0x2afc405498f931e)) (q (w 0x25140ae4c098dfa 0x3a3e1388b729d1b 0x18ba748c54b16e5 0x96c1a94e9385ee) (w 0x3a5609880fa86a7 0x262445a8625109d 0x3a663ff83549d2f 0x39ba74dc7ff1605))))) (q (q (q (q (w 0x29bc4544e6f9cea 0x48c3344e758f76 0x3a763cb87b9103e 0xfba701ce0308ed) (w 0x211c3af83ab011a 0x21fc310883e9d3f 0xeac1fc8e809d43 0x22dc42388490ebe)) (q (w 0x2cf659e875e9d03 0x3a8e29d861f155d 0x202a752c0970cfd 0x3a9e04b88450cfe) (w 0x2ed2565c4f31595 0x5cc5a94bb5836e 0x2742754c139026e 0x1dc1064eab920a))) (q (q (w 0x4dc0b94ead80e2 0x3abe47886d900ca 0x5da19ac3351751 0x6ac4a04eb1826e) (w 0x4dc0b9831e9283 0x13cc5658eb3920a 0x3ac609c8eb09597 0x3aca75ac1d109d1)) (q (w 0x317c0064eb38272 0x3ae607f8d7e9d6f 0x309e7438c27109d 0xd5412983271859) (w 0x226c752881a9d77 0x3af612d89cc9d4b 0x35fa75fc08b0eb9 0x2c4c4234945928a)))) (q (q (q (w 0x99c4644b138f4a 0x38143d84ec18116 0x3aee75d83589c0b 0x3b0e352865502bd) (w 0x3b1635288d11399 0x1e92763c50d0afd 0x1944784c7b98f6 0x19546bf4ec98db2)) (q (w 0x342c62382e09d97 0x312417244fd89fa 0x942766c4fd034e 0xa5c16e8175005a) (w 0x34ce0168d329d9f 0x240269acd350cd5 0x2e8c51049018c42 0x17240eb86a29747))) (q (q (w 0x142c11685f10bee 0x223c23589f9181a 0x185c16086a29da3 0xdc42e38a4d0bea) (w 0x3b4e44785570ab2 0x143411482c90d45 0x15fc2c186190c26 0x3b4e447893b1da6)) (q (w 0x3b4a76ac1011299 0x223c768893b1746 0x22cc310884a9da3 0x6a768ced11da7) (w 0x93400d4ed798fe 0x171c54b86129db3 0x28e423484011276 0x3b467698ed1111e)))))) (q (q (q (q (q (w 0x28ba4d0c9471341 0x36bc2c28d4503ae 0x156c2a684b909fe 0x41456486fa945f) (w 0x202c42284d1033a 0x2b266218783107a 0x228408282ed13d9 0x21bc3cc8cd91042)) (q (w 0x1e0a564cac90c42 0x26bc3108c43117e 0x2b2454a813f012e 0x3424530826b03d2) (w 0x9f423589a108b2 0x41437b4edb895a 0x1e0c405884509a2 0x18844d746f79886))) (q (q (w 0x2b2400d82710dee 0x3b6c14982910032 0x9f423589a108b2 0x13b428685ef095a) (w 0x28bc2c183150afe 0x16842ce8a391442 0x188441e46f79356 0x1c4422849ab90de)) (q (w 0x28be66c88a10e23 0x188462187111089 0x2f1c27689ab145e 0x131c25684590972) (w 0x14841d58ea08e23 0x41422986d313f6 0x1e0c423880b145f 0x1e6451788209593)))) (q (q (q (w 0x28be56486211152 0x14e42ad8d451356 0x1c4418a8daf096e 0x12b42638a391442) (w 0x102c23589a108b2 0x202a37bc79d0dee 0x1e62388c8210c42 0x2112564c7830c42)) (q (w 0x28e276dc8a10c42 0x18844214edd898e 0xeac33d4897912e 0x25c42388231d42) (w 0x27d4684826f03d2 0x268461d82530b7e 0x28e42bf853908d6 0x3b7e37b85e9099a))) (q (q (w 0x3dc08282e31041 0x148c382894908aa 0x7b4256859706e6 0x73c0f484e309d2) (w 0x1e6441c87eb04de 0x3b7c31089ab1152 0x30ec2f685bf08b2 0x15fc29c846b1342)) (q (w 0x1bdc2f484cd1472 0x3b7e06389b885c7 0xb4c29182ab0076 0x27ec1a88119022e) (w 0x1b4c357864f0d2a 0x41417684550dae 0x1dd425683730e22 0x7a427184e90ce2))))) (q (q (q (q (w 0x70413781cf04ea 0x225445487990fd6 0x94c31089ab10ba 0xab476f4ee19876) (w 0x46408b82d30076 0x11bc2078a2e855b 0xee01d803d0c62 0x1bc16b823b0155)) (q (w 0x8a01ec0e7018e 0xf44dc80850336 0x5f4321803b022a 0x191415682eb0cc2) (w 0x7bc36b86950c9e 0x1b4c4fd852303ce 0x15fc29c810508aa 0x12b41b9880b1472))) (q (q (w 0x20ec3c188470ebe 0x19c44d588410f92 0x9d40f484e309d2 0x8e0e0826f039e) (w 0x3b840118d091639 0x15fc1dd853905c6 0x133422c8a391442 0x17a461d85ed0b7e)) (q (w 0x26b423589a10dee 0x17a42668a391442 0x23445f40238dee 0x26ac3c18c430ebe) (w 0x30d4137827503d2 0x1fac13a89ae8077 0x15fc2ad803b0c42 0x116451c8a210e06)))) (q (q (q (w 0x11ac4d0802308d6 0x1bdc2f485bf099a 0x1bdc26685e9178e 0x1e742df8de68047) (w 0xf66c28a388077 0x24944d0406f8046 0x75c6f440858b76 0x8b42f885f70b7e)) (q (w 0x36144fc8c0d0a16 0x156c684803a8157 0x1c0c2fb857f03ae 0x31e6c280ab06e2) (w 0x25c388819d1181 0x94c135801b0a7e 0x12b4684859703ca 0x2f9a073cedb0b7e))) (q (q (w 0xc8c553841f13ba 0xee403380050016 0x9ac11583d307c2 0x156c0f282210452) (w 0x13fc2f580e70076 0x16fc06384ed0a1a 0x1bc0558371010a 0xfba063c0231b0a)) (q (w 0x115a073c379132e 0xae42d08bb90816 0x66e58281159a8a 0x6c1d2809701cd) (w 0x1b540cd826b0332 0x160c1bc84d10df2 0x13b425684b90a9a 0x29342fa879d1db6))))))) (q (q (q (q (q (q (w 0xdc40638a630be2 0x1bc4d58d850156 0x39ca011c023010a 0xedc073819b1222) (w 0x1be436a83a50a52 0x1be1bc84ad09a2 0x2162a781990b05 0x1bc04281151a11)) (q (w 0x12e426886f90daa 0x2b22037c379095a 0x31e473840858202 0x6c0c9826b18a6) (w 0x35fc26a80810236 0x23a446d816102ba 0x21422b86d70da6 0x167415c840b0fae))) (q (q (w 0x3b6c1bc806f0b3e 0xb044bd40c79356 0x31c520874f0ab2 0x293435b836b06de) (w 0x16f42fa85f109da 0xa2a063c02308d2 0x231c75f40e7812a 0x134437d88e902c2)) (q (w 0x17c4276859d095a 0x64c46641158b7a 0x304c26a8081012e 0xde41f8892911b6) (w 0x363457e871083cb 0x102c2d0811504fa 0x79434886d308ae 0x3b6c1bc8ea1010a)))) (q (q (q (w 0x2a5c2be8a411356 0x13b417480c7080e 0x1adc23485f10bea 0x8e76880230b7a) (w 0x292c2de806f0be9 0x26540cd406f8936 0xdac2fa879d0972 0x29bc3d2411587ba)) (q (w 0x66e73a8621108e 0x14bc68485bf0229 0xf741e889951d8e 0x1bc2de8a4c822b) (w 0x1884713406f8936 0x23a4494801b1d3e 0x1b8c36f823d04d6 0x225c25c819b0076))) (q (q (w 0x26ac76d83791d42 0x14bc3f781148337 0xf5c2bf850d0336 0x1bc1b583dd07a2) (w 0x3b6c1bc889708fa 0x16f46a0406f9356 0x1ba08ac5f10afe 0x123c08a84ed09fe)) (q (w 0x3b4424f849d0156 0x2be2037c8970046 0x252c22b4115942a 0x115a0f2cd7f0337) (w 0xe0c73241e786f2 0x24ec51080aa83df 0x12443ce84c71dba 0x24ea055c5bb091a))))) (q (q (q (q (w 0x1ba11dc5f10a16 0x2ae76880230156 0x6fa11ec3790ce5 0x27412742ad805e) (w 0x2bfa0dfc1bf1976 0x17d2171c3fb0aee 0x12ec171436f894a 0xee62c18c8b0b02)) (q (w 0x1861d5806110cd 0xf5e43a8c1310bd 0xf860ae88c71ac1 0x33641bc8b2b0f61) (w 0x126e22b840f8826 0x14da294c9350ec9 0xc1229fc2051a2e 0x7b4441455b858a))) (q (q (w 0x75c38146458756 0x193e16285c7060a 0x198647f88bb15d9 0xba4339c2531c89) (w 0x1a461ab8d7906aa 0x1bde1808cb90be9 0x11ac5f680350701 0x1be65d283031282)) (q (w 0x75c33289750969 0x2fb41738a231a16 0x75c3a14711836a 0x48609081608fdf) (w 0x220e1808cb91b5d 0x2306002800b0219 0x14400f81c517d1 0x57c120823f0192)))) (q (q (q (w 0xabc474868302c2 0x7162ac8bd6803f 0xabe18a822d14d1 0x3e408b80c502b9) (w 0x1abc3418ca4818b 0x24966328478862b 0x6c49ac2051401 0x1ce24cac08112f7)) (q (w 0xc8402d8153087e 0x16e09c800b0646 0x35c221fc6250901 0x3b3c17244818c6e) (w 0x1ce610281a705be 0x20fa4cbc08b07dd 0x272418349a19512 0x26b614b8d249357))) (q (q (w 0x26be1b989991885 0x34c24dcc1010f05 0x27e669a89dd85b2 0x942500c08b0ebd) (w 0xb74685824b0616 0x2d8423d42dd8406 0x6cc14b81708617 0x28a2517c2e505c2)) (q (w 0x254669685ab12a2 0xb82355c5a90d55 0x6d42754aa78606 0x2be61b98c431593) (w 0x362232ec4130cb9 0x128424f840500fe 0x210c24a893b0922 0x2bfc2488618880b)))))) (q (q (q (q (q (w 0x31a4279853e963b 0x14fe7598b8e89e7 0x53c1b786fd1849 0x6744228b81091e) (w 0x273c62e82bd0326 0x9f418e8be10546 0x78c00d80971086 0xa8e41e880b0216)) (q (w 0x90c1b98bdd1885 0x196c4a4893f08ae 0xc8408d815b0cb2 0x104c405810b0546) (w 0x25c41f884b107a 0x2b0a151c1e30036 0x66c0ad4ac38372 0x310c5b0c9b90337))) (q (q (w 0x104c1908ac30236 0x2e3e41f884b107a 0x310c3c1810103c9 0x212c41f883d0826) (w 0x29a474041e58036 0x5442538165060e 0x30d40ff82250442 0xd424782e503be)) (q (w 0x6e42758b8109c6 0x2e3c18e828d03ca 0x20fc00388430546 0x7960f1801b012e) (w 0x6e4275837316c1 0x312c4e742a38826 0xa8c405810b0336 0x9f40f287a50246)))) (q (q (q (w 0x104c19181e30642 0x25c41f884b107a 0x32fc74b42a38036 0x306c30a8459184e) (w 0xc844058c5d17c2 0x20fc425883d0826 0x2eac080815a96c3 0xb340d2866f0f06)) (q (w 0x90c11f81c316c2 0x1a0c47486d5125e 0x164c392872313b6 0xa8c25684b50a56) (w 0x20ec3e4801b012e 0x78c190827d099e 0x104c00980070646 0x696425883f107a))) (q (q (w 0x185c29285fb109d 0x2b9c369847d13f6 0xafc405810b08ae 0xdcc3a08c351a16) (w 0x13ac6d283ab1982 0x7dc42384b509c6 0x104c0d28205036e 0x212c421883d107e)) (q (w 0x69619181e30642 0xa8e2a58e911911 0x28c29584050c31 0x21141b981a509d6) (w 0x22dc2b68c1307da 0x20f442182a31092 0x25c191820903fe 0x6961298bbd0036))))) (q (q (q (q (w 0x30fc405819d1089 0xee429581e51b56 0x309c74b8b2b0f4a 0x94c0c981a5109e) (w 0x6c04b823f0486 0x1b0c33e8bbd0412 0x104c19181e30dba 0x69641e884b107e)) (q (w 0x14e423e85fb1421 0x211c1d5852508ea 0x20f441f8413034a 0x78c36e87051096) (w 0x25c76b41a58646 0x25c46641e58102 0x30842c242a38102 0x2df442544058a1a))) (q (q (w 0x25242908a89095a 0x15b636f86dd13f6 0x17ee1b984e11885 0x19be1b984e91885) (w 0x2b3c2f8864f0bed 0x128c5d1464f8a1a 0x1012327c64f093a 0x19f60c384a3083a)) (q (w 0x163422b84ad0bf5 0x195c32c89db1292 0x101c3af808b02c2 0x17dc50b81d70b0a) (w 0x104c327884f0cfa 0x210c055850d0b12 0x19f641e8101107e 0x115c2568ad71885)))) (q (q (q (w 0x19644ed89490b1a 0x104c52685a90cae 0x2cea361c83f107a 0x125458f875f18e2) (w 0x212c36189bf0f4a 0x210c52685c70b76 0x309c41e8101107e 0x148442346c38cfa)) (q (w 0x29746328539095a 0xdd452085bb0f3a 0x102c4258c4306f6 0x25242298a8908aa) (w 0x210432b8659140e 0x1c1641f883d0f92 0x1a746ab8c810fe1 0x211c09885070756))) (q (q (w 0xc9c49183430972 0x1d3c3ce85390aa2 0x233641f8a410b76 0x154449181311cad) (w 0x284641f86130c2e 0x78c1938ae51245 0x211c2a883d3163a 0x12b44fa8845095e)) (q (w 0x28442d485e90b1a 0x1b3c31e898113b6 0x212c2098a890dae 0x1c144df87a5119a) (w 0x116424e8a2108d2 0x19f46138e870d86 0x20fc41e88430202 0x140c591467d8f06))))))))) (q (q (q (q (q (q (q (q (w 0xd941b583fb071a 0x49e3858126871b 0x24a4361c3731c69 0x1c84274801b07e2) (w 0x16340e7826f1236 0x12ec2098dcd0a06 0x12b40938b071096 0x210c2a5838d15fe)) (q (w 0x263c74b883f107a 0x1b5455547218cfa 0x163437987230bba 0x2b642fd8845095e) (w 0x177641f883d0826 0x1c8e4228c431cd5 0x104c2ee84ed0a06 0xd9c2e0884b096a))) (q (q (w 0x3a5c426883f107a 0x1c84423867d131e 0x23a421445dd8b52 0x265c41186c90ce2) (w 0x1d7c046892d06e6 0x75c13a801b0746 0x94c0e7826f03b2 0xeac41e850f0e06)) (q (w 0x20fc2d48721108e 0x177451c81870ba2 0x766421867d131e 0xdc4591855716dd) (w 0x210c2ee8a3903b2 0x76633e898f1d2e 0x1e94091866f1649 0x1d7c046892d1246)))) (q (q (q (w 0x73c13782750036 0x185c4c4858504a6 0x7644fb88470756 0x20fc33e8e97131e) (w 0x4c40918dde8853 0x10a42fd8aba8bbb 0x27ec29084ad1252 0x211c1d586130a72)) (q (w 0x3a5c4c781d913ee 0x6a364c83f0cfa 0x754422824b1ade 0x78c364850303b6) (w 0x20f449489fb0a4a 0x211c1d586130a72 0x3a5c4c781d913ee 0x1d7a364c83f0cfa))) (q (q (w 0x1b1c1f8840713ce 0x148428187090852 0x212c2ce84ad0972 0x1b7c23d840b0826) (w 0x211c1d585dd0d92 0x184c4fb86170a72 0x3a5c41f883d03b2 0x76633e898f1312)) (q (w 0x6c3af808d14a1 0x48c423826f04ea 0x1e9428781270b0a 0x123449d8491093e) (w 0x210c0ec847d092a 0x19f44c78e97107e 0x23433788be83b3 0x9d400d875f0f06))))) (q (q (q (q (w 0x20f42c281cf04de 0x128c22c867d131e 0x2ecc425408d83b2 0x14e442384b91652) (w 0x211450d8b231b96 0x234281850f03b6 0x263c0ec84590946 0x20f4421867d1d2e)) (q (w 0x104c23d408d907e 0x16842b6884b03b3 0x40430b82bb0bba 0x30d43c1843d0866) (w 0x155c2ac83ab06e2 0x372c2c188470a72 0x23441f883d1086 0x17e4251849d08b2))) (q (q (w 0x27f40e28c348577 0x23415d85790c32 0xaee1cf84a3093a 0xb3c6b7808b1cf9) (w 0x15341dc852f074a 0x236c26884af108e 0x12ec22886d31252 0x31c20988451886)) (q (w 0x3a5c03784ff1442 0x20fc41e88430576 0x128c24e845909da 0xd144df87a4818f) (w 0x15740808c350e0a 0x11a430986170f06 0x263c61385e91442 0x210c22c849d018e)))) (q (q (q (w 0x31e046883f107a 0x17242fa82c10c2d 0x141420987228577 0x211c3ac884b0b52) (w 0x154c2ae874f0c2e 0x210c15d8c350462 0x13b4046883f107a 0xb3e613898f018e)) (q (w 0x8cc42380c11679 0x11da1cfc22d0aa6 0x195c0d08981124a 0x6865dc89bf1d1a) (w 0x30d418087831016 0x48c42282e9073e 0xe1428283a10bea 0x128424f860b0f4a))) (q (q (w 0xb3c23e84951276 0x20f43e488411086 0x2124063808d107e 0x17d2167cc27131e) (w 0x302178c5c905e2 0x1bca1cfc229045e 0x12ec2098aff1456 0x185463085a91096)) (q (w 0x310c608875f073e 0x14141d08123108a 0x1244250849f0f4a 0x20f442184951276) (w 0x30d442484ed107e 0x263c61382cf05e2 0x11ea214c08d018e 0x10ce41f8e571922)))))) (q (q (q (q (q (w 0x115c0f68af90fe1 0xb8429880f7108e 0x1634405827d095a 0x270c5018e130626) (w 0x1b8c36e863d1292 0x212c41184130866 0x88c2ee85a90bd6 0x184c52083270682)) (q (w 0xbc461a84290c32 0x263c6138e87059e 0x31c046883f107a 0x195c4c0843283db) (w 0x170442587450826 0x7142038a390ebe 0x184c4fe85dd186a 0x20fc41e88430c32))) (q (q (w 0x2bfa167c5f9011a 0x1d145898659022a 0x20fc3d281230116 0x244c53a8b24822b) (w 0x20fc3d281231626 0x1d7c747801b012e 0x21146218253022a 0x24ec248850116e6)) (q (w 0x210c167847d092a 0x212a08ac1ed09da 0x1b7c3ce88db0ad6 0x29bc4228c430972) (w 0x24ec30587a50a02 0x210c23e8495091a 0x152c42384ed107e 0x3b52214c1ed022a)))) (q (q (q (w 0x202a21ec78308c6 0x1b8c12b88e90ff2 0x102c34e8e570fe2 0xb1c19e84471046) (w 0x173430b83270582 0x10f4621850106e2 0x155c29c883d1086 0x152c42383ab0af2)) (q (w 0x10a415d884d107e 0x7b408a8559186a 0x185a163c0c7011a 0x177441187a516da) (w 0xb1c08d81310246 0x4542ac8c350852 0x7b4046883f0bf2 0x12bc6d38846822b))) (q (q (w 0x16a45b686f3186a 0x20f420984ed011a 0x162425d8c43108a 0x45474b84ff00de) (w 0x4c4411811b03da 0xcfc0d242c7907e 0x272422b8c351292 0x208c16385f5010a)) (q (w 0x31c046811b0262 0x20f403784130b12 0x3a5c27f8c43107e 0x332a063c1ed022a) (w 0x1d7c3f884d504e2 0x204045809711b6 0x13b422b819b0da6 0x20fc41e806f0826))))) (q (q (q (q (w 0x3a5c27f8c43108a 0x26e40d2c1ed022a 0x692063c83d018e 0x31c3d28123010a) (w 0x31e41f883d022a 0x45647489bf0f05 0x104c23b81a58dc6 0x309c74b806f090a)) (q (w 0x7b641f883d109e 0x16a42c681150e49 0x17b45b341158be2 0x12d408a849d1442) (w 0x20fc41e88430b12 0x45606385fb095a 0x17c472b845911c1 0x45442585bb119e))) (q (q (w 0xdcc0f680c7107a 0xb6418241159886 0x212c2dd85a10572 0x13a408a840b0826) (w 0x20fc41e83731886 0x4560f680c7011a 0xb1e41e84591299 0x395c23b84331955)) (q (w 0x104c22b86cf1302 0x17242dd8c351096 0x20f408a82c70be2 0x7b4063808d107e) (w 0x45641e89b90f4a 0x31c2bf849f059d 0x11f40d28478858f 0xeac16082c50c2e)))) (q (q (q (w 0x152c2ac8847186a 0x20f408a898f058e 0x1e940f6808d107e 0x1fc45f6880a822b) (w 0x25c07b810b108a 0x212c1f78ae7095e 0x1484256879d0bf6 0x11e436f892913f6)) (q (w 0x20f423e848d0c16 0xeac29c8115018e 0x7b4163854b108e 0x395a0d2c83f0f4a) (w 0x104c167c4571306 0x34f425c8deb1096 0x208c34e87f1135e 0x31c41e8327067a))) (q (q (w 0x152c42383ab0a72 0x45417080f7107e 0x156461a81a5178a 0x1e940f6808d058e) (w 0x104c2fd82ce8853 0x170c167c84b096a 0xb8407b84290c2e 0x454063883f107a)) (q (w 0x30d40d28bc50a96 0x7b404682c70ab2 0xb3c41e44298f4a 0x1482167c0c7107e) (w 0x102c2568e570e0e 0xb3c2e185a116fa 0x2f14214880b0216 0x211c61a83ab034a))))))) (q (q (q (q (q (q (w 0xb1c29c854b0ab2 0x7b4046883f107a 0x1c144df41a58f4a 0x127423487830202) (w 0x6944c785f708b2 0x20f43d281ed022a 0x30d208ac0c7107e 0x17cc51085c90932)) (q (w 0x30d20d2c8430bee 0x17b424c86170582 0x7b624a88431442 0x30d45d089b9059d) (w 0x7b42f882bb0b76 0x31c046883d034a 0x202a0d2c115092a 0xb3c07b810b05c2))) (q (q (w 0x2f1430b85c3058a 0x152c2ac8c35068a 0x12540d2898f058e 0x69608a808d107a) (w 0xb241658a9102a9 0x12742518bc7083a 0x17dc2f981ed894a 0x160425386cc858f)) (q (w 0x111461a854f0afe 0x17c45138a73058a 0xb1c04282cf178e 0x309c74b806f0b12) (w 0x20f44218115034a 0x160208ac0c7011a 0xcfc3ab83230442 0x162416389c9186a)))) (q (q (q (w 0x210c6138e9700de 0x208c08d80c7011a 0x45409187a50262 0x2db46ea40c7907e) (w 0x35f430c86170646 0x208c3d280c7092a 0x45408d81310246 0x236421883f011a)) (q (w 0x22ac209830b0b21 0x21e443483ab0e9e 0x2e842ac88a3131e 0x2b7408d827d0fae) (w 0x16a404686270646 0x18644a38dd50c2e 0x364444d40c7892a 0x2fd4257801b1036))) (q (q (w 0x27ec4e185210e56 0x104c23d86df0dba 0x1d3c45188ab0756 0x375c4c788331742) (w 0x186429c808d0c4e 0x4fc24a86170b52 0x21e44198131018e 0x31e063808d0c4e)) (q (w 0x142c1c181650085 0x28e41b88b810956 0x342e38a2102e2 0x3424678800f0012) (w 0x189406385570ab2 0x185c30c8947011a 0x251c3274043892a 0x12bc598889e818f))))) (q (q (q (q (w 0x12d42e8871f06ce 0x21b42d485890826 0xde444f41158756 0x46c2cb8b251702) (w 0x4820d2c323063e 0x207c08581a503c6 0x25c33d88370ce2 0x73c13781d70036)) (q (w 0xdc4287870304a6 0xeac08a88b10b82 0x31c4368a8d10fa 0x189c31285570a96) (w 0x185c30c8539128e 0x226c2838ad8822b 0xd941d5871f095e 0x14e42b088a3096a))) (q (q (w 0x21a44558413030a 0x163448a8456834b 0x2b5c27484ad06e6 0x20ca163c5f703a2) (w 0x23a427a88c703ca 0x226c1bc84570dae 0x206c0e8810b058e 0x11042888acf0bee)) (q (w 0x104c0d285511442 0x21a43a785c71156 0x10c08a898f10f2 0x189c30c86170b52) (w 0x10e24a8947011a 0x2a1a167ca4317e9 0x116400d8793012e 0x206c18183990e86)))) (q (q (q (w 0x16a42dd88ab059e 0xc2e43c88330262 0xde400d89411135 0x25341d5869d06e6) (w 0x1e4c2a881011146 0x184c22c8a210a72 0x20cc098830b149a 0x189c6eb898f10f2)) (q (w 0xc2e09f8947011a 0xe6620284a31499 0x17c400d85791855 0x1b9c51083ab0d3a) (w 0x25e2202c5390732 0x207c049810b1ace 0x2f440c981a7198a 0xeac34e801b04de))) (q (q (w 0x4c42028cf1151a 0x193c41b44058a72 0x193c74544298f8e 0x184c21484051be6) (w 0x251c31389f70e4e 0x234312830b027e 0x10a63278df2880b 0x15fc2c084a3174d)) (q (w 0x17ac5fe44338a1a 0x28e4167857f0f86 0x10a42198d7d0262 0x12544a380230b8e) (w 0x18342d48347064e 0xde44e587728047 0x160c44f83f1080e 0x10f631281db0a06)))))) (q (q (q (q (q (w 0x22c465e82cf103d 0x28e40e781d70b82 0x4c421e857f0b02 0x8c678887d106e) (w 0xc2c20285a90c1a 0xc9c1a18347027e 0x251c04686250086 0x252c58f4023892a)) (q (w 0x1e5c3b9810108ae 0x27d41b984ab02ca 0x12bc44f850109c2 0xdc420984b50e3e) (w 0x22c451c851d0756 0x2a34456887d0dd6 0x17242e185cd10da 0xd1429c86170b52))) (q (q (w 0x12544a3802313fa 0x8e04686270c4a 0x1b8c47489bf0f2d 0x170c458841308f6) (w 0x10e1d5812310da 0x104c256859d1161 0x281c23d85210816 0x1e5c4df86571302)) (q (w 0x2a341d58043059f 0x48c43689fd0a72 0x78c2e288a68087 0x40452f8d5b14d6) (w 0x184419e88370f2e 0x229a185c47d064e 0xde420986f3095e 0x13b444f88b1122e)))) (q (q (q (w 0x15fc50485a90b86 0x1492202c87d0c2a 0x27ec3b9801b0e1e 0x1b7c040808b012e) (w 0x2a341d58a6f14a2 0x127c18584050a72 0x224c021847d1276 0x10e43e812310da)) (q (w 0x25c2c2826f0035 0x24ec24f8a510a1e 0x2a34678811508fa 0x21f444986270ab2) (w 0x66445341158c4a 0x25c5928a51074a 0x37a41bc826b0036 0x15fc504850f113e))) (q (q (w 0x11f449d849f16e6 0x45430a86190b9e 0x189443e886d1126 0x7146f48916822b) (w 0x24ec248849f024e 0x76c678430b891a 0x10160e2857f0b06 0x17042568d031161)) (q (w 0xc2c30985a915fe 0x28e41fd887d10da 0x229a185c893080a 0x24a418583eb0756) (w 0x1d1432b865b13b6 0xfc420387730116 0xb3a185c87d080a 0x14e4546860d0756))))) (q (q (q (q (w 0x48c02181150616 0x18943dc886d10fa 0x6d43b540438c4e 0x78c5dd82510eb6) (w 0x27ec2908525095e 0x104c590847b0dbe 0x6c3a283ab0102 0x1f3a08ac15f012e)) (q (w 0x452167c13f16ae 0x45620983ab0792 0x37cc185ca210575 0x45418586e68793) (w 0x18341cc82cf0792 0x8c42ab854b0c22 0x10c05584cb0a72 0xd22185c08d0046))) (q (q (w 0x251c4fe8405941e 0x36141788404887b 0x1df2202c43d093a 0x71424f83fb0802) (w 0x10c2198405031a 0xf2221ec08d0046 0x183418583990246 0x132c11885570c22)) (q (w 0x2340118043087a 0xe6430684328617 0x36bc59487b08867 0x1ecc15d82c108b2) (w 0x152c308860d0d6a 0x2dd221ec5390462 0x1e8c3d887531aa6 0xd042cd83f1080e)))) (q (q (q (w 0x10cc21e8405038a 0x2ac18587ab0f52 0xc2e04680230086 0x186424f8c0d1275) (w 0x182c11d440592ce 0x48c08a4433893a 0x172406386b50dce 0x15642a585390c2e)) (q (w 0x10cc02180ab080a 0x2ae021840512ce 0x283c16785c90475 0x31e09f864f1442) (w 0x28842e4823b0791 0x31c05584290c9e 0x259c20285590aae 0x8c04680430616))) (q (q (w 0x1e4c0d0881a8087 0x21a444487dd0602 0x22c3b740ab85d2 0x8cc45180c114a2) (w 0x2ac6eb8553045a 0xe1428283a11136 0x24ec52685f10bea 0x1274250849f0c16)) (q (w 0x2ae445887908fa 0x31e15d8a4d1bad 0x102c256859d1155 0x252423d85211512) (w 0x19641d58981140e 0x4044df88a30cae 0x116451087930aa2 0x21e430b8231018e)))))))) (q (q (q (q (q (q (w 0x31e29c88691116 0x15442ae81a51bad 0x226c4a481e6822b 0x42c55982c70cb2) (w 0x6862888acf1036 0x1dbc1cb83910175 0x57c3a284e10102 0x1b8c44d88e90a0a)) (q (w 0xeac38f847b095e 0x8b411988a3096a 0x28840d08dd70aa6 0x22ac20981150882) (w 0x16a42e485c70b76 0x21e429c80ab018e 0x1e4a055c8691116 0x14bc45140c7937e))) (q (q (w 0x16341d283ab095a 0x4564c089db08f6 0x104c08a8657018d 0x4562d485bb1156) (w 0x51c1a880a91395 0x194c35283790ede 0x195c32a889b073e 0x375c28283a105d2)) (q (w 0xbc42f885f5018e 0x127c49d8327149a 0x185423e849d0942 0x21a405581150c26) (w 0x1ed44c788791116 0x189c011804318ee 0x2f1c5314023811a 0x21422b404389fe)))) (q (q (q (w 0x104c44b8043081e 0x3a5c31388af00de 0x1884011887f10de 0x2ee424d4043811a) (w 0x172c3f58e8515ae 0x15345108a8b06e2 0x1634256852f0a9e 0xeac45480430b52)) (q (w 0x276c4a4847b074a 0x225c32b86591302 0x22bc03784130b12 0x21fc4378e970c4e) (w 0x10e04686210046 0x1eec02189bf0f31 0x234310887f10de 0x4043cc40438046))) (q (q (w 0x8c046862110de 0x262c6ee858c810b 0x195c1bc8cd913b6 0x101c3ba87451396) (w 0x21bc31388af07e2 0x262c27040a98c42 0xdcc1bc8cd9095a 0x22c4ed819b0b1a)) (q (w 0x5940ae87750cae 0x123c04280a90956 0x104c2c488971516 0x3a5c31388af00de) (w 0x1884011887f10de 0x7b2054c043011a 0x225c2d480a90bd2 0x189c457806f0b12))))) (q (q (q (q (w 0x8c74b808d0c42 0x287c1e540a98086 0x2ae22c87990202 0x22c3ba81650b71) (w 0x2142478cd90336 0x2a40558a8b14c6 0x104c2c488970086 0x3a5c31388af00de)) (q (w 0x1884011887f10de 0x236c2b54043811a 0x115c6d386d31152 0x272466c84bb0fd6) (w 0x17d453184ed1316 0x162445783990be2 0x2a643f886f0826 0xc9445482050cd9))) (q (q (w 0x16442c6827d095e 0x1b5c36788e913b6 0x18844508cd908ae 0xabc2538db48157) (w 0x2ac27f82c70fd6 0x16a45b685d3088a 0x104c2c480850152 0x3a5c31388af00de)) (q (w 0x48c3dd811b10de 0x21fc02181311072 0x216011808d0c42 0x6c03c82710179) (w 0x20404580970eea 0x128c5108799150e 0x1eec0428459094a 0x225c03780430246)))) (q (q (q (w 0x22bc437887f1d2e 0x23431086270046 0xdcc04088be8047 0x1be1e883b68087) (w 0x216006800919dd 0x2fc45e0408d998e 0x88c50240a984d6 0x2ae2fa82c1149a)) (q (w 0x2f6434841310f1 0x202a063c2510035 0x207a08ac783020a 0x1bf20cdc797020a) (w 0x310c4ad41a18ffe 0x79e2858584834b 0x2b020f6cdfb0f51 0x8c4d9423b8046))) (q (q (w 0xb1e20984568577 0xb3e70e83e11051 0xbc629783cf15fd 0x1382185c1a707fd) (w 0x23b21a8cad90722 0x137c1c883810062 0x2e142468af0872f 0x180c5554399896e)) (q (w 0x13b42ec85df172a 0x29c436a89b70aea 0x1ba1e4c41311ea 0x66459b81b100ce) (w 0xf8609b8dc087a3 0x15ca202c4631635 0x6ac006440f84ce 0x18c69c89ff1bd6)))))) (q (q (q (q (w 0x12dc4a7895909e6 0x36946504429840a 0x7ec4ae443399ba 0x11063a68456887b) (w 0x23a41aa88cb0795 0x1b5422b44998d5e 0x137e0858a928937 0x2882270c02311e9)) (q (w 0x13ce2fa849d16ce 0x140614c8d371aed 0xfba287c1930041 0x1536363815b089e) (w 0x24ba2acc8b717f1 0x8c53e455d8046 0x18ec1e587888ad7 0x15b642f802311ea))) (q (q (w 0x6a2c8c06107d5 0x16e60118c2d14fa 0x34122e2cbf7125d 0x120c23f847b0762) (w 0x24341bd83751302 0xec61d58741125e 0x173626284bf1729 0x173e0b5816f0a4d)) (q (w 0x1d042e6835b0761 0x24bc50385cf0826 0x3ec00d43b18756 0x56c1f384568b9b) (w 0x17da2ecc47b0b9f 0x29c22f6c2e504ee 0xcfc6e746039466 0x194e48f83548c4b)))) (q (q (q (w 0xe02336c5030b09 0x156c2fb466f8062 0x1a2c41e455b8be2 0x14ec30f8a9e8cf7) (w 0x96c76288f28c3f 0x1a763a384e88cfb 0x2f4c12881db0102 0x8e416a46c98356)) (q (w 0x2c9c070841e8d9b 0xa4c6f583210b4e 0x8c41168d1e8d9f 0x934156824a8da7) (w 0x1b760918a92855b 0x232233dc3270cf5 0x189c34246df9772 0x1bf61028eba8de7))) (q (q (w 0xc9c4f1470595d6 0x8c352883d101e 0x1a360c5868c8e0f 0x203c5dc869b0cd1) (w 0x1c1c0ca87870032 0x23d430d863b0d2a 0x66011863f0046 0x19ba0cac1cd09f5)) (q (w 0x19b412784e50722 0x32fa272c5030356 0x168220ecdaf083a 0xa4e0878293189a) (w 0x27dc3ab0c05 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458333921665899053891631),(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,1491030),(13,1425454),(15,8782530966338557152774083773218830),(16,166029410254886),(17,129),(20,126455515504777),(29,75264598415575463050444968),(30,1121528812863652049),(33,896294946834407449),(34,53198934889708114599313542),(41,8670987639222433071242),(43,584376614251204040031361687691),(45,8117544776917985763467),(48,100953940049925979601723406),(55,14832722058),(66,8412526041763293757582),(68,10552627567043258761263),(70,72846451628415734097707150),(71,70370489188366),(73,9003105606937009897652),(79,11678122127),(80,1491095),(84,1085495065290580110),(85,9187577552375257735339),(86,1288077326143430681),(94,131949113770067),(98,10552798666439797186579),(99,93469629595694),(101,5111783787408652626005325860470984),(105,8117414157133615882380),(115,282270278373146871828672798730),(118,8117409665079062012051),(125,157233317101590),(129,1292591923034980366),(135,1099011912359174291),(136,4611978784841981575194),(138,100061397123095),(144,216198623455789070),(146,76473598089726430331855014),(147,76473450479740094290428073),(148,14351864159359312551942),(150,111225898334040836727963696),(153,918844286824349742),(154,1000292126065686686834744426530),(158,12483526811),(159,1523798),(165,56826155070416369027793036),(172,1094503917570801798),(177,1121498024323154006),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,194621209362531),(202,2271889873848535090615370587144226),(203,2089335797133173826439968242941962),(204,129206173704365),(205,1116992771199787031),(208,16644489273),(209,7017998479299053705291418459914246),(210,8485898634658362605582),(212,792729753027223687),(216,1139539910891774106),(221,819750800968704134),(222,1035923583082487942),(223,69519950035413760782499974),(226,1139543210836074669),(227,136351924822074),(233,5111711970866114490478215791067284),(236,12765664862997775466522),(242,8412557572458780344335),(243,1121528812326690992),(244,133604085973038),(246,157240632139804),(247,574473699432974587807952666758),(248,10994520702001000833034),(249,2150183021712667094620374800023562),(250,10994736881380184383498),(254,76472970648196653763477643),(261,837765199746654346),(262,1053937981860438154),(263,1053944578930204810),(271,68457777383735339923533166142359355421),(284,3288653839),(285,4362534960),(286,8486313016408595423303),(299,1040432681274704047),(304,112736502093620529255030818),(315,14564253847),(321,623997044361407791257462661287),(323,757657087291571744494617780242),(324,828762948696924329),(325,282270278373146871828672757766),(329,9003105604188365086901),(334,8929066404873044705419),(335,837769598330101906),(336,1089973376620331187),(337,11812519951),(338,1089973376486105234),(342,8486322025807343861928),(343,1121528813870252205),(344,14020966716625669070901),(349,180238),(355,12618090910408099020822),(359,157242646298646),(360,455617247536043656621511368752),(366,4766930814040091064588401508540555),(369,1085496718450770129),(376,129758144512209),(389,828762948562706601),(394,1072111387911986405949902807054),(404,9150404801458388541468),(409,702630265642000443),(410,960679253106959632739512737826),(422,9298001285247925452954),(424,127558852821201),(425,96718788444595699669467183),(433,14794739153262386675778),(436,1135044011537080521),(439,136905573728417),(454,76473708761182573352820905),(457,1094503917571219657),(459,71032915320553545561235631),(460,1139544312159985885),(462,15637487750),(463,7674696810111240904840),(472,4722929496052166516823),(473,100957481266341228285886534),(476,9187568552324171129008),(479,183624683593798),(482,2329668603827925542803029412029136331589442111276283396130),(484,38384054826334963537661677286694789168),(485,157236001456153),(486,129661279064764051601571852),(488,1139539910891806893),(489,129207784546474),(491,1504328725419393038),(496,8966135536154911678619),(497,2292159900726657648031019934302214),(511,828762948562706598),(514,1540297598853333017),(519,111225898279994890608189457),(525,12470512453668838203410),(526,76171514204273961841655988),(531,100615380738099),(532,8966176092744169513135),(537,9150666051479267565734),(538,1094498969097773234),(539,1135041812513841332),(541,9335169527061367455961),(542,1058442131310518414),(543,9335043359741414219832),(544,576508586562732054),(545,188572351553558),(549,563012083009585200),(550,9335151511563212128460),(566,16644776141),(567,14942313105852063088706),(576,1896063275637334054),(583,125359158263965),(587,4722884453457749278807),(588,1072112597870823700802581233689),(589,1932092074401251350),(596,828762948562706567),(600,194620672491619),(601,194621209395299),(602,16242262243),(604,15705358563),(605,16242229475),(606,136355079839911),(622,128106460790951),(623,70374583099418),(624,428),(626,8892371099298552996009),(632,136904768422005),(633,9335174031760439410872),(634,157236001693710),(636,111829881547431942942285874),(637,576520133112717354),(638,68915671624570731549229206),(640,8965959894120512315530),(647,166037463359530),(649,1117024664621465800),(650,1117024664621465768),(651,1080992019110232232),(652,623996742093032377854448730280),(653,1117024664621220008),(660,85771570864144),(666,1121529912375042229),(670,153825742750172195952898288657786420150278),(671,8966176069101917806726),(674,2535581007851665260734022372622370),(676,307042983687456028022492430370),(678,129667846083137943130816526),(682,1058458625931321514),(684,8855085744098824765478),(685,1121523865061081256),(686,416),(687,1135039063399416012),(688,1080994218401956012),(689,601694174053664785228046057536),(690,1135039063399170220),(692,8966176069101918019757),(693,385050),(694,737306),(709,139104597278893),(712,12323479010000729931790),(714,100954603655339870280933456),(716,1121529912039489715),(717,1121528813870096557),(721,32040297801453765893636102),(726,103912439291952),(728,8633913992795529773222),(729,2535600817311215543840439949131810),(730,614091710584585833374241325254),(731,13724936101522781667380),(732,846779546095403034),(738,576524531696025650),(742,157241839927318),(743,103373709506519208892252182),(744,1117027414004367540),(745,1135041812513849524),(746,1135043461982617780),(748,856757880895007686586844528662),(750,851248505401376795),(752,1693423836756484184),(758,9187523493234663153830),(765,127558516006976),(768,116009685147786),(771,8458366497383761163933457907425306),(781,3539072),(783,563013732679901244),(786,851283145185796182),(788,14351864145614343323654),(789,13651153631026661179442),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3449143),(796,460551477715470514726063579153),(797,3514655),(798,3547451),(799,3383424),(800,136349106503695),(802,32342123342433154566053902),(803,2269453),(804,10220333918252827754502),(806,3514649),(807,1139547611097497769),(809,4722659249834531405838),(810,3383583),(814,4722884447410435317786),(815,9187564044322335940742),(816,38690238323549865157001230),(817,14794739135668052885538),(818,1040455771153162409),(819,247606446115881703097323814922),(821,846779546028261515),(822,1085494517749383337),(823,13423403151),(824,1094477526137757862),(825,1040432681273663534),(826,8560329705972183711912),(828,38688024574640084908064806),(829,103911432831023),(830,508942495779250218),(831,4722830383870988599310),(833,3547439),(834,576522879072927791),(835,14757656497436332810258),(837,62126769537071),(838,9335174029561348718773),(839,2548015),(840,96722588789161495926153276),(841,576519582752784426),(842,3547447),(843,4722884455657577725994),(844,4722884447410435317789),(846,12323470003356264169486),(847,1059731987519132603201716969498),(848,563016481593065532),(849,1089970077414260850),(851,4612208486566060294173),(852,103916131229862),(853,1094477526070108243),(855,3547457),(856,1080944184179867760),(857,2028448957264014187361744988487686),(858,810742502202245148),(859,1121529914053157077),(860,15052993570294320398402),(862,1116972981198831736),(863,3023183),(865,183631797157935),(866,2744448),(867,3514703),(868,12323465468970580385872),(870,11437233557518913028111),(871,133605830910133),(872,4722848424660730306640),(873,1067482316853862573),(874,3514711),(876,1094478076094898330),(877,8590114833),(878,70374851321878),(879,6715191339320466604046),(880,3514715),(883,1053941280395296874),(884,96718677800186443045756969),(885,9335169527061703000269),(888,157236270161967),(889,62126769504303),(890,13423141001),(891,1121515066753458342),(892,1121523313090617513),(894,96722736381154323641933880),(895,1090000867430719627),(896,2974017),(897,1085495068847669424),(898,8670811983989665439800),(901,8892380107599735521449),(902,183632065593358),(904,614091408021057987000508211350),(906,3022976),(907,1139544861982884040),(909,9335169496821240537242),(910,1053908840372183095),(917,13355929156955450859567),(918,122408203798455938494070850),(920,3449209),(921,1121529911972421813),(924,71031291813405979881840778),(925,6936818045462168944774),(927,601692661014597148005957599258),(928,4722776358269995270214),(930,19193348113),(932,76171477315281164759933111),(933,8929061901822569136274),(935,1139547611231649980),(939,130304678666394),(957,6899789433930282745880),(974,134156727894228),(975,134702725243034),(983,28790972463),(990,76473708765686172980248776),(991,11806425149669825175577),(993,819754099772031030),(995,837768498281513018),(997,80273610948672),(999,98967590600790),(1001,80273610948698),(1003,1026919683100868776),(1005,1288079527045980185),(1007,1558304301049856026),(1009,1558304301049856059),(1011,11806492703664504242205),(1013,1135006073687965820),(1015,8929061901823307538601),(1017,1085495067505270953),(1018,188022327369750),(1020,1288079527045980215),(1021,136351656386614),(1023,136351656190009),(1026,1540294300318351379),(1027,1058448728716075162),(1042,10134487087),(1043,4612231017210325729309),(1089,9187564043223428407462),(1102,1089997560506671187),(1115,131951059410991),(1116,1094477525197996179),(1117,2629919),(1118,21542158358),(1119,396364600662237198),(1120,1237131),(1121,4722911480553876947000),(1122,1292603466162077744),(1123,157236270161942),(1124,4722659247634971279374),(1127,1094503917638443206),(1128,3383599),(1129,53199119357155448965939336),(1130,113643749955257344492838937),(1131,576527280542253112),(1132,4722659249833927426065),(1133,3481959),(1134,100617260703894),(1135,3088512),(1137,74962256293719262832951494),(1138,12359895052267089952816),(1139,576522881690370096),(1140,3547423),(1141,70374851567630),(1142,1058448728514674830),(1143,34156139369243293977493518),(1144,1094478076094898346),(1145,1441214007528063023),(1146,3506304),(1147,2351232),(1148,842268248410013742),(1149,96719821529831566045831224),(1150,1058458625931436205),(1151,157236270161934),(1152,563008783400837149),(1153,6936818041062511763590),(1154,1094477525801844870),(1155,8633913992245169733770),(1156,2842752),(1157,851278747542053002),(1158,576519582350270546),(1159,1062978716488294539),(1160,1085496714558021771),(1163,9335142504913780211913),(1164,11677990934),(1165,1139543212648366288),(1166,1044962122311065775),(1168,4722659249833994534926),(1171,80273610948694),(1172,3481935),(1173,70374113460238),(1175,3408000),(1176,1035943925054292115),(1177,3416379),(1178,1058448728514699406),(1179,15385161086953331720252),(1180,3440768),(1181,139103523545288),(1182,1040432131049119914),(1183,3481903),(1184,1121523314097250473),(1185,1292563332980850710),(1186,252231818856939542),(1187,16980418780),(1188,3449175),(1190,396364600662245398),(1191,1094503917571096746),(1192,2596457950851484363688857282224150),(1193,1292563883072307222),(1194,626472622208433566263493066932),(1195,4722830383871055749134),(1196,129207784259722),(1199,1040432131183337622),(1200,842269349196734606),(1201,9187573042176412975271),(1202,14315123807345938333762),(1204,56826413437437686706446470),(1205,1139547611231617208),(1206,133606032556210),(1207,846779546229497995),(1208,103366643826827),(1209,824241204979908742),(1210,8670811988390934077609),(1211,1062978718233223343),(1213,1058448728111824942),(1214,1094504467595583658),(1215,3383631),(1216,3416411),(1218,1094503917571162290),(1219,170975803129870),(1221,9298280537558256320614),(1222,1139547611231748312),(1224,2744607),(1225,1085494517078286505),(1226,1058448728111038479),(1228,1044962120432017583),(1229,1040432130981970062),(1230,1134992872366907451),(1231,70373106745392),(1232,12618090908758831530006),(1233,133046746112064),(1234,1103452285570842680),(1235,13208413754460270542886),(1236,810743601982406702),(1237,1116995524341596314),(1238,842273747041968275),(1240,8590147598),(1241,8590114830),(1242,16711983288),(1243,3481969),(1245,129206173802669),(1246,1135039063399211180),(1247,1288079527045734425),(1248,576496490189807633),(1249,3449203),(1250,6494024117452704669832),(1251,76171219020309195453202601),(1252,102816753819802),(1254,166029477404714),(1255,16624574905800796888285198),(1256,8633918497494601515146),(1257,16643465271),(1258,2028404384168011861222355525255174),(1259,247615514018863101733507317766),(1260,1085496717980688557),(1261,3416435),(1262,56524108186546137139044491),(1263,97315369525304),(1264,2028466291749516060052333485178886),(1266,157236001628185),(1268,824254950418817166),(1269,563012080190840849),(1270,31435871654542306642878486),(1271,129207784136843),(1272,129207784038539),(1273,824254950418858126),(1274,127558852821209),(1276,6899915550115495256203),(1277,3481963),(1278,139104060407989),(1279,103915594293390),(1280,9664200719),(1282,1026919682631098536),(1283,3416427),(1285,1080959577744744497),(1286,1080965627274182828),(1287,8412557569709464420508),(1289,13577366650333239574576),(1290,3449191),(1292,1080963428250878096),(1293,74962293209726508034818248),(1294,851282596235452572),(1296,136904500256972),(1297,16644513965),(1298,1062942976655319104),(1300,113643749955257344492765209),(1302,136903694680169),(1303,6899911046515867697290),(1304,9187577558973267247304),(1306,69520134534379144305860742),(1307,8486326530506415587462),(1308,132506453704913),(1309,9298280542513307254996),(1310,1094477526070542490),(1311,626472622208523650349258932396),(1312,1139547611231781084),(1314,954875282531164297),(1315,14564253830),(1316,1094477526070509718),(1317,133605831188693),(1318,136905573990569),(1319,1094498968359362743),(1321,563016481593032760),(1322,96768768655375),(1323,134702725259445),(1324,8633923006042299809964),(1325,127007620407462),(1326,1099011915513651410),(1328,8892357563211104788625),(1329,1121530463808970968),(1330,1441220604597829661),(1331,13356005721448725102666),(1332,1121528813870252208),(1334,247613398103517356855681761295),(1335,1558304301117038621),(1336,3473536),(1337,76171514204269013838307544),(1339,134702725243050),(1340,4722911482202070384665),(1341,62871522110316105037914252),(1343,101167352135815),(1344,6937292216377845716658947809886233),(1345,1099011914909311159),(1346,1094503917638443208),(1348,12618090910408166268950),(1349,9298280542513911234761),(1351,116010826260627),(1353,8590147606),(1354,73450729886136926427529384),(1355,9187577559523492823249),(1356,1067482319471329453),(1357,1085494518957400233),(1358,576493741612089370),(1360,576509136654090295),(1361,70374851567638),(1362,4192710258614144095408718211193115768867061794),(1363,1121496924475957398),(1364,9597616150),(1366,576517383058546710),(1367,576529479565672540),(1368,38690090862199362336251929),(1369,157236001693722),(1370,8590147601),(1371,576527279736946744),(1372,111225898316026437949849648),(1374,576493191252230170),(1375,576491542320398358),(1376,70373106712624),(1377,1040455771018903687),(1378,563012083009781840),(1379,13208413754460270772294),(1380,1040455772025577647),(1381,8965964399368870273158),(1382,109413756493959),(1383,1121523865061089449),(1384,824256049930616982),(1385,8486331036855090659496),(1386,1121523865060974759),(1387,1121523315976634537),(1388,127558852821192),(1389,846779546028138630),(1391,1121529913046130869),(1392,112163810771143),(1393,9335119983616638746824),(1394,1414180314800414762),(1396,576517382991380494),(1397,2629760),(1398,11806492736650255753272),(1399,1080992019110232231),(1401,1121528813870399688),(1402,1121529911972389045),(1403,544757696995555425099690688652),(1405,1441220604597854256),(1406,1396163716999209010),(1407,129758144512204),(1408,576529476142694429),(1409,70373106745400),(1410,8707921674059747000488),(1411,139104530301141),(1412,940909693458729988909940834361),(1413,1139547609419415733),(1414,15089733922307694616582),(1415,1139547609687883957),(1416,9298276039463032750258),(1418,9150404794861318774800),(1419,70374582861849),(1420,38689795678274731679236166),(1423,19193315345),(1424,1288079527045947421),(1427,133605831123122),(1429,1558314196654506013),(1430,9335169527061367455956),(1431,188567989174286),(1433,123623216985055448723996682),(1434,1139543212648267957),(1436,2028456387322249135360833805762570),(1439,70374113493006),(1440,10134487066),(1441,12507189738243388162054),(1442,9298280542513306992820),(1443,24360697870),(1444,6937292216377845716658947809886230),(1445,1139544860908806301),(1446,76171292834334579537576138),(1447,129758144512221),(1448,1878051077896093722),(1449,792729753094414482),(1450,103366642786331),(1451,1139547609687875765),(1452,1441220608355999797),(1453,2028466291749552949036331521163270),(1454,544983389170769934),(1455,1139543212648317132),(1457,66498742345067554189582476),(1458,247615514129584100224161562647),(1460,8929070911221921120426),(1461,113652604392412726822567977),(1464,623996742166823858302160109778),(1467,12619077197077225750535),(1468,1094503917571096749),(1469,222108463186019),(1471,252231819058159630),(1472,127008761258150),(1473,2028448957264014187361744988528646),(1475,1089975025887764626),(1476,8929066404872709161106),(1477,66524816007216),(1478,792356585258722914493996171311),(1480,828762946549137542),(1481,76171182131347189529133243),(1482,576524531696156754),(1483,56220991170807508924579895),(1484,842273746773524627),(1485,2974031),(1486,842273747780214938),(1487,10402922518),(1488,1139539913106366621),(1490,1121523315305275561),(1492,117269494144196338226946082),(1493,14942272563556993163270),(1494,11806492703664504217625),(1495,122105197422654854925770786),(1496,102816485294234),(1497,133605831155925),(1498,1040428282691068039),(1499,130303873360038),(1500,1490967),(1502,1058449279075868826),(1503,1094503917571219669),(1504,1085463729074946190),(1505,14564352146),(1506,139102986346675),(1507,9187564045425740382425),(1508,1085463728604979342),(1509,1044962122311000233),(1510,1094478076094660755),(1511,8597119583838905966732),(1512,8744810635517526139046),(1513,1040428282691272873),(1514,103366643761299),(1516,544755278406032920444406988938),(1517,157236269916174),(1519,824229104915439633),(1521,1135011021960085660),(1522,6936818041062713122950),(1523,8966135548799832473746),(1525,73146875099735434166681735),(1526,1040432681274695830),(1527,788210208669253766),(1529,8523413684433464967302),(1530,111829918476942290041921591),(1533,9335169527061367193779),(1534,8412544060560386654376),(1535,76171182131347188388020378),(1536,127008760782983),(1537,1040455769877831815),(1538,1121528813870399654),(1539,623997044361407791257462669479),(1540,9150404786065158586390),(1541,13651113095330943262770),(1543,1139547611231699156),(1545,1504258906229702670),(1546,69520614073150672412409991),(1547,13577380161131920097297),(1548,8590319638),(1550,544750442702745451429784289418),(1551,1121530463943147702),(1553,1085496717980573866),(1554,391843957598208014),(1556,163425616307353245215308726278),(1557,8412526042313250930856),(1558,846779546095444138),(1559,846779546095444141),(1560,56524108186547236784939142),(1561,1612345298024849446),(1562,98967590600768),(1563,6899893027719043416128),(1564,8892118868581959295122),(1565,9298244509318241452204),(1566,102816283992218),(1567,127008760971398),(1568,1094503917571063974),(1569,15435620416),(1570,1094503917638443174),(1571,102816753819818),(1572,101716571013289),(1574,14832787602),(1575,6862977020473640075402),(1576,1139539913509036205),(1577,842269349196808334),(1578,792357796324418884869007278127),(1579,1504261105521393734),(1580,1504261105521393678),(1581,9187577545776107536564),(1583,102815948316811),(1584,1139547611231781052),(1585,435806883542358030672054009992),(1586,247615514129579596624601300998),(1587,9335151511563211866284),(1588,1058470169796796554),(1589,13208386729564038815782),(1590,623994626140594960057253593254),(1591,1040455770549117063),(1592,125358554357905),(1593,96768768532615),(1594,85772310036623),(1595,131951865233435),(1596,1085496717980590253),(1597,1950144406665822222),(1598,623996742166819330510323900585),(1599,68915671633582329186009230),(1600,1053944579802652841),(1601,70374851321870),(1602,31133049948863736691679246),(1603,134705611301043),(1605,1121528814205984944),(1606,576519582283071502),(1607,96768768688143),(1609,1139544862318485692),(1610,806214706070511642),(1611,1558304301117038618),(1612,8929264587446643253417),(1613,1139544860908757149),(1614,1085468127255666827),(1615,9187573052624927580329),(1617,116562394153159),(1619,56221839824645732097507474),(1620,72846451650961772264423600),(1622,1116994968142667834),(1623,1117024664621293736),(1624,101713416036412),(1625,70428415436174596618125454),(1626,131955691233424),(1627,1135035757280059467),(1629,96768768655499),(1630,8929061902373466046630),(1631,1121528813870317752),(1632,128104850071694),(1633,9298280541963685331113),(1634,70730536080009972552138919),(1636,1612345848116207654),(1638,8276139231400080858977336694308914),(1639,14027415690),(1640,1058444880022667402),(1641,1925349),(1642,599232499111769452597506064552),(1643,16175112368),(1644,1135033558256771143),(1645,101167351849095),(1646,9150666051479267508390),(1647,1040432130981437511),(1648,9298276032309361516649),(1649,8707921672960638042284),(1650,134702255218834),(1651,12214550551),(1652,1094475876803190950),(1653,9298240006267967209642),(1654,9150639029324163661929),(1656,1116991675178483832),(1657,1134973634403524694),(1658,1135040155125456982),(1659,1630361895557619754),(1660,130302598029450),(1661,138554573168781),(1662,103366643605651),(1663,8892389116999019921579),(1664,7505115550093248009750285254524978),(1665,13651113095330339184727),(1667,74960337634145321691955320),(1668,124806650757288),(1669,8412557571359201657000),(1670,1026919682631073959),(1671,1089950282312196177),(1672,9298249016208954138736),(1673,9150404784419448447030),(1674,9150675031733708955702),(1676,12618090910408166268953),(1677,108203325485551235583762502),(1678,113643749955257346237980728),(1680,15089733908563463725062),(1681,68915671624569631903293594),(1683,842274297670353043),(1684,1094477526137757831),(1685,68915671629080378624761991),(1687,136903225057464),(1689,824254950485975175),(1690,842269349196906635),(1692,8670987630975357599883),(1693,9298240006267967250602),(1694,1040432681274720431),(1695,69823878640316744065187990),(1697,8375664084311025746090),(1698,1121521114201645228),(1699,1139513522210095258),(1700,70373710807054),(1701,98967590600728),(1702,70374851567633),(1703,8966158054153451397289),(1704,828762948898177171),(1705,10469466139),(1706,157240632238094),(1707,1139547611231748280),(1708,1035891143395270746),(1710,450583),(1711,544755279439118145865691332752),(1713,12482723863),(1714,100953939833753197487767566),(1716,810742502202146832),(1717,563012083009732650),(1718,183623408468015),(1720,1396163716999208998),(1721,3367548648892260790728930442054176270729756678),(1722,2028404386283927211470834052063238),(1724,11806492730053185994799),(1725,11806492703664571342873),(1726,1139514620849135674),(1727,19193520150),(1728,19193520154),(1729,4722659247634904170513),(1730,16711983320),(1731,837769598330101899),(1732,594274089419844137426158207116),(1733,931007081019916751981895352376),(1734,1099011913835569335),(1735,2351385),(1737,1288108664036909082),(1738,1035944476689227950),(1739,6863017558368784269427),(1740,74962256293718159898493070),(1741,842259452384034902),(1742,76472675437228434505547921),(1743,10470252679),(1744,9150639005139740221578),(1745,132506990280849),(1746,127008760971407),(1748,824255500577259655),(1750,97315168198715),(1751,1121530463808970936),(1752,68723839295544),(1753,10134487054),(1755,1103507265045233832),(1756,118761215754333),(1757,12483518599),(1758,11437801044057981911095),(1759,1657386792259166225),(1760,133605830836370),(1761,9187573055923462897873),(1762,12214861838),(1763,1062978718367301770),(1764,127008761127081),(1765,1139543212648169648),(1766,9335137998015349260457),(1768,74960116241692341310070841),(1769,1035930174715650106),(1770,1067478468093370536),(1771,1080962878159519856),(1772,13651108582384393183282),(1773,8707921672960839467182),(1776,1121528813870252141),(1777,614091710584585833374241366214),(1778,1026919682966642856),(1780,1094500065857601704),(1782,1288168044376326158),(1783,5111773884190569820362239156502682),(1784,846779546229506194),(1785,98967590600794),(1786,1080990361923018823),(1787,1139547609419407541),(1788,116560313606293),(1790,1288108664103845904),(1791,157233317068817),(1792,29058351126),(1793,414381199000289302),(1794,10552573523844911554607),(1795,8965959893569615552647),(1796,138550948364315),(1797,166029477404710),(1798,9298212957725321977899),(1799,833234658661392472),(1800,19194404911),(1802,102258473934875),(1803,102265050841115),(1804,576522881690107921),(1805,7505115548279785466268318564147250),(1807,1040455771018895529),(1808,1053939631262097546),(1809,1288168040215273498),(1810,1288162541986045978),(1811,10552672603039532548143),(1812,1288168044376326231),(1813,1288161442340200495),(1814,12618608837559453409302),(1815,12322934004626560786446),(1816,22951780374),(1817,4722911475605000618009),(1818,183623811121199),(1819,76171182140359338062487722),(1820,1040456870329155752),(1821,128650981490777),(1822,16309330146),(1823,842273747645841542),(1824,74962256293718160435437736),(1825,126451958202457),(1827,1414224295265525786),(1828,1058442681200779406),(1829,19194404881),(1830,238047489024038),(1831,435807790716392139002450395270),(1832,73450729886136376067539078),(1833,1089937637928083513),(1834,63227757748288),(1835,1558374119434092570),(1836,10134610048),(1837,66526493810745),(1838,1085468127255675049),(1839,133605830647955),(1840,1139544861915775181),(1841,1116993324513018006),(1843,4868293340527363209823885051658376),(1844,16175112400),(1846,16711983286),(1847,138555110064257),(1848,72846414644858892733243558),(1849,1425423),(1851,79173427617814),(1852,15369420823),(1853,1558296054712647739),(1855,576510784042360857),(1857,9187573055923462799541),(1860,13356005721448725102683),(1865,960678044181140015910979174434),(1866,1288079525166833686),(1868,11807033199945849511996),(1869,1116992771736477756),(1870,10552654602935479500891),(1873,563013732679901276),(1874,72544035498877165318299690),(1875,8486321999411614703658),(1876,6899875013319594303622),(1877,73450877460084016599351430),(1878,8633859946850014077069),(1879,8965964399369407144070),(1880,1022419930287661190),(1882,1044962120432033961),(1883,8412557569709195894923),(1884,157233854144537),(1886,1360149214235320362),(1887,102264245534735),(1888,4722875425365424259089),(1889,21542158350),(1892,1094478076094898315),(1893,27716345878),(1894,68915671624572380950904982),(1897,138554706501746),(1900,96768432914478),(1902,132506386596049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049199 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc842d38e5f083d 0x19a6011861a8c07 0x371234dc4b706a1 0x296c33747078046) (w 0x30ac6628993049e 0x1c264d18e568cdf 0x1f7a387cce702b5 0x207440888190826)) (q (w 0x8c47d883e8e3f 0x1c8e56388448e43 0x1c961fa83f30d71 0x5410c82b313a9) (w 0xd6406281170396 0x1b7a00ac1610232 0x98c74940c58342 0x72e1ab835504be))) (q (q (w 0x21a2131c4b712b1 0x12bc4e185930826 0x21e401188a31272 0x22ac25d80670a6e) (w 0xc7c47886b104fa 0x1cec0da889b17aa 0x29e443442b38366 0x8c42488ad05fa)) (q (w 0x1e4c633868d0b52 0xacc10281f7140a 0x375a159c1a71116 0x69c159833d0682) (w 0x375c16082e08567 0x1a360d3888b1a16 0xc6417082e91601 0x212401182b3115e)))) (q (q (q (w 0x1b7e346833f0f6a 0xb8413e82831a01 0x270c357835505d2 0x14c419389390c36) (w 0x212436f8a3d0976 0x1a3411882230046 0x1cea346c2b3036a 0x21a236fc68d0366)) (q (w 0xa0c73747278cba 0x21e43da84850e4e 0x37c16c86b10272 0x6cc36f811b115e) (w 0x1a3447881b51156 0x4e435847278566 0x7dc393473b826e 0x1c9e34681f7063e))) (q (q (w 0x43c4568d110d4d 0xba416283011092 0x121451787b5115e 0x375c4b786b110f2) (w 0x69c44587271a16 0x1ed434682b3115e 0x43e0d986df0e76 0x8c1aa42b385ca)) (q (w 0x94c56088488d1b 0x80c15982e90496 0x92a353c023021e 0x43c174802313be) (w 0x152236fc8490566 0x17e42c782b50782 0x12bc1aa85230a4e 0x1abc4fd825f1c36))))) (q (q (q (q (w 0x29c4560889b1386 0x30040e089390c36 0x7dc45184b51a16 0x1dbc36f81e3040a) (w 0x222c3ee8c7f0136 0x1ac4146827d1156 0x212401186a7052e 0x292445682b305d2)) (q (w 0x392c3b7425f821e 0x924193809b0646 0x18ec560825306aa 0x8c30d86af11ea) (w 0x375c0fb82e91092 0xa34159825f0606 0x43c35382970d62 0xd52087c10f05ce))) (q (q (w 0x18ec3528015802a 0x18fc549804b0c9a 0x1f7442b89b311ea 0x97e42480231112) (w 0x3dc12f846310d1 0x1e4c456810f05d2 0x94404c827a8567 0x152610185279976)) (q (w 0xacc18083031bad 0x46c45e83548567 0x3dc18f8325064e 0x7dc08782db05d2) (w 0xace42480230566 0x46c353c0231525 0x180425c8a4e8dbf 0x80c1028671036a)))) (q (q (q (w 0x1c9e04082ba8c03 0x118c42482fd04bd 0x22b407b879310d2 0xec443c425f821e) (w 0x116451684d08e77 0x12bc49c8aad142a 0x26b4358474386f2 0xacc0878d290c02)) (q (w 0x6d46018c3e8c03 0x43c07b87431136 0x22ac25a825f0566 0x97e43488a30c02) (w 0x8144d68d330d61 0x8c12f42b3821e 0x2304087425f8566 0x1c84414410f84be))) (q (q (w 0x1e9c3d6801e84bf 0x7e341824102d2 0x7c19c8bdb10fd 0x186c474899f1582) (w 0x8c30d8c7b003f 0x7e011801f107e 0x20ca159c4f51039 0x2f4a300c8790262)) (q (w 0x12a400846b184de 0x20449047219976 0x80c3358251064e 0xb9407b875f0046) (w 0xb7c14b872104a6 0x13c43b9466b834e 0x2b044ed82fd0b1e 0x1db43b584af0aba)))))) (q (q (q (q (q (w 0xd439c87511332 0x94c0ed866b0022 0x9f414b87710e42 0x8c16f867105ca) (w 0x4d2278c1a70ebe 0xd541d78631043a 0x1a4c07c85230b1e 0x26cc50389db0d4a)) (q (w 0x1dac2ae863f095e 0x2924388827d0ee2 0x1d9c0098c7305ce 0x8c3b487610eaa) (w 0x2043b987510ebe 0xc9c32940f98eda 0x445cc80f715b6 0x80c102808101f2))) (q (q (w 0xc0c0eb8c7f03c6 0x8c3af82e91892 0x7040c3876909e2 0x109420d4011834e) (w 0x1e5207cc45508ae 0x10e40a9413585da 0x372c0ed891a89e3 0x19ae09d83228ca7)) (q (w 0x1c4630b8a7716d1 0x2645e984bb18d1 0x1c8649a820504da 0x6ea06fc0df18e9) (w 0x6ee01781d105b2 0x204239cc063199d 0x13bc4f6474385de 0x99c46287448e8f)))) (q (q (q (w 0x1d660118e588e9b 0x92c3b4c26b0fad 0x1b6a3bec28d1cba 0x27a400887b18046) (w 0xa342548d331bca 0x26d471f8cdb01ee 0x8c48c42db85b6 0xb6e16d80f70953)) (q (w 0xbc23efc8b71399 0x8c412480f937a 0x222e0118c18904b 0x225e28689d90011) (w 0x20fa462c25b1425 0xde416348cb8bba 0x2ec112820c858f 0x23864d0883c919b))) (q (q (w 0x80c3be48fb9096 0x21ec60588769227 0x1edc60587b2922b 0x1d8a48ac9150246) (w 0x114a48dc76b155a 0x22a244ecaad113a 0x1656437898b0b2a 0x43248fca0b133d)) (q (w 0xb6e14b82db000a 0x2486457825b109d 0x1daa1dac3b50a65 0x2366011884511b2) (w 0x1e64096c25b0259 0x219a491c7930f22 0x4b64378869025a 0x249610489ef17fd))))) (q (q (q (q (w 0x1ce00280730089 0x1076172841d0379 0xd5471383390ea5 0x94c35288e900e6) (w 0x2b0431f861b1382 0xc0c2868b44925b 0x29843ab8da29297 0xa64146894b0fae)) (q (w 0x39a24adc05f013e 0x27c4ad8cd70162 0x335c4ef88428163 0x25c00f495b8046) (w 0x46c4d8401f84a6 0x17ac2c0875712bb 0x127c04b8421088e 0x8c1fd8a391442))) (q (q (w 0x3adc07987d7003e 0xa5c174801b12b6 0xb6c002894b083a 0x20f24b3c28d0532) (w 0x24b4425883f0cba 0x2ec0b384ab08fa 0x17bc3ab82330236 0x142c28583073a)) (q (w 0x259c00f802305d2 0x2c44ad87d71d6e 0xb6c20e82e90036 0xa64146894b000a) (w 0x36142518e68803f 0x245403088748163 0x276c363815f07d6 0x186c2ae88f511d2)))) (q (q (q (w 0xfec51085f50b52 0x1d5c040858307e2 0x9ac4888bc10046 0x3adc0da82d91872) (w 0x80c05889131d9a 0xa6413e894b003e 0x7e16d828d052e 0x34d44fc81b5180d)) (q (w 0x26d416c854880c3 0x80c0308ecd0312 0x18616d828d0532 0x1f5c4d486851085) (w 0xba418180231bae 0x2c616d828d05ca 0xb644da8d3f0505 0x2c616d82990162))) (q (q (w 0x8c09689e51245 0x20fa096c8e90036 0x213c423883d0762 0x186c389812d1096) (w 0x2d1401184ed0c7e 0x136c492828d0532 0xa6416c81bd168a 0x2c40c28005051a)) (q (w 0x20f2096c01f00c2 0x3154141c78313ca 0x18fc30d86a511d2 0x317c01182e9073b) (w 0x2c409682e50036 0x7e16d801f00c2 0x1e72030c2050a61 0x380437d40b19496))))))) (q (q (q (q (q (q (w 0x3254170412d89ae 0x14ec423441d81ee 0x15d42b7892104b6 0xe7400d45498046) (w 0x370c15745ef8046 0xfe41f64685831a 0x24560b280be8df7 0x248e0e889c91409)) (q (w 0x24b618085bf1b5d 0x30fc0028c01189d 0x28842fb494b836a 0x30ac0d385b092b7) (w 0x107620e8a9292cf 0x29224b7c2db05c9 0x381a4bcc037006a 0x88c67e4983805e))) (q (q (w 0x34244b64989935a 0xa6451e82231246 0x195a491c2c103a2 0x20fc427815f0c0e) (w 0x8c76183550f4a 0x23c467e81728c0f 0xb9c49186d88caf 0x20f2491c29905c2)) (q (w 0x21a24b6c783162e 0x20fa4c5c7930796 0x211441e884b09f2 0x1c2c381498f908e) (w 0x25be4b782de8e17 0x25ba4c9c50d0b09 0x37524cbc1ad0606 0x9840ca44cb8996)))) (q (q (q (w 0x86415a84310b6e 0x9861aa8359022e 0x2bb215ac8f30035 0x189c6bc49a18c42) (w 0x195e76486569347 0x39824d4c4c71c79 0x1c51a49af86da 0x18636980609363)) (q (w 0x286a039c18500e5 0x361453946d39cd2 0x272e3138ec09373 0xe32093c189024d) (w 0x18744a8436d86da 0x18763108660871b 0x6520f9c16b03e5 0x39bc6c541958982))) (q (q (w 0x188631386908983 0x180a272c26f09c9 0x36140654435886a 0x180e0c28e4e8197) (w 0xd5a313c0231811 0x58432a86a50046 0x188e31188c28cc3 0x2aa327c1890c9d)) (q (w 0x9a430140ab9b0a 0x1a460118ea68c07 0x3422461c4050f31 0x31824a8c341067a) (w 0x25441b8861707ba 0xf762dd85070a0a 0xd541c782ab0329 0x1cc435285e30bca))))) (q (q (q (q (w 0x19540b4825504b6 0x25144648c250cb2 0x65608580971afe 0x355a12ac25314a9) (w 0x392400d42ab9d6a 0xf5a2f2c081012e 0x22c6b443d78b22 0x196623186228b23)) (q (w 0x243eb810d05cd 0x32007c00f1a1a 0x1ee24a8ccd119a6 0x18ae20981230c56) (w 0x2ad24e6cd531c29 0x6a4eac7751c12 0x7fc4ac49df834e 0x38ba492c92513c7))) (q (q (w 0x1b141eb49e78d8a 0x27de0c68a2093db 0x27dc2fa85bd1471 0x8a42c1818d07f6) (w 0x62c66a89f98462 0x1ca501c59b030a 0x1b1c1eb4a0980be 0x4cc508c09709c2)) (q (w 0x6f425d889707f6 0xfc4501896f152a 0x6340c580230b06 0x166c0c282310452) (w 0xfec4fb41338a16 0x8a409985f70b0e 0x3dc15d41338462 0x88c3ac8bc0837b)))) (q (q (q (w 0x7c517450b8266 0x4cc1a0850b05c2 0x160c203809c8a17 0x6cc5e082310452) (w 0x8a409982230496 0x142c0c582a50016 0x2f043ac89f905c2 0x1e0a099c1330446)) (q (w 0x4046b187991342 0x1c5c575813f0576 0x6341b38023012e 0x4cc2c085eb05d2) (w 0x2762285c2310452 0x19c2858a3d0976 0x166c1118533199e 0x6c11882290b06))) (q (q (w 0x14cc2c187391782 0x142e11882230452 0x24d22c3c63b09c1 0x2f143eb471793e2) (w 0x1c5e38b8c688eb3 0x1f5e63c84e512a1 0x31441318d871621 0x254472081fb00c2)) (q (w 0x14ca44bc4b70fae 0x9ac2c189f7999e 0x24462a781fb1222 0x9322b2c56515fd) (w 0xc8a4fcc9f11a76 0x552501c95913de 0x284e0a0813d00b2 0x20da0e9c1d3029d)))))) (q (q (q (q (q (w 0x2b2a50bc78105fa 0x76c5e94a1b8686 0x258400d4a1f9796 0x228c0008832944f) (w 0x7ec1314a2b90f2 0x25440fd82ac945b 0xf7c1ea852e855b 0x355470b815e87bf)) (q (w 0x28d64f781409467 0x2b424fcc9f912b1 0x17c0a04a43839e 0x27252ace5f14a3) (w 0x3d452fc0070016 0x1e82535c1d314c3 0x32dc43f4a738246 0x289e04b8a2694eb))) (q (q (w 0x20fa53ec2a90515 0x267c31d8823118e 0x23dc1674a8791ea 0x212417788ac951b) (w 0x3dc4f94a919036 0x27cc00d4a9f8102 0x1e0c04b8b7e9557 0xf541db4abb9016)) (q (w 0x16611980590a66 0x29021eac6830041 0x14823a7c74f0462 0x2e6c1f54ad18756) (w 0x9b40d44adb8a42 0x2b9e47b8a3295bb 0x20fc3af8d4d1045 0x237c68e4aed8046)))) (q (q (q (w 0x25d40eb867091bf 0x76c2bf4975834e 0x26540b0457f8b06 0x2b9e04b8ae6932b) (w 0x2afc4d9812f01cd 0x39e07f8e7f1526 0x26743d183391071 0x26762e18c9a8f47)) (q (w 0x1da2509ca13029d 0x132c29b476984de 0x2d3c255452f8a5e 0x205c082878e95e3) (w 0x12dc56b852e95f3 0x264e13789929603 0x2b7e2df8adf183d 0x1d1a293c2070a4d))) (q (q (w 0x2124621880b022a 0x4560d0884d108a 0x1824158821b0c5d 0x7261ab83550392) (w 0x1d1e764820d11e1 0x2c461a18d291d5d 0x37e2185c26f0615 0x2c4e0a78321088a)) (q (w 0x321258bc1e309f5 0x2a3212ec25d012e 0x213258dc0231772 0x8c42488451572) (w 0x2c76702801a9573 0x2ae2591c02314e1 0x2ae6424875f07f2 0x37c2592c3791a35))))) (q (q (q (q (w 0x37c18f4b2999fa 0x18c03740df8646 0x2cde6a98e169663 0x125459dc0231519) (w 0x2d1636e87b6967b 0x1ad448681b10f65 0x104c701811b0246 0x1b743d446b5968a)) (q (w 0x8c23e8b3d0d6a 0x20451346b5892a 0x23a43a2815f0ec6 0x3f41c281a30dc6) (w 0x21ac3c3893b0246 0x21843e6813f0f9e 0x125423e88630f52 0x1a643bb40fd8d6a))) (q (q (w 0x1ad407e81010f2a 0x3f6011849508fa 0x314c1a081f701bd 0x37e549811b166e) (w 0x1e240808c190fee 0x8c07e885f1be6 0x9b405f40fd892a 0x2040458765148a)) (q (w 0x40460c87f71366 0x1244246885f0f12 0x68e01184a1093e 0x6c48689350f65) (w 0x1ddc3db89e50826 0x2a4c04081230f52 0x125423e8b3d1366 0x8c47a863b0346)))) (q (q (q (w 0x8142c28a3e8d33 0x28cc0ef8303062e 0x20417282e70496 0x290c0c289f3034e) (w 0x25c5ed81ec8d6b 0x1ad436ec01b03db 0x18ec34c80f71772 0x1254011849f11ea)) (q (w 0x8d207ec0fd0346 0x6c40ff83d100b2 0x6a02cc3410aa6 0x8c06fcc1901be) (w 0x125421a82991772 0x37a0d1c0fd0682 0x3b2428040df9772 0x8c18380df0e36))) (q (q (w 0x14144c640df8682 0x12540d184b901be 0x37a402c893b093a 0x6a02cc0fd1352) (w 0x1f9c3bb40df95ce 0x4046b186af0f06 0x8c54981a38c36 0xf4659b81b1827e)) (q (w 0x14ca21ac49500b2 0x2b4c46081fb00de 0x1854183859705c2 0x140625b855318c2) (w 0x1454002807303dd 0x28740e2806f00c6 0x12dc280893b1376 0x127c24a855315e2)))))))) (q (q (q (q (q (q (q (w 0x1644d48de90942 0x1274174896b0342 0x1e42031c43501fa 0x1b843c4877714de) (w 0x71654988f50202 0x16409f8b3700c6 0x16624a802308fa 0x11f459b81c5027d)) (q (w 0x2932031c4950046 0x37452441c58b76 0x7be6c681af083e 0x186c35783551195) (w 0x17e463383271526 0x6845dc81850046 0x18c3ce84b903de 0x3f402c81c5091a))) (q (q (w 0x31455d4435893a 0x6c52c809704fa 0x1c2c308825304de 0x7bc0d084350afe) (w 0x1244246879d0972 0x6144d48023093e 0x3f402c81c500c6 0x2b7429440c5893a)) (q (w 0x19f400d820302fe 0x9f40f186271396 0x31dc5e683210646 0x2ee40d08a930236) (w 0x69c17344358046 0x10d414c87471652 0x314305860f0afe 0x61424f849500c6)))) (q (q (q (w 0x127407e8059038a 0x37c425b89b080c7 0x182c3078af11652 0x1274250849f092a) (w 0x18c02c80fd12ea 0x36340f78d94818b 0x3f42468975018a 0x2a3a062c06300b2)) (q (w 0x107c29589311892 0x1e742d086150732 0xd2403180fd091a 0x1640c28495018a) (w 0xd261c183a283df 0x7740eb81df18e6 0x37c0d382df05ce 0x182c57884b71276))) (q (q (w 0x8c25080c503de 0x127407e89a9092a 0x31624f805900c6 0x37e031839901f9) (w 0x23dc0ae8a9f1465 0xa6459b8ae70036 0x3f424a8023018a 0x2ee459e40c580b2)) (q (w 0x9821ccc0c503df 0xde462183750faa 0x1784514894d0bce 0x1cd4356802308c6) (w 0x1bf43df801a84c3 0x98442688ad103e 0x98635680190046 0x1e0c3c986fd0569))))) (q (q (q (q (w 0x363c13042b58046 0x27944ca426182ba 0x18445988532886b 0x14065de8935040a) (w 0x140400d88f30229 0xad4130811b18ee 0x68400c85f90d5a 0x46c280801a822b)) (q (w 0x45431d815d1afe 0x3145dc839901be 0x1640e280630ca6 0x127424f80fd0b12) (w 0x39c3ca4059892a 0x18e40e887b10b2 0x306400d8b9f1779 0x2ee402c833d0046))) (q (q (w 0x170c48b893a818b 0x1640c7849f1926 0x6c6c4855881bf 0x81403f80a30326) (w 0x25c46cf82e703c6 0xa346a38b29063e 0x124424a80df018a 0x62c01184a1093e)) (q (w 0x2062062c059067a 0xb4c29c881109f6 0x9f401181a117f6 0x37c4e48b0a81bf) (w 0x46c6a3832303c6 0x8c30d86951526 0x1e2206fcbb9067a 0x2a4c71281010cba)))) (q (q (q (w 0x217c537886681fb 0x23a437080fd0f52 0x351c08d861b11ea 0x127423e80df051a) (w 0x31402c84950046 0x3142e18292818b 0xf42062c059067a 0x168420f8a8f05d2)) (q (w 0x125458d85c30522 0x37e0628059091a 0x16424e8df703dd 0x3140f74059818a) (w 0x68c0628b3c81fb 0x31409f84950046 0xcb4370869e822b 0x1e0c3bb841308ee))) (q (q (w 0x3dc0808d630f12 0x2cf459b813f0046 0x3f4062849508fa 0x22c4729884a818b) (w 0x37c02c8115018a 0x31608086a680b3 0x2ee206fcb37027e 0x6c454e80f7084e)) (q (w 0x1e0419680231526 0x2cdc06f87830eee 0x3f6174841c81bf 0x45601189090e11) (w 0x2b1a0d1c63b0a99 0x21d443e81b186f2 0x275c22f881e83df 0x41c17088130f82)))))) (q (q (q (q (q (w 0x10ac07b810b0212 0x3b62130c45108ae 0x8b4149c081012e 0x1d6a196cde90996) (w 0x23d4085863b0e8a 0x28e42bf43999526 0x11462ab870a884f 0x338c23bc1ab0865)) (q (w 0x28840e2448d896e 0x53a0e2c059128e 0x37cc1a286170596 0x2040b289e91b3a) (w 0x2c7c0b0801b0eca 0x46c098881113ca 0xd1606f813f00b2 0x25c3af89e90035))) (q (q (w 0x572248c0811016 0x1e2224ac587068a 0x8c47b8501918e 0x12c45ca4495892a) (w 0x10bc21584970a2b 0x18c437286ed0916 0x39ec1d383ad0c52 0x138437087e308f6)) (q (w 0x1e5401181310826 0x41c3c487790f0a 0x17e424a81090202 0x10ae09f80df0286) (w 0x4fc08083450795 0xeac19681a2868b 0xd1c3c886190fc6 0x26744a38de91742)))) (q (q (q (w 0xcb63c481310dc2 0x23fc37880811555 0x1dfc28080f7065a 0x23d431d83450f12) (w 0x16406f842b027e 0x28a4453432d8046 0x28a443e43458f22 0x6c1a2872b0f12)) (q (w 0x1cc416a8193176e 0x24e429c8a070d2a 0x274c30c855d0c36 0x1d3c5d083470b52) (w 0xcb46ae80590b16 0xd1e06f8023027e 0x24404a83bf13c1 0x56c64b838f0892))) (q (q (w 0x4c43f185e311ae 0x18ec3c4878b0f2e 0x24e439888f50d8e 0x28a4073887c871f) (w 0x15744c08345071e 0x1b543fa89390e62 0x2afc13f816d11ea 0x39e0118d5d13a6)) (q (w 0x1ca422683bb06c5 0x10b427485b70a06 0x115c22983730712 0x24c2d084b90816) (w 0x64c07384c50b52 0x2afc16a827d04fe 0x162416685f913a6 0x1b543fa861b0d2a))))) (q (q (q (q (w 0x39e6ae802311ea 0x115428383730555 0x293404984590972 0x23d436a80e70b76) (w 0x39e0118d5d059a 0x16452085510389 0x2ab446b889e838b 0x21346bd87968557)) (q (w 0x34743c943458046 0xaac1a284631c86 0x186c49c86af0e62 0x123419389d30046) (w 0x26bc2a885a90c32 0x71409f8d5d06da 0x1644ce89471bd2 0x237c3c742ab81be))) (q (q (w 0x21f21a2ca790f26 0x4fc1a283639546 0x2c1c09343458046 0x8c1b141278a96) (w 0x2124311884486c7 0x2b1a1b6c463087e 0x1e3c49c8379142a 0x24c256836d0f26)) (q (w 0x274c01183450b52 0x7141b182ab024e 0xd1c6f482cd01ce 0x37c02c899d128e) (w 0xd1609f832d1aba 0x64c0d589450035 0x12dc2468093024a 0x274c1558127068a)))) (q (q (q (w 0xd1c6f480e7038a 0x37c02c8947133a 0x4fc1968d5d059a 0xa1413f80628127) (w 0x18e01182cd157e 0x24c1968d5d13a6 0x3574174806281cf 0x171c4a38ae2824b)) (q (w 0x71602c861901ce 0x4c45fa81350229 0x1e24176883e84ff 0x18c4ed827f050b) (w 0x71413fcd5d0aba 0x16a4049832d027e 0x9fc5d08950838b 0x7141b2895b0a22))) (q (q (w 0x4fc02c8947024a 0x16a406f8093065a 0x212a0e2c0e70b92 0xa145fa87951af6) (w 0x186c03189db0d5e 0xc9c0118d5d0aba 0xcb409f85a9038a 0x2a2409a41c58126)) (q (w 0x18c36a828511f6 0x4942fa845911ea 0x24c0738023038a 0x18e09f832d1aba) (w 0x26cc56086950d99 0x2c3a049c2ed0c36 0x36744f487c71afa 0x204045875d02ca))))))) (q (q (q (q (q (q (w 0x2a4c4d9801b0236 0x202406f80591832 0x358c01188230126 0x10fa049c0630f02) (w 0x24c6568837142e 0x18c09f80591046 0x20bc47f887480c7 0x8c47a89e70c76)) (q (w 0x266400d40938116 0x42c46e871e81bf 0x330400d40e781ee 0x37d46df876a824b) (w 0xc7a09ac3791886 0x283c3ac8a051afa 0x4920e2c309128e 0x26cc6bf81258102))) (q (q (w 0x2ee413fc8f50c76 0x18c0ef81d512de 0x7944d942ab8046 0x7441a2c023065b) (w 0xaac5678bb90bee 0x251c0318b57038a 0x2ee419642ab80b2 0x2d5c4a3830303a2)) (q (w 0xcb6031802300b2 0x355c27983dd0971 0x1644a385bb181e 0x1b5444e434780c6) (w 0x25bc47a80191772 0x277a1b6c50703aa 0x227400c896f1832 0x249c02d81ec871f)))) (q (q (q (w 0x125c3c7405b90be 0x16c08087890f2a 0x25bc14b81a70036 0x3dc5dc8aa7132e) (w 0x23d431d86d5071e 0xdb42f9860d00b2 0x8c22c8469068e 0x12d202dc32d00c6)) (q (w 0x16c56c8a210aa2 0xdb42358059128e 0x11641968469068e 0x27202dc0630046) (w 0x1c844a083b50062 0xed610281ab04a2 0x18ec4f281ed0f11 0x6bc4b743dd91ea))) (q (q (w 0xed400d83dd0032 0x11ac56c8a21096a 0x21e21b6c45906da 0x6c4c7868b03da) (w 0x9f418b81a70a62 0x3dc5dc8aa712de 0x276c31d86d5071e 0xdb425d855d11ea)) (q (w 0x16c30c83270686 0x18c0118059128e 0x11a4196834708b2 0x2d5c0e282ab0c9e) (w 0x4202dc06300b2 0x17c5c4810f0df6 0x1b1c1b9803102ee 0x8c0ed88f509d2))))) (q (q (q (q (w 0x20452f81ab17a6 0x1c8438b89350976 0x4042544011840a 0x34fc33d82e9056a) (w 0x6c02f88c10646 0xaae0ef84e880bf 0x17c0518cdb0062 0xe9429b84bb035e)) (q (w 0x1b1c02c894707de 0x8c31f86a509c2 0xad603180110102 0x25640ef84e90975) (w 0xcb60028cdb035a 0x28c4f8805f0975 0x251c15a8373065a 0x1a94031801100b2))) (q (q (w 0x34fa02fc0230c7e 0x1644a381df1182 0x25c64142b580c6 0x268c3d2883f065b) (w 0x174430b8b4b064e 0x18c02c838106ce 0xd1e011863f0d4a 0x77c15a8d2702fd)) (q (w 0xad603181af09d2 0x15c41cd80bb116d 0x13b40ed81e10a26 0x12941d1436d8046) (w 0x2ae205cc0410172 0x18fc38988b7133e 0x100c05c438f8046 0x3cc25284468173)))) (q (q (q (w 0x96c62140f39b12 0x3cc1f8857307d2 0xdb41c780b90f7a 0xc8c19383430c1a) (w 0x27bc1d2805d0842 0x256429b85390016 0xd1c15a84bb0a62 0x6c27086c7128e)) (q (w 0x8c31f87130022 0x18c0e2805f00b6 0x1b0c27440f380b2 0xad6011856f09da) (w 0x2ec05f816500fd 0x1d8c6ec876486db 0x290c13e836d1a1e 0x14015803511ba))) (q (q (w 0xdb445b438f87e2 0x13b40ed81e10ae2 0xfc41fc838f09d2 0xedc2998539056a) (w 0x1b1c2ae89db0046 0x12ec25681ad09c2 0x1ef21c7c00512b2 0x3cc1c7836506d6)) (q (w 0x4400d894700be 0x1c4c0318059038a 0x17e02d80230c7e 0x3ce0038d9f1711) (w 0x138431d8e111711 0x714008801b00be 0x36221c7c06300b2 0x183422384a3094a)))))) (q (q (q (q (q (w 0xdac1db807f0a66 0xed6031834300b2 0x1ef467c85090171 0x13821dac3b5165a) (w 0x18c008801b0f5e 0x1644a383b487bb 0x18c1a1805b0022 0x39521dac9590976)) (q (w 0xed404485931346 0xc9413e80e301aa 0x256405184ad07ba 0x3cc1a3838f0016) (w 0x6438883270686 0x18ec2ae89db00be 0x714008801b09c2 0x18fc352806300b2))) (q (q (w 0x21a202fc05b0046 0x18ec02f80899c56 0x714008801b09c2 0xdb202fc06300b2) (w 0xad401581db07e2 0x238c56c8da5187e 0x23d4363863f0e26 0x3af4348402b8046)) (q (w 0xfb40cf83e281ab 0x17ec42288051ada 0x212c41f8841012e 0x144c75e8169107a) (w 0x1b1c01081930056 0x1a0c3ef88f50daa 0x108c04480230c36 0x154429585d106ce)))) (q (q (q (w 0x251c30c86170a72 0x6c47a863b0412 0x18c02c81c50022 0x16c011805f03c6) (w 0x21e419687b48057 0x17740af40e38046 0x38c75e883f012e 0x18ec341802b0686)) (q (w 0x8c47a861b0036 0x1640e280110bf2 0x4602f81e300c6 0x64c66e82df01a9) (w 0x18ec34180890042 0x8c47a861b0036 0xb140f182050a56 0x2f1419e8617063e))) (q (q (w 0x164008818713fa 0x228a008c05b00c6 0x11ea010c87909f6 0x1974209837904c2) (w 0x13ec43388a51132 0x23d436a855d1302 0x356443b402b8046 0x17e42f887b03de)) (q (w 0x46c56c80210056 0xd940f18d470a36 0xb1453b8187178a 0x185c51f85390ac2) (w 0x24e450a84b50c32 0x11dc43a402b8046 0x21dc3458b250036 0x217c43d883f10fa))))) (q (q (q (q (w 0x39c5494089896a 0x219c3d9812301ab 0xa2400d40e38046 0x31dc091868b0652) (w 0x1a941aa80d505d2 0x21e2073c5dd0c7e 0x48c5a040898112 0x3ce00c87a911ba)) (q (w 0x260401180e701a9 0x17e407983270aba 0xd0c19e81c50112 0x164031802b064e) (w 0x440118939142a 0x11b42b040e780b6 0x16c00880590876 0x17441b2844c833f))) (q (q (w 0x12aa130ccb512aa 0x59e02c826102ce 0x26cc00d826d0525 0x8c47a863b03da) (w 0x2ee476686dc84c3 0xd0c01188f50c76 0x67c0b3826101ee 0x71404480e7062e)) (q (w 0xac193833d0686 0x251c0118939142a 0x16402d801100c6 0x46c6c0801a8023) (w 0x2da419181c51cba 0x16430b806314ee 0x4401188f50c76 0x21f446a87888057)))) (q (q (q (w 0x226011885f107e 0x229471d8d190f21 0xaa073c8a710ce 0x39c30c8539162e) (w 0x16a431f872f0112 0x23d436a80590c2e 0x7b2015c05b0046 0x397400d88f50c76)) (q (w 0xa4c5ed40e78046 0xd544cf832904a6 0x1a94193831701ce 0x8c47a863b0c7e) (w 0x59e2ee811481cf 0x78c34b8a9b1639 0xc943db83290616 0xd5408d812305d2))) (q (q (w 0x39c07183ab01aa 0x1a9419384b502ce 0x8c47a863b0c7e 0x3ca06ac55d1302) (w 0x8c06a883d01ce 0x21f472d835481ab 0x18fc35280d5107e 0xcf41a181c50046)) (q (w 0x18c2fc802b064e 0xae02d80590022 0x9bc4cf82830035 0xc9c6e6863b04a6) (w 0x186458284bb11ea 0x152c5af8b350046 0x251c00886eb0056 0x2042008c05b00b2))))))))) (q (q (q (q (q (q (q (q (w 0xca414984f517b6 0x2c9c54183170032 0x94c1aa870b0b82 0x186c4cf863b0d5e) (w 0x714011832711ea 0xd0c02d8011067a 0xae02c894700c6 0x42c5ed87450921)) (q (w 0x35647a8a930c76 0x20f441f85dd0f4a 0x8c2fc802b01c7 0x18c1a1833d038a) (w 0x17e4071402b80b2 0x353c5c640e38046 0xd9c203866f03d2 0xd54385866d05d2))) (q (q (w 0x186c4cf86af04a6 0x49c01580e30972 0xc9c008805b128e 0x16419e81c50686) (w 0x109a015c0630046 0x251c015836b0aae 0x164031833d038a 0x39e4bc83808057)) (q (w 0x3ce0d782ab0ce1 0x31dc5d7872d1299 0x22243ee82f71bea 0x268c456886910ae) (w 0x3b2c352835506ae 0x32c416f81a703d2 0x237407b80e701e6 0x49e1dd83650532)))) (q (q (q (w 0x8c193805b1d31 0x339c539815e82cf 0x2bac0b3419f8216 0xcf40e28023024e) (w 0x44193834300b2 0x49e015806300b6 0x25c00c819f1afd 0xd544d18a90833f)) (q (w 0x19540cf41e98046 0x25ea0f4c1e90d4a 0x38a0f6c081012e 0xcf40e28343024e) (w 0x2062093c06300b2 0x27ec56887b31642 0x98647a8a710c76 0x6c1aa89750e85))) (q (q (w 0x21e430d868b0d5e 0x432141c02310fa 0x14ac06e8a3d1b3e 0xa6454188dd1b1a) (w 0x2f6c27a87a08513 0x59a15ac6550557 0x24d404082b50d4a 0x6414181e90036)) (q (w 0x183409385610512 0x16419e81c50056 0x16c00883270686 0x2a3c0d0416780c6) (w 0x353c3ff428985d2 0x5fc14485a70972 0x1abc1aa82e9120a 0x16c19e81c50c36))))) (q (q (q (q (w 0x18c00883270046 0xa6446e428980b2 0xd5414487ff1182 0xcf40e2861b0d5e) (w 0x44193802300b6 0x682144c05900c6 0xd5417482891a52 0x18c011861b0d5e)) (q (w 0xa2602d8011064e 0x260c0ef80b9123d 0x6c0f48d2912f2 0x146cf807f100e) (w 0x23443ef430b8046 0x77c1aa80b90d4a 0x282a194c02305d2 0x64c0ea86790172))) (q (q (w 0x28c0f183290ce2 0x43446089ad00fe 0x8c4ba88dd0036 0x24d404082b480ff) (w 0x7a41aa801b0d4a 0x8c03f80190342 0x165c141830b0706 0xdc41448aff096e)) (q (w 0x251c0b38613160e 0xd0c193801100b6 0x18c02c833d038a 0x233a015c1270056) (w 0x1fe1b98c430a12 0xac031834301c5 0x18c02c833d038a 0x23c42958a4e8057)))) (q (q (q (w 0x319455887828173 0x2e440586c507de 0x8c0038013083e 0x1f24420883f107a) (w 0x35205cc371070a 0x2e429f87a50246 0x15440f6837100fe 0x7142e085a90c32)) (q (w 0x18c01586170b86 0x20f4008883f0046 0x16c4268059128e 0x20404b80c680ff) (w 0x42c16b808f0326 0xc8c405827d0236 0x78c34a88f1063e 0x1fc42384fb0c36))) (q (q (w 0x18c011883d107e 0xac30c85390022 0x2ca446e407f80b2 0x6740ca40b98532) (w 0xd3c12d88ad1036 0x196c49f823f0486 0x2e400c81e9033e 0x3a92063c023012e)) (q (w 0x66a06ac4cf0046 0x96c477812109de 0x14fa06ac09701aa 0x2be446784e3006e) (w 0x96c477812109da 0x2a440ca881a81c7 0x8c06a80e3115a 0x31c2958019012e)))))) (q (q (q (q (q (w 0x152c0f182050036 0x16a42e181c500fe 0xac30c85390c2e 0x164031805b0022) (w 0xa641f086d881ab 0x14ac00d80c701aa 0x16a402d81e3040a 0x4430b85c3038a)) (q (w 0x18642a5807f00c6 0x280a063c0590056 0x31c06ac31f0b2e 0x164015861700c6) (w 0x1a3c16940c78022 0x25c177810b047e 0x2d42071c8a71032 0xeac2ae84e10346))) (q (q (w 0xbbc4a94121812e 0x21f44088ce70e1e 0x49e00c80970242 0xbbc085898715f9) (w 0x49c4538819012e 0x8c1cc41278032 0x6c616826d0032 0x46c18f827d024e)) (q (w 0x170c0e2807f0646 0x31c02c802b0c2e 0x49e031805b0022 0x59e3b684fb0ec9) (w 0x9bc010857307f2 0xfe4207419584a6 0x170422886188337 0xac30b85c3038a)))) (q (q (q (w 0x18c0088059128e 0x840cd8166833b 0x186429c8195033a 0x296409381e300fe) (w 0x7140638a71136e 0x4401586170b86 0x656011805900c6 0x12b4291826110ed)) (q (w 0x2b7450d81731cbe 0x29642ae8a07032a 0x186429c831d00ca 0x185c2e181c50046) (w 0x4406380590056 0x49c0f1801900c6 0x80c56e817480cb 0x840d0867c82eb))) (q (q (w 0x65600d80230a72 0x170c0e282750339 0x18c008802b0c2e 0x18640ba819500b2) (w 0x185c2e181c500fe 0x78c02d80c700b2 0xc840088bcd024e 0x5d6031802b00ca)) (q (w 0x1a04673863b1bfd 0x964071823f09f6 0x8c04b801902ce 0x714137819c81c7) (w 0x4401586170b86 0x66a0cac05900c6 0x65401081670e2a 0x9f40ba80e30036))))) (q (q (q (q (w 0x49c0f180650642 0x1fc01186190a72 0x16c06380590056 0x75c639402180c6) (w 0x1d1c05c8b111d5e 0x31c010829911ba 0xac30b85c3038a 0x4603180590022)) (q (w 0x8b4113811b0b71 0x441a086190eae 0x21d2008c05900c6 0x21f443b885f164a) (w 0x19745aa85c48043 0x27943c4402b8826 0x1fdc270863b00b3 0xec4434405b90be))) (q (q (w 0x96c45588791146 0x23c2031c0231242 0x1e5a032c22f044a 0x1ee441b886d015a) (w 0x2b61c486b880ff 0x148205cc5891515 0x257a063c3bd078e 0x20ba071c29b01b2)) (q (w 0x3522093c831095e 0x135a0b3c0231886 0x12b41988107032e 0x310c4ac884f02b6) (w 0x285410a81e303d6 0x2a7455e801111d2 0x2104011861b1272 0x4c4422883d1076)))) (q (q (q (w 0x1da41254175907e 0x279c55e884903c6 0x5d400d809b0ebe 0x208c13e82910262) (w 0x8c0408a4905ce 0x20fc01680051086 0xc46208845107a 0x31942204175805e)) (q (w 0x1b141f683ef07ee 0x20404d875f1886 0x4c3e488410046 0x7d20cac83d107e) (w 0x4bc5d581310cee 0x19fc4ab808f0426 0x202c08581950036 0x8c28e808102ea))) (q (q (w 0x20fc00987c91076 0xc46208845107a 0x3dc4914175805e 0x211c1d58166832f) (w 0xdf43594167907e 0x10642088cf700a2 0x325c1f780c7070e 0xeac62c890d095e)) (q (w 0x1b8453889fb1252 0x1b1c62c405191ea 0x202c1fc825c818f 0x66e3af8849108a) (w 0xdc20cec5a91d45 0x22820d1cbbf0726 0x71629286970a76 0x7a643383cb0f21))))))) (q (q (q (q (q (q (w 0x21820f5ce211199 0x12fc438888d1a06 0x77c68541ed898a 0x7d626482e505ce) (w 0x2b02109c2e51446 0x34643cb42159416 0x8fe43688b110fa 0x34bc2fa844506e1)) (q (w 0x9766b18a9284b3 0x98630083cb0f25 0x97213ac6d508a5 0x22ec463425d953a) (w 0x1c5f542839342 0x38406e89228513 0xad614c8a4f1b82 0x6cc0fb826b0495))) (q (q (w 0x7fc37f8dc68617 0xe72196c54f119e 0x1ba455243318046 0x2f8c5de433d8c0a) (w 0x61c50c4341900e 0x30040db8d98868f 0x138c0ef8cdc86ab 0xe840f0851a86af)) (q (w 0xdb63d18b0283c3 0xbdc17d85df0789 0xe1624186b886fb 0x14c21c3c2ef15f9) (w 0x18467543899c6e 0xe4e35b8edc871f 0xe766868d091809 0xed628687f30bed)))) (q (q (q (w 0x275c37685af0a29 0xef61d683ab0c62 0x1a721e2c2911b81 0x305a123c081048e) (w 0x33dc3ec43c78d7e 0x23c21eec16b02de 0x94c14943e18686 0x325a1f1c44b18b2)) (q (w 0x1bb42378bab08fe 0x1f841bd83790322 0x29b21fbc88d10b2 0x1d041f7840d082a) (w 0xf8c1f983f507ee 0xeac27d8e8903c6 0x223442c87e110d6 0x23d437086c70a76))) (q (q (w 0x22ac7698a7113f6 0x103448643ef9166 0x2eb46ba43f388fe 0xe3e102838e87eb) (w 0x21aa1fbc0230c7d 0x8c30d88e913ca 0x11ea207c8030f2a 0x1b840958a93019a)) (q (w 0xb447640cd91ea 0x3dc36f44118066 0x1bb41bb8190884f 0x21c314863112ca) (w 0x315c3b884230106 0xfc42038a3918b2 0x223c44688590fc2 0x21e1028a768107))))) (q (q (q (q (w 0x105620a81070bb1 0x1dc45ce808b0565 0x160c2bf82711bca 0x33dc29c85410106) (w 0x81445283ef09f6 0x22cc207888f03c6 0x29c44fd892910d6 0x4476988f50c76)) (q (w 0x48c3db812b0236 0x20e43d8131106a 0x92c27a81a71039 0x267c35182530526) (w 0x212c193833f0676 0x1edc41a80830646 0x103c08d81230262 0x23d431d886b10f6))) (q (q (w 0x18ec71280111da6 0x44769886b11ea 0x1ac42818cfe8107 0x18ca159c26f09ca) (w 0x31640488095019a 0x2b453889290756 0x2b6538892918ae 0x350a1f7c08b0c39)) (q (w 0x16f4638440f8452 0x34f46238c348857 0x210c3be86b104d6 0xc7a216c1b50496) (w 0x6d41258d3d081e 0xfac27688e4881f 0x1d7c01883f909d2 0x6641348969074a)))) (q (q (q (w 0x8c0eb8d0b0452 0x94c47680811086 0x10b442481b50496 0x2644364442f840a) (w 0xb743af83f9163e 0x336c07b8b910132 0x210c14b842f17da 0x10b442481b511da)) (q (w 0x27bc3e542dd840a 0x201c20780d91a66 0x36610282dd12be 0x305c123c4ed048d) (w 0x23ec0988b2e85bb 0x2aa44cd440f907e 0x257c216c0f70046 0x21346a28da4885f))) (q (q (w 0x10ee41e81b508c6 0x208c21d8985081d 0x7ec07b8d3d01b2 0x81c3e5878301ba) (w 0x103e040895f085e 0x118c41f844311f5 0x213452e883d0f06 0x75c5028301058a)) (q (w 0x1f2c06e840f049e 0x210c21781fb040e 0x3dc06c8823036a 0x2132207cd3d12be) (w 0x20f42768d451c66 0x313c27484eb0f06 0x103c0028035005a 0x8c4af8d3d05d2)))))) (q (q (q (q (q (w 0x2ada207c0d9036a 0x22c0de442f8046 0x18ba0dec2710ebe 0x4a42b8830f043a) (w 0x186c55e87130c7a 0xbfc0de88490c7e 0x13a40f184ed085e 0x31cc01a8d3304a6)) (q (w 0x1d2c3e582a70026 0x20ec3e48023054a 0x9f441181b51082 0x26620dec0d9081e) (w 0x290c0ef824f0086 0xa3c06d8cbd060e 0x10e20780d9036a 0x10c3a588c10379))) (q (q (w 0x175c41e80d9036a 0x36e36286fa8087 0x1c4c49482470ae9 0x94c1fc863f14e2) (w 0x1da413488490ebe 0x6f60fd8c4f0496 0xa3c65e8303186a 0x6d442180230016)) (q (w 0x10c42680d9081e 0xc3c2ff858e843b 0x18f44ed8ccd0ae2 0x186c4978b0d0e26) (w 0x13b42568abd0c7e 0x34cc27484eb03c6 0x94c3e58013006a 0x220c12b88490a4e)))) (q (q (q (w 0x61c0c582a70602 0x213410e82a50e96 0x20ec3e480230086 0x208c28e81b5099e) (w 0x364041840f04fa 0x30d400581bc8087 0x213437b8ba5054a 0x8c021845908c6)) (q (w 0x20f420781b51086 0x10e3f8878301b2 0x92c63781df0ac5 0x25f206cc1b504ae) (w 0x76c6f28c35045a 0x311425b829101b2 0x10c20781b51086 0x6d461f40438fe2))) (q (q (w 0x10c25a8c010fe2 0x6d413b86f6837b 0x1fc402184b51592 0x9c436d875e843b) (w 0x3dc10e8cdd048f 0x241c6f2800b0e96 0x8c64c81bd049e 0x10c25a81b51086)) (q (w 0x387c63941bd8fe2 0xc7468581f517ca 0x210c0de81f7062e 0x10c25a891d036a) (w 0x1aa448141bd8fe2 0x80e1018c370306 0xd5c6d082471975 0x199410180f70046))))) (q (q (q (q (w 0x6f44af8d3d006a 0x6d402184b51592 0x2aa412742038fe2 0x210c01183011bca) (w 0x19944af80f7036a 0x10c25a81bd1a7a 0x1bea0dec2030fe2 0x6f42164203878e)) (q (w 0x80c3af421d8fe2 0x30d43b482691092 0x8745f6895f0572 0x92c50f808104a6) (w 0x13b41b981bd1336 0x8c25a891d1592 0x10c3f881b51086 0x80e66f8454837b))) (q (q (w 0x87601688c10139 0x117c22d83a90d71 0x2af455b8693161a 0x158c2568013107a) (w 0x1da412580d903c6 0x257c411827d0572 0x13b40ef821d1492 0x20ec3e488430046)) (q (w 0x6f402188471082 0xba442687f1036a 0xa44460895e81b3 0x32ec135800d043b) (w 0x2664018809d193a 0x6d40de884301b2 0xa443b4400d8fe2 0xe7206ccd3d04ae)))) (q (q (q (w 0x3449683030d0a 0x6f43f8884301b2 0x35ac30a884e801b 0x2f444b385970446) (w 0x31bc4c1895f095a 0x32ec0f187cb18e6 0x1fc40da88430496 0x21240de8043108e)) (q (w 0x8c2768e18848f 0x36a13bc75f1092 0x94c13b899906e6 0x3442487f10046) (w 0x260c10742778ebe 0x32ec12387cb0316 0x297c02182770496 0x343f881b5037a))) (q (q (w 0xdcc01180da801b 0x212413d81db1332 0x93c4cd82210ebe 0x36e3f881b5001a) (w 0x36c137821d1869 0x34127899b0442 0x83e3f881bd036a 0x363441e840b16b9)) (q (w 0x21343c1820f120e 0x9bc61a892d058a 0x93c11080db01b2 0x6d4421800d1336) (w 0x28040de80430fe2 0x2adc36a8202801b 0x213441e846311ea 0x3dc17483010f06)))))))) (q (q (q (q (q (w 0x30d4148895f1a7a 0x1fc4011826904da 0x368206cc00d037a 0x2d1c29140db9356) (w 0x3184424884f0a76 0x351426582231916 0x95c42380db0602 0x10c071808103c6)) (q (w 0x30fc256895f01ee 0x32ec0de87cb0536 0x2ed40da824f0496 0x36e3f8800d01b2) (w 0x21346c684631349 0x1e0c06d83031902 0xa6c4af80dd107a 0x32ec5da82e90f96))) (q (q (w 0x6f400680d904ae 0x8c3f881b50086 0x10e2cd834a801b 0x315a06cc5ab0c3d) (w 0x2c244d040db8d8a 0x18a40e440dd865e 0x26cc357873d012a 0x3a22071c61b0c7e)) (q (w 0x310404141bd895e 0x83e045875a8407 0x104c3c4846310f9 0x36da10ec45508ae) (w 0x169c0414221899a 0x95e3638c12848f 0x145a13bc4b71a75 0x102c13a427b896e)))) (q (q (q (w 0x35744a184f484eb 0x2fb46188cf0851f 0x24a416e42a59486 0x3dc0b0865b136e) (w 0xa3445683f9054a 0x6d400288931226 0x2643b982530102 0x323443e40998046)) (q (w 0x2132152c023114e 0x8c19382dd9d36 0xc1e129824a85ff 0xbfe51e82ff0645) (w 0x21340d983070b59 0x1c17f8b870046 0xc3e68383078646 0x22b40288769191d))) (q (q (w 0x224442d81bd0bfa 0x270c2c788930fca 0xeac290827d1272 0x8c53889fb095e) (w 0x1af414b82dc80a3 0x8c1878327060e 0x1c5c046838e85bb 0x22d402888a713e2)) (q (w 0x320a028c87d1126 0x85c20c8c29012a 0xeac67b85930a42 0x69c69c88a7095e) (w 0x1441a181fd0f72 0x24e453889c313f6 0xc24449885b10fa 0x2ec402384bb046e))))) (q (q (q (q (w 0x20c13e829d0646 0x8c16e82ff113e 0x8c55a4047864a 0x24d46298cf080a3) (w 0x21b2046c2051762 0x64c0da881f051e 0x11c67882290496 0xc9413e8bb10646)) (q (w 0x69e0468081040a 0x297c2088bed170d 0x2341918325013a 0x6ac0ed8c451892) (w 0x69c0238bd304da 0x26414e41fd840a 0x6ac0ed8c4503fa 0xc9404681a717a6))) (q (q (w 0x111a023c205008e 0x3c45d88a7701c2 0xabc741839c811b 0x11f40ce80b08133) (w 0x78c1f183f10956 0x14ec74484fb095a 0x8c53889fb1252 0x8c091896c8163)) (q (w 0x1b2078c7a5107e 0x12405380e90c8e 0x1824158840d0436 0x2cac4cf8147028a) (w 0x19443528339090a 0x24bc4c0863f0e7a 0x23d431d89bf17b6 0x8c0918a93020e)))) (q (q (w 0x1ae41ba80f88093 0x38c69084870d96 0x24e44a48157012a 0x8c08e811f0672) (w 0x3dc4918ce680db 0x46c4e6806d1366 0x1f4442988710b12 0xf2c3bb406d8046)) (q (w 0x8c053c8f50c76 0x26cc0cb82aa81c7 0x3a601188f50c76 0x2b6056838b0d71) (w 0x48c02483a708f1 0x219c43b88a9090a 0x8c49789810f66 0x1f3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34458333921665899053891631),(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,127005874454574),(7,1026921332435419304),(8,253),(10,29233222134318968871025431756740292259702395551754),(12,1491030),(13,1425454),(15,9298280512273448853643),(16,108208011494538635434139738),(17,129),(20,126455515504777),(21,465521976776258930930501771351),(29,75264598415575463050444968),(30,1121528812863652049),(33,76171514199764861837590708),(34,53198934889708114599313542),(35,9150643509288452178040),(36,4612095893827335233565),(40,213009),(41,8670987639222433071242),(43,584376614251204040031361687691),(44,157236203282479),(45,1425498),(47,108208011530569639193878618),(48,1058470169796796589),(49,76171255940845871221317679),(50,1094477526070567053),(54,4929011808761865620410333403521051),(55,14832722058),(57,6494033124651959435403),(63,1288165845353332856),(65,1982578),(66,8412526041763293757582),(67,1103511113872875695),(68,206724829970522),(70,66498890031613984250347667),(71,70370489188366),(73,1035930176460611601),(76,616567590700032066022876512424),(79,11678122127),(80,1491095),(83,702631916452675610),(84,1085495065290580110),(85,1121530462130905259),(86,67793224198409371842178457846805970978),(88,73450213255673232329891931),(92,9298280541962477576307),(94,131949113770067),(98,5838684185),(99,1932103070121590798),(101,623997044361407791259610415304),(102,70374851690515),(105,8117414157133615882380),(106,9039999100032365584554),(108,4612231017211802509372),(109,576519582283071558),(110,7708108006276379245455877534654523),(111,1044962120432017454),(113,85767745667098),(115,1094484673970004151),(116,73449143326518500108460046),(118,8117409665079062012051),(120,1278016),(121,8966158060200966676649),(124,1135035759427665985),(125,157233317101590),(126,6752084824719308038170),(129,1292591923034980366),(135,1080966727188471920),(136,4611978784841981575194),(138,1089999758523105306),(144,481935193746563098),(146,128104446410767),(147,8634112156672665083962),(148,14351864159359312551942),(150,3800470670433107263510),(153,9187564020133751349421),(154,111230030877608350770192455),(158,12483526811),(159,1523798),(165,56826155070416369027793036),(172,1094503917570801798),(177,1121498024323154006),(179,128658296012814),(184,91819019944070),(185,94018043199622),(186,1094503911664967744),(187,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,194621209362531),(202,8486290482465325187094),(204,129206173704365),(205,72544035498885959733739567),(207,157242377863215),(208,16644489273),(209,8966176092744169758924),(210,8485898634658362605582),(212,792729753027223687),(216,13208413754460270772311),(221,833264349032538255),(222,109412398879118454434881627),(223,69519950035413760782499974),(226,7342856267819662037427588050796586),(227,136351924822074),(228,64475265903538122851603215420137898018),(229,7870367246532081557997141132328977),(233,623988277582909994478114914452),(236,12765664862997775466522),(240,136355549880457),(242,8412557572458780344335),(243,1121528812326690992),(244,157245867114522),(245,579418808948415062281202778248),(246,24832262245),(247,108208011476459914353393751),(248,10994520702001000833034),(249,262473513392659557448776220682),(250,8597025012095827361942),(257,1058472919313989746),(261,837765199746654346),(262,1053937981860438154),(263,100065222246415),(265,9150634502089734406294),(266,8855220860889174908984),(270,12618689902352678830102),(271,68457777383735339923533166142359355421),(272,134702188298408),(284,3288653839),(285,4362534960),(286,8486313016408595423303),(287,1540367428243882072),(291,124258908258418),(298,96218407903247),(299,1932100870829899790),(300,75264044959200709849841813),(302,837739903462031386),(303,1441254145809662008),(304,1288161447306461271),(305,1094503917570834570),(314,1932160244524965910),(315,76171292834334579537354922),(317,73451099037218123720229032),(319,128104447082518),(321,4612095881731566403606),(322,6040264759),(323,757657087291571744494617780242),(324,8929061901823173116039),(325,282270278373146871828672757766),(329,11812552719),(335,837769598330101906),(336,1089973376620331187),(337,11812519951),(338,1117021358502051854),(342,71032878224387470448255144),(345,1085496718316134569),(346,133605830910135),(349,180238),(355,12618090917005437362198),(359,157242646298646),(360,455617247536043656621511368752),(365,1121499123834839191),(369,1085496718450770129),(376,129758144512209),(389,8892172917275381571719),(394,1072111387911986405949902807054),(404,326704473113870211356068050504857587933226),(406,40047760313751450884016660335352455323),(408,1135039057962139695),(409,702630265642000443),(410,960679253106959632739512737826),(414,19084694388333093486258842992169239596609037684083387621867554),(416,76170997447705630625464474),(418,8412557572458780344342),(419,131953543487632),(420,70126184012814280738013318),(422,9298001285247925452954),(424,127558852821201),(425,96718788444595699669467183),(426,9150666051479267565703),(433,136347495391254),(436,1135044011537080521),(438,9297996768450802360376),(439,136905573728417),(446,284383374490720373382679385148133515967118628992000034),(450,1010196854678500961020067512386),(451,11437526309087952166962),(452,9298240006267967348906),(454,309521584070549423609117614102),(455,9298240006267967332527),(457,9187573055923462889681),(459,71032915320553545561235631),(460,819734305609277466),(463,7674696810111240904840),(472,4722929496052166516823),(473,100957481266341228285886534),(474,1121528812863619241),(476,9187568552324171129008),(478,11693407051768969978620065752717767249644155453446),(479,183624683593798),(482,1094498966547374226),(484,38384054826334963537661677286694789168),(485,157236001456153),(486,129661279064764051601571852),(488,12483526712),(489,129207784546474),(490,238047421874214),(491,1504330933837889550),(494,199027308847139),(495,129207784546445),(496,9335146978823103660189),(503,4612095881731566403601),(505,4722929491653046231125),(506,3568293472953451970434335979400704360628559878),(507,413),(511,828762948562706598),(514,1540297598853333017),(520,1058448728514551943),(522,104584702257691367991099411),(525,12470512453668838203410),(526,6789226048229694988314),(531,1269911),(532,8966176092744169513135),(533,9187582064222027784337),(535,66527433523256),(537,9150666051479267565734),(538,86446866914426674370256918),(539,1135041812513841332),(542,1058442131310518414),(549,563012083009585200),(567,14942313105852063088706),(576,1896063275637334054),(583,125359158263965),(587,4722884453457749278807),(588,1072112597870823700802581233689),(589,1932092074401251350),(596,1425430),(600,194620672491619),(601,194621209395299),(602,16242262243),(604,15705358563),(605,16242229475),(606,136355079839911),(608,113648325319814056638283832),(613,130304208887976),(622,128106460790951),(623,70374583099418),(624,428),(632,66498779342142890883367052),(634,157236001693710),(636,111829881547431942942285874),(637,576520133112717354),(638,68915671624570731549229206),(645,75264524660117217234837677),(647,166037463359530),(651,1080992019110232232),(652,623996742093032377854448730280),(653,1117024664621220008),(663,1058470170803470504),(666,1121529912375042229),(670,153825742750172195952898288657786420150278),(671,8966176069101917806726),(674,2535581007851665260734022372622370),(676,911200040096166663786538336303),(682,1058458625931321514),(685,1121523865061081256),(686,416),(687,1135039063399416012),(690,9298240006267967471788),(692,8966176069101918019757),(693,385050),(694,737306),(707,287),(712,810742502202146831),(714,827020117756802264392209924176),(716,1121529912039489715),(721,32040297801453765893636102),(728,8633913992795529773222),(729,2535600817311215543840439949131810),(730,614091710584585833374241325254),(738,576524531696025650),(742,157241839927318),(743,103373709506519208892252182),(745,1135041812513849524),(746,1135043461982617780),(754,129204428840975),(758,9187523493234663153830),(759,1135039059170918456),(769,6457139636504540332166),(771,623995228611116732043099324430),(781,3539072),(784,11806956639300933394492),(786,851283145185796182),(788,14351864145614343323654),(789,7505105618763322774429788908437531),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3449143),(796,460551477715470514726063579153),(797,3514655),(798,3547451),(799,3383424),(800,136349106503695),(802,32342123342433154566053902),(804,10220333918252827754502),(806,3514649),(811,8965964399369407094918),(812,4464621029226292117529),(814,4722884447410435317786),(815,9187564044322335940742),(816,292766964349321230),(817,14794739135668052885538),(819,247606446115881703097323814922),(820,432),(821,6936818038314068230282),(824,1094477526137757862),(825,1040432681273663534),(826,8560329705972183711912),(833,3547439),(835,14757656497436332810258),(838,175926223011896),(842,3547447),(845,1094503917638443217),(848,563016481593065532),(851,213014),(852,103916131229862),(853,1094477526070108243),(855,3547457),(859,1121529914053157077),(860,15052993570294320398402),(866,2744448),(867,3514703),(871,133605830910133),(872,4722848424660730306640),(873,9150670557827942711496),(874,3514711),(877,8590114833),(880,3514715),(883,1053941280395296874),(889,62126769504303),(890,13423141001),(891,1121515066753458342),(892,1121523313090617513),(896,2974017),(897,1085495068847669424),(898,8670811983989665439800),(899,1490958),(902,183632065593358),(910,1053908840372183095),(911,104581012674739473236803610),(913,108207346902780901425987648),(914,15053052125886106181698),(915,1171478),(921,1121529911972421813),(924,14027415695),(925,72540272106373802984562775),(927,601692661014597148005957599258),(928,4722776358269995270214),(932,76171477315281164759933111),(933,8929061901822569136274),(934,4722875425365692727313),(939,130304678666394),(948,8892357563211104788655),(957,6899789433930282745880),(974,134156727894228),(975,134702725243034),(977,1135009371148263485),(984,180241),(993,819754099772031030),(997,80273610948672),(999,98967590600790),(1001,80273610948698),(1003,8892389116449197031599),(1005,1288079527045980185),(1007,1360219038525284394),(1009,1558304301049856059),(1013,1135006073687965820),(1015,8929061901823307538601),(1020,1288079527045980215),(1021,136351656386614),(1031,9298240006267967512748),(1042,1237039),(1043,4612231017210325729309),(1093,385046),(1099,74962366992199749779972264),(1115,131951059410991),(1116,1094477525197996179),(1117,2629919),(1118,21542158358),(1119,396364600662237198),(1121,12618707921701272477778),(1122,111225787599529898595065903),(1123,157236270161942),(1124,4722659247634971279374),(1127,1094503917638443206),(1129,53199119357155448965939336),(1131,576527280542253112),(1132,8486150848331855028246),(1133,3481959),(1134,100617260703894),(1136,1540294300385411094),(1137,74962256293719262832951494),(1139,576522881690370096),(1140,3547423),(1141,70374851567630),(1142,1058448728514674830),(1144,1094478076094898346),(1146,3506304),(1147,2351232),(1148,842268248410013742),(1150,1058458625931436205),(1152,563008783400837149),(1155,8633913992245169733770),(1157,851278747542053002),(1159,1062978716488294539),(1160,132506923163821),(1162,7674638254518985408648),(1164,11677990934),(1165,8486150862627385032720),(1166,1044962122311065775),(1169,1094477526070411414),(1170,9298240006267967332525),(1172,3481935),(1173,70374113460238),(1175,3408000),(1177,3416379),(1178,1058448728514699406),(1179,15385161086953331720252),(1180,3440768),(1182,1040432131049119914),(1184,1121523314097250473),(1188,3449175),(1189,8523413677836462317741),(1191,1094503917571096746),(1192,129204697268392),(1196,129207784259722),(1197,1121523865866567864),(1198,10402922510),(1199,1040432131183337622),(1200,842269349196734606),(1201,9187573042176412975271),(1202,14315123807345938333762),(1207,1121499123901980838),(1209,824241204979908742),(1210,8966176068551893704873),(1211,1062978718233223343),(1214,1094504467595583658),(1215,3383631),(1216,3416411),(1217,1094477526070321287),(1220,842273747243294867),(1221,157246269816858),(1223,13651680614313187868722),(1225,1121528812326477993),(1227,1121499123834757255),(1229,1040432130981970062),(1231,70373106745392),(1232,1441220604597854264),(1235,13208413754460270542886),(1241,8590114830),(1242,16711983288),(1244,9298280542513307295960),(1245,129206173802669),(1246,1135039063399211180),(1248,576496490189807633),(1249,3449203),(1250,6494024117452704669832),(1251,76171219020309195453202601),(1252,102816753819802),(1253,508942495779045393),(1255,16624574905800796888285198),(1256,8633918497494601515146),(1257,16643465271),(1258,1135009370343473276),(1259,247615514018863101733507317766),(1260,1085496717980688557),(1261,3416435),(1262,56524108186546137139044491),(1264,2028466291749516060052333485178886),(1265,1058470169796780170),(1266,157236001628185),(1268,824254950418817166),(1269,563012080190840849),(1270,1053968765232480270),(1271,129207784136843),(1272,129207784038539),(1273,824254950418858126),(1274,127558852821209),(1275,1062978718702846090),(1276,9298240006267967234218),(1277,3481963),(1279,103915594293390),(1282,1026919682631098536),(1283,3416427),(1284,6494033124652630548619),(1286,1080965627274182828),(1288,128658296143919),(1289,66497856892333821558685842),(1290,3449191),(1291,1116994966531817529),(1296,136904500256972),(1297,16644513965),(1298,1062942976655319104),(1300,113643749955257344492765209),(1301,594281947880132255115270078511),(1302,8966176092740612628618),(1303,6899911046515867697290),(1304,9187577558973267247304),(1306,1058470169729523858),(1307,8486326530506415587462),(1308,132506453704913),(1309,9298280542513307254996),(1310,1094477526070542490),(1313,100617193595030),(1315,14564253830),(1316,1094477526070509718),(1317,133605831188693),(1318,136905573990569),(1320,102264984453263),(1321,563016481593032760),(1322,1094498966748487823),(1323,134702725259445),(1324,8633923006042299809964),(1325,127007620407462),(1327,9866182799),(1328,954862087049445519),(1329,1121530463808970968),(1330,1441220604597829661),(1331,13356005721448725102666),(1332,1121528813870252208),(1333,41875144522280451713125036405782872207),(1336,3473536),(1338,138554169589835),(1339,134702725243050),(1341,62871522110316105037914252),(1342,282270278373169389826809610246),(1343,101167352135815),(1344,6937292216377845716658947809886233),(1345,1099011914909311159),(1346,1094503917638443208),(1347,837739903462014998),(1348,12618090910408166268950),(1350,102265051414550),(1351,116010826260627),(1353,8590147606),(1354,73450729886136926427529384),(1355,9187577559523492823249),(1356,1067482319471329453),(1358,576493741612089370),(1360,576509136654090295),(1361,70374851567638),(1362,4192710258614144095408718211193115768867061794),(1363,1121496924475957398),(1366,576517383058546710),(1367,576529479565672540),(1369,157236001693722),(1370,8590147601),(1371,576527279736946744),(1374,576493191252230170),(1375,576491542320398358),(1376,70373106712624),(1377,1040455771018903687),(1378,563012083009781840),(1379,13208413754460270772294),(1381,8965964399368870273158),(1382,109413756493959),(1383,1121523865061089449),(1386,1121523865060974759),(1387,1121523315976634537),(1389,3984978658962830868494),(1390,96218610016391),(1391,136905506963637),(1392,112163810771143),(1394,1414180314800414762),(1396,576517382991380494),(1398,12483428416),(1399,1080992019110232231),(1401,1121528813870399688),(1402,1121529911972389045),(1403,544757696995555425099690688652),(1404,1035927976699158551),(1405,1441220604597854256),(1406,1396163716999209010),(1407,129758144512204),(1408,75264598447103409489789108),(1409,70373106745400),(1417,606657117106733183117074604186),(1418,9150404794861318774800),(1420,38689795678274731679236166),(1423,19193315345),(1425,424),(1427,133605831123122),(1429,1558314196654506013),(1433,123623216985055448723996682),(1435,12483526683),(1436,2028456387322249135360833805762570),(1437,12483526678),(1439,70374113493006),(1441,12507189738243388162054),(1444,6937292216377845716658947809886230),(1446,76171292834334579537576138),(1449,792729753094414482),(1452,1441220608355999797),(1453,2028466291749552949036331521163270),(1457,66498742345067554189582476),(1458,247615514129584100224161562647),(1460,8929070911221921120426),(1461,113652604392412726822567977),(1464,623996742166823858302160109778),(1467,12619077197077225750535),(1468,1094503917571096749),(1469,222108463186019),(1472,127008761258150),(1473,2028448957264014187361744988528646),(1477,66524816007216),(1481,76171182131347189529133243),(1482,576524531696156754),(1483,56220991170807508924579895),(1484,842273746773524627),(1486,842273747780214938),(1492,117269494144196338226946082),(1493,14942272563556993163270),(1496,102816485294234),(1497,133605831155925),(1498,1040428282691068039),(1500,1490967),(1504,1085463729074946190),(1505,14564352146),(1507,9187564045425740382425),(1508,1085463728604979342),(1511,8597119583838905966732),(1513,1040428282691272873),(1516,544755278406032920444406988938),(1519,824229104915439633),(1523,8966135548799832473746),(1526,1040432681274695830),(1527,788210208669253766),(1529,8523413684433464967302),(1534,8412544060560386654376),(1536,127008760782983),(1545,1504258906229702670),(1546,69520614073150672412409991),(1548,8590319638),(1550,544750442702745451429784289418),(1551,1121530463943147702),(1553,1085496717980573866),(1556,163425616307353245215308726278),(1557,8412526042313250930856),(1559,846779546095444141),(1561,1612345298024849446),(1562,98967590600768),(1565,9298244509318241452204),(1566,102816283992218),(1567,127008760971398),(1569,15435620416),(1570,1094503917638443174),(1572,101716571013289),(1574,14832787602),(1575,6862977020473640075402),(1577,842269349196808334),(1580,1504261105521393678),(1581,9187577545776107536564),(1585,435806883542358030672054009992),(1586,247615514129579596624601300998),(1588,1058470169796796554),(1589,13208386729564038815782),(1590,623994626140594960057253593254),(1591,1040455770549117063),(1592,125358554357905),(1593,96768768532615),(1598,623996742166819330510323900585),(1599,68915671633582329186009230),(1600,1053944579802652841),(1603,134705611301043),(1605,1121528814205984944),(1606,576519582283071502),(1615,9187573052624927580329),(1617,116562394153159),(1619,56221839824645732097507474),(1620,72846451650961772264423600),(1623,1117024664621293736),(1625,70428415436174596618125454),(1626,131955691233424),(1629,96768768655499),(1631,1121528813870317752),(1632,128104850071694),(1633,9298280541963685331113),(1636,1612345848116207654),(1639,14027415690),(1641,1925349),(1644,1135033558256771143),(1645,101167351849095),(1648,9298276032309361516649),(1650,134702255218834),(1651,12214550551),(1652,1094475876803190950),(1654,9150639029324163661929),(1657,1134973634403524694),(1658,1135040155125456982),(1659,1630361895557619754),(1661,138554573168781),(1668,124806650757288),(1669,8412557571359201657000),(1670,1026919682631073959),(1673,9150404784419448447030),(1674,9150675031733708955702),(1681,68915671624569631903293594),(1684,1094477526137757831),(1685,68915671629080378624761991),(1687,136903225057464),(1697,8375664084311025746090),(1701,98967590600728),(1702,70374851567633),(1704,828762948898177171),(1711,544755279439118145865691332752),(1713,12482723863),(1714,100953939833753197487767566),(1720,1396163716999208998),(1721,3367548648892260790728930442054176270729756678),(1725,11806492703664571342873),(1727,19193520150),(1729,4722659247634904170513),(1730,16711983320),(1734,1099011913835569335),(1737,1288108664036909082),(1739,6863017558368784269427),(1741,842259452384034902),(1743,10470252679),(1746,127008760971407),(1748,824255500577259655),(1750,97315168198715),(1752,68723839295544),(1753,10134487054),(1756,118761215754333),(1757,12483518599),(1758,11437801044057981911095),(1760,133605830836370),(1764,127008761127081),(1768,74960116241692341310070841),(1769,1035930174715650106),(1773,8707921672960839467182),(1776,1121528813870252141),(1777,614091710584585833374241366214),(1778,1026919682966642856),(1780,1094500065857601704),(1782,1288168044376326158),(1783,5111773884190569820362239156502682),(1785,98967590600794),(1786,1080990361923018823),(1790,1288108664103845904),(1796,138550948364315),(1797,166029477404710),(1798,9298212957725321977899),(1799,833234658661392472),(1808,1053939631262097546),(1809,1288168040215273498),(1812,1288168044376326231),(1814,12618608837559453409302),(1816,22951780374),(1818,183623811121199),(1820,1040456870329155752),(1823,842273747645841542),(1827,1414224295265525786),(1830,238047489024038),(1832,73450729886136376067539078),(1839,133605830647955),(1841,1116993324513018006),(1843,4868293340527363209823885051658376),(1846,16711983286),(1848,72846414644858892733243558),(1849,1425423),(1851,79173427617814),(1852,15369420823),(1853,1558296054712647739),(1855,576510784042360857),(1860,13356005721448725102683),(1866,1288079525166833686),(1870,10552654602935479500891),(1876,6899875013319594303622),(1877,73450877460084016599351430),(1878,8633859946850014077069),(1879,8965964399369407144070),(1880,1022419930287661190),(1883,8412557569709195894923),(1884,157233854144537),(1887,102264245534735),(1902,132506386596049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049199 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24040918e2310dd 0x47601188f50c76 0x1b424485410c11 0x217c43f83390ada) (w 0x18fc39e8011023a 0x2b45a4406d8046 0x23d431d89391292 0xcdc0f840ad8046)) (q (w 0x120c2a081c909f6 0x18cc3148677015a 0x55c04b80951756 0x2cdc095812f01d2) (w 0x38c1f9811b0262 0x1eb43d487ab0f76 0x3e4036879b0f4e 0x3c431f873d0d4a))) (q (q (w 0x33a2036c0230022 0x266c1278de50602 0x25c00d86f9036a 0xf0c23c40ad8102) (w 0x1243288981028e 0x48c19c863f125e 0x4b2024c023090a 0xb8433880f70326)) (q (w 0x272454a40e38532 0xa64102834d030e 0x29c3d440e9947a 0xa6409f40a78046) (w 0x121419c80490e7e 0x3c4053856d0046 0x20441428b02814f 0x6407883390092)))) (q (q (q (w 0x314c1a040498046 0x46c59b80810036 0x42c54989b31832 0x1b400880490f42) (w 0x137a024c0230032 0x1eec43f88210246 0x8c00c80110092 0x46c0748b368093)) (q (w 0x3e6024806d0022 0xc9c4ff80810c0d 0x4410288f11a86 0xad414c80f900da) (w 0x181a08ec2e90092 0x394404b8657064e 0x38c174811d0036 0xa6415a8d9f095a))) (q (q (w 0x3364450806d01d2 0x12407c80a710de 0x3f458140e38022 0x29c07187a31072) (w 0x3e4024801101e2 0xa4456140498046 0x5646d28cc11bd2 0x6c0da891d1296)) (q (w 0x334c15a8b370ad6 0x29e0368049096e 0xd541b5857915fd 0x2f9c6228599083e) (w 0x1c63781b71b82 0x15e412640e3896e 0x81c4f888e315fe 0x1e740c1836706d6))))) (q (q (q (q (w 0x334c44b82bf052a 0x56426e81ab096e 0x8840fd89f881d3 0x12dc0748c1f09fe) (w 0x27e2078c1590356 0x1e7415f87d70996 0x2a141b2836715fe 0x5640d584b701e2)) (q (w 0x1c0c1b2856481e3 0x12dc6698011150a 0x334c6f1856481f3 0xb8c65440fd896e) (w 0xec07c84dd01fa 0x2c1318a2d048a 0x6ac0788b271b82 0x15ac00d80e302b2))) (q (q (w 0x12dc6698011166e 0x27642818de881c7 0x67a078c4b70d9e 0x334c214801b11ee) (w 0x12405380e30046 0x130c557404980da 0x1b02053c023098a 0x8c62c853b126e)) (q (w 0x2c042158a3081c7 0x3e620184071b0a 0x21208ecb370ad5 0x1d4a08fc26d04d2) (w 0x2bb43b687651202 0x2a461785950116 0x25c2c8801b13fe 0x159c1f883d70102)))) (q (q (q (w 0x8c00888f50d8e 0x27fc1128154825b 0x28420a2cc2b049a 0x51e1f884bb05e2) (w 0x83a01ec4a30079 0x19c66741579ae2 0x8c240893882b3 0x6c04b892a8307)) (q (w 0xdcc018824f032f 0xf5a0cec02309d2 0xfc404087390a5e 0x1a94209825e833f) (w 0x8c041863f172a 0x6ae2518c5a834f 0x20fa0e4c02306a5 0x25fc1f581c9144a))) (q (q (w 0x152438c87130d5e 0x2b451581c98022 0x6c16684cf0b12 0xc9c11480ab127a) (w 0x17c42768d8507e2 0x8c47340ab8946 0x20cc056864483e3 0x6c0f888a310f2)) (q (w 0x36ec039860304a6 0x34c0a88a510282 0x129c24f83f10156 0xff4008855f1b0a) (w 0x13b420384031462 0x12403b84a30be2 0x363421c815483fb 0x12403b81fd067e)))))) (q (q (q (q (q (w 0x16f45268de90356 0x128c6c284a7093e 0x128c6c28c7105d2 0x28c413b80448357) (w 0x1403485bd149a 0x333c39c805d06e2 0x100c1fe81ab01f2 0x36142538011080e)) (q (w 0x8040a040f98946 0x6ae069823502a2 0x6ac112807513ed 0xc1428580490ad2) (w 0x127c65a857d0a9e 0x37a42f880f9094e 0x6ae2518d85149a 0x6ac3ce8a3904f5))) (q (q (w 0x36142f88a4d0736 0x19c0a841ab8946 0x127c0cc822b199e 0x1d40a84199894e) (w 0x14ca033cccf00ce 0x19c5b182250466 0x19e253849f0092 0x243c00d8097167d)) (q (w 0x26ec11883a5199e 0x8c1f880670452 0x1d619f804880cf 0x19a06ac1ff01aa) (w 0x2c07a40678b7a 0x2d8c1ed8d5f00fa 0x78c194819a83fb 0x1f447688b90036)))) (q (q (q (w 0x4dc1c1870306e2 0x75c003800b14be 0x640e88c450092 0x14cc76e89bc80fb) (w 0x2f6418c831b1b82 0x129c24f8011199e 0x4e43818dee8337 0x66a100c0110412)) (q (w 0xc9c567807d01ea 0x127c0fe834b0402 0x75c25380490022 0x17ac07c80671bd2) (w 0x128c6c281ab0b7a 0x236412b868080fb 0x78c00d87df012e 0xfec1ec853312ee))) (q (q (w 0xd2c1008ccf00fa 0x645dc81fd064e 0x75c5678049188a 0x17ac0338de903a2) (w 0xfc400881ab0b7a 0x128c6c284a7093e 0x29840a6406781f2 0x7f4106831b049e)) (q (w 0x305203ec49f094e 0x4dc755414d833a 0x312404f814d02fe 0x7740e883f100fa) (w 0x2840eb81df0092 0x2bda03ec3db06ca 0xf6c03e800b0272 0x1f602484a7093e))))) (q (q (q (q (w 0x23d436381e507ad 0x16f403e840914b6 0x75c5268acf1876 0xfc46f481df03a2) (w 0x19c07c84a31b0a 0x2d8a03ec0230022 0x19425c8393196a 0x127c0248305056a)) (q (w 0x61403380f9094e 0x972032c07d00ea 0x74c509811b064e 0x167413e829b0872) (w 0x16f435b84b9164e 0x3e4253849f196a 0x124032801100ce 0x1f60118185060a))) (q (q (w 0x1e44418863b0fb5 0x53601186d111ea 0x211c0cdc1011395 0x6763c8876d1146) (w 0x40e58f808b0205 0x1d7c19780ad01c5 0x1d743ba876f0ed6 0x4c43a640e38022)) (q (w 0x1e643c98783065e 0x40a0d5c0230f02 0x4407181ab0202 0x2ac5b140e3827e) (w 0x145c20483d907b6 0x128c24f85f10736 0x2ae01e8185094e 0x21fc3b2863910f1)))) (q (q (q (w 0x5340714103907e 0x67405585a90206 0x124182807d007a 0x128c6c283f1030a) (w 0x4403380f905d2 0x7f2033c065027e 0x2934024834b0b7a 0x3e403280671bd2)) (q (w 0x3614253849f0022 0x25c06340658946 0x67400d88f50206 0xfc400882f11296) (w 0x17ba033c023027e 0x15544dd81fb16c6 0xf6c71c8067096a 0xc1420483d9079e))) (q (q (w 0x174c0ef803d1462 0x3614253849f1476 0x441b482e90946 0x3bc0a0406780ca) (w 0x5140fc822502a2 0x25c00d8cb313fe 0x127c1f8819f07ae 0x1b1c2be8185094e)) (q (w 0x12ec1dc88f5025a 0x17c45318a970afa 0x32d403284a31b0a 0x1f6011818500ce) (w 0x67c1eb80a91ce5 0x6141f888f50d8e 0x2a601180650976 0x12ec054854f05e1))))))) (q (q (q (q (q (q (w 0x6640d340a980ca 0x12b425a854f0b02 0x17ac05483510086 0xba4008807d0b52) (w 0x19c65a813f00ca 0x3e00783048087 0x1f60bf8cbb0951 0x14c01c836d0329)) (q (w 0x1400884bb06fe 0x12b40d340a98046 0x1466780a91b92 0x357c09e80e500fa) (w 0x11140508bb90542 0x2b3c66185a9086e 0x7440eb81dd149a 0x10c1a5800f03be))) (q (q (w 0x4fc033836b196a 0x128c6c284a7093e 0x44032836905d2 0x32d463689188087) (w 0x75c5678a3b1772 0x128c0c281df03a2 0x8c021801100ca 0xd4419684b480cf)) (q (w 0x30f45cc8a370cbe 0x1c14b89890702 0x1f61fd801106d2 0x2bcc645854f0969) (w 0x12ec4ec8a108153 0xcfc5b140a98152 0x10241ed85ef0157 0xda4253849f196a)))) (q (q (q (w 0x111460e40c78022 0xc8c18f85f1003e 0x379411582290afa 0x31c03e80a9007a) (w 0x129c24f83f10036 0x441b484a31b0a 0x92c4ee809c80fb 0x7dc185826b1782)) (q (w 0x266c25a8da4813b 0x32c1e788fd036a 0x7dc04e8cb50812 0x1f400883690946) (w 0x10c0338305001e 0x19417484a31b0a 0x37cc1d886e68087 0x8c00889510fd6))) (q (q (w 0x333c39c807280cf 0x30f4130886880e7 0x13b40dd8a090392 0x3694600801b0146) (w 0x1b1c0cf893d06a2 0xba425383f10c76 0x442af8185060a 0x8a4193840707fa)) (q (w 0x17ba03ec0810446 0x1bd4013874b067e 0x11405b89ff000e 0x8bc11484e100fa) (w 0xc1417484a70022 0x1f620384b5030a 0x47204ecda90c05 0x2dc4698225063e))))) (q (q (q (q (w 0x27400d86f505b2 0xc746dd40a3894e 0x8d4022802705ce 0x127c03b88d302a2) (w 0x28c2f78185094e 0x157c17484a7013a 0x11620383fd0022 0xf4204ec0110bdd)) (q (w 0x28c204ec09d03ee 0xc7422281811586 0x34c0a8815514a2 0x15c11a809d16c6) (w 0x129c24f8045015e 0xc1417484a31b0a 0xff42af84b5030a 0xda4021807d080e))) (q (q (w 0x262a022c0650022 0x8c47a88e70c76 0x46c22285f109da 0xfc45b1815102aa) (w 0x17bc25384a3093e 0x11412980b504d2 0x1941b482e900fa 0x11602184070022)) (q (w 0x9a411481990bdd 0x17ba02bc4070022 0x15bc05e407d85d2 0x18fc4ed87130b26) (w 0xc7c29c827d0aba 0x17c40ff84ed046a 0x55450484450282 0x1f403b80d302a2)))) (q (q (q (w 0x20c24f83f10022 0x31c425689bb080e 0x19402b80730a5e 0x61402284a705d2) (w 0x8c02184a31b0a 0x1f40fd893c80fb 0x15c039852f0976 0x129c0c28305008a)) (q (w 0x116021806505d2 0xdcc1c08bb5032d 0x15e01184bb09d2 0x23d436382a307ad) (w 0x75c02b856515ae 0x11400781df03a2 0xda4021840707fa 0x36141f8801100ca))) (q (q (w 0x982007c0230946 0x1c4c00d8a590a92 0x4447a863b0c7e 0x1cec45740438046) (w 0x2062022c0231146 0xb5440888210762 0x94c6378c3f0326 0x18dc02180450aea)) (q (w 0x12d431f89390e26 0x445dc80190106 0xe40bb40438046 0x1c405780b301c2) (w 0x5540a784db09b2 0x127c024859f0b42 0xc845464039894e 0x111c21080e1029e)))))) (q (q (q (q (q (w 0x101c518803918e2 0xae46c284a7093e 0x2ee405082c10586 0xb142f8839b0602) (w 0xe601184a3001e 0x6c26d8727049d 0x1240218331101e 0x102451883db02aa)) (q (w 0x127c1f88011068e 0xae40c582e9094e 0xc045dc82c10586 0xb142f8839b09da) (w 0x10e01c84a3001e 0x51c00381bf0035 0x357c22380490842 0x298c54b803d0afa))) (q (q (w 0x17c401c804307f6 0xb1416182c10602 0x127c00781870316 0x6a007c4a70946) (w 0x127c0408097028a 0x4b44d98039894e 0x172c2de84450772 0x17d46c28bb9007a)) (q (w 0x14342bb8cbf080e 0x3c25185f70afa 0x25740a740438046 0x8c253849f0072) (w 0x36145fe813304b2 0x17dc286857d07f6 0xe602184a3001e 0x62c16582c91abd)))) (q (q (q (w 0x17d4253849f0072 0xfec20384a3001e 0x1241dc812c8073 0x15dc65f84070072) (w 0x172c2fb857d0a1a 0x128c00785f5007a 0xd2c07a8a128073 0x18c53b852e807b)) (q (w 0xfac12081e3074a 0x1b1c04b80110486 0x8c30d868311ea 0x152429c82f08087) (w 0x1c4c02188490ade 0x6d426d801b0c7e 0x25bc0c981d515de 0x34bc2fa83f10022))) (q (q (w 0x128c00785f709da 0x203a021c0230072 0x2e5442384ad124a 0x213c41f84130762) (w 0x3c2fa85a90022 0x6404180390946 0x26ca02bc0230086 0x8c1298bb90526)) (q (w 0x46c559871e80cb 0x30ac11082c90642 0x1c6129801903aa 0x93c0408da507ad) (w 0x1940fb807080e7 0x23d431d855d1302 0x6c17880730046 0x15bc129825b0a72))))) (q (q (q (q (w 0x17d46c283f103e2 0x128c00785f709da 0x18fc38980570086 0x15e01188f50d8e) (w 0x279440780610035 0x18ec02b8793008a 0x20c01c801111ea 0x15e01180430032)) (q (w 0x254439c89bb16d1 0x18604388ed040a 0x2e5431d841300b1 0x136c030801b11ea) (w 0x12b425a84bb0a0e 0x17dc021801900ae 0x128c00785f50b52 0x3a52021c0230106))) (q (q (w 0x1e0c411883f0202 0x18ec13081f104b6 0x8c276801b11ea 0x104c2e781d880af) (w 0x208c41f81010262 0x15744c080830f06 0x23d431d89391292 0xfd441840618046)) (q (w 0x93c26d82f10fb2 0x145c0408095158a 0x38c413f89b31c52 0x4fc69781010796) (w 0x18ec49c89490d4a 0x86c29c825311ea 0x99431f87130ade 0x17dc276803903e2)))) (q (q (q (w 0x441f884a3001e 0xa040f940658046 0xc4c54e81d900aa 0x1e241978ac50262) (w 0x20c03287810f32 0x26044998057046e 0x86c2ae89db03da 0x99431f87130ade)) (q (w 0x17dc27681f100c2 0x9841f884a3001e 0x4fc00888f50c76 0x10e01180390086) (w 0x156115822916c5 0x19603d80770811 0x136c52a8c7114d5 0x4fc02b824b049a))) (q (q (w 0x1945b180ab0446 0x4428b8de900aa 0x3614253849f07e2 0x16fc01c8d2f0bee) (w 0x128c00785f50b7a 0x49202ac0430092 0x1b1c09a83ed1c6a 0xfc431f88f50e26)) (q (w 0x17dc02a850709da 0x8c01c84a3001e 0x1540ea86710032 0x10c251800f0bee) (w 0x16f46c28c708073 0x128c00785f50086 0x7f401c834a80af 0x12402a818500ae)))))))) (q (q (q (q (q (q (q (w 0x17d402185bf0b7a 0x128c24f8011001e 0x26843ae400f894e 0x10e1f7876e8073) (w 0x127c008834b03f9 0x1dba02ac049094e 0x8c43c88331a9a 0x1d94551875c80af)) (q (w 0xa4417080f70f62 0x2c5401c40658046 0x27ac27a88088073 0x1a9431d80390116) (w 0xe6431f88f51c12 0x357a01cc023027e 0xb0c160815507b6 0x44032803880e3))) (q (q (w 0x211a01cc05715da 0x1d7c05880930d36 0x129c2518011109e 0x1c401c4065827e) (w 0x127c02a818f1472 0xe6024800f094e 0x20a202ac065107d 0x21fc3b2887913d6)) (q (w 0x112c4184065907e 0x23ac0498e09096e 0x99c011808b156a 0x1941f88057027e) (w 0x15442440718022 0x12dc0d8876a80ab 0x2c449c876d142a 0x1c43b9876f0eea)))) (q (q (q (w 0x32bc256806500aa 0x6342ea8a390f3a 0x128c01c818b030a 0x4409f800f094e) (w 0x11fc19e40398046 0x1a94397873d0502 0x4c431f85c50cba 0x1d743b085ab065e)) (q (w 0x1d7c3b787550eea 0x15601184130ee6 0x23ac56083c9106d 0x3c1f882670126) (w 0x15c011808b027e 0x3c09f806500aa 0x4fc04180610022 0x6240c6806680ab))) (q (q (w 0x15451c8057831e 0xe609f80390106 0x42c673820f1ac9 0x12dc1718a8480ab) (w 0x19645d89a080c3 0x72a038c02313a9 0x39dc35281090252 0x21c442987d10c7e)) (q (w 0xcbc028813110fa 0x1465768023027e 0x4c447a863b1bf9 0x1c4028813f0eca) (w 0x1460118011001e 0xfb41f58b651365 0x1d7447a808b0d8e 0x144414882b0f8a))))) (q (q (q (q (w 0xe4211813f07e2 0x8e45c540398046 0x1d6c00c82ef02ae 0x14601189390c6e) (w 0xec4039c0b10105 0x8c00c84a70946 0x1dcc028875e80fb 0x116c2294051801e)) (q (w 0x11cc043c12b13ae 0xfac047837506f6 0x2524363805107da 0x1dcc1f8893911ea) (w 0x1d943aa8767001e 0x8c00c875b0216 0x15ec0ac897680a3 0x127c0468bb116a6))) (q (q (w 0x205a046c2050946 0x64c0d08ae90306 0x254413782b30496 0x8144888a39011a) (w 0x3c00c803907e2 0x8c66980510116 0x24e0118ae8811b 0x1b1c1f68b5b07d5)) (q (w 0x204c51c88f50846 0x41c08581090f82 0x56a04ec02307e2 0x18ec4eb85c5019e) (w 0x23d421180831a2a 0x205c4f08a3900c2 0x24c3e088131042 0xdd404e840107e2)))) (q (q (q (w 0xe9c1d6801906f6 0x5a44e740618046 0x28e2050c16b02da 0x29c44a40a38846) (w 0x4ac23880a313ae 0x8c1bd8375011e 0xfac04e80610142 0xfc400c88f50d8e)) (q (w 0xfac23984570046 0x252431d86c702b6 0x6c04e893911ea 0x3c028808b011a) (w 0x334c00883f10032 0x8c49540618046 0x445bc80fc811b 0x8c36d8050813b))) (q (q (w 0xef404e80828143 0xdcc1ba844f074a 0x23d436383ed07d6 0x1f04409880d1042) (w 0x41c085810915f2 0x22c04980610142 0xfc400c800f00a2 0x21a030c0230022)) (q (w 0xe9c0ad888513c2 0xf741ba837b075a 0xfb41f5805518b2 0x252431d86c713f6) (w 0xa9449c88f514e2 0x3c00c83f100c2 0x15601180510116 0x22c02a8ce70575)))))) (q (q (q (q (q (w 0x1aac514405180a2 0x126436b8737080a 0xbf41c680830532 0x3202ac0230202) (w 0x118c08081a51832 0x1d7c42687830116 0x12d2030c023107a 0x84c48e84e9072e)) (q (w 0x6d401c800f1492 0x22c6d9808780a2 0x1e3a04ec0230127 0x26cc36381011826) (w 0x22c1f8809d11ea 0x8c5ef409d8046 0x8c38289ec8143 0x21b43c382fd0126))) (q (q (w 0x22c050801b013a 0x3c02880610072 0x1d42049c02307e2 0x1d8c3b9877500aa) (w 0x18401c80930022 0xe61f8800f00a2 0x93c6398a5f0fa5 0x21d40da80871976)) (q (w 0x23241bc801b04a6 0x22c08088bf1b06 0x1d943c4846305fa 0x18401c885f10fa) (w 0x8c028800f07e2 0x18c45d584148073 0x78c27d84b30dda 0x5bc04880950526)))) (q (q (q (w 0x203a028c02306c2 0x27b41d282f11532 0x101c1f8801107d6 0x228a02ac0230072) (w 0x15cc407889b0da2 0xfc4028825304d2 0x24e44a4863f0e26 0x25c00d86e10c76)) (q (w 0x101c47a86c700aa 0x14601180110072 0x1b4445080b11135 0x129c25183f10022) (w 0x1860118039080e 0x142043cced1145 0x21c028c2f10a72 0x3c276835100c2))) (q (q (w 0x24e2c48039080e 0x1352028c58900a1 0x7c41bc8a150472 0x27b445188991272) (w 0x101c1f8806100a2 0x14601180930072 0x10cc00d80970119 0x146c47181d506e6)) (q (w 0xfc402883510992 0xe42038403001e 0x614407887680a3 0xfc4276851b158a) (w 0x4443f8403001e 0x23601c840710f2 0x61458c83a50a5d 0xbc440785390316))))) (q (q (q (q (w 0xde42778ac510ee 0x21e4046835110ea 0x44028887d10fe 0xe4203800f07e2) (w 0xad400c40518046 0xa4c3864093827e 0x614113822d0a5e 0x44178880f0316)) (q (w 0x27601c840707e2 0xc4c08a832f1151 0x49c0f181310fc6 0x6c08f8961049a) (w 0x67c02f80970826 0x614657835100aa 0x285402b800f0316 0x186c31e86e11272))) (q (q (w 0x23d4363809d008a 0xe420380510106 0x2262050c0230022 0x712051c0871992) (w 0x7c2053c0230756 0x29c04380a30472 0x3c1f8805500be 0x29c44fd8939142a)) (q (w 0x23d4363809d008a 0x4401c84070106 0x10cc756405f8046 0x76c05b89c518c6) (w 0x78425e83810062 0x17c1a888e30a36 0x101c00784a703c6 0x20c02b80390806)))) (q (q (q (w 0x8c47a86c7013a 0x76c14983ec810f 0xd44471851b06e6 0x101c201800f07e2) (w 0x147c67640a38072 0xa4c129857303e2 0x21c051805500be 0x1b1c04e80450142)) (q (w 0x15c31f88f50e26 0xfc400880510106 0x8c01c8407001e 0x2443338524808b) (w 0x323406c88c50a76 0x2dac04e88670756 0x1c4c39786c716b2 0x18fc47a8a070d4a))) (q (q (w 0x20c67a883d0aba 0x21b443480930612 0x11409f886f10be 0x3c1f88011097e) (w 0x1160118039080e 0x1b1c744809d10cd 0x21a42ae88f5140e 0x101c008886f10be)) (q (w 0x14601180450072 0x8c20985ab1729 0x4c4197831080ab 0xad41c3881880bf) (w 0x211c43b805f1062 0x1540418b2704fa 0x229c454888718e2 0x11401c800f10ee))))))) (q (q (q (q (q (q (w 0x18f449c863700a2 0x21e01180110c36 0x227c45080550105 0x9b4657835100c2) (w 0x25c0f1801b0526 0xfc43688c5919ee 0x11401c8407001e 0x4453889fb00a2)) (q (w 0x186011809d010e 0x21e4046835103dd 0x3c49c8a1500c2 0x1440228039080e) (w 0x11601186c50046 0x2aba028c1ef10bd 0x1aec1d983bf0782 0xfb402780950c66))) (q (q (w 0x8c47a86c707d2 0x18141a7883e809f 0x294c1548aa50ae6 0x2dac20b804f0892) (w 0x20c2d58b950b1e 0x28544e18051096e 0x24e4389872f0e7a 0x1f4443f88790c7e)) (q (w 0x12b442f887d10a6 0x1142638c710846 0xfc40078039080e 0x13e011851d0022) (w 0x8c2418543155d 0x278404883ea80a3 0x1861bd837518ca 0x21e09783ad08f5)))) (q (q (q (w 0x1aa046c12b0829 0xf342b981230432 0x120c2a184790c12 0x18cc31686b90c86) (w 0x2344eb83eb0122 0x12dc44d87d51102 0x18ec36386e10106 0x154389873d1292)) (q (w 0x12b431f893911ea 0xdec1ba837906b6 0xe1423a406b8046 0x23404389d70c66) (w 0x23d44a4863b0dc2 0x12dc04184131272 0x1ac44887e5113e 0xd6c1bc837506f6))) (q (q (w 0xcbc426406b8046 0x3c41b81310626 0x2863918848813b 0x28e4198ac7105d) (w 0xe4203832f0141 0x28c5728045095a 0x27402a8083096e 0x24e430d8a150c7a)) (q (w 0x14cc0f18977095a 0x38d400d843d137a 0xfa41d283ed0102 0x31c4211804f00d6) (w 0x2942038045098e 0x441f8800f0072 0x104c461406b8046 0x1ac45a84b70106))))) (q (q (q (q (w 0x23d436389391292 0x44022804f001e 0x3364268409d8046 0x22bc04e8ce11142) (w 0x24e450a84ad00d6 0x101c02288f50d8e 0x8c008800f0072 0xddc0e1854480d7)) (q (w 0x2b1c26981f10ade 0x285431f871309de 0x1a1a04ec0231272 0x16342c786630832) (w 0x20c67a833716d6 0x27443284b70c42 0xc24166883d16b2 0x21443e6886d10d2))) (q (q (w 0x4fc00c886f10c2 0x1c4c39789c300d6 0x13c31f89390d4a 0x131c6388423095a) (w 0x3c01c8407008a 0x13e011801107e2 0x2b6c657809701bd 0x39c1d5853b01e6)) (q (w 0x6442f886910ce 0x101c2568403027e 0x12d41f8800f0072 0x1ae022804f0972) (w 0x3abc03a833b1a11 0x3cc65784e90372 0x101c00780e70092 0x12e425a80390806)))) (q (q (q (w 0x117c4eb409d808a 0xe041f48aa10026 0x16ca050c02306e6 0x178c55b81c108be) (w 0x13a4276851b0ade 0x1c746b881930142 0x18ec36386e1011a 0x1c4c39786371292)) (q (w 0x229c3ec888510aa 0x206431f893911ea 0x31c4211840300fa 0x3c01c8407098e) (w 0x11402784b907e2 0x7a203ec02300d6 0x20c409888f50c76 0x1f404e80b10046))) (q (q (w 0x13c25a84a70946 0xa4c599407d808a 0xebc1d481e30d72 0x13dc290852304a6) (w 0x14ec225863b13f6 0x21dc47a8a71158a 0x21f443888530fa2 0x31c421184ad00fa)) (q (w 0x3c01c8045098e 0x8c035804f07e2 0x2342a08b82801f 0xdd41bd852107d6) (w 0x18ec36386e113f6 0x29c406d83ab1292 0x2224451893911ea 0x3c43c88570fba)))))) (q (q (q (q (q (w 0x31c421184ad00d6 0xe42038045098e 0x3e011804f07e2 0x23429080910a79) (w 0x27ec1ba837b18b2 0x252431d86c70dc2 0x24e447a8a7101b6 0x21fc45788a914ea)) (q (w 0x21bc44a87e910ba 0x108c256804f001e 0x101c02284c718e2 0x8c00883f10072) (w 0xe64be8082801f 0x20a022c4b715bd 0xa54041404f8522 0x1f62df808280d7))) (q (q (w 0x20a04ec59d0105 0x169404140a18b42 0x29625b80828147 0x20a053c5890969) (w 0x8c1ac40a98b2e 0x2be01185e28157 0x20a058c0230c09 0x16f404140b38532)) (q (w 0x2de14d8082816b 0x12ea05ec9630105 0x8c55f40c78b12 0x33e52480828197) (w 0x2a82069caf50105 0x2dc404140d98046 0x37e467808281b7 0x235a070c0230e81)))) (q (q (q (w 0x8c49c40e38046 0x39e0118abc81cb 0x20a077ca4b0105 0x1e7404140f3964e) (w 0x40e29a808281f3 0x20a08ec023092d 0x2ecc04141258b6a 0x4a62c4874a824f)) (q (w 0x20a096cc1f0105 0x16244dc4133969a 0x4f63a48082826b 0x20a0a0ca850105) (w 0x2a0c04141459a52 0x5364788082828f 0x20a0a7c6710105 0x8c514415198fa))) (q (q (w 0x55e6c6808282ab 0x20a0acc7330105 0x8c54e415b97ce 0x5b60118d7a82d7) (w 0x267a0bbc02305a1 0x3704041417f8046 0x60e4a780828303 0x13020cacc9f0105)) (q (w 0x8c4e041978b12 0x67e0118aa28333 0x20a0d2ce5f0105 0x3abc04141a79596) (w 0x6c62cc80828357 0x20a0ddc023172d 0x16243f741bf947a 0x70e6f480828383))))) (q (q (q (q (w 0xc520e2c53f0105 0xec04141c98046 0x72e21480828077 0x520ecc0231cfd) (w 0x8c55640158046 0x796011849883c3 0x13ea0f7c0230761 0x8c04741f18046)) (q (w 0x7e6011891a811f 0x10720fdc589131d 0x248c04141fd8046 0x80632b808283ff) (w 0x20a104c0230b89 0x28b4041420f9306 0x4562c481148427 0x2c0a10dcadf0105))) (q (q (w 0x162403142238046 0x896011827e80c7 0x2a1a115c02311d5 0x25d4041422d8046) (w 0xae011802a8463 0x20a11ac3e10105 0x68c0414241878a 0x85601182148347)) (q (w 0x8fa0f6c58903d9 0x1624144423f8b12 0x95e01183f4849b 0x20a12cc2b50105) (w 0x8c066417582ea 0x8e01180dc819b 0x20a04cc0990105 0x1b404140ad815a)))) (q (q (q (w 0x376074808280db 0x20a074c0fd0105 0x12404140f181e2 0x1d603a80828093) (w 0x20a06ac0d50105 0x11404140938126 0xb1411082de808b 0x271a041c18b030e)) (q (w 0x27ec59140fd830a 0x1b545dc8a8884bb 0x204400c845909c2 0x2a244a480e484bf) (w 0x28613e80a084c7 0x4bc40581a10029 0x204c08084630796 0x1dfc40f880d0f82))) (q (q (w 0x1384352864b0c76 0x996408801907ee 0x69a0f3c27103cd 0x6540608c810292) (w 0x123c5da855b0082 0x205400781650956 0xd220cac2650bee 0x206415680410352)) (q (w 0x17c403e819500e6 0x206c40880111042 0x594255848f03ce 0x1060078265102a) (w 0x52411581a71011 0x2fc06080810136 0x123c40880410742 0x205400781650956))))))))) (q (q (q (q (q (q (q (q (w 0x2fe174823a8083 0x202c3e1807d0bea 0x104129826d04d2 0x974744404184ca) (w 0x206c02284ad1032 0x9a413887c30076 0xee408881504da 0x29ec5da8a471281)) (q (w 0x1e40f088170076 0x11ac51084691772 0x59440a804108b2 0x444108019001e) (w 0x2ee4445403b84ca 0x2e4a01dc03b0fda 0x4d405c8505018e 0x1a84193802a8083))) (q (q (w 0x2024020881f1a26 0x1b8423a8e7b074a 0x138423e848f0926 0x7bc20984ab1032) (w 0x204400c803b04be 0x2054008800f1042 0x22c383402b82ca 0x19d2015c02b0eb6)) (q (w 0x104c104403b871e 0x1f646d8b228083 0x28205cc0d7048d 0x81c05340a18b52) (w 0x369206bcbef187e 0x92c1278205014e 0x52624d84e0826b 0x213c41f88270f49)))) (q (q (q (w 0x1e8c199884e832b 0x131c02b8146834f 0x63c0c687cf099a 0x10143c640578312) (w 0x18ec1e5878c828f 0x15c416813109c2 0x6240c688730f9e 0x39e416a4057831e)) (q (w 0x37420d4c0e50c6e 0x6240c782e9136a 0x30d40d481e7831a 0x20540c6818f0312) (w 0x139c11e41a980ae 0x63c209845706e6 0x13240c68189098e 0x51a103c9490326))) (q (q (w 0x252410380a30816 0x224c43984cd098e 0x63c0c687cf0216 0xb4c072827d0312) (w 0x1f3c334810b0d2a 0x6240c68c3503ce 0x15c40a8e6d031e 0xc9c11140578352)) (q (w 0x51e17481fc8147 0x88a0c4c45901b1 0x1e8c411418d85fa 0xba416f418f834e) (w 0x23e04b808e834f 0x28820d4c05706e1 0x15c06d41e780ae 0x2602b800881b7))))) (q (q (q (q (w 0x4920fec057178d 0x15c381412580ae 0x82602b8d0a840f 0x34aa11ec0571a45) (w 0x15c502425d80ae 0x99602b8c7e84bf 0x123a134c0571d6d 0x15c27e426b80ae)) (q (w 0x21602b808484db 0x72a0e1c0570385 0x15c68641cb80ae 0x9de02b834484e3) (w 0x1da213dc05712b5 0x15c0d1427f80ae 0x3c602b80f08347 0x2b208fc057023d))) (q (q (w 0x15c04c40ad80ae 0x26607e851880af 0x10940688b430835 0x2541bc81e10292) (w 0x34615d86a70096 0x62c180825d12dd 0xf2c1868afc81fb 0x3820b6c2ed02da)) (q (w 0x21441af835d06b6 0x4f66a1813c81c3 0x632070c0e110a5 0x9540b0418d864e) (w 0x95635788e90156 0xafc11080d5053d 0xedc078805284bb 0x3e41b3836b024a)))) (q (q (q (w 0x754052818104ba 0x80c0db81b901be 0x602092c005000e 0x294092812d04ba) (w 0x6e400380df03aa 0x6c406e41258406 0x376052815b0302 0x1140798ca901d1)) (q (w 0x25644a8824500d6 0x72c06e800b0426 0x2945f9800f0022 0x49410180df03aa) (w 0x69405c8152808b 0x5cc1ef8ddb016e 0x25641db806f0a5a 0x13c2035c25900a6))) (q (q (w 0x54a037c41f189a 0x14142ea40b999ca 0x27405c80ef04d6 0x1a4611838900de) (w 0x904297827100ba 0x124035800b13de 0x37c0ea80a50022 0x80c02281b5024a)) (q (w 0x9ec2a980da808b 0xe40d782d90442 0x2941e981a91702 0x2b5c02b803a8073) (w 0xe40ad801101b6 0x3e40058181083e 0x6a41c88395076e 0x2941e981a30306)))))) (q (q (q (q (q (w 0x2b840c14039808a 0xe41b3804507a6 0x17a40a04039814a 0x294651809d01b6) (w 0x329a01dc011008a 0x1c01b80350bd6 0xe040a080d5048e 0x2b5c0e180f91946)) (q (w 0xec02280a50436 0xd465180da806b 0x29457f8365006b 0x2bfa01dc011008a) (w 0xee052803b06d6 0x15e4078824f00a5 0x5040028c01006e 0x4cc1b380450702))) (q (q (w 0xec296801106d6 0x11201bc0a50072 0xd601b8011006a 0x60412c800b0415) (w 0x73c12282210cea 0xe54099820701f2 0x11405283651702 0xec113852d0022)) (q (w 0x2e01a80370072 0xd6048812f02bd 0x2041498bb1023d 0x29ec1148278806f) (w 0xee4cb80088073 0x6c06780f7011d 0xec004813d035a 0x22ec3464045828a)))) (q (q (q (w 0x25cc0d380f702ba 0x4dc08d87cb02e2 0xcfc02280b30272 0x53411a83270676) (w 0x45441e40458236 0x94c05f82e480a7 0x25c00d81b30492 0x138431d815f0102)) (q (w 0x99c11d405380a6 0x1a6087883280bb 0x24d46298bb10109 0x13d4408406b840a) (w 0x76c66083ff0102 0x217c0c285f7017a 0x23e02c885e80df 0x7841b9894110e9))) (q (q (w 0x11643c4810108aa 0x217c047801b00de 0x138431d80e51292 0x1bcc12a801a80df) (w 0xc0c0e8883f19ce 0x1be334806f05d2 0xb5c6b8804b14f9 0x23a434a8ab309ea)) (q (w 0x7f41da409181c2 0x23a04ec50d001e 0x3c4c9408f8b0e 0x16e037887900b6) (w 0x2ee2037cad5049d 0x894052c0f705ca 0x2e60c280bd0bee 0xde437982550ff9))))) (q (q (q (q (w 0x102c0a48c431bea 0xac169827d048e 0xba418181d11772 0x18dc33484b90092) (w 0x14403040d581ca 0x220444d88a107ca 0x78415d845308aa 0x2c8c49480e51292)) (q (w 0x2dc12c803c80c3 0x61c07b8bb911ba 0xf60248011030a 0x127407c85a900c2) (w 0x2e422c8127094a 0x157450383dd01aa 0x4402d84b90126 0x2214540886680c3))) (q (q (w 0x2a043cc40d58f22 0x200206dc89510de 0x2f4c434879313ca 0x33dc0f180db14ce) (w 0x18ec1ee80d50756 0x3942708a071292 0x17b427440d58aba 0x36e2838303035e)) (q (w 0x27d41dd84ad01a9 0x330c05c827b08b2 0x6a05cc5070022 0x74444582770b62) (w 0x18406d8bb90172 0x330c02d8185030e 0x36401540b98022 0x13a400c83730092)))) (q (q (q (w 0x11640e7806101b6 0x2e40eb81db0bee 0x18413784a880c3 0x2e40e781d7014a) (w 0x46c589878080c3 0x2bec35382ed064e 0x310c66c823b02fe 0x394352894908aa)) (q (w 0x2e6008802b07ee 0x321c07a8a3503a5 0x290c16f80b705b6 0x1840058011030e) (w 0x12942f981cf0092 0x76c2fb8469093a 0x2e400c40b783ae 0x1164252849d016e))) (q (q (w 0x76c05285f70be6 0x61c12981cf03ae 0x2de02480610016 0xe0c018824f0951) (w 0x17dc0e881dd0746 0x3c255826b0a22 0x20449a882e8173 0x6c15d819f03c2)) (q (w 0x2e605c84591116 0x127423480a90079 0x2940ea80bd0be6 0x3dc5dc8aa70606) (w 0x2dc02481850172 0xf602d80610016 0x2ee418180bd0149 0x9dc3ae40a9830a))))))) (q (q (q (q (q (q (w 0x17dc0e8819f163e 0x12940b280a9044a 0x61c270863b007a 0x198201ec05b0092) (w 0x25c07b832704b6 0x6c46e820110d2 0x8c4059803b013a 0xf409f8019107a)) (q (w 0xf60308185030e 0x19a202dc2ed1b61 0x3f401d406183ca 0x2761dd81a88077) (w 0x5a40b78c330fa9 0xcec19f81c28153 0x51c11140b78356 0x440f788a08173))) (q (q (w 0x2f644c887510ca 0xc0c56781d512dd 0x25844f4825e81ab 0x20404b801b006e) (w 0x36e0708b3881b3 0x1aa06ecd511b2d 0x13d455980810236 0x12ac06d818881bf)) (q (w 0x3a623e847f0906 0x87a077c32f0171 0x38431840f181c2 0x3d6070863281e7) (w 0x259207cc0e108dd 0x38435c40fd81c2 0x4560708628821f 0x30a2092c0e11755)))) (q (q (q (w 0x3846b9412781c2 0x4ce070828a825b 0x1c9200ac0e10029 0x3841be413781c2) (w 0x4f607082568273 0x342001c0e10005 0x1140df40d181c2 0x38c05080ca808b)) (q (w 0x3866cd813e8143 0x10d20a0c625027d 0xba405541458202 0x5360dc8128828f) (w 0x49a0a9c2630015 0xeac67b8521042e 0xc045478bc2824f 0x31aa069c10301a6))) (q (q (w 0x4c4090407d80fa 0x486411883f108e 0x22bc419804310f1 0x1e240cd87648087) (w 0x9541158d6282b7 0x27c021815b0cd2 0x52a0adc081027e 0x57603b8165073e)) (q (w 0x8ec1298e7102b5 0x3c0ae809f15da 0x1743ae415b8022 0x1a346f68043065e) (w 0x138431d83f70d4a 0x946dd815a8087 0x336c17382b905d2 0xb401781290092))))) (q (q (q (q (w 0x2444021405d800e 0x1740ba815d013e 0x2046dd800f0022 0xb9c15c82e9004a) (w 0xbc094804919b6 0x2bb2012c007005a 0x1bcc0b340438086 0x1e467d83b70a66)) (q (w 0x59400d820b0296 0x18ec130804315ba 0x77c274858509c2 0x940e1834b03ae) (w 0x4a417482b90092 0xc40168cdb05ce 0x1c0028081005e 0x4fc6dd8011001e))) (q (q (w 0x6c1298da8804b 0x10e379823b0063 0x138431d813f04c2 0x1e0c32c884c80bb) (w 0x18ec1308043108a 0x9409f82e909c2 0x1e6402f87888087 0x40417e836280f3)) (q (w 0x4fc02e8a1700f2 0x442ae8933004a 0x1760218a7f04fa 0x78c07b82510b99) (w 0x4c40c980e705ca 0x2124426883f134e 0x1746218823108a 0x236c0218a7f04fa)))) (q (q (q (w 0x942708b230c76 0x53407b8e948087 0x484270800b0c76 0x1c411800d107e) (w 0x6a02ec043027e 0x241c073805f1c1a 0x534173800b04fa 0x6e40128007000a)) (q (w 0x442ae89330262 0xcbc723825080bf 0x3dc07d87990036 0x18ec49983cb00be) (w 0x4fc00884e10aba 0x10c09881b9004a 0x154005405f80ba 0x4fc2198907095a))) (q (q (w 0x27e4f2878080f3 0x138431d80790036 0x1402f8839106e 0x6e4012813f0022) (w 0x1a94310405f8086 0x20a443c832f07ee 0x10c008805f10fe 0x4c405c404380ba)) (q (w 0x36b4127405d865e 0x6a02fc83f0366 0x138431d805f00b2 0x4c42b5405990fe) (w 0x4fc02fc02500b2 0x44403840798022 0x2f240f1825315da 0x6c0d98251049e)))))) (q (q (q (q (q (w 0x4402c813100f2 0x10e0218025027e 0x8ec19b82fb0c5d 0xfdc3528b5902fe) (w 0x1645d4803080b3 0x4c5ac8035022a 0x138431d83f70d4a 0x18ec36a86e1011a)) (q (w 0x20a4411883709c2 0x10c41587c51072 0xc6012813f0022 0x138431d805f013d) (w 0x10e00d813f0022 0x934173804f0109 0x140d98c4f13e6 0x8b2027c0250086))) (q (q (w 0x127415e8a13031e 0xc0437b836f14fe 0x4400386a90106 0x70401e405f8062) (w 0x31cc129805f0012 0xc40128005189e 0x13c021803301ee 0xfc01c814a8013)) (q (w 0x1c0b2815d00ee 0x2c4e840258316 0x120c23a40318166 0x11745ad803381b6) (w 0xc420988e10292 0x40407d811b025e 0x1f240048013000a 0x1b8404682371082)))) (q (q (q (w 0x138431d883d0daa 0x34008884f107e 0x7bc2d140318f06 0x23404385930fca) (w 0x1b5437089c30b56 0x138407280410c76 0x161c4f240398826 0xa1c2c9403f8f32)) (q (w 0x1bbc34484b10b1a 0x21c3bc80f501e6 0x104c4f281ef011a 0x138437086d50c76) (w 0xb34021c0e51386 0x133c00483090026 0x1a3201fc011007e 0x1a940e482e9066a))) (q (q (w 0xfdc33482e5022a 0x15ac07b80c9025e 0x1f3443080971116 0x44009803f10de) (w 0x4e04780310372 0x2b3420880a709d5 0x94c05f81b917da 0x24009801b026a)) (q (w 0x2aa009c0310372 0x94c5ce811b117a 0x83c0188c7304ca 0x53c17480cf01ee) (w 0x4c02480090372 0x288c5348214807f 0xfc1068e2103d6 0x2c022802705d2))))) (q (q (q (q (w 0x33c0a7820f0092 0x140dc80310026 0x19a2009c009001e 0x1140c981e307aa) (w 0x209400480cf0092 0x6b40178e66804f 0x5942f740318052 0x283410481dd0182)) (q (w 0xc417282e705d2 0xd941ef86d30fbe 0x24007801115fe 0x19a43418825046e) (w 0x9c063895903c6 0x52a018c0050026 0x17bc3ef8cfb02ca 0x242c18e8a430b0a))) (q (q (w 0x7d4174828d0412 0x1c00282e505ce 0x8dc004800f0022 0x78c3348683104a) (w 0x25640f180310a1e 0x19a434180c7000a 0x2aa018c013004e 0xba404c81fb00c6)) (q (w 0x6b446e82e504fa 0xc4106826d1486 0x8dc0048011000a 0x270c1fb86a5104a) (w 0xc6013801301ca 0x382a01fc8251cc6 0x13e334868304a6 0x2ec48a822f0cd5)))) (q (q (q (w 0x18e726866880bf 0x3c003800500bd 0x1f40f4405f8012 0x16143ab84ed0236) (w 0x78c02f88b70b06 0x13c03180970486 0xfc0c98029005e 0x8dc004800f017a)) (q (w 0x9c33488e90d06 0xc44f180310026 0x9c0638009000a 0xbc0f540318026) (w 0x17ba01fc0050052 0xb9c174831d004a 0x160c3ef803f05ca 0x440f18e21044e))) (q (q (w 0x1a0c4128237001e 0xec4f189970cd2 0x4c01380c70062 0x4ea012c0050012) (w 0x1d5c1198bcf02ca 0x1413985830b0a 0x14a003c00f000e 0x8dc2f7823d0236)) (q (w 0x1d440808762807f 0x7ec01f80070332 0xb9c174827d1116 0x270c412801105ca) (w 0xec4f1899701ca 0x4c01380c70062 0x1e01280050012 0x46c26a83791b25)))))))) (q (q (q (q (q (w 0x160c2c2875709da 0x13c031805f116e 0x1c0c98029005e 0xec4f180bd004a) (w 0x2c8c47488db0062 0x8dc01380c70cd2 0x4c004800f000a 0x94c0a38166800f)) (q (w 0x944125808119b6 0x1c00d81b303ee 0x4c00483f70d4a 0x9f427c819c804b) (w 0x3dc51782e705d2 0x9e0d98005058e 0xa643781bd10cd 0x26c4f4820905cd))) (q (q (w 0xa4163802701ee 0x6cc18480690042 0x1b5405e80070036 0x2c8c4fd88db09c2) (w 0x12e412c80e51386 0x9401d80110026 0x109c19040218012 0x21410486a905ce)) (q (w 0x9e0d9824f04de 0xb9c04c828d04fd 0x84013802d19b6 0x2400880250076) (w 0x1c00d81b30026 0x23b4063820e8043 0x6c0d9802118d2 0x140048013000e)))) (q (q (q (w 0x20bc6b182c6800b 0x1b5471489a11052 0x19a427086a511d2 0xa003c13f07ee) (w 0xd415d819f012a 0x20da004c4e10c76 0x4e08d8131173a 0x8641f81311045)) (q (w 0x682012c0ff1115 0x1a9a006c2fd001a 0x295c2fa40278256 0x6409f80298602) (w 0x7e00f8e3e805b 0x352c134877b1879 0x2d404e80f8805f 0x17dc2fa817d0a0a))) (q (q (w 0xc617482f905ea 0x222c08d808111f1 0x1fa01dc6a70576 0x118c1e5887d0026) (w 0x1743c1403f827e 0x71c01f8789009f 0x138431d80111c52 0x6846de403f827e)) (q (w 0x19a434a803f0ff6 0x3845ce403f838e 0x20f423380f10f52 0x21b43e6885f10de) (w 0x4ac004862a80a7 0x21f445a87e50026 0x14c23183cb0202 0x18ec1fb82a70022))))) (w 0x15744ed81ed09c2 0x4e00282cd007e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,34458333921665899053891631),(1,143617366974359995321851920390),(2,1499271),(3,9298194943326208663608),(4,27505054878807994807795730),(5,15772475506),(6,9150625458598139248665),(7,209),(8,253),(9,9150409318805266964505),(10,435608955238972847604666963846975111479306),(12,1491030),(13,1425454),(15,9298280512273448853638),(16,12482773019),(17,940931153109909574209830920251),(18,3691372569),(19,6107086867),(20,1121515067021910197),(21,12215099446),(22,136903694655574),(23,56523923696583552541966360),(24,2776757234015565856762379897824982697020506137),(25,3858199077146454134729748965245458418864635914),(26,19193880587),(27,6899870506970986455055),(28,614056042660622127660481789958),(29,12550774806),(30,16711491698),(31,1116994974316912729),(32,522480784801194034),(33,2535585957496460539896149345427462),(34,842273747042017394),(35,9150643509288452178040),(36,1278066),(39,824227457392926744),(40,563013732679770189),(42,4612231017210795745367),(43,75264524642104469267742834),(44,117270416733627992190091298),(45,562985691509088281),(48,6899883972134162595865),(50,1292601816894627896),(51,810742502201909335),(53,1058448728514576526),(54,15704752242),(55,75264192533135155638116494),(57,65287897780306195658924123),(58,103916399599730),(68,206724829970522),(70,12766687287315840819219),(72,1072090531616993042837090254854),(73,15167537238),(80,63473070155292609173970966),(81,12684107832),(82,12349390871),(84,196828017123363),(86,1121523313090117647),(87,1693419988130267192),(88,1711436585663037500),(89,102816619585650),(91,6899906534668695027826),(98,5838684185),(101,30790016974870),(102,6107512851),(104,4206321569051258929174),(105,136901480063090),(106,1121515067021910185),(107,571981194963987978050478325875),(108,6899906541265563557903),(110,6863017558367844589683),(111,10552596058890377551927),(112,86322065752150),(113,66528238829624),(114,420),(115,32438948806682),(116,283141516373685316494184633877772877578250),(118,8117409665079062012051),(119,824227455648096282),(122,1841990940500246534),(126,1747451636638908488),(129,1121515066753458290),(135,1837523629186318408),(138,1751918947952836614),(142,517970588104065111),(143,810745251450986638),(146,1824007879146037254),(147,7342497225312351914061631659786246),(150,411077715827796721407849408258558233034758),(153,34456525915544701768908806),(155,1837530777085706321),(156,34714767393886764328940354632340517085829843591202),(158,53171148233307038469627069818600628230),(159,1523798),(160,103915124400214),(162,10552596058889974898713),(164,47834259308566),(168,623996741834566266351730892914),(169,8671010096191097200662),(170,13872496542762007986201),(171,1098993770350174322),(172,1121511768487010418),(177,1121498024323154006),(181,32989308665882),(182,792375327445592968764011765785),(187,55617339620467223978008624),(191,4362567728),(198,103911969529881),(200,194621209362531),(202,9297861641219655335996),(203,113648325319812948738048056),(207,6107389974),(208,16644489273),(213,6936818045460960821362),(221,6862913961279206408247),(225,98967590600818),(226,8670816494188309299314),(227,136351924822074),(236,50031738937369),(240,56630755123222),(242,130873119857255742324539417),(243,16711885004),(246,24831221861),(247,563013182521303127),(248,59380809293866),(249,262473513392659557448776220682),(252,1035907085038174224),(255,842273745968218226),(270,12618689902352678830102),(272,134702188298408),(273,4362567736),(274,15637749782),(277,6107389966),(284,3288653839),(285,4362534960),(287,1540367420056559704),(298,15975668589031089176598),(300,124257364795506),(305,517963990832963606),(314,1932160244524965910),(321,4612095881731566403606),(322,6040264759),(349,180238),(355,12618090917005437362198),(359,157242646298646),(433,136347495391254),(485,157236001456153),(507,413),(514,1540297598853333017),(535,66527433523256),(624,428),(634,157236001693710),(686,416),(754,129204428840975),(769,6457139636504540332166),(791,14315123789751604543522),(794,15089887040847405711394),(797,3514655),(800,136349106503695),(804,10220333918252827754502),(806,3514649),(820,432),(825,1040432681273663534),(833,3547439),(838,175926223011896),(842,3547447),(851,213014),(867,3514703),(874,3514711),(880,3514715),(891,1121515066753458342),(896,2974017),(975,134702725243034),(999,98967590600790),(1020,1288079527045980215),(1021,136351656386614),(1093,385046),(1123,157236270161942),(1140,3547423),(1184,1121523314097250473),(1192,129204697268392),(1199,1040432131183337622),(1207,1121499123901980838),(1229,1040432130981970062),(1232,1441220604597854264),(1252,102816753819802),(1257,16643465271),(1259,247615514018863101733507317766),(1261,3416435),(1266,157236001628185),(1268,824254950418817166),(1283,3416427),(1290,3449191),(1321,563016481593032760),(1330,1441220604597829661),(1423,19193315345),(1429,1558314196654506013),(1437,12483526678),(1452,1441220608355999797),(1457,66498742345067554189582476),(1467,12619077197077225750535),(1469,222108463186019),(1486,842273747780214938),(1492,117269494144196338226946082),(1500,1490967),(1505,14564352146),(1508,1085463728604979342),(1566,102816283992218),(1644,1135033558256771143),(1657,1134973634403524694),(1659,1630361895557619754),(1713,12482723863),(1727,19193520150),(1756,118761215754333),(1769,1035930174715650106),(1776,1121528813870252141),(1799,833234658661392472),(1812,1288168044376326231),(1814,12618608837559453409302),(1860,13356005721448725102683),(1870,10552654602935479500891),(1876,6899875013319594303622),(1880,1022419930287661190),(1884,157233854144537),(1887,102264245534735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2049199 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10400481090005 0x16ac04680350007 0x1e5c3c387890f32 0x4416680130ef2) (w 0x1b8436a863b054e 0x2601f830909c2 0xc9c19d81951099 0x9f411c83210476)) (q (w 0x440d082d305aa 0x46c5dc86690d2a 0x1fec5dc82bb0d4e 0xd8a004c03f0012) (w 0x1e0a009c4630202 0x67c0988bb901de 0x38a40098789007f 0x18ec00881c7027e))) (q (q (w 0x1440cb401389c2 0x13b431a8585021e 0x2bc1298219039a 0xbf45ac823b0446) (w 0x20f4233846519e6 0x1e1c3e6885f10de 0x1a94008800f10da 0x276c0f683f70e5e)) (q (w 0x36432040418aba 0x4041e582bb0236 0x146270863b08c6 0x23401a8b590005) (w 0x1e243cc87830b56 0x10402887790f2e 0x18ec0048011059a 0x1a9427086e10daa)))) (q (q (q (w 0xe009830907ee 0xf9c0b280e908e9 0x1f9474e8641011a 0x1b5431d887d116a) (w 0x2dea004c4e10dc2 0x49402a82c703de 0x118c3bc87890f32 0x12c224801d0012)) (q (w 0x2ee415d86a7043a 0x7b400187fb0032 0x13842ae86d513b6 0x88a001c011001e) (w 0x1ea419c803b0226 0x7c3e78c3d01c2 0xb4437883d01aa 0x4422c813f0f0e))) (q (q (w 0x2c2004c0050006 0x3f43178547066e 0x1c05482f9022a 0x12c04a801b036a) (w 0xf2c15d8d7f0042 0x39450a83f70e7a 0x38a42ae89db03da 0xa406184e10c76)) (q (w 0x88417080f7021a 0xc0437b85f50b52 0x11640c3818b054e 0x118400280030022) (w 0x2542003c00908ba 0x20c44f4811f0bca 0x2040cf81ef0eba 0x35fc00d82bb0116))))) (q (q (q (q (w 0x36e200ec4e10c76 0x20a43b2802302ca 0xb3c010808b003a 0x3c1e581010576) (w 0x1cf435284e10c76 0x4422c8e2907ee 0x24270863b0006 0xec033401d800e)) (q (w 0x7406a81010047 0x240018459000e 0xa400f802e800f 0x1ddc027878101aa) (w 0x1e243cc84131656 0x2427086e1000e 0xc0088459000a 0x1f144eb8032800f))) (q (q (w 0x104c0ec808d0292 0xf2c02586e10daa 0xaec04a84e10c76 0x760b680208013) (w 0xb3c01580091052 0x1a94270863b0796 0x7b4334869507ee 0x38a400c855d13b6)) (q (w 0x138431d8bb90022 0x1c00c845d08c2 0x27243cf85f48013 0xb606280188053) (w 0x9401189410035 0x64008882119b2 0x250444c402586e6 0xb1c0f7801b028a)))) (q (q (q (w 0x1b5431d89e50046 0x104c0a4837309c2 0x642098149004a 0x47c03740258052) (w 0x8c00d8765044a 0x944088eb9163e 0x138431d82bb0102 0xb408d80290032)) (q (w 0x2ee400184590012 0x1ac3c84003800e 0x1e04040811b0036 0xaec3538d7f03de) (w 0x1e243cc877f0ff2 0x2ee4270863b0006 0xe00880070032 0x12441e818d0355))) (q (q (w 0x64436813f000a 0x2e7402840078006 0x1412c80491d62 0x3f42a081f08013) (w 0xdc08a88a703c6 0x6c320809501be 0xaec31d811b025e 0x138435380271116)) (q (w 0x40400980090ff6 0x21f445a88910fca 0x1c231846108ba 0x122003c0030022) (w 0x6409f8005016e 0x22c301875c8013 0x222c15d801b0102 0x70c00284a1033e)))))) (q (q (q (q (q (w 0xc01e84590206 0x67c75f82ba8047 0x116401184ab02ca 0x4040018049001e) (w 0xc003803d0012 0x1f4406888748047 0xc40328160804b 0x20a441f8025015a)) (q (w 0x8c3e8887110fe 0x116408181c30422 0x40422e84610022 0xc003803d0012) (w 0x20cc03988308047 0x12840cf80111072 0x6ec59d402588b2 0x12ac0cf88091066))) (q (q (w 0x116402b800b004a 0x20ca012c03d001e 0x64c1f48bc9026e 0x1d7404889d701ea) (w 0x204045809506f2 0x20bc404812f0036 0xaec36387c51056 0x67c35380271116)) (q (w 0x2401284e10cd2 0x1a5400e4025807a 0x19a4353863b0d4a 0x204441484e107ee) (w 0x11840808023004a 0xc01e800908ba 0x3ac461e401d800e 0x2cc12c80490386)))) (q (q (q (w 0x8e01e80050206 0x1a9c0e1811b0051 0x2408080258076 0x1c00e8029807a) (w 0x1e4a003c00308b2 0x4e412982250b0a 0x88c0bf80f70bb6 0x3ac405b832703fe)) (q (w 0x96402487830356 0x1e2c001800f000a 0x116c22f87990ef2 0xfdc39e87130026) (w 0x4400387870f2e 0x68412a8782803b 0x25400d80910326 0x1fec5dc84f51116))) (q (q (w 0x19a4184863b003a 0x1e1c001801309c2 0xfc3c04013800e 0x1c00887990f12) (w 0x8c5dc8024800f 0x1164009803d000e 0x12c00a40038006 0x6c08d8046800f)) (q (w 0x55a009c9e50796 0x10140aa85a90816 0x2cc0f286d70e6e 0x4040f0401d85fa) (w 0x86404a813c8047 0xaec35386a5039a 0xfdc217823b0446 0x9d4050402585fa))))) (q (q (q (q (w 0xbe179802d89c2 0xc60088a5310dd 0xc402480a30355 0x4fc002883d05fa) (w 0x20da019c01910da 0x40447488c70026 0x4e43e823f0dae 0x21fc39785ab0111)) (q (w 0x4401bc26307ee 0x40400180330026 0x227a009c0030066 0x78442240238046) (w 0xfe0f088168077 0x38a422a89a11ba5 0xfdc31d86d50d4a 0xbf4008800309c2))) (q (q (w 0x10405181c48083 0xec17e8049000a 0xc01f80030016 0x2c01181010016) (w 0xfe00180330026 0x4c005802f0045 0xc019803f020a 0x33dc380868c8027)) (q (w 0x6ac25681e3064e 0xc4049806d008a 0x219c002883d05fa 0x64436813f10be) (w 0x229c0f788b4805f 0x44080803710fa 0xc60018013005e 0xcbc000867302ed)))) (q (q (q (w 0x20dc0a880b68003 0x22d4453887d0002 0x2cc0304001903e 0x41748283106e) (w 0x22d443e881f000a 0x1b442681010022 0x9f40f288368003 0x274c065805b0cd2)) (q (w 0x22d4018884d0002 0x40400881e10046 0x60018013005e 0xbf401d888b0019) (w 0x3ac0ab8648801b 0x5c15b84310816 0x46408b845508a6 0x193436a804b0b52))) (q (q (w 0xaec071819f004e 0x5e0a184e10d4e 0x20fc012801d1051 0x1b400b87d110e2) (w 0x5c016802a802f 0xc0178001001a 0x6009803100da 0x268419381ab1ac5)) (q (w 0xfdc3528bb90446 0xbc0808000801b 0x7ca000c0130006 0xd3c195804d025a) (w 0x5ac11580e70d06 0x2cc3c081310cd2 0x294170819304fa 0x1e2c17482fb05ee))))))) (q (q (q (q (q (w 0x2ee407b87970ef2 0x43c38109020e 0x7840a9878e8027 0x9f401c40178f12) (w 0xc08e8e0f05c2 0x43cc87870f2e 0x124009800c803b 0x2ee40848005003a)) (q (w 0x443cc801701ee 0x14743c380030f12 0x1e22006c0010f06 0x343c8878703de) (w 0x400887990002 0x67c0c881268027 0x157450380cd03c2 0x1b1c5bb863b006a))) (q (q (w 0x5e1d584e10daa 0x13c3c08ea903fd 0x5c07b8bb9000a 0x1bbc1298ba90036) (w 0x2d6408a80f500b2 0x1b54352803516ee 0x13841fb863b0d8e 0x1243c483ab019a)) (q (w 0x1e5c3bc878b0006 0x4c3c187910f0e 0x3400080110f32 0x1ea44f481408003) (w 0x20400d87630642 0x222c58f811b0246 0x4fc00c86a70576 0x1ea2006c4e10c76)))) (q (q (q (w 0x58c5328c3d01c2 0x3407b82e105d2 0x640008005003e 0xfdc352886f027e) (w 0x3641e801110be 0x6d406b896f01b9 0x38b4174801b1336 0x12c040801513ca)) (q (w 0x193431d86d50d4a 0xfdc35382bb000a 0x1f44438883f09c2 0x3408082630002) (w 0x1a9400340138006 0xaec142864d0c76 0x204427083f70d4e 0x4c3e88871107e))) (q (q (w 0xc006810104c6 0x401e8008801b 0xac0244009801a 0x7e40b286028027) (w 0x25c04580ad0036 0x1400182bb0102 0x401e80d30386 0x3400481010092)) (q (w 0xbb409980ca802b 0x84025809502da 0xaec31d86a50d2a 0x13841fb86690d4e) (w 0x2f0a00bc0130202 0x56424e84a501da 0xa9c02480170052 0x54004800d0002))))) (q (q (q (w 0x1a9400380208033 0x5e4175864d0c76 0xfdc35382bb02f6 0x404001801709c2) (w 0x3400a80130012 0x2d8c03d81e6800f 0x1d424e84a508d2 0x70c02480070052)) (q (w 0x34000803d0032 0x6c00f895e800f 0x1402780430f02 0x3dc5dc810b0212) (w 0x443cc800104c6 0xc3c3811d0f1e 0x1e4a004c0070f12 0x64474485211bc2))) (q (q (w 0xd45bb80f50dde 0x18ec36386d5140e 0xc270855d019a 0x3c3c387790002) (w 0xeac26780110f32 0x1e24004800b0f22 0x13c3c0400b800e 0x7845dc8005016e)) (q (w 0x12401e800b0f1e 0x1e1c00080030012 0x1c00887990f12 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h95 h96 h97 h107 h109 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2049199 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4030,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1059,(R u112 Z2054 112),Z3197⟩,⟨⟨Z300,Z4141,Z300,Z300⟩,Z1242,Z2336,Z3542⟩,⟨(R u15 Z519 15),Z1424,Z2679,Z3801⟩,⟨(R u82 Z902 82),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z2907 u119 119) u128 128),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R (R (R Z2116 u97 97) u107 107) u109 109),(R u63 Z3268 63)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4157,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1283,(R u112 (R u111 Z2465 111) 112),Z3596⟩,⟨(R u15 Z621 15),(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3839⟩,⟨Z937,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z186,(R Z4071 u96 96),Z186,Z186⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3349⟩,⟨Z405,(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3682⟩,⟨(R (R Z670 u79 79) u109 109),Z1535,Z2761,Z3875⟩,⟨Z970,(R u34 Z1911 34),Z2997,Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4116 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1197,Z2232,Z3488⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3739⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2802,Z3904⟩,⟨(R u82 Z1012 82),Z1955,(R Z3092 u59 59),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,(R Z2060 u103 103),(R Z3201 u61 61)⟩,⟨⟨(R u15 Z308 15),Z4145,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1259,Z2349,Z3560⟩,⟨(R u15 Z530 15),Z1447,Z2683,Z3808⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),Z2912,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4055 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3317⟩,⟨⟨Z369,Z4161,Z369,Z369⟩,(R u18 Z1290 18),(R u112 Z2472 112),Z3616⟩,⟨(R u15 Z630 15),Z1501,Z2732,Z3847⟩,⟨Z949,(R u39 Z1855 39),Z2965,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4075 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1176 u95 95),Z2172,Z3417⟩,⟨(R u1 Z417 1),(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z3688⟩,⟨Z717,(R Z1547 u96 96),Z2779,Z3883⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3004,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4120 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1211,(R u112 Z2261 112),Z3495⟩,⟨(R Z483 u2 2),Z1394,(R (R Z2645 u119 119) u123 123),Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2871,Z3911⟩,⟨Z1032,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3111,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4040 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1076,Z2070,Z3223⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4149,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1265,(R u112 Z2369 112),Z3577⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R (R Z1470 u31 31) u61 61),Z2693,Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R u34 Z2137 34),Z3325⟩,⟨⟨Z389,Z4165,Z389,Z389⟩,(R u18 Z1303 18),Z2511,Z3620⟩,⟨(R u15 Z634 15),Z1507,(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨Z953,Z1872,Z2972,Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4081 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3451⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨Z721,(R (R Z1627 u16 16) u31 31),Z2787,(R Z3895 u76 76)⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z3015,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z275,(R Z4125 u109 109),Z275,Z275⟩,Z1218,Z2285,Z3506⟩,⟨Z495,Z1403,Z2653,Z3784⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2881 u55 55),Z3915⟩,⟨Z1044,Z2011,(R (R Z3118 u123 123) u128 128),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),Z2083,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z329,Z4153,Z329,Z329⟩,Z1274,Z2375,Z3591⟩,⟨(R Z590 u16 16),Z1479,Z2697,Z3832⟩,⟨Z926,(R u98 Z1836 98),Z2948,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,Z1135,(R u98 Z2152 98),Z3335⟩,⟨Z401,(R u82 Z1316 82),(R Z2537 u97 97),Z3641⟩,⟨Z652,Z1516,Z2753,Z3866⟩,⟨Z963,(R (R (R Z1904 u97 97) u103 103) u109 109),Z2991,Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4097,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1190,Z2223,Z3463⟩,⟨(R u65 Z443 65),Z1369,Z2623,Z3733⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R Z1631 u16 16) u31 31),Z2794,Z3900⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z3086,Z4007⟩⟩,⟨⟨⟨Z288,(R Z4129 u109 109),Z288,Z288⟩,(R Z1230 u96 96),(R (R Z2300 u47 47) u61 61),Z3536⟩,⟨(R u15 Z513 15),Z1411,Z2665,Z3791⟩,⟨(R u18 Z887 18),(R u39 Z1763 39),Z2898,(R Z3920 u76 76)⟩,⟨Z1052,(R u39 Z2021 39),Z3177,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4031,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1063,(R u112 Z2055 112),(R Z3198 u61 61)⟩,⟨⟨(R u39 Z304 39),Z4142,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1247,Z2337,Z3543⟩,⟨Z521,Z1429,Z2680,Z3803⟩,⟨(R u82 Z903 82),(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R Z2909 u119 119) u128 128),(R (R Z3925 u76 76) u96 96)⟩⟩,⟨⟨⟨Z113,(R Z4050 u96 96),Z113,Z113⟩,(R u82 Z1107 82),Z2117,(R u63 Z3269 63)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4158,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1285,(R u112 (R u111 Z2466 111) 112),Z3613⟩,⟨(R u15 Z622 15),(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨Z938,Z1850,(R Z2962 u123 123),Z3945⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z4072 u96 96),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3375⟩,⟨Z406,(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),Z3683⟩,⟨Z671,Z1536,Z2767,Z3880⟩,⟨(R u18 Z971 18),(R u34 Z1912 34),Z2998,Z3984⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4117 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1199,Z2233,Z3489⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),(R (R Z2642 u119 119) u123 123),Z3741⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2804,(R Z3907 u107 107)⟩,⟨Z1023,(R u39 Z1959 39),(R Z3093 u59 59),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4035 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1070,Z2064,Z3220⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4146,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1260,(R Z2355 u48 48),Z3572⟩,⟨(R u15 Z531 15),Z1452,Z2690,Z3809⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z2920,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),(R u34 Z2128 34),Z3318⟩,⟨⟨(R Z374 u16 16),Z4162,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u18 Z1293 18),(R (R u112 Z2487 112) u128 128),Z3617⟩,⟨(R u15 Z631 15),Z1502,Z2733,Z3849⟩,⟨Z950,(R u39 Z1866 39),Z2966,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4076 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1177 u95 95) u119 119),Z2174,Z3432⟩,⟨(R u1 Z420 1),(R u82 Z1334 82),(R u98 (R u82 Z2586 82) 98),Z3706⟩,⟨Z718,(R Z1548 u96 96),Z2781,Z3884⟩,⟨(R u18 Z982 18),(R u34 Z1924 34),Z3007,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z4121 u107 107),(R Z268 u2 2),(R Z268 u2 2)⟩,Z1212,(R u112 Z2266 112),Z3496⟩,⟨(R Z484 u2 2),Z1397,(R (R Z2646 u119 119) u123 123),Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2875,Z3912⟩,⟨Z1037,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3112,Z4016⟩⟩⟩,⟨⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u18 Z1077 18),Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z317 15),Z4150,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1268,(R u112 Z2370 112),Z3578⟩,⟨Z575,(R (R Z1471 u31 31) u61 61),Z2694,Z3826⟩,⟨Z917,(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u98 Z2145 98),Z3327⟩,⟨⟨Z392,Z4166,Z392,Z392⟩,(R u18 Z1305 18),Z2512,Z3632⟩,⟨Z637,Z1510,(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨Z960,Z1877,Z2977,Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4083 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R (R Z2193 u47 47) u59 59),Z3452⟩,⟨(R u65 Z437 65),(R (R Z1364 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨Z722,(R Z1628 u31 31),Z2788,Z3896⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),Z3016,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z276,(R Z4126 u109 109),Z276,Z276⟩,Z1224,Z2294,Z3517⟩,⟨(R (R Z506 u66 66) u76 76),Z1404,Z2654,Z3786⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R Z2883 u55 55),Z3916⟩,⟨Z1046,(R u39 Z2014 39),(R (R Z3119 u123 123) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z2089,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z332,Z4154,Z332,Z332⟩,Z1277,(R Z2380 u109 109),Z3593⟩,⟨Z618,Z1481,Z2699,Z3833⟩,⟨Z934,(R u98 Z1837 98),Z2958,Z3941⟩⟩,⟨⟨⟨Z146,(R Z4065 u96 96),Z146,Z146⟩,Z1141,(R u98 Z2154 98),Z3337⟩,⟨Z402,(R u82 Z1319 82),(R Z2538 u97 97),Z3670⟩,⟨(R (R Z666 u79 79) u109 109),Z1532,Z2755,Z3868⟩,⟨Z964,Z1905,Z2992,Z3960⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4099,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1191,Z2226,Z3464⟩,⟨(R u65 Z446 65),Z1370,Z2624,Z3735⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 (R u1 Z1663 1) 34),Z2795,Z3901⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),Z3087,Z4008⟩⟩,⟨⟨⟨Z293,(R Z4130 u109 109),Z293,Z293⟩,(R Z1234 u96 96),(R (R Z2302 u47 47) u61 61),Z3538⟩,⟨Z515,Z1412,Z2670,Z3792⟩,⟨(R u18 Z898 18),(R u39 Z1764 39),Z2901,(R Z3921 u76 76)⟩,⟨Z1053,(R u112 Z2051 112),Z3191,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,Z2056,(R Z3199 u61 61)⟩,⟨⟨Z306,Z4143,Z306,Z306⟩,Z1248,Z2339,Z3553⟩,⟨Z522,(R (R Z1441 u76 76) u96 96),Z2681,Z3805⟩,⟨(R u82 Z906 82),Z1799,(R (R Z2910 u119 119) u128 128),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1108 82),(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,Z1286,(R u112 (R u111 Z2468 111) 112),Z3614⟩,⟨Z626,(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3841⟩,⟨Z941,Z1852,(R Z2963 u125 125),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4073 u96 96),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1156,(R u98 Z2163 98),Z3399⟩,⟨(R u1 Z411 1),(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3684⟩,⟨(R Z694 u16 16),Z1545,Z2768,Z3881⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z3001,Z3985⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4118 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1200,Z2239,Z3491⟩,⟨Z455,(R (R Z1392 u95 95) u123 123),(R Z2643 u119 119),Z3742⟩,⟨(R u112 Z818 112),(R u98 Z1735 98),Z2805,(R Z3908 u109 109)⟩,⟨Z1025,(R u39 Z1965 39),(R Z3094 u59 59),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1072,Z2065,Z3221⟩,⟨⟨(R u39 Z310 39),Z4147,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1262,(R u112 Z2367 112),Z3574⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1453,Z2691,Z3813⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3321⟩,⟨⟨(R Z375 u16 16),Z4163,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u18 Z1296 18),Z2488,Z3618⟩,⟨(R u15 Z632 15),Z1503,Z2736,Z3854⟩,⟨Z951,(R u39 Z1867 39),Z2969,Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4077 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1179 u95 95) u119 119),Z2179,Z3437⟩,⟨(R u1 Z421 1),Z1341,(R u98 (R u82 Z2587 82) 98),Z3716⟩,⟨Z719,(R Z1552 u96 96),Z2782,Z3885⟩,⟨(R u18 Z983 18),Z1929,Z3010,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4122 u107 107),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1214,(R (R Z2273 u76 76) u107 107),Z3500⟩,⟨Z491,Z1400,Z2647,Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2879,Z3913⟩,⟨Z1038,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3113,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4043,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1081 18),Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4151,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1271,(R u112 Z2371 112),Z3579⟩,⟨(R Z587 u16 16),(R (R Z1473 u31 31) u61 61),Z2695,Z3829⟩,⟨Z922,(R u98 Z1828 98),Z2946,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R u98 Z2148 98),Z3328⟩,⟨⟨Z395,Z4167,Z395,Z395⟩,(R u18 Z1306 18),Z2513,Z3637⟩,⟨Z638,Z1513,(R Z2751 u125 125),Z3863⟩,⟨Z961,Z1888,Z2978,Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4093,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1184,(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨Z723,(R (R Z1629 u16 16) u31 31),Z2789,Z3898⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),Z3017,Z4005⟩⟩,⟨⟨⟨Z281,(R Z4127 u109 109),Z281,Z281⟩,Z1227,(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨(R (R Z509 u66 66) u76 76),Z1406,Z2656,Z3787⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1751 39),(R Z2884 u55 55),Z3917⟩,⟨Z1048,(R u39 Z2017 39),(R (R Z3120 u123 123) u128 128),(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),Z2100,(R u63 Z3265 63)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4155,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1280,(R u112 (R u111 Z2462 111) 112),Z3594⟩,⟨(R u15 Z619 15),Z1490,Z2700,Z3835⟩,⟨Z935,(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨Z159,(R (R Z4068 u96 96) u107 107),Z159,Z159⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3339⟩,⟨Z403,(R u82 Z1322 82),(R Z2539 u97 97),Z3677⟩,⟨(R (R Z667 u79 79) u109 109),Z1533,Z2756,Z3873⟩,⟨Z966,(R u34 Z1906 34),Z2994,Z3981⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4101,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1192,Z2227,Z3465⟩,⟨(R u65 Z447 65),Z1381,Z2630,Z3737⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2799,Z3902⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),Z3088,Z4009⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4131 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,Z2329,Z3539⟩,⟨(R u15 Z517 15),Z1413,Z2673,Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1765 39),Z2904,(R Z3922 u76 76)⟩,⟨Z1057,(R u112 Z2052 112),Z3194,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1065,(R u112 Z2057 112),(R Z3200 u61 61)⟩,⟨⟨(R u39 Z307 39),Z4144,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1256,Z2348,Z3559⟩,⟨(R u15 Z525 15),(R (R Z1446 u76 76) u96 96),Z2682,Z3806⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R Z2911 u128 128),(R (R Z3929 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4054 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1109 82),(R u34 Z2122 34),(R u63 Z3273 63)⟩,⟨⟨Z356,Z4160,Z356,Z356⟩,Z1288,(R u112 (R u111 Z2470 111) 112),Z3615⟩,⟨Z628,Z1500,(R (R Z2726 u55 55) u61 61),Z3842⟩,⟨Z948,(R u39 Z1854 39),(R (R Z2964 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨Z194,(R Z4074 u96 96),Z194,Z194⟩,Z1161,Z2166,Z3415⟩,⟨(R u1 Z414 1),(R u82 Z1331 82),(R u98 (R u82 Z2577 82) 98),Z3686⟩,⟨(R Z695 u16 16),Z1546,Z2773,Z3882⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z3003,Z3986⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4119 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,Z2243,Z3493⟩,⟨Z460,(R (R Z1393 u95 95) u123 123),(R Z2644 u123 123),Z3756⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u98 Z1736 98),Z2859,Z3910⟩,⟨Z1027,(R u39 Z1971 39),(R Z3096 u59 59),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4039 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1074,Z2068,Z3222⟩,⟨⟨(R u15 Z314 15),Z4148,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1264,(R u112 Z2368 112),Z3575⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),(R (R Z1469 u31 31) u61 61),Z2692,Z3817⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),(R (R Z2934 u59 59) u61 61),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),(R u34 Z2134 34),Z3323⟩,⟨⟨Z383,Z4164,Z383,Z383⟩,(R u18 Z1299 18),Z2499,Z3619⟩,⟨(R u15 Z633 15),Z1504,(R (R Z2747 u119 119) u125 125),Z3858⟩,⟨Z952,(R u39 Z1868 39),Z2971,Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4078 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1180 u95 95) u119 119),Z2185,Z3439⟩,⟨(R u1 Z423 1),Z1355,Z2594,Z3718⟩,⟨Z720,Z1617,Z2783,Z3886⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z3013,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4123 u107 107),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1215,Z2283,Z3505⟩,⟨Z492,Z1401,Z2652,Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R Z2880 u55 55),Z3914⟩,⟨Z1039,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3117,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1083 18),Z2080,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4152,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1273,Z2374,Z3589⟩,⟨(R Z588 u16 16),Z1478,Z2696,Z3830⟩,⟨Z924,(R u98 Z1829 98),Z2947,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u98 Z2151 98),Z3333⟩,⟨Z400,(R u18 Z1308 18),Z2525,Z3639⟩,⟨Z650,Z1515,(R (R Z2752 u119 119) u125 125),Z3864⟩,⟨Z962,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2990,Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4095,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1187,(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨(R u65 Z441 65),(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨(R u15 Z735 15),(R (R Z1630 u16 16) u31 31),Z2793,Z3899⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),Z3071,Z4006⟩⟩,⟨⟨⟨Z287,(R Z4128 u109 109),Z287,Z287⟩,(R Z1229 u96 96),(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨Z512,Z1407,Z2664,Z3789⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1752 39),Z2897,(R Z3918 u76 76)⟩,⟨Z1051,(R u39 Z2018 39),(R (R Z3122 u123 123) u128 128),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1095 18),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u63 Z3266 63)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4156,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1282,(R u112 (R u111 Z2463 111) 112),Z3595⟩,⟨(R u15 Z620 15),(R (R Z1495 u95 95) u125 125),Z2707,Z3837⟩,⟨Z936,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z3943⟩⟩,⟨⟨⟨Z174,(R (R Z4069 u96 96) u109 109),Z174,Z174⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3341⟩,⟨Z404,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3680⟩,⟨(R (R Z668 u79 79) u109 109),Z1534,Z2757,Z3874⟩,⟨Z967,(R u34 Z1910 34),Z2995,Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4114 u107 107) u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1196,Z2231,Z3467⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),Z2636,Z3738⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2800,(R Z3903 u96 96)⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z3091,Z4010⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4132 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1236,Z2335,Z3540⟩,⟨(R u15 Z518 15),Z1414,Z2678,Z3795⟩,⟨(R u82 Z901 82),(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z2906 u119 119) u128 128),(R Z3923 u76 76)⟩,⟨Z1058,Z2053,Z3195,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
