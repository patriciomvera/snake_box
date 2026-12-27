import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136354475212896) (lf 141838208024582) (lf 141838208024582)) (lf 1035927981531660455) (lf 126458200129735) (lf 58830449360938)) (node (lf 774704907479523466) (lf 25841342136334) (lf 6510223433) (lf 13724936101522781667380)) (node (lf 954862087250813074) (lf 1482805) (lf 53332287348821) (lf 3309861)) (node (lf 102264984453258) (lf 136901614182553) (lf 123710025212121) (lf 126454038577176))) (node (node (lf 13355786375) (lf 12416524425) (lf 15638143177) (lf 8389501005)) (node (lf 96216999387271) (lf 3288719405) (lf 133604958691475) (lf 66528306077785)) (node (lf 118207768879251) (lf 31339772796951) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 990878240020267148) (lf 102816283967642) (lf 194621209362531) (lf 100067235512366))) (node (node (lf 110512261243017) (lf 96218878664843) (lf 7315529805) (lf 7315726385)) (node (lf 114910844559497) (lf 106114751783057) (lf 14295916693) (lf 1121530463204868280)) (node (lf 396347555212083220) (lf 1515577) (lf 136903761928345) (lf 3309923)) (node (lf 123708011454617) (lf 68723839311901) (lf 131407277777095) (lf 117660227125306))) (node (node (lf 11476787339) (lf 7315267629) (lf 5436399631) (lf 134706483585203)) (node (lf 10403094675) (lf 63225878437907) (lf 122610110882003) (lf 1949918)) (node (lf 7969822190145161576596) (lf 94300641405253634983526424) (lf 123709890863261) (lf 105562780467216)) (node (lf 56628540153895) (lf 630857) (lf 66527500755017) (lf 1753174)))) (node (node (node (node (lf 9799024774) (lf 136354877866086) (lf 9799024774) (lf 9799024774)) (lf 3288670247) (lf 5436416071) (lf 130307900137643)) (node (lf 1140973579) (lf 97318524477583) (lf 123709085524113) (lf 136905641320629)) (node (lf 1677910023) (lf 4094107701) (lf 66526963769431) (lf 3326247)) (node (lf 88521223397525) (lf 9150418326558640242840) (lf 123710025179297) (lf 138548666662936))) (node (node (lf 11208417415) (lf 1400875) (lf 1663051) (lf 139104127639757)) (node (lf 95667109314694) (lf 4362477615) (lf 133055135768722) (lf 66528238960696)) (node (lf 118209782145171) (lf 30790016974870) (lf 123709622509769) (lf 3342663)) (node (lf 213014) (lf 102816283967642) (lf 16242229475) (lf 126455514972206))) (node (node (lf 1812045835) (lf 129204227498123) (lf 14832738507) (lf 7248609328)) (node (lf 7674638256168252850316) (lf 797232803100295312) (lf 16443482325) (lf 68727329235005)) (node (lf 119307280507029) (lf 35737953558569) (lf 1810525) (lf 3178869)) (node (lf 1008911880453062808) (lf 1581121) (lf 131407143526567) (lf 128655343566906))) (node (node (lf 13624500363) (lf 15906218155) (lf 5369282574) (lf 134156727763122)) (node (lf 12013723795) (lf 102816619602099) (lf 122610110881943) (lf 3227907)) (node (lf 1269787) (lf 106115288719529) (lf 1135030266232471756) (lf 126453501706256)) (node (lf 10847144907794660253702) (lf 1745101) (lf 136904835915977) (lf 133055269191766)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 7047159881) (lf 1071986469458493610)) (node (lf 3154255887) (lf 131403384971407) (lf 123159329702032) (lf 139104933028021)) (node (lf 3691175955) (lf 4279914871868140961812) (lf 66526426882073) (lf 3309867)) (node (lf 121506572230805) (lf 33539064487963) (lf 1013431976714764496) (lf 117658213859356))) (node (node (lf 1122313) (lf 32438747488267) (lf 129206375243915) (lf 138554371817676)) (node (lf 360314359609671688) (lf 35737416572945) (lf 6241820755) (lf 136905641238713)) (node (lf 963870386017198226) (lf 101717107957911) (lf 119311441666201) (lf 3162451)) (node (lf 88521223381137) (lf 35738222026781) (lf 57731273252903) (lf 117659958689846))) (node (node (lf 2885902347) (lf 129205167022219) (lf 15906513101) (lf 64329148424243)) (node (lf 1812111379) (lf 1466419) (lf 1761367) (lf 68726725247036)) (node (lf 101715094446217) (lf 66524279136281) (lf 53332555702301) (lf 3252619)) (node (lf 160532187676712) (lf 4362567728) (lf 1071984270166999206) (lf 117660629778496))) (node (node (lf 86321394720907) (lf 1062946280693907596) (lf 663629) (lf 68727597867123)) (node (lf 14161436819) (lf 133603213615283) (lf 122609976533143) (lf 3326211)) (node (lf 3959644179) (lf 136901614297257) (lf 1135028616360984732) (lf 138548129792016)) (node (lf 127005338443943) (lf 6912811079) (lf 136355080093864) (lf 1884262)))) (node (node (node (lf 4765048839) (lf 15637749927) (lf 13490512009) (lf 8389501035)) (node (lf 3154239495) (lf 1071953480082833550) (lf 1522263958689046546) (lf 1117027414004367540)) (node (lf 5838659591) (lf 12416622741) (lf 66526963769417) (lf 3211577)) (node (lf 720662262378037388) (lf 32989308665882) (lf 1013430876934635680) (lf 128653330300956))) (node (node (lf 110511187370119) (lf 10994520702001000833034) (lf 5436448843) (lf 16040943847)) (node (lf 114908697059465) (lf 106114751783085) (lf 7852499029) (lf 136905574121656)) (node (lf 31337759301641) (lf 101167352135846) (lf 136903762026649) (lf 3211609)) (node (lf 123705863938193) (lf 68723570860061) (lf 56631426072614) (lf 128655075131446))) (node (node (lf 10403029131) (lf 1417261) (lf 15906480269) (lf 63779392602162)) (node (lf 3422773267) (lf 63225878454323) (lf 48384350765126) (lf 16980541660)) (node (lf 119309428072601) (lf 35737953443865) (lf 12839492372788570325020) (lf 85771570872336)) (node (lf 12081004712) (lf 12953518256) (lf 1908841) (lf 128655746220096))) (node (node (lf 95118293082253) (lf 216198623455920142) (lf 6510223377) (lf 68727597867093)) (node (lf 99516071190675) (lf 133603213598867) (lf 972895731106496662) (lf 3178789)) (node (lf 102814874558603) (lf 136901614280857) (lf 53332488683600) (lf 105563317338136)) (node (lf 127005875364007) (lf 127008023060679) (lf 59930564976683) (lf 2064508))))) (node (node (node (node (node (lf 1138823) (lf 138553498501216) (lf 1138823) (lf 1138823)) (lf 1035923583082487942) (lf 117661167575174) (lf 131407546245347)) (node (lf 918828891648401546) (lf 97318524510375) (lf 5436416017) (lf 13724936103172250435636)) (node (lf 954862087519248530) (lf 3825639475) (lf 66526426882133) (lf 3326245)) (node (lf 1286173) (lf 7084382990303170461848) (lf 123710025212113) (lf 128653061865496))) (node (node (lf 10134610055) (lf 15637881001) (lf 14564270217) (lf 8389500973)) (node (lf 79174434898054) (lf 35737416622121) (lf 133605092909203) (lf 66528305946681)) (node (lf 100615582834823) (lf 31339772698647) (lf 123709622509781) (lf 3227973)) (node (lf 990879889489035404) (lf 12550815914) (lf 194621209395299) (lf 105564793733166))) (node (node (lf 900812294115631238) (lf 129204361732267) (lf 7315628109) (lf 7315529777)) (node (lf 6493974569610265067656) (lf 106114751766673) (lf 14832836821) (lf 2072701)) (node (lf 396347555212083208) (lf 35737953558581) (lf 8265118743802991411352) (lf 3342691)) (node (lf 123708011454609) (lf 68723570810909) (lf 131407277777063) (lf 1523770))) (node (node (lf 13624270987) (lf 7315365933) (lf 5033746447) (lf 133605898215603)) (node (lf 12013707411) (lf 11289668611578937106450) (lf 119311441748167) (lf 3162371)) (node (lf 7969822186296669536392) (lf 106115288719541) (lf 139103322218653) (lf 117657408552976)) (node (lf 30239724199943) (lf 178126521466952) (lf 66527500754985) (lf 123159664394326)))) (node (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 5973286983) (lf 131407411962027)) (node (lf 1140973575) (lf 131403519221927) (lf 123159329734856) (lf 139104664576213)) (node (lf 3691192343) (lf 7852204085) (lf 53332287348761) (lf 3162411)) (node (lf 88521223397517) (lf 9150449853405433495704) (lf 123710025113761) (lf 100066027552796))) (node (node (lf 13355901063) (lf 32438747504683) (lf 7181279307) (lf 139104127639725)) (node (lf 1187857) (lf 3288719377) (lf 133055269986450) (lf 66528238829624)) (node (lf 118209782145159) (lf 30790016876566) (lf 136904298930391) (lf 3162443)) (node (lf 213006) (lf 102816283967642) (lf 16242262243) (lf 136351119769646))) (node (node (lf 1812062219) (lf 102816082649227) (lf 15906480331) (lf 7248412720)) (node (lf 7674638256168252850312) (lf 864788446912544912) (lf 14832803989) (lf 68727262249052)) (node (lf 101715631349911) (lf 35737953558553) (lf 68725987057749) (lf 3277173)) (node (lf 1008911880453062800) (lf 35738222010417) (lf 127008828350631) (lf 133053390143546))) (node (node (lf 7453250302387237781643) (lf 11879686285) (lf 4966629390) (lf 1099011914909499570)) (node (lf 14161207443) (lf 100617462112403) (lf 119311441649815) (lf 3260675)) (node (lf 1946378259) (lf 106115288719513) (lf 1008927826794610844) (lf 128652524994576)) (node (lf 10847144912192706764806) (lf 14228750536) (lf 136904835915945) (lf 136353804124246)))) (node (node (node (node (lf 4764852231) (lf 136355683172466) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 14027399367) (lf 1062978719843958954)) (node (lf 3154239499) (lf 792729753094504590) (lf 1728595) (lf 136905641074869)) (node (lf 5838659603) (lf 12416622771) (lf 66526963769429) (lf 3277107)) (node (lf 121506572230797) (lf 33539064422427) (lf 1013431976714764448) (lf 1277980))) (node (node (lf 84122371432583) (lf 58827831894059) (lf 13691871370) (lf 138554371817644)) (node (lf 88520417992845) (lf 4362477609) (lf 7852433491) (lf 136905641107641)) (node (lf 963870386017198214) (lf 101717107859607) (lf 136903762043033) (lf 3277139)) (node (lf 106113677893785) (lf 68723839311931) (lf 57181517660230) (lf 1490998))) (node (node (lf 5033385995) (lf 837765199746654346) (lf 14027432077) (lf 63228563054643)) (node (lf 1812127763) (lf 32439284441139) (lf 48934106587207) (lf 139104664527069)) (node (lf 119307280490633) (lf 35737953542169) (lf 68725987057693) (lf 3187075)) (node (lf 1417385) (lf 4362534960) (lf 1044962122311188646) (lf 1572928))) (node (node (lf 95117487743115) (lf 1433647) (lf 6510223433) (lf 66528306159669)) (node (lf 46732801122323) (lf 102816619585683) (lf 999917878962176198) (lf 3350935)) (node (lf 3959644171) (lf 136901614297241) (lf 15101321431) (lf 85772107743256)) (node (lf 100616656707719) (lf 6912925767) (lf 128108541313192) (lf 1917034)))) (node (node (node (lf 9597689991) (lf 12416589993) (lf 14564335817) (lf 7315742797)) (node (lf 122887) (lf 1071952929991475342) (lf 1522279351851835410) (lf 1135041812513849524)) (node (lf 5838921751) (lf 16443187381) (lf 53332287234073) (lf 3277117)) (node (lf 8117288054694580748428) (lf 32989308600346) (lf 1859683) (lf 133051376877596))) (node (node (lf 92919001391241) (lf 10994736874783114616842) (lf 6241755211) (lf 16040943791)) (node (lf 114909770817679) (lf 97318524526737) (lf 14564368595) (lf 136905573990584)) (node (lf 48929945346057) (lf 101167352135830) (lf 136904298930377) (lf 3244381)) (node (lf 123708011454621) (lf 35738221977629) (lf 131407277777123) (lf 136351656640566))) (node (node (lf 11476770955) (lf 3288703019) (lf 8707854109071898132620) (lf 63228495937586)) (node (lf 5570256915) (lf 32439284424723) (lf 48384350765078) (lf 16980476124)) (node (lf 119309428007049) (lf 66524816023593) (lf 139103322218709) (lf 95667175669776)) (node (lf 1368103) (lf 12953518240) (lf 8121032807) (lf 133053792796736))) (node (node (lf 112710479126669) (lf 26391433527334) (lf 663569) (lf 68727597867061)) (node (lf 117108257235091) (lf 837769598330101906) (lf 999917878962077846) (lf 3195173)) (node (lf 85772310036618) (lf 106115288604825) (lf 6510313560) (lf 117657945423896)) (node (lf 127005338427527) (lf 118210990497927) (lf 59380809351242) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 1035927981128999046) (lf 126457260597382) (lf 131407546245291)) (node (lf 918828892453707914) (lf 97318524510351) (lf 6510223377) (lf 139104933028083)) (node (lf 1237015) (lf 4094074931) (lf 48934106603545) (lf 3162407)) (node (lf 33537051025421) (lf 9150449853405433594024) (lf 123710025212065) (lf 133051108442136))) (node (node (lf 11208351879) (lf 15637749897) (lf 15638012041) (lf 68726792233005)) (node (lf 95667176464522) (lf 3288719401) (lf 133055269994707) (lf 66527500640313)) (node (lf 118207768879239) (lf 30239992635415) (lf 136903762043093) (lf 3293509)) (node (lf 1812127759) (lf 12550815898) (lf 133606435250403) (lf 1425454))) (node (node (lf 900812294652502150) (lf 102815948431499) (lf 6241755149) (lf 7047094321)) (node (lf 7674566190327676371080) (lf 106114751733905) (lf 16443449557) (lf 68727329366109)) (node (lf 84122774184073) (lf 31339772813337) (lf 9150562459341049888920) (lf 3244397)) (node (lf 864779649611399312) (lf 68723570745373) (lf 128108608413863) (lf 123157785346106))) (node (node (lf 11476885643) (lf 11879686315) (lf 5369315398) (lf 134156727894226)) (node (lf 14161191059) (lf 11289920813158069854226) (lf 119311441748119) (lf 3187075)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 139103053717661) (lf 1179664)) (node (lf 56628540203047) (lf 1679561) (lf 8121032777) (lf 126458199326806)))) (node (node (node (node (lf 1006706695) (lf 133056611369066) (lf 1006706695) (lf 1006706695)) (lf 3825606697) (lf 7047028807) (lf 1071986469458690250)) (node (lf 3154255887) (lf 96218744414351) (lf 114912656949392) (lf 139104664576181)) (node (lf 5838675991) (lf 4094074901) (lf 66526426882121) (lf 3195179)) (node (lf 121506840682651) (lf 9150449853405299277976) (lf 123709890961569) (lf 102265050841116))) (node (node (lf 13356032135) (lf 58827026571307) (lf 7181262859) (lf 130307900154029)) (node (lf 216182128902242312) (lf 35737416605713) (lf 1744981) (lf 66527433523256)) (node (lf 819738705199775878) (lf 30239925518358) (lf 123709622509721) (lf 3293515)) (node (lf 180238) (lf 35738222026805) (lf 1892455) (lf 102266795671606))) (node (node (lf 2885804043) (lf 129205167055019) (lf 13758980237) (lf 6979977264)) (node (lf 7674638256168252833928) (lf 864788446912512144) (lf 16443416725) (lf 68727262249020)) (node (lf 119307817394327) (lf 66524816023607) (lf 53332555767837) (lf 3309941)) (node (lf 1008911880453030032) (lf 35738154893360) (lf 131407143297191) (lf 136351925076026))) (node (node (lf 15944059559947) (lf 15906250925) (lf 1712209) (lf 133605831098546)) (node (lf 12013756563) (lf 133602945179827) (lf 122609976631495) (lf 3285391)) (node (lf 1946378251) (lf 136902151184567) (lf 1135030266232471708) (lf 133050571571216)) (node (lf 100617059377319) (lf 1630279) (lf 136904835670185) (lf 138552827412566)))) (node (node (node (node (lf 2617434119) (lf 138554706460786) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 14564270279) (lf 1071985919098699946)) (node (lf 122891) (lf 1071953480082866342) (lf 63227757764691) (lf 139104664330421)) (node (lf 47832446984211) (lf 12148170901) (lf 53332287332377) (lf 3309875)) (node (lf 88521223348365) (lf 32439015923739) (lf 1013431976714698912) (lf 123155772080156))) (node (node (lf 92918464454791) (lf 58827026554891) (lf 15705137290) (lf 130307833036972)) (node (lf 114908697059469) (lf 3288670225) (lf 6241853525) (lf 136904835801273)) (node (lf 963870385950048390) (lf 100617327796375) (lf 136904298930389) (lf 3342675)) (node (lf 123705863938201) (lf 68723570860085) (lf 57181517660198) (lf 123157516910646))) (node (node (lf 5033517067) (lf 1053937981860438154) (lf 15906611405) (lf 63779392733266)) (node (lf 3422740499) (lf 63225610018867) (lf 48934106587159) (lf 139104597410012)) (node (lf 119309428007061) (lf 66524816023605) (lf 68725718556701) (lf 3219847)) (node (lf 1482921) (lf 106115288670369) (lf 1071984270166769830) (lf 123158187999296))) (node (node (lf 95118293049483) (lf 26941189349391) (lf 663625) (lf 68727329415253)) (node (lf 10182981059645553156114) (lf 133603213631667) (lf 8191327264458147414166) (lf 3178773)) (node (lf 10404224881745549475850) (lf 106115288703129) (lf 15034212566) (lf 100065759117336)) (node (lf 127005875314855) (lf 6912794631) (lf 136355079848104) (lf 1982578)))) (node (node (node (lf 10134560903) (lf 11879653513) (lf 15638077641) (lf 68726792478797)) (node (lf 385039) (lf 1450033) (lf 133605092925651) (lf 1135043461982617780)) (node (lf 47832446984199) (lf 16443154581) (lf 66526963769369) (lf 3350935)) (node (lf 990879889489084564) (lf 32438948806682) (lf 63229100089443) (lf 136349911810076))) (node (node (lf 110511187435657) (lf 10994736881380184383498) (lf 7315497035) (lf 16040911023)) (node (lf 114908697043081) (lf 106114751783081) (lf 14832804051) (lf 1121530463204868280)) (node (lf 48932092846103) (lf 101167352037526) (lf 123709622395033) (lf 3318163)) (node (lf 106113677861009) (lf 68723839311925) (lf 128108608643271) (lf 138550679928886))) (node (node (lf 13624254603) (lf 4094009387) (lf 5436432455) (lf 134706483716307)) (node (lf 5570453523) (lf 63225878470707) (lf 48384350666774) (lf 139104597410012)) (node (lf 6789122479188201341064) (lf 66524816023577) (lf 123709890928797) (lf 100065222246416)) (node (lf 30239724216359) (lf 12953452704) (lf 7047274569) (lf 136352327729216))) (node (node (lf 112711552868493) (lf 26391433527310) (lf 6510223437) (lf 66528305913909)) (node (lf 99516339658901) (lf 1089971177462849682) (lf 999917328870719638) (lf 3227941)) (node (lf 102265051635858) (lf 136902151184553) (lf 6510313552) (lf 1245208)) (node (lf 127005875298439) (lf 127007083520135) (lf 59380809351210) (lf 128657893703776))))) (node (node (node (node (node (lf 1204363) (lf 133056342933606) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 1646665) (lf 130307900334251)) (node (lf 1171471) (lf 131403519221931) (lf 123709085556881) (lf 136905641320661)) (node (lf 1677910035) (lf 7852171315) (lf 53332287348809) (lf 3211559)) (node (lf 51131384569883) (lf 9150449853405433594008) (lf 123710025179345) (lf 136349643374616))) (node (node (lf 13355835527) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 13429788191944845393964)) (node (lf 95667176464518) (lf 35737416622097) (lf 117661972979858) (lf 66528238960728)) (node (lf 118209782161559) (lf 30790016974886) (lf 119311441764505) (lf 3342661)) (node (lf 1745010702) (lf 12550750362) (lf 15705358563) (lf 123156980039726))) (node (node (lf 1138699) (lf 129205167038635) (lf 14027432139) (lf 7248609360)) (node (lf 7674638247921714299016) (lf 864788446912544936) (lf 14564368533) (lf 68727329366077)) (node (lf 101715094462613) (lf 66524279136309) (lf 9150593986187708924056) (lf 3285391)) (node (lf 1008894837687255184) (lf 95509714816837451367415836) (lf 131407143526599) (lf 126456320278586))) (node (node (lf 13624369291) (lf 11611234445) (lf 5369315342) (lf 134156727894194)) (node (lf 10403111059) (lf 11289920815357093109778) (lf 122610110881991) (lf 3195139)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 139103053652125) (lf 123154966773776)) (node (lf 10846928735012546469894) (lf 1745097) (lf 8121032745) (lf 128657222615126)))) (node (node (node (node (lf 1543626759) (lf 136355146301546) (lf 1543626759) (lf 1543626759)) (lf 3288670217) (lf 5973352521) (lf 1071986469458690218)) (node (lf 139279) (lf 131403384971431) (lf 123159329734800) (lf 139104933028053)) (node (lf 47832447000599) (lf 7852236853) (lf 48934106505241) (lf 3244331)) (node (lf 86322065875085) (lf 1531963) (lf 123709890896033) (lf 105563585773596))) (node (node (lf 7305658333200028598407) (lf 58827831877675) (lf 1486246156249423882) (lf 139104127393965)) (node (lf 360314359609671692) (lf 4362477613) (lf 5973385299) (lf 136905641238745)) (node (lf 963853893275631750) (lf 101717107957927) (lf 136903762043081) (lf 3342667)) (node (lf 1745010702) (lf 35738222026797) (lf 57731273482279) (lf 105565330604086))) (node (node (lf 5033287691) (lf 129204361715851) (lf 14832771277) (lf 1990771)) (node (lf 1204243) (lf 864788446778294416) (lf 9003002018649834406036) (lf 68727262117948)) (node (lf 101715631349909) (lf 66524279136297) (lf 68725987057741) (lf 3342709)) (node (lf 368681) (lf 4362567736) (lf 1071984270166999238) (lf 138550948364346))) (node (node (lf 24740957921293) (lf 15906218125) (lf 6510223437) (lf 2007157)) (node (lf 14161240211) (lf 102816485367955) (lf 122609976631447) (lf 3293443)) (node (lf 3959660571) (lf 101717107875993) (lf 1135030266232406172) (lf 136349106503696)) (node (lf 96218610196615) (lf 5839069255) (lf 136355080093896) (lf 1835104)))) (node (node (node (node (lf 4764917767) (lf 138555109113976) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 15638012103) (lf 1941613)) (node (lf 3154239499) (lf 1071953480082866318) (lf 63227757748243) (lf 1135043461982863540)) (node (lf 3691175943) (lf 16443154611) (lf 66526426865689) (lf 3326259)) (node (lf 121506572181645) (lf 32989308665898) (lf 1013431976446263456) (lf 126454307012636))) (node (node (lf 92919001325703) (lf 58827831861259) (lf 1679437) (lf 138554371571884)) (node (lf 88520417992841) (lf 4362477585) (lf 7852466261) (lf 136905574121688)) (node (lf 1253401) (lf 828762948696850582) (lf 123709622493337) (lf 3178841)) (node (lf 106113677893777) (lf 68723570860077) (lf 57181517430822) (lf 126456051843126))) (node (node (lf 9597722763) (lf 1053944578930204810) (lf 14832738445) (lf 63779392733234)) (node (lf 5570224147) (lf 32439150206995) (lf 48934106488855) (lf 16980541676)) (node (lf 101715631349897) (lf 66524279119897) (lf 68725718491165) (lf 83572547584016)) (node (lf 1482925) (lf 106115221553312) (lf 1071983720075411622) (lf 126456722931776))) (node (node (lf 112711552835723) (lf 26941189316623) (lf 794705) (lf 68727329415221)) (node (lf 86321931657363) (lf 133602945163411) (lf 999917878962176150) (lf 3244315)) (node (lf 102814874558611) (lf 136902151184565) (lf 1843297) (lf 102264782405656)) (node (lf 100617059360903) (lf 12027736550504451858438) (lf 1925227) (lf 2031736)))) (node (node (node (lf 11208302727) (lf 15637815465) (lf 14027399305) (lf 68726792478765)) (node (lf 96216999387275) (lf 35737416622125) (lf 118211795902611) (lf 2039929)) (node (lf 100615582834835) (lf 1499191) (lf 66526426767385) (lf 3178821)) (node (lf 990879889489084556) (lf 102816351084699) (lf 194620672491619) (lf 138548935098396))) (node (node (lf 110512261177481) (lf 102816082665643) (lf 6241787981) (lf 131407344877742)) (node (lf 97317584773257) (lf 97318524493969) (lf 16443416787) (lf 136904768684216)) (node (lf 252215324504653832) (lf 100617260679318) (lf 136904298930329) (lf 3162467)) (node (lf 123705863905425) (lf 68723839311917) (lf 128108608643239) (lf 105565599039546))) (node (node (lf 10403045515) (lf 4094042157) (lf 5436432399) (lf 134706483716275)) (node (lf 10134659219) (lf 63225610002451) (lf 47834259308566) (lf 1958111)) (node (lf 7969714099905612644488) (lf 66524279021593) (lf 139103322218701) (lf 102264245534736)) (node (lf 56628003282983) (lf 106115221553312) (lf 7047274537) (lf 138551351017536))) (node (node (lf 112711552966797) (lf 26391433494542) (lf 5436448785) (lf 13724918087124272185396)) (node (lf 117108525703317) (lf 1089973376486105234) (lf 1777753) (lf 3260709)) (node (lf 102265051635850) (lf 136902151184537) (lf 6510280784) (lf 123155503644696)) (node (lf 819750800968704134) (lf 127008023044231) (lf 59380809154602) (lf 133055940280416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20663b382ab0f4d 0x1e8e15582b70f45 0x1e8c3ad82a90ec1 0x206e23b84648f47) (w 0x200240ec7a30c99 0x1e0240fc7fb0bb6 0x208e2ed88218a3a 0x208640488210ff5)) (q (w 0xf4a412c1690749 0x16942e74827856e 0x20ae29883ea9053 0x1da2416c5db0d4d) (w 0x85419d482f890a 0xcea419c33f1063 0x8642fa48358682 0x20e622d83ea906f))) (q (q (w 0x1bf43a2c7510e89 0x1d14391483b8c4e 0xa6a313c3e30c4e 0x79413d4745849a) (w 0x20fe11483a6907b 0x21060d5827d02d2 0x210e09181f70679 0xe8a422c169074d)) (q (w 0xaa41e9484785ea 0xf3c1d887929093 0x2136082833a9097 0x9f2427c12509f5) (w 0x14242bf48518466 0x2156352864c90a7 0x2242bc3d30afe 0xd34193485985f2)))) (q (q (q (w 0x21761d983cc90b7 0x1b3242fc31b0d39 0x1922430c67b076a 0x13ea431c2a50bce) (w 0x80a432c4130836 0x1ab2433c02d07f2 0x18c30848698bb6 0x173427d486b852e)) (q (w 0x20940d5486d8dc2 0x21c608581ac90df 0x1b5a439c31305f5 0xecc1e7487584d2) (w 0x6cc0da87d490ef 0x21ee0fc85d090f3 0x1afa43ec5330d7d 0x1a14334487f8a7e))) (q (q (w 0x220e1ba81d89103 0x5dc442c1790011 0xf6a444c7c3110f 0x1bcc393488b86d6) (w 0x223e38183e3111b 0x22462af855b07d5 0x224e36d826d07b9 0x20aa44ac37b1105)) (q (w 0x7e414a482b8a4e 0x5fc003817c912f 0x5fe168839882fb 0xa5a44cc0e70269) (w 0xae41ee489b8482 0x227e0fc833e913b 0x1ed43d885090f75 0x228e29986ba9143))))) (q (q (q (q (w 0x2002452c21903b1 0x229e3da87d5069a 0x74438c87550df5 0x22a615c81d88e33) (w 0x1bfc17386ed0e25 0x1c4e38f83e28ddb 0x1c0a455c37b03b1 0xa6a379c1d10de6)) (q (w 0xcbc004870380be 0x8fc1d383a301da 0x22be34286ba915b 0x22a2458c5730dc1) (w 0x9941d148a9857a 0x1a2445248b387b2 0xe8a452c6bb0d7e 0x2245ac3a500ca))) (q (q (w 0x1e9e3d388b78496 0x184245cc24d0529 0x20ec0e848bb849a 0x22f634286669077) (w 0x1ada45fc5a50c1d 0x7041ed48c18d0a 0x1752462c36b1187 0xa6a463c1f90c7a)) (q (w 0xec43cf48c983f2 0xec43cb48cb8766 0x92c14d48cd8f8e 0x23462ed85b6919f) (w 0xe9a1b0c71906c1 0x1c0e36f824b0e06 0x38426581910205 0x1c662ce87fc8323)))) (q (q (q (w 0x13da469c3150205 0x1e5a46ac527093e 0xe8a46bc7c702de 0xbcc19d48d985d2) (w 0x114431b48db823e 0x237e119839a91bb 0x7541c348e18772 0x75c1c443878716)) (q (w 0xa9c1e9438b83a6 0x16c03080c291c7 0x239e0f287f091cb 0xc4c1d248e98f66) (w 0x23b63a986e291d7 0x23be0e880010df2 0x1aaa116c22d046a 0x8cc14048f18a3a))) (q (q (w 0x23d6263810291e7 0x23de407834d0fb1 0x247cc2d1066d 0x1962371c6e50dc6) (w 0x99412b46e58ce2 0xd2c1a6878691f7 0x1f3411987aa91fb 0x24060f2828091ff)) (q (w 0x16e2481c35111e1 0x19c30a490583ca 0x18c30a490780ca 0xd341e9490980c2) (w 0x243633786d49217 0x1932487c66f0db1 0x131434c4911890a 0x245608583289227)))))) (q (q (q (q (q (w 0xc5c36c491786a2 0x246e04687669233 0xe6248ec213052d 0x185c36d491f85ba) (w 0x248e0f283269243 0x1cc2492c4c90db5 0x19bc35547318ea6 0x24a62ec85b2924f)) (q (w 0x1b62395c7530e55 0xa74325492b8d1e 0x24be30c86d0925b 0x192a498c3510fb9) (w 0x176c35449338c32 0xa401684fc926b 0x24e626183ea926f 0xfaa49dc1d7059d))) (q (q (w 0x14a41f5493d898a 0x14ec1f5493f8a46 0x250e168833e9283 0xfaa4a2c1d30719) (w 0xc6c34d4947897a 0x1aaa4a4c6b70d7e 0x74c165494b8a22 0x16743ec42cb859a)) (q (w 0x176435f42cd8fae 0x253e1898382929b 0x1adc35d82230be5 0x254e10f86be92a3) (w 0x80a2d7c5af0c91 0xcfc4aac33b042a 0x256614e83de92af 0xf8c00088ed0e3d)))) (q (q (q (w 0x18f431d85a68e3f 0xb4c16d88ee91db 0xf6c10d838892b7 0xbd419f495d87ba) (w 0x165c227859292bf 0xf941f4854512c3 0x259617a83aa92c7 0x7424b3c36907b5)) (q (w 0x106c2c9488f911e 0xfc1f549698b2a 0x25ae20a8402807f 0x15b62b683e90add) (w 0xe922b7c4850afd 0x20ac427496d85ea 0x25be2648664909f 0x25c62f6852f0d6d))) (q (q (w 0x25ce35b82230d75 0x1e863d0808d0eb9 0x31a376c6ed03a1 0x22fa22bc44f08ae) (w 0x5a40d448bf8c72 0x25de08681a892eb 0xcea4bcc2f50cd9 0x19c4355497b85d6)) (q (w 0x107420985d492fb 0x260629584f692ff 0x1a624c1c3c1079d 0x12324c2c3170cc2) (w 0xf9c2c885930372 0x18642fd498787d2 0x8420c80449313 0x26360d983da9317))))) (q (q (q (q (w 0x263e29e853707d5 0x7624a0c5351281 0x7ec0f880090482 0x264e18b83a29323) (w 0x6a24cac08f0355 0x1474356499782de 0x6c02249998bb6 0xa6a4cdc0cd0192)) (q (w 0x2740d5491d923a 0x267e17a8666933b 0x26862ee84810c8d 0x15f24d1c4770c95) (w 0x11dc32349a588ee 0x26a604781ac934f 0x6a24d5c3410651 0x9444b249ad8236))) (q (q (w 0x26be239857e92cb 0x13724d8c2130405 0x154c2bd49b387e6 0x26de0b48976936b) (w 0x7cc4dcc36f0679 0x1c9e39383e29377 0x6b24dec5db0b65 0x176c4d349bf810e)) (q (w 0x270e12888589383 0x6b24e2c1bf0b2d 0x101427949c78236 0x272e1dc86d09393) (w 0x2736279802b09ed 0xac19e49c99392 0xdc435f49cf805a 0x274e295895093a3)))) (q (q (q (w 0x80a4eac52b0b21 0xce419d89d78052 0xcec0ea89d693b3 0x185c4d349d78672) (w 0x27761f984d893b7 0x277e22a84510b21 0x191a4f0c3510d59 0x86c19e49e388da)) (q (w 0x279e1b4833893cb 0xcfa4f4c0eb0675 0x1afa4f5c5d70056 0x17ac2e889ed842a) (w 0x27c60fa85d093df 0x27ce34482ed0ccd 0xf8a4fac6390dc1 0x46c19447238e46))) (q (q (w 0x1744016840293ef 0x175a4fdc5cf13f3 0x1b5241bc5cf106e 0x14ac4e449fd8d0a) (w 0x28061f684f893ff 0x15e2501c5491349 0x8642f94a0588ee 0x1b3a504c6bf140f)) (q (w 0xbb43344a0b8cde 0x1c941f14a0d8d12 0x19b418b869c8e4b 0x22343844a0f8cca) (w 0xfcc2d9470987c6 0x2432508c5db111b 0xd741e7490d8a92 0x285613086269427))))))) (q (q (q (q (q (q (w 0x119a50bc6850dad 0x23c2344a19811e 0x22362ec888c9437 0x272250ec6210c8d) (w 0x1a42194a1f8a46 0x2872510c60f0c1a 0x1b144164a2388ee 0x15f2362ca051382)) (q (w 0x130c2cb4a258a92 0x224436a4a278b2a 0x206e1f9881a9453 0x11a2515c5d90d4d) (w 0x414516c4fb07da 0xf4a518c1ad145f 0x23c5184a338696 0xcec01483389463))) (q (q (w 0x28de1b686ba946b 0x1e8a469c0e311a5 0x15cc4ea4a398792 0x235609088d493ab) (w 0x261a4ddc1231375 0x1bbc00049878aba 0x1bc637880008ddf 0x2373c6e70001)) (q (w 0x1bac00046e98dd2 0x1bae37c81d08003 0x74237cc6fb03a1 0x1bfc0e846fb8dfa) (w 0x74638081d08dfb 0x1cfa1f1c72107c5 0x1d4c38246ff8ea6 0x1c163a9870a8e03)))) (q (q (q (w 0x1b9a385c7550e19 0x1d5437c46e78eaa 0xf8e3aa83e28df3 0x1bea374c7510dd1) (w 0x1d4439146fb8ea2 0x63a380008e1b 0x1cb237ec7470df9 0x1cf437747218e7a)) (q (w 0x1c8e39e87248ddf 0x1bc238bc71d0e2d 0x12fc4c246f18e3a 0x1c9622886348e3b) (w 0x1cb628685030e45 0x3c400483ff094d 0x1cfe19888728e7b 0x1b343a3c3cb0d51))) (q (q (w 0x7c10147518c92 0x1d561d883ce8ea7 0x3c4333498586ba 0x103c4474a3b894e) (w 0x17842f1888e881f 0x28fe1dc86ce947b 0x255a520c06504a9 0xe92521c00501d6)) (q (w 0x18fc3704a4582f6 0x29263778714948f 0x25ba525c10d1351 0x12fc336496f897a) (w 0x44c3784a4d8cce 0x1bca527c1ad0232 0x11ec3254a51877e 0x295607584a694a7))))) (q (q (q (q (w 0xcf252bc69d0cd1 0x6e42ca4a5983fa 0xf6a52dc561090e 0x18412a4a5d8682) (w 0x2986378873494bf 0xe32531c6850db1 0x29964af833b03ea 0x1b6a533c3510d55)) (q (w 0x157c36d4a6988a2 0x29b62df833894d7 0xf4241ac2d11069 0x4ac0044a6f9472) (w 0x128c27e4a718252 0x29d61ff84fc94e7 0x6a253bc29d07b9 0x18643654a798216))) (q (q (w 0x29f630c864694f7 0x191a4ffc57313fd 0x185c4964a7f8c2e 0x2a0e30b860c9503) (w 0x2a1630a82690c6d 0x22543c10509f5 0x19bc32a4a89804a 0x2a3624685909517)) (q (w 0x136a0d3c08f034d 0x18643664a8f8926 0x2a4e0b789949523 0x2a563118621111d) (w 0x11a254bc29d0c99 0x4340d64a9987e6 0xd0433786ba9537 0x3c45214a9d8d9e)))) (q (q (q (w 0x2a7e1b5898c9487 0x2a860cf80e10201 0x9c27e4aa38346 0x2a9e2a486da954b) (w 0xfaa1fbc01307ed 0x26e22b2c5650ace 0x19c436549b983ea 0x193410686a89553)) (q (w 0x3ac2544aab8bce 0xe92556c4fb09e6 0xfe42e74aaf862e 0x119c1fb84649563) (w 0x117622e85b287ef 0x283a414c6391051 0x16943064ab38b4a 0xf4255bc639156b))) (q (q (w 0xc2c3404ab9853a 0x12743324abb8d5a 0x2aec3534abd8d16 0x2afe48786aa9577) (w 0x199a560c12709f5 0x10ec2324ac38d1a 0x3c3784ac5887e 0x2b1e2348465009e)) (q (w 0x1562564c4770afd 0x12622acc70d0e76 0x1c3632b865501ba 0x11a4232804f085d) (w 0x29d60958a748e77 0x2852565c1050351 0x176c323864d0886 0x16cc1f684fa942b)))))) (q (q (q (q (q (w 0x110c21d85fa959b 0x2b461fc84f2959f 0x58a569c67114f5 0x105c2e84ad591a6) (w 0x217c4eb4ad78bae 0x112451049d78d3a 0x1b5a56cc5a5156a 0xffc27d4adb8cbe)) (q (w 0x2b7e1fd83ea95bb 0x944570c179074d 0x24b649683dc95c7 0x2176159835b10b9) (w 0x1362572c3b307a1 0x1a8c36744d98926 0x24b630c892c95cf 0x2a541ad82b30799))) (q (q (w 0x1b44367867b0cf2 0x2bae12383a695d3 0x2ab250ec4711439 0x2ab2576c3e70826) (w 0x1962577c3e707f2 0x29dc3264af18926 0x2bd608281ac95e7 0x40a57bc2f50671)) (q (w 0x37e0b2816701be 0x1ae257cc341079d 0x1c3c11d4afb8cde 0xfec27d46fb8df6) (w 0x2bfe1b683d895fb 0x17442e7802d03fd 0xcf418982fe9603 0x13fc35d4b03867e)))) (q (q (q (w 0x2c1e1a083d2960b 0x2c2624b811309bd 0x2c2e297852507d5 0x2b72558c5e91561) (w 0x14e41f54b0d8256 0xdfc1ef45398a82 0x2c462a7857c961f 0x1aea589c4c91291)) (q (w 0x18ac36d4b158d36 0x2c6631483ea962f 0x1afa58dc4ff1591 0x4ec0d64b1d86fe) (w 0x18bc36d4b1f8162 0x85419981fe9643 0xcce27d85d30052 0x2c8e34883670d71))) (q (q (w 0x1b6a592c6910db1 0x3b417e4b278c52 0x2cae1d18b29874e 0x2522596c6390b51) (w 0x1cba597c3e7083a 0x1cec04a809b0de2 0x2cc61f98b0908d2 0xcfa541c4291505)) (q (w 0x2cd60948b3385e6 0x13e259bc3670d75 0xba41d24b398926 0x2cf659383ea9677) (w 0x275259fc5eb13a1 0x1a6a5a0c4470892 0x2c9a5a1c5f303aa 0x11dc53e4b459122))))) (q (q (q (q (w 0x2d2630b8aa6968f 0x173a5a5c5731559 0x1a2459b4b4d89ce 0xbd412383a2966f) (w 0x2d4657c833a969f 0x29625a9c6170dad 0x13643324a598246 0x1a24178866889b3)) (q (w 0x2d5e1de83ce96ab 0x276251dca3b0cc9 0x87c2f94b5985ea 0x2d76134825296b7) (w 0x2d7e1f3868f12a1 0x195432d83070d05 0x2d8631586d6860f 0x1ada495c92b07d5))) (q (q (w 0xd0435e4b63883a 0x19bc36046bd8cde 0x2d9633886ce8d83 0x1bca5b3c3e70ad5) (w 0x16d25b4c2af0566 0x6aa5b5c5e303c2 0xa743244b6d82d2 0x2dbe35c83d90bb2)) (q (w 0xf6a5b8c1b707b5 0x1d3433f4b7386da 0xb0c44a4b758e46 0x2dd25bbc3db07ba) (w 0x13da5bac30f096e 0x19925bcc4a30252 0x2df624e8b7b8d0e 0x2dd63688b750d95)))) (q (q (q (w 0x1d324a3c449128d 0x12ec2544b7f8e46 0x173c21088369703 0x17ac1c086be9707) (w 0x2e1e10981fe970b 0xf4a5c4c3e90c69 0x19162bf86ad0c8a 0xe925c5c5db0c99)) (q (w 0x224459e4b8d90b2 0x2e3e34886ba967b 0x165c2ca853b1121 0x2e4e31486d49723) (w 0x1afa5cac68d0db1 0x9b436b4b9786fa 0x2e6e18d86d69733 0x1a6a5cec29d07b1))) (q (q (w 0x2e8635c8b9f898a 0x2a525d1c4770c99 0x20a5d2c67b0cf2 0x25343264ba7889a) (w 0x2ea62ec864c929b 0x1aa25d5c5a5106d 0x1c1411e4bad914e 0x92c1d34baf8dd6)) (q (w 0x2ece29684fa9763 0x225dac35d0f75 0x169430a4bb780ca 0x2eee11482969773) (w 0x2a525dec4790af9 0x1bc25dfc5e50bce 0x2d5a5e0c17102e6 0xc2c3674b5786aa)))))))) (q (q (q (q (q (q (q (w 0x1baa5e1c3bd079e 0xfaa5e2c29f0546 0xf3a5e3c5610aba 0x7425e4c3ad06a6) (w 0x2e1a14fc29f0546 0x1992144c0250512 0xa62151c4c50976 0x9341d34b878142)) (q (w 0x2f362d282a29797 0xa6a5e7c4bb094d 0x174247dc29911f6 0x12ec52a4bd183e2) (w 0x2f4e17883a294ab 0x2f56307844b0865 0x2dfc55d4bd78c2a 0xb141bd83de9577))) (q (q (w 0x2f661ba83da96ff 0xe925edc2c307b9 0x3840d14bdd85f2 0x9b436d4bdf833e) (w 0x2f8e10c820497c3 0x2a1655a85a51509 0xa5255ac02709f5 0x3b41d14be583e2)) (q (w 0xaac13e4be7874e 0x229c299877e97d3 0x76c13f4beb8696 0x2c4e58986b697db) (w 0x2d0e4a48b4312a1 0x13ea5f7c31705f9 0x3a40044bf19702 0x199418b82fa97e7)))) (q (q (q (w 0x187c3664bf58cda 0x2fde20a84048c3f 0x23ba5fcc4fd09ee 0xadc5724bfb84ba) (w 0x2ffe0fc833c97fb 0x173c2eb821903fd 0x300e1d883d09803 0x18325f5cbeb0f69)) (q (w 0xcea5aec61516ba 0x80c0ea821505fe 0x11542b54c059606 0x302636c86d7180f) (w 0xc9a605c2ab0ebd 0xc5c36b4c0d85ba 0x28ce1548a32981f 0x3046210841709f5))) (q (q (w 0x2fda609c09104fd 0x2fde27e84f7004e 0xe94302871d0dad 0x9c2eb4c15874e) (w 0x19c43544c17804a 0x306e1fc84fa9833 0x13da60ec2a904f9 0xed41cb4c1f8a8e)) (q (w 0x76c4a14c2185a6 0x308e2e282029287 0x7aa612c27103b1 0x1fd2613c6e70e0e) (w 0x1bc4774c298b3a 0x167432b406d80da 0x30ae342899e80df 0x28ea616c6290dad))))) (q (q (q (q (w 0xa8c3428c2d1616 0x30be5b081d8985b 0x30b435d89730626 0x1852616c6850cce) (w 0x28ea225c60f0896 0x2440d64c3189c2 0x307456487d49867 0x21c43bf4c1d89fe)) (q (w 0x14ac60e4c358f6a 0x3076151809d1476 0x1e9261bc47b0c99 0x8a412683d9183a) (w 0x75417d821f0d6a 0x199407884210be6 0x2740d64c1d8cce 0x1dfc61dc10b1873))) (q (q (w 0x9fa61ec9a70f6a 0x11ec3b34c3f83ca 0x7541d382fa9883 0x108433380f10be6) (w 0x2b2461a4c438cca 0x72261ac4ff010e 0x30d4017800915c6 0x14ac29984e509c6)) (q (w 0x75417d82a31476 0x30d6333866501e2 0x6aa622c2a907a1 0xa8c51d4c47810e) (w 0x10c40d1817a9893 0x185c3098449089a 0x112c31d87a5187a 0x312429585330202)))) (q (q (q (w 0x89450385d9186a 0x3c40ea8c4307b2 0x1ad42f9821f0cce 0xa8c21083eb183a) (w 0x2744e34c1d8cca 0x30f604e8466986b 0x1ed2621c9230f49 0x2b243fd4c499592)) (q (w 0x1b8431d8c491886 0xd0451d852b09c2 0x19941688c1d0d72 0x307615184ff0cce) (w 0xa8c3328c3113e9 0x19c2194c1d983a 0x91c2258615074e 0x21cc4b9831303b2))) (q (q (w 0x307433380f10d76 0x100c6004c318cca 0x1e92621c4330006 0x31360b48c4b933a) (w 0x16442cb818d0ae1 0x21cc62683a6989f 0x76443982470c76 0x3c44b986bb0626)) (q (w 0x30c460e86670cca 0x30c623b8466983b 0x1c42628c3b3072d 0x315611c8c538dde) (w 0xa5c149863d0409 0xa5402f8a8898af 0xe9c5f38a89852e 0x12a262dc23f18b3)))))) (q (q (q (q (q (w 0x11ec4994c5d897a 0x1b5c264869898bf 0x217a631c6db18c3 0xe12632c667149a) (w 0x319e10a8313065e 0x175a634cad70805 0x3bc3344c6b8b4a 0x86c10a829498db)) (q (w 0x18ac6308b1698df 0x31c625e84a698c3 0x18d2492c9250d31 0x1b6436b8c7388aa) (w 0x18d263bc87518eb 0x90c47d4c7984d2 0x18ac3074c7b8536 0xe9a63ec63b0486))) (q (q (w 0x18ec3704c7f847e 0x320e18983a29903 0x321610d82150525 0x199a34bc9250d2d) (w 0x14743b9492591da 0x14743be4c878f3a 0x1d0c2d04c898fee 0x114c0d14c8b8de6)) (q (w 0x2fe2646c5610b2a 0x321462b4c8f8946 0x32160fb833e98af 0x1752648c63b17ad) (w 0x12a460f4c938c72 0x1fe260fc3e507d2 0x203264ac7930aa6 0x19c43b64c978ce2)))) (q (q (q (w 0x25842b84c998ee2 0x16743db4c9b8b26 0x32c2298084993b 0x9941d34c9f8186) (w 0x59447a815c9943 0x1b5c1268c7291eb 0x9346484c738db2 0x1d1631d87449923)) (q (w 0x328e1f283e70ae1 0x25a2652cc950fdd 0xdf41ef4ca79946 0x31b66368bdc9953) (w 0x32ae2a484ff0b25 0x4b2656c573094d 0xa62657c4f7139a 0x2e1a658cc1703f6))) (q (q (w 0x12241f54cb383de 0x10742454cb5890e 0xa414c4cb788a2 0x32ee36f8cb98046) (w 0x32f619e833917e6 0x1aec65fc421140d 0xf9c5044cc18d72 0x2826660869b098a)) (q (w 0x834184843f081d 0x1b34365864704be 0xf94248440f8c92 0x1424355448f891e) (w 0x330e14183388923 0xc5c4c980650749 0x9a41368294998b 0x18412b4cc78dbe))))) (q (q (q (q (w 0x74c6378cc98532 0x1922665c21b042a 0x15cc5d94ccd8bb6 0x333e1be83d89767) (w 0x1012668c2330bf9 0x334e2548aad000a 0x1ad411184210be9 0x108420a882899ab)) (q (w 0x100c00284a699af 0x336e19e82fa99b3 0x60266ec5e907d5 0x16c0424cdf80ce) (w 0x106406580c7036e 0xdb419c4ce187ca 0x33962ce85b899c7 0x339e3e685110eed))) (q (q (w 0x33a63dd85110ee9 0x1dfa675c36d0d7d 0x2002676c5090a22 0x33be67687870a16) (w 0x33c63f1851d0ef5 0xaf4679c36907bd 0x33de07882fe99eb 0x16da67cc3170cc2)) (q (w 0xfa42464cfb87e6 0x33c43f54cfd87ce 0xc5c19c4cff99de 0x13dc67c833a9a03) (w 0x2322681c36d146e 0x7dc09748c98c7a 0x13cc20b89c89a0b 0x342615c83d89a0f)))) (q (q (q (w 0xbfa685c0610529 0x343619e833901d2 0xa4a687c46d0b21 0x1b72688c229010e) (w 0x344e1f4855b0c6a 0x13e268ac40509f5 0x4940b24d17880a 0x93c4354d19806e)) (q (w 0x342e685829890d7 0x1b6c02c84590105 0xa6268dc19d0346 0x192a68ec21f0432) (w 0xdfc4614d1f856e 0x13cc20b86be9a43 0x13fc35f8cfe9a47 0x169c0f881d89a4b))) (q (q (w 0xe9c1258bf29a4f 0x18f43704d29874a 0x34b61bf83da9a57 0x59401684190085) (w 0x24843254d2f89f6 0x248623b8a050a92 0x10a698c93f0b2d 0x9b43924d33803a)) (q (w 0x29562728a548e4b 0x2e9a62ec0ef18b9 0x18ec45d4ba780ba 0x34d60d98bd89177) (w 0x33c25bfc1bd16fd 0x6cc6964ced99da 0x2f9631e8be499e3 0x2bb2642c12b1909))))))) (q (q (q (q (q (q (w 0xf245f54aed8836 0x31860eb8c6097d7 0x348a435c63b10d5 0xc0534d238a5e) (w 0x1409940a5814a 0xbe463640a78262 0x4ce31c8a848263 0x2eaa542c63915b1)) (q (w 0xe2c1ec4ad98c72 0x293434e86669757 0x2a960118aa498db 0xf6a696c1f71605) (w 0x16944fc4d3786ee 0x98c44749f99052 0x34ee2ce85b49a73 0x2f8e01685c517c5))) (q (q (w 0x1dc269ec36307b1 0x9a412b4d3f88f2 0x7626a0c2951a16 0x111c2194d439a7a) (w 0x351e1b181d89a8b 0x141014d4986d2 0x28c14c4d4b85fe 0x8c19e4d4d9a16)) (q (w 0x35460fc8cc09a9f 0x226a9c0ef0cd9 0x354419e4d558482 0x35660328a889aaf) (w 0x356e2e88ad70be9 0x205a6aec47708d1 0x2a326afc80b0bb6 0x2a361f383e9097a)))) (q (q (q (w 0x4026b0c70703cd 0xee45b24d63899a 0x359e17683389acb 0x35a6307844b0c6d) (w 0x35ae40385db1025 0x35b640285db101d 0x22a26b7c2bd03b1 0x31a42eb4d7186c6)) (q (w 0x1fa433887ec98d3 0x35d625f84f69ae7 0x1126bbc0e702f5 0x6340e34d79884a) (w 0x35f607383a49af7 0x2364520ca410749 0x49c19d4d7f83ae 0x360e17a8c649b03))) (q (q (w 0x361663681f50b4d 0x24fa6c3c2690745 0x176c61b4d898ac2 0x120e2418a949b17) (w 0x36365ac821315ed 0x363e149832f0745 0xf626c8c2e903b1 0x1c6a6c9c8d90506)) (q (w 0xaf41ec471b8dfa 0xe9c033817a9b2b 0x18ec62c406797ce 0x5ac3784d97849a) (w 0x2cb43094d9982da 0xb146c84b2d8c22 0x5dc1d04d9b8586 0x2bdc014833a9b3b))))) (q (q (q (q (w 0x364419d4d9f85ea 0xb226d0c02903e6 0x317436c4da3836e 0x105449c4da58e3a) (w 0x5ea49cc4f709fa 0x2e2434c4da78ac6 0x17525c4cc7518c6 0x36a62d388ed07fe)) (q (w 0x353a6d5c31b1711 0x106c35f4d4f804a 0xba434d4dad883a 0x7dc14d4daf85ea) (w 0xeac073833a9b63 0x18ec30a4db385e6 0x1d1431d89089b6b 0x2e241368c629b6f))) (q (q (w 0x35a4136860e9b73 0x36f637c8d609b77 0xce26dfc1290675 0x7d46c84dc183f2) (w 0x31a26e1c33b067a 0x13944bc4dc583ea 0x372623684689b8f 0x1afa5d0cba119d5)) (q (w 0x1a9a5cfc6b9173e 0x372e54a8bbf0a1a 0x37361bd81c107bd 0xca26e7c1f918d1) (w 0xddc0ec4dd185ba 0xd9c1b881d89ba7 0x375e1c186ba9bab 0xcf26ecc6df1961)))) (q (q (q (w 0x2f9a6edc36f03da 0xda40ec4ddd847e 0x378604888509bbf 0x1e4a6f1c2eb0671) (w 0x379e0d58de582de 0x1fc26f4c6850d71 0x8146854deb8b3a 0x42c3bd4ded8012)) (q (w 0x1640414def8236 0x1f026f8c1a3033a 0x1ec26f9c777021a 0x1ec66f78775021a) (w 0x21426f7c2331079 0x46c1954df5813a 0x9ec0268bfa9bef 0x5bc53c4df984fe))) (q (q (w 0x37f6109829a9bf7 0x9fa6ffc2f11585 0xd2c1e74e01813a 0x381616d832c9c07) (w 0xe5c1cc80510475 0x382622c86369c0f 0x382e09081250011 0x225cbc5eb172d)) (q (w 0xcec0148cc51afa 0x331618b831b0672 0x30e2706c29d1c01 0x24c3774e0f820a) (w 0x2c163378b049c23 0x3092709c16f0731 0xb1a030c06100ae 0x18646684c258436)))))) (q (q (q (q (q (w 0x385e00382fa9c2b 0x324062821d058d 0x386616083dc858f 0xcbc14a4e1b8386) (w 0x9144234e1d8746 0x388617a86689c3f 0x1512711c0e909ed 0x75c4a24e25898a)) (q (w 0x389e3d881a8928b 0xa62714c1f9198d 0x2340d54e2b83de 0x38be2a587229c5b) (w 0x34e2528c3bd14a1 0x15f269cc64908fa 0x28442c4a15942a 0x1d3a718cd0b0532))) (q (q (w 0xafc0ec4e3396d2 0x11dc4994e358576 0x153c2a587269c6f 0xc2c719867e9c73) (w 0x26be28c89ae8cff 0x3432717c54f1c5d 0x19ec6454e3b8c9e 0x104c4fd4e3d8ce2)) (q (w 0x440f54e3f8b9e 0x7a2720c27b04fa 0x11dc42b4e43802a 0x174468e8d5a9c8b) (w 0x392612583a29c8f 0x1922725c1770011 0xfaa363c6a90d8e 0x1c047204e4d95ae)))) (q (q (q (w 0x7942da4e4f8dd6 0x394e1ad8a949ca3 0x3956375870103d1 0xa5a313c4430c4d) (w 0x39664848e57849e 0x2b5c2eb8c170805 0x144c28c8a949cb7 0x397e0fb82989cbb)) (q (w 0x2b9e1e78ae70af5 0x1aea730c1730dc5 0x18642fe4e638a7e 0x399e2a485989ccb) (w 0x165c2c9855d1969 0x39ae52d898f1cd3 0x39b61cc83210351 0x129a737c2b7186d))) (q (q (w 0x2ef2738c66d149a 0x39d63c88e738aa6 0x2eea73bc2130409 0x6cc1ee4bbb810e) (w 0x39ee04382989cf3 0xf7273eccc917c9 0x26ac1ec4e7f8376 0x3a060dd83da9357)) (q (w 0x1aea739ce730fc5 0x1aaa741c68906ee 0x45c3714e8599fe 0x3a261dc8e129d0f) (w 0x5940b380f70269 0x3a3649a87e49d17 0x6a4747c3910651 0x1a0e25986829d23))))) (q (q (q (q (w 0x2bc2380c7010dd5 0x32d42cc4af18cde 0x3a5629f868f1d27 0x32d2263c4c70345) (w 0x3a5e2c985950a6e 0x230a74cc29d07a5 0x2c940ec4e9b86ea 0x3a7e08b81ac9d3b)) (q (w 0x5c40b986e30132 0xf3c1e88e6d178a 0x2be61d98af89d43 0x3a867508343079d) (w 0xe6a751c2a915c9 0xc8c0d64ea582de 0xa040d2832c9d4f 0x39860b88e609d53))) (q (q (w 0x78c0ee8eab8dd6 0xe5c6108ea9076e 0x44474341e3873a 0x3a1e2d185b49843) (w 0x15e2756c1c307b9 0x8cc1cb45798a32 0x3ac61528ba49d5f 0x16542cb85611281)) (q (w 0x195c341865a9d67 0x1bfc3a7859f0d07 0x195a3a7c6eb0de6 0x1d040e8859f0ce6) (w 0x384604c8e108b3f 0x1d0275ac0f105f5 0x393275bc5a11c22 0x393631c85a50d16)))) (q (q (q (w 0x167a75cc09d0501 0x19cc0e8459f8dde 0x324c2d585d29d77 0x3afe2d28c689d7b) (w 0x1482727c2331c9d 0x184239cc3e30e72 0x1192760c26504da 0x1c9c21783f108e6)) (q (w 0x32e45f94ec38e5e 0x7e45ff83391a16 0x39962ce8e649d8b 0x3b1e66083171411) (w 0x196a65ecd0b1979 0xd0474c4ec98b3a 0x3b3667f8ac89d97 0x2d6a767c11f0011))) (q (q (w 0x2d6e4578de90842 0x37a453184210ac9 0x289436d4ed1915e 0x17cc21086ba944b) (w 0x100a591cb230d22 0x88c4f84ed38056 0x3b561768ac293e3 0x393276bc1db0b6d)) (q (w 0x12dc3404e4d8c52 0x672340c6a90d5a 0x150435f4ed981fa 0x39822a0c3730bd2) (w 0xa040d581ad002a 0x13fc4a64edb813a 0x9f2490c4771242 0x1d1c666494d813a))))))))) (q (q (q (q (q (q (q (q (w 0x7b468647478bb6 0x3b7e3488d0c9dbb 0x2504770c9871969 0xcf2771ca5b1d66) (w 0x6b40ed8ee5820a 0x6fc74b4ee78502 0x3ba65ed81d89d2f 0x1e6e3cd86710f3d)) (q (w 0x15d2173ca4905cd 0x20fc13e4a4989a2 0x3bae04689c6907f 0xcf411481db04f1) (w 0x6b40b48105074e 0x7dc65e42798356 0x2b861258ae09ddb 0x3872777cd910749))) (q (q (w 0x26fc14c4e1d847e 0x1ba437b81749de3 0x1bde6c883a282eb 0xe9a779c1691339) (w 0xa643d24ef584d2 0x21c0ed82771def 0x3641734277853a 0xb9e30c8d1e81b3)) (q (w 0x6aa68fcc390f49 0x1c6c1e34ef98f42 0x1c6e2d2844a878f 0x31a77dc62d0c21) (w 0xfcc4824efd807a 0xe8c11f8c4a9dff 0x3c0e1a186ea9e03 0x1e92782c2770659)))) (q (q (q (w 0x93468f4f0798fe 0x26c0ba4f09874e 0x198c60e4f0b812a 0x34fc2be4f0d8cc2) (w 0x3c3e652857c9a7f 0x25d277dc2471df5 0x3c4e1d28f11820a 0x24ca78ac5090af5)) (q (w 0x20944d64f17890a 0x328665083d89e33 0xf6278dc2190679 0x17ac2ea4f1d8426) (w 0x3c860c683a49e3f 0x150a791c9a90ecd 0x1aec35c84c30842 0x3c9615d82968a87))) (q (q (w 0x1ec461c4f27847e 0x2532795c7a51e53 0x27dc3ba4f2d853a 0x1dd2798ca9b1e5f) (w 0x1de25dac8fd176a 0x1ec247ec8fd1262 0x43461c493189a2 0xafc0f682989e67)) (q (w 0x7b44f282989e6b 0x2c9453182fc9e6f 0x1aea79cc177031a 0x20a79dc69106f2) (w 0x3dc12a81a10c52 0x1b6c17e8269000e 0x3a40b14f3d94c6 0x22bc34782fd11a6))))) (q (q (q (q (w 0x3cec01d838112e6 0x3cfe3428a3a8d1f 0x1a3e79d868f03b1 0x301e5318c07142d) (w 0x58a7a0cd990e4d 0x1dba7a1c03b0702 0xd940ec4f45811a 0x331436b4f4786de)) (q (w 0x3d2e7a3833a9e93 0x2ca279ecf3d0749 0xe8a594c1d704d2 0xd343ae4a419482) (w 0xd341e74f4d8ede 0x39161548e449e9f 0x3bd2553caa71349 0xaa44d14f519de6))) (q (q (w 0xbd477a8c629ea7 0x3d560e983a503b2 0x18527abc09d08d1 0x2f9c03382fd0cbe) (w 0x9f27acc6df0746 0x2743d28f5b8f46 0x31341d387a50452 0x3d7e26688d29ebb)) (q (w 0x32947b0c9a50fdd 0x26927b2c1b11ec7 0x1fb43c88f678aa6 0x3d767b28f5c9ed3) (w 0xe9a7b2c05f02f5 0x3a9c13f4f6b96da 0x274753c2a711c6 0x3dbe1a689829edb)))) (q (q (q (w 0xe9a1e3c25d078d 0x8a47ad4f3d9e7a 0x152479e8f390746 0x3cec0e5809d134a) (w 0x3d743d285750a66 0x3cf65de87609e73 0x1dbc7adc34d1091 0xd541e34f719d4e)) (q (w 0x238c1e8827d06b6 0x3dc43ae87bb054e 0x2740c187d30d86 0x3ce43d2838f0396) (w 0x3db43b343c79eba 0xf1c3da87d50f4a 0x26940c381aa878f 0x238e154809d07a2))) (q (q (w 0x361a3e8c7d10f22 0x3d6436b4f399652 0x3d0a7acc62b048e 0x5ec0ec812101c2) (w 0x3cec34788b5074a 0x3ce436d40e18a66 0xd0445789a50a92 0x3843e985331092)) (q (w 0x3863f781b10fa2 0x15362a8854d0e4d 0x21241a688e30f39 0x2f9c0bd468f8f66) (w 0xeec1e747d1874e 0x1f4c34787a48777 0xf1c0d880e10fde 0x38652487a51eba)))))) (q (q (q (q (q (w 0x13e443385c50be5 0x1a3e5f6833c878f 0x2741e9834104f1 0x219e707816284f3) (w 0x9e63d282a904f1 0x382471cd911e95 0x3722070c7d304f2 0x5bc0d5427987da)) (q (w 0x6b4082868e9493 0xb4442689968d1f 0x372604e868e909b 0x1a3a79cc1f51a19) (w 0x39845e24f438682 0xe4c13e4f5d8356 0x26543b34f718356 0xa9c57287f89ee7))) (q (q (w 0x1d9475387b29eeb 0x8641e34ea7813a 0x21f435d833d19f2 0x3a9c09383731b02) (w 0x15621e3c7a50a66 0xd0419e4ea78a26 0x11147534f7783b6 0x2bc4d7857d0afe)) (q (w 0x1fdc7ba86c308f2 0x3ddc1e94445854e 0x11143b24ea784fe 0x1e9404e87c3078e) (w 0x15d40e5818301c2 0x2746f343c78fde 0x1e947bac7c3088b 0xf1c0d880e11ef3)))) (q (q (q (w 0x46c3d940e18fa6 0x2abc35d43c78fc2 0x3dee6cf8008955f 0x67a7bec245074d) (w 0x140bd4f7f80f2 0x8a44a64f818006 0x3e165288e389f07 0x6027c3c31703b1)) (q (w 0x66a7c4c003000a 0x10c0b34f8b80f6 0x3e3e2b38b209f1b 0x203a7c8c2170679) (w 0x3d0c1e948ff91fe 0x2744204f43813a 0x21063d282a90f4a 0x3d2a7c9cf5b0f65))) (q (q (w 0x45c7ae4f4b85ea 0xeb404e8c391ee2 0x1e9475087c30f4a 0x13e2750c7b30f86) (w 0x33e410c801f1846 0x360435d833d02ca 0x3a84093837310fa 0x15d442087f70a66)) (q (w 0xbb46c040e181c2 0xe4c76d4c2386ca 0x2747b88bc50356 0x10e42174393875a) (w 0x8cc00b846b08d2 0x1cac76d8e6102e6 0xf441aa8bc50356 0xe4c04e83cf1872))))) (q (q (q (q (w 0x1e9442080e10f86 0x22d451a8008802f 0xe4e5df864c81c3 0x10be19d811f1ce1) (w 0x3712395c169035d 0x1aea420c6df0b4a 0x8542e84bbf9b5e 0x396a6d7c6df0446)) (q (w 0x1b7c5eb4dc58dbe 0x303e6078c6297af 0x3d2a72dc21b0709 0x11cc2bc4ea1969e) (w 0xde434486ba8af3 0x3d2e0f28cfa9db7 0x1afa7aec2f10749 0x85c3a949299252))) (q (q (w 0x199c07888728ea7 0x3ad43334f718cca 0x26ec4204f958cca 0x2b6e56d83a29083) (w 0xdbc7c8cf9102c9 0x5e00b87d29f2f 0x269a7ccc6890d71 0xf9456c4a839506)) (q (w 0x125624a871e9f37 0x214a7cec65f0d71 0x41468f4f9f88ee 0x2ce627f8b389f43) (w 0x7627d1c2290739 0x3e9e10f8fa584ca 0x8a42a48b251655 0x27423b827d0afa)))) (q (q (q (w 0x34ea7d4c3d9053a 0x379c3e14fab83ca 0x3ebe0d98f749f5b 0x3ec614e809d187d) (w 0x37d27d9c6711269 0x1e4a7dac3d9053a 0x214414e83dd0366 0xb741ce809d02de)) (q (w 0x5c3e187a50466 0x3ea27dbc7b30fe6 0x22545ce4fa986fe 0x8a46078b2904fa) (w 0x3ea45b683a7074a 0x3edc3d28017013a 0xdd47d28b2a9653 0x303e1ee83db06f6))) (q (q (w 0x6cc6074fa9802e 0x1d8c73a87ec981f 0x32545de87649ceb 0x5c6078fa9037a) (w 0x1fbc3fa8fb71652 0x303e1bf887c9653 0x32563e389350f99 0x38027d4c4a309f1)) (q (w 0x280c4494fb783b6 0xf6c1bd837503b2 0x3ee600b87a51f5e 0xc9a7ddc1d718e9) (w 0x57a473c7b311ce 0x7fc2128fbd8052 0x2c046ad8cd50bea 0x644168865f11ce))))))) (q (q (q (q (q (q (w 0x9b41d383a30dae 0xdd444a889304ca 0xf741a0837f06f6 0x239e3d286df07b6) (w 0x8742bf84ff10cd 0x290463a82c91ebe 0xf6423b87a50366 0x2ca47dc88e7037a)) (q (w 0x9b451248e7802e 0x5c1ec847711ce 0x1b6c5b68ef491cf 0x11dc04e857d0a92) (w 0x3ee43d288e7112a 0x13840b048e7802e 0xf6c00b4a2589de 0x16c42ea88049653))) (q (q (w 0x192c32685f90bb2 0x76c233846907da 0x27436f827f04fa 0x5c1ee829d08ee) (w 0x1e9400b8faf0f4a 0x3ee61bd83d88b63 0x26347dfcca51349 0x5c4738bd91156)) (q (w 0x99404e8f6a9f83 0x1e9400b83dd1f82 0x6cc7df45b18b62 0x16c600b88e70b62) (w 0x317a473cc411265 0x1fba7e0c7671032 0x2b546c045b18b62 0x1a3c3d24ad5824e)))) (q (q (q (w 0x7540eb82c89f87 0xf6414e8fc29f8b 0x16c400b836b013a 0x2747e145b18f4a) (w 0x6f41ed4fc38f4a 0x3da60938f689f8f 0x8a430886170c95 0x1b7c233827d0852)) (q (w 0x3f2e23b809d1f93 0x2ca400b8faf0f49 0x30f623b8c3c9653 0x5c3d28faf07b9) (w 0x3f3616181d89f5f 0x119a7e7cc3d0f49 0x10a404e8fcf1882 0xdd47e682c91d82))) (q (q (w 0x5c594837b0f4a 0x2ca62d886df1f5e 0xb2412380671d81 0x26341ed83d9037a) (w 0x2ca400b85b10dbe 0x3f2c6208fc89f5f 0xa7444182c3013a 0x16c43d28faf1cf2)) (q (w 0x26947b94fc9802e 0x329476083dd037a 0x5a436f8f5900ce 0x220c123837515d6) (w 0x5c2d88faf1f92 0x3f2c3f748839652 0x1d8a594c3d9053a 0x39ce3c887ed1ce6))))) (q (q (q (q (w 0x1e94441837b1651 0x3b3a2d8c0170b62 0x1d62441c33b146a 0x2ca6155875f02de) (w 0x15d40938fb70679 0xdac1ec829d0f4a 0x2a6200bc0170b62 0x16c63f187fb1882)) (q (w 0x31d27accf1d0679 0x5ea7b9c1d70d1a 0x265a7d7c3a5116a 0x2d344f74fc9820a) (w 0xb146a34b4d8dbe 0x3f2e1ee83db0586 0x309a7e8c1b717b5 0xaac326827f0bce))) (q (q (w 0x3f4e28e87cc984f 0xdb47eacc891591 0x3f5e2bb8273002e 0x37227ecc18d0db5) (w 0x3f761ec8fdb853a 0x14745644fd79fae 0x3f5e7eb87d29fbf 0x2ada7f0c367171d)) (q (w 0x205a7f1cbb904d2 0x15ea7f2c7890a3a 0x3fa62bb8fe7994a 0x1d927e9cfd30eed) (w 0x1e227f5c1d91fa2 0x154c3ce4fed9e66 0x1e2428587ec9fdf 0x3fae0558fea8a17)))) (q (q (q (w 0x30ca7f7cfef102d 0x2343ab4ff1821a 0x1d8a7f9c1ab12ee 0x32242bf4ff59c5a) (w 0x3fe67b387729fef 0xb147fdc1b707bd 0x87c57b8ba09ffb 0x3ffe1b481d50426)) (q (w 0x1d927f6cfed0fd9 0xaac13f50018122 0x119a801c7652002 0x132c0805001a002) (w 0x25b2802c199033e 0x367c19d812f01ce 0x12e455d500785ea 0x4026011895e9577))) (q (q (w 0x2fe2805cd9b13b1 0x403619e84fd005a 0x3e72807c5c90cd9 0x173427e50118b76) (w 0x13ac2e945cd867a 0x403e8078338a027 0x151a80ac2a3141d 0x13dc1fc85c70546)) (q (w 0x3b3280bc33109fa 0xaac4994ecd8aee 0x71a80dc4852033 0x40761ed83d9058a) (w 0x28dc35c852f0be5 0x2c6c675452f86da 0x33e469185f3203f 0x9cc1b689d90a5e)))))) (q (q (q (q (q (w 0x14be1e48fd713ea 0x40861ec826b0341 0x71a811c2c307b1 0xf6c81185692042) (w 0x13ec2a383e503b2 0x3e24095833d005a 0x409e2bb8fbea04b 0x682814cb1b09f5)) (q (w 0x40b6501902b9de6 0x1f8409b852f1fa9 0x170c675452f9e66 0xdb419d8ce314aa) (w 0x13942e1833ca05f 0x40bc67c8a370d72 0x13961b686e10c7e 0x40be67585c109e5))) (q (q (w 0x199481786af2025 0x173480783352022 0x1b841b684e50c7e 0x1d94644856e89cb) (w 0x34f46d183da8b9b 0xce42e48c6d03ae 0x634224806a9b47 0x40ac05282650ad2)) (q (w 0xf6c03a81b707b2 0x404812800903b2 0x4dc2bb8da305da 0x13947ba849d0946) (w 0x14bc1398f330fc2 0x2961e48fd70dc2 0x4ac00480752059 0x31946ef85c9067e)))) (q (q (q (w 0x174a6d1c3630202 0x1d41f5873d1822 0x6dc4cd473d80fe 0x113c1f285cd0586) (w 0x76439e902b0ad2 0x368c331832f0662 0x15dc05283630202 0x127425186e1026e)) (q (w 0x3ccc3f084e51eea 0x14bc13983c91fae 0x3f5c29786e10c7e 0x1732052c2730792) (w 0x409c1ed844f836e 0x1f8429784e5026e 0xf247eb82731e66 0x1a7426284f28e7b))) (q (q (w 0x405c63286690b8e 0x4dc2bb873d06c6 0x1f8429784e50dc2 0x9cc1e48fd71e66) (w 0xa8c4e4473d814a 0x1cf42d38a0f07ce 0x9cc29784e5014a 0xf247eb8f330fc2)) (q (w 0x139658d8b96814b 0x14be2e68ffd204d 0x2292272c36909ca 0xda40e989e71636) (w 0x33e452a8a368e7b 0x101458d84f29b47 0x4ac39e8da31a46 0x1cf61b483c91fae))))) (q (q (q (q (w 0x403410c8cf90d71 0x3f5c39e833b067a 0x139627283690792 0x1cf61628ffb2039) (w 0x29427283690a5d 0x29679981370fc2 0x1396407901b0edd 0x279a297cfe50a3a)) (q (w 0xf6267cc1d51b0a 0x2d3c6a489f51b1a 0x361617a8f129a47 0x360c6d1c5c90b4d) (w 0xbd419d895f06da 0x348c3708d851e27 0x3f5c13980a51b0b 0x5bc47040a58792))) (q (q (w 0x3ff661987629ff7 0x2bfa297c1370a5d 0xdb419e81db1c1a 0x33fc4be87e8a01f) (w 0x1e72808c7ed0fd6 0x404e3e688171d12 0xd044fa8bf92021 0xcf419f800501e2)) (q (w 0xf247eb85771606 0x3ccc0528e0f201e 0x408c0ec5011826e 0xf247eb89f4a02f) (w 0x1f946b9882ca03b 0xf62811c7eb19fe 0x408a812c3631c1a 0x4074101802d2052)))) (q (q (q (w 0x3f5c2bb82732022 0x294707900f0792 0x2b22808c1371e66 0x383c80790110a5e) (w 0x76c81290168a5f 0x3fba808ce0f067a 0x3f444d28ac90a3a 0x403c808836303b2)) (q (w 0x205a297c52f1c1e 0x154c6af44e589ca 0x403e35586ad0f36 0x40463cd882d0f2d) (w 0x405e3e782331021 0x403e2bd900f1fdd 0x202440788ff1cc9 0x3ce2811c8171026))) (q (q (w 0x290c27b4f3983aa 0x2340d68105180a 0x8646928ceb0ede 0x7541398d0d03e6) (w 0x1cf427f83691e72 0x14bc564851d06d2 0x4dc1e48fd70aee 0xba46bf452f814a)) (q (w 0x40966cd8afe9aff 0x1b846bf85c31741 0x40a619e89f506da 0x174a815cd9b07b1) (w 0x241ff8add19aa 0xe9c179832f048a 0x18c256ec169074a 0x40946714c1f983e)))))))) (q (q (q (q (q (q (q (w 0xf9c2108b14a04b 0x27641748ba10be6 0x32644164b1586da 0x1c7a816c76f105e) (w 0x11a421c902f80a6 0x6ac27d83ed08d6 0x27408281070212 0x146c28a84ff1872)) (q (w 0x40c609b857719fe 0xdb4814ce0f2051 0x40ce1e48fd704e6 0x27423b8a2f1871) (w 0x15dc8198a2f99fe 0x29409b83c91fae 0x40ce56484ff0a5e 0x9cc8198b152061))) (q (q (w 0x14bc05283c91fae 0x3ffc1ec40a59592 0x40c4819c3691fff 0x3f5c2978ac9014a) (w 0x6347c040a58792 0x171c55e85468a5f 0x40c627b84fd082a 0x151a5cccb9918e9)) (q (w 0x40d627b84fd082a 0x3c7619c8f1d13b1 0x40de27f88af1911 0x40dc81cc36d1911) (w 0x40de05281371592 0x33ac35d85c31dbd 0x203a76fc4ff0dc2 0x4dc76f8fd31f6a)))) (q (q (q (w 0x4dc81c851d13ea 0x2941e48fd71592 0xc5c17f4edfa06e 0x276400282fe9f6b) (w 0x1a4468682190406 0x28ba81ccceb0d76 0x40e2517c4ff0aee 0x2b2427f8a2f06da)) (q (w 0x4dc1e48fd704e6 0x28be76f9037014a 0x35d64898d750d31 0x76452183691ef5) (w 0x2d3c3058ed512f2 0xbd41d280650c7e 0x14bc0044a43908e 0x1b62297c6db07ba))) (q (q (w 0xe9a76fcd751272 0x9941368f7b9fb2 0x338c8128d91038e 0x2dcc5cb8ceb0b86) (w 0x369427b4b9795fe 0x9a41d183a70662 0x2e246318cff07b2 0x2b2427f8b971b72)) (q (w 0x9cc4fa86e11afe 0x2e5e1e48fd70aee 0x2baa7ecc2c52015 0x36440e38b17031a) (w 0x33ac10f89d91b36 0x402e1b68aff16e6 0xcec19e82131b21 0x383c6a4902587b2))))) (q (q (q (q (w 0x1b8431f900b18c2 0x9cc5cb8ac909fe 0x4dc1e48fd70aee 0x29681b80a5145e) (w 0x20b423e84811575 0x28be2ed857f0af6 0x2aee5a785a71b05 0x99413480ef0a5d)) (q (w 0x387c4238979074a 0x15bc3b8452f85ea 0xac275896a972f 0x25ae13682c889d7) (w 0x402e4078ffb0f39 0x1d643cc8de10f19 0x1dca6f0c57b0aa6 0x406c7fd875716e2))) (q (q (w 0x40de3bb87890f06 0xf6414e8de1172d 0x3f1c0529037131a 0x2e5e80e80a5206e) (w 0x192a4bdc11f12f5 0x49c69743938726 0x37860468ee69a5f 0x34c773c015184d)) (q (w 0x6ac0d6827f0462 0x23424282ab1bc2 0x1dba6f0c5ad063e 0x40ee7f79039977a) (w 0xbfc021831502c5 0x58426088d2a07b 0x40fe0938d8109ee 0x1b8461c85c31dc9)))) (q (q (q (w 0x3f5c5cb84ff19d6 0x406c3f650418792 0x1e0c80d8756a087 0x410c3b1501b8f12) (w 0x10c56a50438fce 0x7d469783f90366 0x13dc19e84fb093a 0x406c8218127161a)) (q (w 0x34be27f84e50a12 0x4116052901d206d 0x402e40b900b0f99 0x1e443f68ffb0f81) (w 0x40fc80585090fce 0x4114805c1bd131a 0x2941e48fd71a5e 0x410480e8b9709fe))) (q (q (w 0xfe4078903c9a5f 0x360458684fb09ee 0x406c2849043024e 0x139679c84ff09ca) (w 0x34bc272900b206d 0x2e5c27f901d2082 0x139605283c91fae 0x17645cbc2ab186d)) (q (w 0x1d5c2b784ff19d6 0x10944334d2f814a 0x1aec4ec85f31ebe 0x2b2427f8ceb131a) (w 0x10962728d2f04e6 0x1094433c21f15fd 0x109656484ff19d6 0x2dca697ca091a19)))))) (q (q (q (q (q (w 0xb447448773036e 0x1ddc3c4873d13b2 0x6f45b9473d8aee 0x29413984250e7a) (w 0xaac326442589ca 0x1e0439ec5db090a 0x2943c387572017 0xb40788c04a037)) (q (w 0x360427d84f7067a 0x263480d4c05824e 0x10967ba84e5084a 0xcf424e821715a9) (w 0x3a22272c12709ee 0x2dc43b9884d909a 0x109405287770f12 0x3432212c4251f8e))) (q (q (w 0x333256ac9d91a96 0x1dc43b58d4b8c32 0x325e30c8c96a037 0x201480ec6711521) (w 0x3b9a81bc80b100e 0x6ac13f817302e2 0x2341558485035a 0x10941b5877c9dcf)) (q (w 0x37848054425814a 0x1d5c3bb8ed10f0e 0x2942128a9f16e2 0x2345f68d0c884b) (w 0xa743ab8fc5084a 0x2a7c13983d916e2 0x1cf47734425814a 0x1e1c0ec8fd10eae)))) (q (q (q (w 0x10941b1836d06d2 0x29418f8a9f0eee 0x265c3c944259eea 0xa7478b875696e3) (w 0xdb41ed83d9036e 0xf247eb89f50f06 0x1b2a6f0c0a50f12 0x1dcc2a9857b160a)) (q (w 0x27d43c186191bc2 0x2943c483c91fae 0x371c4524b0586da 0x22cc19d90070b4e) (w 0xdb417a8af71a46 0x371c8198b149b8f 0x3f5c1398787160a 0x2c1621280a50792))) (q (q (w 0x27d44598d7f03b1 0x371e57b81f505ea 0x1094139836b2051 0x40ea6f0c3c91fae) (w 0x371c6f0898d1f8e 0x3f5c2128b0506d6 0x1fda6e3c2730792 0x8641ef814d19d6)) (q (w 0x2bdc5ac8d8d0676 0xdac6e3827305ea 0x2c525acc425160a 0x10941b582731ffe) (w 0x2c547f789a4962b 0x2c141b5898d16b2 0x2343474b059b8e 0x6dc14e8757162b))))) (q (q (q (q (w 0x7625acc3db07b2 0xbd46bf88b319f2 0x378656987849b8f 0x2d643b985531b8e) (w 0x3f5c13989f50f06 0x2c1434f84250792 0x36125acc0a50f12 0x10941e48fd704e6)) (q (w 0x6dc39e87569b8f 0x3fe4052878107b6 0x2c140528b590f12 0xfb423c846896b3) (w 0x6b427f810509f6 0x1e14338897d1d0a 0x9cc3ab808d1b0a 0xd04582869f0aee))) (q (q (w 0xf247eb842516b2 0x37826c2c0a50f12 0x3f443b985531b8e 0x3f5c4fa87831b0a) (w 0x7643c48b050792 0x2945ac836306d2 0x360c69185a68aa7 0x19542ce87829a47)) (q (w 0x13dc0b4849315d6 0x2740d681050356 0x19c44be8e8509fe 0x154c3c08d230f0a) (w 0xf247eb857704e6 0x1e24582869f084a 0xd8c1b481d90682 0x39d22a9c0a516b2)))) (q (q (q (w 0x3da419e886d1f8e 0x26347f484ff0a12 0x3f5c582855306d6 0x87c2e8486d8792) (w 0x3bcc5754b5983ea 0x27641748aeb83b2 0x154c1b5886d04e6 0x406c3b44d23884a)) (q (w 0xe9c0b481ab011a 0xf64815829d04ca 0x27641748d2303b2 0x10942a9836b04e6) (w 0x3d62436cb0510da 0x26347f485091ed2 0x21b4582855306d6 0x21b6242902c8aa7))) (q (q (w 0x142473949d98afe 0x2c1634f857713b2 0x3dea691c82f1265 0xf64164896b04ca) (w 0x2e226c2c3db038e 0xf247eb89f51242 0x24862a983d9053a 0x1e0480f873d0f0d)) (q (w 0x84c10f8af71242 0x1d5c6c281d503a6 0xf64052857704e6 0x2a9a052c4250aa6) (w 0x154c1ec827312d6 0x24864ba83a68e7b 0x33ac6318db90c0a 0x1b848128105029a))))))) (q (q (q (q (q (q (w 0x87c0e981d507b6 0x3f5c052821315ee 0x10941ec873d0792 0x3e0c1d140a58aa6) (w 0xf6414e80a51b36 0x9a455340a5884a 0x3d44631414d908e 0xdb41b481d9029a)) (q (w 0x10942a980a506c6 0x5360488be8814b 0x10a212c6711059 0x319239ec1651f22) (w 0x1125f4c33f0b92 0x32606180c9083e 0x38226bcc2251af1 0x9cc3d14d8584de))) (q (q (w 0x2ee631c8bb88f47 0x3df2498c31f1261 0x18e47f14dc782f2 0x21ee31e887a9bc3) (w 0x3bb2704c6df1e6d 0x17ac5a64e738dbe 0x27e631c89f8969b 0x230a6bec0e91af9)) (q (w 0x18f47624e7586f6 0x32f636f8cbc9d8b 0x1b62773c1d71ea9 0x104c6704eed8ab6) (w 0x2a3625d8a8c99c3 0x2e82735c1b11cd5 0x74c6f64ba186da 0x3bb63458eec9bdb)))) (q (q (q (w 0x364a20dc41b165d 0x18643b54b2f86c6 0x364e3268649090a 0x2a96552802717e1) (w 0x34f25f8c26903b1 0x9cc31f4ef39f8a 0x3d461f684269e6f 0x33ca7aac26504a9)) (q (w 0xd8c1ed42c5858a 0x3d666ef902499e7 0x377c19d8cf72019 0x3da630c87fc99ef) (w 0x19ec33c835f0905 0x1a9c35686490c9a 0x239e47387fc8907 0x3dee620881f0c99))) (q (q (w 0x3df63b388191629 0x3e461b581bd04e6 0x2947c88f330efd 0x1e527c8c0a50fc6) (w 0x4340b7877f10f2 0x23454d87889f8f 0x1dca7f1cc990ce2 0x1b327f4c7591fe2)) (q (w 0x3ffe30c8ad3030e 0x401e3b58ff10f05 0x3fa48038fff1fd9 0x1e027f6cfe31fe6) (w 0x27d4803c7691fe2 0x3f8e7f68fe3105a 0x3f8c3b68ff10f09 0xd7c03680ac9fc7))))) (q (q (q (q (w 0x4e4084810706ae 0x2341558ffd12fa 0x1fb43c887e90ec6 0x1faa036cfe30ef6) (w 0x2b63b787871fe2 0xeac673406d80da 0x8a40b4816f05a2 0x135413e8ff30cb2)) (q (w 0x19c404682ab035a 0x1dcc3c287890eae 0x3d047fa41398a22 0x3ff458f810908fe) (w 0x145c28f808d0556 0x4e43bd87910ec6 0x70c0e080ad00da 0x1f12036cf910376))) (q (q (w 0x6a40b4816f12da 0x6dc3b341398f2a 0x4340d68139011a 0x29403687e30efe) (w 0xbd40b787c489ab 0x6b4082833b0356 0x1d9c3ca808d0ef7 0x13541b581bd10f2)) (q (w 0x135603680a50792 0x6b4046896d0ebd 0x1fa44b68df28fd3 0x3fa47f9816902de) (w 0x13540dd81c30382 0x14443c4406d80da 0x1b603687e089ab 0x1f146bf8db907b1)))) (q (q (q (w 0xdac43c879502de 0x6b40d5810d0efe 0x9cc3f1809d0792 0x9a45c447e9814a) (w 0x3fd258fcc63074e 0x35fc58f81691fe6 0x1fa40e081c304e6 0x30cc3af4f4180da)) (q (w 0x3fcc7f4816f1be6 0x7047a08c338fc2 0x1b43f481bb0386 0x3d0605287ee8fd3) (w 0x3e460d68fc70355 0xa7413e8ccd1e89 0x8a45f8836907b2 0x401c7f98169074e))) (q (q (w 0x318c30b82731de6 0x27d43f082731de6 0x7040e1806d0fd2 0x70c0e08c331e82) (w 0x1fea3f4cf410376 0x3a12779c7fd13ea 0x19bc459834106d6 0xe940328c7704aa)) (q (w 0x22ce40082f5108e 0x6dc3bf810d0271 0x3e440468767037a 0xf2413988b30f8a) (w 0x2943f1806d0fd2 0x1f8c54d877e8273 0x1d9c6208a1a9167 0x2741f988b3037a)))))) (q (q (q (q (q (w 0x1f8c09c85f71de6 0x368c19f4139814a 0x9540bd80e70a5e 0xbd442383a500ca) (w 0x1b841398c330a5f 0x27d45218c329167 0x6ec0e181c11166 0x9cc3f486e10272)) (q (w 0x2442d8406d80da 0x265a09cc76713ea 0x152468745b1821a 0x1b41b68fdc8fd3) (w 0x8cc155876a80db 0x165c51385449167 0x1f2c428880c8a8b 0x2d94655897c9437))) (q (q (w 0x30ce2198b2c9537 0x2212655cce70f81 0x3672442c3a717ce 0x25f46af4d0f85e6) (w 0x25dc3c44d9d8d5a 0x25dc3c24da392fa 0x5a43558d731b46 0x13fc2b88d0f200a)) (q (w 0x258c2cb8595144e 0x289e1ed83630682 0x258e4b18ca70919 0x131e2ae84c70b25) (w 0x17e4383870b0479 0x9fc80081eb00aa 0x221c005809d04fa 0x176c4b18d0f200a)))) (q (q (q (w 0x11b4326864b0bce 0x9ac13280ad144e 0xc7c13982c904b2 0xa741b18369071e) (w 0x2943f783db07ba 0xda41ee8fcd00da 0x222c03683db06c6 0x11b41c941eb80da)) (q (w 0x339c28183b50b2e 0x1fe44be8a9b09fe 0xb0c05687e10fea 0xda41b1829d03b2) (w 0x1b41ed83dd0682 0x2b605287ef03d6 0xdac0f5c06d07b5 0x263c2cb40ad815a))) (q (q (w 0x75410f8ba08bf3 0x1b45b980ac8e17 0x13741f987f0815b 0x18ac5f886f69117) (w 0x393a4b1cc631b72 0x1ff433985e70bb6 0x9646308e850d5a 0x1ffc3e281d919fe)) (q (w 0x244c36c4a279002 0x1a645cc4a9b8b26 0x2a6c0ec8c610ab6 0xd041b5829d144e) (w 0xf744b1831f014a 0x1b467981eb06d2 0x2b60368b73015a 0x35220f5c06d12cd))))) (q (q (q (q (w 0x239a4b3c84704ca 0x200c0ec82c30272 0x10e43844139853a 0x8cc49985ff1c82) (w 0x11fc44747098c32 0x19ec33c85e70bca 0x1f244a584831266 0x1f343e78ce70ebe)) (q (w 0x1c22241c7c10eee 0x179c2ed85e50cf2 0x289e35686ab1abe 0x1e2454dc46d1265) (w 0x289c27f85110b2e 0x18642d78e149743 0x9ec5d088171012 0x144443445af8466))) (q (q (w 0x203c3c188051743 0x352c3f345af8b5e 0x16bc3f687eb0fca 0x218c4308c8a8b5f) (w 0x1dc2430c6191c2a 0x21442d688610122 0x1c8a645c8511e8a 0x17940e8839308fe)) (q (w 0x1ab433d86790bce 0x1dac3c185111296 0x322c40788110fce 0x120e241831f0b5e) (w 0x19e43b4847b0725 0x1ab435585db0cf6 0x1d5c6c587808b5f 0x1ab42d78d5e9917)))) (q (q (q (w 0x1d8c6c587e48b5f 0x16be64585af0a22 0x3d146d1c47b1531 0x1fac720c76f1012) (w 0xb0c24189f50b5e 0xa743278d4704b2 0xd8c1b589670272 0x1b41ee83db0682)) (q (w 0x4e605280ad03d6 0x120e676881f0d59 0x272c0e885570e45 0x1f9c28887828b5f) (w 0x211c7d283dc8fcf 0x252c3bb496799e6 0x19bc1a087c10f9a 0x7ac4b383dd1732))) (q (q (w 0x4e41ed836b015a 0x1f9c35540ad80da 0xd040568df5101e 0x19bc14e83db06d6) (w 0x4e403683dd1732 0x39044a58c8a815b 0x322c74687ea9917 0x9cc1648b610cde)) (q (w 0xd041b58fcd053a 0x1b467983db07ba 0x7ac09c80ad13ea 0x2b615e87a480db) (w 0x4e61b4806d07b2 0x7ae370863d0f49 0x22e60f6863b1171 0x2002645c2f30011)))))))))) (q (q (q (q (q (q (w 0x341419d4ceda072 0x330e6618db30672 0x200c3fe8d4b0ff5 0x330e6c88cc29a0b) (w 0xa7467f8ac91a09 0x26345828d049b67 0xf64160829d1b66 0x33ba582c06d0f4a)) (q (w 0x33b47f7856f0366 0x2c1440087eb0ede 0x1b43d283d90582 0x276667f89d8960b) (w 0xd044ec81b7201d 0x1ffa4ecc36b19fe 0xd044ec880312fa 0x21b24ecc36b19fe))) (q (q (w 0x15ec2bf8fef036e 0xdac67f89d91002 0x18f46ad49d9960a 0x16ac4ec8b0583f2) (w 0x276603687a50272 0x1fea37bc24d0ded 0x33b640187ff084a 0x1b43d28c8113b1)) (q (w 0x1e046a5878893b3 0x1fb46a587e499df 0x330a677ccef0a22 0x35aa682c2b907aa) (w 0x1e026d9c6ad1b3a 0x1e226fac7e50a22 0x35cc28887850ce2 0x36cc6fa85db0d52)))) (q (q (q (w 0x3414720c3d90682 0x27640e087a50272 0x34246614d0580da 0x21c6c74cc387b2) (w 0xf546a381ad047e 0x1fac3c3810d1986 0x4e403687a51a0a 0x1f1a661c9d90382)) (q (w 0x34163e487cf1a96 0x18646b985b10f11 0x40da6a3cccd105a 0x20426b9c80b0772) (w 0x33344168d47192e 0x1fb26a3d0111ae6 0x33bc3f344d589aa 0x3902677cd051a8e))) (q (q (w 0x1e72677ccef053a 0x1fac3c387cd0b62 0x6ec6618cef1a0b 0x1da24ecc9d90382) (w 0x33be46b8cc3932a 0x1dcc3c28d650f11 0x390664087a49a8f 0x1e924ecc9d900da)) (q (w 0x27644fa85ab160a 0x26f209cc13900da 0x1e144cb859d09ae 0x1dca4ecc5110ee6) (w 0x393e28887571526 0x339c28883b90ee5 0x1e441dc87c09d0b 0x33cc0ec47c19d0a))))) (q (q (q (q (w 0x3a3615c82bd1d0b 0x1e92779c63b0c1d 0x3a343d24f4580da 0x4e41ee813900da) (w 0x31b45978af68273 0xbd43d288ed1b06 0x22a43d24e8d8dc2 0x3f8e14586e09f8f)) (q (w 0xf5445482ed0672 0x3fa603681390f4a 0x3fb6400856f0edd 0x26d441781b70f2d) (w 0x120c6af8ff38afe 0x3fd667f86ad0bb6 0x15bc7f781b70edd 0x33fc7fa88010af6))) (q (q (w 0x29f43f4892e9fdf 0x135427f87c10fd3 0x135643485db0fce 0x1f1c3c085b10f2d) (w 0x135468245b18fca 0xdac7f781bb0b62 0x1e9464083d90682 0x4e47f4806d1d1a)) (q (w 0x1f142b7875e8273 0x202c7f987fa89ab 0x200c28487ec8f83 0x1e9469581389d1b) (w 0x2b24400413980da 0xf6c6b883dc9fd3 0x4e403687a51fdf 0x352e6a587fc8273)))) (q (q (q (w 0x3fce3fd88011006 0x1da27facb150edd 0x2c5480d4ffd962a 0x3fcc0e18ff51ffa) (w 0xa741ea87a5014a 0x157457683ea962b 0x3fd64b085970b26 0x1ffc401901d0ff9)) (q (w 0x19c440f86a89ffb 0x3ffc0d550019006 0x20143b48797011a 0x401e6b585db0d42) (w 0x401c3248c970d51 0x357c61b8770a00f 0x30da803d0072017 0x20026b5c76d1ad6))) (q (q (w 0x2baa800c7ff2002 0x291c7ee836306d2 0x307c1384aeb8f4a 0xe9c1d1818b0662) (w 0x8fc1ee81c71a1e 0xa0c4ba83a08317 0xba419d8339020a 0x2bac1d0c3d91152)) (q (w 0x14740db8ff8983f 0x36cc09c90010316 0xd041b481d907ba 0x2bac60f83631152) (w 0xcc455a80a28317 0x8fc1d383a300be 0xf746c7818b0386 0x36cc27f81391152)))))) (q (q (q (q (w 0xd8c1b481d9047e 0x62e5758c1f0682 0x16cc0d683ed150d 0x202c6af80870b3a) (w 0xae46c788151022 0x13fc0ec823f0316 0xd0457581391b66 0x62e60f836906c6)) (q (w 0x6b406981090dd1 0x8e4043870f0356 0x26242fe8d8f00aa 0x167430c8259047e) (w 0x1e1c4078d7103b2 0x62c40988171012 0xe3c60f836306d2 0x31b202acaeb04e6))) (q (q (w 0xbd457b828f11b2 0x169c02a8d830dc2 0xf6a02acaeb1902 0xdac0c5c3d9162a) (w 0x176c69d46e980aa 0x2a1e0f681d88e1f 0xcf417486e91a12 0x1541b58d81024e)) (q (w 0xa747e146e98272 0x154c7be4ab586d6 0xf7c0de81c10f4a 0xdac3748c81156a) (w 0x84c56a405580aa 0x20843e045539a1a 0x33346c98f688dd3 0x1e5a3e0c6e90bb6)))) (q (q (w 0x1e6255ac7c71ae6 0x333430c87c9132e 0x2bae3e081bb156a 0x406a58ac1052016) (w 0x6ec60fcab51b16 0x357c69d47c18f82 0x35ce40a88111016 0x2c5458181db0f82)) (q (w 0x22a4160829d05d6 0x2bac6b947c180aa 0xcec19c810503b6 0xa740c582c10f82) (w 0x1dba3e0c3db00aa 0x1f0440b880f18be 0x1f060c5829d0582 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,123160269013145),(31,954875282531164297),(42,76171477256732170983530679),(48,8707673947492133757067),(51,111612980969628),(54,9150584977337911533615),(55,522480785875066930),(82,106115153797167),(83,117659959230615),(86,106114751733806),(100,435805674616520401644369838214),(108,34456525915544701768908806),(111,534854176828936409132123234440),(112,842274297670418578),(152,134156727574675),(153,9298253517067185127626),(156,9298276027917355458743),(166,3154460689),(186,2139948428184489377798),(190,12483526811),(191,98410317701146),(197,623996741834759926083577372846),(200,121508115734677),(211,1745010705),(232,222104838832168),(241,4611951761045328355370),(245,15503966254),(278,32340684347767820887670790),(315,130845172359183),(316,14027382798),(324,100067437764751),(335,1819489987075645487),(337,133605831155925),(354,869295344739156113),(355,515041091202301341315915432076),(357,105564995960976),(358,8634112159971199967296),(371,563008782662639633),(387,112434676557185976996888658),(409,4706091024657837519533771406647470),(432,36269877760486248263516184),(451,1116998273120780440),(453,1116994424628682904),(457,4612231000167157235760),(464,869297544769233071),(477,35737886433309),(483,14362787863),(497,216059672625224),(507,12027736550504988753992),(519,37783211994028202659577913),(525,1135044011537080521),(530,563016481593155672),(535,73450582433781526690152601),(546,10469466159),(549,1071985919098724522),(551,9150454343809243480161),(555,8154384215269987958920),(558,468430992672694347),(577,614087780985281656440652300344),(583,15034097808),(584,544999333096513592),(586,284752506234715910802440798214),(611,8302034749395301539980),(618,1008908580776771642),(620,9003105606930432450630),(626,4929175244354725809765855907774617),(629,14564253847),(645,9298122867041077305433),(663,5132051340824916979570389510635676),(668,136903761952921),(672,1121523314298642585),(673,75264635291046463315312792),(674,614086269754220192650973413528),(678,1837521980522823709),(681,599232499111769452597506089134),(684,4575211411229903487004),(690,139103053611165),(694,138553499295900),(695,6510280721),(700,66526963793993),(719,20106906175825390301542214789207506950),(727,2535568620895043253927579736145949),(728,8486466146491702640742),(742,136349643571297),(764,8302034746649475285145),(783,563013732276863021),(787,37480722275694266527842348),(802,544988887131889720),(831,36272091640008664647409713),(832,112434676561689027270869044),(833,112434676557185976996626482),(839,828762939971723278),(843,1117027414004564148),(862,1121523865060548665),(864,1121523865061097589),(866,563016480787800152),(867,4612231011160998477872),(881,213856219643910),(882,563016481592983602),(883,216055242899462),(884,623996741687158951894592979046),(885,213308745809960),(886,34456525915544702910005266),(887,222652312666118),(888,224851335921670),(889,224853617901608),(891,8670811988390866944168),(892,216057524879400),(893,32038452888361113923944458),(894,220455571390504),(895,3187043),(896,162181455118376),(897,1004405532986228875),(898,3186987),(900,20771357904532059355883719647084011560),(901,76171514204247570341306537),(902,12470521474612927840340),(903,544998784011919398),(905,213310893555784),(907,3350835),(908,8634085096041432768608),(909,8966189605742276354218),(910,136355885244595),(911,3099395317538511470598),(912,3318091),(913,222656742391880),(914,130307833077937),(915,224306009833544),(917,10402054158),(918,1824024375511933004),(920,3187027),(924,36271058496239748084465688),(925,1486246156517867590),(926,4381495706021814894946548746158214),(927,837771247530205330),(930,1058448728514674830),(931,4464634542775027114045),(935,2515315931222764106895402796941352),(936,4612231017761222754369),(937,126455515504777),(938,35738087784477),(957,73450508511696687435325454),(973,9298248970029465772060),(976,819750799357165583),(977,105562780344367),(979,67706745750898610778406958),(984,117659959230487),(992,343045836833097853106657274379778670338200),(1000,102815746982026),(1011,8634040080387332194393),(1012,68010268680537864288403516),(1036,1008901983707070513),(1037,56631359103050),(1038,864786795631280208),(1039,1117019166458323040),(1040,9150621011629736509529),(1041,8486186887577254764633),(1042,12550815771),(1043,4362534929),(1044,1094503917638443206),(1045,119311441690777),(1046,66528238952536),(1047,1035907085978312785),(1048,824256599686439062),(1049,100617260703894),(1050,100615380738099),(1051,9150657044280013029574),(1052,71334740879533037279838348),(1053,37480722275684918531293224),(1054,463901001410535466),(1055,842257795935232014),(1056,601709892007997355495731306649),(1057,828762948495417479),(1058,12550750235),(1059,133603213631658),(1060,4362534959),(1061,85766269526072),(1062,828762945139204125),(1063,8191322754810400415879),(1064,481917598943272974),(1065,66526963753040),(1066,544984488548442160),(1067,544988886595018800),(1068,1094477525801844870),(1069,544971292731129894),(1070,563016478237351977),(1071,1135043461982617785),(1072,309521584033728001302275153964),(1073,66527701622825),(1074,999917328803635350),(1075,1121524413273399465),(1076,66527366414392),(1077,1062978716488294539),(1078,623996742129907804319056068689),(1079,12550815758),(1080,3691192334),(1081,837771247731761298),(1082,139104596893867),(1083,68723839295544),(1084,725165861937872960),(1085,1044962122311065775),(1086,1121523864993988761),(1087,1121523865665077401),(1088,1139547611231568050),(1089,828762948696744074),(1090,102815746990214),(1091,102814874558598),(1092,86322065752122),(1093,126449743486998),(1094,128100017651799),(1095,3099395317540793450536),(1096,139103322218696),(1097,1139531664957218976),(1098,106115288629401),(1099,8781690611216795689130),(1100,963870386218524806),(1101,8781442908839042203787),(1102,106114617548960),(1103,1040432131183337622),(1104,9150593984536427307062),(1105,1121530462063755417),(1106,9187573042176412975271),(1107,9150593972441799458873),(1108,106114953126063),(1109,869296444989079705),(1110,71937986182620551390273670),(1111,1139547611231617208),(1112,15973753047),(1113,8633724777281293246507),(1114,12550815883),(1115,842269349062525062),(1116,8670811988390934077609),(1117,1062978718233223343),(1118,1139547611231699122),(1119,1094504467595583658),(1120,1139547611231748312),(1121,123708011643033),(1122,123708011634841),(1123,1044962120432017583),(1124,1040432130981970062),(1125,1134992872366907451),(1126,8486340029205837258813),(1127,8781492448434473517195),(1128,66527366266918),(1129,116560246309013),(1130,999917329071677587),(1131,1035930179346415643),(1132,102816619602090),(1133,842274297670213779),(1134,138554371612844),(1135,481918149437284378),(1136,4612167936026263920666),(1137,6899906536868456636566),(1138,6494024117452704669832),(1139,8634085111985827741744),(1140,126456051392551),(1141,102816753819802),(1142,16040878255),(1143,1918659564040838266886),(1144,544999333096259609),(1145,481917598876090382),(1146,455616342022563348727372857480),(1147,9150639008432972570679),(1148,828762947891413043),(1149,71939720181062681064751242),(1150,1116998270905163831),(1151,9150639005139001606187),(1152,463901001343385614),(1153,544999333096251417),(1154,463924642386993199),(1155,1071985919098314891),(1156,1071985919098216587),(1157,66524816007216),(1158,139104059564125),(1159,16980344949),(1160,57181114597393),(1161,1117027414004408500),(1162,30790016974873),(1163,66524144877593),(1164,139102986346675),(1165,1008885487811026959),(1166,1071952929991499918),(1167,517946946456313882),(1168,12550750230),(1169,463901551636135983),(1170,1099011915781652655),(1171,134698295296056),(1172,9187451427388851503174),(1173,1139547609688015048),(1174,869282697402212432),(1175,68726658138172),(1176,83568722632727),(1177,68726658039856),(1178,66528238952504),(1179,999917328870465671),(1180,8191349782456284315798),(1181,864790646137094288),(1182,134704738697416),(1183,123709622509772),(1184,136904298930380),(1185,100615380688935),(1186,1116998273120706712),(1187,121510196502728),(1188,9298280542513307254996),(1189,544999332425170969),(1190,3221610538),(1191,7084382990303103352984),(1192,1121530463070650568),(1193,1121515066820534441),(1194,69519986937908557633470598),(1195,8486326530506415587462),(1196,106115221422129),(1197,17833685210871661313736710),(1198,9150454355355659141272),(1199,1094477526070509718),(1200,1013431976446238880),(1201,626472622208284931530924892328),(1202,8966176068551893532811),(1203,8965986917367544086688),(1204,1013431976714641568),(1205,1067450430144184464),(1206,133603213631642),(1207,133605831188693),(1208,1121530462063894697),(1209,136905573990569),(1210,1269782),(1211,5838684185),(1212,1094498968359362743),(1213,828762948898070675),(1214,563016481593032760),(1215,1071983718934585510),(1216,9187491980683735875734),(1217,68723839270941),(1218,544971292999393305),(1219,1013431976446304413),(1220,68726658187338),(1221,109412682498185),(1222,106115221397657),(1223,123709622419609),(1224,8523206506205483950226),(1225,134702725243050),(1226,213009),(1227,3959660566),(1228,544992186270679065),(1229,515043509127709532471063355532),(1230,385050),(1231,1099011914909311159),(1232,59380540907593),(1233,7248551984),(1234,794716),(1235,7248609377),(1236,180241),(1237,869291488797147158),(1238,5838921754),(1239,8120967241),(1240,1035925232752582790),(1241,56630755123222),(1242,68725987016733),(1243,10402586649),(1244,1040432130579177622),(1245,100616656593031),(1246,66527366496326),(1247,1171478),(1248,66527702081633),(1249,8966176068551625236614),(1250,8302034751047790174353),(1251,5838921742),(1252,8486502191785355919560),(1253,563009333223710749),(1254,999917878962176135),(1255,109413756493959),(1256,1121523865061089449),(1257,9187577553475373555912),(1258,1121520017039089872),(1259,623996742240588306150480822446),(1260,4908729407319607020604540639174715),(1261,15905652833),(1262,56630755123282),(1263,1067476821644869837),(1264,544992735422504985),(1265,14026637416),(1266,824256049930616982),(1267,869295345343209638),(1268,950360688727310483),(1269,71939609680746622754275463),(1270,1121523865060974759),(1271,9187550532427432263849),(1272,8781690634856899731625),(1273,1121529913046130869),(1274,15772475614),(1275,47832514355250),(1276,8966176093294126874824),(1277,8781695141208057888968),(1278,1139547611231781084),(1279,9187514500331140169928),(1280,972895731106103367),(1281,1810529),(1282,6510313560),(1283,128108541313191),(1284,76171514204267911373553831),(1285,134698563764284),(1286,1121529911972389045),(1287,9298276039463033012434),(1288,66527366496343),(1289,66524816048153),(1290,307045703659991318427513520200),(1291,139104933011692),(1292,5369315345),(1293,73148646000643767215185934),(1294,8389460045),(1295,69521536662591675915976904),(1296,1071986469458690252),(1297,68726456852557),(1298,67405547493827958780666004),(1299,343045836589429126234545449235955700858927),(1300,1139544861982859464),(1301,128101225758808),(1302,8191327264454119915534),(1303,4575337528513956421720),(1304,999917878961111057),(1305,35737819275289),(1306,101167352135815),(1307,1121530462130938039),(1308,95667175825457),(1309,1099011914909532372),(1310,36573880323514957748928556),(1311,563013731270221853),(1312,1053945129088696492),(1313,626471110940523609084204081326),(1314,842270997323333770),(1315,128658297307310),(1316,3959660558),(1317,5838675985),(1318,133605831123122),(1319,224855966466058),(1320,1842040971433844776),(1321,7248150545),(1322,14564352151),(1323,76171477315273469722001586),(1324,1040432681274515591),(1325,1013431975707648145),(1326,12953321529),(1327,1053937981860438159),(1328,186368428949510),(1329,139104933011676),(1330,41210997066852412905024768521708699798),(1331,544999332492271641),(1332,139102986576077),(1333,139104060448973),(1334,8597223194669492920498),(1335,95667175825468),(1336,118209782145162),(1337,8966117537150907105427),(1338,8523395679382683443335),(1339,12953321521),(1340,3691200537),(1341,68727262240860),(1342,68726658236496),(1343,15905652816),(1344,15906250832),(1345,8781708649249972691019),(1346,1094504467595583709),(1347,824257699600760999),(1348,8781442908838840983698),(1349,134697892724818),(1350,1013431976244961424),(1351,116004383023126),(1352,68727262240828),(1353,3959660561),(1354,4612176956971091918888),(1355,11879120976),(1356,56630687957006),(1357,114907354587184),(1358,9187451394952519974969),(1359,106115154288793),(1360,544757696995555425099556495500),(1361,66498742309027761852973196),(1362,73148203409410185166446727),(1363,16980476001),(1364,563016481593196636),(1365,66528238764073),(1366,8929224049554385174726),(1367,9187451429043555442842),(1368,9187550532427432255689),(1369,76171477315286115515269330),(1370,623994928446030500289645060198),(1371,1094504467595583690),(1372,11878801468),(1373,623996742166801316111881527469),(1374,1139544311555875029),(1375,1139531660124684344),(1376,8191327264457341984921),(1377,1139544311555596466),(1378,6241755206),(1379,1842016232757452818),(1380,794712),(1381,1237018),(1382,67103352950408151959396450),(1383,58830449516621),(1384,8523395679932775022793),(1385,563016481593188444),(1386,599232499111769452597506064552),(1387,1071983720075436198),(1388,9150679564477508681926),(1389,9335147005764091469994),(1390,38386042752570235213041919433098051611),(1391,968390481809039495),(1392,102816082534539),(1393,129205166907531),(1394,68723839295536),(1395,4612231007314788229180),(1396,4612231004564666982460),(1398,1089993170044461257),(1399,8929264585249633525961),(1400,134704335314994),(1401,106113610350672),(1402,1237006),(1403,1094477526137757862),(1404,101713214709819),(1405,136904768422005),(1406,8191327264457543041159),(1407,136902151168176),(1408,71939646596776408078729384),(1409,8929061901822569136274),(1410,9150625516330956480680),(1411,12415672368),(1412,63227757641747),(1413,136903762043084),(1414,8523395679932774801543),(1415,1121502421899804825),(1416,68725986951245),(1417,9298280542513307295960),(1419,139103993299117),(1420,1139541013624946888),(1421,1777761),(1422,1121523865061171353),(1423,76473708765685620472709274),(1424,139102986543277),(1425,76473745605103084304244904),(1426,139104932823221),(1427,139103993299149),(1428,6862891436129948917787),(1429,1089973926376145066),(1430,1090000867967975594),(1431,7121285486199667286183),(1432,4243228575144386101324),(1433,842273746773524627),(1434,968376736504135827),(1435,1121529912375042229),(1436,968382781602865235),(1437,102816619602074),(1438,1139539913442230472),(1439,1121523315305275561),(1440,1121520016703463627),(1441,76171514204267913521299656),(1442,1139539913442173128),(1443,68726658236513),(1444,16979435613),(1445,8929237560353267286214),(1446,9187519004481060266153),(1447,1094503914618151085),(1448,824256598410534972),(1449,16980541549),(1450,1121529911972421813),(1451,68727597441077),(1452,8781690634856765464745),(1453,9335174031210347692209),(1454,71939757254709658328088714),(1455,1139547610359202005),(1456,139104597401773),(1457,1121530462131069129),(1458,563016481593065532),(1459,1008927826257715356),(1460,224854490382385),(1461,544992186337779753),(1462,1269774),(1463,1121530460587360364),(1464,10469466134),(1465,136902151168160),(1466,309521281802277595749064212552),(1467,106113610752145),(1468,8966117537701804040339),(1469,1121529913046376658),(1470,1121529913046393045),(1471,106114214731921),(1472,133055471313042),(1473,9150657044280013168838),(1474,1121523315305160857),(1475,8781442908838572466311),(1476,9335169527061232910508),(1477,66527366348848),(1478,1094477524124123270),(1479,1139547609419415733),(1480,9335174021314206367904),(1481,1139544861915709645),(1482,139104530170037),(1483,6979706897),(1484,139104597393585),(1485,139104060121269),(1486,12953518129),(1487,9298280542513306992820),(1488,544992185599590425),(1489,6980116528),(1490,4612231018311045414952),(1491,111611974123661),(1492,15637020720),(1493,9150454355355390812312),(1494,614085966415816481548637372512),(1495,32038674276311596202786826),(1496,102816082509963),(1497,1013428126947156118),(1498,1116992773347090489),(1499,94018647244934),(1500,1094503917571096746),(1501,1071953480081825807),(1502,6510313489),(1503,623997043402050974995499638963),(1504,224854087524358),(1505,68725651284021),(1506,1747432393037717551),(1507,123709890822301),(1508,35738087759897),(1509,129205167055002),(1510,1094503917571219669),(1511,119311374639250),(1512,8781695141208057569449),(1513,133603213615274),(1514,8781708649256617066634),(1515,1058470172212674698),(1516,106115020095641),(1517,106114483224721),(1518,133603213394067),(1519,990879889489027212),(1520,139102986313901),(1521,128106460790951),(1522,1040428282691272873),(1523,12550750355),(1524,5111781311830768621140243849298070),(1525,67707852753721205614714937),(1526,91812442529806),(1527,1103514961828012178),(1528,130304208887976),(1529,98416425255046),(1530,8966135548799832473746),(1531,8486502191235264069775),(1532,8486502191235264069766),(1533,18438037404183536125165574),(1534,68723839295505),(1535,1040432681274695830),(1536,71939609680754869359984774),(1537,35738087718941),(1538,40213812376413212409443425865071706265),(1539,9335174031209945268380),(1540,1139544861177446556),(1541,837748699420827695),(1542,517946396499173414),(1543,1121523864994062489),(1544,1049460773398061206),(1545,26391433494545),(1546,76473708752175372957081754),(1547,1071983720074961031),(1548,563016481593163832),(1549,8523395679932774949014),(1550,9187577560622870315190),(1551,5111766453829881858372773876801584),(1552,213858702778378),(1553,1094492919233421465),(1554,864792845160399020),(1555,20106642440113153566353982952868757510),(1556,133048088453219),(1557,9335174031210079281335),(1558,1139547611231772898),(1559,1139544861915381928),(1560,6510166030),(1561,8929287110393790283914),(1562,5838921775),(1563,6979715089),(1564,385046),(1565,3691372569),(1566,6510166063),(1567,463901001410535438),(1568,123154966773841),(1569,4827785482279452340122483097518254),(1570,4362567727),(1571,1171482),(1572,123157516845110),(1573,1425434),(1574,1425563),(1575,623989790068512244248981635227),(1576,562985691509047338),(1577,164378196393990),(1578,17531121683048928624328710),(1579,55919534564749182701256838),(1580,1071959527463968938),(1581,1071959527463968941),(1582,133055739748507),(1583,68726657777681),(1584,1139547061408850093),(1585,1139547061408858292),(1586,9298276039463032791218),(1587,1116998273120755879),(1588,8781690634858845749382),(1589,8966189605742276296870),(1590,9298276039463032750258),(1591,1071958427885191337),(1592,121510397894802),(1593,9335151482422194176171),(1594,139104597393580),(1595,139104597393579),(1596,130307833036971),(1597,71937949244090909535092874),(1598,1139539913509036205),(1599,102816082665626),(1600,15772401839),(1601,102816753819818),(1602,968374537145409671),(1603,9150287705671201398812),(1604,136349643186265),(1605,842273747645841542),(1606,8302034744997255028884),(1607,73450730043779953600913542),(1608,1058470169796796554),(1609,1058473471284658342),(1610,9150620990736599302200),(1611,8929278042715825545325),(1612,9298248963432396005392),(1613,76170628670472686065156252),(1614,8486321992267675230262),(1615,435806883542358030672054009992),(1616,869297544769151130),(1617,138553297805468),(1618,138553498763357),(1619,9298172445125053251740),(1620,1121502421899878560),(1621,9150548933144977547322),(1622,1013432525933666450),(1623,67103352950441142543122578),(1624,8781690634856295686279),(1625,8781442908838773792903),(1626,123709286916241),(1627,130307766091985),(1628,1071953480082710663),(1629,1004399485672153223),(1630,8228076619823022727334),(1631,128108541452455),(1632,1121530463070388391),(1633,126453501706266),(1634,134702725259445),(1635,1067475718978773158),(1636,589330187723269991831885406374),(1637,8781704123665549222057),(1638,66527702081584),(1639,136902151110825),(1640,486447590205251631),(1641,599232500440079158687003467976),(1642,15638143161),(1643,1094503917571219657),(1644,963886882651439303),(1645,56221839824645732097507474),(1646,1121524415823773900),(1647,111612913737874),(1648,497712046973484638866670493838),(1649,1121502422369714342),(1650,517972787932479526),(1651,9150422813659485626426),(1652,9150404799260976144438),(1653,1121523865061171383),(1654,76171255895804381147955288),(1655,1035930179346759782),(1656,136902150955161),(1657,106115154485408),(1658,869295345141883040),(1659,40213812376412909366331782414600601750),(1660,623996742166819333808791634089),(1661,57181517570086),(1662,14295900304),(1663,1117015867252736089),(1664,1103483076057931942),(1665,616561242917069808696726839446),(1666,9150548933145246498936),(1667,8597218688323234226386),(1668,106115221545133),(1669,1071953480082833547),(1670,8929061902373466046630),(1671,842273747042017427),(1672,792729752825061391),(1673,9335151508264073207980),(1674,69521425955105635021537414),(1675,69521204589670402100478086),(1676,65289927187896921448718471),(1677,76472675432724834878128272),(1678,1071984816164249742),(1679,1425430),(1680,136904298733721),(1681,69518547853143190035767344),(1682,8560298174177856389209),(1683,8634098642579275219111),(1684,842269347921715334),(1685,15503966383),(1686,73146875099735434166681735),(1687,623997044361362731071933178036),(1688,8302034750498034778272),(1689,900812294585450633),(1690,106115020071065),(1691,136902151151776),(1692,2109610784537825996603709945413672),(1693,517972787999858726),(1694,106115154485424),(1695,1134986279256858716),(1696,71939831077705953421156518),(1697,869295345209016488),(1698,14027415690),(1699,623994925567987108281596731416),(1700,106115288719532),(1701,70730425151817309387227184),(1702,8781442908838572458118),(1703,101167351849095),(1704,9187577528183787217063),(1705,1094498966211616915),(1706,788225054022451334),(1707,9187577528183787217046),(1708,8781442908837834277003),(1709,9150657044280012767398),(1710,6510133262),(1711,1135043460975263849),(1712,14462490573459618586630),(1713,1103480874954039442),(1714,4612231017210392829981),(1715,1094475876803190950),(1716,9298230999068712468650),(1717,9150675058123263066160),(1718,1117021365884239977),(1719,869293696008708268),(1720,869296445190447279),(1722,74962440810696296556298390),(1723,85772310077578),(1724,128103306305670),(1725,8265136729060617158800),(1726,12550594707),(1727,1053945129424298158),(1728,968375087236792473),(1729,76171477315281164759933111),(1730,16913375373),(1731,130304678707373),(1732,1013431426757615773),(1733,66527366086673),(1734,73450729886136926427553966),(1735,56524108186546687029100686),(1736,842273747646120104),(1738,106115221545129),(1739,129205167063215),(1740,224852074258438),(1741,7121285486199533084817),(1742,76171477256676640411025464),(1743,1094477526137757831),(1744,6899911046515666509959),(1745,56630687440910),(1746,9335169527059689398427),(1747,9335065932719629418634),(1748,70730720759141332610760839),(1749,76473708779200820555489452),(1750,136903225057464),(1751,1040455773703315625),(1752,8781474434036232470663),(1753,76171477310779759725838392),(1754,1058470170803429546),(1755,8670987630975357599883),(1756,9335169527061232910513),(1757,9298230999068712509610),(1758,16322417233370934451429382),(1759,968375087236792467),(1760,1040432681274720431),(1761,8523238036351483216022),(1762,8523413698179507732623),(1763,102815948316811),(1764,101167351070767),(1765,309521584107523976551708655656),(1766,1013416030842986649),(1767,71939609680763665520124038),(1768,517946396499173398),(1769,1121502422503882920),(1770,136901614297260),(1771,616567892008974100318041473176),(1772,8523413698176957669511),(1773,824254950418882710),(1774,102816082665619),(1775,869296445190471852),(1776,1094503917571096749),(1777,828762948898177171),(1778,10469466139),(1779,10469466126),(1780,1139547611231748280),(1781,126451555590243),(1782,589328978649876424613101191302),(1783,3948067134974747607087),(1784,66498447125093785481150608),(1785,963872585039691799),(1786,8486466127797655748697),(1787,47832514355238),(1788,151044402599570505968350543878),(1789,32439284244505),(1790,8781447412438468468878),(1791,1139544311555645621),(1792,3221610534),(1793,35738154885145),(1794,265742617134940179),(1795,90068884541281916531621932),(1796,8228072111824878878862),(1797,118207768879242),(1798,11878653990),(1799,1237039),(1800,222654258888719),(1801,32989308665885),(1802,563008783870550063),(1803,837769598330101899),(1804,106114617442449),(1805,123708011569297),(1806,71937986182620551457398957),(1807,1094477526070567051),(1808,1099011913835569335),(1809,8191327264458147258515),(1810,9150688561780017922200),(1811,117659959230490),(1812,8744797145060078903469),(1813,8781442908838773768327),(1814,3154329617),(1815,1824026575072108616),(1816,601710797078850408706309669009),(1817,205063281082417),(1818,98967926202513),(1819,68726658179120),(1820,1837537373954220104),(1821,6863017558368784269427),(1822,37783396502000237560561704),(1823,8781695141208057888977),(1824,15772401710),(1825,10847144907794660253719),(1826,66526963572783),(1827,74962182506741865060286606),(1828,102816284008587),(1829,842259452384067718),(1830,76473598089726430331855014),(1831,47153715423753818285465659),(1832,468430992672481327),(1833,309521583849156961281478434868),(1834,30829527068746484547903494),(1835,8781708621766947094667),(1836,8781708649254805168267),(1837,9150449853405433594033),(1838,37783396465968691091505192),(1839,8781474434586323828871),(1840,213858971246598),(1841,1121530462734844057),(1842,563013182521401386),(1843,1013428677374115933),(1844,8302034751044568981649),(1845,1013431972486389905),(1846,270248417060904986),(1847,6979854353),(1848,1094498968627724434),(1849,8228076619823022727303),(1850,123708011520153),(1851,1035927981732978822),(1852,106114684526745),(1853,1071953480082833423),(1854,4827792911429812183138106617438374),(1855,123708011577501),(1856,123708011643037),(1857,1121529912375124149),(1858,869295344940548256),(1859,13060808272824979218470),(1860,68723436568605),(1861,4381530368342877992108297727049862),(1862,9298167937122211668057),(1863,2250768520160596942870),(1864,274752016621166614),(1865,8302025743848803926161),(1866,626472924550591456755938697361),(1867,1013431976714248337),(1868,11878801464),(1869,123708011618457),(1870,1139547609687752872),(1871,3691102215),(1872,8966176068551893524630),(1873,68723839295535),(1874,32989308600349),(1875,6752183906659150979086),(1876,2029367053930761338907),(1877,2176950012070290743302),(1878,123708011577489),(1879,481918149437308975),(1880,37783396502004084039360559),(1881,9187491980683265704093),(1882,950361788171845811),(1883,4206317070396749398031),(1884,3154460710),(1885,14905514211441377640488),(1886,1089998668676251814),(1887,73451025250240728497700998),(1888,1071985917487882413),(1889,123314344774359895815847946),(1890,1040432681274704047),(1891,76171514204267911373545639),(1892,517972787932577842),(1893,12416589889),(1894,136353804386401),(1895,824242854582894726),(1896,1139547611231355037),(1897,117661167575191),(1898,1139544311555612853),(1899,91816201084998),(1900,8117382631936224346265),(1901,1121529912375025817),(1902,73146875104243433854066857),(1903,5132063721131561575318178948874390),(1904,8302034751047857315985),(1905,9187491980680044454033),(1906,101167352037399),(1907,9335169496821240537242),(1908,869293695404605585),(1909,47832447180817),(1910,139104530211029),(1911,842273747176325274),(1912,1071953480082833430),(1913,1062978719843737770),(1914,130304678666394),(1915,1071953479478657070),(1916,819750799357165594),(1917,8781708637711678005421),(1918,62871559003796005113151628),(1919,463924643527843887),(1920,102816283992090),(1921,14314966166514163875880),(1922,8780897904556331155471),(1923,102815948292142),(1924,129205166882838),(1925,261224173362364431),(1926,9187573052623585460403),(1927,1135030261869453392),(1928,1269911),(1929,623995230861970862932915314838),(1930,66526963794007),(1931,563008783803351057),(1932,102816283287607),(1933,1049439880529387670),(1934,8486371569801828384942),(1935,9187550532425552830630),(1936,995398333932773533),(1937,123154966773782),(1938,8781438404139701903502),(1939,8781492448434943303822),(1940,117659959230511),(1941,117659959410840),(1942,11878653994),(1943,6715299437806151417880),(1944,6715299437806151417870),(1945,5838856217),(1946,8781474434036165386382),(1947,131407344877615),(1948,8929264565456276480169),(1949,1139547609419391129),(1950,864770299802648640),(1951,9335174031210079502548),(1952,123158255820847),(1953,100609676410927),(1954,9150584977337911533742),(1955,101717107900569),(1956,1139540460647669941),(1957,468430991934283823),(1958,9150404794861318774800),(1959,66524816048183),(1960,8560262142083443261511),(1961,59380137992239),(1962,1053939631262097546),(1963,5369282607),(1964,7121285486199600152726),(1965,66524816007215),(1966,133603213615258),(1967,134702188167317),(1968,1835100),(1969,16913268892),(1970,85772310036623),(1971,8389402653),(1972,1053965466496508000),(1973,12550750222),(1974,35737819275281),(1975,563016478237319197),(1976,9003105606937009922230),(1977,139104530284725),(1978,12483526703),(1979,100615380738087),(1980,12483674268),(1981,9150621011629199589424),(1982,67706635124492757883420719),(1983,8117346603139205382289),(1984,10470252679),(1985,11476009007),(1986,37782510950181813489213480),(1987,134702188298408),(1988,12483518599),(1989,66498483964537087903039633),(1990,4381495706021261492624337325392006),(1991,139101979648157),(1992,67705786182404365537992718),(1993,100063678832687),(1994,9003105606937009897652),(1995,7969817691493806317718),(1996,1121529913448792245),(1997,9150679564477508722886),(1998,9187573050975391776947),(1999,8120967255),(2000,1425559),(2001,94012204007450),(2002,98967926169768),(2003,128105185681579),(2004,8966090515553142882451),(2005,4243233079294842822703),(2006,12483526670),(2007,102816283852946),(2008,97313691721775),(2009,563016481593155640),(2010,1103514962096447634),(2011,11207573551),(2012,106114684625049),(2013,139104597393589),(2014,65288156192370657376403591),(2015,138553498763361),(2016,8264925050530268274784),(2018,99517682008208),(2019,106114953125934),(2020,10133921821),(2021,106115154313361),(2022,869293696008650897),(2023,11677737034),(2024,106114483200145),(2025,9150422813660022513722),(2026,16644243553),(2027,1004403328727646255),(2028,569510755641982378827278827665),(2029,101167352127535),(2030,106115221610543),(2031,8120967193),(2032,1139547609419407541),(2033,122057670385831),(2034,9298275989428407902297),(2035,1135030261869453400),(2036,136354475212888),(2037,869293695404581009),(2038,1117015862554853464),(2039,106115154436256),(2040,47831910129681),(2041,76171477274750969619152944),(2042,73148314121436113329717405),(2043,136349643186256),(2045,563008781253206045),(2046,76171255913818779657437244),(2047,37783396497503785295519771),(2048,76171477310779766638116920),(2049,9664061478),(2050,54407565547911714012545164),(2051,2810231495336737612629787307630807800799952943),(2052,8965959893569615552647),(2054,69521425950599285541626006),(2057,9298276008122253246514),(2058,9298276039463033053394),(2059,9298212957725321977899),(2060,563008782662492177),(2061,76170960360533007784083472),(2062,563016481593188412),(2064,66498041350774506225090708),(2065,623996742129925866002538938488),(2066,7121285486749557293206),(2067,16912711777),(2071,25390246454815972804149254),(2072,344406966321076396266860669537587553304726),(2074,614085967522769794793001386134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa744548d35183d 0xf640c587c10582 0x34d48094aeb80aa 0x36041688aeb03b2) (w 0xf6415e82b90f82 0x62e02a81390316 0x7647fa82c3200d 0x2947f98db309fe)) (q (w 0xd0409c88a90f4a 0xf5414e836906c6 0x35c481147c18316 0x1f060c580550f82) (w 0x1e6a575c1bb1fe9 0x165c0dd87e90772 0x191c28e846d2002 0x325c3c2880d0f96))) (q (q (w 0x1aa46d984ff0ce2 0x1e6c7e484fa962b 0x40044de8aeb07da 0x20443e78fe50b3a) (w 0x176c3548b15102a 0x36cc27f836b0272 0x1e6e0c5834100aa 0x13fc4108aeb1569)) (q (w 0x15409c8db30f36 0x1e6e0c5836b0682 0x2b3c25c8677111d 0x2ad61dc89cb0d9a) (w 0x74439886770e19 0x15f45678e2f0e26 0x20042b784850a2a 0x3f441ee876f0376)))) (q (q (q (w 0x177c2ee8ab50f3a 0x19de12c859d0c32 0x17ec33b845d14f9 0x203c0ec86190b3a) (w 0x205c40487870f9a 0xda43e0879b1026 0x13440c5836306d6 0x33320c5c0550272)) (q (w 0x1fe43f98619173a 0x3da4401445d8fe2 0x13fc23685970cef 0x176c4348ccd0c9a) (w 0x145c0e787088e1b 0x1e0451388610a3e 0x1c3440587c7100a 0xc7c45487a5014a))) (q (q (w 0xd040c5864f00aa 0xf5414e836b06c6 0x1543e1418b88ba 0x1c266438794839f) (w 0x1c3628e84850ead 0x1c22398c1b70fde 0x1cc63988ca51396 0x1fa40dd83b90f25)) (q (w 0x13fc53e86190e62 0xd040e7886907ba 0x176c0c5845d06d6 0x23c3b8418b8fe6) (w 0x62e0c587f8839f 0x1fc222ec1bb0dd1 0x30e20c5c7f70316 0x13fc602877f027a))))) (q (q (q (q (w 0x1e940528ced2002 0x62c64080550272 0xf647e285528dd3 0x62c37481c31902) (w 0x6aa2a9c3db00aa 0x1ba604e868f1652 0x70c3ca809d0ef5 0x1e941ed80a50dd2)) (q (w 0x62c02a85531902 0x1f2c3388c948aa7 0xaac6b547318682 0x1da23bdc6711932) (w 0x1aa42ed88d71c5a 0x29480081c30ef6 0x1541a0818b1c82 0x3ac4323477b8aa6))) (q (q (w 0x1e6e2ed86a90c9a 0x1e6c4038d650f2d 0x11b42a48d470a3e 0x29480085970b26) (w 0xd046d984ff06d6 0x1542a9877b0e62 0x1cc444e87a48e63 0xda41b1877b03b2)) (q (w 0x90c14b47318aa6 0x1f0654987708ef7 0x11b457947e98386 0x200c3f488078b2e) (w 0x20546ce84ff1fca 0x1cc46af87cf0f3e 0x154c1b5834100aa 0x70c5cb875e8e63)))) (q (q (q (w 0x21863e387c50bb6 0x1bcc3a081df1d0d 0x145c33d87270e46 0x9643548a1d0a3e) (w 0x7643bf881f10d2 0x1c8e222886083bf 0x147c2cb846d0f35 0x1ddc3e2886909fe)) (q (w 0x1fea430c3410f8e 0x12741f541df83be 0x11b43cd84071392 0x21a427f859712c2) (w 0x19ec5d285ae8f37 0x1aac2f385e50cf2 0xa941c945af8d5a 0x1b3c4e5867b174a))) (q (q (w 0x165c2c9846d0a92 0x16bc27f851f0a2e 0x7643c083b904b2 0x27221c9c79b0f2e) (w 0xe4c0ef45af893a 0xd042fb872310c2 0x193c1b4836b06c6 0x1e9405281390aa6)) (q (w 0x1540c587311902 0x13fc2d78c9a8727 0x200c3f48ca710d2 0xe4c40587cf0f3e) (w 0x1cc464087a5014a 0x15409c85530682 0x75476e40558316 0x1934386886c8727)))))) (q (q (q (q (q (w 0x154e2ed83d9053a 0x145c2d7ca95081d 0x19c41af83570a3e 0x40043ff877f19da) (w 0x6cc22e85db0aa6 0x1e121abc1bb036e 0x4004354851d0ce2 0xd5c2ed83411b66)) (q (w 0xd5e0dd81b308ba 0x7621afc05507b6 0x2943d2845d913a 0x400427f8ff48e1b) (w 0x1541ab870d1b66 0xda41b183410272 0x154c401435786be 0x202c0dd81b70366))) (q (q (w 0x6ec403435f87b6 0x1ab427f8fe52002 0x357c1af834106d6 0x3df21abc05506ae) (w 0xf6c05281bb036e 0x2db4802435f8f4a 0x2a84646455396f2 0x131c2a9893f0ac2)) (q (w 0xf743b4826b0122 0x1e943cd81d91fa2 0xda41b583630682 0x77c0dd81391902) (w 0xd041b1836b06d2 0x193c02a85f706be 0xd5c64087a5014a 0x3a0440141df8316)))) (q (q (q (w 0xa7461b4357814a 0x35247e883dd0ee2 0x357c40181bb06ae 0x32043d280a503be) (w 0x1ba202ac18b00aa 0x1543fb418b8386 0x77e7ee87a480ab 0x218c7fe83c30de5)) (q (w 0x147c28b85570e4e 0x19c44be825914f6 0x1ffc3bf81d90c32 0x1d621abc7fd0f2a) (w 0x1db43b58c991ffe 0xd7c155883e86bf 0xf0e04e81ab02d2 0xd0405283570386))) (q (q (w 0xd5e1b4836b06c6 0x41c084816d184d 0x1dc40d6899508f6 0x1e7c3c481c3013a) (w 0x1e9405283571006 0x16b418f81df06d6 0x3b121abc05513ea 0x2c1431e836916b2)) (q (w 0x1544fa85ab06ae 0x1f141dc8ffc86af 0x62c1dcc8030f2a 0x1e9402a89f5014a) (w 0x27d41dc418b86ae 0x2c409d87828773 0x286c23d8c5f12fa 0x2740d58b2906be))))) (q (q (q (q (w 0xd7e1558c5e8277 0x1e7a09dc13b1871 0x4ee09d87cf0f82 0xdac1dc81c313ea) (w 0x1e94052818b0682 0x3ce20c5c35700aa 0x34ac0c5435786d2 0x387c004418b80aa)) (q (w 0x35fc095812903b2 0xbd431e8f1319f2 0x1ff21dcc9f50dc2 0x145e3ca87c51ff6) (w 0x200c0e1814d0ee1 0x317c3e4451fa02e 0x1e943af8c0b13ea 0x27d428b81c3088a))) (q (q (w 0x62c1dc87a5014a 0x29428f813900aa 0x62c1dc89f50f4a 0x154695813900aa) (w 0x2b7228bc3db0317 0x1dc44d48995020a 0xda41b183c303b2 0x27d42d585170f4a)) (q (w 0x62c774813900aa 0xf0e28b836906c6 0x4ea28fc3631dd1 0xd8c1a0818b1dd2) (w 0x1e9428b836906d6 0x4ee02a89f50786 0xf0e3e48c5f0ebd 0x1fe453b809d1bce)))) (q (q (q (w 0xf6c1b183691dd2 0x4ec4fa83b90f4a 0x34ac0c580550272 0x3f043fe413b80aa) (w 0x6dc3d280a51006 0x29d4004418b8376 0x145e47384c70952 0x5e428b89950ee1)) (q (w 0x994687900502d2 0xd8c54f82c904d6 0x2941ee829d06d2 0x27d40c583db0f4a) (w 0xf6c1b183691fd6 0x4e44fa83b90316 0x167a0c5c13b00aa 0x8c411583950bce))) (q (q (w 0x214413e81ab0d52 0x6b41a08109020e 0x239a1dcc6710d1e 0x6dc401881913ea) (w 0x29409d80550376 0xee43c145178f4a 0x2741e18851101a 0x21421dcc7a514ee)) (q (w 0x20443e787710556 0x16b404e83b90787 0x145c1ed836b0f4a 0x1544fa80550316) (w 0x145c1ab8e848773 0xee47e8818b00aa 0x306c1f543b98276 0xcc40808c8d127e))))))) (q (q (q (q (q (q (w 0x217c3328c650946 0x4a439590048aa7 0x198c5f4459f820a 0x154c2e3859f09fa) (w 0xd8c164826b098e 0x1b841b4809d06d6 0x154e56883ea89fb 0xf6c47384fd07b9)) (q (w 0x1544fa8139014a 0x2741e18a770f4a 0x4e63d2805513ea 0x4e41628fd11d09) (w 0x4ec0c585170772 0x1dba09cc0551a56 0x62e0e1813b86be 0x1eac4fa813b101d))) (q (q (w 0x27d4407818b1f96 0x1eac05288010f56 0x34ac09c8055102e 0x25bc507405580aa) (w 0x4ee1b483928273 0xe8c1988da51dbd 0x74c1ec862f17e2 0x2c7c5c48c631b72)) (q (w 0x362c3ad418b9afe 0x3f6461c87ab0f52 0xa741ea9025020a 0x1547a2818b18c2) (w 0xf6469e8dde8773 0x3d140c58c610772 0xda44b143b980aa 0xee41ee8cf307b6)))) (q (q (q (w 0x290c37043b980aa 0x23621dcc0550772 0xcda1e1cdb9050e 0xe941ea8b2f1e22) (w 0xaf415c8d911b72 0x1fba19bc0550772 0x145e67f84fd9592 0x17c28b81bb02f5)) (q (w 0x2c7c5f88ddd1b1e 0xdac1b48c6303b2 0x15419b83d91a7a 0xaf445c43378772) (w 0x2fda28bcc610dee 0xe8c6c783311b4a 0xda46318b1f17e2 0x1b841e183d91a7a))) (q (q (w 0x33cc6dc43c38a2e 0x145c1e1833707ba 0x76219bc0550772 0x2b0c147823f13ce) (w 0x1b8417a88470b4e 0x1541dc83371902 0xa741ea8dc8866f 0x383c67b43b98f4a)) (q (w 0x291c63083b91a7a 0x15419b87a500da 0x33cc6ef83da80db 0x1545238c6100da) (w 0xee66c587cc80db 0x207c5b0866f0d51 0x1d7a1e1c80103b2 0x33bc6f38c0b0772))))) (q (q (q (q (w 0x6ec0e183b9813a 0xd041b183690786 0x1e940528a4703be 0xf7a0efc055066e) (w 0x145e3d281df1fb6 0xee63d28fcd0771 0x1b6c2ca8cb512d5 0x1a2c1e183b90ac6)) (q (w 0x33cc05283dd185e 0x145c1b48341148e 0xcdc3d2806d03be 0x1674508406d80aa) (w 0xa745a98ccc83bf 0xf0e66482948773 0x1b841458d0118e9 0x34241c981d907b2))) (q (q (w 0x167e16083d88a2f 0x44c2a680890de1 0x265c5de81ab0232 0x1e743b7850702de) (w 0x1522f3c7eb0f9a 0x145e19b806d0a2e 0x1a3e68288690b61 0x120c434856f0ed1)) (q (w 0x6dc7f6848399fe 0x1f82374ccff0d1e 0x1a3c65587e713b2 0x1ba40dd8d050b62) (w 0xcdc28b834106d6 0x20b433783b88a2f 0x33fc56487fb1002 0x31846a4805507b2)))) (q (q (q (w 0xf62374c0550a2e 0x20b41dcc66f0772 0xdac56488010ff6 0x285237bc6e900aa) (w 0x14243f28763090a 0x179e2f385130a32 0x1c4c13b847f0c99 0x135c08986e311a2)) (q (w 0x265c044c00f0112 0x207c7c8850d0a06 0x1fec40087950ece 0x1bdc2f387c50fc6) (w 0xf2437481bd0366 0x1542fb83370d86 0x11fe03685170c76 0x16c441683410771))) (q (q (w 0x7040dd868f1a0a 0xee623f8055066e 0x5bc0d480890355 0x14442ed87730eae) (w 0x1f8428685031bea 0x70c1dc8cab1a0a 0x18ec23f81bb0382 0x22603683370a2e)) (q (w 0x20b41f9866f09b1 0xf621dccd050b62 0x120c1a0847f9152 0x169c1dc81b71fda) (w 0x1d9c0478f908907 0x120c0de84d51592 0x28bc3f144838792 0x1b0c24187eb0fca)))))) (q (q (q (q (q (w 0x120e2d38ed50c9e 0x120c67f836b08fd 0x1f82241c5a71daa 0x7040dd85a70772) (w 0x1b40448c810906 0x34121dcc055066e 0xee43f08cab1c9e 0x120c0dd81c10386)) (q (w 0xcdc02a80891902 0xaf41ef408980da 0x227467a81d88773 0x2260448cf300da) (w 0x76443483411a11 0x3dea241cac90ff6 0x34f4160829d1592 0xcdc09d8fe90906))) (q (q (w 0xda46ca44d580da 0x3b547f4848309b3 0x1b464084d50b4e 0x124c32d448380aa) (w 0xdac6c084f705a2 0x1f243bb859d024e 0x2b3226ac7cb0f8e 0x1e0c4cb859d020a)) (q (w 0x140e27f87090f0a 0x14361f681db11a1 0x49c1b584fb067a 0x16c608289a88a2f) (w 0x16cc3ab83ed09f6 0x1e0c281859d036e 0x13fc2ed85170f0a 0x1c7463a45038a3a)))) (q (q (q (w 0xdac6c084f71a12 0x13542818821024e 0x320424184ff0a3a 0xcdc02a806d0112) (w 0x250c2dc44d58fde 0x13ec24983ed0cb6 0x49c644450389ee 0x20042ce85030a2f)) (q (w 0x13544048813101e 0x13fc03680891902 0x2d244d344d58906 0x1fbc2ed8055134a) (w 0x16e668481d88a07 0x20841b581b309ca 0x23c3b744e589fe 0x139428187f68bcf))) (q (q (w 0x32042d384d51daa 0x120c02a806d0112 0x31d2241c06d1fde 0x20b41a0866f1a12) (w 0x32043f887f710d2 0xa4a26ac05500da 0xcfc1ea871d18ee 0xfb446881db067a)) (q (w 0x41404384f709f6 0x13fc3e18b711bce 0x1fc43fb80551902 0x22419b81bb09aa) (w 0x1b47f7848300da 0x2264cb879680db 0x259a19bcf410f49 0xf741ed8db906d2))))) (q (q (q (q (w 0x62c7a2448399e6 0x1b44fa86e10a5e 0x62e19b81bb00aa 0x8cc0d58b2904f9) (w 0x1daa26ac7a5013a 0x1f0c26a87991526 0x70c0dd806d13ea 0x1b6a0c5c18b066e)) (q (w 0x158c2ca83dd0e4a 0x120c3d287c3088a 0x1b44fa83370316 0x1b60368d2b00aa) (w 0x34a20c5c2f31b7d 0x762222c12f01ce 0x244480d44d5847e 0x348c40244e58bb6))) (q (q (w 0x36fa281c4e51016 0x27c72b452f85ee 0x3f947d987848d1f 0x1ba66d9851d1042) (w 0x4a433484c52069 0x13162518b7905ee 0x1bde14b82670191 0x1f5c3ef84250fb5)) (q (w 0x1e0421287848e13 0x1096384835d0f12 0x31b457b828f1325 0xbd447689251b06) (w 0x169c59d8c6c8e13 0x257a386c2f512ca 0x284a38ec2f512aa 0x109437447238766)))) (q (q (q (w 0xc2472944258aee 0x19c462286e90ea2 0x3f9441187850ef2 0x109428e85130a32) (w 0x1cc62bb806d0f4a 0x3f943c18619081d 0x1a94351851d0a26 0x103e2bb86e9084a)) (q (w 0x1b42078c810e61 0x244ba870c881f 0x1c242628957020a 0x15dc20786e105ea) (w 0x2d5c5b4440f9d9a 0x1de4511872715ca 0x14647e98fe51046 0x103c564851d0a26))) (q (q (w 0x34e442b440f80da 0x3114352835b06aa 0xaa428c85131092 0xcfc0788b02884b) (w 0x1e9421287d28d47 0x2c1a212c06d1592 0x76c393833d16d2 0x2d5c2ed88d11446)) (q (w 0xfb428c85130fe2 0x1f8409384ff09f6 0x2b243e987f90a12 0x3bba207c06d081e) (w 0x1e92374c3a7048a 0x322c1d247099c8a 0x1cc67cf87e08e1b 0x5723adc2a910ad)))))))) (q (q (q (q (q (q (q (w 0x1f823c2c0f70362 0x1e6e27f850909ee 0x1bcc1e882631999 0xd5425c872716d2) (w 0x1bce434882d06b6 0xf4c1878e330d01 0x193c1a086a9079e 0x23440ed8b03067a)) (q (w 0x13ec1f687f10bb6 0x13fc28487e10a2e 0x1b0c187c0071592 0x103c5d8806d0fa6) (w 0x12043794517884a 0x12062bf857b08fa 0x36dc4af8c290fe5 0x23444de81db0b36))) (q (q (w 0x2b2c3f084fb07da 0x1fc424084ff0a12 0x1bce0b4806d0fa6 0x1bcc036830f0fa5) (w 0x145c212840f0d86 0x103e17983a4861f 0x1e6c27d850d0d45 0x14243f0812916f2)) (q (w 0x10960048ac909fe 0x662286c35d0d55 0x10943f845178362 0x1f4a212c30f0e1a) (w 0x39c3f8879b0902 0x1b4187800901de 0x21c57a430f884a 0x120601e80c4884b)))) (q (q (q (w 0x1a3a187c30f0fed 0x41441a468f8c76 0x1bce0d483cf0732 0x12a41f384bb1a29) (w 0x1e760e5815e8977 0x1f5c3ed8ce50fb1 0x12ee25d8bf88f53 0x252a3d5c4490865)) (q (w 0x2ec438647c186ba 0x1f2e07889e88e1b 0x105620a841902c5 0x354a3f2c065108d) (w 0x130c4e447e781da 0x1fae4b785688fd3 0xb3a24ac4970929 0x360c6cf48078436))) (q (q (w 0xa6c10d84d4901b 0xb427d48138532 0x20d61e0878c9033 0x28a241fc0051549) (w 0x76242bc3e50c52 0x21b645488619136 0x19b244dc68713a5 0x236617b88d78946)) (q (w 0x1012473c9450679 0xaa413f4911882e 0x245388a72924b 0x2ff43e149438b56) (w 0x52c4578ca292ab 0xadc5294963836a 0x25cc4a7866692cf 0x39bc3ae494f8d76))))) (q (q (q (q (w 0x12f4264866a93b3 0x279e20984f28cd7 0x1fca4f4c8fd0f5d 0x8c27d4a13925e) (w 0x23c3b24a1b804e 0x42c4d44a23835a 0x6e43bb875f144f 0x18644e54a29836a)) (q (w 0xecc50949cb8f26 0x25bc2b84a478fa6 0x294e54285a508aa 0x22470cde511c1) (w 0x1faa539c0a105ee 0x1fae54285a508aa 0x29d600280e91a2d 0x262253bc549148d))) (q (q (w 0x176c4478e3d0856 0xedc53e8933056a 0x1224509846d0eca 0x19ec33c8597080e) (w 0x272c53d81bb178e 0x1fcc3fb85490ae6 0x29ec3508a7c856b 0x1fbc350c477140a)) (q (w 0x1fdc3f982b51527 0x165a15ac54914ee 0x15cc4fa4a778912 0x2a8625182fa953f) (w 0x2a961a781e10655 0x1fc439083f10e75 0x188c33d8a8503a2 0x1b3c1f084750c2e)))) (q (q (q (w 0x152442e8ae90da2 0xf863fb83b30bee 0x326a1f8ca9f0fd5 0x37ec25e877d0382) (w 0x15cc65187931392 0x19341558e408e43 0x165c244846d0eca 0x1ecc39081bb178e)) (q (w 0x1fc42ed857300da 0x1aa2390c7f707e2 0x2e9454a86cf0612 0x1bfc2d185b50412) (w 0x15e432685130e26 0x1fbc23b86c5134e 0x193c2a48a1d0e42 0xfc43f885db0bee))) (q (q (w 0x1fdc15a83e10fa6 0x158466e86b6856b 0x18f419943e18aba 0xfe432e86bf0b9e) (w 0xf845e385530bd2 0x1cfa2bcc56107e3 0x282c4a846c581d2 0x3602390c5491946)) (q (w 0x1974199485d86e6 0x165c2f483f91b5a 0x6ec5e383e10aa6 0x1992199c55d0ac2) (w 0x2a821f0c6b70b7a 0x1aec332866706ee 0x6ec7594a0b946e 0x274c35b8ca3083a)))))) (q (q (q (q (q (w 0x254c6544a958ae6 0x34ac199495386fa 0xf8427943338ae6 0x15cc25e84c9153f) (w 0x15245298a469543 0xad42b98aa10af2 0x15e43f58a468af3 0xecc39045798a92)) (q (w 0x15e615a85790fa6 0x6e4390cbfd0ec9 0xd0415b83cc8fd7 0x165c65a8dad0eca) (w 0x15e42ae8bc70fd6 0x1f4c1d982b50ae6 0x1fae50187ee8af3 0x23843f945798af2))) (q (q (w 0x34ac3c98a530f4a 0x15cc15a85790666 0x152451f87928667 0x280e31d87a491c3) (w 0x185c1958a2103ca 0x197453d86cb0fe6 0x13cc08283410f66 0x104c4328dad19d6)) (q (w 0x6ec5e38597083a 0x2a5433788e10ac2 0x15242b983330fe2 0x1fe43f582b50af2) (w 0xcce0dc8a76856b 0x1fdc3be87230fa5 0x15e615a852b0a5a 0x152452989cb0fe5)))) (q (q (q (w 0x272e1a8886891c3 0x1df43f8806d0f66 0x15e46c488e10fee 0xad427f852b0a5a) (w 0x23862bd87ee8af3 0x1e9251fc4ff0a92 0x15e451f4a47988a 0x13fc4704579856a)) (q (w 0x2a5616087a491c3 0xad42bc8581147d 0xee61bd83b8856b 0x2dc215ac2b50ff1) (w 0x26143c94579820a 0x26163fb877d0fa6 0x2ad63b28de51329 0x2ad44e2c4891389))) (q (q (w 0x158c4488985156b 0xfec4274985856a 0x27a419487ae909f 0x15244c28f609587) (w 0xe6c14e8bba930b 0x197c71486d6959b 0x7e458281d9067e 0x5c61181271bb6)) (q (w 0x4840af4ad18ae6 0x15cc7b04add81ee 0x26162a4898515d7 0x169422a8abd0ad5) (w 0xf945b34af3950a 0x2c7e1aa86ea962b 0xf3257ec12b15f9 0xcc44a74b298552))))) (q (q (q (q (w 0x169c5c889630cce 0x22442f4841d1822 0x2cbe34286b7115e 0x2a7e54f84bd1811) (w 0xad44c28b2f0d0a 0x169c55e8c089693 0x261459786851692 0x128c39f4b49856a)) (q (w 0x30442d38d070cce 0xe3c5a485650bd2 0x261434286b7115e 0x15e4608473f856a) (w 0x302434286b71122 0x3d822bcc4bd0d0a 0x27d468385790ac6 0x1a1435b85490e7e))) (q (q (w 0x22022bcc2b5130a 0x13e2362c4ef0d8a 0x2bac2bc43e187c2 0x22447b045798a92) (w 0x220615a873f8a92 0x1ecc6fd8ab50ef9 0x220458a806d0f26 0x158c3f548818af2)) (q (w 0x220615a8881130b 0x2b5c27d80291801 0x2ad631c85a507f2 0x19b253bc1c314ed) (w 0x15cc3f54b4994ea 0x16e2440c88116a7 0x49c1b58c231bb6 0x2d660db8e188b73)))) (q (q (q (w 0x12f427986c509f1 0x11542f485bd07d6 0x7645b08a170b4e 0x1adc4b98a0b06ee) (w 0x15e44408685115e 0x22422bcc2b5071e 0x2ed41e945298a52 0x15e42948a3e8d8b)) (q (w 0xbd44eb42b5856a 0x12f450f4579933e 0x206438e48818ae6 0x1524509481992be) (w 0x1f4c3fc87930782 0x112445d8a469417 0x294c440857108aa 0x1e4c3e983c11416))) (q (q (w 0x328c15a87f90f86 0x171c09c4a1f8ada 0x15cc25e852309e6 0x179423a8a7c8273) (w 0x218c50983c5111e 0x29ec21b867b0cf2 0x4e43d285710c32 0x1fcc3c985491a56)) (q (w 0x15b42b987f90fee 0xf1670d87648273 0x18fc2ed8a7d08f6 0x1fdc3f981390fe2) (w 0x287c2b986e10ff2 0x27843be41398ada 0x70c64d84ff0a5a 0x176c3d281e52006))))))) (q (q (q (q (q (q (w 0x1fdc3f887b31176 0x15422a84490f86 0x4e452988810ae2 0x15cc65182b5143e) (w 0x1f940bd40558ada 0x14ac550889a8273 0x1fcc1af876489e7 0x15cc69587a50ff2)) (q (w 0x29ec3f9435f8386 0xd7c4a8866f0ff2 0x15242798c9b1416 0x15429585731946) (w 0x274480435f8ada 0x1da40f2875c89e7 0x1f5c48087ae8a47 0x944522467b813a))) (q (q (w 0x197430982b50f86 0x15c422a89510cc2 0x27fc44084a3128e 0x154295835f14a6) (w 0x135202acca30ada 0x388c657435f85e2 0x218e5708b8c8adb 0xd7e1d3835f0749)) (q (w 0x218a440c1fb170d 0x124c5004947910e 0x1c403c825493c3 0x7f4095895e93ff) (w 0x25b40328e4a9403 0x15cc6954a0b908e 0x28fe277895e943f 0x15742b0852b07e1)))) (q (q (q (w 0x7c478f43f18ae6 0x7ec2eb4a478c7a 0x2162529c63d07fe 0x2a861d183a702f2) (w 0x3d4a5b3c7a31299 0x371c0ec4b878c32 0x2e9657e8f92973b 0x2e943fb8a0b1f25)) (q (w 0x36245e38a1f0f4a 0x287e3fb87d30ae6 0x287c3f786a10fed 0x1fcc3e187f90a92) (w 0xfc61f88f608d43 0x15415a85490d42 0x165c14e8a9a8d43 0x15cc0dd8d8907ba))) (q (q (w 0x1fcc3fb8a93143f 0x1a8402a85490ff2 0xfc602a854907e2 0x284c3938aa514a1) (w 0x13ec33c8471020a 0xfec3658a7d0f66 0x1fe430c8947101a 0x15cc3fb85db0fe6)) (q (w 0x30fc3d94679880e 0x1e942bc809d0552 0x2f1c50f87d30cf2 0x169c4b785491b12) (w 0x2a4c3f887f30ff2 0x1fe43e187f30fee 0xfc402a82b50a92 0x19e60c683dc8af3))))) (q (q (q (q (w 0x1adc1af841d189d 0x2f1c53d866f12e2 0x15242b985610a56 0x169c3fc87f312de) (w 0x15e415a87c307e2 0x17745ba46a180aa 0x11dc30c8a0514fa 0x1a842b487ef086e)) (q (w 0x1a7c4b7864f0a92 0x15e43f887f30ff2 0x1b822b4c3f10b4e 0xfc42b4863f15d6) (w 0x15cc64043f18a92 0xa7462c456987e2 0x115422488ba8af3 0x1fa625e87e88d43))) (q (q (w 0x388245dc60b108d 0x2d9a502c4bd0992 0x25cc6eb4a13858e 0x132625e84c916aa) (w 0x400a50fc2a91299 0x1e943f881e50666 0x36245e38569156a 0x1ecc1f880550ae6)) (q (w 0x259400443338fd6 0x2f1c5bc8afd1112 0x1fac3e185731b12 0xfc415a833300aa) (w 0xcce047875e80ab 0x2ad21f8c2b50f85 0x34ac68f456999ae 0x25962b6866c9113)))) (q (q (q (w 0xca404d83bb01b1 0x42c53c816d035a 0xeee3fb834d0efa 0x2714549c8270ec9) (w 0x1fdc3e9834d0776 0x15cc15a864f0f26 0x1ecc02a88910a52 0x2a6e68588588777)) (q (w 0xfaa1ddc3bb0fd5 0x15cc2af8d2b0ad2 0x1542d28af3157a 0x15e62bc83d28ad3) (w 0xeee02a89850775 0x1fae3d98c3b0ef9 0x224c2c7a5002e 0xe8c1d2824b1f02))) (q (q (w 0x2eaa552c4a30cc2 0x15255acc751732 0x3e041d2473f8e7e 0x2d5655a812d0cc2) (w 0x2e6420e865d0ba5 0x39d41ee859703fe 0x128c5aa81c1109e 0xfe4695855309f6)) (q (w 0x2d561f2893f07ce 0x2a9655a8aa512c9 0x2a940e08e7508b9 0x2d542d38dff0c7e) (w 0x1cfc1f28b15127e 0x1541dd83f10dc2 0x182c3018ada88bb 0x25945b68c148c07)))))) (q (q (q (q (q (w 0x1e9404e86e10c06 0x19c309460b9902 0xf74164896b048e 0x29dc30581c11cea) (w 0x180c64088910a52 0xfc41dd86e108ba 0x19847d7460b80aa 0x3cb41ec473f8946)) (q (w 0x27242a3889512cb 0x184c11482470e7e 0x15ac60484550892 0x180c3058abd162a) (w 0x11742b48c810f4a 0x1541dd83f10dc2 0x108449b85d288bb 0x1984818856d025a))) (q (q (w 0x6345ee83a50cbe 0x1b8455a868d12ba 0x2a822e9c3f90ac6 0x213c1ee889504ca) (w 0x159c2e981b3131a 0x1aac3fb45d38aca 0x15b41a0860b89fe 0xa1c337866107b2)) (q (w 0xe9c1d2863f156a 0x37fc370895d031a 0xeec22e85d30b4e 0x22122b6c3f100aa) (w 0x213c1ee889504ca 0x24e22e9c1b3131a 0x25740c68c151c1e 0x320430187a51bfe)))) (q (q (q (w 0x159c2b285d30ada 0xfc41dd86e108ba 0x31a1ddcb5300aa 0xbc46b7445d8916) (w 0x15b612683a318b2 0x174e6ff86071735 0x2d6a301c52b165d 0x130c26446138436)) (q (w 0x1a141f884c99812 0x221602a83bb0c06 0x1a1449bc7e91811 0x2a7c58a80550776) (w 0x1a1430188850a66 0x1322301c0550776 0x3162264c5730d0a 0x76411f8a1704da))) (q (q (w 0x14cc79d801712e6 0x180c36f85730992 0x1541dd868507e2 0x181c7c083a88993) (w 0x2e444b18a17025a 0x107460884a31e1a 0x14ac44886b71a0e 0x30b42b4868507e2)) (q (w 0x180e02a83bb0992 0x1a143018b15126d 0x1541dd84c90ad2 0x22162b98c068c07) (w 0x2c5444284c312a1 0x13242b486030ae6 0x130e02a83bb0d0a 0x22447c0812d1821))))) (q (q (q (q (w 0x3e0409644c98ae6 0x30244a884bd07c2 0xe9c5f384c9162a 0x25cc1bb837f17e2) (w 0x115458588af0d6e 0x1a141f884c30dae 0x6621f0c0550776 0x51c0a5800902f2)) (q (w 0x5a0cccc11109e 0xbe40cc86df18b2 0x169c13788bd129e 0x3b4463a8b9918f2) (w 0x1a1458586b70bd2 0x181c64181d88333 0x25c40cc8c2d0c56 0x1a142b385631da2))) (q (q (w 0x19e41d341998aca 0xddc6178bf11732 0x159476889710332 0xeec34283e1142e) (w 0x2eda0ccc05507e2 0x14a44b6884715fa 0x31d21ddc8d91122 0x197457b8127128a)) (q (w 0xfe42a985c909f6 0xeec2d388910a52 0x1b8450280550abe 0x25b21f0c3f10332) (w 0x25b209cc8d90272 0x132600484c38fca 0x6641f885299402 0x18fc64284c88aa7)))) (q (q (q (w 0xfc437082f50aa6 0x171c5fc45538332 0x128c08f88d91286 0x154c0028007098a) (w 0xf860cc86e107c2 0x5ea2a9c2f514c9 0x130c5c685530252 0x11545008ad11e92)) (q (w 0x154e50285730ad6 0xf842a985a70271 0x4e60cc83f100aa 0x9544a28017109d) (w 0x130c6428d9f07d6 0x159c2b18a0b108e 0xfc417a8a050272 0x22c209cc19900aa))) (q (q (w 0x4e402a83bb1176 0x13221ddc19907e2 0x13142a388190256 0x36041b781d887c3) (w 0x15ac35083e11846 0xbd41dd8b1515e6 0x4e402a8b4f140a 0x2d9a1ddc19907e2)) (q (w 0x309400f80250186 0x367c11487a512be 0x211c0c681930256 0xeec640896d1416) (w 0x66409c83f1169e 0x257c0f9871c8327 0x3d2412881d914e2 0x115422486a10c22))))))))) (q (q (q (q (q (q (q (q (w 0x2d3c5028af30ad6 0x15cc36f80550332 0x7cc2e9838c8777 0x4ac6cf895f1d42) (w 0x64c1dd8a0b108e 0x66402a813907e2 0x16e47e9857a8273 0x1f141e48fd70f4a)) (q (w 0x66409c806d0ae6 0x6620c9c549056a 0x13e215ac13900da 0xdac2d385cb0a8e) (w 0x62c09488d91666 0x302458a8faf0e7e 0x120a0c5ca0505ea 0xad42b9818b1e42))) (q (q (w 0x64c17a80550272 0x27d4521418b8332 0xbd41d1824d0dc2 0x33cc0958f58856b) (w 0xad41dd8f211416 0x64c17a818b169e 0x4e60cc80550272 0x1a1471084a30a51)) (q (w 0x22bc52a833a8317 0x62c2d38b4f1baa 0x1a1461582f51c42 0x64e22a8a168317) (w 0x66409c818b07e1 0x1fa4669405580aa 0x2209cc0551392 0x62e19f8c850252)))) (q (q (q (w 0xcd400480230535 0x8c6d8419985e6 0xeee40987a4856b 0xcb21e4c2970f49) (w 0x1a240ec43e183ca 0x1a1c4b943f19476 0x9c00d84268907 0x13260128204898b)) (q (w 0x1aea294c2051a99 0xdf46e945538b12 0x1fc454c87e08acb 0xf641bb8b2a8ad3) (w 0x16e60eb8b2a8b13 0x13522e3c08f1b45 0xf64667858906ee 0x9340338db489ab))) (q (q (w 0x174e011883e8b13 0x180e28a851b0e4d 0x1e9233cc31b0705 0xd0414e86a19d8a) (w 0xa7415586a08e7f 0x311439f83ce8d43 0x340435d473f87a2 0x90c2d547e586ce)) (q (w 0xaec440829518d2 0x3b4c5ff47e98c7a 0x2cfc1b88a470a76 0x20fe2d585d69033) (w 0x86c4f888b90b55 0x2ffc19f89451b22 0x36fa442c1f90c7a 0x1e40e442eb85d6))))) (q (q (q (q (w 0x110c32548b9818e 0xa5223ec47d0afa 0x111c24548bb8486 0x24e660885f2926f) (w 0x1bc24a1c1070de1 0x15f42338e3900a6 0x258e10d8392929f 0x27c625880db0e3d)) (q (w 0x14400a820b17f5 0x6ac13f827d01a6 0x32a105c309035a 0x82c1e848b99172) (w 0x3440d4420b87a6 0x57a068c1070282 0x2ba20c8c5930322 0x36140d14a018766))) (q (q (w 0x290e0038d58940b 0x247631d824d1239 0x166252ac2330739 0x29de0df8a65931e) (w 0x7b419c81990679 0x2cb20ccc63b049a 0x27c7934a9f80ce 0xcec0fb8c8a9543)) (q (w 0x19c43ef4aa5867a 0x2b6e0fc85d695a3 0x2882574cfd70fa9 0x1622535c6df14d6) (w 0x27aa2c4cc9115c2 0xeea4f5c6df03fa 0xeee36f8087013a 0x2bce043809d1ded)))) (q (q (q (w 0x3d5a57ec16f1359 0xde40ec4b2d87da 0x320c5954b2f8702 0x2d3e18d8d00967f) (w 0x27a25a9c90b0edd 0x6e42c949e9976a 0x1c2194b558ac6 0x129666984a496eb)) (q (w 0x1f543e287550f29 0x2dc65b887c28f2b 0x2e3630684471441 0x2e461b881ed1979) (w 0xf40ad8bc70b31 0xf7a066c079019a 0x87c2f8415b8386 0x215642a83d29737))) (q (q (w 0x3c922c4c5a50b11 0x22a414c4ba58486 0x1b7c38d4bb58dbe 0x209641289768e37) (w 0x1aec2c08b931281 0x2ede3f38e709727 0x3c025ddcda70db5 0x1df25f4c3a502d2)) (q (w 0x26544bb87650902 0x1b6c2c185851122 0x82a240c5730fc2 0x2fe63e98bf78552) (w 0x3ab45fdc9950ec9 0x31643d2809d17f2 0x17c02c848104da 0x1b7c0b4839f02f6)))))) (q (q (q (q (q (w 0x2745fc448185e6 0x9943d28aff180b 0x120477383a7047e 0x27473f8bf88903) (w 0x9b45f88c590f4a 0x1b7c24085630db6 0x6ec449448197d2 0x75c2404bf98ac6)) (q (w 0x15b4595448183a6 0x1b7c58b824d1326 0xdec4c6456d8db2 0x302604e820a980f) (w 0x304611f82b918b1 0x1afa60ac3771f31 0xf6233cc6b70cf2 0x9dc1954c1b86ee))) (q (q (w 0x309607784a6983f 0x2ede1788bb70749 0xa52613c26d1b2d 0x22ba264c2970992) (w 0x3c417e45398a72 0x271629e89c49853 0x2f6a615ce971122 0x2cfa617c895037a)) (q (w 0x313e132826d142e 0xcac1de80d50dd9 0xacc15783cf064e 0x18ec2bc43bd87a6) (w 0x6f470c46ed849a 0x320e15e8fb898c3 0x31d2643c5db14f9 0x1d1a646c1d70d22)))) (q (q (q (w 0xf623a3c66f0c2e 0x5d264ac23f0aca 0x24410540498092 0x19a40988c708123) (w 0x3662098c68d0db2 0x82e0d581ad022e 0xe9433687e7094d 0x309625e8c24992f)) (q (w 0x32661d1824d0b4d 0x6ba4ecc9d90f5d 0x22cc6054c9b878e 0x1f4a459c27f0502) (w 0x8bc477484b9096 0x6ac1cd804d001e 0x141c393439b8352 0x11c43934c0b8a02))) (q (q (w 0x86c7d2447188ea 0x328e1ee83db08eb 0x163c448858d084d 0x97c18688ee8b1f) (w 0x3440a0820f001a 0x360d6814307a6 0xf3c15682b1163d 0x16945eb40d187a2)) (q (w 0x275429581388283 0x17c14941398ae6 0x50e091833517e6 0x1b7c65e8c111bbd) (w 0x3600683ce861b 0x13fc49448ef8096 0x24a61f9859d1366 0x1efa58fc3c709b9))))) (q (q (q (q (w 0x1f0a653c7cd069a 0x3a6c0ec484b9096 0x1e561c787949957 0x9ea657c2dd0739) (w 0x7b41864cc98552 0x1b7c6088d4303aa 0xe861b183a0861b 0x1b7c68482b91c39)) (q (w 0x76415e830c999f 0x22186c3a1199e 0x334e36f8d0b1ce6 0x1dba676c1ed0e05) (w 0xf4c1ae865715f6 0x231c3b587690b3a 0x210c01581990eae 0xa7410f8ced0012))) (q (q (w 0xb44179876d19a6 0x1d8419c8af7067a 0x98c75d419983da 0x195c1e7842d0dde) (w 0x6b430081070bfa 0xb443b687690b3a 0x32e419f895f110a 0x1dbc3ab87610016)) (q (w 0x2cca083c76b010e 0x41c0048b35088a 0x204c114824b049a 0xdbc63783710436) (w 0x1b7c18681990682 0x41e0f6820703aa 0x126a0ccc4210be5 0xc3626e84df095e)))) (q (q (q (w 0x6aa222c1ff0ba9 0xd0c1a483af1d56 0x6b41e983d1022e 0xe641d686ea8edb) (w 0x3c0a442c1a51842 0x22140d483291cc2 0x25404d888592b6 0x1db41d78349118f)) (q (w 0xbf23b6c3d107a6 0xe9c1d28f5515fe 0x2cce26081a095f7 0xe9a01cc03902c5) (w 0x6d42ca4b3582f6 0x264c5954cd38ac6 0x48c7674ced8db2 0x2f942d48c9099eb))) (q (q (w 0x247412682bf013e 0x33e60768f6499ef 0x33fe1ed83131945 0x34060b180b702c1) (w 0x2cf2682c0631a89 0xe9a29bc5370a7a 0x10845df4b3d80be 0xbd45cf85f307ce)) (q (w 0x26a4083442185d2 0x39cc15a8fa51e6a 0x322c6a7810505d2 0x6b2083c3310dbe) (w 0x3e8215ac0a51236 0x23745c64107820e 0x1c643fd48dd8dbe 0x1f8c49487fc8e33))))))) (q (q (q (q (q (q (w 0x29f43f947e38ffe 0x185c36d850b1237 0x152469285d90c8e 0x1f8c23b89a51592) (w 0x1d14370863d0fe2 0xcd40828e0f0f4a 0x4ac09183311a9e 0x142e17a81071916)) (q (w 0x3e9436d821f0b1d 0x1b841d38afb0c0a 0x181619883d88b1f 0x163c3858ca103b1) (w 0x18145b981bb02f6 0xba417982f508fe 0x41c645802b003a 0x24822c7c3310a16))) (q (q (w 0x2e7c082821f1f4a 0x1816174833105ea 0x8a422f85ff0fe5 0x191c0d68d1f0526) (w 0x1f8c30c87f28fc7 0x31c13382548fc7 0x1dc423683a71243 0x1e94154808d0c9a)) (q (w 0x18f4494880a811b 0x6a40d68169011a 0x20543f687df1022 0x353c19a81050fc6) (w 0x322c095858f003a 0xcc417a8b9f0bb2 0x41c370860505d2 0x2244590892a811b)))) (q (q (q (w 0x3af42f585e903b2 0x18162af8b208b1f 0x89c0d482871089 0x31d436d89df0d5e) (w 0x18140ec86050abe 0x158c11f8b348fc7 0x36b42f6859103b2 0x250435f8b5f07d6)) (q (w 0x1b842c7863f0fc6 0xba417982f5011a 0xac00e8335020a 0x322c198850b020e) (w 0xcd43a28d1e811b 0x4146458d4f011a 0x1bc3f9408d8662 0x142e3f881078fea))) (q (q (w 0x17b63b489b30ec5 0x13f635f84ff09f9 0x23844e447e3843e 0x1b6c2a48c5d162a) (w 0x1f8c0ec842104da 0xa4c36f8d2915c2 0xcd417488c90536 0x23412583310006)) (q (w 0x4bc08289bf05ea 0x1f8e179808d0006 0x341a3f6c4bf0951 0x1aec35f87ed1a56) (w 0xbd43f1852b0ae6 0x234001812f0662 0x142a3f1c7a505e6 0x50c31e8b990cde))))) (q (q (q (q (w 0xbd4168870d0dc2 0x320412587e30006 0x1e9404683350e06 0xa4c10f84208287) (w 0xbd45cf84251192 0x92c19a833105d2 0x383c3d28143011a 0x50e1288a9e811b)) (q (w 0x175a122c24504e1 0x1b7c634842589e2 0x205615487de8fc7 0x21165c087ed0d75) (w 0x24da494c4771881 0x5e46524937883a 0x26fe48383a682f3 0x322128c6df04a2))) (q (q (w 0x3a9a039c00300e6 0x2a7e04e80c98552 0x2bee14e8e010f49 0x1e925c0cccf066d) (w 0x40946cd8105056a 0x76426c836907b2 0x3bca15acb8105d2 0xe845434b81849a)) (q (w 0x2e7e6be80088743 0x2efe19d8a35116a 0x2efa62ec2b506da 0x333c0ec4bbf856a) (w 0x17f2645c36906c6 0x1fec3ff8ca18b3a 0x221c6524abb9576 0x193c55485ab13d6)))) (q (q (q (w 0x91c3fe8abb1006 0xe8c11483a5014a 0x31745df82b51a92 0x31b42cd85fc910f) (w 0x8a433b88870ffe 0x91c1b180a50ffa 0x2efc15a8d490746 0x21c14047ff98ba)) (q (w 0x1144af845703b6 0x15ac6bb81c71f02 0x1b6c3458f21162a 0x8a445a86d718c6) (w 0x328c1b5826504d2 0xe8c1b48363074a 0x31745df82b51a92 0x29440042b58ffe))) (q (q (w 0x322c3d28c5d056a 0x25bc51d40a5977e 0x7b41b48cbc856b 0xa744d14369857a) (w 0x185c26c81d91a7a 0x16c419d4457954e 0x3f522b5c31709b3 0x115c3ffcd0906d6)) (q (w 0x221e0828b7088af 0x1fbc3ff82b915fd 0x136617684d88fff 0x20022b5c56b0dad) (w 0xa0c7638d691a96 0x200c2d8833d0676 0x1b7c3fd85a90ad6 0x2ffa26cc29d09b2)))))) (q (q (q (q (q (w 0xb043b384d90b62 0xda40ec83631a7a 0x41479144d98ffe 0xda40ec83630b3e) (w 0xa74666456b8ffe 0x1fec6ab8d3d1002 0x15ac19d8bff062e 0x185c1b481d906c6)) (q (w 0x140a26cc7ff09b2 0xa7416082831ad2 0x34f42d484570fee 0x2ffc18b82ed1aae) (w 0x1ffc36f833d0676 0x288a141c36309b2 0xf6414181050582 0xda40ec428386c6))) (q (q (w 0x3432141c2830ffe 0xcda1b1c2130c26 0x5fc19d43698506 0x18643ec417f820a) (w 0x193432388150552 0x136642487d288af 0xaec3d245038f4a 0x167e23d84688ad7)) (q (w 0x32a2d8c08f0eb9 0x23ac0ec46138372 0xdcc43f47ff842a 0xc60b8c7a902b) (w 0x21fe0fc863d18d2 0x2a9e0e182c107bd 0x1036204840d0c8d 0x3642554cc95052d)))) (q (q (q (w 0xcf419d8d0903da 0x7640f683c29577 0x1b42958d028787 0x1dcc7f88790977f) (w 0x6ec5b94c5d8eb2 0x32560e18fca9917 0x2bfa667c1690335 0x32fc6714d038586)) (q (w 0x30561768e83182a 0x37cc62eca4918b9 0x5fc0d44cbf835a 0x3634385842082ff) (w 0x10861b68aff1e3a 0x2aec04683a10671 0xcf21d0c36d1a12 0xdb4671870b811a))) (q (q (w 0x343e01290089577 0x1f9c47685c90e39 0x146be833f12da 0x1bc3ed45c985ea) (w 0x122037c7d90fae 0x2bc0698119030a 0x1264ca808f1352 0x2852057c70b0671)) (q (w 0xdc4057418588ee 0xc6c4ae470b83e6 0x285634286648fb7 0x25ea15ac0550569) (w 0x18f4440497b86ca 0x2e7e2618b9e9103 0x213a5e8c63d17a1 0x309c5c0484f87ca))))) (q (q (q (q (w 0x1ce0e980729703 0x29d244dc3e71135 0x15cc69840f181e2 0x2c7e2688b1e94eb) (w 0x1bda335c66b192d 0x2b8c0a146f783a6 0x2b8e34f830e8287 0x3a52591c3671645)) (q (w 0xaec37b4c27837e 0x3360d880cc8def 0x59a64bc69f1b65 0x64c36c4d158396) (w 0x64e34285e907d6 0x39ea691cbf10db5 0x3f47d24d25853a 0x6c406181a3057e))) (q (q (w 0x1ec415815e9a53 0xe8c1d28d29031e 0x1d943d281b10066 0x6ac4ca8087013a) (w 0xedc30f418f824a 0x34c60dd85928c3f 0x1b621b4c36900d9 0x292c3b24d398d32)) (q (w 0x34f63f08a4b8efa 0x1b42b981c30382 0x1dec3d24d4386d2 0x1df23bdc087013a) (w 0x7040d68d47821a 0x352e6a183da9a93 0xdac1b485731a79 0x368c3f843699a96)))) (q (q (q (w 0x352a1b5c7e10eca 0x350c1b482c50a3e 0xda66f287c2858b 0xd8a036c2c500d9) (w 0xb160ea806d06da 0x1e921b1cb7300d9 0x37a41ab451f83da 0xb14036836d0bd6)) (q (w 0xf7c67981d9058b 0xf7e57f806c86af 0xd5e036836d06ad 0x34341ec896b142d) (w 0x75c0e98d091a06 0x33ce0368abb06da 0xbb4275863d107d 0x338c0ea8b8f1646))) (q (q (w 0x13ae036836d067a 0x33ba3b1c9a90ec5 0x6ec0e187631366 0xd8c036852b09fe) (w 0x4344ca87568ec7 0x14ac3b187e11bca 0x6ec0e1806d118a 0x219c036476386c6)) (q (w 0x2742688c5c907f 0x7641ec82b90f4a 0x1afc4628c15107e 0x70c0dd806d06da) (w 0x22241fc76306c6 0xcec0ed810519f6 0x28dc69783170fca 0x1b41b686bf0bb2)))))))) (q (q (q (q (q (q (w 0x1d8c1b181bb107e 0x15cc57a8bbe8113 0x20fe04787e10ec7 0x1d64426c84d0ee1) (w 0x6ec044836d107e 0x22603683630386 0x23c3b18df31351 0x70c46280890ebe)) (q (w 0x2bd45ff408986c6 0x33ac2958cbe8ec7 0x23143d28c370bb2 0xdb435081bb0386) (w 0xd8c047808900da 0x1b41b6808f0ec6 0x21343af40898112 0x1b41b680890eb2))) (q (q (w 0x2261b181bb0386 0x2bc0fc8fb70f49 0xa74036836d0112 0xe84210436387be) (w 0x2261b1808900da 0x2c8c0ec8d0915a9 0x1b41b68b5b058a 0xe9c7c089b086c7)) (q (w 0x1a440ec8fa51a12 0xd8c0578cc10426 0x224645836d07be 0x170c35f43a180da) (w 0x1b6c2c2858d0dc2 0x84c0fc81c312d6 0x1b41b680af16e6 0x2bea210c3a10112)))) (q (q (q (w 0x3254164458d83b6 0x1084162858d19e6 0x154c4fa458d8112 0xd5c0ec869109d6) (w 0xb142c68d0903f2 0x224036836d0842 0x2260368aff0742 0xa0c64084eb03b1)) (q (w 0x1b41b68d0903f2 0xf7c1b182c50112 0x3d02162c089066e 0xa2c19bc7a50112) (w 0x2bc04480a50dc2 0xb1403683df06da 0x1f940cc86b8814b 0xdb4697813b062e))) (q (q (w 0x2241418d2b014a 0x1b455d8ce3066e 0x30544548afe814b 0x2241418d2b014a) (w 0xf62052c06d066e 0xcdc04482831fc6 0x1b6036836d014a 0x15a2044c1cd0339)) (q (w 0x242448e40a5813a 0x385c636413b9922 0x90c5c08c7d0282 0x6662d281d9160a) (w 0x2882141c2511921 0x36ec14b428b8c6e 0x3a9a19bc909058b 0x262c45c87a3013a))))) (q (q (q (q (w 0x5c3d2806d15d2 0x2424128819905f6 0x10cc0e9826d000e 0x4cc31b848b09e2) (w 0x2df452683e7106e 0xfa45108573157a 0x3e8427c43578dbe 0xc4848405052e)) (q (w 0x18dc136826917ae 0xfa4510849d157a 0xa8c1f383570dbe 0x1df408587b286af) (w 0xdb64df8bd686c7 0x240c3d943a18dbe 0x20021efc77d0fee 0x10863da877f122e))) (q (q (w 0x204c0b143df87be 0x13e40108027005a 0x39dc62c44eb824a 0x163612586df0e06) (w 0x1b7c00b84eb0012 0x2fd41ef857301e2 0x19bc2b98b7d05a2 0x3c424e8665099a)) (q (w 0x3c615183e7149a 0x1df4644850d0fa5 0xc47d450d8fee 0x13e42028027005a) (w 0x1fbc2868017024e 0x1b7c078806d05ea 0x2df415183e70ae6 0x1274332866f149a)))) (q (q (q (w 0x26e46ad40f186ae 0x2df436f812703f2 0x14360788573002e 0x28c68082230709) (w 0x20d21c2c5d111f6 0x1f4c3fc8ae71196 0x10c0d88ca52026 0x7c4633816302c2)) (q (w 0x2fd400380e9070a 0x1b7c00b8a530a1a 0x293416882a307ce 0x1994266857316fa) (w 0x3c455e8357093a 0xe1616883de8547 0x19bc2b98b7d149a 0x1436151849d0cca))) (q (q (w 0x6040be80590345 0x1ddc1ae87cc82fb 0x1df439187c28b87 0xe32348cae90ff2) (w 0x1f8c6858bff043e 0x294c43d81f90012 0x23643fb86910f4a 0x15cc36f82a30a1a)) (q (w 0xa8e0788b7d157a 0x19bc2b98b7d0709 0x2934151806d0cca 0x6cc44e4385893a) (w 0x1a4600b8fbf0a1b 0x1a440ec825717c9 0x1c1c280171152 0x15cc151806d17ea)))))) (q (q (q (q (q (w 0x3c41ab849d157a 0x1fba151c5730fde 0x3c9c79e43578ae6 0x5e4454885b03b2) (w 0x31640ed81f10512 0xb4436f8703074e 0x1fdc3d9824b05ea 0x15cc5be8a5310b2)) (q (w 0x293415182f501e2 0xf7a078c357157a 0xa8c17a80f1002e 0x2df433282d10cde) (w 0x3c62b9849d149a 0x7c45e8821f1535 0xfe45c184f882f3 0x1b7c36c83eb0cc2))) (q (q (w 0x30ec3dd428980aa 0x1abc27c42a39fbe 0x198435d43858cca 0x30441c1838509c2) (w 0x76436f85cf1802 0xbe417a812d169a 0x13b450a8fbe87bf 0x2d3442c8b9d07be)) (q (w 0x1e721efc5731faa 0x3d7c55086918086 0x2c7442c84f1173a 0x2ac42b980170b9e) (w 0x2d340ec85330dbe 0x3d7c0218d148d43 0x342436f8b9d1542 0x1ac400481d9002e)))) (q (q (q (w 0x2ac417c86650d42 0xf7c5a685330dbe 0x234c34846a18ae6 0x21646088b9d1542) (w 0x14cc0ec86a109de 0x3c436f8b4d1562 0x1a462b983df002e 0x283c36d826d18b5)) (q (w 0x234c0e58c67144a 0x2e743818aa11822 0x5c07880550dbe 0xf7c42c81d90ae6) (w 0xf7c00b81790d22 0x2f920bcc5730dbe 0x1fba1efcbd1043e 0x1eca0bcc57302f2))) (q (q (w 0x1e943be82f51876 0x15cc0bc8a53002e 0x17645a387f882f3 0x361c36d46918fe6) (w 0x13b434885ce8d43 0x15435086df0cda 0x241c12381408d23 0x1a443f747238dbe)) (q (w 0x8640ec83a50e46 0x19b427685cf0bae 0x5e62b986df02f2 0xaec136848f08b5) (w 0x300412080591512 0x1a467c48cdf0302 0x1d7c3b08ae50ee1 0xaec23b8a190e47))))) (q (q (q (w 0x18c4368297053a 0x276c22d47638852 0x1d8c035809f091e 0x176400180771802) (w 0x175c2e7821903b2 0x1fcc47987c280d7 0x1ac0044077813a 0x1a4445e8a531322)) (q (w 0x13bc33386b10676 0x7640788ab107d6 0x13b42eb85cf0432 0x1540bc866d0946) (w 0x1e92035c6df0ae6 0x175c0ed806b00ee 0x1b7c0bc866d09da 0x22e451c894c80d7))) (q (w 0xf6460b801f0fa6 0x99400480170f4a 0x111c21882290486 0x1ac40358de10e36) (w 0x3c455883eb0cce 0x175c2e7821903b2 0x15cc33684a309da 0x1ae2b987ef0dbe)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,3246919721736663646218),(11,123160269013145),(28,65289410679054060817121415),(31,954875282531164297),(36,3210093790334648975377),(42,16309264599),(48,8707673947492133757067),(51,111612980969628),(53,616567590331074663801702219954),(54,1581239),(55,73148646198845036336513074),(57,53199119357152700186869899),(68,554663635604186041877978579088),(70,1121499123834839191),(72,35737349513233),(82,126458199146543),(83,117659959230615),(86,106114751733806),(87,1121499123901980838),(100,824241199543345166),(102,557135888647129120346935074961),(104,1747463180235800593),(108,34456525915544701768908806),(111,534854176828936409132123234440),(112,842274297670418578),(120,8966135555948604465332),(131,1089999760469581874),(152,9335146993666779160754),(153,9298253517067185127626),(156,9187514500331140153544),(157,8781708649255543365801),(160,8966176092743833829514),(161,1090000867967852683),(166,3154460689),(173,1013416031379914897),(186,2139948428184489377798),(188,73450766955286901938413748),(190,8117405149934226931858),(191,828762940777127962),(194,37481164997557533987733576),(197,7932924208295196278922),(199,544758603948255617896730910746),(200,4564091871487704361947860422541448),(201,9335174031210549403860),(204,614091710400100373837368385704),(211,1745010705),(231,138548129792015),(232,222104838832168),(239,544998784011919447),(241,4611951761045328355370),(245,15503966254),(261,224853819105294),(278,32340684347767820887670790),(290,8707705472689860870283),(296,1058470172212813963),(315,130845172359183),(316,14027382798),(321,1058470172212813999),(324,344406966321056587715037903919908218364054),(325,9298230999068712730796),(335,1819489987075645487),(337,1116992769655955481),(346,134156727894237),(354,76171108344370892744507534),(355,515041091202301341315915432076),(357,105564995960976),(358,8634112159971199967296),(371,563008782662639633),(373,968375087236817043),(387,112434676557185976996888658),(390,12470512452018630737938),(391,9150621010532305518689),(409,102264245534735),(411,76171108344370892744507531),(427,14967038048),(431,1094477525533655194),(432,36269877760486248263516184),(433,12215058455),(436,12483526683),(437,126458199670798),(438,8781708649257959383210),(450,616567590404861635698158518422),(451,1116998273120780440),(453,1116994424628682904),(457,8929061902373466005673),(461,32340979549721143571333138),(464,1058470172212813994),(476,869290946692645017),(477,8228090131721684828175),(478,37783138013371832862171174),(481,589330187723301519778324537516),(482,123708011569168),(483,14362787863),(484,1071953479747092526),(495,1040455770481967273),(496,463901001544753174),(497,216059672625224),(504,75264598406561666725937320),(507,12027736550504988753992),(518,7248355399),(519,102816619380883),(522,7416487435122425118868),(525,1135044011537080521),(528,9150593966942228054066),(530,71939609680768615469858967),(535,73450582433781526690152601),(546,589329584920666234191384739974),(549,1071985919098724522),(551,9150454343809243480161),(555,9298212961022514954287),(558,554658800196141051985079140488),(568,27381104721),(570,101716906614955),(574,6510190640),(575,106115221586095),(576,9335065933821288833197),(577,1121529912375287977),(583,15034097808),(584,544999333096513592),(586,34759827421229969580310534),(594,73148498588876850224324808),(605,73148498588876296307228806),(609,133603213631627),(610,8560262142083443318919),(611,8302034749395301539980),(612,71939572589096243238879400),(618,75264561364439886183399599),(620,12885360687),(626,76170960360533007784484912),(629,39548914407453328377836146605748813959),(633,56628540203050),(638,136904768749752),(641,12886327352),(645,1089999768120098866),(646,869290946961055897),(651,5792971277609987088524),(655,100616656707630),(657,8486322008206566809616),(660,589328978649876424612765630598),(663,1094492919300546707),(667,1139539913442271385),(668,9335174031208602861721),(672,1121523314298642585),(673,75264635291046463315312792),(674,614086269754220192650973413528),(678,1837521980522823709),(681,9187577550726460014753),(684,4575211411229903487004),(690,136902151184556),(692,126458199146510),(693,97318390079534),(694,626468692498543533470875304111),(695,6510280721),(700,8781492448434741321784),(708,1094503917570973871),(710,69521462717971249627226246),(711,626472924439938016662775038118),(719,4697759758),(727,2535588433980928219984616793473064),(728,100065222246415),(732,1089973926376087722),(737,9150422813657874776121),(739,6912925713),(740,1094506113641406611),(742,136349643571297),(745,1089993170043920519),(755,136349106503695),(758,8486466123397393989648),(764,8302034746649475285145),(769,1837521980254421017),(770,139103322087597),(773,136354005418040),(777,68009751991577410062631048),(783,563013732276854829),(787,37480722275694266527842348),(802,544988887131889720),(821,8966135554849025515698),(827,1135035763991093344),(828,75264192533143952200892568),(829,8486367065094702358570),(831,36272091640008664647409713),(832,112434676561689027270869044),(833,112434676557185976996626482),(839,1058442681200550027),(843,1117027414004564148),(848,1139531664554606765),(849,8929174493463661822102),(862,1121523865060548665),(864,1121523865061097589),(866,1116992773347090480),(867,4612231011160998477872),(881,213856219643910),(882,563016481592983602),(883,216055242899462),(884,842273746907775115),(885,213308745809960),(886,1058448728513847352),(887,222652312666118),(888,224851335921670),(889,824194469963718682),(891,589312355587743259894876323974),(892,216057524879400),(893,32038452888361113923944458),(894,220455571390504),(895,3187043),(896,162181455118376),(897,1004405532986228875),(898,3186987),(900,95665632583745),(901,1121499123834757255),(902,842273747377537158),(903,544998784011919398),(905,213310893555784),(907,3350835),(908,8634112177563386011744),(910,73450729886136376067539078),(911,3099395317538511470598),(912,79173226340411),(913,9298023806542314602512),(914,130307833077937),(915,224306009833544),(917,10402054158),(918,1824024375511933004),(920,14362288225),(924,36271058496239748084465688),(925,1486246156517867590),(926,4381495706021814894946548746158214),(927,127005874462780),(930,1058448728514674830),(931,9039972015756733325373),(935,2515315931222764106895402796941352),(936,4612231017761222754369),(937,126455515504777),(938,35738087784477),(941,544988886595018799),(950,35738087776304),(957,1071985915743019023),(962,55616380669045303061651592),(970,8265006121918684160056),(973,8191300207120281772121),(976,819750799357165583),(977,105562780344367),(979,67706745750898610778406958),(980,73148646198845033249505318),(981,14832722058),(984,117659959230487),(992,544999332425244697),(997,116010826260627),(1000,102815746982026),(1005,74962440589999571635273880),(1010,1121515066753458342),(1011,133605830647955),(1012,73148535446313658018480273),(1013,12215058479),(1014,134706416476306),(1023,842274846687944858),(1027,864792845160382608),(1030,76171477315281164759916679),(1033,71937986182618902122774670),(1034,1121523865665069209),(1036,75264155680200296123195561),(1037,56631359103050),(1038,864786795631280208),(1039,1117019166458323040),(1040,9150621011629736509529),(1041,8486186887577254764633),(1042,102816283287577),(1043,4362534929),(1044,1094503917638443206),(1045,119311441690777),(1046,66528238952536),(1047,1035907085978312785),(1048,824256599686439062),(1049,100617260703894),(1051,9150657044280013029574),(1052,71334740879533037279838348),(1053,37480722275684918531293224),(1054,463901001410535466),(1056,601709892007997355495731306649),(1057,828762948495417479),(1058,1121529362283692178),(1059,133603213631658),(1060,4362534959),(1061,105565599793208),(1063,999917328266371207),(1064,481917598943272974),(1065,66526963753040),(1066,544984488548507696),(1067,1139544861915750605),(1068,1094477525801844870),(1069,544971292731129894),(1070,1121514516997619865),(1071,1135043461982617785),(1072,71937727887666724293689483),(1073,8965959889170965151878),(1074,999917328803635350),(1076,66527366414392),(1077,1062978716488294539),(1078,71938207521027039251513483),(1079,12550815758),(1080,3691192334),(1081,837771247731761298),(1082,139104596893867),(1083,68723839295544),(1084,725165861937872960),(1085,1044962122311065775),(1086,1121523864993988761),(1087,69823804974938738677637293),(1088,1040428282691068039),(1089,828762948696744074),(1090,160950038792278780000107315206),(1091,12483526807),(1092,15503966230),(1093,126449743486998),(1094,128100017651799),(1095,3099395317540793450536),(1096,139103322218696),(1097,1139531664957218976),(1098,106115288629401),(1099,8781690611216795689130),(1100,963870386218524806),(1101,9187573049875746185429),(1102,106114617548960),(1103,1040432131183337622),(1104,9150593984536427307062),(1105,1121530462063755417),(1106,9187573042176412975271),(1107,9150593972441799458873),(1108,106114953126063),(1109,869296444989079705),(1110,71937986182620551390273670),(1111,1139547611231617208),(1112,15973753047),(1113,8633913975194752696334),(1114,12550815883),(1115,842269349062525062),(1116,4543774792309250267780996622565512),(1117,8781708621766947348646),(1118,1139547611231699122),(1119,1094504467595583658),(1120,1139547611231748312),(1121,123708011643033),(1123,2398342472199779450895),(1124,1040432130981970062),(1125,1134992872366907451),(1126,8486340029205837258813),(1127,8781492448434473517195),(1128,66527366266918),(1129,116560246309013),(1130,999917329071677587),(1131,1094498968694833299),(1132,1094498968694874259),(1133,842274297670213779),(1134,9298217483321827008684),(1135,481918149437284378),(1136,15034163292),(1137,6899906536868456636566),(1138,6494024117452704669832),(1139,74960485190085164005523606),(1140,126456051392551),(1141,102816753819802),(1142,16040878255),(1143,26598766360467848302870543),(1144,544999333096259609),(1146,455616342022563348727372857480),(1147,9150639008432972570679),(1148,828762947891413043),(1149,71939720181062681064751242),(1150,1116998270905163831),(1151,9150639005139001606187),(1152,463901001343385614),(1154,463924642386993199),(1155,1071985919098314891),(1156,1071985919098216587),(1157,66524816007216),(1158,139104059564125),(1159,16980344949),(1160,128108541304966),(1161,1117027414004408500),(1162,30790016974873),(1164,139102986346675),(1165,128651249909840),(1166,1058448728514699406),(1167,517946946456313882),(1168,4746598883509989897574609851596936),(1169,463901551636135983),(1170,35737282330638),(1171,134698295296056),(1172,15033565265),(1173,1139547609688015048),(1174,869282697402212432),(1175,68726658138172),(1176,83568722632727),(1177,68726658039856),(1178,66528238952504),(1179,128108138733771),(1180,8597218688323166732438),(1181,864790646137094288),(1182,134704738697416),(1183,123709622509772),(1184,136904298930380),(1185,1841985993033465862),(1186,1116998273120706712),(1187,1094477525533565062),(1188,9298280542513307254996),(1189,544999332425170969),(1191,309514329224274049293581664262),(1192,1121530463070650568),(1193,1121515067424448672),(1194,102262970523665),(1195,8486326530506415587462),(1196,106115221422129),(1197,17833685210871661313736710),(1198,9150454355355659141272),(1199,1094477526070509718),(1200,1013431976446238880),(1201,8929061901823307538601),(1202,106115220496426),(1203,7248289809),(1204,1013431976714641568),(1205,1067450430144184464),(1206,133603213631642),(1207,133605831188693),(1208,1121530462063894697),(1209,136905573990569),(1210,1269782),(1211,5838684185),(1212,1094498968359362743),(1213,100617461899411),(1214,563016481593032760),(1215,1071983718934585510),(1216,9187491980683735875734),(1217,68723839270941),(1218,123160269078702),(1219,1013431976446304413),(1220,68726658187338),(1221,109412682498185),(1222,106115221397657),(1223,123709622419609),(1225,134702725243050),(1226,213009),(1227,3959660566),(1228,544992186270679065),(1229,515043509127709532471063355532),(1230,385050),(1231,1099011914909311159),(1232,59380540907593),(1233,7248551984),(1234,794716),(1235,7248609377),(1236,180241),(1237,869291488797147158),(1238,5838921754),(1239,8120967241),(1241,56630755123222),(1242,68725987016733),(1243,10402586649),(1244,1040432130579177622),(1245,100616656593031),(1246,66527366496326),(1248,66527702081633),(1249,8966176068551625236614),(1250,1013431975439179921),(1251,5838921742),(1252,8486502191785355919560),(1253,544992185666691097),(1254,999917878962176135),(1255,109413756493959),(1256,1121523865061089449),(1257,9187577553475373555912),(1258,1121520017039089872),(1259,623996742240588306150480822446),(1260,864791193677791286),(1262,56630755123282),(1263,1067476821644869837),(1264,972895727079022663),(1265,14026637416),(1266,824256049930616982),(1267,8191327264458147504329),(1268,1116998272919207993),(1269,8523413698177427456135),(1270,1121523865060974759),(1271,9187550532427432263849),(1272,28110587807869520008265734),(1273,1121529913046130869),(1274,15772475614),(1275,47832514355250),(1276,8966176093294126874824),(1277,8781695141208057888968),(1278,1139547611231781084),(1279,8633859946850014077069),(1280,4612231004564666982459),(1281,16040943662),(1282,9298226487218318581908),(1283,128108541313191),(1284,76171514204267911373553831),(1285,1094477526070435974),(1286,1121529911972389045),(1287,9298276039463033012434),(1288,66527366496343),(1289,4219216619129252588058329817145386),(1290,1139547611231699154),(1291,139104933011692),(1293,999917878961627271),(1294,8389460045),(1295,4362461226),(1296,1071986469458690252),(1297,1179670),(1299,3691192337),(1300,8301872591221211742263),(1301,128101225758808),(1302,8191327264454119915534),(1303,4575337528513956421720),(1304,999917878961111057),(1305,35737819275289),(1306,101167352135815),(1308,95667175825457),(1309,1099011914909532372),(1310,36573880323514957748928556),(1311,73450471757835527735664806),(1312,1053945129088696492),(1313,1071953480082743435),(1314,842270997323333770),(1315,1121523314097250473),(1316,3959660558),(1317,10201727063),(1318,133605831123122),(1319,224855966466058),(1320,1842040971433844776),(1322,481917599077490714),(1323,76171477315273469722001586),(1324,1040432681274515591),(1325,1013431975707648145),(1326,12953321529),(1327,1053937981860438159),(1328,186368428949510),(1329,139104933011676),(1330,8302025739450220544153),(1331,544999332492271641),(1332,139102986576077),(1333,9335115480016877265119),(1334,8597223194669492920498),(1335,95667175825468),(1336,118209782145162),(1337,73448995856160250357997706),(1338,1013428127618662560),(1339,8302025739450220486801),(1340,3691200537),(1341,68727262240860),(1342,68726658236496),(1343,15905652816),(1344,15906250832),(1345,8781708649249972691019),(1346,1094504467595583709),(1347,824257699600760999),(1348,8781442908838840983698),(1349,134697892724818),(1350,1013431976244961424),(1351,116004383023126),(1352,68727262240828),(1353,9664208952),(1354,106114751537198),(1355,11879120976),(1356,56630687957006),(1357,601710797078850408706309668998),(1358,9187451394952519974969),(1359,100615380803631),(1361,66498742309027761852973196),(1362,6899911046515867697290),(1363,1013416031379906705),(1364,75264413790487296104325262),(1365,66528238764073),(1366,8929224049554385174726),(1367,9187451429043555442842),(1368,9187550532427432255689),(1369,76171477315286115515269330),(1370,76473708774692820130119832),(1371,1094504467595583690),(1372,11878801468),(1374,1139544311555875029),(1375,1139531660124684344),(1376,8191327264457341984921),(1377,74960485185570012660121622),(1378,6241755206),(1379,1842016232757452818),(1380,794712),(1381,1237018),(1382,71937542897744650761879567),(1383,58830449516621),(1384,9298023770806375309376),(1385,563016481593188444),(1386,599232499111769452597506064552),(1387,1071983720075436198),(1388,9150679564477508681926),(1389,8781690634857772146863),(1390,65289927079803932852248712),(1391,968390481809039495),(1392,102816082534539),(1393,8486502173637977514081),(1394,68723839295536),(1396,8265145753304180457519),(1397,14967038044),(1398,1089993170044461257),(1399,8929264585249633525961),(1400,134704335314994),(1401,130853696225295),(1403,1094477526137757862),(1404,101713214709819),(1406,47832715681821),(1408,71939646596776408078729384),(1409,8929061901822569136274),(1411,12415672368),(1412,63227757641747),(1413,136903762043084),(1414,8523395679932774801543),(1415,1121502421899804825),(1416,68725986951245),(1417,9298280542513307295960),(1418,123160135016604),(1419,139103993299117),(1420,1139541013624946888),(1421,1777761),(1422,1121523865061171353),(1423,100061464420422),(1424,139102986543277),(1425,9335174024060367970472),(1426,139104932823221),(1427,139103993299149),(1428,35738154893359),(1429,1089973926376145066),(1430,13355319343),(1431,136901614207129),(1432,4243228575144386101324),(1433,8117526775161846710412),(1434,842266599276822666),(1435,1121529912375042229),(1436,968382781602865235),(1437,102816619602074),(1438,102815746875531),(1439,1089973926577488042),(1440,1121520016703463627),(1441,76171514204267913521299656),(1442,1139539913442173128),(1443,68726658236513),(1444,601708380666223871826343821459),(1445,8929237560353267286214),(1446,9187519004481060266153),(1447,134702456807590),(1448,824256598410534972),(1449,9150233614644098236432),(1450,9335065933273478963345),(1451,68727597441077),(1452,106114617417873),(1454,71939757254709658328088714),(1455,1139547610359202005),(1456,139104597401773),(1457,1121530462131069129),(1458,563016481593065532),(1459,105562780327978),(1460,224854490382385),(1461,544992186337779753),(1462,1269774),(1463,1121530460587360364),(1464,12483526678),(1466,13691871379),(1467,106113610752145),(1468,8966117537701804040339),(1469,1121529913046376658),(1471,106114214731921),(1472,1058470169796796589),(1474,1121523315305160857),(1475,563008783803490351),(1476,9335169527061232910508),(1477,66527366348848),(1478,1071986469458690257),(1479,1139547609419415733),(1480,9187482952041386860713),(1481,76473745668181519452856504),(1482,139104530170037),(1483,6979706897),(1484,139104597393585),(1485,136355080093873),(1486,842272097640358027),(1487,1094477526070386822),(1488,544992185599590425),(1489,6980116528),(1490,8781708621217057087630),(1491,111611974123661),(1492,15637020720),(1493,9150454355355390812312),(1494,614085966415816481548637372512),(1495,32038674276311596202786826),(1496,102816082509963),(1497,1013428126947156118),(1498,8228117150570334437518),(1499,1094498968627798197),(1500,1094503917571096746),(1501,9335115474514553749642),(1502,6510313489),(1504,224854087524358),(1505,68725651284021),(1506,1747432393037717551),(1507,123709890822301),(1508,35738087759897),(1509,129205167055002),(1510,1094503917571219669),(1511,119311374639250),(1513,133603213615274),(1514,8781708649256617066634),(1515,1058470172212674698),(1516,106115020095641),(1517,106114483224721),(1518,133603213394067),(1519,990879889489027212),(1520,139102986313901),(1521,128106460790951),(1522,1040428282691272873),(1523,12550750355),(1524,12550815917),(1525,67707852753721205614714937),(1526,91812442529806),(1527,1103514961828012178),(1528,130304208887976),(1529,98416425255046),(1530,8966135548799832473746),(1531,4362461198),(1532,1139534413736288413),(1533,1179674),(1534,68723839295505),(1535,1040432681274695830),(1536,71939609680754869359984774),(1537,35738087718941),(1538,1572911),(1539,106114214764697),(1540,4362469423),(1541,1837521980254511180),(1542,517946396499173414),(1543,1121523864994062489),(1544,1071962826737049773),(1545,26391433494545),(1547,1071983720074961031),(1548,563016481593163832),(1549,136902151151792),(1550,9187577560622870315190),(1551,8780902410904737595407),(1552,213858702778378),(1553,1094492919233421465),(1554,121510397894811),(1555,76473745672679621185970321),(1556,1089987120515678387),(1557,1139534415682281617),(1558,1139547611231772898),(1559,106115288473745),(1560,6510166030),(1561,8929287110393790283914),(1562,5838921775),(1564,385046),(1565,3691372569),(1566,6510166063),(1567,463901001410535438),(1568,123154966773841),(1569,4827785482279452340122483097518254),(1570,4362567727),(1571,1171482),(1572,123157516845110),(1573,1425434),(1574,1425563),(1575,76473745411448850015985837),(1576,562985691509047338),(1577,164378196393990),(1578,17531121683048928624328710),(1579,55919534564749182701256838),(1580,1071959527463968938),(1581,1071959527463968941),(1583,68726657777681),(1584,106114617385105),(1585,1139547061408858292),(1586,9298276039463032791218),(1588,8781690634858845749382),(1589,8966189605742276296870),(1590,9298276039463032750258),(1591,1071958427885191337),(1592,121510397894802),(1593,9335151482422194176171),(1594,139104597393580),(1595,139104597393579),(1596,130307833036971),(1597,71937949244090909535092874),(1598,1139539913509036205),(1599,102816082665626),(1600,15772401839),(1601,106114617516185),(1602,968374537145409671),(1603,563016481056284752),(1604,136349643186265),(1606,139104932937909),(1607,73450730043779953600913542),(1608,1058470169796796554),(1609,1058473471284658342),(1611,9298249010711395762232),(1612,1035952721415782575),(1613,117659958198286),(1614,8486321992267675230262),(1615,435806883542358030672054009992),(1616,517973337956999210),(1617,106114953076896),(1618,138553498763357),(1619,9150449853946866901047),(1620,1121502421899878560),(1621,1013416030574543001),(1622,1013432525933666450),(1623,517946396431958042),(1624,8781690634856295686279),(1625,8781442908838773792903),(1626,123709286916241),(1627,130307766091985),(1628,1071953480082710663),(1629,1004399485672153223),(1630,8228076619823022727334),(1633,126453501706266),(1634,134702725259445),(1635,1067475718978773158),(1636,35737282363430),(1637,8781704123665549222057),(1638,66527702081584),(1639,8117288054694178029595),(1640,486447590205251631),(1641,9335065933272942092441),(1642,15638143161),(1643,1094503917571219657),(1644,963886882651439303),(1645,56221839824645732097507474),(1646,1121524415823773900),(1648,497712046973484638866670493838),(1650,517972787932479526),(1651,9150422813659485626426),(1652,9150404799260976144438),(1654,9335142493365686681770),(1656,136902150955161),(1658,100615582834826),(1659,8929282580403937681553),(1660,98416760938639),(1662,14295900304),(1663,106114885968032),(1666,14027415695),(1667,8597218688323234226386),(1668,106115221545133),(1669,1071953480082833547),(1671,1094477526070321287),(1672,792729752825061391),(1673,9335151508264073207980),(1675,69521204589670402100478086),(1676,65289927187896921448718471),(1677,76472675432724834878128272),(1678,1071984816164249742),(1679,1425430),(1680,136904298733721),(1681,1139531664084787368),(1682,1071952929722081295),(1683,8634098642579275219111),(1684,4462563443504489131659619105603720),(1685,15503966383),(1686,73146875099735434166681735),(1687,623997044361362731071933178036),(1688,8302034753247350628509),(1689,900812294585450633),(1690,106115020071065),(1691,136902151151776),(1692,9335169527060293648564),(1693,517972787999858726),(1694,14362542224),(1695,1134986279256858716),(1696,71939831077705953421156518),(1698,14027415690),(1699,10201260055),(1700,1013416029835681806),(1703,101167351849095),(1704,9187577528183787217063),(1706,788225054022451334),(1709,9150657044280012767398),(1710,6510133262),(1711,1135043460975263849),(1712,14462490573459618586630),(1713,1103480874954039442),(1715,1094475876803190950),(1716,9298230999068712468650),(1718,1117021365884239977),(1722,74962440810696296556298390),(1724,128103306305670),(1725,8265136729060617158800),(1726,12550594707),(1728,968375087236792473),(1729,76171477315281164759933111),(1730,16913375373),(1735,56524108186546687029100686),(1736,842273747646120104),(1738,106115221545129),(1739,129205167063215),(1740,224852074258438),(1743,1094477526137757831),(1744,6899911046515666509959),(1745,56630687440910),(1748,70730720759141332610760839),(1749,76473708779200820555489452),(1750,136903225057464),(1751,1040455773703315625),(1756,9335169527061232910513),(1757,9298230999068712509610),(1758,16322417233370934451429382),(1759,968375087236792467),(1760,1040432681274720431),(1761,8523238036351483216022),(1762,8523413698179507732623),(1765,309521584107523976551708655656),(1766,1013416030842986649),(1767,71939609680763665520124038),(1768,517946396499173398),(1769,1121502422503882920),(1770,136901614297260),(1772,8523413698176957669511),(1773,824254950418882710),(1774,102816082665619),(1776,1094503917571096749),(1777,828762948898177171),(1778,10469466139),(1779,10469466126),(1780,1139547611231748280),(1781,126451555590243),(1782,589328978649876424613101191302),(1783,3948067134974747607087),(1784,66498447125093785481150608),(1785,963872585039691799),(1787,47832514355238),(1788,151044402599570505968350543878),(1790,8781447412438468468878),(1791,1139544311555645621),(1792,3221610534),(1793,35738154885145),(1794,265742617134940179),(1795,90068884541281916531621932),(1796,8228072111824878878862),(1797,118207768879242),(1798,11878653990),(1799,1237039),(1800,222654258888719),(1801,32989308665885),(1802,563008783870550063),(1803,837769598330101899),(1804,106114617442449),(1805,123708011569297),(1808,1099011913835569335),(1810,9150688561780017922200),(1811,117659959230490),(1812,8744797145060078903469),(1813,8781442908838773768327),(1814,3154329617),(1816,601710797078850408706309669009),(1818,98967926202513),(1819,68726658179120),(1820,1837537373954220104),(1821,6863017558368784269427),(1823,8781695141208057888977),(1824,15772401710),(1825,10847144907794660253719),(1826,66526963572783),(1827,74962182506741865060286606),(1828,102816284008587),(1830,76473598089726430331855014),(1832,468430992672481327),(1834,30829527068746484547903494),(1836,8781708649254805168267),(1837,9150449853405433594033),(1838,37783396465968691091505192),(1839,8781474434586323828871),(1840,213858971246598),(1841,1121530462734844057),(1842,563013182521401386),(1843,1013428677374115933),(1844,8302034751044568981649),(1845,1013431972486389905),(1846,270248417060904986),(1847,6979854353),(1848,1094498968627724434),(1850,123708011520153),(1852,106114684526745),(1854,4827792911429812183138106617438374),(1857,1121529912375124149),(1860,68723436568605),(1861,4381530368342877992108297727049862),(1862,9298167937122211668057),(1863,2250768520160596942870),(1864,274752016621166614),(1865,8302025743848803926161),(1867,1013431976714248337),(1868,11878801464),(1869,123708011618457),(1870,1139547609687752872),(1871,3691102215),(1873,68723839295535),(1874,32989308600349),(1875,6752183906659150979086),(1876,2029367053930761338907),(1877,2176950012070290743302),(1879,481918149437308975),(1882,950361788171845811),(1883,4206317070396749398031),(1884,3154460710),(1886,1089998668676251814),(1887,73451025250240728497700998),(1888,1071985917487882413),(1889,123314344774359895815847946),(1890,1040432681274704047),(1891,76171514204267911373545639),(1892,517972787932577842),(1893,12416589889),(1899,91816201084998),(1900,8117382631936224346265),(1901,1121529912375025817),(1904,8302034751047857315985),(1905,9187491980680044454033),(1906,101167352037399),(1907,9335169496821240537242),(1909,47832447180817),(1910,139104530211029),(1912,1071953480082833430),(1914,130304678666394),(1916,819750799357165594),(1917,8781708637711678005421),(1918,62871559003796005113151628),(1919,463924643527843887),(1922,8780897904556331155471),(1923,102815948292142),(1924,129205166882838),(1925,261224173362364431),(1926,9187573052623585460403),(1927,1135030261869453392),(1930,66526963794007),(1931,563008783803351057),(1932,102816283287607),(1933,1049439880529387670),(1939,8781492448434943303822),(1940,117659959230511),(1941,117659959410840),(1943,6715299437806151417880),(1944,6715299437806151417870),(1945,5838856217),(1946,8781474434036165386382),(1947,131407344877615),(1949,1139547609419391129),(1951,9335174031210079502548),(1953,100609676410927),(1955,101717107900569),(1957,468430991934283823),(1958,9150404794861318774800),(1959,66524816048183),(1960,8560262142083443261511),(1961,59380137992239),(1962,1053939631262097546),(1963,5369282607),(1965,66524816007215),(1966,133603213615258),(1967,134702188167317),(1969,16913268892),(1971,8389402653),(1973,12550750222),(1974,35737819275281),(1975,563016478237319197),(1976,9003105606937009922230),(1977,139104530284725),(1978,12483526703),(1979,100615380738087),(1980,12483674268),(1983,8117346603139205382289),(1984,10470252679),(1985,11476009007),(1986,37782510950181813489213480),(1987,134702188298408),(1988,12483518599),(1989,66498483964537087903039633),(1990,4381495706021261492624337325392006),(1991,139101979648157),(1994,9003105606937009897652),(1995,7969817691493806317718),(1997,9150679564477508722886),(1998,9187573050975391776947),(1999,8120967255),(2000,1425559),(2001,94012204007450),(2002,98967926169768),(2003,128105185681579),(2004,8966090515553142882451),(2005,4243233079294842822703),(2006,12483526670),(2007,102816283852946),(2008,97313691721775),(2010,1103514962096447634),(2013,139104597393589),(2014,65288156192370657376403591),(2015,138553498763361),(2018,99517682008208),(2019,106114953125934),(2023,11677737034),(2024,106114483200145),(2025,9150422813660022513722),(2026,16644243553),(2031,8120967193),(2032,1139547609419407541),(2034,9298275989428407902297),(2035,1135030261869453400),(2036,136354475212888),(2043,136349643186256),(2050,54407565547911714012545164),(2054,69521425950599285541626006),(2058,9298276039463033053394),(2060,563008782662492177),(2062,563016481593188412),(2064,66498041350774506225090708),(2067,16912711777),(2071,25390246454815972804149254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c19d80170719 0x186c447407780da 0x2aac4d383470a26 0x1ecc35486a708ee) (w 0x101c3f984318fee 0x2c841f546918bb2 0x7643f782590d22 0x1b7c2eb85cf0432)) (q (w 0x86403b857309da 0x1b7c27685cf0bae 0x31b458b857309de 0x175c10c81d900d6) (w 0x199c276866f0b9e 0x3c402a86df0cda 0x1de0d08f7480d7 0x68c02f80c70399))) (q (q (w 0x32dc7bc86918342 0x5c02a826d04de 0x9c238dc06d0ae6 0x1c6c0d080651c1a) (w 0x3de403a87a500aa 0x3c40808d7903b6 0x7d40ec81fd0012 0xbec2eb81f9002e)) (q (w 0x1ac27685cf0946 0x1c6e36f857302f2 0x18bc6ad83350511 0x1a1436d81d30dbe) (w 0x13c419e476380aa 0x1b7c2e885d70d62 0x139c2e286be8f3b 0xe161c285ce8fc7)))) (q (q (q (w 0x1e7419a832f0fc6 0xcf22e7c6650dbe 0x7646d781f5084a 0x1b7c2e7869d0ec6) (w 0x1c6c332806b01e2 0x1084151877c884b 0xa8e12b83df0f4a 0x1b6a1efc3510fed)) (q (w 0x8940b182a31c9a 0x174434282d103b2 0x173e56b83eb1642 0x88c3b1cb2103b1) (w 0x175c1f584e70b9e 0x15cc36f8ad70ba2 0x38c00380f100aa 0x5e42128bf501d2))) (q (q (w 0x173e38d866500d6 0x5c12981410545 0xa22151c1d303e2 0x173c15181d91642) (w 0x3c402a85730d0a 0x3a4003866505a2 0x5e438d842517ea 0x1b7c1c2428980d6)) (q (w 0xe160438fac8547 0x28c14680b304e1 0xa361cb87c28167 0x6843e18de50739) (w 0x2cc14b822904ce 0xe12059c0550dbe 0x2fc413782970342 0xe0c15c83dd0166))))) (q (q (q (q (w 0x2ce0ff80550dbe 0x1f0c3e988cb079d 0x173e03f81a083ff 0x1540598b1d03fe) (w 0x90c0a040b38682 0x171405987e28f3b 0x232c3e940b389ce 0x66c14685c58f86)) (q (w 0xa5405d82291946 0x28c03e82bb08b6 0x15436f8cc711f6 0x173c7ba407d886a) (w 0x1f602a807d0f4a 0xf6402288b916cd 0x99400b87a50152 0x5043ce89370452))) (q (q (w 0x1744358807d1bc2 0x7641f582a30166 0xa245078b4d1562 0x1c3f380e301d2) (w 0x19942128bf5000a 0x5e403582d10e36 0x1ae07885730dbe 0x1f63fd84f30f69)) (q (w 0x361451040b3934a 0xd8c0d640bb80f6 0x5e63f587a48283 0x119a144c5731309) (w 0x1b7c3f784771506 0x90c264428d8ae6 0x36ea212c1d90547 0x1092279c6df1f4e)))) (q (q (q (w 0x235c08144258dbe 0x2ff43b345d19ebe 0x6c440188790f8a 0x3474043828c8e37) (w 0x176414484f3084a 0x1832144c6df00d6 0xa3636f8459089a 0x13f436f84751b75)) (q (w 0x15cc27e444d8ae6 0x13f62518b4889e7 0x4040c081a11e1d 0xa2c1f2828d09fa) (w 0x1acc1c087ef08ee 0x74c6b4824f09e6 0x1b7c141844d084a 0x15cc03580f100aa))) (q (q (w 0x212433d444d983a 0x35a4114834106fa 0x94a279c6df03a6 0x6847f347e39c2e) (w 0x1f8c17c839f0202 0x1afc27f84e10cda 0x8a4146807d09e6 0x1b7c0e98d690516)) (q (w 0x5c03580f100aa 0x13ce22687a50ae6 0x1f45ae84291f9d 0x1b7c11482470492) (w 0x7643d2857300d6 0x10a461e87ee8fc7 0x1e9427987e30c2a 0x15cc36f8289089a)))))) (q (q (q (q (q (w 0x11360d08fbe8513 0x40403e828b051a 0x1e941148247073e 0x9441418bd7002e) (w 0x1a745078f950946 0x15436f828918da 0x1f62b9806b01e2 0x91c144c70b03b1)) (q (w 0x267c5eb800913ae 0x284a279c25105ea 0x241c48481a10392 0x23741458253051a) (w 0x1b43d280550dbe 0x13cc2b980170202 0x3c4035807d11b2 0x266c5b342538452))) (q (q (w 0x2e3451081c907ca 0x99c13481810342 0x94c0e982650492 0x1e9402a86df0452) (w 0x15cc00b810100da 0x1ac03e88d909e6 0x3d4c3f7424981e2 0x2ba4124860f0c2e)) (q (w 0x1b42b986df0f4a 0x90c162424980fa 0x4140438e0903b2 0x1f436f8b711f5a) (w 0x602129c2490506 0x2ec0d042c5920e 0x404129819d039a 0xb1407880550ae6)))) (q (q (q (w 0x92414186df11b2 0x2f5a05dc07d00da 0x7641218253866e 0x92405d81271bb6) (w 0x94a03ec6df00fa 0xbe433640bb8dbe 0x84c4f242498946 0xcf41e18fa084a7)) (q (w 0x1f40e986df15ee 0x1e944248ae88507 0xdc46c183c3066f 0x74c03686df0682) (w 0x2ba404e892489e7 0x7b403685730f4a 0x28fc4bc460f83b6 0x1afc10f82828e17))) (q (q (w 0x13bc3368a0f0662 0xa0e30780f109d2 0xa0c12984f30679 0xa0e03e85730c1e) (w 0x101403a84130d21 0x173c1f543318012 0x1541988f8907f6 0x4042b9806d00d6)) (q (w 0xa0c4c588d901e2 0x1acc1b981ff09f2 0x3c43328a0f03b2 0xd04385828300da) (w 0x2247d64331867a 0x240c080870142 0x15cc36f8d0b0532 0x40419b806d00aa))))) (q (q (q (q (w 0x23642b980f106e6 0x1c2c19e834100da 0xcde21388388113 0x99c00d84f3891e) (w 0x10d400480a104ae 0x342c14c82951a82 0x2241c685f1002e 0x1b7c19884e109da)) (q (w 0x1ac07880550ae6 0xa0c46c806d00fa 0x672044c33d0e16 0xf4c574417d82fa) (w 0xcc603685730f4a 0x21c0e681a31f59 0x404198829b0576 0x1b402a85730dbe))) (q (q (w 0xcc6132826b053a 0x6822e7c05f0301 0x173c7d6819f029e 0xcc400b829b010e) (w 0x2240ec826b04ca 0x15cc36f833d0682 0xa0c46c80f100aa 0xa6c68f40898e16)) (q (w 0x6840c080650b9e 0x6040ce43318dbe 0x1d603c8075039a 0x1b402a85730662) (w 0x236408081050e16 0x49c078828303b2 0x90414d40898112 0x3eb4043833191f6)))) (q (q (q (w 0x1c2c0ec80891ef2 0x226141807d0dbe 0x17c619a84ef0cd9 0xa74307c3d30fa5) (w 0x1f4c46583d08d23 0x355414b87c3053a 0x7647bc806d03ee 0x236436f8fad010e)) (q (w 0x1fc2385c0890506 0x1fcc3fc87e3990e 0x20d63f784770fee 0x1ac333832f1146) (w 0x20e6044857300fa 0x21f4330891109f1 0x1a741b9885d0a66 0x15cc00b81f71072))) (q (q (w 0x2242f8806b01e2 0x68412081809073 0x27c004483f852e 0x1d415d883e909b) (w 0x7dc0d181cd109a 0x682433c06d00ea 0x1d443382031f12 0x1ac02a86df03b2)) (q (w 0x224141806d0ae6 0x3c441c81010e16 0x3ae43d2407591b2 0x2442381f70452) (w 0x80a385c1db173a 0x1c2c0bd8f811c92 0x22403a82f512da 0x1d603588d90506))))))) (q (q (q (q (q (q (w 0x1aec044c3410c1d 0xa0e58584f90cc2 0x283c5cd84e1084d 0x123c22d83eb0506) (w 0xa74135826d0746 0x304462d823f1e4e 0x1c2e36f80550ae6 0x9ac13682bb09e5)) (q (w 0x1f0c2be879489e7 0x11b42478d29194a 0x13241348267066e 0x74c33c81d309e6) (w 0x1fba3cac6bf0682 0x123c3ca8fd11e1e 0x9a4133833708da 0x15cc36f84f30992))) (q (q (w 0x3efa3cac1d300aa 0x15408087ef107e 0x1b7c26482670ae6 0x10d4014870b000a) (w 0x1f4100802d0006 0x81400f802501e2 0x20e60e9806b00ea 0x12d43fc854f0e71)) (q (w 0x1c6c23b857d0afe 0x4dc01c81650ba2 0x1a7c26888390073 0x281c20385730d62) (w 0x145fa84e10f2a 0xa43858f950d3a 0x940168003086a 0x74c1008205003e)))) (q (q (q (w 0x3c4035807d00ea 0x138426880389073 0x1a7434f800517ea 0x101c07880751f2a) (w 0x11343f740398ae6 0x20e413580390202 0x3e2402a8573140e 0x2fd427087950d62)) (q (w 0x1c2c7ca869d000a 0x7c0168003086a 0x94078807d0052 0x1ac03a8201040a) (w 0x102c39c403983a6 0x1b7c19842018b6e 0x1fe42ec891a8663 0xcc43d2444d80fa))) (q (q (w 0x504385c087013a 0x20e62bf87ee8f2b 0x2fd241fc57309fe 0x131427680a3000e) (w 0x55c0d8848f084e 0x1f9c2e741578ae6 0x18e0318434898b 0x116c24780a11099)) (q (w 0x15cc1f2807f09fa 0x28424744fd80aa 0x13b427984271bda 0x6740a880f717ea) (w 0x1b7c27e83eb02ae 0x331c299806b00aa 0x5c1988063098a 0x1ac403e80390ae6))))) (q (q (q (q (w 0x3c403a8f950d3a 0x1a741a0837f03fe 0x18e07880751f2a 0xe403e870b1f59) (w 0x5c1bf8d0882af 0x7fc03e879483ff 0x3c403a8f950d3a 0x28a279c5730072)) (q (w 0x40427ec005000e 0x19b2385c1cd033a 0x213425181a101c6 0x131402a80790142) (w 0x21f423b844c8f2b 0x18e0cf80630e36 0x1d47ca869d04d6 0xcc426287950e16))) (q (q (w 0x55c279807d0072 0x1c6e2b9805501e2 0x1c6c14a826700c5 0xcc426287950e16) (w 0x1f402a85730dbe 0x1d47ca869d0072 0x18e279815701e2 0x55e08080e311ad)) (q (w 0x11dc226883f0cf1 0x13cc03180170fde 0x3c42b98f950d3a 0x2ca031c1d300ea) (w 0x99c3d281a1194a 0x15cc1d38229047e 0x18c03a806b00aa 0xe9a059c0f102ae)))) (q (q (q (w 0x8fc14d444d9946 0x13ce043809d0f4a 0x2cc0b486df0356 0x2e6a059c0630072) (w 0x116c41583370506 0x6c01383a3091e 0x9ac15d80a30046 0x132414d829d0572)) (q (w 0x331c381823f086a 0xe403180b3002e 0x1542b986df03a6 0x1d403e806b01e2) (w 0x58c0ca80808073 0xc63783371a32 0x18c142802e80c7 0x18e10e8003086a))) (q (q (w 0x234c040c18910c5 0x8740b1806302ca 0x13bc27681d90436 0x31b45078b9b09c2) (w 0x1ac07880550dbe 0xe403e8633002e 0x201a031c573091e 0x2ce299887d163a)) (q (w 0x18c059821f03b1 0x6241d240638072 0x34640b186610ba2 0x76459784f912e6) (w 0x20d409280f10a66 0x342c051801b004e 0x1ac36f80630532 0x15cc00b803900fa)))))) (q (q (q (q (q (w 0x1fc41fa894e80c7 0x15bc23480d30816 0x1d9404789951352 0xa5405087a68167) (w 0x9cc0ec82bf0532 0x342c0508008832b 0x1b7c141c2bf0532 0x18c0ec8573002e)) (q (w 0x362031c2490072 0xa0c0bc43378606 0xe403181d90492 0x1e22141c6df00ea) (w 0x1d943d980b3144e 0x1d4035828308ee 0x6543d240b380c6 0x42c4d48c390ece))) (q (q (w 0x18c05987b50efe 0xe403a85730dbe 0x2fac45240638492 0x193c3ea83bd114e) (w 0xf642b987b503b6 0x7644018213042a 0xf62059c38f0ae6 0xa0e1098195842a)) (q (w 0xef43f1834b0e71 0x2b2423b8b470bba 0x153c3f887b30fa6 0x26943f987f90a96) (w 0x76c1c7864f0506 0x134403180b303b2 0xe403a807d00d6 0x223c4d087f080c7)))) (q (q (q (w 0x2a443e183b7076a 0x1fcc2a5854f0c32 0x76410387f9134a 0x3e5433785730fde) (w 0x1f403a803900c6 0x15436c403980d6 0xf443e940638072 0x5c0938dda80eb)) (q (w 0x2a7c574407d8ae6 0x1b7c12983c30f4a 0x2dc2059c1d300da 0xf0c15f81cd1a36) (w 0x2cc0828c390f4a 0x15cc01c80550dbe 0x1f40ab81d300da 0x3e2403b40b381e2))) (q (q (w 0x5c3d2820302ae 0x3c42b986df052e 0x9b41378bf100d6 0x2cc02a81d90db6) (w 0x6847d640778072 0x9bc0788157039b 0x2cc02a81d90db6 0x55e26280870072)) (q (w 0x1f4c101c2b710a9 0x1fdc3b284771592 0x1b40cf81b10fde 0x55c7d6857300aa) (w 0x1b6c1378087098a 0xe40598a6303b2 0x5c473415780aa 0x1b7c0ab829700ee))))) (q (q (q (q (w 0x9b45f8806d0ae6 0x15453181d90db6 0x347a03bc0390166 0x1dc08285f11a82) (w 0x2cc0ec86db04da 0x1de01c80550dbe 0x1fdc35588230d51 0x55e4f480b38fde)) (q (w 0x3e54342806b0cde 0x81e03b85730072 0xa0e400881f1759 0x193413084310c4d) (w 0xed64d28477134e 0x11a440482770401 0x110c1da840b135e 0x12d423b89a70c9a))) (q (q (w 0x1fda100c9a51592 0x329c3d642778d4a 0x2b2413b8200876f 0x1fdc49a87f08403) (w 0x4dc141820104ef 0x1b0c36f84d1040e 0x3e54342806b0cde 0x8062b9803900ee)) (q (w 0x81e36d8a8107b1 0x1fbc1a083bd88ee 0x19bc342827700aa 0x3e5403582010ae6) (w 0x6a203bc03900ee 0x1541de420186c6 0x31f40ec43bd8072 0x2ca1bdc01706f6)))) (q (q (q (w 0xef41a0837b0ae6 0xe403b8f950cde 0xed2059c57300d6 0x2b242ed85190a26) (w 0x144c0c2437b8fae 0xed656481858a32 0x1fdc1bd834d0f6e 0x19bc2fb86c304ee)) (q (w 0x1dc01c80b31f2a 0x2ce2b987ef00d6 0x266213bc8211591 0x270413b437b86ba) (w 0x76403e87f70fde 0x1b7c51086170c56 0x1540598b270ae6 0x298c01c807700d6))) (q (q (w 0x298a03bc03900aa 0x1e1a059c03900aa 0x9de3dd87dd1466 0x5ec02f8dfd1511) (w 0x2840e543bd8756 0x7bc01b802f02be 0x17441de824b0012 0x1dc12480f10dbe)) (q (w 0x18c33084ed09de 0xba1dec573002e 0x7bc01b8169188e 0x13bc1de8947074a) (w 0x1dc2b9801709da 0x3eba1dec0630cc2 0x1dc12483bd180e 0x1de21dec0630cc2)))))))) (q (q (q (q (q (q (q (w 0x1f543eb87dd1332 0x80221ac8490863 0x2082100c3a502d2 0x1dba22dc6ab126a) (w 0x80222dc45b132a 0x18c3308077077a 0x804418895e8403 0x1dc27780630cc2)) (q (w 0x104c53483ea80c7 0x53c2758a9a8403 0x1dc2b986df002e 0x1b7c718414f8cda) (w 0xf941288634877b 0x116a128c003080a 0x53c06383a702d2 0x3c402a85730402))) (q (q (w 0x199433780b300d6 0x53e03b80390682 0x53c00b83dd070d 0x204c22c862904aa) (w 0x21641fd802707d6 0x3c42b986df04a2 0x25e433680b300d6 0x1eca0a7c03900ee)) (q (w 0x4141a082018652 0x1dc4bc866d05a2 0x88436d814f09f2 0xe402a821b042a) (w 0x1da0a7c06303a6 0x16341fdc66d10b2 0x1ac2b98017024a 0x49603b806312f2)))) (q (q (q (w 0xa644f484350f49 0x2cc2b986df07b2 0x8c014814f00d6 0x18c4bc8125025a) (w 0x10c221ac0770492 0x2ed44f4843187a6 0x8c21a829d1f42 0x15cc092812d0052)) (q (w 0x1dc03189790492 0x10c2092c06b0166 0x21640138e2b053a 0x1b6c36f81d304a2) (w 0x1542b9847f13d2 0x1dc4bc866d0072 0x13e40a7806b0166 0x1dd2096c063024a))) (q (q (w 0x1eea218c7811246 0x27a4218891511e2 0x2b7c4e144218842 0x1dc07883a10c52) (w 0x10c602a80390db6 0x94404e8f551ed5 0x1b6c218842107b2 0x1542b9812d0f4a)) (q (w 0x19b416881d30072 0x1dc4bc86650cde 0x13e40a7806b0166 0xa0a096c063024a) (w 0x9c14c829d1346 0x185c1288859005a 0x19bc0e980550db6 0x11fc36f806b12f2))))) (q (q (q (q (w 0x13e42b9812d002e 0x19b4332814f024a 0xe403b80b300c6 0x5ec7c0858c80c7) (w 0x4b627083fa824b 0x5741a086ab1fd1 0x7bc01780a10396 0x13fc2b9812d006e)) (q (w 0x2cc33784e709d2 0x92c07886650ba2 0x13844bc8125074e 0x1dc035824900c6) (w 0x21c1428f6a824b 0xe7c0aa81a0829f 0x17bc0a78c59044e 0x7bc017882b08b2))) (q (q (w 0x494570812d006e 0x2cc03585311906 0x138433684e709d2 0x15401c86db00c6) (w 0x18d2092c6df00ee 0x4ec092854707ca 0x1dc07885730dbe 0x1b6c03181d30166)) (q (w 0x9da092c0550072 0x1e9400b89e90d56 0x1e1c08583e0825b 0xd0435587bb1012) (w 0xb4427f812d07b2 0x1dc4bc86650cde 0x138433687a500d6 0x15cc0598125002e)))) (q (q (q (w 0x21c13e412d80c6 0xe8411489c3005e 0xa743d281d30c6a 0xf94211812d0426) (w 0x1b6c09280170a8e 0x138427484e70cda 0x3c402a857300c6 0x18e05980770072)) (q (w 0x1082078cbe103b1 0x1e941ec86d90cde 0x49616882f50712 0x3c409286a103b1) (w 0x9b426440f1802e 0x1a8411f82f50db6 0x2cc03180f103b2 0x1b7c035803900ee))) (q (q (w 0x2fea01cc0550ae6 0x1b7c62d81d90576 0x312c1d3816903b2 0x2612031c3a702d2) (w 0x7642b98063047e 0x1384334406385ea 0x328c1d1406b8d66 0x7640318be880ef)) (q (w 0x128c44384f880c7 0x21b444085cb0012 0xe2403581c7176a 0x3eb468483dd010e) (w 0xae4031806d0dbe 0x15cc01c85a703b2 0x2ce2b981fe80d7 0x21b4004814b1f51)))))) (q (q (q (q (q (w 0xe140ec86df113a 0x18c2e581fb1a12 0x3c601c81d90b4e 0x295a092c3850531) (w 0x492096c4e10a4e 0xae403186df01e2 0x1ac059812d03b2 0x289c3be406b83b2)) (q (w 0x1434059c7b30eca 0x764036806b16b2 0x3c62d2842480d7 0xe40ec82b900d6) (w 0x3f44059406b80da 0x1b43e1809d1bce 0x1e9403687ea8167 0x1ae2b9806b002e))) (q (q (w 0x172c092c8e109f1 0x3c42d38385176a 0xe433181d90572 0x1b403182fb01d2) (w 0x3de42b98ca500d6 0x2cc3d240e980c6 0x6cc1ea8267052e 0x6740d0902109fa)) (q (w 0x3b407180e91fa2 0x15436f806b05f6 0x1ae036806303b2 0x5641fc814b09f1) (w 0x169c1ec83eb0712 0x18bc136865d0d16 0x1b6c36c8a630c56 0x154036806b1126)))) (q (q (q (w 0x732035c03903b2 0x27c2478427028a 0x21c09080091512 0x16fc2e581fb09f2) (w 0x1a2c41583eb052e 0x2fc41378cc70cba 0x1b7c36d86d90c5e 0x169c0318573002e)) (q (w 0x2f8402a803903b2 0x1fca059c1d900aa 0x1fbc3fc84771266 0x3d3c3fb40e9853a) (w 0x1f0c39087d2828b 0x290c004414b8ff2 0x6c403c8bdf033e 0x169c0a588811ec6))) (q (q (w 0xd3443b414f81d2 0x53a0aec7f702b3 0x5c05980550dbe 0xe40ec806300d6) (w 0x30c462040b38ae6 0x23c391414f88ce 0x3b0436d8429029e 0x3c414e82bb04da)) (q (w 0x15cc36f80170166 0x18c01c81d900aa 0xecc70140b380d6 0x1f4c3be87b301e3) (w 0x2cc03587f90f86 0x147455f414f80c6 0x298c4f4877d0fee 0x15403580b3029e))))) (q (q (q (q (w 0x347a059c5730fde 0x18ac13685a71d8a 0x197c19d81050db6 0x15453189450db2) (w 0x1dec2b58764829f 0x7fe0d58995013a 0x1c4438a82e51c0d 0x42437186ef178a)) (q (w 0x1b7c14e877b035a 0x5c40b985f704b2 0x7fc57283b31792 0x1b7c3fc87c30fa6) (w 0x53c18f864f0efa 0x2be465e41ff8b4e 0x9462b981f901d2 0x1f4c1288ea30f49))) (q (q (w 0x9463fc85a50f86 0x7fa13bcb870fe5 0x7320a7c14f04a2 0x99c1ff84f902aa) (w 0x3a468582950012 0xbdc04385cf0daa 0x2ffc198865f0cc6 0x169471481f9113e)) (q (w 0x15cc00b80550dbe 0xf9c68b40e9824e 0x19a442e869d025a 0x3a409384a305ee) (w 0x18c03580b3029e 0x2d420e6c03903b2 0xfb46ae41ff824e 0x7fc33184f90fde)))) (q (q (q (w 0x24435862d1056 0xa5c0fb8087039a 0x90c36f8127052a 0x53c00b80e90b4e) (w 0xe40ec806b0166 0xecc55c80630ae6 0x18c03587d30f86 0x7fe15d868e839b)) (q (w 0x169c58b81cd0ff1 0x1ac059814f01d2 0xe402a81d900c6 0x29c4539833e80c7) (w 0x18c36f81ed1e6a 0xafc36f8cb280d7 0x3a630386da8167 0xe402a86df052a))) (q (q (w 0x1e120a7c063057e 0x9467d681cd8242 0xa5a0abc90f02ad 0x94404386db0c0e) (w 0x1542b986df02ae 0x37a410b80b30012 0x16940a78219042a 0xafc347806b0072)) (q (w 0x18c15f8d9700c6 0x55e6cb8fac829f 0x2f7c56e807b1055 0x55c0a0803b0362) (w 0x2cc004806b00aa 0x1ae03182bf0d1e 0x1fbc58d88a51fa9 0x8540e98573039a))))))) (q (q (q (q (q (q (w 0x4920a0c063042e 0x15cc65283e5080a 0x13e4209848a824b 0x494042882b018e) (w 0x50464f81c90242 0x1ac0438299042e 0x16940e985730dbe 0xe405980090946)) (q (w 0x53c03182bf0d1e 0x496292848280d7 0x27f409289711631 0x49603180550d0a) (w 0x1ecc3fb82b71215 0x3d3449a41418fa6 0x1f4c0a0876f0ed2 0x49436c866f0b4a))) (q (q (w 0x496035803900aa 0x2f2a0a0c1691795 0xadc57287c316da 0x1f4c3fc8765011e) (w 0x3e72035c06b024a 0x37545c88339043e 0x1fda092c1ed03a6 0x16943f8877d06f6)) (q (w 0x1fbc09287d30072 0xe4031806b00fa 0xaa43e9406b8ae6 0x53e60287a4824b) (w 0x9dc3fc406b80d6 0x55e57486d90fde 0x257c32f83c30f4a 0x15436f8253067e)))) (q (q (q (w 0x1ac2d381f503a6 0x7262b980630072 0xce43d2865f02ad 0x175410f82231a16) (w 0x7d40e484f114e2 0x18c02a85730dbe 0x55e01c806b0b4e 0x1de20e4c27302f2)) (q (w 0x139c35f41cd90e2 0x3f4a10bc5eb148e 0xf3c0d483290722 0x11dc1a5810b0afe) (w 0x1dd2128c77d0fde 0x9443dd87b51fbe 0x1e9466582170fa6 0x18c2b986df0392))) (q (q (w 0x55c01c806b0b4e 0xafc5a9875c8393 0x21c0478299053a 0xecc567855884a3) (w 0x2b241e784b50a32 0x11dc3fb857d069a 0x1f0c3f787b30fe6 0x1f4c1288fad0306)) (q (w 0x5c66581f1042e 0x166c2b986df0392 0xe403585a700c6 0x2afc40041c982ae) (w 0x13fc0968ac9114e 0x89c25185bd09f2 0x220401d83bd0012 0x7240ab80550ae6))))) (q (q (q (q (w 0x18c0f88d0b1c16 0x1b7c01c806b0b4e 0x9460e588f4825b 0x15fc3ea8e6f0ecd) (w 0x198c1d242779252 0x346427c81630312 0x1764128827709fe 0x13f41ff8da9006e)) (q (w 0xa64705812d0146 0x7242b986df1a16 0x18c03585a703e2 0x2040e5412d8072) (w 0x13c4273816502c6 0x87415f85d51b52 0x15cc36f812d043e 0x169c03181f10392))) (q (q (w 0x1fba040c03900d6 0x2042b989291fee 0x4b6043886e8103 0xafc1de81898532) (w 0x169c0f881c90dbe 0x20401c806300d6 0x21c42c886e8103 0x88c4098d0b1b52)) (q (w 0x72436f80810436 0x1ac2d3806303e2 0x4b440940818072 0x72436f81f1042e) (w 0x291c27389730cbe 0x204031806b0b4e 0x7343d7406b8072 0x1ac00b87a517ee)))) (q (q (q (w 0x1e9404e857302ae 0x197c520406b80d6 0x39f2096c6d90103 0x74c36f85a71a4e) (w 0x15cc641801682af 0x1aa0e4c06b00c6 0x31ba0e5c0631b2a 0x15436f81cb01d2)) (q (w 0x1faa074c03900c6 0x72e03687a50392 0x622074c0e900d6 0x4b432f82bd1a4e) (w 0x74c02a86df0db2 0xe4074806b00c6 0x62615e8156825b 0xe4074812d02f2))) (q (q (w 0x724035806d00c6 0x18c0c481ca81d3 0x202096c06b0072 0x17ac1be86b9042e) (w 0x1ac09685a703a6 0x3fda040c03900c6 0x3efc4ae81b71252 0x1b40e487ef0102)) (q (w 0x206074857300d6 0x21c15e88a50531 0x2b240d687a509fe 0x1b41b181d30fd6) (w 0xd444cc40e986fa 0x1fc43be80e90fee 0x72436f806d0f66 0x2042d2806300d6)))))) (q (q (q (q (q (w 0xe62b987ef0072 0x18e344868d102d 0x154035c6d90ff1 0x6f46528d3e8103) (w 0x3f9453340e99a6a 0x1ef41ed80e90f12 0x1a2418d868d00c6 0xe42b980810cde)) (q (w 0x6dc511406386ae 0xf6c2bd8363194a 0x3f54741837709fe 0x1b0c1ab80390ae6) (w 0x3294575408180c6 0x15cc36180391a6a 0x3efa031c08100c6 0x15cc1ab80550db2))) (q (q (w 0x2043468fbe8103 0x2062b983570072 0x1b7c00f801b0531 0x1e341e087ce8037) (w 0x5143d9401f9196 0x228c701877c81d3 0x1fe43e183b301d2 0x2e5403187b30fa6)) (q (w 0xc4c178831700aa 0x63c1b1412d8072 0x5dc45a80090352 0x20409683a502d2) (w 0x228c3be408180aa 0x3a470183410d12 0x1fe43e183b310ee 0x1545ca87b30fa6)))) (q (q (q (w 0x18e040803900c6 0x138459b8c231fa9 0x2061ab80630072 0x2dc403889750341) (w 0x3840828a710b9a 0xc6c18e852f0676 0x308c0408669141a 0xe41ab806305da)) (q (w 0x2fc430a403980aa 0x210c00440638c1a 0x1afa040c36512f6 0x27cc60e40e19282) (w 0x176476b40e98d12 0x5160748062825b 0x5de3ee8ccd0fad 0x15ec2bf84731c71))) (q (q (w 0x2f0c13086ea82f3 0xf441e7820d0da2 0x14412d86fa8313 0x211a0c7c399072e) (w 0x282a0e4c4c304aa 0xa441d341cb9b3e 0x29d449f8ee0839b 0x25a449e421794b6)) (q (w 0x398a128c56316aa 0x27454c425586e6 0xa0e3d88b7084ef 0x1ecc3e9876d0f85) (w 0x157c2ad8cdc850b 0x22321abcbe105cb 0x1fcc1ab87f10b3a 0xdee50b87f486af))))) (q (q (q (q (w 0x1f821abc35704da 0x224420b83571696 0x2f841368a170ab6 0x1ecc7a587f086af) (w 0x50c56a87e10f4a 0x31f45358c33155a 0x22442f484170b52 0x17641ab86d70d62)) (q (w 0x156c13281d303ae 0x2f841368a170abe 0xe1657e87b286af 0x1b45f085630f26) (w 0x1afc1a083cc872f 0x1f4c1d88357053a 0xe5c5f085630f26 0x1df44db83a6872f))) (q (q (w 0xd5c40a82650f86 0xef42dc87c2877b 0x9b450b8265072e 0xf5430743978fc2) (w 0x224420983410b2e 0xe5c2b98aad0d7e 0x9b414e8a1706ae 0x1b621abcbe10ab6)) (q (w 0x27bc1b54397984e 0x24ac3b185f70b56 0x3cec36c86850dbe 0xe5c3b2808f0ae6) (w 0xef60e08892872f 0x368c1e385410fe1 0xe5c04787e1035a 0x309c3b28b170fe6)))) (q (q (q (w 0xdaa1cbc5730db2 0x23c1cb81d9170a 0x15cc36c8c270eca 0x1241e843979e76) (w 0x17640188f508093 0x11ec73780b10b3e 0x300c0244031856e 0x2c63f0847b056e)) (q (w 0x59c46980f91f5d 0x15cc05840df81be 0x2c62b187d30f26 0xd041d880df0f85) (w 0x1f4c3c983d307a2 0x238c1b98ee681bf 0xf1c0b481651f2e 0x3eb40d681ab020a))) (q (q (w 0x158c2c085850ae6 0x22440588765007a 0x32c14e80de81f3 0x1d9401e80f9010e) (w 0x156c2b188910162 0x2c62c085850b06 0x37e0b2831902bd 0x1d7a07ccd7d1f5d)) (q (w 0x2f6c3b240318062 0x347a1f0c3db112a 0x26541f043fb913a 0xda21f0c5850162) (w 0x158c1f08169089a 0x2c60588e9b0b0a 0x75c1ee835712b9 0x3c643e143e180da))))))))) (q (q (q (q (q (q (q (q (w 0xc4c3c987b3070a 0x161403687e107b6 0x25721c2c5730ac6 0xe1403681d912a6) (w 0x2c42c0858507c2 0xf862b18b70870b 0x6a40b48c7f06d1 0x1df40868c390f4a)) (q (w 0x2c42b987e103b2 0xafc06544218ac6 0x21c0478765007e 0x43461c87a5035a) (w 0x156c2b987e10efa 0x2c42c285830abe 0x1d543b9403f8842 0x6a40868df30ef2))) (q (q (w 0x351c0d444218fc2 0xda42b984238fc2 0x10c62b180b1084f 0x80221ac68512e5) (w 0x2e3a100c2d113d2 0x5a41d2820111d6 0x108a100c7b10352 0x80417483a502d2)) (q (w 0x2c41c285810ae6 0xda4210403f807e 0x8066a387e08163 0x1f8201fc03f0861) (w 0x2b341e8438592ee 0x1e4c3e983b11bce 0x1f0c1b486df1ef2 0x1fc450887f68843)))) (q (q (q (w 0x21c04e83c88847 0x32d453b43c98dbe 0x46c4ca875c8863 0x3734713444d8352) (w 0xda4210857300da 0x15cc0368f2888b7 0xaf410d87a51186 0x76222dc42108b6)) (q (w 0x108401f8e9b077a 0x1b414143bd88b6 0xef61de84268507 0x76436c831d0339) (w 0x21c0dc8f351efe 0x26a40d687a50eca 0x1b7c0b487b31e66 0xef42b987e1007e))) (q (q (w 0x1f846a3877d0352 0x1b44ae44218ae6 0x2e540dd8a63084f 0x252c3fb445b807e) (w 0x298c33788fd0efa 0x1f84210803f0db2 0x11ce1de845b0ae6 0x11fe19482dd0fe9)) (q (w 0x1f84210893111fa 0x1b62241c4730ae6 0x120c0dd83db0fb6 0x108418f83bd007e) (w 0x122e39285988907 0xf741ed821b1ba5 0x1f4a247cbf90376 0x11fc262c77d0696))))) (q (q (q (q (w 0x10842b987e11262 0xef4241848f08e6 0x6b460f83d28843 0x3a72239c6df0696) (w 0x1d7c0dc8f7f1e6a 0x1e940b48087011e 0x1b7c61c81a9035a 0x11cc3d683bd007e)) (q (w 0x15cc3bb8df30f7e 0x170c55f44738842 0x1efc2398ce70f9a 0x15cc21087e1007e) (w 0x1b6418d84268843 0x10840dd83db091e 0x22aa210c3bd007e 0x10844c68bf91d36))) (q (q (w 0xec0ec4427877a 0x39c137808302be 0x5f40ce81a3000e 0x1a6448983e901fe) (w 0x346c03d843088e7 0x10840da803f0346 0xf4c0bb447f877a 0x181c63787a50f46)) (q (w 0x32d41f5863512fe 0x32b42cc866d08a2 0x11fc07b815510e6 0x1b7c0e9836f042a) (w 0x109c1de8421036a 0x1b6434586db0c2e 0x17520bbc341007e 0x11b420e856917da)))) (q (q (q (w 0x1664209809d0f46 0x30c1f584838f4a 0x173c544815102aa 0x9bc0cf8bdf0346) (w 0x7645f88f8f04da 0x109c2b986df02ee 0x6d436d84730d16 0xfc36c83bd0842)) (q (w 0xfac218848282ef 0x67c5ef8a89131e 0x3e3c136826f04d2 0x10840da85730dbe) (w 0x1a2c36d8427077a 0x1752241c03f0db2 0x2d9c0ed88ff1456 0x13fc7c4840304fe))) (q (q (w 0x114422c8599033e 0x1b7c31a87a307ca 0x9cc33781b50ae6 0x1b6436d8427013a) (w 0x123e1de803f0842 0x100c22c8f89033d 0x16642ea86350a7a 0x7c46a08725043e)) (q (w 0x15cc36f848f0f4a 0x1b6c1de8421036a 0x21045fa448f807e 0x32b42b9848f0b4a) (w 0x10840da8d1b01ee 0xfc36c868b077a 0xf0c0a4848a891f 0x22ca245c6df1bb6)))))) (q (q (q (q (q (w 0x10840a4833d03b6 0x11b42b44149813a 0x1e9404e81490b32 0x32b42d38bf50916) (w 0x123c3458d1b01ee 0x15cc0bb848303b2 0x6d436d86d908e6 0x52601f83bd0842)) (q (w 0x2e9c041805b0c29 0x9fa02dc2c5033e 0x1e941e4848b8f46 0xce40ed81ed0426) (w 0x3e24041819e83db 0x7b40b281350006 0x181c4c783eb0082 0x524314805b0cbe))) (q (q (w 0x3dc34584270dbe 0x5dc24181d91a36 0x6d436d86d908e6 0x15cc01f83bd0842) (w 0xfc31484308083 0x2f7c2e7405b8842 0x114422c80c5033e 0x10401d805b0c6a)) (q (w 0x11cc345848303b2 0x6d401f86db0db2 0x11fa020c3bd0842 0x75c07e86d90d2a) (w 0x16e1de8421007e 0x16c020853f072d 0x1e92020c421007e 0x10d40ec405b9a3a)))) (q (q (q (w 0x52601f839681fb 0x16a0bbc61713c5 0x1b7c0d68c39010e 0x86405787b100b7) (w 0x7b602085730446 0x854109c3bb0359 0x7b44e887b10d7e 0x2c940ec81490ae6)) (q (w 0x84a0a4c03f0082 0x15cc1b882150f62 0x14fc020803f164a 0x2e4c0c985a683db) (w 0x15cc3428f3f1bd2 0x1f843d8888a8327 0x84e2f58219015e 0x14fc100888b0fc1))) (q (q (w 0x16aa100c57309fe 0x8044fd89410c52 0x64c109853b0dbe 0x13fc29f81ed0a6a) (w 0xfc36d85730082 0xfc59281d90292 0x9c59e80088293 0x7c45f2821f1d7a)) (q (w 0x4ec48e85a909fa 0x4ee36f824d19ee 0x353c01382231925 0x16a40fa8b3d0152) (w 0x1b7c23584290c2a 0x64e020813b010e 0x2f5c1118ebd0b51 0x7b60018d4f03e6))))) (q (q (q (q (w 0xfb40f68b3d0151 0x64e020813b0326 0x1041118e0f1b85 0x100c1f38d3883db) (w 0x324a100c573007e 0xdb20f6c1f503da 0x1b7c10081ed0b52 0x7640a4813b0f4a)) (q (w 0x2cb475e41ed8082 0x212100c6470bb2 0x21606380cb0372 0x8401582530eca) (w 0x1e8a109c46d0006 0x87c1128649010a 0x11ec1098c930bb2 0x184430b820108da))) (q (q (w 0x16a40f986df0866 0x2d12042c00317ae 0x64c0f6808507ca 0x1040ec813b0f4a) (w 0x216020803f19da 0xfc042806d19d9 0x287c33d40858082 0x1e9450f87d28327)) (q (w 0x8a402081d90276 0x70479441ed810a 0x7b40368ca30f4a 0x1040ec813b010a) (w 0x70c16440858ae6 0x64a09dc3d907b6 0x3ae40ed8d5b0672 0x934303813b0f4a)))) (q (q (q (w 0x1b641d1831b0452 0x2140ea86db1232 0x524020803f0dbe 0x108c6f587f2810b) (w 0x27ec09dc7e10fea 0x18d40ea83e50bea 0x16ac36f86db1712 0xfc0a480850ae6)) (q (w 0x7b64d687b2810b 0x1f4c3fb87c10ef9 0xf1c61c41f38fc2 0xaf40ca8bb48403) (w 0x656043809d0f4a 0x1c0c16884fd1489 0xd0410a8329176a 0x320c15e845b07b2))) (q (q (w 0x1b6434681d91c36 0x46c01f8041010a 0xf6a109c5730fc2 0x15cc3f0821b1a92) (w 0x84c52082d11356 0x1b6434681d9032a 0x46c01f8041010a 0x1b43d985730fc2)) (q (w 0x84e4e387b2832b 0x15b43d2809d00da 0x15cc03687e1032a 0x20ca0cac03f0082) (w 0x1e9207cc2f501f2 0x1f4c114824d143e 0xe82129c041032a 0x94c164c3a30cbe))))))) (q (q (q (q (q (q (w 0x21401f86d90082 0xdb604e8c9a84a7 0xafc1cbc44d0fc1 0x1b7c1b687a518b2) (w 0x7641d381690ae6 0x21401f86d90d1a 0x259c3b243a18082 0x1f4c36d86170777)) (q (w 0x1fca1dec195007e 0x243f3859b0bfa 0x19452083bd0166 0x76436d8617073e) (w 0x94c01f86d90d1a 0xe841148041010a 0x92c059800880cb 0x6fc4f48848877b))) (q (q (w 0x1e9431a8459058e 0x1b6c65a83bd14be 0x1a340ec87d30d16 0x654129803f0db2) (w 0x2145ee83a10292 0x185c1dd804100ca 0x65401f87d30db6 0x282c10d8cb880cb)) (q (w 0x20cc0e480f90396 0x764129806505ea 0x1b7c04286d90d1a 0x1204032c041007e) (w 0x1b7c62d40858082 0xfc02086db04da 0xdb43d240f980ca 0x1b6c77a81690ae6)))) (q (q (q (w 0x3e40208065007e 0x15043be403f810a 0x41c49589770fe2 0x1fb44c082d10fc2) (w 0x2c5c36c866f0c0a 0x2341d3816917ce 0xfc36d82690746 0x33f461581f28083)) (q (w 0x1a64337806d007e 0x1b6402089130b22 0x35d2032c03f03ae 0xfc02080651596) (w 0xe9c0b486d903ae 0x30ca020c6db04d2 0x181431582470286 0x25041ab824480cb))) (q (q (w 0x5ec02cc60500b2 0x18fc6ee823f074e 0x75c01f8c630dc2 0x21603280410ac6) (w 0x1fcc3f081df0fe1 0x354409d40f98fee 0xa4c6c78335201a 0x17c1d186e10c7e)) (q (w 0x2f9c25487d1074e 0x1b4c13682690ab6 0x1042b18065010a 0x24fc5774065807e) (w 0xff42c78c62810b 0x103c004826903fa 0x74c0eb83a70dd2 0x41e020889100ca))))) (q (q (q (q (w 0x2419783fd0b1d 0x25042f480590d7e 0x19430281d718c6 0x16608380411122) (w 0x30ac083cf330ef9 0x16430b89670eca 0xaa47c183a317ce 0x18f43e987e10f4a)) (q (w 0x1b4032803f0dc2 0x164042889080b3 0x104302803f00ca 0x17241348bba8083) (w 0x1b8442384c312da 0xb2a020c03f0082 0x1e3a02cc26b018a 0xd441ae878b00da))) (q (q (w 0x2161b98a5880cb 0x4ee3b087a318bd 0x323a0a1c267108d 0x238a0a4c0050072) (w 0x1943b941959bb6 0xe9c1788ca280cb 0x25c48041c9874a 0x45470240978462)) (q (w 0x10e422085fa8397 0x127429384f683bf 0xe437042318072 0x94e7b886ba848b) (w 0xb1e3e4859d0f8d 0x15fa1abcc9d0f71 0xdb63f089ad1142 0x26b43dd88a11059)))) (q (q (q (w 0xdb63f0836d105e 0xdb41d0c9ad0f69 0x1f8443983a702d2 0xeee31c8c6a86db) (w 0x150a1dec7110479 0x1a1429c88af1282 0x17645cb876087fb 0x1f5c23d8276881f)) (q (w 0x335c1f542778ec2 0xcc7de4421979a 0x2461538090884f 0x1da2153cf551241) (w 0x28e41e944298122 0x1f1475188028863 0x10e60028d2c886b 0x25e473880ef12d9))) (q (q (w 0xfc615444d85ea 0x11ae15b804888b7 0x2732239c1d51275 0x7ec723447fa02a) (w 0x1a942d74481982e 0x10e2241c35506b6 0x20f475b448f8246 0x1682270c23310a2)) (q (w 0x74437f8e111202 0x138415082a50dd6 0x24a2270c2331c2a 0x1f62273c46d13aa) (w 0x2722275c76b056e 0x18f456d44ed93ce 0x13c61768e7089df 0x15fa10bc1b9042d)))))) (q (q (q (q (q (w 0x344a28ec6431cba 0x32d412884c700f2 0x158c01f859514b6 0x131e5e48eaa84a3) (w 0x93431d8dbb1b2d 0x149e0de8b768a4b 0x3022297c19702cd 0xe4406c45318552)) (q (w 0x1106220883a8a6b 0x1d1229cc10b1d21 0x264a29dc0290046 0xdcc19d453d849a) (w 0x8fc02085b88a87 0x156e15788848a8f 0x15fc0d6846109b9 0x15ae189889e88c3))) (q (q (w 0x180a2b6c2290525 0xc2c1e745859286 0xc2e5b48a511522 0x16360fb81f915c5) (w 0x163e0d48e8f079d 0x1f4a2cfc1c10bf1 0x47c4a245a180da 0x95e03682570012)) (q (w 0x9ea2d7c6391d7d 0x2ad22e5cd3b0c82 0xaac60945cd80da 0xb9446045d183ca) (w 0x158c2c942e594c6 0xecc54e88768bd7 0x26c37181888be3 0x2d842d345f9835a)))) (q (q (q (w 0xb9434280fd04a6 0x1fd207ece8300da 0x30b43fa42538776 0x78e11981e28777) (w 0xb7416982db09c1 0x36ac63a41e383c6 0x1b43d8872a85b7 0x31d2270c087048a)) (q (w 0x1eec1ec8341124e 0x3cbc2b2891519d2 0xd0412287e105a2 0x13841d2806d07b2) (w 0x762270cc111b2e 0x1ffc10a839f0262 0x4c427082988263 0xf646088c59048a))) (q (q (w 0x24540d3875c8263 0x21643d88f2f0142 0xe8c0b4805f05a2 0x2863f08291039a) (w 0xbc31a83e50801 0x1f9c33580090db6 0x3cc43f041a7873e 0x7344fb85b0839b)) (q (w 0x1004670806d0fc2 0xe941688859005e 0x1b41a080a7034e 0x7641108215112a) (w 0xa4c12583d91bfe 0x22540ec82150142 0x37fc6cb83d90682 0x286036863d11da))))) (q (q (q (q (w 0x69e5318c251429 0x73661286610db1 0x734332866f06d9 0x69c1c581c1185e) (w 0x8fc6ee83a70746 0x1b431e88ed0142 0x4c2050c3dd07b2 0xf640508c11112a)) (q (w 0x2f4c3468c728143 0x28415e82b903b2 0x320401f85748143 0x1b41cb413198ea) (w 0xc5c1d281690582 0x4c615e81d90262 0x135459f824d05b5 0x284036813107b2))) (q (q (w 0x4c411f85b88263 0x3caa050c06d0142 0xdfc098c0a100da 0xf640eb826918c6) (w 0x69e03685b904ca 0x2eaa0e6c0a11899 0x1b443a82650d0a 0x5a40368e268443)) (q (w 0xa460d38221074e 0xf6c1ee8c4f12b9 0x2eaa15ec1d700da 0x1b436d8a6312d6) (w 0x107c0c8436d83a6 0x4d42cf8891131e 0x328c2b18be71f02 0x1b40e081c91126)))) (q (q (q (w 0x181401f81a703ae 0x26b43dd41918522 0x1b5c33783a10922 0xd041bf826d02d2) (w 0x1f841ed83dd0392 0x7260368191034e 0x6443f084910741 0x1ed2148c06d0682)) (q (w 0xe94168849113ee 0x6443f0829102d2 0xe82148c06d0682 0x15241d381691e2a) (w 0xa4433786d910ea 0xa4603681910fc2 0xa443dd8eeb0edd 0x1b43d287e106fe))) (q (q (w 0xa460e481bd0142 0x5a403689ad1df1 0xa441ec8265074e 0x2843f081c9037a) (w 0xb0c6bd836c8393 0xaf40c880a107b2 0x69c0e48221074e 0x33e4022845c8523)) (q (w 0x9bc1ea8b151f02 0x6340e38a170c5e 0x74c0eb838914c6 0xaf41488191074e) (w 0x69c0e482210746 0x14443fb404580da 0x53461a875c831b 0xe9c11487a500da)))))))) (q (q (q (q (q (w 0x22541ed81bd039a 0x1f8405080450262 0x10540108042808b 0x1df2050c4f502c6) (w 0x31943fa41318216 0x6461398a40829b 0x194c0d3c66d0fe9 0x148a0e3c4930b36)) (q (w 0x726140827d0556 0x1fd20e6c31307b1 0x46c3f04221950a 0x9f601f89f484df) (w 0x1802148cb0b171d 0x1fd215ec237085a 0x29343fa42c398da 0x5260a487f486db))) (q (q (w 0xe263ef901d0fb1 0xe2e2b980551d2d 0xe8636f8f2711c5 0xf561c08d1d0d7d) (w 0x1e9479a83a10f85 0x21c04e876502fe 0x6ac4ca8105078e 0xc320bfc6df0352)) (q (w 0x155439a872707de 0x69404d85f91b32 0x5b60b5816d0782 0x5b40d6896d078d) (w 0x5b6327816906d2 0x1f844bb817f0ef9 0x155c30e86d082ff 0x260c1a0817f02da)))) (q (q (q (w 0xe43f087f90782 0x1f4c3f98793007e 0x3e941b38d6682db 0x20640fc88c90532) (w 0x1b7c043809d0f4a 0xd040bf430d8072 0x1f4c01c817f879e 0x25b47b787b287df)) (q (w 0x1fdc1f7816906d2 0xfbe3c987d30782 0x1e945d28f351f0d 0x2743ac82550a86) (w 0x6ac4ca8773010e 0x1e440d48105021a 0x10041e0817e8803 0x5b43e980390dbe))) (q (q (w 0xf1c0d4417f87de 0xda21f7c0390783 0xf1c1f781691e12 0xda21f7c03902da) (w 0x10061f7816912da 0xfbc0b6824d108d 0x107c5cf871c883f 0x107e1f7896d1f02)) (q (w 0x107c00f86f30f9d 0xfbc01f87d302fe 0xbb44f5417f8802 0x16bc6e28d1d03b2) (w 0x1e940fc887b10fe 0xe42268369133a 0x5b40bf85a50dbe 0x2fd4786848087df))))) (q (q (q (w 0xe436f80051ce2 0xf9c41b44018b4a 0x1b7c0cc83171476 0x16bc5f181f10b4a) (w 0x90c05d41998072 0x66460e8f87083f 0xe42d781f10b4a 0xc5c5f880ba88bb)) (q (w 0xf941f38a211476 0x169436f845d13f2 0x117601c85af03e2 0xe44fc83e50515) (w 0x12062d286df007e 0x169436f8f9b0515 0xfc42408be30517 0x293473880070f3a))) (q (q (w 0x10042d781f108ba 0xe41b4899d0f4a 0x8021f8c5a5007e 0xfc42c487a50072) (w 0x5b60b6817f07de 0x7620bfc6df119d 0xfbe454889d1952 0x32d21f8c2c1161d)) (w 0x3fc0d144018d0e 0x176471f80a488bb 0x11b42b986df08ae 0x240c5ab007e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,3246919721736663646218),(11,123160269013145),(13,1004399485672038535),(15,1135009371148263485),(24,534852968530333105804636798990),(28,16309280983),(31,16980386015),(32,1139534413333717165),(34,139102583791803),(36,3210093792533672230929),(42,16309264599),(44,515041091312990820105259696264),(45,128108071297046),(48,8707673947492133757067),(49,8781708649256550039720),(50,702645112874147868),(51,111612980969628),(53,16376365180),(54,1581239),(55,73148646198845036336513074),(57,53199119357152700186869899),(58,12885393456),(59,869297544500756640),(62,1004420926685913241),(64,824258249356419210),(66,1121523313090437255),(68,12886417456),(70,1121499123834839191),(72,4362461201),(75,463903200903553035),(80,36890458415883496521294012752573137040),(82,126458199146543),(83,117659959230615),(86,106114751733806),(87,1121499123901980838),(88,7896071256941194838072),(89,1004398935513636999),(93,9298217483321826730154),(100,824241199543345166),(102,557135888647129120346935074961),(104,1747463180235800593),(108,34456525915544701768908806),(111,7969808679346279465096),(112,1121523865665241272),(116,1121529913650462901),(120,562985691509088281),(124,1117021365885124723),(126,76473745663672421663121594),(131,10201260079),(146,12885303343),(150,128104312660038),(152,10200997911),(153,9298253517067185127626),(156,9187514500331140153544),(157,7084198311377467080751),(160,129205167054875),(161,1094477526070567053),(162,75264598460616408066244776),(164,1035946121862733938),(165,138551351525520),(166,9298276030114432434290),(167,1573038),(171,579424553153906724231464738985),(172,563016478237351991),(173,1013416031379914897),(174,1116961431427178551),(182,1094498419476005020),(186,2139948428184489377798),(187,15906513000),(188,224308761469016),(190,8117405149934361149586),(191,8228090126223186968715),(194,4575337524115909910617),(196,1747465381071036476),(197,7932924208295196278922),(198,136345415245849),(199,262461424392744853085664690216),(200,1053945129088679983),(201,1035933479625678890),(202,6899906538517992513686),(204,41210997076768326332452484241056718982),(211,124258908258418),(227,97863179329587),(228,8486322008206566834190),(229,391845606865551379),(230,106115020251312),(231,138548129792015),(232,222104838832168),(239,58830449418317),(241,563008781253271599),(245,15503966254),(246,12214525978),(249,1117010368218202228),(255,1058442131310518411),(256,14362787887),(257,544984488548507665),(259,1139531664957309008),(261,224853819105294),(265,12214525966),(267,1013431976378736785),(272,1062978720179658866),(278,32340684347767820887670790),(280,1094492921246458006),(290,16309403863),(292,1094498968694907027),(296,9335106467315634643089),(297,1058472919313989746),(298,1121530462734835865),(299,5030616993865876554747850454548614),(311,14361747479),(315,8486367044205525073967),(316,14027382798),(318,139103993389281),(321,963876435612893336),(322,105565600006192),(324,9187320822455069933703),(325,623996742166823858301824450732),(326,1058470172212961421),(328,9335174015815440072885),(335,1819489987075645487),(337,589330491578065396123341004968),(339,579418808948415062281202778248),(346,134156727894237),(350,58830449238027),(353,9298276030114096889970),(354,8781708649255476093074),(355,8634112156672665083962),(356,9039999100034714394794),(357,105564995960976),(358,8634112159971199967296),(365,9335169527061232951468),(370,9335174031210415136984),(371,563008782662639633),(373,968375087236817043),(387,112434676557185976996888658),(389,15089999661076069097512),(390,75264598429085712915030031),(391,9150621010532305518689),(408,70730388533078430749868174),(409,102264245534735),(411,34456525938062699905761286),(427,8634112154473641828406),(431,1094477525533655194),(432,36269877760486248263516184),(433,12215058455),(436,12483526683),(437,126458199670798),(438,124259109585010),(445,139104932954226),(450,14361509913),(451,1116998273120780440),(452,76170960576705790703304764),(453,1094498418938814609),(457,8929061902373466005673),(459,117659959164954),(461,32340979549721143571333138),(464,4523440386503828601246992500400270),(474,558512881361805409),(475,9150449853955188408377),(476,869290946692645017),(477,1139547610694828146),(478,14905446625006609326090),(480,14362787866),(481,589330187723301519778324537516),(482,123708011569168),(483,14362787863),(484,122607359049743),(490,75264413894063489994137742),(495,136343267500057),(496,1139534415615442966),(497,216059672625224),(503,1121502422168363168),(504,9187347839653445312657),(507,12027736550504988753992),(509,106114483224598),(510,76473745663670222505738424),(512,9187582064221826457745),(518,7248355399),(519,1049444275957792815),(522,7416487435122425118868),(525,1135044011537080521),(527,9298217483321826730157),(528,1094503917571219660),(529,136354877685847),(530,581901339926824181354634535080),(531,65288156192370657376477319),(532,1035907085978050607),(535,73450582433781526690152601),(536,95667175825464),(538,9298167921727169372207),(540,8929061901823173116039),(544,37480722275687667310362664),(546,589329584920666234191384739974),(549,1071985919098724522),(550,1094498968627798199),(551,9150454343809243480161),(555,9298212961022514954287),(557,139103321661585),(558,8117526747124300193932),(560,53332220239894),(565,391857152408895505),(568,27381104721),(569,105565264421008),(570,101716906614955),(574,6510190640),(575,623996742166783320956839018631),(576,73148646176344086872064047),(577,309521584107433902909088604217),(581,864770296446763022),(583,8929061901823173140615),(586,34759827421229969580310534),(594,73148498588876850224324808),(605,73148498588876296307228806),(609,133603213631627),(610,105563317280823),(611,19647221482718797465067526),(612,71939572589096243238879400),(620,12885360687),(626,76170960360533007784484912),(627,1121517267923894353),(629,1053947875585507377),(630,8486502191785355919569),(631,1040455772025577647),(632,8966135550998654394514),(633,1071959527262568463),(638,9866182799),(641,12886327352),(645,1089999768120098866),(646,869290946961055897),(651,5792971277609987088524),(654,37783396465968688608452648),(655,100616656707630),(658,1135036313881764015),(659,12953264273),(660,589328978649876424612765630598),(663,547234786147519752868272906376),(664,532527),(666,34456636596009144026218502),(667,1139539913442271385),(668,274752016621166617),(669,1058448728514551943),(670,1103511113872875695),(672,1121523314298642585),(674,614086269754220192650973413528),(675,9335142496114465693869),(678,1837521980522823709),(681,9187577550726460014753),(684,4575211411229903487004),(685,160950038792301297998244167686),(692,126458199146510),(693,8523229028602338467990),(694,792729752825872427),(695,6510280721),(700,8781492448434741321784),(706,29319734988387194905903110),(708,1094503917570973871),(710,8191178623677325320289),(711,292766415130648598),(720,1499200),(728,100065222246415),(732,1089973926376087722),(737,9150422813657874776121),(738,1135012671697158205),(739,6912925713),(740,1094506113641406611),(741,34760639186070445586989094),(742,9335169528160744644760),(743,102264984453263),(744,56628540203025),(745,1089993170043920519),(755,136349106503695),(757,9335065933273478987933),(758,8486466123397393989648),(760,9187451394952520015931),(769,1837521980254421017),(773,136354005418040),(777,68009751991577410062631048),(783,563013732276854829),(802,544988887131889720),(827,1135035763991093344),(831,36272091640008664647409713),(832,112434676561689027270869044),(833,112434676557185976996626482),(839,1058442681200550027),(840,12886351928),(843,1117027414004564148),(849,8929174493463661822102),(862,1121523865060548665),(864,1121523865061097589),(866,1116992773347090480),(867,4612231011160998477872),(881,213856219643910),(882,563016481592983602),(883,216055242899462),(885,213308745809960),(886,1058448728513847352),(887,222652312666118),(888,224851335921670),(889,824194469963718682),(891,589312355587743259894876323974),(892,216057524879400),(893,32038452888361113923944458),(894,220455571390504),(896,162181455118376),(898,3186987),(900,95665632583745),(902,842273747377537158),(903,544998784011919398),(905,213310893555784),(907,3350835),(908,8634112177563386011744),(911,3099395317538511470598),(912,79173226340411),(915,224306009833544),(918,1824024375511933004),(920,14362288225),(924,36271058496239748084465688),(925,1486246156517867590),(926,4381495706021814894946548746158214),(927,127005874462780),(930,1058448728514674830),(931,9039972015756733325373),(935,2515315931222764106895402796941352),(936,4612231017761222754369),(937,126455515504777),(938,35738087784477),(941,544988886595018799),(950,35738087776304),(973,8191300207120281772121),(974,73450914551757487067209866),(976,819750799357165583),(977,105562780344367),(980,73148646198845033249505318),(981,14832722058),(984,117659959230487),(997,116010826260627),(1010,1121515066753458342),(1011,133605830647955),(1012,73148535446313658018480273),(1013,12215058479),(1014,134706416476306),(1030,76171477315281164759916679),(1033,71937986182618902122774670),(1034,1121523865665069209),(1037,56631359103050),(1038,864786795631280208),(1042,102816283287577),(1043,4362534929),(1044,1094503917638443206),(1046,66528238952536),(1052,15033106512),(1054,463901001410535466),(1057,828762948495417479),(1058,1121529362283692178),(1059,133603213631658),(1060,4362534959),(1061,105565599793208),(1063,999917328266371207),(1064,481917598943272974),(1065,66526963753040),(1066,544984488548507696),(1067,1139544861915750605),(1069,544971292731129894),(1071,1135043461982617785),(1072,71937727887666724293689483),(1074,999917328803635350),(1076,66527366414392),(1080,3691192334),(1083,68723839295544),(1086,1121523864993988761),(1088,1040428282691068039),(1089,828762948696744074),(1092,15503966230),(1093,126449743486998),(1095,3099395317540793450536),(1096,139103322218696),(1099,8781690611216795689130),(1100,963870386218524806),(1101,9187573049875746185429),(1102,106114617548960),(1103,1040432131183337622),(1105,1121530462063755417),(1106,9187573042176412975271),(1110,71937986182620551390273670),(1111,1139547611231617208),(1112,15973753047),(1115,842269349062525062),(1117,8781708621766947348646),(1118,1139547611231699122),(1119,1094504467595583658),(1120,1139547611231748312),(1123,2398342472199779450895),(1124,1040432130981970062),(1126,8486340029205837258813),(1128,66527366266918),(1129,116560246309013),(1130,999917329071677587),(1133,842274297670213779),(1134,9298217483321827008684),(1135,481918149437284378),(1137,6899906536868456636566),(1138,6494024117452704669832),(1140,126456051392551),(1141,102816753819802),(1143,26598766360467848302870543),(1147,9150639008432972570679),(1148,828762947891413043),(1152,463901001343385614),(1154,463924642386993199),(1155,1071985919098314891),(1157,66524816007216),(1158,139104059564125),(1160,128108541304966),(1161,1117027414004408500),(1167,517946946456313882),(1170,35737282330638),(1172,15033565265),(1174,869282697402212432),(1175,68726658138172),(1177,68726658039856),(1178,66528238952504),(1180,8597218688323166732438),(1183,123709622509772),(1184,136904298930380),(1187,1094477525533565062),(1188,9298280542513307254996),(1192,1121530463070650568),(1193,1121515067424448672),(1194,102262970523665),(1195,8486326530506415587462),(1196,106115221422129),(1197,17833685210871661313736710),(1199,1094477526070509718),(1200,1013431976446238880),(1201,8929061901823307538601),(1202,106115220496426),(1203,7248289809),(1204,1013431976714641568),(1206,133603213631642),(1207,133605831188693),(1209,136905573990569),(1211,5838684185),(1214,563016481593032760),(1215,1071983718934585510),(1216,9187491980683735875734),(1219,1013431976446304413),(1220,68726658187338),(1223,123709622419609),(1226,213009),(1227,3959660566),(1230,385050),(1231,1099011914909311159),(1232,59380540907593),(1234,794716),(1236,180241),(1238,5838921754),(1239,8120967241),(1241,56630755123222),(1242,68725987016733),(1244,1040432130579177622),(1245,100616656593031),(1246,66527366496326),(1250,1013431975439179921),(1251,5838921742),(1252,8486502191785355919560),(1253,544992185666691097),(1254,999917878962176135),(1255,109413756493959),(1256,1121523865061089449),(1257,9187577553475373555912),(1258,1121520017039089872),(1260,864791193677791286),(1262,56630755123282),(1263,1067476821644869837),(1264,972895727079022663),(1268,1116998272919207993),(1269,8523413698177427456135),(1270,1121523865060974759),(1271,9187550532427432263849),(1272,28110587807869520008265734),(1274,15772475614),(1275,47832514355250),(1276,8966176093294126874824),(1279,8633859946850014077069),(1280,4612231004564666982459),(1281,16040943662),(1282,9298226487218318581908),(1283,128108541313191),(1284,76171514204267911373553831),(1285,1094477526070435974),(1286,1121529911972389045),(1290,1139547611231699154),(1293,999917878961627271),(1294,8389460045),(1295,4362461226),(1296,1071986469458690252),(1297,1179670),(1300,8301872591221211742263),(1302,8191327264454119915534),(1303,4575337528513956421720),(1304,999917878961111057),(1305,35737819275289),(1306,101167352135815),(1308,95667175825457),(1309,1099011914909532372),(1310,36573880323514957748928556),(1315,1121523314097250473),(1316,3959660558),(1317,10201727063),(1319,224855966466058),(1322,481917599077490714),(1324,1040432681274515591),(1326,12953321529),(1328,186368428949510),(1329,139104933011676),(1330,8302025739450220544153),(1331,544999332492271641),(1332,139102986576077),(1334,8597223194669492920498),(1335,95667175825468),(1338,1013428127618662560),(1340,3691200537),(1341,68727262240860),(1342,68726658236496),(1343,15905652816),(1347,824257699600760999),(1349,134697892724818),(1350,1013431976244961424),(1351,116004383023126),(1352,68727262240828),(1353,9664208952),(1354,106114751537198),(1355,11879120976),(1356,56630687957006),(1361,66498742309027761852973196),(1362,6899911046515867697290),(1363,1013416031379906705),(1364,75264413790487296104325262),(1365,66528238764073),(1366,8929224049554385174726),(1367,9187451429043555442842),(1369,76171477315286115515269330),(1371,1094504467595583690),(1374,1139544311555875029),(1375,1139531660124684344),(1376,8191327264457341984921),(1377,74960485185570012660121622),(1378,6241755206),(1379,1842016232757452818),(1380,794712),(1383,58830449516621),(1384,9298023770806375309376),(1385,563016481593188444),(1387,1071983720075436198),(1388,9150679564477508681926),(1393,8486502173637977514081),(1394,68723839295536),(1398,1089993170044461257),(1399,8929264585249633525961),(1400,134704335314994),(1401,130853696225295),(1403,1094477526137757862),(1408,71939646596776408078729384),(1409,8929061901822569136274),(1411,12415672368),(1412,63227757641747),(1414,8523395679932774801543),(1415,1121502421899804825),(1416,68725986951245),(1417,9298280542513307295960),(1421,1777761),(1422,1121523865061171353),(1423,100061464420422),(1425,9335174024060367970472),(1426,139104932823221),(1428,35738154893359),(1429,1089973926376145066),(1431,136901614207129),(1432,4243228575144386101324),(1433,8117526775161846710412),(1434,842266599276822666),(1435,1121529912375042229),(1436,968382781602865235),(1437,102816619602074),(1439,1089973926577488042),(1440,1121520016703463627),(1441,76171514204267913521299656),(1443,68726658236513),(1447,134702456807590),(1450,9335065933273478963345),(1451,68727597441077),(1452,106114617417873),(1454,71939757254709658328088714),(1455,1139547610359202005),(1457,1121530462131069129),(1458,563016481593065532),(1460,224854490382385),(1461,544992186337779753),(1463,1121530460587360364),(1464,12483526678),(1466,13691871379),(1468,8966117537701804040339),(1469,1121529913046376658),(1471,106114214731921),(1472,1058470169796796589),(1474,1121523315305160857),(1476,9335169527061232910508),(1477,66527366348848),(1478,1071986469458690257),(1480,9187482952041386860713),(1484,139104597393585),(1486,842272097640358027),(1488,544992185599590425),(1489,6980116528),(1490,8781708621217057087630),(1492,15637020720),(1495,32038674276311596202786826),(1496,102816082509963),(1497,1013428126947156118),(1499,1094498968627798197),(1500,1094503917571096746),(1502,6510313489),(1504,224854087524358),(1505,68725651284021),(1506,1747432393037717551),(1507,123709890822301),(1508,35738087759897),(1511,119311374639250),(1514,8781708649256617066634),(1516,106115020095641),(1517,106114483224721),(1518,133603213394067),(1519,990879889489027212),(1523,12550750355),(1525,67707852753721205614714937),(1527,1103514961828012178),(1528,130304208887976),(1529,98416425255046),(1530,8966135548799832473746),(1531,4362461198),(1534,68723839295505),(1535,1040432681274695830),(1536,71939609680754869359984774),(1539,106114214764697),(1541,1837521980254511180),(1542,517946396499173414),(1543,1121523864994062489),(1544,1071962826737049773),(1547,1071983720074961031),(1548,563016481593163832),(1549,136902151151792),(1550,9187577560622870315190),(1552,213858702778378),(1556,1089987120515678387),(1560,6510166030),(1562,5838921775),(1564,385046),(1565,3691372569),(1567,463901001410535438),(1569,4827785482279452340122483097518254),(1570,4362567727),(1571,1171482),(1572,123157516845110),(1576,562985691509047338),(1577,164378196393990),(1578,17531121683048928624328710),(1579,55919534564749182701256838),(1581,1071959527463968941),(1584,106114617385105),(1585,1139547061408858292),(1588,8781690634858845749382),(1592,121510397894802),(1594,139104597393580),(1595,139104597393579),(1596,130307833036971),(1597,71937949244090909535092874),(1598,1139539913509036205),(1599,102816082665626),(1600,15772401839),(1602,968374537145409671),(1604,136349643186265),(1606,139104932937909),(1608,1058470169796796554),(1611,9298249010711395762232),(1612,1035952721415782575),(1616,517973337956999210),(1617,106114953076896),(1618,138553498763357),(1621,1013416030574543001),(1622,1013432525933666450),(1623,517946396431958042),(1624,8781690634856295686279),(1626,123709286916241),(1628,1071953480082710663),(1629,1004399485672153223),(1630,8228076619823022727334),(1633,126453501706266),(1634,134702725259445),(1636,35737282363430),(1638,66527702081584),(1639,8117288054694178029595),(1640,486447590205251631),(1641,9335065933272942092441),(1642,15638143161),(1644,963886882651439303),(1645,56221839824645732097507474),(1650,517972787932479526),(1656,136902150955161),(1658,100615582834826),(1662,14295900304),(1663,106114885968032),(1666,14027415695),(1667,8597218688323234226386),(1668,106115221545133),(1669,1071953480082833547),(1671,1094477526070321287),(1672,792729752825061391),(1676,65289927187896921448718471),(1678,1071984816164249742),(1679,1425430),(1680,136904298733721),(1681,1139531664084787368),(1682,1071952929722081295),(1685,15503966383),(1687,623997044361362731071933178036),(1688,8302034753247350628509),(1689,900812294585450633),(1690,106115020071065),(1691,136902151151776),(1694,14362542224),(1698,14027415690),(1703,101167351849095),(1709,9150657044280012767398),(1710,6510133262),(1711,1135043460975263849),(1712,14462490573459618586630),(1713,1103480874954039442),(1718,1117021365884239977),(1728,968375087236792473),(1730,16913375373),(1736,842273747646120104),(1740,224852074258438),(1744,6899911046515666509959),(1750,136903225057464),(1756,9335169527061232910513),(1758,16322417233370934451429382),(1759,968375087236792467),(1760,1040432681274720431),(1762,8523413698179507732623),(1765,309521584107523976551708655656),(1766,1013416030842986649),(1767,71939609680763665520124038),(1768,517946396499173398),(1772,8523413698176957669511),(1774,102816082665619),(1777,828762948898177171),(1778,10469466139),(1780,1139547611231748280),(1781,126451555590243),(1783,3948067134974747607087),(1784,66498447125093785481150608),(1787,47832514355238),(1788,151044402599570505968350543878),(1792,3221610534),(1793,35738154885145),(1796,8228072111824878878862),(1797,118207768879242),(1798,11878653990),(1799,1237039),(1800,222654258888719),(1801,32989308665885),(1804,106114617442449),(1805,123708011569297),(1808,1099011913835569335),(1810,9150688561780017922200),(1812,8744797145060078903469),(1814,3154329617),(1818,98967926202513),(1819,68726658179120),(1820,1837537373954220104),(1821,6863017558368784269427),(1823,8781695141208057888977),(1824,15772401710),(1825,10847144907794660253719),(1826,66526963572783),(1832,468430992672481327),(1834,30829527068746484547903494),(1836,8781708649254805168267),(1837,9150449853405433594033),(1839,8781474434586323828871),(1840,213858971246598),(1841,1121530462734844057),(1842,563013182521401386),(1843,1013428677374115933),(1844,8302034751044568981649),(1845,1013431972486389905),(1846,270248417060904986),(1847,6979854353),(1848,1094498968627724434),(1850,123708011520153),(1852,106114684526745),(1860,68723436568605),(1861,4381530368342877992108297727049862),(1862,9298167937122211668057),(1865,8302025743848803926161),(1867,1013431976714248337),(1868,11878801464),(1871,3691102215),(1873,68723839295535),(1874,32989308600349),(1875,6752183906659150979086),(1876,2029367053930761338907),(1877,2176950012070290743302),(1879,481918149437308975),(1882,950361788171845811),(1886,1089998668676251814),(1888,1071985917487882413),(1889,123314344774359895815847946),(1891,76171514204267911373545639),(1892,517972787932577842),(1893,12416589889),(1900,8117382631936224346265),(1901,1121529912375025817),(1905,9187491980680044454033),(1906,101167352037399),(1910,139104530211029),(1912,1071953480082833430),(1917,8781708637711678005421),(1918,62871559003796005113151628),(1919,463924643527843887),(1922,8780897904556331155471),(1923,102815948292142),(1925,261224173362364431),(1926,9187573052623585460403),(1931,563008783803351057),(1933,1049439880529387670),(1939,8781492448434943303822),(1940,117659959230511),(1945,5838856217),(1946,8781474434036165386382),(1947,131407344877615),(1949,1139547609419391129),(1951,9335174031210079502548),(1953,100609676410927),(1955,101717107900569),(1958,9150404794861318774800),(1959,66524816048183),(1963,5369282607),(1965,66524816007215),(1966,133603213615258),(1971,8389402653),(1974,35737819275281),(1977,139104530284725),(1979,100615380738087),(1984,10470252679),(1986,37782510950181813489213480),(1987,134702188298408),(1988,12483518599),(1989,66498483964537087903039633),(1990,4381495706021261492624337325392006),(1999,8120967255),(2001,94012204007450),(2002,98967926169768),(2005,4243233079294842822703),(2006,12483526670),(2008,97313691721775),(2010,1103514962096447634),(2013,139104597393589),(2018,99517682008208),(2019,106114953125934),(2024,106114483200145),(2032,1139547609419407541),(2034,9298275989428407902297),(2050,54407565547911714012545164),(2060,563008782662492177),(2067,16912711777),(2071,25390246454815972804149254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec731869303b1 0xa5c12088e5165e 0x1b7c58784810f4a 0x398a120ccb50b16) (w 0x1202248c3790d26 0x124471a87a51a42 0x120404f87a489ab 0x32d426a8b0f0482)) (q (w 0x99c0d142418b16 0x13860ec86df052e 0x1f8454c84290fad 0x76c19385b08853) (w 0x2fd4168856909e6 0x15cc36f8e3f0cda 0x15cc1cb44f388da 0x9ac0cf839782d2))) (q (q (w 0x3b6c0b6838103b2 0x20544a48b1d0d7e 0x161c2c58583007e 0x27dc3d9426b99fa) (w 0x1f8433482d109eb 0xa12288ccad0ae6 0xdfc7d28397074e 0x9ac10f829d06f2)) (q (w 0x2fd42df8330850b 0x305c14d43978b9e 0xe8c4a3865f03f6 0x2f7c0cf8cad072e) (w 0x3e9434d8ec102da 0x1b7c1658473059e 0x17cc2c58583007e 0x12342298447043e)))) (q (q (q (w 0x33f47318d21083a 0x13ba142c28504d6 0x100c6e0869b0cbe 0xdcc52c82cb08e6) (w 0x17cc142806d04aa 0xfc135821f083a 0x29b2135ccfd0ae6 0xcd42eb42858cbe)) (q (w 0x47c65682850cda 0x1b7c52c84030e7a 0x10742c585870ae6 0x2e4405287a4850b) (w 0x15cc34d82850be6 0x9ac67e846d007e 0x205420e837304aa 0xc7451a8f8c814b))) (q (q (w 0x107405281d5062e 0x162c40a825506e6 0x27421440a58b0e 0x3dc09a8cb90f4a) (w 0x5b4112816702ca 0xfc36f8b430be6 0x162c1358b0f08da 0x2942c386bf1b5a)) (q (w 0x347a09accfd0ae6 0x89636f81051972 0x1e9404e89c713b1 0x2c3c11281650036) (w 0x1afc2ec858b04d6 0x15cc05287e10b0e 0x6c0218e8a8037 0x162c1358b0f02da))))) (q (q (q (q (w 0x2e146d68573014a 0x59a00dc587026a 0x1a6c18e81611a66 0x36b409a8b850036) (w 0x162c2c3803f1cc6 0xf4c207401b99fa 0x4d61a087a50f46 0x37640fd88bb0b55)) (q (w 0x2c3c36f81d9026a 0xe041bc858b04d6 0xfc2c389490036 0x37dc4ec413599fa) (w 0x1b7c685822583b6 0xa62142c5730fc2 0x1b7c14280a3044a 0x1932112c5730fc2))) (q (q (w 0x89440e42858f46 0xfc4a485d9026a 0x2c3c67e858708da 0xd04052858b04d6) (w 0x13f414c41358036 0x16fc14287a50a22 0x1b7c2ec86b11476 0x8961a0846d0ae6)) (q (w 0x15cc3f08df70f65 0x100c2ea828583b6 0xb2e36f857307ca 0xb2c1f5828512fd) (w 0x3d5c3d242858dbe 0xfb401382990597 0x122a167c6df0baa 0x76c0fd87a5013a)))) (q (q (q (w 0x4d41128285059e 0x9ac5878cfd08da 0x6c1a080a50b16 0x8fc6568bf4826b) (w 0x1e9429484c9000a 0x1b7c2d38569013a 0x10c413b41fb8ae6 0x1f840fd84250f4a)) (q (w 0xd0423681d90ae6 0x7ec20d8b4283f7 0x6c1bc8381026a 0x33f41358b0f014a) (w 0x6e2c58587007e 0x1e9462d84e1003d 0x1b7c1e983cf0552 0x7e2c58583007e))) (q (q (w 0x15a2052c4270409 0x15cc36f8299010e 0x2814033884a826b 0x1b7c5c6806317e2) (w 0x19e2c58583007e 0x27426a81350f49 0xdfc05280670ad2 0x162c23683410702)) (q (w 0x254426684910b52 0x6c2c384891686 0x17ca033c573007e 0x29635f81670076) (w 0x1334052837300cd 0x161c01f8b4312a2 0x19e00d84890b16 0xcc5d284030889)))))) (q (q (q (q (q (w 0x12242b986df0172 0x66c1d5884a814b 0x2e9444c8bf3016a 0xaec1218cb90d1e) (w 0x57c0828c390f4a 0x38fc2d581d9014a 0x162c2c186df0d62 0x161c0338b850036)) (q (w 0xdcc1bf83790682 0x7c3e940a58ae6 0x7640af80c10172 0x29426784ab01d6) (w 0x2e1400d858b0b06 0xde41a0858700ce 0x2200fc57306fe 0x135424087a51bb2))) (q (q (w 0x3ec1bf85ab0482 0x121c03383eb003e 0x1a3a052c01b0912 0x2e346a28c4304da) (w 0x12242b986df00c6 0x140a060c1d9090e 0x76406085bf0fd2 0x7c26686b7014a)) (q (w 0xdcc1bc837f07d6 0x121c24485730682 0x161c0338b850036 0x7645d28d1e803f) (w 0x4140338b850dbe 0x13340b380b902c2 0x161c731803f0d36 0x19e2c5801b003e)))) (q (q (q (w 0x39c1d2819b16e1 0x19c1208bf30012 0x59c0828033017a 0xfc34d84cd02c2) (w 0x398c00d858b0b06 0x32d2033c587003e 0x7c73180670d26 0x1004731401f8036)) (q (w 0x32d2033c01f0036 0x7640b6807908ba 0x3b6c033838106fe 0x162c2c1801b003e) (w 0x2f6c1c1401b8b0e 0x25cc0ec801b0b16 0x1b7c44b401f8b0e 0x60454b807280cf))) (q (q (w 0x11b45ef819f0b9e 0x176400d858b0b06 0x5b403c85870d6e 0x13040d140a580da) (w 0x5b403c80a51c42 0x25cc0ec801f00da 0x161c2c585830d0e 0x91c164401f996a)) (q (w 0x20c0038100814b 0x20e55184531be2 0x1a1c0b685830b16 0x162c0ec895312e6) (w 0x2e600f801b0b0e 0xe0c0a18cfd1545 0x6c2c5858302da 0x30605c81d3003e))))) (q (q (q (q (w 0x161c279865f0d6d 0xbe414e8cad1752 0x1b403b83dd19fa 0x162c23680b90182) (w 0xfea03bc01f0682 0x6c2b987b10b16 0x13040be40b980da 0x1fe44aa87648183)) (q (w 0x7c05c814a81cf 0x20a03bc077007e 0x254c4b9816d0d0e 0x160c00f807703b2) (w 0x7e00d85870b16 0x252203bc03f0295 0x7c2c3822319fa 0x16ac6e240b9807e))) (q (q (w 0x111c77d81f91192 0x8fc67e848d1686 0x106c2c385730dbe 0xe0c0ec8503007e) (w 0xd0400d80770172 0x328c59f40b9803e 0xfbc3d240eb80da 0x6c3d8858b1872)) (q (w 0x2e62b980b900da 0x1ce6a28d0500e5 0x3ac7e885730505 0x161c2c5895303b2) (w 0x3ae05c801f0036 0x140c36f8e5f0ded 0x2c207dc3410b16 0x2c62b98503047e)))) (q (q (q (w 0x133400489eb12a1 0x67c0d185cf073e 0x9c40588aa317be 0x160c07d80b500c2) (w 0xe0c1a085870b16 0x121c31885ab03a6 0xfc20d80b901d6 0x140a030c01b003e)) (q (w 0xd0403080b18576 0x140a030c0eb0172 0x40607580fb8682 0x16a4080824300cd) (w 0x184058807300c6 0x162c36f81d30706 0x2e400f83410036 0x2204165406181d6))) (q (q (w 0x16a475e83ed0806 0x2bcc2b440738ae6 0x85410d807313de 0x2e403081d90446) (w 0x15cc36f801f0836 0x7e2c3846d007e 0x18601f84570f49 0x31a40ed832b0f65)) (q (w 0x184326829d1962 0x15cc3d886df0b56 0x3bc017800880c3 0x16f403880b5017a) (w 0x19a40d1819d0b7e 0x162c2c1816d0cce 0x6741d28b70805f 0x32d426784ab01de))))))) (q (q (q (q (q (q (w 0x162c2c18951005e 0x29c18c831306ee 0x6c2b983670f62 0x7c18d86b7083a) (w 0x16fc778402f8b0e 0x18426c88dd0f4a 0x254422981a302da 0xfc36f8473091a)) (q (w 0xd042c5858308da 0x1ec418c837703ae 0x176400d857306ce 0x7c18d86b7083a) (w 0x2e3200fc02f0b0e 0x1e9432384570c2e 0x2bc50381f90b7e 0x36b4236803f0dbe))) (q (q (w 0x161c00f86bf0bb2 0x1ec41e481ac805f 0x7b2030c29d0ae6 0x8647c383a502d2) (w 0x15a2039c5730fc2 0x1b7c14c80871b8a 0x8fc03940a78ae6 0xaa43d280a700c2)) (q (w 0x6c236864d053a 0x7c35f85d90d76 0x1863e9802f0b0e 0x1ce29e824d1655) (w 0x16ac03981070f49 0x15cc01787e100c2 0x161c00f86bb0036 0x1e94092864c805f)))) (q (q (q (w 0x131c3e440618bb2 0x29f414c85bf171a 0x1fe42f980870136 0x4344bb805b035a) (w 0x15cc3f08dad0dbe 0x191c1308617053a 0x1afc2ec864d0566 0xfc2368587003e)) (q (w 0x1afc3e980610efa 0xbc2368587003e 0x7c2c583db0036 0x7c2c583da805f) (w 0x1fc03c848c80c3 0x162c2c181d91546 0x1a1c3448dad0036 0x5b42c3801f0d76))) (q (q (w 0xba039c02f00c2 0x161c00f86bb0802 0x5b403981d30106 0xbc344868700c2) (w 0x160c00d801f0d76 0x1d7a00dc58b0b0e 0xf4c15b87f910ee 0x288a017c7d3003f)) (q (w 0x288a030c33b020a 0x15cc03b806d078e 0x1f84047821280e7 0xf1c0d640778ae6) (w 0x1de03b876480ff 0x20e3fa82f51049 0x119c0e880530ddd 0x44c08c8b57132a))))) (q (q (q (q (w 0x1240d682ad0562 0x1fdc3fc8765011e 0x1cc1c7846d007e 0x1f4c2b987e10036) (w 0x1fca024c07700da 0x17d453e81d311ba 0x122400d846d0bb2 0x1ce024803f0ff2)) (q (w 0x29f43f98a7f1719 0x1cc71f87f10bb6 0x15cc36f87f70ff2 0x1ce00d846d007e) (w 0x1f82053c5730fc1 0x10f436540b18846 0x1bc4397873b158a 0x1194234804f0136))) (q (q (w 0xf2c0ad87d2816b 0x372c32586cd053a 0x134c4be83410606 0x195c5558497016a) (w 0x16943fa86710caa 0x1f843fb87f90162 0x1cc65a84ad0b36 0x15cc236801b0092)) (q (w 0x293a058c5f7007e 0x10ac11487270792 0x17ec2fe829d085a 0x29f430c89330bca) (w 0x12b42cd87f70fe6 0x6c0248073196a 0x1fe405380b108da 0xd0c0c7401b807e)))) (q (q (q (w 0x1fd2024c20d05ba 0x16940744073917e 0x2c632782fe814f 0x1fd205ac2ed0fe9) (w 0x19943fa40b985e2 0x40633487f481d7 0x16aa083c5a50fe9 0x197c3fa41258c9e)) (q (w 0x50e32782fc826b 0x1fd20a5c64f0951 0x12743fa415b8d0a 0x60625087f482cf) (w 0x1fd20cdc4a30fe9 0xbd43fa419d8cc2 0x81634387f483f7 0x1fd2111c2f90fe9))) (q (q (w 0x22943fa422585ee 0x9ae32785a88483 0x2522136c64f1225 0x257c3fa42718c9e) (w 0xa0e50687f484ef 0x1fd2142ceed0fe9 0x193c55642ad9566 0xb2655e87f48563)) (q (w 0x1fd2165c8290fe9 0x2adc3fa42cf92de 0xbc63278aee85db 0x1fd217ac64f15d9) (w 0x2de43fa42f79476 0xbf659b87f485f3 0x2c0a17fcad90fe9 0x30743fa43198c9e)))))) (q (q (q (q (q (w 0x4ce09987f486ef 0x1a5a1bcc64f1625 0x193c50443818c9e 0xe5e5ee87f48707) (w 0x1fd21d5c8bd0fe9 0x267c3fa43ef93f2 0x100642387f487f7 0x318a207caf70fe9)) (q (w 0x193c5c4441b8c9e 0x108e3278db8883b 0x1fd2212cde90fe9 0x298c3fa442797ea) (w 0x10f645787f48853 0x3b1a222ce710fe9 0x2ee43fa44538c9e 0x10be21787f488af))) (q (q (w 0x325a22ecf730fe9 0x193c69744658c9e 0xe4e327839288e7 0x1fd2240c64f0f51) (w 0x193c2e944879136 0x124632786a28913 0x1fd224bc64f0975 0x1f9c3fa449d901a)) (q (w 0x15602a87f48943 0x1fd2251c4c30fe9 0xd7c3fa44a99416 0x12ae78687f486bf) (w 0x2cfa256c64f12c5 0x193c59544bb8c9e 0x129632784a48987 0x1fd2264cf3f0fe9)))) (q (q (q (w 0x23043fa44cd942a 0x134e32787e8899f 0x1fd226ac64f17dd 0x16243fa44d9976e) (w 0x13be4b687f489c3 0x211215ac2b50fe9 0x193c03744f38c9e 0x13f62e487f480df)) (q (w 0x1fb2288cd0f0fe9 0x193c2dc45238c9e 0x14f65bd87f48a53 0x1fd22a1c79d0fe9) (w 0xe43fa40e981d2 0x92612487f48073 0x1fd20a2c1450fe9 0xff43fa4245848a))) (q (q (w 0x15567ae87f487fb 0x1fd2278c4f10fe9 0x193c28544218842 0x10e632784388a17) (w 0x1fd2247c64f091d 0x193c7da42318462 0x15963278c288aaf 0x1fd223fc47f0fe9)) (q (w 0x193c2a3444d889a 0xb9617287f48a8f 0xb6a07ec0fd0fe9 0xe2c3fa42db8c9e) (w 0x15a676d87f48717 0x1fd2186c30d0fe9 0xa2c3fa41998332 0x5b60b687f48517))))) (q (q (q (q (w 0x1fd2052c0a50fe9 0x3d343b040a7814e 0x1de03b85928b07 0x89a2c3ca8d0295) (w 0x3f944014589806a 0xe5c45b83a68b17 0x93c0928c68872f 0x16966f585fc8b3f)) (q (w 0x16a63f785090fed 0x16ae3e48ce50f8d 0x2c8a2d7c1c10261 0x3eac3d645b983aa) (w 0x1eba2dec7c90f8e 0x1d2c34145bf9f56 0x1f5c2df87d88b93 0x174e16e8a548b7f))) (q (q (w 0x14be4c7852f0b31 0x65e07f81971d25 0x2f1c07f81531d25 0x2f45324153807a) (w 0xf601e8bc700f6 0x32c03d821b0a5d 0x57a01dc03b018a 0x2f603d898f032e)) (q (w 0x402062c53f0ad1 0x124c075410185a2 0x65e29f8f2882bf 0x3892297c1b91cd1) (w 0x29a4669456992d2 0x149458045e5807e 0x17e672887d68be7 0xc9a2fdc34d0d51)))) (q (q (q (w 0x69a302c3291c86 0x19bc08040e581ca 0x9b6359826c8203 0x25f2303cd1d03b1) (w 0x167c004460d86a2 0x183e01981648b3f 0xa6412681251b89 0x1f72308c6df052a)) (q (w 0x1542c943898712 0xd3428486448c2b 0x189e09584388c3b 0x21243df462d861e) (w 0x18c674688168c5f 0x18ce35486ad0ce2 0x126a31ac1bb12c1 0x137c25780db14c2))) (q (q (w 0x12c04d83f31366 0x19fa06dc1ad0352 0x24bc1e783d10972 0x1524214449b9522) (w 0xd9c6d080ae895f 0xc8c1e944b983ae 0x25dc1c889f68647 0x2b9231fc34b1c06)) (q (w 0x193e1d988770092 0x10a2329c25d175d 0xec4709465d80aa 0xf4c69281ac8cbf) (w 0xa2625c82888cc3 0x116c2f2848d0b29 0x12362b1803f12d2 0xc5c7c380a505f5)))))))) (q (q (q (q (q (q (q (w 0xbdc1f382fe85f7 0x1b8401c844505f6 0xb2c10c81070c72 0xbfe002825303fa) (w 0x11242c882fb0889 0x1abc1f584471682 0xddc2f48145040a 0x864083863905fe)) (q (w 0x94c0fe80050596 0x41c6958c00828b 0xe417dc1450c72 0x1114255819885ff) (w 0xa2a0ccc107084e 0x1c2a181d9014e 0xbec01f84e10332 0x41c31c8c0105fe))) (q (q (w 0x51412982cb0432 0x128407281a0814f 0x1eac004828d044a 0xe42268b5d0866) (w 0x32b46388b3281cb 0x6840da8d628333 0x17a434e428b833e 0x3ac14582cf178e)) (q (w 0x13c4031805d0332 0x5b40728007120e 0x41c31c8039007e 0x1b40a282cb0432) (w 0x27d412980a703f2 0x38431582ac80bb 0x1cc0fa832f1f0e 0x18e422583eb15ae)))) (q (q (q (w 0x1b4c2c840a7820e 0x27bc2f940e5807e 0x29c21380e5055a 0xbdc0038445094e) (w 0x104c20b83f90866 0x108422b807307d6 0x17408386390896 0x1b840d0816c800f)) (q (w 0xfec6c2806d058a 0xb940c084ab0982 0x1084039853d040a 0xb3c1b686390896) (w 0xfba053c107000e 0x39631b81d30bea 0x59c21980030805 0x17431c844b08ae))) (q (q (w 0x516083800707ce 0x17d419a85f3084d 0x74c01c84f71ab6 0x1084039863701ca) (w 0xdb41f386390896 0x5140538107000e 0x18e4225845716ea 0x3362003c27d020e)) (q (w 0x1abc1f7407389c6 0x1cc07582ad13aa 0x1ce13e805d020e 0xb401586b119b5) (w 0xfbc05281a7000a 0x76417b8cd90806 0x3a44f789d50b22 0x1cc02e81070c72))))) (q (q (q (q (w 0xffc0cd80088057 0xf9401582ad19b2 0x18e45c68a210442 0x1a413e805d020e) (w 0x2882016c00705da 0x41c31c802d07d2 0x9f41f48132805b 0x1a6003802d0c12)) (q (w 0xab466c80390b21 0x115422880730056 0xb413e805d07d6 0xf94099402b80d2) (w 0x1c016860904fa 0x32d44ea40078056 0xb62b982168057 0x196a02ec0390ae9))) (q (q (w 0xa8a034c5b313c2 0x21c109407383a6 0x90410f8d1d197a 0x1f840e986df0d7e) (w 0x27c426d40a58072 0x3962bb805c814f 0xf1c3be8f1b1029 0x1f8461c8f33020a)) (q (w 0xfb452387f081d3 0x1df408684dd1366 0x1e9405284ff0a7e 0x1f8407287ef01d2) (w 0x19843d240a58072 0x8543e983c71092 0x2941a0837d06e2 0xcda052c0390dbe)))) (q (q (q (w 0x271c1968df70096 0x1c405440e5935a 0x2a64f6829880e3 0x1a9a074c6390489) (w 0x3ae2f085b30816 0x21dc14e8c5b0f85 0xfaa083c6df07a6 0x6f41f84133886e)) (q (w 0x274410c80ae828b 0x378c71d418186e2 0x5060a089ac8333 0x1b8201ec03d0179) (w 0x14e470140bd89fa 0x29d42af85948337 0x14b430a41a1807e 0x7d61cb87a4834f))) (q (q (w 0x40635581010651 0x9b2102c5731301 0xe417c42158636 0x86601f8b54842f) (w 0x334a10fc03909b1 0xfc4b44221807e 0x9160c183688483 0x1ca0abc1d502ad)) (q (w 0xe421740738c76 0x94e04c86f08073 0x1f643e48159101d 0x1d7a136c8110f72) (w 0x38b43d0876b0ba6 0x156213ec7a50356 0x15fc56285070a02 0x3e1c1d2428d8afa)))))) (q (q (q (q (q (w 0xd9c3e58bce8547 0x302a141c2fd0506 0x45426b8ac7158a 0xca432884da822b) (w 0x43e1a8810f14ce 0x76c19a8ce50889 0xecc36387cc855b 0xa743e987f9079a)) (q (w 0x1dba162c341019a 0x39bc3fc875f1402 0x101c2a482c50b42 0xfc66a85f50b32) (w 0x1b7c2ea85d90036 0xc4c1c681b5004e 0x5b46a781d3067e 0x1401180250632))) (q (q (w 0x6e452542c580da 0xdcc2f48bc70b32 0x169c2ea82c50d6a 0x15cc3f0801b0dbe) (w 0xc640b68d4f004e 0x1b40028023004a 0x1e40dc9004858b 0xb3e2b98d3d0597)) (q (w 0x67c265885f0569 0xdcc01780790a2e 0xfc16282cf036a 0xcfc18983411f12) (w 0x9418c816d1a9e 0xad603680050046 0x3340cf87ab1d81 0x6c36f800300f2)))) (q (q (q (w 0xfc1c6801f036a 0xcfc18983411f12 0x1f4c0e9816d1a9e 0x8c0128319056a) (w 0x7a066c06d000a 0x1f4c06683730596 0xc4c1a08f89007e 0xc640b68d4f067e)) (q (w 0x1b40028023004a 0xbc0598502803f 0xd04189801f03b2 0x940118d4f067e) (w 0x397a00fc03f00da 0x21241e987a5053a 0x162017c6df0047 0x6fc06581d90576))) (q (q (w 0x1b401989bb06ca 0x2e843ee40338036 0x1b401187d70ef2 0x1f5c2e387608047) (w 0x8c0198a9300b3 0x1f8436f806d0682 0x32a011c01f0ae6 0x9fc14e8a39037e)) (q (w 0xcf40ed8753013a 0x6c42181230f4a 0x1df41ae87f68067 0x8c00f8033005e) (w 0x1cfa011c06d0fa6 0xfc3fc87c30766 0x592011c5a10046 0x155c3a9816d036a))))) (q (q (q (q (w 0x14fc51a833d1086 0xdcc04282550246 0xbe011800500da 0x1dda019cea30ff1) (w 0xbc01f80331e66 0xbe3d285730fc2 0x10e419f80b503b1 0xc0fb8c7b1c12)) (q (w 0xce00f802f0dbe 0xc540be85c500e9 0x1f942a98a350b02 0x140368b4f06ce) (w 0x29203ac023007e 0xa7403a81d9095a 0x1b7c0018c7b1976 0xbc0148023003e))) (q (q (w 0x7e03687d30066 0xb4432b859b1ab5 0x48c3fb833f0ce2 0x3ccc3be89bb010a) (w 0xfc36f87f90fc2 0x175a011c1fd0ae6 0x2ffc4e7853b024a 0x184414e8b0703fa)) (q (w 0x15cc36f80230f4a 0x8e2d081fd003e 0x9dc2d08e991975 0x7c0fe840f0682) (w 0xa9c21840298046 0x100400e83410052 0x9dc2078511000e 0xc0fe85a10046)))) (q (q (q (w 0xcf200ec01f0036 0x383c139806d01f6 0xc3098b348047 0x1e8c00f801b000a) (w 0x380404e82810452 0x76c3a980251c1a 0x74139806d0046 0x353c14e80888047)) (q (w 0x1b411f829b052a 0x8c3d281f70dbe 0x3e42264025803e 0xa2400e85730b4e) (w 0x1442012c01f004a 0x94648874504d6 0x7401187a503ee 0x1b8400ec003003e))) (q (q (w 0x21dc3e1401f8c76 0x19bc0af40238ff2 0xc42012c82d13ba 0xd5433e80f305ae) (w 0x1b9c1f186f9075a 0x68a014c1e70e0e 0x172c650402f80f2 0x2c942b382908067)) (q (w 0x21636f8e5880eb 0x62a044c56b17fd 0x7e411f824b1b22 0x31f420f40b380ce) (w 0x3ce59d8b9c819b 0x1e9407dcb590ec9 0x1ecc61c89a9098a 0x2aa2091c13706c6))))))) (q (q (q (q (q (q (w 0x21c3b287f70582 0x2dc41a884c50f4a 0x1ecc61c81ad1352 0x1b7c091813706c6) (w 0x198416087d28247 0x21c3b281db0532 0x6b44d4832b0f4a 0x48c1b187b31872)) (q (w 0x4fa091c1370dbe 0x131c37a820f01ea 0x9145e481711cc2 0x97c0fb870d0f86) (w 0xf4c1e786610a2a 0x5a403687d3001a 0x5e428d8e3881eb 0x1d41d787f90312))) (q (q (w 0x1bc437187931e16 0x91203ac09b012a 0xbac00480751762 0x1bbc0e8825903b2) (w 0x26a43b28f3502d2 0xd641a98341010e 0x26c07a835d0fee 0x1b7c0d481ad012a)) (q (w 0x1e940fb806d0fa6 0x1f0a03ac1231872 0x5c4004879301e6 0x7dc03a80cf02d6) (w 0x1d9479a81a902d2 0x1e940d680871352 0x1d609186df1872 0x3ce71d84e90fc9)))) (q (q (q (w 0x1fdc03a80af067a 0x26c07a834106ba 0x6b40d487a5012a 0x1b43e986df1872) (w 0x1d62b9805d0246 0x11bc233843b0af9 0x4fe0298c3081eb 0x2b240d281090b0a)) (q (w 0x57e03a81a501ea 0xf243fc8fe11a45 0x15f414e85490a9e 0x161409e846f07a6) (w 0x382456484ff1912 0x267404380950f4a 0x414084815f0356 0x1b409b87d300ea))) (q (q (w 0x2bc07940758246 0x15cc02e81f917fe 0x1df42b9801706e6 0x1f2c27940f380ea) (w 0x21f4299891109f2 0x5c09383731086 0x15cc02e80f30efa 0x3e8c16340f380ea)) (q (w 0xe8414b868f06d2 0x10c05b80bf0362 0xf9c260816102c6 0x1f2c32d814b0012) (w 0x10e42186df0926 0xc540048b9d0161 0xf9c20a80e311a6 0xb4402184f9080a))))) (q (q (q (q (w 0x5c02e8d811086 0x10e03e81270ae6 0x2c634883c91ab9 0x2c205bc8ad11c5) (w 0x1d92058c3ed00da 0x3574043808f018e 0x764058826504ce 0xd0420284130832)) (q (w 0x204a058c3ed06ca 0x2c421c81f7004e 0x9e1b280170dbe 0x8fc2bc82cd0cb5) (w 0x10e40ec82d11702 0x5c03686df190a 0x174135807d024e 0x1b7c05b40b18ae6))) (q (q (w 0x1fcc1c88ec8816f 0x1f4c1e787f10f86 0x41c3fc40bf8356 0x2fc41c086d70fa6) (w 0x1a4424980bf0792 0x1b400b805d03b2 0x90c0428bd4817f 0x76434880bf00c6)) (q (w 0x13e424980b1016e 0x10c1a08365004e 0x1b402e86df04d6 0x49c2b9801701e6) (w 0x3b428b402780fa 0xc6405185c501ee 0xe0436b8267091e 0x19c05982991a16)))) (q (q (q (w 0x1b7c1e983cf053a 0x7e42d0806d00ba 0x7647148bff0682 0x49c044807d113e) (w 0x3cc0138573002e 0x9e03a877d1636 0x1f4c0ed834d0655 0x3b6471a8e790532)) (q (w 0x14842a887930362 0x152436f87370e26 0x382c3074043896a 0x2ec445b83410362) (w 0x1f0c1d383290f26 0x398406782df02d6 0x6943b280430dc6 0x21c04780950136))) (q (q (w 0x17403a877d002e 0x5a427f857309a2 0x45c088902e8087 0x10c0d680f508ce) (w 0x10e2be857f096a 0x18e16e8f050ed9 0x21f44518d1d0545 0x18c3e18c7f165e)) (q (w 0x6943b281450fa6 0x1fdc2348087011e 0x5a402189af0816 0x1d43be80170dbe) (w 0x10e2bf857300ba 0x3cec0b081b11949 0x21f44518607063a 0x2cbc2b980170dbe)))))) (q (q (q (q (q (w 0x1b7c2b980171e4e 0x1fcc65083f680fb 0x1bb421d84430452 0x26bc1a687270af2) (w 0x5c36f807d0fee 0x134402e80750efa 0x13fc2be84b50ae6 0x1f4a00bc7290afe)) (q (w 0x1d43be80170a4e 0x1b24337806a802f 0x1f0c16e891f0cb2 0x13443b28499002e) (w 0x12d42a4857300ba 0x4144ca857f0afa 0x6ac04381a90222 0x44404a86f10e6a))) (q (q (w 0x10c0d481ab022e 0x1d8200bc0270f66 0x11dc00b40279216 0x1f3a00bc5730fde) (w 0x2f1a021c7cd0c1a 0x165c02ec05505ea 0x1ae00b852d0b26 0x32aa03ac017034d)) (q (w 0xfaa03ece7517b6 0x30c065807b10ca 0x5f407f8151028e 0x76203dc3d7002e) (w 0x67a017c0f7005e 0x55450d85cf00e2 0xdd4017817d00f6 0xbe00b8e1907ae)))) (q (q (q (w 0xa6a038c0170911 0x164a03dc29908ea 0x17600b893f00ba 0x342a042c0ef0295) (w 0x22431e81f91c6a 0x2ce00b8ac08163 0x3e2a05bc2930f49 0x235427b83eb01de)) (q (w 0x2fe00b812101ee 0x30e1ae85a113d1 0x2faa02ec05d14e9 0xd0435f84ff1592) (w 0x380c29c862e818f 0xa745d140cb8696 0x2c741bf85d907b2 0x26c5e040e38a66))) (q (q (w 0x440098ce481db 0x144029860081e7 0x3fe00b857480a7 0x1aea083c8eb155d) (w 0x2ba084c367198a 0x8fc3d241218706 0x4de00b87e08247 0x6a461c81691e0d)) (q (w 0x5c0c687e0827b 0x1b320a3c77d028b 0x1c4c3758625077e 0x26c01183590dc6) (w 0x25dc0d687d30096 0x42406787f900da 0x3e1c19d8105025e 0xc041b386bb0cde))))) (q (q (q (q (w 0x13fc00b81d503ae 0x3fc00e8147007e 0x8e09b85050a1e 0x1d942f881b91ccd) (w 0x2dc43e9808f0f86 0x1b400d810d035a 0x51c01f84ff0ff2 0x762067c13701fe)) (q (w 0x6040868109827a 0x51c27f8023019e 0x33e3be8023826e 0x37440dc8a5d0fa5) (w 0x1ecc3e187650c7e 0x1f840d68b71011e 0x33c07f87b1002e 0x5c1c2412f802e))) (q (q (w 0x16c71a80a882a3 0x26a408487a50eca 0x6b404387b31876 0x5440b481070dbe) (w 0x1ec40a384ff025e 0x16e3be8017019e 0x1f4a054c0db0fe1 0x18fc5e08471125a)) (q (w 0x379404d81b90fe6 0x6a40d68a23000e 0x1fe43d987c30152 0x141401f810d0046) (w 0x8e07f805b026e 0x6a40ec8169020d 0x29409b810d027a 0xcb416881c6819f)))) (q (q (q (w 0x8a084c1e51dfe 0x16c27f8145019e 0x43c3d940238efa 0x26c263405b8fee) (w 0x6b40d4821104be 0xd7435683d3079e 0x4065478100819f 0x1ec43f0802308c1)) (q (w 0x4be1a88100821f 0x1b43fc867103e5 0x4dc3fb803f00b6 0x16e00b802301fe) (w 0x1f4c06780830f85 0x20c08087b28107 0x8c09b87f70186 0x20e09b810d00b6))) (q (q (w 0x1fdc02d812f0f65 0x1b43d88023026e 0x16e3be80170106 0x4c025843f014d) (w 0x6a40d6857b0812 0x4e41c87ef09ba 0x7e42cf80af0331 0x222c1a087a51192)) (q (w 0x12c043800d1e66 0x4c0d481ad003a 0x16c00b86df0fa6 0x360118137021a) (w 0x6a40d684c511dd 0x43400687d30f66 0xa0a006c023026e 0x6e437b4013802e))))))))) (q (q (q (q (q (q (q (q (w 0x23c18687a50bda 0x1b7c0d68087013a 0x4c0ec801d0046 0x5b402d80a5002e) (w 0x3409b810d01fe 0xd2c06c83288027 0x1f4c025809b0c7e 0x1ecc08681a9035a)) (q (w 0xd1447787d280b7 0x8c02d81a9035a 0x4c3d98137021a 0x76c195400d801a) (w 0x3e1470140138cc2 0x5c036810e8047 0x1e9202dc7ef001a 0x1ecc61d89a9078a))) (q (q (w 0x1b400b805b0f62 0xae4039400d801a 0x343be405b80da 0x5fc46d8008801b) (w 0x6b433080870682 0x167a039c00d0dbe 0x232452c8bff023e 0x6b433080870682)) (q (w 0x7e400680170dbe 0x41c63f81d88107 0x1261e58048814f 0x1b9c04a8173035d) (w 0xcb41a781e90e0e 0x2cc2061c2dd1ba2 0x269423b83f3158a 0x341b78392819f)))) (q (q (q (w 0x1afc09687e481b3 0x6b2080c00d06e6 0x5a4053406380c6 0xb4428540a78352) (w 0x26c38f41078cde 0x2b14584842d1532 0xfcc40d8477019e 0x21c1ea410f934a)) (q (w 0x1b7c08d89c7014e 0x11ec23540a7801a 0x4b639f87650766 0x134c0828f4717fd) (w 0x4dc3fc812d0106 0x3400b81f90b42 0x1f4a041c0ff007e 0x30e404e81050192))) (q (q (w 0x20e04180c98f4a 0x93c06c808103b1 0x3405d8525019a 0x20c13580c9007e) (w 0x1bbc14f40bb81fe 0x33947bb887681b3 0x1f4c1f987f30f86 0xfc05d87f10ff2)) (q (w 0x404239412d81fe 0x26cc07c84ff06e6 0xfcc006812d020a 0x5c04187f10fc2) (w 0x40605d80ff007e 0x1fcc08f82ad00e5 0x3400b813d032a 0x482039c3f3024a))))) (q (q (q (q (w 0x340eb80f906e6 0x1f4a090c03f002e 0x4840ca810500e6 0x1fc43f0801d001a) (w 0x3fc05d80170106 0x84a039c14f0202 0x5c1004083813a 0x1f4c32787c28177)) (q (w 0x17dc3fc87b30282 0x1f8405d87a5007e 0x40607f8073002e 0x1b7c3e980630f85) (w 0x1cc3f087b30236 0x104424a4063802e 0x10ac58f84df14fa 0x8a42ff846308be))) (q (q (w 0x18c3f98619074e 0x26b404a809b02d2 0x4043d9811b138e 0x1fe400b80730fc2) (w 0x193a031c0ff007e 0x746e740739d46 0x12ea080c0170dbe 0x18c0368d09047e)) (q (w 0x34d428681d88243 0x1ecc08d8b71024b 0x5c03687e10772 0x3fc031800d0382) (w 0x2ee05d87a4825b 0x4b6031806d025a 0x2f641dc812103b1 0x18c00681c1025a)))) (q (q (q (w 0x18c03680bb01fe 0xd9405a833880c7 0x486031800d03f2 0x4a03dc07b17fd) (w 0xecc24d40138dbe 0x496092800c825b 0x4be03181d506bd 0x18c10f80b91931)) (q (w 0x4f6031835e826f 0x227a0a2c6df1821 0x22040048257044a 0xaec6858cbd00ce) (w 0x18c36f81f903b2 0x24112888280cf 0x34421806303fe 0x38d479a8860828f))) (q (q (w 0x181204fc6df013e 0x2b94199414f8e02 0x26e414e8105035a 0x3436f81d90786) (w 0x168407f8063000e 0x2b9401841518242 0xa740cf8581178e 0x28c02b805f1a16)) (q (w 0x1fe40a88331010e 0x5b40da801b0dbe 0x18c01f8007001a 0x16840fc80ff003a) (w 0x19c15f81568063 0x1c08081210062 0x1fda003c06301fe 0x46c3e98013069a)))))) (q (q (q (q (q (w 0x4e3d980170fc2 0x20c0648007800e 0x5c3f080070f4a 0x26c1828534800f) (w 0x271c4d689f7012a 0xd0433787f90d9e 0x17a43d980e10d6e 0x15742b083eb0a82)) (q (w 0x1c29f85990a92 0xfc00b87e10036 0x34031816d036a 0x171c3af400781fe) (w 0xc600b87e10f8e 0x1d9408c86e301a1 0x288c0b881730fee 0x1fe401883b30de6))) (q (q (w 0x5c00387e10fa6 0x1d02018c0ff007e 0x166c2d180250e5a 0xfcc2ed89bd143a) (w 0x18c3e687c70f9e 0x3fc00b87e1007e 0x168c3788742804b 0x3fc01f87f880af)) (q (w 0x51c0408a8680bf 0xa741a0868f197a 0x1f4c0068ae510ee 0x1c018802500be) (w 0x2d5c5e240258bee 0x1f3404e86e31d4e 0xd5406c40318f7e 0x19e43b8ae50fee)))) (q (q (q (w 0x11c02f80310fa6 0x4644ab82250012 0x1e9461c81050226 0x5c00387e1004a) (w 0x9607f801d00c6 0x2d4112809f0011 0x1bcc0d2836a8103 0x1c3e98a230766)) (q (w 0x18c0404083802e 0xe2040c0ff003a 0xfc031800d029a 0x204041409f81fe) (w 0x19c01840818f86 0x30e408281130232 0x17c04087a50fa6 0x2402380170fc2))) (q (q (w 0x27c11280ff003a 0x18c00380250b4e 0x46c0098d1e804b 0x943d980170fc2) (w 0x4d40a380608027 0x29406281d9019a 0xdcc07f825500c6 0xe2012c013001a)) (q (w 0x942d387f90102 0x18c01f80070192 0x3fc009800d06e6 0x1e415d8efc800f) (w 0x1fe42f887a50ebe 0x21c04e808f0fa6 0x3140ec803f035a 0x16645e38549014a))))) (q (q (q (q (w 0x6d400d80130a7e 0x1f8408d816d001a 0x18c00387b3002e 0xf1c5b8400781fe) (w 0x4e003806d002e 0x30e43d283b90249 0x1f8400987b30236 0x340e0806d002e)) (q (w 0x12a2003c00701fe 0x4e07f8063003a 0xa744d480270bcd 0x2940f882990076) (w 0x5a463f812f03b2 0x46c0d681a9010e 0x1b7c00987e10f66 0x6d4003801b002e))) (q (q (w 0x18c07f800d02da 0x960098200803b 0x1c00b801d0f4a 0x7603180ff02da) (w 0xb4419489a90b05 0x4f42d3803b0586 0x6a404381690282 0x340da801b035a)) (q (w 0x4c3f087b30236 0x1c0b68137002e 0x18c07f803f003a 0x6c29f80a68037) (w 0x4c3d987e1001a 0x1c03180ff02da 0x940b64013802e 0x5c003806301fe)))) (q (q (q (w 0x32aa009c0130f4a 0x340e083b9028a 0x4c03680bb01fe 0x22403d4007800e) (w 0x6ac082808703f2 0x13fc518400d8352 0x5e0038c808027 0x179c00dc45b0261)) (q (w 0x12443cd401d8f76 0x46c07487e0804b 0xedc4be87ce804f 0x18f400640318f9a) (w 0x92006c99d0f4a 0x1e943f0812703f2 0x2b243ad88531912 0x1c3fb87ef08ee))) (q (q (w 0x2fc060814a804b 0x1c0d884f705e2 0x1f843b28549020a 0x13fc64483291096) (w 0xd3430e82b70afa 0x242c23b8ac905ba 0x1f0c3fb87ef0f66 0x27d41284025804a)) (q (w 0xb42b440398372 0x1d940dc821908b6 0x1b6c36c861712ce 0xecc1b487f90ac6) (w 0x1c3e1873f001a 0xd8c22d8764801b 0x5646e888270ff2 0x1fdc00687b3069a))))))) (q (q (q (q (q (q (w 0xe2012c0250f86 0x943e94039800e 0xee00389f4804b 0x49c3b280b10011) (w 0x1f843d28b0d042e 0x1d6c27f8c890406 0x11dc3fb8ac910a6 0x2b1201fc7ef000e)) (q (w 0xec427d855907da 0x144c3f081050766 0x163c1e784ff0a32 0x1f0c564861d0afa) (w 0x1ecc23b8007069a 0xfc3fb87ef008f 0xe43b24025804a 0x3600680248073))) (q (q (w 0x209c42580390ff1 0x1fdc3d9834d02b2 0x1f4c012800d0f86 0x962378b10801b) (w 0x15fa01ccc530475 0x1e92009c0070026 0x1c370403f802e 0xeb4159814e80bf)) (q (w 0xacc4634061875e 0x18e3b681ad055e 0x19e37d80951491 0x3d3a009c4790025) (w 0x144c0bc406180c2 0x1e601289af0e4e 0x5bc1d88e6d0ea9 0x1e940038d2a80f7)))) (q (q (q (w 0x6b407681a88103 0x45c08886f08107 0x4c456140898106 0x1f2c24b408f8f5e) (w 0xd044ce87a50872 0x4141b484f71096 0x2b8a04fc00716e2 0xec475240a38c4e)) (q (w 0x28e00380a2814b 0x28c3db81851891 0x1fdc72287a50e62 0x32ba053c00d0d86) (w 0x82475581ab1a22 0xeb41d781db002a 0x3d3c42d829d0b1e 0x1e943fb890b069a))) (q (q (w 0x1fbc05382dd0a62 0x29e003862c802b 0x308473080950355 0x45c1e783ad0dd6) (w 0x18c02482af0566 0x1f8405387bb0eda 0x202429880cf0f4a 0xeb472a40498f9a)) (q (w 0x216c15782b3022e 0xb7448580631e9e 0x28c38440b18f6e 0x28e00687f70e62) (w 0x1c9c0148c210105 0x16cc56783f50e26 0x167415782b3057a 0x1c3c42a85130bb6))))) (q (q (q (q (w 0x11dc56489a50162 0x1fdc4d787c3002a 0x1fbc00680a30a62 0xd347ad8060802b) (w 0xa63db82dd1216 0x1aa2030c29d0ad9 0x20b428985190906 0x1f3c3e385db0ce2)) (q (w 0xed440b40838f9a 0x1fc2051c5f71016 0x29c38440b1905a 0x1cc3d940a7801a) (w 0x2c428487e1014e 0x28c00680490ce2 0x542fb800d0106 0x1ce6c087e08093))) (q (q (w 0x63c6e5877f05a2 0x12d41a0835506ba 0x2d941e787b50566 0xecc3a885fb15ca) (w 0x10d4338882d0bb6 0x1f1440087fb1006 0x5400685f70092 0x1e638b80788093)) (q (w 0x144c51e81df0af9 0xc435483bf1f0a 0xc7c1a68f4f16d6 0x195c06e807905c6) (w 0x19c432a8b5701d6 0x1f243e787c7058e 0x2cc2c540318f9a 0x1e656484ff0c62)))) (q (q (q (w 0x191431981051671 0xb741a683290cb6 0x26f41f680790f7a 0x205c408859d1abe) (w 0x268471c40799016 0x203c497830b0c32 0x147436640839012 0x834041867116ae)) (q (w 0x1e41d98ae510ee 0x12400a800d0062 0x2b3c258888e8063 0x2d5c075861f041a) (w 0x2b9432a83cf16ca 0x1fec40186710766 0x1c643fe87c51002 0x3400a80490062))) (q (q (w 0x8bc13085fc802b 0x1dc427f852e8063 0x1e60988dd08093 0x1102041c45b0eb1) (w 0x333432680a384c6 0x176c1aa835b0796 0x2c61ae8781014f 0x2d629b81b50bd5)) (q (w 0x2c405380070f2e 0x212472040b18bee 0x209c04140bb800e 0xec405880ba817f) (w 0x19e03380a48163 0x6e436d81770b29 0x1d5c03380650ac6 0x176c15b82a9055e)))))) (q (q (q (q (q (w 0xd6c1ae83550f02 0xadc0414065800e 0x3c17080388107 0x197c13a825b009a) (w 0xe605289971492 0x19401c80b50105 0x17dc05883cf07a2 0x1f0c00a800d0fee)) (q (w 0x2440f34065800e 0x26f400c87590e0e 0x1674387845b0df2 0x1df41a688cd0f32) (w 0x1fc2058c35d06b6 0x2c4110846d1716 0xec41ae83cb0efa 0x3582058c3af075a))) (q (q (w 0x1be42d980b58032 0x2124159870f0b3a 0x2ee46687990bb6 0x3063b481b904a1) (w 0x19bc2c881770db9 0x176c434893509fe 0x2ec2b188270182 0xebc1d683b100f2)) (q (w 0x2ee00380b107a6 0x164c3f884ff10d1 0x2ec05f8563036a 0x2c600383b10162) (w 0xaa437c80b51379 0x1e042ce870f0062 0xb841cd40318f06 0x20c0b7865f0072)))) (q (q (q (w 0xf441e7835b06aa 0x176c0bb86da8107 0x20c2b182210fe2 0xd541ae835b0062) (w 0x2c41e783d11e9e 0x1fdc00a87c300ca 0x209c0244031801a 0x202c2e280a708ca)) (q (w 0x1e4a024c0070bee 0xe43c487711cd6 0xf3c1e8835d056e 0x1fdc00a85f70092) (w 0x1c01887cf001a 0x39844ce81e68093 0xd6c37c86eb0e0e 0xebc1d68019069a))) (q (q (w 0x186c32340658f9e 0x102c393408383be 0x119449a8b69096e 0x1f3c1d6806507a6) (w 0x20442ce89bd0e1e 0xabc6de40659016 0x3d3c622835506b6 0x20c03283cf07a2)) (q (w 0x167438789bd0032 0x202c6af80491022 0xc63fb800d0062 0x6b2024c52d0fc1) (w 0x25dc08684c70136 0x63c1688dbf0fc2 0xd0410687cd06a6 0x1a3c00485f7079e))))) (q (q (q (q (w 0x1963d2801f053a 0xf41cc8549199d 0x47c07b82d91786 0x24032878706c2) (w 0x1eec0dc801f0d1e 0x17dc01c864f0f26 0x2ff43b78ea30f4a 0xecc1e7820d053a)) (q (w 0x7e3e68ae5055e 0x1c9c2ee840d0b65 0x2a441858acf0cea 0x203c30c859d125e) (w 0x2b941e7820d003e 0x7e40487cd0766 0x234437281db11f1 0x2cc27b83ed0926))) (q (q (w 0x74439687e1024e 0x170c1ad86210c46 0x1d445ab8341076e 0x20b42ed84ff0d52) (w 0xe600386710f8e 0x1a9c168872d00e5 0x3a8c32081d1031e 0x8343d982610766)) (q (w 0xf3c1aa834d0682 0xecc3668b650886 0x1864572801f0ce2 0xf3c1ae86cd0efa) (w 0x7c01c83b30ce2 0x1f4c018800d002a 0x1b6c3a386d8802b 0x3aac0f0885a803f)))) (q (q (q (w 0x97c1d68391022e 0x242c1a68f4f0b1e 0x8c442781328063 0x32243f08cf50e26) (w 0x28bc28485130a32 0x2b8c001800b1cc2 0x1fdc3f880310f66 0x9042a24031800e)) (q (w 0x116c01681b9196a 0x1d9201cc0070ac6 0x176c14280391cde 0x1fdc3f880310fde) (w 0x343fc83690f86 0x163419e4031802a 0x4ac5714039800e 0xacc2ad403d800e))) (q (q (w 0x1da2032c76d012a 0x1ce3fd878108b6 0xe72041c99d007d 0xd0416883d300c2) (w 0x2b8c01c858d190a 0x7c3794061800e 0x13fc55f40a79986 0x32d43be859106ba)) (q (w 0x15405387ef08b6 0x21c03085a70592 0x1e940d481050356 0x1c0068015133a) (w 0xc43e187f70106 0x15241a08abe80c3 0x29e28489a50072 0xfcc1ad81e711a1)))))))) (q (q (q (q (q (q (w 0x1b9c3838073126a 0xc7c0068995012a 0x6a40898119021a 0xa1417b866f0356) (w 0x26743d280a70fde 0x6a408280830b4e 0x5400680610fc2 0x1ca030c0310fee)) (q (w 0x6a40858995003e 0xf0402a87b31e9e 0x540068061008e 0x7e3fc80310fee) (w 0xc600385311c81 0x5840b2815301cd 0x11e1b4852d036a 0xe400580d90f49))) (q (q (w 0x49c02387ef15c6 0xd041aa835d0efa 0x5c43fb8ae5079e 0x1c1d986c302e6) (w 0x343e183b30de6 0xabc7554039803e 0x2b9410680db0232 0x1fdc43b8b570fe2)) (q (w 0x1f843e183b30de6 0x7c00a800d0072 0x1f0c0ae87b2801b 0x363e9800d003e) (w 0x5630d843f0c8d 0x1d7c3bb845b0f9d 0x193415b8764803f 0x1c29881ea8073)))) (q (q (q (w 0xd2415983d2808f 0x1ce04d8e9e80c3 0xac2041c1290291 0x1564203840516be) (w 0x1af204dc0070ff2 0x29f454888770bb2 0x60c04d40a78766 0x26e0068627013e)) (q (w 0x26c3f08507021d 0x1fcc2ce8acf014e 0x12d429887a50062 0x11dc2bf857d09fe) (w 0x3402387c30fe2 0x27e09687f88137 0x1f0c34f80550852 0x29e00680310fe6))) (q (q (w 0xa342838ac70a99 0x2b242be812d0226 0x29c3f080a907e6 0x1fc423b80310fe6) (w 0x3434f809b0f86 0x28b2018c7ef008e 0x13fc08283c700ca 0x1ecc2bf8063022e)) (q (w 0x1c01887c308ee 0xdc41c940318fde 0x19668386b6808f 0x2a2a04dcc511015) (w 0x1c4e489510926 0x12d40118738814f 0x1df41ef80788047 0x16bc5b840798a5a))))) (q (q (q (q (w 0x2244058c5931a62 0x1f0a059c00705e2 0x15c205ac0b300f2 0x164c4b0805d097a) (w 0x1c08285af09ee 0x6ec31a805c8177 0x17600380bb16e2 0x14b403c80430ef9)) (q (w 0x10e05a805d09fe 0x288c6e88341154d 0x30e43d287c300f3 0x1ecc02187e10236) (w 0x1c058404380da 0x1df461d81ea8163 0x10c02a80b10a5a 0x38643b24043800e))) (q (q (w 0x1f8408d8888816b 0x1b43d980070086 0x2fe00388888087 0x2ce29580b300b9) (w 0x26a403c8ee30ebd 0x2dc461c81bb0f4a 0x10c05987e10236 0x1b43d940b3800e)) (q (w 0x172059c0b30183 0x2d202ec52b01fa 0x30e40dd87a51352 0x1743f0811b16e2) (w 0x1b43d980b30086 0x17607d8b708087 0x288c61c80ab0f4a 0x1fbc07183628157)))) (q (q (q (w 0x14cc1b140b380da 0x10c05980aa816b 0x1f8408d80aa8167 0x2dfc01740ab8166) (w 0xd8c3b2829d036e 0x1e9404e88511f5a 0x1fbc3f980131a56 0x10c003802700da)) (q (w 0x9e3e180bf00aa 0x46c3f785a908c1 0x10c05580270fc2 0x30a013c06d0f66) (w 0xcb43fb81710022 0xb740d681a91872 0x1c9c2898ac88023 0x2744ce80f51782))) (q (q (w 0x4c3b28c610f4a 0x1fdc3f78363135e 0x4408d81170fc2 0x9c02185ad00da) (w 0x1e92008c7c30156 0x44060402796b2 0x2ec29681308023 0x174c4748ea8805f)) (q (w 0x4403680c105ba 0x256a021c7f30466 0x1fe2055c2a50542 0x26405540b383c6) (w 0x37bc0f289011d52 0x2ee11987f102e6 0x1fdc340821112b5 0xeac13d874d04be)))))) (q (q (w 0xc9419080931c22 0x44408b82d105a6 0x6a452a88df0356 0x30405986c30176) (w 0x1fcc11980110b4e 0x1262021c7a50086 0x24e32d86570966 0x172059ce391349)) (w 0x2f0408b81ad0116 0x1fe430c89a10166 0x10c3f787f30fe2 0x2ec0110182)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(3,223),(6,16644571322),(8,15503728826),(9,14429200401),(10,58830852169805),(11,1925295),(13,1139534410514096151),(14,76473708689095835007508495),(15,8301872570873602572304),(17,170161123848030020773072641395138564120616),(18,8389402701),(19,106113409359918),(20,69519949787682791498457147),(21,9187491979584224264337),(22,123709487816849),(23,9298172441276224823319),(24,123158188736577),(25,4243233078741328805926),(28,79171817177153),(29,1925351),(30,8486470648441726771297),(31,1925166),(32,1139534413333717165),(33,1053948428160450619),(34,139102583791803),(35,9187316318855106994291),(36,123709622001750),(41,58830448975883),(42,14832820338),(43,4206335084793312657414),(44,1035933477075869760),(45,1058472369222705325),(46,76170960720860565962448923),(47,238),(48,4362526761),(49,35738087776278),(50,75264635318068610969821394),(51,262462935550019369172774223901),(52,534855082268629758326092873778),(53,1013428124397052057),(54,1581239),(55,70730646814484620961644594),(56,118207097659507),(57,450567),(58,1013428124397019250),(59,8302025743846790660240),(60,68009198584728503632453654),(61,35738087776285),(62,1013416029769113745),(63,14362787854),(64,1892398),(65,1035946124077326450),(66,116562393784435),(68,224854087753738),(70,1121499123834839191),(71,9150449851754151936050),(72,4362461201),(73,12470516961666646032402),(75,463903200903553035),(77,76170812597398444479758378),(79,9297699507784242438203),(80,36890458415883496521294012752573137040),(81,37480722275687667914407976),(82,35738087669789),(83,75264118746180302953930850),(84,126451488317462),(85,17833685210874410562568198),(86,106114751733806),(87,1121499123901980838),(88,8302025743847529070647),(89,224308761469000),(90,1121515618656763927),(91,792727004046802990),(92,102816485367922),(94,999901933895573618),(96,1581110),(99,75264192569185393602732089),(101,7084387429572978008089),(109,62679075708950),(111,7969808679346279465096),(114,34457595853724774448676870),(120,562985691509088281),(121,517972787932028935),(124,1117021365885124723),(131,1103510567002726515),(132,3800421137985172791318),(135,4243215061046969139272),(138,29319882620920668424167447),(145,102815948431406),(150,4612226513062016327739),(152,10200997911),(156,9187514500331140153544),(157,7084198311377467080751),(159,53328126001163),(161,819754100241612915),(165,116562393710707),(167,252556695005068243667419234344),(173,139104933027954),(179,118211795902578),(186,2139948428184489377798),(197,7932924208295196278922),(198,136345415245849),(199,262461424392744853085664690216),(200,1053945129088679983),(201,1035933479625678890),(203,9187491977934889467951),(205,292766415130648601),(206,134704335839346),(208,1139534415212970144),(228,8486322008206566834190),(229,391845606865551379),(230,106115020251312),(231,138548129792015),(246,12214525978),(250,842257801707143214),(253,102816619585650),(258,1121520016703504534),(259,1139531664957309008),(261,224853819105294),(266,134704738541683),(273,102816350888050),(278,32340684347767820887670790),(280,968391028141899890),(292,1017931725836279922),(297,1841998087325868042),(309,15436898419),(310,76171477274730076348792938),(311,14361747479),(312,9298280537014675341427),(316,14027382798),(318,70729023456002026031177754),(322,139103322153074),(324,1121499123834781831),(325,606658629444567784278776234124),(344,8191327264458281631859),(353,9298276030114096889970),(355,8634112156672665083962),(358,8634112159971199967296),(365,9335169522659897999475),(370,9335174024612942643314),(371,563008782662639633),(378,999917328803635315),(387,112434676557185976996888658),(391,9150621010532305518689),(401,292764215570391063),(427,8634112154473641828406),(431,842269348861263986),(433,12215058455),(436,12483526683),(444,9298280537015010918515),(445,139104932954226),(451,1116998273120780440),(452,76171477274730071583096892),(453,1013428123927191666),(469,1139547610090455154),(474,558512881361805409),(476,869290946692645017),(477,1139547610694828146),(478,14905446625006609326090),(480,14362787866),(483,14362787863),(496,1139534415615442966),(510,76473745564587181741637746),(512,102816619511922),(522,7416487435122425118868),(525,1139547061005746291),(526,9335169522659562455155),(529,9335169522659562496115),(530,1139547610493157490),(532,139104932823154),(542,1139547609419415666),(546,1017931175476478066),(550,1017931176080760946),(551,9150454343809243480161),(553,76171514150199426742018163),(557,139103321661585),(558,139103925870706),(574,6510190640),(575,623996741539576004203577925746),(576,70730646814484068185931814),(579,9187514500331140194418),(581,864770296446763022),(582,1139534411521564825),(584,7785363769252576936051),(587,69521425950566297642254451),(590,76171477238698530349047922),(592,124255217016946),(593,102816619257970),(594,69521425955103986492702835),(599,139104931954781),(609,842273197957398643),(612,9335174021863425343602),(614,1139547610090717298),(615,1139547610493419634),(618,1103481976277581939),(626,76170960360533007784484912),(627,1121517267923894353),(629,1053947875585507377),(630,8486502191785355919569),(631,102816619380850),(634,100061397057586),(655,100616656707630),(657,134704335569011),(658,1135036313881764015),(659,12953264273),(660,842273197487636595),(663,1013431976445845649),(664,532527),(675,9335065914029274144883),(678,1837521980522823709),(682,102816485163122),(684,4575211411229903487004),(690,950359589014364275),(695,6510280721),(707,8302034748294850281587),(708,70124486732194071538966663),(720,1499200),(722,1035891143462445098),(725,70730646787462470421659686),(727,1013416029835419671),(728,100065222246415),(732,1139547610358931637),(734,579425458483194323611368767535),(735,579425458704555252495883436079),(738,1135012671697158205),(739,6912925713),(740,120897157294488381219569714),(742,9335169528160744644760),(744,56628540203025),(755,136349106503695),(760,9187451394952520015931),(764,69520318645993723625136175),(769,1837521980254421017),(773,136354005418040),(787,7932937721842857205875),(791,864793386929291311),(802,544988887131889720),(807,37783175091511413495488558),(809,32038784983802034270830602),(814,139104932782194),(827,1135035763991093344),(864,1121523865061097589),(866,1116992773347090480),(887,222652312666118),(888,224851335921670),(889,824194469963718682),(894,220455571390504),(898,3186987),(903,544998784011919398),(905,213310893555784),(912,79173226340411),(915,224306009833544),(935,2515315931222764106895402796941352),(950,35738087776304),(984,117659959230487),(1013,12215058479),(1054,463901001410535466),(1060,4362534959),(1063,999917328266371207),(1067,1139544861915750605),(1074,999917328803635350),(1080,3691192334),(1083,68723839295544),(1102,106114617548960),(1112,15973753047),(1115,842269349062525062),(1129,116560246309013),(1140,126456051392551),(1141,102816753819802),(1147,9150639008432972570679),(1152,463901001343385614),(1154,463924642386993199),(1155,1071985919098314891),(1157,66524816007216),(1158,139104059564125),(1170,35737282330638),(1172,15033565265),(1178,66528238952504),(1180,8597218688323166732438),(1184,136904298930380),(1196,106115221422129),(1202,106115220496426),(1219,1013431976446304413),(1220,68726658187338),(1226,213009),(1230,385050),(1232,59380540907593),(1234,794716),(1236,180241),(1238,5838921754),(1239,8120967241),(1242,68725987016733),(1246,66527366496326),(1250,1013431975439179921),(1251,5838921742),(1253,544992185666691097),(1254,999917878962176135),(1257,9187577553475373555912),(1258,1121520017039089872),(1263,1067476821644869837),(1268,1116998272919207993),(1275,47832514355250),(1279,8633859946850014077069),(1281,16040943662),(1295,4362461226),(1297,1179670),(1300,8301872591221211742263),(1304,999917878961111057),(1305,35737819275289),(1331,544999332492271641),(1335,95667175825468),(1340,3691200537),(1341,68727262240860),(1354,106114751537198),(1362,6899911046515867697290),(1380,794712),(1383,58830449516621),(1384,9298023770806375309376),(1385,563016481593188444),(1394,68723839295536),(1400,134704335314994),(1422,1121523865061171353),(1428,35738154893359),(1443,68726658236513),(1452,106114617417873),(1455,1139547610359202005),(1457,1121530462131069129),(1463,1121530460587360364),(1464,12483526678),(1471,106114214731921),(1484,139104597393585),(1489,6980116528),(1496,102816082509963),(1497,1013428126947156118),(1502,6510313489),(1504,224854087524358),(1523,12550750355),(1531,4362461198),(1539,106114214764697),(1542,517946396499173414),(1543,1121523864994062489),(1548,563016481593163832),(1549,136902151151792),(1552,213858702778378),(1562,5838921775),(1564,385046),(1567,463901001410535438),(1570,4362567727),(1571,1171482),(1577,164378196393990),(1578,17531121683048928624328710),(1579,55919534564749182701256838),(1592,121510397894802),(1594,139104597393580),(1595,139104597393579),(1596,130307833036971),(1602,968374537145409671),(1606,139104932937909),(1608,1058470169796796554),(1616,517973337956999210),(1618,138553498763357),(1621,1013416030574543001),(1623,517946396431958042),(1633,126453501706266),(1636,35737282363430),(1640,486447590205251631),(1650,517972787932479526),(1656,136902150955161),(1663,106114885968032),(1667,8597218688323234226386),(1676,65289927187896921448718471),(1680,136904298733721),(1691,136902151151776),(1711,1135043460975263849),(1718,1117021365884239977),(1736,842273747646120104),(1740,224852074258438),(1759,968375087236792467),(1766,1013416030842986649),(1774,102816082665619),(1778,10469466139),(1783,3948067134974747607087),(1788,151044402599570505968350543878),(1793,35738154885145),(1797,118207768879242),(1805,123708011569297),(1819,68726658179120),(1837,9150449853405433594033),(1842,563013182521401386),(1845,1013431972486389905),(1860,68723436568605),(1867,1013431976714248337),(1873,68723839295535),(1877,2176950012070290743302),(1879,481918149437308975),(1882,950361788171845811),(1889,123314344774359895815847946),(1893,12416589889),(1905,9187491980680044454033),(1906,101167352037399),(1919,463924643527843887),(1931,563008783803351057),(1947,131407344877615),(1953,100609676410927),(1963,5369282607),(1965,66524816007215),(1971,8389402653),(1974,35737819275281),(1984,10470252679),(1999,8120967255),(2005,4243233079294842822703),(2008,97313691721775),(2013,139104597393589),(2018,99517682008208),(2019,106114953125934),(2060,563008782662492177),(2067,16912711777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x17fa045c6f10165 0x2684045804f009a 0x2ce3fc81ab0c32 0x45c08887ef0fe6) (w 0x30402e87f10352 0x1674214405d8022 0x24d42ac87f7159e 0x19bc30b83411342)) (q (w 0x12d436c86db040e 0x12145de856f0a92 0x1fc41b48b590eca 0x2ee361801102de) (w 0x8dc00087330125 0x26b416e8caf0b3a 0x2fe0d481170222 0x54378854d0ab1))) (q (q (w 0x2544d785db0a26 0x10a43fb8ac9134a 0x45c3f880bf00aa 0x6a40d587e10222) (w 0x17436180bb135a 0x1fbc3f980110182 0x5e00b80158086 0xd040de8959187d)) (q (w 0x30343b281a506c6 0x1fc447485d1065a 0xb7400887a500da 0x1763d2899d0087) (w 0x2ac41e40bb802e 0x176460740ab872a 0x168c1a385b50fee 0xa943a183271d56)))) (q (q (q (w 0x30fc5e083950456 0x45c1e383631202 0x4447487f1034a 0x26405540bf80da) (w 0x23a405f81ad065a 0x4403681730fe2 0x542fb80bb133a 0x1f0c06080170f4a)) (q (w 0xb7c16a822c802b 0x5e0d6832d0132 0x14412d86ef0779 0x45c0d28901187e) (w 0x2664ce80518222 0x25604a813f0355 0x32aa04cc0990f49 0x4402dc3b900b6))) (q (q (w 0x1b43d681310b5e 0x1f1c2fb8099002a 0x26603687ad0022 0x26a43d28e1b0ebd) (w 0x26600a80991872 0x1fdc3be818d1395 0x16c09840ab8fe2 0x26400a805d0b5e)) (q (w 0x16e03687b30022 0x1f8402a852d0161 0x17600a811b0262 0x16e036805b0f66) (w 0x6a43d980790085 0x26402d801500da 0xb406d87e08087 0x6a451183690fe2))))) (q (q (q (q (w 0x16c02180150022 0x4c408d80488087 0x3b8c05587e08093 0x1ecc0dd802d1cd6) (w 0x1c008801500da 0x46c03587e08023 0x6ec03687b30262 0x460088a23002a)) (q (w 0x540d4807d0261 0x1b43d9801106d2 0xee444e8caa80b7 0x6a402e813104fa) (w 0xda4021801500da 0x1b43d9805b0022 0x542d781a88087 0xda403680430f66))) (q (q (w 0x3e7c3fb40118022 0x10e0038064802b 0x15c08e810909bd 0xfcc77f80970396) (w 0x15f202bc5f703ca 0x3ad4266405b895e 0x1c27d405d8756 0x1ae003859080cb)) (q (w 0x219203cc0070b25 0x1c27b407d800e 0x2660038986812f 0xac2055c0071399) (w 0x1c17a40b1800e 0x2fe00389de8177 0x3a5a060c0071a0d 0x1c73540c3800e)))) (q (q (q (w 0x326003830e818b 0x2712066c007092d 0x1c42740cf800e 0x366003893881a3) (w 0x3b8a06dc0070949 0x1c27640dd800e 0x38e003847e81c3 0x282073c0071461)) (q (w 0x1c29740a1800e 0x3ae003858681d3 0x1e92003c0070179 0x7dc3d240bd849a) (w 0x3d60f787a481db 0x1e9207bc24b0f49 0xa3c3d240fb857e 0x3fe14387a481fb))) (q (q (w 0x1e92080cbb10f49 0x32443d2410998ae 0x46664287a48227 0x3f1208fcddd0f49) (w 0xd7c3d2412184e6 0x49e13989fe824b 0x1e92095c18b0f49 0x14943d2412f954a)) (q (w 0x4d62a387a48267 0x29ba09bc8b70f49 0x11c3d2413d84e6 0x4fe31387a4808f) (w 0x302006c0110019 0x50635f86bb15e2 0xcb40e5811d1bf1 0x134329411d83ca)))))) (q (q (q (q (q (w 0x5163e38c3f107a 0xb741d7811d0e9d 0x1844248309028a 0x10a208ec2a9188a) (w 0x51e424834107fa 0x4541a081410fc1 0x2694193832d09fe 0x11dc16e81e51592)) (q (w 0x443df87d70faa 0x19340518648822b 0x1b0c18f80c70bb2 0x1f82051c3090552) (w 0x18442480a3023a 0x454361869f188a 0x1efc02b87d68147 0x18a41bd40578022))) (q (q (w 0x19743f08057028e 0x3401f85f70146 0x8f406a8c5280af 0xcac026800f04ba) (w 0x30fc41e8c0d064e 0x7743a740a383ca 0xb741d78c0d075a 0xaa459480a30f8e)) (q (w 0x31e23d80e68147 0x1efc0658091003d 0x6c3b0401f8022 0x1f5c0f285d1065a) (w 0x32e29581408037 0x212408e83410fc2 0x34361869f0bee 0x4400f82dd0036)))) (q (q (q (w 0x6e01f80570d86 0x311403083430289 0x443df862f0552 0x176442485f8803f) (w 0x250421e84cf0682 0x56c1dd88570b36 0x4402b803f0036 0x1764360401b801a)) (q (w 0xfb424985b70cb2 0xcb40828065012e 0x4401887be80af 0x152c0448ec280c3) (w 0x1f7c01289a5012a 0x17dc00887d70faa 0x4401880610036 0x1f84299805680c3))) (q (q (w 0x4743c481e500af 0x3a8c51983411016 0x39e16e869f1092 0x14ac01680c70ec1) (w 0x4560dc80dc818f 0x1e3c06387e100b2 0x1efc16e80611d12 0x34008801b0fbe)) (q (w 0xadc0df875e818f 0x171470183d10eee 0x1fe20a0c0111452 0x6c2fb87c30c9e) (w 0x3743af40c7818e 0x124074878e81bb 0x30e40f28e890916 0x443eb87df013a))))) (q (q (q (q (w 0xb74030801b01ce 0x17dc00680c7003e 0x63c1908062803f 0x21dc572820d0686) (w 0x4401840c78766 0x1f8402a807881d3 0x372024c11b0092 0x5040248b711352)) (q (w 0x7c00d80110f7e 0x1f4a06ec00d00c2 0x31c3fc41418022 0x37400d85f70282) (w 0x1f4c2e2813c818f 0x4c402481bf036a 0x31c024c0111872 0x6e00f801b00c2))) (q (q (w 0x7e3c4834b0335 0x53a00dc03b0035 0x30341d783ad0412 0x18616e83cf07a6) (w 0x502044c0950111 0x2012018c0110062 0x31e3fe880f076a 0x4c2014c0291011)) (q (w 0x18c3cc84eb018a 0x9ba06ec07b0eda 0xa41a080630196 0xb7418f859d00c2) (w 0x10e29580428053 0x10c3f0811b00c5 0x195c249866f001a 0xb7406e80290cb6)))) (q (q (q (w 0x6c01887c30fa6 0xb7c2e440298022 0x974079822d0dfa 0x31141a189251992) (w 0x18bc0f285db0bbe 0xb1c2de87c90f7e 0x6c18f80110f8e 0x190466840438052)) (q (w 0x1f6416685bf1bde 0x15a030c31f0fae 0x1e0c08e81e50682 0x18416e88050146) (w 0x4400d80290086 0x3d6c519880f0d3e 0x6c014804300c2 0xf2c60640578022))) (q (q (w 0xb7475781e51bde 0x8cc4748cc880c7 0x44021806100ae 0x1b0c014801b063e) (w 0x4403087be8087 0x249202bc0290036 0x794482898908c6 0x1f1c16387c90f9e)) (q (w 0x10c02b80290036 0x44073826c80c3 0x15c014801b063e 0x26a051c0610086) (w 0x28c16e823300c6 0xa402b804300c2 0x13fc1f680648053 0x14c404080288087))))))) (q (q (q (q (q (q (w 0x323402e40298282 0x15e014801b063e 0x3402b80810b4d 0x11dc02d405d8036) (w 0x1f5202dc029001a 0x10941a0805b1092 0xa4008805f0b76 0x6c00680570b4e)) (q (w 0x1044393405b80ba 0x2d1c01280890a96 0x1f643e18ac9134a 0x6c02d87d50fbe) (w 0x1fe202dc0e90022 0x31403b85490be2 0x1e62030c53f036a 0x1ec030879f025a))) (q (q (w 0x16c3e18029063e 0x174006869f0282 0x4b43c140618036 0x1a7c030801f01e2) (w 0x1f0c0a0805d001a 0x65a00fc01b0052 0x15c2d382e50a56 0x6c02d8029063e)) (q (w 0xa4024800d003e 0x1ba00dc05b003e 0x2b9200fc7dd15a2 0x19a014c81109d6) (w 0xf3c12d82b30606 0xec405283d10732 0x31c4214404982de 0x6e00d87b280af)))) (q (q (q (w 0x33942b180490f31 0xfc4ea84810b56 0x9c41f6841303b6 0x194248849f01b6) (w 0x4410280d9019a 0x6c09f852b008e 0x9c2023c031001a 0xb404c80eb0182)) (q (w 0x126018852b16e2 0x52c07083e113a9 0x414094804916be 0x34295801b008e) (w 0x1dca023c7f10062 0x1bcc2e283b108b6 0x4545b88de5021a 0x504024c0310022))) (q (q (w 0x3402387e10036 0x16c2e3876480b7 0x1fc402387e10f86 0x121c02a802a808f) (w 0x1d7c17387c88057 0x139c3fc81410e42 0xfc02a802b0852 0x6a02dc0470062)) (q (w 0xa14264401b8092 0x50400d87c28093 0x6e006805b0fc2 0x6c3e1809f0051) (w 0x4402d81410092 0x3401f85a70d3e 0x502006c0470062 0x20400680118a62))))) (q (q (q (q (w 0x461c7800d8022 0xb6c1ec80ff00bd 0x31d200dc00d0246 0xe8c5f3802989aa) (w 0xc6006801b0a52 0x2694231820b0a99 0x20247328816808f 0x35b447b8c188093)) (q (w 0x16e3dc880f1022 0x18044de80470f79 0x11e4d7859d1cca 0x11c02ecf671015) (w 0x1fec33b8ca0808f 0x34c0298c5480c3 0x2dc04381ab035a 0x76c00c829d04b6))) (q (q (w 0x176c38789bd1746 0x11c02e80110b3a 0x14e1d3800c8033 0x3202ec0610ff9) (w 0xbbc006406185d2 0x19e05c800c80c7 0x3203bc2470019 0xe7c006407b817a)) (q (w 0x2661d1800c8113 0x3204dc3a90019 0x4411c409f874a 0x2960fd800c8147) (w 0x3205cc1230019 0x88c00640bd81ee 0x316179800c8183 0x32065cbe70019)))) (q (q (q (w 0x4462a40d38202 0x376089800c81b3 0x32073c8eb0019 0x100400640e99b22) (w 0x3ce08f800c81e3 0x3207bc01102e9 0x128c0064101893a 0x44e092800c821b)) (q (w 0x3208ac12f0019 0x644006411d8986 0x48e277800c823f 0x32057c0af0019) (w 0x14a4006408d811a 0x106020800c824b 0x32094c2490019 0x4cc006412d8aaa))) (q (q (w 0x4ce226800c825f 0x32022c0450019 0x4dc0064135826a 0x4f60fa800c826f) (w 0x39209fc2890019 0x1c00640e58022 0x360088050800f 0x35406b83570cb5)) (q (w 0x13406c40118222 0x35621180b680a3 0x35414e83d3003d 0x2ba00fcc47016e) (w 0x2ba06ac3710a3e 0x18c20e40af88a6 0x37404f80b9026e 0xa206bc0d304d6)))))) (q (q (q (q (q (w 0x27c05c80d7000a 0x35e069826b01ba 0x3c5c405414180a6 0x15620a2c4e50eca) (w 0x169428984430c32 0x12456489a5135e 0x5260d9844e828f 0x11e0248047028d)) (q (w 0x4bc02e80498fe6 0x11c02d405d84d6 0x504114805c808f 0x2ac3f0405b80a6) (w 0x67456484ff0a12 0x1ec09e809f18ee 0x14c3f787f700b6 0xf740a4902680bb))) (q (q (w 0x22a0a0c12d1f8e 0xca408887f9012a 0x1fdc4d7800b069a 0x1f4c04f82d10f66) (w 0x1f8409481370282 0x1ec2d3805b002a 0x2e3f7805300ba 0x1ec114801b0091)) (q (w 0x1aa4486857c802b 0xd3430b86410c86 0x1ecc3fb801b9216 0x1b0c06385a50fa6) (w 0x8a403d8015008e 0x280c48380dc802b 0xa7454a81448093 0x643c9814907ba)))) (q (q (q (w 0x543f980310fee 0x66005826b0092 0x49406580290131 0x2c1358049002a) (w 0x96c12e83d0802b 0x45c026801101b2 0x11c3e981a90356 0x12400c80150f66)) (q (w 0x56005816904d6 0x7640bd8c0706c5 0x5a40d480b9017a 0x2b2427f80968033) (w 0x41400c8099033a 0x117400581690352 0x1b6401f85a70252 0x5600a804500aa))) (q (q (w 0x144c610842b0e25 0xd342ff8645009e 0x14200cc9af0036 0x242c0888019055e) (w 0x6a40d587b3001e 0x1fdc36180c70fa6 0x2c0b4803f002a 0x45c08880b2802b)) (q (w 0x1ecc3f887f30352 0x2c0b4803f002a 0x34c06e400b8fde 0x36642ac40158092) (w 0x2b3c05384070e4e 0x26942ce84ff096a 0x1fc43f98ac900e6 0x6601f86c30f66))))) (q (q (q (q (w 0x1ccc25a8499060d 0x2b244d2859d0e92 0x1fcc04a8c210002 0x3c00887b30fe2) (w 0x134400c81a90356 0x601f86c30d3e 0x141c280810f0fe1 0x4007c7e11592)) (q (w 0x30432e80568003 0x169c00083ab099a 0x212000c00b007e 0x28a00cc09716be) (w 0x268412d87130e0a 0x399430c8e370a96 0x1fcc01289a5012a 0x4bc00dc7f90fe2))) (q (q (w 0x9c3e9402984d6 0x1e4c4d085df0046 0x9430c8b470eca 0x2b240098f67134a) (w 0x1a7c3f887f30ff2 0x46c054401389a2 0x1ecc00980238fc2 0x2c0008029007e)) (q (w 0x9ac00a40018fde 0x13fc16880688017 0x16742ed803d0232 0x1fdc3f880f91592) (w 0xfc00087f30192 0x43400440138fde 0x29409981190106 0x401f85a70026)))) (q (q (q (w 0x6a408280188027 0x2e409f8136802b 0x6a40b4809a804b 0x2e62013c105011a) (w 0x14c05b8019042a 0xc0768071022a 0xfc0128027019a 0xc07981d88007)) (q (w 0x6c00780d50b72 0x1fbc0008013007e 0x20c01280f08007 0xc01f85a70266) (w 0x1fca000c0010026 0x1fc43fc80039cca 0x35c009c229001f 0x7340a140198016))) (q (q (w 0x4e00580128037 0x2aa00cc01900a5 0xd04337819d0c16 0x27c1ec85cd027a) (w 0x2b46e6807b008a 0x405c812d03b2 0x1ecc2d78328804f 0xb4467f83d90682)) (q (w 0x76405680270586 0x2e400c8001025a 0x712013c07b0b4e 0x68414583870b12) (w 0x114422c852d0bde 0x1b6c63c80bf07ca 0xa6002805518ee 0x179c4fb834d00b1)))))))) (q (q (q (q (q (q (w 0xc63f0807f0b62 0xc422d89e909e9 0xa43f0844505a2 0x9c09e80f5000a) (w 0x764000807b0b4e 0xa605c8019025a 0x22c401882d1013d 0x401480ff01f6)) (q (w 0x6409681d9004e 0x1cc07240298172 0x9e4035403d8236 0x414098852d1766) (w 0x176c01c4047835a 0xca40d287d31986 0x179c113846d0682 0x30c01b85ef00d6))) (q (q (w 0xca201bc0d10a5a 0x11c01b89e90262 0xb443d980f50002 0x4f402a8113013e) (w 0x17ba01bc019004e 0xd044f48227019e 0xc44fb81d9006a 0x76c22282d100ce)) (q (w 0x1ec2d380b9007a 0xdc3d987e1000a 0x9c00c8001027a 0x58c0da88d2800b) (w 0xc62968e0b1a32 0xb4401886c5011d 0x44c04f821d0436 0xa7405e80e302ce)))) (q (q (q (w 0x143d9813d0046 0x6400080270052 0x16029807b0b4e 0x73c3b58e650ed1) (w 0x8e07785228033 0xc7401181d50141 0x31d416d841d08b6 0x101403240238a5a)) (q (w 0x14b401680cf1f02 0x8c4ca8019004f 0x4140f687e10356 0x5a40d487b30262) (w 0x4114807b0172 0x3ac04b4019800a 0x4c429680270196 0x1ecc0d487e1020a))) (q (q (w 0x140b4800103da 0x37c16140198032 0x2ecc0da8021091a 0x6a408281310a5a) (w 0x4a40bd81370f66 0xf0404480bd02d2 0x5a42d380190002 0x1df2010c03f000a)) (q (w 0x13fc29687b314ce 0x1b64337819d012e 0x6ac02a801d0132 0x760b481a9020a) (w 0x422011c1b500f1 0x40c20284151cb6 0x26403380231f02 0x4c42968bb30462))))) (q (q (q (q (w 0x21c00e87b3005e 0x40d481ab020a 0x154010800502d2 0x6401f85a70252) (w 0x1600281690782 0x6a40d581310b61 0x38200cc3c10056 0x31d200ec0bb01b6)) (q (w 0x4d4005809f020e 0x12fc4e940218002 0x14ac05d80e1003a 0xde420b80b0803b) (w 0x7409c89d507ce 0x8a4029401d8a56 0x2c010800f0047 0x5a429580148017))) (q (q (w 0x5a400280010782 0x741e040158016 0x40058169002a 0x2d8c4e9400b800a) (w 0x540ce809e802b 0x5602a89d501c2 0x1fc1e081a50151 0x1400580150fc2)) (q (w 0x1ec405440158002 0x76295853f0fc2 0x1f40da8f810809 0x41403c89d500ca) (w 0xf0400c81a900aa 0x2c00e801502d2 0x292002c001000a 0x1404f8061083a)))) (q (q (q (w 0x48c00980b9007e 0x18642d2400b800a 0x2e0058052802b 0x76400385b9001d) (w 0xfc11480b9004a 0x14c003c00501aa 0x36fc004400b8016 0x2f416d80f90232)) (q (w 0x2e401f80050112 0x3f4095400f8016 0x14007813300be 0x22405e803f0b4e) (w 0x4e009800f8016 0x4c08084a10011 0xfc2d38005001e 0x264004c00b017a))) (q (q (w 0x4e77281a8801f 0x1b4076801f0682 0x4c76580b68033 0x3e2009c1ab010e) (w 0x6a40828019019a 0x314030800902d2 0xfc00782d10016 0x2400280f1000a)) (q (w 0x264003c0070013 0xcbc00987d2801f 0x2940748041015e 0x5a40368007001e) (w 0x2406a80010016 0x722000c081000a 0x2dfc3f54005813a 0x403b81d9000a)))))) (q (q (q (q (q (w 0x402f8f370452 0x201400a880a800b 0x16002811c800f 0x202c4088d5f1f55) (w 0x19bc5b740098f7a 0x1fcc652861914f6 0x1072005c37f1a42 0x2007c41b04d2)) (q (w 0x1611480050326 0x2740d6800d0355 0x160028052801b 0x4e3eb85f70019) (w 0x24a00ac5310f5d 0x8b437882d50e6a 0x5c00881170236 0x79473285df046a))) (q (q (w 0x1f7c3ec85bf059a 0x19cc03740198fae 0x4408b822d05aa 0x7942f18033002e) (w 0x1f743d787d90b7e 0x27400040118fae 0x39c1148964802f 0x4002801d80a6)) (q (w 0x8a450f8012803f 0x4e00f800100a6 0x14009801d0029 0xc5c7dd40138002) (w 0x1e1a00ac1d7023e 0x4843f981bd0e1e 0xf6c196801b0216 0x26c16880630626)))) (q (q (q (w 0x5400480030452 0x8c003400383ca 0x306a001c0150006 0x94c30140079f62) (w 0x11f4438804b02d6 0x1fec3cb8a79136a 0x6dc003880b0f02 0xa7409081bd0386)) (q (w 0x540018d371836 0x323429880108007 0x1c2988018800f 0x400987b30006) (w 0x26740004003800a 0x25a001c00302d2 0x27c0078565016a 0x1f840b4801500a6))) (q (q (w 0x6b4082811b0356 0xc8c13f40058002 0x1ecc00b8004800f 0x2002c0030076) (w 0xec00140099872 0x1942e0805e801f 0x2fdc29987df163a 0xaa400340118f12)) (q (w 0x1df4678800a800f 0x1f8400880070fa6 0x6b4082810b138e 0x40018005001e) (w 0x14a001c001013a 0x1e4c0d8819f024e 0xe245698549030e 0x1f743ec87790276))))) (q (q (q (q (w 0x25407b400782d2 0xbc3f7400b9ece 0x6b408b81110016 0x14c43fc80070356) (w 0x271c3f081ad0216 0xc04e80010356 0xe0078001000a 0x1eca002c0910eb9)) (q (w 0x41402140038006 0x11dc61c8ac91eae 0x2e1548f42800f 0x400585a10005) (w 0x14c400040038006 0x6ac0b481228017 0x3e000809d0006 0x1ebc004c10b0011))) (q (q (w 0x2e007800b0ef2 0x1b43be80090f65 0x40643b240098016 0x30d4000400b8ff2) (w 0x1c00040118fc2 0x1c29887d4800f 0x443d940078002 0x1e00780070027)) (q (w 0x1d92006c00d0fe1 0x1400087d31eda 0xe2c00440058fa6 0x40028003000e) (w 0x1600787b30022 0x185c32582ab0ec9 0x449480550db6 0x11400180090a4e)))) (q (q (w 0x149c0024007800a 0x17dc006400f8012 0x1b4000803b0f66 0x24a4005400d800a) (w 0x400687f3000e 0x1d40094001801e 0x4004806d0382 0x3000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h45 h55 h59 h61 h64 h79 h94 h95 h109 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u56 := (R (R (R Z4129 u45 45) u109 109) u120 120)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4139,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z965 u81 81),(R (R Z1793 u97 97) u103 103),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨(R Z294 u66 66),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u56 Z2028 56),(R Z2990 u50 50)⟩,⟨(R Z509 u66 66),Z1288,Z2224,Z3495⟩,⟨(R (R Z670 u79 79) u109 109),Z1440,Z2462,Z3934⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1010 82),(R u98 Z1839 98),(R u56 Z2767 56)⟩,⟨Z332,(R u56 Z1186 56),Z2100,Z3085⟩,⟨Z542,Z1344,Z2247,Z3633⟩,⟨(R Z722 u94 94),(R (R Z1494 u94 94) u95 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4017⟩⟩,⟨⟨Z187,Z1052,(R u34 Z1917 34),(R u56 Z2872 56)⟩,⟨Z398,Z1216,(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨(R (R Z588 u16 16) u140 140),Z1394,Z2269,Z3773⟩,⟨Z822,Z1516,Z2626,Z4054⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1089 18),(R u39 Z1965 39),Z2948⟩,⟨(R u65 Z437 65),Z1254,Z2197,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z614,Z1418,Z2370,Z3903⟩,⟨Z926,(R u34 Z1719 34),Z2655,(R (R Z4114 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4156,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z971 18),(R u34 Z1800 34),Z2736⟩,⟨(R u15 Z302 15),Z1161,Z2055,Z2995⟩,⟨(R u15 Z517 15),(R u18 Z1299 18),Z2229,Z3506⟩,⟨Z698,Z1444,Z2468,Z3939⟩⟩,⟨⟨(R u65 Z128 65),Z1023,Z1852,Z2787⟩,⟨(R (R Z352 u79 79) u103 103),(R u56 Z1191 56),(R (R Z2115 u97 97) u109 109),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z554,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2254,Z3651⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R Z1498 u94 94) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4028⟩⟩,⟨⟨(R u1 Z199 1),Z1059,(R u98 Z1936 98),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184)⟩,⟨Z403,(R Z1231 u120 120),(R u98 Z2160 98),Z3196⟩,⟨Z595,Z1399,Z2329,Z3842⟩,⟨(R Z826 u79 79),Z1606,Z2633,Z4060⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1109 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z446 65),Z1262,Z2203,Z3321⟩,⟨Z618,Z1425,(R Z2376 u109 109),Z3912⟩,⟨(R Z940 u17 17),(R u98 Z1739 98),Z2681,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),(R u34 Z1813 34),(R Z2750 u125 125)⟩,⟨(R u39 Z310 39),Z1171,(R (R Z2062 u103 103) u120 120),Z3004⟩,⟨(R u15 Z524 15),(R Z1311 u154 154),Z2233,Z3524⟩,⟨Z704,Z1453,(R Z2482 u128 128),Z3950⟩⟩,⟨⟨Z141,Z1037,Z1888,(R (R Z2800 u114 114) u120 120)⟩,⟨(R (R Z378 u16 16) u136 136),Z1199,(R u34 Z2122 34),Z3112⟩,⟨(R Z561 u79 79),Z1370,Z2258,Z3697⟩,⟨Z814,Z1503,Z2604,Z4039⟩⟩,⟨⟨(R u1 Z211 1),Z1069,(R u98 Z1943 98),Z2922⟩,⟨(R u1 Z411 1),Z1235,Z2170,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z605,Z1404,Z2344,Z3854⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R Z2642 u123 123),Z4068⟩⟩,⟨⟨Z275,(R Z1126 u94 94),(R u56 (R u39 Z2014 39) 56),Z2966⟩,⟨(R u65 Z452 65),Z1268,Z2214,Z3327⟩,⟨(R u15 Z630 15),Z1429,(R Z2380 u109 109),Z3917⟩,⟨Z950,(R u39 Z1752 39),(R (R Z2695 u114 114) u120 120),(R (R Z4127 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1000 82),(R u98 Z1829 98),(R u56 Z2755 56)⟩,⟨(R u15 Z317 15),(R Z1180 u95 95),(R (R Z2086 u33 33) u45 45),(R Z3015 u114 114)⟩,⟨(R u15 Z530 15),(R u82 Z1328 82),Z2240,Z3582⟩,⟨(R Z718 u94 94),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2487 u128 128),Z3956⟩⟩,⟨⟨Z176,(R Z1044 u17 17),(R u34 Z1906 34),(R u127 Z2843 127)⟩,⟨Z386,Z1210,(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z573,(R (R Z1389 u95 95) u123 123),Z2265,Z3726⟩,⟨Z818,Z1510,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4045⟩⟩,⟨⟨(R u65 Z225 65),Z1076,(R u98 Z1950 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z423 1),Z1242,(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z610,Z1411,(R Z2354 u45 45),Z3896⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2647,Z4074⟩⟩,⟨⟨Z287,(R (R Z1150 u31 31) u151 151),(R u39 Z2020 39),Z2977⟩,⟨Z488,Z1280,(R Z2220 u123 123),Z3488⟩,⟨Z652,Z1436,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3925⟩,⟨Z961,Z1780,Z2710,(R (R Z4132 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4140,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z966 u81 81),(R (R Z1794 u97 97) u103 103),Z2727⟩,⟨(R Z296 u66 66),Z1156,(R u56 Z2030 56),(R Z2991 u50 50)⟩,⟨(R Z510 u66 66),(R u18 Z1290 18),Z2226,Z3496⟩,⟨Z671,Z1441,Z2463,Z3935⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1011 82),(R u98 Z1840 98),(R u56 Z2768 56)⟩,⟨(R (R Z348 u79 79) u103 103),Z1187,Z2106,Z3087⟩,⟨Z546,Z1349,Z2250,Z3635⟩,⟨(R Z723 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4019⟩⟩,⟨⟨(R Z190 u66 66),Z1053,(R u34 Z1922 34),(R u56 Z2875 56)⟩,⟨Z400,Z1222,(R u98 Z2154 98),Z3177⟩,⟨(R (R Z590 u16 16) u140 140),Z1395,Z2271,Z3774⟩,⟨Z823,Z1519,Z2627,(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1094 18),(R u39 Z1971 39),Z2958⟩,⟨(R u65 Z440 65),(R Z1256 u17 17),Z2198,Z3317⟩,⟨Z615,Z1421,Z2371,Z3907⟩,⟨Z934,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2656,Z4115⟩⟩⟩,⟨⟨⟨⟨Z88,Z4157,Z88,Z88⟩,(R u18 Z972 18),(R u34 Z1801 34),Z2739⟩,⟨(R u15 Z305 15),Z1162,(R (R Z2058 u103 103) u120 120),Z2997⟩,⟨(R u15 Z518 15),(R u18 Z1303 18),Z2230,Z3517⟩,⟨Z699,Z1445,Z2470,Z3944⟩⟩,⟨⟨(R u65 Z129 65),Z1025,(R u39 Z1855 39),Z2788⟩,⟨Z353,(R u56 Z1192 56),(R (R Z2116 u97 97) u109 109),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z558,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2255,Z3661⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4032⟩⟩,⟨⟨(R u1 Z205 1),Z1063,(R u98 Z1937 98),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184)⟩,⟨Z404,(R Z1232 u120 120),(R u98 Z2161 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z597,Z1400,Z2341,Z3847⟩,⟨(R Z827 u79 79),Z1617,Z2636,Z4062⟩⟩,⟨⟨Z244,(R u82 Z1114 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R Z2962 u123 123)⟩,⟨(R u65 Z447 65),Z1264,Z2205,Z3323⟩,⟨(R u15 Z619 15),Z1426,(R Z2377 u109 109),Z3913⟩,⟨(R Z941 u17 17),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4165,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R u98 Z1826 98),(R Z2751 u125 125)⟩,⟨(R u15 Z314 15),(R Z1176 u95 95),Z2064,Z3007⟩,⟨(R u15 Z525 15),(R u82 Z1316 82),Z2235,Z3559⟩,⟨Z706,Z1455,(R Z2484 u128 128),(R (R Z3951 u45 45) u109 109)⟩⟩,⟨⟨Z172,Z1038,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z2801 u114 114) u120 120)⟩,⟨Z381,(R u56 Z1200 56),(R u34 Z2125 34),Z3113⟩,⟨(R Z563 u79 79),Z1375,Z2259,Z3703⟩,⟨Z815,Z1504,(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1070 u81 81),(R u98 Z1944 98),Z2932⟩,⟨(R u1 Z417 1),Z1236,Z2172,Z3220⟩,⟨Z606,Z1406,Z2345,Z3866⟩,⟨(R u82 Z906 82),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R Z2644 u123 123),(R (R Z4069 u45 45) u109 109)⟩⟩,⟨⟨Z276,Z1129,(R u39 Z2016 39),Z2969⟩,⟨Z469,Z1273,(R Z2217 u123 123),Z3328⟩,⟨(R u15 Z632 15),Z1430,(R u127 Z2414 127),Z3918⟩,⟨Z951,(R u39 Z1763 39),(R (R Z2696 u114 114) u120 120),(R (R Z4128 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1007 82),(R u98 Z1836 98),(R u56 Z2756 56)⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1181 u95 95),(R (R Z2089 u33 33) u45 45),(R Z3016 u114 114)⟩,⟨(R u15 Z531 15),(R u82 Z1329 82),Z2241,Z3602⟩,⟨Z719,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2488,Z3958⟩⟩,⟨⟨Z184,(R Z1046 u17 17),(R u34 Z1910 34),(R u127 Z2847 127)⟩,⟨Z388,Z1211,(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z574,(R (R Z1390 u95 95) u123 123),Z2266,Z3745⟩,⟨Z819,Z1512,Z2621,Z4048⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1077 18),Z1955,(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z424 1),Z1247,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z611,Z1412,Z2367,Z3900⟩,⟨Z917,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u56 Z2652 56),Z4076⟩⟩,⟨⟨Z288,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u56 (R u39 Z2021 39) 56),Z2978⟩,⟨Z489,(R Z1282 u81 81),(R Z2221 u123 123),Z3489⟩,⟨(R (R Z666 u79 79) u109 109),Z1437,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3929⟩,⟨Z962,Z1781,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z967 u81 81),(R (R Z1795 u97 97) u103 103),Z2730⟩,⟨(R Z298 u66 66),Z1158,(R u56 Z2031 56),Z2992⟩,⟨Z512,(R u18 Z1293 18),Z2227,Z3498⟩,⟨Z679,Z1442,Z2465,Z3937⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1012 82),(R u98 Z1841 98),Z2773⟩,⟨(R (R Z350 u79 79) u103 103),(R u56 Z1189 56),(R (R Z2111 u97 97) u109 109),Z3091⟩,⟨Z547,Z1355,Z2252,Z3639⟩,⟨(R u15 Z735 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2525,(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨(R Z191 u66 66),Z1057,(R u34 Z1923 34),(R u56 Z2878 56)⟩,⟨Z401,Z1225,(R u98 Z2157 98),Z3194⟩,⟨Z593,Z1397,Z2273,Z3813⟩,⟨(R Z824 u79 79),Z1520,Z2630,Z4056⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1103 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z441 65),(R Z1259 u17 17),Z2200,Z3318⟩,⟨Z616,Z1423,Z2374,(R (R Z3908 u45 45) u109 109)⟩,⟨Z935,(R u98 Z1735 98),(R u56 Z2664 56),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4159,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z981 18),(R u34 Z1802 34),(R Z2747 u125 125)⟩,⟨(R u15 Z308 15),Z1167,(R (R Z2060 u103 103) u120 120),Z2998⟩,⟨(R u15 Z519 15),(R u18 Z1305 18),Z2231,Z3519⟩,⟨Z701,Z1446,Z2474,Z3945⟩⟩,⟨⟨(R u65 Z130 65),Z1027,(R u39 Z1868 39),Z2789⟩,⟨(R (R Z374 u16 16) u136 136),Z1196,Z2117,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R Z559 u79 79),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2256,Z3668⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1501,Z2594,Z4034⟩⟩,⟨⟨(R u1 Z206 1),Z1064,(R u98 Z1938 98),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184)⟩,⟨Z405,(R Z1233 u120 120),(R u98 Z2163 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z598,Z1401,Z2342,Z3848⟩,⟨(R Z828 u79 79),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2639,Z4063⟩⟩,⟨⟨Z249,(R u82 Z1115 82),Z2011,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z449 65),Z1265,Z2207,Z3324⟩,⟨(R u15 Z620 15),Z1427,(R Z2378 u109 109),Z3915⟩,⟨Z948,Z1746,Z2693,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4166,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R u98 Z1827 98),(R Z2752 u125 125)⟩,⟨(R u39 (R u15 Z315 15) 39),(R Z1177 u95 95),Z2067,Z3010⟩,⟨Z528,(R u82 Z1322 82),Z2236,Z3560⟩,⟨Z708,Z1464,(R Z2485 u128 128),Z3952⟩⟩,⟨⟨Z173,Z1039,(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R Z2802 u114 114) u120 120)⟩,⟨Z383,(R u56 Z1201 56),(R u34 Z2128 34),Z3117⟩,⟨(R Z564 u79 79),Z1381,Z2261,Z3706⟩,⟨Z816,Z1507,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4041⟩⟩,⟨⟨(R u1 Z213 1),(R Z1072 u81 81),(R u98 Z1948 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z420 1),Z1239,Z2174,(R (R Z3224 u125 125) u128 128)⟩,⟨Z607,Z1407,Z2348,Z3868⟩,⟨(R u82 Z907 82),Z1649,(R Z2645 u123 123),Z4070⟩⟩,⟨⟨Z281,Z1132,(R u56 (R u39 Z2017 39) 56),Z2971⟩,⟨(R Z484 u2 2),Z1274,Z2218,Z3412⟩,⟨(R Z643 u45 45),Z1432,(R (R (R Z2430 u79 79) u103 103) u109 109),Z3923⟩,⟨Z952,(R u39 Z1765 39),(R (R Z2699 u114 114) u120 120),(R (R Z4130 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1008 82),(R u98 Z1837 98),Z2761⟩,⟨(R u39 (R u15 Z320 15) 39),Z1182,Z2093,(R Z3017 u114 114)⟩,⟨Z532,(R u82 Z1334 82),Z2242,Z3613⟩,⟨(R Z720 u94 94),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2499,Z3959⟩⟩,⟨⟨Z185,(R Z1048 u17 17),(R u34 Z1911 34),(R u127 Z2850 127)⟩,⟨Z392,Z1213,(R u98 Z2148 98),(R Z3121 u123 123)⟩,⟨Z575,(R (R Z1392 u95 95) u123 123),Z2267,Z3756⟩,⟨Z820,Z1513,Z2623,Z4049⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1081 18),(R u39 Z1959 39),Z2946⟩,⟨(R u1 Z426 1),Z1248,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R Z3229 u94 94) u128 128)⟩,⟨Z612,Z1413,Z2368,Z3901⟩,⟨Z922,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u56 Z2653 56),Z4077⟩⟩,⟨⟨Z289,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u56 Z2025 56),Z2981⟩,⟨Z497,(R Z1285 u81 81),(R Z2222 u123 123),Z3491⟩,⟨(R (R Z667 u79 79) u109 109),Z1438,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R (R Z3930 u45 45) u109 109)⟩,⟨Z963,Z1782,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4155,(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,Z1799,Z2733⟩,⟨Z300,Z1159,Z2052,Z2994⟩,⟨(R u15 Z513 15),(R u18 Z1297 18),Z2228,Z3500⟩,⟨Z681,Z1443,Z2466,Z3938⟩⟩,⟨⟨(R u65 Z127 65),Z1021,Z1850,(R Z2778 u50 50)⟩,⟨(R (R Z351 u79 79) u103 103),Z1190,(R (R Z2112 u97 97) u109 109),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z548,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2253,Z3641⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4025⟩⟩,⟨⟨Z194,Z1058,(R u98 Z1932 98),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184)⟩,⟨Z402,(R Z1230 u120 120),(R u98 Z2158 98),Z3195⟩,⟨Z594,Z1398,Z2275,Z3823⟩,⟨(R Z825 u79 79),Z1525,Z2632,Z4059⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1108 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z443 65),(R Z1260 u17 17),Z2201,Z3319⟩,⟨Z617,Z1424,Z2375,Z3909⟩,⟨(R Z938 u17 17),(R u98 Z1736 98),(R u56 Z2665 56),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4160,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z982 18),(R u34 Z1810 34),(R Z2748 u125 125)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1168,(R (R Z2061 u103 103) u120 120),Z3003⟩,⟨Z522,(R u18 Z1306 18),Z2232,Z3521⟩,⟨Z702,Z1447,Z2476,Z3946⟩⟩,⟨⟨Z139,Z1032,(R (R Z1877 u33 33) u45 45),Z2799⟩,⟨(R (R Z377 u16 16) u136 136),(R u56 Z1197 56),(R u34 Z2119 34),Z3111⟩,⟨(R Z560 u79 79),Z1369,Z2257,Z3670⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1502,Z2598,Z4035⟩⟩,⟨⟨(R u1 Z207 1),Z1065,(R u98 Z1942 98),Z2912⟩,⟨Z406,(R Z1234 u120 120),Z2166,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z603,Z1403,Z2343,Z3849⟩,⟨(R u18 Z890 18),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R Z2641 u123 123),Z4064⟩⟩,⟨⟨Z261,(R u82 Z1121 82),(R u39 Z2013 39),Z2965⟩,⟨(R u65 Z450 65),Z1267,Z2209,Z3325⟩,⟨(R u15 Z621 15),Z1428,(R Z2379 u109 109),Z3916⟩,⟨Z949,(R u39 Z1751 39),(R (R Z2694 u114 114) u120 120),(R (R Z4124 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),(R u98 Z1828 98),Z2753⟩,⟨(R u39 Z316 39),(R Z1179 u95 95),Z2080,(R Z3013 u114 114)⟩,⟨(R u15 Z529 15),(R u82 Z1323 82),Z2239,Z3561⟩,⟨Z715,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2486 u128 128),Z3955⟩⟩,⟨⟨Z175,Z1043,Z1905,(R (R Z2805 u114 114) u120 120)⟩,⟨Z384,(R u56 Z1202 56),(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z565,(R Z1388 u95 95),Z2262,Z3725⟩,⟨Z817,Z1509,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4044⟩⟩,⟨⟨(R u65 Z221 65),(R Z1074 u81 81),(R u98 Z1949 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z421 1),Z1241,Z2179,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z608,Z1410,Z2349,Z3895⟩,⟨(R u82 Z910 82),(R (R Z1653 u94 94) u95 95),(R Z2646 u123 123),Z4073⟩⟩,⟨⟨Z283,Z1135,(R u56 (R u39 Z2019 39) 56),Z2972⟩,⟨Z486,Z1277,(R Z2219 u123 123),Z3445⟩,⟨Z650,Z1433,Z2435,Z3924⟩,⟨Z960,(R Z1770 u33 33),Z2700,(R (R Z4131 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1009 82),(R u98 Z1838 98),Z2762⟩,⟨Z329,Z1184,Z2094,Z3071⟩,⟨Z541,Z1341,Z2243,Z3632⟩,⟨(R Z721 u94 94),Z1490,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3960⟩⟩,⟨⟨Z186,Z1051,(R u34 Z1916 34),(R (R Z2855 u103 103) u120 120)⟩,⟨Z396,Z1214,(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R (R Z586 u16 16) u140 140),(R (R Z1393 u95 95) u123 123),Z2268,Z3765⟩,⟨Z821,Z1515,Z2624,Z4050⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1087 18),(R u39 Z1962 39),Z2947⟩,⟨(R u65 Z434 65),Z1251,(R (R (R Z2196 u47 47) u59 59) u171 171),(R u127 Z3260 127)⟩,⟨Z613,Z1414,Z2369,Z3902⟩,⟨Z924,(R (R Z1657 u95 95) u128 128),(R u56 Z2654 56),Z4078⟩⟩,⟨⟨Z293,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u56 Z2027 56),(R Z2989 u50 50)⟩,⟨Z498,(R Z1286 u81 81),Z2223,Z3493⟩,⟨(R (R Z668 u79 79) u109 109),Z1439,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3931⟩,⟨(R Z964 u81 81),Z1792,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4138⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
