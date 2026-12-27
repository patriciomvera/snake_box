import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2573877 : Store4 := (node (node (node (node (node (lf 155655) (lf 92487031319405306755432466) (lf 12839492372788570325020) (lf 3178809)) (node (lf 114910844559501) (lf 68723570745373) (lf 16175145191) (lf 3408241)) (node (lf 50029725442067) (lf 1679437) (lf 132507057856689) (lf 117658213859356)) (node (lf 1908903) (lf 9003002018649834406036) (lf 14020102025498824900700) (lf 131955757547606))) (node (node (lf 13355835527) (lf 31339772796951) (lf 1827035) (lf 3342661)) (node (lf 12013707411) (lf 614467) (lf 131407546245291) (lf 3219847)) (node (lf 837755303000948874) (lf 5436399631) (lf 134706483716307) (lf 16107044899)) (node (lf 102816082649227) (lf 972895731106496662) (lf 8658067569) (lf 16912449637))) (node (node (lf 5033385995) (lf 1405154423445291032) (lf 106994141352965631956762658) (lf 3473751)) (node (lf 5838675991) (lf 127008023060679) (lf 68726792478765) (lf 100065222246416)) (node (lf 990895282651873420) (lf 1728595) (lf 112434676557187076642734132) (lf 102266795671606)) (node (lf 1360113478899417126) (lf 119311441666201) (lf 3244315) (lf 1360113478899417126))) (node (node (lf 3154255887) (lf 1414163272303001626) (lf 1612345298024710182) (lf 3359079)) (node (lf 963870386017198226) (lf 15638143177) (lf 16040943791) (lf 102264782405656)) (node (lf 811043) (lf 1089990970819895442) (lf 13872528070710125199416) (lf 128655343566906)) (node (lf 11879702673) (lf 1558295504352788506) (lf 3309863) (lf 11879702673)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 14832853149) (lf 3473723)) (node (lf 936845489248256140) (lf 16980091067) (lf 16712081641) (lf 3359091)) (node (lf 6107127827) (lf 7315529805) (lf 1085498367919587504) (lf 128653330300956)) (node (lf 1515657) (lf 1540279456911474758) (lf 139104664527069) (lf 14630559834))) (node (node (lf 7305658333200028598407) (lf 1396146674501730326) (lf 14967087313) (lf 3490125)) (node (lf 14161207443) (lf 1679561) (lf 131407411962027) (lf 3441021)) (node (lf 4093878299) (lf 183623811121166) (lf 134156727894226) (lf 100067235512366)) (node (lf 128655344124075) (lf 66526426882133) (lf 3195139) (lf 136354877866086))) (node (node (lf 11476787339) (lf 12416639129) (lf 16242229475) (lf 3391835)) (node (lf 5838659603) (lf 1646665) (lf 110016824881924623227781164) (lf 119856431841296)) (node (lf 221199) (lf 63228026216531) (lf 139104933028053) (lf 12214640694)) (node (lf 131403519221931) (lf 16711885001) (lf 3473695) (lf 131403519221931))) (node (node (lf 122891) (lf 103916399648923) (lf 1071984270166999206) (lf 3539303)) (node (lf 5972893719) (lf 7181279307) (lf 62129722695761) (lf 10201374744)) (node (lf 56628540203047) (lf 7852433491) (lf 136905641238713) (lf 138550948364346)) (node (lf 132503030849681) (lf 122610245066955) (lf 3408175) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 133053390676114) (lf 16980353237) (lf 3309885)) (node (lf 1812127763) (lf 12685090993) (lf 59930565173323) (lf 3178869)) (node (lf 50031738707987) (lf 14832738507) (lf 1990771) (lf 138548935098396)) (node (lf 1400875) (lf 119311441748167) (lf 139104597410012) (lf 133055537627226))) (node (node (lf 110511187435657) (lf 101167352135830) (lf 122060556402896) (lf 3457359)) (node (lf 7748434236364146507923) (lf 1630279) (lf 1071986469458493610) (lf 3441023)) (node (lf 103914386186389) (lf 7583965257) (lf 2007157) (lf 119858445107246)) (node (lf 7315234859) (lf 66526426882073) (lf 3350935) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 2039993) (lf 893029) (lf 3539291)) (node (lf 5838921751) (lf 7047094345) (lf 139104396091597) (lf 131951059927056)) (node (lf 237593) (lf 133605092925651) (lf 138555110105300) (lf 133053121708086)) (node (lf 1071953480082866318) (lf 1794139) (lf 3178789) (lf 1071953480082866318))) (node (node (lf 385039) (lf 103366643826842) (lf 1908841) (lf 3391851)) (node (lf 828746454143238280) (lf 58829979607051) (lf 62129454063665) (lf 133051108442136)) (node (lf 10847144907794593103878) (lf 16443416787) (lf 136905573990584) (lf 15704342595)) (node (lf 1466419) (lf 999920078253867162) (lf 3522863) (lf 1466419)))) (node (node (node (lf 4765048839) (lf 4094107701) (lf 16980353181) (lf 3178821)) (node (lf 5570256915) (lf 1540272) (lf 1630362445917274154) (lf 3408249)) (node (lf 120407060603019) (lf 14027432077) (lf 1666395641519816786) (lf 14362001443)) (node (lf 32438747488267) (lf 118211661586583) (lf 3129472) (lf 15704342629))) (node (node (lf 1812062219) (lf 1515577) (lf 14765719760) (lf 3342675)) (node (lf 116558702747794) (lf 6912925767) (lf 68727060930667) (lf 83572547584016)) (node (lf 121508719730837) (lf 16174948553) (lf 68727329415253) (lf 131953073193006)) (node (lf 1433647) (lf 14564384969) (lf 3547567) (lf 136355683172466))) (node (node (lf 112710479126669) (lf 33539064487963) (lf 56631493189671) (lf 3162467)) (node (lf 118209782161559) (lf 15638012103) (lf 16175194347) (lf 85772107743256)) (node (lf 158331553644560) (lf 133605092909203) (lf 66528306077753) (lf 117660227125306)) (node (lf 62125695688749) (lf 50033349713947) (lf 3309861) (lf 62125695688749))) (node (node (lf 95667109314694) (lf 68723570860085) (lf 66528037642313) (lf 3244397)) (node (lf 972878684850651272) (lf 129206375243915) (lf 13577380161131920359472) (lf 95667980976156)) (node (lf 15503646887) (lf 14564368533) (lf 70926889492573) (lf 119861129461846)) (node (lf 32439284424723) (lf 68725718605909) (lf 3424567) (lf 32439284424723))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 14832853205) (lf 3211577)) (node (lf 114910844559497) (lf 11658617006051033448476) (lf 136904835915977) (lf 3457393)) (node (lf 32437539397643) (lf 6241755211) (lf 132507057660081) (lf 119857237147676)) (node (lf 1515697) (lf 1761367) (lf 14020102025498824900668) (lf 133055269191766))) (node (node (lf 11208417415) (lf 30239992635415) (lf 1827031) (lf 3211591)) (node (lf 14161191059) (lf 680003) (lf 130307900334283) (lf 3375485)) (node (lf 981886983818403986) (lf 5033746447) (lf 134706483716275) (lf 16241279011)) (node (lf 129205167055019) (lf 999917878962077846) (lf 8658034801) (lf 128658296356966))) (node (node (lf 9597722763) (lf 1515703) (lf 106994141370980030466244642) (lf 3490135)) (node (lf 47830433718279) (lf 127008023044231) (lf 68727060930637) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 50033618231379) (lf 139104933028083) (lf 12214362166)) (node (lf 1360113478899417102) (lf 16711885013) (lf 3326235) (lf 1360113478899417102))) (node (node (lf 139279) (lf 1414163272302936090) (lf 131407277777123) (lf 3424615)) (node (lf 963870386017198214) (lf 14564270217) (lf 16040911023) (lf 10201096216)) (node (lf 1315106070263595042) (lf 1744981) (lf 13872528070710125068344) (lf 131953878499386)) (node (lf 16174686383) (lf 122610379350227) (lf 3326247) (lf 16174686383)))) (node (node (node (lf 9799024774) (lf 102266796662930) (lf 139103053766869) (lf 3506491)) (node (lf 936845489248256136) (lf 139100906021021) (lf 16175145161) (lf 3391859)) (node (lf 3959644171) (lf 7315628109) (lf 1085498367919390896) (lf 131951865233436)) (node (lf 1908921) (lf 1540279456911474710) (lf 139104664527037) (lf 126458467762266))) (node (node (lf 84122371432583) (lf 1396146124410372118) (lf 14967054545) (lf 3359055)) (node (lf 12013756563) (lf 1745097) (lf 131407411765419) (lf 3359103)) (node (lf 6241361947) (lf 183623408467982) (lf 134156727894194) (lf 102266258800686)) (node (lf 128654538793098) (lf 48934106603545) (lf 3227907) (lf 138553901154406))) (node (node (lf 11476885643) (lf 16711622839) (lf 16242262243) (lf 3440987)) (node (lf 47832446984211) (lf 5973286983) (lf 139104396091627) (lf 9664503824)) (node (lf 188431) (lf 50033618214931) (lf 1135043461982863572) (lf 126456051843126)) (node (lf 131403384971407) (lf 14564270233) (lf 3490079) (lf 131403384971407))) (node (node (lf 3154239495) (lf 103916399583387) (lf 1044962122311188646) (lf 3178857)) (node (lf 5973155865) (lf 7181393995) (lf 62129722695729) (lf 126454038577176)) (node (lf 56628003266567) (lf 6241853525) (lf 136904835801273) (lf 14362001475)) (node (lf 1450129) (lf 120410684874907) (lf 3440943) (lf 1450129)))) (node (node (node (lf 4764852231) (lf 3825639475) (lf 14832803997) (lf 3326269)) (node (lf 3422740499) (lf 12617973936) (lf 59930565173291) (lf 3342709)) (node (lf 50031738707979) (lf 15906480331) (lf 64329148555347) (lf 11677319203)) (node (lf 32438747504683) (lf 119311441748119) (lf 139104597409980) (lf 136354072559706))) (node (node (lf 13490069641) (lf 828762948696850582) (lf 14899970264) (lf 3490127)) (node (lf 86321931657363) (lf 5839069255) (lf 1062978719843958954) (lf 3473791)) (node (lf 103914386186381) (lf 7583965201) (lf 68727597867123) (lf 11677769774)) (node (lf 4094042157) (lf 14564384981) (lf 3449251) (lf 133057014022256))) (node (node (lf 9887652997286160605194) (lf 16711622809) (lf 958565) (lf 3244381)) (node (lf 100615582834835) (lf 7047159881) (lf 131957302051020) (lf 133050571571216)) (node (lf 237585) (lf 133605361361107) (lf 2039929) (lf 136351656640566)) (node (lf 1071953480082833550) (lf 51133398278219) (lf 3195173) (lf 1071953480082833550))) (node (node (lf 96216999387275) (lf 103366643761306) (lf 66528037642343) (lf 3457387)) (node (lf 972861642219094152) (lf 99740291233316286277107722) (lf 13577380161132188991568) (lf 136349643374616)) (node (lf 10847144912192639614982) (lf 14295916693) (lf 136904768684216) (lf 16107044931)) (node (lf 32439284441139) (lf 999920078253801626) (lf 3162419) (lf 32439284441139)))) (node (node (node (lf 13355786375) (lf 7852204085) (lf 139103053717661) (lf 3227973)) (node (lf 82814444134824463330082835) (lf 1507504) (lf 1630361895557480490) (lf 3424633)) (node (lf 120409073885339) (lf 15906611405) (lf 1666395641519816754) (lf 14630469667)) (node (lf 58827831894059) (lf 999917878962176198) (lf 1958111) (lf 16107044965))) (node (node (lf 2885804043) (lf 31339772813337) (lf 1859683) (lf 3359063)) (node (lf 1237015) (lf 5839052807) (lf 62129722712141) (lf 85771570872336)) (node (lf 121508719730829) (lf 14027399313) (lf 68727597867093) (lf 133052584837166)) (node (lf 26941189349415) (lf 16711885015) (lf 3383707) (lf 138554706460786))) (node (node (lf 112159850864778) (lf 33539064422427) (lf 1612345848116297798) (lf 3228003)) (node (lf 118209782145171) (lf 14564335817) (lf 16175194343) (lf 10200834072)) (node (lf 319523) (lf 133605361344659) (lf 66528305946681) (lf 119859250413626)) (node (lf 62125695688721) (lf 1558296054712647754) (lf 3326245) (lf 62125695688721))) (node (node (lf 1187857) (lf 68723570860077) (lf 13282196226605860028488) (lf 3342701)) (node (lf 1269787) (lf 129207314768011) (lf 132507192107217) (lf 100066027552796)) (node (lf 15503515783) (lf 16443482325) (lf 68727329366109) (lf 14362124374)) (node (lf 63225878470707) (lf 51133398294557) (lf 3473719) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 14832853197) (lf 3391803)) (node (lf 792713258540826760) (lf 11658900734476825231388) (lf 16712016103) (lf 3482023)) (node (lf 50031738724379) (lf 7315497035) (lf 132506789224625) (lf 10469810204)) (node (lf 1450121) (lf 48934106587207) (lf 14020102025498824769596) (lf 136353804124246))) (node (node (lf 13355901063) (lf 1396146674501828646) (lf 14967070935) (lf 3244363)) (node (lf 10403111059) (lf 811075) (lf 130307900334251) (lf 3391869)) (node (lf 981886983818403978) (lf 183623811153990) (lf 134706483585203) (lf 16643981347)) (node (lf 129205167022219) (lf 999917328870719638) (lf 3162371) (lf 131956831289446))) (node (node (lf 11476770955) (lf 12416639129) (lf 133606435250403) (lf 3539287)) (node (lf 47832447000599) (lf 117661167575174) (lf 68727060930605) (lf 9664225296)) (node (lf 990895282651824268) (lf 63227757764691) (lf 136905641320661) (lf 117659958689846)) (node (lf 1360113478899384334) (lf 14564368537) (lf 3408159) (lf 1360113478899384334))) (node (node (lf 3154255887) (lf 1414162721943142426) (lf 131407143526599) (lf 3457383)) (node (lf 963870385950048390) (lf 1663051) (lf 1080995317913796782) (lf 117657945423896)) (node (lf 1368103) (lf 5973385299) (lf 13872528070709319761976) (lf 133053390143546)) (node (lf 11879702673) (lf 121510733439179) (lf 3309867) (lf 11879702673)))) (node (node (node (lf 1105927) (lf 133053390700723) (lf 139103053766861) (lf 3522875)) (node (lf 936845489248239752) (lf 16980091037) (lf 16712016073) (lf 3424627)) (node (lf 6107127819) (lf 100344827939109294114947084) (lf 1085498367650955440) (lf 133051376877596)) (node (lf 1908873) (lf 1540279456911376406) (lf 139104664395965) (lf 128657491050586))) (node (node (lf 9731907719) (lf 101717107957911) (lf 14832836817) (lf 3408207)) (node (lf 14161240211) (lf 1745101) (lf 1071986469458690250) (lf 3383707)) (node (lf 6241624093) (lf 1712209) (lf 134156727763122) (lf 11677491246)) (node (lf 128655344099466) (lf 66526426882121) (lf 3293443) (lf 131957099724906))) (node (node (lf 13624369291) (lf 136901614297241) (lf 827491) (lf 3473755)) (node (lf 3691175943) (lf 7047028807) (lf 132507057873101) (lf 126453501706256)) (node (lf 1812127759) (lf 63227757748243) (lf 136355885498580) (lf 128655075131446)) (node (lf 792729753094504590) (lf 16711884953) (lf 3522847) (lf 792729753094504590))) (node (node (lf 122887) (lf 102816351084699) (lf 1071984270166769830) (lf 3228009)) (node (lf 119307280507029) (lf 6107521035) (lf 70926084186193) (lf 128653061865496)) (node (lf 56628540137479) (lf 14564368595) (lf 136905574121688) (lf 14630469699)) (node (lf 1974449) (lf 999920078253867210) (lf 3457327) (lf 1974449)))) (node (node (node (lf 2617434119) (lf 4094074931) (lf 16980353229) (lf 3350935)) (node (lf 5570224147) (lf 12617973936) (lf 1630362445917470794) (lf 3252619)) (node (lf 85232590957988797898440714) (lf 14832771277) (lf 64329148424243) (lf 12214255651)) (node (lf 58827026571307) (lf 119311441649815) (lf 139104597278908) (lf 138553095848026))) (node (node (lf 13490135177) (lf 101167352037526) (lf 14899970256) (lf 3539279)) (node (lf 117108525703317) (lf 6912811079) (lf 1071985919098699946) (lf 3506559)) (node (lf 121506572230797) (lf 16174948557) (lf 66528306159701) (lf 126455514972206)) (node (lf 7315267629) (lf 136903762043093) (lf 3482023) (lf 136355548954736))) (node (node (lf 86321394720907) (lf 1531963) (lf 1892455) (lf 3318163)) (node (lf 118207768879251) (lf 14027399367) (lf 138554371817676) (lf 136349106503696)) (node (lf 204817) (lf 133605361377491) (lf 70926621122665) (lf 138550679928886)) (node (lf 1071952929991475342) (lf 51133398278171) (lf 3227941) (lf 1071952929991475342))) (node (node (lf 95667176464522) (lf 102816283967642) (lf 62129454243913) (lf 3506539)) (node (lf 972878684850667668) (lf 129207314784459) (lf 13577380161132188991536) (lf 138548666662936)) (node (lf 15503581351) (lf 14832836821) (lf 2072701) (lf 16241279043)) (node (lf 63225610018867) (lf 999919527894007962) (lf 3309875) (lf 63225610018867)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 139103053652125) (lf 3260741)) (node (lf 10134659219) (lf 12617973936) (lf 131407546245347) (lf 3449251)) (node (lf 120409073868947) (lf 14832738445) (lf 1666395641519685682) (lf 15435874339)) (node (lf 58827026554891) (lf 8191327264458147414166) (lf 1949918) (lf 16241279077))) (node (node (lf 5033287691) (lf 66524279136309) (lf 63229100089443) (lf 3408215)) (node (lf 47830433718291) (lf 6912794631) (lf 62129722712109) (lf 9663963152)) (node (lf 990878240020267148) (lf 16174948497) (lf 68727597867061) (lf 136351119769646)) (node (lf 26941189316623) (lf 14564384921) (lf 3244301) (lf 138555109113976))) (node (node (lf 112160656171146) (lf 32439015923739) (lf 1612345848116297766) (lf 3309923)) (node (lf 118209782145159) (lf 15638077641) (lf 16175194287) (lf 95667712540696)) (node (lf 352291) (lf 981902380739747986) (lf 70926620893241) (lf 12483076154)) (node (lf 62125695672337) (lf 1558296054712647706) (lf 3211559) (lf 62125695672337))) (node (node (lf 114908697059469) (lf 68723570860061) (lf 136905372803303) (lf 3285391)) (node (lf 3959660571) (lf 119860459298954) (lf 132507192074449) (lf 102265050841116)) (node (lf 1450151) (lf 14832803989) (lf 68727329366077) (lf 126458199326806)) (node (lf 63225878437907) (lf 68725718605901) (lf 3506487) (lf 63225878437907))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 16980353243) (lf 3440955)) (node (lf 936828446616682632) (lf 12685107357) (lf 136905372803273) (lf 3539313)) (node (lf 3959644179) (lf 6241787981) (lf 1085498367919587536) (lf 126454307012636)) (node (lf 1908913) (lf 47834326425623) (lf 14020102025498287898684) (lf 138552827412566))) (node (node (lf 13356032135) (lf 1396146674501828630) (lf 14967087321) (lf 3342667)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 130307900137643) (lf 3416479)) (node (lf 1286173) (lf 183623811153934) (lf 133605898215603) (lf 16912449571)) (node (lf 102266259726474) (lf 1777753) (lf 3187075) (lf 133056342933606))) (node (node (lf 13624254603) (lf 16711622839) (lf 15705358563) (lf 3359067)) (node (lf 3691175955) (lf 126457260597382) (lf 110016824868412175078228012) (lf 117657408552976)) (node (lf 221207) (lf 63228026200147) (lf 139104664576213) (lf 119858981978166)) (node (lf 1360112928808026126) (lf 136903762026649) (lf 3440927) (lf 1360112928808026126))) (node (node (lf 3154239499) (lf 103916399648939) (lf 1071984270166999238) (lf 3506535)) (node (lf 1253401) (lf 6107537483) (lf 1974385) (lf 119856968712216)) (node (lf 30239724199943) (lf 6241820755) (lf 136905641238745) (lf 136351925076026)) (node (lf 16174686383) (lf 121510733439131) (lf 3359023) (lf 16174686383)))) (node (node (node (lf 1543626759) (lf 133053122240658) (lf 139103053766813) (lf 3277117)) (node (lf 1204243) (lf 138551150198940) (lf 1925227) (lf 3506547)) (node (lf 6107389979) (lf 14027432139) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 1044936280432230536) (lf 1540278906820018198) (lf 139104127525053) (lf 131956025983066))) (node (node (lf 10268844169) (lf 101167352135846) (lf 122060556402896) (lf 3440975)) (node (lf 14161436819) (lf 14228750536) (lf 1071986469458690218) (lf 3408255)) (node (lf 51131384569877) (lf 7583965261) (lf 133605831098546) (lf 117659421818926)) (node (lf 3288703019) (lf 48934106505241) (lf 3326211) (lf 136355146301546))) (node (node (lf 13624500363) (lf 1515673) (lf 860261) (lf 3490139)) (node (lf 5838659591) (lf 5973352521) (lf 139104127639757) (lf 128652524994576)) (node (lf 157231907782670) (lf 102158438020455122562727954) (lf 138554908754132) (lf 131953610063926)) (node (lf 1071953480082866342) (lf 9150562459341049888920) (lf 3326241) (lf 1071953480082866342))) (node (node (lf 3154239495) (lf 103366643826858) (lf 1071983720075411622) (lf 3342697)) (node (lf 119309428007061) (lf 7181262859) (lf 70926084153425) (lf 131951596797976)) (node (lf 10846928735012479320070) (lf 14832804051) (lf 136905574121656) (lf 15435874371)) (node (lf 16174686353) (lf 8191345281055680184474) (lf 3506479) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 7852171315) (lf 14832738461) (lf 3547567)) (node (lf 3422773267) (lf 1540280) (lf 1630362445917470762) (lf 3375481)) (node (lf 120407060603027) (lf 15906513101) (lf 63228563054643) (lf 12482723875)) (node (lf 58827831877675) (lf 122609976631495) (lf 139104060407996) (lf 15435874405))) (node (node (lf 1138699) (lf 100617260679318) (lf 14899937488) (lf 3277139)) (node (lf 116558434312338) (lf 56630687899719) (lf 1941613) (lf 3539327)) (node (lf 121506572181645) (lf 14027432081) (lf 66528306159669) (lf 128654538260526)) (node (lf 7315365933) (lf 119311441764505) (lf 3514795) (lf 138554572243056))) (node (node (lf 112710479093899) (lf 33539064487979) (lf 57731273482311) (lf 3514795)) (node (lf 100615582834823) (lf 14564270279) (lf 138554573168844) (lf 138548129792016)) (node (lf 1946361873) (lf 120410953375891) (lf 66528306077785) (lf 12482797626)) (node (lf 1450033) (lf 51133398212635) (lf 3260709) (lf 1450033))) (node (node (lf 95667176464518) (lf 1548349) (lf 66527500755017) (lf 3178861)) (node (lf 972878684850667656) (lf 120410282221707) (lf 13577380161132188794928) (lf 10469269532)) (node (lf 12282290311) (lf 16443449557) (lf 70926889558125) (lf 16912449603)) (node (lf 63225878454323) (lf 1810525) (lf 3408183) (lf 63225878454323)))) (node (node (node (lf 11208351879) (lf 31339772796967) (lf 9298154428528259072156) (lf 3293509)) (node (lf 10403094675) (lf 581699) (lf 131407546245323) (lf 3187075)) (node (lf 120409073868939) (lf 15906480269) (lf 1666395090623021106) (lf 15704342563)) (node (lf 90067113590792198824411146) (lf 999917878962176150) (lf 8658067577) (lf 16643981413))) (node (node (lf 2885902347) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3424599)) (node (lf 3691192343) (lf 98531217821732469624815622) (lf 68726792478797) (lf 95667175669776)) (node (lf 990895282651873428) (lf 1080978823225868432) (lf 112434676543674628493180980) (lf 138550143057966)) (node (lf 25841409253391) (lf 136903762043081) (lf 3391763) (lf 25841409253391))) (node (node (lf 1171471) (lf 1414163272303001642) (lf 1612345848116068390) (lf 3342691)) (node (lf 819738705199775878) (lf 14027399305) (lf 16040943847) (lf 100065759117336)) (node (lf 417827) (lf 1089988771796639890) (lf 13872528070710125199448) (lf 126456320278586)) (node (lf 1450159) (lf 1558296054712582170) (lf 3227943) (lf 1450159))) (node (node (lf 114908697043081) (lf 68723570810909) (lf 132506789404873) (lf 3375473)) (node (lf 6107144219) (lf 128656552321162) (lf 132507057856721) (lf 10469531676)) (node (lf 1515687) (lf 16443416725) (lf 68726792364093) (lf 128657222615126)) (node (lf 92487031301390908245950482) (lf 68725718605853) (lf 3522871) (lf 92487031301390908245950482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131a3dfc3550735 0xb6c15744c788a2 0x1f0e34e85ea8f83 0x1a6a3e2c0fb04e1) (w 0x1114233469b8d3a 0xf061e082ae8f8f 0x1cd22f3c6ad0bcd 0x11cc2af47c988e6)) (q (w 0x1e2c087875e8f97 0x16ec35585988f9b 0x1f4635686aa8f9f 0x8c23e9c5b50cc9) (w 0x1f4434b47d582fe 0x1f023ebc5990fa3 0x1ab433f47d9861e 0x166427c86ab0fb7))) (q (q (w 0x1f7e2dc85cc8fbb 0x19fa3f0c1690381 0x81413745e78bce 0x1f9635a85988fc7) (w 0x1ada3f3c5cb0b6e 0xe223f4c5990b72 0x66c0e147eb8562 0x1fbe104800a8fdb)) (q (w 0x7fc2e8869f0be5 0x9e42c141ff82c6 0xe8a2f9c59f0a7a 0x19823f8c2d505b6) (w 0x9dc3e246618fb6 0x1fce26585068f8b 0x10cc21a836d0fb1 0x1fd621083f307e2)))) (q (q (q (w 0x1fde14682870ed1 0x1a8a3fcc24f01f1 0x1a1431845bb8b76 0x166419486b30ff7) (w 0x1ffe12e822a8ffb 0x10da400c1ed0535 0x195c31948038672 0x17e2403c5ef100b)) (q (w 0x1ab432345b38b66 0x20262db860a8c8f 0x1714405c6a70c09 0x2026404864e901b) (w 0xa5a407c6470d45 0x16c43104811851e 0x20562ed82a71027 0x17fa40bc6b10b31))) (q (q (w 0x104415747e98fd2 0xedc1e04819882a 0xf062da85ec876f 0x48e09280090245) (w 0x17f2092c1f104c1 0x1f641f6481b8b6e 0x20762108407086a 0x18ea40fc69d0c7d)) (q (w 0x16e434348218d5a 0x16e4322468789f2 0x17b434286b29047 0x20960e285ed8b32) (w 0x18ba413c5b90be1 0x20ae1c68829903e 0x1a92416c40d055d 0x16dc2e5482f8d4e))))) (q (q (q (q (w 0x20c630c82a68b6f 0x16c60b185b10bb5 0x15c22edc0a907e1 0x6042b948338a86) (w 0x20de0d184b0906b 0x14aa41cc80b0bed 0x16ec315483b8a86 0x20fe22284ae907b)) (q (w 0x1922420c6ad0c55 0x18f631e88438d4e 0x10d2422c5430ad9 0x11f43be4847866a) (w 0x208c1c648498f02 0x1f4c32048238bfe 0x17e63e185f89097 0x1bba3e1c1870ae5))) (q (q (w 0x1f0a426c6f50b42 0x1f0e122829b079a 0x2741be81390171 0x21460ef81d2909f) (w 0x1432429c6570d69 0x1a0a42ac2db05c2 0xc5c26b45b58b6a 0x1a3634e868c90af)) (q (w 0x11602280490109 0x1e2a42cc6ad0d11 0x1a2242dc74702d2 0x17e40e345bb8b76) (w 0x1a2634f85a48bf3 0x21760b180030ba2 0x158a42fc4710ac1 0x1a9c34545358a6a)))) (q (q (q (w 0x21860cd81c68d17 0x16962d385a50005 0x160a2d3c82f0d01 0x14cc28e46818a62) (w 0x1d9c0cd873c90c7 0x16e62dc860c90cb 0x1182433c43b0959 0x13425a486982d2)) (q (w 0x12dc257486b8096 0x12dc2c1486d8322 0x21c62f381c490df 0x12ba439c4730ac9) (w 0x14c428d48758996 0x1f6e3ed862a90ef 0x21e629882770b29 0x20b243dc4cb0b21))) (q (q (w 0x20b61f6840b8816 0xfc21f3c3e704e5 0x20e412f487d823a 0x2206342867290ff) (w 0x982441c17d03a1 0x66c24c488583f6 0x19c63538670910f 0x212444c2430529)) (q (w 0x140c269488b83d6 0x223e25b8596911b 0x141a448c5b904bd 0x179c0e1489388fe) (w 0x22560b482248bcf 0x161a44bc1d709ed 0x12e427b48998972 0x227634e86629137)))))) (q (q (q (q (q (w 0xaba44fc405055d 0x61c28548a186ea 0xddc15748a38a0e 0xecc1dc82ae914b) (w 0x22a61e482ae914f 0x15b2455c36f055d 0x100c44f48ad8a9e 0x22c61d88562915f)) (q (w 0x22ce2b6818b0ae1 0x70a45ac8810931 0x17c245bc6090782 0x1f5411b45f18d0e) (w 0x1a1e0eb829a846f 0xa9c00186890c31 0x138c27084468d13 0x7cc0fc885c8fab))) (q (q (w 0x22ee2c685509173 0x22f61448287083d 0xa5a45fc36f0865 0xaba460c2990306) (w 0xc5421948c38672 0xab41e788c5886e 0x134c2c848c78552 0x9d2464c2af06ee)) (q (w 0x90c14b48cb840a 0x205640a8162919b 0x233e21a82db0865 0xabc468c3770b21) (w 0x10da469c33509f6 0x41438048d585ba 0x12342b648d78ef2 0xce01982ae91b3)))) (q (q (q (w 0xfca46dc2d70589 0x14a246ec40d05ea 0xd4c1f888df86f6 0x238e203859491c3) (w 0x239624683bf0ad9 0x239e39480610d81 0x2a41fc4df107d 0xfc206dc0db01ba)) (q (w 0x14ba474c3f50622 0x1a9c2e248eb840a 0x23be19b843491db 0x1f462cc87d10ac5) (w 0x210c35748f18a66 0x166447ac3db11e7 0xb9c176868891ef 0xb7416a846c91f3))) (q (q (w 0x23f6222852891f7 0xbfa47fc3bb073d 0x24061f883ed009a 0x1352481c5250a99) (w 0x14c42af49058636 0x7b4284490788e2 0x242e25c84949213 0x24362cd847d0a19)) (q (w 0x1a22476c8ed0c91 0xe24064890f8686 0xd2c4874911871a 0x244e0b78460921f) (w 0x1a1448ac6b30b31 0x244c48cc665122f 0xc2d686550bc2 0x32417682b9019e))))) (q (q (q (q (w 0x4423a890f071e 0x18c4230845b0652 0x1a74342863f0cc6 0xbb415c86b10d66) (w 0xf14157447585ce 0x11c428649138796 0x22a61e188a89237 0xf7a461c3351185)) (q (w 0x141a48ec2eb01fe 0x1a14326491f920a 0x126c1ed86738ce6 0x54c36c492185d6) (w 0x752492c6b91247 0x195c34741d59106 0x12b2347c64f0a32 0x162c26b4883899e))) (q (q (w 0x82c0be82730a1a 0x14a429781790b36 0xb6416a835d08d2 0x166c25782c50556) (w 0x6042374927888a 0x166c495c4671253 0x108c493492d888a 0xbec17c804d125a)) (q (w 0x24222859b096a 0x14bc0d2820a924f 0x249e0048445124e 0x89a496c1f10a59) (w 0x206c321492f8fd2 0x24c648b86309037 0x14c449649338656 0x1a5c2fe8563044e)))) (q (q (q (w 0x18ec32186ad0cae 0x1cbc15c83b1071a 0x249c39a80bf0846 0x18ee39486dd047e) (w 0x24b60c481850535 0x1cfa49ac24f01ed 0x24b449a49378996 0x18ec00480e5078a)) (q (w 0x8e411340e58846 0x199c22d84710ade 0xe3432186570bfa 0x1b7231dc1f10e52) (w 0xae431d83c7018a 0x22cc1d383b50e5e 0x1514294852d0876 0x1ce231dc7350e52))) (q (q (w 0x24b62d1859f126e 0x249c31d873d01ca 0x15141da88b281cb 0xc9418383de8c77) (w 0xd2c493c90f11f2 0xe341c7806d075a 0x6944654935829e 0x24de24084689197)) (q (w 0x14a42a384d702f2 0x24e62cd82ad088a 0x22ca49dc1eb0535 0x24fe2a2893d9152) (w 0x11dc22d4941855a 0x195432e844311f2 0x52c001832b0b5a 0x250e15c80cf0192))))))) (q (q (q (q (q (q (w 0x18fc3318631126a 0x1a7434285cd0c92 0x1ac435986170d4e 0x166408786b70d5e) (w 0x250439e84210e62 0x1cb4465872b0572 0x123c28887330e26 0x108c397803706c6)) (q (w 0x232e07289390e6a 0xa6a49ac28d052d 0x251e0f689458486 0x814296854709ae) (w 0xcf435f4949855a 0x1ce41d380630872 0x250c239838d029e 0x190c34e866308b6))) (q (q (w 0x195c35885cb0c66 0x48c3f285990826 0x1cf421089490e62 0x12d421d82b91282) (w 0x1cbc46580fb0096 0x1ccc389872d0846 0x166c1b1848f0a22 0x39449c8735006e)) (q (w 0x24b449f873c806f 0xde156803701cb 0x1a9c091c6af0b31 0x160c49cc6a51197) (w 0x9dc0a186f8927f 0x50e2c0858307fe 0x166435586ad0d46 0xdec39e873f125a)))) (q (q (q (w 0x14c42a2854706fe 0x13425187310a52 0x12dc01b82fb008e 0x16644298642806f) (w 0xae4251c38d008f 0xf1c36e80c510a7 0x11144598735074e 0x151431d85290e5e)) (q (w 0x14bc2528274878f 0xeb449349438fde 0xe341c7806900da 0x192431f8631029e) (w 0x1a9c34e86850b9a 0x1abc35886b30c2e 0x1664068810f0d6e 0x1cac15c84210e62))) (q (q (w 0x1ccc389872d1286 0x1cf4005808f06c6 0x243a2e6c72f0e6a 0x1b41d6858107fa) (w 0xe341c786a300d2 0x172c32186ad029e 0x1f942cc86570d56 0xae4210873101a2)) (q (w 0x14b429885470e7e 0x1cbc2e680fb0156 0x1c4c39687350846 0xdc00584b70e66) (w 0x69a1e3c3c70e7a 0x166c29784b50fde 0x39615680e48b97 0x36e06d82c70741))))) (q (q (q (q (w 0x195c1d886430719 0x2ec06987e50dba 0x34e00582070162 0xae406980a5046d) (w 0xdfc39e80db0e5e 0x81c29683770a8a 0x1cd407283c70e52 0xdc00585cb088a)) (q (w 0x34c21082fc81a7 0x1be201bc037055a 0x92411a40d38516 0x35e06b80db82ee) (w 0xa1c14b41778dba 0x1a9435386ae8493 0xe8649c85808517 0xa6a1e3c621054d))) (q (q (w 0x34425145cb8312 0x30406d86dc8b9b 0x1a7431f838d0176 0x5da06dc5990d62) (w 0x17206dc0db0762 0xac04384390826 0xcb402f80630d7e 0x1b7447c83250656)) (q (w 0xe9c1d683b10696 0x18cc321838d071e 0x1ca406887e50cae 0xae4210873101b6) (w 0x250439e84230e5e 0xab439987130e5a 0xdc006800506c6 0x5ec49b402b8e6a)))) (q (q (q (w 0x14a42a380db89ae 0xaa0bbc2ad088a 0x166c01b817701ca 0xde48c845a8057) (w 0x5de39c80e588e6 0x16720bdc4ff0ad9 0x116a310c529093a 0x190a319c4f30cc2)) (q (w 0x1b40a746618cae 0x161a48cc0cf0d4b 0x1fba145c5990516 0xddc21947ef834a) (w 0xac4a1c37b124f 0x10ca015c02b0c42 0x240d3494986f6 0xcb4192494b8416))) (q (q (w 0x9942dc86b6929b 0x93c14d494f8b32 0x254e163839a92a3 0x24ba2ffc6170bfd) (w 0x1be24aac0c5047e 0x9f4145495784fa 0xe6c012839e92b3 0x257613e826092b7)) (q (w 0x257e1c686850c81 0xa6a4b0c2390535 0x7b414c49638316 0x9b613681a692cb) (w 0x9dc13e826f0e55 0x25a61d3843292cf 0x254a4b5c5ff0455 0x92c2b9495392b6)))))) (q (q (q (q (q (w 0x25be128856e92db 0x13cc48bc9170d05 0x25ce128857292e3 0x10ba4bac3bb1165) (w 0x3041c649778776 0x1664358869d0c7e 0xf3415c89798dba 0x25dc217872f074e)) (q (w 0x188439f85a10aa2 0xc6c18b87350e72 0xac15784cf099a 0x25ee3eb87ca8c43) (w 0x25f62e683a70871 0x814395810f129d 0x12d40c8897d0e52 0xf344bc497f83e2))) (q (q (w 0x1cf24bcc8b3074e 0x10ec291897901ca 0x1cd439c85a112fe 0xe9c4af866481cb) (w 0x59441a80bb08c2 0x1544125822f0462 0x14bc21d897d0e52 0x1cbc15c80e50a5a)) (q (w 0xc4c310859b0846 0x1ce42d083170636 0x133439a84cf0e7e 0x9b2072c02b055e) (w 0x10841f6426d8096 0xc6c18980e50e62 0x252a072c02b055e 0x11a401381790fde)))) (q (q (q (w 0x12d42a8848508ce 0x111426f85290a5e 0xabc18984cf01ca 0xdc4459402b8056) (w 0x188615c838881cb 0xabc18d8317085d 0x1fbe1a883bb0ccb 0x195c35a85a10b31)) (q (w 0x10bc1d383890c86 0x133c18d83170e7e 0x392321c72f0682 0x190a072c2af1152) (w 0x1ce4072872f0572 0x190e39a802b0fde 0xdc41b7817b085d 0x190c26682af1152))) (q (q (w 0x1f5c2b2417b8056 0x1afa35ac23f0c87 0x19fc279833311de 0x11cc2cc86ab0d5a) (w 0xc6c21a47ef8e7a 0x1a7c30c4835862e 0x10ba30cc2a70cb2 0x20d4157836d06de)) (q (w 0xeb430c494b8056 0x18cc1c482e70886 0x190431582b9064a 0x1a0c33f86850d5a) (w 0x1cbc4a5832d09e6 0xd8c1a983510e62 0x1ce42398835055e 0x144439987130e5a))))) (q (q (q (q (w 0xac1a084b7091e 0x1cd40bd873d125a 0x186626c859c82f7 0x11cc22d417b82f6) (w 0x14ac39e843b0c67 0xe2429883a71166 0x1a8c31f86630286 0x1aac35886ad0d3a)) (q (w 0x2b405780a30b32 0xc6c18f835d0e7e 0xd0425b82ad099e 0x108439887390056) (w 0x5ec211872f0572 0xcb421c40a38e6a 0xc9218fc4f30287 0x19fc356862b0286))) (q (q (w 0x33c06488f9063e 0x11c1c4838f075a 0xdb41b7873d08e6 0x28c15780e506c6) (w 0x12dc39987130e5a 0x1cc439c802b0682 0x108c39782b90842 0x392051c73502f6)) (q (w 0x168439e873f099e 0xac39c80a3125a 0x5ee21d80368147 0xe2218fc243045d) (w 0x5341f0462b808e 0x33c06488f90656 0x192431f8631071e 0x1acc353869d0d0a)))) (q (q (q (w 0x1664341c6af0d62 0x22cc39e862b075a 0x1ccc389872d0572 0xdc41b683630682) (w 0xd4439783530e62 0xac05184cd055e 0x22cc39e48358e6a 0xdb41b88835125a)) (q (w 0xac05184cd055e 0x20d617284b48147 0x1214234817f0ae5 0xabc1b688b2925b) (w 0x135a4a5c4cf0a86 0x9b41f9495f855a 0xabc189831b096a 0x9b626f844506a6))) (q (q (w 0x28c4bcc4df0b39 0x186e30d82a692ff 0x89a4afc95f06b9 0x1214233498181a2) (w 0x137c2228007058a 0x28c1e8842312be 0x252e4bf802b1296 0x252c4afc4210e61)) (q (w 0x9c162494b92fe 0x25fe233802788d2 0x43c131498388e2 0x18164658604930b) (w 0xe4433248cb84c6 0xe5e015839706a2 0x1654332c2670415 0xbf406d852b096a)))))))) (q (q (q (q (q (q (q (w 0xd74156837106de 0x140038025046a 0x25fc16281810316 0x24ac01583d1072e) (w 0xe5e051844509be 0x9b426785510a55 0x1cc41a98421055e 0x1114015894b072e)) (q (w 0x11f42b6426d8146 0x1114240897e872f 0x1334157835109be 0xae051802b04da) (w 0x254a051c5430b21 0x43c132426d8776 0x93612682349297 0x28a136c42304d9))) (q (q (w 0x261e2d0873f1032 0x17344c4c3a7086d 0x262e19687350572 0x18c35f8337086d) (w 0xae419485cd074e 0x166435986850c62 0x262e157898b0e6a 0x261c13687290e5e)) (q (w 0xfb24c6c02b0e72 0x1cc44c7c2f5080a 0x1cfc20a80a29323 0x23e408683de9327) (w 0xd2c1a180cf1222 0x1a9c3248389071a 0x1ac434e863f0d5e 0x1cb419683311312)))) (q (q (q (w 0x1ce418087330e26 0x252a488c7350572 0x12cc0f8872b0322 0x11d421d852f11d6) (w 0x1cb4488832505ca 0xae410e87330e26 0x18c435b86170c1a 0x1cd42cc86b30d0a)) (q (w 0x24460158739130e 0x1afa4cac32d0869 0x10bc19b899780c6 0xc941e98389074e) (w 0x24441fb89950652 0x1a74342863f0c62 0x261c2cc86b10d66 0x1cd415c802b0e72))) (q (q (w 0x9b4397898d055e 0x16021e9c2af1322 0xe9c27488b30a62 0x1ab435185cd08b6) (w 0x1ac434e86630d56 0x10ec22d49118b32 0x23e425682d3131b 0xca4192806d05ca)) (q (w 0x24441fb897c9323 0x187c32a865d0886 0x26441968331054e 0x18c41c7834b0686) (w 0x1a74342863f0cc6 0x17342cc86b10d66 0x244615c848f01a2 0xe344bec0c10db9))))) (q (q (q (q (w 0x26661d383cd1323 0x1cac4cdc10f07bd 0x166c25688eb05ca 0x13a423a8324933b) (w 0x16044ce843b08b6 0xae439987130e5a 0x1aac35686a30e52 0x198c35786a70c92)) (q (w 0x1a1431886b10d3a 0x219c23a499d8d66 0xfdc0a1832505ca 0x26644598531133a) (w 0x1a74342863f0c62 0x24442cc86b10d66 0x1ccc389872d0572 0x1cbc15783010a22))) (q (q (w 0xac39c898704da 0x11d61e9859b0e6a 0x257a318c247045d 0xac4c983d308ea) (w 0x187c15343d3855e 0x1a1621d852888eb 0x198c3e5845b0a62 0x1ac4356869d0d2e)) (q (w 0x1ace23985a30d56 0x1662433c5510a51 0x24462d186b38d66 0x1cd439c895f8e7a) (w 0xa9c40985e29327 0x1f2c22e853b02de 0x1ab434e86970cc6 0x1ad42cc86ab0d62)))) (q (q (q (w 0x168c39987130e5a 0x219c21d873d08e6 0x264c15a82bd0aea 0xef436e87350e72) (w 0xabc1808953074e 0xae401b481387a6 0x1ce439e84730b46 0x15d4433843b0e6a)) (q (w 0x204e409872f07a6 0xe9c4c9c7d70abd 0x20642c8853112a6 0x1cf423985a30056) (w 0x1cfc39a873907a6 0x25a44af499d9026 0x267439788190572 0xf4c39a88130e7e))) (q (q (w 0x110c01b48138e72 0xa9c30f86550cba 0xae448883ad0752 0x144439987130e5a) (w 0x11cc2d18301091e 0x1cbc39a87390e7a 0xabc1e988130846 0xf4e23d845a806f)) (q (w 0x1caa30fc3351145 0x34e08780ff01a6 0x136401588c31145 0x195c3274037806e) (w 0x204e4a080368c9f 0x22ca488c11f07e9 0x25ec39c494186ea 0x25a60bb873492bf)))))) (q (q (q (q (q (w 0x228a4afc95f0e69 0x250c01b499d89b2 0x267e1d980369287 0x136439c82b90d65) (w 0x1cbc2ce83a70e6a 0x1ace409873d133e 0x1cd439782b902ed 0x14a421d873d02ef)) (q (w 0x250c409895309b2 0x254a359c59d0d66 0x13c17e49438766 0x9824cfc4af095a) (w 0x18cc39c46058c0a 0xcb421849a18e6a 0x268e20885908863 0x167c39f89a58a8e))) (q (q (w 0x26a62c8873e934f 0x1cd44d5c2b912d1 0x26be03187fc935b 0x228c19e832d0d7e) (w 0x267c15c843b135a 0x166c39a873d0842 0x1cf44d386b30e5e 0x204c0158037055a)) (q (w 0x26ce13b82949363 0x269c35984231361 0xac01b88130e7a 0x166447983dc806f) (w 0x204e1ba84368d67 0xa1c13848f3886a 0x26d640c85909363 0x69a4dbc2b90649)))) (q (q (q (w 0x10842ce49b984ce 0xab402782fd1377 0x10bc2b3897e937b 0x159c21c49bf92ee) (w 0x219c4df842312fe 0xabc188830f0b2e 0x13c4dc8529137a 0x111429784df095a)) (q (w 0xde0158037107e 0x1cba4dec0a70015 0x10ec39a83511356 0x14844da873f0b42) (w 0x136439c802b006e 0x5de26c81769357 0x1a9c32480ff07b9 0x23e24dfc5990d5e))) (q (q (w 0xf6c1ee853b0202 0x1a9c35186490b0a 0xaf435586af0d5a 0x1cb44b48599056a) (w 0x1ce42d087330e26 0x1cc437c89670e6a 0xd041fb8405082e 0x1cfc25485270876)) (q (w 0xac01b8521136a 0x4064d582af09b2 0x1ca215ac59b0865 0x8e411f82bd8462) (w 0x1aac35686970aca 0xe4c1de86dd0b32 0x10ec0bb82b5074e 0x26d439f85a10a4e))))) (q (q (q (q (w 0x11cc01580370a42 0x40439a84d90e72 0x5de15c862a8203 0x22cc4ba83a70e5e) (w 0x1cfc2d081010e7a 0xd040158521136a 0x136439c8735006e 0xdc1b688be8203)) (q (w 0x166c4c546498b36 0x2bc11b87290c92 0xdc324835d0152 0x15ec47a46498e5e) (w 0xd043f7895f0b32 0x1cd439c873d074e 0x26d4298895e8d5f 0x1cf41d386af0e7e))) (q (q (w 0xc441878977085e 0x166c01584b305ca 0xabc398810109b2 0x1abe01b864906a2) (w 0x1be41fb8341137d 0x19241a882af082e 0x13ca3f7c0370e62 0x1cac199825f0afa)) (q (w 0x1ca447782050d7e 0x1a5c3068565047e 0x1adc35686170cfe 0x1b742cc895f0d56) (w 0x11cc21983a7077a 0x26d44ba873f0e7a 0x166c39a81f10a4a 0x6441a882af0e72)))) (q (q (q (w 0xeec4af873c8afb 0x14ac29882b5074e 0x192435787ef0afa 0x40426c80370056) (w 0x1cd415c89ae8203 0x10bc19b86bf065a 0xe9c315457d880a 0x1cbc15782b90afa)) (q (w 0xd04080835506a6 0x4062cd8735006e 0x15f64c385a30e79 0xac26c87390202) (w 0x1836293899e8203 0x183230bc2470ae1 0x183601b81010056 0x198c1c482d308b5))) (q (q (w 0x1a0c358869d0c7e 0x14ac21d82b90b32 0xabc1b183710c1a 0xd0439987130e5a) (w 0x1cc439a872f006e 0x183605080b885a7 0x25da315c37b1175 0x168c3e5463f8846)) (q (w 0x14fe229853e8c93 0xbca15fc29f057d 0x113c23d42f38542 0x1506229854088f7) (w 0x5ba100c15f0401 0x1144264416f82b6 0xd3e151834e8993 0x5ca0cfc15d033d))))))) (q (q (q (q (q (q (w 0x56c0b8417382b6 0x11060b0844082e3 0x110a21fc161087d 0x57c0ff444382c2) (w 0x198e209843283ff 0x234a341c2a111f1 0xa8c487469d885a 0x16b62d680028d57)) (q (w 0xa2d7c5af0005 0x16ac00145a98b52 0x26e2df809a8007 0x58a2d5c5d102c5) (w 0x17540b145bf8ba6 0x174e2eb81628ba3 0xa9a0b1c5d902c5 0x18a418642a78c3a))) (q (q (w 0x166635b8598861b 0xc3204dc6a70135 0x1a7c32c430d8cae 0x16a635085a88bab) (w 0x196a2dfc6a10b7d 0x1a542ef45d78d2a 0x177e34a866c8bb3 0x1742001c6950005)) (q (w 0x1a5430d45d18d2a 0x174e33e85d28c37 0x16b2153c67d054d 0x195423a45ad8caa) (w 0x170e30a85c288eb 0x178a2e7c6150b9d 0x185430945e38c2a 0x16be30a85ae8c27)))) (q (q (q (w 0x10fa220c2a50881 0xa94221443f854a 0x110622684408887 0x110a21fc44d087d) (w 0xdc44814443889a 0x187618b888c8c2b 0x116a314c3390d39 0x10ec062838f1096)) (q (w 0x267c36e87290572 0x15c42388253048e 0xb4c2cf873d0ada 0xd4c1b683410202) (w 0x1cfc39a83510e5e 0xdc1578371136a 0x187c4d042d38056 0xe9c238856d0e7a))) (q (q (w 0x207c44e838908b6 0xac295843b102e 0xdc16981010682 0x4042ce46558e6a) (w 0xeb41d484748caf 0x1ca232dc3890cb3 0x53419542338466 0x207c3fd83e1071e)) (q (w 0x48c40b89151086 0x148425682e50cdb 0x4041a0802b0caa 0xab41ae80af0e62) (w 0x1cbc15c803705a6 0x195639a86570846 0x19542be861f0e71 0x26ec08082d30056))))) (q (q (q (q (w 0xb0c1ae41018202 0x402161c0af0016 0xb1449442d392f2 0xbf4156835d000e) (w 0xb4c211842112fe 0x20fc26f84ad009e 0xac01b8101088a 0xb4e17589b68203)) (q (w 0x1cbc30fc9150ff6 0x1cd419687370e62 0x1cfc39e89530b3e 0x151c2a2837b085e) (w 0x404223852906ee 0x12e44da873e8cab 0x1cdc23984f3096e 0x187c39b46578202))) (q (q (w 0xabc1a8872f0202 0x13ec39c467d8e6a 0x1cf227dc9a70b46 0xcb433e84fb01ca) (w 0x19541b7836d085e 0x18b2072c731055e 0xcb416944fb9086 0x19f612387288cab)) (q (w 0x14a234ac10512b9 0x167234ec101088e 0x100c48040e581ca 0x40415780e506a6) (w 0xcd432b873881cb 0x1be420b8435065a 0x48c2da880b0d2a 0x2fc4974657922a)))) (q (q (q (w 0x7c41028729047e 0x1a8618b84348d3f 0x195c39f8415136a 0xef436e869f0e56) (w 0xd740f88731118a 0xf8232bc2ad015e 0x1a9e087869f85d6 0x40422386570a55)) (q (w 0x195e34e873501ca 0x105c1ee81050df1 0x195c39e46ad87ee 0x105c32a84348caf) (w 0x1fec40586950df2 0x48a34ac9150246 0xbac47b46af9086 0x31411b87288d63))) (q (q (w 0x2bc3f286610716 0x1cbc1ae86dd0152 0x22cc1d383bb079a 0xab432b869d0682) (w 0x13444da465781ca 0x167c2d1873f0e72 0x1ade46280e48d3b 0x1f2e1ae80af0a55)) (q (w 0x1a7439e86b70776 0xab422386570a52 0x10ca32bc10101ca 0x111c1568867082a) (w 0x139234ec10101ca 0xcd44af47ef866a 0x219c20a8435111b 0x40407282ad088e)))))) (q (q (q (q (q (w 0x1a741d3873d0a62 0x11dc40a469d8cae 0xbc426084949177 0xadc23a86ab02c6) (w 0xd0c11d816d08b2 0xe2c497822b071a 0x17fc1028729018a 0x166439586710cc2)) (q (w 0x1b7434a81230fca 0xe9c1dd83cd0e5e 0x1ccc29781f10d6e 0x1cd422387130e5a) (w 0x1cdc39880e50602 0x1a742a1873f0202 0x24e42c2416d8cae 0x105c15bc6f904fa))) (q (q (w 0x255c2c2469587ee 0x1ade1fb84170d3b 0x9c4137804b0355 0x8da469c62b117f) (w 0x3fc37c42378152 0x2b40d5827491eb 0x1a5439548f78012 0x40440c873f11a6)) (q (w 0x167234ac5250a62 0x1a543f7c42f0fde 0x39432b816d0202 0x16143e283dc91a7) (w 0x48c35188430f8b 0xd0439888f98f9e 0x1ab2481c3f70e7e 0x1cac35b86a30c8e)))) (q (q (q (w 0x1cfc1a087311206 0x1ade48b84f68d5b 0x1fba481c25b0931 0x39446985430d5a) (w 0x5b429285310202 0x1a5421a46ad8cae 0xe9c39e888d02da 0x39432b85310d5a)) (q (w 0x31411b87288d2b 0x1b743f286610716 0xeec1e6872f06ba 0x149435683a70d2a) (w 0x394156816d0682 0x1054423416d8cae 0x167c2d1873f0e72 0x143a34ac0e50e7a))) (q (q (w 0x23142b386ad83da 0xcd421a83350636 0x1cfc2d0873901ca 0x195c0b686950a86) (w 0xfb4187843482db 0x10143f74657880a 0x1a541d381768d2b 0x195c1a083550e5e)) (q (w 0x3940b681010e6a 0xcd42be873882ef 0x5dc21a8657862e 0x396072816d080a) (w 0x1ce40b6c4d11145 0x1a561b788de82ef 0xdc629583710a5d 0x14a416983770285))))) (q (q (q (q (w 0x19b448a83410ff6 0x1fbe15c82eb0d2a 0xfdc20b891d0df1 0x1b72446c4210e62) (w 0x3040b2873d049a 0x117c2af87290176 0xb3c16885cd071a 0x14c4034806d0d56)) (q (w 0x198429482d30656 0xd0434b87fb0fa6 0x19b43e789150fca 0x1ccc3f782af0602) (w 0xae417584470e26 0x1cc439a84230e5e 0x40439b80e50842 0x1cfc2cf873c849b))) (q (q (w 0x9823f7c5470a8a 0x34c39583e11012 0x1cfc2ca82770512 0x34433e48d38b3e) (w 0x234c49e873c91bf 0x7c43f785290682 0x111c157869506e2 0x394210873105d6)) (q (w 0x234e12681010e6e 0x243e19581ef132d 0x193439c87fb0a16 0x166c18d888d0afa) (w 0x1cdc210873105d6 0x108c39782b90202 0x234c32b873501ca 0x5dc4334929849a)))) (q (q (q (w 0x5de15685530b46 0x190428687fb121d 0x1ce421c89990ace 0x1cf42a1873f0b42) (w 0x166c223852902ee 0x1cdc210873105d6 0x108c39782b90202 0x234c32b873501ca)) (q (w 0xf820bbc929049a 0x344087838f0c7a 0x8dc47b87290e56 0x5dc1a0835d015e) (w 0xbac15c88d3055a 0x108c210872f0e62 0x40439b873501ca 0x1f94327891c81cb))) (q (q (w 0x93626d859c82ef 0x2204469c90b0e72 0x10ec39f82eb122a 0x104434a87370e62) (w 0x4440cf490f8806 0x268c469873e8223 0x24544408495096e 0x1cc449382eb0876)) (q (w 0xabc48787371202 0x141a0cfc10101ca 0x220448a48d389aa 0x24a639b87391216) (w 0x67c294890f124d 0x67e08082af01ca 0x20c42f281110b49 0xacc0d8830b08ea))))))))) (q (q (q (q (q (q (q (q (w 0xf6c1f0803b0576 0xc9c19284950936 0x1f943fd88810c9e 0x1c4c3968733122a) (w 0x134c4d1411185d6 0xe408485ac8617 0xc941f0865d0576 0x1fec3278441064e)) (q (w 0x1cb448a87e50222 0x1cdc28882eb0e26 0xcb4397836308aa 0xdb4398890f085e) (w 0x67c1a0835306a2 0xe608080e5055e 0x4142c3880f07bd 0x24aa0cfc27d07fe))) (q (q (w 0x201421d83250562 0xe5a2f2c7e51252 0xacc34443978a8a 0x265c193490f8576) (w 0x24f6196833d124f 0x10ec48e86731215 0xfdc20986950df2 0x50c2f2495785d6)) (q (w 0xabc072873912ae 0x108439882eb0b36 0x179608087370072 0xfdc20981770df1) (w 0x25761ff891c92af 0x1f94402893d0871 0xbac15785e512ae 0x1cdc01c84210e62)))) (q (q (q (w 0xd0434245e58202 0x19c41f084950d0b 0x34c25b81231086 0x20642a385951346) (w 0xbac15785e50e7e 0x1cdc01c84210e62 0x15fc1ef45e58202 0x268c08782610e7e)) (q (w 0x125410284b70e56 0x202c42186710e52 0x10ec0f8812312aa 0x14a429686dd0e7a) (w 0xdb41e288a906ee 0x1cbc39882eb0bca 0xabc01c84230842 0x231401cc1010e6e))) (q (q (w 0x1796357888c8aff 0x260a446c3ff02ed 0x242c27989578876 0x18b442086710cfe) (w 0xcdc21c48418972 0x210419380630d7e 0xe407285e50286 0x15fc17584230b36)) (q (w 0xd72420c1010e6e 0x179439b49678152 0x210439c83350872 0x15fe08080390afe) (w 0x1b4034808f0b59 0x219c32e832706ba 0x10ec2208417132a 0x1f9449486f9100a))))) (q (q (q (q (w 0x1444389872d111a 0xbac2ba83d1055a 0x16bc32f45e58e6e 0x24c419348418882) (w 0x23ba4bbc06312d3 0x25dc35f4983882e 0x1be420b89951306 0x17941de86dd02a2)) (q (w 0x1afa2f2c73705d6 0x1be44c1897782aa 0x17941e686dd02a2 0xa5c13b85868bcb) (w 0x24bc0918239105e 0x7c41028729018a 0x39422a85e4930f 0x1796080857f0072))) (q (q (w 0x19b23f5c3410fd5 0x219c49583410562 0x1cbc2ba89290876 0x24a24c5c73705d6) (w 0x265e2b5897f0876 0x53c4cc832109ed 0x1f3c2db86610cfe 0xf3436e80c10fca)) (q (w 0x75c143872b021e 0xbac4cb829b052e 0x1ce425c888d0df2 0xab42cd898b0e6e) (w 0x15fc08080e50072 0xc862f284230e5e 0x1796190824d01c9 0x14b24c5c24f052d)))) (q (q (q (w 0xf840f889978682 0x1cac2a8810f04c2 0x210c4c58277050e 0x26661e781231016) (w 0x7bc4d0c9770db9 0xbac4cc890d079a 0x15d42bf888d0df2 0x108c01c8335055a)) (q (w 0x1cdc07283210bca 0x18c19343218202 0x1afc3f282eb100a 0x10d439b832d066e) (w 0x1cfc01c84150202 0x1a84051457f8642 0x1a8611f87d08bcb 0x22361968337124d))) (q (q (w 0xd9c10981971029 0xf8423c826104c6 0x1f442af872b07be 0x14c413b828901a6) (w 0x1cb439989b50b2e 0xbac20a83010e26 0x48c421880b0e7a 0xc8439f87cf0d2e)) (q (w 0x249e08087370072 0x236c2e680d70e51 0x125421d892b0562 0xe9c1e78927096e) (w 0x1cbc2cd82ad01ca 0x108c091867105d6 0x40439b857f0072 0x241c28349278e72)))))) (q (q (q (q (q (w 0xe9c49384d1136a 0x1cf42cd84150872 0x201444687cf0d2e 0xbac190873f0fca) (w 0xe42bf81010e6e 0xa340a886f88aff 0x10e41e686dd111b 0x150c2ca8317120f)) (q (w 0xe420a857f0146 0xa2a190c3210e7e 0xa2e39b87390972 0x1be22bfc47d123d) (w 0x266608d892782a6 0x165a4d1c6710929 0x8e44d949a78512 0x14ec3e885831357))) (q (q (w 0x16c40b183c70cb2 0x13cc0eb81dd08f2 0x20bc25c85f309ee 0x7763e7867f0246) (w 0x884049821303fd 0x1f94330838b0fa2 0x26be1d388c48be7 0x98c13081970be5)) (q (w 0x26d42cb853104ee 0x202c4d781dd0e7e 0x1ccc4cc872b0246 0x1cdc28887130e5a) (w 0x101421083010202 0x3ec01c83210e62 0x12e435b41978d7e 0xd540cb872e83bb)))) (q (q (q (w 0xfb41f987390682 0xcdc1878317066a 0x1cc42028421065a 0x65e39e80390642) (w 0x1cc420284210869 0x65e0cb80390642 0x1b74062867d0535 0x23141d383cd0716)) (q (w 0x19fc33084f703ae 0xd0425c87cf0fca 0xc3c19a83ed0e72 0x10842028737065a) (w 0x1cfc2028421086a 0x1ade18783ec8be7 0x1014210863f06aa 0x1cbc2f285f29333))) (q (q (w 0x108420281971332 0xe408083210e62 0x1ce41cb873c8073 0x104439f85a10b3e) (w 0xf0c1cb419786ea 0x167c39c873d0643 0x54c35f45e58b42 0x244c21c833d0be7)) (q (w 0xa3437c888d0dba 0x65c2ca81010616 0xabc2f2873f0fde 0x1cf20cbc0e50072) (w 0x1ce42cf84db0afe 0xc6c40c857d0e7e 0x65c32b80e50202 0x195c21a81018072))))) (q (q (q (q (w 0x141a2bec039032e 0x1cfc39c84d10902 0x195c072859f0b46 0x15f42cd8039032e) (w 0x150c48385948aff 0x65c32b85a10e7e 0x15fc39e81010072 0xf340aa86dc8bcb)) (q (w 0x24340f786bf0872 0x15fc39e85e50e72 0x65c32b80e50afa 0x3e201cc1010072) (w 0x1602041c29b0106 0x10f425c85190b76 0x8e404140e58a66 0x1a5c1d885610dba))) (q (q (w 0x11cc19f87cf12be 0x20e29987350e72 0xdd404189530e5d 0x104439f836f06fa) (w 0x10a401c873b055e 0x75c13b82988107 0x65e25b899e8203 0x18ba2bec4b90e6e)) (q (w 0x10f432a85190d1a 0xd242ce84d90e6e 0xe439d89530e5e 0xac4192457f8e6a) (w 0xdbc1ba857e8b77 0x1cfc01c873b0a66 0x1cf404184290822 0x20e15784030e62)))) (q (q (q (w 0x16022bfc813055d 0x267c35185e5896e 0x3941ee87370c8e 0x108c397834901fe) (w 0x1be41fb857f0b36 0x14cc20187310826 0xabc208873f0e76 0x1cd439c80390892)) (q (w 0x160440783dc81cb 0x1cbc25b834901fe 0x14cc2cd84231146 0x15fe01c873b0e7a) (w 0x3041ee863d0715 0x10da31ec3490762 0x1cfc20986f90afe 0xfdc20187310822))) (q (q (w 0xabc1ba873d01ca 0x203c1ed40838106 0x1cdc25c82eb0b02 0xc92072c59d09be) (w 0x12e41758581107a 0x15fc4bc87368aff 0xd24397839b0562 0xcb439f83f701ca)) (q (w 0x1cc41b783750852 0x1cec39e85330806 0xabc208873f0072 0x1cda072c7390106) (w 0x10ec2be457f933e 0x1a3435185190b02 0x3fc1ee864b0c8e 0x166c211872f0692))))))) (q (q (q (q (q (q (w 0xdd41fb80e5086e 0x100c39884130df2 0xe439d873d0a66 0x1ce415784110e7e) (w 0x160421d819681cb 0x191c34686a30a32 0xa5a2bec3dd0c96 0xd244df46558472)) (q (w 0x934211872f0caf 0x1be41fb808301ca 0xabc20187310826 0x18b2041c0390e76) (w 0x12e416982eb1346 0x1cc44cf8737087a 0xabc1bd894081cb 0x193c33340838106))) (q (q (w 0xbac15c845b07b6 0x18b60eb896085a7 0xa62333c0830865 0x1fbe14381410102) (w 0x23e434581f10a39 0x43c395880f8246 0xf44333859b0afa 0xe439d85330692)) (q (w 0x112426b899e9027 0x1974158865a907b 0x146421d843f1256 0x48c3f2868b0cc2) (w 0x10cc2cd883d08aa 0x1cfc299881307fa 0x1cf4041872d0e66 0x1cec1a4848f07a2)))) (q (q (q (w 0xd24359465b8072 0x1be41bf813e9027 0x3ec06980ff0b2a 0xa6425b8896827f) (w 0x13da41ec2890b2e 0x12dc122888d8d0e 0x6440fd84b10e52 0x20f4395826304c2)) (q (w 0x20f609681510dba 0x186c1d682b30711 0x20f417384010ca6 0x210c33083e105ca) (w 0x48c3f2867f1016 0xcb409f88130f9e 0xd8c39687330872 0x199c2cd85750692))) (q (q (w 0x1cf404182af0cb6 0x100601c873b0e72 0x20c30dc4230865 0xe6a200c4010e5e) (w 0x24ac39a46538b76 0x19b421e82b10cb7 0x1cbc1a482eb0222 0x10e42cd8423065a)) (q (w 0x20c15783630866 0xe422587370e76 0x8e414a44018802 0x19841c5466783ae) (w 0x23e606087e5107b 0x243636e8907874e 0xecc3978349078a 0x100401c873b055e))))) (q (q (q (q (w 0x39607287348803 0xaec4a0c2b30d05 0x10ec248857e9333 0x160c28c893d096e) (w 0x1f94351868b100a 0x124629987cf0246 0x1cfa2bfc28d124d 0xf4413b857f0922)) (q (w 0xd2419e86bf0b36 0x10cc21c84230e5e 0x262c01c873b0106 0xcf435f81550dba) (w 0x100439e80830872 0x14644ab855e8803 0x1cbc1a489068923 0xf1436e80390e76))) (q (q (w 0x100615784010766 0x1902483c0c10715 0x10f41c484951102 0x249e1a482eb0572) (w 0xe7c4ad80a50015 0xfb41f8804d014b 0x268e210843292af 0xae432d49af8106)) (q (w 0x26bc398465b8562 0x201449e49af8802 0x25e44af493d8fca 0x4c42e49b38a66) (w 0x7f40fb81af0076 0x9841318327064a 0x19fc2dc880509ee 0x1cac3e785990fca)))) (q (q (q (w 0x164413b8289096e 0x1ccc4d9873f11c6 0x1ce421087130e5a 0xfb41728901132a) (w 0xee21083f101f6 0x13644dd4995874e 0x26544dbc4211202 0x1cc44d7836d06ee)) (q (w 0x1cf404182af0802 0x196a200c0390e76 0x2f434149958876 0x130c40a40bd8566) (w 0x75c27c49af898a 0x159411c85590536 0x1a5c2af867f0d2e 0x26fe13b82969377))) (q (q (w 0x14c445949c18b06 0x10ec34689c38a32 0x271642b899f102e 0x9442b985050535) (w 0xae43fe49c5938a 0x10e42cd89c4938f 0x1cbc21087310692 0x10cc01c873b0846)) (q (w 0xabc20083c30106 0x12dc4b849c58aea 0x15b42c8873908e2 0x271439f854910f6) (w 0xf0c0418439065a 0x13ca43dc2af0802 0x4fc238873f0972 0xac439a83e108ce)))))) (q (q (q (q (q (w 0x10f433f864f0e72 0x1f3c3f2893d0cda 0x1cdc22582eb0222 0x1cbc398834910f6) (w 0x166c2118421065a 0xe439d84330872 0x10041e1808306c6 0x9dc4c54083855e)) (q (w 0x1b7432386a30b0a 0x3fc299863d07ba 0x105c40c86f90e7e 0x1cec1a4808307ee) (w 0xffc1ee41118072 0x14cc4d4413f81fe 0x2654194463d8a62 0x1f9434688050a32))) (q (q (w 0x1afc031863d102e 0x10e41968337062e 0x108c39783490222 0x1cf404188c50b36) (w 0x8da088c0390e76 0x210c48e4237815e 0x1cc231ec1230e6e 0x7c413841118222)) (q (w 0x1a3c1ed464781f6 0x21ee12282968d1f 0xe9249ec1d70531 0x26fc2c249958042) (w 0x23c441782391353 0xe9c1fb85330246 0x1cdc25c89c0938b 0x20bc4d9c2391366)))) (q (q (q (w 0xcd439c812311e2 0x271429983a7086a 0x270601c873b0106 0x205c346869b0921) (w 0x11c44c9495f92be 0x264e29984cd0a0e 0x1a6c15c84910e69 0xbac40b866d0d1a)) (q (w 0xd244af89930e6e 0x166c211842b0e5e 0x14cc1d380831382 0x124639e80390e76) (w 0x166c40f865b0711 0xc5c2258435102e 0x20c20a8039099e 0x15362a685908cb7))) (q (q (w 0x108c39783490cb5 0xe439d8317086a 0xab42a68083082a 0x1cfc04184150072) (w 0x4441d387310922 0x196e02f832a8923 0x106e20d841d055d 0xd04358441d8b2e)) (q (w 0x34c20e86f892bf 0x52419340d381fe 0x27061a083da883b 0x271625682e507b5) (w 0xdc22284df0682 0x23461ba88d09393 0x14cc1d049cb8a9a 0x273e25c8580939b))))) (q (q (q (q (w 0xd824e8c3410735 0x2a61d1839b0152 0x262a4e9c1ef0531 0xb0423349d5851a) (w 0x2766154899e93af 0x276e28582dd0a11 0x27223e3c4df0f8d 0xf4426f844513b2)) (q (w 0x27660f7850c9393 0x12b24eec44510cd 0x278626f89df888a 0x157c2b2821b0a7d) (w 0x26fe11c89be8a7f 0xc0e18383030649 0xc9401e800f0b5d 0x1fac3e343078652))) (q (q (w 0xaac23f88d313ba 0xd3a3f5c4db0552 0x278e1c4838d012a 0x119c34884710a7d) (w 0x10ec39a84410baa 0xd3c18386388a7f 0x2561c4838d012a 0xa9a348c323029d)) (q (w 0xd0431b80370592 0x1cb4399838913c6 0x88415e42a78e76 0x8e405d851d03e2) (w 0x18de32e843e857b 0xa6a4f1c4250b39 0xf417949e583de 0x1fca179c329064a)))) (q (q (q (w 0xd544ab47f389b2 0x177c33c4957884a 0xaf615e838a8bbf 0xda33cc2c10735) (w 0x219a01bc9dd0556 0x14cc4e749e78d2a 0xac15484d6939f 0x11a2015c4df13be)) (q (w 0x9ca4f4c46f05b2 0x1a434449eb8512 0x277c188899e93db 0x83c13a49ef888a) (w 0xb6c17087f293e3 0xfcc056835e93e7 0x101417a898f13eb 0xea4fbc421055a))) (q (q (w 0x160a01dc73d136e 0x19642d884c304f6 0x10fc0fb865d0cbe 0xae41c285190a3a) (w 0x1ccc1d38431064a 0xec29987130e5a 0x1f94346882f100a 0x26dc39c88170246)) (q (w 0x1cf439783ed05ca 0xada01dc421091e 0x1cf429983f70812 0xd7c05687f4856f) (w 0x152c15b803b0863 0x1cec4fb84010556 0xe9c4c9403b8e7e 0x1cf426c83350222)))))))) (q (q (q (q (q (q (w 0x230c21a41118106 0x152e4678490856f 0xe9c1e588f90db9 0xae4067838e91f3) (w 0xf8421f81fd0d06 0x1a3442185190a3a 0x197440b8123103e 0x15f41fe83f908ea)) (q (w 0x124415482c9021e 0x1cb4399854b0b36 0x1cfc299848f0e26 0x1cf439787310692) (w 0xf7412c85848a97 0x1a34421882f0a3a 0x152c1fb88170246 0x1cbc01d87310692))) (q (q (w 0x1cf439f873b0a66 0xd1415e85348077 0x152e21088468a6b 0x100448082ab0861) (w 0xfb2200c4210a96 0xc3c08b82ad06be 0x233c21a87f50106 0x12e42c1827d0df2)) (q (w 0x1cec29984010e72 0x1cdc091882f0e7a 0x102434e44018842 0x1cec299840107ee) (w 0x1006091882f0e7a 0x100439883490d4d 0xec39b81231086 0xee39f873b0e5e)))) (q (q (q (w 0x1caa200c8970531 0x3ec092403b8076 0x1582092c3f10a5a 0xaac15b454b89d6) (w 0x1a7646780388afb 0xb8421b48978842 0x20bc2c384b70a0e 0x9f421084d90246)) (q (w 0x264e01c82ab1186 0x12fc29e853b1029 0x20bc2c385850982 0x1ccc4c987370246) (w 0xb2439e87130e5a 0x1be413e83f70072 0x1cfc01d88970812 0x25e44d649938e56))) (q (q (w 0x14ec23a865d0886 0x20bc2c385850986 0x1ce4145848f0246 0x102437c827d1326) (w 0x1ccc210889707ee 0x1cbc39f873d0e5a 0xe416485110e56 0x5f428648978076)) (q (w 0x1364222847f13d2 0xe9c1e589909327 0xbb448c86aa9323 0x24661ef83dd05ce) (w 0x210c4c8843907ee 0x205c09187df103e 0x264c39a82b90b32 0x1cbc3898733021e))))) (q (q (q (q (w 0x225c39882c90e56 0xec01c82ab1186 0x1fac223886693f3 0x1ac41a08437074e) (w 0x1cc4397857d07ee 0xe415588c3112e 0x1cdc40b881f0076 0xd0443349fb93f2)) (q (w 0x43c22383e113fb 0x27ec2cd88d308fe 0x1cdc17581231086 0xaa439588c313f2) (w 0x1cc401d80390556 0xb944e049f9912e 0x27ee01580371383 0xe241ed82e70cb1))) (q (q (w 0x110c32e88670682 0x1cd44d682b90876 0x1cb4399848f13f6 0xaac288872f0e7a) (w 0x225c398803b0072 0x48c4218817103e 0x240c1ef49ff93f2 0x1cdc14582eb0972)) (q (w 0x1cc4395873f13fe 0x48c3388843112e 0xd72481c9f90e72 0xac01b82fd0012) (w 0x1cf42478443135a 0xaac15485110e5e 0xfe423a865d13f2 0x240c1fe872d0e66)))) (q (q (q (w 0xb2444b87310e7e 0x27f201bc03b0072 0x242c1f089038876 0xdc39b810f05d6) (w 0x1ce409188430ce2 0xaac44b873113f2 0x1cfc395803b0072 0x1cec4fb8110806f)) (q (w 0x211c041403b8106 0x1cc41a486b08223 0x1cdc08883f7080a 0x1cec39780830076) (w 0xaa421889b68077 0xfdc40741118556 0xe9c11c87d08863 0x161413b8437052e))) (q (q (w 0x14cc08883f7108f 0xec19c873d0e76 0x446091882f0e7e 0xd2435883f70af9) (w 0x186439b81110e62 0x1cec397873f0076 0x44621084908077 0x10e22bec0cf0d05)) (q (w 0x44419c88f90862 0xec21087310692 0x1cfc39e873b0a66 0xe2201dc0370e5e) (w 0x111c15c88670682 0x1cbc1d387eb0e6a 0x205c40f84370556 0xec01c83390c32)))))) (q (q (q (q (q (w 0x8142a8852c8863 0x17341c487290682 0x4242be47eb8e5e 0x15f61ee838f07b6) (w 0x11c42ab85e50a0d 0xd04433843b08b6 0xfdc3f583a90afa 0x210c41789910872)) (q (w 0x205c091881f113a 0x1c4c39987350572 0xdc397873f0e7a 0xe419c82c90556) (w 0x1084398859b0076 0x264c46945578862 0x10c42cd855708fe 0xec01c82a90672))) (q (q (w 0xfcc08e835e8077 0x101421a830f07da 0xdc2488083055a 0x155e05788f68863) (w 0x58c4d786590a69 0x1be40db827f0986 0xfdc20485850b02 0x1c4c3968733119e)) (q (w 0x1a3440f87390e5e 0x48c41788170d36 0xb2439f873b0a66 0xe9c15e88f08a6b) (w 0x14cc40b868d103e 0x233c1fb87c4857b 0x1cc41a4851d03e2 0xdc39784310a6a)))) (q (q (q (w 0x20bc42188170d1a 0x1cec299803b0246 0x1a74218c73d0e7e 0x48c41788468a6b) (w 0x179615c838c8afb 0x12e413b8987117d 0x1a7639c87370516 0xae4153832f0129)) (q (w 0x167434e84df0e6a 0xf2c36e857d0a76 0x1c4c3968437074e 0xdc397873f0e7a) (w 0x1f944028817103e 0xe4288803b0e72 0x14d41e883f70862 0x12e413b8400812b))) (q (q (w 0x16d439c87370516 0xc1432c428b922a 0xc9427989bb0cba 0x26b415c84730886) (w 0xa2c24787c70e6a 0x25419682dd05aa 0x1cfc39e872d0e66 0x1f9440287cf0e5e)) (q (w 0xec39c89150b6a 0xfdc21880390a22 0x1f1c39a40958a6a 0x1b74239869d054f) (w 0xf2c16b82e10aca 0x205c34d8739074e 0x27243e444018072 0xcb442b828b09f2))))) (q (q (q (w 0x75c11c8401086e 0x1cf41438299052e 0x210c01b872f0e7e 0x1ce448a85b50246) (w 0x14d420f83f70076 0x10c401c82a90556 0x242a04ac0950e62 0x19c417586b11206)) (q (w 0xd24407428b8246 0x119c07244018a66 0xcb416e82d510ae 0x146415e843b0872) (w 0x1ce439f85330692 0xaa439888170d1a 0x10ec341890a81cb 0x119c1a1834b0e6e))) (q (q (w 0x30439a838b0f8e 0x264436e82b90576 0xe9c1e582d705c2 0xaf616487130e66) (w 0xbac15c82a70e6d 0x1afc03183270652 0xcb419d82dd05aa 0x1cec15e84390863)) (q (w 0x1cbc39f873d01ca 0x48c3388817103e 0xec39c87e5100a 0x108439881110b36) (w 0xe5812a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(19,71939646596776410226426055),(21,623995230898868875571689275438),(25,116561923940489),(27,76171477184654784460750894),(28,133604085973038),(29,76171477306267367562543150),(34,792727552393306248),(35,2809984),(65,918844286824349742),(74,76171477220698974642503726),(77,126033542186047456325828627),(81,1139547611231781084),(82,8191327264458147061898),(84,73148203422957272563351750),(94,16617195862012337758505627821839409158),(105,76473265854643675301527579),(107,12282175623),(109,76171108353380844201148551),(114,76171477211691775387762734),(128,499761),(136,9150589473239681990702),(145,3408000),(146,6369280803736230665563365718851643),(159,1558314196654506013),(161,14765719633),(177,1819509228529090594),(182,1139543212849496269),(183,1324087980348203014),(184,1324114368627269638),(185,1324114369164140550),(187,576519582350270493),(189,1022387491137445958),(203,8781708649257623978093),(207,38690238400125353480118301),(234,130853629149326),(238,4722929494952654798896),(255,34458075451054643992690706),(256,11289920815357093109778),(281,55617155526880787331203118),(283,14161469587),(292,12550865053),(294,16175128798),(310,1121522765482574024),(325,41875712506509492494798945217038483547),(339,73450914556247342731542574),(346,16040820952),(347,132506051117268),(351,12027736550504451858438),(353,69823509818040105039192202),(361,264950604278852041718247383122),(377,100957481266341228285886534),(385,183624683593798),(387,1012735900393173226457181380626),(389,9335151511563212071116),(390,129661279064764051601571852),(399,12282380454),(400,1121529914053157077),(423,12470512453668838203410),(440,133605831123122),(459,9187573055923462799573),(464,576529479565672540),(475,119311441690777),(480,3481903),(483,15052993570294320398402),(489,7302553858654636807934968194465862),(499,8154447284909110681770),(512,463028264931190908156256149591),(517,139103053766856),(525,139103053611165),(526,183623811153947),(536,827017396197819954354291662894),(543,194620672491619),(544,194621209362531),(545,194621209395299),(570,14942313105852063088706),(573,1621361844068098120),(584,9150566955241545138222),(593,576509136654090262),(611,13429788191944845393964),(612,13429788193594314162220),(637,2842959),(671,34347942535487391628687496273904391992810331078702),(672,13724936103172250435636),(677,930969599633468180381940777009),(678,9335169527061367455956),(683,1053958323832209555),(703,1139514621250879505),(716,3539072),(722,14351864145614343323654),(723,3121521),(724,14499438098204019736582),(725,1747451634491162658),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226665943074),(729,3449143),(730,3481969),(731,3514655),(732,3547451),(733,183631797157962),(735,1769969632628015138),(737,3350811),(741,1441929),(742,576509136654090295),(743,3350817),(744,1787984031137497122),(745,1805998429646979106),(746,3187043),(747,3252579),(748,3252519),(749,8191345281051921670291),(751,2990441),(753,3350823),(754,1540287703315832854),(755,1661854653933240334),(758,2482304),(760,11179303431549678649392),(761,95667175669789),(764,1400645325454360590),(767,3547447),(770,576493741612089370),(774,116560246309013),(777,3350845),(778,136355885244595),(779,136905573990583),(780,16175161566),(781,14765719767),(782,130307833077937),(783,4722848424660730306640),(784,1540287703315832914),(788,1139543212916678865),(789,136355885326525),(790,466993),(792,136901480038566),(793,13208413754460270772294),(795,222108463186019),(797,136905506873557),(798,70728580490904793589858333),(799,136903963369680),(801,576527279736946744),(803,103366642786331),(804,13872496542763753201752),(807,3514715),(809,100953497265085994234413130),(810,1540153),(811,4722884447410435317789),(812,122408203798455938494070850),(813,183628039012422),(816,3514711),(817,122060287942813),(818,851280397145038994),(819,12616933425),(822,4722776358269995270214),(824,3416427),(825,2974043),(828,8523395679932775022793),(830,1121498023718207534),(832,14020628948305098670140),(833,247615514018863101733507317766),(834,134156726853715),(835,1507377),(836,2028448957264014187361744988487686),(837,3416435),(838,3449203),(839,35063091961364546388115530),(840,1288070729878945814),(842,133605831188693),(845,3449209),(847,1558304301049856026),(848,4722911482202137485337),(850,157231907782663),(851,1558304301049856059),(853,2028466291749516060052333485178886),(854,132506990739664),(855,2842752),(856,576519582350270546),(857,576511335945879578),(858,4722911475605067718681),(859,8191345281055680241869),(991,8966117539351138853062),(992,119311240405196),(993,16711606425),(995,1094503917638443206),(997,73753441132045579415355603),(998,1035947773545725979),(999,3383424),(1000,576527280542253112),(1001,3481959),(1002,16040878255),(1003,3088512),(1004,119311240405195),(1005,3023183),(1006,576522881690370096),(1007,3547423),(1008,11142297321521979711530),(1009,1094478076094898346),(1010,3506304),(1011,2351232),(1012,2547840),(1014,11142315338119512449038),(1015,8117508747569197695121),(1016,999917328803635350),(1017,1139543212648366288),(1018,14765744282),(1019,103914385932346),(1020,118757524668552),(1021,3481935),(1022,70374113460238),(1023,93693927983656080322551830),(1024,1974456),(1025,132506051084489),(1026,3514703),(1027,2744623),(1028,2842939),(1029,3416379),(1030,2580767),(1032,138550948855964),(1033,4722884447410435317786),(1034,247613398103517356856889933858),(1035,3440768),(1036,16980353224),(1037,2810167),(1038,1139531116812337362),(1039,3449175),(1040,3383639),(1041,1400667868462891030),(1042,576487143736918030),(1043,3547439),(1044,2810191),(1045,1508754259519782934),(1046,9335052420824927125704),(1047,3416445),(1048,14315123807345938333762),(1049,1139547611231617208),(1050,1071985919098437707),(1051,8781713157803979792559),(1052,2580791),(1053,1139547611231699122),(1054,1932092624492707862),(1055,1094504467595583658),(1056,282281160218219458583758716934),(1057,3416411),(1058,1139547611231748312),(1060,9187528005075795230806),(1061,2941271),(1062,1135039057694302232),(1063,121508719681685),(1064,130853629116558),(1065,576517383058546710),(1066,1085498366644265136),(1067,138554573168849),(1068,3383667),(1069,8486484158686758821927),(1070,247607957051759257103510880262),(1071,13873000952519625441336),(1072,11142315338119445266446),(1073,13651153631026661179442),(1074,9150422825756194070571),(1075,9298276039463033012434),(1076,13208332681418425950255),(1077,1071985919098314891),(1078,1071985919097937963),(1079,14020592919508079771708),(1080,1661854653933207566),(1081,113643749955255696299327544),(1082,9335137999664885547178),(1083,1666466560019808306),(1084,139102985822269),(1085,12617965721),(1086,8191345281055680061587),(1087,1400652473420890154),(1088,3481963),(1089,9335124487216131842250),(1090,11585073225236054728730),(1091,13355929156954310008879),(1092,12617965744),(1093,79724123619464),(1094,13577632370957994524752),(1095,139102986403949),(1096,1950091627960090666),(1097,8892402629997193986249),(1098,11437445227251558137903),(1100,114852675792884724251983932),(1101,111225898334040836727767088),(1102,3449191),(1103,121510733447368),(1104,121510599164104),(1105,132507124990160),(1106,134704738697416),(1107,14564384972),(1108,16711885004),(1109,121510196510920),(1110,9298280542513307254996),(1111,14832853192),(1112,113643749955257344492765209),(1113,16712106200),(1114,1914089222441615402),(1115,1418660274055233550),(1116,2028404386284037923462672724082694),(1117,20106703344301110340738612848971055138),(1118,8154442781860312883387),(1119,1053945679448522926),(1120,188),(1121,16174973137),(1122,14899937485),(1123,1117014767741542552),(1124,76473413581743949532987592),(1125,576493741612023834),(1126,1540279),(1127,14899970249),(1128,139104060383445),(1129,76171219038350535755956428),(1130,128108004573385),(1131,8043744272225300602907),(1132,136905573990601),(1133,119311374540934),(1134,9335110969269954388122),(1135,9187311810301770711063),(1136,8966135555399117086874),(1137,139104597270716),(1138,136905573982409),(1139,819750799357165583),(1140,999919527894032538),(1141,1094498968359362743),(1142,2842911),(1143,122060556312721),(1144,4722929499351238246456),(1145,14899912912),(1146,783712103176716315),(1149,1071983718934585510),(1150,1099011915513651410),(1151,1121518367436062870),(1152,8634076146574324023500),(1154,138554371817693),(1155,1540279456911474713),(1156,132507124990184),(1157,13356005721448725102666),(1158,65590645865648801595408430),(1159,2028456387322249135360833805762570),(1160,8191340772507713495179),(1161,14564294809),(1162,3473536),(1163,3022976),(1164,7018421854792489305353682847809562),(1165,1085498366040080489),(1166,1558304301117038621),(1167,76171219038350535756062928),(1168,3948044635120968810538),(1169,85772107710481),(1170,85772108693528),(1171,34760602292582301121052759),(1172,594281947437473454887581335598),(1173,130857387704518),(1174,1121527164602958040),(1175,576491542320398358),(1176,2744448),(1177,70373710807054),(1178,16980050077),(1179,1085498367583994022),(1180,3121280),(1181,1507473),(1182,1540145),(1183,576529479565672508),(1184,2028466291749552949036331521163270),(1185,8486502191235465887944),(1186,1499312),(1187,1974455),(1188,134705074340053),(1189,1414180314733232170),(1190,183632468197446),(1191,576493191252230170),(1192,1441945),(1193,8486502191785355919560),(1194,4722911466257004249113),(1195,1094495670428696791),(1196,4722929492202868924445),(1197,999917878962176135),(1198,1558314197728321565),(1199,950329897300754523),(1200,1441849),(1201,1908912),(1202,1974460),(1203,981902380739747991),(1204,70374113493006),(1205,1950088878576943126),(1206,136904768684215),(1207,16712106216),(1208,576522881959002192),(1209,16712007896),(1210,16712106199),(1211,95667175669785),(1212,15772475614),(1213,4722911482203815600216),(1214,783709903885025303),(1215,8781695141208057888968),(1216,1396163716999209010),(1217,122059549286545),(1218,1414180314800414762),(1220,14899871833),(1221,1540249),(1222,1612413468148555846),(1223,1058467972921311437),(1224,103371164369297972834910254),(1226,8191322758105713991815),(1227,134156727500883),(1228,247615514129584100224161562642),(1229,1558296054712582203),(1230,132506990764240),(1231,8781713157805590659276),(1232,95667713343534),(1233,14765744344),(1234,139104530301141),(1235,139104060407995),(1236,14020354228727829135452),(1237,11811659833),(1238,594280738511653838059383480366),(1239,2535581007852255610590876081225762),(1240,102816283861146),(1241,34713340278232423113274127390438114000871941939246),(1242,139104597409992),(1244,851278747542053002),(1246,98416425255046),(1247,499769),(1248,1558361483170775131),(1249,13651712129607257571410),(1250,856726446979671893620418109522),(1251,576517382991380494),(1252,7018315433057865028904292325220398),(1253,9335169527061367455961),(1254,4722929499351238410332),(1255,940873120095347694268727517276),(1256,999917878962077779),(1257,16174776465),(1258,16979828889),(1259,8781695141208057897161),(1260,1085498367650955409),(1261,1085498367919333552),(1262,76171477315286115515269330),(1263,8966189606292300816586),(1264,1094504467595583690),(1265,15973703895),(1266,16174743697),(1267,9298276039463033086162),(1268,1071983720075436198),(1269,139100771664026),(1270,2028448957264014187361744988528646),(1271,73451025254746528289628378),(1272,8929066404872709161106),(1273,1139543212648243401),(1274,599230082514666463382942146762),(1275,1090000317138518221),(1277,470992671531085351392234073580056909406254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573877,get4 s2573877 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573877 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc21d819709e9 0x1cdc4fd8735135a 0xa6439d81d70516 0x3941fb88bd0802) (w 0xdc397873f0e7a 0x24542da81231086 0x1cc42cd803b0e72 0x44415582a90842)) (q (w 0x213c07c4037812a 0x13ca01dc29701ee 0x10ca04ac32f0986 0x39621182b70766) (w 0x65e15582d50151 0x1244145c3b91005 0xb0405442bd8846 0x65c21b44018556))) (q (q (w 0x136c23f88d28a6b 0xd0428e457d8552 0x39401b469d87e2 0x1f1420282bc8f8b) (w 0x108c14580370106 0x26cc478428b806e 0x14cc2118433074e 0xdc091882f0e72)) (q (w 0xa2c39f873b0e7a 0xaf42028490857b 0x10fc28c44918106 0x16c423983650cbe) (w 0x8e427c88f1135e 0xa6414b832d03ae 0x205c3468533086e 0x9fc26289150b6a)))) (q (q (q (w 0x1cb439984090df2 0xee416484230e26 0x273c2c080370922 0xaf41fb858504ee) (w 0xa2c39c8123105e 0x1cfc39d873d0a66 0x108c24883b90a6a 0x22f414c428b806e)) (q (w 0x13e40eb810f0e56 0x245442185b507ba 0x1cc41fb84730246 0x1f1c3588736857b) (w 0xd5439882bd0e6a 0xb7416a839b0682 0x10dc1fb8739065a 0x108c39e84331006))) (q (q (w 0xe41dc82ab0552 0x153201bc0370516 0x10d40418317055a 0x27cc401428b919e) (w 0x1cbc1dc85348923 0x101c37c87310cae 0xa2c1fb88190832 0x1532145c73b006e)) (q (w 0x11fc224465789a2 0x132c26c87f3133e 0x1cd417084668f8b 0xfdc15882b90872) (w 0x112c17586b10cda 0x166c19c87c50e6e 0xd2401b81110552 0x108439884230e5e))))) (q (q (q (q (w 0x23ea3e2c73b0516 0x75c39a829b02fe 0xcb427984f708e6 0xf2c4be838a8f93) (w 0x12dc3e447eb874e 0xaac39e854d0872 0x106447a83dc8f93 0x16d43f587c907ee)) (q (w 0x1f9448a86610c9e 0x4442cd87c50e72 0x108c3978349006e 0x1cec14584210e62) (w 0xfdc248863c8223 0x101c39884190df2 0xdc0888039119e 0xb9c33b84c68517))) (q (q (w 0xae422183250baa 0xdc2ba873d135a 0x124639a81110a22 0x124439789d10579) (w 0x11cc27984f9036a 0x5dc39b87c70e6a 0x10dc19682dd05aa 0xfdc15582a90e7a)) (q (w 0x101c39884190df2 0xdc0888039119e 0x1ce448a85b50ff6 0x178c0b741778516) (w 0xe3432f823f0186 0xae4221856508be 0x1f1c39a89ad08e6 0x444288873d091e)))) (q (q (q (w 0x205c34d889d103e 0x1b7431e80c38e72 0xf2c16b82e10e5e 0xfdc0bb83a70772) (w 0x101c39884190df2 0xdc0888039119e 0x81411741778516 0x1cd415d898c836b)) (q (w 0x272434184ad08e2 0xd2c17284cb0fe6 0xf741ef87370686 0x106437c80ff123a) (w 0xb24389873307ee 0x1cc4211872f0b36 0xa2e01c83390842 0x12dc175853f0929))) (q (q (w 0x141c39b83430572 0xb844f987eb1322 0xa2c21c83a705ae 0x227434d88430ce2) (w 0x1cf440b8123103e 0x1cbc2cd85110aea 0x5dc21087310846 0xdc08880390672)) (q (w 0xaf621880388517 0x434218c069029d 0x1cdc24a84bb0d56 0xaec061853f0d06) (w 0xd0c1a583870572 0xb843f589910dba 0x1ccc1d383cb05ae 0xdc2ba873d0e26)))))) (q (q (q (q (q (w 0x44401c82c90a22 0x1084398872f0b36 0x19c440b869b103e 0x1ce43f285b70246) (w 0x30e0bb84230516 0x106437c80ff1231 0xaf4061843907ee 0x1f9442187fb0b6e)) (q (w 0x1c4c3998123122a 0x44401c82c9006e 0x108439884230e5e 0x27405c403782ee) (w 0x97a04ec0f701f2 0xc6c26b40b98322 0xd041f640c3895a 0xefc1da82ae8223))) (q (q (w 0xa2e02581a682ef 0x120c4eb43b5896a 0x119c16b897e877f 0xdd418a87c08923) (w 0xaac24388ac898f 0x178e45589528a7f 0x194a31ec4831159 0xfb2329c2e507ca)) (q (w 0x94c14b467793ea 0x1f1612985728f83 0x17823e4c17f08d5 0x220a3f5c16f0b5a) (w 0x9ac259480f85ea 0xbd446e84cf0b2e 0x9cc055820e908f 0x166c423426f84de)))) (q (q (q (w 0x137c2244847901e 0x220e16e88ac909f 0x268c39848978556 0x108444b8436917b) (w 0x1cc445e84050106 0x101c2194897806e 0x1cc42108897117b 0x205c3468518912f)) (q (w 0x19dc3ec843491bb 0x10141e1842111eb 0x225c1dd87311152 0x4243414897806e) (w 0x146421d892c91ef 0xfdc21c48f98a62 0x11243f2864f138a 0x133419a88ad08fa))) (q (q (w 0x136429f8083055a 0x225c39d8349006e 0xaac15680828a7f 0xe3c04983069207) (w 0x197432f84750566 0x88c17687ea860f 0x117c1928093002a 0xc1c21f82b9071e)) (q (w 0x13cc2bd85190a3a 0x1ccc1fb83f90286 0x2541a487130e5a 0xc1e18b8438812b) (w 0x10ec4e1457b8636 0xd241ed82e5095a 0x18f4041857b09be 0x227434680950c9e))))) (q (q (q (q (w 0x1f944028661102e 0x22b423887cf0cfe 0x1cfc29f87391206 0x1cec44b848f006e) (w 0x14e419886828af7 0x10da31ec58109e6 0x53419447eb865a 0x12dc256859b0fd6)) (q (w 0x117c04880150c7a 0x1cd422482b9071e 0xf741ed82e50af6 0x193c44e868d012a) (w 0x19fc35188050cc2 0x11c43e787e5102e 0x1ccc29f88ad0e72 0x240c01b848f0e26))) (q (q (w 0x225c39d83490e7e 0x1cbc2a78974802b 0x564818037002a 0x206426788f90b21) (w 0x267a04ac4df0106 0x23e42b6453f8876 0x205c34680950906 0xd2400a803709be)) (q (w 0x8ca00ac8970e76 0x15a428e81f10446 0x22cc0b280bb0a62 0x256238845f0692) (w 0xe3c04a88df0ae5 0x205c330889d0d1a 0x5439a82b90fca 0xdc39d88970692)))) (q (q (q (w 0x25646187f2802b 0xf4429a88c50105 0x543978423112e 0x8ce19685ba802b) (w 0xefe200859b077d 0x1602200c3f70285 0x13cc20086b10a26 0x1f3c494867f0d46)) (q (w 0x12e444b82eb0e76 0x11f400a87370e72 0x240c01b88ad08e2 0x108c05444018e7e) (w 0x144e15882b90e5e 0x144c22d84711159 0x1cd421e8817113a 0x1cdc39d83d10802))) (q (q (w 0x240c01b8897002a 0xd2406983e08803 0x5439b82eb0e76 0x2a2069c401112e) (w 0x1cbc211863f0466 0x2014327830701a6 0xbac1e880370fca 0x240c44b80150e6e)) (q (w 0x120c20088190106 0xad42334083806e 0xfdc0a183250562 0x1f9440283490d62) (w 0x225c17580830e76 0x34e00a844b0e6e 0x2064158894d0c7d 0x34c39783bf0f92))))))) (q (q (q (q (q (q (w 0x112c1e887e5100a 0x225c00a873705d6 0xdc04185730802 0xf4c2ef84c88107) (w 0xb4418484e90362 0xc9422d84950936 0x48c402889d0ce2 0x10f428987e5102e)) (q (w 0x10042ba80830e6a 0x5439b82eb1206 0xf4401b85530e66 0x188200ac73b112e) (w 0xf3448640838692 0xdc1dd872f0692 0x5644b873b002a 0x205a023c0470105))) (q (q (w 0x13942ce40d38d1a 0x8ce0eb829c8363 0xa9e15882b9054d 0xad626c81830a19) (w 0x10da168c5431165 0x1f2c29443078846 0xefe21084368613 0xdc00a848d0071)) (q (w 0x964497867c87a7 0xf7407d82710e56 0xe6c05d83410a4a 0xdc01c83c90746) (w 0x1f9432787310472 0x1f3c351858504ee 0x96621180150a62 0x964200c2d5086d)))) (q (q (q (w 0xf4c2b685730846 0xdc00a80390792 0x5341ee42598e7e 0xbb403686ab071e) (w 0x1cbc15383250652 0x130c25c873704b2 0x2014330864f0b02 0x1cc43e787e50d46)) (q (w 0x1cfc16487130e66 0xf241e9856d0a62 0x96601b80150072 0x47c37c827d0e55) (w 0x194c1fa8409014a 0x296210835512ae 0x16bc10a80cb125d 0x118400885d102de))) (q (q (w 0x175c2ec87350886 0xf431286270056 0xc9419482f305ca 0x1cdc052872f054e) (w 0x161426184c50972 0x1a8c402889d0b02 0xf443e787e5102e 0x1c4c396873304b2)) (q (w 0x14c4273873f0a22 0xf4c2b982390ada 0xdc00a80390792 0x166c29f845a8023) (w 0xa9c4e484370e6a 0x12dc25c84e90e6e 0x1a8c327889d0b02 0x1cbc3e787e5102e))))) (q (q (q (q (w 0x1cfc1548731060e 0xf241e9856d0a62 0xcb401b80150072 0x4419683bf0022) (w 0xdc00a80390792 0x234c2cd88028023 0x230c2438573056a 0xaa448180110e72)) (q (w 0xdc00a80390792 0x1cbc15e84388023 0x1f9440284330846 0xf2400883f70e62) (w 0x268c01b80150072 0xe41e4801107ee 0x15b2008c037002a 0xf242a1802b91aa))) (q (q (w 0x4401b80150072 0xae40bd8308814b 0x240c21184210e5e 0x15b4241873508e2) (w 0xe41e480110a86 0x460528037002a 0x22ca00ac4cd055d 0x43c0a740378a92)) (q (w 0xabc267854c814b 0x5be29985848197 0xaba0bdc247052d 0x96626589f311a2) (w 0x53a153c20904e9 0xdb41b042b591da 0xc1e1568656857b 0xe2a1dfc4410935)))) (q (q (q (w 0xd241c443d18692 0x121e404826287a7 0x22a41dd84050ced 0x32e40c80ca891b) (w 0x1432289c1f1045d 0xf2440c453583da 0x19d229fc437086a 0x15e43474549900a)) (q (w 0xd24493843d0aee 0xeec01c872f0e76 0x167c39e83a70792 0x1cd439b843705d6) (w 0x168439c84db09b2 0x14fc39f454d8022 0x155434745698a9a 0xbac21e834905a6))) (q (q (w 0xc242c486ac85a7 0xb8439782d30e76 0xfdc20888190772 0x1cd439b8447086a) (w 0x168c39c84db09b2 0x153439f85690e7a 0x10dc39880110b3a 0xf0c4a4856c85a7)) (q (w 0x1ce439e88c309fa 0x153600885a10b3e 0x22a41e683371341 0x18a439c85a30e7a) (w 0x15562a6873f0022 0x15a62ce82d30866 0x25ca2bbc5ff0451 0x1cfc2b4881905ba)))))) (q (q (q (q (q (w 0x167416985550a9a 0x230c20884328ad3 0x15a439e85a30e72 0xb4c2a6873f0aaa) (w 0x2402169c0110b3a 0x134426582af06da 0xf0c20282b68a9b 0x167c39c873d1152)) (q (w 0x15344e545558b42 0x10d22a6c4070072 0x155439f8569880e 0x19da2bcc2d30022) (w 0x22a41dd83c3061e 0x15342d187388af7 0xb6c01c857b0e7a 0x155439f84070af2))) (q (q (w 0x10dc2a6c2d30022 0x230c20184328aab 0x4439f85a10e72 0x22f42aa854d05a6) (w 0x25da169c54d05a6 0x1b74128829b03d6 0x14044b14555879a 0x14d417080391396)) (q (w 0x167c2d1873f0e72 0x109c21585550e7a 0x1406169859b0022 0x25cc12881870535) (w 0x153a2bcc5010aab 0x258a2bdc57106f6 0x2062282c4390a0a 0x1cfc28085050916)))) (q (q (q (w 0x1cf42d187390b3e 0xa62282c0110af2 0xcf428186bf0afe 0x141448485010872) (w 0x1ce42cf873f0b36 0x442bc873d0b46 0x17cc37c450185a6 0x1404214841913b2)) (q (w 0x168c39f87390a0a 0x166c2bc873d0b3e 0x153a008c01105a6 0x14062b782d386ee) (w 0x26ba281c0ef0289 0xf72282c53d0a76 0x11144954579820a 0x16ee22284b48aff))) (q (q (w 0xf7a2e8c27d0b0d 0x11e44d745d785d6 0x41c08585ae8bb3 0x42408685ac8bbf) (w 0x105c20982ae8be7 0x189608d82728c43 0x18a61bb836d0a51 0xdd444f463d888a)) (q (w 0x195e1b689668ca7 0xbf233ac2eb0935 0x19f625a84af0626 0x512347c1eb12a1) (w 0x23204fc141013e 0x135c4ef4141831a 0x124417082ae8d5b 0x124622284df0c7a))))) (q (q (q (q (w 0x73a342c6851215 0x16c09e46bf82ea 0x1be60ed81c280b7 0xfc2389c9790e99) (w 0x7ec28d472b8816 0x1cce0dd84968e63 0x179a2f8c5f10389 0xe8a2f3c89b0336)) (q (w 0x82c29742bd857a 0x1cde26085828e6b 0xe941cf82d7058d 0x6860d089f08e73) (w 0x217239ec1a70969 0x76c361416b82d6 0x1f2e0fd851c8e7f 0x21723f9c1fb0449))) (q (q (w 0x12ca404c2a5089a 0x225e17a83f30636 0x7e00f802108dd 0x24441af836f07e5) (w 0x97c0b28512913f 0x144e41385b90382 0x246a456c36f06bd 0x9e412f48bd865a)) (q (w 0x215400a48d383e6 0x237e25c8582802b 0x12ca476c43d0a35 0x16442c983110cca) (w 0x99c2594665899e 0x23e62c8859307ca 0xfca1f3c58f07cd 0x1672481c4b50b36)))) (q (q (q (w 0x240a1f4c49f07d2 0x9a61f3859504d2 0x99c2ce83e30b29 0x23e41f482690942) (w 0x19940bb83090416 0x150c2958529015e 0x5de2a188b30c52 0x9a625783130969)) (q (w 0x13e21f3c2b90651 0x17b40e343e98666 0x12860b48824893f 0x15ae0c3856b0535) (w 0xfca2f6c0d10715 0x199621082f5080a 0x25ba2a6c8950a99 0xae4195456b8ad6))) (q (q (w 0x15ac45948258f4a 0x224644885988ad7 0xc9a44ac1e50da5 0x1f6c19344fb89f6) (w 0x14ac1b885509167 0x240e26e81ce91f3 0x1424286831709a9 0x2436133852a89ab)) (q (w 0x11a2488c9e90589 0x5fc0e74919888a 0xdbc1ae491b8306 0xfd447482fe924f) (w 0x2526270859c9253 0x7360c1817f0399 0x14324a6c7d50a55 0x132c28449579186)))))))) (q (q (q (q (q (q (q (w 0x25be32f844092cf 0xbac19249758b62 0x25f6175832692ef 0x105c21a83190289) (w 0x2636270867c930f 0x11b24c8c313114d 0x231420f499389be 0xc6402e49a18866)) (q (w 0x1aaa4d1c0850116 0x134a4d6c2ed05ce 0x5fc0e944d38636 0x26360d1898c9367) (w 0x10d24cbc531132d 0xaac20f49b78632 0x270e46789bb8552 0x16524e2c2510535))) (q (q (w 0x1352269c59309a6 0x240e48184dd0346 0xd724c4c32d1311 0xaba4e4c4210846) (w 0x15ba4e7c3370676 0x4641f949d18302 0x1240d649d785f6 0x5fc48d804983a6)) (q (w 0x11cc27a49d98306 0xaac461857c93bf 0x5fc0be829c8afb 0x224e26d8892853b) (w 0x14224f9c8190b2d 0x25a2284c47d09b6 0x108448049f585d6 0x136026812093f3)))) (q (q (q (w 0xd840548007058d 0x168425c89708243 0x25c60cd8496858f 0x27ee17082d70f8d) (w 0x27f6162800706b9 0xaba4ffc8070389 0xec43704a018906 0xec436f4a038ece)) (q (w 0x77c4a24a058ea6 0x14940578210940f 0x282e15c845e9413 0x283615582ad067d) (w 0xfba507c2eb0f61 0x84217bc40505ee 0x84611a822f014e 0x284615489131005))) (q (q (w 0x13542b783770029 0x6040e940158ae6 0x5d42234a13830e 0x285e271859c942b) (w 0x53a50cc0fd0df5 0x10243fa4a1b80e2 0x287e4538436943b 0x1efa1c9c3930cad)) (q (w 0x138441b4657884a 0x20de2d0889a8f7f 0x22620b7c59f02dd 0x138c35f48998b42) (w 0x226e26c89668d7f 0x65a17bc42105ed 0x584404419785b6 0x259e2d1897a9013))))) (q (q (q (q (w 0x26ba478c59f11e1 0x113c2ec497b88a2 0x141622885048bb3 0x22ea0b5c15b02d5) (w 0xf0c24648bb889e 0x1d40028076891b 0x38400380e280eb 0x386210898e80ef)) (q (w 0x1ab2071c40d108d 0x240d046ad89be 0x211e26f89ee8343 0x12322bfc4df0afd) (w 0x16842f3448d8842 0x263e00e89948bcf 0x11b24cac3ff02dd 0x111401349af82fe))) (q (q (w 0x10f422e40278f8e 0x129c02781ac8f8f 0x27be02481ce835b 0x1eaa510c30f05f9) (w 0x2b42974a238572 0x27464e88234944b 0x180e2df86030481 0x289e3d584730f79)) (q (w 0x12bc256804f034d 0x28ae0be82109453 0x28b63d184730f5d 0x161a488c91108dd) (w 0x1e1a517c5850a0a 0xfca518c7830a66 0x7b44444a338842 0x28d606c82309113)))) (q (q (q (w 0x111a339c6730935 0x93251bc8f902f2 0xd2428c4a398846 0x24de26d89369477) (w 0xfa251ec417114d 0xa040b14a3f88e6 0x290e0be81b49483 0x1eca522c3330da5)) (q (w 0x1a22523c7b70a66 0xc3c17f44bb8976 0x2926299875285ff 0x3041e84a4b8ea2) (w 0x28165028744949b 0x14a2527c4730ac1 0x19841c74a5186aa 0x22642d3883694a7))) (q (q (w 0x12c442784b28b4f 0x6d40118230909f 0xb5c4504023840a 0xf42118c39f074a) (w 0xb6c2b942d78762 0xccc2d343a585ba 0x29560bc82348b4f 0x5ba52bc1791221)) (q (w 0x161249cc59f1272 0x193c35183dd132e 0xca24cbc7e50f9e 0x14044b64a59865a) (w 0x296e15c84608a03 0x15ca52ec6a3145d 0x944242856f05a6 0x297e0c2803a85a7)))))) (q (q (q (q (q (w 0x157a530c29b0866 0x167c4bd85d9075a 0x298e0fd822692f7 0x1472532c5570a59) (w 0x3f438140d381a6 0x299e07e87088a3b 0x1e2a534c5430add 0x43c28e4a6b887a)) (q (w 0x29b60f689c48a3b 0x29be0b28191039d 0x29c606880bf0dc9 0x29ce113883904c9) (w 0x29d63a0819b0e99 0x29c436f80c10e89 0x29e64be874c94ef 0xc9a45bc8b704c5))) (q (q (w 0x195a403c1c3100e 0x245232bc2d505b6 0x1c41954a7b8b42 0x29fe068822894fb) (w 0x8aa014c2b10051 0x58a540c09103f2 0x25ca541c4530436 0x1c40524973890a)) (q (w 0x2a1e03385ac950b 0x1e8a3e5c3490f95 0xca419382b905d6 0x1d340b487a29513) (w 0x25c2545c1c50fda 0x105c4894a8d8972 0xa62547c3bd0e02 0x13841454a9183ca)))) (q (q (q (w 0x38e25684b301c6 0xa2e2d0833303b9 0x25d2243c48707bd 0xf1a4bac5330a7a) (w 0xb544bf4a9388f2 0x8f42d8497f88ce 0xbee17d800a952b 0x156627a85590b05)) (q (w 0x2a5e239816908b9 0x1cc63c18a310e61 0xb1254cc10f0ef1 0x7e4f4846f003e) (w 0x24da237c881092d 0x5940b4877d088a 0x2a6e08585a4926f 0x1c0254ec3cd0ae1))) (q (q (w 0x11bc53d4a9f81fa 0x104c4e7446f8972 0x2a8e21b8aa18866 0x1812552c9831226) (w 0xdc41ae4a999532 0x28743804aa78a5e 0x1672554c0fb01fa 0x12435f4aab89ba)) (q (w 0x2ab60ef89508093 0x2036131880d029d 0x1de2557c7d511f1 0x2032554c10f1552) (w 0x73c0e9819100be 0x5fc2ba8aa9155e 0x1d645568a77138a 0x77c14c82770536))))) (q (q (q (q (w 0x1e142cf892e955f 0x7ec4a88a77138a 0xa6c11c8aaf0f06 0x2abe3ac874503be) (w 0xa62558c0cd0b49 0x29dc1134ab383be 0x181c2d98745155a 0x9dc11c8aa904c2)) (q (w 0x1d640ef8ab30536 0x217a557caaf03e2 0xc5c489485f8a62 0xda61b48540956b) (w 0x181434580fb0d39 0x10e22a0ca990246 0x10841f8469d867a 0x2ade4e784389533))) (q (q (w 0x10cc21a83c5139d 0x2aee2a185949573 0x276255ec1fb0c09 0x2afe0c584dd1136) (w 0xa34560c1510e01 0x2abc3c389510dca 0x2abe0ef829903be 0x2362561c1510dc9)) (q (w 0x236640c83c90b1a 0x212428484db0029 0x255a00ac77d0f02 0x1e04424832109b6) (w 0x12dc34043218efa 0x11ea284c83f0ad6 0x15ae22e8461059a 0x17fc0fc8a810c09)))) (q (q (q (w 0xc6c15746818b32 0x89242ac50b10aa 0x33442e487f90fe 0x25841144a81818e) (w 0x41c0fc894e92c3 0x71c0a6822a958b 0x2b1c0b38808958f 0x253c12f810b04f6)) (q (w 0x17fc41388d3158a 0x12ba562c5990b72 0xfdc25b85410b36 0x1f3c35189390b06) (w 0x31c0668808895f 0x16642ff81690456 0x16c432f454183f6 0x12bc13c8541087e))) (q (q (w 0x10ec38c877b091e 0x2b140c981990322 0x88c0a744af83f6 0x41c54d4541838e) (w 0x53c06688b89013 0x59c40485aa9537 0x97c4698ac704f6 0x16e42ff8827129e)) (q (w 0x2aa44654ac58b32 0x1e1c3c2859f0eb2 0x19c03588b8958f 0x16dc413854100cf) (w 0x1dac3f28599129e 0x1cbc3a287190ef6 0x1e142cf8aa9155e 0x1d643c38ac704f6))))))) (q (q (q (q (q (q (w 0x1dec3b58a9a958f 0x16dc0c981990e32 0x1c42cf86050fca 0x2ac254dcaa90e8a) (w 0x6fc1154ab1818e 0x95c2d58ab1029e 0x16dc2ff8a9b04f2 0x1dec3b587e50b32)) (q (w 0x167c55487450e32 0x1e1456381930332 0x1d6455787870e5e 0x75c0b4832084f3) (w 0x1c454dc1c3038e 0x202c1e081230b42 0x209c2a04ac78c12 0x15063f285990b6e))) (q (q (w 0x53c564c7c114ed 0x168454d85ef0b6e 0x9dc03887450a82 0x1d14563826504c6) (w 0x110c22e45419552 0x16b42388a9b8cba 0x88c3be83cd0f8a 0x53c2848a77019a)) (q (w 0x205c2db86a3113a 0x1c643b587e50f9e 0x14263bf85110e8a 0x197c33784430ad5) (w 0x7140eb83210b62 0x154c28887190ef6 0x6640b388b88643 0x2ac40a7456b8326)))) (q (q (q (w 0xc8433485ab0fbe 0x15ac38c877b0ed6 0x7cc0fc85090b42 0x1d1438c877b0ed6) (w 0x64c0cc81911552 0x12243e243218336 0x16dc0a78a77079a 0x9842d0860b0f02)) (q (w 0x2122244caa90c0a 0x1f142d684711536 0x53c53b80cd079a 0x17bc2d0889d0b6e) (w 0x15ac19085090bd6 0x1dec3b5848903f2 0x2aa428887450e32 0xc860cd81990322))) (q (q (w 0x8ac2d089370f01 0x171c2db85b30fca 0x9dc12b8ac9029e 0x1dfc55487450642) (w 0x1e1c13c85410336 0x1c4557872f0eb2 0x2b1213ccaaf0e5e 0x1c643bd876b0b3e)) (q (w 0xc863c181fb0f0e 0x8e41298a7714c5 0x71c0eb8169002a 0x181c1e085b30386) (w 0x99403887450c12 0x563a281fb1552 0x1e1400a85a11589 0x1c643bd876b0642))))) (q (q (q (q (w 0x1d143c181fb0f0e 0x12bc3468730802b 0x1e1c2cf8783102e 0x2aa430243219462) (w 0x2a741bf854e8913 0x29dc1e6825301ea 0x298a1bfc14f0176 0x1d1456484af8caa)) (q (w 0x202c2d9826104ee 0x2aa41bf85c50b8e 0x1e14038878303f6 0x66c3bf87450642) (w 0x1d6413c872f002a 0x66c4484015955e 0xc864b5859884f3 0xdfe0e2862d0451))) (q (q (w 0x10d421b84171151 0x15062ea843e8a13 0x147a2a7c89b0f01 0x1a4c21f851b06d2) (w 0xda62d585b10baa 0x1114295885f08d1 0x103c447462d89be 0x44c02087790932)) (q (w 0xa541468a9e8227 0x75c0a682290472 0x103e13181c1038e 0x11cc2a7466f82d2) (w 0x71422f81d708e2 0x226a007c00f002e 0x4c3c081c503ae 0x1174230847108e6)))) (q (q (q (w 0x8a454a865f0886 0x6640c988b9001e 0x1dec3b5877f0cde 0x103a009c1690e32) (w 0x3c42e440f8336 0x8ac0cc8193047a 0x1dec3b5825f044a 0x4a007c1690e32)) (q (w 0x103c3bf800f03f6 0x202c41385ff113a 0x48c2cc88170d02 0x23ec449400f82d2) (w 0x165c3c0841b09b6 0x11044b884b7097a 0x44c2d688b90cba 0x98c3bf8a9f051a))) (q (q (w 0x7e410f856b0c5a 0x1c643bd876b03e2 0x59c0b2877d0a22 0x11c427a87808027) (w 0x20fc2348875096e 0x146a207c4df088a 0x19740b1843f0a6e 0x11762db8a1a8837)) (q (w 0x2a1a25ec0af0415 0x64c0e0406b80d6 0x1ac32e44f58366 0xf442045378882) (w 0x6dc3f6849912e2 0x14c42a541b78366 0xf42c984c90fda 0x25c424d84b7060a)))))) (q (q (q (q (q (w 0x16c42ea867b0882 0x1dfc0db88b90b56 0x7e412b821f0c5a 0x1dec3b581f103e6) (w 0x1df413b85750e32 0x87e288816702ca 0x102c15785470b29 0x27a40878779101e)) (q (w 0x1322205c4df088a 0x14c433d856109d6 0xc1402085930b5e 0x15d44b8849b096e) (w 0x40c08987008993 0x16bc4b784c88207 0x53404887ed036e 0x40c38c876b044e))) (q (q (w 0x102c3bf89bf04ee 0x19c43be8277129e 0x16642ff88270246 0x24628888170d36) (w 0x66c0dd840f0efd 0x1df410f80910322 0x166441381230ce2 0x1f3c33f88170d36)) (q (w 0x142a048c16702ca 0xcf4081c4cb09b2 0x6de19e84348227 0x17a44058aa904c5) (w 0x98c0a68228843f 0x48c2cc880b0bfe 0x40c4d288c2829b 0x76403341038996)))) (q (q (q (w 0x7040eb81030f02 0x1dec3b5821f038e 0x19e0fd87830e32 0x5a43be87d70c59) (w 0xa720e0c78302ca 0x18b441f852b0b16 0x3c34d877d088a 0x3e3a28783102e)) (q (w 0x3a081c1ed0205 0x1dfc0e080670322 0x3e3a281fb03e2 0x66c10f814d038d) (w 0x19c434d801280cf 0x1e0c09188171016 0x3c033816903f6 0x1c40e3400f8e8a))) (q (q (w 0x19e0cd821f0027 0x20320a6c37510a9 0x88c0e0caa900e2 0x40c3bf819b00ce) (w 0x1e0c00785a30f02 0x4a007c74503f6 0x242033c599104e 0x1e0c033809182d2)) (q (w 0x1d140fd800f04ae 0x1ac308828480cf 0xf0427a81c702a2 0x1b9453b82290bf6) (w 0x15d43a287190ed6 0x2b0210fc2771316 0x11fc29a42238832 0x13442a388c3055e))))) (q (q (q (q (w 0x88c26d85970b2a 0x1b9410f81690efa 0x19c2d187811316 0x1e14007827704ae) (w 0x7ec3c181f903e6 0x1f9c0a7400f8e8a 0x97445c806f00cf 0x1dac0e081990326)) (q (w 0x1be11087190ef6 0x7062d188010f01 0x3c4df823900de 0x2abc39787450eb2) (w 0xb12007c785002a 0x63c236801b006a 0x136c0f6824f0902 0x48c2d1878114ee))) (q (q (w 0x5a42d9877d044e 0x21fc303880b02ca 0x1222037c74504be 0x1dfc08187810b46) (w 0x1222037c06f0336 0x1be03782390382 0x1bc3a280910449 0x29dc53940918fd2)) (q (w 0x1dfc0cd87451552 0x168c3c081031316 0x195403782770122 0x1cbc3ac806f04ee) (w 0x3c3c28015155e 0x16b40b4841a80df 0x66c0cc8193044a 0x1a2c2ff80cd018e)))) (q (q (q (w 0x48c2cc892f129e 0x31e0f689508123 0x16cc066c22714ee 0x168c3c088850c0e) (w 0x1d143c18aa90122 0x1e143b5877b0e32 0x164c21d88768383 0x1dfc26584d910ea)) (q (w 0x1a2c13281910336 0x17dc066421f9016 0x1e040e08277043e 0x1dac55480910b46) (w 0x1e143a287190ef6 0x2ad44e540918f06 0x33620384350866 0x2a02048c0910e5d))) (q (q (w 0x253c03381990326 0x1c438c877b0ed6 0x168c06387808383 0x1b9411e8aa90382) (w 0x1bc0488785047e 0x1cbc3a28759001e 0x1fd2007c015155e 0x2064219406f8832)) (q (w 0x7061298a9c8123 0xc24294835b0415 0x133c24284471076 0x22a41e483c3136a) (w 0x150c128883314d2 0x1b1a10fc00f002a 0x10e401b8153139e 0x1f0414688d90e02))))))))) (q (q (q (q (q (q (q (q (w 0x29dc50d4037879a 0x221430585b7006e 0x17f201bcaa90e8a 0x1f0453b84af08ba) (w 0x1d14554803704ee 0x264c225846a806f 0x87c01b87828443 0x2abc3978759001e)) (q (w 0xbac243400f802a 0xde2228910802b 0x2afa10fc19b04bd 0x14c44b341e383c6) (w 0x8960c38a688447 0x126a12bc4730fb9 0x10f412ec1230ce2 0xdd62048434853b))) (q (q (w 0x221a205c48b055d 0x22a4219440f85d6 0x11fe21a833708bb 0x14fc23f833b1031) (w 0x12be0cd88b68913 0x132649d8243001d 0x452275c34910c5 0x18e227ac0030b82)) (q (w 0x2641a781150b86 0xa7c151838e822b 0x142e0e98010869f 0x75c02f8165037a) (w 0x11d42fa8200837b 0x14d615c88688403 0x4fa2a5c52308d1 0x1c4008454f8692)))) (q (q (q (w 0x13d638d84f48b27 0x1b4a2e0c0610da9 0x1c419445c380ca 0x1c2c07f878e8beb) (w 0x17ee11c85728bef 0x181e0b489ff07cd 0x232a305c1f10c09 0x113c2af46118336)) (q (w 0x96c0e1444f88a6 0x11f623e85728c5b 0x18e63bc80d10e8d 0x1eba337c1090d11) (w 0x56c0e3467b90ca 0x17e4115468182ba 0x166c2228a568bf3 0xbe01780f08d27))) (q (q (w 0x19f200fc59b003d 0xae4319467d8b36 0x1cc60b48a0a8e33 0x1d160fd83490a3d) (w 0x1e2438d876d1029 0x14a425e852a8f83 0x2e613b80b8897b 0x15ba344c3450d11)) (q (w 0x66c4a547c58a46 0x66c339899a8fcf 0xf440a383dc8ce7 0xbc41f047e98692) (w 0xa2414b42f1821a 0x1f1e0b487c6902b 0x21260f88277117d 0x9dc038893d0fd9))))) (q (q (q (q (w 0x2176143898a90ab 0x1ee242fca6d0f5d 0x11a2432c7b314da 0x93c14d818702fa) (w 0x11b422348698b36 0x1d8c0cd87ac90eb 0x21fe143896490ef 0x8d2400c2451001)) (q (w 0x223e14d888782fa 0xa6239fc73f0ec5 0x5f414d4891850e 0x226e06c888e9127) (w 0x271245bc2b90f49 0x6d428048d983d6 0x24de121817d030e 0x1bd449ec1510e21))) (q (q (w 0x25ae03286c89297 0x1b244b581db0389 0x132c514496b8f1e 0x1f124b7c44909b2) (w 0x43c3ca47c588c6 0x43c361498b8ed2 0x28dc18f49ff8d92 0x1da40cd87b09453)) (q (w 0x20cc1c985289463 0x11cc32143938a86 0x90c011800a946f 0x139425488eb046e) (w 0x1f8c10282710096 0x120426a40238512 0xe5446d404b83da 0x3fc3ad4025804a)))) (q (q (q (w 0xdcc30642378dfa 0x36451a839f01ea 0xdce515829a84e3 0x12a636182790d9d) (w 0x18363b382790f5d 0x1ecc3d68a4711d9 0x1e8c29988de8fc7 0x1e9e3d287ab0f4e)) (q (w 0x5246fc0d914a9 0x12e41d04015821e 0x23b612686ee91d7 0x1e3a37cc0650df1) (w 0x14cc4b34a359132 0x1c0c2078708948f 0x295e0ad8a82881f 0x9a2ddc4df0b75))) (q (q (w 0x93c530402789be 0x277e2d189de94c3 0x29924bac16112e9 0x57c2b542098412) (w 0x13d63b684f48ad7 0x140245cc15f1171 0x10840664501848e 0xc2e2a3830a819b)) (q (w 0x7724bac45312e9 0x133c07141dd8b42 0xc6c18a850e81c7 0x1ed43f187a494cb) (w 0x263c01082bc8fc7 0x263e0dc84e4857b 0x1dfc3c081db0fd9 0x2a060f5894494e7)))))) (q (q (q (q (q (w 0x9e430281050e11 0x157c22b85189507 0x208442c869b07a6 0x115e1a486a30d52) (w 0x13e428cc7db07cd 0x1f6e08d89b08d53 0xf9a28cc51907d1 0x76c36748218ff6)) (q (w 0x277a42cc19b10ee 0x1e3248bc4b9122e 0x245c4178709132a 0x192629986490d32) (w 0x1e3c1ff845702dd 0x115e29986490e16 0x192621b88f3079d 0x1d8234cc8c7067e))) (q (q (w 0x280c3ac4917906e 0x277e0828710932b 0x280e36a81550de5 0x1b9a543c1550de9) (w 0x1c3254dc6c902aa 0x2a7e3788a9d82a2 0x1b64554c1550d75 0x2a6c54f893907fe)) (q (w 0xa1c540894b1406 0x11aa557c8cd04ee 0x115c19487a70562 0x70c0c8884f0896) (w 0x24543fd83c100e2 0xcb43e786a3074e 0x1c4222bc3c50fb2 0x1c023d3c6d702a6)))) (q (q (q (w 0x12dc22b877907fe 0x14cc1fb8583086a 0x1e9c3e786a31272 0x213e0a9870c88af) (w 0x153c3c94ab18da6 0x2ac422b87850e1e 0x29840c3817d0f4e 0x210c122829b03ae)) (q (w 0x21ec13b82870246 0x1b5a22bca81155e 0x554369454f950e 0xdca557c6f1150f) (w 0x1c2a22bc4570486 0x233c34c4ab582a2 0x249449e893907ee 0x280c4668277050e))) (q (q (w 0x2a045574abf9502 0x194c47a4abf957e 0x2afc53083cb078a 0xa1c312445788ae) (w 0x90c22b83728c4b 0x194e489843688af 0x2ae42018405139e 0x24940a88aa8957f)) (q (w 0x2aa60aa86d4924b 0xada560c33d1249 0x2b262198ac7878a 0x140222bc94708ad) (w 0x91c14d8501830e 0xae43c5445788ae 0xf9a565c38d07a2 0xa241b94acd865a))))) (q (q (q (q (w 0x115e1218457052e 0x1baa567c32d03b9 0xf9a51fc6b9147e 0x1ea42e08ad18666) (w 0x2b563c28ad38daa 0x1d822f3c3330bcd 0x29722d3c7690b4e 0x1f3c3d8871f0ee2)) (q (w 0x233c1fb85a704f2 0x18340eb86990592 0xc7c0f88a810952 0x115c1488a4302fa) (w 0x1eb22d3c8cd04ee 0x452306c76304f2 0xe2c44c836707aa 0xbda08ac7590ec2))) (q (q (w 0xe2c3c689130682 0x9e4539810f0016 0x28c401f80fb022a 0xf042db81c3029e) (w 0x1f9403086a3103e 0xe9c3e78817122a 0x18342d38a6101ae 0x7c410380bb0952)) (q (w 0xa3c18f8235024e 0x9dc2888a8102fa 0x23341488a4303ae 0xccc28c411588ae) (w 0x1d7c23982f780ca 0x1d643b387630d86 0xf561a7876a86cf 0xb2446783f7145d)))) (q (q (q (w 0xbe402b80508953 0x35c48980750016 0x12a456a405194c2 0x6441ea80510d32) (w 0x1a8c40f851302ba 0x205c2cc87fb01f6 0x6e453d86050f9e 0x81c0f88a8112f2)) (q (w 0xbdc3d5405188ae 0x1443c386d7144e 0x2ec18f828f04ee 0x2a041b3817d046a) (w 0xa44521811512f2 0x1460eb8457119a 0x1fec1c6898907cd 0xae440b8915103e))) (q (q (w 0x1e0436887a500ca 0x5f411a80bb00a2 0x25e446682911502 0x5443704051822a) (w 0x251c028894480eb 0x1dfc1d886ec80a3 0x1b0c0a986fc822b 0xa241468a8105ef)) (q (w 0xbe60288243052e 0x9e613c8a830f19 0x28344da85251039 0x10d421988cf0c3a) (w 0x2a0417c8279080e 0x5f418f81f1051a 0xa5c13b84570536 0x1bba13cc0510486))))))) (q (q (q (q (q (q (w 0x4143c542f9947e 0x2b3421b44a98e0e 0xe3423083a7037e 0x144c46b84a90572) (w 0x181440f889d0ff6 0x10ec40b89150b32 0x233c203862b0612 0xd9c13b86990556)) (q (w 0x235c2f284a88a27 0x12a640b8605103e 0x20b419f852701c5 0x101c17d8a33086a) (w 0x35c1d383cb0952 0x81c05d851314c2 0xd9c18f823503e2 0x9dc14681d702fa))) (q (q (w 0x90c54082970536 0x9e44bc859d0046 0x251c0dc805108ae 0x1460ef80108047) (w 0x38e3be83b10dd5 0x1c1a13cc9490021 0x54c36842fb82a2 0x115e011805086cf)) (q (w 0x12a637981510e1d 0xa6a22bc4571289 0x281c008451383be 0x149655a86ee8a33) (w 0x1f62102c2051451 0x10cc21a84b30766 0x24e42c183f7096e 0x24f40c88a9d0a66)))) (q (q (q (w 0x112403882f90386 0x19fc14b827703ae 0x24541e087cf0d46 0xa1c54084a908ae) (w 0x90c14d81b1052e 0x290c14d41b18022 0x90c28981b10486 0x6c4122889a8363)) (q (w 0x36444341b188ae 0x1b440aa86ee81b3 0x144e03186d685f3 0x20422d3c33f086d) (w 0x9f449c41b18362 0x6c612181b08c1b 0xd5407088a712a5 0x226e0aa86d0910f))) (q (q (w 0xcb421b8a3d0869 0x11cc53d85b509f2 0x1b3246bc29b03ae 0x235c37581eb02aa) (w 0x7ac17c48d78536 0x90c14d80d911ae 0x153a0d8c4570362 0x90c14d80d903d6)) (q (w 0x280a0d8c4570362 0x90c14d80d903d6 0x179a0d8c4570362 0x25e410245e783b6) (w 0x235e1aa83ec840b 0xb041ca88c50b4d 0x5e40c38a5508d6 0x25e42258a810536))))) (q (q (q (q (w 0x169e12184570362 0x1bf24a2c1530dad 0x90c408407580ea 0x8160d885a7040a) (w 0x262610282871199 0xe541cc866310cd 0x98448b439588d6 0x17142e4880b0b6a)) (q (w 0x4f419680fb029e 0x2dc20b8057086a 0x149c1cd83b3114e 0x2ec0f8839508ca) (w 0x2c038854f05f2 0x8d410380dd0b3a 0x5e418f818711be 0xa5c14d827703ae))) (q (q (w 0xaba02bc01112f2 0x90c02b40dd8cf2 0x169c54081b108ae 0x6c450b82051312) (w 0x9141de827080af 0x18603085e68363 0x274a02bc94700ad 0x40b94205851e)) (q (w 0x57c2df81ff0bba 0x113422889708003 0x71c0d982150002 0x66c3f687e704c6) (w 0x5ce14488cc8003 0x24920ffc1f10fcd 0xa3406c820783d6 0x8c02b82970536)))) (q (q (q (w 0x1c62011c2430022 0x281c01140d9887a 0x1c3c0a986d48047 0x6c60d8892484e3) (w 0x10d414c861d0b2d 0x14b217cc419051a 0x58428f437b86f6 0x5b4157439582be)) (q (w 0xe660558a2482db 0xaf222bc34d0d11 0x133c4da42bd800e 0x47c44f45278552) (w 0xc4c33b411f8012 0xc5c4e5454f855a 0x24022d3c3bb114e 0x9b22dfc2ad06a6))) (q (q (w 0x9b61dd839706a2 0xa5a1cbc2d50735 0x20e444245dd84a2 0x167c3db45e794c6) (w 0x175c3ca461d8b46 0x277c3ca46798f62 0x1f9e51a878c8d13 0x20e62cf85a10f69)) (q (w 0x10da44fc10f07b9 0x237e20988cd9186 0x227a357c6af113d 0x9f424349018682) (w 0x1ad437d4487820a 0x121a48bc70f0db2 0x1ad43a3497185d6 0x245c4b887930dce)))))) (q (q (q (q (q (w 0x1e4c4b8870e8d6b 0x256235ac6b50b3e 0x20e43c787030972 0x175c12d889892b3) (w 0x220432786a30932 0x168453d87e50f9e 0x265a12dc2eb0972 0x1a5420f460b8c16)) (q (w 0x262642384450636 0x265e21b833d0d91 0x48a00ac19b0029 0x210c243870f0b3e) (w 0x43c17585d70336 0x9f42cf860a890f 0x43c24387090f5e 0x121c13689a0890f))) (q (q (w 0x2aac00883f71376 0x54c4cb426d8846 0x9b6211826d0e06 0x2aac00888550029) (w 0x1a242eb8651104e 0xfdc13687b10f2a 0x5621186190846 0x5600a842311bd)) (q (w 0x2672136c169093d 0x12a243c3150636 0x96c384404b89b6 0x414305425b8e16) (w 0x24041cd449f84fa 0x10dc4e7833f05aa 0x127c12d8413082e 0x20e41fb81231086)))) (q (q (q (w 0x242a42ac423002a 0x11cc3e0897505d2 0x1f9c196827b058e 0x14f429d84370592) (w 0x23ac3108671105e 0xfdc21189590246 0x1e343c9878f1072 0x1ab242ac01510aa)) (q (w 0x10da46fc9dd1382 0x108c4bc49018676 0x26d61ac820a932f 0x182c4e0c2771181) (w 0x54087883907ee 0x254c1b789a08c17 0x277e21189d39376 0x1b2427c81db04f1))) (q (q (w 0x188421b833b065a 0x1e2c239842313be 0x1f3c33f8793132e 0x20e442a80150f1e) (w 0x15b213cc60b002a 0x15b620984171402 0x53c05d87f1086d 0xe9429087c88c17)) (q (w 0x37421b84830582 0x104c20b86210ada 0xc5418e81408907 0x16e40ff852a8283) (w 0x175c33986510876 0xe920ffc10f05d6 0x155413c431d84a2 0x120e211848284f3))))) (q (q (q (q (w 0x1ec2290c4e10021 0x48c358884311be 0x10ec34a89a08adb 0xbac32688810936) (w 0x1a243d886791462 0x443ca83f71312 0x15b2339c255142e 0x3743de83410b46)) (q (w 0x19cc20984170906 0x543db879507ee 0x18743de401584f2 0x18c15a889e8907) (w 0xe6c05d8341021e 0x273c16a87f10dae 0x274c2098621086e 0x5413c879507ee))) (q (q (w 0x127c12d40158846 0x247a12dc24d1072 0x256435a84db08e2 0x1e342cf819b0046) (w 0xfdc4c4825b0f26 0xef41dd842d074e 0x96e00a8a170022 0x4438484c1081d)) (q (w 0x14ec555899d1176 0x11cc2b1870b0a7a 0x245c3388697047e 0x1bdc37f86d90df6) (w 0x48c3e7870f0e0e 0x1eba13cc023093e 0x267433d870f12e2 0x9e441c859f1556)))) (q (q (q (w 0x13043c6427984aa 0x11dc3c787c1133a 0x159451b853d0a76 0x1a5c11f85d10b0a) (w 0x48c3e78747105e 0x1e2c2cf827d0046 0x9e43c986e70e06 0x229c12d83010636)) (q (w 0x10b41dd83bd147a 0x96e00a83a707ee 0x14b213cc1df1389 0x19425042b58416) (w 0x127e175890a881f 0x96e00a842704b5 0x99421d81f111f1 0x2aac0088a310936))) (q (q (w 0x9963d8868904aa 0x2204132861d0245 0x194432688430b72 0x1e543d8867905d6) (w 0x1d52132c6890f7a 0x1edc0118a37047e 0x262424387ab0c3a 0x229c3de86f504ca)) (q (w 0x108c1dd83bd147a 0x96c00a83a707ee 0x96e4af8866802b 0x14ba132c7b1088e) (w 0x15961cf8735014e 0x15b626584d913b5 0x1eb20b6c4d902d9 0x522e8c78f03fe)))))))) (q (q (q (q (q (q (q (w 0x19ce401861d9032 0xe7c29680d50415 0x1ad60cd89208d13 0x1f263d785a30f59) (w 0x21563c985a30f1d 0x111c4a689b50a51 0x37a45dca170b3a 0x256c2968689014e)) (q (w 0x1c403340df873e 0x7fc3c946898a3a 0x2ec34485a30f92 0x14ac22382c10746) (w 0x174406f83590416 0x37e12a88bb0022 0x14a40ffc0dd088d 0x421acc2ab0552))) (q (q (w 0x14ac4a6843b0d6a 0x98413b84d28747 0x19442dc83a303e2 0xd0442a810f113e) (w 0x8c2ce87c906b2 0xfdc339861d01be 0x106400a40df802a 0x7fc2b240df81be)) (q (w 0xd660a986c883ff 0x37e06f862b1181 0x24aa1d1c4010735 0x100626f84450582) (w 0x1abc1acc3590e05 0xe8e48083a30682 0x17463d485a30f49 0x116c0b484ef0e9d)))) (q (q (q (w 0x22743fd832908c2 0x10ec0a785c70b92 0xe6c2b280bb0562 0x182a1cfc255073e) (w 0xd0444f86510fbe 0x215408785d1073e 0x206420080710746 0x18644a4801107ee)) (q (w 0x230206fc01501be 0x5406f839f851a 0x168c19986d481bf 0x206448081b08747) (w 0x108c00a80df0832 0x206206fc01505a2 0x5406f81b18772 0x111c1c989d0802b))) (q (q (w 0x150c45d8a17048e 0xe4e21d849e81bf 0x1a12277c6b10e11 0x23ac35886710a62) (w 0x178a2b2c2eb0246 0x121e2118487114e 0x108c2f1c36f1285 0x210c09f84ee8c17)) (q (w 0x258c28744ef8246 0x18740f789248c3b 0xc5418d89a1077a 0x26ec126860b083e) (w 0x11944f346738846 0x108c1b783b30736 0x119641c84828737 0x127c37681510e11))))) (q (q (q (q (w 0x120e09186710a4a 0x1a16388891d0f61 0xd04433843b0905 0x48c421868509de) (w 0xe6c4d083bd08ca 0x120e211859d07ee 0x219c1a084ef04c9 0x119424184470c16)) (q (w 0x9964dd83f70ce6 0x1f0423c8331058d 0x14f429d87e70502 0x1f3c47583010d46) (w 0x136c1cd878f083e 0x167c3c6870307ee 0x18721cdc7950f26 0xe403884a103ae))) (q (q (w 0x167c02b87471556 0xc543c587950f26 0xe6c305841f0636 0x26ec211859d04ca) (w 0x13be13b8a908907 0x1a8c19987e70d92 0x139423987cf058e 0xe6c3c584830f1e)) (q (w 0x1e543c9878d0b3e 0x108c1fb859d04ca 0x1b841de895284cb 0x210c1ee81510682) (w 0x119437e80ff0246 0x14ec100439b8846 0x8a423b82170126 0x5a4321854d0fa2)))) (q (q (q (w 0x1bbc3d2874f047e 0xe9c3da879b0ee6 0x161a049c5990bfe 0x14ec28284751482) (w 0x1c7438384790a7a 0x28dc32187d10ede 0x1f3c34b844f0d46 0x8fc54b86ea8403)) (q (w 0x1b04199825687bb 0x10ec1ee81eb0e96 0xf760eb8817113a 0x18ac1ee890d0965) (w 0x80411c829b052e 0x1efc288809307ee 0xef4254894b074e 0xe418080151342))) (q (q (w 0xc4418d87bf1376 0x108c2328057083e 0x182c00a83f70736 0x9944c489bb090e) (w 0xef40a886e680af 0x182c02b87031342 0x108c4dd82651312 0x12e42d083a080af)) (q (w 0x108c31d89a08127 0x1b0202bc0570776 0xdea100c6cd02d2 0x15f4310426586de) (w 0xdbe02a81aa8623 0x96a1bdc4231555 0x167c51c84470d2a 0xfdc3b087690ece)))))) (q (q (q (q (q (w 0x96e02b887f002a 0x1a5421183bb1199 0x96e12d8a39088e 0x5412d887f0eb5) (w 0x108c50b425b80ae 0x1da42b287628737 0x23021eec4650ec2 0x96c1ee841f850e)) (q (w 0xf7602b83f7002a 0xa6421b81d7159d 0x1e3c1438423147a 0xf743ca875b0f1a) (w 0xf7612d8057002a 0x159223bc2870bb9 0x1d8c2d0876107ee 0x15c00a84770ed2))) (q (q (w 0xaa23bc3dd04b6 0xeec31088eb0a62 0x16843c683f70846 0x11dc3ca825b0f1e) (w 0x2522015c05707ba 0xf76015825b8846 0x1b0c39f840f0ebd 0x240440189970e82)) (q (w 0x108c51e86210046 0x1d9c2cf802b00ae 0xf7400880150ed2 0x1422015c057083e) (w 0x15c3108423063a 0x5a43a7402b8056 0xe9c2aa40578f4a 0x1d8c2d186b0863b)))) (q (q (q (w 0xc9a1eec4231556 0x1b0c00880650fd6 0x37c1ee876688ef 0x19343fd890108ee) (w 0x1d841a082eb07b6 0x108c3ad83f703fe 0x6c440c8411082a 0x11cc43883e881bf)) (q (w 0x18643b1873f0b46 0x5436180650ece 0x23920ffc9490022 0x1d7c0b481ff0a86) (w 0x252448080110802 0x108c40c81b101be 0x37e00a87410056 0x7fe19980650be1))) (q (q (w 0x23021eec28909a5 0xac06f84018512 0x8960c1822481bf 0x11de17584fb07b5) (w 0x1d8c40c81b11005 0x108c3b380230b46 0x5600a80df0056 0x37c00a81730055)) (q (w 0x150c0d88616802b 0x5601580df002a 0x544a985e30241 0x744008402b915e) (w 0x48608284ae81bf 0x17e20b9c1550dc9 0x2414287448382d2 0x267a259c183090f))))) (q (q (q (q (w 0x1baa269c33509fe 0x2a243bf42fb85f6 0xf9c3bc44fb85d6 0x18c56844ff8f16) (w 0x1536511845a8a77 0x201a00ec01d0579 0x10da15ec2eb0336 0x4cc4454565829a)) (q (w 0x4f426380f88267 0x177634786d281f3 0x21a017c24f005d 0x512043c42d026a) (w 0x21a040c4350102 0xa62043c62105c6 0x10d44e783790102 0x62409940819546))) (q (q (w 0x20655180870102 0x2c42e680290015 0x15403f820d02fe 0x1fbc1bc836d027a) (w 0x1e0c1d38435139e 0x168c0118751114e 0x260c55188a90f72 0xb8c0f5808a8053)) (q (w 0x204014842d0c42 0x229c2d1802300ee 0x260c55188a90f72 0x22c17186488053) (w 0xa43d981ef067a 0x260c55188a9114e 0x106426c84868053 0x192421a814d05c2)))) (q (q (q (w 0xa6202ac1ef067a 0xb8c0f5808d0276 0x21e32484350103 0x260c55188a9114e) (w 0x4f407d80668267 0x273c03e84c706f2 0x304014805f0266 0x1ecc2d186f10f06)) (q (w 0x22a43dc88a700aa 0x2232014c9831546 0x190c33f82170bb2 0x1dd43e7892f0fa2) (w 0x1ee43d985a30e46 0x168c01187510f76 0xd8c49a87b90f66 0x22a41d3832d139e))) (q (q (w 0x8fc04389831546 0x168c01187510052 0x3043dc80550f66 0x2a8c45387831152) (w 0x1bc454386f11306 0x15ac0e24029953e 0x166430288cb104e 0x1563ba879d0b86)) (q (w 0x244c18d81ed0c39 0x1f60148437086a 0xf142198621109d 0x1f419e88c30da6) (w 0x1e4203ec0291422 0x1f641f78055021e 0x1d9421a835f0ea2 0x4e409880b30046))))))) (q (q (q (q (w 0x1ee438685a30492 0xf1439d80f102a6 0x61436983bd079a 0xa40f58a6103be) (w 0xa6c0eb807d0f66 0xa4127829704ee 0x4c62db814e810f 0x1b4a099c24f0051)) (q (w 0xa6c386815303d6 0x3ec02a41358266 0x1d4421a831901f2 0x3b439d8023082e) (w 0x6142d083cd1226 0x1d943dd8a6103be 0x4d45528249051a 0xa6c14b81d704ee))) (q (q (w 0x1ecc01480870266 0xf2c480402980fa 0x13840d181d480ab 0x21e489843880fb) (w 0x20a076c1b30b61 0x22c2041c3e71052 0xcd40b640f98a66 0x252099c2a9055a)) (q (w 0xac42fa40958816 0x4e61a483e0826b 0x47e0d5804f023d 0x594008819d0025) (w 0x118c223401389c6 0x51620c84328277 0x2420a6c1fb0455 0x47c0d4416d9006)))) (q (q (q (w 0x6761a4838e823f 0x267a0d4c4cb13e5 0x241a0eac4ad061e 0x284c23442178762) (w 0x214200fc59b003e 0x13ec19342e18b36 0xf84178866e86bf 0xacc42183fd07f2)) (q (w 0x19b409186b10576 0x113446e42f185d6 0x58424d437988a6 0xa7c17843ef82ba) (w 0xfbc1a4866d06f2 0xbc617581230ce2 0xf840a78323071d 0xa5c1438a2a8647))) (w 0x3798536 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174781966),(1,14647012050793696149510),(7,117660227911766),(8,1425454),(9,11142909907836311789579),(10,133605495619799),(14,8929224050653896237191),(15,8523413698179507806374),(17,136354341511296),(18,14564253847),(19,8966176093294126874824),(20,16242163826),(21,8486502194534202138824),(23,84122707067025),(25,116561923940489),(27,73451025250240728497700998),(28,133604085973038),(29,995414277253963912),(34,792727552393306248),(35,4722884453457749278807),(36,71939720383730712281735334),(37,138554640253159),(38,914332989407846546),(40,1450030),(42,122059280818321),(43,8855473083357954695207),(45,66498447057536491931697290),(48,4612194984013112664081),(51,70370489188366),(53,14942159963120948363279),(55,139102919041178),(58,102265051611194),(59,117659959230615),(62,129205167054990),(64,8154438276061460668561),(65,34760417753075723381899278),(67,120960239370393),(72,139103120851144),(73,563013732679901276),(74,1139543212648202444),(77,126033542186047456325828627),(78,7969948304129068834952),(79,990895282651816076),(81,1139547611231781084),(82,1288079525166628878),(84,73148203422957272563351750),(92,1414234198319259698),(94,16617195862012337758505627821839409158),(97,76171182144862937690120394),(99,1974425),(101,9335169527061300281544),(102,1139547061408719001),(105,576524531696025650),(107,12282175623),(108,108203325485551235583762519),(109,76171108353380844201148551),(110,69823657410009293121011916),(111,1071953479747092526),(112,129207314825421),(113,8486466127797655748697),(114,16175038679),(118,15089887045795744981026),(124,930969599781064652067789275161),(128,499761),(129,139104530342123),(136,999920078253801555),(137,1139543212647907473),(138,8634040080387332194393),(143,73148646162831089302093995),(144,264946673683342639256731623438),(145,3408000),(146,6369280803736230665563365718851643),(152,235846989168654),(153,139104396075213),(154,183631797157935),(156,12765664862997775466522),(157,131407344902371),(159,1558314196654506013),(160,1049460222970953873),(161,14765719633),(162,139103120851101),(166,11437499272096353927190),(177,1819509228529090594),(181,2089335797133173826439968242941962),(182,139104395968728),(183,14020088512500852293692),(184,1324114368627269638),(185,117657945423889),(187,9335174031210683580598),(189,16711647415),(203,8929224050653896777929),(206,12618090910408099020822),(207,38690238400125353480118301),(208,8929066404873044705419),(212,1139543212648104124),(214,130305752514731),(216,139103053750487),(218,1094477526137757862),(219,132506051117201),(222,130845172359183),(224,16712106137),(230,101716571013262),(234,8781713157805590659281),(238,563012083009585200),(241,1139543209359646895),(255,38689795660229544629288977),(256,8486322008206566809616),(258,1135039609732038801),(259,11879547032),(260,9003105611335123452051),(264,1089973376754573478),(267,1540297598853333017),(271,11585037196439035723823),(272,1089998668676251814),(273,1103448436743397464),(274,139104933011633),(280,8191349782456284315798),(281,12617973809),(283,981886983817609243),(292,12550865053),(294,16175128798),(299,4722911480553876881456),(300,1139543212648243404),(301,15772344495),(302,576519582752784426),(306,133605495578802),(308,1071985919098724522),(310,4722830383870988599310),(311,1089974476467519658),(312,136349912006776),(316,2039983),(325,563012083009323025),(334,4722884455657577725994),(339,1094477525197996179),(346,9003105598140916875410),(347,132506051117268),(350,32342123342433154566053902),(351,12027736550504451858438),(353,69823509818040105039192202),(355,563012083009781840),(360,139104933011672),(361,138555177189607),(363,103367622207080622914215958),(368,122607291908238),(376,4722929496052166516823),(377,100957481266341228285886534),(379,102265051545658),(380,139103926206621),(381,126454307422310),(383,128656887865482),(385,183624683593798),(387,9335169527061703000269),(388,9003105606939157643476),(389,9335147007963584700620),(390,129661279064764051601571852),(392,9298244509318174711965),(398,2039897),(399,12282380454),(400,576490992228941846),(401,856757880895007686586844528662),(423,188022327369750),(428,119857237590106),(431,100953940049993600305070094),(435,131951059927069),(436,503638508511097502809358322312611524608034),(439,8633859946850014077069),(440,133605831123122),(441,133053390717111),(442,122060489228445),(444,133053256491165),(445,16174997679),(447,93702893101278102187851790),(457,13356465095208189386843),(458,203417369329699),(459,8191327264458147504329),(460,133605830647955),(461,15503909039),(463,2072733),(464,576529479565672540),(465,1116971881083052113),(466,136903225057464),(474,71939757254709658328088731),(475,119311441690777),(479,109420847483397314911485994),(480,3481903),(483,15052993570294320398402),(488,12618090910408166268950),(489,12618090910408166268998),(490,188030850195478),(494,1139544862251368635),(499,1504258906229702670),(500,13577380161131920097297),(512,2072763),(517,132506789249228),(519,4722830383871055749137),(525,67133518578307852735244229908848017442),(526,183623811153947),(527,1532061),(536,157231907782667),(543,194620672491619),(544,194621209362531),(545,194621209395299),(551,1693423836756484184),(555,19109680895795185690677187267669344262),(558,136904097628364),(562,138555110064257),(567,563012083009732650),(570,14942313105852063088706),(571,3948017612972844777486),(573,1621361844068098120),(574,1121528813870317752),(575,136904097628305),(577,31131869222130632009891854),(580,139104932839569),(582,1121529362820833482),(584,8966176092743431536844),(591,13356005721448725102683),(592,4722830383871055749134),(593,576509136654090262),(596,136349912072312),(599,32340979549718945017839630),(601,76171219020335036996649145),(605,153825742750172195952898288657786420150278),(606,1099011914909302966),(611,14832836817),(612,117660227608662),(617,72846562340434514227708113),(618,9298244511517399384240),(629,111830250545370408986271794),(631,11745239101),(634,539769060099315557196938428422),(639,100953792421997815033102350),(640,1135044011536867505),(641,66498926812511039862808716),(642,309521584144435491191459954722),(644,136904097530013),(645,1071953479478657070),(649,138548129792015),(652,1499182),(654,119857236893723),(656,16040943662),(658,131951865561200),(659,139104597401805),(666,13208332681419566800943),(667,282281160218219465731658104847),(669,1504264404861640721),(671,139104932839632),(672,213862125977699),(676,2974031),(677,74055672641000129959452838),(678,886441238941028775907484778583),(679,73148756843296081651089613),(682,2040024),(683,1053958323832209555),(684,63145794043468081231188187460934246448),(690,8892402622299941503152),(692,139103120875728),(693,247607957310063223079140941863),(694,1139543212648112304),(699,1950089428668301334),(700,12765561280206010277917),(701,9298280542512569057464),(702,1135039612953878729),(703,133606435250374),(713,1425423),(716,3539072),(722,14351864145614343323654),(723,9335142493367700218065),(724,14499438098204019736582),(725,1747451634491162658),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226665943074),(729,3449143),(730,3481969),(731,3514655),(732,3547451),(733,1094503917571096746),(735,8966171584196203208917),(736,1116971880478531599),(741,1441929),(742,576509136654090295),(743,3350817),(744,1117024664419311718),(745,1805998429646979106),(746,3187043),(747,1558304301117038618),(748,2535600816102142132265419658395682),(749,8191345281051921670291),(750,133051175550992),(751,15089733922307694616582),(753,8486502194534135013576),(754,1540287703315832854),(755,34758831188952601950634006),(758,1540279456911474743),(761,14942272563556993163270),(762,183623811121199),(763,1080983767806246939),(764,16624574905800796888285198),(765,136904768684089),(767,3547447),(769,30225248662413102389936152),(770,576493741612089370),(771,31133049948863736691679246),(774,4612231017210392829981),(776,4722848401019082498074),(777,3350845),(778,136355885244595),(780,16175161566),(781,14765719767),(782,132506990543024),(783,4722848424660730306640),(784,14832697501),(786,120409073991837),(788,133605831155925),(790,91276150149420264703877134),(792,136901480038566),(793,13208413754460270772294),(795,222108463186019),(796,981902378725490711),(798,1094503917571219669),(799,136903963369680),(801,576527279736946744),(803,103366642786331),(804,9150584977338918305944),(807,3514715),(809,122059750998169),(810,1540153),(811,1094495120404390089),(812,122408203798455938494070850),(813,183628039012422),(816,3514711),(817,122060287942813),(818,129207314784410),(819,12616933425),(822,4722776358269995270214),(824,3416427),(826,1630361895557619754),(827,73148203431966121018425546),(828,104581381609640741120475162),(829,9150639005139001606187),(830,8670987650769452613770),(832,166029410197518),(833,247615514018863101733507317766),(835,1507377),(837,3416435),(838,3449203),(839,1253521),(840,1288070729878945814),(841,73450914551757489684537478),(842,133605831188693),(844,74962256253179167859998864),(845,3449209),(846,132505916866705),(847,1558304301049856026),(848,4722911482202137485337),(850,157231907782663),(851,1558304301049856059),(852,316946806048848149575692058638),(853,2028466291749516060052333485178886),(854,76171292834334579537576138),(857,576511335945879578),(859,8191345281055680241869),(863,127005405601962),(892,1360149213027319825),(905,1040453571927949366),(908,13208413754460270772311),(917,9335052420824927109274),(920,13208337187767973240879),(921,109411771653782901061181479),(922,8966135548799832473746),(923,114852675792886373519163437),(924,8486502191235264069766),(926,71939757254709658328088714),(927,8855274904080005603375),(930,111829881506892948957519927),(979,138548935262332),(991,1062978718233223343),(992,65889777961274712714018860),(993,16711606425),(994,75264598465117808737321139),(995,108203104088588605979025455),(996,1117024664687747178),(997,111829918476942290041921591),(998,1035947773545725979),(999,3383424),(1000,576527280542253112),(1001,3481959),(1002,16040878255),(1003,3088512),(1004,119311240405195),(1005,120409074057373),(1006,576522881690370096),(1007,3547423),(1008,11142297321521979711530),(1009,7505115550093248009750285254524978),(1010,3506304),(1012,104584701487576381735501911),(1014,11142315338119512449038),(1016,999917328803635350),(1017,11437499272096421175334),(1018,14765744282),(1019,103914385932346),(1020,118757524668552),(1021,3481935),(1022,70374113460238),(1023,93693927983656080322551830),(1024,16174735513),(1025,132506051084489),(1026,3514703),(1027,2951812344557387202574),(1028,14351864159359312551942),(1029,3416379),(1030,2213875024314650247182),(1031,9335124487216131956941),(1032,138550948855964),(1033,4722884447410435317786),(1034,16980074680),(1035,3440768),(1036,16980353224),(1037,2810167),(1038,1139531116812337362),(1039,3449175),(1040,1914086472320417806),(1041,1400667868462891030),(1042,100954161410866409458188302),(1043,3547439),(1044,2810191),(1045,1508754259519782934),(1046,9335052420824927125704),(1047,3416445),(1048,14315123807345938333762),(1049,1139547611231617208),(1050,1071985919098437707),(1051,13577366650333239574576),(1052,136355549028477),(1053,1139547611231699122),(1054,1932092624492707862),(1055,1094504467595583658),(1056,282281160218219458583758716934),(1057,3416411),(1058,1139547611231748312),(1059,8966180598543021744346),(1060,1053945128819335219),(1061,2941271),(1062,1135039057694302232),(1065,576517383058546710),(1066,1117024663614005338),(1067,138554573168849),(1068,594281947880267333963476230187),(1069,8486484158686758821927),(1070,12550643865),(1071,132506855604330),(1072,11142315338119445266446),(1073,13651153631026661179442),(1074,133048960958576),(1075,9298276039463033012434),(1076,127008761438361),(1077,1071985919098314891),(1078,1071985919097937963),(1079,14020592919508079771708),(1081,113643749955255696299327544),(1082,8781704148957135421606),(1083,8855491099955487432747),(1084,139102985822269),(1085,12617965721),(1086,8191345281055680061587),(1088,3481963),(1089,76171514204260216671445193),(1090,11585073225236054728730),(1091,73450914547253340637159624),(1092,16174776503),(1094,13577632370957994524752),(1095,12349530262),(1096,12550799517),(1097,1507495),(1098,1089968428347703312),(1099,71032730830600308289519770),(1100,14020088508102268911676),(1101,131951059927065),(1102,3449191),(1103,1558296054712647739),(1104,121510599164104),(1105,132507124990160),(1106,134704738697416),(1107,14564384972),(1108,16711885004),(1109,121510196510920),(1110,1089992620221554834),(1111,14832853192),(1112,113643749955257344492765209),(1113,202865264640014),(1114,1914089222441615402),(1115,1080990361923018823),(1116,247607957310063223078939344902),(1118,1085498363892015185),(1119,1053945679448522926),(1120,188),(1121,16174973137),(1122,14899937485),(1123,1117014767741542552),(1124,76473413581743949532987592),(1125,576493741612023834),(1127,14899970249),(1128,139104060383445),(1129,11585118260682304167978),(1130,128108004573385),(1131,8966117539901095993546),(1132,2039953),(1133,119311374540934),(1134,576524531696156754),(1136,8966135555399117086874),(1137,139104597270716),(1139,819750799357165583),(1140,999919527894032538),(1142,1040453569914732568),(1143,122060556312721),(1144,563016481593032760),(1145,14899912912),(1146,73148203431966121219768532),(1147,247615514018863101733507391494),(1148,1135043461848514738),(1149,1071983718934585510),(1150,1099011915513651410),(1151,1121518367436062870),(1152,122060287844497),(1153,76171219011303095710113958),(1154,138554371817693),(1156,132507124990184),(1159,2028456387322249135360833805762570),(1160,8781690634858845749382),(1161,14564294809),(1162,3473536),(1164,8966189605742343676070),(1165,130854300278954),(1169,85772107710481),(1170,10470228112),(1171,995415378779332754),(1172,8634076146023963771018),(1173,130857387704518),(1174,1121527164602958040),(1175,576491542320398358),(1176,2744448),(1177,70373710807054),(1179,1135044007845879985),(1180,563016481593065532),(1181,1507473),(1182,138548935098393),(1183,576529479565672508),(1184,2028466291749552949036331521163270),(1186,138548129792029),(1187,1974455),(1188,15772401839),(1190,1099011915781652655),(1191,576493191252230170),(1192,1441945),(1193,8486502191785355919560),(1194,4722911466257004249113),(1195,1085498367650988208),(1198,1558314197728321565),(1200,1396212645199396886),(1201,1908912),(1202,1974460),(1203,544999334170386520),(1204,70374113493006),(1205,91282754799923772919242790),(1206,136904768684215),(1207,76473487400253688972263598),(1209,16711999704),(1210,4612231018310575874092),(1211,1504261105521393734),(1212,15772475614),(1213,511805451490984386646572047264784639754274),(1214,1504261105521393678),(1215,8781695141208057888977),(1216,1396163716999209010),(1217,122059549286545),(1218,1414180314800414762),(1219,999911829835849876),(1221,1135026965348057115),(1222,8670987648018593210506),(1223,1080995317913796655),(1224,130306692276427),(1225,1058473471284658342),(1226,9150548933144977547322),(1227,15772475607),(1228,247615514129584100224161562642),(1229,1558296054712582203),(1231,8781713157805590659276),(1233,6493956555211755569288),(1234,139104530301141),(1235,139104060407995),(1236,14020354228727829135452),(1237,11811659833),(1238,247615514129579596624601300998),(1239,1071984270166769849),(1240,102816283861146),(1241,1071958427952341134),(1242,8966086009753687212211),(1243,122060556312717),(1244,851278747542053002),(1246,98416425255046),(1247,499769),(1248,61),(1249,1135029166519427228),(1250,2039984),(1251,576517382991380494),(1252,122609775304850),(1253,9335169527061367455961),(1254,4722929499351238410332),(1255,14228791441),(1258,16979828889),(1259,8670969634721742692491),(1260,1071985366658392239),(1262,76171477315286115515269330),(1264,1094504467595583690),(1265,15973703895),(1266,16174743697),(1268,1071983720075436198),(1269,139100771664026),(1270,2028448957264014187361744988528646),(1271,8781704123664945242278),(1272,8929066404872709161106),(1273,139104060244156),(1274,576519582283071502),(1275,1090000317138518221),(1276,1053963273782313164),(1277,1094503917571219657),(1278,8043744303020015943879),(1279,981886983012048912),(1282,9150548930945954291766),(1283,1499311),(1284,134704335896755),(1285,1612345848116207654),(1286,131955691233424),(1287,1135035757280059467),(1288,132506050961561),(1290,128658095595687),(1291,15503966383),(1292,819740898048262171),(1293,157233317101590),(1294,14698127514),(1295,122060220793036),(1296,119860794843274),(1297,1135033558256771143),(1299,9298276032309361516649),(1302,9150639029324163661929),(1304,9298212957725321977899),(1305,120960977551514),(1307,4722911480553876947000),(1308,16175128791),(1309,13651113095330339184727),(1312,122106119917489475364864029),(1314,1089950282312196177),(1315,4612231017211802476632),(1316,9150404784419448447030),(1317,9150675031733708955702),(1318,12618090910408166268953),(1319,113643749955257346237980728),(1320,1099011914909573335),(1321,1932092074401251350),(1323,1819518574713471015),(1324,183632468164622),(1325,1612345298024849446),(1327,995414277254160537),(1328,14899937433),(1329,11437499272096421175318),(1330,1085495068377850032),(1331,1053928081825685531),(1332,1139547611231748280),(1333,8486484121854260568154),(1334,2040049),(1335,1071953480081825831),(1336,117657945169943),(1338,8633913996085943459883),(1339,117659959230487),(1340,100953939833753197487767566),(1341,28455182449),(1342,183623408468015),(1343,1396163716999208998),(1344,1499281),(1346,1288079525166833686),(1349,747786514375139103323181146126),(1350,109412398870107956040917039),(1351,995414824928854044),(1352,12617900177),(1353,1010195646232350740450671951938),(1354,123617129618052973334986786),(1356,120960977617050),(1357,119856969154650),(1359,133051377188978),(1360,999917878559088785),(1361,122060287484049),(1362,122056328028305),(1363,8966135553199758000274),(1364,136349106503705),(1365,16175055023),(1366,1433753),(1367,133051108687986),(1368,133051377123442),(1369,1540271),(1370,131951865233433),(1371,120960776306833),(1372,122060555886737),(1373,1139547611231649980),(1374,4722884429816101527578),(1375,122060488777873),(1376,132505178177688),(1377,117657945423901),(1378,21270183481367067735327128900281384994),(1379,1085489570752700569),(1380,132506051117209),(1381,103371644061172647422779414),(1384,12322934004626560786446),(1385,827018908129600988872463540271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573877 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c040f581530d8d 0xa6a1f7c29b06f2 0x13640d181e71236 0x1c041278ac288c7) (w 0x7ac14c829b050e 0x22d448a44878992 0xa1c2818248895b 0x1e042d18023001e)) (q (w 0x1e1421a82b70632 0xf341e28913151e 0x217400744c9824e 0x54c38044fb81ae) (w 0x5cc24386c709f6 0x29820b9c4870d8e 0x55438086e50992 0x132624386c702a6))) (q (q (w 0x1df227dc1830491 0x12bc12b877f0d26 0xde43c285a30666 0x9143e1878104ee) (w 0x3c087880110f6 0x1cbc0eb84fb0eb2 0x1c043728aad12a2 0x1de40a9815500c6)) (q (w 0x121c36384c90842 0x1884564400f82e6 0x136c28641739422 0xa1c13943798902) (w 0x12e42d0893e84e7 0x1326057820e890f 0x13ee55c80551031 0x23bc2df88cf055d)))) (q (q (q (w 0x12b617584ac8a07 0x1a7a2dfc639029d 0x170e3a3874d0692 0x17b4531855b0f95) (w 0x207c32885ff01a2 0x17c61a4864b0d1a 0xabc457836d13f1 0x71c42c873e8c17)) (q (w 0x6c44e54617838a 0x168c439874a8c57 0xf443a3463b8ea6 0x193618c813c8c97) (w 0x22a328c339115d 0x2ad2337c29b0312 0xd9a339c465073e 0x1c2c33986ef0d1e))) (q (q (w 0x1552339c465073e 0x236444d4685879a 0x1a1437746898ce6 0xfc2339c6730d12) (w 0x1e3a026c3ed009a 0x18e41c6468985e2 0x43c3b1469387a6 0x163c482469f8f1e)) (q (w 0x1ac60b48a7e8d5f 0x1b5235ac1fb129d 0xa6a391c6b9047e 0x298a397c247126e) (w 0xec4062838d1036 0xa9424a87708efb 0x167c432477f8542 0x10c02e47b38b42))))) (q (q (q (q (w 0x13da021c08b011a 0x155c49447c39166 0x10d208ec009023a 0x11244c645578832) (w 0x68c0f080730d7e 0xb8c450407380fa 0x32a07ac0f101ea 0x2052171c3c50796)) (q (w 0x215c0ea422d845a 0x8b439743cb8b36 0x18844c1845c845b 0x67615c819c88bb) (w 0x1afe36688530d8d 0x1cba363c6611595 0x278c00a472f8512 0xf8c18447e78b36))) (q (q (w 0x8421f1c6950a52 0x141a112c17d044a 0xccc19445079186 0x1fbe03186c08fd7) (w 0x5ea400c1e50535 0x1ecc3dd472f8e5e 0x18c411682348f67 0x102c4ab422d848e)) (q (w 0x7a60f4850c8817 0x15a41bb85a711e9 0x109446b47bb8866 0x205626f8918884b) (w 0xc2a1f1c7e707c5 0x10842b4430b855a 0x153e18d854e8ad3 0x178a07cc59f01f1)))) (q (q (q (w 0x62c25945e38556 0x1f9e2118a1e8967 0xb8a3bec23f0ef9 0x168c12b42e3879a) (w 0x134e27e84d284af 0x115a27ec3830d25 0x108c44344578546 0x11ac012896c8d27)) (q (w 0x12140bc824b046a 0x92e128846482f3 0x273240dc5a3146d 0x10b42d3484f8b3e) (w 0xae211802a8b4f 0x2281c4210a05 0xaa41e74001821e 0x1cde13d8736879f))) (q (q (w 0x101c31589911465 0x8c44484648c57 0x143a428c4070842 0x1abc0f6848b8916) (w 0x100c157865110a2 0x8c2038465080a 0x101c23286190842 0x182a428c4210046)) (q (w 0xab446784330c32 0x21440118465056e 0xe8c339460b8842 0x1b542d186d08747) (w 0xdb412c89f890b3 0x15a421082b7066a 0x224c30a822e84b3 0xc5c40e82430b22)))))) (q (q (q (q (q (w 0x964540833f141a 0x182c2b48433119e 0x19d219ac8510842 0x167c3ca445988b2) (w 0x167c36a460b8f26 0xd7c27f481d8dae 0x13fe038851886bf 0x21463b3859f0ed1)) (q (w 0xd2407f88630e1d 0x2ac40a783ef06b2 0x1f9434585b70f4e 0x8d40f880bb0246) (w 0x11940118423045e 0x224c1448287036a 0xcd41218a81052e 0xdcc0dac94709fe))) (q (q (w 0x43c098422f8486 0x55436187e50263 0x90e41c80c11536 0x13dc37c844510d9) (w 0x16d41e086ed0dd6 0x76c53d806104ae 0x1bcc37786e10666 0x90e41c82430d72)) (q (w 0x1a7c1b9cad10f15 0x245430287fb021e 0x23ec21c43ef9072 0x11b401282c50076) (w 0x1d7a012c4230b36 0x1fec1f7876315a2 0x53a01dc839122a 0x1f942db803b13fe)))) (q (q (q (w 0x8d40f880bb004a 0x61c0c280d7063e 0x91413b829b1126 0x13fc007824310f6) (w 0x251c41c84230b36 0x961178335036a 0x1de436483730f1d 0x2a0401285188077)) (q (w 0x422c81c6804b 0xe1c1f040018336 0x1d6437e80ff029e 0xbac19582eb0002) (w 0x232c13b887a8003 0x54428e819b0dce 0x874000875b0e06 0x108c0da84ff066a))) (q (q (w 0x210c405822f0a22 0x1fec1e081230ce2 0x35e3f285b7122a 0x1c240a98a810d9d) (w 0x168c38540d781ae 0x21640a9821d8e1e 0x251c06b8a810487 0x11140c8883481af)) (q (w 0x1fec38386f9064e 0x76c48a82570782 0x1c3c38585a30666 0x166c4a384ff02a6) (w 0x223a06bc0d7045e 0x53c05d8925048a 0x1aec07f87e50b6e 0xcd406b86c910b2))))) (q (q (q (q (w 0x1464540894709fe 0x91405d888e81af 0x5542db86f5029e 0x119436b898b0fca) (w 0x251c27f8335073e 0x2a0406b8025036a 0x8c1cf8464804b 0x1d9a06bc947004a)) (q (w 0x90a0dac7630b46 0x8c4a38a8101ae 0x91c1124023804a 0x8c123829b0046) (w 0x1c442d0870a804b 0x8c123889281af 0x8941168024844b 0x20ac56840258046))) (q (q (w 0x1eac0328a23045f 0x90e2d086d70f0e 0xeec29181790ce6 0x15542b78011074e) (w 0x2ec3188187140e 0x844540829b046a 0x91c112822d004a 0x214c3d242118046)) (q (w 0xf641c542258f02 0x18143fd8661064e 0x3843c58a7b0fca 0x18419988a90f46) (w 0x214c3d586cd00ca 0x8c1d3817b04ee 0x281c0088a81001e 0x5e41128a0903e2)))) (q (q (q (w 0x18c40c3856f0a46 0x5f411a80bb0a02 0xe9c1dd82470536 0x844011872f0aaa) (w 0x19415c822e82f7 0x5ec361875f0eb2 0x2ec2918179044a 0xeec31882350ade)) (q (w 0x14040c38011074e 0x2a04503855502fa 0x8c123872f0536 0x2b42011c0250422) (w 0x24c41af40259262 0x5ee0f3829a82f3 0x19e2011c9470045 0xb842c942119316))) (q (q (w 0x283c3ca422580be 0x175c175841c845b 0x8d62a48326845f 0x122122c59b1145) (w 0x77c2cd8447142a 0x2c606a80b08093 0x3561f988ad07e9 0x1d2a123c2191481)) (q (w 0xd404e425781a2 0xb86425838e806b 0xaba18fc8a90ae5 0x19842f243358a8a) (w 0xe2415c825686e7 0xcec22e43898716 0x14c404943ef8a12 0x1f9c4538aa087eb))))))) (q (q (q (q (q (q (w 0x233c452441d9306 0x1aa20a2c419028a 0x1c4303445988e6 0xd440c44ff83b6) (w 0x104420c824f1226 0x181c3664501882a 0x116438745198d82 0x54c3858707043a)) (q (w 0x146603880230a32 0x148e19981530e15 0x8c1278a050c75 0x17fc34d86b10472) (w 0xe0c1f386350c5e 0x1d422a4c23900e2 0x147411b45938046 0x1b3c0a98708846f))) (q (q (w 0x7ac01980428a3b 0x140421489250067 0x10e20c8411082a 0x1e4a214c3cd08f9) (w 0x37a23ec78b0e32 0x37e2cd805f00e2 0xaf2122c8c30489 0x21540da87c90746)) (q (w 0x53c06880008747 0x16e4440851d0b7e 0x16dc402864f104e 0xe8c3f28599122a) (w 0x60388237001e 0x1b4436a89670d99 0xe8c29185188747 0x2741d38001102a)))) (q (q (q (w 0x6140c38011124a 0xa440ef81eb02fa 0x1444011800f03ae 0xe8e2e887e4813b) (w 0x273c21c83cf0065 0x2744a883cf924a 0x151c460858b048a 0x108421185310a86)) (q (w 0xac44d7409d8086 0x120419685f50536 0x9162cd81ed06f2 0x93c5068035067d) (w 0x15241d140358d1e 0x246c0a780110b6e 0x14940f5893b01be 0xcb401a8a77124a))) (q (q (w 0x8dc007859b0872 0xd601184230842 0x82c046800900b9 0x7ac49d852d0312) (w 0x244c1e7892506da 0x111425280350856 0x12f42c88103099e 0x10c211809d0046)) (q (w 0x40e0f68378806b 0x1a3c4a881d70001 0x44288830b079e 0x8c25e80350092) (w 0x10c2118421013a 0x40c4a88ac08003 0xd4223800103da 0x604e8023097a))))) (q (q (q (q (w 0x40e082071389 0x26ac4424001813a 0x16cc2e2880b14c6 0xb5c3a940358b8e) (w 0x207c01180350e8e 0x1a441f040358b8e 0xd2401a85f10efa 0x1c0c386870f0df6)) (q (w 0x249201ac02302a2 0x17c435386ed0226 0x1b7c37986f10692 0x8dc00780350dce) (w 0x8c53b84210002 0xd653689510846 0x1d2024c1510df9 0x1d201ac951006a))) (q (q (w 0x7ec4aa409d92a2 0x54410e870f0df6 0x108c011800f138a 0x44e4a88a9e8207) (w 0x168c44f812d1579 0x1b7c37983490be2 0x40c37386d90dde 0xd404e8113138a)) (q (w 0x108411b802312a2 0xd6211800f0002 0xac417181430be9 0x166c434846d0896) (w 0x5ac3a540438086 0x22140fb81fd0e92 0x20945228326813b 0x2a2c25a82e5013a)))) (q (q (q (w 0xd3c0e280430892 0x207c1e087fb04c2 0x6440c981991016 0x20342e285c70b92) (w 0xa5c13b859b029e 0x60c0c3892505ee 0x4403881d702fa 0xd40f581ed03be)) (q (w 0x3c01182370002 0x1d32021c4210846 0x2ec06880f705c6 0x9dc17b84af0086) (w 0x440388925052e 0x77c0f58183030a 0x108c007803503ae 0x421082370046))) (q (q (w 0xd60a886fa8003 0x21e43e540438dbe 0x276345880b110a 0x25207bc43f11b9) (w 0x204ac4cb134a 0x40e2008001873e 0x1e4423e8a6b0f19 0x62c23641138ef2)) (q (w 0x1c3c4b387068287 0x3643c5416b8e16 0x3663c9878d0ef2 0xd24409864701a5) (w 0x8fc01186fa8307 0x11141cc41fd8db2 0x18142b588ca840f 0xd3e19984fe85ef)))))) (q (q (q (q (q (w 0xaba1ccc0b301e5 0x1eaa1d1c63d13f6 0xa7624c829d0972 0x1e243ce8a3b0ef5) (w 0x1b5a1e7c453089a 0x113636486d509d6 0x1ee43c98a4d0de5 0x40c27d44a58f0a)) (q (w 0x11a60c58468896b 0x160c27b821901d9 0x8c54a86fa81db 0x1bdc38286fd04f6) (w 0x176410a841a84f7 0x14cc2d18561149e 0x954141441b898a 0x184c20d821904f6))) (q (q (w 0x131426183c708ea 0x205c49c884f0d1a 0x168c37f86f70e0a 0x37213dc5330126) (w 0x1c0421080e1076e 0xd041a383450e06 0xd8c32f843f11ba 0x86426285d90b62)) (q (w 0x1bdc3828939109e 0x24c38485a30dfe 0x158c2af81fd0a66 0x1f5c29989670b46) (w 0x14cc2d184e702d6 0x199c27c40dd8e1e 0x11e416785610507 0x293a167c2770b46)))) (q (q (q (w 0x175421f84730506 0x1c1421b832d0b56 0x108c10a85a30dee 0xd9438080d311ba) (w 0x1314167827b0752 0x213c33f869704ee 0x3741d387cf1272 0x1c3c29985a30126)) (q (w 0x8561fe83c681bb 0x1c241fc89f70e05 0x1bfc37b84b90bb2 0x13dc13b823284f7) (w 0x8e411e827b0b06 0xef419688f10abe 0x10cc21a83a71226 0x1a5c33f83f70a22))) (q (q (w 0x14cc2d187cf0d46 0x18da119c0230df6 0xe3c46e86590572 0xff4178834907a2) (w 0x108c381870101a2 0x8c37d82330842 0x37429986ff0e0a 0x1c3c2d187e50cc2)) (q (w 0xe9c30d87008467 0x7f436c88f10762 0x3741fb870f0466 0x1fb43f0853681bb) (w 0x9b422041fd8336 0x16ac0b185d500d6 0x66c54681fd03b2 0x7f61cb895280d7))))) (q (q (q (q (w 0x1a0c32e853901ed 0x3de17682eb0b5a 0x5740b086750e3d 0x25f40eb80de8467) (w 0x107c386423d83ba 0xa0e369815304f7 0xa0c017841f153d 0x8c10780a70142)) (q (w 0x9ec0a985dc8507 0x3ec3d9806684f7 0x2fc54f89b10206 0xa437880230ea2) (w 0x1cec038827b0506 0x1ecc000802884f7 0x108c3c1400184f6 0x24ba141c02901a2))) (q (q (w 0x7142b582f7137e 0xb3e2cc88270386 0x9dc11c82f70451 0xb3c0eb82990536) (w 0x1d42167c5990bfe 0xb3a141c0230506 0x1d443ce877500e2 0x1d9408782830046)) (q (w 0x413d873b0f22 0x28444578ac88003 0x1084014427b8842 0x159421a40018002) (w 0xb3e11f82288507 0x25220d4c56d0351 0x26cc40042f78206 0x1ec2cd8001112a)))) (q (q (q (w 0x3442c9434780be 0x108c3c18347029e 0x40c3d987e50b6e 0x45568aae868f) (w 0xd2c06483228003 0x61a380008647 0x43c386841f0ec9 0x10843c8800101fe)) (q (w 0x61c0be89928003 0xd9611f881a868f 0xa21cbc2e50919 0x137c01b40018002) (w 0xd41d386a08053 0x4a40b740378046 0x76c0ff43b78256 0xe435c816903ff))) (q (q (w 0x8c4a488ef0dbe 0xee42118693002a 0x1bcc23985a3114e 0x1bd201cc6eb0776) (w 0x1bcc00080cb148e 0xecc1dc83a70072 0x228a01cc3bb0dd6 0x1bbc26c88c3099a)) (q (w 0x265c1d988a70072 0xfe454a8a928073 0x25d404987d10abe 0x1a5c24f84ad032a) (w 0x245444087cf0972 0x76c14540cb8b46 0x1b9c45788ef0d72 0x1ba437186db0196)))))))) (q (q (q (q (q (q (q (w 0x32e01186df0602 0x20b43e182eb0dcd 0x18540ed833300ca 0x12dc18988bf0d72) (w 0xf744d3828911de 0x1bb406586f51032 0x1bcc37785a30dba 0x108c2ce8a1709b6)) (q (w 0x229c1dd83b9074e 0x492065c4550072 0x136c283412586aa 0x160c23886ef096e) (w 0x20cac55f090e 0x6542988533024a 0x1bcc1d983a70846 0xee445786e10776))) (q (q (w 0x1a8c34b85990b72 0xe437680cb0f9e 0xc6404f80b6824b 0x9f436c8987086a) (w 0x229c211812504ee 0x22bc06586e10766 0xd54395409f8772 0xee41dd84230c56)) (q (w 0x165c1898424816f 0x184435a82770002 0x285c36f86dd0336 0x1bd405b80fb0046) (w 0x1bb44538423013e 0x22bc01c80cb0dc2 0x168c476409f8772 0xeec3798423013e)))) (q (q (q (w 0xccc0ed82bc813f 0x1b74032824d0dde 0x1b8401c86ed142e 0x1ae404f86e70196) (w 0x2064453842311de 0x1fec4bb40b78772 0xccc49589150562 0x183400041258b46)) (q (w 0xfdc31080150db2 0xeec37983b901ca 0x1bd404f80cb0dc2 0x22041c94195816e) (w 0x138c2cf8915024a 0x107435c80610022 0x1bbc25c819f0db2 0x2dc37a859f032a))) (q (q (w 0x1b8404f86e705d6 0xeec37984230196 0x121a04fc0390dda 0x5447740b78a66) (w 0xccc29886b914a2 0xe9c21182c712ce 0xe422386ed114e 0x1bac1dd86f308e6)) (q (w 0xf744da40cb813e 0x88c01185290a56 0x1bac1dd86f3074e 0x1bd401c809f088e) (w 0x10d2065c6ef0196 0x14cc37a88190b4e 0xee41d3842312ce 0x41dd86f30dde))))) (q (q (q (q (w 0x32e04f86eb0196 0x180a092c819060d 0x1cdc28d81fb03ee 0x1f3c40b86a30d1a) (w 0x1bd42cf88f10a66 0x1b6c000843d024a 0x49637986eb0dd2 0x26a20cac3f701c9)) (q (w 0x8e40ca86f30b3e 0x1a8c1d380cb0fa2 0xeec379859f0f9e 0x294400a80e4832b) (w 0x1bd40ca8531033f 0x32c3708125088e 0x229c01c86ed013e 0x4961d383bb0772))) (q (q (w 0xee4092881901c9 0x13444d341258196 0x32c45383b91032 0x103c36e4125824a) (w 0x8c36f81d703ce 0x143c13b886e832b 0x11c435c8195052a 0x1a8c11c855f13ca)) (q (w 0xe9c3e787d10d2e 0x32c461809f0dd6 0x49437a859f0766 0x20cac3bb0de6) (w 0x6542988533033e 0x111c06581250dea 0xeec3798039013e 0x108c401802a8073)))) (q (q (q (w 0xe421184330072 0x24c44bb409f9472 0x5432b88ae8197 0x11cc4bc86ea824b) (w 0x168c0ee84f90dda 0x5a423981fe832b 0x25e44a486eb0dba 0x168c01186df0846)) (q (w 0x248a0cfc09f0dde 0x7740ffc6f505f2 0x1bbc0ed86ed0846 0x27c3778333013e) (w 0x7fa111c6f3033e 0x1bac2398333058e 0x108c1118011142e 0x67c376809f0dde))) (q (q (w 0x4040ca419f8de6 0x1f3c000867f1272 0x206419680150dea 0x10cc21b88af07ee) (w 0x168c01c84231202 0x1ae204fc09f0dde 0x27e379809f033e 0x27e04f80390aa9)) (q (w 0x1aa080c19b1589 0x22040fd81f303f2 0x166448a8101104e 0x40610c85aa80d7) (w 0x1d3a0cac1030b39 0x17f20cfc6ef018a 0x1e4a0f9c22906e6 0xe3c1a486e70762)))))) (q (q (q (q (q (w 0x9343e441ff871a 0x27413b80011576 0x202c007810f04c2 0x157433d409d8206) (w 0x41a08abb0bda 0x10fc093851b009a 0x183c32f808f050a 0x174c2d885310b5a)) (q (w 0x9dc10c88e302c6 0x207c2e2868b0aea 0x40c3cc815d0b8e 0x98407d87f4809b) (w 0x3c04e878d009a 0x64c45c85c51016 0x8c53a819b0f32 0x13620080110332))) (q (q (w 0x43c384806f0f19 0x1be0a780fb01fa 0x1e8c3b884070099 0x15e2026c0110336) (w 0xd2c04d8285025e 0x58c2e985ad0c1e 0x1e3408782610432 0x8ac4c08169009a)) (q (w 0x64c0ae85751172 0x66c3b887990332 0x210c40583830022 0x1362e385b30b8a) (w 0x3c41981b11575 0x28c41b4804d0002 0x9dc34581690aa6 0x53c2e2880b04c2)))) (q (q (q (w 0x64c2d58809037e 0x1e642b5816702ba 0x95453a819b0ee2 0x21da026c0230022) (w 0x95402685a114da 0x29b43d6404d8022 0x5b40d880e4811f 0x9640b6409b8206)) (q (w 0x8a204ec4070206 0x5a40f9412f9046 0x3c062824d0f46 0x8fc0b6809b074e) (w 0x58e08180230e9a 0x28440b68819158d 0x28c408181630dda 0x6e4047867b0b3e))) (q (q (w 0x167c42f408f8f5a 0x1eb404784010f62 0x8e411d804c811f 0x185c18589ce809b) (w 0x1d340fd856b0002 0x1d843b887990046 0x139c3e4853f0802 0x23c2d087b10206)) (q (w 0x8ac026822682c7 0x17242d983c102c6 0x1c405f806f0b8e 0x1d84011874d0372) (w 0x1f242d087b10802 0x136376808f09ce 0x1341e685010865 0x16843e487b10206))))) (q (q (q (q (w 0x122026c08f09ce 0x9343af40498832 0x18d42ff822902d2 0x19411f80c512fa) (w 0xcf41e286c30dc2 0x5b421a82b7065a 0x1d6c04d800f0206 0x124370406f813a)) (q (w 0x5b403784151226 0x40c0dc867b036a 0x1340cd802314ea 0x3c1a484768093) (w 0x211405480650002 0x273c16e82d50d86 0x104440c842d0eb6 0xcb408183f7080e))) (q (q (w 0x25f441483d080df 0x31400086770eb6 0xc5c00786e10146 0xeec1e687d900ca) (w 0x1b0c506833f074e 0x1bc23f88cf0866 0x124536853f065a 0x1340cd802314ea)) (q (w 0x1c42024c4010206 0x55c387406f82ae 0x7bc40e806f0b3e 0x39420b831b0c3a) (w 0xecc23288a71186 0x1241dd83bd0072 0x7b4259829a8073 0x1bba037c42d08ca)))) (q (q (q (w 0x1b4406b808f82ae 0x12403783cd0b42 0x7ac4a28297050e 0xa5c1438a6d01ae) (w 0x26e024806f0536 0x35a051c1570dad 0x94404d40a982ae 0x20a037c04900de)) (q (w 0x26e19687ab00ca 0x167c2e080830f51 0x27e4000860b0136 0xcf41b68629103a) (w 0x10d415b88c7065a 0x62c22384d50b36 0x119402581ed049e 0x1bd2041c00f074e))) (q (q (w 0x16841218755018a 0x26e3398023001e 0xe403782510105 0x28c37a40398092) (w 0x55c368406f8b42 0x35c0f5806f0dde 0xa6c0248a6d079a 0x1be01c8297050e)) (q (w 0xa6c03781ed08c9 0x11da01cc0490072 0x1a54000834900ca 0x230c1fb881d0c16) (w 0x10cc196833d0ca2 0x62c26a859b086e 0x12c0f684470536 0xe4024804d14da))))))) (q (q (q (q (q (q (w 0x200c025802a80df 0x1bc00784230866 0x1192037c0390092 0x168436840a38aaa) (w 0x16843a741638dae 0x28a0f9c0230eaa 0xe6024803900de 0x21442d08a6d0ec5)) (q (w 0x66c02480391462 0x16843d04039809a 0x2fc04f40498f36 0x1d4a037ca77009b) (w 0x28e011874f0b46 0x86614f82a114f9 0x88e37a859f0de5 0x8ee3aa859f0ea5))) (q (q (w 0xaba121c5a10de9 0x14241d286210c9a 0x9f60a9816284b3 0x273c21a84150065) (w 0x1eac2d087a4850b 0x63c00d82c4852b 0x12141e4846b0037 0x119412587c512e6)) (q (w 0x3c06885f902ca 0x63e03881f303e2 0x63c23283bb12e5 0x6e4272846505a6) (w 0x24920c7c59d0072 0x8341858951050a 0x8c0c78289051a 0x3c4492418f9182)))) (q (q (q (w 0x29c05081eb030a 0x8c144828d0416 0x3c6460818f0522 0x28412c82ad063d) (w 0x8c10588110156 0xa1c13e80d6830b 0x11940f58187030a 0x23040c7829101e2)) (q (w 0xb4c2a5856e81e3 0xa544e28291030e 0x1c42fc848302ca 0x3c23281f301a2) (w 0x3c42cd84230206 0x3c646081f10072 0x1a7402d418594da 0x219c34a82ad0c52))) (q (q (w 0x2405580af0142 0x111c011820b051e 0x8c11d40ab8096 0x1bc24182fa831f) (w 0x25440c7802300e2 0xe4055823b850e 0x3c402588c103e2 0x8ec10640ab830a)) (q (w 0x8c0c2804b0156 0x3c446081f10072 0x2492055c0f103da 0x20642a38381078a) (w 0x61619e83391186 0x111c294858d0869 0x284081818506f2 0x82c057828d03da))))) (q (q (q (q (w 0x3c40118289041a 0x2055c8c10156 0x1bc11440f191f2 0x1940e385eb0b66) (w 0x63c40e816912a2 0x8c14d8239138a 0x167c3d4406f8072 0x29b402581858f56)) (q (w 0x20c21c404b80de 0xa6c53684b301ca 0x12e0f6804b067a 0x1262037c52f0001) (w 0x230c2454083846a 0x7b420886af1032 0xbac1ac420b8096 0xcb419e851d0106))) (q (q (w 0x40c01c8071086a 0x82c2c884b7051a 0x82c15b40838096 0x5b2105c04b0206) (w 0x20c2c5820b11a2 0x12c04e804b0206 0x16843d6404b92ca 0x13b433940838f62)) (q (w 0x2a2105c3270932 0x1bbc0b18235850e 0x7ec0fc88408477 0x59c0ad823b0ec6) (w 0xbbc3b981f302d2 0x97c11a876283f3 0xe424c849703f2 0x202c0b1808304ee)))) (q (q (q (w 0x7e602586ef0ce2 0xefa11ac04b0475 0x22e40fd85d50082 0x234c131825f0b56) (w 0x7e426082350ec6 0x9dc01c87730f6e 0x56c04180491182 0x12c0f9816902ce)) (q (w 0x97a024c6711016 0x1fdc05441f99172 0x3ec50e828e8153 0x8b4054825504c6) (w 0x76c19986f5100e 0xe440580490b42 0x12c0b188c104ee 0x70c0ed86728093))) (q (q (w 0xe40b180490bd2 0x92c49d40498096 0x8d62d0878e8153 0x8ee04182eb045a) (w 0x12212ac24b0535 0x1ba024c04b0152 0x1be1a0843b0a2e 0xe2c037823b0935)) (q (w 0x20c0f980ab0bf2 0xe9c40f85e90ce2 0x71c2f583bb001e 0xf2421a88af0072) (w 0x11942cd8049086e 0x314121406f8096 0x20e0f98023033e 0x10dc1dd800f00de)))))) (q (q (q (q (q (w 0x1be02584650b36 0xd0419383ed0475 0xf0c26387d90716 0xcb4232859b074e) (w 0x231419a857a833f 0x8ee2cd85710866 0x8ec1dd819f001d 0x11941148239074a)) (q (w 0x2314455419f83e6 0xeec47f87f10866 0x67c05d8083001e 0x16cc40f880500de) (w 0x1240e385eb0bde 0x12c232859b0072 0x15cc46a823a8093 0x11940248253079a))) (q (q (w 0x10ca024c59b0096 0x166c0e083cd0b1a 0x2ee460804900df 0x3ec08283f310a9) (w 0xf1421687d9095e 0x8744a88a6103ae 0x12c05d87c9036a 0xa3414482770b36)) (q (w 0x48205dc8c10092 0x15a44a8885503ae 0x12c3e481b5043a 0x20ec09d8a688243) (w 0x2ec03781208277 0x124146828904ee 0x6c110406f9182 0x71c0e1816503ae)))) (q (q (q (w 0x97c0fd8a188037 0x2ee000802304c6 0x1d6c1998397100d 0x23bc1e886c30e7e) (w 0x1d0437088a9018a 0x202c40f80bb0ec6 0x3c00d85e90bd6 0xeec1e480010b1a)) (q (w 0x25cc09d856f074e 0x2ac01c802304a2 0xa2413b859b0096 0x1bc4608049051a) (w 0x8040ed80568037 0x139202bc1c70386 0x6e02581b90036 0x6c242804b131d))) (q (q (w 0x215420387f48037 0x23a055c0fb020a 0x12bc037885903b6 0xa3410e80ab0f92) (w 0x9dc0248289036a 0x1be025801b1182 0xfb4219836d0509 0xb941758855080e)) (q (w 0x1fec440806f0416 0x87405582630c12 0xa3400d87c9036a 0x230413b80490512) (w 0x1c42cd804b0072 0x122200dc1030b3a 0x54c37d40398206 0x1be02586728093))))) (q (q (q (q (w 0x58c0aa86850de9 0x119403785a10152 0x1e5200dc04b0036 0x55c0b1404b846a) (w 0xe9c40a809a80df 0x5f42aa81eb030e 0x220a047c24b0536 0x10dc2f1802b024a)) (q (w 0x108c1dd89790866 0xae417087308177 0x8a2090c1f308e2 0xe3c32285ff0bf6) (w 0x2ec00781210572 0x4860f981690036 0x4841d380a90135 0x41a48083052a))) (q (q (w 0xb4c00d80bb001e 0x23c00d404b8096 0x12e00d80bb0096 0x164429f842d05a1) (w 0x5dc2a18195093a 0x2492047c1030046 0xe41e489f3051a 0x230204dc5550096)) (q (w 0x133c45484330b1e 0x12c081801b0136 0x28343ec848c8097 0x101c2b480390866) (w 0x1902047c421011e 0x58c1c680651042 0x11fc1d3832d0572 0x1ba04dc433086a)))) (q (q (q (w 0x22bc06b83c91202 0x3c041809b0812 0x25e404782950176 0x29b400d804b0842) (w 0xcb427f86b88097 0x25e429f80390dd6 0x29b4377884d0206 0x12c36f809f001e)) (q (w 0x4ba01cc01b0046 0x167c37a823f0762 0x1cc40eb88bc8097 0x1fec3e981c507ce) (w 0x5a43228641104e 0x1754335847a80df 0x8a2041c5110886 0x1cc2047c5ff01d6))) (q (q (w 0x23c33485350106 0x1bcc037838d075e 0x123c0b482b90096 0x1194273818f0036) (w 0x18d4122404b80e2 0xdfa037c10308ca 0x1bc041c8270bfe 0x1be0818071031e)) (q (w 0x19f455389b91181 0x5940148005000e 0x12c0c2844500de 0x108c53b800f0372) (w 0x6c2cd84210046 0x2072014c0390206 0x207c0ff404b82aa 0x914110862f0562))))))))) (q (q (q (q (q (q (q (q (w 0x29dc00784210902 0x423280230846 0x5a40c281650052 0x1be0818039031e) (w 0xe3c15c82450309 0x1bc04186350c8a 0x1c401480010692 0x29dc232818f0c16)) (q (w 0x108c0818421001e 0x872014c0390046 0x168c377406f82a2 0x23e1a0883c8107) (w 0x26e00d802912f1 0x1862054c8470001 0xcf414140298052 0xa423240bb83de))) (q (q (w 0x1bca014c0390036 0x8e42f340838106 0x2ae051829b0156 0xa401c839f00dd) (w 0x254144896e80df 0x2560f681330352 0x26c04a806f0105 0x6c0dc80390052)) (q (w 0xa340a9816a8053 0x133c29385970a62 0x10cc50682af074e 0x40c2808435119e) (w 0xa423284b510b2 0x119408189790036 0x40c4bc401b8036 0x6c06380288073)))) (q (q (q (w 0x2aaa00dc0290d0a 0xa600d80110206 0x1be00d8ab30021 0x42026c04d14e1) (w 0xa6a04ac01b05ee 0x6c028409b83c6 0xa6a090c9c501af 0x55c42c412f81ae)) (q (w 0x8741858083050a 0xa24146812f03c6 0x4844a8809500de 0x40c00d801101ae) (w 0x87402680aa8107 0xa3413b829b03c6 0x4844a8806f0512 0x406b801b0022))) (q (q (w 0x271405140838106 0x6c00881df0052 0x54436f40298106 0x25613c80108107) (w 0x77c090809b0369 0x4403782890052 0x258c26a40298036 0x440bd846480df)) (q (w 0x12a04dc0290036 0x26c0c5850d067a 0x13740f389510446 0x6c008802908ca) (w 0x26e1b880008097 0x6c00881e71389 0x77c01482550096 0x214c00dc01b0022))))) (q (q (q (q (w 0x1ebc4fa87928053 0x18a4331404b8036 0x254437940a390ce 0x35e15380008157) (w 0x2ae36a81550155 0x10e41fb83f507c5 0x10ec0c8823d065a 0x1fec25c849f095a)) (q (w 0x48600d89151102 0x6c22984510741 0x4ce53f87ee825f 0xad209dc01b0fb9) (w 0x15520b1c0231392 0x6c3f2416b8856 0x1eb434487b682ef 0x11b4071417b8036))) (q (q (w 0xa440c5817f0156 0x5ac211859b1182 0xe2c15882b9049e 0x205c40f800f071e) (w 0x95a055c01b0846 0x1fbc53c853b088a 0x34431c874f0d82 0x1d043f780a4830b)) (q (w 0x14b40f8892f0e8e 0x20140c280ab0682 0x3c19687e50b6e 0x154418488c30046) (w 0x108c210810302d6 0x21d2055c01b0472 0x61c2fa84b10562 0x77c00881a71126)))) (q (q (q (w 0x1f9440280ab0536 0xc240b180091442 0x108c210832d0b36 0x5ac2a888c310ae) (w 0x42055c01b0206 0x4d60ef8347026a 0x1f94402832d0536 0x6c05584490896)) (q (w 0x11b415881fe82c7 0x93c0c5817f14ee 0x108c01184210b36 0x1d1c0528740830b) (w 0x58a099c2290266 0x40078449030a 0x108c40b881f0156 0x29e20b1c01b02d6))) (q (q (w 0x61606886390fde 0x594234822502f1 0x205c2d982390266 0x58c0ea81850b6e) (w 0x20142cd88c310ae 0x3c01181030fca 0x6c2108423065a 0x289c1788a2c8267)) (q (w 0x13e4238897f0226 0x5ec099829b03ae 0x19fc44e816303aa 0xcb42cd87cf102e) (w 0x5ac2118421001e 0x408188c310ae 0x9a055c01b0156 0x1a0a099c44509a6)))))) (q (q (q (q (q (w 0xc8c06887150e92 0x2a6a0b1c10f029e 0x19a0c7c421018e 0x1d7438b80d111ee) (w 0xaec0c781630e82 0x18c19483270566 0x205c40f8423001e 0x1f9432788050b6e)) (q (w 0x28341b1832d0036 0xa6a0b1c0230156 0x17c00881e71366 0x43c0688067150a) (w 0x58c36486c30d82 0x283401187e50b6e 0x10842cd800f0156 0x1ba055c01b0846))) (q (q (w 0x166c231806f83ce 0x63e090800082c7 0x108c007842b05e2 0x1f436741958036) (w 0x440b186d1032a 0x1b5c055805f00e2 0x1f621086c90206 0x42434183a90715)) (q (w 0xacc15d83d9033f 0x1f4194832700ce 0x205c3f2881f100a 0x1b2c0b586d5065a) (w 0x34421086c90d7a 0x6c211800f0d82 0x2ac081816280fb 0x69e00d89c682c7)))) (q (q (q (w 0x20141948941064d 0x1d2446187e506c6 0x32406880cf0e2a 0x53a0d4c01b065a) (w 0x16dc34180d3012e 0x1f941b180011496 0x1d2c35588c30266 0x69c38a87490eaa)) (q (w 0xacc0d48339065a 0xb9c176800f0576 0x56c2fc40d38036 0x230a099c15d02be) (w 0x4bc3d0415f86c6 0x4241eb815f0d06 0x6c15d82b300ce 0xc9c0d480d30266))) (q (q (w 0xcb400787e5100a 0xc9c1ec838f0036 0x207c2db8805029e 0x440d488170fca) (w 0x5ac03e806302c6 0x40c1968423001e 0x1ff2069c01b0842 0x26c4385412f8036)) (q (w 0x64428f86f903e2 0x1efc258843b0022 0x166c00088570796 0x1f405581030842) (w 0x1c741d4868282bf 0x57c2bf87970f52 0x3ec1ec81090716 0x16dc4138153029e))))) (q (q (q (q (w 0x1f942cc881f0d1a 0x34c0d382e5102e 0x4bc15d82b30562 0xcb40b5807d00c6) (w 0x25a400d8423001e 0x6c196807d00c6 0x57e2bf800081a7 0xac4159838701ee)) (q (w 0x1f944028329064e 0x1c543a487430eaa 0x32406880cf04ae 0x1f403181a701a6) (w 0x40c1968423001e 0x1aac0cf40d38036 0xbb4173814f0f32 0x25f411982b30576))) (q (q (w 0x22041948327030a 0x245440f85b7100a 0x34c02588170fca 0x108c007832d0842) (w 0x6c03e806302d6 0x54c20f87028097 0x1f4055804b0842 0x1f606e870a8097)) (q (w 0xc8a055c0230095 0x110c32e85ad0be6 0x1b406f8191095a 0x6c152816100d2) (w 0x10841e5817881a7 0xcf419681030846 0x1eb20b1c01b0156 0x13dc1e587a50c3e)))) (q (q (q (w 0xcb421080d303ae 0x205c40f87cf0cfe 0x1f940b1864f0b6e 0x6c08180ab067a) (w 0x1eac09087a481a7 0x10ac19681030c3e 0x48600d80ab067a 0x34a0c2ca2d0f59)) (q (w 0x614069c1d5096e 0x166c238897f0242 0xcf40b584230842 0x34a0cfc5110156) (w 0x34e28884210b36 0xae444e81bd08bd 0x1eb43d188170276 0x166c09080d302f2))) (q (q (w 0xcf419684230842 0x34e00d819f0156 0x7c0088071025d 0x25fc49581810562) (w 0xcb4211859b01a6 0xb1c1e5878c81a7 0x1e5419684710243 0x2ac19e878f0206)) (q (w 0x11cc090412f8842 0x1e3c097897f0f16 0x166c06987930f2a 0xcb408184230842) (w 0x34e055833d02d6 0xcf408184210795 0x282c3d141218156 0xbac14e4179830a))))))) (q (q (q (q (q (q (w 0x6f409d419f8036 0x44c0cf818502f2 0xcb4211859b02c6 0x220440b889d02d6) (w 0x4090817b122a 0x108408180ab067a 0x7c1b741138036 0x61c04280451346)) (q (w 0x6340c082c50042 0x644089897f1256 0x2ac19d84230b36 0x37c194401f8242) (w 0x25fc49582b1030e 0x8619684230b36 0x13dc09d84931459 0x58c08980df03ae))) (q (q (w 0x4840bd801f0042 0x1f3c3f2867f100a 0x40c21080d30002 0x2ac19e816b065a) (w 0x7e211800f0036 0x2372010c423001d 0x34e00d83490a66 0x1d344aa868f0dd9)) (q (w 0x41b881f10046 0x1ebc3d889cf01a6 0x7c055816b0f1a 0x6c08184210042) (w 0x440f080de8227 0x25f433a80710322 0x220400f80ab065a 0x6c0908113122a)))) (q (q (q (w 0x4bc4bf847c81bf 0x205c44e80df0f1e 0x5ac21184210b36 0x8400f80ab067a) (w 0x7e00d89310036 0xe8206fc47d0ef1 0x189c1798303060a 0xca401e806d0b5e)) (q (w 0x6c3f28805064a 0x84c4bd888c807b 0xf41c288f10472 0x14cc46e851b069a) (w 0x1a3406f84450002 0x205c33f8697113a 0x1c6c3ca878f0f9e 0x10ec3bc87930eda))) (q (q (w 0xcf400f89cf06c6 0x108c196816b0156 0x6c24784210206 0xff426183a0807b) (w 0x1a4193406d8036 0xaec15989ad0d56 0x43417683e081bf 0x48608483228227)) (q (w 0x13dc07f81b300a5 0x130c1ef8587061a 0xc1e385bd07fa 0x1a0c19380690b5e) (w 0x1e9438e87970242 0x20143278001088a 0x19fc351881f0b6e 0x1f3c40b87e501a6))))) (q (q (q (q (w 0xacc15c829f0876 0xf6a001c01b0576 0x44c34185af042a 0x207c2db864f0242) (w 0x41a488170fca 0x1e7c39287a9088a 0xae415982bb0006 0x98a001c01b053e)) (q (w 0x2ac3b3810f09de 0x18cc3af405382d6 0x13bc055412f8ec6 0x4222812f130a) (w 0x22742dc805301a6 0x1efc21d88170b32 0x4442b84b10322 0xc19282e50bea))) (q (q (w 0x7c4e78363007a 0x5ac055807b067a 0x6c2cd8103065a 0x1d1401187548007) (w 0x4081843b0ed2 0xc9a029c01f088a 0x1c42fa812f9332 0x1114039805282c7)) (q (w 0x1c9c0b180110d1a 0x193c09080030f42 0x201440b881f0b6e 0xd8c01e84210fca) (w 0xcb4055801f139e 0x1eaa01ec01b0206 0x1edc01e8a270a9a 0x205c44e843b0006)))) (q (q (q (w 0xcf400f87e5100a 0x6c081816b0156 0x2002001c423001e 0xeb4341403d8472) (w 0xb1419285cd001a 0x1412006c01b0562 0x13cc2b08643075a 0x594006846d08e2)) (q (w 0x58c008803d14fe 0x16dc402864f0242 0x19fc34b85b3103e 0x1ebc38f87990ee2) (w 0x1d343e788170fca 0x273c1b1833b032a 0x108c196816b0156 0x7c00184470b36))) (q (q (w 0x36011801b0042 0x24c458812d02b1 0x14f42e780ed090e 0x6bc17487c1078e) (w 0x220423c8495092e 0x77433f86970d46 0x1f3c48a82c70972 0x1e243b6871b0f1a)) (q (w 0x10ec03d800d0f26 0x2ac00f89cf06c6 0xc210832d02d6 0x27b2006c01b0042) (w 0x12541938121097e 0x193c44082b30576 0xbac40f85b7100a 0x205c3f289150196)))))) (q (q (q (q (q (w 0x1dcc390879b0f5a 0x10ec010800d0f1e 0xcf400f89cf06c6 0xc210832d0156) (w 0x1a425d400d8036 0xaec4be8121092a 0x201432788810566 0x2454065881f0b6e)) (q (w 0x1ec411688170fca 0x1c9c3bb87950f6e 0xc00687870f42 0x7c4e783630876) (w 0x108c19680ab067a 0xe00d84210206 0x1ad40fd81bf0641 0x20fc000400d8036))) (q (q (w 0xf62948000803f 0x2029c52d0001 0x14442254069888a 0x24e288820e80e7) (w 0x157a055c51106c1 0xd4400040cb8036 0x4b61a9800081db 0x16020acc35b0001)) (q (w 0x6c2c141638036 0x5e600d858482d7 0x20c0c5110419 0x144422441858a8a) (w 0x6564708000831b 0x24ba0cfc8670001 0x6c4aa41a78036 0x6be00d85cc8353)))) (q (q (q (w 0x19b20d9c9dd0001 0x6c3e741b58036 0x6fe00d87d0837b 0x205a0e3c01b0b31) (w 0x6c09141dd8036 0x78600d89148247 0x20f1c6950001 0x144433b41f393c2)) (q (w 0x65e28881968403 0x27da105c3090001 0x6c023420d8a22 0x83e28889ca808f) (w 0x2109c6290001 0x14440d042158d5a 0x87624880008343 0xfa2111c01b11b9))) (q (q (w 0x253400042258036 0x9e01380008467 0xb4a11ac01b1161 0x29a4000423b8a22) (w 0x90e39a8000847b 0x24ca104c2090001 0x144406642458036 0x92e2dd8000819b)) (q (w 0x128212ac01b089d 0x6c46542578036 0x9f600d8abc84b3 0x1f8a142c8fd0001) (w 0x6c32142918a22 0xa76288854e852b 0x200ec5110039 0x6c1364015802a))))) (q (q (q (q (w 0xa9e00d86b284db 0x88215ac01b1025 0x144408f42218a22 0x9be288826e823f) (w 0xbc215ec5030001 0x6c12e42c78036 0x19e00d806684bb 0x1afa168c01b0945)) (q (w 0xf8c00042d38036 0xb9628889f085c3 0xb8a173c5110f75 0x6c01242e38a22) (w 0xba600d8736804b 0x116206ac51101a9 0x6c35042ed8036 0x60e00d818285df))) (q (q (w 0x2103c2070001 0x14441e742f18746 0xbde28884a485e7 0x132207bc01b01ed) (w 0x6c01b43038a22 0x9961328000806f 0x2182c01b0ab1 0x6c4984125824a)) (q (w 0x6e00d806a860f 0x10e2000c0a30001 0x772025c4330096 0x1374037406b8b66) (w 0x28e0de86a280df 0x5da184c1fb034d 0x11c3a5430b8cc2 0xc4e08282b4861b)))) (q (q (q (w 0x1d5447889bf1271 0xfdc1dd87530362 0x23bc36041b1874e 0xef404f815782ae) (w 0x6c437d8423114e 0xbd420682008363 0x12d436042f5855a 0x1d2405e86de8633)) (q (w 0x5e00780170e2a 0x4e400b82e30b85 0x1d04189810507f6 0x193c1e883d30802) (w 0xe9c3a381770cc2 0x5e0d8800f0df6 0x2f61f6836d0401 0x6c4082c3cd14ed))) (q (q (w 0xa744898a768403 0x5c2038201041e 0x20a100c1b10206 0x1bec107829d1226) (w 0x6c40818017080e 0x88400984568107 0xaec15984670716 0x1d2c33088270562)) (q (w 0x159c0bb81c705a2 0x16443a680730052 0x22a4180829d05ea 0x5c20382010106) (w 0xe9c38a87490206 0x1b7a009c1b1001e 0x22a420283cd02ae 0x19841e887470842)))))))) (q (q (q (q (q (q (w 0x6c400783a702ee 0x5e0d881050df6 0x1d34039c0b70e9d 0xffc3a3820d04f6) (w 0xa04301408382de 0x304489808304fe 0x1bec38a874914ee 0x6c400781bd0d46)) (q (w 0x1d5400b875311e2 0x1b7a082c3a70026 0x5c3a98a49006e 0x20a01bc0130eaa) (w 0x244c1808475048e 0xe2c1668345006e 0x23c4065810505a2 0x198400b87531492))) (q (q (w 0x6f40bb86970d46 0x6c400780130eaa 0x1d0c38a87490df6 0x20242184013874e) (w 0xaec1a2883108ae 0x16dc168838b059a 0x1faa00bc1770cc2 0x260c3a786c10fde)) (q (w 0x201427e842104f6 0xba42a040378cc2 0x7dc12086030c02 0xe1c15c88630446) (w 0x9243a08017006e 0x5dc3a187150e92 0x77434686a30472 0x14cc0de86970196)))) (q (q (q (w 0x3c07383a711e2 0x244c1808013077a 0xde0aa86c0802f 0x1b7c14d808383d6) (w 0xe9c4788239002e 0x108422e8036802f 0x5dc33083d10e8e 0xf340078a770dbe)) (q (w 0x5c3a983bb0792 0x238a00bc013074e 0xf443a382e7051a 0x3c53b81770cc2) (w 0x1d540818419074e 0xda065c013002e 0x1d5408180cb083a 0x32e36f8013002e))) (q (q (w 0xcb4402897d0e8d 0x5dc066874d0fde 0xf3417184b50aae 0x5c3aa81030196) (w 0xc2c1e840138026 0x1b7c20c8034802f 0x32e0a98318806b 0x275437d40cd806a)) (q (w 0x1bea01ac035019a 0x10e02189d50196 0x260c14681450b29 0x10e01a80430206) (w 0x40c48980ef130d 0xa3436f804b052e 0x10c360803502aa 0xd602186c10092))))) (q (q (q (q (w 0x54c36f868f0d81 0x3d2021c6fb02a2 0x2ada024c2ad06fa 0x21a025c0b5026e) (w 0xc4310805900fe 0x1fe03880668063 0x1d2c3a68471004d 0x1d4c17680610276)) (q (w 0xf3419681db001e 0x233c3a78013077a 0x239c0b98433086a 0x9243a08aad0e52) (w 0x1b0402180350eaa 0x1fe2043c24f0d1e 0x131c347833f05be 0x10c0b98087062a))) (q (q (w 0x2d420b8652816b 0x1d2a043c043010e 0x75c012828b0e26 0xef4077800f0536) (w 0x21c01a875514c2 0x1b040b9874f0fde 0x3ca043c0430d1e 0x12e02c89130096)) (q (w 0x1d343a583070269 0x1d3c0308333004a 0x254406387290e82 0x1b043f78aad10ba) (w 0x108c00780430d1e 0x18601a8755010e 0x14a043c0ad1391 0xff406f40ad83e2)))) (q (q (q (w 0x1d3415e8747045e 0xa41c6874b050a 0x19843278a77042e 0x1c543a48177100a) (w 0x18436f80350eaa 0xddc1968013074e 0xfbc3a989cf06da 0x10c001841d001e)) (q (w 0x1d0409881768027 0xa6453b8747050e 0x18402184350842 0x22c02c805f114e) (w 0x10c2e58013011a 0x131c040401383d6 0xdc02180130c42 0x1b7a009c0610dbe))) (q (q (w 0xda02cc0610106 0x10cc21b86210676 0xde03086df0086 0x1d2c3a6806905c1) (w 0x5c014818f0aa2 0x1d1c0078a050826 0x10842118a770872 0xd43aa80370006)) (q (w 0xd600980610086 0x166c20b84130815 0x1b0419e84370872 0x18436f804302aa) (w 0x1d3c2aa8034806f 0x4e0098059006e 0x5201ac34100a5 0x1f4c0f040378812)))))) (q (q (w 0x16603282568087 0x1d6a006c00d00cd 0x1860d3801703f6 0x20621f8a570a35) (w 0x23c2041c5310159 0x5c3ca8793047e 0x25041ed408b818a 0x1fcc537825e811b)) (w 0xad83f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76171477238717773614653554),(1,1827025),(6,4243016879570935824406),(7,1753174),(8,1425454),(9,1490998),(10,121510666362994),(11,517963990832963606),(13,2535581007247792619711620637384738),(14,8191336271652905345139),(15,1062978720179241074),(16,1826902),(17,183),(18,508963388580306958),(19,8671014676764995158130),(20,56630755123222),(21,1035949424827359432),(23,84122707067025),(24,707149263868633225),(25,954877483903320209),(26,134152364900435),(27,121510464561266),(28,16980467943),(29,827016490278295077665666449422),(30,134155586912370),(33,359),(34,792727552393306248),(35,517970588104065111),(36,995412627986522262),(37,5792966772360890917000),(38,10200997911),(40,1450030),(41,134154512908402),(42,122059280818321),(43,747788327763868571996120236046),(44,463901001410535441),(45,66498447057536491931697290),(48,539798076422185381665561829398),(51,1745010702),(52,129208120270962),(53,311),(54,563013732679770189),(55,138554640253103),(57,594266229594006014790428229686),(58,102265051611194),(59,117659959230615),(62,9150666010240803037212),(63,3154329622),(64,67133519155187911042231414372339908647),(65,115456573587507),(67,122609775304859),(69,623996741243946144036853047321),(70,470967413034733159802061371443771611430918),(71,1932160244524965910),(72,139103120851144),(73,100067571810419),(74,2039854),(77,124259109585010),(78,16980517083),(79,14429650968),(81,381),(82,1288079525166628878),(84,8707921675711766282354),(85,981901281160478835),(86,52178486970847737922088278044371779639),(88,64987511238522682488291475),(91,4612231017211802509372),(92,1414234198319259698),(93,132507124875409),(94,67103500542411981167607923),(97,76171182144862937690120394),(99,1974425),(105,4612231017210795745367),(106,67103463626397585247453299),(107,842266599142613106),(108,7261716727097430492021553269448794),(109,76171108353380844201148551),(110,9150287690829002579996),(112,129207314825421),(113,8486466127797655748697),(114,16175038679),(118,118211795902578),(120,1135043460707270770),(123,1393953121746632990587090987503092396695109638),(124,113643639274792352479641625),(128,14315123794700279316514),(129,2072799),(136,999920078253801555),(137,190221619183627),(138,8634040080387332194393),(142,8634076146022420430995),(143,70730351788230511577882739),(144,12766687287315840819219),(145,416),(146,121510464987250),(150,120410819158130),(151,55497297290311987246705499096362401806),(153,247723820377620494),(154,1504331483661606992),(156,12765664862997775466522),(159,1558314196654506013),(160,1049460222970953873),(161,1071983718196256934),(166,11437499272096353927190),(172,120410684416114),(175,129208120033394),(177,1711436585663037532),(181,1711436585663037500),(182,139104395968728),(184,1324114368627269638),(185,132506050601113),(187,428),(188,1711436585662906428),(189,76171182126839185881825367),(192,102266796662899),(193,56826413126651923451830359),(194,136905641074802),(198,15436898419),(199,67405583999968052184440923),(202,8338928240844812271730),(203,8191336271657335070835),(206,12618090917005437362198),(207,9298276030116244635762),(208,6899902034917157068915),(211,30790016974870),(212,544983387359035417),(214,130305752514731),(215,48384350666807),(217,76171477279255118197964914),(218,409875400350056518),(219,132506051117201),(222,413),(223,66528238829624),(224,16712106137),(227,432),(230,101716571013262),(234,8781713157805590659281),(238,420),(240,424),(241,124259646742642),(244,8892402627796626956433),(249,1062978720179503218),(252,52174227238944534428444760434744049670),(254,8486502191785355919569),(255,846825948315481241548315213846),(258,1135039609732038801),(259,1058472916428152946),(260,9003065053099081228402),(261,9003029041347177382002),(264,104581381609640745281486940),(265,124259378307186),(266,76171182131349938308202610),(268,22414909487),(270,8671010165468786425970),(271,11585037196439035723823),(272,1044962120431878259),(274,1657386792259026961),(278,1135035763588563019),(280,8191349782456284315798),(281,1099009712664731762),(282,13872496542762007986201),(283,119859250954267),(285,138555177099379),(286,1139547610493157490),(289,8338874179505261527154),(290,4966629390),(293,1058472919582457970),(294,16175128798),(298,206716307021912),(299,463901001410535438),(300,32989308600346),(301,15772344495),(302,58830449360938),(306,121510330515570),(308,1071985919098724522),(310,463901001343385614),(311,846779546498056307),(312,136349912006776),(313,102815746990234),(316,2039983),(317,16175030425),(318,517946946456313882),(321,1085498366979866800),(325,563012083009323025),(328,7505115550093174195750185911320626),(330,66527433523256),(339,50583642456090),(346,517964540790104090),(347,132506051117268),(350,1053963273781780594),(351,12027736550504451858438),(353,69823509818040105039192202),(355,563013182521303127),(359,11437526291493953937430),(360,48384350666774),(361,8486466123397393989648),(363,103367622207080622914215958),(368,1099002568859426930),(370,6899902032168378056819),(374,36574175471421786637598734),(375,544999332492271641),(376,1058472920589369458),(377,1666451723256750181),(379,846825948315760485068392259672),(380,139103926206621),(381,126454307422310),(383,128656887865482),(385,116010692010099),(386,7708226811039945284971416212938800),(388,517946396499173398),(389,343),(390,69519949760647998655356982),(392,9298244509318174711965),(398,2039897),(423,4169428079252425007121),(431,100953940049995807582715918),(434,4464621029226359218201),(435,131951059927069),(442,122060489228445),(445,16174997679),(452,12618608874393092939858),(458,203417369329699),(460,7969700589106730524808),(461,15503909039),(466,136903225057464),(474,71939757254709658328088731),(475,14020088512500851777563),(480,3481903),(489,12618090910408166268998),(490,188030850195478),(499,1504258906229702670),(503,136904097112209),(512,2072763),(526,122060220375185),(527,1532061),(532,1121528813870055577),(543,194620672491619),(550,7505115550092362133623752429551632),(555,2332724718724998253256490438705158),(567,563012083009732650),(575,136904097628305),(579,563013732679901244),(591,13356005721448725102683),(596,136349912072312),(601,9298244509317503516857),(602,16979796113),(634,539769060099315557196938428422),(645,1071953479478657070),(649,138548129792015),(654,128653330612330),(656,16040943662),(658,131951865561200),(669,1504264404861640721),(682,2040024),(699,1950089428668301334),(702,1135039612953878729),(722,14351864145614343323654),(724,14499438098204019736582),(725,1747451634491162658),(726,14942159955973048975366),(729,3449143),(730,3481969),(731,3514655),(732,3547451),(741,1441929),(749,8191345281051921670291),(751,15089733922307694616582),(758,1540279456911474743),(763,1080983767806246939),(767,3547447),(780,16175161566),(784,14832697501),(786,120409073991837),(790,91276150149420264703877134),(799,136903963369680),(804,9150584977338918305944),(805,846816880043501910492797386774),(807,3514715),(808,132505984000209),(809,122059750998169),(810,1540153),(812,122408203798455938494070850),(813,183628039012422),(816,3514711),(818,129207314784410),(819,12616933425),(823,114361021636750),(824,3416427),(832,166029410197518),(833,247615514018863101733507317766),(834,2039961),(835,1507377),(837,3416435),(838,3449203),(839,1253521),(844,74962256253179167859998864),(847,1080983769819512859),(850,157231907782663),(853,2028466291749516060052333485178886),(859,8191345281055680241869),(867,129665780637790831972638742),(913,9150269686871960772624),(920,13208337187767973240879),(921,109411771653782901061181479),(924,8486502191235264069766),(926,71939757254709658328088714),(927,8855274904080005603375),(959,199027308986435),(979,138548935262332),(995,108203104088588605979025455),(998,1035947773545725979),(1001,3481959),(1002,16040878255),(1005,120409074057373),(1007,3547423),(1011,14430109900),(1012,104584701487576381735501911),(1013,1504264402646474766),(1014,11142315338119512449038),(1018,14765744282),(1021,3481935),(1023,93693927983656080322551830),(1024,12349464721),(1025,132506051084489),(1026,3514703),(1028,14351864159359312551942),(1030,2213875024314650247182),(1031,9335124487216131956941),(1036,16980353224),(1037,544997684231733304),(1039,3449175),(1042,100954161410866409458188302),(1043,3547439),(1047,3416445),(1051,13577366650333239574576),(1054,1932092624492707862),(1057,3416411),(1060,1053945128819335219),(1069,8486484158686758821927),(1070,12550643865),(1072,11142315338119445266446),(1073,13651153631026661179442),(1076,127008761438361),(1077,1071985919098314891),(1086,8191345281055680061587),(1088,3481963),(1096,12550799517),(1099,71032730830600308289519770),(1100,14020088508102268911676),(1102,3449191),(1103,1558296054712647739),(1107,14564384972),(1111,14832853192),(1115,1080990361923018823),(1116,247607957310063223078939344902),(1119,1053945679448522926),(1120,188),(1121,16174973137),(1122,14899937485),(1123,1117014767741542552),(1124,76473413581743949532987592),(1127,14899970249),(1132,2039953),(1133,119311374540934),(1140,999919527894032538),(1143,122060556312721),(1145,14899912912),(1152,122060287844497),(1153,76171219011303095710113958),(1156,132507124990184),(1159,2028456387322249135360833805762570),(1160,8781690634858845749382),(1161,14564294809),(1165,130854300278954),(1170,10470228112),(1171,995415378779332754),(1172,8634076146023963771018),(1173,130857387704518),(1174,1121527164602958040),(1180,563016481593065532),(1181,1507473),(1182,138548935098393),(1184,2028466291749552949036331521163270),(1188,15772401839),(1192,1441945),(1195,1085498367650988208),(1198,1558314197728321565),(1200,1396212645199396886),(1205,91282754799923772919242790),(1209,16711999704),(1210,4612231018310575874092),(1212,15772475614),(1213,511805451490984386646572047264784639754274),(1214,1504261105521393678),(1215,8781695141208057888977),(1216,1396163716999209010),(1221,1135026965348057115),(1222,8670987648018593210506),(1223,1080995317913796655),(1226,9150548933144977547322),(1229,1558296054712582203),(1231,8781713157805590659276),(1233,6493956555211755569288),(1237,11811659833),(1240,102816283861146),(1243,122060556312717),(1246,98416425255046),(1247,499769),(1248,61),(1249,1135029166519427228),(1250,2039984),(1255,14228791441),(1259,8670969634721742692491),(1260,1071985366658392239),(1268,1071983720075436198),(1269,139100771664026),(1271,8781704123664945242278),(1278,8043744303020015943879),(1282,9150548930945954291766),(1291,15503966383),(1293,157233317101590),(1294,14698127514),(1297,1135033558256771143),(1299,9298276032309361516649),(1308,16175128791),(1321,1932092074401251350),(1324,183632468164622),(1325,1612345298024849446),(1327,995414277254160537),(1328,14899937433),(1329,11437499272096421175318),(1330,1085495068377850032),(1331,1053928081825685531),(1334,2040049),(1339,117659959230487),(1342,183623408468015),(1343,1396163716999208998),(1346,1288079525166833686),(1352,12617900177),(1356,120960977617050),(1357,119856969154650),(1361,122060287484049),(1362,122056328028305),(1364,136349106503705),(1365,16175055023),(1366,1433753),(1369,1540271),(1375,122060488777873),(1381,103371644061172647422779414),(1385,827018908129600988872463540271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573877 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4ba05ac3a7002d 0x2262065c7eb0666 0x76c02c40a38146 0x8e413b80ac80b3) (w 0x3362108374815b 0x249a06fca5302ed 0x2943b440e787ca 0x16dc351816b0f2a)) (q (w 0x14a052c177037a 0x2ac00a40ef8aa2 0x3ce03f80108157 0xab41548621056d) (w 0x41606282ce81eb 0xc12098c9d90535 0xa6c14b81d704ee 0xa2403741378472))) (q (q (w 0xca2037c1e70532 0x3441ea412f825e 0x201410c413b8ed6 0x1bc396414582ee) (w 0x9720abc48f028a 0xa9415080110336 0x196c0e8416b8eae 0x5dc12e88050322)) (q (w 0xa7c0ab816b03ce 0x136c0abc2a50542 0x1dac0da876c82d7 0xa8414f84230842) (w 0x18643b8416f8546 0x1cb20b5c16f02d6 0x7a43624145828a 0x116c031832d08e2)))) (q (q (q (w 0x1fec3e9832b064a 0xa7c06883d50c82 0x1dbc3b582a50542 0x5be1bd84d902d6) (w 0x1cb40b4804308c1 0xa9414f816f0087 0x1dc20b7c16b0ede 0x10c26e816f02ae)) (q (w 0xa9414f816b0ede 0x1dfc12d813a8087 0x220422d832509d2 0x78440f889d0ff6) (w 0xa94150829f03ba 0x10c3b9876f028a 0x10c1cd813a8087 0x10e0bb8661028a))) (q (q (w 0x10e02180230e85 0x4ee0818589085d 0xd7409d892d0365 0xb0417e820b0012) (w 0x92c00f82af05aa 0x1a426f826905e2 0x28e4162413b82be 0x137c134801f01b6)) (q (w 0x1a409d82ab02be 0x137c134801f09ae 0x27f200fc03900d2 0x159c01340db8722) (w 0x36c01e81b30c7e 0xf601c815f00d2 0xf403484df1259 0x6cc16180f081b7))))) (q (q (q (q (w 0x267c05482a901b6 0x57c03484df03aa 0x7c0f9804f0072 0x13c156899e809f) (w 0x9a027c06909be 0xaac21784230902 0x129c01c82ad042a 0x84c0f1801f009e)) (q (w 0xc2ce402780d2 0x10ba013c4df004e 0x36c0d989fd0846 0xabc18d8317007a) (w 0x9c027803902be 0x8540be8956807b 0x137c15489e905b2 0x129c01c815f00d2))) (q (q (w 0xf4013801f009e 0x24ac46d892c803f 0x14004835d033e 0x5d400f81aa800b) (w 0x195453f4005800a 0x9e00981c70bfe 0x20bc13b81790421 0x5dc09180270c9e)) (q (w 0x1406b802307ee 0x21c003891102ca 0x3c2cd81e306ba 0x7c17085310846) (w 0x24b40cf40058842 0x109c2cd81e3000a 0x9e211841c800b 0x2a6a01cc4090871)))) (q (q (q (w 0x1a14128829b03d6 0x209419982d2807b 0xacc341812f08da 0xd2c1a182b10576) (w 0x207c3fd838b071a 0x29422881dd03c2 0x24940388133050e 0x8f42b7853114ee)) (q (w 0x5f40c382770022 0xa5c13c8013074e 0x29b42aa829b03d6 0xf42cd802304a2) (w 0xf63428423001e 0x1b5a027c8ef114d 0x21e49e8155083a 0x1c72052c4211291))) (q (q (w 0x2a60ad816114b6 0x2afa06bc043121d 0x54c36880db8842 0x45c09dc70b0a4a) (w 0xfc4204813a828b 0x55e2108159028a 0x8c20afc0230302 0x23a443e8007137a)) (q (w 0x10840a280af0012 0x199c0e1416b82be 0xf042d980711302 0x68c00881e103ba) (w 0x1d3c0f8819104ce 0x2bc00489290406 0x9cc09d40af828a 0x57c2108145015e)))))) (q (q (q (q (q (w 0x4ea057c16b0f02 0x12a0afc0af0fb6 0x26dc02d40318062 0x2cc204813d0062) (w 0x4ec20485db0012 0xfbc3684031828a 0x7ec0d487b502aa 0xc4377813b0e9e)) (q (w 0x55c0af87630046 0x2ab400840318f02 0x16e13b825e8097 0x2e60e780b90525) (w 0x554385841d0da1 0x4ea09ec6ef02a2 0x51409e80b10166 0x10840188357015e))) (q (q (w 0x5dc402812e8063 0x5a408240af865a 0x2ce09284328163 0x10d2092c3f70569) (w 0x4be08187e7082a 0x4f621980030871 0xe940c289cf067d 0x94c0e08437118a)) (q (w 0x10c32c4145879a 0x57e02185ac82af 0x16a20b5c0430b49 0x10c2ef416f8086) (w 0x606021897a82eb 0x20220c2c0431171 0x10c07b41a38086 0x6e021801a81ef)))) (q (q (q (w 0x71a021c04303f1 0x2cc21b41ab8aee 0x69a059c423077a 0x5b2041c1bf0106) (w 0x2ac493416d8206 0x6c608182f88157 0xa20dac1e50261 0xe6405541bf8182)) (q (w 0x10cc329840905be 0xabc48981530e22 0x10cc12780488157 0x262c03340499226) (w 0x144c3c3841f01a2 0x10243aa82d5073a 0x1c4421980230ca6 0xabc36b81530156))) (q (q (w 0x12415780551226 0x17b428a80528093 0x6a40ee81f1103e 0xec41b6837705de) (w 0xfbc3de8aa30f0e 0x87420f821080ab 0x1d54091808b1086 0x30401487ab0046)) (q (w 0xfdc3c387bd0762 0xabc4e788cf019a 0x8c3aa8aa300aa 0x55449e86d707de) (w 0x12602486f5010e 0x69c0bb85151079 0x15611f80c505de 0x22e12f803f04c1))))) (q (q (q (q (w 0x137414d818b0a19 0x1a412140ab83ce 0x70615c82448183 0x7ec13e89bf034d) (w 0x5ac22985aa83ab 0x7ec0c981990a36 0xeec2aa416b82ba 0xeec06e41998e46)) (q (w 0x10dc3888405002a 0x108c09787e7086a 0x24e41ff80dc802b 0xa3c54841e38aa6) (w 0x7f20f9c02703d3 0xcdc4e788a701da 0x240c292801501ba 0x23640c5817f142e))) (q (q (w 0x108c04381f302a2 0x9c40081e5013e 0xcec4538090802b 0x108c00a812f066e) (w 0x1f541848000802b 0x43c05286c88003 0x74c0c8805f101a 0x1b0c13b81cf13de)) (q (w 0x77c14d817f050e 0x69c0f880f08123 0x1b0c04887d50612 0xa1c14681df138a) (w 0x55405f81991566 0x249404f80230026 0x5a40d54015802a 0x54405f89790e0e)))) (q (q (q (w 0x27c01180130846 0x24600a8011004e 0x69c05188490df9 0x108c40c80870036) (w 0x1c1437b8013017e 0x1c2401180150022 0x9c048809f02a2 0xee4480408787ee)) (q (w 0x13c21940918846 0x25cc015404f8846 0xae048804f0776 0xac387823f010d) (w 0x54402780230026 0xae04f80270122 0xcf43f3814114c9 0x13c015852503de))) (q (q (w 0x65c3f34027804e 0xdc31084170812 0xae01389250846 0xafc020816f0c45) (w 0xc9c40d847902ce 0x89c11480970652 0x2fc03386bd0da2 0x201411f829502aa)) (q (w 0xe0c0e385ff02ee 0xeec1968aa900e2 0x10cc21a80e5074e 0x5400880270056) (w 0x8c0098423013e 0x9e03e8710802b 0x1b5436b89c11271 0xef4530402b82a6))))))) (q (q (q (q (q (q (w 0x25aa00ac0150846 0x108c00e403790b6 0x5f40c3846c803b 0xfc020825c809f) (w 0x1f615d808c8083 0x1c940ff83490242 0xec41d580e90f26 0x9dc0c18994810f)) (q (w 0x24e41a4889f0a66 0x21c37986e70dea 0xc21c83f70206 0x193c33085b7074e) (w 0x48c34582f302ee 0xc74211800f0842 0x2360c78760810f 0x4841a0807d01bd))) (q (q (w 0x16dc330864f00a6 0x69c0bb855103e2 0x8c3878a050826 0x1e4c3cf872502a2) (w 0xfdc04381030842 0x3a41d380030872 0x3c1d583b101d6 0x108401e40538846)) (q (w 0x14e029808700fb 0x257437783110db1 0x1408a843b093e 0xc21c8087003e) (w 0x193c37a86e7074e 0x108c091867102ee 0x16081842100a6 0x156c14b827702f1)))) (q (q (q (w 0x99407740918472 0xd0404881a703e2 0x1407182b901be 0x1a8c0118a0514ee) (w 0x3c04386f3037a 0xc21c83f70846 0x14c08186f5074e 0x162108087007a)) (q (w 0xbdc53b80550c95 0x1d1a029c1770cc2 0x23c0414087861a 0x24611f808f82ee) (w 0x14a04bc1bf0f51 0x3c21080050046 0x24400940538846 0x5940a1409194ee))) (q (q (w 0x1b5449d823914fe 0x6bc2ff82b102aa 0x25c0118753038e 0x25e00280210b36) (w 0x14c04b80230121 0x8600284230042 0x29dc00b84210dcd 0x8421186e5000a)) (q (w 0x14ec37540538046 0x7b402786b90dde 0xac411c829b03d6 0x5dc0d7808f100a) (w 0x1b9437980050b36 0x29dc01080530dbe 0x2b2a010c4230046 0x21c0ee80c5103e))))) (q (q (q (q (w 0x40c11d802080a7 0x3c002842100a6 0x8403e84230046 0xf4c1fc894080a7) (w 0x198432787e907c2 0x5dc06480cf028e 0x1ba40028349002e 0x1b9c21186e50db6)) (q (w 0x14c21081030dea 0x160108421007a 0x860b8815f0bc1 0x10e2029c0d10299) (w 0x37c1d38147024a 0xd240bb866107a6 0x8dc07b813880fb 0x19842db81210dee))) (q (q (w 0x5dc3278349027e 0x51c05a8438810f 0xd241ed813907ee 0x5dc3278795045a) (w 0x67415d80f6811f 0x5c16581770cc2 0x48c3458349072a 0xfdc15a83db0212)) (q (w 0x1f400b83a70872 0xbcc0bb864f0692 0x3c04781230d16 0x108400181030846) (w 0x2465568004811f 0x37a04bc0c70009 0xcc401f816708ae 0x70c0e282b1065e)))) (q (q (q (w 0x25440eb804f026a 0x1a7c03881330b36 0x71c4138177100a 0xbcc00980d100fe) (w 0x4404b81230d16 0x3c00280910842 0x1d6a01fc4230046 0x23c027c78d0036)) (q (w 0x262c34582f3007e 0x1c409181330d3e 0x1084008809700fe 0x4c06880910206) (w 0xfe2118023001e 0x2174013812b0055 0x19c11d824f1276 0x34401f809700e2))) (q (q (w 0x24400881030026 0x108c011800f000a 0x23e11b8a1a807f 0x10e41278a5f12a1) (w 0x4c0688acb074e 0x108400181770cc2 0x8c0078005007e 0x23434f40038846)) (q (w 0x10840018a1b150a 0x1e2c542875e807f 0x27e12a879e811b 0x13d205ac10d0d55) (w 0x27c05a878d0082 0xd0404c819f0876 0x17b418082b30576 0xe9c48983c5035e)))))) (q (q (q (q (q (w 0x5dc330801f000a 0x108408181bd0d2e 0x106211800f0006 0x1411b8a1b0095) (w 0x34421081770b6e 0x8c0098423001e 0x2d600d878c8133 0x1c43408789009d)) (q (w 0x1a7c4c581c7104e 0x7c04880111436 0x40c0bb85b70006 0x4c211800f01a2) (w 0x13e21080970046 0x13c01f8a850081 0x1c450d86811316 0x26409380910022))) (q (q (w 0x5dc2db8003003e 0x40c21081c7104e 0x4c211800f01a2 0x1a7a01fc0970046) (w 0x286c0e283e709e2 0x2340b4873100e2 0x25c01f80910022 0x5dc40285b701a2)) (q (w 0x77444e81c7104e 0x3c01180130842 0x127c381403f8846 0x21a4051843b0256) (w 0x17dc13b851d0f4e 0x19c420f88c10d1e 0xc00f812300ce 0x3c06881030842)))) (q (q (q (w 0x1c401180130846 0x1404b80910022 0x1c1c29d86ba8083 0x20142fb803b01fe) (w 0x344210817700ce 0x8c0098423001e 0x24400880710d1e 0x107c0208005012e)) (q (w 0xc210803d007e 0x2522002c24d0007 0xaec1e9403d8006 0x10fc32e815702be) (w 0x34c03681210226 0x19843278533058e 0x71c0bb87690fbe 0x1d9c36186e1096a))) (q (q (w 0xfe1a4875d0e2e 0x42020c00312f1 0xc2ce404f807a 0x30c07381b280db) (w 0x24603484df0806 0x65409682070181 0x25fa04bc00300d2 0xbc4157842f05ba)) (q (w 0x1a426f8407101e 0xc50b40998006 0x46417f40a38022 0x10d42198a1d017a) (w 0x6da05ec0030812 0x6743c940bf8006 0x52c05740c18f52 0x484023807d06d6))))) (q (q (q (q (w 0x1e4c15c82b5033a 0x16dc00787250f52 0xbcc0bb864f0cc2 0x11e00a81dd0d1a) (w 0xae40e083d9071d 0x273c1d3803880fb 0xfc41a0812d0716 0x5400780fb028e)) (q (w 0x1c9a01cc0030812 0x5740b0871f08de 0x90c10383f0815f 0x56c01040c38006) (w 0x10cc48088ae8043 0x8411540c98006 0x512010c1fb020e 0x33e00182530852))) (q (q (w 0x5aa052c0a50021 0x1a340e187ed087e 0x34e0e3882703ba 0x75c0dd805b0525) (w 0x10fc10d851a80b7 0x197c02d87ed01a6 0x4cc029816702ea 0x1a3441385b90472)) (q (w 0x69c0a481070b66 0x7ec03f81dd038e 0x8c00980d108aa 0x1b82069c015001e) (w 0x32406d83a700aa 0x8c0098015001e 0x11c4158822080ab 0x71411287eb02ca)))) (q (q (q (w 0x15406ec73f0d86 0x19fc06980710ec6 0x209c0bb8805037a 0x32c01f40e5838e) (w 0x5c16b81090752 0x201433080e50eb6 0x34422a807f02ee 0x5400780230026)) (q (w 0x1c43b187170eba 0x22ba01fc0d30ece 0xc064847f0792 0x37606e87628197) (w 0x3741f780cb046d 0x71c33f8805104e 0xfc03f81bd02ee 0x4c06880d300e2))) (q (q (w 0xc00a800f0046 0xe9c52c8436807f 0x14c010801905a2 0x20142d981490216) (w 0x3440bb81dd03aa 0x8c0098015001e 0x233c19f40198006 0x62010c003086a)) (q (w 0x1b8200cc03f08aa 0x1d9a069c155155a 0xad202ac0550196 0x10cc55183f7046e) (w 0x154030875b074e 0x34c36188010472 0x34401f80110032 0x5400780230026)))))))) (q (q (q (q (q (q (q (w 0x197c04040198006 0x41c0ba819302be 0x9f410f808b04be 0x16e40ee868d03f6) (w 0xfe0b3815b038e 0xfc00681490c59 0x71c2dc882700b6 0x7ec06881a70472)) (q (w 0x3c0ee85b300a6 0x360118013002a 0x3400881e70171 0x16e411c805302ca) (w 0x7740e381a70b66 0x7ec00a800f01a2 0x136c22a80230026 0xcf4066403f8032))) (q (q (w 0x5540a886c30dfa 0x21a02ac27b0dc2 0x5b431087690576 0xe9c16588030866) (w 0x34422a801701be 0xd243ae80230026 0xfc00c80550eb6 0x5e0018015001e)) (q (w 0x34c141833d0d85 0x260200cc01103ce 0x61402181a30202 0x218438281d902ce) (w 0x3f408581330386 0x7742d980d10292 0x3c0e385b9104e 0x2d201fc19b002a)))) (q (q (q (w 0x1a7c4c581330f12 0x3c0688149021e 0x16dc0688a1b002a 0x10e00a800f02ee) (w 0x8ac11c81650171 0x16e40ee85b3034e 0x26ac131405b838e 0x7440b281910452)) (q (w 0x344033805f03a6 0x71c2dc81dd0b66 0x8c0098015001e 0x4ec01f851c80c3) (w 0x34407980fb143a 0xfe0088015001e 0x2bc50d801b14cd 0x1dc09d809f0092))) (q (q (w 0x10142038409074e 0xaf406580c901b6 0x4400b80d1007e 0x5dc2db81bd0d2e) (w 0x8c0098015001e 0x6c4047401b8006 0x5dc2db801b0086 0x3c00980d10022)) (q (w 0x4c200dc023002a 0x6e00d84e303be 0x1fd4010830f0769 0x6cc0ac8091086a) (w 0x26403480db019e 0x8c4a484df012e 0x1cf201fc003003e 0x28744eb80c307d6))))) (q (q (q (q (w 0x137c00f80690812 0x231c10e40438006 0x10c49280cb0192 0x6c4a4801f007e) (w 0xc00b80150046 0x1da200dc003049a 0xfdc20381291132 0x3ec50e87f50dfa)) (q (w 0xe9c1a185ec80d3 0xcbc53e843701ae 0x25f4175810d065a 0x286c034875b0242) (w 0x1d74068801100e2 0x1a8c00d87610e2e 0x198440285b7037a 0x5400781770c9e))) (q (q (w 0x1a600180230026 0x138c06981b50d85 0x1a600d876300d2 0x252401f804300e9) (w 0x5c00a802300d2 0x15f201fc0030036 0x10d447982af0832 0x25f411b832d01ea)) (q (w 0x1d843ad80711436 0x16dc40280190006 0x136c02a801f02ee 0x34400b801b007e) (w 0x8c00a800f0026 0x5a402940178006 0x540078013001a 0x7742d9800d8046)))) (q (q (q (w 0x6e06881d48033 0x9b200cc0190021 0x1fa01fc1690ffe 0x52401f404381a2) (w 0x14e00a800f01a2 0x59412c89ab0451 0x16cc0e881d30322 0x79c02d406983ba)) (q (w 0x4c00a800f01a2 0x4c0fd80190046 0x10c007405b8046 0x2582021c013002a) (w 0x1b0a03ac1dd0b66 0xa429d83a70192 0x3c068875f0ec6 0x540bb88050026))) (q (q (w 0x29203fc0170046 0x71c2ff807f001a 0x1d7c0ce875a8103 0x524087803a810f) (w 0x8e4008801b1002 0x2040438a63001a 0x71c40286610bfe 0x3c068801702ee)) (q (w 0x360118013002a 0x3402a8aab0031 0xc2c04340198006 0x3426c801900b6) (w 0x5400780d1002e 0xbea006c0230026 0x246c0c882590072 0x2a441d382770052)))))) (q (q (q (q (q (w 0x34406d80c91002 0x198403f8013001e 0x5c011801502ee 0x102455689248033) (w 0x249200dc0030866 0x38401089130812 0x6c1d3838b0682 0x4c00780d10032)) (q (w 0x540bb8661001a 0x287438340198046 0x19c07d80fd00a6 0x4c00780d100e2) (w 0x540e385ff00fe 0x6201cc0170046 0x6601c801109c2 0x4b41f681ad1211))) (q (q (w 0x230c328818b1236 0x13640f380ab0536 0xc05d403b8006 0x19c07d8a1c80ab) (w 0x4402a8071124a 0x6426c827b0076 0x4c00a800f01a2 0x1b0a006c00d0046)) (q (w 0x1b2c341401981a6 0xa9c4cd80630686 0xb241fb80670d4a 0x8408781210152) (w 0x3444638a9b0d32 0x19842db8015001e 0x77444e81770c9e 0xa4046403b8006)))) (q (q (q (w 0x16dc0688aa3074e 0x1d6a02ac00302ee 0x17fc3e6807d00a6 0x5dc0e380670cc2) (w 0x3401e801100e2 0x5400780d1002e 0x1b0a006c0230026 0xaf201ec75f069e)) (q (w 0x200454881e5015a 0x82029c5b90bfe 0x17b41a080530d6e 0x71c2198435074e) (w 0x14e00181770cc2 0x249400dc9130035 0x1014204840703d2 0x3c009807f00a6))) (q (q (w 0x14e0068023002a 0xe602980390021 0xe9c12183410711 0x287405e8433022e) (w 0x111c0bb86610812 0x3c011800d002e 0x2322029c003002a 0x7a44638407119e)) (q (w 0x139406d80c90196 0x5400b800d0072 0xe2202dc00300a6 0x841d3830f0222) (w 0xc0118433086a 0x84202801a8043 0x3c029805b124a 0x198401c84e5002a))))) (q (q (q (q (w 0x6e00b800d02ee 0x14c492809d0409 0x1d9a00dc01b04f6 0x1d7c3b186e106ca) (w 0xa3400080608073 0x7941a087cd0472 0xa401c88011522 0x1541d380110712)) (q (w 0x6c55283ef1546 0x34400b81770cc2 0x8c0098015001e 0xf400840018006) (w 0x3c00b87630032 0xfc3e64029802a 0x17fc00880f300e2 0x9e401d4039838e))) (q (q (w 0x40148039155a 0x4c00a800f01a2 0x600b801b0046 0x6240e680451345) (w 0x23c008880103ca 0x19c02f81770b6e 0x411b800f01a2 0x8c00980150036)) (q (w 0x249455680f28053 0x3c00980d10052 0x8c0008237002a 0x106425940018036) (w 0xcf40f780bf0536 0x52403e87cc8053 0x6201cc015001e 0x4426e81e700d2)))) (q (q (q (w 0x19c02f801980e2 0x5dc3308a9b0072 0x4c0b9804d0052 0x6c011800d002e) (w 0x19ba006c0030002 0x17c00c833d03de 0x3c00980d100ce 0x8dc0008023002a)) (q (w 0x712000c01b001a 0x1c1c03281db02d2 0x10da006c70b0d76 0xc46340178006) (w 0x6e001887c8033 0x1ce2014c003112d 0xc4e140398006 0xf600189288077))) (q (q (w 0x192201fc00314c1 0xc08f40458006 0x14e001811c809b 0x51202ac00301a9) (w 0xc024405b8006 0x1260e580108007 0x42030c1b900f1 0x68400840638392)) (q (w 0x1a60e6801080cb 0x4203cc98d0021 0x6e4104407d8466 0x1360dc804c80ff) (w 0x14a040c1b9117d 0x200400840538372 0x460378010810f 0xe2a037c015001d))))))) (q (q (q (q (q (q (w 0x3140f88531006a 0x3c08a81a9046a 0x5dc33081bd0d2e 0x9436b40358dda) (w 0x38c56540258f56 0x22e0ff82b90182 0x2046c6c702ed 0xc0c01e408f8c4a)) (q (w 0xf6000827500ca 0x2048c1a50001 0xa1c00040978236 0x27613a80008133) (w 0x204fc2670001 0x6c00040a584d6 0x19603280008037 0x2054c9eb0001))) (q (q (w 0x1fc000407980f2 0x2ae137800080ff 0x2056c2730001 0x20400040af9362) (w 0x14e02980008103 0x205ac2e50001 0x107c00040b98802 0x2fe44880008177)) (q (w 0x1f2000c0110001 0x1e2008c09f0aa2 0x1e3a03cc52110d6 0x6341a4807901b2) (w 0x100c0968a9880f3 0x4604d801080fb 0x1d4c3a680730ea9 0x624042892480e7)))) (q (q (q (w 0x18c02e829b049e 0x1b403284050092 0x5401e80bd0fea 0x3640a482b4807b) (w 0xfdc196817b06be 0x2341d3813d002e 0x405c80d1007a 0x201400a801300de)) (q (w 0x13c0f087d302ee 0x2940318298802f 0x1260348086807b 0x12401583f70041) (w 0x25c0368027007a 0x19c02f81770cc2 0x4009806f01a2 0x5c07d80b9009e))) (q (q (w 0x58c0fa81808043 0x4f4299886307ee 0xe9c1d488b71446 0x1e4046839501be) (w 0x2e40688021008e 0x4c03780150002 0x1f4c0de86a30d2e 0x13c0ee868d03c2)) (q (w 0xca000c01701f6 0x12c4928017939e 0x2ec03e87f5080a 0x274008850a8043) (w 0x69c1af81f100be 0x11411c817f065a 0x12c40280d10536 0x8401d817700a2))))) (q (q (q (q (w 0x5446080b90176 0x13c009844700de 0x29446040018002 0x8602880be8023) (w 0x124010804b1249 0x3440a7805f0022 0x4c03781770b6e 0x8c04a800101f6)) (q (w 0x22bc54c40018146 0xf0403880568023 0x172c4d1402183c2 0x199445380548057) (w 0x198404540338192 0x740bb800f14ee 0x2bc01689a30066 0x12ac04880930016))) (q (q (w 0x644010868f03d6 0xaa005c06d0002 0x2c00380bb00c2 0x4048802103d6) (w 0x4036898f0322 0x446c80208017 0x222005c00b0322 0x174064801105b6)) (q (w 0x5dc330808b0052 0x7ac53b80ad031a 0x400480610d1e 0x2740538039001e) (w 0x92004c0b5000e 0x6c56983f71272 0x1132008c0710062 0x2014346801102a6)))) (q (q (q (w 0x24013817703ba 0xc0c0538039001e 0x27413b800703e2 0x405580ad016a) (w 0x1e32003c00b0152 0x1b52004c0b703c6 0x1f1a008c7a900b2 0x243d587b1144e)) (q (w 0x9c1b380110013 0x1f4c13b809900e6 0x24254401183c2 0x29c01780730522) (w 0x9dc02981f10142 0x2b405580b5013a 0x1a340f087d30152 0x14c008400983ba))) (q (q (w 0x2405480ab016a 0x1e0058001000e 0x2b446c86851249 0x95a003c00b000e) (w 0x8a403882390d0e 0x1bc00980d102d2 0x2600081dd0b66 0x1bac3d4823901f1)) (q (w 0x7b40638a6d0536 0x1a5c00480b90f56 0x1e0378007037a 0x286a004c0db0da9) (w 0x36c36b400b876e 0x2437940118dea 0x5440a980110016 0x2e05c823a8013)))))) (q (q (q (q (q (w 0x9a008c04d011d 0x2c05c80110012 0x16dc00980d1002a 0x1040de86a302ee) (w 0x1c42004c00100de 0x1c0a005c79501fe 0x1e32008c709058e 0x3fc094812b1132)) (q (w 0x5ec50d800b0022 0x6f435181770b6e 0x7c4040400b80de 0x26414b8239034e) (w 0x34400480b90016 0x104000806f0026 0x10c0004009800a 0x8c004800701f6))) (q (q (w 0x1b9c34786c8800f 0x1bc42d8793020a 0x1cca004c0230026 0x1ac058400b92ea) (w 0x236405d89248023 0x6c00c80168037 0x5e05d8925002a 0xbec0b481eb00e9)) (q (w 0x29dc0098001124a 0x2ec0208023002a 0xaf42018016803b 0x7400380bb124a) (w 0x121c0ec800a802f 0xd411484b9106e 0x9dc0f5829b0472 0x640018a771182)))) (q (q (q (w 0x6f433f845500ee 0x48c33881dd0b66 0x1c00284a90a4a 0x8c009801d0002) (w 0xec022832d124a 0x6c00a80b9002e 0x257436c40058176 0x1ec00880090dda)) (q (w 0xc49284a905f6 0x5405c80770032 0x48c42181dd0b66 0x2ec011801300de) (w 0x6c00e8017000a 0x1634780038002 0x1d2c19981db05d9 0x4360874f0ea6))) (q (q (w 0x2cc007827b00b6 0x8c001800701b6 0xa2c020874c8013 0x1d3c3aa800903b6) (w 0x36c05c80010d82 0x26001827b0046 0x1fd42028913007d 0x24068806701f6)) (q (w 0x4059800f00e2 0xa004c003000e 0x1fc1ae400b818e 0x14c41d383c50106) (w 0x121c138803f026e 0x1e9c28e85f70972 0x19c46080bb04ee 0x20bc05c801f00e2))))) (q (q (w 0x240f085b50246 0x344005805b0002 0x14059800f0026 0x460118003000e) (w 0x64407d80ad0019 0xdc010806701fe 0x240e3882700e2 0x4c068800b0002)) (w 0x1c00280b3001e 0x880230006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h95 h96 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2573877 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1260,(R Z2355 u48 48),Z3581⟩,⟨Z395,Z1520,(R u84 Z2680 84),Z3827⟩,⟨Z625,Z1905,Z2898,Z3950⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2166,(R Z3198 u61 61),Z4120⟩⟩,⟨⟨(R u65 Z127 65),Z1344,(R u127 (R u112 Z2411 112) 127),Z3641⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),Z2730,Z3868⟩,⟨(R Z665 u79 79),(R u39 Z1965 39),Z2946,Z4009⟩,⟨Z1063,(R Z2220 u123 123),(R u63 Z3266 63),Z4151⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1415 u20 20) u32 32),Z2512,Z3721⟩,⟨(R u15 Z519 15),Z1780,Z2762,Z3901⟩,⟨(R Z721 u80 80),Z2064,Z2991,Z4034⟩,⟨(R (R Z1151 u31 31) u55 55),Z2258,Z3445,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1470 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨(R Z561 u79 79),(R u98 Z1839 98),(R u127 Z2847 127),Z3924⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2115 u97 97),(R Z3093 u59 59),Z4060⟩,⟨(R u84 Z1214 84),(R (R Z2302 u47 47) u61 61),Z3505,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,(R u112 Z2359 112),Z3594⟩,⟨(R Z403 u80 80),(R u96 Z1530 96),(R u84 Z2691 84),Z3833⟩,⟨(R u15 Z631 15),(R u34 Z1917 34),(R Z2907 u128 128),Z3956⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2191 u47 47) u59 59),Z3220,Z4125⟩⟩,⟨⟨Z139,(R (R Z1366 u31 31) u59 59),(R u112 Z2463 112),Z3677⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),Z2739,Z3876⟩,⟨(R u16 Z674 16),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨(R (R Z1071 u81 81) u86 86),Z2226,Z3319,Z4156⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1428 84),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3735⟩,⟨(R u15 Z525 15),Z1799,Z2779,Z3908⟩,⟨(R u16 (R u15 Z726 15) 16),Z2076,Z3003,Z4042⟩,⟨Z1159,(R u112 Z2266 112),Z3464,Z1159⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1479,(R Z2642 u123 123),Z3792⟩,⟨(R u16 Z572 16),(R u39 Z1855 39),Z2871,Z3932⟩,⟨Z935,(R u34 Z2125 34),Z3112,Z4064⟩,⟨Z1218,Z2313,Z3538,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1286 u81 81) u90 90),(R u112 Z2367 112),Z3603⟩,⟨(R u1 Z417 1),(R u96 Z1643 96),Z2706,Z3842⟩,⟨Z637,(R u98 Z1936 98),Z2912,Z3960⟩,⟨Z1023,Z2198,(R (R Z3224 u125 125) u128 128),Z4130⟩⟩,⟨⟨Z185,(R (R Z1390 u95 95) u123 123),(R u112 (R Z2483 u80 80) 112),Z3684⟩,⟨Z455,Z1746,(R Z2750 u125 125),Z3883⟩,⟨Z703,(R u39 Z2017 39),Z2965,Z4024⟩,⟨(R u18 Z1083 18),Z2233,Z3328,Z4161⟩⟩,⟨⟨Z244,(R u96 (R u84 Z1438 84) 96),(R u34 (R u18 Z2560 18) 34),Z3741⟩,⟨(R u15 Z531 15),(R u34 Z1811 34),Z2793,Z3914⟩,⟨(R u16 (R u15 Z778 15) 16),Z2093,(R (R Z3017 u90 90) u114 114),Z4047⟩,⟨(R Z1179 u95 95),Z2276,Z3488,(R Z1179 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1496 u95 95) u125 125),Z2647,Z3803⟩,⟨(R Z612 u80 80),Z1872,Z2878,Z3937⟩,⟨(R Z940 u20 20),(R u98 Z2151 98),(R (R Z3120 u123 123) u128 128),Z4093⟩,⟨Z1235,(R Z2325 u125 125),Z3543,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1299 18),(R u112 Z2371 112),Z3632⟩,⟨(R u1 Z424 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨Z653,(R u98 Z1944 98),(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨Z1037,Z2211,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4143⟩⟩,⟨⟨(R u1 Z205 1),Z1394,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3706⟩,⟨(R (R Z510 u66 66) u90 90),(R u39 Z1763 39),Z2755,Z3895⟩,⟨Z716,(R u112 Z2054 112),Z2971,Z4030⟩,⟨Z1129,(R u112 Z2254 112),Z3339,Z4165⟩⟩,⟨⟨Z288,Z1453,Z2610,Z3765⟩,⟨Z548,(R u98 Z1828 98),(R u127 Z2834 127),Z3918⟩,⟨(R (R (R u16 Z803 16) u32 32) u48 48),Z2106,Z3086,Z4054⟩,⟨Z1186,Z2294,Z3495,Z1186⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1507,Z2664,Z3813⟩,⟨(R Z617 u80 80),Z1888,(R Z2884 u55 55),Z3943⟩,⟨(R u84 Z952 84),(R u98 Z2158 98),Z3191,Z4114⟩,⟨Z1247,Z2335,Z3575,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,(R u112 Z2356 112),Z3582⟩,⟨Z398,(R Z1521 u32 32),Z2681,Z3829⟩,⟨Z626,(R u34 Z1910 34),Z2901,Z3951⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2170,(R Z3199 u61 61),Z4121⟩⟩,⟨⟨(R u65 Z128 65),Z1355,(R u127 (R u112 Z2414 112) 127),Z3644⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1668 1) 34),Z2732,Z3873⟩,⟨(R Z667 u79 79),(R u39 Z1971 39),Z2947,Z4011⟩,⟨Z1064,(R Z2221 u123 123),(R u63 Z3269 63),Z4153⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u84 Z1425 84) 96),Z2513,Z3722⟩,⟨Z521,Z1792,Z2767,Z3902⟩,⟨Z722,Z2065,Z2992,Z4036⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2261 112),Z3449,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1471 u31 31) u61 61),Z2621,Z3787⟩,⟨(R Z563 u79 79),(R u98 Z1840 98),(R u127 Z2850 127),Z3926⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2117,(R Z3094 u59 59),Z4061⟩,⟨(R u84 Z1215 84),Z2303,Z3506,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1282 u81 81) u90 90),Z2361,Z3595⟩,⟨(R Z404 u80 80),Z1536,(R u84 Z2692 84),Z3835⟩,⟨(R u15 Z632 15),(R u34 Z1922 34),(R Z2909 u128 128),Z3957⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2193 u47 47) u59 59),Z3221,Z4127⟩⟩,⟨⟨Z172,(R (R Z1367 u31 31) u59 59),(R u112 Z2466 112),Z3680⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2742,Z3880⟩,⟨(R u16 Z675 16),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R (R Z1072 u81 81) u86 86),Z2227,Z3321,Z4157⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1429 84),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3737⟩,⟨Z528,(R u34 Z1801 34),Z2781,Z3910⟩,⟨(R u16 (R u15 Z729 15) 16),Z2077,(R Z3012 u114 114),Z4044⟩,⟨Z1171,(R u112 Z2267 112),Z3465,Z1171⟩⟩,⟨⟨(R u15 Z317 15),Z1481,(R Z2644 u123 123),Z3793⟩,⟨(R u16 Z584 16),(R u39 Z1866 39),Z2872,Z3934⟩,⟨Z936,(R u34 Z2128 34),Z3117,Z4081⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2320,Z3539,(R u96 (R u84 Z1225 84) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1290 18),(R u112 Z2368 112),Z3604⟩,⟨(R u1 Z420 1),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2707,Z3849⟩,⟨Z638,(R u98 Z1937 98),Z2920,Z3981⟩,⟨Z1025,Z2200,(R (R Z3225 u125 125) u128 128),Z4131⟩⟩,⟨⟨(R u84 Z186 84),(R Z1391 u123 123),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3686⟩,⟨Z486,(R u39 Z1751 39),(R Z2751 u125 125),Z3884⟩,⟨Z705,(R u39 Z2021 39),Z2966,Z4026⟩,⟨(R u18 Z1087 18),(R u112 Z2250 112),Z3333,Z4162⟩⟩,⟨⟨(R Z268 u2 2),(R u96 Z1439 96),(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨Z541,(R u34 Z1813 34),(R (R Z2802 u86 86) u114 114),Z3915⟩,⟨(R u16 (R u15 Z779 15) 16),Z2096,Z3071,Z4048⟩,⟨(R Z1180 u95 95),Z2281,Z3489,(R Z1180 u95 95)⟩⟩,⟨⟨Z329,(R (R Z1497 u95 95) u125 125),Z2652,Z3806⟩,⟨(R Z613 u80 80),Z1877,(R Z2880 u55 55),Z3938⟩,⟨(R Z941 u20 20),(R u98 Z2152 98),(R (R Z3122 u123 123) u128 128),Z4095⟩,⟨Z1236,(R Z2326 u125 125),Z3553,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1303 18),Z2374,Z3635⟩,⟨Z429,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨Z654,(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨Z1038,(R Z2217 u123 123),(R u127 Z3260 127),Z4145⟩⟩,⟨⟨(R u1 Z206 1),Z1397,Z2488,Z3716⟩,⟨Z512,(R u39 Z1764 39),Z2756,Z3896⟩,⟨Z717,(R u112 Z2055 112),Z2977,Z4031⟩,⟨Z1130,(R u112 Z2255 112),Z3341,Z4166⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1455,(R (R Z2615 u55 55) u59 59),Z3769⟩,⟨Z554,(R u98 Z1836 98),(R u127 Z2837 127),Z3920⟩,⟨(R u18 (R u1 Z833 1) 18),Z2109,Z3087,Z4055⟩,⟨Z1192,(R (R Z2297 u47 47) u61 61),Z3496,Z1192⟩⟩,⟨⟨Z353,Z1509,(R Z2673 u20 20),Z3817⟩,⟨Z618,Z1898,Z2888,Z3944⟩,⟨(R u84 Z953 84),(R u98 Z2160 98),Z3194,Z4116⟩,⟨Z1248,Z2336,Z3577,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,(R u112 Z2357 112),Z3591⟩,⟨(R Z400 u80 80),(R Z1526 u32 32),(R u84 Z2682 84),Z3830⟩,⟨Z628,(R u34 Z1911 34),Z2904,Z3953⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2172,(R Z3200 u61 61),Z4122⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u59 59),(R u127 Z2420 127),Z3665⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),Z2733,Z3874⟩,⟨(R Z668 u79 79),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2948,Z4013⟩,⟨Z1069,(R Z2222 u123 123),Z3317,Z4154⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1426 96),Z2525,Z3724⟩,⟨Z522,(R (R Z1794 u97 97) u103 103),Z2768,Z3904⟩,⟨(R Z723 u80 80),Z2067,Z2994,Z4039⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2262 112),Z3462,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1473 u31 31) u61 61),Z2632,Z3789⟩,⟨(R Z564 u79 79),Z1852,(R Z2855 u103 103),Z3929⟩,⟨Z917,(R u34 Z2119 34),(R Z3096 u59 59),Z4062⟩,⟨(R u96 Z1216 96),Z2307,Z3524,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1283 u81 81) u90 90),Z2363,Z3596⟩,⟨(R Z405 u80 80),(R u96 Z1542 96),(R u84 Z2693 84),Z3837⟩,⟨(R u15 Z633 15),Z1929,(R Z2910 u128 128),Z3958⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2195 u47 47) u59 59),Z3222,Z4128⟩⟩,⟨⟨(R u84 Z173 84),Z1370,(R u112 Z2472 112),Z3682⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),(R Z2747 u125 125),Z3881⟩,⟨(R u16 Z687 16),Z2011,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨(R (R Z1074 u81 81) u86 86),Z2231,Z3325,Z4158⟩⟩,⟨⟨(R u65 Z238 65),Z1430,(R u34 (R u18 Z2551 18) 34),Z3738⟩,⟨(R u15 Z529 15),(R u34 Z1802 34),Z2782,Z3912⟩,⟨(R u15 Z735 15),Z2080,(R (R Z3015 u90 90) u114 114),Z4045⟩,⟨(R Z1176 u95 95),(R u112 Z2268 112),Z3467,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1490,(R Z2645 u123 123),Z3795⟩,⟨Z595,(R u39 Z1867 39),Z2873,Z3935⟩,⟨Z937,(R u98 Z2145 98),(R (R Z3118 u123 123) u128 128),Z4083⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z2323 u125 125),Z3540,(R u96 (R u84 Z1226 84) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1293 18),(R u112 Z2369 112),Z3613⟩,⟨(R u1 Z421 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨Z643,(R u98 Z1942 98),Z2922,Z3983⟩,⟨Z1027,Z2205,(R (R Z3226 u125 125) u128 128),Z4132⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1392 u95 95) u123 123),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3688⟩,⟨Z498,(R u39 Z1752 39),(R Z2752 u125 125),Z3885⟩,⟨Z706,(R u112 Z2051 112),Z2968,Z4028⟩,⟨(R u18 Z1089 18),Z2252,Z3335,Z4163⟩⟩,⟨⟨Z275,Z1447,Z2594,Z3756⟩,⟨Z542,(R u98 Z1826 98),(R (R Z2804 u86 86) u114 114),Z3916⟩,⟨(R u16 (R u15 Z782 15) 16),Z2102,Z3082,Z4049⟩,⟨(R Z1181 u95 95),Z2283,Z3491,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1499 u95 95) u125 125),Z2653,Z3808⟩,⟨(R Z614 u80 80),Z1886,(R Z2881 u55 55),Z3939⟩,⟨(R u84 Z950 84),(R u98 Z2154 98),Z3177,Z4097⟩,⟨Z1239,(R Z2328 u125 125),Z3560,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,Z2375,Z3637⟩,⟨(R u65 Z434 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2727,Z3861⟩,⟨Z663,(R u98 Z1949 98),(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨Z1039,Z2218,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4147⟩⟩,⟨⟨(R u1 Z207 1),Z1398,Z2499,Z3718⟩,⟨Z516,(R u39 Z1765 39),Z2757,Z3898⟩,⟨(R Z719 u80 80),(R u112 Z2057 112),Z2978,Z4032⟩,⟨Z1135,(R u112 Z2256 112),Z3375,Z4167⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1464,(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨Z558,(R u98 Z1837 98),(R u127 Z2841 127),Z3922⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2112 u97 97),Z3090,Z4057⟩,⟨Z1198,(R (R Z2299 u47 47) u61 61),Z3500,Z1198⟩⟩,⟨⟨Z383,Z1510,Z2678,Z3823⟩,⟨(R u15 Z621 15),(R (R Z1900 u97 97) u103 103),Z2891,Z3945⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2161 98),Z3195,Z4118⟩,⟨Z1254,Z2337,Z3578,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,(R u112 Z2358 112),Z3593⟩,⟨(R Z401 u80 80),(R u96 Z1529 96),Z2690,Z3832⟩,⟨(R u15 Z630 15),(R u34 Z1916 34),(R Z2906 u128 128),Z3955⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2185,(R Z3201 u61 61),Z4123⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u59 59),(R u112 Z2462 112),Z3670⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),Z2736,Z3875⟩,⟨Z671,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2958,Z4015⟩,⟨(R (R Z1070 u81 81) u86 86),Z2223,Z3318,Z4155⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1427 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3733⟩,⟨(R u15 Z524 15),(R (R Z1795 u97 97) u103 103),Z2778,Z3907⟩,⟨(R u16 (R u15 Z725 15) 16),Z2070,Z2997,Z4040⟩,⟨(R (R Z1155 u31 31) u55 55),Z2265,Z3463,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z314 15),Z1478,(R Z2641 u123 123),Z3791⟩,⟨Z565,(R u39 Z1854 39),Z2859,Z3930⟩,⟨Z934,(R u34 Z2122 34),Z3111,Z4063⟩,⟨(R u96 Z1217 96),Z2309,Z3536,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1285 u81 81) u90 90),Z2365,Z3602⟩,⟨Z406,(R (R Z1551 u86 86) u90 90),Z2700,Z3840⟩,⟨(R u15 Z634 15),(R u98 Z1932 98),(R Z2911 u128 128),Z3959⟩,⟨(R u84 Z1021 84),(R (R Z2196 u47 47) u59 59),Z3223,Z4129⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1389 u95 95) u123 123),(R (R u112 Z2482 112) u128 128),Z3683⟩,⟨(R u65 Z452 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2748 u125 125),Z3882⟩,⟨Z690,(R u39 Z2014 39),(R (R Z2964 u123 123) u125 125),Z4023⟩,⟨(R u18 Z1077 18),Z2232,Z3327,Z4160⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u84 Z1437 84) 96),(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨(R u15 Z530 15),(R u34 Z1810 34),Z2787,Z3913⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2089,(R (R Z3016 u90 90) u114 114),Z4046⟩,⟨(R Z1177 u95 95),Z2273,Z3475,(R Z1177 u95 95)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1495 u95 95) u125 125),(R Z2646 u123 123),Z3800⟩,⟨Z607,(R u39 Z1868 39),Z2876,Z3936⟩,⟨(R Z938 u20 20),(R u98 Z2148 98),(R (R Z3119 u123 123) u128 128),Z4091⟩,⟨(R u96 Z1228 96),Z2324,Z3542,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1297 18),(R u112 Z2370 112),Z3620⟩,⟨(R u1 Z423 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨Z651,(R u98 Z1943 98),Z2932,Z3985⟩,⟨Z1032,Z2207,(R (R Z3227 u125 125) u128 128),Z4141⟩⟩,⟨⟨Z194,(R (R Z1393 u95 95) u123 123),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3703⟩,⟨(R (R Z509 u66 66) u90 90),Z1754,Z2753,Z3886⟩,⟨Z715,(R u112 Z2052 112),Z2969,Z4029⟩,⟨(R u18 Z1094 18),Z2253,Z3337,Z4164⟩⟩,⟨⟨Z282,Z1452,Z2597,Z3763⟩,⟨Z546,(R u98 Z1827 98),(R (R Z2805 u86 86) u114 114),Z3917⟩,⟨(R u16 Z788 16),Z2103,Z3085,Z4051⟩,⟨Z1182,Z2285,Z3493,Z1182⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1500,Z2655,Z3810⟩,⟨(R Z616 u80 80),Z1887,(R Z2883 u55 55),Z3941⟩,⟨(R u84 Z951 84),(R u98 Z2157 98),Z3188,Z4101⟩,⟨Z1242,Z2329,Z3574,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1343,Z2380,Z3639⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),Z2729,Z3866⟩,⟨Z664,(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨Z1044,(R Z2219 u123 123),(R u63 Z3265 63),Z4149⟩⟩,⟨⟨(R u1 Z211 1),Z1404,Z2511,Z3719⟩,⟨(R u15 Z518 15),Z1770,Z2761,Z3900⟩,⟨(R Z720 u80 80),(R Z2060 u103 103),Z2990,Z4033⟩,⟨Z1141,Z2257,Z3403,Z1141⟩⟩,⟨⟨Z300,(R (R Z1469 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R Z559 u79 79),(R u98 Z1838 98),(R u127 Z2843 127),Z3923⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2114 u97 97),(R Z3092 u59 59),Z4059⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z2300 u47 47) u61 61),Z3501,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨Z392,Z1519,Z2679,Z3826⟩,⟨(R u15 Z622 15),(R (R Z1901 u97 97) u103 103),Z2897,Z3947⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2163 98),Z3197,Z4119⟩,⟨Z1259,Z2339,Z3579,Z1259⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
