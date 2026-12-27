import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2539076 : Store4 := (node (node (node (node (node (lf 90119) (lf 12685090997) (lf 132507057873101) (lf 11677491246)) (node (lf 5570256915) (lf 175925618933792) (lf 16846315755) (lf 133056611369066)) (node (lf 10773348927599370633250) (lf 1071970524325265550) (lf 3178821) (lf 10773348927599370633250)) (node (lf 12685025453) (lf 106994141352965631956762658) (lf 3539327) (lf 12685025453))) (node (node (lf 13356032135) (lf 3825655861) (lf 1974385) (lf 128655075131446)) (node (lf 10330428900450345582600) (lf 127007486173319) (lf 3162371) (lf 10330428900450345582600)) (node (lf 127005338443943) (lf 63228026183699) (lf 3473755) (lf 127005338443943)) (node (lf 1071953480082866342) (lf 1612345848116297766) (lf 10469212184) (lf 1071953480082866342))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 64329148555347) (lf 827459)) (node (lf 120409073868947) (lf 129207314768011) (lf 3326245) (lf 120409073868947)) (node (lf 12416589993) (lf 12765570287955625000986) (lf 3391851) (lf 12416589993)) (node (lf 132503030849705) (lf 62129454243881) (lf 10940022812) (lf 132503030849705))) (node (node (lf 11745222795) (lf 4094124061) (lf 1126034063570387122) (lf 131956025983066)) (node (lf 18143888220177) (lf 14027432077) (lf 3424567) (lf 18143888220177)) (node (lf 129205167055019) (lf 6241869909) (lf 3424633) (lf 129205167055019)) (node (lf 102816619585683) (lf 1630361895557480490) (lf 1335363) (lf 102816619585683)))) (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 1080994217999302828) (lf 126455514972206)) (node (lf 14161240211) (lf 680003) (lf 16846250171) (lf 16241328242)) (node (lf 1482921) (lf 44535523123217) (lf 3342661) (lf 1482921)) (node (lf 26941189349415) (lf 1089999767986790562) (lf 95667175669776) (lf 26941189349415))) (node (node (lf 11275411590) (lf 8120639543) (lf 1657386792527921232) (lf 12482797626)) (node (lf 32437539397643) (lf 7047028807) (lf 3326211) (lf 32437539397643)) (node (lf 127005875364007) (lf 14698569875) (lf 3514795) (lf 127005875364007)) (node (lf 1450033) (lf 131407143526599) (lf 12214255640) (lf 1450033))) (node (node (lf 1171471) (lf 102816351084699) (lf 1666395641519816786) (lf 983107)) (node (lf 121508719730837) (lf 1679437) (lf 3309867) (lf 121508719730837)) (node (lf 1400875) (lf 121510733373595) (lf 3441009) (lf 1400875)) (node (lf 1466419) (lf 66528037642281) (lf 10469531676) (lf 1466419))) (node (node (lf 13892706439) (lf 499765) (lf 8121131123) (lf 15705350250)) (node (lf 10805813393) (lf 1695823) (lf 3391803) (lf 10805813393)) (node (lf 8633859947400709554314) (lf 14832853149) (lf 3187075) (lf 8633859947400709554314)) (node (lf 6863008549520194945170) (lf 9224444023324234498218) (lf 1876131) (lf 6863008549520194945170)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 16175194287) (lf 11677925422)) (node (lf 15944596496403) (lf 1876173) (lf 7315628093) (lf 15944596496403)) (node (lf 1876149) (lf 14027448465) (lf 3408207) (lf 1876149)) (node (lf 1360113478899384334) (lf 958565) (lf 113259361976336) (lf 1360113478899384334))) (node (node (lf 9597722763) (lf 8120639529) (lf 132507057856689) (lf 15369453626)) (node (lf 12550643867) (lf 120410416455883) (lf 3514795) (lf 12550643867)) (node (lf 8486285992611741450374) (lf 6241820755) (lf 3359079) (lf 8486285992611741450374)) (node (lf 3288719377) (lf 1071984270166999238) (lf 14630469656) (lf 3288719377))) (node (node (lf 43433863536647) (lf 846779546229620890) (lf 138005152948435) (lf 128656685744206)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 3440943) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 138003407790235) (lf 3359091) (lf 58827831894059)) (node (lf 32439284424723) (lf 128108541542568) (lf 126454307012636) (lf 32439284424723))) (node (node (lf 44532435656719) (lf 103916399599773) (lf 8121131061) (lf 16242221170)) (node (lf 319523) (lf 12322848423038629232654) (lf 3350935) (lf 319523)) (node (lf 4094009387) (lf 1810641) (lf 3416479) (lf 4094009387)) (node (lf 3825639475) (lf 9224444022773874507946) (lf 16107044899) (lf 3825639475)))) (node (node (node (lf 9597689991) (lf 101167352135846) (lf 16040911055) (lf 119858981978166)) (node (lf 30238247673875) (lf 56630151012359) (lf 208914457788476) (lf 30238247673875)) (node (lf 56628540203047) (lf 16174948497) (lf 3162451) (lf 56628540203047)) (node (lf 96218744414351) (lf 2007269) (lf 128652524994576) (lf 96218744414351))) (node (node (lf 11476787339) (lf 12416614568) (lf 1085498367919390896) (lf 133053390143546)) (node (lf 14698111123) (lf 120410282221707) (lf 3178789) (lf 14698111123)) (node (lf 7046897705) (lf 1720518) (lf 3506535) (lf 7046897705)) (node (lf 7583703085) (lf 1071983720075411622) (lf 15704342552) (lf 7583703085))) (node (node (lf 113809185431687) (lf 1126002723126591642) (lf 138005018468531) (lf 14630559834)) (node (lf 10738679950) (lf 14832738507) (lf 3162419) (lf 10738679950)) (node (lf 102816082665643) (lf 1126020867820175514) (lf 3342709) (lf 102816082665643)) (node (lf 102816619602099) (lf 58830516477995) (lf 10469965852) (lf 102816619602099))) (node (node (lf 7674638256168252833928) (lf 103915929829532) (lf 206716307144808) (lf 131956831289446)) (node (lf 1368227) (lf 1071971074416656582) (lf 3473729) (lf 1368227)) (node (lf 90673421238059478307651596) (lf 14765654176) (lf 3408255) (lf 90673421238059478307651596)) (node (lf 12416622771) (lf 7315742797) (lf 983075) (lf 12416622771))))) (node (node (node (node (lf 548875) (lf 16443187381) (lf 132507057627309) (lf 113261375242286)) (node (lf 5570453523) (lf 1441184869865881632) (lf 16846315739) (lf 15704457322)) (node (lf 1417379) (lf 1712209) (lf 3195205) (lf 1417379)) (node (lf 15906250925) (lf 133606435250403) (lf 9663873040) (lf 15906250925))) (node (node (lf 13745036271623) (lf 66524279136309) (lf 62129722695761) (lf 131953610063926)) (node (lf 1269787) (lf 15503777927) (lf 3187075) (lf 1269787)) (node (lf 100616656707719) (lf 12470404363979179180050) (lf 3490139) (lf 100616656707719)) (node (lf 1071953480082866318) (lf 1612345848116068390) (lf 286744) (lf 1071953480082866318))) (node (node (lf 24740957921293) (lf 1414163272302936090) (lf 64329148555315) (lf 15435874371)) (node (lf 120409073868939) (lf 981897982156300426) (lf 3211559) (lf 120409073868939)) (node (lf 11879653513) (lf 12765570287955624935450) (lf 3457387) (lf 11879653513)) (node (lf 132503030849681) (lf 66527500755017) (lf 95667980976156) (lf 132503030849681))) (node (node (lf 13892706443) (lf 499771) (lf 1099011914909499570) (lf 133055537627226)) (node (lf 2214830105) (lf 15906611405) (lf 3473719) (lf 2214830105)) (node (lf 129204361715851) (lf 6241869901) (lf 3449251) (lf 129204361715851)) (node (lf 133603213631667) (lf 131407411962027) (lf 13825761358) (lf 133603213631667)))) (node (node (node (lf 1335431) (lf 1499191) (lf 16175194347) (lf 128654538260526)) (node (lf 14161436819) (lf 811075) (lf 16846119099) (lf 14161436819)) (node (lf 1876137) (lf 62127843434513) (lf 3162439) (lf 1876137)) (node (lf 26941189349391) (lf 827491) (lf 100065222246416) (lf 26941189349391))) (node (node (lf 1138699) (lf 66524279136297) (lf 1657386792527921200) (lf 113262180548666)) (node (lf 50031738724379) (lf 7047094345) (lf 3350935) (lf 50031738724379)) (node (lf 127005338427527) (lf 16309182611) (lf 3162467) (lf 127005338427527)) (node (lf 3288719405) (lf 131407143526567) (lf 12482723864) (lf 3288719405))) (node (node (lf 43431850270727) (lf 138001260109995) (lf 1666395641519816754) (lf 119860592590926)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 3391789) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 138003407855819) (lf 3457393) (lf 58827026571307)) (node (lf 32439284441139) (lf 108807751456828358694338600) (lf 113260167282716) (lf 32439284441139))) (node (node (lf 113811198697607) (lf 499757) (lf 66528306159669) (lf 16107044965)) (node (lf 1319069) (lf 12322848423588720623686) (lf 3473723) (lf 1319069)) (node (lf 8633913990596238000266) (lf 14832738461) (lf 3219847) (lf 8633913990596238000266)) (node (lf 8929043885775664726162) (lf 8781713157805590528170) (lf 15436374118) (lf 8929043885775664726162)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 16040943847) (lf 102266795671606)) (node (lf 46731190542357) (lf 1867980) (lf 208914994790492) (lf 46731190542357)) (node (lf 1026919682631073954) (lf 132505178595473) (lf 3457359) (lf 1026919682631073954)) (node (lf 1360112928808026126) (lf 1876195) (lf 119856431841296) (lf 1360112928808026126))) (node (node (lf 10403029131) (lf 8120639513) (lf 132506789224625) (lf 126456320278586)) (node (lf 14698127515) (lf 129206509478091) (lf 3547567) (lf 14698127515)) (node (lf 8486322021408760414342) (lf 7852433491) (lf 3408231) (lf 8486322021408760414342)) (node (lf 7583703087) (lf 1071984270166999206) (lf 827416) (lf 7583703087))) (node (node (lf 9731956875) (lf 1126003273486450858) (lf 134706483585203) (lf 131955220676686)) (node (lf 10805797007) (lf 7315529805) (lf 3457327) (lf 10805797007)) (node (lf 58827026554891) (lf 1126020867820241098) (lf 3391859) (lf 58827026554891)) (node (lf 63225878470707) (lf 131957033566376) (lf 128653330300956) (lf 63225878470707))) (node (node (lf 97317584773263) (lf 103916332548268) (lf 112434528969722038816768052) (lf 983141)) (node (lf 352291) (lf 131405666967755) (lf 3375425) (lf 352291)) (node (lf 7315234859) (lf 1810593) (lf 3539325) (lf 7315234859)) (node (lf 4094074931) (lf 1941613) (lf 16107462768) (lf 4094074931)))) (node (node (node (lf 13355786375) (lf 12349530278) (lf 16040911023) (lf 12214640694)) (node (lf 30238247673863) (lf 12027736542807803314182) (lf 3129438) (lf 30238247673863)) (node (lf 56628003266567) (lf 1080978823360118928) (lf 3342675) (lf 56628003266567)) (node (lf 131403384971431) (lf 1892455) (lf 131951059927056) (lf 131403384971431))) (node (node (lf 13624270987) (lf 1531963) (lf 1085498367650955440) (lf 12483231802)) (node (lf 12550627467) (lf 129207314800843) (lf 3195173) (lf 12550627467)) (node (lf 11879653543) (lf 1794139) (lf 3309929) (lf 11879653543)) (node (lf 7583703081) (lf 1908841) (lf 16107044888) (lf 7583703081))) (node (node (lf 11745239183) (lf 1548349) (lf 133605898215603) (lf 15369715802)) (node (lf 1310862) (lf 15906480331) (lf 3277107) (lf 1310862)) (node (lf 96218878664843) (lf 9224362949183415074970) (lf 3252619) (lf 96218878664843)) (node (lf 133602945179827) (lf 1630362445917470794) (lf 11678277678) (lf 133602945179827))) (node (node (lf 1204243) (lf 175925887434800) (lf 1693419988130267192) (lf 133056342933606)) (node (lf 1400995) (lf 936862535504150670) (lf 3506497) (lf 1400995)) (node (lf 11879686315) (lf 1859683) (lf 3441023) (lf 11879686315)) (node (lf 12685058227) (lf 7315742765) (lf 1335416) (lf 12685058227))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685058197) (lf 1080994218402152620) (lf 119858445107246)) (node (lf 14161191059) (lf 581699) (lf 16846315707) (lf 133057014022256)) (node (lf 1482915) (lf 62127843434573) (lf 3227973) (lf 1482915)) (node (lf 15906349229) (lf 1053968771944571042) (lf 85771570872336) (lf 15906349229))) (node (node (lf 22541666230281) (lf 3825655849) (lf 62129722695729) (lf 133053121708086)) (node (lf 32437539397651) (lf 126457663250566) (lf 3285391) (lf 32437539397651)) (node (lf 127005875314855) (lf 12470512450370236071954) (lf 3539291) (lf 127005875314855)) (node (lf 1071953480082833550) (lf 1612345298024710182) (lf 1335320) (lf 1071953480082833550))) (node (node (lf 112710479093899) (lf 1414162721943142426) (lf 64329148424243) (lf 15704342595)) (node (lf 8043618171440365453450) (lf 1053955576194228362) (lf 3162411) (lf 8043618171440365453450)) (node (lf 15637815465) (lf 12765570287405265141786) (lf 3375473) (lf 15637815465)) (node (lf 797232803100295312) (lf 66527500754985) (lf 100066027552796) (lf 797232803100295312))) (node (node (lf 113811198697611) (lf 4094124085) (lf 1126033512673722546) (lf 14630715482)) (node (lf 2214830097) (lf 14832738445) (lf 3522871) (lf 2214830097)) (node (lf 129205167022219) (lf 6241869853) (lf 3473785) (lf 129205167022219)) (node (lf 133602945163411) (lf 138004481532075) (lf 14630469667) (lf 133602945163411)))) (node (node (node (lf 1204363) (lf 1396146674501828646) (lf 16175194343) (lf 131953073193006)) (node (lf 945853788618653843) (lf 630857) (lf 1130536563082215610) (lf 945853788618653843)) (node (lf 1482925) (lf 14027448525) (lf 3211591) (lf 1482925)) (node (lf 1360113478899417126) (lf 860261) (lf 102264245534736) (lf 1360113478899417126))) (node (node (lf 2885804043) (lf 66524279136281) (lf 1657386792527724592) (lf 119859250413626)) (node (lf 10537361555) (lf 1663051) (lf 3449251) (lf 10537361555)) (node (lf 127005875298439) (lf 133605361344659) (lf 3309923) (lf 127005875298439)) (node (lf 3288719401) (lf 127008828350631) (lf 548888) (lf 3288719401))) (node (node (lf 43433863553039) (lf 138001260109979) (lf 1666395641519685682) (lf 15369617486)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 3359023) (lf 8117414157133615939724)) (node (lf 58827831877675) (lf 120410684874907) (lf 3482023) (lf 58827831877675)) (node (lf 63225610018867) (lf 108807751488355205353373736) (lf 119857237147676) (lf 63225610018867))) (node (node (lf 13892968591) (lf 499741) (lf 7852679253) (lf 16108003440)) (node (lf 1319057) (lf 12322785372643846045710) (lf 3506491) (lf 1319057)) (node (lf 1417261) (lf 121510666272924) (lf 3375485) (lf 1417261)) (node (lf 8929061900174174208146) (lf 9224444023324234301610) (lf 15704342563) (lf 8929061900174174208146)))) (node (node (node (lf 4764917767) (lf 101167352135846) (lf 16040943823) (lf 12214362166)) (node (lf 12080816274) (lf 1630279) (lf 208914994790460) (lf 12080816274)) (node (lf 1368103) (lf 16174948557) (lf 3490127) (lf 1368103)) (node (lf 97318524510351) (lf 1908965) (lf 15369109520) (lf 97318524510351))) (node (node (lf 11476770955) (lf 12416630964) (lf 1085498367919587536) (lf 128655343566906)) (node (lf 120409073885339) (lf 113813212455051) (lf 3383707) (lf 120409073885339)) (node (lf 3825606697) (lf 7852499029) (lf 3424615) (lf 3825606697)) (node (lf 62125695688721) (lf 1044962122311188646) (lf 1875992) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 1126003273486450842) (lf 138005018599635) (lf 133054732320846)) (node (lf 10738679950) (lf 7315628109) (lf 3506479) (lf 10738679950)) (node (lf 58827831861259) (lf 990912328639266970) (lf 3424627) (lf 58827831861259)) (node (lf 92487031301390908245950482) (lf 1925227) (lf 131951865233436) (lf 92487031301390908245950482))) (node (node (lf 7674566190327676371080) (lf 103916332548252) (lf 134706416615604) (lf 1876088)) (node (lf 417827) (lf 113813078204559) (lf 3408193) (lf 417827)) (node (lf 7315267629) (lf 14832771233) (lf 3359103) (lf 7315267629)) (node (lf 4094107701) (lf 7584194667) (lf 16241279011) (lf 4094107701)))) (node (node (node (lf 11208351879) (lf 12282380454) (lf 16040714415) (lf 15369420854)) (node (lf 10330428900450345598996) (lf 15503843527) (lf 2056431) (lf 10330428900450345598996)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 3359067) (lf 88858040197222780681601030)) (node (lf 131403384971407) (lf 57731273482279) (lf 133050571571216) (lf 131403384971407))) (node (node (lf 11476885643) (lf 33539064487979) (lf 1085497268139327664) (lf 13825065027)) (node (lf 14698111115) (lf 120410416439435) (lf 3260709) (lf 14698111115)) (node (lf 12416524455) (lf 51133398278219) (lf 3342697) (lf 12416524455)) (node (lf 7583703057) (lf 66528037642343) (lf 16241279000) (lf 7583703057))) (node (node (lf 13892722831) (lf 4094124085) (lf 1126034063570518226) (lf 126458467762266)) (node (lf 1261710) (lf 14832771277) (lf 3359031) (lf 1261710)) (node (lf 129204361732267) (lf 1126020317460381850) (lf 3375481) (lf 129204361732267)) (node (lf 102816485367955) (lf 1630362445917470762) (lf 12215148598) (lf 102816485367955))) (node (node (lf 3422740499) (lf 175925887434784) (lf 206716307144760) (lf 15436021862)) (node (lf 1466531) (lf 1071971074416656526) (lf 3522881) (lf 1466531)) (node (lf 12684992683) (lf 63229100089443) (lf 3473791) (lf 12684992683)) (node (lf 12148170901) (lf 7584194637) (lf 100067235512366) (lf 12148170901))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 1067481769849749676) (lf 15369355310)) (node (lf 12013756563) (lf 614467) (lf 16846250203) (lf 16107110512)) (node (lf 1417385) (lf 62127843434569) (lf 3293509) (lf 1417385)) (node (lf 1433647) (lf 1089997568963535010) (lf 10939924496) (lf 1433647))) (node (node (lf 40133852274697) (lf 3825655833) (lf 62129454063665) (lf 12214796342)) (node (lf 50029725442067) (lf 5436416071) (lf 3293443) (lf 50029725442067)) (node (lf 100617059360903) (lf 16309248211) (lf 3318163) (lf 100617059360903)) (node (lf 1071952929991475342) (lf 128108608413863) (lf 11677319192) (lf 1071952929991475342))) (node (node (lf 918828892453707914) (lf 103916399648939) (lf 63228563054643) (lf 16107044931)) (node (lf 51129237069845) (lf 1053962173263995018) (lf 3244331) (lf 51129237069845)) (node (lf 15637881001) (lf 121510733439131) (lf 3408241) (lf 15637881001)) (node (lf 1080961228892078224) (lf 66528037642313) (lf 102265050841116) (lf 1080961228892078224))) (node (node (lf 11745222791) (lf 4094124061) (lf 2007157) (lf 15436914790)) (node (lf 2214797329) (lf 8707854109071898132620) (lf 3359035) (lf 2214797329)) (node (lf 6862972516324592599178) (lf 14832853197) (lf 3539321) (lf 6862972516324592599178)) (node (lf 133603213598867) (lf 9224444023324234498250) (lf 14631067738) (lf 133603213598867)))) (node (node (node (lf 1335435) (lf 1396146674501828630) (lf 16175194319) (lf 133052584837166)) (node (lf 1220629) (lf 11953940565911115726914) (lf 7852630109) (lf 1220629)) (node (lf 1876141) (lf 16174948559) (lf 3359055) (lf 1876141)) (node (lf 1360113478899417102) (lf 893029) (lf 9664225296) (lf 1360113478899417102))) (node (node (lf 2885902347) (lf 8120639541) (lf 1657386792259289136) (lf 12483076154)) (node (lf 10537361547) (lf 58829979639883) (lf 3482023) (lf 10537361547)) (node (lf 6715398561535624495238) (lf 133055538421906) (lf 3342691) (lf 6715398561535624495238)) (node (lf 62125695688745) (lf 131407143297191) (lf 13825064984) (lf 62125695688745))) (node (node (lf 43433863536651) (lf 138001260044443) (lf 1666395090623021106) (lf 126457662455886)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 3408175) (lf 8117414155484147122316)) (node (lf 32438747488267) (lf 138003407855771) (lf 3539313) (lf 32438747488267)) (node (lf 63225878454323) (lf 132506789404841) (lf 15369207836) (lf 63225878454323))) (node (node (lf 7600842263877932630150) (lf 103916399665309) (lf 8121131093) (lf 16241279077)) (node (lf 10805813393) (lf 12322848423588720623630) (lf 3522875) (lf 10805813393)) (node (lf 3288703019) (lf 6376087631) (lf 3391869) (lf 3288703019)) (node (lf 1482805) (lf 9224435015574619766954) (lf 15704809578) (lf 1482805)))) (node (node (node (lf 4765048839) (lf 12349530290) (lf 16040943791) (lf 113261912113206)) (node (lf 12080873621) (lf 43435608825863) (lf 208914994659388) (lf 12080873621)) (node (lf 56628003282983) (lf 14027432081) (lf 3539279) (lf 56628003282983)) (node (lf 97318524477583) (lf 1941733) (lf 126453501706256) (lf 97318524477583))) (node (node (lf 10403045515) (lf 12416630952) (lf 1085498367919587504) (lf 131953878499386)) (node (lf 12550627475) (lf 129207314784459) (lf 3424537) (lf 12550627475)) (node (lf 7046832169) (lf 1728711) (lf 3457383) (lf 7046832169)) (node (lf 3288702993) (lf 1071984270166769830) (lf 15435874328) (lf 3288702993))) (node (node (lf 9731956871) (lf 1126003273486385306) (lf 138005018599603) (lf 13825409102)) (node (lf 1310874) (lf 14027432139) (lf 3522863) (lf 1310874)) (node (lf 90067113590792198824411146) (lf 1126020867820241050) (lf 3309941) (lf 90067113590792198824411146)) (node (lf 92487031319405306755432466) (lf 59930564976683) (lf 133051376877596) (lf 92487031319405306755432466))) (node (node (lf 7674638256168252850316) (lf 103916332482716) (lf 16443539636) (lf 128658296356966)) (node (lf 811043) (lf 131405532684431) (lf 3440961) (lf 811043)) (node (lf 7315365933) (lf 1712289) (lf 3383707) (lf 7315365933)) (node (lf 7852204085) (lf 62129722712109) (lf 16241680498) (lf 7852204085)))) (node (node (node (lf 13355835527) (lf 1515577) (lf 8855513644349823500462) (lf 126456051843126)) (node (lf 10330428900450345598984) (lf 13893165191) (lf 2048238) (lf 10330428900450345598984)) (node (lf 100617059377319) (lf 63228026200147) (lf 3391835) (lf 100617059377319)) (node (lf 792729753094504590) (lf 1612345848116297798) (lf 9664659472) (lf 792729753094504590))) (node (node (lf 13624369291) (lf 1414163272303001642) (lf 1990771) (lf 14630469699)) (node (lf 14698373275) (lf 129206509461643) (lf 3309861) (lf 14698373275)) (node (lf 15637749927) (lf 12765570287955625001034) (lf 3359083) (lf 15637749927)) (node (lf 132503030849709) (lf 62129454243913) (lf 983064) (lf 132503030849709))) (node (node (lf 113811198713999) (lf 4094124077) (lf 1126034063570518194) (lf 128657491050586)) (node (lf 1318945) (lf 15906513101) (lf 3408183) (lf 1318945)) (node (lf 102816082649227) (lf 1810525) (lf 3408249) (lf 102816082649227)) (node (lf 133603213615283) (lf 1630362445917274154) (lf 12483584058) (lf 133603213615283))) (node (node (lf 3422773267) (lf 175925887369248) (lf 206716307046456) (lf 131957099724906)) (node (lf 1859747) (lf 1071971074416623758) (lf 3547567) (lf 1859747)) (node (lf 15906218155) (lf 106993846205060452603936802) (lf 3506559) (lf 15906218155)) (node (lf 16443154611) (lf 7584194605) (lf 102266258800686) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2e0de81b30b11 0x15dc298468d885e 0x13462b184d08d1f 0x13f2348c57709e5) (w 0x158c2b044fd8966 0x152234ac4f70d27 0xa0234bc5610ac6 0xe0c1d84699837a)) (q (w 0x1a762bb84cc8d37 0x126a34fc3bd08f1 0x11f2350c4b50aea 0x15d22b0c4ad0ac2) (w 0x1a3c2ae46a38aee 0x139e2bb84e68d1f 0x4042838527097d 0x12bc29b46a5851e))) (q (q (w 0x85a353c3a50a6f 0x1a8c2ae46a9827a 0x1332355c49b0d47 0x87c10b44cd8d22) (w 0x1abe09f83d28d5b 0xa4a358c32706a5 0x1ad617f86b385ae 0x85a35bc5770a89)) (q (w 0x21c23246b983ca 0x1af60b081a68d77 0xa0235fc69d0a89 0x15fc24d46c18366) (w 0x1752361c4b10aff 0x1ad418046c584c2 0x1a361de868c8d8f 0x4a364c151031d)))) (q (q (q (w 0xbfa365c0fd03ce 0x3b406d46cd8622 0x12e42b484d88d9f 0x8320eac10103aa) (w 0x98c13d44d98452 0x1b4e10184768da3 0x127421d82df086d 0x6bc1e4842a8dab)) (q (w 0x14c635b8530835f 0xef423f86970855 0xec1f6469787ea 0x139c27946b78346) (w 0x1b6635983788daf 0x4a41d946db86b2 0x1b7e20e849e8dbb 0x35a370c4b50ad9))) (q (q (w 0x153428946e38146 0x1452372c57d0a27 0x135626a85158a52 0x13d2256c4ad09c1) (w 0x9fc373c56f0ae2 0x1bae2bb851c8dd3 0x13a2258c4b109d9 0x12c429146ed8ae2)) (q (w 0x179e2f380128963 0x4a377c6eb0ad9 0xa7417c45df8bbe 0x15ee2bd849a8de3) (w 0x644379c4af09a5 0x1a742b646f589f2 0x1be618682928def 0x13722f4c5e90025))))) (q (q (q (q (w 0x1a5423e44dd8aee 0x1bf626e84f28df7 0x4a37fc1c90481 0x15342be45dd8bba) (w 0x134e0c8849b09a6 0x87226bc4b309ad 0x106c24f47018252 0x1c162b8856e8e07)) (q (w 0x68a383c06301b1 0x129426d470980da 0x13020ebc4bd03ae 0x127a252c1010956) (w 0x2dc06b44ab8916 0x13061cc845e897b 0xe412c44db8726 0x1c3605f80dc8e17))) (q (q (w 0x1c3e07c80fd0439 0x2fc05d80b70bcd 0x1c4e03080dc8e23 0x5841f647158176) (w 0x1b406e47178912 0x1c6e1c183e88e33 0x35a38ec6f504fd 0x2e4009471f8172)) (q (w 0x143e2bb850e8e43 0x138228fc5710a3d 0xb641bc44d189a2 0x1c8e16c829289c3) (w 0x1c9e1bc872585f2 0x15d215ec2bd06a5 0x1a4624d827f0d22 0x1ca631982610ba1)))) (q (q (q (w 0x1cae2eb82610c71 0x174a396c26d0b85 0xef41d1472f84da 0x14c6298842e8747) (w 0x4a2edc5db0025 0x178c009470f8e1e 0xe4c1cc845c8bc7 0x4c607c81308e63)) (q (w 0x152a399c1e1042d 0x6141f64735895e 0x15dc29f473782fa 0xbfa39cc55d0a7f) (w 0x544121473b8542 0x42411a473d84ce 0x6c41404235846e 0x6c437a8280846f))) (q (q (w 0x15562b185548e7f 0x13cc3a0c5770aa1 0x1d160a081c48e87 0x1d1e24b86e704f9) (w 0x46439f474984da 0x154637085508e97 0x101a370c0ad01ad 0x80412a474d872e)) (q (w 0x1c142af474f83f2 0x1d4e23d84930ea3 0x9023aac4f304f9 0x1d6613e87578dae) (w 0x5440c984d10419 0x15a425044d183a6 0x40400284b90eb7 0x18ac02e858c8ebb)))))) (q (q (q (q (q (w 0x154e2b885528ebf 0x64a3b0c7410ab9 0x133413f476382a2 0x6c41318765831e) (w 0x128c25080048ecf 0x128e38285468943 0x9fa2a3c4690899 0x5ec0b547698dae)) (q (w 0x13a42b884ce8ed7 0x89c11485be89d3 0x1b5e36b82428edb 0x1dc6131876f84fa) (w 0x1dce31d81510c21 0xd5a3bac2290bf9 0x12cc2774777817e 0x13be08c83a48967))) (q (q (w 0xe1e07f8393070d 0xfc23bcc06901b5 0xa023bdc0390076 0xef423f477d8452) (w 0x12be25784f88eff 0x152a3acc2610eb1 0x74c3ac44af895e 0x1e0e0e9844e8f03)) (q (w 0x1e1601e803901b1 0x83e13e86fd041d 0x13ac37ec54d0a85 0x5f40c081a289d7) (w 0x1e2609d81a28f0f 0x15023c5c1d30481 0x1e3626f85418ae2 0x13ae12184eb07b9)))) (q (q (q (w 0x63a3c7c4b3047d 0x46410646bf8d7e 0x1e4e1f984348f23 0x146628085690a31) (w 0x176a390c7210cc9 0x166a3cac06900da 0x6cc3cbc60d0362 0x1a2c3cb4799830e)) (q (w 0x1e6e1fa84988f2f 0x3723cec27904a9 0xc9c1ae479f80d2 0xfd421647a18906) (w 0x14d62b185348f47 0xc02354c6a90261 0x1bc23d2c419053a 0xd9c14946f18832))) (q (q (w 0x1ea601083388f4f 0xbf23d5c2dd0525 0x3723d6c06d083a 0x5141e847af8172) (w 0x127a3d8c4350872 0xa7c19c47b386a2 0x1ede07583788f6b 0x128e24c84a30855)) (q (w 0x8e23dcc1c90439 0x1d8422647bb820e 0xbea3dec46908fa 0x1bf41ef47bf8df2) (w 0x63c37b84988f83 0xbea37bc15107ea 0xc023e1c31100ba 0xbe23e2c41d00da))))) (q (q (q (q (w 0xf9a3e3c40f061e 0x4f409847c98912 0x1f36354821c8f97 0x196a2d2c5a50025) (w 0x12623e7c64d06de 0x140225ac4b50ada 0x140614780050eb6 0x24c04880270046)) (q (w 0x8e070809d013e 0x24620d84170709 0x2760e581d10eb9 0xef408c85310741) (w 0x7461038476813f 0x14c632b836f0cc9 0x1d6e2f3836f0bc5 0x185a3e8c05301b1))) (q (q (w 0x13aa3e9c61906de 0xdbc2d844eb82a2 0xdec22f47d58b5e 0x1f660f1821c8faf) (w 0x105416382f309c1 0x13860f1825885e7 0x6c430147db893a 0x1f763cb840f0b22)) (q (w 0x1f7e1fa83650931 0x14c3f0c0ed01b1 0xe161c983848fc7 0x9fa3f2c06301b5) (w 0x75c08047578eae 0x1c6e209871a83af 0x1f9e1ae82d906ad 0x1fa624281e308c9)))) (q (q (q (w 0x11f23f5c3ad070d 0x11a4351c49b0d46 0xcfc28f85788fdb 0xfc16247ef8936) (w 0x9f23f8c35706a6 0x114c23a47f384da 0x1bec13e447583fe 0x101e17184068df7)) (q (w 0x14723fac0bf04a9 0xf6a25ac33f096a 0x6c014451d87ea 0x6a41dd843a8037) (w 0x1fde119828108fe 0x101a3fcc3150525 0x101e21d84350306 0xcfc2a1854d0a41))) (q (q (w 0x81c129454387c2 0x121424f47fb83fe 0x1dc00c80288ffb 0xa7419c401980f2) (w 0x1e63c481a68053 0xdc17e4789883a 0x8cc23f47ff807e 0x200e0f1845e9003)) (q (w 0x596240816509c1 0x138609283cf0765 0x15e2402c5790935 0x126c2b7c56f0ae2) (w 0xa3a403c4930af3 0x15b424a45098a12 0x202e240849e9013 0x1a3c23f480d882a))))))) (q (q (q (q (q (q (w 0x182430683bd073e 0x203e03180dc8d1f 0x35a408c6e70931 0x15bc24c481381be) (w 0x12cc2c0456f8936 0x91624d8245102b 0x139240bc4fd0fe5 0x99c2e144e589fe)) (q (w 0xbf400f82f889ff 0x206e13382409033 0x71240ec30f1031 0x104c24f481f81da) (w 0x208e07585c29043 0x126a412c6ab0d3d 0x152c2a6857d8afa 0x11fa2a6c4290a97))) (q (q (w 0x157440046ab8d56 0xdbc24d85750aee 0xef419386050b4e 0xef41cf45758c22) (w 0x2006209880a8aef 0xa3a413c1250765 0xa841dc45058a0a 0xec435783b88543)) (q (w 0xadc1b383528d5f 0xde407785889053 0xa3a415c3030616 0x7fc23b45078a0e) (w 0x1a3a416c45d08ca 0x20b41bd86110466 0xce2347c6070902 0x1a3e2d3868f052a)))) (q (q (q (w 0x1a3c417c40b1015 0x20c6205849e8d1f 0x148a28cc519051d 0x205424d45298a52) (w 0x1824412860c902b 0x20d620587b09067 0xfa41f380410585 0x205640a8240906f)) (q (w 0x1a3e24088210d1d 0x36a291c6c30a45 0x126a361c0d7006e 0x15d430646e58dca) (w 0x8cc37d45758c12 0x180c20585749073 0x1a322bac68f082a 0xde4346c303062e))) (q (q (w 0xe1607f83848d1f 0x4ba0f6c0fd03d9 0x3fc1c4412f81f2 0x7ae07e81ea8713) (w 0x5aa0b3c0fb02cd 0x3ec0b4416b81f6 0x4ce07c813282d3 0x1b4a0f4c0fd03d1)) (q (w 0xe6423b46d38732 0xf4e1ca83d288ef 0x1012204c3970811 0xe541e84405872e) (w 0x1e56031879487a3 0x2423b5c0fb0ed5 0xe6423a409181fe 0x1c6e240871a88eb))))) (q (q (q (q (w 0xf2a14dc2850535 0xe341e643cb871a 0x11ce1c88472879b 0xc8a08ec0f10239) (w 0xa2419243238512 0x55e0798156864b 0xdfa1c0c0f70701 0x17ec390437f81ee)) (q (w 0x75607a81d48e43 0x12253c4a70009 0x12e408040058952 0x12e625d81008953) (w 0x5e2080c4bf0201 0x140c14741798996 0x126e2c0849a851f 0x12da0bcc57102f1))) (q (q (w 0x15a429544b78ac6 0x12fe2b4850a8977 0x12e2262c5690989 0x15ac14744b98ad6) (w 0x132e2ad8504851f 0x141a253c527094d 0x13c400245038a4e 0x3e607c8012800b)) (q (w 0x4a082c1050025 0x3ec00940ff81fe 0x3f607e801281f7 0x4a081c1030025) (w 0x17ac00944f18bc2 0x141e2fb80128a0b 0x4a285c5f30025 0x17ec00945278b82)))) (q (q (q (w 0x156e2f780128a57 0x44a009c5870025 0x3c089400b8016 0x460088112801f) (w 0xdfa089c28b0701 0xe2c089437f8516 0xdfe1c5837e8227 0x2421c0c3930711)) (q (w 0xe640e840918726 0xe26207881c83a3 0x3f22b1c5751015 0x158a2b4c08b0546) (w 0xfd421445639002 0x10a62b1860b077a 0x10ea2b5c51f0a21 0x1d340c1810707a2))) (q (q (w 0x206a2bac7b10ae3 0x181c14945818156 0x3c00580fc8b0f 0xc54214860c8b83) (w 0xdac1bc84298606 0x1cd437685810b86 0x1e522f0c57d100a 0x180c06d80d7010e)) (q (w 0x17ae0e485e106de 0x1d622f7c79704fd 0x3ac2e182330156 0x17fc2d385eb01be) (w 0x117423184850392 0x158c3028587070a 0xd7c1bc45eb8c12 0x183405183150682)))))) (q (q (q (q (q (w 0x157423f83bd01ae 0x8b42bf86a10a52 0x1e5417987be8be7 0x180c18687270fca) (w 0xbce302860706de 0x17ce0f185f30bf9 0xbcc2f985e10bfd 0xc7430283370b4e)) (q (w 0x170a2f0c08b0392 0x37c3ba80eb0fe6 0x9f22f9c49b09fa 0x170c11985f784c2) (w 0x17cc0f185ff01d6 0x17ce06f849b09fa 0x103c11986970c19 0x1e5407682ff0fba))) (q (q (w 0x169c2f9836f0c06 0x22c2f0833706ee 0x158c305838508be 0x17ac30486050b0e) (w 0xd0405585c28bc3 0x1fca2f9c35f06d6 0x169c07585c30466 0x10a42f9837901be)) (q (w 0x126c39a852909fa 0xc74308857d0afe 0x1e5419b82fe8853 0xdbc301832b061a) (w 0x127424285ff0852 0x182430885eb0bc2 0x1da2214c6050b0e 0x1fba2f0c58104ce)))) (q (q (q (w 0x181c41645eb855e 0x20cc1b786028be7 0xa022fdc315061a 0x169c076868b0466) (w 0x183434f856709fa 0x9fa3b4c0df0c12 0xe142f947bf8352 0x1a7a3f7c5630be7)) (q (w 0x183413387df0ea2 0x181c1b584070b86 0x182630585fb0c12 0x206e1e183c50d49) (w 0xde43b4881f0da9 0x4341e885fb0c12 0x121423b85ff0212 0x161c30887ef093a))) (q (q (w 0x10a423385630c0a 0xdac27f84968c13 0xf40b444ff86be 0x954129810d0fdf) (w 0x1f3240ec1d108ee 0x5f413c481f8012 0x9540be81689067 0x34044883b84b2)) (q (w 0x20fe35084f2907b 0x10b2420c54b0859 0x158c40e4843895e 0x1dd2228c45308a2) (w 0x157423e821f042e 0x114430447758d42 0xcdc17944518852 0x13fc2b686a10656))))) (q (q (q (q (w 0x1dd430842f386e6 0x103c3ca82fe89ff 0xdbc301832b066e 0xbcc1bc876909fe) (w 0x18442fd84510bfe 0x114c23386050b0e 0x17ca179c4290c12 0xbcc2b183270906)) (q (w 0x10a6206849e85e7 0xbe4228c03b058d 0x60c3a6445385fe 0x15f227fc4350876) (w 0x182c306851d0dfa 0x17ee13584a48be7 0x2ac24c86ef0685 0x1aba304c26706ca))) (q (q (w 0x14541bd82eb052a 0x1bbe303857f0be6 0xd0a3b4c7350859 0x1b9417747758dc6) (w 0xc5c07783788dcb 0x210c13f481d86d6 0x1624345826d0616 0x1dd22c4c0df01da)) (q (w 0xfd41b285890a46 0x158c30582af0c1a 0xbbc2b583448b13 0x36c19c8049063a) (w 0x2bc05685db0546 0x20ac07580d70146 0xbcc2c485c306d6 0x182c157860d0b0e)))) (q (q (q (w 0x20fc140456b8ac6 0x183620c849e8b13 0x15ae179856b0c06 0x180a345c0e30fe5) (w 0x1dd615682af0de2 0xa04415c69508fd 0x10d40d483bb1087 0x10a417948458872)) (q (w 0xc74230456b8ad6 0x212600480c4908f 0x1f5a425c14d0d49 0x1dd430547d78392) (w 0xb743bac2f30ac6 0x15be1fa856e909b 0xd0a426c84d0b0d 0xd7c426884f8a46))) (q (q (w 0x17fc1b585c30156 0x170e2b58587090a 0xc3430182af0ddd 0x161c1798303062a) (w 0x15ac24e85630c16 0x208a377c7750c17 0x208a3bac34306ca 0x13cc37587750156)) (q (w 0x169c131823304fa 0x182c1bc80df0dde 0x12142ff86110b86 0x724356456b8ad6) (w 0x17fe24186b08b87 0x2102305c2d706ce 0x182c30246ad87ea 0x2112305c5870ad6)))))))) (q (q (q (q (q (q (q (w 0x20b41bd85f3081a 0xb6c06f86110c0e 0x169c1a98233055a 0xbcc2b18379064e) (w 0x15ac30283670906 0x158e30586110b0e 0xce22b5c2d706a5 0xbfc3ca85f38656)) (q (w 0x180c20c830d053a 0xce2301c60506de 0x2e42ed86058546 0xc9c3f383530572) (w 0x158c301848306ce 0x127a179c2f30b0e 0xabc25a4563881e 0x14a429c44b587ea))) (q (q (w 0x176e41f827c8a73 0x1264301c3f30871 0x13f4141460b8352 0x11141a042838ae6) (w 0x125a222c4970b02 0x11a41b2826d0dd2 0x1ac600e80f88b03 0x14ea377c2330fd9)) (q (w 0x15c06d453b8a06 0x1a7c39c851c8eeb 0x1a9239cc46906fa 0x1bea1fec3ff07fa) (w 0xd623cac23304c6 0x1a42411c2ad0146 0x2ac222484184c6 0x12bc217444586ca)))) (q (q (q (w 0x1ba43ef484d8502 0x22c40f46e984da 0x1a3639a868c903f 0x169a428c01f0671) (w 0xa6a377c6110dde 0xc92147c28f0a1a 0xfd424943258a32 0x14361dd87928927)) (q (w 0x127a28cc31d0681 0x104c34d47938912 0x12041c1882c8d37 0x21561c183e690a7) (w 0xb341ed48578826 0x129429e42cd85aa 0x14f6234849285ab 0x35a42cc12d0439))) (q (q (w 0x1f6c3fe485b817e 0x215416c88368fb7 0x7ec0f548558706 0x217e12c825710bb) (w 0x85a430c4f30501 0x1fe41bc4863810e 0x118405186fe90cb 0x20f2433c48306ae)) (q (w 0xdfc224483d8116 0xc2c0de842e90d3 0x21b60f1821490d7 0x4ba437c0e901ad) (w 0x21c61d983b10042 0x87410d81f903d9 0xf9a43ac12d10e7 0x100421a48778802))))) (q (q (q (q (w 0x21ee131827c90f3 0xe1a43ec26304fd 0x13140ab487f8826 0x155422444c58952) (w 0x78410e48818af6 0x21e63fc88789107 0x10ba442c1e304a9 0x78c10b454b8a96)) (q (w 0x11161338444910f 0x222620c829d0761 0x362445c05d01b5 0xacc149488d80ba) (w 0x22460bf8166911f 0xbf2449c20704a9 0xafc1f888958072 0xacc43b4897882a))) (q (q (w 0x11a424b4877882a 0x6e40dd84a49133 0x22760f881d49137 0x11ca44fc1310435) (w 0xbf22abc5030aae 0x1aa43ec48a1857e 0xb6c21a46a983c6 0x229615982f89147)) (q (w 0xa74378845105fd 0x15c616d857088a3 0x1ec2451c8a309fd 0x79c12c45718ae2) (w 0xce417a835483cf 0x229e155839e85eb 0xa2150c12d0541 0x4ec09748a98112)))) (q (q (q (w 0x207640e82928277 0x1bea455c2f30c1d 0x1bbc45548ad88d2 0x12c625882428ddf) (w 0x1aba455c4b30485 0x57c12b48af8706 0x22ce05685dc9163 0x96245ac2330c4d)) (q (w 0x99c24c48b782c2 0x1b1e14f86c69173 0x22ee1e383c907f9 0x21f2459c0af1165) (w 0x12bc3d148bd9022 0x6ac0d684a8895f 0x98c36b887c8357 0x1b5e1b58292835b))) (q (q (w 0x96245fc4850851 0x1772460c25703f6 0x230e30e8011001e 0x23161b5826d0b89) (w 0x4ea463c4690891 0x230a09dc01d032e 0x70c0d148c38016 0x232e0df81a29193)) (q (w 0x69a180c0650601 0x752466c7890266 0x1dac0d340838106 0x4841d941d5834a) (w 0x233e20082928ed7 0xbfa468c0eb01b1 0xb5c16348d380da 0x2ec05b85dc91ab)))))) (q (q (q (q (q (w 0xfa416d82c291af 0x187446148d987e2 0x1dc0a1801a9187 0xef4421401b80ea) (w 0x6820a1c1b300eb 0x21c12941218242 0xb8c3d8484384ae 0x1cf6055873c91b7)) (q (w 0xbfa275c26709d5 0x119202cc29f00b2 0xfcc17348dd8906 0x23861a7849e91bf) (w 0x238e207834b093d 0x1afe3d181510d7d 0x14ce29985410a39 0x9e2107c227041d))) (q (q (w 0x98410741fb83f6 0x239619787b4841f 0x7a2473c7ab06b1 0x23a6232845d03fe) (w 0xbfa35dc32b0d75 0x1f1246ac7c511aa 0x12523e2c29f0d6a 0xce2475c25f07f6)) (q (w 0x23be19488ed854a 0x1192478c32708c9 0x7fe193845d03fe 0xc9c0ff81e908c9) (w 0x23ce3f3829283d3 0x23d60de84af10f9 0x69a47bc1290435 0x1f1247cc0fb01f2)))) (q (q (q (w 0x4ba3e2c41d00da 0x4be1d883b9027e 0x9fa47dc4e90485 0x1a6247ec26101ca) (w 0x106439d48ff81ce 0x13a6274823e8e77 0x22461f8889107cd 0xbf2480c29d0771)) (q (w 0x2f406c48e791ce 0x241614e812e9207 0x85a0f4c48303d1 0x4c4084813d03da) (w 0xcbc19c413190e6 0x24260d9818c920f 0x45e08d81170eb9 0x1e4a08dc1b50b19))) (q (q (w 0x6d404f490b882a 0xe544448666813f 0x1ad43d2490d8726 0x13340c646b5853a) (w 0xa2c1c5875c899b 0x1d7608c86328717 0xa921d4c3a90709 0x21ca152c339003e)) (q (w 0x64a487c131003a 0x7c1dc44e989d2 0x122c12b4911803a 0x1d9e0a887669227) (w 0x8fa48ac1b110f9 0x1cea132c1cb04ca 0x11a4331473b80d2 0x83e0e9820e922f))))) (q (q (q (q (w 0xfc248cc37d0895 0x37248dc3e905b6 0x464269491d8092 0xadc1b3835889a7) (w 0x1e463c886ee923f 0x126a22ec32708b9 0x13223c7c2630f1e 0x141a253c157094e)) (q (w 0x1326338800f0016 0x248605f848b04b1 0x4ca491c06701b5 0x24960d1819f0836) (w 0x2c07d80f90341 0xdc3584927801e 0x210c358c1a30342 0x249e00889269087))) (q (q (w 0xcba421c84304ad 0xa0c3cd4929868e 0xa0e13680e506ca 0x682495c6d308bd) (w 0xb7c3a6492d8822 0x35a3a6c4370876 0xee2497c21d010e 0x80412949318706)) (q (w 0x50409e81a09267 0x1f9c03682c4926b 0x1e1c12b493786ba 0x7e4499493982b2) (w 0x50409e819e9267 0x24ee19380c4833f 0x24f6152812900dd 0x24fe24e809108bd)))) (q (q (q (w 0x250620d841d11d9 0x44e252852f0225 0xbba297c2af05d5 0xb840684943855e) (w 0x1ea2068c36b06f2 0x1f9c1624945865e 0x19c06e494786ba 0xca449b87ae9293)) (q (w 0x2fc245894901f6 0x87249bc16102be 0x122446c494b824e 0x15c38748d9882e) (w 0x93424f494d80a6 0x244e05f8912929f 0x11321dbc413076d 0x7c06e444d8e82))) (q (q (w 0x254603780dc8e83 0x1a024a9c4690ca9 0x11a42ce495588d2 0x241e242890692af) (w 0x2566205840d0709 0x93e24f824f034d 0x1af246cc16111b1 0x5841f846bd882e)) (q (w 0x211e233884692b7 0x232a18bc3170525 0x12041c3495d882e 0x5aa4afc3ed07d6) (w 0x24d44b0c1a50072 0x24d60a0813d020e 0x1b924b1c3bd0855 0x68a372c36f055e))))))) (q (q (q (q (q (q (w 0x10341e849658092 0x127a4b3c439087a 0xabc1a149698822 0x2d4245835692d7) (w 0x15361fa854c92db 0xf724b7c14707a5 0x24ac10b497182a2 0x25d6195846492e7)) (q (w 0x25de188805f05f9 0x9da4bcc40f0875 0x15f213ac275021a 0x213a13bc37d0d4e) (w 0x22c0f646a78156 0x15462a88494909f 0x25ee1b382b906a9 0x1ada4bec0390341))) (q (q (w 0x25f40d246b782c6 0x2ec05b870e92fb 0xda436d497f81ba 0xba43d387d29303) (w 0x22449449838c3a 0x215e24088569253 0x247a38bc4170e2d 0x10744bb491f890e)) (q (w 0x23c624188f092ef 0x2292414c4871051 0x12140f348a5882a 0x170600885c083cf) (w 0x2572090c41b0241 0x1064480415d82ba 0x222e074888a9203 0x233a1c5c0f70715)))) (q (q (q (w 0x105c35b495d872e 0x20b6398882c8d6f 0x21d2192c2890649 0xe442ab48758012) (w 0x233620e88cc8aaf 0x83a253c0f3094d 0x1064482420f81c6 0x21562408854920b)) (q (w 0xff243cc40b10f1 0xe3445d438f871e 0x3c6078811687fb 0x24f208bc38d1035) (w 0x120c0ff481b803a 0x22ee245890683ff 0x1ad2228c41908a1 0xdbc2f546b58832))) (q (q (w 0x215620988548bd7 0xa0a457c413115d 0x9843484283837a 0xfc1a482c6920f) (w 0x24f623b845e8693 0xe824c2c12710e5 0x1c424498786fa 0x5aa4c4c0dd1093)) (q (w 0x5fe0d0897d02fe 0xa4441bc397106d 0xe5c21b498b8726 0x79410e4437872a) (w 0x263e1e983b2931b 0x3624c8c86301ad 0x127a4c9c061015e 0x1040b349958906))))) (q (q (q (q (w 0x4721f3c3e907ce 0xb541e5411d8986 0xf2e1d5845e85ab 0x130e10d812701f1) (w 0x10224cbc05b0d9d 0x1a22204c3e91236 0x23e24ccc67b077a 0x44295499b8022)) (q (w 0x267633a800b001e 0x1e4a4cfc2af07c1 0x102c3c949a18822 0x268e24282528f27) (w 0x19c24d2c1e31255 0x13224d3c67508d2 0x3c008852b08d2 0x3fa4d4c9a70016))) (q (q (w 0xe4c005800f0022 0x26b60ec85c09357 0x26be2ce830b0ca9 0x19924d8c4690d09) (w 0x198a4d9c5d906ca 0x12aa4dac5d706ca 0x105c24f49b7883a 0x189423486269373)) (q (w 0x26f615882929377 0x12240b084171085 0x232620888c89087 0xfbe1f6887f07dd) (w 0x142243fc1e31345 0x122441049a39136 0x270624483e8937f 0xfa24e1c01d0435)))) (q (q (q (w 0x1d324e2c4090306 0x4944d643d187a2 0x22624e3c2170436 0x211c24b49c98af2) (w 0x154422548478682 0x121444988028aa3 0x15fc28a82f09127 0xf402087a09397)) (q (w 0x52447d818e8f43 0x2ac37b85b912be 0x12f40da85ab04ce 0x1742dd85a50b06) (w 0xbf43d8804900c6 0x169c37885b51032 0x6cc25146f78f5a 0x16e41de83f504da))) (q (q (w 0x1bdc20784150b76 0x1eb42d085b70b4e 0x1c8c171836b0de2 0x16d42d887d50526) (w 0x128e1b8837306be 0x16fa37bc5b50f4d 0x3ea251c6f70946 0x83237bc0110016)) (q (w 0xdf408c89710f1a 0xccc29d478d83a6 0xaa409b83cd059e 0xe941f0844f0896) (w 0x5443c6818d0742 0x1bf429b86f306fa 0x83426f855309c6 0x195209bc11903a6)))))) (q (q (q (q (q (w 0x250c30b418d809a 0x3c00942cf8c42 0x440058504879b 0x132226fc667001e) (w 0x135417744c98022 0x46433e44d5831e 0xc9c47944e38c4e 0xe8423387d68a77)) (q (w 0x12b429a847b09b2 0x6cc13f43a18d26 0x188408c86768f1b 0x1b423ebc1910d92) (w 0x8a42c448119022 0x1eee08687ba8b13 0x17ea258c4b10685 0xec38745fb84d2))) (q (q (w 0xb0616083f091f7 0x44e23484710225 0x12924a1c3c70a11 0x35a111c22b0446) (w 0x1296058822b81d6 0x68a06cc05b01b1 0x2bc3e849cd80ca 0x273e272820c8fa3)) (q (w 0x14fc121882307c1 0x743ec482389ce 0x22ae455849a93a3 0xf5e24c83d70685) (w 0x211e382851f108d 0xa4a28cc51f0a31 0x112a4e9c43905c6 0x14b4080837f08d6)))) (q (q (q (w 0x3b418c837886ff 0xedc1c083b488d7 0x1dec01e88e68a5b 0x60c1f643f187e2) (w 0x54411f43ed82f6 0x8fc03f889c91cf 0x5ac496407f8486 0x51c413489d92fa)) (q (w 0x24b608a8218904f 0x210222bc4570439 0x11a42eb49d58366 0x1df60d8877c93af) (w 0x20ce12a883304b1 0x172a301c6030d0d 0x1ac0d349d984da 0x1db445a85a893b7))) (q (q (w 0x27760d98690916b 0x1f2237bc00f0ded 0x19c426447c9911e 0x6c402687648993) (w 0x167c114858a93bf 0x9fc13e81b113c3 0x85607c821493c7 0x175241fc83f046d)) (q (w 0x17ac32249e584da 0x172a4f3c2890c7e 0x86a4f4c64b0156 0x87c10d49eb824a) (w 0x27b60c88281022a 0xf3600580110799 0x8524f7c26d0bb1 0x1dcc341421581fa))))) (q (q (q (q (w 0x27c613085848ee7 0x16222abc2ab0aad 0x4b407f49f38366 0xfd432949f5870a) (w 0x8a432b49f78ca2 0x8a44ce49f98c2e 0x4428548c39186 0x1a924fdc00f0016)) (q (w 0x1a9632c85e50c7e 0xd6e156835f06b5 0x18ea4fec17b0ded 0x19cc3418689026e) (w 0x54434141378c92 0x81c22f49ff8c76 0x176439e8664840f 0x194239ec63b0d06))) (q (q (w 0x19fa500c62b0d92 0x13a2501c63702a2 0x46c31b44e982a2 0x3c00585e68237) (w 0x19b44fd40118022 0x4632d801093f7 0x164a1e6c5950799 0x1752502c64b009a)) (q (w 0x8447646a78d4e 0x1a12503c21b0672 0x24343574a098fda 0xed2505c39b053a) (w 0xe541d84a0d92de 0x28265048686941f 0x28462e0800b0f99 0x114a509c3bd0d55)))) (q (q (q (w 0x103c378896705b6 0xef42a54a15853a 0x19fc4d889188a97 0xfd44aa49198d0a) (w 0x285e1fa880692ab 0x59a50cc79b0cc1 0x270c10a47858f0a 0x240e02989029437)) (q (w 0x287610a812d0435 0x1ad250fc94d01b5 0x1cc429d4a2180c6 0x288e2418327017a) (w 0x1c3a512c45b0769 0x289e01b806f1152 0x2142514c0370189 0xec0374a2b864e))) (q (q (w 0x35c51380da945b 0x167c0268656945f 0x6360c6859c9463 0x244410e824d01b9) (w 0xb641a44a33825a 0x1176241845c8693 0x200a270c40d09c1 0x106c36e4803890a)) (q (w 0x14be1b7852e8dbb 0x1f424edc41d13b5 0xa4443c47d181d2 0x224e0ec889290f3) (w 0xb524d2c4851349 0x3cc26242d5871a 0x3de07b811281e7 0x272a04ec0f50139))))))))) (q (q (q (q (q (q (q (q (w 0x127451940f586de 0xe3620e88d28227 0x25aa262c4830a75 0xe4407b453b86de) (w 0x2046131881081ef 0x1c3a469c43713a5 0x12f406b81130176 0x193c4a9869e8227)) (q (w 0x246433c469f8ca6 0x25144bf49198d0e 0x21424a2c0d3017e 0x2624476496b865e) (w 0x213c5034989854a 0x2ac2e9484f842e 0xdc4c88a1a9397 0x16624e9c0d701b6))) (q (q (w 0x286e0a88a03036a 0x28ce31683650b8d 0x102235fc30b0d7d 0x78407e4409830a) (w 0x4a420d898e946b 0x1aac3f68998931f 0x105c4054a379412 0xf4409f889c9473)) (q (w 0x15423a6c4110e9a 0x137a2a8c46906fa 0x27ec4d4847b077a 0x137e414829288f7) (w 0x1b0c062489d864e 0x106450549a981ae 0x1afe0da86be9417 0x123419c83af093d)))) (q (q (q (w 0x287c49780b90112 0x28ee43a80d7145e 0x21421e5c49d0795 0x24ee01b80091276) (w 0xeb451ec6d308c5 0xcac49781e50672 0x36c01b893b0e1e 0x289410e493b81ae)) (q (w 0x4b41518a2592de 0x2bc06d870f10a2 0x24ec4e986e101ae 0xd943254a3f93a6) (w 0x1e4c1c081129483 0xcac01441138852 0x25864b081a09487 0x25f2522c1590ded))) (q (q (w 0x8cc0a1497d823e 0x21b40cd87fa948f 0x24449f89a5127a 0x24f20cdc48503c6) (w 0x12140b283851126 0x24ba0b2c0bb03c6 0x1f323e5c9910f96 0x96c12847fb83c2)) (q (w 0x17b4322838e90db 0x224e2fd8508871f 0x1b8a49fc9a312c5 0x22c439496381be) (w 0x96c3b249a3843a 0x1d9612c82550292 0x95c12a81e101f5 0x2dc05885269493))))) (q (q (q (q (w 0x1336266827e9497 0x2242526c43f0261 0x1c3a448c2bb082a 0x58c1604a4f8172) (w 0xb0607d825882c7 0xcb60f2832d11b9 0x237605b80bb0a55 0x232244ac0411129)) (q (w 0xcbc476405580aa 0x294e0d886c894a3 0x160a4bec1c112f9 0x24f2529c5b914a6) (w 0x1ec252ac10501fa 0x114c17c829105b6 0x70408f81a088a7 0x22c45244a578822))) (q (q (w 0x292604582169163 0x1f320b1c48702c5 0x2f45274a598822 0x296e51e8216949f) (w 0x372496c21f1259 0x90252ec9130072 0x13ec276827d0b86 0x2654245887289db)) (q (w 0x1dd227dc49f0012 0x3ac06d4a5f81da 0x1c531c0c514c3 0x7244734a658012) (w 0x454279821d09ce 0x13360a884cd04fe 0x7243ab48e784c2 0x13ca533c26312e6)))) (q (q (q (w 0x98447e837d1046 0x208e2cf85d90d12 0x11724d2c9a5110d 0x7520ffc1ff08ee) (w 0x11de093806b083a 0x6940d381411489 0xddc1a682fa948b 0x1ed4034877901ba)) (q (w 0x1c34439434d853e 0x29a6004812700ce 0x1ea4535c8e101b9 0x29a40048873121e) (w 0xd34534841f0956 0xe22536c38503fe 0x22b2471c7b511c6 0x104427d4a6f84da))) (q (q (w 0x8e442744fb824e 0x16e41318550909f 0x175a2a8c5ab0b7a 0x1d663de86390eb2) (w 0x1d6411985510b6d 0x18440d888228aa3 0x18ec33e86830ee6 0x1d9c2ce47738b3e)) (q (w 0x1ef631c8681031a 0x208e131826d0b8d 0x22b2538c7bd115a 0x29c4396c60f0e5a) (w 0x15440e48217043e 0x7144b383f30ee6 0x37c1bb884f021a 0x28c1a3834f0166)))))) (q (q (q (q (q (w 0x1ea406e80db063a 0x24439890f0246 0x297c471838503fe 0x10f2091ca6d09f6) (w 0xd640a382c505b6 0x1d3c1b983770472 0x3744e187bb0e8a 0x48c05f848b01ae)) (q (w 0x29b447184fb14be 0x25bc10d4123800e 0xe041dc83b5081a 0x4b430282a3064e) (w 0x1cc414941238246 0x121c193882903ff 0x105437c8818868f 0x87c12d827a8aa3))) (q (q (w 0x524439821b1226 0x135c0c8818f022a 0x134435854f09fa 0x19b42ca864d077a) (w 0x2433a86070cce 0xd1c5348797069a 0x1d5a427ca5f0246 0x8cc3ac48e384c6)) (q (w 0x1d66471863b0b56 0x11f40c8804d12ad 0x13cc34e872d0d3e 0x1e5c14084f70d26) (w 0x1844026873e8d3f 0x87c34f859f0cae 0x37c3ac81c9042e 0x21cc487811501b6)))) (q (q (q (w 0x28c05f80b3063a 0x213c149891f1052 0x297c1a68a690f2e 0x20c409183470012) (w 0x7b21a6c123090e 0x4240838219138e 0x7b61ca83d312de 0x259c1f783ed02cd)) (q (w 0x25743fc879309f6 0xa4c15b81ed079e 0xa8c1db8413072a 0x121c1a3834d025a) (w 0x48e00480070246 0x8cc1de882b0d31 0x3744d28a6482cf 0x3720f6c12300d2))) (q (q (w 0xd1e091821994ca 0xd3633086970cbd 0xdbc32886970ca5 0xdbc327434d869a) (w 0x8cc1a643b78cba 0x297c17987990faa 0xd3609183b70a62 0x49c03387d90431)) (q (w 0xe1409181ed069a 0x86600488e483db 0xd36004890f068d 0x36c4a2894f0439) (w 0x86420f800901ba 0x25aa1a6c34d0246 0x67c00543ed8012 0x252c3dd81d90492))))) (q (q (q (q (w 0x3741a3834d0986 0x2400381ed07da 0x200c1a341ed8246 0xe643e780690432) (w 0x7b6091838503da 0x194a1a6c2b30aa1 0x291a27dc66106de 0x14c406d87d501be)) (q (w 0x3442c245518246 0x9cc06f80e701c6 0x1f543dd80950286 0x87c3ec821d03b6) (w 0xbcc2a889c3003a 0x13ec52f85310012 0x3460918293069a 0x49c03387d9068d))) (q (q (w 0xa4c1a683b701a2 0xd1a068c1ed0246 0x200c20a83e700ce 0xe6408783970f9e) (w 0x48c24080d10726 0x1a4c3bf40d183da 0x87c03a434d89ee 0x37c46c821b0f2e)) (q (w 0x36c52f8347128a 0x14c41db84fb01ba 0x3441c3821907da 0x48c004800703da) (w 0xa7c207845280eb 0x7b64d2834681a3 0xe7432f89710c59 0x28040c8847f06de)))) (q (q (q (w 0x13dc34e853f0d26 0x164a14fc28109e6 0xf9e3ee839d86de 0x37c14f85518362) (w 0x10f41f982e306f2 0xbcc5088745028e 0x12452f83b70a62 0x1eec0ed87d9043e)) (q (w 0x87422c849f1386 0xe140f68851003a 0x48c149831501a2 0xe140f6806700ea) (w 0x1f3c163838881a3 0x245a0a3c0070522 0x151a0f6c95306de 0x8dc1f343898e86))) (q (q (w 0x11f42b384fd0502 0x127c52b81ed0e5a 0x76412682490b82 0x86c10e87bb043e) (w 0x297c058894501be 0x14c406e80db068e 0x51c068821907da 0x34603a81230012)) (q (w 0xd1a0a3c075105e 0x3443c9814707da 0x287203ac12300ea 0xa8c0968007144a) (w 0x18140048123065e 0x115421440d180ea 0xcbc068840d0772 0x1d409686050546))))))) (q (q (q (q (q (q (w 0x171a03ac0090246 0x2f440740d18e92 0x107403688f88247 0x3f41b382bc828f) (w 0xcb439880750526 0x23b4193848308ca 0x1d1a126c32700ea 0xe12068c0d104c6)) (q (w 0x120c398824d09be 0x8cc426424d864e 0x28f435c42bd877a 0x25d21a3c1e50656) (w 0x1ba431a43e783ca 0x238c31b862d0b8e 0x225c3e687970392 0xfc051897f0f5a))) (q (q (w 0x3b406f80dd015e 0xf9c387806301b6 0x1762232c075049a 0x137e31d868311ce) (w 0x18c06d837708c9 0xf9e03a83e70e1e 0xcac35c86d308c1 0x20341c2446583ca)) (q (w 0xddc3ff43e787ce 0x151e03180dd01b6 0x12041c283470e1e 0xf9e03a83e7093a) (w 0x9f434c89f10b19 0x1c5406f80eb0c9f 0x127c20f86c3132e 0x8cc3bf856709fa)))) (q (q (q (w 0x13ec1db85310faa 0x1d4476832b0e1e 0xbca369c24d07ce 0x37c3ea8531148e) (w 0x13ec1db8a390d86 0x1d4476832b0e1e 0x936369824d07ce 0x68c0e3810d0471)) (q (w 0x265c3898935007a 0x11643e6821700c2 0x93424e84850902 0xf9c476832b0e1e) (w 0x1b7c40f424d80ea 0x34611980d087cf 0x23ea369c2670b95 0x23b406e83590652))) (q (q (w 0xdcc17a4743949e 0x37438780d7103e 0x1d452781230e32 0x41c3dd889e85eb) (w 0x4c43e68a5d03f6 0xca4075870f0e26 0xbd452788ed01ae 0x3723acc24d00ea)) (q (w 0x1f3417b87dd810e 0xf9c24f86df0672 0x137c30842f780ea 0x16c42c085bc87cf) (w 0x291c39644df8b42 0x17622c0c4df0466 0x1786332863b0bc2 0x1ca633d87291159))))) (q (q (q (q (w 0x160427b89b10ac1 0x137c11987290502 0x3ac3cb81c90bc2 0x1743fd87cd01be) (w 0x1d406e871901ae 0x5aa26fc759049a 0xddc0d182fd07ca 0x47c3dd80db038e)) (q (w 0x1f3410e806d132e 0x137c05b808710c6 0x1d438782f7093a 0x60c4af848c85ef) (w 0x107424f86b1038e 0xf409880ed0f12 0x3744bf80db007e 0x1d417b800d00c6))) (q (q (w 0x193a098c759049a 0x8e41a6820104a2 0x66406f80eb0a62 0x87c06e80d7023e) (w 0x2924044821d132e 0x23b4528808b103e 0x1d6409883b709f6 0x228a044c075049a)) (q (w 0x15d2098c571072a 0x1ec417184ff072a 0xe5c21a4183881e 0xd1c24641c7872a) (w 0x1f3403180fd0ff6 0xb6c1c287ad05fa 0x1d414987b10802 0x103c0e382f50ac6)))) (q (q (q (w 0x1bea126c089061e 0x30c1ac42f584da 0xdcc3a142f78572 0x1c3c030890f0916) (w 0x23bc19380dd01ae 0x93403a88ed149e 0xc446f829e868f 0x18b214fc0490076)) (q (w 0x299c1a6c62b06de 0x154414f80dd0146 0x1d6c528880305e6 0x256452c881f08ea) (w 0x23b424e840b0822 0xa4c23583b700ea 0x1f5411980df0f9e 0xde412683470a62))) (q (q (w 0xd9445c429f8112 0xf9632585cb0c56 0x18b4352814d0359 0x11bc1f2836f0cbe) (w 0x11f423f83c50786 0x13d427b87050d26 0x3c0d481ef0502 0x1c4c4be874d0146)) (q (w 0xcac22c875b0f9a 0xedc03a88ed091a 0x8cc16480eb01be 0x127c1bc85310faa) (w 0x1ec4201840107e6 0x2243e7829f0526 0x21b20d6c24d068e 0x220c0f086fb0332)))))) (q (q (q (q (q (w 0x22ec06981ed0ff6 0x127c0d6897f090a 0x37c3ea8233053e 0x23b41bc8531066e) (w 0x6b6126834700ea 0x207c3ad83730d85 0x1d447680890822 0xa7e0d68347049a)) (q (w 0x6b414f88db0525 0x93404483470f9e 0x1f3c1a78742835b 0xddc149837101ae) (w 0x9340d6831511da 0x1bd2044c0750112 0x1aba0d6c6c10366 0x18c450424d941e))) (q (q (w 0xe042f980fe853f 0x7143dd8a48862b 0x285403980f90672 0x219448084e10252) (w 0xac445283150d5e 0xbfc01d82930e46 0x106448686f1053a 0x1ce044839b00ea)) (q (w 0xc5619b83810d5d 0x28b41ac4347864e 0x263a1a7c49d0836 0xec03788f7126a) (w 0xe04126833706aa 0x127c4ca848b090e 0x37406b80ed069e 0x1d40448073149e)))) (q (q (q (w 0x1d452780d706e6 0x12451387648787 0x22403a897f03c6 0x1a921e2c0ed01be) (w 0xb9c1b7840502da 0x12401d80311402 0xdbc35240318592 0xfcc20283e502da)) (q (w 0x37401f803305ce 0x11bc238875b0062 0x1d417983c508ca 0x1f3c14982c901d6) (w 0x13cc34e8413093a 0xf2423e84f50e0a 0x13dc349847f078e 0x22420d87970502))) (q (q (w 0x1f5411980df01da 0xf0c29884fb06f2 0x52c080403180e6 0xc2c2c940338a06) (w 0xc40f6403b86de 0xa0427b869308fa 0x3b406f841b0f2e 0x14c43ea82330112)) (q (w 0xc603983c306f2 0x11f21cec39d0b21 0xf1627b869303da 0x18b2202c9f707c9) (w 0xdbc185865f11ea 0xf1440587fd080a 0xe7434c84f50e0a 0x3b43ea82330062))))) (q (q (q (q (w 0x13ec1bc80df01d6 0xc603983c30a62 0x25fc0f180bb0e15 0x10161b98030878b) (w 0x641f5817b0f09 0xebc3f5881b1476 0x24bc25e81250252 0xb8c17283390e1e)) (q (w 0xa4c49480370e46 0x1d420280d701b6 0x22403983c30f9e 0x12f451f40198062) (w 0x35c06d80370e1e 0x22403a8019080a 0x172c1b785cc8033 0x4a422b86dc8063))) (q (q (w 0x10ec0d484cd05e6 0xdbc51983bb0cbe 0x22fc1f2849908fe 0x13dc0f687050d26) (w 0x9b43f986fb09ea 0x21141f984010062 0x1cc29887d50466 0xa4c07580df0852)) (q (w 0x22420681c710ca 0x1fcc2c241258032 0x159c39f84fd02f7 0x13a21d7c47f0e5a) (w 0x16e42d381c904da 0x8cc10b85a10b56 0xf9a1d7c3af043e 0xebc2cf86110362)))) (q (q (q (w 0xcdc08a83b10776 0x344bd806110e6 0xa4c07580df08d6 0xe0424581c710ca) (w 0x10a4243840d132a 0x37402480190112 0xebe03a8125149e 0x23dc10e81f90471)) (q (w 0x13841d7806f0252 0x293c243838101ba 0x1d42358125132a 0x224214840d00e6) (w 0xe9c49740738032 0x123419c870f10f2 0x44c1498929006e 0x1d41b980d701b6))) (q (q (w 0x71c03984290f4e 0x44e0448019081a 0xa4c4e9836b1275 0x1cc08988bf06e6) (w 0x64044840d038e 0x1ce48682928033 0x1d4527837701ad 0x24bc3ad41138032)) (q (w 0x36c51780370252 0x1d41bb831701ae 0x44c3e780890032 0xdc1868072806f) (w 0x6600c80890736 0x28ba01bc82713d5 0xc742264073943e 0xa4c23e88290aba)))))))) (q (q (q (q (q (q (q (w 0x2262b587f080eb 0x8a40e983890da1 0x4ec21c4113837a 0x240435a845105b6) (w 0x1ec2092c40f0de2 0x105444786f1119e 0xe040928a0a8713 0x114c19b882c824b)) (q (w 0xe9e2078429070a 0x14f21d7c6750525 0x19d4334847b0ea2 0x42c087866d0ce2) (w 0xb6422843c38222 0x1ec20c1c1830de2 0xf9616c82e30de2 0x141c2d284690f29))) (q (q (w 0x2f439085df07cf 0xd4c1aa848b0172 0x40a1aac33b01be 0x1bc1e781c50f5e) (w 0xb6c15c88a30872 0x64097833706aa 0xa4c1c0837901da 0x16a41198844825f)) (q (w 0x13421f5c0190c4e 0x3b406f87bd1462 0xce2202c63b0d06 0x4bc151891114d6) (w 0x1d9c309412f8702 0x114e394867c889b 0x3ac06f8a71026d 0x1cb4308413781da)))) (q (q (q (w 0x1db4229813708af 0x184c1be84ea88b3 0x171430f86210bfa 0x2fc22c80190c4a) (w 0x119607580df0146 0x18842c5844d0bf9 0x113607680df0032 0xd64024848b08b2)) (q (w 0x1ec41f9846501ba 0x3ac06f812f0262 0x752097c42106f2 0x2f447088f90f52) (w 0x14aa22cc0dd0f5e 0xd5419485df07ce 0x37c22c806700c2 0x284049850887cf))) (q (q (w 0x12a417680250612 0x140a68049052a 0x8fc06e83390942 0x74c04d80990152) (w 0x99c107878103de 0x18ec273850f096e 0x26742df86830b3e 0x17e432486730bb2)) (q (w 0x13cc27b86570d12 0x6fc3b68281108a 0x10e41f583cf0352 0xb6c451834b06a2) (w 0x122c1f382ad0262 0x3ac06f812f093e 0xa4c164837901da 0x17f4026844c800b))))) (q (q (q (q (w 0x3b400c86170b16 0x114c09b872c8127 0x37c3b980930eda 0x20e204cc0ed01d6) (w 0x17142d489bb04da 0x3ac06f80190c4e 0x19ec53785d0825f 0x255c17a8584826f)) (q (w 0x3ac06f81370e96 0x1d2c2cf420f81da 0x3b406f820f0cfa 0x4bc3b68457041f) (w 0x3ac06f80dd0092 0x10442068099017e 0x10841bc8005093a 0x259c20881c4800b))) (q (q (w 0x42c0878397038e 0x161bc80ed000a 0xae403787b301b9 0x1abc1a382a306aa) (w 0x266149838101da 0x156c28387390a09 0xab415c850b0a56 0x1a7c08c872c838b)) (q (w 0x8fe07680eb01be 0x8fc30884e30809 0x64049876d08a6 0x26425580eb01be) (w 0x8fe18588f48133 0x185c310858b0c26 0x279437d42b98c46 0xd1e07580df1362)))) (q (q (q (w 0x254c4ab830b05d9 0x13dc287869308fa 0x37c1a3864f09e6 0x1a1a176c0ed01d6) (w 0x1a0c2cf863b047e 0xae43b682ed0cae 0xce406e82950092 0xf9c156834b0f66)) (q (w 0x6404c849f0916 0x1afa04cc0ed01be 0x11a43de423f809a 0x1a1a176c72d08fa) (w 0x167c308863b047e 0xbb41a5c6570d06 0x1db414084f70d26 0x3ac06f80bf0126))) (q (q (w 0xd2a049c0ed0f2e 0x13dc12a869308fe 0x41c140827903d6 0xeec1e9876d0212) (w 0xd3c00e83b5025e 0x1f9c06e8329066e 0x6420f87970126 0xe0407680eb01be)) (q (w 0x1a543274093893a 0x3ac06f83470efe 0x1e0431d410981da 0x42434485d905db) (w 0x2fc15c876d08a6 0x3ac06f80190146 0x19c0e2434b81da 0x1f9c06e83590652)))))) (q (q (q (q (q (w 0x1274049841b0696 0x11f2049c2930132 0x1a6427b8693134e 0x19b433a85951186) (w 0x24c088810b021e 0x3b406f8019000a 0xea4474400586f2 0x2fc05c87b30672)) (q (w 0xc9c398835311e6 0x1600c80050906 0x37c049c1ed05e9 0x1db407580310a62) (w 0x141bc80190fa6 0x28cc45f83b68133 0x1f4c50286c90e96 0x13cc34e839d0032))) (q (q (w 0x71601883650fe6 0x26c05080250139 0x5341048023011e 0x1d5c12181c902aa) (w 0x26c0138500804b 0x2a406380230142 0x9d45198025014a 0x70424f8011090a)) (q (w 0x179432f81c505e6 0x6a424c83650c7e 0x211421d83f30806 0xb241ce80190fa6) (w 0x1bec23784670722 0x1c1427984e704da 0x11fc1dd84b709ea 0xc43f984f70d26)))) (q (q (q (w 0x8e08c84d88023 0x117c17983b70392 0x1274208840d12b2 0x13cc23384dd0022) (w 0x1f4c13687f30df6 0x37c008c0310032 0x961bc80ed01d6 0x10b424c803b1481)) (q (w 0x9c1fa838e804f 0x6f4136846f08e2 0x11f41e483c7073a 0x1c14349873508fe) (w 0x1a6427a84f709f2 0xa4c04c802509f6 0xc43ea839d0eda 0x143e987cf0a62))) (q (q (w 0x37c07580ed046a 0x22b2002c01906f2 0x1a142dd89e501c6 0xc2c0de8768804b) (w 0x9f44a9895709f2 0x3942c140278df6 0x23e07180928077 0xc43e886e10eb5)) (q (w 0x23fc1ce8775011e 0x7b423e856709fa 0x233c42240998faa 0x4da04dc40b038e) (w 0x227405f809d8212 0x3ac06f8291123e 0x19b40a186668143 0x105c05082930b0e))))) (q (q (q (q (w 0x37c243849f0826 0x2861bc80df0136 0x28c05f82ed0d11 0x1764414891f064e) (w 0x3ac05083af0c4e 0x1445a837901be 0x1e542e340a18032 0x1a6a052c9d70b42)) (q (w 0x1f3c0498853066e 0x643e987d5045a 0x1dfc1dd83b70a62 0x24e27b869308fe) (w 0xe7404d84fb11fe 0x37c07580ed0062 0x1f54116800506f2 0x28429880190fa6))) (q (q (w 0x38c04987f2800b 0x643e987d5045a 0x26c04e40938a62 0x185a04ec0eb01be) (w 0x1bea050c0191306 0x269c2e7826d01c6 0x31e1b487a70153 0x120c19387310f4d)) (q (w 0xebc251822d018e 0xdbc32f40c786ce 0x5564f3863c8213 0x7161fe879b0bd9) (w 0x117c361832b01f9 0x12744ac8775105a 0x71427d8011108a 0x8d4171837302aa)))) (q (q (q (w 0x11bc233808f0032 0x1c1424c86fb08e2 0x11fc136835f09ea 0x38c3f984f70d26) (w 0x1f3c149836b0062 0x128c0638531045a 0x13ea008c0050142 0x38c00880930136)) (q (w 0xc42518531045a 0x31c3e7829306d6 0x1942002c0050142 0x255401340118212) (w 0x3b406f826d0df6 0x23e49b8258804f 0x6f447f830b095d 0x172c2c285a10ba6))) (q (q (w 0x1c7c2f4409b8baa 0x1f5c3ae81908143 0x121417e8049089a 0x4263d68019093a) (w 0x55607180e70b09 0x21c231846701a2 0x35c02e8063018a 0x1bc417e8337070a)) (q (w 0xd7c39187270dae 0x34624e84850946 0x1a5c0de888b0b29 0x19a40e389fb06da) (w 0x42c0878291121a 0x34624e80d10222 0x1f9417d806914a9 0xe14416832b066e))))))) (q (q (q (q (q (q (w 0x1c1c16341c58de2 0x3440e282d90692 0x1400c8373116a 0x37c45a87f281a3) (w 0x22d434541c58032 0x1e6c2b984fd0946 0x1b5c34385d904da 0x34433a86830306)) (q (w 0x3461af80050032 0x11fc0d483bb12f1 0x13dc34e86930212 0x1df42c2410989e6) (w 0x1242268109038a 0x1bc43d682fd05e6 0x21141d382db090a 0x3b407580df081e))) (q (q (w 0xa4c00c8379116a 0xa2084c00501a2 0x127414e824d08aa 0x10c0a6817883db) (w 0x19e408b83fb036e 0x191c33f859b0c6e 0x19da021c26d0be2 0x10c3bf865d0fbe)) (q (w 0x11c4382869308fe 0x1bec27a84f708de 0x3b406f826d038a 0x17440de86968087) (w 0x10c2ea85850ba6 0x3b4075848503da 0xa4c1648019116a 0x188c01186788087)))) (q (q (q (w 0x174413687de8047 0x8c0a1865d0cee 0x11f4233845f0392 0x13dc26e87050d26) (w 0x1e5c14084f309ea 0x20b419b838d05e6 0x424021860d070a 0x3b407580df000a)) (q (w 0x640688379116a 0x10e20781c68047 0x173c2ca82830cda 0x1842084c65b0cd2) (w 0xa7445f838d0e7a 0x103c24c83f30f62 0x13d434384e70e0a 0x9b40e2828309e6))) (q (q (w 0x1a0c2ec859f06ca 0x1408480230cca 0xde445a80ed01d6 0x198a011c01901a2) (w 0x255c4d886810506 0x1d4a068c9d708d2 0x174c2e883f5077a 0x3443a3826d13ca)) (q (w 0x124107812e81a3 0x4c43d682fd0e5a 0x37c0118005081e 0x4be00c88b501d6) (w 0xab42cc87390b39 0x1cb427e87ad0d32 0xd1c3bf81430ace 0x22d40928137025e))))) (q (q (q (q (w 0x6406f80eb01da 0x6a097c023000a 0x3420bcc7c300ba 0xdb4172817902aa) (w 0x6445a84a306be 0x4940c187230dae 0x1400c812f06f2 0x4943d840d18046)) (q (w 0x1c14207849907e6 0x71414184f50d0e 0x26cc2cf876d04da 0x1407580ed0bb2) (w 0x6431386650046 0x1ba2092c0d10d06 0x18442cf80e1036a 0x1a1c3d685d902f2))) (q (q (w 0x1c8c25186d705ca 0x4941bc82930306 0x1406886650d06 0x3b43b6810881a3) (w 0x38600c861d01d6 0x128c11680430785 0x1144070837906be 0x34414886750c3a)) (q (w 0x8e01180050032 0x3b42da81670b29 0xec2d0404381be 0x166c07385ba8077) (w 0x1844073874a81a3 0x3862df859f0cfa 0x1612084c80d0009 0x92092c9570e92)))) (q (q (q (w 0x29409b872d148e 0xb8c1f287c902aa 0x1420a84a30dae 0x6445a8109070e) (w 0xde4485809c804b 0x1bc40848293004a 0x223c17e805d0f5a 0x6445a8005082a)) (q (w 0x940708626804b 0x1eb43788019116a 0x223c17e805d0092 0x11a012c005082a) (w 0x17417f801b1116 0x6e20a829f01da 0x13f400d88ff0b29 0x8b4333877f0ace))) (q (q (w 0x71c2da89fb1112 0xa441ca86750c3a 0x4441c9810b021e 0x8c20a8019004a) (w 0xcdc1aa401b800a 0x8e2ff82f91032 0xd6419b80d305f5 0x1274011402586a6)) (q (w 0x26f43d38379004a 0x2a2002c01b000a 0x8b4063837901d6 0x19d430e85b508ba) (w 0x6400283930732 0xdbc33140058036 0x4942cf401b8caa 0x960de82bc8047)))))) (q (q (q (q (q (w 0x4a023c26d0f35 0x11c31b401381ce 0x23fa04ec5c70c6a 0xc0c01240a5895e) (w 0xdc40024025800a 0x143e787f8818f 0xc0c0de80a481a7 0xc5c1ce40a5800a)) (q (w 0x8b43e78005014a 0x13ec29880190fa6 0x463ea801101a6 0x44069c6f90009) (w 0x165411680a481c3 0x19d430e86690cda 0xc44187801901c2 0x34a070c0050022))) (q (q (w 0x4600880e10b6a 0x38605b80bb0a15 0x27e0028303013d 0x9fc113826d0b41) (w 0x1e8c2a784fd0d32 0x4260de80050606 0x12092c15f1199 0x1e9c044412f86ee)) (q (w 0x440028483064e 0x59e3d38864826f 0x17542cd80e50e91 0x141af8369062e) (w 0x279405980cc82f3 0xb8406888ad04b6 0x26c40bc8293062e 0x188c34386850452)))) (q (q (q (w 0x4dc002801902ce 0x18c2066c12f0022 0x16d4073879510b6 0x117418c89a70b2a) (w 0xe4c1cc86750cda 0x44002812f019a 0x3ac013809a819b 0x167a013c42101da)) (q (w 0xae401386830212 0x3ac00c88b501be 0x962013c42101da 0xb14020891310ba) (w 0xd641ab82d70652 0xdd401380bf0916 0x33400880050032 0x1a0405285bc804f))) (q (q (w 0x6f42c641098b3a 0x1cd424a87a304c6 0x11f42af85650e0a 0xfd4002830308d2) (w 0x167c05285be82cf 0x5e600c88b502ce 0x18d423480e70f29 0x5e434185b90b32)) (q (w 0x122c45a83170212 0x5e600880050032 0x1d2405284690d05 0x55404d81090046) (w 0xda418b84a3116a 0x44002801906be 0x8e09b80cd0842 0x189434482290211))))) (q (q (q (q (w 0x44c31a409b8032 0x29600c86210b32 0x292084c0191169 0x42052c10902ce) (w 0x39447a41098db6 0x1a0c2cf863b0bb2 0x42405f80b3014a 0x22418e83170136)) (q (w 0x4400283030046 0x33409b802702f2 0x240c3ba80a08047 0x8c148831b01da) (w 0x4400280cd0842 0x36a013c0d30047 0x27c303808980da 0x2224333837d0086))) (q (q (w 0x19b42ca845d0992 0xe5433a861d0cd2 0xe4c0858399021e 0xc3c18880270222) (w 0x4400280190046 0x8e33682928023 0x960738025076d 0x4bc432809309f5)) (q (w 0x9e01887cf0022 0xb7c1ce88570049 0x1414986b3062e 0x9627d87cf0022) (w 0x1f3c01380eb10ca 0x39c1ce40278a62 0x1f3c00288ad062e 0x98c00c87d3045a)))) (w 0x1f54013801b0a62 0xdc34d018e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1704031),(5,1026919682631073927),(7,1026919682631073931),(8,1917023),(9,5387097863744825597977),(12,1499231),(13,119860593377375),(17,16107798640),(18,73451098960642079533555737),(20,15503868111),(25,145657470096019569166547280476480911769634),(27,1071983720075288745),(29,85771570913304),(35,1711429987989159965),(42,1085463728873414795),(44,1071971074416189575),(57,8523220016453871878278),(58,581900735316065666684634464306),(60,1071952929991499918),(63,52174511276858908223245567086349860904),(65,282280555164959807612756787240),(68,13892968608),(71,9224358427989453955226),(72,16040878255),(76,599228873072072251177949716536),(78,114856808354489730037678138),(84,8929255541760118423577),(99,1810527),(104,131951059927073),(108,96218006110353),(112,1080966725309087856),(120,2089335797133173826439968242941962),(121,247605539200129040543652315146),(122,409871001766641678),(123,4464639043075850993704),(124,91819019944070),(125,94018043199622),(126,98416089710726),(127,124804368777350),(128,14905419600110310195234),(129,95117554827398),(130,99515601338502),(139,2454431560583041301546289728946210),(141,8855274904080005603375),(142,14462490573459618586630),(144,1040428282691272873),(145,14698537099),(146,569514986882342018429739950214),(151,1319007),(152,8892402628897615249611),(153,1035927981128999046),(157,100067437764751),(161,4464621029224211669024),(163,932341339932147846),(170,85771570913305),(171,10994520702001000833034),(174,1085496714558021774),(177,8781708649257690849419),(178,1094501165839081611),(180,1053937981860438154),(181,1053944578930204810),(189,11806618847884578390032),(191,71939831077705953421156518),(198,8929151952371149299727),(205,1094506113641406639),(207,833262149740863630),(213,14315123789751940145186),(214,4169216388078565064718),(215,13577348635934796931113),(227,132507124932816),(232,2007229),(234,71939720181062681064751242),(235,2312442300355490579888528234397714),(243,1094477525197996179),(244,8966135553747634798738),(245,1089971177462849682),(253,103915862720668),(255,137455262646476),(259,9224466535821725835442),(266,828762946549137542),(268,133055538389127),(273,123617129618052973334986786),(277,1286298),(283,1441182670238515217),(287,4169446089253156413457),(290,423370803921633306),(294,1080994767956623558),(295,8781492448434473623694),(306,1414162722278776874),(315,4243233078744483151910),(327,252569994259103259350857695238),(333,1468229558448218118),(336,8781690634858376126599),(338,126457931743375),(348,594281948618326315722548363296),(352,75564763609923296657752198),(358,1630361895557636173),(359,6774904225824438227951665614864398),(362,297137347494716228791800496162),(377,16308879406),(379,9224362949183079407755),(384,8781582535272575656075),(394,73148867595825815333142739),(395,15302533265),(401,1522266157712302098),(402,34458075586179676921987090),(406,1094498968963309715),(429,9224358440632226390091),(447,549957784193497929607120731413282958934050),(448,16242262243),(450,15705358563),(451,16242229475),(452,1085496718115078351),(453,29922832695026112912244742),(464,8539513486603704060704792282325030),(465,13208413754460270542886),(471,1671288),(482,9224466514380846096518),(485,9003105614086855344295),(486,810742502202146832),(488,72846562335929261977075880),(489,16108036264),(491,7708172336237054321208571025776666),(502,133055537864839),(503,9224462037722743783594),(504,5071191731404422082588666576322699),(510,299615645683329272013247643682),(515,72846562335930364978766032),(516,619042563973584676605262274730),(532,16779190503),(539,132507124932784),(546,940939013525358918276846411805),(558,134156727894235),(565,16175038609),(569,13724918087124272185396),(571,70729798237272470224715911),(573,7626785246496077693351376737738808),(585,1711431637659377756),(589,3539038),(592,14351864145614343323654),(594,1532061),(595,163425616307353245215308726278),(596,14315123789751604543522),(598,3449143),(600,232760536037143348928926007322),(601,3547451),(602,279806791112572900514021892156),(604,14499591230488700059682),(605,3187043),(606,12550668435),(607,3187015),(608,1126033512875180210),(609,828762948495360138),(610,133605965389978),(613,14647165200672710262850),(617,3800452647788931833870),(618,232756908816962640674497576974),(619,3547439),(621,137455262802098),(626,3547447),(627,3383611),(630,15791237118816493502490),(631,13208332681418425950255),(632,80273610948675),(637,1080983771161690207),(638,3547457),(640,2028448957264014187361744988487686),(641,14942313105852063088706),(643,1089951383434608754),(644,15052993570294320398402),(645,1080944184179867760),(646,1085498366039531625),(649,3481935),(650,3514703),(652,15385534868678362488858),(654,1630365194696540234),(655,3416411),(657,2842718),(659,702641815480746012),(660,3514715),(661,80273610948728),(662,1089998668676251814),(663,12322906976431257542726),(664,119860592836703),(665,1616854395814428746),(666,3449191),(667,3481959),(668,2941275),(669,12765628834750780792858),(671,3383659),(672,3416427),(673,264948790558054204299589271594),(675,15973605515),(677,4464621029226762076208),(678,508965588745044048),(681,3416435),(682,3449203),(683,2434178864865653283477311055216692),(685,1053922586415644778),(689,16779190479),(692,1040447525755445386),(695,508965588073939004),(699,13208413754460270772294),(700,3121246),(701,3440734),(702,3473502),(703,3506270),(708,544987235649716256),(722,80273610948632),(736,1026919683100868776),(737,12281389107),(749,51681073496096),(750,819735405792378934),(751,837749804301860922),(753,927821796849270862),(755,981864992377716826),(757,481935743771099215),(759,11806997166751857737760),(763,1441184320109936669),(765,1842027227269890082),(767,133605428519114),(769,8781587024573316857965),(770,15503868039),(772,3984920108318981578781),(773,114856845266004366298939441),(774,16779108559),(838,128456079996410749648773223),(839,911190367398067471455494217831),(840,51681073430560),(841,3449209),(848,3383390),(849,66528238878776),(851,594258371096441563948947947579),(852,8966153550553756844166),(853,66527433572408),(854,508965588073840688),(855,8855509139100794634438),(857,15302533323),(858,127008895525006),(859,9224435015571264102539),(860,133603012305043),(861,1126033512673271955),(862,1058448728514674830),(866,1080949679992578107),(867,1071982069532442759),(868,11142315338119512449038),(869,1094477525801844870),(870,1071970524056395918),(871,1187982),(872,175925820325936),(873,927827290380279867),(874,1130536013192077488),(875,15302631581),(876,125359091179680),(877,9224398978530793488538),(878,1044962122311065775),(879,16778911919),(880,10738704531),(881,1310747),(882,481935193277063182),(883,3121473),(885,3383643),(886,3416379),(887,11677712430),(888,127007553347786),(889,3481903),(891,1026919682631098536),(892,15302533327),(894,3481963),(895,1414228693312036890),(896,127005875388591),(897,16779108527),(898,3416445),(900,1071970522580246698),(902,14698373262),(903,100615112966278),(904,102814740168794),(905,11745312907),(906,12550791307),(907,1062978718233223343),(908,13892968602),(909,1094504467595583658),(910,2213825487468333629454),(911,14698152083),(914,8781677121310782251206),(917,1089973374874959933),(919,128653330300989),(920,137455262802130),(921,102816686727315),(922,3481969),(923,9224444022772263788717),(925,127007553347719),(928,13355925639),(930,833263249520951440),(932,522468138068213789),(935,1126002723596443802),(938,226503422312480),(943,837748151007264784),(944,3088755),(945,11142315338119445266446),(949,8781695141208057569449),(950,466999),(951,2213875032012305465370),(952,265743167159271450),(954,10738606215),(955,1126020867820241083),(956,13892845703),(957,9224444022773874024587),(961,13651108582383788974135),(963,1071960626908471438),(964,932341341543014542),(965,11585073225236054728730),(966,1441214007192444960),(967,51681006338090),(968,93698170950993854387904562),(969,16175161531),(970,544999330545926169),(971,131953073455153),(972,131951059410991),(973,1711429987989159996),(974,75564763618943691797004442),(975,13892796551),(976,133605361016971),(978,127007486197902),(979,15302631643),(980,14094229639),(981,15302631633),(983,14698045582),(984,8892402629997127041232),(986,14094557319),(987,14765654173),(988,12282282035),(989,1515693),(991,175933739204640),(992,1914089222441615402),(994,125358218535047),(995,132505044336838),(997,8486326528306452783238),(998,1035928531555958918),(999,125908712800351),(1000,10537279627),(1001,981897980679020598),(1002,119860592631832),(1003,747786514375139103323181146126),(1004,133603213631654),(1005,1094477526070542490),(1006,12013691022),(1008,10335953038),(1009,10335953035),(1011,1126020317460406426),(1012,1094498968359362743),(1014,66528171769912),(1015,1053937981860438171),(1017,175925618802717),(1018,1126020315983863986),(1019,931027632500577751654765690905),(1020,16175104209),(1021,8486344547653704114310),(1022,16309403835),(1024,16309379303),(1025,1099011914909311159),(1026,3407966),(1027,63778922938460),(1028,226507180834876),(1029,16309403883),(1030,16309379279),(1031,13892796555),(1032,486439341250773040),(1033,1261601),(1034,423371354281492506),(1035,238048025772061),(1038,15302107281),(1039,1035943925054292115),(1040,16779141351),(1041,12483526717),(1042,544999334170386526),(1044,129207314825421),(1046,137455262777554),(1047,16309428459),(1048,16779190507),(1049,9224214308953087246490),(1050,8892393622248116486352),(1051,619041959399958371103059591372),(1053,75566497644411818020651146),(1054,9224425995178608017555),(1055,423369154452783121),(1056,51681006321696),(1057,1058449279075877039),(1059,8458383848191200262791364927258650),(1060,981886983818403975),(1061,145657470096019569166547312004427082432546),(1064,14094033031),(1065,1094503917571309778),(1066,73450951463264434129682638),(1068,127005875388551),(1069,14698373280),(1071,75566792792319196128297106),(1072,226503153811488),(1074,132506453770400),(1075,777500098112323837167787278395),(1076,111838699131638170830815314),(1077,1657386792259280913),(1079,10537353361),(1080,71939646596776408078729384),(1081,1089973376687325330),(1082,1089998115900416135),(1083,9224457533572756660429),(1084,132506923630797),(1085,175925820325920),(1086,175925820260384),(1087,1094478076094898346),(1088,522480785271013458),(1089,102816619479187),(1090,9224466514930870706330),(1091,133603213639863),(1092,127558852821199),(1093,13892821137),(1094,113810192154769),(1096,619041052373507220360624717962),(1097,247613398103517356857493880866),(1098,1071971074416402571),(1100,1711434386572542012),(1101,15089945614031377539106),(1102,133606435225819),(1106,1058460275534569670),(1107,13208332681419164295238),(1108,127007485812883),(1109,423371354281426970),(1111,8966198612941531283654),(1112,75564800543959785588080774),(1113,819741454247182390),(1114,1491001),(1115,9224430485583491883162),(1116,1711427238203187229),(1117,138001998373010),(1118,3984911084076289884192),(1119,133606837903547),(1120,1126002723327918234),(1121,819754099772031033),(1122,995408229805039670),(1123,1666398390298886226),(1124,1085463728873414798),(1125,8892402596458196713614),(1126,69520872399639044158505094),(1128,10537353358),(1129,1085498366912757936),(1130,589330188904001236782330003594),(1131,842273196279382070),(1132,71032730812578761746538634),(1134,102814740168824),(1141,1711431637256331309),(1142,126457931743366),(1143,1035948324644085894),(1144,133605831172274),(1145,1126025265866752154),(1147,127005942538415),(1148,8781438389294415822982),(1150,1441184319573041169),(1151,1441214006923829265),(1152,127008761307302),(1153,120407261847691),(1154,8523413689381267292294),(1155,423370803787333661),(1156,1360149213027319846),(1157,15772278971),(1160,1071983720074961031),(1161,120409141239978),(1162,1441184319505956881),(1164,111834567619477442948628530),(1165,9224444022773874532522),(1166,1261583),(1167,129207314784410),(1168,120409074057386),(1169,11745362055),(1170,55012618834602977764950150),(1171,71939498793112749145948328),(1173,1126033512673517746),(1174,100617259786279),(1175,100616455323795),(1176,8966189605742276296870),(1177,1126002723596443818),(1179,120409074032811),(1180,75566645218362758362513550),(1181,73450766775122023974961308),(1182,1126033512673476786),(1183,4103501831972760588003893858323376422833782818),(1184,131405733814406),(1185,1010195646232350740450671951938),(1186,73146911993219184277545106),(1187,75566497788544600430035082),(1188,11745312903),(1189,100617260753031),(1190,100615113023631),(1192,7600842269375557877894),(1196,16175194339),(1197,75566645434563579969233071),(1200,71939720181063231424790694),(1201,270363),(1202,1071953480082866191),(1203,1085497266528452776),(1204,16779190447),(1206,990912328639144093),(1209,1126033512673501362),(1211,113813010899089),(1215,102816619282566),(1216,9224398977977078227098),(1218,8929061901823173083271),(1219,13208386729564038815782),(1220,8486484174087707377820),(1221,9224444022774075965646),(1222,133602945056915),(1223,8855477611151603654824),(1224,101167351988371),(1225,96218006134923),(1226,16309403867),(1227,1433745),(1228,1089997561312190569),(1229,4827778040735130712100415426609286),(1230,98967590600824),(1231,13355924648408021327914),(1232,132506923262127),(1233,1089987120784138406),(1234,133605830910135),(1235,16242221173),(1236,981886984086847634),(1237,124806650757288),(1238,8412557571359201657000),(1239,8929151952371149840465),(1241,119857237393501),(1242,1089990967061004381),(1243,120410416308399),(1244,16779141295),(1247,15772475579),(1248,8781713157805590405290),(1249,101167351849095),(1250,75566719235055623102406826),(1252,544998783139414076),(1253,8633778846318163615771),(1254,8781582520977380950155),(1255,1950089428668399654),(1256,1094477526070321287),(1257,12349530272),(1258,508958438899179552),(1260,113260167282749),(1261,932341341542989959),(1262,508958438966288416),(1263,2914855805465093472273),(1264,100065222270992),(1265,11806735941475158581280),(1266,131951865233469),(1268,8043708243427744768027),(1270,96725208226775977787916302),(1271,10469965885),(1273,4464621024276342235168),(1274,8634098644228005576842),(1276,113261912113209),(1277,1080962878159519856),(1278,1026919682966642856),(1279,1053944575439527979),(1281,8855491099955487432747),(1283,1035943376842064055),(1284,1090003058735956024),(1285,131956899332303),(1286,8855477611152610369702),(1289,544997684231782456),(1290,596757829619378409443780067496),(1291,522479686363365468),(1292,114856808282388700995469372),(1293,594281947880267333963476230187),(1295,100616052555921),(1296,127008895525003),(1297,16309248139),(1300,8043618171440365453455),(1301,133605360787591),(1304,927820696128970767),(1305,981886983817895994),(1306,842273747645841542),(1307,8929305122037950038072),(1308,16309379247),(1310,1094498968359346354),(1311,8966198610739487760544),(1313,133606166618259),(1314,589328374371474593181169139854),(1316,116010826260627),(1317,842258351731556380),(1318,69520097640890996618215539),(1319,120408805433478),(1320,8929260079450311245958),(1321,91282533105681783849156622),(1325,1094498968359329970),(1328,1286286),(1329,8043618170890005627018),(1335,544998780588785693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539076,get4 s2539076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc19382b703fd 0x9e0638011090e 0x29bc31c40318036 0x5243b8863b0b8e) (w 0xc5c16f83ef02aa 0x28c05982930d66 0x121c002812f0db6 0xc4063801b0022)) (q (w 0x1e52021c019116a 0x21404a409381be 0x2a405980cb06ae 0x269c31882730126) (w 0x10c088810f0cea 0x442438019116a 0x10e063801b0062 0x16d400888b500e9))) (q (q (w 0x16a40e985bf08d2 0x10c2d585bd0032 0x9200dc01b0062 0x9600887fd0816) (w 0x14c2018c0bb0fc5 0x9c00d87d5004a 0x1fe404c84fa804b 0x8b43e7800506ee)) (q (w 0x643ea87d30a62 0xdd442d4027804a 0x7ac3ce4043800a 0x3ac1498111021e) (w 0x2fc48f84890032 0xd5c06b83290022 0x10c05f80110912 0x6e00d8025004e)))) (q (q (q (w 0x4600d880d0021 0x11ec2b384fd11fd 0x16d42ca822d1416 0xe4c085810f0c3a) (w 0xa4c1d780230222 0x6c188830f061a 0x1600c8011000a 0xea008c08b04b1)) (q (w 0x38c2e3401982aa 0x14350401b8b56 0x9e13185da804b 0x14420403b800a) (w 0x1d650c865e8087 0x9f2042c17f0871 0x24e13182b90eda 0x1b4204ac31d0bd5))) (q (q (w 0x1274279856d0c16 0x35a04cc6a104c6 0x1c141eb409b815e 0x21ec27984f50dd6) (w 0x1b5c11989e90ede 0x192c13186570b5e 0x141af86510c9a 0x28649d89d2813f)) (q (w 0xdc446981a90085 0x13b404940a5893a 0x14ec292852909fa 0x1a9a049c2630dc6) (w 0x1dc02d86ef0366 0xb9402181a90126 0x14157835f06da 0x24e373887a80ef))))) (q (q (q (q (w 0xfd411982630932 0x1b5c01183af0b6a 0xdc41af807706d6 0x24c45c407786e6) (w 0x1b5c1fa82330b9a 0x196c33086650b62 0x9a03bc35f00ee 0x1dc34185b90466)) (q (w 0x27c0028481090a 0x172a013c0a50902 0x193436b85af01c6 0x24e002809880ef) (w 0x24a04cc0e30ba5 0x10c43d880a1116a 0x71c20388d30dae 0x120424e835f06e2))) (q (q (w 0x24e01380df090a 0x29629d80050a45 0x1732054c0df0dc6 0x2a605485b101c6) (w 0x2a41b5856f0045 0x8e002835f04c6 0x19a42dc86d70131 0x1dc24080930046)) (q (w 0x99c2584023804e 0x9e15780050156 0x14ea049c26300e9 0x162430940998dc6) (w 0x234c3d881a90142 0x18ec1b987ab093a 0xa4c17186d70036 0x28600284850c62)))) (q (q (q (w 0x28404e88170ae5 0x16ac00d85c70466 0x12041af86d70c76 0x6e01184850c62) (w 0x8e42a82e306d9 0x25633480950e61 0x211a050c393106d 0x6c24f40a98dfe)) (q (w 0x139c05440c78816 0x20d2054c4f309ea 0x12d2065c2dd05c6 0x1405440cd800a) (w 0x175450180268153 0x27a069c23b0cfe 0xfd44e5407780ee 0x22d436888110152))) (q (q (w 0x28fc06982630366 0xd7c38186ef0852 0x6c011807706e6 0x24a03bc0050476) (w 0x1fcc27a87050852 0x16c42e6823301c6 0xd7c01180770cca 0x103433640778036)) (q (w 0x98c33480cd0762 0x1cc442a831d066e 0xe541cb865b0c9a 0xd7c03b86d70726) (w 0xcac4d440778036 0x24c11d89888127 0x24e03b83730476 0x19a4336840b0141)))))) (q (q (q (q (q (w 0xc7411985eb1426 0x1cc433a86670b6a 0x1b5c1b5865b0c9a 0x6c1af80770126) (w 0x14644284077800a 0x24e00285e3100a 0xd042ad831d10a1 0x147204fc0050a76)) (q (w 0xef443540a1855e 0x42c1ca88708153 0x6cc13d40d38726 0x25604a864c8213) (w 0x1a42089c8b50501 0x1b8c1a0412f800a 0x20b418e88050a3e 0xd7c1b98429070a))) (q (q (w 0x28209bc0050036 0x14fc416816786f6 0x3342b6831d02f3 0x171c31b826d013a) (w 0x176a04ec62b0c6a 0x27ba0bfc005116a 0x144f288c513e6 0x2164039418382fe)) (q (w 0xdb40c181e3097a 0x1dc04e870305e6 0x4dc1b9801b06be 0x1694018858280e7) (w 0x552018c0e301ca 0x168429380bb0fc6 0x15c00c40318062 0xc625e803101b6)))) (q (q (q (w 0x4dc04e837300e6 0x1ce1af801b00ee 0x13f414081bd02f5 0x22d40bf89e50936) (w 0x127c20f819b000a 0x27c049415581da 0x35c06d851f0146 0x20b419588050e2a)) (q (w 0x37c0aa4093800a 0xe1424f841f0126 0x1dc09b809d00e6 0xa4a039c35f0036) (w 0x6c205898b0196 0x126c11488168127 0x35c1958a28813b 0x8c1b980db1312))) (q (q (w 0x2744387409f80e6 0x12f40c1816501b6 0xb8c16c871705e6 0x8c04f809306da) (w 0xdcc018837300e6 0x27430c4073813e 0x6c2148385134a 0x173433280770c5a)) (q (w 0x16c204ec00500e6 0x173404e809f81c6 0x14402409d80e6 0x2742bc80748197) (w 0x1cc2e6826d06be 0x27c4ee4075800a 0xb8c16c871705e6 0x8c049866106da))))) (q (q (q (q (w 0x18b42e6826d00ea 0x8e002807700e6 0x1f62039c2270b61 0x25436b4075825a) (w 0x24e1af801b0046 0x106c151812b0771 0x27632d86d6812b 0x27204fc0b11291)) (q (w 0x28e4049c0230126 0x4de36b8022813b 0x24a03bc0770c62 0x34c36b40c7818e) (w 0x8a41d040d38826 0xef408c857b02ab 0x199c30e86070cea 0x6c06981370cda))) (q (q (w 0x31c011809d0126 0x136c36b4093800a 0x8c00d809303c6 0x464311401b80ee) (w 0x142bd40238cf2 0x24e002858880ef 0xf6442803d10fd 0xd0204ec0050685)) (q (w 0x1419f40c7800a 0x4de002834481a7 0xbaa0b2c00505dd 0x14178417b800a) (w 0x60e00287ec82ff 0x126a0cdc0050d45 0x142bf41b5800a 0x716002857c836f)))) (q (q (q (w 0x11120f6c0050489 0x1430441ff800a 0x83e00286ee8413 0x1e4211ac0050a85) (w 0x143c74245800a 0x9d6002854c84e7 0x220213bc00504ed 0x144834281800a)) (q (w 0xa7e00288248507 0x135215bc005059d 0x1440342b9800a 0xb1600289c8857b) (w 0xf5a163c0051029 0x1435642cf800a 0xb8600289d485bb 0x134a172c005108d))) (q (q (w 0x1445542eb800a 0xbbe00289f285db 0x28da178c00513b9 0x1450942f3800a) (w 0xbee0028a0885eb 0x1aaa188c005142d 0x1441f431b800a 0x16002854a867f)) (q (w 0x12402681a3041d 0xd06246849e8347 0xae615781510571 0xd0e10f88f7041d) (w 0x21921a2c78d04fa 0x21f431c434791a6 0xd2e13685d68693 0xa21a6c4111195))))))) (q (q (q (q (q (q (w 0x207c47640298652 0x2c4437434f8012 0x13f426b89ec86a3 0x35c056850686a7) (w 0xd6636b837886ab 0xfba1b5c0610699 0x9427942df85be 0x32a1b7c27b06db)) (q (w 0x265c2ce43718e0a 0x11aa1b9c5bd01ce 0x183c0d986850dae 0x39c2ce867106e6) (w 0xdce2de80e30bae 0x13cc36883510c71 0x167407185d7004a 0x1a2411985bd01ce))) (q (q (w 0x265c10743758b7a 0xdce1b98374871b 0xdd620b816100f1 0x25120f6c15103d9) (w 0x122445b438f910e 0x24e403c800e8723 0x93c06e407982be 0x2dc1c7821a82bf)) (q (w 0x23e245808e849f 0x574007800b1335 0x3e05187188017 0xb9a0aec1b10b3d) (w 0x14ea01ac0350082 0x1fe421a404186be 0x1bc3ee87cc85cf 0x21821c7c00d0012)))) (q (q (q (w 0xbac309439d804a 0x1d52175c7d70c66 0xe9e12d83a1804a 0x1da1d4c0df0741) (w 0x8cc2d743b78aaa 0xf0e39a81c48773 0x2212172c36505c9 0xaec1ae43c9890a)) (q (w 0xf5e3e081c486bb 0xf3e1e7840d0875 0x20221f2c6fd0389 0x7aa1f3c3f5004a) (w 0x1f40eb41eb8116 0x9f4106821104d2 0x6ec0dc84fd09ca 0x276a0ebc39d036a))) (q (q (w 0x14540db412b8256 0xf5e15783d684d3 0xfae12a87ef04a5 0xfaa1f7c9cf0369) (w 0x12142058959040e 0x249a086c1df021a 0x12620efc27104de 0x286c08d420786e2)) (q (w 0x1fda08dc1910326 0x14221b8c4f30aba 0xa0a1f5c307060a 0x98c103440581ca) (w 0x101e23482bc840f 0x85a121c2cf0485 0x19b44d689fb0402 0xdb43f94429823e))))) (q (q (q (q (w 0x10c609380e0885b 0x87c10b81c91231 0x6d42aa84fd04fa 0x2702222c25b00ee) (w 0x265c2cd444d882e 0x113422285d501ca 0x9c421887db070e 0x4a4214818502fa)) (q (w 0x85c10f82fa81cb 0x2462214c66d135a 0x9440e48431876e 0xf24244842902b2) (w 0x4a4093811f1162 0x39609380e101ca 0x19c52241598436 0x19b40ac81d901ca))) (q (q (w 0x56638a81e10a16 0x56420d84170861 0x8740e480e50fb2 0xd942e940e581ca) (w 0xf861f283e082b3 0xa1c14583db0c89 0x125419a84728853 0x942b68263040e)) (q (w 0xaee15d83f08863 0x34060883d128d 0x11163d588d287e3 0x256a0dfc1bf0b81) (w 0xb5c16f444d882e 0x3ce1fb80f285af 0x161216fc799025d 0x6cc1ce43f784da)))) (q (q (q (w 0x114e349807688a3 0x1bda22ac0ed143d 0x24f222bc13d0e9e 0x25a40f1810d12b2) (w 0x130222cc7fd090a 0x1f6c0be84571356 0x80409e81e3090a 0x78c10b821d0792)) (q (w 0x2441d586a882fb 0x2410e817d0d76 0x192a100c1e3090a 0x13d42e582e5017e) (w 0x96c4d5827b04e2 0x194c43f89330366 0x83c1c2890b07c6 0x116424280910756))) (q (q (w 0x85c09e821f0ffa 0x5f405181e3043a 0x2fc0474091934a 0xa8c506821a811f) (w 0x4f624f841f025a 0x292a0b1c41702c5 0x121401e42e58176 0xeae2458776807b)) (q (w 0xd721e4c41d0e11 0x1044086435d890e 0xf8e244844c821b 0x1fea20fc48b0fe9) (w 0x1074180444d8012 0x115e056886e8603 0x23ba17bc48b05ed 0x56c1b544598012)))))) (q (q (q (q (q (w 0xdae20d876a82b7 0x9a1e2c0070789 0x10dc222402786ca 0x71e0e387b0888b) (w 0xe22231c0090f95 0x37c0184389861e 0x119620e88d48063 0xaea1f8c48b07e1)) (q (w 0x104404242bb882a 0x2e205800a810b 0x1b3a03cc0bb00f1 0x12141e2447380ba) (w 0x11d62438890878b 0x1e2127c24f13a5 0xf3c50a407980c2 0x241448886b4879f))) (q (q (w 0xa4c201896688f7 0x102201c10f020e 0xc0c26783790a3e 0x2732020c2b90d92) (w 0x89c1d042b9883a 0x23643bd837488fb 0x16ac119863a86eb 0xdac0a281208933)) (q (w 0x188c1148686828b 0x16a408c83ee86d7 0x8a443d43ef8b6e 0x6fe0e081be8937) (w 0x22f20e0c4850dbd 0xc3c44a44a384c6 0x99c12144ab881e 0x290c1c28a5a8487)))) (q (q (q (w 0xb12257c1e50656 0x103c0e344b184da 0x12de0038464896b 0x1942260c2af02c9) (w 0xe0409e44c982a2 0x106c206849d0832 0x984176413d8826 0x8cc2d044cd8156)) (q (w 0xd9405580a4899f 0xb2c16983da89a3 0x233401084b68597 0x1eda169c06d034e) (w 0x104c49844b78dae 0x1356365839089a7 0x267c01782990a01 0xb2c1538321063e))) (q (q (w 0x17ac1be853b02fe 0x1bf428982af0982 0xbe0db8529038a 0x10ba165c0b301ad) (w 0x106415043c38786 0x10be11982f48543 0x261226cc7970739 0x1c23b44db8012)) (q (w 0x1c032812488ef 0x13761a981b4824b 0x60a0f8c1f106fd 0xfa21bfc5d9099e) (w 0xa7439243e98812 0x13442c244098036 0x3ac37044d18b26 0x36607680d889bf))))) (q (q (q (q (w 0x57e0af80211175 0x10c2270c3030a19 0x226c22184318ab2 0xfd413283dd04e6) (w 0x6d425981c50dfa 0x10c2271c26307ce 0x155c21544319136 0xf7413984e30886)) (q (w 0x71437e873504ca 0xf9c19a81b50966 0xfd410382d104c6 0x994155884a84cb) (w 0xb74215822505a2 0x13f40e287350da2 0x98c1f38335036a 0x195a132c3f5040e))) (q (q (w 0x14541ec817b1416 0xcf404083228557 0x19f4155844f0a3a 0x192428482a9077e) (w 0x71437e81b70ce6 0xcd421080cb0aa6 0xfd4103826307ce 0xb52040c51b0c76)) (q (w 0x20414682cd06fa 0x81c0e286fd084e 0x18ec1fa84311136 0x19cc0dd85f90372) (w 0xfac1e486568103 0x1e2c1c0808104ea 0x83c0a4843f03a6 0x6cc271889b0862)))) (q (q (q (w 0x19242fc82650352 0xcd40da84b30ce6 0xfd4103826307ce 0xb1a040c63b0d06) (w 0x8840e5887b12c6 0x98c0da84fd0102 0x1db41d040818c76 0x6ee409812e8373)) (q (w 0x2920e5c1bd0739 0x75a103c663136a 0x189408a822910f6 0x266430786dd0766) (w 0xb7413a81b30776 0xf541c0866f0bea 0x8860da84fd0d12 0x9963ba87d106a9))) (q (q (w 0xc4405383330649 0x175c4da82070bd6 0x3b419d866f04ca 0xba41828307135e) (w 0x9961198688840f 0x105c1f489c51085 0x11d2146c48902c2 0x183a154c4870576)) (q (w 0x13cc1a442ab867e 0x183c0d880251216 0xaee2de859d01ce 0xaac11384dd0c49) (w 0x183c0d882bb031a 0x6362de859d01ce 0xe72155c4510d09 0x19c41a342bb86e6)))))))) (q (q (q (q (q (q (q (w 0xb4621685d6859b 0xaec0d482cd01de 0x6341b983190816 0x9941b9860f0556) (w 0x9942de40ef8b7a 0x11ac1af8098831b 0x11442ce868501da 0x13f41b9818d046e)) (q (w 0x1a040db8529036a 0x1672077c0ef0c1e 0x13f41b9823708e6 0x1954132860f036a) (w 0x3be2de866301de 0x11ac42d83690e55 0xe842ce868501da 0x3bc0c6823708a2))) (q (q (w 0x183c0da84fd06e6 0x6360d8840481df 0x8a4132c8f70c49 0x3bc1d0821f0557) (w 0x258215dc63904c6 0x1c0209fc107027e 0x122438142cd83f2 0x87c15580ee85ab)) (q (w 0xdcc1ce86890557 0xc3445243058352 0x9a6134852e8647 0xc6c10f822d04c9) (w 0x16f436a86890776 0x1c0c18286710526 0xaec344426581de 0x3bc381848906e6)))) (q (q (q (w 0x1e6c36b834a8667 0xccc34080cb0e0a 0x994342867106be 0xaac1b982d08667) (w 0x247c18a42ab8d12 0x195205ac0b512da 0x1a045058221040e 0x3bc20d83730702)) (q (w 0x77a103c2650d0a 0x81c0b088430242 0x3bc20d80b50cc6 0xa4c1998265060a) (w 0x1a2415d82ab0ce2 0xdc42de40b586e6 0x8cc2de41df86e6 0x2d605a868905e6))) (q (q (w 0x3bc05a841103bd 0x2d2077c0250d12 0x3bc1bb87ab10ca 0x11a414f40b58ce2) (w 0x14dc1cf40ef8b7e 0x120441681c506f6 0x16dc1de80ef016a 0x22943788295066e)) (q (w 0x16fc2da82930566 0x6cc10741df8b5e 0x1692103c2f9083a 0x244257820f08ee) (w 0xa9c1d188b50312 0x4d40b781010a06 0x10ac1ef81f708de 0xfd414f82f504ea))))) (q (q (q (q (w 0x16cc2d685a3077a 0x14dc01285450592 0x16fc2dc81c50dfa 0xa4c2d782b5055a) (w 0x12d42dd416f8b6a 0x1be414982db02de 0x5be2db85b50b5e 0x11cc0368a53041d)) (q (w 0x12441684850b56 0x103c3e382fd066e 0xe142da85af0df2 0x6260b781b509ae) (w 0xe8c08a821b1169 0x87c2db85bf052a 0xfd417a842b040e 0x5bc0c485bb077a))) (q (q (w 0x940e285450a6e 0x16e42da85af0df2 0x2d20b7c5bf0b6e 0x5c408b40ef81de) (w 0x11e424a83dd03ea 0xcc42ae856d0dfa 0x101c1408025038a 0x71c1f984690306)) (q (w 0xb242d685a3081e 0x6262db837d0b7e 0x2d40c480ef0b75 0x1be414985b702de) (w 0x5be2dc85b50b5e 0x6a406f84dd041d 0xf3c432813b032e 0x10fc1c08a0b1202)))) (q (q (q (w 0xac435a804905b2 0x16bc37c816f0de2 0x16aa09dc5b50526 0x6a430684850086) (w 0xb641e7886501be 0x1bc4158813b016a 0xa4c2d786f902de 0xdec28e413b8b6a)) (q (w 0x1bf409d85bb049a 0xa7420c85b9038a 0x1be40b786f1055a 0x16ea09dc5b50b5e) (w 0x1be409d838903be 0x1a3a09dc5b50b5e 0x50c0aa80df0a92 0xef42d488b50232))) (q (q (w 0x1a341bc41558b7e 0x50c23f80df0aca 0x11bc1f54143877a 0x168c2fd829f0786) (w 0x6cc1de85b30b5a 0x9fc06f89d282df 0x8c40da84fd02de 0x6cc0aa8143043e)) (q (w 0x16d41498a39041e 0xba400d84810b7e 0x16dc2da889d0276 0x71a077c5b701de) (w 0x16ec20587f90802 0x3be2da829301de 0x2d4234845308f1 0x21e41dd85bf1002)))))) (q (q (q (q (q (w 0x50e07785b50526 0x12a418f84bb10d1 0x556234817707fa 0x55420383611125) (w 0x16cc2d685a303ea 0xf1c09c80770aaa 0xff428181f082ab 0x125c24a836107fe)) (q (w 0x16cc2d685a302aa 0x1554012856d08d2 0x5561e3813900ee 0xcdc224837b0499) (w 0x5542d88829063a 0x1dc2ae855508f2 0x2d42348183004a 0xf542da82930592))) (q (q (w 0x16fc07784130736 0x214a0aac1430b76 0x16d40aa88af066e 0x250a077c14301de) (w 0x66c23c83610446 0xf5c0a580f70622 0xfd40d7855d0142 0x71437e80250a8a)) (q (w 0x16a406f82ee81ef 0x16fc2ff80750db2 0x16d43d3840d0b76 0x60c09e88b48287) (w 0xbdc2d28143016a 0x16d414987a707e2 0x169c09d82e90b7e 0xc1c019413d81de)))) (q (q (q (w 0xf5c117823106c2 0x6cc0c1840705ba 0xf2c3ec403387ea 0x8042d2803d03a2) (w 0xcc05a807503c6 0x4f42d880f70b52 0x1c0c20685a70b76 0x16cc2d685a3093e)) (q (w 0x16d414982c90b7e 0xe6c07785b90276 0x13436785828067 0x1b7445a403d8092) (w 0xa5407a803d041e 0x157423c83bb0762 0x11a40c182af004a 0x122c05a83810b62))) (q (q (w 0x16fc019849d090a 0xce09d80ef0b72 0xb9a01ec32710cd 0xeec2dd83f3081a) (w 0x16d423c83e7092a 0x11a401e80b481eb 0x16ac2df80f508ce 0x6d425985b50f4e)) (q (w 0xcc012856d0aba 0x16ac13180ef0b72 0x144c297403d8066 0xc2c35781c5052a) (w 0x20742c140f58842 0x54401389df0b42 0x3bc2dc813b0b6a 0x13f43df402784c6))))) (q (q (q (q (w 0x2741f985250872 0x98c1b282090156 0x27425b85a0813b 0xcc2d5886501be) (w 0x4ec01e85b1055e 0x1fe420680ef0b72 0x99c162409d8b6a 0x1b5c20485a1016a)) (q (w 0x10343fc809d06be 0xcc2d585bf0b6a 0x1bf40b3409d807a 0x83c20d81c501ea) (w 0x168440e8583047e 0x2742dd83f50412 0x16ac01e85b1055e 0x3bc2dc85b50066))) (q (q (w 0x5e405a40338276 0x334203856d063a 0xfd41b2826d008e 0x11e23483e6807b) (w 0x15140fb846f127d 0x9418d829f060e 0x16b42d183f504ea 0x16d414982c90b66)) (q (w 0xef4077813b0b72 0x16ec01985b70b7e 0x98c1988496813b 0x23ac22581cf022e) (w 0x15742b6855508f2 0x11a401280770502 0x16b42d180b506fa 0x3362df85b70592)))) (q (q (q (w 0x71c07ac411041d 0x125403f83f302a2 0x4e4475822904c6 0x10fc2d9819b08f2) (w 0xa4c04e87f9019a 0x15740da84b30b6a 0x16e42d580250ada 0x1fe2df803301de)) (q (w 0x10441e8813f0875 0x9c0d4820f0806 0x6c43280df10fa 0x1fc233845d0b62) (w 0xe1417481b509fa 0x2743fc85ab019a 0x3bc2dc813b0066 0x112a013c5b50526))) (q (q (w 0x221c05a837d0b86 0x1dc0cd8555043e 0x1fe2df85b90b6e 0x16fc03f88b50335) (w 0x1fe07780270066 0x7242d388b507dd 0x1214401845f12d2 0x1fc2338469016a)) (q (w 0xcc1c2809d004e 0x160a013c5bf01de 0x202c05a407f8362 0x3361b284b0813b) (w 0x2d2077c37d0141 0x2b407d40f789a6 0x74c1394139815e 0x4f647880b48277))))))) (q (q (q (q (q (q (w 0x2d209fc82f0169 0x22fc05a4143890a 0x55621f83408297 0x59e207830f05f9) (w 0x2d20b7c8550169 0x24f405a41779002 0x62622f80b482f3 0xa74295803f0601)) (q (w 0x19d43e241979152 0x4ae0958196835f 0xe1c13b83e30d05 0x24408a8295016a) (w 0xfc09281a70602 0x19f4174841d00ca 0x4940d7852a824b 0x8423241258256))) (q (q (w 0x1e22010c06b13b6 0x2dc38c412b80da 0xae40358102832f 0x95c4ce81810f0e) (w 0x65c095841d1182 0x1ac0cb812480d7 0x86010852a80d7 0xc3c156851d0d0d)) (q (w 0xa5437e830105fe 0x19f41be8277038a 0xf4a092c065083a 0xa741d882ff0866) (w 0xae40d38115024a 0x1a0c1c0802100ca 0x122c2428489016a 0x1074095819700d6)))) (q (q (q (w 0x1a0c37286648043 0x1c544a486ca80d7 0x23b2092c48504b2 0x2524295808b0042) (w 0xbc0df89648257 0x1924077848f0d0e 0x112c33a85f90ce6 0xf6c0e480770aaa)) (q (w 0x71437e837d055e 0xbc025859e832f 0x5cc2478055094e 0x267c1ed83210d0e) (w 0xdf4227844b01de 0x1a0c2aa86fd055e 0x122403b81c50cca 0x17e433986490916))) (q (q (w 0x8432b81870476 0x1044343402f8056 0x71437e819701de 0xdd4005828c832f) (w 0x65c34184170ef6 0xbc01086570cea 0x23041c386650392 0x19f405a81c9005e)) (q (w 0x1472005c12b024a 0x1e20cbc79b06b6 0xc740cb86870822 0x15542b686fd089e) (w 0xdf403b8025038a 0x96c00581630d06 0x4ac01788c104ae 0x2d433e86750392))))) (q (q (q (q (w 0xa02005c125070e 0x1bf41ed85eb091e 0x9a2017c2af038a 0x131c14c84cb114e) (w 0xabc1f08157094e 0x71a03cc0770a6a 0x1e4016806b0606 0xfec0178321063e)) (q (w 0xf6c34383f307f2 0x7141f086fd01de 0x122c1be8665055e 0xe4412c8683093a) (w 0x19f409280b50016 0x61c11d86730c92 0xa3a005c0210cae 0xb4035817f054e))) (q (q (w 0xf5433986490002 0x167a000c665055e 0x5fc18480491192 0x131c265829704d2) (w 0x1a1c0008157094e 0x19cc32480a107f2 0x5cc0db8515030e 0x1bf44cf82af07b6)) (q (w 0x125a016c665038a 0x267412d82711366 0x2672017c8c104ae 0x125c4d9827104de) (w 0xc0c035407984b6 0x6fc4b381a30143 0xf9c24a868707e6 0x942b6841b0cea)))) (q (q (q (w 0xa5c0bf40ef87aa 0x129c263804b0996 0x12441eb800102ae 0xd8c40e859f01de) (w 0x19d433986491366 0xabc0db8515030e 0x5144ce816d0cca 0x12405040018736)) (q (w 0xfcc0df834d12ce 0x424982bd0d0e 0x942b68675133a 0x44a000c14507aa) (w 0x10e40d4803301ce 0x832019c06b0606 0x69c1c58115044a 0x167c01980490096))) (q (q (w 0xfd41fd868700aa 0x7bc1ea841b07e6 0xa4a015c02b0c4e 0xd7c4d980cf008a) (w 0x7f4295802b057a 0x94400081d903ba 0xb4220844700f2 0xf541c08145012a)) (q (w 0x8432b823b0cea 0x6d427284fd087e 0xc7c19080250ada 0x6005839b0cca) (w 0x59416482a70a05 0xab4161846d02fe 0x1c6c39b86b7016a 0xae0c281810836)))))) (q (q (q (q (q (w 0x5fc15380150535 0xac341806b055e 0x8942548101097e 0x84c106802f03ee) (w 0x9428a84e50ada 0x19cc32481b7036a 0xe6c01086570bf2 0x9640e4866502da)) (q (w 0x189c08a89390092 0x95c0c081a10252 0x7ac47940158836 0x540d0871b0252) (w 0x19d44ce8181030a 0x230412b800b082e 0x56244816104b2 0x122412b825b0375))) (q (q (w 0x5400581210352 0x19c46e400b82c2 0x180a005c00b002b 0x1ac1eb83030616) (w 0x1a0c20f80218cca 0x8601086828057 0xac125808b128e 0x82015c1490cae)) (q (w 0x6540158247011e 0x540248149033a 0x14ac005806d0cae 0x16c2cf806100ce) (w 0x251c04589208043 0x12dc4d9402b8916 0x403585eb0606 0x79c05a802b0cca)))) (q (q (q (w 0x1a0c33a80490042 0x2c0368657002a 0x603080670a56 0x2d2005c3270169) (w 0x76c05a40158906 0xae23080b48043 0x2d2016c4810169 0x10fc1c0402f8706)) (q (w 0x11622d80b48067 0x1232025c32b0169 0x78c05a4055887e 0x1e60f280b480d7) (w 0x2d2047c43f070d 0x20b405a40958fd2 0x33e3fe80b48143 0x2d2077c7d90169))) (q (q (w 0x1ae405a410190a6 0x48621f88748227 0x2d2092c80d0169 0x10fc439412b83d2) (w 0x55e49580b4828b 0x2d20b1c9950169 0x200c05a416588ba 0x5ce3d080b482db)) (q (w 0x2d20c0c4c50169 0x10fc17d418592e6 0x65e51c80b4832b 0x24620d0c89d0169) (w 0x288c05a41a3887e 0x6ee19680b4835f 0xfb20dfca3d0169 0x10fc4d141cf887e))))) (q (q (q (q (w 0x74e21f821883a3 0x2d20ecc43f14a1 0x1aec05a41db878a 0x6e00d80b483bb) (w 0x2d203ac0750169 0x10fc29641df8bfe 0x7963ed80b483c7 0x2d2086c10d0169)) (q (w 0x10fc19740918122 0x5f60be80b483cf 0x217a0f4c43f05ad 0x290c05a41eb887e) (w 0x7060e080b483df 0x136a0f8c4af0169 0x135405a41f7887e 0x8064c680b483fb))) (q (q (w 0x18da05aca2b0169 0x9841d042078d8a 0x84e03686b48413 0x57e004815f093d) (w 0x179432c81d70cc1 0xabc4ec41d78c32 0x31c09b83a102b2 0x22d40db852903ae)) (q (w 0x49c3d4831d03ce 0x27c004823b022a 0x19c06d80df0146 0x2fc20b841d0822) (w 0x67c11c40c79292 0x86c4a581f90492 0x31e03380c71292 0x167c2c9803d0b09)))) (q (q (q (w 0x1cbc4ec89e5037a 0x31c45a839d0742 0x36c06f809f01da 0x1074208849d00ce) (w 0xf64a480bf082e 0xf601e806702bd 0x28c04fc3650149 0x156c2f1871105ca)) (q (w 0x3fc05f814711b2 0x29605b80bb007a 0x1240bf82951175 0x23e401e81470bc6) (w 0x6dc28a803d093a 0xf40a385e3055e 0x31c07d81ea818f 0x31e01e820b014a))) (q (q (w 0x179c49b848b03d5 0x82c052803d018e 0x50c07e82c0818f 0x31e01e80a5018e) (w 0x12240b081eb03f9 0x29401e80c70ab6 0x60c0a140c78416 0x3fe05280dd0002)) (q (w 0x37407f82290001 0x444a04001814a 0x374000849f033a 0x601e80a5018e) (w 0x1712008c70f0bb9 0x37c07588b5085a 0xe9c12840c7897a 0x784441821f0332))))))))) (q (q (q (q (q (q (q (q (w 0x37406f80c70e66 0xf40008011097a 0x90a000c715014a 0x1c4a008c0ab06ca) (w 0x1c4c07c403d815e 0xef44c340a59292 0x189c45a8182815f 0x3fe07582ca818f)) (q (w 0x49e2e280e30b51 0x20720acc0df06f1 0x49e093815f8c3a 0x16a409380e70b15) (w 0x2cc00a8980824f 0x184c093803a82c3 0x70419f85fc8077 0xec2c58127018e))) (q (q (w 0xcfa01dc15f116a 0x17f40938199916a 0xb40af858b1372 0xc0c1ac415f818e) (w 0x57c0db8515056e 0xec30e861901d6 0x124530403b81fe 0x3ac0b0403b8076)) (q (w 0x586017828c82bf 0x6762e582090c55 0x7062da80e30b9d 0x5409581dd0301) (w 0x5400580a08257 0xa8c0d0838483af 0x75c005861d0672 0x77405c85dc83bb)))) (q (q (q (w 0x540ef8357007e 0xfe30e87a70016 0x9f20eec04d06a5 0x410741df8452) (w 0x37c10f89d283d7 0x6cc097810903fb 0xb1414883ae8213 0x12942e7836504da)) (q (w 0xe4c1cc816d0cb6 0x4261b681088413 0x37c370803d0985 0xdbc09785cf043e) (w 0x265c2ca81bd080a 0x4261318109041e 0x6c421e83190799 0x43c08581110352))) (q (q (w 0x4ba10cc397072a 0x8640fec36f03fa 0x10dc0d481fc8443 0x19b4110820f0822) (w 0x42631882630212 0x86433641fd8412 0x3d421b42098366 0x230a10cc1a90412)) (q (w 0x886087810b0222 0x3643ba81391249 0x6a4104820f00b6 0x1294318826306de) (w 0x3ac0fe810b0442 0x8640de866c80b7 0x16542da80e7073a 0x16e0fe822100b6))))) (q (q (q (q (w 0x6d427e82210fe5 0x70402d85cf03fa 0xe410a405b80b6 0x8e40f089131386) (w 0x129406e883304f2 0x42c088848b017e 0xe6084805b021e 0xe640b282210305)) (q (w 0x16e02d86750726 0x16a06cc7750e1d 0x233410740398072 0x42601c881c80b7) (w 0x1fe2085c0390525 0xe4080410f8072 0x44601c88648203 0x1b1a09cc0390f89))) (q (q (w 0xe435a41658072 0x70601c88f28307 0x6020f0c039062d 0xe451041818072) (w 0x68601c81a083fb 0x1e9a104c0390df1 0xe436b42158072 0x88601c89fc8433)) (q (w 0x12da111c03908f5 0xe415442258072 0x84e01c82128463 0x4aa0afc03902bd) (w 0x86408840398072 0x8fe1f2851c8257 0x231a121c28b050e 0xa02123c2890516)))) (q (q (q (w 0x926144828b08d2 0xa1c107815107c1 0x5fa125c6290516 0xf8428a814912ca) (w 0xa2c1438285036e 0x24c324424d881a 0x14540bf817b00e2 0x163c1438285036e)) (q (w 0x1c612681a90386 0x24c0e1c0df01b5 0x5fc024818b0c92 0xa140db83e10a2a) (w 0x1c4107828b050e 0x1d8423f40718c7a 0xeec3248229048e 0x52c01980711112))) (q (q (w 0x84c125418b87aa 0x42a038c0710316 0x62e016802f10ee 0x91e144828b0f05) (w 0x93603881770c89 0x934123c3b7048d 0x9344df8628849b 0x4da038c0710c8a)) (q (w 0x91c314400f801e 0xa24143800e849b 0x4fc4d0824c801f 0x96629b81c484a3) (w 0x180408cc119074a 0xa2c142825104b7 0x462128c0710c86 0x466321828b050a)))))) (q (q (q (q (q (w 0xe7c0bd84e107b5 0x71429a85130dfa 0xa2c143828500ee 0x94432280710c86) (w 0xc3c21a42658822 0x1dc29a839f0776 0x1bf41ed83f3050a 0x944322828b038a)) (q (w 0x104414380710c86 0x190c12d82650c7a 0x1c6145828500e2 0x946145828509dd) (w 0x90e03882430c8d 0x14d412888210c85 0x90c322848900ee 0x1f842c742438c02))) (q (q (w 0x4dc024804d0146 0x6dc289852902fe 0xa1c142863f038a 0xbc08c42518512) (w 0x180410582510072 0x91c121824b0c8a 0x932128c2430c52 0xbc111425b8486)) (q (w 0x18041058119082a 0x191412d82510c7a 0x13c208cc2430496 0x3a0b9c7af02e6) (w 0x5cc31f81b70a52 0x82c0368139119a 0x3cc1f041398232 0x73448586450852)))) (q (q (q (w 0x1bf41cf844f0782 0x1dc0e285350aaa 0xa2c14382850476 0x61c14480030c82) (w 0x93403886470232 0x10a2001c6430272 0xe7c0bd8423032e 0x71429a85130dfa)) (q (w 0xa2c143828500ee 0x91c001863d0232 0x18a403886470c86 0x108c35e842881e7) (w 0x5fc0bd81150092 0x144c37e839f074a 0xa1403b81c50a6a 0x190c08c828b050e))) (q (q (w 0xc31e80710c8e 0xe431f400381e6 0x3ce11f86448073 0x42a09cc1830005) (w 0x1b409c41738646 0x147432241398232 0x191c0e286fd0516 0x18a416a828700e2)) (q (w 0x5ee08c8003048e 0x28c05588d10b91 0xe41448287026e 0x18a401781b70a52) (w 0x464001817b02c2 0x5fc024820b00e2 0xa1c14281390c7a 0xa1c07981b70a2a))))) (q (q (q (q (w 0xe03886470516 0x540858a4f0fcd 0x181400186150016 0x14cc2bb40398016) (w 0x191c1458287050a 0x54322864912d2 0x1c60cb80390c86 0xa2c14282590aed)) (q (w 0x3ce01c86490c86 0x5407988310c8d 0x2c04a824a81e7 0x191403880030c2a) (w 0xe601c80f3070a 0x3da010c0210309 0x1e42b484f1025a 0xd4080802102f2))) (q (q (w 0x100448d810f02de 0xb4017810b0316 0x103401c80030c2a 0xd611285c88043) (w 0xa2c143823506ca 0x191401c863f0512 0x2560a480718042 0x2440bf804912fd)) (q (w 0x4dc290851300ea 0x54431481e50146 0x2544b4860100e2 0x18541448287050a) (w 0x191401c863f0006 0x54403840958042 0x18a401086450c02 0xd2038c0950286)))) (q (q (q (w 0x139c37587050022 0x6a413d84f309ea 0x4a447b8085043e 0x50c314826300e2) (w 0x18fc0018615012a 0x43c01086450072 0x102c12586448043 0xb8c1d48110806b)) (q (w 0x43c2d681c70466 0x8432482630216 0x1c4208803480e3 0x4340bc40358c52) (w 0x1ac3c980cf070a 0x185401080350286 0xbc32240218006 0x1bf42bb851d0c86))) (q (q (w 0x28c09b85210a6e 0xa1c142817d030a 0x8432382890516 0xc30a806b0286) (w 0xbe01c863f0c92 0x14a42e4826109d9 0x3c01e80a301be 0xbc314871301b6)) (q (w 0x185431e80390c7e 0x3e31e80650006 0x1201ac02f0495 0x1e9417e86430606) (w 0xd43228415057e 0x18040d986490c7a 0x18c0108647001e 0x7bc3e640058c7a))))))) (q (q (q (q (q (q (w 0x1b403484f100f2 0x1431e80030c2a 0x4dc29c85768007 0x3740c180a30c86) (w 0xa241458287050a 0xe431f80210c8e 0xe00186490c7a 0x14940de84fd11f9)) (q (w 0x3b409b85c90b1e 0x37406d80a301d6 0x843238289050e 0xe431f802f0c52) (w 0x1724051822a800b 0x147c14481370156 0x14024817f0a22 0x18fc14382850006))) (q (q (w 0xe01786290072 0xe00182490c91 0x592002c0e50c6d 0xc4c02c400f80d2) (w 0x2422b89508043 0x17da017c0ad001a 0x126c31b403581c6 0xe8201cc6230d0e)) (q (w 0x94279878d06d6 0x194c4fc8450807b 0x19645a845080b3 0xc028804f0941) (w 0x18dc25289e4809f 0x6ac0278193047a 0x834049807d03e6 0x8c343836b0422)))) (q (q (q (w 0x19433585f10c46 0x1bcc03b84ad00b2 0x1e5a011c03d038a 0x11441d404f8fc6) (w 0x4dc1dd80a3076a 0x6dc11685290636 0x188c00386870b76 0xa8c19c831d00ea)) (q (w 0x5dc33f8661055e 0x20ea022c1430e06 0x4dc10680a30392 0x6d4116852909ca) (w 0x188c34385bb036e 0x11408a867f055e 0x1d400381430e06 0x19841518339063a))) (q (q (w 0x1834329404582ee 0x142a022c143008a 0xe82028c0c10186 0x61c3e64059840e) (w 0x1c605c818080cb 0x9cc501898f041d 0x12742438033006e 0x72403884590382)) (q (w 0xde05c808b0c6e 0xdc038836b0329 0x72401481a280eb 0x1d41ae80cb0aa6) (w 0x1d6038808b0172 0x1d403ec48b0381 0x70203ac0b90116 0x21624580b90116))))) (q (q (q (q (w 0xd7433f891d0ec5 0xca405c81c50de6 0x25408a821c812b 0x280c31b82730392) (w 0x2e4194835d041e 0x25409d8622812b 0xd74038820f1406 0x1c631b80b90652)) (q (w 0x1c603880b90e31 0x1d441d4095936e 0x122c1ae8095001a 0x1c619480b900e2) (w 0x95203ac08b00f9 0x1f624580b9010a 0x23410280c9012d 0xca405c807d0756))) (q (q (w 0x16203ac0b900ea 0x85c380821f005e 0x1d4038803708b2 0x1c7a017c71f01be) (w 0x89c01a85d501d6 0x13cc2dd802f0c46 0xbe03a8637004a 0x7c201bc1290401)) (q (w 0x170c1634071824a 0x81c055803500eb 0x94279823b0baa 0x216113803480fb) (w 0x198426f807d0b75 0x13cc042402f805e 0x137c2ea85bb004a 0x17ba017c02f0c46)))) (q (q (q (w 0x188c00280d701da 0x2794012847d09e6 0xbc31b80b70b76 0x1406f84bc800b) (w 0x18dc252802f0c6e 0x4242cd4005805e 0x1f600180f0805f 0x602001c003022d)) (q (w 0x2d4386405180a2 0x4122405180a2 0x5b40c486230392 0x1dc0cd84ad08ce) (w 0x19e41198143070a 0x3441a885d4810b 0xa045c5bb01c6 0xe84238846f04d6))) (q (q (w 0x5dc33c831b0336 0x8cc08582c90be2 0xe04585bb0d0e 0x13a042c0850d0d) (w 0x142c1ce800101c2 0x140288085008a 0x22c2dd86870466 0x133c2ec40018006)) (q (w 0x11608381328007 0x2782027c823025d 0x13f4097827d037a 0x1340c74051836a) (w 0x25a410740858362 0x2360cb820e8117 0x1160b5804503a9 0x23da04ac21f0739)))))) (q (q (q (q (q (w 0x25640bc4097859a 0x7e401540ad893a 0x79c19c402b8406 0xc6c073859e816b) (w 0x78c01383bb116a 0xa8c0e18057003a 0x30442d81208183 0xa8c00480df016a)) (q (w 0x35c05880308183 0x1042cc403181be 0x39c2c685910b26 0x9c088820f0f32) (w 0x36c00d804900ce 0xc406f87750ef2 0x2c0bb80418146 0x35c06082a30672))) (q (q (w 0xd9c0e740c181be 0x7a41bc40c38216 0x63c0a481cf090e 0x135c06181110f32) (w 0x42c02480df036a 0xbac0e888508187 0x19c107801d0092 0x854088879910b6)) (q (w 0x83c06181b509ae 0x30402b80df00ce 0x15e06f80db039e 0x35a061c0df0ee9) (w 0x15c06f802d0082 0x167a016c057002a 0x39c0688597085e 0x3043bc801b0222)))) (q (q (q (w 0x37c0618057004e 0x6841c280a08083 0x15c01680410016 0x504110402d8182) (w 0x9a020c1a5034e 0x2f4059852701c6 0x37c38f802d1026 0x26441d681be80af)) (q (w 0x14c06d40a1925e 0x9c04d801280a7 0x6401680df0dc2 0x37c00d83788027) (w 0x38c16285d8805b 0x5641af82191046 0x7842398027005a 0x83a009c01300ae))) (q (q (w 0xc4009402d80be 0x25c02088f68027 0x8cc01a40318252 0x15e084858c8083) (w 0xc202fc29d02e5 0xa407c40318836 0xcc15081231202 0x18d402386368053)) (q (w 0x8a404040478c76 0x5d41ee408186d6 0xacc0854097829a 0x15dc00b811c8137) (w 0x2bc04b81b30972 0x16cc2d185b706fa 0x4f200bc5b90b76 0x48c00587b501fa))))) (q (q (q (q (w 0x11dc10740978376 0x2ce04d82fc815f 0xc3c207813102cd 0x105410480b2817b) (w 0x3061b683448167 0x1bb432880110b95 0x18ac32587050a3e 0x16840ff85b08023)) (q (w 0x18ec0ff86648187 0x34608f820e8193 0x1ba033c067041d 0x61c0b4406f830e) (w 0x396094820e81bf 0x83a030c061041d 0x1074107406d80da 0x3c60c3874481cf))) (q (q (w 0x83a079c1871499 0x248c10740f791f2 0x4060cf820e81f3 0x83a083c977041d) (w 0x130c107410f8e32 0x4660c3844c822f 0x8c208ec18708c5 0x61c41d411f830e)) (q (w 0x4a60c3834e8243 0x83a096c187071d 0x61c26c413182b6 0x4e6169820e8267) (w 0x83a09dc993041d 0x84c10740a5814a 0x5060a3820e827b 0x83a01bc037041d)))) (q (q (q (w 0x2241074045808a 0xc6018820e8113 0x4420a3c1f7041d 0x3ac09541118036) (w 0x21ec1c6858c8293 0xe41148093037a 0x56601284f30416 0xe840adc1491045)) (q (w 0xbbc0acc1590452 0x1634222846a82c3 0xcfc04981a910f6 0x58401c840b0452) (w 0x82c01284f302b2 0x98c0dc40398026 0xe431d801302b3 0x58645a887a8073))) (q (q (w 0x43a0b2c8490f3d 0xb8433f40b98172 0x6f402b8822821f 0x13cc31d809303be) (w 0x15e0098637004a 0x94279808110f5 0xe602b80390416 0xe202bc0eb0111)) (q (w 0x56c0ef40398026 0x94279863b0072 0x31c01cc01302b2 0x39c022805a8103) (w 0x48c05c80f6808b 0x55402dc06d01ce 0x163424c81ca8127 0x1b405940b98c6e)))))))) (q (q (q (q (q (q (w 0xf6c212839e818f 0xb436682ad052a 0x15040de858b020e 0x1dc06582830a6a) (w 0x171430f80e706fa 0xfd4251402d8076 0x18642c58365037a 0xb4044816301da)) (q (w 0x188c01d86210b8a 0x31c07380390c26 0x8bc1198016805b 0xe84064812f026a) (w 0x1504411837f008e 0x12cc294856d0a6a 0x6dc01280770196 0xe402b805b036a))) (q (q (w 0x5e063802d015e 0x39c03885470281 0x31c01680af002e 0xc200bc13d0026) (w 0x204092402d80da 0x12ac0b28044808f 0x2040b181390076 0x5c073803900da)) (q (w 0x59a022c13d008e 0x11e03680170136 0x39c02380af0125 0x49405e4047808a) (w 0x5e023806d002e 0x5e00b802d0089 0x49c016c2e10c45 0x11600b80390c26)))) (q (q (q (w 0x374032808701e5 0x11202bc017008f 0x1e7a02dc017008e 0x16c003800914c6) (w 0x1b600b808f023e 0xd4a038c07b00f9 0x12402e80778f32 0x1140da806d010f)) (q (w 0x1e4032406d802e 0x2cc03480630e1e 0x4c022801700da 0x226087863480db) (w 0x1e640998283099d 0x36c53080ed0172 0x18cc03885de8127 0x5c436481530c5e))) (q (q (w 0x4cc16f808903ea 0x18c08d8799031e 0x1b402d804900ba 0x16e00b81b509ae) (w 0x1c6228892d1211 0x16c0348093002d 0x7b40e480708137 0x18ec34389ff0d06)) (q (w 0x16c3cf80a30136 0x1b400b81b509ae 0x7240f6405b808a 0x19606e80650146) (w 0x22403280930c75 0x21c022801700da 0x19600b8045036a 0x1de404b80eb0189))))) (q (q (q (q (w 0x19400380090f3e 0x114036838500b6 0x6642c540458026 0xe445980d501d2) (w 0x13cc0b0861280b7 0x16a2032c039004a 0x184c02d85c50082 0x9427980390c4e)) (q (w 0x53c03e405b802e 0x97c03d818f0322 0x278c2ee81b104ba 0x12402e80630b16) (w 0x6d427984d700b6 0x187c30d8613004a 0x162a02dc0170072 0x13cc2078021122a))) (q (q (w 0xe4309805b004a 0xcfa010c045002e 0x27402b875f0932 0x114207801705d2) (w 0x11c04e40578042 0x84022840f002e 0x11e0d883528043 0x208c1d082330185)) (q (w 0x15b40db85290292 0x274047811f0966 0x103c0da802500ae 0x167a02dc017008a) (w 0x8402e805b122a 0x5c01284f300ae 0x15e05e80448043 0x1d7c0a481b1009d)))) (q (q (q (w 0x8402282e900ae 0x8402b404f802e 0x10419f858480af 0x16e01284f30466) (w 0x27fc2cf81b1031d 0x52402d8a5280c7 0x15c024805d00c6 0x1140da84d7009e)) (q (w 0x103c00780170042 0x1c3a007c013008a 0x7c40fe818300d2 0x8602f800e802f) (w 0x1940108029001d 0x3c20c849f00aa 0x19401080170042 0x184a007c013001e))) (q (q (w 0x29200bc039005a 0x3940ec8459149e 0x860078147028a 0x13243154029800a) (w 0x253403b402d801e 0x5ac08040458092 0x1c3a027c7bb0472 0xc6018806700c2)) (q (w 0x11640104037806e 0x1560408021801e 0xe7401a81bd0b09 0x137c10f80270172) (w 0x23b41c681d91492 0x6d427e8081028e 0x163201ac00f00aa 0x18ec31586330152)))))) (q (q (q (q (q (w 0xd40144055801e 0x1d42fb40298102 0x164c2c282610156 0x6bc015804e806b) (w 0x2c50382a50342 0x540078039007e 0x3e4387400b8052 0xae07584df0276)) (q (w 0x176201fc38d00a9 0x6f41ce84050466 0x6d427e8035004e 0x2c0e28735007e) (w 0x194015838d00ca 0xb1c0a68082806b 0x2ac266822f026e 0x19fc13f8135055e))) (q (q (w 0x18dc32986610d0e 0x81c2ea80590cd6 0x13f401c802b006a 0x2340db8529036a) (w 0xa40058065001e 0x36200bc0170017 0xa6076871f1206 0x1542c681dd0a9d)) (q (w 0x5c00786370c56 0x287a01ac00b0f32 0xa01fc0ed023a 0xe178845104c2) (w 0xfe005803f002d 0x6d40228a610005 0xd4005800f025a 0x10c31b4003802e)))) (q (q (q (w 0x2c01f87990006 0x9841c680508007 0x184c311803b0b8a 0x208c060400b8072) (w 0x5e00580030056 0x2c00b80050061 0xb8424c40038006 0x14a005c00308a2)) (q (w 0x1e64021401781da 0x5c28540318c6e 0x1401880ed0eea 0xce2001c0030016) (w 0x115403c804b0142 0x1ee4120400581da 0x13cc38e84e7022a 0x98447e80ab009a))) (q (q (w 0x2e2e985990cbe 0xe82001c0130005 0x1042dc40178686 0x174a018c6350ba6) (w 0x18a01ac599031a 0x166201cc00f1462 0x1b4c176403f8362 0xb6007802d13d2)) (q (w 0x10e001821508d5 0x15b41af88231131 0xc23580250212 0x11406485d8808b) (w 0x15b425985290212 0x10c01281b5036e 0x208c00b80208087 0x1fa00bc0650056))))) (q (q (q (q (w 0x208c1d0812f0466 0x8600b80ff0086 0x3fc0d884050bb1 0x8431d859f002e) (w 0x52400140178086 0x8cc06184988043 0x6d425988230742 0x15b40db85290042)) (q (w 0x672015c017004a 0x322021c00f0772 0x17642b684b30a52 0x8401281b5036e) (w 0x8da00bc02b002e 0x160a010c58d0932 0x134023402b810a 0x116007862b0b1a))) (q (q (w 0x2142c984cd0b09 0x5a023c1b509ae 0xb431540178026 0x544015402d801e) (w 0x84021803100b6 0x6d427984d70072 0x22c014815f004a 0x1940b1840b002a)) (q (w 0x44200ac003002e 0x54007800301d6 0x4c41e84021802e 0x86c089811701a2) (w 0x4bc1d081a9043e 0xc09f80f51046 0xa600b80650042 0x11401a8151008d)))) (q (q (q (w 0x11aa015c02d036a 0x84014802b0036 0x19409f800f002a 0x11200ac003002e) (w 0xda00dc4fd122a 0xa60328015002e 0x29c16483090649 0xb3c08584c101a6)) (q (w 0x11bc28b85250ae6 0xabc026801b13be 0x28cc2c684990e92 0x18ac31685c70c6a) (w 0x208c04e862f0c76 0x3c00280290042 0x103400b806502c6 0x10200dc003002a))) (q (w 0x195c2e5801109ea 0xfc005400f801e 0x5444ef84d08017 0x9c00d800f0016) (w 0x208c0b1809d000a 0x5420680170042 0x4c01480650006 0xc0010007))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16107061360),(1,186),(9,33),(12,10470162465),(17,8855473096556791848992),(18,413),(19,24),(23,131951932342288),(25,15705333875),(29,12215099446),(30,1080963970153963552),(53,102816619585650),(55,7600707155339020124207),(57,119852807692343),(72,102816619053134),(74,12415533088),(76,12765867533777435844687),(79,481935193209544730),(86,1085498913916862578),(90,119860056178803),(94,1085496168493473934),(102,66528171745309),(103,15973441650),(108,824246702538104970),(111,1053936882281431087),(112,1080966725309087856),(119,102816619479154),(120,833263249386504239),(125,94018043199622),(126,98416089710726),(129,95117554827398),(130,99515601338502),(133,204),(134,1085498914386649202),(140,1035930730914537519),(144,75566497644411816678342703),(145,14698537099),(148,1035941176275001391),(149,16174547101),(153,1080943079164600352),(161,16845856882),(165,132506654826610),(171,1126024164073160818),(174,79172890665007),(187,15772475506),(214,4169216388078565064718),(218,432),(219,428),(233,119860660068467),(235,15168397426),(236,8486484171884657164403),(237,102816619257970),(245,1531950),(253,103915862720668),(295,102816686727323),(370,102814740168732),(375,544997681010171936),(378,66528037625912),(415,30789479956497),(425,15975704552955713945614),(450,15705358563),(464,4026990624),(487,72846414748459278496555184),(507,85771571142672),(552,62126165450784),(554,12282118289),(565,16175038609),(594,1532061),(606,12550668435),(660,3514715),(689,16779190479),(722,80273610948632),(753,927821796849270862),(903,100615112966278),(904,102814740168794),(919,128653330300989),(921,102816686727315),(925,127007553347719),(928,13355925639),(954,10738606215),(969,16175161531),(972,131951059410991),(989,1515693),(1017,175925618802717),(1031,13892796555),(1040,16779141351),(1048,16779190507),(1093,13892821137),(1094,113810192154769),(1114,1491001),(1131,842273196279382070),(1134,102814740168824),(1157,15772278971),(1167,129207314784410),(1190,100615113023631),(1247,15772475579),(1260,113260167282749),(1266,131951865233469),(1274,8634098644228005576842),(1285,131956899332303),(1306,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xa002c4890005 0x2ec001400b817e 0x460588002801f 0xa00ac0b70005) (w 0x95c001401784a6 0x8624580028037 0xa014c1430005 0x1c44001402b80d6)) (q (w 0xc60678002805b 0xa01ac0ef0005 0x52c001403791ae 0xfe48580028073) (w 0xa020c4bd0005 0x26fc00140438f26 0x11e08c8002808b 0xa025c7330005))) (q (q (w 0xb94001404f91ba 0x14e252800280a3 0xa02ac0e10005 0x93c00140578242) (w 0x16e086800280b3 0xa02ec0910005 0x7ac001405f83b6 0xe51a800280c3)) (q (w 0x144016809f0bc5 0x18e00a800f0146 0x1fca032c38503ad 0x165a033c5cd00e6) (w 0x42a035c59f05ea 0xc02b406d923e 0xe03080210246 0x1c3a038c06f01b9)))) (q (q (q (w 0x152039c00f002a 0xde027803705de 0x2d202ac09500b1 0x8601080090e82) (w 0x76200dc0df0035 0x3b4037800d1042 0x1403080dd01ae 0x3b4446406f80da)) (q (w 0xfe01f806e80eb 0xe82037c0ed01ad 0x22d403bc33f07ee 0x1be030806f00f3) (w 0x89c19f8451005d 0x1bc075803b0256 0x1c2017c061004e 0x36006804101da))) (q (q (w 0x1dc1a9823302b9 0x14c024894d036a 0xbc01380dd001a 0x3c41e7400d80c2) (w 0x12c1868a0b0f76 0x203c387810b008e 0xc03a803300c2 0xe01f800d005e)) (q (w 0x7c004806d0169 0x6a004c00301ba 0x86c10e87bb03f6 0x7402980070042) (w 0xc017800901ba 0x5a001c01300c2 0x40c07d810504f2 0x54008800f01fa))))) (q (q (q (q (w 0x3b400287750006 0x14407185a4800f 0x4ca004c015001e 0x3645a80110032) (w 0x3200bc79900a9 0x5a002c0051062 0x1402180110032 0x160018061000e)) (q (w 0x1e03b821f00b1 0xe84397877500c5 0x3b400888b50026 0x5400780ed01b2) (w 0xa006c0050006 0x6403c400f80e6 0x5c00c8006802f 0xc030800d0022))) (q (q (w 0x260048036800f 0x22006c1d3001d 0x184006800b03a6 0x2600380030016) (w 0xc3c034873b0179 0x144066804e8017 0x24002800b005a 0x8a001c0070006)) (q (w 0x1fcc2e2400582ee 0x16c05640078076 0x26001802b0062 0x20c4001800500c1) (w 0x1600980030052 0x4c00184510001 0x192005c8b500c2 0x14001800b0072)))) (q (q (q (w 0x276404c872e801b 0x1dc076846b06be 0x14a4003805300ce 0x940db83a109e6) (w 0x22d40068061000a 0x55a002c0130016 0xd410b801513ea 0xa4030805f00ae)) (q (w 0x1aa003c0030056 0x45410f81ad009a 0x4a401a821708aa 0x17401580610002) (w 0x1400380450006 0x1600480048003 0x600280130001 0x2792002c0290ac5))) (q (w 0xf409984511116 0xba402e88b5000a 0x4c00080610006 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h62 h75 h79 h95 h96 h97 h107 h108 h111 h112 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539076 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1325 82),Z2782,Z4020⟩,⟨(R u1 Z424 1),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u127 Z3161 127),Z4159⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2010 u111 111),Z3632,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1113 82),Z2512,Z3886,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1395 32),Z2859,Z4045⟩,⟨(R Z591 u44 44),Z1791,Z3317,(R Z591 u44 44)⟩,⟨Z950,Z2083,Z3738,Z950⟩,⟨(R Z1177 u95 95),(R (R Z2616 u55 55) u59 59),(R Z3918 u76 76),(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),Z2920,Z4087⟩,⟨Z663,Z1898,Z3496,Z663⟩,⟨(R u82 Z1007 82),(R Z2299 u61 61),Z3803,(R u82 Z1007 82)⟩,⟨Z1215,Z2654,Z3942,Z1215⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1503 32),(R Z2961 u123 123),Z4129⟩,⟨Z788,(R u98 Z1944 98),Z3575,Z788⟩,⟨Z1064,(R u62 Z2335 62),Z3860,Z1064⟩,⟨Z1273,(R (R Z2726 u55 55) u61 61),Z3991,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1337,(R Z2805 u126 126),Z4028⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R u127 Z3165 127),(R Z4165 u124 124)⟩,⟨(R u82 Z907 82),Z2018,Z3641,(R u82 Z907 82)⟩,⟨Z1130,(R Z2539 u97 97),Z3900,Z1130⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R u32 Z1401 32),(R (R Z2880 u55 55) u64 64),Z4051⟩,⟨Z626,(R u34 Z1802 34),Z3327,Z626⟩,⟨Z961,(R u107 Z2103 107),Z3763,Z961⟩,⟨Z1182,Z2632,(R Z3923 u76 76),Z1182⟩⟩,⟨⟨Z300,Z1490,(R (R Z2933 u59 59) u61 61),(R Z4099 u124 124)⟩,⟨Z716,Z1905,Z3524,Z716⟩,⟨Z1023,Z2311,Z3828,Z1023⟩,⟨Z1235,Z2665,Z3947,Z1235⟩⟩,⟨⟨(R u79 Z344 79),(R u62 (R u32 Z1513 32) 62),(R u62 Z2966 62),Z4144⟩,⟨(R u79 Z805 79),Z1958,Z3591,(R u79 Z805 79)⟩,⟨Z1072,(R u112 Z2359 112),Z3866,Z1072⟩,⟨Z1282,Z2748,Z4004,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),(R u127 Z2841 127),(R Z4032 u124 124)⟩,⟨Z460,(R u98 Z1740 98),(R u62 Z3197 62),Z460⟩,⟨(R u82 Z914 82),(R u112 Z2046 112),Z3682,(R u82 Z914 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),Z3906,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1412 32),Z2898,Z4058⟩,⟨(R u79 Z647 79),Z1880,Z3337,(R u79 Z647 79)⟩,⟨Z966,(R u34 Z2122 34),Z3784,Z966⟩,⟨(R u32 Z1190 32),(R Z2641 u123 123),(R Z3930 u76 76),(R u32 Z1190 32)⟩⟩,⟨⟨Z319,(R Z1494 u95 95),Z2944,Z4109⟩,⟨Z723,(R u34 Z1916 34),Z3539,Z723⟩,⟨Z1038,Z2322,Z3833,Z1038⟩,⟨Z1247,(R (R Z2697 u100 100) u124 124),Z3955,Z1247⟩⟩,⟨⟨Z362,Z1534,(R u62 Z2978 62),Z4148⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u55 55),Z3613,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1081 18),(R u112 (R u108 Z2472 108) 112),Z3875,(R u18 Z1081 18)⟩,⟨(R u18 Z1290 18),Z2752,Z4009,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1391 u75 75) u123 123),(R u127 Z2849 127),Z4040⟩,⟨Z515,Z1765,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z515⟩,⟨Z935,(R u112 Z2057 112),Z3697,Z935⟩,⟨Z1167,(R u98 (R u82 Z2587 82) 98),Z3913,Z1167⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z2909 u128 128),Z4062⟩,⟨(R u79 Z657 79),Z1887,Z3488,(R u79 Z657 79)⟩,⟨(R u18 Z985 18),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3791,(R u18 Z985 18)⟩,⟨(R u32 Z1197 32),(R Z2646 u123 123),(R Z3935 u76 76),(R u32 Z1197 32)⟩⟩,⟨⟨Z333,(R Z1499 u95 95),Z2957,Z4125⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1936 98),Z3553,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1051,(R Z2326 u111 111),Z3849,Z1051⟩,⟨Z1262,Z2719,(R Z3959 u124 124),Z1262⟩⟩,⟨⟨Z405,(R (R Z1552 u96 96) u126 126),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4154⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2005 u111 111),Z3617,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1100,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3882,Z1100⟩,⟨(R u82 Z1316 82),(R u62 Z2761 62),(R Z4013 u124 124),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z1329 82),Z2795,Z4022⟩,⟨(R u1 Z426 1),(R (R u32 Z1632 32) u64 64),(R u127 Z3162 127),(R Z4160 u124 124)⟩,⟨(R u82 Z902 82),Z2011,Z3633,(R u82 Z902 82)⟩,⟨(R u82 Z1115 82),Z2525,(R Z3895 u76 76),(R u82 Z1115 82)⟩⟩,⟨⟨Z146,Z1398,Z2871,Z4046⟩,⟨Z618,(R u107 Z1792 107),Z3318,Z618⟩,⟨Z951,(R Z2086 u43 43),Z3739,Z951⟩,⟨(R Z1179 u95 95),(R (R Z2619 u55 55) u59 59),(R Z3920 u76 76),(R Z1179 u95 95)⟩⟩,⟨⟨Z261,(R (R Z1471 u31 31) u61 61),Z2921,Z4091⟩,⟨Z664,(R Z1900 u97 97),Z3500,Z664⟩,⟨(R u82 Z1008 82),(R Z2300 u61 61),Z3806,(R u82 Z1008 82)⟩,⟨Z1218,Z2655,Z3943,Z1218⟩⟩,⟨⟨(R u79 Z341 79),(R u62 (R u32 Z1504 32) 62),(R Z2962 u123 123),Z4130⟩,⟨(R u32 Z789 32),(R u98 Z1948 98),Z3577,(R u32 Z789 32)⟩,⟨Z1065,(R u62 Z2337 62),Z3861,Z1065⟩,⟨Z1274,Z2739,Z3994,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1341,(R u127 Z2834 127),Z4029⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R u127 Z3166 127),(R u65 Z452 65)⟩,⟨(R u82 Z909 82),Z2021,Z3642,(R u82 Z909 82)⟩,⟨Z1132,(R u34 (R u18 Z2551 18) 34),Z3901,Z1132⟩⟩,⟨⟨Z194,Z1403,(R (R Z2881 u55 55) u64 64),Z4053⟩,⟨Z628,(R u34 Z1811 34),Z3328,Z628⟩,⟨Z962,(R u107 Z2106 107),Z3765,Z962⟩,⟨(R u32 Z1184 32),Z2633,(R Z3924 u76 76),(R u32 Z1184 32)⟩⟩,⟨⟨Z307,Z1491,(R (R Z2934 u59 59) u61 61),Z4104⟩,⟨Z720,(R u34 Z1906 34),Z3528,Z720⟩,⟨Z1027,Z2319,Z3829,Z1027⟩,⟨Z1236,Z2671,Z3949,Z1236⟩⟩,⟨⟨Z345,(R u62 (R u32 Z1515 32) 62),Z2969,Z4145⟩,⟨(R u112 (R u79 Z807 79) 112),(R Z1979 u55 55),Z3594,(R u112 (R u79 Z807 79) 112)⟩,⟨Z1074,(R u112 Z2370 112),Z3868,Z1074⟩,⟨Z1285,Z2749,Z4006,Z1285⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),(R u127 Z2843 127),Z4034⟩,⟨Z472,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z472⟩,⟨(R u82 (R Z916 u66 66) 82),Z2047,Z3684,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),Z3908,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1413 32),Z2904,Z4059⟩,⟨(R u79 Z648 79),Z1881,Z3339,(R u79 Z648 79)⟩,⟨Z967,(R u34 Z2125 34),Z3786,Z967⟩,⟨(R u32 Z1191 32),(R Z2642 u123 123),(R Z3932 u76 76),(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1495 u95 95),Z2948,Z4110⟩,⟨(R u79 Z752 79),(R u34 Z1917 34),Z3540,(R u79 Z752 79)⟩,⟨Z1039,(R Z2323 u111 111),Z3835,Z1039⟩,⟨Z1248,(R (R Z2699 u100 100) u124 124),Z3956,Z1248⟩⟩,⟨⟨Z387,(R (R Z1548 u96 96) u126 126),Z2989,(R Z4149 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1987,Z3614,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1083 18),(R u112 (R u108 Z2474 108) 112),Z3879,(R u18 Z1083 18)⟩,⟨(R u18 Z1293 18),Z2753,Z4010,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1392 u75 75) u95 95) u123 123),(R u127 Z2850 127),Z4042⟩,⟨Z520,(R Z1770 u43 43),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z520⟩,⟨Z936,(R Z2060 u100 100),Z3706,Z936⟩,⟨Z1168,Z2594,Z3914,Z1168⟩⟩,⟨⟨(R u65 Z233 65),Z1447,(R Z2910 u128 128),(R Z4063 u124 124)⟩,⟨(R u79 Z658 79),Z1892,Z3489,(R u79 Z658 79)⟩,⟨(R u82 Z997 82),Z2276,Z3799,(R u82 Z997 82)⟩,⟨(R u32 Z1200 32),Z2647,(R Z3936 u76 76),(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z334 79),Z1500,Z2958,Z4126⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u98 Z1937 98),Z3559,(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111)⟩,⟨Z1052,Z2327,Z3854,Z1052⟩,⟨Z1265,(R (R Z2721 u55 55) u61 61),Z3982,Z1265⟩⟩,⟨⟨Z406,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z3093 u59 59) u64 64),Z4155⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2006 u111 111),Z3618,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1103 82),Z2488,Z3883,(R u82 Z1103 82)⟩,⟨(R u82 Z1319 82),(R u62 Z2762 62),(R Z4014 u124 124),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1331 82),(R Z2801 u126 126),Z4024⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1663 1) 34),(R u127 Z3163 127),Z4162⟩,⟨(R u82 Z903 82),Z2014,Z3635,(R u82 Z903 82)⟩,⟨(R u82 Z1120 82),(R Z2537 u97 97),Z3896,(R u82 Z1120 82)⟩⟩,⟨⟨Z158,(R u32 Z1399 32),Z2872,Z4047⟩,⟨Z624,(R (R Z1795 u97 97) u100 100),Z3324,Z624⟩,⟨Z952,(R Z2088 u43 43),Z3741,Z952⟩,⟨(R Z1180 u95 95),(R (R Z2620 u55 55) u59 59),(R Z3921 u76 76),(R Z1180 u95 95)⟩⟩,⟨⟨Z282,(R (R Z1473 u31 31) u61 61),Z2922,Z4093⟩,⟨Z669,(R Z1901 u97 97),Z3517,Z669⟩,⟨(R u82 Z1009 82),(R Z2302 u61 61),Z3826,(R u82 Z1009 82)⟩,⟨(R Z1229 u96 96),Z2656,Z3944,(R Z1229 u96 96)⟩⟩,⟨⟨Z342,(R u62 Z1507 62),(R Z2964 u123 123),(R Z4131 u124 124)⟩,⟨(R u32 Z791 32),(R u98 Z1949 98),Z3579,(R u32 Z791 32)⟩,⟨Z1069,(R u62 Z2339 62),Z3862,Z1069⟩,⟨Z1277,Z2746,Z3997,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u59 59),(R u127 Z2837 127),Z4030⟩,⟨(R Z455 u75 75),(R u34 Z1719 34),(R Z3175 u126 126),(R Z455 u75 75)⟩,⟨(R u82 Z910 82),(R u112 Z2039 112),Z3644,(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),Z3902,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1404,(R (R Z2883 u55 55) u64 64),Z4055⟩,⟨(R u79 Z645 79),Z1852,Z3333,(R u79 Z645 79)⟩,⟨Z963,Z2109,Z3773,Z963⟩,⟨(R u32 Z1187 32),Z2636,(R Z3926 u76 76),(R u32 Z1187 32)⟩⟩,⟨⟨Z310,Z1492,(R (R Z2935 u59 59) u61 61),Z4107⟩,⟨Z721,(R u34 Z1910 34),Z3536,Z721⟩,⟨Z1032,Z2320,Z3830,Z1032⟩,⟨Z1239,Z2673,Z3951,Z1239⟩⟩,⟨⟨(R u79 Z346 79),(R u62 (R u32 Z1516 32) 62),(R u62 Z2971 62),Z4146⟩,⟨(R u112 (R u79 Z812 79) 112),(R Z1981 u55 55),Z3595,(R u112 (R u79 Z812 79) 112)⟩,⟨Z1076,(R (R Z2380 u106 106) u126 126),Z3873,Z1076⟩,⟨Z1286,Z2750,Z4007,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1389 u95 95) u123 123),(R u127 Z2846 127),Z4036⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z1746,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨Z917,(R u112 Z2051 112),Z3686,Z917⟩,⟨Z1158,(R u98 (R u82 Z2583 82) 98),Z3911,Z1158⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z2906 u128 128),Z4060⟩,⟨Z654,Z1882,Z3341,Z654⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3787,(R u18 Z981 18)⟩,⟨Z1192,(R Z2644 u123 123),(R Z3933 u76 76),Z1192⟩⟩,⟨⟨Z329,(R Z1496 u95 95),Z2955,Z4111⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u34 Z1922 34),Z3542,(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨Z1043,(R Z2324 u111 111),Z3837,Z1043⟩,⟨Z1259,Z2700,Z3957,Z1259⟩⟩,⟨⟨Z401,(R (R Z1549 u96 96) u126 126),(R (R Z3015 u106 106) u124 124),(R Z4150 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,Z3615,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1089 18),(R u112 Z2476 112),Z3880,(R u18 Z1089 18)⟩,⟨(R u18 Z1299 18),(R u62 Z2755 62),Z4011,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1393 u75 75) u95 95) u123 123),(R u127 Z2852 127),Z4043⟩,⟨(R Z588 u44 44),(R u107 Z1789 107),(R u127 Z3254 127),(R Z588 u44 44)⟩,⟨Z938,Z2064,Z3733,Z938⟩,⟨Z1171,Z2598,Z3915,Z1171⟩⟩,⟨⟨(R u65 Z237 65),Z1452,(R Z2911 u128 128),Z4079⟩,⟨(R u79 Z659 79),Z1893,Z3493,(R u79 Z659 79)⟩,⟨(R u82 Z998 82),Z2281,Z3800,(R u82 Z998 82)⟩,⟨(R u32 Z1202 32),Z2652,(R Z3937 u76 76),(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1501 32),(R Z2959 u123 123),Z4127⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u98 Z1942 98),Z3572,(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,⟨Z1053,(R Z2328 u111 111),Z3858,Z1053⟩,⟨Z1267,(R (R Z2722 u55 55) u61 61),Z3984,Z1267⟩⟩,⟨⟨(R u1 Z420 1),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R (R Z3094 u44 44) u59 59) u64 64),(R Z4156 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2008 u111 111),Z3619,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1107 82),Z2499,Z3884,(R u82 Z1107 82)⟩,⟨(R u82 Z1322 82),(R u62 Z2767 62),Z4017,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R Z2804 u126 126),Z4027⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R u127 Z3164 127),(R Z4163 u124 124)⟩,⟨(R u82 Z906 82),Z2017,Z3639,(R u82 Z906 82)⟩,⟨Z1129,(R Z2538 u97 97),Z3899,Z1129⟩⟩,⟨⟨Z159,(R u32 Z1400 32),Z2878,(R Z4048 u124 124)⟩,⟨Z625,(R u34 Z1800 34),Z3325,Z625⟩,⟨Z960,(R u107 Z2102 107),Z3756,Z960⟩,⟨(R Z1181 u95 95),Z2630,(R Z3922 u76 76),(R Z1181 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),Z1478,Z2932,Z4095⟩,⟨Z678,(R Z1903 u97 97),Z3521,Z678⟩,⟨(R u82 Z1011 82),Z2309,Z3827,(R u82 Z1011 82)⟩,⟨(R Z1234 u96 96),Z2664,Z3945,(R Z1234 u96 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u62 Z1510 62),Z2965,Z4142⟩,⟨(R u32 Z794 32),Z1955,Z3589,(R u32 Z794 32)⟩,⟨Z1070,(R u112 Z2357 112),Z3864,Z1070⟩,⟨Z1280,Z2747,Z3998,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u31 31) u59 59),(R u127 Z2840 127),Z4031⟩,⟨Z459,(R u34 (R Z1729 u2 2) 34),(R u62 Z3194 62),Z459⟩,⟨(R u82 Z912 82),(R u112 Z2045 112),Z3680,(R u82 Z912 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),Z3904,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1407 32),(R (R Z2884 u55 55) u64 64),Z4057⟩,⟨(R u79 Z646 79),Z1866,Z3335,(R u79 Z646 79)⟩,⟨Z964,(R (R Z2115 u97 97) u106 106),Z3774,Z964⟩,⟨Z1189,Z2639,(R Z3928 u76 76),Z1189⟩⟩,⟨⟨Z316,Z1493,(R (R Z2938 u59 59) u61 61),Z4108⟩,⟨Z722,(R u34 Z1911 34),Z3538,Z722⟩,⟨Z1037,Z2321,Z3832,Z1037⟩,⟨Z1242,Z2680,Z3954,Z1242⟩⟩,⟨⟨Z349,Z1532,(R u62 Z2977 62),Z4147⟩,⟨(R u112 Z818 112),(R Z1982 u55 55),Z3596,(R u112 Z818 112)⟩,⟨(R u18 Z1077 18),(R u63 Z2396 63),Z3874,(R u18 Z1077 18)⟩,⟨Z1288,Z2751,Z4008,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1390 u75 75) u95 95) u123 123),(R u127 Z2847 127),Z4038⟩,⟨(R (R (R Z511 u66 66) u76 76) u106 106),Z1753,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R (R Z511 u66 66) u76 76) u106 106)⟩,⟨Z924,(R u112 Z2052 112),Z3688,Z924⟩,⟨Z1161,(R u98 (R u82 Z2586 82) 98),Z3912,Z1161⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z2907 u128 128),Z4061⟩,⟨(R u79 Z656 79),Z1886,Z3434,(R u79 Z656 79)⟩,⟨(R u18 Z983 18),(R u108 (R u107 Z2198 107) 108),Z3789,(R u18 Z983 18)⟩,⟨(R u32 Z1196 32),(R Z2645 u123 123),(R Z3934 u76 76),(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1497 u95 95),Z2956,(R Z4112 u124 124)⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u98 Z1932 98),Z3543,(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111)⟩,⟨Z1044,(R Z2325 u111 111),Z3848,Z1044⟩,⟨Z1260,Z2710,Z3958,Z1260⟩⟩,⟨⟨Z403,(R (R Z1550 u96 96) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126),Z4153⟩,⟨(R u18 (R u1 Z840 1) 18),Z2003,Z3616,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1094 18),(R u112 (R u108 Z2479 108) 112),Z3881,(R u18 Z1094 18)⟩,⟨(R u18 Z1303 18),Z2757,Z4012,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1394,Z2855,Z4044⟩,⟨(R Z590 u44 44),(R u107 Z1790 107),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R Z590 u44 44)⟩,⟨Z948,Z2070,Z3735,Z948⟩,⟨(R Z1176 u95 95),(R (R Z2615 u55 55) u59 59),(R Z3916 u124 124),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u31 31) u61 61),Z2912,Z4083⟩,⟨(R u79 Z660 79),Z1894,Z3495,(R u79 Z660 79)⟩,⟨(R u82 Z1000 82),(R Z2297 u61 61),Z3801,(R u82 Z1000 82)⟩,⟨Z1212,Z2653,(R (R Z3938 u76 76) u124 124),Z1212⟩⟩,⟨⟨Z336,(R u32 Z1502 32),(R Z2960 u123 123),Z4128⟩,⟨Z777,(R u98 Z1943 98),Z3574,Z777⟩,⟨Z1063,Z2329,Z3859,Z1063⟩,⟨Z1268,(R (R Z2724 u55 55) u61 61),Z3986,Z1268⟩⟩,⟨⟨(R u1 Z423 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4158⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2009 u111 111),Z3620,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1109 82),Z2511,Z3885,(R u82 Z1109 82)⟩,⟨(R u82 Z1323 82),(R u62 Z2768 62),Z4018,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
