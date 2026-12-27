import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2568572 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1360112928808026126) (lf 1744981) (lf 3424537)) (node (lf 3154255887) (lf 1089973376486105234) (lf 990912328639266970) (lf 3359063)) (node (lf 1253401) (lf 172627285327898) (lf 1908841) (lf 126453501706256)) (node (lf 30239724216359) (lf 129207314784459) (lf 63228563054643) (lf 133055537627226))) (node (node (lf 11208302727) (lf 35737416622097) (lf 14832803989) (lf 3211559)) (node (lf 114909770817679) (lf 1499191) (lf 123709890863261) (lf 3162467)) (node (lf 50031738724379) (lf 105565197271196) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 126456052375686) (lf 14832771277) (lf 1675405039931916340) (lf 136355146301546))) (node (node (lf 109960827576454) (lf 132504104607917) (lf 6510288921) (lf 3424567)) (node (lf 5570256915) (lf 1515577) (lf 123710025113761) (lf 3375473)) (node (lf 837755303000948874) (lf 1630279) (lf 132507057873069) (lf 1425454)) (node (lf 129204361732267) (lf 6510223433) (lf 136904835801273) (lf 129204361732267))) (node (node (lf 13624369291) (lf 63225878437907) (lf 51133398278219) (lf 3506497)) (node (lf 954862087519248530) (lf 106115288719541) (lf 57731273252903) (lf 3416479)) (node (lf 123705863938201) (lf 14564270279) (lf 13577380161132188991568) (lf 131953878499386)) (node (lf 11879686315) (lf 1080987069898653896) (lf 3195139) (lf 11879686315)))) (node (node (node (lf 9799024774) (lf 792729753094504590) (lf 6241853525) (lf 3359007)) (node (lf 122887) (lf 3825639445) (lf 53332555817037) (lf 3490135)) (node (lf 119307817394327) (lf 12550758555) (lf 132506789404873) (lf 1179664)) (node (lf 56628003266567) (lf 119860459298954) (lf 1666395090623021106) (lf 128657893703776))) (node (node (lf 13355835527) (lf 62126769446957) (lf 5973270551) (lf 3359023)) (node (lf 114910844559497) (lf 1396146674501828646) (lf 15101321435) (lf 3424615)) (node (lf 6107127819) (lf 175930450911280) (lf 1071986469458690250) (lf 123155772080156)) (node (lf 3825606697) (lf 15906480269) (lf 134706416484532) (lf 136355683172466))) (node (node (lf 1812062219) (lf 1080969475564880044) (lf 66526963769417) (lf 3211577)) (node (lf 14161207443) (lf 35737953558553) (lf 1013431976714764448) (lf 3391859)) (node (lf 1279072873654468620) (lf 581639) (lf 131957302050988) (lf 123157516910646)) (node (lf 102816082649227) (lf 6510223377) (lf 136904768684216) (lf 102816082649227))) (node (node (lf 24740957921293) (lf 102816619602099) (lf 1558296054712647706) (lf 3227973)) (node (lf 3691192343) (lf 136902151184567) (lf 1612345298024710182) (lf 3441023)) (node (lf 106113677861009) (lf 14027399305) (lf 132507192074449) (lf 119859653066816)) (node (lf 1450157) (lf 6107603027) (lf 3326211) (lf 1450157)))) (node (node (node (lf 1543626759) (lf 1071952929991475342) (lf 7852433429) (lf 3490079)) (node (lf 79174434898054) (lf 1482931) (lf 53332555702301) (lf 3490139)) (node (lf 7969822186296669536392) (lf 12953542829) (lf 136355080093896) (lf 105563317338136)) (node (lf 10847144912192706764806) (lf 6241755211) (lf 134156727894226) (lf 1835104))) (node (node (lf 7305658333200028598407) (lf 91882494582086001678942224) (lf 188022394503190) (lf 3506479)) (node (lf 7674638256168252850316) (lf 101717107957927) (lf 12987084341976316444752) (lf 3342697)) (node (lf 85232590957988797898440714) (lf 12953460897) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 32438747488267) (lf 5033746447) (lf 66528305946681) (lf 32438747488267))) (node (node (lf 5033385995) (lf 1466419) (lf 136904298930377) (lf 3440955)) (node (lf 15944596496403) (lf 35737953542169) (lf 1859683) (lf 3309941)) (node (lf 1812127759) (lf 5436416071) (lf 16175194343) (lf 133053121708086)) (node (lf 837765199746654346) (lf 62128917192721) (lf 8658034801) (lf 837765199746654346))) (node (node (lf 112711552835723) (lf 133602810945683) (lf 122610379350171) (lf 3342667)) (node (lf 188423) (lf 136901614280857) (lf 128108608413863) (lf 83572547584016)) (node (lf 864779649611399312) (lf 8560262142083443769480) (lf 132506789224625) (lf 131954281152576)) (node (lf 1941677) (lf 7718199315) (lf 3514795) (lf 1941677)))) (node (node (node (lf 4765048839) (lf 62125695688749) (lf 14295916693) (lf 3227941)) (node (lf 1187857) (lf 16443187381) (lf 123709890977949) (lf 3375457)) (node (lf 1946378259) (lf 12953493661) (lf 58830516477995) (lf 128653061865496)) (node (lf 127005875298439) (lf 7315628109) (lf 133605831098546) (lf 136354877866086))) (node (node (lf 9740205152083657170950) (lf 106114751783057) (lf 8120901717) (lf 3309875)) (node (lf 1812111379) (lf 101167352135846) (lf 123710025212121) (lf 3539307)) (node (lf 120407060603019) (lf 1679561) (lf 62129722712109) (lf 105564793733166)) (node (lf 10994736874783114616842) (lf 183623408467982) (lf 13872528070709319761976) (lf 10994736874783114616842))) (node (node (lf 10403045515) (lf 63225878454323) (lf 1117015867454554312) (lf 3350935)) (node (lf 99516339658901) (lf 66524816023577) (lf 15705358563) (lf 3449251)) (node (lf 19193315342) (lf 5973352521) (lf 16040911023) (lf 119859250413626)) (node (lf 3288703019) (lf 132506252353737) (lf 8657969217) (lf 3288703019))) (node (node (lf 1171471) (lf 133603213598867) (lf 999920078253867210) (lf 3457359)) (node (lf 83573018345606) (lf 1116998273120764056) (lf 1071984270166999206) (lf 102264245534736)) (node (lf 160532187676712) (lf 7181393995) (lf 1085498367650955440) (lf 123159932829786)) (node (lf 26941189316623) (lf 133605361344659) (lf 3211529) (lf 26941189316623))))) (node (node (node (node (lf 1138823) (lf 97318524510375) (lf 5973385299) (lf 3490073)) (node (lf 3154239499) (lf 1482805) (lf 999919527894007962) (lf 3408215)) (node (lf 10330573011789929414664) (lf 1414162721943142426) (lf 66528037642343) (lf 128652524994576)) (node (lf 56628540153895) (lf 120410282221707) (lf 1666395641519816786) (lf 136354072559706))) (node (node (lf 13355786375) (lf 62126769446959) (lf 16443416725) (lf 3309863)) (node (lf 97316510998665) (lf 31339772796967) (lf 1008927827197329564) (lf 3309923)) (node (lf 3959644179) (lf 1581121) (lf 130307900137643) (lf 102265050841116)) (node (lf 3288670247) (lf 15906513101) (lf 136905641320661) (lf 1917034))) (node (node (lf 109961364447366) (lf 132503030833297) (lf 8120901705) (lf 3473719)) (node (lf 12013707411) (lf 35737953558581) (lf 123709890961617) (lf 3457393)) (node (lf 981886983751221386) (lf 598087) (lf 130307900154029) (lf 102266795671606)) (node (lf 102815948431499) (lf 7583965257) (lf 136905574121688) (lf 102815948431499))) (node (node (lf 13624500363) (lf 11289668611578937106450) (lf 51133398278171) (lf 3522881)) (node (lf 1237015) (lf 101717107974297) (lf 1612345848116297798) (lf 3359103)) (node (lf 106113677893777) (lf 15638012103) (lf 13577312604388730732592) (lf 133053390143546)) (node (lf 1417387) (lf 1008921229187940496) (lf 3227907) (lf 1417387)))) (node (node (node (lf 1105927) (lf 1071953480082866342) (lf 7852466261) (lf 3408159)) (node (lf 385039) (lf 7852204085) (lf 53332555816989) (lf 3539287)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 136904835915977) (lf 85772107743256)) (node (lf 56628540137479) (lf 128656552321162) (lf 134706483716275) (lf 131956428636256))) (node (node (lf 11208417415) (lf 35737416572945) (lf 5570617367) (lf 3408175)) (node (lf 6493974569610265067656) (lf 1396146674501828630) (lf 15034212570) (lf 3457383)) (node (lf 6107389979) (lf 1441222253865271344) (lf 1071986469458690218) (lf 126454307012636)) (node (lf 1400875) (lf 8707854109071898132620) (lf 136355885252788) (lf 1982578))) (node (node (lf 2885804043) (lf 1080961229026328720) (lf 136904298930389) (lf 3309881)) (node (lf 12013756563) (lf 66524816023607) (lf 1013431976714698912) (lf 3424627)) (node (lf 10537361557) (lf 6912794631) (lf 130307833036972) (lf 126456051843126)) (node (lf 129205167055019) (lf 7583965201) (lf 3129472) (lf 129205167055019))) (node (node (lf 42333143965709) (lf 100617462112403) (lf 1558296054712582170) (lf 3293509)) (node (lf 3691175955) (lf 136901614297241) (lf 128108608643271) (lf 3473791)) (node (lf 123705863905425) (lf 15638143177) (lf 132507057856721) (lf 123158187999296)) (node (lf 11879686285) (lf 7718215763) (lf 3350935) (lf 11879686285)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 14564368595) (lf 3522847)) (node (lf 95667176464522) (lf 12148170901) (lf 12839352759550854397980) (lf 3539291)) (node (lf 7969822190145161576584) (lf 12953542813) (lf 136355549880520) (lf 119856968712216)) (node (lf 100617059360903) (lf 7315497035) (lf 134156727894194) (lf 128658296356966))) (node (node (lf 13745036271623) (lf 106114751783085) (lf 188021991850006) (lf 3522863)) (node (lf 7674638256168252850312) (lf 101717107957911) (lf 1585337444088905816) (lf 3391851)) (node (lf 102814874558611) (lf 106115288670369) (lf 1071985919098699946) (lf 136349911810076)) (node (lf 58827831894059) (lf 183623811153990) (lf 66527500640313) (lf 58827831894059))) (node (node (lf 5033517067) (lf 32439284441139) (lf 123709622395033) (lf 3473723)) (node (lf 29139004497941) (lf 66524816023605) (lf 63229100089443) (lf 3252619)) (node (lf 157231907782670) (lf 5973286983) (lf 16175194287) (lf 136351656640566)) (node (lf 1053937981860438154) (lf 132506252353741) (lf 8658034785) (lf 1053937981860438154))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 121510733439179) (lf 3359055)) (node (lf 450583) (lf 136902151184537) (lf 131407143526567) (lf 85771570872336)) (node (lf 1008894837687255184) (lf 1663051) (lf 1085498367919587536) (lf 133053792796736)) (node (lf 1433647) (lf 12470512453668838203410) (lf 3547567) (lf 1433647)))) (node (node (node (lf 79187223900077411688054791) (lf 35737416622121) (lf 14832836821) (lf 3260709)) (node (lf 10035389090457605750796) (lf 1482901) (lf 121510733455517) (lf 3490145)) (node (lf 1946378251) (lf 12953428125) (lf 1630362445917470794) (lf 131951596797976)) (node (lf 100067236438150) (lf 14027432139) (lf 2007157) (lf 1884262))) (node (node (lf 84122371432583) (lf 132504104607919) (lf 5973385241) (lf 3326259)) (node (lf 1812127763) (lf 101167352135830) (lf 123710025212113) (lf 3178861)) (node (lf 120409073885339) (lf 1745097) (lf 1639370194860736556) (lf 123156980039726)) (node (lf 10994736881380184383498) (lf 1712209) (lf 136905641238745) (lf 10994736881380184383498))) (node (node (lf 11476787339) (lf 32439284424723) (lf 1008925627771322520) (lf 3375425)) (node (lf 117108525703317) (lf 94300641436780481776877608) (lf 16242229475) (lf 3539321)) (node (lf 157231907782670) (lf 7047094345) (lf 1080995317913796782) (lf 123157785346106)) (node (lf 3020251149) (lf 123709085524113) (lf 8657838145) (lf 3020251149))) (node (node (lf 1140973579) (lf 837769598330101906) (lf 8191345281055680184474) (lf 3490127)) (node (lf 100065759912082) (lf 1531963) (lf 1044962122311188646) (lf 105562780467216)) (node (lf 1482925) (lf 6107521035) (lf 1085497268139327664) (lf 126458467762266)) (node (lf 1360113478899417126) (lf 119860996235410) (lf 3293449) (lf 1360113478899417126))))) (node (node (node (node (lf 1204359) (lf 97318524477583) (lf 6241820755) (lf 3244315)) (node (lf 122891) (lf 3825639475) (lf 1810525) (lf 3424599)) (node (lf 10330573028832560988180) (lf 12550824107) (lf 13282196226605859799080) (lf 131951059927056)) (node (lf 30239724199943) (lf 129206375243915) (lf 1666395641519816754) (lf 1785946))) (node (node (lf 10134610055) (lf 62125695688721) (lf 9003002018649834406036) (lf 3244331)) (node (lf 114908697043081) (lf 31339772796951) (lf 1008927827197264028) (lf 3342691)) (node (lf 6107127827) (lf 1441222253865271344) (lf 131407411962027) (lf 105563585773596)) (node (lf 3825541159) (lf 14027432077) (lf 136905641320629) (lf 136355548954736))) (node (node (lf 109961364504713) (lf 132504104607889) (lf 8120901657) (lf 3506487)) (node (lf 10403111059) (lf 31339772813337) (lf 123709622460577) (lf 3482023)) (node (lf 1286173) (lf 6912811079) (lf 132507057627309) (lf 105565330604086)) (node (lf 129205167038635) (lf 5436416017) (lf 136905574121656) (lf 129205167038635))) (node (node (lf 7453250302387237781643) (lf 11289920813158069854226) (lf 51133398212635) (lf 3547567)) (node (lf 3691192343) (lf 136901614297269) (lf 1612345848116297766) (lf 3383707)) (node (lf 123705863938193) (lf 14564335817) (lf 13577380161132188794928) (lf 136351925076026)) (node (lf 11611234445) (lf 1080978823225868432) (lf 3260675) (lf 11611234445)))) (node (node (node (lf 2617319431) (lf 1071953480082866318) (lf 7852499029) (lf 3440927)) (node (lf 96216999387275) (lf 7852171285) (lf 51133398229021) (lf 3391835)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 136905372803273) (lf 100065759117336)) (node (lf 10846928735012546469894) (lf 1679437) (lf 134706483585203) (lf 133055940280416))) (node (node (lf 13355901063) (lf 62126769446953) (lf 188022394601542) (lf 3440943)) (node (lf 7674566190327676371080) (lf 1396146674501730326) (lf 1843297) (lf 3506535)) (node (lf 50031738707987) (lf 12953526449) (lf 8781713157805590528170) (lf 128653330300956)) (node (lf 32438747504683) (lf 5436432455) (lf 2039929) (lf 2031736))) (node (node (lf 5033287691) (lf 1080969475564880016) (lf 123709622493337) (lf 3359035)) (node (lf 14161240211) (lf 31339772715033) (lf 1013431976446263456) (lf 3178869)) (node (lf 14832378013) (lf 15436677319) (lf 131957301805228) (lf 128655075131446)) (node (lf 129204361715851) (lf 62128917192781) (lf 1958111) (lf 129204361715851))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 1558295504352788506) (lf 3342661)) (node (lf 188435) (lf 106115288703129) (lf 128108608643239) (lf 3506559)) (node (lf 123708011454617) (lf 14564270217) (lf 132507057856689) (lf 126456722931776)) (node (lf 15906250925) (lf 7718264915) (lf 3449251) (lf 15906250925)))) (node (node (node (lf 4764852231) (lf 35737416622125) (lf 14832804051) (lf 3178789)) (node (lf 95667176464518) (lf 16443154611) (lf 123709890978005) (lf 3244381)) (node (lf 7969822190145161560200) (lf 12550840477) (lf 1925227) (lf 123155503644696)) (node (lf 127005875364007) (lf 6241787981) (lf 134156727763122) (lf 131956831289446))) (node (node (lf 22541666230281) (lf 97318524526737) (lf 1777753) (lf 3211569)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 1585337444088905808) (lf 3441003)) (node (lf 120407060603027) (lf 106115221553312) (lf 1941613) (lf 1277980)) (node (lf 58827831861259) (lf 183623811153934) (lf 13872528070710125199448) (lf 58827831861259))) (node (node (lf 11476770955) (lf 63225610018867) (lf 136904298930329) (lf 3506491)) (node (lf 10182981059645553156114) (lf 35737953443865) (lf 194621209395299) (lf 3375481)) (node (lf 19193348118) (lf 7047028807) (lf 16040943847) (lf 1490998)) (node (lf 1053944578930204810) (lf 123709085556881) (lf 8658034753) (lf 1053944578930204810))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 121510733439131) (lf 3408207)) (node (lf 100615582834835) (lf 864792845495992472) (lf 127008828350631) (lf 95667175669776)) (node (lf 1008911880453062808) (lf 6107537483) (lf 1085498367919587504) (lf 136352327729216)) (node (lf 26941189349415) (lf 133605361361107) (lf 3383707) (lf 26941189349415)))) (node (node (node (lf 9597689991) (lf 26941189333009) (lf 16443449557) (lf 3309861)) (node (lf 10035389090457605750792) (lf 2007221) (lf 121510733389981) (lf 3514795)) (node (lf 3959660571) (lf 105565599989932) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 126456052433063) (lf 14832738507) (lf 66528306159669) (lf 131957099724906))) (node (node (lf 110510650499207) (lf 132503030849681) (lf 6510288969) (lf 3359031)) (node (lf 5570224147) (lf 101167352037526) (lf 123710025179345) (lf 3244397)) (node (lf 120409073868947) (lf 1745101) (lf 1639371844329504812) (lf 131953073193006)) (node (lf 102816082665643) (lf 6510223437) (lf 136905641238713) (lf 102816082665643))) (node (node (lf 13624270987) (lf 63225878470707) (lf 1117012018828214424) (lf 3440961)) (node (lf 117110136348821) (lf 94300641405253634983526424) (lf 16242262243) (lf 3187075)) (node (lf 88521223381137) (lf 5436416009) (lf 1974385) (lf 126456320278586)) (node (lf 7315234859) (lf 132505178546321) (lf 3162371) (lf 7315234859))) (node (node (lf 3154255887) (lf 1089973376620331187) (lf 999920078253867162) (lf 3539279)) (node (lf 100065759912070) (lf 172627285393450) (lf 1071984270166769830) (lf 119856431841296)) (node (lf 1474732) (lf 7181262859) (lf 1990771) (lf 128657491050586)) (node (lf 1360113478899417102) (lf 133055135768722) (lf 3457297) (lf 1360113478899417102))))) (node (node (node (node (lf 1204363) (lf 131403384971431) (lf 7852433491) (lf 3391773)) (node (lf 3154239495) (lf 7852171315) (lf 53332555817045) (lf 3473751)) (node (lf 10330573028832560988168) (lf 12550824091) (lf 136905372803303) (lf 136349106503696)) (node (lf 56628540203047) (lf 129207314768011) (lf 1666395641519685682) (lf 126458870415456))) (node (node (lf 11208351879) (lf 35737416605713) (lf 5973368855) (lf 3309867)) (node (lf 97317584773261) (lf 30239992635415) (lf 995415378645057692) (lf 3408231)) (node (lf 3959644171) (lf 175930450911288) (lf 129207851638955) (lf 119857237147676)) (node (lf 2751782921) (lf 15906611405) (lf 136905641074869) (lf 1966192))) (node (node (lf 1138699) (lf 864788446912544912) (lf 66526963769429) (lf 3522871)) (node (lf 12013723795) (lf 35737953558569) (lf 1013431976714764496) (lf 3539313)) (node (lf 1279072873654468628) (lf 843847) (lf 131957302051020) (lf 119858981978166)) (node (lf 129204227498123) (lf 7584096337) (lf 136905573990584) (lf 129204227498123))) (node (node (lf 15944059559947) (lf 11289920815357093109778) (lf 1558296054712647754) (lf 3178821)) (node (lf 204823) (lf 106115288719513) (lf 1612345848116068390) (lf 3408255)) (node (lf 123708011454621) (lf 15638077641) (lf 13577380161131920359472) (lf 1523770)) (node (lf 15906218155) (lf 1728595) (lf 3293443) (lf 15906218155)))) (node (node (node (lf 4764803079) (lf 1071953480082833550) (lf 6241820693) (lf 3473695)) (node (lf 96216999387271) (lf 12416622771) (lf 53332555767837) (lf 3473755)) (node (lf 7969822190145161576596) (lf 12953542837) (lf 131957033582792) (lf 102264782405656)) (node (lf 10847144907794660253702) (lf 5436448843) (lf 133605898215603) (lf 136354475212896))) (node (node (lf 13356032135) (lf 62126769446929) (lf 188022394601494) (lf 3457327)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 53332555800657) (lf 3539303)) (node (lf 50031738707979) (lf 12953526433) (lf 1071986469458493610) (lf 131951865233436)) (node (lf 58827831877675) (lf 5436399631) (lf 66528306077753) (lf 58827831877675))) (node (node (lf 2885902347) (lf 1080969475564863632) (lf 136903762026649) (lf 3391803)) (node (lf 14161436819) (lf 66524279136281) (lf 1013430876934635680) (lf 3277173)) (node (lf 8117288054694580748428) (lf 13423403142) (lf 16175194347) (lf 131953610063926)) (node (lf 129205167022219) (lf 62128917192777) (lf 1949918) (lf 129205167022219))) (node (node (lf 95117487743115) (lf 133603213615283) (lf 122610379350227) (lf 3244363)) (node (lf 3691175943) (lf 136902151184565) (lf 131407277777063) (lf 3539327)) (node (lf 123708011454609) (lf 15638012041) (lf 132507057660081) (lf 128655746220096)) (node (lf 1417357) (lf 6107586579) (lf 3482023) (lf 1417357)))) (node (node (node (lf 2617434119) (lf 26941189365777) (lf 16443416787) (lf 3195173)) (node (lf 95667109314694) (lf 1515701) (lf 123709890977997) (lf 3318163)) (node (lf 1269787) (lf 12550774941) (lf 59930565173291) (lf 126454038577176)) (node (lf 127005338427527) (lf 5436448781) (lf 1099011914909499570) (lf 133056342933606))) (node (node (lf 9740205152083120300038) (lf 132503030849709) (lf 6510288981) (lf 3162419)) (node (lf 1204243) (lf 828762948696850582) (lf 1585337444088873040) (lf 3457387)) (node (lf 102814874558603) (lf 178126521466952) (lf 62129722712141) (lf 102266258800686)) (node (lf 10994520702001000833034) (lf 183623811121166) (lf 13872528070710125068344) (lf 10994520702001000833034))) (node (node (lf 13624254603) (lf 32439150206995) (lf 136903761928345) (lf 3522875)) (node (lf 86321931657363) (lf 66524816023593) (lf 133606435250403) (lf 3424633)) (node (lf 19193348110) (lf 4899528713) (lf 16040943791) (lf 105565599039546)) (node (lf 1417261) (lf 132505178579089) (lf 8657969249) (lf 1417261))) (node (node (lf 918828891648401546) (lf 133602945163411) (lf 122610245066955) (lf 3440975)) (node (lf 100615582834823) (lf 1116994424628740248) (lf 1071984270166999238) (lf 100065222246416)) (node (lf 1008911880453062800) (lf 7181279307) (lf 1085498367919390896) (lf 1572928)) (node (lf 26941189349391) (lf 133604958691475) (lf 3424519) (lf 26941189349391)))) (node (node (node (lf 10134560903) (lf 62125695688745) (lf 16443482325) (lf 3326245)) (node (lf 114908697059465) (lf 16443154581) (lf 123709890928797) (lf 3539297)) (node (lf 6107144219) (lf 102266662387868) (lf 1630362445917274154) (lf 1245208)) (node (lf 126455515504774) (lf 15906480331) (lf 1675403390463148084) (lf 133056611369066))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 8120967257) (lf 3408183)) (node (lf 3422773267) (lf 100617260679318) (lf 123710025179297) (lf 3285391)) (node (lf 120409073868939) (lf 14228750536) (lf 132507057873101) (lf 136351119769646)) (node (lf 96218878664843) (lf 7583965261) (lf 136905641107641) (lf 96218878664843))) (node (node (lf 11476885643) (lf 63225610002451) (lf 1794139) (lf 3473729)) (node (lf 810733705035423890) (lf 94300641436780481642561560) (lf 1892455) (lf 3219847)) (node (lf 106113677893785) (lf 14027399367) (lf 62129454063665) (lf 128655343566906)) (node (lf 7315267629) (lf 132506252353681) (lf 3187075) (lf 7315267629))) (node (node (lf 139279) (lf 1089971177462849682) (lf 999920078253801626) (lf 3342675)) (node (lf 100065692762246) (lf 172627285393434) (lf 1071983720075411622) (lf 123154966773776)) (node (lf 1368103) (lf 12175328519691929477130) (lf 64329148424243) (lf 131956025983066)) (node (lf 1360113478899384334) (lf 133055538421906) (lf 3277077) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cee37f82250e75 0x1ebe112822f0e71 0x1ebc37a82230df5 0x1ebe1e383b28deb) (w 0x18223d8c365067d 0x1ece32d86098dca 0x1ed635486d90c59 0x5523dbc6e50cb5)) (q (w 0x17cc33147b98256 0xcac2f886608cc7 0x1b6436b47bb8c22 0x1ef626b84f68daf) (w 0x16d23dfc6e50c51 0x4ac3ae47c18a06 0x182434c47c38ef6 0x172a3e3c1590f8b))) (q (q (w 0x1b522fac5f50dc6 0x1b9437147c98dca 0x1f362e586990f97 0x1b9432647cf896e) (w 0x1f462f786aa8c9b 0x1f2c36a47d389d2 0x18a23eac5cb0f97 0x1f2431e46298f6e)) (q (w 0x1f5e16082ba8f93 0x1b023ecc39b0f61 0x172c2b386e30dca 0x184e2f986128fb7) (w 0x14ec33486d30d79 0x72c108453b866e 0x1f760c381fa8d7b 0x1f7e07b81930579)))) (q (q (q (w 0x172a3f0c2230655 0x18442f887e38dda 0x172c2f986ee8fcb 0x18bc362860e8fcf) (w 0x1fae07182ba8fd3 0x7f23f6c12b02ad 0x10fc3e747ef8366 0x223f8c75b0eca)) (q (w 0x1b7431b47f384f2 0x9960bc82650c2a 0x10a31bc2990b55 0x17429747f58042) (w 0x8dc2a087f7841a 0x196c19347f98382 0x1ff6147827a8ff7 0x132426584130fb1))) (q (q (w 0x1ffe254847f08fa 0x562400c4550b91 0x1d9a401c3290f66 0x5f2189c7770626) (w 0x115408a480585da 0x1a6e34e869a900f 0x1b1433c48098cc2 0x172c1db86eb1017)) (q (w 0x203e1ec84cc901b 0x18c433dc69d0cf5 0x17b62f686409023 0x182c320c6e10c9d) (w 0xcd40f4831e9027 0xcdc2f5866c902b 0x1ba42e548178c3e 0x1f9e3f386468dd3))))) (q (q (q (q (w 0x18ba40cc1950415 0x1b9431e481b8bde 0x20762f886448c7b 0x1a1240fc611055a) (w 0x208630686858db2 0x1b9434048238862 0x20962f6860c8d03 0x974308881d055d)) (q (w 0x20a62f9868a904f 0x172c31786c50dd5 0x18ca416c1ff1057 0x1a1433b46338be6) (w 0x20c61db8431105f 0xafa419c1bf0419 0x10fc3a94835832a 0x1a0434c48378e92))) (q (q (w 0x17c62f886109073 0x5e432486df0c2d 0x201618888049077 0x1d0441ec23302f9) (w 0x21063338336907f 0x17ae0bc85eb0c3d 0x171c30fc5a502f9 0x202640483289087)) (q (w 0xbfc422c6410c7d 0x135c2954847855e 0x19ce37286729093 0x21361db884b8d32) (w 0x1a0c427c6e10d19 0x214e26b859890a3 0x21563cd85070f4d 0x183a403c2f3100d)))) (q (q (q (w 0x21661db88579016 0x216e2e885d70f1d 0x20a632388290861 0x5f242ec7d10d0d) (w 0x21862e3885f853a 0x5b419a845503d2 0x21640ac486385ce 0x17bc307815890cb)) (q (w 0xa4415c462f8c5e 0x21a6411815890cf 0x20f2435c6d90ced 0x13f2433c19510ce) (w 0x842436c1950ab2 0x1edc371486f832a 0x1dca3dbc5cb0652 0x139a438c76907da))) (q (q (w 0x1eec0ac48738a06 0xb7641d82dc8f77 0x832070c29301c1 0x18bc0ff42938392) (w 0x21d62a285729077 0x15dc2ba83670a21 0x1d7408e872a90ef 0x1bb634e86ec90f3)) (q (w 0x1f940ac46118c22 0x1e2c2e987a490f7 0x9cc15d485b90b6 0xdac2bc487d81ea) (w 0x17bc361487f86ca 0x78c0f8852e9103 0x22161d1854c9107 0xbda443c1b30601)))))) (q (q (q (q (q (w 0x884195488982f6 0x1b2e36c86ca9117 0x16c055488d8ca2 0x61c3bd488f80aa) (w 0xa5c18f48918e8e 0x225636e85dc9127 0x225e0bc80010c2a 0x802364c6e10d91)) (q (w 0xdb402048998366 0x7f431483289137 0x227612882b68c53 0x17762ef85dd0001) (w 0x97417e8845055d 0xab43e485b88bbf 0x227e0f081d48f93 0x228632786e10c55))) (q (q (w 0x228e16482cb0e39 0x1cfe3b281b30e7d 0x13a22f9c5f30cad 0x17bc3214657830e) (w 0x17c0308532914b 0x16c02e8532914f 0x22ae28185b89153 0x8422f7c5ef0cbd)) (q (w 0x17bc36148ad8356 0x211642282a88bdf 0x83235bc6c50d6d 0x1aaa457c1e303d2) (w 0x97417f46ab914a 0x1ace37086b2914b 0xaa2458c5f305f9 0x140427148b3830e)))) (q (q (q (w 0x1cf41108704916b 0x22de0f982230e7b 0x1dd239ec6f50e79 0x1b6435448b9859e) (w 0x22f624b833e9177 0xcfa45fc451067d 0x6cc3ab48c186c2 0x2316297876e9187)) (q (w 0x170c2e482990b51 0x232624a88bc918f 0x232e32786e10ce9 0x1aae27386ab0559) (w 0x170a466c28f05e9 0x1adc28f48cf8a1e 0x194c40d81fc8a3f 0x234e0cf82be91a3))) (q (q (w 0xcd246ac2130669 0x225433348d7852e 0x9ea333c3370002 0x155c26c48958522) (w 0x96c44b48d98ab2 0xa742d548db84a6 0x237e1ec833e91bb 0xc32470c275057d)) (q (w 0x205c0bc48e384ea 0x23960f48334902f 0x239e26583650991 0xd3a474c5db0eed) (w 0xcf425248eb86c2 0x107c2c844a38946 0x21262aa8848894b 0x23b6241839d08f9))))) (q (q (q (q (w 0x23be06583070281 0x1662478c0e702a9 0x9ac15d48f384ea 0x23de370860a91eb) (w 0xbfc47cc81302ad 0x5bc1ea84ca91f7 0x172c3e585b691fb 0x1f2e3e684b28b6f)) (q (w 0x199a47fc84f0dcd 0x13f2480c37506f6 0x1642481c36706be 0x204c180490589ae) (w 0x242608e88f1120f 0x11f423c80610715 0xaac41281589217 0x243e2838578921b))) (q (q (w 0x20e62188839096d 0x199a346c8f70d19 0x172a1f4c3ef07d2 0x23de36286eb8dd6) (w 0x2446229844d067d 0x84c489c5010af1 0x245616c832b0b72 0x237a45fc44b117d)) (q (w 0x47c23548df87a6 0x6fc0be491786f2 0x1f1425b49198012 0x247608e81549237) (w 0x23c407384411045 0x2c400e8042923f 0x18440ab4921816a 0x248e04586118b96)))) (q (q (q (w 0x12d2492c2750b25 0xa542d54927878e 0xaaa494c5910b32 0x212c1d947e78fce) (w 0x2074344492b896e 0x23dc33c481d8556 0x552497c3b9125b 0x1fc43d49318fca)) (q (w 0x55441282aa9267 0x24d616082aa904b 0x24de217882102b1 0x55248dc91b02a9) (w 0x238a411c0f31046 0xf0425b4939839e 0x1b9e37385ca9277 0x1bb4344493d8dc2))) (q (q (w 0x24fe21886ed8b96 0x79c0e84941868e 0x19b633683369287 0x170a4a2c0f3127d) (w 0x79c29949478ad6 0x1a2634e86889293 0x13324a5c3471289 0x17cc377494d82d6)) (q (w 0x191a181c5cb0606 0xb0419a46478cca 0x253e32382ae8ccb 0x254628084350b91) (w 0x1f02361c8f70d85 0xac0cf48f78faa 0xc0a4a9c2b90576 0xa540be49558256))))))) (q (q (q (q (q (q (w 0x25662c8859912af 0x5524adc3470859 0x1f542dc495d81e6 0x257e2a785ce8fab) (w 0x10b24b0c50309c5 0x32415d46ed8dda 0x25962a1817c92c7 0x259e2d2826d0b25)) (q (w 0xcda4b4c5550b9d 0x3cc15546698cd2 0x25b6148859292d7 0x25be27c802f069d) (w 0x144c27b497189ee 0x193e49e864e92e7 0x141c2e1493d8602 0x25de0cd84fe92eb))) (q (q (w 0x12c24bcc4170b85 0x1a6425a44b18f9a 0x1b8e2e586e30dca 0x11e2372c4350f95) (w 0x17224bdc381092e 0x9b42ca497d8a1e 0x4ac235497f8b4a 0xcde33583369303)) (q (w 0x15da0efc1df0a75 0xa442ca453b87ae 0x1b1430781568cd7 0x1fc1db86798cf2) (w 0x1a4634e86909307 0x14ac29480630711 0x193e32782fe930b 0x11a2354c86b0d51)))) (q (q (q (w 0x1332435c5cb11fe 0xeca47fc4cb0836 0xd1c3d74987868e 0x26260f181d08f5f) (w 0x12a42e7498b860a 0x263e2838572931b 0x55a376c3470dd9 0xac15c499180fe)) (q (w 0xba42e349938576 0x38606180e0932b 0x237239ec3230e79 0x17443e04997883e) (w 0x26662ed84b68f83 0x1fe2403c16d100d 0xcb443347f98aa6 0x179e2f3800090cf))) (q (q (w 0x22f4c5e90001 0x178c00045e18bc2 0x62f280008bc7 0x5e200dc5f70035) (w 0x185c0bc45e58c2a 0x185630c81788bef 0x5e230bc61b02f1 0x1bbc2e541798c3a)) (q (w 0x181e37086068b97 0x6a300c6d90c01 0x1b142fe401b8db2 0x180e34e86028bfb) (w 0x178230cc6dd0d41 0x1b7c2fb45e18dbe 0x178e36985e28bef 0x19a230ac6d30c29))))) (q (q (q (q (w 0x1afc000461b8da6 0x185e35f86168003 0x179a2fdc6970bf5 0x1a5c19b45e78d2e) (w 0x187632c863a866f 0x138a2f4c6590bd1 0x5441dc463b90ba 0x1a14405846d0866)) (q (w 0x1b9c37486eb109e 0x19a606783fa8cb3 0x261a34bc1e302f9 0x1a76375880b06f2) (w 0x67a33ac84f0ce9 0x4ac47846a18042 0x1b161bc846c8d7f 0x19a42c946d38256))) (q (q (w 0x1b6642786e68cd3 0x196a36ec3a70aed 0x198c19446df8bea 0x18e62f386388dc3) (w 0x1bbe3f185f111e1 0x39c42ec07f02b1 0x20be41783b89337 0x12924cec11f12b9)) (q (w 0x105c2cc4415882a 0x19e41dc44178b26 0x2146428846c894b 0x152a4cfc5510b9d) (w 0x26862b9857903da 0x17a24d1c055029d 0x26960ac80f101da 0xbfa4d3c5a312e9)))) (q (q (q (w 0x39c49949a98256 0x26b62d585949357 0xed24d7c1990579 0x59426549b1925a) (w 0x26d625083d51367 0xfa24dbc6df0655 0x26e604280890786 0x19fa4ddc8f90601)) (q (w 0x5fc27e467f8bd2 0x19e633c83b4937b 0xb3c2db49bf80fe 0x1fc1e586789383) (w 0x271608f88f09387 0x21ea4e3c4ed0571 0xf9c21749c981e6 0x45c1f3847c9397))) (q (q (w 0x112c4d349cd885e 0x160c3658676939f 0x1bbe08f86ee8cef 0x138c23386910d59) (w 0x5f2233c379068e 0x1b7c19349d185de 0x1996109866493a7 0x54a435c3ed10d5)) (q (w 0x79c2a641539042 0x213c23649d58a66 0x2766074842e93af 0x1faa4edc0270011) (w 0x1a2421747eb84a2 0x24024efc7e313bb 0x160a4f0c3490686 0x10ba4f1c4d10b36)))))) (q (q (q (q (q (w 0x47c30849e581ce 0x146c35b868693cf 0xde41a384d3085a 0x1f944c849e987da) (w 0x1b5c32d891493d7 0x26424f6c60d0c12 0x7a412549ef823a 0xd1c40649f1866a)) (q (w 0x242c2b4897893e7 0x27d6073887a92f3 0x15d24fbc11702a9 0x166c2e349f98a82) (w 0xcac2f7856693f7 0x27f61a384e28bdf 0x15d2258c3c70961 0x1ef24ffc57706ce))) (q (q (w 0x9142bc47bd8aaa 0x280e26b89289403 0xd2421880110771 0x14a2503c3e9140b) (w 0x282e2aa8a0989ae 0x16d42dc828b0b3d 0xe541c883b28b3f 0x13400885e8941b)) (q (w 0x1f3a507c3b70766 0x1a542494a11878e 0xe0429444938c36 0xc640be461b8a7e) (w 0x284e12283348d2b 0xedc1d9804d06fd 0x159c1cc81de942b 0xed20efc5030ac2)))) (q (q (q (w 0xd8c27c439986e6 0xe744c2456189fe 0x286626b8a09142f 0x286e186829104fd) (w 0x287623f80cd07f9 0xcf424b838112f6 0x237c265497b8952 0x1b4e1f686d2943f)) (q (w 0x1532510c3e70859 0x288e2998529038a 0xce42a885091341 0x28961b9847e9343) (w 0x11fa50eca1d08f1 0xff400380cd0716 0x9d415c43fd9216 0x215e42b83b4944f))) (q (q (w 0xcfa514c1ab05f9 0x6e2515c49d0936 0x66a516c6150c4a 0x28be27c84f7005e) (w 0xafc15e828f0501 0xb0421a85c69463 0x10ca519c3270f96 0xcfa51ac3f101da)) (q (w 0xd844b84a378a1a 0x113c19f4a3989ee 0xbcc19a4a3b88ae 0x28fe20f88c6947b) (w 0x1ec2520c50712ea 0x231a3d8c41b0742 0x15ca521c33b0a1a 0xbcc2e44a458a7e))))) (q (q (q (q (w 0x29262838a38948f 0xb0444e4a4b8aa2 0xcec1b388c6913b 0x2242f48670949b) (w 0x28d41db8a15010a 0x1b2c2c14a15868e 0x9cc15f4a4f8dd2 0x294e17285c694a3)) (q (w 0x23aa52ac29d0b51 0xfb44ad48eb805a 0x29663f1868914af 0x1ba2522c8df1489) (w 0x16945294a5b8d96 0x29761fc859894a7 0x55252fc3651341 0x3dc4d74a6181ca))) (q (q (w 0x16941378594935f 0x13443e884e294c7 0x19a42c84a658d0e 0x299e13a89528cd3) (w 0x171a534c53f067d 0x141c0cf4a6b8b4e 0x162414385a094db 0x90c2bb42878b06)) (q (w 0x11044ec4a6f8a82 0x17241758a2e93b3 0x29ce1b385c294e3 0x29d60ab811b1349) (w 0x56253bc12b02b5 0x8b42f54a7981c6 0x3cc0ac4a7b8452 0x996142826494fb)))) (q (q (q (w 0x164253fc6130f71 0x3cc3dc4a818b46 0x2a1601080409507 0x904543c1f10aed) (w 0x9e613c830c9513 0x29c62e6850714e1 0x12da368c3370da1 0xfb42174a8b887e)) (q (w 0x2a3e1f6842c951b 0x24de07383ed126d 0x2872434c0e710d1 0xae2548c8bf092e) (w 0x18743364a9384a2 0x47c4e1426384c6 0x2436072890c8c3b 0x21a254ac6470559))) (q (q (w 0xd1c4324a9780fe 0x15d254cc07f01ce 0x2a761208a9b83e2 0x2a7e2e3841f14a9) (w 0x1714550c41d0b51 0x2a9614e85c49547 0x159a553c4d509c5 0x4842344aa9878e)) (q (w 0x2ab626b89729557 0x2abe01580c90011 0x14ca558c2d90ea5 0xde42354ab389ae) (w 0x48c09385e8956b 0x85410d85e4956f 0x49409485e69573 0x128424f833e9577)))))))) (q (q (q (q (q (q (q (w 0xb461688326957b 0x2afe10a821b02f1 0x1bda560c2910619 0x104c2c84ac38792) (w 0x23c1074ac5883a 0x2b2626884f6958f 0x2b12565c23d0419 0x8dc1064acd89ae)) (q (w 0x2b4620983fa959f 0x84245ec41b1179 0x22fa44fc20f113e 0x83a569c44b148a) (w 0xde42904ad5847a 0xfb44288a5695af 0x14ac1cf838890a3 0x1b442cf4ad98a66))) (q (q (w 0x1b462ed87e28b3f 0x248256dc31b0d29 0x2752490c0b506de 0xcfa4eaca0909ae) (w 0x2b3451c8a0986d6 0x164a566c4d70aaa 0x5f256ec26f0b4a 0x2b861888adf861e)) (q (w 0x1da571c1e90aed 0x55a03bc14f03de 0x5fc0ff4ae5823e 0x28fe51f85c295cf) (w 0x2b9a574c50f118d 0x8dc43b4aeb8c66 0x2bbe1cd83e295db 0x2bc60f482910641)))) (q (q (q (w 0x9ea579c0c70011 0x2bd62cc8591052a 0x83250dc1c91435 0x65415e4af78aa6) (w 0x2bee0f3857495f3 0xbf2422c84505fd 0x250c29448a19142 0x89437c49438a66)) (q (w 0x2bfe12e858695fb 0xaa2580c6c90b0d 0x2040ff42a984ba 0x2c162a789429607) (w 0x802583c1f10a99 0xa427f48a19142 0x5fc5494b09804e 0x17cc0fd82fd1527))) (q (q (w 0xeec4894b0b8c66 0x2c3612982fc9227 0x225a534c87f14d1 0x1612587c06700d2) (w 0x14342b94b1189a6 0x1ff450485c49627 0x14ac1cf85329413 0x18be3178200962b)) (q (w 0x2aa258bc347076d 0xf2c2b34b1991d2 0x20ae41582009637 0x21ea58ec36b0a1d) (w 0x61c4164b1f8116 0x2c8e1e586fe9643 0x11fa592c0f3085d 0x2c9e2548381092e))))) (q (q (q (q (w 0x2c9c18589650a61 0x1ff414788bf0702 0x164c0678b1d0b8a 0x714298430b8b22) (w 0xa3c1c0817d0a86 0x33c3fe833f12cb 0x1e407d8030964f 0x10b4343880b0772)) (q (w 0x2762594c435068e 0x1d2c38b80e9103a 0x67459489d98f0e 0xe1c2e780090aae) (w 0xf9c128837308ee 0x1d02594c0cf0582 0x1a2c32387551166 0x276421a8347085a))) (q (q (w 0xdb45948a230aae 0x2594593836108ae 0x2b141f382510616 0x2c742e287fd0582) (w 0xc2e2c98591019e 0xa3c1b0c31102f9 0x2b1418586689167 0x1d8408e872e8617)) (q (w 0x150c148817c92cb 0x19a423b8a0b13aa 0x164c2c889690aaa 0x5f2185c30b158a) (w 0x28242998add038a 0x153c334861b08ee 0x33c562830b12be 0x14aa185c5930b22)))) (q (q (q (w 0x2c6230dc54f0a82 0x27663b8876b0dea 0x1eec504c5d90f4d 0x183c44089d90e7a) (w 0x14aa4ecc08b02b2 0x1ff40e28a2383e2 0xc2c2e3828f02fa 0x2c662c98591019e)) (q (w 0x38c01280af13b1 0x564079874493b3 0x2c9e3318613064e 0x19f4594c3c70769) (w 0xd1c1dc4b2b964e 0x19f45958795165b 0x1e43c888e9164e 0x7a43a089d90062))) (q (q (w 0xe1c45984c70012 0x1404160837308e6 0x33c3fe828f02fa 0x184c0ab4473833a) (w 0x14c60f885309167 0xd9c33481ef08e6 0x233c19d836306de 0x2c642e685570aaa)) (q (w 0xa3c0be81c50c36 0xc2c2e385c30ffa 0xc2e2c98591019e 0x11ce58a8b070a55) (w 0x1d92458c8b10b95 0x1d0c3ab875b10c6 0x179c31349d98e1e 0x7520dbc1b7160f)))))) (q (q (q (q (q (w 0x15640d04b1983c6 0xed2593c20d0412 0x1644ed46758cea 0xafa4edc20d0416) (w 0x2bb2595c19301ee 0x105c31b4aed8aa6 0x154c1054b2f8b26 0x15e41d1854a9663)) (q (w 0x78c186454b8aea 0x2cd62b0834e9667 0x1db259bc4d709fd 0xd0427f4b39868e) (w 0x120c476838a9677 0x8440e0889e967b 0x2d062ab85ce967f 0x21da5a1c48b0e69))) (q (q (w 0x23642c94b458a82 0x2d2619e83e2968f 0xeca5a5c8df0af1 0xde41da4b4d86f2) (w 0x2d462ab8ad8969f 0x1e125a9c55509f9 0x154426c4b439686 0xdd41f44b558a9e)) (q (w 0x72c5a8437586f6 0x1af62ab86bc96a3 0x2d5e19c833b094d 0x239a5accb430f21) (w 0x12a41fd4b5b96ae 0x2c240cb820e96bb 0x2d86047820896bf 0x2d8e1ea83db067d)))) (q (q (q (w 0x2d96012802b041d 0xaf415c8af30b9a 0x2da60e0861a96cf 0x2dae2e28b1d0b8d) (w 0x16a420e833b12f9 0x17ec0bc497d96d6 0x2d2619d8b488bf7 0x82a564c3411591)) (q (w 0x2db62e681e703da 0x2dbe107805b03a9 0x26825b8c58b09b5 0x15d24d0c33b11be) (w 0x242a5b9c5070aa2 0x15442884b758952 0x131a5bbc5770af6 0xf7419f4b7991be))) (q (q (w 0x1aa635484e287bb 0x2dee2e0836b0a25 0xfea5bec1b30a39 0x7fa5bfc34f000a) (w 0xaf413d48119022 0x14fc284833e9703 0x2e0e3608b1a8a13 0x2e163c885d30f59)) (q (w 0xae2474c8e90f21 0x1f4c3754b8785d2 0xd9c28947d389a6 0x2e2e17485c89713) (w 0x2e3621f84450e29 0x2e3438e84410f1d 0x16340678280971b 0xd1c2734b8f852a))))) (q (q (q (q (w 0x143c2b88af69723 0xcf41f24af786ce 0xde43d14b938676 0x2e5e14a82b8972b) (w 0x82a437c55910dd 0x31c140405b80b6 0x131a5ccc2bd0572 0xda40204b9b8776)) (q (w 0x1fde0e687f6973b 0x203a02dc05b041d 0x29a25cfc3391222 0x17242a585c5083a) (w 0x2e862ac85ce94d3 0x2e8e242847d16b1 0x1d3a5d2c24102f9 0x4743904ba7878e))) (q (q (w 0x2eae2d3833e9753 0x5f25d6c08b02b5 0x12643ff4baf847e 0x2ece06c81149763) (w 0x55a5dac08b02b1 0x2ede34f86130116 0x2ece51d82f11765 0x249a4c7c551131d)) (q (w 0x155c3fb49278bae 0x2b4e2a78ad28fef 0x12c247bc5d111ed 0x153c52244b18bae) (w 0x2a462258a90948b 0x27b23f8c85b0fe1 0x175448a49ed8baa 0x24c0018094922b)))) (q (q (q (w 0x3ec00280fc8127 0x3ee2aa89d4812b 0x2d1207ec0071435 0x155450c49d58a9e) (w 0x286e2aa8aac9433 0x77a548c4a91521 0x2041db41df8ba2 0x164a556c3470792)) (q (w 0x1cda2d5c4170b56 0x64c51847379246 0xc0028140968b 0x2c6658c82088283) (w 0x25ba5dcc48508f9 0xf8a4b7c7bd09ae 0x134c2724bbb8746 0xbc27881a0977b))) (q (q (w 0x2efe1e4870889e3 0x82c02d81e703a9 0x2f0e170817c9783 0x83a5e2c0f90575) (w 0xe225e3c07902fe 0xa4415d4bc98736 0xa04002819e9797 0x2f3e1a3879a979b)) (q (w 0x7c40f1881915d9 0x65443b4bd18aa6 0x2441074bd38aa6 0x9415e4bd580b6) (w 0x2f660ca8b6a97af 0x24625edc0cd0b31 0x276a48cc26d04ee 0x15842894bdd80be))))))) (q (q (q (q (q (q (w 0x140c3d644f989f2 0x18c0e84bdf8f36 0x6325f0c52b0a52 0x7840e8418d8c42) (w 0x18864248a0b00c6 0x17125f1c4f30b25 0x9b415c4be58a0e 0x14ac58a854c97cf)) (q (w 0x1e4c28187a097d3 0x2cd659a84fe97d7 0x23161b983791189 0x2fb63c68a8d0ef1) (w 0x2cc25f7c4a91741 0xde442b4bf18382 0x2fce1b7804290af 0x5f25fac4a908fd))) (q (q (w 0x14dc3334bf784d2 0xe2e1cd838a8a6f 0x2fe608d81190bd1 0x10ca5fdc43b0cd9) (w 0x154c5654bfd8d12 0xc3418b8bf69597 0x289c01582ba97ff 0x2fdc15d4c0184ea)) (q (w 0x11145464c038056 0x301e07b8110980b 0x17225ebc02717ad 0x3e2604c36706ca) (w 0x9a42d44c0b88aa 0x1644574c0d84ea 0x64c1084c0f861a 0x304e0f4805a9823)))) (q (q (q (w 0x14aa60ac0c50575 0x6325f4cbe903da 0xfb4233418d8bee 0x305e1b9848288cf) (w 0x2ee260cc1950571 0x2a8c5c54bb987ce 0x171455085c89547 0x30760b683349837)) (q (w 0xb3c22280e90f91 0x307e0ca8b348f93 0x5f2610c25d0555 0x27442e24c23852e) (w 0x309e172817c984b 0x2d7a2c3ca5b0b0d 0x1f943f64a5b8b9a 0x7fa615c07f1853))) (q (q (w 0x9ac15c47b58f6a 0xaf407b8172985b 0x30be08e872682e7 0x1832618c1570fda) (w 0x134c3bd4c338d96 0x30de1bc8778986b 0x30ba61cc3d7067d 0x15445174c2f8256)) (q (w 0x1d0261ec5071877 0x61c3554c3f8aa6 0x31062e987ce8d57 0xc01381d50419) (w 0x311608f87229887 0x1c32623c0e70e1d 0xaa2624c0f301ce 0x61c41d4c4b830e))))) (q (q (q (q (w 0x23464688300989b 0xee249bc445126d 0xab2627c3470116 0x4745304c5181e6) (w 0x3156111832898a7 0xc9a62bc08b03fd 0xa2c0bc4c598592 0x22c41d428b834a)) (q (w 0x2ed262ec21318b7 0x22c53b4c5f81c6 0x20e04185e694ef 0x1eea5f6c68917d9) (w 0x2bfa630c22100fa 0x27c0204aff87da 0xde43c94c6386d2 0x31961db83b5068e))) (q (q (w 0x22de45b86f50ee1 0x26da633c00704f5 0x9d42ca4c698596 0x236429281d298d7) (w 0x31b60bd82f88a4b 0x24ea5b6c19516d9 0x15f45cc493b8892 0x13dc1af897098df)) (q (w 0x303e0e48c0e98e3 0x832639c0f7021d 0x2c241a74c75839a 0x166263bc56109fe) (w 0xa4a63cc27712c6 0x1adc28e4293811a 0x31f60c9820e98f7 0x171a63fc1270bb9)))) (q (q (q (w 0x38c43d4c8188aa 0x142628485769907 0x2d8a642c3df0aed 0x321e26684c9093e) (w 0x269a644c9b51222 0x8bc58d49a7886a 0x166420b83fa9917 0x323e4e788de991b)) (q (w 0x173a648c079041d 0x5fc1044c938aa6 0x325e409815a992b 0xbbc2e34c998602) (w 0x3bc2ee4c9b8b4a 0x327e16089d2993b 0x32861b783690af1 0x44c08a80d701fd))) (q (q (w 0x31a62ea8c6881af 0x43c08580211135 0x1eda44dc2970536 0x1a3448b4ca38bb6) (w 0x196c3048990994b 0x682653c22f0652 0x176c4e94ca9804e 0x101e20385a09957)) (q (w 0x11f22d0c3df099d 0x14345a54cad8952 0x287c22584c8995f 0x132c2268b629963) (w 0x4744f54cb38992 0x32de32088a4996b 0x28ca65cc0ef02b1 0x1412519c5cb0cc6)))))) (q (q (q (q (q (w 0xd5627284e906aa 0x21fc282c3a7067d 0x24842bd4cbb8aee 0x32f614e85aa9243) (w 0x32fe1008151055d 0x327263fc12318fd 0x60446d40eb81d6 0x32760d681b1030a)) (q (w 0xab2458c1b31161 0x203a660c1ff0cca 0x22fc2664cc3917e 0x133425088be998b) (w 0x101c2c444a18996 0x5a405944078b0a 0x20e0438082998f 0x2aa2664c0cf04f5))) (q (q (w 0x1342364aa98bae 0x33362a785769997 0x8024d9c3df1365 0x106c65d4ccf8116) (w 0x32ee3f2815a8837 0x13ea668c2f31901 0x7f227dcb5309ba 0x135c59a4cd38fd2)) (q (w 0x335e0e0852e99ab 0x33660f081ed0a5d 0x15dc2bc8545146d 0x28dc1eb83dc946f) (w 0x1efc57382bc87af 0xca4401865b01c6 0x2b9e0d982fc87bb 0x99266dc26d12a5)))) (q (q (q (w 0x99618082fd017e 0x2c264fc5db193d 0x2d945794cdd80e6 0x65457c82b900b6) (w 0x176c04583dc99bf 0x2dac14a897c99c3 0x33963f582fe99c7 0x196c304864d0f72)) (q (w 0x2d9a326c12b0652 0x1b7c3f04b6780b6 0x14a403189888dbf 0x17d432d8c549313) (w 0x142c22b85c899cf 0x1acc2904ce985d6 0x33b62698ceb8dce 0x33be14882970571))) (q (q (w 0x248a678c4a9133d 0x22c3f64cf38256 0xc0432a85f119eb 0x132267bc1b30256) (w 0x38c15e4cf9917e 0x32ce0b58cb299f7 0x127e24f88df0941 0xc72468c1b311a1)) (q (w 0x226c15b4cfd81b2 0x29a42ba489b8522 0x141c11d895294d3 0xb2c1934cff85d2) (w 0x99a680c7770eaa 0xf243e742678c72 0x340e03f8a7c8c73 0xc54682c31702f9))))) (q (q (q (q (w 0x18e647486389a0f 0x18e4684c43f0f59 0xf2440484b68c73 0x1f1c25b48098442) (w 0x34360c98b669a17 0x1fea687c2210f6d 0x18e4384463d8c7a 0xc340f183208c73)) (q (w 0x84c2bc87a68ff7 0x16e419585010abe 0x18241dd86d70cb6 0x157e0aa891b0c1a) (w 0x29f421883af096d 0x198430486810d36 0x1d540798d010cb6 0x21ea48dc8e9087e))) (q (q (w 0xe5c40b4d0180f2 0x205e48d87ac872f 0x3c4076811b0bcd 0x4c248dc15902ae) (w 0x29f2098c5e30c0a 0x38c4fb46058116 0x196c15d830d0c12 0x84c11a832917ee)) (q (w 0x240e4808d041a 0x27de43e88e90fbe 0x5fc07181ab0c5d 0x344615c82bb061a) (w 0x1f2a5dbcbb70965 0xf044264d1391d2 0x29d2426c3431276 0x22c426866d0fca)))) (q (q (q (w 0x23a4689848f0922 0x1cd421f89f70e82 0x34460458d1093ef 0x5744fbc9f70f59) (w 0x18e440b8d138eee 0x345e14b87fa9a2b 0x157c155811704a2 0x10fc16080f30c7a)) (q (w 0x90c543455f8eee 0x12dc1dd83c70f4e 0xb8c0be88e90f9a 0x23a421f855f0eaa) (w 0x57468a855f8f5a 0x1f441d46398c72 0x1ece3d981568c7b 0x1e4268ac0010bfd))) (q (q (w 0x17c436846398c72 0x346610787408da3 0x84c03c817f03f2 0x99e05f826683f3) (w 0x120268dcb1f0e81 0x1a641b986811442 0x2092495c4b71256 0x3cc498482581e6)) (q (w 0x195e1a386569443 0x75c14481a9072d 0x51c19483270292 0x88c3d341478642) (w 0x276c0a4c3d70e82 0xa26190832903d2 0x23a408b8a210ea9 0x276e16185e4872f))))))))) (q (q (q (q (q (q (q (q (w 0x1d0268ec1f9129d 0x1e40458d1f915e 0x21404481309a43 0x28ce14e8a329a47) (w 0x163e2c6858f0615 0x34960f881e916e5 0x172c43d8d1d0f6d 0x3cc51987fb04a2)) (q (w 0x10f44a24a3391d2 0x2242f4866d0686 0x24c443d811b0232 0x28cc247849101e6) (w 0x20e208cc73511d2 0x20e61a1843d0782 0xe5c08cc1190ea9 0x338a1cbcd070c72))) (q (q (w 0x294a4a2c1951596 0x9d43fd82bb0212 0xec6034a3385d6 0x171c60684230012) (w 0x171a603c2eb10fa 0x1fec15d829d0212 0x25141084d1d85d6 0x8024a2c08d0392)) (q (w 0x1e12693c17f009e 0x9d43d5811710d6 0x10d45db87409a53 0x4fc0048c070fbe) (w 0x45c175887d1a52 0x34a612183d6976f 0xaf42e281990a1e 0x5f422b844f1542)))) (q (q (q (w 0x4fc0048c0701ee 0x9d41348bb716b2 0x51a22bc2eb10fa 0x12d42598401087a) (w 0x196c34c828916b2 0x182414e813f0c0e 0x5542e380090c16 0x38c08480f70612)) (q (w 0xbac43e88e90576 0x115c0bb81170e6a 0x2fda0a3c8e902ee 0x10dc3368a751a42) (w 0x1f2c2f883c1077a 0xa2639a87e30dc6 0x1f7c227814917ed 0xbac43e8009180e))) (q (q (w 0xf0449541498426 0x26943368343087a 0x11c4a287410116 0x1f8c2f887b70292) (w 0xa245ac848f0922 0x1cd417588e902ee 0xe5c0a38a331a3a 0x171a0a3c6391a0e)) (q (w 0x51c3bb41498dca 0xa260798b1e828f 0x1d520a3c1470f21 0xe5e3a083098512) (w 0x2a2a22bc07914f9 0x1f34303c7ad177e 0x1b9621f87ca8c73 0x1c123e6c36f0081))))) (q (q (q (q (w 0x1c22495c3c9078e 0x2fda4a2c7551a06 0x10a41db4a338622 0x1f3c43d867b1517) (w 0x2b840a34bb78fc6 0x301e0e48008828f 0x182a690c29d1541 0x2c0657283ed1602)) (q (w 0x5da695c08b0e81 0x1dda696c147029a 0x57425184710232 0x46640b81471a5a) (w 0x53425184711a2d 0x107e20f8c0c902f 0x23a424282eb0291 0x5260a38119083e))) (q (q (w 0x46220fc14d028d 0x52420f81771a26 0x52420f81770abe 0x11c468e8d128293) (w 0x53440b84a302ee 0x2b8408c81470292 0x196c44541198f22 0x116a0a4c5f5028f)) (q (w 0x8d4106441f86d6 0x7f2251c1bd08e3 0x2ac438648178116 0x22e4388470d9146) (w 0x71430d488b9146 0x228e0738bb4838b 0x124a45cc7e30be2 0x20845464ab1880a)))) (q (q (q (w 0x345e121817c9a27 0x5f268ec2210dc1 0x10ba696c2bb05c6 0x1f2c498868908c6) (w 0xd1c3e944638fc6 0xa243a44d2f830e 0x34ce30287529a63 0x55a69ac2cb13a5)) (q (w 0x19b2368c1170da2 0x184c1de848f14ea 0x34de2e587cf0f96 0x12da69cc3870a5d) (w 0x220434d856712a2 0xf1c194865f0cc2 0x173469c465f8446 0x34e61e3877092a3))) (q (q (w 0x46269dc0e3163d 0x22c1db41198b9a 0x34fe21180e09a7b 0x3506397811f0efd) (w 0x19b26a1c5dd0d75 0x248a247c491091e 0x2bac15e4491823e 0x34b65fb8d2c95d7)) (q (w 0xc226a2c12b1261 0x2b0c5db430991d2 0x2c5a6a3c08b0512 0x2bfa6a4c1871022) (w 0x1d02446c8a5111a 0x2045db43098612 0x3cc68d4d4b8792 0x172c0718aea9a9b)))))) (q (q (q (q (q (w 0xf245db4aeb90f6 0x1d046a586f89a9f 0x10dc3364d4b8232 0xef42f889a51a6e) (w 0x2edc3f1811b0782 0x46e3a0808b0e6e 0x266425983c1091d 0x1cde2f8869b14ea)) (q (w 0x57408dc11b0e45 0x193a53ac1191a96 0xbac1ee4d3784a2 0x2eec5b94d4b8116) (w 0x352c11087089777 0x354608e87349a97 0x1f8c2f88d5382ae 0x352c0ae8d558116))) (q (q (w 0x22c5754d4b8e82 0x29d46a583089aaf 0x1bfc1108aea94eb 0x184608e86109a97) (w 0x352c6acc15d0e52 0xc2417587410116 0x29d608c8a750eb6 0x246a6a5c1b31279)) (q (w 0x202437c491b8c26 0x12cc48d869e9013 0xb4c55f85eb091e 0xca410a821b064e) (w 0x57439187370cc2 0x10fc045884d1012 0x31fc55c48098eca 0x3c430982d302ae)))) (q (q (q (w 0x246e58f85cb13a6 0x22c3db82210e0e 0x4643a08a751012 0xb7414282fe9573) (w 0x1824320865b064e 0x1ccc08e81570c16 0x85410d808b1236 0x202455c815d0f6e)) (q (w 0xa8408c87410202 0x1bfa10dca750612 0x22c3db82211ab2 0x4643a0821b0eb6) (w 0x42453685c88437 0xbac15d82b91326 0x202608e88fa85bb 0x1bea10dc8e90435))) (q (q (w 0x1c9247dc76b1a9e 0x23ec0ae86118c22 0x86c3ab87410116 0xaf208cc8e90232) (w 0x7fc195817f0582 0x182440d865b0437 0x141c2e448fb8c1e 0x8842ed83dc94eb)) (q (w 0xbc40be43dd80fa 0x33761218cdc9573 0x1b8c427838f08d5 0x226a7c4890dce) (w 0x2fdc4a94d599802 0x35764958bb69ab7 0x18240ab804f0261 0xca407880ed0cb6))))) (q (q (q (q (w 0x4c62ed86291006 0x1d54401c5db0511 0xeec5db4d5f8e82 0x27fc57785769ac3) (w 0x1e9c6b085769ac7 0x7c40f485db0b9a 0x9a42ed83210cbe 0xbac04586d11a22)) (q (w 0x1b466af8d070e82 0x27dc31cc5db0c71 0x341c6af86d10b9a 0x27dc2af863893ef) (w 0x157e68386d10b9a 0x171a31cc7370cc1 0x2ecc51d803f1756 0x1cde09587428da3))) (q (q (w 0x28ec19f850d0b91 0x2eae67e814e93ef 0x452368c6d10639 0xcec06d8bb38082) (w 0x31ca67eca3b13ee 0x28ec4fb8cfd01b6 0x91c2bb49f785d6 0xbac3684c738b9a)) (q (w 0x33f606d814e8da3 0x364085449b8936 0x2407b88fa81b3 0x45c09c813502ae) (w 0x22dc57548fb8bb6 0x1c224fbc5db13ee 0xf76175874107ba 0x84c01d8bd70155)))) (q (q (q (w 0x4e409a88fb0012 0xf5c3d348fb80e6 0x23ec24d81e90cbe 0x22c17585db0b9a) (w 0xf5e1ee80730e82 0xaf40be802101b1 0x22c4fb43dd81ee 0x2232fc2eb0e82)) (q (w 0x338247dc139026a 0xea41d28c73116e 0x1d0432f849d1756 0xbac1eb83dd11f6) (w 0x1d424e8baa874b 0xf7447d83a50da2 0xc2425582eb07ae 0x1d9a03ac55f0232))) (q (q (w 0x1d42ed87411aaa 0xa243a140758abe 0x176c48d41198bb6 0x1d4c184cca30116) (w 0x4663a081191006 0xca21d2c73f0f41 0x22c21f81310c72 0x349c2f341318bb6)) (q (w 0x38c07880ed057a 0x18cc309815702b2 0x140420685b48753 0xeec1de8579066e) (w 0x1a7c36d84b31332 0xb041698abf0752 0x22c426843f0b9a 0x26621d4c2130bb6))))))) (q (q (q (q (q (q (w 0x1b5c34d85b91226 0xea4193865d0cc2 0x4c410982230ec2 0x176c2e68765087e) (w 0xc243d6413188be 0x1d408c84ab0262 0x34d203ac7410abe 0x1d43c841198bb6)) (q (w 0x4c62e68a6e80eb 0x8021d4c5d919cd 0x18cc0d988b11526 0x30342e343d78b96) (w 0x127651c8a7087bb 0x31da2afcd490f35 0x173456c45b58b9a 0x18e61a389608bb7))) (q (q (w 0x197617885a50b8d 0x14ee2e6853f0a75 0x172232fc1871721 0x12c2f34661916a) (w 0x1b5e14e85c68da3 0x43a39fc3470eb9 0x1622401c44f01b6 0x152a426c25d07da)) (q (w 0x53a2a5c57503e2 0x2f2a45ac31d03de 0x262429548fb85c6 0x33c3fe491b8b9a) (w 0x164a3fec5910b26 0x2f924c4c5911992 0x173424e49f78b4a 0x13444b8449d8a0e)))) (q (q (q (w 0x61c0d98cce9473 0x1ed63da84e494df 0x286a538c5a50b89 0x5fc59d4a938672) (w 0x2b661f58666957f 0xdf41bb83c10312 0x2c5c51a87d3085a 0x202c1a3843f189e)) (q (w 0x22c37486850dd6 0x1d5c0d989549677 0x1dda4aac25104ea 0x10fc620407580ea) (w 0x31ce1e38c409757 0x5f2492ccbd1249 0x29bc3cf4c7783c2 0x1d8e3b187510f2e))) (q (q (w 0x2b0a3cfc08b1ab9 0x34bc3c34a6f94fa 0x328e3c487490f1a 0x1d7c3a68c4b0f25) (w 0x33260c38c50997b 0x2cee6648b3b0ea5 0x1d743a580f31841 0x18cc3b18cbd1676)) (q (w 0x1d8e37485cb0bda 0x1e1c3ad85ed1895 0x1d8c37487490f1a 0x17142278a548ec7) (w 0x134c4fe4b3b948e 0x1ba445d82890e9a 0x27f4144874a93fb 0x1ba445d865e93fb))))) (q (q (q (q (w 0x14044fe87510f2e 0x1d324fec7411676 0x34bc3aa42898512 0x312e3cd87410512) (w 0x1ea43cb843f1295 0x1d44fe8c4b0ea2 0xbb41b087628ea3 0x1d043a882c105e6)) (q (w 0x17b4628475180ea 0x1d4465147638dd2 0x184c30247518e82 0x2cec28084e50d5e) (w 0x1eac3d1818709a6 0x2e1417987550f36 0x1d463a080750ea2 0x5f23d4c11d02ad))) (q (q (w 0x331c561494b83d2 0xd0401183b70776 0x5fc27f8b350b6a 0x22c0fe82010426) (w 0xa246a687430366 0x172c37586331016 0x13743a080750b9a 0x2b8403a40238ea2)) (q (w 0x2b92011c0230513 0x8c69849fd8116 0x12743d340238e82 0x1d4426e85d7170a) (w 0x1872011c7910046 0x10fc2db449d86f2 0x1d4604587a88c3b 0x3102561c75f0e5a)))) (q (q (q (w 0x184c699843f14de 0x26ea537c08b0b96 0x16944b649bb823a 0x27dc0be496d974a) (w 0x28f4120896d09b2 0xa742c9496d85e6 0x312e0be8b3b8522 0x1d94399811d110d)) (q (w 0x32f65df87ce9947 0x25162e586131289 0x2f3c10085071379 0x55c1a0860f1036) (w 0x2efc045811d1306 0x57c0b487350e12 0x1d9c3d181b312da 0x1d42e68397170a))) (q (q (w 0x252a4b6c0230e82 0x26f603a8a3d0632 0x28e05480a30755 0x28c08580e313bd) (w 0x28ec255847708de 0x171c2ca843507ce 0x1694148829b13e2 0x152401189bd063e)) (q (w 0x1d41798a3d03d2 0x175c3d3402392da 0x11be18d817c8147 0x25922a4cadb00e9) (w 0x46c0d9893d18e6 0x184c5618ca3087e 0x1d0437385cb0c82 0x28c01185490146)))))) (q (q (q (q (q (w 0x6cc3ce402392da 0x28c4a245498ec2 0x26f63f68766928b 0x25b401181691289) (w 0x1f9a011c28900ea 0x22c4dd428981e6 0x8e0118790928b 0x46e3a083d70235)) (q (w 0x46a1ebc1691425 0xcd40af87a30116 0x1d0403a802305ce 0x94447c82fc8237) (w 0x1cd416e81b3023a 0x46c5c287a30ece 0x1d0419a815f0116 0x46e03a802305ce))) (q (q (w 0x226c0bf80e318b5 0x84c3a0833119de 0x46c12083d702fa 0x46e03a802305ce) (w 0x1d82450c1b31141 0x22843b348f995fa 0xaec15e825102fe 0x1e8c04580a31906)) (q (w 0x46c03a802305ce 0x8e03a8ae10e82 0x46e0af89ef0e51 0x157a011c0230f21) (w 0x157e5c2875517ca 0x1d43a083d71a8d 0x25b45df855e92db 0x2b6c18f829d0426)))) (q (q (q (w 0x7a43a083d70116 0x7fa2afc075066a 0x206c18082ff193a 0x2644305860f0c82) (w 0x1bfc18c8729023a 0x157c3a4875b02fa 0x7a43a083d70116 0x157e03a83350426)) (q (w 0x30c24b6c08b176d 0x32dc30549bb8fca 0x25b6051896c93bf 0xf1c3a789651441) (w 0x5f418c80a312da 0x1d43a0833503d2 0x220a2afc7910abe 0x25b62e685411ac6))) (q (q (w 0x25b45348507179d 0xa0c2fd4a218b9a 0x340d383570072 0x7f40ff817d03b6) (w 0x84c120809b013a 0x183c2fe881b1442 0x1cd408e81571306 0x2e143b38709177e)) (q (w 0x57c0118101072e 0x1d042af81690116 0x2ea43a1400d80ea 0x34051879e8073) (w 0x1d43a0855f02d2 0x69e0d58300801b 0x135c3c3834b09d1 0xc7c3528b3b09aa))))) (q (q (q (q (w 0x8744b688db0bd6 0x32743c681ff0426 0x22940d881ad04a6 0x1d2428a830105fe) (w 0x158a0edc6ff0eb6 0x1e1c29a8b530a02 0x5fc0c383410a5e 0x7fc4c183730356)) (q (w 0x1cec59189c303fa 0x220440d81db0f16 0x183430786411176 0x1bfc08d811d0c16) (w 0x343a4875b0e52 0x157c0af81690116 0x1d43a080230b9a 0x46e176846e801b))) (q (q (w 0xdcc0edc08b1361 0x224c09888830776 0x29ba08dc5cd0236 0x2e1408d82f3170a) (w 0x8c006874105e6 0xf8208dc79100ea 0x2c4055839b007e 0x11dc19d89ac8263)) (q (w 0x2d4c1c483e109b6 0x9ec05a8b890736 0x14013801d0052 0x246c098805d012e) (w 0x5f40f881ef1106 0xbb401185cd02d2 0x1d400682f30236 0xd5e49581da8263)))) (q (q (q (w 0x32d437f439790b6 0xdcc1cb875b0e52 0x17340be831b1106 0x8c098885b0e82) (w 0x34179811b05da 0xd5c3a0413180ea 0x1e2c59189b086af 0xdcc045885b06ae)) (q (w 0xbb45d7824b19b2 0x3408d874105e6 0x8c2e6813100ea 0x46e3e28606801b) (w 0x3603a8ae10019 0xa444a5896d02f9 0x46e08d81588263 0xcd416e8b8510f5))) (q (q (w 0xaec07187410116 0x3417383d70262 0x5fc62e80750046 0x4c415d82b901c6) (w 0x343a082e707ae 0x1d02098c0750046 0xb76071821318b6 0xd5e0ff87e902b5)) (q (w 0xa440bf82dd0575 0x34173817d19de 0x46a16ec1e900ea 0xaec0718109132a) (w 0x22c173829d0522 0x46e051874102d2 0xaec4c980f50011 0xaf40b98af2872f)))))))) (q (q (q (q (q (q (q (w 0x1be408e86f282e7 0x13a64b2822507c3 0xed22afc08b0cf1 0x5fc2af84e91022) (w 0x25441b9839702e6 0x5f40f881e31106 0x4c42e6892b0236 0xcd40b4808b02be)) (q (w 0xb9c255874105ba 0x1e4403a8023001a 0x118a006c07515c2 0x1f3a011c44101ce) (w 0x2594498407587a2 0x4c61a387948237 0x5ce3c1812b0ec9 0xb7655981e71415))) (q (q (w 0x118e2568b590f95 0x7cc00688a30e3d 0x5622afc7e5095a 0x5fc5f3456380fa) (w 0x181e220871e8bf7 0x1bc22b1c0e70ac5 0x19e60ab88f100fa 0x40a39dc9fd0e69)) (q (w 0x33bc5cc4037806e 0x1e3618b87248207 0x1a360ab868d1569 0x1ba449886851399) (w 0x22c4958d0a8f3f 0x167e206859e8f8b 0xed23f4c02511c1 0x71c29848119196)))) (q (q (q (w 0x14c60f780ae838f 0x1e12465c9bd0f09 0x21ea4a8c7670256 0xa44140496d80fa) (w 0x26c62af895e935b 0x1e8a4e1c2e11795 0x356a4e6c7670366 0x342a4fec2e90622)) (q (w 0x254a505c08b078e 0x1f52510c2e919c6 0xf3c2cf4a6f8a06 0x1f2c47b86d5079a) (w 0x167e28185f51882 0x157c4cf8a110f4d 0x1c8c08f87589587 0x23d607a88f48e47))) (q (q (w 0x33ea57ec5071715 0x2e2c2e78b1f09de 0x13be2af8ac3086a 0x2b0a5acc8b90e3d) (w 0x2c6a277c4ef1a12 0x2c6e1128ac38d86 0x1d421a8b8b0a02 0x157c378895f0e36)) (q (w 0x13a462b40759172 0x184c15e815702fe 0x1f1434f80e30c66 0x22c56d84e9896e) (w 0x2e8c25a47c59256 0x71c30480610d32 0x38c07b8af3176a 0x2dc469f836f0222))))) (q (q (q (q (w 0x254c0be850f171e 0x294c2e3892b095a 0x1f1421a8b8b15b6 0x1d40f9855f12be) (w 0x7cc4af8a2109de 0x254a03ac4ef0abe 0x8fc56d831f0522 0x1d438f8169147a)) (q (w 0x1d627788b903e6 0x140c1e882250acd 0x4444af871a8223 0x1bc438b85f50d82) (w 0x44645c855f0e3a 0x57c4d881f313e1 0x44627780750222 0x26c4045892b09d1))) (q (q (w 0x1d468441118222 0x2ebc19a40758222 0xc7a088c1690632 0x7cc08888e519b6) (w 0x1d45ac816909de 0x254c5e68b9880eb 0x71e4a982910223 0x1d627781f300ea)) (q (w 0xf4637c88b10e05 0x254c274c26d02f9 0x2ab41e847c583e6 0x1e6c03a87e30cf6) (w 0x13bc0f9895304a2 0xcd40f487c480eb 0x2d64277807502d2 0x13bc0f981c680eb)))) (q (q (q (w 0xb9c38f407580ea 0x2c5a03ac8b900ea 0x13be30783d19016 0x1f1648e87b90e4d) (w 0x2baa03acae100e9 0x24ac3e748b180fa 0x10408948b9887e 0x2c41b480429363)) (q (w 0x7463143698156 0x22de0f988b69443 0xb72556c5551565 0x176464542dd8aaa) (w 0x2bae2e68d0c9567 0x1f824b7c55512dd 0x156466f47e18bb2 0x2d9e2e68b6696e3))) (q (q (w 0x32ba44dc2971135 0x5746444b8f8676 0x2a8e1748aa29733 0x293249dc5d31275) (w 0x79c0be4a4d86ca 0x184c45187149747 0x1d43c84ba98b96 0x1c2c03e89f4976f)) (q (w 0x22c43449f58de6 0x2f36222871e9797 0x315e5db816d16b1 0x474623896d0df1) (w 0x1f8c2f8867913ea 0x25b6073891c8cf3 0xdac26688ff08b9 0x1f5247fc4cd0af6)))))) (q (q (q (q (q (w 0x1f457249f597be 0x317638487850e6a 0x7cc631c2e713e1 0x1d9c35f878498e7) (w 0x315c63946bf8e3e 0x12145554c7396b2 0xfb43b387351966 0x1b9c4278adb0f0a)) (q (w 0x2b845ac879118e6 0x2ea2639c7ab00ea 0x1f6450e4ba980ea 0x247439a47d98996) (w 0x1d9c0be80e70632 0x1f8c2f881e90e3e 0x1d9c4b687349913 0x235c0be831b0e3e))) (q (q (w 0x2b843f185f11912 0x24442664c8998ae 0x125424b8b631917 0x7cc5db8c631966) (w 0x318e62b8c8918e6 0x1ca407185f11239 0x1d6c18c889b0fc6 0x7a41eb8ae102fa)) (q (w 0x287a639c2e7066a 0x287a644c4c9089a 0x4542268c5d117a 0xa6c44d80f70082) (w 0x17c45cf83d7063e 0xcd40f48adf0fc6 0x2d64173807518e6 0x7a434a8c5718c6)))) (q (q (q (w 0x315c5ac82e7066a 0x2d660f48ade8537 0xa4414e8cff0b89 0xd1c3bd4c6385d2) (w 0x2c5a639c431151a 0x11144fa4c9d8776 0x32be1e58b169947 0x32de109832d1aad)) (q (w 0x2c7a663c3111785 0xcd466382e7188e 0x1cd2664cc57196e 0xc6c4e6871f1212) (w 0xb9c6638cc91786 0x333e62b8cb7066a 0x1c7a66dc4450fa9 0xcd417382c11946))) (q (q (w 0x25a462b8cb70f5a 0x1322651c7a7199e 0x2b1626c8ac5082a 0x1c0c677817f1605) (w 0x206c58581b302fa 0x7a410986eb0b96 0xcd41228c57066a 0x33246518c5712be)) (q (w 0x23fc56288de9607 0xa6c4af8bc303e2 0xcb41738ca318ae 0x267c03a87911606) (w 0x15643a0429b9946 0x47c0a9432d8b9e 0x2b16139800891ff 0x2c0e0ca855909f1))))) (q (q (q (q (w 0x1c7a585c43f0eb5 0x1f8c2f8873512da 0x4744984c578ece 0x1d9439980e71947) (w 0x2e0c3844cb78e3a 0x1e425c1c5030bea 0x315c0b488b99172 0x33263d68ae115b6)) (q (w 0x1d0262bcae118ad 0x5b462b4ccf96e2 0x1f4a664ccc902ce 0x337e3d1879b179e) (w 0x1d9c08e8bcf123d 0x10248fc7350e3e 0x324c3a04ca19942 0x3326664829b19c3))) (q (q (w 0x2a5a66fccdf0f55 0x2a5e384871f179e 0x1eb2673c71f088a 0x1eb245cc2391172) (w 0x14aa67dc7a713ea 0x2e3467d4cff8aae 0x6542ac820a99f7 0xb0417381e319f6)) (q (w 0x22e446b8335063e 0xa6c3a08ae115b6 0xc3c41f48b99992 0x331c19a4cfb8536) (w 0x20f2663ccc919f6 0x1d0462b8cfb8632 0x2e0c08d4c578536 0x13345ce81148237)))) (q (q (q (w 0x46c43c89309707 0x84c18f889b01c6 0x219c56d82330472 0x315c14d8cc70e82) (w 0x38c651411b9992 0x5f418c889b0e66 0x315c080811b13b2 0xc8c15082390466)) (q (w 0x1d0445c84ad1992 0x1e9a080c29b198e 0x226e5e6811b93ea 0x32da45cc5f112d9) (w 0x331c0be831b1136 0xcd417382c111ae 0x1d045d08cc90202 0x235c0be41018536))) (q (q (w 0x27663a0823b1137 0x27641208bd10e81 0x40614d8cc90202 0x1d7438b896d0e55) (w 0x27d621f87908537 0x184c48e811d19c9 0x1c225cec5cb0be6 0x7041064bcd80fe)) (q (w 0x328e08e82fe98af 0x234608e808b11a1 0x1d463b387510e69 0x24a265bcd530ecd) (w 0x7c44494cc7882a 0x339626986389993 0x30125b7cb6f0415 0x2c2c3b248ff91fe))))))) (q (q (q (q (q (q (w 0x301603f87069617 0x20f2395c91d0e55 0x65415c8b7104d2 0x31d60468c749a13) (w 0x79610681e506d1 0x9d449c84d91249 0x24e60cf88e0924b 0x294607a819f14a1)) (q (w 0x10343368a7b0f6d 0xf341e7879b11ee 0x46c62087cb05a6 0x46e3d381010eee) (w 0xf3615f80cf1461 0x1d0208dc43f0235 0xb64655440d8752 0x1dbc362876891ef))) (q (q (w 0x32ae03c8c8294f7 0x342e23e83e712b5 0x1b460bc80110da1 0x5f208dc11b0f59) (w 0x9dc52e4d0d8506 0x31d62ab8c7494bb 0x199a5a1cb430dc9 0x2a3c07880ed068a)) (q (w 0x1a243d58345951a 0x1a6c2598489090e 0xd443334d118fc6 0x2a3454780f101da) (w 0x31043448d110f2e 0x1a6c2598489090e 0x2494023843f0fc6 0xb04458469b8f0a)))) (q (q (q (w 0x2b2a0a4c2210292 0x16741314797811a 0x2dc527858906a2 0x2426983ed085a) (w 0x12243d187ab0f36 0x1a243e58c41090e 0x10fc37486cb0fc6 0x257c34d82fb0542)) (q (w 0x274c3bb42638236 0x324c4af81d28b3b 0x98c13a830d03c6 0x1c4a0e9c69b0236) (w 0x246498a5111ee 0x40434d81d30ed2 0x119449e41d38236 0x1e8c3cd84d30a42))) (q (q (w 0x1acc3b389cd0f56 0x281a131c7cb0dce 0x10c4217835108c2 0x1a6e4aa876e88c3) (w 0x74c3b38cf30e81 0x74c649811a83a7 0x33c4b141d38f0a 0x1b9624286e49163)) (q (w 0x274c160819f0579 0x38c2168b3911ef 0x4043f18689085e 0x74c21f847d07ce) (w 0x74e08d8c930dca 0x118a372c1371685 0x10fc231c0090266 0x1b960e986e503a6))))) (q (q (q (q (w 0x1d0421f82630f09 0x1e5c65e42638dca 0x24960bf8cde8dcb 0x98c2a980590422) (w 0x98e0e9805f0236 0x16741608925056d 0x98c00480c50196 0x22131c1d30202)) (q (w 0x24f215bc13d027e 0x1d022cec767139a 0x45c02f859d0dca 0x249603c8cb68dcb) (w 0x24f410981ab041a 0x1d9c2f887770f6e 0x16743a085530fc6 0x45c3728009026a))) (q (q (w 0x404131843f056e 0x118a131c1d30236 0x153c21f84db114e 0xade0e982630236) (w 0x229c15b813d0011 0x98c2a784db03a6 0xfb466542b78236 0x121c3cd87ab068a)) (q (w 0x1a441ca81570f0a 0x1f2c3e785f10d12 0x10fc0e981170fc6 0x8c40418cb6868b) (w 0xb5c2fb81790c6a 0xc9c04c81d9050a 0x2efc49e87b70c9e 0x1d9c32d85f10eee)))) (q (q (q (w 0x4d42fa87e30f9e 0x229c08b8009016e 0xadc1a2843f09b6 0x157408082630a9e) (w 0x1a6a09ac1d30236 0x11c23080e311ee 0x353c26c8009191a 0x1bac4058685022e)) (q (w 0x1ba43c287cb0f9e 0x1872023c43f0e82 0x3342cb859b0fae 0x136402380cb018a) (w 0x74c08d81011926 0x32c5ed4047826a 0x38c21f879e8463 0x74c479893908ea))) (q (q (w 0x11e09a804709b2 0x74c21f86e50011 0x136411880470236 0x46c64981d3026a) (w 0x11c4af811a808f 0x4d62698ad6808f 0x126c058803f1871 0x1e5c036808d111e)) (q (w 0xfc456c40b1847a 0x98e0e4830c83a7 0xade41e883302f9 0x242a1a2c4351735) (w 0x1d0a230c33d07ea 0x1d3a231c74d110e 0x224a23ac6f71566 0x118224dc3351112)))))) (q (q (q (q (q (w 0x222c3a244619192 0x18762e887a68b3b 0x18d63d18ab50f09 0x1bf234dcbc10aed) (w 0x1b966a2887b00fe 0x22c44388131861 0x16944ba479f985e 0x20ae0c3882a8faf)) (q (w 0x336436ec3a10db9 0xf6c2664833873a 0x170c27585909113 0x223e2ab874089d7) (w 0x253230ec61d0f59 0x207c0aa48f787b6 0x179616985e4903f 0x2222485c0e50c5d))) (q (q (w 0x39464c488982de 0x1eb42ea8776929b 0x1e8c652873a92ab 0x245c3d149638e6a) (w 0x47c53049178e6a 0x281e38e87330ea6 0x22528c197158d 0x1dda530c1370266)) (q (w 0x140c23a4a099412 0x1e540c3874e9567 0x1dc4258876a958f 0x28e05187908963) (w 0x1be2419c54f1065 0x8bc3dd4acb80fe 0xa5c15d47bb80fe 0x304256cc17d17ee)))) (q (q (q (w 0x17346094b43804a 0x2f0610687409737 0x1322535c2ef14d5 0x5b41798455153e) (w 0x309461388cc97b7 0x14fc26c850717ca 0x253c35748cd8a8a 0x1db4271818701d2)) (q (w 0x253e59c87110e8a 0x1e6c07482c90d55 0x253c38f8bcf0eaa 0x10d468b8a968d57) (w 0x8f454b494f88aa 0x253c13686ab0e82 0x13441288455086a 0xeac02a852e8d57))) (q (q (w 0x2540188009070a 0x9b4138819d0126 0x8ec120804502fa 0x14041a686ab048a) (w 0x15dc4c7857309b2 0x237c45f8b55119a 0x115422885950b22 0x1e6c31d842c8063)) (q (w 0x2b4c2808045979e 0x156268843509b2 0x146c1bc8cf10f09 0x3a421786870d6e) (w 0x309c3d1871f0eaa 0x2f9426b85350a8a 0x237c45f8055131e 0xf9c22a843509a2))))) (q (q (q (q (w 0x263433440558062 0x2074217409580aa 0xd3630988a2833b 0x1c7c5e7842d0d16) (w 0x18ee417842c870b 0x1aae30983470535 0x5fc45083470f25 0x10bc0718c47057a)) (q (w 0x18ee31d86ab0d16 0x2542a983850e81 0xc41f380551496 0x187c018c455086a) (w 0x154446f88bf10ea 0x5f202ac0310b76 0x22fc04ac5730a8a 0x2f3c5e5438591be))) (q (q (w 0x1d04355c71f0a8b 0x10d402a83850aa6 0xc42dd85a508aa 0x15646f84ce8063) (w 0x19a21c2c241146d 0x1f5c0be481d8c3e 0x7b430f85c28faf 0x187e5c78b130a1a)) (q (w 0x173430f8095067d 0x61c3da4095898e 0x1d044a9808b0eaa 0x162c51b8213046e) (w 0x16942e684d102fa 0x7a451b47b58f36 0x141c2de87b5103a 0x12a42d280950a02)))) (q (q (q (w 0xc446f84c70b9a 0xd1c35483b8812b 0x31241f384328d53 0x309c14782f10b2a) (w 0x22c35447b582fa 0x8dc66c874106e6 0x138c35686890f6a 0x136429f8577068e)) (q (w 0x19a43cd850109a2 0x2544ba85c30b8e 0x12a42e6861f067e 0xc601888df098e) (w 0x1aa43da87f91a55 0x1ab434483730712 0x2561a384d109c6 0x21d62a08cd90aed))) (q (q (w 0x1ab434480950f6a 0x173426884d909c6 0xbac38f4095868e 0x233607980e70eaa) (w 0x2ed44a7c0791a3d 0x10cc345861302b2 0xa3c1f3817d119a 0xd1c04a85930b22)) (q (w 0x131c25485cd0f36 0x170c28089cf067a 0xc422585a30b8e 0x5643dc8aca8b27) (w 0x170c2b485ce946f 0xc422585a30b26 0x184c51b4a4b8f56 0x164426884e30d5e)))))))))) (q (q (q (q (q (q (w 0x28de2d185c30a02 0x22c589c17f1a31 0x1f4458b84e700f2 0x2d561a383bb1016) (w 0x944635896b0ea9 0x10cc1f38595146e 0x23345aa86430d0e 0xd1c52584a90f0a)) (q (w 0xf7c2b485710f36 0x171c28082c10b26 0x168c4e7844b0b86 0x171a018c7ab0062) (w 0x129c20a85a3012a 0x136441987b4812b 0x169419e85c70cd2 0x1d0220ac83302fa))) (q (q (w 0x34a411b861318ba 0x136448b881d0d26 0x299420a44a78f0a 0xe7436e84a70a52) (w 0x121404a833d074e 0x2563cd83470b9a 0x170c2b985a30a09 0x14042838094882b)) (q (w 0x12e430f8abd082a 0x1eac2e684a90976 0x10562e780958062 0x153c2a989630e81) (w 0x2af43c28485082a 0x2e541dc44158062 0x228c045860f1016 0x154c3cd8741068e)))) (q (q (q (w 0x1c7c30f854f0aa2 0x133420a8b5702c2 0x1e1404a80310f56 0x1d044b18784882b) (w 0x2af42e7854f0aa6 0x1054242809508a2 0x15143a044158062 0x245c5aa868e894f)) (q (w 0x14042b4857112be 0x168c4e785c30f36 0xf6426188df157a 0x12143d58785082a) (w 0x10ca04ac0950062 0x7c40be44159042 0x130c0f4857a8987 0x14342e185a502fa))) (q (q (w 0x254464845107b2 0x22f2018c0310f56 0x290c464409588a2 0x1416018857d012a) (w 0x2de4263833d12f1 0x2ed22a2c4a90a9e 0xcc42bd45938be2 0x254c128863a8c3f)) (q (w 0x1d04624842b13fa 0x118c452873e8c77 0x45c477895315c2 0x1a1421783e711da) (w 0x564305860d0c82 0x10c2231c7410c76 0x27f40e3463b905e 0x3124231863a838f))))) (q (q (q (q (w 0x187c2e0857d038e 0xf4c3ec81670116 0xff41b9839f0706 0x151421a844b143a) (w 0x154c5ed87410a0a 0xc42be854f0aa2 0x4420e3c98d0952 0x2bf44ca8953052a)) (q (w 0x6845ea411185d2 0x150426e89708707 0x2d2c45f8a6b02fa 0x141c5b985790746) (w 0x2b8462143fd971e 0x684013820d03c6 0x2b840ea444b87fa 0x112c02d820b03c6))) (q (q (w 0xf4c2b589848897 0x141625f85c688c7 0x59c18f829d12be 0x15f422581cb066a) (w 0x32a4106461f8062 0x274430f863b9662 0x187e018857d07fa 0x112c30f81c10c75)) (q (w 0xff6018857d07fa 0x2dcc2ba84db08c5 0x2c5c3bd444b8aee 0x10d4088446398ca) (w 0x187e219842d1892 0x4ac30f88b30d15 0x7cc2be83ed0ece 0xdcc2a0852e8c3f)))) (q (q (q (w 0x2424252877d0356 0x1c4c3ac879f023a 0x22c5e7861f0e4e 0x2f1230fc36102fa) (w 0x2f5c04880070502 0x5f418883fd115e 0x59c30f87410476 0x15f40e3816f02da)) (q (w 0xa742828c9287fb 0x2bf4088855307fa 0x44617480310afa 0x10d425f899f18e5) (w 0x1a1445287470222 0x39c305860d0c82 0x30bc393871312da 0x71c0b3816d0062))) (q (q (w 0x44425f899e87fb 0x5543dc8c448223 0x25d44f184f68c3f 0x2a3421984350682) (w 0x182c30686c90d0a 0x141c0888c490c3e 0xfb40b3816d0aa2 0x2f3c21941118062)) (q (w 0x187c30686850c77 0x59c01883ed0222 0x71c1fe87588223 0x444073871e87fb) (w 0x446570816d07fa 0x1c241fec07f195d 0x2f3c271468f9016 0x1b760bf883a8d27)))))) (q (w 0x1c9e56984dd1491 0x1cfe1608213199d 0x1e7e1098225199d 0xca462a873f064d) (w 0xb945cb85c68e7f 0x2cd40e084dc8f6b 0x156411a8a510416 0xfb3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,123160269013145),(13,127242025229758921382625287),(17,70375254482969),(24,136905372737650),(27,46528334626506628647457288874960748550),(28,837769596718465051),(34,1035885095477248082),(35,614087780911355058662230925409),(42,8892344074404938547360),(45,1071953480082833547),(58,869295341987176495),(59,544755278406032920444406988938),(65,222654258888719),(73,11678122127),(74,1121520017106231513),(81,16107962497),(88,4888602985113667842125120987603083),(107,534845714274322056791045767302),(108,55617266144289887205113992),(112,116560246309013),(117,213858702778378),(125,8966198612941531087050),(126,8929066404873044705419),(128,1117014766332076160),(129,1089973376754573478),(136,1121528813467476129),(140,66526963572791),(141,74962256289212361784426593),(152,131956831289415),(154,13355960682153648021546),(160,102265051635847),(163,15200693613226860339217),(164,824229104915439633),(169,188567989174286),(185,1117012566838542363),(188,222104838832168),(198,16322417233370934451429382),(206,3246996282932342439958),(211,172634801659930),(219,17531121683048928624328710),(226,1085496717980688557),(227,1121528813467689153),(233,4243124977508542398470),(237,70374113493039),(239,7464226349789387355817909219360840),(242,4827649293459813917005253190992006),(252,130845172359183),(269,6491118844266153752437046743785486),(280,133605830647955),(305,842270998598467723),(306,777460801234050365134383431720),(307,34456525915544701768908806),(316,1094477525197996179),(323,112443752355270242096283730),(324,70372502724658),(325,1819518574713471015),(329,8781492448984833335435),(333,10552573540341210349670),(340,11437499272096421175334),(347,8781519472781620789387),(360,1441222253865246745),(366,1094503917571096749),(385,576493191252230170),(388,544988885588336687),(389,9187577560622870315190),(393,10536615994),(406,15503966254),(411,222656742391880),(418,1013431976713723985),(422,29058523161),(426,891425031574052344718489354278),(427,1771099121151069306894),(432,12953542836),(436,53198639705774138227523718),(442,409873200857022470),(449,71939572589096243238666374),(450,75264524673627467636285613),(453,128656887865482),(459,828762948696744074),(460,183632065593358),(466,9150639005139001606187),(468,7583834159),(486,8929174493463661822102),(488,233653133770766),(491,1085473625417654417),(494,75263602219316446341030067),(496,837755302261776400),(500,3357681261970483920902),(510,183626025984017),(515,112443752355270242096021554),(518,11677868097),(522,157785422086166),(523,133605831123122),(525,8892402621749917253808),(527,1049461873043996824),(549,5050919227134842404555130045939888),(555,19194306615),(560,73450877631247195081187528),(561,12323479010009252757518),(563,34760565385583355289632859),(567,12953485469),(568,8781438404139701903502),(569,1080994768225058986),(570,111230030661435568656228406),(583,1837521980522823709),(584,70374851469341),(585,3431499767861029175324),(589,614076597019353569527541760152),(590,508965587872096273),(591,75264524615086170910752925),(592,9187491980683265704093),(593,8781492448434943303822),(594,40686628061198),(595,126455514857497),(600,8855446067256406769728),(609,1941684),(628,133602945163436),(629,75264635376620353927921863),(631,157786831454222),(632,128106460790951),(636,9150666055327894225062),(637,1089998668676251814),(642,9187577550726460014753),(644,596759038692839543301761269936),(655,1914089222441615402),(658,1076485117055426698),(664,7674638263315078430856),(667,279807396055062014498382626822),(669,8892389112049741201553),(674,75264524678138214894756056),(676,8855491099955487432747),(677,1085498367785369776),(687,122604137226287),(688,1071983720075436198),(689,157233317093393),(707,576524531696025650),(711,9187573052623585460403),(713,28790087702),(718,9150449851754151936057),(719,38690090853206458142302296),(720,8892344074404938121361),(725,1117026313418735794),(730,1040455773703159951),(731,576527280542253112),(741,3539072),(749,8670987650769452613770),(750,213856219643910),(751,4243016879570600378390),(752,216055242899462),(753,218254266155014),(754,14315218372491477352488),(755,222652312666118),(756,224851335921670),(757,224853617901608),(758,3449143),(759,38689795660247138023440432),(760,3514655),(761,3547451),(762,3383424),(763,216057524879400),(765,1094475876803190823),(766,3481873),(768,3449113),(769,3514649),(770,19193585711),(771,10201342041),(772,3383583),(776,7084252356219377246222),(777,3547423),(778,218256548134952),(779,220455571390504),(780,3187043),(781,1085496717980573866),(782,16644964481),(783,1288131758479073302),(784,73450951463264431780536494),(788,4722659243236857823246),(791,211692274780913678),(793,3547439),(794,1558374128561127450),(795,136355885252793),(796,1612355194636263522),(797,188031924060182),(798,216198623187353617),(800,3416379),(803,3547447),(806,55617339787114704177422384),(807,70372704010266),(811,1612345298024587311),(812,576510785586020422),(814,1121529912375025817),(815,1612345848115945519),(816,108208048306936699987705926),(817,3547457),(818,106113609965617),(819,3099395317538511470598),(820,1099011914909565140),(821,134156727763125),(822,224306009833544),(825,3383631),(826,190770636734478),(827,1508769654561849426),(828,6862891440534371434543),(829,3514703),(831,186368428949510),(832,3383639),(834,3449175),(836,3514711),(838,481935743770640398),(839,233655885504615),(840,3514715),(841,1612415117415997538),(842,12953419933),(843,1474731),(845,596759038655833440422230089894),(846,576519583088468048),(848,126455515504777),(852,468430992672636942),(853,126454038462511),(857,3416427),(859,3481963),(862,1058448728514674830),(863,157244794028184),(865,3022976),(866,1558304301049856026),(868,3416435),(869,3449203),(872,15717659162145441464860687),(873,1558308700170182715),(875,136903694680245),(876,2842752),(878,752127529204236302),(879,576522879072927791),(880,238052857880624),(881,70375254491216),(882,981863892194385942),(883,3408000),(884,3440768),(885,3473536),(886,70375657111634),(887,70374851321881),(890,864786795631353905),(902,1116992773347090489),(913,981886983817609243),(915,616567288468608689763004457177),(917,10552573523844911292438),(923,837769592356388891),(925,157240632500271),(926,1080959577744744497),(927,11806956639301940420673),(936,157242646298671),(945,70372502724646),(966,864793944402690076),(971,1085463728873414795),(975,8523224524998146662417),(980,157234122432526),(983,1504264404861722698),(984,14832836817),(985,21542158350),(986,1121515066753458342),(987,8590467120),(988,157236270161942),(989,4722875425365424259089),(990,1094503917638443206),(991,3383599),(992,13872496542763753201752),(993,1035947773545725979),(994,1288149350664855574),(995,23689609230),(996,4722911475602852986905),(997,70375254491224),(998,128102769434758),(999,70375254458448),(1000,3481959),(1001,4722884455657577693222),(1002,576527279736946744),(1003,9187573055923462799532),(1004,8929264559408224190609),(1005,576522881690370096),(1006,11142297321521979711530),(1007,828762948495417479),(1008,1441214007528063023),(1009,3506304),(1010,2351232),(1011,576491542320398358),(1012,8965959893569615552647),(1013,101167351095319),(1014,157236270161934),(1015,11142315338119512449038),(1016,9150666047628291735610),(1017,1094477525801844870),(1018,109962371203209),(1019,1062978716488294539),(1020,1085496714558021771),(1021,7084391996402779259034),(1022,9003105606937009922230),(1023,1013430877135569050),(1024,1121523865665077401),(1025,75263491412736369298186390),(1026,106115422953625),(1027,9187491964736656015496),(1028,32438948700174),(1029,3481935),(1030,70374113460238),(1031,8892344075504450085024),(1032,173178450690062),(1033,2580767),(1034,7121280983149728497820),(1035,166029477404714),(1036,8781690611216795689130),(1037,3481903),(1039,252231818252861462),(1041,48383209693210),(1042,30790016974874),(1043,10588949044705714552854),(1044,170979964272662),(1045,4722830383870988599310),(1046,576487143736918030),(1047,188571210792974),(1048,396360752371515406),(1050,1040432131183337622),(1051,1117015865104736310),(1052,70375254335510),(1053,216198623187353614),(1054,106114953126063),(1055,106114953125934),(1056,213310893555784),(1057,1121529912375050412),(1058,2176968032516785356826),(1059,2176963526167573512214),(1060,1094504467595583658),(1061,2892111),(1062,13651108582384392953911),(1063,3416411),(1064,4243215057748501282842),(1065,1094503917571162290),(1066,136904834941030),(1067,1292591923034980366),(1068,157785287868430),(1069,136355549806721),(1070,19193315345),(1071,2007212),(1072,136903694680236),(1073,1121520015226888345),(1074,43985162911758),(1075,1040437629077037231),(1076,48383209447438),(1077,576523980396781594),(1078,1044962120432017583),(1079,1040432130981970062),(1080,1089990969476669504),(1081,13208413754460270542886),(1082,8892402629445894619309),(1083,9150670558927857172656),(1084,1035930179346415643),(1085,8590114830),(1086,842274297670213779),(1087,1085498366644265136),(1088,3481969),(1089,130857655943341),(1090,131957301846188),(1091,1414189110826229786),(1092,8302034751047320739985),(1093,1116998270905163831),(1094,4280162589089502519322),(1095,16040943662),(1096,8486484158686758821927),(1097,102266997932188),(1098,102266796662930),(1099,1918659564040838266886),(1100,11142315338119445266446),(1101,106114684649632),(1102,824250001340702771),(1103,71939720181062681064751242),(1104,3947868971642804027406),(1105,19193520153),(1106,1414193508872806426),(1107,1071985919098314891),(1108,1071985919098216587),(1109,113643749955255696299327544),(1110,1071952929722843179),(1111,130853629173902),(1112,116010826260627),(1114,544751652587908354480348020884),(1115,1080969473349263407),(1116,235849203818521),(1117,3449191),(1118,1013431426891849928),(1119,136904298930380),(1120,119311240364231),(1121,7084387452663326171179),(1122,71939793995057819854397504),(1123,1121529363693240532),(1124,123709890977992),(1125,157244794028046),(1126,16711622679),(1127,9187577558973267247304),(1128,481917598943272989),(1129,8486326530506415587462),(1130,106115221422129),(1131,106115020226720),(1132,16040878255),(1133,17833685210871661313736710),(1134,16645005524),(1135,132506252378321),(1136,1094477526070509718),(1137,1094477526070542490),(1138,106115221528736),(1139,1013431976714641568),(1140,15033958529),(1141,14564253847),(1142,999919527894032538),(1144,19193348121),(1145,1094498968359362743),(1146,828762948898070675),(1147,8302034751047320412305),(1148,8855274904080005603375),(1149,100617461899414),(1150,8302034753246612430993),(1151,36574249204322996418953230),(1152,3357685765020355543046),(1153,1071983718934585510),(1154,1099011915513651410),(1155,157783878352922),(1156,32438411829273),(1157,2029353540382831616014),(1158,252231819058159630),(1159,9187564047074940551344),(1160,123709622419609),(1161,1085498363892015185),(1162,7626978365444732941555844298317849),(1164,8965941876972687024262),(1165,8707921672963121168558),(1166,157234122432534),(1167,1035930179346825313),(1168,596758433233548811791408177292),(1169,8590319642),(1170,157242646298767),(1171,193521630584924),(1172,1117026313418997970),(1173,131951059804241),(1174,2744448),(1175,70373710807054),(1176,8590147606),(1177,8590114833),(1178,1396217593001820182),(1179,544998782937538574),(1180,73450729886136376067539078),(1181,193522167455817),(1182,70372703944730),(1183,70374650331158),(1184,70375657111574),(1185,71939757254709658328088714),(1186,32438747480093),(1187,9187577559523492823249),(1188,8781717661405217898669),(1189,1474737),(1190,2176963521768721686542),(1191,130853493915663),(1192,14631256091),(1193,1035929081647349934),(1194,16644571265),(1195,16443138220),(1196,133605831098540),(1197,188023401283666),(1198,19193585690),(1199,16175161566),(1200,13208413754460270772294),(1202,1080966175620202523),(1203,1121529913046130869),(1204,15772475614),(1205,170428060852274),(1206,157234122432537),(1207,1094503917638443208),(1208,1071984270166999240),(1209,74962256325246109491986630),(1210,1121530463808970968),(1211,71939609680754869359984774),(1213,1090000317541212365),(1214,9187568551774012244148),(1215,1121529911972389045),(1216,1558296054712582203),(1217,43985162944529),(1218,8781713157805590659276),(1219,183625354707018),(1220,9003105606937009897652),(1221,98417969029258),(1223,1121528814205984976),(1224,19193348113),(1225,101167352135815),(1226,1121530462130938039),(1227,16645005533),(1228,1585320401054597185),(1229,19193339921),(1230,157236270129181),(1231,16175128798),(1232,1085496168560730313),(1233,66497229585940075653529739),(1234,224869321129994),(1235,9187573055923462774873),(1236,172629432950834),(1237,8590139409),(1238,133053390676114),(1239,1040432681274515591),(1240,534850550051387489403358281862),(1241,8892344075504718160017),(1242,1013431975707648145),(1243,70373106712624),(1244,4169374033859618373647),(1245,981870489264152590),(1246,157242645766158),(1247,43985431379985),(1248,4722911482202137485337),(1249,106115154485398),(1250,157236269916185),(1251,8597223194669492920498),(1252,8590385166),(1253,188030649040918),(1254,128655343083563),(1255,9187573055923462873301),(1256,136902151184556),(1257,8590467128),(1258,9150670557278186635437),(1259,1878051077896093722),(1260,1085473624612405294),(1261,14314966166514163875880),(1262,235851150409750),(1263,1292596318933803034),(1264,409873750612828178),(1266,188022394601497),(1267,70374851321870),(1268,4243237584543737929816),(1269,8590147601),(1270,710650429112027053534472577049),(1271,157234122432529),(1272,8855306451275415290000),(1273,70375657046030),(1274,15033376857),(1275,9187573055923462537397),(1276,8892402629447505019053),(1277,136903694680181),(1278,9187514482737074856110),(1279,1085498367919333552),(1280,8892402627796627103889),(1281,9150679564477508780242),(1282,1540414696908734471),(1283,86447346507247450219020379),(1284,16107700353),(1285,4722875442959757991958),(1286,183624683593798),(1287,15090940898555117887506),(1288,70376328274008),(1289,1085473625417711761),(1290,846851936420366504711676362828),(1291,71939794188743398882230475),(1292,8966180598543021744346),(1293,74962367014719950362837190),(1295,8892344075504718610592),(1296,14026924169),(1297,1071985919098462378),(1298,999920078253408331),(1299,1094477526137757862),(1300,172634801659954),(1301,121510733349021),(1302,32038452888361113923944458),(1303,8781695141208057626798),(1304,8929061901822569136274),(1305,106115422937267),(1306,188024206442515),(1308,1071984270166786147),(1309,136903761952921),(1310,1121502421899804825),(1311,1121529363693281496),(1312,9187568552323835470040),(1313,1121529364297220297),(1314,8892389116998885998797),(1315,1121523865061171353),(1318,136905439715529),(1319,576524531696156754),(1320,8781690607368437637255),(1321,1121529912375042229),(1322,16443654356),(1323,1540294301392265304),(1324,576523981134979160),(1325,8523413698176957669511),(1326,1094498968963309715),(1327,1085496168560664777),(1328,102814874558598),(1329,1121529911972421813),(1331,8966153550553824026798),(1332,75264524673638461141811372),(1333,1121515068766822581),(1334,9187564044322335940742),(1335,4722911480553876947000),(1336,1121529913448792245),(1337,1121530462131069129),(1338,1121528813870317752),(1339,1288079525166833686),(1340,19194372110),(1341,104580717454782197068726298),(1342,19193585678),(1343,238050374803478),(1344,1121529913046376658),(1345,157236270161975),(1346,109962371137673),(1347,1085498366040080557),(1348,1085498366040219821),(1349,1504251209178079246),(1350,1540294300586934294),(1351,1540294300586934342),(1352,9187568543526937108682),(1353,74962367014719950362878150),(1354,1950089428668301334),(1355,126454038921304),(1356,56630217744401),(1357,1085498367650693293),(1358,1085498367650832557),(1359,1121529362955043000),(1360,134706416525492),(1361,9187568547373482696884),(1362,136904768422069),(1363,108211921663782136115421254),(1364,1657386792259428400),(1365,12765561280206010277917),(1366,1094503917571096746),(1367,116009685147786),(1368,3431499767311273361436),(1369,7464521000374109698301080084422710),(1370,1558304301117038618),(1371,224854087524358),(1372,136901614207129),(1373,222657211752454),(1374,123709890822301),(1375,1071983720074371111),(1376,102816485294234),(1377,576522881690107921),(1378,842273747645841542),(1379,8855473083357954695207),(1380,1071984270165958727),(1381,102264245534735),(1382,1094503917571219660),(1383,8892402596458196713614),(1384,119861331779730),(1385,9187564045425740357849),(1386,8892402596457726746766),(1387,1630361895557619754),(1388,102816619528342),(1389,1581213),(1390,1121529913046163637),(1391,12953542828),(1392,1581243),(1393,1085498367919390893),(1394,157236269916174),(1395,1414189110826254383),(1396,75264561576132710451806408),(1397,8228076619823022727303),(1398,9150670557827942441133),(1399,1008921229120831632),(1400,105565130203292),(1401,98416425255046),(1402,8966135548799832473746),(1403,8597218681173656813710),(1404,1040432681274695830),(1405,8892402627794479456427),(1407,13651113095329869160503),(1408,4280162589088898326542),(1409,9150666051479267631279),(1410,72846451619420630209118346),(1411,164378196393990),(1412,1071983720074961031),(1413,1117015865373171770),(1414,1414162722278776874),(1415,15717511525130361974661126),(1416,13651113095330943262770),(1417,1071953477867257895),(1418,1071985919098724522),(1419,183625354706958),(1420,70729023428980979499384970),(1421,576522881690099729),(1422,131957033582809),(1423,8590319638),(1424,4722830383871055749134),(1425,1008885488952279121),(1426,188022394601527),(1427,6715407572583371096198),(1428,1504264404458881038),(1429,824256600088977543),(1430,183625354657806),(1431,1117026313418776754),(1432,1085464278964977830),(1433,102816283992218),(1434,1071983720075149446),(1435,8966189605742276296870),(1436,126456722677824),(1437,16309305525),(1438,8634076146023963771018),(1439,71937949244090909535092874),(1440,15772401839),(1441,8781474434036232544391),(1442,73146875099735434166681735),(1443,1099011915781652655),(1444,123159598211216),(1445,8892402627797768110256),(1446,1504261105521393734),(1447,1504261105521393678),(1448,8670987648018593210506),(1449,1058473471284658342),(1452,12953542833),(1453,8302034752146832097436),(1454,1013432525933666450),(1455,8781690634856295686279),(1456,6494042137350181625991),(1457,123709286916241),(1458,1071953480082710663),(1459,8228076619823022727334),(1460,1085496717980590253),(1461,1121530463741853880),(1462,8744797145060078903469),(1463,71939720181063231424790694),(1464,1040432681274704047),(1465,1121528814205984944),(1466,8634089657373206134988),(1467,9150670557826466250928),(1468,8892344075504718643412),(1469,131957033476281),(1470,13355929156955920621615),(1471,981901281160921287),(1472,56221839824645732097507474),(1473,4564091871487851935899350251733126),(1474,16644833409),(1475,1121502422369714342),(1476,136355549880529),(1477,1121523865061171383),(1478,136354475475033),(1480,196819561537574),(1481,131955691233424),(1482,15704219723),(1484,1013431972486389905),(1485,1004398935782244491),(1486,828762945340530717),(1487,8892344075503443116185),(1488,15503966383),(1489,15906275499),(1490,132504104632497),(1491,1080963972637270070),(1492,8265010640365477167151),(1493,8120967248),(1494,157233317101590),(1495,106114953126033),(1496,1013430323420307610),(1497,534850550051387489403224064134),(1498,19193520150),(1499,1008912431685042223),(1500,999919524135018579),(1501,616566985868155841590272065680),(1502,13208386729564038815782),(1503,9664471121),(1504,1071953479747092526),(1505,106115288719532),(1506,6789226075723660411014),(1507,1071953480081793039),(1508,119860794843274),(1510,1179663),(1511,1884231),(1512,9150670528687260426413),(1513,74962293209700666021634215),(1515,101167351849095),(1516,75264635363083714307678375),(1518,8781442908837834277003),(1519,136354877808745),(1520,71939794188743396533059756),(1521,9003105614086855344295),(1522,1121530463808970936),(1523,1094475876803190950),(1524,8855509141299683270826),(1525,9150639029324163661929),(1526,129666223386726824151810070),(1527,127008694296751),(1528,8892389086209204658342),(1529,128103306305670),(1530,1013430877135913114),(1531,102816619585708),(1532,224852074258438),(1533,1837517581335461913),(1534,235850747658262),(1535,842273747042017434),(1536,1094477526137757831),(1537,6899911046515666509959),(1538,136349106503695),(1539,842269349062525062),(1540,136903225057464),(1541,9187491977930661314694),(1542,1103498469489172659),(1543,8781492450084345192587),(1546,828762948696760467),(1547,999919527893614667),(1548,1040432681274720431),(1549,1121529363692978356),(1550,1013416031379914905),(1551,8781690634856765448326),(1552,11437499272096421175318),(1553,1515692),(1555,136901614297260),(1556,70374851567630),(1557,70374851567633),(1558,828762948898177171),(1559,119857236893723),(1560,1288149350664855566),(1561,3039519),(1562,8486484121854260568154),(1563,1008926170479853643),(1565,8892375605650314936494),(1566,9187564043226314096814),(1567,16175194158),(1569,589330187723269991831885373575),(1571,102264782405655),(1572,12215058455),(1573,16309305516),(1574,3800277003555106373646),(1575,183625354657839),(1576,170428060852262),(1577,1288061932712206361),(1579,8781708621766947348622),(1580,1441222253865263129),(1581,26391433494550),(1583,19194372143),(1584,4722659247634904170513),(1585,9187564022332707479729),(1586,12323479010000729931790),(1587,837769598330101899),(1588,66524816007216),(1589,1099011913835569335),(1590,1116998273120706712),(1591,6863017558368784269427),(1592,1071984270166999249),(1593,12618608894186114187286),(1594,1058442681200550027),(1595,12081045675),(1596,1094498966614499475),(1597,1914089222441812010),(1598,8781474434586323828871),(1599,213858971246598),(1600,1121530462734844057),(1601,10134487054),(1602,8892402629996791070865),(1603,8302034751044568981649),(1604,8892344075504718184601),(1605,8302034746649475285145),(1606,1094498968896159890),(1607,9187573055923462873297),(1608,1071953480082833423),(1609,16175055023),(1610,792729753094307879),(1611,173174826385422),(1612,265735469504053262),(1613,1121529912375124149),(1614,183632468434958),(1615,12415934529),(1616,8892402597006006100102),(1617,172627285393437),(1619,576522879072682001),(1620,126456052375695),(1621,10134610048),(1622,1013430877135978650),(1623,1504264404861067278),(1624,9187564039927511089312),(1625,1013431976714248337),(1626,70372703838225),(1627,157242646298638),(1628,157233853874183),(1629,70370489188366),(1631,767614100285683728870908674075),(1632,6288294751252320203342952284733454),(1633,75264524615086169770238112),(1634,9187491980683266064544),(1635,1117026313419071698),(1636,130304611655836),(1638,1085497268340654256),(1640,1121530462734917785),(1641,1292559484488859662),(1642,8966189605742276034694),(1643,8781713157803979694253),(1644,1071985917487882413),(1645,576527279736684569),(1646,72845455256526777952116878),(1648,16175054894),(1649,9187568551774012244147),(1650,13208413755560453562471),(1651,126454038921337),(1652,1121523314298642585),(1653,576519582752784426),(1654,4722884455657577725994),(1655,12282405030),(1658,157236270161967),(1659,58829979476015),(1660,9187491980684071370912),(1661,106114751783069),(1662,66498779112442267255906444),(1663,1062978719843737770),(1664,9597616150),(1665,19193585681),(1666,12550832285),(1667,1532061),(1668,8523265059598582079663),(1669,103371348922331846358655064),(1670,1409077),(1671,70373106638865),(1673,1292596321081557014),(1674,152283568488454),(1675,132503232192657),(1677,11677990934),(1678,1950129011758063633),(1679,130853494702126),(1680,16443654361),(1681,3320675157441081655311),(1682,136905372786861),(1685,1425423),(1686,842273747176202390),(1691,98414881103898),(1692,1080969470195408960),(1693,10134487087),(1694,183623811121199),(1695,134702188167317),(1696,1080983767806246939),(1697,200662080110598),(1698,70374851567638),(1700,3800389597394148646926),(1701,576519580135317530),(1703,576514084724908058),(1704,10469466139),(1708,8965959894120512241802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568572,get4 s2568572 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568572 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133240ec7b30651 0x122425a48218836 0x7041054833877a 0x23be2a98ace9167) (w 0x56248bc13b17fd 0x25e603e896399a6 0x2636001800701f1 0x278e20280c10ccd)) (q (w 0x199a0fdc1a503f5 0x243a05cc40f0172 0x263c0f6840f8aa2 0x198c319821a921f) (w 0x4343d880b48437 0x28de0038bdc943b 0x274a021c36d0085 0x175616c836d8baa))) (q (q (w 0xc32524ca8d0ed1 0x303a525c273018a 0x29962e68b9b0562 0x1daa567c19509fd) (w 0x2bc4593455f8abe 0x2d5617182ba95fb 0x10ca5abc41502b5 0x17b434282af157e)) (q (w 0x17342254abf8b9a 0x32a4105444b8952 0x2e5e006845a971f 0x209612e811d1049) (w 0x1c925e5c3ed08d9 0x7bc05a4bd5938a 0x34842e24bdb83d2 0x6d41f44bdd8b92)))) (q (q (q (w 0x1904427830108da 0x182c1a48343091a 0x1fc4c884a50d1a 0x25d21f4c379023e) (w 0x171a246c50715a6 0x295c2198435119a 0xfb4246879b179e 0x25542ec87a70062)) (q (w 0x1ddc47484a90f0a 0x1a362d3817c891b 0x14fc45f8a43067e 0x160c26885290a82) (w 0xde43d1848d0b36 0x1b24342846d06e6 0x1734305860d109e 0x1e9c01883ed0afa))) (q (q (w 0x12a43c289550bb2 0x43a246c77711d2 0x32040b582bb1a7e 0x1c7c3aa870908aa) (w 0x26744c880e3119a 0x1cd42468155138a 0x255447484a90f0a 0x5844018054891b)) (q (w 0x38c46680e70e3e 0xc42be8a43157a 0x1ddc2ec87a712aa 0x28e42c1405591d2) (w 0xd1c5e786c910aa 0x1c244c889830c16 0x17643d383bb07be 0x134442a84f6919b))))) (q (q (q (q (w 0x160c1a08347179e 0x182c03f86c916ae 0x133c0b281550e12 0x290c55e8055119a) (w 0xc41f6857d0b9a 0x1e144aa85d90f4e 0x12343bb88e90952 0x16ec2df8bdc8b07)) (q (w 0xc42be859b0b06 0x25543bb85d90f4e 0x344c478458391d2 0x10d422a871f01ce) (w 0x1c240b285a0919b 0x2af45e78b5700fe 0x2334521897500aa 0xfb42be848d0b06))) (q (q (w 0x25542ec87a70062 0x1ddc47484a90f0a 0x47c683873480ab 0x1e1402a812b0ece) (w 0x1c9a02ac8e90952 0x10d454b85070aa2 0x15f402a89b508aa 0x28244aa88bf0062)) (q (w 0x14a43d1448d91d2 0x136c280804509a6 0x263c2b983ed0f36 0x15f445e83a70f0a) (w 0xf4c22884350062 0x23a45048955117e 0xeac05381708b07 0x15426584550aee)))) (q (q (q (w 0x28244aa88bf07a6 0x2a443c240a791d2 0x14d429f87a313d2 0xc42be879b014e) (w 0x22fc2c1848d086a 0x29e4748a0912aa 0x15f405385070e4d 0x23a44aa8a090062)) (q (w 0x154c2a884a6814f 0x1c7c21a8a09014e 0x29e474895508aa 0x1c7c21a8553094d) (w 0x29c1cf898f08aa 0x255450488bf07a6 0x350c29e417191d2 0x14840ee804b0757))) (q (q (w 0x1a243598a050a36 0xfc435686a70cf6 0x140402284e30d52 0x1e8c26981710ae6) (w 0xe3421a855d0062 0x263c5e7879b06e6 0x22fc1e980a7073e 0x11647489551412)) (q (w 0x25ec3c2811f10a1 0xe7c4c7879b008a 0x123439a80a706e6 0xf4c21a80310afa) (w 0x23a45048955117e 0x29e0ff8740808b 0x23ba0b8c0550b9d 0x2d321c6c23715f6)))))) (q (q (q (q (q (w 0x1e141dd83ed0cee 0x170c2a284c70b36 0x1142be8055147e 0x15443cd84d3068e) (w 0xc40b8854f0f46 0xe7e47489551412 0x121446484670f09 0xe7c2808569098e)) (q (w 0x290c3cd87a309a6 0x1540b885510a9e 0x255450480310afa 0x2172022c04511d2) (w 0x20ea02ac07f10b2 0xa5c34b417181e6 0xaf2233c5c7073f 0x1c03b448d98be))) (q (q (w 0x129e386859c80ef 0x29f20cec25d0339 0x20c22a2c6310be2 0x39c02a45699672) (w 0x160e28389708ae7 0x11a22cec08b19c1 0xfb4219446987da 0x1f1430f87588b43)) (q (w 0x14a41cd89848c3f 0xd3c01486bc8cef 0x5f227ac4f506be 0x2b2454746a78382) (w 0x14042d785b3149e 0x1bac34488810ace 0x16be2e683ed0fc6 0x27922d9c63718d5)))) (q (q (q (w 0x22bc6254637888a 0x135c55685db00ba 0x1aa60e584a90b9a 0x11c2386c4510a1d) (w 0x30546ac44718382 0x10ac1dc472784ea 0x19aa215c67b02b6 0x2eb43a0466b853a)) (q (w 0x20c612e89a88f8b 0x5b4379899b0e15 0xec4219483b82de 0x13ea428c46d02b6) (w 0x5b447248598682 0x1143db48bd8956 0x15c4276820a919b 0x147e28f86ea91d3))) (q (q (w 0x25565cf8abd1911 0x17c44bdc0450fc5 0x263e14b8aa49307 0x1eca4cdc2ef14e1) (w 0x7e415647b38116 0x27a65c7820c93cb 0x1b7a13fc0cf04fd 0x114c47b4a058bb2)) (q (w 0x23de0b0895488a7 0x29d2151c2a306a9 0x147a1aacbe51542 0x3bc5fc451f86f2) (w 0x274a077c15702b2 0x11d43a24955808a 0x21c64388a7a88eb 0x1d1c3a683ed0d89))))) (q (q (q (q (w 0x23242098b748d8b 0x27bc3904a09867e 0x27be0b781670dee 0x2f4201804d0ccd) (w 0x1a446a78aab1302 0x1f8c2f881570022 0x1f2c1ac811d1262 0x6bc44b404d8dc6)) (q (w 0x55c180804b0022 0x19043f185f11262 0x10f433649818dce 0x22ac3a54a39886e) (w 0x2452455c7530ba2 0x19b248ac65b0daa 0x23221e1c3c3077e 0x8ac2f24a3f87b2))) (q (q (w 0x89e1948327044e 0x179c1ad86a3154d 0xfbc1bc837b06ea 0xd6e47280448457) (w 0x139a2f2c4d70bb5 0x25543b848e58312 0x1564584886e94af 0x844046824e94e3)) (q (w 0x13644794a7b80b6 0x72c5138195155e 0x10d43304a8f8392 0x134c37489411176) (w 0x1143734661868e 0x1d9416587569523 0x2a860bf882c952f 0x2a963bf812b0ec1)))) (q (q (q (w 0x2aae1748b590669 0xbfa409c8131945 0x11b2557c11d192e 0x54417f4ac987ce) (w 0x1f9c63f89da95a7 0x17cc46d8ad31262 0x276e19180450b96 0x12da466c3231199)) (q (w 0xac40cd484b9096 0x1745e44ad3804e 0x3cc20a8a7c95f7 0x2fcc57b80ae882b) (w 0x106e3d8841a95ef 0x32aa3d8cc8101f1 0xf725acca33008a 0x306c287833b06d6))) (q (q (w 0x5f21b5c26904ea 0x9a459883dd846e 0x84463b820e96eb 0x3e643180f8971f) (w 0x2d0a5eec0451a75 0x2b141348aeb18ee 0x346a575c2b30b9a 0x22dc40b4b43808a)) (q (w 0x17344428676902f 0x38c5758b42910b 0x1c7a575c26906c2 0x28c58f4bf39532) (w 0x1e4430386aa97f3 0x7160e2817c8d57 0x10ba5ffc92b0acd 0x1ba434287cb1772))))))) (q (q (q (q (q (q (w 0x26d40b28cf89773 0x9a44a549b5957a 0x16861a385a0981f 0x10342ac86610f35) (w 0x1e9c3d587770f46 0x9d4519804501c6 0x103657585cf0566 0x2d0a330ca490ee5)) (q (w 0x28cc20682b50d7a 0xacc0718ac517ae 0x173c2a98b42881b 0x2bac2068a3301c6) (w 0x1af60e48b74881b 0xd544fe8bdd0e81 0x9d420682b50d7a 0x1df23b9c2690566))) (q (q (w 0x1cb24fec7811622 0x27f408f87311622 0x27f64a087008e63 0xacc5ac886f06d5) (w 0x1d0420681c90ee6 0xdae2e68b348567 0x29263d382230eed 0xaca575cbdd0565)) (q (w 0xace3b980e317f2 0x103400180f915d5 0x1e2a07cc2b304e6 0x11ca159c92b1646) (w 0x1bc1b441cf839e 0xd540cf440d8006 0x274c2af4355857a 0x345c0f8857707be)))) (q (q (q (w 0x11416085cd02fa 0xc1aa82e90e82 0x24c13a826901f2 0x10942de8a9a8ee7) (w 0x22fc25484bb07fe 0x2a6e2e683d311be 0x2bbc038830700c9 0x2a6c0ba840d07c6)) (q (w 0x70c3b98a4d03d2 0xba468280df02fa 0xc1aa82eb04e6 0x196134827501f2) (w 0x1940f485cd150d 0x116a032c26902fa 0x303407085c70216 0x1c607c81771692))) (q (q (w 0x55c3988c650ef5 0x1f8c30986c90cf6 0x171c2cd85cb1522 0x1c41e988bf0952) (w 0x1e428685770776 0x306c02281f11942 0xc4411b87f911de 0x2b6468281950562)) (q (w 0x1940e487970d7a 0x3e4134827504a2 0x25f2032c0030b9a 0x2b645cd8a65032a) (w 0x1c607c826904ea 0x88c00684a91a81 0x228c10d81570e3e 0x184c3a080450116))))) (q (q (q (q (w 0x3e402285cb0eee 0x1c45fb83170622 0x228c388406580ca 0x37e2768c1a80e3) (w 0x3860068ba90e81 0x2d52085c1cb19fd 0x2e143f1417584da 0xc0428c87a282ef)) (q (w 0x47427283b51106 0x14041dd80a115de 0x15dc3b387350f36 0x1f9405189ff0aea) (w 0x82c03c817f032a 0xcd40f181f1115e 0x202c0bb82e90636 0x183c2f886411176))) (q (q (w 0x2b842e6860b0c1a 0x249445740a18466 0x284570831b0b9a 0x5de2818bfe8143) (w 0x17c40bb885d0e09 0x5de37587e31102 0x216c0bb89330e01 0x8ec10987910f5a)) (q (w 0x10fc4a041778472 0x1e6c3c887ad170a 0x247a0e1c9c301c6 0x2b840e189950212) (w 0xa7418c89c30f22 0x4244338b708213 0x38c0bb410985c2 0xa7443389c316d6)))) (q (q (q (w 0xb8408489d9066a 0x5f2084c0a103e6 0x1ca2050c1090142 0x22c073831b155e) (w 0x28400687150e82 0x37a084cae10eb6 0x221c3c4891b1092 0x47448e860b0c82)) (q (w 0xc6c39481e303e2 0x254c570875b0e82 0xaec07182b90142 0xba40be810904a2) (w 0x3469286aa81bf 0x28c0be80a10e82 0x2843a080df00ea 0x38c69b82ba81bf))) (q (q (w 0x5de12889a88213 0x228c3098b850b95 0x3438a874101be 0x2e1403a41c38142) (w 0x37c05087410386 0x70e26d8be081bf 0x382134c29d01bd 0x2f9435540e18142)) (q (w 0xb843a08269170a 0x384050800d01be 0x159a134c0a301bf 0x1c42139c0451492) (w 0x17c4193876917aa 0x1142fa87e30cb6 0xf8e11a874086ab 0xeda28ccc8f121d)))))) (q (q (q (q (q (w 0x1fc37b46bd8796 0x1dce17289f68e63 0x2cfa3cbc2eb1001 0x156459a80031612) (w 0x8e419a4801832a 0x237c22d485b82de 0x29d4207841d10fe 0x13a2443c55117ca)) (q (w 0xba419a810303d2 0x204c48e4103970e 0x1bcc2b1870a89d3 0x326c58e899a8ac7) (w 0x311c3d485629027 0x2e14080456382b2 0x4260848930923f 0x2e1c07cc0f90579))) (q (q (w 0x1f449b492585d2 0x1eb4384871f0f0a 0x1fa601387e8926f 0x238a4e1c1e31495) (w 0x1494479439f873e 0x1c52580c91386 0x9d41cf82ba8a4b 0x23642798938873f)) (q (w 0x149415f839f0462 0x12ca118c275000a 0x8f42bc44f3887e 0x3e607c82b88a4b) (w 0x24e62548c190019 0x2912134c2690089 0x44402249c3867a 0x23d617188f48223)))) (q (q (q (w 0x1124fbc55914a1 0x71c0224a4593a2 0x9a6134855e838f 0x21d2023c5d3008d) (w 0x7c4085455f8a9e 0x40e55581028217 0x1123ddc5d90f75 0x1544474487595c2)) (q (w 0x17be2ec85ee91d3 0x1a6a47fc0e711fd 0x175c505469b8aa6 0x17662ec873e9417) (w 0x8aa058c15d0161 0x114194422b875a 0x155c10643298646 0x291430e43ad8396))) (q (q (w 0x11e2d680468e7f 0x28422e8c5d114dd 0x8d40f24a118bae 0x2c609c80b083cb) (w 0x4e603e82211039 0x105240ec50714d1 0x1fc20a4a51868e 0x4fc1314a65868e)) (q (w 0x22c10986dc84c7 0x29be1098c908dbb 0x3865c280e1123d 0x1d0248fc0df1925) (w 0x1d043b389cd128a 0x2b8407084990e6a 0x12a4080861d1926 0x5bc673494581c2))))) (q (q (q (q (w 0x257c4a24a8782da 0x38425481010c3a 0x2a641a28868928b 0x267c3cc807f068e) (w 0x5b438e861d128a 0x5bc38384a90202 0x257c504434581c2 0x287c19e88e70992)) (q (w 0x2514080861d068a 0x18721a2c0e10952 0x3842548101133e 0x282654384c891cf) (w 0xeec5f94a9b8952 0x113650f84cb089a 0x132c22683df0e11 0x239c54d879b150e))) (q (q (w 0x4044a2861d068a 0x20ea1a2c0e10952 0x1bbc379444d82ce 0x47c22646ef8de2) (w 0x20ee2e589eb0c26 0x239e38989ab0df9 0x1bba226cae50899 0x5b41a288e71076)) (q (w 0x1bbe070816f02ce 0x2db441dca870f59 0x384260823b0aee 0x239e377861d0b9a) (w 0x2dc24a2c83b01c1 0x8ec47389451786 0x1eaa473c6ef0c3a 0x33bc2768b3b126e)))) (q (q (q (w 0x5b41a2857902fa 0x13042e6861d02de 0x1bbc473874101c2 0x1eac2fd8c5a928b) (w 0x5f438f893701ce 0x5b41a282130666 0x239c3a080e102de 0xfb4472822a8667)) (q (w 0x18345ab84a51176 0x228c08f8a99068e 0x1c1c3cc878301ce 0x1404543871d0e66) (w 0xd141998579128a 0x18740b7816702da 0x22c07084c10b9a 0x2a2437788e70e82))) (q (q (w 0x187407085cd0982 0x23fc39a422b8dde 0x1d02199c7ad0e3e 0x17ee03c808b18ae) (w 0x8ac3d6899f150d 0x8ae07086ef0c3a 0x56422680e70e25 0x22bc4ec444d82da)) (q (w 0x22c3a0861d0aa6 0x1742377c0790456 0x22bc44d4707888a 0x4042e680790472) (w 0x34ac1158bcd0dde 0x9145e183348203 0x7c449046ef8456 0xb9c37788e583de)))))))) (q (q (q (q (q (q (q (w 0x3841ef8245066a 0x17345ad46ef8456 0x7c418d857716ee 0x19d423548e78482) (w 0x19d61208bd088d7 0x1e8a47fc3330f09 0xc040d9892192be 0x4041da867d0be6)) (q (w 0x1d0407088e70776 0xc443b38c2f0cea 0x24de1a2822b0636 0x1e1449b83791241) (w 0xb743d14921868a 0x26fc67b87ab06e6 0x1e143b388ff185e 0x1d042e688770e12))) (q (q (w 0x239c1dd86751242 0x90440a82e703e2 0x3840bd831b0622 0x1bbc1158101068a) (w 0x33bc1098aa081c3 0x404449831f066a 0x2b8411580e113b2 0x38c0bf835685bb)) (q (w 0xb840808cef0576 0x276411588d70426 0x1d9c617817d0522 0xb74070822b10ea) (w 0x3860708695068a 0x1d9a115c95113d5 0x4041a2861d1376 0x1c22070cae101c2)))) (q (q (q (w 0x2b6c07041018456 0x1c241e58a9881c3 0x1e44431816f0e3e 0x2daa16ec5d701c2) (w 0x2aac40a82e1853a 0x38417484df05ba 0x22e431842dd828a 0x33bc3a0817f03fe)) (q (w 0x1d9c40a821310ce 0x3841748aab066a 0x10ec08242e7828a 0x344324833705b6) (w 0x1ac58785f702f2 0xd4686806980d2 0xd241a1809d0136 0x183c2b986010bfa))) (q (q (w 0x5641e5879f0c1a 0xb9c0b7870901ce 0x1e443cd88630e3e 0xba42d683230542) (w 0x34616e85d701c2 0xa142f48bfb0209 0x39c08e82ff04ae 0x5fc05340d381a6)) (q (w 0x34c3b380f91a12 0xd4035806700d2 0x17f440d809d0136 0xd241a186410c02) (w 0x15cc305860d0c1e 0x39c1e5879f02b2 0x218c0b7871f0e12 0x3441ad87910f36))))) (q (q (q (q (w 0x16b419182a105ba 0xd62eb80e105d2 0x19e3c8816f1799 0x33bc14e8bd91a55) (w 0xba4033881500d3 0x2aaa035c5d701c2 0x175c01a806b00ce 0xd63d3814501c2)) (q (w 0xd6c0be83190e69 0x19e01a80e105d2 0x19c01a81670e69 0x1a40be40358146) (w 0x384174833503d2 0xa745ec8741105a 0x7a40be8cef02fe 0x38417483350426))) (q (q (w 0x32d439a4067806a 0x1d9c033803502ce 0x1bcc5ce86f880d3 0x38401a82e900d2) (w 0x2b84033816702de 0x19c5db874080cf 0x2845a04069806a 0x1712035c06900ce)) (q (w 0x25f414a87b5163a 0x19c0508ba105d2 0x26e0708b8700d2 0x2f5c035883d1631) (w 0x26c409892505d2 0x1a403380a11742 0xaf4063800901c2 0x1ae07082e9170e)))) (q (q (q (w 0x2407082e918f1 0x2e8426c806b0326 0x1ae03480670142 0x2e8403582e112f9) (w 0xba403480670142 0x19c0508b4101c2 0x181c3e7406b80d2 0x2764968cae8137)) (q (w 0x1e2c37f878700fe 0x1e6a068c067006a 0x34e03f8035013a 0x1e5212bc92d08c5) (w 0x24ac03f80d313e6 0x346384803501a2 0x10c057836508b5 0x81c0378af71716))) (q (q (w 0x25f415b817d0b46 0xc0338b6b053a 0xcd40b4806b011a 0x34407082e90472) (w 0x8240df831e8087 0xcd40b1804319de 0x3841748239011a 0x10e57080d100d6)) (q (w 0x38c0b184e90e51 0x2e1c15e810304a2 0x67c3ad80e105d2 0x2b84021874100ea) (w 0xc033803501a2 0x2845d0403580d6 0xd601a806700d2 0xd2021cd251039)))))) (q (q (q (q (q (w 0x1fac317406792be 0x19c3d189cd1142 0xd406f87670116 0x5fc07082e915c2) (w 0xd406f895e80cf 0x2b9c2c9865480d3 0x2b843b380690f46 0xaf40718b8704a2)) (q (w 0x19e07082e900ce 0xd4033891f0e81 0x237c2d1899480cf 0x5f40f88577098a) (w 0x154c03382910502 0xd411d833515c2 0x1c5e280e105d2 0x19c431885b0122))) (q (q (w 0x1a607082e917ae 0x5f2035c16f1425 0xba419a81e918c6 0x34ea037c03501c2) (w 0x8ec3a080e10222 0x1d601a806700de 0x22c03a8aa10579 0xba4109823b0e82)) (q (w 0x19c03780e10222 0x1a44774075806a 0x1d02050c1e3006a 0x218c18f80a10cf2) (w 0x59c08882e900d6 0xa4401a806700de 0x13042bb40af81c2 0x28cc05740d18b9a)))) (q (q (q (w 0x10e2a88042815f 0x302c18f82310af1 0x2e2c4c78aa3098a 0x19c0378167006a) (w 0xaec15c802b00ea 0x34e07082e9015e 0x1ec4003895f03a9 0x1a414e820d0a0a)) (q (w 0x29b4570817d0aa6 0x19c037803501a6 0xaec15c802b00ea 0xae07082e9015e) (w 0x10c01580a112a5 0xba401a8075015e 0x164206402b81c2 0x25ec33d8462806b))) (q (q (w 0x1a63a080678116 0x13aa037c08b08c5 0x2da40be40758b46 0x179463385aa8143) (w 0x5f458181c10216 0x14ba050c4d70142 0x1fe411b85771792 0x2612057c5410382)) (q (w 0x2fa410640d38a9a 0x3943a340df9152 0x254431a40e18e26 0x1e1467b87668207) (w 0xb643b2410b8f46 0x33dc3b041638e1e 0x1792103c77f0f3a 0x7044f442318382))))) (q (q (q (q (w 0xb6e2e6817d056f 0x233216ec12b194d 0x1c8c0ab42e7845e 0x37c2ed42e99862) (w 0x1640a140df8b9a 0xd162e6838c866f 0xd5e00280070121 0x99a1b2cb950f09)) (q (w 0xb2c1b64267850a 0xe363f2861e86db 0x1e9221dca970e85 0x13163a787710596) (w 0x31d2026c48b0099 0x30ac3ab448b846a 0x13a602287690df6 0x1734010801d041d))) (q (q (w 0x14a45d185328043 0x133c50b852889d7 0x20d2294c4cd0b9a 0x134426d858904a2) (w 0x1f7c004454d8afa 0x1d2a2b9c2e311ea 0x28ec523459381e6 0x179645f85c88baf)) (q (w 0x13aa2fbc3c70ec1 0x259c18545fd89ae 0x18d627586018b4a 0x10bc21683470b25) (w 0x19260e68a7a885b 0x19d602289410ed9 0x2ec233cc1d91459 0xf6c4da46ef8276)))) (q (q (q (w 0x16ec2cb44a18942 0x1bfe1758c808b2f 0x1ca6112808b1a91 0x1e7e1b385710a1d) (w 0x1c8437b849d0e99 0x30bc391449d8e9e 0x97455f86508e47 0x21c23d8c0f3114a)) (q (w 0x10aa36cc0450db2 0x18e43c1442b8be2 0x22c5e046398ef6 0x1bda3f2c5cd00f2) (w 0x1f8c07985f11322 0x111448a47eb9262 0x2056413891c9027 0xb2638982c90ed1))) (q (q (w 0xa0406580c3029d 0xa0639b87468197 0x1dc402288b70dc1 0x1dfc248872e8e6f) (w 0x30d43be4491808a 0x275a3c0c7810c72 0xde4548897b0856 0x2b4126442b8116)) (q (w 0xbac4d740ad83d6 0x15dc474852a83d7 0x5f2126c5cd0aea 0x14ae2e688af11f6) (w 0x12d44cc843d091d 0x2dcc1d1840e896b 0x17344f4800c903b 0xf2403f84ee904f))))))) (q (q (q (q (q (q (w 0x6cc3ee44ef90ba 0x2e61ae80b8905b 0xd760228b39125d 0x193a431c555166d) (w 0x9443b4812b008a 0x9447082bf0eae 0x2ff43f14867804e 0xedc1dc83c506ea)) (q (w 0x23c37d8b39125a 0x1da4005804500f2 0x4ac31381ba86eb 0x32ec0ec81291576) (w 0xdd43a0882b1642 0x1e4433874501e6 0x1da400580450a2a 0x9c01488630eda))) (q (q (w 0xf164c1815686eb 0x20bc4ad462780f2 0x20be3388a3906fe 0x49c41783bd13e5) (w 0x1d144708757156e 0x12ca417c045082a 0x184c34c8159084e 0x12141dc867d0ce6)) (q (w 0xf9c241847d06e6 0x114213887a88fb 0xf244258b168967 0x1c44006808f0df6) (w 0x20bc23e84b310d2 0x1e42568627022e 0x9400580450a2a 0xdd459c876d08be)))) (q (q (q (w 0x11f6013802910c6 0x120c259c37306b9 0x189e3b584a900f2 0x502376c0450dd9) (w 0x1d1423c88e10932 0x45c252882306e6 0x1e437683e70c4e 0x12a43b68027004a)) (q (w 0x186455341418ed6 0x23241b888410a02 0x11e41dd838f06b2 0x22ec4058373162e) (w 0x45c306860f094a 0x109c201862702b2 0x14542be807907ce 0x1dac254876d003a))) (q (q (w 0x2ce423e8141086a 0x9c014886306ea 0x45c259847e8283 0x18421b8c4a9078a) (w 0x23843ab83710932 0x1dac0a084150e8a 0x11403c8b3908fa 0xa44318375004a)) (q (w 0x114c4644141804e 0x1dbc1bc835c86e3 0x19ec5a7435d8ed2 0x1bec0228b1a86eb) (w 0x1ca21e2c5010ee2 0x1db43a284278796 0x83a229c6fb0ee2 0x1e6a23ec55317a6))))) (q (q (q (q (w 0x347438044a599da 0x1f8c3e78bec8967 0x31b45fb82be8c23 0x26da30cc02b057a) (w 0x311c49846278e7a 0x2a94478871a8ddb 0x1bb632786ec8e53 0x362411c0051689)) (q (w 0x3241cf40d985c6 0x9d44798c8d019a 0x212e0478740905f 0x672411c0f71045) (w 0x165c27b419d87da 0x165e2ac8ace89ef 0xeda433c26d1919 0x81603c820510b2))) (q (q (w 0x216609589df0fd9 0x11ca438c07f169d 0x25e2239c1cb0aae 0x12a4006489381ca) (w 0x5c60c381709173 0x23d626488fd117d 0x5e247dc0e50c79 0x232464442c5858a)) (q (w 0x232247ec4a9173e 0x12a465884971986 0x208641084ca91ff 0x24562428a251651) (w 0x49449880bd08d9 0x2b5205ec7e30d22 0xbac15d491f8aa6 0xfbc07688509243)))) (q (q (q (w 0x21465068a3887df 0x249650883c71515 0x11a495c28f1069 0x308a49bc193032a) (w 0x203c55e494583d2 0xc8c4aa441b8836 0xb2c4f28c68901f 0x25560b68c8a92a7)) (q (w 0x13222e8c2cf0ba1 0x251460c497d8932 0x25162ac81950416 0x6542ac8c0f0415) (w 0x26560e589450396 0x54a102c5010409 0x54e3b486610256 0x12a43b587c709e5))) (q (q (w 0x1dd42408483090a 0x11459a8c270a4e 0x7040718c190ab2 0x2406280c9032a) (w 0xac41a8945039a 0x111461387748f8f 0x214c0a949ab8056 0x26543ab87c71356)) (q (w 0x3240e080e31832 0x73400480f50e22 0x1e40158835128a 0x198453f868a82a7) (w 0x198638884450ed2 0x8f424284a90961 0x149c37d84810906 0x19843e38b3500fe)))))) (q (q (q (q (q (w 0xa643ba8905088a 0x54c107817d05ca 0x32406280f50e22 0x25140e081cd0012) (w 0x26543ab8559032a 0x306441a80e30056 0x309c66d87748193 0x218c27d87110a02)) (q (w 0xb401280f7167e 0x306416080c90006 0x6540158045106a 0x1af2064c9950ab2) (w 0x8142b34153925a 0x17d437586c11016 0x8d437d82130796 0x31dc0be877110de))) (q (q (w 0x324022826b07ba 0x3244d6802b0e72 0x8160158739132a 0x2dc4105828f0d4d) (w 0x3242ac8195040a 0x2462102c02b0e72 0x15640ca820b16be 0x5f40f6884884d7)) (q (w 0x135c136826b18ee 0xac39c82050192 0x8162ac8c1e8193 0x1564584802b0e72) (w 0xac39c80c909ba 0x65447587b48533 0x1ce406484dd0b2e 0x24cc37d44818056)))) (q (q (q (w 0x38c24084f9047a 0x227c63b80071462 0x6540228299041e 0x1ce406484dd0ab2) (w 0x31b214cc3050056 0xac0ea800901ea 0x20d40168c1e8903 0x32426e82990b2e)) (q (w 0xa6601587390ab2 0x32426e8a710409 0x81601587390532 0x8dc0be82e31319) (w 0xa66012809100b6 0x110c21c83770cd9 0xc0c3ea8ceb156e 0x6ac48c84d10016))) (q (q (w 0xa3c1ee820b04d6 0x238441a875704a2 0x156402285010532 0x65410280c90ede) (w 0xb0401587750e72 0xa66677817c84d7 0xa4048805b046e 0x6542ac826b10da)) (q (w 0xf72135c02b0e72 0xf7660c8b7104da 0x8dc28c89031775 0x9ac3b9817d121e) (w 0x1ce42ac819507ba 0x82a135c02b040a 0x1ce42ac81950d2e 0x140456143dd8056))))) (q (q (q (q (w 0x10e637d8771008a 0x10e4436834102a5 0x1dc439c80450426 0x54e01586fb04d6) (w 0x240bd87e903a9 0x54c105805b07ba 0x8141ab80c90ab2 0x3260158739032a)) (q (w 0x83c43781e10531 0x1ce42ac81950192 0x1fc37d40c98056 0x33ba064c02b0192) (w 0x1ce411a817d032a 0xbe20a9c0c90056 0x309a0eac02b052e 0x3d45b881d503c6))) (q (q (w 0x8140048277106a 0x15640ca820b00b6 0x1ce4064815313ee 0x155466a40c98056) (w 0x756692831c82a7 0x2d320f0c2210de1 0x129c4e9426b925a 0x1eaa14cc711008a)) (q (w 0x122442043dd90c6 0x174c25b4439890e 0x31440d481fe8887 0x206c30685ed0302) (w 0x20a415641818c1e 0x11457089cc890f 0x12c618780448913 0x11427cc02b0ea9)))) (q (q (q (w 0x1e6c1128c4c8a4f 0x1c7a2cbc07d0f4e 0x174e0228b8502da 0x1c244bc80e50ea9) (w 0x11401581110ba6 0x1f448687548cc3 0x5bc01587090ba6 0x2abc47c46a7808a)) (q (w 0x1cd462486f192c6 0xac0b6816702de 0x2b6c39a4773808a 0x94402286f10f6b) (w 0x28f404b83688de3 0x1dcc3788005000e 0x5f418881ef112a 0x7cc022802b01e6))) (q (q (w 0x149c30e829104a2 0xd8413e46f18116 0x1bc624486f086c3 0xac03e8c4912c5) (w 0x252c3784773808a 0x15f41b046f18522 0xa44022802b0062 0x28243d643618de2)) (q (w 0x16444948997083a 0x11426c88770b9a 0x1140b685628f8f 0x158c488810c9053) (w 0x1f341e9808b1052 0x15442a58c850aee 0xbf432a85f10f8e 0x1406380cf0186))))))))) (q (q (q (q (q (q (q (q (w 0xc6c44a827d0ece 0xac0be831103e2 0xa441288489008a 0x1145d283610de2) (w 0x1e6a063c6f10522 0x228418f81871a4a 0x11bc2938b8505f6 0x11404588750ece)) (q (w 0x31c3d1829104a2 0xaa2063c0c70146 0x206c2f687dd0cca 0x97417e86530ca2) (w 0x1372067c187008a 0xac2838c3d1336 0xcfc4d3843084fb 0x5fc27e89030682))) (q (q (w 0xb04323868518a2 0x312444386b90d6a 0x207429a85d70a3a 0x15d42bc84d109ba) (w 0x141c61e827d174a 0x9f6022802b0aa2 0xa4608e890718a5 0x61c04585450401)) (q (w 0x2e14293827d0f36 0x9f624481f30f46 0x149c0678b2f0f55 0x137c26c80c70912) (w 0xc40678754863f 0x9f4244802b063e 0x33e3b38045065e 0x1c240c3807d1215)))) (q (q (q (w 0xc7e08885d30a4e 0xc7c02280cf0669 0x114570848904fa 0x137461e879a819f) (w 0x11401580310afa 0x33e0f9827d019e 0x1cd403e811d1299 0x149c02281670ba6)) (q (w 0xc040408810863f 0x1e1461783bb06f2 0x126c0be88fd11ce 0xc7c022802b11ae) (w 0x1c243d18adb0ece 0x12240228875019e 0x5bc46b40cf84fa 0x28f4288431f808a))) (q (q (w 0x32142bd836f0aa2 0x5f40f888e517b6 0xc7c1ef804502de 0x2cb2067c27d019e) (w 0x3274265431f86f2 0xdbe2cc87aa86c3 0x256c32b83e709a6 0xd8451f84cd086a)) (q (w 0x20418f87850952 0x18c434288bb0cf6 0x13643cd87dd0c5a 0x9f41098661018e) (w 0x91438485270912 0x31e3d18045019e 0x2af43c28c2f1569 0x56a18fc4851192))))) (q (q (q (q (w 0xd86293812b01e6 0x15c423084dd1875 0x1e1425484cb143e 0x213c2f8831f06c2) (w 0x2040fe862b0c62 0x84c33081f30056 0x33c12287090912 0x21d43b387a3008a)) (q (w 0x31e13e80c71342 0xdba067c4610f55 0x9f61f384d10b02 0x149c18fc0e90e3d) (w 0x118603e870886c3 0x12243b982250f4d 0x28c0b6816f0e12 0x1d9a112c0c7008a))) (q (q (w 0xc4439a871f0522 0x235c51e817d0636 0x149c30e8489008a 0x1e8a148c225018e) (w 0x11be148821311a2 0x11bc28ec8750ecd 0x151617989f088df 0x8fe022823f0d29)) (q (w 0x1c2444985450e3d 0x84c2378735047e 0x12240f980450522 0x89406385270c3a) (w 0x89626b8be8818f 0x4b40d685e70515 0xbf457f8185025e 0x17cc36482af05fe)))) (q (q (q (w 0x2a3434586830c8e 0x92a096c25d033a 0xd6c0908735047e 0x2232090c045066a) (w 0x10d40f9812113f6 0x20c2090c527025a 0xb04155863f0c82 0xd84293825d0242)) (q (w 0x4be1e587a68243 0x1a2432b827d0865 0x190c32282510fa2 0x61c1a382ad108e) (w 0x78c0f888490f36 0x149c160873f0256 0x1e1409087ab06c2 0x135c2874185818e))) (q (q (w 0x266c64d860108a2 0x6141ad817d008a 0x1e1406381210f56 0xf4434341218a3a) (w 0xd1c38484310102 0x132c47a84350776 0x21920c2c0450992 0x1c241dd83470102)) (q (w 0x125c2288889198a 0x1e6c1b081851192 0x11409084a912d2 0x15042944121818e) (w 0x290417784db02fa 0x257c25c84bb153e 0xc42be81c7008a 0x9042a0844a830b)))))) (q (q (q (q (q (w 0x141c2b681c2833b 0x5f446b830f131e 0x31c2a781f3033a 0x676018857d008a) (w 0x4840ce81851961 0x25a40634121818e 0x1c240728596830b 0x44438f8185033b)) (q (w 0x149c090804502de 0x97c1a48896830b 0x2c0420a837b04aa 0x1eac0eb83ed1796) (w 0xcfc53585a302fa 0x14142e4859b0a16 0x1e1408f84bf0a4e 0x182c42781670e6a))) (q (q (w 0x6b602284a9089a 0x70e090832f0089 0xc442d484d71235 0x7cc022817b0a86) (w 0x6b442f833d018e 0x11340c081c30a0a 0x12a42938461033a 0x5bc088871f030a)) (q (w 0x2dda088c0450242 0x31c19c853f0662 0x48630e80450982 0x135c4c285411895) (w 0x4840c0c5cd018e 0x1eac41d84a90c3a 0x1e1402281670666 0x486088808b0952)))) (q (q (q (w 0x1c7c1678445090d 0x197c1098912830b 0x202c3e881ff162e 0x61c34586870c66) (w 0x157c2688958833b 0x2c5c32b83730776 0xd3433e86af189e 0x1c740ce843307ce)) (q (w 0x31c0c38347030a 0x616045861d0a4e 0x6041e9853f0a51 0x31c26b84a9086a) (w 0xf9c19e8a02835b 0x1874345842f0302 0x33020e1c0c70952 0x71e02286330c8e))) (q (q (w 0x18740e381ad0385 0x32320d6c08b0a4e 0xc00285db1316 0x135c0d6817f02a6) (w 0x31240f981850f36 0x173425480450056 0x6160888121018e 0xac0be82f706b5)) (q (w 0x21643b341ad808a 0x22c29381ad061e 0x1e140c287ab0242 0x48602281110952) (w 0x61612288fb0e11 0x11446b82130c3a 0x70e08885270e3e 0x187402282130309))))) (q (q (q (q (w 0xd2446d41858a4e 0x1541da80530376 0x1c2429385150776 0x564307880b02de) (w 0xd044314053808a 0x13940cd801b0f36 0x1eac26a800b0066 0x1d9c0d8825d11b6)) (q (w 0x14c2bc85010962 0x18542f586250d4a 0x18342f688bb055e 0x56410e82170c5e) (w 0x23ec03e80e5030a 0x153c0e1816f0e12 0xac30e85270e3e 0x31c28a81f3008a))) (q (q (w 0x277200dc2830222 0x4844b4403387ce 0x28643d54053818e 0x1141228c8480ab) (w 0x9141ef882080fb 0x61c029879a8243 0x1cca00dc01b0a4e 0xd6c35382cf1012)) (q (w 0xc6c42487ab04ba 0x1d9c384808103c6 0x1504188807d13aa 0x1c7c0be854f0482) (w 0x6c17b861d0a4e 0x44406380450056 0x14e0b68c888037 0x1d9c310812d0f55)))) (q (q (q (w 0x239c2bb817d061e 0x5b40f98435097a 0x1874063854f0036 0x149c0798785008a) (w 0x2134619815a8223 0x1d9a096c0f30256 0x13443d5812d15c2 0x133c1e986770302)) (q (w 0x149c04080530222 0x1e142a7807d0e12 0x6c022816d11fa 0x11a2088c0c70c3a) (w 0x1eac45286550d22 0xc6446b8c2f0c42 0x21d43b3852703e6 0x18740b688fd0f0a))) (q (q (w 0x1140888485018e 0x21320c2c17d0036 0x14b432884d10d96 0x1eac1b981e3114a) (w 0x2864617808108d6 0x33344ff83bb157a 0x44424281850482 0x149c0b688fd0f0a)) (q (w 0x31c2a7807d0e12 0x187402288750ece 0x15bc44d40818036 0x446022816d12aa) (w 0x30bc09684d10f61 0x21d40be87670632 0x1e141f68527008a 0x44404581810f56))))))) (q (q (q (q (q (q (w 0x20429f854111fa 0x11400d816d018e 0x7c5c140818c3a 0x5f4176810f022a) (w 0x1f4210804502da 0x4440298911067e 0x2a74022816d173e 0x5b45cf85111386)) (q (w 0x187404080c70a9e 0x133a029c0450036 0xeec26887ab198e 0x195c1f383ed086a) (w 0x1abc5ab8431162e 0x71c095819d0cfa 0x3cc0c387670116 0x1e6c43a8785068e))) (q (q (w 0x20402984a90a4e 0x5b4063861d0a9e 0x3342029c0450036 0x14c179835b10be) (w 0x6e022801b02da 0x14e1a3819d0861 0x326c5358a43067d 0x29d446084fa80fb)) (q (w 0x149c0bf81870f36 0x136c48d895e8103 0x5f42d185410622 0x1434283807d067e) (w 0x1f602280c703e6 0x153c022824113f1 0x44452285c88223 0x18f203ec0c700fa)))) (q (q (q (w 0x1c240be85a50102 0x1c7c109824501d2 0x16ec51d811114d2 0x153c03e85bf083a) (w 0x1f60228527018e 0x153c1c2839b1105 0x1f442f833d008a 0x22c029407d818e)) (q (w 0x1f452285c480a7 0x31c2a780528103 0x29145f2879b0a4e 0x257a029c43500fa) (w 0x204286833d172e 0x20600d80c703e6 0x14c0408a3b063d 0x4744ef40538a4e))) (q (q (w 0x291402985c68103 0x78c30d405380fa 0x261a03ec053018e 0x134427286ad0cf6) (w 0x78c297837300fa 0xeec08885010a9e 0x2dcc3cd8187199a 0x31c02985410482)) (q (w 0x6c05180450a4e 0x2d1a00dc01b170a 0x16ac3d5405384a2 0x8ec46b81ac80fb) (w 0x11400d87410c3a 0x59c6a88c98818f 0x1140b7870900fe 0x31c2938b8501e6))))) (q (q (q (q (w 0xab416787ac8223 0x4440d58b3102fe 0x187411d830f0ece 0x17b438f801b0e82) (w 0x1c2403f81590c1a 0x2e14079804502de 0x44626180c70a4e 0x444068899f10ed)) (q (w 0x1d0430e85530476 0x31c5c280450036 0x34620b87aa818f 0xd5c422889504ba) (w 0x2cc447488df02fe 0x22bc4738c850256 0x1e140f18a9d15da 0xb043b3817d0986))) (q (q (w 0x307457088d711fa 0x2e1401580c702da 0x154c022823b0a4e 0x31e00d87410c3a) (w 0x8ec11c812f0e11 0x446022801b0e82 0x8ec2a9802b13d1 0x4b6022801b0e82)) (q (w 0x17b415682c10085 0x1c7c07281590c1a 0x4b4283881d0bae 0x1e4598817f018e) (w 0x1d0411d8553041a 0x10e29380450036 0x60c0c581b5112d 0x15642ab879b0f46)))) (q (q (q (w 0xbfc105825304b6 0x207c320817f0602 0x1d9c629811d0c16 0x75c18d83110e6a) (w 0xb0439f871f01e6 0x6c3a08335147a 0x10c29380c7008a 0x16641f38a64825b)) (q (w 0x277c17f87ab04a2 0x1e6c0b38735023a 0x2174305864111b2 0x149c079801b0e82) (w 0x28c096816f0e12 0x27a428e8043008a 0x11400d87410056 0x21241f487a2825f))) (q (q (w 0x59c39a884303e2 0x2fbc3c2816f0e12 0x2b843b3825d0f56 0x17b415682c1055e) (w 0x83403c81590c1a 0x4b429380f302fe 0x82c06380430146 0x6c3a0812f0ab2)) (q (w 0x272c27b4181808a 0x13c42768181086a 0x9743d582510d0a 0x17b41578ae10ece) (w 0x83403c81590c1a 0x82c29380f302fe 0x1d040978559018e 0x606022802b0036)))))) (q (q (q (q (q (w 0x6042e484bf0b9d 0x18342f682ad0582 0x8340bf807902b2 0x3cc09785590416) (w 0x31c00d8741025a 0x4b602185270146 0x31a097c8150ecd 0x4b4119817d131e)) (q (w 0x60600d8741008a 0xc64187812f0e69 0x4b4119817d0a4e 0x1154624801b0e82) (w 0xac06380430146 0x444438412f808a 0x1e8c3dc860f1016 0x2b7418587850ece))) (q (q (w 0x312409787ab17de 0x5f405185bb08aa 0x10c11c87090466 0xac096801b0e82) (w 0x5fc0c084ed008a 0x29ac52a4111818e 0x1cfc0888c9b0b8e 0x4b4021823302fa)) (q (w 0x31c00d8741008a 0x4b41198ade8223 0x4be00d8741008a 0x1d040228cfb0259) (w 0x2043d441838036 0x149c3d5812f0ece 0x84403c81830e6a 0x6c3a085590222)))) (q (q (q (w 0x298c1f487668103 0x10bc43183e70f46 0x183443486850682 0x10d4572871f01e6) (w 0x169464d878519a2 0x84403c808117de 0x28c06385590222 0x1cd4119817d0a4e)) (q (w 0x4b411c87090306 0x10c00d8741008a 0x266c3868c9a8103 0x8cc0be80a3018e) (w 0x1d04022812d0086 0x5f2088c0810036 0x143c119812f931e 0x4b406380a308a2))) (q (q (w 0x20400d8741008a 0x2a7c26741838086 0x60c0c0879f0662 0x8cc39f80810222) (w 0x1d0402180a3025a 0x10e06380450036 0x31c19a81e313a1 0x1d04022823b0086)) (q (w 0x78c02140818036 0x31c52288608223 0x29f45e385de825b 0x97417e86550be2) (w 0x11411d80430356 0x3cc00d87410aa6 0x44409641818a4e 0x444335817c825b))))) (q (q (q (q (w 0x21fc018845b0826 0xc6063857d025a 0x44639a89090ecd 0x6ac19a816710ea) (w 0x115438f80450086 0x60e063812d0146 0x6160c181e30e7d 0x241c48e418b8086)) (q (w 0x1cd443a8767023a 0xc4293815f01e6 0x10c0d5818b0102 0xc3c0884031808a) (w 0x11402181ab0632 0x4b405184550e3e 0x8ec119817d018e 0x11400d87410103))) (q (q (w 0x16fc02982aa8223 0x1a2c32381830582 0xd1c22a83610862 0x154c3cd80a30a4e) (w 0x1d0408880310ab2 0x4b421a80c70036 0x21d40c087668063 0x10c0c280310f56)) (q (w 0x11400d87410102 0x27aa018c9410037 0x22bc0be40438036 0x72c5608557008b) (w 0x20613c87aa80a7 0x28e00d87b70ee1 0x1d02063c90f0fad 0x1d5438f873b0a56)))) (q (q (q (w 0x2714498807901c6 0x17c408f899d15ca 0x12a43c2801b0fc6 0xb945f341118e6a) (w 0x654437820f18ee 0x173403c808b0e82 0x60600d8922825b 0x25cc4c2856d164d)) (q (w 0xcec19e81cd1152 0xa5413886690012 0x13c426b85cd0142 0x70406f40a182a6) (w 0x173454980d282a7 0x2cec0e240d389ae 0x1734022418389ae 0x62e11c8a3c830b))) (q (q (w 0x11b413983790f39 0x10942e183e70a02 0xeec0a58b630b46 0x213c08b83df0976) (w 0x17d43608a3d1522 0x2d8a0a5c01b08aa 0x17342fe88cf0b46 0x33f20cec3db07be)) (q (w 0xe2402b8b6300c2 0x1b7c3bf406187aa 0x1043a0814b0ed2 0x136464781e9115e) (w 0x36c4c488b5021a 0xb040be8111062e 0x1bfc2e38cd101fe 0x12ec2e685a30cba)))))))) (q (q (q (q (q (q (w 0xc25484c1097a 0x52e00d833b000e 0xb040ad80e31005 0x196c2f883250fca) (w 0x1b6452485f50fc6 0x45c02f8a370e82 0x173403680db029e 0x28f41ef84a90976)) (q (w 0x1ba02fc01b0982 0x19ec139850118e2 0x17d43f184910d82 0x137425483bb0b9a) (w 0x1a34640406d8036 0x1d0410681bf1572 0x173451e805f00da 0x1be5b183df0982))) (q (q (w 0x56e17885a71901 0x1b20d6c23502f9 0x6b43a083df175e 0x201c0f482488363) (w 0x2a40d681b101b6 0x1d02054c15b07be 0x1bc036808d811a 0x2d8c0548a3d00be)) (q (w 0x5f202fc4c107be 0x118c03c808b1a3e 0x1f8c33d83bb0b9a 0x3fa036c01b0952) (w 0x43408a802505d6 0x1b2037c3571442 0xcec2e684dd0b06 0x1a2054cb9302b6)))) (q (q (q (w 0x44406d806f030a 0xeec25480a9139e 0x28f425e8b9302b6 0x12cc3b640698982) (w 0x1f8c2e5867b162e 0x1d045b9808b0036 0x1a40be80af0a82 0xeec25485cd147a)) (q (w 0x1a65c9815b0982 0x173426d867700cd 0x13ea033c4a90776 0xe24001834f0336) (w 0x19c2c184dd19b2 0x12a42e68741048e 0x5f2033c5710ade 0x108c037806711de))) (q (q (w 0x1e5c52385c30b46 0x2e4c034857118ee 0x130419d833d02b6 0x6c3f54067897a) (w 0x944144875480d3 0x1be00d8b5d0b2a 0xbcc054c1e9049d 0x217a07fc06711be)) (q (w 0x12a464080a9117a 0x2a607f806711be 0x13fa07fc58b138d 0x2d7407f8599056a) (w 0x26bc1a789b101ea 0xd9c26084bd0b9a 0x1bfc03385a90a1e 0x3fe3cb836705d6))))) (q (q (q (q (w 0xa5414f89931765 0x56c46f80fe82b7 0x1e5c37f82eb06ce 0x3fe03384bd0982) (w 0x346a0adcc090a1d 0x6c2e680e316ca 0x1b0c4e484748337 0x44c01087410116)) (q (w 0x13040548a3d0336 0x12f42e488df0a02 0x8600d806701fe 0x444010804101ad) (w 0x12f460480ff0982 0x22dc4db83c48043 0x10600d82c10e82 0x296c0cb88b309b9))) (q (q (w 0x28f42e6817d0082 0x8417884c10152 0x19c25e88c711be 0x17b462884748083) (w 0x5fc2fa86e90d82 0x6c2e6805b01af 0x24406b820e8337 0x24600d85cd0336)) (q (w 0x22dc2e587db0e6d 0x237c02080910e82 0x12f41dd88c70a02 0x13040548a3d00ce) (w 0x6c01082c101fe 0x1c140798c608083 0x1b0c2b384750ee2 0x83a048c01b116e)))) (q (q (q (w 0x2443a0806f06ae 0x14042de866909da 0xb041dd84a90b9a 0x6c3b1406f8a32) (w 0x35e0bf87550123 0x173419c834f09fa 0xcfc06b89028337 0x203206bc5cd0336)) (q (w 0xa410787410116 0x6c2e684fd0682 0x1bdc0a387448337 0x22dc0ff80910f7e) (w 0x5fc0cb87410116 0x146403780d70336 0x19c1dd804102fa 0x3fc26080a9147a))) (q (q (w 0x6c01082f10582 0x6f45ae8af48083 0x1d041c189e9000a 0x1f8c33d84630116) (w 0x6c25485cd09b2 0x1d04313845280df 0x237c00d806f05b6 0x1be16083bb02fa)) (q (w 0x1bc52688df15d1 0x3fc01082f10082 0x12f403380a9147a 0x13ac23140218982) (w 0x12a42e6807915f6 0x6c58f40418776 0x1be407877680cf 0x1d02054c2f30582)))))) (q (q (q (w 0x5f423880d780ce 0x27c08780e30b9a 0x32042d48423022a 0x130401080a9097a) (w 0x2ccc0a7838c813f 0x2bcc0be8009018a 0xec052809f00be 0x108c087811501c6)) (q (w 0x8426084bb0b52 0x12f40548c810952 0x169c5b1405f8036 0x840548c8100be) (w 0xcdc0a5814280bf 0x10940a783f7062e 0x6745b185a301b6 0x5f4088806100e6))) (q (q (w 0x12a4010805f0cba 0x8625e84c10976 0xbd418d83110719 0x12a40be80211892) (w 0x173440c405f8036 0x1f84462876880c3 0x1b043318673076a 0x12a42e682730d8e)) (q (w 0x12a40968207013f 0x119c03087410056 0x170c28083bb03d2 0x6c3ed40a5897a) (w 0xf542a380a48153 0x12f41ef83db119e 0x5f402f8111062e 0x17e5b182c10b46)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,123160269013145),(13,129),(16,1121520017240367257),(17,70375254482969),(21,1581239),(24,6912933910),(25,235859404849174),(26,53199119357154349924098187),(27,46528334626506628647457288874960748550),(28,837769596718465051),(32,827013467816203618652610003087),(33,213009),(34,130853964734606),(35,8486502173637977514081),(38,576514084724760605),(41,1058448728514576526),(42,8707921675711766282354),(45,1071953480082833547),(47,5050921700898821117083070848467089),(48,8523400165387843002538),(50,9187482954240879911051),(51,385046),(52,12214992922),(53,1085491218207932561),(54,8634112178120390484148),(55,1572920),(56,1288135056745300015),(58,75264598429080764441837767),(59,544755278406032920444407013520),(62,1117016964482875506),(64,842266599142613106),(65,222654258888719),(70,79724190720046),(72,3758546982),(73,11678122127),(74,1121520017106231513),(77,83571474440272),(78,576522881622745102),(79,2676410687767108977106527468623559082348240910),(80,337600488052886129315450913033972763451526),(81,131954281152560),(83,1360182748199043086),(84,62129386946608),(86,4868293345967713892567445568340104),(87,8892402629446565486765),(88,72845861093901949281116299),(92,230281330858954635311359008774),(94,70374851690515),(99,9187573055923462799568),(100,127005874454574),(101,599229476797202399425694245004),(103,70730462482208504113856626),(104,124259109585010),(105,5030639293108927146999037365371052),(107,1425430),(108,55315034689386229911437448),(111,72544220164528519935025322),(112,981884784526180375),(117,213858702778378),(119,1842129481448529934),(124,1121499123901980838),(125,8966198612941531087050),(126,8929066404873044705419),(128,119859250856064),(129,1558374128561897564),(132,828762945340530714),(133,128657491705903),(136,15101321372),(140,66526963572791),(141,74962256289212361784426593),(144,72846562295392468424982673),(150,9187573050425367519247),(151,16712007852),(152,131956831289415),(154,13355960682153648021546),(156,576496489585655825),(160,8966176071297988091968),(164,824229104915439633),(169,72544220164528519935025325),(173,9187559540726467010744),(177,9150422813657874776121),(184,463901001410535438),(185,1117012566838542363),(186,1094475326912929942),(187,172635338793019),(188,222104838832168),(192,385050),(193,1094507216374653115),(194,122607627526286),(197,9187347839653445312657),(198,16322417233370934451429382),(206,41377150576239022669746815333448450193),(211,172634801659930),(219,17531121683048928624328710),(231,8855509141299683352715),(233,4243124977508542398470),(234,9187564043224032428212),(237,70374113493039),(239,7464226349789387355817909219360840),(240,5608458752491461664792),(242,589312355587743259894876323974),(245,1121523313090437255),(252,130845172359183),(253,11142090152090762821673),(258,1089998115698114606),(269,1072111387911986405949902807054),(274,73451099050730022382215338),(275,14316114623456235495441),(277,119859250724881),(280,601709892007997357694217724042),(294,596758434229920724387456475306),(299,8634112174265723387918),(305,986391134678147211),(306,777460801234050365134383431720),(307,34456525938062699905761286),(308,8265145753304180457519),(309,576519582283071558),(319,1089987120515678387),(320,981886985562406939),(323,112443752355270242096283730),(325,1819518574713471015),(329,8781492448984833335435),(332,1116998272919207960),(333,10552573540341210349670),(337,59822521210098784730594229708680224808),(340,11437499272096421175334),(345,131956428898385),(347,71939757272713061050212525),(354,14905225946975600705561),(356,8043645190834743615543),(360,1441222253865246745),(366,4722875439659679703057),(368,1121528264047132853),(371,7583834129),(372,1288149352678916110),(385,576493191252230170),(388,544988885588336687),(389,9187577560622870315190),(393,10536615994),(404,21475369008),(406,15503966254),(418,8892375601248845799566),(426,981890282353262648),(430,8634112174270018224142),(434,15705260107),(436,53198639705774138227523718),(437,1040455773703159942),(438,8120705079),(439,124258908258418),(440,8302034753797307441297),(442,1932103070121590798),(453,128656887865482),(459,828762948696744074),(460,183632065593358),(463,1094477526070411414),(466,9150639005139001606187),(468,7583834159),(469,33853944681715447718035462),(470,1058448728581857422),(481,224307956056145),(486,8929174493463661822102),(491,1085473625417654417),(494,1058472919313989746),(496,837755302261776400),(497,97318390079534),(503,12766687287315840319507),(510,183626025984017),(515,112443752355270242096021554),(518,53199119357152700186869899),(519,1121528813870252208),(523,133605831123122),(525,596759038323855116731694710941),(527,1049461873043996824),(531,508963386433069073),(533,864749958434512922),(534,1540357528612438098),(540,1747449987975569480),(541,9150449853955188408377),(545,1585333595798175824),(549,616567288468599684212614488240),(555,19194306615),(561,12323479010009252757518),(569,1080993118353318063),(574,74962293209700666021634190),(576,5030616993865876554747850454548614),(581,1058442131310518411),(582,1288130660779999279),(583,1837521980522823709),(585,3431499767861029175324),(589,614076597019353569527541760152),(590,72544183072845150305345590),(591,75264524615086170910752925),(592,9187491980680044454033),(593,8781492448434943303822),(594,8486078797887797018666),(595,1116998272919207993),(602,123323420685034151330979869),(610,9150666030035837517881),(628,981890284366463040),(629,1071985919098699956),(631,56631358570513),(633,1585337445699559516),(634,71032915320553545561235631),(636,1581110),(637,1089998668676251814),(644,596759038692839543301761269936),(655,576520133112717354),(658,8892402627796626956433),(664,7674638263315078430856),(667,279807396055062014498382626822),(669,8892389112049741201553),(676,8855491099955487432747),(678,111834013960417611940257874),(688,1071983720075436198),(692,69520318573926233982287886),(697,824258249356419210),(707,576524531696025650),(711,9187573052623585460403),(713,126456051843095),(718,16175054863),(719,38690090853206458142302296),(720,1540294301392265238),(727,38385981672580284458962755753580372016),(729,74962366888605413948203191),(730,1040455773703159951),(731,576527280542253112),(741,3539072),(744,4464621029226359218201),(746,8120705049),(748,1441278886633414721),(749,8670987650769452613770),(750,213856219643910),(752,216055242899462),(753,218254266155014),(754,1121523865665241272),(755,222652312666118),(756,224851335921670),(757,224853617901608),(758,3449143),(759,4169432579004432842800),(760,3514655),(761,3547451),(762,3383424),(763,1080966171660525626),(765,1071985915743019023),(768,1121529913650462901),(769,3514649),(770,19193585711),(771,10201342041),(772,3383583),(776,73148277209885180366028822),(777,3547423),(779,220455571390504),(780,9150427334306711142550),(783,1288149352678916118),(788,4722659243236857823246),(793,3547439),(794,9187573054274463875274),(795,188024609194009),(796,108208011476517639720550490),(797,188031924060182),(800,3416379),(803,3547447),(804,594283158614084104378230554763),(806,55617339787114704177422384),(807,70372704010266),(812,576510785586020422),(814,1121529912375025817),(817,3547457),(819,3099395317538511470598),(820,1099011914909565140),(821,16309174453),(822,224306009833544),(826,1035933473317584918),(827,8781713157805590659281),(828,32038452901873012317683722),(829,3514703),(831,186368428949510),(832,3383639),(834,3449175),(836,3514711),(839,233655885504615),(840,3514715),(841,1612415117415997538),(843,1474731),(845,72846414644858892733243558),(846,576519583088468048),(848,126455515504777),(852,73450914551758589800177839),(853,126458870825007),(857,3416427),(859,3481963),(862,1504264402646474766),(863,157244794028184),(866,104580717454776701725098010),(869,3449203),(872,15717659162145441464860687),(873,1558308700170182715),(875,136903694680245),(878,97317986623510),(880,238052857880624),(881,70375254491216),(882,981863892194385942),(883,3408000),(884,3440768),(885,3473536),(886,837753102164967450),(887,1013430325232271517),(890,864786795631353905),(895,1121530462734835865),(899,544997684231471129),(913,119859250954267),(915,8965959894120512315530),(916,10552618593931683364976),(917,10552573523844911292438),(920,100065222246415),(923,15975961337305821478959),(926,1080959577744744497),(936,157242646298671),(960,886440030458426484283300257882),(966,864793944402690076),(980,157234122432526),(983,1504264404861722698),(985,21542330394),(986,1581084),(989,508942495779045393),(990,1094503917638443206),(992,13872496542763753201752),(993,1035947773545725979),(994,157241839927318),(996,4722911475602852986905),(997,70375254491224),(999,70375254458448),(1000,3481959),(1001,4722884455657577693222),(1002,576527279736946744),(1004,8929264559408224190609),(1007,828762948495417479),(1009,3506304),(1010,122607359049743),(1011,576491542320398358),(1012,1094477526070321287),(1014,157236270161934),(1015,11142315338119512449038),(1016,9150666047628291735610),(1017,1094477525801844870),(1018,109962371203209),(1019,1062978716488294539),(1020,1085496714558021771),(1021,7084391996402779259034),(1022,9003105606937009922230),(1023,1013430877135569050),(1024,8523413677836462317741),(1026,106115422953625),(1029,3481935),(1031,532536),(1033,124528251822921401642786841),(1035,11142914389993918423082),(1037,3481903),(1038,1121528813870227632),(1041,8929061901823173140615),(1042,517946396499173405),(1043,69521499773588983699030169),(1045,4722830383870988599310),(1046,91277847448039477437923375),(1047,1094498968896233655),(1049,1585337444088897613),(1050,1040432131183337622),(1051,1117015865104736310),(1052,70375254335510),(1054,106114953126063),(1055,106114953125934),(1057,1121529912375050412),(1061,79724190687278),(1062,13651108582384392953911),(1063,3416411),(1064,15054047419755091664966),(1066,136904834941030),(1067,1292591923034980366),(1069,1013416031379906705),(1070,19193315345),(1071,2007212),(1075,8966135553197677650066),(1076,48383209447438),(1077,576523980396781594),(1078,1044962120432017583),(1079,1040432130981970062),(1081,13208413754460270542886),(1083,9150670558927857172656),(1084,1035930179346415643),(1085,8590114830),(1086,842274297670213779),(1088,3481969),(1089,130857655943341),(1090,72544220164528519935303852),(1092,8302034751047320739985),(1093,1116998270905163831),(1095,16040943662),(1096,8486484158686758821927),(1100,11142315338119445266446),(1102,824250001340702771),(1105,19193520153),(1107,1071985919098314891),(1109,931005871429744064899861381174),(1110,1071952929722843179),(1111,130853629173902),(1112,116010826260627),(1114,544751652587908354480348020884),(1115,1080969473349263407),(1116,122610244763801),(1117,3449191),(1119,136904298930380),(1121,7084387452663326171179),(1124,123709890977992),(1125,157244794028046),(1126,532528),(1127,9187577558973267247304),(1129,8486326530506415587462),(1130,106115221422129),(1131,106115020226720),(1132,16040878255),(1133,17833685210871661313736710),(1134,16645005524),(1135,132506252378321),(1137,1094477526070542490),(1142,999919527894032538),(1144,19193348121),(1145,1094498968359362743),(1146,75263934305763911932313745),(1147,1085491220153868441),(1150,1085491219952566425),(1151,1121528813467689120),(1152,3357685765020355543046),(1162,827011049705990156308127129614),(1163,986391135013650589),(1165,8707921672963121168558),(1166,157234122432534),(1167,1085463728604979342),(1168,1121496924475826326),(1170,1504264404458463246),(1171,193521630584924),(1173,8523229028602338467990),(1174,2744448),(1175,70373710807054),(1176,8590147606),(1177,8590114833),(1178,1396217593001820182),(1179,8191178623677325320289),(1180,69823694316991195045576857),(1181,193522167455817),(1182,70372703944730),(1183,70374650331158),(1185,71939757254709658328088714),(1186,1040432131183337642),(1187,9187577559523492823249),(1188,8781717661405217898669),(1191,130853493915663),(1192,14631256091),(1193,93700532215284139517198351),(1195,16443138220),(1197,188023401283666),(1198,19193585690),(1199,16175161566),(1200,13208413754460270772294),(1202,1080966175620202523),(1203,1121529913046130869),(1204,15772475614),(1205,170428060852274),(1206,157234122432537),(1207,1094503917638443208),(1208,1071984270166999240),(1210,1121530463808970968),(1211,71939609680754869359984774),(1213,3506368),(1214,8302034752697594544285),(1215,1121529911972389045),(1216,38689574096640875436392466),(1217,2351296),(1218,8781713157805590659276),(1224,19193348113),(1225,101167352135815),(1228,1585320401054597185),(1230,157236270129181),(1231,16175128798),(1232,1085496168560730313),(1233,66497229585940075653529739),(1234,224869321129994),(1236,172629432950834),(1239,1040432681274515591),(1241,8892344075504718160017),(1243,70373106712624),(1244,4169374033859618373647),(1246,157242645766158),(1248,4722911482202137485337),(1254,128655343083563),(1255,9187573055923462873301),(1256,136902151184556),(1261,160950038792278780000107315206),(1262,235851150409750),(1264,409873750612828178),(1265,28110587807869520008265734),(1267,70374851321870),(1268,8781686107067412504746),(1270,710650429112027053534472577049),(1271,86446498006573949735362614),(1273,70375657046030),(1274,15033376857),(1275,1040428282691068039),(1278,8486150862627385032720),(1279,1085498367919333552),(1280,8892402627796627103889),(1281,9150679564477508780242),(1282,62126769504303),(1283,86447346507247450219020379),(1285,508960090112778262),(1286,183624683593798),(1287,15090940898555117887506),(1288,7584096344),(1290,846851936420366504711676362828),(1293,74962367014719950362837190),(1294,4482848325663525781442146834940040),(1297,1071985919098462378),(1298,999920078253408331),(1299,1094477526137757862),(1300,172634801659954),(1301,121510733349021),(1302,32038452888361113923944458),(1303,8781695141208057626798),(1304,8929061901822569136274),(1306,188024206442515),(1308,224306882355276),(1310,1121502421899804825),(1316,131954280636463),(1317,842273747041968275),(1318,136905439715529),(1319,576524531696156754),(1320,56630352207886),(1321,1121529912375042229),(1323,131954281152568),(1324,576523981134979160),(1326,1094498968963309715),(1327,1085496168560664777),(1328,102814874558598),(1329,1121529911972421813),(1331,8966153550553824026798),(1335,1071952929722081295),(1337,1121530462131069129),(1338,1121528813870317752),(1339,1288079525166833686),(1340,19194372110),(1342,19193585678),(1344,1121529913046376658),(1345,157236270161975),(1346,109962371137673),(1348,1085498366040219821),(1349,1504251209178079246),(1350,1540294300586934294),(1351,73449143452635238231269527),(1352,3408064),(1354,1950089428668301334),(1362,1080983769819512859),(1364,1657386792259428400),(1366,1094503917571096746),(1368,3431499767311273361436),(1369,7464521000374109698301080084422710),(1370,1558304301117038618),(1371,224854087524358),(1372,136901614207129),(1373,222657211752454),(1374,123709890822301),(1376,102816485294234),(1378,842273747645841542),(1379,8855473083357954695207),(1380,1558361475654434842),(1381,102264245534735),(1382,1094503917571219660),(1384,119861331779730),(1385,833264349032538255),(1387,1630361895557619754),(1389,1581213),(1390,1121529913046163637),(1391,12953542828),(1392,1581243),(1393,1085498367919390893),(1398,9150670557827942441133),(1400,105565130203292),(1402,8966135548799832473746),(1404,1040432681274695830),(1405,119860794843279),(1406,475423987815101092980480655494),(1409,9150666051479267631279),(1410,72846451619420630209118346),(1411,164378196393990),(1412,1071983720074961031),(1413,1117015865373171770),(1414,1414162722278776874),(1417,1071953477867257895),(1418,1071985919098724522),(1419,183625354706958),(1423,8590319638),(1426,188022394601527),(1428,1504264404458881038),(1429,824256600088977543),(1433,102816283992218),(1434,1071983720075149446),(1436,126456722677824),(1438,8634076146023963771018),(1440,15772401839),(1443,1099011915781652655),(1445,8892402627797768110256),(1446,1504261105521393734),(1447,1504261105521393678),(1448,8670987648018593210506),(1449,1058473471284658342),(1454,1013432525933666450),(1456,6494042137350181625991),(1457,123709286916241),(1459,8228076619823022727334),(1460,1085496717980590253),(1463,71939720181063231424790694),(1464,1040432681274704047),(1468,8892344075504718643412),(1469,131957033476281),(1470,13355929156955920621615),(1471,981901281160921287),(1472,56221839824645732097507474),(1476,136355549880529),(1478,136354475475033),(1479,1071955679106089102),(1480,196819561537574),(1481,131955691233424),(1484,1013431972486389905),(1488,15503966383),(1489,15906275499),(1491,1080963972637270070),(1493,8120967248),(1494,157233317101590),(1496,1013430323420307610),(1498,19193520150),(1500,67103463356140921849315350),(1502,13208386729564038815782),(1503,9664471121),(1508,119860794843274),(1509,1558308699096301594),(1510,1179663),(1511,1884231),(1515,101167351849095),(1519,136354877808745),(1521,9003105614086855344295),(1525,9150639029324163661929),(1527,127008694296751),(1528,8892389086209204658342),(1530,1013430877135913114),(1531,102816619585708),(1534,235850747658262),(1536,1094477526137757831),(1537,6899911046515666509959),(1538,136349106503695),(1539,842269349062525062),(1540,136903225057464),(1547,999919527893614667),(1548,1040432681274720431),(1552,11437499272096421175318),(1553,1515692),(1556,70374851567630),(1558,828762948898177171),(1559,119857236893723),(1560,1288149350664855566),(1563,1008926170479853643),(1567,16175194158),(1569,589330187723269991831885373575),(1571,102264782405655),(1572,12215058455),(1575,183625354657839),(1576,170428060852262),(1580,1441222253865263129),(1589,1099011913835569335),(1591,6863017558368784269427),(1592,1071984270166999249),(1593,12618608894186114187286),(1594,1058442681200550027),(1595,12081045675),(1597,1914089222441812010),(1598,8781474434586323828871),(1599,213858971246598),(1601,10134487054),(1602,8892402629996791070865),(1603,8302034751044568981649),(1606,1094498968896159890),(1609,16175055023),(1610,792729753094307879),(1615,12415934529),(1617,172627285393437),(1622,1013430877135978650),(1624,9187564039927511089312),(1625,1013431976714248337),(1627,157242646298638),(1628,157233853874183),(1631,767614100285683728870908674075),(1636,130304611655836),(1643,8781713157803979694253),(1646,72845455256526777952116878),(1648,16175054894),(1649,9187568551774012244147),(1650,13208413755560453562471),(1652,1121523314298642585),(1653,576519582752784426),(1658,157236270161967),(1659,58829979476015),(1664,9597616150),(1665,19193585681),(1667,1532061),(1669,103371348922331846358655064),(1671,70373106638865),(1674,152283568488454),(1681,3320675157441081655311),(1682,136905372786861),(1685,1425423),(1686,842273747176202390),(1692,1080969470195408960),(1694,183623811121199),(1698,70374851567638),(1701,576519580135317530),(1704,10469466139)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568572 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c467822506d1 0x15c19f800300c6 0x17c0ce8bc915f6 0x17341ef83db07aa) (w 0x8425e84c10952 0x1fdc0ed874080af 0x220c0f883731792 0xeec25485cd03d2)) (q (w 0xc5c088405f8036 0x17e02f817c814b 0x1d1a062c0a502f9 0x82c0bf8091093a) (w 0x19c3a0823303c6 0x12a42e688df0636 0x24601580211892 0x168c4e784d90ff9))) (q (q (w 0xb0401580911726 0x246062805f00ae 0x106445a81170dd9 0x136420b859104a2) (w 0x12ec5c985a3139e 0x31402f80570982 0x6c01080910222 0x43e07387ba81ff)) (q (w 0x1c64381879d0ede 0x217403f8856822b 0x1c6c16e87108287 0x50a0a3c01b0e1e) (w 0x1e14384814701ce 0x24407f88df022a 0x15c16080210776 0x5f406284a900be)))) (q (q (q (w 0x1e14045837480af 0x200408a87410fc6 0xeec25485cd0cee 0x220c26e405f8036) (w 0xe8c1cd817d00be 0x237c46782f507ca 0x8425e85cd0b52 0x17e02b8a4d0582)) (q (w 0x15c4036c44b00d9 0x12f42e18975128e 0x24602f8b9300ae 0x10423183451a55) (w 0x12a41dd87e30cf6 0x31600d805709b6 0x136c06285410ced 0x75402b84a90b9a))) (q (q (w 0x17c5c980910b7a 0xc5c1aa405f863a 0x5f425480210123 0x61202fc2c100be) (w 0x312403387411a02 0x17c062c02b0042 0x2bec206405f8036 0x6c06240ff9792)) (q (w 0x27c5998728818b 0x25c2808ad3006a 0x31c42da8b090e82 0x17c433d804100c2) (w 0x13041dd84a90b9a 0xf542a382f50582 0x1e40f181e907be 0x10600d87e2806b))))) (q (q (q (q (w 0x1fd400f80911461 0xd41b480ab000a 0x13040f781e90082 0x137417a84a90582) (w 0x31402f8057149a 0x3fc441401f8042 0x12a4260802103d2 0x5f402f85cd003e)) (q (w 0xd600d887a803f 0x1b200fc297003d 0x171c46f85a70b46 0x17242b8856b14ea) (w 0x7fa02bc01f097a 0x172c319808b1492 0x17e0ca87410036 0x302407c817f0a1e))) (q (q (w 0x15c25e801f0b92 0x31243f2887a80db 0x217a048c01b0426 0x88c3a08091037a) (w 0x171c01083bb0152 0x12f400f85c90a02 0x15c3d3877700da 0x8425486be80af)) (q (w 0x15c00d87e30be2 0xcd40f4885e8043 0x7c2e384c10042 0x6c115401f897a) (w 0x1d52010c7090952 0x33403b405781e6 0x37414e842507fe 0x6c080406d867a)))) (q (q (q (w 0x43454282be80ef 0x25e00d89f28123 0x15c00d89330e11 0x12a4036817c813f) (w 0x1b626084bd0976 0x8bc3cd85af136d 0x1b204ec01b013a 0x10c08f8735062e)) (q (w 0x1fc04e87a711be 0xeec3d587ad0e12 0x238a021c021003e 0x3d40048a611346) (w 0x237c06d809101ee 0x130425e84bb07b2 0x27c01082750222 0x23745ae8c6a80db))) (q (q (w 0x16ca048c39f01ea 0x4cc09b872716ba 0x4440368b930122 0x1b604f8021003e) (w 0x1b425480430f09 0x10e04f802b0eee 0x39c2b48b1f0191 0x1dd4388807f088a)) (q (w 0x1b600d802b0df6 0x654010801f0c31 0x1fc0218c83013e 0x2c5c38b40918036) (w 0x1f8c43d867b01ce 0x1fc02183bb0122 0x6c0a440918036 0x2740488740813b)))))) (q (q (q (q (q (w 0xeec00f809f00da 0xfba021c7090086 0x135435185e71576 0x2243f281ab0a3e) (w 0x2212036c01b010a 0x95c1b986771292 0xeec25485cd076a 0x24600d804307be)) (q (w 0x22143ca869d0f39 0x1b410982350aca 0x17d436083bb0952 0x1a442f886e90d0a) (w 0x19ec048808b0e82 0x6c02183df0fc6 0xeec34e879a80db 0x2fac3ce409d8036))) (q (q (w 0x19dc29a806c813f 0x31c404e809f00db 0x7c25485cd0a02 0x2ae2be804307be) (w 0x15f425485cd00d9 0x22ec0fc84e680db 0x1e4c37480a9068e 0x27403682570f3a)) (q (w 0xf7c1dd84a90b9a 0x1b600d80ab0086 0x1b404ec51318e1 0xf7c1ed801f0b9a) (w 0x7c289406d8086 0x2ae02183df07b6 0x1b6254806d0f09 0x7b427587e50731)))) (q (q (q (w 0x19dc442817b03ce 0xf7c1dd84a90b9a 0x2e443c940c58086 0xde425240cd813e) (w 0x7e405440db8036 0x1e0406d809f019a 0x7c1dd85cd0122 0x3143d386e91176)) (q (w 0xf7c3d587e30cf6 0x27e00d84a90086 0x7c2e681ab013a 0x33602183db07be) (w 0xf6c00f85cd0139 0x2faa04ec04307be 0x84c2b280a90a2e 0x274048809f0fca))) (q (q (w 0x19ec06287a7019a 0x1b42fa87e30d82 0x10c1ef801f0776 0x31c43cd406d8036) (w 0xeec2e6869d1712 0x1e8c02183df003e 0x18e2048c01b018a 0x2443bf80ab18e2)) (q (w 0x12a42e686e91176 0x1b402183df003e 0x1b600d892d0036 0xfba048c4a90f09) (w 0x1924004409d824a 0x208c0ca80f50fb2 0x173402183df0a9a 0xac03684d70f56))))) (q (q (q (q (w 0x1d044f08d3c813f 0x21345e58755013e 0x1004268876712a2 0x12a41dd804316c6) (w 0x1b426b87ab07da 0x34f44f083b4813f 0x16c415640ab8116 0x1d540bf80f3164a)) (q (w 0x72c5c4894516a6 0x1c7c128809f09ea 0xfb452786370b12 0x17b426884d70f56) (w 0x2ac3a087ad0d96 0x1a142f88691013a 0x7c3f1867b0dd2 0x1b45b184010122))) (q (q (w 0x6c1dd804307be 0x2f7c349879a8123 0x22ec26887a70122 0x10c1ef806d0dd2) (w 0x14da00fc01b003e 0x2d3c04e851b010a 0x1a4435b83430692 0x9ac34285f10cf6)) (q (w 0xd9437487e30dd6 0x7c3c287a70f46 0x1b45b1840109a2 0x12a41dd804307be) (w 0x8dc5f8401f8036 0x1b626b86008087 0x1eaa048c26d0f55 0x9c43d5409f84de)))) (q (q (q (w 0x3162d287aa8157 0x1eaa066c5910f55 0x135c3d540db8b2a 0x3fe3f987aa81bb) (w 0x1eaa080c57d09b9 0x6c195410d8b16 0x4de00d84b68267 0x1eaa0a1c01b0b71)) (q (w 0xfe43d5414787ea 0x52e2c687aa8293 0x1eaa0a7c2750f55 0x9dc3d541858b46) (w 0x67600d83268337 0x136a0d6c8430f55 0x6c3e541b18afa 0x6ee47987aa836b))) (q (q (w 0x1eaa0dfc01b0fcd 0x280c3d541c392fe 0x71e3de87aa838b 0x17d20eac01b0cb1) (w 0x6c2db41db8036 0x7be00d85ca83db 0x1b9a103c01b0dd1 0x6c375420d8036)) (q (w 0x87600d8302842f 0x1eaa112c01b1261 0x294c3d5422b8cd2 0x90653387aa847f) (w 0x1eaa123c01b14b1 0x6c16842499436 0x93e00d86288497 0x1eaa129c57d1461))))))) (q (q (q (q (q (q (w 0x6c3e742558616 0x3ee07d87aa84b7 0x3f212fcadd0f55 0x6c3e940fd8afa) (w 0x9be5a387aa84db 0x1b8a138c96f0f55 0x30043d542738036 0x9de51387aa84eb)) (q (w 0x1eaa13cc01b0f91 0x2bd43d5427d94c6 0xa4600d864e8513 0x24ba14fc01b18b1) (w 0x6c32642b58036 0xb6e4b387aa85a3 0x338a16ecc8d0f55 0x2ab43d542ef8afa))) (q (q (w 0xbce00d893c85e3 0x8a17ac01b1071 0x6c2cf40238036 0xc0e00d87d48603) (w 0x46a185cbe30f55 0x29743d5411b8036 0xc6e00d8d448633 0x20aa18fc57d0799)) (q (w 0x6c37243258036 0xcae2c787aa864f 0x1b82197c01b1065 0x6c43543318036) (w 0xcde2be84fa8667 0x26da1a2c8e30f55 0x6c10d43498036 0xd3635487aa8437)))) (q (q (q (w 0x26021aaca8f0f55 0x6c11343578036 0xd6e00d89e6844f 0x1eaa1b0c01b19d5) (w 0x6c02643698cd6 0xdd600d869c809b 0x2ee21bdc01b09e5 0x6c49f43838036)) (q (w 0xe3600d89fc870b 0x26a084c01b0211 0xe7c3d5409b8036 0xe7e00d85868733) (w 0x1eaa09cc01b0271 0x1d43d543c58fd2 0xf3654087aa80eb 0x1eaa12bc01b04ad))) (q (q (w 0x18043d542318462 0xf4e00d89c087a3 0x12d21eac01b1851 0x15f406543d98036) (w 0xfa631a87aa8197 0x1eaa1f7c01b1a1d 0x6c6a543f590ce 0xfe656687aa87ef)) (q (w 0x1eaa13fc57d04fd 0x15f430843ff905e 0x5043d544018036 0x2f600d80bc8283) (w 0x9aa102c57d0409 0x31c3d5401b8036 0x9ae32e87aa818f 0x1eaa0bac1750f55))))) (q (q (q (q (w 0x2843d5412d825a 0x34e06987aa8143 0x1eaa0c1c1830f55 0x1bd4053406d80da) (w 0xdc61b88cb2814f 0x4d63b681350ed1 0x10360e681011669 0x105610b84d318f5)) (q (w 0x10220bc5031779 0x28443ad44198d12 0x28443a4441d8ec2 0x76c34c44218e9e) (w 0x109639883d48847 0x4da20cc4191519 0x228c22086090d32 0x112e30981ee8867))) (q (q (w 0x36a226c45504d5 0xf9c066445184a2 0x116e32d819c88a7 0x28ba230c165190d) (w 0xfb41cf446388e6 0x1d944128732873f 0x11a6079822488cf 0x1b3c35882a3080d)) (q (w 0xb0c16386170bd6 0x90c03980b48547 0x138419b876c816b 0x19ec28080a70d7a) (w 0x7bc02080a90c66 0xf2c39c855d116e 0x38c11240a78df6 0x90e2cd84508153)))) (q (q (q (w 0x1e9a161c3410d79 0xeec5df88550a4a 0x101e2068008866f 0xcfa206c4350831) (w 0x322228c459103a 0x38c10d426984d2 0x11ae165819c88b3 0x203a084c2c10211)) (q (w 0x5944be446f8582 0x11d65fe804088e3 0x1dd2243c9f50f59 0x1482244c76b1756) (w 0xb0415c4491915a 0x12760728034892f 0x100c060867f07e5 0x2241a3803108ea))) (q (q (w 0x30601a82250092 0xe5408280b9020d 0xb9460180f88173 0x150466b43f382f6) (w 0x4cc53781588807 0x86a252c6630c26 0x29413d421b8446 0x250a13dc29512ae)) (q (w 0xcf412483890306 0xb7413d822b0676 0x66406e85550b9e 0xc00283dd032e) (w 0x131c13d82dc832f 0x16ec19f839b073a 0x95428583e9030a 0x71c06e8555032e)))))) (q (q (q (q (q (w 0x65e1ee8199000a 0x155406e8ba112ed 0xcac0504249832e 0x28606e828905ba) (w 0x1b4068850901a5 0x176c0be82030156 0xd3405080070462 0x15544bb8249003e)) (q (w 0x65c1ee81c701ba 0x176c291891a8143 0x288a055c3ff1286 0xfd4275817d00c6) (w 0x3742aa80ab000e 0x25a41ee80a1032a 0xac42f281c480c7 0x155458a833f0ac2))) (q (q (w 0x31c23140a181ba 0xfec0508289038a 0xd8c1c4800705ba 0xfe4178833f06be) (w 0x18c06e8555162a 0xe24001834e8143 0x18c2aa8b1505e2 0x28606e80a10676)) (q (w 0x3340e285bb04e1 0x2ae03180dd16fe 0xbc01685bd1701 0x9c4052836f000a) (w 0x5f41158b7f069e 0x18c06e83d1098e 0x2dfc0e2402d8156 0x15419c802d805a)))) (q (q (q (w 0x3742aa8677130a 0xcf44c2405580c6 0x15606e855500aa 0x15b40c1820f1285) (w 0x9c40018b09005e 0xcec0318555069e 0x154291833d01f6 0xb2017c0dd0142)) (q (w 0x18c19f83a70746 0x742016c02f00aa 0x28bc16e83ff000e 0x2d2c115820312ae) (w 0xce42b0836301f6 0x148c03180dd0aaa 0xbc050805503ce 0x1a440814007805a))) (q (q (w 0x22ba016c4850082 0x4a40ab402f80f2 0x3941124055810a 0x8d45b040638e2a) (w 0x2ae4c887008143 0x10ba063c499099d 0x12413340cd93c6 0x257453e82af18a2)) (q (w 0x2d02069c6130c8e 0xc7c23d40fb8952 0x60e1f9817c8253 0xd20cbc0f30181) (w 0x342e680f3005e 0x5f2017c755095a 0xbe21a802f04d6 0x36a0e2c5cd015d))))) (q (q (q (q (w 0x6c40cd833f030a 0x64c004887713fe 0x7141c08477032a 0x100c5b48043046e) (w 0x10e2e685410ff2 0xd206dc43f0885 0x42440741c5924a 0x184c5e68cb68213)) (q (w 0x5a40c541c783de 0x74608e81088317 0x84c0d587e50f51 0x10446682f30be2) (w 0xd4c00d41e7823a 0x31ba101c4af0872 0x7dc3d4422b985a 0x10405182f30be2))) (q (q (w 0x1ea2118c72f0ec2 0x9640ec81a90da2 0xbcc52b80a30be2 0x1d8402082250522) (w 0x12a41b840a38e5e 0x9560c087408493 0x89452b82a50521 0x6a413242598ec2)) (q (w 0x198c2f98329033a 0xe141d7825a84cb 0x287401f8a2a84e3 0xfe039815d0196) (w 0x1ce02085f10c09 0x259405140cb8e82 0xd1c50682728147 0x188c51c818f077a)))) (q (q (q (w 0x22413885e70bd2 0x19c1128035024e 0xaea13dc0410cf6 0xb040ce40a98152) (w 0x2a540f742898cb6 0xa563a78741158e 0xa963b884c5101d 0x90e0f68243037d)) (q (w 0x27ba134c02b04d1 0x127c65842b18056 0xade2ab82b685e3 0x33a18fcc4316dd) (w 0x154c05740cf8952 0xcae015849a815f 0x1ea219cc19904a5 0xcee3ab87250896))) (q (q (w 0x1c2219ec3ef0de5 0xbca09cc7770272 0xd5c3d142f3823a 0x1ddc0f38734869b) (w 0x2ac44ad43578056 0x2eac34283c1077a 0xd5c0a28207036a 0x12a43c8845f13ea)) (q (w 0x66c01f817c86af 0xe5c2b980f50186 0x1e9c11e80b10012 0x12a43c883c7177e) (w 0xfe17588b90fbe 0x283421e84370925 0x85c40582731332 0xc2058c1db0d32)))))))) (q (q (q (q (q (q (q (w 0x1c7c30380c381ce 0x79c39a80b1007e 0x1e44015877708be 0x10c201fc2fb0952) (w 0x204c0ac8681075e 0xeec07387ad13da 0xc419b80d686bf 0x17341e387a706be)) (q (w 0x39c303802b0eee 0x9c40ac43638e3e 0xd8c4cc869f0c26 0x1ddc38f860701ce) (w 0x101c04843638056 0x2dc449c80f518ee 0x21bc0ca81eb15f2 0xdc645c85cd05d6))) (q (q (w 0xdc457c807914f1 0xfa1b8c2eb1172 0x98a01fc79b179e 0x1f7c43e800900ca) (w 0x2152032c8b905d6 0x21b444085011552 0xdc41a782130c1e 0xfc26f8ce916e2)) (q (w 0xbac3ef80650ece 0xfe45c84a90f22 0x1b42278a5f08a1 0x9740be81ad0f4e) (w 0x276c15781d70452 0xb04163821303f2 0x62c3bb880f119a 0xd404480850ece)))) (q (q (q (w 0x7bc323875501e6 0x194303827080cb 0x3cc3c88035179a 0x19625485cd0eaa) (w 0xabc3bb82c704f5 0x191c091818b12d6 0x894303870904ba 0xc427780c103de)) (q (w 0x1e4422f80650f36 0x1d9c3aa80f30952 0x1963aa80f301ae 0x215420786dd09f9) (w 0xeec1a083470f4e 0x10cc4348a0b0d56 0x34045871f0c0e 0x3cc3c885cd0e82))) (q (q (w 0x3494097406d8eaa 0x284426f87a710aa 0x6b6018879a825f 0x4be0798607025e) (w 0x27a20fcc0f30061 0x173423981cb047a 0x5fc1bb849084f7 0x1e4042808903a6)) (q (w 0x11d4269826d0d66 0x9ec3d1820d006a 0x1c240fc802f0362 0x17343cd8bcf09de) (w 0xbe3aa80f305ea 0x128c0be8ab90dad 0x173401a8079179a 0x1d54036812f01e6))))) (q (q (q (q (w 0xcdc12d41f98f22 0x137c0fc84351422 0x194036812f005e 0x12a43c885cd0eaa) (w 0xbc01f8362805f 0x1e9a017c4a90f22 0x39c2198a0b06be 0x17343a0800d0e3e)) (q (w 0x284201fc791090e 0x1e440178065890e 0x7c4576406d8952 0xd5c15d876717ee) (w 0x1b43d387ad0582 0xac3bb803f0f36 0x22097c4a9005e 0x1f7c3b380f50526))) (q (q (w 0x50c1608357025e 0x2efc11e85790a02 0x1a6436a84430776 0xfc1b187ad0b9a) (w 0xbc243802b0eee 0x1b43d384a90f22 0x16a097c1db0f36 0x21740048709047a)) (q (w 0x7e607180f501ee 0x1a6411e8bbf0885 0x7e4004860900b6 0x2be20fcc0f501ee) (w 0x4bc0ca81f9193e 0xfc1b1806d0f4e 0x1e442e6802b0eee 0x12a401784870f5a)))) (q (q (q (w 0x1e4408c8754807f 0xfc254802f0f5a 0xf5c4028cc880db 0x96c1dd8bbf0aee) (w 0x8ec3c885cd15b6 0x184c22b891e8233 0x50c13c86db02fe 0xeec5df85790a02)) (q (w 0x46438f82cf04b6 0x173403687770476 0xbc24387ad0f22 0x1b601f87550952) (w 0x34045849d0e3d 0x28443d341198e82 0x121c3c8811900da 0x12a401f8755005e))) (q (q (w 0x146c0ee81b6805f 0x2b4201fc37915ae 0x8fc0e182e51162 0xb04015806e80db) (w 0xb043d9819c80df 0x1d0401587770482 0x154464284aa8233 0x196c1948a49133e)) (q (w 0x5540048609027e 0x9d415d80e31496 0x45c09c811900de 0x78c0f881e90ff6) (w 0x1ddc0a7817b062e 0x12aa08cc7410056 0xc2c2e7802f0222 0x9dc0be829d062a)))))) (q (q (q (q (q (w 0x9dc13a819f029e 0xdba08cc11900de 0xeb426c83651592 0x213c32d83290426) (w 0x16430586090f0a 0x45c004815504c6 0x38c1aa83451496 0x53c13a82bb1832)) (q (w 0x1bc08c802b0eee 0x2645e6809680b3 0x15fc4ee406f8792 0x3a41e981bf0082) (w 0x9c401a4097859e 0x4be1ea87848233 0x26604c805900ed 0x22c09741398eaa))) (q (q (w 0x16409fc767025f 0x14cc2b98ba28287 0x138c47884d10e3e 0x85c5e785f10fa2) (w 0x15e41c485010082 0x2d0463a853b0aee 0xf7c0a18741047a 0x153c09c89510e12)) (q (w 0x4e63cd80590542 0x5fc2808bcf09cd 0x8f43e8869b0af2 0x264384821707be) (w 0x4e43cd80590aa6 0x26409f87408133 0x4ac215405980b2 0x2663ab87690ede)))) (q (q (q (w 0x12a45bd802d099d 0xa42e684fd003e 0xafc14782f902c2 0x94013811117ae) (w 0x8dc34d402d8056 0x58401680b50126 0xa3c00e801f05f2 0x9c0888bd7057e)) (q (w 0xd8200ec02b004a 0x43c37e402d86f2 0x1fb437c40b58e26 0x17bc32d83cb0c12) (w 0x6ac10582130266 0x3243d380b5005a 0x594049811503e6 0xbac2858abd099e))) (q (q (w 0x140400e85070b82 0x173426884d909fa 0xa403c84a9003e 0x9c0888bd70582) (w 0x203c1ae401d8056 0x12a42e6801d09fe 0x2f5c160802900f2 0x2f5a00ec02b004e)) (q (w 0x94c00e814108de 0xac0028025004e 0x2f5c15f828f063a 0x760158027004a) (w 0xd243a0821318f9 0x17343948025940a 0x2b2013c0410be2 0x5ac059817d046a))))) (q (q (q (q (w 0x7c015803b05c6 0x1c4438387748053 0xac39480250eda 0x1bea012c0410be2) (w 0xb63b6877107fa 0xb04012802900ed 0x96254801d0b9a 0x84c39e816b0165)) (q (w 0x5fc350808b03fe 0x1f7c07b8741057a 0x26a43894029803e 0x2b618d87828127) (w 0x58c04980e705b2 0x206c00e8029004e 0x12a41068641042e 0x9e012899304a2))) (q (q (w 0x6ac07182110f89 0x4ac0bf821d057a 0x1dc43ba876910e6 0x9c59c87570eda) (w 0x1f44012899304a2 0xac02082170be2 0x9600e84a90b9a 0x17c419c80e314ed)) (q (w 0x1da404c8041000e 0x1401587570192 0xafa013c0250952 0x834320819902ee) (w 0x1d040d382108053 0x190401480e3175a 0x1734020820d0be2 0x940958199003a)))) (q (q (q (w 0x196c2ec40298ece 0xa43bf809383b6 0x9601380250952 0x1da013c4a9025d) (w 0x9c3a08193123e 0x1d9c012801d0952 0x4440b08112803b 0x115415e87df0d42)) (q (w 0x7417581eb01ee 0x25ec2f886be803b 0x228c38740258056 0x742548024804f) (w 0x960158776803b 0xa60ed82890579 0x7600e8d070221 0xbfa03bc08f123d))) (q (q (w 0x8c2047c19d113a 0x166c229409992ca 0x1dba059c7c112b6 0x68410740b59186) (w 0xad207bc02b0472 0x24ac57c410f868e 0x4560ca836a8227 0xef41da839104e5)) (q (w 0xee2097c0410cf6 0x1d5a099c0890696 0x10e209cc7690256 0xed400a83530bba) (w 0x15409284650766 0x50602885e8827f 0x19a0a1c12b0211 0x8243a040e581ca))))))) (q (q (q (q (q (q (w 0xb6406484a682c7 0x178c337837e82ef 0x496092822482f7 0x13e027805106c1) (w 0x283a0d0c1a903f5 0x1b5a0d3c0ed0852 0x6f43a041c385ca 0x77601784aa837b)) (q (w 0x6fc04182cd0589 0x2ccc45782510e82 0x29f4092811700f2 0x17c407485cd00c6) (w 0x253a031c1d70082 0x75e2e6803500ce 0x7ae07381e382fa 0x7e638f84450f59))) (q (q (w 0x7ee22280e70159 0x7ac0fc84350385 0xa5c36b41c38e3e 0x7e421a81e303d7) (w 0x1da20e1c1c31892 0x1dea0fcc1390666 0x4643c742098182 0x17541348b388417)) (q (w 0xac07383850416 0x4643a4420d8386 0x834624820b012e 0x3043cc40978386) (w 0x83e01187468417 0xce02080330485 0x87662481c30231 0xb3c0194231841a)))) (q (q (q (w 0x8c43a4878f0067 0x83404b81c31892 0x12a420c8784812f 0x83607381c3012e) (w 0x1d2a061c0c30f31 0x175433a42318062 0x70c25480070056 0x12a400381c30462)) (q (w 0x83400380c301ce 0x8c60e180970952 0x83400380330185 0x12a40e1823101d2) (w 0x6545b340e9812e 0x33dc16887410426 0x8c468387648463 0x11bc3a987a10f06))) (q (q (w 0x8c608887750952 0x1dd4118888b101d 0x70c04b80e90186 0x17c456d8a068187) (w 0x1e0c061802b0082 0x5da061c0970952 0x3a616c867500ce 0xa342088d1501a9)) (q (w 0x41c0828431001e 0x49430186890092 0x104112803503da 0x17543b4400f828a) (w 0x3a408884a9001e 0x39c04b81c30186 0x8340198754801f 0xac62481c30186))))) (q (q (q (q (w 0x332007c71f001e 0xd4400a8049072a 0x89401a81b50d12 0x10043bc8041070a) (w 0x35401b40338832 0x92c2ff85f905aa 0x67442e834303ce 0x1dac3ad80010bc2)) (q (w 0x10bc1f883eb0232 0x1a2432d80150092 0x89401a86030be2 0x39c02081db070a) (w 0x3e411540018386 0x1d044378195080e 0x6744518c730582 0x17c4344865b00f2))) (q (q (w 0x1040ed8035003a 0x3c2e687690066 0xce0e180e70832 0x1e1c0c181010229) (w 0x1d0401881d700a6 0x46408b80790116 0x12a40008225006a 0x39c00781c30066)) (q (w 0x76c164845a8003 0x1d22019c7690e8e 0x46432d876b053e 0xcc254803783b6) (w 0x70c07384190002 0xce0a383cc8003 0x792029c9510449 0x4b43a0838d02ca)))) (q (q (q (w 0xd403c808b00fe 0x5f400e81c30b9a 0x12ac088800f00da 0xc408c878680db) (w 0x39c017806c812f 0x107c2e2402f8002 0x9f40f582970826 0x3c06280e700a6)) (q (w 0x196c14f813880db 0x1d5407381db044a 0x1b408883150187 0x1d22000c02f0002) (w 0x2e2031c77900c6 0x6d412d820f0592 0x10c400a80630046 0xd430186890092))) (q (q (w 0x14c0178041044a 0x70c073800102fa 0x29401780c28047 0x6000817d0046) (w 0x425480e7006d 0xab2000c1c3005e 0x872011c4a502fe 0xbe3c880010056)) (q (w 0x1bf442d88af13a1 0xd442e874100f2 0x7bc3a3861301ca 0x3c0e185cd0832) (w 0xac0178c490952 0xda40f1400f8002 0x81c342842f07ce 0x40158c490386)))))) (q (q (q (q (q (w 0x8cc15b4001801e 0x1734544400f8056 0x55c028810e805f 0xf044ad81d3010a) (w 0x184c342880b141a 0x85c0da825b01e2 0xd1c01881ef040e 0x6000871e806f)) (q (w 0x26bc57c80f5080d 0x129403c82c110de 0x65400085cd02b2 0x1b62f3862280c7) (w 0x7ac02240a5831e 0x1162e6803500f2 0x89a05cc85d0df1 0x15cc0be40c38bba))) (q (q (w 0x2852066c001018b 0x249c1e38347141a 0x1d2c681870081ab 0xdc508879481cb) (w 0x69c428892681d3 0x2c5c044866681eb 0x3545068a3506fa 0x249c1a387af078e)) (q (w 0x4161e7825a81f3 0x1040f785f100c5 0x10c0be811301c6 0x1e9a031c1f3040a) (w 0x18c0ed865b0bb2 0x232a031c1f3040a 0x150457141078116 0x17345da80e31a5a)))) (q (q (q (w 0x17c400f81070002 0x18c3a084a90082 0xb0c053410783ba 0x19ec39b83310df6) (w 0x22dc0ff817f0082 0x29e0f786330e82 0x4e41ad878d1a59 0x38c3d3821b0ed2)) (q (w 0x40c08bb50116 0x17c40f780630e82 0x77408384a90082 0x14cc0e680cc80c7) (w 0x17341f681d506e6 0x12a43c2834716d2 0x77403181b10f36 0xd642058900819b))) (q (q (w 0x19c41bf8247073e 0x2c5c02885e9071e 0x234c1288c4f01e2 0x2ed404580e30176) (w 0x145400e879b0302 0x774020867b0be2 0x336066874100c6 0x37c0a981cd0189)) (q (w 0x4e2062c4a90002 0x2b1206fcaa50436 0x38c46980df039e 0x17340c0808b176a) (w 0x1d0402085f103de 0x18c0d880cd018a 0x18e0ee801d0952 0x254400081f11a59))))) (q (q (q (q (w 0x7fc07182130aee 0x17340c0808b176a 0x18cc02085f10e82 0x2cd40bf819503de) (w 0x74254801f0b9a 0x316031810103ba 0x1e141b283ed03a9 0x12a4031879b068e)) (q (w 0x31606280cd83ba 0x173459a817f00bd 0x3140318101003a 0x1d5202fc0cd03ba) (w 0x316045806394fa 0x1e143aa8a830ecd 0x3cc4a98a7c819b 0x17c42e687550eee))) (q (q (w 0x37e0f786470082 0x3cc3d684550089 0x1d04000875501be 0x17c02085f1018a) (w 0x704126404583ba 0xf5c176817d03e2 0x71a02fc23b0002 0x11456d805f15c2)) (q (w 0x37e41b842080bf 0x37c4128b0b0839 0x62c19a82c10e6a 0x40e3823902d2) (w 0x2b84083c0450056 0x17e022805f15b6 0xac46b823900d1 0x1c8c022800102da)))) (q (q (q (w 0x112c17441158952 0x4540be82330bf6 0x11456d84a90b9a 0x17e0228ae100be) (w 0x20da08ac3110089 0xeec09b80db08ce 0xbb40be802f0846 0x71c1eb818b0582)) (q (w 0x2b6c3c8802b0002 0xbe0228ae1008a 0x4540be830f0089 0x2b6c01781070233) (w 0x2574362402f808a 0x45608a8ade824b 0x1a4408c87230249 0x12a456d80410be2))) (q (q (w 0x114015805f005e 0xac22580c4805f 0xbc022805f8e82 0xac34b8826805f) (w 0x235c000800d0476 0x4006823b02d2 0xbc0228adb038e 0x11456d8106805f)) (q (w 0x2b840178001001a 0x17c4066400d808a 0x316015802f8082 0x45400684a9008a) (w 0x24415c400d808a 0x34000819505c6 0x24621f8300808b 0x8e2e686470045))))))))) (q (q (q (q (q (q (q (q (w 0x24240819b1069 0x16c5b3806113ee 0x17340ca817d046a 0x34e4244405b801a) (w 0x240cd839680c3 0x43ef800d0916 0x45656d81c6820f 0x11402d802103b9)) (q (w 0x340ee84a9000e 0x10ec16580ac8043 0x7bc11281390046 0x7743aa80f30952) (w 0x42a010c0210047 0x774254800d000e 0x40a010c0210e82 0x133c2428a91109e))) (q (q (w 0x7c003802108aa 0x3408881610952 0x5f2010c1dd0002 0x1d8407180af02ea) (w 0x1d7437c83fd10ba 0x19ec2f8800d0002 0x1160ee84a90082 0x4426a85e90d49)) (q (w 0xc6c02a809d12c2 0x1eb43cd87a7137a 0x17c40068785179e 0x81c45d80410d12) (w 0x1643b381dd0952 0x16e0ee84a9001a 0x16a056ccf50ed1 0x1454010897b0d22)))) (q (q (q (w 0x10242f483c280b7 0x2d3404e80b30022 0x26f4081831b00aa 0x1eb43cd87a70f46) (w 0x1e1402c8bcf0ece 0x19ec2f884d9001a 0x1b5402086910d12 0x16c0ee84a903b6)) (q (w 0x8c06b405b8042 0x8e02d875501e6 0xaec02280e3064d 0x10c0a9810d020e) (w 0x34226817d0042 0xbac0ee86ff0952 0x1232006c0230002 0x740108741033e))) (q (q (w 0x8c00082eb03ba 0x740068102803b 0x2a44020884f0be2 0x115426784850952) (w 0x40888161003e 0x14a000c1dd0046 0x43aa80f30952 0x77425480c503ba)) (q (w 0x60ee81111a0e 0x360ca8113171d 0x3200ec001133d 0x8940ab80e300f2) (w 0x2d02006c0410be2 0x4649401f8002 0x257a011c7410043 0x156400640438002))))) (q (q (q (q (w 0x1d1a022c1810e82 0x1d3a029c78306da 0x74552804504b2 0x2be000896880b7) (w 0x1d0a02dc09300b5 0x7bc331876508d6 0x24c02b831a8127 0x24c02d80528127)) (q (w 0x4e4022405380b6 0x1d14079831a80b7 0x14c3ab876900b6 0x1bcc1f78ce080a7) (w 0x34695405b8002 0x7bc309811d0f52 0x24e58381b8801b 0x173a059c01f0e81))) (q (q (w 0x5ac3ff40c58002 0xfbc08b8c470df2 0x1ea206bc18100ce 0x1d02081ca2d010a) (w 0x84c1608b710ea2 0x104466880f0be2 0x5c0368190820f 0x11ac3aa40178346)) (q (w 0x22c111824e80db 0x42e3a087a5074a 0x48c3f780171131 0x1140458067024e) (w 0x18cc26f82a1040a 0x6bc17e401783de 0x4463118190821b 0x2bc00e8ba10215)))) (q (q (q (w 0xf1c3f8410b8002 0x44e3ad801d0ec2 0x1d0208cc0011741 0x44c08581190612) (w 0x44e08c87408217 0x74085878b0752 0x89408b83828217 0x74030412d8002)) (q (w 0x41a030c10b0ed6 0x41e02980610932 0x1e4045847d0e81 0x42c54580348217) (w 0x131c1dd856b0ae2 0x4020867b086a 0x11447b8d508217 0xc0c16c87670e3e))) (q (q (w 0x25c400085010216 0x15443d689a1020e 0x41e05780610202 0xca2085c3a90ec1) (w 0x41c58187411492 0x2bc08081db0cb6 0x1d5c00b876e8203 0x16a00bc0af0202)) (q (w 0x117447b8249001a 0x33c46480d716f2 0x154464989a10e82 0x1524132400d8002) (w 0x42c4668223042a 0x7bc00681190e82 0x5c1508061015e 0x68c088400d80a6)))))) (q (q (q (q (q (w 0x3c444c81fd0bce 0x19c31981270246 0x6cc04581ef008a 0x343ab876f0192) (w 0x3615080af09be 0x343aa836d0f59 0x32543a0400d8eee 0x24ec22381de802f)) (q (w 0x1161e38a11124e 0x24dc03b806f0e11 0x43a029c001008e 0x1d04582808b06e6) (w 0x1e6c00181b100a6 0x16e3d68001008e 0x196c02d806d0f59 0x16e3c8800d03b6))) (q (q (w 0x76c34c86c10089 0x14543cd87ad0f4e 0x1163c8805b001a 0x14f2029c0530f35) (w 0x31fc46686bb042a 0x2df41b083930302 0x2c0298741139a 0x1e8c269855d008e)) (q (w 0x454886b30f36 0x1eb40f7866300da 0x2e00680450ece 0x1e4400580650f4d) (w 0x7dc02586788017 0x23dc39a8cb705e6 0xb4c16c82d70e3e 0x1042f8880f119a)))) (q (q (q (w 0x1eb428a80010ece 0x44d940458016 0x328c130834c80a7 0x1c7c47b8735023a) (w 0x203c16982d905ae 0x1143b381ef0be6 0x11600087ad0016 0x1042f8810305e5)) (q (w 0x44130809280b7 0x328c0fb81d90096 0x17c4179891d0f52 0x12e0f785f30082) (w 0x1c7c3848b990e69 0x233416c822f0096 0x1eb40058515101e 0x402287a70ece))) (q (q (w 0xb5c114818c8017 0x233423583a905a6 0x105c4b08019101e 0x1e9c00587a309a6) (w 0x81c32d88bb0f36 0x1143d6800d03b6 0x4fc493400b8eee 0xdec2428d0a808b)) (q (w 0x1a6408b84ad090e 0x1e6c020868903b6 0xf9c31b404b8002 0x23dc24c871f195a) (w 0x47439a804b0f22 0x1d9c3d680410d12 0x40068951022e 0x12b424383008097))))) (q (q (q (q (w 0x302030c7a70f36 0x11fc1b9810f02a2 0x1cd403087910932 0x4743d6804b0f36) (w 0x344a8845f0ece 0x12e00081170016 0x214116822913b5 0x154c12a4061919a)) (q (w 0x1be03d80c280cb 0x5f203bc1810165 0x57401d8cdd01b2 0x36c03787090776) (w 0x13439a86bf01da 0x1e402c8791008e 0x196c3c283d50022 0x1042f881db0d32))) (q (q (w 0x46000822501c6 0x2f3c439817f011d 0x2c00887a70f36 0x22ec0ed865b0ece) (w 0x38c0f785f3040e 0x12c3d6800d044a 0x4602085f1019a 0xee000859d02ad)) (q (w 0x24438f82490f21 0x1e9c3cd8bcd01ce 0x8942f881570076 0x2c00687ad0082) (w 0x1d0a005c0110096 0x1440bd400d81e6 0x4658b83b9071e 0x6fc01a80bf1a45)))) (q (q (q (w 0x39c65987108077 0x4e42748ab5090a 0x1d5c3b4831b0ede 0x11e00080410d22) (w 0xeca005c00b0eed 0xd1c236810f1372 0x96c2148d3c8097 0x1042f88bb50cf6)) (q (w 0x16623785c8809b 0x32e2037c4690e91 0x1a242d0407b8112 0x1e140a18766811f) (w 0x1a2421e80f88123 0x10434c84090cf6 0x24e0ed825b04e6 0x1d2048c091005d))) (q (q (w 0xf742b0833f028e 0xe1c1fc80090332 0xc6416d84eb0702 0x1e9a03ac55501ba) (w 0x7408c87410752 0x3c40a08a38815f 0x4bc05d8037189e 0x1d04045818100ce)) (q (w 0x1d74020867b1926 0x28e40da40bf8002 0xdcc0bf81288187 0xd1c087801104da) (w 0x2adc06184850f36 0x38c07680f1022e 0x117c097803502ae 0x4020867b0be2))))))) (q (q (q (q (q (q (w 0x30c51a85e88023 0x1a2413983bd075e 0x32604280890082 0xda066c1510211) (w 0x28d42f480379472 0x3243cd8347141a 0x19ec0088089010a 0x43a008c0410d12)) (q (w 0x30c3cd8485144a 0x24400880be8187 0x17dc0494011815e 0x24e22f875d0ec2) (w 0x2fe020867b0389 0x55c0788ab7006d 0x1042f8812f006a 0x5141de80b08193))) (q (q (w 0xd1c51a80a3006e 0x2c2051c0410d12 0x1a6405183c707b2 0x2142f4834703b6) (w 0xd1c51a80c90112 0x24c3cd80410d12 0x2bc048845f0022 0x3b45078a388023)) (q (w 0x3d45084093941a 0x1d842fb83470182 0x19ec0ed86990eba 0x2fc3d340a38082) (w 0x1e5406680c08163 0xd1c04980c0817f 0xf1c50889270f36 0x19ec05180b1017e)))) (q (q (q (w 0x117c0ed80410d32 0x2440088021015e 0x3c455b80c28023 0x604033812f022e) (w 0x1d04000808b0ece 0x1e4404880af0022 0x8601d82248023 0x2243b380610f4d)) (q (w 0x216a01dc0f3006a 0x17b41938c210582 0x10342304061840e 0x217403087590df2) (w 0x3cc5da861f0e82 0x1d5400080410be2 0x2ed419640918056 0x407980410be2))) (q (q (w 0x1d3467b832c8127 0x1c04987470e86 0x1e000802b0122 0x2322048c1a50149) (w 0x2ec2051c4c91112 0x5bc05140a582ce 0x2fbc06540a38002 0x1e0158755000e)) (q (w 0x15442838a010ded 0xac1dd8ba70792 0x2c621f812c815f 0x30840918091055d) (w 0x267c06f409184ba 0x40158093000e 0x2e8402687408187 0x24c3a480c3015e))))) (q (q (q (q (w 0x1e000802b000e 0x1d02026c16d11f9 0x25447a409381f6 0xfda04ac0010146) (w 0xaba057c02b0502 0x61c10f821911b6 0x30e093879b105a 0x2c34325844105bd)) (q (w 0x20c1c180b10342 0xc8c061878b052a 0x17b43d181b30056 0x7bc2f98633040e) (w 0x2574091811701e6 0x1042f88a7d010e 0x236a041c0010e82 0x13e2061c21f0432))) (q (q (w 0x1e8a041c0070106 0x2be0418741015e 0xc9465f80870185 0x49c552882d030e) (w 0x81c2f681b30f86 0x2bc1fb81ef0c66 0x20c3a087a3000e 0x14e40d784148107)) (q (w 0x24426985850516 0x308415780130bce 0x17b40f980f3006a 0x48c09382070d96) (w 0x28f2009c7a704ba 0x1e640af826b107a 0x24600388790e2e 0x244079812b0181)))) (q (q (q (w 0x2c41c184350882 0x1e443d1801301e6 0x408b84f90106 0x1042f8895d12a2) (w 0x32c009c01f09f2 0x5a446a8170803f 0x1bf40a880e10582 0x224421382af0552)) (q (w 0xac09587c3154a 0x1c10385ed0e82 0x2454493408384ba 0x1d0408b82810116) (w 0x112408240918002 0x19ec0488180815f 0x1d040ed80410d32 0x4c3a4802b0e9e))) (q (q (w 0x4649802b003e 0x10140da401380be 0x36015800c803f 0x1d9a02fc2670559) (w 0x17c15740138026 0x1260248187010e 0x2140ab80511651 0x554024815880a3)) (q (w 0x308a024c6130c8e 0x1d0437c885b001e 0x17c4006806710ba 0x3e00380130082) (w 0x5cc38981fb0ba1 0x89418d8aa50f86 0x15e015805680bf 0x84203bc28100ed)))))) (q (q (q (q (q (w 0x974157817f1452 0x7bc2f982070bda 0x24a042c03500f2 0x20a043c01300ce) (w 0xac112828100c2 0x3c02b80870026 0xc6c06087c280c3 0x184041c007044a)) (q (w 0x3e0078057010e 0x21c026802b1891 0x23a030c013001e 0x1d743ac8041001a) (w 0x1aa006c061000e 0x3cc19381bf0582 0x343aa801304ba 0x3600780610056))) (q (q (w 0x1be411d841b00a5 0x187c42e874102ce 0x7bc07985f10092 0x1c009875d0082) (w 0x3cc04140498002 0x184007854f0092 0x18403b400d801a 0x1d62006c02b001a)) (q (w 0x482007c75d0b42 0x45c05240498002 0x3dc457831e80a7 0x1be403c80618472) (w 0x1d0c079885d006a 0x3400380410be2 0x14c112406b8056 0xac009875501e6)))) (q (q (q (w 0x214060872a80a7 0x1042f8845f01e6 0x1de029806b000e 0x1ea403c80610e61) (w 0x1ac02980770e42 0x3400380410be2 0x8e419540618056 0x32a035c249012a)) (q (w 0x186015875500c2 0x1fc1f0816f00d5 0x156c0098225006a 0x14c003800d00c2) (w 0x10d416088aa80d7 0x1cc4051809510b6 0x1d3c39082b10f52 0x14c03580f30e86))) (q (q (w 0x76c36a80410be2 0x1842ad802b0026 0xcaa006c007001a 0xe40ab40618476) (w 0x1d04033808b01e6 0x3402688ff00c2 0x4c01580410be2 0x21741f0400d80a6)) (q (w 0xe602085f1044a 0xe407982b10e85 0x1042f8800d02de 0x3602980130056) (w 0x1d8438785d10ec9 0x312421a805f0eba 0x345cc84a108c2 0x4c015875502ce))))) (q (q (q (q (w 0x2e2003c001000e 0x340038057064e 0x11a2003c0410be2 0x13e400680070e46) (w 0xcd414b82f6800f 0xbc447b802b048a 0x2b2a01cc00102ce 0x3cc01c8035064e)) (q (w 0x34009802b0eaa 0x1940244039800e 0xe439180070026 0x1d1a003c115001a) (w 0x5bc2348743084a 0x3401c8723000e 0xd82003c0130056 0x1b2c2c483e7182e))) (q (q (w 0x1332006c001040e 0x426340138002 0x126000847e8073 0x11e2026c0010905) (w 0x447640538002 0x17e0008b3c80af 0x46a030c0011965 0x447b40658002)) (q (w 0x1de00084a080d7 0x6a000c00108e1 0x1c245e787850796 0x72c3a040838f4e) (w 0x21e0c98740810b 0x1d02047c1c90e81 0x3f43a0409191b2 0x2565a887408127)))) (q (q (q (w 0x1d02052cb2b0e81 0x2bf43a040b984de 0x32613187408187 0x1d02065c4730e81) (w 0x2843a040cd980e 0x29e0f980a68143 0x1dda067c0070015 0x59403b40d7800e)) (q (w 0xee01d80d680ef 0xea06cc1970f35 0x117c06c40db8086 0x134c08682a281b3) (w 0x97445d81ef0be6 0x203c3cd82070d96 0xec2ae80cf0b5a 0x36c3b380d70f46))) (q (q (w 0xa8406c802e81b7 0xbe01d801d01b6 0x764116828500b5 0xbcc4668291101e) (w 0x1ea4385403b823a 0x2d600380b480b7 0x35a06cc02f0ea9 0x35e06c80070022)) (q (w 0x201dc03b0e59 0x25b40188725086a 0xb4124871101ce 0x162000c0070eae) (w 0xa40718031086a 0x9b4271817f0a02 0x1dc01d84d3068e 0x36405982170fa2)))))))) (q (q (q (q (q (q (w 0xb634782168053 0x202c00087670052 0x33c0f78613042e 0x92414d402981ae) (w 0xb9c380403180ee 0x1c014876d0062 0x33c0f7861301ae 0xbac17789208053)) (q (w 0x1a2400780e3188e 0x184388400f8082 0x4e40fc88f1090a 0x30bc0844031800e) (w 0xc401dc0d700ee 0x7bc30980d701b2 0x1c0a018c029019e 0x2cc1fe86fd0da6))) (q (q (w 0x10434882171016 0x33c06c800f0062 0xec055400f8052 0x3c3b6875d0f86) (w 0x3640f786130052 0x3e3d380cf000e 0x302014c2491891 0x74439a4031988e)) (q (w 0x117c03b82490062 0x85c405800101b2 0xc606b81ef0c26 0x1e6c00780cf005a) (w 0x11540b080c6805b 0x264438d83bb12ca 0x184c0738705076e 0x7bc06080311016)))) (q (q (q (w 0x2c09880bf042e 0x1d3c3b887610f2a 0xbc003845f005a 0x11a005c00f01ae) (w 0xefc025400f800e 0x1dc1bc83750e46 0x85c40587590ebe 0xea016c0410d22)) (q (w 0x3c01680d90016 0x35c00580cf0166 0x3c04187a2801f 0x1e6c3d380b30016) (w 0x1c1d487448017 0x1c92007c02f0e9e 0x1c3ab808b0f52 0x1c000876c805b))) (q (q (w 0x22dc466400181ae 0x35c00380770063 0xea404c403b8016 0x202c2f880010076) (w 0x1c06782170082 0x2b43ab40018016 0x1c018403b800e 0x30bc0c040318016)) (q (w 0x42c06b803100ee 0x33c02085f10076 0x44c000c00b0002 0x2d2007c00f0017) (w 0x1dc40b80a700ea 0x35c045803b005a 0x25ec2f8800f0002 0x33c10b881b000e))))) (q (q (q (q (w 0x600583a90016 0x1c04c80770e6d 0x2c067800103de 0x22c02d400181ae) (w 0x74000400b9146 0xb60118000801f 0xbc00380110ea9 0x19b400f895a8023)) (q (w 0x2c5c4d283c11472 0x184c4058689024e 0x85c0208181025e 0x1dac045876d03de) (w 0x4600380110eae 0x7e003808b0675 0x22c37c824905d1 0xcf2017c00100d6))) (q (q (w 0x22c3d48c310492 0x23343098221005e 0x44035801f03de 0xb2000c001005a) (w 0x1c03840118022 0x233403b81e0803f 0x25ec2f8800b1146 0x25ec2f8801f004e)) (q (w 0xb400080cf000e 0x9b2000c00f0022 0x1e3cd87a3179e 0x123a005c2fb0001) (w 0x1d5449383b101de 0x1a64269836112c2 0x1f440f7861303b6 0x1e9c3cd80af042e)))) (q (q (q (w 0x2b6c39a87ad001f 0x460d587a30f22 0x105c01082a70019 0x1ddc3cd82cb09a6) (w 0x85c3e8845f0eaa 0x1cd409d87a70016 0x43d187ad001e 0x360d580110f22)) (q (w 0xd405d804f036d 0x7640b1807902ae 0x2aa40bf80190426 0x134c281841712c2) (w 0x7bc30981db0d82 0x1e6c00582170fa2 0x1cd43d687a7001e 0x343d1879115b6))) (q (q (w 0x1b43bb400d8166 0x1eb40ed865b001f 0x3ac366400d801a 0x45c1f38225050e) (w 0xd841b9804900a6 0x14426984850812 0x1d543cd8a11124e 0x7bc30981db0d32)) (q (w 0x81c36582171016 0x24c13f805e8023 0x660008ac1061a 0x200fc09f0001) (w 0x2140004021861e 0xb607f8000804f 0x2017c13d0001 0xc340004031860e)))))) (q (q (q (q (q (w 0x11e0a780008077 0x2024c1bd0001 0xc44000404b811e 0x166182800080a7) (w 0x202dc00b0625 0x20400040618376 0x1b612f800080d7 0x2038c0930001)) (q (w 0x2fdc0004075812a 0x2063fd800080ef 0x2041c3450001 0x341c0004085922e) (w 0x24e0648000811f 0x204ac3990001 0x1bbc0004099878a 0x29e0658000813f))) (q (q (w 0x2055c3ff0001 0x33400040ad9582 0x2d65628000815f 0x34a000c1830001) (w 0x2c01f40bf8016 0x1e7406a87928017 0x76c34c845f0f12 0x10434482171016)) (q (w 0x443d3403f8166 0x342d6803f0f22 0xb9c37b400d8356 0x3e2008c7450e9e) (w 0x3a42c9843d086e 0x85c40581db0d32 0x117c11280410d12 0x1d3a01fc019022e)))) (q (q (q (w 0x184c037803f12ba 0x3400c811703de 0x5241b7400d8166 0x294201fc0af005a) (w 0x2c4105406f980a 0x37c3c8845f01e6 0x1b40be40b1801a 0x2cc05884d90092)) (q (w 0x1e400b40b1801a 0x10fc0798096802f 0x25e06f87ad0f22 0x3cc53e8017055d) (w 0x1d5400bc6470c26 0x31e128883f0183 0x84c578832900b5 0xec12880c70182))) (q (q (w 0x3064ae875480b7 0x76c32d805b022e 0x25c03681ef0c26 0x3405984d90162) (w 0x1e246728786801b 0x85c3e880650f1e 0x2945c6405b8f4e 0x1943c3800912b6)) (q (w 0x24c1f380410d12 0x16c023831900c2 0x16e059800d09b2 0x1240be82e505c1) (w 0x196006805b00c3 0x29405082b30135 0xbc0048001010e 0x16c032803b0126))))) (q (q (w 0xb041774001801a 0xac3bb802f901e 0x1e44006805b0002 0x21c04c81628003) (w 0x24c190800903d2 0x4023831905b6 0x136402d8065010a 0x8c006802b0166)) (q (w 0x3602c807c8003 0x11e02c88dd0171 0x229c03a4059818a 0x3cc008405b911e) (w 0x1c403a4035806a 0x114508405b80b6 0x1a640f78613078e 0x116020867b03b6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126458871373870),(3,128658296430630),(5,896300930824261701660527640582),(6,1117016964482818162),(7,175934746837113),(8,1080969475900178486),(9,123709555343520),(11,15975673094829068664878),(12,70730240941108692509417518),(13,58829979648070),(14,1974503),(15,12148170866),(16,1581237),(17,1974318),(18,1499200),(19,15771983918),(20,1013430324896604183),(21,1581239),(22,98415552807026),(23,9187559539073776246849),(24,1466523),(25,1121520566727778418),(26,1080969475900178446),(27,1837531876798767180),(28,123709823844560),(29,11946770586),(31,68312389252322244730699822),(32,428),(33,1974507),(34,62128917274651),(35,9150661537430588244014),(36,11611234350),(37,11476754478),(38,120410617757850),(39,58830448975883),(40,1504359513288613899),(41,1581229),(42,19193880587),(43,120410617782426),(44,1117009267296976942),(45,8670987648018257174574),(47,1053962723422060682),(48,9187559539074045141038),(49,19194626062),(51,385046),(52,12214992922),(53,93468824330354),(54,136904365744242),(55,9150233644883889504311),(56,819739803905843246),(57,450607),(59,12282388652),(61,19193585671),(64,864790096448290970),(65,100616723710066),(67,100616522227758),(70,79724190720046),(71,157),(72,16040878126),(73,120408469757998),(74,100615649935474),(78,1558433506752421907),(79,123709756276893),(81,1013430327178698897),(83,131957167767598),(84,101167352135706),(85,124259445170290),(86,12148097178),(87,94018043166766),(89,1925166),(90,100617327558790),(94,6107512851),(95,15975393808429112016902),(96,19194626074),(97,475423987815078567284822818862),(98,238),(104,124259109585010),(114,1288155949480149094),(137,1892398),(146,104582635988237757262487578),(153,183625354657799),(154,896338109720888330699430953002),(163,120410819158130),(165,134704335839346),(173,9187559540726467010744),(177,792727004046802990),(188,222104838832168),(192,385050),(194,136905641074802),(206,21475369016),(214,15435759638),(216,15436898419),(223,30790016974870),(237,413),(247,432),(257,14315155339691296514137),(260,1035947768713789462),(267,424),(274,213014),(292,123709756219537),(299,1053968771272278030),(332,1116998272919207960),(338,1117024661869609072),(366,1017933374499733618),(407,193520556793933),(408,29058670640),(429,6107144206),(432,58830449360938),(434,15705260107),(439,124258908258418),(453,128656887865482),(469,33853944681715447718035462),(497,97318390079534),(510,183626025984017),(522,517973337956999210),(534,1540357528612438098),(556,130872971774374953070288910),(565,175929981149239),(570,5503500310),(587,100617260679225),(595,1116998272919207993),(664,7674638263315078430856),(713,126456051843095),(720,1540294301392265238),(750,213856219643910),(755,222652312666118),(760,3514655),(777,3547423),(797,188031924060182),(803,3547447),(817,3547457),(829,3514703),(836,3514711),(840,3514715),(859,3481963),(920,100065222246415),(986,1581084),(1000,3481959),(1031,532536),(1037,3481903),(1055,106114953125934),(1061,79724190687278),(1095,16040943662),(1119,136904298930380),(1124,123709890977992),(1126,532528),(1127,9187577558973267247304),(1171,193521630584924),(1178,1396217593001820182),(1198,19193585690),(1205,170428060852274),(1217,2351296),(1230,157236270129181),(1287,15090940898555117887506),(1288,7584096344),(1337,1121530462131069129),(1342,19193585678),(1369,7464521000374109698301080084422710),(1400,105565130203292),(1417,1071953477867257895),(1436,126456722677824),(1447,1504261105521393678),(1457,123709286916241),(1498,19193520150),(1511,1884231),(1530,1013430877135913114),(1538,136349106503695),(1540,136903225057464),(1563,1008926170479853643),(1567,16175194158),(1572,12215058455),(1622,1013430877135978650),(1650,13208413755560453562471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568572 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x14403d80bd0015 0x1e6c3d1836509a6 0x6c405387a70f0a 0x10433d81ef0c26) (w 0x1463aa82170d6e 0x3cc10480450f4d 0x1d540f7861312ba 0x1163c8800100a2)) (q (w 0x112028c1b100b5 0x27450740458046 0xcbc1a385a1006e 0x184c3c9877d078e) (w 0x1a2433d869903de 0xde0ed80410d22 0x80c05e80150bb9 0x6c02a8927169e))) (q (q (w 0x19ec1e38a1106f2 0xdc3c286130d32 0x1e9c0f781db0082 0x2a00ac0b30002) (w 0x2e1bc84d30266 0x2a00ac0230029 0x17c433d86b700aa 0x30dc02080bd042e)) (q (w 0x543c387790f12 0x2aa005c0010166 0x2c00080b309b2 0x33943814001808a) (w 0x29f407283fd180a 0x10433d85f10146 0x1eb2005c2170fa2 0x1e9c005877708d6)))) (q (q (q (w 0x10b421a87550046 0x1041f3865b0d12 0x1c4013805f03b6 0x2cc00c400b8002) (w 0x840be400b8016 0x12540a38cac802b 0x6e025803e8033 0x2b401bc05302f9)) (q (w 0x2cc26c801b007f 0x31240df40458016 0x1d5404f8161094e 0xec12880450186) (w 0x2c05984d90036 0xdc01a40458002 0x30fc0228079011a 0x1ac00480ad018a))) (q (q (w 0x2c05984d90036 0x10d4344842c8013 0xe2c01c401b8082 0x2acc3a2403597ea) (w 0xa940ac8a7d0b26 0x1042f881db0d82 0x11d41658b38806f 0xdc398815112d6)) (q (w 0xde03481ef0c8e 0xdc3cc806f0ea5 0x400c8058806f 0x111414c400b8016) (w 0xdc3448249085a 0xfc0628c3f0082 0x2c3d6803b04a2 0x24001805f07ce))))) (q (q (q (q (w 0x1dba004c0010166 0x12400a400b826a 0x49408f87b48033 0x1e1402086910be2) (w 0x196c007800900a2 0x32007c7ad03b6 0x9c26c800f0042 0x3cc03d80be801b)) (q (w 0xde06880468043 0x29f401080791625 0x12c01680370eaa 0xb7400f817c8043) (w 0x1401384d90092 0x7bc26c800f0042 0x9c00480410be2 0x84c4668776800b))) (q (q (w 0x18a002c00d000a 0x1dda004c0410be2 0x360ed865b08d6 0x9443aa801703dd) (w 0x20fc006400f8076 0x1eb40568755001e 0xa41124005800a 0x302006c11700d2)) (q (w 0x45c007c0410be2 0xfa002c005003f 0x18ea00cc01f0032 0x17c1f3875501e6) (w 0x29c03880410d12 0x400680230362 0x1e142d0879a803f 0x104344875501e6)))) (q (q (q (w 0x52c539401f803e 0xd41cd809307ca 0x223c0118cad17ea 0x1740614021818a) (w 0x13402f80030096 0x2041b385c30296 0x2d8c01084991192 0x244019806d111e)) (q (w 0x1240be4003818a 0x2bc401e85308043 0x20401080c30642 0x234425802c804f) (w 0x42013c081004e 0x2bc412881ef002e 0x232404080270042 0x6400180390932))) (q (q (w 0x314048806d0046 0xe0008005003e 0x22fc02b83e70035 0x3400080050006) (w 0x61446740038002 0x11d2006cb6307b6 0x461b783e7179e 0xaac160815b0b91)) (q (w 0x191c01c801104a2 0x3c0a8875503de 0x8c06280910012 0x5e0008005003e) (w 0xf9412889351811 0x191c00683a10022 0x53439a400d83de 0x267400b800d0026)))))) (q (q (q (q (w 0x5442f887550412 0x8c004800f0082 0x7c00180c50122 0x6b2001c001000a) (w 0xc21a84551892 0x1c22001c001000a 0x5fc00340058492 0x8bc002871e8013)) (q (w 0x1ddc40788cd05b2 0x1e9c01580010f5a 0x125c40740018006 0xd6c04485e6800b) (w 0x23c141873502f2 0x23340d4822902fa 0x1243d38055101e 0xac00580410be2))) (q (q (w 0x6ac3c282170d6e 0x12006c4d90156 0x3405b80af010e 0x6ac10b86b70016) (w 0x136400180ab0056 0x1fc1e58256800b 0x2cc00080048017 0x16001804900ee)) (q (w 0x1da004c0090105 0x23405a400d87c6 0x3400481631096 0x1401d800b0e12) (w 0xc3d380b30002 0x1603080028003 0x20c3bb802f0075 0xc0158001000a)))) (q (q (q (w 0xb0405440018046 0x45c0f78663033a 0xc01587770002 0xc01880008007) (w 0xe4c1d540018226 0x80420a83610312 0x2001c2171036 0x19a002c75500e6)) (q (w 0x88c04581ef08b2 0x2e01280048013 0x1e9c00080050012 0x22006c01d0013) (w 0x7d4003400f8086 0x134c10a804f0006 0x2ec3cd87a30662 0x157404580670302))) (q (q (w 0x24007800103de 0x252001c00b001a 0x2ed40ab80e3022e 0x404580030002) (w 0x52000c0051306 0x100a6 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h43 h55 h59 h61 h62 h79 h84 h94 h95 h107 h123 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2568572 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1155 u31 31) u55 55),Z2117,Z3434⟩,⟨(R u39 Z310 39),(R Z1286 u81 81),(R Z2327 u125 125),Z3716⟩,⟨Z565,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2647,Z3912⟩,⟨Z922,Z1886,Z2932,Z4130⟩⟩,⟨⟨(R u65 Z117 65),Z1190,(R u98 Z2161 98),Z3500⟩,⟨Z388,Z1341,Z2370,Z3765⟩,⟨Z628,(R (R u94 Z1552 94) u126 126),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1942 98),(R (R Z2991 u50 50) u62 62),Z4160⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1223,(R u43 Z2230 43),Z3575⟩,⟨(R u1 Z424 1),Z1394,Z2470,Z3826⟩,⟨(R Z665 u79 79),Z1746,Z2783,(R (R Z4033 u62 62) u126 126)⟩,⟨Z1053,(R u39 Z2016 39),Z3117,Z1053⟩⟩,⟨⟨(R u65 Z238 65),Z1254,Z2281,Z3618⟩,⟨(R Z510 u66 66),Z1421,Z2604,Z3875⟩,⟨Z816,(R u98 Z1827 98),(R Z2880 u55 55),Z4061⟩,⟨(R u82 Z1103 82),(R Z2058 u103 103),Z3319,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1176 u95 95),(R u34 Z2128 34),Z3460⟩,⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1302 18),Z2331,Z3722⟩,⟨Z598,(R u94 Z1481 94),Z2679,(R (R Z3917 u62 62) u126 126)⟩,⟨Z936,(R (R Z1900 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z4136⟩⟩,⟨⟨(R u65 Z127 65),Z1197,(R u43 Z2179 43),Z3536⟩,⟨Z398,(R (R Z1363 u31 31) u59 59),(R u127 Z2411 127),Z3787⟩,⟨(R u15 Z633 15),(R (R (R Z1630 u16 16) u30 30) u31 31),(R Z2747 u125 125),Z3952⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R (R Z3016 u114 114) u126 126),Z4165⟩⟩,⟨⟨(R u1 Z205 1),(R Z1230 u84 84),Z2240,Z3582⟩,⟨(R u65 Z447 65),Z1400,(R Z2484 u128 128),Z3835⟩,⟨(R (R Z695 u16 16) u30 30),(R u43 (R u39 Z1764 39) 43),(R (R Z2801 u114 114) u126 126),Z4041⟩,⟨Z1063,(R u39 Z2020 39),(R (R Z3122 u123 123) u128 128),Z1063⟩⟩,⟨⟨Z261,Z1262,(R (R Z2299 u47 47) u61 61),Z3635⟩,⟨(R u43 Z522 43),Z1427,(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z820,(R u98 Z1838 98),Z2891,Z4069⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u43 Z2065 43),Z3327,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1181 u95 95),(R u34 Z2137 34),Z3465⟩,⟨(R (R Z348 u79 79) u103 103),(R u94 (R u82 Z1319 82) 94),Z2344,Z3739⟩,⟨Z615,(R u94 Z1528 94),(R (R Z2697 u84 84) u114 114),Z3925⟩,⟨(R Z941 u17 17),(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨Z139,Z1205,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3542⟩,⟨Z403,Z1369,(R Z2456 u47 47),Z3800⟩,⟨Z643,(R u94 Z1646 94),(R Z2751 u125 125),Z3958⟩,⟨Z1037,(R u39 Z1971 39),Z3087,Z1037⟩⟩,⟨⟨(R u1 Z212 1),Z1235,Z2266,Z3593⟩,⟨Z460,Z1406,Z2488,Z3848⟩,⟨(R u15 Z735 15),(R u34 Z1800 34),(R u127 Z2837 127),Z4047⟩,⟨(R Z1070 u81 81),Z2031,(R u63 Z3269 63),(R Z1070 u81 81)⟩⟩,⟨⟨Z283,Z1271,Z2306,Z3670⟩,⟨(R u43 (R u15 Z530 15) 43),Z1436,Z2630,Z3895⟩,⟨(R Z824 u79 79),Z1850,Z2904,Z4075⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u43 Z2080 43),Z3337,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1186,(R u98 Z2152 98),Z3491⟩,⟨Z353,(R u82 Z1329 82),Z2359,Z3758⟩,⟨(R u15 Z619 15),(R u94 Z1538 94),Z2719,Z3935⟩,⟨Z963,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z4156⟩⟩,⟨⟨(R Z165 u2 2),Z1216,(R u43 Z2226 43),Z3560⟩,⟨(R u1 Z411 1),(R (R Z1389 u95 95) u123 123),Z2462,Z3809⟩,⟨Z653,(R u98 Z1735 98),Z2757,Z4019⟩,⟨(R Z1046 u17 17),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3096 u59 59),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),Z1242,(R Z2270 u107 107),Z3613⟩,⟨Z497,Z1413,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3861⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1810 34),(R u127 Z2850 127),Z4055⟩,⟨(R u18 Z1077 18),Z2054,(R u63 Z3273 63),(R u18 Z1077 18)⟩⟩,⟨⟨Z300,Z1280,(R Z2323 u125 125),Z3684⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1446 u84 84),(R Z2642 u123 123),Z3902⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1866 39),(R Z2910 u128 128),Z4124⟩,⟨Z1135,Z2109,Z3352,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1156,(R u34 Z2119 34),Z3437⟩,⟨(R u15 Z314 15),Z1288,(R Z2328 u125 125),Z3718⟩,⟨(R Z587 u16 16),(R (R Z1473 u31 31) u61 61),Z2652,Z3913⟩,⟨Z926,Z1887,(R (R Z2933 u59 59) u61 61),Z4131⟩⟩,⟨⟨(R u65 Z118 65),Z1191,(R u98 Z2163 98),Z3505⟩,⟨Z391,Z1343,(R Z2378 u126 126),Z3773⟩,⟨(R u15 Z630 15),Z1606,Z2736,Z3945⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z2994,(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1224,(R u43 Z2231 43),Z3577⟩,⟨(R u65 Z440 65),Z1395,Z2472,Z3829⟩,⟨(R Z670 u79 79),(R u43 (R u39 Z1751 39) 43),Z2789,Z4034⟩,⟨Z1057,(R u39 Z2017 39),(R (R Z3118 u123 123) u128 128),Z1057⟩⟩,⟨⟨(R u65 Z239 65),(R Z1256 u17 17),Z2283,Z3619⟩,⟨Z512,Z1423,(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨Z817,(R u98 Z1828 98),(R Z2882 u55 55),Z4062⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2059 u103 103),Z3321,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨Z88,(R Z1177 u95 95),(R u34 Z2131 34),Z3462⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1303 18),Z2333,Z3724⟩,⟨Z612,Z1490,Z2681,Z3918⟩,⟨Z937,(R (R Z1901 u97 97) u103 103),Z2947,Z4137⟩⟩,⟨⟨(R u65 Z128 65),Z1199,(R u43 Z2185 43),Z3538⟩,⟨Z400,(R (R Z1364 u31 31) u59 59),(R (R (R Z2430 u79 79) u103 103) u107 107),Z3789⟩,⟨(R u15 Z634 15),(R (R Z1631 u16 16) u31 31),(R Z2748 u125 125),Z3955⟩,⟨Z1023,Z1955,(R (R Z3017 u114 114) u126 126),(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1231 u84 84),Z2261,Z3586⟩,⟨(R u65 Z449 65),Z1401,(R Z2485 u128 128),Z3837⟩,⟨(R u94 Z703 94),(R u39 Z1765 39),(R (R Z2804 u114 114) u126 126),Z4044⟩,⟨Z1064,(R u39 Z2021 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1064⟩⟩,⟨⟨Z262,Z1264,(R (R Z2300 u47 47) u61 61),Z3639⟩,⟨(R u15 Z524 15),Z1430,Z2623,Z3884⟩,⟨Z821,(R u98 Z1839 98),Z2897,Z4070⟩,⟨(R u82 Z1114 82),(R u43 Z2067 43),Z3328,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R u98 Z2145 98),Z3467⟩,⟨(R (R Z350 u79 79) u103 103),(R u82 Z1322 82),(R Z2354 u62 62),Z3741⟩,⟨Z616,(R u94 Z1529 94),(R (R Z2699 u84 84) u114 114),Z3930⟩,⟨Z960,(R u34 Z1911 34),(R (R Z2960 u123 123) u125 125),Z4153⟩⟩,⟨⟨Z146,Z1210,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3543⟩,⟨Z404,Z1370,(R (R Z2458 u16 16) u47 47),Z3803⟩,⟨Z650,Z1649,(R Z2752 u125 125),Z3959⟩,⟨Z1038,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3091,Z1038⟩⟩,⟨⟨(R u1 Z213 1),Z1236,Z2267,Z3594⟩,⟨Z471,Z1407,Z2499,Z3854⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1801 34),(R u127 Z2841 127),Z4048⟩,⟨(R Z1072 u81 81),Z2051,(R u63 Z3270 63),(R Z1072 u81 81)⟩⟩,⟨⟨Z287,Z1273,Z2307,Z3680⟩,⟨(R u43 (R u15 Z531 15) 43),Z1439,Z2633,Z3896⟩,⟨(R Z825 u79 79),Z1852,(R Z2906 u128 128),Z4076⟩,⟨Z1129,(R Z2089 u33 33),Z3339,Z1129⟩⟩⟩,⟨⟨⟨Z113,Z1187,(R u98 Z2154 98),Z3493⟩,⟨(R Z377 u16 16),(R u94 (R u82 Z1331 82) 94),Z2362,Z3762⟩,⟨(R u15 Z620 15),(R u94 Z1540 94),(R (R Z2721 u55 55) u61 61),Z3936⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1932 98),Z2965,(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨Z172,Z1217,(R u43 Z2227 43),Z3561⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),Z2463,Z3810⟩,⟨Z654,(R u98 Z1736 98),(R (R Z2778 u50 50) u62 62),Z4025⟩,⟨(R Z1048 u17 17),Z2011,Z3111,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z232 65),Z1247,(R Z2271 u107 107),Z3614⟩,⟨Z498,Z1416,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3864⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1811 34),(R Z2855 u103 103),Z4056⟩,⟨(R u18 Z1082 18),Z2055,(R u63 Z3274 63),(R u18 Z1082 18)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1282 u81 81),Z2324,Z3686⟩,⟨(R (R Z561 u79 79) u107 107),Z1447,(R Z2644 u123 123),Z3903⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),(R Z2911 u128 128),Z4127⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2112 u97 97) u107 107),Z3357,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1161,(R u34 Z2122 34),Z3445⟩,⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1290 18),Z2329,Z3719⟩,⟨(R Z588 u16 16),(R u94 Z1478 94),(R Z2673 u50 50),Z3914⟩,⟨Z934,Z1888,(R (R Z2934 u59 59) u61 61),(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z125 65),Z1192,Z2166,Z3521⟩,⟨Z392,Z1344,(R Z2379 u126 126),Z3774⟩,⟨(R u15 Z631 15),(R (R Z1628 u30 30) u31 31),Z2739,Z3946⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),Z2995,Z4163⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1228,(R u43 Z2233 43),Z3578⟩,⟨(R u65 Z443 65),Z1397,Z2479,Z3830⟩,⟨Z671,(R u43 Z1754 43),Z2795,Z4035⟩,⟨Z1058,(R u39 Z2018 39),(R (R Z3119 u123 123) u128 128),Z1058⟩⟩,⟨⟨Z244,(R Z1259 u17 17),Z2285,Z3620⟩,⟨(R u15 Z518 15),Z1424,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z818,(R u98 Z1836 98),(R Z2883 u55 55),Z4063⟩,⟨(R u82 Z1108 82),(R Z2060 u103 103),Z3323,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1179 u95 95),(R u34 Z2134 34),Z3463⟩,⟨Z329,(R u18 Z1308 18),Z2338,Z3735⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),Z2690,Z3923⟩,⟨(R Z938 u17 17),Z1905,Z2948,Z4138⟩⟩,⟨⟨(R u65 Z129 65),Z1200,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3539⟩,⟨Z401,(R (R Z1366 u31 31) u59 59),Z2435,Z3791⟩,⟨Z637,(R u94 Z1643 94),Z2749,Z3956⟩,⟨Z1025,(R u39 Z1959 39),Z3071,(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1233 u84 84),Z2262,Z3589⟩,⟨(R u65 Z450 65),Z1402,(R Z2486 u128 128),Z3842⟩,⟨(R u94 Z713 94),(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z2805 u114 114) u126 126),Z4045⟩,⟨Z1065,Z2025,(R u127 Z3260 127),Z1065⟩⟩,⟨⟨Z275,Z1265,(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨(R u43 (R u15 Z525 15) 43),Z1432,Z2624,Z3885⟩,⟨Z822,(R u98 Z1840 98),Z2898,Z4073⟩,⟨(R u82 Z1115 82),(R u43 Z2076 43),Z3333,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1184,(R u98 Z2148 98),Z3488⟩,⟨(R (R Z351 u79 79) u103 103),(R u82 Z1323 82),Z2356,Z3745⟩,⟨Z617,(R u94 Z1532 94),Z2700,Z3931⟩,⟨Z961,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),Z4154⟩⟩,⟨⟨Z158,Z1211,Z2223,Z3546⟩,⟨Z405,Z1381,(R (R Z2459 u16 16) u47 47),Z3805⟩,⟨Z651,(R (R Z1657 u95 95) u128 128),Z2753,(R (R Z3960 u62 62) u126 126)⟩,⟨Z1043,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3092 u59 59),Z1043⟩⟩,⟨⟨(R u65 Z226 65),Z1239,Z2268,Z3595⟩,⟨(R Z484 u2 2),Z1411,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3858⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1802 34),(R u127 Z2843 127),(R (R Z4049 u62 62) u126 126)⟩,⟨(R Z1074 u81 81),Z2052,(R u63 Z3271 63),(R Z1074 u81 81)⟩⟩,⟨⟨Z288,Z1274,Z2309,Z3682⟩,⟨Z541,(R Z1441 u84 84),Z2636,Z3900⟩,⟨(R Z826 u79 79),(R u39 Z1854 39),(R Z2907 u128 128),Z4077⟩,⟨Z1130,Z2096,Z3341,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1188,(R u98 Z2157 98),Z3495⟩,⟨(R Z378 u16 16),(R u94 (R u82 Z1332 82) 94),Z2364,Z3763⟩,⟨(R u15 Z621 15),(R (R u94 Z1548 94) u126 126),(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨(R (R Z965 u81 81) u84 84),(R u98 Z1936 98),Z2969,Z4158⟩⟩,⟨⟨Z174,Z1218,(R u43 Z2228 43),Z3572⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),Z2466,Z3813⟩,⟨Z663,(R u98 Z1739 98),(R (R Z2779 u50 50) u62 62),Z4030⟩,⟨Z1051,(R u39 Z2013 39),Z3112,Z1051⟩⟩,⟨⟨(R u65 Z233 65),Z1248,(R Z2273 u107 107),Z3616⟩,⟨Z504,Z1418,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866⟩,⟨Z814,(R u34 Z1812 34),Z2859,Z4059⟩,⟨(R u18 Z1083 18),Z2056,Z3317,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1283 u81 81),(R Z2325 u125 125),Z3688⟩,⟨(R (R Z563 u79 79) u107 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2645 u123 123),Z3908⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114),(R u39 Z1868 39),Z2912,Z4128⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2114 u97 97) u107 107),Z3395,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1168,(R u34 Z2125 34),Z3452⟩,⟨(R u15 Z317 15),(R u18 Z1297 18),Z2330,Z3721⟩,⟨(R Z590 u16 16),(R u94 Z1479 94),Z2678,Z3916⟩,⟨Z935,Z1898,(R (R Z2935 u59 59) u61 61),Z4135⟩⟩,⟨⟨(R u65 Z126 65),Z1196,(R u43 Z2174 43),Z3524⟩,⟨Z393,Z1355,(R Z2380 u126 126),Z3786⟩,⟨(R u15 Z632 15),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2745,Z3951⟩,⟨(R u18 Z973 18),(R u98 Z1948 98),Z3007,(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨Z194,(R Z1229 u84 84),Z2235,Z3579⟩,⟨(R u65 Z446 65),Z1399,(R Z2482 u128 128),Z3832⟩,⟨(R (R Z694 u16 16) u30 30),(R u43 (R u39 Z1763 39) 43),(R (R Z2800 u114 114) u126 126),Z4040⟩,⟨Z1059,(R u39 Z2019 39),(R (R Z3120 u123 123) u128 128),Z1059⟩⟩,⟨⟨Z249,(R Z1260 u17 17),(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨(R u43 (R u15 Z519 15) 43),Z1426,(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨Z819,(R u98 Z1837 98),(R Z2884 u55 55),(R (R Z4064 u62 62) u126 126)⟩,⟨(R u82 Z1109 82),Z2064,Z3325,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1180 u95 95),(R u34 Z2135 34),Z3464⟩,⟨Z332,(R u82 Z1316 82),Z2342,Z3738⟩,⟨Z614,(R u94 Z1527 94),(R (R Z2696 u84 84) u114 114),Z3924⟩,⟨(R Z940 u17 17),(R u34 Z1906 34),Z2958,Z4139⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3540⟩,⟨Z402,(R (R Z1367 u31 31) u59 59),Z2446,Z3792⟩,⟨Z638,(R u94 Z1644 94),(R Z2750 u125 125),Z3957⟩,⟨Z1032,(R u39 Z1965 39),Z3086,Z1032⟩⟩,⟨⟨(R u1 Z211 1),(R Z1234 u84 84),Z2265,Z3591⟩,⟨(R u65 Z452 65),Z1404,(R Z2487 u128 128),Z3847⟩,⟨Z719,(R (R (R Z1794 u97 97) u103 103) u107 107),(R u127 Z2834 127),Z4046⟩,⟨Z1069,Z2028,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1069⟩⟩,⟨⟨Z276,Z1268,Z2303,Z3665⟩,⟨(R u15 Z529 15),Z1433,Z2627,Z3886⟩,⟨Z823,(R u98 Z1841 98),Z2901,Z4074⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u43 Z2077 43),Z3335,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1185,(R u98 Z2151 98),Z3489⟩,⟨(R (R Z352 u79 79) u103 103),(R u94 (R u82 Z1325 82) 94),Z2357,Z3756⟩,⟨Z618,(R u94 Z1534 94),Z2707,Z3934⟩,⟨Z962,(R u34 Z1918 34),(R Z2962 u123 123),Z4155⟩⟩,⟨⟨(R Z164 u2 2),Z1212,(R u43 Z2224 43),Z3553⟩,⟨Z406,(R Z1388 u95 95),(R (R Z2460 u16 16) u47 47),Z3806⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2756,Z4018⟩,⟨(R Z1044 u17 17),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3094 u59 59),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),Z1241,Z2269,Z3596⟩,⟨Z486,Z1412,Z2525,Z3860⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1803 34),(R u127 Z2847 127),Z4050⟩,⟨Z1076,Z2053,(R u63 Z3272 63),Z1076⟩⟩,⟨⟨(R Z296 u66 66),Z1277,Z2313,Z3683⟩,⟨Z546,(R Z1444 u84 84),(R Z2641 u123 123),Z3901⟩,⟨(R Z827 u79 79),(R u39 Z1855 39),(R Z2909 u128 128),(R (R Z4078 u62 62) u126 126)⟩,⟨Z1132,Z2100,Z3343,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1189,(R u98 Z2160 98),Z3496⟩,⟨Z386,(R u82 Z1334 82),Z2368,Z3764⟩,⟨(R u15 Z622 15),(R (R u94 Z1551 94) u126 126),(R (R Z2724 u55 55) u61 61),(R (R Z3939 u62 62) u126 126)⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1937 98),(R (R Z2990 u50 50) u62 62),Z4159⟩⟩,⟨⟨Z185,Z1222,(R u43 Z2229 43),Z3574⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),Z2468,Z3823⟩,⟨Z664,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,Z4032⟩,⟨Z1052,(R u39 Z2014 39),Z3113,Z1052⟩⟩,⟨⟨(R u65 Z237 65),Z1251,Z2276,Z3617⟩,⟨(R Z506 u66 66),Z1420,Z2594,Z3868⟩,⟨Z815,(R u98 Z1826 98),Z2878,Z4060⟩,⟨(R u18 Z1089 18),Z2057,Z3318,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z1285 u81 81),(R Z2326 u125 125),Z3706⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2646 u123 123),Z3909⟩,⟨Z917,(R Z1877 u33 33),Z2922,Z4129⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2116 u97 97) u107 107),Z3417,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
