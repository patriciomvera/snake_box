import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2573743 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 131403519221927) (lf 16711885015) (lf 3490079)) (node (lf 96216999387271) (lf 1482805) (lf 16242262243) (lf 3318163)) (node (lf 1269787) (lf 16980025501) (lf 139104396091627) (lf 131951059927056)) (node (lf 100617059360903) (lf 15906480269) (lf 134706483601589) (lf 128655746220096))) (node (node (lf 11208351879) (lf 62125695688721) (lf 12765570287405265141786) (lf 3522863)) (node (lf 3422773267) (lf 1396146124410372118) (lf 1071984270166999206) (lf 3539307)) (node (lf 120407060603019) (lf 1745097) (lf 16040943847) (lf 138548666662936)) (node (lf 11342766217) (lf 120410819158163) (lf 16712007896) (lf 131955757547606))) (node (node (lf 900812294652502150) (lf 132503030833297) (lf 14832853149) (lf 3522875)) (node (lf 1237015) (lf 35737953542169) (lf 136904835915977) (lf 3342709)) (node (lf 157236471218190) (lf 5973286983) (lf 132506990739632) (lf 117659421818926)) (node (lf 102816082665643) (lf 14832836821) (lf 8658067569) (lf 133056611369066))) (node (node (lf 7453250302387237781643) (lf 11289668611578937106450) (lf 14967070935) (lf 3342663)) (node (lf 118209782145171) (lf 102816351084699) (lf 130307900137643) (lf 3408255)) (node (lf 1482925) (lf 129206375243915) (lf 133605831098546) (lf 136351656640566)) (node (lf 1417387) (lf 122609976631447) (lf 3424519) (lf 1417387)))) (node (node (node (lf 9799024774) (lf 1071953480082866318) (lf 16711885013) (lf 3227941)) (node (lf 95667109314694) (lf 11363716797751741530132) (lf 1612345848116297798) (lf 3359079)) (node (lf 6107144219) (lf 1135012671294636188) (lf 139104127639725) (lf 85772107743256)) (node (lf 819750800968704134) (lf 184723054329872) (lf 1135041812513849524) (lf 138551351017536))) (node (node (lf 13356032135) (lf 62126769446929) (lf 999920078253867210) (lf 3309875)) (node (lf 12013707411) (lf 12282380438) (lf 1908841) (lf 3285391)) (node (lf 837755303000948874) (lf 56630687883271) (lf 1974385) (lf 105563585773596)) (node (lf 15637749897) (lf 133605361344659) (lf 1711438235534524508) (lf 126458467762266))) (node (node (lf 2885804043) (lf 132504104607889) (lf 16980353237) (lf 3440961)) (node (lf 5838675991) (lf 66524816023577) (lf 132506789159081) (lf 3449251)) (node (lf 10805813401) (lf 14564270279) (lf 1666395641519816786) (lf 131953073193006)) (node (lf 129204227498123) (lf 14832803989) (lf 8657969217) (lf 136355548954736))) (node (node (lf 9887797121270329483274) (lf 100617462112403) (lf 14832836769) (lf 3244369)) (node (lf 963870386017198226) (lf 12953542813) (lf 1071986469458690218) (lf 3539327)) (node (lf 56628003282983) (lf 1679437) (lf 66528306159669) (lf 117660227125306)) (node (lf 1417357) (lf 999917878962077846) (lf 3424531) (lf 1417357)))) (node (node (node (lf 4764852231) (lf 35737416622125) (lf 14564270233) (lf 3211559)) (node (lf 10035244958226898321416) (lf 1482901) (lf 131407277777123) (lf 3539303)) (node (lf 3959644179) (lf 175930450911288) (lf 132507057627309) (lf 1245208)) (node (lf 1035927981531652230) (lf 63228026216531) (lf 13872528070710125199416) (lf 1917034))) (node (node (lf 92918464454791) (lf 132503030849709) (lf 990912328639266970) (lf 3424567)) (node (lf 12013756563) (lf 35737953558581) (lf 66527500755017) (lf 3457393)) (node (lf 1279072873654468620) (lf 118210990497927) (lf 70926084153393) (lf 126454307012636)) (node (lf 58827026571307) (lf 6241820755) (lf 16980549853) (lf 136354072559706))) (node (node (lf 9597722763) (lf 32439284441139) (lf 16980353181) (lf 3178821)) (node (lf 3691175943) (lf 32439015923739) (lf 1117020816129196200) (lf 3219847)) (node (lf 106113677861009) (lf 14564270217) (lf 134706483716307) (lf 102266795671606)) (node (lf 129205167022219) (lf 12617996333166656897094) (lf 3293443) (lf 138555109113976))) (node (node (lf 1171471) (lf 102816619585683) (lf 14899937440) (lf 3408215)) (node (lf 10330573028832560988180) (lf 12550774941) (lf 1941613) (lf 100065222246416)) (node (lf 56628003266567) (lf 5167996941) (lf 68727597867061) (lf 131953878499386)) (node (lf 26941189349391) (lf 66526426882121) (lf 3375389) (lf 26941189349391)))) (node (node (node (lf 10134560903) (lf 26941189333009) (lf 51133398278171) (lf 3359023)) (node (lf 792721505079361672) (lf 31339772796951) (lf 128108608413863) (lf 3359083)) (node (lf 6107389979) (lf 12953452704) (lf 1135039063399170220) (lf 128653061865496)) (node (lf 3825606697) (lf 12470512453668838203410) (lf 136905574121688) (lf 2064508))) (node (node (lf 110512261243017) (lf 106114751783057) (lf 68725718491165) (lf 3211577)) (node (lf 29139004497941) (lf 35737953558553) (lf 13282196226605859799080) (lf 3424627)) (node (lf 1812127759) (lf 126457260597382) (lf 132507124990184) (lf 136349911810076)) (node (lf 58827026554891) (lf 7852499029) (lf 25636634718) (lf 133056342933606))) (node (node (lf 13624270987) (lf 32439284424723) (lf 778331) (lf 3293509)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 58830516477995) (lf 3441021)) (node (lf 864779649611399312) (lf 58829979623499) (lf 134156727894226) (lf 119858981978166)) (node (lf 1417261) (lf 122610110882003) (lf 3482023) (lf 1417261))) (node (node (lf 3154255887) (lf 837769598330101906) (lf 194621209395299) (lf 3359067)) (node (lf 972865490711134356) (lf 16980123829) (lf 68727060930637) (lf 117657408552976)) (node (lf 127005338443943) (lf 14832738507) (lf 136905641320661) (lf 1572928)) (node (lf 1360113478899384334) (lf 14564384981) (lf 3359007) (lf 1360113478899384334))))) (node (node (node (node (lf 1138823) (lf 131403519221903) (lf 14564384921) (lf 3522847)) (node (lf 79174434898054) (lf 3825639475) (lf 1892455) (lf 3514795)) (node (lf 1946378259) (lf 16979959965) (lf 132507057873101) (lf 133050571571216)) (node (lf 127005875364007) (lf 1062970472097464460) (lf 139104933028053) (lf 131954281152576))) (node (node (lf 13355835527) (lf 35737416605713) (lf 121510733439179) (lf 3211569)) (node (lf 5570256915) (lf 100617327796375) (lf 1044962122311188646) (lf 3178861)) (node (lf 120409073885339) (lf 1745101) (lf 16040943791) (lf 95667980976156)) (node (lf 15637749927) (lf 133605361377491) (lf 2072701) (lf 133055269191766))) (node (node (lf 900812294652559497) (lf 106114751733905) (lf 139103053766869) (lf 3350935)) (node (lf 1677910035) (lf 66524816023605) (lf 136904835915945) (lf 3252619)) (node (lf 157236471185422) (lf 7047028807) (lf 1990771) (lf 119858445107246)) (node (lf 129204361732267) (lf 16443449557) (lf 8658067521) (lf 136355146301546))) (node (node (lf 15944059559947) (lf 11289920813158069854226) (lf 14967087321) (lf 3162443)) (node (lf 118209782145159) (lf 102816283967642) (lf 131407411962059) (lf 3441023)) (node (lf 12081004712) (lf 129207314768011) (lf 2007157) (lf 138550679928886)) (node (lf 15906218155) (lf 118211661586583) (lf 3244301) (lf 15906218155)))) (node (node (node (lf 1105927) (lf 1071953480082833550) (lf 14564368537) (lf 3260709)) (node (lf 1187857) (lf 1482931) (lf 1612345848116297766) (lf 3408231)) (node (lf 50029725442067) (lf 1581121) (lf 130307900154029) (lf 100065759117336)) (node (lf 1035927981531660455) (lf 1728595) (lf 1135043461982617780) (lf 1753174))) (node (node (lf 7305658333200028598407) (lf 91880723694654925561987088) (lf 8191345281055680184474) (lf 3522869)) (node (lf 10403111059) (lf 100617260679318) (lf 66528037642343) (lf 3375473)) (node (lf 981870491076804746) (lf 1468220762355195910) (lf 62129722695729) (lf 1277980)) (node (lf 1044931881915957384) (lf 981902380739747986) (lf 1711438235534458972) (lf 128657491050586))) (node (node (lf 5033287691) (lf 8855301943827497320616) (lf 14832803997) (lf 3473729)) (node (lf 47832447000599) (lf 66524279021593) (lf 136904835670185) (lf 3473785)) (node (lf 106113677893777) (lf 15638012103) (lf 1666395641519816754) (lf 133052584837166)) (node (lf 102816082649227) (lf 1761367) (lf 3162371) (lf 138554572243056))) (node (node (lf 112710479093899) (lf 133602945179827) (lf 14899970264) (lf 3293523)) (node (lf 963870386017198214) (lf 16980123835) (lf 1071986469458493610) (lf 83572547584016)) (node (lf 56628540153895) (lf 630859) (lf 68727329415253) (lf 119859250413626)) (node (lf 1941677) (lf 999917328870719638) (lf 3227925) (lf 1941677)))) (node (node (node (lf 4764917767) (lf 26941189365777) (lf 16711884953) (lf 3162411)) (node (lf 720655664502898824) (lf 2007221) (lf 128108608643271) (lf 3178857)) (node (lf 6107127827) (lf 175930450911280) (lf 139104127393965) (lf 117657945423896)) (node (lf 1384489) (lf 50033618214931) (lf 13872528070710125068344) (lf 1966192))) (node (node (lf 110510650499207) (lf 106114751783081) (lf 999919527894007962) (lf 3473719)) (node (lf 14161240211) (lf 31339772813337) (lf 66527500754985) (lf 3482023)) (node (lf 10805813403) (lf 127008023044231) (lf 7584161841) (lf 128653330300956)) (node (lf 58827831877675) (lf 7852433491) (lf 16980484317) (lf 138553095848026))) (node (node (lf 11476770955) (lf 63225610018867) (lf 9298154428528259072156) (lf 3195205)) (node (lf 5838659591) (lf 172627285393450) (lf 1117024664621220008) (lf 3375485)) (node (lf 10805780625) (lf 15638012041) (lf 134706483716275) (lf 105565330604086)) (node (lf 837765199746654346) (lf 12617996333166656897046) (lf 3326211) (lf 837765199746654346))) (node (node (lf 1140973579) (lf 133603213631667) (lf 14765719712) (lf 3424599)) (node (lf 10330573028832560988168) (lf 16980074669) (lf 68727060930667) (lf 102264245534736)) (node (lf 56628540137479) (lf 761933) (lf 13724936101522781667380) (lf 133053390143546)) (node (lf 26941189316623) (lf 66526426882073) (lf 3391773) (lf 26941189316623)))) (node (node (node (lf 11208302727) (lf 62125695688745) (lf 12765570287955625001034) (lf 3408175)) (node (lf 1812127763) (lf 1396146674501828646) (lf 131407143526599) (lf 3391851)) (node (lf 85232590957988797898440714) (lf 696397) (lf 16175194347) (lf 131951596797976)) (node (lf 7046832169) (lf 120410953392339) (lf 16712106216) (lf 119861129461846))) (node (node (lf 756688309946753158) (lf 132504104607919) (lf 14832853205) (lf 3359035)) (node (lf 46731190542357) (lf 66524816023607) (lf 136905372803303) (lf 3506547)) (node (lf 157231907782670) (lf 126458200121478) (lf 1085498367919587504) (lf 138548935098396)) (node (lf 10994520702001000833034) (lf 14564368595) (lf 1958111) (lf 136354877866086))) (node (node (lf 11476885643) (lf 63225878470707) (lf 778327) (lf 3342661)) (node (lf 100615582834823) (lf 12550824107) (lf 1630362445917470794) (lf 3539325)) (node (lf 160532187676712) (lf 1486246156249423882) (lf 134156727894194) (lf 126456051843126)) (node (lf 3288703019) (lf 119311441748167) (lf 3514795) (lf 3288703019))) (node (node (lf 3154239499) (lf 1089973376620331187) (lf 133606435250403) (lf 3391835)) (node (lf 972861642219094152) (lf 12953428125) (lf 68727060930605) (lf 119856431841296)) (node (lf 100616656707719) (lf 15906480331) (lf 136905641320629) (lf 117660629778496)) (node (lf 1360112928808026126) (lf 136903762043093) (lf 3408159) (lf 1360112928808026126))))) (node (node (node (node (lf 1204359) (lf 792729753094504590) (lf 136903762043081) (lf 3178789)) (node (lf 95667176464522) (lf 7852171315) (lf 57731273482279) (lf 3162467)) (node (lf 1946378251) (lf 864793395117523100) (lf 132507057873069) (lf 136349106503696)) (node (lf 127005338427527) (lf 7583932433) (lf 139104933028021) (lf 133053792796736))) (node (node (lf 11208417415) (lf 62126769446957) (lf 121510733439131) (lf 3244337)) (node (lf 82814444134824463330082835) (lf 100617260679318) (lf 1071984270166769830) (lf 3244397)) (node (lf 120409073868947) (lf 14228750536) (lf 16040911023) (lf 100066027552796)) (node (lf 11879653513) (lf 120410953375891) (lf 14020102025498824900700) (lf 136353804124246))) (node (node (lf 1006739467) (lf 132504104607913) (lf 139103053766861) (lf 3375425)) (node (lf 1677910023) (lf 66524279119897) (lf 136905372803273) (lf 3375481)) (node (lf 1288081172219478030) (lf 729161) (lf 64329148555315) (lf 126455514972206)) (node (lf 102815948431499) (lf 14564368533) (lf 8658034801) (lf 138554169589866))) (node (node (lf 24740957921293) (lf 11289920815357093109778) (lf 14967087265) (lf 3342667)) (node (lf 819738705199775878) (lf 12953542837) (lf 131407411962027) (lf 3473791)) (node (lf 1368103) (lf 119860459298954) (lf 68727597867123) (lf 105565599039546)) (node (lf 1450157) (lf 999917878962176198) (lf 3375377) (lf 1450157)))) (node (node (node (lf 1543626759) (lf 1071952929991475342) (lf 136903762026649) (lf 3309861)) (node (lf 26939175854093) (lf 12148170901) (lf 1612345848116068390) (lf 3424615)) (node (lf 50029725442059) (lf 175926222979120) (lf 139104396091597) (lf 102264782405656)) (node (lf 1035923583082487942) (lf 50033618231379) (lf 2039929) (lf 1785946))) (node (node (lf 13745036271623) (lf 91882494582086001678942224) (lf 999920078253867162) (lf 3359031)) (node (lf 12013723795) (lf 12282282134) (lf 62129454243913) (lf 3408241)) (node (lf 1286173) (lf 1468229558448218118) (lf 7584194609) (lf 117658213859356)) (node (lf 1400875) (lf 1089988771796639890) (lf 139104664527069) (lf 131956025983066))) (node (node (lf 2885902347) (lf 8855234388183685070992) (lf 16980353229) (lf 3522881)) (node (lf 3691175955) (lf 94300641405253634983526424) (lf 1117024664621465768) (lf 3539321)) (node (lf 10805813393) (lf 13490512009) (lf 1666395641519685682) (lf 136351119769646)) (node (lf 129205167055019) (lf 48934106587159) (lf 3187075) (lf 136355683172466))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 122060556402848) (lf 3342675)) (node (lf 1253401) (lf 12550840477) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 30239724199943) (lf 6241755211) (lf 68727329415221) (lf 126456320278586)) (node (lf 1433647) (lf 1777753) (lf 3424537) (lf 1433647)))) (node (node (node (lf 4765048839) (lf 62125695688749) (lf 136903761928345) (lf 3244331)) (node (lf 792713258540826760) (lf 1499191) (lf 128108608643239) (lf 3309929)) (node (lf 3959644171) (lf 1441222253865271344) (lf 1080994218401956012) (lf 119856968712216)) (node (lf 3825541159) (lf 63227757748243) (lf 13872528070709319761976) (lf 1982578))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 1810525) (lf 3506487)) (node (lf 14161436819) (lf 66524279136309) (lf 66528037642313) (lf 3359091)) (node (lf 14832378013) (lf 126458200129735) (lf 13577380161132188991536) (lf 131951865233436)) (node (lf 32438747488267) (lf 6241853525) (lf 139104597410012) (lf 128658296356966))) (node (node (lf 10403045515) (lf 63225878454323) (lf 1826911) (lf 3227973)) (node (lf 5838921751) (lf 172627285393434) (lf 1925227) (lf 3391869)) (node (lf 12953329817) (lf 1044953874296258696) (lf 134706483585203) (lf 1490998)) (node (lf 1053937981860438154) (lf 12617996333166656798742) (lf 3350935) (lf 1053937981860438154))) (node (node (lf 1140973575) (lf 133602945163411) (lf 1859683) (lf 3490135)) (node (lf 720660063086346376) (lf 16980074653) (lf 68726792478797) (lf 105562780467216)) (node (lf 10846928735012546469894) (lf 893005) (lf 13724936103172250435636) (lf 136351925076026)) (node (lf 1360113478899417126) (lf 66526426865689) (lf 3490077) (lf 1360113478899417126)))) (node (node (node (lf 13355786375) (lf 35737416622097) (lf 12765570287955625000986) (lf 3440943)) (node (lf 3422740499) (lf 1396146674501828630) (lf 131407143526567) (lf 3441003)) (node (lf 102814874558611) (lf 178126521466952) (lf 16175194343) (lf 133051108442136)) (node (lf 7046897705) (lf 133605092925651) (lf 16712106200) (lf 126458199326806))) (node (node (lf 900803498022609030) (lf 106114751766673) (lf 14832853197) (lf 3391803)) (node (lf 10182981059645284720658) (lf 31339772715033) (lf 132506789404873) (lf 3539315)) (node (lf 1288081172219478030) (lf 1646665) (lf 132507124990128) (lf 105564793733166)) (node (lf 10994736874783114616842) (lf 14832804051) (lf 1949918) (lf 138553901154406))) (node (node (lf 13624369291) (lf 63225610002451) (lf 1827035) (lf 3162439)) (node (lf 118207768879239) (lf 12550824091) (lf 1630362445917470762) (lf 3359103)) (node (lf 1417385) (lf 129207314784459) (lf 134156727763122) (lf 128655075131446)) (node (lf 7315267629) (lf 119311441748119) (lf 3547567) (lf 7315267629))) (node (node (lf 3154239495) (lf 1089971177462849682) (lf 15705358563) (lf 3490139)) (node (lf 972865490711134344) (lf 16980123821) (lf 13429734148749316948012) (lf 126453501706256)) (node (lf 127005875314855) (lf 15906611405) (lf 139104664576213) (lf 119859653066816)) (node (lf 97318524510375) (lf 119311441764505) (lf 3440927) (lf 97318524510375))))) (node (node (node (node (lf 1204363) (lf 1071953480082866342) (lf 136903762043033) (lf 3195173)) (node (lf 95667176464518) (lf 7852204085) (lf 56631493189671) (lf 3342691)) (node (lf 3959660571) (lf 1135009372759752860) (lf 139104127639757) (lf 138548129792016)) (node (lf 127005875298439) (lf 7583899665) (lf 1117027414004367540) (lf 136352327729216))) (node (node (lf 13355901063) (lf 62126769446953) (lf 122610245066955) (lf 3162419)) (node (lf 10134659219) (lf 12282380454) (lf 1071983720075411622) (lf 3342701)) (node (lf 120409073868939) (lf 1630279) (lf 1080995317913796782) (lf 102265050841116)) (node (lf 15637815465) (lf 133605092909203) (lf 1711438235534524524) (lf 138552827412566))) (node (node (lf 1812062219) (lf 132503030800529) (lf 139103053766813) (lf 3408193)) (node (lf 3691192343) (lf 66524816023593) (lf 136905372803241) (lf 3424633)) (node (lf 88521223381137) (lf 860233) (lf 64329148424243) (lf 128654538260526)) (node (lf 129205167038635) (lf 16443482325) (lf 8658034753) (lf 133057014022256))) (node (node (lf 42333143965709) (lf 102816619602099) (lf 14967054497) (lf 3178833)) (node (lf 963853893275631750) (lf 12953542829) (lf 1071986469458690250) (lf 3506559)) (node (lf 30239724216359) (lf 128656552321162) (lf 66528306159701) (lf 1523770)) (node (lf 15906250925) (lf 999917878962176150) (lf 3490065) (lf 15906250925)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 16711885001) (lf 3326245)) (node (lf 3288473615) (lf 16443154611) (lf 1612345298024710182) (lf 3457383)) (node (lf 50031738724379) (lf 1441222253865271344) (lf 139104396091565) (lf 105563317338136)) (node (lf 1035927981128999046) (lf 63227623530515) (lf 13872528070710125199448) (lf 1884262))) (node (node (lf 40133852274697) (lf 106114751783085) (lf 999920078253801626) (lf 3408183)) (node (lf 14161207443) (lf 100617260679318) (lf 62129454243881) (lf 3441009)) (node (lf 1279072873654468628) (lf 127008023060679) (lf 8657969257) (lf 119857237147676)) (node (lf 32438747504683) (lf 1089990970819895442) (lf 16980549869) (lf 133055537627226))) (node (node (lf 5033385995) (lf 1466419) (lf 14832738461) (lf 3547567)) (node (lf 5838659603) (lf 1531963) (lf 1080992019110232232) (lf 3187075)) (node (lf 12953329821) (lf 15638143177) (lf 1666395090623021106) (lf 138550143057966)) (node (lf 129204361715851) (lf 47834326425623) (lf 3260675) (lf 138554706460786))) (node (node (lf 918828892453707914) (lf 133602810945683) (lf 14899970208) (lf 3359063)) (node (lf 31337759301641) (lf 16980074677) (lf 1071985919098699946) (lf 95667175669776)) (node (lf 56628540203047) (lf 7315497035) (lf 68727597867093) (lf 128655343566906)) (node (lf 26941189349415) (lf 66526426882133) (lf 3326235) (lf 26941189349415)))) (node (node (node (lf 79187223900077411688054791) (lf 35737416622121) (lf 9150562459341049888920) (lf 3309867)) (node (lf 792721505079378056) (lf 31339772796967) (lf 131407277777063) (lf 3342697)) (node (lf 6107127819) (lf 12953460897) (lf 1135037413930401964) (lf 126454038577176)) (node (lf 7046766631) (lf 12470404365078758055954) (lf 136905641238745) (lf 2031736))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 68725718605853) (lf 3522871)) (node (lf 15944596496403) (lf 35737953558569) (lf 66528037642281) (lf 3391859)) (node (lf 14832345237) (lf 117661167575174) (lf 132507057856689) (lf 133051376877596)) (node (lf 58827831894059) (lf 7852466261) (lf 1056863) (lf 131956831289446))) (node (node (lf 11476787339) (lf 63225475784723) (lf 6376087639) (lf 3260741)) (node (lf 100615582834835) (lf 172627285327898) (lf 59930564976683) (lf 3416479)) (node (lf 12953329809) (lf 1663051) (lf 133605898215603) (lf 117659958689846)) (node (lf 1053944578930204810) (lf 12617996332616565440534) (lf 3449251) (lf 1053944578930204810))) (node (node (lf 25839664226311) (lf 133603213598867) (lf 63229100089443) (lf 3539287)) (node (lf 7969714099905612644488) (lf 12953493661) (lf 68726792478765) (lf 1179664)) (node (lf 100617059377319) (lf 7315628109) (lf 139104933028083) (lf 138550948364346)) (node (lf 1360113478899417102) (lf 66526426767385) (lf 3522845) (lf 1360113478899417102)))) (node (node (node (lf 10134610055) (lf 62126769446959) (lf 12765570287955624935450) (lf 3457327)) (node (lf 5570224147) (lf 1396146674501730326) (lf 1071984270166999238) (lf 3457387)) (node (lf 102814874558603) (lf 1679561) (lf 16175194287) (lf 136349643374616)) (node (lf 11879653543) (lf 133605361361107) (lf 136905574121688) (lf 128657222615126))) (node (node (lf 900812294115631238) (lf 132504104607917) (lf 16980353243) (lf 3506491)) (node (lf 954862087519248530) (lf 66524279136281) (lf 132506789404841) (lf 3277173)) (node (lf 157236471218198) (lf 598087) (lf 132507124957360) (lf 1425454)) (node (lf 10994736881380184383498) (lf 16443416787) (lf 8658067577) (lf 131957099724906))) (node (node (lf 13624500363) (lf 63225878437907) (lf 1827031) (lf 3211591)) (node (lf 118209782161559) (lf 12550758555) (lf 1630361895557480490) (lf 3383707)) (node (lf 1482921) (lf 120410282221707) (lf 1099011914909499570) (lf 131953610063926)) (node (lf 11879686315) (lf 119311441649815) (lf 3383707) (lf 11879686315))) (node (node (lf 96216999387275) (lf 1089973376486105234) (lf 16242229475) (lf 3539291)) (node (lf 972865490711117960) (lf 16980123805) (lf 13429788193594314162220) (lf 128652524994576)) (node (lf 127004935774343) (lf 14832738445) (lf 139104664576181) (lf 126456722931776)) (node (lf 131403519221931) (lf 14564384969) (lf 3473695) (lf 131403519221931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cf23e9c3a307c9 0x1bd239ec2210452 0x1bbe39e86ef043e 0x17e2344c6df0d11) (w 0x1f56322873d8dbe 0x1b2430e47d7827e 0x1b7c322461d8d1a 0x1f6e08c813e8fb3)) (q (w 0x1b1a326c5dd0c99 0x1f7e32487dd8d92 0x1abe36386c90d5d 0x1862363c47b093d) (w 0x1f8636286198dbe 0x16e23f1c4ab0b1d 0x1b723f2c5df0dba 0x1b7c31d47e78dbe))) (q (q (w 0x1964340860c8c77 0x1a3a3f4c31d02b6 0x1fb624787eb8bb2 0x16e43f3c7e70d89) (w 0x134a3f8c7e30fdf 0x177430147f38346 0x179e34185e68c07 0x7d23fac1cd0419)) (q (w 0x60415647f782de 0x1fee10f83148ff3 0x176c3fec6e70b71 0x1acc2ff47ff8c02) (w 0x30415448018c3e 0x201608c81409007 0x22403c1b703ed 0x1b3c313480984ee)))) (q (q (q (w 0x56c13186050c4f 0x202e15d829a84c7 0x20362df85710b4d 0x86e10d84b70a69) (w 0x14d2407c01b0081 0x502357c5950d5e 0x18ec32248119002 0x205628085389027)) (q (w 0x178e2f186c30bd5 0x19522f5c45d08dd 0x1f540a148178d86 0xba43bb48198626) (w 0x1044238481b8f12 0xbfc17a8764903b 0x13142cc481b9036 0x177e2ef86d2903f))) (q (q (w 0x18c2410c2450631 0x18c614f85d78bae 0x191a2fcc5df0bf1 0x19e2411c6d50dae) (w 0x1b5c31e46798dbe 0x22413c5fb104b 0x1b4a08ec11d023e 0x79418348298cf2)) (q (w 0x1b8c2dc482b8632 0x113422483248dc7 0x20be21f85ea905b 0x7e4418c5d90c3d) (w 0x116c3c5464b8c96 0x18b636f862c9067 0x18d23efc7df0b25 0x20d6300829f0bb6))))) (q (q (q (q (w 0x17f4339c6c90ce5 0x1b1436f866e906f 0x20e62eb85fc8cdf 0x16e430f86b30dc9) (w 0x188241ec1f91077 0x111419246218bba 0x210636b86d4907f 0x58a2edc5db0c01)) (q (w 0x1b4430346018346 0x58a31cc15b0c72 0x8bc0b148438466 0x211e328831c908b) (w 0x17560ad85d50c1d 0x16f2307c5770b39 0x8cc422484988be 0x16842bd8600908b))) (q (q (w 0x72c00446018b3a 0x21360e684ea9097 0xb54427c8250c5d 0x15dc2ad48518542) (w 0x215623d84e890a7 0x19c442bc6d70cf5 0x170c2df878690b3 0x1314416846a90b7)) (q (w 0x17243c3485d8b42 0x12ec3ce485f8b8a 0x69c0b148618f42 0x7942ce85a10526) (w 0x1c842e0871a90c7 0xc64209886290cb 0x4dc05f486382aa 0x50a09bc2910792)))) (q (q (q (w 0xf2630f85d90bfe 0x4da30fc28b054d 0x187c4224137814e 0x149425248678306) (w 0x60c10648698306 0xc4c3ec86dc90d7 0x12ac24646dd8b72 0xb3631c82cc8fb3)) (q (w 0x7e2146c28d017d 0x144429c46398792 0x21be0d1853e90db 0x21c63b681070e61) (w 0x50a373c6830dcd 0xd3c29f48738ffe 0x1ac62ec86b090eb 0x14fa34cc6df0d31))) (q (q (w 0x6dc16b48778952 0x21ee10e831490f3 0x16dc10e864b0629 0x1ae636486b88c97) (w 0xc4236fc6df0d69 0x1ad243ec5a91046 0x1ad62d485df8bbe 0x172a43fc6c50b29)) (q (w 0x430288818d9e 0x6c40dc888382b6 0x1ade36b86b6910b 0x7ea443c6df0d89) (w 0xd4401f4889836e 0x1f0c15d87809117 0x223e12782a4911b 0x172e2e685cb0001)))))) (q (q (q (q (q (w 0x169a2e6c8410d59 0x15942a646ad8ac6 0x18c615f86309123 0x18f631e86d70c35) (w 0x224e15c82bb0e3d 0xc1a409c81305ad 0x225e0ae889582be 0x22663ba81b70e99)) (q (w 0x190244dc25b05b1 0x15942d445dd8bba 0x22760b7848e8c83 0x18ca31dc63b0da5) (w 0x17427745d98bb2 0x164277489f80b6 0xaec18a48a180ae 0x21fe255887e9147))) (q (q (w 0x13a2452c4ab0b29 0x14042da48a78a02 0x1f863f085949153 0x10b2221c443107d) (w 0x1acc34f483f824a 0x1ace14985b48d3f 0x22ae0f081e50411 0x161a2ecc5d90d1d)) (q (w 0xb52347c5b50526 0x1b5c34d48ad84b6 0x137a457c62f0d37 0x177416948b188ee) (w 0x22d625e85389167 0x198a45bc16f0535 0x15943cc46638d9e 0x22ee25485949173)))) (q (q (q (w 0x87c3a4821d0e01 0x16dc45248bd83da 0x22fe27985aa914b 0x11aa460c2bf0f0d) (w 0x10ca461c3bb077a 0x11a41f348c58746 0x1a36364868c918f 0x2326192843d08d5)) (q (w 0x10a2465c43d0649 0xa41f548cd887a 0xf0419248cf804a 0x231e463842c91a3) (w 0x14e429e81a709a1 0xf0c1a8832491a7 0xfe41ff832486a3 0x235e207832491ab))) (q (q (w 0xc9246cc8d508d5 0x10ec46548db877a 0x237e1f9859291bb 0x23863bf84770f01) (w 0x11aa427c84f0539 0x158c2cc48e388aa 0x14d42d288e58952 0x239e2db86ab0da6)) (q (w 0x213a474c1a70b41 0xc62427c89b04b6 0x226e0af8161049a 0xc7400088810ca1) (w 0x2dc017802d0ca3 0xbe07880f30176 0x2ee292852308f9 0x3c612882591105))))) (q (q (q (q (w 0x16c4079c2930b15 0xbac17484529103 0x23b623a855a91d7 0xb8a477c273055d) (w 0x63415348f184e6 0x79418c48f382be 0x23de107854091eb 0x1cfa47cc3c30b69)) (q (w 0xcda47dc6f7043a 0xe8c1f348fd8692 0x24061e3855891ff 0x1bc2481c39f085a) (w 0xdfc04a490580f2 0x21562908854920f 0x242607080e30011 0x242e21983790859))) (q (q (w 0x243605882dd0251 0x243e22d80c9027d 0x17ea488c2730ac1 0x55c23749138dae) (w 0x16e43f38592922b 0x1b8248bc5650fcf 0x11ec2ac491990ae 0x247641382d69237)) (q (w 0xd9a48fc107121e 0x2486216842900ba 0x248e14e88390285 0x161a492c5c30621) (w 0xc42493c28f0aaa 0x145a3efc5c70fbe 0xb442a7492986fa 0x91429d42d189be)))) (q (q (q (w 0x24b627984da9257 0x19ea497c4bb0a7d 0x205c334467b9226 0x1942334c389063a) (w 0xc9240bc393071a 0x21da489c4110816 0xb2418a8595041e 0x235e20488d690ef)) (q (w 0x14fc29c81e71251 0x24ce083813e9263 0xd6c2e986430cc9 0x9cc2ad46658002) (w 0x158c127855c926b 0x24e63ff813e926f 0x50a49dc8390539 0x23c249ec3d3106e))) (q (q (w 0x12fc250493f83a2 0xc624a1c17d1283 0xfb423949458486 0x252637085b8928f) (w 0x21ca4a5c6d50dae 0x1b9c33a494d80e2 0x1f6a373c3d50b72 0x78c0e9494f8ffe)) (q (w 0x254e4a585a492a3 0x1b824aac17b0559 0xc7236ac6d50dae 0x354373465b8cb6) (w 0x14640bf89408dc3 0x1a0c33a46e782c6 0x16e436a85aa8ceb 0x25060a984708dab))))))) (q (q (q (q (q (q (w 0x1ba24abc00703a5 0x193449249598bba 0x18de327863692b7 0x25762dc829d0dd2) (w 0xf9a4afc0cb057e 0x2524b0c3e5004e 0xfb423540318062 0x258419c83e492c7)) (q (w 0x259e1f683e492cb 0x6324b4c40108d5 0xa9c154896b804a 0x1b9637285b892db) (w 0xa9c154815f12d5 0x25be06a813e92d7 0x16524b8c37d08d5 0x12ac24447ef8fde))) (q (q (w 0x25d605782a892e7 0x16824bbc5210b79 0x9ac2ad49798986 0x195418e497b8af6) (w 0x25f606a829c8cab 0x25fe2508029066d 0x1fcc2534981893e 0xb6c13c47f3893e)) (q (w 0x261625d85989307 0x25924c3c5770b69 0xd7446649898802 0x262e0d184ce919b) (w 0x26362bd826b0ab9 0xc724c7c119083d 0xa3c2c546598cb2 0x12e24c8c5590ac2)))) (q (q (q (w 0x65e244848f032e 0x16724c9c51b0b79 0x1a0c33e4995881a 0x265e09384328cfb) (w 0x234a4acc9590b71 0xfe44b249998a36 0x139c02f83649337 0x594153499d89d2)) (q (w 0x26864ac82d4933f 0x15f44d1c4490b69 0x16e448c841c934b 0x11c24d3c10f1233) (w 0x11aa4d4c46f0782 0x12ec29c49ab88ba 0x26be0b2848a935b 0xc524d8c5bb08d5))) (q (q (w 0x9415349b38572 0x68440749b58552 0x2a6054828c901f 0x2202146c4611189) (w 0x117c4b44881878e 0x1f8e2e287e2918b 0x25523edc4590fb5 0x171410d495581b6)) (q (w 0x25a6225846a8437 0x1b72463c461118d 0x174400049b78b86 0x174e2e980008ba3) (w 0x5a000c5cf0001 0x17a405240178bc2 0x173e302815a814b 0x56a2f0c60702b5))))) (q (q (q (q (w 0x182c0ad45e98c12 0x56e306815a8c0b 0xc72144c62b0511 0x195c18e46078ca6) (w 0x16e637485b8863b 0x17b22f9c6d70be5 0x1b2400b45ed8d92 0x29636480a4802f)) (q (w 0x17da2fac6830be9 0x193c14445f78c9e 0x182636786848513 0x184a305c6cf0cb9) (w 0x1b442f0460d8d9e 0x181e36886068bc3 0x19522f4c6c30bd1 0x1aa400046138d86))) (q (q (w 0x181635486048003 0x19aa18ec6a90639 0x1a042e8462b8d02 0x193e34086588ba3) (w 0x174a2f7c6430bdd 0xefc49345d38c86 0x194e22d896e8c87 0x16f232ac45b0dc1)) (q (w 0xfbc327465788ba 0x209416a465987e2 0x574268853e8cbb 0xb52335c51703ce) (w 0x21042d34681821e 0x632342c9490d07 0x113c23746a98036 0x1b2621a846e8d87)))) (q (q (q (w 0x14f2367c8571291 0x2d42ad46d186fa 0x12cc3f446d78756 0x7840ea46e18962) (w 0x2cc493c2e30dd3 0x1f94322496f800e 0x26ee32683129373 0x5024dec8fb0625)) (q (w 0x174431449bf8cf6 0x270e12281629383 0x27163fe85db121d 0x270a4e3c10705a9) (w 0x19742fd49c9847e 0x272e08486528cbb 0x24024e6c50d11a5 0xefc2b04901877a))) (q (q (w 0x14742de49cf8ab6 0x14fc0f3851693a3 0x7ac28a41e78a72 0x174a4d1c9a30a2b) (w 0x274e0a180d3019e 0x16aa4eac5791309 0x2bc1d549d78bf2 0x276e0a6846e93b3)) (q (w 0x17342d349dd889e 0x277e4dc83148b9b 0x12924f0c38b0ab9 0x130c0b149e382ca) (w 0x279e084890e93cb 0x1b52476c24f11d9 0x12ec49846d589e6 0x27ae0cf82a693d3)))))) (q (q (q (q (q (w 0xf4c080838b0859 0x1ba637488f093db 0xfaa4f7c43d1189 0x10244ea49f18666) (w 0x27d64a585a893e7 0xf4a4fbc8290839 0xfcc064841d10b2 0x117c4c449f98722)) (q (w 0x26e64dc83109313 0x14f24fbc9f70b51 0x78c28c49fb8a0a 0xfa24ffc4ef13fb) (w 0x93c4014a018182 0x280e32786949007 0x28161f980c91279 0x1fa2503c45f08d5))) (q (q (w 0x932504c4fb09f2 0x152a505c31903ca 0x3244394a0d849e 0x174c330832c941f) (w 0x284e28a85b49423 0xf9a50ac5830b69 0x158c2ce4a178716 0x42421b841c9433)) (q (w 0x25d605a89749437 0x198250ec32707d5 0x79429e4a1f8ba6 0x288e2ea86a69443) (w 0x1a3c47cc3c111f1 0x289e27985a4944b 0xfa41f280af075d 0x13f635284fc9453)))) (q (q (q (w 0x2642363c5210d8d 0x11ec2734a2b88f6 0x15ca517c521145b 0x1562518c595050e) (w 0x163a519c57d073a 0x37c1f44a319462 0x15fe2bf855a946b 0xd9a51bc17d0559)) (q (w 0xd742734a3986f6 0xbdc0b14a3b8a06 0x28fe1248318947b 0x136a40ac51b1029) (w 0x16f226dc37706da 0x15945134a4188c2 0x49c1b1842e9487 0x291e01a81aa948b))) (q (q (w 0x10c609383630861 0x1282524c0a901f5 0x1572525c4a70696 0x25ac2c54a4d8b62) (w 0x28b41bc899c92d7 0xccc1f44a4f88f6 0x294e145827c94a3 0xcc41924a5585c6)) (q (w 0x29661a7881494af 0xeb252dc6450629 0x25ba52ec42f0166 0x297e1d6896f816a) (w 0x28241638227061d 0x16ac2d485710ade 0x139c0e38518861f 0x4dc07f4a6189de))))) (q (q (q (q (w 0xffc238413781fa 0x299622f847094c7 0xc7c28e84bd03cd 0x93c1c5854c94cf) (w 0x29ae286868e94d3 0x2cc536c367085d 0x29be49083ad000e 0x2fa538c273054d)) (q (w 0x29e07e80ff014e 0xeac07b80a91499 0xd5419d8005004e 0x27f201bc321006e) (w 0x3de27384ef06fa 0xcee2f486150379 0x16d230ac0290311 0x185424f49fd8a1a))) (q (q (w 0x14744f446158942 0x2936281853893d3 0xc92539c4c50649 0x29421fdc40507f6) (w 0xd244c04a7581c6 0x10341924a77893e 0x12ec2d0440d882a 0x29e626285a0882b)) (q (w 0x167253dc8db12c9 0x29742144a7d8b12 0x29fe290847e94bb 0x2a0637186b90a91) (w 0x1682541c2930b11 0x10d42354a85898e 0x2a261bc88c4950f 0x2a2e267815f0b11)))) (q (q (q (w 0x1582546c57b0b39 0x31c09f4a8f8752 0xdf41bd84289523 0x2a5622289869527) (w 0xfea54bc0c107d5 0x2a661d184611526 0x2a6e2bd826d0ab9 0x2a561fd8a991529)) (q (w 0x2a66192850d130d 0x25b236bc6d70ab1 0x149c2de4a9d84e6 0x8b42f08622953f) (w 0x188e2c1859c845b 0xd6e423866306b5 0x198e28282410a79 0x28562218a150649))) (q (q (w 0x2a860a0810513a5 0xcb2551c1a5007d 0xcb61e983d10026 0x2a9619285070d1d) (w 0x58a303c6070cbd 0x2a9e17e865f85f2 0x89e11282270ba9 0x5ae259816b0915)) (q (w 0x2342554c0d50285 0x285c20e4aab86f2 0xe9c07083e6955b 0x2ac62cb86d6955f) (w 0x140452c88f90649 0x296624981e691f3 0x9e2335c37b0cd5 0x7ac29e4ab38516)))))))) (q (q (q (q (q (q (q (w 0x234a55bc23f156b 0x9dc171466b8cd6 0x236e1bc88da9573 0x2aee24f834f0fe5) (w 0x153255ec6750d75 0xc8c5354abf8ac6 0x2b06261859a94d7 0x24f2561c39107a5)) (q (w 0x21fa49ec0c90722 0x20b4552487f8fca 0x2b1612782a6954b 0x1672563c5ad0dad) (w 0x103c4164ac98b0a 0x16d2565c47108de 0x69c18c4acd8a0e 0x248e0638922959f))) (q (q (w 0x16d2568c5dd05ad 0x2b4e28685390b2e 0x2b562ce83c71505 0x166c56bc3c30b11) (w 0x2b6e149859a95b3 0x2b762b8856f1411 0x1fca56fc10f0839 0x100c1f44ae188f6)) (q (w 0x2b96164876095c7 0x13ba573c1cd05c5 0x6b41044ae988f6 0x12d425b8a0895d7) (w 0x2bb60508262896f 0x16a2577c2c30621 0x173a578c311050e 0xc4a579c211042e)))) (q (q (q (w 0x45c2e848139026 0x112c1924af58226 0xb041884af7889e 0x84410b815a95f3) (w 0x2bf614582e295f7 0x2bfe1e183bb0ab1 0xeec1d54b0188f6 0x232e1e088ca9607)) (q (w 0x1282582ca4d11ad 0xeec4ec4b0782f2 0x13a41bd836493b3 0xbec51e4b0989de) (w 0x2c360d1818e9617 0x27fe516847b13fd 0x156a516c34f0649 0x81a587c26d0af6))) (q (q (w 0xb940b14b1182f2 0x50258ac2e71627 0x22fa58bc10908b2 0x10b231dc8790c76) (w 0x11542de4b198886 0x2c760b281f89637 0x2a2e2d08a8b0b39 0x123a58ec6211639)) (q (w 0x14f22ecc29f0bb2 0x221c2a44b1f8462 0xf0421648878fc6 0xa2c1844b21864a) (w 0x22592c1e51647 0xa3c13c4b27815a 0xce2594c5610ab2 0x2cae1f583e70692))))) (q (q (q (q (w 0xe8c2b04b2d874a 0x15641478560965f 0x9e42b04b318746 0x2952599c3a31662) (w 0x242c5904b358396 0x2cde0c182ac9643 0x127c25381a30311 0x2cee31e82d69673)) (q (w 0xb4a59ec37d0a31 0x2544273463d8c7a 0xcbc192495189de 0x57c13f82a8967f) (w 0x220a5a0c2ad031a 0x15220b4c17102d2 0x8843794b4388ee 0x2d1e12d854c968b))) (q (q (w 0x158c2e6c5cd0a69 0x2d262d0859d0952 0x1532303c6070655 0x18840fa4b4b8d6e) (w 0x26ce10f89b2969b 0x2d3e1a7834b07d1 0x16a25a8c5b11505 0xdf42764b539432)) (q (w 0x14625aac35d085e 0x18f40fd4b5783d6 0x8401184a68c7b 0x2b160b28ac496b3) (w 0x18842ee81f505a6 0x2d7625d84a096b7 0x1eaa447c165111d 0x13cc2d34b5f88ee)))) (q (q (q (w 0x18c032888296c3 0x19623b854a80c7 0x13b2516ca2d0b35 0x16d41bc828b1306) (w 0x156405a8a2d0a0e 0x2d8e57f85770ab6 0x16725b2c2f302c5 0x13ba5b1c57716c6)) (q (w 0x7ea5b3c4e906f6 0x1e437b43c98792 0x20ee41d81fa96d3 0xd3c267815f1305) (w 0x260e2ad8559016a 0x1b5a41ec16f1079 0x2d9c2dd8b550802 0x2dae57f834f064a))) (q (q (w 0x26ca5b6c0d507a5 0xb7413c49b38b92 0x2dac2ad80b502be 0xd3c2ac84cf1306) (w 0x1b603680989307 0x11741ae843d085d 0x22de45b873e8133 0x1caa4c1c9830b35)) (q (w 0x1cd25b5c767020e 0x58a5b7c771020e 0x29dc28584c30516 0x1b5c2138a2f13fe) (w 0x2d8c4bb852107b2 0x260c57f855b0ab2 0x1b5c51d8a2c884f 0x109c4c9851b07b2)))))) (q (q (q (q (q (w 0x13a21ecc55915fe 0x1f2a213c51b0a0a 0x7ac27445058b92 0x87c3bc4983838e) (w 0xf661ec859c945b 0x2d8e5b38b5709d1 0x1dd2459c8b30b71 0x2dc6386876510c6)) (q (w 0x6ec5b9c5d10c2d 0x814292818e8377 0xef41d7418f8412 0x36c1574b75884a) (w 0x147c58f4b778302 0x2de628f8206963f 0xcda5bdc1e105c5 0x11ec2534b7d9496))) (q (q (w 0x2e060f585b496ff 0x13a258fc50f163d 0x148c0e18b838a12 0x2e1e05d855a970b) (w 0x11c25c4cb4f09a1 0x2caa5c5c6c311aa 0x242c1b34b8d874e 0x6041574b8f8866)) (q (w 0x2e4e2918b089723 0x1e525cac5210949 0x15943814b979172 0x147423e4b998e0e) (w 0x11dc3ad4b9b8a36 0x2e4e0e68b92973b 0x27823fac5230fe9 0xc8422949e18ac6)))) (q (q (q (w 0x2e862378b9f863e 0x2e8e1f3896101c9 0x2e9600f80250415 0xab41538b270b76) (w 0x2ea60e18426974f 0x166c2ce834f1315 0xc844c585a09757 0x2eb65d585890786)) (q (w 0x75e105805703ad 0x11c25d7c4ab0a69 0xfac4194bb182ae 0x117c5714bb388aa) (w 0x2ed614988a895c7 0x150245ac51d1169 0x147429d4bb7898a 0x1174490453b8976))) (q (q (w 0x2eee02e81289773 0x14f42a0851d09a1 0x2efe263853e977b 0x2f0623585bb0a7d) (w 0xebc51480050671 0x2f160db84dc9787 0x2f1e1a783490d8d 0x2f2619b80050755)) (q (w 0x16825e5c2ad04f1 0x12f41924bcd8982 0x7ac5104bcf8a06 0x11dc3f686e497a3) (w 0x1dd41f9870c8fdb 0x1d841f9870a97a7 0x2f5e05a827e97ab 0x21aa5ecc28f054d))))) (q (q (q (q (w 0x8042de486b8a4a 0x10f41af842a97b7 0xf941a589648857 0x1a2e345848a97bb) (w 0x9fa02bc057040d 0x2f7e15682a7015a 0x16f25edcbdb054d 0x15c1054be18a46)) (q (w 0x2f8e489847080af 0xe445618abd0a9d 0x69c0d1820a957b 0x2f9e1a585a097cb) (w 0x5e40b14be987ca 0x16f25f6c47d17d7 0x8fc0b14bef8a4a 0x2fce083872497e3))) (q (q (w 0x8f45fac24302c5 0x2fe622085ea97ef 0x232a5fdc44f17c5 0xf744ec4bfd87fe) (w 0x2d461e38b5093b3 0x1f4a5bac0b316e9 0x146c51d47d388c2 0x2136291884c9477)) (q (w 0x25124d6c51d1359 0x11644c74bff82a2 0x19062df8640931f 0x2db245fc5c1117d) (w 0x115c5614b6d88b6 0x2c462928b109587 0x2e42215c45d0855 0x116450d4b9181c6)))) (q (q (q (w 0x201622c88049437 0x2aa2577c5bf15dd 0x10145f44aa988b6 0x27e622b89f897d3) (w 0x18ea582c51b1609 0x17143f8463b8b82 0x245e2df89168fe3 0x21f2502c45b1409)) (q (w 0x146c526487d8b86 0x2bc62e18af0949b 0x16f249ec4591279 0x116c4e94c018a3e) (w 0x271622d89c493a7 0x2d22342c5bf0d09 0x171c43b4b498b82 0xde01b8b9e90ef))) (q (q (w 0x2160428003010d 0x21e074800501d5 0x290a074c45d1199 0x170c40940eb8b8a) (w 0x233629089fe9027 0x27ea4ffc0071669 0x14845274a438a36 0x2b862908ae0949f)) (q (w 0x2cd617582e50b15 0x300e4e7858b0ab5 0x4a600180050251 0x25fe363847b12fd) (w 0x2c32602c4770915 0x167224cc0290932 0xc7c28b4c0791ae 0x302614582a88a2f))))))) (q (q (q (q (q (q (w 0x302e13f80050319 0xab2606c33907d1 0x145c2684c0f803e 0x30460c18baa8a2f) (w 0x292c2694c13855a 0x12ac3e84c158942 0x17c0e94c178f7a 0x5d20e9c4e909ce)) (q (w 0x12742ad41758c22 0x30660cf8bde8c23 0x306e2cd828f0551 0x30763da84ab0f85) (w 0x16aa5becb7d094d 0x1e9a56ec5a915ba 0x14f260fc7a30aca 0x117c6004c218a1e))) (q (q (w 0x286c41485a89847 0x30961a980409053 0xaa2613c45d085d 0x146c29e4c2981be) (w 0x300c0be847c9857 0x30be1398a71185b 0xa22618c45f13a1 0x14fa05cc2c50172)) (q (w 0x113c46a42898992 0x26428c84ec9867 0xe1c5044c3586c6 0x2a740cf8a70986f) (w 0x30e61c3864e953b 0x162261dc26702c5 0x15943e343bf877e 0x10dc3d84c3d8f96)))) (q (q (q (w 0x2f543ab4c3f8e72 0x2a2e1e38a8a97ab 0x1562059c0b30ac1 0xe8c4b04c418746) (w 0x41408185d29887 0x265e1b18996988b 0x311e17182f11875 0x29fe2758a7f09d9)) (q (w 0xaa2624c0ab05c5 0x312e1398a71004a 0x940bd8c3b0551 0xfac1a488d0989b) (w 0xfcc56148d187ce 0x303e0108c0e989f 0x14602c80510705 0x3146200841301cd))) (q (q (w 0x162613982670b11 0x13ba629c1810419 0x148c4504c558a46 0x17840ba4c578fea) (w 0x145e28b853e98b3 0xa9a62dc0e10551 0x5f461d4c5d8306 0x190262fc2a9055a)) (q (w 0x16a2630c5bf1296 0x1b4c4f0c41d13c2 0x318e3fe87e50cfa 0x131c56ccad90b41) (w 0x319e25f853e98cb 0x1b4c56e4c69848a 0x31b62618ad898d7 0xc6423681a5026d))))) (q (q (q (q (w 0xfc42c741a582aa 0x12de2df8a09096e 0xa72504c1550631 0x17c1464c6f84b6) (w 0x5dc1564c7180b6 0x1e3c0b7875498e7 0x9a613482a698eb 0x201463bc1070e5d)) (q (w 0xbf40b14c798282 0x6dc083873298f7 0x17ec41282d305aa 0x16bc2a04c7d98f2) (w 0x9142638c7f8b36 0x15dc2cd4c81954e 0x31de08c8c769907 0x5bc5e288af0535))) (q (q (w 0x1852457c25b08ee 0xecc5014c858a3a 0xd0c0cd84b906de 0x123c26f854f0a96) (w 0x6dc45781f50916 0x1a7c3f5883108ee 0xa6c31786b70c66 0x229a457c16f04b6)) (q (w 0x12ec64248a78a36 0x35406387129407 0x1d440db875c990b 0x32260848726990f) (w 0x322e38680c90ed1 0x321438580c90ead 0x323603c86fe990b 0x1eea5a6cb4d0b71)))) (q (q (q (w 0x1282647c76102de 0x23442164c918a3a 0x324e23083a31216 0x32561a5834f0fa5) (w 0x24043e9849317b9 0xa3464a83251556 0xe8c230842d1216 0x325e05d8a409557)) (q (w 0x1b9264cc45108d5 0x35414f4c9b8b82 0x327e0838a90993b 0x202c245856311d9) (w 0x1f742eb868d0b22 0x2e0e0e38b8291db 0xc42650c21f0625 0x31341564ca38572))) (q (q (w 0x36406e8008994b 0x32a633d8a1a994f 0x2d1a655c07b0ba1 0x1bbc3c14b478722) (w 0x171c3e448bd917a 0x1c13c4cad8b92 0x277e15d89de995f 0x20a621b85c31051)) (q (w 0x752658c2730ab9 0x5020eac0bb09ca 0x32d608c8cb380f2 0x32de0c380db0559) (w 0xa9a65cc17702c5 0x1a7c26e4cbb9876 0x32fe5ac8b7c997b 0x166a660c1150b95)))))) (q (q (q (q (q (w 0x104c2ce4cc38976 0x13f62f484fc998b 0x14f2663c0c110e5 0x41c3964bcf979e) (w 0x2b4656885b89993 0x122a665c23102c5 0x2c3429f46e18dc2 0x2c365bc82090042)) (q (w 0x3336281835d09d5 0xeaa667c9dd17c5 0xa82668c561139e 0x135c20f4cd382ca) (w 0x158c4fb44d78b56 0x215c4f049f78716 0x1c457549e19082 0x11040a785ea95d7))) (q (q (w 0x2c460eb8b108bd7 0x81266ac2f71089 0x11042374cd782ca 0xb5c413814499b3) (w 0x12f625e853e99b7 0x11ca66ec0d10b95 0x6c4454cdf9226 0x3e614880f901ea)) (q (w 0x11ba144c2890649 0x235a445c4510292 0xecc2ba4ce18a1a 0x338e0a484728767) (w 0x2682672c45d0859 0x87c4db4ce784b6 0x123c1a184b899d3 0xdf41924ceb8916)))) (q (q (q (w 0x330243ac53d10ea 0x33b62e78cc18222 0x27ea66ec0cd19b9 0x10f44894cef847e) (w 0x6dc4594cf188de 0x113c46b84709167 0x14046154cf388de 0x152c1d9854e9857)) (q (w 0x32ae03e8caa8767 0x56a67ac0b504f1 0xf0443a4cf79956 0x33e63ff814490eb) (w 0x33ee5ca84810945 0x2df2400c80103ed 0x14445394cfd88f6 0xb4a539c53d0a7e))) (q (q (w 0x9ac4b64cff836e 0x91c12081629a03 0x341606087da9a07 0xa9c02b8ba5164d) (w 0x2eb2593c183166e 0xb525d2cbab051e 0x15c5d348039006 0x2e9e23b854e80af)) (q (w 0x2052683c0d70011 0x9ac2bf4d09834e 0x342e03c86f88aff 0x1da2511ca2309fd) (w 0x87c36e4cc99992 0x343e1078c2a9a1b 0x17541b786a709fd 0x33aa353cbc509be))))) (q (q (q (q (w 0x11544e84bc58d2e 0x2a1e54388be9a23 0xc92689ccab15f5 0x5dc5ef4d158992) (w 0x34660b28bde9a2f 0x11ba68dc1530d91 0x2cec4034d1d82a6 0x3e41524b3b836e)) (q (w 0x2c2a07cc28b02be 0x25b268fc3190486 0x1c92690c4bb0476 0x27041324d238576) (w 0x311e08f8c469383 0x58a41cc8391939 0x7841844d2585e2 0x174457d4d2785c6))) (q (q (w 0x46c2f7866c9a53 0x1cfa08dc0a30732 0x2844e043998416 0x19b60b7873e8bdf) (w 0x194a4e0cb6910e5 0x99249dc0d51276 0x2062132c64f0c52 0x212c39f481980f2)) (q (w 0x15542ab83d89097 0x34b626585a09a57 0x14ee0f581e50a75 0x21ca697c24114e5) (w 0x8c47e4d3180f2 0x206610e88188047 0x30ea47ec0d50ea9 0x58a699c2e7098e)))) (q (q (q (w 0x211439f4d358526 0x34e61c88a1a9a6f 0x1e5a57ac07d15e9 0xf1c2c44d3b8576) (w 0x34fe5a8859c9a7b 0x21ee3f2864510f5 0x1c2e4498ae50e15 0x1c3e44988c10e1d)) (q (w 0x109a449c3cb1909 0x15dc36b48c1838e 0x3506622865a95cb 0x350e17982ef02c5) (w 0x14e26a2c21d1375 0xaec3784d47898e 0x138451c4d498e0a 0x31340044a3980be))) (q (q (w 0x1cd408487ac9a97 0x353e2e586a29a9b 0x2c5a58ecb1d0559 0x9cc1544d518c06) (w 0x355608389389aa7 0x2c726abcb6b1271 0x2c7643985b90182 0x26826acc8031265)) (q (w 0x2da458e4d5b849e 0x357e03c8b1c9abb 0x20126b0c17d17bd 0x26dc56885db03e2) (w 0x1e426b1c1190ffa 0x2dac0a04d659856 0x1e4a6b3c5b90c06 0x176c58b4d659aca))))))))) (q (q (q (q (q (q (q (q (w 0x35ae61d896c9ad3 0x35b600180050255 0x2a24c1c5bb1305 0x2a607e80f5078a) (w 0x3d609381250011 0x6ac26184c70f6d 0x58a07ec16502de 0x6c05443c5851e)) (q (w 0x2a606d89b5055a 0x2f7a6b7ca790649 0x35c62d0860f0346 0x277a44cc8990f85) (w 0x198a6b9c5c7043e 0x170c6b146638b76 0x34362e48d0c9ac7 0x2b161698ac503f5))) (q (q (w 0x32fa6bac5890b39 0x16ec5844cbf8b76 0x1e4427987929613 0x35e62dd8ab49aef) (w 0x1d52691cd230e71 0xe442a74d3b9a76 0x6843544d7b84b6 0x1aa60f28c208343)) (q (w 0x16ec27481e103a5 0x156467a855a9afb 0x35fe28689ac99eb 0x2e0a40dc81b0e51) (w 0xc7c5704b838b76 0x69c0ef81629b03 0x360e0b78c0483bf 0xc626c2c2e702c5)))) (q (q (q (w 0x354433f4d8797ee 0xbf417c89c29aa3 0x32d437f4d898632 0x130c5534cb58ede) (w 0x3636149855a9b17 0x41c43c4d8f8516 0x364e3ba87391b23 0x36563b881b70f7d)) (q (w 0xb946cbc9c30631 0x29246144d9985ce 0x5841264a4981be 0x54451f4d9b82be) (w 0x20940db8ac49b3b 0x17fe2ff88310bf6 0x1dc231ec1b70c79 0x251458a4ac5968a))) (q (q (w 0x1bda6cfc151168b 0x361a6d0c7930442 0x2c5c3954da385f2 0x369e0f281629b4b) (w 0x341e15489b51a0d 0x88437981070dd9 0x32d43d54da996de 0x36ae36a8732996b)) (q (w 0x30aa677c5bb19dd 0x34c437c4dad848a 0x35761078d5c9b5f 0x36c63888b6b121d) (w 0x36ce06480790285 0x50448780790dd5 0x32ce65986f89b6b 0x67c0d38a7115b1))))) (q (q (q (q (w 0x4243954db782be 0x36ee6bb87989b73 0x187c5ef4dbd8a6a 0x1e646bb85aa9b7f) (w 0x1e9460f85a89b83 0x61c0734c1f8f4e 0x370e4b682a70552 0x1b8c49c867313d9)) (q (w 0x37160a588f493db 0x2ae448884e50dd1 0x39c00389750156 0x9cc62585bd0552) (w 0x1c1c03c893c8dd3 0x14040e9493d8f66 0xa45954dc78a36 0x26426e4c2ad07d6))) (q (q (w 0x138c2144dcb95fe 0x166c20284ce89c7 0x1f6c3c644058b3a 0x7a404a4dcd8ece) (w 0x37166e28a3c83d3 0x1e437d81190de5 0xa9a6e7c143027e 0x2b62616c15f185a)) (q (w 0x264c2024dd195b6 0x364c3e1440592ee 0x374e17d872a9b27 0x1f1260dcc1b15b1) (w 0x2d026eac777036e 0x375e4ba82ad0052 0x35aa6b0c15f1ac1 0x125c56c4d6b85ce)))) (q (q (q (w 0x29f26ecc5bd05ca 0x2b642678321069e 0x319253ec96d04ce 0x8fc2a04ddb82be) (w 0x377e0608d569bbb 0x1e326f0c2f904fd 0x4fc6f1c7670232 0x183c4ec85589bcb)) (q (w 0x1ffc6f24de78aee 0x1014147827e8fff 0x25d46f0440592da 0x35aa6f0c2a91b92) (w 0x33246594de59bb6 0x1c9c084876a9bd3 0x25664ac8d929bd7 0x25b25d6cbad17bd))) (q (q (w 0x34041834d938516 0x340618c88f50486 0x302e4b68c0b17bd 0x225c6f6c96d0516) (w 0x1c042798bae9bdf 0x1bfa6f8c7070dfe 0x58a6f9c6f31166 0x37de4b68df584d6)) (q (w 0x22cc3e14df983da 0x30f40324dfb8eea 0x2d826fec7c70f7e 0x1ef43dc87b50aca) (w 0x5f40b147b98f6e 0x290e11f8a429bff 0x1cba6b3cb691acd 0x34c2397c9330fb6)))))) (q (q (q (q (q (w 0x2da46634e018182 0x13cc4a94e03855a 0xb9424e8c029c0b 0x381e1398a710b7a) (w 0x12860be81a70941 0x884408c81103ed 0x382e45f87ac9c13 0x310a612c1a91849)) (q (w 0x7b445e4c4388c2 0x250e28e8942917b 0x224a574c52115d1 0x14844bf4893852a) (w 0x31b60af8c6c92ff 0x2c9a3fdc5c90ff5 0x131c6904b278a4a 0x2ebe2e28bae9a43))) (q (q (w 0x376a02bc5bb00ad 0x51c6674ddb9902 0x30be0af8c2e828f 0xc3a22dc45b1541) (w 0x15f44d1430f8b92 0x2a860af8d709347 0x277a22bc4571579 0x376465d49df8b8e)) (q (w 0x2e5c3f14abd98da 0x1eda636c7930f1e 0x29b265dc7c91bfa 0x2e3c1d683bd0646) (w 0x333e0f1816294db 0x1e7c3d08221100d 0xaa45eb8dc8900f 0x35c61758de097af)))) (q (q (q (w 0x15c42b782cb186d 0x16562c785950a6a 0x3043148cab0285 0x93c14182a904c2) (w 0xa54540854b072a 0x1b8c35c85b90c06 0x1e45078720872b 0x1c0261bcb990aca)) (q (w 0x283a6d9c71b1b66 0x1bb43848a0f80f2 0x1bfc50787189bc3 0x37f45b087989bfb) (w 0x1b4c3018c371b66 0x1c5a706c7e50b72 0x25dc707c6fd141e 0x30dc3018db30fe2))) (q (q (w 0x1c726d9ce0d0b72 0x36cc706c703141e 0xb2c03180909b67 0x3bc06280c3058a) (w 0x1f946d789170bca 0x1be43d080790442 0x1c4c3d3872d0f46 0x283c3d245e59b66)) (q (w 0x1794507c7050e3e 0x93c1718bd28bcb 0x15340d68101020e 0x1ae41e681f71b6a) (w 0x1b8c43988310c06 0x1e411086e50b72 0x1c8438d86eb0aca 0x2f4e1f987090e3a))))) (q (q (q (q (w 0x3141c28d411965 0xfdc2dc8daf0c06 0x1cb437c87a107ea 0x283c2f28bd30e26) (w 0x83c09c81f88bcb 0x594193853f07aa 0x383c28e8c91093e 0x20c42408dfd08ee)) (q (w 0x36d437186730dca 0xe544c985b90c06 0x12a46f08db5020e 0x1b1430187e70b1e) (w 0x17943f285b9186e 0x10e463043959c1a 0x1ff42ed845b0cb6 0x1bac03c83f107de))) (q (q (w 0x1c2438e872107e6 0x220a1cac39507e6 0x2446598213020a 0x3bc2f385db00c6) (w 0xb1416580c50186 0x1e448b88730ffa 0x10e460f40638df2 0xfdc6598c450cb6)) (q (w 0x3142ed86d307ea 0x21cc3fe87e500c6 0x1cb43d186f900f2 0x18e1ca87130f4e) (w 0x53c0ab8155141e 0x32c444089ec8123 0x1e41c586fb0de6 0x19d42ed814307a6)))) (q (q (q (w 0x354c64540ef8ffa 0xfcc37542c58182 0x50c07780790e0a 0x36d40848107058a) (w 0x5543fe8de10bb6 0x3be048814f02ae 0x176c0608d531bd1 0x1be403c87fd10e6)) (q (w 0x55c0a7809101de 0x34c4379409185d6 0x3784077c1071916 0x1ff42ed8de91b6a) (w 0x55c0aa8091058b 0x3bc6da4091829e 0x3be3fe8de10bb6 0x10b421482751775))) (q (q (w 0x32449942cb8ac2 0x29f40d18e02872b 0x55c0f68de51ba2 0x55c0a780ef0122) (w 0x2af21f7c09110c6 0x3bc1f7809105ce 0x2444318157029e 0x34cc6ec8ba481df)) (q (w 0x37a415682a91836 0x1ff443985db0182 0x24407786f900f2 0x1052077c157029e) (w 0x3ba1f7c4bb160a 0x218c0a782c505d6 0xb12077c1570122 0x3bc3748157029e))))))) (q (q (q (q (q (q (w 0x2460f6809110c6 0x3654077c2210dfd 0x17ec41282d7036e 0x11c44d48416858b) (w 0x31821facba107e3 0x1e6c585872d086e 0x1c9a1fbc7a70f4a 0x269a21cc76b086e)) (q (w 0x1ec461f87750722 0x127e3648c6088b7 0x116e39c845b0fa1 0x17942f3c94502c5) (w 0x24417382e905ca 0x1ba603c8b168cb7 0x1c4e38387b30e76 0x1e6e3fe85db093e))) (q (q (w 0x1c0c3d786e90e6d 0x1ce469c87b08f5f 0x1c4c3d7879b0f4a 0x1ff42ed894910ae) (w 0x196c6cf809105d2 0xc6460c8a0a8f37 0x1e6c2f282f703da 0x2c2c1fa45e58122)) (q (w 0xfd604885e5128a 0x7b45058d9b1831 0x17963cd80910632 0x269e63084351229) (w 0x1cec68e843515bd 0x269e1c889a70eee 0x269c3d98d1b18c1 0x269e4a48857147a)))) (q (q (q (w 0xfdc4d3814708b5 0xc640f285e5128a 0x1e543cd83f50122 0xfde465846e87eb) (w 0x58c22dccf10349 0x24432d82e505ce 0x2fe418345e587ea 0x7b418c81e51b36)) (q (w 0x196e04885e507ea 0x32417b89330e75 0x1e9c390877702c6 0x1ff42ed81e5093e) (w 0x1ddc1ca873a8f37 0xc624d3c7a70e42 0x196c4a285e50f36 0x2c2c39c479b8122))) (q (q (w 0x1c7c3ba80c91266 0x196c4a2879b0f4a 0x17943fe85db0122 0x24cc66c87368cb7) (w 0x1c743d187730192 0x176c1fa80910cb6 0x9322f2c5e50ffa 0x93618c81e508b6)) (q (w 0x93468e843d17c5 0x2442f283f503da 0x20845858062849b 0x283c12682490122) (w 0x24418c824d0492 0xfd61fb871280c7 0x127c3b989330e6d 0x36c01f80ff07ea))))) (q (q (q (q (w 0xc1c14880f90182 0x1ff42ed881d1b3a 0x208418c81e51626 0x28f4048824d00c6) (w 0x934410831903ca 0x380407c403f8122 0x79401f81630e0a 0x20840318d9d0632)) (q (w 0x58a01fc24d0122 0x18e0f282e51b6e 0x9360af81a715b1 0x24a1facdc5060d) (w 0x301c48a837f0112 0x166c6128dc3000e 0x187c4b6818710c6 0x282c1fa828b0526))) (q (q (w 0x93403181e503da 0x22601f80910632 0xa2c1498d210b35 0x2b6425d8c0a8127) (w 0x18c12680890126 0x2440f6803f0632 0xc6460c8162807f 0x1ff42ed8c788113)) (q (w 0xbac17e8088849b 0xfe048803f05f2 0x2a72044c4f3175d 0x31ac3e2437f9c0e) (w 0x10d43b388b30fca 0x64c1f8833d08de 0xa9c12780911bf6 0x7b401f837f033e)))) (q (q (q (w 0x1dc445987be87eb 0xec420c811a87ef 0x1da43b783d3117e 0x244c1c5842a8237) (w 0x46400483d30f56 0x40408d88b3100e 0x7dc0a28dd5009a 0x1b4c33988310bb6)) (q (w 0x1b8c37287fd00f2 0x6944aa83ed0fca 0x3046f983f707ea 0xab4096824f04ea) (w 0x25140cf8307054e 0x83c2a1809102be 0x7b401f837f03ca 0xfd630885bc8237))) (q (q (w 0x9ac149861f12da 0xfc1fbc1e502c6 0xfd430f442b83da 0x10aa1fac26b0526) (w 0x10d456e411b8236 0x182215c33d08de 0x214004836100d6 0x1860d289551226)) (q (w 0x1841f8842b0f2d 0x4043698b5b035a 0x7b44d087e50b72 0x93c04889450326) (w 0xc1c3cc803f04ea 0x67c15381e502be 0xfc1bf811b0ece 0x37dc3c9820f03da)))))) (q (q (q (q (q (w 0x7b40f2811b12ee 0x20345764061807e 0x13cc45981b705ae 0x244030831880d7) (w 0x20841fb831880c3 0x7b401f80610122 0x1e7c1f98718807f 0x46e0f6852680c3)) (q (w 0xfc6398810f0f51 0x11bc21f8c771341 0x67c153824f0ece 0xbac048831905fe) (w 0xfc17c8c7b007e 0x246119873e807f 0x2b41028c0f01cd 0x5dc15382ad05b6))) (q (q (w 0x28240a783070e7e 0xfc048815d02be 0x10ae138800887ef 0x305222dc477110d) (w 0x355224fc1830a4a 0x31b22f2c7390192 0x1c8232dc7e50d8a 0x307a3cdc71d0c82)) (q (w 0x11ac21a879b07e6 0x196c1f687e50da6 0x1e942f2871e8f37 0x1cd22f2c7670f36) (w 0x17923cdc71b072a 0x2c9c39f45e5962a 0xc5c0a781550bca 0x14f21fbc03f07ee)))) (q (q (q (w 0x300439f45178a2e 0xfde1fb87a3807e 0xc64403c2331629 0x203601f83f70e7e) (w 0x1792274c52309d1 0xfc39f88670466 0xfc39f82331616 0x11c41f6865a8bcb)) (q (w 0xfdc01f873f10ce 0x1ce40608d548cb7 0x2dc40b182f701f2 0x8bc2f280ed0cb6) (w 0xfdc18582330472 0xc6401f880d0e7e 0x8ec18c40f987ee 0x3e42f2c73f0473))) (q (q (w 0x300a07cc03f07ee 0x1cfc05d83f785ca 0x2f6a32dc5bd04e6 0x3e439f8d3704d6) (w 0xfb4543480d807e 0x1c5c1ca873090cf 0x1dc23cec79d0eda 0x1ce23cdc7a10f36)) (q (w 0x1e9438f8775072a 0x165404781428f43 0x1e9638686f31916 0x21cc376808f0b29) (w 0x1b1435580c9072a 0xe563fe85db0fca 0x33242ca808f0281 0x1b1435583950df2))))) (q (q (q (q (w 0xe563fe85db0fca 0x13cc0a0808f175d 0x1bac3848719020e 0x1b1435587a5072a) (w 0x12ac3fe85db0fca 0x23c4338060811f 0x1e743cd89a70f42 0x1b4c2ed814f02ae)) (q (w 0x1cfc5f087e50ffa 0x55407c803f0cb6 0x18601f873f17de 0x186030880d0631) (w 0x25b2047ccd50631 0x16f4139851f185a 0x1e8c03040f99326 0x13cc6468b1c80c3))) (q (q (w 0xe563f286ab0a6a 0x1bf22cacd5f0e09 0x357c6f8465b9abe 0x1aac2ca865b0df3) (w 0xa9a32dc1570fca 0x196c39f479b935e 0x251437c479d841e 0x1f94355820f02c6)) (q (w 0x1b4c17382e50f72 0x25142ca46f98fca 0x83c3ce86f9162a 0x13cc2b285cc8b2b) (w 0x1d143a587470956 0x17363a4874d0e9e 0xfe41ff86c30649 0x83c2ca85cc8df3)))) (q (q (q (w 0x2e645b086fe8b2b 0xaa22e6c2210e0e 0x1c041278079198e 0x196c0ab85cd1976) (w 0x252435b87e50da6 0x55c11087048b9b 0x173632d85cd0f92 0x165639f85950632)) (q (w 0x179a32dc1571ab9 0x196c47a8d5d05ca 0xebc61a8d4a8bcf 0x40416d82711186) (w 0x50415682a91b92 0x1ff443985db0182 0xc640ab8b6908fe 0x1842ca85e705ce))) (q (q (w 0x11f41fb45958e7e 0x2da467c43f784e6 0x278434545e782ae 0x1d3c3a284370956) (w 0x1c8c3a187490e9a 0x11d408081270bce 0x304601893f023e 0x23cc00481650632)) (q (w 0x29c41bf8c5b0552 0x165413983f71896 0x2534102437f80c2 0xa9c15682db0182) (w 0xb9c40382e51972 0xc9c500437f86fe 0xc642e6873e8b2b 0x2f7c0cf8c0a8b9b)))))))) (q (q (q (q (q (q (q (w 0x179c0af8d928bcf 0x159c30345cd8b9a 0x1a2e23b87c48cb7 0xa8c05a8a1d0919) (w 0xa2c5ef827f02ca 0x24cc17d87328e47 0x181a3a1c76f02c6 0x169c1b9833f0ade)) (q (w 0x1d1600884f3117e 0x1d0c49982f70e65 0x123443987450ede 0xa9c060816502ee) (w 0xf2c25587230552 0x1f9436985b90c06 0x1b823a1c6e30d1a 0x2a0415383b102ca))) (q (q (w 0x13dc23b824f04aa 0x1dc463085a709ea 0x1f1c61e87bf1976 0x1adc34687b90e86) (w 0x1f944a486e30da6 0x1a34391879a89eb 0x1ef460b84770dc6 0x1b863e787cb0f8a)) (q (w 0x122c25784ad0fd1 0x136c0d98dbf02ca 0x16ac26e856d0ad6 0x1b4c3f5869f0b4e) (w 0x1f9464d84f308ee 0x1f243dd87750f86 0x173437084f50f9a 0x11c2256c06106fe)))) (q (q (q (w 0x310421c44af829e 0x10e62d385ab0ac6 0x1ac21c814b1589 0x86c10782150632) (w 0x1ae2a184f3175e 0x88418c81570e0d 0x1ddc6ea8b5b041e 0x8560ab83948297)) (q (w 0x79446a844f060d 0x83c10a847108de 0x55c07782148437 0x86c0af8df881df) (w 0x1ac077831903ca 0x12ac23e82950296 0x1b4c35585b90bba 0xe1c115406b8fca))) (q (q (w 0x17a40ad86250c9e 0x2a1c1f6887f0332 0xee41b9830703b2 0x13cc2d38571117e) (w 0x2a1a077c30b029e 0x9ac154855f13b2 0x169c2b18c4101de 0x13cc5d7820f0632)) (q (w 0x34143d940ef80c2 0x21141358b310552 0x200a0a5c77708fa 0x17743018933020e) (w 0x53c39d42158b72 0x1ddc0a58319042a 0x1eaa0a5c5b90c06 0x9ac59882a91a0a))))) (q (q (q (q (w 0x86e3b7847d108a 0xc6410a814f0e65 0x52c077876f0436 0x1aac369806b0e7e) (w 0x1842dc87e50c06 0x1ae256837f08fa 0x1ea2077c1b716b5 0x9ac59882a91a0a)) (q (w 0x83c077873f108a 0x53c398414b8c06 0x158c62087a9086e 0x52c18c88bf0b4e) (w 0x13cc2dc87e50da6 0x1ac3de876d0f6a 0x12b41bf847d00c2 0x52e2b18c4080d7))) (q (q (w 0x356210ac0ef0e7d 0x86e398876d10e2 0x30e2035c06b0f25 0x52c61f422b870a) (w 0x8520a5c5ab0b4e 0x53c18c808f041e 0x1b4c0a587750b72 0x1f0c27980610fca)) (q (w 0x12b403587d10f92 0x357a035c37f08fa 0x23e379873f158a 0x52e391889712d9) (w 0x326c3f584ab17c2 0x16e430185dd0436 0x1e4c1bf806b00c2 0x23d444d8306842b)))) (q (q (q (w 0x50210dcbe11a02 0xe565b48b1d1b52 0x86c0ab85b90c06 0xdfc10a8be10e7e) (w 0x1cfa035c79900d6 0x57c68b421597c2 0xbdc42185e68437 0x2e2a1bfc31905f6)) (q (w 0x1e5c030806b029e 0x3041738c5e80d7 0x1cfc03581571382 0x14942508b268873) (w 0x25dc2408439093e 0x55c6b3443980d6 0x1ac5f784390e7e 0x180c1ca873e8873))) (q (q (w 0x10e470381570b72 0xe560358bef00d6 0x317c25183df08e1 0x794505817d034e) (w 0xb9418c8bf70632 0x18403589770902 0x3bc3c84439872a 0x25dc39f87670b72)) (q (w 0x1ac18c820f0872 0xfd41834439872a 0x31e21fac31903ca 0xb165628da9058a) (w 0x1ac21c8e0707e9 0xe560358bef072a 0x53c1ca43f585d2 0x1ac6b08a3c8873)))))) (q (q (q (q (q (w 0xfd61ca82fb07ea 0xf7c1f189691321 0x1be41f243df8946 0x16f41ef849b0aae) (w 0x5f415381a7055a 0x1ac03083191416 0xe5421c83f51a3e 0x3722035c06b17de)) (q (w 0x21cc06082a914d2 0x15944a486b716d2 0x2e62b880b8872b 0x31405c82191109) (w 0x1c7439b87c10e06 0x93c0b281fb072a 0x30404d82a9055a 0x2da458e88730282))) (q (q (w 0x18843fe85db02aa 0x1844c9873f0b72 0x15a413040b980d6 0x18a41c5854f1502) (w 0x40408285d1118e 0x504060809b018a 0x1c4c23b807910e6 0x1cec3e787210e0e)) (q (w 0x1adc05c87c50f7a 0x1cfc3fe89490bb6 0x264c167829502aa 0x55c174806b00c2) (w 0x1f0205cc06b1b32 0xe5639b87731b22 0xf7e05c814f1bdd 0x302a1fac0b91bdd)))) (q (q (q (w 0x20841fa80b905ee 0x98205cc06b07be 0x11dc2a78a810ada 0x18a446387c30716) (w 0x4143d885d11326 0x30c0628101020e 0x21cc0a08b170182 0x252403c85db0d6e)) (q (w 0x1ce438f87050ffa 0xa540a7815502ae 0x4163e8806b00c2 0x36641bf899312b1) (w 0x1eec3a687cd020a 0x1ac4e8806b0172 0x1c9c37486f28173 0x2da463c41058ed6))) (q (q (w 0x55c3fe85db020a 0xf7e480899086ff 0xdfc1fac3a30596 0x1cfc030899308fa) (w 0x53c05c806b01f2 0x31e409c88788873 0x177465a8dcf020a 0x28fc3fe85b90bb6)) (q (w 0x11f421c83f50e7e 0x2e403580f91326 0x93c601406180c2 0x208458580608173) (w 0x1ac4e8806b0872 0xbac030c06b1802 0x6dc6d48ad080d7 0x53c6ab40ef81de))))) (q (q (q (q (w 0x377c5eb40f98182 0xbfc035873f007e 0xb2a21cc06105f2 0x27ac4b642cb887e) (w 0xb2e1d182ca8943 0x16e42ed80ef1969 0xb2c39f808f0ffa 0x1cfc01f847d02ae)) (q (w 0x10fc27182ca811f 0x2da412640ef8746 0x3be2de876701de 0xfc17f808f02ae) (w 0x18421c806b0e7e 0xbfc5fa80ee811f 0x10e454f831911ea 0xfc030808f05f2))) (q (q (w 0x11ba047c06b0e7e 0x75c10340ef88a2 0x10e650f832a83af 0xc62256c385108d) (w 0x86c55344db8466 0x138e030808f00d6 0x13d63b38b6b05a9 0x5dc153824f05fe)) (q (w 0x15fc63d85b90bba 0x23c5f084e308fa 0x35c2047c06100d6 0x3e639f803f01f2) (w 0x1ff42ed8c790209 0xb2c0ab8b69029e 0x264c23e814f01f2 0x1cfc0478061007e)))) (q (q (q (w 0x23c0308d8900d6 0x7da047c08f1802 0x176c31081411b52 0x2da40db87fd0b72) (w 0x25dc3b387910e7e 0x1ac0ab814f011e 0x17448483ea80d7 0xb2c21684290936)) (q (w 0x31ea07cc3a3087e 0x23c17582f91ac2 0x251463d43eb80c2 0xb1463b881089c7) (w 0x3e43c88b69036e 0x1cfc01f85bd0ece 0xfac047897705d6 0xbe407784e300c2))) (q (q (w 0x23c5f7806100d6 0x316a01fc08f13a2 0x28b40fa406b84ea 0x2e1c1498c02811f) (w 0x149a077c2730176 0x2d545ab40f986c6 0x49c07c81d114fe 0x5dc53840f988fe)) (q (w 0xb1617782f302c6 0x1ce21f5c0ab0011 0x9d45474447888e 0xc841dd8c0c89c7) (w 0x36e449c455f875e 0x15c61c88ba68ad7 0x2caa2bfcac30f29 0x2734192455f8abe))))))) (q (q (q (q (q (q (w 0x179e26481628b9b 0x9d613a89750ac1 0x371c2f4c1e1114d 0x8dc0bb82068c4b) (w 0x264c3c042078a3e 0x375445887c48c53 0x2d02327c7bd0f9e 0xd3407d46e192ea)) (q (w 0x76c13140fb8692 0xd2628f8b4084c7 0xba059c0b10165 0x1094462402f86d2) (w 0xe6c19888c88dd3 0x38c20083e707d2 0x1e32198c4551066 0xcc6198845988b2))) (q (q (w 0x2e3c41781330251 0x310448883f90b16 0x11541d18c431662 0x1be641983310006) (w 0x295a389c455153d 0x23544b083e90736 0x1fe4389472388aa 0xe52389c83301c6)) (q (w 0x1a6c35b864f1122 0xaa430d824f104a 0xdec2a0820f03f2 0x2da40948c2706ae) (w 0x11bc3cb8915029e 0x1c4c391843d14d6 0xcc40bd8b8902ca 0x1be415688cf0716)))) (q (q (q (w 0x20cc22a80e308fa 0x15940db87c0872b 0x7d432785930ece 0x192430c86990fba) (w 0x150410783150c8a 0x18662db835706f6 0x5345b4864b0ded 0xfb430c8c270252)) (q (w 0x115421e846f08d6 0x1e5c1ca87790592 0x11ac201871114d6 0x5943898723087a) (w 0x1be4156817b1712 0xcc422a80e308fa 0x15021cac73f1066 0x2e24626851103ca))) (q (q (w 0xcc41ca82ad02f6 0x115441980e30e46 0x11543898c010e26 0x5ec0c382ac82f7) (w 0x1c8a0bdc83301c6 0x1b0a1cac3a301d2 0x7e230cc455029e 0x1de445e82c90fc2)) (q (w 0x2da438883ed0c32 0x59457183e90956 0x1e3c3c987970e7e 0x4a41568dd713ba) (w 0x1154391809901d2 0x5ec1ca83310b6e 0x29fa094c83301c6 0xaa462682e10a16))))) (q (q (q (q (w 0x2641ae82ad01c6 0x5ec1ca81290e46 0x38c3fc883301c6 0x146c58d40999066) (w 0x2660bd80990253 0x5741558c5f04fd 0xffc4c984d302be 0x61c53a8333172a)) (q (w 0x38c0bd83950132 0xcc400284551066 0x2fa4192409988b2 0x10fc2d0899082f7) (w 0x242c216890311aa 0x9fe1d184551556 0x10f421d817b07e9 0x17409084290596))) (q (q (w 0x138c488800904fe 0x5ee1d1809908aa 0x13aa13fc45517d1 0x25ac0b085230a32) (w 0x31c42ae827f0b16 0x10a421f843b064a 0x264557800906c6 0x5ec23e80e911aa)) (q (w 0x9fe41984550746 0xa3408082d50ecd 0x1e5c4b986910bba 0x9fc12785530b3e) (w 0x32544cb832708ea 0x10ec19287930f1e 0x2abc00483630852 0x3a446a87d30132)))) (q (q (q (w 0x11541d1817b08fa 0x2e7c4c5427f9066 0xa360a785a1054e 0x2213fc27f08b1) (w 0x38459642ab8132 0x26422a82ab0597 0x259a155c4591066 0x2d0c2c783270716)) (q (w 0x1a2436f87dd12e6 0x16dc22a86d30db2 0x2892170c4ab08ee 0x11541ee88d51526) (w 0x14543474331887e 0xd7621f8bb90736 0x10fc22a833108d5 0x9fc419843f118a))) (q (q (w 0x25417c8158872b 0x5dc100880f02c6 0x26458d86e1055a 0x48422a843f08de) (w 0x309c201812700aa 0xd7c289838112e2 0x10fc1ae868f063e 0x11541ca8b2b0736)) (q (w 0x20cc13f82ab0132 0x486419843f118a 0xee266803b06a9 0x10a2100c2e101d5) (w 0xf7446a82e186be 0x20cc471835588aa 0x159422d435d8556 0xe561f684010f2e)))))) (q (q (q (q (q (w 0xd74595838b11c6 0x1e4c419809908aa 0x9fc3ca81210f32 0x8021aec78f0f22) (w 0x177c5a142018aca 0x28641fac5b70b4a 0x11542d08bdd0716 0x1e5c21e88d509e6)) (q (w 0x1e541ae84350402 0x4843cc879104fe 0x486419878f0f26 0x16c53f850711b1) (w 0x9fc22a843f184e 0x20cc155812106c6 0x1b841aa846a86bb 0x10a4613805b18aa))) (q (q (w 0x11fc04c8455148a 0xaac090827f06c6 0x1a240a5445b9066 0x16dc22a85a50da6) (w 0xea0a5c4ab04fe 0xb2443e403b912a 0x55c1f1803a89c7 0x138c02d87790866)) (q (w 0x52c2788a7f0392 0x10d43c9878f08e2 0x10f419288d50882 0x2d0406f87110876) (w 0x148c003845501f2 0x11fc1b1845b01ee 0x1e543cb85650132 0x4841ae879904fe)))) (q (q (q (w 0x25201dc8330556 0x132c202405b8496 0x148c07c803b0b42 0x10ec07b88d5064a) (w 0xd8c1ae845b087a 0x9fc23f84550242 0x116415580071066 0x10fc0f58a248077)) (q (w 0xd7c093842e81f3 0xd5446a8b410243 0x1154165800908d6 0x2e6c0bd851f0132) (w 0x52e41984590076 0x21e409dc8270275 0x55c5b4876716d6 0x37c38884e30ef2))) (q (q (w 0x115416583490182 0x1e4428f873f0132 0x1e543cc85650a36 0x116401d8b9b02f6) (w 0x1ad403241c99066 0x92e2db82e3049e 0x2d0c36f86d30c81 0x92c02f84330716)) (q (w 0x1e5c2b281c9024e 0x2354192847114f2 0x10f421d84410f32 0x1e540a58435087e) (w 0x146c5cd879102f6 0xb2c004878f0076 0x26422a883308b2 0x10dc2d5403b9636))))) (q (q (q (q (w 0x220a5c78d0e56 0x10b4214805d00d6 0x20cc04c84550746 0x368459d876680d7) (w 0x5ee5b4879116d6 0x240e4c3a5107d 0x5ea125c4550242 0x1cfc290814f02ae)) (q (w 0x92c237803b0a4a 0x20cc22a846b11aa 0x30246ff40998132 0x2a4c28983dd055a) (w 0x11ac46a803b0b6a 0x1e5213fc83308aa 0x9fc3cc856500d6 0x19243ee85930ac6))) (q (q (w 0x1de410f82c9062a 0xfb420187110132 0x20cc2db845508d6 0x149439f87970f26) (w 0x267c0fd406b8076 0x2da40bd82e3035a 0xb243fd409982ae 0x224412780990ef2)) (q (w 0x1b4c32686210dbe 0x2dd438880eb0db6 0xf9406f87950716 0xc9419783e90fa6) (w 0x20cc01d845508d2 0x10f421a87910f26 0x10fc3cc84410876 0xf6c24087f28133)))) (q (q (q (w 0x1ac58d427f8746 0xaae170892080d7 0x148423880990e7d 0x235401d84550a4a) (w 0x1ac58d8833087a 0x2f34192406b8f2e 0x1004462843d0876 0x1ae419803b00d6)) (q (w 0x116204ccd770295 0x344401d406b80d6 0xd8c214403b80d6 0xec3aa406b9242) (w 0x1d9c0638c6e8297 0xffc3f983330496 0x164c366863711aa 0x20cc2018711057e))) (q (q (w 0x15942db83ed0296 0x59425142cb8f2e 0x7e419982e18952 0x5ec110824b0a6a) (w 0x53c0ab86f716d2 0x149439f89b30ef2 0x193431086b10596 0x13cc2c986cd0d96)) (q (w 0xfb42db87990aca 0x100c38882bf11aa 0x1e440a587971066 0x31c427417b8f26) (w 0x16a165c14b036e 0x128c0bf80210036 0x56410f86af0952 0x92c09182eb0ef2)))))))))) (q (q (q (q (q (w 0x149439f82cb0ece 0x10bc1ed827f0202 0x13c41bd8a930702 0x1e4c0bd80f90d1e) (w 0x16dc3c884811a22 0xfe41f6846f0f2a 0x1c4415f88d507fe 0x1e5c22a846b0806)) (q (w 0x6e0a58833118a 0x152423a8a3b1575 0x15942c986c50dbe 0x3a43cc838b07b6) (w 0x16dc00d8521154a 0xffc1fc83ed0f2a 0x100c38882bf11aa 0x23143cb845508d6))) (q (q (w 0x1cfa00dc14b1066 0x2c26f851f110a 0x10a412583570cd6 0x96c12e838b0ece) (w 0x5ac0328b4304a6 0x1b1434486990dbe 0x29ac3cc85650b26 0x23541ff83ed0b6e)) (q (w 0x11ac2018711057e 0x20cc462879708aa 0x1e543c884770296 0xec4303405b8f1e) (w 0xf2c1008395067e 0x25cc00a88d506d2 0x229436286890916 0x100c38882bf07da)))) (q (q (q (w 0x11dc255814b1066 0x196a07cc7950f22 0x2ecc1c58b43067e 0x5407c87990662) (w 0x1b7c4b9848b064e 0x12ac45286c50d12 0x1e4423b805b0f26 0xda41f683cb0f2a)) (q (w 0x100c38882bf11aa 0x23143cb845508d6 0x6c3c7814b1066 0x5bc063829e80b7) (w 0x18dc2de85230e7e 0x28ec3c988a50d9a 0x6c3c7847f00b6 0x100c46a8711057e))) (q (q (w 0x52c22a846b07da 0x6e41988c50f2e 0x3a4216806b07d5 0x20cc22a896107ce) (w 0x1c440aa877880b7 0x1ae0a582bf0576 0x10b41f380ab1745 0x116201dc03b08aa)) (q (w 0x3044f8401b8036 0x93c058829d0012 0x1f742c985630aba 0x1154350869d0c6e) (w 0x1c4415f83ed0b6e 0x1e4a055c14b0806 0xd5c055892d1a22 0xe8c216842900ba))))) (q (q (q (w 0x22055c4550036 0x310c01d83e701b2 0x264423a847d0156 0x1e5c3cc89210646) (w 0x10b4214805d0f22 0x20cc22a801b0746 0x1cfc0db84de8077 0xbac64b84750ece)) (q (w 0x1b143bc8b2f0d32 0x4cc2c987df121a 0x16d41f6806b0ac6 0x2484549846b08de) (w 0xec2db87910f2e 0x10b4214805d06ae 0x20cc22a801b0746 0xec46288328077))) (w 0x3a446a805a8077 0x20cc01d801b0746 0x1b88b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,127242025229758921382625287),(13,1802335),(17,119311374540943),(23,5679582271037008922094170879959050),(24,6494015102006911402119),(27,2709856361877761173736569165707382805113282705),(31,9150584965792367902814),(40,1062970472096981131),(43,1004403334030155942),(48,76171477220687430374391902),(49,9298280515572252205233),(50,13651113095330943262770),(53,88518806986809),(54,7563957791726800871560),(66,11678122127),(67,117659959230615),(68,111225787635561995961163824),(71,11142698173774585741350),(72,106114751733806),(73,9187564022332707479729),(76,114856808354507322224017533),(82,127242468005662085500534803),(83,65289816489413132611166344),(84,824246703209259143),(89,133605830647955),(92,9298276039463032750131),(93,16040878255),(117,114852565094406983399596124),(119,76171477315288311585497263),(120,17833685210871661313736710),(121,138555110105300),(122,120409073868934),(123,76171182144862937690120394),(125,905332936777318548),(126,616547338535794468622944296999),(130,86446239720617425618026543),(141,1080995317913796655),(142,102814874558598),(144,8191345281055344517259),(148,16175161439),(155,995414275643351176),(157,173174826385422),(163,122056328028305),(165,778294),(173,222104838832168),(180,31131758528153741401669642),(181,13208413748962376736809),(186,14462490573459618586630),(199,55012618834602977764950150),(203,891425031574052344718489616454),(208,126455515504777),(210,999917877485445273),(221,17531121683048928624328710),(228,8191345281056015605907),(233,71939794188743396533059756),(234,1076485117055426698),(235,71939720181063231424790694),(239,128105185681579),(243,9298244511517399384268),(244,792728651904958600),(256,4361027586369179789662458217226332),(259,1085468127255675049),(266,15772401710),(269,1089973376687399081),(275,1842034374364004401),(277,222658688614417),(278,33851841631294956146851856),(284,132504104591520),(294,8043483048054287196174),(305,282266651374322594358569009170),(306,282275719203508000156018958354),(308,100617462005907),(314,133605830877331),(324,8892402616801242251433),(326,343046002946022600773293198967801422168225),(341,8634076146574324023435),(354,1139544308938367151),(358,36269877760486248263516184),(360,7505387856700126030729720984199195),(368,1040455772024938535),(391,940931148534689195368192213057),(398,220457719136328),(406,846849518089057878094811643976),(413,32038452888361113923944458),(424,134704738697353),(429,3911088087781599674378),(447,539800194662136166444155256879),(460,1071953479478657070),(473,921139219441970303187357696050),(479,1135041812513841332),(482,134702188298408),(484,3468199578132176617486),(492,9187577560622870315190),(495,9298276039463033086162),(503,136905372819687),(504,8486484144393913065499),(506,2535588437306175303799484397092946),(507,623996742166819354150427910327),(509,136903762043084),(518,136903761952921),(522,136905372786904),(531,1085496717980573866),(533,842273747645841542),(536,8670960626972128403595),(540,3173164278885084381190),(545,139103053766856),(547,9335169515515353694236),(555,34760233285634986286137366),(556,1785951),(588,128106460790951),(591,74962256293718160435437736),(592,1035928531555983534),(598,1747458783464456209),(599,122060287778973),(603,62476251402708055010567876863376916520),(606,1085498367583789232),(619,63145347830456800377844449370605707290),(621,106114617516192),(628,1062978719843737770),(634,172635809087538),(638,33853944816841031007174696),(642,1135039056150757441),(651,5111781311226268831380319266767016),(669,136905372786861),(687,599232500440088165882096926854),(693,702631916922953750),(696,111829881547431942942285874),(703,12618662867560842321942),(708,9298262511619103187123),(714,999917878961037335),(732,28992077918),(741,213856219643910),(742,76473708761184222754537672),(743,213308745809960),(744,222652312666118),(745,224851335921670),(746,224853617901608),(747,3449143),(748,31133455732197912253612054),(749,3514655),(750,3547451),(752,216057524879400),(753,2269453),(754,132504104468526),(755,1085495616791281836),(756,1139543212648317101),(757,14698422429),(758,3449113),(759,34456525915544701768908806),(761,3416349),(762,3514653),(763,3547421),(764,3121439),(767,10589255315868923322382),(768,1121529912374952103),(769,3547423),(770,220455571390504),(772,3187043),(773,3187015),(774,3186987),(775,139104933011672),(776,9003105614086855344295),(777,218258695880776),(778,71939646596776408078729384),(782,2941231),(783,12282405030),(784,3547439),(785,139104932790485),(786,9335137998015013798062),(787,3186995),(788,1085489568872742976),(789,3318099),(790,3383607),(792,15532703475857474396182),(795,3547447),(796,3468204084480583057422),(797,37783101309053561691562010),(798,3947868971642804027406),(801,136355885244595),(806,3547457),(808,3099395317538511470598),(809,157236001693722),(810,576509136654090295),(811,1949915),(812,1824024375511933004),(814,157783878418458),(815,139101174333608),(817,1085496717779247249),(818,3911052058430999183366),(820,46184589230096),(822,95664424280103),(823,3088727),(825,3449175),(826,3514711),(828,3383643),(829,2842911),(830,3514715),(832,1414180314733232157),(833,1878071421747232876),(834,563016481660305502),(836,3383655),(837,9298212923639857995875),(838,3449191),(839,9335169527061367455956),(845,3416427),(847,3481963),(851,492749472607348385689250130003689879191592),(852,139104396099757),(854,1711502557166149740),(856,3481969),(857,139104060407989),(859,3416435),(860,3449203),(867,1094503917638443206),(868,14899478621),(871,23287824478),(872,1085498366912733360),(874,4722929494952654913628),(875,9003105606939157643476),(878,70375052943408),(879,3383667),(881,28186771550),(882,28455207006),(883,5111756551216299013700069774164103),(884,1121516718168629403),(887,864786795631353905),(901,1116992773347090489),(903,1116998270905163831),(919,10552519480648845975574),(926,3383583),(983,86447125308448151752818735),(1001,1094495120471548102),(1002,2629919),(1003,176477924704278),(1004,13208413754460270542886),(1005,157236270161942),(1006,3449209),(1009,13872496542763753201752),(1010,27717009502),(1011,4722911482202540408888),(1012,3099395317540793450536),(1013,3481959),(1014,38689869460746878073749542),(1015,4722911475605470642232),(1016,4464634545523806421080),(1017,74962256325246109491986630),(1018,1058448728514674830),(1019,11142297321521979711530),(1021,1441214007528063023),(1022,28723642462),(1023,981886981938855958),(1024,1292559484488859662),(1026,157236270161934),(1028,1094477525801844870),(1029,11437526296992653131814),(1032,3468204084480851525646),(1033,4611978784841981575194),(1034,139104396075240),(1035,27506272503542194532073478),(1036,4722789856971900239889),(1037,864759302471499804),(1038,122059280875673),(1039,1121530463808848073),(1040,132504104542368),(1041,3121473),(1042,3416379),(1043,2580767),(1044,4612208486017445404701),(1045,9298028310144358809756),(1046,16980353224),(1047,16980336800),(1048,3481903),(1049,1753183),(1050,1292563883072208918),(1051,2810143),(1052,1292580925569687590),(1053,4722789847075960176654),(1054,38689426680315922522431502),(1055,8191345281055680061587),(1056,3416445),(1058,106114953126063),(1059,213310893555784),(1060,1949911),(1061,842267148361449518),(1062,1062978718233223343),(1064,2176963526167573512214),(1065,1139547611231699122),(1066,1094504467595583658),(1067,3416411),(1068,2842967),(1069,136352327803005),(1070,1139547611097448664),(1071,136352327802993),(1072,9187528005075795230806),(1073,16711688345),(1074,1135039057694302232),(1076,1044962120432017583),(1077,1040432130981970062),(1078,1085498367650930861),(1079,1085498363892539559),(1081,70375052591118),(1082,1085498366912831664),(1083,931027632500577703823795560473),(1084,1414189110826229786),(1085,4722789856972504424465),(1087,38690090848697360352739384),(1088,16645005533),(1089,1918659564040838266886),(1090,32340684347767820887670790),(1092,11142315338119445266446),(1093,139103120367769),(1094,9150639008432972570679),(1095,100615380688935),(1096,13651153631026661179442),(1097,83568722632727),(1099,138550948733084),(1100,9150639005139001606187),(1102,13208332681418425950255),(1103,1071985919098314891),(1104,1071985919098216587),(1105,11806492734451232464944),(1107,1139543212648317098),(1108,1139544862318485724),(1109,130853629173902),(1110,1414193508872806426),(1111,2434173912501107104681488659439663),(1113,4722848419710780194863),(1114,132506990731465),(1115,11437765008663691845682),(1116,138546586230899),(1117,13873000952519625211960),(1118,1080969473349263407),(1119,1711436585461702748),(1120,1085496717980688557),(1121,14899912915),(1122,16711909591),(1125,121510733488328),(1126,76171292834334579537576138),(1128,8191349782456284315798),(1129,9150670558927857172680),(1130,14564384972),(1131,16711885004),(1133,121510196502728),(1134,14832853192),(1135,113643749955257344492765209),(1136,8634112159971199967296),(1138,136903694131305),(1139,8356969316130658788217708012601392),(1140,136903694622889),(1141,8154442781860312916155),(1142,69955552220664109067963232467118645286),(1143,1094477526070509718),(1144,1094477526070542490),(1146,12953428128),(1147,132506990739505),(1148,1139543212648243404),(1149,95667175825457),(1150,12214525975),(1151,8966117539351138853014),(1152,133605831188693),(1154,819734300642893839),(1155,8154384215269987958920),(1157,999919527894032538),(1158,98416760938634),(1159,157236001456153),(1160,1094498968359362743),(1161,14564294809),(1162,122060556214417),(1163,4612231017210527285304),(1164,4722789871818260496410),(1165,1099011915513651410),(1166,157783878352922),(1167,391845605993062425),(1169,3468240117676453863438),(1170,175930249584696),(1171,8633918497494601515146),(1172,1135037413930541228),(1173,8892402629997260972201),(1175,1121528814340202672),(1176,9298244511517399384285),(1177,1288081174434127894),(1178,1099011914909311159),(1179,133604756594739),(1180,70375052623894),(1181,391843957598208026),(1182,5111707005503254189253835098546201),(1183,8966176068551893532811),(1184,122060287451281),(1185,1085494518957400233),(1186,106114214789265),(1187,14765260889),(1188,27918336094),(1189,25569525854),(1191,576512435457318934),(1192,71939757254709658328088714),(1193,4722929496601989464156),(1195,837765199746654355),(1197,238052656554040),(1198,4722789852024635015190),(1199,38690090763120168722120729),(1200,999917878962176135),(1201,14899970137),(1202,8486502191785355919560),(1204,122060287942813),(1205,623996742240588306150480822446),(1206,1035928531555958952),(1207,1053958323832209555),(1208,130307027828941),(1209,13208413754460270772294),(1210,14161469587),(1211,15772475614),(1212,136904701575337),(1213,1121529913046130869),(1214,1396163716999209010),(1215,8966176093294126874824),(1216,8781695141208057888968),(1217,1058470172212813997),(1218,1121530463808970968),(1219,1139547611231781084),(1220,1121522765482574024),(1222,1121529911972389045),(1223,1558296054712582203),(1224,9298276039463033012434),(1225,16175161566),(1226,136905573965977),(1227,8670969634171383144587),(1228,9150670557828278436040),(1229,8486502191235465887944),(1230,8781713157805590659276),(1232,576512433309761562),(1233,9335147007963584700620),(1234,139104530301141),(1237,14765744344),(1238,136905372827879),(1240,16040820952),(1242,12282380423),(1243,68725785501744),(1244,70375052943416),(1245,238052857880624),(1246,1441247547934900289),(1247,190771575865358),(1249,1085473625149415596),(1250,70374582861849),(1251,172627285393437),(1252,132504104632497),(1253,1288079527045947421),(1255,133605831123122),(1256,16175128798),(1257,1842129483595890698),(1258,9187573055923462799573),(1259,1292603470189002844),(1260,119861331779735),(1261,122060555919505),(1263,544987236320862256),(1264,8458366497383761163935109322858522),(1265,1071984270166769703),(1266,1121524415823511724),(1267,1288079527045734425),(1268,9298280541963685781725),(1271,136903896260813),(1273,1121529914053157077),(1274,576529479565557852),(1275,606654394809750490895824412698),(1276,36574249208860685067567129),(1277,1085498367852019885),(1278,1139544862318362829),(1279,8929066404873044705419),(1281,75264524642109965081100456),(1282,544983389170769934),(1283,14765719767),(1284,12953452697),(1285,8855306445777454497936),(1286,1666430276203339874),(1288,3763460089243790032902),(1289,9335151511563212128460),(1290,9335174027361318961352),(1291,999917878961684563),(1292,16711876725),(1293,1558314196654506013),(1296,132507124990125),(1297,37480832969660159670714408),(1298,9335169527061367455961),(1299,114852675792886373922201692),(1300,73148203422957272563351750),(1301,76171477315286115515269330),(1302,105560699969583),(1303,1094504467595583690),(1304,7627107077052457967525339046019156),(1305,1139544311555875029),(1306,8191327264457341984921),(1307,127005875314838),(1308,15906463915),(1312,15973703895),(1313,132506923311277),(1315,8560081976655523029137),(1316,65289927314005407328051336),(1317,1071983720075436198),(1318,132506923630797),(1319,8966180598543021744346),(1320,8523395679932774531207),(1321,133053122240658),(1322,8929066404872709161106),(1324,623994626362167588364314312903),(1325,1855553419583356976),(1326,73148203431966121018425546),(1327,73148646126798443791212718),(1328,623994324130717185556325417147),(1329,122060220735648),(1330,14497276064),(1331,1135039612953878729),(1333,9335169527061703000269),(1334,599233709365912283561411625098),(1335,599233709365916789913845137612),(1336,133603213631654),(1337,9187564047073665220781),(1338,8523395679932774801543),(1339,8781695141208057913558),(1340,136905372664009),(1341,69521425977624183921279176),(1343,1090000867967975594),(1344,4722888963654916227154),(1345,138554908754132),(1346,136905372663977),(1348,136903627743435),(1349,5111783788315420822729688700616904),(1350,136905506881717),(1352,1288081174165667865),(1354,9335174031209609765079),(1355,999917328870719511),(1356,76473745663681218024734920),(1357,1121529911972421813),(1360,9335174016363987919017),(1361,900817241917956230),(1362,9335169527061300281544),(1363,16980123816),(1364,157236001693710),(1366,7018263433530847710261102024286234),(1367,8966117537701804040339),(1368,616567590404861637347895853268),(1369,102266796662930),(1370,132507124498605),(1371,132507124637869),(1372,1094477525197996179),(1375,1666466560019677234),(1376,136905574113449),(1377,12618090910408166268950),(1378,8855274904080005603375),(1379,626471110866718633786099810516),(1380,139104932790453),(1381,139104932839584),(1382,1139544861915709645),(1383,128106058031264),(1384,576512433309696026),(1385,76473745654672369502593229),(1386,1135044011537178840),(1387,1135041812513890484),(1388,1135044011537268916),(1389,16712007861),(1391,104575551798932480008347677),(1392,74962367014719950362837190),(1393,118210788794518),(1394,76473745663672971553325268),(1395,1058448728716075162),(1396,1094503917571096746),(1397,1071953480081825807),(1399,1441220608355999797),(1400,14020966716625669070901),(1401,1747432393037717551),(1402,1824007880018452495),(1403,14832697501),(1404,1441222253865246745),(1405,1819489987075645487),(1406,102816485294234),(1407,133605831155925),(1408,1094503917571219669),(1409,981904030141407378),(1410,1121528814138884313),(1411,8781695141208057569449),(1412,8670987650769452613770),(1414,72846562317888475188551850),(1415,1121529913046163637),(1416,4827792911429812183138106617438374),(1417,106115422847144),(1418,12953542824),(1419,157236269916174),(1420,9335052420824927109274),(1421,1949791),(1423,139104395583661),(1424,8191340776356541169818),(1425,1135012671227527324),(1426,1135012671227568284),(1427,127005875372207),(1428,8966135548799832473746),(1429,8486502191235264069766),(1431,1094498968963571890),(1432,1094498968963571893),(1433,73450582456316567458594962),(1434,1117027411990945979),(1435,127005875363990),(1436,71939609680754869359984774),(1438,1135039063399309484),(1439,1040449725651321031),(1441,13651113095330943262802),(1442,106115422748817),(1443,111829918476942290041921591),(1444,9187451394953929654320),(1445,1878064824006098994),(1446,4722789847626051567654),(1447,1049460773398061206),(1448,16443654365),(1449,14020647011082321240156),(1452,1071983720074961031),(1454,9187564047074940698790),(1455,8634058074443668545626),(1457,9298240007917839073450),(1458,139100771745960),(1459,1071985919098724522),(1460,9664061455),(1461,12483526683),(1462,1540279456911474743),(1463,1080966175620202523),(1465,164378196393990),(1467,824256600088977543),(1468,1085464278964977830),(1469,102816283992218),(1470,8781690634858845749382),(1471,8966189605742276296870),(1472,139104597278893),(1473,9335110971469245931693),(1474,1139539913509036205),(1475,1099011915781652655),(1478,73450730043779953600913542),(1479,8634076146023963771018),(1480,968374537145409671),(1481,8670987648018593210506),(1483,138554706436213),(1485,16175194339),(1486,8486321992267675230262),(1487,1135028616763613340),(1490,76171514204273412018692263),(1492,1085496717980590253),(1493,1121530463741853863),(1494,623997044361407791257596911796),(1495,13577348635934797389872),(1496,122060287778961),(1498,1139543212648267957),(1499,1121528814205739184),(1500,1053963273782313164),(1502,9150670557825929183400),(1503,1121528814339752105),(1504,1085495068310831280),(1505,4908912643605202259445476209877192),(1506,1010267275345448851108805279782),(1507,1094503917571219657),(1508,8043744303020015943879),(1509,6862999541770311876754),(1511,72846562340434514563203248),(1512,16175186093),(1514,9150548930945954291766),(1516,134702456807590),(1518,8597218688323234226386),(1519,1089973376687440038),(1520,15772401839),(1521,122059482202265),(1522,1071984816164249742),(1523,136903694819527),(1524,1121518367436062921),(1525,1040430481714544807),(1526,8634098642579275219111),(1527,15503966383),(1528,1085473625149415592),(1529,819740898048262171),(1532,14698152093),(1533,999920624049823897),(1534,121510733488343),(1535,106114214731921),(1536,16175055023),(1537,9298276039463032750258),(1538,13208386729564038815782),(1539,16712106188),(1541,73148498426729119549341864),(1543,12282093703),(1544,9187577558970112794791),(1545,9187577558970112794774),(1546,74962256325246109491724454),(1549,9298280542513306984598),(1550,9150639029324163661929),(1552,1139543212849234093),(1553,16174997679),(1554,128103306305670),(1555,120960977551514),(1556,118209782366361),(1557,139104396075184),(1559,76171477315285562806427817),(1560,16175128791),(1561,121510599254173),(1565,842273747646120104),(1568,1099011914909573335),(1569,1094495120471548039),(1570,224852074258438),(1571,6899906535768945041547),(1572,842270998262898835),(1573,133603213631623),(1574,842273747176317063),(1575,103367622207080622914215958),(1576,1121515614361501830),(1577,8781474434036232470663),(1579,8670987630975357599883),(1580,16322417233370934451429382),(1582,127005875388591),(1583,1040434330542112918),(1584,563016481593081948),(1585,601692661014597149105536589850),(1586,9298280542513910939817),(1587,1085498367583584425),(1588,1085498367583723689),(1593,100617059377302),(1594,126456051392551),(1595,119857236893723),(1596,10552519480648845975566),(1598,579421830598534487744113401870),(1599,1139547611097530544),(1600,139104932995265),(1601,139104933011688),(1602,117659959230487),(1603,8633913996085943459883),(1604,837755298705260571),(1605,963872585039691799),(1607,9150620988537844391975),(1608,1085495069049110694),(1609,1094495120403939478),(1612,139103120851101),(1614,1396163716999208998),(1615,10551960980966120595481),(1616,1441222257086570543),(1617,1441222253865263129),(1618,842273747176177799),(1619,118207768879242),(1620,1292601818639646749),(1621,222654258888719),(1622,136355549028417),(1623,837769598330101899),(1624,1099011913835569335),(1626,708172432675303137889026293807),(1627,127005875183751),(1628,824257699600760999),(1630,1914089222441812010),(1631,8523413698179507732623),(1632,213858971246598),(1633,136905574195431),(1634,16712106137),(1636,963872585308356635),(1637,1085466478122492072),(1638,8892402629446632841386),(1639,130304208887976),(1640,8966135553199758000274),(1641,1396207697397170198),(1643,792729753094307879),(1645,3468253621326899757070),(1646,213858702778378),(1647,120959970574489),(1648,1139547611097571545),(1649,120960775856281),(1650,120960977617050),(1651,4722884448507799199770),(1652,563012082137047087),(1653,891425031574052344718489354278),(1654,2176950012070290743302),(1655,1085496717779411117),(1657,136904097136797),(1658,9003105606937009897652),(1659,1918673077040220094479),(1661,1089998668676251814),(1662,73451025250240728497700998),(1663,1414189110826254383),(1665,132503232192657),(1667,100617260572810),(1668,1139543212647915689),(1669,963849490866233359),(1670,62128715735087),(1671,139104396075057),(1673,2398310943704054120463),(1674,1085495617529675945),(1676,1089973376687439911),(1678,122060555886737),(1680,75264524651099022461124785),(1681,9150404801458388541468),(1682,102816418168989),(1683,76169411027718040785748122),(1684,19646963250823611354791942),(1685,9187573052623585460403),(1686,136903694819497),(1687,9187564047073665196177),(1690,16443080872),(1691,106114953125934),(1693,136351656190009),(1694,9298262516566905512115),(1695,136905439813848),(1697,16980074664),(1698,1950129011758063633),(1699,1121528814340243625),(1700,9150404794861318774800),(1702,1080983767806246939),(1703,200662080110598),(1704,190771374563342),(1705,133603213631638),(1707,837755301188583446),(1709,806214708352213018),(1712,1089998115900416169),(1713,4612109406824502353967),(1714,139100032991338),(1716,235851351302158),(1717,8486371571451095793832),(1718,119857237680263),(1719,1121528812863652044),(1721,4464621024277013389359),(1722,76171514087164425658622131),(1723,131957099831405),(1724,132506117865645),(1725,111829881506892948957519927),(1726,8707921672963121168558),(1727,1139547611097522381),(1728,74962367014719950362878150),(1729,108203104088588605979025455),(1730,106115422912680),(1731,106114952986769),(1732,139104395731104),(1733,1139547610560651457),(1734,133605830860978),(1735,16309305525),(1738,8855491099955487432747),(1739,1085473625149374624),(1740,132504104689824),(1741,1080963428250927248),(1744,131951059410991),(1745,139101174235281),(1746,157240632500238),(1747,12081045672),(1749,579403091215452434142386159644),(1750,1139543212648046761),(1752,1288131758479573079),(1756,10469728283),(1757,138554573144173),(1758,911200040096166672033479721008),(1759,133053390708902),(1760,14020660535082456449116),(1765,9298276039463033053394),(1766,157244794028054),(1769,12953427996),(1770,9298212957725321977899),(1773,1121529364297031849),(1774,1085497268139204781),(1777,14631256091),(1779,9335174031210079535255),(1781,981886983817609243),(1782,8929260061856581927080),(1786,1094475326778867880),(1794,38690238436166247341867100),(1796,34155622603691405556719630),(1797,114856808282398597606768730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573743,get4 s2573743 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573743 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130427983f50f1d 0x16843c9838b0ac6 0x1e5c53c8be90b3a 0x1154238806b0077) (w 0x1e643ca801b086a 0xa7c170859080b7 0x1b6c36c86370fba 0x1e4c1f480eb0182)) (q (w 0x16dc22a8a67065e 0x1e440a5801b086a 0x19b2055c7990aca 0xc9c0f385d90a3e) (w 0x23441f28bdd0182 0x23540a5843f08aa 0x2c63c7801b087a 0x1de4074c15716d1))) (q (q (w 0x1cfc18a816f03f2 0x79c2a0851f041e 0x188436285910952 0x1af436f84f10c9a) (w 0x2c41c58b4307ea 0x10d42db82010f26 0x10f446a84710296 0x10fc3cc856508aa)) (q (w 0x1e443c784770036 0x10ec192843f0156 0xec00d843d11aa 0x1e643ca843508aa) (w 0xc943c8805b0902 0x10fc21e88d50876 0x2a0c2ce403b8036 0x1154238806b0f2e)))) (q (q (q (w 0x10ec21e88d5087e 0x11544bb405b8036 0xa7c2ca87d88157 0x2c6c291873f02de) (w 0x1b3436286370d12 0x4a43c984ab0b22 0x16dc22a80ab0f1e 0xec21e88d50296)) (q (w 0x10fc3cc856500b6 0x23a055c7950036 0x52c0b781fb01d2 0x1bdc11088e68163) (w 0x1de4276815709e2 0x191405887fb035a 0xa7c319862d1062 0x3dc291873f02de))) (q (q (w 0x1e3c23f84230182 0x1e4c2608bdd169e 0x2ac3cb8a790b42 0x52c21a845508e2) (w 0xc9446a843f0f32 0xec00d843b087a 0x2fa44c8403b80b6 0x10ec21e8325087e)) (q (w 0x16e22a801b0746 0xec02d8b9b1481 0xa7449b85908157 0x1a4434486370d8a) (w 0x16dc03584ab12e6 0x2fa43cb406b8296 0x11d4055879300d6 0x23440608a6300b6))))) (q (q (q (q (w 0xcbc3c7832708aa 0x10f419288d50fa6 0xec1d1801b0876 0x236c07b401b9066) (w 0x116201dc9011322 0x2a2c2ce401b8036 0x1ae0b7880a80b7 0x1d42055cb3f0fa5)) (q (w 0x29da058c75d10f2 0x67c5df40eb8976 0x3de50184bb1922 0x10044ea839d1311) (w 0x4a600d87e481f3 0x1f2a099c70f0ea5 0x1eaa0a5c5c50b7e 0x1e6420e817b9c16))) (q (q (w 0x5fe00d884110ae 0x6c63b891d0e5d 0x16fc2e087c883cf 0x92e2e087928403) (w 0x6c3ff40998132 0x6c08c841c84ff 0xb863ed867b0597 0x1314060885b04fd)) (q (w 0x53c4988af7169e 0x3041c582e08663 0xd2c5a787b307ca 0x11c4498833115ee) (w 0x6c3fe42e1886a 0x30450b817e8663 0xd2600d89b682ff 0xd5600d8d5b18c5)))) (q (q (q (w 0x11ec1be890108a5 0x3040f3435d949e 0x19f456f838b07ce 0x1cfc43c81b70c7e) (w 0x1cac63b87911802 0x10d400d845f0f1a 0x204a0f3c45f1326 0x1de408c81b711f6)) (q (w 0x1cfc3cc878d0f22 0x147c238814f029a 0xb8622f82cf05c2 0x6c65180c70fad) (w 0x117c4c982e086c7 0x15ec4c241e783ce 0x10d408c835485c3 0xe5600d8d628703))) (q (q (w 0xf7600d816f1075 0x26621f1c6cf0595 0x2a340b143eb86fa 0x8041c043f5847e) (w 0x252c0bd440583ce 0x108e087835482f7 0x1e42202c4050f19 0x1672214c7930c76)) (q (w 0x2e7c08c898913ee 0x1e0a219c01b086a 0xe0422ac5c10b86 0x10a439f438183ce) (w 0x46422f843517de 0x117c25781e706ba 0x124c2ac44298702 0x53c67944598b32)))))) (q (q (q (q (q (w 0x124e063872488b7 0x12bc20284290865 0xf8a1c0c38108be 0x23a418c43e38036) (w 0x79c1258380880b 0xf1c22c83e483cf 0x1e321c0c45f077a 0x52c3e841e783ce)) (q (w 0x79e0f387988297 0x1e5c39585bf0845 0x10d42008c330f1a 0x343439f41e783ce) (w 0x10a63018804878f 0x2ab20f3c1e70f31 0x9fc4a480c110ae 0x6c167878d18ee))) (q (q (w 0x10ce0f38451086a 0x1de4251c5c70f2d 0x217c656878289c7 0x10ce27184328a17) (w 0xf9c59480ad0ac1 0xb5c1078aea8a27 0x6c41a813e8a2b 0x10ce22f84328b27)) (q (w 0x10ca2cac51b0b99 0xb62219c1e70c1e 0x180c2ee8cb5036e 0xb3c08c841d0cfe) (w 0x209c16c45998036 0x1eac0db8c7718f2 0x11c40ab8b690b32 0x156c2ac824f0716)))) (q (q (q (w 0x300439f89d108fa 0x166600d8433086a 0xf9c2ae80d904f1 0x1e5c2e287928b3f) (w 0x1ec42e287ac8b6f 0x167c05680e48b9b 0x3961f389610aba 0xe2c2db83e30f19)) (q (w 0x39617c82cf01ca 0x166407285b7007d 0x6c21981e7086a 0x39422881e681cb) (w 0x4644df841c81cb 0xf222ccc01b16d2 0x2204072459f818e 0x176600d8d5681cb))) (q (q (w 0x6c167837f08e1 0xfa40128b3886ff 0x148423d832f1496 0x1eec2e287b68bbf) (w 0x5bc297875e8c0f 0x17f4346848f0912 0x3041938475028a 0xb3c1f383e50a26)) (q (w 0x10a433f41458036 0x181c0a2838b0596 0x2da41bf85cd0232 0x10d441685df1762) (w 0x3944c98be10e7e 0x10cc17f81e70866 0x264c2db414583ce 0x10cc0728145007e))))) (q (q (q (q (w 0x79c307845f0036 0x5161ff882c81cb 0xc52072c1e701ca 0x2b0423e41e78e16) (w 0x6c36e437f82c6 0x10a64de877887ff 0x15ac219c4930e11 0x252442b841d0212)) (q (w 0x171c3c4448f8036 0x25aa249c85b0fa2 0x123c289c93504e6 0x11f4469838b0a3e) (w 0x124c21a89d112ca 0x117c229876706fa 0x10a2247c0e5173e 0x147c00d85b90c9a))) (q (q (w 0x123c0a989d111a6 0x2e7c229847106fa 0x2962214c49308be 0x24041f289651736) (w 0x2e7c2148323077a 0x1c2c188442988be 0x1934297c779091f 0x234c28f85130b72)) (q (w 0xdf43b389d108fa 0x10a41e0840308a6 0x124c22f8b9f01ca 0x1c2c4dc43c18036) (w 0x1b543c044298036 0x124c21487890f06 0x191a214c4350036 0x3534164892513c2)))) (q (q (q (w 0x186600d87c90e36 0xc4c32388411b81 0x124c3bc8619043e 0x1cfc21482730f32) (w 0x10d4072876717de 0x1072214c3c108be 0x6c4a488571b72 0x16f407785128c33)) (q (w 0x26441c5861881df 0x10d4249842908fa 0x18b64a58dc08853 0x6c4a4817f1271) (w 0x4246d5873a82ff 0x10d400d817f1a9a 0x10a4201849308be 0x126c424417f8782))) (q (q (w 0x24041fc83e512ca 0x117c5cf817f077a 0xfac46a8a7a82ff 0xaec4ad43c188be) (w 0x100c23843eb8b72 0x18ce07287668853 0x117c31dc3bd1335 0x14be249852e8c83)) (q (w 0x6b4276855705c5 0x54c5b488bd03ee 0x188420e81010a5e 0x25242dc88570c9a) (w 0xde41c58493086a 0x2462297c01b06fa 0x144c27288f10202 0x117c21a852f0b7a))))))) (q (q (q (q (q (q (w 0xde4426873f0926 0x6c1c5845306fa 0xf0422f846912ca 0x5fc1ae86410c66) (w 0x4cc43f4513973e 0x123c3c387830efe 0x6c24985b90c9a 0x144e2898a64891f)) (q (w 0x1574297c9d90551 0x100c247827312d6 0x21341e0851307da 0x114c1be83790c66) (w 0x2e7c0bf835d0c82 0x3bc1f5875882ff 0x2e7c4e8847d0c82 0x1dac3d9849308be))) (q (q (w 0x5fc3be87b101ca 0x124c21a817b0036 0x5ee00d817f0f66 0xf1a1f5c01b1a19) (w 0x114c1be8379109a 0xd741e086410f5a 0x5fc3b5877d02f6 0x5ee00d8b9f01ca)) (q (w 0x215c0bfca1b0e55 0x286a1e3c01b1292 0xf1c2df87391aa2 0x123e0ab879916d2) (w 0x18e2289c3c70f31 0x1c7c3b08c8f018e 0x6c28987990b7e 0xc64107824916d2)))) (q (q (q (w 0xe2c24784710806 0x1cfc1fb86411322 0x2e7c60089d11736 0x117c0bd86330b7a) (w 0xf9424d83de87ef 0xef622f83bd07f2 0x15aa0a5c2010295 0x126c54b82018036)) (q (w 0x1e641e3838b1322 0x117c2de83bd0296 0xf1e1c58512877b 0xef423e86411322) (w 0x1e345cf83f70296 0x1c342018964877b 0x180c20e8a910716 0x4244a485b910ae))) (q (q (w 0x52c03087270ea2 0x9921efc01b08be 0x12c4142809d0ade 0x1fbc45b87e7053e) (w 0x1edc3af82bf02de 0x18dc1f687c90e36 0x21fa132c01b0b72 0x1c443c78755057e)) (q (w 0x994142c01b0f2e 0x9961f6884d0a86 0x2da44398b170865 0x16e4301815702aa) (w 0x2a421fbc01b0296 0x1cec39087630212 0xfdc238840304ca 0xda407285b90c06))))) (q (q (q (q (w 0xde41be884d0e7e 0x117c0a5806108a6 0x39421a83df0036 0x5ec5cf83c10c82) (w 0x1863c683bd06ba 0x1c520bdc3c71311 0x1bec49281530572 0x1b743f2821d0c8a)) (q (w 0x5ec3d9877d0eb2 0x300439f840108e2 0x15020bdc01b08be 0x1546818907184a) (w 0x354c07181590256 0x5ec1398c291a4e 0x1d9c587845306fa 0x27a423e8989074e))) (q (q (w 0x39420080f908e2 0x5ee5cf845f00c2 0x9963cc85c30ef1 0xef63d985c30ef9) (w 0x4120bdc26502f5 0x1dac3bb87271952 0x16842638d6a820b 0x2c5c2198142878f)) (q (w 0x1e640bf867f0c06 0x131c6c243df8036 0x31c31c820f0a82 0x1ea43ac871502de) (w 0x41458783c707be 0x55c0aa873f16d2 0x11f41c5817b1802 0x11c44f4837d1312)))) (q (q (q (w 0x2e7c07280f908a6 0x6c030840108be 0x35dc4eb8da481f3 0x5ee3cc8b6908aa) (w 0x1c443aa810906c5 0x1e6422a87790e56 0x1540f2890686c7 0x349c020812b02c6)) (q (w 0x2a341398aaf14ea 0x5ec0a9836312f2 0x10d45f7873f0ece 0x3e422f8b9f01ca) (w 0x184200838108a6 0x1cfc4118ca08083 0x1eb41de8bef117e 0x1043d9877d0f56))) (q (q (w 0x10607c845f086a 0xc240ae84cf0b41 0x10042ce857b0802 0x3e40308b9f0082) (w 0x215c42084d68083 0x369408488110bf6 0x2da439587911b42 0x1e643c985c10036)) (q (w 0x117c5f7873f0f1a 0x17042d2405582ae 0x19e43698d770f26 0x254a0bdc79902fe) (w 0x1eac3d684f30b82 0x158c1c5817b0f66 0x10402a859d1312 0x2e7c21a80f908e2)))))) (q (q (q (q (q (w 0x6c030840108be 0x15622f89930083 0x3e637e816f0de1 0x4ae0e8812b1a4d) (w 0x1c9c3b288290eed 0x4ae072812b0ed6 0x167a0bdc01b13e9 0x6c38d875f01fa)) (q (w 0x5ee2e0817a81fb 0x1cec38381091c11 0x6a407e817b0f66 0x71c0b183170b42) (w 0x5541468b69020a 0x6b439f812b02ae 0x154427384ed0a46 0x16742b1857b0aaa))) (q (q (w 0x114c238837d00aa 0x19041c583a711b6 0x1004020835d1312 0x10d45cf845f00c2) (w 0x319a020c01b01ca 0x37452840558a3a 0x1de447d81e680c3 0x6c24987e50c8a)) (q (w 0x30cc2388149029a 0x1d9c020845f01de 0x30c423e89011846 0x4d423840dd81ca) (w 0x374077c45f0802 0xba431940dd8082 0x1d5206ec04101ba 0x1de43cb87931ae6)))) (q (q (q (w 0x220449a40fd8036 0x5f41f088ee820b 0x35dc26e412b9962 0x34920bdc7990f22) (w 0x14143c441e785da 0x10d400d862d08aa 0x3943b382e901ba 0x37622f89930082)) (q (w 0x21043cc830f0f25 0x52c3f286451292 0x23b2072c7970036 0x10d4072428d8576) (w 0x3743bc8af7067a 0x117c61984af0082 0x2da40fb40dd8082 0x10407780dc81cb))) (q (q (w 0x1edc0b7875e8083 0xa34324831481bb 0x2f1c2ef40ef843e 0xd760638710862b) (w 0x1bdc31b8153053e 0x274463a887b0b72 0x117c61184710e7e 0x1cfa1b1c01b0eaa)) (q (w 0xe0600d8bef1ae6 0x43408583590ca1 0x15641c5841d0836 0x16440b98563076e) (w 0x1e3c43f84ab051a 0x1f7442b838108fa 0xd8c3c986e31292 0x1d544168145067a))))) (q (q (q (q (w 0x1cac3c884e31a76 0x10d43c687790f2e 0x42e00d804108be 0x277a086c01b0dc5) (w 0xc5419241738036 0x28cc22f844d17de 0x2052146c04108f6 0xf0417782f30bce)) (q (w 0x31d407743158082 0x1e4c3c784ab0eaa 0x142c3bc87971a76 0xc5422f8be10e7e) (w 0x3be085828d0c66 0x10407782f50c65 0x42e00d891881df 0x3bc146c2eb0c65))) (q (q (w 0x100430740ef8082 0x351a077c04101de 0x127453843158a36 0x3bc2de810508fa) (w 0x11f408243638c66 0x2d942d8812a8703 0x1041b1838105de 0x3282095c0ef0c66)) (q (w 0x1de43c9813f0faa 0x3041b1c73f0036 0x13944788d530202 0x142c082884917c2) (w 0x3bc319812b1326 0x416020828d08be 0x9cc658852f0c1d 0x3bc08286330aee)))) (q (q (q (w 0x18ec5e140418082 0x1e5a077c04112ca 0x6c09f4105972e 0x4fe00d81428257) (w 0x5020a1c01b07a1 0x6c09e41418036 0xa3600d841e827b 0xf5a1c0c01b07a9)) (q (w 0x6c1e943bd8036 0xf1e00d84208783 0x18e21e8c01b10e5 0x6c48b43d38036) (w 0xf5e00d893287ab 0x257a1efc01b12b9 0x6c3f343e18036 0xfe600d868487ef))) (q (q (w 0x252220dc01b0b71 0x6c372441d8036 0x108600d8938883f 0x2b7a196c01b0659) (w 0x6c3f644558036 0x124e00d8a80891f 0x254a24dc01b0fe1 0x6c63c449d8036)) (q (w 0x135e00d8c60895f 0x327a272c01b1341 0x6c63e45058036 0x144e00d88b28a17) (w 0x2782297c01b19d1 0x6c66d45518036 0x15ae00d8b4c8aab 0x2b422b7c01b1079)))))))) (q (q (q (q (q (q (q (w 0x6c40c459f8036 0x16e600d89228b4b 0x20422efc01b19cd 0x6c70245e78036) (w 0xf2600d83c88c5b 0xfa126c01b0499 0x6c4a7403f8036 0x6e00d89b88c67)) (q (w 0xcc231cc01f18a5 0x2b4c46b46419ad2 0x19260b783d28c8f 0x1682325c8dd01dd) (w 0x2b54236464f8826 0x150232dc1550826 0x11f2335cbc119c2 0x992336c5031986))) (q (q (w 0x13aa33cc40f1532 0x241b0838300a6 0x62c04280870056 0x10c0b1826b04de) (w 0x19e4124823b047e 0x14e423e84c7066a 0x2e6c336853d135a 0x10042ae855911ae)) (q (w 0x7e2029c413081e 0xf0433b862118ea 0x1924430438396d2 0x2da464283830eae) (w 0x92411d8d210e7e 0x104c20083ed0a52 0x140c29e8265041e 0x235c5cd847d160a)))) (q (q (q (w 0x103c54c85571986 0x1b5a1c1c0530716 0x155e20083830cae 0x9e2336c603027d) (w 0x994145816305ce 0x13d233cc59b098e 0x18f43c8467b8bba 0x30464582ad02ca)) (q (w 0x18f633d86770782 0x332467f88270281 0x2da431e87690f3e 0x9942378915029e) (w 0x147c39f8679126a 0x2d422e85570a36 0xe0c2ad86d7049e 0x10041f680530716))) (q (q (w 0x14e2078a990826 0xe0e0b1824504c9 0x14c2cb853f0af6 0x21b428e840f1532) (w 0x14c2cb851d11ae 0x14e428883828aaf 0x39a1c1c8d70a7e 0x6ac0c88d5304ea)) (q (w 0x31d4150403d807a 0x64627a8c4b0eaa 0x642288c5111bb9 0x17ec2fe88250bae) (w 0xf46258c85027e 0x93c0b18245112e 0xf62888b6908fa 0xf040608d531909))))) (q (q (q (q (w 0x4040a085fd0ce6 0xc1c4b78cd1085e 0x147c2dd854106f6 0x15844e1838b0a22) (w 0x147c23e857b007a 0x53c3c5851116d2 0x147c39f85bb122a 0x16ec46b846f04ca)) (q (w 0x10041f685570706 0x15ec2078a990826 0x165c58280530b2e 0xfd429e403d80a6) (w 0x146c53c83250a06 0x8fc5394053950a 0x1b5c2bd81628323 0xb8617081628707))) (q (q (w 0x11740c8838308fa 0x14c542846b118a 0x14e01e89b1007a 0x9942bb881f1531) (w 0x167201ec03d00a6 0x1e5401e84090af2 0x14e41b83bc807b 0x113441688d714f1)) (q (w 0x24044fd847c8323 0x2a340b1823f13e6 0x1e540c88265150a 0xbec22943f5807a) (w 0x58c11f86d107ea 0x6441328a8d150a 0xfd632b8795007a 0xb5c2cc81b70f55)))) (q (q (q (w 0x17ec2b088250716 0x142c63b84af049e 0x55c1738b690ece 0x1041c182fb08e2) (w 0x147c480873f11ba 0xfd42dd851b1736 0x99421a8a8514f2 0xfd63ca803d0322)) (q (w 0x1b5c2bd88f502c5 0x9942de8b9b1042 0x100420487950322 0xf41fa846308d2) (w 0x12be20788ca88a7 0xf601e83f508a6 0xfd62578a7911b9 0x35ac4b6824f0c79))) (q (q (w 0x114e39f8c85079e 0x3d405888ad0ecd 0x25b40c580870056 0xe2c4858101121a) (w 0x17f441286730782 0x376c229813f0bf6 0x19da015c73f0a86 0x37b2043c3810cda)) (q (w 0xac04340b19ad6 0x150c6ed80b1190a 0x53c0428b690f16 0xd7c48a846f0086) (w 0x103c52e833514de 0x26ac1f684090802 0x376c32d873f07ea 0x150c28d851d0a3e)))))) (q (q (q (q (q (w 0x195c22e8c81007a 0x25b41478c0a8057 0x216233859c8087 0x1e643c6839102fd) (w 0x11aa058c78b010f 0xac3c6418b9a7e 0x4ac3ed8c88866b 0x17ec42b808686bf)) (q (w 0xf40158c8106be 0x17743404087829e 0xaa450d824f0cfe 0x322c06487090e42) (w 0xe4404380c1190a 0x5540a783cb066a 0x21e3c58c81007a 0x12ec077c0ef08d5))) (q (q (w 0x100453c845f0b42 0x3be22f80ee866b 0xae0158335010d 0xb9c043cddb1625) (w 0xac01e8543066b 0xd7e0b28cea8057 0xfd62e082eb0f31 0x1e62229c02b0f26)) (q (w 0x2fbc26744af8496 0x144603c813e8a17 0x16722abc40114c9 0xbac031459997b2) (w 0x195e22f84288c7b 0x50232dcb4f099d 0x200409f466d820e 0xec405186508cf3)))) (q (q (q (w 0x19ee0ca81f48ca3 0x291a342c51d125d 0x4f2344c17d097e 0x180c20d46918202) (w 0x1a765fd846e8d33 0x6a182ca210609 0x54c66f45c78b8e 0x1abe561877c8d43)) (q (w 0x312235ac38b1961 0x2bc5c746c384e2 0x19bc46f4125824a 0x1b2e2b287888cdf) (w 0x19be62785650cdd 0x63a35ac5630d69 0x1b3e5918b2502ba 0x1b466f38a950c1d))) (q (q (w 0x4f236ac3910215 0x131c2cd405380a6 0x96c083893a8db3 0x2a1423186468db7) (w 0x12fc2ca46478b76 0x165618f8323149a 0x206a36ecd151029 0xf0236fc1190212)) (q (w 0x17243c946e18ce6 0x16ec6a346e38ef2 0x14e40d3853c8dcb 0x1c4e23b87c28df3) (w 0x1b640b188d71591 0x128c0f5850d0b5e 0x1acc0b146d98ef2 0x118c56481628e47))))) (q (q (q (q (w 0x16ec37286a90e46 0x1e4c36c87790946 0x170c3cc87790b92 0x353c27f44a38ef2) (w 0x1b661bc83648b87 0xc8c372c8d709c5 0x4ce38581328e47 0x29aa385c43f14dd)) (q (w 0xae4186472f889a 0x1dfc38b875b061b 0x1c64186875c8e87 0x12843a184770c52) (w 0x1adc2a4854d049e 0x128c33b86710c9a 0xab43aa430d841e 0x58c388819f0196))) (q (q (w 0xe44186857f0182 0x1e32186c78b0a3e 0x36fc52f82dd1216 0x7942508163033e) (w 0x99417a81588aff 0x19c445787668ce3 0x1c443aa82470572 0x14a43bc879102c6)) (q (w 0x16342bf81e50e7e 0x35fc2b181e5061a 0x165c33583ed0f2a 0x1acc569851f13fa) (w 0x11342518acb0a1a 0x100420982650dca 0x35fc3c7872309c6 0xc3627182650dca)))) (q (q (q (w 0x20542cb882d1151 0x138c2078265061a 0x150c01e84e2861b 0x124423e430d861a) (w 0xc3618686e28923 0x2602182c6b30609 0xbcc3b3457f8976 0xc3442e84e28cd7)) (q (w 0xc3613286e30946 0x16144bc853b02c5 0x4a452d44a3930a 0x19c603c814089c7) (w 0xf42359c07107a1 0x346424546e3861a 0x1e5423b810d0d1a 0x152c35c810c8dcb))) (q (q (w 0x1e4417986e48e47 0x1e3c2d084a90bd2 0x11fc5428ac902c6 0xc34251859d0aee) (w 0x96c50c854a8bd3 0x17a43aa810d0d72 0x207c22146e5861a 0x131c47b83fe8887)) (q (w 0x1d9c2d782f302c6 0x1de418685850dca 0x1e5423b859d0f2a 0x1b96251878f0c1e) (w 0x17c45484430db1 0x229c28d850109ce 0x58a221c6e50f22 0x110c2c281e1062a))))))) (q (q (q (q (q (q (w 0x1b943c88501114e 0xc54307847e862b 0x5dc02b43158946 0x110e0db859e80af) (w 0x2b1a251c1570631 0x117c22e8a4f0892 0x279c38846d988f6 0x1144416872b006e)) (q (w 0x1e2c22e878d08c6 0x57c053403788be 0xdc38884cd0352 0x1e2c22e878d13ce) (w 0x1124232846308be 0x1e5434c84510e56 0x114439581090daa 0x117c3c5845d0f1a))) (q (q (w 0xde24184350b6e 0x1e6421a852d0b55 0xd6a0d4c41d1082 0x1cfc19f81f700f6) (w 0x13ac4268489035a 0xa3401d835708ea 0x2e7c0848795071a 0x1e2c39580b102fe)) (q (w 0xcc433e84ab086a 0x13c4418810d0d1a 0x2ebc6bb84f306ea 0x16dc3c6841f0d62) (w 0xee3cc87970f26 0xcf4475830f0ef1 0xec227844b15ee 0x4a442086450352)))) (q (q (q (w 0x16ec01b8799083a 0x117c3cb845d0f26 0x293a01bc4350b6e 0x37042d5879509e2) (w 0x10d42db879709ae 0x16dc20e88410f32 0xa341ac86688077 0xcc4085867d071a)) (q (w 0x1b543ca86d90f22 0x20b4395833d0212 0xdc3c7803b08a2 0x117c3c5845d0f1a) (w 0xde21a808b0b6e 0x20b439584230f31 0xdac334833d15ee 0x42c1468795071a))) (q (q (w 0xcc408c867d0daa 0x1e3421a80370ece 0x16dc22f878b08ba 0x46427240378116) (w 0xaa4658824f0ece 0xe042c780c10ac6 0x195433a87dd0eaa 0x1e541c58331021a)) (q (w 0x1e3422f878b0722 0x354c3aa403b88ba 0x1de20d4c0c101aa 0xcfc01d430f9a76) (w 0xee3cb8345068e 0x15743aa824f07c1 0x53423983c31962 0x279c4c7872b0ece))))) (q (q (q (q (w 0xe2c19885db0cfa 0x117c3c583910f2a 0x32721a2c45d0f1a 0x1d5414282bf13c6) (w 0xa163cb871107e6 0x32c417682f50b15 0x534239834f050a 0x263c39583270ece)) (q (w 0x19f42eb89e70702 0xcc408685db0cea 0xfcc22e878d0b76 0x1e2c38880c90f2e) (w 0x1c441a2832508be 0xda41b583730d42 0xe343ca803b0cd2 0x11743c6838b0722))) (q (q (w 0x22c22f87970f16 0xfcc06483c08077 0x126c1dc810a868b 0x182c2e5832d022e) (w 0xcfc33483890cce 0xf040a180cf01a6 0x1a84239836907da 0x19d41a2871102a6)) (q (w 0x22c01b803b0662 0x1e2c22e878d0f26 0xde2db845f0f2e 0x172c01dc0730281) (w 0x1e3408583b9108e 0x33c37b8387070a 0x22e2ed83c101a6 0x211c2b381a90f29)))) (q (q (q (w 0x46408b87670b96 0xe143cb878d0116 0x34c06786f7070e 0x2da40fc408b8782) (w 0xab439f80d382ca 0x163c3c78533166e 0x20c408687dd0936 0x1e5c22e808b083e)) (q (w 0xf040608b6d0eaa 0x22e198845f0f16 0x22c085c6750661 0x50e11483fe8117) (w 0x11cc0aa832d8ef2 0x22e37b808b07da 0x1d9a19fc4510c31 0x2a8a1a3c78d07c6))) (q (q (w 0x2a409b82eb173e 0x118c22e82e90632 0xba40bf40a988ca 0xcfc3cc83310cfa) (w 0x1bdc3c681430ef2 0x22c22e8435068e 0x4de19686f68117 0xba43aa89cb0e55)) (q (w 0xcc42ed81370152 0x1e2c3c985b7006e 0x2a622e878d08be 0x4de3aa80d50841) (w 0x1cc40b80670261 0xcf458b827f001a 0x1e2c228882d0e56 0x1d9c08c843508be)))))) (q (q (q (q (q (w 0xcc42ed85f50f1a 0xd543cc417f88ba 0x2a43b3811902fe 0xe443ca86f7086a) (w 0x16dc01b87110116 0x1e3422f878b0f26 0x8c43540a988ba 0x110c0d6873f10d2)) (q (w 0x28dc3c8817b09a6 0x1d544b9878f1456 0x9fc06080d5079e 0x1044205899108ea) (w 0xe2c3cb814908e6 0x1c4404583910f2a 0x2a43c58793006e 0x1a343c687670232))) (q (q (w 0x117420e869b021a 0x108a011c45f0b6e 0x8c39580a9886e 0x22c1c887950f32) (w 0x1e4c2db80370e22 0x11743c6845f0f16 0x12d425640238ece 0x42e586bf1462)) (q (w 0x9fc0068073079a 0xe341c886f7162e 0x1e3422f878b0726 0x4343ee83310bb6) (w 0x34a000c5a308ba 0xab417f873f0dde 0x1d54180816318e6 0xc0c13f80c101aa)))) (q (q (q (w 0x20c401180010e56 0x1c440458797083e 0x1e2c3c985b7006e 0xcb2000c45d08be) (w 0x1082011c6f705d2 0x8c39581090352 0x22c1c887950002 0x11743c687930e22)) (q (w 0xdc2db845f0f16 0x11ec3f1878e8003 0x8e65889110ac6 0xde3c681091389) (w 0x1e4c01182f51b81 0x22ea011c5b70f2e 0x8c3aa8285057e 0xe2c20c8795064e))) (q (q (w 0x21041a28c4f0702 0x108433a87dd0bae 0x1cac198810d083a 0xfcc064827f006e) (w 0x1e4c2dd800101da 0x1e5c3c5845d0f1a 0x2faa000c5b708be 0x16462b88ab1b1e)) (q (w 0x16ec23d8ae91612 0x4aa011c1cd08ba 0x83201bc1190bb6 0x5940d68475197e) (w 0x1aec15082d90a9e 0x96c01b86350c7e 0x1e3408c85bb0722 0x117c3c580d508ba))))) (q (q (q (q (w 0x1ce2ee82d480b3 0x464045c54f0d7a 0x317412d875481a7 0xe4423a80d3049e) (w 0x1d52069c78b0f2a 0x2df401382ad00b2 0x1e342dd80d3094e 0x117c3ca876708ba)) (q (w 0xdb426c835a80b3 0x35ec02483b50682 0xef416583c705b2 0x209435b813d16da) (w 0x18bc2ed86750cfa 0x35412d82a10c6a 0x1640b281830eaa 0x1e541c887670232))) (q (q (w 0x11743c6845f0f16 0xdb423b835a80b3 0x35ec02483b50682 0xef416583c705b2) (w 0x209435b813d16da 0x18bc2ed86750cfa 0x35412d82a10c6a 0x3042069c3910232)) (q (w 0x139c2778ccf0526 0x19fa09ec1770b76 0x11dc045407380e6 0xf1c1ab813d0f22) (w 0xe4408c800100e6 0x1d9c0b280d30eaa 0x11743c6845f0f16 0xc344e2871080e7)))) (q (q (q (w 0x170455387988117 0x30401b8331061a 0x5dc039824f0552 0x1d9c0b280d30eaa) (w 0x117c3c5845d0f1a 0x133a039c78f0f26 0x166409ec59b081e 0xa9c10d8bdf051e)) (q (w 0x4f609e859c82ff 0x1d9c5a380370d75 0x117c3c5845d0f1a 0x1c42438052806f) (w 0x4f41f68be508ae 0xdc2b1859d0b36 0xe4408c80010b76 0x1d9c3c780d304b6))) (q (q (w 0x11743c6845f0f16 0x1e2c0bf875501aa 0x11fc039800108be 0x34a029c79500b2) (w 0x1663c7875518ea 0x22a021c0430279 0x2a8423384130632 0x57c5ef8bad033e)) (q (w 0x46400080590086 0x1e5422e878d0ece 0x14c39f845f0f16 0x1174319878c8087) (w 0xbf43cc40538ece 0x1663c9830d0b82 0x1c441278abf1989 0x1ae406080c90552))))))))) (q (q (q (q (q (q (q (q (w 0xe44000810d00a6 0x1e3422f878b0f2a 0x197c3cc407388ba 0x1cc18685c100b2) (w 0x16602187931ac2 0x17042cd8d8b0f31 0xdc0298563061a 0x1e4c02c875501aa)) (q (w 0x1e54000845f0f16 0x10dc2a840378086 0x14e12184a28087 0x46422f89c50f15) (w 0x16622e878d0ece 0x1e646d885f90131 0x1b5c17c82f708f6 0x15ec546813d0812))) (q (q (w 0x117c3c5845d02be 0x369a039c0370002 0x5542bd8319080a 0x58a045ccc50826) (w 0x320c17e8085159e 0x1642e087990aee 0x1e4c045871100e6 0x162039c0370002)) (q (w 0x338a02cc073061a 0x2a41aa872b086a 0x331420985770f32 0x46400080590e22) (w 0xdc22e878d0ece 0x1c4201bc073061a 0x1e2c48780598c9e 0x58a039c60308be)))) (q (q (q (w 0xbb402b808b9156 0x1d54038820f0e7e 0x328c09f83ff07d6 0x1cac32787110192) (w 0x1e342dd80730212 0x106c301864d08ba 0x1caa039c45f0f16 0x11743c689e705d2)) (q (w 0x26601b845f0f16 0x1cfa02cc00100b2 0x1cc3bc40a98382 0x420d860300b2) (w 0x1e6202cc793006e 0x1e4c02c85c11906 0xfd418640598002 0x34e064871080e7))) (q (q (w 0x4f61f684131586 0x1cc19886750b42 0x1e343c980590f2a 0x422f878b08ba) (w 0x42c09e4059806e 0x42e326831080e7 0x1de20bfc6750779 0x106c15c86030132)) (q (w 0x117c3c580c907be 0x264173830c8133 0x104c38884c302c6 0x1d542ae824f1536) (w 0x1642cb80371962 0xc6418641a98002 0x133c04c81a7050b 0x32c412787550352))))) (q (q (q (q (w 0x103c23380370aba 0x104c38880590b2e 0x99419840998002 0x279c39582f505d2) (w 0xf0433b86750c06 0x11743c680990716 0x1c4406483ed006e 0x117c3c580010826)) (q (w 0x6a6341841c8133 0x1e642e082659aee 0x1c434842d98f26 0x35439f87f515ce) (w 0x594538875518ea 0x434301868d0916 0xb6423d878f0836 0x158c2a987990b82))) (q (q (w 0x1e4c04c859d0c1e 0x16423a84a90002 0x26622f878b006e 0x117c22e84091561) (w 0x23c0298b68865b 0x1d5463a83dd0c42 0x130c538878f0836 0x7341c186010e7e)) (q (w 0x117c22e81ad038e 0x1e642e0859d0af2 0x16ec5b1832d0c1e 0xcb430780370f26) (w 0x99400080590132 0x183c2b187990b82 0x1e4c04c832d0b3a 0x1672047c0590002)))) (q (q (q (w 0x210433a813d0d5a 0x17046bb841d0662 0x1e5400087930f32 0x1e3422f878b011e) (w 0x130c5b2409988ba 0x16401b800104cb 0xcf6175830c865b 0xcb43c784770926)) (q (w 0xdc00085630b0a 0x1e2c04787950722 0x1e4422e878d08be 0xc34198432d8132) (w 0x4f41758675067f 0x404c832d0b3a 0x1e5422e878d006e 0x26622f878b011e))) (q (q (w 0x16742318acd11ad 0x7341f5873e827b 0xc941758b670ef2 0x160c2c281630996) (w 0xcb62dd8b83027a 0x26741a3c3231505 0x23c04c832d0b76 0x1643c9803708ba)) (q (w 0xcb41a343558002 0x1e4c01b808f0132 0x14621a3c00100b2 0xcb41aa83471306) (w 0x401b80590132 0x1cc2ce43478f26 0x1e642e0834700e7 0xdc0008793065a)))))) (q (q (q (q (q (w 0x1e5422e878d00b2 0x26422f878b011e 0x1e340398000865b 0x1e2c047879508ba) (w 0x158c249407388be 0x1e4c3cc85c100e6 0x117c3c587950722 0x23c23a845d0f1a)) (q (w 0x16145b24073865a 0x11fc2618073027a 0x40478099065a 0x1072000c059006e) (w 0xa2c2ae40379696 0x25d407340598526 0x26d422f8863131a 0x107a039c26b0552))) (q (q (w 0x17040d4408f8d3e 0x4f62b1809989e6 0x2d120d4c24f124d 0xcb63a08d0b02ae) (w 0x250213ec0b504f9 0x347441683478822 0xd6625e882c86ab 0x33aa1adc1490d39)) (q (w 0xafc1fb436b852e 0x330c56b841486db 0x9b45cd8d8c86e7 0x340d9888286eb) (w 0x10840a082d70092 0x107441283310bb6 0x191436288768703 0xe162b2849c8707)))) (q (q (q (w 0x52a1c3c0010b79 0xe26237845119e6 0x2c221c9c8f50619 0x34b40b143c388f6) (w 0x2314200864a878f 0xc3420e43cf88be 0xf8e359820487c3 0x1d92047c08f09bd)) (q (w 0x13f21fac7750576 0x87c0fa442386ee 0x18e031831883eb 0x4ee4e381070275) (w 0x108a18ac8f90629 0x3424615442383ba 0x115e03c85e6889f 0x148c104819f0fe9))) (q (q (w 0x113c0b14209839a 0x2a9223acbb5089f 0xf4a205c40b0822 0x3314073441180f2) (w 0x231407344878802 0x16c00f8155093b 0x25e420284cb05d6 0x168413882731bb6)) (q (w 0x121a02dc2671b0a 0x99c17584ad95ae 0x9cc138801f00b6 0x1c406083d0803f) (w 0x35d202dc01f061a 0x2b642678321069e 0x2de225ac26704e6 0x81e13382071996))))) (q (q (q (q (w 0x35aa25ec4770e45 0xb6c31c44cd9bb6 0x2267c5bb0856 0xbcc26cc1630c8e) (w 0x22f407244df84ce 0x1624191806e81cb 0x25c04a8085029a 0x106c0d6862101ca)) (q (w 0x130c263847f1612 0x2b6422e815d034e 0x1cfc186826704e6 0x11fc1b98000812b) (w 0x2540b181c71612 0x137c22e8c0f0032 0x133c215827304ce 0x130c23f8a608033))) (q (q (w 0xb9c191816306ca 0xcd403180850b12 0x2b6422e85bb0032 0x66133827309be) (w 0x1e2a04ac3350001 0x1e543c8878f0ae2 0xf8435b80978f1a 0x6424084a7012a)) (q (w 0xa8c139824f08ba 0x16ec215802701c6 0xeb41dd859c8033 0x1b7c3be4095877e) (w 0x211416d820481cb 0x1ebc56186fa894f 0x180c3398079065a 0x1cfc20d810d07a2)))) (q (q (q (w 0x1e9c49e8720865b 0x1cfc196824b0f9e 0xba40c5815707da 0xcb446e842c865b) (w 0x2b6404a82dd0996 0xb9c175831902c6 0x36c07183350182 0x9c41338c0f094e)) (q (w 0x9cc151842b0032 0xffc3c0432d8c7a 0x1aaa19ac30d09e6 0x14d2267c30d0252) (w 0x25a19ac30d066a 0x1cfa26fc525171e 0x108408084df145a 0xcd418683e10d6e))) (q (q (w 0x93c3c98799099e 0x25419680190182 0x12a4138842b01c6 0x16f4133827315b2) (w 0x1abc3bd40958032 0x99467d43358f0a 0x10841ff80e484cb 0xb741028b8f041e)) (q (w 0xc3419183ad05b6 0x235c0c543ad8b46 0x16f41328527075a 0x99c1388273012a) (w 0x38c60782a30182 0x10ac1968019004e 0xffc10f8792812b 0x1cfc0c5c30d0ef2))))))) (q (q (q (q (q (q (w 0xcb404a82a30fea 0x29b204ac42b181e 0xc3421080970202 0x93c1b983e10d6e) (w 0x304133827104e6 0x264c215832d01c6 0x562071c019012a 0x58c17a8541048e)) (q (w 0x27f41798acb0b2e 0x103c46b882d0a1a 0xcb404a80e310ba 0x99c21580db0032) (w 0x2560ae8d428033 0x1bfc38184bd0df9 0xc3412386e300f2 0x14342a040e39902))) (q (q (w 0x1cfa0acc1ab06a2 0x158c0ac823701c6 0x58c2638a850b36 0x99c139824f012a) (w 0x81a04ac2a30182 0x14745ae40e38396 0xa8c1398481012a 0xd8447c8414812b)) (q (w 0x229c2808a7f08fe 0x64139809503a2 0xfec20680e6812b 0x6400184ac81cf) (w 0x99c139809504e2 0x2ee4100878c82b3 0x109c26680c1061a 0x16241918c4708fe)))) (q (q (q (w 0x5642ce83bf1a7a 0x2b642638163038a 0x9cc133809506e6 0x256151801901c6) (w 0xc343bf85a50df9 0xc341ff877881c7 0x83c13384a702b3 0xa8c00c81cb040a)) (q (w 0x7c253873e838b 0x12d200fc2a304ce 0x16c4358205034e 0xa8c133827315b2) (w 0x16e00c81cb012a 0x2d442d780510389 0x69c2d0859b01ce 0x350c001827104e6))) (q (q (w 0xf8c39f805b0032 0x72c18682a30182 0x7e00f873f0032 0x1463c98b490f31) (w 0x4246bb84310f19 0x16e095872b0f32 0x19143c98ca10ef1 0x304028805b0e7a)) (q (w 0x144516879280a3 0xc256859d077e 0x16e431849c80a3 0x1672073c527070d) (w 0xc5a881c5890e 0x9961b08a7e840f 0x142196c3eb0ef1 0x44b44051861a))))) (q (q (q (q (w 0x162400184ad00a2 0x99c00184ad0b3a 0x6404a801f040e 0xc02d827304e2) (w 0x9cc1388019040e 0x16e204862280a3 0x132c192826501cd 0x16bc62885a112f2)) (q (w 0x1446a1805b038a 0x9cc00f81ed05b6 0x25400c800304e2 0xab462f8ba48033) (w 0x99c139816318ca 0x15a4442401f8032 0x16e0e684e880a3 0x15a04ac2e51971))) (q (q (w 0x1a0439b40578466 0x1cea073c24f04d6 0x13920e2c7770cda 0x81e06082a9049e) (w 0x74a132cb6907a5 0xbac03141d388fe 0x99e46b85a080c7 0xaa417381771875)) (q (w 0x2f8416c4351855a 0x158c147816305fa 0xab41548c1302ee 0x1c409d4361807e) (w 0x30412782a3040a 0xa9c09e8c108277 0x7845f087910276 0xbf417d87990e56)))) (q (q (q (w 0x1d9c1b0803f045e 0x34d4608413b8f26 0x4f609d803f02ee 0xa3c2cd834f0a15) (w 0xa9c11988450b32 0x53c18342fb807e 0xe2c370810c86e7 0x15dc3c583ed0ab2)) (q (w 0x11f41b986d10c1e 0x2c9c30f8dbf17c2 0x4ec09e82fb0632 0x4ee1b080c1007e) (w 0xc646df81e51be9 0x368a09ec2a7128a 0x67c50542fb82ae 0xa2c6d343618632))) (q (q (w 0x13d21d6c319128a 0x2da433685fb104a 0x1d9c1dfc14f0e56 0xc1a1f1c13b0e7e) (w 0x7940d38c8308b6 0xf8c50583611b7e 0xf8e127803f0276 0xefe3b383bf0631)) (q (w 0x93c1df8d9b07c5 0x9921f1c13b0e7e 0xaa415380c102ca 0x4ec39f8da107c6) (w 0x1e3463b86d487c7 0x1e543c58435087a 0x12544bd8401122a 0xa4c56d859d180e)))))) (q (q (q (q (q (w 0x794250816305ee 0xc6409e8945075a 0x4ec3b383e302ae 0xbec3cc413b807e) (w 0x4f609d87930b82 0x67c12783bf0e7d 0x4f415682a902ee 0xeb66d0826485f7)) (q (w 0x4f40b281770e7e 0xf5a1dfc2fb0182 0x1d9c3958b6b0cba 0xa9c12782ff07c7) (w 0xbee17d80c1077e 0x57c0bb837306c1 0x53c1f1436182ba 0xab4153824f0182))) (q (q (w 0x4f609e82fb06c2 0xbec09e83891055 0x173209ec15f0276 0x4f455342fb905e) (w 0x115a09dc13b095e 0x21e43c8413d820e 0x19b42fd882516d6 0x2da43b3814f0e56)) (q (w 0x4ec4c9873f02ae 0x1e5a1b0c13b1b12 0xe2601f83738b7e 0x208418c809317e1) (w 0x1e441f7896c8127 0x209427a8879049e 0x2dac5b4866d0bf6 0x55c0a7872b112e)))) (q (q (q (w 0xd843cc83890126 0x24e3b3873f0276 0x24a103c2070841 0x1e52049c13b1802) (w 0x16fc4fc85fb0aa2 0x10dc3cb87111b62 0x1e64395808502aa 0xbdc18c828b0526)) (q (w 0x46422f878b05f2 0x24c3b3845d0f1a 0x4ee6bc8092810b 0x2da418385ff1ac9) (w 0x14c39f814f1b62 0x58c02b88211412 0x1d9c29480850276 0x216049845f0f16))) (q (q (w 0x39c03983730aa1 0x1e6405884370f2a 0x17ec412885705f2 0x2da417b872b0cda) (w 0x924122873f02c6 0x464042823b047e 0x117422f87670f1a 0x1ce04980010126)) (q (w 0xd4400c8095054d 0x16dc01f408585ce 0x40398085007f 0xfe000803e810b) (w 0x24e38880c90f15 0x25615380190559 0xbac5d284971835 0xfc04a83870032))))) (q (q (q (q (w 0x3041d6401980e6 0x1cfc00c80e78552 0x5940318157010a 0x66039803f012a) (w 0x59400c827301cd 0xfc0318157012a 0x6603980850e7e 0x31345cd827518a1)) (q (w 0x1804640801f0552 0x1cc00c82e7012a 0x7c23385bc803f 0xb9c04a80630c02) (w 0x1cc173808700e6 0x1e641c4801f8032 0x1ca01fc07305d6 0xb9c03940639626))) (q (q (w 0x1c445b48a04810b 0x91450480530e7e 0xe44042806300ae 0x1e2c3ca87970f1a) (w 0xfc2dd884908ba 0xa9a01fc01f0032 0x15e2dd824510de 0x6402b82e700c5)) (q (w 0x15e039803f04e6 0x2e6c2ad89cf1669 0xfc13980570b7a 0x660398019003e) (w 0x7e139815d12d9 0x24a46178c5108d5 0x12840d185410b5e 0x58c6258a710552)))) (q (q (q (w 0x9d41ba8993003e 0x2e6c2ad8c0113a2 0x1b0a00fc5bd04e6 0x754488403f83c2) (w 0x1c36180af007e 0x13b4293403f9aa6 0x1e3462580f480af 0x1e6409585fb0086)) (q (w 0x349c080830d0e56 0x584179827305e2 0x632021c0c10032 0xa4c30f8b870c22) (w 0x2ec1b1406382be 0xb1402b4073861a 0xc24039855b0b5e 0x30400c811f00ba))) (q (q (w 0x16f4031801f0086 0x354c16f810104e6 0x15e2de803f0012 0x2449f81cb0a4d) (w 0x7c01f805711e2 0x5f4538401f8b7a 0x9cc031801f02c6 0x312c2de8d530086)) (q (w 0x1dfc25e8784803f 0x156201fc30d0f02 0xac18640438aee 0x15e23081c88057) (w 0x31a202ec3231345 0x172465040638a3a 0x216123868880e7 0x2c1a043c51b1999)))))))) (q (q (q (q (q (q (w 0x1c09240e78a4a 0x47e0f5805a81eb 0x19ba092c3210c75 0x114c186413b8b7e) (w 0x63628e835882c3 0x102a0e4cc810629 0x170431641d58826 0xc2c186831284eb)) (q (w 0xb7e58a830c858b 0x3da183c5bf0709 0x8ec39f40f78a3a 0xd4622e870a862b) (w 0x11f21acc4031885 0x41c3ba43618986 0xd8e5b785c50e72 0xdd638285c50e01))) (q (q (w 0xe1638385bf0e09 0xe1e3ba85bf0eed 0xe2639c85c50e69 0xefe3b885c50ee9) (w 0x1cd20bbc1770e7d 0x11621f1c73b0b82 0x228410443ef8af2 0x12fc073440b9726)) (q (w 0x300a073cba902c6 0x47c5c283c3195e 0x39c0b1849f0386 0x14644ce40e788f6) (w 0x14f40ef85388863 0x1d620efcb670a06 0x1dd2229c715018e 0xf0a22bc70d0592)))) (q (q (q (w 0x31c1e441c38386 0xe9c13b85608787 0x1e341ca879884ef 0xa0c2f744598ece) (w 0x121e150829f08b7 0x1f221fac3f50ea1 0x12563af87830576 0x261a24bc35d0ea9)) (q (w 0xaec49241eb83d6 0x127e2dd86f8893b 0x1d5438882b90035 0x2c42250c779061a) (w 0x5742dd847d17da 0x130c64144a78466 0x12d63058692895b 0x12f62738ccf09dd))) (q (q (w 0xf6201cc039014d 0x12f4261c57b12f6 0x133e5b68754899b 0x16ac57881dd0b9d) (w 0x137e18983110332 0x134273c1db0675 0xa22274c2d505a6 0xd403686a10896)) (q (w 0x244c01c882c806b 0x1134224845102be 0x1d7445187c28073 0x11743c6406d8f02) (w 0x3fc14880a689d7 0x118c232844908a2 0x14fc10783fe814f 0xd4c18685bb0002))))) (q (q (q (q (w 0x2a9c3bc882d014e 0x37aa01cc4650072 0x127c00040a798ee 0xbe40b185b301ff) (w 0x1144100429185fa 0x24c148830d09d6 0x22d201cc03908be 0x145418940938a1e)) (q (w 0x106c2ee864d049a 0x1cfc0db87908403 0x1de4100850105ae 0x106c2ee87670002) (w 0x1174053830d0b76 0x8062098414814f 0x16ec00080a70609 0xfcc1c140a78072))) (q (q (w 0xa461228000849b 0xbf42d780ff02c5 0x183a07fc0a705f2 0x247c388430591ae) (w 0x1e44504873f036e 0x1d9c2808245094e 0x33d40b1872b0002 0xbe407f85b51702)) (q (w 0x6422f878b0072 0xafc3cb40ff814e 0x1d543888c810db6 0x1cac00087670f2a) (w 0x29c00c845f0f16 0x209445640ff81fe 0x282407f43138bf6 0x3fe0538291014e)))) (q (q (q (w 0x29e07f8aa7014d 0x176c3aa8019067d 0x4ac22e8de281ff 0x117c3c580d301fe) (w 0x3fe18180a681a7 0x1f7438888df0f2d 0xa46186870f021a 0x1afc50983690639)) (q (w 0xedc2528573097e 0xef41e083270682 0x33d42ae847d0716 0x9440b282910ac6) (w 0x1c3c1ef829f049e 0x150c14a85bb0b46 0xcc433a841b0c6e 0x11f2148c893061a))) (q (q (w 0xa442bb8cf5095a 0x141c1824291852a 0x2182c039130e 0xc040b183050b2a) (w 0x269436e4305814e 0xc14000831d8a02 0xbfc07f81630522 0x34c05380390602)) (q (w 0x1e5207fc45f0f16 0xa4618683df04b6 0x1e2c06988930e1e 0x29c17f80ff08be) (w 0xd4e15c871c860b 0x1df21b4cb470ef2 0xda41c1c7150572 0x224c1f082910d6e)))))) (q (q (q (w 0x34c22f878b08ba 0x158c05382ff01fe 0xcd4561835286d3 0xcc414886750706) (w 0xc341b4859d07da 0x224c07f830505fe 0x117c3c5845d01a6 0x244a069c767014e)) (q (w 0xe4239849f0a1a 0x405380d30292 0x34e053830302c6 0x30406a82a90ea9) (w 0x34c18080a681ff 0x29c17784d8814f 0x3fe07f842081a7 0x1d541278943012d))) (q (q (w 0x1cac08489cb01fe 0xc34240878b0f1a 0x1adc18683310bb6 0x58c22f845d07c2) (w 0x29c17782eb05ea 0xe400084750002 0x15f449a8d3a8073 0x193410783110512)) (q (w 0x16ec186841b07fe 0x34c01c82ef02c6 0xbac3bc80a705d6 0x83c02a40d3814e) (w 0x34c3bc847d07fe 0xbbc0b18039063a 0xe605382eb061a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966303),(11,127242025229758921382625287),(12,1581239),(13,8590467128),(15,133605562474679),(17,8966176092743833968815),(21,136905372213377),(23,5679582271037008922094170879959050),(24,6494015102006911402119),(26,596759036515835473191528243345),(27,576524531696025650),(28,1139543211842830508),(29,157231907741707),(30,136905371951218),(31,73148646198845036336513074),(32,133605495619799),(33,1139547611231699154),(40,2454461274771610029127131088437254),(41,12953395345),(42,132506654736553),(43,990912328974688403),(44,16309174453),(45,1062978719843836079),(46,1139544312495554773),(48,8523395679932774555783),(49,132506654875817),(50,13651113095330943262770),(53,93696215596106098189680687),(54,792356587177400500632945508400),(57,175929444278319),(66,8892371075658583056529),(67,1085496717511073962),(68,111225787635561995961163824),(69,1071955679106105486),(71,576519582752784426),(72,106114751733806),(73,1139543212379676845),(74,136901748514982),(75,111834567592453645356679218),(76,68727262290027),(82,127242468005662085500534803),(83,16980369594),(84,102815948431406),(85,73450766923757856256327884),(88,12766281925974237085811),(89,133605830647955),(92,9298276039463032750131),(93,16040878255),(110,8855473083357954695207),(113,8486367044206531567638),(114,981890280205058075),(115,5030639291597622262496612872216744),(116,106113676992527),(117,75264524673637914204905686),(119,1035947775559917768),(120,17833685210871661313736710),(121,138555110105300),(122,8634076146022420242579),(123,9187564043226314096814),(124,8486322008206566809616),(125,905332936777318548),(126,1117024661869609007),(130,138555110080629),(133,238052857880632),(134,3440768),(141,1080995317913796655),(142,102814874558598),(143,1058470169796796589),(144,8191345281055344517259),(146,1035949974918717653),(148,3383424),(149,19193348118),(153,1116998272919207993),(155,100064148774938),(157,309521584070549423609117614102),(158,2176931999321182937105),(159,19193315342),(160,19193348110),(161,70376328011793),(162,139103053750487),(163,122056328028305),(165,138555110064257),(172,1572912),(173,222104838832168),(176,136901748334721),(180,31131758528153741401669642),(181,13208413748962376736809),(185,66524816007216),(186,14462490573459618586630),(187,100616656707630),(189,13356577748428912345130),(191,1932092074401251350),(197,16107700271),(198,1139543212379840688),(199,55012618834602977764950150),(200,139104932995293),(203,891425031574052344718489616454),(208,126455515504777),(210,999917877485445273),(212,8633918495294235951155),(221,17531121683048928624328710),(225,601709892007997357694217724042),(226,10552672619533012271118),(228,1139547611097555148),(233,599234918808312798646732439724),(234,1139543762404057241),(235,71939720181063231424790694),(239,8892402629447102603444),(243,12550733981),(244,792728651904958600),(245,1139547611231649965),(250,11142342363015744405542),(256,136905372786841),(259,100613904359450),(260,1058448728514699406),(266,15772401710),(269,1089973376687399081),(275,1842034374364004401),(277,222658688614417),(278,33851841631294956146851856),(284,132504104591520),(293,16107184253),(294,124528251822873570605277209),(305,282266651374322594358569009170),(306,648544737774845974),(307,16712007884),(308,100617462005907),(314,563013732679901276),(315,1094498968694907027),(318,1089987120515678387),(319,119859250724886),(322,11812470913),(324,8892402616801242251433),(326,1558296054712582170),(341,8634076146574324023435),(354,21475369008),(357,1558296054712647739),(358,36269877760486248263516184),(360,7505387856700126030729720984199195),(364,138554573144180),(367,12550733953),(368,75264598474125007253766312),(381,9335169525956754808922),(387,563016481593196636),(390,1572993),(391,136352328237113),(393,1292596318933803034),(394,132504104607790),(406,12885827631),(408,3506304),(413,32038452888361113923944458),(414,16980074625),(415,3506368),(418,1540297598853333017),(419,122059280818321),(420,8389140528),(424,76473487368719694414119116),(426,139103120334993),(428,1094495120403931271),(429,14899454105),(430,10200997911),(431,891425033308082321392344514600),(432,1121524965713928361),(433,9150666026735557943323),(437,59822521210098784730594229708680224808),(438,4722911482202137485337),(441,16644055165),(442,1117024658647949328),(447,9187577555674530742444),(448,38689574096640875436392466),(450,1135043455203942416),(451,1135043458022514746),(452,1117024659453255708),(457,11611144321),(458,562999985562935343),(460,1071953479478657070),(470,1080943078560546838),(473,921139219441970303187357696050),(479,1117024661466521658),(480,1540279456911474710),(481,2029353540382831616014),(482,134702188298408),(483,1121515067961409708),(484,211692274780913678),(487,136904634458312),(488,8590114830),(489,216198623187353614),(490,563016481593032760),(491,157234122432534),(492,9187577560622870315190),(494,4722830383870988599310),(495,576491542320398358),(496,3408064),(497,1135039057962737692),(501,7583834159),(503,75264598429080764441837767),(504,8486484144393913065499),(506,9150449853955188408377),(507,576527280542253112),(508,68727597858924),(509,136903762043084),(511,8590467120),(514,1121515067424448672),(517,71939757254718454488228009),(518,136903761952921),(520,216198623187353617),(525,3539072),(526,3408000),(527,3473536),(528,8590147606),(529,33853944816850376856051752),(531,1085496717980573866),(532,122060220399769),(533,842273747645841542),(536,623994324130717185557264957612),(537,819740904289173527),(540,3173164278885084381190),(545,576519580135317530),(547,9335169515515353694236),(551,1139543212647940268),(553,981884784526180375),(554,12765561280206010277917),(555,9150422813657874776121),(556,1135026965347573807),(557,34456525938062699905761286),(579,6287829244992428595538186706436102),(583,4722884455657577693222),(584,131407344902371),(585,576524531696156754),(586,9150666030035837517881),(587,12215058455),(588,128106460790951),(589,544999334170386520),(590,1441220608355999799),(591,132506990665897),(592,12886392984),(593,12953452689),(599,16913399937),(602,2957639),(603,62476251402708055010567876863376916520),(606,8781708649256550039720),(609,1121529913650462901),(614,75264598460616408066244776),(615,1540331134025130066),(619,68727597850716),(621,106114617516192),(623,117279825469337307097825345),(625,70373106712624),(626,70372704010266),(627,32038452901873012317683722),(628,777458383382388615679209488424),(638,33853944816841031007174696),(642,1288061932712206361),(648,157233317068817),(649,576519580135342127),(651,5111781311226268831380319266767016),(663,68727060570159),(669,136905372786861),(682,265735469504053262),(683,16711868576),(687,599232500440088165882096926854),(693,576487143736950822),(695,4722830383871055749134),(703,75264524673637914204881096),(713,252231818252861462),(719,70372703944730),(731,16644964481),(732,252231819058159630),(737,307042983687456023622700843014),(739,8120705080),(741,213856219643910),(743,213308745809960),(744,222652312666118),(745,224851335921670),(746,224853617901608),(747,3449143),(748,102265051414550),(749,3514655),(750,3547451),(751,576523978181894170),(752,216057524879400),(753,2269453),(754,132504104468526),(756,9335174030109896605879),(757,14698422429),(758,3449113),(761,3416349),(763,3547421),(769,3547423),(770,220455571390504),(771,1117024664419311718),(772,3187043),(774,3186987),(775,139104933011672),(777,218258695880776),(778,71939646596776408078729384),(782,2941231),(783,12282405030),(784,3547439),(785,139104932790485),(786,9335137998015013798062),(787,3186995),(788,1085489568872742976),(789,3318099),(792,15532703475857474396182),(795,3547447),(800,70374851321870),(801,136355885244595),(804,3800277003555106373646),(806,3547457),(808,28110587807869520008265734),(809,157236001693722),(811,14429716633),(812,1824024375511933004),(813,72544146395566073649102998),(815,139101174333608),(817,1085496717779247249),(818,3911052058430999183366),(821,16979959866),(822,157234122432526),(824,157233317101585),(825,3449175),(826,3514711),(828,216198623455789070),(829,11142090152090762821673),(830,3514715),(834,136905372786864),(837,9298212923639857995875),(838,3449191),(839,9335169527061367455956),(845,3416427),(847,3481963),(851,492749472607348385689250130003689879191592),(852,139104396099757),(858,1094477526070108243),(859,3416435),(860,3449203),(867,1094503917638443206),(868,14899478621),(869,9298023770806375309376),(871,5111642644108036047927687804731526),(875,9003105606939157643476),(883,5111756551216299013700069774164103),(884,1121516718168629403),(905,9150638968851158327395),(919,1139547061408899277),(1004,13208413754460270542886),(1009,13872496542763753201752),(1012,3099395317540793450536),(1013,3481959),(1017,74962256325246109491986630),(1019,11142297321521979711530),(1028,1094477525801844870),(1029,11437526296992653131814),(1033,4611978784841981575194),(1038,122059280875673),(1040,132504104542368),(1042,3416379),(1043,2580767),(1046,16980353224),(1048,3481903),(1052,1292580925569687590),(1055,8191345281055680061587),(1056,3416445),(1060,1949911),(1061,842267148361449518),(1064,2176963526167573512214),(1065,1139547611231699122),(1066,1094504467595583658),(1067,3416411),(1068,2842967),(1070,1139547611097448664),(1073,16711688345),(1074,1135039057694302232),(1077,1040432130981970062),(1082,1085498366912831664),(1089,1918659564040838266886),(1090,32340684347767820887670790),(1092,11142315338119445266446),(1093,139103120367769),(1094,9150639008432972570679),(1095,100615380688935),(1096,13651153631026661179442),(1100,9150639005139001606187),(1102,13208332681418425950255),(1103,1071985919098314891),(1104,1071985919098216587),(1107,1139543212648317098),(1109,130853629173902),(1110,1414193508872806426),(1116,138546586230899),(1118,1080969473349263407),(1119,1711436585461702748),(1120,1085496717980688557),(1121,14899912915),(1122,16711909591),(1126,76171292834334579537576138),(1131,16711885004),(1134,14832853192),(1135,113643749955257344492765209),(1136,8634112159971199967296),(1138,136903694131305),(1144,1094477526070542490),(1148,1139543212648243404),(1150,12214525975),(1151,8966117539351138853014),(1152,133605831188693),(1154,819734300642893839),(1157,999919527894032538),(1158,98416760938634),(1159,157236001456153),(1160,1094498968359362743),(1165,1099011915513651410),(1167,391845605993062425),(1170,175930249584696),(1173,8892402629997260972201),(1187,14765260889),(1192,71939757254709658328088714),(1195,837765199746654355),(1200,999917878962176135),(1201,14899970137),(1208,130307027828941),(1209,13208413754460270772294),(1210,14161469587),(1211,15772475614),(1212,136904701575337),(1214,1396163716999209010),(1215,8966176093294126874824),(1216,8781695141208057888968),(1222,1121529911972389045),(1224,9298276039463033012434),(1225,16175161566),(1226,136905573965977),(1227,8670969634171383144587),(1230,8781713157805590659276),(1245,238052857880624),(1249,1085473625149415596),(1251,172627285393437),(1252,132504104632497),(1253,1288079527045947421),(1255,133605831123122),(1256,16175128798),(1257,1842129483595890698),(1261,122060555919505),(1266,1121524415823511724),(1267,1288079527045734425),(1271,136903896260813),(1273,1121529914053157077),(1279,8929066404873044705419),(1283,14765719767),(1284,12953452697),(1286,1666430276203339874),(1288,3763460089243790032902),(1289,9335151511563212128460),(1290,9335174027361318961352),(1293,1558314196654506013),(1297,37480832969660159670714408),(1298,9335169527061367455961),(1299,114852675792886373922201692),(1300,73148203422957272563351750),(1301,76171477315286115515269330),(1303,1094504467595583690),(1306,8191327264457341984921),(1308,15906463915),(1313,132506923311277),(1316,65289927314005407328051336),(1317,1071983720075436198),(1318,132506923630797),(1319,8966180598543021744346),(1321,133053122240658),(1322,8929066404872709161106),(1331,1135039612953878729),(1334,599233709365912283561411625098),(1335,599233709365916789913845137612),(1336,133603213631654),(1340,136905372664009),(1346,136905372663977),(1348,136903627743435),(1350,136905506881717),(1363,16980123816),(1364,157236001693710),(1369,102266796662930),(1370,132507124498605),(1371,132507124637869),(1372,1094477525197996179),(1377,12618090910408166268950),(1378,8855274904080005603375),(1381,139104932839584),(1389,16712007861),(1392,74962367014719950362837190),(1393,118210788794518),(1394,76473745663672971553325268),(1395,1058448728716075162),(1396,1094503917571096746),(1397,1071953480081825807),(1399,1441220608355999797),(1400,14020966716625669070901),(1401,1747432393037717551),(1402,1824007880018452495),(1403,14832697501),(1404,1441222253865246745),(1405,1819489987075645487),(1406,102816485294234),(1407,133605831155925),(1408,1094503917571219669),(1409,981904030141407378),(1412,8670987650769452613770),(1414,72846562317888475188551850),(1415,1121529913046163637),(1418,12953542824),(1419,157236269916174),(1420,9335052420824927109274),(1423,139104395583661),(1424,8191340776356541169818),(1426,1135012671227568284),(1428,8966135548799832473746),(1429,8486502191235264069766),(1431,1094498968963571890),(1432,1094498968963571893),(1433,73450582456316567458594962),(1435,127005875363990),(1436,71939609680754869359984774),(1438,1135039063399309484),(1448,16443654365),(1449,14020647011082321240156),(1452,1071983720074961031),(1455,8634058074443668545626),(1457,9298240007917839073450),(1459,1071985919098724522),(1460,9664061455),(1461,12483526683),(1463,1080966175620202523),(1465,164378196393990),(1467,824256600088977543),(1468,1085464278964977830),(1469,102816283992218),(1470,8781690634858845749382),(1471,8966189605742276296870),(1472,139104597278893),(1475,1099011915781652655),(1478,73450730043779953600913542),(1479,8634076146023963771018),(1480,968374537145409671),(1481,8670987648018593210506),(1485,16175194339),(1486,8486321992267675230262),(1487,1135028616763613340),(1490,76171514204273412018692263),(1492,1085496717980590253),(1493,1121530463741853863),(1496,122060287778961),(1499,1121528814205739184),(1502,9150670557825929183400),(1503,1121528814339752105),(1506,1010267275345448851108805279782),(1507,1094503917571219657),(1508,8043744303020015943879),(1509,6862999541770311876754),(1511,72846562340434514563203248),(1512,16175186093),(1514,9150548930945954291766),(1518,8597218688323234226386),(1520,15772401839),(1521,122059482202265),(1522,1071984816164249742),(1523,136903694819527),(1527,15503966383),(1529,819740898048262171),(1532,14698152093),(1534,121510733488343),(1535,106114214731921),(1536,16175055023),(1537,9298276039463032750258),(1538,13208386729564038815782),(1543,12282093703),(1546,74962256325246109491724454),(1550,9150639029324163661929),(1552,1139543212849234093),(1553,16174997679),(1555,120960977551514),(1556,118209782366361),(1559,76171477315285562806427817),(1565,842273747646120104),(1568,1099011914909573335),(1569,1094495120471548039),(1570,224852074258438),(1573,133603213631623),(1574,842273747176317063),(1580,16322417233370934451429382),(1582,127005875388591),(1594,126456051392551),(1595,119857236893723),(1599,1139547611097530544),(1600,139104932995265),(1601,139104933011688),(1602,117659959230487),(1603,8633913996085943459883),(1607,9150620988537844391975),(1609,1094495120403939478),(1612,139103120851101),(1614,1396163716999208998),(1618,842273747176177799),(1619,118207768879242),(1621,222654258888719),(1627,127005875183751),(1630,1914089222441812010),(1632,213858971246598),(1634,16712106137),(1640,8966135553199758000274),(1641,1396207697397170198),(1643,792729753094307879),(1646,213858702778378),(1649,120960775856281),(1650,120960977617050),(1653,891425031574052344718489354278),(1654,2176950012070290743302),(1655,1085496717779411117),(1657,136904097136797),(1659,1918673077040220094479),(1661,1089998668676251814),(1662,73451025250240728497700998),(1667,100617260572810),(1671,139104396075057),(1673,2398310943704054120463),(1678,122060555886737),(1681,9150404801458388541468),(1683,76169411027718040785748122),(1684,19646963250823611354791942),(1685,9187573052623585460403),(1687,9187564047073665196177),(1690,16443080872),(1691,106114953125934),(1698,1950129011758063633),(1700,9150404794861318774800),(1702,1080983767806246939),(1705,133603213631638),(1718,119857237680263),(1719,1121528812863652044),(1726,8707921672963121168558),(1728,74962367014719950362878150),(1729,108203104088588605979025455),(1731,106114952986769),(1735,16309305525),(1738,8855491099955487432747),(1739,1085473625149374624),(1740,132504104689824),(1750,1139543212648046761),(1752,1288131758479573079),(1757,138554573144173),(1758,911200040096166672033479721008),(1765,9298276039463033053394),(1766,157244794028054),(1769,12953427996),(1770,9298212957725321977899),(1777,14631256091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573743 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58c01c850d093d 0xbcc00080a705de 0x643944039814e 0x29e15f82c90e4a) (w 0xe44561885908a9 0x1422f8b8c81a7 0x29e053870881ff 0x6560ce81950915)) (q (w 0x117c1ce83fd07cd 0xc065ce875c8523 0x11aa182c1b70fed 0x1a5c25c431d8072) (w 0xd4e2908b7e866b 0x2b9a1b4c617037d 0xd1c46e43839012 0x2c045e38324868f))) (q (q (w 0xef66a2841a876f 0x354a1e0c6750781 0x9cc4888cd1015e 0x7041188b78815f) (w 0xe41aa41c18302 0x206040873e86ab 0x1ce21fecdcb12c1 0x50c394441589ae)) (q (w 0x17140a981550dda 0x105429480010d92 0x281c39641438e72 0x105421a870907e6) (w 0x50c05383d507da 0xe423741438e72 0x105601c8aca87ab 0xfec19283ef07c9)))) (q (q (q (w 0x9ac66843e588be 0x4ac03a8cc084d7 0x2be46764075827e 0x7342918b6287df) (w 0x104606384108893 0x75a0d2c4130349 0xe45f041d782ca 0x118e01c85bc88ab)) (q (w 0x6e185830d0035 0x171a185c15517c5 0x643bc44658592 0x127e2908cfc88eb) (w 0x153a252c10f0e51 0x172c3098257071e 0x13fc51186a30d4a 0x440ee819b0a56))) (q (q (w 0x7ec2b583430096 0x1fac20d8621180a 0xdbc20e86b7083e 0x26212bc477011e) (w 0x147c39f40998aca 0x11ac21f8040871f 0x114423644a788be 0x12b61a9879488db)) (q (w 0x1e5a25ccb2f0f29 0x1d521f9c78b07e6 0x6dc3b344d98032 0xc34175879109d7) (w 0x13be172830c89db 0xc6425789c90619 0xc3417284ed061a 0xdce1b9879889db))))) (q (q (q (q (w 0x13d638385c10e01 0x13fe12e82531109 0xa7c14e816702da 0x1e4427684ea8a03) (w 0x1ef4110864889d7 0x92e12580790f96 0x1d82276c33d095d 0xc3400c875f0b8a)) (q (w 0x4bc1d8822a8a07 0x221405b8103014a 0x6c42dc82b302b6 0xf4c0b681670bfa) (w 0x31c09f85fb0be6 0xbc46b40a580f2 0x14043ca860f07da 0x17b42eb80a5052e))) (q (q (w 0x1e409f83d30bfa 0x1bcc5628dd5018e 0x55c2e0870d0e4e 0x36541df8155029e) (w 0xc3400c84ed190e 0x13ac3c881b9036e 0x5bc4e8876c805f 0x4fc2fe85d7053e)) (q (w 0xe1c03c82bf0072 0xac38686f31132 0x7b4186815502ae 0xbc2758791036e) (w 0x323c2df87bc814b 0xbac01582df00c6 0xbc00c829f02de 0x17f42eb830d014a)))) (q (q (q (w 0x2de2758079027e 0x11f464780b90541 0x64172816300c6 0x1e409f85fd0bae) (w 0xc3401780a505ce 0x1eec23b8cea8173 0x40e1868019191e 0x1e54081806305bd)) (q (w 0x17f434685290172 0x29415f8079027e 0x175434b830d005e 0xaf43c881b10566) (w 0xc3405282eb016e 0x2de01784eb0056 0x2e6017802b09d5 0x40e39085bf0e3d))) (q (q (w 0x1c420b3c30d02aa 0xbac0b3416d82aa 0x29427580b70172 0xac1c240b7861a) (w 0x29405b833d02ae 0x29601784eb061a 0x1d842df82eb0ec5 0x1d4418680190056)) (q (w 0x5b205bc30d0032 0x2dc05280b9818e 0x1e440db84eb005e 0x18746c1402f861a) (w 0x16fc3b040a58fee 0x4f41ba40b78ec6 0x6ac00e833682db 0x6ae03c84f4803b)))))) (q (q (q (q (q (w 0x10e64183610085 0xdd416988270ce1 0x55c02183bf06c6 0x9ec17f824f005e) (w 0xbac55980b50516 0x58c18c830d0032 0xa2c18684af05fa 0xe240b683be8457)) (q (w 0x2d40b182430086 0xbac17f8ab304f6 0x83c145802f0032 0x5b611581e5061a) (w 0x6403c8c850cf1 0x10142008413061a 0x90c27a814b061a 0xc5c0f2816d02c6))) (q (q (w 0xbc186822b041e 0x366413d416d8516 0x64015803d0a86 0xdcc0b6828b061a) (w 0xc3400c80b68457 0xa5e4e1830c816f 0x105a159c43f19c9 0x15040aa80ff0992)) (q (w 0x16bc2be846b08de 0x15423e85590b62 0xa5c0b18c810072 0x9ec55980b5015a) (w 0xbf40b6801905d6 0x156145830d0456 0xe140b780790785 0xa140158167016e)))) (q (q (q (w 0x16fc3dd40ff805e 0xb7c031816d8f7a 0xac6cb4063861a 0xc3417382e500c6) (w 0x120407b878e80c7 0xc3400c803d0a86 0x1552115c1ed01fe 0x9ee03c8107018e)) (q (w 0xa140a781670e72 0x2dc017830d0b7e 0x18c1158387070a 0x9ec39d428b81fe) (w 0x2dc186814f02ce 0xe141458387050a 0xbc07f80630456 0x3fc251830c81ff))) (q (q (w 0xbdc09e873081ff 0x8fc12281630eda 0x3dc01780ff041e 0x6401e85430902) (w 0xc320b3c1ed061a 0x2b6c0b1422b89b2 0x29601e80a50952 0x29437e806302cd)) (q (w 0x120407b822b0f22 0x7b400c803d0a86 0x924107823f048a 0x18e017830d01fe) (w 0xdca052c5610f29 0x63463a406380c6 0x31c33c83c9041e 0x643aa8bb116d2))))) (q (q (q (q (w 0x1134186830b0e22 0x16b42ad40f78072 0x3fe43a85411736 0x83c124813d0ded) (w 0x1d9c069879501fe 0xd3c3c582eb0196 0x1c4407b83ed028a 0xc2c3aa878d0e56)) (q (w 0xbc1868019105a 0x113421a803900aa 0x34e0318451087e 0x31c1e489d118e9) (w 0x5540ab871116d2 0xbc00c875507aa 0x18c0698039061a 0x34e189812a80c7))) (q (q (w 0x12ba07bcaa70619 0x124464140ff80c6 0x7467d413d90a6 0x7ec0fb8165041e) (w 0xb4c12d8bf2803b 0x1e54186801905ae 0x7430d88250ece 0x25e409e8401081e)) (q (w 0xbfc1758055005e 0xbf40b1830d01fe 0x7618680ff05f2 0x7dc07c822101b9) (w 0x74293402f83f6 0x46a00ec06303da 0xbf400e89e500c6 0x7618680ff05f2)))) (q (q (q (w 0x16da02ac10f05f5 0x2da200ec063003a 0x376186801d0486 0xc3406e80e90631) (w 0x197c18640dd803a 0x37603184af01ba 0x6ac0ab823d0631 0xbf418640e9861a)) (q (w 0x18c00e80dd01d2 0xdfa00ec0390b7a 0x12ba06ec8530aee 0x1dda00ec063003a) (w 0x12ba031c7710b82 0x14dc0e940e9882a 0xc641728adb0976 0x146c0f68cef02c6))) (q (q (w 0x150c1868821003a 0x740748993007a 0x3a64bb801c807b 0x3fe27a80c70495) (w 0x4f623485b10b39 0x32143c7816f0759 0xac074830d0032 0x231401e830d02ae)) (q (w 0x1c4407480ff027a 0xf418681570056 0x3fe12a82d481d3 0xac00080e90455) (w 0xe41b9403d807a 0xe120a2c03d01d3 0x52c0b3c2490822 0x40c1868319041e))))))) (q (q (q (q (q (q (w 0x59a0c6c03d016e 0x2dc0a5830d041e 0x5b4193835282cf 0xb42458189002e) (w 0x3c43ca84790016 0x13bc1c381b504b6 0x1754343853f0952 0x17f42eb868d0542)) (q (w 0x4fc10c82130792 0x104403c80c702ce 0x146c0c68157070a 0x640a580b70206) (w 0x7426a81ed061a 0x1c6a005c281007a 0xbe418640178b8a 0xe2c1e0400b8016))) (q (q (w 0x740a28976805b 0x40e5278794816f 0x59e0a289930039 0x140c0b789770c0d) (w 0x59c00e81450016 0x290c0b1400b807a 0xc3400580f70296 0x264a005c03d003a)) (q (w 0xf400e814b028a 0x5e00b871e828b 0xf4c23c85310915 0x3c42e7807d0c12) (w 0x7426a81b5035e 0xc32078c25b02de 0x3c43e4414b85fe 0x209434682bf05ae)))) (q (q (q (w 0x14142fd85fd0b26 0x140c0b7885104a2 0x15405b86070326 0xe2418682eb077e) (w 0x51401e800b0296 0x15601e8503018e 0x8842fe86310f91 0x1e420880c7027e)) (q (w 0x5bc02a815706ea 0xf418685030c0e 0x5146d68017016e 0x74186803d0016) (w 0x5e01c89768017 0xc2c186403d803a 0x2de1228a0880ab 0x15201ec03d06e5))) (q (q (w 0x55440e84d1149a 0x16dc05b803d003a 0x76074830d0016 0x104c66284051a69) (w 0x2c0aa801d0726 0x115439f400b861a 0x2f942d0401d8016 0x1cfc11980f6807b)) (q (w 0x34a02ac30d0016 0xbfc00c8c8516d6 0x3dc01c81a505d6 0x4f44628795061a) (w 0x15618680550632 0x10c06e80b51565 0xbf400c80f700aa 0x7418682eb05f2))))) (q (q (q (q (w 0x7460085b6803b 0x1d54005873f0072 0xbac3b3830d0032 0x300c3ca401d861a) (w 0x15600e83728087 0x2c32069c55b0f29 0x1cfc11d851f0032 0x154342830d0016)) (q (w 0xc34005873f0476 0x12ba06ec01d095e 0x8e418640e9803a 0x372078c00b0e7e) (w 0x2a1469a40f783c2 0x3dc07480550b3a 0xf8c48f806281d3 0xc640a7816100c7))) (q (q (w 0xc343c580dd035a 0x154074841310ca 0xb9403140f7803a 0x1e2c06e81ad05ee) (w 0x3a42098865061a 0x8bc0b1801d00aa 0xac078401d8466 0x100407b402b80aa)) (q (w 0xae07480550056 0x15407484010039 0x2c39f802b0476 0x2ae43ca400b861a) (w 0xae00583d0803b 0x2643c1405581aa 0x1e0a031c7890f02 0xb8206ec00b07fe)))) (q (q (q (w 0x178c03440e98a76 0x774022808d017a 0x4bc2d58af1071a 0x10dc50d83ff0262) (w 0x4a436985f10c8a 0x279c58b841d10ae 0x108406783310bb6 0xa32022c00b0212)) (q (w 0x17c442b813106e2 0x424094841d008a 0x1e34395800b086e 0x1de422f878b0f32) (w 0x63a022c45d0072 0x22843f9899d0a6e 0x241908323039e 0x39c147826f0dae))) (q (q (w 0x12640bc847b0b76 0x10c2034c45f093e 0x23623d85bb1b02 0x363c46084bf02c5) (w 0xb9c02240bd88f6 0x1ad446f40e785e2 0x42c33b86cd068a 0x324164813b0f2a)) (q (w 0x30743df40f18016 0x28ac2c0891a81ef 0x4be42a87948217 0x1e5209dc47b0985) (w 0x9b43ca413d8746 0x52e1378794828b 0x1e520b0c5590f29 0x11ec3ca41678aba)))))) (q (q (q (q (q (w 0x6262a1858682db 0x12020c6c8090f29 0x150c1d7418f8a86 0x6ae2bb8794834b) (w 0x16420d7c00b0b1d 0xe743ca41d38016 0x84e1cf879483ef 0x1e5210cc3a90f29)) (q (w 0x2c2d34221874e 0x8ce00585a88457 0x1e5211cc2730f29 0x2c188423b8af2) (w 0x8fe2a1847e847b 0xf7a121c9910f29 0x26343ca42458016 0x17602e87948493))) (q (q (w 0x1a3a125ca2b0f29 0x150c51442518a86 0x9be4f9879484db 0x4a2139c6c70f29) (w 0x2c1fb41298016 0xa16005841a84f7 0x1072086c00b0219 0x2c198428b8016)) (q (w 0xaf6005841e852f 0x1e5216fc9010f29 0x2c21042e1939e 0xbe6517879485ef) (w 0x1e5217dc54314dd 0x2a343ca42ff8dae 0xc362a18a248617 0x1e52188cae10f29)))) (q (q (q (w 0x2c57c431395fe 0xcc65998794862f 0x1e5219ecb310f29 0x23343ca435387b2) (w 0xd8e587879486c3 0x2d421b8c54313fd 0x2c24743738a86 0xdfe005849286eb)) (q (w 0x1e521c2c8530f29 0x25fc3ca4387970e 0xe3662187948713 0x1e521c9cc410f29) (w 0x29c43ca439d9896 0xe8e6178794873f 0x13921d3cb290f29 0x324c3ca43a98016))) (q (q (w 0xebe0058512875b 0x1e521dfc00b07fd 0x33443ca43c38c1e 0xf562a18ba487a3) (w 0x15aa1eccae90f29 0x2c2b743df8016 0xfde005859e87c7 0x17621ffc00b0bbd)) (q (w 0x150c10d44058016 0x103e2a1855e8437 0x1e52059c0b30f29 0x2c1ee40418082) (w 0x10462a18a5287bb 0x9fa055c0ab0f29 0x34ac3ca427f8016 0x4162a18104882b))))) (q (q (q (q (w 0x26ea20dc5430e5d 0x23c43ca441d8016 0x10862a18a6c883f 0x138a1a8c54306a1) (w 0x2b943ca44318016 0x8e0118794886f 0x19021c0c00b0701 0x2c047444d8016)) (q (w 0x16602c8794811f 0x81a00fc01f0f29 0x150c04b42078016 0xfe2a1803e812f) (w 0x75222ac54314a9 0x2c01b41d58a86 0x7ae0f58794806f 0x4da0e1c1c30f29))) (q (q (w 0x130c3ca41378016 0x11be0058a2688d3 0x1e521b6c00b06d9 0x2c6de427784ee) (w 0x11ee00584de88f3 0x1e52036c00b00d9 0x2c1de447f899a 0x9ae1358794877b)) (q (w 0x1e52221c00b0885 0xf943ca43b7876e 0xd661ac879487cb 0x1e521c1c3830f29) (w 0xa443ca448191fe 0x123e0058d448523 0x9f21f7c00b07dd 0xff43ca427d8a86)))) (q (q (q (w 0x2be057879487fb 0x1e5212bc00b04ad 0x2c5a94491894e 0x3a607487948017) (w 0x1e52034c0690f29 0x2f43ca408d811a 0x42e0858794817b 0x1bd209dc13b0f29)) (q (w 0xd1c68e44939a92 0x69646181a4868f 0x6a24cc56503a5 0x11dc65e449f8572) (w 0x151411544a3857a 0x12be2558c04894f 0x1dbc3b68d830ea1 0x1e046c187528977))) (q (q (w 0x19cc08644bf8efe 0xc2a264cac30987 0x93c0b344cd8826 0x134601c888a82cf) (w 0x1bc226cc4490c29 0x1fac15e44df877a 0x139615d877889c7 0x16ec3cb896304f6)) (q (w 0x2e042b182fd1842 0x1aa2275c43f03ca 0x2edc50a44ed8a3a 0x13ac0f5844503ca) (w 0xe2c58c44458a1e 0x96c1ff854d0202 0x16ec28f873f0976 0xa5425484c50d52)))))))) (q (q (q (q (q (q (q (w 0x43435c868d0ac6 0x14ec0f0823f114e 0x111421f82f31702 0x12ee28781e50a82) (w 0x13163b283f50035 0x22643c0806b0f69 0x131412d82d3075e 0x1cfc14286370bba)) (q (w 0xa5411f8b1f0c4a 0x111425d82f305fa 0xc143bf406b89da 0xdac1d9430582e6) (w 0x18142ea86bf0d2e 0x13121b5c2b1056e 0xfc41ff444585e6 0x229c5af836a87e3))) (q (q (w 0xb4c15d810f035a 0x168c294823d115a 0x193412d823f03b2 0x1ae434682850bba) (w 0xc0c33583f1021a 0x43c1ff425b80d6 0x1ac17e825b0efa 0x11dc399410f8cd6)) (q (w 0x6c45382bb06d6 0xfc4087872903c2 0x19ac086868d0d72 0x7642d18529047e) (w 0x43e03582fd0606 0x43a0f0c4a50ef9 0xaec00d410f89da 0x18a4446801a84b7)))) (q (q (q (w 0x1cfc2dd851b0886 0xb4e17e8b1f1842 0x7aa1f8c20f077d 0x31dc16941918322) (w 0x43c0c8830300d6 0x96403b866483d7 0xa341f181b500ce 0xc143fb813105aa)) (q (w 0x1e1c0f0877f0dea 0x177442b877d0e52 0xa2c1df86210bee 0x644181806b050a) (w 0x9041078435021e 0xbf40f582310e7e 0x19c049882c80cf 0x2ef41a7854080cf))) (q (q (w 0x57403381e508d6 0x43c0c8850f0072 0xa540878191088a 0x2b41d6406785fa) (w 0x1ae19884b90166 0x59a03bc0c105ed 0x73c0c740938ac6 0x8f2059c00916fa)) (q (w 0x5fc14b410f8576 0x59e03187868263 0x3ae2bf80eb14f1 0x1cfa0bfc4f30945) (w 0xfb40d7405b80b6 0x6d603c802a8323 0x2520e7c51b03bd 0x10446241df989a))))) (q (q (q (q (w 0x7ae11b820a83c3 0xa3c1e280e704f1 0xd9405e89508463 0xbfc19083230622) (w 0x16f422f83d10462 0x9cc0d1816d0a42 0x142568185030e 0x8c41e841858006)) (q (w 0xc94544837908d6 0x130423f823b0b2e 0x5b4290818506a6 0x61c00282730346) (w 0x2fbc59c4185895a 0x61e0c2852102da 0x1054034423188be 0x1a60b683a707a2))) (q (q (w 0x4ec1708bcf0119 0x2c240b181fd0296 0x8c03480070386 0x2ce411881870072) (w 0x9cc0d1816d0a42 0x35f2011c185095a 0x2bc4a88b0909c2 0x109c5b1406988be)) (q (w 0x9ac25e816300be 0x117c01c8069000e 0x9cc0d1816d0a42 0x25dc25680230306) (w 0x99c284824a8047 0x292c097817d078a 0x5b42908b67064a 0xe42d6846a80d3)))) (q (q (q (w 0x25e407484d8811b 0x1a41d3808d0496 0xbfc00383d10756 0xc941a5832f06ca) (w 0x2d9c1db83d9025e 0x1a6011816d0a42 0xedc13783c316c5 0x5b4034852116ce)) (q (w 0x5742698388811b 0xc19b40e98a32 0x2d9c1ec81f706ca 0x1a419080230a42) (w 0x281c19b413b82da 0xedc09784270dce 0xc84011852116ce 0x42c0b6806905be))) (q (q (w 0xe9a085c08d0276 0x305426982a309b2 0x3a40ae845f07ce 0xedc097810b0a32) (w 0xb84190852116ce 0x4ec046816d00d2 0x2340038364811b 0x5b42908b6707b2)) (q (w 0xedc03482df063a 0x1e0b6852116ce 0xe22034c3db1791 0x58412588c50b2e) (w 0x5c011816d00d2 0xa40138bca80d3 0xcdc07380a5000a 0x231423581631792)))))) (q (q (q (q (q (w 0x8c0b6846912f2 0x884004402780d2 0x9c1258bc90666 0x14844ce8103063e) (w 0x17c00b802302da 0x267202fc00705f2 0x5b4290805f0646 0x2f4105895080bf)) (q (w 0xc5ac80290a6e 0x11ac22f83370712 0xd8419080230a42 0x17c27080170646) (w 0x5b418982df000e 0x92c5038bc88053 0xc941be8069004e 0xa402f80170046))) (q (q (w 0xf440578956804f 0x67c0fe83c50c2a 0xcbc1b0853f05fe 0x148418f8a4b0696) (w 0x138400b802302da 0xa4003805f03c6 0x5e40f54007804e 0xe7408e40178a4a)) (q (w 0x1c44487878a8047 0xe6c092842c804f 0x22ac57e81628053 0x17e29181cd0412) (w 0xa8464e804708b5 0x180c31b86531552 0xf6038803c80d3 0x2362dd8bbf0001)))) (q (q (q (w 0x119c000882102b1 0x23410781a70b42 0x1f40f98068811b 0x35401582850862) (w 0x4fc57a812a817b 0x12241a081ae81d3 0x28e412841038962 0x1c4080805e8217)) (q (w 0x19b2092caa90ca6 0xfdc2ed812f83e2 0x1cd43b8829701ba 0x4ee22e834681bb) (w 0x20c44448d1307bd 0x1dc154414b857a 0x56606c83e680ef 0x912011c023083d))) (q (q (w 0x1202049c27b0126 0x642f4415d88c2 0x5e601c885c82db 0xa20bec5230815) (w 0xb3c13f402988c2 0x61e1de86ec830b 0x1f0a0cfc10707ed 0x97415041a789ae)) (q (w 0x78e1c087c48387 0x1aa0f5c13d0859 0x25d4581406b84ee 0x8262718c0483fb) (w 0x91414b85470781 0x8c615f80cb06da 0x1de401c845d08b1 0x204c3cc42418032))))) (q (q (q (q (w 0x82c0d6820f0ef2 0x90439f8181041a 0x16ec00c878d0232 0x1d9c607803908ba) (w 0x1e5c29d81de841b 0x1e64000871101e2 0x11d41068039196e 0x11743c6845f0f16)) (q (w 0x4040d480968483 0x2bc08686b905ee 0x1e5a0d4c1ed08fa 0x1e2c3c6871101e2) (w 0x77c00c87790f32 0x6a411f8b09038e 0x3c600180c101b6 0xe7a0d4cb690055))) (q (q (w 0x117401c802501e2 0x96120820d08be 0x3c60128ca50419 0x2da2012c0250559) (w 0xa1431081f903d2 0x7a455a88bc8497 0x68401081e50496 0x16ec00c802502ca)) (q (w 0x86078824103da 0x8439f81c10001 0x187c0b14025841a 0x6042dd820b046e) (w 0x1cfc0128001181e 0x2dbc06e40218042 0xea414c82f6804b 0x3c6024833a81bb)))) (q (q (q (w 0x1de20d0c2570945 0x1de20e0c30f047a 0x7960948645021e 0x15d2105c7970eaa) (w 0x50c39a420d862e 0x117c51a41438e76 0x816102873e846f 0xfec1f283210155)) (q (w 0x92e08982f68483 0x3e007801106e9 0x13e026804f011d 0x167212bc1990cf5) (w 0x117c3c542598526 0x9be22f83f284d7 0xa5c2ed8de3121d 0x117c3c5827388ba))) (q (q (w 0x9ee22e827e84f3 0x412c8bd102c5 0xfb4137808d0b76 0x11943bc426f8e22) (w 0x1d5213fc0190f2e 0x9fc3c587970462 0x24a118c45f04de 0xb615f8297005a)) (q (w 0x202fc05f0e7d 0x1de42dd8129049a 0x9ac3cb87550032 0x8c401687968127) (w 0x9bc13580930196 0x13243c6402d8e22 0x1174137826b0192 0xc2c0fe82488127))))))) (q (q (q (q (q (q (w 0x326046845f02c6 0x9ac02282ed04e5 0x58c07382788197 0x32e016808d0196) (w 0x58c3c689e71ba5 0x19cc267838b00b2 0x234142810d0c06 0x117c3c5802d0126)) (q (w 0x32c00c845d04de 0x58c2dd8ab6805b 0xb6016871080b3 0x32dc59b80d70165) (w 0x16ec09f807110d6 0x24e0c1802d08be 0xac03882590115 0x414115408b8b76))) (q (q (w 0x2aa401e808a8167 0xa5c2ed85bb01aa 0xa5c2ed8092807b 0x1bda045cb370182) (w 0x22c39f8779077a 0xe5417687668127 0x1de4058878d0f32 0x24c331808502c6)) (q (w 0x22c39f8039005a 0x117c22e82970cfa 0x227c57340858002 0x16ec5c9817d1876) (w 0x378c103408b88ba 0x22c065c7670127 0x21411f845d1752 0x58c1238034810b)))) (q (q (q (w 0x1bdc3b3866305da 0x1e641de8149072a 0x1cfc3bc80b10f1a 0xe401685bb010a) (w 0x117c22e82970cfa 0x251c0d740358002 0x4143cb8af70292 0xe422e802d0162)) (q (w 0xa5c362867d08be 0x3ac4c084a90252 0xe422f85bb14ce 0x412042c035031e) (w 0x11dc2a48563198a 0x1e2c3c687910722 0x117401c802d08be 0x2143c7828b0d6e))) (q (q (w 0x284201ac001006a 0x132409880110682 0x194c1c881170226 0x1d543c680d51552) (w 0x1e2c14b85db0906 0x4622e845f006a 0x11cc2e5843508f5 0x132409883ed0652)) (q (w 0x5241c881170226 0x1e343cc80d50ca6 0x1de43c787550162 0x1b4c3228039005a) (w 0xa5c33e85db0252 0x117c01a878b08ba 0x2dc02c40118022 0xb940008035805a))))) (q (q (q (q (w 0x176c47e8dcc80b3 0x4400c878b052e 0x42042c45d08be 0x2141728001006a) (w 0x57c0f340118022 0x2161878c9c806b 0x1563c580550ea9 0xb1411e82290925)) (q (w 0x2de41c8aa88117 0x24e3b3845d0125 0x117c3c580d504f5 0x3172049c0930eaa) (w 0x206bc0110472 0x22ac01a8163002e 0x1d5406a802b00e2 0x117c2dd80d70f16))) (q (q (w 0xe8a00bc0450126 0x4745bd81e70192 0x1c01c80210472 0xc3a010c01108ba) (w 0x1de405e80010402 0x1cfc010878b0eaa 0xb3c016845f002e 0x5e00880450126)) (q (w 0x8c23e81d11a0d 0xb422f80af0472 0x912010c45d0022 0x11f4021824f061e) (w 0x35414b85db024a 0x117c010878b0eaa 0x5c049804505da 0xf2011c0110072)))) (q (q (q (w 0x1e2c01680230826 0x24c02280210eaa 0x2f2011c01708be 0x1d541678779061e) (w 0x11400b80210f16 0x1cfc22f80930022 0x34bc00040118046 0x3542dd802b16d2)) (q (w 0x5c010878b0eaa 0x2340b180230e7e 0x112c04982ed08be 0x524008841308e6) (w 0x24c02c8045005a 0x2f82008c9d10003 0x460040178002 0x44bb40218e7e))) (q (q (w 0xb61aa86f28047 0xd639f83eb0f25 0x6f201cc00117dd 0x42de403d96e6) (w 0x5e00b873e808b 0x8f202cc4d70f31 0x4a4322810701ba 0x4401c8034811b)) (q (w 0xe601c873e806b 0x1de2049c25b0ea9 0x42354035806a 0x10f45fe80aa815f) (w 0x2741c040ab8876 0x41c4e383d70506 0x6c1df8d230332 0xa142ee82970bb6)))))) (q (q (q (q (q (w 0x41c223842e8193 0x1cfa06bc0010202 0xb1c21140dd99ae 0xd2457782330456) (w 0x1e2a073c565124a 0x5a40a540eb9852 0xebc08a811104aa 0x1f0c39f88990886)) (q (w 0x44e1d887e88223 0x40cf8c990e71 0x229c20d81ad11f2 0xacc3d84115847e) (w 0x9541c081010232 0xdfc2a5838b04be 0x137208ec10d0d72 0x33aa092c1b303ba))) (q (q (w 0x1a5c28f8b1f03ae 0xa1c09285d50222 0x6541df820f023a 0x1eec3e184770a52) (w 0x1f4408a810d0d1a 0xf8434d801b0eea 0xfac10a4115806a 0x35c3d841318002)) (q (w 0xe0416882cb06ae 0x83412f85470772 0xd54360871f0766 0x8a41438705044e) (w 0x1f440ca83bf023a 0xa5c33e81290c8a 0x11dc08686b90d1a 0x1a6c09887c30036)))) (q (q (q (w 0x1dd408a87c907c2 0xefa06bc0350f76 0xec2e841159a1e 0x1d406280c307de) (w 0xee0ad85cf045a 0x67c0f8804909cd 0x1c841ad873b038a 0xefc16182c9058e)) (q (w 0x1ddc14b85db0036 0x35c26a81150002 0x1c44268872a80eb 0x3161aa86ec8187) (w 0x1a9a061c2c90185 0x1ccc3988477036e 0x47600089da822b 0x19b2098c25f0701))) (q (q (w 0x147c395819f15d6 0x52e10782970bb6 0x84408a812f033d 0x176c294814b0e7e) (w 0xb1c16183bf052e 0x4b406141158036 0x1a6c3b3801b022a 0x1d406b803507c2)) (q (w 0x271c12f81e28187 0x1c841ad873b020e 0x6c16182c9058e 0x30c3bb82850bba) (w 0x1d600080d700ea 0xefc22b82290059 0xb603a87710036 0x30e0ea814908d9))))) (q (q (q (q (w 0x176c0cf80f10cd9 0x11444ed40f1852e 0x89437580f1014e 0xb0c38d8229043e) (w 0x29e00082c70592 0x31639a82290189 0x124006825f0079 0x19b44e381f103b6)) (q (w 0xa5c2ed819f07ae 0x312006c2850bba 0xefc053800d0186 0x1d406b84d50036) (w 0x5d201ec001005a 0x87c2f08973002a 0x1c5c23b84af024a 0x32053c7190e36))) (q (q (w 0x31408389c70262 0xb1c16182850bba 0x29c26883bf0036 0x43c16182c9058e) (w 0xb401e801b077e 0x4a4322807501ae 0xf8434d810d0d1a 0x51c0a1402d806a)) (q (w 0x8a400687210e0e 0x135400d83bf0592 0xb43e5877701ae 0x316201ec00100ea) (w 0xfac16182c7044a 0x5400d83bf021e 0x1f1423b84af12e6 0xb43de87cb007a)))) (q (q (q (w 0x4a408686450d1a 0xb603a80d7006a 0xe5416b81db0075 0x177414b85db0232) (w 0x24941a48199050a 0xf60948645062e 0x1c141de82230075 0xf43d88441023a)) (q (w 0x1ce41ad871f062e 0xd244928199001a 0x4a432285290eea 0x39c00082970bb6) (w 0xb409486450da6 0xea006c4d50a52 0xb3201dc1990582 0x1ce414a810701fe))) (q (q (w 0xec38f835b0192 0x1a6c092811103da 0x6642ed86450bba 0x11dc14283e10036) (w 0x1f0c1a482970252 0xb401a87bb0eea 0x36000800d0a52 0x150423584a90321)) (q (w 0x10d411584f10002 0x135c36286d3041e 0x342b281290692 0x223c448400d805a) (w 0xf9c193838b0fb2 0x19643c580df046e 0xb1c27c84fb02b6 0xfe457783f508ae))))))))) (q (q (q (q (q (q (q (q (w 0x1b1434686b903a6 0x43425583ed0c8a 0x1db43b8849b0252 0x3aa01dc0010aca) (w 0x13a40d7824f0cb2 0x1edc297852b02b6 0x12dc075403d83ba 0x1f8c27483b5049e)) (q (w 0x1d5401e84fd0a5e 0x66414285dd0d8a 0xddc00d82c30576 0x1b4c11581dd09ae) (w 0xd243cb85650252 0xdfc0818112807b 0xf427987b708ee 0x8ac1bb81dd0e22))) (q (q (w 0x1a340cc82c30592 0x6c26b86c50da6 0x1594094810d0692 0xd400687970076) (w 0x44c9400d805a 0x360068778805b 0xd63848355030d 0x4741ad83bd0dd5)) (q (w 0x10fc0108001006a 0xe2c09e878b068a 0x41c080800d0566 0x1e5c3cc82970cea) (w 0xefa01acde30ece 0xee0838709018a 0xec5fc81490e21 0x3409e878b068a)))) (q (q (q (w 0x19d408082b30716 0x378c3b38797052e 0x284a01ac799006a 0x1cc3c9403b86f6) (w 0xd41038766807b 0x4ca01ac7970126 0x2bec1df407386aa 0x4a43228aef1956)) (q (w 0x1cac1ad871080eb 0x1e5c16480938002 0x29e3b381070036 0x664161809d04c5) (w 0x6c17b83a907ee 0x29c14a87970692 0x3601a800d0ece 0x19143cb849d0ea9))) (q (q (w 0x1de401a800d0252 0x1a5c1af82ac801b 0x176c01589d30182 0xd6086868d052e) (w 0x29e00080b908e1 0x30e09e89ef0481 0xd72064c23b1329 0x10e2053c0a70806)) (q (w 0x35e06a80d1019a 0xac150807d09fd 0x121a073c10d0bae 0x11e023816f00fa) (w 0x1340ed85d106d1 0x34409c83dd07c6 0x11c09f40eb819a 0x11e30186370256))))) (q (q (q (q (w 0xd7405c84290f15 0x643aa800101aa 0x41c2f5872a81e3 0x1d9c078818505ee) (w 0x41d2815881e3 0x186000806081ff 0x1e3c3cb88b900c9 0x41e00083e880cb)) (q (w 0xf9a088c00108e1 0x448541138002 0x4660008960822b 0xbea08ec00104d9) (w 0x44b841258002 0x4b6000883e8257 0x2caa097c0011641 0x45ee41318002))) (q (q (w 0x51e0008b8e8287 0x33ca0a5c001132d 0x420741598002 0x5d600082aa82bf) (w 0x1082090c0010241 0x432d417d8002 0x3d600080f48307 0x7a0c2c00106b5)) (q (w 0x41fe401f8002 0x63e00081a4830f 0x442000c00103d5 0x148c39f41918826) (w 0x6960e6873e833f 0x1cfa0c0c1810e7d 0x80c39f41b38396 0x1fe03f873e836f)))) (q (q (q (w 0x1cfa0dec2350e7d 0x8bc39f41c583fe 0x2ee05d873e8397 0x1cfa0e6c3710e7d) (w 0x2ddc39f41d19726 0x7561c3873e83a7 0x1cfa0ebcb910e7d 0x1b3c39f41e39846)) (q (w 0x7ae573873e83cf 0x1cfa08fc11f0e7d 0x112439f41ed8706 0x7fe10d873e83fb) (w 0x32100c4db0e7d 0x3c43bc400d81e2 0xda106c3eb0407 0xc9c1c5848d11ca))) (q (q (w 0xa8406081070226 0x43434682850c6e 0x5360a68158820f 0x32620680c91add) (w 0x2ba0acc229077d 0x8443fb42158082 0x1b2c01f421b8362 0x10d4005421f8f0e)) (q (w 0x234049400b918a 0x1d541018767093e 0x24e0c185a0811b 0x110420241838802) (w 0x7fc0c180c1118a 0x24a0c1c00d011a 0x34046840103fe 0x63c0a185a08127)))))) (q (q (q (q (q (w 0x23404980e10802 0x36c2049c183001a 0xa14301814d0276 0x60e0ac86f681c3) (w 0x3863c5820301c2 0x81a049c00d0126 0x34046814d18ee 0x60c3bc40938126)) (q (w 0x1e4c07887670126 0x27bc0a182668127 0xf0a0a1c401027a 0x50c07041838826) (w 0x24e3c98093001a 0x23202ec05d086d 0x80a049c0930196 0x3c40a688bd077e))) (q (q (w 0x92065c00d0126 0x24c07880cb041a 0x963c9820d0072 0xab2049c1530321) (w 0x92065c0db0302 0x4ec22c40db8042 0x5e41df821d0dee 0x3406d84130406)) (q (w 0x2c3cc40e1804a 0x1b4c200802502da 0x2e006808d0252 0x36c41de814d0ded) (w 0x3c419f85db0406 0x36c005878b001a 0x36167800b81c2 0x4b2012c2eb0015)))) (q (q (q (w 0x2c20880b50b66 0x2d617a800a811b 0x126206dc0250415 0x1f0c3e280f7111a) (w 0x38609486c50eba 0xaf434f847702f5 0x3de3c880f18f1e 0xba40054153835a)) (q (w 0x26c02781ba82db 0x81403881410056 0x59400a820f03b6 0x12ac257897308f2) (w 0x180c09486ab08ee 0x3415e87eb050a 0x1e5c3c980f10f1e 0x5c06d81530f22))) (q (q (w 0x18c0878762802b 0x9f40a340638132 0x2c57e82e3039a 0x5160a2800a81b7) (w 0x2a0bcc2e50015 0xbb4005417b85de 0x63e0e3800a8303 0x2a0c8c1a50015)) (q (w 0x49c005418d831a 0x48e091800a824f 0x2a0d2c2dd0015 0x340df41bb85c6) (w 0x71e0068260837f 0x2a0edc2390015 0x6cc00540a98152 0x7fe173800a8367))))) (q (q (q (q (w 0x2a101c2710015 0xbcc005420785b6 0x836178800a8417 0x2a096c12d0015) (w 0xd8c005401d803a 0x7360e6800a8447 0x2a0e8c1d10015 0x52c00542279876)) (q (w 0x8b658a800a8297 0x2a117c39d0015 0x349c00541218242 0x8ce20f800a8463) (w 0x2a0f5c1eb0015 0x3d4005411f823e 0x16e02d800a81eb 0x2a02bc0570015))) (q (q (w 0x254005401f803e 0x8d622a800a812b 0x2a11bc8c10015 0x7b4005423984ee) (w 0x7f60fe800a83db 0x2a11dcafd0015 0x10ac00542419096 0x77e0ef800a8493)) (q (w 0x1a2005c05f0015 0x3405e405f801a 0x2f600680ea80d3 0x1bc2006c00d008d) (w 0x11e3a9875f02b2 0x27404f83010a9d 0x86405240eb819a 0x6a0acc241031a)))) (q (q (q (w 0x2210cc783092a 0x1ae09e806b030e 0x5d206ec07101b9 0x4f4035858b05be) (w 0xa82035c33d0726 0x180c06a8aa901ba 0x4dc3c540dd8c6e 0x252126c10102eb)) (q (w 0xa4c5d5425582ee 0x77c120816304d2 0x2520efc2550152 0x1c4c3dd409587aa) (w 0x159434587bc84b3 0x43c3af425984b2 0x5fc3b1406380c6 0x7f4078425b8eb6))) (q (q (w 0x8fc0fe8791047e 0x81c02140f1835a 0x81c07981d48087 0x74212fc04503ab) (w 0x11a130c19f113e 0x742131c02b01aa 0xe120e8c261039a 0x1a4c0cb4261834a)) (q (w 0x7420cbccdd01ae 0x2efc11641d1847e 0x1a5a133c38f062a 0x93c04b4269988a) (w 0x6041068162812f 0x9041d281468303 0x6f4144420d8322 0x20c159843b167a))))))) (q (q (q (q (q (q (w 0x47c1d2805702c6 0x67c0058b6700b6 0x83406d82350476 0x4ac128400b839a) (w 0x3da02bc43f06a2 0x133c1f680570042 0xa5c1c583a10cea 0x6b40c88241028e)) (q (w 0x8fc005878b039a 0x2c00b80da8017 0x10fc0858c268017 0x18e031816680af) (w 0xe6c02b81e301ed 0x6b40c8814702fa 0x7340058005046a 0x10ec1098ce48017))) (q (q (w 0x11f40a581ec8217 0xacc5fe81190486 0x466085813d0002 0x284a08fc1b302b1) (w 0x118c0908643071e 0x133a090c43f0566 0xa1433a80dd17aa 0x4ae504878b052e)) (q (w 0x8ec08c81599a6e 0x47c0dd838b049e 0x6f6005801708fa 0x5240998c850489) (w 0x6f40f3875517f2 0x24090824f0232 0x11f408f81bb003a 0x98a099c00b002e)))) (q (q (q (w 0x1c40db807f0256 0xe2c022838f0266 0x2412781190f16 0x11f408f81bb003a) (w 0x3cc0b0800b002e 0x740dd80090242 0x5c23e810b023e 0x19d4267401d8016)) (q (w 0x10fc057829707da 0x25f2090c1470716 0xa1431b875509ca 0x97a095c7970f16) (w 0x4643c5810b0242 0x2c00b801d0006 0x16d401d8c268217 0x56201dc43f0042))) (q (q (w 0x4ac0dd824f0476 0xe2c08581bb049e 0x5c00e8003028e 0x8f2001c00b0232) (w 0x943bc808b00e6 0x1e4c005c1290c8a 0x862039c021003b 0x1134229400b8016)) (q (w 0x22e14b85db027e 0x1ea43d9817f0f55 0x145c0d183988217 0x1eb2090c38f0a7e) (w 0x7440a9410b8216 0x4fc04584328267 0x1c4045c2970bb6 0xc540aa814f0242))))) (q (q (q (q (w 0x191409981c10bca 0x74405480730252 0x2e415040738006 0x5940dd824f0eaa) (w 0xa1431b82050632 0x24411d81628243 0x22a048c1210396 0x5b4041816317fe)) (q (w 0x1c40ff81cd0476 0x1411a40838122 0xc03980838106 0x382045c00b00e7) (w 0x1914039808b00c6 0x1e5c00181d10252 0x9402140638042 0x64423e806302f2))) (q (q (w 0xf44127812a8087 0x2e021800a80e7 0x752042c6370109 0x5941cc408b85c2) (w 0x1d54554808500e2 0x90411c878b0116 0x34a042c1b3031a 0x246103808b81e6)) (q (w 0x176c042818703ee 0x10c0058285052e 0x386031819108fa 0x140c8847d00e5) (w 0x11f4031808501c2 0xa5c2ed82850086 0xe0c880030016 0x1e1c3bf80890f11)))) (q (q (q (w 0x4a43558793077e 0x1914001820f00da 0x644021800b0252 0xafc12240038042) (w 0x28243888755014e 0x1e2c0f281bb049e 0x93c3aa828501ba 0x34dc0f2400b8376)) (q (w 0x1e5c11d87550016 0x96c3af40038006 0x8400a400b8eba 0x48c48684b8802b) (w 0x5c23e824d024e 0x72021c003002a 0x3ec19c401d83c6 0x5146718d6d017e))) (q (q (w 0x100c57182910116 0x30400e875506ba 0x104001810105ee 0x5c23e82390086) (w 0xc0808175002a 0x5e410081628007 0x99c07b40158152 0x5c00181ad004a)) (q (w 0x1cca00ec01701b6 0x42439d873102fe 0x2c05c82f71a9a 0x940a782670216) (w 0x20c00181ad002a 0xb62005c017003a 0x8410380d30ac6 0x5602280bb002e)))))) (q (q (q (q (q (w 0x1c43aa8cd30409 0xd7414286370056 0x6ec1278d370eaa 0x5e40128863002a) (w 0x5d2005c0030016 0x2c00181010aae 0x55424b82f6802b 0x2e0058101002a)) (q (w 0x7f200ac4010719 0x760f5805b011a 0xfb420084cf0f15 0x6b421f80f68083) (w 0xe2c02080af01b6 0x73414b8675028e 0x84001823f003a 0x3043748112803b))) (q (q (w 0x4040ba82f70802 0xf3a00ec01d0006 0x1004311811d17ce 0xd544e586fa8087) (w 0x353438880c50452 0x5d405a849f077e 0x1d543bc80430f16 0x2c14b85db0006)) (q (w 0xd2c08e4043803a 0x10041e783210b42 0x93c1f880dc80b7 0x3dc0d682850376) (w 0x16c3c587790eaa 0x2c00b80030086 0x16c0ba4043803a 0x7400180430202)))) (q (q (q (w 0x98401d401d8042 0x11405d819f0356 0x58c03780308087 0x2a40d9811f038a) (w 0xcc0f440318176 0xc40f38309164a 0x2040c640318462 0xc6118803100fe)) (q (w 0x11a019c0a9078d 0x2c94127828501ba 0x237411880310066 0x2c0578441087a) (w 0x1e2c02182230042 0x7402280bb0286 0x130c02040318006 0xc446b81150716))) (q (q (w 0x540ba40318006 0x2bc21280a5031a 0x49c02280bb0202 0x56001801d0062) (w 0x40400a840102e9 0x1cca00ac0030062 0x4d46a6873b08de 0xb7c17f85630222)) (q (w 0x1e344e580af086a 0xa5c42085db0eaa 0x7843c5817507c2 0x67c05d80210016) (w 0x7400a83c3008a 0xae438c40318006 0x93c20c829d04ea 0x2940ba87550f1a))))) (q (q (q (q (w 0x1041c587930f32 0x158c3bc86750c6e 0xbfc6428297050a 0x1004204841300ba) (w 0x67c05d80150062 0x2c00e8021008a 0x30a438840038006 0x640b3801b0592)) (q (w 0x5611381ba8017 0x93c2a78259006d 0x15c0a381d70716 0x1ae401481b3041a) (w 0x760018119021a 0x5dc1a681811491 0x100c57182ad0672 0xb2438880cb01be))) (q (q (w 0x93c01d821f0036 0x1e5c11d81bb0312 0x6408c8029003a 0x74c20b401d8006) (w 0xc3418f8207023e 0x2bc51c83670776 0x11f4001843f184e 0xa60d98147003a)) (q (w 0xb3438380990dfd 0x2ba018c0ed0276 0x69a019c8dd082e 0x49421a8799117e) (w 0xa040188033063e 0x8a4152817702c6 0x6c1df8199044a 0x4a43698793052a)))) (q (q (q (w 0x3d412480a9003a 0x6cc0a382410742 0xa4001801902ce 0xa600b847d023e) (w 0xa4002817d045d 0x5c00e80030366 0xacc321803a803b 0x1c8404c87188053)) (q (w 0xb0c11282290062 0x6c1df82c70592 0x1e5c0dd802902ce 0x6414a801d0466) (w 0x760018793002e 0x5ec0b18177054d 0xa60548003040e 0xb84048403181e2))) (q (q (w 0x11f4001803103b6 0x392014c029002e 0x1c4102820f077e 0xab4060813f05ee) (w 0x5dc14286030032 0x168c10581bb044e 0xc60018029003a 0x1c4406580df02bd)) (q (w 0x2c101801b0592 0x6411987790f2e 0x2c04b81ba8017 0x8cc08686b90062) (w 0xc00b801d0052 0x5e0ef80028017 0x6ea00ac20b0029 0x5c1198015012a)))))))) (q (q (q (q (q (q (w 0x84001800b04aa 0x2c08080768017 0x69400540038006 0x49c00440038006) (w 0xe01c80028017 0xba00ac2bb016d 0x14c15e883116d2 0x6b4001818f02c6)) (q (w 0x5e00180450236 0x4b43cb843500b1 0x4c414b867d0162 0x6ec002827d015a) (w 0x5c012816d046a 0x1674265812e8037 0x7609683730b36 0x7414b867d0161))) (q (q (w 0x1413e80ad0262 0x5b411a81bb02c6 0x5c00d802503fe 0x5e07e8002800b) (w 0x50200dcc7503e9 0x1de200ec02b017a 0x1e4c00183eb000a 0xaf4418801a800b)) (q (w 0x94c158829a8037 0x8fc11b844e8043 0x15a401f4029800a 0x3ac068888504a6) (w 0x12cc1ba81a101ce 0x1d4c3c084bf02de 0xaf43f5877f0f0e 0x323a017c10d0d72)))) (q (q (q (w 0xc0948645021e 0x202c12e8caa8063 0xdd2019c7c315f6 0x1fdc01980398342) (w 0x8415e883107ba 0x2212019c10d0bae 0x7407580d1042e 0xa5c2ed802b07c6)) (q (w 0x4342eb80210d72 0xec0f883be8077 0x32ac0fd40338066 0x97457d80d1110a) (w 0x202c0b98193053e 0x1eec3da81630576 0x19c01880210066 0x175c15e88310b46))) (q (q (w 0xbc3aa8003021a 0x1401285a30052 0x73c0e440218006 0x33ac66e86928053) (w 0x6840c980e70372 0x5bc033889d02c6 0x1dfc3a9878111c2 0xaf43f585a30a52)) (q (w 0x5bc01c8790805f 0x11dc10d836a8063 0xec0f887910862 0x1634294816f0062) (w 0x1ae415e87eb1062 0xc62d1878f021a 0x23c0b8836f0b85 0xaf441881fb0946))))) (q (q (q (q (w 0xbc01887548067 0x94010858d0052 0x86002823f0006 0x72014c02d0009) (w 0xa6a00ec2970bb6 0x56a017c253056a 0x6c423b85d102d6 0x7407580d10372)) (q (w 0xaf43f5802b07ba 0x175c0b7802f0d72 0x77467b4031821a 0x5ac44284a307be) (w 0x1e44032847704ba 0x1fac017803100fa 0x43435c85d7057a 0x2f12017c00302de))) (q (q (w 0x3440cd81b90ba6 0xac1f183dd01d6 0x5bc245810d0d72 0x1e5a018c2bd0fd6) (w 0x220a017c78f005e 0x23c00784f70096 0x1942007c3dd0946 0xee26b822b06ee)) (q (w 0xec0b8801306e9 0x176c0158141009e 0x1fac08186d3052e 0xee09486c5057a) (w 0x84014802f0ea9 0x33ac27884a68053 0x58c12b84c71256 0x32ac0dd8695035a)))) (q (q (q (w 0x327415080a1049e 0x21243c580d50ca6 0x176c0b7858d0a52 0x20c409486d3052e) (w 0x4342eb82bd0fd6 0x1e2c1fd8106807f 0x175c0b782a101aa 0x3272020c003021a)) (q (w 0x33ac1a1832b033a 0x10e0b7889d0916 0x172c3bc8af3077d 0x1ec03e851b007e) (w 0x97426a801d0f32 0x1e3c001804104a6 0xa40e782370042 0xc201fc23f000a))) (q (q (w 0x3a00ec01d08ee 0x2841418195110a 0x65c17b829f0542 0x11dc6c183750686) (w 0x1f403d87910f32 0x1634294816f003a 0x4342eb82bd0fd6 0x8401f878f0006)) (q (w 0xcd2002c0050052 0x4c1a1819b0ba6 0x3e1ba820903f2 0x5e4002c0050ea9) (w 0x1e4c00d87788043 0xc002823b035a 0xd0c06b401b8042 0xa60b783de8043)))))) (q (q (q (q (q (w 0x70a018c02d0035 0xb143c0403f819a 0x1a5c021847702f2 0xfc03e85d30cc2) (w 0x1242c6816f0a52 0x1914002802907c6 0x175c15e87eb0252 0xbc001878f021a)) (q (w 0x1de2014c01b0062 0x7403e807b1a52 0x175c2948281007e 0xa40bc816f021a) (w 0x6c002802f0b1a 0x5ec001878f0062 0x361a002c755000a 0x31c37b871102a2))) (q (q (w 0x176c33882f702f2 0xc0028101052e 0xf43bc401b8eaa 0xb409486450036) (w 0x841ba401b8006 0x1e3c0b787911b06 0x1ec17b82bd0fd6 0x6c14b85db0282)) (q (w 0x1d5400180050202 0x6e0c58002800b 0x6a00ec1f3053d 0x6e0028011004a) (w 0x8b2010c0230009 0xfac203877912f2 0x31c3c587930e22 0xa5c2ed802b1552)))) (q (q (q (w 0x361a012c0050006 0x1de4014c15702f2 0x945b4879307d6 0x4ec38240258006) (w 0x1e646dd80b2805f 0x6c01281290da6 0x1d5400280110042 0xc00c832c800b)) (q (w 0x1200dc793000a 0xec1bf402188ea 0xc6008801a804b 0x58c263824718fd) (w 0xef437b820b02f6 0xc00d800508ea 0xd0c25a832a8077 0x7cc1ba8c0519d6))) (q (q (w 0x283201ec47700fa 0x5940b482af0ada 0x30404d804f001e 0x85c01e802b0282) (w 0xa5c2ed84770422 0x1ae434682850c42 0x13c01a400f821a 0xa5c2ed858d0282)) (q (w 0x33ac1348026806b 0x2c403e81f30276 0x3c39583cb006a 0x1bdc1df814d042e) (w 0x11dc2ed867d0d1a 0x1e6414b810d077a 0xec3c787790f22 0xc2c6802d0062))))) (q (q (q (q (w 0x6c29480050032 0x9e0df81fa801f 0x1d405180a11121 0x43435c82f70056) (w 0x27404f8036806b 0xb6016801a806f 0x93c00980510a95 0x6b40f781bb06ea)) (q (w 0x13c10882170066 0x50420e81010136 0xa5c2ed82850056 0x4e23b810d0d72) (w 0xefc0f881f30071 0x1e3c3cb87910026 0xc00d8529005a 0x4e010800f0062))) (q (q (w 0xc6c1d884fd060d 0x189c0e38891072e 0x85c57d8af30c56 0x1934577841d0422) (w 0x5a43068026805b 0x188420e821115e6 0xf3424281ae804f 0x7ec0e388910a96)) (q (w 0x45c0268627005a 0x50420e802715e6 0x1b1431082970bb6 0x2bbc08686b90252) (w 0xd401b82850c9a 0x9c23b8024804f 0xdc03a40258aca 0x1e5c0828025006a)))) (q (q (q (w 0x8400985a30f1e 0xa54001800f0062 0x1600d8529000a 0x1c7a007c0cf0495) (w 0x1400f4013805e 0x3600682848037 0x6c250401f8f1e 0x9600281e08043)) (q (w 0x600280ab0001 0x7e0018005003d 0x31c015802916d1 0x1d5438880210006) (w 0xa010c0210032 0x329a006c005001a 0x101c09e815d0296 0x22013c0050042))) (q (q (w 0x35400f40098296 0x1bc2014c78b003f 0x354006402d891e 0x992017c7530efe) (w 0x8409d8003117a 0x6b404380c88063 0x5bc0188b690792 0x1400180d50f1e)) (q (w 0x1d54010813b0046 0xa2013c0270f16 0x1d540138023004a 0x4600880170047) (w 0x100c09e80ff0011 0x26010800506b2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127008291610778),(1,46),(2,115),(3,129208120197234),(4,15772377303),(5,120406926311558),(6,6912663574),(7,6107619347),(8,129208119984310),(9,1117013112164384784),(10,4464503914743111925774),(12,1581239),(13,183),(14,93693817303194937204064271),(15,15435751479),(16,152),(17,136904969814198),(18,16711893207),(20,15436791863),(21,180238),(22,15975700102133852848175),(23,1035933479626006592),(42,14362787854),(47,130870426222775820641026054),(48,1040450275608043655),(52,4206249497711245451311),(53,623996741834741925980799418482),(58,4612230989719581900815),(73,16711360657),(87,1802456),(97,1121523315506864242),(113,8486367044206531567638),(116,1824115085355114518),(119,1035947775559917768),(124,8486322008206566809616),(134,420),(137,118761685926038),(155,12214525978),(157,14698094737),(161,1121522765751050354),(173,222104838832168),(174,986407080079573106),(185,66524816007216),(193,139104932274290),(194,1286297),(212,9664061462),(218,3154296849),(266,119861264703602),(272,118211661160562),(278,1581224),(322,432),(391,136352328237113),(415,3506368),(426,16979796113),(489,216198623187353614),(496,3408064),(536,4362534960),(584,139102718189682),(585,9150449851753615007760),(614,136901345615986),(623,819734301381148719),(648,157233317068817),(669,136905372786861),(747,3449143),(749,3514655),(811,14429716633),(1067,3416411),(1118,1080969473349263407),(1154,819734300642893839),(1212,136904701575337),(1293,1558314196654506013),(1460,9664061455),(1487,1135028616763613340),(1535,106114214731921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573743 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x541e9821d0025 0x4ec5b480e302de 0xc01080ed01aa 0x1de4004878b0eaa) (w 0x852004c0230022 0x4601080050806 0x1400480070052 0x36408940078eaa)) (q (w 0x2600280210442 0x5ca003c01b000d 0xac3cb830f003a 0xc3bc810d0bae) (w 0x1a415d87ba8027 0x140c14015801a 0x3540da40178042 0x763c587530dea))) (q (q (w 0x4e3c580d50025 0x8400284030921 0x1e424980688047 0x8c3c580d50056) (w 0x841aa80050006 0x1de426f8779002e 0x5e01083550006 0x35403485110925)) (q (w 0xc19f85db000a 0xc3c5801d005a 0x6a40014023850a 0x1d5406a80210276) (w 0x9e00280c30f16 0x92014c0930041 0x3a40ad402b804e 0x4e415b82b10df6)))) (q (q (q (w 0x10c409b85db00f2 0x22f419f80550eaa 0x1e2c0b181d90a76 0x9c3bc80290056) (w 0xc20984cd12f2 0x2013c0050042 0x100c03080090016 0x4ec01040018042)) (q (w 0x9c00080098046 0x842018005042a 0x63aa80270026 0x5740c28b9f01dd) (w 0x7400680c1015e 0x400b87530efe 0x1401084130006 0x140a1400b8052))) (q (q (w 0x1e2c00f84de8027 0xa400180010026 0x17a005c0250016 0x241403e80f901aa) (w 0x2c3c5805500f2 0x40028029050a 0x1ac004400b8006 0x1c23e8017000a)) (q (w 0x1ca2003c0010016 0x44c1c58a1b030a 0x343c580c10806 0x1dfc3c4802f0efa) (w 0x42004c0210ea6 0x35400a400d800e 0x1d2002c0050006 0x1d843ac8763001e))))) (q (q (w 0x343c58055000a 0xf8442b80070012 0x5c00180010016 0x2ffc11640018036) (w 0x152002c0210002 0x1432b800316d2 0x4010801902aa 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h92 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2573743 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1162,(R u112 Z2255 112),Z3465⟩,⟨Z332,Z1288,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨Z618,(R u94 Z1545 94),Z2781,Z3914⟩,⟨Z960,(R u98 Z1950 98),Z3001,Z4074⟩⟩,⟨⟨(R u65 Z126 65),Z1192,(R Z2302 u61 61),Z3543⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R Z2642 u123 123),Z3809⟩,⟨Z653,(R u98 Z1736 98),(R u127 Z2843 127),Z3939⟩,⟨(R u82 Z999 82),Z2097,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4120⟩⟩,⟨⟨(R Z191 u66 66),Z1224,(R u112 Z2359 112),Z3596⟩,⟨Z512,Z1406,Z2681,Z3849⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u34 Z1801 34),(R (R Z2911 u104 104) u128 128),Z4023⟩,⟨Z1051,(R u98 Z2154 98),(R u63 Z3266 63),Z4159⟩⟩,⟨⟨Z244,(R Z1256 u17 17),(R u127 Z2420 127),Z3651⟩,⟨Z554,Z1490,Z2736,Z3882⟩,⟨(R u82 Z910 82),Z1888,(R (R Z2964 u123 123) u125 125),Z4048⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2209,Z3343,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1179 u95 95),(R u112 Z2261 112),Z3491⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1311 u30 30),(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨(R u15 Z622 15),(R u94 Z1552 94),Z2788,Z3918⟩,⟨(R Z964 u81 81),(R (R u40 (R Z2033 u39 39) 40) u48 48),(R Z3016 u114 114),Z4078⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R Z2323 u125 125),Z3560⟩,⟨(R u65 Z440 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2647,Z3823⟩,⟨(R Z665 u79 79),Z1766,Z2859,Z3946⟩,⟨(R u82 Z1012 82),Z2109,(R (R Z3200 u30 30) u61 61),Z4127⟩⟩,⟨⟨(R u1 Z206 1),Z1228,(R u112 Z2367 112),Z3616⟩,⟨(R u15 Z519 15),Z1413,Z2692,Z3861⟩,⟨(R u112 Z816 112),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z4030⟩,⟨Z1059,(R u98 Z2161 98),(R u63 Z3273 63),Z4163⟩⟩,⟨⟨(R Z270 u2 2),Z1264,(R u112 Z2474 112),Z3691⟩,⟨(R Z561 u79 79),(R u94 Z1529 94),(R Z2748 u125 125),Z3886⟩,⟨Z924,Z1905,Z2969,Z4054⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2221 u123 123),Z3405,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1184,(R u112 Z2267 112),Z3500⟩,⟨(R Z374 u16 16),(R u94 (R u82 Z1331 82) 94),Z2621,Z3792⟩,⟨(R u15 Z630 15),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2795,(R (R Z3928 u39 39) u103 103)⟩,⟨(R Z969 u81 81),Z2076,(R Z3093 u59 59),(R (R Z4109 u39 39) u103 103)⟩⟩,⟨⟨Z173,Z1212,(R Z2327 u125 125),Z3575⟩,⟨(R u65 Z449 65),Z1395,Z2655,Z3829⟩,⟨(R (R Z695 u16 16) u30 30),Z1781,Z2877,Z3955⟩,⟨Z1027,(R u34 Z2122 34),(R u94 Z3222 94),Z4131⟩⟩,⟨⟨(R u65 Z221 65),Z1236,(R u112 Z2371 112),Z3632⟩,⟨(R u15 Z529 15),Z1464,(R Z2697 u114 114),Z3868⟩,⟨Z820,(R u98 Z1840 98),Z2946,Z4034⟩,⟨Z1069,(R Z2191 u59 59),Z3325,Z4167⟩⟩,⟨⟨Z300,Z1273,(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3718⟩,⟨(R Z588 u16 16),(R u94 Z1534 94),Z2753,Z3901⟩,⟨Z936,(R u34 Z1912 34),Z2978,Z4061⟩,⟨Z1132,Z2231,Z3451,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1188,Z2283,Z3536⟩,⟨(R Z405 u104 104),Z1344,Z2630,Z3801⟩,⟨(R u15 Z634 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2805 u114 114),Z3935⟩,⟨(R u18 Z981 18),(R Z2089 u33 33),(R (R Z3118 u123 123) u128 128),(R (R Z4113 u39 39) u103 103)⟩⟩,⟨⟨Z187,Z1216,Z2349,Z3582⟩,⟨Z471,Z1400,(R Z2673 u50 50),Z3837⟩,⟨(R u15 Z735 15),(R (R Z1795 u97 97) u103 103),(R (R Z2906 u104 104) u128 128),Z3959⟩,⟨Z1039,(R u34 Z2134 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4155⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R u63 (R u15 Z2398 15) 63),Z3639⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),Z2719,Z3876⟩,⟨(R Z824 u79 79),Z1860,(R (R Z2959 u123 123) u125 125),Z4040⟩,⟨Z1076,Z2197,Z3335,Z1076⟩⟩,⟨⟨(R u15 Z308 15),(R Z1282 u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3733⟩,⟨(R Z614 u92 92),(R u94 Z1539 94),Z2767,Z3907⟩,⟨Z950,(R u98 Z1936 98),Z2994,(R (R Z4067 u39 39) u103 103)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2250 112),Z3460,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1165,(R u112 Z2256 112),Z3467⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1290 18),Z2594,Z3763⟩,⟨(R u15 Z619 15),(R u94 Z1546 94),Z2782,Z3915⟩,⟨Z961,(R Z1955 u104 104),Z3003,Z4075⟩⟩,⟨⟨(R u65 Z127 65),Z1196,Z2307,Z3546⟩,⟨(R u1 Z424 1),Z1381,(R Z2644 u123 123),Z3810⟩,⟨Z654,(R u98 Z1739 98),(R u127 Z2847 127),Z3943⟩,⟨(R u82 Z1000 82),Z2102,Z3177,Z4121⟩⟩,⟨⟨(R Z193 u66 66),Z1225,Z2361,Z3613⟩,⟨(R u15 Z513 15),Z1407,Z2682,Z3854⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u34 Z1802 34),Z2912,Z4024⟩,⟨Z1053,(R u98 Z2157 98),(R u63 Z3268 63),Z4160⟩⟩,⟨⟨Z249,(R Z1259 u17 17),(R u112 Z2462 112),Z3661⟩,⟨Z558,(R (R Z1499 u95 95) u125 125),Z2738,Z3883⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1898,Z2965,Z4049⟩,⟨(R u82 Z1109 82),Z2211,Z3375,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1180 u95 95),(R u112 Z2262 112),Z3493⟩,⟨Z353,(R u94 (R u82 Z1319 82) 94),(R (R Z2616 u55 55) u59 59),Z3786⟩,⟨Z625,Z1606,Z2789,Z3923⟩,⟨(R Z965 u81 81),Z2064,(R Z3017 u114 114),(R (R Z4103 u39 39) u103 103)⟩⟩,⟨⟨Z139,Z1203,Z2324,Z3570⟩,⟨(R u65 Z443 65),(R (R Z1391 u92 92) u123 123),Z2652,Z3826⟩,⟨(R Z666 u79 79),(R (R Z1768 u33 33) u39 39),Z2872,(R (R Z3949 u39 39) u103 103)⟩,⟨(R Z1021 u92 92),(R Z2112 u97 97),(R (R Z3201 u30 30) u61 61),Z4128⟩⟩,⟨⟨(R u1 Z207 1),Z1230,(R u112 Z2368 112),Z3617⟩,⟨Z522,Z1414,Z2693,Z3862⟩,⟨Z817,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z4031⟩,⟨Z1063,Z2170,Z3317,Z4164⟩⟩,⟨⟨Z282,Z1265,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3704⟩,⟨(R Z563 u79 79),(R u94 Z1530 94),(R Z2750 u125 125),Z3895⟩,⟨Z926,(R u40 (R u34 Z1906 34) 40),Z2971,Z4055⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2222 u123 123),Z3415,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1185,(R u112 Z2268 112),Z3517⟩,⟨(R Z401 u104 104),(R u94 (R u82 Z1332 82) 94),Z2623,Z3793⟩,⟨(R u15 Z631 15),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2799,Z3929⟩,⟨Z970,Z2077,(R Z3094 u59 59),(R (R Z4110 u39 39) u103 103)⟩⟩,⟨⟨Z174,Z1213,(R Z2328 u125 125),Z3577⟩,⟨(R u65 Z450 65),Z1397,Z2656,Z3830⟩,⟨(R u94 Z700 94),Z1792,(R u40 Z2878 40),Z3956⟩,⟨Z1032,(R u34 Z2125 34),(R u94 Z3223 94),Z4132⟩⟩,⟨⟨(R u65 Z226 65),Z1239,Z2380,Z3633⟩,⟨(R u15 Z530 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2699 u114 114),Z3873⟩,⟨(R u112 Z821 112),(R u98 Z1841 98),Z2947,Z4035⟩,⟨(R Z1070 u81 81),(R Z2193 u59 59),Z3327,(R Z1070 u81 81)⟩⟩,⟨⟨(R u15 Z302 15),Z1274,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3719⟩,⟨(R Z590 u16 16),(R u94 Z1535 94),Z2755,Z3902⟩,⟨Z937,(R u40 (R u34 Z1916 34) 40),(R Z2990 u50 50),Z4062⟩,⟨Z1135,Z2233,Z3452,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1189,(R Z2297 u61 61),Z3538⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),Z2632,Z3803⟩,⟨Z643,(R u34 Z1723 34),(R u127 Z2834 127),Z3936⟩,⟨(R u18 Z983 18),Z2091,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4114⟩⟩,⟨⟨(R Z188 u66 66),Z1217,(R u112 Z2356 112),Z3589⟩,⟨Z472,Z1401,Z2678,Z3840⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R Z1798 u97 97) u103 103),(R Z2907 u128 128),Z3960⟩,⟨(R Z1044 u17 17),(R u98 Z2145 98),(R u127 Z3260 127),Z4156⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u63 (R u15 Z2401 15) 63),Z3641⟩,⟨Z546,(R u94 Z1478 94),(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1875 u33 33) u39 39),(R (R Z2960 u123 123) u125 125),Z4044⟩,⟨(R u18 Z1077 18),Z2198,Z3337,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1283 u81 81),Z2525,Z3735⟩,⟨(R Z615 u92 92),(R u94 Z1540 94),Z2768,Z3908⟩,⟨Z951,(R u98 Z1937 98),Z2995,Z4068⟩,⟨(R (R Z1155 u31 31) u55 55),Z2252,Z3462,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1176 u95 95),Z2257,Z3488⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1297 18),Z2598,Z3765⟩,⟨(R u15 Z620 15),(R u94 Z1547 94),Z2783,Z3916⟩,⟨Z962,(R u40 Z2027 40),Z3004,Z4076⟩⟩,⟨⟨(R u65 Z128 65),Z1197,Z2309,Z3547⟩,⟨Z429,(R (R Z1388 u92 92) u95 95),(R Z2645 u123 123),Z3813⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2850 127),Z3944⟩,⟨(R u82 Z1008 82),Z2103,(R Z3198 u61 61),Z4122⟩⟩,⟨⟨(R u1 Z195 1),Z1226,Z2363,Z3614⟩,⟨(R u15 Z517 15),Z1410,Z2690,Z3858⟩,⟨(R (R u15 Z750 15) u31 31),(R u40 (R u34 Z1810 34) 40),Z2921,Z4028⟩,⟨Z1057,(R u98 Z2158 98),(R u63 Z3269 63),Z4161⟩⟩,⟨⟨Z261,(R Z1260 u17 17),(R u112 Z2465 112),Z3670⟩,⟨(R Z559 u79 79),(R u94 Z1527 94),Z2739,Z3884⟩,⟨Z917,(R (R Z1900 u97 97) u103 103),Z2966,Z4050⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2217 u123 123),Z3392,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1181 u95 95),Z2265,Z3495⟩,⟨Z356,(R u82 Z1322 82),(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨Z627,(R (R (R Z1627 u16 16) u30 30) u31 31),Z2793,Z3924⟩,⟨(R Z966 u81 81),Z2065,Z3071,(R (R Z4104 u39 39) u103 103)⟩⟩,⟨⟨Z146,Z1205,(R Z2325 u125 125),Z3572⟩,⟨(R u65 Z446 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2653,Z3827⟩,⟨Z671,(R (R Z1769 u33 33) u39 39),(R u40 Z2875 40),Z3950⟩,⟨Z1023,(R Z2114 u97 97),Z3220,Z4129⟩⟩,⟨⟨(R u1 Z211 1),Z1231,(R u112 Z2369 112),Z3619⟩,⟨(R u15 Z524 15),Z1418,(R Z2695 u114 114),Z3864⟩,⟨(R u112 Z818 112),(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),Z4032⟩,⟨Z1064,Z2174,Z3318,Z4165⟩⟩,⟨⟨Z288,Z1268,(R (R u112 Z2484 112) u128 128),Z3706⟩,⟨Z565,(R u94 Z1532 94),(R Z2751 u125 125),Z3896⟩,⟨Z934,(R u34 Z1910 34),Z2972,Z4059⟩,⟨Z1129,Z2223,Z3434,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1186,Z2269,Z3521⟩,⟨(R Z402 u104 104),Z1341,Z2624,Z3799⟩,⟨(R u15 Z632 15),(R (R Z1631 u16 16) u31 31),(R Z2802 u114 114),Z3930⟩,⟨(R u18 Z972 18),Z2080,(R Z3096 u59 59),(R (R Z4111 u39 39) u103 103)⟩⟩,⟨⟨Z184,Z1214,Z2329,Z3578⟩,⟨(R u65 Z452 65),Z1398,Z2664,Z3833⟩,⟨(R u94 Z713 94),(R (R Z1793 u97 97) u103 103),(R Z2881 u55 55),Z3957⟩,⟨Z1037,(R u34 Z2128 34),(R (R Z3224 u125 125) u128 128),Z4153⟩⟩,⟨⟨(R u65 Z231 65),Z1242,Z2382,Z3635⟩,⟨(R u15 Z531 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2700,Z3874⟩,⟨(R u112 Z822 112),(R Z1850 u104 104),Z2948,(R (R Z4038 u39 39) u103 103)⟩,⟨(R Z1072 u81 81),(R Z2195 u59 59),Z3328,(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 Z305 15),Z1277,Z2488,Z3722⟩,⟨(R Z612 u92 92),(R u94 Z1536 94),Z2761,Z3903⟩,⟨(R Z938 u17 17),(R u40 (R u34 Z1917 34) 40),(R Z2991 u50 50),Z4063⟩,⟨(R (R Z1151 u31 31) u55 55),Z2239,Z3456,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1190,(R Z2299 u61 61),Z3539⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),Z2633,Z3805⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z2837 127),Z3937⟩,⟨(R u18 Z985 18),Z2093,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4118⟩⟩,⟨⟨(R Z189 u66 66),Z1222,(R u112 Z2357 112),Z3591⟩,⟨(R Z483 u2 2),Z1402,Z2679,Z3841⟩,⟨(R (R u15 Z746 15) u16 16),Z1799,(R (R Z2909 u104 104) u128 128),Z4019⟩,⟨(R Z1046 u17 17),(R u98 Z2148 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4157⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R u127 (R u112 Z2411 112) 127),Z3642⟩,⟨Z547,(R u94 Z1479 94),(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨(R u82 Z906 82),Z1886,(R (R Z2961 u123 123) u125 125),Z4045⟩,⟨(R u18 Z1089 18),Z2200,Z3339,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1285 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨(R Z616 u92 92),(R u94 Z1541 94),(R Z2776 u50 50),Z3912⟩,⟨Z952,(R u98 Z1948 98),Z2997,Z4069⟩,⟨Z1156,Z2253,Z3463,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1177 u95 95),Z2259,Z3489⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1303 18),Z2610,Z3774⟩,⟨(R u15 Z621 15),(R u94 Z1551 94),Z2787,Z3917⟩,⟨Z963,(R u40 Z2030 40),(R Z3015 u114 114),Z4077⟩⟩,⟨⟨(R u65 Z129 65),Z1200,Z2313,Z3553⟩,⟨(R u65 Z434 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2646 u123 123),Z3817⟩,⟨Z664,Z1746,(R Z2855 u103 103),Z3945⟩,⟨(R u82 Z1009 82),Z2106,(R (R Z3199 u30 30) u61 61),Z4123⟩⟩,⟨⟨(R u1 Z205 1),Z1227,Z2365,Z3615⟩,⟨(R u15 Z518 15),Z1412,Z2691,Z3860⟩,⟨Z814,(R u40 (R u34 Z1811 34) 40),Z2922,Z4029⟩,⟨Z1058,(R u98 Z2160 98),(R u63 Z3271 63),Z4162⟩⟩,⟨⟨Z262,Z1262,(R u112 Z2468 112),Z3689⟩,⟨(R Z560 u79 79),(R u94 Z1528 94),(R Z2747 u125 125),Z3885⟩,⟨Z922,(R (R Z1901 u97 97) u103 103),Z2968,(R (R Z4053 u39 39) u103 103)⟩,⟨(R u82 Z1115 82),(R Z2219 u123 123),Z3397,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R u112 Z2266 112),Z3496⟩,⟨(R u40 Z363 40),(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨Z628,(R (R Z1628 u30 30) u31 31),Z2794,Z3925⟩,⟨(R Z967 u81 81),Z2074,(R Z3092 u59 59),(R (R Z4108 u39 39) u103 103)⟩⟩,⟨⟨Z159,Z1210,(R Z2326 u125 125),Z3574⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),Z2654,Z3828⟩,⟨(R (R Z694 u16 16) u30 30),Z1780,(R u40 Z2876 40),Z3951⟩,⟨Z1025,(R Z2115 u97 97),(R u94 Z3221 94),Z4130⟩⟩,⟨⟨(R u1 Z212 1),Z1235,(R u112 Z2370 112),Z3620⟩,⟨(R u15 Z525 15),Z1447,(R Z2696 u114 114),Z3866⟩,⟨(R u112 Z819 112),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z4033⟩,⟨Z1065,Z2185,Z3323,Z4166⟩⟩,⟨⟨(R Z298 u66 66),Z1271,(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3716⟩,⟨Z573,(R u94 Z1533 94),(R Z2752 u125 125),Z3900⟩,⟨Z935,(R u34 Z1911 34),Z2977,Z4060⟩,⟨Z1130,Z2226,Z3449,Z1130⟩⟩⟩,⟨⟨⟨Z113,Z1187,Z2273,Z3524⟩,⟨(R Z404 u104 104),Z1343,Z2627,Z3800⟩,⟨(R u15 Z633 15),(R u94 Z1646 94),(R Z2804 u114 114),Z3934⟩,⟨(R u18 Z974 18),(R Z2086 u33 33),Z3111,(R (R Z4112 u39 39) u103 103)⟩⟩,⟨⟨Z185,Z1215,Z2339,Z3579⟩,⟨Z460,Z1399,Z2665,Z3835⟩,⟨(R u94 Z716 94),(R (R Z1794 u97 97) u103 103),Z2898,Z3958⟩,⟨Z1038,(R u34 Z2131 34),(R u63 Z3235 63),Z4154⟩⟩,⟨⟨(R u65 Z232 65),Z1245,(R u63 Z2394 63),Z3637⟩,⟨Z541,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2710,Z3875⟩,⟨(R u112 Z823 112),Z1852,Z2958,Z4039⟩,⟨(R Z1074 u81 81),(R Z2196 u59 59),Z3333,(R Z1074 u81 81)⟩⟩,⟨⟨Z306,Z1280,Z2499,Z3724⟩,⟨Z613,(R u94 Z1538 94),Z2762,(R (R Z3906 u39 39) u103 103)⟩,⟨Z948,(R u34 Z1922 34),Z2992,Z4064⟩,⟨(R (R Z1153 u31 31) u55 55),Z2243,Z3458,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1191,(R Z2300 u61 61),Z3540⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R Z2641 u123 123),Z3806⟩,⟨Z652,(R u98 Z1735 98),(R u127 Z2841 127),Z3938⟩,⟨(R u82 Z997 82),Z2096,(R (R Z3121 u92 92) u123 123),Z4119⟩⟩,⟨⟨(R Z190 u66 66),Z1223,(R u112 Z2358 112),Z3595⟩,⟨(R Z510 u66 66),Z1404,Z2680,Z3847⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u40 (R u34 Z1800 34) 40),(R (R Z2910 u104 104) u128 128),(R (R Z4022 u39 39) u103 103)⟩,⟨(R Z1048 u17 17),(R u98 Z2151 98),(R u63 Z3265 63),Z4158⟩⟩,⟨⟨(R u65 Z239 65),Z1254,(R u127 (R u112 Z2414 112) 127),Z3644⟩,⟨Z548,(R u94 Z1481 94),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨(R u82 Z907 82),Z1887,(R Z2962 u123 123),Z4046⟩,⟨(R u82 Z1103 82),Z2205,Z3341,(R u82 Z1103 82)⟩⟩,⟨⟨Z329,(R Z1286 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3741⟩,⟨(R Z617 u92 92),(R u94 Z1542 94),(R Z2779 u50 50),Z3913⟩,⟨Z953,(R u98 Z1949 98),Z2998,Z4073⟩,⟨Z1159,(R u112 Z2254 112),Z3464,Z1159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
