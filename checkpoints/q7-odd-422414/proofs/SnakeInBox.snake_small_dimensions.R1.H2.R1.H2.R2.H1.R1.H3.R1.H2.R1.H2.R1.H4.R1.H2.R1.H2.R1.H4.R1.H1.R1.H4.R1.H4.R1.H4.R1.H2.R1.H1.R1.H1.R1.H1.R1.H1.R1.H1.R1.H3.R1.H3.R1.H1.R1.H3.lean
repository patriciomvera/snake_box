import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s1639705 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446959) (lf 8929260084949279064226) (lf 3383707)) (node (lf 792713258540826760) (lf 35737953558553) (lf 8855504637150434525356) (lf 16107462768)) (node (lf 102814874558611) (lf 7047028807) (lf 16980541676) (lf 16107044931)) (node (lf 127005875314855) (lf 1540278906820018198) (lf 3506491) (lf 127005875314855))) (node (node (lf 10134610055) (lf 132504104607889) (lf 128108608643271) (lf 128652524994576)) (node (lf 14161436819) (lf 35738222026805) (lf 132507192074417) (lf 105565330604086)) (node (lf 990879889489084556) (lf 15772262603) (lf 14167657960940944228416) (lf 138552827412566)) (node (lf 1044931881915957384) (lf 123709622509769) (lf 3178833) (lf 1044931881915957384))) (node (node (lf 5033517067) (lf 102816619585683) (lf 136904835915945) (lf 128653061865496)) (node (lf 3691175955) (lf 12953452704) (lf 134156727894194) (lf 123157785346106)) (node (lf 106113677861009) (lf 130856783495310) (lf 3375385) (lf 136354475212896)) (node (lf 8633859947400709554314) (lf 1558296054712582170) (lf 3318163) (lf 8633859947400709554314))) (node (node (lf 918820095555379338) (lf 1499191) (lf 1071986469458690250) (lf 138548935098396)) (node (lf 119307817394327) (lf 1745101) (lf 9298276040563618513076) (lf 126456722931776)) (node (lf 1384611) (lf 6241820755) (lf 3326245) (lf 133056611369066)) (node (lf 1360113478899384334) (lf 1843423) (lf 3539307) (lf 1360113478899384334)))) (node (node (node (lf 1597575) (lf 132503030849709) (lf 893029) (lf 85771570872336)) (node (lf 5570207763) (lf 94300641436780481642561560) (lf 16175194343) (lf 100067235512366)) (node (lf 102265051635850) (lf 598025) (lf 1958111) (lf 16644595832)) (node (lf 8486285992611741450374) (lf 999917878962176198) (lf 3522881) (lf 8486285992611741450374))) (node (node (lf 13355901063) (lf 8855301943827497287824) (lf 1071984270166999238) (lf 138548129792016)) (node (lf 10182981059645553156114) (lf 68723570860061) (lf 132507124990128) (lf 123157516910646)) (node (lf 157231907782670) (lf 630859) (lf 3293443) (lf 15435874394)) (node (lf 32438747488267) (lf 136904298930389) (lf 3162451) (lf 32438747488267))) (node (node (lf 11476770955) (lf 6863008549520194945170) (lf 8855486620552901755048) (lf 138548666662936)) (node (lf 100615582834823) (lf 680003) (lf 68727597867123) (lf 128655343566906)) (node (lf 1008894837687255184) (lf 7584096273) (lf 3522845) (lf 16107044965)) (node (lf 3288703019) (lf 68725718605853) (lf 3309923) (lf 3288703019))) (node (node (lf 3154255887) (lf 1396146674501828646) (lf 1071985919098699946) (lf 12885426211)) (node (lf 972861642219094152) (lf 1630279) (lf 2039929) (lf 136352327729216)) (node (lf 1876137) (lf 14832804051) (lf 3457327) (lf 136355548954736)) (node (lf 131403519221931) (lf 123710025212065) (lf 3391859) (lf 131403519221931)))) (node (node (node (lf 1335443) (lf 106114751783057) (lf 1941733) (lf 102264245534736)) (node (lf 10134659219) (lf 1414163272303001626) (lf 1958123) (lf 11677679662)) (node (lf 10478164980977407000588) (lf 15638143177) (lf 1024097) (lf 123159664394326)) (node (lf 3288670217) (lf 48934106603545) (lf 3227973) (lf 3288670217))) (node (node (lf 9740205152083120300038) (lf 32439284424723) (lf 1071984270166769830) (lf 102264782405656)) (node (lf 117108525703317) (lf 95509714830349899516968988) (lf 1666395641519816786) (lf 133053121708086)) (node (lf 19193315342) (lf 15906480331) (lf 3482023) (lf 16643981402)) (node (lf 102816082665643) (lf 123709622395033) (lf 3473751) (lf 102816082665643))) (node (node (lf 13624270987) (lf 8929061901273685835922) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 963853893275631750) (lf 1728707) (lf 136905641320629) (lf 138550948364346)) (node (lf 352291) (lf 63228026200147) (lf 3473695) (lf 16644874360)) (node (lf 11879686285) (lf 139103322218701) (lf 3457383) (lf 11879686285))) (node (node (lf 11745222791) (lf 100617327796375) (lf 132507057873101) (lf 14362632278)) (node (lf 1946378259) (lf 12027736542807803314182) (lf 16712106216) (lf 737347)) (node (lf 1026919682631073954) (lf 14564368533) (lf 3424567) (lf 138555109113976)) (node (lf 1071953480082866342) (lf 123709958062240) (lf 3539315) (lf 1071953480082866342)))) (node (node (node (lf 2617434119) (lf 132503030833297) (lf 1612345848116297766) (lf 9664413712)) (node (lf 12013723795) (lf 12550815914) (lf 1958063) (lf 133052584837166)) (node (lf 121506840682637) (lf 1663051) (lf 991297) (lf 128657222615126)) (node (lf 15637749927) (lf 66526426865689) (lf 3211591) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 100617462112403) (lf 136905372803303) (lf 10201284632)) (node (lf 1237015) (lf 1441187618913452080) (lf 134706483716307) (lf 12482797626)) (node (lf 123705863938201) (lf 130856783528134) (lf 3457291) (lf 126458870415456)) (node (lf 129205167055019) (lf 9150562459341049888920) (lf 3440987) (lf 129205167055019))) (node (node (lf 15944059559947) (lf 4094107701) (lf 131407546245291) (lf 128653330300956)) (node (lf 10330573011789929414664) (lf 1646787) (lf 139104933028021) (lf 12885639232)) (node (lf 1400995) (lf 102158438002440724053245970) (lf 3195173) (lf 133056342933606)) (node (lf 1433647) (lf 139103053652125) (lf 3342697) (lf 1433647))) (node (node (lf 88520417992845) (lf 12282282134) (lf 139104396091597) (lf 15033720928)) (node (lf 50031738724379) (lf 14430036103) (lf 2072701) (lf 1876163)) (node (lf 56628540203047) (lf 1761367) (lf 3211577) (lf 56628540203047)) (node (lf 1450033) (lf 106993846205060452603936802) (lf 3187075) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 8929278099347788546210) (lf 3277185)) (node (lf 792721505079378060) (lf 66524816023607) (lf 9298226494919463764140) (lf 16241680498)) (node (lf 102814874558603) (lf 4899528713) (lf 16980541660) (lf 16107724912)) (node (lf 100617059360903) (lf 122610110882003) (lf 3522875) (lf 100617059360903))) (node (node (lf 11208351879) (lf 7084346957107568115856) (lf 128108608643239) (lf 131951059927056)) (node (lf 1220629) (lf 35738222026781) (lf 132507057856689) (lf 13087719478)) (node (lf 990878240020267148) (lf 15772246155) (lf 3162371) (lf 15033172058)) (node (lf 1400875) (lf 136904298930391) (lf 3211601) (lf 1400875))) (node (node (lf 80396297311661228071944203) (lf 133603213631667) (lf 136905372803273) (lf 131951596797976)) (node (lf 3691175943) (lf 12953452704) (lf 134156727763122) (lf 12483076154)) (node (lf 123705863905425) (lf 1071978770662473870) (lf 3424537) (lf 138553498501216)) (node (lf 8633913990596238000266) (lf 1810525) (lf 3514795) (lf 8633913990596238000266))) (node (node (lf 918828891648401546) (lf 31339772796967) (lf 1071986469458690218) (lf 11678277678)) (node (lf 119307817394325) (lf 1876173) (lf 9150688575524852891828) (lf 128655746220096)) (node (lf 1482915) (lf 7852433491) (lf 3244331) (lf 136355146301546)) (node (lf 1360112928808026126) (lf 1827031) (lf 3342701) (lf 1360112928808026126)))) (node (node (node (lf 1204363) (lf 106114751783081) (lf 958565) (lf 10939924496)) (node (lf 5570224147) (lf 1531963) (lf 1974511) (lf 105564793733166)) (node (lf 102264984453258) (lf 14564270279) (lf 1949918) (lf 16912449603)) (node (lf 3825541159) (lf 999917878962176150) (lf 3547567) (lf 3825541159))) (node (node (lf 13356032135) (lf 1466419) (lf 1071984270166999206) (lf 85772107743256)) (node (lf 86321931657363) (lf 68723570810909) (lf 132507124957360) (lf 15369420854)) (node (lf 157231907782670) (lf 7315497035) (lf 3326211) (lf 15704342618)) (node (lf 58827831894059) (lf 123709622493337) (lf 3227987) (lf 58827831894059))) (node (node (lf 13624254603) (lf 8929061901273753084066) (lf 9150634525732254580904) (lf 95667980976156)) (node (lf 118209782161559) (lf 811075) (lf 112434676557187076642734132) (lf 131953878499386)) (node (lf 1008911880453062808) (lf 1513271053890715720) (lf 3359007) (lf 16108003440)) (node (lf 4094009387) (lf 68725987057693) (lf 3342691) (lf 4094009387))) (node (node (lf 3154239499) (lf 1396146674501828630) (lf 1941613) (lf 12886237248)) (node (lf 972865490711134344) (lf 56630687899719) (lf 8121032793) (lf 138551351017536)) (node (lf 1482925) (lf 16443416787) (lf 3506479) (lf 138554572243056)) (node (lf 97318524477583) (lf 123709890961569) (lf 3424627) (lf 97318524477583)))) (node (node (node (lf 1597587) (lf 132504104607919) (lf 2007269) (lf 105562780467216)) (node (lf 10403094675) (lf 1414163272302936090) (lf 16040943791) (lf 123156980039726)) (node (lf 10478164998020038606868) (lf 14564270217) (lf 1024065) (lf 14362124374)) (node (lf 7046832169) (lf 66526963769431) (lf 3260741) (lf 7046832169))) (node (node (lf 92919001391241) (lf 63225878470707) (lf 1071983720075411622) (lf 105563317338136)) (node (lf 954848893111279762) (lf 1581121) (lf 1666395641519816754) (lf 136351656640566)) (node (lf 157231907782670) (lf 15906611405) (lf 3514795) (lf 16912449626)) (node (lf 129204361732267) (lf 136904298930329) (lf 3490135) (lf 129204361732267))) (node (node (lf 11476885643) (lf 1482805) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 963870385950048390) (lf 1859779) (lf 139104664576213) (lf 12885450816)) (node (lf 417827) (lf 63228026216531) (lf 3490079) (lf 16912449637)) (node (lf 15906250925) (lf 123709890863261) (lf 3506535) (lf 15906250925))) (node (node (lf 783705509597364358) (lf 100617260679318) (lf 132507057873069) (lf 737315)) (node (lf 3959660571) (lf 14430052551) (lf 16712106200) (lf 1597530)) (node (lf 1368103) (lf 16443482325) (lf 3473719) (lf 1368103)) (node (lf 1071953480082866318) (lf 123709823844512) (lf 3342709) (lf 1071953480082866318)))) (node (node (node (lf 10134560903) (lf 106114751733905) (lf 1612345848116068390) (lf 123154966773776)) (node (lf 14161207443) (lf 12550815898) (lf 1974385) (lf 136351119769646)) (node (lf 720662262378037388) (lf 58829979607051) (lf 925793) (lf 131955757547606)) (node (lf 11879653513) (lf 66526963769369) (lf 3162443) (lf 11879653513))) (node (node (lf 1138699) (lf 133602945179827) (lf 132506789404873) (lf 123155503644696)) (node (lf 3691192343) (lf 12953452704) (lf 134706483716275) (lf 13087752250)) (node (lf 106113677893777) (lf 122059348295822) (lf 3391763) (lf 128657893703776)) (node (lf 129204361715851) (lf 9150593986187708924056) (lf 3473755) (lf 129204361715851))) (node (node (lf 24740957921293) (lf 12148170901) (lf 130307900334283) (lf 131951865233436)) (node (lf 10330573028832560988180) (lf 1679555) (lf 136905641074869) (lf 123158187999296)) (node (lf 1466531) (lf 963886882651390098) (lf 3227941) (lf 136354877866086)) (node (lf 25841409253391) (lf 1008927826794610844) (lf 3391851) (lf 25841409253391))) (node (node (lf 97317584773263) (lf 35737953558581) (lf 139104396091565) (lf 15436374118)) (node (lf 3959644179) (lf 8486466154191170060422) (lf 14020088509751603462204) (lf 15436636262)) (node (lf 56628003266567) (lf 1540279456911474758) (lf 3391803) (lf 56628003266567)) (node (lf 26941189365777) (lf 106994141370980030466244642) (lf 3219847) (lf 26941189365777))))) (node (node (node (node (lf 1204359) (lf 62126769446929) (lf 827491) (lf 3309953)) (node (lf 792721505079378056) (lf 31339772715033) (lf 9298240007367613317292) (lf 16644333688)) (node (lf 85772310036618) (lf 729161) (lf 16980476124) (lf 16241942642)) (node (lf 127005875364007) (lf 119311441748119) (lf 3277117) (lf 127005875364007))) (node (node (lf 13355835527) (lf 8855234388183685070992) (lf 131407277777063) (lf 133050571571216)) (node (lf 15944596496403) (lf 33539064504349) (lf 132507124990184) (lf 117659958689846)) (node (lf 990879889489035404) (lf 1053954476615417994) (lf 3187075) (lf 827482)) (node (lf 32438747504683) (lf 136903762043081) (lf 3244369) (lf 32438747504683))) (node (node (lf 9597722763) (lf 133602945163411) (lf 136905372803241) (lf 133051108442136)) (node (lf 5838921751) (lf 581699) (lf 133605831098546) (lf 15369453626)) (node (lf 123708011454617) (lf 7583932433) (lf 3490073) (lf 15704342629)) (node (lf 8633913991695749628042) (lf 68725987057755) (lf 3162467) (lf 8633913991695749628042))) (node (node (lf 918828892453707914) (lf 31339772698647) (lf 1071986469458493610) (lf 12215148598)) (node (lf 720660063086346376) (lf 1876181) (lf 9298262528114529304756) (lf 131954281152576)) (node (lf 1417385) (lf 5704933397) (lf 3408175) (lf 138554169589866)) (node (lf 97318524510375) (lf 1843297) (lf 3285391) (lf 97318524510375)))) (node (node (node (lf 1335435) (lf 97318524493969) (lf 1876195) (lf 95667175669776)) (node (lf 5570453523) (lf 33539064487979) (lf 16175194287) (lf 13087653934)) (node (lf 1286173) (lf 15638012103) (lf 1024121) (lf 16913031292)) (node (lf 7046766631) (lf 999917878962077846) (lf 3178821) (lf 7046766631))) (node (node (lf 13745036271623) (lf 32439284441139) (lf 8781695141208057757862) (lf 95667712540696)) (node (lf 99516339626131) (lf 68723570745373) (lf 132506990739632) (lf 128655075131446)) (node (lf 19193348118) (lf 761933) (lf 3350935) (lf 16107044954)) (node (lf 58827026554891) (lf 136903762026649) (lf 3408215) (lf 58827026554891))) (node (node (lf 10403045515) (lf 8929043885775664726162) (lf 1925227) (lf 100066027552796)) (node (lf 118209782145159) (lf 1630403) (lf 139104933028083) (lf 133053390143546)) (node (lf 1008911880453062800) (lf 1728595) (lf 3408159) (lf 16242221170)) (node (lf 11879686315) (lf 68725718556701) (lf 3408231) (lf 11879686315))) (node (node (lf 3154239495) (lf 1396146674501730326) (lf 110016824881924623227781164) (lf 1597603)) (node (lf 972865490711117960) (lf 56630687883271) (lf 136905641238745) (lf 14362001475)) (node (lf 1876141) (lf 14832836821) (lf 3522863) (lf 136355683172466)) (node (lf 131403519221927) (lf 123709958095064) (lf 3473779) (lf 131403519221927)))) (node (node (node (lf 873787397950750854) (lf 106114751766673) (lf 1892455) (lf 13087408144)) (node (lf 12013707411) (lf 1414162721943142426) (lf 1958119) (lf 15369355310)) (node (lf 88521223397525) (lf 15638012041) (lf 991345) (lf 15369683030)) (node (lf 11879653543) (lf 53332287348761) (lf 3293509) (lf 11879653543))) (node (node (lf 110511187435657) (lf 63225610002451) (lf 1908841) (lf 13087473688)) (node (lf 954862087250813074) (lf 4362575929) (lf 1666395641519685682) (lf 138550679928886)) (node (lf 88521223381137) (lf 14832738445) (lf 3547567) (lf 15033213024)) (node (lf 129205167038635) (lf 136903761928345) (lf 3539287) (lf 129205167038635))) (node (node (lf 13624369291) (lf 3825639475) (lf 1630362445917274154) (lf 10469720092)) (node (lf 1253401) (lf 696393) (lf 139104664576181) (lf 13087801408)) (node (lf 811043) (lf 50033618214931) (lf 3522847) (lf 16913309820)) (node (lf 15906218125) (lf 139103322218653) (lf 3539303) (lf 15906218125))) (node (node (lf 1187857) (lf 12282380454) (lf 139104127639757) (lf 1335386)) (node (lf 6107144219) (lf 15503794375) (lf 16712007896) (lf 15033172035)) (node (lf 30239724216359) (lf 14832803989) (lf 3506487) (lf 30239724216359)) (node (lf 1071953480082833550) (lf 1859683) (lf 3252619) (lf 1071953480082833550)))) (node (node (node (lf 11208302727) (lf 132504104607913) (lf 1612345298024710182) (lf 15369109520)) (node (lf 12013756563) (lf 12550750362) (lf 7584194665) (lf 138550143057966)) (node (lf 8117288054694580748428) (lf 12175256454401242972170) (lf 925761) (lf 133055269191766)) (node (lf 15637815465) (lf 123709622509781) (lf 3244363) (lf 15637815465))) (node (node (lf 2885787659) (lf 102816485367955) (lf 132506789404841) (lf 15369175064)) (node (lf 5838675991) (lf 1581232) (lf 134706483585203) (lf 117660227125306)) (node (lf 123705863938193) (lf 130855441318030) (lf 3424531) (lf 131956428636256)) (node (lf 129205167022219) (lf 1558296054712647754) (lf 3490139) (lf 129205167022219))) (node (node (lf 112710479093899) (lf 16443154611) (lf 130307900334251) (lf 133051376877596)) (node (lf 10330573028832560988168) (lf 1679561) (lf 139104664330421) (lf 12885729344)) (node (lf 1859747) (lf 1089987672217763986) (lf 3260709) (lf 138553901154406)) (node (lf 1360113478899417126) (lf 1135028616360984732) (lf 3441003) (lf 1360113478899417126))) (node (node (lf 97317584773257) (lf 31339772813337) (lf 132507057627309) (lf 15704809578)) (node (lf 3959644171) (lf 1646665) (lf 139104664527069) (lf 15704342595)) (node (lf 100617059377319) (lf 1540279456911474710) (lf 3440955) (lf 100617059377319)) (node (lf 26941189333009) (lf 133606435250403) (lf 3391869) (lf 26941189333009))))) (node (node (node (node (lf 1335431) (lf 106114751783085) (lf 860261) (lf 83572547584016)) (node (lf 1204243) (lf 66524279136281) (lf 16175194347) (lf 16912769148)) (node (lf 102265051635858) (lf 860233) (lf 139104597410012) (lf 16643981379)) (node (lf 6715398561535624495238) (lf 122610110881943) (lf 3350935) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 8855301943827497320592) (lf 127008828350631) (lf 136349106503696)) (node (lf 46731190542357) (lf 33539064438813) (lf 1085498367919587504) (lf 12214550582)) (node (lf 1812127759) (lf 1679437) (lf 3195139) (lf 1876058)) (node (lf 58827026571307) (lf 136903762043033) (lf 3293521) (lf 58827026571307))) (node (node (lf 10403029131) (lf 133603213598867) (lf 136904835670185) (lf 136349643374616)) (node (lf 100615582834835) (lf 614467) (lf 2007157) (lf 126456320278586)) (node (lf 123708011454609) (lf 7583899665) (lf 3391773) (lf 15705350250)) (node (lf 1417261) (lf 53332555816989) (lf 3228003) (lf 1417261))) (node (node (lf 1171471) (lf 30239992635415) (lf 1062978719843958954) (lf 12483584058)) (node (lf 972865490711134356) (lf 1026937276964864194) (lf 9298276040562678857908) (lf 133053792796736)) (node (lf 1482921) (lf 14564368595) (lf 3440943) (lf 133057014022256)) (node (lf 97318524510351) (lf 6510321753) (lf 3482023) (lf 97318524510351)))) (node (node (node (lf 1597579) (lf 132503030849705) (lf 1908965) (lf 100065222246416)) (node (lf 82814444134824463330082835) (lf 33539064487963) (lf 16040943847) (lf 117659421818926)) (node (lf 51131384569877) (lf 13490512009) (lf 1024113) (lf 14362034262)) (node (lf 3825606697) (lf 1777753) (lf 3195205) (lf 3825606697))) (node (node (lf 40133852274697) (lf 63225610018867) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 99516339658901) (lf 95509714830349899919687724) (lf 1990771) (lf 131953610063926)) (node (lf 19193348110) (lf 14832738507) (lf 3449251) (lf 16241279066)) (node (lf 90068884478223274941366282) (lf 136904298930377) (lf 3424599) (lf 90068884478223274941366282))) (node (node (lf 11476787339) (lf 8929061900174174208146) (lf 59930565173323) (lf 102265050841116)) (node (lf 819738705199775878) (lf 1663171) (lf 136905641320661) (lf 136351925076026)) (node (lf 1008911880453030032) (lf 50033618231379) (lf 3440927) (lf 16643981413)) (node (lf 15906218155) (lf 139103322218709) (lf 3424615) (lf 15906218155))) (node (node (lf 11745222795) (lf 1396146124410372118) (lf 139104396091627) (lf 14362001443)) (node (lf 1269787) (lf 12027664485213765386246) (lf 136905574121688) (lf 14362894422)) (node (lf 1876149) (lf 16443449557) (lf 3408183) (lf 138554706460786)) (node (lf 792729753094504590) (lf 123709958095008) (lf 3506547) (lf 792729753094504590)))) (node (node (node (lf 4764803079) (lf 132504104607917) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 10403111059) (lf 102816351084699) (lf 16040911023) (lf 131953073193006)) (node (lf 121506840682651) (lf 1044953874296258696) (lf 991329) (lf 126458199326806)) (node (lf 11342766217) (lf 66526426882073) (lf 3162439) (lf 11342766217))) (node (node (lf 900812294115631238) (lf 102816619602099) (lf 108807751488355205353373736) (lf 117657945423896)) (node (lf 954862087519248530) (lf 4362543153) (lf 1666395090623021106) (lf 105565599039546)) (node (lf 106113677893785) (lf 15906480269) (lf 3211529) (lf 15369764960)) (node (lf 102816082649227) (lf 8265118743802991411352) (lf 3391835) (lf 102816082649227))) (node (node (lf 13624500363) (lf 3557187605) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 31337759301653) (lf 11953940565911115726914) (lf 139104933028053) (lf 117660629778496)) (node (lf 1368227) (lf 63227757748243) (lf 3178789) (lf 131956831289446)) (node (lf 1062946280693907596) (lf 139103053717661) (lf 3309929) (lf 1062946280693907596))) (node (node (lf 1140957193) (lf 12282380438) (lf 139104127639725) (lf 15033172003)) (node (lf 50029725442067) (lf 15503909063) (lf 136905574121688) (lf 15033983072)) (node (lf 30239724199943) (lf 16443416725) (lf 3522871) (lf 30239724199943)) (node (lf 1071952929991475342) (lf 63229100089443) (lf 3449251) (lf 1071952929991475342)))) (node (node (node (lf 13355786375) (lf 132503030800529) (lf 131407277777123) (lf 126453501706256)) (node (lf 14161240211) (lf 102816283967642) (lf 132507192107185) (lf 102266795671606)) (node (lf 990879889489084564) (lf 12175328511995280900106) (lf 794689) (lf 136353804124246)) (node (lf 15637749897) (lf 136903762043093) (lf 3293515) (lf 15637749897))) (node (node (lf 1812062219) (lf 133603213615283) (lf 136904835915977) (lf 126454038577176)) (node (lf 47832447000599) (lf 1581216) (lf 134156727894226) (lf 12482986042)) (node (lf 123708011454621) (lf 130856783528078) (lf 3178773) (lf 133055940280416)) (node (lf 6862972516324592599178) (lf 1558296054712647706) (lf 3539291) (lf 6862972516324592599178))) (node (node (lf 95118293082253) (lf 134152566751380) (lf 130307900137643) (lf 136349911810076)) (node (lf 119307280507029) (lf 1745097) (lf 9298276040563618513108) (lf 15369502784)) (node (lf 10773348927599370633250) (lf 5973385299) (lf 3309861) (lf 131957099724906)) (node (lf 1360113478899417102) (lf 15101321431) (lf 3457387) (lf 1360113478899417102))) (node (node (lf 720655664502898824) (lf 35737953558569) (lf 139104127393965) (lf 16107044899)) (node (lf 6107389979) (lf 598087) (lf 139104597410012) (lf 15705071722)) (node (lf 100616656707719) (lf 1540279456911376406) (lf 3473723) (lf 100616656707719)) (node (lf 35737416622097) (lf 8634112179769926238370) (lf 3416479) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dce30d82030d25 0x81610182050d15 0x81430682010c25 0x183603481de840b) (w 0x159a2a5c6010a95 0x1dd62e786018bee 0x4b23bbc04f067d 0x13c039477981fe)) (q (w 0x162629a85888ef7 0xd023bec0ef0535 0xff4214477f8042 0x16542e0855e8f03) (w 0x17423c1c2d702be 0xb4c23045d18a62 0xba419c4785859e 0x1e2617b83388f0f))) (q (q (w 0xcfa3c5c04d067d 0x14d42aa478d8642 0x1e3e0dc81f68aab 0x189a3c8c17903b9) (w 0x90c14c47938692 0x1cb41e3865a8f2b 0x15a42f385508f2f 0x1e6e06287788f33)) (q (w 0x4ba3cec0b904ed 0x6ac0ef479f81fe 0x7cc02884648f43 0x1e963cc812e8f47) (w 0x12923d3c0bb0261 0xe9c27a47a988de 0x1eb626684c28f57 0x13ba3d7c46f08c1)))) (q (q (q (w 0xf5c26682e70886 0x1b9437486e707b2 0x1ec637586d50dbe 0x15ea297c52f0ae1) (w 0x1ece2a6857b8bfe 0x1ed635b851f0d81 0x1b623dbc5130e85 0x523dcc7230a3e)) (q (w 0x5233ac6f30cea 0x52335c6d50cd6 0x5233cc6790dee 0xfba333c6bb0cce) (w 0xec41d582e707a2 0xb9a1d5c3e107e2 0x15a2379c3d1079e 0x2c08347bb8a62))) (q (q (w 0x126434541078212 0x9b429985748213 0x104c27f47bd8aa6 0x17dc2d747bf8822) (w 0xdfc3e0c54f0b5f 0x1f16297854e8f87 0x523e3c09701a5 0x15b2332c6a30cca)) (q (w 0x81c160456d8a6a 0x1a94141871e8f93 0x17fc2fe42838dae 0x14ce29985528bfb) (w 0x5c22a9c3a709e5 0x17ec2ac47cb8332 0x5c22acc15f0af2 0x14022bcc7150ce2))))) (q (q (q (q (w 0x5c2338c4110826 0x1582343c7550d0e 0x13ca296c15f0a5a 0x1f361d98561899a) (w 0xa623e7c3df0a15 0x1f2a3e8c2bd039a 0x13cc27a841309a2 0x14c14c47cb82ae)) (q (w 0x126428547d38536 0x1f5e10982bc8fab 0x13023ecc57b0add 0xff423147db899a) (w 0x1f7e1f0850a8fbb 0x4a23f0c5ff0b6d 0x10e43b541298f8a 0xbdc1a047e38eba))) (q (q (w 0x1f9e26684ee8fcb 0x1fa628a851d0dd1 0x1fae38d84390e2d 0x1fb6288850d0e81) (w 0x1fbe28a851b0e81 0x1fc636d85170dd1 0x1fc428f85190e81 0x1aa428b86b28fe3)) (q (w 0x1fd62e885b08fe7 0x13d22b8c6010ae1 0x51415f46018746 0xce402880728fef) (w 0xb3417d47f98682 0xb3c19782e68ff7 0x4c23fec3ef0672 0x14c62b485310aa2)))) (q (q (q (w 0x10ca2b4c7c30261 0x523ffc2cd05a6 0x1cea331c6630d1a 0x96c05b480187ee) (w 0x195c07a8722816f 0x1ce428b875a9007 0x201e29881e0900b 0x7d20c4c1570311)) (q (w 0x1da2404c17d0416 0x202e3f7873d0a2e 0x13c2406c2370531 0x9da407c40f0826) (w 0x12aa408c0c70482 0xf2439148138622 0xa4a40ac6570e86 0x1b0240bc2a90356))) (q (q (w 0x17dc2f548198536 0x207617c83409037 0x207e16682cf0671 0x68c410c22b0531) (w 0x20961a4871a9047 0xd02241c4110905 0x15c40f148278052 0x20ae2fc85229053)) (q (w 0x20b60af80010aae 0x17a2417c1a7035a 0x7e425448318bfe 0x17a42ff85cc9067) (w 0x149429180008b9b 0x14960e682bc8a47 0x1a6a41ac5ff0ac9 0x160a41bc6cf0356)))))) (q (q (q (q (q (w 0x103420045358a6a 0x11bc231440182ba 0x20e626384b28b07 0x8ac119829b0d7d) (w 0x20f61b983da9077 0x9a241fc4c70a05 0x209430b48418fb2 0x210e1b784e2904b)) (q (w 0xa1c05d812904d5 0x17a641a85e88253 0x7ca422c5e70bbd 0x8cc1484847832a) (w 0x212e2ff85da9093 0x131c280484d8ade 0x17ac2fb85dc909f 0x17ae21d84a48bbb))) (q (q (w 0x14122edc8350bb5 0x17e42d4483586e6 0x166e2fc859a8b53 0x188a428c4d70a05) (w 0x764100869703fe 0xd9c1b483ec8403 0x173e2fb85ce90a7 0x215624a82f70685)) (q (w 0xb9a3c4c4950f11 0x674225485786da 0xb9a42cc4a50952 0x142a42dc39d0742) (w 0x15c40ee485d8916 0x217e1d782e68ae3 0x89a430c30b05cd 0x1632113c22902ca)))) (q (q (q (w 0x8a616b80011056 0x29c052802f005a 0x20b22c6c0db01ba 0x52415c22d0462) (w 0x10d4278416182c2 0x21961b784fe90c7 0xffa2b8c57104dd 0x147c37543ff881a)) (q (w 0x1a430748678a22 0x123c3ee46898d12 0x21a605e812c8fbb 0x1532435c23904ed) (w 0x51c1f7486d8bfe 0x9ac3e2813090df 0x21ce10e84a690e3 0x7e00f830f0071))) (q (q (w 0xafa01cc4390955 0x21b42db4875826e 0x3fc1e087790b6f 0xd541a7822890db) (w 0xd3e1d4885e8453 0xef42ef85e70b75 0x97414c45df88ae 0x21de079812c90bf)) (q (w 0x211e24c884703ed 0x9aa3c5c0550f15 0x21e609687c58f8a 0xdf443dc7c10261) (w 0xf8c17d833c90fb 0x1f0e3e1812c90ff 0xb0a440c43d0855 0x6540c448838436))))) (q (q (q (q (w 0xcf6284833c910b 0x9e2443c3e10d25 0x1244285488982fe 0xeae0a283aa9117) (w 0x192a2d9c5c30b65 0xdcc1f6488d8792 0x50c1f8488f86de 0x15de2c585769123)) (q (w 0x224e1c480290715 0x225619f80250671 0x9ba44bc21d0579 0xe3c27a48998aee) (w 0xce444a82fa9137 0x21fe284887e85f7 0xfb244ec3a309e5 0x9c0c4489f8746))) (q (q (w 0x222a450c27504ee 0x31409648a387c2 0x229e19983ec914b 0xdf2454c4c709e5) (w 0x13cc34d48ab8b5e 0x22be247850a915b 0x1302458c44109e9 0xb5a459c4d10476)) (q (w 0x31413545918b22 0x22de07f8292916b 0x13fa45cc43909dd 0x3fc14a48bb899a) (w 0x124419082fa917b 0x1122460c2e7117f 0x8ec26148c38332 0x131c27848c589a2)))) (q (q (q (w 0x232607f83c0918f 0xb5a465c4cd0a01 0x63421b45958b2a 0x142a0c6c417083a) (w 0x170c2de48cd890e 0x233e1b684f28b7b 0x23461f7836d07e1 0xfb227fc6f309fd)) (q (w 0xc8417348d387c2 0x235e21c84a491ab 0x236613b802704e9 0x2da200c2d30801) (w 0x5741ff40b7812a 0x93e0ad824e87ff 0x137a0c3c157030d 0xb441ad44df8826))) (q (q (w 0x138e20984e286b7 0x100a272c41309c9 0x56c126440382ba 0xd76168835c849b) (w 0x70a0dfc159037d 0x5640e041c382b2 0x9460ad82508383 0x92a270c41309c1)) (q (w 0x56c124424b82b6 0x139e20984e68493 0xc920e2c1590389 0x10442404325859e) (w 0x112620784488903 0x112a242c4110909 0xf8c3c4444b881e 0x210e20988428f13))))))) (q (q (q (q (q (q (w 0x6ba44fc3df113d 0xb1c18f41af82a2 0xb1e163831c863f 0x132a18ec407086d) (w 0x1024236440b8816 0xd661648358886f 0xbba178c2c505e1 0x5541fc42ef858a)) (q (w 0x5560aa83fa87f3 0xfc21fdc0c91111 0x544417446d87c2 0x8a616482288997) (w 0x23fec2dd0ff9 0x14ac00045298a52 0x629380008a57 0x23a021c5390085))) (q (q (w 0x14f404745278a76 0x14e62ab815e811f 0x57a29dc55b02bd 0x157c0af453d8aba) (w 0x155e2c782d682bf 0x148216bc59305ad 0x1814290455b8c06 0x151e2ff85468a43)) (q (w 0x150a293c5ff0a4d 0x17dc04745438bee 0x10e2f38042811f 0x15222a2c5c30a89) (w 0x17e42e245498b16 0x157e2fc85968abb 0x155a000c5fb0001 0x17d42e345578bf6)))) (q (q (q (w 0x163e2fa85aa8b17 0x164229dc5f50a75 0x179429e45918bea 0xb5e2f282d68a7b) (w 0x169a2c9c5c10b3d 0x170429445978b82 0x16562e085948a53 0x52295c5870a55)) (q (w 0x58c00a415782ae 0x5760ae801482c7 0x520acc1590029 0x19ec00a415b82b6) (w 0x167e34180148b0f 0x522d3c6810029 0x19f400a45ab8d0a 0x5630580148b83))) (q (q (w 0x5c2003c00702e1 0x440b8400d801a 0x5c633681708023 0x5521fcc2cb07f1) (w 0x10141fc41558596 0x55620281548597 0x100a1fcc2d307fd 0xb4c0ae4403881a)) (q (w 0x5c637c817082bb 0x167a202c6fb0b0d 0x1c0c2d345878e0a 0x169e38485aa8b3f) (w 0x522d5c6ff0b81 0xb8c3fe40158c2a 0x1a341ff84be8b83 0x1a54173888f1146))))) (q (q (q (q (w 0x1a5417388530d1a 0x1c0ad45c38d1a 0xccc25445c5801a 0x1a5c23c84fe8b8f) (w 0x1a3428685150d3a 0x170c45684ff8d2a 0xd6c05084c08bcb 0x1a6c2f283a30bcf)) (q (w 0x1a341ff84bf09fe 0xffe45185c305c2 0x13fe23c848b10b1 0x1a5a2f2c0530381) (w 0x143428a869d09fe 0x13fe2e186950d36 0x1a74287885d0d2d 0xffc27f84cd0b87))) (q (q (w 0x13fe079829087ff 0x22922fac0bd06f9 0x11e442c45f781ea 0x13041b584c48bf3) (w 0xffe1f083fe86d7 0xc922fdc4890a15 0x17fe1a0833900a2 0x120a301c4950a15)) (q (w 0x120e25284ab03a6 0x18161f0860307fd 0xfba305c09b06b5 0x198a336c3d3027a) (w 0x198e0068011000e 0x21a233dc5550261 0x18b4325867d81ea 0x22aa340c145027e)))) (q (q (q (w 0x1412341c54f072e 0x65413a468588f2 0x1bee1f086028df3 0xefa3fec3df10b9) (w 0x18b407a88690b6e 0x1fec1a0482f828a 0xc94028c0510006 0x12a2444c2fb10a7)) (q (w 0x8cc43c488f88e6 0x22ae0fc82bc90f3 0xd4c34080bd0d05 0x55a341c1450c5a) (w 0x16542eb48ad8046 0xe5c05e887c8baf 0x14ae29585d891b7 0x129a46ec4d709e5))) (q (q (w 0xf241df48df88e6 0x1a5433143c981ea 0xf5c1ec82e68cc7 0x178e29685e287af) (w 0xd72432c36d10c9 0x26e1c683890136 0x1e021aec30d0949 0x8842554781891e)) (q (w 0x123c1fe846091c3 0x239611082c291c7 0xc443d4c4870f51 0x23a6081829c91cf) (w 0x23ae14d81cd0bc9 0x11a423081b50909 0x23be0da829c91db 0x6ba478c24304e9)))))) (q (q (q (q (q (w 0x235a0d7c53b0ac6 0x61a29dc48f08de 0x158e21584290056 0x1182479c4710949) (w 0x110c17348f588e2 0xe941cf82e691ef 0xed41d682e6873f 0x23ee22184f491f3)) (q (w 0x13c247ec4e509e5 0x11dc28248ff89b2 0x240e26c85029203 0xa6414e809d0499) (w 0x1002483c459120b 0x111427a4909891e 0x243626c86629217 0x243e224816709c9))) (q (q (w 0x26a488c4890955 0x22c42b1491387be 0x245e05d812c922b 0x2466268823f0985) (w 0x12fa48dc47b0a01 0x90c45045e78bce 0x1e1e18c8786923b 0xbea48fc19d0891)) (q (w 0x6fa490c3390616 0x136c2794923839e 0xbe43bf838c924b 0x111421c818885f3) (w 0x249e26b82e68eff 0x12a2494c4770a01 0xc3427a492b8432 0xb7c179809a925b)))) (q (q (q (w 0xc8c3bb8468925f 0x124419088f49263 0x16662ab859891eb 0x4c2499c2df07b5) (w 0xba420b4935818a 0x24e60118186926f 0x215a49dc13b057d 0xb7445f4857865e)) (q (w 0x24f621c84f4917f 0x11bc473886505cd 0x21ce21e887290cb 0x11842318323037d) (w 0x25062d985ee927f 0x61a4a1c8ff0cc5 0xb842404945832a 0x25261a9837c928f))) (q (q (w 0x21f24a5c35306f5 0x1fe243ec0bd06a6 0x17fa17cc2f305f2 0x13b428347f98616) (w 0x17fa4a6c479094a 0x253e16e830b11ce 0x122c16e88650ff1 0x254626c84f28ff3)) (q (w 0x198a4a9c4ed0a05 0x12ac23d821d1206 0x14024a9c953094a 0xc4427682e70666) (w 0x25561b686950d1a 0x255425284fd09e1 0x1a6c28f868b12a6 0x1a7428d86970a2e))))) (q (q (q (q (w 0x136427b49578a22 0x12ac23d821d0cc6 0x85c4864959894a 0xaf2486c4a90a02) (w 0x1114486895b8946 0x128415e490d92b2 0x85c10e894292b3 0x20ba4a1c959057a)) (q (w 0xebc379482f86a6 0x21c24acc3f107de 0x13f4277495d8176 0x140a4afc443094a) (w 0x1354280496189aa 0xb9c19984a492c7 0x1a5434687f912aa 0x1a2c245895306da))) (q (q (w 0x1a7428b869b0a3e 0x243428d86970a22 0x1a6c34b869d0916 0x145c28d85110d16) (w 0x20bc32547f98a3e 0x16bc2fa482f827e 0x25322fac6810a9e 0x1a2c28e86970916)) (q (w 0x1a641f783530bea 0x1814379868f0c5a 0xebc1a783a30766 0x1a4c34886950d1a) (w 0x17d61c785c30ff2 0x1a0c347868510b5 0x1a5434686050d32 0x1a5c1f785c30d22)))) (q (q (q (w 0x1a6c28c868b0a2a 0x18163fc86930bea 0x1812341c48b129d 0x145434b86830de6) (w 0x1a5434685f50d36 0x17d62e187f90d26 0x1a64497882f0d1d 0xf0c2fa846d0d22)) (q (w 0x1a3434a85c30de6 0xfb42b087f90d26 0x170c3fc86930bea 0x1a5c245895e8c0b) (w 0x1bcc302868b0a3a 0x17d41f6868d0d2a 0x18163fc86930b86 0x16bc1e0878706fd))) (q (q (w 0x2f42a6854f0fc2 0xbe434783970d02 0x51c245862d01ea 0x14543458697028a) (w 0x192c302869b0a32 0xfb41e186f307aa 0x1a542fa846d0d22 0x1fe4349868d0b86)) (q (w 0x170e4a1890c85f3 0x14241f089570d25 0x146c44345f585f2 0x74c280460585f2) (w 0x4fc446882e8c5b 0x110c1ff869907e6 0x181434b85f50872 0xf7c34785130d16)))))))) (q (q (q (q (q (q (q (w 0xbe428886930d22 0xffc1f482be87ff 0x144c349868b09ea 0x17d417c869d0a22) (w 0x1a2c28f888687ff 0x181434b83ff0b86 0x221a1ffc2f90bea 0xbe41ff869b0a2e)) (q (w 0xffe1b784e485f3 0x68c22945c389e2 0x181607c83be8beb 0x1aa2325c4bb08cd) (w 0x1992340c6af0692 0x19963558011001a 0x1a3601181eb1289 0x12fa332c0070cc9))) (q (q (w 0xd6a348c36f06ce 0xf8c285469586ce 0x15a605e85688d37 0xa62305c3670c15) (w 0x1aac33247f9847e 0x20be123829a8ccb 0x1fc041819b003d 0x4840498124803f)) (q (w 0x4960e985048107 0x66e11f84d10981 0x216e14e809d0531 0x13ca443c0f5025d) (w 0x12c2446c4f5121e 0x97412645cd8b9a 0x243e1cf84f4921b 0x9224a1c09902b5)))) (q (q (q (w 0x92626284bf04ba 0x25160ac815703ed 0x10a42198199030d 0x1b040d5873a830f) (w 0x21064208290929f 0x248e234892308c1 0x61a4a9c2f70865 0xccc1ed418785ee)) (q (w 0x2556101861085ef 0x1d424abc2330969 0x1664177495f901e 0x20c425a42ef858a) (w 0x259610b82bc8b33 0x103c20884a50e95 0x248e243892292cf 0x9601180250865))) (q (q (w 0x25a60d281a91059 0xd024b5c1790e71 0x120e2458483061a 0x25b648a836f09e1) (w 0x155e2ab85a30695 0x1bca23fc47f0a09 0xc343fd45a385ea 0x1fee18587fa92df)) (q (w 0x16602c805b1059 0x122c02dc4430949 0x25c623a8500905b 0xb44173831109e1) (w 0x1a4426684bf12e2 0x133427984e912be 0x118c198846892e3 0x14c629881e292e7))))) (q (q (q (q (w 0x1a4428583830bcd 0x1aa21c1c491097e 0x3141be497592d6 0x1b2c079865a92ef) (w 0x121c239846292f3 0x25ee28e876a88e7 0x161a1c1c38309e5 0x161e3a6800d000e)) (q (w 0x25f61058207000d 0x25fe10582070b89 0x1b1400680070ccd 0x5640ab81f09303) (w 0x260e0b8800d000e 0x7cc0f8804d1159 0x26060088980915b 0x260a456c85b1159))) (q (q (w 0x22b414e49838022 0x14041b984e2915b 0x4433549858a0a 0x19ae36f8007001a) (w 0xd6a4c3c48d03e1 0x20d4271498986d2 0x262e23b8462906b 0x1982270c83509c1)) (q (w 0x12aa1e2c3c5078e 0x123c21848358916 0x19541e58732931b 0x1e4c3b443c5878a) (w 0x1e4e24f85008797 0x263e243848907f1 0x12024c8c1cd0539 0x14040dc89938666)))) (q (q (q (w 0x124c3c749958a06 0x265e0dc84688f1f 0x266616e82df07b9 0x130a1e2c3c51029) (w 0x140a04fc82f013e 0x33a40ac5011326 0x7d2067c38b1126 0x250c2848021004e)) (q (w 0x230a417c27904ea 0x224e27884f30622 0xdbc16f88c309e9 0xa6a461c89309ca) (w 0x264e12e885f00a6 0x17aa4cdc14707e1 0x122425345eb8912 0x1224225499d8872))) (q (q (w 0x1402225c4a9095a 0x111425544ad89b2 0x26862378500933f 0x105a4d1c3e110b9) (w 0x6ac22945cd8b9a 0x269e02a810a934b 0x1dc219dc33d0675 0xcf63f687430a2e)) (q (w 0x1ede43387b70db5 0x219e24584950891 0xe4e1c983970c75 0xe4c32383950e81) (w 0x1c441cd86368727 0x12f4050824e8737 0xe6c38f44bd84ba 0x81c15e43938726)))))) (q (q (q (q (q (w 0x26a602781f08737 0x9e413a8099049d 0x6ee0dd87a29357 0x18a3d1c9a903e9) (w 0x250425b49a9866e 0x120a4a0c3531292 0xc9419f448385ba 0x13d41c949ad85ba)) (q (w 0x85c33249af871e 0x12c03249b1843a 0x136e26d82e680cb 0x26ce47c80af01d9) (w 0x182a201c2d30805 0x122446b4385870a 0x21561f188548c17 0x215a441c1411105))) (q (q (w 0x12244394857859e 0x171600885c490e7 0x24ba46bc49512a5 0x124c0dd492f87c6) (w 0x170617085c08377 0x61a3f2c3e30fc9 0x203c4494187892a 0x254e0b789b29127)) (q (w 0x23ca460c3e11181 0x123428548f3890e 0x17160b885c49367 0x27a1d2c3a5125d) (w 0xf842e0409f848e 0x170624a87e4848f 0x20723f2c487111d 0x73c240481d87c6)))) (q (q (q (w 0x26de02a8324936b 0x13024c0c6c51301 0x10621b5c36b09ce 0x140c444c187ee) (w 0x8413c44e7849e 0x9e40c288929373 0x26ee42b83ee830b 0x6fa4dec3e10fa9)) (q (w 0x1f744718057039a 0xbae17582288fbb 0x209e24c8071104d 0x238e278825d04ed) (w 0x12124dfc23b04e9 0x25124e0c46312e6 0x5c44be800d0022 0x169a4a2c2070416))) (q (q (w 0x1d44003800d0022 0x1c8c4a4871092fb 0x132439049c38e7e 0x11ec25449c58e3a) (w 0x272608b8148938f 0xa6a4e5c04d0539 0x179414d49cd812e 0x273e0b5880d0bcb)) (q (w 0x14124e8c4870951 0xf8c42e49d388f6 0x2206244888093ab 0x138623d84e11235) (w 0x118a4ebc147057d 0x65447849d98922 0x1840eb491d923a 0xd1e1a3859493b7))))) (q (q (q (q (w 0x1c006801102b9 0x8dc2e2415d881a 0x34008815693bb 0x79415e49df82e2) (w 0xaf24f1c80d13c3 0x15408249e58416 0x252202ac85b053a 0xdcc44649e7817a)) (q (w 0x2484166833893d3 0xcfa4f5c3e11243 0xb6c47649ed83ce 0xcea476c2d3059e) (w 0x24242334427884e 0x86c4ee446788ca 0x25c14f4909842a 0x9c13b429f84ee))) (q (q (w 0x9da478c24311e2 0x9c0bf89ef93ba 0x26144a384e282ff 0x135c46744e3902a) (w 0x8e01189b8919f 0x251e1d183b301a1 0x1396121823709c9 0xa7a4dcc18303ed)) (q (w 0x74c4c2429f8482 0x74c23144e389c6 0x6044ee49c19382 0x12aa4f8c27704f2) (w 0x170c27a49f3843a 0x12aa4fac4450b87 0x9aa4fbc21d087a 0x25b443049f98466)))) (q (q (q (w 0x16aa48ac439122a 0x1d1c008800d000e 0x4400381588b57 0xbbe1b182ee92db) (w 0x27ee28084a309e1 0xaf24fec0f30ca9 0x177425949fb93f6 0x26c22eec3f7134a)) (q (w 0x8cc2ee49b184ea 0x27fe21c85628bbb 0x17a625985e903b9 0x27fc20283f702f2) (w 0x7e44d882610466 0x6ac0b8815702ba 0xa6433382170cc6 0x161c0ac85830b56))) (q (q (w 0x5c4008800d000e 0x133426c815d0b8a 0x1f5c4fd84c70826 0x122c15e8217112e) (w 0x101621a88c684c3 0x16ae20784110949 0x13c2331c81b0a9d 0x3fc4fe4667899a)) (q (w 0x269442682689363 0x213611983f702f2 0x175a4d2c4890ac5 0x64c18e832b06c6) (w 0x115c25b84b30602 0x21340ee8419083a 0x17443dd83f70356 0x15bc4188573108a))))))) (q (q (q (q (q (q (w 0x64e0bc823304d2 0x2692134c4870b05 0x7144ed45d78872 0x31405d8636838b) (w 0x9ac3ec8294909b 0x1a7c0d586ac8fb3 0x27ee28b86c093b7 0x3400880070cf1)) (q (w 0x18bc05e86a493fb 0x1e643cf462f909a 0x3400a479f83be 0x213639b89fc802b) (w 0x201a2c3c0110b0d 0x280603489fd82f2 0x18c430886c70176 0x1e7e034879e8d8f))) (q (q (w 0x280e35981790eb5 0x10aa502c1ab0f3d 0x4c0854a078912 0x3141364a09801e) (w 0x283607989169417 0x12124c5c1b51315 0x13643f84a0f866e 0x13643a14a118f6e)) (q (w 0x284e39e880b0a1e 0x201c034861b0442 0x284415e8a1583f2 0x2e413a81730d26) (w 0x1c8a50bc25d04ee 0x160c39d4a198ef2 0x77c3d083f50346 0x202c41887bb0966)))) (q (q (q (w 0x7e4098854d0aa2 0x1cfc1198a11057a 0x131c28484d509b2 0x286e50b86a90d26) (w 0x200c09685b70791 0x287639188750cae 0x1c8c07780ff1031 0x287e1f187109033)) (q (w 0x10e444dc89b1385 0x286c19e84d11443 0x77c0d182990d82 0x5e42d787bb0e72) (w 0x229450a854f0aa2 0x9741f188190e22 0x1a40fc8a170d52 0xaf450982210c36))) (q (q (w 0x25a436048198d26 0x77c0ba81a30532 0x221c2a887bb03c2 0x18ec43a86570e46) (w 0x206405d80c10186 0x19dc39a86f500d2 0x1aa4349825d04a6 0x88430d81f9142e)) (q (w 0x14a240cc2bd1426 0x2064508406b80d6 0x182c23888f892d3 0x255e1a989569427) (w 0x13ba26fc7a909bd 0x1b92277c413081e 0x1da2100c201040a 0x130a102c51d0a32))))) (q (q (q (q (w 0x2641c54a158486 0x286e10a82c0942f 0x21e22a0c54b0a81 0x4ba2a5c6a50c5e) (w 0xa6243cc0ff00d2 0x3240734a23836e 0x289e4228452944b 0x5e438b83fd1101)) (q (w 0x3f4291488182e6 0x1c3c2bd88b681fb 0x28a621c84f0916f 0x1b5a515c3b309e5) (w 0xc842324a2d8a26 0x1c42518c471145f 0x1bec3884a338a22 0x28de4de8710946b))) (q (q (w 0x8444124a398a22 0x28f61a487109477 0x4ca51fc13f057d 0x1c3a520c2930f66) (w 0x10ec2554a4381fe 0x291e0618522948b 0x1c6a524c7f70c5d 0x147c3884a4b8a3a)) (q (w 0x26f4527c6d7149b 0x294e1e3860494a3 0x13d21b1c3630815 0x11e4205c44511f2) (w 0x295e266850294ab 0x26a209cc13907e5 0x47c0918507026a 0x27404a816b04ba)))) (q (q (q (w 0x946128824b0016 0x48c09a81d51351 0x2c04e8095023e 0x141425d84bd0492) (w 0x152a08fc2510a06 0x1f3414142499486 0xafc0a2863684a3 0x145438d4283850e)) (q (w 0x294438f821307e7 0x12f415e8a50897b 0x81c4818578897b 0x1c8425e82bd0416) (w 0x28ea2a5ca511472 0x12f415e871104c2 0x28ee51c872114a2 0x1bbc37983af12a1))) (q (q (w 0xe6c2bc4a598e2a 0x1c8451d89e514b2 0x152c25e8a511472 0x1c6c3f58910897b) (w 0x28b4390454b8e2e 0x28b630187169223 0xff43c088f51229 0x1074180831c8f03)) (q (w 0x10d441a431d8832 0x28e621f84f4922b 0x12a4409833305cd 0x245611089149477) (w 0xff43ee84a31349 0x78c093826e8fbb 0x26960d58718824f 0x1c8207dc0fb01f9)))))) (q (q (q (q (q (w 0x143438f40fd9466 0x194a528c7211467 0x291a52cc2a9147e 0x5e42a54a478182) (w 0x296e0ef81e303f2 0x8844688a3b07dd 0xf84245814708da 0x1c6c52d80690c2e)) (q (w 0x1c542bf87bb0a1e 0x85c2bc4a5d8dde 0x13d415d84d1033a 0x4cc31783b31456) (w 0x1c6c52d856b0a66 0xd3a15dc6a50a1e 0x185c1f0846d0cda 0x194c09f82bb00d2))) (q (q (w 0x1c5452e82930552 0xa4e52186a50dde 0xaee2e481550831 0x172c2ec81550639) (w 0x7e40fe854b0a5a 0x12bc337871303c2 0x5d441545c989d2 0x172e0d281a902ee)) (q (w 0x14e42aa8a470265 0x1bb42e481fd0baa 0x17260f0866f0e26 0x172430b81470585) (w 0x143c2e581e103f2 0x19bc38986ed045a 0x6940d48a430d4a 0x85c447422d8356)))) (q (q (q (w 0x13d426884450af2 0x4cc31783b31456 0x160438d8533090e 0x172652182910a1e) (w 0x14a421a82bb0fd5 0x18bc06183b309ea 0x143c2e785330266 0x172c11685670ad6)) (q (w 0x1c4c37685c90462 0x290c25786a50cde 0x8b60d587190352 0x1c5c2a588810fb9) (w 0x9bc28781790e36 0x2924099854f0a5e 0x290c352822d051a 0x294414981ab0e32))) (q (q (w 0x1af4390891101fa 0x11b2116c4bd0d1e 0x12440a3878d069e 0x19c034861707c2) (w 0x8b4146c6ef0e2a 0x294414981ab0e32 0x244407e87210d1e 0x1c82116c6bd097a)) (q (w 0x1eec52d42938a1a 0xcfa15dc6a50afe 0x120c0a3846d1376 0xa3430b83e10916) (w 0xa5415d806700d2 0x8cc38a871b1486 0xa4c38f850f0d4a 0xa4215dc71d0e42))))) (q (q (q (q (w 0x4bc2a6857b14b2 0x1c7411987211486 0x1a94149871f051a 0x1a3c15d81ab0e32) (w 0x12f435e80fd045a 0xd3c1f840fd9222 0x2742116c3ef07a6 0xd8c25b429388de)) (q (w 0x15742f982cb0966 0x25c215dc5390a5a 0x145c38f42cb87fa 0x1c6a1e9c71106c7) (w 0x293c13084838a36 0xf4e1e980fd0e22 0xcea035c06d00d5 0x13e0df804f0842))) (q (q (w 0x1b638f85190dad 0x15e20dfc8b70ac9 0xa4c10b821d12c6 0x234451d454b88de) (w 0x122c0a3846d10de 0x7e4034861707c2 0x1c540df81e303ba 0x17ea0dfc1ab0dde)) (q (w 0x5e438b855d87c2 0x1c6c2a58719037e 0x1a94119871d0a2a 0x17261d5862e837f) (w 0xfce38e854b07e5 0x9b42ba8533122d 0x1fdc35286370c5e 0x20ac18d886c8be7)))) (q (q (q (w 0xf54329870f054e 0x19bc38986ed0786 0x15e421d89f28bf7 0x11e426984d505ce) (w 0x1c54282850308f6 0x1c5c2fd84890dde 0x5e40bb817504ce 0x1c6428a871b0be6)) (q (w 0x1c7c0df828f07e6 0xa0c35282330e3a 0x12f434786a50d7a 0x1b438f83d301fa) (w 0x290c31787d8837f 0x1fdc38c81ab0d4a 0xa0c28a871b0a96 0x12f434786a50d7a))) (q (q (w 0x1b438f83d301fa 0x17241354267837e 0xa3e1fa88388507 0x11bc24385830a02) (w 0xa540d181ab0e32 0xa0a1f9c57b1062 0x145438d83f30ade 0x1a9437787151486)) (q (w 0xa0e347871d0e3e 0x1c7c14383ab0c6d 0x99c14186ef0e2a 0x1a9435e806d037e) (w 0x1b61e980fd097a 0xa8c52b83d50ca5 0x1c6c4c787de837f 0x99e11587db0a3a))))))))) (q (q (q (q (q (q (q (q (w 0x1a9414082510c6d 0x1f3431742518dae 0xa442be852f04d6 0x290c0df825104ce) (w 0x22e20dfc6d70d4a 0x1c5c3f58a07051e 0x15f40b981791036 0xecc52188491082)) (q (w 0x4e2128c71b0466 0x944151865307aa 0x1a9428e82490766 0x1ac0d2815e8273) (w 0x4bc13280c103ba 0x16043dd8533025a 0xad415b88490afe 0x4e413f827b1486))) (q (q (w 0x1c4c37681bf0e3a 0x1a3c35286bd0cde 0x1b41e980fd097a 0xf4452b40c18dae) (w 0x1bbc38a8561069e 0x4e603683d301fa 0x4b20dfc14712b1 0x160429987f70c5e)) (q (w 0x92652186a51092 0x4cc14a828d1349 0x15d42b785330af6 0x1eec3d082ba8267) (w 0x1a410182a71062 0x185c329854d0aa2 0x1c4c0a3813f025a 0xa140bc82bf0cde)))) (q (q (q (w 0x4cc4fc826f04b2 0x9243fb86370c5e 0x1c6c27484f91486 0x4ce352823304c2) (w 0x9264c68403085d 0x30409c81330e39 0x12f434786bd00da 0x77a036c3d301fa)) (q (w 0x74c23240c18f32 0x11f447b40fd839a 0x230a099c4a90956 0x20ba09cc89304ba) (w 0x9141ad42518f46 0x247a132c4bf0d22 0x99e2b086670622 0x199c52b831107ad))) (q (q (w 0x136440a42818ac2 0x1a430b428382d6 0xa3e2f18436851b 0x1582153c3190675) (w 0xed427a42b5871e 0x1f7c52742b7887e 0xfce341885286b7 0x1b5c525848b06b5)) (q (w 0x10be4d4812286b7 0x10de004818304a1 0x20d2038c07103ed 0xb241c0447d887a) (w 0x1f1445242c5858a 0x87c4cf42c9818a 0x134e22384f4897b 0x1a9a2a5c60b0e71))))) (q (q (q (q (w 0x12ec215456f818a 0x1d743f1857d9452 0x1f5c34e45c98ed6 0x5cc3b785c902f2) (w 0x14bc1df826f06a6 0x17dc2a6854f0fc2 0x8ac1e2873301ea 0x1ad4062876b0cc2)) (q (w 0x172609b85110a36 0x17dc49a80690c11 0x17262e4833c8bc7 0x5742f9c21d133d) (w 0xd4c3b784c51232 0x1ccc07a83bf069a 0x1f8433087d1078a 0x18a403489350a9a))) (q (q (w 0x1f5c17c44c58ed6 0x1ad43b584c50bf7 0x50409b85110a36 0x2772262c33d0b92) (w 0xaf22e4c965088a 0x264c006466d9322 0x19bc082829a8cdf 0x38427a84f30332)) (q (w 0x4dc13b82750fa2 0x12d2337c80f1022 0x1dac40d85c9118e 0x3d41df851b0b72) (w 0x1dbc330873306a6 0x19bc11582430a22 0x13144078137078a 0x25144c144c58f6e)))) (q (q (q (w 0x1a417c839b1012 0x131419e45c980ce 0x15f621c857c898b 0x15f439c81790bf5) (w 0x5cc39f850f0e7a 0x14bc1e4826f06a6 0x17dc2a6854f0fc2 0x31432b87430e46)) (q (w 0x17ee19e822b0d52 0x206427980e304bd 0x1cf42f9884d0fae 0x1d0c3e8850f0fda) (w 0x1edc09b84c50bf6 0x25942f989dc8bf7 0x1d0c39b850f0e7a 0xd4c2cc854c8cdf))) (q (q (w 0x13243918599910e 0x1cdc2e4866f0e82 0x1cfc3a182370456 0x1f4c33c44c98486) (w 0x132440882770192 0x131432b861b0bf6 0x13163db81370282 0x1cf2264c1170535)) (q (w 0xc441db45c98a1e 0x17ee27984f106da 0x7d2239c1b508e5 0x1e02106c20d02fa) (w 0x344b6466f8872 0x264074469182e2 0x158426b824d016e 0xce4a8803309e6)))))) (q (q (q (q (q (w 0x171205bc4cd0bcd 0x232a019c9510066 0xca17bca5705ee 0x11d4517403389de) (w 0x110416983f911f2 0x142426686670bce 0x1a7640783ad07c6 0x21c0af806b0b31)) (q (w 0x9340e384c70e7e 0x254401984f30ac2 0x1bd433b87350456 0xbdc4e140338cae) (w 0x1f1a035c38f075a 0x67c17380e90012 0x67e1f184f5088e 0x24166877b0675))) (q (q (w 0x11d422f819f11f2 0x73c26b81c10d22 0x240c2828503022a 0xa6c14c87d30ce2) (w 0x235208ac1350992 0x25220cfc461059e 0x1a431141cf8f82 0x11dc02a846488c3)) (q (w 0x271a264c509036a 0x1a1417346bd8432 0x13d426b844307ae 0xf5c4a6471389e6) (w 0xed638983b511f2 0x147c28d86e50daa 0xed439e47198a12 0x1c6437b86db0a3a)))) (q (q (q (w 0xed628484c50ce2 0x5e4373857d0dc1 0xefc137835302e6 0x15342a787e10a5e) (w 0x8ac28480c50bee 0x1af44ee478181ea 0x12f43c086a10f1b 0x1b7c32886e5078e)) (q (w 0x1e66284851f0a36 0x5e44e1857d0e71 0xcc137838f02e6 0x9fc13d852f0b5e) (w 0x3142fb82c90a9e 0x195c11585090d52 0x12f43c680339006 0x1cdc36d851d0e7a))) (q (q (w 0xf8c1da814d0f32 0x9ee3dc8509098a 0x1c6408088d90cf1 0x454338829b0fa6) (w 0xd4c3d686e68203 0x1e743504115869a 0x16fc2aa85f7025a 0xf1c07a8115077e)) (q (w 0x4ca13fc51f0ca2 0x3a442684d700fa 0x1cdc284895109e6 0x25c049806b0dee) (w 0xf8c14d87d3020a 0x153c2d78509097a 0x1ae32b80c50bee 0x1ac04b82770d51))))) (q (q (q (q (w 0x1cf414d87d3020a 0x53413f86db0a3a 0x13143dc827b0202 0x158a035c2f90a12) (w 0x1ac527407d832a 0x20fc25a406b87c6 0x1fc2049c3bf0786 0x179414c406b80d6)) (q (w 0x111410f84a68203 0x1d342c3427b8a12 0x5743488462876b 0x135c09944a78a12) (w 0x142414e891b039a 0x15f622284a48267 0x9d213dca5504f5 0x1c006858782ae))) (q (q (w 0xb941ed87be8bcb 0x3d439642e585c6 0x11ec426478d8cb6 0x1e6637b873714aa) (w 0x213435ec5090d79 0x14244e3479d84f6 0x5e4237854a8f5b 0x1a450288070e76)) (q (w 0x186c39e80c503fe 0x1ed428f851d0d52 0xd6c17c87b70f72 0xad44bb454b80d6) (w 0x8ac26684c3069a 0x16bc42482910e7e 0xa8c2a6854f0af6 0x1c8c40186c10f36)))) (q (q (q (w 0x1edc28f86a90cae 0x1ac2a5813506b6 0x1ec408f42b58fe2 0xf9c1df8353022a) (w 0x146c2888517071e 0x252414086e6822b 0x16bc36a86df022a 0x3142a6854f0fc2)) (q (w 0x1ee40a680ff0f36 0x1edc35b86a10db6 0x254433541158fe2 0x246c1998a5511f2) (w 0x1b5436f85030a02 0xad408a835a823f 0xf1c3c0411580d6 0x146c372865104fe))) (q (q (w 0x1edc3f886d904ff 0x1b6c3508115026a 0x4561ad82f9056a 0xa041d682d30bcd) (w 0xad64078561099a 0x26aa111c19d0445 0x23e40b9856112a2 0x1cec3dd8a3103c2)) (q (w 0x1e7c50285510346 0x1bdc284806910f2 0x1e64495884c8a97 0x11e428047818a12) (w 0x1e0426c895111f2 0x152a3d8c6f704f6 0x1ee43d8861b03fe 0x1ac3da87b705f2))))))) (q (q (q (q (q (q (w 0x1cf43f8851912be 0x13d23dac51f0a3a 0x9d446c80e10efe 0x1ed408a47c184ee) (w 0x1b7c38c814c8f6b 0x5363f887b70db6 0x19ac49f823b0801 0x11bc149860b0432)) (q (w 0x28a41fc42198a12 0xd4c37384cd097e 0x16042de8a53069a 0x86437181ab052a) (w 0x53409a84bd0ca2 0xbe428487b901fe 0x1edc03586b706b6 0x146c37287c10456))) (q (q (w 0x4543f887b50db6 0xa8415d873e80d7 0x172c39c82910596 0x1cd4354817902ea) (w 0x69439d86f50cee 0x1aa08ac4e90e86 0x15bc387406b87c6 0x158434a8a14826b)) (q (w 0xb34214414d899a 0x208c137421985a6 0x1eec2a7852f03c6 0x8fc08042a18aa2) (w 0x15841d682f68adf 0xeb64ee88a085ef 0x5600380110029 0x170a34ac25d0b89)))) (q (q (q (w 0x140854719833a 0x144435a40058006 0xd426d84f28f6b 0x253201ac95311f2) (w 0xf6428144db87b2 0xb9a01ac4d9006a 0x1f0647c87b991f6 0xb7c058803701d9)) (q (w 0x3b640788f90f82 0x3b23e2c04d10fd 0x1f1e40788f91216 0x282408589a70f89) (w 0x2c45124005800a 0x203c47c87c101da 0x1292058c7c707f6 0x3b628484a90446))) (q (q (w 0xadc22385c51141 0x9c4075410b901e 0xb9c15b83151142 0x23e427a84f309ae) (w 0xf6423f4223901e 0x13cc0858926856f 0x203c47c895109ea 0x15840cc89aa8217)) (q (w 0x1c0ab431589ea 0x158418a89ab001a 0x17142f24157901e 0x93c0cc8666862b) (w 0x47406f827704f2 0xc541fd816100ba 0x1761ec880f02ae 0x4413c819701c9))))) (q (q (q (q (w 0x17602e80ab018e 0xadc11182811355 0x2ae407816b02ca 0x17206fc15b0b0d) (w 0x20dc3b1405d901e 0x1cdc01a879c81cb 0x11bc08040358dee 0x1e0435e8033095a)) (q (w 0x1c4c26d80b08067 0x288439c40b18a12 0x153c0bc85af056a 0x7fc0348935100e) (w 0x1c4406280350c36 0x10e4333889a823b 0x1a440381790e72 0x55e38880c503fe))) (q (q (w 0x55c30d827b0065 0x195c2fb854f0b5e 0x1edc28e873d023a 0x1cdc17c806b0e46) (w 0x1c4435487410dee 0x1e6407640338a3e 0xefc1e1890313a6 0x200c443854d0fc2)) (q (w 0x186c03480b10cae 0x1cf439f87b106a6 0x1c8c3db851d029a 0x1bdc39b82f900d6) (w 0x147c3a088110e22 0x87c23e40338066 0xce28c80328163 0x78208ec82904dd)))) (q (q (q (w 0x1a4502879f022a 0x3fc01a861b03fe 0x1cf43f887430e46 0x20c43dd85130a3a) (w 0x22942a685510af6 0x1c8c07f82f900d6 0x1c4435480330d82 0x60400240358a3e)) (q (w 0x26ac426805d0106 0x140c2828969066e 0xa0408582dd07b2 0x1fc437b87370156) (w 0xcc03585130e86 0x24a002c0350a3e 0xbdc3f8403586a6 0x1d0c2bd88490e7e))) (q (q (w 0x1c442fb85130a9a 0x1b04151872301fe 0x147c00286570066 0x17628e873c800b) (w 0x1b0439b81ff0a96 0x1ec402e40838e46 0x1cdc17c80830c36 0x1aa428987430fe2)) (q (w 0xf8c28f8033000a 0xce27284f2800b 0x3ac13c801d0efd 0x1764e3884c803b) (w 0x1f04279837701cd 0x442cf408391f2 0x1e0a049c00d000e 0x2ae39286730de2)))))) (q (q (q (q (q (w 0x131c26789570edd 0x3ae47c87c109e6 0xb4c00782cf1245 0x5361978504822b) (w 0x23e40abc4790c15 0x65e222866682c3 0x1b5a08fc4cd023d 0x14244c5419987c6)) (q (w 0xb9c23a819e83ff 0xba415383bc833f 0xd4c4a4838107ce 0x12c210fc5bd0b66) (w 0x174c2f78419080a 0x1b9c1a983f7043e 0x1b940bc8067023e 0x1b5c06286d90a36))) (q (q (w 0x24d208fc6a107c6 0xa2210fc6a10a66 0x7240c782550ab2 0x7840f18a0b04de) (w 0x47c10f856b0aea 0x1b8c1f186d7018a 0x5e433486dd01aa 0x1fc43db86a10dc2)) (q (w 0x19aa08fc6db0a2e 0xa4c4a8890b039a 0x14242c188f511f2 0x9fa0c7c6d50dbe) (w 0x63c20088bb07ae 0xf8c41686d70db2 0x146c372811f08de 0x1b6c36f87b70fe2)))) (q (q (q (w 0x1435086d50d16 0x72626884f0823f 0x199a0ffc1ff0cd5 0x6544ce421f8872) (w 0x14244ff842b14aa 0x14ec20142238872 0x146c372821f0446 0x1b7c08f87b70fe2)) (q (w 0x47e00286d50db6 0x87e1be82eb06fd 0xe9c065801d0f55 0x12f452a80ec803b) (w 0x32e28488a102ca 0x2772076c1ab1179 0x1a430984bd0d7a 0x17c2111c6df0a12))) (q (q (w 0x93e1a984b70cf6 0x5cc23c883303c1 0x93c05c82790106 0x14d407686b70446) (w 0xd4c25b85f10ada 0x1a2c370850907ee 0x1b64035801d0dae 0x146c37280cb0456)) (q (w 0x47c3db87f10db6 0x20e00286df0daa 0x1b9c2b084cd04c9 0x7437183f90106) (w 0x146c37280cb00d6 0x47c3db87f10db6 0x7600286df0daa 0x63c23788cb0801))))) (q (q (q (q (w 0x1fc428d86e5003a 0x7600286db0f6e 0x1b9421c816109e9 0x1b6c36f87b70a36) (w 0x284c27a406b8daa 0x1403540838872 0x1a42002c7f1003a 0x8cc076401d839a)) (q (w 0x32e0bc84c080d7 0x1cfa08fc1cd1209 0x9843b1406b80d6 0x5720b0c7650ebe) (w 0x1714080418f842e 0x15bc111c21d042e 0x14443b5424f842e 0x6ac3af42558a36))) (q (q (w 0x5bc12742658d96 0x4418a427b857a 0x5ac112417182e2 0x504472427f82ce) (w 0xa264aa86ca8503 0x15443dd88ab0f41 0xad62d48358854f 0x1d8c3988a050c4d)) (q (w 0x7e411085170d9e 0x1413082f9057a 0x16418d804285d7 0x57c11881770a52) (w 0x7f407681e3054a 0x15ec3dd8a4103f6 0x15342a88069140a 0x5043bc86570c36)))) (q (q (q (w 0x6ac06280ff026e 0x1aa436082bf0e46 0x1cd433b86f50e76 0xf4c00282f905d6) (w 0x2814314404387c6 0x14440b086d10e66 0xaf40fc82210a2e 0xa0430d40598936)) (q (w 0x195c1548a4100d2 0x6ac06280ff10ea 0x1aa436087230e86 0xbe402180590e76) (w 0x10e1f183d3000a 0x5040fc879f0c45 0x99439682bf057a 0x1417c851b0d96))) (q (q (w 0xbdc03540598086 0x1e6c2a687ef0af6 0x1b0439e872310ea 0xbe402c873b0d52) (w 0x10c1f183d3000a 0x1cf4287874280b3 0x10c02c806b84aa 0xc840278a308087)) (q (w 0x21d426a83db0802 0x1ea410b893f094e 0x14041b984130526 0x13e284846f0a0a) (w 0x20c40d18a3101d5 0x3ae43a800480b3 0x17dc3cf80590a99 0x1ad433087330c52)))))))) (q (q (q (q (q (q (q (w 0x144419e86d10eaa 0x142415e81f90442 0x45417c83e307a6 0x3ac0028043009e) (w 0x201c337896a80b3 0x7e41a980690e7e 0xa0415e8a1d0c36 0x1417c8509067a)) (q (w 0x3143a187230e6e 0x45402780590d52 0x10c1f183d3000a 0x1404190883c809f) (w 0x8940e980fd0a0a 0x142415f82bd0282 0x1402180eb00b3 0x10e027806b009e))) (q (q (w 0x14338824f0579 0x1354253404f8086 0x13c23784c90a02 0x1f841df83530eda) (w 0x3d41e385f70a9a 0x145c3f9865f0e62 0x10c43a82610ce2 0xf8c1308363000a)) (q (w 0x8ac01a404f800a 0x5ac13d81010e7e 0x200c39183e30e22 0x172075c00510ea) (w 0x19c428480eb0446 0x22942a688310fc2 0x13c38886a91006 0x1402183e310ea)))) (q (q (q (w 0x140440c884c80bb 0x13c02e846f0992 0x13e002804310ea 0x504112827f023d) (w 0x202c17b82bf057a 0x13c002804310ea 0x5ac26a8814809f 0x1314288872080bb)) (q (w 0x10c0278509057e 0xafa075c00507c6 0x3ac388811f898a 0xf8c2848043009e) (w 0xbdc3b34043800a 0x73c2f1404f86a6 0x1abc3968767018a 0x13d41c784830a36))) (q (q (w 0x202c43a83e305ee 0xbe415e821d033a 0x3ae00280431106 0x22c41c7869d1385) (w 0x1ce4405813787c6 0x201c0ef81790346 0x1eec2a785af018a 0xf8c38888a50aa2)) (q (w 0x1a444b873d0ee6 0x3ac354861b1006 0x10c44182f910ea 0x225c12a40eb800a) (w 0x7ee07580050086 0x1d0c15e821d0b91 0x1402180eb03f6 0x5cc4df876c8087))))) (q (q (q (q (w 0x1eec1df81e106a6 0x4bc2a685510fc2 0x189c07a83c700d2 0x7e428b865f0e62) (w 0x5c414082f904c2 0x21d417282bd042e 0x9841b18043000a 0x1b2a075c3e3000a)) (q (w 0x28143b385991042 0x196c3af82f700d2 0x146c405872d0c46 0xafc0a082bd03f2) (w 0xbe443a8501098e 0x8940e98059039a 0xafc0a080eb057a 0x504412800510ea))) (q (q (w 0x141f182bf01d6 0x3ae002889700b3 0x65427a80e104f1 0x7ee15e82bf033a) (w 0x15343f0804f077d 0x196c3c68069110e 0x202c3cb872d0c46 0x21d402c88830a36)) (q (w 0x209417c80eb000a 0xf8c02c888301d6 0x85c405404f800a 0x1cfc11d82f702e2) (w 0x5cc13a822b006a 0x1f8441887bb03c2 0x1a4443854d0aa2 0xaf40a081f90c36)))) (q (q (q (w 0x200c39182e5057e 0xaf201ac8750cae 0x87c1c784f5033a 0x4dc01d873902f6) (w 0x9d405c80c702b6 0xc9c0b981a304f2 0x1dcc08581e103be 0x1eec44b873d1016)) (q (w 0x221c2a785510b5e 0xfec441861b00d2 0x1c8c32b803502ca 0x19dc37b86930e22) (w 0xf8c43a804f0e6a 0x47a01ac0050086 0x259418a403b8a12 0x22843b782450476))) (q (q (w 0x1d941df808306a6 0x1b442a682a70fc2 0x198401d80f5110e 0x1a443a83c503f6) (w 0x1ccc39082810c52 0xcf412a895f0e1a 0x10c1f185170a22 0x213201dc035000a)) (q (w 0xd4c39f88c512ca 0x15343f083c9069a 0x186c0348803025e 0x1d0c43a86570502) (w 0x143c39e85f30e46 0xec3888743067a 0xf8c021803505f2 0x140a002c509000a)))))) (q (q (q (q (q (w 0x1c33a40358bf6 0x26aa006c011001a 0x460c084410cce 0x3201dc74b0125) (w 0x1a4414c400d8e4e 0x5630e80148087 0x22cc11d83fd1141 0x4841ba80b4809f)) (q (w 0xc4443340598236 0x21f2041c6670ac2 0x5ac270409380d2 0x121c237893e81d7) (w 0x46e44a815a8217 0x1cca08fc2150579 0xaf209bc6d101fe 0x7ee13c817b832a))) (q (q (w 0x1d920fec8e30b85 0xeb210fc6d10356 0x273a111c80f12ca 0x242415e4231846e) (w 0xb7c18888fc848b 0x228411b85c30892 0x9560b389f4849f 0x189a13dc21b0579)) (q (w 0x18b440a42818f3e 0x15841c284be854b 0x5ec45042e5899a 0x45c28242eb84ea) (w 0x9e40ca89dc85ef 0xc5633882bd04ee 0x1afa19bc1d30449 0x21aa1b1c64f01ea)))) (q (q (q (w 0x15ec40b40c7818e 0x9fc15e43758a9a 0xae015818886ef 0xe1645084e71355) (w 0x77a1d6c2170fc9 0x38418a43bd8f4a 0x1b3a1e2c2bf09ea 0xcbc4db43c793f6)) (q (w 0x7560ea8a0e87a7 0x2912100c1d90401 0x126403843e78912 0xfee24584bc80e3) (w 0x3aa202c509086d 0xb6c45f40eb84c2 0x11f604c89cc886f 0x94201cc4950071))) (q (q (w 0x98412a42518a12 0x11fe0a985ca84ab 0xa3a099c16d0265 0x54c415428f8812) (w 0x4e6407813882a7 0x10a008c1670021 0x7340e040438b8a 0x120e44b884c8813)) (q (w 0xa6c02987d10381 0x12b616884be894f 0x6ac13282030c41 0x13060b38718897b) (w 0x9ca162c2c50dd9 0x21a2262c105012e 0xd141a344c981e6 0xaa615484fe868f))))) (q (q (q (q (w 0x22821b5c22b06d5 0xf541f744cf8df2 0x1386299887889b7 0x277413a81e50531) (w 0x15e02b877689cf 0x216227fc5f905cd 0xce416e82e30662 0xb8427f453b8bfe)) (q (w 0x83c0be81f08a97 0xc9417d448d891a 0x15be12e85028ab3 0x136a2c1c3270b19) (w 0xb341c444db827e 0xe8427f42d185a2 0xe7624583a3073a 0x1a4227fc3f70b99))) (q (q (w 0xbcc3794587842e 0x11a602a846885e7 0x26622ccc9e909e5 0x122c2d545a98ac2) (w 0x281c0ca899e8b93 0xb9a2e5c5d70872 0x1daa2e9c74b0e06 0x1da22ebc5150a1a)) (q (w 0xefa2f1c50d0a1e 0x1de42db85e581fe 0x171a2fbc34d0be7 0x1b922e3c32f01fa) (w 0x1dc2289c50f0a26 0x146436c45d78bae 0x81437245f98e62 0x103c2b142058fd2)))) (q (q (q (w 0x4b2206c40d02d2 0xb7449945638f7a 0x146c28f86e48c3b 0x1d8c28a875e8c5b) (w 0x1cc428a872c8cdf 0x213428b897c8ce7 0x19ee10e82170ceb 0x6ac07285170e75)) (q (w 0x1c8a348c28b05f2 0x1d5a349c7310a2e 0x1bca34ec75b0a2a 0x178c2eb43a18742) (w 0x187c0bc860e8baf 0x33e50b80ce8bc7 0x144e289897b0dd5 0x187e3ab81790d5d))) (q (q (w 0xaf22e3c4870b8d 0x8742c346bd854a 0x15f6243857c8b0f 0x1dba375c0211371) (w 0x146c288876704c2 0xc642db83c08ddb 0x155409645b78cfa 0x1be630582fa8de3)) (q (w 0x12b2389c0bd0f85 0x1b1c34f44ad85a6 0x1c660bc811c8d8f 0xcfc17480670ad1) (w 0x9741c247278672 0x1d5649e84f31142 0x9d40bf847d01a1 0x95440789dd04ee))))))) (q (q (q (q (q (q (w 0x27f438b417f92ca 0x17c0a547638d4a 0x3cc097405f8102 0x30606081308103) (w 0x2c068477180d2 0x17c04247778006 0xb0c10d83b480bf 0xb0e23f81e0810b)) (q (w 0xdc412d80e30169 0xa6c02481230242 0x126081800b053a 0x1db205ac2030c19) (w 0x2502071c5170dda 0x1bc0ad41038456 0xfdc370406f80e2 0xcec24883d28243))) (q (q (w 0x8241c2460d8682 0x182c25284450cd6 0x1dfe26c85090952 0x18cc13e8285051d) (w 0x1b6c3bf862c851f 0x1fc43db85011196 0x15f420081fe8eff 0x140426c88cb0c16)) (q (w 0xefc1a9819883ff 0x8ac25985ef0b7a 0x734099829901de 0x11141fb866b0db2) (w 0x12a430584a50dc2 0x232c37386d50a12 0xf0c28084d9098e 0x1dfc0ff86e30a0a)))) (q (q (q (w 0x1fc43db86db0c5a 0x64c14785dc8267 0xbe400286e30d6e 0x73410485c7120a) (w 0xb9c3358327038e 0x129402d86e1088a 0x4cc35084a90c16 0x1b9c26384d909ae)) (q (w 0x142446585010a0a 0x1edc27c87f109d2 0x19a436e86d50dbe 0x1b6c316851b0da6) (w 0x64e28087b68267 0x12c42f885550cf9 0x1c8c1f1871106a6 0x195c39d863b07ee))) (q (q (w 0x82415b8973000a 0xb9c200873f039a 0x136426b84cd109a 0x1ce42228193098e) (w 0x12a430584a500b6 0x1cdc3db87f10a12 0x147c28e873d0dee 0x1114278405b8266)) (q (w 0x242c4a8884c8267 0xb220c9c6f711f2 0x24a0ccc23301e6 0x83c39f82f9135e) (w 0xfec25584cd0c36 0x18ec28484450266 0x71e39183e30e22 0x71c4268a110069))))) (q (q (q (q (w 0x11ec23c819307c6 0x1fc436d851d0e7a 0x64e02d84110f6e 0x13cc1cf88f90069) (w 0x11e420887f11422 0x1edc02d862d0daa 0x19aa0e3c1930a3e 0x1edc23d81c7032e)) (q (w 0x1fc4316851f00b6 0x281c09041978326 0x12ac26381950962 0x252c2d688310266) (w 0x19ac22286e30a12 0xe543f8847b038e 0x16c316846f0806 0x65c37383530f6e))) (q (q (w 0x211a090c1930a3e 0x16c434588450bea 0x21f44a4806700d2 0xfec1fb8613017a) (w 0x48417484290dc2 0x1b640cb86e70806 0x1b8c2358509072a 0x71c335844508de)) (q (w 0x18b402d87b708f6 0x64c28f86d70fe2 0x11142058633121e 0x11e436a81c70cd6) (w 0x64c316851f08f6 0x1fc43db805b0822 0x2f40e7886880b7 0x16e1f0805a8243)))) (q (q (q (w 0x4ce3db89a30a25 0x64e245805b0a15 0x65e335851f1099 0x71e30d8a050e75) (w 0x18b439e851d0db5 0x8142b0809a839f 0xfb4179813300b6 0x64c10284ef039e)) (q (w 0x26e02d82d10266 0x64c10288dd0265 0x13b4280409b8136 0x73c2458133094a) (w 0x65a0ffc09b0746 0xa3e0b7816902da 0x4cc1cf847903fd 0x26c1d1828f039e))) (q (q (w 0x1bdc28f86d483ff 0x26c1d181ff056f 0x26c42e82048137 0x146435b409b80b6) (w 0x228c29d41ff8d9e 0x207c379835d0bd6 0x234c24585ab00b6 0xb2609987f1040a)) (q (w 0x35c05c80e90c8d 0xae408983810146 0x16e42c485490b5e 0xa8c07c86050b7e) (w 0x1b9a051c5190cbe 0x105c1fb80d78bce 0x17442d7837b09d6 0x194430285bb0b72)))))) (q (q (q (q (q (w 0x28c37186e90dc2 0x17e41e783d50786 0xbd41fc830f05d2 0x17fc18684ab03f2) (w 0x4cc46986f307a2 0x1fc42d5805b103e 0x28e1ad82050916 0xfe41ad835301ad)) (q (w 0x179c3b640d78bf2 0x28c1a980d70a32 0xfe42fc83cf06b6 0x1bcc1e885ff05ea) (w 0x16c40f813311a6 0x81424587f10b56 0x216c3c581048147 0x814245805b053a))) (q (q (w 0xf5404d80a303fe 0x234c164846f09fa 0x28e10287f10266 0x15c0e081e71359) (w 0x17fc18684ab0146 0x1bcc164847b08de 0x122c2d5881f07a2 0x16c3f8820511a6)) (q (w 0x27b40e040a38266 0x35e0e68057064a 0x3e624c848b044d 0x4cc02d83d101ad) (w 0x11e419786f883ff 0x73c15b80d705ba 0x35e099805b03fe 0x15c0e789b30381)))) (q (q (q (w 0x35c0e6805b07da 0x35e051809b01f2 0x15c23c84430ab1 0xe42548835103e) (w 0x147437340f98916 0x13dc05141ff8ece 0x1b5c1a986d88547 0x1c6c1a9872c8573)) (q (w 0xae615c851d0593 0x6341c080190a55 0xc6c2e885b3083a 0x12c42ef85ed0bde) (w 0x1cb43af875707ee 0x1c6c33f87010e92 0x17b424e8a268033 0x1b841fb84b10b9a))) (q (q (w 0xae400c851d0dc6 0x1f9c0ff82a3098e 0x25bc0ac82fd010e 0xc94174889505f6) (w 0x13a440f80570bfe 0xfb41e883c30346 0x28c06b80f9039e 0x15e099805b0136)) (q (w 0x19c24e89370675 0x174442281df08a6 0x21e2f885ed0ada 0xc6404388a90961) (w 0x1b8436c83f70bbe 0xf0c0d186e30dca 0xbe402d81cf07da 0xba400c40878932))))) (q (q (w 0xefc03380f70676 0x17bc2b685bd03be 0x13cc26384b10be2 0xbf41fb85df0632) (w 0x1cb43af865b0eae 0xae4043851d0ba6 0xf541e181a309d2 0x16c1f683d1079e)) (w 0x126417c8133039e 0x33 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,123160269013145),(3,1026919682631073927),(6,98967590600794),(8,9335174024610325127337),(10,810742502202146832),(12,338961119141203577818047597662800318455856),(14,1026919682966642856),(15,7342524800849396482188),(17,12282093703),(18,1071983720074961031),(21,1035937327380496551),(25,76171514087164425658622131),(26,9335174031759701098648),(28,136905372786864),(29,1080962878159519856),(33,1026923531458674856),(36,990911227583766667),(39,75264598447077018861682856),(40,71939572769261120933920907),(42,111612980969628),(43,71939720379243606402490512),(44,54407565547911714012545164),(45,1827008),(46,1139544312495554741),(47,554655172533224985609106473096),(50,918845935957803149),(53,16913400032),(54,117660227911766),(55,58639506973911307412193423),(56,96218677297287),(62,589329584920792334981152489639),(64,157234122432526),(65,1139547611231805608),(66,73147133340640018621931634),(71,127242468005662085500534803),(73,34759975017706603029930001),(77,1761472),(79,134156727574675),(81,16644767936),(85,27203930336646697224339496),(88,132506654679185),(90,1360149213027319825),(91,9335174031210079502548),(96,216198623455789070),(99,100617461899411),(101,108203104088588605979025455),(103,67103352950441142543343768),(107,8634049109580578119824),(111,873798942822842502),(113,133053859905633),(114,9150639005139001606187),(117,1139543762806513837),(118,11585037213481465954351),(124,626472924403058037666044313771),(125,14351864159359312551942),(126,1071985917487882413),(128,1053945129088696492),(129,54103673620294405932638230),(131,12483526811),(132,131404524945454),(133,76473450479738993033724076),(138,1085496715900305582),(141,71939277531272952306352266),(142,16624574905800796888285198),(143,12953428113),(144,4243161012903637893145),(146,139102986313901),(147,767614100285683728870908674075),(148,4464359791306752598030),(153,2064576),(154,117659958722583),(155,138550948364315),(156,76171514204273412018692263),(166,139104060285131),(169,2028404386284037923462673126735878),(170,194621209395299),(171,1139547611097522381),(173,873796743799586950),(174,124806650757288),(175,14905419600110310195234),(176,8633945489401927565418),(177,873797843311214726),(184,1026921332435419304),(189,12953395367),(191,616567288468500581928517689496),(194,9187577558970112794774),(195,8523413693779313803398),(196,1035923583082487942),(199,8892353066758370107560),(201,1974464),(203,1008911881728262312),(204,4243142982560129671197),(205,1121529913046163637),(207,626469599635666149152424263874),(215,2150183021712667094620374800023562),(221,1062978716488294539),(223,626472923923402159351607599249),(224,1053937981860438154),(225,1053944578930204810),(226,39216972464638030314626379749688213642),(227,579423643544551076710890995759),(228,136905507012789),(231,16107962560),(234,138554573168781),(253,106115154387094),(254,9298280542513306984598),(255,133057014661234),(256,1080969473349263407),(258,16644964544),(262,8781474434036165386382),(268,130857454854339),(271,9298212957725321977899),(273,616566985831122729758635704488),(275,1080969475564880016),(276,2028466291749516060052333485178886),(278,75264044999740252650471581),(280,1053945129424298158),(290,8412584595156257628305),(291,1071980420131242144),(292,1089998668676251814),(293,1089973376620331187),(294,1089971177462849682),(295,5111783787408652625982783657197736),(296,8228121655819296432294),(298,1121529364297031849),(304,139104932995265),(306,8855491099955487432747),(307,9335174031211019157681),(308,1139543212648317098),(317,12953395345),(319,1080963428250927248),(320,614061785242683180695452770346),(321,1139547611030438069),(324,8855274904080005603375),(326,963849490866233359),(327,15369765056),(329,139104396075184),(335,102816619511955),(336,86747326887357031236419598),(338,1139544862251368625),(339,10589300351865197027342),(340,1414199006430904349),(346,14352080346988189212690),(347,15033983168),(348,1080981571198935123),(349,4125806661722910743014263376384913609589063714),(353,50180385245266858240042181398203031566),(354,188030850195478),(355,1486237360156401674),(356,1080981566031528019),(357,1139547611231772903),(363,14794739153262386675778),(370,1139547611231699095),(373,1035934029449674926),(375,289708195511483171289151627270),(376,1468229558448218118),(379,1139540458902626459),(380,1425454),(381,71939572769261120866812098),(394,9334921798841735151766),(398,891425031574052344718489354278),(399,1486246156249423882),(402,128656552321162),(411,8855504605810728960144),(413,13557612686),(414,16913465568),(419,14942371661443848749073),(423,9187505493132019597506),(428,12470512451469814947858),(429,14362869846),(433,102265050841115),(437,9298276039463032750131),(442,86745039725285669549088794),(443,1080970025589129360),(449,1121530463943221474),(450,73148498426729119549341864),(457,1117015867252736089),(461,12953444525),(462,626470506145563418837789630658),(463,9187505488733838868674),(464,76472970819354333613318338),(466,136905439764681),(469,9335079445720152416409),(470,132506923311277),(474,1089970077414260850),(478,216198623455821838),(482,626472924070831977511016300697),(483,136354475753530),(484,1558314196654506013),(485,1117024658647875681),(489,128657693171867),(491,9335079443521531822237),(499,132506654941360),(505,42041724016742633879945728562673844427),(508,15705358563),(509,136905372278929),(511,1135041812513890484),(512,16242229475),(513,16242262243),(514,1004403334030155911),(516,1053939631262097546),(518,1071983720276607150),(531,1040456322049695886),(535,586850075887736166076705276042),(539,1058472371169181901),(548,1080992019110232232),(549,9150670557825929183400),(560,1080943082922696719),(563,1090000867967975594),(564,8781708649255543324828),(566,15101264032),(569,1085496717980688557),(574,12550594707),(575,247607957310063223079140941863),(576,1080994218401956012),(577,8892339555959487955040),(578,1135039063399170220),(582,1085468127255675049),(595,8633945524040436662443),(598,16376553667),(606,594281947880267333963476230187),(608,1135044011536818345),(610,6752310062981303197834),(612,1288077326143430681),(613,2170465435547780508135207559380998),(615,1035928531555983534),(617,136903694819497),(621,1139534415682609309),(623,74962440810706743259365588),(624,1932094271880814609),(625,76473708765688922161709233),(626,9298262511619103187123),(627,68915671624573480663875752),(631,16711983320),(639,35063092001903540909523014),(656,14905527723889326293056),(657,14351864145614343323654),(658,12953428139),(659,126033542186047456325828627),(660,14942159955973048975366),(662,15089887040847405711394),(663,3449143),(664,211692274780913678),(665,3514655),(666,3547451),(668,14315123789751604543522),(670,14794739135668052885538),(672,2351385),(673,3449113),(674,3514649),(675,3416349),(677,5132063720829920483788770443329730),(681,136905573982361),(682,3547423),(683,33853612730416107618893890),(685,14757953771299649880128),(686,16175128801),(687,3187015),(688,139104933011672),(689,252231818252861462),(692,396364600662237198),(694,3547439),(695,139102986346675),(696,16624574910307145563291670),(699,3547447),(700,963869287847886934),(701,3416379),(705,3122383375952297372136621685297776514333548554),(707,8892357570357997478059),(709,3252579),(710,3122240455364105195389349438561857214248787978),(711,3252563),(712,14647165200672710262850),(713,3318091),(714,14942313105852063088706),(715,3318097),(716,623997044361407791259945992392),(717,3187019),(719,1080944184179867760),(721,76473081513331774044299458),(723,1116972981198831736),(724,9187573044927339765916),(725,16175186149),(727,3449175),(729,3514711),(731,61356379956227389966729241),(734,3514715),(736,15503909006),(737,1135044011537268916),(738,1026919683100868776),(740,1974501),(741,75264524673637914204618926),(743,3449191),(744,3481959),(745,1080980472493310064),(747,16913465584),(749,2973999),(753,8486322008206566809616),(754,1558296054712647739),(756,287236849347309189185243791398),(757,132506990731465),(761,414381199000559638),(763,950310105017442326),(765,9187577550176570228888),(766,3416445),(767,1071985369074467014),(768,136904768757975),(769,1892574),(770,12765561280206010277917),(773,136905372827879),(774,999920626599944334),(782,123160135016604),(783,8855473083357954695207),(791,117659959230487),(805,74055672631994578025996458),(817,3039519),(818,819754099772031030),(819,139104933011688),(821,864790096045736000),(822,106115422855322),(823,136355549888618),(824,2072805),(825,16644964442),(826,1117015864971198632),(828,1008886590141939808),(829,9150670551228389687473),(830,1288079527045734425),(832,1080987068085485585),(833,1139543211775828169),(834,139104395952333),(835,1135006073687965820),(836,819750799357165583),(838,100067437764751),(840,9150639026029722034219),(841,16644833370),(842,1103507265045233832),(845,1949911),(846,136355549855846),(862,1139544862251368641),(867,569508639837186475852587991087),(885,8781474434036232544391),(886,1121529361075159137),(888,29058351126),(889,9335079445721964413122),(893,1892577),(905,396364600662245401),(908,31131869222130632009891854),(915,8781650089259603517465),(938,616567288468509585279213224104),(945,569517102317626487904107937806),(952,216198623455789073),(953,8264925050529462878257),(954,2941231),(955,117657945956491),(956,157236270161942),(957,783720353071489158),(958,12550815771),(962,130857723322563),(963,130856782487623),(964,15503909066),(966,131951865233435),(967,1058448728514674830),(968,11142297321521979711530),(969,1139544862318518449),(970,133603213631658),(973,1288079527045980215),(977,1071953480082833547),(979,157233853964302),(980,139104396075240),(981,136904768675993),(982,1139543211842601133),(983,9335137999664885547210),(985,2580767),(986,138550679707702),(988,75264524628593670654361794),(989,3481903),(991,16980418780),(993,396364600662245398),(996,106114617548960),(997,1121529912374952103),(999,15973753047),(1000,106115422896301),(1001,12550815883),(1002,1818799),(1003,16174817455),(1007,1949921),(1008,3416411),(1009,9298280537558256320614),(1011,1139547611231748312),(1015,16644833393),(1016,16644833472),(1017,136354475720758),(1018,2941271),(1019,15101075609),(1020,133603213615274),(1021,1035947225669755014),(1022,16175079639),(1023,130857387450534),(1024,8634085096041432768608),(1026,136354878718054),(1027,216198623187353614),(1029,16644964576),(1030,102816619602090),(1031,2040037),(1033,1085498366644265136),(1034,1139544862251368620),(1038,130856313274503),(1039,15973728451),(1040,12550750259),(1041,12549775403),(1043,122057535971463),(1046,136905372827849),(1048,3416435),(1050,16175136944),(1053,693617570573901875),(1055,16980344949),(1057,1117027414004408500),(1058,3481963),(1060,11585073225236054728730),(1061,3416427),(1062,1008905284121591904),(1063,16980476021),(1064,139104932823253),(1065,589330189346790657343809478856),(1066,127008023068814),(1067,1026942225639629000),(1069,12550750355),(1070,1974494),(1071,134702725243050),(1072,8412692695292619317442),(1073,16712106089),(1074,76473450479740094625972418),(1075,131407277523112),(1076,157236001456153),(1079,1013431976714576017),(1080,252231819058135054),(1081,1085497268072095913),(1082,12953297049),(1083,157234122432534),(1085,23018520590),(1086,4243161012903637884942),(1090,1035925232752582790),(1091,157236269916174),(1092,589330189346790657343809454274),(1093,1925342),(1094,623997044361407791259610415304),(1096,1013431976445812881),(1097,1121530463741853863),(1099,16174817449),(1100,1950088878576943126),(1102,136905574064343),(1103,136904298954967),(1104,1035928531555958952),(1105,1925345),(1107,1067476821644869837),(1109,1581105),(1110,8781523980229606236330),(1111,15772475614),(1114,1396163716999209010),(1117,1139547611231781084),(1120,581901340111485295569820778690),(1124,1558296054712582203),(1125,139104933011692),(1126,16175161566),(1127,139104932831445),(1128,123709958037664),(1129,15101296856),(1131,127008761372838),(1132,12282380423),(1133,544983389170769934),(1134,139104932790485),(1135,8892402629447505019053),(1136,1085498367650832529),(1137,1121523862846480534),(1139,1139543212648243401),(1140,102815746990219),(1141,8633918497494803005611),(1142,9298240007917838819515),(1143,129205167038618),(1144,133603213631623),(1145,132506923630797),(1148,9187505488733100589209),(1151,139104932921525),(1152,139103993299117),(1153,139104932823221),(1154,1089973926376145066),(1155,73148830697834615089316020),(1156,68915893003520062491336849),(1157,136905372663977),(1158,1103514961828012178),(1161,8929237560353267286214),(1162,132504104345705),(1163,157233853972505),(1164,1121529911972421813),(1166,8966153550553756868782),(1168,8781686129060396843210),(1170,136903694917813),(1172,139104597401773),(1174,136903694819527),(1175,133055404237001),(1176,1071985919098863755),(1178,157236001693710),(1180,819750800968704143),(1181,12953297041),(1182,136905372786904),(1183,71939794188743396533059756),(1184,34760233285634986286137366),(1185,873796744135131270),(1186,71939498851661743459262606),(1187,9187491977930661314694),(1188,12618090910408166268950),(1189,12618090910408166268998),(1190,76473745654672369502593229),(1191,8634085135073625366571),(1192,139104932790453),(1195,111829918476942290041921591),(1196,76473745596118427655225504),(1197,132507057856705),(1198,252231819058159630),(1199,1876088),(1200,139104530170037),(1201,139104530301109),(1202,16174817453),(1203,15973785712),(1204,9039913525041905909856),(1207,1049465171377447046),(1208,1139547611231772898),(1210,8486511180284925698087),(1212,1080966175620202523),(1214,1116991675178483832),(1215,564559297937638673671957897362),(1216,837768498281513018),(1218,1139547061408858292),(1219,1085464278964977830),(1220,121510397894802),(1222,1058473471284658342),(1226,76473561182699992212930731),(1227,8781708649256550097071),(1228,138553297805468),(1229,1013431976446140561),(1232,139104597450987),(1233,1974497),(1237,1089973376687440038),(1239,1044958273214808153),(1240,10469466139),(1242,1080994218401956011),(1246,1843375),(1248,76171182144862937689759914),(1249,103372086810106440578695190),(1250,9298249001915302977622),(1252,8265136729060617158800),(1253,102815746875531),(1254,102816283811987),(1258,1974487),(1259,15101075601),(1260,129758144512170),(1261,8633913996085943459883),(1262,8412557571359201657000),(1263,8412526040113757872262),(1264,106114617532583),(1265,7121285486199667286183),(1266,12953444521),(1267,12618090910408166268953),(1269,8781686130709664284874),(1271,8412557571358731862166),(1272,8523422685585472848022),(1274,9298280542513910939817),(1275,1085498367583723689),(1277,123157785550906),(1278,3800277003555106373646),(1280,3800277003555106373649),(1281,9150620988537844391975),(1282,3948013091778749390865),(1285,1396163716999208998),(1286,1288061932712206361),(1288,134705208361141),(1292,1288152645173207062),(1293,106114483224721),(1295,123160268374102),(1297,102816284008587),(1300,136905574195431),(1302,122060152815702),(1305,136353804165206),(1306,127007955091542),(1307,117659489009750),(1308,136904701575369),(1310,1008923971859169297),(1311,15101075613),(1317,131955757334593),(1318,123159664312385),(1323,139104933011676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1639705,get4 s1639705 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1639705 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80400c80b703fd 0xfe402b849905f2 0x3e40e783ed079e 0x16c04d80a301ae) (w 0x168c2ff40198266 0x6424a84ef103e 0x3e40e783ed07a2 0x26c099805b01ae)) (q (w 0x73c45180198146 0xb9c305843680af 0x16c46e8087905a 0x11bc3c2809b0146) (w 0x64248813300ae 0x6424880570b56 0x11e422188888033 0xa4c2548039106a))) (q (q (w 0x13d201cc48b103e 0x141409940578946 0x9a4192832f01af 0x182c17d840100a2) (w 0xe42b08057105a 0x4cc02d848b103e 0xe600c80a30136 0x114025896f0675)) (q (w 0x75c0e286fb0006 0xf4427984f509fa 0x182022c3ed07aa 0x13cc27e81d7008e) (w 0x26c1138045053a 0xfb41ea83d10032 0x28c01c81cf00b6 0x24b437940458266)))) (q (q (q (w 0x11424c881f0bfe 0x16c0e783ed07a2 0x4cc051816d0072 0x1bcc51c8400808b) (w 0x124423b881f08c6 0xfb400c816d008a 0x158402d8039039e 0x19aa00cc1330146)) (q (w 0x174a022c03b0a3a 0x1bca025c51d09a6 0x5a402586d509a6 0xf441e78019008a) (w 0x73c1f681330146 0x28c4a8803900b6 0xebc0e740198266 0x16c42e8039840a))) (q (q (w 0xdbc28140458032 0x6434282e70097 0x4cc245881f0de6 0x1fc402d85c9008a) (w 0x28e115829480af 0x207c17d815705cd 0x28a207bc48b0752 0x182c23c82e706de)) (q (w 0xadc24582fb01f3 0x1142e4805701ee 0x16c099809b0032 0x3de049863a80af) (w 0x147436f86d505cd 0x1fd41be41598ba6 0x5a60bc80bf0832 0x9e413a80b90205))))) (q (q (q (q (w 0x13c421a81690d42 0xd4c37082051126 0x17bc2d989e68207 0xfdc08184c70962) (w 0xfe405b81ff06a6 0x230437081090dc6 0x4cc171838f1242 0xea40ac82db00b6)) (q (w 0x1b6404d86d7008a 0x73c1d9851d0c66 0x40e02b82050032 0x40c084c4950e4d) (w 0x26c28e86d70c66 0x6402d83b3071e 0x40e02b81cf040a 0x5e411582770d5d))) (q (q (w 0x1744418841d096e 0x252c01485b10b5a 0x1d5c1c782e90ff6 0x21f20b4c71b06a6) (w 0xfdc0b4833b00ce 0x1d7c17c80b703fe 0x23043ab849907f2 0x1cb432181091242)) (q (w 0xb8c16d81030e36 0x73c1d483b302b2 0x4cc02d8057040a 0x11400c838f0136) (w 0x564198814c80af 0x122c10281cf0752 0x15c02280190266 0x4262a588528207)))) (q (q (q (w 0xea40e7414d840a 0xc844328159040a 0xb3c02280190266 0x1274228416980ae) (w 0x174442282e9082e 0xdf403385b10682 0xd4c1fb80bd10fa 0x18cc19888bb03fe)) (q (w 0x73c37283b3069e 0xc641c7813300b6 0x26c36b8103059e 0x15c42b86e10db2) (w 0x5a437180450032 0x2534192418d8dbe 0x4cc02d81c580a2 0x15c42b809b0206))) (q (q (w 0x1b7c0b480450032 0x1b7c0b4814d031a 0x11404d813300b6 0x5360818057059e) (w 0x8143a881690211 0x11404d813300b6 0x14640818057059e 0x213c2584109829a)) (q (w 0x2f44a485ad1062 0x1d7c0ff835307ee 0x1c6c39687570c86 0xd3c19888bb1346) (w 0x26c099885702d2 0x15c1678045071e 0x641d9814d0a3a 0x147408189670212)))))) (q (q (q (q (q (w 0x5a40e2414d829a 0x5340e7828f10ae 0x4cc02d81030212 0x15c02280190136) (w 0x73c14780f88207 0x11400c81330fe2 0x660818057059e 0x11632d851d0ca1)) (q (w 0x15e36c851d0e59 0x6608186fb0031 0x3e6321851d0c65 0x1b5a081c0f500ad) (w 0x21f40ff41099496 0xcc403380571176 0x1c4c17483390682 0x11407c81030212))) (q (q (w 0x4cc1d1834f02ae 0x50c09e83ed071e 0x125440f801907de 0x1ec2e0414d80b6) (w 0xb8423c844b0772 0xd02058c0b105ba 0xf9c185807b80f6 0x2c4025849505ce)) (q (w 0x125440f814d040a 0x50c1f681330f7e 0x12e00c805b07de 0xb8402888650649) (w 0x207c1ce89eb05be 0x81424581330f7e 0x146025805b07da 0xee4185807b1025)))) (q (q (q (w 0x122c40f839d00a2 0xfb409987bf040a 0x6402d83ef0286 0x207c1a740518096) (w 0x7fa03dc48b129a 0x4cc02b80b706a6 0x153c2d7837d0212 0x40c05e886907f2)) (q (w 0x11407c8109086e 0xebc1d4807b02b2 0x50c02580510746 0xfb41f7838f027a) (w 0x4cc3df801900b6 0xe7c1f989208097 0x11e415b87bf00b6 0x65c5088a2908de))) (q (q (w 0x4cc24580d708f6 0x1fc400c81cf07f6 0x65c50884f30096 0x73c1fd80d708f6) (w 0x4cc00c804b0fe2 0x1460c981ce8097 0xefc15c856103fd 0x424434854d0fc2)) (q (w 0x15c10283c30266 0x224407a809b01f2 0x56402280570072 0xf3c1e883d50326) (w 0x4cc02d804b00a2 0x8cc2f440198032 0x122410c403982f2 0x107c1fc40458872))))) (q (q (q (q (w 0x1461fb80388097 0x94202bc1a304d1 0x25140fa405b82fa 0x139c15e407b8a12) (w 0x26e0b7839b13ca 0x4ba058c0f5122d 0x81c45640b7851a 0x141db40d78362)) (q (w 0x205428787208207 0xff4268816b0936 0x28d2084c06d0336 0xaf410d86170692) (w 0x133435e41338032 0x4f624d850f0e42 0xb2c0da89c10579 0x1b409e83fd091e))) (q (q (w 0x42409985790936 0x145438f41098032 0x129c14c41098212 0x18dc143895d0456) (w 0x4ce036871f0d4a 0x1c4209ec1450009 0x275c14641438a36 0x146c38880190d1e)) (q (w 0x50e4eb8142829b 0x221c38741578032 0x5e40f0856b0a66 0x55c30b8203029a) (w 0x1b5a0acc6a50d1e 0x56432988750a3a 0x80c20a87630c5e 0x53434781570c2e)))) (q (q (q (w 0x18bc0a28a3c829b 0xafc48281a30182 0xa3410182bd04fe 0x424347849b0c2e) (w 0x50c0a6871700da 0x286050824c8213 0x29320a1c14d1459 0x42436b814307c2)) (q (w 0x42428d8a368213 0x50e42f85008213 0x28a20a6c2610031 0x1f5c00c415790be) (w 0x5a6084871b02b3 0x1bcc45780050291 0x88414d81170bd6 0xafc4c282bd04ba))) (q (q (w 0x6413085050a02 0x1c54377806d08de 0x42438d840302d2 0x182c519418d8802) (w 0x1c8420081090e36 0x155405b4193831a 0x1c7c4e284b30be2 0x28a4077822b0442)) (q (w 0xa7414c885f057a 0x1c74084871b08ba 0x10041fa81690d1e 0x64c036818d0806) (w 0x11744398578816f 0x1c6c05b8905036a 0x1b420184010212 0x28a41ff893c816f))))))) (q (q (q (q (q (q (w 0x2de05b8018831b 0x64e216868d0681 0x65e28889a30e21 0x18bc09980570ee1) (w 0x275c0fc8617051a 0x5a434787f7057a 0x1c7c28b8711016e 0x1c6c0cb872104c2)) (q (w 0x15e202bc0190212 0x2de084871b112e 0x4ce08489650e35 0x140c261809f1311) (w 0x2dc04fc23f09aa 0x6403680570266 0x15c0cb872080af 0x202a02bc1090e36))) (q (q (w 0x1b600c85d709b6 0x36a05bc329058d 0x22c044812d0a82 0x98435a408b86b2) (w 0x1bcc1f583168213 0x5a624c86968267 0x65e0a3862300d2 0x175c19a83b3003d)) (q (w 0x1c0c18586f305ce 0x286c032401f8e96 0xd3c189806d00fe 0x7c19d832f10ae) (w 0x126434b80690c46 0xfbc033874b0e06 0x640cb88d107e2 0x175a00fc7df0a12)))) (q (q (q (w 0x1d2c38183d5045a 0xe842eb406587de 0x6d63a587030746 0xbb4194831b0451) (w 0x1d5c3af83c1077e 0x153424a84910fc2 0x1d2433f867d0ad2 0x1cb41c783c3003e)) (q (w 0x190c17e81b50e36 0x1bcc032865b0762 0xfc43a5870307de 0x19432d80f50a12) (w 0x148a07ac5090e5a 0x168418d835505da 0xf041df87570ebe 0x1f8424a84910696))) (q (q (w 0x19f42b4854d05fe 0xc9c1d986430f1a 0x1c6c07a83dd0bae 0x19432d872d036a) (w 0xfc446883c3071e 0x19fc380850907de 0x15a207ac73d003e 0xd3c321824705d2)) (q (w 0xe3c3a587030766 0x190c2db8338838b 0x175c37983ab0616 0x1cb43c6871b038a) (w 0x1941e181b50cb6 0x1c0c1f083ef07e2 0xf02032c0190e96 0x6d61e1872d0f1a))))) (q (q (q (q (w 0x62032c01f00c9 0x3d403241c5857e 0xe642ab40658e7a 0x1da43a48701060a) (w 0x19400c81450c86 0x1cb207ac3290e7a 0xef20e7c75f0636 0x1e340b481ff9156)) (q (w 0x641f0850b027e 0x80639e8065003e 0x210c09487950d5d 0x1da414c885f0456) (w 0x124413281688253 0xfb40d185030252 0x15343f08129836a 0x514321878d025e))) (q (q (w 0x78434b4169827e 0x7b60fc817303da 0x124c4bf825d0549 0x81600c874b0e06) (w 0x1a5c132891d09c5 0x26410283770922 0xaf42eb827504f2 0x3d42c640998032)) (q (w 0x19fc38082870176 0x153c2a1865b0e92 0x5a4194878d025e 0x1da41f0850b0402) (w 0x51c31181450c86 0x7c03285d7027e 0xaf207ac73d0032 0x192c494416983da)))) (q (q (q (w 0x5a404c41ed88ee 0x15443dd80f50d5e 0x142c3c6812f0402 0x51c09f801f07c2) (w 0x1254032873d0032 0x26639e83e10a16 0x80404c80410251 0x1e34097854d0fc2)) (q (w 0x7c2eb83e10a16 0x1940a28643027e 0x442020c0190e7a 0x1cb204cc0a706c2) (w 0xbfc2b440f58782 0xd3c4694129860a 0x1d2c381832702d3 0xdf403b80988403))) (q (q (w 0x1654053839101b2 0x1c6c05e81290402 0x1c0429081b5113e 0x51c31182b30e92) (w 0x514321813f0cb6 0x1f842a3804109d2 0x153c2d785430a9a 0x64032801f025e)) (q (w 0xe4406c41b58e7a 0xf3407a4201817a 0x15343f0813f0cb6 0x81600c801f025e) (w 0x8143a487010aad 0x6d639e8065036a 0x1c6c44f83c301e9 0x4bc2a687e10252)))))) (q (q (q (q (q (w 0x6d419680f4840b 0x4bc2a687e1040a 0x1940a28643003e 0x3d602080190e7a) (w 0x164401680a70401 0xb62d085a50a46 0x6d615582ad0a71 0x19409f878d01e9)) (q (w 0x1e3207ac73d0032 0x6439e8065027e 0xebc09f85a88403 0x8161d783ed0032) (w 0x13e41a882d70ab5 0x1d9c3968999077e 0xacc3a48701040a 0x3d419484e9027e))) (q (q (w 0x804097854d0fc2 0xbf400c8065003e 0x1041d783ed0786 0x81639e83e10e7a) (w 0xb429083550791 0xacc094834b0b2e 0x1dc06c402d8032 0x1de053809906be)) (q (w 0x29427d82b50369 0x163406c844f0316 0xc14184841b082e 0x2e403b8557060e) (w 0x12bc1c4838b05d2 0xefc3b58599069a 0x22741e186f3098e 0xb438d889f0746)))) (q (q (q (w 0x1d5c1f080b7063e 0x1c0c3a4867f0e02 0x196c0a386230e96 0x13a40a28643027e) (w 0x151c07a83290082 0x150c2a685fd0fc2 0x804097854f0b9e 0x1cf400c8065003e)) (q (w 0x1e2438d4077840a 0xb438d40998252 0x19fc38080b70f12 0x196c0a386230e92) (w 0x13a40a28643027e 0x3d419483190082 0x153c2a1854d0fc2 0x19400f8201025e))) (q (q (w 0xb603b873d0032 0x51432180990695 0x7c07a83290632 0x166c2d0873d00ca) (w 0x62c0da40778032 0xefc227808b09f6 0x131c257872d02aa 0xe8c44e83c30b32)) (q (w 0x106c20b871b113e 0xc1c18282ff0252 0x1d5c1a582fd05aa 0x14842d084f900ee) (w 0x164c2cd858b0b1e 0xacc3a4867f0b3a 0x514321813f0cb6 0x3d4194804109d2))))) (q (q (q (q (w 0x173c2a685fd0fc2 0x7c100812f0a9e 0x7e39e801900ca 0xb41f0888b039d) (w 0x7e07a873d003e 0xa644ee839b0031 0x27ba016c17d0e96 0x5f43a5802d0362)) (q (w 0x1064f0829e805b 0x62016c02d04f1 0x1c0c02681ef12fe 0x13614e82990e96) (w 0x250c2cf804104e9 0x2772020c02d0e06 0x104013827513ca 0x64016874b0736))) (q (q (w 0x6dc005804c8083 0x13613a82370082 0xb41388a230081 0xa1c313402d809a) (w 0x1ecc15440418c0e 0xc60c88030809b 0x19628789a30ecd 0x1de14e84090579)) (q (w 0x22e10b821d0769 0x201a04cc0690779 0x12440cf40b780d2 0x1ce4e5807281b3) (w 0xaf41cd81cd1212 0x203c01082370b8a 0x24243bd807281eb 0x2794010880f057a)))) (q (q (q (w 0x1ce00c802181ea 0x112416f83110065 0xce11b82430b86 0x12344c382090b89) (w 0x124c4cb40f5846e 0xb3c166833a8253 0x1ce120815b00e6 0xeda0aac2550445)) (q (w 0x1874282415b87c2 0x18c4da814f00b2 0xdbc0ad82dd075e 0x83c27a84f10b86) (w 0xa5c0d8820d033a 0x101403d86eb003a 0x8dc12082430f1e 0x334064802304e2))) (q (q (w 0x166407850900e6 0x186c03dc51b0c45 0xb2425a414f80d2 0x16bc4e186ed0a36) (w 0x4c42a6854f1062 0x56e17c8261029e 0x62e263838f0032 0x6840c5821b0031)) (q (w 0x52a0c5c31109e2 0xa74282807f022e 0x17c00e81d303a2 0x52202fc237048a) (w 0xaf415f833705ee 0x6403fc2610cda 0x62c02fc00700be 0x90c11583110b86)))))))) (q (q (q (q (q (q (q (w 0x33401182710172 0x32402c880f0036 0x17a0a5c23700e6 0x13cc27a84e5088e) (w 0x203c00d80230296 0x1cc06482df00b2 0x1ce202fc3e1046e 0x67419b414b9002)) (q (w 0x45c0ad8505135e 0x24241528105098e 0x1ac15e8077057e 0x904115801902fe) (w 0x1cc06680c90172 0x90c1f08059101e 0x364467885080b3 0x6206cc401101e))) (q (q (w 0x1d0c28d876b02fe 0x32402f800901b2 0x1cc066824300b2 0x11cc00340d987c2) (w 0x13e42e1806b088a 0xf8411b805901b2 0x90c0398401101e 0x23bc1eb810480b3)) (q (w 0x250439140d99202 0x1aa0adc73f0e22 0x100c0ae843901b2 0x16421982490882) (w 0x1424407805f07c2 0x9c411b82410486 0x16603980290012 0xcc41db85051119)))) (q (q (q (w 0xc9416e82e1065e 0x1254445848b0676 0xa402c80c90a16 0x90c0398023019a) (w 0x3264bf82bc80bf 0x74282819d0265 0x142c14e807708b2 0x1304336800680ef)) (q (w 0xafc09f810500ee 0x90412180c9057a 0xa400d8009046e 0x17c407805900e6) (w 0x26f417c40078032 0x6e0db80f48013 0xa61cf88f901a1 0x6202cc00510b9))) (q (q (w 0x8dc0a6818d02aa 0x1c407801b0486 0x52c0ad401b84e2 0xf64024405f8e7e) (w 0x1ce1f089588093 0x235c42a83230805 0x34409e860280ef 0xaf40ce803300ee)) (q (w 0xc12185c3057e 0x203c01080c90036 0x8dc1388007001e 0x219c28540218482) (w 0x38409e861d09ea 0x23a419b81490a0a 0xafc15e880f003a 0xa40248148803b))))) (q (q (q (q (w 0x5940ce84f5078a 0x203c0078003003a 0x1bca00ec2bf057a 0x1fdc1f680d1074a) (w 0x242400e83e1128e 0x90c0648021057a 0x3c00182370482 0x1e407801b000e)) (q (w 0x27c409c400f8032 0x90c2e289f504f2 0x1aa00dc00f046e 0x1fc4c2401d92ca) (w 0x90c15e81d31212 0x140b68165046e 0x202a00ec01d0736 0x171444b8315000e))) (q (q (w 0x1e00e82370ce2 0x257c00d4021867a 0x74003802109d2 0x26c0be8170800f) (w 0x58c02288ec803b 0x203411881bd08fa 0x7428481710312 0xbaa010c4e912be)) (q (w 0x9dc46c80210302 0x13a44af87d1003a 0x19e2010c00704ea 0x1f4c23e859f0a36) (w 0x9dc46c802104c2 0x145c2d34021800e 0x843e9847d0cf2 0x1e00388d904ee)))) (q (q (q (w 0x70a010c20b00b5 0x1e8c0f882510f0a 0xa6284820b02fa 0x24412f84fd085d) (w 0x31c13b8149012e 0xf2a024c0df0472 0x145c15e87d70422 0x1b44040866080b7)) (q (w 0x1fe299808080ef 0x1fba04dc7ad0679 0x1cf4035850109b2 0xe6c014884d0fae) (w 0x25440354029800e 0x213407085150e82 0x1cf41cd86f70042 0x7541998122818f))) (q (q (w 0x1240568097090a 0x1263bb814901a2 0x1c446c81a30145 0x31c02440718306) (w 0x3fc03883e30052 0x28642a6857b0e46 0x1bdc010884d0172 0x1f5c00386c10736)) (q (w 0xa410882bc8053 0x1cf40c287ee8053 0xa413b87d704ba 0x1bdc010884d057e) (w 0x61402d40218736 0x8413b87d704ba 0x8602d80208053 0xd2024c21300d5)))))) (q (q (q (q (q (w 0x254426c838701c2 0xaf401480210092 0x203c0b84029857e 0x844f280290736) (w 0xaf410e806a8043 0xa6274895f02e2 0x440ca82671355 0x5c40148261057a)) (q (w 0x46274895f000e 0xa63bc80bd143d 0x23241e1850500d5 0x3f42a683190fc2) (w 0x18ec28481c70052 0x1b040e981f9000a 0x854003802105f2 0xa63918011057a))) (q (q (w 0xd630d8773016d 0xa600889650051 0x15aa024c9650021 0x5cc0f0872d09c2) (w 0x232c31189ab00d2 0xaf40fc81d3042a 0x146c024806b0d96 0x1c01082f90052)) (q (w 0xa640580118022 0xa2024c2210579 0x85c04d405b8906 0xa4008805b00e3) (w 0x1c444b817080b7 0xa402d85170ea2 0x39414040118022 0xbe428b86cf0e62)))) (q (q (q (w 0x1b040e387228053 0x9840fc82210052 0x17a014c2f9057a 0x22841c7822b0476) (w 0x2f419e8a2909e6 0x1431d89690e22 0x4401483e302ce 0x18a202dc0070042)) (q (w 0x21a415380690092 0x1b443248721026e 0x16c28b851102c2 0x1417c83e30052) (w 0xa6003849b0042 0x100413a842309bd 0x268426a825d09ba 0x440b582610216))) (q (q (w 0x24fa02dc0070042 0x238c23884390802 0x14243aa8387073e 0x4540b7816b02ce) (w 0x13e0b3804e80bf 0x17c1c781210e41 0x4dc02787550ede 0x144419e86490e66)) (q (w 0x16c0088167000a 0x17e00380210052 0x13c4200895b127d 0x5ac284804f1452) (w 0x4402f8969067a 0xa402d80070042 0x39434889fa8053 0x11d446783da809f))))) (q (q (q (q (w 0xddc28085031276 0x202c03584d90506 0x4601480110042 0x12644de80210a15) (w 0x6dc41381628043 0x251423e849903ee 0x152014c49903ea 0xa6414e856f022e)) (q (w 0x141419889b480b7 0x97414d833f07a6 0x6e440a81f5128a 0x277202fc49901ae) (w 0x9e413b839b02fa 0x1414011860c812f 0x74c011c8850056 0x93a015c66d032a))) (q (q (w 0x594301829d0046 0xb3c1a14023857a 0x1334152409b859a 0x2b60d587708147) (w 0x1962026c04d10ed 0x1360268609015a 0x2b610f87710c51 0x97c1b880910165)) (q (w 0x277a048c4d912a2 0x24415e821b042a 0x1ac49d82bf0282 0x9d413b802713ae) (w 0x14544be4027901e 0x275c40540918076 0x112445782828167 0x1ac47f89510622)))) (q (q (q (w 0x171405982bf028e 0x2cc013811f101e 0xfe4172402784f6 0x26ac33384411116) (w 0x2f60b381fb02f6 0x2b4287804d0d95 0x7e417c850b0922 0x2e409f82bd13ca)) (q (w 0x5ec13c82750456 0xafc01380bd00d6 0xbe407280b4809b 0x3941018098815b) (w 0x3cc44587d505f2 0x189c15f813f0cbe 0x2d640585150d9e 0x2f609f897903fd))) (q (q (w 0xbe40d58069057e 0x188c44587d50cde 0x13440580b50d96 0x99405e404d804e) (w 0x2d640580691116 0xb040fc8a050ce5 0x19bc3658623016a 0x197a05ac2f91116)) (q (w 0x15ac299808100da 0x1b3c31380ad00d2 0x222c17c80b50a2a 0xd4c2f9406d8042) (w 0x1b6013806c815b 0x196c4bc8375025d 0x1ac3b5813f032e 0x99c15e40b58d96))))))) (q (q (q (q (q (q (w 0x2d41bb8385017b 0x125417c82bf0ebe 0x9c28584990922 0xe1205ac06d009a) (w 0xddc28584950106 0x1f54036804d004e 0x1b64de806a809b 0x1a41de888b043d)) (q (w 0x80c09f866101e6 0x18a403682f9057e 0x143c026806b0da2 0x9e42e8027016a) (w 0x189a026c0650edd 0x262032c61b0a2e 0x1a0c379406d81e6 0x122c2d5846d07de))) (q (q (w 0x461f080108107 0xac18a4027804e 0x180c267800f04f2 0x202c01382bd000e) (w 0x130401940218042 0x180c15e82eb123a 0x9c0108007067a 0x7600e8274800f)) (q (w 0x203c003839b0036 0x1e0138021067a 0xe6c04b800f0039 0xa4139401b901e) (w 0x25f414c89e303ce 0x1d4415e820b13ba 0x1454384849901ae 0xf84013801b005a)))) (q (q (q (w 0x207c08d401b800e 0x11a422f89310482 0xafc09f84010922 0xaf448e898509c6) (w 0x6c05983770c06 0x9c00383e10bae 0x74262829a803b 0x12444988337032a)) (q (w 0x247427189850802 0x180c15f82bd027e 0x9c2eb80b306ee 0x7600d800707c2) (w 0x9e2010c7df000d 0x7f2014c275001e 0x8a015c139084a 0xc5415e81d3039a))) (q (q (w 0x6c1f0800f0056 0x740148021000e 0x222c080400f804e 0x6c1f0800f0fa2) (w 0x251a007c027000e 0x1f4413b87cb139a 0xa4007824311e2 0x1e0138007003a)) (q (w 0x1e003801110b9 0x1204007c16b1209 0x38c00c4011936a 0x7624489f68037) (w 0x20a010c28b0979 0x5440d7402387c2 0xa624a8192804f 0x172a015c0710031))))) (q (q (q (q (w 0x942e0402d8912 0x176c0f14025830e 0x1454311403388aa 0x19c402140718c4e) (w 0x197c28a865a8087 0x1b2c28a86ce8107 0x1984287865a812f 0x2ce2b785c48133)) (q (w 0x3a40738141006d 0x1be03781f6806f 0x2d61ad800700ad 0x31e35785150d65) (w 0x1c2064c7cf00ad 0xfa430140cd80d2 0x1122068c46d024a 0x1b1a06bc2d9029a))) (q (q (w 0xbe4317800f0be6 0x1c0a28147040e 0xde40e681f90032 0xf0c1f083f106a6) (w 0x74c46580d1024a 0x186450082f881b3 0x85410386a7026a 0xde40fc8019000e)) (q (w 0x36606c80d10e52 0x1b1a06fc2150031 0x1c3fb800f140a 0xbe406f82270c4a) (w 0x7e41f085ff0932 0x49439783d1039a 0x3640e988cb0ec2 0x35c379830d0886)))) (q (q (q (w 0x5b4092816501a2 0x36448980b481b3 0x34406b86f3061a 0x232c1e7816d02ca) (w 0x276205ac12503a6 0xb3c379843f0802 0x7340b680b508ce 0x13d409281d31196)) (q (w 0x3464d88362816b 0x35e1df86f10b7d 0x366418883f12ad 0x14fa06fc1470449) (w 0xbc05482f10abe 0x36c06e836504ae 0x236c2a7808d0a86 0x372017c3970262))) (q (q (w 0xbc2a780170a86 0xe5c05d895d0262 0x122434d402f850e 0x2a600e818e811b) (w 0x140c25f836907b5 0x38e1f188cc81c3 0x1c8c39f80f70e21 0x14440b040e58c36)) (q (w 0x2072073c0190a2e 0x3a646b81871272 0x1dc2012c4950049 0x19140d180f58176) (w 0x1cfc3b783ab053a 0x1c143a6851b0a1e 0x1a6410180070d62 0xaf204ec625013a)))))) (q (q (q (q (q (w 0x8f404e87670116 0x21650d80848117 0x1cfa04ec0b10e5d 0x3f60a380f78036) (w 0x21611e808b010a 0x8940a3851b0e7d 0x5e43ac8a290ece 0x1a642a7852f04de)) (q (w 0x1892045c0070d62 0x1ac44ae806901fa 0x27432e40fd800e 0x4c403486250276) (w 0x5ac0b3890d0116 0xa1c3b682bd0176 0x1a6411582bf01fa 0x1c042824d0d62))) (q (q (w 0x22e3fb80f6810b 0x142a042c0850c8a 0x80c3b8409d827a 0x1894085c0bb01fb) (w 0xa640d182bf028e 0x1c358801b0e7e 0x1d9c0458645010a 0x1cc3b7408b8d32)) (q (w 0x6c287876d0e7e 0x456382874d0a2a 0x3ac1f088cd0201 0x22c00d873f009a) (w 0x268c39f404d810a 0x2ec05b40858036 0x51c0fc86250117 0x1c35882bf057a)))) (q (q (q (w 0x1d640bc87f70c8a 0x1ac434c83e1115e 0x80c502411b800e 0x1d8408a81470c4a) (w 0x1cfc04287670236 0x13436686990036 0xb0c036401b8e5e 0x13604085510f76)) (q (w 0xafa00dc01b0031 0x6e4094890500b6 0x1f5400d405b800e 0x6c1f080f68037) (w 0x6740ca898c8037 0x3de28a8642810b 0x191c31a863d073a 0x143432441158746))) (q (q (w 0x1bec1d18647022a 0x3e63fe80f8822b 0x46e32387fd01ed 0x240c45389070021) (w 0x4600385050ac2 0x443798561125d 0xf7c31a863d0a16 0x46c07c87fd022a)) (q (w 0x4428786488023 0x18ba008c7fd0c86 0x98432140f9800e 0x192428b851b0c8e) (w 0x13544ca41158a22 0x82c10380430ff2 0x4a208dc2bd0426 0x109a08fc2d3059e))))) (q (q (q (q (w 0x6e4249806f03d6 0x16c22d8401023e 0x20540dc829910b6 0x16e109811b0a02) (w 0x17e338809b00bd 0x79402f83e11015 0x217c26c81e903ce 0x84c105804300b6)) (q (w 0x6c4007405b857a 0x16e003811b00b6 0xbe428d89750069 0x1abc30f811c806b) (w 0xd617c803508c2 0x17e357851b0d51 0x1862037c1150c75 0x3a04dc72d01fa))) (q (q (w 0x280a007c0070a4a 0x78437d861f0a2a 0x154403887bb00d2 0x13f40eb81f9025a) (w 0x51c35e862f099a 0x16c077800705f2 0xf8426d8105008e 0x3c292829d10b6)) (q (w 0x141419b82bc808f 0x51c023810582ca 0x7b2023c05b057e 0x41408b804700aa) (w 0xa7414c82bf028e 0x2594007805b0a4a 0x232c40540478fee 0x3c15e896503a6)))) (q (q (q (w 0xb2c05e400f808e 0x98400784cd102a 0xa6c1158034808f 0x5241858117010a) (w 0x98427a83eb076e 0x6741b9805b0c5e 0x10c15e821b0346 0x1c48282bf001e)) (q (w 0x93201ac4d9008e 0xd408081c10016 0x16c00384d9120a 0x13c201ac047001e) (w 0xd402182bd033a 0x51c2fd4055801e 0x59c15e82bf066e 0xd4280805b00aa))) (q (q (w 0x146c391403584c2 0x1dc430d40558e5a 0x1ee3b8807a810b 0x68c03d87df0109) (w 0x1c17c8903120a 0x40422c862f04c2 0x1c482850500b6 0xaf410d81f9008e)) (q (w 0x3c01a89030086 0x48c0b4814880f7 0x2540e0847500c6 0x243414b80130016) (w 0xafc15e821b00f6 0x14144818043120a 0x1c02380350a06 0x4e007805b0ce2))))))))) (q (q (q (q (q (q (q (q (w 0xd6060882310e1 0x280c0bc82870c7d 0x22ac0668807006a 0xbe431780c7000e) (w 0x268c003801300b6 0x5e41508130806b 0xd64eb803480c7 0xd403dc0131015)) (q (w 0x14dc0188790810b 0x1a414e80010346 0x158c03180ef007e 0xdf40448303002e) (w 0x16cc06d80dd06fe 0x15cc2ba87bb0a8a 0x1aa431d828704da 0x25d439c86770dea))) (q (q (w 0x4c1c982f90e82 0x16c0038057006a 0x124313851701f2 0x18a000c0850026) (w 0xbc2b4401780d2 0x43400b875b00d2 0xbe400080750292 0xd40098393057e)) (q (w 0x3e402d800700ae 0x1a402486068003 0xbe4000863f00c6 0x607c805b010a) (w 0x1c00980350fe5 0x7402140018002 0x1240a3807a802f 0x189c0498730805f)))) (q (q (q (w 0x2524034887a8063 0xc201ac6390c0e 0xbe407280350a2e 0xbc003805b00ae) (w 0x27c00d80130726 0x18bc000800f002e 0x5e000855d000e 0x202a000c6fb0001)) (q (w 0xafc0008013002e 0x16c04e82be8003 0x11c40540138002 0x16c13f8007120a) (w 0xafc0a28141057a 0x124420440178002 0xaf402d801700a6 0xa5c0a140178026))) (q (q (w 0x121c24f80430202 0xaf40098017043a 0x15c2009c05b001e 0x183c06284950bc6) (w 0x1dc40628680802f 0xbe42858007002e 0x8ac14e81a303f2 0xdb401b40178536)) (q (w 0xc1ed861d01a6 0x14044d084790812 0x2cc12e823d04b6 0xa6c00b821d0b0e) (w 0x50409e8013053a 0x21d415e82bf028a 0x19c402d800f0002 0x1b2000c00700ae))))) (q (q (q (q (w 0x183c356869f0356 0x253a001c2f90c9a 0x13c13082650a36 0x984311400f85f2) (w 0x186c28b851b0c4e 0x4e17c800f0ee2 0x149c158810f0c09 0x14f4294858506aa)) (q (w 0x3fc148825902be 0xacc0a988b50e56 0x6a40d2815109f2 0xbe40d586fd0e8a) (w 0x14bc2a687e10af6 0xeac32040178a9e 0x5c0ba8a0b050a 0x1d1c37f854f0a5e))) (q (q (w 0xa2c00782f90356 0x2564011866e802f 0x1bfc0348621028e 0x295a011c3e10e8e) (w 0x6c02b85610742 0x87c15d800f002e 0x5e427487470dfe 0x76c095854d1062)) (q (w 0x6940ba853901f6 0x1d1423f817702a2 0xa2c4ed81ab0dfa 0x5e00c800705f2) (w 0x143c39d89a304c9 0xa2c0d580170a22 0x146c073401785f2 0xbc4d1873a805f)))) (q (q (q (w 0x158448240318ebe 0x1c00082830746 0x257413e8016806b 0x8c05d804d100e) (w 0x190432c86210042 0x7640a2813f028e 0x1bf43a280070d5a 0x143c3b280350d92)) (q (w 0x1cec018849b0cde 0x256400c81a3005e 0x143c337876507c2 0xbc39d80310936) (w 0x87a00bc6ff0e8e 0x6400786c10a22 0x3e00b81ab03b2 0x86314850f0c45))) (q (q (w 0x5dc11a822f0995 0x8e136826b02ea 0x1c35a850f0d5d 0x144434340318032) (w 0x12c3f34037909a 0xccc08b839f01c2 0x13344658a57095a 0xa0c33889050d36)) (q (w 0x1ac4058001053a 0x6201fc019000e 0x2ec0084035806a 0x80c4fe40118c5e) (w 0x1bec034876b0eba 0x84008801f0a1e 0xf9400380350062 0x68c01f8147028a)))))) (q (q (q (q (q (w 0x1a7200fc1c50032 0x7640038063004a 0x1a400c85d70002 0x6400380c6804b) (w 0xd40088024806b 0x216c42f824d0976 0x175c03886bd0532 0xfc0a28147003e)) (q (w 0x7140d18019000e 0x44c1b08346803f 0x294078808f055e 0x57c29e84cb0b0a) (w 0x64159895d04fa 0x143c0d381ab02a2 0x201c0bb81750a9e 0x2ec098854d0a8e))) (q (q (w 0x160c1a7402580d2 0x8c00d8561071e 0x150c297802504c6 0x1a409888070a9e) (w 0x1844144821f0176 0x51c28786310c9e 0x99404b8145027e 0x1aec36286b9001e)) (q (w 0x1c00f89db0d86 0x6b40d581510032 0x3a00fc1c5002e 0x2572007c01f1346) (w 0x3c0d180239042 0xdac137402580d2 0x25f400e83f91406 0x14bc0d180070ff2)))) (q (q (q (w 0x259403481310a9e 0xfe00c801f001e 0x280c3ad83f70639 0x322023c019000e) (w 0x294078808f06ae 0x201c0bb82630996 0x11c24482bd03f2 0x4fc32f803f0036)) (q (w 0x173c24d8007067a 0x71403481310a9e 0x176400c801f050e 0x5c0d3827d0a5a) (w 0xfe0a88025050a 0x8741f289c90165 0xa6414e82bd0ab6 0xacc3a8803f09f2))) (q (q (w 0x1d424d81c50346 0x3c4b2828701aa 0x9f429e8019003e 0xa140a88017034e) (w 0x14443ae4017804a 0x5e40ab80258e72 0x7e410e8807006e 0x5c13089a3057a)) (q (w 0x3c00f81a312ca 0x1bd200bc0690032 0x9844d1870b0a22 0x1f3c37a403f8032) (w 0x122c01f87070a2e 0x153c2d7801f058a 0x8e1438022807f 0x268c3a985110e69))))) (q (q (q (q (w 0x5c011874f04c2 0xfc00f81a30032 0x5e00780690262 0x7c4d181d900b1) (w 0x8e00f89a30c76 0x268c01180590229 0x5c00c801f03b2 0x51428b861a802f)) (q (w 0xaf411080410c4e 0x4b42a7852f04d6 0xa74130822b01de 0x2462011c0190532) (w 0xb401b84030972 0xcf4003801d1452 0x186a01fc01912ca 0x124020c6290a22))) (q (q (w 0x3c00b80230032 0x268c0d181c5003e 0x1444084400f803e 0x1c4d186a90fe6) (w 0x13fc00d40178032 0xdc1a682e90336 0xe3426383f90047 0x10d422287e30716)) (q (w 0xe9c2a98965007e 0x6432480050f56 0x92023c33d0936 0xe3426383f90046) (w 0xfc21a84450716 0x1eac1d3855312ca 0x11c288863b000a 0x15a011c019067a)))) (q (q (q (w 0x5c00780c513aa 0x3e00c8007003e 0x1cea00bc06f0031 0x1dd4065401f805e) (w 0x1ed4354402f8f22 0xba01fc019000e 0x31401f402f90c6 0x11c34d8056808f)) (q (w 0xbc00d81c90942 0x5e42b3852f04de 0x28a4012803f0f22 0x1c19e803704ba) (w 0x85c10e81f90456 0x1e4c285404b8032 0x76405d8017000a 0x6400382610fe6))) (q (q (w 0x974007801f0096 0x7c02582610cea 0x6410e8217001e 0x640ec8012809b) (w 0x12c11081f90002 0x13400c800f003e 0x15c40bc8805011a 0x12c13087f3009a)) (q (w 0x8ac0078007003e 0x1a52009c01903f2 0x268c009404b8826 0x2ec00886308027) (w 0x264010877100da 0x1fdc0e2813f028e 0x64003806b0062 0x13600981f9001e))))))) (q (q (q (q (q (q (w 0x28c12589d704fd 0x1c2027c019000e 0x4fc0a3808300da 0x13c04b82bf0032) (w 0x7e400781d90032 0x1c2027c04d0026 0x5140a380110ee2 0x640038035038a)) (q (w 0x284067405383f2 0x14c05187f70746 0x13c00082a504ba 0x4c0078019000e) (w 0x1022027c04d07c2 0xa0c482890d0016 0x28c00c8007054a 0x2c141824a8017))) (q (q (w 0x1c027880b0146 0x13400981d90032 0x4e15e80188017 0x143c3ab400b8016) (w 0x1a4010404d8eba 0x1a431780c0809f 0x1b42029c019000e 0x15a031c6c10a22)) (q (w 0x72420140238046 0x1be0038439005a 0xa52038c0a90955 0x15b42bb8535024e) (w 0x2e405d802280eb 0x640038807126a 0x1a401f801f03b2 0x144432b40238082)))) (q (q (q (w 0x2ec403407b8cc2 0x14400d4085802e 0x2bc12f84c709a2 0x18c036807b010a) (w 0x15ac03485330046 0x85c3c88041006e 0x4c0fc821d0442 0x2c007801902f2)) (q (w 0x8e01f833d003e 0x10e4016806f00e1 0xb600c80070912 0xcf401680230049) (w 0x18c2011c9a303b2 0x1374281402d8176 0x11ec23c867505ce 0x1463df801904c2))) (q (q (w 0x258441a84030051 0x14433a843b05ea 0x1c00e850508f6 0x122c40f801904c2) (w 0x114c1fb801a803b 0x141433a846b12c2 0x64130821d042e 0x106c3c380328053)) (q (w 0x12ac254843508d6 0x159c42585cf0052 0x20140bc81e30aca 0x1fcc00f800f003a) (w 0x64003802304c2 0x19403489a30916 0x268c00c802304c2 0x10ec0288504803b))))) (q (q (q (q (w 0x201421887ff087a 0x15a40b9817905d2 0x15c31783930a62 0x7400283e3002e) (w 0x3c0ec806500d2 0x98424580070fe6 0x764d180190046 0x7600e80490031)) (q (w 0xa637b85170e11 0x175403289150195 0x5e438c807500d2 0x6400387f30466) (w 0xd4c2de85e48067 0x3a407680570b02 0xf0c24581d90d26 0x1c13087f30466))) (q (q (w 0xcac17740498032 0x12cc25b84070602 0x32c20e845308ae 0x30c2ea85e10be2) (w 0xfdc0198075018a 0x8cc024880502f2 0x6400382610fe6 0xf1c07581008067)) (q (w 0x76425784030066 0x7400f800b001e 0x268c00c802304c2 0x6434d80008067) (w 0x13542fb84c28093 0xac31786930cea 0x1c42e869b00b2 0x9842458049078e)))) (q (q (q (w 0x764019801b0032 0xf0c01189a30016 0x225c00c401d803a 0x1df4001401d803a) (w 0x1abc3078203077a 0x3c0ec8019000e 0xa62001c01d0016 0x146c360402391d6)) (q (w 0x146c32b402b8d96 0x3b402a40338cb6 0x28c00d802b0466 0x1c00f880b00be) (w 0x77c2b2857b003a 0x4c011800f03f2 0x12600c81d90016 0x19343fb87a70c55))) (q (q (w 0xb2028c019000e 0x64003869f0fee 0x77c03f856a805b 0x4c4016800f03f2) (w 0x77c2b5853300a2 0x4c011800f03f2 0x12426d81d90016 0x14a016c5090032)) (q (w 0x894010819d0c02 0x3c0ec82bf028e 0x1ac00c85d70fee 0x1b2a024c1f9003a) (w 0x26403b80810a1e 0x1460358019027e 0x1240e68299057e 0x7e40ef856b0a66)))))) (q (q (q (q (q (w 0xb400c800b001e 0x14cc028402d803a 0x78c298856b0022 0xc40078019000e) (w 0xaf2008c01d00d6 0x132016c019005a 0x2132026c1790df6 0x33201dc03b0a36)) (q (w 0xb400c8013042a 0x37c15e4051803a 0x14e4058019057e 0x16600c821b0199) (w 0x16416081470199 0x64405805100a6 0x146016801d03b2 0x26c17480ff0f85))) (q (q (w 0x141424083310676 0xfac36380570c5e 0x13d424a838f0746 0x51c0fc8049033a) (w 0x1fdc08082bf057a 0x2c00781d9000e 0x640168067003a 0x1854039404980a2)) (q (w 0x52010c0690042 0x51c027828300d2 0x144016801d0032 0x286a00ac1c50092) (w 0x12600c804f028e 0x5b400c8a1b0041 0x2d41f585048043 0x840a38013066e)))) (q (q (q (w 0x6400a81650092 0x144016801d03b2 0x85410d803a802b 0x53c00980218032) (w 0x1440358283005a 0xba00ac01d002a 0xb61fb8039098e 0xbe39c851b0ead)) (q (w 0x30201cc07d0855 0x21d40a780170176 0x3c00c84d90042 0xa94024c1f9003a) (w 0x8c01580f30066 0x14600e81d90016 0xf5c283893b066d 0x740ec80190092))) (q (q (w 0x86010814e8093 0x15c2a980b1002d 0x154279838f1296 0x10fc02480330036) (w 0x28c20180390882 0x1c0ec8015081a 0x82019c01d0032 0x1ffc174803309b2)) (q (w 0x77c0ee81730866 0x16043dd85330b66 0xbc02882950afe 0x3c0158233005a) (w 0x100c00d81f9002a 0x2c011801d0146 0xaf400a87df03b2 0x42c310400b8032))))) (q (q (q (q (w 0x3c1e8834f1336 0x743af87470dfe 0x643fb864107c2 0x1882010c00b003e) (w 0x8405d80fd10de 0x1d7c1f087f70c82 0x3c00c800b003e 0xf840df400b803a)) (q (w 0x1a240868002801f 0xe0ec8019000e 0x3c0018a3f0c99 0x1aac351801d00be) (w 0xe0058019000e 0x2e381851b0ded 0x7400a87df1015 0x13400840038006))) (q (q (w 0x1ac0a28147009e 0x7400180310032 0x3e4518003838a 0x4625986631419) (w 0x5606c83c30be5 0x191a00ec88b0005 0x24943dc401f81ee 0x841d680368043)) (q (w 0x24f443082488043 0x5cc0bc8025008a 0x3c00c8261007e 0x1ccc28887228047) (w 0x1bdc288870c805b 0xe7c48580208063 0x6413080310006 0x237a010c413001e)))) (q (q (q (w 0xce2438019042e 0x7e411080b70081 0x8402b82bd008e 0x24f40128179000e) (w 0x3c00c8261007e 0x134401180b68073 0x87405f8041006e 0x12ac00b81f90442)) (q (w 0xdbc27688f90066 0x1c01080570072 0xc401f8003090e 0x104c007801904c2) (w 0x76408188cc8043 0x8417082dd001e 0x280401240218006 0x884020803f127a))) (q (q (w 0x15c02382bd03f2 0x3c00c8261000e 0x121c25240218042 0x8407180028047) (w 0x8e01180028043 0x23840fc808b0081 0x104447c80170956 0x121c27b88f30046)) (q (w 0x940bc80310006 0x98401f80211452 0x40a011c00f0032 0x8ac466825f06e2) (w 0x25242da857704de 0x940bc800303b2 0x110c01f80211452 0x9840078445006e)))))))) (q (q (q (q (w 0xde4011838f0032 0x175411588988067 0xfd41b384190986 0x76446683830206) (w 0x28a401281790006 0x64130803f0042 0x8c2218435001e 0x6c019802c804b)) (q (w 0x9840078379004a 0x38c02b40258032 0x640018007004a 0xc40818086804b) (w 0x110c1708471081e 0x98400181d90046 0x5a016c00f0032 0xfc01685530176))) (q (q (w 0x64130800f0042 0x2fc00b402d804a 0xb41cf88f900ae 0xc401f8007004a) (w 0x103c007801904c2 0xeb401084f30046 0x72010c0030032 0xd4c00a401d87c6)) (q (w 0x563cd854d018a 0x15a011c2cb04cd 0x8c00d8025802a 0x15c00a805e805b) (w 0x74000802b000e 0x3c02a801900d6 0x15543cd40158042 0x10d40bc84190baa)))) (q (q (q (w 0x25c4333802f07ea 0x15400a801b0596 0x1c02b800300be 0x1ac00e80010056) (w 0x5600780210032 0x239c1dd80051199 0x14144d0837303b2 0xcf4001880b08de)) (q (w 0x15a00ec00f002a 0x2e40628005071a 0x76407a8771002e 0x1940fc80070fe6) (w 0x108400e82930442 0x11940d187a90f5e 0x26841b982e7065e 0x6428280290ce2))) (q (q (w 0xcf4405846f090e 0x17ac001800f002a 0x202c001833d08de 0x1a4a002c00f002a) (w 0xa6c3f080ef0782 0x1e44025893f0aca 0xf0c0fc8217043a 0x76428282931342)) (q (w 0x11bc00c80070fe6 0x9a40d18005100a 0x202c24387af0632 0xc0078015067a) (w 0x2f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102583791803),(1,1916975),(2,1892399),(3,1581239),(4,1843246),(5,16107962563),(6,98967590600794),(7,1843247),(8,287236849347349725430382043161),(9,176),(10,2039855),(11,1851439),(12,192),(13,1982578),(15,136355549216792),(17,9335174031211019198641),(18,76472454116807203195674679),(19,262473513392659557448776220682),(21,131956429242426),(22,42041886280971524891429568555285700663),(26,16644964406),(29,1080987067952234664),(33,1139513522142937256),(42,16107962458),(43,14362787926),(45,139101174456495),(46,1139544312495554741),(47,131956429209654),(53,16913400032),(65,136355549249564),(72,1117024661064220840),(75,136355549495354),(85,27203930336646697224339496),(86,4243165518152532975638),(104,12483526683),(107,414381199000289302),(131,12483526811),(172,1974447),(204,4243142982560129671197),(221,1062978716488294539),(304,139104932995265),(321,1139547611030438069),(329,139104396075184),(338,1139544862251368625),(380,1425454),(414,16913465568),(461,12953444525),(463,9187505488733838868674),(512,16242229475),(548,1080992019110232232),(612,1288077326143430681),(621,1139534415682609309),(675,3416349),(701,3416379),(791,117659959230487),(818,819754099772031030),(823,136355549888618),(824,2072805),(829,9150670551228389687473),(846,136355549855846),(996,106114617548960),(999,15973753047),(1003,16174817455),(1019,15101075609),(1029,16644964576),(1053,693617570573901875),(1060,11585073225236054728730),(1111,15772475614),(1192,139104932790453),(1201,139104530301109),(1216,837768498281513018),(1240,10469466139),(1266,12953444521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1639705 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x100414989630cf5 0xcf42378005002e 0xc00780151016 0x1f5c40540038032) (w 0x1600c800305f2 0x64001805b05f1 0x8cc1fb8010801f 0x17404184c70036)) (q (w 0x1a7426d82a50cde 0xd41f084970926 0x82c04887f7003e 0x3c04b8005040e) (w 0xc17c80130426 0x141f0850b0032 0x260018008800b 0x24141839b0075))) (q (q (w 0x98400182f913ca 0x2602007c019000a 0x199400687cf004a 0x124c4f2803b0086) (w 0xbe415e80230036 0x3c00282610006 0x35a006c019000e 0x442008c35301a2)) (q (w 0x9c055803d014e 0xa5442481cb068a 0x153414285470af6 0x20ec4d884c90332) (w 0x1cb430c86390caa 0x113400886bf0e4a 0xaf4011801b0422 0x14130800305f2)))) (q (q (q (w 0x460838019001e 0x4435380ad0d3d 0x18bc27b844905fa 0xfac45780570002) (w 0xf843fb87cf027e 0x6c15f849313ca 0xc17c82bd0046 0x64003800504c2)) (q (w 0x4600785030786 0x17c007802d0579 0x141308055000e 0xe7c4a840078032) (w 0x4003802a8027 0x11d4008800b0026 0x3412984d90a02 0x19c400c800504c2))) (q (q (w 0xcbc0304001801e 0x1194282811900f2 0x11dc0f981d70376 0x43e482070366) (w 0xc17c800f0926 0x2403540018032 0xc17c81590002 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h64 h79 h92 h94 h95 h103 h109 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1639705 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1191,Z2538,Z3881⟩,⟨(R Z402 u104 104),Z1400,Z2802,Z4010⟩,⟨Z650,(R u34 Z1802 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4095⟩,⟨Z952,(R (R Z2196 u47 47) u59 59),Z3595,Z952⟩⟩,⟨⟨(R u65 Z125 65),Z1228,Z2623,Z3913⟩,⟨(R u65 Z452 65),Z1501,Z2892,Z4035⟩,⟨(R Z721 u94 94),(R u103 Z1881 103),(R u64 Z3290 64),Z4123⟩,⟨(R Z1021 u92 92),Z2254,Z3689,(R Z1021 u92 92)⟩⟩,⟨⟨(R u1 Z213 1),Z1273,Z2682,Z3935⟩,⟨(R u15 Z524 15),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z4056⟩,⟨Z820,(R (R u103 Z2009 103) u104 104),Z3432,Z4139⟩,⟨Z1072,(R (R Z2300 u47 47) u61 61),Z3756,Z1072⟩⟩,⟨⟨(R Z295 u66 66),Z1341,(R Z2747 u125 125),Z3960⟩,⟨Z598,(R u98 Z1739 98),Z3013,Z4073⟩,⟨(R u82 Z901 82),(R u34 Z2122 34),Z3496,Z4159⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u103 Z2416 103) 127),Z3809,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1212,(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨(R u1 Z415 1),Z1420,(R u127 Z2837 127),Z4017⟩,⟨(R (R Z668 u79 79) u109 109),(R u40 (R u34 Z1812 34) 40),(R u127 Z3260 127),Z4100⟩,⟨Z966,(R Z2217 u123 123),Z3619,Z966⟩⟩,⟨⟨(R u65 Z129 65),Z1233,(R Z2641 u123 123),Z3917⟩,⟨(R Z484 u2 2),Z1510,(R (R Z2909 u104 104) u128 128),Z4041⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u40 (R u34 Z1906 34) 40),Z3325,(R Z4127 u109 109)⟩,⟨Z1037,Z2261,Z3697,Z1037⟩⟩,⟨⟨(R u65 Z226 65),Z1282,Z2696,Z3939⟩,⟨Z546,(R u34 (R u1 Z1668 1) 34),Z2966,Z4060⟩,⟨(R Z825 u79 79),(R u40 Z2031 40),Z3458,Z4145⟩,⟨(R u18 Z1077 18),Z2339,Z3773,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1363 u31 31) u59 59),(R Z2752 u125 125),Z3987⟩,⟨(R Z615 u92 92),Z1746,Z3071,Z4077⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3540,Z4163⟩,⟨Z1159,Z2465,Z3835,Z1159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1216,(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨(R u65 Z434 65),(R (R Z1470 u31 31) u61 61),(R u127 (R u103 Z2846 103) 127),(R Z4024 u109 109)⟩,⟨(R Z693 u16 16),(R u98 Z1839 98),(R u64 (R u63 Z3267 63) 64),Z4115⟩,⟨(R u18 Z982 18),Z2227,Z3635,(R u18 Z982 18)⟩⟩,⟨⟨(R Z164 u2 2),Z1247,(R Z2645 u123 123),Z3924⟩,⟨Z498,Z1526,(R (R Z2933 u59 59) u61 61),Z4047⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1937 98),Z3335,(R Z4131 u109 109)⟩,⟨Z1051,Z2267,Z3721,Z1051⟩⟩,⟨⟨(R u65 Z233 65),Z1287,(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨(R Z560 u79 79),(R u98 (R u65 Z1694 65) 98),Z2995,Z4064⟩,⟨(R u18 (R u1 Z836 1) 18),Z2070,Z3464,Z4150⟩,⟨(R u82 Z1114 82),Z2369,Z3789,(R u82 Z1114 82)⟩⟩,⟨⟨(R u103 Z345 103),Z1381,Z2782,Z3996⟩,⟨(R u15 Z619 15),(R Z1769 u39 39),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4083 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2158 98),Z3575,Z4167⟩,⟨(R Z1177 u95 95),(R (R Z2486 u104 104) u128 128),Z3841,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1224,(R (R Z2616 u55 55) u59 59),(R Z3908 u109 109)⟩,⟨(R u65 Z446 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u127 (R u103 Z2852 103) 127),Z4031⟩,⟨Z712,Z1852,(R u64 (R u63 Z3271 63) 64),Z4119⟩,⟨(R u82 Z1000 82),Z2239,Z3644,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1264,Z2678,(R Z3930 u109 109)⟩,⟨Z512,(R (R Z1627 u16 16) u31 31),Z2946,Z4051⟩,⟨Z816,(R (R u103 Z2005 103) u104 104),Z3366,Z4135⟩,⟨Z1064,Z2273,Z3737,Z1064⟩⟩,⟨⟨Z249,(R u18 Z1299 18),Z2730,Z3956⟩,⟨(R Z587 u16 16),(R u98 Z1730 98),Z3004,(R Z4069 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2088,Z3489,Z4155⟩,⟨Z1129,Z2375,Z3800,Z1129⟩⟩,⟨⟨Z381,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2793,Z4000⟩,⟨Z628,(R u103 Z1790 103),Z3177,Z4090⟩,⟨Z935,Z2170,Z3582,Z935⟩,⟨Z1182,Z2511,Z3866,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,Z2539,Z3890⟩,⟨(R Z403 u104 104),Z1401,Z2804,Z4012⟩,⟨Z652,(R u34 Z1803 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4096⟩,⟨Z960,Z2197,Z3596,Z960⟩⟩,⟨⟨(R u65 Z126 65),Z1229,Z2624,Z3914⟩,⟨Z459,Z1503,Z2898,Z4037⟩,⟨(R Z722 u94 94),(R u103 Z1894 103),Z3317,(R Z4124 u109 109)⟩,⟨Z1023,Z2255,Z3690,Z1023⟩⟩,⟨⟨Z218,Z1274,Z2690,Z3936⟩,⟨(R u15 Z529 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z4057⟩,⟨Z821,(R u103 Z2010 103),Z3434,Z4140⟩,⟨Z1074,Z2329,Z3763,Z1074⟩⟩,⟨⟨(R Z296 u66 66),Z1343,(R Z2748 u125 125),Z3982⟩,⟨Z604,(R u98 Z1740 98),Z3015,Z4074⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3521,Z4160⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 (R u103 Z2425 103) 127),Z3817,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1213,(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨(R u1 Z421 1),Z1447,(R u127 (R u103 Z2840 103) 127),Z4019⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1827 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4101⟩,⟨(R u18 Z972 18),(R Z2219 u123 123),Z3620,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R Z2642 u123 123),Z3918⟩,⟨Z486,Z1519,(R (R Z2910 u104 104) u128 128),Z4043⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1911 34),Z3327,(R Z4128 u109 109)⟩,⟨Z1038,Z2262,Z3701,Z1038⟩⟩,⟨⟨(R u65 Z227 65),Z1283,Z2697,Z3943⟩,⟨Z548,(R u34 (R u1 Z1669 1) 34),Z2991,Z4061⟩,⟨(R Z826 u79 79),(R u40 (R Z2032 u39 39) 40),Z3460,Z4146⟩,⟨(R u18 Z1081 18),Z2345,Z3774,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1364 u31 31) u59 59),Z2753,Z3988⟩,⟨(R Z616 u92 92),Z1754,(R u64 Z3088 64),Z4078⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3542,Z4164⟩,⟨Z1161,Z2474,Z3837,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1217,(R u98 (R u82 Z2587 82) 98),Z3903⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),(R u127 Z2847 127),Z4025⟩,⟨(R Z694 u16 16),(R u98 Z1840 98),(R u64 (R u63 Z3268 63) 64),Z4116⟩,⟨(R u18 Z983 18),Z2229,Z3637,(R u18 Z983 18)⟩⟩,⟨⟨Z184,Z1248,(R Z2646 u123 123),Z3925⟩,⟨(R Z507 u66 66),Z1606,(R (R Z2934 u59 59) u61 61),Z4048⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1948 98),Z3337,(R Z4132 u109 109)⟩,⟨Z1053,Z2268,Z3722,Z1053⟩⟩,⟨⟨(R u65 Z237 65),Z1288,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R Z564 u79 79),(R u98 (R u65 Z1695 65) 98),Z2997,Z4065⟩,⟨(R u18 (R u1 Z838 1) 18),Z2076,Z3465,Z4151⟩,⟨(R u82 Z1115 82),Z2370,Z3791,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1388 u92 92) u95 95),Z2783,(R Z3997 u109 109)⟩,⟨(R u15 Z621 15),(R u103 Z1777 103),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4084 u109 109)⟩,⟨Z917,(R u98 Z2160 98),Z3577,Z917⟩,⟨(R Z1179 u95 95),(R (R Z2487 u104 104) u128 128),Z3849,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1225,(R (R Z2619 u55 55) u59 59),Z3909⟩,⟨(R u65 Z447 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2859,Z4032⟩,⟨(R Z718 u94 94),Z1872,(R u64 (R u63 Z3272 63) 64),Z4120⟩,⟨(R u82 Z1008 82),Z2242,Z3661,(R u82 Z1008 82)⟩⟩,⟨⟨Z194,Z1265,Z2679,Z3931⟩,⟨(R u15 Z518 15),(R (R (R Z1653 u92 92) u94 94) u95 95),Z2947,Z4052⟩,⟨Z817,(R (R u103 Z2006 103) u104 104),Z3403,Z4136⟩,⟨Z1065,Z2275,Z3738,Z1065⟩⟩,⟨⟨Z261,(R u82 Z1322 82),Z2732,Z3957⟩,⟨(R Z588 u16 16),(R u98 Z1731 98),Z3007,Z4070⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2112 u109 109),Z3491,Z4156⟩,⟨Z1141,(R Z2377 u109 109),Z3803,Z1141⟩⟩,⟨⟨Z387,Z1395,Z2794,Z4006⟩,⟨(R u15 Z630 15),Z1796,(R Z3202 u61 61),Z4092⟩,⟨Z936,(R (R Z2191 u47 47) u59 59),Z3591,Z936⟩,⟨Z1185,Z2513,Z3868,Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1202,(R u34 (R u18 Z2551 18) 34),Z3891⟩,⟨(R Z404 u104 104),Z1402,Z2805,Z4014⟩,⟨(R (R Z666 u79 79) u109 109),(R u40 (R u34 Z1810 34) 40),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4098⟩,⟨Z961,Z2200,Z3602,Z961⟩⟩,⟨⟨(R u65 Z127 65),Z1231,Z2627,Z3915⟩,⟨Z460,Z1506,(R (R Z2906 u104 104) u128 128),Z4039⟩,⟨(R Z723 u94 94),(R Z1903 u109 109),Z3318,(R Z4125 u109 109)⟩,⟨Z1025,Z2257,Z3691,Z1025⟩⟩,⟨⟨(R u65 Z221 65),Z1277,Z2691,Z3937⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2964 u123 123) u125 125),Z4058⟩,⟨Z822,(R u40 Z2027 40),Z3437,Z4143⟩,⟨Z1075,Z2332,Z3765,Z1075⟩⟩,⟨⟨(R Z298 u66 66),Z1349,(R Z2750 u125 125),Z3984⟩,⟨(R Z612 u92 92),(R u98 Z1742 98),Z3016,Z4075⟩,⟨(R u82 Z906 82),(R u34 Z2126 34),Z3538,Z4161⟩,⟨Z1156,Z2435,Z3823,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1214,(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨(R u1 Z426 1),Z1452,(R u127 Z2841 127),Z4021⟩,⟨Z671,(R u98 Z1828 98),(R u64 (R u63 Z3265 63) 64),Z4102⟩,⟨(R u18 Z974 18),(R Z2221 u123 123),Z3632,(R u18 Z974 18)⟩⟩,⟨⟨Z146,Z1236,Z2643,Z3922⟩,⟨Z491,Z1520,(R (R Z2911 u104 104) u128 128),Z4045⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u40 (R u34 Z1916 34) 40),Z3328,(R Z4129 u109 109)⟩,⟨Z1039,Z2265,Z3718,Z1039⟩⟩,⟨⟨(R u65 Z231 65),Z1285,Z2700,Z3944⟩,⟨Z558,(R u98 (R u65 Z1689 65) 98),Z2992,Z4062⟩,⟨(R Z827 u79 79),Z2064,Z3462,Z4148⟩,⟨(R u82 Z1103 82),Z2348,Z3786,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1366 u31 31) u59 59),Z2779,Z3992⟩,⟨(R Z617 u92 92),Z1766,Z3111,Z4081⟩,⟨(R u82 Z912 82),(R u98 Z2154 98),Z3543,Z4165⟩,⟨Z1162,(R (R Z2482 u104 104) u128 128),Z3839,Z1162⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1222,Z2594,Z3905⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),(R u127 (R u103 Z2849 103) 127),Z4027⟩,⟨Z698,(R u98 Z1841 98),(R u64 (R u63 Z3269 63) 64),Z4117⟩,⟨(R u82 Z997 82),Z2230,Z3639,(R u82 Z997 82)⟩⟩,⟨⟨Z185,Z1251,Z2647,Z3927⟩,⟨(R Z509 u66 66),(R u64 Z1619 64),(R (R Z2935 u59 59) u61 61),Z4049⟩,⟨Z814,(R u98 Z1949 98),Z3339,Z4133⟩,⟨Z1058,Z2269,Z3724,Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),(R (R Z2724 u55 55) u61 61),(R Z3951 u109 109)⟩,⟨Z565,(R u34 Z1720 34),Z2998,Z4066⟩,⟨(R u18 (R u1 Z840 1) 18),Z2077,Z3467,Z4152⟩,⟨(R u82 Z1121 82),Z2371,Z3792,(R u82 Z1121 82)⟩⟩,⟨⟨Z353,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2787,(R Z3998 u109 109)⟩,⟨(R u15 Z622 15),(R u103 Z1778 103),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4085⟩,⟨Z922,(R u98 Z2161 98),Z3578,Z922⟩,⟨(R Z1180 u95 95),Z2488,Z3854,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1226,(R (R Z2620 u55 55) u59 59),Z3911⟩,⟨(R u65 Z449 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u64 Z2870 64),Z4033⟩,⟨Z719,(R Z1874 u39 39),(R u64 (R u63 Z3273 63) 64),Z4121⟩,⟨(R u82 Z1009 82),Z2250,Z3665,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1267,Z2680,Z3933⟩,⟨(R u15 Z519 15),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2948,Z4054⟩,⟨Z818,(R (R u103 Z2007 103) u104 104),Z3405,Z4137⟩,⟨Z1069,(R (R Z2297 u47 47) u61 61),Z3739,Z1069⟩⟩,⟨⟨Z282,(R u82 Z1323 82),Z2733,Z3958⟩,⟨(R Z590 u16 16),(R u98 Z1735 98),Z3010,Z4071⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2115 u109 109),Z3493,Z4157⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2380 u109 109),Z3805,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z396,Z1397,Z2795,Z4008⟩,⟨(R u15 Z632 15),Z1799,Z3220,Z4093⟩,⟨Z948,(R (R Z2193 u47 47) u59 59),Z3593,Z948⟩,⟨Z1188,Z2525,Z3874,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1210,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨Z406,Z1404,(R u127 Z2834 127),Z4016⟩,⟨(R (R Z667 u79 79) u109 109),(R u40 (R u34 Z1811 34) 40),(R (R Z3229 u94 94) u128 128),Z4099⟩,⟨Z964,Z2203,Z3613,Z964⟩⟩,⟨⟨(R u65 Z128 65),Z1232,Z2636,Z3916⟩,⟨Z472,Z1508,(R Z2907 u128 128),(R Z4040 u109 109)⟩,⟨(R u15 Z735 15),Z1905,Z3319,(R Z4126 u109 109)⟩,⟨Z1027,Z2259,Z3694,Z1027⟩⟩,⟨⟨(R u65 Z225 65),Z1280,Z2693,Z3938⟩,⟨Z541,(R u34 (R u1 Z1666 1) 34),Z2965,Z4059⟩,⟨Z823,(R u40 Z2030 40),Z3452,Z4144⟩,⟨Z1076,Z2333,Z3769,Z1076⟩⟩,⟨⟨Z300,Z1355,(R Z2751 u125 125),Z3986⟩,⟨(R Z614 u92 92),(R u98 (R Z1745 u66 66) 98),Z3017,Z4076⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3539,Z4162⟩,⟨Z1158,(R u64 Z2447 64),Z3830,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1215,(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨Z429,Z1453,(R u127 Z2843 127),Z4023⟩,⟨Z690,(R u98 Z1829 98),(R u64 (R u63 Z3266 63) 64),(R Z4114 u109 109)⟩,⟨(R u18 Z981 18),Z2223,Z3633,(R u18 Z981 18)⟩⟩,⟨⟨Z159,Z1239,(R Z2644 u123 123),Z3923⟩,⟨Z497,Z1522,Z2912,Z4046⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1936 98),Z3333,(R Z4130 u109 109)⟩,⟨Z1046,Z2266,Z3719,Z1046⟩⟩,⟨⟨(R u65 Z232 65),Z1286,Z2706,Z3945⟩,⟨(R Z559 u79 79),(R u98 (R u65 Z1692 65) 98),Z2994,Z4063⟩,⟨(R Z828 u79 79),Z2065,Z3463,Z4149⟩,⟨(R u82 Z1109 82),Z2367,Z3787,(R u82 Z1109 82)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1367 u31 31) u59 59),Z2781,Z3995⟩,⟨Z618,(R Z1768 u39 39),(R (R Z3118 u123 123) u128 128),Z4082⟩,⟨(R u82 Z914 82),(R u98 Z2157 98),Z3574,Z4166⟩,⟨(R Z1176 u95 95),(R (R Z2485 u104 104) u128 128),Z3840,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1223,(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨(R u65 Z443 65),Z1490,(R u127 Z2850 127),Z4030⟩,⟨Z701,(R Z1850 u104 104),(R u64 (R u63 Z3270 63) 64),Z4118⟩,⟨(R u82 Z999 82),Z2233,Z3642,(R u82 Z999 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1262,Z2673,Z3929⟩,⟨(R Z510 u66 66),(R u64 Z1624 64),(R (R Z2938 u59 59) u61 61),Z4050⟩,⟨Z815,(R u98 Z1950 98),Z3352,Z4134⟩,⟨Z1063,Z2271,Z3735,Z1063⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1296 18),(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨Z568,(R u34 (R Z1729 u2 2) 34),Z3003,Z4068⟩,⟨(R u82 (R u65 Z859 65) 82),Z2080,Z3488,Z4154⟩,⟨(R Z1126 u94 94),Z2374,Z3799,(R Z1126 u94 94)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2788,Z3999⟩,⟨Z625,(R u103 Z1789 103),(R (R Z3123 u92 92) u128 128),Z4086⟩,⟨Z934,(R u98 Z2163 98),Z3579,Z934⟩,⟨(R Z1181 u95 95),Z2499,Z3861,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1227,Z2621,Z3912⟩,⟨(R u65 Z450 65),(R (R Z1499 u95 95) u125 125),Z2889,Z4034⟩,⟨(R Z720 u94 94),(R Z1875 u39 39),(R u64 (R u63 Z3274 63) 64),Z4122⟩,⟨(R u82 Z1012 82),Z2252,Z3668,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1268,Z2681,Z3934⟩,⟨Z522,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z2959 u123 123) u125 125),(R Z4055 u109 109)⟩,⟨Z819,(R (R u103 Z2008 103) u104 104),Z3412,Z4138⟩,⟨Z1070,(R (R Z2299 u47 47) u61 61),Z3741,Z1070⟩⟩,⟨⟨Z287,(R (R Z1337 u92 92) u94 94),Z2736,Z3959⟩,⟨Z595,(R u98 Z1736 98),Z3012,Z4072⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2119 34),Z3495,Z4158⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 Z2414 127),Z3806,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z401 u104 104),Z1399,Z2799,Z4009⟩,⟨(R u15 Z634 15),(R u40 (R u34 Z1800 34) 40),(R (R Z3224 u125 125) u128 128),Z4094⟩,⟨Z951,(R (R Z2195 u47 47) u59 59),Z3594,Z951⟩,⟨Z1190,Z2537,Z3875,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
