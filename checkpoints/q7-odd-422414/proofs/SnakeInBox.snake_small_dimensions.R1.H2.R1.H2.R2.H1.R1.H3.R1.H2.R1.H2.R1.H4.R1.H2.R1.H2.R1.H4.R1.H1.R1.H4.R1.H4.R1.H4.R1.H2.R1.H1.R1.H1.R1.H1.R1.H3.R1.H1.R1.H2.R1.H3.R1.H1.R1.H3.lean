import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (lf 548871) (lf 63225610018867) (lf 2007269) (lf 131951059927056)) (node (lf 113811198697611) (lf 1116994424494424216) (lf 132506990739632) (lf 16241279011)) (node (lf 10335993998) (lf 1679561) (lf 3482023) (lf 16241942642)) (node (lf 32438747504683) (lf 63228026216531) (lf 3490139) (lf 32438747504683))) (node (node (lf 9597689991) (lf 1089973376486105250) (lf 66528037642281) (lf 126454038577176)) (node (lf 5570453523) (lf 846779546229620890) (lf 66528306159701) (lf 11677810734)) (node (lf 10773348927599370633250) (lf 8486430125394151096454) (lf 3309863) (lf 15369683030)) (node (lf 1417261) (lf 14430036119) (lf 3539307) (lf 1417261))) (node (node (lf 5033287691) (lf 30239992635415) (lf 1630362445917274154) (lf 10469810204)) (node (lf 14429642887) (lf 139100906021045) (lf 66528306077753) (lf 133053121708086)) (node (lf 56628540203047) (lf 58829174300683) (lf 3522871) (lf 15436914790)) (node (lf 26941189349415) (lf 12765570287405265141786) (lf 3375481) (lf 26941189349415))) (node (node (lf 918820095555379338) (lf 3825655849) (lf 1080994217999302828) (lf 1335363)) (node (lf 14698127515) (lf 1441222253261226016) (lf 1056863) (lf 13825065027)) (node (lf 3288670247) (lf 5302214727) (lf 3227973) (lf 16107044970)) (node (lf 62125695688745) (lf 6376087639) (lf 3539327) (lf 62125695688745)))) (node (node (node (lf 1335431) (lf 32439284424723) (lf 1612345848116297798) (lf 85772107743256)) (node (lf 7600842263877932630150) (lf 32439015923739) (lf 1666395641519816786) (lf 16912449571)) (node (lf 2214797329) (lf 1630279) (lf 3211535) (lf 16913031292)) (node (lf 58827831894059) (lf 119861130453186) (lf 3309923) (lf 58827831894059))) (node (node (lf 10134610055) (lf 7852204085) (lf 136905372803303) (lf 136349643374616)) (node (lf 1237015) (lf 4094124077) (lf 68727597867093) (lf 138550143057966)) (node (lf 1417385) (lf 7047028807) (lf 3359023) (lf 133055269191766)) (node (lf 7315267629) (lf 1761433) (lf 3285391) (lf 7315267629))) (node (node (lf 9597722763) (lf 1396146124410372118) (lf 62129722712141) (lf 131951865233436)) (node (lf 1253401) (lf 139100905971869) (lf 1693423836756508728) (lf 13087752250)) (node (lf 88859811084653856798556166) (lf 120410416439435) (lf 3506491) (lf 16108003440)) (node (lf 1360113478899417102) (lf 120410684874907) (lf 3187075) (lf 1360113478899417102))) (node (node (lf 43433863536651) (lf 3825639449) (lf 1974447) (lf 14362001443)) (node (lf 14698373275) (lf 614467) (lf 1056893) (lf 14630469699)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 3408207) (lf 133057014022256)) (node (lf 3288702993) (lf 63229100089443) (lf 95667175669776) (lf 3288702993)))) (node (node (node (lf 106663500660870) (lf 92487031301390908245950482) (lf 15504007335) (lf 100065759117336)) (node (lf 96766755192972) (lf 1414162721943142426) (lf 134706483585203) (lf 11677491246)) (node (lf 352291) (lf 47834057990151) (lf 3178789) (lf 126457662455886)) (node (lf 90068884478223274941366282) (lf 1761367) (lf 3457383) (lf 90068884478223274941366282))) (node (node (lf 13355901063) (lf 12685058227) (lf 8855486620552901755048) (lf 95667980976156)) (node (lf 47832447000599) (lf 68723570860077) (lf 139104933028083) (lf 113261912113206)) (node (lf 1876141) (lf 1908937) (lf 3522863) (lf 15369715802)) (node (lf 15906218155) (lf 1646745) (lf 3457393) (lf 15906218155))) (node (node (lf 13624270987) (lf 828762948696850582) (lf 59930564993069) (lf 11677319203)) (node (lf 1269787) (lf 4094107697) (lf 136905574121656) (lf 12483076154)) (node (lf 100616656707719) (lf 630859) (lf 3375425) (lf 16644874360)) (node (lf 96218744414351) (lf 1794205) (lf 3416479) (lf 96218744414351))) (node (node (lf 9731956875) (lf 8120639513) (lf 131956832059566) (lf 1335397)) (node (lf 33537319477275) (lf 1663171) (lf 3162371) (lf 1876163)) (node (lf 11342766217) (lf 7583948873) (lf 3408215) (lf 138554706460786)) (node (lf 7583703057) (lf 1089996469384528034) (lf 13087408144) (lf 7583703057)))) (node (node (node (lf 4764852231) (lf 133603213615283) (lf 62129454243881) (lf 117657945423896)) (node (lf 3422740499) (lf 846779546229620890) (lf 134156727763122) (lf 119858445107246)) (node (lf 1400995) (lf 113812943986823) (lf 3309861) (lf 136353267253326)) (node (lf 102816082649227) (lf 1540282755446259734) (lf 3391851) (lf 102816082649227))) (node (node (lf 900812294652502150) (lf 16443187381) (lf 59930564976683) (lf 13087506460)) (node (lf 12282175639) (lf 8389107757) (lf 1117027414004498612) (lf 15369420854)) (node (lf 30239724216359) (lf 50033081294923) (lf 3391797) (lf 133055537627226)) (node (lf 15906349229) (lf 50033349713947) (lf 3506547) (lf 15906349229))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 110016824881924623227781164) (lf 12482723875)) (node (lf 50031738707987) (lf 8657444897) (lf 1711438235534524476) (lf 131953878499386)) (node (lf 127005875298439) (lf 13758980237) (lf 3522881) (lf 131956831289446)) (node (lf 792729753094504590) (lf 1679517) (lf 3408255) (lf 792729753094504590))) (node (node (lf 11745239183) (lf 136901614297241) (lf 7584194609) (lf 868387)) (node (lf 10335993998) (lf 630851) (lf 3293443) (lf 1597546)) (node (lf 15637881001) (lf 1728595) (lf 3539287) (lf 15637881001)) (node (lf 132503030800529) (lf 958565) (lf 9664503824) (lf 132503030800529))))) (node (node (node (node (lf 548875) (lf 32439150206995) (lf 1892455) (lf 133050571571216)) (node (lf 11745222791) (lf 1531963) (lf 1990771) (lf 16241680498)) (node (lf 18143888220177) (lf 1876169) (lf 3514795) (lf 16643981379)) (node (lf 58827026571307) (lf 50033618214931) (lf 3318163) (lf 58827026571307))) (node (node (lf 10134560903) (lf 3825639475) (lf 108807456308923179341512744) (lf 10201415704)) (node (lf 46732801122323) (lf 102816283967642) (lf 66528306159669) (lf 131953073193006)) (node (lf 1384611) (lf 8486466154191170060422) (lf 3162411) (lf 126458199326806)) (node (lf 3288703019) (lf 118211594469526) (lf 3178861) (lf 3288703019))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 1630361895557480490) (lf 15369207836)) (node (lf 14429905047) (lf 103916399599773) (lf 1693423836756607080) (lf 136351656640566)) (node (lf 56628003266567) (lf 58829979607051) (lf 3359035) (lf 868453)) (node (lf 26941189349391) (lf 14698569931) (lf 3408249) (lf 26941189349391))) (node (node (lf 918828892453707914) (lf 3825655833) (lf 1135037413527748780) (lf 1597603)) (node (lf 102814874558603) (lf 11806492700915523780640) (lf 25636634718) (lf 13826023502)) (node (lf 3825541159) (lf 5302214671) (lf 3293509) (lf 16241279082)) (node (lf 3288719377) (lf 6376087631) (lf 83572547584016) (lf 3288719377)))) (node (node (node (lf 1597575) (lf 63225878470707) (lf 1612345848116297766) (lf 10200834072)) (node (lf 2214731791) (lf 1414163272303001642) (lf 1666395641519816754) (lf 16912769148)) (node (lf 1297054836503805968) (lf 47834058006599) (lf 3293455) (lf 117661569302606)) (node (lf 58827026554891) (lf 133055269986498) (lf 3342691) (lf 58827026554891))) (node (node (lf 11208351879) (lf 7852236853) (lf 136904835915945) (lf 138548666662936)) (node (lf 30238247673875) (lf 4094124061) (lf 68727597867061) (lf 102266795671606)) (node (lf 1482921) (lf 860233) (lf 3408175) (lf 136353804124246)) (node (lf 7315365933) (lf 16711868617) (lf 3375473) (lf 7315365933))) (node (node (lf 10403029131) (lf 101717107957927) (lf 62129722712109) (lf 133051376877596)) (node (lf 31338296188951) (lf 139100905906333) (lf 16712114409) (lf 113262180548666)) (node (lf 88859811120682653817520134) (lf 927853687049044106) (lf 3522875) (lf 16241279077)) (node (lf 1360113478899384334) (lf 120410617757850) (lf 3219847) (lf 1360113478899384334))) (node (node (lf 43433863536647) (lf 8120639541) (lf 1892559) (lf 14362632278)) (node (lf 120409073868939) (lf 680003) (lf 8658034801) (lf 14631329882)) (node (lf 7046897705) (lf 113813011087502) (lf 3440975) (lf 136355548954736)) (node (lf 7583703085) (lf 106993846205060452603936802) (lf 100065222246416) (lf 7583703085)))) (node (node (node (lf 1105927) (lf 92487031319405306755432466) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 96766755192968) (lf 103916399648939) (lf 133605898215603) (lf 13087653934)) (node (lf 417827) (lf 56630151012359) (lf 3195173) (lf 13825294414)) (node (lf 90068884532266470469812234) (lf 47834326425623) (lf 3211625) (lf 90068884532266470469812234))) (node (node (lf 13356032135) (lf 12148170901) (lf 9150634525732254580904) (lf 100066027552796)) (node (lf 47832446984211) (lf 68723570860061) (lf 136905641320629) (lf 117659958689846)) (node (lf 1876149) (lf 1646729) (lf 3162419) (lf 126458467762266)) (node (lf 12685025453) (lf 2039961) (lf 3482023) (lf 12685025453))) (node (node (lf 11476885643) (lf 101167352135846) (lf 68727060930637) (lf 11678277678)) (node (lf 50029725442067) (lf 4094107681) (lf 2072701) (lf 15369453626)) (node (lf 127005875314855) (lf 7315497035) (lf 3408193) (lf 16912449637)) (node (lf 11745452199) (lf 16980336845) (lf 3539325) (lf 11745452199))) (node (node (lf 113809185431691) (lf 101717107974297) (lf 1974385) (lf 1876131)) (node (lf 846763051944411276) (lf 1728707) (lf 3187075) (lf 15435874371)) (node (lf 15637749927) (lf 5302198289) (lf 3424599) (lf 138555109113976)) (node (lf 97318524526737) (lf 827491) (lf 113259361976336) (lf 97318524526737)))) (node (node (node (lf 2617434119) (lf 133603213631667) (lf 66527500755017) (lf 119856968712216)) (node (lf 5570224147) (lf 103366643826858) (lf 133605831098546) (lf 11677769774)) (node (lf 1466531) (lf 118211393151111) (lf 3326245) (lf 138552290541646)) (node (lf 783720904639398026) (lf 12617996332616565440534) (lf 3441003) (lf 783720904639398026))) (node (node (lf 1138699) (lf 16443220149) (lf 58830516477995) (lf 113260167282716)) (node (lf 14429659287) (lf 8389107741) (lf 1135041812513980596) (lf 126456051843126)) (node (lf 56628003282983) (lf 58829979623499) (lf 3359031) (lf 136354072559706)) (node (lf 15906218125) (lf 1558297154224275530) (lf 3277173) (lf 15906218125))) (node (node (lf 112709673787531) (lf 1515577) (lf 139104396091597) (lf 12483584058)) (node (lf 50031738707979) (lf 1441222253529727024) (lf 1711438235534458940) (lf 133053390143546)) (node (lf 6715398561535624495238) (lf 1941709) (lf 3547567) (lf 133056342933606)) (node (lf 1450033) (lf 2072733) (lf 3441023) (lf 1450033))) (node (node (lf 13892722831) (lf 833265998702641304) (lf 7584161841) (lf 1335402)) (node (lf 1261718) (lf 11953940565911115726914) (lf 3326211) (lf 16107044931)) (node (lf 15637749897) (lf 50033618231379) (lf 3359067) (lf 15637749897)) (node (lf 797232803100295312) (lf 1876195) (lf 15369109520) (lf 797232803100295312))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878454323) (lf 57731273252903) (lf 136349106503696)) (node (lf 13892706439) (lf 33539064487979) (lf 64329148424243) (lf 16643981347)) (node (lf 2214830105) (lf 1876173) (lf 3547567) (lf 16644595832)) (node (lf 58827831877675) (lf 63228026183699) (lf 3514795) (lf 58827831877675))) (node (node (lf 11208302727) (lf 7852171315) (lf 108807751456828358694338600) (lf 131951596797976)) (node (lf 12080840853) (lf 1548349) (lf 68727329415253) (lf 133052584837166)) (node (lf 1417379) (lf 1646665) (lf 3244331) (lf 14362165334)) (node (lf 4094009387) (lf 1761481) (lf 3244397) (lf 4094009387))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 1941613) (lf 126454307012636)) (node (lf 118209782145159) (lf 139100906021037) (lf 13872528070710125199416) (lf 138550679928886)) (node (lf 56628540137479) (lf 99739700883462732043010058) (lf 3391803) (lf 1876074)) (node (lf 25841409253391) (lf 14698569883) (lf 3424633) (lf 25841409253391))) (node (node (lf 1171471) (lf 8120639543) (lf 1974503) (lf 13825064995)) (node (lf 12550627467) (lf 1597507) (lf 8658067577) (lf 14362001475)) (node (lf 7046766631) (lf 43435743043599) (lf 3342661) (lf 16643981418)) (node (lf 7583703087) (lf 6376054863) (lf 85771570872336) (lf 7583703087)))) (node (node (node (lf 1335435) (lf 63225610002451) (lf 1612345848116068390) (lf 10939990040)) (node (lf 792713258540826760) (lf 1414163272303001626) (lf 1666395641519685682) (lf 100067235512366)) (node (lf 1335331) (lf 56630687899719) (lf 3293473) (lf 119860592590926)) (node (lf 58827831861259) (lf 133055538421954) (lf 3359079) (lf 58827831861259))) (node (node (lf 13355835527) (lf 93091568025198314593337364) (lf 136905372803273) (lf 10469269532)) (node (lf 47830433718291) (lf 8389107771) (lf 66528305913909) (lf 12214362166)) (node (lf 1876137) (lf 1646791) (lf 3440943) (lf 138552827412566)) (node (lf 12684992683) (lf 16711868569) (lf 3408241) (lf 12684992683))) (node (node (lf 10403045515) (lf 101717107957911) (lf 68726792478797) (lf 136349911810076)) (node (lf 10268893321) (lf 851282596235411612) (lf 16712114361) (lf 117660227125306)) (node (lf 100617059377319) (lf 981896882577490058) (lf 3277117) (lf 16242221170)) (node (lf 1360112928808026126) (lf 1794253) (lf 3375485) (lf 1360112928808026126))) (node (node (lf 9961448974183116652550) (lf 3825541145) (lf 1892527) (lf 14630469667)) (node (lf 981886983818403978) (lf 811075) (lf 1056889) (lf 827459)) (node (lf 11879653543) (lf 7583948877) (lf 3457359) (lf 138554572243056)) (node (lf 3288670225) (lf 106994141352965631956762658) (lf 102264245534736) (lf 3288670225)))) (node (node (node (lf 1543626759) (lf 102816619602099) (lf 1908841) (lf 13087473688)) (node (lf 96766755176584) (lf 103916399648923) (lf 134156727894226) (lf 113261375242286)) (node (lf 811043) (lf 56630687883271) (lf 3227941) (lf 131955220676686)) (node (lf 102816082665643) (lf 1540282755446358086) (lf 3342697) (lf 102816082665643))) (node (node (lf 84122371432583) (lf 16443154611) (lf 9150666052578913616040) (lf 102265050841116)) (node (lf 47832446984199) (lf 4094074909) (lf 139104664576181) (lf 119858981978166)) (node (lf 1026919682631073954) (lf 15638012041) (lf 3277107) (lf 14630600794)) (node (lf 11879686285) (lf 136353804779672) (lf 3391859) (lf 11879686285))) (node (node (lf 13624369291) (lf 101167352135830) (lf 68727060930605) (lf 12214255651)) (node (lf 50029725442059) (lf 4094042145) (lf 1711438235534524524) (lf 126456320278586)) (node (lf 100617059360903) (lf 893005) (lf 3440961) (lf 16913309820)) (node (lf 11745452175) (lf 16980336797) (lf 3359103) (lf 11745452175))) (node (node (lf 9731956871) (lf 136901614297269) (lf 7584194665) (lf 15435874339)) (node (lf 10403111055) (lf 1859779) (lf 3195139) (lf 15436636262)) (node (lf 12416589993) (lf 7583948817) (lf 3473751) (lf 12416589993)) (node (lf 97318524493969) (lf 860261) (lf 117657408552976) (lf 97318524493969)))) (node (node (node (lf 4764917767) (lf 837769598330101922) (lf 66527500754985) (lf 10201374744)) (node (lf 3422773267) (lf 103366643826842) (lf 2007157) (lf 15369355310)) (node (lf 1859747) (lf 127008023044231) (lf 3162407) (lf 119861129461846)) (node (lf 837764100167843978) (lf 14430134471) (lf 3457387) (lf 837764100167843978))) (node (node (lf 1812062219) (lf 1499191) (lf 1630362445917470794) (lf 117658213859356)) (node (lf 100615582834823) (lf 95509714816837451367415836) (lf 1135043461982748852) (lf 12214681654)) (node (lf 56628540153895) (lf 58829979639883) (lf 3424567) (lf 138553095848026)) (node (lf 8707709976289488486540) (lf 1558297154224275482) (lf 3342709) (lf 8707709976289488486540))) (node (node (lf 95118293049483) (lf 3825655861) (lf 139104396091565) (lf 548899)) (node (lf 10537361547) (lf 1441222253529727008) (lf 16980549821) (lf 136351925076026)) (node (lf 8486285992611741450374) (lf 1679501) (lf 3178821) (lf 136354877866086)) (node (lf 3288719405) (lf 16980222109) (lf 3473791) (lf 3288719405))) (node (node (lf 11745222795) (lf 1116994424628740248) (lf 13577380161132188991536) (lf 16107044899)) (node (lf 1261710) (lf 1646787) (lf 3350935) (lf 16107724912)) (node (lf 8560118009301034123400) (lf 63228026200147) (lf 3391835) (lf 8560118009301034123400)) (node (lf 1466419) (lf 1908965) (lf 126453501706256) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 63225475784723) (lf 56631493189671) (lf 138548129792016)) (node (lf 13892968591) (lf 33539064422427) (lf 63228563054643) (lf 16644333688)) (node (lf 2214830097) (lf 125358017413314) (lf 3383707) (lf 16912449603)) (node (lf 32438747488267) (lf 133605361377491) (lf 3162467) (lf 32438747488267))) (node (node (lf 13355786375) (lf 4094107701) (lf 108807751488355205353373736) (lf 133051108442136)) (node (lf 12080873621) (lf 4094124085) (lf 68727329415221) (lf 136351119769646)) (node (lf 1482915) (lf 598087) (lf 3309867) (lf 131955757547606)) (node (lf 4094042157) (lf 2040023) (lf 3342701) (lf 4094042157))) (node (node (lf 5033517067) (lf 1396146674501730326) (lf 68727060930667) (lf 10469851164)) (node (lf 963870386017198214) (lf 139100906021021) (lf 1693423836756607032) (lf 12482797626)) (node (lf 88858040197222780681601030) (lf 120410416455883) (lf 3440955) (lf 16107044965)) (node (lf 1360113478899417126) (lf 14698504347) (lf 3449251) (lf 1360113478899417126))) (node (node (lf 43433863553039) (lf 66524279136281) (lf 1974479) (lf 13825761358)) (node (lf 14698111115) (lf 581699) (lf 8658067569) (lf 14362894422)) (node (lf 3825606697) (lf 52232104534031) (lf 3342667) (lf 16912449642)) (node (lf 62125695688721) (lf 1859683) (lf 10939924496) (lf 62125695688721)))) (node (node (node (lf 1597579) (lf 63225878437907) (lf 1612345298024710182) (lf 95667712540696)) (node (lf 79724123619464) (lf 1414163272302936090) (lf 1666395090623021106) (lf 102266258800686)) (node (lf 319523) (lf 56630687948871) (lf 3326241) (lf 15369617486)) (node (lf 90067113590792198824411146) (lf 7852433491) (lf 3424615) (lf 90067113590792198824411146))) (node (node (lf 11208417415) (lf 12416622771) (lf 136905372803241) (lf 10940022812)) (node (lf 47830433718279) (lf 68723570860085) (lf 112434676557187076642734132) (lf 13087719478)) (node (lf 1482925) (lf 13490512009) (lf 3457327) (lf 14630559834)) (node (lf 11611234445) (lf 2040009) (lf 3441009) (lf 11611234445))) (node (node (lf 11476787339) (lf 100617327796375) (lf 68726792478765) (lf 138548935098396)) (node (lf 828746454143238280) (lf 1135011022027194524) (lf 16712016057) (lf 119859250413626)) (node (lf 96218610196615) (lf 1679437) (lf 3350935) (lf 16643981413)) (node (lf 11879702695) (lf 2072795) (lf 3391869) (lf 11879702695))) (node (node (lf 9961593089371192508422) (lf 8120639529) (lf 1695919) (lf 14631067738)) (node (lf 1286173) (lf 1630403) (lf 1056881) (lf 1597541)) (node (lf 12416524455) (lf 5302231057) (lf 3490127) (lf 136355683172466)) (node (lf 7583703081) (lf 1035953273856082082) (lf 9664225296) (lf 7583703081)))) (node (node (node (lf 2617368583) (lf 133602945179827) (lf 66528037642343) (lf 113259898847256)) (node (lf 1812127763) (lf 102816351084699) (lf 134156727894194) (lf 117659421818926)) (node (lf 1368227) (lf 118211393167559) (lf 3260709) (lf 133054732320846)) (node (lf 102815948431499) (lf 1540282755446358038) (lf 3359083) (lf 102815948431499))) (node (node (lf 92919001391241) (lf 12685090997) (lf 59930565173291) (lf 10469531676)) (node (lf 10268893319) (lf 8389107765) (lf 139104933028021) (lf 12214640694)) (node (lf 1368103) (lf 1663051) (lf 3309875) (lf 131956025983066)) (node (lf 15906250925) (lf 52232909840411) (lf 3424627) (lf 15906250925))) (node (node (lf 13624500363) (lf 101167352037526) (lf 110016824868412175078228012) (lf 12215148598)) (node (lf 50031738724379) (lf 3825606689) (lf 14020102025498824900668) (lf 12483117114)) (node (lf 127005875364007) (lf 1679563) (lf 3473729) (lf 15435907174)) (node (lf 11745419407) (lf 2072781) (lf 3383707) (lf 11745419407))) (node (node (lf 96216999387271) (lf 136901614297257) (lf 62129722695729) (lf 15436374118)) (node (lf 10335993998) (lf 598083) (lf 3285391) (lf 868419)) (node (lf 11879653513) (lf 7583899665) (lf 3490135) (lf 11879653513)) (node (lf 132503030833297) (lf 893029) (lf 119856431841296) (lf 132503030833297)))) (node (node (node (lf 4765048839) (lf 1089971177462849698) (lf 66528037642313) (lf 15369175064)) (node (lf 5570256915) (lf 103366643761306) (lf 68727597867123) (lf 126455514972206)) (node (lf 434217) (lf 7896134315035445444742) (lf 3211559) (lf 14362124374)) (node (lf 837765199679471754) (lf 14430134423) (lf 3506539) (lf 837765199679471754))) (node (node (lf 2885804043) (lf 31339772796967) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 12282159239) (lf 103916399665309) (lf 2039929) (lf 131953610063926)) (node (lf 30239724199943) (lf 50033081278475) (lf 3473719) (lf 15435874405)) (node (lf 1433647) (lf 1558297154224209946) (lf 3252619) (lf 1433647))) (node (node (lf 95118293082253) (lf 31339772813337) (lf 132507057627309) (lf 1597475)) (node (lf 12550643867) (lf 1441222253529661472) (lf 139104597409980) (lf 138550948364346)) (node (lf 8486322021408760414342) (lf 1695823) (lf 3195205) (lf 138553901154406)) (node (lf 3288719401) (lf 138553096503452) (lf 3506559) (lf 3288719401))) (node (node (lf 13892706443) (lf 1116994424628641944) (lf 16175177905) (lf 16107462768)) (node (lf 1228942) (lf 1679555) (lf 3449251) (lf 16241279043)) (node (lf 1400875) (lf 63227623530515) (lf 3473755) (lf 1400875)) (node (lf 32439284441139) (lf 1941733) (lf 9664544784) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd60f881e50bd1 0x1dde08781150815 0x14b22c6c5d70b19 0x175c2a847798b8e) (w 0x156628285588ef7 0x17123bec0d10539 0x1e062aa877f8b8e 0x16be2e285c70b5d)) (q (w 0x130a2e2c5d70a51 0x17542714783882e 0x175c2ea47858a0e 0x16362c685c08f0f) (w 0x14623c4c5d70a85 0xbec09085630b06 0x1e3628085908f17 0x5bc12a478f881e))) (q (q (w 0x1e1e3c385c08f23 0x1e563c1879389c6 0x952294c77b0a51 0x16fc2d2479784b6) (w 0x71a22bc4570a2a 0x5fc14f47998282 0x794170479b81a2 0x1e7e2ef84e28f3b)) (q (w 0x19223d0c2ab0c99 0x2dc07f47a38556 0x1e9e0c481c88f4b 0x14ca3d4c11b0021) (w 0x48410885110b92 0x1eae06181008a67 0xb6a3d6c2650485 0x8e425e47af855a)))) (q (q (q (w 0x71c29487ae8f63 0x108423e47b383ca 0x9401c41e183c2 0x13242d7847c8f6b) (w 0x16be2728447082e 0x137a3bec2a50ef9 0x15423dbc1ad0362 0x12c424c47b98f12)) (q (w 0x1ef605d80fa8f77 0x3ec05c80bb0d65 0x1f0604380fc8f7f 0x1f0e373866b0021) (w 0x16cc2b647c580fa 0x15be2c2856e8adb 0x154a3e3c4ff0a79 0xb7c3e4c5cf0ba2))) (q (q (w 0x1f362eb857a8f97 0x1512281c5030a91 0x140c2c047cf8ba2 0x1bac33780108a07) (w 0x1f463e685cc8cdf 0x1f4e39e83e10e59 0x1f5634587090021 0x196e364865b0021)) (q (w 0x176c27147d781ba 0x1f661eb83068bb7 0xf9438e47db8762 0x1b9c3ed47dd87c6) (w 0x1fc38647df8e42 0x140429747e18cde 0x1f962ab81cb0fc7 0xffc20082cd09bd))))) (q (q (q (q (w 0x1ad23f3c1310266 0x1cc23f4c6b307c2 0x423f5c72107c2 0x1fb618386738ce6) (w 0x19ac38e80e70021 0x1fbe1f183e50dce 0x131a3f8c5d70a75 0x1fc42a847f38f02)) (q (w 0x7f414647f5848e 0x15ce2e385728fef 0x1fe635786570021 0x138c29785b30bb9) (w 0x14c23fdc1cb0a5f 0x15e40e585318a0a 0x15ae2b9856a8af3 0x1ff635982650e55))) (q (q (w 0x4023ffc5d10b9d 0x1fc07e4801810e 0x42402c0e51007 0x2014008480781ca) (w 0x195e35786570d62 0x145c10984f70a69 0x1c8433581348427 0xffc20084de89ef)) (q (w 0x1d5434581348a6b 0x48427e851a8d17 0x146e03e80fc89fb 0x19ae33586e7100d) (w 0xfec403c401092d 0x202e02782a29013 0x962406c0e90201 0x19ba407c1170236)))) (q (q (q (w 0x402408c0e901ca 0x2056072881380fa 0x205e17782f30745 0x125a22bc4570241) (w 0x17442be48198962 0x1caa40ec5711037 0x10a4391481f89da 0x1de429e48218e4e)) (q (w 0xc8e17783228ef3 0x1d6c411c3810e65 0xab4155864e904b 0xb7c3bd85d4904f) (w 0x1dee15d85d589c6 0x20a636a82ab0c89 0x20ae32582ab0db5 0x20b631882bb0d51))) (q (q (w 0x20be32382bb0ecd 0x194e32986930021 0x203e40b880f0021 0x199e37186670021) (w 0x1252053c233014d 0x572119c3fb0802 0x16142ef415d822e 0xff420084d08bbf)) (q (w 0x20ce28085b09063 0xa3a2cbc5d70b2d 0xa3a2a1c5070a86 0x9f22ebc2b30312) (w 0xb8213ec27f0256 0x1f94170427f83c6 0x16da3f2c4e103c6 0x5d40fd45b78b8e)))))) (q (q (q (q (q (w 0x13643e482dc83f7 0x1ad40a08732906b 0x1f960a087e4906f 0x10f441cc5970b99) (w 0x20f62e084c89077 0xa7241fc3ff08c5 0x170a420c22f046e 0x131426a85c38ffe)) (q (w 0x21163dc828c9087 0x1724278484785ba 0x48400285111093 0x21360c1818b1097) (w 0x7322dac5d10b69 0x9943b2484f8312 0x72429482de90a3 0x13840f182ad10a7))) (q (q (w 0x13cc278800490ab 0x13ce07080fc89e3 0x14aa2d6c7ff0b59 0x18a22a2c5450ba2) (w 0xa3a42bc26304ca 0x62435347b98f72 0x5040e648598dba 0x1416282854a90b7)) (q (w 0x4022a5c49f09b1 0x504207485d8152 0x218604280fe90bf 0x20f2431c26505c1) (w 0x105c264483d882e 0x155e280855690cb 0x211e27082ab108d 0x1c122abc5570b61)))) (q (q (q (w 0x13c07e45b184ca 0x16762d9859c90cf 0x11022d9c20b0519 0x17442cc48698312) (w 0x21ae1f484428b33 0xf2a436c5050515 0x131a437c2f105e6 0x127c38d4871893a)) (q (w 0x214043865290e7 0x1e9604287a4810f 0x180243ac3330129 0x79443bc6a303c6) (w 0x1dd443b4879837e 0x21ee22384da90ef 0xc1a43ec02f01fd 0xf2a18bc3a3062e))) (q (q (w 0x171c2c7487f870e 0x171e3c8815c8b1f 0x11f23c8c3cd060d 0x10de0e3840b086e) (w 0xc1a440c333060d 0xc6c1d14883874a 0x91c3bc81c6910b 0x221e1d783068ef3)) (q (w 0x16b626d85ad08f9 0x102a444c1290501 0x127c263458d8b1a 0x22361e688829117) (w 0x16ac2968591086d 0x14fc28384ff0a02 0x105c123853b0a7a 0x10de0a084e104ce))))) (q (q (q (q (w 0x20ec26d44ff83ce 0x1674220450189c2 0xf2c07a836a8a77 0x1ec1b5453d85de) (w 0x185427f87048a7f 0x30c05d83a70d5e 0x205c37a86f90152 0x194c23386fd08d6)) (q (w 0x1b9c29f85f108de 0x3c17786eb07c2 0xf843e144ff8016 0x171c12c45918cde) (w 0x185430680109077 0x13fe17884fe8c1b 0x223e38783e30e61 0x141e28385cd09b5))) (q (q (w 0xbec00288490ab9 0x212623683ee8abb 0x22460ff82091095 0x224e26e823b0979) (w 0x225638c83e30e75 0x199a091c1230021 0x3f244bc66f07c6 0xf8c358489980e2)) (q (w 0xf8c30d489b8d6a 0xdd439b489d8c2e 0x86c12c489f8bee 0x228e18083b49143) (w 0x1f7438683e10e15 0x229e1ab834c914b 0x22a639083e50e1d 0x22ae33383e50f85)))) (q (q (q (w 0xa8a456c0fb0052 0x76c24048af8436 0x1b9c1f286e29163 0x1c92459c3cd060e) (w 0x17ca45ac71307ca 0x1a5a45bc5f507ca 0x1c5245cc69507ca 0x1b3a45dc72707ca)) (q (w 0x18f245ec6cd07c2 0x22e245fc71d01ae 0x21dc23388b703c6 0x17cc0f186949183) (w 0x13fa461c87708ce 0x13fe17882f30a7a 0x14f639183e10e65 0x231634b83e10d31))) (q (q (w 0x231e30c83e10c35 0x232634682630c1d 0x21ea465c1410c41 0xf8439b48cd89c2) (w 0x8ec16748cf8e4e 0xfec1f744dd89ba 0x21fe43f80c687df 0x3fa18fc32d063d)) (q (w 0x211416f48d180fe 0x84e1098120908b 0x126a469c3570795 0x1e1c26348d58436) (w 0x235e24f878789c6 0xeec46cc81b0bb1 0xcfc2ae48db89c6 0xaec16e43398672))))))) (q (q (q (q (q (q (w 0x1fcc16e433f89d2 0xd6c23147f389da 0x2376074829c88c7 0x237e2218289091d) (w 0x141e1dd85070af5 0xe22bdc4470879 0x1572013c027065e 0xc1a197c38306f6)) (q (w 0x8ec14d48e18762 0x8401c48e3846a 0x3fa472c0950122 0x86c24b48e780f6) (w 0x3de03880f691d3 0x23ae0388059011d 0x177e27185df0aed 0x1744476c5d909c5))) (q (q (w 0x23be26a85cf8b9e 0x4022b2c56505f5 0x1f2426d48f180fe 0x15de2c2857691e7) (w 0xa4447ac5050bc1 0x156419f48f789c6 0x15062ad854091f3 0x156e27182450bc2)) (q (w 0xa3247dc2b30c61 0xbc0ae48fd8566 0x2406129825511ff 0x94c12a812b11fd) (w 0x17a61ba85e891ff 0xbea481c4170811 0x1f6435445618ac2 0x1a4c34e84e7120b)))) (q (q (q (w 0x24260b98430920f 0x12f22b1c56305f5 0x242e24a849b046a 0xb722eec5dd09c5) (w 0x109a486c271020a 0x596204840f02ca 0xf2a2c0c5850b01 0x23d4271458581d6)) (q (w 0x1a7c3ca86a291eb 0x23d647a828c921f 0x236627188d90779 0xef4488c0d101f5) (w 0x138c2ec85d10afa 0x3ec02680fe8afb 0x244e48786a68bb3 0x1ed248ac26305c1))) (q (q (w 0x4741f747b582e2 0x88608d822087df 0xe220adc11702b5 0x100425c438985e6) (w 0x12ee20084ba8973 0x87a1f8c11d07e1 0xbcc1c6421f8236 0x67608c819c871b)) (q (w 0xe2a0cdc1190335 0x45c0af438b85e6 0xc86177832082bf 0x1ec208dc11b0439) (w 0x100425e421d8802 0x67e08c819e897b 0x11821a6c2f10699 0xbc41a5446187fe))))) (q (q (q (q (w 0x10c61fe84308697 0x10ca21ac3fd0869 0x1fc043443387fa 0x1ec62008880810f) (w 0xc7a424c11d1091 0x4440c8431f85de 0x1e0e27587828323 0xd12211c3f50845)) (q (w 0x4440c9434585d2 0x10961fa84248327 0x12ba213c3f5084d 0x44c10844af87f2) (w 0x51e08781468423 0x63a22cc3f708b1 0x43c0a5418f8222 0x52608781488297))) (q (q (w 0xfaa1f6c11507d9 0x13ac0f043eb822a 0x14ce089853283c3 0xc5a3d9c4ef0f65) (w 0x4444264317902e 0xce61748338909b 0x1dea197c2eb065d 0x13e4002477b89d2)) (q (w 0x13ee27d800489f3 0x482002c4f50009 0x144c09044f58a22 0x144e28a81208a23) (w 0x48228ac5170241 0x14e411641218a32 0xbee2af82fa845b 0x8b2271c5e109c5)))) (q (q (q (w 0x17242c3422d8ba2 0x14662e4851c8a2f 0x1228ec5c90a45 0x172c28840058b96) (w 0xbee2e582fa8a23 0x1582289c5bf0a25 0x16a428a45238b7e 0x142e2c1850a8a2b)) (q (w 0x13e2286c5830a19 0x160c2b144f98b06 0x143e2a7850e8a73 0x4227dc54f09f5) (w 0x49c0084117822e 0x47608e8010824f 0x42086c10d0021 0x49400841198232))) (q (q (w 0x153e3308010824b 0x422afc6710021 0x1a0c00845618cee 0x160e33f80108ac7) (w 0x422c3c62f0021 0x19ec00845a98d0e 0x462f380108b7f 0x4d2004c0090269)) (q (w 0x198c09a400d801a 0xfb617683ec826b 0xfb21f5c2ed07d5 0xfcc1f543ed87e6) (w 0x1726378867287d7 0xfc22e5c2f507dd 0xfec42443f187f6 0x178620088928ba3)))))) (q (q (q (q (q (w 0x43208ec2f50239 0xb942a7410d8cbe 0x157e377855e8a9f 0x158209ac6f10269) (w 0x1c042b145618dea 0x160e37e85828ac7 0x16a22c3c6390b0d 0x1be42df45a98e0a)) (q (w 0x462f880108b7f 0x229a2f3c4e90f5d 0x1a74183462f85e2 0x35c47e46618d26) (w 0x135c16884c48cc7 0x20cc3ff85c108fa 0x19c62ee88ed0f0a 0x1ea2012c02502b9))) (q (q (w 0x18c2339c00d0012 0x1f3c331867787b2 0xfbc24a467b91da 0x18bc1b5467f8d26) (w 0x1a5446880870c5f 0x1aa2341c69907c6 0x1a0c2be468787ae 0xde434c839d073e)) (q (w 0xaac16e47af8712 0x19fe3d7867e9093 0x236a3d7c81b11d9 0x13a43544881867a) (w 0x1a4c27289049127 0xe9c1c448a78d3a 0x125445386a711b7 0x19fe34983ef0cfe)))) (q (q (q (w 0xfbc34e83d71215 0x1e0a453c6610d26 0x10743c548fd8b86 0xa4063441b8836) (w 0x10f2482c0fd01f6 0xcbc0908343089e 0x514203830d0a72 0xe641bd816304be)) (q (w 0x2c41cb855b0492 0x15dc2a0821b0d1a 0x1e7c271868f0b32 0x2314307867b11da) (w 0x7f41d383b30d2e 0x1944348869b0936 0xd3c34f869307de 0x1aa435086990cc2))) (q (q (w 0x97e33f88a70962 0xd3e1ec88fb09b1 0xa6c09780530335 0x1f642f084bd053a) (w 0xa740d6819a880f 0x1542453c2a30cf7 0x1a7420348fb8f0a 0x1df41de44078d26)) (q (w 0x23b42e6881b09b2 0x1244203477d8f0a 0x1a0a203c67f04be 0x1e14462839d073e) (w 0x1f64354834f0b9a 0x101c347869d0d26 0x19fc12f849d0cc2 0x1a1a12fc25f11b6))))) (q (q (q (q (w 0xd3e33086a709ca 0x97c1a784b11125 0xf34330425f8cfe 0x15ac1b4425f84be) (w 0x101e06880fc869f 0x11ac34a449180ca 0x15ec2ce85dc8ad7 0x15ea33fc6a10d46)) (q (w 0x37c14e46839072 0x20e615c84fc8d0f 0x35c26d87d1077d 0x2fc08e48938566) (w 0x165c1f3843c91b7 0x136c1bc85cd1216 0x1a741ec882d0a0e 0x162a48bc44709a6))) (q (q (w 0x13c0cd491989f6 0x3440bf88ae9237 0xcfc1df84411192 0x17342ac87cd0b2e) (w 0xaec08284db0ba6 0x1a3c48b83b30c1e 0x198435084471126 0x19dc350833d0d46)) (q (w 0x23ec17046778cc2 0x97c33b856a9193 0xb843c084c88cef 0x19dc232825e8f03) (w 0x245e1bc84988cef 0xf5c330491d83fa 0x19de33b891f8d52 0x1a623cbc1fd0f2d)))) (q (q (q (w 0x19de3308677079a 0x22ba1b0c3610879 0x15aa33dc21b0cf6 0xe8a2b5c69907c6) (w 0xf342b54921863a 0x15ae12f86610cee 0x97c48384650d45 0xe1419c425f8ad6)) (q (w 0x19de2ac82dc8ad7 0x141a3e8c7d10779 0xb72283c447067a 0x1f4426c48fb91f6) (w 0xb8a3e8c2b301ae 0xef2171c5d30ab2 0x174e26c8663090a 0x1df42da81fd0919))) (q (q (w 0x164c211466391da 0x24641f544238a22 0x1df603a80fe8b27 0x3fa483c0bf01fd) (w 0x114c3c549198152 0x2a407d445388aa 0x174a3c5c0d108ab 0x1f2c46645d381ae)) (q (w 0x20b426c47cb8576 0x248e01683a2919b 0x127c3e886630d1d 0x235a331c3d90c62) (w 0x1a5c1d4860f04e2 0x1a9433086630702 0x1a6448f86a704be 0xf761ee83068cc7)))))))) (q (q (q (q (q (q (q (w 0x1a3e068806501f1 0xe5a3e8c4fd0b4d 0x24961e0891f8f16 0xef2493c44709a9) (w 0x541b4492986f2 0x125a495c3110732 0xde424a44b5896a 0x16241f5492d872e)) (q (w 0x24860628920925f 0x249a498c4fd0b29 0x56412c4927893e 0x24d607480fa9267) (w 0x24de15182c50335 0x23fe25e821d11fd 0xa8c14f8231043d 0x24ee3d482a29273))) (q (q (w 0x179a49ec55105c1 0x175249fc1ef04de 0xf444664941855a 0x1aa435386a5093e) (w 0x2202466c8ed0ffe 0x1a8446686990702 0xe52466c6a50d2e 0xde41ca4943861e)) (q (w 0x1a7c1f7830f1216 0x1a5c34e869308ca 0x251646685db0ae6 0x20b6318882d1219) (w 0x183a486c30f0731 0x156435383b1105a 0xf44466825f09c6 0x19fc28b83ec905b)))) (q (q (q (w 0x1a8415c833d09ea 0x12ac254845309b6 0x13243c384170842 0x1a6c1d8860f04e2) (w 0x1aa435386510d22 0x23b43ff85db0efe 0x97c19284830d46 0x20b434c88cd128a)) (q (w 0x9bc0f782da905b 0x136425584a908a6 0xe9433148cd89b6 0x20b433083cd0cc7) (w 0xef2330c82d074a 0x23b42b9881b123e 0x1a5a416c3810bb6 0xf3c34c882d074a))) (q (q (w 0x198434e86930fb2 0x2a4486482d8d4a 0x34423280fb0d3e 0x23b42b9881b077e) (w 0x1a5c350833d0bb6 0x19841e786990cc6 0xdb406a832e8cc7 0xcf4440892b077e)) (q (w 0x15b41d286970d42 0x23b42ee85731036 0xc94328869b0bb6 0xf3c34c83db0c62) (w 0x1a8c330882d04be 0x86c12940d58cc6 0x144c29281908c63 0x95c11782208a27))))) (q (q (q (q (w 0x2fc0ac866184b2 0xeae1d583068cc7 0xb7a416c2ad05b9 0x9d4268491f855a) (w 0x87c14d492b896e 0x13d428e818e928b 0x176c2db8488928f 0x252e1bc88d29293)) (q (w 0x1a744a6c3cd110d 0x253e06a86990d26 0xc7a2b5c37d0ad5 0xe044a149518062) (w 0x24922efc5df1287 0xcf43cf85770b02 0xe9c34b83810d42 0x249606a86a5129e))) (q (q (w 0x117c4a7c1f70901 0x254e10d829c88bf 0x137a1d5c3d30755 0xe2424a495588ba) (w 0x25661d7825e92af 0x240206ac0d5124a 0xacc2e949258436 0x256e03d80fc8ba7)) (q (w 0x5724aec49d09a1 0x122a4afc42f0852 0x102a253c4a70402 0x14ca09ec41d027a) (w 0xd5c18349618446 0x259624e895692c7 0x1e7c24e85771259 0x15407e492d921e)))) (q (q (q (w 0x25a605c825492cf 0x10223c9c7930991 0x634221496b8656 0x25b62bb85b8831b) (w 0x244e24e84b11225 0xe524b7c381072d 0x127c48749718702 0x25d624f87f292e7)) (q (w 0x20f24bbc7a90539 0x140c147483d8f0a 0x1294056855c8a07 0x12241cb801d061a) (w 0x1a5c307838112e2 0x1a4434d83a70766 0x16dc1a1833b0ca2 0x1e7c2ed867f0aee))) (q (q (w 0x11ac34f86a507d2 0x35434a84670d42 0x7634c89590d52 0x1ffc23389270d45) (w 0x1a8400e86a711da 0x2b635480d50d2a 0x119c1d28965121d 0x1a54349846b07de)) (q (w 0x97c00e86a701aa 0x1a9a00ec0ad0d4a 0x1a74349894d12e6 0x1aa423586a5003a) (w 0x7606a869508ce 0x24b4054808701fd 0xebc1d286a70d2e 0x119c349846b07de)))))) (q (q (q (q (q (w 0x7412f80d50d2a 0x21e1d787d8803b 0x74056c6930d3a 0x1a743ec801c861b) (w 0x7f4129433b8d26 0x99c247868d094b 0xec434b860f0702 0x4dc12d833b074a)) (q (w 0xfa420b840b0992 0x1a7c2c785b70efe 0x1a9c23585db0d42 0x35434a86a3061a) (w 0x1a5423386990d4a 0x244c4ab430d81aa 0x1a4c1d2846b07de 0x97c00e80d50d2a))) (q (q (w 0x35434a8467061a 0x13a400ec01d079e 0x13b435340d58d52 0x7606a80ad003a) (w 0x137a056c505051d 0x88412940d5836e 0xcee05c80fe861b 0x4021f7c0d70779)) (q (w 0x14740c946518182 0x9c4361467f89ea 0x1a6e15d86c48d27 0x114a351c2b309b5) (w 0x1fe2210c41f0842 0x77c27a445381ba 0x1ee448f490f83ba 0xf6418347b9855a)))) (q (q (q (w 0x24b61aa84589227 0x1fe24acc0e90795 0x18ca4b2c6b9001a 0x1a6e1ec83d70d36) (w 0x14ca4b2c00912c9 0x37c07e49738142 0xc3c1a7894292f3 0xf0440e8394869f)) (q (w 0x25f607287f892f7 0x9a4b2c6b912c9 0x9e047809102ee 0x1e060f284170f01) (w 0x2540bd833511c9 0x864259849692ff 0xa6c072819a9303 0x175e06b85d69307))) (q (q (w 0xb824c2c0290f51 0x8d408d47f58fea 0x135a4c3c49b092a 0xcb41904989889e) (w 0x7624c5c3a30643 0xe1c24d498d83b6 0x125411a849a931f 0x6944254991870e)) (q (w 0x264408d849a9327 0x66449c4995870e 0x1fd613187f4932f 0x3fa2a2c545051d) (w 0x41c16f49998182 0x214483499b8556 0x267607380fc920f 0x4ac0b7822104a9))))) (q (q (q (q (w 0x212a4cfc66102ba 0x12324d0c1430276 0xf241b549a38416 0x269641887508793) (w 0x71a4d3c5b50919 0x82c12149a98a62 0x24560f289149357 0x212a4d6c529038d)) (q (w 0xc82425c2ed07e6 0x1982016c3a3005a 0x67a190c99f0056 0x62442a49af809e) (w 0x26c60f1891e90ab 0xa724d9c0bf0f85 0xe2c2c24937926e 0x26de00380c6936b))) (q (q (w 0x71c14581370949 0x1ea2252c5310a0a 0x26e612b8253017e 0xabe0ff82af0515) (w 0x26ee27080b10fe9 0x2dc33749bd8212 0x27061ec88e0937f 0x19407f49c38dd6)) (q (w 0x15442e281cb138b 0x18fc08382bb05be 0x1f6c39e89bf1386 0x1fac27089bd0c36) (w 0x3fa4e1c3e10dd6 0x1cd24e3c07b137e 0x18fc4bc88bd0312 0x98c4dd8779020a)))) (q (q (q (w 0x1ec4e388c70162 0xf8445289c30bee 0x79423388ce8ef3 0x21523bcc8a50ef2) (w 0x11ac29e4855820e 0x22943bc88bd8282 0x19bc042887c8ef3 0x22943bc86b51372)) (q (w 0x16423bcc3e10dd6 0x127c39e487d817e 0x1f743f049bb8e72 0x21f407f808507c2) (w 0x2143f049c3914a 0x1f7645287dd01fe 0x26fc46388bd1379 0xf8445281e30fba))) (q (q (w 0xdaa3eec9c30fd2 0x221c1ab835d004e 0x17dc03d89c704fa 0x1bac45287eb0fba) (w 0x9f64e1877907c2 0x135a3bcc3e90e69 0xcb419147dd888e 0x259a45ec46b0fc3)) (q (w 0xdaa4dec8a500fe 0x1fc00389bd117a 0x9f6452827d117b 0x23124dec0dd01f9) (w 0x9f6452827d08de 0x23a24dfc3e90915 0xdd42f649c38962 0x7324e4c6cb138f))))))) (q (q (q (q (q (q (w 0x5043fd452f8a5e 0x272e06f80fa8ff7 0xa7a4e6c4ef0ed9 0x21b427149cf81d2) (w 0x149a4e8c2ad10db 0x158a4e9c18f09f2 0x27563a6800d0012 0x1b4c00680090cb5)) (q (w 0x276607482a293af 0x2dc4edc08301fd 0x764236815e93bb 0x277e072829e82bf) (w 0xaec08382e310f5 0x87610e849685c7 0x49a4f0c02b01fd 0x3ea4f1c07d0106))) (q (q (w 0x1dfc43849e58172 0x27a6162894493cf 0x7624f5c0830201 0x160a0bac17502de) (w 0x278412c49ed86ea 0x205c02982970232 0xe1c07649e18172 0x27c606180fe93df)) (q (w 0x1b624f9c5d1092d 0x11bc4c549f59392 0x162c1f649f788da 0xe943ec49f989fa) (w 0x27f61ec888293f7 0x20c03c807d0021 0xf2c469834a93ff 0x27ae06089ea8697)))) (q (q (q (w 0x664074886f0232 0x280e061880e9403 0x30c0388075101d 0x281e4398716940b) (w 0x2826303849f0c05 0x39407e804f053d 0x283623285ca9417 0x261607e89850539)) (q (w 0x1aea507c4b109bd 0xc3c35d4a1187d2 0x261650589849427 0x1182505c3750c2d) (w 0xb0414d446186b6 0x285e06380fa942b 0xf7a48bc49d122d 0x118426f4a198602))) (q (q (w 0x1de03b81d888c3 0x24220a7c1f5029e 0x12ec484c4d10662 0x287620b847c9437) (w 0x11942194a1f83ca 0xcf41df44338902 0x5e419884349443 0x47c10844cf899e)) (q (w 0x13e429085370296 0xa2c1478017013a 0x17143c481c70392 0x47e0c482db0aa2) (w 0x1e240e4803d051d 0x47c2a882118b8a 0x84208fc18905b6 0x62421f42118312))))) (q (q (q (q (w 0xfa43c785dc8a6f 0x288e08b89b88f1f 0x1d9a512c0e7022d 0x203c3e14a27867a) (w 0x25bc4b6848e9453 0x3945144a2b8702 0x1aca516c0c30f56 0xd7c1f2889b111a)) (q (w 0xfc2517c6b90d5e 0xbd42e843f185ea 0x9f61c8827c8ba3 0x118a518c39f0711) (w 0x30c4d9446387fe 0x258e17889629367 0x152a48fc4e9123d 0x139c43d454b89ca))) (q (q (w 0x25be1f0896e90f7 0x250a519c0b70ef9 0x454425494387c6 0x287e2758a1e9097) (w 0x177a485c2331215 0x4444e945df87c6 0x2426418890893a7 0x235a3cac4eb0f29)) (q (w 0x139c3e548d789ca 0x20d627488348f97 0x10824bdc3e112f5 0x43c4d0442187ea) (w 0x106e1fa841a9343 0x19c2171c4ef05c5 0x4d4339467189ca 0x25c61f089708ce7)))) (q (q (q (w 0x1ee2493c4eb124d 0x13a44d847b989d2 0x245627789149363 0xd3a440c3e31101) (w 0x13a44a0434f87ca 0x274627489d09283 0x1e02171c1f105c5 0xaac2ea478189de)) (q (w 0x1aec48686b0946b 0xd32486c46d08de 0x125a02ac055078e 0xa44914a37897a) (w 0x28e60aa86609247 0x3b251dc3e90815 0x28fe0808a3d800e 0x103200fc01f028d))) (q (q (w 0xc3c3af440d861e 0xa412b4a418e36 0x75e0eb80fe9487 0x95a522c51b1371) (w 0xdd438841d783ae 0xdd43024a478bfa 0x20c2c14a498e32 0x42525c0ff0bb2)) (q (w 0x1dca526c66706ea 0x3fa527c75f082e 0x24c42124a5180f2 0x294e2088496884b) (w 0x295644c804b011d 0x10a42684a5780e2 0x26e40aa811694b3 0x2400685a894b7)))))) (q (q (q (q (q (w 0x26cc40b4a5d8ea2 0x110a52fc00b0f86 0xcd401c4a61867a 0x298e10d821c866b) (w 0x18c451b81530b95 0xe042444a658436 0x299e25c89548913 0x18c2534c4150901)) (q (w 0x1d52535c92502da 0x29b63a8874d093e 0x16a43ea849f13a9 0x27565368009001a) (w 0x92e0ec824b0535 0x29be30183750e2d 0x472538c3750e35 0x29ce1fd8009001a))) (q (q (w 0x181a53ac2150ce5 0x127c3b44a7194e2 0xdd42f24a778eda 0x29ee0d2894694f3) (w 0x240a2a6c5150a99 0x105c2624a7d87d2 0x2a061c3849494ff 0xa8c14f82c314e9)) (q (w 0xafc10a82989507 0xafe10d829a8533 0x86c318802f04a9 0x54453a8254950b) (w 0x12e426f4a87805e 0x205c19683069513 0xdb42b24a8b8746 0x2a3e1e28388951b)))) (q (q (q (w 0x290a548c4b908c1 0x25b42464a438056 0x38e071829892db 0xa6627285cf0a95) (w 0x245e1de891709b1 0x1e7c3c285810b9a 0x2a5625d84d09527 0xa7254bc20b0489)) (q (w 0x7942d64a998582 0x16b620b84470576 0x183c23386250c46 0x11ac23786090c42) (w 0x2274463888307b2 0x2a6e27286150c3e 0x11bc31285ad0c1d 0x188c31084e508ce))) (q (q (w 0x18a430c83e50c2e 0xf44304846b110e 0x18ac1e686150c3e 0x185430f888d079e) (w 0x16b41d388c68b5b 0x2a7454d8628953b 0x27ec3154a9b8b5a 0x187c2d688c71536)) (q (w 0x223444e45ad8c2a 0xf9430c86150c3e 0x18322d6c5ad0c2e 0x2fc306489d8182) (w 0x1ffc2a888cc9537 0x2a7627288ed0f0a 0x14a60e4852905b5 0x1ac254fc0090231))))) (q (q (q (q (w 0x1342550c7110282 0x19c38b4aa38962 0x1aac0c486bc954b 0x2aa60068010954f) (w 0x1d0400680090ac1 0x26a64d484e29557 0x2ab636181410eb9 0x234e1c388d31515)) (q (w 0x264a557c4e70bb9 0x264e0e581c7007e 0x12d2558c9ad05b5 0xa407d4ab38432) (w 0x2ade0f282de956b 0x48255cc2090491 0x8a61fc81630452 0x1d5a4d1c3811345))) (q (q (w 0x72c3d386bd0282 0x2af62f387669577 0x2afe2f389cd05b5 0x23ce2f384e911e5) (w 0x2b0627784ed0ed5 0x2382561c4470a6d 0x1c8431e83d90dce 0x2322563c3a9158b)) (q (w 0xbcc48548c984ca 0x17440cd4ac985ea 0x222609788889597 0xc6604283190c5d) (w 0x3ea281c503077d 0xadc41c462f9366 0x26164c280fa9073 0x120c1864acd81be)))) (q (q (q (w 0x127c25589f8861b 0x72400b814a93f3 0x1e44bc414b838e 0x6e00d8148959f) (w 0x135a0a4c0df12b5 0x52a260c47d0982 0x3f20a5c4f50a32 0x7c2054ad180f2)) (q (w 0x10fa00fc4171206 0x37444c4ad38b3a 0x25a64b4861895ab 0x2b5e2238ad3155d) (w 0x2002056c0ad09c5 0x20c3e2480181a2 0x1c9c24e87dc8f8b 0x154c23489f30ffe))) (q (q (w 0xab427486e705ba 0x18623eec7250d9a 0x18f43e1810513ba 0x126c1c484f301ce) (w 0x172c3ee87c501fa 0x98c1d986188fbb 0x1f7456dc7fd15b3 0xe2424d47dd8d66)) (q (w 0x1f7623687dc95bb 0x1f1c30c8263152d 0xa343f7854713ba 0x3f405480d111ea) (w 0x11bc3e2870b01fe 0x1ca410582ad09d2 0x1f763ee86cd0d66 0xefa56fc8a50f09))))))))) (q (q (q (q (q (q (q (q (w 0x245a21cc4db0872 0x1c9a48bc7ff1036 0xdd43854ae188d2 0x2b9643d872495c7) (w 0x23d2573c2630489 0x1ea4073846f114a 0x3f406886e713ba 0x2b9c30c4ae983fa)) (q (w 0xa342a387c715d2 0x3f407f80d10152 0x1f740fe86b30f8a 0x151e36682ad09d2) (w 0x12ba3e2c81b1251 0x146427a44af871e 0xfa423687228fbb 0x2b9e2778ae09253))) (q (q (w 0x3b2574c20b11e9 0x3f41d88aeb936e 0x1c843ec83cf14a2 0x1e42a3872d0dce) (w 0x151c1ed872c95db 0x22940f88a3495df 0x41c234846f0e4e 0x18f41e78aed0bea)) (q (w 0x151c39686cd15de 0x15443c485b28a8f 0x151e573854695db 0x2502573c4650e4d) (w 0x11943914aef83ca 0x103c194842695e3 0x7945734af38816 0x2bd64d685e695cf)))) (q (q (q (w 0x132426d844d0835 0x17042e681ff0952 0x13a43c289d10f0e 0x6ec231441b855a) (w 0xcc41998481012a 0x119c452844d8f22 0x78c0ee85f50836 0x1ecc3938af503b6)) (q (w 0x19a439086e50282 0x1c940c4872d0dce 0x113c1f685368837 0x13c427c84f50b12) (w 0xa2c157820b0412 0x4e43c485970422 0x179c57a8551027e 0x2b9c227c189055a))) (q (q (w 0x1ff4392841b0e46 0x19a438f86e50e56 0x151c39686970d66 0x2b6457a441b8d9a) (w 0xd744bf84808f67 0x17d444383b306b6 0x76c0f281e30e4e 0x113a4bfc6e70e42)) (q (w 0x25fc3d9814115b2 0x1b9420d87250312 0x1a5c35986690e3e 0x106e366872d0a8e) (w 0x2242227c1890e49 0x6040c3813f0272 0x21b60c4886c8f67 0x18f457ac3d9110d))))) (q (q (q (q (w 0x122c257848e95ef 0x145c2de83eb095f 0x71a1f5c4f509fa 0xccc3ec4af98302) (w 0x1b9c39080650126 0xa3c3c5824695f7 0x14ac29687cf0f8e 0x78c2fa8afb10b6)) (q (w 0x1c940c48ab103b6 0x18f2295c14109da 0x2bee155885b87b6 0x2b9c558452b8a56) (w 0x1c8c27687250312 0x106c39587fd0a56 0x1b3435985470d2e 0xedc1b383449563))) (q (q (w 0xfb429b844308a2 0x13e427d85890ace 0x8443c2828f1122 0x14a42a887890b2e) (w 0x2b9c104820b05b6 0x4fc09c87b30e4a 0x19a438f86e51562 0x1ff4295872309da)) (q (w 0x151c34b841b0e56 0xb6a108c6cd0d66 0xa2c3c4855115ce 0x13b410887250312) (w 0x1cac3fe852b0e46 0x1acc2a386970836 0x106c3668afb0d9a 0xd161e788a48423)))) (q (q (q (w 0xd9e3738721010d 0x104a108c2110836 0x1d43e143b787e2 0x11460c4828a8837) (w 0x14a60fc81f709ed 0xa3c145809d12c1 0x242411a8a1a8a57 0x14de1f4848e846b)) (q (w 0x151e142892d087d 0x10c649583310861 0xb722b3c2170969 0x1f4422c47b38a56) (w 0xaac1ee863c8fa3 0x17521eec6e70e42 0x27143d3492b83ca 0x258602687c2925b))) (q (q (w 0x2bca496c5311259 0x94a4e2c4fd0b2a 0x1c9a50dc231046e 0x155c50f4ab195de) (w 0x2b9e0f28447123e 0xa340c2822312e5 0x1f43174223851e 0x18be10880d1080e)) (q (w 0x96c13881fd12d1 0x84436682dd051a 0xcf4434496989da 0x2bf6258895690d3) (w 0x1942a884070a85 0x624270885305be 0x150e2ab8a1c880f 0x11bc2338ab10d2d)))))) (q (q (q (q (q (w 0x166443587b28aaf 0xcf40ef81dd0a0a 0x138c47685510312 0x1c8c56f87251282) (w 0x1c7c23484650d2e 0xab42748211047a 0x1b342ab870b0e3a 0x1414317896890d7)) (q (w 0x2bbc27185510d2e 0x155c435872715be 0x1cac36682ad09d2 0x1c940f284068aaf) (w 0x119c317c6970e4e 0xab42ab88a508de 0xa643d945578d9a 0x77c0ee85510a0a))) (q (q (w 0x25043c284e30312 0x1c7c23486970e4a 0xab42748211047a 0x2b92435c72b0d9a) (w 0x21ac39387850b9a 0x21ae36682ad09d2 0x13a43dc849110a5 0x113446047b9855a)) (q (w 0x1c940c487b903b6 0x1b9c39084690d2e 0x2b9c392444d8e5a 0x11bc23586970e46) (w 0x13a42a1891e90a7 0x3f405f87ee8a87 0x7c42fa807914a2 0x1c8c39284470a86)))) (q (q (q (w 0x214c385821108da 0x113c3dc45438d9a 0x1c9c2a1869703ca 0x1cac2ab886b089a) (w 0x1ee2226c72d0d9a 0x1a5c392818912fe 0x224c57b444f88d2 0x1c2c392833d088e)) (q (w 0x13a4373872108de 0x1a5a2a1c44f0e4e 0x113c393854315de 0x1134366872d0e3a) (w 0x11343738721129a 0x113c237862e8a87 0x2532227c2ad114a 0x150c22786e70e42))) (q (q (w 0x1136366872d089a 0x1cac2768a3510b5 0x11341b386cd089a 0xfa411183c086cf) (w 0x14644e0801f117e 0x9c4135861909ea 0x19a4390871f05ba 0x7bc108823d0dce)) (q (w 0x138c282836703d6 0x176c2c7879f0b02 0x2bec27686cd0e3a 0x2b7c392833d0aa2) (w 0x11bc39387230e16 0x11340df846908da 0x1cac27686cd0e3a 0x1ecc19883dc803f))))) (q (q (q (q (w 0x110c22283e90902 0x23b4282859910d2 0x1c8c2a8833d09c6 0x11940c487850e16) (w 0x774393872508ce 0x7c34b81e503be 0x8f438f872b09da 0x1b3438e844d0422)) (q (w 0x10f200fc36703b6 0x24a4476859908f2 0x1c942778729067a 0x11bc3938afd0e16) (w 0x88e38e84690ba2 0x7c111897f0d2d 0x11341e7844d06ce 0x88e2338344803f))) (q (q (w 0x1a5c3928afb080d 0x7c1e788a508de 0xd121b3c6cd089a 0x1c9c0f2869708de) (w 0x113400f83670446 0x6242a287a6803f 0x4141d886188447 0xf441e6863d060e)) (q (w 0x25821b3c6e70e42 0x2e43df80ff10c2 0xf761b388a5047a 0x176456380ef01d9) (w 0x84411e80b90f7e 0x1c9a203c01f06ce 0x1ca44858a0d153a 0xc9457a872b0532)))) (q (q (q (w 0x1cb41838389055a 0x41431e83db07b2 0x1b941b384070c32 0x1b9c33487210e3e) (w 0x21f2203c01f0d9a 0x18f4473895b01ba 0x229408481050bea 0x101c1ee83670c32)) (q (w 0x193a00fc211003e 0x18ca1b3c64b093e 0x6b416743dd84ca 0xb82203c29d0546) (w 0x153415e444d83da 0x113e15d863a857b 0x9fa23cc30f10bd 0x178a28cc7850aa2))) (q (q (w 0x18422a1c5eb04c6 0x2a7a2a2c8570d26 0x19ca09ac135001a 0x22020fbc1f703f2) (w 0x9942f5454d8702 0xb740f185578c0a 0xaec3b6462f85be 0x220437b46938c92)) (q (w 0x13c2366c2eb0dd2 0xd8c1df83bb013e 0x23d21b1c06b00d2 0x35c31d47b383fa) (w 0xfd426147b98e1a 0x96c12b47bf87f2 0x1fbe0e582e1026e 0x23a429c11d15b9))))))) (q (q (q (q (q (q (w 0x1a4a02cc05900e6 0x2a62039c2dd0f3a 0x2aa242dc00d14ea 0xaec3b9486b8012) (w 0x21643b248938c9a 0x13b40f288c890b3 0x24a6277892a917f 0x24ae2e581590239)) (q (w 0x15824b0c1410819 0x111c38a4969801e 0xdc04a497f8e26 0xf761ee864c946b) (w 0x2a6635882650e31 0x25964b2826514b9 0x2a7600680090b0d 0xb2616582c913ad))) (q (q (w 0x160a07bc0dd01ed 0x123a165c00d0012 0x924ebc20b0702 0x12c048402582e2) (w 0x2a7e06d84f882e3 0x2a7a551c42f1545 0x1941b54a9f81b2 0x2ac60a08a3a9553)) (q (w 0x1b5436c8a7f0db9 0x1b740c4876494ff 0x2b963398adc95bf 0x1c4a11dc23b092d) (w 0x1d82573c6cb0f4e 0x181a57dc6d90312 0x1c6c3b68aff86ea 0x2b965398ae49603)))) (q (q (q (w 0x1d62165c7490595 0x17ec4354b03861e 0x2c1606f829e90d7 0x2282052c0a501e5) (w 0xcc4c540f38052 0x1d9a583c2570746 0x20ea584c6df0312 0x1182585c6730012)) (q (w 0x88448040d581aa 0x2c3622388ee8443 0x1cda54ec6431539 0x3744014b0f90f6) (w 0x2c4e038899c9623 0x26e651181591371 0x1df24b3c07112cd 0x28144f84b15817e))) (q (q (w 0x39c11988d2962f 0x124c20948d3870e 0x2c66026880e8927 0x3ec07f804d01d9) (w 0x2c761c389229637 0x15842d4883d0b05 0x3ec58c80fe963f 0x3fa590c0c31633)) (q (w 0x19c38c4b238642 0x2a943014b258c0a 0x1561ab8054954b 0x22720bdc17b0669) (w 0x2e454d43358176 0x8a60878228913b 0x297a164c2c70591 0xe445164a5f801e))))) (q (q (q (q (w 0x1e76277879c945b 0x292a50ec4eb1439 0xfd42124a4b88d2 0x299e0978a66884b) (w 0x29ea4a3c111128d 0x4544fc4a7b8222 0x1f461fb87d093f3 0x2992448c1131121)) (q (w 0x20c411a4a658256 0xd8e1f18362846b 0x2882466c4ef1199 0xfe44fc4a2187c6) (w 0x23ce15688f293f3 0x23221f0c3e11455 0x1c18c48c989da 0x28ae02889b48633))) (q (q (w 0xd2a54dc0bf0231 0x2a6c49d4b278716 0x3f407d80291456 0x248a49dc0e910de) (w 0x35c3234b29871a 0x134521880e9657 0x2cb606180fb01fe 0x1c9a534c1db14d1)) (q (w 0x282c3124b2f95c6 0x2cbc2fa4b318bc6 0x2cce1798494965f 0xf8259acae30be9) (w 0x28641da43e187d2 0x2ce606b864e966f 0x1cca59dc3cd11c1 0x2cf61cc896f061e)))) (q (q (q (w 0x2392505ca0b0bc5 0x35c399487590ea 0xdd42fe48e58c8a 0x2d061ba85fe967f) (w 0x105c5554b438e26 0xb2e16589d5098a 0x12924eac0c304a9 0x24741f74b458312)) (q (w 0xfbe3c487cd051a 0x28a402689ef1245 0x30c07d80ff009a 0x27b4333491d8722) (w 0x133c249825893db 0x248c0ac831d0927 0x3ec06e80ff1452 0x24741c880c3165a))) (q (q (w 0x27be5238758923b 0x1e025a3c25b1659 0x15842c1860d04e2 0x18c40e988e29693) (w 0x17444f98a63146e 0x22820e9cac90436 0x27922e3c21b0b8e 0xb1442d49f381be)) (q (w 0x65c42d4b4b853e 0xb1c566485b9696 0x2d3610d8adc9697 0x2d3e07280df0b0d) (w 0x160a4d6c9ad05bd 0x26cc4074b5181ca 0x37405c860896a7 0x2d5e07285a896ab)))))) (q (q (q (q (q (w 0x1c5a5accad50b51 0x4542474b5b861e 0xe0429b4b5d8226 0x1d6a5afc5610a6f) (w 0x2d6e4b7839916b6 0x11325b0c38d1315 0x9cc12a444d84de 0x25dc02b89b484e7)) (q (w 0x1eaa02bc86f139e 0x24da4dac29f009e 0x39c5a949378f52 0x2d4e234883a939f) (w 0x29824e7c391139d 0x26d402b4b6387d2 0x21162708844936b 0x1e2414781891169))) (q (q (w 0x17cc461899b0aa2 0xf9431d86cb0556 0x34427088b9003e 0x276c4838b1501c2) (w 0x230e1d380e9017e 0x2294003887d10c1 0x230e1d388c310fb 0x230e46180bf01f5)) (q (w 0x9643c481fd08a1 0x26b416f81370aa2 0x221a4cdc18909c2 0x276c2384347868e) (w 0x22e4460899a96cb 0x41c45a8b6508d2 0xf9431d86cb0556 0x2c5445b80bf003e)))) (q (q (q (w 0x1b2c08388469337 0x7f400f83e50c76 0x5644dc825904b6 0x1c06880e11336) (w 0x2c5445b80bf0016 0x2fc49a80bf01f6 0x2a12423c0bf10c2 0xf3c25e499b94c6)) (q (w 0x211c46189911502 0x2141e487aa897b 0x211c062831b110a 0x198407487aa8637) (w 0x11c406281550106 0x172c25e88470636 0x12f40628b228637 0x211c18d84690b96))) (q (q (w 0xc6e42380c5126a 0x104c23284cf04ad 0x248418e838707e2 0x211c062831b02b2) (w 0x12f641388448637 0x220a267c31b10f9 0x31443048458016 0x31407f4847899e)) (q (w 0xf8c388487d899e 0x211c5b248858e66 0x1c52423c4cf018a 0x3fa49ac73707c6) (w 0xd6c24049919652 0x2c5458581fb02f2 0x290c1d48889042e 0x211443e802b04b2))))) (q (q (q (q (w 0x211c26788c3018a 0x223a0bcc87d0106 0xf8c4dd41fb88ce 0x5e44c84845940e) (w 0x133c062831b03f6 0x124c4dc4179908e 0x564062800b000e 0x248418d838d063a)) (q (w 0x5e423284cf02f2 0xd2403f836a82f3 0xed4091832d03f7 0xc6e11c84cd0502) (w 0xc6a249c82708a1 0x125c27f80b902f2 0x2894401431b8b96 0x5e418d82531446))) (q (q (w 0x39c401431b89fe 0x5e418d87a9099f 0xc8c0fd431b89fe 0x161a0fdc3030b92) (w 0xf3c00884bd020e 0x21bc29f80d101c2 0x1ea40f282ef05e2 0x7f4329865b0b06)) (q (w 0x12f607388f08647 0x5e42e383231075 0xc6e18d846f097a 0x5e44d983e50ccd) (w 0x171e0cc82a28647 0xc8c2e4c0e70a35 0x11c2191c31b08e2 0x39c40948038636)))) (q (q (q (w 0xc6c19188031156 0xf3418b431b82f2 0xc5e1c382330186 0x5e418b80c31315) (w 0x7a18bc31b070e 0xc6e13e85cb169a 0xc8e4418a310465 0x200e1d38a311215)) (q (w 0xc6e18b80c30635 0x1f6409882cd08c1 0x9f42ec8a28908f 0xc5e18b81790636) (w 0xf2a18dc46f133d 0x7942d7487d8716 0x1cac1f287188b5f 0x96405c82809187))) (q (q (w 0x48c08b87a91446 0x23f426a4921824e 0x15842b1849f088e 0x1f542c185a90b7e) (w 0xd2443e44d589c2 0x5e426a88fd81ce 0x3ea4c5c317079e 0x26ee0618991939e)) (q (w 0x3f24c5c1791316 0x26744554a2580a2 0x21f24cec98b02f2 0x22ac073899d00a2) (w 0x26ec4c5831702f2 0x3a432d498b82f2 0xcdc2cb887d1586 0xaec43d85010b9a)))))))) (q (q (q (q (q (q (q (w 0x16fc223846f0ca6 0x15842b1858707d2 0xf443ea85830b7e 0xc5c0bc88fd0a03) (w 0x12f45144653879e 0x5e432983910186 0x22ac007894c897b 0x12f44c581791152)) (q (w 0x22f425ec98b074e 0x194c0bc87c28ca7 0x203a329c4bd04fa 0x22f632980c302f2) (w 0x22f403f8a2d0635 0xc5c0bc86530186 0x22940618b608637 0x5e418b84bd0636))) (q (q (w 0x30c0bc8990862f 0x12f623383168637 0x21543654345868a 0x7c1f2871b0c76) (w 0x144027887d115e 0x226407e88b700ca 0x5e41e888ab01ce 0x11a445c88b5114a)) (q (w 0x1461a284bd062e 0x22aa18bc2bb0fe5 0xc6c0284345801e 0x1cf41f1871a8637) (w 0x30c2ec88968ca7 0xc6c25e805102f2 0xc6e178834680a3 0x23ca1a3c46b00a1)))) (q (q (q (w 0x1b2c38d827112fe 0x12f600f83e50e32 0xb3c26e8a531435 0x19ec457829d032e) (w 0x24ec074846d0436 0x11b445c81e5097a 0xf441e788bb00a2 0xc1c1d885ad114a)) (q (w 0xd1445283cd1152 0xc1c1d78179068e 0xd1445488a5079a 0x1442328179068e) (w 0x86c072880a80a3 0x5e458c4345945a 0x18fa028c0510186 0xc1a0bcc63b07c6))) (q (q (w 0xe9c1d287510e0a 0xb2c2e18926868f 0x1d543a687510e8a 0x4cc09681310e92) (w 0xf8e27088428597 0xc5e3298845062d 0x12f6005800f112d 0x22140fe81410f59)) (q (w 0x1194506849704be 0x154424e87f108d2 0x194c15d833f0fe6 0x170e0bc80511136) (w 0x1b7c33dc0e91309 0x202e15288270576 0x1df2421c1070bc5 0x41418b477d8182))))) (q (q (q (q (w 0x14451786b0862f 0xaec08287f2908b 0x1d54536864310ab 0x161c24f885490fb) (w 0x2c00787010e12 0xf441e7887d0f22 0x2b24119879090ab 0x99c42a83cf070e)) (q (w 0xf341a383a90b5a 0x138436686e090ab 0x108443d867890fb 0x22142e18934910b) (w 0x12ac254831710fa 0x154c3ff84db0fe6 0x15543bf84c90576 0xf640bc8105067e))) (q (q (w 0x12f43ec86531106 0x225413384e1111e 0x21141d485ad10aa 0xc5e10087ac82f3) (w 0x229425ec8a91165 0xf9438d417982f2 0x41408485e48b87 0x1ea40938a368ca7)) (q (w 0xe74468836b010a 0x11ac2e588031216 0xc8c478439d9592 0xe741ab8055069a) (w 0x205a1abc1791592 0xc8c07d439d89fe 0x125c4238461052a 0xfec200813108ce)))) (q (q (q (w 0xf5c1ed87d90266 0xc8e0bc839d06ae 0x282453b82e30ec5 0xf8a171c367093e) (w 0x191c3228447082e 0xb8c41a82bb0d26 0x14fc03d802685c7 0x9c32982e2804f)) (q (w 0xb8e2d683df06ba 0x1d7c35481050f01 0x1514171864f0eda 0x244c23785ad00a2) (w 0xea4235846712c6 0xb8e1918179073a 0x181408181e70f95 0x11bc32680270d4e))) (q (q (w 0x16b4489835d0ed6 0xea4441846712c6 0xe7417187730eca 0x119c16542e382f2) (w 0x11ac1d485ad04ce 0x138417187510d72 0xb2e191817900a2 0xb2c0bc839d0fb1)) (q (w 0x5042c684c88597 0x11bc2d6869d04ce 0x1d241f484170752 0x1d3423584670e82) (w 0xb2c3a886b90e8a 0x5e402884e10646 0xb8e42186088597 0xc8e30081090c49)))))) (q (q (q (q (q (w 0xb2c0bc839d0f21 0xd5c42a86b886af 0x16ba165c2cb00a2 0x233c29e87250ffa) (w 0x11bc462846708d6 0x9f4395805102f2 0x1f643e943578596 0x9f43f586e706ae)) (q (w 0x2b243c843578596 0x3c26a436786ae 0xf341da88e10016 0x5e4233846b06ce) (w 0xd5c1e783570596 0x11ac3d281fa86cf 0x5e41ab8367076a 0x3a44c341798596))) (q (q (w 0x5e41d288a483f7 0xd5e1d281788597 0x2a418c85d90b21 0x1c9446281e5086e) (w 0x1cac46388cf0a7a 0x11bc1d883570fd2 0x9f4165846708d6 0x1cb2165c17900a2)) (q (w 0xf9431d43198b86 0x6d403143678c7a 0x1c5a031c08f0126 0x90a0dac72907ca) (w 0xe7602886b11542 0x19c35987e50e45 0x125c0fe839d07ca 0x11a42328a0d1172)))) (q (q (q (w 0x1fc43bf887100a2 0x22e413f85510aaa 0x3f21cec4e108d2 0x22dc1e28b13115a) (w 0xf3c506839d1216 0x21ec45a439d9186 0x6d43ff839d1176 0x202c19f89750aa6)) (q (w 0x230c1b38319020a 0xe941e783d10b5a 0xbf402883b10a8a 0x11ac0dac2cb02f2) (w 0xd9e15d887a8633 0x421cec4670369 0x21443f43e38212 0xf141e180fd01f6))) (q (q (w 0xec42e583cf1216 0xb2c0da817900a2 0xf1c1b543198632 0xcb40da82cb01fa) (w 0x1fc280417982f2 0xb2c2358179010a 0xc641ce8357036a 0x5e41e782ca82f3)) (q (w 0x4b413d883082f3 0xd9c36f41b58266 0x9ee31a86d70db2 0x1c9439383670e59) (w 0x1f2c46742cb8c7a 0x40c45284671182 0x11bc1ae80270bea 0x258c44387d30c7a))))) (q (q (q (q (w 0x1b9c392808715ea 0xe9c13e88a50fd6 0x5e41d985ad075e 0xebc1d384bc804f) (w 0x6d43c8410382f2 0x5e41d983af00a2 0x7ec280427d804e 0x3c233846b10de)) (q (w 0x9f417a800b05e6 0x5e41e783a700a2 0xc1a013c0270206 0x261a028c7490dfa) (w 0x2262081c2f505e6 0xbb42c9417981ca 0x9f632982e283f7 0xb8e30981050c69))) (q (q (w 0x1cf218cc0270f09 0xcb63b3871b1442 0xb721abcb390e79 0x16042a8832d09d2) (w 0xcb614785490f12 0x178a1cecb0f0e69 0x98c59843c386ea 0x5ee0bd808e878f)) (q (w 0x154c3e687ff0871 0x1ee4196882d0aa2 0x1c6430b891304e2 0xea41d282ad09d2) (w 0x1c6c387870d074e 0x2502196c0270e26 0x34451043e5804e 0x185c082863a886f)))) (q (q (q (w 0x1c3c1d483a51226 0x188c0828646897b 0x138601387ae89ab 0x13fe30d81050c7d) (w 0x9c06b82b30a05 0xa1c43d4501867a 0x16042e684411442 0x2abc3cf87850b3a)) (q (w 0xcf4013844709ce 0x1106156839c850f 0x2a4a29ec0c10f51 0x245a29fc0270f66) (w 0x50429745498fee 0x1e242a4452f804e 0x1fb22a4c5510aa6 0x9c283458d80e2))) (q (q (w 0xacc06b853e8a0f 0x152601385488a7f 0x1d843248afb0a01 0x12f419645018506) (w 0x15242238b2a865b 0x7942a28abf11e6 0x119448e8501055a 0x13a41d4846d003a)) (q (w 0x9c141832d074e 0x1ffc2328440865b 0x9c4082833f0aa6 0xcb439d861b0c7e) (w 0x1d22196c3a9074e 0xab43a2850708ca 0x1cc4387823306f2 0xcb6274832d13fa))))))) (q (q (q (q (q (q (w 0xa0c2e588031635 0x22043a2432d865a 0x8ce387823306f2 0x13a419689fd0e62) (w 0x23b43e28922865b 0x248a220c0270cce 0x28841de85bf06f2 0x28d421944bd804e)) (q (w 0x152622388688a03 0xfba2a9c33d0af5 0xb742a8855513ce 0x209c2768271020a) (w 0x9c1ab864f0e7a 0xea44fe87730c56 0xcb61968755074e 0x1cea1f7c4ed0e31))) (q (q (w 0x41c2fb455589da 0x164e0f282da8b23 0xcb414187e713f5 0xb82196c32d07b6) (w 0xe9c56445ad8a8a 0xcb452f81028b5f 0x1752196c3910506 0x13b43b945c3804e)) (q (w 0x86c47f45d589d2 0xde42be469d91d2 0x11942e5890b1006 0x154a2bec0270baa) (w 0xde42cb890b07ce 0xaec13d85070b9a 0x1b5c36f86350db2 0x23ea13dc5d50d96)))) (q (q (q (w 0x1754283c0270a8a 0x1a6c45f88928b2f 0x165e2cb80270d26 0x86c59080c31265) (w 0x11b412f83df0b2e 0x15f450c832d04f6 0x18340bc85e284bf 0x194a2cbc105020e)) (q (w 0x18242c380e51132 0x1d413e45978b2e 0x165e2cb80c101fe 0xcb42be827b04be) (w 0x74e0e9869c84bf 0x206c06884bd0881 0x23b440a80fb01fe 0x172c23880271006))) (q (q (w 0x15f413d85d504be 0x113c38d425f865a 0x97e1d4825e84f7 0x1106271826511f1) (w 0x1ad2227c3a90b2d 0x11942e581d30882 0xcb4367873d0baa 0x9c12f863f0e76)) (q (w 0x4141d4861a83a7 0x74e12f863f03a6 0x17540e985cf0739 0x97c39e863f0576) (w 0x13a439e41d3804e 0xe763e48ab684bf 0x229a0e9c3a703a5 0x8cc4fe44418f52))))) (q (q (q (q (w 0x21ea25ec5d503a6 0x1cc44fe439d873a 0x74e1d381d3097a 0x46225ec4e91399) (w 0x50435f457d8332 0x13b411945cf8eb2 0x176a119c7310ea2 0x8cc4fd45db804e)) (q (w 0x9c46441d383a6 0x2ec01680fe8467 0x1a7601388d88d37 0xafa0e9c3a703a5) (w 0x1e1a353c95300a6 0x1e1627686a9804e 0x23543fc87878b62 0x125424e800b001e))) (q (q (w 0x12c438282f505e6 0xbcc36485af092a 0x74e19681d305ea 0xe52196ca070e31) (w 0x9c1df4395804e 0xef601383bc877f 0xe621ddc0270775 0x9c1cd4399804e)) (q (w 0xe5e01383968737 0xda21e0c0270781 0x9c3bd4369804e 0x1dee01388d68b5f) (w 0x19c22adc0270ab5 0x9c2714671804e 0x1e2601388ec89c7 0x17723cfc0270f3d)))) (q (q (q (w 0x9c47b45dd804e 0x174e01385d28f5f 0x274200ec0270039 0x9c3c747b3804e) (w 0x1f1601389488f1f 0x1e523e4c0271219 0x9c4774795804e 0xa6601382988f97)) (q (w 0x140a3e6c02711e9 0x9c56b4503804e 0x10e601384388fa7 0x2bba3f2c02710d9) (w 0x9c4d447e7804e 0x1fae01387fa8fd3 0x22fa056c0270159 0x9c49447f3804e))) (q (q (w 0x1fee0138ae88fef 0x2c32401c0271079 0x9c59e480b804e 0x20d60138b1e902b) (w 0x14623c9c0270f25 0x9c5ad4519804e 0x20f606883c0804f 0x1c0427480870ee1)) (q (w 0xbd459948438e9a 0x211e2bb8398908b 0x1b1242ac4e90e59 0x13a4315486989d2) (w 0x21c6274875e90db 0x1c2243ec4e90ea9 0x15e41cc487f89d2 0xe522bcc0b10282)))))) (q (q (q (q (q (w 0x15cc06883571296 0x724413852d0446 0x88e3b38b090dbe 0x21a21abc4e90e35) (w 0x21c42bc822314d6 0x88e27481db003a 0x181c51881f70935 0x88c032806701fe)) (q (w 0xc3c00e887d09d2 0x1334240887106ae 0x11a44ab84b30996 0x119442a8467141a) (w 0x221c489886d06b6 0x21fc42183af0766 0xe6a111c3a710fa 0x253411144b3861e))) (q (q (w 0x255a111c87f10fa 0xe9c25883cf141a 0x15e642182230a5b 0x26e2434c46d0039) (w 0xc7c209486d809a 0xaec325431f8856 0x58c0e3442b8ee2 0x10960b5842482c7)) (q (w 0x1fba0a5c1630295 0x158a0b1c5590a62 0xb6a3f7c0f71466 0x13e4090825d054e) (w 0x4e409f8181030e 0x156429881cb0392 0x1d4038856290e3 0x2dc56a8562910b)))) (q (q (q (w 0x224e0118092911f 0x1734254842109b5 0xc643c986a903fe 0x1732210c4eb0ab6) (w 0x225e26d88958632 0x226e380874d0fb5 0xc642ac85cd1199 0x229627482ad09c6)) (q (w 0x41c454c9c10c95 0x22ae30187010e9a 0x10823f7c88f0fdd 0xecc3b7442184ca) (w 0x2e436d86c10842 0x226407f80e50152 0xaec34086ff00e2 0x1dc445587ef0c96))) (q (q (w 0x22ac51985631136 0x2e444280fe8843 0xecc3b782650d82 0xc642a846ff9156) (w 0xde01b84328fdf 0x14040ed87ef05b5 0xaec1ad835d0dfe 0x270432583b311c2)) (q (w 0x22ac21087690762 0x1d3444d877109d2 0x5fc05644218e02 0x3442b1802f03b2) (w 0x29445678ad10db6 0x192c084860300f2 0x76c2108627020a 0x20fa16cc2d505b2))))) (q (q (q (q (w 0xcc404a848100be 0x1da41ed89130666 0x76c16c86a503ca 0x180c1ec87010e9a) (w 0x189c082864b0212 0xf6c325405f8842 0xb662108627020a 0x179c1528acd0db5)) (q (w 0x2bd43b7827105b6 0x1dc427483190aa2 0x192c380874d05b2 0x17c2108627020a) (w 0x192c489833311d6 0x189c0848603020a 0x17e3a687010842 0x2ada16cc1890f5d))) (q (q (w 0x1541b544218576 0x1bfe1c0869c80ab 0x12f241fc3810781 0x12441a7488f88ce) (w 0x97c19e838112f6 0x25343af8a410ece 0x88c43e887f08ca 0x17541d38855097a)) (q (w 0x88e274888f06ae 0x1dba12fc1cb0039 0x82c36c435789da 0x17561d78ac0897b) (w 0x13b43b2485588ce 0x21fe2768a5c90fb 0x142447c4ed0b51 0xbfc043405189de)))) (q (q (q (w 0x2b0402888ab860a 0x2154111846700a3 0x22b61c283c090ab 0x22ce37c888710f9) (w 0x2154371888707dd 0xd5e4218356916b 0x13b43ae86f5110d 0x2c007888e9087)) (q (w 0x18a405886c2911f 0x206c1dd48b789da 0xcf44a183810ae2 0x210c40f83cf0aaa) (w 0x21541f782231106 0x21fa421c87d111e 0x21f6099812d0262 0x21f41eb84651085))) (q (q (w 0x2982421c3570446 0x167400e840f038a 0xfa42ba84690f1a 0xcf44a1834f061e) (w 0x1b9c23286eb12d2 0x22d444388b30016 0xd3e42183a706ae 0x1d041dd881d1285)) (q (w 0x1cc4232833d0702 0xd3c38787210e8a 0xd5c42a8223079e 0x88c4558843074e) (w 0x78c302434f9086 0x2076276875c86af 0x206c1b484911441 0xcf42ba85710ada)))))))))) (q (q (q (q (q (w 0x15c642a83ef061e 0x2a445b88d51635 0x15c41ca839906f2 0x11942e5881d061e) (w 0xec42aa88b3103e 0xf3c1eb83db13f6 0xfbc447887d0fb2 0x88c1a784830af2)) (q (w 0x1754028434f90aa 0x42028c223069e 0xc6449e4223801e 0xfbe072885a869f) (w 0x2aec36a87eb0d55 0xef61c083bc8aab 0x19822b8c3810735 0x42428c4579817e))) (q (q (w 0x207613886168bab 0xe6a40fc1f10465 0x150427148438aee 0x216e44a84d690ab) (w 0x1e2243ec1e5069d 0x223e1c0887f934e 0x95a44ac0510b85 0x19dc27148ab92a2)) (q (w 0x22ce567863c8cef 0x7c51981790f85 0x106a0bcc1050c32 0x18f400f89791132) (w 0x14ec2ee441b82f2 0x7c06f841a8a77 0x18f20bcc1790c7a 0x42408386191382)))) (q (q (q (w 0x1c8437381790bea 0x106e0778ac682f3 0x16742ee48b58c32 0x22e6236819a916f) (w 0x216e22384e710b5 0x5e40f28ad9069d 0x22ee359805110d2 0x1a5a45ec2a50ced)) (q (w 0x1acc0bc846d0fe6 0x177245dc8bb0e56 0x24643fa48bf8f1a 0x19ac07e47f58c32) (w 0xaec3fb466b9466 0x230631e81790e5a 0x1f6c30c82630ba9 0x1b9c2fa89791182))) (q (q (w 0x230602880650e42 0x23040bc866b0fe9 0x844032805103ca 0x19ae34b86b30282) (w 0x1acc02881e50fd5 0x1faa335c66b0d2e 0x22ec39147f580a2 0x98c45a466b8cd6)) (q (w 0x16bc1a788b58c7a 0x21f245dc6b302f2 0x215412148c189de 0x264109485583fa) (w 0x231602883189187 0xf02463c46f15c5 0x232619e8a61090e 0x1c8437387db0595))))) (q (q (q (w 0x4bc25b8460919f 0x98c19f88b2896f 0x84435981790c32 0x106c16548b38cd6) (w 0x17342a888b308e6 0xaec57b42cb8e5a 0x7c417082df0ffa 0x1b9c39682cb0bea)) (q (w 0x1544028872102f2 0x1c86463866a8597 0x98c30c841b119d 0x31a20dc4730d66) (w 0x19ac03c8a511126 0x106c1a787df03b6 0x5e416587210bea 0x14418c85cd00a2))) (q (q (w 0xb0447184de8597 0x108e0b484228837 0x2b82335c23f15e5 0x99c35447218596) (w 0x12ee25d8a588fbf 0x22d2449c1db1175 0x5e416f82e10576 0x3441df48b38d66)) (q (w 0x1c9445f8ab0916b 0x6e44a248bb8e52 0x10fc0bf8463025e 0x1c941f48211088a) (w 0x167439484650e46 0x6e616587270bba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(8,79174099320848),(13,10847144907794660253719),(14,1425454),(15,14362820694),(18,126455515504777),(19,103372086837123639960854550),(22,8486470663288824971407),(27,614091105973944417241416212617),(40,129),(42,113812742299790),(43,73148092724463036754247814),(44,932331444260397192),(47,16241279009),(49,7526974223339490459784),(57,792357796324418884868403224608),(59,6494042137350181625991),(67,139104932888770),(82,6936786505969716887692),(83,12013764757),(86,576493741612023834),(106,1139544862250991793),(113,6899906541816393212043),(121,8965959893569615552647),(123,86321730297995),(129,133603750527158),(134,9262120995),(139,106663836205190),(140,106664104640646),(141,102266796671155),(142,15234842758),(143,1427402879245769241826668788674593764768342050),(144,14905419600110310195234),(145,106663970422918),(146,106664238858374),(147,106664775729286),(154,1026919682631098536),(158,13208413748962376736809),(163,10846928735012546469894),(164,113812004118673),(165,411078048925822023393198867443441444667426),(167,788223404620783751),(173,819750800968704134),(174,1035923583082487942),(175,55012618834602977764950150),(177,1072111387911986396603986739214),(178,7302553858654636807934968194465862),(184,792718756300308619),(186,833262149740863630),(188,14362001441),(189,8596867365216134987910),(198,13355924648406880313355),(199,10994520702001000833034),(200,10994736874783114616842),(201,10994736881380184383498),(205,95669055742090),(206,102266125508746),(207,102266259726474),(218,136904567079064),(220,76171255927324085075312726),(233,133605294268622),(235,101167352111254),(240,13577348635934796931113),(251,8892357563211104788625),(253,32040297801453765893636102),(264,117660227911766),(265,2312442300355490579888528234397714),(270,9298276039463032791218),(271,133053122248883),(272,599232499111769452597506064552),(273,107212048482320),(276,1819518574713471015),(278,126034796609696959604080660),(281,66524144861216),(282,623997044361407791257462661287),(285,1094498966950027442),(293,465521978879489530049099808910),(303,1360182748199043086),(313,824258249557745814),(317,1135020366264647741),(318,85772108693537),(319,11806492698715896414225),(323,4612194984015260409915),(332,68727597850684),(343,11585118260682304167978),(350,2515266397298923014271456770277404),(351,1094478076094898346),(356,1139514620849135674),(357,117659958911062),(364,4722848400468722704410),(369,837755302798901281),(381,14499591248083033849922),(390,6863017558368784269427),(395,11437526324480443850790),(396,3383424),(397,1121521666239357131),(399,616563963369094326632618180742),(400,73148498426729119146492047),(401,1080947483117223969),(406,9298276038911934242894),(407,2028466291749516060052333485178886),(410,118207634554904),(412,2028466290842674116885172300431366),(413,12282175630),(415,1441220603993653277),(418,8966085996559346000006),(419,14430077048),(421,986403780940742794),(422,119860459298954),(423,70372502667296),(427,1116971880478548015),(432,13355929156955920785479),(433,963221926005085761367869505551),(435,1711436585461702685),(436,1504245711217672206),(452,14631485651),(453,16242098387),(454,16242131155),(458,188022327492678),(459,188022327492630),(460,188022327394326),(461,1540278906820018198),(462,38690238422652146770370592),(469,9335174022963272540354),(475,1089998668676251814),(477,190221619183690),(478,1558308699096408090),(479,190221619118106),(480,1558295504352788506),(481,684626315781464088),(483,8855364980476370952247),(484,8080624277618901082254),(494,1116992773615460380),(496,34760565381073157853954070),(497,648594221636526105),(498,68723436552224),(501,4125806661722910743014263376384913609589063714),(502,194621209362531),(503,9335079424828693086347),(504,1982691),(515,9298001285247925452954),(518,13208337187767973437478),(525,1139540460647653546),(528,96718788498665282604367901),(529,2271889873848535090615370587144226),(530,297137347494716231541116469282),(531,13282196226605859799080),(533,1135040157474242621),(536,76473745650164369345388712),(537,9150670557825929183400),(538,1117024664621220008),(539,1558330690402738255),(540,7708172342585058639871938595741722),(544,7158178969397471821958),(550,11806492734449621663761),(551,118210050621473),(552,11585037196439035723823),(553,819741454247182390),(554,1261591),(555,2515288693821595256373964144181282),(556,13429788193594314162220),(559,1085495067303846033),(560,1139544862250991788),(572,108202661326189092844003375),(580,13651113095330339184727),(584,221199),(585,94909974701381909530165295),(594,1072111691360620170398830813226),(595,13651153627726985224245),(599,921139219441970303187357696050),(601,12618036865013211848726),(602,1139544311555596466),(603,1139547611030061237),(604,136355885498548),(605,76171514204273961841655988),(606,8855274888140710928435),(608,63145794043468081231188187460934246448),(615,14698537099),(618,85772108382241),(622,134702859387036),(624,2842752),(625,3539072),(632,14351864145614343323654),(633,14698127502),(634,14315123789751604543522),(635,963869287847886934),(636,14942159955973048975366),(637,15089733908562725388294),(638,15089887040847405711394),(639,981870490875019297),(640,614091105973944417241416212620),(641,3357640720776872411162),(642,3547451),(643,9150404799263593168928),(645,3318031),(646,3318049),(647,3350817),(648,14499591230488700059682),(649,2150183021712667094620374800023562),(650,14794739135668052885538),(651,3187043),(652,576491541783379985),(653,11745312907),(654,3186987),(657,14647165200672710262850),(660,8892294512816187121750),(661,52174511276858908223245567086349860904),(662,139104933011697),(663,4722830383870988599310),(664,3547439),(665,282280554095039643588122443794),(666,16980418748),(667,111829881547431942942285874),(668,14942313105852063088706),(669,576520133112578090),(670,968380584526274698),(671,8965694149300729634845),(672,3547447),(673,819738704729284624),(674,136351656902713),(675,60487216347533177735584826015986638892),(676,896306371543924372040243961903),(677,1711436585998639164),(678,4722884455656772526159),(679,9262121027),(681,109412398870107956041179215),(682,747785303826006048140717056014),(683,1116992772810154000),(684,3547457),(685,576491542320398358),(686,2028448957264014187361744988487686),(687,9262121061),(688,126453099315302),(689,133050169081970),(690,15052993570294320398402),(691,1139544311555612853),(693,2332724719933924086383570313297926),(694,3481935),(695,3514703),(696,12618090910408099020822),(697,3449175),(699,3514711),(700,1089973376687325319),(701,13356005721448725102666),(702,873801143792525446),(704,3514715),(705,131950657454192),(706,986403780672577675),(707,85771169087516),(710,7527172408661331009670),(711,3449191),(712,981863889644036125),(713,11806492730052850417711),(715,968376734692081697),(716,3416427),(718,3481963),(724,136348703965304),(726,96723215973969597569564704),(727,68722698223645),(728,136352528539703),(729,11585073225236054728730),(730,3416435),(731,3449203),(735,9262121066),(737,70372771102752),(738,3383599),(739,842270998598467723),(740,14698274955),(741,1884387),(743,8855473083357954695207),(744,1859759),(745,7708172398800220013494626989596701),(746,576491541783322641),(747,94905289007702009469853725),(748,1228939),(749,3440768),(750,3473536),(751,4722884453457749270607),(752,16645005501),(755,1441220604195176496),(756,783705507583615022),(774,83572145831960),(791,792356585258722914493660520480),(792,1094477526137757862),(808,118207835914375),(809,85771570913305),(811,842273194869637174),(813,102263843504186),(816,1089973376687325334),(817,1089998115900416135),(819,113258959781966),(821,59822521210098784730594229708680224808),(823,119856029548634),(824,4612231017761558331496),(825,1026919683100868776),(827,70372771168288),(829,120409543901371),(831,2150183023526277184971203076702218),(833,14056981996249688064074),(835,103366643826845),(837,1135006073687965820),(839,10066550799),(841,1135039057962598461),(845,1035946125889749145),(846,70374851756058),(849,14020102025498287628317),(851,1094478076094898315),(852,70376865300536),(870,119855358009411),(895,576523980329639962),(912,117659959418966),(954,95667176218673),(955,196819561537571),(956,981847947598389338),(957,68727597850680),(958,14429593735),(959,3449209),(960,4464621029224211669024),(961,1693419988130340967),(962,8121122872),(963,1116999918092714039),(964,3408000),(965,221207),(966,3481959),(967,4722884455657577693222),(968,125359024046274),(969,70376865202232),(970,66528239034471),(971,100615380738099),(972,11142297321521979711530),(973,103366642720795),(974,1441214006924009504),(975,3506304),(976,1116978477548412987),(977,1080949679992578107),(978,13892788359),(979,11142315338119512449038),(980,106664641511558),(981,118209782169742),(982,1396182408629731366),(983,576493191252230170),(984,134703866200201),(985,68723436568618),(986,109962371203209),(987,139104596893867),(988,8043708243427744768027),(989,1139547611231568050),(990,14429667481),(991,206716776947813),(992,13892968602),(993,117657006293078),(994,576524531696156754),(995,3449143),(996,12618392697762621079574),(997,70377133736044),(998,576493741612089370),(999,3416379),(1000,307042983687456028022492430370),(1001,563012083009732650),(1002,138547727220860),(1003,837755852756664378),(1004,139103523373250),(1005,139103523324057),(1006,10884029392041627942946),(1007,576527280541982745),(1008,126458200121478),(1009,3481903),(1010,4722848401019082522671),(1011,563012079788089376),(1012,576487143736950822),(1013,4722830383871055749134),(1014,918844288166609030),(1015,2629760),(1016,3383607),(1017,544997681010171936),(1018,463901001410535438),(1019,62126433886240),(1020,100064820248630),(1021,4722884429816101527578),(1022,1117010367546572857),(1023,3416445),(1024,113811198754843),(1025,576527280341049400),(1026,13893066891),(1027,133606032556210),(1028,16309330098),(1029,576529479565713515),(1030,120409073827982),(1031,968374535266058374),(1032,102814740168794),(1033,96217603424395),(1034,103371644061172647355605014),(1035,14430003350),(1036,1139547611231699122),(1037,3416411),(1038,927825094242844729),(1039,544997681010049041),(1040,9187528005075795230806),(1041,8486484121853924925523),(1042,8929260079443331440723),(1043,138548934582331),(1044,1035930179346415677),(1045,1089973374874959933),(1046,11806492736649853075488),(1047,138548934950973),(1048,16711983288),(1049,3481969),(1050,74962256289166179007725624),(1051,8486484158686758821927),(1052,15089999657227509891106),(1053,8486326530506415587462),(1054,1558330689328922698),(1055,12765664862997775466522),(1056,102816753819802),(1057,1932092074401251350),(1058,16376553667),(1059,235851083202582),(1060,11806492700365767835677),(1061,29922832695026112912244742),(1062,2170465435547780508135207559380998),(1063,11142315338119445266446),(1064,136346555850807),(1065,8966099522201299533958),(1066,806214705802043430),(1067,136349642858551),(1068,1116994973847191595),(1069,563013732679901244),(1070,10335928343),(1071,13208332681418425950255),(1072,13892763783),(1073,11806492734450561318944),(1074,13872528070709923864632),(1075,11476877451),(1076,1892398),(1077,810742502202146832),(1078,8523269561548874670223),(1079,14698438810),(1080,589390329183402363656569190938310137233422),(1081,9298086821201158496334),(1082,792725903595675788),(1083,131953073455153),(1084,131951059410991),(1085,1711436585461702716),(1086,576522878468874272),(1087,576524531696025650),(1088,576519582283087951),(1089,125358755643586),(1090,133050638917746),(1091,136904500150466),(1092,136351858401432),(1093,13872528072909484089400),(1094,125359024169154),(1095,4722888963654446407730),(1096,2028404386284037923462673126735878),(1097,7896026215995239538774),(1098,4026925088),(1099,70377133670460),(1100,10335953035),(1101,139104462512242),(1102,100615448510488),(1103,1080983767000760399),(1104,1094477526070509718),(1105,136353804820632),(1106,309521583996802971465259900962),(1107,842270998531358858),(1108,8929251059053359939612),(1109,7896134314484682907814),(1110,12765664862996902658067),(1111,1094477526070542490),(1112,132506990739505),(1113,96721961595359390979506224),(1114,190225914224714),(1115,2973824),(1116,127005137133706),(1117,599227661268308349573535293487),(1118,103912439218208),(1120,62126165450784),(1121,2312442300355490579888528234397719),(1122,413),(1124,7343088965789655503642497999257626),(1125,8486186851289478258712),(1126,63144820480378256494269469948987801634),(1129,1094495120403906699),(1130,1094498968359362743),(1133,124806851911818),(1134,120409141239986),(1135,7505387856700126030729720984199195),(1136,125358017364121),(1138,8486484144393913065499),(1139,13892763793),(1140,1099011914909311159),(1152,8486331036855090659496),(1153,13208413754460270772294),(1154,117659959247000),(1155,13893034119),(1156,9187577558973266985127),(1157,1135043461848514770),(1159,14315123789751940145186),(1160,1228827),(1161,125357748928669),(1162,11806425144171730042905),(1165,95669055742095),(1167,1441220604195110944),(1168,1116999372497830022),(1170,73450729886136926427529384),(1171,14020088512500852465771),(1173,124806852042890),(1174,15975555966604409176111),(1175,222108463186019),(1176,13318999609771288756258),(1179,76471716269594692771987590),(1180,1089973926376063130),(1183,11806479223655571611689),(1187,247605539200129040543652315146),(1190,136904500273346),(1191,1085497268139040913),(1193,1094478076094898330),(1194,1139544862318100653),(1195,1099011914909565142),(1196,120410617757883),(1197,13892796561),(1198,136904768422005),(1199,9187564044322335940742),(1200,108202698242195238399959087),(1201,15302484168),(1202,9150404814659709632569),(1203,13624287371),(1205,1612345298024734790),(1206,1544798451580682290),(1207,1540294300586926102),(1208,1540294300586926150),(1209,282280555164959807612756787240),(1211,7158183480143924772998),(1212,12550643854),(1214,842273196279382070),(1215,1080977168656080974),(1216,1121529913046163637),(1217,6936818042713322913947),(1218,106665245892762),(1219,1094498968359354550),(1220,114852675792886373519163437),(1222,788223404419432497),(1223,1094498968963571890),(1225,3367548648892260790728930442054176270729756678),(1226,8966135553749580988598),(1227,8929066404873044705419),(1228,14429569159),(1229,76171477315281164759916679),(1231,73148498426729119146492038),(1232,2089335797133173826439968242941962),(1233,111829918476942290041921591),(1234,15369437304),(1237,11437499272096421175334),(1238,38687840053155602192711712),(1239,102266259726479),(1240,11806479189566281744401),(1241,100615448510550),(1242,599229174639565999459250823302),(1243,963870386017198219),(1244,1040438178900009098),(1246,10537255051),(1247,13651113095330943262770),(1248,125357345972377),(1249,9335174031210079281335),(1250,487304290122605574901487157182466651111458),(1251,837748703112060986),(1252,927843787484307514),(1253,12550643862),(1255,986406528176316550),(1257,163425616307353245215308726278),(1258,118209849516210),(1259,111829881506892948957519927),(1260,120409074057386),(1261,11745280135),(1262,11745304711),(1263,103366643761291),(1264,7932942225442216304793),(1265,106664776032399),(1266,12282183833),(1268,76473487157030168680571050),(1269,118209245298823),(1270,1080977169528700945),(1271,1080990368231719014),(1272,14429905038),(1273,102816619405465),(1274,1080977172750008378),(1275,968389380350853254),(1276,37783396502000237560561704),(1277,139103523496130),(1278,125358755561629),(1279,11745222672),(1280,986406528444915883),(1281,118209782038662),(1282,118209782096015),(1285,927825095786635288),(1286,1974499),(1287,1139547611231781052),(1288,8486321992267675230262),(1289,8486321976872633163830),(1290,1139513522210095274),(1291,963870386151424134),(1292,138553096478876),(1293,103916131229862),(1294,13577348635934797389872),(1295,13577348635934797389871),(1296,1558304301049831450),(1297,873799495061684358),(1298,13624361099),(1299,1134975281925840971),(1301,8929210537654111821963),(1304,14631461015),(1305,10268844167),(1307,9298276039463032750258),(1308,8929061901823173116039),(1309,13208386729564038815782),(1310,981886983818403975),(1311,8043618171440029876359),(1312,9298194954321929101383),(1313,101167351849095),(1314,7158165463547801551002),(1315,1035941173657477222),(1316,1117005966950203505),(1317,11745280112),(1318,927820697337643121),(1319,9298276032309361516649),(1320,11745280145),(1322,79724123611272),(1323,9731924104),(1325,873799495061987466),(1327,13087727702),(1328,13355924648408021327914),(1330,76171477315259724081848489),(1331,9335169527061702738093),(1332,132506989699121),(1335,1089984369185931377),(1336,1135020365459718257),(1337,124806650757288),(1338,8412557571359201657000),(1340,702640714290946076),(1341,247606446115881703097323814922),(1342,108203325485551235583762502),(1343,7626800101776549144912080545464376),(1344,1099011914909573335),(1345,68915671624569631903293594),(1346,1094477526137757831),(1347,68915671629080378624761991),(1348,9335169527061367193780),(1349,1026938926634991766),(1350,123314603015258981706301506),(1351,14363025563),(1352,76473708765688919074701484),(1354,9298280542513306992820),(1355,11437499272096421175318),(1356,1117005969499996217),(1357,873798944500670602),(1358,810742502202245148),(1359,122407096840672632358789126),(1361,9335174031211085889705),(1362,8929151952371149299727),(1363,837769589873303595),(1364,113813011087375),(1365,1035926881885814886),(1366,9150620988537844391975),(1368,108203104088588605979025455),(1369,1139544311555645621),(1370,10335936647),(1371,11806492730052850343968),(1372,11437247068317056942099),(1374,11807051172558286553136),(1378,117658012532764),(1380,138555110088899),(1381,124806113878154),(1382,106665245892765),(1384,11745312913),(1385,1914089222441812010),(1386,10537279627),(1388,1121513960731254839),(1389,963870381587243063),(1390,1094498968896454834),(1391,1116994970222714923),(1394,73450656238788712510881960),(1395,91281500277175285891588110),(1397,539806541522783718841309659287),(1398,11843327642267988451354),(1400,132505513279574),(1402,136904500068509),(1404,11142099159290017587238),(1405,1080966172666880043),(1406,9335174031210079535318),(1407,1134986279256989775),(1408,1135039061318303868),(1409,8855473044873370263623),(1410,103366643761309),(1411,69521167673662056447795350),(1412,1135009369000632363),(1416,13892821131),(1417,14698029195),(1418,12282110087),(1419,14429905041),(1421,119859250954390),(1422,1094495120403849351),(1426,9150512881256066572303),(1427,8929210537655386980490),(1428,1089990971020664967),(1430,14429913271),(1431,1080981572138696790),(1434,963883579619549270),(1435,9298276025718331900056),(1437,125359023997081),(1439,1035907086716551247),(1440,79172421369935),(1441,113259362263146),(1442,1072111691360831840131811246127),(1443,14429904953),(1444,594280737700042141960805670944),(1445,139101241565341),(1446,8966135553199758074039),(1447,102814740168732),(1448,1080966725309087856),(1449,8892366572059559641222),(1450,6752206471942394576920),(1451,1116995522328051832),(1452,1116979028982546552),(1454,203417369329699),(1455,7505061047482074353876184387477554),(1456,73148498570861901555875974),(1457,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e424081db1165 0x1c8c45d84150e5a 0x1544359869708ca 0x1c8416587270632) (w 0x17d420d85288373 0x1fac0e3806702fe 0x119c38581db08fe 0x106e23287230282)) (q (w 0x106c240844506c1 0x119c38582110372 0x504392878f07d2 0x1c8c45d84150e52) (w 0x14c4359869708ca 0x1c9c2ee859d09c6 0x6e602887210596 0x1ff21b0c33d0a75))) (q (q (w 0xa7220dc25b1546 0x106c39344639306 0x118a20dc1b90596 0x14410886b310aa) (w 0x50427b841b117a 0x119450687231566 0x1acc0bc87210d2e 0x8440dc82cb0e4e)) (q (w 0x2a3c24d441b80a2 0x29a4262447f853a 0x1fc42a885c105c2 0x50423f81fd0486) (w 0x1ff42328a0d0e46 0x283c24e86970e56 0xb1422e895508d2 0x1c9c35981790836)))) (q (q (q (w 0x14410881b90596 0x5e43f7833e8837 0x1aca23fc72d00a2 0x1504294c24315b6) (w 0x125c0a084e303fa 0x11a450687230d2e 0x1440dc86b308ca 0x136229dc2cb0e4e)) (q (w 0x144390c3190b9a 0x1274152841b0e5a 0x11a400e453b8a76 0x18f420d847e8e53) (w 0x14ec108829d01be 0xcfc4e5863c88ff 0x156c05483190aa2 0x1acc0bc847f03fa))) (q (q (w 0x84420d872d00a2 0x7f4294447f8ffa 0x14a60dc86b3092e 0x2b12390c2d10e41) (w 0x186439082df0576 0x144359817904c6 0x18f2390c41b0e5a 0x90c19f81fd0d0e)) (q (w 0x1504294849d0e42 0x172c18c84e30aa2 0x14435981790282 0x14ec108841b0e5a) (w 0x11fc41087270852 0xb2c39387290596 0x1cb402888928423 0x2b6439544298836))))) (q (q (q (q (w 0x138c2a087ad0486 0x7f4359814100a2 0x14a602884e288ff 0x111424b849d0f95) (w 0x1cb40288481141a 0x106c108842908fe 0x6e616587270372 0x4bc506823b08c5)) (q (w 0x6e457842118432 0x1a5a0dcc2cb0e4e 0xb2c39381b908d2 0xe0419e83c08373) (w 0x86635a86b10d7a 0x1b0c27588650d75 0xb2e1b88a8c8477 0x106e06b82ab0159))) (q (q (w 0x41c214c2ab1129 0xc3c423879e88ff 0x1a1e0f883e48a77 0x225a359c0831331) (w 0xcbc1ca4721855a 0x1f2e0ed834e865f 0x2fc2c18b510b8d 0x292c12685c79496)) (q (w 0x1fac37e8a448fd7 0x171c14a8a4b049e 0x171c4ef8a5a8b8f 0x2a6a2e3c7eb0dfa) (w 0x292c37e85c70332 0x1fae45b84428b8f 0x1eba3f7c2650db9 0x7940e347f18416)))) (q (q (q (w 0xbb421e86f68ffb 0xde41e0482185d2 0xb1e1638b0490ab 0x76c0f180950c0d) (w 0x224e1ba89fe90cb 0x21bc44bc96f0cdd 0x1ea405485db0ae6 0x1444d9821b0ac6)) (q (w 0x34437f88109167 0x86c2b189b31166 0x14429d48b380a2 0x1c4429b870a916f) (w 0x22ee38687170e26 0x22ca2b8c30f0ae1 0x116c24048b3817e 0x5f60be87b108b7))) (q (q (w 0x1ec639c89bf0e69 0x29245ec9bf0c8d 0x39405c82c300ba 0x2a5421786731166) (w 0x85412688310436 0x1a7c1f0869880bb 0xb0e35286970d42 0x1a5e2fe853b0be9)) (q (w 0x1a6629d8825072d 0x18f40bc81e30b5d 0x22ec34b86990e5a 0xb0c2ed85730b6e) (w 0xc1c44c83cd08ce 0x7f402e8051001e 0x11a421680e50152 0x20c454a88b30186)))))) (q (q (q (q (q (w 0x86c12682150976 0xa7c16384dc80bb 0x12ee0338696885b 0x72425d84671175) (w 0x176c27185b70a62 0xa4c23280570586 0x76c0fc842d02fe 0x10bc02884d102fa)) (q (w 0x39402e83ef0252 0x7f441884690186 0x93c12680a90436 0x15e459800f000e) (w 0x211c02ec0510f3d 0xa4e40288b282fb 0xdd420483e90bfd 0x205418785750f1a))) (q (q (w 0x1c341f087128587 0xb0e5238a6f0586 0xf8624683810f61 0x9c216c8150e19) (w 0x29bc1f085b90aee 0x20944b6896e804f 0x2cd4013875b0e66 0x12741db84710b8e)) (q (w 0x39444c84d11156 0x9c20a82c2804f 0x39444c824f0186 0x93402b82931166) (w 0x9e0fe821b0152 0x144013853b0e29 0x22cc072889913de 0x9e05480570526)))) (q (q (q (w 0x17c3b487f70d49 0x1fdc32983c28587 0x21dc2e143b78bd2 0x123602883230787) (w 0x185c2f981090fed 0xa9424683b70d2a 0x19cc0cb8a83053e 0x1c013831f08da)) (q (w 0x20c4072889907e2 0x15c06180b90526 0x854126824f1166 0xa4c44c8b2f0436) (w 0x22cc07280c300ae 0x9c51580fc804f 0x22cc10d80c301ca 0x15e15d85e4804f))) (q (q (w 0x4d20cbc32b0849 0xe62149c16f1082 0x20c333431f8162 0xe861d087e08657) (w 0x17821dbc02704ad 0x109623184dd15ea 0x133444487db146d 0x125c21281291202)) (q (w 0x283410886e30e1e 0x86c234846508ce 0xcc01888a0884b 0x3ce01580f2891b) (w 0x6b41498a73100d 0x8dc0b7821b115e 0x47417988d4846f 0x8dc4a942938232))))) (q (q (q (q (w 0x8de10d825504b2 0x86c12c84110b95 0xb14266899a8977 0x125c11c84010012) (w 0x86c12c825502de 0x23541e48adc89bb 0xf26079848d0436 0xf2426689e10501)) (q (w 0x56426e82bf08e2 0x8e412c816f046e 0xf2610d8255092e 0xf24246c0e5022d) (w 0xbcc12c8237084a 0xf2610d84bb11aa 0xbcc1e481550919 0x96411b84bb11aa))) (q (q (w 0x219c45743c98436 0x214a212c8af0526 0x30c21280e501d2 0xf261e4821b017e) (w 0x94a212c12f13d1 0x12043b043b7876e 0x214080448d83ca 0x20c05f81008977)) (q (w 0x9dc1db44dd81d2 0x79457d453b82a2 0x16e625884948aeb 0x2d4a108c4690421) (w 0x2d5444e45e988ca 0x19ce274882c8c7b 0xd1234ac4ef156d 0x13bc2104345800e)))) (q (q (q (w 0x13be272888a8843 0xe72226c4ed0899 0x444289439d89ce 0x108e1fa842289db) (w 0x26d2273c4e71015 0x11bc195451381ca 0x12360ed848c8657 0x11ac018c0310741)) (q (w 0x1ec1b580ff0743 0xb7e02882de8d2f 0x1c8234cc4eb1005 0x1f419544e989d2) (w 0x1a7e237801c8657 0xb0453946a18f3a 0xfd420542c1858a 0xac615889888817))) (q (q (w 0xeda024c0490149 0x19c3004721826e 0x16d41f088248f63 0x9c436e43e190fe) (w 0x289c39e47e18c26 0x1fbe3f786aa9007 0x201e35f82650ed5 0x1b7a405c2650ce5)) (q (w 0x18d641386350576 0xe5240ac2330ee5 0x258c34b4825861e 0x2c0c38a48279432) (w 0x1aec0588620905b 0x13b2420c825072e 0xa3414580430346 0x211e12d89d489db))))))) (q (q (q (q (q (q (w 0x214e353819b057d 0x1d92433c0a90ab5 0xd3a431c6bd10c6 0xc3c53e488b80a2) (w 0x190c31c87d89157 0xaac31d48b387b6 0x231e0c48712917f 0x2b2467c1e308fd)) (q (w 0x98c30d48d18312 0x2366455856091af 0x1c2c386888f0e2d 0xb7434a8806911f) (w 0x15b42ee48e380a2 0x1d8429b875891d7 0x1c9e39387690e6e 0x19bc3e18b5f0ac5))) (q (q (w 0x4a41f789070b7e 0xf3c2ed85b70262 0xa6c0fe805108d6 0x2a2a476c1b1058a) (w 0xf5c09888ed0186 0xeda476c3cf071a 0x221c266800b02ba 0x11bc477c1310252)) (q (w 0x4bc4768a8909be 0x23b61eb846b058a 0xf5c098800f110d 0x73c26683b691e3) (w 0x23c45288061037a 0x11c40ca829b004e 0xf5c0978a8909be 0x18647683db058a)))) (q (q (q (w 0x75c12588930655 0x93c07a81d8837b 0xa6c23885c7037a 0x22ac39941bd853e) (w 0x73e39d87350e3a 0x1840db81b10379 0x223a030c8ed058a 0xa743db81fd093a)) (q (w 0x1c2c37f80d1053e 0x1c3438b86e31106 0xf3c16283d70262 0x12e40988086837b) (w 0x138451041d7825e 0x34437f80510e4a 0xb140eb87b7053e 0x75e02888ed037a))) (q (q (w 0x1f8c0a5879b1441 0xad42ee834f0b02 0x1d8c16181e500ba 0x1a043b4864b0d4a) (w 0x6840eb805f0e96 0x100c1ed82c5047a 0x23b403081bd08da 0x221c544406180a2)) (q (w 0x4c416283d7025e 0x17dc3ed887483af 0x75c0db81bb06ea 0x4c409480610e6e) (w 0x14447681bd079e 0x1c042a686e680c3 0xf3c03086eb0df2 0x18602888ed037a))))) (q (q (q (q (w 0x184441839114bd 0x23ba030c3d70262 0x299c4aa846508d2 0x18616283d700c2) (w 0x3cc44480bd01fd 0x6c41498a0f150a 0xb1403082bf0d4e 0x4143ed862880c3)) (q (w 0x182205ec7510e0a 0x2be427a41b184e2 0x6de12e8261121e 0x6f60c380690a5d) (w 0x10f20ebc0b31571 0x179a125c35106aa 0x1f943f48551047e 0xb0e15681890632))) (q (q (w 0xcae36b83e90da9 0x1e621a8ca110d79 0x163c23c43918312 0xda429785db0876) (w 0x157225cc30f11d6 0xdf453080430626 0xda41258327070a 0xcf444083e91442)) (q (w 0x16042ee859d0ada 0x2ad427943278f3e 0x9c434c437d81c2 0x1d7c15d864489c3) (w 0x1d2c244871e89e7 0x12261fc83f30e5e 0x17fa1f0c3e10f11 0x17dc2a6c5fd0a6e)))) (q (q (q (w 0x1a0605f82588abb 0x11fa38ec577072d 0xd74470471f83e2 0x1ede2c083be8f37) (w 0x21d6152829f0c69 0x20e42b284a90d51 0x107c18c855105b6 0x107e18c85ab08fa)) (q (w 0x12a616d847709ad 0x191a2b2c0bf0b0d 0x20e6326849f09ce 0x16a2277c1b109dd) (w 0x7c42ff488f81ba 0x20c05b8a3e9127 0x13a622384e8816f 0x16a2475c6dd0eca))) (q (q (w 0x216407e808300fa 0x3942b1485981a2 0x23be1bd888091db 0x3f2478c4690ed1) (w 0x119c3b448ed91da 0x1c840e3487d90fa 0x1a9415481a50db6 0x1f8c35281dd0b86)) (q (w 0xd3a0e3c0510bba 0x20aa136c1df04da 0x1b6c0c4852b15ea 0x1414380874d0e96) (w 0x71c028826d09c6 0x9c43b782630d82 0x17c12d86a50ec6 0x2c5447641c78c4e)))))) (q (q (q (q (q (w 0x14c40e58065154a 0x4dc352805109c6 0x1b0412d81c7076e 0x189c138876f04c6) (w 0x94442809284db 0x78c3b4860308ca 0xedc13681db03ca 0x9c4360876f038e)) (q (w 0x189c352825b04c6 0x34444280fc804b 0x9413f86031442 0x138c2ac805f06be) (w 0x1a943b1879f0b02 0x17c43e41c780a2 0x209a136c6a500a2 0x192a1a7c08715ea))) (q (q (w 0x1dc42b182bb1622 0x241c380874d010e 0xd3c30181e30b86 0x98c13886c10ede) (w 0x1ce40e3871704da 0x189c02f87010e9a 0x1dba0e3c6a500a2 0x1d341368271129a)) (q (w 0x9b60e386270e02 0xa9433d83d11055 0x71c13680250cee 0x96028805f0e02) (w 0x1f6c3b882bb1151 0x94380874d0cee 0xf7a0e3c05f00a2 0xec43cd850106b6)))) (q (q (q (w 0x180c4e087db1676 0x76c0f281e30ed2 0x9435287010e9a 0xd3e44d802484db) (w 0xaec36d89f30c95 0x170c1a78771123e 0x1dbc13286c104da 0x14418c8551004a)) (q (w 0x941d9805f038e 0x17e1aa8456804b 0x91a0e3c07d1379 0x11b4012426d84ce) (w 0xd5613c8254869f 0x10aa22bc4690049 0x1c043a687d91226 0x1dbc27086268857))) (q (q (w 0x1c043a6888711c2 0xf5c1a7c34f0eb6 0x1d8a012c02511e2 0xc042e6842b10f6) (w 0x115c3b4834f0632 0x96012877100a2 0x1e9a024c04901f9 0xdfc247430190f2)) (q (w 0x16942788523040e 0x11dc22c87d10b46 0x10400c81a902d2 0x28ec0e687e90652) (w 0x17743c684e30a62 0x1fac1a987890b6a 0x79400e420787d2 0x27ea1a7c47d08de))))) (q (q (q (q (w 0x185a1a9c6150c3e 0x111c1a7437f88ce 0x16ac1bf8625082e 0xd4c31584e50632) (w 0x18a431086230c2e 0xd3e30b846b074e 0xd840c189f909cd 0x16ac22381e10aa6)) (q (w 0x13ac2ee859d0632 0x10ae3ec862a86ff 0xe9430f86150f21 0x115c1bf861a88af) (w 0x183c31283530c56 0xe9c314846d08ca 0xdfe2018623069e 0x74a22bc49f10b5))) (q (q (w 0x138624e84599502 0x172c1a7835f0f2a 0xdfc31083a70c52 0x127c21544e78c4a) (w 0x187c30a83a50f2a 0x941d386290c4a 0x10ae1bf862109ce 0xc642e682ad09b1)) (q (w 0x18ac26cc4e5093e 0x185430f80250fb2 0x62439444e78c52 0xac413282ad0a56) (w 0x1aa4261816b09ca 0x10ac27384830c3a 0x17042718505074a 0x184c27283190b9a)))) (q (q (q (w 0x13841d386290c46 0x139c2e5835f0c56 0xe941a7837f0c26 0x18541d287d9074e) (w 0x2994492416b8c3e 0x122c0fe88468563 0x96c158802507d2 0x18842ed86a90b6e)) (q (w 0x18a431584e50c46 0x151435442b188d2 0x18a431584e50562 0xd4c0b5842b06fe) (w 0x1164012416b874e 0x18ac0b5849d093e 0xd7c1bf85cb06a6 0x5ae1d38629069e))) (q (q (w 0x178a158c1e30bc5 0x144283431983e2 0xd4e0288788869f 0x10ae510837f9036) (w 0xf6c304845981ae 0x185c1e786230c36 0x138606e81188987 0x138e05682d50fd1)) (q (w 0xa2a07bc9b701ed 0x70610589ab0382 0x1afa272c98f0049 0x92273c6250162) (w 0x119c371449b8936 0xf9c243849a89d7 0x1eec01243e786f2 0x209c18283de890f)))))))) (q (q (q (q (q (q (q (w 0x1ea404180fc8a03 0x141e38282a30a36 0x148a2b1c0511101 0x274c292831312d6) (w 0x163c19e87eb031e 0x2d5a0c7c0510bb6 0x75428345238106 0x1442c941d58a46)) (q (w 0xe0424f87c48a47 0x974276452580a2 0x219a276c1670416 0x1ec438a459380a2) (w 0xe1e1c380248b47 0x9210bc2170049 0x12540124497892e 0x126624c8024892b))) (q (q (w 0xb821f8c48307e1 0x14416d42e180a2 0x87e241821e85b7 0x921c6c4830719) (w 0x14426344b18962 0x132602884c8898f 0xe2a262c0510989 0x14426d438b8906)) (q (w 0x11f6028847c89b7 0x9226bc05109ad 0x14416e421b8436 0x169646a802485bb) (w 0x156a2e1c90b0049 0x2284012455b80a2 0x176e02885da8c07 0x1eba2eec0510bb9)))) (q (q (q (w 0x1442e9460f80a2 0x187624186628ba7 0x177a313c9570049 0x265401245df80a2) (w 0x198e241899e8c97 0x92330c4830cc1 0x260401246a59386 0x1b0624189968d53)) (q (w 0x1e3a190c4830641 0x1443e246db80a2 0x87610e80248e03 0x47a38bc8190049) (w 0x28dc012411f80a2 0x1ce62418a668e43 0x923a5c8e90049 0x18c401242bf857e))) (q (q (w 0x1d3650780248c63 0x9225ac4b50049 0x120c544475b9592 0x1da62418a908ec7) (w 0x1f323b7c9870049 0x14421c477180a2 0x1e2602887e48873 0x922b3c5670049)) (q (w 0x120c11a478f95ba 0x1e4602887e8846b 0x1efa366c0510d99 0x14413f479580a2) (w 0x2b602880ac84ff 0x1fea3cfc05114fd 0x14435147af80a2 0x88624182208d47))))) (q (q (q (q (w 0x1e4a3d8c0511069 0x234c012479380a2 0x1efe2418a2a8f77 0x26b228cc0510a31) (w 0x120c59447c580a2 0x1f962418b608f9b 0x92289c4830a25 0x74c0124345868a)) (q (w 0x14be028852e83a7 0x922d6c0510b59 0x14434e46a78d4e 0x40e08180248d3b) (w 0x14fe01280510a7d 0x15e2196c4830659 0x14437f45798906 0x1fa645780248dff))) (q (q (w 0x923fdc483164d 0x1440b1481995ca 0x209e028887082c7 0x922aac0510aa9) (w 0x16e4012482b95fa 0x20d642280248b73 0x1752296c52d0049 0x1443f845d580a2)) (q (w 0x211602888488fe3 0x1faa317c0510c5d 0x254c01247eb80a2 0xd860288360908f) (w 0x92108c2110049 0x120c54a43c98792 0x219e24188ba9093 0x92149c2930049)))) (q (q (q (w 0x120c49c4237846e 0x21f6028887e90e3 0x92039c05100e5 0x202401240f381e6) (w 0x109624184249013 0x92393c4830e4d 0x1441e1485390a6 0x106e028841a8787)) (q (w 0xb6233bc0510ced 0x1443ef42d980a2 0x218e02888628fbf 0x1f2a0dec0510379) (w 0x14446847cb80a2 0xc9e028832690ff 0xf8225cc0510971 0x12221f0c48300a2))) (q (q (w 0x120c51c44898906 0x12a602884a88907 0xb0a20fc051083d 0x2d3401242c380a2) (w 0x221602888ee9103 0x81a012cb1d0049 0x144260420780a2 0x14602884e28983)) (q (w 0x1b6212fc77504bd 0xaac33b44e38f46 0xde41bf83c08eeb 0x199c19e80d10936) (w 0x47423785bf1022 0x1e8e07286b30f52 0x226e13181050ced 0x1f94061833512fa)))))) (q (q (q (q (q (w 0x1e8c074846f169e 0x11b435980e5054a 0x1acc2be87a90536 0x226c19a47a381ca) (w 0x2d3c14d82a513ee 0x280c4be87a305e6 0x156a44dc6b301ca 0x2286054833504c6)) (q (w 0xbcc44d81fd13ee 0x394501897d0f46 0x1674464489b8d66 0x1742ee855b0b02) (w 0x126c054833504c6 0x226c0bf8297102e 0x16fc408866701a2 0x1e8c179811d08de))) (q (q (w 0x1acc0728a0312fa 0xfa423685608f47 0xcf4438817f0fd6 0x11bc333823d0f46) (w 0x2804438489b8d66 0x1e8c359889b0cde 0x228440b489b847a 0x462450c1fd0f52)) (q (w 0x2284151849b05e6 0x1acc08e87a31136 0x19da44dc6b30b7e 0x280c3fc48a184c6) (w 0x146c359889b1153 0x10e414746b38f46 0x32147c0d70566 0x204a006c1f503e6)))) (q (q (q (w 0x204c08b41f581ba 0x156a21cc9eb102e 0xfa456947a38416 0x14c429448178bba) (w 0x22be46285509137 0x22ee36b86db0da9 0x814228822b10f9 0x28ea115c5290a0a)) (q (w 0x65c23e48c9882e 0x10c60958430832f 0x1b5c36a8ab10d55 0x234e2dd84ae91a3) (w 0x1e1246ac20b05b1 0x1dea470c499093a 0x23a636186c50a8a 0x15607a83a100a9))) (q (q (w 0xa621d0c0d70dfd 0xea42a248ed8576 0x1afa477c6c30ef6 0xf5c36248f188ca) (w 0x1abc35c888291e7 0x23cc1d388ee91eb 0xa9444a48ef91ea 0x4143ed861091e7)) (q (w 0x1f6a47ac6af0d72 0x1afa47bc6af0d72 0x16b40f881e30e52 0x1ae404388c50aa2) (w 0x23dc31988f50d5e 0x3ec03a897c8b5b 0x17ac1d086ab01fe 0x15dc4b780a90b5a))))) (q (q (q (q (w 0x23bc35a81b900ba 0x25321d0c3cf0c66 0x25bc35a86b90d5e 0x23bc0dc805d0aee) (w 0x23d648886fe8b5b 0x2a444383cd0d6a 0x6e435786b90b5a 0xaec2a543cd91de)) (q (w 0x1b0c46285cd0c66 0xe861d086c5079a 0xf3622284810d7d 0x16b635786b91381) (w 0x15cc2ed48ef8742 0x23a247dc96f11f3 0x1ae447783db15ea 0x18ca1d0c3a10d5e))) (q (q (w 0x23dc30883db020a 0x18cc29f86aa91d3 0x33407d897d0d8a 0x2cec35a80350742) (w 0x1ae408385eb0d5e 0x23a431981050c22 0x1c403a87f8806b 0x33631981070bd6)) (q (w 0xd4066879b011d 0x41408386110bd6 0xd635786b90c66 0x33635c86af1382) (w 0x2b3229fc1fd0931 0x179c16d86ab054a 0xd447486c50d5e 0x23341e684da8f37)))) (q (q (q (w 0x15143cd81db05aa 0x1b1435686550d6e 0x173436180cd11d2 0xcc41d788c50aa2) (w 0x1abc35c8913064a 0xde424a4035806a 0xda434783be819b 0xe0c05480af0672)) (q (w 0x210418788b706f6 0x15bc30886550d6e 0x1aec02e85810aee 0x2bc14388f0815f) (w 0x3dc1a686970d62 0xf6c36286bd0372 0xed419283d10d6a 0x27044fe8af507b2))) (q (q (w 0x1102143c6b90d5e 0x34407b897900ea 0x6e40578a2108da 0x1ad435e805d0b02) (w 0x2bd41da832507a2 0xa1c35589c113fa 0x1a5a057c6b90d5e 0x2bc3588059069a)) (q (w 0xf641da83d10666 0x1ae44e089fd15ea 0x21432b40598d5e 0x19ca042c35f12f2) (w 0x23142a880350a8a 0x2bc1ed86c4815f 0x6e2042c0850d56 0x1afc4fe84651426))))))) (q (q (q (q (q (q (w 0x1742b7836906ea 0x1ae435a86bd067a 0x1ac402c85eb0d5e 0x1f22057c3d1010a) (w 0x30402e81b90aee 0x3fc07e80a908a6 0x2bc03280670d1a 0x21435880590bd6)) (q (w 0x1abc35c8af50b5a 0x2161e881d280b3 0x1772057c8590515 0x2f432640f78f1a) (w 0x4bc1628762817b 0x10cc1988480850f 0xd3608382228663 0xf5c18388b30016))) (q (q (w 0xf6c3c280bc86f7 0xe0e22e84df093a 0x6cc22e81290661 0x16c43ed41b38706) (w 0x6ce0d9813110ae 0xcc631c81050c29 0x6cc1ed83b3010e 0xe443ae41b38262)) (q (w 0x25840dc43838dba 0x253c38c81d3082a 0x1b2a1d7c23d08ce 0x2bb21e6c63b0eea) (w 0x1b5c06b88450556 0x1eba1ecc7350c8e 0x19ac25744338556 0x145427e85bb0b2a)))) (q (q (q (w 0xc9a229c25d04c2 0x1b2c00e8a610386 0x114c445846708d2 0x1b1c32c86d70d9e) (w 0x68426984730da2 0x176c2db858f0366 0x70e1e785dd0b3a 0x504193c1df1389)) (q (w 0x11a400e81410816 0x163c0d084731116 0x8fc20544db8bb6 0x44c10084db08a6) (w 0xb1426f849d0916 0x68426984730386 0x16dc2c781b308ba 0x132c24641c38bb6))) (q (q (w 0x504212817f0f22 0xb1426f8469003a 0x8f40e183e90656 0x19da0e1c4bf08ba) (w 0xa1c3f7840b854a 0x1202143c45d0e72 0x117426f87cb0996 0xeb40dc42c5858a)) (q (w 0x1ccc2b18823084b 0x12342338710891b 0x1d5c16282630c42 0x8f414381c30daa) (w 0x19120e1c3cf0366 0x114a143c8e50866 0x35c088872f0ef2 0x21142d9828b04ca))))) (q (q (q (q (w 0x68426984730556 0x14142ac820b0366 0x176c2db858f0a52 0xf3c1ed81c3050e) (w 0x12361f48646858b 0x117426f849d1179 0x994246845289b7 0x190426d82a50cee)) (q (w 0x16dc14382c50c5a 0x70c10585db0b1e 0x6cc0d084d308e6 0x1cea0d0c3cf07b6) (w 0x11940d041c381ae 0x70e0e1864c8343 0x19dc143c3b110ad 0x68429681310fb2))) (q (q (w 0x16c433b42c58366 0x6840d9852d058a 0x1d343c38704858b 0xa9426f849d0342) (w 0x1812246c45d058a 0x163c3ae83af0a32 0x6cc1e787850bb6 0x1194234801d093a)) (q (w 0xb14152874d09be 0x1f6414381a108ba 0x6843a68131091a 0x68622e82c5054a) (w 0x90a069c0d31159 0x70200dc2450036 0xce430b41b385aa 0xfd425083bb0c16)))) (q (q (q (w 0x160405980b50162 0x17447d87930f0a 0x12c07c42878702 0xb16031808f136e) (w 0x8f4162807b050d 0xa1e25f83b5064a 0xb1630f81050c85 0x151405e8333050d)) (q (w 0xb1413e8331110e 0x23d2143c23d02f2 0x18a19cc0710aca 0x41430643af94aa) (w 0xebc03883390777 0x5e41438035162a 0x13fc441827d0666 0xf3c1eb82c50fb2))) (q (q (w 0x2a72143c3db0662 0xdea19cc86b020e 0xce4096837b8762 0x4cc1bd43af850e) (w 0xdea1d7c287075e 0xdee14383af0262 0xebe30281070c99 0x223222ec49d0a7d)) (q (w 0x1b02246c6af0d72 0xaa41f544db81ca 0x16b613885188a7f 0x20fc2df833d0ccd) (w 0x17ae13282dc8b67 0xb6a305c84300b9 0xdd42f842db915e 0x18b6073865a8c23)))))) (q (q (q (q (q (w 0x195e43d87ff06a5 0x205a335c8fb0e61 0x2c4c3f6468d888e 0x1b062b1870e8d1f) (w 0x1d1427b838108de 0x4c409681330d66 0xfec200874b0e62 0x20ec054866a8e5f)) (q (w 0x158c0fe870f120e 0x1cc41c08aab0a6e 0x4c427b85db0b6e 0x10043a5812d0266) (w 0x11ac360470f87f6 0x1cc41c0872f0e1e 0x4b4099813109ee 0x1d141fd84010e96))) (q (q (w 0x1c3e5a385228d83 0xaec14c8305068d 0x1b0406189cb0c86 0x4c4099812d0d16) (w 0x1b061fd84010e96 0xe341d48281160d 0x1c3c3a4846508ce 0x4b425f85290ab2)) (q (w 0x741fd874b0266 0x100426f82a50e5e 0xd1c06186c107fe 0x9c44d2472f860a) (w 0x187c143867704b6 0x13dc37f80d113ca 0x1b0426f82a50e5e 0xffc20083fb0e96)))) (q (q (q (w 0x1cc40988133025a 0x21ac03a858c8d83 0x19dc054810901fe 0x1bc418283030cd6) (w 0x187c0988133025a 0x4b4099813109ee 0x1636418825b0766 0xab415588b30ea9)) (q (w 0x1634313466b8606 0x1b4c335840107f6 0xfec313458d8d82 0xf6c16643fb8802) (w 0x4c4200813309be 0x11943a042cd87fe 0x115c292874907d2 0x19ac39882cd0d16))) (q (q (w 0x4b409883fb09ee 0x1b4c2c687510266 0x1c3a166c7450d82 0x7d452d4401915e) (w 0x11fc16d864304b6 0x7452885fb03e2 0x30c33586f10802 0xffc1fe88b083eb)) (q (w 0xff45a382da87fb 0x1b4c33581f50e92 0x1d220fac6c1059a 0xffe0f282cd87fa) (w 0x4cc12d883112c9 0x6d2200c131025a 0x1e2c54b41b58766 0x1504200866b0f5e))))) (q (q (q (q (w 0x115e0fa86b90a52 0x344292cad10039 0x1bfc1ff837b0b1b 0xa9416482db0cee) (w 0xa0c3bd87550a6a 0x7d40da87510802 0x4cc09884f707f6 0x212a141c731025a)) (q (w 0xa2c05a84a30346 0xb6c06c80db02c2 0x82c54b89a313ae 0x1b4c33587af1356) (w 0x1cc427b83fb0506 0x4c4099812d0802 0x16dc29485050a82 0x1ae40da87510bb6))) (q (q (w 0x115c36940d983ea 0x22643e687ec81b7 0x42406f897910d6 0x8cc1d4861f0b2e) (w 0x36c359801d07fe 0x4b437883050606 0x1d4435c81310266 0x36e06c81f5036a)) (q (w 0x272c56a853d1011 0x13840af41b58de2 0x7403c8ad10efa 0x19ac16d81db07fe) (w 0x100437881b50da6 0x36c06c81f5025a 0xff40f8874881b7 0xea430f81091116)))) (q (q (q (w 0x7d420080db0bf6 0x14d43aa40db81b2 0x100433b833f054a 0x190c0fa85290ab2) (w 0xea4162415f81b6 0x36606c80db02be 0x1d1432b82cd1129 0x1a2c1e886430576)) (q (w 0x4cc09880d9079e 0xd9c32140db825a 0xd4c3ff874507a2 0x4c409683cf0d16) (w 0x36423487490266 0x19ac33d86d282bf 0x1bc420082db054a 0x57c00e83ff01b2))) (q (q (w 0xce458a868e82bf 0x4c409683030266 0x36c06c86f1060a 0x36606c815f07a2) (w 0x120a06dc0d10f55 0x23e41cb40c5818a 0x4c646086d8825b 0x87a099c87705bd)) (q (w 0x21c4453819b025e 0xe7c09681b882bf 0x2482096c3790152 0x6d606c83490636) (w 0x21d4329839d0d15 0x49c2df8583079e 0x26bc44e81250246 0xdac34b80f500fe))))))))) (q (q (q (q (q (q (q (q (w 0xc4233801d036a 0xf2423583d108de 0xbcc1af83890716 0xc609680c3017e) (w 0x1b6a07ac25b04a5 0x1fe42b085bf0282 0x6d61c681d2825b 0xc1a0fac0d913f9)) (q (w 0x3643ed425381b2 0xb1606c87d88507 0x221a164c0d91105 0x36400442cd81b2) (w 0xc0e06c83aa8013 0x29d2043c0d9010d 0x364543430581b2 0xc6e06c8af4860f))) (q (q (w 0x4d21a4c0d91381 0x3640fb413581b2 0xdee06c881883ef 0x2cea1c5c0d907dd) (w 0x3644a6439f81b2 0xfbe06c89fa8757 0x2232006c0d90019 0x2c413640d981b2)) (q (w 0xf4e1e982cc84db 0x7f41cb8379090d 0x2c402e855b0aee 0x9d418383b687f7) (w 0x127c3804307825e 0x1faa1fec2eb05da 0xbb4174801d0312 0x13b448f43ff8d8e)))) (q (q (q (w 0xf02200c2ad0ce6 0x115e17582e91002 0x120e0a080f7081d 0x1a42243c2ed05ce) (w 0x119437984690906 0x19fa241c2ed05ce 0xf3c36644a3834a 0x17742ce857b0e0e)) (q (w 0x121c379846b0dc2 0x120c37d82ed05d2 0x1bda243c6910dee 0x2a422b44e187fe) (w 0xb9c02e860b0b02 0x11d4410445785d6 0x17742c7859d0812 0x1bcc17682e70bb6))) (q (q (w 0x121c23684830df6 0x1bec341836688eb 0xf4438384650c6e 0x1bdc17682e9079e) (w 0x15ec1e787068907 0x121e37b82ed05d2 0x51c290850b00d9 0xb9c204840f0832)) (q (w 0x11d4001800105da 0x163c2b7836906ea 0x1b84243859b0b3e 0x6fc17482e708de) (w 0x120c37984690df6 0x103e2b685dc80db 0x86c3f5817f13b1 0x1ab417682e907fe))))) (q (q (q (q (w 0x1b637b806d08ea 0xb9c02e8577065d 0x432e86ed05f2 0x1ba437282f70006) (w 0x11a4270400180da 0xb9617283ee8007 0xf2417bc35f03a5 0x11d435680010006)) (q (w 0x1b417b400180da 0x206c41e82368007 0xb9c30583530152 0x11d435682eb05d2) (w 0x1bda17bc06d0dd2 0xf042bf859d0af6 0xbb4174823701a2 0x1ab400086fb05d6))) (q (q (w 0x1b4374870708ea 0x1ab417b86e50186 0x30c35642f788ea 0x182c37242f988ea) (w 0x2a417582e705f2 0x1a9c0308aca85f3 0xc44082c1057e 0x9540b782f700da)) (q (w 0x1ab417c86030436 0x11d435683c908ea 0xc22b84e08007 0x1b84372806d0dd2) (w 0xb0603f86e0857f 0x167c2c080db0781 0x6242a784430582 0xbac17682e90dee)))) (q (q (q (w 0x1b437480030d8e 0x11d43568907057e 0x27c415f40038dc2 0x153c04084750d5a) (w 0x1ab448380030d22 0x1ab2001c6e108ea 0x402040c47513e2 0xd4c054881b107a)) (q (w 0xb9c04086e50c16 0x1b437482eb05d2 0x22641ba85ee8103 0x34407d80bf0a9e) (w 0x15a440d82eb0782 0xc040806506d2 0xba417380010df6 0x11d4356806d0dd2))) (q (q (w 0xe20783688003 0xbac02e85770729 0xe9c381406d85ce 0x4172870707fa) (w 0x403686e48003 0xc1c29d81348003 0x20629d800880db 0x194203bc1f300ed)) (q (w 0x3043ea40db81d2 0xafe082884483e7 0x1b62160c10904fd 0x1db435f876b1016) (w 0x23142a888e285cb 0x1c5454c88c085cf 0x1ac03484f085d3 0xc1c04042eb8002)))))) (q (q (q (q (q (w 0xbb620b84c88103 0xbde00483051429 0x19da075c0eb0b05 0x6fc41d42f989c6) (w 0xb740b3852a865f 0xff62ac850505be 0xffe3b0889b0f4d 0x6ca207c3e90ec1)) (q (w 0x98c16041b385ae 0x115e3cb87708583 0xa0223ac263057d 0x9b2241c717096a) (w 0x442644878282 0x138600084f8896b 0x14e2276c00109f5 0x417d44f78002))) (q (q (w 0x13c600084f085f7 0x2682002c0010009 0x408f44f98002 0x13ee0008992823f) (w 0xd8a285c0011121 0x454f43638002 0x14d600088a48a43 0xb2a29cc001104d)) (q (w 0x420f42cb8002 0x81e0008206883f 0x91a000c001031d 0x742e785290a82) (w 0x28942c2418f8d7e 0x9406d453b870e 0x3ac29d8582804b 0x272c3244025804a)))) (q (q (q (w 0x1a4a06dc625020a 0x1bf44e5867707de 0x36c312876b04e2 0x192206dc3a70752) (w 0xeb431240eb820e 0x11bc0c78263100e 0xf2435f80db0152 0x156a06dc46b06be)) (q (w 0x74a22ec78508ba 0xe22012c0db004a 0x144c35340db836a 0x144e10782d8836b) (w 0x155a29dc1b10c99 0x156444a82dd03e2 0x195c362453d8a52 0x1b5c40587648a9f))) (q (q (w 0x7222b4c7670d7a 0x28ea2b6c1e300ce 0x96c33b40f781ee 0x174242871c8aff) (w 0x99c05887df0ab6 0x131c24282448b0b 0x37431a459b84ca 0x160442a459f81ca)) (q (w 0x1b143d7805d0ede 0x1b6c3c745cf8dbe 0x2252127c137049e 0x414520824f131a) (w 0xcec061862b0e5a 0x1d9c3af88030b9e 0x11bc2e8846d0e36 0x1cf42cf805301a2))))) (q (q (q (q (w 0x37432780e501ce 0x181a127c07d01fe 0x9c43b9459f8ce6 0x127406645cf8c56) (w 0x632066c783104a 0x80c116418d8682 0xa9c13584ad0146 0x147c00282fb0a22)) (q (w 0x27742c140a3828e 0x7c31287bd01ba 0x13d427880b30156 0x1d1c36c84e3054e) (w 0x10c14640ab8cfa 0x16dc22940dd8516 0x222c1f482a90f1a 0xf9444a85dd0bb6))) (q (q (w 0x19f43a387610466 0x1c641338616828f 0x8b627884f48407 0x141454b82d30515) (w 0x82c2ed85290f8e 0xd06223836085f7 0x67a256c85d0491 0x2794052451188da)) (q (w 0x147e27586fc814b 0x1843ea83670ac6 0x2921b3c66f0b0e 0x23142e6836701be) (w 0x256452f866f0702 0x16fc09782f105e6 0x144414981af035a 0x256437540a58232)))) (q (q (q (w 0x29605288b8835f 0x104a1b3c12f1171 0x66c094815b086a 0xbf408e846d08ca) (w 0x4a6052811905de 0x199c4538581086d 0x16fc235846d00ba 0x19bc09485b9043e)) (q (w 0x29408c82f3023a 0xbcc4ac83670a22 0x4a6288811905e2 0x199c0af83611021) (w 0x56e3ea85bf088e 0xa5c1a583610cdd 0x160c223815b0936 0x11b423286670b7e))) (q (q (w 0x29409487d508d6 0xbcc08e817f0a22 0x19425640a58232 0x176c3e3852f0282) (w 0x199c1a085828253 0x7423784690b7e 0x56e437866f0252 0x105c2e085b10989)) (q (w 0x12742348583118a 0x1c242dc8705092a 0x126c0fe829702b6 0x2942b082930ff2) (w 0x46408e82f302fe 0x56c094801c82b7 0x126c3fc81fd052e 0xbcc08e817f0526))))))) (q (q (q (q (q (q (w 0x4a605285610232 0x4b40adc207102d 0x157c08684d30b7e 0x158400e8141047a) (w 0x1bf41b284ea821b 0x4b41f4868d0886 0x15842ee859d0b7e 0x8f4297810d0faa)) (q (w 0x74052856102fe 0x6ba086c1190252 0x1bf42338667067a 0x16fc1f4868d0886) (w 0x167417882f30faa 0x1abc03085610bba 0x4640528129021a 0x1baa086c19b02fe))) (q (q (w 0x1fac384833d079e 0x160c096c3e90d1a 0x11bc23485bf0cce 0x4640bf8129021a) (w 0x4b2086c0a50ac2 0x199c052856102fe 0x11a42c185bf08de 0xaac45940a58232)) (q (w 0x1ecc28287090516 0x126c0fe82fd0a52 0x4740bf80a505e6 0x67c086865b0232) (w 0xacc2c340a5821a 0x43606880e1015a 0x1afa001c30f0005 0x8bc24c4129897a)))) (q (q (q (w 0x99c34c412d8472 0x6040c3850a82bf 0x14a4282828d015a 0x67e17f8346830f) (w 0x6be32788390c91 0x1c82103c0a9048d 0xe8a117c11d0f52 0x2c06c4239871a)) (q (w 0x30418e823904cf 0x30443081d28527 0xc741d183870567 0x1f32149c2930182) (w 0x30606080ff04ce 0x172c2e142678566 0xfbc1338387074e 0x30600582930182))) (q (q (w 0x2ec1e8833101b1 0x10cc32540d981f6 0x18b408e8587006a 0x34407380e1139e) (w 0x1eba06cc0c101b2 0x5dc01c42678c6a 0x16fa01cc08f0122 0x424306408f8312)) (q (w 0x30400785f10752 0xa4e08485ec82ef 0x5dc0fa83a904f9 0x161c1ed87d482ef) (w 0x1514082877b0567 0xe9c0e98b170b52 0xbfe1d4816b0182 0xe9416483590071))))) (q (q (q (q (w 0x1ec34b82f10182 0x5dc06c83a905fe 0xb2402d803881b3 0x3c06083a9074a) (w 0x16e0bb80d900e2 0x1e8a06cc8eb0ee5 0x720bbc7af05a6 0xbfe0ed81d983b2)) (q (w 0x7ca18ec4a90989 0x16a42a289cb0ef6 0xe9c2cb83db010a 0x16c0608a030752) (w 0x2ec0fa827c810b 0x3c072889901f6 0xcd2042c05b010a 0x20144e5814907c6))) (q (q (w 0x113c060805b010a 0x49c117405b80b6 0x5c00c86da810b 0x10c02287ea8033) (w 0x1160fc837a8087 0x2282060c1950039 0x7f41f34149855a 0x6560a084790492)) (q (w 0x52a0f9c96f0e75 0x166c1cb41f98552 0xcd63bf87c70ae6 0x22da1a0c26307f5) (w 0x23ec21643478162 0x15cc19a81f28697 0x16d4094872683e7 0x1544200412986a6)))) (q (q (q (w 0xcd61a987cf118a 0x143408543598fce 0x1af427486be86cf 0x1f7400d437b8d56) (w 0xe360ee83fc8037 0x7360e685750395 0xafa1d1c7950e9d 0x1c241a442bf84e2)) (q (w 0xf8e3ba8632874b 0x6a1f3c4e10a4d 0x17ac15482a703de 0x43c3fe867c87f7) (w 0x107c16984c087fb 0x111c0f281e106da 0x1b7436b86d90dbe 0x17342d586d10d96))) (q (q (w 0xab41c641e1918a 0x1d1c3b68afb07ca 0x3621c6c5290db2 0xfea200c80704ca) (w 0x82c11982650fe6 0x1d6439f86750d76 0x176c3e388c50aa2 0x16f42a384ae87f7)) (q (w 0xa9c15484fd0b4e 0x10fa20fc5db0b6e 0x3da0d4c1850352 0x222c20f816902c2) (w 0x188220fc3e90cee 0x10b637a86450692 0xb4450e81ab00bd 0x6c202fc26b04de)))))) (q (q (q (q (q (w 0x92c3e841b187b6 0x1fdc02f88c084df 0x189413882f880bf 0x85e10b82728867) (w 0x9ce1fc83f709ad 0xc7613584ab0639 0x1b7a1d2c3a50c55 0x10d636486130506)) (q (w 0x7be13081ef05c1 0x114a170c5cb0b71 0x107e1f4841f0352 0xcd63a183350ecd) (w 0x51a21fc7b30ebd 0x1f4c344441f883e 0x45608881150cf2 0x113e01887a90935))) (q (q (w 0x184a234c49d10f9 0x1f4c362446d8b0a 0xd4435e86bf154e 0x56e346815a88df) (w 0x8040ad83150969 0x92445d8419041a 0x1964368814111a2 0x1f1c36b86ab0daa)) (q (w 0xbb20adc5db0b1e 0x1c5438887190406 0x1b3c2b886ca8407 0x1b72176c8f90daa) (w 0x1b5436c861302be 0x1bc002850882bf 0x2d40fd89d6800b 0x275c290892e80df)))) (q (q (q (w 0x8ac1dc829083f7 0x8162948505040a 0x48427c85210a25 0x110c2258343040a) (w 0x195435b8351102e 0x50c09d83530b32 0x21cc4df413b8d76 0x1a6a0a1c7110e32)) (q (w 0xa3c3244205870e 0x4341e5422b8eda 0x46e08d8716821b 0x17da148c4ef0c99) (w 0xd4630385e5051e 0xc7c13684050f25 0x1dcc2e9873a84db 0x1844371431f8dba))) (q (q (w 0xf2e23686dc8773 0x720a6c14d0039 0x20c00e415582aa 0x2260df80888107) (w 0x720cdc1bf0335 0x55c00e41998332 0x1f603e801c82af 0x7203cc0790039)) (q (w 0x6fc23841d183a2 0x5760df815c880b 0x198a221c5d10039 0x6fc190446d837e) (w 0x11c64ee801c8643 0x720a7c14f0039 0x27fc00e417582ea 0x12a652d801c892b))))) (q (q (q (q (w 0x72256c1bf12bd 0x294400e44bd93c6 0x8860df82208983 0x72262c1bf1235) (w 0x204c00e44d78a36 0x13be0df893689c3 0x110227cc1bf114d 0x1f0400e4441837e)) (q (w 0x118e0df84628a13 0x72286c5c70039 0x6fc42944dd89ba 0xf0e0df83c28a23) (w 0x7205bc0b70039 0x141c00e41c7838e 0x7560ea801c8a0f 0x7212fc1bf04bd))) (q (q (w 0x10e400e45138afa 0x4ce0df81328873 0x72006c00d0039 0x136c00e451b8d66) (w 0x1de03b801c89b7 0x63a127c24f0039 0x2ac00e418f837e 0x6fe4ed801c8157)) (q (w 0x72062c0c50039 0x16c0bc401d8b92 0x149e02d890482f3 0x1e4a0afc28302bd) (w 0x194297454784ca 0x3e6068828901f2 0x84c15c81dd05b5 0x12ac3d682470132)))) (q (q (q (w 0x1dec3c28541083a 0x1b540a085290f26 0x84e13286590da2 0x2d40c3c0f9030d) (w 0x5043d682470152 0xb6c0ef85290a82 0x77c0c3428984ca 0xb6c12180a9016a)) (q (w 0x61e2948541048e 0x185a2afc4710b05 0x15dc294854104da 0x127c3cf426d80ba) (w 0xf6c32645738dbe 0x23142a888450aeb 0x165e1ed80bc8afb 0x75c08880b509f5))) (q (q (w 0x13ee0a087990492 0xfc251459b850a 0x196436a87f50f32 0x13ec33a83ea8947) (w 0x89c251820b0552 0x7943fb81ef1182 0x150429888c50aa2 0x128e2ed85b70a52)) (q (w 0xfce1fc83f30915 0x6940c9809907cd 0x91c01f80150222 0x1fd43cc89ab0486) (w 0x4e41f5403f8282 0x82c15489ab054e 0x148c01f86d50cea 0xfc291419383ca)))))))) (q (q (q (q (q (q (q (w 0x54278403f83ca 0x5043fa81d70492 0x4440c083eb09ea 0x98412e80dd0516) (w 0x5e40f2819305a6 0x18aa00ac20b07e6 0x1f9c48a84a3084a 0x23142a884bf047a)) (q (w 0x82c2ed85b707e6 0x2d406e84f08303 0x64e0db824903ae 0xf9e18d83b305c5) (w 0x1e6411382610b35 0x150429888951116 0x11c42b043eb8a52 0x1b5423c86ca87f3))) (q (q (w 0x13ee31a88a088f3 0x222a2cdc5190b3d 0x43c00d459f83e2 0x26ac15482a702c2) (w 0x14a42a086771116 0x82c2ed85b707e6 0x130457585248037 0x1f520b0c05b04fa)) (q (w 0x181a2d3c1c708e2 0x18fa2d4c64f020e 0x71429c45918b22 0x3443b887f105aa) (w 0x26ac1f9810f01f6 0x15042db80a90166 0x5e429485db0ab6 0x7042f345398416)))) (q (q (q (w 0xab42ac85410a0a 0x2d409f82488383 0x16f60f2847c8b6b 0xe0412d895d0e01) (w 0x171e36c86cf1182 0x1fdc0f7825d0a7d 0xc6c31a453f9182 0xf9e36483e68b93)) (q (w 0x8b21fdc3fb0eb9 0x51404d81eb054e 0x2a5c4458677021e 0xfcc29485411356) (w 0x7bc2ed85b70416 0x63404dc8c50aa2 0x19f420f8758821f 0xfcc1a985990b1e))) (q (q (w 0x107e2ed85b70416 0x99e06880e104cd 0x3f406880a902ed 0xadc53d45d181fe) (w 0x9740f589468bdf 0x11c2f78677112a 0xf3c36f868d0af6 0xcac36b86d903de)) (q (w 0x23142a886d10daa 0x1d622f7c3530b32 0x11d4323440f881e 0x98c31044758c46) (w 0x1d7c34385fc8bf7 0x50c200810e8c23 0x123c1a98599047a 0x82c2ed85b707d2))))) (q (q (q (q (w 0x634131809a821f 0xd4c2cc871b0c56 0x176c2db83e9091e 0xc641f241438416) (w 0x43c1d981430292 0x99c29283350c22 0x50e2f783cf0d3e 0x52430fc3b30c49)) (q (w 0xf3c0a1876d05ca 0x23142a8823d0bde 0x17be0218a208287 0x122c1c783850002) (w 0x16dc02e8581091e 0x10f4224844b0bb6 0x61a98599067a 0x410085ef128d))) (q (q (w 0x2d8c19e843d0896 0x1742c0869f0d96 0x1b5436883530b32 0x50c36786d70656) (w 0x23142a886d903de 0xe160f888948003 0xe3e42883db07b1 0xe3c1d385df0371)) (q (w 0x8f438987570e6a 0xf661328698871f 0xfcc28a85bb095e 0xfa4462855103de) (w 0xa9c10585db0b6e 0x2d8c33244498552 0x1eba225c1110cda 0x23142a885eb015e)))) (q (q (q (w 0x112410585290a0a 0x166411e83fb0896 0xecc46b40af86a6 0x219c29b818d0136) (w 0xfa424783a70372 0x16642ed85b7047a 0x188204dc20b06a6 0x26c00d82630766)) (q (w 0x1a7c269838f015e 0x2aa00dc1430002 0x1eb40c68a97028a 0x6a409e82650bd6) (w 0x51c38a841f081e 0x134c00d87590ec2 0x14a42a088c50aa2 0xd4c2cc85db0b1e))) (q (q (w 0x6e34f80010416 0x2ae11e810f07f5 0x1ccc308858d0dfd 0x2ac1d3809b0372) (w 0x50c34f8335047a 0xb92000c0010036 0x6c0008129074e 0x23142a8823d0286)) (q (w 0xf9c14183ca8003 0x22ea00dc1790d92 0x1b2c18785370482 0x1b5436b86cf05da) (w 0x227c1ba854c8137 0x2ae43385d100f2 0x4a434f809b0416 0x176c2db823d079e)))))) (q (q (q (q (q (w 0x26e000817900b6 0xf9c36e87ef0ae5 0x446285c1047a 0x13a453840af8136) (w 0x149404185831686 0x1a7c00e82670ba2 0x26e000809b015e 0x1a7c04d80ab0251)) (q (w 0x16c0bc80af0416 0x176c2db823d0002 0x145410688d28003 0x1ff40d28019096a) (w 0x106434a825d039a 0x1b640988141082e 0x1b5419588d10dae 0x154411e86590da2))) (q (q (w 0x163c2948531118a 0x6600085db0b6e 0x1d8431184a30849 0x16dc10583f3047a) (w 0x12fc2ed80010032 0x1d843f989150eca 0x26e00088c50aa2 0x5041c882d11355)) (q (w 0x20da055c20b0f12 0x48409f852107aa 0x1d6441481ef0ffa 0xff415382a90156) (w 0x26c0c488d50f12 0x8f400c820b07e6 0x150429888c50aa2 0x42ed85b70a52)))) (q (q (q (w 0x894380401989a6 0x1ff41c984b5091e 0x217c20c80b50166 0x1b5c36c815b0282) (w 0x1b4436a832b11a2 0x163c2948531047a 0x26e00085db0b6e 0x1d5c00a8265007d)) (q (w 0x14c446285510ec2 0x16dc29485050a82 0x26c26980010bb6 0xbea00ac01902f2) (w 0x62401fc8d50f16 0x5e404d8015015f 0x1b2a00ac0010032 0xcdc1b2806506d6))) (q (q (w 0x217c2bd81cd0612 0x1b5c36c86df0282 0x14a429886d50656 0xd4c2cc85db0b1e) (w 0x15a200cc0150002 0x154411e87610302 0x6400a8001118a 0x624055843e8137)) (q (w 0x64c0bc410f8416 0x26c0e082ad0282 0x43c33c87670eae 0x5400c820b07e6) (w 0x150428285b70002 0x629485db0a62 0x10ec037401590d2 0x5dc41f80470166))))) (q (q (q (q (w 0x275c02e85810fe2 0x16dc0bc838116ba 0x4441fe40198bb6 0x1be1d987ee808f) (w 0x23142a886d90f3a 0x8f436c89150c26 0x26e00a88c50aa2 0x4463b081e510c5)) (q (w 0x23142a8853f0ec1 0x176c2db820b07e6 0x4a62948531008e 0x13c404f846909bd) (w 0x65c09f803d088a 0x1e743fe87a709ea 0x16ac2a881e503de 0x176c2db83f3118a))) (q (q (w 0x6242948531008e 0xaa415382a511aa 0x27e3f9820b0f12 0x27c0a1c3db0c91) (w 0xb9c088809f8556 0x4464628551047a 0x12fc094809f0f11 0x420184d30222)) (q (w 0x27e04d820b002a 0xfcc3b083590ecd 0x4462ed85b70416 0x4fc29083d10e79) (w 0x1db40f787fd0242 0x124c3d982a70552 0x4440c488d50f12 0x82c1f9809f008e)))) (q (q (q (w 0x14c446285510136 0x176c2db85290a0a 0x6e00d809b802a 0xaa405981390459) (w 0xf417d87fd054e 0x1cd40fd8018807b 0x660bc85db0b6e 0x23543c4803d0f4d)) (q (w 0x7941e780190312 0x176c2db83f30a62 0x14a42a0820b0b6a 0x2bec01f401982f2) (w 0x11c00d80190ec2 0x14a429880010806 0x1b72000c09b002a 0x1b6436f83e7124e))) (q (q (w 0x26c46285cd0dae 0xecc31140198002 0x2af420082630037 0x44628551047a) (w 0x6404d80af0032 0x26c00c81b3002a 0x5429485410a0a 0x46c11884b68003)) (q (w 0x56000823d0e2e 0x1a6436a40198886 0x8f436e87ef10d2 0x6e41a08612807b) (w 0xf401fc3a70766 0xf636c8001047a 0x3840fa83890edd 0x18d42f685250886))))))) (q (q (q (q (w 0x1b7411985eb03e2 0x8f446285510d92 0x26c2e486568137 0xf436f86c90002) (w 0x1b7201ec6d70db2 0x411e87f3007e 0x1fda01fc03d0db2 0x1b74364809b8b92)) (q (w 0x1b6401e803f0fe6 0xfe05488b6807b 0xdd42f6809f8982 0x1b6436a869f0d96) (w 0x2be434803d02f2 0x172c364801502bd 0x287c1f386dc802b 0x1b7c46284470b56))) (q (q (w 0xf436b86d5002a 0xb8a00ac6d9015e 0x2ce364828307b6 0x11ac0f04111807a) (w 0x2bc00a811107ce 0x17f200ac659007a 0xf611981f107b2 0xe52057c1c70abd)) (q (w 0x238421183790616 0x77422881fd03fe 0x14143c9817905aa 0x293c2a341118a52) (w 0xb9420080d90ce6 0x5411e88c50aa2 0xb9420088c08237 0x91a094c8c50aa2)))) (q (q (w 0x2ec58d413f827e 0x1e8429e40bb840a 0x3b201ec23d007a 0x5162928283001e) (w 0x51401e880705f1 0x5443483cf07b6 0xf64414403d847a 0x19dc2be83db05f2)) (q (w 0x54434803d0a8a 0x46a00cc019047a 0x189201ec01910d2 0x46e0a4862309d2) (w 0x18ac27d87090635 0x6400a83b30236 0x19807a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131953878523959),(1,463918595677175822),(2,23575307942155871548686342),(4,98967590600839),(6,810745249437671470),(8,79174099320848),(10,131953878057015),(12,1080966168841666592),(13,16710975512),(14,14697979950),(15,14362820694),(18,1080982120619196528),(19,1121499123834839191),(22,8486470663288824971407),(24,14161666199),(26,12214255649),(27,614091105973944417241416212617),(28,7379382256351304581254),(31,83020040822863),(33,58830448975883),(34,596752993288739498590337114226),(35,166042362306595),(36,6936786505969716887691),(40,2176927492972508094490),(42,13892804759),(43,702640715096104976),(44,12215099446),(45,1761313),(46,428),(47,61147003124512628533347503398608715808),(48,139100771770541),(49,7526974223339490459784),(54,9187320822454533054599),(55,837769596517171257),(57,96723363809133159824875552),(59,6383339152709354840110),(60,9731956782),(62,9597706286),(64,1121499123834781831),(65,9597673518),(66,9298276012519091912818),(67,16980582594),(68,7600707155339020124207),(71,621570419815997483),(77,76171513988070935238139936),(79,653078576656670766),(81,312047499297970129331802322202770304161591971738107910),(82,11476746374),(83,12013764757),(85,767614102499549753682281553967),(86,32989308600346),(87,1080950232500273198),(89,139100703637537),(91,8043618171440231145518),(93,69521167655636660942741618),(94,1139547055636545569),(96,102815948431406),(98,7932937721840172687406),(102,7627032830268672713277070407032911),(105,12765664862996902682643),(106,1139544862250991793),(108,1135043458022441073),(109,14631461070),(110,1414163272303001611),(113,6899906541816393212043),(117,1080949679992348689),(121,842273745229897842),(122,100617260679225),(123,517972787999858726),(124,45338518530570396226674715),(129,107214867447922),(134,542281213265632504640392618026),(135,6288294769086558857078016349495343),(136,255925836580617680139576488828849171813377039428501537),(138,16912359459),(139,106663836205190),(140,106664104640646),(141,8855121771247381700640),(142,15234842758),(143,18943669410320545996094440448819847202),(144,14905419600110310195234),(145,106663970422918),(146,106664238858374),(147,106664775729286),(148,623996742055922690528515579936),(150,115461137539186),(152,8855274856800871374880),(153,11806997150253546070048),(154,98967590625448),(157,313090019836924404433357042998722777399335),(158,13208413748962376736809),(159,11437233557518778810375),(161,139104327958556),(162,76472601708796735531393070),(164,562982392705581081),(165,411078048925822023393198867443441444667426),(166,100616656707630),(167,765704855117422638),(170,100616522227758),(171,127005875298350),(174,1035920284480225327),(176,65893320177533614264008737),(177,130872972157180921396854798),(178,7302553858654636807934968194465862),(181,14429650968),(184,792718756300308619),(186,833259400894464046),(188,704545),(189,8596867365216134987910),(190,5839044630),(195,2089335803480329581371744435167270),(199,72544035498868365467181078),(200,10994736874783114616842),(202,7261870192064704909931283600498710),(204,102815813951534),(205,94569476735023),(206,102266125508746),(207,14430003320),(208,139104395567159),(215,9298276037809067155484),(216,1139494276729085980),(218,8080520683831348519046),(219,7870322672225898957079418149060642),(220,14362787926),(222,3800385095994014294027),(223,10067435566),(224,130870832177248432049020975),(225,9150566931048664883227),(227,10537230382),(231,7261716725888061932480330596040783),(232,94019452526638),(233,119861197521010),(234,1116995521522630702),(235,11437373171306787553299),(236,792727004046802990),(249,127248593081348227099713558),(250,14429995165),(251,1085466478256726161),(252,3367551376800415157656411500290138221190660130),(257,931005871798895170287752036407),(259,1396198901371297830),(264,132503701987442),(265,69520097379653075266363439),(267,824258247879999602),(268,856720401243530424248489656346),(269,102816619585650),(270,9298276030114432434290),(271,100067639189619),(272,569508639911113083534466506799),(273,107212048482320),(276,1819518574713471015),(277,63145348291008883293891833889204953147),(279,76171477094579490962587762),(281,66524144861216),(282,623997044287575753677247668339),(283,842273745968218226),(284,981902929555538035),(285,113648177664763679797084214),(293,199018786078797),(295,1134992327577665582),(297,13691846850),(303,11142482000992471924750),(310,510077239831298013600399425591),(311,60150082105389812032584132286841421858),(313,208915598712892),(317,1135020366264647741),(318,85772108693537),(319,1441182670238515217),(321,16980131993),(323,139098422403105),(324,299612623036657764125637009455),(327,940939013525403961419945697309),(328,113648177331480815503040540),(329,837748699420696601),(332,68727597850684),(343,11585118260682304167978),(344,684626311486234648),(345,75875295920156),(350,2515266397298923014271456770277404),(351,1441218405171699737),(352,1441182120482643985),(353,4612167936026800947247),(354,16980181186),(355,139100771664029),(356,14430077122),(357,1837530777085706319),(358,16711778498),(364,481917599077490714),(365,4026990640),(366,175925887434784),(367,175925887369248),(368,1139547610359152754),(369,837755302798901281),(371,9150666024530091565088),(372,74962256181103973447884832),(373,14351922699557398528015),(374,569518312129340214870402351126),(379,76471457997162163891142791),(380,8855274910680699306016),(383,765703205647949870),(384,91282754466637057448337422),(385,1139547609620996290),(386,842273747646120104),(387,1121499123834855559),(390,6863017558368784269427),(395,11437526324480443850790),(396,684626315781218328),(397,16711696541),(398,940948080690412007721328410677),(399,63145348291008883589319002928257589277),(400,69520097640877802277199919),(401,1080947483117223969),(403,3991996744684384869592982791661288652735299618),(405,1035930176594927674),(406,9298276019114752237646),(407,8486326530504804843567),(408,107212853936161),(412,6641602578040793202721),(413,12282175630),(415,1441220603993653277),(418,968376736503914610),(419,463918595677020185),(420,13020405913),(421,103371644061222677013782550),(422,878281101167304733),(423,1116992773347049504),(424,63145348291008882482235112238170464272),(425,416),(426,1121496924475826326),(427,1116971880478548015),(432,486447589735653418),(433,117580801514292694204301327),(435,1823975992906154000),(436,1504245711217672206),(445,1080966177365139510),(446,14698127495),(447,347),(449,6125901788082387373775800200724527),(450,62126433763345),(451,120410953375858),(452,14631485651),(453,1139513522344231051),(454,623994322211710803653389836320),(456,91277847448039477437923375),(459,188022327492630),(460,188022327394326),(461,1540278906820018198),(462,4612194984013179772960),(463,14698430617),(464,12214755382),(465,25234964581),(466,138549002207256),(469,16711901378),(471,1116978479159509025),(475,1121499123901980838),(476,113262785069169),(477,684623018655490077),(478,1558308699096408090),(479,190221619118106),(480,1558295504352788506),(481,1080943079433035808),(483,8855364980476370952247),(484,102816619053134),(486,7600896313666168094752),(489,139104932815042),(494,1116992773615460380),(496,8486484122404553154610),(497,6715317436811498143776),(498,68723436552224),(499,136901680381985),(501,255045874448277913801855459360),(502,194621209362531),(503,16980304066),(504,1859699),(505,203417369485362),(508,1035912036196597806),(511,8854941590977664901134),(512,76171477301748375308673079),(514,131956832059439),(515,9298001285247925452954),(517,12684034080),(518,13208337187767973437478),(525,50031738830877),(528,11806479219253095694365),(531,13282196226605859799080),(532,32438814507037),(533,58829979639834),(534,126450682527768),(536,9335174029561080242357),(537,72542412068318283310170144),(538,102262903357464),(539,1558330690402738255),(540,968365739441569838),(544,7158178958401281769519),(545,1859630),(550,1441218403963764753),(551,68311946634054414225162354),(553,33801217365467661710479232388333880489371964375074),(554,1261591),(555,6752183903911110189082),(556,481935193209790493),(557,1139543212446818480),(558,7748177509188844838934),(559,1085495067303846033),(560,1139544862250991788),(561,846779546229637167),(566,69520097640877801673220143),(567,623994323835348579800001724463),(568,10268762158),(570,11806618852285980565559),(572,7261672152791911627048988138987567),(574,1657386792527921200),(575,32438814482449),(577,76472896852210410891444338),(579,93696215596118192817561625),(580,1666451723256750181),(582,120410953138230),(584,221199),(586,9596944400),(587,134155586650226),(588,134154512908402),(589,124258908258418),(594,1072111691360620170398830813226),(595,13651153627726985224245),(596,873799495061684270),(598,9187564044321865908271),(600,139104933027954),(601,12618036865013211848726),(602,264949393471234821048244518918),(604,32342566095827116572925966),(605,113809789468807),(606,106664775770158),(608,10067517486),(609,1139523965623427096),(610,94569476775983),(611,206716307144760),(612,206716307046456),(615,14698537099),(618,85772108382241),(619,10335903790),(620,68727597850683),(621,842273195205484590),(622,986391135013363758),(624,84672462807086),(625,1080966175620202557),(626,1017933926738837618),(627,8855256894083166822423),(628,68727060914235),(629,16174833742),(630,1841990940500246534),(631,76471716269583696581935151),(632,1751918947952836614),(633,1135033560404377661),(634,14315123789751604543522),(635,1824012830304206920),(636,842270997189050415),(638,15089887040847405711394),(639,981870490875019297),(640,1135026966757605521),(641,3357640720776872411162),(642,3547451),(643,9150427327159079993390),(644,13892796462),(645,247605841542286926641138581510),(646,1080966727187955758),(647,3350817),(648,6936818045461967290415),(649,873801143523786798),(651,3187043),(652,30789479956497),(653,14429937710),(654,3186987),(655,13087146062),(657,1441214007192518703),(658,10335952942),(659,100065894137889),(660,432),(661,52174511276858908223245567086349860904),(662,139104932995186),(663,463901001343385614),(664,3547439),(665,282280554095039643588122443794),(666,37783396483984737727635490),(668,4243016880121228681249),(669,1116978479695863836),(672,3547447),(673,819738704729284624),(674,136351656902713),(676,896306371543924372040243961903),(677,1711436585998639164),(679,9297978730411383554102),(681,109412398870107956041179215),(682,91282385720947998554710030),(683,1116992772810154000),(684,3547457),(685,30790016974870),(686,916145150349238242314360864784),(688,126453099315302),(689,58829979664463),(690,824244503850336284),(691,1139534962821079154),(692,96723363845178457974456352),(693,2332724719933924086383570313297926),(694,1360130521329647633),(695,3514703),(696,103367400792108542871592982),(698,139104864895004),(699,3514711),(700,837770147146031219),(703,12415631392),(704,3514715),(705,131950657454192),(706,544998782669348889),(707,85771169087516),(711,3449191),(712,981870490338148385),(713,83016886444082),(715,139104864895009),(716,3416427),(717,96723363376734269283360800),(718,3481963),(719,62126165327889),(721,8855364976076176875535),(722,1017928977057505394),(723,1134993428028817454),(724,1134992877669023777),(726,544961395582771217),(727,68722698223645),(728,136352528539703),(729,856716771957098213554621440026),(730,11437373169107428827143),(731,3449203),(732,1139547610090717298),(734,1657386792527921199),(735,9262121066),(737,1135043460707532914),(738,3383599),(739,338961118999187083209317991987273816989728),(741,1884387),(743,1135043455740772409),(745,940939013525403965817992208413),(746,30789479899153),(747,94905289007702009469853725),(748,1228939),(749,420),(750,424),(751,517970588104056911),(752,16645005501),(755,1441220604195176496),(756,1085468127456837766),(757,1441218405239021600),(765,1035911484024496183),(769,842273746773524594),(773,47834259308566),(774,83572145831960),(775,32438948806682),(776,76170812786576019994140704),(782,1040433780785995891),(783,136905304703000),(787,1099002568523825266),(790,986390583378493498),(791,96723215973965194959642656),(792,842274297670320242),(794,138550948626493),(798,824243954093621272),(805,8338914727845095194738),(811,68727060914236),(813,102263843504186),(816,837770147146154099),(819,113258959781966),(823,119856029548634),(824,4612231017761558331496),(825,1441220604195176480),(827,4026990624),(832,100617260679303),(835,563012079787966481),(841,1135039057962598461),(843,13893189777),(846,6107578394),(847,1695790),(848,1441265687795793952),(849,1711436585125765149),(850,9335174021861613166706),(852,1121520564580032626),(877,517972787932479526),(895,63228026216474),(911,62126366629905),(916,1974318),(933,1099002566443196530),(941,138555109695602),(948,76473708756653131980701811),(952,32989308665882),(955,196819561537571),(958,14429593735),(959,3449209),(960,4464621029224211669024),(962,8121122872),(964,481918149437308975),(966,3481959),(967,1017933376915914866),(968,26391433527334),(971,100615380738099),(972,11142297321521979711530),(978,13892788359),(979,11142315338119512449038),(980,106664641511558),(981,118209782169742),(982,1396182408629731366),(983,517946946456313882),(984,9150666050923605835832),(985,68723436568618),(986,109962371203209),(987,235851351670810),(988,8043708243427744768027),(989,986406525961592946),(991,8080637777418975797363),(993,117657006293078),(994,2213825487468602114080),(999,3416379),(1002,138547727220860),(1003,837755852756664378),(1008,1116994972370288697),(1009,3481903),(1010,69521278376644494559854707),(1011,563012079788089376),(1012,842273747041992818),(1013,58830449360938),(1017,544997681010171936),(1018,463901001410535438),(1019,62126433886240),(1021,8080637787865074450547),(1022,1360149213027319846),(1023,3416445),(1026,13893066891),(1027,1117024661197946937),(1029,11806479223651947700256),(1030,120409073827982),(1031,968374535266058374),(1032,102814740168794),(1034,9298275974030614200352),(1038,927825094242844729),(1039,544997681010049041),(1041,8486484121853924925523),(1044,1035930179346415677),(1045,9335174021863693795442),(1046,8855473096552094556231),(1047,138548934950973),(1049,3481969),(1050,16376160370),(1055,12765664862997775466522),(1056,103371643899063401735405647),(1058,1441184320109936669),(1059,846779546565034098),(1060,9298280537012527595635),(1063,11142315338119445266446),(1069,563013732679901244),(1074,9297789591872558473263),(1075,916145150349553544317935140914),(1076,1892398),(1078,8523269561548874670223),(1080,842273197286178931),(1084,131951059410991),(1085,1711436585461702716),(1087,481918149437284378),(1088,8338910223695779127410),(1090,481935193746874447),(1092,136351858401432),(1093,3758489632),(1095,1116979029653635192),(1097,79172421369905),(1098,4026925088),(1099,103371200979037355376304150),(1100,10335953035),(1101,303),(1102,100615448510488),(1104,32989040082969),(1105,136353804820632),(1108,118206762106934),(1109,886401642377635721902182555727),(1111,321),(1113,16980181020),(1114,190225914224714),(1115,56630687948822),(1117,8486340006663701348390),(1119,927827290380279867),(1120,62126165450784),(1121,2312442300355490579888528234397719),(1122,413),(1123,927784408151613483),(1124,108203325485551235583762470),(1125,8486186851289478258712),(1127,32438747373585),(1131,981868287690743863),(1132,59487618107295779518994961689299574863),(1133,124806851911818),(1134,120409141239986),(1135,7505387856700126030729720984199195),(1138,8486484144393913065499),(1139,13892763793),(1142,68727597850653),(1145,12683968544),(1149,63228026216470),(1153,13208413754460270772294),(1155,13893034119),(1156,9187577558973266985127),(1159,14315123789751940145186),(1162,11806425144171730042905),(1168,1116999372497830022),(1173,124806852042890),(1174,15975555966604409176111),(1176,13318999609771288756258),(1183,11806479223655571611689),(1196,120410617757883),(1197,13892796561),(1200,108202698242195238399959087),(1203,13624287371),(1207,1540294300586926102),(1208,1540294300586926150),(1209,282280555164959807612756787240),(1211,7158183480143924772998),(1214,842273196279382070),(1215,1080977168656080974),(1218,106665245892762),(1237,11437499272096421175334),(1240,11806479189566281744401),(1241,100615448510550),(1244,1040438178900009098),(1246,10537255051),(1250,487304290122605574901487157182466651111458),(1251,837748703112060986),(1252,927843787484307514),(1253,12550643862),(1255,986406528176316550),(1260,120409074057386),(1266,12282183833),(1270,1080977169528700945),(1274,1080977172750008378),(1281,118209782038662),(1282,118209782096015),(1285,927825095786635288),(1286,1974499),(1291,963870386151424134),(1292,138553096478876),(1293,103916131229862),(1294,13577348635934797389872),(1296,1558304301049831450),(1297,873799495061684358),(1304,14631461015),(1305,10268844167),(1309,13208386729564038815782),(1310,981886983818403975),(1312,9298194954321929101383),(1313,101167351849095),(1316,1117005966950203505),(1318,927820697337643121),(1323,9731924104),(1336,1135020365459718257),(1340,702640714290946076),(1356,1117005969499996217),(1357,873798944500670602),(1363,837769589873303595),(1364,113813011087375),(1366,9150620988537844391975),(1368,108203104088588605979025455),(1374,11807051172558286553136),(1382,106665245892765),(1386,10537279627),(1391,1116994970222714923),(1395,91281500277175285891588110),(1405,1080966172666880043),(1407,1134986279256989775),(1408,1135039061318303868),(1411,69521167673662056447795350),(1412,1135009369000632363),(1417,14698029195),(1418,12282110087),(1419,14429905041),(1421,119859250954390),(1426,9150512881256066572303),(1430,14429913271),(1435,9298276025718331900056),(1439,1035907086716551247),(1440,79172421369935),(1442,1072111691360831840131811246127),(1444,594280737700042141960805670944),(1445,139101241565341),(1447,102814740168732),(1448,1080966725309087856),(1451,1116995522328051832),(1452,1116979028982546552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf637e87f30e09 0xa0c2a288c10285 0x8f417382ab007a 0x8f40948019002a) (w 0x40c04341298032 0x50e0948001047a 0x51e3b087e70ecd 0x50c00c809b0251)) (q (w 0x1db41d9811a82b7 0x50c094801502b6 0x1c2427486fc8237 0x540a181470236) (w 0xf3c0b040198032 0x9f208dc28307b6 0x50e141812987b6 0x40c11e811b0031))) (q (q (w 0x64208dc001047a 0x3442df80ad0076 0xc7427a85250a3a 0xab449f81eb1126) (w 0x4543a18767157a 0x23142e685c10aa2 0x110c1cf878e828f 0x1304054855b03fa)) (q (w 0x56e00c805b0002 0x7ac0f883670241 0x9cc2f3893f063a 0x154407785a7055a) (w 0x3be06485cd0b82 0x3bc31a86570b51 0x1004238814702b6 0x36400a8115047a)))) (q (q (q (w 0x3be08d8019118a 0x110c24d83c50f1d 0x1494054855b03fa 0x6402d80010982) (w 0x181c084862a8243 0xed41928534828f 0x4840a382ad04e6 0x8f4200805b01de)) (q (w 0x173406c8015022a 0x36608d8019118a 0x3be38484e90df1 0x36608d801501b2) (w 0xc8c30080af01d5 0x100406c8121015f 0x36608d8019047a 0xecc23a84e90c55))) (q (q (w 0x36418d812104c6 0x46c00a88c50aa2 0xecc18d827c81d7 0x40c00c80d901d6) (w 0x187a075c001047a 0x3ac057812104c6 0x24a06cc0d90032 0xa94032849d01aa)) (q (w 0x148c19987a70f0a 0x15141da80bd08ea 0x16c11e828307b6 0x14a429888c50aa2) (w 0x408140eb83ca 0x3ac0a14115847a 0x36408a8019002a 0x1922075c115010e))))) (q (q (q (q (w 0xf6c08ac625020a 0x3ac08dc6fd0506 0x25c30740eb8032 0x10428584f10ab6) (w 0x13d42c583ed0fd6 0x1ff400b813909fa 0x1d4c58483910f4e 0x179c55e82a70552)) (q (w 0x5400081e50a46 0x14c402388c50aa2 0x10606c80eb0a52 0x10c28580b5027d) (w 0x77c487851707da 0x1ecc144887f03ba 0x1dac15682c3055e 0x1d1c3b6876115f6))) (q (q (w 0x411e84010082 0x11c2828541002a 0x5e407585290a62 0x11d2000c0d90032) (w 0xc6c1d9862b0586 0x98c07788c50aa2 0x3ac00a81e50082 0x1cda020c00101b2)) (q (w 0x4142eb8625073e 0x1db43b0831b0c92 0x141400080410dfa 0x6406c80eb0a52) (w 0x563948001802a 0xec4162834d1165 0x8f40b08145016e 0x213a00cc3db079e)))) (q (q (q (w 0x243c104823f05d6 0x14a429888950f12 0x119c23c404184ba 0x44438840438656) (w 0x17040bc83a30512 0x44c13282db118a 0xe4441440978f12 0xfbc0dc40b785aa)) (q (w 0x1b2436a8435090e 0x36600a84d3047a 0x9b403580690a15 0x119c29787ad0372) (w 0x6240a083ef0506 0x191c41486410c72 0x19dc06c884507b6 0x1504462855104ca))) (q (q (w 0x8cc0ef81dd0a52 0x119400a8001047a 0xccc16240698002 0x213c30280650126) (w 0xe0c55681db03c6 0x14a429887050dba 0x119411e80150eca 0x362034c00100d2)) (q (w 0x11d206cc5290a82 0x3e2075c6f90506 0x21fc4728141040e 0xf6c07580b70f12) (w 0x1a41e7801501b2 0x14c4462855104ca 0x184a05bc5290a82 0x119405b40d98526)))))) (q (q (q (q (q (w 0x1a603485970002 0x109a05bc2010579 0x77c05b40eb9262 0x19dc4458243034e) (w 0x1e6205bc5290a82 0xc9a07cc18303ba 0x19dc44580b7056a 0x4239832b08a6)) (q (w 0x1b4432c84bf09a6 0x176c2db858f0282 0x1a4294853101f2 0x74a05bc6d70daa) (w 0x71c1fc41118606 0x13c416880dc8243 0x6e405a81d707d6 0x19e431181b7075a))) (q (q (w 0x8f40a080ab0492 0x14a428285410a62 0x176c2db820b07e6 0x2dc00a40ab84c6) (w 0x19dc1ed8828816b 0x15044d580150282 0x1e2205bc0b50a52 0x2ac3ab842d0556)) (q (w 0x82c05b8263002a 0x42968069016a 0x2d6000846500d2 0x2d405985390031) (w 0x6600c80b4816f 0x92400c81c50aa9 0x1ebc14580d108aa 0x82c05b82d705a6)))) (q (q (q (w 0x14c42a085050166 0x6605a823d0a52 0x6408183d31055 0x16c034823d0b96) (w 0x660008465016a 0xb7444582b7064d 0x176c2c788c50aa2 0x97413089c480d3)) (q (w 0x1b7c0a080f900d2 0x1b4436b832b0daa 0x14c400084730cb2 0x642ed858f0a52) (w 0x1d5c05581c080d3 0x1b7c10980688157 0x15a2034c0150032 0x1a408787670156))) (q (q (w 0x14c44628551047a 0x5400c85290a82 0x163c021800080d3 0x1a40bc80150bb6) (w 0x3740eb84f08087 0x7041568141036e 0x43c33c87670eae 0x10c10583f30b6a)) (q (w 0x16dc00a806902f2 0x176c29885410a0a 0x230a021c0190a52 0x90c12382b703be) (w 0x23142a882dd1116 0x184a034c5290a82 0x3e4034826300de 0x1b5436f80150282))))) (q (q (q (q (w 0x8f432c86d10dae 0x6429485310086 0x1934147873a80d3 0x1c143148349073e) (w 0x1be00c823d0ad2 0xbac28581b70485 0x75c38d81bd00d6 0x8f432581b908ce)) (q (w 0x42a080430b96 0x3e40a087530d12 0x1a43b3839103be 0x1d7c29785290a62) (w 0x1ae00a80191612 0x119c48782eb0e35 0x17ac3d682a70412 0x1dcc1c881410a5e))) (q (q (w 0x62434487530ebe 0x202c0a4806e8157 0x411e85690156 0x14c446285cd0aa2) (w 0x160429485050a82 0x54034801900ba 0x1cf420d864e80df 0x1c24584806b0636)) (q (w 0x1bc00a80690032 0x8f408183aa80d7 0xd4428087b88157 0x44c02084eb0636) (w 0x2ac00d887f0f12 0x9cc0a486731362 0x54037806b055a 0x1544021800100d2)))) (q (q (q (w 0x14a428288c50b9a 0x10600c805d0b02 0x1a60bc8141030d 0x50416a82d7030d) (w 0x5e43a9875f0722 0x1b7c10986dc80d7 0xa22037c0150032 0x1d0c3b38765055a)) (q (w 0xb5c13981868157 0x2ac0358391055a 0x25a055c1790282 0x1d7c3ae82ad08ce) (w 0x173423980ab0eae 0x15dc2948531118a 0x64000806f00ba 0x10e00a80410086))) (q (q (w 0x1be18d83b308e9 0x2394034c2d700d1 0x1ac43f82c304e6 0xeac31a83e700de) (w 0x23142e685510636 0x10c00c85290a62 0x1a2021c041002a 0x1be437a82c3055a)) (q (w 0x10c37786c90e12 0x119400c8041002a 0x42431140018002 0x237c41f40158bfe) (w 0x176c2db805d0b02 0x661c083530b32 0x1063b3889307c9 0x1b642f687e10b3d))))))) (q (q (q (q (q (q (w 0x1a615f863e8087 0x11b202fc7e700bd 0x2fc44b406b8186 0xa0c2a2406f8152) (w 0x1afc3f388c10d8a 0x435586af006a 0x17c3ab40978d3e 0x16ac3a186d70ec2)) (q (w 0x14a42988047118a 0x2ae3f0813080bf 0x10a413881b10c55 0x2ce0f288c10fce) (w 0x2ac059896f0e6d 0x2a405c8b49099e 0x7c02e857701fe 0x2ae34f809700d6))) (q (q (w 0x10a4326888f01f9 0x2ac36e876b03ca 0x1e9c32d40ab8d3e 0x21e40e48adf00be) (w 0x2ac032807b00fe 0x2ae34f85290a62 0x25a05ac1370af1 0xb62055c0ab120e)) (q (w 0x40419780d103fa 0x19403d8300816f 0x17e02f876481bb 0x230407f80b90fc1) (w 0xf6c17c40f98db2 0x2cc1c6862504e2 0x3e405b80b90002 0x25c34f80ab00be)))) (q (q (q (w 0x1dcc21485748157 0x2ac3b584e903ca 0x1a7c04b805f01f2 0x2ce05c81628157) (w 0x1ec06e88790086 0x14a429880ab00ca 0x241c34f809700be 0x259c34b4043812e)) (q (w 0xcec00a85bf00bf 0x2ac03f85be8157 0x2de3eb82e28157 0x159207cc9bd0f61) (w 0xaac07c827d00be 0x34405b887f05a6 0x2ac07f833b01fa 0x17e04b80430d3e))) (q (q (w 0x17c03f80dd0cb5 0x10c29485310156 0x25c483869f012e 0xafc28c85e48087) (w 0x17e462855104e2 0x2b7c30281e30391 0x10e233804280ff 0x230429882a703f1)) (q (w 0x6240f285290fee 0x10e2358042812f 0x16431982ab0fed 0x4743d4849681f3) (w 0x12c441a8907099e 0x43e3f387d48207 0x12c42e583a70c4d 0x40e081846b0227))))) (q (q (q (q (w 0x4e63ea89b10021 0x18cc09d83d50d69 0x1af40f284290f22 0x435f846f154e) (w 0x23c3fe413b8d3e 0x230412d830d026e 0x10c448384cf0b06 0x1a7c29485310276)) (q (w 0x1ac00f408f8086 0x1ff424e828507c2 0x96c18681371212 0x10c448388c10fee) (w 0x1a7c29485310276 0x1b62035c08f0086 0x1a7c02186c90136 0x43e08785828137))) (q (q (w 0x4ee000813b0d55 0x5cc06185c7003d 0xc34110846d099e 0x4c4195825b1446) (w 0x4ec483869f0d92 0x106c32441318086 0x1bf439b8afb0636 0x4c434f806b011e)) (q (w 0x1ae021813b0862 0x1404099408f8136 0x3c267831b0c6a 0x1a7c4628551021e) (w 0x1ac021813b120e 0x3e435f406b811e 0x1a7c047c0010d56 0x1b2434b81388137)))) (q (q (q (w 0x18d418d800f05e2 0x23142a8838d0fee 0x40c483869f0002 0x1ae035809b0086) (w 0x1aa04dc0010741 0x9f2035c46b08ce 0x3e618d85010766 0x424002803b0565)) (q (w 0x83c3d3863d002e 0x14416a82ad0556 0x3f4068887f05b2 0x11c0c480dd01fe) (w 0xd7c29485310156 0x401a83e7120e 0x1634f804300d6 0x45c3d4844f04b1))) (q (q (w 0x241c07c84cf023a 0x4241d9860c802f 0x3c17886970446 0x241c0028103002e) (w 0x1ac0218001006a 0x5542bc400588ce 0x30c4e78438802f 0x2e4260403b8fca)) (q (w 0x19840ab803a8087 0xee00280c50186 0x14600288c70d95 0x5d2035c32101fd) (w 0x2ae4448281033a 0x193206ec00513e9 0x7c421440f988fe 0x19c2081c6050c9a)))))) (q (q (q (q (q (w 0x22ac196871b12fe 0x43e2ee878d082e 0x43c30286870ee5 0x3741e786110082) (w 0x26c01d801f000a 0x158445b8666821f 0x149405480bf01ce 0xec00f810f0982)) (q (w 0x1f92087c09b000a 0x26c062811d8186 0x2722062c005021e 0xc540514131800a) (w 0x92c0d583770686 0x287444a80191206 0x7c422683e91192 0x42f987130e1a))) (q (q (w 0x16744198353000a 0x105c3bb85290ab2 0x2d0200cc5dd0f1a 0x17743c680191156) (w 0x6626080051492 0x9c441481210c41 0x17f40f8888b112a 0x130409880190eba)) (q (w 0x28e054834a8033 0x31400f84890032 0x1742ed85770b6e 0x198200cc005021e) (w 0x1d8436d8137007e 0xfe01d801f105a 0x1d6400287150136 0x1f407f40198032)))) (q (q (q (w 0x43e1d38018818b 0x15e43168525138d 0x1b2c18788bb026e 0x48600280010d56) (w 0x1dc442d84850c15 0x16fc31a87d5061e 0x38407383cf0cce 0x149405480bf01a2)) (q (w 0x1c6a070c0050982 0x17cc0f883e5079e 0x11dc3514133800a 0x7c420485e50c0e) (w 0x18d4020889507d2 0x4cc18783d1079e 0x7c090809b01c2 0x23142e685dd0f1a))) (q (q (w 0x39c2b040e1821e 0x43e2608525017e 0x4860f888291129 0x1aec08785fd07a2) (w 0x199a070c00101c2 0x93a087c66f0ae2 0x76c00683e50862 0xbb4087804b0122)) (q (w 0x2a405f80c3003e 0x15dc260852500f2 0x4ce00c800500ba 0xe1209cc1c71499) (w 0x4ee00285f3117e 0xaac06b84571089 0xdd409fc5f70bca 0x4c409d88c50aa2))))) (q (q (q (q (w 0x18fc38f85f6828b 0x4ec0a280a90ae2 0x7c09880170272 0x15dc04d8133074e) (w 0x38400c800500ba 0x401d86ba802f 0x130405483968033 0x208c59f805d0aee)) (q (w 0x143888019003e 0x1d6200bc0e1002e 0x5c35f8715007e 0x2aa00bc0050002) (w 0x2c1c01687bb025a 0x12341c380c30752 0x153a00cc0050002 0x18cc35e82ab079e))) (q (q (w 0xb600086ab00b2 0x149405f80e71241 0xb406e803f8982 0x15dc06681028157) (w 0x231402e813b0b82 0xdf449040cd8b96 0x33405540dd803a 0xb406e803f003e)) (q (w 0x17f200cc0170032 0xfc06e80190242 0xf3c3ad4019805a 0x138200cc0170032) (w 0x12a431280e70172 0x37417c825b04e2 0x6435f86fd0ed6 0xf3c36240198002)))) (q (q (q (w 0x181a016c00106f6 0x149444985ed09d2 0x7c412d84a901ce 0xf3c31a88950cee) (w 0xf3c077403f87a2 0xeaa01fc03f0d92 0x64016803f0dfa 0x1af422c86328033)) (q (w 0x1aac02c86b10d6a 0xb600c80050002 0x248401fc0bf037d 0x1f8426440ab838e) (w 0x1b5409884170086 0xccc04940dd8dba 0x159c129800d0127 0x7f43c740e180f2))) (q (q (w 0x38431a877101cf 0x30c06880ed1146 0x2ac26085250086 0x11fc138864c81df) (w 0x4fc0b581f11116 0x14a42ac80c30176 0x6446285c101ba 0x2ee0168017000a)) (q (w 0x7f441488e50ee1 0x2ec00f878f019a 0x23142e080dd0b96 0x2ee0168019002e) (w 0x10416f81f106a1 0x14a428285590c6a 0x1742c088c50b9a 0x172c07780ba8083)))))))) (q (q (q (q (q (q (q (w 0x23142e080dd0156 0x2ee0168019002e 0xf043b8818512e5 0xcf406b841b04d6) (w 0x1dac3b082df02ce 0x1d1c36c87150e6e 0x2ec271864905f2 0x14a42ac80010156)) (q (w 0xb4002805d0b02 0xed205dc0170032 0x280c1ba85f10086 0xbf400786fd0dc6) (w 0xb400280bb0016 0x33606d82e08177 0x286404687b503b1 0x1494021804b00a6))) (q (q (w 0x1042f6405380fa 0x8ac3b0404183e2 0x14c02086d90e6e 0x19dc0ed825b0952) (w 0xc6c0668635112a 0x14140168019002e 0x160446285cd0a52 0x6605d800500ba)) (q (w 0x1be417084e90e11 0x6417986c90dfa 0x23c00bc0bb002e 0xb658a89208033) (w 0x1f843c040419626 0x14ea029c6dd0daa 0x1f63fb88c10556 0x10cc3b5405380a6)))) (q (q (q (w 0x1c456a833b00a6 0x5c00c8b151242 0x1f94019866080a7 0xce00280c30472) (w 0x1f9c00283db1601 0xdd409d408d802e 0xaac04680bb8bca 0x23600b87f70262)) (q (w 0x1b64066c5a307fd 0x140298879011a 0x21c31a4053802e 0x5c2046c31b0fee) (w 0x225444c807103b6 0x234077c4e30b06 0x6400b831b162a 0xc6c05d401980a6))) (q (q (w 0x641e181310556 0x1db2029c01700a6 0x138c1f280bb87b6 0x21e41e180530db2) (w 0x18e200cc0170032 0x1c243fb82ab07b6 0x6436486fd0fce 0x664348017802e)) (q (w 0x21b419d4053811e 0xf6c57f408f93ca 0x26f456a806515ce 0x1f843f3807d1372) (w 0x177412d87e3011e 0x14c00b80051182 0x189203ec01903ca 0x1c4324833b057e))))) (q (q (q (q (w 0x21e4066410395aa 0x160a066c6d9000a 0x15440668b150206 0x1f43b586d9118a) (w 0x23403ec0530032 0x2c54077408d8032 0x1f404680cd0636 0x1be200cc01900a6)) (q (w 0x1b2437e8869012e 0x100c00c865f0dde 0xd2a00bc001002e 0x93a00cc179079e) (w 0x3740d784ff0ba6 0x1dfc3e787ff0032 0x176c1a985770b02 0x2a4021800500ba))) (q (q (w 0x10458a89210156 0x5c01a84c10a4a 0x228c07040198002 0x39c14640538086) (w 0x2dc3e780530c6a 0x2484020801906a6 0x10c06885cb0156 0xd458a805b0a4a)) (q (w 0x2af200cc001002e 0x14e3b2862304e2 0x6600284050031 0x1f605c85d91241) (w 0xd401f80ab04fa 0x23600c80170002 0x13412f80b50111 0x144f2833b00ca)))) (q (q (q (w 0x25e0008017006a 0x179c05ac2711415 0x4c45248097028e 0x177446287e30aa2) (w 0x21e400b80050286 0x2c6a04bc08d0032 0xf3c09480b907b6 0x2de0008017006a)) (q (w 0x154409885e714e1 0x96c066c005118a 0x85c026822f1486 0xd405c89e50676) (w 0x2d452440dd8002 0x25c05b80dd019a 0x6443c8017000a 0x2b544904019811a))) (q (q (w 0xd458a807c811b 0x248204bc001002e 0x2c541da833314ae 0x96c5a28052816b) (w 0x231429482db0aa2 0x16c04b80b480a7 0x25e0008017006a 0x4c415682d90ecd)) (q (w 0x9640fe828305b6 0x134044825b02b2 0x279419d808f01a2 0x21a443c80050172) (w 0x5c00080350032 0xab4029408f812e 0x23c09481470262 0x6404b886910f2)))))) (q (q (q (q (q (w 0x660008017006a 0x2c542c188af0205 0x5c01a876b0db2 0x179c05d408f8002) (w 0x231412b855104b6 0x13432485830056 0x2e44f2833b020e 0x2bc191860110f2)) (q (w 0x5c01a86d9011e 0x288a00cc0190002 0x9e44f2833b009a 0x2a447d84fe811f) (w 0x5e4511807101fe 0x2c54047831b0756 0x5c00080350032 0x22fc2b88828812f))) (q (q (w 0x148c05482e309fe 0xd458a800508da 0x154402e85770002 0x242057c179118a) (w 0x1e4076804b001a 0x96c13a80af0a4a 0x23c18d83ab012e 0x401a8019162a)) (q (w 0x5ec268400d802e 0x12c450c803880f3 0x1c444c804b00f2 0x23c18d83ab1446) (w 0x93424c4039962a 0xe42668b1b1462 0x23c08a83ab001a 0xc6c0008035162a)))) (q (q (q (w 0x23ea006c0170032 0x12e03880ff0152 0x148c27f825b1372 0xeac0bc88c50aa2) (w 0xd44348b15011e 0xc6c04386350002 0x11c08f84d480f3 0x79429185510b8a)) (q (w 0x1e401c825b05c6 0x100c43480870c6a 0xc6c0478115001a 0x640008035162a) (w 0xc6c00c400d802e 0x6400683b304fa 0x24b437c400d802e 0x2e402181e50a52))) (q (q (w 0xd400686fd0d92 0x16c1da80170002 0x6600b800d05fa 0x19409b889b0395) (w 0x10c19d81e504ae 0x1b8a021c2790172 0x177c0bc4079813e 0x179c0658398811f)) (q (w 0x79404785b90e12 0x23142bb855100f2 0x5e437a830f00ba 0x1bac1dc86e305ea) (w 0x20fa03cc2f307a2 0x1be419e87a70922 0x177402e87e30b02 0x12942d0408f83ca))))) (q (q (q (q (w 0x62408f854904b6 0x16e438486f9055a 0x100c43481e5011e 0xbd41e886eb00f2) (w 0x1854371865f05e6 0x141dc80190086 0x401a86c90dfa 0xcc4006801702f2)) (q (w 0x1bf41dc80190086 0x400b8035001a 0x103436a400d800a 0x59200bc0050d96) (w 0x3200cc3e906e6 0x1ca4006404388ca 0x191c15f862280f3 0x233c323408f8dae))) (q (q (w 0x233c31d40918bfe 0x1e5c14540978be6 0x15b42f282ab108a 0x15440488189012e) (w 0x14a42828531118a 0x2c9403f40af800a 0x22fc056407f800a 0x14600280510f72)) (q (w 0x158a05acb150119 0x7c04780b78702 0x1b7a05dc3ef0506 0x1b3c05d86350a96) (w 0x1a2065c0050d96 0xa0c02884c30176 0x17340658729000a 0x1a600688c50aa2)))) (q (q (q (w 0x9c40ed80370c55 0x19dc44a854b10ca 0x286431a835b06ba 0x1734394806907be) (w 0xe8402088c5016a 0x7a01bc001001a 0x19341de831f07de 0xdc36e873b0386)) (q (w 0x17342828581016a 0x104462852900ba 0xf8a01bc0010742 0x435580590a8a) (w 0x225413882b080d3 0xdc1e786350cee 0x2ee1cf807907a2 0xc3c2ca80190ec9))) (q (q (w 0xec3ae84fd003e 0x1e340f681e904d2 0x177423f867710d2 0x1c64342874f08e6) (w 0x18a401b8605000a 0x1a41e8864d0556 0x2ec36e800d073e 0xf440f180f88033)) (q (w 0x2ec36e86050032 0x20741e64019806e 0x1f8413f403b800a 0x15442cd40698bda) (w 0x26c42f140bb918a 0x154405d8271074a 0x2ee03483db118a 0x23142a880370692))))))) (q (q (q (q (q (q (w 0x15b42f140cb80f2 0x19c0f180b2819b 0x1436585ed00d2 0x17dc20d85e48167) (w 0x37629485310ada 0x37606e81890121 0x154406580b3012e 0xdc00288c50a52)) (q (w 0x6600c809b00f2 0xdc294853100fd 0x1aa00cc0790032 0x1742bb834b0152) (w 0xd41e8800502f2 0xde03c80010032 0x51a035c349050d 0x23406c806b09b2))) (q (q (w 0xd41a480370c3a 0x2d6201bc0010032 0x18a40848605162a 0x6401a8349006e) (w 0xa6439e40378002 0x34414186350dfe 0xd40bc839f13ca 0x1ae01b80010032)) (q (w 0x286414c8b130fa9 0x16c14383b50c6a 0xdc00c806b04fa 0x2361cf827c80d7) (w 0x2fc58a80fb147a 0xc7a04bc001006a 0x16042828629073e 0x17429481050b9a)))) (q (q (q (w 0x1ac05e864d118a 0x6600c8037012e 0x185c30d85710c41 0x1742bb834a806f) (w 0x32e18d801880d7 0x1aa070c3ab0031 0x3b600282570152 0x14600280510d95)) (q (w 0x2ba077c0870031 0x10542568017162a 0x7f41f0849d09a2 0x4dc03580a904aa) (w 0x18d433b825b01da 0x384019801f01de 0x32c00685dd0f1a 0x26c00c800500f2))) (q (q (w 0x4140258586802f 0x2a401b827d09fe 0x25c02e846d0aee 0x5c0bc83b30756) (w 0x32c00c80050136 0x5e006846500f2 0x18cc155839f069d 0x6600086ab00b2)) (q (w 0x26405084b3003d 0x59c135853303a6 0x19dc3b885770346 0x106c06b805d112a) (w 0x18cc15580190d6a 0x1ac436186bb00b2 0x1400086ab0d6e 0x6240664019802e))))) (q (q (q (q (w 0x1a401d808f00be 0x14a42a8853100fe 0xe7c02083d1118a 0xce00680190e52) (w 0x2ac05a80bb00fd 0x14c446285510692 0x24a01bc0190a52 0x1e3c162807103ee)) (q (w 0x3458a8b171242 0x2ca01dc0170ace 0x23142a8852901ba 0xcec1da404b80a2) (w 0x248450c807100a3 0x12c58a81d30076 0x14019803700f2 0x10c00b80190b96))) (q (q (w 0xf44020808c8033 0xce0008019006a 0x77429984ab098d 0x14c04e82d703be) (w 0x1fc3d9827310fe 0x14a42e085cd0a62 0x6240008035118a 0x3640a382ad002a)) (q (w 0xd2405580b507b6 0x5c0008019006a 0x2c6c05c827c806f 0xd401b8a0d0076) (w 0xcc00680010032 0x16c03e83b48077 0x28640008035012e 0xcc00c80370076)))) (q (q (q (w 0x3fc02680888033 0xce13e80b913ca 0x140a01bc3ab0031 0x1af419e8079154e) (w 0xaac01b86b501ae 0x1aac358831b0c66 0xee00c80050002 0x140888a0d1055)) (q (w 0x1060068019002e 0x14140c485f90a55 0x2440b381dd03c6 0x10e33b88950a52) (w 0x96c0f180390bd9 0xec1f38677112a 0x10431a801700f2 0x12e00c831b006e))) (q (q (w 0x19dc021825b0071 0xe426686268087 0x10c02d80970066 0x1400085cb0096) (w 0x18d400b80790076 0x6418d80370082 0x17a200bc00d08ca 0x2794068877103fa)) (q (w 0x154415f8615113a 0xf4431c8635118a 0x2c364800d079e 0x1c1400086af001e) (w 0x1940284019802e 0x1bac37c833d0006 0x1b8c37a82fd0032 0x2c501801f000a)))))) (q (q (q (q (q (w 0x400b86af001e 0x1be40c4810c8033 0xbc417983cf0e12 0x5c007800b0d92) (w 0x2a4236403380f2 0x1abc501801f0ae2 0x2c02e85770002 0x1437186f5001e)) (q (w 0x5c01986eb00f2 0x2b42488002806f 0x1c240c4833d055a 0x1bac01b85b90df2) (w 0x7c00c80790066 0x2c17a86f51406 0x4357800f05e6 0x1400b86e30d92))) (q (q (w 0x21c4000c00d08ca 0x3610a8000800b 0x200bc0e90001 0xa5c000401981ca) (w 0xce14a8000803f 0x201bc0df0001 0xa7c00040398536 0x10615080008077)) (q (w 0x2021c29d0001 0x86c000404b8546 0x1460608000809b 0x2029c1990001) (w 0x1694000405f9022 0x1ae301800080d3 0x2038c97d0001 0x1a940004079901a)))) (q (q (q (w 0x1fe354800080fb 0x2046c9850001 0x1d2c000408f860a 0x24e31880008123) (w 0x204bc0e30001 0x13bc00040998f7e 0x2764bb80008137 0x2050cb570001)) (q (w 0x2b3400040ad969e 0x2ce2038000815f 0x205acb510001 0x110400040bb89f2) (w 0x32e3f480008183 0x2066c9cb0001 0xb1c00040d78716 0x376231800081b3))) (q (q (w 0x206fc50d0001 0x84400040e1908e 0x3964ac800081c7 0x2074c3c90001) (w 0xedc00040ed89ba 0x9e013800081df 0x207cc2370001 0x3cc000410391ba)) (q (w 0x186030800081e7 0x2082c5110001 0xd14000410d9102 0x47e28380008223) (w 0x2090c1d50001 0x2764000412d9696 0x4ce0da80008263 0x209cc5130001))))) (q (q (q (q (w 0x136c000413b8a36 0x50e4028000827f 0x20a2c3070001 0x204000406d80da) (w 0x51e17b80008103 0x170a000c0250001 0x5340774025870e 0x8d4077414984ee)) (q (w 0x1c340e78736829b 0x4d413a80ee82af 0x4d60a4805103a2 0x146028806d0271) (w 0x4fc00b869f0ff5 0x10ac333406d8276 0x4fe00c80d100be 0x56605f80830201))) (q (q (w 0x1e2087c10f0ac1 0x1e602981351536 0x56e01380c50f51 0x1e607680790262) (w 0x14c09a8a9b0201 0x1b1415d82de80a7 0x155a076c0590c66 0x3b209aca9906ea)) (q (w 0x2104101415f915e 0x16fc46c866682c3 0x3fc238812102cb 0x2a441680c502c2) (w 0xe041d081f312e2 0x15dc2e0878d02ae 0x17446285dd0bb6 0x4ec036869f0372)))) (q (q (q (w 0x27b424a406d8e52 0x7407e8083018b 0x207c2f1401d802e 0x8ec27380b10c52) (w 0x23142e081b909ce 0x7634f801c8243 0x3ec07e8083018d 0x1ca400e40c78276)) (q (w 0x135c06280fc803b 0x8ec35f40c588e2 0x10c15282dc82af 0x4840ab824503fa) (w 0x15042e080c50a8a 0x4ec29488c50ab2 0x10e394869f0a4a 0x17c2df8a210ccd))) (q (q (w 0x48600c80d108e2 0x58630683470ac1 0x55c0df80e70b25 0x4ec46285c10a8a) (w 0x15140ab820302c2 0x23142c085c10242 0x1b409d81b900ba 0x6434f85cb003a)) (q (w 0xdfc09040438086 0x39e0b0866680db 0xce2021c7290085 0x12f409281230692) (w 0x135c07e80830a4a 0x48e02181218a4e 0x55e091869f00d9 0xdc13e88a300c5))))))))) (q (q (q (q (q (q (q (w 0x39c0df80230106 0x10c34f8019006a 0x4ec0dc81570246 0x10e1e385928047) (w 0x18e28480c5018d 0x31613d88a10c2d 0x8a031c72900c5 0x235c19f40c7810e)) (q (w 0x1bfc073c73d0c7e 0x31c091c5290ab2 0x3440dc82190766 0x1a7c02e8581006e) (w 0x4ec0118063002e 0xbc03b8042818f 0x188c41788a0805f 0x156406280e70856))) (q (q (w 0x31c415806d0a52 0xdc01185cb0d3e 0x4ec03180d1002e 0x1af421586b08087) (w 0x5c34f80430d6a 0x484021c06301a2 0xecc37f84fe80c7 0xdc068813b0372)) (q (w 0x6fc017800880ef 0x7c3d4827d029e 0x1b403f878f03fa 0x18c01b801900ee) (w 0x172c00e8043006a 0x1ca409d869f0046 0x760aa81168013 0x7e030808f0095)))) (q (q (q (w 0xc9438586690ad5 0xb141de83bf0d3a 0x1da2011c05d0b02 0x4e2017c00d0066) (w 0xc62019c00902b2 0x9f433b82df04e2 0x37c02082a50156 0x14a42ac852513ca)) (q (w 0xce019811f0012 0x56401984d70f51 0x5943e140338012 0x1a7c01f80190142) (w 0x37c09d85dd0f1a 0x1343408920807f 0xcc00c801d007e 0x16cc3e140338012))) (q (q (w 0x1ca4019403f80be 0xcc0ad80088067 0x9d409282ce8087 0x10c18d80410952) (w 0x5640298149003e 0x7e26b80330012 0x2a405f810f1365 0x222c04182fe8087)) (q (w 0x130412c827d0f52 0x9e402e85770086 0x12a4028801d04b6 0x7c01b80190d3e) (w 0xcc03c85cb021a 0x2643480090276 0x14bc0b4818301d5 0x105423e401d8fea))))) (q (q (q (q (w 0xce0ca839a803f 0x4f4245820d0969 0x129c297801d093e 0x1b6c19485db0b6e) (w 0x17743c68ab10282 0x10e23d87f4803b 0x14613b815301dd 0x14e13582b505b9)) (q (w 0x3606e800d0ed1 0xfd41fb85bd0e8d 0x574095884880bf 0x32031c0ef095a) (w 0xa4044400d80c2 0xf0a036c0fd01f6 0xaec1ce4077854a 0x87c097819a80f3))) (q (q (w 0x3f203fc0bb000a 0x1084304407580ea 0x1cc131862b0c4a 0x1c43f980b480e7) (w 0x1fc00440718142 0x78c4794083800e 0x2760048011013a 0x1fea055c1e30ab9)) (q (w 0x13c00240998132 0x1c03a806c800b 0x16002807e800f 0x46409382cf0075) (w 0x1ca036c899024a 0x21e4294815f0ab2 0x19dc02b860680ff 0xe9c2a280578a32)))) (q (q (q (w 0x7d41f7800900da 0x3b43fa85fa80db 0x156402b854303c6 0x1b450b40c58a52) (w 0xa9423283c280db 0x28141e7803b023a 0x1eac061880f009e 0x58c1388356818f)) (q (w 0x31c1d3852900ae 0x1eac0668065140a 0x102063c16b0186 0x46408b80f50816) (w 0xb3206fc06d0f52 0x3bc217816d08b6 0x240288277080a 0x3603b800c80a3))) (q (q (w 0x1cac2fa85ad0c31 0x7f4055889480ef 0x13c01d804b054a 0x1dc1a580a90202) (w 0x16dc0068465079e 0x14402e85db0aee 0x3644c800901ae 0x5fc08080270081)) (q (w 0x4dc0e5879100ca 0x14c4152825b01de 0x21e429483c31116 0xee12d8056804f) (w 0x9c18d846500c6 0x5fc04b40278012 0xae40d7814b0092 0x89c152823d0b5e)))))) (q (q (q (q (q (w 0x100c05180cc8083 0x2c042d78041035e 0x1dc02f82a50266 0x21e402383c31116) (w 0x14c402e85771132 0x31c46285ab0a52 0x178c13886048083 0xa4402b85af03c6)) (q (w 0x5f2023c8c50b82 0x40402380a91482 0x12603b809907a2 0x11e02b80470b9d) (w 0x1241a580a9019a 0x15dc020807708ca 0x2264006802700ba 0x2403680c701be))) (q (q (w 0x256c0a1809c801b 0x9e041800d801a 0x9c05f84bb000d 0x3f2003c009001a) (w 0x1600489e5000a 0x1a006c375100d 0x161439d4005800a 0x302003c6b50c36)) (q (w 0xa400480279132 0x104a020c0fb01fa 0x2c0409b8447003e 0x21e412f80150252) (w 0xc2423280650646 0xfc4054834b0732 0x10407d805b0132 0x14c402e857701fa)))) (q (q (q (w 0x2446285ab0a52 0xecc00ac00502f2 0x544f2803503e6 0x5e402d80990bb6) (w 0x1407d80fd0152 0x3f401480c0800b 0x24002814301f6 0x641dd80ac800b)) (q (w 0x7e0a68254802b 0xa60bc83bd09fd 0xe9c0dc81230741 0x34402e85810052) (w 0x16fa020c037002e 0x10458a8049827e 0x1060028019010e 0x48c160816b0371))) (q (q (w 0x15c2a181e302be 0x3442948559010e 0x10413e8009002e 0x1752027c005006e) (w 0x45c306801101ea 0x144030808f0102 0x10400480050032 0xdd405a4051809e)) (q (w 0x17e00c86670022 0x1400c89b9003d 0xdc02f80bf0076 0x12200fc009000a) (w 0x126002803b8032 0x17e39280f70e45 0x1bfc39a80f70e65 0x212409b841500be))))) (q (q (q (q (w 0x15c12d80ef165a 0xdc00b80d1028a 0x14400f804908ca 0xdc020827d009e) (w 0x1a00fc009000a 0xfa003c1b90dfe 0x1742c08007162a 0x5c00c80d107de)) (q (w 0x4fa01fc01f000a 0x20bc50c83b50efa 0x1742c080290cee 0x5c01b80d10a8a) (w 0x1400c803f005a 0x28842fb4029803e 0x160428c85ff0be6 0x5c068854500ba))) (q (q (w 0xa413e801f0012 0x1462016c005006e 0x1ea408b801101ea 0xdc13e80190012) (w 0xbc12c4011800a 0x8c2fb402f80c2 0x176c2db848901a2 0x1cea01fc005002e)) (q (w 0xdbc01184f70942 0x72c0d2822906e6 0x219c1f080670ada 0xb7c12d825103fa) (w 0x122401f81e30a32 0x14c42db82c900ee 0xf5c29485db0ab2 0x51c0a8802f08ca)))) (q (q (q (w 0x66c0088013017e 0x64068802d00c2 0x9f400f8009002e 0x4e00280370052) (w 0x4c01b827d008d 0x14004801f0052 0x57a00fc3b30027 0xf7416882bb102a)) (q (w 0x14a42ac80570c5e 0x33c05382508047 0x222c00685568053 0x4a006c87905d2) (w 0x1bfc2c8402d8506 0x28cc011802f82f2 0x5c01b80d10076 0xfe519803a8047))) (q (q (w 0xa412d802f00ad 0xfc04480210056 0x7c01180b90676 0x3440048013005a) (w 0x1400b80370032 0x3441f780068027 0x1e0438005002e 0x4200fc05511cd)) (q (w 0x14003801f120e 0x9f403f40078026 0x4601b80170a02 0x16fc3ea80790169) (w 0x240088907015a 0x1c280827d0032 0x1401b80170026 0xecc003c01308ce))))))) (q (q (q (q (q (q (w 0xa0c47687d48023 0x4405080ad0032 0x1400980070f4a 0x185c13186b0800b) (w 0x16419f8632800f 0x139406d40118d8a 0x140268a0d00d2 0x7e01b85268027)) (q (w 0x3e2010c0050a59 0x13400b81311536 0x139c0c74023800a 0x1d450b40299182) (w 0xeac293800c8057 0xb600480170056 0xb4000c8c10001 0x5c0048527000a))) (q (q (w 0x15a016c3ab0a8a 0x172c1e780250056 0x1514016846507a2 0x1400b85270756) (w 0xc6c03940258012 0x21c46285510057 0x10dc046402d8012 0xbe152827b105e)) (q (w 0x98c00d887b0c55 0x4540f2802f05b6 0x23142e6831b09fe 0x94043805d0b02) (w 0x1b1200dc009005a 0x18cc35f808700f2 0x6c01a86bd00b2 0x117c022401b8012)))) (q (q (q (w 0x189c1ad84cb0902 0x38c50681d3059a 0x19c2a1402d800a 0x9f40628057000e) (w 0xc6c2328021005a 0x1e01280090036 0x600480050001 0x139c3b5838908b9)) (q (w 0x6e400480051182 0x6c46086be8037 0x151401280090002 0x6ec04a401b800e) (w 0xa9423084df01aa 0x7943c282db093a 0x46c05e82530666 0x24094812d1146))) (q (q (w 0x1c00d805b0a8a 0xa940578b368043 0x23142a8805b0a46 0x7c08a402d8012) (w 0x6c010802d007f 0x6e0038545004a 0x156c12180b11195 0x240d080dd03fa)) (q (w 0x243a010c5290a82 0xcf4029800306c6 0x1b0c31986b50d76 0x195435b86b10d7a) (w 0x160415280af0042 0x17444586770aa2 0x241f781b9118a 0x6c2328545004a))))) (q (q (q (q (w 0xbc0734021800e 0x16041528011015e 0x231402e86770aa2 0x1c2a280250042) (w 0x1e1424e86268023 0x1514012812d017a 0x1423285cb000e 0x6e008805b0036)) (q (w 0x6c00f805b166d 0x1e01280070022 0x3f2008c57f0125 0x120a00dc1ad098a) (w 0x1ac12a892b02de 0x1c02681110186 0x1044008401f800a 0x1f42f081028023))) (q (q (w 0x7c2e58091021a 0x14003804d08ca 0x244266821c8043 0x30c03582551256) (w 0x96002804d0222 0xa941e780110219 0x18400f8405020a 0x460048005000e)) (q (w 0xb3c3e281371435 0x6b415283d110f2 0x4c4081889902fe 0x1402680170046) (w 0x22641e1401f8012 0x13407080bb054a 0x1aa011c009000a 0x8c00c88db1256)))) (q (q (q (w 0x44012801f021a 0x2ca008c007000a 0x38c086801707a2 0x1340098021141a) (w 0x382009c005000e 0x1400480cb0036 0x5458a827c8037 0x4c008801b006e)) (q (w 0xa40dc4007800e 0x4e23580068023 0x5c26784bb0135 0x16e401881130012) (w 0xaa00ac0050b96 0x54462855108ce 0x6e0098009000e 0x6c35f81e502bd))) (q (q (w 0x119c004835f01d2 0x1c0098015000a 0x240008010802b 0x3a400980150a8a) (w 0x119c002800706be 0x15407f4001800e 0x4b413e807b12b6 0x1402008c0070002)) (q (w 0x418d827d0756 0x149a009c011000e 0x1c1af80e9002e 0x9f200ac001000a) (w 0x1c00080af0a02 0xfa008c0150022 0x44152852308ce 0x4c2a288c50aa2)))))) (q (q (q (q (q (w 0x1c1af80e90002 0x9a000c0050012 0x40048a330076 0x462ab8056800f) (w 0x2009c2830001 0x1c444c40158766 0x140048a33010a 0x2400680130002)) (q (w 0x57a006c465002a 0x19c279882f0972 0x443178a9903c6 0x156400a800700ae) (w 0xd240e981b90a52 0x14004800d073e 0xb3a006c0130002 0x49c0258039006e))) (q (q (w 0x50c3d48119024a 0x4c00680118f4a 0xaec53c400d8002 0x99416d869304f6) (w 0x201a00bcb01075e 0x2bc15282db026a 0x1c43c8015002e 0x24009800d006a)) (q (w 0xecc1c485c2800f 0x1c1cf84650b96 0x16c00080050026 0xa0c0084007801a) (w 0xcea003c001000e 0xd5400c892101e6 0x1c02680b901f2 0xbd4000c001000a)))) (q (q (q (w 0x1e0058000800b 0x2004c2f30001 0x3c000400b85de 0x3e1788000801b) (w 0x2008c65f0001 0x1c05240138dde 0x1fcc0cf4015801a 0x42c181790dce)) (q (w 0x185200bc007001a 0x160c48a803d0766 0x1564003800d0002 0x3c429140198a52) (w 0xcc41d985b11442 0x39437580d90c72 0x3c00480150002 0x42c06983ec802b))) (q (q (w 0x62c28784ed0b12 0xd8416584f70192 0x154c22388850a4e 0x6400a87090076) (w 0xdd41b8836d0622 0x16042ac859906d2 0x17429483530ade 0x100c2c1823d002e)) (q (w 0x1bac37186f9067a 0x1c009801101ca 0x3400780090002 0x1b9c05b8068802b) (w 0x1be400a88a90d5e 0x407286eb0dc6 0x340048005000e 0x3443db4015801e))))) (q (q (q (q (w 0x1be419e80fd00ba 0x5403280e50dd6 0x3c00480010dc6 0x2a4019401590d2) (w 0xc3c021806501fe 0x160c371801712c2 0x14a42a0805d0aee 0x5437a85db0b1e)) (q (w 0x5e0008007001a 0x1abc37385df00d1 0x1bd437180171152 0x3407286eb002a) (w 0x40048005000e 0x27c1114005801e 0x1409d86e706ea 0x1b8c2c180150dea))) (q (q (w 0x160068001000e 0xe00184650de9 0x107400e826f0879 0x11cc51d83e9062e) (w 0x176c2c785290a82 0xc4c0cf83530b32 0x394375833d06d2 0x504371805d0ade)) (q (w 0x119437a852f0306 0x4400286f91152 0x1c00680010026 0x3940e9800f0012) (w 0x1b9a008c00f0012 0x1bac19e80110006 0x1437186f901ca 0xe00780090002)))) (q (q (q (w 0xc03288b501f9 0x1bac19e805d0b02 0x437c86e301ca 0x14394800f0012) (w 0x1fd2002c35f0007 0x1a5c11181e71552 0x22a423586f50a3e 0x3c00580030dce)) (q (w 0x3400280070002 0x4e23580028023 0x1a8412d806f04ad 0x1bd43fa86af01d2) (w 0x15dc0e581370026 0x14a4298855900ba 0x88c0f380e50022 0xc007851f0d2e))) (q (q (w 0x1c0028001001a 0x2c0018aa90012 0x22740664009801e 0x88c08381090c72) (w 0x400680090d2e 0x2e00780070006 0x79c3fa80130de9 0x1abc28f86970446)) (q (w 0x1c00280010016 0x240458003001e 0xc00086970446 0xa000c00f000e) (w 0x10d3e 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h61 h73 h79 h80 h95 h96 h111 h112 h117 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1239,(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨Z342,(R Z1446 u96 96),(R (R Z2911 u104 104) u128 128),Z4011⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1735 98),Z3335,Z4098⟩,⟨Z1025,Z2076,Z3739,Z1025⟩⟩,⟨⟨(R u65 Z115 65),(R Z1286 u73 73),Z2665,Z3934⟩,⟨(R u1 Z426 1),(R Z1498 u125 125),Z2968,(R Z4029 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1795,Z3505,Z4117⟩,⟨Z1076,(R u108 Z2205 108),Z3809,Z1076⟩⟩,⟨⟨(R u1 Z207 1),Z1355,(R (R Z2724 u55 55) u61 61),Z3953⟩,⟨(R u79 Z556 79),Z1533,Z3086,Z4047⟩,⟨Z935,Z1868,Z3579,Z4142⟩,⟨Z1130,(R Z2302 u61 61),Z3858,Z1130⟩⟩,⟨⟨(R Z295 u66 66),(R u32 Z1399 32),(R Z2802 u117 117),Z3991⟩,⟨(R u79 Z648 79),(R u32 (R Z1631 u31 31) 32),(R u63 Z3235 63),Z4079⟩,⟨(R u18 Z971 18),(R u40 Z1959 40),Z3635,(R Z4158 u117 117)⟩,⟨Z1189,(R u63 Z2394 63),Z3886,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1247,(R (R Z2615 u55 55) u59 59),Z3918⟩,⟨Z349,Z1464,(R (R Z2933 u59 59) u61 61),Z4015⟩,⟨(R u32 Z794 32),Z1746,Z3384,Z4102⟩,⟨Z1038,(R (R Z2112 u73 73) u106 106),Z3773,Z1038⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1303 18),Z2678,Z3938⟩,⟨Z512,(R u32 Z1502 32),Z2977,Z4033⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z3536,Z4121⟩,⟨(R u18 Z1089 18),(R u112 (R u108 Z2256 108) 112),Z3823,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1367 u31 31) u59 59),Z2756,Z3957⟩,⟨Z565,Z1545,(R (R Z3096 u44 44) u59 59),Z4052⟩,⟨Z940,Z1893,Z3595,Z4146⟩,⟨(R (R Z1153 u31 31) u55 55),Z2320,Z3866,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z316,(R u32 Z1406 32),(R u127 (R u119 Z2841 119) 127),Z3995⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1666 1) 34),(R u63 (R u32 Z3268 32) 63),Z4083⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),Z3682,Z4162⟩,⟨(R u32 Z1196 32),Z2499,Z3900,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z1259,(R u119 Z2633 119),Z3923⟩,⟨(R (R Z403 u80 80) u104 104),(R (R Z1473 u31 31) u61 61),Z2948,Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,Z3488,Z4108⟩,⟨Z1046,Z2170,Z3789,Z1046⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),Z2696,Z3943⟩,⟨Z522,Z1509,Z2992,Z4038⟩,⟨(R u82 Z912 82),(R u108 (R u98 Z1839 98) 108),Z3543,Z4126⟩,⟨(R u82 Z1109 82),(R u112 (R u108 Z2267 108) 112),Z3829,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1388 u95 95),Z2763,Z3981⟩,⟨Z618,(R u32 Z1617 32),(R (R Z3119 u123 123) u128 128),Z4057⟩,⟨Z951,(R u40 (R u34 Z1906 34) 40),Z3614,Z4150⟩,⟨Z1167,(R u112 (R u110 Z2359 110) 112),Z3875,Z1167⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1413 32),(R u119 (R Z2855 u117 117) 119),Z4003⟩,⟨Z674,(R u98 (R u65 Z1692 65) 98),Z3317,Z4090⟩,⟨(R u82 Z999 82),(R u40 Z2017 40),Z3718,Z4166⟩,⟨(R u32 Z1202 32),(R Z2539 u117 117),Z3905,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1268,Z2654,Z3929⟩,⟨(R u1 Z420 1),(R Z1494 u95 95),(R (R Z2961 u123 123) u125 125),Z4024⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,Z3495,Z4112⟩,⟨Z1063,(R (R Z2195 u44 44) u59 59),Z3803,Z1063⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1329 82),Z2710,Z3948⟩,⟨(R u79 Z544 79),(R u32 Z1515 32),(R Z3015 u106 106),Z4043⟩,⟨Z922,Z1854,Z3564,Z4130⟩,⟨(R u82 Z1120 82),Z2294,Z3840,(R u82 Z1120 82)⟩⟩,⟨⟨Z275,(R (R Z1393 u95 95) u123 123),Z2779,Z3985⟩,⟨Z637,(R u32 Z1626 32),(R (R Z3200 u46 46) u61 61),Z4061⟩,⟨Z963,(R u98 Z1938 98),Z3619,Z4154⟩,⟨(R Z1176 u95 95),(R u112 (R u110 Z2370 110) 112),Z3882,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),Z1430,(R u40 Z2875 40),(R Z4007 u117 117)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1715 34),Z3325,(R Z4094 u117 117)⟩,⟨(R u82 Z1011 82),Z2064,Z3724,(R u82 Z1011 82)⟩,⟨Z1227,(R u34 (R u18 Z2561 18) 34),Z3910,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1241,Z2594,Z3915⟩,⟨(R u79 Z343 79),Z1447,Z2912,Z4012⟩,⟨Z788,(R u98 Z1737 98),Z3337,Z4099⟩,⟨Z1027,Z2077,Z3756,Z1027⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1290 18),Z2670,(R Z3935 u117 117)⟩,⟨Z469,(R (R Z1499 u95 95) u125 125),Z2969,Z4030⟩,⟨(R u82 Z901 82),Z1796,Z3517,Z4118⟩,⟨(R u18 Z1077 18),(R (R Z2222 u111 111) u123 123),Z3810,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨(R u79 Z557 79),Z1534,(R (R Z3092 u44 44) u59 59),Z4048⟩,⟨Z936,Z1872,Z3589,(R Z4143 u117 117)⟩,⟨Z1132,(R u110 Z2307 110),Z3859,Z1132⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1400 32),(R Z2804 u117 117),Z3992⟩,⟨Z652,(R u32 Z1632 32),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4080⟩,⟨(R u18 Z972 18),(R u40 Z1962 40),Z3639,(R Z4159 u117 117)⟩,⟨(R u32 Z1190 32),(R u63 Z2396 63),Z3895,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1248,(R (R Z2616 u55 55) u59 59),Z3920⟩,⟨(R u40 Z362 40),(R (R Z1469 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z4016⟩,⟨(R (R Z799 u15 15) u48 48),Z1751,Z3388,Z4103⟩,⟨Z1039,(R (R Z2114 u73 73) u106 106),Z3774,Z1039⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1306 18),Z2682,Z3939⟩,⟨Z515,(R u32 Z1503 32),Z2978,Z4034⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1811 34) 40),Z3538,Z4122⟩,⟨(R u18 Z1094 18),(R u108 Z2257 108),Z3826,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1369,Z2757,Z3958⟩,⟨Z571,Z1546,(R u108 Z3111 108),Z4053⟩,⟨Z941,(R Z1901 u117 117),Z3596,Z4147⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3868,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z319,(R u32 Z1407 32),(R u127 (R u119 Z2849 119) 127),Z3996⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R u63 Z3269 63),Z4084⟩,⟨(R u18 Z985 18),(R (R Z2006 u104 104) u111 111),Z3683,Z4163⟩,⟨(R u32 Z1197 32),Z2511,Z3901,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨Z88,Z1260,(R Z2644 u123 123),Z3924⟩,⟨(R (R Z404 u80 80) u104 104),Z1478,Z2958,Z4021⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,Z3489,(R Z4109 u117 117)⟩,⟨Z1048,Z2185,Z3794,Z1048⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1322 82),Z2697,Z3944⟩,⟨Z528,Z1510,Z2995,Z4039⟩,⟨(R u82 Z914 82),(R u108 (R u98 Z1840 98) 108),Z3553,Z4127⟩,⟨(R u82 Z1113 82),(R u112 (R u108 Z2268 108) 112),Z3830,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),Z2767,Z3982⟩,⟨Z625,(R u32 Z1618 32),Z3177,Z4058⟩,⟨Z952,(R u34 Z1911 34),Z3615,Z4151⟩,⟨(R u119 Z1168 119),(R u110 Z2363 110),Z3879,(R u119 Z1168 119)⟩⟩,⟨⟨Z330,Z1423,Z2859,Z4004⟩,⟨(R Z718 u80 80),(R u98 (R u65 Z1694 65) 98),Z3318,Z4091⟩,⟨(R u82 Z1000 82),(R u40 Z2018 40),Z3719,Z4167⟩,⟨Z1211,(R u34 (R u18 Z2551 18) 34),Z3906,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1274,Z2655,Z3930⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4026⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,Z3496,Z4113⟩,⟨(R Z1072 u117 117),(R Z2196 u59 59),Z3805,(R Z1072 u117 117)⟩⟩,⟨⟨Z194,(R u82 Z1332 82),Z2719,Z3949⟩,⟨(R u79 Z545 79),(R u32 Z1516 32),(R Z3016 u106 106),Z4044⟩,⟨Z924,Z1860,Z3572,Z4131⟩,⟨(R u82 Z1121 82),(R (R Z2297 u46 46) u61 61),Z3847,(R u82 Z1121 82)⟩⟩,⟨⟨Z277,Z1394,Z2793,Z3986⟩,⟨Z638,(R u32 (R Z1628 u31 31) 32),(R (R Z3201 u46 46) u61 61),Z4062⟩,⟨Z964,(R u110 (R u98 Z1948 98) 110),Z3620,Z4155⟩,⟨Z1182,(R u112 (R u110 Z2371 110) 112),Z3883,Z1182⟩⟩,⟨⟨(R u79 Z335 79),(R Z1441 u96 96),(R u40 Z2878 40),(R Z4008 u117 117)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z3327,Z4095⟩,⟨(R u82 Z1012 82),Z2065,Z3733,(R u82 Z1012 82)⟩,⟨(R Z1229 u96 96),(R u98 (R u82 Z2577 82) 98),Z3911,(R Z1229 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1242,Z2604,Z3916⟩,⟨(R u79 Z344 79),Z1452,Z2922,Z4013⟩,⟨(R u32 Z789 32),(R u98 Z1740 98),Z3339,Z4100⟩,⟨Z1032,Z2083,Z3763,Z1032⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1297 18),Z2671,Z3936⟩,⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1500,Z2971,Z4031⟩,⟨(R u82 Z902 82),Z1799,Z3521,(R Z4119 u117 117)⟩,⟨(R u18 Z1081 18),(R u112 (R u108 Z2254 108) 112),Z3813,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),Z2753,Z3955⟩,⟨Z558,Z1535,(R Z3093 u59 59),Z4049⟩,⟨Z937,Z1874,Z3591,(R Z4144 u117 117)⟩,⟨Z1141,(R u110 Z2309 110),Z3860,Z1141⟩⟩,⟨⟨Z300,(R u32 Z1401 32),(R u127 (R u119 Z2837 119) 127),Z3993⟩,⟨(R u79 Z658 79),Z1659,(R u63 Z3265 63),Z4081⟩,⟨(R u18 Z974 18),Z1971,Z3641,(R Z4160 u117 117)⟩,⟨(R u32 Z1191 32),(R u63 Z2399 63),Z3896,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1251,(R (R Z2619 u55 55) u59 59),Z3921⟩,⟨(R Z400 u80 80),(R (R Z1470 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z4017⟩,⟨Z830,Z1754,Z3473,Z4104⟩,⟨Z1043,(R (R Z2115 u73 73) u106 106),Z3784,Z1043⟩⟩,⟨⟨(R u65 Z127 65),Z1311,Z2690,Z3941⟩,⟨Z516,(R u32 Z1504 32),Z2981,Z4036⟩,⟨(R u82 Z909 82),(R u108 (R u98 Z1827 98) 108),Z3539,Z4123⟩,⟨(R u82 Z1107 82),(R u108 Z2259 108),Z3827,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z2761,Z3959⟩,⟨(R u108 Z600 108),(R Z1547 u96 96),(R u108 Z3113 108),Z4054⟩,⟨Z948,(R Z1903 u117 117),Z3602,Z4148⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 (R u110 Z2357 110) 112),Z3873,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z321 u15 15),(R u32 Z1411 32),(R u127 (R u119 Z2850 119) 127),Z3997⟩,⟨(R Z669 u73 73),(R u34 (R u1 Z1669 1) 34),(R u63 (R u32 Z3271 32) 63),Z4087⟩,⟨(R u82 Z997 82),(R u40 Z2014 40),Z3684,Z4164⟩,⟨(R u32 Z1199 32),Z2512,Z3902,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1262,Z2647,Z3927⟩,⟨(R (R Z405 u80 80) u104 104),Z1479,(R (R Z2959 u123 123) u125 125),Z4022⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,Z3491,Z4110⟩,⟨Z1051,(R (R Z2191 u44 44) u59 59),Z3800,Z1051⟩⟩,⟨⟨Z172,(R u82 Z1323 82),Z2699,Z3945⟩,⟨Z532,(R u32 Z1512 32),Z2998,Z4040⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z3559,(R Z4128 u117 117)⟩,⟨(R u82 Z1114 82),(R u108 (R Z2273 u106 106) 108),Z3835,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),Z2768,Z3983⟩,⟨Z627,(R u32 Z1620 32),(R (R Z3198 u46 46) u61 61),Z4059⟩,⟨Z960,(R u40 (R u34 Z1917 34) 40),Z3616,Z4152⟩,⟨(R u119 Z1171 119),(R u110 Z2365 110),Z3880,(R u119 Z1171 119)⟩⟩,⟨⟨(R u79 Z331 79),Z1424,(R u40 Z2871 40),Z4005⟩,⟨(R u79 Z761 79),(R u98 (R u65 Z1695 65) 98),Z3319,Z4092⟩,⟨(R u82 Z1007 82),(R u40 Z2021 40),Z3721,(R u82 Z1007 82)⟩,⟨Z1214,(R u34 (R u18 Z2557 18) 34),Z3907,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1282 u73 73),Z2656,Z3932⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),Z2965,Z4027⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,Z3498,Z4114⟩,⟨(R Z1074 u117 117),(R u108 Z2198 108),Z3806,(R Z1074 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1341,(R (R Z2721 u55 55) u61 61),Z3950⟩,⟨Z546,Z1525,(R Z3017 u106 106),(R Z4045 u117 117)⟩,⟨Z926,Z1866,Z3575,Z4132⟩,⟨Z1126,(R (R Z2299 u46 46) u61 61),Z3849,Z1126⟩⟩,⟨⟨Z281,(R u32 Z1395 32),Z2794,Z3989⟩,⟨(R u79 Z646 79),(R u32 (R Z1629 u31 31) 32),(R u110 Z3222 110),Z4063⟩,⟨Z966,(R u110 (R u98 Z1949 98) 110),Z3632,Z4156⟩,⟨(R u32 Z1184 32),(R u110 Z2375 110),Z3884,(R u32 Z1184 32)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1443 u96 96),(R Z2881 u55 55),Z4009⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1730 98),Z3328,Z4096⟩,⟨Z1021,Z2070,Z3735,Z1021⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),Z3912,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1245,Z2610,Z3917⟩,⟨(R u79 Z346 79),Z1455,Z2932,Z4014⟩,⟨(R u32 Z791 32),(R (R u98 (R Z1745 u66 66) 98) u106 106),Z3341,Z4101⟩,⟨Z1037,Z2102,Z3765,Z1037⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1299 18),Z2673,Z3937⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u32 Z1501 32),Z2972,Z4032⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1800 34) 40),Z3524,Z4120⟩,⟨(R u18 Z1087 18),(R u112 (R u108 Z2255 108) 112),Z3817,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1366 u31 31) u59 59),Z2755,(R Z3956 u117 117)⟩,⟨(R Z562 u73 73),Z1536,(R (R Z3094 u44 44) u59 59),Z4051⟩,⟨Z938,Z1880,Z3593,Z4145⟩,⟨(R (R Z1151 u31 31) u55 55),(R u110 Z2311 110),Z3861,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z310,Z1404,(R u127 (R u119 Z2840 119) 127),Z3994⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z3266 63),Z4082⟩,⟨(R u18 Z981 18),Z1973,Z3670,(R Z4161 u117 117)⟩,⟨Z1192,Z2488,Z3899,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1254,(R (R Z2620 u55 55) u59 59),Z3922⟩,⟨(R (R Z401 u80 80) u104 104),(R (R Z1471 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),Z4018⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,Z3475,Z4107⟩,⟨Z1044,(R u34 Z2125 34),Z3787,Z1044⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1316 82),Z2691,Z3942⟩,⟨Z521,Z1507,Z2991,Z4037⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z3540,Z4125⟩,⟨(R u82 Z1108 82),(R u112 (R u108 Z2266 108) 112),Z3828,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2762,Z3960⟩,⟨(R Z612 u80 80),(R Z1552 u96 96),(R u108 Z3117 108),Z4055⟩,⟨Z949,Z1905,Z3613,Z4149⟩,⟨(R u119 Z1162 119),(R u112 (R u110 Z2358 110) 112),Z3874,(R u119 Z1162 119)⟩⟩,⟨⟨(R Z322 u15 15),(R u32 Z1412 32),(R u127 (R u119 Z2852 119) 127),Z3998⟩,⟨Z671,(R u98 (R u65 Z1689 65) 98),(R u63 (R u32 Z3273 32) 63),Z4089⟩,⟨(R u82 Z998 82),(R u40 Z2015 40),Z3686,Z4165⟩,⟨(R u32 Z1200 32),(R Z2537 u117 117),Z3904,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1265,Z2652,Z3928⟩,⟨(R u1 Z417 1),Z1490,(R (R Z2960 u123 123) u125 125),Z4023⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,Z3493,Z4111⟩,⟨Z1057,(R (R Z2193 u44 44) u59 59),Z3801,Z1057⟩⟩,⟨⟨Z184,(R u82 Z1325 82),Z2707,Z3947⟩,⟨(R u79 Z543 79),(R u32 Z1513 32),Z3004,Z4042⟩,⟨Z917,Z1852,Z3560,Z4129⟩,⟨(R u82 Z1115 82),Z2291,Z3837,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),Z2778,Z3984⟩,⟨Z628,(R u32 Z1623 32),(R Z3199 u61 61),(R Z4060 u117 117)⟩,⟨Z961,(R u110 (R u98 Z1936 98) 110),Z3617,(R Z4153 u117 117)⟩,⟨(R u119 Z1174 119),(R u112 (R u110 Z2369 110) 112),Z3881,(R u119 Z1174 119)⟩⟩,⟨⟨Z332,Z1429,Z2872,Z4006⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 Z1714 34),Z3324,(R Z4093 u117 117)⟩,⟨(R u82 Z1008 82),(R u40 Z2030 40),Z3722,(R u82 Z1008 82)⟩,⟨Z1224,(R u34 (R u18 Z2560 18) 34),Z3908,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1285 u73 73),Z2664,Z3933⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),Z2966,Z4028⟩,⟨(R u18 Z891 18),Z1794,Z3500,Z4116⟩,⟨(R Z1075 u117 117),(R u108 Z2200 108),Z3808,(R Z1075 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),Z1343,(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R u79 Z555 79),Z1532,Z3071,Z4046⟩,⟨Z934,Z1867,Z3577,Z4141⟩,⟨Z1129,(R (R Z2300 u46 46) u61 61),Z3854,Z1129⟩⟩,⟨⟨Z287,Z1397,Z2795,Z3990⟩,⟨(R u79 Z647 79),(R u32 (R Z1630 u31 31) 32),(R (R Z3225 u125 125) u128 128),Z4064⟩,⟨Z967,Z1958,Z3633,Z4157⟩,⟨(R u32 Z1187 32),(R u110 (R Z2380 u106 106) 110),Z3885,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1445 u96 96),(R u119 Z2889 119),Z4010⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1731 98),Z3333,Z4097⟩,⟨Z1023,Z2074,Z3738,Z1023⟩,⟨Z1236,(R u98 (R u82 Z2586 82) 98),(R Z3913 u117 117),Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
