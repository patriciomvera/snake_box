import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2497047 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128655343566906) (lf 90119) (lf 90119)) (lf 58827831894059) (lf 12322848423588720623630) (lf 66528306077785)) (node (lf 13892706443) (lf 106114751783081) (lf 48934106488855) (lf 3375385)) (node (lf 47832446984199) (lf 66524279136297) (lf 123709958095056) (lf 3195211)) (node (lf 6510092321) (lf 56630687948871) (lf 68727060930667) (lf 3375481))) (node (node (node (lf 13355786375) (lf 126457662455886) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430763) (lf 53331750412361) (lf 16846250171)) (node (lf 792721504878035080) (lf 3691421747) (lf 66526426882121) (lf 3309861)) (node (lf 84626873552489231146975240) (lf 1414163272302936090) (lf 128108608643239) (lf 3408215)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 2885804043) (lf 2031736) (lf 2885804043) (lf 2885804043)) (lf 1062946280693907596) (lf 15101206733) (lf 139104597410012)) (node (lf 10403094675) (lf 3825639475) (lf 12839492372788570325020) (lf 3277107)) (node (lf 102814874558603) (lf 33539064504349) (lf 13282196226605859799080) (lf 3514795)) (node (lf 100617059377319) (lf 58829174300683) (lf 13577380161131920359472) (lf 100066027552796))) (node (node (node (lf 11610988683) (lf 138555109113976) (lf 11610988683) (lf 11610988683)) (lf 96768768688294) (lf 5973385299) (lf 3187075)) (node (lf 117108525703317) (lf 1396146674501828646) (lf 778327) (lf 3440961)) (node (lf 990879889489084556) (lf 11806492703664571285536) (lf 58830516477995) (lf 3178861)) (node (lf 3825606697) (lf 7315628109) (lf 2007157) (lf 105565330604086)))) (node (node (node (node (lf 1204363) (lf 113262583201856) (lf 1204363) (lf 1204363)) (lf 10994736874783114616842) (lf 122609573945547) (lf 13872528070710125199448)) (node (lf 113811198697611) (lf 132504104607919) (lf 12617996332616565440534) (lf 3391773)) (node (lf 100615582834823) (lf 35737953443865) (lf 123709823778976) (lf 3359055)) (node (lf 10805813401) (lf 12027736546106405347334) (lf 68726792478765) (lf 3187075))) (node (node (node (lf 11208417415) (lf 138552290541646) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 12396644407632502292552) (lf 68726792364093)) (node (lf 936845490254889096) (lf 3959873587) (lf 66526963769417) (lf 3309863)) (node (lf 87971199107220) (lf 138001260109979) (lf 127558852591782) (lf 3178841)) (node (lf 12081004712) (lf 7047028807) (lf 1135039063399416012) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 131956428636256) (lf 9597722763) (lf 9597722763)) (lf 26941189316623) (lf 16174948553) (lf 2048222)) (node (lf 14161207443) (lf 7852204085) (lf 123709890863261) (lf 3424567)) (node (lf 102264984453258) (lf 35738221977629) (lf 136904835915977) (lf 3342691)) (node (lf 100617059360903) (lf 113813212455051) (lf 132506789224625) (lf 117658213859356))) (node (node (lf 13758734477) (lf 1450033) (lf 7852466261) (lf 3293443)) (node (lf 1237015) (lf 100617327796375) (lf 14967038159) (lf 3547567)) (node (lf 2214813711) (lf 12953452704) (lf 1630361895557480490) (lf 3375473)) (node (lf 11879653543) (lf 13758980237) (lf 8389566549) (lf 123157516910646)))) (node (node (node (node (lf 1543626759) (lf 126456722931776) (lf 1543626759) (lf 1543626759)) (lf 129204361732267) (lf 999913480378728646) (lf 16712106216)) (node (lf 14026924169) (lf 16174686381) (lf 118211594469526) (lf 3440927)) (node (lf 118209782145159) (lf 94300641436780481642561560) (lf 1884387) (lf 3244369)) (node (lf 15100813469) (lf 113812943986823) (lf 13429734148749316948012) (lf 3416479))) (node (node (node (lf 10268778631) (lf 128657222615126) (lf 10268778631) (lf 10268778631)) (lf 7315267629) (lf 14027448525) (lf 14020102025498287898684)) (node (lf 1812111379) (lf 102816619602099) (lf 1810525) (lf 3326251)) (node (lf 1269787) (lf 137451504287898) (lf 62129454243913) (lf 3293533)) (node (lf 56628540153895) (lf 14027399367) (lf 1135039063399170220) (lf 117657945423896))) (node (node (node (lf 10403045515) (lf 131956831289446) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 5704933395) (lf 8658067521)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 1135030266232471756) (lf 3277113)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 136905372803241) (lf 3457383)) (node (lf 819750800968704134) (lf 128656686538890) (lf 132506722107568) (lf 128653330300956))) (node (node (lf 5301723147) (lf 62126769446959) (lf 16443416787) (lf 3449251)) (node (lf 5838675991) (lf 100617260679318) (lf 53332555800609) (lf 3260741)) (node (lf 1288081172622131214) (lf 1679561) (lf 129207851638955) (lf 3359091)) (node (lf 15637815465) (lf 15906611405) (lf 139104933028021) (lf 136351656640566)))) (node (node (node (node (lf 4764917767) (lf 138551351017536) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 999913480378695822) (lf 2040040)) (node (lf 11879587977) (lf 16174817457) (lf 66526426882133) (lf 3178789)) (node (lf 963870386017198214) (lf 33539064422427) (lf 1612345848116297798) (lf 3277139)) (node (lf 123708011454617) (lf 127007486173319) (lf 132507057873101) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 1835104) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 132506252353743) (lf 1139548161054703836)) (node (lf 3422773267) (lf 100067639189650) (lf 53332555702301) (lf 3522863)) (node (lf 3959644179) (lf 35738222026805) (lf 66528037642313) (lf 3408225)) (node (lf 56628540137479) (lf 14027399305) (lf 62129454063665) (lf 128653061865496))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 14363033811) (lf 8657969249)) (node (lf 99516071190675) (lf 31339772796967) (lf 6510338135) (lf 3522875)) (node (lf 121506572181645) (lf 35738221944865) (lf 1117020816129196200) (lf 3309929)) (node (lf 1384489) (lf 7315497035) (lf 203417436569682) (lf 1425454))) (node (node (lf 43433863536647) (lf 11216124835161333661736) (lf 16443416725) (lf 3383707)) (node (lf 47832446984211) (lf 66524279136309) (lf 123710025212113) (lf 3211591)) (node (lf 4362346525) (lf 1630279) (lf 1062978719843958954) (lf 3277173)) (node (lf 32438747504683) (lf 1695823) (lf 138555110105268) (lf 117660227125306))))) (node (node (node (node (node (lf 141838208024582) (lf 131953878499386) (lf 141838208024582) (lf 141838208024582)) (lf 58827026554891) (lf 12322848423588720590862) (lf 66528306077753)) (node (lf 11745222791) (lf 11879702697) (lf 12617996333166656897094) (lf 3490073)) (node (lf 84023517546404981246148614) (lf 66524279136281) (lf 123709958095008) (lf 3244363)) (node (lf 53328528777241) (lf 56630151012359) (lf 62129722712141) (lf 3424633))) (node (node (node (lf 10134610055) (lf 128656685744206) (lf 10134610055) (lf 10134610055)) (lf 1053937981860438154) (lf 62128917192783) (lf 138555311341754)) (node (lf 936836692953890952) (lf 3959857203) (lf 66526426882073) (lf 3326245)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 128108608413863) (lf 3424599)) (node (lf 1417385) (lf 1646665) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 5033287691) (lf 2064508) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 16174948557) (lf 1056863)) (node (lf 12013707411) (lf 4094074931) (lf 139103322218709) (lf 3309875)) (node (lf 85772310036618) (lf 68723570860085) (lf 136905372803303) (lf 3539297)) (node (lf 127005338443943) (lf 1486230763086635018) (lf 132507057856721) (lf 102265050841116))) (node (node (lf 95118293049483) (lf 96768768688270) (lf 6241820755) (lf 3195139)) (node (lf 117110136316053) (lf 1396146674501828630) (lf 778319) (lf 3473729)) (node (lf 990878240020267148) (lf 11806492703664302850080) (lf 1630362445917470794) (lf 3244397)) (node (lf 3288670217) (lf 14027432139) (lf 8389599349) (lf 113261912113206)))) (node (node (node (node (lf 9799024774) (lf 117660629778496) (lf 9799024774) (lf 9799024774)) (lf 10994736881380184383498) (lf 114912858300559) (lf 13872528070710125199416)) (node (lf 113811198697607) (lf 16174686383) (lf 118211661586583) (lf 3490077)) (node (lf 118207768879239) (lf 66524816023593) (lf 1859683) (lf 3457359)) (node (lf 106113677893785) (lf 12027736550504451858438) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 12396716465226540220488) (lf 14020102025498824900700)) (node (lf 936845490254872712) (lf 3691405331) (lf 53332287234073) (lf 3162411)) (node (lf 84122707067016) (lf 138001260044443) (lf 127008761233574) (lf 3211609)) (node (lf 1368103) (lf 5973352521) (lf 1135039063399415980) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 136354475212896) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 16175079633) (lf 8658067577)) (node (lf 12013756563) (lf 4094074901) (lf 139103322218653) (lf 3506487)) (node (lf 1286173) (lf 68723839311925) (lf 136904835915945) (lf 3359079)) (node (lf 127005875364007) (lf 129206509461643) (lf 132506990739664) (lf 1277980))) (node (node (lf 918828892453707914) (lf 35737416622125) (lf 7852499029) (lf 3326211)) (node (lf 1677910035) (lf 100617260679318) (lf 123160269340878) (lf 3178821)) (node (lf 1812127759) (lf 12953452704) (lf 130307900334251) (lf 3457393)) (node (lf 11342766217) (lf 14832771277) (lf 8389566517) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 128655746220096) (lf 2617368583) (lf 2617368583)) (lf 102815948431499) (lf 8191291231262545068174) (lf 16712106216)) (node (lf 11879587983) (lf 12953460905) (lf 122060220711062) (lf 3473695)) (node (lf 819738705199775878) (lf 1531963) (lf 1917155) (lf 3260753)) (node (lf 123708011454621) (lf 127008023060679) (lf 13429788191944845393964) (lf 3441021))) (node (node (node (lf 11342651529) (lf 131955757547606) (lf 11342651529) (lf 11342651529)) (lf 7315365933) (lf 123709085573321) (lf 139105067245805)) (node (lf 1812127763) (lf 100617462112403) (lf 68725987057749) (lf 3359023)) (node (lf 1946378259) (lf 137451504222362) (lf 62129454243881) (lf 3342685)) (node (lf 30239724199943) (lf 15638012103) (lf 1974385) (lf 1245208))) (node (node (node (lf 11476787339) (lf 136354877866086) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 5839151123) (lf 8658034801)) (node (lf 1220629) (lf 16443154581) (lf 1008927826794610844) (lf 3359035)) (node (lf 121506840682651) (lf 1581121) (lf 132506789159081) (lf 3539303)) (node (lf 1035923583082487942) (lf 1679437) (lf 1085497268139327664) (lf 131951865233436))) (node (node (lf 43433863536651) (lf 62126769446957) (lf 14295916693) (lf 3482023)) (node (lf 47832447000599) (lf 12282282134) (lf 106390194929471084095537184) (lf 3293509)) (node (lf 1288081172219478030) (lf 1745097) (lf 138004481532075) (lf 3391859)) (node (lf 15637749897) (lf 14832738445) (lf 136905641074869) (lf 138550679928886)))) (node (node (node (node (lf 4765048839) (lf 117661569302606) (lf 4765048839) (lf 4765048839)) (lf 129204361715851) (lf 999912930287337614) (lf 16712106216)) (node (lf 14027071625) (lf 8855301943827497320616) (lf 53332287348809) (lf 3195173)) (node (lf 963870385950048390) (lf 32439015923739) (lf 1612345848116297766) (lf 3293523)) (node (lf 15101075617) (lf 127008023044231) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 1138699) (lf 1884262) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 15101206735) (lf 139105000128748)) (node (lf 5570256915) (lf 102266662445202) (lf 68725987057693) (lf 3211569)) (node (lf 3959644171) (lf 35738222026797) (lf 66528037642281) (lf 3440993)) (node (lf 10846928735012546469894) (lf 15638012041) (lf 13577380161132188991568) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 97318524477583) (lf 14228807826) (lf 8657969217)) (node (lf 117108257235091) (lf 31339772796951) (lf 6510338127) (lf 3350935)) (node (lf 720662262378037388) (lf 35737953509409) (lf 1117024664621220008) (lf 3342697)) (node (lf 3288670247) (lf 6241787981) (lf 203417436569650) (lf 131953073193006))) (node (node (lf 5301985295) (lf 106114751783085) (lf 1761367) (lf 3244303)) (node (lf 3691175943) (lf 35737953558569) (lf 123710025212065) (lf 3293511)) (node (lf 6509830173) (lf 47834058006599) (lf 1126029664986939562) (lf 3309941)) (node (lf 58827026571307) (lf 44535523139599) (lf 136355885252788) (lf 1523770))))) (node (node (node (node (node (lf 1138823) (lf 136351925076026) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 12322848423038629232654) (lf 66528305946681)) (node (lf 13892706439) (lf 132503030849705) (lf 12617996333166656897046) (lf 3244315)) (node (lf 100615582834835) (lf 35737953542169) (lf 1013431976714698912) (lf 3293515)) (node (lf 53330676293661) (lf 56630687883271) (lf 62129722712109) (lf 3449251))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 1053944578930204810) (lf 62128917192781) (lf 2072701)) (node (lf 936845489046913160) (lf 3557187603) (lf 66526963769429) (lf 3162407)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 127558852821190) (lf 3490135)) (node (lf 1482921) (lf 5436416071) (lf 132507057627309) (lf 3539327))) (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 26941189349415) (lf 132506252353737) (lf 25636634718)) (node (lf 10403111059) (lf 7852171315) (lf 123709890928797) (lf 3326259)) (node (lf 102265051635858) (lf 68723570860077) (lf 132506789404873) (lf 3162467)) (node (lf 100616656707719) (lf 1486246156249423882) (lf 132507057856689) (lf 105563585773596))) (node (node (lf 11611119757) (lf 96768768655502) (lf 7852433491) (lf 3227907)) (node (lf 954862087250813074) (lf 1396146674501730326) (lf 15101321431) (lf 3506497)) (node (lf 990879889489035404) (lf 1581232) (lf 1630362445917470762) (lf 3342701)) (node (lf 7046832169) (lf 14832738507) (lf 8121131093) (lf 117659958689846)))) (node (node (node (node (lf 1105927) (lf 1572928) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 122609573945487) (lf 13872528070710125068344)) (node (lf 927837190347636870) (lf 12953460909) (lf 122060220809414) (lf 3359007)) (node (lf 118209782161559) (lf 66524816023577) (lf 7181492323) (lf 3490127)) (node (lf 123705863938201) (lf 118211393167559) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 123709085573325) (lf 14020102025498824900668)) (node (lf 1204243) (lf 3959840787) (lf 66526963769369) (lf 3244331)) (node (lf 87971199107208) (lf 102816283967642) (lf 1908841) (lf 3195229)) (node (lf 30239724216359) (lf 7047094345) (lf 1080994218401956012) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 138553498501216) (lf 11476770955) (lf 11476770955)) (lf 11142049619144025096206) (lf 1728595) (lf 8658067569)) (node (lf 14161240211) (lf 7852236853) (lf 139103053717661) (lf 3522871)) (node (lf 51131384569883) (lf 35738221912093) (lf 128108608430249) (lf 3408231)) (node (lf 127005338427527) (lf 113263389532298) (lf 132506990739632) (lf 123155772080156))) (node (node (lf 1171471) (lf 62125695688749) (lf 7852433429) (lf 3350935)) (node (lf 1677910023) (lf 12282380454) (lf 1843297) (lf 3195205)) (node (lf 1288081172622163990) (lf 696397) (lf 138004616011947) (lf 3482023)) (node (lf 15637749927) (lf 15906513101) (lf 13724936103172250435636) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 129205167038635) (lf 936862535504150670) (lf 2040052)) (node (lf 14026907785) (lf 132504104607913) (lf 999917328870719638) (lf 3490079)) (node (lf 963853893275631750) (lf 33539064487979) (lf 1892455) (lf 3342673)) (node (lf 12953329817) (lf 127008023109831) (lf 13429788193594314162220) (lf 3473789))) (node (node (node (lf 13490135177) (lf 136353804124246) (lf 13490135177) (lf 13490135177)) (lf 11879686315) (lf 132505178595529) (lf 139105067180253)) (node (lf 3422740499) (lf 102816485367955) (lf 53332555767837) (lf 3457327)) (node (lf 1946378251) (lf 1126002723126591642) (lf 66527500755017) (lf 3318163)) (node (lf 56628540203047) (lf 13490512009) (lf 62129722695729) (lf 123155503644696))) (node (node (node (lf 13624270987) (lf 138553901154406) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 1522263958689046546) (lf 8658034785)) (node (lf 10182981059645553156114) (lf 134152566751380) (lf 1135028616360984732) (lf 3391803)) (node (lf 121506572230805) (lf 35738222010417) (lf 136904835670185) (lf 3178857)) (node (lf 1035927981128999046) (lf 5436448843) (lf 7852548147) (lf 136349911810076))) (node (node (lf 3154239495) (lf 62126769446953) (lf 16443482325) (lf 3514795)) (node (lf 3691175955) (lf 100617260679318) (lf 106390194929471084095471648) (lf 3342661)) (node (lf 1318945) (lf 1745101) (lf 1126029664987136202) (lf 3424627)) (node (lf 1044931881915957384) (lf 15906480269) (lf 139104664330421) (lf 105565599039546)))) (node (node (node (node (lf 10134560903) (lf 1687630) (lf 10134560903) (lf 10134560903)) (lf 129205167022219) (lf 1712209) (lf 16980599019)) (node (lf 14027202697) (lf 1466419) (lf 66526963769431) (lf 3227941)) (node (lf 1253401) (lf 1414163272303001642) (lf 1612345848116068390) (lf 3342675)) (node (lf 1008911880453062808) (lf 963883583378350214) (lf 139104127639757) (lf 3408255))) (node (node (node (lf 1006739467) (lf 1917034) (lf 1006739467) (lf 1006739467)) (lf 15906250925) (lf 16174948559) (lf 139105000128732)) (node (lf 5570453523) (lf 102266796662930) (lf 68725718491165) (lf 3244337)) (node (lf 10404224881745549475850) (lf 35738222026781) (lf 13282160193960348811304) (lf 3473761)) (node (lf 10847144907794660253702) (lf 1663051) (lf 13577380161132188991536) (lf 136349643374616))) (node (node (node (lf 7453250302387237781643) (lf 136355548954736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218744414351) (lf 14363025554) (lf 8657838145)) (node (lf 99516339626131) (lf 31339772698647) (lf 794719) (lf 3375425)) (node (lf 8117288054694580748428) (lf 11806492703664571351088) (lf 1925227) (lf 3391851)) (node (lf 3825541159) (lf 7315529805) (lf 203417436438578) (lf 136351119769646))) (node (node (lf 9961593105863866925062) (lf 11879702701) (lf 48934106587207) (lf 3178773)) (node (lf 5838659591) (lf 35737953558553) (lf 123710025113761) (lf 3342663)) (node (lf 4362346521) (lf 56630151028807) (lf 1126029114627145898) (lf 3342709)) (node (lf 58827831877675) (lf 43435743043599) (lf 138554908508340) (lf 123157785346106))))) (node (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 10994520702001000833034) (lf 114912858300615) (lf 66527500640313)) (node (lf 13892968591) (lf 12953460911) (lf 12617996333166656798742) (lf 3293467)) (node (lf 118207768879251) (lf 66524816023605) (lf 123709957996704) (lf 3342667)) (node (lf 53330676293657) (lf 12027664488512367419398) (lf 68726792478797) (lf 3539321))) (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 62128917192777) (lf 68727329235005)) (node (lf 936845490254889100) (lf 32439284424723) (lf 53332287332377) (lf 3211559)) (node (lf 720660063086346376) (lf 138001260109995) (lf 127558852821158) (lf 3539287)) (node (lf 1482925) (lf 5973286983) (lf 139104127393965) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 15101206729) (lf 2056415)) (node (lf 12013723795) (lf 4094107701) (lf 139103322218701) (lf 3359031)) (node (lf 102265051635850) (lf 68723570860061) (lf 132506789404841) (lf 3309923)) (node (lf 127005875314855) (lf 129206509478091) (lf 132507057660081) (lf 113260167282716))) (node (node (lf 13758603405) (lf 96218677297294) (lf 6241853525) (lf 3260675)) (node (lf 954862087519248530) (lf 1396146124410372118) (lf 15101321423) (lf 3522881)) (node (lf 2214813719) (lf 1581216) (lf 1630362445917274154) (lf 3285391)) (node (lf 7046897705) (lf 15906480331) (lf 8121131061) (lf 1490998)))) (node (node (node (node (lf 1006706695) (lf 123158187999296) (lf 1006706695) (lf 1006706695)) (lf 96218878664843) (lf 122609439694991) (lf 13872528070709319761976)) (node (lf 10805698697) (lf 132504104607917) (lf 122060220809366) (lf 3408159)) (node (lf 118209782145171) (lf 94300641405253634983526424) (lf 194620672491619) (lf 3211601)) (node (lf 12953329821) (lf 127007486189767) (lf 68726792233005) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 132505178595533) (lf 14020102025498824769596)) (node (lf 1543675923) (lf 11289668611578937106450) (lf 103972048106303450790821912) (lf 3309867)) (node (lf 87971199090824) (lf 137451504287914) (lf 66528037642343) (lf 3244381)) (node (lf 56628003282983) (lf 7047159881) (lf 1135037413930401964) (lf 113259898847256))) (node (node (node (lf 13624254603) (lf 128658296356966) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 5839167571) (lf 8658067553)) (node (lf 14161436819) (lf 12148170901) (lf 139103053652125) (lf 3211577)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 136905372803273) (lf 3424615)) (node (lf 127005875298439) (lf 128656552321162) (lf 132506990543024) (lf 126454307012636))) (node (node (lf 3154239499) (lf 35737416622121) (lf 14832804051) (lf 3416479)) (node (lf 3691192343) (lf 12282380438) (lf 53332555800657) (lf 3227973)) (node (lf 1288081172622163982) (lf 178126521466952) (lf 130307900137643) (lf 3506545)) (node (lf 11879653513) (lf 14027432077) (lf 139104933028053) (lf 131953610063926)))) (node (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 999913480378728590) (lf 16712106216)) (node (lf 14027202701) (lf 16174686377) (lf 53332287348821) (lf 3522847)) (node (lf 963870386017198226) (lf 33539064487963) (lf 57731273482279) (lf 3162451)) (node (lf 15100813465) (lf 118211393151111) (lf 139104396091627) (lf 3539325))) (node (node (node (lf 13490266249) (lf 138552827412566) (lf 13490266249) (lf 13490266249)) (lf 11611234445) (lf 14027448521) (lf 139104664527069)) (node (lf 5570224147) (lf 102816619585683) (lf 68725987057741) (lf 3506479)) (node (lf 3959660571) (lf 1126002723126591642) (lf 66527500754985) (lf 3375457)) (node (lf 56628003266567) (lf 15638077641) (lf 62129722499121) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 131957099724906) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 118211795902611) (lf 8658034753)) (node (lf 86321931657363) (lf 1499191) (lf 1826911) (lf 3506491)) (node (lf 121506572230797) (lf 35738222010401) (lf 1080992019110232232) (lf 3211625)) (node (lf 1035927981531652230) (lf 6241755211) (lf 7852417075) (lf 138548935098396))) (node (node (lf 5301723143) (lf 11216124826914795126824) (lf 14832803989) (lf 3547567)) (node (lf 5838659603) (lf 35737953558581) (lf 106390194929471083827036192) (lf 3162439)) (node (lf 2214830105) (lf 14228750536) (lf 1126029664987136170) (lf 3178869)) (node (lf 1400875) (lf 8707854109071898132620) (lf 138555110105300) (lf 113262180548666)))) (node (node (node (node (lf 11208302727) (lf 123159127523406) (lf 11208302727) (lf 11208302727)) (lf 837765199746654346) (lf 53331750412365) (lf 16980598971)) (node (lf 14027202721) (lf 32439284441139) (lf 53332287348761) (lf 3260709)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 1612345298024710182) (lf 3359063)) (node (lf 368681) (lf 1035941177416278150) (lf 139104127639725) (lf 3441023))) (node (node (node (lf 1812062219) (lf 1966192) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 132506252353741) (lf 139105000063196)) (node (lf 10134659219) (lf 1482805) (lf 12839366271999003951132) (lf 3162419)) (node (lf 102814874558611) (lf 68723839311931) (lf 13282196222757367775272) (lf 3490145)) (node (lf 10847144912192706764806) (lf 58829174317131) (lf 13577380161132188794928) (lf 138548666662936))) (node (node (node (lf 10537246859) (lf 138554572243056) (lf 10537246859) (lf 10537246859)) (lf 792729753094504590) (lf 1744981) (lf 3162371)) (node (lf 99516339658901) (lf 30239992635415) (lf 6376054863) (lf 3408193)) (node (lf 990879889489084564) (lf 11806492703664571351072) (lf 59930565173291) (lf 3457387)) (node (lf 7046766631) (lf 5436448781) (lf 203416228479026) (lf 102266795671606))) (node (node (lf 11745222795) (lf 132503030849709) (lf 48934106587159) (lf 3211543)) (node (lf 5838921751) (lf 66524816023607) (lf 123709890896033) (lf 3162443)) (node (lf 6509830169) (lf 56630687899719) (lf 1941613) (lf 3252619)) (node (lf 32438747488267) (lf 12322848423588720623686) (lf 2039929) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218e21184db07fd 0x219620d83b1082d 0x1a32433c79b0e95 0x21ae36e88698f36) (w 0x21b6422852f1095 0x1b72437c4ad0f6d 0x12b43dd48718f36 0x1b9a439c85d1092)) (q (w 0x21bc42246e78cee 0x1e143c1486f90a6 0x182c43bc6e110eb 0x1e6c359487986c6) (w 0x1e0c3c2873a90f7 0x1e0e30684f70e77 0x60443ec4dd09ed 0x2206297860890ff))) (q (q (w 0x5c4441c8690e6d 0x19e43cc8644910b 0x22263cd8780910f 0x1cdc445c79b0f31) (w 0x223e27b888d8c8a 0x1d42369c79b0da5 0x224628f87518ce6 0x1914445c88b0f01)) (q (w 0x222644486c69127 0x106244ac1ed0ab5 0x1e6c3b448978046 0x170444dc7991133) (w 0x10dc1bb489d8c8a 0x19dc34b489f8862 0x1a743bf87629143 0x86413348a38b26)))) (q (q (q (w 0x229e0da824e914b 0x4c4454c1f70665 0x1acc0b782511157 0xbca33cc6790d1a) (w 0x1ace084868d8392 0x1912456c27106c5 0x19dc3d248af8f46 0x1f4a34bc6970c8a)) (q (w 0xde420c48b1867a 0x22d619e87ca9167 0x41417748b786be 0x22ee07482ee9173) (w 0x94245ec4dd1071 0x181c2e048bf8402 0x1da41b184f71183 0x20ea461c6dd0e6e))) (q (q (w 0x1062462c82b072a 0x1e2435f48c78876 0x232617f82e08d7f 0x232e1d985230ab1) (w 0x1d2a466c33f06b9 0x1542bd474b9132 0x84413f859b04c6 0x5fc07781709133)) (q (w 0x234611c863a919f 0x172a469c6d30db9 0x1dfc37748d58b2e 0x12fc1b7872f11af) (w 0x23660e58526897f 0x5c246dc5970ae9 0x141a46ec36110d6 0x187c19848df8872))))) (q (q (q (q (w 0x238e3a0873e91c3 0x141a385c76d0e15 0x1d0438648e5888a 0x1b22473c6b70e1b) (w 0x1e4436f46718ce2 0x1e4436a46c98f1e 0x23a6328884c8dbf 0x23ae41c865d1019)) (q (w 0x4fc476c1410015 0x1bd2478c7fb11df 0x23ce351836f0cda 0x131c261843306ed) (w 0x104247ac5030a0e 0x1e7c32248f7872a 0x23d627388f48f3f 0x23e626384c306ed))) (q (q (w 0x23ee31f823d06d1 0x1ad247ec8f51039 0x240a248ff8ce6 0x10b41bb4145828e) (w 0x1b1e3cd86c6828f 0x1b72480c8770c19 0x19d436549038d8e 0x1c8e3c28722920b)) (q (w 0x1a4238fc79b0e3d 0x241417349078ce2 0x46a484c2a90d2a 0x1db43d0490b818a) (w 0x94c486c6450d6a 0x1ae633b86b8921f 0x202c3f282ff1069 0x244e15482e69223)))) (q (q (q (w 0x1e3a48ac71f0e6d 0x19d434a49178f22 0x203c17f884a8ceb 0x1e2c34d46958fd2) (w 0x6a2367c1a10d9e 0x1bac1b7491984f6 0x68433686a29237 0x19bc3b985dc8cdb)) (q (w 0x99a390c7210d47 0x187c324491d80a2 0x24661408918923f 0x24861988057065d) (w 0x2a491c61f0665 0x8641304925842e 0x24a61448364924f 0xc7a451c8a30341))) (q (q (w 0x139c324492b8552 0x24be26c84f4925b 0x1cdc384c79b0e11 0xddc21f85009263) (w 0x18642f7854f11f2 0x150c41749338c2a 0x196442549359066 0x195440b49378ca6)) (q (w 0x195c4254939901e 0xda249cc9390cba 0x6641b3493b851e 0x19cc3498170927b) (w 0x138441546b58d6a 0x25060e58266927f 0x250e19f833d0fad 0x19141b088710f31)))))) (q (q (q (q (q (w 0x1f3a438c3510f33 0x99a4a2c7ff067a 0xd4442d4947842e 0x8e413049498fa2) (w 0x252e21c827f0b9e 0xc3a4a6c52f0a39 0x2474199494f8d9e 0x39a48ec647042e)) (q (w 0x556060847702aa 0x39a4a8c50d108d 0x85c1314953859e 0x94a4abc08912ab) (w 0x115c24746b58d6a 0x17341db855892b3 0xb4415d495b8b9e 0x257e09b87ce92bb))) (q (q (w 0x1d043d149618ffe 0x258e34b81708f47 0x24dc424865510b9 0x41415b82ee926f) (w 0x19ce339876a92cb 0x10623b5c3ed0b61 0x1e143ba49678732 0x106c1f183ce8eeb)) (q (w 0x14c05049698832 0x1e6c3b8496b809a 0x17341f685ae8ee3 0x178c317479b8ba2) (w 0x25be337878f12db 0x25c631786c906bd 0x25ce3f381b51075 0x25d60fb829d065d)))) (q (q (q (w 0xd7a4bbc7810c1d 0x1e2432f49798dba 0x684001869912f7 0x25fe0fd820312fb) (w 0x18324c0c5e50c19 0x1e443b94983895a 0x261e13485ce930b 0x1d324c4c20104a9)) (q (w 0x204a3b9c7730f22 0xa4c5c85905fe 0xe8232fc6610cbe 0x8d41b246618762) (w 0x263e2f185dc931b 0x198620d8661082d 0xb8a4c8c2350449 0xbfc3de49938552))) (q (q (w 0xa541b2499585fa 0x201410087dc932f 0x266621a83768fbb 0x1b624cdc2a90645) (w 0xc0c4c146778cee 0x260e0da851e8db3 0x15c4cec0590af9 0x14c02a857c933f)) (q (w 0x268e17f83629343 0x134a4d2c5970aed 0x1b544cd49a788ea 0x266e2f0863c8dab) (w 0x18f24d4c5970c71 0x1db43af49ab85a2 0x1db60f482628ebf 0x1d7231cc57f0c71))))) (q (q (q (q (w 0x10d420c475d8f22 0x171e2e385ac935b 0xc724d7c57f0c7d 0x15142e549b18cee) (w 0x19be33786d49367 0x1c5a36ac4750c7d 0x14b428c47178f12 0x1bfe3c486fe936b)) (q (w 0x14024dbc5e31051 0x160431849b98872 0x26f618188169377 0x124a4dfc38d0925) (w 0xddc2378501080e 0x16fa4dfc9bf091e 0x1e143a749c18b02 0x1e161ca841a8e9f))) (q (q (w 0x104a4e1c3470f89 0x15624e2c025005a 0x271e2e585cf03e2 0xbd24e4c3970929) (w 0x8043fa49cb853a 0x273e2378376939b 0x204a4e8c4a30c19 0x18624e9c8110a1a)) (q (w 0x11bc22d49d58a5a 0x51e219814693af 0x15d24ecc8ff04a1 0x9a41b549db8c42) (w 0xc4bd86ea93bb 0xa9c4be46eb86de 0x11141bb497b853e 0x2786013849293bf)))) (q (q (q (w 0x278e28383eb0a05 0xdda479c8f30341 0x197440c4037806e 0x1d043b749e58c9e) (w 0x279e24f84f28edf 0xfce1f583f30149 0x27a627080f102d9 0x18324f5c2b305dd)) (q (w 0x178c445c6451116 0x27be44684f293db 0x241e171890702e1 0x27c6328835106bd) (w 0x240632b890106bd 0x16ba4f9c1910a05 0x178430449f587e2 0x16042b149f78a5a))) (q (q (w 0x841da803893f3 0x27f62a185d093f7 0x2456243891509ed 0x1c424ffc18b06cd) (w 0x1c46214836f11ae 0x9a446bc52d0ba1 0xc341b1860f1403 0x10fe21f89de9407)) (q (w 0x17442e5823d13e9 0x2c10781a893bf 0xcba502c1cd0386 0x220c27b4a0785a2) (w 0x5b2504c16f1107 0x1db41334a0b826e 0x16402884168edb 0xf1c2ce8574941b))))))) (q (q (q (q (q (q (w 0x1cfe3b7873e941f 0x1dbe29884270b75 0x16ea482c9050e49 0x151c2934a118846) (w 0x108427b4a13838e 0x19143d18724942b 0x1e7432247a3890e 0x286625d89ee942f)) (q (w 0x1e7250dc1c505e5 0x1e3e322878f0f22 0x1bd41b7479d8c56 0x28763c6862c8deb) (w 0x245250fc19911e9 0x1462510c0f3030e 0x1c923a5c5bb0e96 0x3fc3d147258e82))) (q (q (w 0x288e33b87a48f47 0x27c2512c6450646 0x1b32513c7430dce 0xb8c3d286cd8dd2) (w 0x10742dd46e98c8a 0x1234015848e9453 0x28b60c389ee9457 0x28be20b80270821)) (q (w 0x1b341734a318872 0x28ac1cf848c9467 0x13a41d084149457 0x224e4498880946b) (w 0xbb4177802903a5 0x28e607f816c946f 0x28ee1f883ed0a01 0x146244dc89b0c89)))) (q (q (q (w 0x3241774a3d8a5e 0x29062a58618947f 0xe72377c6ef06dd 0x290e2928527005a) (w 0x14aa522c3990a55 0x184244ac525112a 0xde42484a478a86 0x292e0f685569493)) (q (w 0x1822379c6f306dd 0x77c2a0473b8e76 0x1912526c5190a3e 0x3fc1714a239446) (w 0x289e51384f2949f 0x15dc2ba805b0799 0x288e511831e94a3 0x26e2431c38110c5))) (q (q (w 0xe5424649b989ce 0x29562a185ca94a7 0xbb252bc3790805 0x254a52cc2ef0052) (w 0x13a447b49538186 0x296e272850091ef 0x21fa440c6531101 0x1374467487f8cba)) (q (w 0x29760838958919f 0x1b624e4c4e91391 0x139c51846d98caa 0x286e0848a1a9463) (w 0x245252fc4c513e5 0x1944438491589b2 0x288624f8a2090e3 0xa461c6571185))))) (q (q (q (q (w 0x19ac00146698cd2 0x198e33180028cd7 0xa332c6650005 0x1a640d040038cce) (w 0x1a6634d81a08ccf 0x68234dc69d0341 0x1a840d0469d8d3e 0x1a7e376836e8343)) (q (w 0x19121b7c6f106dd 0x1e8432246a18f4a 0x1a263c886888c8b 0x1a2a341c7410d05) (w 0x1e243a2468b8e82 0x1bc63c486f68ddb 0x1aaa352c7890d49 0x1e2c39646ab8f12))) (q (q (w 0x1c063c587008def 0x1a62331c78b0cc5 0x1e2c34f46998f16 0x19963bf86648d3f) (w 0x1bba34dc77f0d35 0x1d9c38946ef8efe 0xe3b380028e27 0xdba34ec7670d39)) (q (w 0x1cd4343436f8ece 0x1bee39a86fa8d0f 0x1c6a382c7350e09 0x1cd4398471b8e6a) (w 0x19a639a86688e5b 0x1ac2379c7350de5 0x1b6c36246b18db6 0x19ae36d866a8d8b)))) (q (q (q (w 0x171a36dc1ed1195 0x194446645c787da 0x1cd62708a388e63 0x26fa3a0c4e10f45) (w 0x1264379474589ce 0x15642e847678942 0x1dfe2d7823d0346 0xd543054789938e)) (q (w 0x245c3c085bd0c5a 0x191450b88870ce6 0x1e4600f81d28f17 0x173a3d0c33d06bd) (w 0xeac47947a387e2 0x14d429b88f28f4b 0x233602b82229197 0x1b724dfc0cd0661))) (q (q (w 0x226c2df4a39910e 0x298e2d089c694c3 0x1044532c055079d 0x8f42d74a678832) (w 0x19aa534c5cb0ba2 0x29ae0b880fd01ee 0x16fa536c34f0cd9 0x28e41b14a6f8ce6)) (q (w 0x29ce0c8850494e3 0xd8253ac0530445 0x21dc3074a778dba 0x7f44794a7986c6) (w 0x29862c08a6094f7 0x29f6457867502d9 0x1e7251cca3906bd 0xe8420c4a7f8b02)))))) (q (q (q (q (q (w 0x29f2540c055000a 0x8e42d84a8381d2 0x2a1e1348364950b 0x22ea544c0250015) (w 0x17842ec4a8b853a 0x2a3e335875a951b 0x14f2548c59714a1 0x22ca549c6990eae)) (q (w 0x23ca459c48700da 0x176a54ac58d0b16 0x4c40af4a97853a 0x226e44d85ba9533) (w 0x1cd254dc5ef0c79 0x150c5214a9d8262 0x2a86226848e953f 0x18bc551c5e10c29))) (q (q (w 0x2a9e19f8798954b 0x15d251fc0cf147d 0x541c54aa987ca 0x2ab633586fc9557) (w 0x2abe26684cf06ed 0x19b43b24ab18c7e 0x61e0c3835e9567 0x14ec2e081e10c15)) (q (w 0x2ade2c0862a956b 0x124c24680c908b5 0x16463b185909573 0xcc255dc5450a49) (w 0x18843244abd85a2 0x2b0614c8368957f 0x2b0e1d983b10b95 0x2b162e783b70b99)))) (q (q (q (w 0x2aae2008aab07fd 0xffa563c10d0925 0x19aa564c3db07ae 0x100c1ff80430022) (w 0x2b3616d82ae9597 0x1cbe377872f0981 0xf12567c18f1581 0x2b4620183ff0086)) (q (w 0x158a569c3e90145 0x1d6a56ac3e107ae 0x178c55b4ad78cda 0x7d601981f495b3) (w 0x2b6e29583b30a4d 0xcca56ec6dd06c5 0x2a56fc21d0282 0x18ba570c10b020e))) (q (q (w 0x33c4df46058c0a 0x276c10a85b0937f 0x8541994ae38afa 0x2b9e2c585ba95cb) (w 0x2ba61b983b11571 0xe4e1b983931571 0x2bae1b8854514d1 0x1772550c0e91541)) (q (w 0x2fc0734aed889a 0x222a073c12d025e 0xfc4542499b9336 0x184a542c5750afa) (w 0x1ab41044aef8bc2 0x223427a4af18d36 0x149401681d095e7 0x73c1794af58a4e))))) (q (q (q (q (w 0x114c07b848895ef 0x2bee2cc857495f3 0x149257ec54f06ed 0x150c30c4aff8a92) (w 0x2c0e2a786189603 0x18fa582c5fd0c29 0x16741bb4b078b3e 0x2c2e19f835e9613)) (q (w 0xd82586c52305e5 0x17c43094b0f867e 0x2c4e33486a89623 0x2c5637987591499) (w 0xae258bc5f10c79 0x2c6e1998b198196 0x19ac3834b1d865e 0x100c568807100ee))) (q (q (w 0x81a58fc38115f2 0x1762590c6670d56 0xbd2591c79f0eea 0x14b428e4b25856e) (w 0x2ca620e89fc964f 0xbcc23885230921 0x2cae08686190c2a 0xcc2596c44d0921)) (q (w 0x18745834b2f8562 0x2cc630e8648960f 0x4b2599c5510c31 0x17c40d44b358066) (w 0xf8c1f28a5a966f 0x155c0d285fc9673 0x2cf62728ab89677 0x174a59fc41d0ba1)))) (q (q (q (w 0x3bc0b645d38522 0x2d0e2d1863a9683 0xdda5a2c3950a49 0x1a6435d4b47878e) (w 0x225c249427784ee 0x17bc30a46bb872e 0x2d26040841a912f 0x2d2e2a8854303a5)) (q (w 0x17642ef82c50bd9 0x2d3614885ce858b 0x2a6c1bb4b4f8b36 0x2d4601f897c9537) (w 0x121424180190711 0xddc2ce863e96a7 0x18744d44b558c3a 0xdcc1c68ab89353))) (q (q (w 0x2d66029841696af 0x34257dc3c715f5 0x1a7c37c40db81b6 0x2d6e1b984d28df3) (w 0x2d7613982750cd9 0x6c629b81b10a35 0x105a5afc0ff02e1 0xde428c4b61877a)) (q (w 0x14b413485bc96c7 0xd9a5b2c61306ca 0x14b42944b67831e 0x2dae1f385ca96d3) (w 0x10624ccc42f1331 0x29961ca88f714ca 0x29a23bfc3e70efd 0x1dfc4e34b6b96d6)))))))) (q (q (q (q (q (q (q (w 0x273e1f289ce8eff 0x15a25b6c6c1055d 0x73c5224b6f840a 0x124c0648a52948b) (w 0x13da5b8c39509d2 0x168431f473b8e76 0x2dce2d181a88b43 0x223a1c7c38f15fd)) (q (w 0x7a40e84aff883a 0x2dde1f6837696eb 0x16b25bcc22b0cd9 0x16e41b14b7b86ea) (w 0x21d436e84f70c1e 0x22bc3cf888711c6 0x1cfe39f85c096fb 0x24025bfc52f0b81))) (q (q (w 0x23e45aa49018bc6 0x2e0614e82ec96ab 0x2e0e15786c50de9 0xc825c2c5f10c29) (w 0x1b341724b878cee 0x2e2e334877a9713 0x1ce6279896f0e71 0x2a4b7c6950c15)) (q (w 0x124a5c6c0290192 0x1aac1054b8f872e 0x85c1994b918cce 0x289e25d8a269727) (w 0xcda5cac30d0fe1 0x295c2494b978432 0x2e66143826494af 0x2a525cdc1f704c5)))) (q (q (q (w 0x1fc229cc5390a76 0x4ec3354b9d8bc6 0xd2c1af4b9f8272 0xb243174ba1860e) (w 0x199a5d1c34b06be 0xdda5d2c26b04de 0x14045d3c4c9098a 0xce4182835e9753)) (q (w 0x9ac13781a09757 0x221c19e8a76975b 0x2ebe185866c94ef 0x96e012825b16e9) (w 0xcca5bac28b04c5 0x2ece3108bb18432 0x98a5dac5e30c11 0x22420d4bb784fe))) (q (q (w 0x1db40ea82669773 0x2ef601682669777 0x99a5dfc30d0c19 0x18fa4c8c2651322) (w 0xa2c1324bc18c3e 0x2f160e185269787 0x15f42bb83e70799 0x24c64988400978f)) (q (w 0x22ba5e4c43b0a09 0x14bc53c4bcb8cba 0x3040b24a7984e2 0x7b40ea4bcd82c2) (w 0x2f46040800a979f 0x70c1304bd3810a 0xccc065832e97ab 0x2f66289852a97af))))) (q (q (q (q (w 0x104e1cb80850825 0x146a5edc1ab04a5 0x2cec30a4bdd8e9e 0x1dcc2ec4b3b8c32) (w 0x2f6e35c8bda8ee7 0x124a5efc2d10571 0x256a5c6c48d171a 0x9425f0c1a304fe)) (q (w 0x31c0054be38d72 0x2f9e2c4862c97cb 0xbca5f4c22b12f9 0x8e42e64beb8396) (w 0x14ac0f681d097db 0x10f441f4bef8a4a 0xaa41704bf184e2 0x2fd61ca852a97e7))) (q (q (w 0xbba5fbc39517dd 0xbcc0e981a50576 0x6dc0d7897c97f3 0x2fee28685d8835f) (w 0x199a5fec5110af1 0x1be41c34bff8d56 0x300e35c824e9803 0x124a602c3cb0a25)) (q (w 0xa3c1b24c07872a 0x302e1d984929813 0x303601280270a55 0x2e025dfc4a3177d) (w 0x19dc127831d0356 0x6d44224b818d72 0x24061a88900981f 0x10621c8c3911359)))) (q (q (q (w 0x10d621a8a690766 0x235a4d6c5430a4d 0xd0c18e48d7883a 0xbdc4be429f853e) (w 0x30462d3863e8687 0x272a609c39917b1 0xf941e749cb8356 0x305e29181d2982b)) (q (w 0xe8260cc50d1079 0x9040d44c1b8766 0x307e23a8614983b 0x172a610c50d0bb5) (w 0xf9c2be4c238a9e 0xe042014c258aee 0x30a603d8962984f 0x13da607cc0f0fd1))) (q (q (w 0x24c632c84231262 0x1eca615c0ff0909 0x4dc3e34c2d82fe 0x4dc3e94c2f8fee) (w 0x166c2bb4c319006 0x30d632685ba9867 0x202261bc4230801 0x19645084c3984e2)) (q (w 0x26c64d886a09423 0x1ec4044c3b867e 0x30fe33486ae987b 0x98c13080511511) (w 0x310615c832c9513 0x310e1998bd71511 0x11d42fd4c45841a 0xba623c63f0c76)))))) (q (q (q (q (q (w 0x2b6c1ce4c498732 0x20441c0880a9897 0x313e1bc852a989b 0x2f8236ac6d50bf5) (w 0x167c2bb4c518b46 0x315630e821118a7 0x116a62bc20d0665 0x3166249839f06e6)) (q (w 0x1eca2fcc6d50bf1 0x174236ac841095a 0x33c15d4c5b887e 0x317e289852698bb) (w 0x2f1a630c1c905e9 0x116c2474c638c42 0x12ec4214c6586ea 0x278c26a4c678f96))) (q (q (w 0x18841114c698a06 0xcb40638c4098d7 0x31be28687ea98db 0x28405483ef00d5) (w 0x31c62cb822287df 0x31ce324832b04cd 0xcb263ac3f10b59 0x9ec14081a9056a)) (q (w 0x8646314c7784b2 0x31e610c857c98c7 0x18f263dcc671071 0x31f631d8c7598ea) (w 0x31fe60681cd04c9 0x317a640c08304bd 0x111c1bb4c5f8c42 0xa413244418882)))) (q (q (q (w 0x32165f28c838046 0x134a643c2f305da 0x11d455783eb11f2 0x322e1088c329913) (w 0x17f41b98a4b0c31 0xf6c3d24c8d8c2a 0x16ec11781e1058e 0x19342de862d0c56)) (q (w 0x323e22d84908f4b 0xb4450380570661 0x8f41304c918c8e 0x108c27a4c938472) (w 0x9940298224992b 0x326629785bc992f 0x2d45664c9b84e2 0x10fc5754acd8582))) (q (q (w 0x13942494aeb86e6 0x327e2cb863e993b 0x322631d8c890c7d 0x28b2650c5430b99) (w 0x28b627688bd0cba 0xdda651c43f0a01 0x1dcc28c4ca58892 0x2ae4003839e8ee7)) (q (w 0x160444d4ca788b6 0x8042b2489b8c9a 0x32ae2a585269953 0xdda656c4b10c7d) (w 0x1640a44caf8a92 0x2794474880e9963 0x2796557864091d3 0x224628688910c89))))) (q (q (q (q (w 0x1ed2659c3b70ab5 0x212a65ac49d0946 0x32d665a87bd093e 0x32de41684ad0f61) (w 0x317265cc28106d5 0x17241314c5d85a2 0x20d265dc3b70aae 0x206a65accb5196e)) (q (w 0xbb265bc7af093e 0xeec0524cbd85a2 0x12341d98a2a997f 0x9ee13d83649983) (w 0x116a661c05304c1 0x31c15d4cc588e2 0x992663c2f305da 0x7b41324cc39986))) (q (q (w 0x32ec20c4cc983e2 0xdc421a4cbb9836 0xdc41e78864886b 0x33362a8879a9997) (w 0x20ea5a0c1771681 0x16fa667c4870702 0xa3c0d449af935e 0x13c035428f852a)) (q (w 0x334e2f9837699a3 0x335614682930351 0x1f8a66bc0df025d 0x178416a4cd980f6) (w 0xc7c31780d3053a 0x1a2436f8917029e 0x3c43d440d3868e 0x171e11e85c68d13)))) (q (q (q (w 0x2b9266dc0cd13ad 0x187c58b4cdd8c42 0x1e162748784962f 0x2b7a529c4e914a5) (w 0x19445874adf8c42 0x270632689c0961f 0x104a35dc4e90d75 0x13a45c7441389d2)) (q (w 0x25b6325896c99bf 0x30aa4ddc64d1375 0x8445db4c2b89c2 0x338e30e8c9e99c3) (w 0x2d5a630c11118c1 0x138457c4b5789d2 0x2e863258ba095f3 0x2f2a5afc4e116bd))) (q (q (w 0x191c2494bcb89ba 0x325632c8c9499cb 0x61a64dc6531935 0x136451041878cba) (w 0x28862748a6489b3 0x301a532c62115c5 0x68c6664ae389d2 0x224e3298892999b)) (q (w 0x2ad24f6c64b13d9 0x19444b84ab58ca6 0x2e8e3288ba292e3 0x29aa39dc6550e75) (w 0x192c3c544e189c2 0x280e32b8a028f17 0x462535c4e3163d 0x1dba08bc117000e))))))) (q (q (q (q (q (q (w 0x136c61b41198cb2 0x2c7e26d8c948edf 0x2b6226cc65d09b1 0x136c4984ad98ca6) (w 0x2a9e3288aa69263 0x29e261bc6511875 0x1db465d4a798cb6 0x325611c85ac9877)) (q (w 0x32ee332867b00f9 0x6a2673c23311e5 0x143428d4ce99992 0xb42918bce99d7) (w 0x33be11c822499db 0x33ba678c56f00b6 0x16ba677c2611986 0xe0428e4cf386e2))) (q (q (w 0x33de1f183cc99eb 0x1baa67cc52d0f35 0xe0442a4cfb88a6 0x7044ad4cfd9052) (w 0x33cc2ac4cff8396 0x340602d866099e7 0x340e2938adb0ab5 0x341642a852f10c1)) (q (w 0x33aa683c1c7198d 0x16c10f4d098356 0x6ea685c5770aea 0x2b5c29f4d0d8d4e) (w 0x343e0f48cc695af 0xbb2688c6230c91 0xb441774d1397ca 0x5d41b34d158c26)))) (q (q (q (w 0x15dc61285b09a2f 0x213c2978858984b 0x312e625852a9a33 0x346e00283cb0cc1) (w 0x1e0a68ec5e3106d 0x1c0a14d1f8bc2 0x348e06281429a43 0x1aa692c3bb0071)) (q (w 0x14b46754d2787ea 0xcb463583309a53 0xbba635c009018a 0x139455f4d2b821a) (w 0x311e30f8c469a5b 0x2d0a697c5a30c7d 0xcba698c5a30bf2 0x66c1b34d338472))) (q (q (w 0x34de15881a89a6b 0x217a69cc4710bf9 0x8ac5904d3b8bc6 0x34fe14083649a7b) (w 0x2f5c19980590285 0x350e2868a3c9a83 0x182a6a2c4751675 0x8646214d478a5e)) (q (w 0x4cc3354d498c42 0x3b43354d4b826a 0x353e1e5857c9a9b 0x99a6a8c2b10659) (w 0xa4c69b4d538106 0xac1794d55851a 0x356669b82ee9aaf 0x1bd26adc029038a))))) (q (q (q (q (w 0x3141964d5d96ba 0x358630f863a9abf 0x35826b1c6210aed 0x31d46b045f98bf2) (w 0x2dec2fd4c758c3e 0x17e663a861f0bf2 0x2dee012802305e5 0x17f263ac3b70c31)) (q (w 0x7241334d658562 0x35460a08d509acf 0x15da6b4c0c505dd 0x34326b5cc25047a) (w 0x33cc3cd4d6d8d32 0x35be08782ee99e7 0x34da6b8c1cb05d9 0x35ce17782f3038e))) (q (q (w 0x35d6325878f12d9 0x2a5429c84a10c11 0x6641b54d778c96 0x35ee0e082f29af3) (w 0x20726bec20d17ad 0xacc1764d7f89d2 0x360e09b87ca9b03 0xa641b24d8582de)) (q (w 0x1a2607f86889b0f 0x20ea4d2c61d1349 0x150c57a4d898a1a 0x3fc07787b09b17) (w 0x363e32a8af29b1b 0x100a6c8c655111d 0x3c43fc4d9389c6 0x3c43f24d958f56)))) (q (q (q (w 0x21026c6cd8d0f52 0x365e45e88391b1e 0x239e12888e70801 0x214a601cc030d41) (w 0x177a6ccc7f1036a 0x10f42e84d9b8176 0x2c7c03d88849b3b 0x368632686449b3f)) (q (w 0x368e1c0807b0809 0x2fa26d2c0ff05c9 0x369e129824f0082 0xd82629c21518a5) (w 0x5f41af4da984e2 0xa9c1734dab85fa 0x77416481a09b5b 0x36c6085800a9b5f))) (q (q (w 0x1ad26d9c07b103d 0x19c26846b580f6 0x1ed26dac15f02b6 0x1bc3344db782fa) (w 0x14c0248c1c9b73 0x28c0f7829a983b 0x5f43db41ef814e 0x29c617f8a709b77)) (q (w 0xda26dec28706d1 0x8f40534dbf851a 0x12c40b04dc1847e 0x371625986f29b87) (w 0x18b20c3c30d030d 0xd2c5364dc78bc6 0x16f42128ce694db 0x10945734ce78b82)))))) (q (q (q (q (q (w 0x37260fb856695cf 0x6a26e5c0410415 0x1bd26e6c27d0506 0x94a6e7c4b70966) (w 0x28526e5c24f1b96 0x12dc6e24a158952 0x73c08482f29b8b 0x94400981be9ba3)) (q (w 0xce45d74dd3849e 0x9c41b088ad0676 0x149c6648d02975f 0x375e0e081a89bab) (w 0x376633386a51ba5 0x27bc6e9846b1101 0x199c35c84a50d4a 0x2ebc19d86a10dea))) (q (q (w 0xc2c18383610402 0x1b45b04dd3915a 0x376e10d826296c3 0x36046634ddd9342) (w 0x255603f89549b03 0x98a6efc75f0ac9 0x30346254de18112 0x12942548a949bc7)) (q (w 0x379e68e88929bcb 0x9926f4c0890015 0x18144f74deb8392 0x221c4bc88870f1a) (w 0x25e60c480a88c0b 0x32aa6f6c13b0cbd 0x1a6c2c84cab8386 0x328411c879a8b23)))) (q (q (q (w 0x37c622585ce9bdf 0x6a25c3cb870d41 0x37d61428df384fe 0x28e626e81811471) (w 0x139c6fbc43b0a0d 0x37ee25885089bf3 0x37f628184c50881 0xb6c53e4dff8a0e)) (q (w 0x1b45cd4e019446 0x380e03682649737 0x97a0c5c18b06d5 0x11042834e058356) (w 0x382607d865e9c0f 0x2bc00883ab0dd5 0x18bc1ef803d08da 0x5bc0b684f309ea))) (q (q (w 0x238c3c68151029e 0x1b5c369868b0cea 0xd1c09b84bb063e 0x2aba01ec64f09ba) (w 0x2be2d1863f158a 0x16fc27a857f1959 0x1b8c372867311c6 0x5462128d5c829f)) (q (w 0x2f3a1efc4a50de9 0x11942f6446d804a 0x1a2e2f08aec89bb 0x142236bc54f18b5) (w 0x2bb62f786e38882 0x351a62dc2a91445 0x3ec0b84cad8ca6 0x4e409d865f00ea))))) (q (q (q (q (w 0x2f2c7008ba50cea 0x351e0c08a390f32 0x351e6a382f71471 0x15026aec271154d) (w 0x380628d851f0752 0xb82705c2991b39 0x2892706c301035a 0xb9a153c139054e)) (q (w 0x25f2707c25502d6 0x383c0d98e11835a 0x289418e813b068a 0x1b3435c829f054e) (w 0x25f214fc6a10cee 0x37b2153c0f501f6 0x16042de4ded8272 0x38566f686669c27))) (q (q (w 0x237a704c0f51c11 0x8044d848df89ce 0x13140a385069363 0x176c26e85de898b) (w 0x143c2f385da89bb 0x36e23a3c7470342 0x7e41274db980ea 0x16f41d6853e9c2f)) (q (w 0x14fe11782330b7e 0x29ca70cc5970b9d 0x10e42e84a738896 0x387647c85029c37) (w 0x6a270fc65d1471 0x3b45cf4e218aa2 0x1a7c39584ae9c47 0x8d411e857a9c4b)))) (q (q (q (w 0x17442d28afc9c4f 0x110c6524afd8b9e 0x80418e4afd95fa 0xa5c14881a8994b) (w 0xdf421083fe9c53 0xdf638386f5078a 0x3212715c065014d 0x72c5f582ed1986)) (q (w 0x18541688c8c990b 0x38be545831e9c5b 0x321a57fcaff1405 0x375c6634c879986) (w 0x173c5628c889baf 0x38ce25889ee9c63 0x228a71ac1050015 0xd8c64c84250616))) (q (q (w 0x1da4461833b0672 0x197444387990dba 0x38de2588af29147 0x14724d9c4491365) (w 0x2acc2ca4e398356 0xcec19c830b1567 0x221c36e879906c6 0x10942138dd29c77)) (q (w 0xf642ca48c39186 0x151422485d09ba7 0x38f613887988a8b 0x221c36e87811185) (w 0x1052461c2710cba 0x1d942ca4e3f877a 0x32a42b4866d07b2 0x2276297889c9c83))))))))) (q (q (q (q (q (q (q (q (w 0x18624d9c9b31561 0x1d742b44ab18a92 0x37b2721c50d142e 0x9540b78963002e) (w 0x23fc457867500f6 0x7046634e458c8a 0x39263ad8e009c8f 0x27542e04e4b8cda)) (q (w 0x393e6dc8bac9c9b 0xbca5b0cb610acd 0x65c2814e5181d2 0x395617f87c09ca7) (w 0xcc272bc8c90fcd 0x12744204e59853a 0x22a645482509cb7 0x932442c88509ed))) (q (q (w 0xccc17981f70356 0x5bc0b8813101d2 0x93632386b91142 0xcca72ec1c9190d) (w 0x189c2794e5f846a 0x1cdc730c60d06be 0x1a4443488750dba 0x1b743c08e609cc7)) (q (w 0x398636586c711c6 0xd7a39cc3510e71 0x1b7439a84f3029a 0x1b2c363867511c6) (w 0x1f0425d87389ccb 0x1f0239cc49d05fe 0x396417149019202 0x191c4808e5981fe)))) (q (q (q (w 0x1f0454e849d1cc2 0x23a439c8e63144e 0x191c1984739893a 0x210439c88429203) (w 0x286239cc1750312 0x206440b87c5093a 0x1994342813c953b 0x5d439c8a9c8d0b)) (q (w 0xcba39cc18911d2 0x98c0e0827d1a6e 0x2c10b807f04ce 0x398635989650c8e) (w 0xcca731c6691759 0x23a44f74e678472 0x253a734c49d18f6 0x1e34137826b1746))) (q (q (w 0x221c4388a390dba 0x1f6416b88e9023a 0x1f541a884bb1cc2 0x5d40c48e6910c2) (w 0x23a40ba8739153a 0x31ec27947398312 0x1ce441c4a9d911a 0x1a542f189708e73)) (q (w 0x25c640783511096 0x2f2a3c7c78f1549 0x9943ec4e618cea 0x1b40d582491cd3) (w 0x3fc4b14e6b84d2 0x39be1bc84149cdb 0x1f625f1cbe30d41 0x3fc3f34a899512))))) (q (q (q (q (w 0x1be637c83889ce3 0x1db2739c6970e69 0x1340b14e758112 0x2eb273bc6470666) (w 0xd443e34e7985ee 0x39f60658bde9cf7 0x1e3a73fc2f70ccd 0x31ec740c7cb06a2)) (q (w 0x315c3ec4e8391d2 0x1c403b86849d0b 0x354e10c8d529d0f 0x1ce639c81891d05) (w 0x3a0e1bb85550c31 0x2452744c14d14f9 0xdee1bd849b0842 0x95239cc7391085))) (q (q (w 0x30f44b14915808a 0x1ce44064e8b8fb2 0x3a3604582668e73 0xd9269fcd3f0351) (w 0x32440d44e8f9cbe 0x3a3a748c00b1923 0x65439c4e8f8c8e 0x248632389208e73)) (q (w 0x2102749ce6b16bd 0x30a44134e9585fe 0x191c0a983309d2f 0x3a6e23a8d649d33) (w 0x174274ec64d1091 0x3a7e21e8551052e 0x834750c27d04c5 0x32fe63a8cbe9d47)))) (q (q (q (w 0x1ea64ca8b950f51 0x26f64ca89bd0f59 0x5c25cac0bb0d09 0x3a9e0788ea580f6) (w 0x3aa614181c104c9 0x3aae3ec8e3d107d 0x3ab639c8b851631 0x258c37a80751a95)) (q (w 0x18fc26983d314fa 0x191c46882390bde 0x4aa1e9c7cb0fb2 0x17bc15c8953018e) (w 0x23465c280330c2a 0x6a43f380ff07a5 0x2c64323833307a7 0x126c0ba818911a2))) (q (q (w 0x2c6639c8b85092e 0x191c11c8e330c7d 0x2e1446881a89d5f 0x191c1998eaf11a3) (w 0x3ace6a586f49d63 0x1ce40ba81891d61 0x2c6641c8b191d5a 0x88c0d4859d1d05)) (q (w 0x18fc31e82390bde 0x3a641978921162e 0xcc0954e838c8e 0x31406083d31d33) (w 0xcc419789210286 0x125c24d8b850c8e 0x2d1e5a389da87a7 0x1fa21e9c3d31071)))))) (q (q (q (q (q (w 0x3a640d48eaf1ce6 0x314098832f170a 0xcc449081430182 0x1cd43f34e738c8e) (w 0x3a0c1e98e729d5b 0xf4e0ba87391632 0x2c6652c89210015 0x17042ee842519f5)) (q (w 0x1da44c2807500de 0x1a844438a17049a 0x168c2e74cfb84e2 0x33ec41f843d0522) (w 0x14b430a85e10fb2 0x33ec41f4e738c32 0x20347398d371d3e 0x18542f0829d0fb2))) (q (q (w 0x2d1a67dc6190a5a 0x126c67d4b099612 0x39ce41c8cfb892e 0x10540748b0d1835) (w 0x107453e80050102 0x350444781310286 0x13a43238eaf0666 0x3a474489ee961b)) (q (w 0x34dc74f8e991d56 0x18643e58965161a 0x2c3630a85ef12a6 0x20326a7c21d1a9d) (w 0x12d44794b0d961a 0x5d458688389d07 0x62439c81751ce6 0xf4c4b28b1907a6)))) (q (q (q (w 0x6d448743d391d6 0x13a41e9882a921f 0x2c36274882a87a7 0xc2c183834d0341) (w 0x39ce13888ad06c2 0x1a7c739870f0855 0x178430483ad0de6 0x12c425a84b90c7a)) (q (w 0x27bc44786e710ea 0x1c3e32386a10f3e 0x5d4420849d07f2 0x203439c87cb0fb2) (w 0xf4e1e989390312 0x1ce65388e6b12c5 0x1b9c4508e9306c5 0x183c1bc8b689ce7))) (q (q (w 0x39cc3938787090e 0x36940d581b51076 0x3fc24e82ff1cca 0x21043f3880d0f96) (w 0x1c3e38787d88e4f 0x20e25b4c6471a65 0xd4430243d387a6 0x13a41e9882a9a67)) (q (w 0x69c11c8b1a87a7 0x24841114b1b8c8e 0x2b92732c647065e 0x108c4474ae58c8e) (w 0x3a4e1e984ea9d13 0x191c7334eaf88f6 0x3ac63238d2e9ccf 0x22b2537ca6f0d25))))) (q (q (q (q (w 0x191c1388423029e 0x3ade730816e9d6b 0x69c75cc6471639 0x124465f839e9d77) (w 0x50c00389bf011a 0x3aec02b8235046e 0x32fe30c81890c8e 0x170475ec2711879)) (q (w 0x1cf438486730806 0x20fc2118b1f0e6e 0x26fc24883791afe 0x150c75d80570286) (w 0x6240ba8647197e 0x1c263ec86190a5a 0x1cf6211873f163d 0x248439fc1a70571))) (q (q (w 0x62438481070286 0x23a42758c7b1072 0x1cf2384c3d30312 0x32fe41f89bf84e2) (w 0x203275dc47912a5 0x41c39f4cbf997e 0xa442e7809b0256 0x1f640ba8d7f197e)) (q (w 0x185475d86190a5a 0x13ac63d88390312 0x2404733818911d2 0x5ba04dc3d30e12) (w 0xd4442f47099142 0x197c3b0473f8fa6 0x3b061cf84909d7f 0x50c0038107019a)))) (q (q (q (w 0x3b1655e81a89d87 0x153c2a18c911d86 0x18542968cbf0aa2 0x31ec6bf86470c32) (w 0x62441c88e909d6 0x1f641e981750136 0x3ec20f86ea8137 0x5c427a8133026a)) (q (w 0x12a443488e302de 0x324636e86e5094a 0x1ec4f884bb144e 0x20dc41a89110f92) (w 0x1f96405881b0fca 0xbfc5138c9113e1 0x244603d88410f96 0x24443e08d330fe1))) (q (q (w 0x31ec6bf880d1086 0x25c23f2c8e90fca 0x1f9442687cd18f6 0xf4c0ba809b0312) (w 0x2aba04dc7d91d5e 0x19e436e47e59606 0xb7435c8da68cf3 0x367c3a180f501f6)) (q (w 0x29ba474c42309ea 0x53431f816f0afe 0xbec1b088e90962 0x191c75a814f05ee) (w 0x53e138842300f6 0x3a62474cb1b16d1 0x50c0d481070182 0x191c46889210662))))))) (q (q (q (q (q (q (w 0x23a431f40c1970a 0x186429689bf0962 0x110c26948d18c8e 0xa442f784d38b9e) (w 0x191c7588b430b46 0x20fc468880c91d3 0x35fc060c0c111d2 0x23460c4817509d6)) (q (w 0x2ccc5c288e90351 0x234432e8659102a 0xd8a468c8390312 0xf7a33cc6470cf2) (w 0x13cc6a583df883e 0x238c0b78a1509ea 0x244636e86e510d2 0x12d625c84b50de9))) (q (q (w 0xf7e27a83df09e5 0x3ad417f814f0fa9 0x11d4269414f8fce 0x191c5a185a31d62) (w 0x358422189a689a7 0x191c2cb8e190c7e 0x134e14884d292e3 0x88c1998bd70285)) (q (w 0xd241af49a78c8e 0x26fe32f89110cce 0x18f421084a91a3d 0x26fc33584b1096a) (w 0x3ec4d3803b0c8e 0x399414e890701ea 0x9a4135826f12e2 0x1f2c42082ff0cf2)))) (q (q (q (w 0x1f9c26987d900f6 0x20343ec814f107e 0x35fc41c814f9272 0x26c0c488d109d6) (w 0x26e1e981750fb2 0x2cac468c523191d 0x3aec095803103a6 0x186430a82f303da)) (q (w 0x6247498d2b021a 0xbca483c09b12ca 0x28541ef497197b6 0xc2c126866d0e86) (w 0x1ec1a4834d0cf2 0x21ec00b8252849b 0xd8446e86dd1222 0x12d2126c07b049a))) (q (q (w 0x21a43368737142a 0x53433c816f0616 0xd2603d8349069a 0x4d400b866b0969) (w 0x5bc1298a150166 0x1b94434887b11c6 0xd241b088dd0dba 0x6ac12a434980f6)) (q (w 0x34cc42143df83ee 0xd446ba46e58f96 0x1b9442687cd10f7 0x244663d89391082) (w 0xbcc6cb81ed167d 0x20fc26982ef1a6e 0x1f2c126826904e2 0xe7c2398490849b))))) (q (q (q (q (w 0x1744224812b06ee 0x286c1798d7303da 0x16841778d370066 0x9a4138883f1d62) (w 0x12c432387cb0692 0x210441c810d049a 0x5d44888d7f0fb2 0x3a4c483893907a6)) (q (w 0x26e40681890136 0x3fc126c13714f9 0x19743fd87e70f96 0x6241a4c82b1072) (w 0x29f21e9c09b02ea 0x1f62483cc29185e 0xf4c40647278e4e 0x2446074897087a7))) (q (q (w 0x1fea49cc9630d42 0x38bc50549a78136 0xd8436e88690da6 0x288a369c137067a) (w 0x27f474f8a37053a 0x9a41388bf1107e 0xcf409b86d30fb2 0x5d40c486d38f96)) (q (w 0xf4e27589a707a6 0x21024dfc07b1271 0x62463386e58dca 0x29dc3e54a1b82ea) (w 0x20f41008b86944f 0xcf409b85cf0b2e 0x9a43e58bf1107e 0x6245138a6f84e2)))) (q (q (q (w 0x1f640ba89a71436 0x2e921e9c83907a6 0x286e0b789a79bda 0x2f8a1e9c3d309d5) (w 0x2cae730816f0632 0xf4e40688eb07a5 0xbca59fcaa71085 0xc641284b438356)) (q (w 0x2f8e03d8d7e97b7 0x1fec5f18e611b09 0xf4c04d87d902ea 0x26e40688390312) (w 0xcca1e9ce711055 0x4c41efc2f307be 0x60432e8e6c97c7 0x323e5b481a897e3))) (q (q (w 0x2c6e6478b1b0351 0x191c53e88ab1805 0x3692455c1810cba 0x1e3c45586cd06aa) (w 0x30aa647c65d0d42 0x1c7c39a8b95972a 0x13cc3a187371142 0x323e0da8c8e8e3f)) (q (w 0x39cc0ee8ad719cd 0x22ac339834b069e 0x197435086451d56 0x16cc24b849b0302) (w 0x1f9c2ff87d904e2 0x2c0441f4c919086 0x323c41d8c91197f 0x1f6403a806f0e3e)))))) (q (q (q (q (q (w 0x604189814b0fce 0x383a647c8430cba 0x1b3434280b9048e 0x1a8453e88ab0d72) (w 0x1d418981810cba 0xf4c0da8ce780de 0x347e0a587e70fb2 0x2ec21286f90911)) (q (w 0x29f457987230d0a 0x52c0c0865d0f3e 0x29546e081a88df3 0x290437c883f087a) (w 0x323c5c28d1f1076 0x1bc38f849b092e 0x19743ec806d00ea 0x1f9c0a583130302))) (q (q (w 0x25d417346f987a6 0x1a44338864704aa 0x6045af869311fe 0xbdc5bc86f48e3f) (w 0x22b421288dd04a2 0x32fc0c0865d04e2 0x1c7c0d681b51076 0x13cc27a849b092e)) (q (w 0x21a447f86dd0e6e 0x1f6437c8b5f0d26 0xf4c3f381810cba 0x1c7e2778e4c8df3) (w 0x339a46ecb1b0c7d 0x258c3f381b50296 0x23724bac1810cba 0x191c6488b851482)))) (q (q (q (w 0x1c8c5ca48dd9076 0x237458dc79f14fa 0x60432e807500de 0x1f643f3814b0626) (w 0x12c40c0865d12c6 0x20ec65f87d912ea 0x1f641e986f912ea 0x23761488e2a8df3)) (q (w 0x369237cc6f91055 0x1b3407f88ab1cf2 0x199a455c65d0d42 0x6b43cc82f7069a) (w 0x197c4558e6b1ce6 0x1a8453e81331b72 0x1bc03a81810cba 0xe9c1c448ab81fe))) (q (q (w 0x1f6445587ca8713 0x26c37c8bf10fce 0x2c6a37cc82b0fce 0x60432e8841093a) (w 0x22ae07f814b0626 0x22aa4bac1f10151 0x258c3ec807500de 0x1f9c0c0865d01fe)) (q (w 0x1ce45c448ab8df2 0x1ce60c0865d0d42 0x1c9a455c8ab1055 0x22ac41581810cba) (w 0x191c45446f98df2 0x1be637c84ea8e4f 0xac464681cf11e1 0x29f407482ef05e6))))) (q (q (q (q (w 0x4c418981810cba 0x210c1a7869c9153 0x300c0ee830f0da2 0x22b419982c703ee) (w 0x191c35087990dce 0x9c416b81810cba 0x23746ac430f907e 0x29f421e8e9f01d2)) (q (w 0x60432e81311152 0x237469b83309153 0x22a4187843d1d3e 0x1b42ff811d0c8e) (w 0xc4084812c861f 0xc3e18787d89153 0x22ae0c081311d6d 0x258c35c80e907bd))) (q (q (w 0x60432e86470d42 0xc3e3ec830f1156 0x2aba1efc96511d9 0x6a2455c1ef086e) (w 0x22ac21e8e9f11ba 0x17c040821302c2 0xcc419982b10016 0x191c18788a907be)) (q (w 0x3a04421430f92ca 0x1be41878c670cba 0x33ec45d43df8136 0x7ba455c9ef14fa) (w 0x18fc43f841d1b82 0x221c33987370e3e 0x16cc32e86470c8a 0x1c7e25887d904e2)))) (q (q (q (w 0x4c40c0865d1156 0x25940a1804b0102 0x237674f81a890ff 0x12c458b883f11d2) (w 0x4c4455887f11d3 0x21fe0c0865d0136 0x191c4f78cfb0661 0x349a455c1810cba)) (q (w 0x18fc38f8e67009a 0x191c49c806d0666 0x1f6413881810cba 0x22aa38fc8ab0962) (w 0x21fc04d871f11d2 0x191c10983328e3f 0xf7c38f882a90ff 0xc3e37c809b061e))) (q (q (w 0x42404281cf1891 0x34dc51b43df8062 0x22ae3238b2e8e3f 0x23c4474c0310259) (w 0x60432e8a7d01d2 0x582476c3130262 0x84c0054b1b80ca 0x24ba597c6470666)) (q (w 0x204051841d1b86 0x6a4019800b00be 0x22ac4b288a9165e 0x60432e88870e6e) (w 0x3482454c8ed1056 0x197437248ed800a 0x15da372c18118ce 0x22a4372492f842a)))))))) (q (q (q (q (q (q (q (w 0x1b9604d86f9061e 0x1c3a597cd3711c1 0x19743e58841093a 0x1b94454882b0302) (w 0xc3e37c809b061e 0x191c19982130351 0xc3c27546e59156 0x1be65368dce861f)) (q (w 0x4ba387c2d10351 0xfe427548a99d76 0x522187c30f1157 0xfda5bcc005000e) (w 0xddc65884311b82 0xd407080d702aa 0x242c032812d0252 0x35c094415596f2))) (q (q (w 0x242c0aa80810292 0x2cd40d4415596f2 0x5565bc890b02aa 0x197409883d314f9) (w 0x334c30a490b8302 0x2a5bcccd7006a 0x38426883e500ba 0xc411a815b02c2)) (q (w 0x2f4c03280a3014e 0x2e2406b815a9713 0x38dc0ae4b8980ca 0x2fc60708376972b) (w 0x107421b8431172a 0x1940c0865d1712 0x36d460f815e9713 0x7be5e981ee972b)))) (q (q (q (w 0x2c04289750c31 0x6a401981ef00be 0x2f4e06b8b9492eb 0x38444f8e9f12e9) (w 0x2e245e981a9172a 0x19c5bc49758136 0x25d45cac0df02b6 0x4e41a149758136)) (q (w 0x9ac137807500de 0xcfc4b18a7d1472 0x1f8c41480ff154e 0x1f6448589750fee) (w 0xc3c41581810cba 0x2de4267863c8687 0x554485c6470be2 0x28c011811a82ab))) (q (q (w 0x10dc5578035025a 0x56c0b080d7155e 0x15540d4411b80ca 0x17bc5e9c37712eb) (w 0x7ba624c6190c2a 0x572624cc4900ce 0xcc0974c8f80ce 0x312662480d70352)) (q (w 0x10c4648c89706ed 0x23746244cbf886e 0x55408d890b197e 0xc3c04d834309d6) (w 0x32c45c411b9156 0xecc5f8816482ab 0x2a0c0944343882a 0x22ae21b837701c2))))) (q (q (q (q (w 0x22ac1a1847509a1 0x1fea1a1c6190c2a 0x10c40538269167e 0x1440c0865d0686) (w 0x5540a48cb10096 0x46c187809b0262 0x38423a815e82ab 0x186430a897506ee)) (q (w 0x35c6da434396f2 0x3a7c5ca81a889a3 0x10c403384d103de 0x5545c4834306ea) (w 0x4b20aac4eb0136 0x2ac41dd8a3705d2 0x186430a85ef06ee 0x191c2678c1083df))) (q (q (w 0xd0c0f78cc68687 0x331a0f7c1a70346 0x242c0d4861903da 0x134606f815e899f) (w 0x26c0aa81ef099d 0xd2208dc11b061e 0x556187811b0302 0x60432e86d30ff5)) (q (w 0xc3c08d815509d6 0x91c4bd8e0e8237 0x1b3403a806f0492 0x1a844b18a7d0d72) (w 0x9ac07f81810cba 0xbfc39c415584de 0x1f7c40280ff03df 0x197453888408693)))) (q (q (q (w 0xd243f381550302 0x209a0aac82b0fb2 0x60432e8c2903de 0xd260c08b3e83df) (w 0x221c29687811769 0x1974421883f1b3a 0xd241348271093a 0x21621a4c7fb1082)) (q (w 0x118c5a944cf8fba 0x109c5d7872f0dfa 0x228c1ed87250dce 0x27bc5e586a1111e) (w 0x230c24e81810cba 0x1b4e31282d70302 0x1c0c10083c30acd 0x24e434d883d00de))) (q (q (w 0x38ec31f830b0b2e 0xf6c19d833906c6 0x1e6425886e70ebe 0x27bc3508645111e) (w 0x18940c0865d0c8e 0x289c0a586d3107e 0x6043ec865d07f2 0x1cb426046d3893a)) (q (w 0x183c164846b175a 0x223c3c083db0c12 0x367429689ef110e 0x9c4537883f0296) (w 0x197431286d304d2 0x210424e81810fb2 0x20ac3ec83490ff6 0x46e187811b02aa)))))) (q (q (q (q (q (w 0x5560c0865d1655 0x35fc08dc11b09d5 0x5bc0988726861f 0x2f2c35086750d72) (w 0x1f6403d81810cba 0x6d41d2838a8693 0x11c12a84050802 0xccc34286fd03ee)) (q (w 0x11ec323835114da 0x1a121c5c1310626 0xb7425d8e0f008a 0xe2c51c878f05b6) (w 0x1b3407a80fb02de 0x258c33a870d0d72 0x60432e8bcb0d42 0x100216dc07b0626))) (q (q (w 0x6d4023883b1652 0x7dc0a582550d0a 0xc4c32383330182 0x210c0b781310fce) (w 0x1c3435c80f501f6 0x1a844b182db0cea 0x19743f3883f1796 0x1f6403d811b0302)) (q (w 0xd24137827104d2 0x74a060c7d9061e 0x7b400f847911a2 0x186430a812d0252) (w 0x30408682f312ca 0x306420811b0136 0x2be32380af09a5 0x1ec0c0865d0cf1)))) (q (q (q (w 0x31c44d942db85fe 0x6d4342883b0076 0x2bc0a782550296 0xe2c199884303ee) (w 0x1c3435c816f0262 0x1a8407a80fb0cea 0x191c51c81ef1796 0xc4c27481810cba)) (q (w 0x20fc3f387d900f6 0xb6c134826f04e2 0x1f646bf87e705fe 0x2be08d80c10bfe) (w 0x952060c67f0205 0x2f8c0b74103921a 0x2f2c35086750d72 0x1ec0c0865d0c8e))) (q (q (w 0x35fc05787d9021a 0x3ec50d40af8236 0x2f2c61481550cea 0xce403d81810cba) (w 0x351c6bf87fb0fb2 0x1f9c3fd865d0fb2 0x7c60b8490829f 0xbcc0968c5d03da)) (q (w 0x43430c8d2b0c2a 0x4a20a7c841029e 0x26c0a741ef81be 0x391204dc0af0236) (w 0x19d45d2816f0632 0x60432e8bcb02aa 0x53e6bf833900f6 0x101420183d50789))))) (q (q (q (q (w 0x37b409d82010032 0x2e940b786ff1c8a 0x1e6418386750e1a 0x197451c8c291796) (w 0x35fc0a7807b0302 0x2bc04d87d90ff6 0x6a204dc8390236 0x9c453840af846a)) (q (w 0x196c71e411b8cae 0x5563238bc6829f 0x197417f849d0c1d 0xc3e4da861885b7) (w 0xc6641185811049 0x209a1a4ce550fa9 0x29da1c5c7e305fe 0x1e420c2c65d030a))) (q (q (w 0x26c40641eb83d6 0x134e36783108137 0x150233cc1ab189d 0x113c3754541951e) (w 0xefc21081b70cff 0x2be444884830782 0xe0424e8da3184e 0x1e7c39186450e16)) (q (w 0x1b4e0bd87c48d9f 0xd9a37fc98704a5 0x26e04d8703832a 0x20fa393c1b519d5) (w 0x33ac41e472d8cb2 0x1ec0bd8d848e73 0x1e3e3fd881d0f96 0x69c63e47919142)))) (q (q (q (w 0x228e07f87e28fbb 0x22ae32c864f10bd 0x2b0245cc07b04a1 0x1ec3fb48c3832a) (w 0x237603d8c2e91a3 0x282a34bc6971b09 0x26bc41f490b82f6 0x19cc39b84f50962)) (q (w 0x2436323869310d2 0x24e60d28d0f06c9 0x20f24bac1e906c9 0x24840a14987917e) (w 0x7c430c49af8662 0x1eb24dac3651367 0x1fea50dc18102fe 0x1eca126c7cb049a))) (q (q (w 0x20ac1268a2781e2 0x248469182ee849b 0x191c1b28d550662 0x90c04d824d1243) (w 0x9362768b6709d2 0x28e60bf817b0f4d 0x90c04d8b67049a 0x220a126c80d09da)) (q (w 0x2822441cea70846 0x1eac03d8423026e 0x28263d387bb0f5e 0x209a537c4ed09d5) (w 0x1d0a53bc7af095a 0x108c41f47918f22 0x35fc3c7890d1507 0x361c1b2892104d2))))))) (q (q (q (q (q (q (w 0x90c04d8a3914de 0x12b4402490d89da 0x20345b3890c94df 0x12b4430424d849a) (w 0x29bc3d5490d8f7e 0x2a3e6bf881a94df 0x20a23c7cb0d0f1d 0x1f4a560c7c70976)) (q (w 0x220c586c85f0976 0x220e2798a091582 0x26c44189bf196d 0x220e23d84ed0486) (w 0x200c0d480d30fa5 0x2c7c347885f1862 0x220c633878f151e 0x31ec4f3882a81a7))) (q (q (w 0x26c06984e90f66 0x9a444684ed0486 0x5d45b38d87051a 0x34e49c836706ca) (w 0xd9c069818f1241 0x1e3e149836481a7 0x21ca441cd731c59 0x13cc27a8a770846)) (q (w 0xc64414488d89da 0x934069880c9243 0x9360ed81be81a7 0x56c0b0847701c9) (w 0x26fe0c78dbe9273 0x1e7c4b187231165 0x5fc459c88f083a 0x3c4614881d01e2)))) (q (q (q (w 0x127c1a980d302fe 0x28260d38d3093cf 0x2072547c5971a15 0x2cae0bf8b299852) (w 0x5b259fc9a11a35 0xd9246ec17111ba 0x1e444464b53851a 0x5fc483479198f6)) (q (w 0x2043c24b7996ce 0x35bc5bc800b0796 0x90c51b89e71056 0xd4c069864896f3) (w 0xa45bc8b898c46 0x18525bcc0e905da 0x2ebe15d8b9585a2 0x29da5dacb79018e))) (q (q (w 0x2f1e0bf811d1852 0x2c325e5cb67120d 0x2f1c56084f70846 0x23744348737111a) (w 0x2a46ec17f023a 0x63c46e84170796 0x44414c809f0126 0x279c1a980d31056)) (q (w 0xd9c1b28bb501d2 0x23765c48b79018e 0x1f22560cb9505dd 0x125441b87f9007a) (w 0xaec29189bf019e 0x38b456086190352 0xbbc14e82f31b0e 0x300a4dfc35301a6))))) (q (q (q (q (w 0x2b063fc88310402 0x1e42586c8dd05e5 0x1e462768367031e 0x1e425bccb530351) (w 0x279c46e89bf1b0e 0x20ac603811d02fe 0x279c46e835301a6 0x20cc6f3882e8f23)) (q (w 0x217a5c4c835196a 0x1ec4984b9593da 0xb42498b889263 0x90c586879103a6) (w 0x26fc1a980d309da 0x4740bf89e711ba 0x80442d47919b0e 0xf2c5a448dd900e))) (q (q (w 0xe541c98894937f 0x109c25386f4961b 0xb45fc4b49884a 0x341a5c4ca3f05e6) (w 0x1e3c3c84bb5834a 0x13b45678a9c8f23 0x302438f4a9d82fe 0x1ec21188848e3f)) (q (w 0xd92442c8331036 0x1ec40e4acf9aaa 0x22845f1c171178f 0x2d9c63d84f30e86) (w 0xbba5f8c4ed01d2 0x11c430a4bf9959e 0x10c41bb8a53182f 0x22840b8806d0832)))) (q (q (q (w 0x2d9c63d84f30e86 0x2fc41c7882b072a 0x2afc2898bf901d2 0xe3e1a980d309da) (w 0x1e445fc817f17e1 0x2fc6586882a8863 0xe3c2188abf0a26 0x279c0bf835301a6)) (q (w 0x28da1c7ca9d0f22 0x26740054431959e 0x2c124ceccdd042a 0xac430c855706e6) (w 0x10c2582ca37153b 0x1e3c3c8838f0486 0x2c0408e86d4871f 0x11c3754431871e))) (q (q (w 0x101420183d517f3 0x3b40b7849306f2 0x3a5c03d80e901d6 0x12ac253817f14ee) (w 0x12b408e84ed196a 0x90c218871e8807 0x148c55c44318f22 0x34dc0d482ed0be6)) (q (w 0x20ac5a986150c32 0x47436a835301a6 0x1c7e4f3838f0f22 0xe5452984711571) (w 0x30025a9c6151056 0x91c28f85bf084a 0x14342c085650496 0x267410e8c249803)))))) (q (q (q (q (q (w 0x1d460088590c42 0x44408789630016 0x221c3b4885d01d2 0x1e7c3a78a170eba) (w 0x18844ce4c0187f2 0x34dc2ef850d10b2 0x28fc1cb82ef053a 0x30042478493089a)) (q (w 0x19d438689850806 0x32d443788af142e 0x1c7c2888b05121a 0x34c27682430862) (w 0x1e440bf811d06a6 0xe3c25684ab094e 0x1c7e4cb843193ce 0x353a4ceca410da9))) (q (q (w 0x2c44888590c42 0x28fc1bc83970356 0x3004247849305e6 0x22bc33a870d0806) (w 0x26d44868cb510de 0x10c438f899d0a22 0xe3c25384ab095a 0xd4c06984ed0f22)) (q (w 0xe3e4f3817f023a 0x942201c88712ed 0x1ae43548255049a 0x13dc1e087430cd2) (w 0x80403d84231262 0x20c440d80eb01da 0x5fc41988850ff2 0x10c62978402849b)))) (q (q (q (w 0x2caa27bc0e91795 0x225c22d46a981d2 0x2fc4415810f14a6 0x34c324861d0a26) (w 0xe3c4f386a906a6 0x317430a46a99b0e 0x148c5888b788e3f 0xbbc5da871f092a)) (q (w 0x3a2440d449585e6 0x11bc320471f9066 0x319422d81a70b5a 0x1d0e0678c5d0576) (w 0x1aa43c8c2ef091e 0x34c1c78b31049a 0x279c6c3851506a6 0x1254415424d85ae))) (q (q (w 0x301c5438ac0892b 0x93459882f30356 0x34c1c789e70d52 0x1ad465b424d86a6) (w 0x148c1b28ab904d2 0x125466380e90356 0x186430a85f10bde 0x5c4711816e892b)) (q (w 0x1adc1df86750dea 0xd9413488bf11ce 0x133c42c807b0846 0x12544398a6f14ee) (w 0x2cc40bf811d09da 0x12b425584a70486 0x2d4c5868cb4892b 0x93424a8b310a26))))) (q (q (q (q (w 0x4741a980d309da 0x9366c3838f13ce 0x28fc71989ab0575 0x187427b82ef091e) (w 0x1e4224ac35301a6 0x34c24a8b2901d2 0xaea24ac71f06a6 0x7b40e98a37000e)) (q (w 0x186430a85f1198e 0x3a43868a5689ef 0x1ec6148423115e 0x13b44398cb514ee) (w 0x34c121849509ee 0x279c0bf811d06a6 0x12561268d87071e 0x1f0a354c24309ed))) (q (q (w 0x11ac37a8b9f1a96 0x20fc41d84271126 0x258c5b380751082 0x223c4f783db14fa) (w 0x27244ba81d28d6b 0x3a417782f30e86 0x34c598882b0d6a 0x5fc354824306a6)) (q (w 0x258c03a8b9e8d53 0x113424780e914fa 0x1bcc37a877b058a 0x2614654856907b2) (w 0x216450b850d0eba 0x32d4537886f099e 0x12ac25684f71662 0x34c27686a9094e)))) (q (q (q (w 0x18940bf811d06a6 0x279c12684950486 0x247a126cd87071e 0x934162c35301a6) (w 0x151c3cd424d871e 0xa560d18295071f 0x1902136c26d0341 0x9343d944958bc2)) (q (w 0x1aa608289ea89ef 0x123c094847312a5 0x331a35ac10d1a56 0xb40e946b7991a) (w 0xf4545890a8e3f 0x19d45b38a390f4e 0x9343d587bf115e 0x34ec610403d8e06))) (q (q (w 0x27fc27b474390ae 0x1e4650587ca8ef7 0x28943fcc2011079 0x3a40b582ef053a) (w 0x19d43bd8d850f22 0x34c01e8b31115e 0xf668b87fb06a6 0x1e9c25d8aa30f39)) (q (w 0x361c3dd858116ce 0xd4c0698abf0f72 0x1ef412687bf007a 0x1ad2126c703049a) (w 0x27bc24e882b032a 0x31ec1a980d3049a 0x93627b89ff09da 0x149a27bc05f1b85)))))))))) (q (q (q (q (q (q (w 0x93235ac1c703e2 0xf601e82c51a2e 0xe2126c49f0f65 0xb1605080a70772) (w 0x349a1dcc1f31a49 0x135c04d477b847e 0x1a2616b86888137 0x309a40dc14110fd)) (q (w 0x31c635486f89be 0x21fe26f8da290e7 0x2b9a442c65b1159 0x136c50a48ad8c9a) (w 0x242e3298c9891cf 0x37e2498c61d151d 0xdcc36b49758312 0x25de0c48dfe8daf))) (q (q (w 0xcca26fc4df1d4d 0x19543c1499d8c42 0x272626d8d9e8f07 0x14fa262c4e70989) (w 0x138c614419f833e 0x279e2748b0c8a7f 0x1cf2473c65511cd 0x195c538473d8cb2)) (q (w 0x295e3268a60942b 0xdf2530c29115f9 0x1d0c428437d89b6 0x34ec4e844db90ba) (w 0x1d0e3dd885d1066 0x6a24e8c90b107d 0x8d41114a6f8472 0x29de2c0884694e3)))) (q (q (q (w 0x1fea545c03d1071 0x66c5454a8f957e 0x100c4f68d049517 0x2a2e54583669583) (w 0x1f62573c1771415 0xadc00542818502 0x2b065608b9495fb 0x1f64582c28706c9)) (q (w 0x340a545ca8b161b 0xc5b64b118396 0x20bc25187b69653 0x2d4e09b89e89657) (w 0x1f625b6cb110fb1 0x24a43ec4b79990a 0x2f2e679895a972b 0x2fc63ec828906d5))) (q (q (w 0x3006426849d106d 0x105a603c1770f99 0x391a612cbfd04b2 0x2a543d24c27834a) (w 0x2a5609b831e8f4b 0x27444204347868e 0x23e431f49d19076 0x312664b82609853)) (q (w 0x2122556caad070d 0x319642e8833093a 0x147a635c5e71195 0x11341bc85df1396) (w 0x1b52638c48f0926 0xadc6b74c97821a 0x32c60e08cc29933 0x29e265bc07f1bb5))))) (q (q (q (q (w 0x3af412a4cbf861a 0x10747374cd7849e 0x105c11e876a99cf 0xf2c044826317fa) (w 0x2eb43cc4cf38436 0x27bc6e78dc514da 0x341e4b2800a99f7 0x25342f189cb0bb9)) (q (w 0x248c1098b2e9397 0x342e57e8330965f 0x1eca367c07b0d9d 0xf2c20b4d0f861a) (w 0x6044064d1b8102 0x1e64119890a9a3f 0x11ac37a8b5d0cda 0x10c4449830b060e))) (q (q (w 0x109c41d88870ed2 0x34866c889ef084a 0xde441d8b431299 0x12744158c970926) (w 0x20343cf874f1a42 0x32640054c979516 0x348e0c4815a9a43 0x349610c82b7066d)) (q (w 0x2022369c1810da5 0x6044084d278302 0x325c5458d1e9a63 0x34ce30f8b92992f) (w 0x20fa6a3c0350145 0x253a64bc841192e 0x11e40b14d4f8a66 0x188410e83329b2f)))) (q (q (q (w 0x19ac1d184b49b3f 0x299c07e80f70742 0x1f64367881d1166 0x107430f8d330b42) (w 0x27bc6c888430962 0x367c3e5883d1432 0x127441d803b192e 0xe8c54044b59056)) (q (w 0x5bc03684170856 0x3dc33586850e2a 0x1b3c40e88b301fa 0x22bc33a803b0b66) (w 0x20ec28689ef15aa 0x107450b875d107a 0x1686415849d1b22 0x176429a80bd1705))) (q (q (w 0x12cc2f186090bb6 0x1f6469988431742 0x1dd43ae8ad50b42 0x285c4f786dd0f02) (w 0x20f4443850d0f3e 0x127441d831305ae 0x12d40a58adf1056 0x12d664b8a8b101a)) (q (w 0x1dfa2d0c05b16b1 0x1b3e20c8417071a 0x31c2540c07f16e9 0x20ec40e853f01d2) (w 0x10f448f86ce96b3 0x20f42868b590102 0x1dd43a78c971b3e 0x12d625a883b0f3e)))))) (q (q (q (w 0x210c3e58c7b10f5 0x176c14e832c8d9f 0x21ee2f1879f0eea 0x21ec2868abf1079) (w 0x1f6410b8d331086 0x2a25ac83b096a 0x204a43dc6211a4a 0x33ea5acc8111122)) (q (w 0x2e84304830b0a6a 0x1e7c43a85e313da 0x210a67dc8870dba 0x127467d8d2591c2) (w 0xadc3ec8d211056 0x203425a800b1076 0x14d45c14d219516 0x2e8425986090bb6))) (q (w 0x27bc56a8d250bc6 0xadc056831305ae 0x1e7c3ba88750a1a 0x285c3ae88870dba) (w 0xb839076 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(27,116561924137097),(30,7121267441558950232111),(77,123160269013145),(87,98967926169768),(96,118477903405421912725274630),(105,67404366528360639111888943),(109,64383048328715367900954771),(115,7822230223157177032840),(129,4722789847075960176654),(139,117659959230615),(140,13577312604388663763017),(141,36574175430877293685628960),(162,12483526811),(163,123709286916303),(167,4169387534761486311456),(168,279803768429039432424491483185),(170,8670987650768647307402),(194,3579091724402713559069),(195,11806461196059701379097),(197,106114684526745),(207,911232676960712175905661231149),(208,222104838832168),(215,31131758528153741401669642),(216,13208413748962376736809),(245,126455515504777),(247,815239504021627030),(250,1044931881915957401),(294,83569393999959),(301,100067437764751),(310,14905478146905801613352),(315,4132304886632685076520),(317,12953444525),(320,106114751733806),(327,132504104632497),(330,9298244509318174482601),(335,316950432457173936011221524522),(339,2029376059480614297610),(354,53198934889711962890010758),(365,113643491624268673533354039),(391,1612425562709311558),(396,8855491110951476633678),(417,1139533315029967005),(419,1414199006430904349),(420,9150404801458388541468),(439,220457719136328),(445,38689205287875036433350678),(446,8276050094276458852956317082550282),(452,12027736552154121953286),(453,9150512902143969075257),(455,76171219020334484220641449),(456,8892330556458223648903),(457,127008492937417),(476,128103306305670),(489,14362787863),(495,1040445325658235015),(503,53199082463666751589662856),(505,995408229403050120),(513,4722911475605470642232),(521,968388282987135111),(536,38690090848697360352739384),(538,76171219020329538498928782),(543,132506252378321),(544,15101231313),(566,1049465169229701263),(586,139104060407925),(602,22655840266528642496075504494181639510097530699808),(607,3542193743102168596508),(610,1013431426086076573),(615,9150639005139001606187),(616,8117382631936224346265),(617,36270136028414079079350296),(620,29319661219450040407744537),(621,916151800548483178192161341490),(622,112443752373287389384572978),(623,10551929466763308433433),(624,15090724729618744590346),(635,720662262377963613),(668,37783396483989687744757812),(671,576504186167099414),(672,297139463225581012236298698758),(674,132506654941360),(712,33853944816841031007174696),(720,999913480378474635),(739,130307833077937),(745,1085497268139327661),(764,76473708756678421217968300),(770,2596457950850820294415752003813408),(796,1139548161054572653),(802,28455207006),(815,213856219643910),(816,69521425946094037854437510),(817,216055242899462),(818,218254266155014),(819,213308745809960),(820,222652312666118),(821,224851335921670),(822,224853617901608),(823,1878033483897847834),(824,3449143),(825,3481969),(826,3514655),(827,3547451),(828,127008760193063),(831,26297199078447575642226694),(833,3514649),(834,2139948428184489377798),(835,3318043),(836,83568722632727),(837,203426094538802),(838,100617059221639),(842,9150593972441799458873),(843,5755960663430689718286),(844,216057524879400),(845,218256548134952),(846,220455571390504),(847,216059672625224),(848,28992077918),(849,229255959691314),(850,3186983),(852,100617461899411),(853,3186987),(856,3350827),(857,100617059246215),(858,1040455771018895529),(859,76171514195260712253055156),(860,3547439),(861,118211460325511),(863,3186995),(866,3350835),(867,3383607),(868,3121473),(870,3547447),(871,9298167905236172914753),(873,105563586043937),(874,136349643186265),(875,1121528813467541680),(876,13872496542762679066649),(877,136355079839911),(879,3416379),(881,123709823811744),(882,8228090130621367795851),(883,3547457),(884,4722789852024635015190),(885,3099395317538511470598),(886,3187043),(887,218258695880776),(888,3187015),(889,222656742391880),(890,224306009833544),(891,3219805),(892,37782510950181813489213480),(893,3318087),(895,91282791774511895117348878),(896,3219787),(897,1581209),(898,3318091),(900,1950110317845626894),(901,3481935),(902,3514703),(903,134702188298408),(904,3542153209056389070920),(905,3285329),(907,3187027),(909,3318099),(911,1035937327380496551),(912,188574029463602),(913,3449175),(914,3514711),(915,13208350699117684908079),(918,16107184225),(919,4575211411229903487004),(920,11806479192865622130736),(922,1288077325875019802),(924,1612417316439253030),(925,299616552193190518950048956448),(926,34155991763780352463994912),(927,9298239962829606625341),(928,576509136654090295),(929,7626810007715084128178996790558776),(930,8302003220902328230038),(931,1000367381845491118793814278184),(933,316946806196426614562297086022),(935,3449191),(936,3481959),(942,3416427),(943,3481963),(947,1824024375511933004),(949,1135039063399211180),(950,96218677321870),(951,12322934001327489499150),(952,3383667),(953,4280113056093288677446),(954,3449203),(957,130302598029450),(959,623996742093032377856596467912),(961,299616551934922587820161171488),(962,1040449725315760270),(964,623996742093032377856596476104),(965,309521584107542002496432750657),(967,1581225),(968,10552240223384739512342),(972,4722789856972772868128),(973,9298244509318241452204),(974,4722929496601989464156),(975,28186771550),(976,96718788228419618752167965),(977,1085489020191482032),(978,4237642504136466491769222900821201007961079848),(980,1116992773347090489),(1006,9335178535360402374837),(1010,1139547611097440413),(1020,128646820257835),(1037,1004405532851937419),(1073,100949475365906288218857546),(1074,999912930287362190),(1075,3383655),(1076,3383583),(1077,2629919),(1078,9150621011627119288416),(1079,12322888959833724805134),(1080,4612109392529710120989),(1081,842268799373861011),(1082,3449209),(1083,3088705),(1084,316949224343213728106459562016),(1085,71031291808897980798419078),(1086,12987084341976047943712),(1087,12322888959833657655343),(1088,13872496542763753201752),(1089,5111783786802234149630074586194070),(1090,11806425149669892284448),(1091,27717009502),(1092,3088695),(1093,4722911482202540408888),(1094,58491062446391488167112047417361137696),(1095,4722803383716452892704),(1096,4722848424660931493926),(1097,4464634545523806421080),(1098,9150666051479267770566),(1099,16980582613),(1100,9224457533569333829771),(1101,4612194984016132948048),(1102,38690090848697360352673840),(1103,14228791503),(1104,3547423),(1105,927841584635559959),(1106,1058448728514674830),(1107,11142297321521979711530),(1108,9039710828422380069000),(1109,138554572284001),(1110,13577366650333038387277),(1111,28723642462),(1112,8855139778499468304443),(1113,4503207477876140300955280589717526),(1114,85766269542459),(1115,96719821529817821747806240),(1116,1360130521396797482),(1117,12282380311),(1118,1835103),(1119,11142315338119512449038),(1120,911162559004888571988586995760),(1121,16174817433),(1122,113812808974422),(1123,1013431975842201742),(1124,11437526296992653131814),(1125,36573880323514957748928556),(1126,1053937981860438171),(1127,1288082823433101326),(1128,927843781712404495),(1129,2629947),(1130,1139543212648366288),(1131,132502963167313),(1132,1044962122311065775),(1133,9335178533710799323338),(1134,9298212957725321977899),(1135,132506252337312),(1136,139100771729562),(1137,3514721),(1138,1085491220154228896),(1139,12987052816778052313120),(1140,87971199107207),(1141,15033958529),(1142,10470252679),(1143,102814874558598),(1144,86322065752122),(1145,3099395317540793450536),(1146,139103322103968),(1147,1040449725382910154),(1148,139103322218696),(1149,9335178522163108225184),(1150,139103321718862),(1151,3481903),(1152,122608097312922),(1153,2629943),(1154,2810167),(1155,510087516992149416944947429398),(1156,1292565532339650582),(1157,13577348635934797389872),(1158,9298275989428407902297),(1159,38689426680315922522431502),(1160,15975704552955713871886),(1161,1396148323769171990),(1162,11142045110595588571147),(1163,3416445),(1164,106114953126063),(1165,213310893555784),(1166,1004405532986228875),(1167,16980361403),(1168,9298240005716868702286),(1169,139100771664026),(1170,842269349062525062),(1171,1058448728581857446),(1172,16174817455),(1173,1414163272303042586),(1174,16779059407),(1175,9224435015574619644077),(1176,76473450479738993033724076),(1177,1139547611097473246),(1178,9187528005075795230806),(1179,136355549806721),(1180,54407565547911714012545164),(1181,132504104575136),(1182,15101075609),(1183,1753183),(1184,1040432130981970062),(1185,1134992872366907451),(1186,8486340029205837258813),(1187,842269348726947979),(1188,9298212941231439749181),(1189,8892344067255361183910),(1190,13208413754460270542886),(1191,36269877760486248263516184),(1192,1053965465020031072),(1193,116560246309013),(1194,102816149790859),(1195,932347939015483531),(1196,999917329071653011),(1197,9150670557827942449320),(1198,134702658117778),(1199,1035913683047768091),(1200,1035930179346415643),(1201,576512431497592846),(1202,102816619372691),(1203,8523395675534191083655),(1204,8634076139426088599690),(1205,792727553399939208),(1206,1711436585998450748),(1207,62478746394127924395127306217507848288),(1208,15975704609030874193934),(1209,126456051392551),(1210,123708950945945),(1211,123709957578905),(1212,7674638254519522279560),(1213,17833685210871661313736710),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,13872528070708245995576),(1217,13208332681418425950255),(1218,3416435),(1219,11142887295272188502030),(1220,11142315338119445266446),(1221,9150639008432972570679),(1222,12953428139),(1223,1666400589724663858),(1224,8633913992245169733770),(1225,1396148323836420118),(1226,1116976274834137143),(1227,16174817449),(1228,132505379938511),(1229,626473225859272253133644562488),(1230,129205167014042),(1231,1126029114626760843),(1232,1126029114626662539),(1233,96718788480624496352821280),(1234,1139543212648317098),(1235,19647221518752543628550150),(1236,1139544862318485724),(1237,1139548159443640499),(1238,1121528813870399654),(1239,9224376442387963281554),(1240,38689574254271261716135983),(1241,16711557289),(1242,16711688361),(1243,1135020363916157006),(1244,132506252443855),(1245,14020088508102268911676),(1246,1116998270905163831),(1247,1058467972115906699),(1248,13577366650333239574576),(1249,7084252354570109820987),(1250,8191291231262544814215),(1251,9150670557827942711496),(1252,34155733486838173420224534),(1253,61484056360821860128728594972676866118),(1254,7084387452663326171179),(1255,121510196502728),(1256,13577920662914649129008),(1257,1053968769527603264),(1258,2039913),(1259,14832787602),(1260,1914056233065988110),(1261,1062978719843958971),(1262,12953321521),(1263,9298244509318241820880),(1264,999917324843737223),(1265,123709957972128),(1266,1139544861982654621),(1267,9150666051479267893455),(1268,1288077324331466777),(1269,100617461874835),(1270,563016480183746616),(1271,4722803383716721393696),(1272,11806479192865420607517),(1273,123709958095005),(1274,1135037413930541228),(1275,13873055053439984148568),(1276,13356005721448725102666),(1277,109412682498185),(1278,1121528813870252208),(1279,12953297049),(1280,132505110650929),(1281,7626978365443625745080110658355225),(1282,8523206506205483950226),(1283,1126034609567867050),(1284,1139548161323180205),(1285,10551960980964577091606),(1286,999913480378343563),(1287,9335178530411660304589),(1288,13577312604388730871887),(1289,1085494518957400233),(1290,4464535439940503601184),(1291,27918336094),(1292,38690238350587407785787421),(1293,105563317608481),(1294,15200693646216236204092),(1295,1139534414675976345),(1296,8634116676221453066444),(1297,4722789854223926706202),(1298,4722789853673566847002),(1299,10201260055),(1300,13577744960948678787176),(1301,8486502191235264528584),(1302,436899747295928345),(1303,999913480378728583),(1304,1085491219147604103),(1305,1950088878576943126),(1306,569519823360496332880223518854),(1307,1035928531555958952),(1308,85772108308513),(1309,130307229204685),(1310,13208413754460270772294),(1311,14161469587),(1312,16711999657),(1313,8560329705974331457736),(1314,1040455772629557383),(1315,136905574195431),(1316,118211594076231),(1317,1080992019110232231),(1318,891425031574052344718489616454),(1319,1396163716999209010),(1320,9224435015574619799756),(1321,127008023134415),(1322,1121528814205984976),(1323,4612194984015461744688),(1324,12282380423),(1325,123709823836368),(1326,999917329071677587),(1327,123709958037661),(1328,136905372631213),(1329,76473708761179823231574216),(1330,76171182131347189529133243),(1331,8634076139976448901318),(1332,9298244509318241714380),(1333,846851936088311591789258203212),(1334,1842040971433844776),(1335,130304208887976),(1336,1053939631262097546),(1337,1085491220154384541),(1338,1053937981860438159),(1339,8634085101539662078048),(1340,299615645461891771489036132384),(1341,264944558653512676857186967592),(1342,576512431497625622),(1343,38690238436166247341867100),(1344,132502896590987),(1345,131947905556559),(1346,76171551088751611135893706),(1347,1581105),(1348,792727003308638254),(1349,106115154051166),(1350,203426093613138),(1351,15772401722),(1352,76473782548158868056817868),(1353,33853797224871843798024232),(1354,1414163272303001629),(1355,203421664575586),(1356,990879889489035291),(1357,9335178538107839021256),(1358,623997044287575755326783643816),(1359,75264524642109967228846280),(1360,122060219768855),(1361,2039925),(1362,14020646962703608021052),(1363,4612109392530448449568),(1364,9224435015574619922637),(1365,6775131975356348764950071230414920),(1366,25994783138088232987738118),(1367,139103053611165),(1368,16711999689),(1369,37480832969660159670714408),(1370,113652604392412726822567977),(1371,114852675792886373922201692),(1372,122060220825798),(1373,1085494518957547718),(1374,1126034609567867034),(1375,15772401851),(1376,5111781310923741751129993231663160),(1377,132506990485703),(1378,132506990485680),(1379,999917328065290393),(1380,12322848430735546228806),(1381,1012735900909727103666564030482),(1382,1378133375638200343),(1383,106115422937267),(1384,827043686533885356516693344326),(1385,7674768884197953224840),(1386,1630361895557636173),(1387,36271648864101102147436584),(1388,14020088512500718198876),(1389,127008761258150),(1390,15200693613226860347424),(1391,129205166907531),(1392,118207768879242),(1393,127008023109782),(1394,1058468520529338522),(1395,10551960980964375732246),(1396,122060220801225),(1397,9298244509318174744777),(1398,9335174032309524070560),(1399,16712007797),(1400,32038452888361113923944458),(1401,4722803383716721328160),(1402,8560329705972183711912),(1403,127005875159175),(1404,188022327394323),(1405,9224457533572756660429),(1406,842273747645841542),(1407,511837853857300509387526326461032374206489),(1408,16712081639),(1409,16712081609),(1410,1581231),(1411,139103993299117),(1412,76473229078270016700874939),(1413,96718788498638895130804256),(1414,1581102),(1415,11806479192865622065184),(1416,74962256293718160435437736),(1417,162179173138438),(1418,7261399777570449922926840881152070),(1419,1139547609687875765),(1420,1004405533523198098),(1421,990887036516016282),(1422,1126002723395109034),(1423,12987016787981905813536),(1424,17531343052985563827470346),(1425,576524530555273298),(1426,842273746773524627),(1427,1612416766616059942),(1428,17531416866987303042629638),(1429,8486466127797655748697),(1430,118210788769875),(1431,9334894775043940892811),(1432,16980467934),(1433,16712081577),(1434,92919471218838),(1435,1139547611365474472),(1436,123709488210123),(1437,9298280541413661376712),(1438,123709488267462),(1439,619041052521112706395909251211),(1440,10551960978765352484889),(1441,12282150951),(1442,1044962122311327951),(1443,71335294344907842708373691),(1444,15053052124237174284313),(1445,9187564044322335940742),(1446,132506990543021),(1447,132506923434157),(1448,15717659148627495421599750),(1449,10551929455767185498137),(1450,1139539913442230472),(1451,14430101705),(1452,579425458704312046568851636262),(1453,1008927826257715356),(1454,1842034374364004401),(1455,1288077325875019790),(1456,896335691500381770113010188303),(1457,1612398074985767010),(1458,111230362982079011971014764),(1459,1581213),(1460,1067475719784120493),(1461,9298244509318241714379),(1462,74962256293718160435380270),(1463,13355924648406880313355),(1464,127008023109779),(1465,1139543212782157992),(1466,132502896590990),(1467,130306356682952),(1468,127005875372078),(1469,12282093703),(1470,2596448044912654372142095438118944),(1471,111225898316026437949849648),(1472,130872971751863002314694698),(1473,21011171405420075269318678906505365101092868202528),(1474,16980582581),(1475,4722789854223926640666),(1476,69521020050158875686846614),(1477,205060126621702),(1478,999917328065159306),(1479,999917328668999815),(1480,32038674276311596202786826),(1481,1126002722925133963),(1482,16174817326),(1483,9224430485583491883162),(1484,106114617491598),(1485,96768767647759),(1486,1116992771535577142),(1487,224854087524358),(1488,11806479223652350337056),(1489,114859759342597481028821024),(1490,1747432393037717551),(1491,123709890822301),(1492,1013431975909327005),(1493,96718788228419618550841369),(1494,1819489987075645487),(1495,136901681373330),(1496,1126029112009679002),(1497,129205167055002),(1498,127006076756137),(1499,1085463729074946190),(1500,8191286724913870004363),(1501,8486322025257252274310),(1502,896312544523829383),(1503,113643749955257344492838937),(1504,139104060407995),(1505,132502896558222),(1506,1044962122311000233),(1507,13824811023),(1508,1013431976714690720),(1509,623996742093032377854448730280),(1510,990879889489027212),(1511,1049465169229701254),(1512,113809252540550),(1513,9187528003982458257580),(1514,1040428282691272873),(1515,137451504222355),(1516,128658364219558),(1517,91276150149420264703877134),(1518,1896072624640639014),(1519,134702389682322),(1520,9150670557827942441133),(1521,10552465403365302730774),(1522,98416425255046),(1523,114852675792886373519163437),(1524,18438037404183536125165574),(1525,127005875363990),(1526,1085495065357689003),(1527,8523413684433464967302),(1528,132504104468526),(1529,1396148323836420134),(1530,1040455773166624934),(1531,69823804979453883109982342),(1532,25390246454815972804149254),(1533,1666395640982986834),(1534,1062978720112394410),(1535,164380478373928),(1536,9298167937122211668057),(1537,4722789847626051567654),(1538,124808462950539),(1539,1008892084880678937),(1540,16174817453),(1541,1049460773398061206),(1542,127008760782983),(1543,8486511180284925698087),(1544,1139548159443837101),(1545,1053969320290599047),(1546,128657693171850),(1547,16711852243),(1548,15704318051),(1549,1049465171377447046),(1550,8707673947492133757067),(1551,16711917781),(1552,1666395640982986802),(1553,1121528814205796553),(1554,4787230567801684267853193982386351),(1555,102266863739049),(1556,1139548160517742792),(1557,1540279456911474743),(1558,10201341985),(1559,927843788289327131),(1560,1080966175620202523),(1561,9224457533572756381866),(1562,13577366650333306880080),(1563,4612109392530448465962),(1564,7600923311624432263215),(1565,4726370957172189611122971573862534),(1566,927847080649941007),(1567,164378196393990),(1568,6899902037667010003090),(1569,1126002722992414890),(1570,1126002722992414893),(1571,1139547061005803700),(1572,8633913992795529773222),(1573,8523413693231168536710),(1574,8486466149785069477952),(1575,127008760971335),(1576,9335169526511208620205),(1577,9335178530411660140717),(1578,1139539913509036205),(1579,1126002722925289626),(1580,569519521387313862849040892038),(1581,4722789854223926747162),(1582,134704335896755),(1583,1130531065322496166),(1584,968374537145409671),(1585,8670987641421523443850),(1586,9150666047630171045977),(1587,138548934877277),(1588,9298172445125791449244),(1589,36574323054390371930439724),(1590,6899902037667010003095),(1591,1035927977034801206),(1592,916183836123359655998794817634),(1593,8191196638075767971982),(1594,16711819465),(1595,58337570675922776699854991),(1596,9224430507025579335855),(1597,138553498763357),(1598,9335178535360402374828),(1599,1040455770549117063),(1600,792729753094504583),(1601,96768768532615),(1602,127005875372207),(1603,100617126535334),(1604,1139548160517611720),(1605,9224457533572756398253),(1606,9298280541413661114535),(1607,8117490718327281238164),(1608,139104932692168),(1609,130303873360038),(1610,1080994218401956011),(1611,614090803521227667738022649950),(1612,118210050842771),(1613,111225640025577860217970735),(1614,123709488152726),(1615,1139548160853369052),(1616,1121528814205984944),(1617,1085491220154384596),(1618,11585037196439035723823),(1619,69521425950600386865381576),(1620,13355929156955920621615),(1621,1121523315976298665),(1622,13872496542763753201720),(1623,1121524415823773900),(1624,824255500577480843),(1625,1117024664621293736),(1626,1117015867252736089),(1627,129204428857483),(1628,106114617516192),(1629,2877899250978160459782),(1630,134702456807590),(1631,299615645461891771488432029721),(1632,8597218688323167076558),(1633,96768768655499),(1634,16443400338),(1635,102266863780006),(1636,128104850071694),(1637,8634076139426289926282),(1638,9298280541963685331113),(1639,103371643502711450154688534),(1640,918845935957803149),(1641,1121531011081502901),(1642,12953485489),(1643,91281500304216125042147366),(1644,927841582420713487),(1645,14832787611),(1646,129205167038618),(1647,118211392749703),(1648,1085496714558021774),(1649,139104396075228),(1650,138003139313814),(1651,932356183070220359),(1652,1049437680969285774),(1653,1612347497450889254),(1654,128106460790951),(1655,8744810635517526139046),(1656,130305752514731),(1657,623994324020014200917109104779),(1658,13208337187767973437478),(1659,114912791191690),(1660,9298244509314483322985),(1661,21270183533371733351272746645232934944),(1662,9298194954321929101383),(1663,74962293209700666021634215),(1664,569519521350402341061121892486),(1665,9150666051479267508390),(1666,9298276032309361516649),(1667,842273745901011078),(1668,1612380483001057383),(1669,9224214310600743927942),(1670,14462490573459618586630),(1671,83571004416057),(1672,138554170392762),(1673,824250001408475270),(1674,1121523862846480534),(1675,1581089),(1676,9150639029324163661929),(1677,1058467972183089291),(1678,1135024761962668118),(1679,12885696545),(1680,22655840266528642496125026629224878275952900816928),(1681,707149814161375372),(1683,927847082864787489),(1684,1612416766884765734),(1685,118209782366361),(1686,129207717519547),(1687,1139548160853246125),(1688,1035933474257379361),(1690,1843393),(1691,842273747646120104),(1692,138554908500148),(1693,1135039055613829232),(1694,18438258805648117498970122),(1695,106114953109676),(1696,1126011519823593628),(1697,13208413754460539248710),(1698,76171514217784210901147848),(1699,7674750846159473983628),(1700,129205167063215),(1701,224852074258438),(1702,1841985993033531402),(1703,2434168958625181997713866424156184),(1704,6899906541816393212043),(1705,1058448728514674823),(1706,869297544702091441),(1707,109413689245831),(1708,842273747176325270),(1709,842273747176317063),(1710,37783101250491923128770592),(1711,842270998262898835),(1712,139104597409979),(1713,1062978719843836074),(1714,9298262511619103187123),(1715,824254950485901447),(1716,100617260589203),(1717,76171551088751611135533226),(1718,16322417233370934451429382),(1719,118209782366355),(1720,127005875388591),(1721,1040434330542112918),(1722,563016480183779388),(1723,62476251402708055010567876863376916520),(1724,123708011577497),(1725,100617059377302),(1726,1126002722925289619),(1727,14967038030),(1728,102266863665299),(1729,10469466139),(1730,10552240223384739512334),(1731,1974465),(1732,15435915363),(1733,75264524642109965081100456),(1734,117659959230487),(1735,4464548966684787605536),(1736,4464548966684519170080),(1737,1504246261309030414),(1738,963872585039691799),(1739,9039895505144227512460),(1740,9150620988537844391975),(1741,1666385741552508947),(1742,132506722099376),(1744,233104854622302),(1746,1396163716999208998),(1747,6125438744705404038538038238920710),(1748,96718788444595699669393440),(1749,11806492703664571342873),(1750,11437247068317056942099),(1751,1819518574713471015),(1752,968358042658816138),(1753,1008919572671488015),(1754,76170591731917752355733652),(1755,1008889885857685537),(1756,222654258888719),(1757,1035911484024561697),(1758,12953444512),(1759,12953428128),(1760,1067467472507240590),(1762,1824026575072108616),(1763,14020102025499160444988),(1764,1630397080600928330),(1765,747805852612901954708832616486),(1766,12081045679),(1767,1837537373954220104),(1768,127005875183751),(1769,13429788193594314154028),(1770,74962256293718159898493070),(1771,837770148085883052),(1772,6125540256393235927987932551790632),(1774,9224430507023834407051),(1775,1914089222441812010),(1776,932341891634380939),(1777,8523413693231168536719),(1778,309521583996843517607345029160),(1780,932341339932188806),(1781,824255500577259655),(1782,213858971246598),(1783,623997044324487282614945054891),(1784,132506990682288),(1785,1085466478122492072),(1786,132503232192687),(1787,123709957988512),(1788,15101190304),(1789,123709018079325),(1790,1013431975976108189),(1791,123709957603485),(1792,891425031574052344718489354278),(1793,96768768655375),(1794,792729753094307879),(1795,123709958029472),(1796,213858702778378),(1797,132506722099393),(1798,11437526291494759424041),(1799,767614100285683728870908674075),(1800,136189122091238943172161781766),(1801,111225898334040836727963696),(1802,2176950012070290743302),(1803,11142099159290017587238),(1804,1139543212648169648),(1805,1085495068646301872),(1806,1139534415682666656),(1807,53330676514872),(1808,1121528814004240556),(1810,36271058496239748084465688),(1811,1126029113016328365),(1812,16174710961),(1814,9298280541413661106343),(1816,1139548160853377200),(1818,824242854582894726),(1820,1612380482799722566),(1823,936862535235256395),(1824,492749472607348385689250130003689879191592),(1825,4722848424660931526698),(1828,1010267275345448851108805279782),(1829,7261399777570449922909246547361830),(1831,2398310943704054120463),(1832,12282282007),(1833,123709958095001),(1835,11437801047356919398438),(1836,93700975234428414368088119),(1837,136345952133207),(1838,100617126535303),(1839,1126002723059507354),(1841,19646963250823611354791942),(1843,1067475719784079514),(1844,96768164479022),(1845,3288653839),(1848,12214525975),(1850,932341341543014539),(1851,67405731853167461009621131),(1853,7600761188634916823101),(1854,134702389682331),(1855,14314966166514163875880),(1857,240188477950899200426019979293),(1858,1126002722790916142),(1859,2914846787819471519759),(1860,38689795628729638756933664),(1861,510089331044961625543394197526),(1862,932341341542989959),(1863,1004408832326475930),(1864,74054934541520611004530822),(1866,136343804387383),(1869,9298262516566905512115),(1870,1080987064529297504),(1872,96218878656654),(1873,102816082665614),(1874,10551960991960700026902),(1876,100617059377294),(1878,1288129554824822810),(1880,1139543211842961581),(1881,3099395317539249807366),(1884,1004405533456105642),(1885,134702188167317),(1887,200662080110598),(1888,69521167673662057521266822),(1890,9224475521579362877594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2497047,get4 s2497047 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2497047 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b544158e3518e1 0x1d3c3ba8b83093a 0x21ec41e850d0f3e 0x12d4005883b1a42) (w 0x123a25aca8b101a 0x298c1bb487b98b2 0x26a44fb88d494c7 0x364443a84b1083a)) (q (w 0x32c24d4c79f13de 0x282449849f7850a 0xf9c4e34b838c3a 0x3166533841106e2) (w 0x298e1ba842f14c5 0x32c615d82d10c81 0x146420883811039 0x20ec2e5852d1836))) (q (q (w 0x390c2b283bd0afe 0x1d7420e82010a1a 0x285c447883d0e9e 0x33ec42189a90f3e) (w 0x104624e87fb1076 0x182431682311195 0x178c19f8aa71742 0x1e343c086dd0966)) (q (w 0x223c4f783db110e 0x15940fb8a8099f7 0x285c3ae8cb10afe 0x22cc40e4a818a1a) (w 0x22bc39280e9199e 0xe0462c881c9167 0xbac0d5889106f2 0x26a441e8a811166)))) (q (q (q (w 0x12c420e8cfb1086 0x2a2c40689ef111e 0x2c24e87fb1076 0x203441584110fb2) (w 0x982459cc971516 0x6a2540c2850382 0x1ecc0828a8113d6 0x31444d48a03044a)) (q (w 0x1b743c0841d1086 0x2034443888f19f6 0x20ac24e87fb1076 0x1f6445980091516) (w 0x203464b882b0822 0x23ca208c4b51516 0x129425484b70616 0x35d41af862d0462))) (q (q (w 0xcfc5538cfb1742 0x221c3c686dd0bc6 0x27ae0868c709353 0x27ac3d986d515fd) (w 0x210c598883d0a1a 0x1e043a787751352 0x325c443879f0dba 0x26a641d8a8b101a)) (q (w 0x104625a87fb0822 0x4aa25acb931a15 0x313440443b5876a 0x203447886ce93d7) (w 0x1044545831309da 0x1b3c00488b28d9f 0x5144d488f095ff 0x1b3e20886cf15fe))))) (q (q (q (q (w 0x2c065c0cb1ad1 0x1b3e48f86cf0822 0x26a43fd48b39166 0x104406588b30d9e) (w 0x16402886608197 0x102e20583cc8823 0x32e5458d1f0195 0x19fa367c43d1a35)) (q (w 0x32c420467f88a6 0x138e271881c9167 0x26424d4c1cf1825 0x1eba545c1c90116) (w 0x26dc6104aff82fa 0x44466f84e29827 0x23e42804c4d927e 0x1232638c8bd09ae))) (q (q (w 0x28f45fd8379089a 0x135c3c688670ee2 0x219e2f18ad90a1a 0x19cc64d819b1019) (w 0x22f4321862b0f2a 0x225c0a38c708f2b 0x10ec2804bfb917a 0x32c626b88bd09c6)) (q (w 0x33ee2378a3f08b5 0x2ff43ec857f0f29 0x2c2d083cb19e6 0x141c67d848f021e) (w 0x219c41e85e309ae 0x32c447c88430962 0x20fc45e8b57189a 0x10ec49f883b09c6)))) (q (q (q (w 0x1ada3cac8bd09c6 0x18545fd8b3b0be6 0x1e5442084e316ae 0x27543a54bfd927e) (w 0x2afc41e850d0b02 0x123420e837917fa 0x2cec23a847114b6 0x210430a8bfb1086)) (q (w 0x138c41f8b570f2a 0x190c26b893f1076 0x2d5c638474b917a 0x24fc3a588bd0872) (w 0x271c1f887888f2b 0x13521c6cc59071a 0x277c2a78ba9183e 0x22f421c84d71372))) (q (q (w 0x105c04985ce9753 0xe345d48b391476 0x1e5449f843909ae 0x22f43a589b911be) (w 0x43c367800a8f2b 0x26e43ca8cfb091e 0x22f462684d7127e 0xe7a367c4e30e96)) (q (w 0x2dc4005474b8766 0xe5420c80550f2b 0x1b3c62684d711ee 0xc3444246cf927e) (w 0x1b3e36784e29673 0x138a5b8c61513cd 0x1b3e45e86cf0876 0x1f9a5d4c1991019)))))) (q (q (q (q (q (w 0x1aec3ca4bfb8d9e 0x1eca5fec8f70796 0x22f418182ff1752 0xf243ca4ba997f6) (w 0x28823cac8f71442 0x10e41c688f707ca 0x24fc65888bd09ae 0x219c41d438d89c6)) (q (w 0x144c1c6883f13ce 0x210c42084b1107a 0x24fc2718b5711f2 0x271a1c6c8bd1962) (w 0x219e1f283f111ee 0x23de3668993151d 0x3a42bf862b0f2e 0x2ff42478ba9138e))) (q (q (w 0x219c1bb846f0a0e 0x12c432184d70872 0x210c2f18bfb127e 0x210445e8cb111f2) (w 0x2a844c7462b89c6 0x1e04366877105c6 0x141c5d4860b0f0e 0xfc45a387fb0552)) (q (w 0x24fc32184d706ea 0x23e442185e317f6 0x14bc27188bd1962 0x1e1a3b8c83f1076) (w 0x141c5d4860b11ee 0x2fec45e864309ae 0xddc237848f01d2 0x20ec288852f0ee2)))) (q (q (q (w 0x210c2f184d717fa 0x20fc4208cb111f2 0x138c5ab838d0c56 0x20323b8c8bd127e) (w 0xc0c17f87b3127a 0x264a3c3cbfb117a 0x1e1c30588679112 0x1444532852f0ff6)) (q (w 0x294c07484071076 0x51c237848f091a 0x18ac41f8771085a 0x23e442185e3071a) (w 0x22f432184d716ae 0x2fec271893f1962 0x357c005438d9082 0x94c3ec808904b2))) (q (q (w 0x308415482d90ff6 0x9a435c8985091e 0x1d4c3a6844d00da 0x14643b984170b9e) (w 0xde41f283f105a2 0x11d455c83770bfa 0x2fec26b86150bc2 0x14b428684e30d76)) (q (w 0x23e449f838d0c32 0x1bfa203c8bd1962 0x105c1bb806d07e2 0x3a424789cf08de) (w 0x1d4c35c86cd05ca 0x32c426b81b50a36 0x10b649f8bfb09c6 0x252c4fa828b0b9d))))) (q (q (q (q (w 0x22f42718cb111f2 0x1434203842d0fb2 0x2f3c296883d1076 0xe3435d87950c32) (w 0x101e367893f09c6 0x101c216cd450c29 0x1aec3ca8cb111f2 0x24fc271838d117a)) (q (w 0x15e42d0821e880f 0x69c1f283f113b6 0x185423a85fd06ee 0x138c2038bfd0a22) (w 0x23e449f838d09ae 0x173a10fc8bd1962 0xfc61f283f1184a 0x87c1f88c1f06ed))) (q (q (w 0x101c26b8bfd1962 0x10b449f838d09c6 0x32c447c840717fa 0x22f41c6893f09c6) (w 0x87e49f84e316ae 0xe3410f8c1f028d 0x87e45e8cb109c6 0x1fbc42881b51191)) (q (w 0xfc60d881a0871b 0x28c054823b00d5 0xe361c687da880f 0x150c29381e91999) (w 0x85c5dd44d79b16 0x15e61d8848c89c7 0x1f82315c21f110d 0x192c42f4643937a)))) (q (q (q (w 0x33bc2e746cf8ca6 0x192c326885c8dff 0x1d4e693881e8e9b 0x1dc642381811025) (w 0x1f2a3b9cdb7101d 0x5dc3d6478782f2 0x5f43d347958f8a 0x181610f86048fb7)) (q (w 0x40e10f81b50205 0x1e8a443cd1f1071 0xf9471383eb87d6 0x1c0638ec08f47) (w 0x22f636788609113 0x21223edc1790fb5 0x2a0c40e48f794ee 0x111c0cb8506927f))) (q (q (w 0x210432b880c9297 0x203c0bc87cc937b 0x9a45cd46d38da6 0xa2c2a247cd8642) (w 0x273e2cb8ac48a8b 0xd724edc37116b5 0x194c41f4a2184e2 0x63c6de4a779082)) (q (w 0x22c645888149507 0x1f52547c7a906c5 0x1f6c3ca4aa186a2 0x1f6e73d88288f2b) (w 0x2d1e3eb81791031 0x20323a6c74d1179 0x36a245ec8430ca2 0x40c3f046c98d92))))))) (q (q (q (q (q (q (w 0xe3a5adcc3d1022 0x1134524438f8346 0x17c03282229493 0xe6c0e6852a9753) (w 0x23de47b884c8737 0x6a2364c6c91375 0x9a46214bcf9036 0x2ff62378a2a97f7)) (q (w 0x313642881b50fdd 0x22ae4558e9d1099 0x212a5fdcbfb06c5 0x32244e34c718302) (w 0x2ff46534cb18b2e 0x26dc4134bfd9456 0x9a40368e0499f7 0x1b341b1817105ca))) (q (q (w 0x346e10f86e71142 0x5c20b6c21f02d9 0x87c2414171843e 0x13ce10f84f28907) (w 0x5ca0b7c21f02dd 0x87c27a4173843e 0x121e10f848689eb 0x1212244c21f0911)) (q (w 0x87c2004485843e 0xffe10f83fe8803 0x258a202c21f0809 0x87c4384963843e) (w 0x27be10f89ee90e3 0x282a4f6c21f13d9 0x87c3744a0b843e 0x222e10f888a8dd3)))) (q (q (q (w 0x1a823c5c21f0f15 0x87c3cf46a1843e 0x285e10f8a168f3f 0x1912457c21f115d) (w 0x87c5684645843e 0x2aae10f8aaa95a3 0x2892565c21f1595 0x87c53e4a25843e)) (q (w 0x2b2610f8ac894fb 0x223a553c21f154d 0x87c61b488f843e 0x226e10f889a986f) (w 0x2c8a448c21f1121 0x87c39d4b23843e 0x1e0e10f87828e77 0x224a579c21f15e5))) (q (q (w 0x87c5a04893843e 0x1e7610f879c9683 0x35d2690c21f1b09 0x87c5114d25843e) (w 0x285610f8a149447 0x363a693c21f1b21 0x87c6d04d33843e 0x26c610f89b09a8b)) (q (w 0x357252bc21f14ad 0x87c3cc4d5d843e 0xa7e10f829e8f33 0x300a6afc21f1c85) (w 0x87c4874c03843e 0x35d610f8e8a921f 0x22325c3c21f170d 0x87c0c2488d843e))))) (q (q (q (q (w 0x1c2610f8708830b 0x34a08dc21f0235 0x87c0a740d3843e 0x316e10f8c5a829f) (w 0x2b0201ec21f0079 0x87c2184ac1843e 0x29fe10f8a7e8863 0x333a34bc21f0d2d)) (q (w 0x87c3c84ccf843e 0x2b9e10f8ae68f23 0x241a201c21f0805 0x87c5f14907843e) (w 0x286610f8a1897c7 0x2d62065c21f0195 0x87c64b4b59843e 0x361610f8e88992f))) (q (q (w 0x22725bec21f16f9 0x87c752489d843e 0x266e10f899a9b1f 0x356210fc21f1165) (w 0x8c6b348b39af6 0x364613187d89acf 0x355a6cfc725090d 0x940ea4d57805a)) (q (w 0x1074036886e9b43 0x98423682629b47 0x20ec437882a88db 0x370e437883a9b6f) (w 0x15f26edc1ab1c01 0x27826f3c2191a82 0x187c58e49e18046 0x388e02f815c9c0b)))) (q (q (q (w 0x38ae25384ab0de9 0x9a45bc4e2f973e 0x1852719c3611b52 0xacc6b74e35997a) (w 0x43e08789588567 0x256605280650339 0x1da427a83e10b7d 0x2e3a212c4250e6e)) (q (w 0x364a5c7c4e90222 0x13a42474d6f80f6 0x302c2ab48899112 0x38de09b816e9817) (w 0x291a71dc0eb0cd5 0x2408a4cbd997a 0x2ec3754e3d800a 0x7741274e4388c6))) (q (q (w 0x5c0ee8be89c8b 0x94c12880b3008a 0x228435c817102de 0x25640544be9858e) (w 0x71c2a381f492b3 0x391e2cd8ca083eb 0x376256bc1e715ad 0x2fa41b04dd99c8a)) (q (w 0x5b25f4c6e706c6 0x2c607581230162 0x18641d98a4b05e5 0xd72726c09b0926) (w 0x19a40d082f70672 0x6b40d981f903fe 0x1b9c35c825304a2 0x55e0ab80a286bb)))))) (q (q (q (q (q (w 0x1a8272ac13102e5 0x39960b98e619142 0x1a82736c917142d 0x16742bd4e6f8dce) (w 0x39e61008a249ce7 0x36a273dc1970a11 0xf8c2054e8186a2 0x18741e38e728817)) (q (w 0x37a67468de89ce7 0xbbc15b80c5066d 0x205a744c647056e 0x178c40c4e8b8196) (w 0x2e5e3108b969d27 0x14aa19bcd37066d 0x34c4074e978396 0x13fe27f841881a7))) (q (q (w 0x30a62cb89cf1851 0x35ba74ccb850351 0x196c41f4e9d86f2 0x143442c4e9f901a) (w 0x3a9e14287d89d4b 0x23e2755c6571081 0x191c31f84f91846 0x168c5998e989847)) (q (w 0x20344758eab1846 0x308e406865b107e 0x210a755cebb0251 0x308e40686511846) (w 0xf32757cebf0b29 0x33840d44eb587ca 0x9fc5f68bb699c3 0x294027877a97db)))) (q (q (q (w 0xacc0d44eb7882e 0x29d40028d009d7b 0x9843ec4a758446 0x1f6275fc1ab1a03) (w 0x360c3fd4ec184ce 0x190e3d486429d87 0x27ca763c17d09bd 0x33043084ec98996)) (q (w 0x239470e4611948e 0x329e65384589c3b 0x168c4f285ef14c1 0x23ac49989bc93cb) (w 0x22f661188bd1d3e 0x2dca475c62b15b9 0x18624dec6190aa2 0x173c1488add9c42))) (q (q (w 0x29f24decb85137a 0x225c4cc4b738262 0x3a7e737835e9847 0x20e24decc231379) (w 0x1e443fd4c2395e6 0x32262cb8c888f23 0x3b2e2ba83e314a1 0x18fa622c27f1889)) (q (w 0x1e7a3d1c5a30f46 0x2072766c5db0eea 0x18ac3b44ecf937a 0x7046434ed18b82) (w 0x290c1d88524990f 0x3b4e17f8da48763 0x14221bfc37f0a31 0x66c1b54ed5974e))))) (q (q (q (q (w 0xe2e1c588089daf 0x191447586731181 0x3b66273881c9183 0x340c6f18cc90a4d) (w 0x3a861088ea09db7 0x122276ec17d13d1 0x22f44574edf8e4a 0x3b8e0bc87c69dc3)) (q (w 0x1c22772c27111d5 0x203403d86a102f2 0xd9c3e587d9117a 0xcbc27d84cb041a) (w 0x4c44218b690c7e 0x2da676c86471202 0x19d44f48d470f65 0x22f440688af02f2))) (q (q (w 0x13e427d88f906ce 0x139441586470c7e 0x9c40bc8be89a8f 0xd9445e880d0d42) (w 0x310c773c7d900f6 0x1440258d47047a 0x191c09883250286 0x1f2c41f82b71db2)) (q (w 0x83411a8ee69a8f 0x191c3e58d470666 0x1eca6a3c83f1db2 0x16fc76e841d1cf6) (w 0x22bc13887690cea 0x20ac45e880d0c56 0x64c1b44ee789ca 0x310c09887d91dce)))) (q (q (q (w 0x15fc11e8e6714de 0x20fc6a384cb0c7e 0x69c3128b690c8e 0x1a8c50b4b698346) (w 0x351e0c983668d47 0x13aa773c07b02e5 0x14446314ee9927a 0x3bb638586449dd7)) (q (w 0x2a2777c43d0b9d 0x39ea778c0830062 0x3bce0548035174e 0x23964728ba70a05) (w 0xa6a77ac8851065 0x191277bc1a5034e 0x18ac50e4ef98ebe 0x26a50ec5810c9a))) (q (q (w 0x39ac1724efb8332 0x98c6d082609dfb 0xae606782b89b43 0x394c77fc94b11f1) (w 0x3b9632d8ee49e03 0x21f2781c21917f5 0x148430c4f058846 0x1c2603687089e0f)) (q (w 0x31f60d385f118f9 0x2a4a6f4cde904cd 0x6344724a9383ca 0xb6616c8e009e13) (w 0x172c134852d10f1 0xc0c44548798b9e 0x96e12d84189117 0x233619888cd065d)))))))) (q (q (q (q (q (q (q (w 0x18c2785c3bd0801 0x22dc4064e6d9cda 0x7f44be48b7917a 0x5bc19080410022) (w 0x1b7c457867514fa 0x126c37a4321942e 0x1e045014f0d892e 0x39840b74a038dba)) (q (w 0x193c25d8af29cc3 0x3c466cf88ae9e1f 0xb2c4be4f138702 0x48c0f1800f045e) (w 0x5c409283630162 0x2c619f8e6c801f 0x296a091c5e30f39 0x1e82092c4e517fa))) (q (q (w 0x5e43e942cb82f2 0x39b613488ea97fb 0x99a007c00f06bd 0x22f450b4f1580fe) (w 0x3c660bc88709e2f 0x15a23c3c7871019 0x5e44094ef99df2 0xf4c2434f1b8fa2)) (q (w 0x201417f87f49e3b 0x1fec3c388b69e3f 0x3c861a88842916f 0x1a82791c3e10b21) (w 0x3fc1734a339466 0x176c4c28f169e4b 0x3ca613f87d89e4f 0x3cae0d185a312b5)))) (q (q (q (w 0x93a512c2a91449 0x24144c94f2d84e2 0x241625180f3090e 0x240e4c989031615) (w 0xbec19d8e1502dd 0x1e6445080fb05ee 0x22f4350896311d6 0xce43334f2f86a6)) (q (w 0x3cc60b58e09063e 0x1ba473fcded1cfd 0x19dc4bd8f3114fa 0x25ee1a988bd0d42) (w 0x3cc61e5821b0af9 0x25ea791c2311e45 0xbec799c07100ee 0xd841b18f2f0676))) (q (q (w 0xd4c45e862b0dba 0x2b4e1f18ad29e6b 0x141279bc1430665 0x229279cc4cb031a) (w 0x3cee10c826303d2 0x18f479eca071d71 0x1fc5ea8eea9e7f 0x3cec10c8283010e)) (q (w 0x4ac04781289e83 0x102e02a840a9e87 0x347c7a2c4cb1071 0x54c0ab4f478f0e) (w 0x3d2603d840482af 0x32762498c9d0135 0xd925eecbdd0f3d 0x3a44b14f4b83e2))))) (q (q (q (q (w 0x37cc1304f4d80da 0x3b326f9c2b11502 0x108c52b4ecd8a1a 0x192419382669e9f) (w 0x1c8639084849ea3 0x39746b38ea9015d 0x359e57e8b7b0562 0xcca72ec72d1071)) (q (w 0x54c0ce4b7396e6 0x8ec1998bc10146 0x2b3c4ac80af047a 0x22f453e41538562) (w 0x15540a981a89ea7 0x2dec30a86191aca 0xdcc63a8647003a 0x54e1588afd0212))) (q (q (w 0x6a27aac1750a7d 0x35942aa854f16d2 0xdcc0a986150c32 0x3ac45b441538562) (w 0x1e5454c81729eaf 0x19d429f807b02ea 0x39445e88af0fb2 0x3b644da8a9b06ea)) (q (w 0xadc47c8f570352 0x191c08480e90562 0x191c3b58eca81cb 0x35941ba806a8ed7) (w 0x2a405286150322 0x152c2a885110ed6 0x186427381a303e2 0x22f40748f549533)))) (q (q (q (w 0x2a6e6b387d91db2 0x28467b823f0af5 0x6a410a8a9b0152 0x3945bd801d1532) (w 0x139c1588d6702a6 0x2b4a54dcafd0c8e 0x389c1e68d410322 0x2a640d482151536)) (q (w 0x139c323801d16f6 0x2bf46b3815301ca 0x1444532401d8562 0xdd40d483cd0a96) (w 0x18540a18d651d1e 0x746c383670326 0x39430c84e7056e 0xac457e8d6702a6))) (q (q (w 0x39645e853e803b 0x29962738175103a 0x2e9c284841d1b85 0x39403d87951056) (w 0x1f643868a65103a 0x14ac69a88bd115e 0x3a4273801d0a26 0xac088810905d2)) (q (w 0x760a98d6715fa 0x1dca532cd5506d5 0x5d453287739436 0x18545e08d649437) (w 0x10541e783e706ea 0x27bc44784b1083a 0x286c0158b7b1072 0x44400e84eb0212)))))) (q (q (q (q (q (w 0x25444224a6595fa 0x2a6656788bc92a3 0x176c4a8824d1055 0x29943ba86150bc2) (w 0x7414e8a990f3e 0x299657e81090222 0x1c8c34280bb0909 0x1e7c4b18a7d00de)) (q (w 0x2c2254cc64f1432 0x14440a98843112e 0x2bf408884eb14ca 0x127c54c4a65803a) (w 0x2a663d9882b1072 0x34074831314ca 0x444084801d1436 0x29966b387d915fa))) (q (q (w 0x2c1c5728aaf0285 0xc4c54c88429537 0x286c088800d01d2 0x6a454d81090fb2) (w 0x14ac294854b0a26 0x359c0a9801d14ca 0xac17482b1056e 0x9c44e0401d95fa)) (q (w 0x3944b4881c82a7 0x9c440649c1957e 0x42450d89c094cb 0x2bf45bd802b003a) (w 0x3d443ec4a9981d2 0x2bf45bd82e91532 0x24641b24a99803a 0x20e4396803c9233)))) (q (q (q (w 0x2464396cd870fb2 0x2f6248cc2b11532 0x26cc0d48a9d19ba 0xd9c0c98143123e) (w 0xac415b8d8706ca 0x7457e802b05d2 0x2e9c4f941939232 0xfa61f48cd09367)) (q (w 0x8de05282370445 0x15544f9c9b30f29 0x14ac3ec8a9d1382 0xba407486191ea2) (w 0x74015810916f6 0x144c57e81931232 0x131c30f8c109533 0x7448f8a989537))) (q (q (w 0x2b96138883e9533 0x2a6600e8abf1531 0x3d443ec89f31381 0xba407486190a9e) (w 0x64c015810916f6 0x246400e8a9915fa 0x64e10b8df2803b 0x2dca48cc6211865)) (q (w 0x308441e49c1917a 0x2a6661087d093e7 0x2614584c9f31075 0x1784610cf171823) (w 0x334614e8c338c2a 0x15440d482131232 0x2c046c385110c32 0x359266ec01d0562))))) (q (q (q (q (w 0x18c67bce9b1b2e 0x1f241a886c89aab 0x24d4418880b106e 0x1b246cf8ee08d93) (w 0xba448e891e8f93 0x2a7249ac7d9003a 0x1fc4a0825f03e2 0x85c66e82e90c32)) (q (w 0x1f6449a8d67803a 0x2cbc0a08786926b 0x365e0ba8367003a 0x17bc30c81f301cd) (w 0x367e0ba87950c2a 0x58419983f51929 0x2b7c26581411782 0xac430f8d971b3e))) (q (q (w 0x5d41b38cdd003a 0x2e9c02f816095bf 0x22a430a4d978282 0x15540f98d970f2a) (w 0x142c79348a982ea 0x43430a85e11896 0x2a742a48d970f2a 0xa7456f86191152)) (q (w 0x337400e800505d2 0x3592454c17506ce 0x58407086151e8e 0x1b4c0a0805f02b6) (w 0x5d41b388a91436 0xd9461048a9803a 0x169c0d48a4103e2 0x18542f082b1053a)))) (q (q (q (w 0xd947a945a78c32 0xccc11e81311437 0x3a42d38c950b5a 0x169e66e861f1152) (w 0x169c583859d17a5 0x18542f786191782 0x7c450d459d8562 0x1cf441c45a78c32)) (q (w 0x3a47a9473d907e 0x286c32c803c9437 0x9a439e8825103e 0x12c2d381a90482) (w 0x22a407483330262 0x18dc25886190a5a 0x337449a859d0c2a 0xf600e861f0562))) (q (q (w 0x15540f983f306ed 0x14c1928b2f03e2 0x18642f7859d007a 0x90201ec01d0c2a) (w 0x33dc30a42418426 0xfce0a0805f064b 0x152c0f883651865 0x20e22d3c619053a)) (q (w 0x31ec40e883f1392 0x18c192463781d2 0x169c0d486370282 0x24d466e801d0562) (w 0x2dca031c03d1152 0x22ac0318621043a 0x337400e80e9007a 0x1cfc1b0403d9152))))))) (q (q (q (q (q (q (w 0x3a044044063902a 0xc9641287c71052 0x296c28481970229 0x1b7403185c1083a) (w 0x2f8c34988690ce6 0x20622d3c00501d2 0x39231bc85f04e2 0x30e441240e581d2)) (q (w 0x14b42d380e50d27 0x22a466e89350c32 0x7401e86151d36 0x39656788bd056e) (w 0x11e452f81411ced 0x18546b28e9b01ca 0x1674072c03d003a 0x6a45b486488b3b))) (q (q (w 0x167447c86190aaa 0xac401e80e50c3e 0x5d4050403d99ba 0x185474d850281cb) (w 0x7c4072459d89ce 0x134029861903e6 0xac400e82130352 0x50447a86d281cb)) (q (w 0x84e0ba861f0666 0x1b4a2cec59d0079 0x394109859d07e6 0x5d401e801d06ce) (w 0x2fd4602878481cb 0xfce77d891e8427 0x23e41d9808109fd 0x23d430c81470a02)))) (q (q (q (w 0x45227fc4e7112e 0x24742cec09b09d2 0xf427f8649000a 0x187c15b82e9003a) (w 0x22f40728f4c89ff 0x2b3c66845a7959e 0x19ac786473d957e 0x20e424484250176)) (q (w 0x1e6439f872500ea 0x3b84315896314fa 0x31ec3e486c9101a 0x11d41348d551ca6) (w 0x16a41bb82410c2a 0xde4030805d0792 0x6a408a83270652 0x152410986490a56))) (q (q (w 0x169c39e85150a96 0x3a415b8abf0a26 0x7401d800505d2 0x22f4072803d19ba) (w 0x359c3ec82b10c32 0x1672072cacf09fe 0x13fc6b380e51db2 0x74002803d07f2)) (q (w 0x1074611401d856e 0x1b4c63d819d0146 0x152c0d48bcf00c2 0x139c04d83b91156) (w 0x9c4709403d800a 0x22ac421883d107e 0x267c4ce406189ce 0x184323821d01cb))))) (q (q (q (q (w 0xf4288862b0ed2 0x22ac15887d901a6 0x204567852d09ce 0x250454e403d8c32) (w 0xf410b80891cea 0x27dc5db81a8807b 0x18615882170112 0x741798b0103a5)) (q (w 0x184069cb33000a 0x2264619403d807a 0x64c45981cb1812 0x191c00e829d01a6) (w 0x24740e58c8c80c3 0x7417940d38562 0x64e00e8883022b 0x1f6403d8ae512e1))) (q (q (w 0x1a8436e8325101a 0x6763ec88bd0c56 0x5d43ca8eab0c29 0xf4567801d033a) (w 0x18406981931036 0x1862f3897e807b 0x1f5a069c2191ac5 0x5c20c9c8071c6e)) (q (w 0x13a441587b301e2 0x906582872c833b 0x3a4177829d1445 0x9c42c08812864b) (w 0x22f42e085bb0c6e 0x12261d68ad68773 0x37da27fc1910151 0x16761fc81911db2)))) (q (q (q (w 0x26da2d3c19b1b79 0x1420846c98c3e 0x15c4a084108e5b 0x6a40e08c488823) (w 0x106c1f184188e7b 0x1cfe66a836487c7 0xbb2192c32514f9 0x3b344084115822a)) (q (w 0x38123e4c8bd1026 0x1274440481b834e 0x325440d85ac9107 0x22a624e84f29133) (w 0x1742455c49d10f9 0x71408a491d8aa2 0x272630f863c926b 0x24624fbc62118f1))) (q (q (w 0x5dc5a94919842a 0x297e3288b0a9437 0x7d254ec65b1b51 0x188462941f5852e) (w 0x24be310892e959f 0x32a56bc6591e09 0x196c74040cb8caa 0x109632c842495bf)) (q (w 0x2a42585c1971bf1 0x22f47454a918c3a 0x33e0678888965f 0x2412444c4e50a0d) (w 0x194448149058606 0x14602884109207 0x1d0a208c8990b51 0x193453f45a98e9a)))))) (q (q (q (q (q (w 0x1d0e3278a188c9b 0x38ca3a6c6531139 0x11ec78e465b8cb6 0x18e45e80629133) (w 0x2df244ec64b1b8d 0x18847814a198cba 0x181632e860494ff 0x21e232ec6cf1581)) (q (w 0x195c4cd46cf8cae 0xd4c45e83608caf 0x266e10c826290f3 0x1e8a065c5ff0195) (w 0x194c21847a38c3a 0x194e45e8b588863 0x48a063c0c7019d 0x194405840cf8c96))) (q (q (w 0x14600280508163 0x32c2091c6591b09 0x1874644464b8c3a 0x196630e8c288ca3) (w 0x2bb2560c6211bcd 0x187c79f4aed832e 0x2d6645e8d7496a7 0x39325adc8bd16b5)) (q (w 0x6247794b69821a 0x19762ff865c96e7 0x380a5beca6f0c7d 0x2ddc20b4bc184d2) (w 0xd145f3486590ca 0x1a6c35e827897a7 0x1a6e074817084f3 0x6a20e0c1c10fb1)))) (q (q (q (w 0x8540aa46bd8f1e 0x90669a8240842b 0x173a5f3c1a51919 0x25445ee4c0589fa) (w 0x93443e4bdd908a 0x30866878840849b 0x28e651c8c070f69 0x6a2603c9a11e75)) (q (w 0x301c6314c299356 0x16c62d88a50980f 0x2684619cd6b04c5 0x1ecc07787e69873) (w 0x514025816498a7 0xc34402404b8292 0x65409441458f56 0x7440f4838e98f3))) (q (q (w 0x2f140f88bd483a3 0x322675187d8871f 0x552658cd210ff5 0xbca61cc6471872) (w 0x83c13341e983d2 0x4346bd4cd19322 0x1b4a66ec4e50136 0x25ba67bc17502c2)) (q (w 0x24dc424884b10da 0x355678f87de92df 0x1fbc40a82ff10b9 0x26be32389ae9ac7) (w 0x20926b2c2ff14bd 0xd444034d6780f6 0x57a4a1c9430f86 0xe04241404b8096))))) (q (q (q (q (w 0x16f421189209aeb 0x1bc43aa4d858b82 0x15d4537857c8de3 0x15d41f28a509b2f) (w 0x6244fd43e58a12 0x1682053c0a7014a 0x1acc00549fb8872 0x3fc3f54a518d52)) (q (w 0x2476142891c9b3f 0x3c526d4c52d1c71 0x10846e74dc38436 0x199a279c4f310fa) (w 0x7843188ba30462 0x2bc25d1c36106be 0xc740228af18452 0xa146434dc7863e))) (q (q (w 0x7e419d8b80850b 0x178c50e4c8784d6 0x12fe1f084be9bcf 0x26ce44484471365) (w 0x277e2e5863513bd 0x34926fbc1751bf1 0x7dc2be4e038962 0xedc2e485569c0b)) (q (w 0x207479a87fa876f 0x2162709c7e7101a 0x268e40987ed1346 0x20544088b7f102d) (w 0x27c2814b7f917a 0x8f431f86470a02 0x131c2618cae9c4f 0xa3445e4caf9c4e)))) (q (q (q (w 0x3b64533881c851b 0x19143a885190702 0xedc263852d051a 0x14340d188f90766) (w 0x389c41e8caf1076 0xa3459e882a851b 0x389c26188f90766 0x15242888576851b)) (q (w 0x8d4146861d11f2 0xa3630c8e27047a 0x30d21dbc3811a85 0x2bb430a4b3d8b02) (w 0x254c06c89ae95db 0xcf43fd80e7025e 0x20343e588bd06c2 0x3a409649af8f0e))) (q (q (w 0x69c0734c3582e2 0x2a4055804900d6 0x21a436e89af04d2 0x13e426384c3186a) (w 0xd4265878709f6 0x39bc4d740ab91f2 0x2ac03680a904d2 0x130c26588f9006a)) (q (w 0x2ae45e84fb09f2 0x3ad2073c17906c5 0x24f4055486980aa 0x26be27d83668157) (w 0x29f40988c571d85 0x1ecc078853f0fb2 0x191c40e882b0352 0x1e5445e84e509ce))))))))) (q (q (q (q (q (q (q (q (w 0x30d626580ab135e 0x1b401b82830151 0x3c429f87d912c6 0x139c40e882b0f66) (w 0x13e426384c309ca 0x26bc3ca88bd09f6 0xde61a84cb0156 0x1b9c3d687a10f4d)) (q (w 0x130e35080f11b2a 0xa7432182e30fcd 0x29f409888e1170a 0x363445e86a10d9a) (w 0x289c53e44c78f2a 0xac447081311056 0x1e5445e84e5098e 0xdc26580ab135e))) (q (q (w 0xde5c28036898f 0x1e543c8886b116d 0x131c26580ab135e 0x26bc3ca88bd0986) (w 0x131c41584cb0156 0x308440644c389ca 0xdc4d780ab0986 0x1f1c19e8808806f)) (q (w 0x1a5c3e683608157 0x19dc3738179067a 0x22f43e5880d0d42 0x1ec3c38cb086c3) (w 0x19d476183610fb2 0x3b643fd88bd115e 0x21041c08a3c86c3 0x1ec6c844c39076)))) (q (q (q (w 0x110473d44c780da 0x1f362258e7a89f7 0x2e1a4d7c4a31405 0xd941b04c358402) (w 0x350e74e8528995f 0xa4e1b08293195d 0x3a62657c93d06c1 0x24141b28841051a)) (q (w 0xa4c41583810f66 0x32bc76c84e506c2 0x5cc337868e851b 0x26443ec807b0402) (w 0x20ec6f18c4b000a 0x363476184e7051a 0x3b6427283610482 0x1f9c41e8513195e))) (q (q (w 0x1f62146c3610482 0x5cc036807b1732 0x167c59b466f9d86 0xc0c31f863d1082) (w 0xa343f387b31326 0x19c414980370c8e 0x363476c866f0d22 0xd8465784e50482)) (q (w 0x2424573428d8ff6 0x32bc6c687cb0f66 0x6ac27283610482 0x9043f387fb051a) (w 0x904770428d86c2 0x57a149c6750fce 0x2c6c0d4863d05a6 0x1f6403681911d52))))) (q (q (q (q (w 0x20340be8ec702e2 0x4c440e87e70482 0x20ac01b84e70c8e 0x1f821b0c28d09ca) (w 0xd9c025815f1ad2 0x30a40d4863d05a6 0x19be47d880c8b3f 0x1f8461e8ea90fb1)) (q (w 0x33541b4468f80da 0x19bc2cf81a50d1e 0x3b740b6817302ea 0x139c323829306c2) (w 0xa34272882b006e 0x13944158a270f66 0x22f415486e88527 0x1ecc17e880c86c3))) (q (q (w 0x20ac344836106d3 0xa346a3829309ca 0xcc0d442938ff6 0x594062823f024e) (w 0x17ec070804b02be 0xa4c01b84fa82cb 0x167e7768db686c3 0xdc31f81650c79)) (q (w 0xa34149818d0c8e 0x636070812e82cb 0xd82146c0c908b9 0xdc323863d0bea) (w 0xd84576816486c3 0x1f620b2c293006e 0xdc57642939992 0x2ddc0c8850886c3)))) (q (q (q (w 0x191c31f86190aaa 0x2c5c0d486150bde 0xa4a22ec03702ca 0x19d44b18d8f00da) (w 0x4546c68293915e 0x59427281ed1db2 0xd8430c8795117a 0xdc0b28b170352)) (q (w 0x2c5c0d489b508ba 0x35ca1b0c165006e 0x2dec046445d9c7a 0x15f42888e7b08ba) (w 0x364c202841d077a 0x3b843868647006e 0x139476c8f4100da 0x39ea2aac4e702ca))) (q (q (w 0x14a422e852d1452 0x15ec288857f038e 0x2dec04680551342 0x191c01b855506f2) (w 0x1da427381651e82 0x15627288bd0c56 0x6342dd8ebb0c71 0x39ec0cb841d025e)) (q (w 0x2d5471e8647006e 0x15340f98d7305da 0x139445e81650a5a 0x17ec31e408d838e) (w 0x139c323839d06e6 0x2a0c6c4e5006e 0x71c294808d1d12 0x3940aa408d82ca)))))) (q (q (q (q (q (w 0x191c0c6808d0a22 0x22f4315876909ce 0x2360b281a906c2 0x22f42dd852d1a85) (w 0x2a40c8806a81cb 0xac0f4806b814a 0x63620e80050042 0x14a40f881f300d5)) (q (w 0x15fc072841d031a 0x3b6432383cd0af6 0x14440e28ee10e1a 0x1ae273800502aa) (w 0x1ac1b8837516a9 0x3d043ec8055011a 0x18ac3b481650352 0x23b41994055917a))) (q (q (w 0xdc02a8b5280d7 0x2d4a02ac83f02ca 0x59401b80550482 0x23613888b880ab) (w 0x23440640e596b6 0x1a843ec86b9107e 0x3b640d48f41117a 0x34d402a81f702ca)) (q (w 0x340c17680e480ab 0x1eea046ccd70356 0x20cc40a8ec709f6 0x1f6433a86b9011a) (w 0x34d445e88af0d42 0x17d40fb82190ad6 0x18fc4d5863d065e 0xdc2738055034a)))) (q (q (q (w 0x13941b081650c8e 0x362441e40559db2 0x20fc046c82b0986 0xdc42ad8a4301cb) (w 0x18fc2fc85ad034a 0x1e7c3a785130c8e 0x13940b284e7117a 0xdc1b080551db2)) (q (w 0x5d453b8a7c82ab 0x23846c683670262 0x9042fc89ab127a 0x191c01b805502aa) (w 0x156272836102ca 0x191c01b89971851 0x55449488cc82ab 0x556323805502ca))) (q (q (w 0x63602a80370f99 0x20344208bbf0f65 0x6340e2c8bd1056 0x55445e862b0f02) (w 0xdc323863d0bc2 0x1eb20aac4e506c2 0x5520c6c80909be 0x191c01b8055193e)) (q (w 0x5561e98d8e80ab 0xdc0b28f5700a9 0x3ac454d8410838f 0x191c01b863f160e) (w 0xde0e3816500aa 0x247a02ac2710b7d 0x3b1c3d94165806e 0xd8611d80a2838f))))) (q (q (q (q (w 0x199a1e6caff1011 0xbdc17d8ba51c2e 0x117607c8dac8823 0x130e1ea83dd0ac5) (w 0x13ee0f381dd0a35 0x1ffa294c64f0f39 0x1fb22a6c8010a1a 0x1274447455598de)) (q (w 0x15ae6d0809a8ac7 0x10122bdc201114d 0x1abc10545ad8e1a 0x165c5548a908bdf) (w 0x14bc39345f58c3a 0x193e32888d48c73 0x2032337ccff04c9 0x9043b946898482))) (q (q (w 0x1a460c885068d1f 0x349a357c52d16c5 0x1f3642e884918ca 0xbca11bca71046d) (w 0xd443e74833938a 0xac419435190aa 0x38a475b402b882a 0x16941e748b9938e)) (q (w 0x23560028a2f0b9e 0x20ca47dcc11142d 0x20e2015c02b0046 0x241665a8833911e) (w 0x20bc42988ab1089 0x212c53c8848905f 0x212c65f87b49157 0x32d444787cd108a)))) (q (q (q (w 0x107421e843b0d1e 0x1f643448241117a 0x1ed418688aa9213 0x11ac63548ab9096) (w 0x61c475860d045e 0x1a84373830d0c1e 0x27bc1ed862b0f02 0x22f43448841111e)) (q (w 0x1a2445587b30482 0x28620c3ccb50d1e 0x214442287b7061a 0x1a3c65a818710a6) (w 0x2ce43db41878d12 0x16a2455c85310a2 0x1e041868cbf02ca 0x1b9c45581870c56))) (q (q (w 0x1a2412088bd0d42 0x1c422d4c8410f66 0x9c43a68c9b07ba 0x1ec43dd84a10932) (w 0x128c1868ef487bb 0x22ac2d4884107ba 0x1da435086e70d12 0x90445e83f90c56)) (q (w 0x1eca0c3c18709da 0x1a240c383dd82fa 0x18ac50141878fb2 0x90445e868f196a) (w 0xcda2d4c6890f66 0x188448c856f052e 0x6441e788ed1d6e 0x271c283802107ce))))))) (q (q (q (q (q (q (w 0x139c51883910832 0x2102010c085000a 0x24240c380210b52 0x38a44bc40218a22) (w 0x42417582b11172 0x106401683910062 0x8404d8085087a 0x3c245698406830f)) (q (w 0x61c27381971462 0xc40428005087a 0x2cd414d41878042 0xc408480a906c2) (w 0xa6a14bc241010a 0x9040c3810903d2 0x355c1f141e98042 0x1411e892f079e))) (q (q (w 0x26c288802b03d2 0x7a601080851616 0x2c2c04d83e90055 0x24bc1e78a2e8057) (w 0x2943bd802b00d2 0x1414b818903d2 0x61c585809b0a22 0xae01080850062)) (q (w 0x1d3476882c71a9d 0x1f34138814f110a 0x3b8447182d7105e 0x90445e86a10dce) (w 0x1d34698886c83d3 0x31c445e82711da2 0xa5c0c08848852f 0x53c1198054852f)))) (q (q (q (w 0x107414b87cd03d2 0x18ac3b48b0b0056 0x22f4010811d030e 0x863ec86890482) (w 0x107421d868f1209 0x841ef8241117a 0x15669b82ec8057 0x26a42b8868f1381)) (q (w 0x259c20a864709ce 0x291417980e90056 0x840e7839907be 0x152010c0850482) (w 0x840e48ea91d46 0x3aec30a4021810a 0xc4096812b0312 0xae010810905de))) (q (q (w 0x8dc1e783431a81 0x10647168647159e 0x1444f8a61082a 0x15600f8511010a) (w 0x25620c3c8971c59 0x246471488d509ce 0x21402a8187087a 0x356c158801f0a22)) (q (w 0x90408a8a371aae 0xae0158021126a 0x8401581cf0229 0xac0e481148057) (w 0x357442640218042 0x1cba015c7fd1092 0x1c942424055830a 0x257408482ee830b))))) (q (q (q (q (w 0x37fa0c3c0070c2a 0x1c5d741e98322 0x8de5c78a590042 0x138a14bc0051515) (w 0x327214dc0050112 0x9fc13042eb8e3e 0x1e1a19bc1c9041a 0xdc78043438482)) (q (w 0x2bcc2db80b086c3 0x23046934399954e 0x7346ea43df84e2 0x7cc2ad43e3981a) (w 0x181c3d241f38776 0x96a1ddc3070616 0xe545a28bf50b92 0xc8e0fb832284b7))) (q (q (w 0x2fd45fb802919bd 0x101e2bc8a2a87d3 0x266c14485111865 0x30da271c2190c42) (w 0x1d7c2c085650baa 0x15be19f8a1d1a8a 0xf6c2b783ad14f5 0x1cc452b85bd05f6)) (q (w 0x1a843738d450ce6 0x2c419f8a1d08d6 0x6444d940b18b02 0x16dc6f2873a8adf) (w 0x37f428245718b6a 0x3852282c4cb006e 0x35ac6a445799756 0x2d822d4c6210432)))) (q (q (q (w 0x16de32289630ebe 0x31c16881150575 0x2c0451b861503a6 0x181e12b879a818f) (w 0x1a3e01480231149 0x3c3a388c30305c9 0x1884503471f8846 0x66428147318432)) (q (w 0x273c328473b89ce 0x68c0f68c488ca3 0x1e9625889ee8ef7 0x48c21184811b25) (w 0x98c207857c8903 0x16c4b447cd8c8e 0x7dc12f482f8836 0x21b671d8e2a84bf))) (q (q (w 0x29b450e82c91d3d 0x150c6f748ab96ba 0x129416688f29173 0x100c305822f0756) (w 0x1b743cf887506be 0x72c06543ab8c56 0x33b420c48c18392 0x194470c48d584ca)) (q (w 0x235646a85d08ca3 0x1ba2482c1cd1aa5 0x22f453e8e9f062e 0x1714236490986a6) (w 0xa9422885de925f 0x1d843b1865f0dde 0x7942da85951566 0xea402180150462)))))) (q (q (q (q (q (w 0x1ae467582551806 0x261432287510d42 0x143477c83d9142e 0x114619f8aa4854b) (w 0x210214fc201053d 0x165641584a38946 0x1bbe120898d1035 0x1af630a85f10d7a)) (q (w 0x21f23b1c2410fcd 0x1e9461446558caa 0x29f4098883911c2 0x1af449b8cb50c3e) (w 0x5d46c6878f0dde 0x1af66c3819b0482 0x128e24384a30f65 0xd9a35ec6bd06cd))) (q (q (w 0xfce35e8b0507e6 0x25fa35ec0371c39 0x1eca377c2ab0542 0xa6445e478f81de) (w 0x397469a88bc8f4b 0xd9445e47a58f4a 0x317424747a58f4a 0x24d607787aa917b)) (q (w 0x233249bc439082d 0x24f449a49598c3e 0xc7a49ac2410fbe 0x20aa1a0c3410546) (w 0x1b40b749678926 0x263669f87d892f3 0x20524cbcc570351 0x266e40c88131bce)))) (q (q (q (w 0x20544588bfd0f31 0x20224d0c7a51006 0x3a8c6ac49a99dc6 0x26ce66486189357) (w 0x26d63d2807b1cc1 0x84461c49c1903a 0xec403d8db6938b 0x1da438683b90a5a)) (q (w 0x139431588af107e 0x3b642898037083a 0x6a24e3c7a509ce 0x289e30a89cf8be6) (w 0x98c107896b0066 0x13f41b589c70fb2 0x1852514c4410896 0x33544e34a2f8be6))) (q (q (w 0x28bc6e687d90896 0x271c03f87d8945f 0x1104517836b1452 0x155a03fc4fd0896) (w 0x11e430c812f0066 0x13f401b8b3b0c2a 0x572019c4470896 0x5cc3c3813100ca)) (q (w 0x3b8433a853f00f6 0x299476849c78f4a 0x1e9429687d9107e 0x3a844e387d89453) (w 0x290476c84f90352 0x24409480e90066 0x11e4097809d06d6 0x13f430a80370bfa))))) (q (q (q (q (w 0x3b0c3c38a7c8067 0x2c062890102ba 0xdac019807f17ca 0x3a404e8031012a) (w 0x17f423c8129025e 0x185427e84f9006e 0x17cc22040338f4a 0x2882019c6150066)) (q (w 0x1e94483407f8f4a 0x3163d2853e8123 0x20fa27cc7a5115d 0x18ac3b487d90772) (w 0x1f9a29fc7a5006e 0x31fc62581ab05ca 0x14fc41f85c104d2 0x18ac3cf87690ce2))) (q (q (w 0x139c2728d8d0a26 0x1e94768453f8f4a 0x241e3d289628bfb 0x3b6403d8ae504a5) (w 0x271e3d286a10d72 0x16ec1dc857f1d95 0x18ac3b489c7102a 0x292c0e585210fb2)) (q (w 0x139c32381150356 0x14b463a841d006e 0x271e3d2844b0c32 0x3ab2510c6471e79) (w 0xcc429f813106b6 0x191c0f68a4b0e1e 0x14fe272882b0a5a 0x9940368de31b6d)))) (q (q (q (w 0x14fa517c4e509ce 0x22bc33a8a21041a 0x1f647658a2f0f4a 0x16ec13482710afe) (w 0x107427386470bfa 0x14b463a86150066 0x271c2258ed90c32 0x1c343158769101a)) (q (w 0x112c41f87a5115e 0x1cc410c8eb88a7f 0x22bc33a81c68e63 0x14fc28987310fb2) (w 0x13944e3882b101a 0x1e9476c86150066 0x3b2c2bc8800838f 0x1dc44d82650a42))) (q (q (w 0x258c421855700da 0x3c40be8edd0526 0x20ac63a84e70c8e 0x22bc33a86dd09ca) (w 0x16ec118857f04d2 0x17f413a862b0ed2 0x1864296844b1db2 0x1ecc3d28037083a)) (q (w 0x107430c880d1452 0xcc22581c7107e 0x71e11885908067 0xce27e83670065) (w 0x215a29fc3b10119 0x131c78545fd9a32 0x68c11c823d1b2e 0x191c765876b034e)))))))) (q (q (q (q (q (q (q (w 0x3b6420e803709ce 0x32cc29f47318896 0xcc27284e70346 0x1cc441f879f0e9e) (w 0x112c76c88af0e1a 0x1394046453f8f4a 0x20fc3cf874f0066 0x3b64457870d0e62)) (q (w 0x2ea23b5c7a50896 0x2844b583ef1db6 0x1b6c1ce802703e2 0xec444a855b03e6) (w 0x13f427284e70ed6 0x1cc4223844b0066 0x9e3d288af0e1a 0xde40f884c71b25))) (q (q (w 0x139c1d888950ab6 0x111c019841d09ca 0x9c3b5844b1db2 0x1e94457870d0a7e) (w 0x2b241ec879c804f 0x1dc335870715a2 0x1c341ff8d930086 0x2032050c7a5115e)) (q (w 0x18b413483551dae 0x27b41608d770b7e 0x2ad422980a108fa 0x1dd42f18b230bb6) (w 0x1e7c3b487810f1a 0x2104421883f0c56 0x110422f850b1056 0xcc2258ed9004e)))) (q (q (q (w 0x157401b84e5083a 0x9e01385130f4a 0x78415482f71b8d 0xaa41258a328067) (w 0x3aca050c7a5144a 0x7ce25384ab084a 0x1e943a1862b14fa 0xe745c28828873b)) (q (w 0x20943e387af01de 0x6546d9807b00ea 0xd9c0ba818f0336 0x9a4120829919b2) (w 0xd8e3d283628533 0x18321cec7a510f9 0x1e9430743b18f4a 0xffe3d2860887df))) (q (q (w 0x16fa220c7a50c15 0x1e942dd44478f4a 0x13f63d2863088bf 0x18b2285c7a50b79) (w 0x1e9427a453f8f4a 0x156e3d2862e89eb 0x17021afc7a506bd 0x1e944c045bb8f4a)) (q (w 0x16fe3d289ee8b7b 0x1d022e0c7a50dd1 0x1e9431546098f4a 0x18363d286a08c17) (w 0x285a307c7a50f3d 0x1e94322462b8f4a 0x18be3d28a7c8c5b 0x223a318c7a51755))))) (q (q (q (q (w 0x1e9444846458f4a 0x1b6e3d28b228d43 0x288a374c7a515e5 0x1e946d547318f4a) (w 0x1dae3d289b08e83 0x67a3ccc7a50f31 0x1e946af419f8f4a 0x1e7e3d28c028f3b)) (q (w 0x2e1a43ec7a5121d 0x1e941bd488f8f4a 0x22363d2888c86f7 0x1a5a448c7a518b5) (w 0x1e9420146978f4a 0x22be3d28c968807 0x40a10fc7a5043d 0x1e9454741038f4a))) (q (q (w 0x258e3d28bfa921f 0x2fa24b5c7a51a35 0x1e9447549818f4a 0xd763d2835c91d7) (w 0xb2a4d8c7a51845 0x1e9451242cb8f4a 0xc863d28320938f 0x3a3d0c7a50f41)) (q (w 0x1e94789400f8f4a 0x285e3d28ef893df 0x2d92510c7a514fd 0x1e944544a238f4a) (w 0x28963d28e649153 0x932514c7a51e21 0x1e94192424d8f4a 0x28be3d28bdc864b)))) (q (q (q (w 0x2f4a351c7a50d45 0x1e942cf4a318f4a 0x39e3d280e68b3f 0xa4a519c7a51d3d) (w 0x1e9473c42938f4a 0x29663d28ab6948b 0x13ca445c7a51115 0x1e946c244f38f4a)) (q (w 0x29963d28ba294c3 0x39b24d1c7a51345 0x1e9461a4a778f4a 0xe663d2839894f3) (w 0xf7a058c7a50161 0x1e9447d43df8f4a 0x15e63d2857891f7 0x16da419c7a51065))) (q (q (w 0x1e9445545b78f4a 0xeae3d283aa9157 0xa922b1c7a50ac5 0x1e9422842a58f4a) (w 0xa7e3d2829e88a3 0x3cb23d2c8b11005 0x1fec41f883d0402 0x34ac08688bc9163)) (q (w 0x213245ec6470c2a 0x33e4220490d921a 0x29f62f1844094f7 0x377a3d4c7a911d5) (w 0x159253fc62d0a1a 0x2a2e316875f1b12 0x2a2a547ce5b1071 0x28aa54dc1f70afe)))))) (q (q (q (q (q (w 0x20f2515c647194e 0x2aa62b68aa59536 0x29bc2e28e351621 0x72c46c8bb504ca) (w 0x8e411080530a26 0x1ae43064ab58ada 0x2b3e06e8162956f 0x22e64d682571171)) (q (w 0x188a303c6070a4d 0x24a41104ad38ada 0x24a6406856d0472 0x2b9e67785c50a4d) (w 0x1f9c36682ff17e5 0x1fec576c60d1082 0x2b9c0e581ab1252 0x15b411c82210a26))) (q (q (w 0x18cc5548a471552 0x18cc309492995a6 0x33b455c461395a6 0x32541ba86470c26) (w 0x88455481cb1252 0x3c92309c56d0472 0x1b343f38af38552 0x184c41587fb0c1a)) (q (w 0x88455481ab0396 0x882309c56d0472 0x2bfe2b68239160a 0x296c57f8cf71c25) (w 0x33bc6258269156a 0x1455485130c26 0x8e4110804d00ae 0x24a464a83ed0c6a)))) (q (q (q (w 0x2032309cad30ada 0x95c3fd836515da 0x184c6ea81ab0396 0x14c55485131252) (w 0x184e2b682390442 0x13f231ac6470a01 0x210c5ac80cf1542 0x31ec305878d19ee)) (q (w 0x296e24780e91253 0x29c22d86350c8e 0x151c2e283650c3e 0x7445f785271896) (w 0x2aa4289857f09ae 0x13402b8009000a 0xdd44fa821700a6 0x187c2d585af07da))) (q (q (w 0x29e11c856d0c26 0x16bc1f689f50c69 0x8e42b686130c3e 0x3a454f892883a3) (w 0x15c2bf8d731a56 0x27d410b8327009a 0x29c12085af06e2 0x187c2d58aa90a26)) (q (w 0x74411c856d0c26 0x290c2e280a49253 0x296c2898a130072 0x90430f857f0c8e) (w 0x284c0638a9e94b7 0x7444948a5a818f 0x27d4029804d00ae 0x241ba845b07da))))) (q (q (q (q (w 0x16bc1b880a7018e 0x85c11c861f0b56 0x144c55480050c26 0x9a405240c78ada) (w 0xbb43ec81ab0f3e 0x31c0b180df0072 0xfb40538a1314de 0x27d42d785ab06e2)) (q (w 0x184c30f8327042e 0x1402b804d00a6 0x15b4289823903ee 0x33c42040399552) (w 0x18d463d8843014f 0x2b3c45c83ed0afe 0x29bc2e28c7f0016 0x144c11186070a8e))) (q (q (w 0x16bc1fa85ab1552 0x894195861f13ea 0xe611c856d0072 0x168420b80870445) (w 0x191c2d7842f07ce 0x31e01c82390ada 0x13643d980e305a9 0xaf441c880d0fce)) (q (w 0x1e140e58a051056 0x21944fd80090c66 0x14c20d8379083a 0x171c6618d8719e2) (w 0x89401c86470b42 0x8e4063861f0442 0x1a8446241638ada 0x58c330847b107a)))) (q (q (q (w 0x171c1bc8cc30356 0x1402985a10836 0x187c112822119e2 0x8e42b68647018e) (w 0x168411240538072 0x32542d583ed0c3e 0x15b411c803900a6 0x6643c740398c8e)) (q (w 0x31e0ca8dbc80a7 0x58e30e861f1891 0x25cc6818f4b0a4d 0x7460d5861d0a26) (w 0x744110c0c70fb1 0xc0c17f87b3101a 0x1f9c15485c105ce 0x1fec420860d0d9a))) (q (q (w 0x123441542238c3e 0x23cc18583ef08fa 0x27cc2ef85e5089a 0x331c17682bf053a) (w 0x904406861f0c8e 0xde430e883d0a1a 0x33ac2dd83a50356 0x14bc2c28583147a)) (q (w 0x2c4441d89d10a1a 0x20f42898269184e 0x18b43a88673107e 0x183c43a862b130a) (w 0xaf630e861f1082 0x33ac0d58cc31a25 0x320c642883b0a5e 0x1d4441f883d057a))))))) (q (q (q (q (q (w 0x88c30e88410c5a 0x366c0d742bd81d2 0x291441d803f0a1a 0xce40d2829d1a06) (w 0x321c5c08cc705da 0x6ac31589850a26 0x203413882511162 0x20fc07482230482)) (q (w 0x20f415e87d90402 0x187c3fd860d0d72 0x14bc67542bd8c3a 0x203445887d887db) (w 0xfd60d582410396 0x12361008e0f1489 0xc0c40687b30442 0x1f9c1548bf31192))) (q (q (w 0x6ac1f6883b07ea 0x1b3435c883f107a 0x210431687510c1a 0x136630f87fb0c3a) (w 0x7c424681630fb1 0x20ec68185270346 0x20fc41e851307da 0x1d4430686cd0d72)) (q (w 0xaa430e88410c5a 0xaf426c82f30fce 0x259a0b1c61f0ff6 0x28f42ef847f06f2) (w 0x1236323850d0862 0xcec1388b5106b9 0x2914652880d0166 0x11043ec85e703a2)))) (q (q (q (w 0x76429681f10ef6 0x123441d8d030a4e 0xaa40b1801705ba 0x136417987e70446) (w 0x1d444c28875057a 0x18b4315860f0cee 0x20f428988410c1a 0x187c3fd861d107e)) (q (w 0x22140b4825082c7 0x74635c86e704e2 0x20340b58a87117d 0x1ae41008a4503a2) (w 0x4ec33141d18c1a 0x7dc35380ad138e 0x98463f81bd0016 0x144c13481db1986))) (q (q (w 0x1f640d585150c3a 0x20e20f8c61f0ff6 0x314c79c88c5127e 0x5ac6c1816716be) (w 0x183445082d70c8e 0x18b433985bb083a 0x59e41f861f0ff6 0xb3405b8b8b0bd9)) (q (w 0x8142ed85df08ca 0x59c4e388910abe 0x14b40e881f10a16 0x6ac00b85270a56) (w 0x144c3128bf305c6 0x58c2ff883f107a 0x19cc30686cd0552 0x187431589850c5a))))) (q (q (q (w 0x59e28a861f0ff6 0x177c26e80b71715 0x111c244850a83a3 0x88e38b845483e3) (w 0x2dc15ec7770202 0x177c26e81d108ca 0xb1c0f8855f0bb6 0x271c448820503fa)) (q (w 0x261431686730552 0x119415e42cd8c56 0x176c2ef84dd03a2 0x20320e8c1f10abe) (w 0xafc17b81a904f6 0x8140fe81d084f7 0x261431686730552 0x74616680b30c56))) (q (q (w 0x2c1440683571e5d 0xb340b581d1063a 0xaa42ff883d0c4a 0x187c3fd860d0cee) (w 0x144c655827b0a2a 0x81470441d18c3a 0x9cc1aa8667063a 0x9a40f08365101a)) (w 0x144c655827b03a2 0x19dc154861d107a 0x74630f87fb0c1a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,53174921293816300060066955865673089034),(14,1121499123834839191),(16,963884132261617799),(19,15101321425),(21,623994323613987603633131610144),(25,6368939078482211457508002540953646),(27,16980386015),(28,16846266539),(30,76171514118675878886400139),(37,8117405149934361149586),(40,67103279127421206809239691),(41,1013416029835419671),(42,2515258979331053197700459567472688),(48,299616854535100679027463176198),(49,792357796324581029851909455904),(53,1126002722589606023),(63,11806425149670160793647),(70,108208011494538642077917263),(72,7600896313664087523350),(77,123160269013145),(80,2176963524517500731407),(83,136347831337052),(85,7600923335263932358715),(87,98967926169768),(88,309519165923645180187874066480),(96,118477903405421912725274630),(98,43433863675926),(99,12953444505),(101,8486502173637977514081),(103,68727597793372),(105,1062978719843836079),(109,64383048328715367900954771),(114,108208011521562439939965007),(115,1441187618644951069),(129,463901001343385614),(135,999917329071923347),(138,136901748514982),(139,117659959230615),(140,13577312604388663763017),(141,4464621008333423632416),(145,508960090113040416),(146,8486515702034012422344),(162,9150422813657874776121),(163,123709286916303),(167,508942496047685664),(168,279803768429039432424491483185),(169,111225787599529898595065903),(170,10552501480542980923424),(171,8154397715624180695176),(177,139105067270384),(178,16980385979),(179,9335183036760401051703),(182,157232310468630),(183,157232310468622),(184,157232310435854),(185,157231907782670),(194,1932092624492707862),(195,1121498574078812295),(197,106114684526745),(198,708163969235181989925675720736),(201,86447494099214436525146126),(206,10552542026688421429262),(207,111234457600773039487164461),(208,222104838832168),(215,31131758528153741401669642),(216,13208413748962376736809),(224,100616656707630),(226,13873068553797801017460),(227,33853944816841031007215656),(232,5132071150887749333121434896490519),(244,15101313181),(245,126455515504777),(247,815239504021627030),(248,7464223873909382567510261274902572),(249,68457533935395648085185730682323935238),(250,1085494516071604377),(265,8523364149784292212875),(266,71032730835096759883374730),(271,9150621010532305518689),(272,12953264174),(273,1751947539684941842),(283,136903090692231),(288,1581239),(294,12987192428367037726752),(301,596756922740564275981603750065),(303,792729752825872427),(310,14905478146905801613352),(315,4132304886632685076520),(316,4132358931477682290728),(317,788222297592225845),(320,106114751733806),(322,132503433502889),(326,14363025559),(327,132504104632497),(329,1049431627211735062),(330,9298244509318174482601),(331,8634008573885799587975),(332,75263233198863280224198671),(333,8486434621845811880075),(335,4612167936026800963631),(338,307042076919425948391274004518),(339,2029376059480614297610),(345,118209782390931),(348,116010692018355),(354,53198934889711962890010758),(357,1441187618846343197),(364,59822521210098784730594229708680224808),(365,113643491624268673533354039),(373,69521167511511578000433302),(391,1612425562709311558),(396,8855491110951476633678),(400,264937304471315608136763785234),(401,1414224295198343194),(402,824191721117319194),(411,8892172917275381571719),(416,1414162722144362522),(417,12282200097),(419,1414199006430904349),(420,9150404801458388541468),(424,9298194926832661831741),(431,1441187618913452064),(432,16980385945),(433,1441187618644951072),(436,105563317280823),(439,220457719136328),(445,3579060206902842753046),(446,8276050094276458852956317082550282),(447,13208337187768711700553),(452,12027736552154121953286),(453,9150512907648506642489),(454,6288141257870824840332470433357874),(455,1040455770481967273),(456,8892330556458223648903),(457,127008492937417),(460,37783101264017565820608544),(461,1040455773166362759),(462,1585320401054597152),(469,20106683047030483524803005841337024544),(472,1693419988130136120),(474,905332936777318548),(475,108203325476540737525571663),(476,7464550728467797665528642026471471),(477,517290344743233387603466977292448157933625),(486,927847086555775009),(489,14362787863),(494,10201079841),(495,36574175444396339576037408),(497,9150666051479267565703),(498,619041354937035052439163224224),(500,8523413693780991590574),(501,132505983885488),(502,13208413754460539248678),(503,1693419987324829752),(504,1000363755068018761908720402476),(505,139102583791803),(506,91282754872029202156544167),(511,1693419988130267224),(512,1504246261309063182),(513,66527433523256),(514,1504245711217672206),(515,8486502191235264553166),(517,14027415695),(520,960732746783178471124440047654),(521,968388282987135111),(530,15200626076826045120544),(534,9298280541413661450440),(536,544997684231733304),(538,76171219020329538498928782),(543,132506252378321),(544,1693419988130267192),(552,14020646961052125765691),(558,11437373171306787553299),(559,1657386792527921232),(566,8597218666330316988586),(576,826978101976098343806891646990),(577,1540279456911474758),(578,1540279456911474710),(579,1540279456911376406),(586,139104060407925),(593,12618689922693643943958),(602,9224214310602153345158),(607,4021822604765838245916),(609,1630361895557537869),(610,1013431426086076573),(611,96768432398351),(615,9150639005139001606187),(616,8117382631936224346265),(617,36270136028414079079350296),(619,623997044324487282064853745838),(621,916151800548483178192161341490),(622,112443752373287389384572978),(623,10551929466763308433433),(624,15090724729618744590346),(625,76170997641370311213834382),(633,123323420671523352985853984),(634,1585320401323032608),(635,720662262377963613),(636,428),(637,1612345298024603689),(638,1711436585126035516),(639,8301971678659351789704),(642,139103321718941),(645,1657386792527921200),(660,563013732344275036),(668,37783396483989687744757812),(671,1711436585663037500),(672,297139463225581012236298698758),(674,132506654941359),(678,1053968769124950074),(682,1053968768856514614),(685,1711436585662906428),(689,544988887064903712),(693,569520126145240954462455267481),(695,123709958054045),(696,20771641892937597656682705808196436000),(700,6490532023206920968054703158140934),(701,91277847448039477437923375),(712,33853944816841031007174696),(714,136353803870233),(718,15101190301),(719,1035945567408742414),(720,999913480378474635),(723,15101075631),(724,9298240006267967332527),(726,1932087675817869326),(728,623997346519053198424234623148),(731,549708249222767296874497179670),(733,1657386792259289136),(734,1693419986251063352),(735,53332488683552),(736,30790016974870),(745,1085497268139327661),(759,14905446625006609326090),(762,9335137998015014084814),(764,76473708756678421217968300),(766,9150666053128802877545),(770,37783396411922745173442592),(772,48384350666807),(773,413),(774,432),(775,420),(776,75264635367608206803747022),(789,416),(790,424),(791,2147696662),(792,11806208973589042167833),(795,9298239982621621100591),(796,108203325476540737525309487),(801,1116998272919207993),(802,53332220182560),(805,9335169526511544615112),(806,563013732679901276),(807,1139543212648366280),(808,139104396075184),(809,8634112159968179781670),(810,12987052816778656350240),(811,76473782453520594457075768),(812,1139543212648308912),(813,96722588789153246367678496),(814,9298240003512141021240),(815,213856219643910),(816,69521425946094037854437510),(817,216055242899462),(818,218254266155014),(819,213308745809960),(820,222652312666118),(821,224851335921670),(822,224853617901608),(823,74962293209700666021634190),(824,3449143),(825,3481969),(826,3514655),(827,3547451),(828,127008760193063),(831,3210107309380807507974),(833,3514649),(834,2139948428184489377798),(835,3318043),(836,1499200),(837,203426094538802),(838,100617059221639),(839,1058448728514551943),(840,123709957996701),(841,8855365002462174257199),(842,9150593972441799458873),(843,85765866651662),(844,216057524879400),(845,157240296472590),(846,220455571390504),(847,216059672625224),(848,58830784872486),(849,7785300018),(850,3186983),(852,100617461899411),(853,3186987),(855,1612416773058781282),(856,3350827),(857,100617059246215),(858,1040455771018895529),(859,76171514195260712253055156),(860,3547439),(861,118211460325511),(862,139104395993248),(863,3186995),(866,3350835),(867,3383607),(868,9261193369337891561550),(870,3547447),(871,596758433233301089616807788576),(873,123158188490785),(874,136349643186265),(875,1121528813467541680),(876,13872496542762679066649),(877,7785431122),(879,3416379),(881,123709823811744),(882,8228090130621367795851),(883,3547457),(884,53332488618016),(885,3099395317538511470598),(886,3187043),(887,32340795046248860879224838),(888,2957639),(889,222656742391880),(890,224306009833544),(891,3219805),(892,37782510950181813489213480),(893,3318087),(895,72846414644858892733243558),(896,3219787),(897,1581209),(898,3318091),(900,238053864243226),(901,3481935),(902,3514703),(903,134702188298408),(904,11437526291493953937430),(905,3285329),(909,3318099),(911,4612194978516896579613),(912,4280040989702083723286),(913,3449175),(914,3514711),(915,13208350699117684908079),(918,8486502190685306970251),(919,4575211411229903487004),(920,32989308665882),(922,1288077325875019802),(924,1612417316439253030),(925,1013430876330533017),(926,70729023460508926341406892),(927,1581236),(928,1441187618913443865),(929,563003285641101341),(930,8302003220902328230038),(931,1000367381845491118793814278184),(933,1049465170840576134),(934,544997684231667760),(935,3449191),(936,3481959),(937,1008919579114192929),(942,3416427),(943,3481963),(945,1581110),(947,1824024375511933004),(949,481918149437308975),(950,96218677321870),(951,12322934001327489499150),(952,1053965470992777249),(953,123158188458017),(954,3449203),(959,623996742093032377856596467912),(961,36574286124865180886564896),(963,12886179873),(964,623996742093032377856596476104),(965,37783396497502685851615297),(967,10200997911),(968,1288131758478589974),(970,105563586494497),(972,35738154827808),(973,9298244509318241452204),(974,58830784905258),(975,26391433527334),(976,11806208973589243494429),(977,1139543212648145069),(978,8855301948774091194429),(980,9150404799259365212192),(996,8634112159971266789426),(998,71032730835097308901007530),(1005,9298086840439994327101),(1006,9335178535360402374837),(1010,1139547611097440413),(1020,128646820257835),(1037,1139513522277163178),(1047,8634076139426088837262),(1049,123151208546336),(1073,100949475365906288218857546),(1075,1697889498870243350),(1076,121509860958351),(1077,2629919),(1078,29319734988387194905903110),(1079,12322888959833724805134),(1080,562985690770702365),(1081,842268799373861011),(1082,3449209),(1083,3088705),(1084,1441187618913386528),(1085,69521425950597084236365958),(1086,463901001410535438),(1087,12322888959833657655343),(1088,13872496542763753201752),(1089,113643491678320666228826199),(1090,11806425149669892284448),(1091,15033958433),(1092,123709488234656),(1093,544999332492271641),(1094,871584749913088801011032358944),(1095,32989308600346),(1096,32989308706842),(1097,544999334170386520),(1098,9150666051479267770566),(1099,16980582613),(1100,1540331134025130054),(1101,563012083009781840),(1102,1711436585998581820),(1103,14228791503),(1104,3547423),(1105,927841584635559959),(1106,1058448728514674830),(1107,11142297321521979711530),(1108,12987052816778924843040),(1109,1012672735236750103585097056288),(1110,13577366650333038387277),(1111,9150666050929243381857),(1113,842273747377684630),(1114,85766269542459),(1115,1441257446358351928),(1117,12282380311),(1118,9261387039519393898649),(1119,11142315338119512449038),(1120,8191178623677325320289),(1121,16174817433),(1122,113812808974422),(1123,1013431975842201742),(1124,11437526296992653131814),(1125,36573880323514957748928556),(1126,9224425981983864504492),(1127,1288082823433101326),(1128,927843781712404495),(1129,2629947),(1130,596754201993319784273983955086),(1131,132502963167313),(1132,1044962122311065775),(1133,9335178533710799323338),(1134,9298212957725321977899),(1135,132506252337312),(1136,139100771729562),(1137,3514721),(1138,1085491220153893021),(1139,12987052816778052313120),(1140,87971199107207),(1141,35737886392352),(1142,10470252679),(1143,102814874558598),(1144,86322065752122),(1145,3099395317540793450536),(1146,139103322103968),(1147,9298240005718076661856),(1148,139103322218696),(1149,128658296438834),(1150,139103321718862),(1151,3481903),(1152,122608097312922),(1153,37781330205429911982964758),(1154,1058472918575865991),(1155,2147663886),(1156,2398342472750273396758),(1157,13577348635934797389872),(1158,9298276029012705771609),(1159,96723215973969593341706272),(1160,15975704552955713871886),(1161,1396148323769171990),(1162,11142045110595588571147),(1163,3416445),(1164,1085496717980688557),(1165,213310893555784),(1166,1121528812326477993),(1167,16980361403),(1168,9298240005716868702286),(1169,139100771664026),(1170,842269349062525062),(1171,1058448728581857446),(1173,1414163272303042586),(1174,16779059407),(1175,72846525437937515333279914),(1176,76473450479738993033724076),(1177,1139547611097473246),(1178,1013416031513165847),(1179,8892344075503846113422),(1180,54407565547911714012545164),(1181,132504104575136),(1182,15101075609),(1183,131955220553809),(1184,1040432130981970062),(1185,1135009371148263485),(1186,8486340029205837258813),(1187,842269348726947979),(1188,9298212941231439749181),(1189,123709957939353),(1190,13208413754460270542886),(1191,36269877760486248263516184),(1192,1053968771675086944),(1193,116560246309013),(1194,102816149790859),(1195,932347939015483531),(1196,9335106446426121814188),(1197,9150670557827942449320),(1198,134702658117778),(1199,1035913683047768091),(1200,1035930179346415643),(1201,792357189906239797223871676448),(1202,102816619372691),(1204,8634076139426088599690),(1205,1072108970797933207916078432278),(1206,1711436585998450748),(1207,7626800101776549316084055187292256),(1208,15975704609030874193934),(1209,126456051392551),(1210,123708950945945),(1211,123709957578905),(1212,157239759601690),(1213,1318502717786347765770225310580742),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,15975173128199684227086),(1217,13208332681418425950255),(1218,3416435),(1219,11142887295272188502030),(1220,11142315338119445266446),(1221,9150639008432972570679),(1222,106114953084974),(1223,1666400589724663858),(1224,8633913992245169733770),(1225,1396148323836420118),(1226,1116976274834137143),(1227,9224214308952886018202),(1228,132505379938511),(1229,76171182126824892632924220),(1230,129205167014042),(1231,1126029114626760843),(1232,8855301948774091194416),(1233,792356587177400500631468638240),(1234,1139543212648317098),(1235,19647221518752543628550150),(1236,927847086824210465),(1237,6899906538517724053646),(1238,1121528813870399654),(1239,1020135437826175645975857856537),(1240,123151476981792),(1241,136900943093902),(1242,43433863675930),(1243,1135020363916157006),(1244,132506252443855),(1245,14020088508102268911676),(1246,139104932995279),(1247,1058467972115906699),(1248,113252852039706),(1249,7084252354570109820987),(1250,623994324019996187068288327853),(1251,32439284351002),(1252,139104597278907),(1253,61484056360821860128728594972676866118),(1254,7084387452663326171179),(1255,1121531011685253288),(1257,1053968769527603264),(1258,2039913),(1259,14832787602),(1260,1914056233065988110),(1261,123160135016604),(1262,12953321521),(1263,9261351021170822717648),(1264,122060220260487),(1265,123709957972128),(1266,9335174030108822708381),(1267,9150666051479267893455),(1268,1288077324331466777),(1269,8486466157489234174016),(1270,68727597629496),(1271,463919145969901590),(1272,11806479192865420607517),(1273,1666460512773005362),(1275,1058470170803527855),(1276,13356005721448725102666),(1278,1121528813870252208),(1279,12953297049),(1280,132505110650929),(1281,1020135437826175646525613670425),(1283,1126034609567867050),(1284,1139548161323180205),(1285,1288061931168702486),(1286,999913480378343563),(1287,9335178530411660304589),(1288,13577312604388730871887),(1289,1085494518957400233),(1290,544971292731113504),(1291,58830449360938),(1292,36574175444400737622622240),(1293,1288077326143430681),(1294,563013732679901244),(1295,1139534414675976345),(1296,96722736381154319414001696),(1297,13577925168710816768108),(1298,1745010702),(1299,136903493255336),(1300,48384350666774),(1301,9261301471128218878152),(1302,436899747295928345),(1303,8634112177562647789606),(1304,14020088509751536082989),(1305,35738154893344),(1306,569519823360496332880223518854),(1307,1035928531555958952),(1308,123155772538913),(1309,130307229204685),(1310,13208413754460270772294),(1311,14161469587),(1312,16711999657),(1313,8560329705974331457736),(1314,481917599077490714),(1315,136905574195431),(1316,118207566995527),(1317,1080992019110232231),(1318,891425031574052344718489616454),(1319,1396163716999209010),(1320,824258249356419210),(1321,127008023134415),(1322,1121528814205984976),(1323,563012083009585200),(1324,14020088509751939129436),(1326,999917329071677587),(1327,11806479192865622130720),(1328,7464550728467797728579036809797680),(1329,76473708761179823164465352),(1330,960756330244797690802749276192),(1331,8634076139976448901318),(1332,9298244509318241714380),(1333,846851936088311591789258203212),(1334,1842040971433844776),(1335,130304208887976),(1336,1053939631262097546),(1337,1085491220154384541),(1338,579425459811504062688765771947),(1339,97311141593120),(1340,481918149437284378),(1341,7626810005599242411798720026673208),(1342,1693422187489067064),(1343,59380809392170),(1344,1085468127255675049),(1345,12953444509),(1346,76171551088751611135893706),(1347,1581105),(1348,792727003308638254),(1349,126451085828138),(1350,203426093613138),(1351,136354474958935),(1352,9335137998015013961932),(1353,33853797224871843798065196),(1354,1414163272303001629),(1355,203421664575586),(1356,111834272093205015187308572),(1357,130307564331115),(1358,11806425149670160719904),(1361,2039925),(1362,130307833249963),(1363,562985691509030944),(1365,827042477460455760500823244872),(1366,25994783138088232987738118),(1367,139103053611165),(1368,16711999689),(1369,37480832969660159670714408),(1371,303),(1372,122060220825798),(1373,1085494518957547718),(1374,1126034609567867034),(1375,15772401851),(1376,1058470169796796572),(1377,132506990485703),(1378,132506990485680),(1379,999917328065290393),(1380,1504253408134668358),(1381,123624987840968476690931730),(1382,1378133375638200343),(1384,100957481266335730660638790),(1386,1630361895557636173),(1387,12987016787981637378080),(1388,14020088512500718198876),(1389,127008761258150),(1390,136905372369068),(1391,96718677764131256539545629),(1392,118207768879242),(1393,127008023109782),(1394,131945757810735),(1395,596758736424482141547269578918),(1396,122060220801225),(1397,9298244509318174744777),(1399,16712007797),(1400,32038452901873012317683722),(1401,1396163717200535590),(1402,8560329705972183711912),(1403,127005875159175),(1404,188022327394323),(1405,9224457533572756660429),(1406,842273747645841542),(1408,16712081639),(1409,16712081609),(1410,1581231),(1411,139103993299117),(1412,1666460520423522354),(1413,15101190297),(1414,1581102),(1415,11806479192865622065184),(1417,162179173138438),(1418,7261399777570449922926840881152070),(1420,1004405533523198098),(1422,1126002723395109034),(1423,12987016787981905813536),(1424,17531343052985563827470346),(1426,842273746773524627),(1427,1612416766616059942),(1428,17531416866987303042629638),(1429,8486466127797655748697),(1430,118210788769875),(1431,614087780911395617997314596928),(1432,16980467934),(1433,16712081577),(1437,9298280541413661376712),(1438,13577366650333239771216),(1439,619041052521112706395909251211),(1440,1288059731944095769),(1441,12282150951),(1443,1135012669683630113),(1444,15053052124237174284313),(1445,9187564044322335940742),(1446,132506990543021),(1447,132506923434157),(1451,14430101705),(1452,7600923345158597246998),(1453,69520835551190734189486122),(1454,1842034374364004401),(1455,1288077325875019790),(1459,1581213),(1460,616566683599807453082953302169),(1461,9298244509318241714379),(1462,74962256293718160435380270),(1463,13355924648406880313355),(1464,9003092098889591480527),(1465,8301971678659351879822),(1466,132502896590990),(1468,127005875372078),(1469,12282093703),(1470,9335178522162235793576),(1471,911198831170329078187952701488),(1473,76473708761182573218447534),(1474,16980582581),(1476,69521020050158875686846614),(1478,999917328065159306),(1479,118211393020039),(1480,32038674276311596202786826),(1481,1126002722925133963),(1482,16174817326),(1483,1058448728716075162),(1485,96768767647759),(1486,1116992771535577142),(1487,224854087524358),(1488,11806479223652350337056),(1490,1747432393037717551),(1491,123709890822301),(1492,1053937981793214605),(1494,1819489987075645487),(1496,1126029112009679002),(1497,129205167055002),(1499,1085463729074946190),(1500,8191286724913870004363),(1501,8486322025257252274310),(1502,896312544523829383),(1504,96218407903247),(1505,132502896558222),(1506,1044962122311000233),(1507,13824811023),(1508,1013431976714690720),(1509,623996742093032377854448730280),(1510,990879889489027212),(1511,8228090128972100378763),(1512,113809252540550),(1514,1040428282691272873),(1515,137451504222355),(1516,128658364219558),(1517,91276150149420264703877134),(1519,134702389682322),(1520,9150670557827942441133),(1521,1288142746280001558),(1522,98416425255046),(1523,9298280541413661024423),(1525,127005875363990),(1526,1085495065290580110),(1528,132504104468526),(1529,1396148323836420134),(1530,1040455773166624934),(1531,69823804979453883109982342),(1532,25390246454815972804149254),(1534,1080949679992610849),(1535,164380478373928),(1536,9298167937122211668057),(1538,8892393616750088159393),(1539,75566534713555744942579881),(1540,16174817453),(1541,72544146395566073649102998),(1542,127008760782983),(1543,8486511180284925698087),(1545,916151798998420677817390448690),(1546,128657693171850),(1547,16711852243),(1548,15704318051),(1549,1049465171377447046),(1550,8707673947492133757067),(1551,16711917781),(1552,136349642924089),(1554,4787230567801684267853193982386351),(1555,102266863739049),(1556,9335178522162168692904),(1557,1540279456911474743),(1558,10201341985),(1559,927843788289327131),(1560,1080966175620202523),(1563,562985691509047338),(1564,623994324019996187068288327850),(1565,4726370957172189611122971573862534),(1566,927847080649941007),(1567,164378196393990),(1568,6899902037667010003090),(1569,1126002722992414890),(1570,1126032410544562349),(1571,1139547061005803700),(1572,8633913992795529773222),(1573,8523413693231168536710),(1574,8855473083357954695207),(1575,127008760971335),(1576,9335169526511208620205),(1577,12215058455),(1578,1139539913509036205),(1579,1126002722925289626),(1580,614091105900292574227858055366),(1583,1130531065322496166),(1584,968374537145409671),(1585,8670987641421523443850),(1587,138548934877277),(1588,9298172445125791449244),(1590,6899902037667010003095),(1593,8191196638075767971982),(1594,16711819465),(1595,58337570675922776699854991),(1596,106113140965524),(1597,138553498763357),(1598,9335178538109181444277),(1599,1040455770549117063),(1600,792729753094504583),(1602,127005875372207),(1604,102815948193838),(1605,9224457533572756398253),(1606,9298280541413661114535),(1607,8117490718327281238164),(1608,139104932692168),(1609,130303873360038),(1612,118210050842771),(1613,111225640025577860217970735),(1616,1121528814205984944),(1617,1085491220154384596),(1618,11585037196439035723823),(1619,8486502189586064195784),(1620,13355929156955920621615),(1621,1121523315976298665),(1622,13872496542763753201720),(1624,1288131758478589966),(1626,1117015867252736089),(1627,129204428857483),(1628,106114617516192),(1629,2877899250978160459782),(1630,9187564043223428407462),(1632,8597218688323167076558),(1633,96768768655499),(1634,16443400338),(1635,102266863780006),(1636,128104850071694),(1637,8634076139426289926282),(1638,9298280541963685331113),(1639,12618608822715979259926),(1640,8633913992245639692430),(1641,1121531011081502901),(1644,927841582420713487),(1645,14832787611),(1646,1004420926685913241),(1648,8892389088408227872910),(1649,139104396075228),(1650,138003139313814),(1651,932356183070220359),(1652,1049437680969285774),(1653,1612347497450889254),(1657,623994324020014200917109104779),(1658,13208337187767973437478),(1661,1135043459364593742),(1662,9298194954321929101383),(1663,74962293209700666021634215),(1664,96768433111086),(1665,9150666051479267508390),(1666,9298276032309361516649),(1667,842273745901011078),(1668,1612380483001057383),(1669,9224214310600743927942),(1670,14462490573459618586630),(1671,83571004416057),(1672,138554170392762),(1674,1121523862846480534),(1675,1581089),(1678,1135024761962668118),(1679,12885696545),(1680,1288115259294613518),(1681,707149814161375372),(1682,68727597662268),(1683,544988887132012576),(1684,1612416766884765734),(1685,118209782366361),(1686,129207717519547),(1687,1139548160853246125),(1688,1035933474257379361),(1689,544988887400448032),(1691,842273747646120104),(1692,138554908500148),(1693,1135039055613829232),(1694,18438258805648117498970122),(1699,15101075613),(1701,224852074258438),(1702,1841985993033531402),(1704,6899906541816393212043),(1706,9150449853955188408377),(1707,13356163207),(1709,842273747176317063),(1710,4612194960923368480800),(1712,139104597409979),(1713,9150666030035837517881),(1714,96718677800160054364004384),(1715,1080977167783157775),(1717,76171551088751611135533226),(1718,16322417233370934451429382),(1719,1504246261309030447),(1720,127005875388591),(1721,1040434330542112918),(1722,12618036865563303231567),(1723,62476251402708055010567876863376916520),(1724,123708011577497),(1725,100617059377302),(1726,1126002722925289619),(1727,14967038030),(1728,102266863665299),(1729,10469466139),(1731,1974465),(1733,75264524642109965081100456),(1734,117659959230487),(1735,1288072927291637782),(1736,96768432914478),(1737,1504246261309030414),(1740,9150620988537844391975),(1742,132506722099376),(1743,1035927976699158551),(1744,8486322025807343861928),(1745,12323366372182095224911),(1746,1396163716999208998),(1747,6125438744705404038538038238920710),(1748,1612416770911297606),(1751,1819518574713471015),(1752,968358042658816138),(1753,1008919572671488015),(1754,76170591731917752355733652),(1756,222654258888719),(1757,1035911484024561697),(1758,12953444512),(1759,12953428128),(1760,1067467472507240590),(1761,129204361674891),(1762,1824026575072108616),(1763,6368939076971017257972522568499240),(1764,1630397080600928330),(1765,747805852612901954708832616486),(1766,12081045679),(1767,1837537373954220104),(1768,127005875183751),(1769,13429788193594314154028),(1770,74962256293718159898493070),(1771,837770148085883052),(1772,6125540257300004097690147737665578),(1773,891425033308082321392344514600),(1774,9224430507023834407051),(1776,932341891634380939),(1779,563016481458970684),(1780,932341341542989970),(1781,824255500577259655),(1782,213858971246598),(1784,132506990682288),(1785,72844680538322124993282214),(1786,132503232192687),(1787,15101190177),(1788,15101190304),(1789,123709018079325),(1791,123709957603485),(1792,891425031574052344718489354278),(1793,121504424468540),(1794,1126029114627145771),(1795,123709958029472),(1796,213858702778378),(1797,132506722099393),(1798,11437526291494759424041),(1799,767614100285683728870908674075),(1800,136189122091238943172161781766),(1802,2176950012070290743302),(1804,1139543212648169648),(1805,1085495068646301872),(1807,53330676514872),(1808,1121528814004240556),(1809,8117288054694580748427),(1810,36271058496239748084465688),(1812,16174710961),(1813,1837521980254421017),(1814,9298280541413661106343),(1815,29319734988405886872133638),(1816,1139548160853377200),(1818,136901480063142),(1819,1288061931168702478),(1822,117657945956491),(1823,936862535235256395),(1824,492749472607348385689250130003689879191592),(1825,28110587807869520008265734),(1826,11142090152090762821673),(1827,9187564045425672847533),(1828,1010267275345448851108805279782),(1829,7261399777570449922909246547361830),(1831,2398310943704054120463),(1832,12282282007),(1833,123709958095001),(1834,157240564826126),(1835,11437801047356919398438),(1836,93700975234428414368088119),(1839,1126002723059507354),(1841,19646963250823611354791942),(1843,1067475719784079514),(1844,96768164479022),(1845,3288653839),(1848,12214525975),(1849,1139539912234213546),(1853,123709823778969),(1854,134702389682331),(1855,160950038866115298091547713542),(1857,240188477950899200426019979293),(1858,1126002722790916142),(1859,2914846787819471519759),(1862,932341341542989959),(1864,74054934541520611004530822),(1865,1135012667334762560),(1866,136343804387383),(1867,1040455772025577647),(1872,129204361732238),(1873,102816082665614),(1874,1117021358502240355),(1875,132503030800430),(1876,100617059377294),(1878,1288129554824822810),(1879,307042983687456023622700843014),(1882,121509860958346),(1886,968374536742699155),(1887,96768432128039),(1888,93469629595694),(1889,12483526683),(1890,9224475521579362877594),(1891,10551929466764516515865),(1892,139103322226845),(1895,139104932995150),(1897,11437526309087952166950),(1898,1013424278790733981),(1900,15101321294),(1902,1288077326546059289),(1903,1932092074401251350),(1904,3506368),(1906,508942495779250208),(1907,1288072927291588630),(1908,1004420378473799833),(1909,8671005655820032925834),(1911,132506990534832),(1912,7674638264415596781703),(1915,1080969475833340078),(1918,11437233557518913028111),(1919,1139534415682838681),(1923,136904701665447),(1924,1085491220153868441),(1926,1837521980254511180),(1927,563003285104230429),(1931,3408064),(1932,68723839205405),(1933,1053947876390813729),(1936,138542827675677),(1937,33853944816850376856051752),(1938,1396163716932059174),(1940,132503030833198),(1941,9335169526511208628397),(1942,11142342363015744405542),(1943,2398342472200047820814),(1944,9224430507025914781835),(1945,195614173428622344027323498511),(1946,2914878330061172637728),(1947,9224214303454052630666),(1949,1058448728514699406),(1953,84122707067023),(1954,139103053258848),(1956,1504245711217672239),(1959,4612194984015663063088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2497047 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f644c4816b1489 0x187441e82dd03a2 0x1fec30686b90552 0x161470a41d18c3e) (w 0x18b43398e6b0a16 0x9c41b2880c857b 0xb1c15e88bf04d2 0x1ae40d98a45194a)) (q (w 0x1b3417381dd0cee 0xd5418e42bd8c1a 0xd94130880d03ee 0x98630f87fb04d2) (w 0x20341ab80131e5d 0x13742af831d160a 0x19b4352877d037a 0x98428585850cce))) (q (q (w 0x152c15e87d904f6 0x6ac0ee85270a5a 0x14540b381d105ce 0x20fc41e85130c4a) (w 0x1b3415481630bfe 0x18b4339860d0cee 0x1fec30e862b130a 0x18540b141678c3e)) (q (w 0x59c41d89f30bc2 0x187431589850552 0x58a0b3c61f0ff6 0x2e1466341d193aa) (w 0x1d440e88ceb0356 0x187c30e883d0c5a 0x7460b387e702c6 0x187c30e8ab707e9)))) (q (q (q (w 0x74441d81670fce 0x98671a8cc683a3 0x58c0b387e703a2 0x109c0a841678c3e) (w 0x204c39387e082a3 0xaa452241d19022 0xaf666d849084f7 0x14fa0c1c1830e85)) (q (w 0xb362f1896d097e 0x394a147c28f06d5 0x1b8a1aece7b004e 0x1422070c0e102b2) (w 0xd601a8ba7012a 0x15ba04ac0e1024d 0x11242e940e189ca 0x56630f8d2e824f))) (q (q (w 0x168c1bb84431699 0x111e0d38c4687eb 0x12a224c1750d79 0x11e43698065179a) (w 0x1b4a032c1750c82 0x2b141fa8065099a 0x24ec2d18291088e 0x2032032c1750892)) (q (w 0x361c369429185fe 0x27942a7812687eb 0x112403283f50b46 0x49e15487fa80cb) (w 0x9fc6c543f591f6 0xfd4224c1a31942 0x190458385e10a26 0x1f942d182d702b2))))) (q (q (q (q (w 0x2abc5618aba82b3 0x564504861d0a26 0xbfc2e043f58b46 0x3a43fd880d0552) (w 0x12743c14479891e 0x1b3c20e8ec91072 0x191c032880d05fe 0x19042f08a091812)) (q (w 0x12260ac85a307ea 0x111c24484791055 0x11c45048c090c8e 0x19040ac81a70bf6) (w 0x56442085a307ea 0x20142bd885287eb 0x1fd42bd881088f3 0x1ae44d18479142a))) (q (q (w 0x1f64134860d0dce 0x30241fa8c511e56 0xb5c2238a090c3a 0x5660ac80650b46) (w 0x1fea1fac8b51465 0x3a541fa44478c3e 0x30240ac8065101a 0x83c6f043f5888e)) (q (w 0x11e619e8890888f 0x2032244c61d1079 0x183433b831d116a 0x68c6d081f70552) (w 0xfd42248c0902b2 0x168c16b861d0a26 0x257c3a78726891b 0x12343ec827b0c1e)))) (q (q (q (w 0x11240ac85cd0a5a 0x168c30e851307ea 0x1e7a246c48905ae 0x8044af84bf836a) (w 0x9a413f87d904f6 0xfd42248159091a 0xb5c2d1861d0a26 0xb6426e43f58912)) (q (w 0x1a7433687790eb6 0x1fea16cc2f705f6 0x392a1fac61f07ea 0x12360da848984de) (w 0x13360d1820d1b41 0x29dc266848d0fb1 0x89c16b85b311d6 0xa8416c860f0e9e))) (q (q (w 0x1fec6b085e10bb6 0x168c11386250b66 0x183c3ba874f00ca 0x1e8c4de8a90891b) (w 0x17fc60c848c89b3 0x3024406851109b2 0x12361fa8a091076 0x257c3e784791021)) (q (w 0x269460c82d888f3 0x1e8418e82ff03ee 0x89c31285b3067a 0x1b9c154851100ca) (w 0x1dd43a7860d0cee 0x302424684790c1e 0x196604880d02b2 0x28242f084d91531)))))) (q (q (q (q (q (w 0x11e403285a30c76 0x1234154860f0eea 0xfd460481590a22 0x18fc22289da80cb) (w 0x150c52a85130c9e 0xd7a224c5a30892 0x282223cc44110ee 0x56416b80650892)) (q (w 0xbfc23c406587ea 0xfd623b812882b3 0x20e2224c58f09f9 0x10c223bc7cb02f6) (w 0x2845124431893a 0x1f2c0bb87b288f3 0x5dc0bf8f4482ef 0x5de01b8eff0f66))) (q (q (w 0x5fe2878daf0bb5 0x1b6a0bbc17708ed 0xdfa235c44f08d6 0xc0c4f6437f875a) (w 0x144a246c8431082 0x13660058c4b0436 0xd7a2a3c9050015 0x3b7c27c454b85fe)) (q (w 0x15be4cd88168adb 0x15ee4a189c31031 0x16164dd89170c55 0x82a2c7c58114fd) (w 0x6ac6d2422d845a 0xbfc24e8a188b57 0x446088868c8b5f 0x39522e2c1510dd1)))) (q (q (q (w 0x106a2e3c06d01d2 0x2e3c0648bd109d2 0x17b607489068ba7 0x17ee4018ee50fe9) (w 0x185c41f852d0771 0x177c4a888af112e 0x182c30787690eea 0x84c17687d9053a)) (q (w 0x13a4120844d04ce 0x28ba109c471083a 0x212c42488450a5e 0x6ac5258617043e) (w 0x2e3c274821316e2 0x10f421b851308e2 0x13a420c843b113e 0x174c02d83cb0102))) (q (q (w 0xa340648b8f0016 0x13c02c815c8427 0x84c245828c809f 0xee60c48e228427) (w 0x1fd221bcc0110c1 0x36c22bdc57b1286 0x1fea2e9c28d0192 0x210c25b87b31c5e)) (q (w 0x3a431786e90c8a 0x107455f8839001a 0x84c2e981130d76 0x181e14684e90192) (w 0x20e4309c6d50c89 0x1aec20e8607112e 0x32410985d30226 0xa34274848b1572))))) (q (q (q (q (w 0x181c2e98c2c8c0f 0x122c27489bf1072 0x20bc6f045d3851a 0x13a45fb825b0112) (w 0x20bc5dd425b8a26 0x2e3412d81d70112 0x3b0c317425b89d2 0x75e5fb81d68c0f)) (q (w 0xa40eb8b710535 0x1b4c1438de08c2f 0xee40eb86170c0e 0x20420d805b00b2) (w 0x2e34014811304b6 0x324662821301d2 0x11bc23985d30a26 0xa34274848b1572))) (q (q (w 0x22441782668103 0x96e1dc879083af 0x57402780490835 0x96c0ba84770093) (w 0x1f9c05087fa809f 0x19d4027813102e6 0x44c0eb87d909f2 0x11cc06480e9000a)) (q (w 0x13a42458ab908de 0x84c2e9828d0102 0x57404b836a809f 0x42c2098a390ee6) (w 0x11bc23981750016 0x122c55c8375079e 0x5242e9828d09d2 0x184a040c0c9009e)))) (q (q (q (w 0x105420e88390c2a 0x20400580230216 0x324662804f079e 0x13a42458ab906ea) (w 0x106a027c5d3051a 0xf3c064800b0046 0x13a42458ab906ea 0x122040c5d3051a)) (q (w 0x1260ba84770282 0x31ec4d8841d14cd 0x18bc09883b91392 0x20400281130092) (w 0xdd4239846f009e 0x3240748ab9198a 0xa3424584e90426 0x275c28040498ba6))) (q (q (w 0x13a402480c90876 0x8040814049851a 0xfbc2f18436809f 0x16645e540818882) (w 0x25e4ad85a512b6 0x288a050c0f30e21 0xd5c72c40c98bc2 0xb2c4358a0a8217)) (q (w 0x452089c17901fe 0xb7447541499ab6 0x294c0248ae282bb 0x3b7418b8a4e8093) (w 0x2c3a0b9c2fd0e82 0x75e19f8a5f0066 0xbfc1b182690ca1 0x96e3a8862c8427))))))) (q (q (q (q (q (q (w 0x2a52146c22b1721 0x2f040b842cb867a 0xdae37388a106c6 0x348a1dcc27112e1) (w 0x3532026c057009a 0x191c199405781d6 0x105631085128827 0x320221dc3dd1019)) (q (w 0x29242ef427d84fa 0x179c54944778a32 0x752245c3ef0762 0x36a2e9c8a51e76) (w 0x32d451640db88ae 0x12b42df445789da 0x181e7218484895b 0x28ca2e2c3590b89))) (q (q (w 0x182c36e8a9d1ac6 0x20941c58ee48c27 0x183403d89808c2f 0x185c31ac2710c67) (w 0x1cc32f463b86a6 0x114704407380f2 0x2e940398255136a 0xb8450a80b50586)) (q (w 0x313442e8d6305ca 0x19c430b863b0fde 0x184c31688ff0c1e 0x1140b7407386a6) (w 0x2eb47048db904aa 0xb9405a82c3174a 0x19c447f8675071a 0x18b427c8613142a)))) (q (q (q (w 0x1fbc1218c4d0c1e 0x1e61a98d6310ba 0xe360748ae31055 0x19d43f7890716be) (w 0xb0c333463b89f2 0x1bc17282e11c12 0x9ac137863b0492 0x183c3098a150ce2)) (q (w 0xd4c6b1885d0fde 0xe9c1ff407980f2 0x338a29ac5350a32 0x96c28d45f58bea) (w 0x18ee24e86548c27 0x191c631899f1725 0x18640f681148c83 0x193e75481a883db))) (q (q (w 0x195639a81311761 0x19ce6b7870d1dc1 0x19d435ec2471c6d 0x200c27c89a1111e) (w 0x20545fe87a50fa6 0x1b8e3ad853c8d9f 0x19a2033c0671a45 0x293c1738daf0372)) (q (w 0x393c3cf471181fe 0x1c5e31688ff1312 0x2523a0c50d10ad 0x6d40504035806a) (w 0x2862738bc8812b 0x205232ac6210ca9 0x123a3bbc8490302 0xdc764477b89ca))))) (q (q (q (q (w 0x1e160a58ec28f07 0x24ca3d0c61d11b5 0x1d433547a3806e 0x1f965ed88788fa7) (w 0x19d437386b902de 0x223a412cee10c1a 0x37e43694865826e 0x8ec02e486b82ea)) (q (w 0xaac173405d841e 0x36042968d08841f 0xc8442d488f8c32 0x2fac08284d89163) (w 0x3cd47358912916b 0x22fe0e58cbc9173 0x61212dc25b19d5 0x222c2e084f90bae))) (q (q (w 0xb8a079c30301e6 0x61617f83b10bae 0x1bfa171c1ab0d41 0x37aa1d8c1cb0516) (w 0x3b9447587d904d2 0x175e120883f0876 0x94c13481970151 0xbcc0d581eb00f6)) (q (w 0x9c35981090fb2 0x30842eb46ff9db2 0x18b447f8b7b0dfe 0x10ea2ebc241101a) (w 0x182c36e865b1ba2 0x210c3fd883f067e 0x1a242eb80370482 0x3b1c6e887b28baf)))) (q (q (q (w 0x13944158ee10cea 0x90440684e7103a 0x1bfc5e187d88dff 0x222e2eb8b7b039e) (w 0x147246dc1c91785 0xbcc0d582531402 0x1ec76387b30212 0x23fc3a888db0fb2)) (q (w 0xe0427c862d0cea 0x904406881d1076 0x20ac273802711b7 0x222c2eb8b7b09ca) (w 0xd3c18586668baf 0x1b745d0879911d6 0x61c2eb488b8c16 0x357446d883e830f))) (q (q (w 0x3b1c3d548db9086 0x5f446d47ab8fee 0x3b8433a87ab0f66 0x139c01382410fb2) (w 0x2dec272882b006e 0x61e3468af7030e 0xa46638e350bad 0x61e120880d030e)) (q (w 0x2fac6ab868f17b1 0x61c37f87d9039e 0x228421d8be2839f 0x3a408482410c1a) (w 0x356c2ebc2f309ce 0x64405146ff830e 0x29c411d83330286 0x9c3238007000a)))))) (q (q (q (q (q (w 0x3cda051c243030e 0x93c0fb823b89fe 0x9c3238007000a 0x93e30686b9030e) (w 0x2a4572823f1809 0x139c0138c3d014a 0x1c002823a814b 0x7dc0c380270c8e)) (q (w 0x28c12780a504aa 0x175c0d581eb004a 0x183435c82430482 0x1bfc10a86ff039e) (w 0x14440c384e7000a 0x83413e4025839e 0x61c01287d90392 0x1d440728ed88147))) (q (q (w 0x5240e784e50c5a 0x2f0a051c1870146 0x28c0e480838106 0x1f6477580250fb2) (w 0x139c0c381cf004a 0x8c3464025800a 0x5b418485788047 0x28e553833b0f7e)) (q (w 0x2961c08af91d0d 0x1e6447580a30ff5 0x183436e88a10d12 0x994134800d0c16) (w 0x2294346810901d2 0x1a22011c1c90046 0x1a34084802307ba 0x187401286488047)))) (q (q (q (w 0x30c436740238046 0x2a61e08b6e8147 0x61e18e8045063d 0x5f442489770f75) (w 0x73e40a8bfd0302 0x1fd210ac9cd1025 0x60440c423b8302 0x93e25880ce847f)) (q (w 0x19dc4c983570639 0xaa4307860d0ce2 0xa961528a7e84fb 0x13e218fc57f14fd) (w 0x249a1abc3810b5a 0x37721eec6410a42 0x191c72f44ff8c8e 0x16b65708f428a43))) (q (q (w 0x175e49588d30a95 0x195a367cc551389 0x2c341b446578962 0x47462987e7018a) (w 0xdac143880c8dff 0x1f6403681ab04ca 0x1f9c062890705ca 0x1b3408e86ff18a6)) (q (w 0x35409046ff8c1a 0x37b42bc867d03c6 0x1fec3c286310272 0x129c11781c9096a) (w 0x3c1b1835f06d6 0x3560988241101a 0x299427984ab1b9d 0x3a1c5c2833b1086))))) (q (q (q (q (w 0x197c3c687370dba 0x35fc03b80710cd6 0x1e1410b84128243 0x6a4159800b0242) (w 0x4c433481a1044e 0xc24182806d1d52 0x1dc06a830d1082 0x19d4317890700e2)) (q (w 0x182c36e868109f2 0x90440686470c1a 0x1bfc06287d90392 0x1b943fd41219afe) (w 0x48405681390016 0x3aa431781310392 0x3143ec890700da 0x982090cd7f0dfe))) (q (q (w 0x210409081e3822a 0x1c403b80d5061a 0x314483862f0fb2 0x1a0436e860d0c8e) (w 0x203427c86750c16 0x3566bf86ff0482 0x27b42de841f0e5d 0xc342568d2711ce)) (q (w 0x1cdc08e88410daa 0x1e1430a860b0f02 0x69c17782b10e1e 0x1bfc120880d034a) (w 0x48606a80e91afe 0x107c20083d70dd1 0x522184c4f90e1a 0x107449f85cf1cce)))) (q (q (q (w 0x1fec20082691a16 0xec09d804706c6 0x191c36a886d023e 0x3b4120880d023a) (w 0x13ca253c16b0262 0x399c42187fb173e 0x17442a881a90b46 0x280c71488410b9e)) (q (w 0x2b5c1ce883f083a 0x5ac0908309094e 0x182c39b86dd0262 0x90440684f90e1a) (w 0x3b42748d7f0dfe 0x2a2c41e412181aa 0x38640e58aa4894f 0x2f0c1458b750b9e))) (q (q (w 0x13cc41f841d1086 0x2df2255cad7073a 0x12dc2638843170a 0xd8c37482690962) (w 0x1b54436811f083e 0x1f646bd80570956 0x5bc4da806d00e2 0x35407480ed0242)) (q (w 0x1b7408e8647101a 0x13e433a860b0e6e 0x15e6bf86ff0482 0xabc18282c306bd) (w 0x3b0c191854c81ab 0x6244d58263196e 0x4a4095808f0132 0x177c22d800b08e6)))))))) (q (q (q (q (q (q (q (w 0x23e359844d147e 0xb3c0058bcf0575 0xdcc1da80c312a6 0xa740478491073e) (w 0x26c2748d2b0d66 0x23e66e810d09ca 0x23a04cc93f1b25 0x183430786770eea)) (q (w 0x30e0868bea811f 0x1ecc04784e50136 0x76c1d5408f80ae 0x174414e852d05c2) (w 0xbfc50a82690662 0x48620e860d0d9a 0x20340d582ff05c9 0x13446e6818b04ca))) (q (q (w 0x12bc25c87cb0312 0x119c25887291236 0x62457088e88317 0xccc3e58b93124a) (w 0x37b405681330ff6 0x1dc0b5818b0cbe 0x26c323806d00e2 0x11ec6bf80570f66)) (q (w 0x4c430686cd09ca 0x3ec07a8bf88317 0x62c48383090802 0x191427c870d08ce) (w 0x22e20c5cd7f0dd2 0x3b1215dc60d0d9a 0x315c30c86151992 0x31c40682bb0ff6)))) (q (q (q (w 0x21046c9806d02d6 0x4c40c588e7074e 0x15c3d9809b0c8e 0x1cdc32284e51afe) (w 0x31e27c870d0c16 0x2e14094818918f5 0x186430a8ce905a6 0x26c75184e50136)) (q (w 0x29fc555412989ca 0xf5c1f081f7107a 0xbfc37a89631442 0x191c094884111ce) (w 0x35fc02b87b30136 0x1cdc36e84e508f6 0x119c27c870d0c16 0x4a637e86450dd2))) (q (q (w 0x1ecc09487031019 0x18f4421412980ae 0x24ac35186270bc2 0x115409487fb0552) (w 0x183433b864708f6 0x191437484670962 0x1b431780f501d2 0x1c7427c867502de)) (q (w 0x3ec07a80710cd6 0x35fc063862f02de 0x302063c4f90cea 0x31c3f340c18cc6) (w 0x23c3f340c7811e 0x19040fb84a68253 0x62e2bf8511125e 0x191c09088c31019))))) (q (q (q (q (w 0x107414589fd1082 0xfec6e484c68243 0x20f4090813102de 0x19d420f818b07ba) (w 0x1744316875f09f2 0x107414585cf0afe 0x7dc2634121927e 0x13e433a816f138e)) (q (w 0xcec0ed82768317 0x152c50a88c90672 0x330c06f85ac8647 0x24bc0ea8a6f04ca) (w 0x3bc44208b3313fa 0x27fc0c4880d0646 0x1fec154818b1b06 0xa2c2e785d10242))) (q (q (w 0x183436e86cd127e 0x107421181290c16 0x1ecc04d8243018e 0x13942748057011e) (w 0x15e27288391afe 0x20e2047c9810c19 0x3bc06240c789ca 0x4a60ba8dbc8243)) (q (w 0x31c68f818b8136 0x15a1d5c05709ca 0x15e1d580c7185a 0x7fc4be40c793c2) (w 0x36e40d041ff83f2 0xed65748ba68757 0x1ff21ebcd311089 0x8fc426423b8476)))) (q (q (q (w 0x15c1da8502847f 0xf766c18890876b 0x221a200c1790f85 0x15c56344919a2e) (w 0x12ae68b880c894f 0x3702256c0870fb1 0xf9454285b110d2 0x33464744b98a12)) (q (w 0x35c52e848f06ee 0x1f62083c057020e 0x37c0ad44c78516 0xaf61cf82bc82b7) (w 0x141c1da8d170f0d 0x1246248817500ae 0xb121dac3b51111 0x23a162c1a51dee))) (q (q (w 0x8414b44d184e2 0x13a64ee887c89cb 0x1b441a2844906dd 0x156a188c31109a6) (w 0xc4618882c70592 0x113c2f484970e41 0xdbe03b8b9e868b 0x112632288d70805)) (q (w 0x134e00980150d41 0x15460228047142d 0x2bf22bcc1e11c89 0x323408a403d807a) (w 0x83610687d88b47 0x1f622d6c0571055 0x127c2d64337866e 0x15c275449f8f66)))))) (q (q (q (q (q (w 0x127e24f883889d7 0x18bc06281311d09 0x15c2ca45b18c8e 0x6446fd45958f66) (w 0x1e4440687fb08a2 0x19d4120802701e2 0x210c305878d09f2 0x16b424f8595006e)) (q (w 0x16c62d881a88b7b 0x27a4098803d1201 0x13e433a8025006e 0x127c2d685950b7a) (w 0xd9c406403d8f66 0x1f9c3fd81730322 0x1b7427c86750f22 0x20ac30686cd0c16))) (q (q (w 0xf424f8d8d00ae 0x2af430a417380ae 0x19d44f445bd8c8e 0x17a602b882b09f2) (w 0x20742d882930c31 0x17a409885bd09ce 0xf46c6859502e6 0xf63d9849f00ae)) (q (w 0x1ecc01e817d0955 0x5ce29085ce807b 0x178c50d83db0e5d 0x1fec22783a508ae) (w 0x20cc41c81c51082 0xf42428487101a 0x1e0427c87250cea 0x3c402b882b0c16)))) (q (q (q (w 0xa4e02b882b0482 0x3ce42080f30fcd 0x15c415803d0526 0x1dcc12080f28527) (w 0x15c01e882b0526 0xe942dc848a8527 0x13e439284871066 0x3c4201860b0f02)) (q (w 0xc341b1835f045e 0x1b7428a86891082 0x100e01e85ad0c16 0x27a4007c03f001d) (w 0x2074420819d061a 0x3c401e880d199e 0x1a0c12085ad0806 0x1b7427c87250cea))) (q (q (w 0x3cc415419d8c16 0x67602b803d033a 0x9041f9848d0fcd 0xf4149819d0ee6) (w 0x195c2df419d80ae 0x100e19d8dd88527 0x1f621f1c3e30fb1 0x2ecc3ec445792c6)) (q (w 0x1e042f181c4890f 0x3cc30582411086 0x6742d68841006e 0x1212079c057007a) (w 0x21d43388723030a 0x3ce07987b2830b 0x5401f83db0c0d 0x241c2df8725074a))))) (q (q (q (q (w 0x20e427c8a290c5e 0x4546c040159066 0x1f644a081cb09b2 0x1b440e8ec7199e) (w 0x139c01286750e4a 0x203400a84f9120e 0x16b407880f300ae 0x1b7400740f3807a)) (q (w 0x241c1b486830cea 0x1f9c27c860b0c5e 0x16b407880f3101a 0x3cec0d4400f807a) (w 0x3a079c9f7081e 0xf400a400f8876 0x90402b8d8d1056 0x169c3ec403d801e))) (q (q (w 0x20743f38121033b 0x3c120803d09ce 0x5d41b3800e807b 0x24743ec400f807a) (w 0x3e00787b2807b 0x1c40b7804706ad 0x2b242108d750cfe 0x3f445087230e16)) (q (w 0x183c31685bf0c8a 0x4861c089ef0c1a 0x5c403689471a0d 0x2a3c2d641c5801e) (w 0x25046e888b486af 0x3c02b817100da 0x3a45f5443b8396 0x3c04d843b090b)))) (q (q (q (w 0x26a246c4f90cea 0x3a4738800f17d6 0x127e1ab85ad002a 0x37a4167804d0f21) (w 0x4145f28cc70cea 0x45427c848d01d2 0x72c6e88beb1ae2 0x13624f800f0136)) (q (w 0x265a08acb130379 0x49c2ed42cf8b7a 0x22b448d86ed0a1e 0x186430a852d0bc2) (w 0x182c3b48b851086 0x15da246c62b130a 0x99c131823d1e0e 0x1f9c24681a90422))) (q (q (w 0x15745d98b01107e 0x4c452085150c8e 0x98e483806d0c5e 0x178429484ef08bd) (w 0x186430a85810a5a 0x1da45c2848d1086 0x99e24d84970c16 0x33440d5812705cd)) (q (w 0x1f9c41f82670352 0x241c036860d0d9a 0xb3a093c0571056 0x126c13142678c8e) (w 0x98e02b882b092e 0x20e41318b01024d 0x26c317813104ce 0x127c520804d0a2a))))))) (q (q (q (q (q (q (w 0x15c02683d3001e 0x98e1e98014824f 0x15c026882b024e 0xce1aa8032809b) (w 0x4ec51241279326 0x6f4353866300e2 0xaa44c982e70602 0xb320dec60d0d9a)) (q (w 0x221c026410b8216 0x20340c28840809b 0x35941098842830b 0x614420880d0dc2) (w 0x20aa109c82b01fe 0x35ac3e642cd951e 0x49c58742cf98aa 0x123637386cd0cee))) (q (q (w 0x3c52882850351 0xe045648a6a850b 0x334a24fcb1f0846 0x136630c86150a9e) (w 0x2d7a290cb330352 0x20443f58d9f0576 0x3cd2294c4f90cea 0x375a093c0ff024e)) (q (w 0x1656007857794a2 0x322c2758f310509 0x3c04d804d0a22 0x84c3f342858c8e) (w 0x16b402b87fb151e 0x13ac57d8521050a 0x26c02685111916 0x4aa109c647001e)))) (q (q (q (w 0x1ac347801f01be 0x3cc20785d3114a 0xa14109821913ee 0x3c04d84eb1916) (w 0x7e02685110c8e 0x1ae3238211059d 0x3c52880f31bad 0x2862095c6471e62)) (q (w 0x210441f87e705fe 0x4ac2d6880d151e 0x1444275801f00d6 0x846007809b009a) (w 0x185442185f119d1 0x1834036848d0c32 0x1fec3f383d3120e 0x15c1218211101a))) (q (q (w 0x7c035812b0aba 0x26c026851109d6 0x55a108c839001e 0x174c4e48ac10062) (w 0x103c2048333140e 0x8644fb80f30b52 0x7c035812b0422 0x3c04d864709d6)) (q (w 0x38d200fc04d0a22 0x1852035c6191b52 0x1472079c47d151a 0x4ae1c0886f11ae) (w 0x1474036852d17d9 0x4ae13f83810256 0x33ac134860311d5 0x2104406883d11f6))))) (q (q (q (q (w 0x30a414e81ab1796 0x1d3c32382ef05e6 0x20ac00a80e90c1e 0x20ec1ab85bf0962) (w 0x134007809b184e 0x3ca0abc01f00ae 0x2614415806b1832 0x15c307874f0c56)) (q (w 0x6ac296873881e7 0x5407482f31a2a 0x1d3c0d4815701e6 0x20ec02b882b0c1e) (w 0x7c007809b184e 0x13441d4157809a 0x84e12d883c8423 0x2edc20685d10a5a))) (q (q (w 0x2f8464982390356 0x134007809b04fe 0x223c0054285803e 0x183c3a78285107a) (w 0x9fc22386b3003e 0x3c04d84eb02ae 0x18520abc8390422 0x12744208b331d22)) (q (w 0x5400788b3020a 0x16b427288b301d2 0x3c04d805709d6 0x3c04d8647188a) (w 0x41600f81571072 0x20ac41085290ffd 0x172451a415780ae 0x75430c8b031892)))) (q (q (q (w 0x16c00f83571666 0x26c02680891776 0x4142758005001e 0x191467388988423) (w 0x2245dd805b0422 0x20ac007809b000a 0x13427c8725020a 0x368202dc4eb00ae)) (q (w 0x26c1ab8b330516 0x8940268105001e 0x5202dc01f00b6 0x15c02d882b1ce2) (w 0x96c411405b820a 0x1d3c27c870d0256 0x228c483412b8c1e 0x6ac132806d10de))) (q (q (w 0x1c3441581570256 0x10742e6852d09f2 0x9fc2b582390b9e 0x3c04d805b0346) (w 0x41402b804d003e 0x9fc2b582391dde 0x3c04d805b0346 0x241a02dc105009a)) (q (w 0x16c41c412b8576 0x1a840d58bc280b7 0x5b4098826682af 0x13320b6c4f90cea) (w 0xf4c0b6421184fe 0x3c04d82cd1666 0x414415826300ae 0xd5a02dc05700b6)))))) (q (q (q (q (q (w 0x1340d4883b01e6 0x7c007809b184e 0x21041f6883c81e7 0xb440d5883f0c2a) (w 0x5407482ef05e6 0x183c3a781a901e6 0x20ec007809b184e 0x15c00f805b1056)) (q (w 0x6ac10940f3809a 0xb3430c8cc70a5a 0x13402b801f1076 0xfb2082c0f3034e) (w 0x20fc21888931b5e 0x1434235837f0de6 0xf6c307874f107a 0x23ea109c5bf0c8a))) (q (q (w 0x185417785e1053a 0x3a4109c2131082 0x3cc1138105002a 0x7c02d882b1076) (w 0x5b2079c057009a 0x5424e884103da 0x3c04d88b301d2 0x23ec14e8b18820b)) (q (w 0x210430a89650bc2 0x20ea0f6c00f093a 0x7b400a80e90426 0x3cc2d68105044e) (w 0x20e400f804d00b6 0x21bc03b86ea81e7 0x127c5648af90782 0x2c7c1c088630846)))) (q (q (q (w 0xfc212867e820b 0x2bcc0dc85df1cd6 0x1f9c1548b5f0e6a 0x182c41e850d0ff6) (w 0x183436684f90cea 0x20ac41d862b130a 0x7c02d80f3107e 0x191200fc057009a)) (q (w 0x7c24d804d884e 0x15c415805b107e 0x1b44d9401f9072 0x19d407f8b5f02da) (w 0x26c16687e709f2 0x16e02b882b001e 0x20ac13180f3003e 0x7e443805701e6))) (q (q (w 0xa2c5e18da30ba1 0x13e433a843a8137 0x7c2738beb01d2 0x35cc2cd817281e7) (w 0x26d46c7813101d2 0x37c01a8d2282db 0x5b40988ec301d2 0x65c3ec89b51b1e)) (q (w 0x7d40138b4f0352 0x3cc273881d001e 0xd600f84f90cea 0x3a441f83b91019) (w 0x1f640b6cd8f00f6 0x13e433a860d01e6 0x7c01a80f39db2 0x2a9c13484fe806b))))) (q (q (q (q (w 0x1aa442187fb0016 0xdc0078c270352 0x5ce3238c8b004a 0x301c69b899f172d) (w 0x7b6273864718c6 0x322c0f681731019 0x7c01a85110c8e 0xf5438383c482e7)) (q (w 0x21bc109c0470cd6 0x2cc2d6887f01fa 0x20ec4da8d8f00f6 0x13e438686750aba) (w 0x20740b987d9006a 0x15da0b9c01f09ce 0x30e42d486cf0436 0x8962738037001e))) (q (q (w 0x13e433a816d0c19 0x5cc76c82250fb2 0xd600f80350a22 0x398a0b6ce671ae5) (w 0x210c40680fd1742 0x173c0b6882b099e 0x9540748269008a 0x363c09880b304a6)) (q (w 0x1f6402b89b500f6 0x13e433a860b0dba 0x72c76c860d0d72 0x15c6258b010356) (w 0x942738037004e 0x5b601a8513003e 0x241c41e806d02ad 0x2d0c35041578702)))) (q (q (q (w 0xd441d8381107a 0x16b40ab80e902e7 0x8e60b680351076 0x363c07481730b59) (w 0x19d476c82390fb2 0x5b600f816d09f2 0x1ec1298ae51019 0x72c3ec860d0d72)) (q (w 0x3ca0b9cc4b0356 0x1ada079c01f02da 0x183c3a7808d00d6 0x20ec415883f0702) (w 0x3b6401b805701e6 0x1ae0b68035003e 0x19d441e82e30389 0x2320e2c38109f2))) (q (q (w 0x15c41f81a70b46 0x71211cced9006e 0x9411c88b301d2 0x20ec415860f0e9e) (w 0x15c079816d1db2 0xd6035801f006a 0x1f6403d84d11019 0x5b476c883f006a)) (q (w 0xa2c5b94035803e 0x3c483879100da 0x7c27c8675004e 0x15c01a882b1ce2) (w 0x1ac32a87e680d7 0xd441584f90cea 0x5543ec406b80ae 0xd427c867500d6))))))))) (q (q (q (q (q (q (q (q (w 0x1b740eb40f380ae 0x5b631586df0c16 0x2d7c50a82ff1df9 0x20ac3f9881901fe) (w 0x1b3427c867500ae 0xa443f341c58c1a 0x1e040e285e30882 0xdc01a88410c16)) (q (w 0x2c04521852d003e 0xdc079851315d6 0x207400f805709ce 0x552079c01f09ce) (w 0x39c40ab415580ae 0x5543ec806b1076 0xd441584f90cea 0x139c40e80f300ae))) (q (q (w 0x5b43fd406b803e 0x210c3f38655101a 0x5543ec80370aba 0x20ac27c86751db2) (w 0x3ce00f803500ae 0x3fc406812b0ff5 0x20ac00f8ed90fce 0x19fa095c057006a)) (q (w 0x22642b68b3d075e 0x159c1fe83fb077e 0x20f42c0841303ee 0x1c403b81310256) (w 0x1f9c07f8b5f0e6a 0x1d74392860b0ed2 0x20fc27c86750c56 0x1ac00f8ed901e6)))) (q (q (q (w 0x210c02b80351056 0x5b201ac01f006e 0x12c41ae406b9aba 0x3c3fd833f1a4a) (w 0x3cc10e8d5081e7 0x2c0435488410016 0x1e1c5a781f50352 0xd44218025101a)) (q (w 0x3c00f8027006e 0xa2c27f85948257 0x5560138b4f03da 0x944258835909f9) (w 0x15f42bf81f706ba 0x1ec43f83bd0aea 0x20ec40681550fb2 0x1e34323812b0a22))) (q (q (w 0x1ae427c870d0c16 0x15c41588430c1a 0x3c00f8037006a 0x4ae00f84e7103a) (w 0x2fac6b88dc317c9 0x55600f80250396 0x257407986151081 0xcca079c2ed1b02)) (q (w 0x6ac0fb80f311de 0x1ec138825304a2 0x1e1c41f81550fb2 0x183435c8647101a) (w 0xdc01a8843004a 0x3ce00f812b1db2 0x9c41de8e0504a1 0x203441d883f10fe))))) (q (q (q (q (w 0x144411287d900f6 0x191c0958ed901e6 0x183435c84f90e1a 0x3ce00f80571056) (w 0xdc0138aeb1da9 0x94415f897e8257 0x9a4714807b036e 0x77c04d85d10fb2)) (q (w 0x1a8428c81ab0a5a 0x20ec1c0850d15f2 0x1c9438680270256 0x1d3c30686b909f2) (w 0x139c40e883d0c1e 0x144c01281728137 0x139c3c3809b103a 0x5d402b882b01e6))) (q (q (w 0xc3a012c01f006a 0x234095c3810a1a 0x26c41f80251076 0x3cc3c3883d103a) (w 0x183c3a7817509ce 0x7c02b80351056 0x15145d3835c804b 0x1284085408d801e)) (q (w 0xbfc24c89930ff6 0x4c45808841030a 0x191c04687d91dce 0x182c3c6860f09da) (w 0x183436684f90cea 0x9442187e701fe 0x1e1c01b80571056 0x20340bc84e7103a)))) (q (q (q (w 0x29a046c035003e 0x12c45d3857f1606 0x234288850907ca 0xdc42181750c8e) (w 0x139c01a8787004e 0x2ac476a408d803e 0x14e412740a7804e 0x293c22085090542)) (q (w 0x61417f85e30932 0x182c3c0860f1082 0x203407f860d0d9a 0x144426484b881e7) (w 0x20fc07980a70a12 0x191c4218787011a 0x5d42738037004e 0x1f9c02b882b003e))) (q (q (w 0x20ea046c035004a 0x20fc07980a70256 0x1e1c41e881d0136 0x943f3808d1086) (w 0x5d42738037004e 0xd4415860f0e9e 0x18ba00fc01f00ae 0x7c120802587a6)) (q (w 0x7c4ff8ec300ae 0x62c0074027801e 0x20e402d85be806b 0x7c1208035004e) (w 0xdc4ff8c7a806f 0xd4013805707e6 0x3ba2013c00f003e 0x7c013800f09ce)))))) (q (q (q (q (q (w 0xbfc089400f80ae 0x7e3f387cb1082 0x21043e5833d0bad 0x2fac3f387fb101a) (w 0x26d431787d901d2 0x18ba013cec30da6 0x10741d84035890a 0x1cba01bc00f1662)) (q (w 0x349c69984a51592 0x144c74b8379006e 0x239c38686251662 0xde00784f911c6) (w 0x210c55382691909 0x20e43fd8841006e 0xaa419140378d12 0x1fec40688410fce))) (q (q (w 0x9c0a585b3006e 0x90c30686cd0dce 0x5640df4027910e 0x1a9c29e85e50672) (w 0x198c3ad86f5174a 0x9bc00b866b0cbe 0xf1400c8f48806f 0xc6c3a387050cd2)) (q (w 0x9ac01b898904aa 0x1f9409d813904de 0x239c18489b517c6 0x221c3fd880d1082) (w 0x9c3ec807b1072 0x1c3447186e70d72 0x13e430689850cea 0xfe42d985151e2e)))) (q (q (q (w 0xc3424a8440804f 0x236457387b30a5a 0x3b0c2898f090996 0x1e0401a81cb1662) (w 0x314a01bc00f0c16 0xbfc2e088b71e12 0x20343fd87e70552 0x15e007860d0dce)) (q (w 0x210c7848d0f14bd 0x1fec01a80371d86 0xde007860d0dce 0x1a5c02dc44b0d21) (w 0x1fec01b87d900f6 0x3c243d94037801e 0x3c406878702fa 0x203401b8056811b))) (q (q (w 0x9e0138841011a 0x2cc201bc08d110d 0x1244154057801e 0x35544f688068137) (w 0x17242d040a7900a 0x72c4a0866f1322 0x360400540f3801e 0x2b9c07980890217)) (q (w 0x2cc4272851311b2 0x3ce00780490396 0x10640d5806d1311 0x1302089c00f0a56) (w 0x1a9c14e86f70596 0x1c5c0d581bf05e2 0x80416b83070616 0x4ac53b84488257))))) (q (q (q (q (w 0x44c1bc8483089e 0xf6c07480f701fa 0xb342df8563002a 0x26bc3d98b0b1072) (w 0x1ae433b8725087a 0x20f4305860d1dc2 0x3cc3ec80570a26 0x1fec28a80491056)) (q (w 0x9c40e8841101a 0x21dc1ff40f38c4a 0x172c134852d161e 0xffa089c5e30b9e) (w 0x1b9c43a8b0f1402 0x15fc29f87970f26 0x2a3c2f1833f0226 0x1fec42080491056))) (q (q (w 0x380c4dc4113887a 0x1fec19f88410226 0x9c40e80f31086 0xeb424540f3901a) (w 0x20e454782db0c76 0x1eca089c84105fe 0x44c21c8f09135e 0x1e042a583630676)) (q (w 0x1b2c36388e30dba 0x124415801f149e 0x9c40e85b30a2a 0xaa4406884105fe) (w 0x3c3fd80f30fce 0x1d4c78489a8804f 0x9a079c00f079a 0xd43ec4027806e)))) (q (q (q (w 0x20aa089c9b5006b 0x158c36a87d90186 0x20e4211812307be 0x9c40e8841107e) (w 0x116c239804a8187 0x6242478393020e 0x20ac25880e9001e 0x1ba436a85c1116e)) (q (w 0xaa417f85af0dce 0x1f9c30684230246 0x1fec420883f1072 0x12e01380c3103a) (w 0xcfc76187831085 0x20fc3fd865b0226 0x314a061c60d0dce 0x35944c9884306c2))) (q (q (w 0x1b3406187e705fe 0x1fec420860d0dce 0x12e013804b103a 0x58c061c00f0c91) (w 0x1b9c32d833f1086 0x9c41f87fb0c1a 0x1f9c2d7809a820f 0x9c420883f1072)) (q (w 0x210a013c1070096 0x7c481819111fa 0xbfc024882b07a6 0x9c3fd88410fce) (w 0x7e02583f9020e 0x25dc3d94027910e 0x9c00f817d0f0e 0x376200fc80d001e))))))) (q (q (q (q (q (q (w 0x12dc27a40278402 0x38ac279404b883e 0x12c182866d0137 0x44e61f8208820f) (w 0x2452095c42307bd 0x9d47994155837e 0x55e79a890704e6 0x13ca0b1c3790ce5)) (q (w 0x12c47386f5094a 0x6160fe831c82e7 0x1cbc1bc844f0905 0x109420e84270832) (w 0x1cdc2b188a9093a 0x3c27c87250c16 0x42e0e5810a8317 0x18ba0e2c0fb02e1))) (q (q (w 0x19aa0ebc90706de 0x77e0eb80fb01ea 0x7b640188d109a1 0x1f92048c0e10121) (w 0xc820fac16f134e 0xb2c50582c1016a 0x1e641a481e1026e 0x13e433a857b1466)) (q (w 0x282104c60d0cee 0x2ac53c40a182ea 0x28fc43d4225936a 0x20f411287d90d1a) (w 0x1e440748ec3091e 0x3c27c87fb0cea 0x8e608880ca844b 0x2f8c42088390fb2)))) (q (q (q (w 0x3c10f424f801e 0x87c3468b88843f 0x20e40078493091e 0x13e433a824f01d2) (w 0x20ec090881c843f 0x20e400f882b059a 0x87e3f3801f043e 0x17d2127c33d10c9)) (q (w 0x2102131c01f0a22 0x19c430586dd0646 0x13a132c2a90c1e 0x99441d883d00f6) (w 0x98c00f87fb103a 0x20aa027c5b3043e 0x106c20e83970ac6 0xe4453183cf082e))) (q (q (w 0x32c042800f000a 0x15c027801f1082 0x13e41c87e7001e 0x11da10fc25f0fb1) (w 0x20ec4f9850d0c02 0x3fc224882b107a 0x1d3c3ba826901d2 0xaa43078a151212)) (q (w 0x15c00f884105fe 0x13e41c87fb009e 0x4ae40e812b107d 0x98e415893f0ac5) (w 0x98c3f3800f0471 0x13c420812b0fb2 0x1b412f412b803e 0x76c70a816f138e))))) (q (q (q (q (w 0xce419d81ab002e 0x152c46482691212 0x1f644208a1505fe 0x4ac16b82a900e6) (w 0x19d430586dd009e 0x7c307867109f2 0x54402a412b9072 0x220421383070bca)) (q (w 0xf6c41f883b1432 0x20ac2b1849d1152 0x1e0439b80cb171e 0x87a02ac00f0c16) (w 0x5bc4e3806d0492 0x6ac00b81db1c2a 0x9a448483390676 0x285417f854b1192))) (q (q (w 0x210402a87e70552 0x13e433a860b0dba 0x20e400f860f0ce2 0x1fec02786250256) (w 0x15630e8a0e809f 0x213a095c00f115d 0x26443ec4027804e 0x8e60e3853e843f)) (q (w 0x156c29f830b1e45 0xcfc52f8aa71742 0x1ff4425884d0bc6 0xc2c25b81c684bf) (w 0x297c5d086050a7e 0x210c2f1833f154e 0x1fec305878d0dba 0x1e3412f855d1082)))) (q (q (q (w 0x1574027860b0dba 0xeec220425f8b66 0x1e043c684a50952 0x178c30588930ed2) (w 0x200c40387ff0a5e 0x7c0954263900a 0x20fc03587e684cb 0x98c421826504cf)) (q (w 0x13c2ae825f003e 0x9fe695882a84cb 0x371c6bb87b5053a 0x9d42338307061a) (w 0x28cc3f487810cee 0x182c3068aa71a4a 0x14bc19f878b02b2 0x213401585e31126))) (q (q (w 0x1ff442588451092 0x7c2ae825f04ca 0x161c215402b809e 0x37140b980cf0dd2) (w 0x1b0436186c50e26 0x232c26186e882b3 0x11041a786f9094a 0xbfc2a581b1014e)) (q (w 0x2f40ac82af05ae 0x1d745d085350bb6 0x238c3c0874f0eea 0x183c78b85b30dce) (w 0x178c27c86db0c16 0x1ffc2a682630c1a 0x29e4028801100e 0x1c5a0acc04f1085)))))) (q (q (q (q (q (w 0x4ec09c82a3035e 0x1f642678a790ed6 0xc2c11c425f90b2 0x28cc3c684b7060e) (w 0xcfc3058aa70c0a 0x23045f08c488473 0x385453c4263801e 0x8c411c82630fb2)) (q (w 0xc1c185853f0afe 0x2a9c519878d04d2 0x16cc065800d0c16 0x23ca131c00f067e) (w 0x28c42aa87eb0a6a 0x12cc17f83070616 0x1e043c6874f096e 0x183c3028a330472))) (q (q (w 0x98c2f1833f0c16 0x16cc0ac88410bc6 0x7c027802b014e 0x10dc253890c82b3) (w 0xc4084802e8473 0xc3441487bf010a 0x32c11c83ef0246 0xbe0078d0510c2)) (q (w 0x177c04080e91659 0x1fcc15482ff0b82 0x28f40d58379005e 0x217c2868d0507da) (w 0x1e0442a886110b6 0x183c3ba874f0c16 0x160408c8dce805f 0x216442e89bb1156)))) (q (q (q (w 0x182c3c6876910a6 0x2062b888568063 0x2144479850d0a69 0x12cc11880811bce) (w 0x2e84302853f096e 0x297c0f080310bc6 0x1d3c017833f154e 0x183c36e87810f1a)) (q (w 0x7c05381590c16 0x23ca017c02b009e 0x78456a803188c6 0x34945d085351462) (w 0x1e343a7875d1466 0x2a9c36d86dd0f02 0x182c3078f17067e 0x212c422884d0bc6))) (q (q (w 0xbc4a888470ffa 0xae00f804f0056 0xc542b28dd3142d 0x19b43b2877d09ba) (w 0x183c3ba83390676 0x7f41188564805f 0x2060ed825a809f 0x28cc475802f03ca)) (q (w 0x10c33440858a1a 0x18bc0b78a170022 0x13741568317062a 0xcec33681a10efa) (w 0x1dd427c86750672 0x3c243db40a78c1e 0x3ad20acc00f0f9e 0x9642228ac30832))))) (q (q (q (q (w 0x165c32c864b0c7e 0x1e84007821b0c3a 0x7c2888b83134a 0x16c2bd41db8056) (w 0x104578405b801e 0x1f5c0c9824f048e 0xc3418587bf1e12 0x16c5198799060e)) (q (w 0x3c40384f90cea 0x8e63c789928327 0x21042ae81db0325 0x234465841938056) (w 0x98e78487ca83b7 0xac186800f0f66 0x14dc0404265867a 0x2063e887cf04ee))) (q (q (w 0xdcc2ac844b0ba1 0x3c0d284cb1946 0x8e404087e70e7a 0x9a430786710b66) (w 0x98c628824311d6 0x8047204081801e 0x6963e887cf0a1a 0x98e265800f14e5)) (q (w 0x2043ec826f034a 0xce419d826511d6 0x16cc420802b067a 0x7c78b875d0326) (w 0x2e6c71b40818ff6 0x13e433a87cb049e 0x1af4127426584d2 0x9943ec826b034a)))) (q (q (q (w 0x1e6427c86750b66 0x98c519830b060e 0x3c5c3ae87fb0102 0x64c420802b003e) (w 0xb2c15688b08103 0x1efc78487d7026e 0x28cc183830d0616 0x201c306867700b6)) (q (w 0x210401581930102 0xab4089405b801e 0x91c11480410022 0x93c5058e370596) (w 0x183433b84f90cea 0xc341b087b28103 0x69600d8d0c8327 0xfb428686990a32))) (q (q (w 0x1f44297888504ea 0x8e43c187a5128a 0x1d3c338860b0dba 0xcec19c833d0c1e) (w 0x64e1b0819311d6 0x9c434c81a51479 0x1edc28683ed009e 0xc2c1b087b90f76)) (q (w 0x1e642a58307061a 0x1fec02b81931466 0x1b7402d88410056 0x1d74307874f0c16) (w 0x15ea0c9c01f1e2e 0x7a600781a583d2 0x2043df89770f95 0x7a45198799061a)))))))) (q (q (q (q (q (w 0x201c420802b0aba 0x10a2040c00f0326 0x160c1d281bb136a 0x16ec38a86a71bda) (w 0x19b434c86671216 0x1da417f830b06aa 0x6c42d885f0c16 0x6ee403833b0672)) (q (w 0x7a6261858308bd 0x2d7423483a70de9 0x6ec475865d195a 0x201c30587810672) (w 0x216c2868a3d07da 0x217c307874f10aa 0xc2c1398d6c8377 0x1e642a5814f060e))) (q (q (w 0x6c0f481bb1466 0x216c28683ed147a 0x215442f8d050102 0x1da43a7875d0326) (w 0x182c3078f170dba 0x210401584ed003e 0x694519401b80b6 0x6c0158625028a)) (q (w 0x12f40e3405b801e 0x1e64692853f0616 0x3c242bd87c31466 0x1e342d9862500b6) (w 0x15744208ba10bc6 0x6c30586dd0056 0x784791405b801e 0x2a9c52f8d250a7e)))) (q (q (q (w 0x178c5d0805b067e 0x182c36e878d1082 0x16e2ae85b30036 0x9da040c00f1e11) (w 0x253a0c9c1e1060a 0x1f5416b81370682 0x64c3de8f090412 0x1d74027825f0486)) (q (w 0x3c5c51981e10cee 0xcfc553850d0c1a 0x7c429880510b2 0x16cc00d86250056) (w 0x1a720d2c00f00b6 0x15ec360853f0b12 0xbfc1858f09055e 0x6ee0078625028a))) (q (q (w 0x232c2c38ad5019d 0x27b4220834f08c2 0x176c05e81bb1466 0x1e343ba875d1742) (w 0x3c5c36d86dd0f02 0x20042a6860b0c1e 0x14020ddc5e30ffe 0x12c422581c7801e)) (q (w 0x6940dd833f1a4a 0x6c00f802b00b6 0xde422689ca8057 0x20ac08684a7091e) (w 0x162c2c681a10ece 0x2e846aa81450616 0x1d3c3ba84410f16 0x183c29786dd0f02))))) (q (q (q (w 0x1ffc40188930c16 0x9fa02dc00f0bc6 0x371c1ff829d0ece 0x21446ae85b50342) (w 0x9fa0a2c231067e 0x371c233829d1aee 0x5142c88d5d1102 0x183433b87810fce)) (q (w 0x28cc18382ff03c2 0x14fc1188d2507c2 0x178c19f860b0f1a 0xc20a2caa71082) (w 0x214428686db0a6a 0x8c43d981450b02 0xc1c186853f07c2 0x1e043c6874f03c2))) (w 0x183c5538a331a4a 0x16c19f85e30c16 0x6c00f802b1082 0x1b901a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(7,223),(10,1008854700881346582),(13,136352328269856),(14,1121499123834839191),(15,136354945564858),(16,963884132261617799),(17,1058469619772547207),(18,117659958247450),(19,411099983824577139094696388581190034382892),(23,60150082125197759355514934805075025960),(25,777458383603781073609809076270),(26,1040432122323795994),(27,16174809121),(28,16846266539),(30,1121528812326428718),(36,15503909071),(37,12987070831176561827872),(38,508960090112991264),(39,13355924648405873598509),(40,67103279127421206809239691),(41,1013416029835419671),(42,1139539913509298381),(43,2072811),(46,61057284826165919385501835),(48,299616854535100679027463176198),(49,792357796324581029851909455904),(50,139104395567159),(51,923324245609750676),(53,37783101304535118657282080),(57,614090803521155609590000640032),(60,614090802672497257325397401632),(63,11806425149670160793647),(64,132506251927705),(65,132502896558215),(66,60150082125197759355537452803077636128),(70,132506252214305),(71,292760367212527630),(72,68010010381118367158501398),(74,93696215596118192817561625),(75,76171477306276165736333480),(76,100954161302771771527184398),(77,1010265462141119302712112185369),(80,123709823770657),(81,8855301948774091194415),(82,846782119921144469815990378511),(83,2515315928804617153132727288266784),(84,13355924648407215857675),(85,7600923335263932358715),(87,98967926169768),(88,309519165923645180187874066480),(96,25993897478173524536410118),(97,250),(98,43433863675926),(99,14429577351),(100,13577925140668169986156),(101,8486502173637977514081),(103,68727597793372),(105,1062978719843836079),(106,6491128712119761822664052644716562),(109,64987621918987124745617555),(112,15101255837),(114,108208011521562439939965007),(115,1441187618644951069),(121,1085480772779491361),(129,463901001343385614),(130,479174403896105774911953417842619031552032),(131,58488567355921001171205125268318715929),(133,8523233532201562882182),(135,999917329071923347),(136,118209782341767),(137,32038231518424478720802822),(138,30829305680793252013359110),(139,117659959230615),(140,13577312604388663763017),(141,4464621008333423632416),(144,3800466176732373311520),(145,508960090113040416),(146,8486515702034012422344),(147,52178486644004665409261417288239005728),(148,12953444385),(149,1117024664419754081),(163,123709286916303),(164,1121499123834781831),(167,508942496047685664),(168,34155733450810477121011761),(169,111225787599529898595065903),(170,50184320121860138040179832348880232454),(171,34155069282443335357956118),(172,8892366595144202551320),(173,6678442016945235763340),(174,2398324453952643661847),(177,896321884332351535),(178,16980385979),(179,16980599024),(182,37782842865467203197976608),(183,157232310468622),(184,157232310435854),(185,123323420671536547729367072),(187,139103053250593),(191,8195009662498192237714924686901287),(193,563003285641076761),(194,11585037196439035723821),(195,1414163272303001611),(197,34396654800144120666804916556145098780),(198,708163969235181989925675720736),(201,33852321282671319015850009),(206,15101075502),(207,111234457600773039487164461),(208,222104838832168),(215,31131758528153741401669642),(216,13208413748962376736809),(222,2454424125688328239786590503845894),(224,100616656707630),(226,1288059732145324039),(227,15101296848),(231,1080985969245421601),(232,886435798775146797731880108079),(235,1842015682263515158),(237,86445796998759650817335328),(239,15089792469104259760138),(241,16711606438),(245,126455515504777),(246,72543150073141387529150496),(247,815239504021627030),(248,7464223873909382567510261274902572),(249,68457533935395648085185730682323935238),(250,53175245827218287413376583166511398918),(255,17833574512392270791196678),(262,102815948431406),(263,1396146123604934675),(264,8892366574258851537069),(265,3911074576429740081158),(266,8633941019883402027051),(271,8633913987295756763182),(272,12953264174),(273,1751947539684941842),(274,4746653364659925881768192192512032),(278,10994750418568285085706),(283,136903090692231),(285,1008911882129981473),(287,1135030264285593633),(288,1581239),(294,12987192428367037726752),(295,35738087669789),(301,58830852251686),(304,136901681406118),(307,72542264354728812659302432),(310,14905478146905801613352),(315,4132304886632685076520),(316,4132358931477682290728),(317,481917599413035034),(318,2398342472199645175830),(320,106114751733806),(326,32038784983802034270830602),(327,132504104632480),(329,626473222206677296806816579616),(330,9298244509318174482601),(331,8634008573885799587975),(332,75263233198863280224198671),(333,8486434621845811880075),(335,4612167936026800963631),(338,37480648475195075696345126),(339,2029376059480614297610),(345,118209782390931),(348,116010692018355),(350,569519219155836437895411056774),(354,4868253728561800012932035445358726),(364,503677388511116231227065908077701942927404),(369,91816402411590),(373,69521167511511578000433302),(388,436892599731879950),(391,1612425562709311558),(392,517249969341377562570371317442498569502744),(396,8855491110951476633678),(399,130299309383722),(402,824191721117319194),(411,8892172917275247042606),(417,12282200097),(418,4612122915425703313430),(419,1414199006430904349),(424,9298194926832661831741),(430,15101296793),(431,1441187618913452064),(432,16980385945),(433,1441187618644951072),(436,105563317280823),(437,130872677081342682534772758),(445,3579060206902842753046),(446,8276050094276458852956317082550282),(452,12027736552154121953286),(453,9150512907648506642489),(454,127007485247511),(455,1040455770481967273),(457,127008492937417),(460,37783101264017565820608544),(461,1040455773166362759),(462,1585320401054597152),(469,1918673077040220094479),(474,123709487841437),(475,108203325476540737525571663),(477,517290344743233387603466977292448157933625),(489,14362787863),(491,1035951072483262497),(494,85765933981751),(497,9150666051479267237934),(500,8523413693780991590574),(501,132505983885488),(502,13208413754460539248678),(504,1000363755068018761908720402476),(505,139102583791803),(506,995412626375909526),(511,1693419988130267224),(512,837755296960430113),(513,411078048215947592297046454630857218318378),(514,1504245711217672206),(515,8486502191235264553166),(517,14027415695),(520,960732746783178471124440047654),(522,16846184635),(530,15200626076826045120544),(534,9298280541413661450440),(538,76171219020329538498928782),(543,132506252378321),(544,1693419988130267192),(552,14020646961052125765691),(555,792357189906217221500770304032),(558,11437373171306787553299),(566,8597218666330316988586),(571,916183835864812461557218558002),(572,265742617738952726),(576,826978101976098343806891646990),(579,129205166882862),(580,487304290122605574295806762269036482232358),(584,1761313),(591,58492969225598849587264305239272579104),(593,12618689922693643943958),(597,524321),(598,13892706350),(602,9224214310602153345158),(607,463901001410535466),(610,1013431426086076573),(611,16174686254),(616,508942495175147534),(617,58830784421895),(619,623997044324487282064853745838),(620,136905372565685),(621,916151800548483178192161341490),(622,112443752373287389384572978),(623,10551929466763308433433),(624,15090724729618744590346),(625,76170997641370311213834382),(628,7121163845020806406158),(635,720662262377963613),(636,428),(637,1612345298024603689),(642,139103321718941),(645,1657386792527921200),(666,113652235457531251960594505),(671,1711436585663037500),(672,297139463225581012236298698758),(675,8671010148973494288522),(677,11806461178467179749408),(680,58830448975883),(682,1053968768856514614),(695,76171477301774764258885692),(700,1360118426701742121),(701,1135012671697158205),(706,563012083009683516),(711,563012083009773610),(712,33853944816841031007174696),(718,15101190301),(719,1035945567408742414),(720,999913480378474635),(723,15101075631),(724,9298240006267967332527),(725,1396207699544703031),(731,549708249222767296874497179670),(733,1657386792259289136),(735,53332488683552),(736,30790016974870),(738,279803768724200844554167287857),(739,157240565883023),(758,10133700622),(759,14905446625006609326090),(762,1139543212648317134),(764,76473708756678421217968300),(765,72542633564303475236790304),(766,9150666053128802877545),(772,48384350666807),(773,413),(774,432),(775,420),(776,75264635367608206803747022),(777,57181517660198),(779,5030631855191235327246594361122848),(789,416),(790,424),(791,2147696662),(793,355820107911782432),(794,508950192964624416),(795,9298239982621621100591),(796,108203325476540737525309487),(801,1116998272919207993),(802,53332220182560),(806,563013732679901276),(807,824257699600760974),(808,139104396075184),(809,8634112159968179781670),(813,96722588789153246367678496),(815,213856219643910),(816,69521425946094037854437510),(818,218254266155014),(819,213308745809960),(820,222652312666118),(821,224851335921670),(824,3449143),(825,864735114222420015),(826,3514655),(827,3547451),(828,127008760193063),(834,2139948428184489377798),(835,3318043),(836,1499200),(837,203426094538802),(841,8855365002462174257199),(842,9150593972441799458873),(844,216057524879400),(845,157240296472590),(846,220455571390504),(847,216059672625224),(848,58830784872486),(849,7785300018),(850,3186983),(852,100617461899411),(853,3186987),(855,1612416773058781282),(856,3350827),(858,1040455771018895529),(860,3547439),(861,118211460325511),(863,3186995),(868,9261193369337891561550),(870,3547447),(873,123158188490785),(875,1121528813467541680),(876,13872496542762679066649),(877,7785431122),(881,15053047625036465766440),(883,3547457),(884,53332488618016),(887,32340795046248860879224838),(888,2957639),(889,222656742391880),(890,224306009833544),(892,37782510950181813489213480),(893,3318087),(896,3219787),(897,1581209),(900,238053864243226),(901,3481935),(902,3514703),(904,6287836686234260446678971253407754),(909,3318099),(911,4612194978516896579613),(914,3514711),(915,13208350699117684908079),(918,8486502190685306970251),(919,4575211411229903487004),(920,32989308665882),(922,1288077325875019802),(925,1013430876330533017),(927,1581236),(928,1080992560946405475),(929,563003285641101341),(930,8302003220902328230038),(933,1049465170840576134),(934,544997684231667760),(935,3449191),(936,3481959),(942,3416427),(943,3481963),(945,1581110),(949,481918149437308975),(950,96218677321870),(951,12322934001327489499150),(952,1053965470992777249),(953,123158188458017),(954,3449203),(955,1080987068757049377),(957,123709488251030),(959,623996742093032377856596467912),(962,12482486299),(963,12886179873),(964,623996742093032377856596476104),(965,37783396497502685851615297),(967,10200997911),(968,1288131758478589974),(970,105563586494497),(972,35738154827808),(973,9298244509318241452204),(974,58830784905258),(975,26391433527334),(977,139104932995297),(980,9150404799259365212192),(981,708163969013821061041228300335),(996,8634112159971266789426),(1001,1841998087325868042),(1005,9298086840439994327101),(1006,9335178535360402374837),(1020,128646820257835),(1037,1139513522277163178),(1042,58030837683970552075911182),(1047,8634076139426088837262),(1074,32989308600349),(1075,1697889498870243350),(1077,113812339654689),(1079,12322888959833724805134),(1080,562985690770702365),(1081,842268799373861011),(1084,1441187618913386528),(1085,69521425950597084236365958),(1086,463901001410535438),(1088,13872496542763753201752),(1089,113643491678320666228826199),(1090,11806425149669892284448),(1091,15033958433),(1092,123709488234656),(1093,14315236417676849315872),(1094,871584749913088801011032358944),(1096,32989308706842),(1097,544999334170386520),(1098,9150666051479267770566),(1099,16980582613),(1100,1540331134025130054),(1101,563012083009781840),(1102,1711436585998581820),(1103,14228791503),(1104,3547423),(1107,11142297321521979711530),(1108,12987052816778924843040),(1117,12282380311),(1118,9261387039519393898649),(1119,9187564043223428407471),(1120,8191178623677325320289),(1122,113812808974422),(1123,1013431975842201742),(1124,11437526296992653131814),(1126,9224425981983864504492),(1127,1288082823433101326),(1130,596754201993319784273983955086),(1134,9298212957725321977899),(1135,132506252337312),(1136,139100771729562),(1137,3514721),(1138,1085491220153893021),(1139,12987052816778052313120),(1141,35737886392352),(1142,10470252679),(1144,86322065752122),(1146,139103322103968),(1147,9298240005718076661856),(1148,139103322218696),(1151,3481903),(1155,2147663886),(1156,2398342472750273396758),(1159,96723215973969593341706272),(1160,15975704552955713871886),(1164,1085496717980688557),(1165,213310893555784),(1167,16980361403),(1168,9298240005716868702286),(1169,139100771664026),(1170,842269349062525062),(1174,16779059407),(1175,72846525437937515333279914),(1176,76473450479738993033724076),(1178,1013416031513165847),(1179,8892344075503846113422),(1180,54407565547911714012545164),(1182,15101075609),(1183,131955220553809),(1184,1040432130981970062),(1188,9298212941231439749181),(1189,123709957939353),(1190,13208413754460270542886),(1192,1053968771675086944),(1194,102816149790859),(1195,932347939015483531),(1196,9335106446426121814188),(1200,1035930179346415643),(1202,102816619372691),(1204,8634076139426088599690),(1205,1072108970797933207916078432278),(1207,7626800101776549316084055187292256),(1208,15975704609030874193934),(1209,126456051392551),(1210,123708950945945),(1211,123709957578905),(1212,157239759601690),(1213,1318502717786347765770225310580742),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,15975173128199684227086),(1217,13208332681418425950255),(1219,11142887295272188502030),(1221,9150639008432972570679),(1222,106114953084974),(1223,1666400589724663858),(1225,1396148323836420118),(1226,1116976274834137143),(1228,132505379938511),(1230,129205167014042),(1231,1126029114626760843),(1233,792356587177400500631468638240),(1234,1139543212648317098),(1238,1121528813870399654),(1239,1020135437826175645975857856537),(1242,43433863675930),(1243,1135020363916157006),(1244,132506252443855),(1245,14020088508102268911676),(1246,139104932995279),(1248,113252852039706),(1251,32439284351002),(1252,139104597278907),(1255,1121531011685253288),(1257,1053968769527603264),(1258,2039913),(1260,1914056233065988110),(1262,12953321521),(1263,9261351021170822717648),(1265,123709957972128),(1267,9150666051479267893455),(1269,8486466157489234174016),(1270,68727597629496),(1272,11806479192865420607517),(1273,1666460512773005362),(1276,13356005721448725102666),(1279,12953297049),(1284,1139548161323180205),(1286,999913480378343563),(1288,13577312604388730871887),(1289,1085494518957400233),(1290,544971292731113504),(1291,58830449360938),(1292,36574175444400737622622240),(1294,563013732679901244),(1295,1139534414675976345),(1299,136903493255336),(1301,9261301471128218878152),(1305,35738154893344),(1307,1035928531555958952),(1309,130307229204685),(1310,13208413754460270772294),(1312,16711999657),(1314,481917599077490714),(1315,136905574195431),(1318,891425031574052344718489616454),(1319,1396163716999209010),(1323,563012083009585200),(1324,14020088509751939129436),(1327,11806479192865622130720),(1328,7464550728467797728579036809797680),(1332,9298244509318241714380),(1333,846851936088311591789258203212),(1334,1842040971433844776),(1335,130304208887976),(1338,579425459811504062688765771947),(1341,7626810005599242411798720026673208),(1342,1693422187489067064),(1343,59380809392170),(1344,1085468127255675049),(1345,12953444509),(1347,1581105),(1348,792727003308638254),(1351,136354474958935),(1355,203421664575586),(1357,130307564331115),(1358,11806425149670160719904),(1361,2039925),(1363,562985691509030944),(1366,25994783138088232987738118),(1368,16711999689),(1369,37480832969660159670714408),(1372,122060220825798),(1375,15772401851),(1381,123624987840968476690931730),(1382,1378133375638200343),(1384,100957481266335730660638790),(1386,1630361895557636173),(1387,12987016787981637378080),(1388,14020088512500718198876),(1389,127008761258150),(1390,136905372369068),(1391,96718677764131256539545629),(1392,118207768879242),(1396,122060220801225),(1399,16712007797),(1401,1396163717200535590),(1402,8560329705972183711912),(1404,188022327394323),(1406,842273747645841542),(1408,16712081639),(1409,16712081609),(1412,1666460520423522354),(1413,15101190297),(1414,1581102),(1415,11806479192865622065184),(1418,7261399777570449922926840881152070),(1422,1126002723395109034),(1423,12987016787981905813536),(1424,17531343052985563827470346),(1426,842273746773524627),(1427,1612416766616059942),(1428,17531416866987303042629638),(1429,8486466127797655748697),(1431,614087780911395617997314596928),(1432,16980467934),(1433,16712081577),(1437,9298280541413661376712),(1438,13577366650333239771216),(1439,619041052521112706395909251211),(1440,1288059731944095769),(1443,1135012669683630113),(1444,15053052124237174284313),(1445,9187564044322335940742),(1451,14430101705),(1452,7600923345158597246998),(1453,69520835551190734189486122),(1455,1288077325875019790),(1459,1581213),(1460,616566683599807453082953302169),(1461,9298244509318241714379),(1462,74962256293718160435380270),(1466,132502896590990),(1468,127005875372078),(1471,911198831170329078187952701488),(1474,16980582581),(1478,999917328065159306),(1479,118211393020039),(1481,1126002722925133963),(1482,16174817326),(1483,1058448728716075162),(1486,1116992771535577142),(1487,224854087524358),(1488,11806479223652350337056),(1490,1747432393037717551),(1492,1053937981793214605),(1494,1819489987075645487),(1500,8191286724913870004363),(1501,8486322025257252274310),(1502,896312544523829383),(1506,1044962122311000233),(1507,13824811023),(1509,623996742093032377854448730280),(1512,113809252540550),(1514,1040428282691272873),(1515,137451504222355),(1517,91276150149420264703877134),(1519,134702389682322),(1521,1288142746280001558),(1523,9298280541413661024423),(1525,127005875363990),(1528,132504104468526),(1529,1396148323836420134),(1530,1040455773166624934),(1535,164380478373928),(1541,72544146395566073649102998),(1542,127008760782983),(1543,8486511180284925698087),(1545,916151798998420677817390448690),(1546,128657693171850),(1547,16711852243),(1549,1049465171377447046),(1550,8707673947492133757067),(1551,16711917781),(1554,4787230567801684267853193982386351),(1555,102266863739049),(1557,1540279456911474743),(1559,927843788289327131),(1560,1080966175620202523),(1563,562985691509047338),(1565,4726370957172189611122971573862534),(1566,927847080649941007),(1567,164378196393990),(1568,6899902037667010003090),(1569,1126002722992414890),(1571,1139547061005803700),(1573,8523413693231168536710),(1574,8855473083357954695207),(1575,127008760971335),(1577,12215058455),(1580,614091105900292574227858055366),(1583,1130531065322496166),(1584,968374537145409671),(1585,8670987641421523443850),(1587,138548934877277),(1588,9298172445125791449244),(1590,6899902037667010003095),(1593,8191196638075767971982),(1594,16711819465),(1595,58337570675922776699854991),(1596,106113140965524),(1597,138553498763357),(1598,9335178538109181444277),(1599,1040455770549117063),(1604,102815948193838),(1608,139104932692168),(1612,118210050842771),(1613,111225640025577860217970735),(1617,1085491220154384596),(1618,11585037196439035723823),(1619,8486502189586064195784),(1620,13355929156955920621615),(1621,1121523315976298665),(1622,13872496542763753201720),(1624,1288131758478589966),(1627,129204428857483),(1628,106114617516192),(1629,2877899250978160459782),(1632,8597218688323167076558),(1634,16443400338),(1637,8634076139426289926282),(1638,9298280541963685331113),(1639,12618608822715979259926),(1644,927841582420713487),(1648,8892389088408227872910),(1650,138003139313814),(1653,1612347497450889254),(1657,623994324020014200917109104779),(1658,13208337187767973437478),(1661,1135043459364593742),(1662,9298194954321929101383),(1663,74962293209700666021634215),(1664,96768433111086),(1665,9150666051479267508390),(1666,9298276032309361516649),(1671,83571004416057),(1672,138554170392762),(1675,1581089),(1678,1135024761962668118),(1680,1288115259294613518),(1682,68727597662268),(1684,1612416766884765734),(1686,129207717519547),(1688,1035933474257379361),(1691,842273747646120104),(1692,138554908500148),(1693,1135039055613829232),(1694,18438258805648117498970122),(1699,15101075613),(1701,224852074258438),(1709,842273747176317063),(1710,4612194960923368480800),(1713,9150666030035837517881),(1715,1080977167783157775),(1720,127005875388591),(1722,12618036865563303231567),(1724,123708011577497),(1726,1126002722925289619),(1729,10469466139),(1731,1974465),(1733,75264524642109965081100456),(1734,117659959230487),(1736,96768432914478),(1740,9150620988537844391975),(1742,132506722099376),(1744,8486322025807343861928),(1746,1396163716999208998),(1747,6125438744705404038538038238920710),(1753,1008919572671488015),(1754,76170591731917752355733652),(1756,222654258888719),(1757,1035911484024561697),(1758,12953444512),(1759,12953428128),(1765,747805852612901954708832616486),(1767,1837537373954220104),(1768,127005875183751),(1770,74962256293718159898493070),(1772,6125540257300004097690147737665578),(1773,891425033308082321392344514600),(1779,563016481458970684),(1780,932341341542989970),(1782,213858971246598),(1784,132506990682288),(1785,72844680538322124993282214),(1786,132503232192687),(1787,15101190177),(1788,15101190304),(1791,123709957603485),(1792,891425031574052344718489354278),(1795,123709958029472),(1796,213858702778378),(1797,132506722099393),(1798,11437526291494759424041),(1799,767614100285683728870908674075),(1800,136189122091238943172161781766),(1805,1085495068646301872),(1807,53330676514872),(1808,1121528814004240556),(1810,36271058496239748084465688),(1813,1837521980254421017),(1814,9298280541413661106343),(1816,1139548160853377200),(1819,1288061931168702478),(1822,117657945956491),(1823,936862535235256395),(1825,28110587807869520008265734),(1827,9187564045425672847533),(1828,1010267275345448851108805279782),(1829,7261399777570449922909246547361830),(1832,12282282007),(1835,11437801047356919398438),(1841,19646963250823611354791942),(1844,96768164479022),(1845,3288653839),(1849,1139539912234213546),(1854,134702389682331),(1855,160950038866115298091547713542),(1857,240188477950899200426019979293),(1862,932341341542989959),(1865,1135012667334762560),(1872,129204361732238),(1874,1117021358502240355),(1875,132503030800430),(1878,1288129554824822810),(1879,307042983687456023622700843014),(1886,968374536742699155),(1887,96768432128039),(1888,93469629595694),(1889,12483526683),(1895,139104932995150),(1897,11437526309087952166950),(1904,3506368),(1906,508942495779250208),(1911,132506990534832),(1926,1837521980254511180),(1927,563003285104230429),(1931,3408064),(1932,68723839205405),(1933,1053947876390813729),(1936,138542827675677),(1938,1396163716932059174),(1940,132503030833198),(1942,11142342363015744405542),(1946,2914878330061172637728),(1953,84122707067023),(1956,1504245711217672239),(1959,4612194984015663063088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2497047 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae00789990831 0x25ea018c1591089 0x3cd4038827504e6 0x21141b087b680b7) (w 0x56614b87d8828b 0x10d4007877f126d 0x222a0d2c00f0872 0x1bc6dc865f175a)) (q (w 0x6ee30586dd1742 0x7a643782130809 0xa2c777420981fa 0x8e6443801a8427) (w 0x5e43e789771b75 0x3c00f801b0472 0x128424c83ba84bf 0x210c2f18893195a))) (q (q (w 0x2343d9883f06c2 0x1da40be882b04be 0x1244305878d0f02 0x6e00d82391082) (w 0x20320e7c00f039d 0x8e6580801b8036 0x97e00781670c91 0x5ac39983090981)) (q (w 0x1ba40ab81df08ce 0x1e143f3813b0c8a 0x99611c825e84c7 0x1fea13fc27506c5) (w 0x210c41f865b067e 0x39fa142c60b0dba 0x28cc13a827301f6 0x1f9c4488f3502ae)))) (q (q (q (w 0x20743fd8843067e 0x8e41328285107e 0xebc59e8ad08473 0x996380869f074e) (w 0x71213fc2fb04fd 0x22f43d941c580ee 0x16cc12186490326 0xc245594193801e)) (q (w 0x1ec6528ca90546 0xc3a142c60d0cee 0x1f640c9882b0702 0xbc3cc804f050a) (w 0x20f4286808509f6 0x16cc2ff88430bea 0x1d3c288881d0ff6 0x2a042c83b0c1e))) (q (q (w 0x44465b82271d7a 0x64e1348c270326 0x1864006874b0925 0x4e407481070182) (w 0x26d4062826b0276 0xb5c23d81930fb2 0x2a9c0f08737103a 0x182c36e87fb14be)) (q (w 0x13bc2284193801e 0x64c415812114d6 0x1c343c687fb0aba 0x1cdc02584f90e4a) (w 0x344440e883b0c16 0x3c5c3ae80850c4a 0x21600782390036 0x2ae20c9c70d03d1))))) (q (q (q (q (w 0x7a61d1839f112e 0xdf41d38acb03ad 0x4ec09c8107095e 0xc9413a82730e56) (w 0x2a9c52f804b04ca 0x17fc02b8843067e 0x1c3432286e908ce 0x157424f855d09f2)) (q (w 0x182c3b487370dba 0x75e27c87250e1a 0x3c42181e90e5d 0x9962968aee83d3) (w 0x9d619f889b143a 0x444112814b03d1 0x126c08241118036 0x2b5413a81111056))) (q (q (w 0x1f640eb883d0a1a 0x1c34392875d0c6a 0x13e478b873708ce 0x20fc30586450dd2) (w 0x1fec41d893f103a 0x216042801b0472 0x20e2088cea10c9d 0xe42e74085810a)) (q (w 0x1ec17b81f48297 0x210c0b681c514be 0x182c36e881d0fce 0x183435c84f90cea) (w 0x14442ae85f50ff6 0x16c131816e83af 0x20743f3883f038a 0x13e433a8267127e)))) (q (q (q (w 0x8e40eb87fb00b7 0x18420ebc55d010a 0x1c420f4c00f089a 0x17840f4882b08a6) (w 0x2a402789f30bbe 0x20f479a82a90a1a 0x1fec41d881d0fce 0x1d7430787750ce2)) (q (w 0x11da027c01b1e2e 0xf4c07f8e250a62 0x14342338ad501d2 0x1ba4154815701de) (w 0x1f9c41f805b0c8a 0x1fec41d893f103a 0x1d3c3ba875d009e 0x6c2ff860f1e2e))) (q (q (w 0x20e40eb80850472 0x24c411a8650809f 0x3c34090405b934a 0x1c342408906810b) (w 0x376c17940a989f2 0x241c27080e90eb6 0x183c3a784f90cea 0x1d419d897a82af)) (q (w 0x9ec268814f0276 0x75e30586dd04fe 0x278c1da846f09a9 0x3a4029848f0a06) (w 0x77408a41e9801e 0x7d649f839c822b 0x1f64112ca830f21 0x8d627c867517c6)))))) (q (q (q (q (q (w 0x123c2268aa30bb9 0x3c074860f0eea 0x20aa131c2a90473 0xaa411a80ff0472) (w 0x4c0de42358ff6 0xb9c420881d0272 0x19d4483862f17c6 0xaa4307867109f2)) (q (w 0x6f43818c52837b 0x1fec11a85150482 0x45417341bd8ec6 0x45615489930272) (w 0x6f411ac0ff0719 0x20e424e80148473 0xde446342679056 0x20ac13389750946))) (q (q (w 0x1b476188410092 0x13e4483862f0e4a 0x8e60078239037a 0x20fc12484251e19) (w 0x4c5808115173e 0x5441c87fb15e6 0xfc024882b1a8e 0x8d4483862f0f22)) (q (w 0x19d430581bd0a2a 0x8e4307867109f2 0x219c36c41bd8ec6 0x1ecc42185e30606) (w 0x6f211ccc531082 0x1d240bf41bd9a2e 0x4e45cf81f90cd2 0x22446528187063a)))) (q (q (q (w 0x19dc30787750552 0x2f6a0bfc1b30c1a 0x5fc23c816982d2 0x183435c817513ba) (w 0x2bcc15480ff0b82 0x1244415860f0ce2 0x2bca0bfc2410fce 0x1f9c0bf8267836a)) (q (w 0x5fe12084911056 0xaa413d89731c1d 0x183433886b90ec6 0x8040de82410c1e) (w 0x2eea13ac7d9107a 0xa16007841b177a 0x177c2ed846508a9 0x373c58f807c8517))) (q (q (w 0x1f6332866b0cf6 0xa2a148ca831d85 0x143410280030e32 0x183c3ba82a9138e) (w 0x3d427c86750e6a 0xa4441d862f01f6 0x9d441e81bd0ec6 0x8140948274840b)) (q (w 0x19d41318224840b 0x27fc11c422589f2 0x8967618241044a 0x2bcc24d801300f9) (w 0x20ac1e9801516be 0x90c41f8843044a 0x182c39b81390276 0x183c33884f90cea))))) (q (q (q (q (w 0x2cc412087e70482 0x1f641c800f040a 0x3d4020822b0225 0x44e0088891138e) (w 0x44c3f3422582de 0x13e4317867502de 0x90c102855d0482 0x654274407d80fa)) (q (w 0x25cc173816b18a6 0x19c43ec82411076 0x44e15481bd0c1e 0x98c4208e0d03fd) (w 0x20ac1258bf3058e 0x22444e380f501f6 0x44c317816f0e6a 0x13e433a87d90552))) (q (q (w 0x1f603e860f0ce2 0x1d8a026c4a90099 0x36f43ec407d80fa 0x183c338817502fe) (w 0x21c46a407d80fa 0x16fa043c00f087a 0x1154230817f88c6 0x7840d082c90d46)) (q (w 0x40c43e8bf303f2 0x1c74145850f036a 0x5ac5cf86690e92 0x4e409d82a901f6) (w 0x6f630787750ce2 0x7e63ec897305cd 0x19c40fc80ff0379 0xaa43ec855d0c1e)))) (q (q (q (w 0x1fec6c3807c837b 0x3ec07a8aac80fb 0x1d437741f981fe 0x183c338890705ce) (w 0x8a433485ee83ff 0x5ac081887d008a 0x1dba102c0f501f6 0x1c6038816f008e)) (q (w 0x25d439d83f518d1 0x3a43c78053143e 0x3c12087df00fa 0x14c6a3879080a7) (w 0x14e27c867500fa 0x1f211cc93d0f1d 0x3140ce4263926a 0x1f402987f704c6))) (q (q (w 0x1f9c11c807c80a7 0x169c08942398482 0x1f4120862f0fce 0x14e68b80530472) (w 0x1f6420849d03e9 0x44e4108c13104d 0x141a0fac00f0925 0x3c20c4239801e)) (q (w 0x9d6007850284c7 0x105a148c00f0835 0x3c2474297801e 0xaee0078a0c8547) (w 0x247a165c00f1571 0x3c1c942cd801e 0xb6e0078ae8859f 0x2afa176c00f1475))))))) (q (q (q (q (q (q (w 0x3c5c642f1801e 0xc160078cc08607 0x10d2183c00f18e5 0x3c665430f801e) (w 0xc5e0078c3a862b 0x2cfa18dc00f0cc1 0x3c6124321801e 0x32e00780ca8647)) (q (w 0x2ee21a0c00f18b1 0x3c6794349801e 0xd5e007887a86ab 0x252a1b7c00f0b41) (w 0x3c53a437d801e 0xe460078b2e86ff 0x25a21c9c00f1815 0x3c6534397801e))) (q (q (w 0x43e007810e873b 0x1421cfc00f1c0d 0x3c3964051801e 0xe960078dfe8747) (w 0x16da1d3c00f080d 0x3c65143ad801e 0xed6007882e8763 0x23021dcc00f11c9)) (q (w 0xa1c3ec400f801e 0x86e10d87d8850f 0x1f6210cc2190fb1 0x22c3ec41c98392) (w 0x7360e687d88117 0x1f62144c2890fb1 0x72c3ec4217842e 0x97612e87d88397)))) (q (q (q (w 0x1f62044c0890fb1 0x70c3ec425984b2 0xa0e14187d88387 0x1f6212bc2570fb1) (w 0x90c0e943bb92ae 0xefe3b687d883a7 0x1f621e2c24315e9 0x2e4c3ec43cd9776)) (q (w 0xf565ea87d8879f 0x1f621edcc430fb1 0x318c3ec4307860e 0xf9663087d887bf) (w 0x1f621f7cc770fb1 0x90c5a543f599fe 0xff65ba87d887f7 0x1f62202c24310e5))) (q (q (w 0xc5c3ec44079282 0x10261218a36862f 0x362a206cd7d0fb1 0x3a343ec440f8486) (w 0x105e1218b588827 0x1f62191c3230fb1 0x2a043ec43498692 0xd561aa87d88833)) (q (w 0x16a20dc4b50fb1 0x90c0f5405b8486 0x107e12184d683d7 0x1f62214c96b0fb1) (w 0xe6c3ec442b9956 0x10c61218ba88737 0x1f6221acce10fb1 0x90c1bf443788da))))) (q (q (q (q (w 0x10ee1218b6886ff 0x1f62222cb970fb1 0x90c46644479972 0x34e06987d88893) (w 0x1f62227cda10fb1 0x1443ec4451978a 0x116e6b887d880a3 0x1f6222fcdf30fb1)) (q (w 0x37a43ec446592aa 0x11a66fa87d888cf 0xfa21c7c38f0fb1 0x31fc3ec43e98486) (w 0xbae12182ea88d7 0x1f6214dc29b0fb1 0x138c3ec446d8b52 0x11ce49787d888df))) (q (q (w 0x1f6223bc24312b1 0x24943ec400f801e 0x11ee6ea87d888f3 0x1f62108c2110fb1) (w 0xdac3ec447d8a8e 0x120645f87d886d7 0x1f6202ec05d0fb1 0x8c3ec40838106)) (q (w 0xb1612182c48047 0x1f620dec2430379 0x2fac3ec4087810e 0x44608887d88487) (w 0x1f62241cc270fb1 0xa143ec410b8216 0x4a609487d8850b 0x20aa109c2130fb1)))) (q (q (q (w 0x152464844858922 0x123631180c28917 0x5d4282817704e9 0x123e029801a82ef) (w 0xc12249c0531019 0xc1630c86150d16 0xfc09c80131975 0xfe439a8b5f15e6)) (q (w 0x14c02744959056 0x12765ab8c908933 0x21f445380410519 0x40432f428d8ffe) (w 0x2d461f445d88ba 0x104008822b0416 0x229c5f982e105ca 0x9c403f81b510fa))) (q (q (w 0x9fc17b828c80ff 0x200c2fd8271029e 0x182c36e80530fea 0x1a8a146c60d0d72) (w 0xde4226851d04ca 0xb9c07481f50546 0x183c3a7860d0d9a 0x199c6f6822484cb)) (q (w 0x2424117833901f6 0x18344508e1f11d6 0x6e46f6862e844b 0xcec132866705ba) (w 0xbdc01984950f32 0x217c027827f044a 0x124c0b6884d10aa 0x1b7445086cd0cee)))))) (q (q (q (q (q (w 0x1574029860b0c1a 0x1fec1548057091e 0x20fc6ae88428067 0xa3402b84930373) (w 0x6f44da42258aba 0x6f616b80531012 0x221a019c2250065 0xce019822f80a6)) (q (w 0x10b2132c1910749 0x5b4421428d98ea 0x18542388b3a885b 0x157421644718ef6) (w 0x1fec2498057092b 0x5d41d28400893f 0x5d426280a08803 0xcfc1d283dc8143))) (q (q (w 0x15c20084a19086 0xce0ba84930066 0x1fd2112c225093e 0x2042200c0530802) (w 0xcc112426784ce 0xbf4077836a8067 0xcc4de8494844b 0xa9c173436b891e)) (q (w 0x9ac13782f7030e 0x2a9c52f833f036a 0xaa41b588431076 0x1b3430586dd0ff6) (w 0x26f4249860d0cee 0x173a1b5c48f0066 0x166421783c70646 0x18642f98e208647)))) (q (q (q (w 0x131c04343c78c2a 0x10be117836a810f 0x10bc1b5817511bd 0x13c3fa436b8066) (w 0x774188442f80a6 0x293c1a284f10936 0x203c07f860915e6 0x1e343b9811d090a)) (q (w 0xaa430686cd0c16 0x10bc2168492823b 0xcc28885f50aba 0x776029888706d6) (w 0x5b6414816d1011 0x77402981bd101d 0xb9a0dec36b085e 0x6f20eec41108ba))) (q (q (w 0x8bc1b58053009e 0x183c3ba8304837b 0x49a1a2c2a90623 0x20ac30686770d9a) (w 0x1fec2fa816d068a 0xdac247855d00a6 0x49e24980330a22 0x14c18282671055)) (q (w 0x183c3ba860d0d9a 0x5b6154848f06d6 0x297c0c3824503b9 0x210c19f8aa7186e) (w 0xaa40b683111056 0x1ae436686770ff6 0x16c305860d0dba 0xcc2478511024e))))) (q (q (q (q (w 0x10040de405b86d6 0x15ec1ee412780b6 0xdac28885f5024e 0x5d41dc80530066) (w 0xce01981bd00b6 0x7a02dc053003e 0x6cc173401f80a6 0x122c30c41018202)) (q (w 0x5b6138850a824f 0x203441f806b1085 0x15c2ae80530ff6 0x16c580822f00d7) (w 0x14c11d41878066 0x776050886a837b 0x1ac02d8b010065 0x124c0ba84a08067))) (q (q (w 0x15c01981870802 0x143455185da8067 0x20ec30787750552 0x1fec2478033107a) (w 0x1ae3a0885080b7 0x61e0ba83a51e35 0x4e09d80130229 0x2bcc07f8b5f0e6a)) (q (w 0x7d211dc82b022b 0xebc6e7426786f2 0x2b5c58f807103be 0x203c02488091422) (w 0x228430587690e6e 0x205427c870d0c1a 0x4543e2882b01c2 0x20544098581068e)))) (q (q (q (w 0x16c28a80531032 0x19dc36688a104be 0xcc3fd82a90c1a 0x1264024823a822b) (w 0x145430686cd1142 0x45602d87fb022a 0xb9c48380130c5d 0x3a430686cd0552)) (q (w 0x1784351844d0ef6 0x45411d82a90c2a 0x16c28a87fb003e 0x4e30686cd1142) (w 0x47200fc4010379 0x2bcc2ff81ab189e 0x121428980530036 0x6e019860d0d9a))) (q (q (w 0x17ac058835b149d 0x18343668485143a 0x1ddc154823f067e 0x14c11f883d0036) (w 0x7c12f805b0066 0xe945a3401b8026 0x12c413a405b82ea 0x73c02d833f1376)) (q (w 0x7c00d8493030e 0x4c0ba825f00a6 0x4e019860b0f1a 0x6e6ae81d710b5) (w 0x6c42f829f10ad 0x4c12f87fb0552 0x7c200dc4930066 0x268a00fc581069e)))))))) (q (q (q (q (q (q (q (w 0x3842058c85704e2 0x3cb419c833b01f2 0x9ec3b5803f04fa 0x1ae441e89870402) (w 0x183436682a90202 0x3e613884850066 0x9ec3b5835902d1 0x1fec15480f910ae)) (q (w 0x4c30686b90926 0x7c2009c01b0066 0x182c17b834f0ed2 0x46c1388ee5029e) (w 0x3e6441896e8037 0x40642b8d5d10b5 0x4560fd826b114d 0x13a08eca41081d))) (q (q (w 0x4c2478053137a 0x5a60c282d8809f 0x5a2027c04f0925 0x183433b850d005e) (w 0xaa4315875d0e9e 0xbe17d860f0eea 0x11440d485f1148d 0xcc16b8513023a)) (q (w 0x4c247854300ca 0x29fc119831c823b 0x13ec3bc869d03fa 0x20444e982c909ba) (w 0x183433b88130f92 0x5a630787750e9e 0x123c02787a30025 0x293a0c2c1bd009f)))) (q (q (q (w 0x13c242860d0d9a 0xf5a0dec1850552 0xaa40de8169005e 0x4c2d98053030a) (w 0x20f424785ff0c4a 0x13c0bb804f0066 0x3a4c3e44013823a 0xd2c244402f902e)) (q (w 0x182c36e835f11d6 0x392a027c60f0e9e 0x52c227411d85f6 0x2c9c5b5403d807a) (w 0x2664015829706f2 0x52e22582388057 0x12320b4ca6d0dc5 0x1f9c009c0330026))) (q (q (w 0x2d5c2ab86188067 0x1aa40a8824c830b 0xe6408884b3057e 0x20ac41f8843154e) (w 0x1fec256800b030a 0x8dc30587370926 0x123c02b83550906 0x1232088c8390066)) (q (w 0x446088815184be 0x616203821b0215 0x614085c0890215 0x4440198237030b) (w 0x27c0974111891e 0x2bc44f80e3013a 0x87c734836f1c7a 0x2fd42418243080e))))) (q (q (q (q (w 0x123204ec1cb0a26 0x2be117825f0222 0x38e5ab810f1675 0xc6c2b983170c31) (w 0xd54011800b01c6 0x123c05780c300ae 0x4460a884ad0066 0x4be1cb83150741)) (q (w 0x18c4098a1d1031 0x18e30686e70f32 0xcc05780230309 0x42c04e40238222) (w 0x444019802302b2 0x2c0c08783768047 0xc8c26c8434813b 0x8c2478483095a))) (q (q (w 0x26f401140af8066 0x38dc3d3410b891e 0x30c0858622821f 0x3ca472340af815e) (w 0x120c4d681a90a26 0x72c011848f0902 0x221a011c033015e 0x852057c05303ba)) (q (w 0xce4201410b80a6 0x18340a78ee50d72 0x5d447a411184e2 0x2254219826282a3) (w 0x14cc2c9816c82b3 0x1bc32f86670ec2 0x109419c833b00ea 0x9c40a784d1015a)))) (q (q (q (w 0x1da441d883f0016 0x127419088390c16 0x8dc312861d00aa 0x14442ae848f0066) (w 0x15624987fb0046 0x1540c2c1b90045 0x49a02ac7fb0926 0x4c08881f71ce6)) (q (w 0x20fc011848f0a2a 0x61402a84930ff6 0x15ea02ac7fb0926 0x200c13887990b3a) (w 0x8c02987f5024f 0x8c0298126830b 0x15c24981b9024f 0x8bc02ac0550046))) (q (q (w 0x1e7a02ac0551bee 0x6e603781af0ff2 0x3ac415843b0f71 0x4e4522862f01ee) (w 0x3ae011848f055a 0xb1c19d81b9004d 0x9c40a78ee5104a 0x1ae4011801300a6)) (q (w 0xcc075883f0c1a 0x3ae24987fb00aa 0x44200fc2c7003d 0x145401180130ff2) (w 0x3ac24987fb107e 0x15441e40eb80aa 0x14342bc80a68273 0x29e30686b90402)))))) (q (q (q (q (q (w 0xce419d80270272 0x18340a78ee50d72 0x123c2ff80130ff6 0x124c138862500aa) (w 0x59c31f40278046 0x23e41bb829707ce 0x225c268806d028e 0x123c24980271562)) (q (w 0x2152013c0eb0046 0x53c7728101014e 0x17fc0c284931aba 0x3ac0118055091e) (w 0x1f12053c83f004e 0x42c2ce857b10ca 0x40601180530fea 0x49c58788dd0221))) (q (q (w 0x182c36e810104e2 0x20fc01380a70a2a 0x3ac01180550026 0xd0c050822f004f) (w 0x210a013c0270066 0x1562478027137a 0x16642cd83c706ed 0x9a46ce8eef0a9e)) (q (w 0x124c2478027154e 0x9a02ac7fb00aa 0x3bba053c48f137a 0x2a9c53f82690afe) (w 0x20f410088431076 0x15424980270ff6 0x123a011c0a70046 0x8e01380231602)))) (q (q (q (w 0x8a013cb6b052d 0xde41314023815e 0x29e011849880ab 0xc643c540af8926) (w 0x14bc1db8cfb1052 0x1862075c62d0ea2 0x123c01984830726 0x2bc07087908203)) (q (w 0x1834450810101d2 0xcf41b087a68203 0x360c07883250af6 0x2bc02982650f22) (w 0xcc249860d1142 0x4063fd81011056 0x53a085c02303d9 0x360c05189b50156))) (q (q (w 0x42c057805304ca 0x2ae08080230926 0x14c13281670af5 0x1b7432d80af0186) (w 0x2ac01986890c16 0xd41328c308203 0x40401980af0156 0x14c13280a2806b)) (q (w 0xd605780350202 0x28e26f807b021d 0xbca055c22f0069 0x42608481018392) (w 0x18541ae8475073d 0x2ac1d2810b8f2a 0xd4247817500a6 0x32c0078082806b))))) (q (q (q (q (w 0x14740d58260801f 0x18b43a886190a5a 0x204406188bd13d6 0x8c00980530fc2) (w 0x15ec1924083814e 0x1f843e281370f46 0x20400980530fea 0xb0413b40ab806a)) (q (w 0x1e64398822903c2 0x4dc19e824f1466 0x16cc00987df0f82 0x17b4179410f806a) (w 0x1ffa088c1ab1cd6 0x49e01187f719ea 0xc946178cf512c1 0x1e643a88111024e))) (q (q (w 0x15ec41580230c5a 0x18643d188bd0a5a 0x204029810f0186 0x123c04180ab006a) (w 0x2ccc17582f28107 0x1bd40bf8d748157 0x21bc27084211e1a 0x1c9409d80ab1056)) (q (w 0xc2407488a10e16 0x183431684f9136a 0x30f44088035018a 0x1fd440487e1101e) (w 0x8c0098053014e 0x20401181da8027 0x30bc4e040a7806a 0x43e01a80810046)))) (q (q (q (w 0x29c087807b1a41 0x4c040860d1142 0x4e01a848f0106 0x492040c0231039) (w 0x20e01a80231606 0x2e142638a6f1be1 0xc94036857b07fa 0x22843fd8ec31962)) (q (w 0x99401a8b330c1a 0x123c057803300a6 0x19cc20e80828067 0x7d41bc80530102) (w 0xcc011809101d2 0x632041c48f015e 0x28a048c02300a6 0x204770867504ca))) (q (q (w 0x3b8433a80910f56 0x8c019801300a6 0x4e041882b015e 0x123c0098b010069) (w 0x23402988870027 0x4e009803500a6 0x2caa011c6f31759 0x20742518ccf0702)) (q (w 0x1f1c3a188288067 0x33f43504035903e 0x8e2029c85510b6 0xc4c0094081832e) (w 0x23616680128107 0x246429858f10c1 0x216c2fe898b14f9 0x182c3c087ed10b2))))))) (q (q (q (q (q (q (w 0x246048885c8147 0x206c053cb851319 0xac400940af8026 0x44615a8012821f) (w 0x4a093c6210025 0x8640094137843a 0x4ee19480128273 0x4a0a0c1410025)) (q (w 0x4fc00941678656 0x5fe1978012827f 0x4a0c2c3330025 0xcc4009418d866a) (w 0x6f630f80128373 0x82a0ebc32d0025 0x20c15741db8106 0x7b6041820683bf))) (q (q (w 0x4a09ec0830279 0x85c00941fd841a 0x81e19380128403 0x23c2105c2b70025) (w 0x2594009420d8106 0x85e1dd8012842b 0x4a10cc2f10025 0x2674009421b97ae)) (q (w 0x87e1e78012843b 0x4a117c9230025 0xf6c009423391c2 0x8fe18380128477) (w 0x4a121cc6d0025 0xf7c009424d9882 0x97e0418acc849f 0x4a130cb250025)))) (q (q (q (w 0xfbc009427798be 0x9f669b801284f7 0x4a14fcd2d0025 0x101400942a99ab6) (w 0xabe0418b20855b 0x372a158c0831a79 0x311c00942b58106 0xb262fc8012856f)) (q (w 0x1a12166c40d0025 0x322400942eb8106 0xc1664c801285e3 0x4a183c41b0025) (w 0x2c74009431188ae 0xc5624380128627 0x4a18bc4450025 0x34c00943198892))) (q (q (w 0x7600e801281a7 0x4a18ec45f0025 0x246400943218d92 0xc9623280128647) (w 0x4a0b2c1650025 0xa6c00943279392 0xca60418b288537 0x4a195c46d0025)) (q (w 0x84009432d88de 0xcbe19b80128043 0x4a198c3f30025 0x11e4009433388ee) (w 0x8b6041822c866b 0x4a108c2110025 0x2bf4009433788fa 0x5260a480128673))))) (q (q (q (q (w 0x352009c4150025 0x20c05240d58106 0x20e0418204814b 0x177a102c3bf0351) (w 0x3d405a80b70aaa 0xcf65c780208677 0x78a19fc7090c19 0x38b40f141c18382)) (q (w 0x1fcc5ce85d8868b 0x3a9442943478aaa 0xd7e016839686ab 0x31c734802d0605) (w 0xfb446487ea8607 0x1fac2c787f286d7 0x59e0b380c286df 0xe4e093899f049d))) (q (q (w 0x93a072c0e51039 0x20ea10fc393043e 0x125c40e883f020a 0x12b414241058936) (w 0x163c4fc81f7077a 0x20ec41e88430a1a 0xcac316875f107e 0x1d54526424f8a22)) (q (w 0x93a142ce0903f2 0x1aac0f6424f811a 0x12cc08c82291236 0x1c42c785811e9e) (w 0x20ec41e804b163e 0x1834450881d107e 0x1c3430587690e6e 0xcac08cc84309f2)))) (q (q (q (w 0x7b6046824f0a22 0x7b60f68129110d 0x4e405785110655 0x7b60f68838815f) (w 0xa24196840b0ba1 0x49c288821e849f 0x38c454d823a843f 0xc7c718423b907a)) (q (w 0x1b9c134831103ee 0x203430682ff142a 0x6f4420883b107a 0x84421b879a8623) (w 0xcb604381ec863f 0x1f9a11dc1bd0475 0x8ec0f643118622 0xa24188423b8432))) (q (q (w 0x8ee10c81ed0476 0x14340b981b114d9 0x20ec41e88430a96 0x1b9c3f3881d1082) (w 0x1d4430587370c1a 0x7b45ca880d0c5a 0x20e410c832d0476 0x29346a5875a82e7)) (q (w 0xe04286837b014a 0x20f41e98b5f038a 0x1c943f3881d1076 0x20ac756862d0ea2) (w 0x29627c860d1142 0x2ccc30a89cf1455 0x16cc05280c31606 0x5cc41c82110bfe)))))) (q (q (q (q (q (w 0x29610c832d03da 0x2940ba8bf1110d 0xde417140a583da 0xc0c753827c82e7) (w 0x16197800507ca 0x294095800f1081 0x5cc760400f9072 0x12b41de81f70522)) (q (w 0x210c28689f90b1e 0x18b43af883b107a 0x5ce10c883f011a 0x36420e2c4ad05e1) (w 0x131c25682130072 0x84e12e81e283db 0x143401386af04c5 0x7b60f680c28477))) (q (q (w 0x52419a417382e6 0x4c40c6414983fa 0x76074801d0c5e 0x52400e810106ad) (w 0xb340d4401d837a 0x7045c2801d037a 0x20ac0828122803b 0x182c39b883f103a)) (q (w 0x7427c87250e1a 0x3c10c81730232 0xfac1fb401d814a 0x6a422185a500d2) (w 0xf4400582b3013a 0x140e084c7064a 0x126c58a40058432 0x12c1c08121092e)))) (q (q (q (w 0x20f4421882b0a1a 0x182c39b881d1076 0x17fc002862d0ea2 0x7404685b30432) (w 0x20e40b980a5001e 0x160528241110e 0x3e00281bd1259 0x13e433a8c5302e1)) (q (w 0x1a62c7883c803b 0x27641f883b1086 0xc5404680a583ee 0x20ac6c684a28203) (w 0x46650a87e6820b 0x44416a80db0bed 0x243c0d48ae101b2 0x8040fe82691d4e))) (q (q (w 0x1e2206dc60b0dba 0x154c2258df105da 0x131c002879b1796 0xc5404681fd0202) (w 0x4866bc801c8203 0x48e1e6806d000a 0xf34091827b0015 0xd7c20941238536)) (q (w 0xa6c091808b02e7 0xa040ea8ec08117 0x24f46c641239b22 0x1b4143812083ab) (w 0x363401941218246 0xb449e8ce51056 0x5c2014cec10052 0xa403680c703aa))))) (q (q (q (q (w 0x21040458121030a 0x13e439286750202 0x8ba014c005062a 0x9a408c402d8202) (w 0x136c1b581ab1a02 0x203405181d7053a 0x1d443ba8029005a 0x1834316860f0d9a)) (q (w 0xa60808841062a 0xb61178289063d 0x9a43f38a151019 0xa4016808d063e) (w 0xa618a81011082 0x1fba019c3d3120d 0xa2045c7ed06de 0x33466240c782ce))) (q (q (w 0xdf447682bc819b 0x1fba08cc0e106ba 0x1fc43f687f31bce 0xa6c0b983cc8243) (w 0x4c410c833f0247 0x12063c0c70052 0x4643c7417382ca 0x1f9c317882b01d2)) (q (w 0xa409880051d5a 0xa606384f90cea 0x50c73e84cb064d 0x292063c21b02fe) (w 0x8640a8817511be 0x48a08cc0050052 0x46610c8119095a 0x12440ba8bf101c9)))) (q (q (q (w 0x46431687510052 0x5d40a541518432 0x2034075883a8297 0x23424280a3039e) (w 0x52c42081190432 0xa6002802902a2 0x34c1178473049d 0x49c09c80af0afa)) (q (w 0x272057c5110052 0x7dc0fe80a7172a 0x38b40eb40a78052 0x8bc00e806d1d82) (w 0x29c01683670332 0xb60028029015e 0x1f9c31782210f1d 0xc52016c02d0262))) (q (q (w 0x87c19583cb018e 0x1409381390afa 0x3c05240a78a22 0x3a423840af814e) (w 0x1b4019890716ae 0x1400780af0246 0xe9a007c0a70052 0xe9c60b82db073a)) (q (w 0x18641d982ca815f 0x2be057812506e6 0xbdc17d82b110f1 0x7dc6c8842904d2) (w 0x3fc01f806d013a 0x1b9c3f380250066 0x2bc415880d0c1a 0x14014800f02e6))))))))) (q (q (q (q (q (q (q (q (w 0x21c007c02d014e 0x6a42f9861a805b 0x289a043cea70b92 0x1421f8087199a) (w 0xf2043c21f0422 0x3c0468087098e 0x3e061802d0052 0x111c23a85570c35)) (q (w 0x77421c81470866 0x3c0ba82750472 0xa32016c0050052 0xd642c2403d8662) (w 0x20340c3805b14ae 0x124401e8177039e 0x9d42588239083a 0x87c0a5803d82ea))) (q (q (w 0x14014800f005a 0x1f2c1b489f0801f 0x6f418340299086 0xcf41828334805b) (w 0x3a41304087801e 0x4bc036825d02e2 0x19d41008335010e 0x3c19e821909f2)) (q (w 0x9a46878362810f 0xa7419c802f042e 0x25d4043884103ae 0xcf41208005005a) (w 0x864007860d0dce 0x21e4968004805b 0x6f4052c2190149 0xf243a240a7810e)))) (q (q (q (w 0x224174820500ba 0x82c19c8467042e 0xcf400281d7021e 0xabc3ce405d801e) (w 0xb1c4a483510616 0x1e641b18227077a 0x22413482050636 0xce4017803b042e)) (q (w 0x1740eb829d021e 0x21c0de80a71082 0x90430686e7005a 0xb610c800f067a) (w 0xcd410980e3025d 0x3c046833d0402 0xb410c81d7005f 0x82c716846680bb))) (q (q (w 0xb4046802f00ba 0xd0a016c00f0432 0x3c002802d0142 0x43c164402d83da) (w 0x7f410c800f0466 0x724005402f814a 0x424086835680bb 0xd5a043c30d0f66)) (q (w 0x9a468081c905d2 0x75c105808711d6 0x90440688410922 0x2260298836810f) (w 0x18b43a8808701c9 0x3c10c802d005e 0x6a45c2809c805f 0x70410c81f703fa))))) (q (q (q (q (w 0xf40024087801e 0xd140eb403d8432 0x14017808702ca 0x33c044402f801e) (w 0x1e241b983b10962 0x1b440e859f083a 0x25c6c883570afe 0x6ac0e482e907ea)) (q (w 0x43c105831d08d2 0x210420c816503ae 0xbc10c802d0202 0x10fa016c00f000a) (w 0x2fc2e782d50be6 0x81c0f182ef04ae 0x7f40a481a90072 0x3c06181c1000a))) (q (q (w 0xbc01681d70073 0xddc60f81c6810f 0x2c60e85a50b86 0x72436b8d910c32) (w 0x82c18e846904fa 0x70401c8087021e 0x3c002802f005a 0x5bc008862e805b)) (q (w 0xb2008c4f90cea 0x25e46c8402f82ce 0x19d42b7879904d2 0x171c11f403989f2) (w 0x25341a8408785ea 0xd2420e837916fe 0x2c02c81410576 0x20fc1208a8904d2)))) (q (q (q (w 0x6ac420800f067a 0x4c445d862e80b3 0x25e007802d0113 0x4fc0a0805d010d) (w 0x203404b81790f96 0x13e433a802d0482 0x124401c405d801e 0x119c19c805900a2)) (q (w 0xb40988241067a 0x182c3b48173005e 0x82c10c862d0ea2 0x18ba01cc00f00ba) (w 0x392028c1c91ca2 0x18bc074805106ae 0x82c31687510262 0x86402e8039005a))) (q (q (w 0x12440724051801e 0x18b43a8803900a2 0x11a454440398432 0xe402e810f0416) (w 0xbe016800f005e 0xe6017803d012d 0x1401c81650689 0x222017c00f005e)) (q (w 0xbc0a580c30276 0x160078005005a 0x3e23d825706c9 0x9641b2402d8a26) (w 0x2a3c44c402d805a 0xbe27c87251056 0xde41da825d0a55 0xc5c28989e7005e)))))) (q (q (q (q (q (w 0xc5c0164039800a 0x152c420402d800a 0x146090856f007b 0x1f2c0288f211019) (w 0x41433c82e480a3 0x1f9c4ba8d8d0c86 0x1b340dc81bd00a2 0x13e430687250dce)) (q (w 0xc5c289800513ce 0xe46fb8039005a 0x141f18334805b 0x223201cc3170a26) (w 0x20e45b38c670442 0x23401684f911c6 0x241c036800e80a3 0x3fc0f4882a801f))) (q (q (w 0x144c02887e7001e 0x345c002808d062e 0x1834373803c801f 0x264190403d8fce) (w 0x11ec296806d0882 0x1712028c00504ee 0x6a415f88430df2 0x22541bc80510386)) (q (w 0x13450c84a5059e 0x1c34289800504fe 0x1e0430686e709f2 0x285417f81bd0c16) (w 0x20ac01e8841107e 0x203441c807d0fce 0x13e447181fd0372 0xf60078317005a)))) (q (q (q (w 0x3843e589f11085 0x1834373880d05fe 0x20ac2d58c4a80a3 0x203442082ff00a2) (w 0xf40dc81bd0fce 0x18343668513000a 0xe40038317005a 0x6ac769403d801e)) (q (w 0x1f9c625880d1082 0x3c01e8491090a 0x18343668039000e 0xc5c01680050a26) (w 0x81c061400783ae 0x395c420400f800e 0x6ac30686cd101a 0xa7428980051a06))) (q (q (w 0xe679287e6805b 0x864586802d000d 0x1c14183d4800f 0x2e54003c00f000a) (w 0x2fd412e83b4801f 0xed2016c139072a 0xf609c8e690a46 0x182c06d878114f5)) (q (w 0x141cd833503fa 0x2342f181390a26 0x23440682ff1086 0x1f9c420800f000e) (w 0x3694735803280a3 0xbfc3068a150d9a 0x20ac420880d0fce 0xda019c00f00a2))))) (q (q (q (q (w 0xcc028c17517e2 0x1660eb8033800e 0x1b341348ebf05c1 0x210417f860d142a) (w 0x3c14e880d0fce 0x1c028803300b2 0x1f9a007c167000f 0xce306880d044a)) (q (w 0x39c17f8f1910c1 0x8343f387cb101a 0xe6c6c88269050e 0x3ab40b7882b00da) (w 0x3c0038131000a 0x1b9c27c86750a26 0x14604682190c1a 0x1409f8141066d))) (q (q (w 0x1440038d170f0e 0x141f1820c80b3 0x5ec0ce883880bb 0x144289805d0f96) (w 0x1e1a02ec00700b2 0x144c02e83e3041a 0x144003800500b2 0x131c09f8a8880b3)) (q (w 0x1645f8814b0da6 0x3c003805102ea 0x2db435a8b78800f 0x4e00980c2801f) (w 0x3e0028007001e 0x144c509827d08b5 0x1c007813903fa 0xc7422d4051800a)))) (q (q (q (w 0x1c00781cb00a2 0xf430c4007800a 0x1162007c005000e 0x44416a80d10be6) (w 0x3a46c680d9007b 0xb4007806d120e 0x4e4289842b0352 0x3e00381fd000a)) (q (w 0x18343f386e70051 0xf440680dd01b2 0x6a4088823303ea 0x7f409c85130856) (w 0x1862014c005000e 0x1c014802d8a46 0x9cc0314029800a 0x19a43ad81a1033e))) (q (q (w 0x20fc40e80770cd6 0xfc17282fb00ce 0x18bc48386cd0ed2 0x2034306860b0fce) (w 0x15241bb82cb022e 0xafc2ff85150a4a 0xd940888233015a 0x178405f80e9001e)) (q (w 0x144c21581a90be6 0x1c0fe80050272 0xa405f82d5005a 0x10ac0d483650222) (w 0x1c0fe80050a26 0x72014c1ab0272 0x6a430a82d31e86 0x7f409c85130856))))))) (q (q (q (q (q (q (w 0xb60368005000e 0x8040168ae10039 0xa47348c4b00da 0x4e42898335001e) (w 0x19c1bb400f800a 0xf416a81170be6 0x210a00ec0dd0222 0x18542f0883d0c9a)) (q (w 0xa609c8c7b107e 0x107414b8c15038d 0x20fc30587690b76 0x8cc100801d0052) (w 0x10ac0d483350222 0x14b456d826903fa 0x4e428982570a4e 0x3c12c80070092))) (q (q (w 0x298441f401d800a 0x9a430588390ed2 0x65c3d940298272 0x107444482870066) (w 0x9a430587690b76 0x746258029107e 0x3c12b85270a5a 0x6a419a81110466)) (q (w 0x1c09c85130856 0x142a007c1fd000a 0x20f4421883f0b02 0x9a4296860b0ed2) (w 0x2340e6846b0a4e 0x7609c8513000a 0x3746da85f305a9 0x1c04681dd0da6)))) (q (q (q (w 0x1e1a014c1750222 0x20340c0883904ca 0x74007817506ce 0x2f7c30a400f82ce) (w 0x76007800703ae 0x144c1c781c50351 0x3c016c0050432 0xcc08881d68067)) (q (w 0xe200ec00f003a 0x312c0d5860d0d9a 0xa7415c82a31056 0x87428981d70486) (w 0x7600e800f000a 0x1a019c29d0071 0x740eb82d10c2a 0x124012401d801e))) (q (q (w 0x9600e8131000a 0x31ec41c893f0dd1 0x1dec06686148073 0x4c431780e90072) (w 0x13e433a87351056 0x9410681310fce 0x76003808d003a 0x73476080131819)) (q (w 0x9601981d68027 0x121430686cd0356 0xe609486d28067 0xf63c381751b7d) (w 0x144c01680331895 0x4c00e84910432 0xf2016c005001e 0x144c1c781a9041a))))) (q (q (q (q (w 0x4c00e802d0432 0x56a016c005001e 0x21ac005877300be 0x5d41b3802903ba) (w 0x6ac01284848053 0x144c24880291896 0xb430686cd000a 0x140078013003a)) (q (w 0x42c01c40258432 0x5d41b38025041a 0x1c0078013003a 0x140038b01000a) (w 0x3c0e581e2801f 0x37e2002c005000e 0x341439340078336 0x3e3f9885510b6))) (q (q (w 0x31ec2c080c914b1 0x3692009c93d107a 0x2d6a00ecc4d1ac6 0x1e440a402580e6) (w 0x46c2c788108053 0x22c0128029001e 0x18b43a880a30122 0x241c041816e804b)) (q (w 0x1f8431c88128053 0x3e2016c811102e 0x184c3d685d506c2 0x6d4297809505ce) (w 0x1e04408881701fe 0x1430786710c16 0x190c1b086948067 0x6040be814500fe)))) (q (q (q (w 0x19c401987e7000a 0x18b430786dd11fe 0xce3f384850c16 0x20ea01cc73f1019) (w 0x1401ec271114e 0x9340568da680a3 0x9fc02881f70496 0x53c77282c70dba)) (q (w 0x23fc306898100ea 0xe430582710c5a 0xad201cc7e7000a 0x20fa028c22b17fe) (w 0x23fc01e40398072 0x1aac0ed403d8c5a 0xa8438e828a80b3 0x3ec07f897f0cd6))) (q (q (w 0x14cc10181ff0676 0x7444e981b50b1e 0x1d4440888191026 0x7c42a405d8c5a) (w 0xbdc1704063909e 0x47402740778542 0x13e0358857022a 0x9b203ec177110d)) (q (w 0x40c3cf85791b72 0x1fe0da862d11fe 0x1fc041c1f70319 0xb9c14e82ab0542) (w 0x19c440881b51b4a 0x1fe07f81270c1e 0x6d460782650f9d 0xa740414087800a)))))) (q (q (q (q (q (w 0x5e404382e71e5a 0x121407f807f0302 0x19c431688ff0fce 0x73c09380050c1e) (w 0xb9c1c286ee80ff 0x6d42c786a10a66 0x204440c881303a2 0x2260c387708107)) (q (w 0xbec155807512fe 0x1dc79682e704a6 0x6040bc80871b4a 0x1407f808304e2) (w 0x1d4447f87e7090a 0x20e30786710c5a 0xe40e7807d00fe 0x179c3e440398e7e))) (q (q (w 0xcec07d897f0542 0x14dc35082a503fe 0x1f8440981d1036a 0x18b43a88811102e) (w 0x1102043c60f0eea 0x12a43aa85e70a7a 0x11c1498e0912fa 0xcec0778567028a)) (q (w 0xadc483816f0afe 0x213c1358249048a 0x6cc0d682ff142a 0x19d40de8d99036a) (w 0x1d7c305878109f2 0x1430787750c5a 0x23241558db8808f 0x1a82045c859175a)))) (q (q (q (w 0x229c0458091854a 0x1dc31688ff0206 0x25fa045c60f0ce2 0xa419d80fb04de) (w 0x13e433a890710fa 0x183c33880770eea 0x8ac1aa82d8812b 0x91c4758799142a)) (q (w 0x1d442d9808b012a 0x22e30787750c5a 0x3ec4bf8db904a9 0x76417282ab175a) (w 0x6a417f88c9142a 0x1dc0458853109e 0x18942d98065008e 0x183c338862d11fe))) (q (q (w 0x15fc15b4047800a 0x9144c0409794fe 0x3542ed40998496 0xc06085e70d82) (w 0x641c0809d92fe 0x367448387e30676 0x182c36e8269048e 0x1fb4101860f0eea)) (q (w 0x146c29b852d0a3e 0x1d442aa860d0132 0x98a050c7eb0c5a 0x1f8c03680a5887a) (w 0xde405086331302 0x1fb404b80990a3e 0x11c3f585550fe2 0x1431687510c1a))))) (q (q (q (q (w 0x361c3128057010e 0x2b72023c0050072 0xf64757406580ca 0x95453f8a17036e) (w 0x1f9a050c62d11fe 0x11e01c804700ca 0xa627c86750051 0x28545d28e0905c9)) (q (w 0x19c461e838b00ee 0x196037807b0c1e 0x27b422083af02d1 0xbfc36e87810a96) (w 0xa8417c82e0814f 0x7ec15381fe815b 0x1a840d882a50406 0x18b43a8885b0a1a))) (q (q (w 0x183c33881b5015a 0x143433483f0817f 0xcec07d820303f6 0x1d4448381030052) (w 0x6d405687750c5a 0x1e22060c60f0ce2 0xc3c1ba80c3887a 0x31e31687510056)) (q (w 0x29fc3cf82310755 0x143415581b112fe 0x1ec06388230226 0x2b4060806d00ea) (w 0x1dd4338862d0ea2 0x31e00281b50c1e 0x794101866b1c91 0x21f4081833b01f6)))) (q (q (q (w 0x146c3078775120e 0x3263168751036a 0x32403d8e0b104d 0xd5442c851b0a5a) (w 0x1d442d981b5018e 0x1d52063c0050c5a 0x11841d7853d0446 0xb7c4f684410d46)) (q (w 0x182c3c081ad05ba 0x79422040cd8bc6 0x94c12a897f0602 0x3ec068c0cd015a) (w 0x19d44838b5f0676 0x23fc305878109f2 0x183c3ba86710c5a 0xa5a069c5e3109e))) (q (q (w 0x2084187843d0efe 0x2154069806d00f6 0x16cc00280c710a6 0x194c29a81f8818f) (w 0x1e0419d81bb13a6 0x1dd431687510c16 0x1d42f181b50c1e 0x34e060806f00f6)) (q (w 0x194c06ac43d00a9 0x34c17240db85fe 0x304036806501b6 0x6d43078671017e) (w 0x1ec0528826817f 0x260c064837900da 0x16cc05f835510b2 0x29a052c62d0ea2)))))))) (q (q (q (q (q (q (w 0x20442f18a1504de 0x31c052885310aa 0x296002860b0b66 0x134c2c4804312f9) (w 0x10e0818a7f142e 0x349429f83e11c85 0x2fe05e83290586 0x2fc0db80190d41)) (q (w 0x19d4483816f0aa2 0x1dd42ed878d09f2 0x18b43a885350c1e 0x349205fc60b0f02) (w 0x19ac3f482c31b9e 0x1bc66c81a50652 0x2f405f806d00ea 0x2e743f685db0a6a))) (q (q (w 0xd1c3f985550fe2 0x1d443ba80a50fd6 0x182c316860f0f02 0x11c01c80050432) (w 0xe1c0f38da4817b 0x260c28d8e010752 0x275428e40c7836a 0x322069c62d0ea2)) (q (w 0x34a014c0290a1a 0x1403681b501aa 0x10e4bf80428193 0xb9c05c82c109f6) (w 0xea4142862f05ca 0x20a428687270d42 0x1ec03780c91046 0x16cc0da802900ea)))) (q (q (q (w 0x19c431687510bfe 0x20ec069c0050c1e 0xe405e80470432 0xea40f28540808f) (w 0x1a8412d82530032 0x37621e823a817b 0x1f9a070c06d19b2 0x8a413c4047808e)) (q (w 0x21f4081835b03c2 0x5e40be803081c7 0x38a018c8111a62 0x13ec70040e38b66) (w 0x262c1c5850d01b6 0xa3c07980c90b66 0x1b403d8db90eb2 0xb9c15582a101c6))) (q (q (w 0x3fc0ba81b505ca 0x18b43a884850fce 0x326002860f0ce2 0x864064828f0061) (w 0xc602381750072 0x94404f86bb178d 0xcc41b2826906ce 0x2a1c453403983ee)) (q (w 0x60a023c62d11fe 0x21143e78b4103e6 0x66c0c782690f6e 0x21541b38365032a) (w 0x19d4305804710a2 0x2c01c800d09f2 0x6e40fb81370222 0x18b447f8031030a))))) (q (q (q (q (w 0x2032006c127000a 0x8740fb883f007a 0x199a006c00d000a 0x144796403980b2) (w 0x9c40a7888505f6 0x3600687e6807b 0x6f419982d10fb9 0xfb43de4047834e)) (q (w 0xb9c077883d032a 0x7dc0eb829d06ce 0x18b43a8800f00d2 0x6d4023860f0ce2) (w 0xaac03a8042801f 0x215c26d80c10362 0x3c42e885f00d6 0x1dd43168751057e))) (q (q (w 0x3e41d80470c1e 0x21f435080550531 0x10e1b28269036a 0xfc09987d31c55) (w 0x2d040c18425119e 0x21543db88450f9e 0x63c41e804310a2 0x24c04f81950336)) (q (w 0x3c1b3836504d2 0x13e433a860b008e 0xfe1d481f8801f 0x7fc39386a10406) (w 0xbec0588f2d07f2 0x21c0398079110a 0x1b7431281bd18fa 0x18b43a888ff0c16)))) (q (q (q (w 0x7e40ff4043836a 0x1dd402e85330c6a 0x1c9c1d482030c1e 0x6d4350862d0ea2) (w 0x30403c806480a3 0x94028885d102a 0xe2012c1b50146 0x254115805100de)) (q (w 0x53c44282fb1e5a 0x23fc30586dd00ba 0x6d430787750c5a 0x217c02788148073) (w 0x10c01285ff0072 0x1d4447f82bf036a 0x6f463e40258c5a 0x221417f806310a6))) (q (q (w 0x21444088271029e 0x1da436e800f004a 0x38fc50b400f8c16 0x1d341258379083a) (w 0x18b43a883ed147a 0x3c3f3402580da 0x360188005001a 0x83a007c9d90c59)) (q (w 0x6b4153403981ea 0x94c48381fb0406 0x10e31688ff001e 0x1edc06f806709b1) (w 0x23ac43882fd0f9e 0x13e42a8d871022 0x4d43e7818903dd 0x3a40778e090f6e)))))) (q (q (q (q (w 0x13e433a890702de 0x92401c8db880a3 0x20445d68ba500a2 0x13c028c26906ca) (w 0x3401882bf014a 0x864002860f0ce2 0x28546c38810809f 0x10c03d8ecf10a6)) (q (w 0x213c0278051057e 0x19c40068031057e 0x10e00282190c1e 0x361c11588791025) (w 0x1d6c063850d03b6 0x199433586ad0dfa 0x16cc01c807500f6 0x21f402085ff036a))) (q (q (w 0x1d4430586dd097e 0x10c30786710c5a 0x3410c80a5000a 0x30f406e88128083) (w 0x1d40378e6300da 0x16cc15f80390052 0x183c338862d0ea2 0x1041348365036a)) (q (w 0x3401880a50bfe 0x10600280430432 0x8ba027c08b010d 0x3b3a028c4bf03ee) (w 0x142ff802900f6 0x9a41b2804f0b66 0x6d4020862500a2 0x1410c800d0086)))) (q (q (q (w 0x7ec19d81ae8053 0x3c12989070406 0x183c3ba862d11fe 0x18b43a880e0801f) (w 0x9ac0d740418fda 0x17fc1b280bd0fc2 0x10e13485b3057e 0x1fc41a38b9d017d)) (q (w 0x3c19d85510086 0x1fcc020890702de 0x23fc27c8675057e 0x1fac30787750c5a) (w 0x1a82020c7ed0aaa 0xef41bc85690132 0x1f8421e829704c6 0x3c6c3806d19b2))) (q (q (w 0x18b43af860d057e 0x3e3f685550fd6 0x19a40d780190a3d 0x241c0b7833b0aa2) (w 0x18b43a884f90cea 0x147a021c60f0eea 0x10c1248247054a 0xd943f0826b175a)) (w 0x104312800f04d2 0xa43f585550fda 0x3410c862d0ea2 0x3601882bf000a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,220453289410566),(2,46),(3,15101190337),(6,126456052269088),(8,2147696647),(9,63145794350514691843695024163401998449),(10,1008854700881346582),(13,309519165960705304820040720416),(14,51512615468527934865267476648446844975),(15,61147023404446352143336132103339712560),(16,117661637206151),(17,25390246441301327309316143),(18,4198758403601505311053295544295439),(19,76171219020335036124225678),(21,7261726632733512506316498951528486),(22,7261716727097430374910370637152303),(23,1117015867252981830),(24,126456052482202),(25,5132063720527393709817853014523937),(26,76170591704893950937120800),(27,16174809121),(28,170427993604115),(30,53175245398903425531660500433637785632),(31,3874167575286294700042),(35,1139542662825025583),(36,15503909071),(37,12987070831176561827872),(38,544997683828957216),(41,76170960747889306391732262),(43,2072811),(45,1135030814041407521),(48,299616854535100679027463176198),(53,1080992568865325155),(56,100955857984391787460165643),(59,1396151622304178214),(62,16980115489),(63,72544220182525873598185505),(64,15101198489),(65,76170960747881613702864929),(66,123314234066868357900632096),(68,128655746220065),(69,2765620475704093335794491726172342399661293600),(70,253),(71,292760367212527630),(72,4575274472068100735014),(75,9335169492967848992810),(76,15975173127649660035104),(77,1010265462141119302712112185369),(78,18582182821589607719669966042003783903257334919416812102828038),(80,168798665355199339559292754966804099612682),(83,68457777383740176401709983193253609504),(84,4169401057656271273998),(85,616566985831221806749401137199),(86,1396182408629755942),(87,1121522766153703630),(94,411081039932325263510818261913462139633674),(95,170161290386929942909721605097987768582158),(97,623996742093032377856529367240),(98,43433863675926),(101,1035928528602734689),(102,20771641883030751947656342054333767698),(103,68727597793372),(104,18883422540508457941350593579413783716834573400385253160370182),(105,5111783787106199810147487700148256),(106,132505043845191),(131,58488567355921001171205125268318715929),(135,12282405043),(138,91277847448042775972798509),(141,4464621008333423632416),(146,8486515702034012422344),(149,1117024664419754081),(158,1270030489893355530),(160,10537361547),(167,508942496047685664),(169,111225787599529898595065903),(170,50184320121860138040179832348880232454),(171,30408524570062091048859392059753218058),(172,614090803558139193378997846158),(174,2398324453952643661847),(177,896321884332351535),(178,2072801),(182,13577312604388730609711),(183,157232310468622),(194,16778608794),(197,34396654800144120666804916556145098780),(198,137450900242586),(201,71282001464426045905797377294579384326),(207,111234457600773039487164461),(208,222104838832168),(210,623996742093032377857737351310),(215,31131758528153741401669642),(221,309521582225676827615438168070),(222,2072827),(231,131954281152545),(233,1035920284480225327),(237,1342130966025822218),(239,1378131176279400466),(241,16711606438),(244,9298172441276224823319),(245,126455045496879),(248,7464223873909382567510261274902572),(250,14430027926),(252,2878016373708214689802),(260,55497419014480169915064668454085869582),(262,10537361542),(266,12282175635),(268,235),(269,16778608787),(278,1342132619454013450),(281,16980000922),(282,127007484993559),(283,136903090692231),(284,15101198496),(288,1581239),(294,819754099637698706),(303,168229104672791),(305,114363102445710),(306,1843357),(307,14429634631),(319,11806425149669825126432),(325,13652112885100960956434),(330,9298244509318174482601),(335,15772426455),(337,14430126230),(340,100616858034311),(342,94568134631471),(354,4868253728561283468063676866543663),(373,126115634181390342),(386,14429905043),(388,436892599731879950),(391,9298244509316563935374),(393,137451168759978),(396,1126028561649860655),(401,132506923581613),(404,1992482575180009390086),(408,16980295873),(412,100617327558790),(413,13651644583313924087827),(414,13893034119),(416,74962293200719307437891782),(426,1117021365884354659),(432,16980385945),(447,70730646913613844368941103),(452,12027736552154121953286),(454,127007485247511),(456,74961887183172657987985472),(465,1035945575932190859),(470,62871780058454819286024214),(482,8560329705972183662639),(491,1035951072483262497),(500,8523413693780991590447),(509,9187564044321865908271),(511,1693419988130267224),(516,1035928531555909679),(523,7600923284684316868630),(527,623997044324487282064853745711),(530,15200626076826045120544),(536,1053936331586117679),(544,1693419988130267192),(578,704545),(584,1761313),(593,12618689922693643943958),(597,524321),(616,508942495175147534),(623,10551929466763308433433),(635,720662262377963613),(636,428),(637,1612345298024603689),(645,1657386792527921200),(671,1711436585663037500),(680,58830448975883),(695,76171477301774764258885692),(712,33853944816841031007174696),(718,15101190301),(735,53332488683552),(762,1139543212648317134),(773,413),(774,432),(775,420),(779,5030631855191235327246594361122848),(790,424),(791,2147696662),(793,355820107911782432),(794,508950192964624416),(795,9298239982621621100591),(806,563013732679901276),(820,222652312666118),(821,224851335921670),(824,3449143),(825,864735114222420015),(826,3514655),(835,3318043),(836,1499200),(841,8855365002462174257199),(844,216057524879400),(845,157240296472590),(848,58830784872486),(849,7785300018),(850,3186983),(853,3186987),(856,3350827),(860,3547439),(863,3186995),(870,3547447),(877,7785431122),(883,3547457),(888,2957639),(892,37782510950181813489213480),(893,3318087),(896,3219787),(897,1581209),(902,3514703),(909,3318099),(911,4612194978516896579613),(914,3514711),(915,13208350699117684908079),(922,1288077325875019802),(935,3449191),(936,3481959),(954,3449203),(972,35738154827808),(980,9150404799259365212192),(1005,9298086840439994327101),(1079,12322888959833724805134),(1088,13872496542763753201752),(1090,11806425149669892284448),(1091,15033958433),(1101,563012083009781840),(1102,1711436585998581820),(1104,3547423),(1108,12987052816778924843040),(1122,113812808974422),(1137,3514721),(1139,12987052816778052313120),(1141,35737886392352),(1147,9298240005718076661856),(1151,3481903),(1155,2147663886),(1160,15975704552955713871886),(1168,9298240005716868702286),(1180,54407565547911714012545164),(1188,9298212941231439749181),(1192,1053968771675086944),(1208,15975704609030874193934),(1215,32340684347767820887670790),(1216,15975173128199684227086),(1217,13208332681418425950255),(1223,1666400589724663858),(1226,1116976274834137143),(1239,1020135437826175645975857856537),(1242,43433863675930),(1243,1135020363916157006),(1244,132506252443855),(1257,1053968769527603264),(1263,9261351021170822717648),(1267,9150666051479267893455),(1272,11806479192865420607517),(1279,12953297049),(1284,1139548161323180205),(1291,58830449360938),(1305,35738154893344),(1312,16711999657),(1332,9298244509318241714380),(1334,1842040971433844776),(1343,59380809392170),(1351,136354474958935),(1355,203421664575586),(1358,11806425149670160719904),(1388,14020088512500718198876),(1391,96718677764131256539545629),(1404,188022327394323),(1408,16712081639),(1409,16712081609),(1412,1666460520423522354),(1413,15101190297),(1440,1288059731944095769),(1444,15053052124237174284313),(1455,1288077325875019790),(1479,118211393020039),(1488,11806479223652350337056),(1490,1747432393037717551),(1494,1819489987075645487),(1507,13824811023),(1512,113809252540550),(1523,9298280541413661024423),(1549,1049465171377447046),(1557,1540279456911474743),(1566,927847080649941007),(1596,106113140965524),(1598,9335178538109181444277),(1613,111225640025577860217970735),(1622,13872496542763753201720),(1634,16443400338),(1638,9298280541963685331113),(1653,1612347497450889254),(1661,1135043459364593742),(1678,1135024761962668118),(1684,1612416766884765734),(1692,138554908500148),(1693,1135039055613829232),(1701,224852074258438),(1715,1080977167783157775),(1731,1974465),(1747,6125438744705404038538038238920710),(1753,1008919572671488015),(1756,222654258888719),(1757,1035911484024561697),(1768,127005875183751),(1772,6125540257300004097690147737665578),(1773,891425033308082321392344514600),(1784,132506990682288),(1788,15101190304),(1792,891425031574052344718489354278),(1796,213858702778378),(1805,1085495068646301872),(1807,53330676514872),(1857,240188477950899200426019979293),(1895,139104932995150),(1906,508942495779250208),(1926,1837521980254511180),(1927,563003285104230429),(1942,11142342363015744405542),(1956,1504245711217672239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2497047 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3e0ba8367006d 0xd9c03f4029801a 0xde014800d02ea 0xf5c40883611b75) (w 0x20a020c4910662 0xdc006817506ce 0x5d40148367039e 0xe43344043801a)) (q (w 0x80c29981a1070a 0x3cb439381150d42 0x6d400e8033005a 0x6f4198804118fa) (w 0x23fc3a886710086 0xa401b862d0c1e 0x3424884850fce 0x360028031057e))) (q (q (w 0x369a00ec5e3014d 0x9c413f82f705ba 0x21444088885153a 0x34c18780c28053) (w 0x18b43a8802b06ea 0x7e2015c005036a 0xb639386a10a62 0x1ac4c1803f0a35)) (q (w 0xc60da862d0ea2 0xc40da802d1079 0x26d431687510056 0x5bc037806d0c5e) (w 0x20ec09884f90cea 0xae002800d0432 0xce393803f0d41 0x20ec0da802b1046)))) (q (q (q (w 0x18bc4da862d0ea2 0x13e433a816f00de 0x1400681310432 0x10f446282628057) (w 0x20843db87030052 0x2443dc4029800a 0x11c189870303ee 0x3bc0de86251b0e)) (q (w 0x3b3c0454037836a 0xcc0da86251026 0xce0da862d0ea2 0xf2016c1b50059) (w 0xc4016881300ee 0xa40da80370066 0xcec077806d00de 0x18bc4da801102de))) (q (q (w 0x182c36e81310e6a 0x183436688a10d72 0x1430787750e9e 0x1f9c10c800d0056) (w 0x1d640cf81a0801b 0x18bc39a838c8023 0xb92014c60d1142 0x574129402b8492)) (q (w 0x2be41c48c2a805b 0x4437d8db908a6 0xbec17b87250ed2 0x3b940a784f90c16) (w 0xaa008c11b00ea 0x265430687a90d9a 0x9bc00e885c8057 0x182c319863704e2))))) (q (q (q (q (w 0x3312018c3530c2e 0x185463c8d3901b2 0x1efc26888190546 0xbdc4f8403390be) (w 0xf0470482eb174a 0x215c0fa83791e92 0x3d4074802d04e2 0x27fc009403781f6)) (q (w 0x182c3c687690f66 0x1c3401b880d107e 0x20ac019816f0dce 0x3bc27c867516be) (w 0x183435c890701d2 0x2074002808d0432 0x352c5a48f0e8027 0x1f1c6d980351682))) (q (q (w 0x6540c7819b0f5e 0x248400d8c3d06ce 0x1d403d8d671052 0x23400685150026) (w 0x86400284f90cea 0x35c218824c8027 0x6240af816101be 0x2b64258814d0f96)) (q (w 0x204c40a87ad0ade 0xbaa00dc131102e 0x1c3433a871f00e2 0x7a441c403389f2) (w 0x241c07d80f50066 0xce27c867502de 0x215c42e8d3b01a1 0x1b34421801b0066)))) (q (q (q (w 0xc4305878d0f02 0x3d430686b90a2a 0x20ac48380fb01de 0x13e433a816f16be) (w 0x27fc3e3401b800a 0x1ebc067853f029a 0x248467d88271012 0x5bc077801b1052)) (q (w 0x1e3427c8675120e 0x1428a80310c16 0x2340068013178e 0x342009c0050432) (w 0x1b3440b88130bc6 0x183435c860b0f02 0x95200dc0fb01ea 0x74420403192fe))) (q (q (w 0x182c28a802d04de 0x183435c8005120e 0x2b4180897e803b 0x178c066844104aa) (w 0xf14296883d1082 0x210c00e801b052a 0x182c3c086cd0a2a 0x1ae4002841f0b66)) (q (w 0x241c07d80f50c1a 0x144c27c867516be 0x2340068013178e 0x241a009c219000a) (w 0x124009401b846a 0x44406401d801a 0x20ac41f800507f2 0x4c00d8515003a)))))) (q (q (q (q (q (w 0x2a3c00a4011801a 0x91c1d640159056 0x160444d850b083a 0x14b441f860b0ed2) (w 0x5200eca41078a 0x5ac41e801d000e 0x86428980490052 0x4c42180110036)) (q (w 0x46002800d011a 0x5641580ff0029 0x37e440681970055 0x4420f8907002a) (w 0xfa441580ff011a 0x3400982190a26 0x1b406a4015800a 0x3fc20f8907005e))) (q (q (w 0x1c28983e91056 0x140088219002a 0x1f9c0068013011a 0x14ec37c88a8800f) (w 0x53c0b68427003e 0x238c1388153110a 0x1da430686e709f2 0x99a006c5810c16)) (q (w 0x108c062867301d2 0x183448880c48023 0x56138801380f6 0x41c70f8a6d0135) (w 0x7634480068037 0x1ecc0f581970259 0x2204656811f05e6 0x205c20b85e301d2)))) (q (q (q (w 0x1e0440888151032 0x202a014c2410c16 0x202461e880f0152 0xaa4179402b902a) (w 0x1eb420e8080805b 0x30f440584df10de 0x1c3433a88111012 0xaa017c24109f2)) (q (w 0x904404880f0022 0xae00a881c8023 0x20fc00280070022 0xce00a86888023) (w 0x3b940a78769003d 0x202434988230c16 0x1a6c4b840359052 0xcc00340379142))) (q (q (w 0x14540b28035000a 0x4410c80050482 0xba019c0070bfe 0x1c01980af0056) (w 0x13da015c011000a 0x1f6c005864d041a 0x65c6e889b71052 0xc343d78361042a)) (q (w 0x209c4118ee5029e 0x14003801d002a 0x5601580110432 0x1eba014c08d0051) (w 0x326c186892106c2 0x3b9431a8821104e 0x5430587690052 0x86400280070056))))) (q (q (q (q (w 0x2fc36d40118022 0x46008883e802b 0x21414540299602 0xc335829d0e32) (w 0x2f40d581b705ea 0x1dd407480b30aa2 0x3144da83090d72 0x20444e9860d0c1e)) (q (w 0x202461e8813101e 0x2f2001c5ff0482 0x14342a880a1048a 0xae30686b90166) (w 0x213c017c3810411 0x2cc27c870d1062 0x2f40d581e28067 0x12c00d40358aa2))) (q (q (w 0x211c3dc84f911c6 0x143401a401b90b6 0x2cc2ff801b006b 0x9bc13589b5018a) (w 0x1ec30686b90026 0x186469480328037 0x6c05581e30356 0x26d43a780e91076)) (q (w 0x8642d9860f018a 0x6fc018401b80f6 0xc61378ba50d4a 0x38041d486f1070d) (w 0x1d412486a119d6 0x17ac54b40338a1a 0x2f40d581af05ea 0x5bc07480b30aa2)))) (q (q (q (w 0x9ac1378033120e 0x1ae427c86750a1a 0x183c3ba874f0c1a 0x78c3ab8dda8067) (w 0xd3c1a584fb0d32 0x1d3c2ff879911d6 0x15440ab40398c1e 0x13e433a85ff02de)) (q (w 0xf0c3808756807b 0x29fc50b8e010b0e 0xf403782470492 0x1d3c01c826f0066) (w 0x208c414860f0a1a 0x16cc001801b1042 0x58a001c2190bfe 0x2c0c09281f5083a))) (q (q (w 0x1c3401788308037 0x3144da80b309f2 0x6c01a800500f6 0x1ae407480b31076) (w 0x90430680c5136a 0x16cc10c807b0bfe 0x234001881d000a 0x4400380050052)) (q (w 0x19a435281548007 0x6e1378bad174a 0x176a014c08d1085 0x77c7a482550ac2) (w 0xc435f8019002e 0x76c12a4033974a 0x1aac0008017006b 0x9ac0598ba50036))))))) (q (q (q (q (q (q (w 0xf625d813c8073 0xca01fc0031081 0x183c3ba84f90e1a 0xce03d860d0d72) (w 0xa45d085e30072 0x1b9c35c80b3007e 0x183406289b50026 0x1403d851505ae)) (q (w 0x263a009c01d000e 0x1d40dd80bb0172 0x183c3ba862f120e 0x9542af80ce8053) (w 0x400b85db007a 0x5ac059803103be 0x2eb4343860f0eea 0x1a8a000cba50d7e))) (q (q (w 0x5ba00bc0b5016e 0x5c5d680011b72 0x1d40dd40018052 0x401fc08f007b) (w 0x22845d08029002e 0x208c30686e70d72 0x145416b80050432 0x209c4db82411012)) (q (w 0x23400988290006 0x1f6c44e4041800e 0x37c411c857f0322 0xfa021c44b1052) (w 0x1e3400b804304d2 0x10440f860b0052 0x202441389b71052 0x904002808d0026)))) (q (q (q (w 0x4e0018011000e 0x8a01fc05710c1 0xb2011c5e70bca 0xc8c06580c501d2) (w 0x21342888005007e 0x64a016c5110bea 0x26d427c80fd01ee 0xa7c41b8381018a)) (q (w 0x1ec2fa8855005a 0xb62ae80050a22 0x1c01685f51051 0x4c28880030022) (w 0x2604135802a805b 0x26d4062885910a6 0x2c22015c60d00f6 0x8cc14e89810046))) (q (q (w 0x13e4471830911ce 0x183403d860f0eea 0xac41c89b50262 0x8e00285b302ca) (w 0x1a8402983830139 0x9bc2a880a1048a 0x216c4c0850d04d6 0x2cc015802310aa)) (q (w 0xb5c03d80c5136a 0x1dd430686e70b66 0x176a011c0050c1e 0x1a8414e801900c2) (w 0x2840fb8245031a 0x2cc2a8826b04de 0x241c0b789810262 0x1dd427c86750c1a))))) (q (q (q (q (w 0x24200cc50d0c1e 0x33aa015c2470492 0x176c04b86030132 0x282418c829d021e) (w 0x143400c802b11d6 0x209c4148823037a 0x1d3c3ba80231042 0x1c016860d0c1e)) (q (w 0x4c00280110b66 0xe200cc01d0006 0x1b9c42989811742 0x2cc01740238d72) (w 0x118c2c880ce8057 0x77c4c7845506da 0x2eb45d2871b0d7e 0x2e844c0826b04de))) (q (q (w 0xb5c015802d8dce 0x183c3ba84f90e1a 0x26d4059860d00f6 0x1aac01a402b818a) (w 0x26041358ba5035e 0xac420402f8d72 0x1ec06289b50046 0x1430685b305ae)) (q (w 0x145c1ff40238aba 0x77c4c785db08fe 0x11435f802d04aa 0x5bc4c0802f174a) (w 0x1e0435c84f90cea 0x2e8430787750c16 0xa400b860d0dce 0xa400b803d0057)))) (q (q (q (w 0x8c410882719f6 0x142d982d70aba 0x97c51940238c4a 0x17ac1a586c30bb6) (w 0x2f40db81af0cd2 0xd544c0855104d6 0x183c3ba885910a6 0x2cc30686b900f6)) (q (w 0x2602016c0c5136a 0x183403d884f0066 0xbe06289b50166 0x178c015850d0029) (w 0x178c5d0802f002b 0x1834373807b005a 0xa400b803c8057 0x20844138cfb002a))) (q (q (w 0x6431280230056 0x140018013003a 0x442d9800705ae 0x46268883e8007) (w 0x1ac47864013800a 0x18a411688f70b7e 0x7c46ec82650b16 0x7c1a789491062)) (q (w 0x3b940a78271058e 0x1da430686b90bfe 0x210c41f80050c16 0x14009806f0092) (w 0x864580851505ae 0x7404680070006 0x78c5f381d28027 0x78a00cc237000a)))))) (q (q (q (q (q (w 0xdc1348ccd03a6 0x78a00fc60d000a 0x1b421e802707f6 0x2340098019003e) (w 0x1c0018237000a 0xd3474140138432 0xc2c02684251152 0x182c42088390316)) (q (w 0x6616384f911c6 0x1412080111019 0xa400b81ba8023 0x1d441a88371a3a) (w 0x20e40068018803f 0x9c40a78ee5107a 0x23400f806d107e 0x90428a8011101a))) (q (q (w 0x36002851313ce 0x2b7c25180f10f7d 0x16746fc87cb032e 0x340ac83790dce) (w 0x7c27c872500da 0x1834008880d011a 0x1428989e70482 0x21740dd885e8033)) (q (w 0x5641bc8af90032 0x2034046801f001a 0x1c94008806d00ea 0x86428989e709f2) (w 0x1c0018241000a 0x9c4012400d8026 0x211c425895109a2 0x1eda008c8451092)))) (q (q (q (w 0x66429830d1616 0x218442d850d0049 0x10240d182ac8047 0x1419c800b05de) (w 0x2c2c1628938804b 0x24002819100be 0x2b7c3e580250282 0x9c403680190046)) (q (w 0x59437384d11dca 0x1834120812b0022 0x7441f80050432 0x1c0018013001a) (w 0x260038003067a 0x6ec0b7801b011d 0x19d401480f701fa 0x1b9c5d086b909f2))) (q (q (w 0x4047400d8c1a 0x34418882d003e 0x2e8435c84f90cea 0x210c2f1860d0dce) (w 0x26bc58587be8003 0x1ec2008c439106e 0x23c585803101da 0xa4418801f002e)) (q (w 0x445d085e3001a 0x12434488410002 0x183430586e70d72 0x23428a82d7000a) (w 0x2400980070432 0xe4440740018006 0xca42ed400d8482 0x178c0148075002e))))) (q (q (q (w 0x211442680151742 0x3442080cb12a2 0x1b9c16b800b0076 0xc1430787750c1a) (w 0x2c5e881a48017 0x141828b8f011a 0x4c00080090b66 0x2e10c80070006)) (q (w 0x8442080cb1071 0x6141d18142801b 0x277c265837f0436 0xdc44dc823d14d2) (w 0x306c1d08e1b0b96 0x8400684390682 0x2400082190016 0x4c0018007000a))) (q (q (w 0xe02d884c8003 0x221a003c4ab0001 0xc0a9841d0472 0x5d40e7808900fa) (w 0xd4c002860b0ed2 0x86400380010302 0xc00780008007 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h72 h79 h92 h94 h95 h97 h108 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2497047 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4060,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1038,(R Z1982 u55 55),Z3085⟩,⟨(R u72 Z330 72),Z1213,Z2179,Z3432⟩,⟨Z532,Z1403,(R (R Z2482 u108 108) u128 128),Z3663⟩,⟨(R u15 Z787 15),Z1763,Z2755,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1071 u81 81),Z2016,(R u127 Z3165 127)⟩,⟨(R u72 Z400 72),(R u57 Z1239 57),Z2231,Z3495⟩,⟨Z586,(R (R Z1471 u31 31) u61 61),Z2624,Z3718⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),Z2793,Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4131 u45 45) u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1126 u94 94),(R u72 Z2052 72),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),(R Z2354 u45 45),Z3559⟩,⟨Z652,Z1506,(R Z2673 u50 50),Z3763⟩,⟨Z948,Z1868,(R Z2884 u55 55),Z3944⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4167,(R u72 Z276 72),(R u72 Z276 72)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3318⟩,⟨Z498,(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3616⟩,⟨(R Z721 u94 94),(R Z1630 u31 31),Z2719,Z3810⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z2965,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4067,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u17 17),Z1986,(R Z3092 u59 59)⟩,⟨Z342,Z1217,(R Z2196 u59 59),Z3452⟩,⟨Z546,Z1411,(R (R Z2487 u108 108) u128 128),Z3680⟩,⟨(R u72 Z814 72),(R Z1769 u33 33),Z2762,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),(R Z2033 u8 8),Z3197⟩,⟨(R u72 Z404 72),(R u57 Z1248 57),Z2240,Z3505⟩,⟨(R (R Z614 u92 92) u108 108),Z1492,(R (R Z2645 u119 119) u123 123),Z3725⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),(R Z2800 u114 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4137,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1135,(R u72 Z2056 72),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),Z2370,Z3575⟩,⟨(R (R Z670 u79 79) u109 109),Z1512,Z2681,Z3774⟩,⟨Z960,Z1882,Z2904,Z3950⟩⟩,⟨⟨(R u72 Z289 72),Z1182,(R u34 Z2131 34),Z3325⟩,⟨Z512,Z1381,(R u127 Z2425 127),Z3620⟩,⟨(R u15 Z726 15),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),(R u57 Z2971 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4073,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1053,(R Z2005 u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R u72 Z386 72),(R u72 Z1224 72),(R (R Z2220 u108 108) u123 123),Z3463⟩,⟨Z558,Z1420,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3691⟩,⟨(R u72 Z818 72),Z1779,(R Z2776 u50 50),Z3875⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4119,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u18 Z1089 18),(R u72 Z2041 72),(R Z3201 u61 61)⟩,⟨(R u1 Z411 1),Z1262,Z2329,Z3525⟩,⟨Z618,(R (R Z1496 u94 94) u95 95),Z2653,Z3747⟩,⟨Z926,(R u98 Z1826 98),(R Z2805 u114 114),Z3929⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4154,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u57 Z2074 57),(R u63 Z3268 63)⟩,⟨Z455,(R u82 Z1323 82),(R Z2376 u109 109),Z3585⟩,⟨Z695,Z1516,Z2691,Z3789⟩,⟨(R Z964 u81 81),(R (R Z1904 u97 97) u109 109),(R (R Z2910 u119 119) u128 128),Z3956⟩⟩,⟨⟨(R u15 Z315 15),Z1191,(R u98 Z2151 98),Z3333⟩,⟨(R u15 Z519 15),(R (R Z1391 u92 92) u123 123),Z2448,Z3637⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1735 98),Z2745,Z3833⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3004,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4078,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,(R Z2009 u119 119),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u72 Z396 72),(R u72 Z1228 72),Z2226,Z3488⟩,⟨(R Z563 u79 79),Z1455,(R (R Z2615 u55 55) u59 59),Z3703⟩,⟨Z822,Z1791,Z2782,Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4124 u45 45) u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),Z2045,(R Z3224 u128 128)⟩,⟨(R u1 Z423 1),(R (R Z1285 u81 81) u121 121),Z2344,Z3543⟩,⟨(R u15 Z630 15),Z1501,Z2664,Z3759⟩,⟨Z937,(R u98 Z1838 98),Z2878,Z3935⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,(R (R (R Z2111 u97 97) u109 109) u121 121),(R u63 Z3272 63)⟩,⟨Z488,Z1343,(R u63 Z2388 63),Z3596⟩,⟨Z715,Z1620,(R Z2697 u114 114),Z3799⟩,⟨Z970,(R u34 Z1911 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨Z319,(R Z1208 u8 8),(R u98 Z2163 98),Z3341⟩,⟨Z528,Z1398,Z2463,Z3644⟩,⟨(R u15 Z780 15),Z1746,(R Z2749 u119 119),Z3847⟩,⟨Z1025,Z1958,(R (R Z3013 u114 114) u121 121),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1039,(R Z1983 u55 55),Z3086⟩,⟨(R u72 Z332 72),(R u72 Z1214 72),(R Z2191 u59 59),Z3437⟩,⟨Z536,Z1404,(R (R Z2484 u108 108) u128 128),Z3665⟩,⟨Z790,Z1765,Z2756,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u81 81),Z2019,(R (R Z3175 u109 109) u121 121)⟩,⟨(R u72 Z401 72),(R u57 Z1242 57),Z2233,Z3496⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),Z2630,Z3719⟩,⟨(R u82 Z906 82),Z1799,Z2794,Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4132 u45 45) u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,(R u72 Z2053 72),(R u63 Z3235 63)⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),Z2367,Z3560⟩,⟨(R (R Z666 u79 79) u109 109),Z1507,Z2678,Z3764⟩,⟨Z950,(R (R Z1874 u33 33) u45 45),Z2897,Z3945⟩⟩,⟨⟨Z281,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3319⟩,⟨Z501,(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3617⟩,⟨(R Z722 u94 94),(R Z1631 u31 31),(R (R Z2721 u55 55) u61 61),Z3813⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),(R u57 Z2966 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4068,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1048 u17 17),Z1988,(R Z3093 u59 59)⟩,⟨Z345,(R u72 Z1218 72),Z2211,Z3456⟩,⟨Z547,Z1412,Z2488,Z3684⟩,⟨Z815,(R Z1770 u33 33),Z2767,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4114 u45 45) u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),(R Z2034 u8 8),(R Z3198 u61 61)⟩,⟨(R u72 Z405 72),(R u57 Z1251 57),Z2241,Z3517⟩,⟨(R (R Z615 u92 92) u108 108),Z1493,(R (R Z2646 u119 119) u123 123),Z3726⟩,⟨Z917,(R u34 Z1810 34),(R Z2801 u114 114),Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4139,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,(R u72 Z2057 72),(R u63 Z3265 63)⟩,⟨(R u65 Z449 65),(R u18 Z1305 18),Z2371,Z3578⟩,⟨Z671,Z1513,Z2682,Z3784⟩,⟨Z961,Z1894,(R (R Z2906 u119 119) u128 128),(R (R Z3951 u45 45) u109 109)⟩⟩,⟨⟨(R Z298 u66 66),Z1184,(R u34 Z2134 34),Z3327⟩,⟨(R u15 Z513 15),(R (R Z1388 u92 92) u95 95),(R (R Z2430 u79 79) u109 109),Z3632⟩,⟨(R u15 Z735 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2733,Z3829⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),(R u57 Z2972 57),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4074,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1057,Z2006,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u72 Z387 72),(R u72 Z1225 72),(R (R Z2221 u108 108) u123 123),Z3464⟩,⟨(R Z559 u79 79),Z1447,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3692⟩,⟨Z819,Z1780,(R Z2778 u50 50),Z3876⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4120,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u18 Z1094 18),Z2042,Z3208⟩,⟨(R u1 Z417 1),Z1264,Z2341,Z3536⟩,⟨(R u15 Z619 15),(R (R Z1497 u94 94) u95 95),Z2654,Z3749⟩,⟨Z934,(R u98 Z1828 98),Z2859,(R (R Z3930 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4156,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u57 Z2080 57),(R u63 Z3269 63)⟩,⟨Z459,(R u82 Z1334 82),(R Z2377 u109 109),Z3589⟩,⟨Z701,Z1606,Z2692,Z3792⟩,⟨(R Z966 u81 81),Z1905,(R Z2911 u128 128),Z3957⟩⟩,⟨⟨Z316,Z1197,(R u98 Z2152 98),Z3335⟩,⟨Z522,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2458,Z3639⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1736 98),Z2746,Z3835⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),Z3007,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1065,(R Z2010 u119 119),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,⟨(R u72 Z397 72),Z1230,Z2228,Z3489⟩,⟨(R Z564 u79 79),Z1464,(R (R Z2616 u55 55) u59 59),Z3704⟩,⟨(R u72 Z823 72),Z1792,Z2783,Z3881⟩⟩,⟨⟨⟨Z194,(R (R Z4127 u45 45) u109 109),Z194,Z194⟩,(R u82 Z1114 82),(R u72 Z2046 72),(R (R Z3225 u94 94) u128 128)⟩,⟨(R u1 Z424 1),(R (R Z1286 u81 81) u121 121),Z2345,Z3546⟩,⟨(R u15 Z632 15),Z1502,Z2665,Z3760⟩,⟨(R Z938 u17 17),(R u98 Z1841 98),(R Z2880 u55 55),Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1161,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3273 63)⟩,⟨Z489,Z1344,(R u63 Z2390 63),Z3613⟩,⟨(R Z718 u94 94),Z1623,(R Z2699 u114 114),Z3800⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4030⟩⟩,⟨⟨(R u15 Z320 15),Z1210,Z2170,Z3385⟩,⟨(R u15 Z529 15),Z1399,Z2465,Z3649⟩,⟨(R u15 Z781 15),Z1751,(R Z2750 u119 119),Z3848⟩,⟨Z1027,Z1962,(R (R Z3015 u114 114) u121 121),(R (R Z4055 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4063,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R Z1984 u55 55),Z3087⟩,⟨(R u72 Z333 72),Z1215,(R Z2193 u59 59),Z3445⟩,⟨Z541,Z1406,(R Z2485 u128 128),Z3668⟩,⟨Z793,Z1766,Z2757,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1074 u81 81),Z2025,Z3177⟩,⟨(R u72 Z402 72),(R u57 Z1245 57),Z2235,Z3498⟩,⟨Z590,Z1490,(R (R Z2641 u119 119) u123 123),Z3722⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2795,Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1130,Z2054,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),Z2368,Z3561⟩,⟨(R (R Z667 u79 79) u109 109),Z1509,Z2679,Z3765⟩,⟨Z951,(R (R Z1877 u33 33) u45 45),Z2898,Z3946⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3321⟩,⟨(R Z509 u66 66),(R (R Z1366 u31 31) u59 59),(R u127 Z2414 127),Z3618⟩,⟨(R Z723 u94 94),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u57 Z2968 57),Z4039⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4069 u45 45) u109 109),Z88,Z88⟩,Z1051,Z1993,(R Z3094 u59 59)⟩,⟨(R Z352 u79 79),(R u72 Z1222 72),(R (R Z2217 u108 108) u123 123),Z3460⟩,⟨Z548,Z1413,(R u57 Z2499 57),Z3686⟩,⟨Z816,Z1777,Z2768,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),Z2039,(R Z3199 u61 61)⟩,⟨Z406,(R u57 Z1254 57),Z2242,Z3521⟩,⟨(R (R Z616 u92 92) u108 108),(R (R Z1494 u94 94) u95 95),Z2647,Z3743⟩,⟨Z922,(R u34 Z1811 34),(R Z2802 u114 114),Z3925⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4140,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1150 u31 31),Z2064,(R u63 Z3266 63)⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),Z2374,Z3579⟩,⟨Z681,Z1514,Z2683,Z3786⟩,⟨Z962,(R (R Z1900 u97 97) u109 109),(R (R Z2907 u119 119) u128 128),Z3952⟩⟩,⟨⟨Z300,Z1186,(R u34 Z2137 34),Z3328⟩,⟨(R u15 Z517 15),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2435,Z3633⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1723 34),Z2735,Z3830⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R Z2991 u50 50),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1058,(R Z2007 u119 119),(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u72 Z392 72),Z1226,(R Z2222 u123 123),Z3465⟩,⟨(R Z560 u79 79),Z1452,Z2594,Z3696⟩,⟨(R u72 Z820 72),Z1789,(R Z2779 u50 50),Z3877⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4122,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u82 Z1103 82),Z2043,Z3211⟩,⟨(R u1 Z420 1),Z1267,Z2342,Z3540⟩,⟨(R u15 Z620 15),(R Z1498 u94 94),Z2655,Z3756⟩,⟨Z935,(R u98 Z1829 98),Z2872,Z3931⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4157,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2086 u33 33) u45 45),(R u63 Z3270 63)⟩,⟨(R Z484 u2 2),(R (R Z1337 u92 92) u94 94),(R Z2380 u109 109),Z3591⟩,⟨Z704,Z1617,Z2693,Z3793⟩,⟨(R Z967 u81 81),(R u34 Z1906 34),(R u57 Z2921 57),Z3959⟩⟩,⟨⟨(R u15 Z317 15),Z1200,(R u98 Z2160 98),Z3337⟩,⟨(R u15 Z524 15),(R (R Z1393 u95 95) u123 123),Z2459,Z3641⟩,⟨Z777,(R u98 Z1739 98),(R Z2747 u119 119),Z3837⟩,⟨(R Z1021 u92 92),(R u98 Z1950 98),Z3010,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4104 u45 45) u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1069,Z2011,(R u127 Z3152 127)⟩,⟨(R u72 Z398 72),Z1235,Z2229,Z3491⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3706⟩,⟨(R Z826 u79 79),(R Z1794 u97 97),Z2787,Z3882⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4128 u45 45) u109 109),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1115 82),(R u72 Z2047 72),(R (R Z3226 u94 94) u128 128)⟩,⟨(R u1 Z426 1),(R (R Z1287 u81 81) u121 121),Z2349,Z3547⟩,⟨(R Z643 u45 45),Z1503,(R Z2670 u50 50),Z3761⟩,⟨(R Z940 u17 17),Z1852,(R Z2881 u55 55),Z3938⟩⟩,⟨⟨⟨Z244,Z4163,Z244,Z244⟩,Z1167,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3274 63)⟩,⟨Z491,Z1349,(R u63 (R u15 Z2392 15) 63),Z3614⟩,⟨Z719,(R Z1628 u31 31),Z2700,Z3803⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4032⟩⟩,⟨⟨(R Z323 u8 8),(R u72 Z1211 72),Z2172,Z3412⟩,⟨(R u15 Z530 15),Z1400,Z2470,Z3651⟩,⟨(R u15 Z783 15),Z1752,(R Z2752 u119 119),Z3849⟩,⟨Z1032,Z1971,(R (R Z3016 u114 114) u121 121),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u17 17),Z1985,Z3091⟩,⟨(R u72 Z336 72),(R u72 Z1216 72),(R Z2195 u59 59),Z3447⟩,⟨Z542,Z1407,(R (R Z2486 u108 108) u128 128),Z3670⟩,⟨Z796,(R Z1768 u33 33),Z2761,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2028,Z3196⟩,⟨(R u72 Z403 72),Z1247,Z2236,Z3500⟩,⟨(R Z613 u108 108),Z1491,(R (R Z2642 u119 119) u123 123),Z3724⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2799,Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,(R u72 Z2055 72),(R u127 Z3255 127)⟩,⟨(R u65 Z446 65),(R u18 Z1299 18),Z2369,Z3572⟩,⟨(R (R Z668 u79 79) u109 109),Z1510,Z2680,Z3773⟩,⟨Z952,Z1881,Z2901,Z3949⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3323⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u59 59),(R u127 Z2416 127),Z3619⟩,⟨(R u15 Z725 15),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u57 Z2969 57),(R (R Z4040 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4070,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1052,Z1999,(R Z3096 u59 59)⟩,⟨(R u72 Z384 72),Z1223,(R (R Z2219 u108 108) u123 123),Z3462⟩,⟨Z554,Z1418,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3690⟩,⟨(R u72 Z817 72),Z1778,Z2773,Z3874⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,(R u18 Z1087 18),Z2040,(R Z3200 u61 61)⟩,⟨(R u1 Z408 1),(R Z1256 u17 17),Z2247,Z3524⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1495 u94 94) u95 95),Z2652,Z3745⟩,⟨Z924,(R u34 Z1813 34),(R Z2804 u114 114),Z3928⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4153,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u57 Z2067 57),(R u63 Z3267 63)⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2375,Z3582⟩,⟨Z694,Z1515,Z2690,Z3787⟩,⟨Z963,(R (R Z1903 u97 97) u109 109),(R (R Z2909 u119 119) u128 128),Z3955⟩⟩,⟨⟨(R u15 Z314 15),Z1187,(R u98 Z2148 98),Z3331⟩,⟨(R u15 Z518 15),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2446,Z3635⟩,⟨(R (R u15 Z748 15) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2736,Z3831⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),Z3003,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,(R Z2008 u119 119),(R (R (R Z3121 u92 92) u108 108) u123 123)⟩,⟨(R u72 Z395 72),(R u72 Z1227 72),Z2224,Z3467⟩,⟨(R Z561 u79 79),Z1453,Z2598,Z3697⟩,⟨(R u72 Z821 72),Z1790,Z2781,Z3879⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4123,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u82 Z1108 82),(R u72 Z2044 72),Z3220⟩,⟨(R u1 Z421 1),Z1273,Z2343,Z3542⟩,⟨(R u15 Z621 15),(R Z1499 u95 95),Z2656,Z3758⟩,⟨Z936,(R u98 Z1837 98),Z2875,Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4158,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2094,(R u63 Z3271 63)⟩,⟨Z486,Z1341,Z2382,Z3595⟩,⟨Z706,Z1618,(R Z2696 u114 114),Z3794⟩,⟨(R Z969 u81 81),(R u34 Z1910 34),(R u57 Z2922 57),Z3960⟩⟩,⟨⟨(R u15 Z318 15),(R Z1205 u8 8),(R u98 Z2161 98),Z3339⟩,⟨(R u15 Z525 15),Z1395,Z2460,Z3642⟩,⟨(R u15 Z778 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2748 u119 119),Z3842⟩,⟨Z1023,Z1955,(R (R Z3012 u114 114) u121 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4105,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1070 u81 81),Z2013,(R u127 Z3154 127)⟩,⟨(R u72 Z399 72),Z1236,Z2230,Z3493⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3716⟩,⟨(R u18 Z890 18),(R Z1795 u97 97),Z2788,Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4129 u45 45) u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),Z2051,(R (R Z3227 u94 94) u128 128)⟩,⟨(R u65 Z434 65),Z1288,(R Z2351 u45 45),Z3553⟩,⟨Z650,Z1504,(R Z2671 u50 50),Z3762⟩,⟨(R Z941 u17 17),Z1855,(R Z2883 u55 55),Z3939⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4164,(R u72 Z275 72),(R u72 Z275 72)⟩,(R Z1176 u95 95),Z2117,Z3317⟩,⟨Z497,Z1355,(R u63 Z2399 63),Z3615⟩,⟨(R Z720 u94 94),(R Z1629 u31 31),Z2707,Z3806⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4034⟩⟩,⟨⟨(R u72 Z329 72),Z1212,Z2174,Z3424⟩,⟨(R u15 Z531 15),Z1401,Z2476,Z3661⟩,⟨(R u15 Z784 15),Z1754,Z2753,Z3854⟩,⟨Z1037,(R Z1979 u55 55),Z3071,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
