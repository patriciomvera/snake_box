import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2540917 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751783057) (lf 2007269) (lf 133052584837166)) (node (lf 7674638256168252850312) (lf 35737953443865) (lf 16040911023) (lf 16644874360)) (node (lf 1745010702) (lf 1630279) (lf 3195173) (lf 1745010702)) (node (lf 58827026571307) (lf 133605361344659) (lf 1335320) (lf 58827026571307))) (node (node (lf 10134610055) (lf 102816485367955) (lf 1071984270166999206) (lf 119859250413626)) (node (lf 1237015) (lf 1531963) (lf 134156727763122) (lf 1237015)) (node (lf 1859747) (lf 14027399367) (lf 3178821) (lf 1859747)) (node (lf 6862972516324592599178) (lf 118211594469526) (lf 10940022812) (lf 6862972516324592599178))) (node (node (lf 10403045515) (lf 1515701) (lf 1925227) (lf 136352327729216)) (node (lf 117657878806662) (lf 16980074677) (lf 9150688575524852891828) (lf 117657878806662)) (node (lf 56628540137479) (lf 129207314768011) (lf 3342685) (lf 56628540137479)) (node (lf 26391433527334) (lf 122060489244874) (lf 11678277678) (lf 26391433527334))) (node (node (lf 1140973575) (lf 828762948696850582) (lf 1071985919098699946) (lf 136353804124246)) (node (lf 102814874558611) (lf 532536) (lf 8389558380) (lf 102814874558611)) (node (lf 1384489) (lf 14027423888) (lf 3219847) (lf 1384489)) (node (lf 35737416622125) (lf 1859683) (lf 16241279011) (lf 35737416622125)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 57181517660198) (lf 105565330604086)) (node (lf 5570224147) (lf 94300641405253634983526424) (lf 7248609328) (lf 133056342933606)) (node (lf 1745010702) (lf 5839052807) (lf 3211559) (lf 1745010702)) (node (lf 58827831861259) (lf 1089990970819895442) (lf 12885426200) (lf 58827831861259))) (node (node (lf 13355901063) (lf 133602945163411) (lf 1908841) (lf 128655343566906)) (node (lf 5838675991) (lf 3959767066) (lf 66528306159669) (lf 5838675991)) (node (lf 1384611) (lf 14027399305) (lf 3342661) (lf 1384611)) (node (lf 3288703019) (lf 991319) (lf 105563585773596) (lf 3288703019))) (node (node (lf 13624369291) (lf 1499191) (lf 59380809351210) (lf 1876035)) (node (lf 3825410071) (lf 12953493661) (lf 8121131113) (lf 3825410071)) (node (lf 100617059377319) (lf 630859) (lf 3342691) (lf 100617059377319)) (node (lf 131403519221931) (lf 120410617757850) (lf 12483584058) (lf 131403519221931))) (node (node (lf 3154239499) (lf 100617260679318) (lf 7315742765) (lf 126458467762266)) (node (lf 120409073885339) (lf 106115221553312) (lf 3162371) (lf 120409073885339)) (node (lf 3825606697) (lf 50033618214931) (lf 102264245534736) (lf 3825606697)) (node (lf 35737416622097) (lf 133606435250403) (lf 16912449571) (lf 35737416622097)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 128108608643239) (lf 15369420854)) (node (lf 10403111059) (lf 136902151184567) (lf 63779392733266) (lf 136355146301546)) (node (lf 12886220944) (lf 118210990497927) (lf 3244331) (lf 12886220944)) (node (lf 102816082665643) (lf 5839052823) (lf 827416) (lf 102816082665643))) (node (node (lf 109962438189190) (lf 8929061900174174208146) (lf 8121032777) (lf 12885450816)) (node (lf 47832446984211) (lf 12550758555) (lf 13724936103172250566708) (lf 47832446984211)) (node (lf 1482921) (lf 7181279307) (lf 3195211) (lf 1482921)) (node (lf 1417387) (lf 598041) (lf 10469810204) (lf 1417387))) (node (node (lf 95117487743115) (lf 30790016974886) (lf 131407411962059) (lf 16643981379)) (node (lf 3959660571) (lf 16980123805) (lf 136905641238713) (lf 3959660571)) (node (lf 127005875314855) (lf 13758980237) (lf 3178861) (lf 127005875314855)) (node (lf 131403384971407) (lf 745501) (lf 14362632278) (lf 131403384971407))) (node (node (lf 385039) (lf 35737953558569) (lf 110016824868412175078228012) (lf 138553095848026)) (node (lf 981870491076804746) (lf 811075) (lf 3260675) (lf 981870491076804746)) (node (lf 15637749927) (lf 12470512451469747699730) (lf 9664503824) (lf 15637749927)) (node (lf 4362477613) (lf 1876069) (lf 105564793733166) (lf 4362477613)))) (node (node (node (lf 2617434119) (lf 92487031319405306755432466) (lf 131407143526567) (lf 136351656640566)) (node (lf 14161436819) (lf 864792845495992488) (lf 134706483716275) (lf 138555109113976)) (node (lf 811043) (lf 126457260597382) (lf 3162419) (lf 811043)) (node (lf 102816082649227) (lf 118211661586583) (lf 16241279000) (lf 102816082649227))) (node (node (lf 5033287691) (lf 7852204085) (lf 136904835915945) (lf 15369502784)) (node (lf 84023517546404981246148614) (lf 12953542829) (lf 139104664576213) (lf 84023517546404981246148614)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 3277139) (lf 1876149)) (node (lf 1417357) (lf 1794139) (lf 133051376877596) (lf 1417357))) (node (node (lf 112711552966797) (lf 101717107957927) (lf 1071986469458690250) (lf 15369683030)) (node (lf 3959644171) (lf 1135012671697354924) (lf 136905574121656) (lf 3959644171)) (node (lf 127005338427527) (lf 606278) (lf 3309941) (lf 127005338427527)) (node (lf 1071953480082866318) (lf 1024029) (lf 15435874339) (lf 1071953480082866318))) (node (node (lf 26389420032008) (lf 66524279136281) (lf 1067481769849749676) (lf 15705350250)) (node (lf 1286173) (lf 1745101) (lf 3162391) (lf 1286173)) (node (lf 15637749897) (lf 118211795902611) (lf 136349106503696) (lf 15637749897)) (node (lf 106114751783085) (lf 958565) (lf 11677769774) (lf 106114751783085))))) (node (node (node (node (lf 1138823) (lf 106114751733905) (lf 1892455) (lf 136351119769646)) (node (lf 1204243) (lf 66524816023593) (lf 131407344877742) (lf 16912449637)) (node (lf 213014) (lf 5839069255) (lf 3227941) (lf 213014)) (node (lf 58827831877675) (lf 1089990970954121427) (lf 11677319192) (lf 58827831877675))) (node (node (lf 11208351879) (lf 133603213615283) (lf 1044962122311188646) (lf 12483076154)) (node (lf 1677910035) (lf 32439015923739) (lf 133605831098546) (lf 1677910035)) (node (lf 434211) (lf 15638012103) (lf 3195205) (lf 434211)) (node (lf 8633859947400709554314) (lf 122060220711062) (lf 95667980976156) (lf 8633859947400709554314))) (node (node (lf 11476787339) (lf 12416622741) (lf 59930565173323) (lf 138551351017536)) (node (lf 117659959222418) (lf 12550774941) (lf 9298262528114529304756) (lf 117659959222418)) (node (lf 88858040197222780681601030) (lf 119860459298954) (lf 3318163) (lf 88858040197222780681601030)) (node (lf 26391433527310) (lf 999919527894007962) (lf 12214255651) (lf 26391433527310))) (node (node (lf 1140973575) (lf 101167352135846) (lf 1941613) (lf 138552827412566)) (node (lf 120407060603027) (lf 532528) (lf 16980541676) (lf 120407060603027)) (node (lf 3288670247) (lf 14027391120) (lf 9663873040) (lf 3288670247)) (node (lf 3288719405) (lf 63229100089443) (lf 16241680498) (lf 3288719405)))) (node (node (node (lf 1335435) (lf 63225610018867) (lf 57181517430822) (lf 117659958689846)) (node (lf 3422773267) (lf 106115288719541) (lf 884784) (lf 136354877866086)) (node (lf 106113677893777) (lf 6912794631) (lf 3309863) (lf 106113677893777)) (node (lf 90067113590792198824411146) (lf 16443416787) (lf 548888) (lf 90067113590792198824411146))) (node (node (lf 13356032135) (lf 133603213598867) (lf 8121032807) (lf 133053390143546)) (node (lf 47832447000599) (lf 32438948806682) (lf 68727329415221) (lf 47832447000599)) (node (lf 1417379) (lf 15638012041) (lf 3162439) (lf 1417379)) (node (lf 7315234859) (lf 712729) (lf 10469531676) (lf 7315234859))) (node (node (lf 13624500363) (lf 31339772796951) (lf 59380809154602) (lf 15435874371)) (node (lf 1269787) (lf 16980123829) (lf 8121131065) (lf 1269787)) (node (lf 96218610196615) (lf 893005) (lf 3211625) (lf 96218610196615)) (node (lf 97318524477583) (lf 999919527894007962) (lf 12885426211) (lf 97318524477583))) (node (node (lf 122891) (lf 1515577) (lf 68726792478765) (lf 128657491050586)) (node (lf 120409073868947) (lf 581699) (lf 3187075) (lf 120409073868947)) (node (lf 7046832169) (lf 63227757748243) (lf 105562780467216) (lf 7046832169)) (node (lf 4362477615) (lf 1053968771944571042) (lf 16912769148) (lf 4362477615)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 131407277777095) (lf 126456051843126)) (node (lf 12013723795) (lf 136901614297257) (lf 63779392733234) (lf 138554169589866)) (node (lf 319523) (lf 127008023044231) (lf 3309867) (lf 319523)) (node (lf 96218878664843) (lf 47834259308566) (lf 1875992) (lf 96218878664843))) (node (node (lf 1138699) (lf 1482805) (lf 8121032745) (lf 117660629778496)) (node (lf 3691175943) (lf 102816351084699) (lf 139104933028083) (lf 3691175943)) (node (lf 1876137) (lf 7181393995) (lf 3244363) (lf 1876137)) (node (lf 15906218155) (lf 991257) (lf 15369207836) (lf 15906218155))) (node (node (lf 95118293049483) (lf 30790016974870) (lf 131407411962027) (lf 16912449603)) (node (lf 6107144219) (lf 16980025501) (lf 16712106216) (lf 6107144219)) (node (lf 127004935774343) (lf 14027432077) (lf 3244397) (lf 127004935774343)) (node (lf 792729753094504590) (lf 8389353501) (lf 14630469667) (lf 792729753094504590))) (node (node (lf 96216999387275) (lf 35737953558553) (lf 139104127639757) (lf 15435874405)) (node (lf 981886983818403986) (lf 1459221259950293058) (lf 3293443) (lf 981886983818403986)) (node (lf 12416589993) (lf 12470512453668770955282) (lf 126453501706256) (lf 12416589993)) (node (lf 4362477609) (lf 827491) (lf 11677491246) (lf 4362477609)))) (node (node (node (lf 4764917767) (lf 102816619602099) (lf 127008828350631) (lf 138550679928886)) (node (lf 7748434236364146507923) (lf 1116998273120780468) (lf 134706483585203) (lf 7748434236364146507923)) (node (lf 1368227) (lf 1646665) (lf 3309875) (lf 1368227)) (node (lf 129205167055019) (lf 122609976533143) (lf 16643981336) (lf 129205167055019))) (node (node (lf 2885902347) (lf 12416622771) (lf 136904835670185) (lf 126456722931776)) (node (lf 118209782145171) (lf 12953542813) (lf 139104664576181) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 3342675) (lf 1026919682631073954)) (node (lf 1941677) (lf 6107521051) (lf 136349911810076) (lf 1941677))) (node (node (lf 918828891648401546) (lf 101717107957911) (lf 1071986469458690218) (lf 126458199326806)) (node (lf 6107127819) (lf 1135009372759752860) (lf 16712007864) (lf 6107127819)) (node (lf 6715398561535624495238) (lf 606222) (lf 3342709) (lf 6715398561535624495238)) (node (lf 1071953480082833550) (lf 1567320846086275100) (lf 15436374118) (lf 1071953480082833550))) (node (node (lf 6493974569610265067656) (lf 35737953542169) (lf 1135037413527748780) (lf 16241279077)) (node (lf 10805813403) (lf 1876173) (lf 3211543) (lf 10805813403)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 138548129792016) (lf 8560118009301034123400)) (node (lf 97318524526737) (lf 1876195) (lf 15369355310) (lf 97318524526737))))) (node (node (node (node (lf 1204359) (lf 864788446778294416) (lf 57731273482311) (lf 138550143057966)) (node (lf 1812127763) (lf 66524816023577) (lf 7315726385) (lf 16913309820)) (node (lf 213006) (lf 6912811079) (lf 3309861) (lf 213006)) (node (lf 58827831894059) (lf 981902380739747986) (lf 12214255640) (lf 58827831894059))) (node (node (lf 13355835527) (lf 102816619585683) (lf 1071984270166769830) (lf 15369453626)) (node (lf 1677910023) (lf 3959832618) (lf 2007157) (lf 1677910023)) (node (lf 434221) (lf 13490512009) (lf 3227973) (lf 434221)) (node (lf 8633913990596238000266) (lf 999917328870719638) (lf 100066027552796) (lf 8633913990596238000266))) (node (node (lf 13624270987) (lf 16443187381) (lf 59930565173291) (lf 14362001475)) (node (lf 117659959222406) (lf 16980074669) (lf 9298276040562678857908) (lf 117659959222406)) (node (lf 88859811084653856798556166) (lf 128656552321162) (lf 3162467) (lf 88859811084653856798556166)) (node (lf 26391433494542) (lf 122060489244826) (lf 12215148598) (lf 26391433494542))) (node (node (lf 3154255887) (lf 101167352135830) (lf 8389501035) (lf 14630559834)) (node (lf 102814874558603) (lf 4362534960) (lf 1958111) (lf 102814874558603)) (node (lf 3825541159) (lf 1728595) (lf 9663963152) (lf 3825541159)) (node (lf 35737416622121) (lf 106993846205060452603936802) (lf 16643981347) (lf 35737416622121)))) (node (node (node (lf 1335443) (lf 63225878454323) (lf 56631426072614) (lf 119858981978166)) (node (lf 5570256915) (lf 136901614297269) (lf 852016) (lf 138553901154406)) (node (lf 10805805200) (lf 98531217821732469624815622) (lf 3326247) (lf 10805805200)) (node (lf 90068884478223274941366282) (lf 1761367) (lf 14362001432) (lf 90068884478223274941366282))) (node (node (lf 7305658333200028598407) (lf 6863008549520194945170) (lf 7047274569) (lf 136351925076026)) (node (lf 3691175955) (lf 12550824107) (lf 68727597867061) (lf 3691175955)) (node (lf 1482915) (lf 1663051) (lf 3342663) (lf 1482915)) (node (lf 7315267629) (lf 8120885273) (lf 117658213859356) (lf 7315267629))) (node (node (lf 7453250302387237781643) (lf 31339772698647) (lf 58830449360938) (lf 15704342595)) (node (lf 1946378259) (lf 12953428125) (lf 8121032761) (lf 1946378259)) (node (lf 127005338443943) (lf 14027432139) (lf 3309929) (lf 127005338443943)) (node (lf 96218744414351) (lf 745549) (lf 12886237248) (lf 96218744414351))) (node (node (lf 3154239495) (lf 35737953558581) (lf 8389501005) (lf 133055537627226)) (node (lf 120409073868939) (lf 614467) (lf 3195139) (lf 120409073868939)) (node (lf 11879653543) (lf 63228026183699) (lf 117657408552976) (lf 11879653543)) (node (lf 3288719377) (lf 1089997568963535010) (lf 100067235512366) (lf 3288719377)))) (node (node (node (lf 2617368583) (lf 63225878437907) (lf 131407277777063) (lf 128655075131446)) (node (lf 14161207443) (lf 136902151184565) (lf 63779392602162) (lf 136355683172466)) (node (lf 352291) (lf 126458200129735) (lf 3326251) (lf 352291)) (node (lf 129204361732267) (lf 122609976631495) (lf 15435874328) (lf 129204361732267))) (node (node (lf 1812062219) (lf 3825639475) (lf 108807751456828358694338600) (lf 119859653066816)) (node (lf 5838659591) (lf 102816283967642) (lf 136905641320661) (lf 5838659591)) (node (lf 1482925) (lf 6107521035) (lf 3342667) (lf 1482925)) (node (lf 1450157) (lf 8120770585) (lf 126454307012636) (lf 1450157))) (node (node (lf 112711552835723) (lf 30790016876566) (lf 131407411765419) (lf 119861129461846)) (node (lf 3959644179) (lf 16979959965) (lf 136905574121656) (lf 3959644179)) (node (lf 100617059360903) (lf 1062963875027697804) (lf 3285391) (lf 100617059360903)) (node (lf 1071953480082866342) (lf 1024077) (lf 14631067738) (lf 1071953480082866342))) (node (node (lf 96216999387271) (lf 66524816023607) (lf 139104127639725) (lf 15436914790)) (node (lf 981886983818403978) (lf 1679561) (lf 3326211) (lf 981886983818403978)) (node (lf 15637815465) (lf 120410953392339) (lf 128652524994576) (lf 15637815465)) (node (lf 4362477585) (lf 860261) (lf 117659421818926) (lf 4362477585)))) (node (node (node (lf 4765048839) (lf 100617462112403) (lf 131407143297191) (lf 105565599039546)) (node (lf 116560313360530) (lf 1116998273120780456) (lf 134156727894226) (lf 116560313360530)) (node (lf 1400995) (lf 598087) (lf 3211577) (lf 1400995)) (node (lf 129204361715851) (lf 122060220809414) (lf 16912449560) (lf 129204361715851))) (node (node (lf 5033385995) (lf 1482931) (lf 1049465172316979368) (lf 128655746220096)) (node (lf 118209782145159) (lf 16980123835) (lf 139104933028053) (lf 118209782145159)) (node (lf 1368103) (lf 120410282221707) (lf 3211609) (lf 1368103)) (node (lf 1433647) (lf 50033349713947) (lf 138548935098396) (lf 1433647))) (node (node (lf 918828892453707914) (lf 101717107859607) (lf 1071986469458493610) (lf 128657222615126)) (node (lf 6107389979) (lf 1135012671294636188) (lf 2072701) (lf 6107389979)) (node (lf 8486285992611741450374) (lf 573454) (lf 3252619) (lf 8486285992611741450374)) (node (lf 1071952929991475342) (lf 14967070935) (lf 15704342563) (lf 1071952929991475342))) (node (node (lf 7674638247921714299016) (lf 66524816023605) (lf 16040943847) (lf 16242221170)) (node (lf 720662262378037388) (lf 1876181) (lf 3244315) (lf 720662262378037388)) (node (lf 1400875) (lf 120410953375891) (lf 10469212184) (lf 1400875)) (node (lf 106114751783081) (lf 1908965) (lf 126455514972206) (lf 106114751783081))))) (node (node (node (node (lf 1335431) (lf 1466419) (lf 57181517660230) (lf 102266795671606)) (node (lf 3422740499) (lf 66524279021593) (lf 884840) (lf 128658296356966)) (node (lf 180238) (lf 6912925767) (lf 3326245) (lf 180238)) (node (lf 58827026554891) (lf 1089988771796639890) (lf 12482723864) (lf 58827026554891))) (node (node (lf 11208417415) (lf 133603213631667) (lf 1071983720075411622) (lf 126456320278586)) (node (lf 3691192343) (lf 3959832602) (lf 68727597867123) (lf 3691192343)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 3293509) (lf 10773348927599370633250)) (node (lf 1417261) (lf 712777) (lf 102265050841116) (lf 1417261))) (node (node (lf 11476885643) (lf 2007221) (lf 59380809351242) (lf 14630469699)) (node (lf 1677910025) (lf 16980074653) (lf 2039929) (lf 1677910025)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 3309923) (lf 88859811120682653817520134)) (node (lf 25841342136334) (lf 122060489179290) (lf 12482723875) (lf 25841342136334))) (node (node (lf 139279) (lf 101167352037526) (lf 7315742797) (lf 15369715802)) (node (lf 120407060603019) (lf 12953526449) (lf 1949918) (lf 120407060603019)) (node (lf 7046766631) (lf 63228026216531) (lf 100065222246416) (lf 7046766631)) (node (lf 3288719401) (lf 106994141352965631956762658) (lf 16644333688) (lf 3288719401)))) (node (node (node (lf 89070240874630) (lf 32439284424723) (lf 128108608643271) (lf 12214640694)) (node (lf 5570453523) (lf 106115288719529) (lf 1990771) (lf 133056611369066)) (node (lf 12886220956) (lf 127008023060679) (lf 3162411) (lf 12886220956)) (node (lf 90068884532266470469812234) (lf 5839151175) (lf 14630469656) (lf 90068884532266470469812234))) (node (node (lf 92918464454791) (lf 8929043885775664726162) (lf 7047274537) (lf 138550948364346)) (node (lf 5838659603) (lf 12550824091) (lf 13724918087124272316468) (lf 5838659603)) (node (lf 1417385) (lf 6107537483) (lf 3162443) (lf 1417385)) (node (lf 11879686315) (lf 991305) (lf 119857237147676) (lf 11879686315))) (node (node (lf 86321394720907) (lf 30239992635415) (lf 130307900334251) (lf 16241279043)) (node (lf 1946378251) (lf 16980123821) (lf 66528238960696) (lf 1946378251)) (node (lf 100616656707719) (lf 15906480331) (lf 3342697) (lf 100616656707719)) (node (lf 131403384971431) (lf 1024091) (lf 14362001443) (lf 131403384971431))) (node (node (lf 122887) (lf 66524279136309) (lf 8389500973) (lf 136354072559706)) (node (lf 837755303000948874) (lf 680003) (lf 3227907) (lf 837755303000948874)) (node (lf 12416524455) (lf 12470404365078690807826) (lf 119856431841296) (lf 12416524455)) (node (lf 35737416605713) (lf 1089999767986790562) (lf 102266258800686) (lf 35737416605713)))) (node (node (node (lf 4764852231) (lf 92487031301390908245950482) (lf 128108608413863) (lf 133053121708086)) (node (lf 14161240211) (lf 136902151184553) (lf 63228495937586) (lf 138554706460786)) (node (lf 417827) (lf 117661167575174) (lf 3309873) (lf 417827)) (node (lf 129205167038635) (lf 122609976631447) (lf 15704342552) (lf 129205167038635))) (node (node (lf 2885804043) (lf 7852171315) (lf 136904835915977) (lf 12885729344)) (node (lf 5838921751) (lf 12953542837) (lf 136905641320629) (lf 5838921751)) (node (lf 1876141) (lf 7181262859) (lf 3162451) (lf 1876141)) (node (lf 15906250925) (lf 1549304248285069336) (lf 128653330300956) (lf 15906250925))) (node (node (lf 95118293082253) (lf 30239925518358) (lf 129207851638955) (lf 14362124374)) (node (lf 6107127827) (lf 864793395117523100) (lf 16712106168) (lf 6107127827)) (node (lf 127005875364007) (lf 5033746447) (lf 3178869) (lf 127005875364007)) (node (lf 8781442908838841073806) (lf 630813) (lf 1876003) (lf 8781442908838841073806))) (node (node (lf 79174434898054) (lf 66524279136297) (lf 139104127393965) (lf 15704342629)) (node (lf 981886983751221386) (lf 1745097) (lf 3350935) (lf 981886983751221386)) (node (lf 15637881001) (lf 133605092925651) (lf 133050571571216) (lf 15637881001)) (node (lf 91880723694654925561987088) (lf 893029) (lf 119858445107246) (lf 91880723694654925561987088)))) (node (node (node (lf 10134560903) (lf 133602945179827) (lf 1071984270166999238) (lf 117660227125306)) (node (lf 116560313417877) (lf 1116998273120764072) (lf 134156727894194) (lf 116560313417877)) (node (lf 1466531) (lf 860233) (lf 3350935) (lf 1466531)) (node (lf 129205167022219) (lf 122060220809366) (lf 10469269532) (lf 129205167022219))) (node (node (lf 10403029131) (lf 16443154611) (lf 1117020815994978472) (lf 133053792796736)) (node (lf 100065692762246) (lf 12550840477) (lf 139104933028021) (lf 100065692762246)) (node (lf 56628540203047) (lf 129206375243915) (lf 3244381) (lf 56628540203047)) (node (lf 26941189316623) (lf 50033282596890) (lf 11677319203) (lf 26941189316623))) (node (node (lf 1171471) (lf 100617327796375) (lf 1062978719843958954) (lf 133055269191766)) (node (lf 85232590957988797898440714) (lf 1581121) (lf 8389566573) (lf 85232590957988797898440714)) (node (lf 8486322021408760414342) (lf 4966629390) (lf 3187075) (lf 8486322021408760414342)) (node (lf 1450033) (lf 14967062742) (lf 15704809578) (lf 1450033))) (node (node (lf 7674638256168252850316) (lf 66524279119897) (lf 16040943791) (lf 16643981413)) (node (lf 1812127759) (lf 125358554317000) (lf 3178789) (lf 1812127759)) (node (lf 32438747504683) (lf 133605092909203) (lf 286744) (lf 32438747504683)) (node (lf 97318524493969) (lf 1941733) (lf 128654538260526) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11c234dc37b0739 0x6b4238469d87ee 0x1a7e1fb8487091a 0x1a8617582f1080d) (w 0x1a8e08981190811 0x1652352c1f50af1 0x1aa621586a78766 0x18b4355c0dd0205)) (q (w 0x1a9c34546ad8cde 0x19a406e86268d4f 0x1ac60b782648d5f 0x992359c3b30b19) (w 0x5c421f46b584d6 0x1ae606e81048d6f 0x11c4292855d0aa5 0x66c0ee447185e6))) (q (q (w 0x1aee09f81c08aa7 0x99235ec1eb05c9 0x6140e146bf853e 0x1b0e266848c8d83) (w 0x8ac00746c585ca 0x157c28c46c7823e 0x1466093821709fe 0x1382364c2450989)) (q (w 0xc841d144ad895a 0x764022845c8643 0x1b3605381068d97 0x1082367c23b0459) (w 0xaec31746d182ae 0xb1c30e46d38c86 0x3a369c6d305a2 0x39c00746d58ba2)))) (q (q (q (w 0x1b5e2e4862101c6 0x3942eac5d5001d 0x1b5e36b80e901c2 0x3a36cc5eb001d) (w 0x172400745cd8b9a 0xbcc27b85288b93 0x55c0ea46db8a0e 0x3d400480f28dbb)) (q (w 0xffc20084e281e7 0x17162e2800e81eb 0x186236fc15704d1 0x4ea370c60b0752) (w 0x174409d46e382e2 0x148417945d18cb2 0x1a142f5813a8cb3 0x49c27b85068bd7))) (q (q (w 0x141e25984d689ef 0x136c20084b70dc5 0x127a371c11b09ae 0x1b9e1fd86e58802) (w 0x9a2374c37d073d 0x752375c11b023e 0xf8c2ca46ed8336 0x1bc6259849e8ddf)) (q (w 0x134a379c3e908b5 0x120421246f58966 0x55c0ee46f782ae 0x1bee215840a8df3) (w 0x3a2e0c5c1001d 0x100424e46eb8dd6 0x6640ec46fd87f6 0x57608d815c8dff))))) (q (q (q (q (w 0x1c0631380d10b69 0x1c0e1fe840109a9 0x1c160d881bb08b9 0xa6e14e81310535) (w 0xa76306813f0cd1 0x68e15a81b10345 0x13fc383c55f09d1 0x61c384c1270002)) (q (w 0x6140e341818302 0x1a4413a863c8e17 0x1c3e139858c8e1b 0x13a627584e90001) (w 0x692275c4a70929 0x1c3c1704711835e 0x9cc13a859a8e1f 0x18b40c286028e27))) (q (q (w 0x4841fd83ec8e2b 0x11c024846087db 0x10c02284608e2f 0x1c6e0f6848c8e33) (w 0x13fa38ec4a509c5 0x1c7e09385370abe 0x1c7624884630e39 0x762390c0eb0789)) (q (w 0x762391c1b1036a 0x844153472582da 0x14de2af85368e4f 0x157c29747298a42) (w 0x68e08e81a28e57 0xc8c0bd472d856a 0x9e4320472f864a 0x1cce1bd83ca8e63)))) (q (q (q (w 0xe9239ac4650915 0x9a239bc0270056 0x4bc14f4739840e 0x136c12284c28e77) (w 0x8f416b424589a6 0x18ec1f1863c85af 0x1c7638e84468e7b 0x1cfe21484a509a5)) (q (w 0x134c26b81770879 0x9940b7815c8e83 0x3a3a2c2690e87 0x90417445818b02) (w 0x438385208e8f 0x11fc1f5470785e6 0x83c38447498902 0x4a4007474b8412))) (q (q (w 0x134c20082448253 0x1d3e11382b48e9b 0xba236dc6db024d 0x12cc2714751836a) (w 0xfae1fd83ea8ea7 0xe7a3aac22704d1 0x10ec269475786f6 0x134c0bb84d68eb3)) (q (w 0x1bce23e86f28eb7 0x128a3aec0a90205 0x106c1f6475f844e 0xcbc19a87068837) (w 0xf040248344865f 0xa8c24b4761878a 0x11942234763889a 0x3c0c9813a8ecb)))))) (q (q (q (q (q (w 0x40a3b3c159029a 0xdd41a1476981a2 0x1c940ee476b85fe 0x1db603881048e4b) (w 0x127a3b7c47308b1 0x10b42434771844e 0x107c21484868ee7 0x1dde1e786048eeb)) (q (w 0x1d76065875d0b05 0x168a3bcc05f020d 0xf3c1e88605058e 0x1df61d985828ef7) (w 0x180a294c52905e5 0x10ac203477d8efa 0x160e1d585828eff 0xe7a3c0c19f0d8d))) (q (q (w 0x17d2014c39d0052 0x10a426d45838b06 0x1e1618c839c8f07 0xa4c26d47878052) (w 0x1e2e013815c8f13 0x98a3c6c26304ca 0x4c43c5478f8dc6 0x160a3c5c26304ca)) (q (w 0x2dc081479187ba 0x1e560b982668f27 0x9923cbc28f04c5 0x5bc26d4799812a) (w 0x1e7621c84210f37 0x127a3cfc1510841 0x139a3d0c4b7043e 0x149417947a388fa)))) (q (q (q (w 0x107c35b84268a4b 0x1e9606e82aa8d6f 0x10f23d3c3010741 0xe419c47a982e2) (w 0x157c1ac835d0a5e 0xbca290c2f30a42 0x8fc26245278a4e 0x99a297c49d0946)) (q (w 0x6b423847378e6e 0x1ca639482f28f57 0xd0a3d6c0b704a5 0x1ebe22d84590096) (w 0x6823d8c30706b1 0x10223d9c2ad0362 0x19c08347b5827a 0x1ee603381048f6f))) (q (q (w 0xe8c3ddc30106b9 0x41c3dfc0a10f7b 0x1f0e13982e48f83 0xfaa3e2c29109ad) (w 0x47c11843eb8242 0x56e08d815a8463 0x130a260c4010981 0x4841f744c38802)) (q (w 0x8be08f822e87df 0x6920d0c11d0341 0x46c0af41a5823a 0x8b608f822c82bf) (w 0x1312364c4010d91 0xffc23c44c58802 0x10f61fe843c88f3 0x11ea21fc3fd087d))))) (q (q (q (q (w 0x47c367447b87fe 0x1cce1ee87328d9f 0x1d22388c11d0e21 0x47c3d947498242) (w 0x63608a818c8f67 0xce2186c2eb0619 0x4540c7433985da 0x10d61fa8434831f)) (q (w 0x12ba258c3f90961 0x45c10c44af87f2 0x85e08b82168433 0xdca0a1c1130285) (w 0xbbc1b7437385de 0xdc6177837086df 0x51a0c5c1150315 0x44c0a241478226))) (q (q (w 0xf9e08c83e6828b 0x14621f2c11907c9 0x4743b34519822e 0x60608a81808ecf) (w 0x2197c2ed065d 0x13d400044f389e6 0x13b6276800089eb 0x2277c4ef0001)) (q (w 0x13fc093400189e2 0x13fe280812689e3 0x49a280c503024d 0x148c17941278a0a) (w 0x140e2af854485e7 0x13e2282c55f0a55 0x157c28744f98abe 0x148e2b085308a1f)))) (q (q (q (w 0x13fa276c56109d9 0x158417944ff8ac2 0x13be2ae84ee85e7 0x1492280c55d0a01) (w 0x155400045258aba 0x13ce2a184f28003 0x1432293c5430a4d 0x147c28a450d8a3e)) (q (w 0x13d628f84f48a2b 0x3a08dc11b001d 0x484007412d825a 0x47608e800e8243) (w 0x3a08fc11f001d 0x176c007412b8256 0x14ae2f1800e8a3f 0x3a298c5a1001d))) (q (q (w 0x177c00745438bce 0x1e003813a801f 0x4ea005c00b0275 0xbc41f3400d801a) (w 0xf9617883e48277 0xf9209dc3f30275 0xfec1f743e587e6 0xfbe1fd874887cf)) (q (w 0x47a2a2c25b0d9d 0xefa2aac00b000e 0x157e06e855d8666 0x158600280950e89) (w 0x168600480970e59 0x128a2edc4f30a35 0x17fa2efc49f0716 0x6ec23c45e38eca))))))) (q (q (q (q (q (q (w 0x2d405784f488f3 0xc0c38345e7820e 0x13d429d43038612 0x3400385c08613) (w 0x19c1ad472d8016 0x1ad610386b48e8b 0x17ba3a4c0b7020d 0xd941e247c781d2)) (q (w 0x89c0d1874e8f93 0x1f2e18983a48347 0x18e031830b06b9 0x17ec14a82970e59) (w 0x1f3e05081028f9b 0x12423e8c0230235 0x149c2a647d3894a 0x1f56057832e8a9b))) (q (q (w 0xe7c01480910b81 0x1f5e1e083c50092 0x11b436d47d986ea 0x119424347db88de) (w 0x11e623c84e28fbb 0x32c1e347df897a 0xf023f1c32d0fc3 0x32c3c947e5865a)) (q (w 0x158604c85608fcf 0xe92260c2470981 0x130427147e98602 0x1cb62fd872c8983) (w 0xc32394c72906e1 0xb842f8430d802e 0x1fb63b183be8fd7 0x10cc2468169099d)))) (q (q (q (w 0xe7404a83888867 0x1bc27a47ef8746 0x1fce187841e8fe3 0xc361ad830d06b1) (w 0x1fd625c83770939 0xd6225dc4bb093d 0x4c27a47f78692 0x1fe61ae83590072)) (q (w 0xf6a3fdc2d30e59 0xdba29fc5250a7e 0x23e2498491011e 0x17023fec3dd09cd) (w 0xf041e3837d01ce 0xe419c47ff87ba 0x1f2a400c35d06b2 0xd2c3d547cb817a))) (q (q (w 0x10ac3d5c487091a 0x201618083a29007 0x201e1a58349088d 0x1f5e1ee837b0fad) (w 0xd622a7c4f70a9d 0xf741ce83010fca 0x2026196835a8fcb 0x202e21383230841)) (q (w 0x1e2e26286c90f15 0x8ba406c2470989 0x204615a880f847a 0x41403583d70e0d) (w 0xf1c04b83869027 0x205e06e83be902b 0x49a2d0c0990b41 0x11b4243481983e2))))) (q (q (q (q (w 0xbdc18787ee9037 0x207e1b28494903b 0xf1a410c32d078d 0x89c1314823868a) (w 0x209e13582e0904b 0x140628085110319 0xe9c18383490a41 0x85424a45118f62)) (q (w 0xf542a684349053 0x121c245816b063e 0xd94196871c8a9b 0x8c238ec3c5078e) (w 0x20ae13482670476 0x20b61b580af0725 0x13a2288c4410a21 0x17b432c84950426))) (q (q (w 0xdf42e080bd09be 0x1ac1ce83a306ca 0x20be180830b060a 0xf94400838f0921) (w 0x137c32c85030e56 0xe3e2a6846d074e 0xe3a21bc4370fe5 0x110426385f30bf2)) (q (w 0x17d43be84030c0a 0x18042fb87a307ba 0x17cc2fc8510871f 0xd6c417835889bf) (w 0x17cc2fc832d0682 0xaa43e347f38b7e 0x5f406583d90b46 0x118c3f983c708be)))) (q (q (q (w 0x91421484871036 0x1f6430086050bf6 0x17dc26f85f50efa 0x117e1c785fd07da) (w 0x13bc29983d51001 0x17cc1ae806b00de 0xc1c41684410b7e 0x117c2fb83dd0bea)) (q (w 0x1814300838f0bfa 0x117e06882a8871f 0xf0226fc4c309ad 0x90439647c7902a) (w 0x20563c887a28fe7 0x134a417c47305fd 0x1eac21484050fa6 0xc04182839d06ca))) (q (q (w 0x17cc2fc832d06b2 0x1a7c3b948318882 0x1cac2928551063e 0xc043fb88010a66) (w 0x32c08180a10746 0x14442fa8831078e 0x137422085f30bf2 0x17dc3c8877d0bee)) (q (w 0x17dc30088150bfa 0x31c083438f871e 0x38c1e2407980f2 0x1ffc19e85c106fa) (w 0x11942a640c787ba 0x131c2f985f90806 0x38e30285ff0efa 0x62c255820d0925)))))) (q (q (q (q (q (w 0x16fc2fc851509ee 0x122c0d4842f0a52 0xcc43b98449090e 0x17e42f18465066e) (w 0x17f42ff83e30be6 0xe3c300860501c6 0xcb43ae83c881c7 0x129424883650f62)) (q (w 0xc1c203842909a6 0x124439f84068663 0xe7c1d183650602 0x1c7406581030142) (w 0x1df419885f507ba 0x17ba198c5fd07c6 0xb5416285a308be 0x12fc248872d088a))) (q (q (w 0x121c23184e3094a 0x56a22fc4290872 0x108c013816f04ba 0xc7c409425d8746) (w 0x121c2d182130196 0x110c06385ed078e 0xd6417f8269065a 0xc4c187841d0732)) (q (w 0x1254103825d0602 0x134c27384a50922 0x1bc1b2845f09b6 0xf743ec87c10fca) (w 0x17cc2fc85fb0b06 0x17fc1f380e30b7e 0x1df430085f7071e 0xe3c2ff86010662)))) (q (q (q (w 0x1dba063c5f701c6 0xcb43e340e38676 0x1bc27a853484bb 0x20b41ae880100d6) (w 0x143c0c54331860e 0x1ddc063438f89e2 0x2ec112826888bf 0x149614684d68a23)) (q (w 0x1fea299c0cb0205 0x1f343f5454d8eb6 0x1cb421c84db04d6 0x168c16a854d097e) (w 0x1df4063845f07a2 0x170621c87888a9b 0xeec287818d0551 0x1a741ac8551066a))) (q (q (w 0x10a43d58487060a 0xb8c13581f109b6 0xf342f985f905c2 0x1dec2f782d10be2) (w 0x137422083d10b46 0x17f4063845f0efa 0x4c426143358a9a 0xb54396454d887a)) (q (w 0x15461e885a305a6 0x31c22f877d0872 0x6241b684f48b47 0x1dec29485ef0fda) (w 0x16fc2f985f9079a 0x101c1858305089a 0x18042d185fd07c6 0x31c19a85ff0666))))) (q (q (q (q (w 0x5bc21145a38852 0x136c1ac83010aa2 0x17b414887ea8aa3 0x129413584930422) (w 0x1dec2f784d309b6 0x18042a885fd07c6 0xcd42ff833307ce 0x168c3be845f018e)) (q (w 0xcd625b8524818f 0x40a22fc3810945 0xd3c1e04525814e 0x17dc3eb85828aa3) (w 0x1fca2c1c0c70eee 0x1d6c26b87530376 0x1df406385830966 0x160e113878c818f))) (q (q (w 0x168e17b84bd0e81 0x124424b82370961 0x136613584d8846f 0x16fe08280cf0bcd) (w 0x178e0f881f309ed 0xe7a28cc2350a31 0x12722f6c37f0176 0x1aaa2f7c377096a)) (q (w 0x8f411645f3816e 0x17e611582b48bef 0x12322fdc1890899 0x81c13145fd8856) (w 0x181625f84d68bff 0x139a34ec0a704a5 0xcb43d8469f882a 0x16941ec861a8e57)))) (q (q (q (w 0x1d7614286188e7f 0x7623b7c19b0569 0x36427a477782fa 0x9f4170477b81aa) (w 0x7840f284f08efb 0x35c06d84f283c3 0x1e4613d82e083cb 0x17123d5c23d0569)) (q (w 0x1c308800d0016 0x1f5e03a81da8f9b 0x106a3ecc0a90b09 0x1c440ee441b891e) (w 0x25c1e0471183b6 0x53421047e5878e 0x116c1a783428fd7 0x18443e6434388c2))) (q (q (w 0x88c25b849e8f9b 0x1fb60a681d48447 0x16e07e81b900b5 0xf2a3f9c0d30209) (w 0x15343a047fb8122 0x9cc1704245848a 0x6d411e82dc8a9b 0x204e049811e8fff)) (q (w 0x128c24e823f0459 0x11ae23584e0902b 0x128a418c37b0945 0x20ce1bd849d047e) (w 0xdec419822d0945 0x20d60cc88109067 0xf0a41bc1f505c5 0x55c1334839868a)))))))) (q (q (q (q (q (q (q (w 0x47408d81dc9077 0x109c0b8815a907b 0x20fe187815b883e 0x4c40b7823104c9) (w 0x1a02420c82b02ba 0x84412848438e06 0x211e19183a2908b 0x109a424c1bb08f5)) (q (w 0x13aa425c023004a 0x4f42ff44eb840e 0x1ce22ffc1c1054a 0x11942704739827a) (w 0x213e1f1866c909b 0x1dc2428c3e30925 0xb142aa48538966 0x134c367823b07fa))) (q (q (w 0x127404c84d70eb6 0x1182367c4b3093e 0xd721a7c45b069e 0x1c40834855860e) (w 0x216609f81c490af 0x116a42dc1bb08b5 0x144a424c34f1092 0x18fa42ec18b09e6)) (q (w 0x14aa42fc5770402 0x218633e800b000e 0x218e0fe81f9000d 0x21960fe81f90aa9) (w 0x1722433c1b10349 0x21a6312800b000e 0x1c08e811b03a9 0x1043e8486b8016)))) (q (q (q (w 0x21a23e8c1d903aa 0x344354869801a 0x21b600685cc90d7 0x18e40c88199000e) (w 0x1c005886c90df 0x177c364486d8c72 0xccc31a4871893e 0x21d60d882b490e7)) (q (w 0x18ca18bc80b062d 0x108243bc63b060e 0x5bc0ea487987d2 0x6ec271487b82e6) (w 0x7740ca871090fb 0x220623a845a90ff 0x74a441c47f032a 0x16f2442c17302de))) (q (q (w 0x127a443c3cf07a2 0x222e273888987de 0x22362dd83b30af9 0x223e33783b30b1d) (w 0x169a448c48109cd 0xccc1ac489387a2 0x225e199835a912b 0x9a244cc37f073d)) (q (w 0x11fc1a1489b82aa 0x227e23e8424913b 0x221c2d783d90ce1 0x228e1f186129143) (w 0x1ec040835300b9 0xd4e0cd889c80bb 0x11822a9c47f0aa5 0xa5c174489d8336))))) (q (q (q (q (w 0x212c0ac81da914b 0x22a60a587d6914f 0x7fc0a5807503a5 0x8401381da8297) (w 0x98c40984e51157 0x1ea426d48ad84ce 0x1ea626b84c305ee 0x22be1a080e7078d)) (q (w 0xd861b082f506c5 0xd8e0ed80430349 0x5cc0b7812f10f6 0x22ce21584889163) (w 0xc6245ac04901dd 0x22de1c487ef000a 0x108245cc1850891 0xf741cf48bb8872))) (q (q (w 0x22fe02480f6917b 0x1032460c29104c5 0x50c20448c387c6 0x231e14884da918b) (w 0xea4464c3ab0b35 0x7f414782e89197 0x126c04c8230919b 0xc9c21e48cf847e)) (q (w 0x234e23f84e691a3 0x1ace46586b30cc1 0x98a465c3330d25 0x120437c48d5847e) (w 0xe7419187868df3 0x23661d5859691af 0x75246dc3ab0b31 0x24c11848dd8086)))) (q (q (q (w 0x1b2a46fc26704c6 0x23740ed46cb833a 0x5d40b881da91bb 0xe7419184da91c3) (w 0x239626d86b291c7 0xfec1f5814d10d5 0x10041fe84d291cf 0x1f663ec860a91d3)) (q (w 0x155234dc3dd0d35 0x12043f64555801a 0x226e05e889a8fdb 0x14ba365c47f0d95) (w 0xbbc394452f8dfa 0xbf617e85a28e53 0x1f6a2d1c11510b9 0x1406247db87ee))) (q (q (w 0x2441a40c38186 0x20d63128868818b 0x21762ef84c5093d 0x161a434c1551055) (w 0x23b630388eb814e 0x1022433c86703a5 0xffc3d748ef87c6 0x23c61fd82fb85f6)) (q (w 0x23ce2d683d90cc5 0x23d6147828b0e59 0x99247bc3070d19 0xc641d148f9847a) (w 0x23f6010826691f7 0x8a443681930255 0x202c21f48ff843e 0x10ac34c443f8842)))))) (q (q (q (q (q (w 0x12c0d049018d1a 0x50a481c45b08b2 0x153c21a49058a12 0x135411f82648a9f) (w 0x242625b84d6920f 0x11ee22d834f08f5 0x242e343842b0d21 0x147a41ec00d1079)) (q (w 0x7e4431800b001a 0x342a1490d83fa 0x243e34080070016 0x113218bc317084d) (w 0xcac01849118666 0xae415b886a8657 0xa1e14386da9227 0xfaa48ac22710e1))) (q (q (w 0x89c412885d02a2 0x24661b38490922f 0x1a0433e84a70d09 0x1b6425388609237) (w 0x1c005800d0a86 0x34090491d9236 0x247e1fd80070016 0x46a490c21b0aa9)) (q (w 0xf4c3374923801a 0xf8c3bf43d38b76 0x249e21584ce924b 0xa2494c37b0939) (w 0x33427a492b86f6 0x29427a40cf819e 0x24be07483c6925b 0x2482498c4a51251)))) (q (q (q (w 0x992499c2b50586 0x24d61138825004e 0x9c0a7892104c9 0x23f601188fc926f) (w 0x24e615a80410e45 0x237249dc15503b9 0x11fc38c493d836a 0x6dc22d493f8aa6)) (q (w 0x13fc482494188f6 0xf2e19683ca89ff 0x98a482c0bb04c9 0x544490494382ae) (w 0x136a4a2c26504ce 0x252614b89478872 0x247a4a5c21104a5 0x247a4a6c24110f6))) (q (q (w 0x16024a7c28d0526 0x1c2c9800b001a 0x1c00749518b26 0x3e33c800d0016) (w 0x4724a9c0670d71 0x21724aac00d000e 0x255e148828f123e 0x16ba4acc21d04c5)) (q (w 0x41435c895b81a2 0x257e25984d492bb 0x256a4b0c3e30cd1 0x29c2c6495b81ba) (w 0x61430a4963816e 0x34c2d349658c0e 0x161c054861e92cf 0x1f664b187d892d3))))) (q (q (q (q (w 0x2c00680070a3d 0x3443049638cea 0x189c032885890c3 0xf743ab496b8ad2) (w 0xc8e191869a92db 0x22024b7c0b704a9 0x7ac1714881832e 0xa9c01d818c92e3)) (q (w 0x8e40934973854a 0x13ca4bac3f902ca 0xccc343497780d2 0x25e61ae835b060e) (w 0x8b245cc4651171 0x9d4172497b8012 0x1cee09a873a92fb 0x16344bfc28505c1))) (q (q (w 0x260e1d785269303 0x260a4c2c5e30ab5 0x14a24c1c48708ce 0x2614257498787aa) (w 0xd0423044af8472 0x26261ea8526930b 0x5124c5c48f11bd 0x9bc27b498d8032)) (q (w 0x66449c498f84ee 0x202e40582fe9273 0x762238c34b08e1 0x1e642514991833a) (w 0x1cc37f49938452 0x265642583168dff 0xdba4cbc3af0fb5 0xf642d6471f8e3e)))) (q (q (q (w 0x36427449998576 0x26763ec81029337 0x11fc1f4814d1175 0x267e05081069177) (w 0x182a45dc8bb0ba1 0x16b2387c6330e1e 0x119422449a181a2 0x37438f84969347)) (q (w 0xa94153818301aa 0xa9c12581028e3f 0x269e252884c934b 0xe1625185df0709) (w 0x19724d4c2cd0ba1 0x26ae23f8889134e 0x414154805f0eed 0x26b602f81da8eef))) (q (q (w 0x41a4d5c9ab09cd 0x15b403389af8fb2 0x5bc2e849b18402 0x42c1748747059a) (w 0x17c03381db0ada 0x26ce1b187ec8e8f 0x26c43ec8747020d 0x1c3c30f80d10b5a)) (q (w 0x1d1e4d5899d09ca 0x10bc4d5c989024d 0x26d623287dd0ee6 0x11bc29485150319) (w 0x122c15283d5063e 0xa9c06c8735091a 0x6f40ef86570c8a 0x187c32f860b0422))))))) (q (q (q (q (q (q (w 0x26de09e81d2831b 0x1f64366825700be 0x844152817d0b1a 0x187c0c6860b0cbe) (w 0x26a616489a8831b 0x135a0c6c7470319 0x13a214ac4b7052a 0x1bc27447478166)) (q (w 0x74a4dcc0d501b2 0x95c0be813d1362 0x182c083805f054a 0x634103870f0fb2) (w 0xb542e8418d8c3e 0x11d42e849b185a6 0x26f60ba84da9377 0x196a4dfc4bf0ba1))) (q (q (w 0x27061f184e70902 0x207a16bc1bb05ad 0x12cc445481f894a 0x222c16b87529117) (w 0x222e0ef82e485af 0xb442d680d11339 0x187c387818d0cc6 0x270e16785d0831b)) (q (w 0x16324e2c0b3020d 0x17d430580710d9a 0x3fc12b418d831a 0x42c2b6460b838e) (w 0x266e06a899a938f 0x1d1a244c4650911 0x6141524747815a 0x12c625884929393)))) (q (q (q (w 0x25da4e1c2cb1385 0x264116497780da 0x4ec4bb85469397 0xfa425c880a939b) (w 0xf9c211480b88fa 0x26043304423913e 0x26063c18486913f 0x273e23282e104d6)) (q (w 0x198c273847f0cba 0xa4c2e849d1913e 0x17c40449d3851a 0x22b24eac1d908ba) (w 0x27540ca89d30dc6 0xeda365c4e50d96 0x1b2a4eac2f30a7a 0x136c214848708c6))) (q (q (w 0x77c170826b031a 0x1b2e44f89d105c6 0x1b2c32e84651301 0x227c33182e104d6) (w 0x227e4b885f48d97 0x22c28c46cb8d96 0xb8a28cc2a9054a 0xc141ac498183be)) (q (w 0x274629a85290672 0x14542f1820d12e5 0x36406e83d513a2 0x173c32b86450eee) (w 0x77c22085f50cbe 0x22ac36a49d783e2 0x20ec46f88dd12b2 0x77c4eb865b02ae))))) (q (q (q (q (w 0x187c331882705c6 0x25660c685f50d96 0x98c46e88ab1025 0x1c7a4ebc1571076) (w 0x1ddc15184e10956 0x275c32d83e31346 0x187c2e78657104e 0x1b2c0c685f50cbe)) (q (w 0x198c4ac865d08ca 0x1c7e17181f303be 0x1c7a3bbc3e31345 0x138238fc63312e2) (w 0xb8c0f889b50956 0x11fc32d865d08ca 0x173c32b86450902 0x198c38f889f0cbe))) (q (q (w 0x1ea2365c6330d96 0x22b238fc4d7047e 0x11d43a9495991ba 0x55c0da81d4936b) (w 0x65422d89b507da 0x274e0c689d308ea 0x52426b8195137d 0x116a4dfc1db03b2)) (q (w 0x135c0e684bf1376 0x139c38c88ad0292 0x141c1f648ad937e 0x274c0c68981115a) (w 0x24244da88ba915b 0x242611e88de9177 0x22b40ab89431176 0x752456c18d13a6)))) (q (q (q (w 0x1e0c20448bb8362 0x18143c1c8df027a 0x634283865f07c6 0x1e0c0c649b58cb6) (w 0x141c48447838cb6 0x209c4da815704c6 0x17d435988ad0cba 0x22b63658633031a)) (q (w 0x6823cfc1770f3d 0x242622c804b0362 0x202a25dc21f0975 0x25c4319480b88e6) (w 0xf8c22648ad915a 0x26ee23f889e936b 0xa0c13e89831031 0x196c170842b05c6))) (q (q (w 0x195c32285f50902 0x19744b886610b9e 0x141c46f45f59376 0x26c416982930292) (w 0x12fc3c14819831a 0x9ac32f84d71382 0x197427282e105ae 0x26ec2fa88190902)) (q (w 0x227c36588ad0c66 0x90413142d78c66 0x1c435c45f5847a 0x1e0e07d83c48d97) (w 0x237a40cc14911bd 0x9d42d2489f897e 0x8662ed8218915b 0x176e34c83cf0cdd)))))) (q (q (q (q (q (w 0x1c005811b04d1 0xb724c1c921001a 0x37a4d8c2b50362 0x31a06fc4ef09fa) (w 0x17c09e81bf03b6 0x22c10c41bf83be 0x9b42784219822e 0x1ac03780de89df)) (q (w 0xbfc21d84da89fb 0x26fe42b80c69377 0xd720f4c1e905c5 0x7ec0ec49c18722) (w 0x1d742c249d38322 0x1cc42c4475d8e26 0x9cc2ce47138e26 0x276605488568e63))) (q (q (w 0x276e0ff814903b5 0x27760a4879503b5 0x3c24aac00b12a9 0x19f24efc00d0016) (w 0x19f443049e18dfa 0x15e413a856690c3 0x279608d826293c7 0x18d24f3c0070016)) (q (w 0xf3c2b749e9879e 0x199429f49eb8af6 0x27be1eb852893db 0xaa24f8c15111bd) (w 0x9ac13349f3830a 0x27d60e282e5027a 0x27de32a80b70c19 0x27e6001800501e1)))) (q (q (q (w 0x3da4fdc2c10015 0x181a4fec003000a 0x5c446f49ff81ba 0x279a500c4db0a0e) (w 0x47c4f249e78aaa 0x1c5638a869093cb 0x2e2501c77b130d 0x8e427044fb89f6)) (q (w 0x5dc0b78420940b 0x13944ca4a0789ca 0xd0e2728342932b 0x16ea504c3070819) (w 0x9d448748ad915a 0x191c36d4a0b8f9a 0x19aa506c6650ba6 0x3f2507c693079e))) (q (q (w 0x116a0dcc2d90372 0x127a484c4e51212 0x1dd2508c49d1396 0x1b4c2d447758602) (w 0x26ee17e89ba9427 0xf2250ac32d0791 0x1e041a74a1786ca 0x18cc1ee86348f03)) (q (w 0x286e24c84d49433 0x25523d2c1850f49 0x287e0ba8a1d835e 0x125a510c13f11dd) (w 0x34408243bd877a 0x1884038895c9447 0x1a1c4938690944b 0x189c493862c944f))))) (q (q (q (q (w 0xb3c165890e9453 0x28b6123849e9457 0x279a512c7f31449 0x28942d349e7801a) (w 0xffc4814a2592ba 0xd0c17d89549207 0x187a17dc91f09ca 0xd0409449a19342)) (q (w 0xb3c16589e6945f 0x163c36585869463 0x1e76272879c9467 0x3400580070ba9) (w 0x28de054859a946b 0x270e4e189d912a1 0xaf41658a011461 0x28e635988e91463))) (q (q (w 0xa2c14782cf1385 0xf4444749c39472 0x270e4e183dd111a 0x3d44e182911461) (w 0x19bc06e862c9387 0x28d63338a349463 0x1b2c51cc3b30c59 0x243a519c88f1466)) (q (w 0x28f64a88a3b8766 0x1b4a4e1c2d11385 0x18cc1ee86350d72 0x1c42c484dd13b2) (w 0x1fcc50c4a3f9386 0x1c451f85a913b2 0x18124e1c9c30b12 0xecc34c4605851a)))) (q (q (q (w 0x28e42c34a198b3a 0x1acc1ee888e9473 0x22841ee88f2947f 0x290e1ec85ba9483) (w 0x198a522c3cf1431 0x1a62523c59d0756 0x27642e84a439486 0x292651a895107ba)) (q (w 0x15f2525c2470f89 0xeac5204a4d87b2 0x293e1ee8a47149a 0x292c4f382cd1142) (w 0x221c51f4a4b8e06 0x2922529c2c914a3 0x292641a80710d72 0x294c52482cd14a1))) (q (q (w 0xf642d94a499496 0xae44f385eb0b67 0x292652482b70576 0xa4452882cd1479) (w 0x2292524ca490516 0xf22525c2030216 0x1c6c2b743c99012 0x98c07d88cf0792)) (q (w 0x10a40ba8171114a 0xaec14787c5118e 0x3ee5248a4b00e2 0xf3c4f589530c5d) (w 0x292452580fb0772 0x42c17440fb8576 0x28fa452c2030793 0x3ee07d8a4501f6))))))))) (q (q (q (q (q (q (q (q (w 0x293a524c175118d 0x3ee07d88a101f6 0x237a527c3ab0b29 0xf744f44a518bea) (w 0x190c2c483ab0c66 0x162207dc9c301f6 0x210c2aa49c393b2 0xb341648a3494a7)) (q (w 0x295e2aa86f094ab 0x17e43af84530345 0x30400485610122 0x24d4273826502a2) (w 0x1d520d1c227104a 0x15843fd44538042 0x1e5c132814f0182 0xe040604a59851e))) (q (q (w 0x1e5c13284a3029e 0x2f439b4a5b851e 0x15541e083410256 0x23ca39bc37b0dfa) (w 0x106425149a99352 0x99c20e83a494bb 0x107652e8262874b 0x29761e0833d0ec1)) (q (w 0x1f2c1d2841d1026 0x139c24189a906f6 0x26a616f80fb037a 0x21c643884510781) (w 0x21c452fc25b12d9 0x1d82438c37b09ce 0x1e2364c6c905f2 0x16b4085856d03da)))) (q (q (q (w 0x17441ec80710ea2 0x87c11487370cc6 0x27644d487a30f1a 0x1e60de82df01f6) (w 0x12822b6c29110e1 0xdec2b686c914be 0x3ec03c82910d66 0x114452c407985be)) (q (w 0x233c3e2445194b6 0x1b2640483c08adb 0x1c416f80fb0ada 0x6f43d184510d66) (w 0xb7c07d84e700f2 0x7b44e382e888a3 0x197439a88f303be 0x1e4147866308a2))) (q (q (w 0x28bc1e0445193b2 0xdec1cf80bd0176 0x204c02483c48e6f 0x1f2c1d2841d0782) (w 0xa3c0de84e70906 0xb7c07d873706f6 0x1cd203cc07908a2 0x4c416d43a583da)) (q (w 0xf3c331441d825e 0x10f446344518caa 0x1e343e288cf11c6 0x3ec3d181bd0522) (w 0xf3c2f5475185be 0x22823e5ca350ec3 0x87c3e58809859a 0x3ec3d181bd0f1a))))) (q (q (q (q (w 0xb3451d487185be 0x1d44438828b1142 0x1d4603c89d908a2 0x21c650c83cf111d) (w 0x2304479c415118d 0x139c241856d1353 0x231c209839c938f 0x104e27389c70906)) (q (w 0x1f2c16680711449 0x271e0de878d043e 0x98c20c8a2d10b9 0x289616687ca8833) (w 0x104c4508419043e 0x1d440de89d908a2 0xb7c07d84e700f2 0x10661458a248827))) (q (q (w 0x104e03c88a10826 0x22842098419138d 0x2524438441380f2 0x4bc37187968833) (w 0x238c3c24751851e 0x3ec05e87510ada 0x13522b6c28f05be 0x99c1cf8171119e)) (q (w 0xb7c07d856d04ca 0x107220cc419051e 0x21c2101c2030792 0x276422884130832) (w 0x374338407980f2 0xa2c4ab44138c5e 0x107615d88a08833 0x1e8c2c181a30e6e)))) (q (q (q (w 0x68e11382b90832 0x89c14889a90f19 0xae448f441989ce 0x89c15b841910ba) (w 0x2ec05e81208833 0x5c446389168adb 0xadc20c828f0f2e 0x6f403c82270346)) (q (w 0x1e8a03cc2df01f6 0x215a0d1c2df01f6 0x268408144198142 0x231c34f871e8b07) (w 0xa44381826504ce 0xe7a34fc2df01f6 0x1cde13282310132 0x1cdc3a8c28b11f1))) (q (q (w 0x1a7c35982df01f6 0x290a3c2c0790832 0xa2c51d82cd0766 0x1e420c869f0f0a) (w 0x1e1609889f08d3f 0x2844208561073d 0x231c2bc8065020e 0x237c0a7817111ca)) (q (w 0xa3c3c28131037a 0x1a7c1d9828f0406 0x19603c82df01f6 0x139a2b0c2b91241) (w 0x3ec2b088c111e6 0x1586148870305be 0x231c21e82f709bd 0x137e148878d0436)))))) (q (q (q (q (q (w 0x1acc42b80710f7d 0xb7c07d85610d3f 0x137c34f456180ca 0xb7c07d81bd0ac2) (w 0x251226fc06500f2 0xa3c099812f0832 0xf1446b84508ac3 0x130c46082af0716)) (q (w 0x3ec46384d70f52 0xa3c099813105be 0x19426f85610d3e 0x276416f80fb00f2) (w 0x2c003892280cb 0xe7c1bd8a3280f3 0x130e28384518d66 0x1064261829108a1))) (q (q (w 0x114603282df01f6 0x231c26b8415113d 0xecc3c28a2b09ce 0xa441478a2a882b) (w 0xb7c07d83b3082a 0x8c220ac45100ca 0x5c40ae878d000a 0x231c26b84bf11be)) (q (w 0x3ec0de869f0522 0x1054228806505be 0x11464498620882b 0x19603282bd0829) (w 0x169c20ac0d30c41 0xb3416489508987 0x137e2ce83d90afa 0x16742cb83a50ac5)))) (q (q (q (w 0x80e10184de874b 0x68e03281a3074a 0x231c1d2c4290919 0x137e032856303da) (w 0x158638187a911bd 0x137e032820309bd 0x158c2ca842b0e35 0x137c0d180650b36)) (q (w 0x68c03282028347 0x80e253884c8347 0x137e34686890d0e 0xa3c14582cd12a1) (w 0x167452680650346 0x1db20d1c2d100ca 0x161c0d1857d01a2 0x1aac2d741a380ca))) (q (q (w 0xf8c38e469f8ed2 0x293415d81a28e37 0x68c15e80650b3a 0x68e46c865c80cb) (w 0x187e2c383ab0c3d 0x1e5e2be83ab0b59 0x1ec03f83290061 0x1ee0bc832a8063)) (q (w 0x25d203fc3dd1255 0x19d448643298226 0x1b4624086d08657 0x241a420c4e513b9) (w 0xfbc4a64893851a 0x236624089d6913f 0x153a471c4e512b1 0x4541c7454f87ea))))) (q (q (q (q (w 0x239e1f788e6871f 0x202a238c3f708e1 0xa4c500480b8802 0x23e632389ec91e7) (w 0x1ea23a5c1170e95 0x1c0c38f47a98e06 0x23ce09888f28e3f 0xf141c382f91045)) (q (w 0x6ce0d98954870f 0x208e15c82b7121d 0x2302483c2c9121d 0x1c005800d0236) (w 0x131c15b8a4914a6 0x24360da82910e06 0xd72459c4651165 0x6f4241491780e2))) (q (q (w 0x52423f86ec8907 0x248e112811e8ddb 0x24ae0ab8481087d 0x31a4a6c3570895) (w 0x2364063495791a6 0x116e23f845a92b3 0x31a4bac065018d 0xea433149a99122)) (q (w 0x7f40fc8906938f 0x1ed413141f985d2 0x214625388508f6b 0x77c19588b3001d) (w 0xcae15c82b703fa 0x284459c77903a5 0x241e1318267055a 0x524007891d1099)))) (q (q (q (w 0xae419582b7120e 0x47c0cc88b28657 0x86c43280a1017a 0x4f41318267044a) (w 0x1a3448083e30812 0x241e34b86850d26 0xf4c13182af078d 0xcb415d88230292)) (q (w 0x1a2c34883e30eca 0x1acc483832b0d2a 0x10ac4b1432b92ea 0x9ac15c891d099e) (w 0x208c195828f0516 0x2172195c32b051e 0xfac1958227056e 0x102a195c97511a6))) (q (q (w 0x4f412f80990fd2 0x1fa611e88df0462 0x3c3b482cd0b6d 0xb242db48df8c52) (w 0x1f7431488df0ed2 0x99413180a10292 0x137e26f842b0fd2 0x24041f187e90f69)) (q (w 0x1ed634b86930d1a 0x1024217842d0db5 0x201c0c18a51027a 0xf8c27084490956) (w 0x1a2c316869108ca 0x1a542f286510cfe 0xcac4ba87b509be 0xecc2cc44df8d66))))))) (q (q (q (q (q (q (w 0x1fa626784a70f6b 0x237e1d180a10ed1 0x9ac21587e91431 0x1b6a3f4c6a709be) (w 0x10b427088070956 0x19fc32885e5085e 0x1f740d383e308ca 0x1a643458691121e)) (q (w 0xa2c14787e90d2a 0x10ac3ee44ab89be 0x137c1d9859689bf 0x6142ff46db9432) (w 0x24a41e786688bff 0x1a1c23284e1094a 0xfac35986db0d1a 0x17fc06346db8956))) (q (q (w 0x138449883d28bff 0x19bc1bd87828fd3 0x77c2ff4783879e 0x18b43c182e903f2) (w 0xa3c166890e83f3 0x1acc3f481f90516 0x1b6c34c869108ca 0x7e619583eb0956)) (q (w 0x762145c06512ad 0x4c440c432b832a 0x17fe3ed84e08957 0xf020fcc28b03f1) (w 0x22444ba46db86f6 0x12aa0fcc1f90f07 0xaf40fc47e9851e 0x24060c282aa9033)))) (q (q (q (w 0x243a1b1c36303a9 0x101a483c5d10752 0xf8c0508805900a 0x22342cc85970ed2) (w 0xc0409e86fa923b 0xe8c05087b69263 0x42c20385630602 0x16642cb891d07c6)) (q (w 0x161c35383b30856 0x25d435988d30766 0x32c38e491d9032 0x125c39c840c8e3b) (w 0xe7c1d183650602 0x40c38e888e881b 0xf8c20680a10d56 0x1a2c34a86910c5a))) (q (q (w 0x1acc4698819123a 0x2312206c1f912ea 0x14640fb844500c6 0x142c28b84cf0866) (w 0x11a42718527094a 0x121c246846308ce 0x161c35085970b22 0xb7c12483b3075e)) (q (w 0x7e424788d3037a 0x5ec2aa40638856 0xb3c191832510ca 0xe7c12d825f0632) (w 0x20c403f869b0dfa 0x5ee2f684bb06f6 0x42c0fbc0670af1 0xccc1e885bb06b6))))) (q (q (q (q (w 0x234c03186910cde 0x206420686a702f6 0x25d435988d307d6 0x233451e406383f2) (w 0x25d403182cb059e 0x2844df406383f2 0x18e3c1806282f7 0x1dfa0fcc2251209)) (q (w 0x6444aa42df8602 0x103611489048647 0x11ea222c0731321 0x2ec37444bb823a) (w 0x1f4027810e8a2f 0x1d0c3aa40818102 0x1df42f14519844e 0x162440d852905c6))) (q (q (w 0x1aa42c8857f0b16 0x18c1d983af1432 0x9a404c882a8d37 0x1c7622184068dd3) (w 0x21ba39cc2c513f5 0x20923a1c2b50582 0x1044ef8149110a 0xad416082c501da)) (q (w 0x16223c1c2270332 0x206e03188198766 0x206c437c971018d 0x189c35586689037) (w 0x23160f586c4910b 0xefc24384431005 0xb5a221c3af0856 0x1602466c3a9073e)))) (q (q (q (w 0x1f2424b491d8122 0xf8c1e886350f93 0x18fc0a4893f0c7a 0x81c31d85a910da) (w 0x66415a822707da 0x28412f88b29323 0x19541e885ac9167 0x195c2f189ee93af)) (q (w 0x19162d685cf0c8a 0x4f40a486fb12c5 0x19141d182670602 0x9ac13e83a9075e) (w 0xb8c0ef88b305c2 0xb0416289910332 0x18c0cc82b5058e 0xe8c22182de8c8b))) (q (q (w 0xea446682d706ca 0x18c435580dd0142 0x20aa16fc61d0c6e 0x223a459c3a31262) (w 0x26460508a390d56 0x1bec09e882704cd 0x13a404382a693bb 0x37400983cd0cb2)) (q (w 0x189c33488850d72 0x27742ec864b0ce6 0xb5c4c883a30602 0xcc03183a9075e) (w 0x16641f18762910b 0xd041b2837b0b2e 0x40c1e383c5065a 0x27724c8c0a11472)))))) (q (q (q (q (q (w 0x26444eec3a30602 0x18c1d482d70766 0x18c40c88850d4e 0x6744c246458c8a) (w 0x191434d488588fe 0xf4431a46459036 0x213c33549858b52 0xfcc221893f0eaa)) (q (w 0x1bec3bf813d07c2 0xe7c1d183650602 0x1a841d487cf13ae 0xf4433444438856) (w 0x3b4221884f8b6a 0x110e06584dd01ca 0x233416b837b1165 0x40c31a80a10752))) (q (q (w 0xb7e004863b05be 0xea416b87cf13b9 0x18c22182df0d4e 0x32c40d869b09ba) (w 0x144431942df8c8a 0x8943a181490752 0x7e44f244438b9a 0xecc2c682e104d6)) (q (w 0x110e03184430752 0x23341d189310dd1 0xb5c2c080bb0bda 0x1652288c3a90766) (w 0x144435345818152 0x1a6c03184430a23 0x1baa221c2df1036 0x2e22f6c3b3123a)))) (q (q (q (w 0x40c32c801309f2 0x195c2d683cd0fe6 0xecc1d7839f0caa 0x92421586a10752) (w 0x32c07580e1109e 0x17b404b80910106 0xb7c288844305be 0x157431a40b980c6)) (q (w 0x25c432042df8c7a 0x110e05c860300c6 0x52439c89331485 0x7d42bc807303a6) (w 0x190434082e303be 0x110c0cc80b900c6 0x1446464866089f3 0x1904170826b03f2))) (q (q (w 0x2e427c854300c6 0x13e6171864083f3 0x1ec22f6c0b900c6 0x1f2301c3a70faa) (w 0xe8c18c8321064a 0x284009860305ae 0x1cc02786ad0d72 0x17b40ef81f50af2)) (q (w 0x179433783d10b76 0x110c03186410cfe 0x2e434581f90c5a 0xb5c18088de809f) (w 0xf1c19687b106b2 0xb82190c62d0b76 0xc9623285e3140a 0x14fc294852105c6))))) (q (q (q (q (w 0x17b61d383070fee 0x166c03783b11405 0x179405081070206 0x1cda301c67f0ca2) (w 0x180c4b68265047a 0x18c32082e104d6 0x1c6c34a46038c5a 0xf141a0837b0d22)) (q (w 0xb5c3018699078e 0xee419080f90bda 0x19fc32885e5009e 0x7e434580630c82) (w 0x8a422f404f8172 0x524121829e83f3 0xdfc20682690136 0xcba121c0bb0452))) (q (q (w 0xd6418d832180de 0x1fbc180831906ba 0xe7c1be83790cde 0x20c35980bb0486) (w 0x18c221804f0a86 0x13e05c867f0bca 0x19ba121c47f0889 0x3b41bcc5bb07a2)) (q (w 0x103602780b901ca 0xb8415380a10d69 0x190431684438206 0x2e4206844580c6) (w 0xde2206c04f0196 0x10342a180e101d6 0x2e4222804f0172 0x23ea027c04f0196)))) (q (q (q (w 0x125a05cc38905ee 0x1a5a17bc1170232 0x2e41cf4379858e 0x10360a481d48173) (w 0x16a2222c0990f31 0x244222fc64307b2 0xdac38345ed87c6 0x7740b9832286d7)) (q (w 0x4dc481432383b6 0x19160cc82b48c07 0x1a6e114837f0945 0x1c8235ac0ed078d) (w 0x1e7c3c2471b86fa 0x2404888388e87 0x12ea3c2c39f017e 0x182225dc1210256))) (q (q (w 0x14942c347138e26 0x1f5603880c68f33 0x164a40dc0a70b39 0x1aaa41cc611014e) (w 0x19c366484f814e 0x232609f81c69167 0x233603a82290239 0x1d022a2c0930a89)) (q (w 0x11fc063474191d2 0x23ee199876491bf 0xff437e8395083d 0x1492481c4e507f6) (w 0x16ec30c891d81a6 0x4fc2b349318b36 0x232430449918ae6 0x1f5a4ebc0710c76)))))))) (q (q (q (q (q (q (q (w 0xd943d347d782b2 0x277607081208f4f 0x109a4efc3970ea9 0x566240831302b2) (w 0x2a4eec0e513b9 0x29c42b49ed8586 0x27ee0cc811c93e3 0x13d2500c6cd0b0d)) (q (w 0x14a4035806f015a 0x281648f8a569407 0x9a444d80bb0239 0x28b61208264944b) (w 0x99a4c1c9831242 0x13944c1814910f6 0x24ee010893a9307 0x166249ec4e51279))) (q (q (w 0x7640634a2f8152 0x25ae4b586069467 0x1d6a51dc06f0431 0x8c0af44b5896a) (w 0xccc4bc865c9493 0x19a442a865492f3 0x40c3558966949b 0x294609e81c492cf)) (q (w 0x256252bc3b10a51 0x25c4170826b03be 0x235426b495985c6 0x87448248d5851a) (w 0x1ed63da8694920b 0x13d2423c8470879 0xf427a4a598146 0x145a52dc35b130e)))) (q (q (q (w 0x3a4499451787ba 0x297e0b984aa9267 0x1c92383c08d0e0d 0x1662392c47f0336) (w 0x28bc32f497f92fe 0x298e053859894c3 0x1622532c241053d 0x96449c4a678152)) (q (w 0xf12534c4e5127a 0x15aa535c0eb012a 0x2f42e64a6d80ce 0x29c60ab842694df) (w 0x284a539c0d10e4d 0xefa509c0dd01a6 0x90426b4a7586ce 0x1a4253cc4bf14ef))) (q (q (w 0x1c41e4a7b87c6 0x9044aa483d8016 0x1c4e3ae871294fb 0x95a53fc07112ad) (w 0x154c0634a818422 0xe0e45b83829507 0x188245bc3670725 0x238a34fc69f12ce)) (q (w 0xd6a4b3c2930292 0x8f4250497992f2 0x65442d44a1848e 0x4642264a8589ca) (w 0xd5c1c94a87822a 0x108a080c3bf0202 0x29240ea44238602 0x2641174a4983b2))))) (q (q (q (q (w 0xaf44cc86629513 0x112a0c6c70f031a 0x2cc067470f8666 0x21aa4ccc105020e) (w 0x1572545c2c3057e 0x2a36306861506ce 0x18ea547c2e10c69 0x60c3844a918efe)) (q (w 0x41415480370026 0xe9c29447098206 0xdf41bd822e9527 0x2a560b98a1c845f) (w 0xf1254bc3e90685 0x13a45ac3c1116a 0x81254cc4e50902 0x66446e81dd00e6))) (q (q (w 0x2a7615681d29537 0x2a7e31682750c39 0xba2550c2110555 0x244a486c291121a) (w 0x111c3264aa389ca 0xe4a178c2ed05e2 0x1d2c1534aa586e6 0x40c08280b300d6)) (q (w 0x2aa607f82a6954f 0x40c129899b09dd 0x1c22554c74b1552 0x40c0568aa7024a) (w 0x2a9e0b482e0824b 0xf12555c0d10b71 0x1f22d0c0eb0b42 0x2272468c07b11a2)))) (q (q (q (w 0x77c54e489d88fe 0x31c4728429091a 0x96c47e825f0832 0x22da20cc923017a) (w 0x26f42aa48b7860e 0x86c12d8703036a 0x97c20c819903a6 0xe224dec0a10ef2)) (q (w 0x26f4063438b8716 0x2a761cd8426937b 0x26f2556c1eb0c85 0x12224dec0a110ae) (w 0x165c2ce848983d6 0x198c244865c955f 0x13940cf88488913 0xc0288030833f))) (q (q (w 0x29a40ab87a88063 0x96454d493d927a 0x4cc1fe8703118e 0x89c0cc893d1306) (w 0x24f627289bd0436 0x155439686bd0c71 0x99c13582930522 0x1c7a396c9bd0436)) (q (w 0x9643818945928a 0x1cb64de82270e5a 0x2aba4c1c3dd1141 0x31c4c1848913b2) (w 0x136c063842901f6 0x57426d8411033e 0xb0c097800304b2 0x3ea208c93d0e5a)))))) (q (q (q (q (q (w 0x31c135848985c2 0x24f420882670e5b 0x25141334411937a 0x86c11385550526) (w 0x2144007493d937a 0x294c495847b0cea 0x15542f58861123e 0x1032007c20709ca)) (q (w 0x89c272800f03fa 0xae415689750436 0x66c22d400f857a 0x3c1478a3c881b) (w 0x24f2007c2b90436 0x3c26382911086 0x279a007c2b9057a 0x279a22dc2b70292))) (q (q (w 0xa442638843056e 0x21440b884da90a3 0xa4400788c10572 0xae422d817a90a3) (w 0x3e007826504c6 0x1a1422dc2bb0b65 0x164a007c00f057a 0x164e42886810766)) (q (w 0x16ce14782e71545 0x16cc15c806511e9 0x238a007c00f0b26 0xa3e0fe8149051e) (w 0x139443582e713cd 0xb3c165828f01ea 0x1a641e78a3e85cf 0xb9c522459385ce)))) (q (q (q (w 0xf3c31742e7818e 0x1c8c02f8a228b67 0xf744b4468589ca 0x1a143f981070c42) (w 0x1a16272872300be 0xf744d080a90af9 0x169c082810712ba 0x1394391805f0d0a)) (q (w 0x160a342c00f059a 0xb2400785930752 0x91c3e287510142 0x3e16582c91306) (w 0x160e14888e913cd 0x279a2c9c00f0d0a 0x131c1488843051e 0xb9c1478a348ea3))) (q (q (w 0x1a140de83dd0ea2 0xa3c48342e7801e 0x3e173800f0d0a 0x3e007828f0b25) (w 0x7ec063428f92ea 0x159c24089d285cf 0x17c0388067018e 0x164e0b78a7c8acf)) (q (w 0x1a1608389b90205 0xd8e435814906c5 0x23043a8c9bd04cd 0x8c22948518522) (w 0x164c48f86e488a7 0x5bc113874f0362 0x89c13282690482 0x1b963a882628b27))))) (q (q (q (q (w 0x1b923a8c3750789 0x6ca435c14f0526 0xf7436d41b387fe 0x23d6259849c8db7) (w 0x1c6a43cc47d10f1 0x12043eb471b87ba 0x1fae24087ea8faf 0xc2483c1bb0819)) (q (w 0x4542804031825e 0x1c1e17787068a03 0x9121b5c2ef06d5 0x131c027424591d2) (w 0x1d461ee8750927b 0x251616282c1123d 0x26b2322c0ed0c89 0xa3c031496983be))) (q (q (w 0x26861e9869880c7 0x17c038832b018d 0x25e64bc8a4c8657 0x2a4d6ca5104c5) (w 0xbee27282fb11e2 0x31a20ac95b0829 0x160c03149b98292 0xa4428387e88b07)) (q (w 0x1fa6167858300c6 0x274e15c82b70b05 0xb2c15e87e912e9 0x25d400788d28fd3) (w 0xa4446a8560946b 0x25d400788910fd2 0x219a528c06310a2 0x210c47e8a3510c6)))) (q (q (q (w 0xa544288291098e 0x2794031897514a2 0xa4446082670126 0xa444c9485180c6) (w 0xf64298486380c6 0x160c16688630db2 0x5243f48063052a 0x22441f5885102aa)) (q (w 0x135a298c975001e 0x14c43d486d9848e 0x21444ba800f1122 0x234c03182910fd2) (w 0x1e5a298c975001e 0x2146523879787b2 0x41c05088471125 0x18c14885610262))) (q (q (w 0xdec52e48478fd2 0x211e03388470a62 0x160632d8581020d 0x99c11f86e30f51) (w 0xb3406087c504ca 0x215433183d90b5a 0x18c14888470b02 0x1fa429880090006)) (q (w 0x19406388d300ce 0xe7c46784d68183 0x267c031829104ca 0x19c060828b12f2) (w 0x1f7421488c68183 0x1fa42bd857500c6 0x30403280c711a6 0xafc0864065851e))))))) (q (q (q (q (q (q (w 0x25d415c81490b06 0xa4403286e5121a 0x5244e9406580c6 0x18c14886e512ea) (w 0x14446888c68183 0x135c0a482470b06 0x80429880730006 0x14603280630522)) (q (w 0x17d40e9819305b5 0x1cc174810b00a2 0x1fa403182910402 0x25d406080650a62) (w 0x25d4007889080a3 0x7a42b4400f80a2 0x44407e80cb054e 0x3c07d878d040e))) (q (q (w 0x44402d4051818e 0x1964ae845080c7 0x1c6439240c187ba 0x25ec42e40fd86a6) (w 0x6544838883152e 0x42e1f482fb1256 0xe820f4c19f06a5 0x29c306423f804a)) (q (w 0x29c30d42478b1e 0xecc337428b8b3a 0xf742f78870851f 0x291451f42918fea) (w 0xb6e03880c0859b 0x1b2c3174531818e 0xa1431645818ce2 0x9d417045838b0e)))) (q (q (q (w 0x5344f688a08b5b 0x1b1c1ca842702b6 0xa441ee84e50a5e 0x1e022f7c2271206) (w 0x3f441f465b89ca 0x220432d82fb05fe 0x240c14883dd09ca 0xc3c1d040fd844e)) (q (w 0x240c23c82ff0936 0xecc4f886188cb7 0x163c44a85968cc7 0xf4416385ba8e33) (w 0xc0438c83b30cde 0x139432d82f50d6e 0x89c05f890307ba 0x17bc14880fd0456))) (q (q (w 0xe8424d84d681fb 0x1e742aa82b90532 0x8ac11380bf1206 0xe5447a88a08bdf) (w 0x1e7436389ed0bde 0x3f648183dd01fa 0x17be3f581750fd9 0x159c3f982c30b49)) (q (w 0x89c1ee89f10c1a 0xb0c3f9857c8acf 0x15542b3858f00e2 0xc4c213890302a6) (w 0x3f40ac80c709ca 0x32c2ae40fd87ba 0x1f74338415390ea 0xd94507842902a6))))) (q (q (q (q (w 0x128c1ca841f07ba 0x2a5a0a9c2c509ca 0x54c2728717032e 0x109c0b8807910ea) (w 0x3f42518395083e 0x3f648183dd09ca 0x7ec0db836106a9 0x56c0c9803f0fa2)) (q (w 0xfe4fe88bf01ee 0x7ec0a9c74513d5 0xc4e196804503b2 0x1cc1b081bb06a9) (w 0x1540ad8313009a 0x107c0b880790006 0x91c083404d884e 0x1c40adc3cf00ab))) (q (q (w 0xc4e378876d0826 0x5643b3804d0255 0x1344132803f0de2 0x10dc17f8397093e) (w 0x107c0b880790522 0xdfc1ca84271206 0x13941ee80fd0946 0xfc18980c6807f)) (q (w 0xe5c24f84d104ca 0x3f42518395083e 0x1afa01fc4e507ba 0x119c506404d801e) (w 0x133c219848704de 0xc4e2af866f0c1a 0xc4c3268471090d 0xc344c7852c86ab)))) (q (q (q (w 0x18b43038333099e 0x18842e386230c52 0x10a4201831b06aa 0x13740d3838d0d6e) (w 0x109c20f817100f2 0xf741b2839509ca 0x107c2138171009a 0x1361cb84e5072a)) (q (w 0x13408584751211 0x5c403c803f10ba 0xe54252841f084e 0xf7427284a3093e) (w 0x3ea01fc0fd1206 0x42e063804d92e2 0xdfc116842702ae 0x139407e803f072a))) (q (q (w 0x6d436e853086c3 0xe5627282d50362 0x109c268839b04cd 0x136a268c4e50842) (w 0x9641d0852d882e 0x96624e84d104be 0x281c0a88a9d04cd 0x96426283950aaa)) (q (w 0x3f4481829109ca 0x9661b0849d007e 0x17bc06386630e31 0xa9451c4395834a) (w 0xe5440586f302fa 0xc0425982070aaa 0x4bc21f44d1884e 0xf7427284b309a2)))))) (q (q (q (q (q (w 0x96440a80091206 0xd8424e803f01fa 0xc0454b839489a3 0x5c40a6841f0342) (w 0xb820d0c4e5025e 0xb3c1cac9850eba 0x13440d0855505aa 0x127448183dd0966)) (q (w 0xd8412c88150012 0x20220d0c03f01fa 0x14b414c841f87ba 0x1dc0fd88ba8533) (w 0x31a24ec4e50e22 0x127624e84d1922e 0xa6424e81b1152d 0x1e742aa83a10602))) (q (q (w 0x2404981a10a5e 0xd8412c8815000a 0xf7448180fd007e 0x6ec3d7403f8522) (w 0x1394097843d05ea 0x27ac0f681c281fb 0x91c1e78aac8343 0x68452581070386)) (q (w 0x116423184868343 0x1c40d04259865a 0x11ec17d817d1306 0xf7427280c701fa) (w 0x9641ad40fd807e 0x65452441a189ca 0x287c4a0425985f6 0x139412c429989ca)))) (q (q (q (w 0x238402f81a084b3 0x10a407e829904b2 0x13941ee88f1007e 0x139454a894081fb) (w 0xf7427288f109b6 0x136c14b82d88343 0x7a40d08259025e 0x275a0d0c03f07ba)) (q (w 0x5f413582970d7a 0x136c272812f08f6 0x6860d080c7007e 0x216c1ee81b105f5) (w 0xf7407e81a105f6 0x1ecc1a140fd89ca 0x1314508819f03d2 0xa441ee80fd10ba))) (q (q (w 0x65c435895481fb 0x1dc41a1811d0f16 0x1394478819f044e 0x68600782d8833f) (w 0xfc07e869b033e 0x21240d883dd0522 0x2a1416c419f89ca 0x3c0cf83dd03d2)) (q (w 0x8ac25140fd81fa 0x5b43ca419f86fe 0x99c1b1817a83d3 0x4cc09784e5104a) (w 0x1224063417b81fa 0xa4c48a83630457 0x4cc09784e504d6 0x1d7c1cb85188533))))) (q (q (q (q (w 0xfc0a781490342 0x277c3af41a1825e 0x136c0ba817a85b3 0xe5c251852f04b6) (w 0x99a0bdc1a10522 0x6840bd81e90532 0x94095417b81fa 0x13406388dd03b6)) (q (w 0x139437e85550742 0x96134817b0d36 0x17c03a80630181 0x23740ed812b01ee) (w 0x8ac00783dd09ca 0x23a417a809d0aaa 0x1a6c01f82910e82 0x233c133826b02f6))) (q (q (w 0xa7c13482d9004a 0x96133817b001e 0x3da031c2e310d9 0x6d403140418082) (w 0x5ec007802503be 0x44407b805a804b 0x14e02b805300b2 0x14440987790101)) (q (w 0x6c421e81d5064e 0xfc2728053036a 0x28416c800f07ba 0x1bf42aa869b013a) (w 0x96c26d807b02f6 0xa441cb852f0946 0x772028c025017a 0x30402f87110326)))) (q (q (q (w 0x128c2aa80510a62 0xb6401283970dfa 0x960bd80fd09ca 0x14612f83970945) (w 0x14e1e784df0cd1 0x1060dc80410e45 0x1cc2ea86b90b91 0x104088872300be)) (q (w 0x1394085800f02aa 0xa444c1809d0f96 0x940bd869b07ba 0x15e16180788083) (w 0x3c44fc893902b9 0x164c200807900ae 0x1440208771044e 0x139434d817b004a))) (q (q (w 0x2752012c03f07ba 0x102c204831d07e6 0x2403b40418d42 0xb0c4504051800a) (w 0x166465867080af 0x1b3402dc3cf0b1d 0x167203cc07107ba 0x186a03cc07913e2)) (q (w 0x1e403dc60d079e 0x22cc2ce407987ba 0x27613989d48103 0x1f7421682e100a6) (w 0x1994334860d0c6a 0x11941e783d505e2 0xc1413a809c80a7 0x190c1e6889505c2)))))))))) (q (q (q (q (w 0x19c432986830c36 0x107450780530d1a 0x3f401f83dd071a 0x21345074053804a) (w 0x186c427859c813b 0x27433880c18c5e 0x14c50884a507ba 0x279a012c0fd004a)) (q (w 0x18d2029c00f053e 0x284171861d0d56 0x31c1b181df03d2 0x4bc00784e5009a) (w 0x1361ee802501ea 0x1bc43a981bb0aa9 0x76402f8064813b 0xb540da81b10a62))) (q (q (w 0x27402983dd09ca 0x13601280f5009a 0x166a029c6a9099d 0x186433780f1909e) (w 0x1c4c029ca2900a6 0xf7401f80f7894a 0x1340128a110966 0x1ca4041881481fb)) (q (w 0x11c418983650223 0x12341fb81ad0696 0xd520aec48f090e 0x121c0d6815d05de) (w 0x6fc020415d891a 0xc741d7835d0d16 0x121c246834b02ba 0x57654f86068083)))) (q (q (w 0xf3435c8a030d55 0x19a432585d90c26 0x133c49383af07ea 0xc141e6811082f7) (w 0x19bc2af889506ca 0x123c0bd868b0cfe 0x121a088ca271452 0x104228417b899a)) (w 0x5ec36184850766 0x44427284dd05a2 0xf7425284b3071a 0x83))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1581239),(18,9298253512118846021812),(20,122060220809351),(24,6494033124651959435403),(31,8966158075596545646772),(32,2821377784713753372433267207237033887838683257),(38,601709589592075011651299369140),(39,1117019166324744326),(40,9866182799),(41,74961887300267900788441144),(42,119858981978126),(43,138553096364205),(44,1135035763588563019),(45,14630756376),(46,435806883542358030672054009992),(49,864790096045735984),(50,119859250954254),(60,1135029716073758767),(61,138553096323126),(63,133605361377415),(64,138546787049489),(71,12470521474612927873110),(78,76473745663674071601545384),(92,599232500440088165882096926854),(96,1135009372893577307),(97,14362787991),(98,8929066404873044705419),(99,1425454),(103,15089733908563463725062),(111,1825580289944514897476308764278790),(113,9335124487216131956941),(120,1116958684392939575),(121,119859250954395),(122,2072805),(123,74962440756650900461142198),(125,122607827943471),(126,601709589592075011651702046900),(128,409875400349663254),(133,14966775982),(141,91819019944070),(142,94018043199622),(143,98416089710726),(144,124804368777350),(146,264949393987797704904710307866),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(157,194621209362531),(161,10846928735012546469894),(162,10847144907794660253702),(163,10847144912192706764806),(165,788223404620783751),(169,138553096011850),(172,1040455773166362759),(173,119858982264846),(174,9150449853955188408377),(175,1035927981128999046),(192,2170465435547780508135207559380998),(197,10994520702001000833034),(198,14362787926),(199,10994736881380184383498),(207,1094498968694907027),(209,15705227370),(210,1053944578930204810),(217,130304208887976),(240,117269494144196338226946082),(242,14942272563556993163270),(244,100617193595030),(251,136349106503695),(252,1094498968963309715),(257,68727597850731),(267,11289920813158069854226),(268,282270278373146871828672757766),(273,1121529913046163637),(278,837769598330101906),(279,8080642294215360282803),(280,1089973376486105234),(283,13724936103172116332626),(287,968389378673074311),(289,1058442681200550027),(290,9298280542513173004488),(291,119858981978135),(300,4766935776681871868239871544254632),(302,8929224051203585507403),(323,20106601865395866816070293120356728857),(325,138550679928855),(327,136354072313881),(330,136905506693301),(333,136352328261814),(334,8486484158686758821927),(358,16913465567),(363,117660630597718),(365,1004420926887133231),(367,8634058116773456642074),(371,97318390079534),(377,1769969634238857282),(379,7718191139),(381,8670974137219241312424),(382,139104932905173),(385,247614304797877564227935420426),(388,12507189738243388162054),(390,1468229559387766856),(395,8781690634858845749382),(400,30226503135596701259284495),(401,589328374371474593181169139854),(402,123617277223554400574119970),(404,1819518574713471015),(405,1071985915743019023),(407,30226503135596701259284486),(408,284758249370291901884415885346),(410,136905506611381),(412,12175328519691929477130),(423,1071985919098724522),(425,8670987648018593210506),(433,4827792910523117849955081175556268),(437,2332724718724998253256490438705158),(439,1522266157846519826),(440,1522279351986053138),(441,1522279352254488594),(444,1089973924697964658),(449,73148498588877949735952584),(450,8966135553199758000274),(451,599233709365912283561411625098),(453,1103514964244193426),(455,247605539200129040543652315146),(458,1117012567241703580),(466,1908784),(478,4243192539749491818523),(484,869295894964707473),(485,999919527893614667),(489,1117012564825317496),(498,194620672491619),(499,16242262243),(501,15705358563),(502,16242229475),(503,16040878255),(518,1062978719843836079),(520,76171514118675878886400139),(521,1135026965348057115),(522,981886983817371675),(524,842273747645948042),(525,124807925784691),(526,138553096413371),(527,1135029716073849005),(529,1089998668675989575),(537,8121122857),(538,13282196222757367775272),(539,9187550532427432255689),(543,9150657044280012767398),(545,100609676501018),(546,116010826260627),(552,119859250954298),(553,1094477526070321287),(557,125907034923133),(559,138551351279680),(565,68727262240813),(568,4575283480918300835884),(572,139104597393612),(573,9298230999068712468650),(577,131407344877615),(592,16309174453),(597,8929061902373466005673),(598,68727597793333),(599,297140974715023038385618296866),(600,112434676557185976996626482),(602,136905506857129),(605,9298230999063343480966),(608,1139547061408858324),(609,981886983817609243),(616,1425478),(620,136905574121529),(628,14351864145614343323654),(629,806213060897169490),(630,14499438098204019736582),(631,960671696029278924051612762146),(632,14315123789751604543522),(633,14942159955973048975366),(634,15089733908562725388294),(635,15089887040847405711394),(636,136352327729200),(637,118477903405421912725274630),(638,222849156487367541195838472207),(639,2028374673607142817089751238328326),(640,262473513392659557448776220682),(641,3187043),(642,3187015),(643,139104933011640),(646,3350823),(647,3186987),(648,16644751480),(650,3350827),(651,120410953146515),(655,1035908187906162790),(656,32040223973968167777648706),(657,3219787),(658,3691200537),(659,1824012829767303234),(660,1837523628649414722),(661,1089951383434608754),(665,1269782),(667,3187027),(671,37480390162233999063793692),(673,1116972981198831736),(674,102266997989527),(678,4362526745),(679,297137347494716228791800496162),(680,1067475172176052429),(681,1058448728514674830),(682,1026919683100868776),(687,58829979664443),(688,623997044361362731071933178036),(694,1022435325195247754),(704,1135026965348057135),(705,1116994966531817529),(713,1094477526070411414),(720,8634076146022420430995),(721,163425616307353245215308726278),(726,8120705079),(729,138550948094010),(735,15089828501748160110606),(736,136904701305001),(738,819735405792378934),(740,837749804301860922),(742,864771402066083904),(744,963869287847886934),(749,138555109884024),(751,133605831123122),(753,15089887047994768236578),(755,15089828501748159987722),(757,1135006073687965820),(758,517972787932651562),(761,50033618018359),(762,12282405030),(763,102266796662930),(764,1094477525197996179),(765,481939041164943371),(766,8121016368),(767,37783211831877722869923874),(769,8781708650907428143278),(770,139104932520117),(773,2029367053930761338907),(783,14362820666),(802,986391134678147211),(812,1747451636102004802),(834,1751936542890541078),(845,1094498968694874259),(846,30790016974873),(847,119859250954262),(849,6980165667),(850,1116971880478679089),(851,16644882534),(853,6107389974),(854,1117012566838542358),(855,1035947773545725979),(856,824256599686439062),(857,2031830),(858,999919527357014155),(860,6107389966),(861,463901001410535466),(862,4362534959),(864,481917598943272974),(866,8120705072),(867,1094477525801844870),(868,122060489244686),(869,6107389999),(870,3691192334),(871,1139547611231699126),(872,1044962122311065775),(873,86319984803898),(874,963850593868234838),(875,707150362641645626),(876,16711614645),(877,133605361377482),(879,1040432131183337622),(880,136353804632118),(881,1121529910227468455),(882,1121499123901980838),(883,16309330098),(884,8929174493463661822102),(885,824241204979908742),(886,8670811988390934077609),(887,1035891143395270680),(888,1139547611231699122),(889,1094504467595583658),(890,139104933011688),(891,1044962120432017583),(892,1040432130981970062),(893,66527366266918),(895,8781492448984833335435),(896,1035930179346415643),(897,16711983288),(898,130857655943341),(899,247613095872062435605732212742),(900,2170465435548038785068587959926802),(901,481917598876090382),(902,9150639008432972570679),(903,59380809293866),(905,136352328237113),(906,9150639005139001606187),(907,1071985919098314891),(909,120410953179283),(910,4021872150410328367174),(911,76171514204267911373545639),(912,999919527893885075),(913,130853629173902),(914,1058448728514699406),(915,63225878470682),(917,13623943255),(918,122607963136174),(919,7416487435123968778406),(920,1134975280180830263),(921,1094495120404332698),(922,8389484592),(923,599230082330050387363522576534),(924,1139536062601035915),(925,136352328261805),(926,8634112159971199967296),(927,138550680191030),(928,136905574105288),(929,73148793777319922036564137),(930,606225),(931,14351864157160289263626),(932,5838921742),(933,2028404386284037923462673126735878),(934,1135044011537268948),(935,1094477526070542490),(936,120410953392282),(937,139104933011692),(938,1094477526070509718),(939,1094496769940316310),(940,136905573867689),(941,16712106153),(943,1094498968359362743),(944,1135006073687965787),(945,34760565358550211042435099),(946,68726658187338),(948,3959660566),(949,68916704768357243251392650),(950,385050),(951,1058448728716075162),(952,1099011914909311159),(953,7248601161),(954,1071983720074674247),(955,563013182521401386),(956,1171478),(957,15089733922307694616582),(958,8120705077),(959,66527366496326),(961,626471110534501579180253347979),(962,579423041849188874239067209862),(963,1035949974516023496),(964,136904768413865),(967,9187573024584159871148),(968,4362510361),(969,5838921754),(971,14362574973),(972,102258474147866),(973,136904768299175),(975,8781690634856899731625),(976,1121529913046130869),(977,15772475614),(978,481935191867539503),(979,118207566995527),(980,76171514204267911373553831),(981,102816485294234),(982,47832514355250),(983,8781713157805590659276),(984,6912925770),(986,16644980850),(987,180241),(988,213009),(989,1630222),(990,122060220317710),(991,122060219277326),(992,14899929102),(993,35737819283481),(995,8929224051203585507530),(996,8191340741715548717106),(998,819754099772031030),(999,1237018),(1001,134697892724818),(1002,1425423),(1003,1040428282691068039),(1004,14362787863),(1005,37782953577460690936201250),(1006,8389484648),(1007,1139547610627612876),(1008,122060489179163),(1009,122060488138779),(1010,122060489179283),(1011,10402586679),(1014,1040428282691272873),(1015,8929224050653896802502),(1016,15089733908562725429258),(1017,6107144206),(1019,630854),(1020,15089751940554494763026),(1021,8191340772507713200275),(1022,15973703895),(1023,1135012671227568284),(1024,1486246157188956230),(1025,37481164997557534188961858),(1026,8191322725117277823074),(1027,7181451341),(1030,138555110105300),(1031,133053122240658),(1032,8929066404872709161106),(1033,98416425255046),(1034,8966135548799832473746),(1035,50033282596923),(1036,12885893184),(1037,138546787049495),(1038,8929264585249767743689),(1039,134704335314994),(1040,122060488785995),(1041,1116998823010697336),(1042,1094477526137757862),(1043,1515585),(1044,522480784196984851),(1045,8929061901822569136274),(1046,63227757641747),(1047,9335119983616638746824),(1048,1094498968963571890),(1049,73450582456316567458594962),(1050,837768498281513018),(1051,532497),(1052,15369420823),(1053,1040432681274695830),(1054,71939498793112199188775054),(1056,8228072111824878878862),(1057,15369437304),(1058,517946396499173414),(1061,1071983720074961031),(1062,8389558379),(1063,50031738937369),(1064,16913186972),(1065,9335174031210079281335),(1066,6912925710),(1067,385046),(1068,463901001410535438),(1071,8929021365024385925136),(1072,1089970077414260850),(1074,68915892971992665942253714),(1076,73146875099735434166681735),(1077,1121499123834757255),(1078,864790096045736000),(1079,1425473),(1081,981890279064297536),(1082,102816283992218),(1083,1035945574924869696),(1084,1094503917638443174),(1085,1071958427885191337),(1086,16980541613),(1087,71937949244090909535092874),(1089,1139539913509036205),(1090,1058470171944280203),(1091,16912711771),(1092,1099011915781652655),(1093,11878801464),(1094,16644276252),(1095,16644784218),(1096,15503966383),(1098,7181393990),(1099,7181393934),(1100,1094496769671348371),(1101,968374537145409671),(1102,1058470170803527855),(1103,1022418831984132266),(1104,16913219740),(1105,8486321992267675230262),(1106,869295894494945425),(1107,8781690634856295686279),(1108,8781442908838773792903),(1109,1071953480082710663),(1110,9150404801458388541468),(1111,1058467972920877195),(1112,8781704123665549222057),(1113,3691192337),(1114,8191340772506639499410),(1115,517970588104056854),(1116,563008783870550063),(1118,120410953367702),(1121,517972787932479526),(1122,8120705071),(1124,463901001343385614),(1126,601694174053664785226502627466),(1129,15772401839),(1130,136901480063142),(1131,1049465171914449106),(1132,1040432681274704047),(1133,16241279063),(1134,1071953480082833547),(1135,16040943662),(1136,1071984816164249742),(1137,8228076619823022727334),(1138,15571009720),(1139,70730536080009972552138919),(1140,2040037),(1141,102258474147863),(1142,102266795671575),(1143,517972787999858726),(1145,1139547607406141609),(1146,1139547611231699154),(1147,1135033558256771143),(1148,8043338911974282559516),(1149,68726658187355),(1150,101167351849095),(1151,4929100957977402469016370397888576),(1152,481917599077490714),(1154,968375087236817043),(1155,1058470169796796589),(1156,8707921672963121168558),(1157,1117021365884239977),(1159,1116991675178483832),(1160,58830449500202),(1161,71939498851665591682850984),(1162,76171477315281164759933111),(1163,573487),(1164,522480785270988887),(1165,1135043461781430389),(1166,50031470288921),(1167,124806650757288),(1168,8412557571359201657000),(1169,842273747645841542),(1170,544998784011919430),(1171,66528238952504),(1172,1099011914909573335),(1173,9150625516330956480680),(1174,123615100178949695544115210),(1175,999919527357014173),(1176,1116992773615976539),(1177,68916852234211894783967389),(1178,1094477526137757831),(1179,68915671629080378624761991),(1181,8781474434036232544391),(1182,1035949972367917177),(1183,8670987630975357599883),(1185,1040432681274720431),(1186,139103456157864),(1187,136904701313193),(1188,136904701386921),(1189,517946396499173398),(1190,486447588393173007),(1191,1121521114201645228),(1192,98967590600728),(1193,6107389969),(1194,1026919682631098536),(1195,15772401710),(1196,15503646785),(1197,119857236893723),(1199,1139547611231748280),(1200,8486484121854260568154),(1201,1035926881885814886),(1202,8633913996085943459883),(1203,9187482952041386860713),(1204,1071952929722081295),(1205,69520097636370898410143791),(1206,133605361377430),(1207,47832514355238),(1208,532527),(1209,10994736881930342875180),(1211,14942159963120948363279),(1214,66524816007216),(1215,133049028067393),(1216,1450049),(1218,119859653607488),(1219,1837537374155374658),(1220,1824026575273263170),(1221,6863017558368784269427),(1222,10847144907794660253719),(1223,123617129618052973334986786),(1224,8486322008206566809616),(1226,8523413698179507732623),(1227,37783396465951646178148386),(1228,15089733920108671377422),(1229,14351864159359312551942),(1230,14362787866),(1231,1237006),(1232,1135043460170219640),(1233,68726658187306),(1234,32439418675226),(1235,16442695787),(1236,15503966254),(1237,309515235623463847233986035746),(1238,6789226075716680278030),(1239,14362787854),(1240,76169411027718040785748122),(1241,4827792911429812183138106617438374),(1242,517972787932512298),(1243,792729753094307879),(1244,100616656707630),(1245,76473745605127274969366697),(1246,1121499123834839191),(1247,1425430),(1248,5838659598),(1249,105558955261999),(1250,3691102215),(1251,138552827412601),(1252,58827831918639),(1253,950361788171845811),(1254,282281160218219465731658104847),(1255,136897587142721),(1256,1010191112391569780620843827210),(1258,36271464324604971379605528),(1260,5838856217),(1261,8781474434036165386382),(1262,1022419930287661190),(1264,15369650290),(1265,9150404794861318774800),(1266,828762946549137542),(1267,8412544060560386654376),(1268,119859653353536),(1269,138553096011792),(1270,8412557569709195894923),(1271,1837523628380930077),(1272,3691372569),(1273,58827831894042),(1274,6752183906659150979086),(1275,981902378725490711),(1277,842269349062525062),(1279,837769592356388891),(1280,102258474147854),(1282,76473745663674068514472104),(1284,56631426211878),(1285,74960116241692341310070841),(1287,138554170359914),(1288,9003105606937009897652),(1289,864759304283488283),(1290,120410617364555),(1291,120410080493651),(1292,16913465468),(1293,9187573050975391776947),(1294,1026919682966642856),(1296,4243233079294842822703),(1297,3959660558),(1298,64986515114354248252702858),(1301,1139547058119966840),(1302,100617462104214),(1303,133048558084119),(1304,1117012566838542363),(1305,1071953479747092526),(1307,136347495620631),(1308,16644522042),(1309,282270278373146871828672798730),(1310,136351522848936),(1311,16644825178),(1312,138553431654486),(1313,138555109376120),(1315,16913186940),(1317,1121502421430018193),(1318,1035947775424675854),(1319,15435874391),(1322,981890832914423898),(1323,1837523628649365529),(1324,123615100178949695544049670),(1325,2535548810227415755466672986767366),(1326,1053964373293940875),(1327,8929061901823307538601),(1328,133055269191703),(1329,133048557821975),(1330,136352328261800),(1331,105558955261975),(1333,999919526350086291),(1334,105562780467215),(1335,64986847178252377344000064),(1336,8781690634857772146863),(1337,63225878470685),(1338,517963990765748250),(1339,16712106165),(1340,16980582581),(1341,9150638968851158327395),(1343,15772401679),(1344,517946396431925270),(1345,1058448727910498350),(1347,7181254691),(1348,1089987120515678387),(1349,71939498824637946537509021),(1350,70730204047590304023756826),(1351,119859653066808),(1352,8486367031561879601216),(1353,1837523629387644994),(1356,1117024111509758086),(1360,517946396431958042),(1362,102158438020456770957393938),(1363,4362477609),(1364,136123914217843328727649065152279419633670),(1365,1089956879381520411)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540917,get4 s2540917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10433782d11261 0x2844259803f01fa 0x1061ee8025009a 0x13651f83d11119) (w 0x284207ec02505a2 0xfc1ee80fd01ee 0x17c0508840807f 0x1b2c35c86ab018e)) (q (w 0x11d417d8a3f1472 0x3de27283dd0f5e 0x2f424d823f1081 0xcfc17d81291136) (w 0x138c22c89090362 0x1a6c07b834f08e6 0xf740128041007e 0x23cc04e403f89ca))) (q (q (w 0x9407a803f0d9e 0x12cc3ad809c807f 0x1622020c02501ea 0x1c4c17086090d3a) (w 0x1043b8849f040e 0x276012803f057a 0x190207bc3dd0729 0x1c4c17080fd9032)) (q (w 0x5ee01282bd0223 0x1d520c9c041007e 0x27424d81930d62 0x5ea04ec03f072e) (w 0x274020803f0ebe 0x2741628a3c813b 0x96012803f0082 0x15a01fc33302a5)))) (q (q (q (w 0x9448f83dd128a 0x9420f891e8083 0x27601f8a0e80af 0x215a0a9c3e904b1) (w 0x2804303417b848e 0xb3c02b41938d72 0x1d4a02bc025123e 0x20dc4f541a18376)) (q (w 0x18d401f863c8373 0x6e60fd803f8372 0x1d120dfc26d0bc5 0x6e44f5845d065a) (w 0x247c1fd8a1d036e 0xfe0a9803e8457 0x163a115c4e50456 0x27402a423f8d9a))) (q (q (w 0x1ae40bd409d80e2 0xfa404e425992d6 0x8ac063807104b2 0x15c020802507ba) (w 0x1c40c9817a813b 0x96602083dd0457 0x77c12c803f018d 0x15c01283dd013a)) (q (w 0x27602c835a807f 0x247c0fd815302b6 0x56e1ee8025007e 0x153412cc3cf0c19) (w 0x1a4a12dc9e900b6 0x5f412d86711222 0x13940ad805f03b2 0x7ec0a9805707c2))))) (q (q (q (q (w 0x941ee803f123e 0x54e11580c6807f 0xfe02083dd007e 0x11d427184a500a5) (w 0x14e0d083dd07d6 0x18b4337884f0c31 0x2a9c092415b8766 0x161c2cd897d01ba)) (q (w 0x163c2c2857f0b16 0x56c2cb85910b12 0x684389805307d2 0x15c01f8025123e) (w 0x1a7a01fc3dd0082 0x99405083dd05aa 0x68439d887d0932 0xb8c0ef832a80a7))) (q (q (w 0x16242c785870d72 0x26041e7864282b7 0xcac173856e8457 0x96e08287b900e2) (w 0x144c28d821712e5 0x29427484f303c2 0x13940ef832b020e 0x35406c8441034e)) (q (w 0x18d412d82e30f22 0x174c32386650c42 0x8ac19541e189ca 0x7842d984e50d72) (w 0x924272848f02b6 0x56e1f583dd00a6 0x55c0dc882711c5 0xf3c31a886f07ba)))) (q (q (q (w 0x2720f0c3e907ba 0x55c0dc81db00be 0x13940f08581018e 0x14c0ad83e907ba) (w 0x247c0208057007e 0x23340ea403f804a 0x5244ed856d04d2 0xfc0ff802509ca)) (q (w 0x7fc27288a88083 0xe84397831880a7 0x267c0ff80530536 0x76c227805f0ea6) (w 0x1041f484e503aa 0x94029812906fe 0x15e01f81ff0486 0x5c40b7895f0221))) (q (q (w 0x7fc121804100ae 0x27742fc4057807e 0x1ae402a409d8336 0x1540c9862080ab) (w 0x4bc16e809d07ba 0x9402981290082 0x15c01f81ff0486 0x4bc37182cc8083)) (q (w 0x17202ac03f02de 0x1540ed405d821e 0x7fc272804100be 0x20ba020c057007e) (w 0x12cc3a984b50eb2 0x15601f802507f6 0xb8c0fa89e305c1 0x15ac50987b880af)))))) (q (q (q (q (q (w 0x15426e80570c6a 0x190a02bc04107ba 0x2042bd409d93d2 0x8fa040c041079e) (w 0x1ec040856f00ce 0x15e02083dd00ae 0x52437681731049 0x98c0ba8a1a8103)) (q (w 0x524097894f12ce 0x15e41d985628223 0x28e41ee888f12a6 0xfc02b80810222) (w 0x3f2020c041004a 0x1e402a87130d7a 0x160a02bc041018e 0x9ac4d682270d96))) (q (q (w 0x1c40f5888f0d7a 0x31c02b80fb07ba 0x1e3a020c0550082 0x944a7875b0932) (w 0x104166803f025e 0xd8c396404180ae 0x13940f4875504ce 0xfac0a8812f07f6)) (q (w 0x15601f80250082 0x10940ba88dd0215 0x54402a839b0ada 0x1041f5803f09ca) (w 0x6f40a98055804a 0x1b342c4405787ba 0x1624427861c80f3 0x492040c6090c6a)))) (q (q (q (w 0x15fc2c5859701ba 0x15342c385910b1e 0x18641d9858481f7 0x251c0b0808101f6) (w 0x139402b80c71162 0x1041f5803f07ba 0xb3202bc055004a 0x13602b804d058e)) (q (w 0x1824040c0a70b11 0x32c08240fb820e 0x17c21c86f51362 0x13940a689470646) (w 0x1d6c24c805707f6 0x13401f804107d6 0xf3c369410b804a 0xa8408582e10c6a))) (q (q (w 0x15c4a383dd04d6 0x1041f5803f009a 0x25c407d4041804a 0x1c402a8041018e) (w 0xb82020c041018e 0x239c4d9404d8e26 0x15609784e507d6 0x1a7c04f80a10135)) (q (w 0x113c27184990972 0xdfc032805f03b2 0x3cc12180530252 0x139417482d1021a) (w 0x9415e81fd07ba 0x192029c03f0082 0x5bc0ed805f05a2 0x13940fe82bd00a6))))) (q (q (q (q (w 0x14e020803f07ba 0x10406382d105b5 0x14e02082bd00a6 0x15202bc2bd0081) (w 0x14c02b815303fa 0x3c01f802507ba 0x1b8c0ed40258082 0x41c063805f03fa)) (q (w 0x3c123812f02f6 0x14e2c7828f052e 0x1674427841d0c5d 0x139402983cf0c36) (w 0x94020800f07ba 0xfe53c8025807e 0x94c08380db1475 0x106053884f0206))) (q (q (w 0x1a62029c2950049 0x9e402040559456 0x194c3388233091e 0x154165861b0b3a) (w 0x9409883dd00a6 0xadc164869e8083 0x14e30c859b014e 0xa5402983b300b5)) (q (w 0x106020802507ba 0xfc450405381ee 0x163a01fc3dd00a6 0x14e30686350a9a) (w 0x15601282bf007d 0x15402bc3cf0181 0xfe012803f05a6 0xfc1ee804100a5)))) (q (q (q (w 0x87c1cb8a2c807f 0x94250803f004a 0x11640d98460804b 0xed413f8286807f) (w 0x18c4236846f0b12 0x184c05585948083 0xb5c007818c80a7 0x24409084a280ab)) (q (w 0xd041cf83c51026 0x9436d837b0052 0xd24176852080b7 0xc7c4c3406586b2) (w 0xec0d485008137 0x190204fc2a7054a 0x2492055c63b0bfa 0x256c26140c1860e))) (q (q (w 0x3de259875a81e7 0x139402f80711465 0x163c139863481f7 0x4364ff860c8217) (w 0x2812088c8e1018d 0x17c088412581ee 0x446272810710ae 0x19a2094c9c30c65)) (q (w 0x19bc33586550182 0x169400785a88183 0x27ba0a8c279050a 0x9444c4153874e) (w 0x5460a8857c82b7 0x28120bdc31d0a51 0x141c07b88e90482 0x18a41f1862681ef))))))) (q (q (q (q (q (q (w 0x6ce45186148327 0x63a0dcc1850d75 0x68407b418f8a26 0x6861b3881681ef) (w 0x199433d89190cad 0x21a20f0c3f907e6 0x2542c941fd800a 0x89c3af8385012e)) (q (w 0x10840bb843e812f 0x9f414185fe842f 0x23c42683e48457 0x19642a38537124e) (w 0x5441d483af1312 0x16ac2d8888707aa 0x23e2dd84a709ba 0x27320a8c90708f5))) (q (q (w 0x8fe0c286c10d76 0x140c4bb88c90275 0x78c0f384f1024e 0x8fe0c288b9047e) (w 0x17da120c02509cd 0x12cc47a849f06fe 0x96e1e885b68487 0x97e1bd80251169)) (q (w 0xd72131c48114e1 0x72e02f81cb0846 0x45408c89110bb9 0xdec2af866e84cb) (w 0x1a44012839f06ca 0x1c22134c1030142 0xb84106821502d2 0x9a434a82a705c6)))) (q (q (q (w 0x190433f86510bca 0xf1210ac691001e 0x32c06e866f06f6 0x19b210ac215004a) (w 0x11fc0a8426987a2 0x298c42b41518336 0x9fe300800f0c2e 0x1802141c2e30c7d)) (q (w 0x9fe13f863f12e2 0xd6a143c3cd14ad 0x2241df428f9042 0x9fa148c0d70206) (w 0x26f4027429591a6 0xa662408811056a 0x77c14dc2e310bd 0x1edc2bb86ff053f))) (q (q (w 0x14cc14c827f0142 0x9fc00180090332 0x106440742998142 0x40c06582b50126) (w 0xf3c33642c98142 0xb3614c852b14d6 0x16e406987210cd9 0x40c1668697058e)) (q (w 0xa64050852b012a 0x77c15e8282812b 0xa0e13f80951156 0x196409d83051129) (w 0xeec2748547089a 0x19b406b83cd03ca 0x1a3c33d864f0bc2 0xcb4232844a8277))))) (q (q (q (q (w 0x4ec14183c70d2e 0x40c08380cb006a 0x1a3c05080950022 0x25614c82c902fa) (w 0xd141a8834d00f9 0x7c09d83c700fb 0x1bc08180350196 0x2843db8577020e)) (q (w 0x14ac535813a83cb 0x41c01a806f03ca 0x2540e481d10206 0x28413f82c902fa) (w 0x842a940958532 0x2443b74021804e 0x254010852b1026 0x402013c27f0532))) (q (q (w 0x18aa04ac369015e 0xf3c1bc41018552 0xf7433682690b72 0x40409dc10314c2) (w 0x28bc081410182fa 0x1ee414f80fa83cb 0x9fc1ee866d0d72 0x40609d862b0202)) (q (w 0x40608081e50cbd 0x18fc00788b30c2d 0xa6c0ef82e30b32 0x197a09dc27f03be) (w 0xf3c33683dd11b6 0x2aac31541e58d2e 0x79416082d304d3 0x153430b42838202)))) (q (q (q (w 0x4ec2cc827f12ce 0x1a5209dc28310c2 0x9a209dc13b12fe 0x4ec31f82bd05a2) (w 0x18aa09dc1e50202 0x34c06e85b91516 0x1a22069c27f0cfa 0x2dc30b815710aa)) (q (w 0x34c33683dd0cbe 0x6c402f81d5020e 0x139413f8723036a 0x34e09d812f0202) (w 0x13d2080c23b0dbd 0x225c035806f0522 0x1a3c44a817b0666 0xf3433d864f0bc2))) (q (q (w 0x4ee0698294825f 0x296452b412f825e 0xc7c38e877282f7 0x1bc081817b13aa) (w 0xcb419b83c70196 0xc041ac835d0fee 0x34c33d864f0bc2 0x1a24263812f0cda)) (q (w 0x201c202848683cb 0x1962134c4670fee 0x193c2f0831d0d0a 0x9c31580a10cf6) (w 0x14cc1e3402781a6 0x2840138359065a 0x9a432f81e50746 0x19b427384810d12)))))) (q (q (q (q (q (w 0x34c347827f025e 0xe3412e87b0804f 0x120434482fd004e 0x19b4069827f09ce) (w 0x134a013c7b5025e 0x1a5c3ee8429134e 0x4ec3da868f004e 0x5540ab893c804f)) (q (w 0x250c0da889e81a7 0x4be240815703aa 0x18e40b981b51241 0x66c0ab848103aa) (w 0x1edc2b5413b801e 0x23f405089e500e6 0x154c112813b1076 0x173209dc00f02ae))) (q (q (w 0x4bc048893b0e2e 0x66c09d86df0ede 0x72a097c481001e 0x1de437c413b8852) (w 0x26520e5c6df0142 0xeb432087a3129e 0x250c007863302ae 0x16240ab8a25032a)) (q (w 0x79600781cb033a 0xa3412ec3ad0c81 0x7940ed817312aa 0x67451286330b12) (w 0x55c31c81cb032a 0x72e4a1800f0902 0x4ee0ef813b0919 0x240ca887f03aa)))) (q (q (q (w 0x23542e0823110da 0x12040ab83ad0c82 0x3c09786330396 0x2600785f10b12) (w 0x754453817711fd 0x12040ab800f11b2 0x21b40db86f283cb 0x87c0f28175143a)) (q (w 0x3c31c887907d2 0x1be20dbc1cb02ae 0x20aa09dc1b70276 0x67450e821d14de) (w 0x3c31c8a5f0276 0x6dc0e5812f02ae 0xaac1de835e8277 0x1bdc45e83010c6a))) (q (q (w 0x15543cf817707c2 0x5f40ca805f0dd2 0x7540ed85450476 0x9c004813b11b2) (w 0x18740e58207036e 0x12040ab8639025e 0x21ca004c00f0be2 0x55c18b835f0a2e)) (q (w 0xc04004863d0902 0x17c00785f104c6 0x241f384811096 0x694095800f0be2) (w 0x241f380431096 0x10e00785f10902 0x3c2f8815711a9 0x10c0ed8a1d087e))))) (q (q (q (q (w 0x12040ab86390e86 0x3c2f8800907ce 0x120410b4043855a 0x241f380431286) (w 0x4be00785f102ae 0xa3450e877903b5 0x1b7c05081570c72 0xf9c02189430f3e)) (q (w 0x3c2f884810012 0x17c1ae4043825e 0x98c18080430df2 0x3c00485f107ce) (w 0x114c0d883628087 0x18e40ea88dd0b9a 0x242f8848102ae 0x1bda097c00f0086))) (q (q (w 0x77c1d2813b8f76 0x6920bbc00f0be2 0x4bc2e6813508a6 0x12040bb81d511ba) (w 0x55c02180510012 0x4ea004c00f0be2 0x1be40d7820502ea 0x12040ab800903b6)) (q (w 0x3c536800f0be2 0x21b40ab85f48013 0x3c2f881fb03fe 0x3c532412f8012) (w 0x4ec0d8894e8277 0x8a4512831711b2 0x75446e80430b9a 0x4bc3eb848102ae)))) (q (q (q (w 0x4ee00785f10012 0x162409d829304b9 0x17341148a250c66 0x23640ea88dd0fae) (w 0x12040218009025e 0x2600785f102ae 0x702097c32d0ec5 0x23ea09dc8ef090a)) (q (w 0x1efc3db417787c6 0x22c24b406780ce 0x6961e68658832b 0x844104820f047d) (w 0x20c401341af9392 0x6de25180268363 0x26420e0c00f11d9 0x72e0e381c303da))) (q (q (w 0x243a0f2c7031375 0x86c4cf81e9036a 0x219427c41e980be 0xad42fc81d503be) (w 0x13ba0f6c6810f56 0x1d1c17182e103de 0xcc2f2867f0ca2 0x15e430c87b702c2)) (q (w 0xc0af816d0dfe 0x26820f7c1ed0e9e 0x1edc05b86610e66 0x7bc32082bb057a) (w 0x76437f80450af2 0x18640f6815f02da 0x19ba0b6c0030e9e 0xf120ecc691112e)))))))) (q (q (q (q (q (q (q (w 0x13a40d241ed845e 0x76444a806f060a 0x1a2c2f2867f0ca2 0x19bc34883330522) (w 0x144427281ed08fe 0xcc3a787ab056a 0x7dc083416d82da 0x19020f6c8230296)) (q (w 0x29c0f681ef809a 0x1a920f6c6190b36 0x7de0ef81d300ea 0x5b4363874f03d9) (w 0x7dc171416d856a 0x203c007864102aa 0x7ba0f6c00502da 0x8940bb8699057a))) (q (q (w 0x9c34581ed0a86 0x28fc1e241ef82da 0x26434881ef0cde 0x19820f7c1ed0a86) (w 0x17c1af83070e36 0xcb40dd890f0e4a 0x7bc44e8353081a 0x8840b683ed0d16)) (q (w 0x1a420f7c1ed0a86 0x19bc34c817702a2 0x168c03787f283ef 0x125c22381ab06da) (w 0x1a441f183331222 0x1ce42dd8149127e 0x194433781f7058e 0xfb40de82a10d02)))) (q (q (q (w 0x9c10380c50066 0x7de0f7816d0d16 0x52454c898111b9 0x3c32086810e72) (w 0x1a6450a8764840b 0xf8c24b8365040a 0x3140fb88850d22 0x1a2c10381ed03de)) (q (w 0xad40b683ed004e 0x1eac162890e82db 0x7be16183d283db 0x11fc3928723121d) (w 0x19820fbc19b0f56 0x2a2445e82058e92 0x8c0ab88130c32 0x7bc02281d50de6))) (q (q (w 0x1a6438281b50376 0x5b423f81ed121e 0x17c0cd82b50f56 0x20ec407402383ee) (w 0xad403b80510042 0x21e423f887b03ee 0x1fb40ff814d02ea 0x860cd802302da)) (q (w 0x21e401081e90189 0x8c3f6814d02ea 0x66c0b682b503ee 0x32c02f81048043) (w 0xdf410240218042 0x812011c00f0c32 0x186401183c507ba 0x41a011c0eb001e))))) (q (q (q (q (w 0x17c1ee8661146e 0x9ac1308618808b 0xad40e682e10e92 0x29ac1be80990cc2) (w 0x8c3208045078a 0x150a011c05f01d6 0x1ee2022c07500e6 0x17c1ee835b0fc6)) (q (w 0x14601180450af2 0x1142bc8a370f6d 0x8e02886610046 0x8c010805f03b1) (w 0x8e2fc80268043 0x18f2022c15b004d 0x54a028c6430406 0x20f2039c06f019e))) (q (q (w 0x1de27281ff03f6 0x27a04ac0d70129 0x2660b4821104da 0x9a0adc37b004d) (w 0xfa40134175896e 0x73624783e68377 0x9a0eac48f0711 0xe0401341d986ee)) (q (w 0x7b6113802683d3 0x1d320f7c48f07d9 0x1d5401341f7891e 0x82624784c0840b) (w 0x9a107c48f0fdd 0x123c40e42178bbe 0x87624787c68437 0x9a10fc335004d)))) (q (q (q (w 0x214c01342219066 0x89e2478244844b 0x312111c223004d 0x123c3d440c5891e) (w 0x8be37880268453 0x9a118c889004d 0x1fc013423b922a 0x8fe494802680ff)) (q (w 0x9a122c48f1235 0x1dc4013425d926a 0x98e40a802684c3 0x9a134c96d004d) (w 0x123c38f427f8f42 0xa5624785608507 0x12aa14cc48f0e6d 0x7e4013429b891e))) (q (q (w 0xa7e24786e883f3 0x9a05cc48f0171 0x123c3a142ab8f06 0xb3636d80268593) (w 0xe1a167c74f004d 0x123c1c142d7891e 0xb6e47a802685b3 0x9a173c48f1021)) (q (w 0x1b9c01342e988a6 0xbc6247838a85df 0x9a092c125004d 0x94013405b80b6) (w 0x67e0cf8026804b 0x9a120c241004d 0x97c01342438486 0x85610a802684bf)))))) (q (q (q (q (q (w 0x7f20f0c48f03c1 0x3dc01341fd891e 0xbd63ab802681ef 0x9a17dc48f1511) (w 0x123c0214027812e 0x18ec2f686348087 0xc4e0ad83c4812f 0x2a18bc4a7099d)) (q (w 0x11220fdc1ff03f6 0x258422441ff87c6 0xd942af43238e1e 0xcae21588ee864f) (w 0x18a43138a210c0d 0x18f45108608866b 0x844480433f8c76 0xd0e3ec88568683))) (q (q (w 0xe720aec15d05c1 0xd9c24a434587ba 0x94c4c68250869b 0x6c40498268869f) (w 0x24417a42218442 0xf14024807f0b8a 0x1260ad8025059a 0x238441e42cd8fb2)) (q (w 0xd561d3832e86a3 0xd621afc0a113e9 0x9ac4214361865a 0xbbc4e589e086c7) (w 0x4cc03143698272 0x7f2031c1370272 0xdde027836d817a 0xde61fe83fb0da2)))) (q (q (q (w 0x18e06381eb00c5 0x4cc09b80f50ec1 0xa541bc437b8272 0x25c417080c704d6) (w 0x199c1ee80f510da 0x4e4099813706f6 0xb842d68362852b 0x4dc43682950c22)) (q (w 0x261a14ac1390266 0xfc423283250ee6 0x4cc43686490bae 0xfa1b1c1370272) (w 0xd8c33c847f0e56 0xfec4b882e3018e 0x4cc07a85eb10da 0x174401fc139026e))) (q (q (w 0x4dc0998963052a 0x11f430142958272 0x282a1b1c29507f6 0x1004128826b09aa) (w 0x4e409b813310da 0xff423e8421027a 0x1844108861107f6 0xff41fd83630da2)) (q (w 0x9421b1c2950c4a 0x184409e821109b2 0xfec24086d10842 0x1a0414a83fd0802) (w 0x18941b186790406 0x4dc09980f50bd6 0x4cc43680630272 0x258a031c1370272))))) (q (q (q (q (w 0x272406386d1007e 0xda417785d1040e 0xfec1e78667047e 0x3d42f583fd0802) (w 0x189409b81390266 0x11fc437403f80c6 0x81c152817d08f6 0x18c01f867905de)) (q (w 0x4cc43680f507f6 0xfe31281370272 0x1cd43ee83250135 0x21b432485d707e2) (w 0x17ac09b81390266 0xfec206867901ea 0x4dc09c813307fe 0x4cc436886f007e))) (q (q (w 0x116c01fc1370272 0x4dc09980f50bd6 0x11ac4d540638272 0x1a0412284ad0862) (w 0x5ac32485d707e2 0x18c1b484870e6a 0x17ac232803f001e 0x4e409b813301ea)) (q (w 0x9ac41c894a8137 0x1894308809b0e06 0xfc007806306d2 0x13343ed84868137) (w 0x184432485d704de 0x4cc09c81370bd6 0xda407a82450866 0xebc01f800f00c6)))) (q (q (q (w 0x1082099c8e90d02 0x211433a813d08fa 0x1a041228133124e 0xda404d867911d2) (w 0xff41fd80630c4a 0x3d401f800f0c22 0x18e4e38698807f 0x42204dc3a90c81)) (q (w 0xfc17f40f580e2 0x4de01f876a8267 0x2a006c03f0019 0xfc003400b807e) (w 0x4e601f8554800f 0x24820b5c03f10c9 0xfc49b423f807e 0x9be01f8912848b))) (q (q (w 0x279a14ac03f12a9 0xfc39c42ef807e 0xd8e01f89ec85ff 0x24ca1b4c03f1079) (w 0xfc50e4379807e 0x49601f812486f7 0xaaa03bc03f00ed 0xfc0fd42ab807e)) (q (w 0xfe01f835083f7 0xdca120c2410319 0xc1c1c9808d0612 0x41c081803500de) (w 0xb8425782e2811b 0x9143724309909a 0xb8a09ac135051a 0xd6204cc2e10132))))))) (q (q (q (q (q (q (w 0x8ea122c2ed05d6 0x4dc1e2423b913e 0x25a408341378676 0x21ac14a42eb85ca) (w 0x36c08242ed826a 0x28c49640db80d6 0x35c3f8433b848a 0x36c19d8103020e)) (q (w 0x172c31b8589050e 0x1eac03b4351848a 0x113207dc05f01f6 0x1a1b9c4410e7a) (w 0x941ef437f90d6 0x81405080f48703 0x1c11d814f018e 0x1baa07ac25d06fe))) (q (q (w 0x39407080cb0f9e 0xb1c15f82c301ea 0x1e9c24b40e18196 0x14942ce40e5880e) (w 0x53e1ba813281eb 0x3be1e387e501dd 0x57e2a9872502bd 0x1c9439187ab06d1)) (q (w 0x76a102c47f0336 0x943d1423b8f36 0x4d609a837e804b 0x44c08c8a090bb1) (w 0x69418e889484bb 0x5c43724369848a 0xc0a0b8c2930f12 0x32c1024303848a)))) (q (q (q (w 0x8163a4879300be 0x1fda003c2c1000d 0x142c5498145060e 0x36403784f309ea) (w 0x91442b8103020e 0x606122818086ff 0x13ca000c2450001 0x91427a4383848a)) (q (w 0xe1e12285e6870b 0x14fa1c4c2451005 0x914293438b848a 0xe5e1228658872b) (w 0xbca1cdc2450a51 0x91427442f3848a 0xe9612284ec8743 0xcc21d6c2450ff1))) (q (q (w 0x9143bd4331848a 0xef612285a2876b 0x261a067c245019d 0x9144e843bf848a) (w 0xf9e122874687a7 0x266a1f4c2450e95 0x91423843ed848a 0xfee12289ee87e3)) (q (w 0x86206fc24501bd 0x9142df4219848a 0xffe12284fc87fb 0x296a200c24514ad) (w 0x9143844405848a 0x10361228aa88817 0x275220cc2451331 0x914549441d848a))))) (q (q (q (q (w 0x54e1228152883f 0xa1a115c2450455 0x9144cb4287848a 0x6be12281ae8843) (w 0x5ea0d2c2450349 0x914039417b848a 0x236122808c80e7 0x30a070c0e1059d)) (q (w 0x3e420a40c3801e 0xb3e1ee8312848b 0x10563fb83a70715 0xef2211c19f0441) (w 0x244422381ab8356 0x32c3b644258666 0x10ce3fb841e8863 0x2c60588391075a))) (q (q (w 0x22dc183882d07fd 0x10f619b85fa8873 0x50e0a182f30a11 0x20ea09dc13b03fd) (w 0xf9c0d241018202 0x17a434180db075e 0x178c1cd443f879e 0xd8e15f83628893)) (q (w 0x183c227c385050d 0x27c405280a30b86 0xe12052c0db10ae 0x41c081806f01ae) (w 0x170c30782870676 0x1594227445381b6 0x8041e444598ae2 0x1bc1a880d708b2)))) (q (q (q (w 0x22cc36682730206 0x2940638453014e 0x2952139c26b01b6 0x1edc085856f114a) (w 0x9ac13982470c1a 0x4c44a4822884e7 0x80413782bd03b6 0x31c02f856f0cde)) (q (w 0x1edc34f82790216 0x91c3068857020e 0x35c227410b84d6 0x40c03785b10b3e) (w 0x114c05386cd123a 0x1394139810b01b6 0x116410083508217 0x4f410981db05d6))) (q (q (w 0x954129805f00de 0x31c05388b30d9a 0x29606d80a508a6 0x76c17582010c69) (w 0x31c02f856f027a 0x215c08387b704aa 0x42c05282470c1a 0x3c54740a589ca)) (q (w 0x19c41d883be8217 0xe1433285af05a6 0x1bc1ee85d300d6 0x9140cc80fa8263) (w 0xbbc482811b0262 0x19941c18127034e 0x15bc4ed80cb0ba6 0x9ec135805f0f6e)))))) (q (q (q (q (q (w 0x1ac037810b0502 0x18d42728103020e 0x215c0638155001e 0x3ee1ee8381014a) (w 0x46c2d783630c41 0x3ec04180cd01aa 0x15bc4ed810302aa 0x31c083805f0f6e)) (q (w 0xe0405284e510ae 0x23544c540cd87ba 0xa1433780cd0dca 0x3c31a810b04d6) (w 0x3361ee8381014a 0xb8207dc34906b5 0x29400786350192 0x29606683dd0702))) (q (q (w 0x40c03780d70741 0x32606d833b020e 0x46409183cf0961 0xe5c2ac80c9022e) (w 0xecc1e68287072a 0xfdc24340cd8762 0x294066810b87ea 0x2542052c3dd0702)) (q (w 0x5c447940cd85aa 0xf442be80cd0247 0x163c1e7859d0c0a 0x1872066c0a507ba) (w 0x249a098c63501ba 0x1b142f184a904fa 0x15fc2c885950736 0x166c2c783af079a)))) (q (q (q (w 0x16241ee838112b2 0x33605280cd001e 0x254403b803f0475 0xebc2cd82d514f2) (w 0x31c02f8563072e 0x1db408287b907ce 0x15fc2c884e50206 0xf442be80db079a)) (q (w 0xc741d081a4807f 0xeec1ac835b002e 0x167401f807781ae 0x16442bf80db079e) (w 0x1da01fc5850b1e 0xe9427d407781b6 0x1ae4355806f01af 0xf9c1cb41a781b6))) (q (q (w 0x33401f423b81b6 0x16f201fc3dd014a 0xcf41e3408f811e 0x7740b9837a814b) (w 0xb4c00540cd83b6 0x74c063417385aa 0x9ce13584da84df 0x9e635583cd0475)) (q (w 0xf3403b823b0205 0x19dc2ee83af0503 0xb4e1c2841e850b 0x2fc001801f00f9) (w 0xdf41ac83010746 0x8041e383c5065a 0x40c02f85750196 0x185405386cd1166))))) (q (q (q (q (w 0x7e2cb81a3001e 0x68a03ec06f0769 0x69200fc01f07ba 0x19dc2ee82870192) (w 0x7c2cb83b10cd6 0x2fe01f84e6803f 0x165c00789f10c29 0x18f200fc01f018e)) (q (w 0x230a064c01f05c2 0x11320d1c015002e 0x1b620d2c03b007a 0xfc0c68201851a) (w 0xb5616a857c851b 0xbae05783910759 0xbac1fe80730205 0x15fc2c882d507f6))) (q (q (w 0xfc2c68a47074e 0x23940b780cc80e7 0x41c08880c700be 0x44601f84e510ae) (w 0x1cc4a881230fb2 0xfc52386b3097e 0x29e443e895080e7 0x1acc52380730eb6)) (q (w 0xfc1ef4073807e 0x5be20889228247 0xefc06c807d070d 0x164400785890886) (w 0xb5601f858d0afe 0x95c06a816506fd 0x1f6410887931296 0x15fc2c882d50b0a)))) (q (q (q (w 0x1b9216ac03f0b1a 0x8a62e082930452 0x215c177c191018d 0xefc2be82eb06f2) (w 0x804114895107b2 0x187c26e857f0b22 0xe9c039812305aa 0x8a601f86b30b1a)) (q (w 0x214415f811112a1 0x215c02f80c70e46 0x8a42c287d90e92 0xe9c27282d50c3e) (w 0x1cc26e803f0b1a 0xbac29b8aa48453 0xf541df83970606 0x162422180d901aa))) (q (q (w 0xe9c2bf8591001e 0x48c1dc80730b1a 0xafe2c3803f0452 0x41c03783b5077d) (w 0x161c15f87d90206 0x16341d3857f0b22 0x1e5a15fc03f00e6 0x7b401f887501d2)) (q (w 0xb540b8895085ab 0x1acc0918073043e 0x87e15f8229007e 0x1e5a0bac17514ed) (w 0xafc0ba89510586 0x1cc01f86b30452 0x87c3ec81750222 0x1ce114803f0d66))))))))) (q (q (q (q (q (q (q (q (w 0xa342e882c5148d 0xeac0c6805502e2 0x44601f86b300e6 0x21d407580ed0255) (w 0x28c202416f82de 0x31c42b80710eda 0x4452083790322 0x48c08884dd02de)) (q (w 0x195c14681710ba2 0xec40c680550b9e 0x1cc01f86b30756 0x174c0468668807f) (w 0x28e046868a80e7 0x142a088c205018d 0x5be0a281238706 0xe9403580d90211))) (q (q (w 0x95c13b81450a12 0x24aa084c2111296 0x2dc54041458592 0xc1c3fb833082e3) (w 0x9741d4868b02eb 0x664076816c8323 0x1fdc1b542058a86 0x19fc183806f0726)) (q (w 0xd41d383a90bca 0x10ca01ac1070206 0x28dc01a421f85d6 0xfd41cb40358752) (w 0xf8c03784070742 0x1fdc416833710aa 0x97418387b102ea 0x186c2f9862e8453)))) (q (q (q (w 0x25c404c42778ce2 0x45408981c6851b 0xafe3c98a8c838f 0xb32161c0cd1075) (w 0x179405142c9816e 0xbac20f40a38752 0x55c08082c2859b 0x16941e8860c8203)) (q (w 0x28402f81008587 0xda2080c103020a 0x186434882d587ce 0xe7a181c0db0cfe) (w 0xc9e01f8615064e 0x176c1e7843f0c35 0xfc46943318206 0xccc14883a0866f))) (q (q (w 0x36c3078615072e 0xd262c182e0867b 0xd4605b802500a9 0x4021b1c03f0f45) (w 0x31c03b81018902 0x188c2e3862d118a 0x1b2c063436b8c42 0x1db408080c686f7)) (q (w 0x223c1c0c0dd0203 0x1c9c30c436b86d6 0xebc13c438781ba 0x1324414832e84f3) (w 0xbdc1f8848707ea 0xc041b2889506b2 0x1540f883a3073e 0xebc362806f0142))))) (q (q (q (q (w 0x137435c86ab0752 0x374198803f070e 0xcc6447836b02ba 0x404304884f0b11) (w 0xcc430e81310c6a 0x171c03b81008663 0xdae44783810c46 0x179430c83510605)) (q (w 0xcf42af82848607 0x941cf826506ca 0xc0c1d783a900aa 0x28435c806f079a) (w 0xdac0ae803f0d56 0x16b430640258662 0x961b580250cde 0x187431a86cb0011))) (q (q (w 0x57413c860882bb 0x187431a86370b96 0x1002012c0250c82 0x5761ea827b09ee) (w 0xf1a033c03f00cd 0x4de01f88af026e 0x139a13cc337018d 0x8ac30d427b807e)) (q (w 0xc0e13a84cb0b86 0x1bc1da83d5083d 0x1032198c1070206 0x7c40f9806b00de) (w 0x42219ec2e3020e 0x16ec2d280d500de 0x40c083885705ee 0xd1405083650ed2)))) (q (q (q (w 0x53a084c03f0746 0xfc07383c5014a 0x53e1cc829e814b 0x58c00c8123028d) (w 0x186453985ba8033 0x16b430d41238c5a 0x5162408144828f 0x58e03881eb0385)) (q (w 0x23140e1c0c70e2a 0xd8c0e68145018e 0xc3c0528542828b 0x5641cf83a306fa) (w 0xcf405080b700aa 0x18b430c81c30246 0xfc0e6867f0bca 0x8cc1fa8448814b))) (q (q (w 0x118c23b800b090e 0xbdc0998209029a 0x11c1b2837503ae 0x17c07783c70782) (w 0xd641ae87f7065a 0x100c0848301061e 0x11e01f848103be 0x3be1a587750fed)) (q (w 0x137402380f90715 0xb82023c10b0772 0x120407780470606 0x23143628055018e) (w 0x73401283af0752 0x5140528a3906c6 0x1c2a023c363004a 0x36406a86c10032)))))) (q (q (q (q (q (w 0x10c080807110ae 0x662e584030492 0x10e1ea83af0735 0x133c4228167069d) (w 0x2724021850d131e 0x29610884a708d6 0x288c3b4806b07cd 0x31a080c38b072e)) (q (w 0x3ec07780710902 0x6430480a50202 0x941dc8403075e 0x187431b85cb039a) (w 0xd8c023863d0c82 0x11e08b82a48033 0xfc1b188910385 0x3be01f8890814b))) (q (q (w 0x42606889a505c1 0x56c01f80710d91 0x5161d480548247 0x9407780c70246) (w 0x31a052c0a50032 0x9a402a412381de 0x1b240ad8054829b 0x1c401280190136)) (q (w 0x26e01f80a50012 0x1f6083807d0205 0x1f405980ad0709 0x10c403810082cf) (w 0x8841f0843d02ce 0x187431b85cb0772 0x5141d786090c7a 0x941b180190136)))) (q (q (q (w 0x15200cc0a50c82 0x96c33540258626 0x26e2af8a8e8087 0x31c0fe84450171) (w 0x10c04d826b0eda 0x284079839f06ca 0x10e01f84510d3e 0x18b204dc36d1279)) (q (w 0xfc3f040a58b5a 0x4be1b2812e8387 0xfc20ebc9b7018d 0x121c1d786c5035a) (w 0x18b4313842b0c5a 0x8ce22084dd0032 0x31c05081fd009d 0xfc4b886ad0c32))) (q (q (w 0x26e01f809a83fb 0x183c12dc3af0711 0x31c0a2809b0c26 0x6426e81fd118a) (w 0xa961c3866e853f 0xa7e14f82490b5a 0x3741f6866509e1 0x8cc220829e8607)) (q (w 0xc3e01f83768467 0x18621a2c06b0209 0x31c02a830f0132 0x179433f897102ea) (w 0x11041a5c62d0d16 0x64402a434f8772 0x16b430941918136 0x96e085825a86a3))))) (q (q (q (q (w 0x31c0c8836b86a2 0xee422084dd118a 0x8ce00c8233069e 0x26c1a7c8c5018d) (w 0x9240fe8377828a 0xa9431641fd8032 0x2960528606854b 0xe6c0a183e700f9)) (q (w 0x101c403830b072e 0xf8c08981f3087a 0xd4419586c50856 0xebc052829f0216) (w 0x640fe8971054a 0xc3c01a805483fb 0xddc3458971018e 0x59c2a0429f8032))) (q (q (w 0x42421e880707b6 0x1a2c348861907c6 0x740a142a58bca 0x12343bf880703e6) (w 0x183c0d9832b075e 0x3920a1c42b0c2a 0x15405080c907c6 0x84413a83a904a6)) (q (w 0xa941a8842b0286 0x137414f8971014a 0x7f41dc80190466 0xebc11584ce814b) (w 0x18bc313842b094e 0x1a62064c5c70c5a 0x50e220868d04b6 0xd3a0fec3cf0695)))) (q (q (q (w 0x1832119c019061e 0xf3c14fc665051a 0x7f41d480550466 0x64406342338032) (w 0x8cc1dc81fd12e2 0x110400c80c90286 0xebc11540c9814a 0x129c17082750b86)) (q (w 0x640a181fd0192 0xefa064c441014a 0x1a4419284650ee6 0x50e33f85e50d16) (w 0x138410185dd0841 0x5a40a184a70efa 0x6450c82e305c2 0x121a052c0c9014a))) (q (q (w 0xf1c09840c988ce 0x19020a1c03f0196 0x110400c863b04b6 0x4bc0a14191814a) (w 0x18740658131078a 0x26c304412f807e 0x21dc1d7823b018e 0x32431b85cb00e2)) (q (w 0x50e31d842b0c7a 0x31c04d81010c11 0x172c0388877075e 0x3240a1861d0c6e) (w 0x40c31d842b1522 0x1cf431e812f020a 0x6405286410322 0x10425384e08137))))))) (q (q (q (q (q (q (w 0x18ec49386370b96 0x294320809b094e 0x188c03b40418032 0x223a04dc6210b8e) (w 0x15204dc09b01ba 0x1a2c0e183130e56 0x99a052c03f0196 0x512069c03f01a6)) (q (w 0x32c0528101859e 0x6600c80410136 0x26e01f80bd1279 0x29605080b70299) (w 0x2f602a8a370205 0x25c406388d30429 0x103205ec0bd007e 0xb8c03581f303e2))) (q (q (w 0x2f407886188287 0xd2400c80410cde 0x4140388278817b 0x34e41380d281e3) (w 0x40c050876d018e 0xbd205ec019017a 0x53601f81030142 0xfc0db8a5d023d)) (q (w 0x166c06987d4823f 0x15405481050142 0x640208103029a 0x2a601f86c88033) (w 0x31a069c97112ad 0x2f4026407580ea 0xfe41fb84e0817b 0x6600c80bc829b)))) (q (q (q (w 0x94c083808b07fd 0x6600c804c8117 0x13600c813101e1 0xe1429d8a6706e1) (w 0x172c16f806b0112 0x1aac35c80130262 0x104026861d0c6a 0x32c080404d8032)) (q (w 0x2841348144817b 0x13432080bd0206 0xe6a00cc0190082 0x4c0a140418192) (w 0x267c1cf404d8d72 0x334213814f00be 0x234c0ab81cd1316 0x1814437803f0902))) (q (q (w 0x215c1c88916817b 0xfc05e89a900aa 0x181c03b8798817b 0x33631185c70c42) (w 0x3c62a080fb07b5 0x199419e816701fe 0x43406c80dd0ba6 0x105c0ed4101848a)) (q (w 0x17c05081df0746 0x120435c86ab091a 0xcf2098c03f0852 0x4c42e9860d048e) (w 0x4c605e80cd0216 0xbc2066c0bd0199 0x28406b839f0106 0x50c0bd803f071a))))) (q (q (q (q (w 0x1ac037836505ee 0x40c0508105073e 0xd1c06681010216 0x4c426984bd0266) (w 0x6405e821b09ba 0x1e4a066c86f007e 0x171c310860700ee 0x68419086b881af)) (q (w 0x25630685c3012a 0x35c04a81010f25 0x33402a81e1074e 0x25600c84dd017a) (w 0x188205ec1f305c9 0x13408140cd8b66 0x19c42f4861b0826 0x2cc1368302809b))) (q (q (w 0xcf417081f303e2 0x174c306872705c6 0x334085804d079e 0x21ba026c09512b2) (w 0x1f74400409581de 0x148c179831d063e 0x2f613880bc81af 0x15a080c06f1389)) (q (w 0x174c19e405781ee 0x183412386210cca 0x256400c804d00ae 0x15e05d8044809b) (w 0xe8205dc03f01a5 0xda4185829101b6 0x189c31488950666 0x83a069c6230b8e)))) (q (q (q (w 0x4c618d831905fa 0xe142af8677050d 0xe7c0418365034e 0x4c03582650172) (w 0xe3435586b90142 0xdb40698249007e 0x13405d80d306f6 0x4c05782d2828b)) (q (w 0x1aac35c83cd0072 0xbdc05d80d30342 0x51402a836703c2 0x4c41c54145809a) (w 0x3e401f86650ce2 0x10e00c836d0086 0x15407cc3a70451 0x201c4e780430263))) (q (q (w 0x31c05d866b07c6 0x1340a2866912e2 0xb3435540438032 0xf341e786830bd2) (w 0x53e07b85b2828b 0x1aac148817b034d 0xd6c1e6806b00de 0xe3402c86830bd2)) (q (w 0x53c12480f7079e 0x15407b814482af 0x6405d814f02ae 0xc2433841458086) (w 0x174c33284c701ee 0x51400c80bb0cd6 0x1c9c30d40438086 0xb6205dc0dd079e)))))) (q (q (q (q (q (w 0xe7c20e82fd0636 0x40c02a80a1014e 0x1dc1e68793019a 0x188c2e386210c0e) (w 0xcba066c03f098e 0xd6417b80830636 0xc041b281d505b2 0x42c17e83a3073e)) (q (w 0x4c05080190176 0x20e01f86ab0d72 0x29d405782f706a9 0x4c02a81e106ce) (w 0x1aac35c80dd0106 0x13400c80cd053e 0x1882041c4410086 0x17a40a140bb829e))) (q (q (w 0xf3c009861b0d06 0x3dc0a2c6ab0d72 0xf3c07b8276829f 0x53c05d415780aa) (w 0x27dc0a187bc829f 0x183419e80b30142 0x2ec0a785d30cca 0xfc02180190106)) (q (w 0x15439383268107 0x37435582bf0142 0x107421680e4829f 0x201c05089f7016e) (w 0x84419e80a707c6 0x174c332860d053e 0x131c066814f0cd2 0x20c021804d0032)))) (q (q (q (w 0xfac1218144819b 0x19c20a2c1570176 0xcf418489f70486 0x174c332860d0cd6) (w 0xfac06680bb028a 0x13400c84c70106 0xdd43c340438086 0x3fc221404d807e)) (q (w 0x974339868d0662 0x1c1c0ca83848107 0xcec083810300de 0x18a40c988070802) (w 0x161c01988850762 0x7bc28b836d0b92 0x31c09885c70c46 0xce1dc862712e2))) (q (q (w 0x12c0b9814903a5 0x12e01f80e7078e 0x43a066c2930535 0x102018c0310096) (w 0xec434385e30a9e 0x147c2ca88850f22 0x7cc0f880c706da 0x19cc2ec82e312e2)) (q (w 0x10628b81ef098e 0x41c05088270531 0x7ec018404b807e 0x129424883e30aea) (w 0x2c52e887d06ca 0x74a005c03f066e 0x47408d826b1116 0x12c02f800b13ca))))) (q (q (q (q (w 0x10403385170c0a 0x3341b68043012a 0xfc3e0400b8032 0xb8c2f183be8063) (w 0x165c34987910762 0x1f4200404b8bba 0x201c2f4859d02f6 0x42c02583e3139e)) (q (w 0x221423f84ba8097 0xc4037806b0096 0x145c0f7836d0016 0x10c04a80330082) (w 0x41a005c86f0032 0x54c20a40319382 0x107a019c3070216 0xe1401983d5029a))) (q (q (w 0x20b4018806f00d6 0x9745278033860e 0x10c1dc800b00aa 0x1fc08f400b812a) (w 0x1060ad805b07d6 0x10c005809500ae 0xc1c10f808c8097 0x9743118627019b)) (q (w 0x3dc066808281cf 0x97407380310216 0x2541dc804b00aa 0x2e00c80430016) (w 0x40a025c15b0151 0x1f0c2c340838116 0x10e41c281528117 0x1e4c080882d00d6)))) (q (q (q (w 0x181c18380b70e92 0x33631185c70c4e 0x156c1bf83f30961 0x1f406a816504da) (w 0x2dc3c981710f5a 0x19dc04c410f8422 0x43c0a683308237 0xd141c2410f816e)) (q (w 0x107c41680b5076a 0x186c18383d50662 0x97408786130c1e 0x73205ac055019a) (w 0xed4082411f8f46 0x43a098c1010286 0x792087c1710226 0x38c3e68145904e))) (q (q (w 0x29e40f7847f1106 0x1d041b287d28293 0x1f20a7c03f0f0e 0xc6c1cd841d0676) (w 0x6cc403843d029e 0x25c406381490c2a 0x131c30786070b86 0x51441a4149871a)) (q (w 0x29e423f888301c6 0x33c29240e38032 0xc6c1cd838b083a 0x18a40c98807029e) (w 0x25c408080c701c6 0xee426386230b8e 0x7bc0a4838d09ba 0x64021800b012a)))))))) (q (q (q (q (q (q (w 0x1024214827281c7 0x44c08c85d9108a 0x50c09880f0828b 0x42608081090216) (w 0x138a098c4dd0772 0x12941b284790aa2 0x4c20a9c493092e 0x10c0a480e3028a)) (q (w 0x38e00c80950016 0x43c30985c30065 0x2540718055019a 0x10c1dc8019098e) (w 0xfc08f40338016 0x115c3fd811c812b 0x17c20d81dd033a 0x2a41cf8029073a))) (q (q (w 0xf12066c03f039a 0x12ec1be839f0122 0x1e12071c03f110a 0x47e01f813306ea) (w 0xbe40fb84290fb9 0x5640718615023e 0x31c2408095086e 0xcc021861b12e2)) (q (w 0x48204ac0190016 0x11f406687d706fa 0x169c0ef88af039a 0x15a41ec82e3018e) (w 0x19c0e6862f12e2 0x136417040cd807e 0xd9401f839d081e 0x8442498497094a)))) (q (q (q (w 0x10d2066c0cd07c2 0x38c31487dd063e 0x12040ac80d70a96 0x25c41ea80bd018e) (w 0xee426386230c5e 0x10c01980cd0806 0xa32066c0950032 0x46a071c4410216)) (q (w 0x4264b88109139e 0x4642ee89a30bd1 0x38c0848119822a 0x2541dc80cd01c7) (w 0x25600c80430066 0x186c19883d50599 0x33630786070b86 0xb8c04181bf083d))) (q (q (w 0x171c31783d907aa 0x43c084c0b70c46 0x131c04a8055019a 0x2c02183b90032) (w 0x32c09b40958066 0xedc106831b054e 0x14f40ae86150512 0x273c2d281f10a3a)) (q (w 0xb8c1ea80d702d2 0x170c30d82e107b2 0xee4263860f0c0e 0x153420e40d7871a) (w 0xc6c0268226821f 0x188c31783d5021e 0x38c06b838d098e 0x25405a80d70772))))) (q (q (q (q (w 0x10c00c84c70066 0x24412f40338016 0x9a403f83c50dae 0x13601f815b0772) (w 0x2a408c810b0285 0x6ec07b815b0202 0x10c0248221009a 0x13600c80330016)) (q (w 0x1fe02a80f70199 0x42c0a18115008d 0x2dc083806f0212 0x13402a807f01ee) (w 0xcc00580430772 0xb2404640478032 0x184c2e1804900aa 0x215c4d4404d8772))) (q (q (w 0x594089816e80df 0x1be01f806e80ff 0x1a7c2b78a4b14a9 0x114c2c240918d56) (w 0x1fc12b40958c1a 0x1fe108894b01aa 0xe8c18080ef09a1 0x3c3ec803f0142)) (q (w 0x268c30d406f80de 0x2a60d9861512ca 0x2a405ac2111391 0x35e16885a48153) (w 0x38e00780711446 0x44c0b3807101e1 0xd0430580d101b2 0x13740c280e30422)))) (q (q (q (w 0x3c037801f0152 0x4344f940a98772 0xa7430540e3801e 0x38c10883410f4a) (w 0x614037800f0152 0x32c4ce40a9803e 0x884066805481df 0xfac06380a9019b)) (q (w 0x8b2078c00f00de 0x186416d822f03d2 0x3c416581098752 0x2a4007822100aa) (w 0x3c603783eb018e 0x44e33981af0d19 0x95c1f4814d0d05 0x6e409f81e703c6))) (q (q (w 0x7c06c81190226 0x1d240368793016e 0x78c1f44113818e 0x4fc12b811b83ce) (w 0xb442da85b10372 0x1da406c806d0226 0x3c405b87930e92 0x2a41108055003e)) (q (w 0x1bc00783eb018e 0x31c071801e8153 0x1b408d40e38152 0x4fc46486650c16) (w 0x1abc06e80d90372 0x1bc07189f3030a 0x2a605480c7003e 0xcb424b83650785)))))) (q (q (q (q (q (w 0x6cc3bb87650546 0x33401f80cb0c26 0x186c03783eb003e 0x5ec2c240e3801e) (w 0x7c3bb818907aa 0x3c2e1860f0c26 0x414066801300de 0xfac30d80e30206)) (q (w 0x35a066c06f001e 0x107a06bc00f01a2 0x834278842f0192 0x60c1d08385054e) (w 0x4c05782a90312 0x2012057c103020a 0x21c106840b085e 0x6cc0578055054e))) (q (q (w 0x170c307806f0c26 0xfc08180a1001e 0xb2c0848054815f 0x33406b80af0442) (w 0x3c037801f07d6 0xb44007807b015f 0x2be00780af0586 0x125a066c06f0b29)) (q (w 0x3341f180d786de 0x2cc05383b50a76 0x84406a80dd016e 0x60c0ff40e38232) (w 0xf8c249832908d2 0x95c00a838300fe 0x46407181071296 0x84406a80d9037a)))) (q (q (q (w 0x37408c808c80ff 0x1541d580cd016e 0xfac007807f0442 0x1bc05780a9003e) (w 0x2a633283be80ff 0x5c04886fb1461 0x2cc0a0810700c2 0x11943b980a9076a)) (q (w 0x1fc35784130ba6 0x1bc057801f01ba 0x14e437780d6802f 0x2a8408a81890002) (w 0x3c1dc82210422 0xf3c346406180aa 0xe141df407f8cd2 0xe401b844a8123))) (q (q (w 0xf3c3b986650122 0x167401cc10508ca 0x2cc056801f0232 0x18403f8103014e) (w 0x40c05680b3014e 0x7c1f580170f26 0x1c0200bc06f015e 0x1f22054c06f05a2)) (q (w 0x33601f821107c6 0x167a046c0dd0119 0x2dc04640e385a2 0x3c066822100aa) (w 0x2a406580d101c6 0x3ca046c06f07d6 0x23e2046c08d05a2 0x10ac064838507f6))))) (q (q (w 0x1994337806b075e 0x98c1b2855f0ba6 0x165439380450486 0x2b405980a700c2) (w 0x40c08280550142 0x5c26e808d0f26 0x1bc1f5800f015e 0x11619b8017803e)) (q (w 0xed429a833906b5 0x3fc05981c701f6 0x215c1dc844101b2 0x1db402280c7002e) (w 0x95a00bc045018e 0x3c06e829d048e 0x1db4108806f018e 0x5e02280c7002e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,1139513521606033543),(4,127005874454574),(5,105565600014401),(6,98967590600851),(7,1581239),(11,869296990381891639),(12,16644571322),(15,15705055338),(16,1116995523670302840),(17,842266599142613106),(18,8191340759310352138326),(19,8338910223695779127410),(20,122060220809351),(24,712718),(25,105565599457345),(26,136347160207447),(28,539779640008355878246633586694),(31,223),(32,1035948325248057458),(33,119859653853249),(34,106115355762747),(35,127006479433793),(36,986406528108871734),(37,120410952581134),(38,8486488664491584012342),(39,1117019166324744326),(40,9298212961023656091712),(41,1035927976699158551),(42,14362820694),(43,118209782112370),(44,1135035763588563019),(45,129207314866290),(46,475422174168031671867029930120),(49,138555109851260),(50,477436542123049030),(51,1761297),(55,1892545),(57,8486484121303363805206),(58,79724190687278),(59,54981688573979),(60,105557411684366),(61,138553096323126),(62,224854087581718),(63,138553901924454),(64,105557411684375),(65,27202971015873524723318806),(69,837705268711579696),(71,1135043456009134108),(72,37782621536049769696280582),(74,14631223350),(75,69521278273011672465014826),(76,34760528474059916022571054),(77,1035946124077359225),(78,138553096405056),(79,262473513650940999377411751976),(81,9150620951152436109334),(82,986390580626382871),(85,1117019164310503472),(88,450407795184123927),(90,517972784979566639),(92,569519521498012310903213572211),(93,1121516166465863738),(94,4362526761),(95,1949911),(96,74962034928281280326819930),(97,14362878103),(98,6899902034917157068915),(99,1425454),(103,1841990941238583302),(105,1053968769124884538),(107,102158474949975365736874002),(109,745483),(111,222846737750257574251306500102),(112,842273747042017394),(114,64985297345479569671209010),(115,8486340006115287949370),(119,14362787995),(122,138546787049498),(123,16980582514),(124,1035891143126761559),(126,16644571200),(128,450567),(133,101),(134,981886985562406939),(135,36271464324604971379597367),(136,1058448722608185390),(140,16913350691),(141,247605841542286929390387412998),(142,94018043199622),(145,1892398),(146,1139547607003398258),(147,14905419600110310195234),(148,117660629598255),(149,95117554827398),(150,99515601338502),(151,58035302048270407935983643),(154,1121499123834781831),(156,98968060395688),(157,4243233078741328805926),(163,1135007169977983041),(165,788223404620783751),(166,1024101),(167,9187514494832574619746),(168,1135036313881764015),(169,76473192166771312888135730),(175,71032878246906568029356166),(177,4362461226),(179,1842004686878818314),(181,7121253958802984001682),(182,74961887160650264221007992),(186,4243228575144587485218),(187,563013182521401435),(189,30225949548601065989029894),(192,264949393471234821048244518918),(197,10994520702001000833034),(198,14362787926),(199,14905446625006609326090),(201,8634112156672665083962),(207,1017931725836279922),(209,517972787932028935),(210,58830448975883),(213,32945368614000418885812230),(216,1017933926738837618),(217,8634112154473641828406),(219,124258908258418),(224,106115354804247),(227,3154403342),(229,8486322008206566834190),(235,792727002435403815),(236,118211795902578),(240,119861129666661),(244,120410684416114),(246,102816619585650),(247,15436898419),(252,1017933924591100018),(255,517973337956999210),(256,16711606453),(257,68727597850731),(258,614087780800692631159679533176),(260,1139547061006008435),(267,124259109585010),(268,34456525915544701768908806),(270,8191340774707407962227),(273,1121520564580032626),(274,9335174021861613166706),(276,8486020244494430691400),(279,1139547610090455154),(280,1099009712664731762),(283,13724936103172116332626),(287,842273747646120104),(288,130854098452566),(291,119858981978135),(300,119858982264886),(301,68177841963111),(304,1099002566443196530),(306,15704219683),(311,792727004046802990),(316,1925166),(317,238),(319,1121520564311597170),(320,450409995348402210),(321,76171514150199426742018163),(322,1053908840372461623),(325,138550679928855),(327,122060488785934),(328,6107512851),(330,98967590625448),(334,8486484158686758821927),(341,76471457997163812218822770),(351,8634058111278113284122),(359,120410952908914),(362,32342455433363877276082186),(363,579423041849184339849221587059),(364,69521425964111185747443827),(365,1139547610090717298),(371,6899902032168378056819),(372,842273745229897842),(373,224855966629911),(374,9187320822454533054599),(375,102815948431406),(379,7718191139),(381,950359589014364275),(382,139104932905173),(383,139100771647627),(388,37783359595004040105697314),(390,1468229559387766856),(395,563016481593163832),(401,8486484121854327742506),(405,544998784011919398),(410,579425458483194323611368767535),(414,3689641581156973690902),(415,579425458704555252495883436079),(417,14362787887),(422,522480784801194034),(424,1035927977974349889),(425,8670987648018593210506),(431,6751801091344908345358),(432,1663046),(433,1925351),(436,213312437256283),(437,8486321997216417136705),(439,1522266157846519826),(441,69520318695538267999698986),(444,8080516178031825715357),(449,1823976541990764550),(450,1841990940500246534),(453,4575242939725829963804),(455,247605539200129040543652315146),(459,213311967297608),(461,224307083575368),(464,1751918947952836614),(474,1842004685469474822),(478,17531121683048928624328710),(479,224308761493576),(485,999919527893614667),(489,123314344774361545485942794),(498,194620672491619),(499,1751930493898776586),(501,15705358563),(503,16040878255),(509,224307083542557),(524,1842002486446235662),(526,4427668984937130295320),(527,224307083665484),(529,8338914727844826472562),(530,264948790447220592726694248454),(536,1269807),(543,1134973632658202647),(553,100061665476633),(559,138551351279680),(577,131407344877615),(629,806213060897169490),(635,15089887040847405711394),(639,2028374673607142817089751238328326),(642,3187015),(647,3186987),(650,3350827),(673,1116972981198831736),(678,4362526745),(720,8634076146022420430995),(726,8120705079),(738,819735405792378934),(742,864771402066083904),(749,138555109884024),(753,15089887047994768236578),(758,517972787932651562),(770,139104932520117),(802,986391134678147211),(849,6980165667),(851,16644882534),(855,1035947773545725979),(857,2031830),(858,999919527357014155),(861,463901001410535466),(862,4362534959),(866,8120705072),(873,86319984803898),(874,963850593868234838),(880,136353804632118),(882,1121499123901980838),(902,9150639008432972570679),(907,1071985919098314891),(909,120410953179283),(912,999919527893885075),(915,63225878470682),(920,1134975280180830263),(922,8389484592),(926,8634112159971199967296),(927,138550680191030),(932,5838921742),(936,120410953392282),(941,16712106153),(946,68726658187338),(950,385050),(953,7248601161),(955,563013182521401386),(959,66527366496326),(969,5838921754),(972,102258474147866),(981,102816485294234),(988,213009),(1004,14362787863),(1006,8389484648),(1007,1139547610627612876),(1011,10402586679),(1022,15973703895),(1023,1135012671227568284),(1024,1486246157188956230),(1027,7181451341),(1030,138555110105300),(1037,138546787049495),(1039,134704335314994),(1043,1515585),(1058,517946396499173414),(1064,16913186972),(1067,385046),(1068,463901001410535438),(1098,7181393990),(1101,968374537145409671),(1104,16913219740),(1110,9150404801458388541468),(1121,517972787932479526),(1124,463901001343385614),(1131,1049465171914449106),(1135,16040943662),(1141,102258474147863),(1147,1135033558256771143),(1149,68726658187355),(1157,1117021365884239977),(1159,1116991675178483832),(1163,573487),(1175,999919527357014173),(1182,1035949972367917177),(1190,486447588393173007),(1192,98967590600728),(1207,47832514355238),(1208,532527),(1218,119859653607488),(1239,14362787854),(1242,517972787932512298),(1244,100616656707630),(1246,1121499123834839191),(1247,1425430),(1253,950361788171845811),(1260,5838856217),(1266,828762946549137542),(1277,842269349062525062),(1287,138554170359914),(1291,120410080493651),(1292,16913465468),(1308,16644522042),(1313,138555109376120),(1317,1121502421430018193),(1318,1035947775424675854),(1341,9150638968851158327395),(1343,15772401679),(1345,1058448727910498350),(1347,7181254691),(1352,8486367031561879601216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x186151811b0d75 0x91a046c0a510ad 0x182052c0dd001e 0x294083825700da) (w 0x364357829d0cca 0x1db4037800f01ba 0x1140638017011a 0x434038828e802f)) (q (w 0x1db401f80c70196 0x5c022800f018e 0x8e41b78494802f 0x21140bf8169024e) (w 0xf9409f88c910b2 0x152429d80d707e6 0x3fc0e383b50706 0x36406e82110166))) (q (q (w 0x11044df80b701aa 0xc741fd4045818e 0x188c06980df06ba 0x2b4059838501fe) (w 0x18a40c981a50c0e 0x84c0d540618b8e 0xcb424b844d088e 0x18841e283c706ca)) (q (w 0x68c0c9860701a6 0x189c314800f020e 0x18401f806f002e 0x3c3148193034a) (w 0x32c0de801700de 0x23600b81c080c3 0x1dc31080e70049 0xfc06585c70c46)))) (q (q (q (w 0x5c0378061004b 0x5c00786070f32 0x84c105818080c3 0x296083825700da) (w 0xcd4217813b11d6 0x181c09f86290c46 0x2a60378627001e 0x1b403482350431)) (q (w 0x40c083825704aa 0x31c09f80a9011a 0x3c303862700c2 0x63a00bc01700de) (w 0x216401d81a90706 0x2b405980ff1192 0x41401e835a8077 0x29fc083403d80d6))) (q (q (w 0x5e01f8017011a 0xe9c183810b00c9 0x1961d485da80c3 0x1a61b485050619) (w 0x2862035c03f02a5 0x272c16d406d87b2 0xf2c226406f845e 0x23601f849706ca)) (q (w 0xf1a054c03f0745 0xfc1e040af807e 0x33601f839e8193 0x1c82068c03f0439) (w 0xfc46b40d3807e 0x36601f83c481ab 0x13a06ec03f1279 0xfc05c404f807e))))) (q (q (q (q (w 0x38e01f86b48173 0xb5a073c03f125d 0xfc16c40f1807e 0x3ee01f85a081e7) (w 0x31a014c03f0051 0x554063403f8336 0x4260cc80c681ff 0x31a086c1d1018d)) (q (w 0x7240634113839e 0x47e1f780c68237 0x31a062c0c5018d 0x52c063412182d6) (w 0x4c61a980c6824f 0x31a099c231018d 0x6f407d41379136 0x50632280c681f7))) (q (q (w 0x31a0a1c151018d 0x84063414582da 0x52615580c68043 0x31a0a5c9fb018d) (w 0x814063415182be 0x1160de8044818f 0x6320a9c0170031 0x3520aac05b00c2)) (q (w 0x63426d84d7103e 0x94412b80b104d6 0x18dc31d8211027e 0x92400b861d0b96) (w 0xfe41f984928163 0x3dc4b880b081ab 0x1872058c15304f2 0x18720abc01712e2)))) (q (q (q (w 0xf4a0acc0170066 0xf5401e83cf02ce 0x172c0adc63b0c86 0x3540588441002e) (w 0xb820aec1590422 0x2640ae415f8e62 0x564108844101aa 0x55c022876c8133)) (q (w 0x16c0c640458132 0x54c01280bb0f26 0x56a012c0450492 0x110400b85cb0c6e) (w 0x554346405b8162 0xcf204cc3b90882 0x27c1258117029a 0xb84171816904da))) (q (q (w 0x11041248099029a 0x11405880170086 0x16a022c02500b6 0xd8c022802512e2) (w 0xe6c18e8800804b 0xf40b340458a6a 0x1cf4097872680b7 0xcc01280170c7a)) (q (w 0x1a1a04cc159002e 0x285a04fc69104b6 0x1cf43b28497065a 0x18f2058c6430c7a) (w 0x18ec321863502ee 0x26609180988177 0x18f208bc3010151 0x26400b861d016a)))))) (q (q (q (q (q (w 0x26604c8971004a 0x924117823d00dd 0x47c13d406f8132 0xc22037ca3900de) (w 0x188c2e38a39098e 0x18a404c80170c3a 0x1be037862f004a 0x5c30e81eb0115)) (q (w 0x3dc0a9406f80de 0xc7c1cd408b8132 0x1bc3ee83d500b6 0x190c31e86370b96) (w 0x16e00b80250116 0x165a037c08b02be 0x53426381190612 0x9404580990a9a))) (q (q (w 0x9602d806f02a6 0x1f7a02dc0170139 0xcc304406f85f2 0x132019c025002e) (w 0x5c3048043008e 0x2a402a4025804a 0x245c01880a10602 0x9e4018c07110ae)) (q (w 0x4c0bd85888087 0x172c0978103020a 0x201c01e80170c6e 0x5c31e80090e7a) (w 0x2c02180330062 0x1f2019c0170066 0x1041df805505d6 0x16c3ee81f9063e)))) (q (q (q (w 0x18f431b85cb0c3a 0x10c005864307d6 0x3dc0198025002e 0x5c00c800b0012) (w 0x260188033004a 0x22005c32d01a1 0xaf400440178542 0x9616380088033)) (q (w 0xc61ab841907f5 0xdcc2d48a91075e 0x18242e586370e7a 0x118c10440338c82) (w 0x16b4345404383fe 0xac43a880430c26 0x1a2a021c00902fa 0x10c0c683a9006a))) (q (q (w 0x27c0be80250066 0xd613c801909ba 0xfec0d685150315 0xebc21580ab090e) (w 0x18ec01985a9007a 0xce00b86410c6e 0x16b40f9827d09fd 0xfdc23482e305c2)) (q (w 0x1dfc351801d090e 0x10e1f1842b0656 0x15e409382c1121d 0x32c07587b9018e) (w 0x11e00482c5028a 0xcc023804306a1 0x2416384dd013e 0xfec2e185e28087))))) (q (q (q (q (w 0xebc13a827d0d8a 0x6401a8042808f 0xaec004403584f2 0x1a2c3bb86988087) (w 0x242c3868316809b 0x15630a86910d26 0xfdc30d85e90061 0x7fc3bb844d0efe)) (q (w 0x1a32018c3af07c6 0xc6018805b87b2 0x7c021808f009a 0x232045c17d00fb) (w 0xf8c1958083049e 0x186c321868d04ea 0xbdc10180170772 0x23c07480d906ca))) (q (q (w 0x2402a804d0062 0xef2041c17d0116 0x4140838085034a 0x77c0d4826f00be) (w 0x1dfc246813d003a 0x5c1f1842b0656 0x290c00ec03100b6 0x20c00f8043011e)) (q (w 0x142018c279006a 0x154028c203028e 0x3a41ec808e80b7 0x20c02d81450d32) (w 0x9e401a80310012 0x2bc06580f48063 0x1a341f1844d065a 0x16d201ac17d0c36)))) (q (q (q (w 0x20e3bb805b87b2 0x64021817d006a 0x155a01ac279003e 0xd94081823707ce) (w 0xcb405780c90196 0x1a3401e83e3089a 0x20c045c61b0bd2 0xad417d80d88107)) (q (w 0x242046c0090f56 0x4c2d285b1015a 0x1dcc02d409187b2 0x45401b84650122) (w 0x414081828b0106 0x10c00c808d0196 0x131c13c801f006a 0x9b44b740358062))) (q (q (w 0x107c06784f7002a 0x119c23487930e92 0x2a1c30986730b6a 0x6341b989b50896) (w 0x16e15b8008802b 0x22048c2c10011 0xfc0044099832e 0x2ae0768008807f)) (q (w 0x2205ac0eb0011 0xacc00440c781d2 0x34615780088193 0x62a074c2b50011) (w 0x7b400440eb802e 0x3d6177800881db 0x22084c1090011 0xab400441158572))))))) (q (q (q (q (q (q (w 0x47e16280088233 0x1b4a093c2b10011 0x34c004412f802e 0x8e011800881a7) (w 0x2209ec2250011 0x31400441478446 0x53600b83bc818b 0x22098c1310011)) (q (w 0x8fc00441539506 0x55e130800882ab 0x37a0acc017071d 0xbfc00440df802e) (w 0x38e071800882b7 0x22073c0e70011 0x3ec004415d86f2 0x57e38d800881f7))) (q (q (w 0x220a0c1410011 0x26f400441658dca 0x5a6173800882cf 0x220b5c2e90011) (w 0x50c004416d833e 0x9e01380088287 0x220a2c1450011 0x84004416f8f56)) (q (w 0x5260a480088043 0x220a5c14b0011 0x4d4004417185da 0x3860708008826b) (w 0x220a8c1510011 0x1c00441118222 0x2600b8424800f 0x17200bc0170075)))) (q (q (q (w 0xa54012811b005e 0x1d407a809104f6 0xbe084815f023a 0x43c073830506c1) (w 0x1a4c1ec83d50b6e 0x19740338575005e 0x1774343867702ea 0x9e41dc863d0c2a)) (q (w 0xee01a8031098e 0x11341968127015d 0x5202ec17d07c6 0x7d42b9802f0016) (w 0x184c31d80bd05c6 0xec0be803500ba 0xc4012827900de 0x112c19680e68017))) (q (q (w 0x56041808b08ca 0xc4263803b0016 0xe14022400b82fa 0xf408183d7015a) (w 0x16dc04680cb0202 0xee430a85dd0cee 0x93c035402f804a 0xf8c22683571186)) (q (w 0x2340658103020a 0x32c08180a70b2a 0xc440a74035811a 0xd40d985c50152) (w 0x40c05080b50156 0x14a01ac08d0196 0x122a01dc10301f2 0x125a022c4690352))))) (q (q (q (q (w 0x2b404380890366 0x116022814c80a7 0x63401a805d806e 0x4c01783b90076) (w 0x32c0818053020a 0xf642db402f811a 0x17400a40358d26 0x31c01784c7006a)) (q (w 0x40c02981050026 0xc4005808d0196 0x324167400b84f2 0x2dc05140158362) (w 0xbe0c683b90dc2 0x9e41f5800b002a 0xd608c822e8063 0x5e418a80c30059))) (q (q (w 0x7a408e84db0876 0x4340898119036e 0x51c14a827b052e 0xfac084801501ea) (w 0xee0308686805b 0x23dc01d84651299 0x32c06c83650726 0xee405b87930e92)) (q (w 0x186c18486148077 0x17630485c30c1e 0x6340be802d0076 0xfac01a84c7002a) (w 0xb600582790062 0xc61f584230081 0xbc0a3811f0249 0x2c13c83eb0062)))) (q (q (q (w 0xd602f81d6805f 0xc600582790061 0x1b843f383a90289 0xd412b403b831a) (w 0x1cfc01ac0b70e92 0x10610380430242 0xb8c09787350c79 0x17202fc1df0ffe)) (q (w 0x81c020805f006a 0x3bc26380e90046 0xc401d8147031a 0x9e41f5802d005e) (w 0xf8c353400b8016 0x4dc1b28207092e 0x1408480f101b2 0x27c0938023809e))) (q (q (w 0x13ac348402d89ba 0x8c09b8365013e 0x1408480f101b2 0xf640314023809e) (w 0x3240638137011e 0x8e027802d0046 0xfac01180150d65 0x1aca00ac00b04f2)) (q (w 0x1a011c04f026e 0xb8439e4007823e 0xd94133849704d6 0x51407880d90136) (w 0x8c10380d1001e 0x13c001800501fe 0x3b40d886b28007 0x2c1f580150006)))))) (q (q (q (q (q (w 0x26e40b2400384f2 0x80414a40058526 0x2c001800501ea 0x173441389e4802b) (w 0x1c4284023801e 0x2d40028023026e 0x140ae80e90282 0x8e0058003002a)) (q (w 0xb84135828302c9 0x81c007811f0162 0x9e4068800502aa 0x8e00580030046) (w 0x6d407f816b04dd 0x9fc0a082dd0256 0x8c076813d03f2 0xc002801502ba))) (q (q (w 0x2c007827907d6 0x2e53d868a8007 0x19ba00ac0dd0a85 0x22b41e8810b008e) (w 0x27c04b802505c2 0x640be802389ba 0xc06281ef0262 0x9f401e8158805b)) (q (w 0xcc17182e10352 0x58406a809f0046 0x47c0068025040e 0x5140b780e902d2) (w 0x3140988019005a 0x8e0f7800309ba 0xb630987770c35 0x1f2017c043011d)))) (q (q (q (w 0x132018c1ef0286 0xc4019c05500a2 0x7bc011814302fa 0x7600e802e8063) (w 0x7bc0a1801f028a 0x1540288144805f 0xc401781ef0286 0x16b404a40238046)) (q (w 0xa02012c025130a 0x182431b86350b96 0x64012402f875e 0xb5408140318006) (w 0x1864337803d00ee 0x27c018867f0bca 0xc601f84dd0006 0xc00c80250289))) (q (q (w 0x203409940318062 0xa40ec827b0232 0x1940c6816d0296 0xc401f83eb0046) (w 0x10c45040238006 0x272014c0310006 0xc03d80290b5a 0x8e01181450062)) (q (w 0x1c5c0984029824e 0x742ed403191be 0xc4014801f0032 0x76001802303de) (w 0x2cc01e80530011 0x1864005866f0206 0x32c26e809f004a 0xc01181ef0062))))) (q (q (q (q (w 0x6a4171401f803a 0x2cc01b8053029a 0xcc05d8103020a 0xc400e801f00f6) (w 0x8c065800303de 0x11041b5802e803b 0x63401580a8803f 0x4440a981510142)) (q (w 0x8601086190206 0x7e26e8019003d 0x8400f80650481 0x7401180cb0006) (w 0xf416a401d91be 0x179430c866f0206 0x137404f810b004a 0x8c065801d0032))) (q (q (w 0x10fc338401f8006 0x2b421586a30072 0x1a62010c1030166 0x2b401085e50072) (w 0x19aa010c1030166 0x1fc0108691050a 0xc00e801f00f6 0xe2a00ec0230196)) (q (w 0x53c18d839b019e 0x19ac08083e3100e 0x18342e986650cd2 0x42c1328076803f) (w 0x9e426e801f0043 0x14e41b78236803f 0xf9c00083e30aae 0x174c334866b007a)))) (q (q (q (w 0x3ca000c0530c1a 0x107417e80cd0636 0x40c050838d098e 0x114a011c10b079a) (w 0x4c0008023014e 0xe3400f8103020a 0x613c84dd098e 0x1da009c2290cd1)) (q (w 0xe9c009836705ee 0x40c681e1057e 0xc00e80f704f2 0x2614880088003) (w 0x1641f1803d0202 0x50c338868d0d26 0x143c075401383de 0x1cd43b981a9072e))) (q (q (w 0xf5401e877708ca 0x7e33286690cd6 0x50c03d8013079e 0x10c04e401383de) (w 0x11942d78773021e 0x19ac33883d907aa 0x42c1c684c70cd2 0xa441d083688047)) (q (w 0x1a4c02c80db0202 0x8c1e7810b0bd2 0x2dc01080728047 0x1ec011818d0f26) (w 0xc000801304f2 0xf8c0044001803a 0x36c346869300b2 0x4dc10380e48027)))))))) (q (q (q (q (q (w 0x3041f1842b0136 0x76027866f0cd2 0x17b401e82910089 0x8e02780110666) (w 0x8c19983a900d1 0x22011c10b075e 0x8c0058333007a 0x2600e804f0022)) (q (w 0x283a005c4dd013e 0x4001800b0012 0x524406400984f2 0x15c00a814b01c2) (w 0x9c0ab8217026e 0x9e41f5800901da 0x2542004c0010006 0x1b54096812b0756))) (q (q (w 0x5c40a5400b800a 0x32c074401181ea 0x5605081670206 0x4400a80070171) (w 0x47c0064007800a 0x143028007001b 0x2c08f8134800f 0x1814002800d02b6)) (q (w 0x7c3384005800e 0x22541858012800f 0x283c00383e311f6 0x9e4001800500fe) (w 0x2282002c0010012 0x9c02b801101c2 0xc13c83eb045e 0x4004800501da)))) (q (q (q (w 0xe01686148003 0x72a000c1230001 0x1b4047400580e2 0xd0a003c0190086) (w 0x2bc4504009817e 0x14525800908aa 0x5f40008099052a 0x3c2002c0070032)) (q (w 0xcb43fe80fb01c6 0x1a34232844b0646 0x120c03888c90d0e 0x5f400c80050006) (w 0x33435940038002 0xbec0b480e90126 0x1d6a002c00301d2 0x34c526834d094a))) (q (q (w 0x24c066818d00e2 0x3a409c820705f6 0xc002811502d2 0x5c08240038002) (w 0x172c2208071020e 0xc30480058c76 0x20405240078002 0x18f419f842f0276)) (q (w 0x182431b813f000e 0x25c400080030c76 0x25c430440038002 0x82c29d80d6800f) (w 0x2dc0c0838502ee 0x61c05280530166 0x1cf409f8777085e 0x18dc321863d067e))))) (q (q (q (q (w 0x264b8863b0b96 0x12005c05b0005 0xc0b7817d02c6 0x1a002c00b0002) (w 0xc002800780b6 0x24400440058002 0x4002800700b6 0xe00084310006)) (q (w 0x1e2002c0710001 0x1e00081c503d6 0x1c12686bd00f1 0x1400c8001020e) (w 0x25c400c8608800b 0x2002c0050002 0x263ec800790ae 0x37a005c3630005))) (q (q (w 0x361ec8021007a 0x41c05980ad038e 0x41c40d8001020a 0x4005800500e2) (w 0x3400d89168017 0x170c42b8105010a 0x1c41b1861b0002 0x1400580030002)) (q (w 0x245c05081168007 0xd7c42b400590ae 0x2005c1eb00e2 0x3c094400d800a) (w 0xc00580010006 0x4a2001c00d0002 0x16005800f000a 0x3f2005c00301ed)))) (q (q (q (w 0x2e000800b12e2 0xb3a002c0050001 0xc22f809d018e 0x344b88000801b) (w 0x1600280090016 0x12003c0a7000d 0x12c2c740098032 0x40388003079e)) (q (w 0x1c4002800f135e 0x24003859d0002 0x6340248258800f 0x186c001800113b2) (w 0x2400780070b0a 0xa 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h76 h79 h94 h95 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u46 := (R (R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u44 := (R (R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u46 Z2329 46)
  have good : Claims4 f s2540917 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1216,(R u98 (R u82 Z2587 82) 98),Z4031⟩,⟨Z404,Z1411,(R u127 Z2850 127),Z4150⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1746,Z3489,(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143)⟩,⟨Z1027,Z2109,(R Z3921 u76 76),Z1027⟩⟩,⟨⟨(R u65 Z125 65),Z1267,(R Z2642 u123 123),Z4055⟩,⟨Z512,Z1447,(R (R Z2961 u123 123) u125 125),Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z3632,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1070,(R (R Z2220 u108 108) u123 123),Z3942,Z1070⟩⟩,⟨⟨(R u65 Z231 65),(R u94 (R u82 Z1325 82) 94),Z2700,Z4077⟩,⟨(R (R Z560 u76 76) u79 79),(R u94 Z1533 94),Z3015,(R (R Z560 u76 76) u79 79)⟩,⟨Z937,Z1898,Z3749,Z937⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2323 u110 110) u125 125),Z3982,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z305 15),(R Z1388 u95 95),(R Z2752 u125 125),Z4122⟩,⟨Z650,(R (R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z3199 u30 30) u61 61) u64 64) u190 190),Z650⟩,⟨Z970,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3868,Z970⟩,⟨Z1184,Z2488,Z4011,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4035⟩,⟨(R u1 Z421 1),Z1418,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4155⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u39 Z1764 39),Z3500,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1043,(R Z2115 u97 97),(R Z3925 u76 76),Z1043⟩⟩,⟨⟨(R u65 Z129 65),Z1277,Z2647,Z4060⟩,⟨(R u15 Z519 15),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z2969,(R u15 Z519 15)⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),Z3641,(R u82 Z901 82)⟩,⟨(R u18 Z1077 18),(R u48 (R u44 Z2229 44) 48),Z3946,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4088⟩,⟨(R u44 Z575 44),(R u94 Z1538 94),(R u44 Z3085 44),(R u44 Z575 44)⟩,⟨Z948,(R u46 (R u34 Z1910 34) 46),Z3774,Z948⟩,⟨Z1159,(R (R Z2327 u110 110) u125 125),Z3986,Z1159⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1393 u95 95) u123 123),(R u56 Z2757 56),Z4127⟩,⟨Z654,(R (R Z1657 u95 95) u128 128),Z3317,Z654⟩,⟨(R u18 Z981 18),Z2077,Z3902,(R u18 Z981 18)⟩,⟨Z1190,Z2525,Z4015,Z1190⟩⟩⟩,⟨⟨⟨Z88,Z1248,Z2624,Z4043⟩,⟨(R u65 Z443 65),Z1427,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4160⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1781,Z3521,(R (R (R Z828 u76 76) u79 79) u112 112)⟩,⟨Z1051,(R u44 Z2179 44),(R Z3932 u76 76),Z1051⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1286,(R u56 Z2664 56),Z4065⟩,⟨Z528,(R u94 Z1481 94),(R Z2991 u42 42),Z528⟩,⟨(R u82 Z907 82),(R u39 Z1855 39),Z3663,(R u82 Z907 82)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u48 (R u44 Z2241 44) 48),Z3953,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z276,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2738,Z4099⟩,⟨(R u15 Z621 15),(R u94 Z1542 94),Z3112,(R u15 Z621 15)⟩,⟨Z952,(R u98 Z1938 98),Z3810,Z952⟩,⟨Z1171,(R u48 (R u46 Z2333 46) 48),Z3996,Z1171⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1399,Z2778,Z4132⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1669 1) 34),Z3323,(R Z666 u79 79)⟩,⟨(R u82 Z1000 82),(R Z2088 u42 42),Z3910,(R u82 Z1000 82)⟩,⟨(R u56 Z1197 56),Z2541,Z4019,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1260,Z2633,Z4048⟩,⟨(R u65 Z452 65),(R Z1441 u76 76),Z2947,Z4167⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1795 u97 97) u103 103),Z3553,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1063,Z2211,(R Z3937 u76 76),Z1063⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),Z2682,Z4072⟩,⟨Z536,(R u94 Z1528 94),Z2997,Z536⟩,⟨(R u82 Z914 82),Z1877,Z3703,(R u82 Z914 82)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2276,Z3958,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z293,Z1369,(R Z2747 u125 125),Z4117⟩,⟨(R u15 Z632 15),(R u94 Z1548 94),(R (R Z3121 u108 108) u123 123),(R u15 Z632 15)⟩,⟨Z962,(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z3848,Z962⟩,⟨(R Z1179 u95 95),(R u48 (R u46 Z2345 46) 48),Z4005,(R Z1179 u95 95)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u40 40) u136 136),Z1404,(R Z2802 u120 120),Z4144⟩,⟨Z671,(R u98 Z1739 98),Z3422,Z671⟩,⟨(R u82 Z1012 82),Z2094,Z3916,(R u82 Z1012 82)⟩,⟨Z1210,(R u34 (R u18 Z2561 18) 34),Z4026,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1225,Z2594,Z4032⟩,⟨Z406,Z1412,(R (R Z2855 u103 103) u120 120),Z4151⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1751 39),Z3491,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1032,(R Z2111 u97 97),(R Z3922 u76 76),Z1032⟩⟩,⟨⟨(R u65 Z126 65),Z1268,(R Z2644 u123 123),Z4057⟩,⟨(R u15 Z513 15),Z1464,(R (R Z2964 u123 123) u125 125),(R u15 Z513 15)⟩,⟨(R u18 Z887 18),(R u98 Z1828 98),Z3633,(R u18 Z887 18)⟩,⟨Z1072,(R (R Z2221 u108 108) u123 123),Z3943,Z1072⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),Z2706,Z4078⟩,⟨(R (R Z561 u76 76) u79 79),(R u94 Z1534 94),Z3016,(R (R Z561 u76 76) u79 79)⟩,⟨Z938,(R (R Z1900 u97 97) u103 103),Z3756,Z938⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2324 u110 110),Z3983,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1389 u95 95) u123 123),Z2753,Z4123⟩,⟨Z651,(R (R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64) u160 160),(R (R (R Z3224 u110 110) u125 125) u128 128),Z651⟩,⟨(R u18 Z971 18),(R (R (R Z2062 u103 103) u112 112) u120 120),(R Z3895 u76 76),(R u18 Z971 18)⟩,⟨(R u56 Z1186 56),Z2499,Z4012,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1239,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4039⟩,⟨(R u1 Z423 1),Z1421,(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184),Z4156⟩,⟨Z817,(R u39 Z1765 39),Z3505,Z817⟩,⟨Z1044,(R u98 Z2151 98),(R Z3926 u76 76),Z1044⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R u56 Z2652 56),Z4062⟩,⟨Z522,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2972,Z522⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),Z3642,(R u82 Z902 82)⟩,⟨(R u18 Z1083 18),(R u48 (R u44 Z2230 44) 48),Z3947,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1344,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4091⟩,⟨Z618,(R u94 Z1539 94),(R u44 Z3087 44),Z618⟩,⟨Z949,(R u46 (R u34 Z1922 34) 46),Z3794,Z949⟩,⟨Z1161,(R Z2328 u125 125),Z3987,Z1161⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1394,Z2762,Z4128⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),Z3318,Z663⟩,⟨(R u18 Z983 18),Z2080,Z3903,(R u18 Z983 18)⟩,⟨(R u56 Z1191 56),(R Z2537 u97 97),Z4016,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,Z2626,Z4044⟩,⟨(R u65 Z446 65),Z1429,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4161⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,Z3524,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1052,(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3933 u76 76),Z1052⟩⟩,⟨⟨Z194,Z1288,(R u56 Z2665 56),Z4068⟩,⟨(R u15 Z529 15),Z1490,Z2992,(R u15 Z529 15)⟩,⟨(R u82 Z909 82),(R u39 Z1866 39),Z3665,(R u82 Z909 82)⟩,⟨(R u82 Z1109 82),(R u48 (R u44 Z2242 44) 48),Z3954,(R u82 Z1109 82)⟩⟩,⟨⟨Z281,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2739,Z4101⟩,⟨(R u15 Z622 15),(R u94 Z1545 94),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u15 Z622 15)⟩,⟨Z953,(R u98 Z1944 98),Z3813,Z953⟩,⟨(R Z1176 u95 95),(R u46 Z2339 46),Z3997,(R Z1176 u95 95)⟩⟩,⟨⟨Z329,Z1400,Z2787,Z4141⟩,⟨(R Z667 u79 79),(R (R u34 (R Z1729 u2 2) 34) u42 42),Z3325,(R Z667 u79 79)⟩,⟨(R u82 Z1007 82),(R Z2089 u42 42),Z3912,(R u82 Z1007 82)⟩,⟨(R u56 Z1200 56),(R u34 (R u18 Z2551 18) 34),Z4020,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1262,Z2636,Z4049⟩,⟨Z455,(R Z1443 u76 76),Z2948,Z455⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z3560,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1064,Z2214,(R Z3938 u76 76),Z1064⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),Z2693,Z4073⟩,⟨Z554,(R u94 Z1529 94),Z2998,Z554⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,Z3706,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u46 Z2285 46),Z3959,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R Z296 u66 66),Z1370,(R Z2748 u125 125),Z4118⟩,⟨(R u15 Z633 15),(R u94 Z1551 94),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u15 Z633 15)⟩,⟨Z964,(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),Z3849,Z964⟩,⟨(R Z1180 u95 95),(R u46 (R Z2354 u42 42) 46),Z4006,(R Z1180 u95 95)⟩⟩,⟨⟨Z400,Z1406,(R Z2805 u120 120),Z4147⟩,⟨(R u94 Z700 94),(R u98 Z1740 98),Z3424,(R u94 Z700 94)⟩,⟨Z1021,Z2102,Z3917,Z1021⟩,⟨Z1211,(R u98 (R u82 Z2577 82) 98),Z4027,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1234 u120 120),Z2597,Z4033⟩,⟨(R u1 Z417 1),Z1413,(R u56 Z2872 56),Z4152⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1752 39),Z3495,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1038,(R Z2112 u97 97),(R Z3923 u76 76),Z1038⟩⟩,⟨⟨(R u65 Z127 65),Z1273,(R Z2645 u123 123),Z4058⟩,⟨(R u15 Z517 15),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z2965,(R u15 Z517 15)⟩,⟨(R u18 Z894 18),(R u98 Z1829 98),Z3635,(R u18 Z894 18)⟩,⟨Z1074,(R Z2222 u123 123),Z3944,Z1074⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),Z2707,Z4081⟩,⟨(R (R Z563 u76 76) u79 79),(R u94 Z1535 94),Z3017,(R (R Z563 u76 76) u79 79)⟩,⟨Z940,(R (R Z1901 u97 97) u103 103),Z3765,Z940⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2325 u110 110) u125 125),Z3984,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1390 u95 95) u123 123),(R u56 Z2755 56),Z4125⟩,⟨Z652,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R u127 Z3260 127),Z652⟩,⟨(R u18 Z972 18),Z2064,Z3898,(R u18 Z972 18)⟩,⟨Z1187,Z2511,Z4013,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1242,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4040⟩,⟨(R u1 Z424 1),Z1424,(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184),Z4157⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1770,Z3506,(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨Z1046,Z2170,(R Z3929 u76 76),Z1046⟩⟩,⟨⟨Z139,Z1282,(R u56 Z2653 56),Z4063⟩,⟨(R u15 Z524 15),(R u94 Z1478 94),Z2978,(R u15 Z524 15)⟩,⟨(R u82 Z903 82),Z1852,Z3651,(R u82 Z903 82)⟩,⟨(R u18 Z1089 18),(R u44 Z2233 44),Z3950,(R u18 Z1089 18)⟩⟩,⟨⟨Z244,Z1349,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4093⟩,⟨(R u15 Z619 15),(R u94 Z1540 94),(R u44 Z3091 44),(R u15 Z619 15)⟩,⟨Z950,(R u98 Z1932 98),Z3799,Z950⟩,⟨Z1167,(R u48 (R u46 Z2331 46) 48),Z3988,Z1167⟩⟩,⟨⟨(R u15 Z317 15),Z1395,(R u56 Z2767 56),Z4130⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),Z3319,Z664⟩,⟨(R u82 Z997 82),Z2083,Z3907,(R u82 Z997 82)⟩,⟨(R u56 Z1192 56),(R Z2538 u97 97),Z4017,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1254,Z2627,Z4045⟩,⟨(R u65 Z447 65),Z1433,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4165⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1793 u97 97) u103 103),Z3525,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1053,Z2207,(R Z3934 u76 76),Z1053⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),Z2671,Z4069⟩,⟨(R u15 Z530 15),(R (R Z1499 u95 95) u125 125),Z2994,(R u15 Z530 15)⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),Z3670,(R u82 Z910 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u44 Z2243 44),Z3955,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z283,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2742,Z4114⟩,⟨(R u15 Z630 15),(R u94 Z1546 94),(R (R Z3119 u123 123) u128 128),(R u15 Z630 15)⟩,⟨Z960,(R Z1955 u110 110),Z3823,Z960⟩,⟨(R Z1177 u95 95),(R u48 (R u46 Z2343 46) 48),Z3998,(R Z1177 u95 95)⟩⟩,⟨⟨Z332,Z1401,Z2788,Z4142⟩,⟨(R Z668 u79 79),(R u98 Z1735 98),Z3327,(R Z668 u79 79)⟩,⟨(R u82 Z1009 82),Z2091,Z3913,(R u82 Z1009 82)⟩,⟨(R u56 Z1202 56),(R u34 (R u18 Z2557 18) 34),Z4023,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1264,Z2639,Z4050⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1445 u76 76),(R (R Z2959 u123 123) u125 125),(R (R Z509 u66 66) u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u44 (R u34 Z1801 34) 44),Z3582,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1065,(R (R Z2217 u108 108) u123 123),(R Z3939 u76 76),Z1065⟩⟩,⟨⟨(R u1 Z212 1),(R u94 (R u82 Z1319 82) 94),(R Z2696 u120 120),Z4074⟩,⟨Z558,(R u94 Z1530 94),Z3003,Z558⟩,⟨Z917,Z1887,Z3726,Z917⟩,⟨Z1129,Z2294,Z3960,Z1129⟩⟩,⟨⟨(R Z298 u66 66),Z1375,(R Z2750 u125 125),Z4119⟩,⟨(R u15 Z634 15),(R u94 Z1552 94),Z3177,(R u15 Z634 15)⟩,⟨Z966,(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),Z3854,Z966⟩,⟨(R Z1181 u95 95),(R u127 Z2420 127),Z4007,(R Z1181 u95 95)⟩⟩,⟨⟨Z402,Z1407,(R u127 Z2843 127),Z4148⟩,⟨(R Z719 u110 110),(R u98 Z1742 98),Z3445,(R Z719 u110 110)⟩,⟨Z1023,Z2103,(R Z3918 u76 76),Z1023⟩,⟨Z1213,(R u98 (R u82 Z2583 82) 98),Z4028,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1235,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4034⟩,⟨(R u1 Z420 1),Z1414,(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184),Z4153⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1763 39),Z3496,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1039,(R Z2114 u97 97),(R Z3924 u76 76),Z1039⟩⟩,⟨⟨(R u65 Z128 65),Z1274,(R Z2646 u123 123),Z4059⟩,⟨(R u15 Z518 15),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z2966,(R u15 Z518 15)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1076,(R u48 (R u44 Z2228 44) 48),Z3945,Z1076⟩⟩,⟨⟨(R u65 Z237 65),(R u94 (R u82 Z1332 82) 94),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4083⟩,⟨(R u44 Z574 44),(R u94 Z1536 94),Z3071,(R u44 Z574 44)⟩,⟨Z941,Z1905,Z3773,Z941⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2326 u110 110) u125 125),Z3985,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1392 u95 95) u123 123),(R u56 Z2756 56),Z4126⟩,⟨Z653,(R u94 Z1643 94),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z653⟩,⟨(R u18 Z974 18),Z2076,Z3901,(R u18 Z974 18)⟩,⟨(R u56 Z1189 56),Z2512,Z4014,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1247,Z2623,Z4042⟩,⟨(R u1 Z426 1),Z1425,Z2912,Z4159⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1780,Z3517,(R (R (R Z826 u76 76) u79 79) u112 112)⟩,⟨Z1048,(R u44 Z2172 44),(R Z3930 u76 76),Z1048⟩⟩,⟨⟨Z173,Z1285,(R u56 Z2654 56),Z4064⟩,⟨(R u15 Z525 15),(R u94 Z1479 94),(R Z2989 u42 42),(R u15 Z525 15)⟩,⟨(R u82 Z906 82),(R u39 Z1854 39),Z3661,(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),(R u48 (R u44 Z2240 44) 48),Z3951,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,Z1355,Z2733,Z4097⟩,⟨(R u15 Z620 15),(R u94 Z1541 94),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u15 Z620 15)⟩,⟨Z951,(R u98 Z1937 98),Z3800,Z951⟩,⟨Z1168,(R u48 (R u46 Z2332 46) 48),Z3995,Z1168⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1398,(R u56 Z2768 56),Z4131⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1668 1) 34),Z3321,(R Z665 u79 79)⟩,⟨(R u82 Z998 82),(R Z2086 u42 42),Z3908,(R u82 Z998 82)⟩,⟨Z1196,(R Z2539 u97 97),Z4018,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1259,Z2630,Z4047⟩,⟨(R u65 Z450 65),Z1438,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4166⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1794 u97 97) u103 103),Z3550,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1058,Z2209,(R Z3935 u76 76),Z1058⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),Z2681,Z4071⟩,⟨(R u15 Z531 15),(R u94 Z1527 94),Z2995,(R u15 Z531 15)⟩,⟨(R u82 Z912 82),(R u39 Z1868 39),Z3697,(R u82 Z912 82)⟩,⟨(R u82 Z1115 82),(R u44 (R Z2247 u42 42) 44),Z3956,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2745,Z4116⟩,⟨(R u15 Z631 15),(R u94 Z1547 94),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u15 Z631 15)⟩,⟨Z961,(R u39 Z1971 39),Z3842,Z961⟩,⟨Z1178,(R u48 (R u46 Z2344 46) 48),Z4002,Z1178⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1403,Z2799,Z4143⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),Z3328,(R Z670 u79 79)⟩,⟨(R u82 Z1011 82),Z2093,Z3915,(R u82 Z1011 82)⟩,⟨Z1203,(R u34 (R u18 Z2560 18) 34),Z4024,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1265,(R Z2641 u123 123),Z4054⟩,⟨(R (R Z511 u66 66) u76 76),(R Z1446 u76 76),(R (R Z2960 u123 123) u125 125),(R (R Z511 u66 66) u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u44 (R u34 Z1813 34) 44),Z3613,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1069,(R (R Z2219 u108 108) u123 123),Z3941,Z1069⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),(R Z2699 u120 120),Z4076⟩,⟨(R (R Z559 u76 76) u79 79),(R u94 Z1532 94),Z3004,(R (R Z559 u76 76) u79 79)⟩,⟨Z935,Z1888,Z3745,Z935⟩,⟨Z1135,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3981,Z1135⟩⟩,⟨⟨Z300,Z1381,(R Z2751 u125 125),Z4121⟩,⟨Z643,Z1606,(R u46 Z3194 46),Z643⟩,⟨Z967,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3866,Z967⟩,⟨Z1182,(R (R (R Z2430 u79 79) u103 103) u112 112),Z4008,Z1182⟩⟩,⟨⟨Z403,Z1410,(R u127 Z2847 127),Z4149⟩,⟨(R u15 Z735 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3488,(R u15 Z735 15)⟩,⟨Z1025,Z2106,(R Z3920 u76 76),Z1025⟩,⟨Z1214,(R u98 (R u82 Z2586 82) 98),Z4029,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
