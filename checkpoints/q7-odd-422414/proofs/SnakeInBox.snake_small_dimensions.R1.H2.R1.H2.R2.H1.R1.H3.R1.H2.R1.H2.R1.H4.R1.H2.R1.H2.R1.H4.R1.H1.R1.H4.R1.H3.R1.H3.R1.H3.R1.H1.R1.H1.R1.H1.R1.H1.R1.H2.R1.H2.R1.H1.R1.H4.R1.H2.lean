import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2499736 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16643981413) (lf 548871) (lf 548871)) (lf 127005875298439) (lf 5436448781) (lf 6979977264)) (node (lf 5301739535) (lf 1450033) (lf 6241853525) (lf 3244303)) (node (lf 47832446984199) (lf 3825655833) (lf 9150593986187843240136) (lf 113259361976336)) (node (lf 2147696662) (lf 1745097) (lf 958565) (lf 113261375242286))) (node (node (lf 4764917767) (lf 1400875) (lf 43435743043599) (lf 112434676557187076642734132)) (node (lf 44533509398543) (lf 1466419) (lf 48934106488855) (lf 3309867)) (node (lf 84122774184073) (lf 32989308600346) (lf 6510321741) (lf 117657945423896)) (node (lf 2214830097) (lf 98531217821732469624815622) (lf 8121032807) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 8633859947400709554314) (lf 53331750395921) (lf 16712106216)) (node (lf 5570256915) (lf 1482805) (lf 53332287348821) (lf 3162443)) (node (lf 237595) (lf 8389107771) (lf 123709890863261) (lf 123155772080156)) (node (lf 1400995) (lf 7047094345) (lf 59380809154602) (lf 15033172035))) (node (node (lf 13624270987) (lf 12684992653) (lf 1008921229187940496) (lf 139104664395965)) (node (lf 117108525703317) (lf 31339772796951) (lf 123709622509781) (lf 3244397)) (node (lf 121506840682651) (lf 851282596235411612) (lf 53332220182560) (lf 14362632278)) (node (lf 30239724216359) (lf 5302214667) (lf 1067481769849749676) (lf 14362124374)))) (node (node (node (node (lf 1138823) (lf 128658296356966) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 15906480331) (lf 7785431122)) (node (lf 3154239495) (lf 3288719377) (lf 14564368595) (lf 3178789)) (node (lf 100615582834823) (lf 8120639541) (lf 9150593986187843141784) (lf 126453501706256)) (node (lf 1318945) (lf 1876181) (lf 2007269) (lf 15369355310))) (node (node (lf 13355786375) (lf 58827831894059) (lf 43435675926542) (lf 1135041811574325428)) (node (lf 114910844690577) (lf 3959857203) (lf 48384350666774) (lf 3211577)) (node (lf 119307817394325) (lf 103916399583387) (lf 6241820701) (lf 126454038577176)) (node (lf 88521223381137) (lf 127008023109831) (lf 66527500754985) (lf 12482797626))) (node (node (lf 1812062219) (lf 7315234859) (lf 101553310987325458780586000) (lf 136905574121688)) (node (lf 10403111059) (lf 4094107701) (lf 66526963769431) (lf 3211609)) (node (lf 3959644171) (lf 8389107765) (lf 1008927826794610844) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 1941613) (lf 15704342595))) (node (node (lf 7453250302387237781643) (lf 1433647) (lf 696403) (lf 139104060407996)) (node (lf 1677910035) (lf 30790016974870) (lf 136904298930391) (lf 3309941)) (node (lf 121508719730843) (lf 4094042145) (lf 123709823844512) (lf 1876131)) (node (lf 56628540203047) (lf 129206509478091) (lf 1925295) (lf 136353804124246)))) (node (node (node (node (lf 1335435) (lf 138554169589866) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 14027432077) (lf 2007157)) (node (lf 96216999387275) (lf 3288670225) (lf 14832836821) (lf 3309861)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 6241738779) (lf 85772107743256)) (node (lf 2214797329) (lf 56630151028807) (lf 57181517660230) (lf 138550143057966))) (node (node (lf 11208417415) (lf 90068884478223274941366282) (lf 53331750412365) (lf 66528305946681)) (node (lf 7674638256168252850316) (lf 3959840787) (lf 118211661586583) (lf 3195205)) (node (lf 972865490711134356) (lf 103366643826842) (lf 53332555767837) (lf 10469269532)) (node (lf 88521156264080) (lf 963883583378350214) (lf 136904835915977) (lf 12483076154))) (node (node (lf 5033385995) (lf 7315365933) (lf 114912858284177) (lf 68727329235005)) (node (lf 14161240211) (lf 4279914871868140961812) (lf 66526963769429) (lf 3318163)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 1843297) (lf 11678277678)) (node (lf 1417385) (lf 14027399305) (lf 68726792478797) (lf 123159127523406))) (node (node (lf 95118293082253) (lf 25841409253391) (lf 118211795902611) (lf 3187075)) (node (lf 5838675991) (lf 100617260679318) (lf 136903762043033) (lf 3219847)) (node (lf 8117414157133615939732) (lf 4026925088) (lf 7181492323) (lf 15704809578)) (node (lf 88859811084653856798556166) (lf 113263389532298) (lf 128658297176238) (lf 126458870415456)))) (node (node (node (lf 1543626759) (lf 11879653513) (lf 8707854109071898132620) (lf 8389566549)) (node (lf 113811198713999) (lf 97318524493969) (lf 14832803989) (lf 3260711)) (node (lf 1253401) (lf 33539064422427) (lf 6174621722) (lf 100065759117336)) (node (lf 6509830161) (lf 56630151012359) (lf 15638257831) (lf 117659958689846))) (node (node (lf 84122371432583) (lf 129205167038635) (lf 6510223439) (lf 66528238829624)) (node (lf 1812127763) (lf 102816485367955) (lf 972895731106496662) (lf 3342661)) (node (lf 1269787) (lf 1548349) (lf 105181121531399715324264476) (lf 102265050841116)) (node (lf 352291) (lf 5436416071) (lf 1925227) (lf 136351925076026))) (node (node (lf 11476770955) (lf 15906218155) (lf 1008921229322191048) (lf 68727262117948)) (node (lf 86321931657363) (lf 16443220149) (lf 53332287234073) (lf 3342691)) (node (lf 102264984453258) (lf 139100906021037) (lf 53332287299617) (lf 12483584058)) (node (lf 1876141) (lf 1663051) (lf 110016824868412175078228012) (lf 128656685744206))) (node (node (lf 1171471) (lf 25841342136334) (lf 1744981) (lf 3293443)) (node (lf 47832446984211) (lf 12282282134) (lf 136904298930377) (lf 95667175669776)) (node (lf 2214813719) (lf 680003) (lf 1876069) (lf 16912769148)) (node (lf 100616656707719) (lf 5436448843) (lf 7047094321) (lf 15435874405))))) (node (node (node (node (node (lf 548875) (lf 16644874360) (lf 548875) (lf 548875)) (lf 8486285992611741450374) (lf 7315628109) (lf 7852548179)) (node (lf 43433863553039) (lf 3288719405) (lf 7852466261) (lf 3162391)) (node (lf 84023517546404981246148614) (lf 8120639543) (lf 8265118743802991411352) (lf 117657408552976)) (node (lf 2147696654) (lf 1876169) (lf 1876195) (lf 117659421818926))) (node (node (lf 4765048839) (lf 32438747504683) (lf 43985767317574) (lf 139104933028053)) (node (lf 79724190736521) (lf 32439284441139) (lf 47834326425623) (lf 3326251)) (node (lf 119307280507029) (lf 32438948806682) (lf 8389402717) (lf 123155503644696)) (node (lf 6509830173) (lf 118211393167559) (lf 7047274569) (lf 128655075131446))) (node (node (lf 900812294115631238) (lf 1417261) (lf 6510223433) (lf 16712106200)) (node (lf 10134659219) (lf 3825639475) (lf 66526426882133) (lf 3342667)) (node (lf 3959660571) (lf 68723570860077) (lf 139103322218653) (lf 10469810204)) (node (lf 1466531) (lf 7047159881) (lf 58830449360938) (lf 827459))) (node (node (lf 11476885643) (lf 15906349229) (lf 1728595) (lf 139104597410012)) (node (lf 954862087250813074) (lf 31339772698647) (lf 136903762043093) (lf 3309933)) (node (lf 86322065875085) (lf 1135011022429913260) (lf 123709890961617) (lf 15033172003)) (node (lf 56628003282983) (lf 58829174300683) (lf 1135037413527748780) (lf 15369683030)))) (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 13758980237) (lf 7785431090)) (node (lf 5301723143) (lf 401455) (lf 14832804051) (lf 3195173)) (node (lf 118207768879239) (lf 3825541145) (lf 9150593986187708924056) (lf 128652524994576)) (node (lf 2214830105) (lf 125358554317000) (lf 1892455) (lf 126455514972206))) (node (node (lf 10134610055) (lf 58827026554891) (lf 14027448523) (lf 2039929)) (node (lf 6493974569610265067656) (lf 32439284424723) (lf 47834259308566) (lf 3277117)) (node (lf 119307280490633) (lf 102816351084699) (lf 8389369933) (lf 128653061865496)) (node (lf 123705863938201) (lf 118211393151111) (lf 8121032777) (lf 113262180548666))) (node (node (lf 2885804043) (lf 4094042157) (lf 123709085573325) (lf 2072701)) (node (lf 12013723795) (lf 3825639445) (lf 53332287348761) (lf 3342681)) (node (lf 221195) (lf 4094009373) (lf 1135030266232471708) (lf 136349911810076)) (node (lf 1384611) (lf 13490512009) (lf 8389501035) (lf 16643981379))) (node (node (lf 86321394720907) (lf 26941189349415) (lf 712787) (lf 1139544861982818492)) (node (lf 47830433718291) (lf 30790016876566) (lf 123709622509721) (lf 3342709)) (node (lf 121506572181645) (lf 3825606689) (lf 123709823778976) (lf 15435874339)) (node (lf 56628003266567) (lf 113813212455051) (lf 1892559) (lf 138552827412566)))) (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 15906611405) (lf 8389599349)) (node (lf 113809185431691) (lf 401449) (lf 16443449557) (lf 3326245)) (node (lf 819738705199775878) (lf 1531963) (lf 5570650139) (lf 10200834072)) (node (lf 270361) (lf 56630687899719) (lf 57181517660198) (lf 102266795671606))) (node (node (lf 13355901063) (lf 90068884532266470469812234) (lf 5436465229) (lf 66527500640313)) (node (lf 7674638256168252850312) (lf 92484965266054652776169490) (lf 118761685926086) (lf 3227973)) (node (lf 972861642219094152) (lf 103366643761306) (lf 68725987057741) (lf 10940022812)) (node (lf 123156108116120) (lf 1035941177416278150) (lf 136904835915945) (lf 15369453626))) (node (node (lf 5033517067) (lf 11879686315) (lf 123709085573265) (lf 68726792364093)) (node (lf 14161436819) (lf 12685058227) (lf 53332287332377) (lf 3162467)) (node (lf 85772310036618) (lf 103916399665309) (lf 53332555800657) (lf 12214255651)) (node (lf 1482921) (lf 15638143177) (lf 68726792478765) (lf 13825253454))) (node (node (lf 112710479126669) (lf 26391433527334) (lf 14363033811) (lf 3195139)) (node (lf 47832447000599) (lf 12282380454) (lf 136904298930389) (lf 83572547584016)) (node (lf 8117414157133615939724) (lf 3758489632) (lf 106993846205060452603936802) (lf 16643981347)) (node (lf 88859811120682653817520134) (lf 128656552321162) (lf 7315726417) (lf 128657893703776)))) (node (node (node (lf 2617368583) (lf 15637815465) (lf 1695823) (lf 8389566517)) (node (lf 113811198697611) (lf 97318457409704) (lf 16443416725) (lf 3309863)) (node (lf 48930482233367) (lf 32439015923739) (lf 5503533082) (lf 102264782405656)) (node (lf 794657) (lf 56630687883271) (lf 128108608413863) (lf 123157516910646))) (node (node (lf 92919001325703) (lf 102816082649227) (lf 53331750412305) (lf 66527433523256)) (node (lf 3422740499) (lf 102816619585683) (lf 118761685827734) (lf 3162439)) (node (lf 1946378259) (lf 4094124085) (lf 139103322218709) (lf 10469531676)) (node (lf 417827) (lf 5973286983) (lf 59930565173323) (lf 138550948364346))) (node (node (lf 13624254603) (lf 12685025453) (lf 941365585509941392) (lf 68726725247036)) (node (lf 117108257235091) (lf 16443154581) (lf 66526963769369) (lf 3309929)) (node (lf 1286173) (lf 139100906021021) (lf 53332488683600) (lf 13825064995)) (node (lf 1876149) (lf 5302231115) (lf 139104127639757) (lf 136353267253326))) (node (node (lf 1140973579) (lf 11879702699) (lf 5973385299) (lf 3326211)) (node (lf 3691175943) (lf 100617260679318) (lf 123709622395033) (lf 100065222246416)) (node (lf 2214813711) (lf 811075) (lf 827491) (lf 100067235512366)) (node (lf 127005875314855) (lf 6241755211) (lf 7248609360) (lf 15436914790))))) (node (node (node (node (node (lf 548883) (lf 16912449637) (lf 548883) (lf 548883)) (lf 1384489) (lf 14027432139) (lf 7852417075)) (node (lf 3154239499) (lf 3288719401) (lf 5973385237) (lf 3211543)) (node (lf 100615582834835) (lf 66524279136281) (lf 9150593986187843240088) (lf 123154966773776)) (node (lf 2147663886) (lf 1745101) (lf 1908965) (lf 123156980039726))) (node (node (lf 10134560903) (lf 58827026571307) (lf 43985767317518) (lf 139104933028021)) (node (lf 114908697043081) (lf 3691421747) (lf 48384350765126) (lf 3277107)) (node (lf 119307817394327) (lf 103916399648939) (lf 6510321693) (lf 10201374744)) (node (lf 6509830169) (lf 113812943986823) (lf 7047274537) (lf 136351656640566))) (node (node (lf 900812294652502150) (lf 3288703019) (lf 53331750363153) (lf 136905574121688)) (node (lf 10403094675) (lf 4094074931) (lf 48934106603545) (lf 3244369)) (node (lf 3959644179) (lf 68723570860061) (lf 139103053717661) (lf 15369207836)) (node (lf 1859747) (lf 14027399367) (lf 15906726059) (lf 1876035))) (node (node (lf 13624369291) (lf 15906218125) (lf 5839167571) (lf 139104597409980)) (node (lf 954862087519248530) (lf 30239992635415) (lf 119311441764505) (lf 3285391)) (node (lf 103914386186389) (lf 4094107697) (lf 123709890961569) (lf 15033720928)) (node (lf 56628540153895) (lf 7181262859) (lf 1925351) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 14832771277) (lf 7785300018)) (node (lf 5301985295) (lf 3288719377) (lf 16443416787) (lf 3227941)) (node (lf 118209782161559) (lf 8120639529) (lf 6241804363) (lf 136349106503696)) (node (lf 270365) (lf 1630279) (lf 57731273482311) (lf 128654538260526))) (node (node (lf 11208351879) (lf 58827831861259) (lf 936862535504150670) (lf 66528306077785)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 119311441748119) (lf 3350935)) (node (lf 720660063086346376) (lf 846779546229620890) (lf 8389369885) (lf 136349643374616)) (node (lf 123705863938193) (lf 127007486173319) (lf 8121032745) (lf 117660227125306))) (node (node (lf 5033287691) (lf 3288702989) (lf 114912858316945) (lf 68727329366109)) (node (lf 14161207443) (lf 7852204085) (lf 66526426882121) (lf 3178845)) (node (lf 483355) (lf 8389107757) (lf 1135030266232406172) (lf 138548935098396)) (node (lf 1417379) (lf 14564335817) (lf 7315742797) (lf 16912449603))) (node (node (lf 112709673787531) (lf 26941189349391) (lf 5839151123) (lf 1139544861982818492)) (node (lf 1677910023) (lf 30239925518358) (lf 136903762043081) (lf 3252619)) (node (lf 6936696433977169445004) (lf 4026990640) (lf 123709555343520) (lf 15436374118)) (node (lf 56628540137479) (lf 129206375243915) (lf 1892527) (lf 15033213024)))) (node (node (node (lf 89070240874630) (lf 11342766217) (lf 14832738445) (lf 8121131093)) (node (lf 96216999387271) (lf 401425) (lf 14564368533) (lf 3162407)) (node (lf 963853893275631750) (lf 33539064487979) (lf 6174687306) (lf 10939990040)) (node (lf 6509830169) (lf 56630687948871) (lf 57181517430822) (lf 12214362166))) (node (node (lf 13356032135) (lf 102816082665643) (lf 53331750412361) (lf 66528238960728)) (node (lf 7674638256168252833928) (lf 102816619602099) (lf 972895731106496662) (lf 3260741)) (node (lf 972865490711134344) (lf 846779546229620890) (lf 53332555702301) (lf 95667980976156)) (node (lf 123156108116112) (lf 1035945575462789254) (lf 136904835670185) (lf 126456320278586))) (node (node (lf 9597722763) (lf 12684992683) (lf 123709085556881) (lf 68727262249052)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 66526426865689) (lf 3260771)) (node (lf 102265051635858) (lf 139100906021045) (lf 53332555800609) (lf 12215148598)) (node (lf 1876137) (lf 15638012041) (lf 8389501005) (lf 15369617486))) (node (node (lf 918828891648401546) (lf 26391433527310) (lf 14228807826) (lf 3227907)) (node (lf 3691175955) (lf 12282380438) (lf 123709622493337) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 581699) (lf 126459139874978) (lf 16644333688)) (node (lf 100617059377319) (lf 128656686538890) (lf 7315726385) (lf 136354475212896)))) (node (node (node (lf 4764852231) (lf 15637749897) (lf 44535523139599) (lf 68727597867093)) (node (lf 927837190347636870) (lf 97318457409680) (lf 1761367) (lf 3162411)) (node (lf 48932092846103) (lf 32989308665898) (lf 1810525) (lf 10201096216)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 12214640694))) (node (node (lf 110511187370119) (lf 129205167055019) (lf 5436465169) (lf 136905641238745)) (node (lf 5570224147) (lf 819754100241744018) (lf 118211594469526) (lf 3211591)) (node (lf 1946378251) (lf 4094124077) (lf 123709890928797) (lf 113260167282716)) (node (lf 811043) (lf 7047028807) (lf 59380809351242) (lf 13825065027))) (node (node (lf 10403045515) (lf 11879686285) (lf 1008921229322190992) (lf 139104664527069)) (node (lf 99516339626131) (lf 1499191) (lf 103971162662587912732344344) (lf 3342697)) (node (lf 3394471143134332141588) (lf 139100905971869) (lf 53332488683552) (lf 13825761358)) (node (lf 1026919682631073954) (lf 7181279307) (lf 139104127639725) (lf 138552290541646))) (node (node (lf 1140973575) (lf 11745452199) (lf 6241820755) (lf 3350935)) (node (lf 5838659591) (lf 3825655861) (lf 136904298930329) (lf 102264245534736)) (node (lf 2214780943) (lf 11953940565911115726914) (lf 860261) (lf 102266258800686)) (node (lf 100617059360903) (lf 6241787981) (lf 7248609328) (lf 15704342629))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16913309820) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 14832738507) (lf 6644457523)) (node (lf 5301723147) (lf 3288719401) (lf 7852499029) (lf 3277079)) (node (lf 118207768879251) (lf 3825639449) (lf 9150562459341049888920) (lf 9664503824)) (node (lf 1745010702) (lf 1876173) (lf 1941733) (lf 11677769774))) (node (node (lf 11208302727) (lf 58827831877675) (lf 43985767284750) (lf 1117027413064843444)) (node (lf 114910844559501) (lf 32439150206995) (lf 48384350765078) (lf 3309875)) (node (lf 119307280507017) (lf 103916399648923) (lf 8389369941) (lf 15369175064)) (node (lf 6509830161) (lf 127008023060679) (lf 66527500755017) (lf 138550679928886))) (node (node (lf 1138699) (lf 4094009387) (lf 6510223377) (lf 16712007896)) (node (lf 12013707411) (lf 7852171315) (lf 53332287348809) (lf 3342673)) (node (lf 221203) (lf 4094074909) (lf 139103053652125) (lf 126454307012636)) (node (lf 368681) (lf 14564270279) (lf 1062978719843958954) (lf 15435874371))) (node (node (lf 13624500363) (lf 8707709976289488486540) (lf 5839167571) (lf 139104597278908)) (node (lf 1237015) (lf 30790016974886) (lf 123709622509769) (lf 3277173)) (node (lf 121506572230805) (lf 4094107681) (lf 123709823844560) (lf 1876003)) (node (lf 30239724199943) (lf 99740291179273090748661770) (lf 1925327) (lf 128657222615126)))) (node (node (node (node (lf 1204363) (lf 136355146301546) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 15906513101) (lf 6577340466)) (node (lf 81605370723237347941498886) (lf 401453) (lf 14295916693) (lf 3260709)) (node (lf 118209782145171) (lf 8120639513) (lf 6241804315) (lf 138548129792016)) (node (lf 6509830173) (lf 47834058006599) (lf 56631493189671) (lf 136351119769646))) (node (node (lf 13355835527) (lf 90067113590792198824411146) (lf 1712209) (lf 66528306077753)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 119311441649815) (lf 3178821)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 68725987057749) (lf 138548666662936)) (node (lf 123705863905425) (lf 127008023044231) (lf 108807751456828358694338600) (lf 123157785346106))) (node (node (lf 2885902347) (lf 7315267629) (lf 123709085573321) (lf 68727329366077)) (node (lf 12013756563) (lf 7852236853) (lf 66526426882073) (lf 3277149)) (node (lf 102814874558611) (lf 8389107741) (lf 1135028616360984732) (lf 11677319203)) (node (lf 1482915) (lf 15638077641) (lf 7315742765) (lf 117661569302606))) (node (node (lf 112710479093899) (lf 26941189316623) (lf 679955) (lf 3162371)) (node (lf 3691192343) (lf 100617327796375) (lf 119311441666201) (lf 3187075)) (node (lf 8117288054694580748428) (lf 4026990624) (lf 1013430876934635680) (lf 15704342563)) (node (lf 88858040197222780681601030) (lf 129206509461643) (lf 1695919) (lf 15369764960)))) (node (node (node (lf 1105927) (lf 15637749927) (lf 15906480269) (lf 8121131061)) (node (lf 113809185431687) (lf 97318524526737) (lf 16443482325) (lf 3211559)) (node (lf 963870385950048390) (lf 33539064487963) (lf 6174687258) (lf 95667712540696)) (node (lf 270353) (lf 47834057990151) (lf 56631426072614) (lf 113261912113206))) (node (node (lf 7305658333200028598407) (lf 102815948431499) (lf 5436465225) (lf 66528238960696)) (node (lf 1204243) (lf 100617462112403) (lf 118761685926038) (lf 3293509)) (node (lf 972865490711117960) (lf 102816283967642) (lf 68725987057693) (lf 100066027552796)) (node (lf 319523) (lf 1646665) (lf 1049465172316979368) (lf 128655343566906))) (node (node (lf 10403029131) (lf 11611234445) (lf 123709085524113) (lf 68727262249020)) (node (lf 46732801122323) (lf 16443154611) (lf 66526963769417) (lf 3309923)) (node (lf 102265051635850) (lf 103916399599773) (lf 53332555735073) (lf 12482723875)) (node (lf 1482925) (lf 8560262142083443769480) (lf 8389500973) (lf 126457662455886))) (node (node (lf 918828892453707914) (lf 26391433494542) (lf 14363025554) (lf 3260675)) (node (lf 5838659603) (lf 100617260679318) (lf 136903762026649) (lf 9663963152)) (node (lf 8117414157133615890572) (lf 614467) (lf 128658163130530) (lf 16912449571)) (node (lf 96218610196615) (lf 1679437) (lf 7315529777) (lf 138553498501216)))) (node (node (node (lf 2617434119) (lf 1044931881915957384) (lf 44535523106831) (lf 66528305913909)) (node (lf 1187857) (lf 97318457376912) (lf 48934106587159) (lf 3244331)) (node (lf 88520954929301) (lf 32989308665882) (lf 6510321749) (lf 113259898847256)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 1908841) (lf 15369420854))) (node (node (lf 92919001391241) (lf 129205167022219) (lf 6510223437) (lf 136905574121688)) (node (lf 3422773267) (lf 837768498751226002) (lf 1777753) (lf 3342663)) (node (lf 3959660571) (lf 4094124061) (lf 139103322218701) (lf 117658213859356)) (node (lf 1368227) (lf 5973352521) (lf 59380809351210) (lf 14362001475))) (node (node (lf 11476787339) (lf 15906250925) (lf 1008921229322158224) (lf 139104664527037)) (node (lf 99516339658901) (lf 31339772796967) (lf 103972048106303450790821912) (lf 3178861)) (node (lf 3394471143134332141580) (lf 139100905906333) (lf 53332488618016) (lf 14362001443)) (node (lf 1368103) (lf 7181295691) (lf 139104127393965) (lf 123159664394326))) (node (node (lf 3154255887) (lf 792729753094504590) (lf 7852433491) (lf 3162383)) (node (lf 5838921751) (lf 3825655849) (lf 136903761928345) (lf 9664225296)) (node (lf 1812127759) (lf 1679561) (lf 893029) (lf 11677491246)) (node (lf 127005875364007) (lf 7315529805) (lf 7248412720) (lf 15705350250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1be240ac57f0bb1 0x108a40bc2950516 0x1fd43ed88198872 0xdd41bd85909037) (w 0x6dc0de8592903b 0x20861e6838a903f 0x1802411c2950e19 0x1fc13a4825902e)) (q (w 0x1fc42d087f4904f 0x20ae26d87289053 0x5340c0482d8b42 0x20c63dc819b105f) (w 0x20ae405882b0fe1 0xdca419c1390661 0x5343d74835852a 0x20e6277838a906f))) (q (q (w 0x18d241dc19b0ac1 0x5343da483d8b42 0x21062028820907f 0x210e22684510715) (w 0x1a34422c6ed0dc1 0x211435948478bb2 0x9ca2ecc37d0bb2 0x7f417c484583d2)) (q (w 0xcca425c1091093 0xa2c1b9484d8272 0x214607382f4909f 0x12ea429c1df05f5) (w 0x5340c148558216 0x20962d0882490af 0x1c1242cc22904e9 0x180242dc19b032e)))) (q (q (q (w 0xdcc2b0885d8c66 0x218618182e690bf 0x17f2431c34106d9 0x12ea143c2870b5a) (w 0x20ca432c3c5079a 0x96433248338672 0x1bb4359486784aa 0x21ae278864690d3)) (q (w 0xcc2436c46b0955 0x1d8400a486f86b6 0x1ebc1ad87f690e3 0x21d63bc801490e7) (w 0x523b2c7650029 0x19f435c47598eb2 0xe2a43bc69306fa 0x15b429f853b089e))) (q (q (w 0x112c2b548798ad2 0x13ec27a838b0a7e 0x14ec1c5487b90f2 0x139441c487d8a7e) (w 0x55c00781549073 0x55e225838a82ab 0x1da61c587690029 0x21fe2c385890cc5)) (q (w 0xe2c313840f0cc5 0x1d563aa80149103 0x220e3cc83030fd1 0x1e92442c1ff05f5) (w 0x221e3cd87990992 0x1fd2444c4f10c85 0x1a2a445c79b0606 0x1aa60e486a90de2))))) (q (q (q (q (w 0x1e7c3cb887b0f4d 0x1f8c3b081dc911b 0x223e357837c8ec3 0x22462c385890cc9) (w 0x1de6403877903b9 0x19f60e4867d0d25 0xb2e1be82cb0d72 0x1a4e0df81c305f5)) (q (w 0xc7a423c8470391 0x11ac28b4893855a 0xd0419f874c912b 0x22661a78370912f) (w 0x226e3da833f0e8d 0x227639a834f0f21 0xc4244fc5a10b29 0x52188c8010d52))) (q (q (w 0x1a4c00a46a98ea2 0x1d763ae80148d27 0x392450c5710fe5 0x5043a048a385aa) (w 0x139423884b6914b 0x80e0df8202914f 0x1d1a454c2d7057d 0x162432048ab827e)) (q (w 0xaec17a48ad8b0a 0x13243c748af820a 0x14b43fb48b18f06 0xe1423048b38e82) (w 0xa241b944618702 0x16402f80aa916b 0x22e63098658916f 0x1a2445dc6ef0cdd)))) (q (q (q (w 0x8ac45ec1c9000e 0x185431c48bf844a 0x230e181880e9183 0x19be338866f000d) (w 0xba2338c6130c19 0xc0c39648c5855a 0x8a43c748c78602 0xc0c3bd48c98f72)) (q (w 0x233615683229197 0x15d2467c1e90b2d 0xdca2bac1c50b06 0xce433348d18606) (w 0xab430748d38c22 0x235e249862691ab 0x236633482d90cc5 0x189a46dc2d70c4d))) (q (q (w 0x2376334866305b2 0x19a246fc2290b81 0x167c2c848e18b92 0x1b0637786c091c7) (w 0x196a472c6130fb9 0xf1c1d948e78b96 0x11d2474c4bd096e 0x172c2ff48eb8016)) (q (w 0x23be248838a91db 0x23c601680350859 0xfca479c4930715 0x139c1c548f580ca) (w 0xeac25e48f789c2 0x23ee27c838a91f3 0x15d247ec2a105f5 0xa7247fc5c70bca)))))) (q (q (q (q (q (w 0x191a14ec29f03a2 0x122c23a429f8b3e 0x55e22781569203 0x1aba38ac7150029) (w 0x1abe1be80071176 0xa8e15182ab1179 0x22ee25b848b0ad1 0x11d20e5c1cb0029)) (q (w 0xf3c1c5490381a2 0x241e2448474920b 0xbc484c4bd0976 0x15b420685689217) (w 0x15ac4208568921b 0x21de43b81c89083 0x243e2b583cd0ad1 0x198a488c3390cd1))) (q (q (w 0x16d431f49138926 0xec61e383b0922b 0x152e2a583850a99 0x21522a6c4470ac1) (w 0x1fc37d48559072 0x199c3c849178ef6 0x103420a80ae9233 0x247607881809237)) (q (w 0x18e248fc2b705e9 0xf8435749218c26 0x13a425b492387b6 0x249e1a7836e924b) (w 0x159c2b481ad08b5 0x183a494c3850702 0x16f218dc5c30636 0x21a4362492b8b96)))) (q (q (q (w 0x1aba434c44906fa 0xe2a232c46d08ca 0x23ea496c4fb09ea 0x50428c48fb89e6) (w 0x602498c3df125f 0xea425e4933827e 0x24de0468182926b 0xf9c33d86ad0d85)) (q (w 0xc3c31d4939800e 0x110c2fd493b8e2e 0xce4199493d8b46 0x250621c85fa927f) (w 0x80a4a1c4350ac1 0x65438b49458426 0x252629b855c928f 0x1e444a5c35b0e69))) (q (q (w 0x24644a6c5230a4a 0x7e417c49198a46 0x2546291855c929f 0xdf248cc51d1231) (w 0x4c438b46b98d72 0x25562d0859092a7 0x12da4abc10d0e2d 0x15724acc4b30066)) (q (w 0xecc259495b834a 0x10e42ff495d92b2 0x2586274864292bf 0x80a4b1c4e90acd) (w 0x259617982f50062 0x6024b3c14d0645 0x103c2b3496981fe 0x25b61c5896b8826))))) (q (q (q (q (w 0x23ec4b7c48d0c85 0x6bc38b49718716 0x18ec40b830f12e7 0x33417a49758bfa) (w 0x25e62d9864692ef 0x251a359c6b306f9 0x1d463a88015020e 0x148c4bdc19b0abd)) (q (w 0x25fe10b85b692fb 0x1be24c0c6110cb1 0x53428c4983835a 0x10f44c1856e930b) (w 0x1adc1be4983885e 0xc3c0ce836e8d6f 0x262612785d8930f 0x1df24c5c4e912b9))) (q (q (w 0x252e0a681411296 0x1e2a4c6c0ff05d1 0x20f43c5498f92aa 0x232c18789569323) (w 0x264e331879092af 0x157a4cac51d0a46 0xe5421149978a46 0x266e1ca88189333)) (q (w 0x145a4cec3a90965 0x268639a899f8282 0x109a4d1c0810305 0x61407384bb071a) (w 0x269e1808372934b 0xbca4d2c0811349 0x228a4d4c2f50062 0x70c15f40c7818e)))) (q (q (q (w 0x189e2c48626857f 0x15da314c5890c51 0x70c15e41c5838a 0x9060e08240857b) (w 0x16da2bbc5870bc1 0x161c2f145b78b0a 0x178e0e188a88bc3 0x236a451c58911ad)) (q (w 0x6e411848a98b12 0xe861ba83a08463 0x8ca1f3c37707cd 0x15f42d742338372) (w 0x18862c086208b5f 0x7ba159c1bb0565 0x6e411741ef836e 0x7ce0db81f2845f))) (q (q (w 0xe7a0f8c1b703e1 0xdd41ce439f86ea 0x15ce0de8572873b 0x253a453c107114d) (w 0x1dcc18848d78212 0x236e29e89288623 0x22fa494c3771271 0xddc49148bf8372)) (q (w 0x11961bc84649247 0x1a440c87f1101 0x19ec00346798cf2 0x19ce33980068cf7) (w 0x1a33ac675000d 0x1a240e440078cee 0x1a2634581c88cef 0x722345c68d0391))))))) (q (q (q (q (q (q (w 0x1a440e4468d8d1e 0x1a3e358837c8393 0x1b4a1bec6b506f9 0x1bbc35d46918dde) (w 0x19fe377867e8d63 0x1a52341c6ef0d05 0x1bbc34e46958dde 0x19ce37886728d3b)) (q (w 0x1a3a344c6f10d11 0x1bb433a468f8de2 0x1a2e376868a8ceb 0x1b52359c6ed0d65) (w 0x1b9434c46b58dca 0x1e37280068d33 0xdf2346c6e50d19 0x1b4433c437d8dca))) (q (q (w 0x1ade36886b68cf3 0x19ea351c6ad0d45 0x6fc00a467b8d5a 0x73e0e78014837f) (w 0x520e0c1c10029 0x73400a41c38386 0x1ab63b68014839b 0x5235dc7330029)) (q (w 0x1dc400a46d18eea 0x3600681dc802b 0x772008c01103b9 0xdec2b940138026) (w 0x160c0e241dd8af6 0x15ce24688a8838b 0x1b4e26684c30d6d 0x24ea17bc2f70ef5)))) (q (q (q (w 0x10a236ac4bf09d6 0x1b9628d84ab02fe 0x18da376c3df1331 0x17f432b86ef86ca) (w 0x1cce01382028de3 0x1db6008800d0385 0x21da3b8c33f06dd 0xc3c1b94775877e)) (q (w 0x169c2d488769153 0x24ee03182409273 0xcdc19882550481 0x1964419851684ab) (w 0x253e0ef82f89067 0x1e324ccc14112d1 0xa542ff49ab9256 0x199c1318576935b))) (q (q (w 0x114c40b85fe935f 0x19f24d9c42f1363 0x22741b849b5869a 0xe3c35749b7902e) (w 0x14b449849b9872e 0x26f64c187349377 0x150422a81ad0ad5 0x2706107867c937f)) (q (w 0x1aa24e1c28106e1 0x1aa60088013001a 0xf7c4e2c0810849 0x115422586f90f02) (w 0x1e324e3c78d085e 0x205c1b849c991ce 0x27361d784bc9397 0x14f428e889d0cb1))))) (q (q (q (q (w 0xe2c29d87910c26 0x11bc49149cf8f12 0x274e1c6842293a3 0x267a4e7c9cf0f1d) (w 0x275e3c189d588d6 0xe2c24b84910c85 0x24724e7c9cf0f12 0x19624ecc7170282)) (q (w 0x172c32a4345868a 0x20cc150860c93b7 0x3c425349dd8efa 0x6ac38b84cf13bf) (w 0x116c0d789d893c3 0x133425249d98312 0x3dc07e84211246 0x278e28d81810306))) (q (q (w 0xce444e848d0ccd 0x604073836f096e 0x6bc38b8141061e 0xe2c46d845b0e6a) (w 0x15a40c485670f12 0xd3c32c49e5939e 0x6024f3c6130a5a 0xd6c33349e981ce)) (q (w 0x255c187895293d7 0x255e4e7856892a7 0x272c2e489110f21 0x276422989b313ce) (w 0x273c23589e10e6a 0x17ac3c549118312 0x1e0c4f28453104a 0x273c2b3842f1222)))) (q (q (q (w 0x1cd2412c78f12ae 0xa8442849118282 0x272e18789209367 0x279621280490a35) (w 0x27b638b84bf13bd 0x13843c1846b09ea 0x20943c4838b13df 0xe5c1c78922904b)) (q (w 0xe2c4f7895693e3 0x3dc49149578f12 0x27ce0a0818293df 0x21da1a2c52d0689) (w 0x17ea4fac5d70baa 0x116c2b349f78b96 0x1e241c584f313f3 0x262c4ec878293f7))) (q (q (w 0x17940d689710e6a 0x273c2b3895713f2 0x20943c4838b09e6 0x262e311864292e3) (w 0x27ec0d689bb0e69 0x1e044ab8825139e 0x26be4d7866292af 0x27ee3c889d98c46)) (q (w 0xe2c41289cf12ae 0x255e4b8878d0f12 0x25c633d86bf073d 0x26b24fec1390301) (w 0x159c22986f9085e 0x255c2f3878d0b96 0xe2c41284f3139e 0x255c2f389fb0f12)))))) (q (q (q (q (q (w 0x1e241c58825139e 0x273e23184b692af 0x145a4fdc34106e1 0x264a4ffc1410a5a) (w 0x255a4c9c6110c26 0x34c4bb4a01921a 0x1cd44f3879092ef 0x255c3c4854110fa)) (q (w 0x205c45487169407 0x2202454c1890356 0x1cd44f3879111b2 0xe1422a840f1152) (w 0x2682440c78f12ae 0x145a46cc7350a5a 0x14a60a089e30a52 0x1cd24d0c2d90c4d))) (q (q (w 0x1e0c23589e10a52 0x280c440856693c7 0x22a2440ca010f1e 0xa8419848a9835a) (w 0x31407149e78272 0x12f2500c17702e6 0xd144ee4a0388ea 0x150439a851d0c26)) (q (w 0x13ac4e5871693bb 0x277423587831397 0x17944e349dd897e 0x15ac4ab84bf1322) (w 0x1e3c4ab89dd0c26 0x27761ef8514938f 0x268633189a10cd1 0x255c29f840f0ad5)))) (q (q (q (w 0x14fc1c2878911ba 0x22044e3879112ae 0x1aa63c486a8938f 0x19a2502c1a30ab9) (w 0x232a4a6c51d129a 0x18e430682a105ea 0x1e0c25380e71326 0x13c05c867a9197)) (q (w 0x281e1ef85c10a36 0x2ec49189e50cf5 0x172450381dd0c1e 0x1adc35c86d71196) (w 0xe5c28e85210a3e 0x129c2ad8395071e 0x1dfc3c38439094a 0x1e0c23587810e9e))) (q (q (w 0x27963c787851197 0x20641d0c01d0741 0xc82503c439084a 0x7243be8339048a) (w 0x184430b89190cce 0x246628e874f0f0e 0x2464504c50d0c11 0x281c1ef851103ba)) (q (w 0x1a3c35b86bd0dae 0x17fc2d085ad0b56 0x14843bf87870bf6 0x18e248cc4390a3e) (w 0x26844c9849b12a6 0x1e3c48c85c9132a 0x1e043c2851d093a 0x10e42ad499393ca))))) (q (q (q (q (w 0x282e0cd855c93cb 0x264e3c887851326 0x126c19c895306dd 0x1e3c4ca89a10cd2) (w 0x172448c49538a3a 0x22c42aa878f12a6 0x1afa4a9c78f0992 0x11bc024801d0cf6)) (q (w 0x146440c8425140e 0xe2a503c4390a2a 0x25ea2a2c5450a8e 0x254c3c0897b8872) (w 0x1e443c289930f02 0x10e425f855a92a7 0x127446549938f0a 0x1e3c3c284bf1232))) (q (q (w 0x124c4d048cb8f02 0x1e1446585c9132a 0x1e443c089930a3a 0x268424889129197) (w 0x232e46589529227 0x146a18dc31b0a35 0x254e2358919829a 0x19524c9c1a506dd)) (q (w 0x83431b49958c26 0x772506c5ad0c02 0xb2430586370b42 0x1b5c50681c9058a) (w 0x19642eb85d50d6e 0x279426b84d10caa 0x184c4ed84390c26 0x106c4654a0d8a46)))) (q (q (q (w 0x1d3c3c78a0d0aa2 0x217a465c7870efe 0x1cd438b81a9102e 0x157c2b0852509b6) (w 0x118c2594a0d8312 0x10e450688ca941f 0x33423a48cb8f1e 0x108a506c4bb0966)) (q (w 0x12ea1d0c4250742 0xfec2114a11821a 0x6433d4a1387fa 0x28562138423009a) (w 0x2b250bc2e10565 0x42c4a34a198816 0x4444e647518ea2 0x18042018988928f))) (q (q (w 0x27362d089898bf6 0x286e20183fb0b79 0x276a36ec67d0db9 0xebc25d4a1d8c26) (w 0x288616982bc943f 0xcca511c3370666 0x289e11f8a2582a2 0x232c3c289e1138d)) (q (w 0x243c3c1846b0f1e 0x1e143c1846b13c2 0xd1439a878f1196 0xd163c787910c26) (w 0x183428b83170cb1 0x1e0c23583450a3a 0xd163c787910c26 0x11ac514c3df1231)))))))) (q (q (q (q (q (q (q (w 0xd161a2877c9457 0x28b6149830d10c5 0x1e143c789e111b1 0x23663c1846b1196) (w 0x271a4f0c3950949 0x1e44465878511b2 0x243c28e8832945f 0x11ac30682a111b2)) (q (w 0x1e0c4658785145e 0x1e3c3c88613068a 0x1cd440b8898868b 0x20ce0c481ab035e) (w 0x236639a889d130d 0x1be439a81a1136d 0x68446c89728343 0x236614781c88343))) (q (q (w 0x17ea0d0c8a90341 0x272a454c4330baa 0x6842b44973897e 0x232c3c2834512e6) (w 0x28324c3c78f0f22 0x28324dbc381078a 0x15b21d3c381074e 0x150441289cb936e)) (q (w 0x25cc0d08659113a 0x1e3c30989870a3a 0x232c3c283450f22 0xd1607389ce8343) (w 0xa84412c4630c19 0x25ce0ee8608913b 0x272a4c3c90f138d 0x1cd44ea878309ce)))) (q (q (q (w 0x261c28e887d0a86 0x232c3c281a10f12 0x1adc30b88d8930f 0x16ac460863906e6) (w 0x1e1c4ba830f0b5a 0x23060c4874f0efe 0x1cd437c81411345 0x62428381ab035e)) (q (w 0x232c3c28957070a 0x1b542fa837292eb 0x12fc0c488c1061e 0x22044ba84eb0e2e) (w 0x232c3c2895707ee 0x278a36ac9870f1e 0x232c3c2874f0f0e 0x22064c381890f1e))) (q (q (w 0x220427389b70acd 0x1b5646587850daa 0x1d3c3c3846b0a51 0x248a294c78f0312) (w 0x604234846f01da 0x1c5c0a085170a32 0x6243a78787035e 0x10f414a86009103)) (q (w 0x168444086f91183 0x14a43c183a70f16 0x150c2b283b70e6a 0x261c36a851d10fa) (w 0x232c3c281a10f12 0x30c07241a18f1e 0xdba061c135026e 0x1baa294c63911a6))))) (q (q (q (q (w 0x1a7c11845658cfa 0xac430646d58d16 0x232e25f86429103 0x138c1c548d38aba) (w 0x44450f497589da 0x13fc27b838a930f 0x13fe25f855c89ef 0x271e248840d1041)) (q (w 0x190a4e5c5b10c8d 0xa7c4c449d58c52 0x157c2b08481098e 0x278e325877f0f0e) (w 0xbe250fc34106dd 0x191c517c4bb0b36 0x12fc41d4a31821a 0x190251ac4391467))) (q (q (w 0x19e434d4a378c4a 0x11f435c469b83de 0x17741ac86689473 0x18941aa86669477) (w 0xccc06782bc947b 0x1e40574a3f865e 0x19dc34e822e9483 0x1e4421c897c9487)) (q (w 0x118c25c497d8f0a 0x291e16c8628948b 0x19a2524c9790d51 0x2922525c5dd06be) (w 0x1cd452586430c4a 0x25f44bd851d0a4a 0x17ea524c1a10f0a 0xc82526c5c9053e)))) (q (q (q (w 0xf84288869d0462 0xe4440a88190dbe 0x191c2cf89890bf6 0x1dfc3c38371051e) (w 0x1b7e21c851f0a42 0x1b7a4c4c03f0269 0x19a43be83390336 0x147421c8a4d129a)) (q (w 0x68432587850b72 0x1b7e524878b12fa 0x25ea4bec6250d51 0x255a36fc7850dbe) (w 0x28524bdc381070a 0x1adc1c784ab0176 0x1a6a524c6d70db2 0x81c00f82e507c2))) (q (q (w 0x12ac2ca84230176 0x183452481dd072a 0x18042fd864d0c12 0x149c29687351306) (w 0x1d3c3bf87870a3a 0x1c5a34dc8a908d6 0x15b435c8833098a 0x1dfc3c3842f086e)) (q (w 0x13140bf8426898b 0x20ce0a6877c898b 0x2e400f867b0989 0xe5425284ab0b2a) (w 0x145402885e50f16 0x167c454869b0a2e 0x16e43a7877f0c8e 0x11ac3c886df0342)))))) (q (q (q (q (q (w 0x16dc0e98628898b 0xf242f289610d37 0x13143c18647141a 0x131636f897b0342) (w 0xbda454c6250c85 0x184430682a105ca 0x171a172c1df01ce 0xb9432142f787b2)) (q (w 0x191c2cf859508d6 0x17943c583950956 0x2692172c1a108d6 0x115437c890d0312) (w 0x255c43e8963085e 0x283426287890792 0xb943c186df12f6 0x191c0d042e58342))) (q (q (w 0x27da172c2e5098b 0x167c3c685c78872 0xb943c28791098a 0xd741af86a88dbf) (w 0x149439a86690d53 0xeec50346f98a3a 0x1be44ee89e508d6 0x10e440c85fb0b92)) (q (w 0x1d3c3bf858b0b66 0x1b7c3c283df0342 0x1be6172878d0b3e 0xc6c116846f0cf5) (w 0x147c4a686b90efa 0x1d3c3bf87870a42 0xc6e2de85c90b86 0x19e4350814d045d)))) (q (q (q (w 0x277428c846f009e 0xe641c882490636 0x15c42c885c30b7a 0x1d3c3bf86f90f16) (w 0x1e14172878d07be 0x274a36fc59f0dbe 0x1b7c26246f9885e 0x147429689bc898b)) (q (w 0x277430186548dbf 0xf7c4d585fb0dbe 0xb943c685cb098a 0x1e440d086470b3e) (w 0xe5450687828c07 0xa7c2c846df871a 0x24464c189108efb 0x18042b38455102d))) (q (q (w 0xf7c235851b1222 0x21f44ab82e50f1a 0x244626287890c06 0x1e0c4b186f91419) (w 0x1e341ef81a11222 0x180c43e897b05ca 0x167c2d884c50f12 0x180e0d086470342)) (q (w 0x108c2c885f30b79 0x180c3c585710dbe 0x1e341ef84c512f6 0x11a44e842e585ca) (w 0x14945258734898b 0x28d417246038a3a 0x11ac4f046df8f0a 0x1c5c4ad87848df3))))) (q (q (q (q (w 0x13f44f6491189e2 0x1b7c274878308d6 0x277a0d0c2e50342 0x1e0c38b82e588d6) (w 0x1cd236fc4e909fa 0x147429286670d52 0x260e13186668d53 0x2aa4dec0ef0301)) (q (w 0x5e428b49d180e2 0x12fc48849d3894e 0x11ac4e9855c9223 0x1e14488878313bf) (w 0x15c42c84911897e 0x27b6103887693cb 0xfe412386190c36 0x19542fe893d0bf6))) (q (q (w 0x172c4d585930b7e 0x1e343c589c90ae2 0x1dfc3c385e70bd6 0x167c0d087810e9e) (w 0x281e0a685168c37 0x1e3230dc61b0f21 0x1e0432a85e70b96 0x18fc30887910342)) (q (w 0xe343be461b8c36 0x1e2c2b8898b141a 0x1e042f385eb0f1a 0x1e14488861b0342) (w 0x167c1cd85908c37 0x184405f863f0cde 0x28d62b886090c1e 0x182430782c70c41)))) (q (q (q (w 0xf7451a888e9493 0x179c2f5878d0f16 0x130428a851700a2 0x1dfc3c389df098e) (w 0x11ac0d087810e9e 0x24443c2861b0f06 0x24464ec838a8c37 0x1dec02382af0cf5)) (q (w 0x4343a886bf0c1e 0x12cc25d839d08c6 0x164c1c683bb0046 0x1e0c3a7877f0b22) (w 0x1294010839e8ea3 0x5340c349d9894e 0x1e0c45889de946b 0x26862ed89a093bf))) (q (q (w 0x179c3c04a4b8716 0xe8c5064a4d8342 0x17ac3c04a4f8702 0x36c06a4a518342) (w 0x12344a5866681b7 0x12ec25989e90916 0xe343a88791141a 0x6844c785a1143a)) (q (w 0x12fc24e878b0ae2 0x12da3a8c4db0e2e 0x1d445054a5393d2 0x9142df47518f1e) (w 0x8240e485cf0bfa 0x185c31d85930d6e 0x1684221843f0c2a 0x1d3c3bf87871322))))))) (q (q (q (q (q (q (w 0x277a505c78b0ae2 0x1af23a8c78d0ea2 0x29443a849df8d1e 0x186e30d8785149a) (w 0x1d4614782930cf9 0x7962d481e50b25 0x23ba2d4c0ff0309 0xe142804a55880e)) (q (w 0x1a941594a5786fe 0x296e150860e94b3 0x164252ec6b70dd1 0x8b42e14a5f8782) (w 0x186c291879094c3 0x10243344a638f0a 0x344064893494cb 0x164c0118590926b))) (q (q (w 0x14342de831b0be6 0x192c2b88a0b1492 0x110c35b86e90f16 0x148428f877f0f0e) (w 0x1e3218dc61b0f0a 0x298c2b0831b0bce 0x29440d087810f0a 0x118c2878a528637)) (q (w 0x167c31f86110c12 0x186c4c785910f1e 0x282e3c58571097e 0x164c2d08a0f1491) (w 0x1ac4374839d0046 0xe341dd888f0d6e 0x192c3bf87871416 0x186c28f852114c6)))) (q (q (q (w 0x12fc0d087830f0a 0x1e342f5878b0ae2 0x6843c0831b149a 0x180c4be86a89417) (w 0x2534419851a8c07 0x17ec52485c90b76 0x1e1430d851f0c96 0x180c323859f0f1a)) (q (w 0x180e3c2861b12f2 0x1e1453185b913c5 0x1e342b88a488d53 0x1ba4301878b0d52) (w 0x132445884c70d6e 0x11ac18d84bf0aa6 0x148428f8a0b093a 0x186c3c2877f0f0e))) (q (q (w 0x292218dca630c96 0x103c1c5460394ba 0x1aa6184867c8c37 0xdca419c3850aed) (w 0x22c62b0863b0bf2 0xc6a4a6c46b094d 0x129218dc7850336 0x3ac357478588d6)) (q (w 0x129c01083930c32 0x1c5c23587850c12 0x12fc27484fd0f06 0x3ae3a7877f0f0e) (w 0x91c30c83b913d9 0x16442c985fd059e 0x167c4e486550bf6 0x3ac2b386470a3a))))) (q (q (q (q (w 0x26ac1f283dd0b7e 0x1d3c3bf87870ae2 0x1e2418d897b02ae 0x1e342e585eb0f16) (w 0x1e440d087810bce 0x287450489aa81d7 0x3ac3c785710c26 0x179c3c685eb0f16)) (q (w 0x3ae3c881a10f02 0xf7625f86df0635 0x10b236fc87d1495 0x10244a5818300f2) (w 0x15ac46e86670312 0x25ec0ab895710fa 0x3ac3c481a10f02 0xa84179474f8636))) (q (q (w 0x11ac182860f0ef6 0x139c27d87830e2e 0x18ec1c681df0e9e 0x1684308898f0b26) (w 0x1e343c589910ae2 0xf743c785e70bd6 0x12fc18d81a10f02 0x147452789d687bb)) (q (w 0x159c2a1873510fa 0x1e244bd815707ba 0x3ac18d81a10f02 0x686249864081d7) (w 0x15b42b584f910f9 0xf7622588fa8637 0x18a23a7c25f0cc9 0x1e1e32087818926)))) (q (q (q (w 0x18da3c4c1430a2d 0xeac25d478b9116 0x19dc34e82328f1b 0x1e9c1ad87368f23) (w 0xcca4a5c5230a4a 0x1214165497b8476 0x574106824d0802 0x88413a415d82be)) (q (w 0x93627584ba82bf 0x722165c30f0f49 0x1006128830d0592 0x12162d585ad13e9) (w 0x19ea4bec6130f49 0xdba4c7c1450292 0x19624c8c3090692 0x26ae1a4836f059a))) (q (q (w 0x272614182850ced 0x275e0a3814b0cf1 0x278e2a0853d0715 0x149450249ed8ace) (w 0xcec183836e940b 0xa0c14281c89413 0xccc16983368507 0x283e19f83709417)) (q (w 0x1e7c00980110ea9 0x292e30986089493 0x2922526c30d0cf9 0xd6c1994a49801a) (w 0x24a6026892894a3 0x141628283810a11 0x15aa284c79f1491 0x26fc4964a4988a6)))))) (q (q (q (q (q (w 0x3740a7817094a7 0x5cc062817681bb 0x25c049875494bb 0xccc067832e94c7) (w 0x222c278872294cf 0x25c2164a698602 0x77c13b4a6b8756 0x191c34d864294db)) (q (w 0x29be30886448d37 0x1fda538c2d70579 0x32c0e14a739256 0x29de2e9865694eb) (w 0xbe253cc2471179 0xab41734a7b83fe 0x29fe06c813094fb 0x12ea534ca690f35))) (q (q (w 0x2a061d588f90912 0x80c0e982bf05e9 0x78c45e4a8385f2 0x104c2a44a8583d6) (w 0x1bf2543c6670cca 0x167c2fe4a89851a 0x200a546c6471517 0x1a7433b4a8f915a)) (q (w 0xdd44ef839c9523 0x2a4e2f587fa93bf 0x22f254ac28b134d 0x12ea54bc37b0af6) (w 0xc7254cc3d30792 0x291a54dc2e704d6 0x184c31b46618cc2 0x2a7628584b6948f)))) (q (q (q (w 0x1fc254fc22100d1 0x14f40ab4aa183d2 0x55c2b64aa38ada 0x2a9e52a856a954b) (w 0xc6a554c5df0cd1 0x77c47e4aab87ba 0x238e471863e91fb 0xed2556c2d3057d)) (q (w 0x15c43054aaf878e 0x23403f87009563 0x2ad61ca84269567 0x1e6a55bc08d0309) (w 0x3fc2534aa19542 0x2aee21c84249573 0xc7255ec28b0bf9 0x19e43504abf8682))) (q (q (w 0xaf41964ac1845e 0x2b1611d81c09587 0x19a433284970c4d 0xeb61d68036958f) (w 0x4ba564c359147d 0x17940e2403d807a 0xe0423a4acb8b3a 0x1d32566c4bb0766)) (q (w 0x2b32567c5230a4a 0x34c15f4acd920e 0x1ebc292873895a3 0x2b562f688e895a7) (w 0x109256bc3df0845 0x29d419b4ad987be 0xe1423a8a9c95b7 0x11d425b4a9d86fe))))) (q (q (q (q (w 0x2b7e309870e95bb 0x153e2b4890d0a9d 0x1e82570c3950f2d 0x104c2bb4ae38ae2) (w 0x22ce56788b295cb 0x2b963328ae50ccd 0xa640fb809504fd 0x115422b838a83ef)) (q (w 0x103443e854895cf 0x25fa2a4c4970a8a 0x2ba6320864307a6 0x124c1c0897f0c8d) (w 0x1dd2575cae90c52 0x92c10682c907fa 0x17f432b86550bf6 0x11741bf845e8eeb))) (q (q (w 0x117e21c855e88bb 0xa2c576c5a10bf9 0x2bc6020812e95df 0x285e16180bb142d) (w 0x152633285490cd1 0x2bce31283550cc9 0xeca57ac3df0a31 0x2bde23a8a0d0016)) (q (w 0xe2a57cc51d0cd1 0x1940ac4afb8b62 0x15141af866c95fb 0x2c062f585b695ff) (w 0x165a0d2c1a5134d 0x133c38d4b038ae2 0x13245474b058f72 0x133c3914a8f8fde)))) (q (q (q (w 0x132c3fa4b078992 0x1c82583cb070e5a 0x2b42584c7df09b6 0xe1422d4ad185ae) (w 0x11ac28d4b0b8702 0x2c1c58487e8961b 0x2c261ef8810960f 0x2c3e38f84cb0f9d)) (q (w 0x2c4625983c912b9 0xafa589c48d08e9 0x2c5617c82f30196 0x19b258bc42f0acd) (w 0x2c661c2853b0aee 0x26f258dc3d10085 0xf243234b1d8316 0x2c1a590c4b3163f))) (q (q (w 0x17fa591c4bf0c8e 0x1e5a592c51d11c2 0x16c03b4b278872 0x2ca647b856c80ef) (w 0x1e5a595c0df026d 0x21433d4b2d811a 0x125c3304b2f8d72 0x2cc606889008cc3)) (q (w 0x3724bfc58512fd 0x4c3b640dd86a6 0x26de1e689b68edb 0x2c8254bc1bd152d) (w 0x6e45604b2189da 0x2ba64568ae89583 0x27d257fc1d915fd 0x15f424249f58afe))))))))) (q (q (q (q (q (q (q (q (w 0x2a160db8a84890b 0x293a49cc57d1271 0x17bc56a44ed89da 0x15de12c857695ab) (w 0x2cce33a8681011d 0x164a59ac25110ed 0x8c0f74b378ae2 0x2cee1ca85949673)) (q (w 0x80a59ec46311d1 0x203215fc2bf0016 0x2ab259fc7dd072a 0x2ab617c82f30196) (w 0x2d0640685a11025 0xe041c2848b13f1 0x2d0e0fd8b1493f3 0x16ba5a2c69703dd))) (q (q (w 0xe4c23246dd8dba 0x1c1421e87d0968f 0x20242d0880e9693 0x4400986d09697) (w 0x146a5a6c803001a 0x184c3f54b4f87be 0x2d4e1ef85c296a3 0x54a5aac48d096d)) (q (w 0x3240a94b578016 0xf561ea804496b3 0xbc25adc3f30859 0x1e1c3234b5d83ea) (w 0x2d7e06483308f0f 0x18225b0c10d05e9 0x150447b4b6388d6 0x200c309880696cb)))) (q (q (q (w 0x1b44309887496cf 0x2d9c00680110026 0x2d9e15a876c90eb 0x1aaa5b4c013037d) (w 0x1940a946ab8d1a 0x25525b5ca670666 0x125c34d4b6d8ae2 0x2dc62d0863696df)) (q (w 0x4f609e813b0cf5 0x157a5b9c0ed0cf5 0xd5c5b34b75888e 0x23fa5bbc3370666) (w 0xcc17c4b7987b2 0x7e45b382f496f7 0x1d4435c4b7d8062 0x12f41e388ee96ff))) (q (q (w 0x133c4a648ef896e 0x2b1c41986269703 0xac17c483395ca 0xf34323402d805a) (w 0x13f408a43cf879e 0xad43144b8389d2 0x2e1e3448b44970b 0xbca5c4c10f05e9)) (q (w 0x7ec5b34b8b83fe 0x20ca5c6c2f505f2 0x133431a4b8f856a 0x25625c8c9f5090a) (w 0x2e4e3c08629091a 0x525cac3550661 0x1ffc0098011001a 0x2e6611a8a66972f))))) (q (q (q (q (w 0x2e6e009800d0381 0x4c008800d0eb9 0x7a43cb4b9d8faa 0xadc1794b9f8fae) (w 0x192627b86489743 0x1c825d1c3df0fa1 0x1e8a5d2c0ff01de 0x1d25d3c7930452)) (q (w 0x1d60bb817100ae 0x1ce25d4c081084d 0x2eb60a68bab8282 0x2ebe38d80f10f59) (w 0x2e9438c80f10f31 0x4c00686ac9763 0x202a5d9c7fb0022 0x10a25dac7a503d2))) (q (q (w 0x3fc1754bb7811a 0x9cc0258a789773 0x20542fe4bbb84ee 0x2efe1458370977b) (w 0x1782155c2ab05d9 0x2343e845e1882e 0x28d60468a349783 0x19e25e1c1930e45)) (q (w 0x18444654bc5810a 0x16242c2863e9197 0xe541ef8808978f 0x20425e4c427084a) (w 0x86414d4bcb90c6 0x1ca25e6c0b1015a 0x124c2834bcf8326 0x2f4628e81728a0f)))) (q (q (q (w 0x5345e9c07f0305 0x264e187899297ab 0x20f24dac3491369 0x135c35b4bd78c26) (w 0x17ec2b085cd09a2 0x2f6e025823297b3 0x14be299852f0d71 0x14ce1398bdb04ed)) (q (w 0xbe25edc4d71285 0x2f7e1008bdd8212 0x7ca5f0c28b0f05 0x7ce13982750036) (w 0x7c25f1c2b90661 0xcec5264be5803e 0xa2c1b8884f067a 0x2f9e0a78870949b))) (q (q (w 0x2fa633b869503e5 0x15740f984871079 0x1ae433b84d10d2a 0xdc41148a4d067a) (w 0x7ce427830d0612 0x164a526c30d13e9 0x2ce62d089551672 0x7c633b869503e1)) (q (w 0x2c522ecc4030bb1 0x135c4fa4ba19742 0x5243374beb89a2 0x2fbe27e864297db) (w 0x16fa5f8c0e70309 0x66c1b74bf38b96 0x2fde229856c97eb 0xd045fcc14d063d)))))) (q (q (q (q (q (w 0x294c5fb4bfb855a 0x15a429e8ae694a7 0x26fc4968bfd8ada 0x1f7c381873f17ff) (w 0x6240cd8197031a 0x30060c987210fc6 0x9fa601c2ad17f1 0x301e03c8c0583be)) (q (w 0x15b2604c5370abd 0x3ec3374c0b95ce 0x112e225892c981b 0x45a57cc5c915f1) (w 0x303e09a813701b2 0xba2608c43f16fd 0x55c2b34c13862e 0x1e262928788982b))) (q (q (w 0x19da60bc47f0c41 0x17b43f246958d2a 0x17a43f34c198ae2 0x307636c81dc9837) (w 0x307e3cc82ad0f59 0xc7a412c6111049 0x12c1914c21827e 0x60c07a80fb0cde)) (q (w 0x19dc611c14d0302 0x1d7c3f087bf05fe 0xa4c33b4c258f32 0x1d7c3f087bf1846) (w 0xcf419d8c2506e6 0x1eb460f879917f2 0x188c573856e983f 0x300460f4c2389fa)))) (q (q (q (w 0x309624a8176983f 0x2b9a613c4470bfd 0x30a62b4856b09ea 0x157a615c4390f9d) (w 0x3ec0c24c2d8a4a 0x30c614589fa985f 0x19dc5f6c14517d9 0x303607a8c0c9867)) (q (w 0xc7261ac5231171 0x23ec2b64c378452 0x30e629e854102ae 0x15ac2b6854111f5) (w 0x30ee14582768a83 0x305e3058c170c1d 0x19f434886eb03ba 0x185c3054c3d8cee))) (q (q (w 0x30fe36b81c903ba 0x9ca5e2c0891789 0xf042d74c418446 0x92c12885ff0bfa) (w 0x310e145836c8b5f 0x30d2622cbb105d1 0x1eb43f587df0682 0x1b2426f4c358fd2)) (q (w 0x260446944df8d1e 0x234e2b88bf28d93 0xd043ef85230d91 0x1b2661a87ad0fd6) (w 0x2baa4c0c07f0e05 0x1b2261acae905ae 0x183a364c7df0336 0x26cc0c04c478ae2))))) (q (q (q (q (w 0x312608288709367 0xa3c19d86951671 0xdcc1b785710526 0xb743af87e10fca) (w 0x2ce63d687e9183e 0x18942db83d30c85 0x10fc51c4a37946e 0x12fc33e85610aba)) (q (w 0x182c30486470552 0x167c2d185a50486 0x2ba42c987610c22 0x1efc58a81df03ea) (w 0x1f9460f875f0fc2 0x74c51b4a398f5a 0x10fc22181f29897 0x10b20f9c28b10be))) (q (q (w 0xce41b84c4d87b2 0xac43758c16989f 0x8240268a850cfa 0xdcc2e1885904e6) (w 0x1d7c3f087bf0ae2 0xdc419e833b0452 0xa2c315864b0fca 0x77c58a4c518fce)) (q (w 0x180262ac27318a7 0x15c42e14c578b42 0xce4592855e98b3 0x1f3c145843906e2) (w 0x316e2f485e70f06 0xc341848bd911b1 0x2ce421c85a106e2 0x17b42f787e50f9e)))) (q (q (q (w 0x1d7c3f087bf0f06 0x1efc0f948d98fd2 0x307c16e875f0fc2 0x23643d687e903e7) (w 0x10e41b2885e91b3 0x17b42f787cf1672 0x236646c87e90f06 0x1eb43f481f30fbd)) (q (w 0x1f7c62d87e711b2 0x23660fa8b1483e7 0x190c60c86251471 0x17b43f38561097e) (w 0x7cc2f787cf0872 0x28e63ef86c918b6 0xce451c8bbf0f05 0x2f6662887ac9673))) (q (q (w 0xa2c333862518a9 0x314428e845e98a3 0x2ce45ec85eb0f9e 0x7cc51c87830452) (w 0x307c3d68c5b0fce 0x1f7c0cd86c90fbe 0x1b26046885683e7 0x28e622981ad0a81)) (q (w 0x2f5404687030f9e 0x2ce63f1814d0306 0x243c5ff85db08b5 0x6ac334887b0ad6) (w 0xc3c39f87210a86 0xdc41b98339067e 0xbe25ecc28b0fc6 0x2ce439f4c5181ce))))))) (q (q (q (q (q (q (w 0x1bbc5764b39867e 0xf7c46f46ef8b42 0x26ce4d98bf891bf 0x1eb40a68341183e) (w 0x23ec2b44bf98fd6 0x6140ef8c5098ab 0x17242a1866898b7 0x317e19c873f18bb)) (q (w 0x16841b88a0f0bfa 0x31863f485ed0fca 0x317a5eccbd90fd1 0x1f945778371141e) (w 0x237a62fc7e90bd6 0x1cfc2a186690b92 0x1f3c5df8339067e 0x1e0c5ec87e718be))) (q (q (w 0x1eb45fc81f318c2 0x1cfc62e85bc97b3 0x30641b88a0f0672 0x17a43e787e707be) (w 0x2ce41b84c5d8bde 0x1eb45ec8c5d0f06 0x164a0f9cbf903e6 0x17dc2fa8425180e)) (q (w 0x306462c82210b7a 0x1f943e787e707be 0xa042f685ef0bd2 0x30a20f9c1f317c2) (w 0x30040f94b39835e 0x2f66181873683e7 0x204a5f0c46b0ce1 0x11ac3064bf98a46)))) (q (q (q (w 0x30a603d88bc980f 0x2dda512c23b1449 0x279c1744c5d82a2 0x317e03c818493cf) (w 0x1ae2630c9c3015d 0xde42554c638a56 0xe342164c6586ea 0xbfc148837298cf)) (q (w 0xd4635583508523 0xd42355c4bf1299 0xd3c39e4c69858a 0x31b601f813298d7) (w 0x191a637c2fd0ced 0x2040c24c718b6a 0x31d623589fe98e7 0x31de22384390e01))) (q (q (w 0x60263cc4a1084d 0x2244eb4c7b8282 0x31fe24b8b8498fb 0x1962640c6610c85) (w 0xb2c38c4c838a46 0x3c455b42cb918e 0x2e6e0088b9a918f 0xe2a642c611180d)) (q (w 0x127c28b4c878b6a 0x4c00881529913 0x32360f482769917 0x11ec1fc8089165d) (w 0x145c28c89f308de 0x14942af855d077e 0x323e39f8b2f8282 0x32262ae8c890301))))) (q (q (q (q (w 0x15740c0850f094d 0x324621f86ae8a1f 0x324e0f483951605 0x1bea64ac4390ac1) (w 0x257a64bc70d0606 0x6fc179495f8516 0x31424d80e49933 0x3960eb82bc818b)) (q (w 0x31a64dc5230e1d 0x1740a940c78936 0x14d429886b8993b 0xccc53381528a63) (w 0x29b653682f88a6b 0x29b264fc14d1911 0x8a41914ca181ce 0x329611483209947))) (q (q (w 0x329e2c0857d0c69 0x1aa629886a906dd 0xbe2654c31904e9 0xa845b04cab821a) (w 0x32be0a386ae995b 0x32242af81471921 0x1582648c4c1098e 0x32ce2638cb18886)) (q (w 0x14842af83f90a31 0x32de11b8332996b 0x1efc3f0875f191d 0x25c10083ac991f) (w 0x2f9a1d6c0390212 0x1c40564be782a2 0x32ee03881729973 0x2e525abc00916ad)))) (q (q (q (w 0x14ba65ec01116ce 0x31c09b4cbf936a 0x33064a887a6818f 0x5ba661c14d0f25) (w 0xd7c65d4cc580e6 0x106452e8afc9977 0x331e070816e95fb 0x3262664c0df0259)) (q (w 0x85417c4c998386 0x333629088769997 0x9e2342c6850205 0x2342667c1b9036e) (w 0x53c3b24cd18516 0xb3432b4cd382a2 0x335e03580ac99ab 0x23b257ecafd02e5))) (q (q (w 0x68c44c4cd98872 0x1464262851699b7 0x33760ef8272898b 0x203259dc1e91675) (w 0xe542cb4cdf8a46 0x338e2e587d899c3 0x1d2a672c3530ec1 0xc0c3ed4bd997b2)) (q (w 0xc0c5a64ce78f2e 0x38409845098a12 0x283e0d18a0e99d3 0x183a4a1c4c71285) (w 0x1ae2675c2ad08d6 0x8543994ced8a3e 0x1cce2918810842b 0x2aa54dc2ad1535)))))) (q (q (q (q (q (w 0x33be09384f700da 0x4d2678c25f0155 0x32442ae4ccb9996 0x19ec65a86b89923) (w 0x214044817d02fe 0x129c5a384a899e7 0x33d61148966968f 0x24c267bc18f165d)) (q (w 0x12fc52249318a4a 0x274e23589d2948b 0xf960a583e50a35 0x1ce267cc2531735) (w 0x2cda67dc7b71262 0x15c45a94cfd83d2 0x1e9c4dd873699ff 0x60a680c7970f46))) (q (q (w 0x2f543854d03827e 0x2dc43dc4bd58f6e 0x215c3dd4d058f6a 0x342604687aa9a0f) (w 0x1ce2685c21305f1 0x2542686c85713e6 0x3c42874d0f831e 0x63c388450f8996)) (q (w 0x5343dc4d11832a 0x345626d87b89a27 0x204a62dcc5b04ed 0x1c6a68bc72f09b6) (w 0x2acc0c24d159a2a 0x1cbc26587ea9a33 0x2a3e54787e29a37 0x1cf25e9cbd30e05)))) (q (q (q (w 0x6140c0808d0282 0x347e67187dc9a3b 0x34863ee8ce30cb5 0x5b40b9849901c5) (w 0x19542f986348933 0x34960ca850e9a47 0xbe425e803511d1 0x34a60a687ba9a4f)) (q (w 0x60403f814d0df9 0xe142854d2b830a 0x34be29187789a5b 0x204268ac82f1a29) (w 0x1ae2698c7bb0452 0x34ce21f844309a6 0x27525a1c1d31685 0x1e1c2db838107a6))) (q (q (w 0x166c50649d5856a 0xea61d484ba8b37 0x2da6008800d16d1 0x6140c0814d1a11) (w 0x1d3e3a78ae49a6b 0x12dc25e83c70a15 0x34de2d0863a8a17 0x2d564518b550c4d)) (q (w 0x2c522adcd230ab5 0x12bc1d8459b8b36 0x10e438f4d238066 0x337666e82f29a73) (w 0x80a48fc105123d 0xafc58a4d3b806a 0x111c47642bf92ca 0x34fe2788a309a7b))))) (q (q (q (q (w 0x1c743898725165d 0x2f42597c7111a22 0x309c3864bd180d6 0x2c41e88044984f) (w 0x20c3ed4d418156 0x101c47a4d438e1a 0xf5610e83d491eb 0x3122f0c2650bc1)) (q (w 0x32c5af40c585b6 0x1b762be86dc96bf 0x290a4fcc48913f1 0x6a45294a438372) (w 0x17662bf85d894a7 0x16ba5ffc1a917fd 0x6ec15141c7838e 0x16be4568aea8547))) (q (q (w 0x31ea575c8ad1869 0x4946774c35831e 0x1f5c472883c824b 0x17f42e5870a98f7) (w 0x3516129824099df 0xfc26a3c5cb0fe5 0x1eb26a4c8ff0bce 0x24845a04b05960a)) (q (w 0x30942b44d4b8c76 0x24b42b64c258a7a 0x353e21e8ab49a9b 0x1c344058d430fb6) (w 0x354663287be9a87 0x70a6a9c5ed01d5 0x13243d741c38576 0x1c52c47ad8f5a)))) (q (q (q (w 0x1f94267872894b3 0x355e309872e9aab 0x2c6e2b68b1b026d 0x35663fb84c90fd5) (w 0x356e2c9802313bd 0x11d20c5c18b0e81 0x317c13f49f993f2 0x16942d188769abb)) (q (w 0x35860298a429abf 0x1dd246cc1d311b1 0x23dc45d4d6393ea 0x273a45dc45515ce) (w 0x7d417949cf897e 0x359e1508cf49acb 0x227a3d6c7ad0f71 0x12ec17c838d03be))) (q (q (w 0x35ae47e85969ad3 0x12ec231838d0c1e 0xaec5c44d6d896e 0x6660cc854c9adf) (w 0x204c40785cb184d 0x35c62b88d6c984f 0x35ce3dd8bd70f69 0x20ac68b85a1148d)) (q (w 0xc3c4274d759a96 0x2bc03581b29aef 0xa2c1394d798166 0x1cbc5eb87289af7) (w 0x10bc6334bd7861e 0x15445eb8d749afb 0x1bc41648a4c97af 0x1c743098bbf1aea)))))))) (q (q (q (q (q (q (q (w 0x135c68b882d0e26 0x3ac5eb84db09a2 0x172c3ba4a4d8aa2 0x207440f87250e56) (w 0x136c268882b1a2e 0x35d45eb86330c62 0x66c52647758aa2 0x21da3bac7750bd2)) (q (w 0x18542e788778f9a 0x2034408883d15da 0x31ec2f389510eee 0xc2421f8443194e) (w 0x352c2b08c95061a 0x29360cd80eb0516 0x293464a85ef18f5 0x227417a4a4d8336))) (q (q (w 0x27d244ec10d096e 0x1cf24fac76f0f92 0x276c4fa85e7144e 0x1ddc43b49f599b6) (w 0x17f42bf825113ea 0x10fc3198631061a 0xce416485530872 0xa2c5df885f109e)) (q (w 0x21de07584d709a2 0x21c44fac10d0d25 0x21de26488af10ee 0x1f1c5ebc9b50d71) (w 0x16b42ea88b90ed6 0x17fc2be85a11682 0x15542ac828b0c02 0x3ac26b84d110ee)))) (q (q (q (w 0x1bc22acca4d0eea 0x1f943f385a10b96 0x31ee656860c90ef 0x12fc309889d10ed) (w 0x4346b848778992 0x21dc4068d591022 0x156425f85510bd2 0x18322acc775149a)) (q (w 0x21de44f861311fa 0x27ec30985f70cad 0xdc244ec80d0682 0x1ae40e48751067a) (w 0x207c41e84870d6e 0x329c44e85a1103a 0xc34184843f0886 0x66c6a585610aba))) (q (q (w 0x31ea44ec5591ae6 0x12fc25b84630c26 0x203426481f3021a 0x77c25d838d113e) (w 0x7cc08684bf05f2 0x156444e87750992 0xccc1ac8cbc8ab3 0x110c0448cae8eeb)) (q (w 0x6140c086150a42 0x227641e855d0ac2 0x1dd63ba82371979 0x23f6145843910bd) (w 0x1c7438987251139 0x2bbc2e4866a913b 0x184428e8339149b 0xa2c41e855d06e2))))) (q (q (q (q (w 0x32b66bb872898f7 0x32f62ac80eb18f6 0x1f1c3fc8cf70e8d 0x277c2c84d718ed6) (w 0x217c0448571087e 0xd6c51381850e56 0x23f4392828b165e 0x135c26884db0992)) (q (w 0x5445974d7381ce 0xccc2bb866a9aeb 0x11d41ad8a270916 0x136c2a88a9d165e) (w 0x12fc2a88b07096e 0x12dc17a85731aea 0x20b46b787151ae6 0x12fc26d8b071056))) (q (q (w 0x3ac2ac8551197a 0x8dc5c745738336 0x15641998331047e 0x2a7619c8bbe905b) (w 0x2b6a416c0eb105a 0x1a4a56dc1050382 0xa2c62783310576 0x70256dcadb01d6)) (q (w 0x70619983310576 0x20b62b9882d15b5 0x1574308851d1499 0x2a74526c0eb107a) (w 0x156407581511ae2 0x53c6b84adb905a 0x313c5264b2f8d5a 0x2b6c075828b165e)))) (q (q (q (w 0x6d2526c559105a 0x31220dacccb18da 0x4346474adb821a 0x2e3e10182f8965f) (w 0x12dc23a848f036a 0x3c0a88b2f191e 0x323a0dac0eb0aa2 0x2b6c3498d6f029e)) (q (w 0x12fc264882d036a 0x66c2b980eb149a 0x213c187889c836b 0x20b641787b48ae7) (w 0x3ac4168d150ae5 0x15ce0738047036a 0x7cc2648c7b1059 0x15640738573021a))) (q (q (w 0x33b22b9c1b501d6 0x157433d889d8886 0x293626d80e90ac2 0x2cd2597c00f1505) (w 0x207c18683090afe 0x213c577843f103a 0x16841458bbf10be 0x1042a28cba966b)) (q (w 0x2cba624c0ad179a 0xe2a2b9c1b50ae6 0x11442268545198e 0x2cbe03580931892) (w 0x15822b9c19b0ae5 0x40c2648c9f113a 0x293433d80070d0e 0x32d442b8089010a)))))) (q (q (q (q (q (w 0x1e16e814d105e 0x2cd426886151079 0x1a1e1458c570886 0x227606c81a90259) (w 0x1a343c68701d5 0x1ed43fc87c70ed6 0x6d434386ad016e 0x1e0cd80eb0ae6)) (q (w 0x154c2fd85bb1399 0x13442d0851b0a2e 0x12dc0f941b589ae 0x1c522b9c4bf0992) (w 0x2cba2ddc0c915b6 0xbbc6ae46878352 0x149422f4a4d81ce 0x14c2597c7cf0e7e))) (q (q (w 0x1cf42218b358ea2 0x1574653875b0f7a 0x117a624cc950ac2 0x1d7c3df87e1166a) (w 0x2eca59ac7cf0e7e 0xe340ef81f5113e 0x135c59a84bb05f2 0xc2462484bf0992)) (q (w 0xa042f78a4d06de 0xd541ac823b06e2 0xccc19b833906b6 0x19fc4474a4d8476) (w 0x23c221851f0cff 0x32542b0855d0a9a 0xdc41288aec966b 0x121c35c87510cfa)))) (q (q (q (w 0x34dc41e830d0612 0x329c2d0881d103e 0x2cd400c882c9893 0x31243e387b510ae) (w 0x1574653843f0886 0x43468a4b358ac2 0x253c44f4c6d81ce 0x1d4419d831e929f)) (q (w 0x154c337885f0176 0x32d428b888f0d72 0x20b442b814d0032 0x1dac3e387f90f6a) (w 0x12ec231838d129e 0x135c0f98c6d0ae6 0x2cd425f84c909a2 0x19fc047482d808e))) (q (q (w 0x9a4416467f8886 0x253e0038559149a 0x157421f84431891 0x17bc5974a4d8ac2) (w 0x25542bd81b4965f 0x12dc25d8463071a 0x12fc26489e9165e 0x6d62d0881d149a)) (q (w 0x10e4597c5ef0fad 0x6d43a385250abe 0x20b409c864b02a2 0x253c00382690ab2) (w 0xd645ae8012836b 0xaec0e08adb172a 0x20b643887210fc6 0x136c4168d6f1931))))) (q (q (q (q (w 0x1aa2416ca4d0992 0x15842ae828f0886 0x2d843f246a986e2 0x81435484c91056) (w 0xd6c1ac8b9b0e8e 0x70419b8b950672 0x1fe43fd86ad0576 0x1544416876b0f8e)) (q (w 0x20b60878d688d53 0x7cc41689f50e29 0x293425f84c909b6 0x253e64a8b2e905b) (w 0x15cc4fac0d31711 0x132441581f3021a 0x1aa441686ad129e 0x6d400385590aa2))) (q (q (w 0x136c2dd86928ab3 0x16ee3568a4d0992 0x223c00c86830205 0x1cfc65a89f30302) (w 0x134426b84b70fc2 0x293425f84c909b6 0x40e16e85a1103a 0x12da26dc8950fc9)) (q (w 0x1d1c29284db09fe 0x2dc09c814f0206 0x6d42dd80d10192 0x15cc4a741038ab2) (w 0x15642dd80d10192 0x1c0da8103105a 0x40e1ad81c0800f 0x2fc20dac19b000d)))) (q (q (q (w 0x13458644db80f2 0x24c1ec8a9e8ab3 0x15c43ed892b0b7e 0x203c03585cb19b2) (w 0xce43a58a27184e 0x202c4098bbf19b6 0x173c2b245738516 0x203c2b885bf182e)) (q (w 0xb241508221047e 0xce442783310666 0x8144008773177e 0x200c2b9864b0eea) (w 0x33722b2c78f1016 0x2efc19c832d0442 0xa2c2b286d10576 0x30c4409432d8f1e))) (q (q (w 0x16942d18ccc8acb 0x1534300855f0902 0x2a145dd4573888e 0x1a1c39680e90616) (w 0x215c04680890fb6 0x20043e587731062 0x11c3c7828b1006 0x1c343dc833b067a)) (q (w 0x20043e587730ae6 0x1d2c5df833b067a 0x213c14587b9141e 0x1e3c40585650f1e) (w 0x15960da832d0f72 0x9cc2d288c91779 0x2f1454286e30392 0x53442b8cb5010a))))))) (q (q (q (q (q (q (w 0x2dc40087cb0ee6 0x2efc19d833d1862 0x1b443c7828b0f72 0x6d4405832d0aca) (w 0x10e42f787da865b 0x15ce29285658abe 0x15922ddc32d036a 0x294440945658a46)) (q (w 0x6d42dd874b0aca 0x204a2ddc32d0476 0x15cc3a581030aca 0x159619681b50b76) (w 0x110c23d82c316fd 0xdbc2ae8cb5063e 0x283c0a18c2d0f12 0xc422b9c33f0a4a))) (q (q (w 0x180408e83118b4a 0x146a2ddc4470a9a 0x19d41ec8683817a 0x23c035868100d2) (w 0xc8c11085bb0e1a 0x39c00c82f50542 0x26c418814d10ae 0xcb413482dd0836)) (q (w 0x20042b9874b008e 0xcec19e87730f96 0x1ee4405837306e2 0x357a047c1b50aca) (w 0x117c30085210a3e 0xcec04787db0872 0x1f2c3b98371067a 0x15943dc880b1002)))) (q (q (q (w 0x27bc4cd408f836a 0x26e22f851f1286 0xecc43283cb015d 0x12fc04d81f30976) (w 0x642f787db192a 0x1ac418885701ce 0xa0414a870d0122 0x1dcc2b9874b011e)) (q (w 0x1ee419688010f96 0x23e0da880b0aca 0x19fa04dccd506dd 0xcf433e4573888e) (w 0x19fe2f7832c8b77 0x143449180190955 0x2ad44cd845f0982 0x10e464a8943072a))) (q (q (w 0x20043b9867f0fb6 0x1fa404786d1016e 0x145a33fc1b51016 0x1642340c55d139e) (w 0xcec303867d0b4a 0x146c1908323067a 0x1ae44ef804d0096 0x24a22b9c4430ae6)) (q (w 0x118c6b6851b0ae2 0x15cc2b084bf096e 0x215c00c86810a3e 0x1f2c3b9882f196a) (w 0x43c24e80b71002 0x9a420d8573829a 0xedc04589228d0f 0xe341d984271036))))) (q (q (q (q (w 0x11c425f8481141a 0x23a421c8c9508be 0x19fc08786870fb6 0x1ee404786d1016e) (w 0x1dcc2a8832d0aca 0x23e0da880b1002 0x1fa40c080fd1921 0xcb640087cb0ee6)) (q (w 0x15960c080e70d01 0x5443a58525065a 0x23c0238139036a 0x3dc28f86ae865b) (w 0x32d44188c9f01fa 0x4e440087cb0ee6 0x1fa43dc8cb3008e 0x19fc09c85648cff))) (q (q (w 0x1a060da808f065a 0x32542b083b913bd 0x35b40ef84bf0b2e 0x2004407857105f2) (w 0x215c00c80e7093a 0x2a0a343c7b9105e 0x20bc07386870bd2 0x19fc3dc800f1016)) (q (w 0x1a04290851f065a 0x1fa2196c1b5011e 0x14942b2867f9912 0x1b4409c814f0e96) (w 0x1a0604781b5065a 0x147c35c85590cf5 0x20c433f885701fa 0x1dcc3f48cb51966)))) (q (q (q (w 0x2dc09c88010f96 0x33cc42b467f8f72 0x1584417851f0886 0x1f2c3b9878f0aca) (w 0x12fc05b81391002 0x19fc06480d1096e 0x6d419686d10f72 0x15ca2b2c08f0d02)) (q (w 0x23a420d856504d2 0x344064880b0cfe 0x1ee4047832d0da2 0x23e0cd81b50d02) (w 0x183a064c49b02e9 0x311a0dac1bb037a 0x2b34474432d88d6 0x15ce4fa88e88acb))) (q (q (w 0x70233fc22d0641 0xf2c09941c192f6 0x64c38f43c7878e 0x1a1e4728ab08d03) (w 0x2a04005847511f1 0x1aa6005890a8d27 0x293a371c4e9178d 0xf3c22d478989ce)) (q (w 0x206e1e483b28f1f 0x13a447b840f1225 0xe8e1d1887c9057 0x15b2416cb6f0c85) (w 0x133c38f48658312 0x23261a788e6899f 0x1faa47cc38d1419 0x232639f87e71192)))))) (q (q (q (q (q (w 0x1ce2485c3c50965 0x12ea0cec71b033a 0x1bd2017c02f0056 0x1c9a4a1c197031a) (w 0x1c3a4a7c79f01de 0x66c3e8497b8102 0x277e0cd87f2939f 0x9e24f7c1930e21)) (q (w 0x6344f7427983d2 0x27d61ef892a93df 0x283e22b81af0ad9 0x1d02526c1970e01) (w 0x4ba528c19b031a 0x21f254fc0d9020e 0xb2c1b94ab589ce 0x2b6e63587dc959b))) (q (q (w 0x1cf2597c18d0e99 0x7a437d49ff93fe 0x13ac2b64b358e12 0x1f6467185be96bb) (w 0x351c3fb4b6f8fba 0x5440a7875c96ff 0x122c248895c977b 0x30b65598274984f)) (q (w 0xd42623c1971345 0x66c3fa4c49859e 0x25746138af698d7 0x31ee47287da98db) (w 0x2d964f18b65074d 0x12aa01ac03516f5 0xb5c15f4b7b872a 0x1f7423589fe9913)))) (q (q (q (w 0x2f243f349ff8f9e 0x159a5e4c42507be 0x20bc5d54c819902 0x25bc23a4bab8302) (w 0x323e0408d4e92df 0x1aa2648c39510d9 0x1ac0b746a98056 0x134c26c86b8994f)) (q (w 0x32ce5df8d5289a7 0x16cc4bc83b10b39 0xade15b8b888763 0x2e2605780710365) (w 0x10fc2af84030bfd 0x1e36088878c9977 0x157a65ec08d084d 0x16da218c4310a42))) (q (q (w 0x3043574a999532 0x8241394cc788fa 0x7c1048a789997 0x9dc13a80b9009e) (w 0x29e616481850306 0x14bc33e89b50135 0x2e265c480b28137 0x1b722b9c00b0ae5)) (q (w 0x332c5f446dd8422 0xdcc53c837097d3 0xf244bf82f8999b 0x335627884bb0c8e) (w 0x336e0b789c7026d 0x23fa053c0a702ed 0x24c66b4cdd881e 0x5bc09580b499af))))) (q (q (q (q (w 0x4a40714ced80e6 0x5d40b9849505aa 0x3c199833100b2 0x24b42b74cf382a2) (w 0x351e1a78bbe9a2b 0x26d2413c28d104d 0x353e1b9836f040e 0x16ba6afcb6b11fd)) (q (w 0x6fa6b4cae905b2 0xbe417a81fd0576 0x10b42f388f49adb 0x35c609f889291eb) (w 0xfc26b9c571101d 0x9dc07543f1880e 0x35fe28e85149aeb 0x3aa6c0c193118d))) (q (q (w 0x6b42b44d838bd2 0x2c7c5064d858a86 0x3626588863e9b0f 0x1d0257bcaf708e5) (w 0x269a6c5c7af0ee2 0x11ac4ec4d8d8326 0x21f402080c293b3 0x217642e83729b1f)) (q (w 0x2aa248ec1931239 0x63439e4aa986b2 0x2bd444a87e69b23 0x146c1f28cae9b27) (w 0xe5c1c7852b0a4e 0xe3e1ef86e513ba 0x32be2c0857b0c11 0x36560dc81bd0b85)))) (q (q (q (w 0x1b946578375071d 0xe3e1ef8d9508d6 0x12aa657c08d030d 0x365628d81870842) (w 0x365e0738a7b01d5 0x2f8e4388be717c5 0x366601d81090259 0xec6cdc9e90259)) (q (w 0xd5c1a981650ec2 0x36765f381391802 0x30046cfc13913d1 0x1c0c44188349b43) (w 0x25443ef8bff09fa 0x20d660087e3097e 0x36845f3803b026a 0x15343ef4da383e6))) (q (q (w 0x369625f8c0109fa 0x36943f488830c71 0x300403c81829b4b 0x12fc6d24da78272) (w 0x199c30881350e06 0xec6d0812d02ce 0x368c3f58d9d17ce 0xf3430d4da583e6)) (q (w 0x19a46d38da5015a 0x4d4070816302ce 0x36846d187eb025a 0x36745f387e30076) (w 0x33c43b0403b83e6 0x2d230dc0df02c6 0x1d8412f85df1042 0x366c3f180df02c6)))))))))) (q (q (q (q (q (w 0x208609c8c010926 0x2084333851d0ab9 0x1f7c5f380391802 0x20d43f54821897e) (w 0xec6ce8821106b 0x20863f18bff03e6 0x4d409b802b0c35 0x2f9c01c803b1042)) (q (w 0x27a409a403b83e6 0x2f9c01c81391802 0x303417f86768c37 0x59c33488349043) (w 0x367430d8da1025a 0xec0f98be70072 0x59e1ab8ce48077 0xea30dc7e317fd))) (q (q (w 0xfc60748358352 0xac09a4be78352 0x2f9e01f81a917ce 0x1efc3af87e11999) (w 0x303e3c1828b1802 0x1fa44418c011161 0x1f7c3f1807309ee 0x33965f384bf0c36)) (q (w 0x2d4678c42f1075 0x186c3ef81a919ca 0x2f9e5f384bf007e 0x1e0a672c0d902dd) (w 0x2f9c1408299199a 0x1efc3af87e100f2 0x220c4584be79802 0x2b403984f70fd2)))) (q (q (q (w 0x30043f18561085e 0xfc30d87df0352 0x191c4414d9b97ce 0x366c6cecc01109e) (w 0x366e14c821b0f06 0x6a46cd8cf10165 0x2f9c01f861b0fbe 0xfc0d4813699e3)) (q (w 0x24126cdccf1097e 0x2416055821f00e6 0xa6410d8d9d0f05 0x4d408b8031120a) (w 0x2f9c01f81a90fc6 0x3640708cf1097e 0xcc1eb40319b36 0x1cc09a81cb0716))) (q (q (w 0x2cc056821b00d6 0x366c07080d90062 0x1f8c5f38cf1097e 0x13fa018c03f0352) (w 0xf5e59581178a3a 0x5b406c8cb710e1 0x307c018816700e2 0x2f8a27fc1a90076)) (q (w 0x1d8406f816d00d6 0xc40b381a90076 0x1d8227fc4ff183e 0x5c40b6807107ae) (w 0xc40b387df1802 0x6a430d803b183e 0x1f3a1ebc4ff0072 0x1474421890588be))))) (q (w 0x1d840388173015a 0x1f8c1eb80e101be 0xc40b387df1802 0x6a430d803b183e) (w 0x1dc4ff0072 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,74961887142613322434355232),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(22,12282093703),(23,118761685377159),(24,64684246725420150080806998),(26,13356163207),(29,64684246671374754992210006),(30,65289410570967669760229511),(58,544755279439118145865691332752),(59,918845935957803149),(71,1117019163707097185),(77,170159130066893476938941845727763283329056),(83,544756790596415182150296567953),(97,65289816489413132611166344),(98,134700644655253),(99,74054676251068184176828552),(100,74054823978158554413744268),(109,64383048328715367900954771),(110,8117409665079062012051),(114,100067572031634),(117,1425454),(129,76471457997153916479946886),(139,121510598287392),(146,5050884557557899726109563908374667),(158,15089733908563463725062),(170,12483526811),(171,1026944424327389391),(174,9135411188751258165245873797788206449078548275226),(175,94011465785358),(179,7896057746692873887830),(197,1008892084880678937),(204,6510280721),(206,837755302798901281),(208,136904768692437),(210,53330005327897),(218,671779),(223,91819019944070),(224,6936818045462168944774),(225,842273747645841542),(226,1917155),(227,1621361843396649005),(228,14905419600110310195234),(229,92918531571846),(230,95117554827398),(231,99515601338502),(238,194620672491619),(242,544992186337779753),(247,10846928735012546469894),(248,2069053383298060412922936460328966),(249,14362820694),(251,788223404620783751),(257,1035923583082487942),(266,126455515504777),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(288,1053937981860438154),(294,1013428126947156118),(298,8633918497494601515146),(316,463901001343385614),(321,14905419600110645796898),(323,66527701622825),(328,30239321489425),(334,11879694480),(335,16711876713),(337,2028404386284037923462673126735878),(341,265742617134940179),(345,11289668611578937106450),(347,118209782390931),(350,100067639189650),(351,8486340044054479618216),(357,136351656902713),(370,5906292761),(379,1062978719843696715),(392,5030334719053145807302963176505368),(397,9335174022963675136160),(406,58830785011762),(418,118761684885527),(424,2515266397298923014271456770277404),(446,14794739153262386675778),(455,68726658097231),(462,12027664488512367419398),(463,12027736546106405347334),(464,98531217821736868208263240),(465,76472970819354333479035079),(467,127008090284233),(468,1040450275608486038),(470,8523328107792261324935),(472,616563963369094326632618180742),(483,905332936777318548),(487,16711819465),(490,128103306305670),(494,9187505493132019638479),(498,7181320203),(499,12175328513094859710474),(504,121509860958346),(512,122105972384090723415695394),(536,53331616178208),(549,8412728726838752960665),(558,123159329751184),(559,53332488609824),(560,123159598211216),(562,247614305056154502556540813318),(578,309521583849251543470790049826),(588,465519862336850895076083253388),(610,30226540047099247187935238),(615,7600743172038122463310),(617,123314123386405014953541657),(621,10134609952),(623,2434136767347830231678982132613144),(630,136903627759817),(635,1121521666105114777),(642,1117015867454570648),(643,9150688561780017922200),(644,9150404814659709632569),(645,74961665925842512922214550),(647,53332152680473),(660,9335043359741414146080),(663,123315045737123898500644930),(664,123314123386407213708361757),(665,90068884532268669761585190),(666,846779545692635274),(672,9187505493131415257245),(674,1139536064882999453),(676,9335115476167445512380),(677,138553499295900),(678,53332219789329),(679,9298172441827256565916),(684,47830500761611),(685,4612231017760484458584),(690,8486470661086043586694),(697,8486470661088258211987),(698,1884387),(699,130307833036971),(717,576949881743031783260958417076),(724,47832447057934),(727,1135044010731536551),(731,128108541313192),(733,123616354679162591376637986),(739,563008784273514575),(748,307042076882487431396084695084),(752,16913375373),(753,134702658117778),(769,2515315926688997054387065165774914),(781,8301998689811487137878),(784,13724936103172250435636),(787,136355885252788),(788,138554908508340),(804,9187577554575086420121),(816,16443482301),(823,14351864145614343323654),(824,68727597580338),(825,14499438098204019736582),(826,14647012050793696149510),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,481918149437112331),(832,113259898847265),(833,40683675246611),(834,118477903405421912725274630),(835,76169927239274392038522930),(836,14499591230488700059682),(837,14647165183078376472610),(838,14794739135668052885538),(839,14499591248083033849922),(840,3187043),(841,118211392749703),(842,10884029392041627942946),(844,3285287),(845,9298280535915163713736),(846,3186987),(849,3350827),(852,14429577351),(853,14563336214),(854,1035908187906162790),(855,2028448957264014187361744988487686),(856,3187015),(857,14647165200672710262850),(858,3285347),(859,14942313105852063088706),(860,15052993570294320398402),(861,702641815480746012),(864,3187019),(868,43434669105184),(872,1116972981198831736),(873,122408203798455938494070850),(874,2150183021712667094620374800023562),(878,297137347494716231541116469282),(879,76473708734157127096631496),(881,136904567431383),(882,391858252860178502),(886,481941790816600143),(887,544999333834842173),(888,563016481660305512),(892,56630755123279),(906,684627416971264024),(921,1135035756072149085),(935,1139544861848338609),(936,1842027226665984034),(938,819735405792378934),(940,837749804301860922),(942,927821796849270862),(944,963869287847886934),(946,1008886590141939808),(948,7822338331537795268742),(950,1026919683100868776),(952,32439351377949),(954,76472970648196653763477643),(956,1135006073687965820),(958,1121515061384069190),(960,138554908549300),(962,5906292806),(963,138555177107636),(964,123709488226505),(965,74961665777173691131297888),(966,972895730905047175),(967,1121511220006453392),(968,2150183023526277184971203076702218),(982,9150593984536695742522),(1034,13429788191944845393964),(1035,11678122033),(1036,53331616153670),(1037,1049465170840576134),(1038,6980165699),(1039,6980165667),(1040,2028404385679575018158957764206602),(1041,136349106503729),(1042,16443400242),(1043,3154460689),(1044,1117019166458323040),(1045,76472970819353783857504465),(1046,9298280535915499290824),(1047,3959685142),(1048,1116994970223124502),(1049,9335169522660099391660),(1050,64684246671375855040733270),(1051,123157785346075),(1052,1026940026482163865),(1053,6510280784),(1054,66528238952536),(1055,126456320278555),(1056,8412728728488221696160),(1057,1026937277300465809),(1058,463901001410535466),(1059,2515288693821595256373964144181282),(1060,100617059221639),(1061,100617059246215),(1062,103366643761179),(1063,3758481440),(1064,12282380311),(1065,100617260548135),(1066,8412683683694915035271),(1067,3959685134),(1068,481917598943272974),(1069,15033565217),(1070,544984488548368416),(1071,544988886594879520),(1072,66524144877606),(1073,68723436617776),(1074,123709555343393),(1075,139104596893867),(1076,2028478670243140771177216585777168),(1077,136904768675993),(1078,5839044630),(1079,1139513522008596634),(1080,963850593868234838),(1081,8264992611671437213754),(1082,9298276004824792498293),(1083,55313890833607878395969606),(1084,9335079445721628926112),(1085,9335079445721024561305),(1086,1139536065151606984),(1087,16980418780),(1088,63777177821203),(1089,1117010367546572857),(1090,1040432131183337622),(1091,9150593984536427307062),(1092,136905573982361),(1093,1117015865104793657),(1094,68008792688825782694953014),(1095,14315123807345938333762),(1096,16980418748),(1097,32989308706842),(1098,6174728218),(1099,138548934582331),(1100,68722698223645),(1101,1035930179346415677),(1102,5792966772361025167496),(1103,66527366266918),(1104,1053965465020031072),(1105,136355885293748),(1106,123155772080155),(1107,118211795427475),(1108,139104932790453),(1109,1035913683047768091),(1110,2040037),(1111,102816619372691),(1112,544988887131815968),(1113,138553498763357),(1114,30789479956497),(1115,6494024117452704669832),(1116,68727597662268),(1117,68917073721255861844885649),(1118,2028404384168011861222355525255174),(1119,2170465435547780508135207559380998),(1120,6979969041),(1121,1117021357562339383),(1122,32439351566358),(1123,391856601444909081),(1124,9298212973120632619094),(1125,16711065689),(1126,32439284351002),(1127,463924642386993199),(1128,66524144861216),(1129,68726658228266),(1130,53881573171255),(1131,100616656593031),(1132,102266863739049),(1133,1013428677710037149),(1134,9335169523762295701716),(1135,486447588930183215),(1136,139102986403949),(1137,9187577545770603921478),(1138,1135020363916157006),(1139,68726658138172),(1140,8486470663288824971398),(1141,14228807815),(1142,68726658039856),(1143,8412710711340798935190),(1144,936862535503896711),(1145,1103507267595632840),(1146,8154397743114857177230),(1147,1026944424662982860),(1148,118761685942343),(1149,1121521666642092236),(1150,544988886527762464),(1151,129758144315562),(1152,14832787602),(1153,14228807835),(1154,7896134258403415080992),(1155,14564352146),(1156,118210788769938),(1157,972895731106586825),(1158,123709555318944),(1159,123709823721632),(1160,76473745623141674552754376),(1161,1139547061006074073),(1162,1121530462131003561),(1163,819750799357165583),(1164,5503533115),(1165,8154384215269987958920),(1166,5838684185),(1167,100617461899411),(1168,68727597629496),(1169,247613398214211335395356065798),(1170,1121520016703504534),(1171,68723235094557),(1172,262466865186225991416331493382),(1173,68726658187338),(1174,1026944424662892697),(1175,6174621725),(1176,58830382293021),(1177,32437740740630),(1178,1040449725315375251),(1179,43433863675930),(1180,2454431560583041301546289728946210),(1181,1053937981860438171),(1182,59380540907593),(1183,102815746965565),(1184,59380608016463),(1185,10470162465),(1186,1035925232752582790),(1187,1040449725516931207),(1188,563003285641101341),(1189,6973711533054597242934),(1190,5906292758),(1191,125906296438807),(1192,68725987016736),(1193,5839077435),(1194,66527366496326),(1195,1013422079767593006),(1196,118761685926023),(1197,53332488683545),(1198,8486475169637500305608),(1199,59380138106927),(1200,136905574064343),(1201,1121520017039089872),(1202,1035928531555958952),(1203,3959832618),(1204,47832447057946),(1205,130307229155533),(1206,8744783635362923315400),(1207,136903694901394),(1208,2068998919981883390543564107759622),(1209,1594338046877941842),(1210,1121521666105204940),(1211,14161469587),(1212,136904701575337),(1213,1134986279256711183),(1214,1116992771535577142),(1215,128108541313191),(1216,963849490866233359),(1217,1139544862049927341),(1218,6174621755),(1219,1040450275608289415),(1220,7969754636150751019153),(1221,139104932790485),(1222,47832514355250),(1223,15089733922307694616582),(1224,68727597342752),(1225,66526963531801),(1226,68727597793372),(1227,68725986951200),(1228,47832447057949),(1229,463924093772226634),(1230,1040450275608510671),(1231,6174687261),(1232,9335169523212002951373),(1233,43432856993809),(1234,7969961757748177928209),(1235,30239791251481),(1236,12282380423),(1237,68725651185696),(1238,7248412689),(1239,1139544861848600780),(1240,8301976199302549962832),(1241,824191721117319194),(1242,15089999657227509891106),(1243,14430118089),(1244,16617114724944771795730637837180223498),(1245,68726658031645),(1246,30238717460505),(1247,123708816728209),(1248,123616539322239865447612450),(1249,11878760480),(1250,43985767317521),(1251,125359158403281),(1252,14315123789751940145186),(1253,136904701575369),(1254,20605488368702659740253697723727413314),(1255,123159127375905),(1256,53199119357155448965939336),(1257,50583441170465),(1258,76171514150201076277993640),(1259,1823994135250690054),(1260,12027736551604970176584),(1261,68727262240860),(1262,58830046773327),(1263,128657893703713),(1264,463919145969926223),(1265,1026944424931295389),(1266,58830852251718),(1267,6936817975635126476822),(1268,10133700634),(1269,1139544860908806301),(1270,8412728726288929980573),(1271,10470228001),(1272,247614305093061503154592694290),(1273,2147721230),(1274,68726658187343),(1275,68726658236496),(1276,1013425928460714128),(1277,68723436552224),(1278,10402136086),(1279,1135024767667241038),(1280,544757697290793403921059741836),(1281,968390481405984914),(1282,6510280733),(1283,6174687291),(1284,32439150051353),(1285,102816485294234),(1286,118761685942470),(1287,1013428676904296593),(1288,972895730301067417),(1289,51132592922694),(1290,1012659133566734209357168435218),(1291,1378133375638200343),(1292,62871706699349633019265160),(1293,58830449516621),(1294,68727597785180),(1295,68723436617760),(1296,103916064104594),(1297,842273197286178962),(1298,846779546028187787),(1299,1058449279075721355),(1300,58829375660091),(1301,58829711204411),(1302,68727597391913),(1303,8597223188624259342486),(1304,9187518998982964994201),(1305,14563418192),(1306,43434669105174),(1307,1139547610358915240),(1308,9187505493131348123793),(1309,1139539913106481325),(1310,1139547609687875765),(1311,846779546498138282),(1312,7674638247921580048399),(1313,247605539200129040543652315146),(1314,968382781602865235),(1315,68727597760568),(1316,1013430876330262673),(1317,68727597711442),(1318,113259361976353),(1319,118761685901513),(1320,15033663521),(1321,8412728721337704718481),(1322,1026942225639629000),(1323,1117015867454570701),(1324,1338782651207984607975840436797446),(1325,12013289554),(1326,8117414157133615882380),(1327,463924643125338182),(1328,481939041164943371),(1329,7637771781922016583734),(1330,1139531665762771132),(1331,103366643761299),(1332,8265118744350733107257),(1333,7933036814230610911367),(1334,824241198402494478),(1335,136904768684149),(1336,134702389682322),(1337,9298167878296594546762),(1338,98416425255046),(1339,563013732276863021),(1340,2028404386888574606737132535152654),(1341,127005875363990),(1342,32439351566374),(1343,7969714102104837243027),(1344,968391031765778567),(1345,69520097640890996886749318),(1346,2089335797133173826439968242941962),(1347,9335151502765642449052),(1348,837748699420827695),(1349,15637250096),(1350,136903694057520),(1351,125909115519065),(1352,11031603344631304355874),(1353,15369625702),(1354,30239724142617),(1355,29922832695026112912244742),(1356,1049465171444301974),(1357,2213875032013178019887),(1358,12683960352),(1359,65289927079803932852248712),(1360,8486511180284925698087),(1361,68917073748281311054004381),(1362,8412728726289198473376),(1363,68917073730262514229903520),(1364,1139531665762640045),(1365,76473745596118427319787680),(1366,103916332572838),(1367,1035947225669755014),(1368,63778855903282),(1369,113259361722383),(1370,9335079445721964552407),(1371,43433863675926),(1372,48384350765111),(1373,53331616153614),(1374,7248609327),(1375,68723436568618),(1376,163425616307353245215308726278),(1377,56826413423925238221193362),(1378,842269349062525062),(1379,1139547061005811892),(1380,9334894774494990540970),(1381,127558852591782),(1382,1116992773346951200),(1383,138548934877277),(1384,134704335896755),(1385,1008908581582118970),(1386,968389380350853254),(1387,58829241442374),(1388,58829241442318),(1389,1135020366264647741),(1390,972895731240321170),(1391,1134986279055695888),(1392,7600878270131204579382),(1393,1035927977034801206),(1394,1139544861848338604),(1395,1026944424327389329),(1396,136905574105255),(1397,1135044010731528359),(1398,66527702081584),(1399,66527702081583),(1400,65289410570967669760229521),(1401,1139547610761617589),(1402,58830046748698),(1403,8486475167988299972808),(1404,139100838273117),(1405,9187528014429429596364),(1406,4787193422950786419182440184782988),(1407,9335151509361906786461),(1408,128106997809320),(1409,58830784872486),(1410,9150548933144977547322),(1411,1117015867252736089),(1412,1135035757279961163),(1413,117112015798416),(1414,5839077402),(1415,7896134288640320413774),(1416,8597218685024632193230),(1417,16443400338),(1418,102266863780006),(1419,123709823844433),(1420,76473561155699287719903404),(1421,557138305871506982509401473158),(1422,30238516133913),(1423,136903694819527),(1424,136903627784393),(1425,1044958273214808153),(1426,1139514066059526192),(1427,927841585306673206),(1428,8412728725739174199456),(1430,927841582420713487),(1431,138548935098401),(1432,14832787611),(1433,1582191371073917348503010435743750),(1434,8486322008206566809616),(1435,58830852251686),(1436,1026944424863801489),(1437,3837386685927263756335),(1438,8486470661086043488339),(1439,9298194954321929101383),(1440,1135043460975263849),(1441,127006076756137),(1442,14462490573459618586630),(1443,2089335803783557237004478867128326),(1444,1008919575893114961),(1445,1117021365884239977),(1446,1116991675178483832),(1447,58829375660058),(1448,1135024761962668118),(1449,58830449401898),(1450,1117027412192166038),(1451,10470252679),(1452,85772310077578),(1453,70729835225347756234227850),(1454,1013428127618302105),(1455,103366643605651),(1456,118209782366361),(1457,7785431127),(1458,8523422706478744264861),(1459,8412557571359201657000),(1460,1026919682631073959),(1461,914334090999971996),(1462,66527634972742),(1463,9298212968718693679146),(1464,66528238952504),(1465,123615100178949695544115210),(1466,53332488224785),(1467,68915671624569631903293594),(1468,129758144053323),(1469,463918595878543382),(1470,8412557571358731853959),(1471,1135035763991093344),(1472,66526292156438),(1473,9187491977930661314694),(1474,9298262511619103187123),(1475,2028374673607142817089751238328326),(1476,554660008236503444125805297800),(1477,127005875388591),(1478,8523422685585472848022),(1479,8486326528306989678726),(1480,20771641892936387919147812837428363298),(1481,1135041810701648007),(1482,1139513522210095258),(1483,1053941280395296874),(1484,846779546028318867),(1485,1026919682631098536),(1486,927840490828922958),(1487,8486430115490425069607),(1488,102266863665299),(1489,1008919573410086987),(1490,117657945169943),(1491,8633913996085943459883),(1492,43985767284753),(1493,102265050628118),(1494,12483526683),(1495,963872585039691799),(1496,117659959230487),(1497,1035926881885814886),(1498,9150620988537844391975),(1499,43435675926575),(1500,47832514355238),(1501,136123914136696357036982884273683326713862),(1502,7600900817820719300686),(1503,4026916896),(1504,1008919572671488015),(1505,123155503644705),(1506,14942159963120948363279),(1507,16711983320),(1508,8634112172063478898702),(1509,9298212913740494864432),(1510,62870562861605474578579596),(1511,126454038577185),(1512,56825417187140971892138077),(1513,7895855029176183816218),(1514,8633913975198712193056),(1515,2535548813854562320350263904632866),(1516,1116992773615460380),(1517,544988886527975456),(1518,100616455266439),(1519,127005875183751),(1520,68727597621298),(1522,10847144907794660253719),(1524,16949685328359529442341665865445228578),(1525,2535600814892773518725530872250402),(1526,14351864159359312551942),(1527,136905574064281),(1528,10133700622),(1529,68726658187306),(1530,6510051384),(1531,1013428677307007121),(1532,1135043453593067613),(1533,8389091383),(1534,8412728726285708402833),(1535,1026944420635943057),(1536,14362001441),(1537,4027015223),(1538,792729753094307879),(1539,7785340978),(1540,563003285104230429),(1541,8412728726289198088337),(1542,14351864157160289263626),(1543,117659421818894),(1544,2028481146123219314910669719347234),(1545,2250768520160596942870),(1546,8412728728488490205391),(1547,13724936103170975105074),(1548,963866534706176086),(1549,117659489091670),(1550,224307486441571),(1551,117660227911766),(1552,32989308665885),(1553,5132066197918555916760076021604497),(1554,8301994203254759858316),(1555,8486497687635838484680),(1556,16616688715104353167133536463360221190),(1557,963883576465211473),(1558,927820691297132586),(1559,30238717362183),(1560,68723436544032),(1561,2028404386283927211470834052063238),(1562,6509797398),(1563,481918149437308975),(1564,75264044999739703767072925),(1565,3154427918),(1566,20605468086292753856943703840346406946),(1567,8194393093405079719267378466717730),(1568,265738769448411174),(1569,4026990639),(1570,7896026202246511779890),(1571,5301813265),(1572,2515308499047396165929477815418908),(1573,139104932905141),(1574,936862535235256395),(1575,12683968544),(1576,12282282007),(1577,102266863779879),(1578,9187505493132220924064),(1579,66527366348848),(1580,58830784905258),(1581,824185123242246158),(1582,68915671624569631903293579),(1583,9596829718),(1584,62869492815330214882541600),(1585,123315045737121698873409602),(1586,5839020054),(1587,936862535503691847),(1588,2515266397298923009767857142906908),(1589,136354475212833),(1590,8486497688185728516296),(1591,117269494108169190139822114),(1592,136903694819497),(1593,43432856961041),(1594,8389320733),(1595,113259362132049),(1596,3283912302273648320526),(1597,1135043459364593742),(1598,14942159963120948437007),(1599,9298262516566905512115),(1600,1121520016770597053),(1601,68727262158908),(1602,16442384434),(1603,9187528012779088347305),(1604,74055192791440091363262632),(1605,8412526040113757782171),(1606,463901001410535438),(1607,56630687948817),(1608,56630687948822),(1609,3948067150369521066031),(1610,53332220174368),(1611,1116992772810154000),(1612,100615112966278),(1613,1134986277444886544),(1614,85772310036623),(1615,436899747228770336),(1616,824185123242172430),(1617,481917599077490714),(1618,481918149437284378),(1619,66496823744058005491163275),(1620,2250768515762013560846),(1621,118209782268057),(1622,8486186887577053028384),(1623,43433863626774),(1624,53332220125216),(1625,15502639136),(1626,53331481591834),(1628,62870525914072482363588744),(1629,53331481722912),(1630,43985767284783),(1631,2535548817784198423396314847182882),(1632,9297978721614015414304),(1633,102266795638811),(1634,66498483964537087903039633),(1635,16617236416925606785221221818539524102),(1636,6678442016945168629896),(1637,256731570193645609),(1638,30225580676782081947467790),(1639,3154403342),(1640,66524144853024),(1641,8264983604474263158880),(1642,9187514494831434080406),(1643,62871780292669494613074056),(1644,563008783803605040),(1645,4624906896931827901477658102431880),(1646,1058460825156141226),(1647,1135033556780458077),(1648,463924643528040486),(1649,1053955570891857998),(1650,66496823744058005826723980),(1651,1117005969499996217),(1652,7969952794534623781014),(1653,53881908715575),(1654,36558171682014199202284711022618157201),(1655,8633724813568867958800),(1657,8117544776917985763467),(1658,58827831918639),(1659,3689785700192803373085),(1660,1026919682966642856),(1661,8633913981795178242106),(1662,481942341645951023),(1663,58830784946218),(1664,9298212968724331462710),(1665,32437740740622),(1666,9150620990736599302200),(1667,1135009369000509454),(1668,927843781712404495),(1669,100617193595030),(1670,102265050628110),(1671,68725987016733),(1672,85772108308513),(1673,136351925075995),(1674,68917073743773313178796185),(1675,9298275989428407902297),(1676,927820691229900822),(1677,9298122867041077305433),(1678,927827288299667478),(1679,1135035762783133774),(1680,9298212968718291025980),(1681,119310837670039),(1682,6510272537),(1683,8486470663288825241750),(1684,138550948364315),(1685,837748698682490902),(1686,9150593986187239162008),(1687,9297969755651815776349),(1688,9298212957725321977899),(1689,123314123386405015289085977),(1690,927843780974084118),(1691,66527366414392),(1692,927825092632256536),(1693,1035937327380496551),(1694,563008783803351057),(1695,1121523315238166681),(1696,435805674616520401644369838214),(1697,74961887246201611354824751),(1698,1053939631262097546),(1699,68722631114781),(1700,1062978718367301770),(1701,9298276032309159985208),(1702,8412728721890614706329),(1703,123617277192005012181762080),(1704,14361845782),(1705,1892398),(1706,8486466127797655748697),(1707,1134990677102207000),(1708,9298167937122211668057),(1709,17282053281010712182678097677928431687),(1710,6494042137350180700182),(1711,8707921652069984190620),(1712,247610677356250354299502420008),(1713,1393954483208407668336018004288269117213179938),(1714,100617260753065),(1715,98413471817775),(1716,1135044010731610279),(1717,6752183927553227538483),(1718,842273747377504394),(1719,118210050842771),(1720,32989308706845),(1721,1117021358502240355),(1722,95660733153294),(1723,66523607859225),(1724,554660008236408864685138469000),(1725,3154460710),(1726,932356183070220359),(1727,14831730762),(1728,47834057793561),(1729,1925166),(1730,1139534415279661201),(1731,1121515068901195977),(1732,75264635318065312367788238),(1733,8264979100320919912480),(1734,3691380761),(1735,344403642885958990736119334104936983240849),(1736,113260167282721),(1737,1053959966723530778),(1738,391858252859785238),(1739,127005874307095),(1740,6752269527285920596103),(1743,10403110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499736,get4 s2499736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec03c8c0117e1 0x5b4051812c87af 0x307c01881670352 0x2412051c3d70076) (w 0x2b0a096cc01012e 0x1474096887100be 0x37c3b0807102e6 0xec41a80a301b2)) (q (w 0x186c3ef803102ce 0xa6a018cc1f0352 0x195a01dc1d303ae 0x35842df40a38b96) (w 0xa2c6c6412d9256 0xd2c1a3882082cf 0xa2c5df818106e6 0x1c84018873f0282))) (q (q (w 0x1efc3af87e102ce 0x2144c087991802 0x34cc2af41678f06 0x1e641458c8c87af) (w 0x15020b3c1670f06 0x34c15e44ff8356 0x2342f587ce857b 0x59c3f28783181e)) (q (w 0x186e27d8a0e82cf 0x59a3c1cb3910fa 0xd9454648218bd2 0x172c32186110cae) (w 0x1fac44188210fce 0x13f44a887de9043 0x30043f58821097e 0x1e6418087211106)))) (q (q (q (w 0xc4292873e9043 0x1f7c2ae854d0e06 0x20d660084bf09fa 0x10fc26f847b133d) (w 0x14942af855d0886 0x30043df87e10fbe 0x1cfc3cc83030602 0xd2c61489f288f7)) (q (w 0x6041b880fb01ea 0x6bc3818141052a 0x1efc3af87e110f2 0x23021a5c7e31802) (w 0x363c6114871853e 0x6bc45486430c46 0x1f3c2cf88c0920b 0x1f3a4c0c5ef0c8e))) (q (q (w 0x241438188710696 0xbfc3f1873f08f6 0x1c84410883505fa 0xd2e44187990602) (w 0xd2c01889810e05 0x220c1808721106a 0xb9a1a5c1670f32 0x92c1498351058a)) (q (w 0x1f840ad836f06e6 0x192c1898c010ebe 0x110c23486b688f7 0x149465a855f0a2e) (w 0x20843c187de9043 0xa8419881391762 0x72438182e705d6 0x92c1a38293052a))))) (q (q (q (q (w 0x1f841b783730672 0x1f8c60087bf0ebe 0x1e641a5847b0e7e 0xc45d8447b983e) (w 0xa5439f870305d6 0x11ec3f58373124e 0xd2e3cc8c010696 0x1fac23dc52d1191)) (q (w 0x1cfc3f184fd120a 0x1fac29b88c89043 0x15c460b45378e7e 0x20d43b089790fca) (w 0x14dc325835906aa 0x1bac01888210fbe 0xa543a887210e06 0xc0418182fd05be))) (q (q (w 0xce41b783711106 0x30043af87e1183e 0x21c62dc834b0f32 0x2b943f286111561) (w 0x23262dc81d112f2 0x14741b985f70abd 0x1724464866905be 0x88411a85bf0ec2)) (q (w 0x59c3cc8c01147e 0x232641a8c1f0696 0x249e0eb862515c9 0x249c0b38c191191) (w 0x10fc2af48c98b72 0x72433e86b70a62 0xa3c26884d7068e 0x2344458836f0526)))) (q (q (q (w 0x1d7c3f087e91106 0x267e3cc8c010f7e 0x15821ebc3d712b5 0x14c426cc44309b2) (w 0xa3c1a3867d07ae 0xc040d2836f0526 0x1f844cf88c90e42 0x1e6460087bf0ebe)) (q (w 0xb14622434790e2 0xa4c14788c986a2 0x1c8418081a506de 0x1f841a3873f0062) (w 0xc4c3cc8c010ebe 0x2dd21a3c64b183e 0x1c0c14a8447164a 0xd1e4388c01068e))) (q (q (w 0x26a4adc2951a79 0xa4c14783d709b2 0x1c8418081a51a9e 0x172c4ad87030062) (w 0x1f841a387eb0a6e 0x1e6460087bf0ebe 0x275a04dc5b90696 0x2ec40c281810036)) (q (w 0xc041b783490392 0x1efc3af87e10e42 0xa4c1a587991802 0x11ec39f41a5851e) (w 0x269a1a3c7eb0062 0x30041a38721034a 0x6963f585b90f32 0x10bc39084ff0e7d)))))) (q (q (q (q (q (w 0x23b44418301069e 0x1c0c14a837306e2 0x1e6460087eb034a 0x69604d87df0fc6) (w 0xc0439088351301 0x300414a83731106 0x20821a3c1670f32 0x220c18087210062)) (q (w 0x1f8c3c140318f32 0x2ec44f38b1c8697 0xd2c3908c1f0f32 0xa4c147834b1192) (w 0x1c0c018837306de 0x1f7c0d2864b068e 0x1d7c3f088710136 0x307c18987991802))) (q (q (w 0xc60b38c1b0b72 0x18e204dc3df0b81 0x3ec09e4167860a 0xcba09ec183030a) (w 0x2d3a0d2c3311276 0x1e5c3d1834788d6 0xf5e0c483708697 0x12c00c82271179)) (q (w 0x11ee0c081830642 0x136626084c70d71 0x13fe21b84330d71 0xc82265c4cb0ac1) (w 0x12a229bc143067e 0xd0432d4799872a 0x1104222888e8cb7 0x258c2748c6c8883)))) (q (q (q (w 0x20d627c89ca9043 0x9fa438c18d0ee1 0x4241778a7500ba 0x22f60cb83709107) (w 0x15c43cc84bf0ef9 0x63444c477d872a 0x204429687489133 0x24ee0c687489193)) (q (w 0x2a9a4adc3030f71 0x1ce24b1c45309f6 0x258c5fb4981930a 0x24be497898092c7) (w 0x6dc39d874314f1 0xdc41b989f304ee 0x26044e98c009303 0x6343a549858a3a))) (q (q (w 0x294c1408984933f 0x2ce45fb84eb097e 0x26162f780eb00f2 0x10b42f58039155d) (w 0x24b420a8985015a 0x114c5fb8b3909d6 0x3fc176496392c6 0xdec2de87c8930b)) (q (w 0x30cc0c149a786ee 0x3ec17e82ff067a 0x279e0c2837306e2 0x303418f833b0ced) (w 0x2fb46374a0f82fe 0xa8c507818105d2 0xbfc043808b0547 0xdc41b989e7067a))))) (q (q (q (q (w 0xb9c18a836e93cf 0x2862507c207041a 0x3bc4174a19880a 0x29e60d48af094a7) (w 0xcca546c8db08b1 0x6ac2b54aa782a6 0x33c64e4aaf8a86 0x2c760a7816c95e3)) (q (w 0x2c9627a84fb0dbd 0x1922053c0a9014d 0x2a657986250bb6 0x18963fb8abb0fb9) (w 0x19262748bef0229 0x3252595c85b0309 0x2443ae87650336 0x1e407386491656))) (q (q (w 0xbe43c084bf0056 0xaec2f78787042e 0x2c2c6404217856a 0x16d410b81c10d36) (w 0x17401582b50f0e 0x136a10bc5ef0122 0x2752595c09110b6 0x17b410b4b4f8bda)) (q (w 0xcca10bcb2b169e 0x5840d949fd93fa 0x9741998669015a 0xd645c48cf904be) (w 0xa2c6164161856a 0x1f5c19687ce8367 0x66c5e14b2b8fb2 0x228645087f0969f)))) (q (q (q (w 0x1f943f8850f0e51 0x2f8e14588ec9787 0x1c94389867b09b1 0x10fc287814712a2) (w 0x6140428181132e 0x2532287cd510336 0x1802287c50f1a36 0x2c8c2cf8be78516)) (q (w 0x2a743344c0f8ac2 0x101c20485030d36 0x10b41f9837f070a 0x2adc5958c0f085e) (w 0x21421f8b469833 0x1f4c3ad8b0f0f9e 0x179c6078ab7030a 0x30aa587cbc31832))) (q (q (w 0x10bc63b81610a1e 0x424016801701ce 0xad400680250222 0x132c3e74161915a) (w 0x16cc0b08ab70e3e 0x5c5878acb0bd6 0x4440198109169e 0x39c17781c3005a)) (q (w 0x17ac45041618542 0x2adc3e8860f0bce 0xa840b087df08d6 0x4245a7811101ce) (w 0x1df43f941618386 0x27dc39944cb8fbe 0x9fc19286691a36 0x17ec30085c90502))))))) (q (q (q (q (q (q (w 0x325428e8b230b3e 0x2cac265843908be 0x17a42f785ed1786 0xa845a7816101d6) (w 0x42401682ef01ce 0x31520b0c1c30222 0x132e4f189bf035a 0x4e426589ef0301)) (q (w 0x16c42f6829d0666 0x344ea8cf904b6 0x22b408480e70436 0xad40b087870386) (w 0x183406086788a1f 0x193c18580490392 0xdcc0c081850692 0x1f24395819306e2))) (q (q (w 0x15fc2e585d70ede 0x50439f464f8bfa 0x1f7e38180b3035a 0x17b4595841f10d9) (w 0xa2c07549f78bde 0x2843ef89f7161f 0x2862178181030a 0x2840c4854113dd)) (q (w 0x2022050c5fb085e 0x17bc2f68ce31922 0x172c3f3828b01d6 0x286456864f0142) (w 0x90203bc40b00ed 0xccc327c0af04ae 0x180419c870f085e 0x3ac1458bbf00fe)))) (q (q (q (w 0x1f743be880c8fbf 0x4e43ef85ef0bda 0x20440c98181030a 0xa8405087eb0e5e) (w 0x424016801701ce 0x167c0e18111004a 0x143c15a81610f0e 0x143e55588788143)) (q (w 0x1df60ab83dd1315 0x87a3efc53f07e5 0xd6431e876d1386 0x102433486630672) (w 0x10b43ef856711f6 0x17c428781890efa 0x2aa44884409915a 0x16cc2d8800d10fa))) (q (q (w 0x14fc55447df9596 0x60413d884c90f3 0xc6c31e8189043e 0x2b94334840f12d6) (w 0x270a10fc8790a7e 0xc941ad827f13de 0x21e43b6821f0672 0x150c11a8aa6843f)) (q (w 0x16d42b38c81001a 0x191c4c5838b079e 0x1f7c204821f11f6 0x39c15a82bb0142) (w 0x94084802d05de 0x70c0b088ad0066 0xfc411c88fe8143 0x16d42b3800d0cba))))) (q (q (q (q (w 0x191c4c5838b079e 0x87e45688fb0c86 0x21042058c610361 0xd6c47f89ef080a) (w 0x176c3348339064a 0x22b410f83850a7e 0x178420588fe843f 0x2bc0c48d1884f7)) (q (w 0x101466e44098ad6 0x34644f189ee880b 0x9ec20280af0812 0xdc40468ada84f7) (w 0x132c4f7828b1302 0x22b413d82210366 0x27542da821b01d6 0x17942f3821f0f0e))) (q (q (w 0x42401280a10bd2 0x58407381c3005a 0x17a458741b3856a 0x159c21786010142) (w 0x16d40d988fb105a 0x87c3c389d50b3e 0xad405085e50bce 0x22b40128109005a)) (q (w 0x452012c1c302c2 0x1d22016c97509ee 0x1d1a050c1411562 0x2860c080a10282) (w 0x32663f80c91709 0x290a0b0cb7f1579 0xa0462741b38b9e 0xbbc012823b04fe)))) (q (q (q (w 0x9ee30880a0843f 0x1d3a204c21b0c82 0x10244ea840b84f6 0x17b413f821f144a) (w 0x8ec17780e70542 0x2d3c0738c5f004a 0x17b458844098bd2 0x13a432186471626)) (q (w 0x9400481150812 0x102a204c0eb0576 0xa840e088830bda 0x8ec204800901ce) (w 0x102e07580250bd2 0x17b413f821b13a9 0xbbc15a8787042e 0x102a10bc0250476))) (q (q (w 0x85c0128a2514a2 0x15420c45e181d6 0x198432f821f00c2 0x191c320845d005a) (w 0x2415d821b0532 0x9445683270eea 0x85c2f0835b14a2 0xd6c5288d5d01d6)) (q (w 0x8ec17780e70bc2 0x87e0758217004a 0x17b42f481890141 0xa841ad86610ad2) (w 0x1844075821701ce 0x102410f84fd17de 0x86c0c48b1a88bb 0x1e0c44180c50816)))))) (q (q (q (q (q (w 0x191c22e81c1144a 0x85c10f8bef09fa 0x2420480eb0476 0x2c6a0e0c8ad004a) (w 0x27bc4828643018a 0x1dd443c8151005a 0x2415a82bb0eda 0x3160c488ad004a)) (q (w 0x188c323821d0185 0x6244f78bef09fa 0xccc20b85768187 0x150c0a8866902e6) (w 0xad406280c3144e 0x15ba062c189004a 0x1bc035802d0f1e 0x240a889e302e6))) (q (q (w 0x2fbc27e80c680df 0x16d410e806f13de 0x15a2063c189115a 0x2fbc27e821f98fe) (w 0x27542d8806f13de 0xaec0628787018e 0x6244568025056a 0x48c642864280df)) (q (w 0x544600806b02da 0x2d3c528885b021a 0x94150818900de 0x48c638854480df) (w 0x22b40b681730932 0x31e4bc85f0818b 0x31c016854719e5 0x2451381510eea)))) (q (q (q (w 0x8fc47f40c7915a 0x2a1c31e8acb0be2 0x10261c284070826 0x18f42ed8acb0be1) (w 0x348c20486670cd2 0x282204c009005a 0xa842ef876d12f2 0x184445680e7056a)) (q (w 0x15dc4fe440b8c86 0x102403780e70816 0x22b40e08269018e 0x102e15d82ef004a) (w 0x28ec2ed8c870ed9 0x188c32386690816 0xad406384090c86 0x9445681c104d2))) (q (q (w 0x357a205c2bb05de 0x367c199445d847e 0x34622f0c06f0aef 0x16d410e838b1236) (w 0x17c19587750436 0x191c311840b0bc2 0xaec06384090c86 0x22b401282ef01ce)) (q (w 0x31e03781c104d2 0x1f42133c23704cd 0x190c25f8ab70aba 0x39c28e8c7f0813) (w 0x102e063806f0382 0x190c094849501c5 0xaec064817502e6 0x1ac68c4129856a))))) (q (q (q (q (w 0x70407381510252 0x31c012840b00de 0x22cc13d84088253 0x9ee13d86428813) (w 0xa842d981290811 0x1e1c03781c101ce 0x15da063c0c7056a 0xad4063876d046e)) (q (w 0x31e03788ad004a 0x39c063823f13f9 0x1922063c06f004a 0x39c68e41298f02) (w 0x1be03781c10813 0x1ba205c0590665 0x4a43218b8511b6 0x9400482b50576))) (q (q (w 0xa2c545406f818e 0x25b22bbc4fd0c8e 0x15dc08a84e91642 0x19a431185c91626) (w 0x9400482bb0cce 0x1bc06381c1115a 0x16c422e85f08aef 0x13e432186470cba)) (q (w 0x1bc2bb854310fa 0x9a44568025018e 0x31742a5406f8382 0x23fc2f885b30eea) (w 0xb432484070826 0x2433086430c82 0x241c4b740c7915a 0xfb61f688fe880f)))) (q (q (q (w 0x25e42da85f10716 0x1cf461a87d08827 0x7040738a51156e 0x17c420284588a97) (w 0x62442d806b016a 0x16cc10e821b177e 0xd6c5bb87870b6a 0xce445682b50a96)) (q (w 0x9a40378325064e 0x15a2202c0250382 0xc9419380c70312 0x4a40e0826900de) (w 0xad40128009080a 0x236c20440c78576 0x2e1406380090252 0xad400481290c86))) (q (q (w 0xaec01281c1080a 0x1026279898a818f 0x191a22cc6490c85 0x116432f8b830826) (w 0x101406387750812 0x9a40378325064e 0x2415d88ad0382 0x544653406f804a)) (q (w 0x31e0c48a5110b6 0x2aa0e0c19b0fdd 0x2ddc035821d0436 0x624528885b02a2) (w 0x31dc5a444058b0a 0x624055885a8827 0x1ccc4f28cde89e7 0x87a2a5c38d02c2)))))))) (q (q (q (q (q (q (q (w 0x13cc10fc4591706 0xaec3c3821d0436 0x16402f81890012 0x22b401282370eda) (w 0x30c5284459856a 0x1db422c80c50187 0xaec195823700b2 0x6244568025056a)) (q (w 0x5442878a50818b 0x87a22cc1890666 0x87e01280090576 0x3240b681230c85) (w 0x294442d815100d6 0x31422c821f169e 0x624456806f004a 0x216c0498404818b))) (q (q (w 0x9415a8787043e 0x314192818900de 0xd6c06187748193 0x22b401282b50192) (w 0x1dd2061c0c5064e 0xf3c2da83c911ea 0x151405040c5915a 0x22b42f385eb018a)) (q (w 0x32632186110c8e 0xccc02c81750141 0x38c02cc1810272 0x102c0b9417581ce) (w 0x164050811f02a2 0x184431180c902ea 0x30c07382a10c86 0x1bc15a85eb0bce)))) (q (q (q (w 0xed202cc2bb004a 0x103c2a440c9895e 0xdfc1f580c9085a 0x242f58059005a) (w 0xaec012806f115a 0x1a4208842c80b3 0xb41bf83eb0192 0x179c2f5827b0012)) (q (w 0xc9c456835b01ce 0x30c1508059064a 0x317c15d802500de 0x136a02cc0c301ce) (w 0xb441640698186 0x11346bc40c99236 0xb60048129005a 0x58208fc5671af1))) (q (q (w 0x10bc229854b0abe 0x43401684b3023e 0x101c3c3859f115a 0x4dc0d480a0805b) (w 0x190c34d86110936 0x3240168115024a 0xb6456800901ce 0x61403f8cef0e1d)) (q (w 0x16d410e802d0516 0xaec15089d50436 0x167c061802501ce 0x179c07582b50f0e) (w 0x1a402c821700de 0xbe4012c06f0bd6 0x16656c87f2805b 0x3aa034cbc71815))))) (q (q (q (q (w 0x10f4213406f852e 0x1e5c0ab85408143 0x3261e086dc8187 0x4561dc83bd0bf5) (w 0xafa08fc13902dd 0xb417941258bd6 0x7345af82f4805b 0xcbc19880631352)) (q (w 0x4a60eb8ac880c7 0x2b2a072c0e50481 0x7ec1d88b8d095e 0x7444bc85eb0b66) (w 0x5d6264856082c3 0x258a10bc1f90059 0xe04613421b835e 0x87e0dc86d4843b))) (q (q (w 0x2a2120cc0117a5 0x13f459240a983b6 0xec61bc8cc684f7 0x2a321dac1a919d9) (w 0x1e7c06144058702 0x102e513845c8187 0x15ca22cc62b011d 0xe14202445d821e)) (q (w 0x1e3158006880b 0x33522a4c5631055 0x18ac6a5454b821a 0x15ce1d2838a8ac7) (w 0x29da2bbc0ff16f5 0x7d407543438686 0xbd457582f883eb 0x16662cc86468b6b)))) (q (q (q (w 0x27122d7c1d30b5d 0x164a2f0c41b1746 0x1c12324c7f11142 0x62c39145e18bc2) (w 0x15c0bb418b9a22 0x1ee232ec15902aa 0x1eaa32fc71b061e 0x260c331469b829a)) (q (w 0x1c8c52987ae8cc7 0x56236ec79b0dab 0x17843f9415980ba 0x1841fa45e18fa2) (w 0x1db60a087368e9f 0x18963ee8b090c49 0x1e060c4817314a1 0x1e1e3fa88290f15))) (q (q (w 0x1f423c5c95b0f25 0xc0c50f405980b2 0x1f7e083889c8f1f 0x1f72415c839153d) (w 0xd3c3dd48418a46 0x5c2426c8970e72 0x2bc447a465d8cba 0xe8e1d184b29107)) (q (w 0x1d4444bc30b06e5 0x137c35b86b90392 0x241607f87a091b7 0x129c2528ab915c2) (w 0x1e8457687a49237 0xf0e1e1852e92b7 0xc740278245043d 0xefc0ae4963863e)))))) (q (q (q (q (q (w 0x25ae1ad89ee82bb 0x132a4b6c6130145 0x2c7222bc54108ae 0x1014573496f81b2) (w 0x361448788f292f3 0x114c4bc48f38a86 0x25e64df8b2911ee 0x2fda4c0c10d145d)) (q (w 0x8845bc498389fa 0x1e1408e84aa938b 0x7fc58a49d588d6 0x1e8c468880e83ff) (w 0x96c12f866893cb 0x14ec0ec8afa93ef 0x1992512c9f70a7e 0x97c23586090c22))) (q (q (w 0xccc3da4a2f84b6 0x15c444a81391156 0x1474129825b145e 0x22ae51289f70a86) (w 0x4e40a183330f6d 0x94c4558749112a 0x27dc28e825b0a86 0xb40ef85928287)) (q (w 0x1f943f380310ae2 0x50c506859f03e6 0x764512887d0792 0x14520a1c9f70a76) (w 0x283420581f308d6 0xf6443e83c91a92 0x94c0ec814311fe 0x97c29f853b0a3a)))) (q (q (q (w 0x50e32389f704b6 0x21f229fc39516d9 0x634455c5430e8a 0x1cfc463871093ef) (w 0x1cf239fc08d13e6 0x268c37d48c7867e 0x28960c080ff0f2e 0x1192517c42f0add)) (q (w 0x1bea53bc0870116 0x33423b4a87832e 0x7ee0fd802c88ef 0x26ba545cd6501d5) (w 0x2a361bf83810c4e 0x2a9e04d8c070fcd 0x26b2554cc070f9d 0xf3c2b34aab887a))) (q (q (w 0x21e40ec891111f6 0xa2c2ff49119476 0x9fc04a8b0a9563 0x17c2564c1fd0bde) (w 0x2d5a4d8c42f1362 0x2b244d885eb080a 0x2aa43c1873e880b 0x255c4d885eb1616)) (q (w 0x11bc5608aa68e7f 0x2aa40c1808b0c1a 0x269c39f82690bde 0x10140e6804718ba) (w 0xc4c12181d903a2 0x97c2e4861110f2 0x4e419782a114ce 0x28ec54682590666))))) (q (q (q (q (w 0x159c31383590cd2 0x244445185690312 0x2d520e6c1d70cc6 0x15a40c481cd13d2) (w 0x198c0eb89111146 0x19a412c83330272 0x225412041cd86b2 0x23d443e83cb015e)) (q (w 0x97c28e81d915e2 0x17bc075813904ca 0x9641ac8333065e 0x220a120c1cd0a86) (w 0x90447783a3095e 0x14ec23a887903b2 0xd645338333065e 0x55c0e6854304b2))) (q (q (w 0x9060e6853b03b2 0x2c041e480c516b5 0xa2c53680790c8e 0x23ea062c5ef01d6) (w 0x744062426583b2 0x7640e6853b02ae 0x75c1208ac704ca 0x18a062c87906b2)) (q (w 0x90456380c5004a 0x18e2f3835903ae 0x177411c840b1a91 0x99a062c35910f2) (w 0x76402b88fb0286 0xccc0a9835910f2 0x2b1c2f88b99046a 0x7342a1835903ae)))) (q (q (q (w 0x364a02bc063018a 0x17c413f82ef1a4e 0x17409c832f0a3a 0x299c23a85350666) (w 0x15c12f82590a76 0x7342a180c500c6 0x39c477414386b2 0x63444a81810f9e)) (q (w 0x11d409c81430e7a 0x15c12c8a670666 0x14741ac887903b2 0x18c0e6853b0a86) (w 0x50e47b83a680af 0x219c15086111551 0x225409c83330662 0x76443e81430f9e))) (q (q (w 0x90628e835910f2 0x75c31388fb1395 0x21f402b853b10f2 0x364a132c1cd03b2) (w 0x99443383330272 0x15c120851d06b2 0x3160e68063018a 0x15c062814310f9)) (q (w 0x15e0e6887903b2 0x31612e80ad0539 0x1c420a1cd5b0b21 0x310433b41cd861e) (w 0x90617e82ff1392 0x16f212ec0f90555 0x164a132c3f907fe 0x1ed2133c2110412))))))) (q (q (q (q (q (q (w 0x1e8a14ec7b70ae2 0x8a442242ab95c6 0xe8e350823285df 0x170462c85cb1019) (w 0xa2403f8ccc8797 0x101628e887e87f3 0xe4099849b0c89 0x1224097440b8212)) (q (w 0x1fcc4508a728913 0x1f9c48e872a8937 0x14d66a2864e895f 0x2efa29dc8f105f1) (w 0x17060758535127e 0x189e406834f0e8d 0xce21680330a75 0x1f1c3b587f907f1))) (q (q (w 0x2d8c3f0464f8e12 0x1c3a331c5810af6 0x15a239fc70d17c2 0xf762a08c3907ba) (w 0x30043df875f07f1 0x17bc33180eb0e06 0xcc015853a8ebf 0x1c24196870a8067)) (q (w 0x33323f0c1970a77 0xcb403f87c90ede 0x1d7c3f0864f0a76 0x17bc331881701d6) (w 0xa844d4453b8bd6 0x1fc229dc5e70a76 0x193e3f2880b02ea 0x1d7e3fa8d770e45)))) (q (q (q (w 0x1f866bb8d250fd1 0x22c422186b70801 0x1c7428f8bbf15de 0xff43f0872d0e26) (w 0x198c3af85610aba 0x22c2200cb07169e 0x202c3f88729061e 0x10065a78b070802)) (q (w 0x1cb23afccad1015 0x21a23f0c7e905ca 0x20f41c983ff0c2a 0x1e141458c5715de) (w 0x35dc390871d10cf 0x1544331809f0fc2 0x106c3af853b0802 0x2bbc1ff88688fc3))) (q (q (w 0x1334261828b18ae 0x35dc390c7210e3a 0x29642c7860e90d3 0x275402481471776) (w 0x247466682c90616 0x11ac1458bbf109e 0x1fa43e587730e5a 0xb743af87e110d2)) (q (w 0x198c04f8313002e 0x14ec20085510836 0x1f860c9872c8ebf 0x64c38e872110cd) (w 0x1d7c6008bcf0fc2 0x27c33184010aa2 0x27e20d80eb0a76 0xa6a200c5231329))))) (q (q (q (q (w 0x2cc10d80c503aa 0x15ca390c453035e 0x262401b8a57092a 0xa6c0ea82131b32) (w 0x1c8408480b3018a 0xa6a062c0970072 0x84e04f81091a16 0xcc109825316d5)) (q (w 0x62414083710672 0x27c29d80c50352 0xce03b80328427 0xcc13082570665) (w 0x6a45ab8213015e 0x14ec04b8039018a 0xb241884033813e 0x2efc4278c570c02))) (q (q (w 0x1de16e864f0516 0xa2c300819b1051 0x2efc1288ab0815f 0xcc21780af00ee) (w 0x27c08c80390e42 0xce075853b012e 0x1de5df833913f9 0xce2f785eb0065)) (q (w 0x210c2db84f70815 0x179c29a8451089a 0xe410b8097115a 0x4240048d6d075a) (w 0x54c0d48cb8813f 0xd6431183331086 0x22b40068aeb15d2 0xb417a82b5013e)))) (q (q (q (w 0x2c1d681090072 0x85c29d80970012 0x23d4532409f8066 0x210c21685c107e6) (w 0x18c1ac8623169e 0x242f38aeb15d2 0xd404f853b012e 0x25940168b7d004e)) (q (w 0xb2013c033042e 0x9e01980270402 0x1c9c5e384bf05c9 0xcc01387e300c7) (w 0x7f40164027813e 0x259a013c033004e 0x49204fc9fb1a62 0xbd457480c585ae))) (q (q (w 0x4245ee820103f2 0x190a092c5ef004e 0x17bc4b28027018a 0x30c43fb41538bd6) (w 0x2c040d042018f5e 0x31432041a18a06 0x25940a981a107a6 0x4942f585ef004e)) (q (w 0x74c0fc8b14818b 0x2ba2062c027018a 0x42417a41259912 0x54e0058bef0bc6) (w 0x2eb469581ad08ad 0xa8404f41a18302 0xbcc14581d3146e 0x3ac2f585e7162a)))))) (q (q (q (q (q (w 0x7e40928964813f 0x27e2f785eb013e 0x18c04f8baf0341 0x17bc075815303e6) (w 0x6241ee89ee813f 0x54c0f98063013e 0x27e274878c80c7 0x18e04f802700c6)) (q (w 0x1a4a04fc8ad12e9 0x18c06281258222 0x210c50c8a6a80c7 0xe404b83ab10aa) (w 0x42454081890382 0x4bc24880a6818b 0x96c056884301c2 0x1402053c9d100e2))) (q (q (w 0x262401b80e1074a 0x29c00681f91b32 0x31452881c11992 0x62442d80970072) (w 0x1222006c10900c6 0x345a740a7891e 0x3160c68744801b 0x250c0c4856d1176)) (q (w 0x54e52889ef09d6 0x19c20d0c9ef021a 0x219452841f98542 0x35445781548427) (w 0x2d4235812b03f2 0x13f420a8473133e 0x624109892d09ea 0x41422981a11802)))) (q (q (q (w 0x29443c18b2f0436 0x2ce44a189ef018a 0x250c52880c513de 0x5560c686ba81ab) (w 0x25c01c821b0165 0x1b46a641f988a6 0x554049821b0162 0x62422980d503f2)) (q (w 0x3144a189ef14a2 0x157c2fb865a80db 0xa2c42f40c593f6 0x18e4240865481ab) (w 0xdb44da86b90c3a 0x358a0aac5fd0b56 0x7e6184830d0c66 0x2b3a109c2c3187d))) (q (q (w 0x30fa129c7410c96 0x2dc42d68485058a 0x7e42eb86130c6e 0x22e44ca85d50d6e) (w 0x276c39d87310e86 0x134426b82578c26 0x156c12987410e96 0x1d2c309874104a6)) (q (w 0x774234860884a7 0x986242867d0db2 0x22e44ca82c90bae 0x276c39d87310e86) (w 0x18e431a82110c26 0xb5e3a58613107a 0xefc31b83650c01 0x17a439a43118b56))))) (q (q (q (q (w 0x6240d786f507f2 0x11e426a87110a9e 0x12fc45c831104ae 0x1d0c4ed874905ae) (w 0x184c325873b0e62 0x1d1a12bc2530e96 0xdc432986ef0bda 0x1bd41fc82950e6a)) (q (w 0x1cc43a18189035e 0x149c63142d78e76 0x1bc42d585ad136a 0x1cec39887430ca6) (w 0xc2429384848623 0x15a425f89210c6a 0x1cec39883110cae 0x94c12b82d70a3a))) (q (q (w 0x1cd216bc74b0c26 0x15a40c4884f0bda 0x2dc44908747097e 0x1d2c30982d7039a) (w 0x94e12b851d04a6 0x15a212bc4bf1571 0x1c2a16bc56b0896 0x13a42b64311852a)) (q (w 0xeae485895c874b 0x248c36b861912e5 0xeb61f083df0cf2 0x6e40de8b530edd) (w 0x1fcc57a87d087a7 0x102e5fd87b887bb 0x6140c0807d17d9 0x10560d6897880fb)))) (q (q (q (w 0x112e2fb8beb0ac1 0x23cc61280711631 0x150c2b589bf15ce 0x147c21a86b888a3) (w 0x10c4269855d0ac2 0x1226142889688e7 0x12460a386830301 0x3022269c3ff108d)) (q (w 0x15c09444d58872 0x3dc6ca44f5846a 0x88413f446d88da 0x28c166836e8a03) (w 0xdba281c751136a 0xdba29ac1811826 0xf7c214453b8c5e 0x2cdc2fa82728ab7))) (q (q (w 0x1b7c6ab883c8ae7 0x23722d6c72d0e4e 0x255443e81150b92 0x184c30a872f0286) (w 0x127439285a1107a 0x23dc1fb84e7097e 0x13a439684e10e4e 0x17ac39587290ae2)) (q (w 0x16de38f85e70e3e 0x138427384bf0b59 0x9822d6c4e90e52 0x2f5a130c61304a2) (w 0xb2413089950a4e 0x844392871d0e26 0x1adc10942618b56 0x195c29385d7090a))))))))) (q (q (q (q (q (q (q (q (w 0x1c7438982610cb2 0x16ac10886130e4a 0x12fc30989210c6a 0x16e439388f707ee) (w 0x13a439685ad0b16 0x84c36f872e8427 0x139c39384e909c2 0x10f404184248427)) (q (w 0x27bc04689f284c3 0x98437989bf0e22 0x17b438b872b07be 0x1c9c47b85b70426) (w 0x121620a86f284c3 0xce42b5875107ad 0x21e457285490d72 0x2554397839110fa))) (q (q (w 0xb3430886130c2a 0x1c74389863b107a 0xfdc27384bf0e4a 0x16842db872711ee) (w 0x1ca42b884e90e5a 0xf5e109872b04c2 0x19f42e782270b7d 0x18544aa83910d72)) (q (w 0x18ec41e82cd04ce 0x16842b883d70e36 0x12fc392871d0e26 0x1cac39388f707ee) (w 0x98439485b70426 0x1c42109c4e90e5a 0x26cc130c415027e 0x1c9c1b882950de6)))) (q (q (q (w 0x18042a18b1687af 0x84c19f83650e22 0x1bcc130889289c3 0xdc41eb82950e32) (w 0x1c9c323859f09c2 0xa5424242618426 0x1c9c43883730e22 0x1f41fc8d96890b)) (q (w 0x19dc39484150de6 0xcfc19e85a10e22 0xc2418683d709c2 0x1214130872d0596) (w 0x1c9c392871d0e26 0x12162a1856884c3 0x984270c18913de 0x65c4fd42618426))) (q (q (w 0xf5c38c44e7852a 0x1c444f7813f1126 0xd0427386f3082a 0x98639382610e5e) (w 0x18dc1ebc36b0c01 0x986130871a8a93 0x27bc2f68bbf0e2d 0x20b22d6c72716ca)) (q (w 0x118c25986470792 0x16b445c85170e5a 0x16b6397851d0426 0xf2445c86470e59) (w 0x1c444f1853d141a 0x147410987270282 0x27d21e4c5ad0e5e 0x275c26245ad8ae2))))) (q (q (q (q (w 0x9dc0f181eb0392 0x17a438b828b011a 0x1ca438f85ad0e56 0x278c1db8b65149e) (w 0xd3c1a683490e22 0x1c74389872f0792 0x147410987270e4a 0x60400c84c483c7)) (q (w 0x1c4c527871f13e6 0x84c270851d0e4a 0x504393887d076e 0x78e0f185430e22) (w 0x17a41d5848d135d 0x27cc04680eb0bda 0x2b9c22a871f0e22 0x138439384531b0a))) (q (q (w 0x7ae10981e30ace 0x10bc4d6835b11c1 0x159c2b486f30362 0x84c13081e303d6) (w 0x3ac2f4872a8363 0x1c4c14a83f911da 0x1caa0f5c7250e3a 0x351c07585e91376)) (q (w 0x114c20a871f0e22 0x1cbc39381eb0de6 0x6242b3842f0362 0x6c60f182130ad2) (w 0x78e21185570a31 0x7ae28f8521111d 0x84e1b4836b1535 0x98637d80810f2d)))) (q (q (q (w 0xf2638680810fb5 0x4cc1e380290085 0x3bc0d84029896a 0x4ce1c68c4c8087) (w 0xc21e3c8ad0a81 0x10c5d2445581fe 0x13162f780ea8087 0xa0413f80951045)) (q (w 0xdc446b87e089c3 0xce413f825b169a 0x1c322a0c1fd09c2 0x13842a08095117a) (w 0xce451082d303fa 0x1fa2169c3330016 0x34c53a832d15aa 0xa8440582d30da2))) (q (q (w 0x203a169c5e9101e 0x1f6c40985ad0bd2 0x22c4f944e18bde 0x9242378ac1133e) (w 0xf7c5a9860f0b7a 0x1d2c2f4880f0ae2 0xc4c3e584e106b6 0xccc02387db04d2)) (q (w 0xb4c40585ef0542 0x2774326860885a7 0x2b5a270c3df0b7a 0x1a7c1cc86b314be) (w 0xf7c2e1822f1582 0xb4e1698336845f 0x10dc300836b0c75 0x30c43d545418b56)))))) (q (q (q (q (q (w 0x3aa2abc9370fba 0x65c38445b78122 0xd2e4b4834a8b83 0x18760cb81930de5) (w 0x292a1e5c3df0795 0x175432a463388d6 0xf8428d464d8a56 0x51c23643e18296)) (q (w 0x193e4aa87b488db 0x258a32cc9f10849 0x196e10682ad05fa 0x2334156827105d9) (w 0x1a4e40b8d748d07 0x1fda35dcd3f0a95 0x2e8c24d46d19a2e 0x1b7e2968af48937))) (q (q (w 0x1912377c30106dd 0xa5c0084717897e 0x15c42df42978532 0x1cd63eb87d90e43) (w 0x28a239dc2ad1309 0x2c0c3da474188c6 0x168459b47458f6e 0x17fc06485fc8ebf)) (q (w 0x1ed467e87928193 0x110c60848178f6e 0x177e2ef8afe9047 0x1eaa373c6e7182d) (w 0x328a423c7af192a 0x2cc425c4855855a 0x1e6c0cf855c8973 0x147427884e90e32)))) (q (q (q (w 0x1e6a0cfc737097e 0x219e3cf8ab5022e 0x1e7c55a879b0346 0x1e9c1a788b88347) (w 0x14740cf87a50346 0x13ac3cd419f8e6e 0x12fc49089490596 0x15720d1c7a50e6e)) (q (w 0x1e6c434c4bf0a4a 0x21e639b818d09d6 0x21e4294c2cb0a51 0x1e940c681a30f4e) (w 0x67e0cf8737097e 0x62c0d1c8690e6d 0x67c274879b09e2 0x1cdc0c781a28317))) (q (q (w 0x67e1bf8d2c831f 0x2aac0d1c5eb0f2d 0x244c2e4829512b6 0x13ec3c1887d0df6) (w 0x63c3cd879f09fa 0xc425f894d1762 0x1aac018418f8316 0x343c3cd437f8316)) (q (w 0x1aae3d38737097e 0xdfc35584fd1761 0x195a0c5c18b031e 0x1cdc1a788990bea) (w 0x62c3d2897d0c6a 0x62e25f818f0f4e 0x19bc5f6867f03b9 0x175c33b418f8d22))))) (q (q (q (q (w 0x63e1a08657031e 0x1a340ee834d12d9 0x63c15986a50d6a 0x128c33886090b1a) (w 0x8443ca87530f3a 0x248418486130c6a 0x63e07b80fd097e 0x25321bfc7850061)) (q (w 0x13ac018837f031e 0x18ac49082cb097e 0x2ec44a6418f897e 0x13f42c6c03106ff) (w 0x12fc0c787a509d2 0x9842f78916831f 0x13e43cf84cb030a 0x2ec437d81910316))) (q (q (w 0x1e7c27484f90996 0x1632265c7190316 0x12fc29444f9897e 0x64426587a50a86) (w 0x1e7c27c84150df6 0x1c640c5818f0f4e 0x9842178ad88323 0xb5c557888d0f46)) (q (w 0x6440d5827b0f06 0x1e7c0c787a70a86 0xb54198418f8316 0x52c2ac81828323) (w 0x15741dc81eb0cde 0x253407b80fd0ac2 0xc43c2819b05ab 0x12fc3ca87530f3a)))) (q (q (q (w 0x1e6a265c18f0f36 0x14a60c784f98336 0x298c2c6c12b0159 0x1bec0398a5d02ee) (w 0x252c64a81990f2e 0x15842ae842f0a3a 0x1e7c26588390a52 0x63c3cd818b097e)) (q (w 0x1cc51e8a008333 0x14a61ad8385033e 0x125407182db0ccd 0x62c1ad8a5d02ee) (w 0xd6c0b1819081c7 0x604073850a82c7 0x241c0b181710272 0x1414071835b01ba))) (q (q (w 0x63c3cd8719032a 0x199c24988a30316 0x37628e818b06b6 0x147406e852912e9) (w 0x3494018818b0f3e 0x15740c7879b0e32 0x1e6c38c8195097e 0x105c50040dd831e)) (q (w 0x138c2a38669147a 0x1d2071c35b12ea 0x199c45182db03ae 0x374071819f10ce) (w 0x6540c5879f06b6 0x1e6c38c8d250062 0x1c640ca8cc1031e 0x63c3cd84bf0332))))))) (q (q (q (q (q (q (w 0x32540d187a080eb 0x12fc0c7879b107a 0xdc206ec7a50c5e 0x110c41186b90b76) (w 0x18d4184830d0c2a 0x1e543a9879d0c76 0x15741fe87a50f26 0x1e6c0cd84bf1076)) (q (w 0x27041b940e3831e 0x14ec31786b9067a 0x18e20b1c6150c2e 0x38c1e0816301ba) (w 0x66c41d855d07fa 0x1e543a9879d0f4a 0x1e4c0c7879b097e 0x64c38c40dd80ea))) (q (q (w 0x5c60c6873681c7 0x5c43cf8bff09f1 0x64612d836282e3 0x278c03980a51a29) (w 0x5c454340a58082 0x2ff2071c0e302e3 0x1e7c0c78195835a 0xb2c45a84c48333)) (q (w 0x96e0cc86fb01c6 0x10f421388f90061 0x30e40618261191e 0x6642b486fb0a7a) (w 0x15a2061c18f0f3e 0x23043cb83639546 0x1bea20bc5a10f3e 0x30c3d284170332)))) (q (q (q (w 0x4b2061c7a1031e 0x17a43d182ab0b96 0xc1c3bd8371069a 0xa5427383730616) (w 0x6b438c86fb07f2 0x1e743d380c30356 0x30e07187950ea6 0x4b6566829f0c01)) (q (w 0x1bec0d5842f052a 0x150c6c285690ace 0x30e0c780e30186 0x182430782c714b1) (w 0x144c4eb86d703ba 0x109405c814b0042 0x268c050885715b2 0x1d4c37d826118e6))) (q (q (w 0x10f43cb80e30f2a 0x162c0cc87970df6 0x38c09640218186 0x63c2b481ab052a) (w 0x278c22986fb085e 0x2863cf8021089e 0x27b40d5883504b5 0x30c0c7879f0ada)) (q (w 0x19a2010c0210142 0x2861ad8aaf081e 0x323205cc211197d 0x22ac33640838106) (w 0x4b603f8c8c8187 0x362a0ccc33f1ae1 0xc0c31b425b9116 0xba45f282e6882f))))) (q (q (q (q (w 0x124e42b8792889f 0x12564f78543169d 0x27da271c13902d9 0x29444a184950c36) (w 0x13e60718950892b 0x14160c7879b097e 0x1c644ba8d250061 0x63c3cd879f09ee)) (q (w 0x119c24386088a17 0x158421c81a288cf 0x38c25f818f0f36 0x14a616a87848347) (w 0x92c1e081631891 0x264c31d8639041e 0x20e438c82cb159a 0x14843d285290062))) (q (q (w 0x15742b0850b12a2 0x1e543a9879d097e 0x62c0ad879f01c6 0x3720b1c18f0f36) (w 0x63c0cf818b0352 0x111c37d40dd82c6 0x38c25f856101ba 0x180a1e0c18f0f36)) (q (w 0x170c222851f0a1a 0x1e7415585610aba 0x11163d180e30f2a 0x17ac3cb843b0ac1) (w 0x1dec0718ba7088a 0xce414483708877 0x151c07185db0cd2 0x1e9c3bd83f70876)))) (q (q (q (w 0x10e43cd42898c56 0xaac2e143f7831e 0xfa43d18ba70346 0x68e3bd816307b2) (w 0x176c3d18ba70e41 0x17ac20c87a10b92 0x10bc1fb87970346 0x12fc14486fb00e6)) (q (w 0x1e9c0c585470782 0x63c3cd81630ef6 0x1e6c07184bf0ac2 0x38c64a41a3831e) (w 0x182428685bc8513 0x172430880e30aba 0x1e5c2f582ab0f46 0x63c3cd89eb0512))) (q (q (w 0xd6c33485db097e 0x1e9c0c585470346 0x1c820d1c50502c6 0x1e8c2e487a10442) (w 0x17a433485ed147e 0xa262a3835b147a 0x67c14484f90f4d 0x63c3cd818b097e)) (q (w 0x15320b1c1a302c6 0x63c3cd80e3097e 0x62c0b181a90df6 0x170c3d1407580ea) (w 0xc8c28d85e70c0e 0x21c025804d0f2e 0x58e0718857029a 0x19bc23984411665)))))) (q (q (q (q (q (w 0x3b407481630cf6 0x158442b882f0a3e 0x1e543a9879d0aba 0x63c3cd84bf01c6) (w 0x1d43c981a304d2 0x58e26584f10e32 0x68c06e85ef04c1 0x58c03a879310ae)) (q (w 0x32543cd407581c6 0x248a06ec0e30f2e 0x2fe43fa4163898e 0x63e181836e8317) (w 0x18320cfc96d0ef1 0x11ac44988950ca2 0x27743ea41a3855a 0x1ffc43f85ef0a3a))) (q (q (w 0x30c40342898bd2 0xe0c19c8341067e 0xd82061c5870b12 0x76c332887f0a86) (w 0xd862c381d90b12 0x7542f485e5057d 0xb943b043c183b6 0x2f1c3718727097e)) (q (w 0x7640ea858917de 0x15c431942e583b6 0x17a414487ff0ef2 0x11ac0ec81d503b6) (w 0x25340738b8e8513 0x1d8437c87d50066 0x76c0ea81d91766 0x2140af8d488067)))) (q (q (q (w 0x11e2c38387008e 0x11220afc2490465 0x57c4138275011a 0x1acc35186c5008e) (w 0x2bb462b83ff0d72 0x15443e285790ffe 0xce41b640478626 0x201c318866502bf)) (q (w 0x11c2b886330c12 0xa2c01984c3099a 0x1624235828901d6 0x2ecc17288030b0e) (w 0x7540ed81d90ec2 0x11e13482be8067 0x17ea144c1db03aa 0x17bc3ea42bf885e))) (q (q (w 0x17a43ff8a2907d3 0x11ac3d9828901d6 0x7540ed81d90ec2 0x67c3ff40338066) (w 0x1ecc06183c106c2 0x200c0ec81db03aa 0x34ec17c40c385ca 0x1da0cfc1d5097a)) (q (w 0x1da4393823f0326 0x67c0738111021a 0x17a40758d6f08ea 0xcc1c483870706) (w 0xc3c39340778186 0x283425f84eb0c76 0x1ffc2b88955071a 0x200c1c485a100ee))))) (q (q (q (q (w 0x7645d9803305ca 0x1ffa019c1db03aa 0xf7c5db40778bca 0x16742f2838d0ffe) (w 0x160c046827703be 0x17ac3ea40c38b0a 0x3ac14580c3033f 0x67a019c0330bda)) (q (w 0x30e2f680eb011a 0xbac073824d129d 0x76c0ea86e30a12 0x14220cfc79f03b2) (w 0x7640ea81db115a 0x30c2ad87d48513 0x1de03b87fb1526 0x67c1c6889f0ff6))) (q (q (w 0x200c1448bb90fc6 0x30e019879f115a 0xe540f484c50fa9 0x12ac1c6859d1766) (w 0x7542c181db08d6 0x3fc0ef858503b2 0x7540ed81d90ec2 0x30e06180330f3e)) (q (w 0x28343fd838d00ed 0x248443a84bf16e2 0x75414483890ef2 0x22b440181d903b6) (w 0xdba03bc0330186 0x22442a18339092a 0x1dc019828910fe 0xc0c26488b08067)))) (q (q (q (w 0x30e088884880ef 0x7020cfc8230abd 0x24f429742898066 0x1d9c2bc85cb0a06) (w 0xa4c01987ef0f8a 0xa4c28183c285cb 0x336464a845f0b8e 0x1fbc3e287670af2)) (q (w 0x8444da43618066 0x14bc1b883730bfa 0x1f143b3857905ca 0xcc3f785cb127a) (w 0x120c21f88da8423 0x15742af89ab069a 0x24f410888e713b6 0x172c1b087d51526))) (q (q (w 0x12743e287670af2 0x1ffc01987ef0512 0x45c5e342e58bd2 0x18ac172880710fe) (w 0x45e14480330fde 0xcc3f7845f07d1 0x2872172c4050512 0xd843ea8a930422)) (q (w 0x45c40182e50ef2 0x76c0ea85e90ffe 0x1a08bc28903b2 0x17ac40185090f1a) (w 0x117c25f87d50c8a 0x1fbc2c285890aba 0x76c0ea884f0066 0x45c075828903b2)))))))) (q (q (q (q (q (q (w 0x17f422180b8800f 0x1d9c2bc86531562 0xa2c01987ef0f8a 0x3ac144884f177e) (w 0x201a05cc007022e 0x1c28e80b90cda 0x45c0758bbf0672 0x1e2c385890512)) (q (w 0x1fbc28e887f1a5d 0x7540ed81d90066 0x1c0198a8e8173 0xcc3f781c10aba) (w 0xa3409640078172 0x2e600387828067 0x24c08bc19b0ec9 0x2f8c3f9412d90b6))) (q (q (w 0x190c4d7808f0fee 0x179c075848d0916 0x10bc2298843089a 0x1e3421685eb0bde) (w 0x64c0c241c1800e 0x70403c80930e2a 0x12b43c680cd01ce 0x2a9442d4093821a)) (q (w 0x39c0c280070312 0x70603c8093095a 0x136c0c4816f1285 0x123c049805d00aa) (w 0x33464c81c10916 0x61202ec4ad0f1a 0x2b420e0c61d00fe 0x191c4bf82f3005a)))) (q (q (q (w 0xc3c3868643079e 0xdcc2f581c10de6 0x43425680e70c3a 0x10b42f780eb0516) (w 0x2d3a02ec09300ba 0x7060c480938ada 0x1fd43f88b7f15dd 0x122c0478567135e)) (q (w 0x1e345068b13080e 0x17bc2f5842b01d6 0x12b406683eb07de 0x12b43c68c9900ba) (w 0x5ba02ec477019a 0x11da02dc05b00ca 0x329a02ec05d0962 0x325c1b940658352))) (q (q (w 0x756229828b00fe 0x1bec3848cfd0e15 0x288c072825483b3 0x76e6ac881281cb) (w 0x157c0c085231a51 0x62402d8a508423 0x34ac0328baa84ab 0x154230842c8513)) (q (w 0x1560b7806500b6 0x61c28b868315a5 0x6240718055175a 0x16845fc40558512) (w 0x205c4d786430a2e 0x38c34187b50f5e 0x15409c8181030e 0x2408985ef01d6))))) (q (q (q (q (w 0x334589846301ce 0x2834245848f070a 0x11dc2f584ad0962 0x235202ac05d0bce) (w 0x5435687590ae2 0x16e0858b4e802b 0x17ac23180e3002a 0x1542f3847700ba)) (q (w 0x265c6944289819a 0x60436e89af051b 0xac085842d085e 0x543aa402b81ce) (w 0x1541f982890056 0xe140668b1308c6 0x12b42588a0d0916 0x1742f384770bd6))) (q (q (w 0x60409c80e4802b 0x17406680e70bde 0x45a015c5e7002a 0x11dc066802b00b6) (w 0x4e40338a228057 0x26bc45940558302 0x154216842f0abe 0x61403c8181114a)) (q (w 0x167c3228c9680ab 0x245c59a81d905d6 0x4e403f805500ca 0x3ac0638181030a) (w 0xac00485ef0226 0x123c24585eb002a 0x39c5068b13070a 0x12c4256805d019a)))) (q (q (q (w 0x209a00ac5e708ee 0x24042b3402b9a62 0x3ac0ea818480ab 0x55c24585690312) (w 0x1740738055000e 0x11dc2568015019a 0x562f780cd080e 0x76a02ac0070829)) (q (w 0x16e31b863b0c26 0x21ea02ec0070715 0x1c43e4067800e 0x3960038838819b) (w 0x23ea089c00711ed 0x1c0094157800e 0x4600380108027 0xc6a0eac007138d))) (q (q (w 0x1c27b41d9800e 0xb9600385448513 0x295218dc00715cd 0x1c5b34361800e) (w 0xe1e0038b768707 0x2e321c4c00716f9 0x1c61c438b800e 0xf0e0038b388783)) (q (w 0x322a1f4c00717fd 0x1c5cd43eb800e 0xfce003877487df 0x336a1fbc00713c5) (w 0x1c10d4405800e 0x105600388428437 0x582215c00718b9 0x1c51c4161800e)))))) (q (q (q (q (w 0x11060038b688877 0x143a222c0070ef9 0x1c13d4461800e 0x115e003845684f7) (w 0xb5a23bc0071829 0x1c22842d7800e 0xa5e003829688a3 0x652052c0070149)) (q (w 0x1c1b14195800e 0x1e003882a86c7 0x109a256c88b1319 0xe2401644278cb2) (w 0xdca258c1d70713 0x3fc6a844cb85c6 0xdec52544db8f7e 0x8a42e144f786f2))) (q (q (w 0x1ea41bd837701d6 0x267400a83a889f3 0xddc1ba8bb6802b 0x287c32d89fa8753) (w 0xdec46a45058682 0xddc48c450986f2 0x3fc255450b86f2 0x143e1d487bc8a1b)) (q (w 0x1ea2294c19706e5 0xdd446745098a12 0x2e438e453b86f6 0x66c0c986ff0f82) (w 0x35fc333453d832e 0xdec1bb86090c22 0x13dc3e6815f06f2 0x57e14587cb0606)))) (q (q (q (w 0x13a438e8b4f1529 0x14ec3e3801509e2 0x1dfc1d487bd09b6 0x1e420afc77f02be) (w 0x46c38e44db848e 0x269c0d985c28237 0x169415285e70f92 0xdd418985910c1e)) (q (w 0xc3e1837b06ee 0x14240af826906f2 0x17a44d340038f8e 0xdd42c884230be6) (w 0x1f1c0af837b06ee 0x57c2f680030f7a 0xde41bd860e8007 0x6ce19f8c2082bf))) (w 0x284cd6b02bd 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,548919),(3,64987289796530653948436616),(6,1008920128266493985),(8,98967590600843),(9,98967590600851),(10,127008090284239),(16,123707273224246),(18,1121499123834839191),(19,963884132261617799),(20,534855084482477764892679110800),(21,9298212957725321977873),(22,136901748514982),(23,118761685377159),(24,14362787926),(25,56628540203025),(26,13356163207),(29,12148154542),(30,65289410570967669760229511),(33,123705259122711),(35,8486340044054479568943),(42,123709487816849),(43,1139534413333717165),(44,8634085146068741914638),(45,76171477229706170340278328),(46,14228750536),(49,136903090692231),(50,66496713050082214595928203),(51,1139534414675706009),(52,9187491977384999256209),(54,113811735674913),(55,97318390079534),(58,14564114486),(59,544988887064698912),(62,117570471193471488761184273),(65,3800385093794521276433),(71,1117019163707097185),(73,972891879459979297),(77,59380809195562),(79,136903762043084),(80,76472860116363095112392857),(81,68727262240828),(82,68007981018575742002372745),(83,7859263322892843270280),(84,76473745627647470988599449),(87,9150621011624904220705),(92,139103321661585),(97,118209782341767),(98,563003285909757984),(99,8265132239754171080737),(100,297138254189013385769539436578),(102,139103322218696),(106,544988886594871328),(109,64383048328715367900954771),(110,1008919578443186230),(113,12214255649),(114,119311441690777),(117,1425454),(129,76471457997153916479946886),(137,123709622509772),(138,7248355399),(139,1008886590141939745),(141,684596076124315671),(143,8117288054694178029595),(146,118211393020039),(148,1139513522277163178),(150,8265073670418691309601),(153,936862531476611143),(158,123615100273530236125290510),(161,2109625644654627951987072470450248),(169,118207970197537),(170,20771641873126626801578155610669908002),(171,136904298930380),(172,102264984453263),(174,1115162498626862554142646482961081441754259482),(175,548914),(176,75264155684689052343541894),(177,16617317561422626852111848241207853062),(179,544999332492271641),(184,100065826226209),(186,544988887064903712),(197,1135043460572577885),(199,66524480462880),(200,1135011022429913265),(202,123709554925713),(204,3959873565),(206,837755302798901281),(207,2028481148541181607575075779002400),(208,118209782186017),(209,562997786136993818),(210,8633923006042299809964),(216,123709487775768),(217,3959832605),(218,671779),(223,91819019944070),(224,118761215688737),(225,842273747645841542),(226,1917155),(227,1621361843396649005),(228,14905419600110310195234),(229,92918531571846),(230,702645112874147868),(231,99515601338502),(234,14832836817),(236,1139547610023592096),(237,9298276029016866521177),(238,194620672491619),(241,3579024175356843401242),(242,544992186337779753),(245,14315123814493904764994),(247,10846928735012546469894),(248,2069053383298060412922936460328966),(249,14362820694),(250,100616656707630),(251,788223404620783751),(252,20771641892933667909840659516098027554),(253,1121523313359118505),(255,1040433780786364591),(256,9298167921727169224736),(257,1035923583082487942),(264,9297996736011987845142),(265,265742617873342497),(266,126455515504777),(267,1121499123834757255),(269,1013423727491358865),(270,1035949424760234190),(271,262473513392659557448776220682),(279,9774940824157369107820706218047308518519583424522),(280,10994736874783114616842),(281,10994736881380184383498),(288,960671695807917995167299452962),(294,1013428126947156118),(297,136349911851036),(298,8265132248550264102945),(299,119302850756663),(301,74961665795221627429716000),(302,391845606865551379),(304,927841588460568591),(306,58830449418317),(307,56631425966121),(316,463901001343385614),(317,1139539913442271385),(321,14905419600110645796898),(323,66527701622825),(324,136903761952921),(326,9297996736011987845147),(328,30239321489425),(331,810745251450986635),(334,1053968769124950074),(335,16711876713),(337,136123914096138964260731154650879536218118),(341,1053968768856514614),(345,11289668611578937106450),(347,118209782390931),(350,116010692018355),(351,14026637416),(357,136351656902713),(361,74961887160650264221007992),(362,247617327555220518914866036768),(363,1013430876330262681),(370,139103053611165),(375,3948067134974747607087),(379,1062978719843696715),(392,128652524994609),(397,123709286916241),(406,58830785011762),(417,563013732276854829),(418,118761684885527),(419,58829711204378),(421,8634004068080705339418),(424,2515266397298923014271456770277404),(432,121510599155912),(433,1013428677307007133),(446,14794739153262386675778),(447,963870386016682071),(449,842273747646120104),(451,6899906535768945041562),(452,1121499123834781831),(453,1040434330542112918),(455,68726658097231),(462,12027664488512367419398),(463,12027736546106405347334),(464,98531217821736868208263240),(465,14905446625006609326090),(466,1121520016703488160),(467,127008090284233),(468,5302149167),(469,8486475169637500330190),(470,170158133145859495819728945311153234526214),(472,2028471242300489109506482273075206),(474,4462667441652123926058495919726737),(480,9187491980133442781341),(481,123709823328401),(483,1121520016233332893),(484,1117005966950203407),(485,1135033557115854890),(487,16711819465),(489,15704121379),(490,128103306305670),(491,57179973820449),(494,8634085146068742012954),(496,5503574027),(498,7181320203),(499,12175328513094859710474),(500,123705595469969),(501,810742502202245275),(502,1062978718434410635),(503,98967590625448),(504,121509860958346),(505,9334894775043940892811),(507,123709890822301),(508,3689646078158121992209),(512,68727597793377),(514,517507299247044817684809220232),(515,16711835794),(516,139104932864213),(517,1116994970558857271),(521,123159127916625),(522,116562259992721),(523,66528238960695),(531,247614305093066008950760161294),(533,6899906535768945041547),(536,53331616178208),(541,1121520016166199441),(544,98967590600871),(546,1139547610023600335),(549,20771641875601599816786269470785290272),(551,88859811129698100147765288),(552,76473192180265072360398993),(554,117659958435863),(555,1121520013012082833),(556,1035928528602734689),(558,1035946125621125267),(559,53332488609824),(560,1139547610023583904),(562,247614305056154502556540813318),(563,53882311598165),(566,5839118355),(569,123314123386399516724035609),(571,1013430876934668495),(573,145657469730896578290034604044681839067154),(578,1139534415279685789),(580,25841274978329),(584,4966318099),(585,837769589873180686),(586,139103053250593),(588,465519862336850895076083253388),(589,76170960747899207499472992),(598,74961665777159945289392178),(599,1053959970750283802),(600,1121499123834855559),(604,8154433776309922652310),(610,1695790),(613,247724370401951767),(615,7600743172038122463310),(617,2515288693821595278891962281033762),(618,563003285037121565),(620,123314123386405015691821122),(621,2150183024433192946639856491315210),(623,2434136767347830231678982132613144),(624,563008783870738511),(625,6936696433976766726171),(627,8389091345),(630,136903627759817),(633,8264934056631018258465),(634,1139534413333651629),(635,8389599299),(636,102266259202115),(639,15052993570294656000066),(640,792729752825872427),(641,1012672735015357640706493792288),(642,37782843023093190155943968),(643,9150688561780017922200),(644,6752183927553227538499),(645,548923),(646,47834259308599),(647,13824974895),(660,3758489617),(663,123315045737123898500644930),(664,123314123386407213708361757),(665,90068884532268669761585190),(666,265743168031686678),(667,3959767069),(670,16979091489),(671,544994385696841807),(672,544983938725650465),(676,544999333566218273),(677,1121522765482352793),(679,9298172441827256565916),(683,9298086856930588098586),(684,47830500761611),(689,1135033558055452728),(690,8486470661086043586694),(697,4021872149856814186534),(698,1884387),(699,463918595878543415),(710,537328847096122236276697055372),(716,136904701575335),(717,576949881743031783260958417076),(724,47832447057934),(726,68726658228303),(727,1135044010731446439),(730,1135044010731561110),(731,79724190720046),(733,123616354679162591376637986),(736,126453501706273),(748,307042076882487431396084695084),(751,9335151492319476555933),(752,8634085146071963271248),(753,134702658117778),(781,123708548259985),(782,10201727009),(784,13724936103172250435636),(786,9298212978621546463246),(787,1135033560404377661),(788,138554908508340),(793,68727597711447),(804,8634112177562647789606),(806,8389558349),(807,8486340009964115378234),(813,262473513687866016570915823662),(814,66497856892333821558685842),(815,1116994972370288697),(816,16443482301),(817,1753189),(823,14351864145614343323654),(824,68727597580338),(825,14499438098204019736582),(826,14647012050793696149510),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(832,113259898847265),(834,118477903405421912725274630),(835,76169927239274392038522930),(836,14499591230488700059682),(837,14647165183078376472610),(838,14794739135668052885538),(839,14499591248083033849922),(841,95667175604238),(842,10884029392041627942946),(844,3285287),(845,113262180548635),(846,3186987),(852,14429577351),(855,2028448957264014187361744988487686),(856,3187015),(859,14942313105852063088706),(860,15052993570294320398402),(861,136903627563161),(864,3187019),(868,43434669105184),(872,9298276029012705771609),(873,122408203798455938494070850),(874,8264979098121896648736),(879,563008782595235866),(882,391858252860178502),(883,14757953771298709995570),(886,481941790816600143),(887,32989040082969),(888,563016481660305512),(892,56630755123279),(907,136905574121561),(912,59380809392170),(921,1135035756072149085),(922,8634112167667311427626),(925,47832715681830),(927,9298275985027877978128),(928,116005658026043),(930,8634112156669644849190),(935,128656686538895),(936,1842027226665984034),(942,927821796849270862),(943,66527634972710),(946,1008886590141939808),(950,100066027552795),(952,32439351377949),(956,1135006073687965820),(960,8265132240304329556001),(962,5906292806),(963,9150621011631749890144),(964,123709488226505),(965,1116994974383554617),(967,563016477834666016),(972,463919145969901590),(982,9150593984536695742522),(1007,7932807100959110078600),(1008,136349643374625),(1034,13429788191944845393964),(1035,70730646787499306342891567),(1036,53331616153670),(1037,1049465170840576134),(1038,6980165699),(1039,6980165667),(1040,75264118786712700137881800),(1042,16443400242),(1044,1117019166458323040),(1046,9298280535915499290824),(1047,3959685142),(1048,1116994970223124502),(1049,9335169522660099391660),(1051,123157785346075),(1054,66528238952536),(1055,126456320278555),(1056,1135020362305347662),(1058,463901001410535466),(1059,8265069188805604884512),(1060,100617059221639),(1061,100617059246215),(1062,138550948626493),(1063,3758481440),(1064,12282380311),(1065,100617260548135),(1066,481917599413035034),(1067,3959685134),(1068,481917598943272974),(1069,15033565217),(1070,544984488548368416),(1071,544988886594879520),(1072,66524144877606),(1073,68723436617776),(1074,123709555343393),(1077,136904768675993),(1078,5839044630),(1079,1139513522008596634),(1080,3959881757),(1081,8264992611671437213754),(1083,55313890833607878395969606),(1088,63777177821203),(1090,1040432131183337622),(1091,9150593984536427307062),(1092,136905573982361),(1093,1117015865104793657),(1095,14315123807345938333762),(1097,32989308706842),(1098,6174728218),(1101,1035930179346415677),(1102,5792966772361025167496),(1103,66527366266918),(1104,1053968771675086944),(1107,118211795427475),(1108,139104932790453),(1111,102816619372691),(1112,544988887131815968),(1115,6494024117452704669832),(1116,68727597662268),(1119,2170465435547780508135207559380998),(1121,1117021357562339383),(1122,32439351566358),(1123,927827290380279867),(1124,1135035759427666013),(1125,16711065689),(1126,32439284351002),(1127,463924642386993199),(1128,66524144861216),(1129,68726658228266),(1131,100616656593031),(1132,102266863739049),(1135,486447588930183215),(1137,9187577545770603921478),(1138,1135020363916157006),(1139,68726658138172),(1140,8486470663288824971398),(1141,14228807815),(1142,68726658039856),(1150,544988886527762464),(1151,129758144315562),(1153,14228807835),(1154,1035927976699158551),(1155,14564352146),(1156,118210788769938),(1158,123709555318944),(1159,123709823721632),(1161,1139547061006074073),(1162,1121530462131003561),(1165,8486430115491096485970),(1166,5838684185),(1167,100617461899411),(1168,68727597629496),(1169,247613398214211335395356065798),(1170,1121520016703504534),(1171,1139547610627408053),(1172,262466865186225991416331493382),(1173,68726658187338),(1175,102265051119690),(1176,58830382293021),(1177,32437740740630),(1178,1040449725315375251),(1179,43433863675930),(1180,2454431560583041301546289728946210),(1181,128653330300961),(1182,59380540907593),(1184,59380608016463),(1185,10470162465),(1186,1035925232752582790),(1187,1040449725516931207),(1189,6973711533054597242934),(1190,5906292758),(1192,68725987016736),(1193,5839077435),(1194,66527366496326),(1196,118761685926023),(1199,59380138106927),(1200,136905574064343),(1201,2150183024130998385228195511517224),(1204,47832447057946),(1205,1139514622124163105),(1206,68727597785148),(1207,56826413324833400894414988),(1208,2068998919981883390543564107759622),(1211,14161469587),(1213,1134986279256711183),(1216,8597223188624259342489),(1217,9187491972433707212945),(1219,1040450275608289415),(1220,7969754636150751019153),(1221,139104932790485),(1223,15089733922307694616582),(1224,68727597342752),(1226,68727597793372),(1227,68725986951200),(1228,47832447057949),(1229,463924093772226634),(1231,136349911810081),(1232,9335169523212002951373),(1233,43432856993809),(1234,7969961757748177928209),(1241,824191721117319194),(1242,15089999657227509891106),(1243,14430118089),(1244,16617114724944771795730637837180223498),(1246,30238717460505),(1247,123708816728209),(1249,11878760480),(1250,129758143275051),(1254,20605488368702659740253697723727413314),(1255,123159127375905),(1257,50583441170465),(1259,1823994135250690054),(1260,12027736551604970176584),(1261,68727262240860),(1263,128657893703713),(1264,463919145969926223),(1266,9150639002935414358048),(1267,247611886577249404253492232224),(1271,10470228001),(1274,68726658187343),(1276,1013425928460714128),(1277,68723436552224),(1279,1135024767667241038),(1281,968390481405984914),(1282,6510280733),(1283,6174687291),(1284,32439150051353),(1285,102816485294234),(1286,118761685942470),(1287,2176963525618153365536),(1288,972895730301067417),(1289,51132592922694),(1290,1012659133566734209357168435218),(1291,1378133375638200343),(1293,58830449516621),(1294,68727597785180),(1295,68723436617760),(1296,103916064104594),(1297,842273197286178962),(1298,7600878292671192629274),(1299,1058449279075721355),(1300,58829375660091),(1301,58829711204411),(1302,68727597391913),(1303,1013430876934242385),(1304,9187518998982964994201),(1305,14563418192),(1306,43434669105174),(1309,1139539913106481325),(1312,7674638247921580048399),(1313,247605539200129040543652315146),(1314,968382781602865235),(1315,68727597760568),(1316,1013430876330262673),(1318,113259361976353),(1320,15033663521),(1321,32439284269081),(1324,1338782651207984607975840436797446),(1325,12013289554),(1328,481939041164943371),(1331,103366643761299),(1332,8265118744350733107257),(1335,136904768684149),(1336,134702389682322),(1339,247614305056168015556996513807),(1340,65289410557456870878118033),(1341,127005875363990),(1342,32439351566374),(1343,7969714102104837243027),(1345,69520097640890996886749318),(1346,2089335797133173826439968242941962),(1348,837748699420827695),(1349,100617260703790),(1352,11031603344631304355874),(1354,30239724142617),(1355,29922832695026112912244742),(1356,1049465171444301974),(1357,2213875032013178019887),(1358,12683960352),(1359,65289927079803932852248712),(1360,8486511180284925698087),(1366,103916332572838),(1367,1139534414742790297),(1369,113259361722383),(1371,43433863675926),(1372,48384350765111),(1373,53331616153614),(1374,7248609327),(1375,68723436568618),(1376,163425616307353245215308726278),(1377,56826413423925238221193362),(1378,842269349062525062),(1379,1139547061005811892),(1387,58829241442374),(1388,58829241442318),(1389,1135020366264647741),(1390,972895731240321170),(1391,1134986279055695888),(1394,1139544861848338604),(1396,136905574105255),(1397,1135044010731528359),(1398,66527702081584),(1399,66527702081583),(1401,1139547610761617589),(1402,58830046748698),(1403,8486475167988299972808),(1404,139100838273117),(1406,4787193422950786419182440184782988),(1407,9335151509361906786461),(1409,58830784872486),(1410,9150548933144977547322),(1412,1135035757279961163),(1413,117112015798416),(1414,5839077402),(1416,8597218685024632193230),(1417,16443400338),(1418,102266863780006),(1423,136903694819527),(1427,927841585306673206),(1429,8634112172071934607410),(1430,927841582420713487),(1431,138548935098401),(1433,1582191371073917348503010435743750),(1434,8486322008206566809616),(1435,58830852251686),(1437,3837386685927263756335),(1438,8486470661086043488339),(1439,9298194954321929101383),(1440,1135043460975263849),(1441,127006076756137),(1442,14462490573459618586630),(1445,1117021365884239977),(1447,15033630753),(1448,1135024761962668118),(1449,58830449401898),(1451,10470252679),(1452,85772310077578),(1454,1013428127618302105),(1455,103366643605651),(1456,118209782366361),(1463,9298212968718693679146),(1464,66528238952504),(1465,123615100178949695544115210),(1466,53332488224785),(1471,1135035763991093344),(1472,66526292156438),(1475,2028374673607142817089751238328326),(1476,554660008236503444125805297800),(1477,127005875388591),(1480,20771641892936387919147812837428363298),(1481,1135041810701648007),(1482,1139513522210095258),(1483,1053941280395296874),(1484,846779546028318867),(1486,927840490828922958),(1487,8486430115490425069607),(1488,102266863665299),(1489,1008919573410086987),(1491,8633913996085943459883),(1492,43985767284753),(1493,102265050628118),(1494,12483526683),(1495,963872585039691799),(1496,117659959230487),(1497,1035926881885814886),(1498,9150620988537844391975),(1500,47832514355238),(1501,136123914136696357036982884273683326713862),(1502,7600900817820719300686),(1503,4026916896),(1504,1008919572671488015),(1506,14942159963120948363279),(1508,8634112172063478898702),(1509,9298212913740494864432),(1510,62870562861605474578579596),(1511,126454038577185),(1512,56825417187140971892138077),(1514,8633913975198712193056),(1516,1116992773615460380),(1517,544988886527975456),(1519,127005875183751),(1521,68726658039855),(1523,6979977263),(1524,16949685328359529442341665865445228578),(1526,14351864159359312551942),(1527,136905574064281),(1528,10133700622),(1529,68726658187306),(1530,6510051384),(1533,8389091383),(1536,14362001441),(1537,4027015223),(1538,792729753094307879),(1539,7785340978),(1542,14351864157160289263626),(1547,13724936103170975105074),(1550,224307486441571),(1559,30238717362183),(1560,68723436544032),(1563,481918149437308975),(1565,3154427918),(1566,20605468086292753856943703840346406946),(1569,4026990639),(1571,5301813265),(1573,139104932905141),(1574,936862535235256395),(1575,12683968544),(1576,12282282007),(1577,102266863779879),(1579,66527366348848),(1581,824185123242246158),(1586,5839020054),(1587,936862535503691847),(1588,2515266397298923009767857142906908),(1589,136354475212833),(1593,43432856961041),(1594,8389320733),(1596,3283912302273648320526),(1597,1135043459364593742),(1598,14942159963120948437007),(1601,68727262158908),(1606,463901001410535438),(1607,56630687948817),(1608,56630687948822),(1609,3948067150369521066031),(1610,53332220174368),(1611,1116992772810154000),(1612,100615112966278),(1613,1134986277444886544),(1615,436899747228770336),(1616,824185123242172430),(1617,481917599077490714),(1618,481918149437284378),(1620,2250768515762013560846),(1621,118209782268057),(1623,43433863626774),(1624,53332220125216),(1625,15502639136),(1626,53331481591834),(1629,53331481722912),(1630,43985767284783),(1631,2535548817784198423396314847182882),(1633,102266795638811),(1634,66498483964537087903039633),(1636,6678442016945168629896),(1637,256731570193645609),(1638,30225580676782081947467790),(1639,3154403342),(1640,66524144853024),(1641,8264983604474263158880),(1643,62871780292669494613074056),(1648,463924643528040486),(1649,1053955570891857998),(1650,66496823744058005826723980),(1651,1117005969499996217),(1652,7969952794534623781014),(1653,53881908715575),(1658,58827831918639),(1659,3689785700192803373085),(1661,8633913981795178242106),(1662,481942341645951023),(1663,58830784946218),(1664,9298212968724331462710),(1665,32437740740622),(1666,9150620990736599302200),(1667,1135009369000509454),(1668,927843781712404495),(1669,100617193595030),(1670,102265050628110),(1673,136351925075995),(1679,1135035762783133774),(1680,9298212968718291025980),(1684,138550948364315),(1688,9298212957725321977899),(1690,927843780974084118),(1691,66527366414392),(1692,927825092632256536),(1696,435805674616520401644369838214),(1697,74961887246201611354824751),(1699,68722631114781),(1705,1892398),(1706,8486466127797655748697),(1715,98413471817775),(1716,1135044010731610279),(1718,842273747377504394),(1719,118210050842771),(1721,1117021358502240355),(1723,66523607859225),(1725,3154460710),(1726,932356183070220359),(1728,47834057793561),(1729,1925166),(1730,1139534415279661201),(1731,1121515068901195977),(1732,75264635318065312367788238),(1736,113260167282721),(1740,6752269527285920596103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2499736 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc418b802d0f51 0x77c0af87c10336 0xdec00187950b2e 0x1f2229dc7c706ea) (w 0x9fc2f482210b86 0x14ec140826f0efe 0x4440ef84590f96 0x12ac03c87bf0b2e)) (q (w 0xddc1ba81850302 0x1e540cd837906f6 0x39c3e387c10006 0xdec1ba87c70a12) (w 0x1ea2137c0030f2a 0x17ac13743778a16 0x17b43bf45098a1e 0x1c72137c26f0a12))) (q (q (w 0x18c408e87cb17de 0x182430884a5109e 0xde41bd837518ca 0x35dc38e411d84de) (w 0x5427484eb0f96 0xea43de811d0f7e 0x10bc5f3411d84de 0x13a431f856d0b3e)) (q (w 0x14f43e684f70f96 0xde41bd86090c22 0xea6137811d0312 0x319402b80e70715) (w 0x1f342f287c909f2 0xc3ca826f09ee 0xe2e3bf83a90f7e 0x18442528bef0235)))) (q (q (q (w 0xe2c3e5860918ca 0x9bc1bc837b06ea 0x1dfc1d487bf023a 0x1f2c274863e8237) (w 0x184440e859f12aa 0xde41bd83750c12 0x47608d87c704de 0x18b42cf863f0f95)) (q (w 0x1844252881d097e 0xde41bd83750c12 0x4743df811b0f8e 0x207410581ee8237) (w 0x41bd83750b2e 0x608d82690006 0x1a640008b8b0f8d 0xa8416382b30d4a))) (q (q (w 0x141bd815f0c12 0x46c001879506f2 0xfba000c3770626 0x15aa001c4b1042e) (w 0x2e403380a108b6 0x60a002c543121e 0x2dca050c0870296 0x253208dc00101d2)) (q (w 0x1f3a08ec60d1196 0x1c220afc71f123a 0x14a2105c7d7188e 0x2345cf426f852a) (w 0x27bc02a861c8567 0x36a1bbcb4f06eb 0x69c5ba40db88e2 0x41b4819e834f))))) (q (q (q (q (w 0xa4c1a88525033f 0x339c4274379851e 0x132c3ce8ccc86f7 0x2adc0468277036e) (w 0xdec145838b8002 0x61463e818086f7 0x744b843a98002 0x12ac2638049028e)) (q (w 0x11ac4a681850302 0xeec31a44a58002 0x1aba27bc5a70b22 0x145428d80491426) (w 0x133426189230852 0x1daa27cc00108d6 0x14260db81bd19c2 0x10d40508c0d03d5))) (q (q (w 0x142e00085610aba 0x154c0f583bb15ad 0xe3c406450f8002 0x14ee00089b88a53) (w 0x36427581ab0261 0x12a420f85608a7b 0x13ee27d83f6883f 0x2c22a2c42f084d)) (q (w 0x114c10d80b3014a 0xd8c27d82d6814b 0x53c08140b38356 0x2252081c00f0016) (w 0x41c29e421b8a3a 0x151e00088be89f7 0x19d22a6c0010da5 0x433c455b8002)))) (q (q (q (w 0x160e000867a8af3 0xdf22c2c0011399 0x435b437d8002 0x1626000888e8b0f) (w 0x1a3a2cec0010d71 0x433745a78002 0x17ce00086728b8f 0x275a301c0011429)) (q (w 0x44c746078002 0x18c60008ac08c5f 0x24e231cc0011509 0x45c8463f8002) (w 0x19460008bba8c8b 0x2f12297c0010a5d 0x460646538002 0x19be0008bec8cb3))) (q (q (w 0x14c22ecc0010bb1 0x467b45318002 0x19d60008ccc8ce7 0xa8a23dc00108f5) (w 0x409e42a38002 0x19e600089e6827b 0x136226fc00109bd 0x427f44d98002)) (q (w 0x19ee0008b3289ff 0xfe20aec00102b9 0x40fc43f98002 0x11ce000847283f3) (w 0xeb20aac00102a9 0x422543ad8002 0x19fe0008a588897 0x8ba03ec00100f9)))))) (q (q (q (q (q (w 0x465f422f8002 0x7ae00081ea8d07 0x582000c00105a9 0x32a41b84161842e) (w 0xa5464b42d58306 0x203a347c37106de 0x20443d187b70f1e 0x1a660cd87f68d23)) (q (w 0x2d4c2de82490c61 0x284c26c424987be 0xba430284a68d47 0x3ce18280f302ce) (w 0x59e1dc83fd0761 0x19da182c41f0309 0xdc41b9834d061a 0xa8460343b19322))) (q (q (w 0x1f746c0872e883f 0xd3430381c88d4b 0xf8e1f18a608d57 0x187c06b82a705a1) (w 0x169c344833b0612 0x35e0f786970be6 0xc7a153c6590ced 0x602168c31d009e)) (q (w 0x87a170c31f05c2 0x215c19e85a78096 0xbfc156831f119a 0x171c33b461f85fa) (w 0x1abe44980e28d5b 0xc7209bc289026d 0xa2615688c506ce 0x1c82359c5cb0135)))) (q (q (q (w 0x39c64845738ae6 0x144e2898a5a8d6b 0x7aa35bc3950851 0x2845ed86b98cb2) (w 0x1b162918777100a 0x157c5fa815d06e1 0x19ea0aec1410aba 0x51c2c146d3809a)) (q (w 0x46c0c281810116 0x2843a9879d08e6 0x7ee0fd8b428237 0x188418382cf06dd) (w 0x22c1cc84288c43 0x1b8e2e381ea8dbb 0x108c212801d0776 0x1bee05081470a22))) (q (q (w 0x22c342c5f30d09 0x1bfe0508857105e 0x196428584d10b11 0x24dc07547158142) (w 0x1c7601c81348e33 0x1c8a393c8b918d5 0x14b412947558362 0x722296c62b1172)) (q (w 0x184432b47598ca6 0x1d9e2f986bc8ec3 0x1d323b4c9b707ed 0x32f4671425384a6) (w 0xfb431286130cae 0xe3404888b701d6 0x241c35484bd0396 0x1e4217844d081e))))) (q (q (q (q (w 0x39403980ab016a 0x13c445440ab807e 0x13bc085803c881f 0x12dc0708474807b) (w 0x1fcc42c87ae8c4b 0x29e05384748eeb 0x32343ba85e50fe1 0xbc056477b81c6)) (q (w 0x216a017c1890072 0x24c0c4802f0ada 0x5ac01e402f8312 0x216a01ec56f07ee) (w 0x704085803d0e3a 0x2942017c189005e 0xbe0c4802f0ada 0x1eba01ec19b0fe1))) (q (q (w 0x1aa405640938336 0x39403981890072 0xbc275885b14a2 0xfdc2b4402f86ee) (w 0x187442d894309d6 0x5ae01783d10312 0x2d3c0e0c05513dd 0x5ae0b580390d53)) (q (w 0xdd408584eb0269 0x25621bac16b0312 0x42c09780e111d6 0x6245288b4f02d6) (w 0xf5c69b412f86ea 0xebc501416b8b42 0x10bc005816b007a 0x13c463584bf0216)))) (q (q (q (w 0x2d3c097802f09ca 0x37c0c8402f86ea 0x196035806502e6 0x112085c4eb0ad1) (w 0x11605680b10432 0x4be08987690ad1 0x300c0b5c18d0e71 0x15442681a101c6)) (q (w 0x204a0d0c1c10172 0x243422d41c18816 0x12d210cc4eb0312 0x8641e283d1014e) (w 0x2312053c4eb0312 0x39c10cc89306ce 0x65c37e814d014e 0x68430e894309f6))) (q (q (w 0x38c0868adc814f 0x13ac27d8b0b014e 0x29e0d0861d1286 0x10342088ce508e9) (w 0x32f407541a1870a 0xe344e7842f0bda 0x29c1e2802f0766 0xd7c1ae801086eb)) (q (w 0xebe2f289de86bf 0x12f40d0c9030341 0x3942728a510312 0xa0427943c5969e) (w 0xc0c19c815906da 0x48c071865d02de 0xf14093810d020e 0x31ac1ba8a510312))))))) (q (q (q (q (q (q (w 0x39420881d509e2 0x862091c0a7169e 0x12cc073848b023e 0x3aa08fc1890976) (w 0x48c506412784fe 0x38408f43c586ea 0xbc08b806b078a 0x38c049885b14a2)) (q (w 0x2d3c1ba81231422 0x68402e411f814e 0x2a7c25a804108e2 0xdd4091811f020e) (w 0x216c5288b4f0312 0x4340984041814e 0x1a641a0889302e2 0x294407081891316))) (q (q (w 0x227a053cb4f029a 0x1b2c0ef84dd0776 0xb1c110875104fe 0xdac18f83210c76) (w 0x152404c828106d2 0x2bc41480eb0c02 0x1fb40a680a718d6 0x5401e819b0ec6)) (q (w 0x113420a80e508f2 0x2d3c42d80930232 0x56020842f093a 0x114c30e80b31285) (w 0x216a00ac041002a 0x1060c4861d16ba 0x222a053c01510c9 0x41c53f411996c2)))) (q (q (q (w 0xbc0c4812d023f 0x62408f412394a2 0x4346b382f4823f 0x277c14082ef02e2) (w 0x45c03585e70162 0x17bc0758123023e 0x54020802f0312 0x29c01e809314a2)) (q (w 0x5c40ef8caa8247 0x3ac2d08cfd0ebe 0xf42f385ef13be 0x1aa409184eb18d6) (w 0x2d72020c0150082 0x48e1bb80150312 0x434098c45d1505 0xbc2f4830301c6))) (q (q (w 0x10401e837716e2 0x5c60918c6b0c26 0x68630983410cad 0x5c609181710d31) (w 0x18fc64181190c6d 0x11a415082a9062a 0x174c67f84e10c16 0x277c1e985710ba2)) (q (w 0x6840b88c6b0c26 0x273c01e869918d6 0xddc09180930082 0x5c633e859c8233) (w 0x79430586170c2a 0xe4450880e3055a 0x17342e78955071a 0x15fc2d0881f0ae2))))) (q (q (q (q (w 0xc862b883df0b7a 0xa2c07381310ef5 0x24c0178bc1146a 0x3ac0208123139e) (w 0x4c421c80ae8263 0x1044e785e901d6 0x31ac19089df0246 0x48c04989cf007a)) (q (w 0x2c2098c04106ee 0xd743a783f5052e 0x17240758afd0832 0xf7c67f85bd0452) (w 0x24c0c489df0ae2 0x294442d8073139e 0x13bc07282e51342 0xf408c813109ca))) (q (q (w 0x10400a812314a2 0xb94416404186ee 0x2d3c2788a5109da 0x191a08cc189074a) (w 0x46410e8a0d1036 0xe945a784f1005e 0x2c4443541198312 0x2bda091c4f1080e)) (q (w 0x36445388e914f2 0x29440178123020e 0x48e5a784f110b6 0x12dc02e80d11989) (w 0x4c608380d9114e 0x12ec589838d11c5 0xd7c0c8421d896e 0x484444865d05b2)))) (q (q (q (w 0x277c01f8571043a 0x1ac2f38cd70162 0x13b40988117025a 0x216c528802f0246) (w 0x4645a784f1007a 0x540208189074a 0x2c61a088b88083 0x1a6408f84f118d6)) (q (w 0x14741fb82e50126 0x47e2778a788233 0x38c442809d1799 0xbc0c482631126) (w 0x78c5e0409d8672 0x221435741218852 0x10641ec812101d6 0x12f44e7838d013a))) (q (q (w 0x33c49a83390126 0x5dc275813901a2 0x464039813102de 0x540c4811f00ba) (w 0x1044538107001e 0x14f442d409d81b2 0x41c0a98107013a 0x191c4c086ae813b)) (q (w 0xd0428e814d0e4e 0xe9c17286990126 0x33e0538a510082 0xce4073862502ed) (w 0x5340c488930432 0x45c035809301c6 0x216c528802f013a 0x11d2067c0a7019e)))))) (q (q (q (q (q (w 0x62408684b719d2 0x33c04e80a714a2 0x5dc0ac858c814f 0x216c52881890f02) (w 0x1a6428e80b0819f 0x13bc00a80cf05ca 0x1ac2788c6b0126 0x2944017809d022e)) (q (w 0x2c605384eb10b6 0x147417288b90d31 0x237c4ef40cf94a2 0xed403285c90bb6) (w 0x24c0c480cf0832 0x3ac42d8a5100d6 0x2440ac89cf00cb 0x17400a812d00c2))) (q (q (w 0x13c463584e509de 0x216c017809d022e 0x2c419c80a709d6 0x2462e481a080c3) (w 0x294403582550831 0x17b403240cf90b6 0x244067836102d2 0xfc095835f0d32)) (q (w 0x1842f580ad139e 0x31ac03580b10672 0x216c049811700ba 0x139427784f114a2) (w 0x62404e80a709d6 0xddc0208015005e 0x37c1a9816c802b 0x8dc2158ac28083)))) (q (q (q (w 0xd5c4b7811702a2 0x6240eb81d100e2 0x29445a78015005e 0x75405a406190b6) (w 0x2b0c08689891a16 0x62400a804102e6 0x342c0554065807e 0xce442d8189021a)) (q (w 0x31ac528801506b6 0x2482038cb4f09e2 0x172425f840114d2 0x1c44b689df07da) (w 0x3c27880e518d6 0xce45a780610022 0x294400a835b0d32 0xfb42e4865680e3))) (q (q (w 0x246309896d13be 0x246048864318d5 0x24204ec10d1311 0x24634c83850c52) (w 0x198431480e1018d 0x29e528835b169e 0x31c09b851d0e4d 0x216c5a7803f0312)) (q (w 0xe9c29187868157 0x2c631586131172 0x174058891518d5 0x24405380ab01c2) (w 0xd6c34c8071013a 0x3c42d80650672 0x29440a880410022 0x1840c48015169e))))) (q (q (q (q (w 0x7a41d3803c80cb 0xf3404e80e304e6 0x1c642d8b4f0312 0x1e041ad88ed0d31) (w 0x384038805d081a 0x2b4140842f080a 0x17c45b80eb13be 0x194110823b047e)) (q (w 0x5440208011007e 0x29445a780150312 0x1f7a02fc06110b6 0x53c0208013007e) (w 0xbc0c4805f022e 0x216c5288b4f002a 0xae406d404180c2 0x29e401f805d0026))) (q (q (w 0x1c0a7810701b2 0x1ac039811701ca 0x294442d80610082 0x540178189169e) (w 0xbe1d984b8800f 0x1401fc0b91285 0x1c00a818906ee 0x6344b08252802b)) (q (w 0x15a44a1831b092e 0x6241bb84eb0ada 0x24340978015000e 0x6241bb84eb0ada) (w 0x65c64b4007800e 0x10664a871e802b 0x191c43584bf14d2 0xec6a0405f800e)))) (q (q (q (w 0x2f0402c403b83a6 0x186145867480b3 0x1960c083450a2d 0x1c641784310e29) (w 0x2462c486b1073d 0x204204ec08b0c5d 0x147430886130cce 0x7242908586814f)) (q (w 0xba41a2860c8157 0x18dc10780ab054a 0x12fc3fe876f014e 0x13243f384d109ae) (w 0x18da053c24b0672 0x185c0cf40ab8bf2 0xdbc053855f0156 0x1ff43b784d113ca))) (q (q (w 0x602053c62b05ba 0x7458140ab828e 0x1442e140ad8036 0x83466540b1809e) (w 0x3dc2508602816b 0x33e11a80ea818f 0x1f6a06cc33d17d1 0x36e4078813071e)) (q (w 0x386010876d0301 0x59a000c0010f09 0x15742b087d30eb6 0x614024801d060a) (w 0x1f4425484a70302 0xc143f840e58f32 0x19ea072c0e50fae 0x1ac40f54107803a)))))))) (q (q (q (q (q (q (q (w 0x15843c283b913b2 0xf942e341198aba 0x60c02886b6823f 0x10d44f08465010e) (w 0x15742b080fd1426 0x29ea090c3950f32 0x24a40c1412381ce 0x196a095ccb5161a)) (q (w 0x19e4462812f86ca 0x1f443d7879b01fe 0x160a09bc7630fda 0x32d426c80f701fa) (w 0xf940a9c119094a 0x1d4c090879682b3 0x59e07f879d01fe 0x5a63b589050949))) (q (q (w 0x22c2558a1308c9 0x1dcc400845f072a 0x12426384c90fb6 0x1f5a0b6c1850302) (w 0x1a8c22f416f992a 0x200421c84a1018e 0x13240b687db0ee6 0x3dc07e811e818f)) (q (w 0x1dcc2358c9f03d6 0x13243d68831101e 0x20ba08fc1f3098e 0x184420f416d8942) (w 0x3940b3816e82e7 0x5e410d856e81cb 0x6243c284ab097e 0x8439b416788d6)))) (q (q (q (w 0x54c2ac885682ef 0x6d43cd87931986 0x129441b419188d6 0x6d40c880ff12d2) (w 0x646018846b0cc6 0x32920cfc695089d 0x107428c41a18682 0x48c0c041d58abe)) (q (w 0x1e4c5ed871483af 0x78e21887b10f72 0x1d43d18741096d 0x148c36287a683d7) (w 0x60c0c081d50316 0x83e25f89a48317 0x7ca0f1c1e30f5d 0xb2c438421b80aa))) (q (q (w 0x87613087370172 0x20ba11ac3411125 0x1eb400041238246 0x2e437e423783e6) (w 0x81c11682a28497 0x233453e80fb067a 0x20bc42b889311a2 0x1f6c3ec879719ce)) (q (w 0x1f4c3ad87ab0d36 0x1e2c49087ba84ab 0x48c07542638f72 0x1bec0eb42979862) (w 0x325406a855f01d6 0x1eac3dc87af0872 0x3aa16cc7b10eae 0x17b438c430583ae))))) (q (q (q (q (w 0xf9c2484321829a 0x1a143608229068b 0xcf40a9867717d2 0x2241878309061a) (w 0x2efc4178cb5010a 0x3ac1458061109e 0x1f4c3ad87db0246 0x53416e858b0642)) (q (w 0x54e49b83048247 0xb640a681230fa2 0x265c15283788247 0x23440f1836f05d2) (w 0x1e2c3d784d10872 0x211c3d587b90f26 0xa9a16cc7b10eae 0xcf419d804b0526))) (q (q (w 0xc8c33c8857105e 0x1e94153c2ad063e 0xc160a688010ee6 0x1c603884d70a15) (w 0x4c423a848f0cb9 0x4c60d484b7074e 0x15f431688811245 0x20640da85d91282)) (q (w 0x12dc1c6846315ae 0x39c0f9828f0976 0x135c268885d0116 0x20bc2af8175097e) (w 0x192c21c8c9510ae 0x62e0a6818b060a 0x60c0d3807b0d71 0xe9c17281310e02)))) (q (q (q (w 0x1f7425f84d701ce 0x1c7c19c88c703e6 0x1dc11a88b10302 0x1e5c67389bd1126) (w 0x62c3e9875b0fb6 0x1de09182d9029a 0x21c03dc2930545 0xcf407d885711a2)) (q (w 0x1fb43fa88930302 0x1dc3e8879b0ec6 0x1de09182d9029a 0x354a091c3390261) (w 0x1846a94131956e 0x1eac0a9813102fe 0x54a098c7b10eae 0x1540af418b829a))) (q (q (w 0x75c0758ab30172 0x53442b8cb3118e 0x4c40c582970fba 0x86c5d5413180ee) (w 0x2e438d80431702 0x2654288818082bf 0x17d42a686590742 0x19dc35f85ab0bf2)) (q (w 0x26d432686370392 0x1eec13186130692 0xa4c37e80a102be 0x23441b7826f051e) (w 0x1eac3dc87930f16 0x1ea0c5c7b10eae 0x1bdc38388d1067a 0x8720d3c2610d1e)))))) (q (q (q (q (q (w 0x6a605c80430042 0x1ddc402807b11a1 0x1ee19e83410f4e 0x224c010852d0f4d) (w 0x22c0d381a900f6 0x268c42b882f010e 0x4c40c5814d060a 0x42a03dc58b00ee)) (q (w 0x1f740f985430356 0x8d44b488c70e3e 0x1ec3cb8893137a 0x162c098818b029a) (w 0x111c42f407780ee 0xfe46a9407b852a 0x42e3ab87b10dfa 0x292203bc5eb00ed))) (q (q (w 0x1eba098c543035a 0x62e3dc878b1162 0x32bc13b80e710a5 0xa845c580eb1782) (w 0x66c1b3836b063e 0x160c60e860e834f 0x310c13a80fd062a 0x3ac5e0828b195e)) (q (w 0x30042c581a70bda 0x69e003819b0ec6 0x38c0d4c0ff0431 0x11b451483e1034e) (w 0x273c049883708d6 0x1dc003819b1802 0x15e41cb8784834f 0xf840ee86d70a9a)))) (q (q (q (w 0xe3c319864d08da 0x1c6c05c87bb0c26 0x1d5c3d587b90dfa 0x14e20ebc46b0f62) (w 0x1b640ee863308ce 0x7762e385830d9a 0x17b40758a3501fa 0x1c342368a2907c2)) (q (w 0xfec0da858b149a 0x300444a846b0a36 0x1f8210cc14d000e 0x24210dc99f07d2) (w 0x61c1dd801d0986 0xfec65784ab129a 0x24644a846b0a36 0x9d442c805303b9))) (q (q (w 0x2440be80fd01ee 0x86c2f680eb0516 0x198c0da83fb0432 0x6340cd88950a36) (w 0x69c0eb814d08d6 0x1c60081970326 0x14e2f5858b00ee 0x17f2038c071105d)) (q (w 0x2fa203bc57d0afe 0x16ec23d41a78452 0x147c22180f70b3a 0x327c0ba882f196a) (w 0xc343ce87530f46 0x534181888b0612 0x1c6c04c80a482eb 0x2acc16a40998dfa))))) (q (q (q (q (w 0x7762bc86a083af 0x83c2b042198462 0x2f430a8880841f 0x19bc2e3859d0302) (w 0x21419e86770cfa 0xc3421f84430112 0x3540308bbf0612 0xa4c0cf40d5909e)) (q (w 0xa8a10dc33d0676 0xa3c14980870116 0xdba10ec679030a 0x2e437a4231909a) (w 0x9861548644846b 0x98e3d5845f0f5d 0x1ee43d281990e95 0x1eac47e87ae8333))) (q (q (w 0x1f4c3ad80d4852f 0xb665e0806081ab 0xb962be857f1281 0x21c210dc21b031d) (w 0xb8609f833f05c2 0x602190c1b71af5 0x31ca04ec185013a 0x1eac37e808118f2)) (q (w 0xd7604680608647 0xd7e40087730fb6 0x1ec43ab8d0900c1 0x10cc143815486c3) (w 0x70618181c086d7 0x6240598a490c39 0x1eac67d87ae86eb 0xe165d18b0c86ef)))) (q (q (q (w 0x11621cfc84901d5 0x26c39a43a58186 0xee40da86e28137 0x215c3c2846b010a) (w 0x1c21d3c5610aba 0xb8446381b90e86 0x96c0cc8893119a 0x1c616e8bad06ee)) (q (w 0x794174824518d1 0x78c468818f19fe 0x1edc3c587b5053a 0x1ec43ab87ab0f72) (w 0x1c40ad805305ba 0x666158868480e3 0x17620f1cc0501d5 0x10e428f885d049e))) (q (q (w 0x98c64a894117b6 0x7963d787b90f56 0x1ebc3ab87b1046d 0x134430b8378846f) (w 0x62c468818f1a0a 0x7920c5c7930f16 0x1ee43da85a10bce 0x7962dc864b00a6)) (q (w 0x3ac0738849011d 0x96e1af88310f4a 0x352131c8fd0d35 0x206ac263126e) (w 0x198c2648c950eb6 0x10e42c2426383e6 0x37422f8bdb09a2 0xe943d087970f3a))))))) (q (q (q (q (q (q (w 0x96c06a80eb04c6 0x1f6a06ec0530c96 0xb9433b4305860a 0x14021afc69b0cde) (w 0xd7c0c188cd00f2 0x77c0db801f040e 0xa0429a833b067a 0x2344181818f10c2)) (q (w 0xab41bd80eb060a 0x159200fc0dd05ba 0x37606188e912ee 0x11ac4f0839509f1) (w 0x283c10f435f81ee 0x23344688617048a 0x7cc06e879b0f0e 0x3ac04580e706be))) (q (q (w 0x1b2442b882f0142 0x1fb43fa87f10fa2 0x14c00f88370ec6 0x3dc1fd8928803f) (w 0x37600c889512a6 0x7942dc85e7003d 0x3ec19d81f083cb 0x63c430828f0526)) (q (w 0x1e8415688d1043a 0x7c63eb87f90ed6 0x117c5ed84d10b09 0x87e1728439192a) (w 0xb663f6876305b1 0xe9407580d5052d 0x14c16e825b04c6 0x96e18287b881ab)))) (q (q (q (w 0x79432580710f25 0x35c32c809c80e3 0x286c1cc85890b3a 0xa3c14983e30b22) (w 0x13442d08571036e 0x117c0f8875f10ba 0x7c1728439192a 0x95412d8bdb00e2)) (q (w 0x14c0f280d506f6 0x3dc1d38236803f 0x7cc331811f129a 0x5c2f7812501d6) (w 0x7c02981e5011e 0x1d5c0c587b880e3 0xa44151409d8f62 0x2334113822d0cf6))) (q (q (w 0x215c07d80f510aa 0x203c41887a5029a 0x66206ac8010ee6 0x33d40428175061e) (w 0x2b42f780eb109e 0x1e843a98493105e 0x192c04e80d50f46 0x79400f841b00e2)) (q (w 0x8b433d40d780a6 0x29c0a688cd0306 0x22c40db80fb01ea 0xc0c668886105d2) (w 0x35403d80d7055a 0x7c20d8071013a 0x7e02981e50c96 0x12442e384690b11))))) (q (q (q (q (w 0xf8c51483911436 0x1fcc3e883dd1746 0x18e2038c7ed0ec6 0x2142e7833b0562) (w 0x13145778bbf19ea 0x215c3af802300e2 0x1fb43fa87f112aa 0x228441b87f30f5e)) (q (w 0x7e02981e5003e 0x20243fc876b034d 0xc0c668821a80e3 0x1dac3d082ad11a2) (w 0x19bc33b409d8ff2 0x135c0fc8636814f 0x1684309883d09a2 0x1d5c3dc87bb0f6a))) (q (q (w 0x179c3ee40d58f62 0x16e44068813043e 0x35c29180c481af 0x31600f805301aa) (w 0xa8406bcb6103e5 0xc3c4b186450e46 0x1e6c14984810612 0x105c4fd88b906de)) (q (w 0x20f42d083410de2 0x1fc43fb82010c26 0x1ebc3b187ed0fea 0x7c02985b9018a) (w 0x76c50886d0818b 0x42401b411f897e 0x1f7439780970072 0x47c31d8c95061e)))) (q (q (q (w 0xde5a0881308b2 0x22c402d80e71489 0xab418182e90c1e 0x77c1c680370f4e) (w 0x1ec3af89550e1e 0x204c40885711682 0x24f42974037901a 0x203c47385030b96)) (q (w 0x1ee40087731016 0x195c4b6876f0895 0x83403d86131322 0xdc1a089fb143e) (w 0x31400f805301aa 0x286c23e8170806f 0x264427b8343041a 0x27ec304836f1172))) (q (q (w 0x1fc43fb86130682 0x1ebc3b187ed0fea 0x31401b88a10fe6 0x11ea00fc053003e) (w 0x182c15882a9029a 0x16fa01bc7731002 0x1f203dc227049e 0x1cb438681f301e2)) (q (w 0x2abc33b81ad0226 0x10bc2d2856b0ace 0x17242ed85ff0bfa 0xd943a585430cd2) (w 0xce419f833b067a 0x1f63dc87731002 0x1f603e8bbf1b05 0x154333890f0a0d)))))) (q (q (q (q (q (w 0x2e42a18d85035a 0x1dc419c870d0e96 0x1ee403e836f04de 0x64026857880fb) (w 0xc540c081830b86 0x1bac60b82b1062e 0xcec19e867d0392 0x18142438a06812f)) (q (w 0x1bac3968c170c42 0xb3438687510172 0x25c1b88037052a 0x204c3b9880104ce) (w 0xa4c04b40378ae2 0x15c401b836f06e6 0x1ee4409807d101e 0x14c40087731016))) (q (q (w 0x12fc0ca4037803e 0x10c462407d8e1e 0x180412884d2818b 0xc24186836515da) (w 0x13fc36940d58b42 0x17ec07680e9125e 0x2eac686851d0e36 0x199c05c8d850b92)) (q (w 0x12fc37e867d0cca 0xa4c30886170c2a 0x341469b826f051e 0xce406a884f06e6) (w 0x16843ab87b1003e 0x16e402987b5006e 0x197c14a824a81db 0x2e1a089c36f06e2)))) (q (q (q (w 0x2bb437e85cf07f2 0xc2418683650172 0x1d5c3d8865f0606 0x57c0f7411f8226) (w 0x185c37e86890d2e 0x3414137828f0526 0x8c08f884f06e6 0x1edc14e875f0c9e)) (q (w 0x1d5c3da811301da 0x14c01b801f0f62 0x1c4c06a872881db 0x1212089c30f0e4a) (w 0x1d1c08fc27b0356 0x1cc43a180d482bf 0x16e4089815f023e 0x57e4278d828227))) (q (q (w 0x57a0b8c26f0469 0x340a089c33f0226 0xafa0afc5370b4e 0x244c2b581758b92) (w 0x7342a18d85035a 0xa2c14786f302be 0x1c9439485a1052a 0x62e186830f0612)) (q (w 0x8620cac2950469 0x91402580190562 0x340c0d981b904da 0x6520ccc5371266) (w 0xdc40c58199023e 0xdc2dc811306de 0x44e076801f00a6 0x19b42a686111079))))) (q (q (q (q (w 0x7242a185c90b9a 0x1ca40e68aed03e6 0x1cac0d887250e26 0x1a5c1fc81ee823f) (w 0x1a244aa80230dea 0x1d0c2b8875f0172 0xc0c44d87490e62 0xc3c1868365023e)) (q (w 0x534105418b8672 0x315c0d3c0b90166 0x47c0c58aaf085e 0xce4187830d06ca) (w 0x47e19e833b067e 0x16440c5c0231689 0xa4c3af85710d12 0x1cc43a185a1109e))) (q (q (w 0x11420e6c89b0e92 0x79638481db835a 0x18442b381750cd9 0x168469b8b71097e) (w 0x7342a1826f03ca 0xcec19f8339018a 0x31608f8373067a 0x15a40d384bf1a6d)) (q (w 0x3140b885430356 0x2552062c33f023e 0x1ec14586890316 0x1c4c39485710ebe) (w 0x1fe203dc72b0e4a 0x9fc23d81df0ebe 0x88403c82b101d6 0x6cc0cc8ca50372)))) (q (q (q (w 0x65409f85371a06 0xa041b7830d0612 0x5344d9411f86e2 0xc3403d811f0042) (w 0xdc40c78309061e 0x3b408980c506de 0x1ee0298037003e 0x3542b1826f00f9)) (q (w 0x1ddc402880d109a 0xfa4129407d8b72 0xa540cc872f0e1e 0x1f41b78371061e) (w 0x14c01b801f0b72 0x112203ec07b0f76 0xee40f789370056 0x1b1c34b866f0b9a))) (q (q (w 0x1a2433b8aed0c02 0xc0c18683650cfa 0x8c4088777100a 0xae3dd833d0676) (w 0x31613285cd0bf5 0x1d4424183bb0b39 0xac1b9856316e2 0x1ddc40287bb0676)) (q (w 0x20442b889550ebe 0xa3c5c3402b901a 0x63c5df8309061a 0x314015836f06e2) (w 0x15c43af89550046 0x1ddc5a0807d1022 0x14c03d880d100a 0x8e01b801f0aa2))))))))) (q (q (q (q (q (q (q (q (w 0xae3dc8c311b05 0x16742d181150b21 0x28c2818a1b0c32 0x203c2e5857111ce) (w 0x27ec1b7820d0056 0x1dcc40587b90682 0x118c43b402b9002 0x43450884b7071a)) (q (w 0x175c0e4854d03e6 0x1e2c32f830d0baa 0x12fc31b86f11322 0x1d5c3da883d0b42) (w 0x7ca01bc6130f62 0x6c441e81c90a9a 0x35a03dc7130e52 0x258c31a82a10a9a))) (q (q (w 0x1dac61885f50392 0x1f6127857f0682 0x1204150864501ad 0x168441e8963103e) (w 0x94c010807d1862 0xc0c106864b0332 0x100c2bf836f0612 0x184c1a086571172)) (q (w 0x1ec2e589fb0056 0x195c2bf8403049e 0x22e41068309061e 0xd0430989fb06de) (w 0x14c00f802b006e 0xaa423d401f8046 0x8e0c0831f0176 0xae21c86fb08bd)))) (q (q (q (w 0x116201bc0ff0a69 0xa3c151407b8222 0x1f633c80870526 0x1fc439480b90e11) (w 0x31605c82ca8147 0x19204ac09501d5 0x35e2918951097e 0x194c2e382830761)) (q (w 0x13e2076c991010a 0xe542368c9101fa 0x3f40c341138df2 0x14e436685c7015a) (w 0xf9431984670562 0x179c3f988a1065a 0x2c341fd8113139e 0x14c01e818d112a))) (q (q (w 0x1fb43b18c6b0f5e 0x1c600846b0336 0x7c0cd8837003e 0x47e648880a822b) (w 0x5e434d8c91107d 0x15120b8c0071802 0x1be40b3848102fa 0xe5444a8c9108da)) (q (w 0x30043b9880b0fb6 0x2f3a0bac0070cc6 0x6342e0874707d2 0x62e029801f022a) (w 0x66626684c303f1 0x62a0d3c83d16e2 0x198c60085090226 0x4540b88175000e))))) (q (q (q (q (w 0x9820c5c053003e 0x149c2d086f1145a 0x225447287dd0ce2 0x1f5c3ad80b908d6) (w 0x62c3408a4d0f56 0x454600817102ea 0x5c6029801f000e 0x59c13b858f0c65)) (q (w 0x2e4229828b1a52 0x26437e871b01d6 0x65c0038c010312 0x5345d6817b0326) (w 0x14c08a883f1a26 0x27ba04cc171003e 0x14740c482d706ea 0x2640038c01112a))) (q (q (w 0x7e08a801f02e2 0x26629c837d0d9d 0x1c60084cd0a81 0x1c6c05c87ba822b) (w 0x2b5c38041678dfa 0x5c630082950622 0x62e2cf8a0d071a 0x15840b8816d0645)) (q (w 0x190c311818a82db 0x167c0b681f3003e 0x104c2f285e10c8e 0x333c33a416d803e) (w 0x20dc623870482e3 0x12fc2b0818b8fa2 0x326a0b6c41302da 0x104c2af8841041e)))) (q (q (q (w 0x12845d441ab82da 0x157c10888411936 0x6ac0f941b18ac2 0x104c0b6818b0362) (w 0x62e45481fe82db 0x1cf438f851d0245 0x294c032889301ce 0x1eac34d882f05c2)) (q (w 0x188c2cd41238872 0x231c5c4825f15fe 0x8a413a837100f2 0xa2c3d58b9d0fb2) (w 0x3ac2d8842f0872 0x62c4c383d50bca 0x2c9c4548a310b66 0x48e00f816d0246))) (q (q (w 0x22a40ff86c901d5 0x1f20d5c7d10f5e 0x1e6c10e88570032 0x1fb43e881ab0363) (w 0x7c09187af0ec6 0x1b242a981188247 0x64208cc361193e 0x464075818b0872)) (q (w 0x4660f986630b16 0xe143648153026d 0x4643d787d1106e 0x46600f812303e6) (w 0x8a41ea8a4104e9 0x179448387d9128e 0x1cc14d8b9d056e 0x27c502873d0bbe)))))) (q (q (q (q (q (w 0x10bc21c87ab0516 0x18f425f85b30b62 0x7c2f680eb09e2 0x2f0442b87ae80e7) (w 0x17b407580730247 0x34e2039c11902da 0x1d442386d514a6 0x12fc00f84f100e6)) (q (w 0xe9c16c40738232 0x29ec0758361026f 0x3f407b866300ea 0x7cc4a680e701fe) (w 0x1ce08c84bf00e6 0x1f4203ac01f0c8e 0x1ebc3b187ed0362 0x11a428f85168233))) (q (q (w 0xdc419e867d0b3a 0x1c7c427830b060e 0x1f4c3d5875b0d36 0x10e421f84430516) (w 0x13c42f680eb0246 0x4da03ac01f00ea 0x3f407b8647097e 0x17b407583611a6a)) (q (w 0x1cc03a81f30cc6 0xa7c5f34073803e 0x1d645481ff01d6 0xa2c13a85db1389) (w 0x2f0404f8059084a 0x17b40758a330fa2 0x564095405980ea 0x127c65e81b50d36)))) (q (q (q (w 0x3f433185610942 0xb640f98d3501ee 0x1662c580591aa6 0x1a6c3cb88550fb1) (w 0xa2c2f2838b0f56 0x1cc02c85ed01d6 0xd046594059803e 0x1d63d587dd00e7)) (q (w 0x1cc3fb41238872 0xa4c1b940738f5e 0x1d41468152826f 0x1f72039c0730246) (w 0x2c9c21c87ab17f6 0x48e4cb87ba80eb 0x1ddc3d38d29054d 0x54e09182e5132e))) (q (q (w 0x1d40a989970fb9 0x16602c80730232 0x4da039c4390f55 0x22c617407585fe) (w 0x212459e81f28117 0x54e1b08d82826f 0x5660a986c91b05 0x3a4244833d0eb1)) (q (w 0x3ac38f8bbf1412 0x20bc42b85e90d76 0x54c0ac87d30eb6 0x124405085c682b3) (w 0x157c1ef850f0732 0x1cc3db856115ae 0x1ec43ab87b50f56 0x28a43fe847282db))))) (q (q (q (q (w 0x2dc23186ff0b06 0x21c1e9856511d2 0x20bc42b80e70032 0x62e0b682dd093a) (w 0x25c149826706e5 0x1f6406b89b30ae2 0x62c3eb87d30eb6 0x5b40a6862b0186)) (q (w 0x15c404b40c3803e 0x12245df80d70317 0x1f5c3e9875b0fb2 0x3ac2a586c90e3e) (w 0x5640b6814d0186 0x30e00f80590c56 0x14ec2c184d90f09 0x13400c80f701ba))) (q (q (w 0x20bc42b8cb50a3e 0x54c0a68c9f12a6 0x37623581b50b72 0x13640b783930f09) (w 0x6407b85830b3a 0x215c65a851f009a 0x53464f8953105e 0x198c0da80dd02da)) (q (w 0x16406181f308d6 0x13416c8d82809b 0xe1409b8a288187 0x60449b80e701d6) (w 0x1fcc41b87d10f5e 0x13602c804d0186 0xb9c14082211809 0xab430f8679119a)))) (q (q (q (w 0x1f74402877701d6 0x1e406b85570f4e 0x2bda061c857029a 0x12dc26f898b076e) (w 0x7cc07380ef01bb 0x12fc24081230302 0xac218845f12d2 0x1eac3c9884700e6)) (q (w 0x1ce31587b10eae 0x6d405b83b71245 0x118c23a8af70846 0x262c25d84b7071a) (w 0x10e41728c95097e 0x30c0a681d50a3e 0x64073801f0b72 0x1ab2061c82f10ae))) (q (q (w 0x3d419d833d0096 0x1e5c03a8893119a 0x6406187d30eb6 0x30e4178857029a) (w 0x3dc0da81630f2d 0x3fc58680e50982 0x640f9866308d6 0x20bc42b814d0186)) (q (w 0x13402c801f00e6 0xf4c172807c8187 0x20bc00c80e703d6 0x62c449407d90ae) (w 0x1d6c3cb87d900ea 0x35c03e87d70fa6 0x18ac0a6834b03e6 0x13402c801f00e6))))))) (q (q (q (q (q (q (w 0x13602681190186 0x204202cc4d90241 0x2032039c7fd0a0a 0xcf4151407d957e) (w 0x1845df81490112 0x17a061c07510aa 0x29f42c983010b3e 0x4660db81bd0ed6)) (q (w 0x6f43b78bf30eed 0x133c3ed41218372 0x4de0cd87748247 0x32a2079c0f30e35) (w 0x35c406414982f6 0x61400e889e82a7 0x32c20acc0fb03da 0x1d9c1ce416389ae))) (q (q (w 0x5b607f80fb01ea 0x22415782a50a8d 0x151a0c5c18505da 0xabc15285730736) (w 0x205c17687450b4a 0x1e4c3da87b103d2 0x15e41d141918f6e 0x9e4646804f048a)) (q (w 0x13e07a80fb02fe 0x21c0c180511575 0x1ed464887aa80a3 0x1f5c34387da810f) (w 0x143c35883a08357 0x6ce4cb87a68363 0x1eac37e8a890105 0x7362e482f68107)))) (q (q (q (w 0x3ce58280f30f71 0x3aa0f2c23d01d5 0x8ec07541eb83fa 0x7be14c80ea83db) (w 0x3aa0f8c2690be1 0x9a410141f984fa 0x7fe1348a8283fb 0x3aa0fbc1f701d5)) (q (w 0x9a45e642039732 0x83e1348944841b 0x3aa108c2690429 0x9a40d242159ada) (w 0x86642580ea834b 0x3aa10dc4f501d5 0x9a4349422785a6 0x8d656280ea845b))) (q (q (w 0x3aa01dc2690075 0x1c60040eb91b2 0x476235811c846f 0x62424284950ad1) (w 0x1eec3098d048477 0x190c4128b10847b 0x404328424b8c8e 0x2114176825d0372)) (q (w 0x5a43f8424f83d2 0x211402584da82d3 0x9563ab87b5191a 0xcf4127876b1879) (w 0x213c1648255055a 0x93e1458bbf00ea 0x96e2c0857b0c15 0x95437081190d15))))) (q (q (q (q (w 0x15fc12883ff102a 0x17c2cf86010bfa 0xb24145864b05ba 0x1fe459d87d280bf) (w 0x17c018824f0afa 0x2a545df8075109e 0x17e325862b05ba 0x17a08cc1010b8d)) (q (w 0x7c6c185b90bce 0x8cc05d81dc80bf 0x12c00c81b9048e 0x211453e82e705d6) (w 0x30f20eec1e9191a 0xcf453e833b03c2 0x7743da876b055a 0x30f2128c28b1886))) (q (q (w 0x310a12fc31d0446 0x266a0eec28b03ba 0x1ebc3d5895f039a 0xbb408c8676839b) (w 0xab412e822304b6 0x77417f82fd039a 0x211402581b90442 0x15d42dc81e9191a)) (q (w 0xbf412f41198516 0xab4128836705fe 0x4643da876b0ff2 0x192c00f862b0b72) (w 0x179c02f8d83046e 0x6c0db80a680bf 0xcf42d4873b12d2 0xdc17e812f06e2)))) (q (q (q (w 0xdc17f82ad04b6 0x18744df89ee8037 0x8ec01bc4fd02ae 0x2a541fc81668233) (w 0x92a097c7570f62 0x93c01884e90bce 0x192c31585b905ba 0x4bc156801f04b6)) (q (w 0x55e6c1805f0c96 0x2efc03a82fd04a9 0x59e3d8884f0516 0xc6a0e6c4e90495) (w 0x764041824b8812 0x360c02f87b508c2 0x17e0ab8189003e 0x97417680190b8d))) (q (q (w 0x30f433b81e9191a 0xb4418e81b90446 0x9441b382ff05fa 0xab412d82370516) (w 0x16e40ab805f0107 0x7c6c1864b0c56 0x18342cf8a6e80bf 0x12dc1c684630b2a)) (q (w 0x55e17680e70976 0x341c04280890545 0x30c403a833d0eee 0xab412d805f177e) (w 0x59e6c185b902ce 0x7a401884f102ad 0x2034127872f0447 0x18ac16e8c31152a)))))) (q (q (q (q (q (w 0x68a128c2ad04b6 0x24c34c8237029a 0x115a0d1c16700be 0x115c37e4255835a) (w 0x5ae0c4816b032e 0x6a611b8d290351 0x97e0c483c106e9 0x17c0b58bfb0351)) (q (w 0x171a02fc01f0346 0xbb412e810105a2 0x17c0b341a38482 0x29e0f380a680bf) (w 0xcec10381b7033d 0xdbc1b98a7d067a 0x218a0b3c2ad04b6 0xbb20cfc3411536))) (q (q (w 0x159a0dbc10103ce 0x179402f40cd819a 0x79e262804c80bf 0xf4049857119d5) (w 0x17c0f3823713be 0x1f6410f880883cf 0x202a103c7f3101e 0x262c23b409d813a)) (q (w 0x7c00d803109d2 0x10a00dc1e705ba 0x8743a4831107d2 0x87e3ec82e10cf2) (w 0xb8439480b30e8d 0x11520b3c1670602 0x1f5c04e821d039a 0x96c16e81bd0ae2)))) (q (q (q (w 0x2584018409d855a 0x6f6305832d0c22 0x14742fb8c4f0cd9 0x2c40258af5084a) (w 0x11fc2378611045e 0x172467f860f0c16 0xf7c2de85cd0b9e 0x109423e84fe839b)) (q (w 0x2c40258af50a36 0x7341528a430cfa 0x33fc1ef85bd0b9e 0x1ec43ab84c50f56) (w 0x1d43db829d0f6a 0x13143d540b180be 0x1edc05887bb0b5a 0x7a058c05f0f6a))) (q (q (w 0x150c3a441bd837a 0x2c402f801b05c2 0x15c40de401b83ce 0xb740b3801b037b) (w 0x6e05882ad03ce 0xab403981bd02cd 0x17c00d82dd03ce 0x13a46c4401b8162)) (q (w 0x59e3b7821e80e7 0x2cac07f85090439 0xab412d82dd0062 0x118c308801f00e6) (w 0x59c04e860f0c16 0x2c400d82ad04b6 0x1d6a00dc05f03ce 0x3ca039c1b919fe))))) (q (q (q (q (w 0x1c0c4816b00ce 0x46400f409d846e 0x8f2058c01b03ce 0xb740b587b90f16) (w 0x3ce058801b03ce 0x24ec0cb84570e15 0x6a41c781678312 0xab4595801f046e)) (q (w 0x3cc0f380b1098a 0x6e02f801b000e 0x151c34682af0dcd 0x30ec6bd8247015a) (w 0x16842d28bbf05fa 0x205c3db884f03d2 0x1d5c3d887b5053a 0x2b600d805f05ba))) (q (q (w 0x2024395824f0445 0x2b4156825b05ba 0x203c315805f0036 0x17c00d8cd1152a) (w 0xbbc1b28a7c8163 0x3ce1568c3703d2 0xcf403a80a71af5 0x215461b83210676)) (q (w 0xab412d80b10452 0x29e325801b015a 0x151c30782c70c11 0x40407c8d7b0946) (w 0x6440f488cf0b4a 0x1ed414e88170f6e 0x6c02f82dd0f62 0x20c18181dc815b)))) (q (q (q (w 0x192c00d805f1012 0x20e0538237015a 0x8a407989050511 0x29c11b80ad0106) (w 0x1eaa041c01b05ba 0x10842178079085a 0x2f8c61d838d07b2 0x1eec0f488cf1256)) (q (w 0x17c3da829d0f6e 0x1a42053c0830036 0x6c02f82dd04a2 0x1f2056c0a70106) (w 0x1f6156822901e6 0xd040f481a3046d 0x204440480ad033e 0xab412d807d0ede))) (q (q (w 0x17c00d8083014e 0x6a03ec0530037 0x3fc08e40839aa6 0x12fc1c684ba814f) (w 0x147412b8568815b 0x1eac1ef846b0a2a 0x6243db8093013a 0x1f204ec05f046e)) (q (w 0x2741568237014e 0x2fbc426876080fb 0x1eec180871b0166 0x8c421d86fc813b) (w 0x1eec2e5809d04de 0x27602f801f0f6e 0x2cbc0cb84570e1d 0x17ac00d40a78312)))))))) (q (q (q (q (q (q (w 0x30c40840b1809a 0xab412d81211862 0x2c4097808281e7 0x4be0dc83208203) (w 0xbf419e80c31879 0x18ac03a884f177e 0x404156825b0c96 0x6c029858b0c96)) (q (w 0xd8200dc083025e 0x6c0588083013a 0x17c041801b01e6 0x172c1a680c88037) (w 0x3e40f086ac80a7 0xa246bd833b067a 0x8a442a8c370092 0x6dc12d89df026e))) (q (q (w 0xa2c11b805f055a 0x1f603e801a8093 0x15b204ec0930035 0x6241e3819d09fa) (w 0xa1c1fe81548163 0x2c43dc878b143a 0x2f8c2e5842f013a 0x1ec43db87bb0516)) (q (w 0x4bc03e801b05ba 0x6a04ec08300be 0x274041812f0092 0x2f2c0b381c08093) (w 0x27403e801b00be 0x52461b40498092 0xab400d804910aa 0x2741098083013a)))) (q (q (q (w 0x204200dc0830036 0x99c01140499862 0x17e13380968047 0x91414982c302bd) (w 0x14dc1b8831f06de 0x33203ec13f067e 0x20e27484ed088a 0x2765df80d5109d)) (q (w 0x362058c42f0265 0xa2c5df884f0676 0x187409889ee8187 0x25a033c18900ce) (w 0x2efc4278097816a 0x38c3ce87530556 0x1e4c00f862b0f46 0x2d600d84c5174e))) (q (q (w 0x30c405a858b0185 0x1d4c3c985e7174e 0x131400d80e30f3a 0x33621d884c816b) (w 0xa2c1fc83710dfa 0x131400f87570f62 0x2efc066810a81b3 0x305a066c01f098a)) (q (w 0x214329867f0dd2 0x2ec30740f38112 0xb2407980ab08de 0xa744278bbf00c2) (w 0x18ac00d87570f62 0x3e626285e7003e 0x180409583b90739 0x8a418c86490b2a))))) (q (q (q (q (w 0x18e40e482730b4a 0x22432985f30d7a 0x1caa080c077010a 0x3dc07481f30a96) (w 0xac40a28ca30302 0x1c2074c4c5003e 0xb54164833d0202 0x6c1458bbf109e)) (q (w 0x4bc07484c50836 0x3e426285e7016a 0x161a080c64b01d3 0x24f421f81c90c32) (w 0x99c29182250caa 0x172c5f18bbf0592 0x1ed414e884f11a6 0x30c409787b10f6e))) (q (q (w 0x13142f3820101d2 0x14a074c5eb0202 0x10ec3a440538592 0x179c00f84c517aa) (w 0x15c404b410181d2 0x1c408080978452 0xcec19e8663025e 0x3e45df884f067e)) (q (w 0x7c315801b0106 0xa2c32580e90bce 0x25a038c5eb098a 0x484024880d100a) (w 0x3646188bbf109e 0x13142f3801f0c56 0x30a024c07101d2 0x4bc4fd80771a62)))) (q (q (q (w 0x1242c5828b019a 0x13142f3801b00e2 0x314c6bd404981d2 0x277c11480b51896) (w 0x7c26285e70126 0x682038c5eb0092 0x277c04984c5029a 0x12403886990bce)) (q (w 0x7c05a806d04be 0x13602680498092 0x31ec3ee8ce30de1 0x2532036c5a10a7e) (w 0x35544a640718246 0x21b40388395023e 0xcfc2b8802280e3 0x1cdc03e813f10e2))) (q (q (w 0x1d4c3ce80210f42 0x191a011c01b0f26 0x8c27480eb1532 0x191a03ec04d003e) (w 0x2eac02a89f91622 0x43c024804d09d2 0x7c011807d01ce 0x17c1b8407d809a)) (q (w 0x139c14a826f0ae2 0x1d6c3e987010fb2 0x1bf405c85b480bf 0x21c64780e7175e) (w 0x20e02481f30f56 0x213419f80b90e21 0x2eac0a680f11366 0x8c043c04d04aa)))))) (w 0x7c03e81f3009a 0x12f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3689785712290115633184),(1,9187320822454533054599),(2,9335065914028267380889),(3,1761313),(6,1008920128266493985),(8,98967590600843),(9,98967590600851),(10,1116992772810154017),(13,1523767),(15,2031802),(16,123707273224246),(17,8486515686089347678240),(18,1121499123834839191),(19,963884132261617799),(20,534855084482477764892679110800),(21,30226724559579828847902747),(22,136901748514982),(23,4665501443627175622582528554221702),(24,14362787926),(25,56628540203025),(26,13356163207),(27,136904298930209),(29,448182656862555543108865540143),(30,126458870415393),(31,1139534411253096481),(32,7600743158843915370520),(33,123705259122711),(34,515043508537341656271311437958),(35,8486340044054479568943),(36,1695930),(38,15033909280),(39,262474420308425731350481559575),(40,53331615809547),(41,309521281543996140074788323362),(42,123709487816849),(43,1139534413333717165),(44,8275478164164698871879740156035104),(45,76171477229706170340278328),(46,14228750536),(47,579418203378470903869006635040),(48,450385803542265870),(49,136903090692231),(50,972895723186290714),(51,139103322103841),(52,9187491977384999256209),(54,623996741834651800104933843031),(55,97318390079534),(56,74961887282264495381733398),(57,113256879153187),(58,3691323424),(59,827440),(61,8486470648441726771297),(62,1035946124277825568),(65,616563661100745923833728131130),(67,75262495284044538319429664),(69,43434400546823),(71,1117019163707097185),(72,36573769629541363930578966),(73,123157785034785),(74,79724190687278),(75,8486340023155637469216),(76,307039356430458417006519058460),(77,8634112167667311665194),(78,307045703659991320074297557024),(79,136903762043084),(80,5301862411),(81,9335088385292863995920),(82,68009715026031669142495374),(83,1135044010395533345),(84,76473745627647470988599449),(85,2147663891),(86,118207567044679),(87,9150621011624904220705),(88,932323193627697223),(89,123708950945945),(92,139103321661585),(97,252569993336666962727736197152),(98,9335169517711894126649),(99,74961001338589471073558560),(100,297138254189013385769539436578),(103,102815948431406),(106,307045703659991320075237269538),(107,968342645871214618),(109,9298276034513887756375),(110,189339823277406540112319349961235119753378511421276184),(112,1013409975340630038),(113,12214255649),(114,569520125518051612520117624864),(118,2535600812170845502468570789044230),(121,20605468066472413347261402089821192207),(129,1139513522344140947),(131,193140106259071069617402273802),(137,4464575991580751159330),(138,66525755678753),(139,1008886590141939745),(140,139104932864033),(141,6715051735428465164313),(142,136895036538902),(146,118211393020039),(147,792727004046802990),(148,1139513522277163178),(150,8265073670418691309601),(151,385059),(158,15089684368967763992590),(161,2109625644654627951987072470450248),(169,76170813106325545887727642),(170,2535600814590652685734022853492770),(171,75263602232781057076641830),(172,544992183451910151),(174,30226724573080182369550365),(176,9187519004478644084905),(177,66526963638304),(179,1121524965176066081),(180,69521499588897412538286112),(182,23576710133417695477161994),(183,8486430071511235362848),(184,450386354170494990),(185,16443138135),(186,74961887331804089134882842),(187,123707272380444),(197,2170465432223050018738192322396182),(199,66524480462880),(202,9335065896985366503452),(204,309521584107483445254775316514),(210,8633923006042299793455),(211,37783396497497187756466210),(213,76171477256723369118253106),(216,145657802727589068883301475527673260884040),(217,9297978721613478543392),(218,671779),(223,91819019944070),(225,842273747645841542),(226,1917155),(227,1621361843396649005),(228,14905419600110310195234),(229,92918531571846),(230,42039005839571430063514617702668156960),(231,99515601338502),(234,3579082724898228092943),(235,7600707109153491247136),(236,1139547610023592096),(237,9335106467317513691281),(238,477438189108650031),(241,792727002435403815),(242,129205167022126),(245,100616522227758),(246,102815813951534),(247,97318121644078),(248,128658297176111),(249,14362820694),(250,100616656707630),(251,765704855117422638),(252,11476983854),(253,136904701305001),(254,1035920284480225327),(255,69520097640877802478682159),(257,846779545893888046),(259,614088990132507265637630689312),(261,1035941173657387034),(262,62870489020577737673375791),(263,1035925232282550319),(264,126455045496879),(266,842273745699684398),(267,1121499123834757255),(268,100615582703662),(269,1139534413333635118),(275,74961887160647514367918126),(278,79167991627790),(281,10994736881380184383498),(282,842267148361449518),(283,704545),(285,139103322177569),(292,264948790004498734957665009670),(293,1139547610023600273),(294,1013428126947156118),(297,138555109376028),(298,136904298438801),(303,1121520016166199329),(307,56631425966121),(323,66527701622825),(341,1053968768856514614),(345,8486430115488344629263),(347,118209782390931),(350,116010692018355),(357,136351656902713),(364,1008919572671488032),(370,6778789967),(418,99740291179273087862595594),(419,58829711204378),(421,8634004068080705339418),(424,2515266397298923014271456770277404),(430,450403396600741920),(431,299612623036657774569319489542),(432,927843781712404512),(433,1013428677307007133),(437,20771641873126626986104143142921297954),(445,1117005969499742240),(447,963870386016682071),(449,842273747646120104),(451,6899906535768945041562),(452,1121499123834781831),(453,819698566112337952),(455,68726658097231),(463,100615381377070),(468,1823983689890267158),(469,8486475169637500330190),(470,20771256487531676735806756017280270342),(471,127008626262049),(481,123709823328401),(483,1121520016233332893),(484,1117005966950203407),(485,1135033557115854890),(487,16711819465),(489,15704121379),(496,5503574027),(500,123705595469969),(501,810742502202245275),(503,98967590625448),(504,121509860958346),(505,9334894775043940892811),(508,450385803542265873),(519,1139547609352282265),(531,247614305093066008950760161294),(536,53331616178208),(544,98967590600871),(555,1121520013012082833),(556,1035928528602734689),(559,53332488609824),(566,5839118355),(580,25841274978329),(584,4966318099),(586,139103053250593),(588,465519862336850895076083253388),(589,76170960747899207499472992),(598,74961665777159945289392178),(599,1053959970750283802),(600,1121499123834855559),(610,1695790),(613,247724370401951767),(618,563003285037121565),(625,6936696433976766726171),(633,8264934056631018258465),(646,47834259308599),(647,117269752556264099083395151),(649,98412867969051),(660,9298194899894627131471),(662,85770296565820),(664,15052993577442286829597),(665,90068884532268669761585190),(669,2028456387322359838346022978994186),(671,544994385696841807),(675,264949393471234821048244518918),(678,14942407690241203429452),(679,9298172441827256565916),(685,1787947744971800582),(690,8486470661086043586694),(699,463918595878543415),(700,1823976541990764550),(716,136904701575335),(718,1837523629186318408),(724,47832447057934),(726,68726658228303),(727,1135044010731446439),(731,79724190720046),(736,126453501706273),(739,1751918947952836614),(753,134702658117778),(769,123615616890470482393096210),(771,222653386547206),(781,123708548259985),(782,10201727009),(787,1135033560404377661),(792,17531121683048928624328710),(806,8389558349),(808,16616587303057544092882480982233595910),(809,1823983689890152463),(817,1753189),(824,68727597580338),(825,450413292205391901),(826,3689565013364829323278),(827,14315123789751604543522),(830,15089887040847405711394),(832,113259898847265),(833,309515236545922659105659748386),(839,1116992772810178592),(844,138553498501153),(846,3186987),(850,9298086838244058259503),(853,309515235217572420619851751430),(857,68726658031658),(858,83020040822863),(859,463918595677175822),(878,56630151036935),(879,563008782595235866),(882,391858252860178502),(886,481941790816600143),(887,32989040082969),(892,56630755123279),(893,2028481148843597592984707351707675),(907,136905574121561),(912,59380809392170),(921,1135035756072149085),(922,8634112167667311427626),(927,9298275985027877978128),(938,118207701319704),(942,927821796849270862),(943,66527634972710),(946,1008886590141939808),(956,1135006073687965820),(962,5906292806),(963,9150621011631749890144),(964,123709488226505),(972,463919145969901590),(1008,136349643374625),(1040,75264118786712700137881800),(1044,1117019166458323040),(1049,9335169522660099391660),(1054,66528238952536),(1055,126456320278555),(1056,1135020362305347662),(1058,463901001410535466),(1062,138550948626493),(1063,3758481440),(1064,12282380311),(1069,15033565217),(1077,136904768675993),(1079,1139513522008596634),(1081,8264992611671437213754),(1091,9150593984536427307062),(1092,136905573982361),(1093,1117015865104793657),(1098,6174728218),(1102,5792966772361025167496),(1104,1053968771675086944),(1111,102816619372691),(1121,1117021357562339383),(1123,927827290380279867),(1124,1135035759427666013),(1128,66524144861216),(1129,68726658228266),(1131,100616656593031),(1138,1135020363916157006),(1139,68726658138172),(1142,68726658039856),(1151,129758144315562),(1153,14228807835),(1154,1035927976699158551),(1156,118210788769938),(1158,123709555318944),(1165,8486430115491096485970),(1167,100617461899411),(1170,1121520016703504534),(1171,1139547610627408053),(1173,68726658187338),(1176,58830382293021),(1179,43433863675930),(1182,59380540907593),(1185,10470162465),(1189,6973711533054597242934),(1190,5906292758),(1192,68725987016736),(1194,66527366496326),(1200,136905574064343),(1204,47832447057946),(1205,1139514622124163105),(1206,68727597785148),(1213,1134986279256711183),(1217,9187491972433707212945),(1221,139104932790485),(1224,68727597342752),(1227,68725986951200),(1228,47832447057949),(1233,43432856993809),(1242,15089999657227509891106),(1243,14430118089),(1249,11878760480),(1255,123159127375905),(1257,50583441170465),(1261,68727262240860),(1263,128657893703713),(1271,10470228001),(1274,68726658187343),(1276,1013425928460714128),(1277,68723436552224),(1279,1135024767667241038),(1285,102816485294234),(1286,118761685942470),(1291,1378133375638200343),(1294,68727597785180),(1296,103916064104594),(1297,842273197286178962),(1298,7600878292671192629274),(1299,1058449279075721355),(1301,58829711204411),(1303,1013430876934242385),(1309,1139539913106481325),(1313,247605539200129040543652315146),(1315,68727597760568),(1316,1013430876330262673),(1318,113259361976353),(1320,15033663521),(1331,103366643761299),(1336,134702389682322),(1339,247614305056168015556996513807),(1349,100617260703790),(1352,11031603344631304355874),(1354,30239724142617),(1355,29922832695026112912244742),(1356,1049465171444301974),(1358,12683960352),(1360,8486511180284925698087),(1366,103916332572838),(1369,113259361722383),(1371,43433863675926),(1372,48384350765111),(1374,7248609327),(1377,56826413423925238221193362),(1379,1139547061005811892),(1387,58829241442374),(1388,58829241442318),(1389,1135020366264647741),(1391,1134986279055695888),(1394,1139544861848338604),(1396,136905574105255),(1397,1135044010731528359),(1398,66527702081584),(1399,66527702081583),(1401,1139547610761617589),(1403,8486475167988299972808),(1404,139100838273117),(1409,58830784872486),(1412,1135035757279961163),(1413,117112015798416),(1414,5839077402),(1417,16443400338),(1418,102266863780006),(1423,136903694819527),(1427,927841585306673206),(1429,8634112172071934607410),(1430,927841582420713487),(1431,138548935098401),(1434,8486322008206566809616),(1435,58830852251686),(1439,9298194954321929101383),(1440,1135043460975263849),(1445,1117021365884239977),(1447,15033630753),(1448,1135024761962668118),(1451,10470252679),(1452,85772310077578),(1455,103366643605651),(1456,118209782366361),(1463,9298212968718693679146),(1471,1135035763991093344),(1481,1135041810701648007),(1482,1139513522210095258),(1483,1053941280395296874),(1486,927840490828922958),(1487,8486430115490425069607),(1488,102266863665299),(1489,1008919573410086987),(1496,117659959230487),(1497,1035926881885814886),(1498,9150620988537844391975),(1500,47832514355238),(1502,7600900817820719300686),(1503,4026916896),(1504,1008919572671488015),(1508,8634112172063478898702),(1511,126454038577185),(1512,56825417187140971892138077),(1516,1116992773615460380),(1519,127005875183751),(1521,68726658039855),(1527,136905574064281),(1528,10133700622),(1539,7785340978),(1547,13724936103170975105074),(1565,3154427918),(1566,20605468086292753856943703840346406946),(1569,4026990639),(1573,139104932905141),(1574,936862535235256395),(1576,12282282007),(1579,66527366348848),(1581,824185123242246158),(1587,936862535503691847),(1589,136354475212833),(1594,8389320733),(1597,1135043459364593742),(1606,463901001410535438),(1607,56630687948817),(1608,56630687948822),(1609,3948067150369521066031),(1610,53332220174368),(1612,100615112966278),(1616,824185123242172430),(1617,481917599077490714),(1623,43433863626774),(1626,53331481591834),(1629,53331481722912),(1630,43985767284783),(1636,6678442016945168629896),(1640,66524144853024),(1641,8264983604474263158880),(1651,1117005969499996217),(1662,481942341645951023),(1663,58830784946218),(1664,9298212968724331462710),(1679,1135035762783133774),(1680,9298212968718291025980),(1697,74961887246201611354824751),(1699,68722631114781),(1705,1892398),(1716,1135044010731610279),(1719,118210050842771),(1721,1117021358502240355),(1725,3154460710),(1726,932356183070220359),(1729,1925166),(1731,1121515068901195977),(1736,113260167282721),(1740,6752269527285920596103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2499736 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17c6478a2b0e15 0x25c31580491b06 0x7cc02680230106 0x82a02fc01f00fa) (w 0x17c3da883f010e 0x134011807d03e6 0xd82011c01f0092 0xa2c0eb405f8092)) (q (w 0x1f6011805f0092 0x53449b88c7177d 0x17c026807d04aa 0x8e011801f0092) (w 0x2efc426824b03b1 0x354c011407d84aa 0x1f40d787108107 0x82413b8ab304aa))) (q (q (w 0x213c14580490912 0xcf41148315187a 0x1dc061833b067e 0x17c0978bbf13f6) (w 0x162c026801b0516 0x20c00f862b0046 0x178c38b87988047 0xbcc5d0859f01ce)) (q (w 0x15c40ef859105f2 0xe546c189df1606 0x12411b803d139e 0x6c01180e3003e) (w 0x38c35a81fe809b 0xf402489cf0036 0x3324023405f846e 0x624084803911ae)))) (q (q (q (w 0x227201cc01b01c6 0x17c5d081050422 0x38c5a78a510072 0xe602680230036) (w 0x2fbc1e1849700d1 0x11e22b89ef09fa 0x8c00f81890072 0xf3c486805c8073)) (q (w 0x18741e384fd1616 0x624024885b1286 0xe2024c023003e 0xe2026c0491aa6) (w 0x328a02ec0490bca 0x73c150806b09c6 0x2c541798ba101be 0x8a46bd81df155a))) (q (q (w 0x6245ef805d13be 0x24c52880490072 0x13400d80e3169e 0x62402480470046) (w 0x1ca200dc023003e 0x2c0a00fc71f1922 0x8e4068811167e 0x14c201cc3130035)) (q (w 0x11e22f8421027a 0x12640588d31025 0x20445a588c3148d 0x11a026c7a3101e) (w 0x25542bf87a70eee 0x1c844698b6f0b86 0x1f5a023c1630ae2 0x11e023880d09aa))))) (q (q (q (q (w 0x1763f88b7f0e41 0x17e4b6818f0f4d 0x6a02ec05d0fe5 0xae400d4069856a) (w 0x20e1aa801a80fb 0x6a043c3530035 0x8fc00d40938472 0x2d60f2801a812f)) (q (w 0x6a061c32b0035 0x54400d40cd864e 0x37e0a7801a81b3 0x6a074c32f0035) (w 0xcd400d40eb8666 0x406198801a81f3 0x6a082c35b0035 0xe41194109866e))) (q (q (w 0x33e067801a8217 0x6a087c1ed0035 0xc9400d411f8576 0x48e1ac801a8243) (w 0x6a095c3570035 0xe443941318652 0x4de457801a8267 0x6a09eca270035)) (q (w 0x252c00d413f9476 0x526533801a828b 0x6a0a6c0390c61 0xe450b414f9586) (w 0x57e579801a82a3 0x6a0b5c3830035 0x2d7c00d4191870e 0x67e01c8a42833b)))) (q (q (q (w 0x6a0d0c0390a65 0x80c00d41a3972a 0x6de01c83508353 0x6a0deccd30035) (w 0xfcc00d41c19ade 0x75e5de801a839f 0x6a0ecc2150035 0x58400d41a5834a)) (q (w 0x79610b801a82c3 0x6a016c02d0035 0x288c00d4025804a 0x2a6054801a83cf) (w 0x6a094c1290035 0x25ac00d405780ae 0x9e013801a83db 0x6a0f9c21b0035))) (q (q (w 0x282c00d41ff844e 0x80e11a801a8403 0x6a104c4b10035 0xc00d41c38386) (w 0x16002801a8007 0x6a105c3890035 0xe412441038206 0x6e437801a8427)) (q (w 0x732027c039009d 0xe407941cd8072 0x91412383708073 0x2f4155860e81e7) (w 0x53210ac0f50176 0x1e40f140f381e6 0x53607f85a905da 0xb20f1c1f50059)))))) (q (q (q (q (q (w 0x222c1b7421795d6 0x202c2bb87da8437 0xc448d88870992 0x87e6b9880a843b) (w 0x48403ec07d1065 0x33c03e82028447 0x2f644988ce680fb 0xce4082821b06de)) (q (w 0x402112c64b040e 0x13146c1822500fa 0x89e5388ae480fb 0x404067807d0016) (w 0x1f62628d83044a 0x277c4e78cff0079 0x13146c1822100fa 0x414528822480fb))) (q (q (w 0x13146c1807d01d6 0x1e8446987a680fb 0x172c67f880c844b 0x6ae1e581aa8453) (w 0x6da10ec46b0439 0x172c2e787a700ea 0x17c0d582c50376 0x26c2bf8049008e)) (q (w 0x13140cd8047809a 0x1f46c1822100ba 0x6ae19c80ea80bb 0x1340ff805f80be) (w 0x13424d819b1b06 0x1f46c1805d098a 0x1cdc0a2815c80bb 0x4140c787530f3a)))) (q (q (q (w 0xb3c54b407d8672 0x564050849100ea 0x1fc43fa879b0436 0x57617287d2828b) (w 0x1e5a0d9cb270365 0x19aa0ddc7a119fe 0x18dc2af86110a3a 0xc0c2e485f50bee)) (q (w 0x33fc3ed421b91a2 0x26c0dd821b1016 0x4c4023864b040e 0x131402e8221016a) (w 0x52411380e88437 0x1f6094807d045f 0x3ec02882150425 0x1e943ed821f0302))) (q (q (w 0x4e4325820700fa 0x1742628d830436 0x12c10a80f280fb 0x11c0c0818301f6) (w 0x4e46c1807d0366 0x8da023c4c500ba 0x13140238007043a 0xa3c0a28212808f)) (q (w 0x12441b980a10f0e 0x1fcc5d181591116 0x1f443f887f50f36 0x44c3f8404b9b06) (w 0x8dc3e887630fda 0x11c3fa84c50096 0x6c28985c2808f 0x12e3ec873d0ae2))))) (q (q (q (q (w 0x325422f83d30df5 0x884025405d8872 0x1cf408280eb0fae 0x1760ae805c8097) (w 0x1f66c181410096 0x149415e801b0e79 0x13c42078065096e 0x1960c080e70e3e)) (q (w 0x325428f84bf01b9 0x1274315806503aa 0x32d40c080e70306 0x46c3cb406582ba) (w 0x60403280dd81de 0xac025406580fa 0xd2c2358141036a 0x194018866301ca))) (q (q (w 0xae02384c51b06 0x12e25b898b1205 0x12c25f84f10081 0xd2c073803101ba) (w 0x13146c181390302 0x84a015c0470056 0x14404580418922 0x20443ee8b090ae2)) (q (w 0x1cd2023cd83101a 0x19621c804b9a3e 0x18640cf85a50285 0x19542b88247059e) (w 0x1f5c68f87d91a42 0x360c0ae805d087e 0x1f60a58523132e 0x41a06ec49d01ae)))) (q (q (q (w 0x52c28a84ab083a 0x11ac07f85a9028e 0x6e406e80310696 0x148c22383bf00ca) (w 0x6cc0238951132e 0x66c01584c51b06 0x124445082128057 0x1f445d180a10116)) (q (w 0x1e6c6c187f3098a 0x10cc53b40478056 0x1e6435b86e5077e 0x1f445d183950dda) (w 0x3fc6c187f3098a 0x1fb43b18047046e 0xae015879b0fe2 0x204458485710081))) (q (q (w 0x2422023c0a1101a 0x31c000406580f6 0x124407940018f9e 0x41ef8cff00a2) (w 0x1cc4aa838d00ca 0x5c005815d0ae2 0x13240d84001811e 0x5bc1ef845f0872)) (q (w 0x5740b180010fae 0xf7c02880408003 0x5c00087db043e 0x192c1038001811e) (w 0x1f64399845e8083 0x6020800100a3 0xf44e7853f18d5 0xac000823713be))))))) (q (q (q (q (q (q (w 0x84a000c4c51b06 0x124405080418dba 0x2e8c3e88113046e 0x1d8c3f987f51142) (w 0x131400087f10fda 0x4e407c40019b06 0x80a039c2210672 0x422001c0cf0006)) (q (w 0x39c01281810272 0x941cf8564804b 0x48c0d4407b8006 0x312c03d80138026) (w 0x11b4301407b83c6 0x10c41ca8c9100b2 0x20243ec87e70872 0x2caa02cc15d0ede))) (q (q (w 0x48c07482a1039a 0x5740ec85710022 0x78c0098003004a 0xd1a008cd8300b2) (w 0x443eb87e500ba 0x360c03d8c4b00b2 0x35c49e807c8023 0x12743ee8d1f0096)) (q (w 0x2b5c1cc80468027 0x15c4009843913ea 0x1740a9401380a2 0x2252009c0130fae) (w 0x12c1508d2100e6 0x1463e78b2b1082 0x12441e9801d0b8d 0x28422f8ad90a1e)))) (q (q (q (w 0x10e464a83df15ae 0x4c02c815d00a2 0x46c184c50022 0x15c402040018056) (w 0xf7c372401187be 0xf44e7839508d6 0x42009c23713be 0x1f44248801d8142)) (q (w 0x43f887f31746 0x66c184c50026 0xdba009c1211065 0xae19c868f018a) (w 0x80c11180418202 0x14606780011b06 0x2c0208a21044d 0x33c0008d8300a2))) (q (q (w 0x134114809a8017 0x13146c182210096 0xac075400b8016 0x132020c0010016) (w 0x7fc6c1804100be 0x5040bb400b8016 0x10601881830b52 0x1e8a010c0211a01)) (q (w 0x234c3844051844a 0x2c4a02cc97b0e16 0x6ec3d1405d81a2 0x1740e9802880bf) (w 0x2b9441980b905b6 0x2d5c017402989d6 0x13ac02a83c30c36 0x12c4d18059005f))))) (q (q (q (q (w 0xd2c01881830052 0x60402f804301ce 0x33c09884c50272 0x2c0008221016a) (w 0xce40c783c88053 0x8bc015800080ab 0x360c014800103e6 0x5244fc84b68057)) (q (w 0x10c275802f00aa 0x6040c1803101ce 0x4e4000834b0042 0x13146c180290016) (w 0x2e4010400b8056 0x28940c089691762 0x2cc30e40298062 0x12c67f85288057))) (q (q (w 0x253425f823b009a 0x38c11b800101fe 0xbe6c184c50016 0x41401fc03f03d9) (w 0x2c00081f3045e 0x10e01782211b06 0x13403685290fad 0x360c0218055846e)) (q (w 0xbc11081ff098a 0x8ec02a402f8016 0x11ac0ba891b097e 0x8dc000802f0272) (w 0x2e6c184c50016 0x1408281db0c39 0x2bdc1d5402f8312 0x2c7c4104043936e)))) (q (q (q (w 0x13a44c58a0d0086 0x4040b98ae480ab 0x7c4cc819480b3 0xce408286ef06e2) (w 0x15401880ff00b2 0x360c005822100be 0x7e00081f3098a 0xa040bf814d01c1)) (q (w 0xc41b880290082 0x32c0698339124a 0x79c08480eb0542 0x360c000800b003e) (w 0x12344b0401f898a 0x10627483ab0086 0x10441083811b0d 0x14a4404404189d2))) (q (q (w 0x532021c04b1922 0x3ac15083391386 0x3fc02182210212 0x7c02080310042) (w 0x360c000800b098a 0x13140208028803f 0x46c1801f0272 0xda4473401f8016)) (q (w 0x4640b380a711da 0x15a428e856d085e 0x7c6c180218312 0xdfa014c0010016) (w 0x2c01484bf09fa 0x7c00382370002 0x2e742d687788017 0x232200fcbb3172e)))))) (q (q (q (q (q (w 0xa644a8b0d07be 0x1d5202ac1c10405 0xce41b7830f16c2 0x1a4009405981f2) (w 0x68c54583ee8027 0x33c6c1800b0026 0x2c08881d88027 0x156005810f00aa)) (q (w 0x10dc58481130759 0x3f45e4851b02ea 0x10c235817d02f2 0x198c02583d3046e) (w 0x17e39f870280bb 0x1ce040843d1791 0x1c43f3896d0fd1 0x1ee00581d901ce))) (q (q (w 0x72430386b3095d 0x11c03d8349069a 0x1ee6c1866307a6 0x12c11b846d00b9) (w 0x1f9c00887e480bb 0x247c0ec80e700e2 0x360c00580a1016e 0x440f581be8023)) (q (w 0x33c17981f5003e 0x15402e804b021e 0x2c26282210026 0x1ea008c0011b06) (w 0x70c102801711ae 0x12c02e801102d6 0x33c087801300aa 0x360c26280010442)))) (q (q (q (w 0x270c09340118016 0x39c19c818500f2 0xfc000401385f2 0x5ac0fa8013020a) (w 0x402b80eb0212 0x1592009c00b0022 0xc3c3aa8219021a 0x5c0d5836e802f)) (q (w 0x7fc0038059023e 0x14b401187ea802f 0xce40ef81f50322 0x1bc0b5402381d6) (w 0x16dc0e1403f83de 0xfc0118127012a 0xa84595807300be 0x7fc00980170212))) (q (q (w 0x131400085510022 0x1f92008c00b1b06 0x10c11b87e7003a 0xadc17a804b01ce) (w 0xfbc0b580b71896 0x360c11080cf0006 0x422001c00b03c6 0xbca009c05702d6)) (q (w 0xdc01040179ad2 0x3e200ecd830002 0xc0098217002e 0x2c000801103c6) (w 0xbc0c04003898a 0x4609c80e716b2 0x4e0c180190301 0x43c00881f905e1))))) (q (q (q (q (w 0xc6c1800b0186 0x12440740118002 0x94c1a7852c802f 0x80c0f582fa8033) (w 0x39c023801901be 0x12c02e81810026 0x400b8055098a 0xc06182210272)) (q (w 0x460088d830016 0x5e03480cd1065 0x20c0828a8b07d5 0x44001801701d2) (w 0x400580571b06 0x4e44288180802f 0x187200cc00b0006 0x7c0e581f71b32))) (q (q (w 0x2c0b280870256 0x36406f81891b06 0x63412980e90006 0x5c00884c50032) (w 0x7ac62881808023 0xa436f87e6803f 0x94c2b289ff008e 0x39c00f81c301b2)) (q (w 0x47c09c81810026 0x5c00884c50006 0x2c2200fc00b1b06 0x11ac58681750ce2) (w 0x7c00382371656 0x400882a1098a 0x5c6c180030272 0xc00e80188007)))) (q (q (q (w 0x5ac02b82168023 0xc0f180010022 0x11ac28640018016 0xe0188785110e) (w 0x2005c38f0e15 0xf0c4a140019aa6 0x4600d849513de 0x1c3200bc4ad0f35)) (q (w 0x33f200cc80b0066 0x1e9c40688111682 0x2efc0088a508037 0x419c8121020a) (w 0x762e28ac68023 0x2ed4181809d0f41 0x35ec097884f00ee 0x4400e401f8516))) (q (q (w 0x2b1c12c8832803b 0x9d2008c01d0022 0x761458d7b0566 0xd12010c0ab152d) (w 0x184c36186530c9a 0x2ed433e81c9010a 0xd341a4807704ea 0x4bc00f828b1af6)) (q (w 0x7e1bd841b177e 0x2ed4482817b0121 0xa2c6bd8275108a 0x1c33180e3046e) (w 0x81400f80238002 0x42dc809307de 0x3344028401f8442 0x7c011804d0092)))))))) (q (q (q (q (q (q (q (w 0x4600882210002 0xdea00fc04f0305 0x7c0c240298bce 0xa60148000803f) (w 0x4400081ab177d 0x5405c888a8067 0x64c05181dd0596 0x38c00081970336)) (q (w 0x33f411d8828802b 0x64c4a680a3097e 0x407f81970336 0xcc0718015046e) (w 0x7740468ce6802b 0x3e201bc28b191a 0xba419c803f8542 0xdc405830306da))) (q (q (w 0x38c11b80ff0bce 0x6201bc5b90516 0x2bb403c87e1014a 0x660c48001191a) (w 0x2874143852b02a9 0x1dc00c880b0606 0x172c55e88290516 0x1f6a00cc19b0002)) (q (w 0xdaa021cc9300da 0x10c40587d70606 0x6c2e58be30032 0x63401b8253009a) (w 0x38c145812f00ee 0x4400a8033046e 0x179c00e40118002 0x2dc32840158002)))) (q (q (q (w 0x661108271029e 0xb2419c8075002a 0x19d40448bbf109e 0x41458077025e) (w 0x6e2f38796802b 0x4145838b002a 0x91c54881a0802b 0x182c2e78020803b)) (q (w 0x22242cf8611157a 0x2efc42782c910d6 0x4bc33a80850112 0x86000828b00ee) (w 0x154401081690061 0x1ca405184cb05be 0x8844228d7b1012 0x4bc1fc838b109e))) (q (q (w 0x1d454a828b00ee 0x7a40e340218002 0x15e432886db0392 0x1d4010814f016e) (w 0xb2419c80110c56 0x22400a8bbf109e 0x1dc0978675010a 0x2aa010c0010516)) (q (w 0x841558039042a 0x192c008862b0cea 0x2efc42782c9025e 0x54000828b00ee) (w 0x20343558180802b 0x2efc13988450996 0x22442782fd00ea 0x4bc145807700c2))))) (q (q (q (q (w 0x18404480190043 0x1d403b833905fa 0xa2c5df884f025e 0x1842f38b2c8033) (w 0x64019c7530f3a 0xde34e810a8033 0xe640480531019 0x194411080b7029d)) (q (w 0x22401c81e9108a 0x1dc33a833905fa 0x2efc427812f00ea 0x2c459640438516) (w 0x24ac1388b0300f2 0x1443d1806117c6 0x1e743d087a70556 0x18ac00c80430ea6))) (q (q (w 0xa9417e82e68033 0x400a80188087 0x88408440158022 0x2a8412a87468033) (w 0x11e00081e9166a 0xbb46bd82a10031 0x66c0c68197008e 0x4071823701fe)) (q (w 0x1260b389de8033 0xbfc15780890a8e 0x10c6bd82ed04ee 0x65c03b80471772) (w 0x3fc145819b031a 0x11e07182370002 0x4600880190029 0xa1459b857d0a8d)))) (q (q (q (w 0x323400f821501f6 0x560dc8043030a 0x7e138826b02e1 0x55a01fc221007d) (w 0xbb407f8031013e 0x68a018c00103d2 0x2a2018c0310542 0x2a5455e87290b3e)) (q (w 0x57c2e485db0062 0xa600080110052 0xa410082210041 0x19da010c0010022) (w 0x746bd4029806e 0xa2c5df884f05fe 0x40108032803b 0xd740b6818a8043))) (q (q (w 0x15f411581b90b4a 0x7a45818cfd077a 0xc404280288063 0x35ec00a8077048e) (w 0x2efc427812f05fe 0x5616081e90516 0xce401c89271015 0xa2c5df884f0606)) (q (w 0x170a00ac0150ed6 0x9c41c6842f189a 0x1e43af895518ae 0xf646338b028053) (w 0x2f8c495801f085e 0x1e9449387a700a2 0xce403c8b2d0052 0x1e8c5df80610516)))))) (q (q (q (q (q (w 0x1d4c3ce87a10556 0x440008021002a 0x88400c8022802b 0x4600a80110402) (w 0xf42e080b9179d 0x1c1c076870c802b 0x194200cc07f0dee 0xa2c03a82fd05c6)) (q (w 0x1fe400fc84f177e 0x91c08540218ed6 0x194c3508d7b177e 0x2142f38b9f0eb6) (w 0x24dc0c080f50306 0x16e400881390002 0x4e449b801a8047 0x6e01180110002))) (q (q (w 0x33f458185a302d9 0x8601080008047 0x72011c1e90045 0x4bc01187fd0086) (w 0x854042802103d2 0x60449b80130306 0x6c00880010272 0xb240148c168027)) (q (w 0x213c5df828b02a2 0x1e5c3d187a10556 0x194c37486a7126e 0x4e40c18181042a) (w 0x1d4c00d80010022 0x165a00ec64b0026 0x9b42ff83d91afa 0x1442e5892b04e2)))) (q (q (q (w 0x1e43d187a10556 0x60c3cb801d0f4e 0x6c09c8013126e 0x7a009c0010022) (w 0x60407a85eb0fa6 0x6e097808d0112 0x72200ec5eb0025 0xbf41d486db038e)) (q (w 0x213c6688bbf00ea 0x5fc097808d0fa6 0x4c2c5801b003a 0x30ec000401b8002) (w 0x74171884e803b 0x6e00d8001030a 0x43ce875300c1 0x17ac596401d8036))) (q (q (w 0x4c000801b003a 0x32f407380ac8027 0x6e21c8ab7192a 0x7619c813d15b5) (w 0x7e0468ca1156d 0x6c3ae40218516 0xfc447f401b8eca 0x82c049813f0bba)) (q (w 0x1592011c1c10036 0x8c0048097004a 0x4c2f280010382 0x2e4c54c86408013) (w 0x8e0f282090222 0x159400d80970049 0x179400481c10046 0x1f6a004c0010026))))) (q (q (q (q (w 0x1dc00dc7d701aa 0x2efc145801f025e 0x1943ed4023909e 0xb6400f808f006a) (w 0x2400081c10516 0x8a004c0130bca 0x1042dc80010c96 0x8e2f280130012)) (q (w 0x44401a824d0e3d 0x1f6c00e875d061e 0x2efc427828b003e 0x70400480410046) (w 0x262f280010026 0x4e42ad80f70301 0x91c08580eb0d3e 0x21404482730442))) (q (q (w 0xb43e7806103be 0xa2c19c801f00ee 0x409785b9177e 0x6a00ec0090026) (w 0x2efc145807706ba 0x4325812f109e 0x6e00e85e50b72 0x7e145807706b9)) (q (w 0x175c186854d0391 0x26441b9883d0baa 0x1f6c3e78c7b15de 0x1f5c3e987dd0516) (w 0x7400d812f003e 0x262f280010012 0x9540ef8ab30459 0x32200dc001005a)))) (q (q (q (w 0x12fc121855d15f2 0xb449385990882 0x213c5df83390592 0x162c010875b0fa2) (w 0x71431581f102c2 0x400980090516 0x90c33981b6803b 0x7e3ad87d30c96)) (q (w 0x8e0d280691065 0xc341848339003e 0x1f443ed884f177e 0x4009801d0042) (w 0x14c5df401d8012 0x1f7414587d9109e 0x162c010801f8eb6 0x7400480010026))) (q (q (w 0x18642ce40258c56 0x99c34189b513b6 0x23b42b88cbb0886 0x1f443ec884f177e) (w 0x1f5c3e9875b0fba 0x4c012828b0042 0x9600e80090002 0x58c4ed830d0d05)) (q (w 0x31ec3ec884f177e 0x1d6c3ee87d10fb6 0x4c01280210fa6 0x7600e80090002) (w 0x11040468bf105f5 0x5ac0d28083173a 0x84009402580ae 0x7ec012801f0002))))))) (q (q (q (q (q (q (w 0x7400480010b16 0x40f880130c56 0x75c5e8401f8012 0x1f7456d875d13b6) (w 0x4dc0d78bdf11ca 0xc3c19c871f0172 0xfe44278bbf0e02 0x1f4c3ad87db0fb2)) (q (w 0x2400080130042 0x40f8801f003a 0x2fc33840098012 0x61404480ed0182) (w 0x2f4306401d8302 0xa2c62d401f8176 0x4ec00f81808043 0x8141238651036e))) (q (q (w 0x2ba40fe8d7b0c22 0xa2c164802d03be 0x96097884f177e 0xc62be857f1579) (w 0x17ac0108089004a 0x2403180010c96 0x3dc05540218026 0xce2f58008804b)) (q (w 0x401685af03f9 0x24010803300c6 0x7c07640218026 0x1fa43f58b51003a) (w 0x494013401d8112 0x1841458028804f 0x1fc43f987f51142 0x15c01140358062)))) (q (q (q (w 0x6b405287288047 0x202c3848627061e 0x20442b88028806f 0x29402240299026) (w 0xe622981ad00d6 0x1c3456f801f0155 0x351c12980390032 0x326401180370052)) (q (w 0xa2c03c80890672 0x704030884f177e 0xd43c4803107f2 0x179c000812f011e) (w 0x8e54e8022803f 0x70c64c819d05e9 0x29401d84988073 0x3c00081ad00d6))) (q (q (w 0x9400c400f81b2 0x3c01c40198112 0xa46a382530032 0x1e400e8339006e) (w 0x1844278bbf0516 0x23c01a802307f2 0x179c00f8663025e 0x2401080330002)) (q (w 0x4c00480270026 0x3e05387f68013 0x47413a8139007d 0x273c0998bc1195e) (w 0x3fc325811914a2 0x193429d4013846e 0x14ec21984268033 0x23425583e10986))))) (q (q (q (q (w 0x1ddc235894d08da 0x6da00ec8130fba 0xa940f08275048e 0x5c5dc828b1886) (w 0x192c11d888b1782 0x4bc0c6819b01c6 0x6200bc2370062 0x130c657846d0296)) (q (w 0x31ac00189cf0c26 0x5c00e812f000e 0x3fc018894d097e 0x28ba001c23701c6) (w 0xeb428a84250a3a 0x11b425583bb072e 0x4bc0c4808d08d6 0x253425f80010062))) (q (q (w 0x1d3200bc23701fe 0xe3c3a440198282 0x27fc65780190282 0x273a00cc237000e) (w 0x2f8c21783c7071e 0xa2c0098019001e 0x8dc07f81890092 0x4e004819b0002)) (q (w 0xa2c68f864d02a9 0x184c5dc81e1002e 0x8ec06d801d0606 0x4c4a68003097e) (w 0x42f2812f0062 0x2411b80e301fe 0x95467340038b16 0x2f045cf8d911772)))) (q (q (q (w 0x66c0c38ab3011a 0x2411b80e301fe 0xc00881390002 0xf6c24380988007) (w 0xa8428d8517180e 0x41407580e90272 0xeba009c46b0c96 0x4540098699071e)) (q (w 0x8840ef802d18d6 0x2f04145827504ee 0x8dc3318a51139e 0x4e0c6819b000e) (w 0xe3c21783c71b21 0x1794007804917c6 0x66c11b81890232 0x400480030026))) (q (q (w 0x27bc05c8252801f 0x5e004818d1286 0x1caa00cc5e5005d 0x2a00ec237071e) (w 0x2e11b801d07d2 0x2c35283e90e1d 0x64c0cb82370bca 0x4c00780170032)) (q (w 0x2e00480030002 0x2c52683e90d01 0x4009800f002e 0x4d2005c0090006) (w 0x39c25f802d0422 0x44c64886f918d6 0x62401e89cf169e 0x3e00382370cc6)))))) (q (q (q (q (w 0x5411d84bf0df1 0x153a009c009046e 0x2fbc27e8569092e 0x240c489ef002e) (w 0x3f41af8728802b 0x198c3f0807101e2 0x350a00bc007046e 0x198c1f485c10226)) (q (w 0x5400d8017000e 0x8dc097800f0026 0x24001800b0002 0x1f6c0d387dc8027) (w 0x1f5c12a800518f6 0x4c5268d910d02 0x6240978663001e 0xc0048237000e))) (q (q (w 0x17ac001c0010016 0x27bc4c18942800b 0x94a005c18904be 0x19c11b8b2f18ea) (w 0x2e00480030016 0x155424083fb0131 0x12ac44a8b0d0776 0x4407f8ab90272)) (q (w 0x1c002866301c6 0x3e004823708d6 0x83c096806b09e5 0x179c02340118422) (w 0x4e00480050006 0xb409b80111931 0xc0008013001a 0x2d3c528885b000a)))) (q (q (q (w 0x74410640118012 0x6f4217806b039e 0x11640578117025a 0x192c007800d0206) (w 0x1400181890002 0x31ac528815b10b6 0x20f2006c0090022 0x1a6402d86130332)) (q (w 0x4463585a1001a 0x4bc0038663007a 0x40048237000a 0x274c28e8a488003) (w 0x8dc0c48363097e 0xc000800b0056 0x12 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h56 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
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
  have good : Claims4 f s2499736 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4149,(R u1 Z11 1),(R u1 Z11 1)⟩,Z963,(R u34 Z1918 34),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184)⟩,⟨(R u15 Z309 15),Z1182,(R u34 Z2128 34),Z3385⟩,⟨Z532,(R u32 Z1400 32),Z2270,Z3906⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z4022⟩⟩,⟨⟨(R u1 Z103 1),Z1023,Z1971,Z2991⟩,⟨Z363,Z1235,Z2179,Z3524⟩,⟨Z593,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u45 Z2331 45),Z3929⟩,⟨(R u32 Z791 32),Z1770,(R u56 Z2652 56),Z4044⟩⟩,⟨⟨Z185,Z1072,Z2026,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z424 1),Z1288,Z2224,Z3661⟩,⟨(R u45 (R u15 Z622 15) 45),(R u32 Z1504 32),Z2370,Z3952⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4085⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1119 82),(R Z2063 u120 120),Z3222⟩,⟨Z498,Z1344,Z2250,Z3813⟩,⟨Z701,(R Z1547 u96 96),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3996⟩,⟨Z922,(R u45 Z1867 45),(R Z2802 u120 120),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4153,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u98 Z1937 98),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185)⟩,⟨(R u15 Z317 15),(R u32 Z1190 32),(R u98 Z2145 98),Z3488⟩,⟨Z546,(R u32 Z1407 32),Z2274,Z3912⟩,⟨Z777,(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z4027⟩⟩,⟨⟨(R u65 Z118 65),Z1038,(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3016 u121 121)⟩,⟨Z399,(R u57 Z1242 57),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3582⟩,⟨Z604,Z1481,(R u45 Z2336 45),Z3934⟩,⟨Z814,Z1789,Z2656,Z4051⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1083 18),Z2033,(R (R Z3123 u92 92) u128 128)⟩,⟨(R u65 Z443 65),(R u18 Z1299 18),Z2229,Z3726⟩,⟨(R u15 Z632 15),(R u32 Z1513 32),(R Z2377 u109 109),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2753,Z4093⟩⟩,⟨⟨Z244,Z1129,(R u57 (R u45 Z2070 45) 57),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z513 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2255,Z3848⟩,⟨Z707,(R u32 Z1620 32),(R (R Z2484 u111 111) u128 128),Z4004⟩,⟨Z935,Z1881,(R u127 (R u119 Z2847 119) 127),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4161,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z2965⟩,⟨Z329,(R u32 Z1199 32),(R u98 Z2154 98),Z3495⟩,⟨Z558,Z1418,(R u45 Z2285 45),Z3918⟩,⟨(R u15 Z782 15),Z1752,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4033⟩⟩,⟨⟨(R u65 Z128 65),Z1046,Z2013,Z3087⟩,⟨Z403,(R u57 Z1254 57),Z2211,Z3633⟩,⟨(R Z614 u92 92),(R (R Z1496 u95 95) u125 125),Z2342,Z3941⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1794 u97 97),Z2681,Z4057⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1094 18),Z2044,Z3196⟩,⟨(R u65 Z450 65),(R Z1311 u154 154),Z2235,Z3756⟩,⟨Z652,Z1525,Z2435,Z3982⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2761,Z4105⟩⟩,⟨⟨Z287,Z1141,Z2094,Z3318⟩,⟨(R u15 Z519 15),(R (R Z1388 u92 92) u95 95),Z2259,Z3868⟩,⟨Z720,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R u57 Z2499 57),Z4008⟩,⟨Z940,(R (R Z1900 u97 97) u109 109),(R (R u119 Z2855 119) u120 120),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1008 82),Z1955,(R u57 Z2971 57)⟩,⟨Z336,Z1214,(R u98 Z2161 98),Z3503⟩,⟨Z565,Z1455,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3923⟩,⟨(R u15 Z786 15),Z1765,(R u119 Z2627 119),Z4039⟩⟩,⟨⟨Z172,Z1058,(R u56 Z2019 56),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z417 1),Z1267,(R Z2220 u123 123),Z3641⟩,⟨Z618,Z1500,Z2355,Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2700,Z4063⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1109 82),(R Z2058 u120 120),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z486,(R u82 Z1332 82),Z2241,Z3774⟩,⟨(R (R Z670 u79 79) u109 109),Z1535,Z2453,Z3986⟩,⟨(R u82 Z912 82),Z1852,Z2778,Z4109⟩⟩,⟨⟨Z300,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2117,Z3325⟩,⟨Z528,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2266,Z3900⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1668 1) 34),Z2541,Z4016⟩,⟨Z951,(R u34 Z1906 34),(R u56 Z2878 56),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4150,(R u1 Z14 1),(R u1 Z14 1)⟩,Z966,(R u34 Z1922 34),(R u57 Z2920 57)⟩,⟨Z310,(R u32 Z1184 32),(R u34 Z2131 34),Z3422⟩,⟨Z536,(R u32 Z1401 32),Z2271,Z3907⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z4023⟩⟩,⟨⟨(R u1 Z104 1),Z1025,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3003⟩,⟨Z380,Z1236,Z2185,Z3525⟩,⟨Z595,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u45 Z2332 45),Z3931⟩,⟨(R u32 Z793 32),Z1777,(R u56 Z2653 56),Z4045⟩⟩,⟨⟨(R Z190 u66 66),Z1076,(R u56 Z2028 56),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z434 65),(R u18 Z1290 18),Z2226,Z3670⟩,⟨(R u45 Z628 45),Z1509,Z2371,Z3953⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4087⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1120 82),Z2064,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1349,Z2252,Z3816⟩,⟨Z702,(R Z1548 u96 96),Z2472,Z3999⟩,⟨Z924,Z1868,(R Z2805 u120 120),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u98 Z1938 98),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185)⟩,⟨(R u15 Z318 15),(R u56 (R u32 Z1191 32) 56),(R u98 Z2148 98),Z3489⟩,⟨Z547,(R u32 Z1411 32),Z2275,Z3913⟩,⟨(R u15 Z778 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2594,Z4028⟩⟩,⟨⟨(R u65 Z125 65),Z1039,(R u119 Z1987 119),Z3071⟩,⟨Z400,Z1247,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3602⟩,⟨Z606,Z1490,(R u45 Z2337 45),Z3935⟩,⟨Z816,Z1790,(R u56 Z2664 56),Z4053⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1087 18),Z2039,Z3177⟩,⟨(R u65 Z446 65),(R u18 Z1302 18),Z2230,Z3732⟩,⟨(R u45 (R u15 Z633 15) 45),(R u32 Z1514 32),(R Z2378 u109 109),Z3959⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),(R u56 Z2755 56),Z4099⟩⟩,⟨⟨Z275,Z1130,(R u57 (R u45 Z2076 45) 57),(R Z3228 u125 125)⟩,⟨Z516,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2256,Z3849⟩,⟨Z715,(R u32 Z1623 32),(R (R Z2485 u111 111) u128 128),Z4005⟩,⟨Z936,Z1882,(R u127 (R u119 Z2849 119) 127),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u98 Z1948 98),(R u57 Z2966 57)⟩,⟨Z330,(R u56 (R u32 Z1200 32) 56),(R u98 Z2157 98),Z3496⟩,⟨(R Z559 u79 79),Z1447,(R u45 Z2294 45),Z3920⟩,⟨(R u32 (R u15 Z783 15) 32),Z1754,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4034⟩⟩,⟨⟨(R u65 Z129 65),Z1048,(R u56 Z2014 56),Z3091⟩,⟨Z404,Z1256,(R (R Z2217 u111 111) u123 123),Z3635⟩,⟨(R Z615 u92 92),(R (R Z1497 u95 95) u125 125),Z2343,Z3942⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1795 u97 97),Z2682,Z4058⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1103 82),Z2046,Z3197⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),Z2236,Z3765⟩,⟨(R (R Z666 u79 79) u109 109),Z1532,Z2446,Z3983⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2762,Z4106⟩⟩,⟨⟨Z288,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3319⟩,⟨Z522,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2261,Z3895⟩,⟨Z721,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2511,Z4013⟩,⟨Z941,(R (R Z1903 u97 97) u109 109),(R u56 Z2871 56),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1009 82),Z1958,(R u57 Z2972 57)⟩,⟨Z342,(R (R Z1230 u96 96) u120 120),(R u98 Z2163 98),Z3505⟩,⟨Z572,Z1464,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3924⟩,⟨(R u32 (R u15 Z787 15) 32),Z1766,Z2630,Z4041⟩⟩,⟨⟨Z175,Z1063,Z2020,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z420 1),Z1273,(R (R Z2221 u111 111) u123 123),Z3642⟩,⟨(R u15 Z619 15),(R u32 Z1501 32),Z2367,Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2706,Z4064⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1113 82),(R Z2060 u120 120),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z489,(R u82 Z1334 82),Z2242,Z3799⟩,⟨Z671,Z1536,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3993⟩,⟨(R u82 Z914 82),(R u45 Z1854 45),Z2787,Z4112⟩⟩,⟨⟨(R u15 Z302 15),(R u119 Z1159 119),(R u34 Z2119 34),Z3327⟩,⟨(R u15 Z529 15),(R (R Z1393 u95 95) u123 123),Z2267,Z3901⟩,⟨(R u15 Z726 15),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z4017⟩,⟨Z952,(R u34 Z1910 34),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4151,(R u1 Z16 1),(R u1 Z16 1)⟩,Z970,(R u98 Z1932 98),(R u57 Z2922 57)⟩,⟨(R u15 Z314 15),(R u32 Z1187 32),(R u34 Z2132 34),Z3424⟩,⟨Z541,Z1404,Z2272,Z3909⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z4025⟩⟩,⟨⟨(R u65 Z116 65),Z1027,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3004⟩,⟨Z392,(R u57 Z1239 57),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3559⟩,⟨Z598,Z1478,(R u45 Z2333 45),Z3932⟩,⟨(R u32 Z796 32),Z1779,(R u56 Z2654 56),Z4048⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1077 18),Z2029,(R (R Z3121 u92 92) u123 123)⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),Z2227,Z3691⟩,⟨(R u15 Z630 15),Z1510,Z2374,Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),(R u119 Z2730 119),Z4088⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1121 82),(R u45 Z2065 45),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1355,Z2253,Z3823⟩,⟨Z703,(R u32 Z1617 32),Z2474,Z4000⟩,⟨Z926,(R u45 Z1872 45),(R u127 (R u119 Z2843 119) 127),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R u98 Z1942 98),(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185)⟩,⟨(R u15 Z320 15),(R u56 Z1192 56),(R u98 Z2151 98),Z3491⟩,⟨Z548,(R u32 Z1412 32),(R u45 Z2281 45),Z3916⟩,⟨(R u32 (R u15 Z780 15) 32),Z1746,Z2597,Z4029⟩⟩,⟨⟨(R u65 Z126 65),Z1043,(R Z2006 u111 111),Z3085⟩,⟨Z401,(R u57 Z1248 57),Z2200,Z3613⟩,⟨(R Z612 u92 92),(R Z1494 u95 95),(R u45 Z2339 45),Z3938⟩,⟨Z818,Z1791,(R u56 Z2665 56),Z4054⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1088 18),Z2041,Z3194⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),Z2231,Z3742⟩,⟨(R u45 (R u15 Z634 15) 45),(R u32 Z1515 32),(R Z2379 u109 109),Z3960⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),(R u56 Z2756 56),Z4101⟩⟩,⟨⟨Z277,Z1132,(R u45 Z2077 45),(R Z3229 u128 128)⟩,⟨(R u15 Z517 15),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2257,Z3854⟩,⟨Z718,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R Z2486 u111 111) u128 128),Z4006⟩,⟨Z937,Z1888,(R u127 (R u119 Z2850 119) 127),Z4133⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z999 82),(R u98 Z1949 98),(R u57 Z2968 57)⟩,⟨Z332,(R u56 (R u32 Z1202 32) 56),(R u98 Z2158 98),Z3498⟩,⟨(R Z560 u79 79),Z1452,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3921⟩,⟨(R u15 Z784 15),Z1763,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4036⟩⟩,⟨⟨(R u65 Z130 65),Z1051,Z2016,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z405,Z1262,(R Z2218 u111 111),Z3637⟩,⟨(R Z616 u92 92),(R Z1498 u125 125),Z2344,Z3943⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1796 u97 97),Z2693,Z4059⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1107 82),Z2052,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z455,(R u82 Z1322 82),Z2239,Z3771⟩,⟨(R (R Z667 u79 79) u109 109),Z1533,Z2448,Z3984⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),(R u56 Z2767 56),Z4107⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3321⟩,⟨(R u15 Z524 15),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2262,Z3896⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u97 97) u121 121),Z4014⟩,⟨Z948,(R (R Z1904 u97 97) u109 109),(R u56 Z2872 56),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1012 82),Z1962,Z2977⟩,⟨(R Z352 u79 79),(R (R Z1232 u96 96) u120 120),Z2170,Z3517⟩,⟨Z575,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2329,Z3926⟩,⟨(R u32 Z789 32),Z1768,(R Z2644 u123 123),Z4042⟩⟩,⟨⟨Z176,Z1064,(R u56 Z2021 56),Z3111⟩,⟨(R u1 Z421 1),(R Z1285 u121 121),(R (R Z2222 u111 111) u123 123),Z3644⟩,⟨(R u15 Z620 15),(R u32 Z1502 32),Z2368,Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4079⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1114 82),(R Z2061 u120 120),Z3220⟩,⟨Z491,Z1341,Z2245,Z3800⟩,⟨(R Z694 u142 142),Z1545,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3994⟩,⟨(R u82 (R Z916 u66 66) 82),(R u45 Z1860 45),Z2788,Z4113⟩⟩,⟨⟨(R u15 Z305 15),(R u119 Z1168 119),(R u34 Z2122 34),Z3328⟩,⟨(R u15 Z530 15),(R u32 Z1395 32),Z2268,Z3902⟩,⟨(R u15 Z729 15),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z4018⟩,⟨Z960,(R u34 Z1916 34),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4152,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u98 Z1936 98),(R u57 Z2932 57)⟩,⟨(R u15 Z315 15),(R u56 Z1189 56),(R u34 Z2134 34),Z3427⟩,⟨Z542,(R u32 Z1406 32),Z2273,Z3910⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z4026⟩⟩,⟨⟨(R u65 Z117 65),Z1032,(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z3015 u121 121)⟩,⟨Z395,Z1241,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3560⟩,⟨Z600,Z1479,(R u45 Z2335 45),Z3933⟩,⟨(R u32 Z797 32),Z1780,Z2655,Z4049⟩⟩,⟨⟨Z194,(R u18 Z1081 18),(R u56 Z2031 56),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),Z2228,Z3696⟩,⟨(R u45 (R u15 Z631 15) 45),(R u32 Z1512 32),Z2375,Z3955⟩,⟨(R u18 Z890 18),(R u98 Z1827 98),(R Z2751 u125 125),Z4091⟩⟩,⟨⟨(R u65 Z239 65),Z1126,(R u57 Z2067 57),(R (R Z3226 u125 125) u128 128)⟩,⟨Z512,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2254,Z3847⟩,⟨Z704,(R u32 Z1618 32),(R (R Z2482 u111 111) u128 128),Z4002⟩,⟨Z934,Z1875,(R u127 (R u119 Z2846 119) 127),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R u98 Z1943 98),(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185)⟩,⟨Z323,(R u56 (R u32 Z1197 32) 56),(R u98 Z2152 98),Z3493⟩,⟨Z554,(R u32 Z1413 32),(R u45 Z2283 45),Z3917⟩,⟨(R u15 Z781 15),Z1751,Z2610,Z4032⟩⟩,⟨⟨(R u65 Z127 65),Z1044,Z2011,Z3086⟩,⟨Z402,(R u57 Z1251 57),Z2205,Z3632⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),Z2341,Z3939⟩,⟨Z821,Z1792,Z2671,Z4056⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1089 18),Z2042,Z3195⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),Z2233,Z3746⟩,⟨Z650,(R u32 Z1516 32),(R Z2380 u109 109),Z3981⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),(R u56 Z2757 56),Z4103⟩⟩,⟨⟨Z282,Z1135,(R u57 (R u45 Z2083 45) 57),Z3317⟩,⟨(R u15 Z518 15),Z1381,Z2258,Z3866⟩,⟨Z719,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R Z2487 u128 128),Z4007⟩,⟨Z938,Z1894,(R u127 (R u119 Z2852 119) 127),Z4134⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1000 82),(R u98 Z1950 98),(R u57 Z2969 57)⟩,⟨Z333,Z1211,(R u98 Z2160 98),Z3500⟩,⟨(R Z564 u79 79),Z1453,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3922⟩,⟨(R u32 (R u15 Z785 15) 32),Z1764,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4038⟩⟩,⟨⟨Z139,Z1057,(R u56 Z2017 56),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z406,Z1264,(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨(R Z617 u92 92),(R (R Z1499 u95 95) u125 125),Z2345,Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R Z2696 u120 120),Z4060⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1108 82),Z2055,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z469,(R u82 Z1323 82),Z2240,Z3773⟩,⟨(R (R Z668 u79 79) u109 109),Z1534,Z2450,Z3985⟩,⟨(R u82 Z910 82),Z1850,(R u56 Z2768 56),Z4108⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3323⟩,⟨(R u15 Z525 15),(R (R Z1391 u92 92) u123 123),Z2265,Z3898⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),(R (R Z2539 u97 97) u121 121),Z4015⟩,⟨Z949,Z1905,(R u56 Z2875 56),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1021 u92 92),Z1965,Z2981⟩,⟨Z353,(R (R Z1233 u96 96) u120 120),Z2174,Z3521⟩,⟨Z592,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u45 Z2330 45),Z3928⟩,⟨Z790,Z1769,Z2647,Z4043⟩⟩,⟨⟨Z184,Z1069,(R u56 Z2025 56),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R Z1286 u121 121),Z2223,Z3651⟩,⟨(R u15 Z621 15),(R u32 Z1503 32),Z2369,Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4081⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1115 82),(R Z2062 u120 120),Z3221⟩,⟨Z497,Z1343,Z2247,Z3810⟩,⟨(R Z695 u142 142),Z1546,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3995⟩,⟨Z917,(R u45 Z1866 45),Z2799,Z4115⟩⟩,⟨⟨(R u15 Z308 15),(R Z1176 u95 95),(R u34 Z2125 34),Z3382⟩,⟨(R u15 Z531 15),(R u32 Z1399 32),Z2269,Z3904⟩,⟨(R u15 Z735 15),(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z4020⟩,⟨Z961,(R u34 Z1917 34),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
