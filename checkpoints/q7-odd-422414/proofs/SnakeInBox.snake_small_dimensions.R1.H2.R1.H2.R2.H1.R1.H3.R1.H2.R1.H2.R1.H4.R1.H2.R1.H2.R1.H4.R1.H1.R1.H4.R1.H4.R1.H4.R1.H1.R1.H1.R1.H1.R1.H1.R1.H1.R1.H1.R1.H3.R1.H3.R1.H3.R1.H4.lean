import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (lf 548875) (lf 1597507) (lf 15638257865) (lf 3285391)) (node (lf 14161436819) (lf 14027432139) (lf 134156727894194) (lf 13087506460)) (node (lf 12282355879) (lf 729159) (lf 3187075) (lf 136352327729216)) (node (lf 1450129) (lf 139103053766813) (lf 3522881) (lf 1450129))) (node (node (lf 10268844169) (lf 116561924391106) (lf 129207851638955) (lf 3391869)) (node (lf 1269787) (lf 183623811121166) (lf 136905641320661) (lf 15435874339)) (node (lf 1044936280432230536) (lf 136904298930329) (lf 3277077) (lf 16913031292)) (node (lf 7852204085) (lf 1585337444088873040) (lf 3162451) (lf 7852204085))) (node (node (lf 10403045515) (lf 15638012103) (lf 1958119) (lf 9664225296)) (node (lf 837755303000948874) (lf 15101206673) (lf 13872528070709319761976) (lf 136351119769646)) (node (lf 3288703019) (lf 999920078253867210) (lf 3326245) (lf 16241279077)) (node (lf 16711622839) (lf 1859683) (lf 3293533) (lf 16711622839))) (node (node (lf 122891) (lf 120410282221707) (lf 1071986469257216176) (lf 1245251)) (node (lf 123708011454621) (lf 6241853525) (lf 1711438235534458972) (lf 13087752250)) (node (lf 1071952929991475342) (lf 68725987057749) (lf 3162419) (lf 1071952929991475342)) (node (lf 12953542813) (lf 1612345848116297798) (lf 3506535) (lf 12953542813)))) (node (node (node (lf 1597575) (lf 811075) (lf 16712016073) (lf 3473779)) (node (lf 86321931657363) (lf 14832771277) (lf 2007157) (lf 126454307012636)) (node (lf 15503646887) (lf 6510288981) (lf 3293443) (lf 15033172035)) (node (lf 1378133375302656034) (lf 123709890863261) (lf 3227973) (lf 1378133375302656034))) (node (node (lf 1138699) (lf 6912811079) (lf 1071985919098699946) (lf 3408255)) (node (lf 50031738724379) (lf 5436448785) (lf 138554908754132) (lf 16912449571)) (node (lf 58827831894059) (lf 1117015867454554264) (lf 3490077) (lf 128657491050586)) (node (lf 12349530290) (lf 123710025179345) (lf 3359063) (lf 12349530290))) (node (node (lf 13624369291) (lf 15638143177) (lf 16040911023) (lf 9664503824)) (node (lf 1279072873654468628) (lf 7718215763) (lf 136905574121688) (lf 1491011)) (node (lf 7315234829) (lf 990912328639266970) (lf 3309863) (lf 133056342933606)) (node (lf 136902151184537) (lf 106994141370980030466244642) (lf 3408225) (lf 136902151184537))) (node (node (lf 95667109314694) (lf 1053954476615417994) (lf 1990771) (lf 1245285)) (node (lf 123708011454609) (lf 7852433429) (lf 16980484317) (lf 126456320278586)) (node (lf 35737416622097) (lf 68725987057693) (lf 3178809) (lf 35737416622097)) (node (lf 12886425756) (lf 131407143526567) (lf 3309929) (lf 12886425756)))) (node (node (node (lf 106662426919046) (lf 1859779) (lf 1925227) (lf 3252619)) (node (lf 119307280490633) (lf 15906480269) (lf 68727329415253) (lf 138548935098396)) (node (lf 1515687) (lf 8120901705) (lf 3482023) (lf 15436636262)) (node (lf 133602945163411) (lf 15101321435) (lf 3244363) (lf 133602945163411))) (node (node (lf 5033287691) (lf 5436416071) (lf 13429720636300764741676) (lf 3539327)) (node (lf 10404369013426366930954) (lf 53331750395921) (lf 70926621122649) (lf 11677491246)) (node (lf 90068884478223274941366282) (lf 1794139) (lf 3473695) (lf 15033213024)) (node (lf 1515577) (lf 123709890961569) (lf 3490135) (lf 1515577))) (node (node (lf 86321394720907) (lf 6107537483) (lf 16040927409) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 133605361344659) (lf 1121530463204868280) (lf 1491045)) (node (lf 25841409253391) (lf 53332555817037) (lf 3309867) (lf 136355146301546)) (node (lf 172627285393450) (lf 133056612294850) (lf 3539297) (lf 172627285393450))) (node (node (lf 7674566190327676371080) (lf 6241755211) (lf 1666395641519816786) (lf 16644243576)) (node (lf 352291) (lf 14832836821) (lf 1949918) (lf 138550948364346)) (node (lf 12953460911) (lf 123709890978005) (lf 3473723) (lf 12953460911)) (node (lf 1581121) (lf 8781695141208057757862) (lf 3441003) (lf 1581121)))) (node (node (node (lf 13356032135) (lf 1745091) (lf 1630362445917274154) (lf 3539321)) (node (lf 972878685320454292) (lf 5436399631) (lf 66528305913909) (lf 12885426211)) (node (lf 1450121) (lf 123709622493337) (lf 3211529) (lf 16241942642)) (node (lf 133053390676114) (lf 12987084341976316444752) (lf 3440975) (lf 133053390676114))) (node (node (lf 9597722763) (lf 7047094345) (lf 139104127639757) (lf 95667175669776)) (node (lf 120407060603019) (lf 14027432081) (lf 70926621024345) (lf 11677769774)) (node (lf 129205167022219) (lf 1558296054712647754) (lf 3195173) (lf 136354475212896)) (node (lf 12953526455) (lf 1013431976714764448) (lf 3440987) (lf 12953526455))) (node (node (lf 3154255887) (lf 7181262859) (lf 15906513073) (lf 11678187566)) (node (lf 106113677893785) (lf 1744981) (lf 68727329366109) (lf 16644489336)) (node (lf 1360112928808026126) (lf 51133398294557) (lf 3506479) (lf 138555109113976)) (node (lf 12550824107) (lf 958565) (lf 3359079) (lf 12550824107))) (node (node (lf 7674638256168252833928) (lf 5436448781) (lf 134706483716307) (lf 12215091228)) (node (lf 1315106070263595042) (lf 14832803989) (lf 8658034785) (lf 12885729344)) (node (lf 12953460911) (lf 139103053766869) (lf 3375425) (lf 12953460911)) (node (lf 12953526449) (lf 66527500755017) (lf 3178861) (lf 12953526449))))) (node (node (node (node (lf 141841429446666) (lf 581699) (lf 1908967) (lf 3482023)) (node (lf 945853788618653843) (lf 14832738507) (lf 134156727763122) (lf 119857237147676)) (node (lf 11745419399) (lf 680007) (lf 3195139) (lf 138551351017536)) (node (lf 12953460881) (lf 139103322218709) (lf 3547567) (lf 12953460881))) (node (node (lf 110511187435657) (lf 1630279) (lf 1071986469458690250) (lf 3416479)) (node (lf 1946378251) (lf 183623408467982) (lf 139104664576213) (lf 15704342563)) (node (lf 1400875) (lf 136903761928345) (lf 3244315) (lf 123159932829786)) (node (lf 101717107957927) (lf 123710025212121) (lf 3277139) (lf 101717107957927))) (node (node (lf 11476787339) (lf 14564335817) (lf 1958063) (lf 13087408144)) (node (lf 981886983818403986) (lf 1008921229187940496) (lf 136905641238745) (lf 138550143057966)) (node (lf 7315234859) (lf 8191345281055680184474) (lf 3162407) (lf 16643981413)) (node (lf 136901614297241) (lf 63229100089443) (lf 3342685) (lf 136901614297241))) (node (node (lf 385039) (lf 129206375243915) (lf 130857723101360) (lf 1597592)) (node (lf 106113677861009) (lf 7852466261) (lf 139104664527069) (lf 119859250413626)) (node (lf 1450033) (lf 53332555767837) (lf 3277107) (lf 1450033)) (node (lf 16980123835) (lf 1612345848116297766) (lf 3178857) (lf 16980123835)))) (node (node (node (lf 1204363) (lf 1630403) (lf 2040041) (lf 3506547)) (node (lf 117108525703317) (lf 15906513101) (lf 68727597867123) (lf 128653330300956)) (node (lf 100617059360903) (lf 8120901717) (lf 3326211) (lf 15033983072)) (node (lf 1378164161628233762) (lf 139103322218653) (lf 3260741) (lf 1378164161628233762))) (node (node (lf 1006739467) (lf 843847) (lf 1941613) (lf 3441023)) (node (lf 3959644171) (lf 6510223433) (lf 138555110105300) (lf 12215238702)) (node (lf 58827026554891) (lf 1117012018828214424) (lf 3359007) (lf 133055537627226)) (node (lf 101167352135846) (lf 123710025179297) (lf 3408215) (lf 101167352135846))) (node (node (lf 13624500363) (lf 14564270217) (lf 16040960233) (lf 126453501706256)) (node (lf 1279072873654468620) (lf 7718264915) (lf 136905574121656) (lf 1597622)) (node (lf 1433647) (lf 999919527894007962) (lf 3326247) (lf 136354877866086)) (node (lf 16711622809) (lf 133606435250403) (lf 3440993) (lf 16711622809))) (node (node (lf 1187857) (lf 1053962173196812426) (lf 64329148555347) (lf 15436284006)) (node (lf 1008894837687255184) (lf 14564368595) (lf 139104597410012) (lf 128655343566906)) (node (lf 35737416605713) (lf 68725718491165) (lf 3211577) (lf 35737416605713)) (node (lf 16913006778) (lf 127008828350631) (lf 3342697) (lf 16913006778)))) (node (node (node (lf 11208302727) (lf 11953940565911115726914) (lf 59930565173323) (lf 3375481)) (node (lf 119307817394313) (lf 8707854109071898132620) (lf 68727329415221) (lf 11677319203)) (node (lf 1368201) (lf 66526963769429) (lf 3514795) (lf 15704342595)) (node (lf 133603213598867) (lf 15034212570) (lf 3342667) (lf 133603213598867))) (node (node (lf 2885902347) (lf 5973286983) (lf 13429788191944442740780) (lf 10201726992)) (node (lf 102814874558611) (lf 53331750363153) (lf 66528306077785) (lf 13087653934)) (node (lf 90068884532266470469812234) (lf 51133398278219) (lf 3490079) (lf 126458870415456)) (node (lf 66524816023605) (lf 123709890896033) (lf 3539287) (lf 66524816023605))) (node (node (lf 112710479126669) (lf 7181279307) (lf 16040730801) (lf 138548129792016)) (node (lf 221199) (lf 1089990970819895490) (lf 2072701) (lf 15436529766)) (node (lf 1360113478899417126) (lf 68725987057755) (lf 3359023) (lf 138554169589866)) (node (lf 172627285393434) (lf 827491) (lf 3162467) (lf 172627285393434))) (node (node (lf 7674638247921714299016) (lf 7315497035) (lf 1666395641519816754) (lf 16912679036)) (node (lf 417827) (lf 16443449557) (lf 8658067577) (lf 13087801408)) (node (lf 11879702673) (lf 123709890977997) (lf 3506491) (lf 11879702673)) (node (lf 175930450911288) (lf 1071984270166769830) (lf 3457387) (lf 175930450911288)))) (node (node (node (lf 17717329929) (lf 1679561) (lf 1630361895557480490) (lf 3187075)) (node (lf 972878684850651272) (lf 5033746447) (lf 112434528969722038816768052) (lf 1597475)) (node (lf 1908913) (lf 136903762026649) (lf 3457291) (lf 16643981379)) (node (lf 3825639475) (lf 1585320401323098192) (lf 3457359) (lf 3825639475))) (node (node (lf 10403029131) (lf 7047159881) (lf 16980484301) (lf 12214992912)) (node (lf 120409073885339) (lf 15101206729) (lf 13872528070710125199448) (lf 126455514972206)) (node (lf 102266259726474) (lf 1558296054712647706) (lf 3227941) (lf 138553498501216)) (node (lf 106115288719513) (lf 1013431976714698912) (lf 3473755) (lf 106115288719513))) (node (node (lf 139279) (lf 58829979607051) (lf 15638077617) (lf 1491096)) (node (lf 123705863938201) (lf 5973385299) (lf 14020102025498824900700) (lf 16912924796)) (node (lf 1071953480082866342) (lf 68725718605901) (lf 3522863) (lf 1071953480082866342)) (node (lf 12550824091) (lf 1892455) (lf 3408231) (lf 12550824091))) (node (node (lf 12013707411) (lf 7315628109) (lf 134706483585203) (lf 102265050841116)) (node (lf 1368103) (lf 16443416725) (lf 8658034753) (lf 126456722931776)) (node (lf 11879702673) (lf 121510733455517) (lf 3408193) (lf 11879702673)) (node (lf 12953526433) (lf 1621353597059760200) (lf 3244397) (lf 12953526433))))) (node (node (node (node (lf 1138823) (lf 614467) (lf 136904835915977) (lf 3391859)) (node (lf 46732801187861) (lf 15906480331) (lf 1099011914909499570) (lf 123155772080156)) (node (lf 15503581351) (lf 188022394601542) (lf 3227907) (lf 14630469699)) (node (lf 1466419) (lf 123709890928797) (lf 3178821) (lf 1466419))) (node (node (lf 13490069641) (lf 598087) (lf 1071986469458690218) (lf 3359103)) (node (lf 3959660571) (lf 1712209) (lf 139104933028053) (lf 16241279011)) (node (lf 58827026571307) (lf 1117015867454554312) (lf 3375389) (lf 14630559834)) (node (lf 101167352135846) (lf 123710025212113) (lf 3293523) (lf 101167352135846))) (node (node (lf 13624270987) (lf 15638077641) (lf 16040943847) (lf 119856431841296)) (node (lf 981886983818403978) (lf 1728595) (lf 136905641238713) (lf 12483739706)) (node (lf 3288702989) (lf 999920078253867162) (lf 3211559) (lf 16912449637)) (node (lf 12953526425) (lf 106993846205060452603936802) (lf 3318163) (lf 12953526425))) (node (node (lf 96216999387275) (lf 129207314768011) (lf 130857454665904) (lf 14630977626)) (node (lf 123705863905425) (lf 5973385237) (lf 16980549869) (lf 123157785346106)) (node (lf 35737416622125) (lf 68725987057741) (lf 3309875) (lf 35737416622125)) (node (lf 16980074653) (lf 1612345848116068390) (lf 3211625) (lf 16980074653)))) (node (node (node (lf 1597579) (lf 1663171) (lf 1908937) (lf 3539315)) (node (lf 116558702747794) (lf 15906611405) (lf 66528306159701) (lf 133051376877596)) (node (lf 127005875364007) (lf 6510288969) (lf 3350935) (lf 1597541)) (node (lf 102816619585683) (lf 139103053652125) (lf 3293509) (lf 102816619585683))) (node (node (lf 1812062219) (lf 109964519030918) (lf 68726792478797) (lf 3473791)) (node (lf 6107127819) (lf 5436416017) (lf 2039929) (lf 102266258800686)) (node (lf 58827831861259) (lf 1117015867454455960) (lf 3408159) (lf 136354072559706)) (node (lf 12349530278) (lf 123710025113761) (lf 3424599) (lf 12349530278))) (node (node (lf 15944059559947) (lf 8560262142083443769480) (lf 16040960209) (lf 128652524994576)) (node (lf 1279072873654419468) (lf 12470512453668838203458) (lf 136905573990584) (lf 14631223386)) (node (lf 26941189349415) (lf 1810525) (lf 3162411) (lf 138553901154406)) (node (lf 1531963) (lf 128658297348290) (lf 3490145) (lf 1531963))) (node (node (lf 10035389073414974177288) (lf 1679437) (lf 64329148555315) (lf 15704719466)) (node (lf 1008911880453062800) (lf 14832804051) (lf 3129472) (lf 133053390143546)) (node (lf 1369121227842879504) (lf 105180088500219139439820828) (lf 3359035) (lf 1369121227842879504)) (node (lf 16912957596) (lf 1071984270166999238) (lf 3359083) (lf 16912957596)))) (node (node (node (lf 11208351879) (lf 1646787) (lf 1630362445917470794) (lf 3424633)) (node (lf 828750302635262088) (lf 5436432455) (lf 68727597867093) (lf 1490979)) (node (lf 1908903) (lf 66526963769417) (lf 3547567) (lf 15705071722)) (node (lf 102266796662930) (lf 1843297) (lf 3359055) (lf 102266796662930))) (node (node (lf 5033385995) (lf 7047028807) (lf 16980484331) (lf 85771570872336)) (node (lf 120407060603027) (lf 15101206733) (lf 66528306077753) (lf 119858445107246)) (node (lf 102816082649227) (lf 51133398278171) (lf 3522847) (lf 128657893703776)) (node (lf 171528109367348) (lf 123709622460577) (lf 3359067) (lf 171528109367348))) (node (node (lf 112160656171146) (lf 7181393995) (lf 15906709713) (lf 10470227996)) (node (lf 19193348110) (lf 981901281160872082) (lf 70926889558125) (lf 15704965226)) (node (lf 1360113478899417102) (lf 53332555816989) (lf 3408175) (lf 136355683172466)) (node (lf 172627285327898) (lf 860261) (lf 3309923) (lf 172627285327898))) (node (node (lf 7674638256168252850316) (lf 6241787981) (lf 1666395641519685682) (lf 10469269532)) (node (lf 811043) (lf 14564368533) (lf 8658067553) (lf 119859653066816)) (node (lf 1450159) (lf 139103322218715) (lf 3522875) (lf 1450159)) (node (lf 175930450911280) (lf 1071983720075411622) (lf 3506539) (lf 175930450911280)))) (node (node (node (lf 84122371432583) (lf 1745097) (lf 130307900334251) (lf 3219847)) (node (lf 972878685320454280) (lf 183623811153990) (lf 112434676543674628493180980) (lf 14630469667)) (node (lf 1908921) (lf 136904298930377) (lf 3178765) (lf 16644595832)) (node (lf 7852171315) (lf 1585337444088905816) (lf 3490127) (lf 7852171315))) (node (node (lf 11476770955) (lf 14027399367) (lf 138554371817676) (lf 102264245534736)) (node (lf 120409073868947) (lf 123709085524113) (lf 13872528070710125199416) (lf 128654538260526)) (node (lf 128654538793098) (lf 1558296054712582170) (lf 3260709) (lf 15435874405)) (node (lf 136902151184567) (lf 1013431976446263456) (lf 3490139) (lf 136902151184567))) (node (node (lf 3154255887) (lf 99740291233316286277107722) (lf 130857723298000) (lf 12483493946)) (node (lf 106113677893777) (lf 6241820755) (lf 1711438235534524524) (lf 105565599039546)) (node (lf 1071953480082866318) (lf 51133398229021) (lf 3178801) (lf 1071953480082866318)) (node (lf 12550758555) (lf 57731273482311) (lf 3424615) (lf 12550758555))) (node (node (lf 12013756563) (lf 6241755149) (lf 133605898215603) (lf 105563585773596)) (node (lf 161631296610338) (lf 9003002018649834406036) (lf 8657838145) (lf 128655746220096)) (node (lf 12953460881) (lf 139103053766861) (lf 3440961) (lf 12953460881)) (node (lf 12953460897) (lf 1621361843598295112) (lf 3309933) (lf 12953460897))))) (node (node (node (node (lf 1204359) (lf 680003) (lf 16712016103) (lf 3424627)) (node (lf 151738242203669) (lf 13758980237) (lf 133605831098546) (lf 10469810204)) (node (lf 12282290311) (lf 1777753) (lf 3260675) (lf 14631329882)) (node (lf 63225878454323) (lf 139103322218701) (lf 3195205) (lf 63225878454323))) (node (node (lf 13490135177) (lf 6912811079) (lf 1071986469458493610) (lf 3383707)) (node (lf 6107144219) (lf 6510223437) (lf 136355885498580) (lf 16643981347)) (node (lf 58827831877675) (lf 1008925627771322520) (lf 3391773) (lf 126458467762266)) (node (lf 101167352135846) (lf 123710025212065) (lf 3342675) (lf 101167352135846))) (node (node (lf 11476885643) (lf 14027399305) (lf 16040943791) (lf 123154966773776)) (node (lf 1286173) (lf 6107603027) (lf 136905641107641) (lf 12886392896)) (node (lf 7315267629) (lf 999920078253801626) (lf 3260711) (lf 128658296356966)) (node (lf 16711688377) (lf 106994141352965631956762658) (lf 3375457) (lf 16711688377))) (node (node (lf 96216999387271) (lf 981896882577490058) (lf 129757943038128) (lf 15033630816)) (node (lf 123708011454617) (lf 7852499029) (lf 16980549853) (lf 12483076154)) (node (lf 26941189365777) (lf 53332555702301) (lf 3326259) (lf 26941189365777)) (node (lf 16980123805) (lf 1612345298024710182) (lf 3260777) (lf 16980123805)))) (node (node (node (lf 1597587) (lf 1728707) (lf 16712016073) (lf 3309941)) (node (lf 119307817394325) (lf 14832738445) (lf 66528306159669) (lf 136349911810076)) (node (lf 1450151) (lf 8120967257) (lf 3449251) (lf 15435874371)) (node (lf 133603213631667) (lf 9298154428528259072156) (lf 3342661) (lf 133603213631667))) (node (node (lf 2885804043) (lf 1646665) (lf 68726792478765) (lf 3506559)) (node (lf 6107389979) (lf 6510223377) (lf 70926621122665) (lf 105564793733166)) (node (lf 90067113590792198824411146) (lf 9150593986187708924056) (lf 3440927) (lf 138553095848026)) (node (lf 12282380454) (lf 123709890961617) (lf 3473751) (lf 12282380454))) (node (node (lf 9887797121270329483274) (lf 1663051) (lf 16040927441) (lf 133050571571216)) (node (lf 10805813403) (lf 133605361361107) (lf 136904768684216) (lf 15033876576)) (node (lf 26941189349391) (lf 53332555817045) (lf 3244331) (lf 133056611369066)) (node (lf 32439015923739) (lf 133056343859394) (lf 3514795) (lf 32439015923739))) (node (node (lf 6493974569610265067656) (lf 5436448843) (lf 64329148424243) (lf 16241590386)) (node (lf 319523) (lf 16443416787) (lf 1958111) (lf 136351925076026)) (node (lf 1369129474381414416) (lf 105181121517887267174711324) (lf 3391803) (lf 1369129474381414416)) (node (lf 16913006748) (lf 1071984270166999206) (lf 3391851) (lf 16913006748)))) (node (node (node (lf 13355835527) (lf 1679555) (lf 1630362445917470762) (lf 3449251)) (node (lf 972865490711117960) (lf 5436432399) (lf 68727597867061) (lf 12482723875)) (node (lf 1515697) (lf 136904298930389) (lf 3383707) (lf 16241279043)) (node (lf 133053122240658) (lf 53332555800657) (lf 3408207) (lf 133053122240658))) (node (node (lf 80396297311661228071944203) (lf 5973352521) (lf 15906726093) (lf 9663963152)) (node (lf 102814874558603) (lf 123709085556881) (lf 66528305946681) (lf 123156980039726)) (node (lf 129205167055019) (lf 51133398212635) (lf 3178789) (lf 133055940280416)) (node (lf 171531867463732) (lf 1013431976714764496) (lf 3391835) (lf 171531867463732))) (node (node (lf 1171471) (lf 6107521035) (lf 15906709681) (lf 1245219)) (node (lf 88521223381137) (lf 1089987672217763986) (lf 70926889492573) (lf 16241836146)) (node (lf 1360113478899384334) (lf 68725718605909) (lf 3457327) (lf 138554706460786)) (node (lf 1414162721943142426) (lf 893029) (lf 3342691) (lf 1414162721943142426))) (node (node (lf 7674638256168252850312) (lf 7315529805) (lf 1666395090623021106) (lf 95667980976156)) (node (lf 434221) (lf 16443482325) (lf 8658067521) (lf 123158187999296)) (node (lf 106114751783057) (lf 123709890977949) (lf 3350935) (lf 106114751783057)) (node (lf 1441222253865271344) (lf 1908841) (lf 3539307) (lf 1441222253865271344)))) (node (node (node (lf 10268778631) (lf 1745101) (lf 130307900137643) (lf 3375485)) (node (lf 7969822190145161560200) (lf 183623811153934) (lf 139104933028083) (lf 15033172003)) (node (lf 1908873) (lf 123709622395033) (lf 3522833) (lf 16912449603)) (node (lf 3825639445) (lf 1585337444088905808) (lf 3539279) (lf 3825639445))) (node (node (lf 13624254603) (lf 14564270279) (lf 1958123) (lf 105562780467216)) (node (lf 120409073868939) (lf 14027399313) (lf 13872528070710125068344) (lf 133052584837166)) (node (lf 128655344099466) (lf 1558295504352788506) (lf 3309861) (lf 15704342629)) (node (lf 12416639129) (lf 1013430876934635680) (lf 3244381) (lf 12416639129))) (node (node (lf 3154239499) (lf 129207314784459) (lf 130857723297968) (lf 12886147136)) (node (lf 123705863938193) (lf 7852433491) (lf 1711438235534524508) (lf 12482797626)) (node (lf 1071953480082833550) (lf 68725718605853) (lf 3211569) (lf 1071953480082833550)) (node (lf 102816283967642) (lf 57731273482279) (lf 3457383) (lf 102816283967642))) (node (node (lf 14161240211) (lf 7315496973) (lf 134156727894226) (lf 10469531676)) (node (lf 161635054706722) (lf 729171) (lf 3162371) (lf 133053792796736)) (node (lf 1581233) (lf 121510733389981) (lf 3506497) (lf 1581233)) (node (lf 106115221553312) (lf 16712016103) (lf 3342701) (lf 106115221553312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6e07780f507c5 0x5523aec2430441 0x189c295475f80b2 0x15e23b0c5790a57) (w 0x1d840fa47638c4e 0x160628a85808ecb 0x15f430ac6170c29 0x1da605786e48ecf)) (q (w 0x154a3b5c3cb07d9 0x14ac2e3476d8c4e 0x145c31284ec8edf 0x1dc631385c68a2f) (w 0x171c3b9c6270c49 0x1dde1d0877589da 0x177a2b6c6270ad9 0x1de61f385df8a22))) (q (q (w 0x6bc3bdc1110351 0x1dce3b986128efb 0x1d8c2a9477f89da 0x1e060d881a88aa7) (w 0xe823c1c2810eb9 0x145429a47858b8e 0x1e1e09b81608a6b 0x144c3c4c62f09d9)) (q (w 0x180c298478b8a66 0x88c182478d8aae 0xf9c07d81ae8f1f 0x83410884228f23) (w 0x1e5605780d48f27 0x423cbc12902a9 0x186c2b041938326 0x3e40c585370ac3)))) (q (q (q (w 0x1e6e2bc81f28f33 0x1e7606c80db0ded 0x1bd437b83750e05 0x1e8621a845c8f3f) (w 0xee41dd82eb0f05 0x1e8e1c88347068a 0x84c2df86110b11 0x4341f747a586da)) (q (w 0x1ea621a84228f4f 0x1eae38181e10de1 0x1eac0f381e50db9 0x188431185c88f57) (w 0x1ebe20484c88f5b 0x17323d8c1bf0129 0x1ed62bf87b38b9e 0x18b43dbc6030b35))) (q (q (w 0x7fa3dcc4ed0542 0xaec1de47bb82fe 0x16762e7859c8f7b 0x188c2bd45598ab2) (w 0x2e4008457b8c42 0x2dc00847bf816a 0x189c2da47c18166 0x15ca3e2c5c70f87)) (q (w 0x188c2b747c78a26 0x16f23e5c52d0f93 0x13f437247c78f8e 0x13dc39d47cd8dba) (w 0x1c8c27e86f48f9f 0x1b843df86e28fa3 0x1f4e38380108f7f 0x1efc05d80b3016e))))) (q (q (q (q (w 0x1f5639080108f7f 0x423ebc6f30021 0x1b8400847d98e16 0x84c286858e8fb7) (w 0x18ac27647dd8a82 0xe1c1c182208fbf 0x1f8e086815a8fc3 0x30a288c5110aad)) (q (w 0x302061c0c50016 0xd02062c00d001e 0x12fa2abc20d041e 0x185c2d647678ece) (w 0x1f9e31385a88fcb 0x156a3f4c6cb0021 0x1f942cc455b8a2a 0x1fb61be82208fd7))) (q (q (w 0x1fbe367830f0db1 0x14ca3f8c6230c41 0x187429c45138a26 0x84a3f9c0f90ad6) (w 0x14342a047f58b0a 0x67c2c7850d81f2 0x127c266419f8426 0x1fde08a84ce8a83)) (q (w 0x12023dac7b503e9 0xf2c21247f9893e 0x1ff631385948ff7 0x200615087ff8b8e) (w 0x1c02401c6230b6d 0xf92402c4f709e6 0x127c26448078bba 0x143e28788069013)))) (q (q (q (w 0x201e27a84f30e71 0x202e37b84f90e01 0x202c27e84fb0e71 0x41420183f29017) (w 0x1b3c27c86d8901b 0x20462ef85ae901f 0x7fc190811b099d 0x1c9a409c1bb01ce)) (q (w 0x189240ac7490596 0x1d8e27681f50ec6 0x205e37a82cb0dfd 0x6de3a187f3036d) (w 0x1c8a3f9c3c30e69 0x57240cc685014e 0x5c40af4135826a 0x294344481b8202))) (q (q (w 0x173c317481d8dd2 0x6a2299c5330c5f 0x924232481f831a 0xc3c36048218486) (w 0x1cec1af87229047 0x189c2f648258d0a 0x209e09481d48bdb 0x181a414c16903ed)) (q (w 0x10c037482b8c2e 0xa2c21e403d807a 0x20be232845f105b 0x13fa2bdc57b03e5) (w 0xc29b88318c36 0x494095883381f2 0x20d624684be824b 0x56241bc6230c09)))))) (q (q (q (q (q (w 0x188c2ed48398252 0x154c0fa45db8c0a 0x6140d2455382aa 0x140427f80028c0b) (w 0x1406245847489ff 0x15562b786230aa9 0x20ee37781290d81 0x138228ac5150ae9)) (q (w 0x15b430f45758856 0x11c0248428907b 0x21062158424907f 0x1092421c42b09b9) (w 0x12242754845886a 0x212621a84ea908f 0xd043f6c3790fd9 0x11c421588469097))) (q (q (w 0x213605e8344908f 0x15c42f9c6030be5 0x214625384ea909f 0x213e20c884f03a9) (w 0xb5a2f7c6230bdd 0x185c2f8485385de 0x11c420a85f18c0e 0x215628a81d08c0f)) (q (w 0x215e106820f0695 0x16142d0c61b0b41 0x216e1fb83e090b3 0x177242ec12303bd) (w 0xdcc110485f8c2e 0x117408d846290c3 0x219618e822090c7 0x2182433c4a90991)))) (q (q (q (w 0xf0c37e486186e2 0x211c20a48698df6 0x132408e84cc908f 0x15c4288815490d7) (w 0x21b633180108ae3 0x84c00188310b09 0x20c627384aa8b0b 0x6ba437c2bb0441)) (q (w 0xa241dc4871831e 0x63c0ef4873877a 0x1f763ee80f890eb 0x21de1dd82430771) (w 0x88443cc2f309d5 0x88243dc2b5089a 0x13f43814025804a 0xbdc23f487d89ea))) (q (q (w 0x2206167834510ff 0x220e35580590c75 0x1f723fdc4450ff5 0x6cc174827f0292) (w 0x32406584df09c2 0x15e4292861f03e6 0xd2c14183448293 0x14960c7848684ff)) (q (w 0x352442c6230a59 0x221e0e987cb8f96 0x222607482b70775 0x12fe2768773097d) (w 0x1dd41ce47738916 0x223640186289117 0x1612447c4ed0672 0x522448c25104ae))))) (q (q (q (q (w 0xfca449c4fb014e 0x11fa44ac245047a 0x12413448978796 0x7ca44cc3450682) (w 0x1d9c0f9489b89ee 0xa3421e476789f6 0x106c0e78476913b 0xfdc24484ba913f)) (q (w 0x228e0bf845e9143 0x13bc452c3ff08c9 0x221644285b6914f 0xf9a454c2c70b09) (w 0x18b427648ab81fa 0x882457c603115b 0x1192458c31f0632 0xc5c43248b387ee))) (q (q (w 0x21be15a886e90cb 0x22d612a80a70679 0xe8245bc89d08b9 0x16c15780d50ede) (w 0xcec3e2839c8edf 0x13b429980d49173 0x182a45dc0630a67 0x22f62de84710b9e)) (q (w 0x120245fc4390845 0x4541fa48c1831e 0xa72462c3ed1187 0x166a463c3a10ffe) (w 0x232615188af915e 0x1aba465c4350d85 0x13cc46548cd838e 0x232e27a88ca919f)))) (q (q (q (w 0xfba43ac13910e9 0xf2c468c1090806 0xaac1d048d389de 0x235e1a6888a91ab) (w 0x17542a483c91155 0x177400185090b8a 0x1ac4276862b0c2e 0x104423486b90d26)) (q (w 0x234c35d822b0052 0xc6c32c43c98d56 0x234e250886b1157 0x152246cc1b90351) (w 0xc07e85090b8a 0x219446586b68a93 0x233c36084a110d6 0xf2610f86b30792))) (q (q (w 0x188c465c62909d9 0x137446ec62111b7 0x13b431785b091bf 0x17262e4839c8c5f) (w 0x1df2470c3691115 0xf2400886ab0322 0x79433b43c98d66 0xd4c1aa86c311c7)) (q (w 0x239e04c865891cb 0x41c474c1bf0359 0x23b646e84da91d7 0x17222c7c58f0425) (w 0x6b22e4c6210c46 0x23ac32c4621820e 0xfba1e4c3c90d56 0x115426448ef8032))))))) (q (q (q (q (q (q (w 0x23ce20584ca91e3 0x13c22d8c5cf0b61 0xf261e488f5887e 0xa7247bc0e50779) (w 0x145431848f9854a 0x21aa0ebc4ed03ae 0x70426748fb8942 0x23fe190865891fb)) (q (w 0x2bc0eb4901876e 0x18ac42f83e09207 0x882482c4ed07ee 0x1acc1e48907886e) (w 0x24260e186588793 0xc12485c2ef10d5 0x2194485490d8456 0x39432c490b8442))) (q (q (w 0x244608b81ac921f 0xc12489c1b9034d 0x34c19f49158c5e 0x246644889178546) (w 0x188c30185b70b36 0x1b0248dc6290c5a 0x444267491d90d6 0x1aaa48fc40707de)) (q (w 0x111427849099212 0x16262c482129243 0xfb41f780190459 0x15ba491c3f70033) (w 0x236e0ea856f91b6 0x1322492c3ff0991 0x39c32c492785de 0x24ae24f84ea9253)))) (q (q (q (w 0xe7a496c1c30359 0x13b431286270b8e 0x137a497c3530c4b 0xdcc1a049318912) (w 0x16c31c493384be 0x16362c68212926b 0x11fa49bc3c108fd 0x1dfc25d49398956)) (q (w 0x24ee1fe83e08eff 0x117249ec2b510c5 0x24ac144893f8816 0x13d44454941887e) (w 0x1ffc1cf494386a6 0x1ffe157805b053e 0x24bc152843f127d 0x8844a086c309ea))) (q (q (w 0x251635b83c90d66 0xf244a282b5127d 0x251621f86b30442 0x251e36084f9125d) (w 0x2bc05388e30d59 0x251c361853311c7 0x251e36084f900b6 0xc141fc82c71121)) (q (w 0x16542d483e1053a 0x171c2e786270bc2 0x8ac27c83990b9a 0x1adc4a386388b2b) (w 0x218c152886f0572 0x1acc11083c9128a 0x241422e45a9887e 0x180c29880d48b9b))))) (q (q (q (q (w 0x16c15089058b36 0xd2431c80a1128b 0x173415282890572 0xe4435b822b09ea) (w 0xf044a086c309e2 0x173621f825f0846 0xe8242cc8590425 0x8ac31c805b1002)) (q (w 0xa9415c830f09f2 0x23d41c888630d6e 0x16a435a85cd0d82 0xf243598221087e) (w 0x7d435745a98d76 0x16f62e785bc8b9b 0x16a24a0c0bf0695 0xde427548d391a6))) (q (q (w 0x108c0258266928f 0x15bc0e94949884a 0x252e1c184ea8adf 0x1b0c35b894d8946) (w 0xa824a7c4f309f2 0xa9431c859b00b6 0x18b443182c10c06 0x13ac361459b89da)) (q (w 0x25461a683530c5b 0x1ae434986b10b2a 0xe843b885d88b2b 0x1aec22f83f707c2) (w 0x8ac2cd45d98302 0x231a2cdc4ef0d76 0x1dc62778423049e 0xb0c3b883c10bb1)))) (q (q (q (w 0x1aec1158863054a 0x166c35b882309de 0x87c360894f11ea 0x166e46983c90b52) (w 0x16a6276888d0675 0xa722ecc7e109d5 0x76409d47718456 0x231e1c884f0911b)) (q (w 0x1114211804b1119 0x166c3fd83cb090e 0xfdc25d459b8792 0x1b0435980191046) (w 0x20f641e84de91a7 0xcea4a9c3ff08b9 0x18a431185b7014e 0x6a435545b789da))) (q (q (w 0xc1c11589148c53 0x2043be86aa92ab 0x189c30f84de92af 0x29c2dac33b0b6a) (w 0x352313c6c30cee 0x256e053895980b6 0x25224aec1d50d59 0x1acc21f83c908fa)) (q (w 0x8ec1f0447d8b36 0x185c2d685dd060a 0x8ac276891b0c56 0xbbc23e84810782) (w 0x1a4c358822105b2 0x166c16286b30d72 0xf3a23ec6b50d76 0x1ec04643cf8422)))))) (q (q (q (q (q (w 0xb5610782d480f7 0x99a116c20b0459 0x83c1694267841a 0xb5e10782d685a7) (w 0x9aa134c20d04d1 0x8343c1426b841a 0x177610788528b5b 0x4c230bc2f71061)) (q (w 0xf541fd413181e2 0x12761ec849c87f7 0x972315c4fd0741 0x3c4099425d840a) (w 0xff61ea83fc8267 0x62a24dc3d90935 0x3cc0c4418b81e6 0x3f607780fc8313))) (q (q (w 0x10c2219c3d70865 0x81c166443187ae 0x4be078812e859b 0xf1a07fc0ef01fd) (w 0x3d41e243c781ea 0x1e0e0798798878b 0x4920dbc6a7036d 0x814448412581e2)) (q (w 0x20c61d7887a8f33 0x1d8a429c2071151 0x1424001487b89ee 0x142e28580028a13) (w 0xa281c5030005 0x141c00145058a0a 0xde28d80368007 0x3e2283c53701f1)))) (q (q (q (w 0x14ec07c451b8a72 0x14e629e80f88a6f 0x84a07cc53f01f1 0x162c109453b8b0e) (w 0x13b631884ec8427 0xda293c6230a4d 0x173c29440378c06 0x147e2c1851e8a53)) (q (w 0x150a29ec61b0ba5 0x186c2a6453f8c36 0x140e30e85028a87 0x14ea28dc61d0a35) (w 0x1844282453b8c3a 0x14de30885368a0b 0x151a2a6c6110b11 0x18042f345478c02))) (q (q (w 0xe30080028b07 0x84a29cc6010a71 0x17142d242138c02 0x16262e285c08b0f) (w 0x1632284c5c50a11 0x15dc2a5458b8b8a 0x159e2bb85668a97 0xf1a285c5770a15)) (q (w 0x8241e243c78412 0xf1e1e983c6878b 0xf321e2c3d30789 0x84400845778422) (w 0x169634d80108b1b 0x42100c2010021 0x1c4400845c18e1a 0x173e38c80108b8b))))) (q (q (q (q (w 0x422e9c6810021 0x1c5400845e78e3a 0x180e32180108c03 0x24ba308c2bb1061) (w 0x20441f0461b89ea 0x13340e486588c3b 0x13cc27b86c10d5e 0x1b0c16782eb08fa)) (q (w 0x166c11082ef0bb2 0x24f223ec6b30792 0x11f623e843f0792 0x245a0d5c1ab0d55) (w 0x232c45688030f6e 0x188e04082d48bb3 0x230a318c92108f9 0x87c16a8007045a))) (q (q (w 0x18c41c8801904ce 0x1fec22284230096 0xf242cd847d0796 0x9543b8447d8d66) (w 0x1a6e45687b70c63 0x1aec15286bd0d6a 0xedc36186c109e6 0xbcc25184a105ee)) (q (w 0x11f435983cd08fe 0x11f434d86bc8e1b 0x11344a747718d76 0x1fec48586c08ff7) (w 0xbac1db82a50ee2 0x1acc110870d05da 0xa94318470d8d6a 0x1acc1e6847e8ee3)))) (q (q (q (w 0x1c3427847fb88fa 0xb3c1b888988e1b 0x11f435982210e1a 0x204606d86588e1b) (w 0x2bc418c255067d 0x188e31184809123 0x87c23e86b3079a 0x22423fdc7fb0e1a)) (q (w 0x232a454c7890b7a 0x95444748c39006 0x246e15a83b69217 0xf3410f8939070e) (w 0x24f623e870d0d66 0x119c0b181fd0b99 0x160430984bb07ee 0xeec21d84ed0a2e))) (q (q (w 0xf3449c8387056a 0x11f4386821f0d66 0x24f418386c10912 0xfe43ee493d8ff6) (w 0x257e46e84de929f 0x1b0c2448961869a 0x258e3fd893d093e 0x258c1db82a50d35)) (q (w 0x11f435e86b50d76 0x137a34dc93d11fe 0x4f40ef493d869a 0x2596005807f12c7) (w 0x7d24b3c5170af1 0x259416a49698b02 0x1a6c23d821f12d7 0x25b6386847d0ff6)))))))) (q (q (q (q (q (q (q (w 0x25b435682c51151 0x1a6c23e86bd0d6a 0x2bc02d88868d37 0x18e40c281e30d5a) (w 0x1abc1c38889090e 0x1b0427984fb0d86 0x11f438686b3079a 0x25b60bf84669153)) (q (w 0x1494355496f8986 0x25c623e86b3079a 0xeea4b9c38903d9 0x25c44b989759252) (w 0x1b0c27b86af056a 0x22a638688a9093e 0xcfc4b8c88501a9 0x1ab4057825500b6))) (q (q (w 0xe1c444863903c6 0x13cc27d86c30d5e 0x24a443948898d82 0x25d415a828d12de) (w 0x1b0c27b86af056a 0x22a41628889093e 0x11f435e87fb0d36 0x30234dc6b50e1a)) (q (w 0x121c03e81db019e 0xd0413082810776 0xdcc35983cd04fe 0x25541b9891a819f) (w 0x11f435d80cf058a 0xcaa067c70d0d36 0xad41dd83b701ce 0x87c36084fb0d5e)))) (q (q (q (w 0x33c386869b06e6 0x33c15a8900819f 0x33e386869b06e6 0xa8a34dc7710d79) (w 0x10ec431470d8fd6 0x1fee176887e8ee3 0x21fe24082ef090d 0x16c1df890f0c71)) (q (w 0x18c415182f3054a 0x22b416287b708fe 0x8ac12a87fb0bb2 0xe2445a86768ff7) (w 0x22261c886b5069a 0x3ec360892d0cb1 0x8e41f284bb0d56 0x12240308853046e))) (q (q (w 0x177c23f86310546 0x22b416286130f6e 0x88413685d90a2e 0xf3434986b90ff6) (w 0x1aec11582550d66 0x1af406783910d6a 0x13cc36047fb88fa 0x22a625184a10d86)) (q (w 0x1ab419f87c703a5 0x1b0c35781e311c6 0xbac48e84f309f6 0x614454847f058a) (w 0x1acc1e6822110fe 0x33c1c886b504aa 0x22a63fd847d0d7a 0x1abc15181831269))))) (q (q (q (q (w 0x16ec27b87b708c6 0xa343f088890d86 0x1ad412a84ef0d66 0x8ac23e86bd0722) (w 0x22a415a86bb019e 0x1dc449c49018ff6 0xa8a487c21f095a 0x16c053891b920a)) (q (w 0x3a407086390cee 0x247447f83be923b 0x127c36184f70d5e 0xf3423f890f0d82) (w 0x1ad412a84ef0d66 0x8ac23e86bd0722 0x22a415a86bb019e 0xb523fdc9010ff6))) (q (q (w 0x22a410f87fb12ae 0x22d2067c0cf0722 0x13c23fdc7890b7a 0x240606788a98882) (w 0x2492487c43d08b9 0x8942c2492d8942 0x24d649a829e92ab 0x19da4abc2a50582)) (q (w 0x25be1a683850ff6 0x19da4b9c35f1169 0xefc4b989759022 0x1e24401859d12ae) (w 0x1acc110896f1196 0x24041c886b504aa 0x24da4b7c47d0d7a 0x17bc19f8415058a)))) (q (q (q (w 0x238c21588cb1006 0x25bc36184a31296 0x1ad412a86b30442 0x11f435e89010722) (w 0x252e05781d2926f 0x24dc4b7c3190cb1 0x222249bc6b30442 0xd7c3fd48899186)) (q (w 0x248e1e089228ff7 0x25d2444c8890d79 0xad444483bf0ff6 0x11f435e89371202) (w 0x25d628585d69113 0xadc4bbc0df0775 0xb143c749798712 0x25ee3e581d48f1f))) (q (q (w 0x6144bec2c50905 0x12ac05781d3067e 0x200c0f0897f8d5a 0x95447f88cb0f92) (w 0x134c44487fb0cee 0x11f435e8937043e 0x222607d83f28ff7 0x25ac4c0c4ab0905)) (q (w 0x1aac4bf8331031e 0x134c46587c91006 0x10544b485f692d7 0x640b1842b0782) (w 0x25ac1ff88a708ba 0x240412a87fb0d5e 0x33c3598441056a 0x11f435e8937043e)))))) (q (q (q (q (q (w 0x1fee02d829e8bef 0xa7a453c57903e9 0x25ae02d8905920a 0x9544bfc63911c6) (w 0xa9415b89349307 0x13bc3c4859d0ee2 0x1b0c48086bd04aa 0x17de23e89370bee)) (q (w 0x1e0245bc3ff116d 0x66c3c14935830a 0x1ad41c88900926f 0x43c0d345f78bee) (w 0x13cc49686c0930b 0x261e17883830d86 0x1b04496c3171259 0xb044bf498989e6))) (q (q (w 0x39c4bfc3bf054a 0x1af412a86591162 0x24b436084fb0d5e 0x2624361898708fa) (w 0x33c2fb86b30442 0xe4416788989313 0x8844c389890d6a 0x17dc067847d0d66)) (q (w 0x110445b86c0930f 0x1acc3f086c309e6 0x261c15a80cf08fa 0x100c22e447d8bee) (w 0x33c27986c30876 0x13bc2fb8987056a 0x39c1df48b79202 0x13dc35786590642)))) (q (q (q (w 0xffc22e843b0d86 0x240427788b70d82 0x17dc4c382b5019e 0x122c4b0447d88fa) (w 0x22de21589488bef 0x1666238882b0b31 0x1a6a480c7990679 0x1a6e35d84f1087e)) (q (w 0x1af24c3c42b09b5 0xf0445b49899292 0x20ac30f847109b6 0x16e619d85b90f86) (w 0xd342dbc2cb0b6d 0xdc435a83850cee 0x11f435f86b30442 0xce42de85e08f87))) (q (q (w 0x22de12a822b07c2 0xcea4b3c96703e5 0x2a42da498b910a 0x11be23784de931b) (w 0x257a4c7c18508e9 0xc4418249918916 0x144c06a829b0f32 0x200c19f87890b62)) (q (w 0x1ae4471829b9196 0xa6a4c9c2d90d26 0x20444cac677014e 0xf044218948932f) (w 0x1b0c19886b308e2 0x266646286ba9087 0x6a24cdc803067d 0x8943cc499d830a))))) (q (q (q (q (w 0xf042098988933f 0x137423889570856 0x1e2430f88370b3a 0x122c35985171196) (w 0x11f435f82cb0662 0x1acc4c982208827 0x13bc20949898596 0x1b043e183b9077e)) (q (w 0x1afc36089890d86 0x20dc238441388fa 0x11c449184ba9313 0x8844b784129247) (w 0x36c4ca44138d66 0x1a4c35c89969327 0x1a4c35c8992932b 0x265616589949327))) (q (q (w 0x17f24cbc0a70a65 0xf124d0c4310b16 0xb644ca497592ea 0x11f435f86b30442) (w 0x10542f985ae932b 0x95411583c3060a 0x265420949a38596 0x248435d44138d82)) (q (w 0x88c1158998932b 0x26963c589589333 0x16744ab49a78142 0xd1c12789578f12) (w 0xedc1608639134e 0x104c35a83910f86 0x231e21f88c68827 0x1acc110896f0825)))) (q (q (q (w 0x25be05289588827 0x3a407086390cee 0x5b44b7836c934f 0x146c286855f0b86) (w 0x13740a381b3085a 0x1abc0fa81f309be 0x15e430f8535134e 0x1a4c35c851709da)) (q (w 0x26321b6c48b072a 0xf044cc45c386be 0x133c22d81fe931b 0x8ac3dc49a9838e) (w 0x1f0c4d483be8f73 0x1acc1108413062e 0x13340d881f29353 0x187c41588430912))) (q (q (w 0xb2c28b87df0af2 0x26a4421c6af09a6 0x1afc1c886b509de 0xc5c3e183b908fa) (w 0x26a635982210826 0x26a436184a51091 0x1acc11084130f86 0x1af412a89569353)) (q (w 0xefc1c886b51352 0x104c18b87c30772 0x26224abc6b30442 0x122434d85970596) (w 0x113c35d84c90786 0x1afc1db84f10882 0x1acc110831708fa 0x226422789268d37))))))) (q (q (q (q (q (q (w 0x13c418b83b711ea 0x129443549a98722 0x26b60d8889a9357 0x210a4d7c489099a) (w 0x23d427786c31252 0x88420983171356 0x1afc35a89570d66 0x1f0c34d484388fa)) (q (w 0x23c4275469b8826 0x1a6c35e4957894a 0x1aec1ff80188d37 0x13bc16585d90456) (w 0x1af41e882550d36 0x1ad420986b31086 0x26a234dc47d0d7e 0x1acc11084130f86))) (q (q (w 0x1294275469b8d36 0x6c424484cc8f87 0x8ac1f0484389be 0x29c24585b49353) (w 0xe243f086770d86 0xb2c34d86b3069a 0xcea2dac47d0d7e 0x18b24d8c0a706be)) (q (w 0xa82316c4890916 0x20ac2ce8471131a 0x16c31687df0f12 0xa9415b828b0c72) (w 0x13bc16585b5077e 0x1afc360869b10e6 0x2043be45b588fa 0x256e4ad863890e7)))) (q (q (q (w 0x232c35e88031169 0x122c1af8626931b 0xcea313c67709a6 0x232c14d880306b2) (w 0x204433b829b814e 0x1a4c35c82cb1367 0x16d423e86bf0d82 0x22f419c45b58d6a)) (q (w 0x26d61fb845c917b 0x1a6c2fb82b50775 0x1dfa4dbc47d0d7e 0x122c21b845d07ee) (w 0x8ac49186ba8eff 0x1f7c2ec882b0c2a 0xb2c3bf86bd04aa 0x1acc4db84ef0752))) (q (q (w 0x1afc24583070d36 0xc12491c6c108fa 0x1f7c27787e51332 0x10e414583d10776) (w 0x1a6c1c3847d0d66 0x214423e86bf0596 0x1a6c1c3847d043e 0xc1c35a89230d86)) (q (w 0x46403849238b6a 0xa4c135804500ea 0xa0c211499980a6 0x117c0b181f4936f) (w 0xabc4cc86389373 0x110435d8631054a 0x19dc0f386af1372 0x1af435a834d06aa))))) (q (q (q (q (w 0x13b42c0888b0876 0xc12318c7890b3a 0xb142c583c70452 0x141c23f80f90a7a) (w 0x1abc09383c10366 0x1ab40f38419082a 0x254447286770856 0x1ac435c835106aa)) (q (w 0xfea4ccc6bf0d26 0x11fc2f283cd07b6 0x8e415382c50a76 0x128c4cc83990672) (w 0xfdc318822105b2 0x200c2f787b30976 0x1e2425f87e50c2a 0x1af412a87df1196))) (q (q (w 0x1ad435886b90d66 0x4ec21246318d7e 0x26664a8847911ca 0x1652447c24f111d) (w 0x11e435d8863054a 0xf2436083c10796 0x223a2cac43f0b36 0x252421182631332)) (q (w 0x166c21f82c50b2a 0x1b0435986310792 0xc12131c6bf0d6a 0xf0423f82c512aa) (w 0x1ab420c8415025a 0xb9c4a888e50856 0x1a4c35886b906a2 0x10ca318c2550912)))) (q (q (q (w 0x106c447c4150286 0x11fc2a683c10bf6 0xb1416382ab054e 0x1ecc31883390732) (w 0x1e243f288030bde 0x1ae412a87df1196 0x2522318c4890d62 0x10fc2ca8849136e)) (q (w 0x122431886bd0792 0x1b0c35a86b304c6 0x1ecc1d042638d7e 0x117415289b90afe) (w 0x10ec0f386af0806 0x16561aa86770882 0x11d40d881850c51 0xcfc019850a8c53))) (q (q (w 0x163c4ccc2550832 0xc1419c822506a2 0x232c3f288030bde 0x1af416c82550fbe) (w 0x10ac21d84350442 0x1a4c35886b90d66 0x12fc0d888e6936f 0x2544428862d05f6)) (q (w 0xb2c4db8469069a 0xe62316c6b70d82 0x1ecc1828339052a 0x232c3c487e51006) (w 0xb2c31688e78fbe 0xbc2c2462d8d6e 0x88c14e82a30556 0x11ac25d83f707da)))))) (q (q (q (q (q (w 0x1aec22088e3067e 0x10ac20a84190786 0x95434986b10d72 0x1acc234841107a2) (w 0x12ea235c4350d7a 0x18b436143fb87f6 0x18b635a86b704c6 0x26de0b181830b99)) (q (w 0x18b635b88230c59 0x23a24dcc50d0bfd 0x87c19249bb8212 0x21e61788878937b) (w 0xc1c4dfc88b0d6d 0x17bc23549c18c5a 0x232c2ce85bd0c2a 0x2142235c7890fbe))) (q (q (w 0x11a423589c390f2 0x98a235c3070d82 0xd441a7846b060e 0x1adc31689c1069a) (w 0x23b2131c6c30d6a 0xb2c238446b8916 0x23b624584de8c5b 0xfb22fdc5fb0861)) (q (w 0x208c44549c18802 0x271e10e8850938b 0x10ac21a89990d79 0x19624ccc6930d62) (w 0xe84157863901ae 0x163c4cc89c704c6 0x17bc1658305044a 0x232c2d885bd0f66)))) (q (q (q (w 0xe5435886b90f12 0xd441a684690662 0x1b0c1aa8677069e 0x98e41189c506a6) (w 0x2666120823d08b9 0x271e231824508bd 0x58c0c181f70d5d 0x1dae222876a9393)) (q (w 0x1b0a4e5c18308c9 0xb7c11084db0876 0xb7e21586b305b2 0xa8a26dc3cb1271) (w 0x1e6427f833d005a 0x1ecc1cc82a70fea 0x232c3c488030b3a 0x1aec11588e7058e))) (q (q (w 0x27361e58422805b 0x58c3b149cf888a 0x5040c581d093a3 0x7cc0fa81b301f2) (w 0x1abc27685810a2a 0x1a4c47281e70d5a 0xd4c36183550cee 0x84c2b1858b04c6)) (q (w 0x1ac435c86c1062a 0x274e4e2834f06a2 0x127626081a10939 0x12ea4eac10907e5) (w 0x18c4469449d893a 0xf1c2ea858b045e 0x1af412a84150782 0x1ac435c842b086a))))) (q (q (q (q (w 0xd4c361834f06a2 0x274c35d84410d7e 0x1f7c30a8263138a 0x2752318c8cb0bde) (w 0x88420186ab1332 0x1acc31889510946 0xd4c36186bf0b2a 0x27144e986bb0882)) (q (w 0x23944ae426384c6 0xa8c1558853005e 0xc141998335053a 0x1e2428a87e50b3a) (w 0x98c11584ed0fbe 0x27141a886930d72 0x184151426393a6 0xa9c2c7850b04b2))) (q (q (w 0x10d435e83a10556 0xcce34986b10d72 0x84c1fc80fd07c9 0x217c35886b90a8e) (w 0xb3424584dc866b 0x1b0c1b283350b46 0x232c3f8842b0666 0xb743c487b30b3a)) (q (w 0x8ac3ef87e5060a 0x9d4138829c8667 0x13bc21f88988a8f 0x117c0c082c28b2b) (w 0x87410f859508ba 0x122425d83f710a2 0x165636086b309d6 0x1af41e180fd07cd)))) (q (q (q (w 0x8ac1528863087e 0xa74018850a81fb 0x8ac07e86318542 0x163c2a286b10d26) (w 0x122c25d83f90a76 0xb3423485950d86 0xccc2a383350b46 0x167418282c505ba)) (q (w 0x1e243f2885f0c2a 0x1ac435c822b0fbe 0x98c35a83950d82 0x119207ec823069a) (w 0x18e422089b70806 0xa9427685810d76 0x136c3c7876a84c7 0x86c10e8401121e))) (q (q (w 0xb3418243338882 0x3f41578262866b 0xb3431885a681fb 0x10043b54263860a) (w 0x3f41d042cd8792 0x3f63c487b31046 0xa5416684150d79 0x16841e383350446)) (q (w 0xaac2c587f50baa 0x10ac35d86b10d72 0xaac2c542cd8d7e 0x216419a44db81f2) (w 0x884167859a8b2b 0x16fc1b745a38d66 0x97c211454d8a9a 0x60c0ff45a7886e))))))))) (q (q (q (q (q (q (q (q (w 0xa74018825c8b7f 0x10fc3d0478f8542 0x9ec13884148f43 0x3f607e888a90b3) (w 0x3f2469c5c909bd 0x9041f740fd9046 0x26d41f0424187ea 0x254603085849047)) (q (w 0xf2c4e682831291 0x65e0cb81de8507 0x257612182490f41 0x26d61a3807f05ad) (w 0x87c1b9825f1266 0x17dc36049338722 0x26de18f86588bef 0x1acc43789c5876e))) (q (q (w 0x3f435b8391139b 0x104c2fb89d3843a 0x1afc07e86b71266 0xc1c3bf45f78d86) (w 0x1b0421f82b50b6a 0x1dfe07e86b70d36 0x3f435b88111245 0x275e43783ba93ab)) (q (w 0x1adc408887713a9 0x1e6419f49d581fa 0x16e41ab88cb1006 0x248c10d822f015e) (w 0x1ae435989d509de 0x170c33b88110d26 0x1ad416586c30916 0x258436080fd0d6e)))) (q (q (q (w 0x1b0c35f848b0bee 0x18a441a45b98d82 0xedc1b683070592 0x1acc10f82b513ae) (w 0x185441586c10916 0x1adc1c883310fbe 0x274c209436d81fa 0x1adc35e86bf06da)) (q (w 0x1afc245893d01fa 0xdb646587f10d82 0x1ad4209c2cb1121 0x1af4465880306da) (w 0x1ab436186bf0b72 0x3f44e686b686db 0xe4423e85b9843a 0x17322e1c0fd0d6e))) (q (q (w 0x9240b183bd134e 0x1384215845d138e 0x232c2c085350fe2 0x21bc1c8843f09da) (w 0x17de23e821d0d66 0x10b424b84950fb9 0x1fc427084df085e 0x1ae42fb86bd1196)) (q (w 0x8bc36086930d62 0xdb42e1834d08fa 0x1ab436180fd0d6e 0x9040878464892b) (w 0x125e21f83cb0802 0x19dc357835f0291 0x1ae41df8811134e 0x1adc36086930d62))))) (q (q (q (q (w 0x214a0a4c0af01fa 0xcec2e1c25104ae 0x5241a685f7867a 0x145c29a8803136e) (w 0x1ae405784ed1196 0x8bc35686c30d26 0x1acc43784950d6a 0x1adc1b6847d043a)) (q (w 0x24cc3bf414981fa 0x3f435b869b0d7e 0x1374215846686db 0xfdc357887b02c6) (w 0xc1c19584bb01ce 0x122c35989d7076e 0x1a6c15a821f0d82 0x232c3f887df0c2a))) (q (q (w 0x1ad4165890a892b 0x1af424a834d06e6 0x3f435b869b06da 0xaec4e2436d8d7e) (w 0x122c49e89d2892b 0x1b0c1b686c10d7e 0x16e2314c8cb0fe2 0x1ad4165890b069a)) (q (w 0xdb447a86bd0c52 0x16d21b6c6bf0d86 0x18a61c889230756 0x1adc36088110c4d) (w 0xefa313c2cb01fa 0xaec4db862712c2 0xdb41c886b50c52 0x1b0c36086bf0916)))) (q (q (q (w 0x24321b6c0fd0d6e 0xb143ef86bb0fca 0x23d448788990882 0x1acc1db83070492) (w 0x189e23e82bb0436 0x24e43bfc2c50609 0xccc35d83cd0456 0xcce10e86b3060e)) (q (w 0x226c3eec4b709bd 0xc1432c80e70d5e 0xf341158939058a 0xccc1de88a90d76) (w 0x232c2c087e50fe2 0xd3447a84ed0fbe 0x1b0c36086b30c4e 0xdb423e82bb043a))) (q (q (w 0x11f2313c0fd0d6e 0x125607e86b7092a 0xe3c19988110779 0x23d43ef87e5092a) (w 0xaec10e821b0c4e 0x3f435b836d08fa 0x19dc1af88928667 0x24a4357865901b6)) (q (w 0x125634986b10d72 0x1aac162818f1301 0x1e6419c4627860a 0x12cc4c3845c9023) (w 0x24e41e083e107ee 0x189c1858811058a 0x26dc24a83bf069a 0x1f9442f88030fe2)))))) (q (q (q (q (q (w 0x8ac3ef88cb0a2e 0x1b0434986b90d76 0x8bc10e81490d86 0x13bc1b6847d0576) (w 0x1adc19983910d6a 0x125c487414981fa 0xccc27781490802 0xdb423e821b0576)) (q (w 0x25920a4c0fd0d6e 0xdb616b83338102 0x1aea24ac9b708f9 0x95411586bd0ed6) (w 0x18e402d829f0542 0xa9415e8245047a 0xaec15a869a892f 0x100448744b3876e))) (q (q (w 0xd1a313c21b0882 0x87c4284811849e 0x21dc1dd869b0516 0x224e4ae87bc906b) (w 0xdd433b85b70d69 0x52441a834d0716 0x16de35f80fd0d6e 0xa1441ac9b50681)) (q (w 0x87c0a488511247 0x29c4c58958927b 0x39433b83590c72 0xcac16580db1326) (w 0x1adc34d821f0d82 0x10ec428432b81fa 0x1ad419585b492c3 0x3f435b869b127a)))) (q (q (q (w 0xd1a195c5b70d7e 0xb5c005807f04d2 0x16e419545b59132 0x252420083ce8657) (w 0x16de21a843f0f42 0x1a4c35c82cb0535 0xdd433b86b50d82 0x1adc0a4832b0716)) (q (w 0xfb2195c6bf01fa 0x8ac1df86bb0492 0x242c2ec834d0446 0x16dc35e83d104aa) (w 0x86c27786b30576 0x1ad416581490c52 0x3f435b832b0722 0x1ad416589b30d7e))) (q (q (w 0x1ae435f832b0722 0x3f435b86c10d26 0xd34449898c8657 0xdd435a838b0cee) (w 0x1adc195847d10ee 0x69a2dcc14901fa 0x10043d041a7831e 0x170e2e1833c8c53)) (q (w 0xe2c33b80a70bed 0x125c23e45f7869a 0x1adc24a832a892f 0x17dc1df449581fa) (w 0x200c3db8497092a 0x1a4c35c88cb115a 0xcac23e822f0292 0x1adc2dc83910d6a))))) (q (q (q (q (w 0x256c33b449581fa 0x144c32c80db01ca 0xe4435a84950f12 0x12ca24ac0fd0d6e) (w 0xcac23e8495136e 0x1aba24ac0fd0d6e 0x29c2e144979252 0x1ae446588030536)) (q (w 0xd3411786c10d26 0xdd435a838b0cee 0x1adc195847d092a 0xe7a07ec14901fa) (w 0xdec110414986d2 0x153c098429b86fe 0x58c2e6432b8a6e 0x88420489c71146))) (q (q (w 0x212421184a504be 0x12563598435087e 0x211a2a7c43b09d5 0xd141a382c5049e) (w 0x170e0cc81ae8b73 0x6c42fbc3070999 0x119a423c1f31116 0x133c27181b11392)) (q (w 0x6c40fb48938992 0x18e42048892927b 0x222c15282af060e 0x1ecc07e834d073e) (w 0x224e27685810f12 0x25424adc11708bd 0xa8c16482ab054e 0x25961158305053a)))) (q (q (q (w 0x133a4c0c3070741 0x26361ff898b9212 0xe661b083090731 0x624c6c98d01f9) (w 0x24f211fc3ed047e 0xc6c110493d8b02 0x12a426549938646 0x22ac32c86ab0386)) (q (w 0x16042e648ab87fe 0x263445580fc8b9b 0x269e0e481fe9157 0x2594151830912a1) (w 0x254615382ab0456 0xd4285859304b9 0xa9c4a8829701aa 0x104434986b10d72))) (q (q (w 0x1e3c1b2839e92cb 0xa8403085050b22 0x104434986b112ca 0x1edc28987b30456) (w 0x1f7c45687890fca 0x1adc35f88ab0d76 0xbdc43348ab8d86 0xbc4144875c92cb)) (q (w 0x87420488668ebb 0x26d621b845c9367 0x117c4dbc117099d 0x111421a83ff138b) (w 0x27360e584ce9393 0x17424e4c9c901f9 0xa941d088a30b9a 0xffc22f845d02c6))))))) (q (q (q (q (q (q (w 0x17361838445086a 0x12524e4c0fd1392 0x3f435a84ed0b02 0x274e0e484ce892b) (w 0x1adc4e483cf0929 0x224c3f644959156 0x1ad435988ab092a 0xffc11f44958d6e)) (q (w 0x24ea455c4411127 0x110448f49c98456 0x16744a8829c93ab 0x262a4a8c22b0b62) (w 0x3f411583e107ee 0x1aec1e187df10be 0x125435e86bf131a 0x3f435988aa931b))) (q (q (w 0xf9c12c85489157 0x1ac435c822b12a2 0x1f7c42f83c30d26 0x263445586bb0f12) (w 0x1acc1e886b70d7e 0x22fa24ac4950d7a 0x93c41a454984be 0x8ac34d829d043a)) (q (w 0x12ca455c3911266 0x22fe24a86b50722 0x1e3c030850b0b25 0x1a6a3c7c22b0542) (w 0x1ad445f83731366 0x265245fc0fd092a 0xa943c4859d1156 0xe4445f8375076e)))) (q (q (q (w 0x20d2455c4950d6a 0xedc10f89338502 0x1ad41c888bf06ea 0x20ac2384951892a) (w 0x8742da498d8fbe 0xdd445589510d36 0x12541c886b3117e 0x125407e88ff0d6a)) (q (w 0x12244c3895a892b 0x1b0c1ff8925099e 0x22fe0c681ae9157 0x23d427788dd1155) (w 0x125435b86c306a6 0x15d44a448ab81fa 0x187c19886b3043e 0x7da2bac4950a2e))) (q (q (w 0x58c0c186af1086 0x15d4110843708c6 0x15e415283530d66 0xabc31c85170c3e) (w 0x26cc24a80fd125e 0x23d427788ab079e 0x7de35b86c301fa 0x122423883c1123d)) (q (w 0x210e4b386ae8aeb 0x22ae26781b1038e 0x10d421f840b1389 0x7de0fb80fd11bb) (w 0x1a6c10f840b10cd 0x247e07e81f71366 0x24be10e821f0d35 0x1f8421c857509d5))))) (q (q (q (q (w 0x1a6e22286b30d36 0x1a6c20285750991 0x7dc22287df1056 0x1afc165891f01fa) (w 0x6140d541f7892a 0x3ec24484c508ea 0xfdc1f282cb10d6 0x1f7c42f882b1316)) (q (w 0x12540fb86bb0456 0x1e820d5c0fd0d7e 0x101c07e41f790de 0x1ab4096850a8aeb) (w 0xd441a788e50b1e 0x106c34986b10d72 0x1544057812e8d37 0x1a6c19e80330a12))) (q (q (w 0x106c20a82270286 0x15d435d83c307c2 0x232c2de885f0bde 0x1a4c35887890fbe) (w 0x6ac35e82550d7e 0x4be1fb86b7092a 0x4be09788ab01f9 0x24bc07e83ff10cd)) (q (w 0xfdc433469b825e 0x1f7c42f822b07c2 0x1afc34d86bb0786 0x24bc07e81ab0d7a) (w 0x238c19f412f825e 0x1af412a86bf0596 0x16f409784950356 0xc1c4a1412f8f12)))) (q (q (q (w 0x3f20d5c495025e 0x6ac361812f0b9a 0x4bc220823e8357 0x248435983d10aea) (w 0x6ac1e8823e8b9b 0x1acc2ba85cd09de 0x24320d5c6b7025e 0x1e242d885758596)) (q (w 0xc1c0d586bb0b9b 0x6ae09786bf092a 0x125618389430d6d 0x6aa34dc86f1369) (w 0x4be09780fd11fe 0x8fa0d5c82b0fbd 0x219e35983cb088a 0x121a2bdc57b09bd))) (q (q (w 0xa0c49548e385a2 0x1acc22284050792 0x247e3f6892a91cb 0x189a490c6b30792) (w 0xa2411049498486 0x219c117802c8513 0x1a4c35886b90b36 0x1adc47382c5025e)) (q (w 0x10fc211402d860e 0x16bc2ef83e10782 0x273c35d822b060a 0xf242d182c504be) (w 0x11fa1e4c6b50b36 0x1aec1e6822b0efe 0xf243c485b107fe 0x1acc1fb82490986)))))) (q (q (q (q (q (w 0x4bc24a830701fa 0x166c19186588793 0x18bc1838305058a 0x3f443386bb0456) (w 0xc122d1c3c9025e 0x10541b0829505be 0xa9c22e842b059a 0x8fc1e08981054a)) (q (w 0x1acc35d84411292 0x1af4361830708d2 0x98e1cc8262852b 0xa9c4df83610b29) (w 0xa5411582630556 0x187c2ce85b10bde 0x145c3c488cb0b8e 0x1b0c24a83c90b46))) (q (q (w 0x11a434986b10d72 0x98e18386b7025e 0x16bc1e085df07c1 0x8ac04083050902) (w 0x1aec16282eb05aa 0xfdc12488e50b36 0x212214ac49f060e 0x127c14a802d069a)) (q (w 0xcc4097826301fa 0xa5648484ca805b 0xb435a89210492 0x4bc13180fd093e) (w 0x127c1ff8294805b 0xa5607e812f04c6 0x8ac23f82c51229 0xb414a86bb079a)))) (q (q (q (w 0x1acc1838263093e 0x3f2016c0fd025e 0x3f401688ab0816 0x98e08b8464805b) (w 0x10ec4954295887e 0xb3616787ed0442 0x11fa16fc49f10d5 0xf841e083998c46)) (q (w 0xf263ef885f0456 0x145c2bc889b1199 0xc7426681b10d86 0x3f4097802d08fa) (w 0x1254244895e892b 0xa5448744958d86 0x102425984cf09de 0x86c49786b310de))) (q (q (w 0x12541a6847d063a 0xa5607e802d025e 0x13340d889291085 0x127c2648245077a) (w 0x3f4097847d063a 0xf2224ac295005a 0x1aec1fb892f0722 0xa5424f84c9080a)) (q (w 0x4bc016847d063a 0x157a016c49501fa 0x88207ec16d0a36 0x1f0c110412f894a) (w 0x28c28542958fda 0xd1a24ac0d50793 0x10e442844b38536 0x28406a45958442))))) (q (q (q (q (w 0x162c307849a8b37 0x168e250847e8937 0x10d44ae88790441 0x18be10d89bc8c47) (w 0xc92230c42b08c1 0x100c451477f8492 0x210e2b181888f87 0x2582433c30f0741)) (q (w 0x101c4e648ab843e 0x23961658304919b 0x7523b3c48b0ecd 0x1f842ca47c78f8e) (w 0x6242b3858e8b2b 0x1192484c19d11cf 0x1abc205891582fe 0x248627c86c109fa))) (q (q (w 0x8840e382f30995 0x90c20588a30876 0x1b0427e86af0d66 0x248427a86c309f2) (w 0x71c27284d09243 0x1abc490840b1146 0x1b0c27c86c109fa 0x132a268c6b709ea)) (q (w 0x24be0e3892189ca 0x2526275875d0991 0xd5419e87c50735 0x78c33b86ad0152) (w 0x13f4357830703ce 0x1f1615284f50d86 0x1f144a8c1c7099d 0x102c0bf892f08ce)))) (q (q (q (w 0x134421f86bd04aa 0x13d435786c10d86 0x1ad435b84fd09f2 0x89c40189008f8b) (w 0x29c4ac89450a5a 0x1ae4070867706be 0xb427b86af0d26 0xeec18e87e0844f)) (q (w 0x16742fa4693877a 0x135426b88bc8d73 0x1afc16589a30786 0x1b04183831d08fa) (w 0x25ca26ac25509e6 0x16c26bc0a712e2 0x3a407086390cee 0x1aec35e84d5077a))) (q (q (w 0x13dc3578441087e 0x26242d544d5805a 0xeec115891c9203 0xb436084fb0d5e) (w 0x22dc25788bc923b 0x256e12a83c30596 0x1afc1cc84e312d9 0xe0c3f0824912b6)) (q (w 0xf3412a891d069a 0x110421f86bb0d7a 0x23fc36084fb0d5e 0x13c426a86c30d66) (w 0xf3635a802d0f8a 0x1afc1e182cb1179 0x132412a8489093e 0x10fc20486bb0d7a)))))))) (q (q (q (q (q (q (q (w 0x1acc3f0834d0882 0x135436183cd076e 0x1ad401687c509e2 0x29c4b888b4917b) (w 0x18e435e805b123b 0x1abc074843f12b7 0x19dc45e86c109f6 0xef41db834d0716)) (q (w 0x1ad426a86c3079a 0xf36278802d0f8a 0x132417b82270771 0x1aec16c83170c72) (w 0x110443782c1089e 0xb435984f30d82 0x260c35e4227854a 0x89c361843f0582))) (q (q (w 0x1f1427883cd054a 0x1172113c6b5005a 0x119a1e6c221051a 0x1abc205817f125e) (w 0x1b0c27c86c109fa 0xbac44c44d589ea 0x1f1621d84350442 0xa5443c892b1265)) (q (w 0x1354121875d0f8a 0x13e427a86c10d86 0x22f6113802d0d66 0x258627988ff0d81) (w 0x25b645e88ff0d6d 0x1acc23e87c51385 0x13ec24b47c586ea 0xeec4b686c112e3)))) (q (q (q (w 0x1adc4b086c306ea 0x25b6113802d117a 0x1f1443283171265 0xdd44b6824308fa) (w 0x22f435b89610d86 0x1f16113802d0d66 0xdd436184f7092d 0x135435b83b7077a)) (q (w 0x125e3e28227005a 0xdc426ac9290771 0x13dc35b86af10de 0xb435986c309ea) (w 0x22f624b87c5044e 0x1abc499c40b12a1 0x1adc01687c509fa 0x1294478829492c3))) (q (q (w 0x258443782b50576 0x1f1411386b3117a 0xdd426a4497892e 0x1f1411384f30d86) (w 0x13e435b84fb0d5e 0x89e01684970d82 0x10ec27584c308b9 0x13bc47f84d0892f)) (q (w 0x7fa26ac227005a 0x270c22b87c5823a 0x1abc48a824908fa 0x1b0427984fb0d86) (w 0xe8c1d583a909aa 0x89c277802d09a2 0x115e49788a28757 0xefc22d89a70cb1))))) (q (q (q (q (w 0x13dc35783ab1252 0x134601684f50d6e 0x71c26682f70951 0xffc20484d1019e) (w 0x13dc35b86af12a2 0xeac01686c309ea 0x115e205845689a3 0x17842ce85bd122d)) (q (w 0x1af412a83c307c2 0x8ac35f88dd0596 0xffc20486bb019e 0x1adc1c886b507ee) (w 0x134422b86af09fa 0x89c01684ef0756 0x12944378262819f 0x33c26ac4c9099e))) (q (q (w 0x115c35784fd0d6e 0x13bc01686b309a2 0x1f12067c3ab044e 0x1ada22bc3bf08b6) (w 0x33c36084f912e2 0x10343f044d1805a 0xeac35984d108ae 0x13cc36184f90d6e)) (q (w 0x33c36084fb0d5e 0xeac4bf4457805a 0x228c46786bd04aa 0x13cc36184ef08ae) (w 0xe4435a84fb0d5e 0x33c36084f90d6e 0x24521d5c227005a 0x1abc27783ab075a)))) (q (q (q (w 0x1b0427c86b709f6 0x115c113802d019e 0x272c4ad86768757 0xd341d2838b0f42) (w 0xe4435a84570756 0x13ec35b86c30d5e 0x33c36084f909e6 0xb6016822709de)) (q (w 0x132c067c2f30951 0xeae1b488d2844f 0x19e222bc3cb1189 0xd4c1aa86db03ca) (w 0x9e4172819e89a3 0x67e06580c9028a 0xcf2172c12302b9 0xabc1cf45e184aa))) (q (q (w 0x19de055850a8cb3 0x137a359c1b303e5 0x141a35dc1f30342 0x2b428446bd82ca) (w 0xe241c282208d87 0x22f613b84328f8b 0x18ea467c16501f1 0xbac23f48dd855e)) (q (w 0x19c0af48f185e6 0x24560bd815c91ff 0xd0248bc3cb11e1 0x2192494c34700fe) (w 0x57a34dc3170d36 0x95420d492f82f6 0x8ac386857492a3 0xca410e832c8e1b)))))) (q (q (q (q (q (w 0xcb60e281fe8653 0x13f43c4495b82fa 0x8fc124822092c3 0xf2c222891712db) (w 0x1fa40c988e2922f 0x4140ad41938d96 0x25fe05380d492e3 0xd12411c5df1045)) (q (w 0x3ec0ab49818fda 0x25964b284c89307 0x260a2edc5db08e1 0xa0416149878ab6) (w 0xd1c17682889313 0x65424342898696 0x265621784dc9317 0x7424dac10d0359))) (q (q (w 0x4ec21445558aaa 0x4440cc81a8937b 0x156c0a949bf8b86 0x2716127841a82a7) (w 0x12a24dec43f1379 0x15540ac49cb89ce 0x273e26184ea939b 0x7d24ecc83708ed)) (q (w 0xbb41a349db82d2 0x18124a0c94105ae 0xbb416b460581f6 0x277e1ff83ee93bb) (w 0x241a459c2a51165 0x216c26449079042 0x278e1e1847293c3 0x7ba4f2c22b0541)))) (q (q (q (w 0x1bd24f3c0d103fe 0x29434249e99286 0x27b608b84ca93d7 0x13b24f7c53501a9) (w 0x21fc255485590aa 0x110c0ad44ab8902 0x906120822c93e3 0xfba4f9c22b0df5)) (q (w 0x9fc13449f58796 0xc3c48649f78696 0x27ee22384f093f3 0x27f61a983550d21) (w 0x11924ffc21f0585 0x10d422f4a0190de 0x281612a829c9407 0x22e2503c255053d))) (q (q (w 0xda439748b986a6 0x19424fec9fd0d06 0x11042bb4a09855e 0xf0c3694a0b887e) (w 0x1e1e2238786941b 0x25f2507c1370851 0x8741c7497d8912 0x27f44124a118436)) (q (w 0x27f60e381fe904b 0x882081c10311fd 0x132a47fc2b7057a 0xbcc3fb4a13822a) (w 0x27fa3fbca130952 0x10c09f49ff843a 0x66c0c44a1382be 0xffc220845e942b))))) (q (q (q (q (w 0x28661c88898942f 0xeda024c0490181 0xa943bb40c190de 0x3042778a009437) (w 0x287e15f8220943b 0xd123f1c1230fc5 0x176c1f04a218176 0x288e09484168bb7)) (q (w 0x201c39d84f90eb1 0x21f43e786f6900f 0xf0c3bc88ac8f9f 0x21f60de84ce8ef3) (w 0x2896338830f0ccd 0x56a513c1b903fd 0x1ef2021c15f0086 0x241a514c21b1162))) (q (q (w 0x133c41784cb05e6 0x20be205882e920f 0x13c2515c1050aed 0xddc3d14a2d8892) (w 0x163c02f850a945f 0xf4610883d09463 0x169a17bc2f71395 0x11044a945a7887e)) (q (w 0x256e071895a92a7 0x251a3e1c4410f85 0x13dc0fa49478946 0x2036220880c9397) (w 0x25c2476c4f311d9 0x10fc50149718892 0x1ace27986b29407 0x126a44cc5571131)))) (q (q (q (w 0x83c166449b87b2 0x1a6e21f869a859b 0x1dca144c8570511 0x13dc2bd477389e6) (w 0x16de10a85b68af7 0xeaa35dc4f70d75 0x3bc41943ab89ea 0x253e1ea894e9467)) (q (w 0x99a2dac5570b69 0x99e21184250096 0x16da141c4450505 0x111422b45b78436) (w 0x28d627b885488af 0x8ac157805d0541 0x1ab645d86ac946f 0xd1251cc10b0b85))) (q (q (w 0x23bc1164a3b869a 0xf8a3b5c76b0796 0xabc32948ef8786 0x28fe1578634947b) (w 0x3ec520ca1302b5 0x2916115874c9487 0x6d2523c07f090d 0x4ea2b5c51b0ad6)) (q (w 0x292621284230096 0x132a525c10f0359 0x9041fa4a4d87fe 0xfd61c883468483) (w 0x117a527c29100a9 0x63c255441d883a 0x294e1da846694a3 0x1b6252ac2b508cd))))))) (q (q (q (q (q (q (w 0x4241e74a578916 0x2456221891494b3 0x6a2027c04f0199 0x90c2674a5b831e) (w 0xb2c45b4245848a 0x28ee1628a3a916f 0x264252ec1090359 0x25f426f499189e6)) (q (w 0x145c2de861f0676 0x1eb4476497d8f12 0x89c43e47ad873a 0xf9a530c40b14bf) (w 0x33c2674a638456 0x39c0ff4a658996 0x6ac23a4a67838a 0x29ae08081ac94d3))) (q (q (w 0x1e2c3ca4a6d837e 0xb0a538c05b14df 0x29ce22f84650876 0x1e5453ac0a50d05) (w 0x17c42394a7781aa 0x1a2a2f8c3c31446 0x7440e98129014a 0x29e653b852d0f92)) (q (w 0x954376870d0dd1 0x29e453dc6eb0dc6 0x18c1698083030a 0xae4075808f0186) (w 0x914494802d0442 0x21bc2d684ef0886 0xc1c45187c308ce 0x139c272849f094a)))) (q (q (q (w 0x78c00784cb099e 0x102c4fe8a0303ce 0x127c265408382fe 0x1d1c51b8734811f) (w 0x1edc0ac81290c9a 0x29ec53b85310a22 0xc1c50187c3011e 0x78c221802d00c6)) (q (w 0x133c049812101f6 0x3ac26584e51146 0x102c0bf89fd03ce 0x1774277884a8127) (w 0x262416182170126 0x13944518467048a 0x102c04780830996 0x4a4427409382fe))) (q (q (w 0x1cac1e187268187 0x17b40ea841b0152 0x3ae2e885c70a2a 0x3ae07583550735) (w 0x882169c2550e45 0x119c122839b8572 0x102c0bf84e5094a 0x280c38a84cb0b5b)) (q (w 0x17760bf840b0126 0x3aa2f6c0af14e9 0xb412a83070252 0x1f6c2e987d9099e) (w 0x110c15288990fa6 0x83c006821709de 0x228c3e184670012 0x23cc27384e50b5a))))) (q (q (q (q (w 0x79c0f180930bba 0x23c041817f1406 0x139452940838816 0x27f404184cb099e) (w 0x2112041c17f0816 0x71c0414093887e 0x1b1409486d48107 0x1f641aa87d281d7)) (q (w 0x13e43bb45ad8ba6 0x1f0e50386d48bbb 0x1e360aa878d0f29 0x1e322b8c57103a9) (w 0x54c276478d80b2 0x211622083ee82a7 0x212e37b89db0c8d 0x8ac427c0630545))) (q (q (w 0x24a602f85089147 0x17da218c27b0861 0x17de26f839d0912 0xa7c11582550e8d) (w 0x1e5c36a49db8542 0x83c10c893894a7 0x63c2414a758422 0x1f1e3e3833c8907)) (q (w 0x29e6057805901a9 0x162a3c6c1290f19 0xd842c74a7d86c2 0x9942144a7f86ca) (w 0xc5618a88d49503 0x6246ac36514f9 0xb5a53ec3ed047a 0xb444264a838116)))) (q (q (q (w 0x271609189c4909b 0x105a09ac0650269 0x1f744454a858be6 0x29fc3eec5170c3e) (w 0x1acc0f983150a1a 0x1e6a543c5170b8e 0x2a1a3cdc5170fba 0xd1a3eec5170af2)) (q (w 0x13fa4e2c1df138a 0x58c43d4a878156 0x2a2e19084cc9513 0x23fa29bc5370bf5) (w 0x22c41de83b9070a 0x21fc16a45fb92f2 0xabc3124a8d890e 0xb9602b82e4951f))) (q (q (w 0x25c2548c44309e1 0x19dc2c74a139426 0xba411b85849527 0xe7c26f82790056) (w 0x32c06480d5073a 0x14a428987b30c3e 0xda40e985730ada 0x280a015c4f5014a)) (q (w 0x6c44b340c98806 0x9e627e87628197 0x1fb2174c8851169 0x13f44b3456d938e) (w 0x2a5e14588b0952b 0x133a54cc43b10c9 0x72c21d840b1326 0x2a761c883449537)))))) (q (q (q (w 0x23fa54fc4091401 0x2a861dc83bb0632 0x211e2768581108d 0xf8c1f3823507f9) (w 0x2084146822087c7 0xd4c26f4aa388c6 0x21560948854954b 0xeec1de838910c9)) (q (w 0x2aa629e83c4954f 0x247a555c2c10779 0x10e619189930872 0xcfa556c0810329) (w 0x10fc2314aaf8062 0x11ca559c4351563 0xb044bb41ab8356 0x2a8e1788aa292ef))) (q (q (w 0xeec1dc8a971385 0x1f841dc4a9786ea 0x9061e58240956b 0x118a55bc8d5119d) (w 0xae450f4ab982f6 0x260e4c181ac943f 0x1db60fa85790eda 0x74255dc12903a1)) (q (w 0x24c44234abd926e 0x18c3b6484789fa 0x187c423493189fa 0x26e421948478a2e) (w 0x9cc2ff84329373 0x17fe511841b0a1a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220456510832650),(12,8781695141208057774274),(18,954875284208885897),(21,309515236545801054768156917789),(22,1425454),(27,128451098641342737766514699),(30,6494024117452704669832),(33,1071953480082833547),(36,914332989407846546),(39,5760867891106229318638368031113226),(61,116560246309013),(65,16980582593),(71,1139547611231748280),(73,139103993348266),(96,8302034753247350784194),(97,3984978645767281827866),(98,107214867234971),(100,139103993389232),(101,12416188481),(103,138554908754137),(117,1053944579600277547),(124,1819509228529090594),(126,30225064172451068622684176),(127,19730841639),(129,1071953480082661511),(146,3948053628023954858027),(151,9335174032308114620610),(152,10994736874783114616842),(153,10994736881380184383498),(154,8781492448984833335435),(164,12987084357369814712349),(169,576487143736950822),(196,168229171789875),(197,168232929886259),(201,73450582456301174027010182),(203,8929066404872709161106),(207,3166841946426044148032764345832170247262806042),(211,1094477526137757862),(213,576524531696156722),(219,1116958682111180844),(235,576493191252230170),(251,9335110974767915237570),(256,80273610948675),(265,14794739153262386675778),(275,9298280542513307263160),(278,13423403142),(287,8781695141208057913538),(288,8966189605742276034694),(290,136903225057464),(302,12175328519691929477130),(305,130857454665913),(307,8781713157805590659276),(308,128656552321162),(309,128657491845258),(316,6510092336),(319,999919527894032538),(321,73450951463264434129682626),(324,8191340771957957787802),(330,76473745632143924931395778),(333,995415927595483293),(358,9335174031209609715912),(361,1008926170479853643),(362,119860996235410),(363,133055135768722),(367,139104933011672),(370,1071953480081825807),(372,1292591923102179357),(379,16443654365),(394,1585337445699559497),(404,136354476007576),(405,262473513392659557448776171530),(406,106114684551321),(409,1053958323832209555),(410,103375628089504463544025158),(438,8929278090550621724846),(460,1099011914909565140),(461,954878033391009937),(469,563013731606003741),(482,194620672491619),(483,194621209362531),(484,1842008533760188443),(486,71939646551732716968673474),(487,16242229475),(488,16242262243),(497,13283268087715086483494),(506,1013430877135913114),(509,931039717589282765552942252104),(510,197920146923592),(521,1558308700170182715),(526,8781708652556762611883),(536,1639370194860875820),(537,1639378441399271468),(540,626472924476849515911443923097),(555,133606435250374),(560,1071984268623085677),(565,4722929499351238410332),(567,114852675792885822756905011),(574,1094498417932353582),(577,1099011913835569335),(586,15090724718074006839310),(587,76473745641151674814431437),(589,297140974714950986839901093940),(590,7627107077052457967525339046019156),(597,1135043461848514738),(601,67103463572353292891824282),(607,576527280542253112),(616,842273192386732123),(618,76473745641158272421134530),(619,563008783400542222),(621,2028481146123219332925068228788258),(630,3539072),(639,213859441065994),(640,13651153631026661179442),(641,216058464321546),(642,218257487577098),(643,1747451634491162658),(644,222655534088202),(645,224854557343754),(646,1842027226665943074),(647,1896072624640409638),(648,3481903),(649,3514655),(650,3547451),(651,3383424),(653,1769969632628015138),(655,3547409),(658,1094498968359362743),(659,3416349),(660,3514653),(661,3383583),(665,8590147598),(666,3547423),(667,32947139744644019104612386),(668,1805998429646979106),(669,14499591248083033849922),(670,3187043),(671,3186983),(672,1139547611231617208),(673,3186987),(675,183624683593798),(676,9335124487216131956941),(677,3350823),(678,2515266406971510306941989988876316),(679,139104597278925),(681,4722659243236857823246),(682,166579971440682),(683,122060556427459),(684,2744623),(685,3547439),(688,3186995),(691,3350835),(693,3689637076457633447970),(694,76473339803775403839471792),(695,70372704010266),(696,2176931999321182912526),(698,1540294301392265304),(699,15705358563),(701,563013731270271032),(704,3547457),(705,3285353),(706,30226244885683271100547082),(707,3318099),(708,3318109),(709,14942313105852063088706),(710,124804368777350),(711,15052993570294320398402),(714,626472622208501127404930531522),(716,1508769654561849426),(717,19194404878),(718,3514703),(720,3187027),(721,1121529913046376658),(722,80273610948643),(723,129207784661197),(724,576511335945879578),(726,67707889381477186628796509),(728,3514711),(730,73148646162831639393763532),(731,9335142501614104477897),(732,61484137663793644405439341881795108962),(734,3514715),(735,106115221422225),(736,80273610948709),(737,1089973376687325330),(738,1035908187906162790),(740,1715941833282650200),(742,576523981134979160),(743,1089951383434608754),(745,702641815480746012),(748,576510785586020422),(749,35063091988392191936053318),(750,66526963761232),(751,3481959),(752,1558304301117038618),(755,1116972981198831736),(758,119857236893723),(759,3416427),(760,287236849716500806075570077743),(761,3481963),(763,940940824516322377706635010140),(765,68010268581477917295583377),(767,492749472505919006510441782560105035022370),(768,1053922586415644778),(769,657604719695413264),(770,101167351095335),(771,35063092006408789468790858),(776,9335128985317597126850),(778,3449209),(779,16645005533),(781,68725987041360),(782,1544791853705740358),(784,12349530247),(785,1139539912905294018),(786,70375254491216),(787,1135035764461666505),(788,1139539913844850889),(789,1585320401054597185),(790,1666395641519816795),(791,136354476007629),(792,15090940898555118239778),(812,1585337444088905745),(827,1842008535437951003),(841,76473745582605978566148256),(845,9187537022178238865602),(854,837765196792938522),(857,1441220608355999797),(860,2974031),(861,14020966716625669070901),(862,117269494144196338226946082),(865,1824007881293578267),(902,4243215057748501282830),(941,196819561537571),(942,121510599205058),(943,1360113478899417105),(944,2629919),(945,8590467120),(946,157788509052976),(947,4612231017210124443704),(948,1008908577555570715),(949,8966189605742343676104),(950,55617339787100409385312270),(951,576514084523163665),(952,139104194527437),(953,563016481593032760),(954,2891904),(955,70375254458448),(956,4722884455657577693222),(957,12282380455),(958,1499314),(959,1117020815726682324),(960,12282380345),(961,513465336591704108),(962,1855553421731102800),(963,1058448728514674830),(964,3506304),(965,2351232),(966,3948013091778749390865),(967,826975986577288458441941598242),(968,13208693013371295645766),(969,130857723322563),(970,157236270161934),(971,11142315338119512449038),(972,3689758688492523159586),(973,4722929499350030319681),(974,725165861937872960),(975,8154325639884241059904),(976,139103993397456),(977,8302025745496863408282),(978,2028478672963555933725056765018140),(979,8781695141208057634991),(980,1139541563380875466),(981,86319984803898),(982,38690238458685344319242328),(983,136905573990601),(984,824246703007891592),(985,3514721),(986,194072392769584),(987,3481935),(988,70375657046030),(989,12953518240),(990,1013431976446206112),(991,707150362641645626),(992,873801142584434822),(993,12323478983612450865166),(994,1013431425616593053),(995,3394610777814538207258),(996,3416379),(997,21139505166),(998,1008911882130563130),(999,138553499058305),(1000,1008926176184377434),(1001,981864992377716826),(1002,1134987379708313724),(1003,864771402066083904),(1004,1008886590141939808),(1005,837749804301860922),(1006,2596457950850930988376699491942434),(1007,3440768),(1008,1139534415615557826),(1009,8781690611216795689003),(1010,3449175),(1011,3383639),(1012,100065357152390),(1013,2810191),(1014,1139532216458084546),(1015,136354475720793),(1016,3416445),(1017,8634085096041432768608),(1018,14315123807345938333762),(1019,1135044011536875687),(1020,1139547611231699122),(1021,183623811153937),(1022,3383631),(1023,576514084791992337),(1024,194069171585038),(1025,3416411),(1026,136352327803005),(1027,138555109933185),(1028,1139547611231748312),(1029,136354475802753),(1030,15503769775),(1031,136354475720833),(1032,999920078253408331),(1033,1121520015226888345),(1034,1089997568291422291),(1035,1089990969476669504),(1036,1008926173768187931),(1037,1071962826468614286),(1038,1035930179346415643),(1039,102816686727315),(1040,130856447975600),(1041,128457150047197303740842054),(1042,1135030266030686301),(1043,1414189110826229786),(1044,11806492703664302841873),(1045,3449203),(1046,138554371817681),(1047,1135044011268849840),(1048,1558304301049856026),(1049,3689646080907572166666),(1050,8929224051753676865738),(1051,3416435),(1052,11142315338119445266446),(1053,9150422825756194070571),(1054,1418704259755442268),(1055,1071985919098314891),(1056,1071985919098437741),(1057,219906218295347),(1058,127558852821158),(1059,9187055078185647177793),(1060,139104597401820),(1061,96722330575285657738674223),(1062,8966117539901095764115),(1063,183623408468015),(1064,9335169527061367455956),(1065,30226503171627699851771914),(1066,576519580135342127),(1067,122060489121946),(1068,1630361895557636173),(1069,1612416766616289350),(1070,102816283836459),(1071,3449191),(1072,1013431426891710658),(1073,15973843152),(1074,1121520016837673154),(1075,1585337445699559504),(1076,8634112159971199967296),(1077,16712106200),(1078,83572682735750),(1079,123709286916290),(1080,133603213631654),(1081,14161469587),(1082,8966176068551893532811),(1083,1013431976714641568),(1084,139104060383445),(1085,8389140528),(1086,1121523865061171383),(1087,133605831123122),(1088,8966135555399117086874),(1089,100067236249615),(1090,2842911),(1091,32438948675598),(1092,1071984270166769703),(1093,70375254491224),(1094,98417969029258),(1095,901329760961706433388141428779),(1096,1558304301049856059),(1097,9187550532427432272066),(1098,1071983718934585510),(1099,1099011915513651410),(1100,8634076146574324023500),(1101,175930249584696),(1102,138554371817693),(1103,7505387856700126030729720984199195),(1104,13873055053439984148568),(1105,183625354657839),(1106,1121527164602810544),(1107,226507985788976),(1108,1892574),(1109,1139547061408727245),(1110,3473536),(1111,2744448),(1112,1013429226861772953),(1113,130853695725649),(1114,1558304301117038621),(1115,34760565385583355289632859),(1116,38690238350585758518755354),(1117,8590319642),(1118,1639378441399312428),(1119,102816619479187),(1120,1099011914909311159),(1121,2842752),(1122,130857387704518),(1123,15772426459),(1124,70373710807054),(1125,3408000),(1126,136904701575321),(1127,122105197422654854925770786),(1128,130857387704503),(1129,4722929496601251250264),(1130,122408351372412926619615298),(1131,121504625598552),(1132,12953510066),(1133,70372703944730),(1134,100065222598737),(1135,70377133736044),(1136,576529478290440221),(1137,1094498968963268755),(1138,1540294300586934342),(1139,247613398103517356857292652595),(1140,12282282137),(1141,12282175623),(1142,1711436585998639196),(1143,13208386729564038815782),(1144,133605831155925),(1145,16712106168),(1146,1925342),(1147,8302034751047790174353),(1148,183632468197446),(1149,136905506881749),(1150,136904768684215),(1151,1013426478418247825),(1152,1544798451580813394),(1153,576510784042319914),(1154,43985431379982),(1155,623997044213820328969086894256),(1156,289708195437664667597495812147),(1157,576519582350270546),(1158,188023401283666),(1159,9298230998519359602892),(1160,12282372262),(1161,106115154460838),(1162,96218677125262),(1163,8966176092743431454914),(1164,57495885390120745179905880672369655842),(1165,40686628061198),(1166,481935743770664974),(1167,76473745663678469178458306),(1168,1139547610829095096),(1169,73148756843296081651073229),(1170,136905574113496),(1171,1121523865061335251),(1172,1823994136123162639),(1173,1139547611231781084),(1174,1121529913382019285),(1175,1071952929722867854),(1176,6789226031187600212015),(1177,16711876801),(1178,12281389107),(1179,513465336927248428),(1180,9298276039463033012434),(1181,891425031574011810672575840326),(1182,1950160352067461168),(1183,136905171501264),(1184,599230082477696399194557923467),(1185,68725987041368),(1186,43985162944529),(1187,1139544312226996437),(1188,76473745668182069678317762),(1189,172629432950834),(1190,1139544312227045589),(1191,2454431560583041301546289728946210),(1192,1630361895557619754),(1193,136905037242576),(1194,30226244885682721344733194),(1195,9335174018565024686289),(1196,19193348113),(1197,12953264273),(1198,139103993274569),(1199,70377133736028),(1200,28723388481),(1201,8633918497494601515146),(1202,9298280542513307295960),(1203,8590467128),(1204,238052857880624),(1205,43985431379985),(1206,71939609680765316733960386),(1207,157234122432529),(1208,127005405601962),(1209,1558314197728321565),(1210,3911169165218671771658),(1211,1013431976714281105),(1212,1013431975707648145),(1213,32438411804686),(1214,73448811159008440918695962),(1215,157236269916174),(1216,76472749431397802879500442),(1217,11142662183460540899342),(1218,101167352135857),(1219,1950150451093954574),(1220,1008921229120831632),(1221,8966135548799832473746),(1222,576524531696156754),(1223,1666430276203339858),(1224,68727597850716),(1225,1121515617918664857),(1226,14020102025498824892461),(1227,70374851321870),(1228,130857723044039),(1229,1878051077896093722),(1230,12349530163),(1231,3689758688492523151394),(1232,269902968788159846498022473772),(1233,4243237584543737929816),(1234,8590147601),(1235,1121502421899804825),(1236,196819561537634),(1237,139104932790485),(1238,175934276608065),(1239,11807037722236973654081),(1240,1558314196654506013),(1241,1135044011537137865),(1242,127005942538415),(1243,136904768684209),(1244,37480722248663320767070242),(1245,15503646873),(1246,8670987639222433071242),(1247,133053390708882),(1248,1071983720075436230),(1249,9335169527061367455961),(1250,7342781988398347997290846757937250),(1251,130857723044016),(1252,108816532174561988607492168),(1253,175930249584688),(1254,2176941006520437751822),(1255,9335174027362258616537),(1256,11879317569),(1257,1121523865061171353),(1258,136904701657304),(1259,8302034753247082201248),(1260,1878064273109434418),(1261,12323479010000729931790),(1262,133055739748498),(1263,1121527164602957990),(1264,108208048433055081740124230),(1265,13651113095330943262770),(1266,183625354706958),(1267,623988277509105003784565850252),(1268,8043645175991806656576),(1269,1008892084880891931),(1270,136905574121649),(1271,29058351118),(1272,96768768688294),(1273,126456722677824),(1274,8966189605742343676070),(1275,8634076146023963771018),(1276,1540297599927197778),(1277,15772401839),(1278,136902151110816),(1279,123159598211216),(1280,8781695137908583317680),(1281,139103993397424),(1282,1504261105521393734),(1283,1504261105521393678),(1284,1116971880478941265),(1285,1958115),(1286,1035927977571737699),(1287,8781708649256550097071),(1288,1135028616763613340),(1289,71939720383730712281735334),(1290,168229171830835),(1291,136905037242544),(1292,70730462473201304657821890),(1293,114907555831896),(1294,70125999563392340937162928),(1295,116562259886225),(1296,8191345281055680061597),(1297,13355929156955920621615),(1298,136354475475033),(1299,106115154444448),(1300,8302034742800513499289),(1301,128658095595687),(1302,15503966383),(1303,8302021228151058964634),(1304,247613398103517356856554307599),(1305,3689646080907572207626),(1306,562985691509047338),(1307,1504258906900520977),(1308,8929061901823173083271),(1309,999919524135018579),(1310,1134986279256858705),(1311,702640713217220636),(1312,8781704123664945242278),(1313,8781704123664945242151),(1314,138553901154375),(1315,1094498966211616915),(1316,8781713157805590397102),(1317,12349530289),(1318,136905574113464),(1319,130302598029450),(1320,9298276039463032807607),(1321,91282533276818569756532750),(1322,1062977070509433008),(1323,1116992771535577203),(1324,133056142172327),(1325,133603213639863),(1326,15503655095),(1327,76171514204269011489194167),(1328,9298280542510689747127),(1329,196819494387750),(1330,1135044011537268920),(1331,123708011577497),(1332,576524531696025650),(1333,12349530287),(1334,12282355865),(1335,70374851567630),(1336,70374851567633),(1337,76473339785762653322215568),(1338,138555110088899),(1339,1288149350664855566),(1340,1288079525166833681),(1341,599233709661055669743544385550),(1342,8781695141208057848002),(1343,123315045737123898500644930),(1344,8781708649257690808459),(1345,8929174477518729814162),(1346,1914089222441812010),(1347,1751936542890541083),(1348,11879292993),(1349,1121530462734844057),(1350,1094498968896159890),(1351,70375254491153),(1352,1818799),(1353,247613398103517356857359613979),(1354,6510092344),(1355,5132063721131672287312765728850073),(1356,9335174027911477534914),(1357,1139547610828783769),(1358,1013430877135978650),(1359,75264413934616229753405616),(1360,68010268698590199506215057),(1361,8781645593914367295664),(1362,14020102025498824810587),(1363,75263934305757314929655965),(1364,213862125977699),(1365,1013431976445870225),(1366,116010960470195),(1367,12765556771654822125579),(1368,129758144364720),(1369,139103993200816),(1370,76472860125376342553804960),(1371,170157800778040553344717729201773397532706),(1372,1071986467646333073),(1373,1414189110826254383),(1374,94904883147789598147837994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2afe46585ef0835 0x2bc45d4ac18786 0x2b1603187949587 0x882563c929119d) (w 0x144c5624ac9881a 0x2bc0ea85731597 0x21941dc4acd8252 0x2a860728aa0959f)) (q (w 0x117a2b8c1290ae1 0x122c3484907920e 0x5a43af4ad18d1a 0x27a64f487028ebf) (w 0x1e12569c2af0eed 0x1f3c5694785855e 0xe8256bc7ef15ab 0x1ed60b482af0f6a))) (q (q (w 0x1d8a021c1010085 0x29ac0168ad982d2 0x2b54187870115b7 0x6b256ac7cf15ae) (w 0x2b7e2328add822a 0x2b863ba83a1054a 0x1944187863b1496 0x18ea56ac7cf15aa)) (q (w 0x2b5656a81bf15ae 0x2b5456bc0d703dd 0x354051850895ab 0x141429180b095c7) (w 0xc5415588008163 0x29ac0164523844a 0x145c2bc884b1003 0x1d8406a484b837e)))) (q (q (q (w 0x1f3c42586ce8ec3 0xe82425cad715aa 0x102c2674ad591ba 0x171c56a830715cb) (w 0x1fc42fb4ad58a2e 0x17de29585c70a5a 0xb2573c51312c1 0xb5c1a44ae982be)) (q (w 0x212c06b8ad495d7 0x2b5642581cb0f9e 0x70c576cadd0995 0x2bc656e84ce95df) (w 0x70c0c78aef019e 0x2b5442581c30352 0x2b562058906819f 0x33c0f74aef82c6))) (q (q (w 0x3ec0198158819f 0x2bd60e181a895e7 0x2b6a57bc0cf0d9d 0x70c06786f70f9e) (w 0x33c3238af71096 0x23740a440cf95ae 0x1b6c28b85c70cf2 0xe7418786508293)) (q (w 0x28fc43346598cb2 0x28f4433484b8d1e 0x196442583690eb2 0x222a425c7750cb3) (w 0x3640a44867861e 0x5fc56a4ad781c6 0x2b6e27a86da95ab 0x201c4254ad795ae))))) (q (q (q (q (w 0x2bde18082a09097 0x2be63c487770b3a 0x6a40dd818f14c1 0x2b5e0678ad70376) (w 0x212a57dc2cb1361 0x33c07180d915ae 0x2b5257ec6cf15af 0x210439a4ad58e16)) (q (w 0x8ac0ec877909ba 0x3ec52e8733079e 0x122c28b861f035a 0x6ec56a88070e72) (w 0x6a40c787370e76 0x33c56b8afd0376 0x2106031802c819f 0x20a628b85791051))) (q (q (w 0x11924afc35312bd 0x56256ac40b0302 0xd401988a301fe 0x3542c780b10a96) (w 0x156c1b083650556 0x222c3bb85130b3a 0x152e031878909da 0x5cc56bc10102bd)) (q (w 0x404488815e95fb 0x2c0616e854c95ff 0xcea581c49f0731 0x28c2582c5bd05fe) (w 0xcf44bf82db04de 0x200c11b85350676 0x232c31284ed1116 0x194216dc0a706aa)))) (q (q (q (w 0x5a44b4433b80b2 0x2c1e21a87509463 0x233a584c4350c99 0x1a8c16d46c38d86) (w 0x2c2e345873f0e26 0x2c164458b050f11 0x1de2586c1e501d9 0x32c4794b0f8456)) (q (w 0x13bc0678b1189ca 0x102c0c0845e9627 0x2c345898b1589de 0x2c4e36384ef019e) (w 0x2c5e0b4805d0aa5 0x1bcc58cca9b1629 0x1c2c58c4b1b89fa 0x33c5898b0d1636))) (q (q (w 0x5a431d4b0d89de 0x35258dc1f51627 0x12542c74ae795ce 0x222c29a82a706c6) (w 0x148c58ec4ed0eee 0x1a54364867900c6 0xb436c830f0da2 0x202c3678b1f83ca)) (q (w 0x2c3627780cf161a 0x2c540e184e515d9 0x18860e1862095db 0x2c340f28aed01d9) (w 0x18fa576c4ef019e 0x2a6c22f4b2180ba 0x1d2c5878b069647 0x286c2324b258eaa)))))) (q (q (q (q (q (w 0x117c2778b25061e 0x43c084811509de 0x33c50dc1ad01f6 0x2bb44058a5b09de) (w 0x2a0439a4b25961a 0x1ccc1e7822b0ef2 0x13bc0d68a5d01f6 0x63c0ec8a818e6e)) (q (w 0x2ca60d48b278fb2 0x2c3440f8b2511d6 0x6fc1c98aed1016 0x18c1504aed961a) (w 0x2c9617d807a961b 0x26a595c4ff0bf1 0x1c2c54d409b804e 0x2cb61aa891c9537))) (q (q (w 0x2cbe1b383630b1d 0x2b7a4c3c9870359 0x2cc627781bf0302 0x2be2582c0af1609) (w 0x1b3c599c06311ba 0x2cd427e86ce966b 0x2945734b37805a 0xb4362867900c6)) (q (w 0x2bb459b86cf01ae 0xabc02e8af895cf 0x2b9e57386c6966f 0x2be24c3c98709d9) (w 0x2cdc31e4b39855e 0x163a59dcaed005a 0xa9c2858b1d0612 0x1ab457c80a30556)))) (q (q (q (w 0x18c37386df0d2e 0xaac59746ad805a 0x1ecc24a862b073a 0x1ab433d4b1d8a26) (w 0x2bb459d80d70d5b 0x2cf60e18ae49677 0x1db259fc1850add 0x3525a0c0630386)) (q (w 0xd841b282ab1526 0x1e244238af90a26 0x18dc3248653108f 0x18c5a081690c82) (w 0x19d442386909527 0x354052867f0d0e 0x35c03187890a26 0x261a423c02d1526))) (q (q (w 0x102c5394a9380c6 0x2a4c0b18b3d0646 0x211c01681c309de 0x2a4a5a0cae71676) (w 0x20e43454b438386 0x6b455980a501f6 0x144c2ad82a501aa 0xb43c484ed15f2)) (q (w 0x2d0c0b180630386 0xb44238b4101ae 0x261a423cb3b15ce 0x14ca59dc64702d2) (w 0x35c3428b41814a 0xb40318b3b1687 0x211c3728ae70386 0x8c419a484795da))))) (q (q (q (q (w 0x2d1609488da9677 0x18f2571c53515c5 0x2b8c2e847b58f6a 0x233c2868b2f073a) (w 0x7d40b281f30366 0x35c33d8b1d0afe 0xc3c03185230f6a 0x1bbc34b86df0dce)) (q (w 0x35454386bc8f6b 0x13b44b385350366 0x18dc324865115c7 0x18c3b181690c82) (w 0x2bb401688470f6a 0x6dc0cd81d2968f 0x14ac3e4857903e6 0x1a3c05280d50a5a))) (q (q (w 0x1a1c33a8ae29693 0x14d406a80a50cfe 0xf5425d467f89da 0x19fc5a44b4b87b2) (w 0x35c3b1816500c6 0x2bb401687b5168e 0x2d0c323467f908e 0x1b94031876302d2)) (q (w 0x19fe576802d0cfe 0x6b43dac10f08bd 0x1f3c2778a9b0816 0x221a423c80b0386) (w 0x13f44234887814a 0x18fa33fcae70cfe 0x1502423c6f71672 0x2d0433e44398872)))) (q (q (q (w 0xb4031884701ae 0x211e576867f0dba 0x292452cca590359 0x2ce627784351256) (w 0x4a40c285550f2d 0x1e5e21d89ce8aab 0x2cf4191899314e6 0x2ce437e855502c6)) (q (w 0x1bcc27780ed0702 0x2bd40e187cf0dba 0x18c57388471016 0xe4c576802d0cfe) (w 0x35c443867c81db 0x1b74016806301da 0x19fc57a818515da 0x3b657388471016))) (q (q (w 0x109c55989c71311 0x6b2213c4ef086a 0xa9414f45558362 0x211e1ff84ce8cff) (w 0x1640b484fd0ed9 0x221e08481a68edb 0x273e108820b07d9 0x1894401826f0679)) (q (w 0x1ea539c3511196 0x1ee04e809505ea 0x2bba17ac01d0352 0xcc0584ae789de) (w 0x7d42bc852b01aa 0x245738aed8aa6 0x1b2434a81cd09fa 0x2cf600787e89673))))))) (q (q (q (q (q (q (w 0x2cf2576c4fd15d9 0x2bb45738b3d801a 0x73434a86c91672 0xb4063833100c6) (w 0x152a573c1e50396 0x1a5436486db0fde 0xb40e684fd0da2 0x2b9c0f280c70662)) (q (w 0x34577454b8726 0x190431b860315da 0x734277876d0c42 0x207c063833100c6) (w 0x18860f2802d0386 0x16341068429105d 0xd22573c4ef0022 0x91414d89e71506))) (q (q (w 0x1440378079008a 0x24c40b18ae7001a 0x63c40f81e503b2 0x70c05d88eb0352) (w 0x188601686210042 0x5a4328830f15c1 0x261c27e84ef02c6 0xb403184fd037e)) (q (w 0xe4c076854b0c42 0x1e41528af89507 0x2b9e2f38ae180a2 0x8042d285c10fb9) (w 0x13f45738ae109fa 0x2b860b2816300c6 0xa6c110808b13cd 0x14403c82b9057e)))) (q (q (q (w 0x58c57087d5001a 0x6fc475881f1262 0x79405d802d0042 0x3b42a586211506) (w 0x2bdc58e429b8726 0x1b44364867911ba 0x15e42bf80f10ffa 0x18c58981f50aa6)) (q (w 0x152e14d84fd005a 0x7bc27e8b111629 0x7ba2a5c54b0536 0x152c14d84fd163e) (w 0x6b4009807a8a97 0x3459140138352 0x24c430181630816 0xb427781ef0eda))) (q (q (w 0x152c0e18013103e 0x23f203dc0ed0536 0x8401e811b044e 0x293c58a45538386) (w 0x2c62034c06900de 0x840b18069001a 0x4c03d81ef1262 0xa6c01680ed0386)) (q (w 0xa6c0f740698a96 0x63c27e8a1a80df 0x2c742bf407b8352 0x1bc0df807a8537) (w 0x1b6a034c54b00d2 0x2bc362406f9286 0x1294207822080f7 0x103e4c984cf099a))))) (q (q (q (q (w 0x2cf22a5c05301a1 0x1a40f546218012 0x2c6427e8b348edb 0x188601686210eda) (w 0x3423b6c4ef10c5 0x103a1bdc37b0116 0x454047440f8386 0x70c0d481ad0332)) (q (w 0x6b408980948333 0x6b20ccc1990112 0x70c0cc49318226 0x3b431081eb0333) (w 0x188603481e900d2 0x9e403184fd15c5 0x1b4434a86c90db2 0x1d424f3c02d0d8a))) (q (q (w 0xa6c0fa4a1b9076 0x13f4031830f15da 0xa6e34b86df0dce 0x3540d68af30a11) (w 0x12ea527c55b0a6a 0x11942c583f705ce 0xe7431582a5054e 0x233c52785d10c32)) (q (w 0xc3c27781b10366 0x58c27e80630a46 0x1304459862a85cf 0x15f42bf86150f66) (w 0xa6c0b182e703e6 0x1b7c37386ef061e 0xcc427e84ef0d2e 0xb9e1528b308537)))) (q (q (q (w 0x194403184fd15f2 0x148e13c802d02d2 0x2b8c10182050545 0x2d2c0c281d101e2) (w 0x145430981b10352 0x13b428b89670b3a 0x18c18784fd12c2 0xe4c14d852304f2)) (q (w 0xb4034862113ce 0xa6e10588c480d3 0x148e07880ef02b1 0x13b42bec93d130d) (w 0x81448d457f80c6 0x1a436746198406 0x1f642a98a808c43 0x7940d488eb031e))) (q (q (w 0x2ca22a9c1c3103e 0x2b64323855305ea 0xbd601681c3103e 0xdf4130891f15d5) (w 0x103c05f821b043e 0x7940098a9b0fb2 0x207c1c982f50f9e 0x1c2c07686210386)) (q (w 0x3fa17ac0690e72 0x56445186bd0a7e 0x1cec01980350d66 0x1cc406381e50162) (w 0xcc40e687090d3e 0x2c9a058c02d00c6 0x6fc40f81a90026 0x1b3c06a857f0162)))))) (q (q (q (q (q (w 0x144c2ce85810ab6 0xe4c031878909da 0xbd427d802d01da 0x215421840b180d2) (w 0x6840cd86bb09ba 0x35454385f90a0e 0x144c2c0861f03e6 0x1e24276851702ca)) (q (w 0x1cc43e7873b0afe 0xbd603187090d3e 0x202c39c8ae30afd 0x18c384869f0e62) (w 0x6660cc81e88863 0x1b9436782f50862 0x3b401680690162 0x2c6302815880d3))) (q (q (w 0x13b42ad812910aa 0x2c605881d085eb 0x2b92218c3c107cd 0x3c2e245538396) (w 0x22c04c457f801a 0xaac3bb46058636 0xd4c3944621861a 0x13bc52448eb8ea6)) (q (w 0x11fc5568480927b 0x3410689bc93cf 0x24c404e4a4f8422 0x1eac33e4931837e) (w 0x2a0e0878a169503 0x161254dc0690d8d 0x94c1558aad8592 0x228c4f2830504b2)))) (q (q (q (w 0x22b43db822b061e 0x2b8603187df0fca 0x1b74481c1291205 0x18fa571c185031e) (w 0x1edc51b82a105ce 0x18c11586af115a 0x2a6c37b86fb0d5e 0xfe424e42e780d2)) (q (w 0x142c1a7860f0b1e 0x17c4a1888b1252 0x127628b8613061e 0xc3c24e83511115) (w 0x6660e68198893b 0xdf413080bf15d5 0x4c20787d7043e 0x66436e881f03ca))) (q (q (w 0x1f3c37980ed0726 0xb9c54d880b0386 0xb341cc401380d2 0x127c191831b08fe) (w 0x70c3e780130a82 0x15dc1738a9b1016 0xf3c2a4840e8027 0xe4c0e184ef0872)) (q (w 0x1a43e786f30026 0x4e54d82e71016 0x1772034c3550cf9 0x297454d40ed861e) (w 0x4e54d81bf0026 0x666056825b067d 0x12a212dc1e30dc9 0xb9e4e984cb0636))))) (q (q (q (q (w 0x352207cadb0d9d 0x78c0094439814a 0x183e0318b2c8a93 0x1d42357c06312fd) (w 0x12fa54dc7530106 0x29e43264adb861e 0x18c21c4a798dd6 0x1772573c6eb0d16)) (q (w 0x2bae36c830f11ba 0x2bb63748a370c79 0x1eea577c0e315d5 0x20c5778af3838a) (w 0x43c1f74aef8026 0x25ee052897a95ef 0x18c377868f1076 0x5fc4d3483b805a))) (q (q (w 0x7fc0c18aea934f 0x4c0e28013134e 0x28f44708a3e9623 0x2bbc0a44b138eee) (w 0x4c58880e301b2 0x5641ff88888293 0x88c2988511148a 0x18c052894501aa)) (q (w 0x38c3488653147a 0x1d4c09489a701b2 0x52427a88070de2 0x2bbc016801309de) (w 0x22263ca86f08293 0x33a4d3caf30025 0x52457789a709de 0x25ee031897a8293)))) (q (q (q (w 0x2bcc09480d90d0a 0x1cd401680130dca 0x4c0f181498292 0x13bc0a489a7019e) (w 0xc3c052876e8293 0x1bac3a8864d0d16 0x2bbe52581fe934f 0x13e44d34af38376)) (q (w 0xbd435649a78ea2 0x13e441d42f5805a 0x18c04189a705ea 0x79c0168af301c6) (w 0x20ee0a480130376 0x17da2dfc0e30b7d 0x1a2c57389a706d2 0x18c17a45f78ea6))) (q (q (w 0x16fc0ff80d90bee 0xb400981490376 0x1f2c0e842f59076 0x2bd409480a5030a) (w 0x201c54d86f10d22 0x18c17a84f909ea 0x20ec01681ff01b2 0x5fc00981490376)) (q (w 0x4a405842f58026 0x14c4288852d0f92 0x17de09489cc8163 0x13bc067c0cf03fd) (w 0x78c0bf87cb8376 0x15262a482f49077 0x43c0d382e71095 0x6ec0f0895b0236)))))))) (q (q (q (q (q (q (q (w 0x52417a85490f96 0x25bc34242e78026 0x17405887bb01b2 0x2c60dd85bf0c8e) (w 0xb4058883b0dc9 0xb9c0a487350026 0x13bc0f180ce8163 0x5263dd8012819f)) (q (w 0xd22173c78b14ed 0x2124455804708f2 0x10843f682c30276 0x13bc2138ab3138e) (w 0x10d449e8083149e 0x10860418aea85eb 0x4c01680e31665 0xffc52244278292))) (q (q (w 0x25140bf84ef120e 0x194c51e8691014a 0x109c27a88070de2 0x3640588a4f0842) (w 0x1b3c009814901c6 0x33a0a4c013038a 0x4c0a4817f038a 0x52606c8aee819f)) (q (w 0x256c17a44218376 0x33c1c9842103da 0x6ec52580130162 0x33c41d8013019e) (w 0x29e439440138026 0x33e4c781a88163 0xbd60bf84ef15bd 0x10861ca88251115)))) (q (q (q (w 0x1a3a213c3951449 0x18ca23cc75906d2 0xc9a2a4c0d500b2 0x13bc1ca878b9042) (w 0x43c43e84cb05e6 0x52c00981ad022a 0x2b7a3e5c1b9072a 0x6e417a483b82fe)) (q (w 0x1f2c21383a1054a 0xbd61ca814b0026 0xbd2213c0dd03fd 0x1fdc0d642f58eea) (w 0x1f2e0d4818f0eeb 0x1abc348484b8372 0x24f60dc87ba90fb 0x52c00982f50cbd))) (q (q (w 0x22142f042f5872a 0x23c41cc488581aa 0x10fc21a8a48931f 0x2226444872e934f) (w 0x5f60be842703d9 0x15da197c21f065d 0x21c40de8a5107d2 0x297a1f4c18f0352)) (q (w 0x4a43a94427837a 0x6c43b949cd8de2 0x293e0dc8a609493 0x4423382610879) (w 0xd1c0838115031a 0x23d405081ad0352 0x144c031855701aa 0x1e24152834d104a))))) (q (q (q (q (w 0xbd41ca87771116 0x6e40bf81e103e2 0x98603185f6820f 0x1b8a17aca070161) (w 0x18ca528c67b014e 0x19320bec17d166e 0x5f252fc63d10aa 0x79c0dc81ed0292)) (q (w 0x195405288ba8293 0x2be20bec65d0292 0x1ab429980a5147e 0x5242df80630296) (w 0x16e20a4c17d0376 0x6f452d417d8786 0x52442586708a67 0x1ab40dd8a5a8d5b))) (q (q (w 0x6ec3ba484b8292 0x18942df8a088eeb 0x784425877508f2 0x11e635681bb0292) (w 0x41a2dfc059130d 0x41e23c8149061e 0xeae245830f0755 0x41e0a481e3020d)) (q (w 0x28fa0a4c7fd15d9 0x234223cca3d06d2 0x11243d346ad8882 0x1e9e2778afe8eeb) (w 0x28a23b5c4450ed5 0xf5c4d0484b842a 0x14de1eb853691a3 0x17ea4c3c21d153d)))) (q (q (q (w 0x70457845fb81ae 0x28260e08a5c9343 0x12ca4dcc3d71371 0x13d44af44b390ae) (w 0x28a61c88a9692bf 0x2a9218ac4f90629 0x8544c34a5b89ea 0x297615789e4930f)) (q (w 0x298610188e50e2d 0x52631e81490f09 0x1f7c415899d08e5 0x22a439947858362) (w 0x41c39b87850786 0x1cdc2458735097e 0x29e647a81070e76 0x1f7c41582ff019d))) (q (q (w 0x122c53c8a250376 0x41c39d87370e72 0x199c3ce8684819f 0x122c3394a79814a) (w 0xf0c454866a952f 0x12fc3c288f50cda 0x26423c2c66f152e 0x144c24a858f06d6)) (q (w 0x1984188830b0f12 0x18cc02c86570cd2 0x1e1432a866f0ce6 0x38407480e70ce2) (w 0x185c24140cf819e 0x185e08386668907 0x3540c780a50dc9 0x1643c485130352)))))) (q (q (q (q (q (w 0x38c3ce86470d0a 0x41c0f886170376 0x7ec0d441bb819e 0x29432e818f0f0b) (w 0x1e2432a85130a92 0x6ec07080e901ce 0x29412d40cf819e 0x354333879d0d0a)) (q (w 0x18c3c4851303e2 0x78c06741bb820e 0x1954052865c84b7 0x15263c485130a92) (w 0x38407480e704b6 0x352067c0cf0376 0x6ee3c4851314f2 0x33a12dc0e30ccd))) (q (q (w 0x1e760678083149e 0x7c432380590375 0x33c3ce85330dca 0x6ee083825b020e) (w 0x14cc07480e10a91 0x33c0dd88130f3a 0x6ee107847e819f 0x288212dc8251321)) (q (w 0xc644eb4533858a 0x7e454945498772 0x33e0678a2702c6 0x20020fcc3750775) (w 0x1b92067c1b9019e 0xc421479d861e 0x204e4fd802c8007 0x1d4c3a68a450ef1)))) (q (q (q (w 0x13741b48ad09087 0x2a440164a2789c2 0x210e4218756949f 0x19ea0ffc17103fd) (w 0x29e637886e511c2 0xd1a549c30f0e75 0x16c32941db83b6 0x2a6e0508a2e952f)) (q (w 0x62254fc0a503a5 0x10e43484aa58926 0x16f42f04ad18de2 0x2b9e0dc8a6a95bf) (w 0x1942575c79d0ddd 0x15dc2554aed80b6 0x21c2255c18f10ea 0x22fa3bdc18f0ef6))) (q (q (w 0x1d8a40fc81f0222 0x22fe44588d5119e 0x22fa577ca750021 0x296a578c4bb07f2) (w 0x170a2e4c3530b92 0xd1a040c1af0102 0x12c4608a8d09ce 0x63c43a81df0aee)) (q (w 0xb6c39345c38016 0x1a84387873d0d12 0x22406b809485b7 0x43c089807295e7) (w 0x44e12788a280e7 0x77a57fc34d068e 0x1bd2588c137031a 0x219a034c88b00d2))))) (q (q (q (q (w 0xe041a24b1586aa 0x1bf441886f49633 0x4042aa8a94963f 0x142c310858e8aab) (w 0xd14162890c9647 0x2ca61c0868e964f 0x12aa471c19111c5 0x24d42b74b2d8b86)) (q (w 0x2b843464935952a 0xd545308b4b0cea 0xc3c44585b10c2a 0x1e243ef82db1616) (w 0x4e404981ee85b7 0xb6e16d802c9617 0xb6c2aa8b150cf9 0x2cb41e780cf1616))) (q (q (w 0x3cc07a847685b7 0x8a42c7850b1617 0x1d5a114c2cb11ca 0x20ac2d8822903ca) (w 0x1f7c30a8b4b1286 0x1ecc1ce8351069e 0x8c42c24b158f12 0x2c54350874911ca)) (q (w 0x18545a585dd0b62 0xe741a8834f0fbe 0x16c453087890f66 0x2cb4014830f0f12) (w 0x1c1457042db85b6 0x1ca4393869d0e4a 0x1d242aa86b48e93 0x1cbc24588de8aab)))) (q (q (q (w 0x4e421280930856 0x1bd43958555087e 0x33c59683cf05b6 0x20a40d885be8273) (w 0x19448a42db82d2 0x96e12d872e884b 0x15561ca882510cd 0x16b61ca85ad10cd)) (q (w 0x16b42dfc18d12c5 0x8c424788e68b5b 0xb2c182898d08ee 0x23ac3ab874d0786) (w 0x29845a5834f06a2 0x16c444585dd1286 0x1f7c41586150f12 0x16b40f286b5861e))) (q (q (w 0x16b647a8139039a 0x10a43a4c20d0021 0x16b2412cb11026e 0x1dcc38145ad9522) (w 0x4f2414c9670dfe 0x63c0ef8a9111ea 0x2bc22d6c1390b5a 0x1f7c30a848b0d66)) (q (w 0x1f4a46fc5170af2 0x4e609c85ad103e 0x16c43ab8a4511c9 0x239e24e87948b5b) (w 0xf0c20d833711b5 0x27343ab88eb0e9a 0x250c46585ef0de2 0x1a9459143379116))))))) (q (q (q (q (q (q (w 0x20ac3c485b10452 0x222c1a8834f0fbe 0x1a8459148eb8052 0xd445308b4b11d6) (w 0x222c2d88615069e 0xc3c01487890fbe 0x3cc0eb869691d7 0x127444441d781e2)) (q (w 0x213a24ec6a90e3e 0x2226375822b04aa 0x239a570cae30df9 0x222448186a30e26) (w 0x11a40058a8d030a 0x18545a585130aee 0xc3c3c4859d0fbe 0x1c3c5914889805a))) (q (q (w 0x2d2c01488890d42 0xd441a787df0c2a 0x233a444c30f1116 0x162c4b387630366) (w 0x4e444488ea91cf 0x1dc63b882209113 0x218a444ca911111 0x177437882a5086a)) (q (w 0xe54575843f1286 0xb43a2849c91d7 0x240e561802c893b 0x23ae09c888911d6) (w 0xa9442488a10f41 0x222c2ee8615069a 0x5d402148a18fbe 0x22244fd88ea8087)))) (q (q (q (w 0x263411889089113 0x16c416588e508ee 0x23ae3ef882b0f12 0xe741d0834f06a2) (w 0x1b7c37385170b8e 0x2bac37486eb0786 0x4e448186ed072a 0x64443984869207)) (q (w 0x1e2456585770fb6 0x12743a64191805a 0x22240c88902893b 0x250c2d641918272) (w 0x17222d6c30f0f12 0x269c2d645c98916 0x16b60c88139079e 0x1e244a185130939))) (q (q (w 0x11a418788a1061e 0x6462d681910272 0x1f5224ec3c311d5 0x1f522d6c5cf0b92) (w 0x4b40ea45c99286 0x64654881909113 0x214416c862111cd 0x4a41e184170856)) (q (w 0x1ca42f7834d04ea 0x2284465888b0eee 0x1c9438288df0e5e 0x1cac37187270d3a) (w 0x51c4a748e7861e 0x21ec35984bb09ba 0x184c2bc83610916 0x222c13a85170c3e))))) (q (q (q (q (w 0x110c02148eb8eee 0x1bd4473802d0fa6 0x4040ad4043819e 0x4fc481c44302ea) (w 0x1bd4475872f1142 0x1cac393869d0e0a 0x10c00580cf061e 0x33c37a88e7005a)) (q (w 0x2cea473c1390322 0x1acc46788bf0b0e 0x1ddc445887b06c2 0x16c428b8579061e) (w 0x5943c145878f12 0x259c3b188550366 0x161c39788a10e52 0x1b8c34e87250e0a))) (q (q (w 0x1bd4527830f08d2 0x64447380cf0b0f 0xd3429941398272 0x2384445898d0cfa) (w 0x14ce13289408323 0xc12412cb11104a 0x288425d82c507ba 0x19f41a686130b62)) (q (w 0x222c28b87890322 0x4e437f848b11c2 0x1c0c18780cf0df6 0x1a943ee4191819e) (w 0x22fa3eec48b0e2e 0x11d411c87170d4a 0x20ac3bb87dd0976 0x5943098b4b0fbe)))) (q (q (q (w 0x15e40f981b30ec6 0x291418248bf8a2e 0x77c0c288bf11cf 0x22fe3c485b10096) (w 0x8042e788df0fa9 0xccc45f85c50b4a 0xd141a38b4b058a 0x222c28b834d0c26)) (q (w 0x27440ae4333805a 0x2c4a080450096 0xfdc23048bf8886 0x2172230c4bb09ba) (w 0x1d3c2e78419031a 0x58c230848b09b2 0xa94309861f0bde 0x1ddc28b88cb0ec6))) (q (q (w 0x6441a3824f1116 0x136646b81390886 0xf0c1a685ef1389 0x1d4c44588cb031a) (w 0x13643ea874d0eae 0x64409c8333117e 0x136600585328667 0x169410088df0b9d)) (q (w 0x1ed2299c5c10b8a 0xd1c20f81a5022a 0x1d9c46981b1069a 0x6340ef843f0916) (w 0x5943ee8460831b 0xa94309861f02c6 0x1d043bb85170ec6 0xb421f8533031a)))))) (q (q (q (q (q (w 0xd1416288e6831b 0x222c3c4834d0b62 0x10fc41284d9031a 0x64409c83cf0666) (w 0x5f437e418d861e 0x22841a6882b0bde 0x1bfc44587df1196 0x18c58e417d8df6)) (q (w 0x228c350870f0d12 0x2d2c0f2824f0b3a 0x1e241a68613068e 0xb40be888b0a2e) (w 0xc3c0678139031a 0x636274856c82fb 0x2ada0beca9102f9 0x1a843a689cb0d66))) (q (q (w 0x12c544815c8323 0x26fa025c443008a 0x222c1a6834510e6 0x5f6187817d0272) (w 0x27ca199c4ab15dd 0x8c4101822b0322 0x184c2d88b4b060a 0x1e2444587770af2)) (q (w 0x646016830f0a2e 0x44522804b13e5 0x215c3c485b1060a 0xb441878191019e) (w 0x33c1a28347058a 0x120a025c13902fa 0x219a0c8c33305a2 0x12e025841f869a)))) (q (q (q (w 0x63c47a85c312c5 0x55c0b48a5e8907 0x3ec039818500c6 0x156c01681ad0352) (w 0x27cc4b381b109da 0xc141a38045007e 0x33c24187890b62 0xa940088345058a)) (q (w 0xb4418787771142 0x5f40258857068a 0xfe548841f0272 0x9620680250499) (w 0x12e19981911099 0x1f4a09cc0b70aa9 0x2cc21041578b92 0xfc187815702fb))) (q (q (w 0x1cba09cc03f0272 0x1c14393872b11be 0x184c19b8b4b0dea 0xb40eb830f0a2e) (w 0xfc05080cf0272 0x55e2128b128273 0x1ad439587bf04b5 0x64601f81cd072a)) (q (w 0x10c126c9431085 0x58407d800b0322 0x11c09c84430082 0x1f4a021c30f007e) (w 0x3ec12641398b5a 0x1f441481b1034a 0xfc06780430272 0x1cac475872e8087))))) (q (q (q (q (w 0x1c1434e81398e4e 0xc3c06780430dea 0x173c1d587d48087 0x2ec05e80bf0ba6) (w 0x1c0c1b4867c82c3 0x2734470868a8323 0xe5453c88db0252 0x9340ab802c849b)) (q (w 0x11e05080470172 0x8042e285a511d5 0x55e2e787d50fae 0x15c568848b08c1) (w 0x48c0a0815d0f06 0x236c0f9819b02c6 0xa945a5856f0ec6 0x184c30f85130322))) (q (q (w 0x29e444587770af2 0x110c1ca85170f12 0x55c05a824d005a 0xc3c0b080a1008e) (w 0x10e01f80cf0086 0x173c3ea82cb1171 0x20fc050817d0fa6 0x10c21f830f079e)) (q (w 0xc3c3d64047807e 0x174c2e787d506d2 0x20fc02380bb017a 0x10c21f83cf007e) (w 0x5861658aae808f 0x29843a687570452 0x4e20bec943069e 0x3544f4817d0e0a)))) (q (q (q (w 0x16f441582751696 0x1ddc30985130b62 0x145c3c487df1116 0x1e0a09cc0a103ae) (w 0x11c09c417d8282 0x4e6187803f019e 0x5b438f892915a1 0x3e429b855f144e)) (q (w 0x1ac0a0819b0a36 0x236c3b1856f03e6 0x64413a8b4b08f2 0x15e4309861f0a26) (w 0x1e24445877714f2 0x10441ca81d70a2e 0x20fc0508157016a 0x11c09c830f079e))) (q (q (w 0xfc0678043087e 0x1a3411486888087 0x11e1a7835514c2 0x1a7434183631645) (w 0x1e242d880470e0a 0x1ddc13a87df1056 0x184c5a580479116 0x2de01480b70a2e)) (q (w 0x20ac1a781990451 0xb2c53985b10b7a 0x17143c487df1116 0x1f4c2e785c10402) (w 0xfc05080b70c02 0x20fc3a48422816f 0xfc05b843f086a 0x1a2a05bc043079e))))))))) (q (q (q (q (q (q (q (q (w 0xd543468689093a 0x1ca207cc275069e 0x3e4393872b161e 0x69402380fb0002) (w 0x184c5a589670362 0x73428b888b0eee 0x24a000c0cf00d2 0x2cc00083cf03ba)) (q (w 0x10c01f80b700fa 0x155c0084001861e 0x2fc187888b069a 0x601f8001017a) (w 0x10e3008b450fb5 0x1df2023c2071601 0x401f89bf00fa 0x21fc03f82d48003))) (q (q (w 0x401f818f0a4a 0x215405840698aee 0xb40d680730292 0x61457089670362) (w 0x10c546803b0082 0x13b429a80a10aee 0xb42c38777054a 0x1e0456d403b861e)) (q (w 0x1f403f84850912 0x33c54885770076 0xee0348001007e 0x2020c07d148d) (w 0x2e40f440698ef6 0xfc01d80a10086 0x104034802d019e 0x2a4401f80010aee)))) (q (q (q (w 0xf0c4a8400191ea 0x1d4011839a8077 0x144032803d06f6 0xf60bd800d084a) (w 0x1fd201fc4830095 0x173431082510612 0x1c6c35384ff1146 0x16743aa80290e86)) (q (w 0x179c396874b0f12 0x2b1437740298002 0x401486c08083 0x179c08989408053) (w 0x1d2c36087890b3a 0x61c16484748087 0x6dc137858f0342 0x228c57c86210a16))) (q (q (w 0x16743a1871b0d4e 0x1e2403187df1056 0x402189be8097 0x183c34740298052) (w 0xccc43a875103ca 0x286c0ea40438bce 0x1f2447a86ef015e 0x10c3778ac50a5a)) (q (w 0xa400086c10e5a 0x99421884288087 0x286c0a6822b087e 0x1d8c0b28abd0246) (w 0x13b442f8515152a 0x11a436087430fbe 0xa4021803f0dde 0x179c06787010e96))))) (q (q (q (q (w 0x207c014ca910002 0x1e242898041007f 0x10600086c10e5a 0x1d8c05581650095) (w 0x1bbc03180d5152a 0x1c043c48513007e 0x1d543a586c1019e 0x1674451403f8002)) (q (w 0x93c3a587890087 0xfc02082d10696 0x2a4401480010d82 0xfe10f89228053) (w 0x2262020c3c30bb5 0x2262025c21f059e 0x4a458b406585d6 0x6c4244857a80d3))) (q (q (w 0x20ba039c4cf0992 0x1d61ff8845021e 0x844107800f1315 0x1fe21a826680fb) (w 0x18d2058c20912e9 0x2a43e340b380b6 0x2f659f897c816f 0x27f2034c0690c89)) (q (w 0x2a405e40bf82fe 0x3e60108078817b 0x364089c1c503fd 0x4e6562872281b3) (w 0x1bd20a4c2bd11ed 0xb920abc72d09f6 0x271a0b6c1d502c6 0x1dc20c8c435087e)))) (q (q (q (w 0x6cc28341a5887e 0x286c27c873483af 0x7fe0e6802d0252 0x1c0a05bc2d3016d) (w 0x806402875909f6 0x1a443a982e910f9 0x1a4445a87528453 0x9464d784de849b)) (q (w 0x96e39784f70de9 0x552132c2550ffd 0x13d408341558ab2 0x19f448e86fc8593) (w 0xba6357868885ab 0x26da199c49710c9 0xc7419bc9870812 0x10ec4d5822086f7))) (q (q (w 0xccc49f839b8e32 0xdee38c837b0fc2 0x1bfc1d5c0e70cdd 0x107e1bd875709ee) (w 0x1d5c27b80bf0dfd 0x13aa1bdc41f06f6 0xb21cdc4a50736 0x1f844ab415d82ba)) (q (w 0x1c6443783170576 0xc5c499441f86f6 0x1bfc1bd871910de 0xdee20f875709ee) (w 0x102c0e382271265 0xaec55a41c78106 0x89e27786930c22 0xec420482f70991)))))) (q (q (q (q (q (w 0x13dc3ab82270fc2 0x1c641bd81c70dfe 0xedc190866e844f 0x89c1bd84ef08a6) (w 0x287454c846685ef 0xc5c1cd441f90de 0x1e5c432439b843a 0xbdc1cd80c1083e)) (q (w 0x1bfc27b8757044e 0x1c641bd84ef038e 0x6ee10881ba844f 0x24ac24f843b0442) (w 0xdee30e830485ef 0x197c1cdc4f70ce5 0x1096190865a8843 0x10c636d84f70d8d))) (q (q (w 0x11863a684f70df5 0x109421081bd11e5 0x11e618e82f70642 0x1bca241c1790059) (w 0x197a242c72109ee 0xc84500839b02fe 0x243c1d484f08737 0x196a1cdc39b042e)) (q (w 0x108407081ed07d2 0xe6c277866313ae 0x130c18e82f70642 0x2a44446439b88f2) (w 0x10a40bf84650752 0x341068485090e 0x10fc34d8211041e 0xbdc23c84c30736)))) (q (q (q (w 0xfa6499839b863a 0x85610a82f70909 0x85420589b71439 0x108210ac39b07d2) (w 0x23ea1cdc4310386 0x8561138215062e 0x15c03180fb15d1 0x1edc2ef89e507ca)) (q (w 0x19f21f4c22b054a 0x93427b86fd116a 0xe3e47d838e849b 0x13bc1c7828d127d) (w 0xe941d183370f8a 0x85411384ef0722 0x10a6278838f890a 0x8a403184f705a9))) (q (q (w 0x10a421f8443005a 0x12143e2825b069a 0x13dc3a94229842a 0x284406d84208853) (w 0xe3c10a83bd0452 0x108619084208453 0xfa42dd42298452 0x113c22d88f5049a)) (q (w 0x24b4264846107ee 0xebc43787c50942 0x89c12d82290576 0xe3c2428215069a) (w 0x93608b89868453 0x10fc08b889d08cd 0xaec20484cf049a 0x12141148861063a))))) (q (q (q (q (w 0x219419b4229842a 0xdd41cc8a0b0fc2 0x127c0dd8383070e 0x9344998228849b) (w 0x8a219bc227042a 0xec4113824d017e 0x71a05fc215066e 0x249c44c41c788d2)) (q (w 0x3041db821f089e 0x8561c88557087e 0x1c9a126c0c510ad 0x16ca19bc9db13ca) (w 0x20c0f6438f93de 0x3ec1f143b181c2 0x2943b081f48863 0x11e655183bc88b7))) (q (q (w 0x12761538351073d 0x2292255c2dd0b09 0x24403c44d98882 0x1556029853381a2) (w 0xefa2acc4fb12cd 0x1c022afc0e51162 0x1fac2ba456d8002 0x914193457b93ca)) (q (w 0x45c2528013099e 0x102c22f894902ea 0x1f3c405824589de 0x4c19345878de6) (w 0x13bc2c3893e8b5b 0x13bc49f45879016 0xae414a45b39016 0x1c2c12245c3857e)))) (q (q (q (w 0x202c2c385b309fa 0x27b423242458f9e 0x154a2c3c4ef0816 0x199c38585b39326) (w 0x202c3e782450876 0x88c1f689f28b93 0xfcc4f943ed89de 0x16cc32f460f8446)) (q (w 0x172427e843b0de6 0x91640587cf048a 0xcca26ac40b09a9 0x13bc26a83a30752) (w 0x197c19085528667 0xad40d244d5848a 0x7da0d2c21b043e 0x88c58645c99592))) (q (q (w 0xfcc01682a50f6e 0x43c0ba87a10c12 0xb2c064840308e2 0x17244a686ff079e) (w 0x10d40d282670782 0xe4437a86f309de 0x187626a8201048a 0x182c25c85b111c9)) (q (w 0x1bec1e184710bb6 0x1bcc277801907da 0x9141c886f50596 0x1bec4f980408c17) (w 0xb2c30583f70806 0x87425186ff07a2 0x1c0412283910dea 0x187437e84d50402))))))) (q (q (q (q (q (q (w 0x69c36340418912 0xb431f878d0dba 0x43c0ba81170302 0x13bc2068a0102c6) (w 0x1bd4244861d0dfa 0x135402084a70722 0x21bc3b882450de6 0x1bcc12284ef0082)) (q (w 0x246a020c4d50402 0x1eac33e80a70c1e 0xb431f805d0f1a 0x58c08781750302) (w 0x95440284ef08ca 0x80402088490dfa 0x9141c886f509aa 0x2bc0538a80834f))) (q (q (w 0x69c1f688f8894f 0x17cc20a83c10f6e 0x1bf412a84eb0856 0x135410080411092) (w 0xfb612283910dea 0x27c4305c8a30059 0x100c08d81150df6 0x17cc20c812307da)) (q (w 0x954275842b0f6e 0x80402088490dfa 0x9141c886f509aa 0xb043fd863e87db) (w 0x17d40d3859d054a 0xf042bb84150806 0xb1416586ff08fe 0x129c1f685bb067e)))) (q (q (q (w 0x212421586fd04aa 0xe4437a804109d6 0x13544028201048a 0x18fc02e88848083) (w 0x1bf40ba8181005a 0x10342e48465014e 0x1f841c383a50cfa 0x1041a6838b0706)) (q (w 0xe4437a86f309de 0x10626a8201048a 0x21aa0d3c2cb067d 0x13562c383ed8752) (w 0x5d452081010db1 0x2c1c12a80c3005a 0x10ac27780af09aa 0x1bbc37083328187))) (q (q (w 0x1c1c19981568b0f 0x212427585870186 0x91402084fb0722 0x117c1d489b68187) (w 0xcce277840b08ba 0x2514328458789ca 0x1d2c15282c10456 0x13ec08d840308c6)) (q (w 0x45c0d686d88b77 0x2bc2dd845f021e 0x13942c3872d0dde 0xe4427781e50186) (w 0x9141c5804109f6 0xf0423f87548187 0xcfc20a82c50596 0x1d422c3c8030bde))))) (q (q (q (q (w 0x5d401645bb8786 0xe0c1c385c88beb 0xf0431687548c1f 0x13ac24482670946) (w 0xad41c8872d0c1e 0x1c74277886310de 0xa7c12a87508c1f 0x14c441b87b70c1e)) (q (w 0x194402d89590a5a 0x13bc43182a50582 0x2cc2307c3910e5a 0x19c432886d90582) (w 0x9542c3852d12b2 0x183c2158b0709ca 0xe44347872d014e 0x139426a458789f6))) (q (q (w 0x91402080c30b0e 0x30c199858689ab 0x30e26a82450082 0x13561ff869b1249) (w 0x15d4183839b0999 0x8a424284d50e9a 0xe44061872f0402 0x135602084f7048a)) (q (w 0x16cc2c3c9a10cb5 0xf04211843710ca 0x1d4c26a848908e2 0x1f9419f824f04aa) (w 0x14b42978803106e 0x8a4165848509de 0xe44061872f0402 0x135602084f7048a)))) (q (q (q (w 0x3940d48b250131 0x1b6c32983211516 0x13544ac839b0ce6 0x80402084f7048a) (w 0x21bc1df44d58186 0xe6c33980db0c0a 0x8a423489b30f8a 0x121402084f70402)) (q (w 0x19ca1cdc2450186 0x13541cd85b38642 0x13dc12280c30402 0xe6c34844d58082) (w 0xe4439784d5014e 0x30c02084f7048a 0x13dc06182010b66 0x802020c2450082))) (q (q (w 0x10ca061c7cf0842 0x10a437e42459656 0x108602084f08737 0xa9416585991409) (w 0x8541db848904b6 0x11a402089650992 0x11841e1822b0186 0x108421f839b0882)) (q (w 0x10a63e782010452 0xd3443088b704b5 0x10a41fb844f076e 0x26cc230839b0786) (w 0x1042108441087e 0x8041148469090a 0x1b1a061c0c30f9e 0x1bca100c6cf09fa)))))) (q (q (q (q (q (w 0x1b72114c70b09fa 0x1d5212dc6ef09f6 0x1bea1cdc6ff09f6 0x1bf2214c73309fa) (w 0x1bfa227c73509fa 0x1bf2230c73709fa 0x1f5a242c75109f6 0x197a264c5e709f6)) (q (w 0x13de33884d589f6 0x8022ccc0411151 0x13ec33e45b38382 0x1ab40cb45e78d1e) (w 0x10ac41185ae832f 0xf0c11589a30aea 0x183e2fc84328c0b 0x91609681270489))) (q (q (w 0x268c230849f131d 0x202c18380c30fa2 0x127c27185b48c3b 0x202c2d984ca8c43) (w 0x30c02086210b67 0x202a310c43f1016 0x139c2da468393da 0x30c0208683093e)) (q (w 0x1884233843f1016 0x86c10e82490c3a 0x113c22084291416 0x16ca124c421087e) (w 0x30c3f684eb0896 0x10a4505861d0452 0x112e21f844f0882 0x614273c9850401)))) (q (q (q (w 0x118421d85f108ce 0x127c26184c70442 0x1f342258489094a 0x10a4114880b0186) (w 0xb421f844f0882 0x112e12484210886 0x9543e887ed03b5 0x18242f98415049e)) (q (w 0x119c273818508e6 0x884230843b0786 0x129424f84c3098e 0x202c06180410912) (w 0x113c22084290452 0x112c1248421087e 0x112e228868283b7 0x1146405840b08cd))) (q (q (w 0x88430e82f100c9 0x76c22584510876 0x8a406180410492 0x113c22084291416) (w 0x1142032c421087e 0x191a032c0650856 0x76e02e8b2109fa 0x11cc306855b1306)) (q (w 0x8044c281850302 0x127c26384610786 0x1940b1844b0912 0x110c214844f005a) (w 0x30c2108441087e 0x114c21040659016 0x15ec3e8420180ca 0x24ac2e1842908c2))))) (q (q (q (q (w 0x8a440580c3142e 0x224c2144249854a 0x10541e0861d0843 0x95414f85970bde) (w 0x188c22782a50fa2 0x113421580c30572 0x1d74100880b0492 0x226403283070452)) (q (w 0x287c15c82eb0c46 0x1943ae80c30082 0x27bc30642498452 0x28424483c308e2) (w 0xa24275844f058a 0x262402085a70682 0xbdc23082c30516 0xa2640580c313fe))) (q (q (w 0x4a414f86b90835 0x269c22783c304aa 0x112e0a580c30f9a 0x48c0c2859b03bd) (w 0x17bc41b841b08e6 0xa7c2cf85970a6a 0x280c22783c304aa 0x112c27584890986)) (q (w 0x10a41e782890fa2 0xbdc1458461142e 0x80412489ff0586 0x1d74152880b0186) (w 0x80603282430452 0x10ac22689a30841 0x22643e8844f060e 0x1043ae82b90c46)))) (q (q (q (w 0xbac179847f08c2 0x202c0328229143e 0x19450f88790186 0x15da124c0c30452) (w 0xae431182490b32 0x30c10081db0493 0x30a0edc22900ca 0x80603282290492)) (q (w 0xa2c0ba879708bd 0xb422182010586 0x1943ae824303b6 0x196061880b0452) (w 0x19438a88650909 0x806113839a83b7 0x13ec3a5871110c9 0x1322113c0650df6))) (q (q (w 0x8a6004800d001e 0x89a121c0411521 0x10ac22a89a3047e 0x30c31181db0c22) (w 0x270c1838065056a 0x188c1e8889902ae 0x30c0208219062e 0x19410082b5075e)) (q (w 0x10411489d6847f 0xffc22089ce8493 0x15ec2ab87068513 0x180c02e8289044e) (w 0x21bc004800d001e 0xb416082a5060e 0x10412482b50486 0x17603283af076a)))))))) (q (q (q (q (q (q (w 0x80402e82eb047d 0x1844278405d80ca 0x17423480bf0452 0x17603280c30082) (w 0x1044788a0b09e1 0xfc4003822c847f 0x100c232810f032e 0x106411381230882)) (q (w 0x96c4e1842b1346 0x200c19f80a1015e 0xc1c2d785ab0be6 0x76c12a805d043a) (w 0x8fc10082cb07a2 0x864311889902ae 0x30c178821f05d6 0x65e03283170082))) (q (q (w 0x65c2ba88a9044d 0x55c11f8201060e 0xbac10c86231132 0xc5c02080c305e2) (w 0x7520cbc21f00ca 0xdd42da42198286 0x270c1a68338847f 0xb2c2d5842b1006)) (q (w 0x55c12a85751346 0x30c0208227047e 0x89e2428065060e 0x1b1a121c3871155) (w 0x25b2124c6d909f6 0x188c11383d10882 0x65c06182290486 0x2542113c0650402)))) (q (q (q (w 0x17cc01683e702a2 0xf0c2d784430bbe 0x15d438686050456 0xa24383857f04aa) (w 0xc1c43281db0012 0x194113820100ba 0x65c0618041047e 0x292c32d415180ca)) (q (w 0x85c261841f0642 0x30c1c3854f098e 0x65c032822702a2 0x130c3f0884882a3) (w 0x10d43d0843f0f26 0xc7402e80c302a2 0x9220a8c065044e 0x47408a8197835a))) (q (q (w 0x1940a88469017e 0x1d2c27d86fa83b7 0x43c08b8196844f 0x2fc02e81db08ce) (w 0x176032815108d2 0x2fc11488b10ce1 0x10ec032815108d2 0x22c426a80c300ba)) (q (w 0x8a4061805d0876 0x1940a88469017e 0x196480830480bb 0x2fe1c580df0771) (w 0x24ea0a8c7bd1569 0x182429d85df0bca 0x12e411d820504a6 0x194303847107aa))))) (q (q (q (q (w 0x1961e1822b0bb6 0xdd43f083b30b6d 0x194427d863e832f 0x93c050890483b7) (w 0x89a11dc3411302 0x251411580198032 0xf4416081db0142 0x11542268849059e)) (q (w 0xaec11d82ef09d6 0x5441d9886f054a 0x30c02e880b0452 0xf0c00c42498082) (w 0x165c2f788370b72 0x9241a3824f053e 0xf44242844d08aa 0xb3c42484eb0402))) (q (q (w 0xaec152823b05de 0x30c02e81510766 0x202c114886f0082 0x13dc06d85e68033) (w 0x80211dc80b12fe 0x253424483c10c5a 0x110421a884900fe 0x279412a8227090a)) (q (w 0x14c441b87b7053e 0x640ab823b0a5a 0xa9415a83b310de 0x174405822902a2) (w 0x89a00cc0410186 0xa0c1fb83c11352 0x10fc0cb81f700fe 0x217c1c38383086a)))) (q (q (q (w 0xdd40ab823b0a5e 0x8a40a88019076e 0x104061805d1016 0x22d427d868e832f) (w 0x200c0cb848505aa 0xe2c0ab823b0a5a 0x641db834d06ea 0x174405822902a2)) (q (w 0x118a00cc0410186 0xb040bd83b709d2 0x16c01681db0886 0x104405801900c6) (w 0x180a00cc05d0186 0x272020c00d001e 0x196a061c1cb0042 0x268420584cf0396))) (q (q (w 0x6602e801902af 0x99a02eca530d89 0x29aa0cbc4230502 0x5c3c341db8382) (w 0x8061f5823d045a 0xe62113c7c5077d 0xe44141838309c6 0xd7c05e42298796)) (q (w 0x167418182a2817b 0xd5c0cc85848477 0x242c112880306b6 0x92612a85d91196) (w 0x94e1ec83d31319 0x96e07880f50835 0x176412982030491 0x232c2f7825b0596)))))) (q (q (q (q (q (w 0x39c32a424984aa 0x96e00c876284a7 0x99e033801d00ed 0xa06010811d15e5) (w 0x1522141c3890a95 0x1ec2161c84b0f8a 0xd4c1ce401f803e 0xe2600c8788863b)) (q (w 0x1192132c35304c9 0x1e21cdc4030882 0x3421d7c0530572 0xbe404640d18112) (w 0x8b600b822c85f3 0x5221d9c9930a81 0x2a843f08149863e 0xf5600c8516876b))) (q (q (w 0x57c1f8823d0459 0x110c20181050736 0xb0e06d82c2847b 0x8b21f3c01912cd) (w 0x28ac406815f112a 0xfc640b8b1e87d7 0x1b5420cc2cb1061 0x108636b841f8d9a)) (q (w 0x88443082eb1431 0x18ec4b786788853 0x20ca225c0e901c2 0x3540ea802f024e) (w 0x232c3e487890a26 0xc24186858e889f 0xaee15d886088a3 0x7d40f9816b03ad)))) (q (q (q (w 0x114e429830483af 0xac615882b30fe9 0x13fc1e3812b12a1 0xab43fa42b38a7a) (w 0xd040248344878f 0x118600c88ca8093 0x14da242c8e50d99 0x13a444e44a584f6)) (q (w 0xc601884fe8973 0x1292261c17512e1 0x7c412d44a5828e 0xe601c805484b7) (w 0x1561ba83ab0771 0x15417588f5047d 0x46c3d040559132 0x36c1dd43ab9566))) (q (q (w 0xc7c2ca44c78716 0x111c50744c98632 0x6ae1e181aa89ab 0x1142271c7f30e65) (w 0x37c56744e78a16 0x1bd227bc7c512f2 0x11044ef44fb894e 0x1cac4f187288a77)) (q (w 0x6b223ac4750596 0x68c3fb45418382 0xb20d1c18f0a82 0x1e2a2a5c0130c2e) (w 0x23f426584270942 0x4c27781ad022a 0x17da213c1bd15ce 0x1cd4372864700b2))))) (q (q (q (q (w 0x6f4525842680b3 0x4c33344278106 0x15d659f81a88997 0x19c2265cae70995) (w 0x132c08384f90026 0x41e2138ae7005a 0x1b92213cae70a95 0x132e50d81ff09f2)) (q (w 0x18ea2a5c3531609 0x21bc193457b80b6 0x211c26c82f31042 0x2902179c441149a) (w 0x10e432a457f8202 0x33a2cac65d0b0b 0x6ac37f4597900e 0x6ae00c86fd0df6))) (q (q (w 0x22ac44c82ef0b69 0x8f60ba823c8b33 0x11922d5cac91401 0xe722d9c02d0886) (w 0x2ab418245b9861e 0x2cbc24a80610532 0x176e08380188533 0x27d223fc49f08fd)) (q (w 0xdf445545e7888a 0x7e61c881f88be3 0xa0a18ec4f50639 0x24f400c428381be) (w 0x627c80008c0b 0x16fa01fc28d007d 0x273c53e400b8016 0x15b600c856c851b)))) (q (q (q (w 0x1322195c0f10655 0x13d447044c98642 0x9610e802489eb 0x12aa061c0d70185) (w 0x35c2aa44ab840e 0x16fe1038aac8aab 0x91201ec0d70079 0x13f43cd424581e2)) (q (w 0x7c400c81f489fb 0x625680008c0f 0x69203fc43f00fd 0x13cc23541a5842e) (w 0x9615f802488d7 0xf203ac44100e9 0xe4411f403d8172 0xafe0578826847f))) (q (q (w 0x1362304c3ff120d 0x302306ca17105a 0xdd402a40c18722 0x19433540558e6e) (w 0x39c16288a90cda 0xb6406784f900aa 0x8fc2cc84eb0856 0xdd425685f11132)) (w 0xab 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486502173637977514081),(1,2435231455098773454858),(5,8633918500243380584595),(9,123160269013145),(12,1572993),(15,824246703007891591),(18,7969912284680717615249),(20,614087780911355069657749913697),(21,309515236545801054768156917789),(22,1425454),(24,1751941491162628111),(27,128451098641342737766514699),(28,112160656187533),(29,13355960682153648021546),(30,8080462120541505069195),(31,1090001416851513549),(32,107212048482320),(33,235852156977199),(35,307039356319764441215623823388),(36,67103500542408130997485714),(37,8966171584196203208917),(39,5760867891106229318638368031113226),(42,344405969217503206105723275023432499011700),(44,579423645094293754432782196774),(46,91282533294900588231122958),(50,319423593227634519713778401362),(52,539785383180780344018467250223),(55,1135007168165797976),(57,9187523502576551821377),(58,1135044011000389858),(61,102266795941915),(62,133603750527158),(63,1139539913509388492),(64,1089987120784138406),(65,16980582593),(71,1139547611231748280),(73,139103993348266),(77,972888032779903124),(88,477437642238345226),(89,85771570872335),(91,4543799525417410464698720420446237),(94,8965694149300729634845),(95,9335065933273478963345),(96,8302025745498340229314),(97,1121515065008398481),(98,107214867234971),(100,139103993389232),(101,12416188481),(103,122058744193152),(104,66496823744058005826723980),(108,106114617417881),(117,1053944579600277547),(118,8120967248),(124,7674638256168789745804),(126,30225064172451068622684176),(127,19730841639),(129,1071953480082661511),(131,123160269168823),(137,106114617442457),(146,3948053628023954858027),(151,9335174032308114620610),(152,10994736874783114616842),(153,10994736881380184383498),(154,8781492448984833335435),(156,10552546536331604877359),(164,1013431975439179921),(168,9335065933273479266464),(169,576487143736950822),(170,1508732266602643470),(171,2040024),(174,1071953479747092526),(176,12765664862993681342475),(182,94909458278089849632407567),(190,4206308037359240093739),(196,168229171789875),(197,168232929886259),(198,9335124479519080595632),(200,139103993143472),(201,73450582456301174027010182),(203,8781713157805590659281),(204,1558304301049856011),(207,3166841946426044148032764345832170247262806042),(209,1135044007845879987),(210,139103993340109),(211,1558308699096301594),(213,73148646198845036336513074),(219,1116958682111180844),(221,16376553667),(227,16711688307),(235,960738189273935737060197679121),(237,16711606447),(251,9335110974767915237570),(252,1139534415481405600),(255,74962034901235487602073643),(256,71032915320553545561235631),(265,14794739153262386675778),(266,9187555032728122122456),(268,1414190210337841178),(275,68010047283621420279791773),(276,626471110792954177688757313730),(278,13423403151),(285,235850814799886),(286,15503999151),(287,76473487368722993284546764),(288,8966189605742276034694),(289,1139547061408768205),(290,37480722280188519098310699),(292,576529479498555483),(294,999919526887243932),(296,940931153109909575861313175617),(297,1013416029836247068),(301,532528),(302,12175328519691929477130),(304,481917599077490726),(305,130857454665913),(306,4722929491653448917009),(307,62870636662092568835793031),(308,128656552321162),(309,128657491845258),(316,6510092336),(319,999919527894032538),(320,1049425035108966545),(321,8301958157414907936913),(324,16711999683),(326,1071984270166999249),(330,76473745632143924931395778),(332,31242786661057945856916022549463013496663725850653),(333,130857387704515),(344,117269494288329120636485649),(345,7890753638867276331900407239794722),(349,1013431426891784386),(351,1414189112973811759),(353,1013431974969450649),(356,869295341785849903),(358,9335174031209609715912),(361,1008926170479853643),(362,70729244699792236700237838),(363,133055135768722),(365,824229104915439633),(367,139104933011672),(370,1071953480081825807),(371,981870489264152590),(372,10552573523844911554607),(377,9187518986886256656536),(378,55501070172588713777039523422826520590),(379,9335174031209676832968),(380,121506505072786),(394,193522167455817),(398,1585335794821455960),(404,136354476007576),(405,32040223802814887383883786),(406,106114684551321),(407,9150593986187239162008),(409,136905037193439),(410,103375628089504463544025158),(411,12323479010009252757518),(413,1116971880478531599),(438,8929278090550621724846),(445,3837386691975181910086),(452,3506368),(455,23018553358),(460,1099011914909565140),(461,15503851696),(469,16980467920),(471,7563957791726800871560),(472,1121520015226912929),(473,76473745663660875314561177),(474,9335065933272002535569),(482,194620672491619),(483,117269494229780675877683217),(484,1842008533760188443),(486,71939646551732716968673474),(487,16242229475),(488,16242262243),(490,3383488),(497,13283268087715086483494),(499,12885434424),(500,15680804434275210166375),(501,71939720383753254484705455),(502,1121530462735163601),(504,104581012674759271492616218),(506,1013430877135913114),(509,931039717589282765552942252104),(510,197920146923592),(519,138553498976385),(521,1558308700170182715),(524,1558308700170182682),(526,8781708652556762611883),(527,12766200861178796597274),(528,12766236898774325051418),(530,136904298930358),(531,1008928925030998144),(532,70730462468696605116137666),(536,13283268113554750627938),(537,1639378441399271468),(540,157234122432526),(549,10552551026193109098555),(551,316944992512378126460998926362),(552,15052993577442018426946),(553,6936831699963037726547885166968842),(555,133606435250374),(557,4722659249284238778382),(560,3408064),(565,563016481593196636),(567,114852675792885822756905011),(570,916148777717326163484651348018),(572,589327468968544112349980000416),(574,1094498417932353582),(575,1139547611231699154),(577,12953460782),(578,12618554831199376441414),(586,15090724718074006839310),(587,76473745641151674814431437),(589,297140974714950986839901093940),(590,1585337444088897613),(594,4021867640759964278818),(595,864759304283488283),(597,30226576958603994689978378),(601,8191340768109532520602),(604,15906717917),(607,576527280542253112),(609,15503581354),(611,9335065933272942092441),(612,76473487373226592777552025),(613,74962034901242087692312619),(616,842273192386732123),(618,1058470170803527855),(619,563008783400542222),(620,136904701509808),(621,2028481146123219332925068228788258),(625,8634112177563386011744),(627,30226724559578181727961098),(630,3539072),(634,68725987016733),(635,75263934305752916883120273),(637,981890280205058075),(638,563016480385105985),(639,213859441065994),(640,13651153631026661179442),(641,216058464321546),(642,218257487577098),(643,1747451634491162658),(644,222655534088202),(645,224854557343754),(646,1842027226665943074),(647,1896072624640409638),(648,3481903),(649,3514655),(650,3547451),(651,3383424),(653,1769969632628015138),(655,3547409),(657,166029410197518),(658,1094498968359362743),(659,3416349),(660,3514653),(661,3383583),(665,36558171682005433899783182154179158156),(666,3547423),(667,4021867631414115401762),(668,1805998429646979106),(669,136904701657254),(670,3187043),(671,3186983),(672,16711606438),(673,3186987),(675,183624683593798),(676,8302034753245873963161),(677,576529478290464827),(678,2515266406971510306941989988876316),(679,139104597278925),(681,16711876761),(682,4462667441652123926058495919726737),(683,122060556427459),(684,8120705080),(685,3547439),(687,68010194857576208979402897),(688,3186995),(691,3350835),(693,3689637076457633447970),(694,614087780911395617997314596928),(695,70372704010266),(696,3947868970543292301326),(698,828762945340530714),(699,15705358563),(701,12214992911),(702,130872972058111075510771726),(703,8781704123665415012527),(704,3547457),(705,3285353),(706,1288115265535959054),(707,16711876760),(708,3318109),(709,14942313105852063088706),(710,124804368777350),(711,15052993570294320398402),(714,1288131758479573006),(715,9298276029017403957431),(716,626472622319213121993053012187),(717,19194404878),(718,3514703),(720,3187027),(721,1121529913046376658),(722,80273610948643),(723,129207784661197),(724,576511335945879578),(725,8781663605563829272752),(726,8265145767050023076014),(728,3514711),(729,127557308907566),(730,73148646162831639393763532),(731,9335142501614104477897),(732,1585337445699559516),(733,9150638968851158327395),(734,3514715),(735,34760307036575886028849162),(736,80273610948709),(737,76473745632143925266890897),(738,1035908187906162790),(740,9335110970918752059586),(742,576523981134979160),(743,1089951383434608754),(745,702641815480746012),(748,576510785586020422),(749,123160269086849),(750,66526963761232),(751,3481959),(752,1558304301117038618),(755,1094503917638443174),(758,119857236893723),(759,3416427),(760,1139547061408719053),(761,3481963),(762,1450030),(763,3947868971642804027406),(765,8302034738949739716753),(767,492749472505919006510441782560105035022370),(768,1053922586415644778),(769,657604719695413264),(770,12282232961),(771,21475369008),(772,76171514186254063291007152),(773,183630119624778),(774,1135044011000389808),(775,1747464832456163372),(776,9335128985317597126850),(778,3449209),(780,4496506894),(781,68725987041360),(785,1139539912905294018),(786,70375254491216),(787,1135035764461666505),(788,1139539913844850889),(789,1585320401054597185),(790,1666395641519816795),(791,136354476007629),(792,15090940898555118239778),(812,106394770402078996147732577),(827,1842008535437951003),(831,183632468197390),(845,9187537022178238865602),(854,15503999159),(857,1441220608355999797),(861,14020966716625669070901),(862,117269494144196338226946082),(865,2028466285401991316189842206113819),(941,196819561537571),(942,121510599205058),(943,1360122824748253201),(945,8590467120),(946,157788509052976),(948,1008908577555570715),(949,1094503917638443208),(950,15839518928),(951,576514084523163665),(953,563016481593032760),(954,1044962122311065775),(955,70375254458448),(956,4722884455657577693222),(957,16308986039),(958,1499314),(959,1117020815726682324),(961,513465336591704108),(962,106115154460833),(964,3506304),(967,826975986577288458441941598242),(968,13208693013371295645766),(970,157236270161934),(972,3689758688492523159586),(974,1008908579233275962),(975,8154325639884241059904),(976,139103993397456),(977,8302025745496863408282),(978,2028478672963555933725056765018140),(979,122607828852878),(980,1139541563380875466),(983,136905573990601),(985,3514721),(987,3481935),(988,70375657046030),(989,12953518240),(992,873801142584434822),(993,12323478983612450865166),(994,1013431425616593053),(996,3416379),(997,1135044007845888183),(1001,981864992377716826),(1002,1134987379708313724),(1003,864771402066083904),(1004,1008886590141939808),(1005,837749804301860922),(1007,3440768),(1008,1139534415615557826),(1009,8781690611216795689003),(1010,3449175),(1011,3383639),(1012,100065357152390),(1014,1139532216458084546),(1015,136354475720793),(1016,3416445),(1018,14315123807345938333762),(1020,1139547611231699122),(1022,3383631),(1024,12349530158),(1025,3416411),(1027,138555109933185),(1028,1139547611231748312),(1031,136354475720833),(1032,999920078253408331),(1033,15772401710),(1034,1089997568291422291),(1036,1008926173768187931),(1037,1071962826468614286),(1038,1035930179346415643),(1045,3449203),(1050,8929224051753676865738),(1051,3416435),(1052,11142315338119445266446),(1053,1071971073476985015),(1054,1418704259755442268),(1056,1425423),(1060,139104597401820),(1061,1013431975439237273),(1063,183623408468015),(1064,9335169527061367455956),(1065,30226503171627699851771914),(1066,576519580135342127),(1067,122060489121946),(1068,1630361895557636173),(1069,1612416766616289350),(1071,3449191),(1072,1013431426891710658),(1073,15973843152),(1074,1121520016837673154),(1076,8634112159971199967296),(1078,83572682735750),(1079,123709286916290),(1080,133603213631654),(1083,1013431976714641568),(1085,8389140528),(1087,133605831123122),(1088,8966135555399117086874),(1089,100067236249615),(1090,481935743770640398),(1091,1094501715594903735),(1092,1414189110826057739),(1093,70375254491224),(1095,901329760961706433388141428779),(1096,1558304301049856059),(1099,1099011915513651410),(1100,8634076146574324023500),(1101,175930249584696),(1103,7505387856700126030729720984199195),(1105,183625354657839),(1107,226507985788976),(1108,1892574),(1109,1139547061408727245),(1110,3473536),(1111,2744448),(1112,1013429226861772953),(1113,130853695725649),(1114,1558304301117038621),(1117,8590319642),(1118,1639378441399312428),(1120,1099011914909311159),(1121,2842752),(1122,130857387704518),(1123,15772426459),(1124,70373710807054),(1125,3408000),(1126,136904701575321),(1127,122105197422654854925770786),(1128,32947139672586426409041964),(1130,122408351372412926619615298),(1132,12953510066),(1133,70372703944730),(1134,100065222598737),(1137,1094498968963309715),(1138,1540294300586934342),(1140,12282282137),(1142,1711436585998639196),(1143,13208386729564038815782),(1144,133605831155925),(1146,1925342),(1150,136904768684215),(1151,1013426478418247825),(1153,12282355882),(1157,576519582350270546),(1158,188023401283666),(1160,12282372262),(1161,106115154460838),(1162,96218677125262),(1163,8966176092743431454914),(1164,57495885390120745179905880672369655842),(1165,40686628061198),(1167,76473745663678469178458306),(1168,1139547610829095096),(1172,1823994136123162639),(1175,1071952929722867854),(1176,118759538032793),(1178,6752084845060675821594),(1179,513465336927248428),(1180,9298276039463033012434),(1182,12953510048),(1185,68725987041368),(1187,1139544312226996437),(1189,172629432950834),(1190,1139544312227045589),(1191,2454431560583041301546289728946210),(1192,1630361895557619754),(1193,136905037242576),(1194,30226244885682721344733194),(1196,19193348113),(1197,12953264273),(1198,139103993274569),(1199,68727262158939),(1200,28723388481),(1201,8633918497494601515146),(1203,8590467128),(1204,238052857880624),(1205,43985431379985),(1209,1558314197728321565),(1211,1013431976714281105),(1213,32438747480093),(1215,157236269916174),(1216,76472749431397802879500442),(1222,576524531696156754),(1224,68727597850716),(1225,1121515617918664857),(1226,14020102025498824892461),(1227,70374851321870),(1228,130857723044039),(1229,1878051077896093722),(1230,12349530163),(1231,3689758688492523151394),(1232,16711876791),(1234,8590147601),(1235,1139539913509126318),(1238,175934276608065),(1240,1558314196654506013),(1241,1135044011537137865),(1242,127005942538415),(1244,4575283464424284061730),(1245,15503646873),(1246,8670987639222433071242),(1248,1071983720075436230),(1249,9335169527061367455961),(1252,108816532174561988607492168),(1254,9298212957725321977899),(1257,1121523865061171353),(1258,136904701657304),(1259,8302034753247082201248),(1260,1878064273109434418),(1262,133055739748498),(1264,108208048433055081740124230),(1266,183625354706958),(1267,1099011914909302966),(1269,1008892084880891931),(1273,126456722677824),(1275,8634076146023963771018),(1276,1540297599927197778),(1277,15772401839),(1283,1504261105521393678),(1284,16711999671),(1285,1958115),(1286,1035927977571737699),(1289,71939720383730712281735334),(1290,168229171830835),(1291,136905037242544),(1292,70730462473201304657821890),(1293,9150639005139001606187),(1295,116562259886225),(1296,8191345281055680061597),(1297,13355929156955920621615),(1298,136354475475033),(1300,626472622208456088108913655961),(1301,128658095595687),(1302,15503966383),(1303,8302021228151058964634),(1304,1950129011758063633),(1305,3689646080907572207626),(1306,562985691509047338),(1307,1504258906900520977),(1308,8929061901823173083271),(1309,999919524135018579),(1310,1134986279256858705),(1311,702640713217220636),(1312,8781704123664945242278),(1313,8781704123664945242151),(1314,138553901154375),(1316,833234658661392472),(1319,1818670),(1320,981886983817609243),(1322,1062977070509433008),(1323,1116992771535577203),(1324,133056142180535),(1325,1711436585662947419),(1326,1504258906900275214),(1329,196819494387750),(1330,1135044011537268920),(1331,123708011577497),(1332,576524531696025650),(1333,12349530287),(1334,12282355865),(1335,70374851567630),(1336,70374851567633),(1337,576514084724908058),(1338,138555110088899),(1339,1288149350664855566),(1341,599233709661055669743544385550),(1343,123315045737123898500644930),(1345,136905037242535),(1346,1914089222441812010),(1347,1751936542890541083),(1349,1121530462734844057),(1351,70375254491153),(1352,1818799),(1353,1135030259722166361),(1354,6510092344),(1355,138548129792015),(1357,8302021228151058964507),(1358,1013430877135978650),(1359,172627285393437),(1360,8302034753245873905809),(1362,11289970387392815120435),(1363,75263934305757314929655965),(1364,213862125977699),(1365,1013431976445870225),(1368,129758144364720),(1369,139103993200816),(1372,1071986467646333073),(1373,1414189110826254383),(1374,94904883147789598147837994),(1375,576519582752784426),(1376,4722884455657577725994),(1378,157236270161967),(1379,247607957531410640065261748239),(1382,58829979476015),(1384,10552672619533012271118),(1385,70375254458385),(1386,136905171271825),(1387,1071957328440713358),(1388,70373106638865),(1390,15637872823),(1391,1932103070188789786),(1394,16711876792),(1395,12953510063),(1397,1117015865373171770),(1398,136349106503695),(1402,136901480038553),(1403,1071984270166999217),(1405,1558314198265192477),(1406,1071957328373358734),(1407,100953497278563250831335471),(1409,9335174031210079535316),(1410,576514084792131643),(1412,1139541007517171728),(1413,203417369329699),(1420,9335052420824926757018),(1421,11806735941479722131503),(1427,103371348922331846358655064),(1428,9335169515515353694236),(1431,123314123386407213708361757),(1432,1004417078395084945),(1439,98414881103898),(1442,576519580135317530),(1445,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac1f485af0609 0x15425784b10cd6 0x13ac1db81fd089a 0x33c11f859905d6) (w 0xdd444c82c51152 0x54407384ad0be2 0x155c44c823f05d6 0x15625685f106ea)) (q (w 0x19425784b106f5 0x138c27582d90856 0x8ac39a85990b6a 0x1cdc40385f10e66) (w 0x11ec3c2406589f2 0x26c51241fd8c0a 0x15cc2d88305060e 0x7ec11081d1011a))) (q (q (w 0x12042a7818503ce 0x238c54884cb03fa 0x1c2c3028065059e 0x1ccc11582c50dca) (w 0x201c47a857709f2 0x4e2032c8a9019e 0x2a40ea85730a26 0x79c37284cb0d0a)) (q (w 0x23d454886b703c6 0x1c8c0838597019e 0x17c40328898811b 0x12204dc5db03c6) (w 0x15dc04d88e300ca 0x176c0f381e31152 0x33a032c5db11ea 0x196032809b820e)))) (q (q (q (w 0x19440384270b2d 0x26c27c808c80cb 0x41c548406580ca 0x3ec0c28912811b) (w 0x156c28a81591576 0x26c2cf8a368137 0x1d4445481ff0e96 0xcec06786ef11ea)) (q (w 0x1ce4328808d0d82 0x25ec347409b820e 0x23d40ff809b01ba 0x41c06786050dde) (w 0x165c0f1808d0d82 0x78c2cb409b820e 0x2dc39140a9820e 0x3ec4ce8058816f))) (q (q (w 0x119c1238a1f0242 0x2dc1bc87ed081a 0x5fc0f384b90d0a 0x1b9426587350372) (w 0x23401680a911ea 0x33c2cb84f90e16 0x26c032834d020e 0x196279867280b3)) (q (w 0x12e40bf840d08cd 0x1c8404dc2210576 0xdd41b9837109e6 0x2a602c8391019e) (w 0x1c741b983710135 0x19204dc0590152 0x23d404d406581ce 0x19c204dc0590722))))) (q (q (q (q (w 0x10a2054c05901ce 0x87c43b83b911ea 0x1c7404d80a913ae 0xee2054c0590722) (w 0x19ca05bc39100ca 0x19439089d70632 0x26c05480b709e6 0x2a602c8391019e)) (q (w 0x231c02c40b783c6 0x226447188aa819f 0x15433840498092 0xe4405480cf01ce) (w 0x8ac335405580b2 0x165429787e5060a 0x304016830700c6 0xb1402a804b1522))) (q (q (w 0x22a406785770092 0x155c07380e1016e 0x26c02c83910152 0xbac3118a188093) (w 0xe442ab89d7056a 0x2a41dc805583f2 0x12404d80590722 0x26e07082528093)) (q (w 0x26a054c9a5014e 0x2a4319409b92fe 0x3a407380490cca 0x19433840a980b2) (w 0x196054805901ce 0x1f243a382bf0dd1 0x95433640a98a5a 0xb405488a3016f)))) (q (q (q (w 0x282c22184410a4a 0x25fc29887b709e2 0xcfa054c2c50cde 0x14b440180a9016e) (w 0x195433280a712fe 0x39c02486648153 0x120c3f140b780b2 0x1341598037005a)) (q (w 0x8ac42987f50cd6 0xcfc1ae8359055a 0x95445a896b1236 0x195c33686690c66) (w 0x14b42f788030a62 0x26c27780a70c32 0x38407480a9016e 0x195402c804901ce))) (q (q (w 0xde02c80e101ce 0x16447a83ad0755 0xde01b804d80ca 0x13bc1d681b91075) (w 0x4a4336409b80b2 0xc1c53d85ed03aa 0x119a054c469076e 0xa9405484e915ba)) (q (w 0x14c43e487b7066e 0x39c02485950a5a 0x26c454805901c2 0x2b9c016817f0372) (w 0x13401b806503c6 0x18e4221881a806f 0xdc02b806300b6 0xde49e805901d2)))))) (q (q (q (q (q (w 0x1f2a024c8af066d 0x13601b81bd0106 0x23d43a9899d0bed 0x41c04186f100c6) (w 0x16601b81bd009a 0x61439a82610dc9 0x3ec02c82c911b2 0x6b408388f5009a)) (q (w 0xb2026c037037a 0x24f2026c04d011a 0x13601b804d0762 0x13401b80830345) (w 0xa242208608809b 0x6f402681a880b3 0x11d440a4037806e 0x1bd2026ca69106e))) (q (q (w 0x19600c872900d2 0x1a621b819710c5 0x352046c26b0525 0x244204dca7714a2) (w 0x29c33c40a9821e 0x33e4018890816f 0xb206ec06900fd 0x2b3436a40e18f4e)) (q (w 0x40a083c6cd0d8a 0x1b72081c17309de 0x6437a863f14e2 0x15dc5158a128273) (w 0x6e60b8819789de 0xd2a0dec1690c89 0x2720fcc34713ba 0x264c4e941fb804e)))) (q (q (q (w 0xbc43ae83cc83fb 0x91e43284ce83ff 0x94e182822b0da5 0xe741d082ab14fd) (w 0x1aec0a3850684c3 0xcaa135c1f509c2 0x74401982898282 0x8dc0cf42ad83a6)) (q (w 0x21c0a280cc833f 0x84c2c785210a1a 0x33605d8a2e810f 0x13da0a2c27b0f49) (w 0x232109caa7057a 0x1f82046c2b700a6 0xe1c0e288b103f6 0xace174802c83f7))) (q (q (w 0xe8c1d389310d99 0xe2c01c42b78722 0x45c03c4039870e 0xe61d383a50072) (w 0xe9401c811700ed 0xe8c1d3809d074e 0x221403f87148073 0x34007860300b6)) (q (w 0xaee05382110012 0xfdc37d89f307c1 0x7dc42f82290782 0xb5429785b700fe) (w 0xe4431f805b12fe 0xe941c38383069a 0x25fa0fbc7e10716 0x18c2fa42298eca))))) (q (q (q (q (w 0xe4415d81f70452 0xadc00c8387069a 0x229a01cc03902c6 0x6401c867d07aa) (w 0x119201cc1630716 0x2741d284ef023a 0xe61d183a70072 0x7de1c586810fc1)) (q (w 0xd341c882bb0fc1 0xe20fbc1f7070e 0x9c15b81f70042 0x17b452840278072) (w 0x9c1d381fa8073 0xbe40e2809883ef 0xe9c1c581f7001e 0x196a013c0270746))) (q (q (w 0x7de01381c5806e 0x7ee1c880270cc9 0x6bc0ad81d90135 0x13bc3d3810100ae) (w 0x25fc32a40a98152 0x2a4016815b80c6 0x643c485130cb6 0xe441c5802703ee)) (q (w 0x5b40fa402783f6 0x13b428a858105ce 0x6446183f08153 0x15c031815c82db) (w 0x23fc2af415d89de 0x7de160855e835f 0x1e2428989590c75 0x253443783aa83f7)))) (q (q (q (w 0x21bc3b64229886a 0xaee533865a856f 0x1f425184e5056d 0xb215ec1e9006e) (w 0xe441e581b9020e 0x15da083c03713ce 0x279c03e81070452 0x1f60f482bd006e)) (q (w 0x41e0f480370575 0x27436584c90da9 0x71407386c50ae2 0x45c08c802d00c6) (w 0xdc083816302e2 0x1f41c8803903d2 0x18fc57e802c80fb 0x41e02b86c700c6))) (q (q (w 0x3820b8c3c51319 0x3863ca8ac500ae 0x1e2428986650cb6 0x1f40f380190722) (w 0x10d44a685c88373 0x6e60dc865c83d3 0xfca114c1e700f9 0x15dc08d810f045a)) (q (w 0xa441cc807100f2 0x7dc10d821f0516 0xe4427784e50376 0x8403e80db004e) (w 0x2bc59f40798372 0x83c38386e1090e 0x114149411b8422 0x23fc029808d00e2))))))) (q (q (q (q (q (q (w 0x1e44a6811b035e 0x1f406d80270722 0x6e401082290032 0x22c40458096808b) (w 0x8402281a5035e 0x1f40dc80db004e 0xe4411480190236 0x1db421d88b0808b)) (q (w 0x6e406d8027077e 0x167417a407180fa 0x1b8a03cc05b0a26 0xb43c4807900ca) (w 0x16c024828d07d6 0x115422c82a50032 0x2c24067846080f3 0xb1403c863d0c8a))) (q (q (w 0x253404581e905fa 0xea443782b50946 0x13bc08d804500e2 0x640dc80270722) (w 0xb2022c07d0452 0x29b407080dd00ca 0x1b32032c4ef14b2 0x6c4032863b14e2)) (q (w 0x1e24289813903e6 0x19600c84ed0b02 0xa8414f82d9133d 0x18f4038805b10de) (w 0x1b8437186970dce 0x1e242ce81b900ca 0x11411480190722 0xe6c02b804880cb)))) (q (q (q (w 0xb040c083ab00ee 0x6e406d80650042 0xe44114801900fa 0x1c6420986e080cb) (w 0xeac03887150e0e 0x11844018065054a 0x11602282290722 0x1b32032c77d0841)) (q (w 0x6b432d407180f6 0x196a03dc11500f3 0x70432d407d91fa 0x1ec490408d8642) (w 0x55c199808d0642 0x1a2c053806480f7 0x5a45988634811b 0x144c3b1815b12fe))) (q (q (w 0x12415280630f12 0x240c356802d00c6 0x25fa024c0190722 0x1d8c33c816302ba) (w 0x144c1e881d90092 0x5b2024c0190f12 0x1ab41594097894e 0x19e453581231582)) (q (w 0x29c0d881df0d1a 0x95403281f30142 0xf4404b8049011a 0x1e2428985170af2) (w 0xe4423088030032 0x7dc0de802c8093 0x6c4366866514d6 0x1c1c37a81f30ec6))))) (q (q (q (q (w 0x6428b85790092 0x11426981e303ca 0x1ec01388ab0722 0x1d8c04f865e8093) (w 0x3240b181170232 0x1db417d83cf075a 0x1fc00c88511386 0x1240f184351092)) (q (w 0x11401383911156 0x84403f402780f6 0x1fa2024c39103d2 0x83c006800f0a4a) (w 0x1b32032c2110012 0x76433c815d12fe 0x16ac251887f1182 0x1e243b1851302c6))) (q (q (w 0x9c27780650032 0x1140f181e50722 0x25fc4ac810680f7 0x129c33e87890a26) (w 0x134c03d807f8dea 0x7941c884ef0032 0x1fa03dc04503c6 0x1fe00c84ef09a6)) (q (w 0xfac23e88871635 0xe6c0d8821d0582 0x16040b181f30b56 0x1fc2bb84ed0ec6) (w 0x13bc024806500f6 0x641c881e5004e 0xada013c04503c6 0x9c10f82170876)))) (q (q (q (w 0x1b3405b80d4804f 0x8ec4cd404580c6 0x18c12a84610712 0xe7c0cf839c8093) (w 0x15e42e381f503e6 0x196296852b0a4e 0x1a3c37780a50151 0xdc380801909de)) (q (w 0x1c0400c893480f7 0x1ec1c88739006e 0x1b6434786ef014a 0x1a3c37784391082) (w 0x1fe23489b280f7 0x23613782770829 0x25e50b828b09b1 0x1ba2034c5a700d1))) (q (q (w 0x1b52054c6eb0786 0x20f40ea40b7941a 0x33e2f583fc8193 0x38600c89f31191) (w 0x382083c14910c1 0x38637a86fd04aa 0x14ea08ac2ab0c49 0x102403941179506)) (q (w 0xdcc430874d10ca 0x1ce1a6871106ea 0x46631986430585 0x1d0208dc44315ad) (w 0xf641e987250c5a 0x55e18783048293 0x6b2026c04d1195 0x1c51c411d823a)))))) (q (q (q (q (q (w 0x2a8414788b0800f 0x9c1da415b877a 0x222c25b895e82db 0x98c267419f92ce) (w 0x12440b841a58816 0x95428487990baa 0x2544351417184ae 0x242a0d7c0f101ea)) (q (w 0x1b5a0dcc357058e 0xe4400941bd806e 0x212c430854883ab 0xf9c37f41df8722) (w 0x16040fa86fe83d3 0x7d60de801909da 0x7a2114c4790775 0x26cc11341e9837a))) (q (q (w 0x1b0c06a42278642 0x754395806312d2 0x1afc3a087170d4a 0x144c276866f0dfe) (w 0x8b60de80190f12 0xb04072815b01f1 0x1c640b181690c9e 0x19bc0de86ff0d7e)) (q (w 0x1d540d9822d12d2 0x6f400c84ed0dfe 0x394555415b83d2 0x1afc0fa81690c9e) (w 0x56c19081bd0dfe 0x87c0fb41f58cde 0x28c4254834d0c9e 0x8b454587570d76)))) (q (q (q (w 0x6c40ad81f5004e 0x13b43f8857903d2 0x1afc38c88cb0a2e 0x19bc0de86ff0032) (w 0x484045877e82b7 0x7400a801f037e 0x5633780d702b6 0x1da00fc0d70a65)) (q (w 0x22404885cf002a 0x88200ac66f01ae 0x233c011858b05b2 0x2a540d881b3012a) (w 0x1b5c00f8051002a 0x1c642aa89930eaa 0x13b438b896902c6 0x35405087410d4a))) (q (q (w 0x35c28986bf00c6 0xaac15382a50cde 0x1cdc1ce834d0eee 0x56c00c87890f66) (w 0x26200ac1bd0dfe 0x5c012401f8196 0x741d780770442 0x3e200bc0d70e32)) (q (w 0x5e00b85cf00a2 0x5400f80890116 0x58c39b8777054a 0x1bfc0ad84ed12d2) (w 0x19bc06b81bd0032 0x22c50f8016802b 0x7c06b87190112 0x19bc06b8015060e))))) (q (q (q (q (w 0x1bfc276896902c6 0x13a00ac1bd0032 0x2cbc467851d010a 0xf2428484ff0b1e) (w 0x213c14f8231054e 0x5e051816500c6 0x1aec26f82e3010d 0x1fb40c8836c803b)) (q (w 0x454153801d0eae 0xd34176888b0c4a 0x5c12783470696 0x29c21c872b0dda) (w 0x58c05080150d1a 0x15e4031896901aa 0x14a4289859d0fe2 0x1e24465851709da))) (q (q (w 0x1c643a087170d4a 0x1bfc39b80190d7e 0x19bc0ad8013037a 0x2b6435f401580d6) (w 0x193c0de86ff0032 0x110c4974015802a 0x760c68848802f 0x19bc36b8a6d0029)) (q (w 0x130c201841c802b 0x7e0ba84ef047a 0x8e085810d0001 0x259a012c1f107cd) (w 0x13e0f88019096a 0x902028c1bf1369 0x93c44f4077888a 0xe041628347010b)))) (q (q (q (w 0x22e05080879632 0x245a048c1690c65 0x1fd204cc3cb0b4e 0x1352051c34f06a2) (w 0xe82065c211041a 0x1540a840f989f2 0x1b5202ac375004e 0x814427410b806e)) (q (w 0xdc20741158406 0x71400c41218032 0x56e1ba8a9c82a3 0x1b120c6c4870029) (w 0xdd42ab41bd806e 0x61c0e941bf804e 0x60c160822883a7 0x5440bf8a668307))) (q (q (w 0x20c09041518032 0x54440781510032 0x106a00cc019006e 0x2692090c12d04b2) (w 0x187c237412d8032 0x6428b856f0b52 0x5fe01381ee82a3 0x30a0f4c0191175)) (q (w 0x640fd40c38642 0xeb408f809c83df 0x2760e583a9099e 0xea41f684c500f9) (w 0x9c0f5407d813a 0x47e00c8788813b 0x1f603e83a915c9 0x1b820e5c1470a6d)))))))) (q (q (q (q (q (q (q (w 0xe44383864314e2 0x1f0a0fac86f0032 0x75a0fbc6cd0af6 0x1a7428b8579150e) (w 0x2bc39687250e0a 0xdc09c8019025a 0xeb41d489308453 0x1f41148633045b)) (q (w 0x267c14f407d8722 0x1e2402d859d0542 0x1b8c37386970c7a 0xb641c882a500fa) (w 0x7ea03ec01903ea 0xe440fac01900e2 0x643dc407d80fa 0x8a6185879883f7))) (q (q (w 0x5c411dc4570029 0xa7c11182250606 0x1b6c3c4859d0542 0x1b4c34a86d10d92) (w 0xa9431d805b03f6 0x7da0b8c019004e 0xe440b887890b3a 0xe443668019054a)) (q (w 0x197a0fbc22d02e3 0x8041e84225806e 0x21c408e877507e6 0x5c4086807d09de) (w 0x16744f2866a80fb 0x7dc152807d0f12 0xb6a03ec01900b6 0x1f401642018032)))) (q (q (q (w 0x7dc0b882250402 0x263203ec1f70c66 0x7de00c82cb0916 0x8060568257067d) (w 0x5203ec2c100f9 0x11a41e842258796 0x90600c83a0845b 0x5212bc0190739)) (q (w 0x642604259893e 0x9de00c84ba84c7 0x52145c0190979 0x11a416b428d859e) (w 0xa461688014851f 0x1372159c01909c1 0x641cf42b58032 0xaee00c84de856f))) (q (q (w 0x520c7c18f0029 0x640f942bd8942 0xafe23483ce83e7 0x52163c0191115) (w 0x24e400a42c99102 0xb4600c876e859f 0x176216ac46910a1 0x6428b42d78032)) (q (w 0xb9e00c84be85b7 0x13b2174c01907f5 0x643ef42ed8032 0xbd600c88ca85e3) (w 0x242a17cc0191159 0x251c00a42fb8032 0xc6623485b485fb 0x52195c4691069))))) (q (q (q (q (w 0x642e642cd859a 0xcde47880148667 0x5219dc0190eed 0x643bc41938326) (w 0xd6600c898c867f 0x521aec7f90029 0x6431243718ed6 0xde653a801486e7)) (q (w 0x52047c08f0029 0x642b7437b923e 0xe1e00c88c88707 0x21521ccc4691451) (w 0x64560439d8032 0x54e00c8152873f 0x2d2a1d0c0191609 0x6453943a38032))) (q (q (w 0xe9e00c88da874b 0x521d4c0190cb1 0x11a401f43ab912e 0xeb623485f0807f) (w 0xa2040c4690101 0x12c00a40298032 0x5400c80bc8097 0xdb6234836c817b)) (q (w 0x1272121c4690485 0x644b443af8032 0x8fe234823e8763 0x521dac0190af9) (w 0x11fc00a43bb9606 0x6ee0dd80148793 0x521e5c8090029 0xecc00a42f785ee)))) (q (q (q (w 0xf3600c845a8767 0x521e7c019089d 0x640eb43d18bce 0x92600c824883af) (w 0x2afa1eac019132d 0x642dc43e78032 0xfae00c854a87d3 0x15d21f6c46914c9)) (q (w 0x11a40d543f18032 0xfce3bd80148357 0x29a21fdc4690991 0x644ca43fd8032) (w 0x10362d180148807 0x9920fcc46903f1 0xb7c00a42658032 0x103e00c8a6e85bf))) (q (q (w 0x192130c01904c1 0x6413540658032 0x104e00c8ad884d7 0x2a3a20ac0191689) (w 0x64064441d8032 0x67e00c819e8193 0x13623480190099 0x1a0a4c4690291)) (q (w 0x11a4113400788d2 0x108600c8ad2844f 0x520dcc0190371 0x64128407780ee) (w 0x5604c801484a3 0x2a8200cc019115d 0x5c41df4099820e 0x5e402c41078772)))))) (q (q (q (q (q (w 0x2b7c08f40598106 0xf0c542408386be 0xc3c396417185f2 0x61c55d41798e46) (w 0x47a213c2ed0a2a 0x10ac15a44298b62 0x113e18382c6889b 0x115633c830709e9)) (q (w 0xa62197c21b065d 0x1b2434a86d1062a 0xc6214cc24106ce 0xa6218cc89905d6) (w 0xbb408f85350b62 0xa6618386790db2 0x254c36980b71391 0xc64178803f10be))) (q (q (w 0x125a01fc4ad0da2 0xfa18cc623087e 0x1b44155858b0bd2 0xc641b183670d92) (w 0xc1c12082a50532 0xd3433c83550d9a 0x264c32d403f8d96 0xfc27784970633)) (q (w 0xa941a686cb0532 0x171a01fc3070482 0x113c01f829985b6 0x97c1be832a807f) (w 0x90c4584355843e 0xfc36786cb0642 0xbac195403f8cb6 0x13d436743418682)))) (q (q (q (w 0x109436d8679060e 0x10ac52a4363807e 0xfdc43d82b502c6 0xd7c0ef86cc88af) (w 0x1b1c07386cb11da 0x1b2c32d88b108ae 0x184c13b861f0cf2 0xd8c36c8a5705b6)) (q (w 0xd7e183803f0db6 0xfe01f84550db5 0xfe01f835f0d9d 0x16c436581df0909) (w 0x100c554435f81b6 0x61c0da856b0ad2 0xc0c115850106b2 0x7c40f086c506be))) (q (q (w 0x187c08f86950da2 0x122c16d82f11056 0x6d601f83070ee6 0x13fc54388890789) (w 0x178c17441e18a7a 0x160c17441e183c2 0xf740f081890ac6 0xc0c11a850106b2)) (q (w 0xbc441586c90d2a 0x184c13b82ed0a2a 0x1dcc0d9848b05b6 0xe4416141e1860e) (w 0x1b1c0f086cb090a 0x47c2d8803f036a 0x51415a41b5860e 0x196a0a2c48b11da))))) (q (q (q (q (w 0x109436c41b5836a 0x281c36641b5836a 0x1b542bd82a50b3a 0x5b4263811f0732) (w 0x196c19080db07f6 0x1b2c0da86db004e 0x292436d41b5807e 0x22412581e5012a)) (q (w 0x2884175828f064a 0x1b3c18382c7069a 0x196c36c803f036a 0xa3c14380d0812b) (w 0xc6c13f837f0966 0x196c04a89930646 0x25601f86cb0176 0x1b3c18384d1058d))) (q (q (w 0x58406a40d1836a 0x8c405184ff015a 0x16f428985dd058e 0x3443664161823e) (w 0x7860f2803e81a3 0xc1c04a86cd00de 0x1b3a037c1b50d9e 0x2561a681b5089e)) (q (w 0x1b6c3b981b10f75 0xfc18386c703ce 0x22c366424b8db2 0xe9c0e880af08da) (w 0x212436a84db024e 0x1224246848b0db6 0x1b4413182770366 0x1b1401f86c90d2a)))) (q (q (q (w 0xbc441586130db2 0xbe42f982ed0a2a 0xc1c31582c704ea 0x6d436782db0b8e) (w 0xd643d080b68117 0xba416e86db07b6 0x14342f2858f14fe 0x1b2434a86d10a36)) (q (w 0x184c0da86cf060e 0x5942d941d185b6 0x6cc0e8860702c6 0xfdc11c804f05ce) (w 0xb1c15282750116 0x15e42e3824b0c56 0x1b3c18386d905b6 0x13e04a806f036a))) (q (q (w 0x1b12045c5c70481 0x22c204ac679017a 0x14d417640bd8506 0x8405e809e83a3) (w 0x99c3e087e90112 0x13bc06f86cb026a 0xe9a010c17300fa 0x252c05787830282)) (q (w 0x6c401086c510f6 0x1b6436886b3004a 0x15e432d82ed0a2a 0x1b3401386db05b6) (w 0x44c36340218722 0x8606f865b0042 0x1b1c35988cf0761 0x7a4056850912b6))))))) (q (q (q (q (q (q (w 0x15e432d80210d56 0x1a5436882db05da 0x1b6c1c886cd0d92 0x196a010c6d9004e) (w 0x1b62010c0210186 0xd343e2807f1322 0x1b6c01081b5077e 0x37c365802700fa)) (q (w 0x842fd865a8043 0x36c32d40218d96 0xce204fc3b90113 0xb2c19986d90452) (w 0x1b3408f85bd00fe 0xe2c3e28377045e 0x840448107069a 0x1b2c34a86d10da6))) (q (q (w 0xf140fb407f836a 0x36c11385d70db2 0x1b6c32d82490a16 0x1b2434a802700fa) (w 0x2b403f83db0d96 0x144c010863b12b2 0x196a03fc6cd023e 0x1fe365807f0586)) (q (w 0x6d41c88377013d 0x93c1fa407f80fe 0x2a6c0fa409f86ee 0x8431d86cb025a) (w 0x1b2c16140bd8112 0x7de03e876c8187 0x1b543e181b9078d 0x13fc06181f7086e)))) (q (q (q (w 0xbe40f787b7015a 0x9b42bd81e50db6 0x1a5436881071162 0x1b34010863b0d92) (w 0x30e05e86cb019a 0xbec2bb82c5059d 0x163a083c6d50c4e 0x2b428584530616)) (q (w 0xbc40f782a90fca 0xf420dcc1fb0456 0x1b4c2008465021e 0x1b4436c81070372) (w 0xd3431d86c90d2a 0x1b2c43786cd045e 0xb0c2a9857b09de 0x1fc05e80cd0042))) (q (q (w 0x1f1418f83850716 0x22432d86cb0186 0x1fe2ef82f88043 0xff2044c9991381) (w 0x58c12d40bd8596 0x29e05381e88187 0x1684030838f0669 0x163c3fa86770a16)) (q (w 0x88431486da819b 0xa9406682d906c2 0xfa418a824104ea 0x1b2c36486950da2) (w 0x41e11285a70662 0x10d417e80890441 0xdc2044c2250b4e 0x9dc16783f7043a))))) (q (q (q (q (w 0xb141d584890112 0x172c3f38615060a 0x1b643f781070b8e 0x1b2c112801513aa) (w 0xa9c0664015872a 0x1b643f780ed062a 0xcc436486950da2 0x22608f87b3072a)) (q (w 0x103415e83c113c1 0xb6414680890636 0x336178885f0cb6 0xa9415c857b0541) (w 0xf041f083f708ba 0x2432083c5a7086e 0x1fbc04483e905ba 0x1ecc2d883950db2))) (q (q (w 0x26b43634089823e 0x1b2c4c981fd099e 0x41c11080890812 0x16742c0885f019a) (w 0x1b6c08f82ed05e2 0x54369865b0d96 0x1eba066c6c5087e 0x10d41bd825912ba)) (q (w 0x1b4c0668089020f 0x10fc36286cb002a 0x7cc49b8a9e802b 0x14ac0b587c90af2) (w 0x1b1c4ac83cd0a5a 0x264073863b0af6 0x196c36586d103be 0x8433c80a50722)))) (q (q (q (w 0x5600a86cf0d8a 0x1b4a044c2910329 0x54111822b0476 0x162c2f482e8802b) (w 0xd8430a82770472 0xb1c178833b04ea 0xf6c03a86d914ae 0x1b3c18386c90da2)) (q (w 0x33611684d3036a 0x1b3c18382a50675 0x1b2c18c410f836a 0x65624b83ac82d7) (w 0xd340ca80cd0db5 0x110419d82a5058e 0x65618381b50d9e 0x1f9436c81610909))) (q (q (w 0xc1c36682f102d6 0x1b3c36486950da2 0xa043f44161836a 0xf40bd846504ce) (w 0x13bc0ea82af0c76 0xcec0b0803f009e 0xca408786cf060e 0x237201ec1b502d6)) (q (w 0xfc194803d01ae 0x6d436783070676 0x17c3ca403d82d6 0xd3c11887f509fe) (w 0x1f9419d82c711ca 0x43e08f851305e2 0x93c1cf81950da5 0xd5419586d501d6)))))) (q (q (q (q (q (w 0x784362810f0d9a 0x1a5436883070b5a 0x86c0da86cf0d92 0xe34355826d043e) (w 0x3ae01e803f0db6 0xcbc01f80d7009d 0x4c46e803d036a 0x1b3c183832f0676)) (q (w 0x2da027c03d036a 0xf41e085a7019a 0x6d436789430d9a 0x1b4a087c30701d6) (w 0x13c25680cd1392 0x17a408782f110be 0x1b4419d82ab11aa 0x6d43678307058e))) (q (q (w 0xa4a027c6c901d6 0x14c027825f086e 0xd3415282af0c76 0x250c163833b0d9a) (w 0x6d4367803f060e 0x25a027c0eb007a 0x6d4193405382f6 0x25e01e821f0436)) (q (w 0x6d436783070841 0xfc04b80d70c76 0xabc029863a812f 0x6d436783070676) (w 0x18ba066c04f007a 0x18ea075c03d036a 0xd2415782851572 0x34412980bb058a)))) (q (q (q (w 0xcec1a687e5054a 0x3ac06682c705e2 0xc1c04b806f09de 0xf40da86cf007e) (w 0x2e43f4406f809e 0x35c2aa8267016a 0xd34157863b02f6 0xc1c19d82a5058e)) (q (w 0x86c193804f007e 0x6d4367803d043e 0x1fd401881a6807f 0x103c1a780af0462) (w 0x200c01f86cd090a 0xbc417a833b0fca 0x1a543688307058e 0x9b40da86cf0d92))) (q (q (w 0xc603786c5007a 0x7e00f822d0479 0xfc201ec4190e59 0xc1c13b403f8362) (w 0x1be183890c809f 0x155a04bc1b10049 0x1d6205ac0c506ee 0x10fc03440b99526)) (q (w 0x2ee01b86ce80d3 0x31608f859d0229 0x814016812907cd 0x1c12066c6df0412) (w 0x1ac2068c39105ae 0x80c16b40d7818a 0x55a075c207040a 0xc12087c2070406))))) (q (q (q (q (w 0x45610382030852 0x55e06b83911521 0xc3c3308af50e35 0x334364818f022a) (w 0x1c2447a8a910e26 0x76c36440cd82ae 0x4540ea8660822b 0x10a408740cd819a)) (q (w 0x1c6a087c1570e12 0x1c12066c10f019a 0xbd2066c0cd01d6 0x334103820913b2) (w 0x61442f8790819b 0x33638780cd05e2 0x3ae36482090406 0xabc02b892f0c81))) (q (q (w 0x814101829d0546 0x1b2408687090032 0x3ac06286b10892 0x34451680d68033) (w 0x6410382050406 0x1b241048203019a 0x31622288c48033 0x352066c3f303d5)) (q (w 0xf9a068c061015a 0x118a06bc41110d2 0x101c1e840eb943e 0x1f434d81a4821b) (w 0x1192087c40b09de 0xc840d240c38186 0x456277839300fa 0x45401380cd0cb5)))) (q (q (q (w 0xeea066c115038a 0x51c4dc4115866e 0xf84119827682af 0x2041a1416187f2) (w 0xc4418589188103 0x1a820b5c0190596 0x3be07780f514c6 0x4b207ac3070aa5)) (q (w 0x1b943428647014a 0xc3c07c412d8722 0x1ee0e8807a832b 0x1ee03d80ed0259) (w 0x18fc01fc03f0049 0x18f4052863b006e 0x4b403d8a3f055e 0x2a5c1b480b280f7))) (q (q (w 0x61457a857a8167 0x18dc324802b0872 0x28fc1578a3d0c7a 0x139c120402b8032) (w 0x19ec33a80d50156 0x2b441b483650d0e 0x4b401582b70166 0x64176853500f6)) (q (w 0x140c28c801a8057 0x256413e80ab00da 0x19d431a854d00b6 0x14d419886870cf6) (w 0xac26982ed0a3e 0x904184830d056e 0x139a00dc019025a 0x256403086370c92))))))))) (q (q (q (q (q (q (q (q (w 0x1b600c80a50872 0x1a5c228805b0929 0x6403686e70c7a 0x90415b801b06ce) (w 0x6e1768535025a 0xc8c4c987ed092d 0xa9415785530c86 0x4b4277802b0036)) (q (w 0x197200dc29900f6 0x6c32a805b0872 0x6e00d863303a2 0x58c091815d0871) (w 0x47c12d83a70a26 0x9243a6402b814a 0x1d1c3938393004e 0x1ee00c895480db))) (q (q (w 0xc1c33580db077d 0xd5c1ad807b060a 0x16c439e86a1069a 0x16f44d886890402) (w 0x11ac3a5407b823e 0x93c211842b021e 0x47c2de807b0672 0x1c9c388807d0596)) (q (w 0xafc27780dd0e9a 0x2ce0a7843880f7 0xb204cc3910131 0x2af40f9410f83d2) (w 0x54a096c5810a2a 0xbe42888839158e 0x223c4a841538032 0x64092415d84aa)))) (q (q (q (w 0x69600c8504824b 0x142a0dac0190a11 0x642c541b98032 0x76e00c87f483ab) (w 0x13fa0f0c0190b1d 0x6428141eb8032 0x7f600c863083ef 0x1e3a101c0190935)) (q (w 0x6433b42058032 0x82600c8a32840f 0x234210ec019129d 0x6453f421f8032) (w 0x89600c89288447 0x2cba113c019150d 0x6424a42298032 0x8be00c8244845b))) (q (q (w 0x1142119c019079d 0x6415842398032 0x90600c82608477 0xa032c01900c9) (w 0x6405140038032 0x6600c81448147 0x15205fc027017d 0xdc2254055837e)) (q (w 0x19f40e88438828b 0x104c31a41bf8dba 0x92e05283a6848b 0x1aa43a282330ea5) (w 0x986009867284bf 0xe441308a6d0ce5 0x7ac0ed42618db6 0x1fe03f88ee84c7))))) (q (q (q (q (w 0x7ea133c0a103d1 0x7ee157806b152e 0x2c2136c141126d 0x80423b86a70492) (w 0x2f42de882b0916 0x2c6165811f05e2 0xf142388aa508ed 0x6e40da85d70aca)) (q (w 0xb2c12482010cae 0xbc4415811f0b7a 0x5e03380168403 0xb8451182bb0865) (w 0x126414582e707be 0x8242fc81db0366 0x17cc16d861f03d6 0x7ac283406785f2))) (q (q (w 0x9d613388568493 0x31414d84490279 0x316008820b0b1a 0x163410781d90319) (w 0x9d4383413d8022 0x18041e1841b04aa 0xbe42f984ef087e 0x31409e802d0b8a)) (q (w 0x63622181230022 0x4ec0c68447027d 0x4c436413b831a 0x198c5988642831b) (w 0x1f417c85110ebe 0x1fa401b87d7031a 0x13c40918011005a 0x2b40dc418d8276)))) (q (q (q (w 0xcec06a83510472 0x2b608f851306e6 0xb5c18683090f31 0x76611583330596) (w 0x82e3ed80af074d 0x17cc01d8715026e 0x634008812305f2 0xee3e980c50b8a)) (q (w 0x1f4c091813d0415 0x7ac135403b8076 0x7741a44137869a 0x1b2a09ec20d041e) (w 0x63409d801115fa 0x4402d864300ae 0xe4405a88568417 0x155c1c0824c816b))) (q (q (w 0x16343d4813e849b 0x4fe008813b041a 0x9ae16d861f0565 0x9ac1a6859b0691) (w 0x190c0bd84630856 0x83c4f282a5055e 0x47c2ce8513041a 0x9d62cd885684d7)) (q (w 0x171409f826b0fa9 0x31409d818d0416 0x2d600880b50fb2 0xabc231817b0c85) (w 0x85c21e89e5054a 0x8e2065c0cb0b8a 0xadc16382a7045a 0x4f41a683810ba6)))))) (q (q (q (q (q (w 0x82c2e085a50196 0x47c3d9859d0a26 0x4409d818d016a 0xe4413a40b5818a) (w 0x47c28980b50e16 0xe1a008c0110416 0x4401d40b58456 0xa7c13883728023)) (q (w 0xee08f859d054e 0x1b72062c4ef15a9 0x28a065c6f5015e 0xd40dc413b83d6) (w 0x4fe057803e827b 0xad20c6c1430a6d 0x14340f0420b8916 0xaac1718202842f))) (q (q (w 0x296c0a8819f0d76 0xe941a9861b1286 0xb6c2bc82f50fe2 0x67e28782f082a3) (w 0x6960d2859104b9 0x80e019803507cd 0x161a0fec30103f9 0x7f2116ca25060e)) (q (w 0xc1c4d0426b872e 0x9d615280c484e3 0x2f213ec3c110b5 0xfc32f427f8006) (w 0x2bc32d8281806e 0x8b41c8865d0cca 0x344359827e8507 0x1994339865f0916)))) (q (q (q (w 0x9c01b86570ce2 0xb6c2bc811f0a26 0x8b41c88283039a 0x2bc140422d8cb6) (w 0x196c138822c84ff 0x8b632d828307e6 0xe0a138c3810d09 0x6140c7865d015e)) (q (w 0x63e32d81b10352 0x29240d481850161 0x19cc338822d0666 0x2c40c780248163) (w 0x19941c980270cb6 0xfdc06140b18cbe 0x177430982a504ee 0x67a061c4ef05b6))) (q (q (w 0x12d4084866b0456 0x6c403c80fb0186 0x196c3338671045a 0x197c05880250722) (w 0x840bf4079838a 0xcd42d081da8163 0x1edc2a383610556 0xbe4163833b0fca)) (q (w 0x6640f540c385e2 0x35401a80b48213 0xaac48685bf00c2 0x14d43f287b70a8e) (w 0xbc417c82c70676 0x18ca0bfc22b05da 0xcec15282af018a 0x3163338079045a))))) (q (q (q (q (w 0x19cc32d827f0401 0x19941168333004e 0x1e406680c50722 0x26ec03cc0c50722) (w 0x1e400f8012818b 0x3363b48722803f 0x17442c081eb03ad 0xabc16880f90156)) (q (w 0x3e634a86d10c76 0x40608088e900f1 0x1b4c3f786d102fd 0x63e178885f01de) (w 0x1e400981010d9d 0x1b9c34b817e8333 0x67e37486ef0f3a 0x40400941c58dca))) (q (q (w 0x15ec52e41d780f2 0x8b636982018c76 0xea213fc11f0b3a 0x22cc1f242818532) (w 0xa0e277822b13ca 0x63a142c3f711dd 0x63e03c83070aa6 0xa1e368869502fd)) (q (w 0x75c00f818f0da6 0x3bc0bf401f8332 0x28a0c7c2f110be 0x1a9c16583a10212) (w 0xc3c57581790ea2 0x7ac2f140a3861a 0x8dc17187988213 0x164c12e8333017a)))) (q (q (q (w 0x279401a81b904de 0x1df40c280ef1146 0x104403d81e900c6 0xbc442f811f0b3a) (w 0xe4417a88370292 0x40401680c5003e 0xa0c07d811c80f7 0x3841da816308ca)) (q (w 0x217c080802d00c6 0x47c17682f10b3a 0x1f427780c500da 0x1b603d801f0722) (w 0x1161c880210089 0x843668afb0cf1 0x47c2de80270db6 0x7c036807b8722))) (q (q (w 0x1f606c807880db 0x2f603c80e70225 0x1e2022c1d10089 0x6c1c940c592b6) (w 0x114016401b818a 0x1b401b807a808b 0x65c11e401f803e 0x5ec075406d82ea)) (q (w 0x290203dc2fd09de 0x4140b9810300ee 0x1e4009801f09de 0x1fbc07c86d880ef) (w 0x4a062c6c70d8a 0x1b3a028c07900a2 0x14603b8051018a 0x414028810d00d9))))))) (q (q (q (q (q (q (w 0x14603c8013003e 0x4c00f843500f5 0x52036c39300f2 0x1de1c981d7003e) (w 0x30c18a82a7008d 0xac19d82c704a6 0x1b143f786d90456 0x1ecc36986c70da2)) (q (w 0xcc400f811f0b62 0x1b3c0eb80510726 0x1b44061402b83ae 0xb141e482610606) (w 0x7c03c80f504a6 0x47c2d885770662 0x1441c9807703ae 0xae0eb86cf0056))) (q (q (w 0xe6a023c01f07e5 0xa94157863b02f6 0x1e400987ef0676 0x11c367802b008e) (w 0x233403c40518056 0x16740fe823880ef 0xabc4b0803b0676 0x1a54368863b0af6)) (q (w 0x1dc029899280f7 0x4c36386cb00f6 0x144015804700f2 0x14601580470d9e) (w 0x30c03d806d04c1 0x1b441c98331003e 0x652029c6cb0fde 0x18ec3fe82af0b8e)))) (q (q (q (w 0x8ac029406d8402 0x64a029c0470da6 0x15dc0b98103026a 0x1b64369806d00a6) (w 0x4c00f84ef0d8e 0xac023839300f2 0xac02386cf00a2 0x1ff4157808a80a7)) (q (w 0xcea036c2010c76 0x1b4c07a806d04ea 0xac023805100f2 0xac02386cf00a6) (w 0xcb200dc01b0057 0x1e4009817701c6 0x78c14080518056 0x1e4009807d0036))) (q (q (w 0x6e01580bb0056 0x4c00d81c900b1 0x2ea009c02b00f2 0xdc009805104fe) (w 0x6e04e80138056 0x1b6c00f80950d99 0xe44013801b006e 0x4c01b80210026)) (q (w 0x11c058401b8036 0x4a00dc01b0026 0x6c01b8045017a 0xe8c3a140138026) (w 0xdcc14b833c8037 0x9e00988a8803f 0x35400f83530db5 0x27ea015c11f0a26))))) (q (q (q (q (w 0x1b4413140458026 0xc5408f851301a2 0xebc00f86d9069e 0x144c06a81af0f66) (w 0x4c5484047823e 0x23d2029c02d00a3 0x2bac18e40598026 0xfac367406d8dca)) (q (w 0x1e60b6864480ef 0x1ee0c581b50ac9 0x1f61538365056d 0x2602045c187036d) (w 0x644110801d05de 0x1b6a00ec013075a 0x6d42a8409590f6 0x114016409d8262))) (q (q (w 0x2c600984f0808b 0x9411381b30d79 0x1e7a05dc1e904b6 0xe54198834d11da) (w 0x31611c8240817b 0x3661b08147043d 0xc540f083130481 0x4c51640e180fa)) (q (w 0x4a409640e3805a 0x18c08d802c81d7 0x89c35e40f580ae 0x3e606a86070a46) (w 0x1b4434a819b0465 0x9433c80a5153e 0x372080c2ed0a2a 0xb4c0d34103887e)))) (q (q (q (w 0x7ac2fc41058e46 0x2a41d780d102ba 0x1b8c34b86e50dd6 0x47c28982db0b8e) (w 0x2b14003802c821b 0x1ca439a87510002 0x44e009811f0a26 0xa400080a10079)) (q (w 0x2c2c09d40298026 0x2394165805f0462 0x20ac08f85b1081e 0xf619d82c705e2) (w 0xf434e817f0e4d 0x28c0148007005a 0x20ac0a4811f0b7a 0xa6013811305e2))) (q (q (w 0x44c01480cd0209 0x40c013811f0b7a 0x11a014c027057e 0xa436686cf00e2) (w 0x11842de85ef021a 0x9c15f8103023e 0x27ec4d3402989a6 0xf60098027057e)) (q (w 0x59441c831500cd 0x96c345868f0d0e 0x294055803b0a46 0x9c0f48063103a) (w 0x156c16d86130b8e 0x11e0f489eb05da 0x9c01e81c5149e 0x109c35e405f8026)))))) (q (q (q (q (q (w 0x40f587430ea2 0x96c1a38269000a 0x2c2c0f480a10156 0xb1400982f11056) (w 0x3e2033c0131132 0x1cd43988063084e 0xe04028802d00ce 0x144c16d857900be)) (q (w 0x714176855b023e 0x9c01483ad007a 0x5044ac80fc80bf 0x9e405281d30496) (w 0x47c2898679008e 0x1b4436782ed0a2a 0x73c11940478d2a 0x1224275842b02e2))) (q (q (w 0xb1423b8471030e 0x2dc02383811132 0x1b4c36886950daa 0xbc441581c500be) (w 0x9c01483ad007a 0x2ca41a340298026 0x11e00980a1014a 0x1a1202fc2c50109)) (q (w 0x4c05080a5010e 0x1c6115816a80cf 0x2d2042c06101a9 0x28e127808781a6) (w 0x2943428381068e 0x296a082c0130142 0x1bbc37886e30916 0x542086c2db0c3e)))) (q (q (q (w 0x44e3968759015e 0xb40bd802302bd 0x2b140a88057152e 0x47c28980af081e) (w 0x6341d3411b8026 0x38435982b5040e 0x1c94397848b00fa 0x171c2bc811b0d3a)) (q (w 0x43408982db0c3e 0x1acc10c80fc8227 0x2b144ac820b10f6 0x1a7c39887390e76) (w 0x15e439180cd0dca 0x47c28982db0c3e 0x3f601482ed0a2a 0x47c2de80af0055))) (q (q (w 0x3f408681130d9a 0x9c0cf402b8052 0x11cc24982ac81fb 0xbc441581a9030a) (w 0xad2086c2ed0a2a 0xab423681138396 0x28d409189028237 0x52c086811b030e)) (q (w 0xbb428a861f0822 0x171c03e86a70e86 0xb6c2bc889b0362 0x28ec1fe410d90f6) (w 0x6dc24981870d76 0xb40f481650142 0x1d6444d887b021a 0x4c16d861f0af2))))) (q (q (q (q (w 0x81c10c850c821b 0x122c07086b3056a 0x46e39e86a10e9a 0x8c00b81fb0ca5) (w 0x2d200bc0130002 0xb44de8063049e 0x46c00282bf002e 0x187c17685150002)) (q (w 0x4c16d85790b8e 0xaec06c82b48237 0x46c245807d10f6 0x187c2e38411062a) (w 0x72a06cc10d05b6 0x1f435982b50d2a 0x1b6404a86db0916 0x171c2bc80fd01b2))) (q (q (w 0xac01482db0c3e 0xae0138411087e 0x1acc15d84a50569 0x1ce439d848b10f6) (w 0x15e430f802b0d3e 0xae208802905b6 0x11cc0c4856701c1 0x16043d9882b0d66)) (q (w 0xbb4245811f05e2 0x1b9c37786f10152 0x5e00b874c812b 0x96c2fc81650865) (w 0x9cc06cc1e9044e 0xb44e68a2307ce 0x1d4c1e186a9002e 0x1b6c23085ef0e9a)))) (q (q (q (w 0xa401580950eb2 0x22c2394017804e 0x10bc20b408b8806 0x124c0db40fd824e) (w 0x8240a9408b8116 0x10541ce80ab030e 0x1a9c3a1802d1436 0x20ac045410d8ea2)) (q (w 0x17bc07e802505e2 0xb6c1e184610c3e 0x25400b874b0ea2 0x22e01380290056) (w 0x187c1b281b30225 0xb6c43d84fd004a 0x8c52041138d46 0x922011c0130886))) (q (q (w 0x10541ce80ab01e6 0x51c0898023005a 0x58c0d982b507ae 0xb6c43d80250c3e) (w 0x1a540b082168047 0x100c05b86d30da2 0x217c1b283610366 0x9408986130c3e)) (q (w 0x122c16d82f109fa 0x5c045848b0046 0x9c014802b012a 0x216416e8216802f) (w 0x264435981610806 0x184c30f885f0bde 0xbc423083590af2 0x1ccc39d848b05b6)))))))) (q (q (q (q (q (q (w 0x1cd434f87310e72 0xa4015801709c6 0x2bb433f4017804e 0x1a3c1c580bf076e) (w 0x4c08f824b0b3a 0x108c0918623049e 0x10d4049843f0486 0x1cb2011c71d057e)) (q (w 0x8cc05080af02b6 0xd6423982c5030e 0xbc441586a70e86 0x49c0a384168053) (w 0x110c52183e28057 0xac286810d0bd6 0x96c0b180290342 0x1d441e186a70e86))) (q (q (w 0x8c178885f0e96 0x17bc01286ef0eb2 0x8e013801708c2 0x4c34482c30cd5) (w 0x53c01782888053 0xb0c3488ad10496 0x9412d81b30ce6 0x1d14378811f0a26)) (q (w 0x104401e80130e42 0x15fa045c0170046 0x104c01680958886 0x19740b1816d0c7a) (w 0x5c370825b0d8a 0x1c4401440bf8116 0xf0c09485fe81e7 0x1a2c34486750d0e)))) (q (q (q (w 0x44e0098976821b 0x110c0b1857f0cf1 0x92c17284388237 0x47c28984430236) (w 0x2cc125411b82c6 0x46c0168165021a 0x6cc12d811f0a26 0x58c04a40b3804a)) (q (w 0x46204ac0170042 0x44c04a802d02d2 0x2fc12d80b30716 0x5c01384610bde) (w 0x256009808b0046 0xb0c34880a504bd 0x1c8401281b30ce6 0x5c04580950de2))) (q (q (w 0x272011c0130046 0x3c40a78141005e 0x47c289824b0872 0x1a3c1618670805f) (w 0x1c74377887b005e 0xdac0e5408b8026 0x19ec12d8991056a 0x1b8434b865d0586)) (q (w 0x22c359848b0c3e 0xb6c2bc80170822 0x1d6a04ac0130046 0x3cc22f853707ee) (w 0xbc215814704f6 0x21ec4c882b502c6 0x22c24586b3012a 0xbc42bc861f10be))))) (q (q (q (q (w 0x5c011802705b6 0x6da017c43f0822 0xb0c34780a503a6 0x14542f7802b0ce2) (w 0xf0c1768461004a 0x1d2c377875110f6 0x8c00b80270e3a 0x14e2045c013005e)) (q (w 0x6242b182b5085e 0x1acc23986970dce 0xbc42bc861f1056 0x122c37580a905b6) (w 0x2763518536812b 0x119c1db83f7009d 0x2794079404f8026 0x9c08080f50872))) (q (q (w 0xa9408f859d0a26 0x3cc07a89e48153 0xa9405480c70042 0x9ec0a3809d009e) (w 0x6cc1a682b50856 0x184c30f859d02c6 0x47c43d80251322 0x22c04a848b05b6)) (q (w 0x8c0138017005e 0x2841a380ca802f 0x35c12780238026 0xbe36e81430432) (w 0x8e06583750045 0x13e1c181870465 0x32c011805f02b5 0x7542fe40238142)))) (q (q (q (w 0x23411b88bd0626 0x202fc373058e 0x288c01686c7000e 0x21a423085ef0dba) (w 0x19f2003c0130dfa 0xbc06580a50702 0xb52017c6dd0432 0x2bc052836f05b2)) (q (w 0x22e1a687030dba 0x1624045822f074d 0x17c42c84330bfa 0x1be4003842b005e) (w 0xbb428a87010dba 0x9c43484610bde 0x5c381803d0dfa 0x20ac01186dc800f))) (q (q (w 0x13c23085ef05e2 0x21a437e80070dee 0x1b7437c8699007a 0x1e00b8703004e) (w 0x2ac011c1b901c1 0x1c0436e86f90d32 0x5c16d85c7000e 0xb6c30f820a805f)) (q (w 0x38403081b8807b 0x1be434c802f01aa 0xb6c2e38701000e 0xbe00b811f0a26) (w 0x1e8c33e80db0cbd 0x28406580a5017a 0x187c38086dd0de6 0x1134558404f85b6)))))) (q (q (q (q (q (w 0xb431f82c102f6 0x13c06a806312b2 0x1c245802f0dee 0x144c16d861f0e02) (w 0x872017c017023e 0xc3c12b827706c2 0x1bec34c803d085a 0x122c20186130b8e)) (q (w 0x1b740c382db0c3e 0x264416e8018807b 0x2bf200cc0af014a 0x2564016863f0886) (w 0x6406a805700c6 0x58437e86c7007a 0x1bec178885f0c26 0xbc0d5886906b2))) (q (q (w 0x1c16d861f0916 0x144c37c86dd0e02 0x1e0138017023e 0x47c2ce8a910c15) (w 0x1b8c37482550026 0x5e02c86eb004e 0x4b200cc2c30cb9 0x4a403180f901ee)) (q (w 0x4c2ad8a91005a 0xb6c2bc82ed0e4a 0x164394811f0a26 0x5e0038017015e) (w 0xc3c0168aff04ad 0xb6c2e386e91522 0x1bbc009811f0b3a 0x1bc060402f804e)))) (q (q (q (w 0x56c1ba82c5051a 0x1c42b802f0dca 0x9c08f85b10dd2 0x1d2a017c6f10026) (w 0x14c08f859d1146 0xf63ac8047049e 0x6c0d980d301f1 0x144016830f0ab2)) (q (w 0x144c16d86130af2 0x6e176855b023e 0x11e1f4834d164d 0x9c2014c0290e65) (w 0x10c08f404f86ea 0xd1c12780530052 0x215c013801b009e 0x6e00980a50142))) (q (q (w 0x2841ca80b9008d 0x47c2d882db0b8e 0x19ca014c0130e9a 0x1a44014873b0586) (w 0xf405288570036 0x9c00b80a1005e 0x7a452740178026 0x5c014c0130037)) (q (w 0xbe221810e802f 0x204a01ec1e90089 0x9f43d0404383d2 0x9b401240458206) (w 0x2bc43d83a70706 0x1c3a186ef0e5a 0x6401c4047802e 0x171c371806d0026))))) (q (w 0x66269837905b6 0x1c9405d807b0559 0x6405780ab10f6 0x217c003841101de) (w 0x1acc176851505e2 0x11c01382db0af2 0xcc03d002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486502173637977514081),(1,261237369112641546),(3,136352328269939),(5,8633918500243380584595),(8,94018043199622),(9,223),(10,1058466321439047794),(11,1116998273187414081),(12,9150643526332023521345),(13,1818650),(14,5132063719923115389055066759708787),(15,12765583798754506653711),(16,15100985501),(17,106390084357096331765104650),(18,532536),(19,231),(20,26),(21,13355924648405873598509),(22,1425454),(23,1957914),(24,14564114547),(27,1581239),(28,119859250954267),(29,6510190606),(30,1925146),(31,100609676501018),(32,107212048482320),(33,15772401690),(34,108208195966476381328302150),(36,864749958434512922),(37,8634076146574324047986),(38,8634112174264918368306),(40,175),(41,46),(42,139103322202272),(44,235),(46,91282533294900588231122958),(50,710607809274381360723245899802),(51,503678055741802486423447640867247174934555),(52,15772434637),(54,106394622720056506813472826),(56,7018540703383969859114610599862306),(57,75264118786715999410110529),(58,1135044011000389858),(59,1008906380478472251),(60,76472860107349846261448720),(62,193522435891277),(63,517972787999858726),(64,4503239691824098347714118520356979),(65,563008783400542234),(66,19193348107),(67,6912819227),(68,8080624266072955445362),(71,1139547610493157490),(72,684626312559992879),(73,139103993348266),(75,1515585),(76,1013430325701976209),(77,1288149352678916110),(79,1013430323218956363),(81,13623943195),(83,6107291677),(86,3689785713938913312782),(88,238),(90,6912819214),(91,1053968768856645731),(93,4464562461538536251426),(97,37783138171019262578851910),(98,15054128499942016950348),(100,4612208486565657526298),(101,981890284365807643),(102,1008926175781453851),(103,224308425990216),(104,19193880587),(108,37480722140570882866012194),(110,1139541563380875482),(113,1892398),(117,1072090532355051962468789510188),(118,8120967248),(119,24026857507),(126,13356005718149585920045),(127,19730841639),(128,819740901269577787),(129,139103993348314),(130,76472823218315266865192987),(131,9335174026811563065458),(132,24226578442),(133,15705055338),(137,123709823361169),(138,9335174021863693820018),(139,136905037242594),(143,428),(144,1630361895557357579),(146,481940139200077867),(151,9335174032308114620610),(153,10994736881380184383498),(155,940931152076482064770297774090),(156,981890284366463040),(157,30226724577600826977304586),(158,224855161323547),(159,100611421380667),(162,1288153201439416379),(164,203424281813093),(170,1508732266602643470),(171,4575283464424284102690),(173,1139534415481421978),(176,113652235457531251960594505),(182,1139534413803233425),(184,517973337956999210),(190,4206308037359240093739),(191,4243215062696907702306),(193,71939388301809388050710673),(196,168229171789875),(197,168232929886259),(199,8486020244495101861976),(200,139103993143472),(209,1135044007845879987),(210,3911115109379363586058),(213,70730646814484620961644594),(218,27179368458),(220,27447803914),(221,16376160370),(222,12953534522),(223,864793393506025486),(227,16711688307),(234,1824012830304206920),(236,4243215062696907726882),(237,1747451636638908488),(239,1013430325702033561),(240,1837523629186318408),(244,385050),(245,26105626634),(247,12214992922),(249,21475369016),(250,119859251167376),(251,26374062090),(252,8191340768106445422707),(254,1842155872009715746),(255,8781695135709895655618),(257,58830448975883),(258,100949217111485407524651042),(259,224854087581723),(260,450388552992481290),(265,75263934305749616066535569),(266,9187555032728122122456),(273,15053106169082507141192),(274,222654259019791),(275,213858971303963),(276,15052993577442286829597),(278,1504328731593932897),(284,1837523630058840140),(285,14315123814493300858897),(287,76473192180282118280675443),(289,1139547060267753587),(290,702640711069458460),(291,9187523507529656582328),(294,1139532766213857466),(296,114859759901112008570536001),(300,139104933027954),(301,532528),(306,563008783803703313),(307,1269807),(309,15090940907902510768162),(315,1693419988130267224),(319,126456052187233),(322,13208918158718316372006),(323,819718361013035096),(330,76473745632143924931395778),(345,208915598770268),(346,208915598835820),(349,208915598835804),(351,15436898419),(353,1013431974969450649),(355,6510313560),(356,8338928240844812271730),(358,9335174018014933221490),(359,9298276030116244635762),(365,413),(367,139104932790386),(374,432),(376,420),(377,9187518986886256656536),(379,9335174018564756144242),(380,424),(394,193522167455817),(409,63228831555672),(413,6510280784),(415,517972787932479526),(416,8191345281056149946483),(428,63779392733266),(430,1139547610090455154),(438,8634031105628100214899),(449,3959832602),(452,3506368),(462,58827831918639),(464,53332488708155),(467,3959767066),(472,29058670640),(473,76473745488014991617630322),(474,15975704562301630013454),(484,1139547610090717298),(485,1139547610493419634),(490,6107144206),(497,13283268087715086483494),(499,58830449360938),(500,193522167455836),(501,68725987041339),(502,1135044010865786995),(505,12550856818),(506,1013430877135913114),(510,63779392602162),(519,6107389966),(521,4362461201),(522,58827831894042),(526,6510313489),(527,12766200861178796597274),(536,13283268113554750627938),(540,157234122432526),(560,3408064),(597,30226576958603994689978378),(619,563008783400542222),(625,8634112177563386011744),(637,981890280205058075),(640,13651153631026661179442),(649,3514655),(650,3547451),(657,166029410197518),(666,3547423),(671,3186983),(672,16711606438),(673,3186987),(679,139104597278925),(683,122060556427459),(685,3547439),(688,3186995),(694,614087780911395617997314596928),(699,15705358563),(704,3547457),(706,1288115265535959054),(717,19194404878),(718,3514703),(728,3514711),(733,9150638968851158327395),(734,3514715),(737,76473745632143925266890897),(751,3481959),(752,1558304301117038618),(759,3416427),(768,1053922586415644778),(773,183630119624778),(774,1135044011000389808),(775,1747464832456163372),(776,9335128985317597126850),(781,68725987041360),(831,183632468197390),(857,1441220608355999797),(862,117269494144196338226946082),(961,513465336591704108),(980,1139541563380875466),(985,3514721),(987,3481935),(1002,1134987379708313724),(1015,136354475720793),(1024,12349530158),(1025,3416411),(1032,999920078253408331),(1036,1008926173768187931),(1038,1035930179346415643),(1045,3449203),(1052,11142315338119445266446),(1060,139104597401820),(1067,122060489121946),(1071,3449191),(1076,8634112159971199967296),(1085,8389140528),(1089,100067236249615),(1101,175930249584696),(1105,183625354657839),(1127,122105197422654854925770786),(1146,1925342),(1158,188023401283666),(1162,96218677125262),(1196,19193348113),(1197,12953264273),(1201,8633918497494601515146),(1209,1558314197728321565),(1224,68727597850716),(1225,1121515617918664857),(1232,16711876791),(1235,1139539913509126318),(1244,4575283464424284061730),(1246,8670987639222433071242),(1266,183625354706958),(1275,8634076146023963771018),(1276,1540297599927197778),(1284,16711999671),(1285,1958115),(1290,168229171830835),(1297,13355929156955920621615),(1313,8781704123664945242151),(1314,138553901154375),(1319,1818670),(1323,1116992771535577203),(1329,196819494387750),(1339,1288149350664855566),(1352,1818799),(1360,8302034753245873905809),(1368,129758144364720),(1369,139103993200816),(1373,1414189110826254383),(1402,136901480038553),(1403,1071984270166999217),(1420,9335052420824926757018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11e3718255010d 0x1b8404182c30cf5 0x1b402380130cba 0x171c37486e30dd6) (w 0xb0c066404785b6 0x2ac01c85c70046 0x1994392869d0e0e 0x1cb400980af05b6)) (q (w 0x9c023803f015e 0x1da023c019002e 0x1b1408086cd0042 0x5c00c80470daa) (w 0xd409b83468033 0x187c2bc8087049e 0x11e00980a105b6 0x1a5c3738019002e))) (q (q (w 0x96a027c0270dd2 0x15e43598225119e 0x13c06a8a4f05b6 0x1b9c00b811f0a26) (w 0x13e00986ef0d2e 0xa8c13780350349 0x8ac069803593ca 0x1d2c353811f0b3a)) (q (w 0x8e202fc3310822 0x171c03e890d0372 0x1d0c08f85b105b6 0xb1439c874b0d4e) (w 0x17c2bb82c9059e 0x4c26980ab0142 0xddc05183f480bf 0x2843a5868f00be)))) (q (q (q (w 0xf5c15a405f814a 0x2ec400406d87b2 0x6c4178885f01de 0xb6c30f806d004a) (w 0x64003802700be 0x1e0a02fc017009e 0x187c0cd814100da 0xb6c0128383074e)) (q (w 0x1c027805f10f6 0x1be36c805f802e 0xb1411182310609 0x3b41a683450372) (w 0x8436787ef07d2 0x2ac33c806f0d2a 0x16c42e380a1014a 0xb6c30f806d023e))) (q (q (w 0x5c00c805f009e 0x6cc0be40198026 0x6436c8383074e 0xb6c012861f00da) (w 0x5c02f804f10f6 0x19406a4007800e 0x1c065803c802f 0x47c2de801e8033)) (q (w 0xc5409d401f881e 0x1be434c801f00c2 0xb6c2e386f5081e 0x1c36e80cb0e02) (w 0xd34550865e803f 0x32c37981390bc2 0x47c2de86f50dfa 0x6400f86f70026))))) (q (q (q (q (w 0x8c3814019800e 0x2c6416289f8803f 0x2ac33e801f0026 0x1be434c80a1014a) (w 0xb6c2e386fb0dba 0x1c04014811f0b62 0x7e01380070032 0x294043809f0cf9)) (q (w 0x26431f40238142 0x1bcc32f802312b2 0x47c28986fb0dba 0x1c00c801f0dee) (w 0x1c41994007804e 0x6608f85bd0b3a 0x1ba200fc2550169 0x8e373869703b2))) (q (q (w 0x4c01180af0035 0x217c02286ea8037 0x2d417882a504aa 0x1ba4031822b015a) (w 0x452014c6e70d2e 0xd3416f88490aee 0x2a4401680290742 0x182a014c01304b2)) (q (w 0x118c375844304aa 0x18f421581811562 0x187c2ce82a50566 0xb6c08f861b083a) (w 0xa437486f106a6 0x1c013801b027e 0x61c01d89b88037 0x14540318abb1446)))) (q (q (q (w 0x96c015805305da 0x1cbc08187290786 0x1c9c15f869d0dc6 0xae1cb82508053) (w 0x10440c78205060e 0x187c2bc87250d3a 0x171c03e811f0b3a 0x82201ec72705b6)) (q (w 0x18c55d8839030e 0xf0c07e802d0242 0xa401e87291522 0x11842ad85150bde) (w 0x1c9c371800705da 0x4c00d8725004e 0xecc1c6854e8053 0x1994289809b0386))) (q (q (w 0x2a44016811f00c6 0xf6009870704b2 0x782022c0ab0411 0xc2403e825104d6) (w 0x187c2ce8307061a 0x47c06185790b8e 0xf4397822b05b6 0x1c9c34e87250052)) (q (w 0x6e00380270036 0x10a014c11505bd 0xf6009801b019a 0x3343918049149d) (w 0x6c01e80130e6a 0x8e01186e28037 0x47c2de80af083d 0x6c01386cd0046)))))) (q (q (q (q (q (w 0xa436d402380b2 0x1b342bb86c507d6 0x9c00380590046 0x6e00d86cf0036) (w 0x8e2011ca09000d 0xec0bf88a3027a 0x2a44016806303d2 0x47c2ce86970dce)) (q (w 0x5a014c0130dd2 0x1cf43508689103a 0xb1c3438238802f 0x20e201ec34d0702) (w 0x93c05a874701fe 0x7dc2a2803d068e 0x29405580ef0372 0xec42f855b0142))) (q (q (w 0x269c17882ed03d2 0xafc548802d00c6 0x1d12021c0130052 0xb1c183823904a2) (w 0x12616d861f0af2 0x13e39e80c50e99 0xcfc12780fb0101 0x13c11580b5006a)) (q (w 0x2841038049069a 0x171c198803b01aa 0x47c2ce851305b6 0x4c178885f01de) (w 0x186069803e80bf 0x17a032c23902fd 0x204405a405f80c2 0x124027834d00c3)))) (q (q (q (w 0xa4021805e8093 0xa601180070036 0x5e1a68381002d 0x6e42f584310359) (w 0xeca021c2f110be 0x70c1a386f106fa 0x93c32e80a1008e 0x1a5c37480b503d2)) (q (w 0x13e00980630dce 0xbdc20481c1011d 0x4c08380170096 0x5c01e8060802f) (w 0x81c02480130076 0x217c05080a501de 0xbc40f4803b0b8e 0x4c031804f05b6))) (q (q (w 0xd3409480c8802f 0x18043ea84890142 0x215c2ab824d137a 0x3c10686e10376) (w 0x5c1088009001a 0x8c0038051005a 0x5e009801b0052 0x7a439a84e300cd)) (q (w 0x1b94548802d134e 0x4c178882b057e 0x138c05580428047 0x1a7c25688f5007e) (w 0x226c0d880130e66 0xb6c2bc80230e76 0x9c23085ef0dca 0x8e00b80070036))))) (q (q (q (q (w 0xa6372810503d1 0x16740b280eb0069 0x47c176887b03d2 0x18c014873b0456) (w 0x1b941988051005a 0x282439987310d3e 0x5c003801b0046 0x10d42e18ab28047)) (q (w 0x8ac521833e8053 0x5ec01486d30daa 0x4c221824d04fe 0xec06c8a228053) (w 0x269c03186d5016e 0x1b140778029005a 0x17bc178885f09a6 0x8c01382bf08c2))) (q (q (w 0x6e2014c0070036 0x1f411c8207010a 0x1b4c36886db050e 0x144c16d85c701de) (w 0x1b14178885f023e 0xa601180270052 0xf61e4808906b9 0x8e4183802b03f9)) (q (w 0xf436d807d0186 0x15e434a86d10662 0x167416d861f0b8e 0x8ac00a8577023e) (w 0x39c0ef40158da6 0x1b4410380648057 0x1b4c0b882730d2a 0x7a401380370252)))) (q (q (q (w 0xb409480b707ce 0xcea01ec037004e 0xd841b2823b0472 0x89c1ce819d0576) (w 0x20e40dc8167008a 0xb431d888300ba 0x187c05586950da2 0xfe176855b05b6)) (q (w 0x5bc07b818b0739 0x89c0da855d0aca 0x1a540f880d300ba 0xdc176855b0156) (w 0x79c36d803f00d6 0xb401b80a50cf2 0x1440168415007a 0xf600988f50216))) (q (q (w 0x19201fc2dd058d 0xf436740438372 0x60a01ec1bd006e 0x8401e40458026) (w 0x1540f64049806e 0x1b12025c049007a 0x47c289804b028a 0x112025c03d006e)) (q (w 0x12401c803d005e 0xdc0f7402f8096 0xbc02580490072 0xbc07481f4805f) (w 0xbe01e80370096 0x1c1c34083770685 0x83c05080af014a 0xba01cc013041a))))))) (q (q (q (q (q (q (w 0xef2017c0370d96 0x4c1db403d8026 0x1260098346808b 0xd12025c0130695) (w 0x4c4fb404f8026 0x6009800080a3 0xb0a02ac0130ad9 0x4c0fc405d8026)) (q (w 0x186009821280bf 0x258a009c0130681 0x245401640658296 0x19e0a5836c805b) (w 0x1332005c14b0015 0x1a035c405025e 0x284024406d805e 0xf641e984728093))) (q (q (w 0x18606f806080df 0x1ae4c9806b099d 0x44a01ec3210079 0x1ac17940718716) (w 0x45c57b843b0222 0x1ae1ff844107de 0x1de10d81ff0a9d 0x5203dc0630b09)) (q (w 0x8c00d86cf0052 0xfc4864015805e 0x6e4155823903c2 0x1edc2d880ab13ca) (w 0xbe408f81e90076 0x1be437b80630df6 0xbc00a86dd0d32 0xbc03181be8037)))) (q (q (q (w 0x18f404c809a8047 0x912014c05d00c6 0x18c21c8a770132 0x96c29a81690052) (w 0x6c02e802305da 0x197a00dc06d00a6 0x6c036802f002a 0x8e017865e802b)) (q (w 0x1ec12d80610121 0x8c32e83890a26 0x14c00d806d005e 0x55a00ac027002a) (w 0x754467401b8366 0x1d4c522833e8047 0x5c36540298e9a 0x54385802f0de6))) (q (q (w 0xb04072803c802f 0x14d44ac86430cc6 0xbc003803905da 0x1e00a80170dc2) (w 0x78c0034015839a 0xbe0f28006802f 0x62201cc0150265 0x774003403d802a)) (q (w 0x1760328006807f 0x1a032c0151429 0x2c003406780ce 0x1b60d180068017) (w 0xa003c3f3000d 0x295c2384003802a 0x1d2a00ac0b70db6 0x10c3a3407b8b76))))) (q (q (q (q (w 0x25cc36d407d81a2 0x1b3401086d50cf2 0x99431d40819006 0x96c00d81f28107) (w 0x134c0b883e704e6 0xec200dc2db0af2 0x2dc1768a63029a 0x6c36982f90bbe)) (q (w 0x1b4c05b86d90daa 0x16436380530d2a 0x58c0c8401b802e 0x37414a86c704b6) (w 0x1a6034843f086a 0xf9c13981eb0c1d 0x4241f1408582e2 0x80c0b28085029a))) (q (q (w 0x2dc36a81e904b6 0x12b426986950da6 0x1a436382f90bbe 0xafc02980170036) (w 0xad413d84aa802f 0x144c06a82031322 0x177c0b0861f023e 0x6e16d861305f2)) (q (w 0x1b6452b86d500c6 0x1b4c00a86db016e 0xbc441586950da2 0x5600b805300b2) (w 0x1fc11a81b9019d 0x25c3634017867e 0xc420581c7099e 0xfc0494015802a)))) (q (q (q (w 0x5601380148063 0x18ea01fc12502b1 0xed417640698826 0x6cc0f9407f80c6) (w 0xa940098044810f 0x4e45189e5049e 0x10a00dc01b06b1 0x21a40f4803b0406)) (q (w 0x1be437e86f70df6 0x10e01b80630d32 0xcec16382ab0451 0x2140a680168113) (w 0x156c29183c30406 0x1f401a408b85da 0x1cd43a3803b0456 0x1f608f859d0a26))) (q (q (w 0xbc11c80890d11 0x3ec0ac812b0372 0xec33581c3035a 0x12b403e808b0e66) (w 0x156c29181e909a6 0x1cfa044c06305da 0x594044873d0116 0x164256807f03d2)) (q (w 0x9c021806309a6 0x226029801500b2 0x80c00b80fb0a81 0x1bf437d886903d2) (w 0x23625680370d32 0x91c308843b08cd 0x58c0e0840b1342 0x234058805300fe)))))) (q (q (q (q (q (w 0x54044805300b2 0x1b457a4089804e 0x3ec00b406d8cd6 0xf0c0d88203035a) (w 0x12b4336808f804a 0xbb42ad852303d2 0xa1403e409180c6 0x61407d806f07da)) (q (w 0x2440e18af5035a 0x217c415852300da 0xbb417881e90ab6 0xfa036c06300b2) (w 0xfe35e853f01fe 0x10e02c806d0085 0x854027831700cd 0x135c39380730162))) (q (q (w 0x1d1c32580610d12 0x14c03180590e9a 0xd41ea868a809f 0x1674326822b00c2) (w 0x156c29181e9023e 0x23c029806305da 0x2840b48523009e 0xbb40f4807f0ab6)) (q (w 0x1640468063095a 0x9c044804300a6 0x56201ac01500a6 0x148c01f40398072) (w 0xfe03182ed0ab6 0x740b181551145 0xc4081824f0246 0x14c21f87a90126)))) (q (q (q (w 0x76c24681aa803b 0x1402e81eb030a 0x1a6402a803b062a 0x47c3d987010df2) (w 0xdd40094031806e 0x28401886f709f6 0x47c0f482030b3a 0x1c0c00e86fd10d2)) (q (w 0xdc37d8053057e 0x1bf4434801a8027 0x1c04009848b00b2 0x18c34c86f90df6) (w 0x9c0298015006e 0x12340114013806a 0x594045401d891e 0x7a43a8874b0762))) (q (q (w 0x1fa011c2ed00c6 0xb1403783fd003a 0x1402e8051030a 0x1ecc000803b062a) (w 0x148c178882b023e 0x284176855b00c6 0x494042403183d2 0xec4101808702ca)) (q (w 0x1cc439a873309c6 0x18c29185810062 0x8c0f482ed0ab6 0xec400e804c8063) (w 0x1402e818500de 0x1ecc000803b062a 0x148c178882b023e 0x284176855b00c6))))) (q (q (q (q (w 0xbc40c400183d2 0x8c0f480310002 0x93c33f80448003 0xdd411f805f05d6) (w 0x1a22002c24302b6 0x104c053864b00e2 0x1e4332401d8e4e 0x14c03185230032)) (q (w 0x14c20982ed0ab6 0x4002801d0292 0x20ac08f859d0016 0x7a4050806305e2) (w 0xa2000c0530046 0x5941018085029a 0x1d343a983b10786 0x18c0f485230002))) (q (q (w 0x16402982ed0ab6 0x4c01a8027002a 0x8242a180388003 0x148c1d881650d7a) (w 0xf7c13b40058ab6 0xf4280847305fe 0x1af4019856102b2 0x144c06a83b1000a)) (q (w 0xb6c309855b023e 0x160435982f11056 0x194012400585da 0x6d4249856508e6) (w 0x80c0b280170412 0x1d443a5807b0762 0x148c178882b0e86 0x7a4176855b00c6)))) (q (q (q (w 0x1d1c01f83b08017 0x6a00ac2ed0e7a 0x156c29180050786 0xa002c48b05da) (w 0xf4c39f806f0406 0x2c3598015000a 0x160403181e90a46 0xbc441582ed0ab6)) (q (w 0x9c009800100b2 0x1d2000c053006a 0x4003400380d6 0x19e405386cc800b) (w 0x1432d40078042 0x4e03b89928017 0xf2a00ac1810c19 0xf2416683230812))) (q (q (w 0x7a200bc00b0002 0x1b4c00b86db008e 0x1b4436380270aee 0x5e02c80530d2a) (w 0x412c80130795 0x5404140018016 0x282c1ff80010db6 0x16436a86cd0006)) (q (w 0x1b34031801e8003 0xe36a86d300a6 0x16400b86cf0002 0xd3412780488003) (w 0x18c16380b503d2 0x9c36986cf00a6 0xa000c0010fde 0x14000802700b2)))))))) (q (q (q (w 0x14c03486c68003 0x4005816d0007 0x404c800a8027 0x20423040038006) (w 0xc009800100b2 0x2c4ad8001800a 0x167411686ce8007 0x401b8027023e)) (q (w 0xac00540038006 0x14c00380010006 0x60008003006e 0x83c00040038012) (w 0x1e0068000800b 0x2004c00f0001 0x24008400b841a 0x12a003c0070006))) (q (q (w 0x26005800504ce 0x15c02d802d0081 0xe00380030002 0x14005859b0095) (w 0x2d40138710800b 0x18c004870704aa 0x1e00080590e2a 0x95405a80e30e21)) (w 0x47c28980050e0e 0x16438a80070006 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h79 h84 h94 h95 h107 h120 h123 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u43 (R u15 (R u11 Z519 11) 15) 43)
  have u9 := (R u43 (R u15 (R u11 Z525 11) 15) 43)
  have u3 := (R u43 (R u15 (R u11 Z530 11) 15) 43)
  have u27 := (R u43 (R u15 (R u11 Z531 11) 15) 43)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1659,(R u120 Z2679 120),Z3823⟩,⟨(R u65 Z452 65),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3948⟩,⟨(R u84 Z948 84),(R u43 (R u11 Z2179 11) 43),Z3318,Z4077⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2365,Z3619,(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u84 Z184 84),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2745,Z3874⟩,⟨Z618,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2994,Z4005⟩,⟨(R u84 Z1021 84),Z2268,Z3417,Z4102⟩,⟨(R u18 Z1303 18),(R (R Z2460 u16 16) u47 47),Z3697,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1828 98),(R u127 (R u120 Z2837 120) 127),Z3904⟩,⟨(R Z665 u79 79),(R u120 Z2057 120),(R Z3096 u59 59),Z4032⟩,⟨(R u18 Z1077 18),(R Z2323 u125 125),Z3496,Z4147⟩,⟨(R u84 Z1429 84),Z2488,Z3747,(R u84 Z1429 84)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1887,(R u120 Z2908 120),(R Z3926 u12 12)⟩,⟨Z819,(R u34 Z2128 34),(R (R Z3201 u30 30) u61 61),Z4052⟩,⟨(R Z1181 u95 95),Z2341,Z3553,(R Z1181 u95 95)⟩,⟨(R u94 Z1529 94),(R (R Z2615 u55 55) u59 59),Z3791,(R u94 Z1529 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 (R u1 Z1669 1) 34),(R u120 Z2690 120),Z3839⟩,⟨Z486,(R u98 Z1942 98),Z2965,Z3955⟩,⟨(R u84 Z952 84),(R u43 Z2224 43),Z3325,Z4085⟩,⟨(R (R Z1256 u9 9) u27 27),Z2370,Z3635,(R (R Z1256 u9 9) u27 27)⟩⟩,⟨⟨Z194,(R u43 Z1754 43),(R Z2752 u125 125),Z3882⟩,⟨Z628,(R u39 Z2015 39),(R (R Z3016 u90 90) u114 114),Z4015⟩,⟨Z1038,(R Z2272 u107 107),Z3456,Z4128⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2466,Z3716,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1839 98),(R u127 Z2850 127),Z3910⟩,⟨(R (R Z694 u16 16) u30 30),(R u43 Z2067 43),(R (R Z3118 u123 123) u128 128),(R Z4036 u27 27)⟩,⟨(R u18 Z1095 18),(R Z2327 u125 125),Z3505,Z4155⟩,⟨Z1439,Z2513,Z3759,Z1439⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1901 u103 103),Z2912,(R Z3932 u12 12)⟩,⟨Z823,(R u34 Z2137 34),(R u94 Z3223 94),Z4059⟩,⟨Z1190,Z2345,Z3581,Z1190⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2633,Z3799,(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 (R u65 Z1695 65) 98),Z2700,Z3854⟩,⟨Z606,(R u98 Z1950 98),Z2971,Z3960⟩,⟨(R u84 (R u82 Z998 82) 84),(R u43 Z2231 43),Z3335,Z4092⟩,⟨Z1277,(R u127 Z2411 127),Z3665,Z1277⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1800 34),(R Z2776 u56 56),Z3886⟩,⟨(R Z643 u9 9),Z2026,Z3083,Z4020⟩,⟨Z1046,Z2276,Z3464,Z4133⟩,⟨Z1394,Z2474,Z3722,Z1394⟩⟩,⟨⟨Z275,(R u39 Z1854 39),(R u120 Z2892 120),Z3916⟩,⟨Z719,Z2109,(R Z3123 u128 128),(R Z4042 u27 27)⟩,⟨Z1141,Z2331,Z3524,Z4160⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2539 u81 81) u114 114),Z3764,(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z401,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),(R Z3938 u12 12)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4064⟩,⟨(R u84 Z1213 84),Z2356,Z3594,(R u84 Z1213 84)⟩,⟨Z1606,Z2643,Z3805,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1732 98),(R (R Z2724 u55 55) u61 61),Z3864⟩,⟨(R Z614 u75 75),(R u39 Z1965 39),Z2981,Z3987⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2262,Z3352,Z4098⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2456 u47 47),Z3683,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1811 34),Z2787,Z3900⟩,⟨Z653,(R u120 Z2053 120),Z3088,Z4026⟩,⟨Z1069,(R (R Z2297 u47 47) u61 61),Z3489,Z4139⟩,⟨(R u84 Z1425 84),(R Z2484 u128 128),Z3737,(R u84 Z1425 84)⟩⟩,⟨⟨(R u15 Z308 15),(R u39 Z1868 39),(R u120 Z2901 120),(R Z3922 u12 12)⟩,⟨Z815,Z2117,Z3194,(R Z4048 u27 27)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2336,Z3542,Z4167⟩,⟨(R u94 Z1478 94),(R u34 (R u18 Z2561 18) 34),Z3784,(R u94 Z1478 94)⟩⟩,⟨⟨Z405,(R u34 Z1918 34),Z2946,(R Z3944 u27 27)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u98 Z2161 98),(R u63 Z3270 63),Z4071⟩,⟨(R u120 Z1217 120),Z2361,Z3614,(R u120 Z1217 120)⟩,⟨(R u94 Z1643 94),Z2655,Z3810,(R u94 Z1643 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u34 (R u1 Z1663 1) 34),(R u120 (R u84 Z2680 84) 120),Z3830⟩,⟨(R Z455 u75 75),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3951⟩,⟨(R u84 Z949 84),(R u43 (R u11 Z2185 11) 43),Z3319,Z4078⟩,⟨(R u120 Z1228 120),Z2367,Z3620,(R u120 Z1228 120)⟩⟩,⟨⟨Z185,Z1746,(R Z2747 u125 125),Z3875⟩,⟨(R u15 Z620 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2997,Z4007⟩,⟨Z1023,Z2269,Z3445,Z4124⟩,⟨Z1369,Z2462,Z3703,Z1369⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1836 98),(R u127 (R u120 Z2841 120) 127),Z3905⟩,⟨(R Z667 u79 79),(R Z2059 u103 103),Z3111,Z4033⟩,⟨(R u18 Z1083 18),Z2324,Z3498,Z4149⟩,⟨Z1430,Z2499,Z3749,Z1430⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1888,(R (R u120 Z2909 120) u128 128),(R Z3927 u12 12)⟩,⟨Z820,(R u34 Z2131 34),Z3220,Z4055⟩,⟨Z1182,Z2342,Z3559,Z1182⟩,⟨(R u94 Z1530 94),(R (R Z2616 u55 55) u59 59),Z3793,(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R u65 Z1689 65) 98),(R u120 (R u84 Z2691 84) 120),Z3840⟩,⟨Z498,(R u98 Z1943 98),Z2966,Z3956⟩,⟨Z960,(R u43 Z2226 43),Z3327,Z4086⟩,⟨(R (R Z1259 u9 9) u27 27),Z2371,Z3637,(R (R Z1259 u9 9) u27 27)⟩⟩,⟨⟨(R u1 Z195 1),(R u43 (R u39 Z1763 39) 43),Z2753,Z3883⟩,⟨(R u15 Z632 15),(R u39 Z2016 39),(R (R Z3017 u90 90) u114 114),(R Z4017 u27 27)⟩,⟨Z1039,(R Z2273 u107 107),Z3460,Z4130⟩,⟨(R (R Z1391 u75 75) u123 123),Z2468,Z3718,(R (R Z1391 u75 75) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1840 98),(R u120 Z2886 120),Z3912⟩,⟨(R (R Z695 u16 16) u30 30),(R u43 Z2076 43),(R (R Z3119 u123 123) u128 128),(R Z4037 u27 27)⟩,⟨Z1129,(R Z2328 u125 125),Z3506,Z4156⟩,⟨(R u84 Z1440 84),Z2525,Z3760,(R u84 Z1440 84)⟩⟩,⟨⟨Z353,(R Z1904 u103 103),Z2920,(R Z3934 u12 12)⟩,⟨(R Z825 u79 79),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z4060⟩,⟨Z1196,Z2349,Z3582,Z1196⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z2636,Z3800,(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 (R Z1729 u2 2) 34),Z2706,Z3858⟩,⟨Z609,Z1955,Z2972,Z3981⟩,⟨(R u84 (R u82 Z999 82) 84),Z2235,Z3337,Z4093⟩,⟨Z1280,(R (R (R Z2430 u79 79) u103 103) u107 107),Z3670,Z1280⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1801 34),(R Z2779 u56 56),(R Z3895 u12 12)⟩,⟨Z650,Z2029,Z3085,Z4021⟩,⟨Z1048,Z2281,Z3465,Z4135⟩,⟨Z1407,Z2476,Z3724,Z1407⟩⟩,⟨⟨Z288,(R u39 Z1855 39),(R u120 Z2895 120),Z3917⟩,⟨(R u15 (R u11 Z735 11) 15),(R Z2111 u107 107),Z3177,(R Z4044 u27 27)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2332,Z3536,Z4161⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3765,(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z402,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z3939 u12 12)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2157 98),(R u63 Z3265 63),Z4066⟩,⟨(R u84 Z1214 84),Z2357,Z3595,(R u84 Z1214 84)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u31 31),(R Z2645 u123 123),Z3806,(R (R (R Z1629 u16 16) u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z165 u2 2) u3 3) u12 12) u20 20),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R Z615 u75 75),(R u39 Z1971 39),Z2989,Z3990⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2265,Z3366,Z4099⟩,⟨(R u18 Z1290 18),(R (R Z2457 u16 16) u47 47),Z3684,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1813 34),(R u120 Z2793 120),(R Z3901 u27 27)⟩,⟨Z654,(R u120 Z2054 120),(R Z3092 u59 59),Z4028⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2299 u47 47) u61 61),Z3491,Z4140⟩,⟨Z1426,(R Z2485 u128 128),Z3738,Z1426⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1872,(R u120 Z2904 120),(R (R Z3923 u12 12) u27 27)⟩,⟨Z816,(R u34 Z2119 34),(R Z3198 u61 61),(R Z4049 u27 27)⟩,⟨(R Z1177 u95 95),Z2337,Z3543,(R Z1177 u95 95)⟩,⟨(R u94 Z1479 94),Z2594,Z3786,(R u94 Z1479 94)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1922 34),Z2948,Z3945⟩,⟨Z917,(R u98 Z2163 98),(R u63 Z3271 63),Z4073⟩,⟨(R u120 Z1218 120),Z2362,Z3615,(R u120 Z1218 120)⟩,⟨(R u94 Z1644 94),(R (R Z2670 u20 20) u56 56),Z3813,(R u94 Z1644 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1666 1) 34),Z2681,Z3835⟩,⟨Z478,(R u98 Z1937 98),(R Z2962 u123 123),Z3952⟩,⟨(R u84 Z950 84),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3321,Z4083⟩,⟨Z1235,Z2368,Z3632,Z1235⟩⟩,⟨⟨(R u84 Z186 84),(R u43 (R u39 Z1751 39) 43),(R Z2748 u125 125),Z3880⟩,⟨(R u15 Z621 15),Z2011,Z3003,Z4011⟩,⟨Z1027,(R Z2270 u107 107),Z3451,Z4125⟩,⟨(R (R Z1388 u75 75) u95 95),Z2463,Z3704,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1837 98),(R u127 Z2843 127),Z3908⟩,⟨(R Z668 u79 79),Z2064,Z3112,(R Z4034 u27 27)⟩,⟨(R u18 Z1088 18),(R Z2325 u125 125),Z3500,Z4151⟩,⟨(R u84 Z1437 84),Z2511,Z3756,(R u84 Z1437 84)⟩⟩,⟨⟨Z329,Z1898,(R (R u120 Z2910 120) u128 128),(R Z3930 u12 12)⟩,⟨Z821,(R u34 Z2132 34),(R u94 Z3221 94),Z4056⟩,⟨Z1184,Z2343,Z3560,Z1184⟩,⟨(R u94 Z1536 94),(R (R Z2619 u55 55) u59 59),Z3794,(R u94 Z1536 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R u65 Z1692 65) 98),(R u120 (R u84 Z2692 84) 120),Z3841⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1948 98),Z2968,Z3958⟩,⟨Z961,(R u43 Z2228 43),Z3328,Z4089⟩,⟨Z1273,Z2375,Z3639,Z1273⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1794 u103 103) u107 107),Z2761,Z3884⟩,⟨(R u15 Z633 15),(R u39 Z2018 39),Z3071,Z4018⟩,⟨Z1043,(R Z2274 u107 107),Z3462,Z4131⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2470,Z3719,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z249,Z1850,(R u120 Z2888 120),Z3913⟩,⟨(R (R Z697 u16 16) u30 30),(R Z2089 u9 9),(R (R Z3120 u123 123) u128 128),(R Z4040 u27 27)⟩,⟨Z1130,Z2329,Z3517,Z4157⟩,⟨Z1447,(R (R Z2537 u81 81) u114 114),Z3762,Z1447⟩⟩,⟨⟨(R Z375 u16 16),Z1905,Z2921,(R Z3935 u12 12)⟩,⟨(R Z827 u79 79),(R u98 Z2148 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4062⟩,⟨(R (R Z1205 u20 20) u56 56),Z2351,Z3589,(R (R Z1205 u20 20) u56 56)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z2641 u123 123),Z3801,(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1730 98),(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R Z612 u75 75),(R u39 Z1959 39),Z2977,(R Z3983 u27 27)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2240,Z3339,Z4094⟩,⟨(R (R Z1282 u81 81) u90 90),Z2435,Z3680,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1802 34),(R u120 Z2781 120),Z3896⟩,⟨Z651,(R u120 Z2051 120),Z3086,Z4024⟩,⟨Z1063,Z2283,Z3467,Z4136⟩,⟨(R (R (R Z1415 u12 12) u20 20) u27 27),Z2479,Z3733,(R (R (R Z1415 u12 12) u20 20) u27 27)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u39 Z1866 39),(R u120 Z2897 120),(R Z3918 u12 12)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z2112 u107 107),Z3188,(R Z4045 u27 27)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2333,Z3538,Z4165⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3773,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z403,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z3941⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2158 98),(R u63 Z3267 63),Z4069⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2358,Z3596,(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u31 31),(R Z2646 u123 123),Z3808,(R (R (R Z1630 u16 16) u30 30) u31 31)⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1736 98),Z2733,Z3868⟩,⟨(R Z616 u75 75),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2990,Z3997⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2266,Z3372,Z4100⟩,⟨(R u18 Z1297 18),(R (R Z2458 u16 16) u47 47),Z3686,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1826 98),(R (R Z2804 u86 86) u114 114),Z3902⟩,⟨Z663,Z2055,(R Z3093 u59 59),Z4029⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2300 u47 47) u61 61),Z3493,Z4141⟩,⟨Z1427,(R Z2486 u128 128),Z3739,Z1427⟩⟩,⟨⟨(R u39 Z310 39),Z1877,(R (R u120 Z2906 120) u128 128),(R Z3924 u12 12)⟩,⟨Z817,(R u34 Z2122 34),(R (R Z3199 u30 30) u61 61),Z4050⟩,⟨(R Z1179 u95 95),Z2338,Z3545,(R Z1179 u95 95)⟩,⟨(R u94 Z1481 94),Z2597,Z3787,(R u94 Z1481 94)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1923 34),Z2958,Z3946⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2166,(R u63 Z3274 63),Z4074⟩,⟨(R u84 Z1225 84),Z2363,Z3616,(R u84 Z1225 84)⟩,⟨(R u94 Z1646 94),(R (R Z2673 u20 20) u56 56),Z3816,(R u94 Z1646 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1668 1) 34),(R u84 Z2682 84),Z3837⟩,⟨(R (R (R Z483 u2 2) u9 9) u12 12),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z3953⟩,⟨(R u84 Z951 84),Z2223,Z3323,Z4084⟩,⟨Z1242,Z2369,Z3633,Z1242⟩⟩,⟨⟨(R u84 Z187 84),(R u39 Z1752 39),(R Z2750 u125 125),Z3881⟩,⟨(R u15 Z622 15),(R u39 Z2013 39),(R (R Z3015 u90 90) u114 114),Z4013⟩,⟨Z1032,(R Z2271 u107 107),Z3452,Z4127⟩,⟨(R (R Z1389 u95 95) u123 123),Z2465,Z3706,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1838 98),(R u127 Z2847 127),Z3909⟩,⟨Z671,(R u43 Z2065 43),Z3113,(R Z4035 u27 27)⟩,⟨(R u18 Z1089 18),(R Z2326 u125 125),Z3503,Z4153⟩,⟨(R u84 Z1438 84),Z2512,Z3758,(R u84 Z1438 84)⟩⟩,⟨⟨Z332,(R Z1900 u103 103),(R (R u120 Z2911 120) u128 128),(R Z3931 u12 12)⟩,⟨Z822,(R u34 Z2134 34),(R u94 Z3222 94),Z4057⟩,⟨Z1185,Z2344,Z3561,Z1185⟩,⟨(R u94 Z1542 94),(R (R Z2620 u55 55) u59 59),Z3797,(R u94 Z1542 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1694 65) 98),(R u84 Z2693 84),Z3848⟩,⟨Z604,(R u98 Z1949 98),Z2969,Z3959⟩,⟨(R u84 (R u82 Z997 82) 84),(R u43 Z2229 43),Z3333,Z4091⟩,⟨Z1274,Z2380,Z3641,Z1274⟩⟩,⟨⟨(R u1 Z206 1),Z1799,Z2762,Z3885⟩,⟨(R u15 Z634 15),(R u39 Z2020 39),Z3082,Z4019⟩,⟨Z1044,Z2275,Z3463,Z4132⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2472,Z3721,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R Z270 u2 2),Z1852,(R u120 Z2891 120),Z3915⟩,⟨(R u94 Z700 94),Z2096,(R (R Z3122 u123 123) u128 128),(R Z4041 u27 27)⟩,⟨Z1132,Z2330,Z3521,Z4159⟩,⟨Z1464,(R (R Z2538 u81 81) u114 114),Z3763,Z1464⟩⟩,⟨⟨Z400,(R u34 Z1906 34),Z2922,(R Z3937 u12 12)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2151 98),(R u127 Z3260 127),Z4063⟩,⟨(R (R Z1208 u20 20) u56 56),Z2354,Z3591,(R (R Z1208 u20 20) u56 56)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z2642 u123 123),Z3803,(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1731 98),(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R Z613 u75 75),(R u39 Z1962 39),Z2978,Z3985⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2261,Z3341,Z4097⟩,⟨(R (R Z1285 u81 81) u90 90),Z2446,Z3682,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z218,(R u34 Z1810 34),(R u120 Z2782 120),Z3898⟩,⟨Z652,Z2052,Z3087,Z4025⟩,⟨Z1064,Z2285,Z3488,Z4138⟩,⟨(R (R (R Z1418 u12 12) u20 20) u27 27),(R Z2482 u128 128),Z3735,(R (R (R Z1418 u12 12) u20 20) u27 27)⟩⟩,⟨⟨Z300,(R u39 Z1867 39),(R u120 Z2898 120),(R Z3920 u12 12)⟩,⟨Z814,(R Z2114 u107 107),Z3191,(R Z4047 u27 27)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2335,Z3540,Z4166⟩,⟨(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3774,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z404,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z3943⟩,⟨(R u18 Z894 18),(R u98 Z2160 98),(R u63 Z3268 63),Z4070⟩,⟨Z1216,Z2359,Z3613,Z1216⟩,⟨(R (R Z1631 u16 16) u31 31),Z2647,Z3809,(R (R Z1631 u16 16) u31 31)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R u98 Z1739 98),Z2736,Z3873⟩,⟨Z617,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2992,Z3999⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2267,Z3399,Z4101⟩,⟨(R u18 Z1302 18),(R (R Z2459 u16 16) u47 47),Z3688,(R u18 Z1302 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1827 98),(R u127 (R u120 Z2834 120) 127),Z3903⟩,⟨Z664,(R u120 Z2056 120),(R Z3094 u59 59),Z4031⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2302 u47 47) u61 61),Z3495,Z4143⟩,⟨(R u84 Z1428 84),(R Z2487 u128 128),Z3745,(R u84 Z1428 84)⟩⟩,⟨⟨(R u15 Z314 15),Z1886,(R (R u120 Z2907 120) u128 128),(R Z3925 u12 12)⟩,⟨Z818,(R u34 Z2125 34),(R (R Z3200 u30 30) u61 61),Z4051⟩,⟨(R Z1180 u95 95),Z2339,Z3546,(R Z1180 u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2598,Z3789,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1924 34),(R (R Z2959 u123 123) u125 125),Z3947⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),(R u43 (R u11 Z2174 11) 43),Z3317,Z4076⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2364,Z3618,(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z1657 u95 95) u128 128),(R u120 Z2678 120),Z3817,(R (R Z1657 u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
