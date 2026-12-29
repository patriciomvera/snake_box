import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2569485 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1466419) (lf 16443482325) (lf 3187075)) (node (lf 10403111059) (lf 66524816023577) (lf 8389369933) (lf 83572547584016)) (node (lf 981886983751221386) (lf 630857) (lf 132506789159081) (lf 131953878499386)) (node (lf 3825606697) (lf 15906611405) (lf 134706483585203) (lf 3825606697))) (node (node (lf 13356032135) (lf 133603213615283) (lf 118761685926038) (lf 3309861)) (node (lf 47832446984211) (lf 103366643826842) (lf 6241853521) (lf 102264782405656)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 1062978719843958954) (lf 133055269191766)) (node (lf 58827831861259) (lf 7583965261) (lf 13724936103172250435636) (lf 58827831861259))) (node (node (lf 13624254603) (lf 12685058227) (lf 103972048106303450790821912) (lf 3326269)) (node (lf 31338296188951) (lf 68723839311917) (lf 16242262243) (lf 126454307012636)) (node (lf 106113677861009) (lf 15638077641) (lf 138554573168874) (lf 136355146301546)) (node (lf 26941189349415) (lf 63228026183699) (lf 66528305946681) (lf 26941189349415))) (node (node (lf 114910844559497) (lf 12282380454) (lf 50583642390554) (lf 3162467)) (node (lf 50031738724379) (lf 1135011022429913244) (lf 66528037642343) (lf 2064508)) (node (lf 10847144912192706764806) (lf 128656552321162) (lf 62129655382064) (lf 10847144912192706764806)) (node (lf 62125695688721) (lf 1089990970819895442) (lf 68727329235005) (lf 62125695688721)))) (node (node (node (lf 9799024774) (lf 63225475784723) (lf 1761367) (lf 3285391)) (node (lf 14161240211) (lf 1531963) (lf 139103053766869) (lf 105562780467216)) (node (lf 51131384602653) (lf 1745101) (lf 1925227) (lf 117660629778496)) (node (lf 11342766217) (lf 663627) (lf 134156727763122) (lf 11342766217))) (node (node (lf 110511187370119) (lf 133603213598867) (lf 1777753) (lf 3309863)) (node (lf 118207768879251) (lf 1548349) (lf 6174736464) (lf 126454038577176)) (node (lf 8117414157133615890572) (lf 1646665) (lf 62129722712109) (lf 128657491050586)) (node (lf 102816082649227) (lf 132505178579089) (lf 139104664576213) (lf 102816082649227))) (node (node (lf 909820593553113227) (lf 16443220149) (lf 119311441666201) (lf 3227973)) (node (lf 119307817394327) (lf 106115557187765) (lf 57181517660230) (lf 138548935098396)) (node (lf 160532187676712) (lf 1663051) (lf 1974447) (lf 138554572243056)) (node (lf 26391433527334) (lf 120410953392339) (lf 66528238829624) (lf 26391433527334))) (node (node (lf 936845490254913676) (lf 100617260679318) (lf 120960977617050) (lf 3309929)) (node (lf 10404368996933625331722) (lf 35738222010401) (lf 66527500754985) (lf 105565330604086)) (node (lf 127005875314855) (lf 6241755211) (lf 132507057856721) (lf 127005875314855)) (node (lf 91880723694654925561987088) (lf 6241820755) (lf 68726725247036) (lf 91880723694654925561987088)))) (node (node (node (lf 581639) (lf 63225878437907) (lf 48384350765126) (lf 3211543)) (node (lf 117108257235091) (lf 32989308665882) (lf 139103053766813) (lf 128652524994576)) (node (lf 121508719730843) (lf 6912811079) (lf 59380809351210) (lf 131954281152576)) (node (lf 15637749897) (lf 1712209) (lf 66528306159701) (lf 15637749897))) (node (node (lf 110512261243017) (lf 1089973376620322962) (lf 5973401625) (lf 3309873)) (node (lf 118209782145171) (lf 68723839311931) (lf 1859683) (lf 136349643374616)) (node (lf 2214830097) (lf 5973352521) (lf 68727060930605) (lf 138553095848026)) (node (lf 128655344099466) (lf 131955422724240) (lf 139104664330421) (lf 128655344099466))) (node (node (lf 112710479126669) (lf 31339772796967) (lf 977398781112287384) (lf 3162439)) (node (lf 720660063086346376) (lf 139100906021045) (lf 15638257891) (lf 1572928)) (node (lf 30239724216359) (lf 7181262859) (lf 131957100691630) (lf 30239724216359)) (node (lf 96768768688294) (lf 120410819158163) (lf 16712106216) (lf 96768768688294))) (node (node (lf 1812127763) (lf 35737953558553) (lf 6241869909) (lf 3342701)) (node (lf 120407060603019) (lf 35738154893344) (lf 13282196222757367775272) (lf 131953610063926)) (node (lf 127005875298439) (lf 7315628109) (lf 64329148555315) (lf 127005875298439)) (node (lf 132504104607919) (lf 7852499029) (lf 139104127525053) (lf 132504104607919)))) (node (node (node (lf 11208302727) (lf 102816619602099) (lf 119311441748119) (lf 3178789)) (node (lf 954862087519248530) (lf 103916399648923) (lf 995415378645057692) (lf 138548129792016)) (node (lf 103914386137229) (lf 6912794631) (lf 15906726059) (lf 119861129461846)) (node (lf 58827026571307) (lf 7583965257) (lf 68727597867093) (lf 58827026571307))) (node (node (lf 614411) (lf 7852171315) (lf 5973385241) (lf 3326259)) (node (lf 963870386017198226) (lf 68723570860061) (lf 194621209395299) (lf 102265050841116)) (node (lf 4362346513) (lf 14564270279) (lf 139104396091627) (lf 136354877866086)) (node (lf 4094042157) (lf 63227623530515) (lf 1135043461982617780) (lf 4094042157))) (node (node (lf 385035) (lf 30790016876566) (lf 51133398212635) (lf 3293523)) (node (lf 972865490711134344) (lf 139101174472861) (lf 15504007367) (lf 1917034)) (node (lf 56628540203047) (lf 120410282221707) (lf 62129722499121) (lf 56628540203047)) (node (lf 35737416622121) (lf 133605361344659) (lf 136905574121688) (lf 35737416622121))) (node (node (lf 5570256915) (lf 35737953542169) (lf 68725718605909) (lf 3342709)) (node (lf 837755303000948874) (lf 12953551024) (lf 136904835915977) (lf 117660227125306)) (node (lf 1384489) (lf 13758980237) (lf 63779392602162) (lf 1384489)) (node (lf 132503030800529) (lf 14295916693) (lf 139104060407996) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 32439284441139) (lf 14832803989) (lf 3195139)) (node (lf 12013723795) (lf 66524279021593) (lf 6241755165) (lf 85771570872336)) (node (lf 1286173) (lf 178126521466952) (lf 136904835670185) (lf 133053390143546)) (node (lf 7046832169) (lf 14832738445) (lf 133605898215603) (lf 7046832169))) (node (node (lf 891803995751907463) (lf 102816619585683) (lf 972895731106496662) (lf 3326245)) (node (lf 47832446984199) (lf 103366643761306) (lf 6241853473) (lf 105563317338136)) (node (lf 8117414157133615939732) (lf 126458200129735) (lf 1941613) (lf 136353804124246)) (node (lf 10994520702001000833034) (lf 7583965257) (lf 139104933028083) (lf 10994520702001000833034))) (node (node (lf 11476885643) (lf 12148170901) (lf 136903762043093) (lf 3350935)) (node (lf 48932092846103) (lf 68723839311901) (lf 1892455) (lf 128653330300956)) (node (lf 88521156264080) (lf 15638143177) (lf 131957302051020) (lf 138554169589866)) (node (lf 3288719403) (lf 12470404365078758055954) (lf 66527500640313) (lf 3288719403))) (node (node (lf 792721505079361672) (lf 12282380438) (lf 50033282596890) (lf 3309923)) (node (lf 50031738707987) (lf 1135012671898681500) (lf 62129454243913) (lf 105564793733166)) (node (lf 100617059377319) (lf 128657491845258) (lf 62129386946608) (lf 100617059377319)) (node (lf 62126769446957) (lf 1089990970954113170) (lf 68727262249052) (lf 62126769446957)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 48934106587207) (lf 3293443)) (node (lf 14161436819) (lf 33539064487979) (lf 121510733455517) (lf 117657408552976)) (node (lf 103914654638235) (lf 14228750536) (lf 59930565173323) (lf 119859653066816)) (node (lf 15637749927) (lf 663623) (lf 133605831098546) (lf 15637749927))) (node (node (lf 92919001391241) (lf 837769598330101906) (lf 5973401685) (lf 3162411)) (node (lf 100615582834823) (lf 35738222026805) (lf 6174736416) (lf 128653061865496)) (node (lf 1318945) (lf 5436416071) (lf 68726792478797) (lf 131956025983066)) (node (lf 129205167055019) (lf 132505178546321) (lf 139104664576181) (lf 129205167055019))) (node (node (lf 86321394720907) (lf 16443154581) (lf 136903762043033) (lf 3260741)) (node (lf 119307280507017) (lf 106115557187741) (lf 57181517660198) (lf 1425454)) (node (lf 1482921) (lf 6107537483) (lf 1925351) (lf 136355683172466)) (node (lf 11879702699) (lf 133605092925651) (lf 66527433523256) (lf 11879702699))) (node (node (lf 936845490254913672) (lf 35737953558581) (lf 120960977551514) (lf 3342697)) (node (lf 102814874558611) (lf 35738221944865) (lf 66528037642313) (lf 119858981978166)) (node (lf 127004935774343) (lf 7315497035) (lf 132507057856689) (lf 127004935774343)) (node (lf 106114751783081) (lf 7852433491) (lf 139104664527069) (lf 106114751783081)))) (node (node (node (lf 4764917767) (lf 11289668611578937106450) (lf 48384350765078) (lf 3277079)) (node (lf 99516339658901) (lf 32989308600346) (lf 139103053717661) (lf 131951059927056)) (node (lf 121506840682645) (lf 56630687899719) (lf 59380809154602) (lf 133053792796736)) (node (lf 1044931881915957384) (lf 663629) (lf 66528306159669) (lf 1044931881915957384))) (node (node (lf 1138699) (lf 1482805) (lf 66526426882121) (lf 3162419)) (node (lf 118209782145159) (lf 68723570860085) (lf 63229100089443) (lf 138548666662936)) (node (lf 4362346525) (lf 7047094345) (lf 68726792233005) (lf 128658296356966)) (node (lf 3288703019) (lf 1728595) (lf 1135043461982863572) (lf 3288703019))) (node (node (lf 112160656171146) (lf 31339772796951) (lf 1117012018828214424) (lf 3162443)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 15638257863) (lf 1753174)) (node (lf 56628003282983) (lf 58829979607051) (lf 1974385) (lf 56628003282983)) (node (lf 1450033) (lf 133605361377491) (lf 16712106200) (lf 1450033))) (node (node (lf 3422740499) (lf 66524816023607) (lf 6241869901) (lf 3285391)) (node (lf 120409073885339) (lf 35738154827808) (lf 13282196226605859799080) (lf 136351656640566)) (node (lf 819750800968704134) (lf 14027432139) (lf 63228563054643) (lf 819750800968704134)) (node (lf 132503030849681) (lf 14564368595) (lf 139104597410012) (lf 132503030849681)))) (node (node (node (lf 13355786375) (lf 100617462112403) (lf 119311441649815) (lf 3195173)) (node (lf 1237015) (lf 103916399583387) (lf 1135028616763703452) (lf 85772107743256)) (node (lf 121508719730837) (lf 56630687883271) (lf 130307900137643) (lf 126458199326806)) (node (lf 58827831877675) (lf 925777) (lf 68727597867061) (lf 58827831877675))) (node (node (lf 2885902347) (lf 4094107701) (lf 8120901705) (lf 3211577)) (node (lf 963870386017198214) (lf 35738221977629) (lf 133606435250403) (lf 105563585773596)) (node (lf 88521223381137) (lf 15638012103) (lf 132507057873101) (lf 138553901154406)) (node (lf 7315267629) (lf 63228026216531) (lf 2039929) (lf 7315267629))) (node (node (lf 385031) (lf 30239925518358) (lf 50033349713947) (lf 3211609)) (node (lf 972865490711117960) (lf 139100905971869) (lf 15504007335) (lf 1966192)) (node (lf 56628003266567) (lf 129206375243915) (lf 62129454063665) (lf 56628003266567)) (node (lf 62125695688745) (lf 1089990970954121427) (lf 2072701) (lf 62125695688745))) (node (node (lf 5570453523) (lf 66524816023605) (lf 68725718605853) (lf 3252619)) (node (lf 981870491076804746) (lf 12953551008) (lf 136904835915945) (lf 119859250413626)) (node (lf 3288670247) (lf 14832771277) (lf 63228495937586) (lf 3288670247)) (node (lf 132504104607889) (lf 14832836821) (lf 1139544861982818492) (lf 132504104607889))))) (node (node (node (node (lf 1204359) (lf 63225610018867) (lf 16443416725) (lf 3227907)) (node (lf 14161207443) (lf 94298575369917379513745432) (lf 8389369885) (lf 1179664)) (node (lf 33537319477275) (lf 1679561) (lf 1080992019110232232) (lf 136351925076026)) (node (lf 7046897705) (lf 8707854109071898132620) (lf 134156727894226) (lf 7046897705))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 118761685827734) (lf 3162407)) (node (lf 10256632912558071889926) (lf 846779546229620890) (lf 6241787937) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 117661167575174) (lf 68727060930667) (lf 138552827412566)) (node (lf 10994736874783114616842) (lf 5436416017) (lf 136905641320661) (lf 10994736874783114616842))) (node (node (lf 13624369291) (lf 16443154611) (lf 119311441764505) (lf 3178821)) (node (lf 84122774184073) (lf 95507501207548606221221916) (lf 57731273482311) (lf 131951865233436)) (node (lf 105563922071704) (lf 14564270217) (lf 1974507) (lf 133057014022256)) (node (lf 3288719399) (lf 12470512451469814947858) (lf 66528238960728) (lf 3288719399))) (node (node (lf 936836693155217544) (lf 100617260679318) (lf 121510733439179) (lf 3342691)) (node (lf 50031738707979) (lf 1581121) (lf 62129454243881) (lf 131953073193006)) (node (lf 96218610196615) (lf 1679437) (lf 16175177937) (lf 96218610196615)) (node (lf 62126769446953) (lf 1744981) (lf 68727262249020) (lf 62126769446953)))) (node (node (node (lf 188423) (lf 63225878470707) (lf 48934106587159) (lf 3326211)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 139103053766861) (lf 119856431841296)) (node (lf 121506840682651) (lf 1630279) (lf 59930565173291) (lf 126456722931776)) (node (lf 11879653513) (lf 614471) (lf 2007157) (lf 11879653513))) (node (node (lf 110511187435657) (lf 1089971177462849682) (lf 5973401673) (lf 3244331)) (node (lf 118207768879239) (lf 35738222026797) (lf 6174670880) (lf 131951596797976)) (node (lf 35736342732825) (lf 5973286983) (lf 68726792478765) (lf 133055537627226)) (node (lf 129205167022219) (lf 131955422757064) (lf 139104933028053) (lf 129205167022219))) (node (node (lf 112709673787531) (lf 1098981675319574676) (lf 136903762026649) (lf 3293509)) (node (lf 119307817394325) (lf 139101174472891) (lf 57181517430822) (lf 1490998)) (node (lf 1474728) (lf 7181393995) (lf 1925295) (lf 138554706460786)) (node (lf 11879702695) (lf 118211795902611) (lf 136905641238745) (lf 11879702695))) (node (node (lf 7674638256168252833928) (lf 66524279136309) (lf 120410617757850) (lf 3178861)) (node (lf 120407060603027) (lf 35737953509409) (lf 66528037642281) (lf 126456051843126)) (node (lf 100617059360903) (lf 6241787981) (lf 1085497268139327664) (lf 100617059360903)) (node (lf 97318524493969) (lf 6241853525) (lf 139104664527037) (lf 97318524493969)))) (node (node (node (lf 4765048839) (lf 11289920813158069854226) (lf 48384350666774) (lf 3244315)) (node (lf 117108525703317) (lf 32438948806682) (lf 139103053652125) (lf 133050571571216)) (node (lf 103914654638221) (lf 6912925767) (lf 58830449360938) (lf 136352327729216)) (node (lf 1400875) (lf 7583965261) (lf 68727329415253) (lf 1400875))) (node (node (lf 221195) (lf 3825639475) (lf 66526426882073) (lf 3277107)) (node (lf 819738705199775878) (lf 33539064438813) (lf 194620672491619) (lf 1277980)) (node (lf 2214797329) (lf 7047159881) (lf 13429788191944845393964) (lf 131956831289446)) (node (lf 4094009387) (lf 50033618231379) (lf 1117027414004367540) (lf 4094009387))) (node (node (lf 139271) (lf 30790016974886) (lf 1794139) (lf 3342667)) (node (lf 972865490711134356) (lf 106115557138589) (lf 15638257831) (lf 1785946)) (node (lf 56628540153895) (lf 12175328519691929477130) (lf 62129722695761) (lf 56628540153895)) (node (lf 35737416622125) (lf 120410953375891) (lf 136905574121688) (lf 35737416622125))) (node (node (lf 5570224147) (lf 66524279136297) (lf 8389369947) (lf 3277173)) (node (lf 120409073868947) (lf 35737886392352) (lf 136905372803303) (lf 138550679928886)) (node (lf 1035923583082487942) (lf 14832738507) (lf 63779392733266) (lf 1035923583082487942)) (node (lf 106114751733905) (lf 14832804051) (lf 139104597409980) (lf 106114751733905)))) (node (node (node (lf 11208417415) (lf 133602945179827) (lf 118211661586583) (lf 3227941)) (node (lf 30238247673875) (lf 102816351084699) (lf 1135028616763637916) (lf 1245208)) (node (lf 121508719730829) (lf 12027736550504451858438) (lf 15772442827) (lf 128657222615126)) (node (lf 58827831894059) (lf 663569) (lf 13724918087124272185396) (lf 58827831894059))) (node (node (lf 10403029131) (lf 7852204085) (lf 5973286937) (lf 3277113)) (node (lf 963870385950048390) (lf 68723839311925) (lf 15705358563) (lf 117658213859356)) (node (lf 106113677893785) (lf 13490512009) (lf 139104127639757) (lf 131957099724906)) (node (lf 7315365933) (lf 50033618214931) (lf 66528306077785) (lf 7315365933))) (node (node (lf 5436219409) (lf 100617327796375) (lf 50583642456138) (lf 3244381)) (node (lf 1269787) (lf 864795044787683484) (lf 1044962122311188646) (lf 1982578)) (node (lf 56628540137479) (lf 129207314768011) (lf 62129655578704) (lf 56628540137479)) (node (lf 35737416622097) (lf 981902380739747986) (lf 68727329366109) (lf 35737416622097))) (node (node (lf 10403094675) (lf 35737953443865) (lf 8389369941) (lf 3187075)) (node (lf 981886983818403986) (lf 106115489988768) (lf 136905372803273) (lf 126456320278586)) (node (lf 3825541159) (lf 15906513101) (lf 134706483716307) (lf 3825541159)) (node (lf 1080969475564880040) (lf 16443449557) (lf 1139544861982818492) (lf 1080969475564880040))))) (node (node (node (node (lf 1204363) (lf 63225878454323) (lf 9003002018649834406036) (lf 3260675)) (node (lf 12013756563) (lf 94300641436780481642561560) (lf 105181121517887267174711324) (lf 95667175669776)) (node (lf 51129505521691) (lf 1745097) (lf 1117024664621220008) (lf 138550948364346)) (node (lf 11879653543) (lf 5436432455) (lf 134156727894194) (lf 11879653543))) (node (node (lf 92919001325703) (lf 133602945163411) (lf 118211594469526) (lf 3211559)) (node (lf 100615582834835) (lf 102816283967642) (lf 5973352481) (lf 119856968712216)) (node (lf 8117414155484147122316) (lf 126457260597382) (lf 62129722712141) (lf 126458467762266)) (node (lf 10994736881380184383498) (lf 7583965201) (lf 136905641320629) (lf 10994736881380184383498))) (node (node (lf 13624500363) (lf 12685058197) (lf 136903762043081) (lf 3195205)) (node (lf 119307280507029) (lf 95509714816837451367415836) (lf 57731273482279) (lf 136349911810076)) (node (lf 105563922071696) (lf 8560262142083443769480) (lf 1974503) (lf 136355548954736)) (node (lf 3154468903) (lf 12470512453668838203410) (lf 66528238960696) (lf 3154468903))) (node (node (lf 936845489248239752) (lf 12282282134) (lf 120960977617098) (lf 3211625)) (node (lf 10404224881745549475850) (lf 35738222010417) (lf 66527500755017) (lf 102266795671606)) (node (lf 100616656707719) (lf 5436448843) (lf 16175177905) (lf 100616656707719)) (node (lf 62126769446929) (lf 5973385299) (lf 68727262117948) (lf 62126769446929)))) (node (node (node (lf 319495) (lf 63225610002451) (lf 48934106488855) (lf 3350935)) (node (lf 86321931657363) (lf 32989308665898) (lf 121510733389981) (lf 126453501706256)) (node (lf 103914386186389) (lf 5839069255) (lf 59380809351242) (lf 128655746220096)) (node (lf 15637815465) (lf 5369315398) (lf 68727597867123) (lf 15637815465))) (node (node (lf 110512261177481) (lf 1089973376486105234) (lf 8120901719) (lf 3309867)) (node (lf 118209782161559) (lf 35738222026781) (lf 5906235424) (lf 133051108442136)) (node (lf 2214830105) (lf 7047028807) (lf 68727060930637) (lf 136354072559706)) (node (lf 128654538793098) (lf 131955422757008) (lf 139104933028021) (lf 128654538793098))) (node (node (lf 112710479093899) (lf 1499191) (lf 136903761928345) (lf 3342661)) (node (lf 119307280490633) (lf 103916399665309) (lf 56631426072614) (lf 1523770)) (node (lf 1368103) (lf 6107521035) (lf 1892527) (lf 138555109113976)) (node (lf 11745452199) (lf 133605361361107) (lf 136905574121688) (lf 11745452199))) (node (node (lf 1204243) (lf 35737953558569) (lf 1810525) (lf 3244397)) (node (lf 102814874558603) (lf 35738154893360) (lf 13282160193960348811304) (lf 128655075131446)) (node (lf 127005875364007) (lf 7315529805) (lf 1990771) (lf 127005875364007)) (node (lf 106114751783057) (lf 7852466261) (lf 139104664395965) (lf 106114751783057)))) (node (node (node (lf 10134560903) (lf 11289920815357093109778) (lf 47834259308566) (lf 3277083)) (node (lf 954862087250813074) (lf 103916399648939) (lf 1135028616763703500) (lf 136349106503696)) (node (lf 121508719763613) (lf 5839052807) (lf 15906726115) (lf 138551351017536)) (node (lf 32438747504683) (lf 663625) (lf 68727329415221) (lf 32438747504683))) (node (node (lf 352267) (lf 4094074931) (lf 8120901717) (lf 3309875)) (node (lf 963853893275631750) (lf 68723570860077) (lf 194621209362531) (lf 100066027552796)) (node (lf 4362346521) (lf 14027399367) (lf 13429788193594314162220) (lf 133056342933606)) (node (lf 7315234859) (lf 63227757764691) (lf 1135041812513849524) (lf 7315234859))) (node (node (lf 385041) (lf 30790016974870) (lf 51133398278219) (lf 3162451)) (node (lf 972861642219094152) (lf 139101174472885) (lf 128108608413863) (lf 1884262)) (node (lf 30239724199943) (lf 129207314784459) (lf 62129722695729) (lf 30239724199943)) (node (lf 62125695688749) (lf 133605092909203) (lf 16712007896) (lf 62125695688749))) (node (node (lf 3422773267) (lf 66524279136281) (lf 6241869853) (lf 3309941)) (node (lf 120409073868939) (lf 106115489988768) (lf 132506789404841) (lf 105565599039546)) (node (lf 1035927981128999046) (lf 15906480331) (lf 63779392733234) (lf 1035927981128999046)) (node (lf 132504104607913) (lf 16443416787) (lf 139104597278908) (lf 132504104607913)))) (node (node (node (lf 13355901063) (lf 102816485367955) (lf 118761685926086) (lf 3260709)) (node (lf 47832447000599) (lf 103366643826858) (lf 1135028616360984732) (lf 100065759117336)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 15772442795) (lf 131955757547606)) (node (lf 58827026554891) (lf 7583965201) (lf 13724936101522781667380) (lf 58827026554891))) (node (node (lf 11476770955) (lf 7852236853) (lf 8120901657) (lf 3277117)) (node (lf 1253401) (lf 35738221912093) (lf 16242229475) (lf 119857237147676)) (node (lf 106113677893777) (lf 14564335817) (lf 139104396091597) (lf 133056611369066)) (node (lf 1433647) (lf 63227757748243) (lf 66528306077753) (lf 1433647))) (node (node (lf 97316510998665) (lf 100617260679318) (lf 50583642456090) (lf 3318163)) (node (lf 32437539397651) (lf 1135012671898730676) (lf 1908841) (lf 2031736)) (node (lf 10846928735012546469894) (lf 128657491853515) (lf 62129655578672) (lf 10846928735012546469894)) (node (lf 62126769446959) (lf 1089988771796639890) (lf 68727329366077) (lf 62126769446959))) (node (node (lf 12013707411) (lf 66524816023593) (lf 6241820701) (lf 3219847)) (node (lf 981886983818403978) (lf 12953452704) (lf 136905372803241) (lf 128655343566906)) (node (lf 7046766631) (lf 14027432077) (lf 134706483716275) (lf 7046766631)) (node (lf 1080961229026295952) (lf 14564368533) (lf 3162371) (lf 1080961229026295952))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b8a3a8c3d3083d 0x1a22371c1e103ce 0x1a1e371868703be 0xc2a344c39b071d) (w 0x10fc35446e3867e 0x1ab23aac4e10ea7 0x1ce23abc747087e 0x37415047538ea6)) (q (w 0x1d6e224830a8eb3 0x1a3a3aec4e10b89 0x1a12347c735074e 0x18823afc6db074e) (w 0xc0c0a4864d0cbe 0x1d8e1b986e28ec3 0x18743b2c67b0cdd 0x19223b3c1490a6a))) (q (q (w 0x14d618185350eca 0x99a3b2c1590391 0x77c17a476982da 0x1cac23b86c48ed7) (w 0x1dbe21784ae8edb 0xbd425785c30ac5 0x1dce11480088ee3 0x1864319c67d0c65)) (q (w 0x9523bac149042a 0xac4177477784e6 0x166c15985e48ef3 0x76c276855e8ef7) (w 0xcdc19f84248efb 0x1d6615487588eff 0x16223c0c44b0bad 0xb4c15047838b46)))) (q (q (q (w 0x1b4416c86e08f0b 0x1e260fb82fe8f0f 0x3b43c5c0f10011 0x223c7c6fb0f1b) (w 0x1e3c3c8c0eb01de 0x1d6e222875a8f1f 0x3f607f800701f9 0x9a207fc2010521)) (q (w 0x1234185479382de 0x1e5e22585d28f2b 0x186a3ccc18b0299 0x18ee0a4863b0cfe) (w 0x18d23cdc1eb0299 0x182630f82170c12 0x188a31ac6450605 0x174a307c1490c1e))) (q (q (w 0x169c3cc46238b46 0xa823ccc5d30bae 0x10c14f479d859a 0xf54210479f8542) (w 0x1e8e0f882f88f43 0x2623d2c5a30b0d 0x46e12384030236 0x734123c24104c1)) (q (w 0xeec39347a78f36 0xabc36447a98e6e 0xb0c17947ab8562 0x1ebe27084cc8f5b) (w 0x1b743d8c4b30db1 0x1ed612180988f67 0x1ede22283cd0841 0x1ee61648219053d))))) (q (q (q (q (w 0x1eee053822304c5 0x17fa3dec03f00c5 0x430c87bf8cfa 0x6640cf87c18292) (w 0x1f1621f85c88f87 0x1c3a3e3c58f0dbd 0x1b823e4c74104e6 0x17fc00047c78f8e)) (q (w 0x163c2bc45ff8c02 0x9c413986b08c03 0x1f362c785e68f97 0x133a3e2c2770f89) (w 0x12142f147cf82b2 0x1f4e29185e48fa3 0x158a3eac27305e9 0x17ca3ebc3a703c2))) (q (q (w 0x63406c47d98b1a 0x163415485f68fb7 0x1f7e1d385628fbb 0x14e42f947e189c2) (w 0x1f9613986d08fc7 0x119c244c4890f29 0x1f9e1fe85b48f2b 0x1f623f4c2450bed)) (q (w 0x17da3ecc5750a46 0x16d23f5c46f0b1a 0x1fb62fc85f30492 0x144a3f7c20d0521) (w 0x7d403147f1833a 0x1fd625985148fe7 0x9523fbc5230bf1 0x19f432b47f982b2)))) (q (q (q (w 0x13223fdc6450caf 0x19f432947fd89be 0x1ffe16685f68ca7 0x1a4a400c1d30ac1) (w 0x6fc0ef86e503ba 0x200e29285e88dcb 0x11b2402c2770e29 0x14942b0480787a6)) (q (w 0x202e1fd830a9013 0x20361fe83450615 0x1c3a407c20104d1 0x143a408c70d0966) (w 0x137c2eb47d98fb2 0x20560c785d69027 0x191240bc1d305fd 0x191618180010f7e))) (q (q (w 0x1efe115824105f5 0x20662a7854d0979 0x206e101820b0f81 0x17bc40ec2490b71) (w 0x20861a0830a903f 0xa9a411c22504d1 0xff42f94825844a 0xbe017830a904f)) (q (w 0x1272192c3390649 0x12ba24dc49b0612 0xf4c210449d874e 0x20ae20085849053) (w 0x19a304c6090291 0x22416c37b0706 0x11a2417c0b10166 0x162a418c46d06ea)))))) (q (q (q (q (q (w 0x163c2e44833844a 0x20de23a845c906b 0xd2e1a5834f0c89 0x11a4233804506c1) (w 0x20e616182f0869f 0x20ee12285810b69 0x101e20e841b080d 0xbea20ec5250a1d)) (q (w 0xed4322483d827a 0x92414f483f877a 0x10fc2e54841848a 0x8942c3484389c2) (w 0x138c1d1855c908b 0x212610e814c908f 0x122425c39b0ab9 0x6b4412484d8096))) (q (q (w 0x21461cb84ae909f 0x12aa429c43f0955 0x61c0ba485588de 0x216616c82fa90af) (w 0x12aa42dc3150829 0x59c133485d890a 0x218623a84aa90bf 0xc0a431c2cb1079)) (q (w 0x94068464f8c9e 0x219e16c883c90cb 0x1dca434c09f0829 0x7c210486b835a) (w 0x4dc255486d883e 0x21c60fb82f890df 0x21ce26f84290bad 0x21d64368327083d)))) (q (q (q (w 0xe6c2b048778852 0x21ee00e817490f3 0x21ea43ec26104c6 0x21ee13082630296) (w 0x132243fc3f70ba5 0x13ec2eb488189c2 0x169c10e85869107 0x19263248302910b)) (q (w 0x173a443c2490541 0x168c2f9488989ea 0x22360c585049117 0x1934181488f8bae) (w 0x22461ab84668c9b 0x16e2449c4b10b09 0x22562c2858b048a 0x53244bc1bb0a69))) (q (q (w 0x1fec181489989fe 0x226e22188748ff7 0x11b244ec44d0ba5 0x11d4256489f81ee) (w 0x228e16582a09143 0x1a22452c315071d 0x13ec0a648a7862a 0x22ae0a784ca9153)) (q (w 0x982456c27105e9 0x1ed2457c263003a 0x100440f47b580fe 0x1ede05487b6903f) (w 0x21a242fc0ab10bd 0x182c00048698862 0x183630680008c17 0x2301c6030001))))) (q (q (q (q (w 0x181c00046058c0a 0x181e30c81488003 0x52230cc61b0291 0x187c0a4461b8c3a) (w 0x52631081488c3b 0xc0a30fc6470605 0x19f433043038c96 0x191e33e86508c43)) (q (w 0x18aa312c67d0c49 0x19fc301462b8cfa 0x186633f86188c07 0x181230fc67f0c3d) (w 0x19ec30d46058cf6 0x192633d86488c37 0x1872000c6730001 0x19cc181461d8ce6))) (q (q (w 0x192e32f86588607 0x1932305c65f0c15 0x190c31c464d8cbe 0x190632186408c73) (w 0x20ea306c6430c19 0xd34452464387ee 0x179417385c68ca3 0x640ba46598abe)) (q (w 0x198615782f08cbf 0x161a339c34d08b9 0x1d8233dc3dd0116 0x13a43b0467d8662) (w 0x10c0d7467f89ce 0x229604282629077 0xa9a07dc04301f5 0x1c04488b1835e)))) (q (q (q (w 0x179c3ac845e9167 0x18de30586368eb3 0x162a415c3f51055 0x107a45ac58707ee) (w 0xb0430748b789b2 0x224e1d988929173 0x99a45dc08507b9 0xecc2c448bd82e2)) (q (w 0xa8441d829e917f 0x230e0cd87609183 0x982462c2cd0bf1 0xecc23448c7830e) (w 0x6bc41248c981ba 0x23361eb84269197 0x11742ba850b0bc5 0x23461dd845e919f))) (q (q (w 0x17da400c5231001 0x9dc2e448d385a6 0x235e2c6857491ab 0x13ba334c64d0cd1) (w 0x104246cc6190cce 0x23761dd88db862a 0x53246fc0810011 0x14bc3b048e185aa)) (q (w 0xaa417d48e38a62 0x239e292855c91cb 0xbca474c5430be5 0x22c45248eb8562) (w 0x23b612485f8914b 0x12aa477c30d084d 0x1fec1e248f18266 0xc76008831c91e7))))))) (q (q (q (q (q (q (w 0x13ba47ac39b0951 0x23de2e485c5030a 0x23e624984950615 0x99a338c60f0ce1) (w 0xfec41348fb82d2 0x23f60fc814c904f 0x171a47fc58f0bc5 0x240627685630302)) (q (w 0x107a481c5250bc5 0x2141f049058766 0xbf2483c425083e 0x192c331490983f6) (w 0xe3a1e2c4b7078a 0x3420a431d863a 0x8f42cf4317862e 0xf2c2c2490b8b96))) (q (q (w 0x242c2e2490d8b52 0x243e05784249217 0xe3a488c5ab0b0d 0x1832489c36d06d2) (w 0x24561c78039001a 0x104420a8075078d 0x245e1bb8360878f 0xbf23fdc7fb078d)) (q (w 0x7d40a64919827e 0xbec17f82d71237 0x247e16d814c923b 0x121e324865d090d) (w 0x15dc2ba807b0785 0x11ac1ea878a8cbb 0x2b4213478b88ce 0x248e0fd82fe9243)))) (q (q (q (w 0xe41aa4925827e 0xde40324927871e 0x24a61ea800886f3 0x15742b18371112d) (w 0xda4287492b89c2 0x183c335492d86e2 0x24c618f841e925f 0x240a499c82b1129)) (q (w 0xd7423549358b1e 0xac0c9493781ee 0x24ee3da80d69273 0x16e249ec2cd0545) (w 0x3cc150487b90f6 0x2506120822c927f 0x95a4a1c2a70546 0x3bc15149458402))) (q (q (w 0x224a4c1ad128f 0x2324a5c0ad0152 0x2241ef494d811e 0x37407f494f88d6) (w 0x1de24a8c4690b12 0x10424a9c1e504fe 0x17042f349558766 0x22ce04588b292af)) (q (w 0xbba41dc83b0541 0x1664471827f03ca 0x25662f485e70b36 0xe561ca852f0ab9) (w 0x256e183831f120d 0x8044aec3b30af1 0x25861b0846a92bf 0xd3c1ef80070112))))) (q (q (q (q (w 0x2596112826092c7 0x259e2e487dd05e1 0xc2a4b4c4850959 0x6924b5c48f0916) (w 0x12b20d2c61b0c5a 0x194c31a496d8736 0xda61b48653924e 0x17ca4b7c66909e1)) (q (w 0xd243ec49718a7e 0x1f66234846b0766 0xc2a4b9c4290ba5 0x12a2221c4470886) (w 0xc2a223c47d0856 0x12aa4bac44f089a 0xdec37149778852 0x13f42eb46e387f6))) (q (q (w 0x25ee2db85d292f3 0xbc24a7c94f08cd 0x135c133497d8562 0x3b423444d7884a) (w 0x26062d7814c92ff 0x148c4c1c2d90bf1 0x261e2d785d0930b 0x26262d782d10bed)) (q (w 0x8b2029c05300cd 0x262e14f82a3010e 0x12fa029c80d00a5 0x12cc2ba480d8a96) (w 0x108e1d98422931b 0x5324c7c2490b6d 0x13fc2eb49919106 0x265601580d89327)))) (q (q (q (w 0x174a4cbc3490a41 0xf642c549998b4e 0x2676244888a9337 0xdde1c0837708cd) (w 0x22f24cfc48d1115 0xddc22148bd8156 0x89415049a187a6 0x26961cd88e69347)) (q (w 0x16224aac9550b09 0x267a4d3c5a70442 0x9524cfc4431342 0x14fc44549a18402) (w 0x19ec2c249a98616 0x26ae112887c8cf7 0x14124d6c0030169 0x25ac23549af831e))) (q (q (w 0x26ce32185fa9363 0x532048c0910119 0xc1c24c49b585ae 0x78c0f2860e936f) (w 0x13a40aa84ca9373 0x13a611a877482ab 0xbea4ddc30d0991 0x19dc2ce49bd827e)) (q (w 0xdd440549bf8c9a 0x270e16682fa9383 0x26fa4e2c3b3106d 0x213a4e3c23f07de) (w 0x2c421049c981ee 0x16942c249cb87ae 0x17a44e385e2939b 0xf6407a846c938f)))))) (q (q (q (q (q (w 0x2746120822a939f 0x19da4e9c229054d 0xccc26449d58c9a 0x6860d0851493af) (w 0xf824bfc3d912fd 0x14fc3f649d987e6 0xe4425749db8612 0x277e27d85d093bb)) (q (w 0xbd24f0c3090a85 0x156e25785cb0ab6 0x10424f1c3bb0825 0x80413049e58776) (w 0x84c31c864e93cf 0x174a4f5c23913d3 0x74c17c49ed8b5e 0x17441fe85b693df))) (q (q (w 0x53c25884ca93e3 0xd0c0c7850693e7 0x166c2cc88e28a0f 0x27de409856293eb) (w 0x69a4fcc0e108bd 0x1ada4fdc6070c56 0x11d423b86f505a6 0x27fe0d482a293fb)) (q (w 0x22500c2810de5 0xae42f44a038086 0x1bce21f86f2940b 0x281e27584ed11c5) (w 0xbc2504c0770ee9 0xaf41784a0b8502 0x8f42f34a0d84f6 0x7540ec8606941f)))) (q (q (q (w 0xaac13c82f09423 0x7540ec81489427 0xa8c12082a6942b 0x286615782f2942f) (w 0x161250dc0f30545 0xa8a50ec3fd07e6 0xfcc1ee4a1f8356 0x288e12085f69443)) (q (w 0x242a45dc3f31175 0x7d417f490b93aa 0x289616a82fa93ab 0x4a2513c2290541) (w 0xc2a514c12500fa 0x169c2c34a2b8686 0x224c20e4a2d8442 0xa8c043829e9127))) (q (q (w 0x28c609886b4945f 0x8b2519c48908d1 0x148c2b04a35848a 0x1614122822a946f) (w 0x14b42f24a398b16 0x108419c83269477 0xf4c2c54a3d884e 0x1614122858a947f)) (q (w 0x6d43e04a4187a6 0x2904115858a9487 0x6a44a14a4587a6 0x52c11782629287) (w 0x1f02523c26702ea 0x1262524c15b02a6 0x292e2fb85f50702 0x181a526c20d0af1))))) (q (q (q (q (w 0x83412a4a4f8c56 0x294e0ef88ac94a3 0x171a4c7c5ef131d 0xfd42354a558b1e) (w 0x144a52bc89f07be 0x53c4f34a598fee 0xf7a4f3c1c9051e 0xacc1474a5b87ea)) (q (w 0x53c4074a5d8406 0x297e29285e4901f 0x1742530c4b30aed 0xa5c1154a2b9456) (w 0x17d41ba82410a42 0x22c515853d0be6 0x28742d185870b0a 0x1a12515c5a30ba6))) (q (q (w 0x29960338a6380ae 0x1b82533c7f90d95 0x1b2a534c6d508ea 0xac41474a6b94c6) (w 0x18be305862e94db 0x10042da4a6f8346 0x9a2538c5f90bea 0x12b2539c16d0156)) (q (w 0xfd41ee4a75873a 0xe042a4854294ef 0x29e62fb85f5035e 0x29ee23a84770d91) (w 0x1a6a53ec8190b0d 0x1a9a53fc6c7087e 0x12da353c72f087e 0xe3a540c60f0cca)))) (q (q (q (w 0xf5c51e4a83869a 0x11b44188360950b 0x9a60b6826886c3 0x29ec35f84850e61) (w 0x164c33f873a8d7f 0x163c39f4a878b1e 0x15142a384bc9513 0x2a362d185f49517)) (q (w 0x150a547c2c905f5 0xb4414f45438702 0x22fe2c688be9523 0x17da549c5250db1) (w 0x1ad22a1c5f50a86 0x21b405a4a95890a 0x5940e84a978842 0x15a41d64a9983da))) (q (q (w 0x22322b4c37d0682 0x17442e9888d8686 0xff4183888e9537 0x19f2447ca9b0b6e) (w 0x6e40c0823b06da 0x157c2f285e30aba 0xd74078846a8cfb 0xebc18283b0953b)) (q (w 0xec6270855e875f 0x286a54fc02d01a5 0xb3417c4aa185a6 0x14e447687e29547) (w 0x3e602280f891db 0x2a962d782d10be9 0x23e424c83fb0ba5 0x16bc2e884fd0912)))))))) (q (q (q (q (q (q (q (w 0x2a9e55289890702 0x4e4554c39d095d 0x23f40fb86850da2 0x1b8c2e885eb0ada) (w 0x2aae27f89930852 0x15b2556c4ff0ba1 0x4cc17981d313ba 0x17e415482d30d6a)) (q (w 0x2abe46e86d493bb 0x10a42a386d712c6 0x15da4b1c6d30dba 0x110c4b14ab18f66) (w 0x2aac29c89638a7e 0x168c2d6842913ba 0x14e627f8aab155a 0x1b444eec1f71545))) (q (q (w 0x53427f85d70a72 0x27b40a64539954e 0x1d824c9c993154f 0x13240cd827d0626) (w 0x12ac1b6851105e2 0x1ad4368812d095e 0xaa416d82d70f66 0x1a741f285f7143a)) (q (w 0x110c4ba830b0da6 0x10a42f985230a7e 0x12f427e823309be 0x1b5c2e687e30db2) (w 0x23c4368412d89ea 0xc2c29f85f505ae 0x11bc47c83fb0d6a 0x13f42e6814d025a)))) (q (q (q (w 0x10a429c86cf09fe 0x2aac0a6412d9326 0x15b229cc12d130e 0x298a3f1c54512c6) (w 0x1b2c3f188f191fa 0x17442d185ad0a92 0x258e0ce85108fc7 0x1b2c18583a914c5)) (q (w 0x15242b288271557 0x4b44c987e3067e 0x4b609689870a72 0x118229cc34d0da9) (w 0xeac18547e3869a 0x264e0798468904f 0xf844838005064d 0x2ace23a86d4955b))) (q (q (w 0x299255ac35d0011 0x402532c18f0322 0x175c36f4ab7808a 0x2aee214842f1573) (w 0x133a456c1371159 0x57c2654abd8966 0x1e9e3d382fa957f 0x1ac621784310d61)) (q (w 0x1a72352c43f0d49 0x7ac17f4ac1887e 0x1604045822e9587 0x1a943914ac5848a) (w 0x9141304ac78d62 0x2b2e0e682f89593 0x2b3620f833b10e9 0x99c1308083045d))))) (q (q (q (q (w 0x2b460ca81d0959f 0x1ad4569c3a712d1 0x4ac0a0813d0d0a 0x2b5e05786d295ab) (w 0x2b6601380ad01b1 0x2b1a56dc1f70299 0x25ba56ec4290bae 0xb2c17d430f861e)) (q (w 0x4e609c868492df 0x23d423787f70ac1 0x24c06d4adf8736 0x22ea571c97515c3) (w 0x10044c748bb8832 0x2b9609c86d0931f 0x2752573c13d1449 0x10bc35249d58282))) (q (q (w 0x9a605982688d4b 0x2a1a187c315061d 0x1405d4a878b22 0x1c4a140b98172) (w 0x250e09b8a0a8177 0x161a05cc1410171 0x742505c8b50b72 0x6f43b04ae98362)) (q (w 0x2bb625984ca95d7 0x1a62577c2d705f1 0xe743414af1873a 0x2bd60b1814c95e7) (w 0x28f257bc3150999 0x140ba4af98766 0xc5439d4afb845e 0x2bfe193842495fb)))) (q (q (q (w 0x1d3a580c0890b15 0x57a581c73b09c2 0x24bc278415f8c4e 0x189e26d858689e3) (w 0xbea497c4f50ba1 0x174436f4b0591c2 0x1d2a583c4df09c2 0x1d02584c73709c2)) (q (w 0x17da585c73309c2 0xd3423142dd85ba 0x1c842c78724961b 0x2c461a68514961f) (w 0xa82589c0810169 0xb240a64b1581d6 0x2c6604082a0962f 0x2c6e164883b0f71))) (q (q (w 0x1a7258ec0af04c5 0x4fc35a4b1f95ae 0x26ac0c389649643 0x2c8e10c814c9357) (w 0x1d12592c3f70b6d 0x1cba593c7490b1e 0x18fa594c6c708f6 0x7ac17c463f8c3a)) (q (w 0x2cb627085c69657 0x21b2597c3d30b09 0x3cc2354b3187a6 0x2cd62c68b2e9667) (w 0xbec17f82c91235 0x2ce6015814c966f 0x2cdc3424b3b80d6 0x4cc368812b0262)))))) (q (q (q (q (q (w 0x180c30880a4967b 0x18461ae889e8c07 0x148259fcb23054d 0x7d4591480d901a) (w 0x2d0e112829e9683 0x98a5a2c081054d 0x2d1e1128965003a 0x740b38b2304c5)) (q (w 0x2d264dc864e803b 0x108421383391015 0x29c44f085b49017 0xcfc2eb49e18a86) (w 0x8642db4b4b8682 0x2bc34e4b4d844a 0x7860f08684969f 0x11b20afc61902bd))) (q (q (w 0x2c41314b518692 0x2cde0a08b3696a7 0x22fe22f88bf0bcd 0x2d563d984e10995) (w 0x175a5abc9e30da9 0x2d6627f89f193e2 0x2cf61658b3d0d69 0x193436f859b0291)) (q (w 0x14b42c683ef0ba6 0xe4c21485e90bce 0x1b6425684ab0662 0x5e41548b3d0a8a) (w 0x1b8424282c9029a 0x2d6e16586b5059a 0x1b842428b3d12d9 0x1b6c16586b5059a)))) (q (q (q (w 0x152c36c4b3d96b6 0x2d76106825696b7 0x21125afc2d10541 0x11c4034887910e) (w 0x15ac2e84b618086 0x86e10d82608ad7 0x260417c856b0be9 0x26064da856b90e2)) (q (w 0x15b42a48b4b1555 0x13fc2e885ed0b5a 0x15ae4c081f70ad6 0x13ca4c0c5a30ba1) (w 0x12cc39346698cd2 0x2d2e166829e9557 0x298a5b1c2cd0be9 0x214c3574b65827e))) (q (q (w 0x4c4097868090a7 0x2d9e07086b48263 0x144a5b4c2d705f5 0x11a25b5c5230692) (w 0x2db61e988311016 0xcee19d83430ea1 0x2dbe19b833f0ea1 0x290e0e480371485)) (q (w 0xbca5b8c2211221 0x82c12d4b7383be 0x16ce1fe85b296eb 0x19e25bbc3bb1499) (w 0x8e410a859d0c72 0x8e62c68972842b 0x18e637286870e21 0x7f2343c52512c5))))) (q (q (q (q (w 0x7f60348065031a 0x1622372c1ef05f9 0x20c2104973844a 0x206428f81ae96f3) (w 0x2df61cf880896f7 0x19325bfc46f0249 0xaf445c4b8188fa 0x157c1d08aea9173)) (q (w 0x2e0e2cc88f295d7 0x19e25c2c037034d 0x2e140e44b879372 0x2e262528802970b) (w 0x193a5c5c1ed0299 0x16725c6c48108fa 0x21425c3c23d170e 0x12045c04b8f8876))) (q (q (w 0x2e462b78ace9703 0x5860e4800f02c1 0x2e4e13a826d0c1d 0x23ca5cac0eb0011) (w 0x12c08f4b9780f2 0x181c31281609733 0x189613f88e282c3 0x12aa29ac3710a69)) (q (w 0x2e3c3078b8d12ae 0x12ba4abca0d05e2 0x14942884b9b8736 0x2e7e0ca8a6c973b) (w 0xf725d0c67f0995 0x29d25d1c58b116a 0x1a2a5d2c6bd090a 0x4f417f47e18fc2)))) (q (q (q (w 0x2e9c573879a974f 0x2eae0a781d09753 0x24625d6c3a71141 0xe7c2b0491983de) (w 0x2ebe1d08b48873f 0x2ec609d802d00d5 0x25725d9c3eb0b41 0x168c2fb495d8b1a)) (q (w 0x2ede1d384ac976b 0x17625dcc4770959 0x77c47545d98a06 0x133c19784f29777) (w 0x9440e444f38996 0x9525dfc779177b 0x12a25e0c27502a2 0x6741474bc38876))) (q (q (w 0x15dc5d9857a978b 0x188433c84b51767 0x15da5e3c6070c1e 0x198c0a484b50b26) (w 0x2f2e0cb81c89793 0x17da5e6c08b0455 0x130426e4bcf8b52 0x7544ab4bd18a96)) (q (w 0x2f565c08a1497a7 0x110630f865b0881 0x1dd452481d90391 0x1dd61d488268cb7) (w 0x13a2413c21d10f9 0x13a6149828f00ee 0xd541888397071d 0x2e721aac6550c9e))))))) (q (q (q (q (q (q (w 0x9144474b9d8966 0x12cc2bd4bd79536 0x2f6e5638b9a97b3 0x1dc25eec0a70011) (w 0xd0c4d74bdf8736 0x23e24d7c6231302 0x188c4c08bb50686 0x14141a185d297c3)) (q (w 0x150a4c3c9870b5e 0x24425f1c5af0482 0xfbc2cf4911843a 0x14da5f2c5c70b96) (w 0x16bc2a146718ce2 0x2fa6270856297cf 0x2fae27c844f0bad 0x2fb6307866b09e5))) (q (q (w 0xe6c56f842913ed 0x2fbe085846895bf 0x2b3a5f8c34d0fe1 0x16bc5674bf382c6) (w 0x2fde04982de97eb 0x1b525fcc1dd0fa9 0x6a44a34bfb90c2 0x2ff60778b3e928f)) (q (w 0xb1a5ffc1a90011 0x11d42f342c78c7e 0x300618a87ce8c7f 0x1a12601c02b01ad) (w 0x30163708a9514ea 0x29d4255842f0d2d 0x1b1c579876e94eb 0x1d3c578876e95e7)))) (q (q (q (w 0x29d653a8af3090a 0x12aa579cbb70db5 0x4341504bb7885e 0xd0c2284c07822e) (w 0x30262e985d107f6 0x28063e58a010d3d 0x1f2e3e588050d45 0x19ea04fc09f0d39)) (q (w 0x14fc2fc48058b46 0x2af2605c8f90616 0x1b6a606c159062a 0x30462148c0f9736) (w 0x12ba43cc1df10f1 0x1dac36d4c138ebe 0x305e13982f0982b 0x245a3f5c7eb0955))) (q (q (w 0x2228dc0470a36 0x2ac0044917803a 0x22be45780089833 0x1b6a60dc1df0da1) (w 0x101404c4c1d92da 0x11d43464c1f80fa 0x11fc327468d8d32 0x305c36f447f8906)) (q (w 0x308e3688c218d9a 0x17fa612c22504c5 0xe24230845d00f2 0x2b3a613c05b00b2) (w 0xcac1e34c2982d2 0x30b60ce82929857 0x9ec13f82ad0291 0x5a44b24c2f8c9a))))) (q (q (q (q (w 0x2a9e4418aa69863 0x1182619c05100c9 0x30d623984ad06ce 0x2d7a61bcb2310f9) (w 0x2e3261cc14d1646 0xb440a64c3b9172 0x30fe0288120987b 0x482620c9790615)) (q (w 0x28a455b4c4397ee 0x2540904ab7870a 0x24c068448b8916 0x311e0c58ace988b) (w 0x2c72624c18904cd 0x74c0314c4b843a 0x26fe19989be989b 0x2c52627c1df0fa9))) (q (q (w 0x1e7c4574b158446 0x3441a288f88f3f 0x12c032434581aa 0x2d365a685d2915f) (w 0x202255bcab70249 0x18540734c518736 0xe6c2b140e78c0a 0x314e11288c08c0b)) (q (w 0x2f0a5eec0ab17b9 0x53c1334bc3872e 0x315e0ac8af698ab 0x3166139842f0b95) (w 0x175a62dc2210541 0xb3c0a64c5d8ffa 0x318604a80d498bf 0x2862631c52310f1)))) (q (q (q (w 0x10b44284a198266 0x8341dd857a90a3 0x197e0c4865e98cb 0x319e3a184750e51) (w 0x1b62634c8b50db9 0x1340314c6b97e2 0x24ba026c0cb12ea 0x312406c492f8b4e)) (q (w 0x31b6281830a9893 0x174231dc63b050d 0xedc3224c6f8b4e 0x31c62bf85d0876f) (w 0x105420880750c05 0x31ce23b86ba8c07 0x298a1a9c35308c5 0x7d45314c758282))) (q (q (w 0x31e60ac8aec98ef 0x1b3a63dc8dd0e65 0xbfa63ec15914a2 0x31d44e14c7f9236) (w 0x31d659e82fa9387 0x2e963458ba50e49 0xbec17f82d715b5 0x320e21785c89903)) (q (w 0x1ccc39e8b2d0e81 0x321e16b8542990b 0x1b2a0f0c1e10db5 0x9242c349c39386) (w 0x322e63b814c9913 0x24ee057893b1639 0x1a12646c1411245 0x20243704a319462)))))) (q (q (q (q (q (w 0x32460ce89e6991f 0x1272649c39b0db5 0x1a1436986df085e 0x3241334c958db6) (w 0x3266470883c992f 0x326e35681370e21 0x1ad209bc1370d39 0x50a097c69d025e)) (q (w 0x327617d82f903f6 0x12ba64fc3150e69 0x10fc3824ca1887e 0x1a5c21f86809947) (w 0x1a0625584ad073a 0x4c434d81350d05 0x1acc21f874e8263 0x329e35f84aa994b))) (q (q (w 0x1b82651cca30d41 0x12143634ca9952a 0x12ac23a8af09957 0x12143624af1895e) (w 0x2a544b64cad8e92 0x329254ac6e10db6 0x1d3a657c68108ea 0x32bc5784cab9956)) (q (w 0x32be09f82fe95e3 0xe6c3ab4cb183ea 0x1a72659c4ab095a 0x32de3428cb5826a) (w 0x179a65cc247159d 0x32ee3928723161e 0x47c0928403012d 0x4fc49186da8807)))) (q (q (q (w 0xe741cd86850d6a 0x4ba65ec4af090a 0x2fc65e812b160a 0x1b6a65fc4ab197b) (w 0x1a144848cc191ea 0x4ac0978cb511c2 0x1b8405f8cbd197e 0x26f616c89bc997b)) (q (w 0x232a65fc9b51769 0x2044e988330a3e 0x232e05b8007114a 0x330e2d18c09197d) (w 0xe8c1b683f11215 0x12bc25584e10eba 0x331e5a0887c998b 0x23b417d810d1939))) (q (q (w 0x2c8c150814d1636 0xf6405b48ed859a 0x984131858b02ce 0x109c0108a3c993b) (w 0x136c2c54cc984ce 0x13446384ccb84c2 0x175c269875098e3 0x97420d84dc89a7)) (q (w 0x31c459784d30b9a 0x2252269c3d31996 0x7d40a14c71943a 0x52c17082fb05f2) (w 0x333623a86729997 0x2bc434686a71551 0x4fc03446818d02 0x7d46578cca9553))))) (q (q (q (q (w 0x32be184845295e3 0x32b6257839b1959 0x1d12665c39d0d29 0x12aa667c749106a) (w 0x6743a14cad995a 0x845234cd18e0e 0x30a2669c8a504ce 0x86458d4c298296)) (q (w 0x333e66787469637 0x1414183834312f5 0x25ee43e821913e2 0x5325acc14b16b1) (w 0x2d2a66aca8b1222 0x1fa241dc2cd1076 0x277447647e985ae 0x161426988ba91db))) (q (q (w 0x13542688cc304ce 0x168c4c0862309f6 0x188c45d858489a7 0xce422949dd8b46) (w 0x2a6a19cc421084e 0x13842e544538b46 0x174c26a8bf49987 0x8ba26ac4290bae)) (q (w 0x141174bf5848a 0x2b3c0c5817510fa 0x62e2eb85d30b5e 0x30da663c1f5198d) (w 0xb3417c85d7031e 0x99c0c38b2299af 0x1a1266ccaa304c6 0x12bc1ce8cbd15e2)))) (q (q (q (w 0x32c44704cbd817e 0x2bc44704cb185f6 0x17742ae4af185f6 0x13843ae88f50bbb) (w 0x2fc5784cdb8736 0x4ac0978cb50d0a 0x21d2578c0bf197a 0x13f427a887d158a)) (q (w 0x175c2e98c1d09fe 0x10c4369843f0dbe 0x13f60df8af10852 0x298c578c13f1961) (w 0x13f424286b5197b 0x2bc434244fd8dc2 0x13f4578c12f196a 0x127434244fd817e))) (q (q (w 0x2126424887c996b 0x15ac36d8af11735 0x134c26a80bf09fa 0x2e6a269c4fd017e) (w 0x2bc43118cdd8852 0x62a66fc56b0db6 0x1b6c2698cdf19ba 0x2fc0df856b15e2)) (q (w 0x328436f44d389fa 0x151c36d839b09a6 0x4ac42c812e9943 0x13f405f8ca110b3) (w 0x1b5451f8c9c9943 0xa4c5e28b670402 0x67417c82a905b2 0x2a2c42486d903ee))))))))) (q (q (q (q (q (q (q (q (w 0x327636781bf0a8a 0x15bc21f85db1989 0x2fc27e8c9d0db6 0x134c36f8ca10dae) (w 0x327627e80bf10b2 0x1fa60a687e910f9 0x52c0fb8c470ad9 0x1ecc4b185230fd2)) (q (w 0x1b3c0df85450db2 0xad44f347e98dae 0x52435a819703ae 0x1a14141864d137a) (w 0xe8c2e585910b26 0x1b6c270875d093a 0xe44237836d0fd2 0x10fc27e84af0956))) (q (q (w 0x1b5c3678c9d0dba 0x216426986df1942 0x280a141c4fd017e 0xa8414f82630102) (w 0xad61128b47167a 0x16da269c547181d 0x1ad44c98b1b0792 0x178c3e8846f14d2)) (q (w 0x1b6c292858d0dc2 0x1b7c2eb85d309ea 0x10a4218843f0da6 0x6fc2a586d909a6) (w 0x134e14182b50dc2 0x13d6095896f025d 0x134e14180bf09a6 0x1a1456d83a70db5)))) (q (q (q (w 0xbe4150813f0432 0x1ad459e80f305f6 0x12ac25786d5090a 0x2d6461b44fd90c2) (w 0x63c59e82f88fd3 0x1b7c2eb87e912f6 0x13f23f4c429087e 0xad426987e909ea)) (q (w 0x1b8414180bf037e 0x2c6c56f89e089a7 0xb3455181d30a96 0x134c15a88ed0db6) (w 0xad60df80bf0506 0x2a8c24e8cc70d09 0x1b6c16682fb0256 0x2fc14184d311da))) (q (q (w 0x1b7a27ac2b5037e 0x13d4214843f19ae 0x134c14181bf056a 0x7c20d83248507) (w 0xc9617082f6856b 0x108406a83f90f69 0x2b3a20dc0af163a 0x13843eb44d3911e)) (q (w 0x13f60578cc889eb 0x24ea010c02102e9 0x108413383cb0312 0x14c442347d7815e) (w 0xa1431e861d0606 0x1d742e585990b36 0xb82142c4e1072a 0xbec17f81f5104e))))) (q (q (q (q (w 0x52c0fa83248fd3 0x21f457d8ace864b 0x1a4c29283b0904f 0x174a349c6990d22) (w 0x21f422584fd158a 0x1cf45938a6089fb 0x149454448478e8a 0x23b62c78a5e90b3)) (q (w 0x1cd439d87370e66 0xaa40e989e692f7 0x4f40ce883d05fe 0x152c36c82830d3a) (w 0x200c36d49bd8d9e 0x121415c854713cf 0x152c36c89bd0d6a 0x13f24dec6cf0dc2))) (q (q (w 0x21f227ec44b0fae 0x2f1455d820109fe 0x6fc27e86d30956 0x28c42a286d90d9e) (w 0x13f6141869d191a 0x804501cb1d0da5 0x1b7c2558bc5085e 0x323436c8a3109fa)) (q (w 0x1b3c141869d0a8a 0x17440c7884889fb 0x2b542f382ff0b1a 0x1b3c35a82b9090a) (w 0x13d43f486849513 0x1b6c54486df15aa 0x1ad424282b909fa 0xa0c34e81bf197a)))) (q (q (q (w 0x26f436b86cf0dc2 0x3234192850489fb 0x113c255812b1462 0x16342e985d10852) (w 0xae43e685e70dbe 0x1b7465e86b5090a 0x1b3c37089bd09fa 0x30b2192c2830d3a)) (q (w 0xa0c34e44fd8572 0xc9416c883d0fd3 0x26f652481c8907b 0x26bc2298c9705fd) (w 0x122465f4a898c46 0x1344226844b0cf6 0x168c54484fb09f2 0x298a226c9810c46))) (q (q (w 0x5d2544c7e9191a 0xbfc06881f5004a 0xf2c3da8a630282 0x2bc58e82671992) (w 0x12cc3ec4abb837e 0x11362b5844c8fb3 0x1b6c1cd84d5095d 0xc943f4844d0ad6)) (q (w 0x10bc20d86d289ab 0xe6c0a084af0852 0x1b7c2a386db14c6 0x106e41e87e909aa) (w 0x10a421787d70da5 0x1a14424839d095e 0x135622686df191a 0x1b7c2178abb0da5)))))) (q (q (q (q (q (w 0x1b7c26a86db198a 0x176c0df856f089a 0x1b5c3f4883d064a 0x30440c5444d8836) (w 0x50448e418b8ad6 0x62c27a86de89ab 0x113454486d70db6 0x13543428a310836)) (q (w 0x6fc192883d0fd2 0xc9653a8ba48317 0x1d1a20dc68f1011 0x2bca1cfc697073e) (w 0x28c435a84851512 0xa0c34e86e110c6 0x30da226c6850316 0x7de551854703ee))) (q (q (w 0xbec2eb80c919b1 0x2bc66c44f5859a 0x7fc0c784f5192a 0x2a8c4318a3103ee) (w 0x62c34e8b37089a 0x1b120c5c1bf0506 0x21740fbc683074e 0x12743a441ff895e)) (q (w 0x1d720ffc1ff0d32 0x92c60f42838b1e 0x11360df86388497 0x221a24ec0831631) (w 0x32402644f58432 0x1d1c4238734809b 0xfd418489608c73 0x1a42341c36107be)))) (q (q (q (w 0x158c2af83a70a4a 0x16462c887608d23 0x1b5a3f4c4c50b89 0x89c07c483d862a) (w 0x211e2c5846908ce 0x21262e588351605 0x286a443c3b31325 0x1dec540491d8596)) (q (w 0x1df629286870efa 0x1b2a4b0c1bf0aa1 0xa5c0e84a1b83d6 0x153c3654a7584c2) (w 0x1be621786f89503 0xc94257813d0d49 0x2c22192c12b0ebe 0x171a352c5cb1092))) (q (q (w 0x32ac4b648498cfa 0x62c3654a898e8e 0x1a963528cce9577 0xc92562c1f105fd) (w 0x1b7c0c586cb03de 0x1a3c09f86c0864b 0xbe2347c4af10ba 0x217435c4325864a)) (q (w 0x4ac6564adf8e0e 0x2bcc09f8cb495e7 0x1cea579cac70256 0x1b6a347c12b0d1e) (w 0x4ac0ff4af395e6 0x1af4569868a95f7 0x10bc392468b885e 0x4ac57d868b0d7b))))) (q (q (q (q (w 0x7fa345c13d0282 0x4ac345871f085e 0x200a0ffc13d0282 0x1d3c3a387411956) (w 0xaa4579813d03fe 0x62c365854d064a 0xc96270869083ff 0xbfc17d82d50f35)) (q (w 0x7fc3d382fe8d17 0x1b2a0ffc18b0d96 0x2b4e0c586918a92 0x22ac13041ff83fe) (w 0x1b6c5aa86d69157 0x864579c261029e 0x2bd453a4afb8f36 0x1b7c57d82f90592))) (q (q (w 0x1ee45054a759576 0x29d41128965039e 0x29d655d854d097a 0x1a3a57dc54d1575) (w 0x1a62192c3250ea6 0x18e41928b030fbe 0x2bcc0f781d30402 0xc9655d87a71576)) (q (w 0x1d1c3a08b7d0d2d 0x74c0f783250e9e 0x23bc26643259576 0x8bc0a7825d0116) (w 0x2bcc347c241159e 0x53c5d047a789c2 0x81c2ba826107d2 0x14ac29684b30402)))) (q (q (q (w 0x18e438087cd0bca 0x1e9c3a28b270e7a 0x22aa3d3c2a912f6 0x1cec58184b30d1e) (w 0x1a3e3a687490e86 0x132c27284e30ec1 0x24b40cd8cb9029e 0x17a428885970b2a)) (q (w 0x1d0429284b30bca 0x1d2c3a387390e0a 0xbe4154868f0f4e 0x99a2cac1ff14ea) (w 0x2aec19280af039a 0x200a192c1ff0b2a 0x1a322cac2a90d7e 0x239c2ca813f074e))) (q (q (w 0x2cbc154880309c2 0xbe415485e50b1a 0x14941d881d305fe 0x12f437086d903fe) (w 0x1b2a2cac6d7064a 0x165436d468d9922 0x1a3e3cd8aba8b2b 0x28142f28b351651)) (q (w 0x2fba3a5c6c70572 0x12b417c83d308de 0x2eb41d381d30e5e 0x4ac09f8697073e) (w 0x74c346439f8e8e 0xbec17f868b0552 0x1c143a38525073e 0x131e26381c8873f))))))) (q (q (q (q (q (q (w 0x1c140ff839f0e95 0x1d3c3a387410a4a 0x29d425e83250b2a 0x11bc3e641ff95f6) (w 0xe7e0a58bf2864b 0x119a2cac8e30cf9 0x153c55d468b87a6 0xc2a0ffc1ff0d1b)) (q (w 0x24cc423474b9262 0x2b4c0ff47a787a6 0x27840e587b883ff 0x2aec2a68aa3059a) (w 0x73c13047b983fe 0x1e8c3dc82251686 0x1ee60ff82cd1576 0x304a455c8c710f9))) (q (q (w 0x23be09588c7958e 0xb5c498c1ef05f1 0x7fc1cf814d11de 0x1c6a477c7b91576) (w 0x10bc38f842f0fc2 0xb5c17c81d30dbe 0x23bc0a08c13029a 0x2aec0ff839f0256)) (q (w 0x10bc38f47e18f72 0x16344aa471f8e8e 0x1b7c36b875d062a 0x331438d48ef897a) (w 0x4ac2ed88ef0e46 0x1c12391c6db0ade 0x2b4414746f98df2 0xbe410082a90df2)))) (q (q (q (w 0x5340f5816304c2 0x153425e89110e46 0x2aec3dc81ff0fc2 0x1f86561814c8e47) (w 0x7fc3918b691576 0x23be0958b9a8e47 0x53457781ef1825 0x7fc55d87b9073e)) (q (w 0xf4c42349558256 0x11bc3af813f0eda 0x255447784ab095e 0x153425e87b90256) (w 0x1f823b6cabb0e46 0x2aec3b687e196d2 0x53c3d7476d83fe 0x2bc2128267061a))) (q (q (w 0x10fc214869d108f 0x190c643814c91df 0x1d4c0578b1d0842 0xe7c3b6842911de) (w 0x7fc55d87230a9a 0x203c26748ef8f72 0x10941d9830d0af6 0x23bc36f480f8842)) (q (w 0x4f43eb814c91df 0x2afa4aac6a10faf 0x13a40f4850d00aa 0x18a431885c71202) (w 0x17e4326858d0552 0x148c29385290be6 0xe6c425846f0ac6 0x255442386ab1966))))) (q (q (q (q (w 0x93c21f84370876 0x10a42a681bf05ca 0x13840ff856f0256 0x10a43eb875280ab) (w 0x15602a86de83d3 0x7a2286c47712d9 0x1ee4477891100aa 0x2aec391854d097a)) (q (w 0x1d1202ac76d03fe 0x58c55e814d1222 0x1094133830d029e 0x1cd439e8757015e) (w 0x1f820f4c429097a 0x15343b681e900aa 0x1560ff8abb0e46 0x1520f4cb670da9))) (q (q (w 0x2d4a02ac68d15a6 0x1f7c34941ff8446 0x106c399462989c2 0x203a20dc6290e76) (w 0x138452a46298966 0x1d4c65287570d5e 0xce2318c6a5087e 0x89c058858907fa)) (q (w 0x1e821fec3d71396 0x4dc36846938162 0x5d60c481748e47 0x62638b82830e25) (w 0x19a3b6c17504cd 0x72208ac06b022a 0x62438847a19836 0xa0c35741898e1a)))) (q (q (q (w 0xa0435686b30d52 0x1540c4c6a50312 0x73c42046a5958e 0x206453e8a0b12ca) (w 0x13d450547b9844a 0x13d6112884f097a 0x1a943dc88cb1849 0x1ab415889428d4b)) (q (w 0x1f5e38887490e02 0x1c8c02a86a517b6 0x8ec31246a580aa 0x163c5b986310cb2) (w 0x1d5c3aa86af0d46 0x10fc21b843b194a 0x189602a86cb0312 0x1d5c35585250cf9))) (q (q (w 0x170421f8437194a 0x62631881890b86 0x6242a687230c49 0x2fec370418980aa) (w 0x189600484f501ee 0x62439183fd1582 0x1f5a0c4c6a500aa 0x62402a87231736)) (q (w 0x23ac50689b88c63 0xe544ac864f0946 0x1d5c3aa86a30562 0x10dc21d8ca3194a) (w 0x1540c48631087e 0x1b7414186e08313 0xbca141c6db0dae 0x2e345c088b9142a)))))) (q (q (q (q (q (w 0x257c13146318956 0x163c33ec0af0842 0x1a9638b87130e12 0x10a435281df17bd) (w 0x193a3aac6cb085e 0x13b429787cd1172 0x158c2b08b091606 0x10a4352475783be)) (q (w 0x129c3ab46a5885e 0x10ec21b87550946 0x1d5602a86a50d96 0x2c9c3a2867d0e3d) (w 0xa0c21481890eaa 0x163c29288488cfb 0x1c5c389870f09c2 0x2d241d847558e1a))) (q (q (w 0x163c42c83950e6e 0x1d5e21d84370b7a 0x138432cc5250cb1 0x1cfa3ebc71b0e3a) (w 0x2c7232ccb090cb2 0xecc32c85790402 0x1d5c3eb80af0842 0x19662178429141a)) (q (w 0x1d0c314c0af0c51 0x196439d874d0d7a 0x10a402a854d0eaa 0x166c3ab4659886e) (w 0x321411d88e28e7f 0x240c2f189010bce 0x1b8421d84370e7e 0x129c25184370eaa)))) (q (q (q (w 0x196602a86590a9a 0x108439e83b31319 0x1d1438f854d015e 0x19f432c8735164e) (w 0xa0e0c482830852 0x2435a80ef09e9 0x189232cc6d10266 0x1eec32c8ad7085e)) (q (w 0x62402a8283184a 0x9ec57587708c4b 0x1dac5b985c304fe 0x19f60ef843b086e) (w 0x26c05784150da5 0xbc415887028e7f 0x1c5a3a2c5c10b1e 0x27d23aac70d19b6))) (q (q (w 0x1d741d885630746 0x330c13f86e109c2 0x1d540ef86d70eaf 0xec23aac6cb00aa) (w 0xa1466185250302 0xa1638687170e1e 0x1b5c66182ed0ead 0x1d542a682851736)) (q (w 0x1540c480bf049e 0x38c2ff42858db6 0x1ebc22f863502b6 0x13840198475072a) (w 0x1c5c37b80090e16 0x2fa436b415b8e1a 0x19f40ef84a70763 0x10ec21b86cb02b6))))) (q (q (q (q (w 0x109418683b31396 0x1b4c057842107a6 0xa0c1428429085e 0x56e02a81890c4a) (w 0x1c5c3858ccd0e1d 0x1d5662a87ae8cfb 0x1ccc15884751005 0xc343aa86fd0e4e)) (q (w 0x1b4c0578429084a 0xe6c5414757885e 0x19f43ab87430e62 0xc341d9815b0a9a) (w 0x2bc21083d3084a 0xa14214842f0da6 0x1540c486250506 0xdac0a9876082b7))) (q (q (w 0x17a426687790376 0x18fc2de85c10b36 0x10ec21b86cb106e 0x11d438082b10e6a) (w 0x17a428584c882a7 0x1cf441b863f0b7a 0xac423a81530a9a 0x1d2439a87010e56)) (q (w 0xf4c186815b0e22 0x2bc21084250766 0xa14214842f0da6 0x1540c486250506) (w 0x2e8c2f7846a82a7 0xa9c25e8047108a 0x220adc84f0542 0x6261698947162a)))) (q (q (q (w 0xb440a6816312c9 0x56a141c1a91686 0x1b4a0adc007044a 0x22142c6dd16ae) (w 0x19f615086258446 0x30e424480311275 0x312460181468063 0x1d5e2b78a46828f)) (q (w 0xec23ebc1df0ee1 0x1b2c36881df0736 0x247c09147df80aa 0x1f86015802d11f2) (w 0x211e047813b01a1 0x10bc424c4210da5 0x5d4033484f8852 0x104c369485990ae))) (q (q (w 0x1f7e3ef86da9197 0x1b5a477caf504cd 0x2d3c212830d0eaa 0x10a4217843f0da6) (w 0x7fc00447559736 0x6ac11182a692ab 0x257e639870a92b3 0x25ee36881330d69)) (q (w 0x2e644bd41898312 0x8bc12082430256 0xa1621782849397 0xecc53ac49108d1) (w 0x98c04d8413050a 0x10bc4bd8ae51396 0x24b44954abf8da6 0x16141d084b10952)))))))) (q (q (q (q (q (q (q (w 0xc4c1d983eb1216 0x138404d873f0826 0xc4e2b7858d085e 0x161433d8a2118c1) (w 0x99c0a78af68e7f 0x1c8c2ed8abf0626 0x1b4c217875d09c2 0x2afe4e582629443)) (q (w 0x2bc55f8c4b11dd 0x2b9439181891442 0x211a0c4c0090dae 0x2b9404787e18fc2) (w 0x4ac39180a712f6 0x54c02a818900aa 0x25ea0c4c7550fbe 0xc4c14248ef81de))) (q (q (w 0x1d7439185db0136 0x4a2142c6d3085e 0x8bc1208243068a 0x1c8c003812b04c6) (w 0x27cc39f431392f6 0x1634142831304ce 0x4ac369842f0eba 0x13844bd8723000e)) (q (w 0x1c3c586870a850b 0xba414886ce8627 0x109c2a683b30626 0x8040a784cd061a) (w 0x1c8c0578b1d04ce 0x74c5d584cc8627 0x129c2128563061a 0x2bc1898cc30852)))) (q (q (q (w 0x1b5c39184e1050a 0x10c477897b01e2 0x25ea142c0dd007a 0x2041314313972a) (w 0xa140048345810e 0x1f7c0a980550312 0xab433f41538eaa 0xa044a18a130b96)) (q (w 0xbcc61782f48313 0x1b6a02ec05d074a 0x25b20a9c6df02a6 0x89c4cd428588ea) (w 0x56e0ad84f4874b 0x49a253c08704c5 0x10162da803f080a 0x1b4c36e842f11b9))) (q (q (w 0x56c27ac6d70daa 0xc1c1f98afe82b7 0x15143d943f387c2 0x10fc34e80af101e) (w 0x1b5c0a984ab0852 0x52c202473f8dba 0xb4c61c82a30bee 0x11bc23b8a690d6a)) (q (w 0x10160ad86d50e7e 0x309405789430d39 0x101411282a10552 0x56e02a815b0da2) (w 0x15dc1e0836f13d1 0x2c3c15e88cf0bc6 0x10163908cbb0d7a 0x1a9621f86a50d45))))) (q (q (q (q (w 0x1012033c02b00cd 0x10ec38d871d0966 0x12ac256842f086e 0x88c45844058d7e) (w 0x54c2a2815b0012 0x220adc1530a92 0x20d438b475592b2 0x6e417847b38e26)) (q (w 0x11cc3a68a8705ea 0x12ac43085cb0b92 0x139c31847b38f66 0x20d450685c504fe) (w 0x237436b44e78b1e 0x1f7e369842f0dba 0x19c40de84590525 0x9fc25989630a2a))) (q (q (w 0x319c38b873b04f6 0x1c1c668874d0f66 0x1ece255847310c2 0x1b4434e81890d9d) (w 0x11cc23880af1163 0x2d3c52348cf8956 0xfce1f98a3c91df 0x1b724cdc54502a5)) (q (w 0x22c436b49e991ba 0x12ac2398471015e 0x1f7c00388b187e6 0x10fc5a783f293e7) (w 0x56c3ef800713e6 0x11cc02e47df80aa 0x1c5c383869908e2 0x17643084ab095e)))) (q (q (q (w 0x104c1958011107d 0x242a34cc6d3082a 0xab415588510cfe 0x11cc2388861178a) (w 0x1b4436c842f0956 0x1c5d182010d9e 0x1b2c36984bd0ade 0xc5c0718644907f)) (q (w 0x2e8c100829510a2 0x20fc37e8733033a 0x11c425e8033000e 0x1b4c21784ab08e6) (w 0x116452c46458d96 0x6745e282950552 0x154322445988de 0xbcc13d8a148c8b))) (q (q (w 0x1934154883f85e2 0x28f43218b8f0bee 0x1bdc38388cf04c6 0x11c423788610d96) (w 0x242e02a84ab08e6 0x80422cc4590db1 0x242c37088cf04c6 0x56c36588610956)) (q (w 0x128454148cf80aa 0x27ce37f890b8ce6 0x6743688a6d0dc1 0x1b62510c6d900aa) (w 0x288422c8a598ce6 0xecc100830d13e6 0x2d3c4278263084a 0x1f7c3228429087e)))))) (q (q (q (q (q (w 0x1b5a22cc15b0d96 0x1f7c3228459119e 0xc34485445982b6 0x1162322c429084a) (w 0x11664cd81530a92 0x15ec2ba832b13d5 0x28f23efc3bb13ca 0x242e05888cf914a)) (q (w 0x11c423987df0da6 0x1bc12784ab095e 0x1f7e37e86ff0966 0x10fc37c8b4f101d) (w 0x12cc00487df0852 0x1be638186fd0dfe 0xd4a3efc9e90da5 0xcac31a85ff01ca))) (q (q (w 0x1bc4f189e50026 0x2439b87a90e66 0x116437c86d30fbe 0x12ac2398471095e) (w 0x242c00440e582b6 0x213a072c45901ca 0x1b4c5a7842519a6 0x394214842f087e)) (q (w 0x22942c540e582b6 0x12f40adc009044e 0x3964cd845901ca 0x3941a9c54902a5) (w 0x2144326883e81cb 0x1fb42fc83e50552 0x67425985110a46 0x12bc394846f06da)))) (q (q (q (w 0x139c39885450956 0x10bc39686fb0e4e 0x15438586d30d22 0x10ec5ea445982a6) (w 0x139c4758a0d0f9a 0x2bc1f946f98562 0x18c43258c2a8e6f 0x11f450681d9142a)) (q (w 0x10bc25784ab11d6 0x258c17384c68c63 0x16342918c830b8a 0x10bc15485f70bf2) (w 0x75450442e7833a 0x2f14149827b04fe 0x67417382f105e6 0x18c439885450e52))) (q (q (w 0x15bc37d84ab08de 0x93c3698691085e 0x179a173c7270e16 0xbc450a85c11702) (w 0x10ec15888eb141a 0x39607286d4898f 0x295a37dc5450e1d 0x19f23d4c047000e)) (q (w 0x11bc44347df93fe 0x217425585750d76 0x1c4c386870f0966 0xd7452b480f80aa) (w 0x203a3aac9590eaa 0x163c07281530a8a 0x1c3a407c0550e26 0xecc2a2870d131a))))) (q (q (q (q (w 0x1c2435180af0842 0x203c214842f087e 0x15438987170b1e 0x139c392480f82a6) (w 0x20fe209871b0e42 0x214617981d917a5 0x1c94443cafd0821 0x11c15182a910a2)) (q (w 0x11ac1d988b30012 0x1b2c255846f08d2 0xd4e40780e506a6 0x1ea633e87a90545) (w 0x221a485c8510d95 0x12ac23784690766 0x1ea4154890b0e4a 0x203c07283530eaa))) (q (q (w 0x1d345ec874286a7 0xaa410088510e76 0xecc02382a3054e 0x12ac237846908d6) (w 0x203c07289550d96 0x15140a9854906a6 0x2f54179435382a6 0x2c3c50682a90bce)) (q (w 0x10ec21786bd0f52 0x11ac237873e8e4b 0xd4c39282a3008e 0x32923aac0e5101e) (w 0x1cec3a687430c52 0xbcc0ea81d912ae 0x1c944aa87550552 0x10a440780e50d96)))) (q (q (q (w 0x15140a9854906a6 0x1f64387435382a6 0x1c4c255854508de 0x183c1aa47258e1a) (w 0x1b5c36e857b0966 0xcc02382a70402 0xecc1ef83e508aa 0x1a5403386ae86ab)) (q (w 0x19c2c8857880cf 0xd541e4830b0652 0xbcc0e981d503ba 0xa8c15382a90402) (w 0x2461c80470082 0x22cc13d827f0502 0x11ac4ed89670766 0x11bc1b6839108d2))) (q (q (w 0x1b2c39284ab095e 0x1540a980e506a6 0x1bea1aac1530a8a 0x1c4c38486a30c52) (w 0x1c721f2c4290e1a 0x195c32e84b30a8a 0xbc42e0827b1422 0x1c6c39082a905e6)) (q (w 0x10dc21784550f52 0x1aac05781468c53 0x1ed4591857b0966 0x1aaa0a3c2a10402) (w 0x15e42598201163a 0xaa417885c10aea 0x24ea0a3c429028e 0x214c6658489005a))))))) (q (q (q (q (q (q (w 0x1d4a34ac49108de 0x12b434a81470062 0xecc1fa846f0922 0x10a402a846d08d6) (w 0x19a018c545087e 0x30e42bc87ed0aca 0x19e23483b30792 0x12b456683910ad9)) (q (w 0x19c23784650be2 0xbc40e981dd0b82 0xa9c154820105e6 0xc402380410546) (w 0x1b2c1f2862912aa 0xd54214842f087e 0x54c1a980e500aa 0x1b4a018c1530a92))) (q (q (w 0x1c3c208835d1252 0xecc2ba84b3098a 0x1714237846908d6 0x1c5c352858f0956) (w 0x291a033c70d0e26 0xecc365883f0136 0x17242f086e0828f 0x77625582811286)) (q (w 0x1acc35486f90d5d 0x291c05781dd0d42 0x3940338007028e 0x51e02a80310d96) (w 0x77666887f50e85 0x28345ea435389ce 0xd5637e873b11d6 0xd4c38186310e99)))) (q (q (q (w 0x1b4c208832b06aa 0x51c49484af0956 0x11a423583b30692 0x1b2c22a84ab08de) (w 0x39402a803100ce 0xcac18a8354828f 0x11bc23483b30822 0x1b2c36984ab095e)) (q (w 0x11ac1ea8ab486a7 0x51c1a9885508d2 0x154072803100ce 0x1c0c4c686fe828f) (w 0x1d142f382b10dfa 0x10942de89ba86a7 0x1acc25980af0aea 0xd4c39d874d0e86))) (q (q (w 0x11b423583b308de 0x1be437f43e58852 0x1c0a232c5750966 0x11941aa44c5898e) (w 0x10ec3a28353098a 0x1cec0ee874c86a7 0x1f341588ca283bb 0x11a4427846f015e)) (q (w 0x77426283530766 0x1b4c21f83e50692 0x1b2c0a38545085e 0x54c072803100ce) (w 0x19e0a9854900aa 0x1aa435787d90d55 0x26c05788ca828f 0xd564528a4683bb))))) (q (q (q (q (w 0xd521f2c2451445 0xecc140814703ba 0x12ac237846912ce 0x19c2a280e50e4a) (w 0x19e02a803102a6 0x51e214869311dd 0x1b4c21f8b4f109d 0x51c36941dd885e)) (q (w 0xc4033842f087e 0xc60a9854901ca 0x1b4c1e98b4f0841 0x12ac214842f087e) (w 0x99c42c8a6280cf 0x11ac02081478d96 0xf4c36984130136 0xe4400484690766))) (q (q (w 0xf4c369842f095e 0x394018846907b2 0x1194237806688cb 0x54c2a480e50062) (w 0x140401783468063 0x1afc0ee84aa805f 0x3ac653406781de 0x101439040e58012)) (q (w 0x10bc3c887090e32 0x154127895501ca 0xf8a072c2890062 0x3bc03386bf0e7e) (w 0x19e01880e5000e 0x1c9c39684e70e61 0xd52072c7b30e16 0x10fc0ee86d3169e)))) (q (q (q (w 0x19c36580e5085e 0x15240a9855300aa 0x218438b406782a6 0xd1e07b800881cb) (w 0x121435d435581ea 0x217436143e38e2e 0x1eac149819d19a2 0x1a4456f84ab07c6)) (q (w 0x101606e80f107c7 0x101400480ed07c5 0x1aea1f1c35501ba 0x1bdc38b870f09fa) (w 0x33443d5829288cb 0x1a4423283530e0e 0x37458f884f0766 0x3c402a842f087e))) (q (q (w 0x10bc36986930012 0x19c1aa83e30852 0x266c018815300aa 0x1b5423b86b480cf) (w 0x2c7c1f943538956 0x24077835287c7 0xfce01883450062 0x10fc21783e30da5)) (q (w 0x2122232c3f307c7 0xc423280810112 0xd541f9842f0852 0x2c3463d43558062) (w 0x11641f9c6dd0776 0xd5401880dd0da6 0xd5402a88b088b3 0xf8e1f184590daa)))))) (q (q (q (q (q (w 0x213c06e83f30da9 0xc41f180810112 0x20451e43f38da6 0xc41f1808907e6) (w 0xd3a1f1c1530a8a 0x291a1f9c4130766 0x276c1f9809b0a92 0xf8c0a984ab08de)) (q (w 0xfce1aa86d300ce 0x12ac23789db069d 0x54c01883f30112 0x259a1f9c06707c6) (w 0x116658f86d10502 0x15242048055148e 0xc4255846f068a 0x54c03383f306aa))) (q (q (w 0x152458f8a4680cf 0x10bc21f86d30d26 0xd540a980670852 0x19e0a9854507c6) (w 0xc2c28089ab0ad9 0x11dc3394355870a 0x10fc3538a7f0d56 0x2bc1aa8391095e)) (q (w 0xa0c2f68263029a 0x2d0c420881f1416 0x11401e804301de 0xecc04483dd0012) (w 0x8944198845116a 0x12f4033803102a6 0x1a6404d814686ab 0x30d40048033007a)))) (q (q (q (w 0xb9c257839101ba 0x15241a286d3085e 0x19c018815300aa 0x2164132414786aa) (w 0xa5402e8b1f0402 0x1cec66884710312 0x3941c8803d0e0e 0x30d400488610956)) (q (w 0x17636580dd095e 0x1a743ad817501b5 0x14fc087810b04ce 0x259c2f985f70502) (w 0x98c51e86d10c86 0x12ac23780fd08b2 0x102436a805d02a6 0x51c02a803106aa))) (q (q (w 0xecc32286d880bb 0x1b540a381dd169e 0x56a02ec05d087e 0x12f4033805d000e) (w 0x2c0202ec1530a92 0xd1c01840e5810e 0x1014004410b80ba 0x190c16e410f885e)) (q (w 0xecc209809b04c6 0x2402280f108ce 0x244421784ab08de 0x54c018805d021e) (w 0x1b4c25e806700aa 0x2864351410b8216 0x12ac21f8ca314fe 0x2dbc2b680af03a6))))) (q (q (q (q (w 0x12242f5880b0676 0x119c3d3846f091a 0x20cc004804501e2 0x15408583d3165e) (w 0x12f402e80e502a6 0xc64cd803100ce 0x29a402ec7e30db1 0xac431f40678daa)) (q (w 0x1b4437086cf0f8e 0x1c8a085c6d50dba 0x2bc3f0410f8e6e 0x43c0ff810b011e) (w 0x1c8c572897b09ea 0x42e018812b00aa 0x51e4bd80ef0625 0x13d405784a7021d))) (q (q (w 0xc402a810b0e46 0x1eec3c286588217 0x43e4bd8723044a 0xbac15682ab1379) (w 0x80414a8bc501c6 0x12f436c8ba3033a 0x1b4436785450daa 0x56e01980550dae)) (q (w 0x62623a8af908bd 0x6745e2852d0cb5 0x151436c41ff8562 0x17a4071859b03fe) (w 0x1b8415881890c7e 0x1b54019856f14d2 0xe3c2c687e88313 0x11bc25184a50be6)))) (q (q (q (w 0x2fc433985150a46 0x67451e83b3069a 0x6242a286d50db2 0x56c05786d10d9e) (w 0x1c8c0a9824f0012 0x154018815b8dae 0x1b4c21788da8313 0x2341d983d703ff)) (q (w 0x62411380a7011e 0x1c8c4bd86d7021e 0x42c01880550d96 0xc40a3815a821f) (w 0x5d4068415b80aa 0x21c040807d04ca 0x43c39186cb02b6 0xc409580550216))) (q (q (w 0x2061ac89b080fb 0x532085c4490eb6 0x98c10c810b132a 0x1f34370410b815e) (w 0xaa4169846f021f 0x1b741ef87a91326 0x24025848b0216 0x25ec095872315ca)) (q (w 0x105400686028217 0x280c019842f062a 0x93c004810b1396 0x1b5c39180bf15ca) (w 0x42e02a803100fa 0x29c572876d108d 0xc4085897b0e46 0x12f444a410b80aa)))))))))) (q (q (w 0x11a4236849106ba 0xecc1e981fe82b7 0x4ac025848b02b6 0x1b5c4bd8ae50e46) (w 0x89c053894c82b7 0x42c0ad800907b2 0xc403e897b0e46 0x1f44bd878d00aa)) (q (w 0x2c42018c03100aa 0x1524018407d8966 0xefc1db403182a6 0x56e0d482a68217) (w 0x5d611383d70b15 0x62600380f714ad 0x1220ffc35908cd 0x2dd81de))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,102816619487367),(16,1035937327380496551),(23,4888595568657767060404891605606545),(24,1117019163707097209),(38,75263638950656313262219403),(41,606656211150314794087949148298),(42,16644579511),(46,128649035210778),(51,138554170359834),(62,517972787932651562),(64,8080597252170094690443),(72,64383048328715367900954771),(79,83568722632727),(92,7896075758342134489233),(93,8929066404873044705419),(114,133605830647955),(115,2139948428184489377798),(124,914332989407846546),(125,981878737481195666),(126,119859250954395),(127,98410317701146),(133,34759827421229969580310534),(135,1134973634269118524),(138,7674696811760307019912),(141,121508719665298),(150,16980582641),(151,10470228001),(152,85772108693537),(155,10201079841),(156,9664208929),(163,864793943195303969),(164,222104838832168),(169,1117024664419754118),(170,544992186337779753),(173,842270998598467723),(175,16322417233370934451429382),(176,252556090431459955862663413800),(186,1094498968694874259),(196,8929210537655118815371),(197,12953509935),(208,481939041164943371),(210,32038452888361113923944458),(238,115461002829913),(240,131951059410991),(244,119857236893723),(251,1080949682140225564),(254,72543223887199210361200780),(255,990912328639291531),(266,36272091640008663909163026),(269,100617462005907),(284,16711065689),(291,103916131229862),(293,134700644655253),(308,968374537145409671),(321,9335146978823103701131),(322,68727060783136),(346,14564253847),(355,37478951172067865624117276),(366,7453326872378002735243),(385,220457719136328),(391,36271648796553706417479720),(395,5906292743),(398,12027736550504988753992),(402,995364245246730300),(412,9150553451042148909206),(421,3357685765020355543046),(423,1053963273782313164),(425,119857237131296),(432,1053962723422060682),(436,262471399174598938028843532358),(443,130306826453197),(444,7674768884197953249416),(458,68727060889677),(463,1089973376687399081),(466,1094498968963309715),(471,16107839632),(472,1035894442332651568),(482,34458149440711615975153682),(483,102158438020457321854566470),(498,139102986346675),(510,9150679553479170785427),(513,465519862336850895076083253388),(515,73752592532275843088703636),(525,623994323983120669882964647984),(526,563012083009732682),(529,972895730300797011),(544,36271058496239748084465688),(545,136903762043084),(547,68725315903568),(550,1080969473349263407),(553,9335174031211019157671),(575,224306613780509),(579,37480131907821365445066780),(581,66196547657538609962229900),(589,138553297944732),(590,103366643605651),(617,623997044361407791257596911796),(618,139101174177937),(619,8597223188624259342486),(628,282268465021333457680875208744),(632,36271648864101102147436584),(633,108807751488354105707266086),(643,1117024664621359281),(646,62128514138141),(653,15906463915),(666,37480722275694266527842348),(668,14630608971),(673,1139544862251368636),(685,4464621020978478514208),(692,15906709713),(693,139104932995265),(712,299616854830379204539733868584),(714,20771540473459218341595872759017537576),(729,1135043461982863577),(748,1121530462131003561),(750,4612213001713177305168),(767,213856219643910),(768,563016481592983602),(770,7584153648),(771,213308745809960),(772,34456525915544702910005266),(773,222652312666118),(774,224851335921670),(775,224853617901608),(776,1058466323049701515),(780,216057524879400),(781,218256548134952),(782,220455571390504),(783,216059672625224),(784,3187043),(785,139104933011672),(786,842273747645841542),(787,1099011915244781735),(789,3186987),(791,164378196393990),(793,3186995),(794,213310893555784),(795,168776242905094),(796,623996742129952889802278699058),(797,36270136028414079079350296),(799,68727262109756),(800,3350845),(803,3187015),(804,218258695880776),(805,3318099),(806,222656742391880),(807,224306009833544),(808,481941791085092944),(809,32039855012067295114100806),(811,3187027),(814,102158511920029105136517204),(815,126455515504777),(816,292766415130460189),(820,36271907132035531643879464),(824,37480832969660159670714408),(825,58830046847058),(829,9003105606939157643476),(830,6936818045460759527558),(831,36573880323514957748928556),(832,9298276025714171052064),(833,73148646149317537614151818),(835,4612194984015730008111),(836,7583907910),(837,1094495670428688586),(838,15503728823),(839,106115154477233),(840,1974318),(856,136349643120727),(862,1135024762164027481),(881,14832836817),(882,869298093920878737),(889,1116992769119141913),(911,1117024663345430617),(913,12886147105),(933,8523368657785053659340),(936,1094495120471548102),(939,569508639874179046496250413171),(940,56523849670887885788373074),(941,119311441690777),(942,544999334170386520),(943,16107307089),(944,3099395317540793450536),(945,119311240405195),(946,463901001410535466),(947,37480722275684918531293224),(948,100617059221639),(949,508942495779250208),(951,66526292607008),(952,4464621016580431937568),(953,1094477525801844870),(954,132505379938449),(955,544971292731129894),(956,562985691509096496),(957,563016481123033141),(958,2535600816404521170138761018073132),(959,118211527385238),(960,136904768675993),(961,1139547611231568050),(963,103914385932352),(964,132504104542368),(965,8117553798961654112390),(966,120407060603014),(967,707150362641645626),(968,102814874558598),(969,1040432131183337622),(970,1139531116342493384),(971,136905573982361),(972,136905506881703),(973,106114953126063),(974,1139516821147631770),(975,846779546565230738),(976,864753254016565286),(977,132504104698031),(978,1139547611231699122),(981,1134992872366907451),(982,562985690770702365),(983,544997684231585830),(984,128650578813027),(987,118211795427475),(988,9298276039460415529135),(989,102816619372691),(990,6494024117452704669832),(991,7121280982050149761170),(992,1918659564040838266886),(993,32340684347767820887670790),(994,66528238559257),(995,138555109056627),(996,9150639008432972570679),(997,1116998270905163831),(998,563016481593065532),(999,463924642386993199),(1000,68727262248989),(1001,130300517449788),(1002,544971292731113504),(1003,4464621016580431929376),(1005,7969790669896042094742),(1006,139102985822269),(1007,6936818045462168944774),(1009,58830046847002),(1010,105561236906039),(1011,1117027414004408500),(1013,1139514067670204448),(1014,9335169527061367455956),(1015,517946946456313882),(1016,486447588594638895),(1017,7121204408759574691976),(1018,517972787932512298),(1019,139102986403949),(1020,463901551636135983),(1021,282277533035026848158482759750),(1022,128100017651782),(1023,1139544860908855483),(1024,130304007086160),(1025,563012083009683516),(1026,76473745663672971553325268),(1027,1094495120404332698),(1028,563012083009585200),(1029,995413729243398294),(1030,1090000867967975594),(1032,8634112159971199967296),(1033,16711876713),(1034,136903694622889),(1035,12953321521),(1036,1859759),(1037,17833685210871661313736710),(1038,1135043461982617789),(1039,136355885326525),(1040,128107333427404),(1041,1094477526070509718),(1042,1094477526070542490),(1043,73148498426729119549341864),(1044,1094495120471548054),(1045,133605831188693),(1046,995408229403074696),(1047,118209782145162),(1048,120410617782426),(1049,1094498968359362743),(1050,563016481593032760),(1051,68725584314442),(1052,562985691307573277),(1053,9335106449725260710062),(1054,15435751495),(1056,134702725243050),(1057,544997684231471129),(1058,1099011914909311159),(1059,5792966772361025167496),(1061,7584186472),(1062,7453250304037310570635),(1066,14831779872),(1067,1035925232752582790),(1069,56630755123222),(1070,68725382578205),(1071,100616656593031),(1072,68725584363552),(1073,106115422724249),(1074,5903647236803349586055),(1075,139101174210713),(1076,47833453879321),(1077,8966176068551625236614),(1078,118761685926023),(1079,50583440990233),(1080,132504104698025),(1081,16710967385),(1082,1035946675981140168),(1083,1035946125889699929),(1084,62129655259183),(1085,623996742240588306150480822446),(1086,1035928531555958952),(1087,136903694917843),(1088,544997684231815238),(1089,136904701575337),(1090,1121529913046130869),(1092,1121530463808970968),(1093,1139547611231781084),(1094,1080992019110371495),(1095,76171514204273412018700455),(1096,1058466873409683661),(1097,73753440677124285508771914),(1098,9298276039463033012434),(1099,37480722275689318188646449),(1100,136905372803252),(1101,9187514494833447813320),(1102,136905573965977),(1103,986403780672577675),(1104,68725584298016),(1105,869297544366366874),(1107,62129319895114),(1108,136904835915956),(1109,1035928531555983534),(1110,35737819283481),(1111,7674566196924947456136),(1113,1053958323832209555),(1115,1040456322989613266),(1116,1842040971433844776),(1117,119861331779735),(1118,127005875183751),(1119,73448811145479500027363354),(1120,1053945679448522926),(1121,264944558653512676857186967592),(1122,1139540462862344379),(1123,9150666042128452419616),(1124,120960976576539),(1126,1094492920239800467),(1127,8486470648441659875462),(1128,517964540790104090),(1129,1139544860908806301),(1130,544999332492271641),(1131,134697892724818),(1132,33853797224871843798024232),(1133,56630755123282),(1134,517970588104065111),(1135,85222285721734),(1136,106115557032093),(1137,37783101318056363772248104),(1138,12953321533),(1139,563012083009781840),(1140,9335151511563212128460),(1141,562985691509030944),(1142,4612231017211802509372),(1144,132503232192559),(1145,34457559077345613054541842),(1146,7584055384),(1147,108807788399861599707005000),(1148,139103053611165),(1149,127005875314838),(1150,132503232192657),(1151,563016481593196636),(1152,544999334170198057),(1153,563013732679901276),(1154,118761685827667),(1155,8929206035155875692742),(1156,1085473625686147217),(1158,1139544311555875029),(1159,972895730301067417),(1161,6241755206),(1162,1842016232757452818),(1163,842273746840600714),(1164,869298093920854161),(1165,106114953126033),(1166,986394433816969373),(1167,139100905865373),(1168,968389381894381703),(1169,132504104468625),(1170,132504104444049),(1171,12175328519692197920838),(1173,2515318406498379772374779905572936),(1174,58830449516621),(1175,1121529914053157045),(1176,106115489980561),(1177,9298276039463033086162),(1178,4612231017211802509404),(1179,1058466873409495179),(1180,8560081976655523029137),(1182,1139516821147566234),(1183,986391685037965469),(1184,1089975025887764626),(1186,98410049232918),(1187,846779546028187787),(1188,1058449279075721355),(1189,118207768879242),(1191,8929215044004330766538),(1192,73753441105024531137265723),(1193,4612231016109069262889),(1197,8929264583050610270409),(1198,134704335314994),(1199,981890282352779328),(1200,131957100691503),(1201,486447590205251631),(1202,133603213631654),(1203,76472675203001665288863776),(1204,68724845707293),(1205,121510733349021),(1206,7584055328),(1207,106115422748829),(1208,1139544862318362829),(1209,1099011913835569335),(1210,136903761952921),(1211,14563377184),(1212,136905372664009),(1213,12886179873),(1214,562985691509096480),(1215,1094495670428213395),(1216,139104933011688),(1217,1139540462862344349),(1218,1139531664957087853),(1219,9335174029561080225960),(1220,1139547609687875765),(1221,8929070911221921120426),(1223,134706416558269),(1224,136904701575348),(1225,990912328639144093),(1226,7969754636150751019153),(1227,1062978719843696715),(1228,136905506881717),(1230,9335174031210750632136),(1231,9335174031209609765079),(1232,98410049232934),(1233,1094478076094898330),(1234,68727060914280),(1235,1121529911972421813),(1236,76473745663681218024734920),(1238,819738705199775883),(1239,9335174031211019157681),(1240,986399382491603098),(1241,76473708738656327737770163),(1242,139101174472872),(1243,995415378108162204),(1244,1842034374364004401),(1247,297140974715045566830726447156),(1248,121510599155912),(1249,1139516821147599001),(1250,116006866083914),(1251,309521281802277595749064212552),(1252,8966176086144348250251),(1254,1121529913046376658),(1255,1094495119531794579),(1256,851282596369686674),(1257,1094477525197996179),(1258,106114214731921),(1259,463924643125338182),(1260,1089990971155439762),(1262,9335174031210079535255),(1263,136905574113449),(1264,76473708765688922161774772),(1265,517963990832963606),(1266,517963990832963654),(1267,1080932637227057212),(1270,139104932790453),(1271,12953550897),(1272,1135044011537268916),(1274,37783396502006285545832488),(1275,1121515062055010352),(1276,414381199000559645),(1277,32038674276311596202786826),(1278,6973711533054328791094),(1280,1116992773347090489),(1282,563009333223710749),(1283,37783396483989687744757812),(1285,9298276039463032750258),(1286,563016478237302816),(1287,563000534983188533),(1288,1747432393037717551),(1289,292766414929133593),(1290,1819489987075645487),(1291,102816485294234),(1293,106114751733806),(1294,133605831155925),(1295,1058449279075868826),(1298,106115020095645),(1299,1094478076094660755),(1300,8117414157133615882380),(1301,9335174031210683580598),(1302,1121529913046163637),(1303,103366643761299),(1304,10470162465),(1305,1139531116342476954),(1306,1103514961828012178),(1307,130299711848496),(1308,8966135548799832473746),(1309,563013732276863021),(1310,1035946125889290374),(1311,1094498968963571890),(1312,1094498968963571893),(1313,151044402599570505968350543878),(1314,73450582456316567458594962),(1316,31131758528153741401669642),(1317,9335151499467107565724),(1318,522480784196984887),(1319,164380478373928),(1320,517946396499173414),(1321,4169256924873861890073),(1322,563016481593163832),(1324,128649035210834),(1325,1089992620221554834),(1326,562982392705753130),(1327,563013732679901244),(1328,522480785875066930),(1329,1179695),(1330,1049453073729159215),(1331,783682963769843762),(1332,16913219677),(1333,1425552),(1334,562985691509047338),(1335,17531121683048928624328710),(1336,9335169527061367193780),(1337,824256600088977543),(1338,1139531116342124698),(1339,995415378779332754),(1340,9335151508261589835914),(1341,138548934844507),(1342,134156727500975),(1344,1892398),(1345,58829979648070),(1346,8966153565944704819334),(1348,9298276037809067196448),(1349,1974499),(1350,1139547611231781052),(1351,106115422920864),(1352,1139513522210095274),(1353,128651249983597),(1354,138554572505120),(1355,7969961829223346929810),(1356,788223404620783751),(1357,1121530463741853863),(1358,1058466873409249419),(1359,65289410570967669760229521),(1360,1139531114798727325),(1361,139101174456496),(1362,1139547610761617589),(1363,139104932913368),(1364,7674714826158816501900),(1365,8486484121854260568154),(1366,599232500292505206097327055048),(1367,981847947598299223),(1368,8929278037767620452402),(1369,14630756445),(1371,39216688545572550453213186462837874828),(1372,15571026040),(1373,12953510062),(1374,517972787932479526),(1376,10201538649),(1377,106114617516192),(1378,132504104591520),(1379,136353804386393),(1380,134702456807590),(1381,106115489980583),(1382,1049465171511795922),(1383,1089973376687440038),(1384,96768768655403),(1385,16174817463),(1386,869283249037222001),(1388,7969961806681882173575),(1389,132504104632497),(1390,127557711364185),(1392,7969808679346547925128),(1393,75263159357832243644145800),(1394,12886081569),(1395,106115020071065),(1396,8633913992795529724042),(1398,517972787999858726),(1399,139101174407344),(1400,12953255969),(1405,15772164279),(1406,1135033558256771143),(1410,106114147680413),(1411,134148002750567),(1413,9150639029324163661929),(1417,819740354534367366),(1419,106115557187752),(1421,8633945524040772264110),(1422,118209782366361),(1424,106113677795356),(1425,102816619585704),(1426,1135041812513841332),(1427,9298249016208954138736),(1429,106115489980585),(1430,544999334170386488),(1431,1099011914909573335),(1432,1094495120471548039),(1433,990912328102273181),(1435,106115422691473),(1436,98966315344009),(1437,7674656279363862077585),(1438,12953559227),(1439,842273747042107546),(1440,7121285486199533084817),(1441,1094478076094898346),(1442,842270998262898835),(1443,133603213631623),(1445,1139516821147631786),(1446,76171514087164425658622131),(1447,118209782145048),(1448,120410617364555),(1453,1892458),(1454,517946396499173398),(1455,1139513522210095258),(1456,1094495120404078731),(1457,1139544861982597307),(1458,106113677893679),(1459,85768014356507),(1461,130305751867434),(1462,1094495120403939478),(1463,1094495120404390089),(1464,1139544311555645621),(1465,508942496047685664),(1466,265742617134940179),(1467,4280162589091381600311),(1468,972895731106341011),(1469,15235113098),(1471,6936696433977169379421),(1472,222659493994568),(1473,2535600817311252333751843924017170),(1474,90068884532268669761585190),(1475,297140974715081595626671513649),(1476,4612194984014589165601),(1477,98967926202513),(1478,224308761436232),(1479,8120770592),(1480,837770148085809267),(1481,1842038771873669164),(1482,842259452384067718),(1483,34457559077345613054541851),(1485,7584022560),(1486,4612203994514123972650),(1487,770184260119650354),(1489,8966135553199758000274),(1491,106114684526745),(1492,106114617417881),(1493,96768768688167),(1495,34155253821948813988233265),(1496,7674750854955835531409),(1497,112434676557185976996626482),(1498,1139547611231649980),(1499,66526628208672),(1500,50033148035101),(1501,4612194960923368480800),(1502,2103176550423162380330),(1503,309504657042877333166870618154),(1504,544965794837422121),(1505,8120926281),(1506,481918149437308975),(1507,2515315931222764106895402796941352),(1508,1000292125991859179243174199336),(1509,265738769448411174),(1510,950361788171845811),(1511,1139544311153205436),(1512,1089998668676251814),(1515,76171514204273412018692263),(1518,100615582834826),(1520,1139547611231387805),(1521,9335174029561348661427),(1522,112434676561689027270869044),(1523,9335174029561348718773),(1524,544997684231667760),(1525,136904701452441),(1526,297139463151911136130586968102),(1528,486447589735489583),(1530,1103514962096447634),(1531,76169411036728537166061717),(1532,4464404830053214715921),(1534,6899906535768945041547),(1535,842269349062525062),(1536,463924643527843887),(1538,138548935262240),(1539,995398333932773533),(1540,1121530462466654360),(1541,9335137985368885264541),(1542,4243233078744013266991),(1543,16106848288),(1546,1080899648455303200),(1547,544971293066715168),(1548,824242854582960266),(1549,105560699969583),(1550,16106881056),(1552,1116992767508578336),(1553,1116998272918454304),(1554,133603213631638),(1555,1751950838689570863),(1556,1089998115900416169),(1558,481918149437284378),(1560,1094501715594895529),(1561,7674768860558251925640),(1564,1139513522344231066),(1565,4612104892779514535976),(1566,139100906021032),(1567,66498483964537087903039633),(1568,1121528812863652044),(1569,41875144472763757057435465266213625996),(1570,6678442016945168629896),(1574,720655664368648241),(1575,4464621008333423632416),(1576,68727060914224),(1577,8966171565502290649262),(1579,468430991934283823),(1580,544992735355478071),(1581,1094478076094881946),(1582,1121515061384069190),(1583,103916399558813),(1584,7969952794534623781014),(1585,130299711725615),(1586,4243192539750297198647),(1588,124259109585010),(1589,1053901692539985967),(1590,1121524414548639913),(1591,136905507012789),(1592,9298276039463033053394),(1594,12953542816),(1595,106114751733807),(1596,4243233079294842822703),(1598,6862706766005708185647),(1599,106114952986769),(1600,139104395731104),(1603,9335151511563211907253),(1604,1094498966950027442),(1605,106114953125935),(1607,1134969235685638192),(1609,1966161),(1612,106114147655833),(1613,1080969473886650401),(1615,1080990361923018823),(1620,16912711773),(1623,1117012018358452376),(1624,106113610784913),(1625,1117024659184517152),(1627,10201727009),(1628,1089975026156232870),(1632,16106881112),(1633,544997684231733304),(1634,37481165033591828967522336),(1639,76171477310785256679997496),(1642,1139544312562245800),(1645,563016481458937944),(1646,14563549216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569485,get4 s2569485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9e1ac80f708d5 0x1304004882f1199 0x7fe0ff834e8627 0x1b4a19dca631501) (w 0xb0c4014345813e 0xd563e586e8868f 0x1caa1dbca590da9 0xa3440143e392da)) (q (w 0xd3429285130fc6 0x1b4415889e6851b 0x3fc45f43f38db2 0xc14183849681ff) (w 0x104e5318690880b 0x21d422cc3b3076d 0x23ca244c54708cb 0x1222253cbc30a56))) (q (q (w 0x12262a2840508de 0x38c2cc84a70bd1 0x15bc1db80ff0c7e 0x12c449944a78db2) (w 0x131615489088983 0x174a263c12b05f5 0x7ec55444e78802 0x1b6227ac38306f6)) (q (w 0x122423786db051a 0x13f61d9874a851b 0x3fe15c80e101fd 0x23d448185bd11cd) (w 0x1cac39787290736 0xa36244846f051a 0x1eba280cbc313e9 0x254c368415d82ba)))) (q (q (q (w 0x17a42f386db0a02 0x238c2ef89008a03 0x23d45e1884b086e 0x1c4438684e10736) (w 0x1b7c28082b10566 0xa34244846f0a96 0xd2c18c815c8a03 0x1b3466d8bc3086e)) (q (w 0x117407186db0dae 0x15443a83b308be 0x152c202850108de 0x1a020aec489051a) (w 0x2202280c13f027a 0xc641a5452b871a 0x5760ae86de8697 0x238c2f3823b0b8d))) (q (q (w 0x12e4265817b13ea 0x158c21b86350c42 0xe6c66d884b1786 0x14242b7846f072a) (w 0xa342a5872709c2 0x57439784890e56 0x5ee15886d082bb 0x11bc2e9858d0bce)) (q (w 0x2a4c36d428d82ba 0x53440a82fe8acb 0x11bc09584ac8b83 0x1b6c1cd85c10be3) (w 0xa3424485d30b4e 0x129a0aec6e102ba 0xa3636886df0562 0x152c237854707e5))))) (q (q (q (q (w 0x102414686d487e7 0x122666d86da851b 0x1b7c2a284a78dae 0x574237828d0852) (w 0x1c8c255428d87e6 0xa342d3c44b07e7 0xa360ae842908de 0x104a2e0c52517e1)) (q (w 0x11bc2148cc109ea 0x5741fd849b092e 0xd3420e415d851a 0x104e2a28cc0851b) (w 0x1b0a0aec15d0dc1 0x17227ac67313f2 0x1a24362460396ce 0x1f8c20f80e1061a))) (q (q (w 0x3861a684f50766 0x243424c830508c9 0x5742378547097a 0x25ec30183e288cb) (w 0x162a1f1c46f08ca 0x11962108a390106 0xecc23281dd0dbd 0x12ac2a384bd076e)) (q (w 0x11920eec28908de 0x13d61d98421015e 0x1c8c2a384bd076e 0x7760ee828908de) (w 0x1d2c05784bd08c9 0x32cc1db83b30842 0x124c24a846f0512 0xecc52c462982ba)))) (q (q (q (w 0x124c24a846f0e96 0xedc27a87228c63 0x18a431884bd0512 0x7741f1815d08de) (w 0xe2425641dd8daa 0x34a1f1cb6708c2 0x26da069c08f0152 0x151464944f5860a)) (q (w 0x774314c46f095a 0x212c44b85628c63 0xe6c47a84e1086e 0x1b1c36286c11786) (w 0x12641b286d513f2 0x13d443a83b307ea 0x176c23785450a96 0x5740ee86438a12))) (q (q (w 0x19660ef82ee8c8b 0x16342fa811d00c5 0x148c0e982ed0b8e 0x324c270884b0ac6) (w 0x1b5c57286df0db6 0x1c8c01686d10256 0x151447c854b15ca 0x5740ee86310c8a)) (q (w 0x1b5208ec15d0c46 0x15411541dd87c6 0x161c4868a4b05ae 0x151c25e858507ae) (w 0xf8e0ae811d0512 0x10842c480a90455 0x26d401580da8457 0xf5c1fa80991496)))))) (q (q (q (q (q (w 0x4ac518812f0456 0x154144846f03ba 0x57408e83e3190e 0x7763a584bc8133) (w 0x8ae18383050b0a 0xeda1f1c2a90a85 0x23e411583b308de 0x119204cc09902ba)) (q (w 0x116420f887509b2 0x8ae27a828908de 0x26440f887119a9 0x8ae115815d023a) (w 0x11bc36a80e10db1 0x77423240e18456 0x16a4144846f08b2 0x2640ae80e1092a))) (q (q (w 0x190c04cc11d00aa 0x220436b40e182ba 0xc3425886df0db6 0x1514144841f08ca) (w 0x13320eec0990a96 0x13840ac84370696 0x1b5c36680e311ea 0x117422f86df0db6)) (q (w 0x152c0ee83b30daa 0x124c2a2830b0652 0x1b2c23780e1092a 0x1540ae80990a9a) (w 0x27540a64099823a 0x38e2638cb281c3 0x2660ae86230131 0x264214897b0955)))) (q (q (q (w 0x1d6c1f9411d88de 0x57424a842908de 0x1b1208ec11d0132 0x12ac47a87110266) (w 0x1d6c47a8c9a83bb 0x180a115c4290956 0x242465b434b88de 0x11bc255812b07e7)) (q (w 0xd2c04c82d90852 0x12543ad811d02ba 0x330404c834b02ba 0x47604c842908de) (w 0x264214846f0825 0x224a04cc6d5023a 0xd3448186730b1a 0x5760fe8a62823b))) (q (q (w 0xd2e36c811d0db5 0x2a5a209c2210299 0x264367446596f2 0x104e20982a08c63) (w 0xedc0338437172d 0xe4c1cb84ab0dbe 0x12c0d74067895a 0x5c405988228c87)) (q (w 0x268c0218b948c8b 0x3c073465b9686 0x2a400482590066 0x1c8c210886d0136) (w 0x17241b28b828d27 0x1e434984290eb6 0x19cc1d987e31786 0x1b6436f86cd04e6))))) (q (q (q (q (w 0x1e639184090dc2 0x11bc25e84591129 0x151c22cc4bd1056 0x1734478856c8d27) (w 0xedc1d988750b0a 0x28b423786cb097a 0x125c1c0837b080a 0x12f441586930c62)) (q (w 0x98a349c5490a8e 0x130414646959176 0x1c1c38086730766 0x196a260c46f0dfe) (w 0x1a663228845103e 0x1c5c387811d0e21 0x47403c8066823b 0x40c2b7846f0812))) (q (q (w 0x19e04c849b0d26 0x130403384db12c9 0x1cf2033c0990d26 0x1e425686730736) (w 0x1a64081856f023a 0x19c41588950766 0x126c04c846f0982 0xa3438040678d26)) (q (w 0x12aa03cc6ff0e0e 0x3bc08ec4030256 0x289a201c4290012 0x298a201c40301d6) (w 0x11bc20144c1905a 0x110c1c1844b134e 0x4340328a628807 0x109c00b86cb023a)))) (q (q (q (w 0xe0c20180050642 0x10a422584430dc6 0x12c403c89a7116e 0x1a4c24d80670a9e) (w 0x117a00bc46f0132 0xecc2c182a101ba 0x1a4c2588079002e 0x169a00bc46f0132)) (q (w 0xb3c0a688830852 0x126c2588079002e 0x19c23780990d26 0x1b2c0ef8c50802f) (w 0x1bfc38386f70e02 0x4762c085d280f3 0x1e603c8a2d1321 0x11bc201c4291981))) (q (q (w 0x19c2a7801700f2 0x5e36a86930132 0x19e3658b6512dd 0x2cac209810d05f5) (w 0x5c36780670596 0x116400bc49b0132 0x1e608e887480cf 0x11bc349834b0dc1)) (q (w 0x239c27189c68133 0xd941cd852511ea 0x20ac2b7846f092e 0x1cac39487310b76) (w 0x19c04c87270d26 0x153400bc017097a 0xfd41fd887480cf 0x4362a280168133))))))) (q (q (q (q (q (q (w 0x47612a81590dad 0x47434f86f310dd 0xd543fc434b9402 0xd2e1a5870d0dd2) (w 0xa9c167851f1415 0x147c44a43558542 0x44422f829f0766 0xd56237835501ba)) (q (w 0x9c56c811301ad 0x6b4435814d1296 0x88443a85830a42 0x44e53386d6804f) (w 0x44c13988f50e8d 0x8041a580270852 0x1b341aa846f0d96 0xe041ba86d10132))) (q (q (w 0x18c424d8099092e 0x43400b854b080a 0x218c071402780ce 0x9c08682cb08de) (w 0x25ca013c49b0c62 0x572071c3f50802 0x126c60386cb0a8a 0x38c24b838306f6)) (q (w 0x1e7a086c225002e 0x25cc1eb810d0596 0x9c11280e310f6 0x126c31880670a96) (w 0x1d643704027802e 0x174c03c83b30b1a 0x564378406790ea 0x100c03340798e6a)))) (q (q (q (w 0x18c4013854508de 0x1b5400b84050a96 0x13840ef8562802f 0x162c04d8944804f) (w 0x11bc33983b31016 0x151c4bd8c1c80cf 0xecc43b40e388de 0x1b5436c86730956)) (q (w 0x38c23784f512f6 0xc9c00d882c81c7 0x10a40ee401b884a 0x113412c809b0036) (w 0x9cc0ac87d503a6 0x25b423787470e6a 0x1bc200dc4f508de 0x1b2c2a2801b12da))) (q (q (w 0x11bc04c854d0932 0x25ec27a80e30a96 0x8ac482401b8da2 0x25b4395873d0ce6) (w 0xc7c24a846f0a8e 0x38e00b801b11f2 0x43636c80670da9 0x12f400b849504e6)) (q (w 0x17ac47e856c8227 0x10a434b8585159a 0x12ac02b83b30722 0x1cbc3a08673095a) (w 0x11bc2a486cb0226 0x38c25e8b710036 0x1cf2089c631002e 0x9cc4b6872b00ce))))) (q (q (q (q (w 0x1d1a033c4bd08de 0x11bc089806712da 0x38c00b801b092a 0x13f2033c6290d9a) (w 0x11bc39183b70892 0x19c47c8493092a 0x432033c0170036 0x9cc24a8067097a)) (q (w 0x5c00d86df0d9a 0x324c01386da8037 0x1534365854b0dae 0x1b4436f801b0a8a) (w 0x2dc43cd8aa28037 0x5c318801b1032 0x19e1668542804f 0x15445b88adb05f1))) (q (q (w 0x38e00b82cd097a 0x38c2a384c71839 0x6c166846f004e 0x2d8a013c0170c62) (w 0x147c28b8b4b0afe 0x53463b8aa281c7 0x153436580e316e2 0x5c00d8631004e)) (q (w 0x9e29c86d88037 0xa5c4d7845303a1 0x12f453e890d1496 0x168c31885490a9e) (w 0x139a071c0170036 0x13fc4c0410d87f6 0x13ec4c04113829a 0xb440898c3d0aa2)))) (q (q (q (w 0x168c318810d1496 0x38e07180170036 0x1a421481310955 0x112c0a28545135e) (w 0x12641bd83830ba6 0x168c23784f50132 0x5c00d80e30a96 0xe0422186228133)) (q (w 0x168c318809916c6 0x2f8204cc0170036 0x18c400d809905a6 0x3ec5a1401b802e) (w 0x5d4422881f1346 0x10c5a140999516 0x189c4b240e39346 0x191400480e30bde))) (q (q (w 0x6c3188225002e 0x207c071800881f7 0x12f42a8884504d2 0x18c404c822501f6) (w 0x136451e40998036 0xf5c05381750626 0x264002800707fa 0x9a40d740998036)) (q (w 0xb4c32d8b4301c6 0x5c31882250132 0x2cc0a940998036 0x2642a2854b184a) (w 0x188a04cc01b0c62 0x168c11289730d2a 0x5c00d80990c62 0x6e1a286cc802f)))))) (q (q (q (q (q (w 0x48204cc14f09e5 0x10f432740fb8096 0x2b242e9410d8872 0x12b41b885608227) (w 0x11bc40141318742 0x5760798b3e828b 0x5d60b484f71271 0x13c20eec005119d)) (q (w 0x10bc254422b830a 0x48437180da8627 0xd161be880c863f 0xd2e09480cf00c9) (w 0x14409080cf00d9 0x90c066809686ab 0xfc093812507fe 0x3bc00382a30542))) (q (q (w 0x25e0ce8294807f 0x183a066c2c316e5 0x88c5a241278372 0x3d404283608707) (w 0x516154814487f7 0x188a1fec58f0e2d 0x118a1ffc9dd133e 0x4b436f44018776)) (q (w 0x101610687008807 0x173a209c20d04b5 0x11364448439959a 0x105a1edcaad07b5) (w 0x11ec07f44598776 0x11ee165891881ff 0x125e02883a900d9 0x18c0c980511041)))) (q (q (q (w 0x1b6c28686d489b3 0x25d460444db8d6a 0x22c11644e78c46 0x13d6039860889e3) (w 0x17d227bc2370c11 0x236227ec2d11082 0xd34289450d8306 0x2a2c64488c08a3f)) (q (w 0x1c32110c2210a8a 0x10b432745399102 0xac42f4457f8856 0x119c07c84688b07) (w 0x216c2148c5c88cf 0x5322d3c3150966 0x9cc37b45cf8492 0x83414a45ef8e0a))) (q (q (w 0x189e0ef81c8852b 0x1412314cb1705f1 0xfc42ce46318686 0x167615885830bca) (w 0xd821bcc37306f1 0x191600380f51166 0x2a7a014c02901ad 0x50403640d78276)) (q (w 0xc1c1a18b4c8cb7 0x86411289f10a0a 0x1b5c2d386d88a0b 0xbfa2d3c6dd0da6) (w 0x4ac65b87231682 0x1a74218885a8d27 0x1b5c36980ab0136 0x2f4234ac6250166))))) (q (q (q (q (w 0x86411286951152 0x7e312801f04ba 0x1b6436d89a50dc1 0x1a560ef88088c4b) (w 0x26c112854f0b4d 0x116618a84588b4f 0x1b6a1a2c3730689 0x22644f846979836)) (q (w 0x1a6609682250432 0x2de2218975016d 0x175a34fc4df15b9 0x1b6c0a6818f19ba) (w 0x6a40e882190d32 0x1a4e349825d003e 0x1b2a1fbc3f707c1 0x2bc2d346938d26))) (q (q (w 0x169e365854d0d26 0xfa349c8830aa1 0x30e434980b7092a 0xfe001894901de) (w 0x2f442a881ad1019 0xdd41c08a4b0b9a 0x1542350c309091a 0x17e42e6853d17a2)) (q (w 0x2dc15a86a10bee 0x1a4c0a645cd8006 0x1a642d381bf0432 0x169c0df803f0b9a) (w 0x88c12e801f0d32 0x31b40a64693844a 0x175c2fc86930a7a 0xfc2e685d30b5a)))) (q (q (q (w 0x1a642d381bf0432 0x894111825d003e 0x53453285d68d27 0x3dc01e849906f6) (w 0x17342e985ad0546 0x6fc01f869304ba 0x88c10c86990b4e 0xc2a24cc225003e)) (q (w 0x63c28181910982 0x1a4c24c829d1872 0x17342e985d70b5a 0x9741118225007e) (w 0x1a642d381bf003e 0x97620c889e807f 0x169c0df84fb0aa1 0xfc10c89f10d32))) (q (q (w 0x126610c814d044a 0x15a44548a650a09 0xa8c022803d101a 0xfc4f88499035a) (w 0x169c00f8219044a 0x9740c4403f8d32 0x13ec61c8bfd0936 0xdd41c0880d0aa2)) (q (w 0x263c2e985d1016e 0x30e459241898006 0x154405b88830ba6 0xc173893708d2) (w 0x27641fb85d2816f 0xfc0c582e284bb 0x20320c5c2190b4e 0x154418582e386b6)))))))) (q (q (q (q (q (q (q (w 0x16b42f688830a06 0x7c112818b1872 0xa5c2d381bf0d32 0x175c2e9803f0532) (w 0xb344bd83528703 0x2dc1c084290316 0xfc14c82970312 0x7c34c85a7037e)) (q (w 0x62e11282230432 0xeb21a9ca691839 0x12c0368551068a 0x63c1a9812b15ca) (w 0x27c428184fb0322 0x62c16582d3167e 0xa640c48219016e 0x169c0df803f052e))) (q (q (w 0x894111801f0d32 0x2b9407780fa803f 0x2b9201fc12b12f6 0x1b5a036c12b00c6) (w 0x2205bc6dd1562 0x7bc5184189893a 0x2b0c582812b05fe 0x12aa0c5c6cb0256)) (q (w 0x18e2111c6df1582 0x26bc56743458836 0xccc1154381830e 0x106e06e812087ef) (w 0x98224cc5af190d 0x8744cc8c6f111a 0x127612382fa8937 0x86458d854b1155)))) (q (q (q (w 0x7c13344c195de 0x2dec419401f84c2 0x30940038383010a 0x1c3453087128707) (w 0xf2451945058e1e 0x59c12f4569860e 0x59c00f45a78156 0x16b653a897a82cf)) (q (w 0x24fa2e6c1f505ed 0x168c2c245ed85a6 0x8862a482208b0b 0x5d22e6c1410b99) (w 0x38c0c4417583f2 0xfee00383fa8313 0xd52017c307005d 0x16ec01843558276))) (q (q (w 0xbe1d5802e8063 0xd120eec0b103b9 0x112c59843458b76 0x56e07b815a8757) (w 0x1432349c7e50d99 0x594004469983aa 0x1a8e15b8a3a8d43 0x1b6c36b883d0f5d)) (q (w 0x2dfa352c6d30dbe 0x1176231845d01ba 0xe060a5838100a9 0x30a2353c1630d95) (w 0x13ee02a84fb1302 0xffc22843818702 0x287413380c90686 0x58c25e86231302))))) (q (q (q (q (w 0x15340a684fb073e 0x153c4c340c980aa 0x5321ffc0550296 0x32455d4451930e) (w 0x32617f8aef1546 0x3241c083ff0299 0x13040a643819576 0x32400f8187039a)) (q (w 0x1742064c38100aa 0xe7c12281130c62 0x2aec2a780c909a6 0x44e02a801f04c2) (w 0x7c57d879b15d1 0x2aec2a781130936 0x126c0a6411380aa 0x153c089816300aa))) (q (q (w 0x92456541cd9576 0x153c0e6888f1536 0x15406481131576 0x73653484ac8227) (w 0x1544738873095d 0xe7e06481cc8703 0x11bc35a8a9d0db1 0xe7c25689690702)) (q (w 0x44c06486db0dc2 0x7bc31441138ebe 0x15400f8abb02c6 0x58c2e743818226) (w 0x1540f782f91536 0x91c17041638226 0xbe417f813f02c6 0xe0408980c903de)))) (q (q (q (w 0x61c2e740c99576 0x127434741139536 0x4ac17d82ff0226 0x2b4c34680550192) (w 0x3261b9835e80ab 0x40407e803d0251 0x3f616f8122807b 0x44e1eb82290b15)) (q (w 0x25ea0b1c75f0399 0x1b7a114c12b024a 0x17bc37342478d26 0x1c44139874685bf) (w 0x2cb436f42e18de2 0x200417c435f8dae 0x2d9c14943738bf2 0xe060f58a6a8527))) (q (q (w 0x1a7436d843f1735 0x2e6c3a3439f8dbe 0x1b6c0f3868487ff 0x126e054884683cf) (w 0xbd2069c75b01a5 0x77c24ec6d1048e 0x134e13b88428983 0x1c1a046c0a90119)) (q (w 0x13ee3d586b90586 0x11b201ec03d0245 0x28c22e7c46b14b6 0x4d425745ef95ce) (w 0x18a62a686ca826b 0x11a2318c39b0e21 0x21b41ae842111be 0xe3a346c68b07a6)))))) (q (q (q (q (q (w 0x20f4208436986d2 0x12bc1cb8b8c8823 0x6cc0d2468f8956 0x1aa6148828f0076) (w 0x1aae34e82810dbd 0x2cc436946af963a 0x1a82359c429085e 0xcfc06d84d9011e)) (q (w 0x12c2a483ad060e 0x25ec035806306fe 0x4ac5c58ac30056 0x4ac17e8722860f) (w 0x1c8c165812e875b 0x6c21a885a89b3 0x13641d646a18da6 0xeb40f78722875b))) (q (q (w 0x2b0c58b82fc875b 0x52c18344d983de 0x13644bd414b875a 0x2e2440443078256) (w 0x26c12b82ed05d2 0x1b34004802501a2 0x4ac1008219043e 0x1b6235fc0930da2)) (q (w 0x65407986d50a3e 0x159435f829f0542 0x1b8409584d90db6 0x317c4a3854d0db2) (w 0x15241d683070296 0x172235fc14b029a 0x163421480ab048e 0x1b7c12680db01a2)))) (q (q (q (w 0x9145af8791004a 0x13642a68be70126 0x317c2a4854d0a86 0x52c18386bf029a) (w 0x1a720a5c12b075a 0x79c17943078d42 0x135e05784d683cf 0x136618a84b31101)) (q (w 0x15820f3c1e70da1 0x136439346a183be 0x1afe39787290e32 0xa0435b80550d75) (w 0x201c00b46e784ee 0x1bce0028a848dd3 0x181a34dc6e70d35 0x9ac1378a111796))) (q (q (w 0x1be60508b748dcf 0xd9e1b3836f0a1d 0x5f60c2817d0995 0x108225dc4bb01c9) (w 0x2f3a37dc3cb088a 0x2efc5e246ff8926 0x1d92381c2b1033a 0xb2462d4705833a)) (q (w 0x139e2d184e68e0f 0x4d2384c4750625 0x12141a34135873a 0xd7e3e3835e868f) (w 0xec2389c47511fd 0xec636d86df03be 0x20cc5d180851849 0x842124719844a))))) (q (q (q (q (w 0x12b42ac85828043 0x31c4436471b91d6 0x17241f685e28e3b 0xbbc45c864f0b32) (w 0x16522f1c55f09d6 0x1c8613d827f0b86 0x1c96254855511fd 0x183c59b82b70d71)) (q (w 0x179445c823b0d76 0x6142a981f70aaa 0x158411d812683ef 0x8d45e441278bca) (w 0x49c2928531140e 0x13ac5c68b8103ee 0x163c3ae85c5030a 0x1ada0fbc69b08fa))) (q (q (w 0x14c411ac0551726 0x1c8448081270d76 0x7dc21d84a1171a 0x1aea093c47d0b1e) (w 0x1ae427d82b7046a 0x20d436341f78bb6 0x95c03a83c2846b 0x15411b86b70c02)) (q (w 0x22e40dc86bb0c1e 0x197425a8a5f1012 0x195c2e38b2d09da 0x2e345c086350cc6) (w 0x8d4217843b0942 0x29ec23e8481024e 0x49e363858f0bb6 0x13b450382371791)))) (q (q (q (w 0x14c42c785c7165a 0x7dc14482c4846b 0x190411a87210476 0x14c4297864f0c9a) (w 0x163c48187cd11fe 0x49c36384370876 0x7dc39285c483ef 0x49e363858f024e)) (q (w 0x7de37088e70db5 0x15c411ac6790b39 0x29742888a6d1372 0xb161588a5f0a4a) (w 0x157a11ac9b90469 0x29b41628571137e 0x297c1f88a5d0a22 0x14942c1836d0562))) (q (q (w 0xb1419988c2858b 0x20242af826f06da 0xac452f83f10ef2 0x19ca162c5250b06) (w 0x228a1e1c479076a 0x1244599447981e6 0x76413e82f489f7 0xcd42e1866884fb)) (q (w 0xdbc3b34531830a 0x15c61cd896886df 0xbc222bc457071d 0x26e445c8a5f047a) (w 0x5b40b780308b3b 0xa0421a89668b87 0x10d62ef85768503 0x65423581450545))))))) (q (q (q (q (q (q (w 0x149420e85110692 0x8241dc857a828b 0x19b433785ff0c92 0x60c2ab85370ce2) (w 0xcbc01c80110376 0x14541b58aed0392 0xf4c4a842098966 0xae43e643b98dba)) (q (w 0xa36259828c8a6f 0xe3e1c784a508c1 0x11c623884730c69 0x18d222bc4570951) (w 0xe5c1c984a5184e 0x115e18a83b508ae 0x1b72239ca2b0db9 0x23242bc45df947e))) (q (q (w 0x150a14ac20d052a 0x17960f882cd0a9a 0x17c425783730e3d 0x2a3c09581ef0ebe) (w 0x17940f882cd0b5e 0xb3417c81eb029a 0x11bc4bb85d683d7 0x4ac0a68aa3031e)) (q (w 0x30242d782cd05f6 0x2a8c0fa8a6a831f 0x7ac0c78989029a 0x7c60fa82f8831f) (w 0x4ac1b9cac7181d 0x7ec17c418f831e 0x1b2c53182cd031e 0x63e16682fb03d6)))) (q (q (q (w 0x63e0c781eb1385 0x1b520f5c58b0db9 0x15cc0f5458b8c06 0x321a2b9c3b30962) (w 0x1e0c36e45ab8b56 0x17c622189ec8bcb 0xc6432489d71505 0x14540d18a6f0c5a)) (q (w 0x274c36e4319869a 0x18b637986dc8c07 0x1c5c38788ed0e21 0x158c17685ca8c83) (w 0x32da1ccc4eb0732 0x49c36243ad875a 0x1926585873c824f 0x1aa229cc5390e21))) (q (q (w 0x195e0c0820d04d6 0x1b3410688e50521 0x197602a8a8f0d9e 0x16bc2fa8c93146d) (w 0x18122d7c6db05ae 0x65c5288149030a 0x1b8415c828f038e 0x197406f860b0b5e)) (q (w 0x16402d86db0d6a 0x2a3c367820d144a 0x37e02a86cd0466 0x4ac2b885af0dc1) (w 0xae609f86b50db6 0x2a940c7853d0be1 0xae406f44998932 0x298c36e81d303f6))))) (q (q (q (q (w 0x10fc3f588d481bf 0x16be56086de8573 0x37c0958141073d 0x1b720fdca6303f6) (w 0x15bc117439f87a6 0x87610e86dc845f 0x1b721e9c5870db9 0x15bc2da45878b12)) (q (w 0x16d62b785b68b13 0x1b722dbc7730db9 0x15bc116457d8afa 0xf862b783e0845b) (w 0x1b722d1c5a30db9 0xf2c36e45a98b52 0xf3e1e786dc8797 0x1b721efc56f07bd))) (q (q (w 0xf5c36e43d987b2 0x16062c086dc87af 0x1b72118c56f0461 0x169436e4225844a) (w 0x89e11386dc8b4b 0x12fa2f8c7990db9 0x15bc3f344bf8ade 0x182e44586dc8beb)) (q (w 0x241a32ec56f0fd9 0x243436e46698ade 0x19be41586dc8cdb 0x1b7234dc56f12b5) (w 0x267c36e46b78ea2 0x1aee2b7894e8d73 0x1b7233dc67b0db9 0x273c36e46f39332)))) (q (q (q (w 0x1c864bf86dc8e3f 0x1b72392ca450db9 0x28b436e47299482 0x2ee2b780ba8e5b) (w 0x1b72398c56f131d 0x1e9436e4737944e 0x1d1659886dc8e7f 0x2c9a3a5cb2f0db9)) (q (w 0x2d1c36e474d8ade 0x1d4e42286dc8ea3 0x1b723aac9650db9 0x15bc5384759951a) (w 0x1db62b789e08ecf 0x1b723b9c9810db9 0x2d8436e4779934e 0x1e164ce86dc8f07))) (q (q (w 0x1b723cccb6f0db9 0x15bc406479b96da 0x1e965da86dc8f3f 0x1b72311c6230db9) (w 0x221436e47a7935e 0x1eae2b78bd68f53 0x333a3d9c56f1315 0x15bc41347b58ade)) (q (w 0x1f662b78cb88f97 0x1b7231cc56f0c71 0xe9436e445388a6 0xa0e14186dc874b) (w 0x1b72072c0e50db9 0x1a2c36e4017802e 0x38e07186dc8d17 0x1b723f0c56f1281)))))) (q (q (q (q (q (w 0x15bc5e840ff81fe 0x1f9641286dc8fc7 0xf6a341c56f0d05 0x201436e43db8ade) (w 0x16162c286dc8fcf 0x28d23f4c9a90db9 0x88436e47eb8ade 0x1fb661886dc8443)) (q (w 0x16ca3fcc92f0db9 0x15bc12e45b38ade 0x14162b7850484bb 0xb8a0c4c1890db9) (w 0xeac36e42e38ade 0x2de2b780b68757 0x1b721c1c3830db9 0x15bc1a24801939a))) (q (q (w 0x173e2b785ce868b 0x1b72346c68d0db9 0x314c36e46e98dd2 0x1ace35986dc900b) (w 0x1b72089c1130db9 0x139c36e46ff8dfe 0x1c1e38386dc89cf 0x1b7225dc4bb0db9)) (q (w 0x20a436e48079392 0x1bee37d86dc901b 0x13c2407c56f17e9 0x1c7436e44f18ade) (w 0x1c6638c86dc8e3b 0x1b723dcc7b90db9 0x15bc06f45ab8b56 0x7ee2b781fa81bf)))) (q (q (q (w 0x15be386807d0e15 0x1b7639b8bff0545 0xbc239bc39f06c1 0x10a42ea481584e2) (w 0x207e25985108bab 0x208628f8aab0a21 0x1b5c36c87b112c5 0x28a408081249047)) (q (w 0x209e2708aec904b 0xfde2b083f70abd 0x2eca414c3a3175d 0x83404b482b8cea) (w 0x20be1828cae905b 0x26e229bc4850a6d 0x46403148339426 0x21061ab8b32907f))) (q (q (w 0x2fb2421c4b70a29 0x14cc2f4484583b2 0x4ac4918a308a67 0xb641f9484992f6) (w 0x23da1f9c12b1092 0x193433386770b3e 0xeec1da84570c3e 0x8cc18983b70726)) (q (w 0x176c0f988fd0d96 0x2b9419486d50aa6 0x112436985450852 0x237433d43b58e46) (w 0x15b425e86d70bd6 0xd0c36983b50a8e 0x11bc21485450892 0x1c8c20184910daa))))) (q (q (q (q (w 0x124c3ba84950616 0x23f21a1c84915ca 0xb41a1806b15c2 0x4ac57287230eea) (w 0x212424984950616 0xbdc5738ada8687 0x4ac1a182d907e6 0xb6426343439092)) (q (w 0xfce2178cc2876b 0x1c8a22bc0dd023d 0x25ea249c12f076a 0x124e2498a3109aa) (w 0x131e38681330d81 0x177c07280830f35 0x1fc11640838e4a 0x1fe15081230486))) (q (q (w 0x69a072c6410e29 0x2cc3b44243836e 0x187e41484ac8bd7 0x1bda33bc46f12d9) (w 0x48233dc7010ed6 0x3ea020c041008a 0x1af43a740fb8276 0x1c963b787148d7b)) (q (w 0x1a1436d83a703ed 0x1044bd43a78db2 0x31445740418256 0x1b6c26086d08ed3) (w 0x22ec43f83dc8983 0x5642094085810a 0xf7636b86cd0d9e 0xb644e8881d0b0d)))) (q (q (q (w 0x104e02a8017007a 0xdec0fa88e10079 0x3c4027806500c6 0xb642a0482981de) (w 0x12a2424c03d070a 0x1b2c2a6884908de 0x1d7c1d7805507ba 0x61c2a7817287bb)) (q (w 0x44417b85070fc6 0x18a20b9c00300aa 0x5cc424850794c6 0x13c214841307ba) (w 0xebc07780f1008a 0x1114225813d1052 0x2b0c53540458eb6 0x47c16a814d02e7))) (q (q (w 0xebe3ad804f027a 0x5341d781f50cb5 0x11408f831f05aa 0x31c065875b009e) (w 0x2f404d82b50832 0x15400180b5027a 0x4f40c682fe808b 0x13e02a8003016a)) (q (w 0x32620c6c3e1002d 0x15400180b5009e 0xc05a813d01b6 0xe02022c04500aa) (w 0x4f417b814d0b9a 0xc05a80450126 0x4f40b9404f80aa 0x238402a8003016a))))))))) (q (q (q (q (q (q (q (q (w 0x238408c87f3009e 0x4f402280c5009e 0x11602a8003016a 0x1e22027c4ff0f01) (w 0x2d40228c99027a 0x1aea022c0550006 0x239a08cc30906ae 0x2e1a15ac85b0d3e)) (q (w 0x200c17882f307e2 0x22e417842d594be 0xebe21486228703 0x24c21eec14318e9) (w 0x3cc50f4413967a 0x1b8440481cd0db2 0x12640e986db0ebe 0xf740a682f90f46))) (q (q (w 0x104c59e8b2b075a 0x12644b486e0875b 0x5340f7812b0ebe 0x2cac17c82fb0f46) (w 0xeb45d486b5167a 0x52c09c41ef8d9e 0x7600e801e8273 0xeb64b580ed0245)) (q (w 0xac44be865711d5 0x104e248849287bb 0x110a20cc1b513f5 0x124e2d1862312e2) (w 0xd3a27fc9490cf9 0x8e44f1434f893e 0x204428a42398af2 0x5c24946578a12)))) (q (q (q (w 0x196e3a887908927 0x13242bd830d0845 0x19f61c984ac8847 0x1b7a34fc1ad122d) (w 0xf34048427784ee 0xbae175861e8123 0x6ec0ef81d90ce1 0x16c02c85fe8377)) (q (w 0x187e3b786de879b 0x12ba35dcca90959 0xcb454147898862 0x2e42250c4a108e2) (w 0x2c8c54847918436 0x60427447a3829a 0x13ba274c2f305e2 0xb843da44ef8cd6))) (q (q (w 0x1fce054880a8f6b 0xc2a405c4b30e79 0x25ac234811907a2 0x29c11382628233) (w 0xf460548420844f 0x1f921ebc3d70119 0xb0433f465b8cb6 0x2e602a80b88fcb)) (q (w 0x1efa022c0070089 0x63453b47bf80aa 0x20a619e8064831b 0x1b4437080cd0d69) (w 0x7843af8c8e819b 0x11a2424c6db0db2 0x44c0414469873e 0x1d440c48262909f))))) (q (q (q (q (w 0x244c2bf4189844a 0x2146050840f122a 0xbd4160827f0c0d 0x682429ca0d05e6) (w 0xec14841a186a2 0x25d406d403b851e 0x2d74174828e86a3 0x82440f4859841a)) (q (w 0x21c6270884a90d7 0x1bc2251c4a311a1 0x17e45344405880a 0x1e0434e487388de) (w 0x21ee19a844090ef 0x1dc421484df1571 0x8aa3b8cb9b0ac6 0xbd45cd823b066a))) (q (q (w 0x324c3b8422b85e6 0x15843c387f690ff 0x12b423784770d6a 0x1e1e2ed86db1926) (w 0x8aa3fbc46f12cd 0x220e2b18561037a 0x2192442c2a90fdd 0x9406c4865815a)) (q (w 0x222659c849a910f 0x83452880c104b5 0x49e09386c88183 0x1b2605680450011) (w 0x126c364883f01a1 0x2bc40fa85cd0056 0x238417b40d18256 0x2bc217bc12b01a2)))) (q (q (q (w 0x16cc00b45cd90c6 0x47c24a8087049a 0x112c3ad83ad1452 0x126c06a802d00be) (w 0x93202fc0930152 0x23e400b82310b66 0x4a4225844901e2 0x11402580d5023e)) (q (w 0x24c432805f0012 0x2bc42e6814d00aa 0x238417b80d10256 0x2a43cd404581a2) (w 0x16342c389d1010e 0x3fc36a85e7073e 0x384578405f8552 0x121429b805e81a3))) (q (q (w 0x15435a86cf0dbe 0x9243cb86e115e2 0x11457880d105ae 0x344547812b05f6) (w 0x2bc42f780458256 0x4ac0b9405f829a 0x1c8c022c05f008a 0x2b44438ae480bf)) (q (w 0x346022812b00be 0x25ec57280251865 0x344022812b0eb6 0x2b92070c0450e46) (w 0x9439140ff808a 0x1b4207fc04501fe 0x248439141738762 0x336c3704231808a)))))) (q (q (q (q (q (w 0x1b6c22586df0852 0x1c8c06884450eea 0x93602280e115ca 0x25ec09581011885) (w 0xdf42f9800306fe 0x1d6c00280e10dc6 0x406022872301a2 0x40434588ed16b5)) (q (w 0x17cc370824d0dae 0x1d8c22586df0dc6 0x1dd436d875b06fa 0x2b9439180d1088a) (w 0x406154804501c2 0x5ac26e84df0b89 0x34422586df0852 0x109c2be80450e46))) (q (q (w 0x5343ae86d70642 0x4042c682490b12 0x112c36f8429015a 0x34422287750db6) (w 0x1140708ae50e46 0xc840b580228203 0x10a407f8cdb0dae 0x1dd436d844b0dbe)) (q (w 0x384068844515ca 0x1c8c05682d30dc2 0x25ec08082cf029a 0xd3422e40ff808a) (w 0x109c1d9854b0db2 0x1b5466d86d70642 0x2b42fc8b330dc2 0x1d8c22586df0852)))) (q (q (q (w 0x11143ba86db06fa 0x4ac37180ff15ca 0x25ec070875b06fe 0x406022872301a2) (w 0xecc3668a4d05bd 0xc843f1823102e2 0x336c2e286d709be 0x17f437088350b1e)) (q (w 0x404412868b0bea 0x1b6c07f81290126 0x1dd43b1837f06fa 0x112c222875b0dbe) (w 0x2b9406884290dc6 0xc070872312f6 0x23b2068c0450256 0x3c436c81250552))) (q (q (w 0x25ec095804b153a 0x3443c540e195ca 0x12207fc04512f6 0x25ec02586d1173e) (w 0x1b3c106804515ca 0x192024c0d10012 0x12436680af0efe 0x25ac016804b0256)) (q (w 0x3fc3748ae50e46 0x25ec068800901e2 0x1d6c06b4049808a 0x124054808f12d6) (w 0x25ec39180ff091e 0x1b82024c04515ca 0x25ec1ea80ed0b5a 0x124423540ed808a))))) (q (q (q (q (w 0x3b400480f10dc2 0x1144bd80d10092 0x61c3f185508093 0x1dd41a083371716) (w 0x534016806500c6 0x11a404980950616 0x104078835d06b2 0x1b8400484910096)) (q (w 0x1c8c068812b01da 0x1240228ae512f6 0x3ec5fb812481db 0x202436d40fb8096) (w 0x18c1c8877503a6 0x1b64185802d00ca 0x12c1ae83590916 0x2b944bd87230256))) (q (q (w 0xb406940ff808a 0x3f2080c48f12d6 0x23408081230482 0x3fc004808f07aa) (w 0x25ec39180d10256 0x1e342ed804515ca 0x1144bd804901da 0x30b436c404981a2)) (q (w 0xba45ae408d8d9e 0x2a0c5ad40ed8fde 0xc9c36a8391061a 0x3f6024833701a2) (w 0x152c36c8a690ce5 0x336c36b83b30daa 0x1b7c21486e10db6 0x3fe02287230896)))) (q (q (q (w 0x247c177802b1899 0x17242c685fd0552 0x25ec391812b04e6 0x3440a9410195ca) (w 0x5ae02287230896 0x5ac2fc88fb123d 0x109c07f81010d9a 0x112c36f842912f6)) (q (w 0x111457287750dc6 0x1c8c3ad837d06fe 0x74c03640ff808a 0xf413982a905de) (w 0x2bc05480c70d9a 0x12409580ff0196 0x112c36f80fd12f6 0x1c8c3ad837f0dc6))) (q (q (w 0xf2c20f40c7808a 0xfd420d80ec81ff 0x4ac212841f0136 0x1dd4076c09501fe) (w 0x12c391890f0d9a 0x4060228ae512f6 0x74c0b5c1d10d95 0xaa402182ef0cb2)) (q (w 0x206a0b8c03d0242 0x1b2c0bf82ad02ae 0x74c5c5856305de 0x24c06280630066) (w 0x1c8c09586db02e2 0x2b944bd804b0d9e 0x9cc12c814f04ae 0xe44366809b0dbe))))))) (q (q (q (q (q (q (w 0x2e2c0308ae082e3 0xd345ad817680c3 0x374021846303a2 0x18c01580c50242) (w 0x12c391812b00c2 0x21ea021cae512f6 0x158c254852f07de 0x29a443c863f03be)) (q (w 0xac402186cb0db6 0x5c42dd86230dc2 0x2fc36a83910812 0x240808723121e) (w 0xecc21286cf01a2 0x31c20f818d0cd2 0x3b402480fd008a 0x25ec06880090096))) (q (q (w 0x243c36686cf15ca 0x11439180fd018e 0x10c05484248087 0x11439180fd018e) (w 0x1d5a021c0450da2 0x9cc36680af03ba 0x114068854d0da2 0x163c36b805f165a)) (q (w 0x151436d40618dbe 0x186370806100c7 0x1f42bb828b0c7d 0x1b7c2c786d90966) (w 0x1b5436b86e100c2 0x1642030c6cf0092 0x8340aa85770b26 0xc34188890f0d9a)))) (q (q (q (w 0x12cc29385291102 0x31e259834d0a1e 0x1534365839b02e5 0x1b5406386d9008a) (w 0x17c36786d70dbe 0x1a42063c6db0092 0x151436c807d033a 0x1a2076c6d70daa)) (q (w 0x1b2c55b82db1716 0x1f4287819d0a46 0x4ac36c84b3069a 0x2b9402886d50d9e) (w 0x14f432e40fd92f6 0x11243ad88f901fa 0x18407680c7088a 0x1144bd86cf0dae))) (q (q (w 0x18602f80430092 0x1b82063c0a90c59 0xe1429e853b0912 0xbba076c6df06b6) (w 0xc41aa824703a6 0x118c36882a901ba 0x3b436c834d08ba 0x34409584290eb6)) (q (w 0x2b9402586df0dae 0x20a419340ed808a 0x28f41d980ed084a 0x1b5400b80430256) (w 0x31c004804b0092 0x1844bd80d100be 0x117a076c04515ca 0x1b8436a83b308ea))))) (q (q (q (q (w 0x3f4065887481fb 0x194015802d123e 0x1da4090812901ba 0x2b94004804b01da) (w 0x25ec02180d10256 0x31c0248017008a 0x1e0202fc05f00c2 0x186225825d159a)) (q (w 0x1edc51e80d707b5 0x34403080a9011e 0x1c8c2258ae512f6 0x22461f4061808a) (w 0x23c3db84210616 0x18402f40cb8152 0x2ce445740618092 0x25ec391812b0012))) (q (q (w 0x18437980c715ca 0x10c391844b01a2 0x35202fc05f008a 0x18604780a90256) (w 0x1b7c076c17b0f99 0x1b8400b80610896 0x12402288f90d9e 0x112406b406188de)) (q (w 0x143c1f483c481fb 0xe14291846108c6 0x12ec36c8363069a 0x37403780070986) (w 0x14fc0fe41018daa 0x1b343c987130dc2 0xaa409585230fde 0xd241c74171808a)))) (q (q (q (w 0xc340808171070a 0x1b3c36a86df084e 0x112c06e8089010e 0x14406581210252) (w 0x102407e830b00c2 0x2a402180490256 0x2b94047805f0f6e 0x186022897b008a)) (q (w 0x165c0ef81e50349 0x200c2b18a6d036e 0x1b3410685830c7e 0x11bc2eb84df09ae) (w 0x151c36d8c930562 0x1b3c15887cd0dbe 0x18400480330daa 0x23e4370846f01a2))) (q (q (w 0x17c02480170d36 0x114368804512f6 0x22bc06284208067 0xf82044c09507c2) (w 0x4ac057842118c2 0x114030897b0092 0xf406e8884818b 0x12409580890242)) (q (w 0x2402586cf0086 0x2b944bd80d100c2 0x3143668033008a 0x31620380fe8113) (w 0x15043f881f30d95 0xc2c1c280cb8a46 0xd3412480d5018a 0xb436c891f029a)))))) (q (q (q (q (q (w 0x194034854b0056 0x10c0958041007a 0x17c02486d50d9e 0x34403080090096) (w 0xcc0228ae512f6 0x2ce403240338112 0x2402580330126 0x114095897b15ca)) (q (w 0xce030804301a2 0x2b944bd812b0695 0x1b8423780ec807b 0x1b7c4bd844911f2) (w 0xf400b80450896 0x12c02486cf0086 0x25ec06880610012 0xf6022803315ca))) (q (q (w 0x25ec23788f9021d 0x148c29e8c6a8113 0x4ac044838501f6 0x2b944bd804b0d9e) (w 0xe141a680ca8113 0x5c2a580410db2 0x2b944bd804b0daa 0x148c38940c5808a)) (q (w 0x12c02083848197 0x1b2a020cae512f6 0x2704088854f0112 0x1b8406280cb0082) (w 0x1a401580cf123e 0x12c01e82a900ca 0x1b54004830b0dbe 0x112c4bd8ae50d9e)))) (q (q (q (w 0x18401984450892 0x12406880450256 0x114391805f0086 0xb43cc88ae8067) (w 0x20c43f9896b0012 0x4ac079839f08d2 0x2b944bd872301a2 0x492016c033008a)) (q (w 0x4ac077804b002e 0x23c1eb403d8066 0x34400485b701d6 0x1144bd87230066) (w 0x2b94426897a8083 0xcdc4e2841e8087 0xd6c3ad830b00ca 0x53401580430692))) (q (q (w 0xf416982cf0dc2 0xb436a87230256 0x3bc0d68ae50096 0xcc022897b0082) (w 0x25400b803e807b 0xcc0168723007a 0xf6022897b0082 0x10402582dd0065)) (q (w 0x10e0228ae512f6 0x12604982cf023d 0xb4c53488030dc1 0x1b6c00b82290552) (w 0x53401587bd03f2 0x12401e86d9005a 0x1040778ae50096 0xcc022872312f6))))) (q (q (q (q (w 0x324032405f8256 0x17c021814d0056 0x3bc025803d0092 0xcc095802d0082) (w 0x114572897b0e46 0xf61518032805b 0x1b52020c1f9092d 0x1b6404082e30196)) (q (w 0x1b7c02086db11da 0x4ac224844b0eb6 0x53401580ef005a 0x1b841548ae50e46) (w 0x1144bd803305a6 0x1b643e982e28087 0x1b7a02fc58f11da 0x1b6c016805f0ba6))) (q (q (w 0x534391802b0082 0x114095897b15ca 0x17e05789948083 0x1b8418485b50081) (w 0x25401f4041805a 0xb4c39187310b6a 0x4ac06d403f92f6 0x18657287230056)) (q (w 0xc2c19b87691329 0x10c0208061012a 0x53401e82a905a6 0x25ec077804915ca) (w 0x11409580330e46 0x38455987cc80d3 0x22602286db005a 0xbc04485d90dbd)))) (q (q (q (w 0x25408d830b00d2 0x10c020803f00c2 0xf415482d30dc2 0x534003802d15ca) (w 0x1c8c4bd80ef0092 0xbe0958033008a 0x1b8436b84fb0d35 0x1b340e4880902b2)) (q (w 0xcc095833f00be 0x114572897b0e46 0x323a016c391005a 0xc2c1bd822905a6) (w 0xc7c36d8095005a 0x1940e981f90722 0x11c3de86cb0db2 0xbc0ca81a9035a))) (q (q (w 0x3bc024814d0056 0x25ec39180330256 0x2222016c04515ca 0xb400480eb0092) (w 0x1c8c01980d10256 0xb60228ae512f6 0xc2c0a6821f0121 0x2a404780d70056)) (q (w 0x243ad80d301d6 0x2b94016804b00a2 0x114095872312f6 0x962016c03301a2) (w 0x2e6c356402f84e2 0xb42eb87810852 0xf629e860a8067 0x52425281b90bd1)))))))) (q (q (q (q (q (q (q (w 0x27d4326855d0abe 0xc4a01fc599072a 0x171401f83a30bba 0x10bc2e5827504da) (w 0x65c128828e807f 0xba41e686070dce 0xc0a020c26f04d6 0x18ec31e82b70a66)) (q (w 0x8ec5074043850e 0xcac25740438086 0x12045c6857f082a 0x3c0088abc808b) (w 0x12625887fc801f 0x300412d82010ae5 0x1fdc255405f82b2 0x19615682f280c3))) (q (q (w 0x1b5a034c3cf1001 0x1fea044c6d3155e 0x12bc489847d072e 0xe3420e40918956) (w 0x91c2ad86da812b 0x1cd2054c6d10dbe 0xe8c25740af9736 0x3265088852818b)) (q (w 0xb52065c42f1989 0x138401f40cf8562 0x34e1cd865081a3 0x1cbc3a387390e82) (w 0x1b444bd8c2081ab 0x36e318872481af 0x113c4ba853d0f09 0x75427440e18c46)))) (q (q (q (w 0x12e4306866481d7 0x3be0ac86a481db 0x23aa07dc4370c9d 0x8ac2b140eb81d6) (w 0x120425640fd8736 0x43434740ff8726 0x3fc13c860f0203 0x19603280fc821b)) (q (w 0x3f623f82bb1371 0x1c84087c1ff0011 0xf4a088c39f0922 0x14b42c685110962) (w 0x1b7a08fc19b0d46 0x17ac018412184e6 0x193423f867c824b 0x4a615d81490c1e))) (q (q (w 0x1b2a0b8cad10d95 0x24aa0b9c1d31756 0x2e6c4b68b8f086e 0x29220bdc39b02ef) (w 0x494365417f8422 0x66c2968510824b 0x6360de836e830f 0x2f920cdc0b30061)) (q (w 0x1a320d2c60f0cf2 0x2e6c4b6842908de 0x6f616082f28373 0x746180836d1255) (w 0xb436984330731 0x27b40b78b9083bb 0x9bc0f282f482df 0x2c6058862c83e7))))) (q (q (q (q (w 0x7e601e84430c45 0x2020fec6b90c45 0xf2444d408181e2 0x11bc3a2810e8423) (w 0x2e6c4b681b90852 0x1ae4226421f873e 0x10e2115c39f0b46 0x8c61cf85a30d72)) (q (w 0x235a120c88305e5 0x93643a85d30766 0xecc47483770be5 0x9462bb857b0b1a) (w 0x298a12ec5a51139 0x12444c14279898a 0xa1c5b5846a850f 0x744256428b8922))) (q (q (w 0x10ec06241d18742 0xb406886d2818b 0x81c1598bc481a3 0x1b842a38564840f) (w 0xb5e29188728567 0x1b5c41184b30869 0x1ad4237898485b7 0x7845dc84ad0ac2)) (q (w 0x1f3a16ec75f0db6 0x208c25981590412 0x1efa104c19d0dae 0x22e39f85850116) (w 0x15840db83350a69 0xaa40e9828f0ac6 0xfb42ed82fb05fe 0x238216fcb9b095a)))) (q (q (q (w 0xbec17f869d0fb6 0x96c528809b0186 0x8342a686cb02b2 0xb7c35d84290d9e) (w 0x1b6c1068c931736 0x30e28486cf0dae 0xe6c4b6831506d1 0x30a16fc42d0856)) (q (w 0x187a061c54b0a8a 0xf541e842e39926 0x164c294860e85ef 0x15dc1f6884b0c9e) (w 0x13840628155125a 0x8343d88b9b12da 0x1b3c36b86db0dbe 0x30c184c6d90603))) (q (q (w 0x10b4007810a8623 0x16341d984390da6 0x68449685770af6 0x2e6c4b687b10852) (w 0x1b3c36b86db041a 0x30c36c83110217 0xc0608583008623 0x153c36588e51789)) (q (w 0x191c18e431f841a 0xc7636a80270942 0x1b64188831f0d9d 0x9e45e243118186) (w 0x1b3c1068ac50d96 0x30e18880c30db2 0x8345e282db0411 0x1b5216dc54704f3)))))) (q (q (q (q (q (w 0x1dbc23a86d30372 0x2d6c36b84ad02ee 0xc4664986db0a12 0xc7e0dc82df0da5) (w 0x188c37083531142 0xc4436f8b9b0852 0x2d6c36b86db1926 0x151406183118a12)) (q (w 0xc9e3d382fe8643 0x28c02fc05f082d 0x300402c86f901da 0xcae2848159062a) (w 0x1a2c08882f701f1 0x1acc23786d308d2 0x12b43b784290b5e 0x174207cc6df1736))) (q (q (w 0x22c2d1832709a2 0xc8436d8c9301f2 0x74c3c3408b8186 0x1b5426d82d905fa) (w 0x522045c08b05ca 0x16f45c0877b0d46 0x2e3c4b6852509da 0x1b7c37086251736)) (q (w 0x1b4a088c6cf0db6 0x1b5c041801b056a 0x1b2c2a788191752 0x1ad4658868500ae) (w 0x1b6c64986e112d2 0x22c36c80c300aa 0x22e04583530642 0x1b7c17f86f315b5)))) (q (q (q (w 0x20f40488429085e 0x151c25e80830da6 0x1a1215ac05508aa 0x22842c5839d1962) (w 0x1b8415a86d514d2 0xc840458c810d9e 0xebc5cd408b8186 0x1d8215ac0f90187)) (q (w 0xcd40ed81d714ba 0x7dc628848107da 0x1b6c0ce8b9b095a 0x1b6c36782b50dc2) (w 0x12b416b851e83af 0x1b820edc2d90daa 0x1b5426d81db0b82 0x67436d8c9303ae))) (q (q (w 0x210a0ebc6cf0db2 0x2e041c383150cc6 0x1dbc2178bb70122 0x22c36641db971e) (w 0x2184048408b80aa 0xad62428a048123 0x152c36b42d78a4a 0x324c36d86df02ee)) (q (w 0x119a0bbc5db0a12 0xb6617b879712ba 0x198c20584b50af5 0xb7c216864d0ca6) (w 0x1b540bb82d90da6 0x4f435a8bb90906 0x12b41f6846f0852 0x142436d8b9b1926))))) (q (q (q (q (w 0x121c0f0813082ef 0x4c636d8103027e 0x15e45ae823d0b41 0x107c21283b30136) (w 0xc0c3298675061a 0x83409886b50906 0x2e6c25683ed0852 0x2c8416e41318db6)) (q (w 0x153436581311772 0x10c421e843f0da6 0x324c2ed81770d3a 0x1b6c5cd86cf041a) (w 0x4fc28341318a12 0x324c04581310d76 0x22c0a0833a8263 0x5de09886d90602))) (q (q (w 0xc040bb8aa70b5d 0x1b6436d8b9b0852 0x204c08841778262 0x4c436c81770c4a) (w 0x44636d8b9b0852 0x6745e287dd0529 0x4c6106854f0d96 0x136a0bbc1110621)) (q (w 0x1b4c2d78083027a 0x1542ed80cb198a 0x1b6c25e81110116 0x32e36b86df02ee) (w 0x1b841d382d71641 0x1b7c36b84e10196 0x1b6404586cf0db6 0x5dc0eb40cb82ee)))) (q (q (q (w 0x444065854f0d96 0x1cfc5e685848197 0x153c0eb86ca847b 0x1542d5823d097a) (w 0x32e08880cb02ee 0x1e240ebc0830da5 0x4fc3af8163052b 0xb5c56a86b50d3a)) (q (w 0x15436786db0dc2 0x2a0216bc4bd02c7 0x1b3c0b184b10d0e 0x32c16b86e10db6) (w 0x5dc36c81110116 0x1452088c5450197 0x58e2bd83b316a2 0x1b5404182db0d21))) (q (q (w 0xe7430f8bb90da6 0x50409e86850d6a 0x12f436c808b00aa 0x32c2b581110d9e) (w 0x1b5416d83b88107 0xae423b86cb0552 0x1a1409f86b50a92 0x1f1409a846f0b1a)) (q (w 0x1a742d78223060e 0x1542b584030106 0x1b3c36c80cb0116 0x3012041c1110dae) (w 0x1a4209ac141027a 0xa540e6413d84f2 0x75c2c5417780aa 0x1ad442e84850862))))))) (q (q (q (q (w 0x5dc1ce8685027e 0x1b8409a869d027a 0x22c02a86cf0106 0x44425e86d90196) (w 0x1f3a041c0cb0a8e 0x148c4cb408b993e 0x4460d586ca8197 0x1b2a09ac16d0d95)) (q (w 0x6fc0d7413d82ca 0x5b60d486ca82cb 0x1b2a0bbc1ed0d95 0x72c36541a9839e) (w 0x6be40c86ca8357 0x1b2a0e5c1bf0ead 0x2a6436540bb8176 0x75e53986ca839f))) (q (q (w 0x1b2a0f6c2690d95 0x6fc43e42239656 0x9e60df87ca84d3 0x215a14ac7df0d95) (w 0x6fc32f42d7837e 0xb6e37286ca85b3 0x1b2a16ec1bf0c85 0x6fc46042df88f6)) (q (w 0xc060df864485ff 0x1b2a0adc15b0d95 0x6fc402414b8296 0xc1e5c586ca8607) (w 0x20ea010c1bf0041 0x1ee436541bf837e 0xa0e14186ca8623 0x1b2a190c5c30d95)))) (w 0x32797fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,63229100089351),(11,121510666362994),(13,117659959230487),(14,136901748514951),(15,136901748514982),(16,69521204589647310141702191),(19,15705260107),(20,7969898747490334834823),(22,1761313),(23,292764214899187734),(24,126456119214201),(25,1121528264181604376),(29,32989308665867),(30,9335174026811630264434),(31,37783396483986937757491233),(32,19647221541273840300335122),(33,20771621551098106041914146210888089624),(34,15053106165233544855574),(36,128108339191878),(38,75263638950656313262219403),(39,1121528812796190873),(41,606656211150314794087949148298),(42,1581239),(46,128649035210778),(47,3800421130838347210774),(48,9334597485234819104800),(49,1925232),(50,36271944012002433679360032),(51,9335151511563211907259),(52,1121520566727778418),(54,864787894874734625),(60,8855473083357954695207),(62,517972787932651562),(63,544750443698991235197847158899),(64,986401031759044747),(65,106115354779680),(66,1121516168345706647),(68,1035947775424880728),(69,594280736224144970283592638511),(70,1053944571412996122),(72,4612199477169258807328),(74,563012083009732679),(75,481917599077490714),(76,108809485518330779562426408),(79,83568722632727),(84,9150666030035837321248),(87,1080990361251938336),(88,1035946124077326450),(91,1053968764427460658),(92,963876433935130769),(93,6899902023371278147630),(96,4243016879570331901977),(97,1139547602573729824),(98,66528037380128),(99,1035946122064060530),(100,117270416733608749864181792),(101,1058470168655405131),(102,9298023790047559802912),(103,309521281802300121991927521312),(104,4612231016111619366945),(105,508965588677910615),(106,74962256307231160689164375),(107,1116998272919240764),(109,9150666030029461782560),(111,9187347842953120735279),(112,9335174026811562729586),(113,846779546564911218),(114,623996742056138868812214173756),(115,2139948428184489377798),(117,2535583470432674313464720629514272),(118,4206335084793312657414),(119,74962256289207958368608303),(124,5132063718713599124967306482548768),(125,1837535174393954376),(126,34155585822805895554670621),(127,8389238816),(128,1837537372544434201),(133,5050914273258769705557290054508576),(134,37781330196416114651824153),(135,8634067138824708964486),(136,129205167022126),(137,1017931725836279922),(138,7674696811760307019912),(140,581898015048859899945064489075),(141,121508719665298),(142,1035858704312188975),(143,6567603902873365602349),(144,136343804387383),(146,1035946124077113390),(147,9298276037809067155484),(148,207995689663048422859649318941),(150,16980582641),(151,10470228001),(152,626467483462038907913492717623),(154,100616522227758),(155,10201079841),(156,102816081780769),(158,92919940833326),(162,66195588399807584363438178),(163,864793943195303969),(164,222104838832168),(165,102814068359201),(169,1117024664419754118),(170,544992186337779753),(173,986391134677852206),(174,8080516178031825715357),(175,16322417233370934451429382),(176,252556090431459955862663413800),(177,66194370739048437453832234),(178,128654337196079),(179,1121499123834757255),(181,96768433111086),(182,102815813951534),(183,626472924034042071605270929523),(184,96768163692587),(185,93461777072167),(186,8892371075658583056529),(187,97318121644078),(189,4575337527964401983520),(190,56631425966121),(191,2332732137901609417499431710023690),(195,563008783870550061),(196,103366643867762),(197,12952387617),(198,37480722275687667914407976),(199,139102583791803),(205,1035946124077359225),(208,58830449238027),(210,307045703955143704664357568552),(212,11476983854),(213,11879669806),(215,1859630),(220,8670956121167034720288),(221,37480722140570882396266543),(222,562985690770808864),(223,9335106449725260709935),(229,569508639874070957905364803631),(230,138553095487520),(231,765704855117422638),(232,307045703918259249556864213024),(235,824256598612434990),(237,309521584033727994707084394528),(238,544997682218278945),(240,131951059410991),(243,1080969473349353504),(244,119857236893723),(245,124258908258418),(246,968374537145081902),(247,136902151102522),(248,106115489931409),(249,508942495712092192),(251,1135039054674198608),(252,9335174026811630346354),(253,7121258461302025510959),(254,1139547609620996210),(255,1053963273782313099),(259,4612203991212367454255),(260,579425456195496312895284109359),(264,9187514497032605311176),(266,36272091640008663909163026),(269,100617462005907),(270,100617462112370),(271,8080642258476668428320),(272,132503701987442),(273,106115489931310),(274,102816619585650),(275,100615582802034),(276,8117432186925086769185),(277,9335174030110098120818),(278,819754100241612915),(279,837768498751094899),(280,9335174024062784168050),(282,2535598340524442603861469882122289),(284,75259875432023019672190998),(286,76473745587089785239273586),(288,36271944012010680419221536),(289,10994750418568285085706),(291,136352328237113),(293,134700644655253),(294,75264118746180302953930850),(296,626470204061646435667772457010),(302,136903493099634),(308,1035928531555909679),(315,136343267500057),(316,69520097640894296629338159),(318,292759817054060569),(320,76472675203001115532853273),(321,9334894775041994407982),(322,68727060783136),(323,1139540462795235485),(325,76472638633810630164701226),(326,4612203994514123972699),(329,702611573675876394),(330,6936818045460759494702),(345,138554170466413),(346,68726724976669),(348,9334899244551123501081),(354,2535598340221989594370845293576240),(355,37478951172067865624117276),(362,309521281802300121991927529504),(363,1035925232282550319),(364,126455045496879),(365,869298092914122798),(366,8633846428353745231919),(367,869297542956982318),(368,9150666030035837517881),(369,136355548684320),(371,990912328303599755),(373,34155548983360943664037937),(379,986407080079597715),(383,1053945679448522799),(384,1053962721878499375),(385,8633923006042634862639),(387,98967925956654),(388,614090803668837650773112709152),(391,36271648796553706417479720),(392,9298276008673820950574),(393,66526628208720),(395,5906292743),(396,145657968840508864789447987494046799118346),(398,4746623621454148534369579375919176),(399,4766908509053904846803791097045024),(400,100616522113070),(402,995364245246730300),(403,842267148361449518),(405,71028598223926864126599215),(412,9150553451042148909206),(417,139104395960353),(418,5111761502069724527681246530519088),(419,563012083009462301),(423,76170960698353014797861020),(424,9187397371002539376776),(425,138554573013024),(431,9298276032308757536824),(432,1053962723422060682),(435,58830449418317),(441,1117024663345758240),(444,923349534779777160),(448,15089999637985720860704),(449,102816619323506),(463,120410953375858),(466,1017933924591100018),(469,9187464955233519591538),(471,139104931954777),(472,9150666050919712956463),(474,139101174210593),(475,128657490935890),(481,563008783401017429),(483,102158438020457321854566470),(486,26105733138),(492,120410684416114),(494,309519770349661499355042267168),(495,963886882650996851),(497,1139544862251368509),(498,139102986346675),(505,544997684231725112),(507,297139765567851497672801648684),(509,1053962721878532243),(510,9298023770806375309376),(511,1117024657037000736),(512,517963990765748250),(513,16980516984),(514,8855274924974552252467),(520,126449743487058),(521,139103053766689),(524,32038784983802034270830602),(529,534855082268629758326092873778),(544,36271058496239748084465688),(545,136903762043084),(547,68725315903568),(552,1139547611030405288),(553,9335174029561080111218),(555,6936696433976766726171),(556,517970588104056854),(562,7969961829223347151000),(564,990912328974418034),(568,213311497658440),(569,9335174026812032729202),(572,986394433817034909),(575,224306613780509),(579,37480131907821365445066780),(585,9335174030110031011954),(588,9335174029558597247157),(590,1116998272918356000),(592,1747455485533708377),(593,4243161013453393764378),(595,1080990362795712600),(607,15436898419),(608,9150666030035836985376),(611,1035933477881298977),(617,544997684231462937),(618,139101174177937),(620,4464630041924447559767),(627,9335174019114646208626),(631,15053047625036465766440),(632,950359589014364275),(633,108807751488354105707266086),(634,34456525915544702910005271),(635,34456636623030742931537938),(637,1139531115805499549),(638,1139540460647653546),(639,71031328720404924974973062),(640,76171477202673030388752416),(642,70730646814484620961644594),(646,33853797224871843798065196),(653,15906463915),(655,59380809293866),(661,544997684231815243),(664,4132543599405718667321),(668,72544035543909312361971776),(673,1139544862251368636),(690,131957099831405),(692,1139531116678127770),(693,139104932995265),(695,69521278273011672465014826),(696,68727060299805),(703,224306345467980),(704,134704335839346),(706,1139547610090717298),(714,20771540473459218341595872759017537576),(718,1012672735236750103585097056288),(721,139104933027954),(723,824256599686324359),(724,139104664330354),(725,9335133493863415980146),(727,16644243545),(731,842271545871089778),(736,4612194984015260246063),(743,8080637785666051260531),(746,136905574121561),(751,1017933926738837618),(753,2535600816102105108162437013962792),(754,1139547609016713330),(758,1139531114798792861),(760,136903694540914),(767,213856219643910),(768,563016481592983602),(769,842266599142613106),(770,7584153648),(771,213308745809960),(772,34456525915544702910005266),(773,1139547610761887858),(774,224851335921670),(775,224853617901608),(776,1058466323049701515),(780,216057524879400),(781,218256548134952),(782,220455571390504),(784,3187043),(785,139104932790386),(786,138554573144168),(787,508942495175229478),(788,1925166),(789,3186987),(791,164378196393990),(792,131954280898624),(793,3186995),(794,213310893555784),(795,168776242905094),(796,623996742056138889702935494706),(799,68727262109756),(800,623994323982949520452337795132),(804,9150666053128802877545),(805,3318099),(806,222656742391880),(807,224306009833544),(811,69520318695538267999698986),(812,508942496047759407),(813,842273747042017394),(814,9335169523761758765171),(816,292766415130460189),(822,1139534964968824946),(823,124259646742642),(824,37480832969660159670714408),(827,14831984672),(829,72542633564303475236790304),(831,36573880323514957748928556),(832,9298276025714171052064),(833,70730241085215083955568755),(836,7583907910),(838,8670960626972531286130),(840,1974318),(841,105565331071033),(842,4612194984014522097711),(843,131954280636463),(844,277330306866150151540777033775),(847,8670811988390598467730),(848,508966136890007599),(849,563013732276854829),(851,100616656707630),(852,262461424392744853085664690216),(853,136349642924089),(855,9150553435097082110009),(856,136349643120727),(859,986407080079966322),(861,138548934737952),(862,1135043459901522009),(863,614088990132480248437309055066),(878,6936818041062712983666),(883,117268202845092329975832614),(884,995413728706117746),(892,391845606865551379),(893,968391028141899890),(895,1139527816330846322),(897,37782879758955350617096239),(898,3948067134974747607087),(899,869297544567668850),(900,563016479982411856),(908,8338910223695779127410),(909,4612194975767178207264),(910,76171477238713925323776114),(911,986399381619105906),(913,12886147105),(916,1017933926738862194),(918,1121520564580032626),(923,8634062633022300176498),(927,1139547610090455154),(930,986407080079450226),(933,1099002568590942322),(934,9298239943588489093232),(936,102816619225202),(937,1099002566443196530),(938,102816619479154),(940,1139547610761625714),(941,119311441690777),(942,544999334170386520),(943,16107307089),(944,3099395317540793450536),(946,463901001410535466),(947,9335169523759611019379),(949,508942495779250208),(950,76473708756678421285077107),(951,66526292607008),(952,508950742720446496),(953,139104932921458),(954,132505379938449),(955,544971292731129894),(956,1121511768487010418),(957,563016481123033141),(958,2535600816404521170138761018073132),(961,986406527370879090),(962,9335174027361318928498),(964,47834124779545),(967,707150362641645626),(968,837770147146129523),(970,1139531116342493384),(973,986406526230118514),(974,1139516821147631770),(975,1062978718233084019),(976,864753254016565286),(977,1139513522344247464),(978,1139547609687883890),(979,9335174029561080193138),(980,1121520564311597170),(981,76171514195260711783161971),(982,562985690770702365),(983,544997684231585830),(984,128650578813027),(985,6936818044912748806259),(986,623996742055949712130306867288),(989,102816619372691),(992,1918659564040838266886),(993,32340684347767820887670790),(994,66528238559257),(995,138555109056627),(996,9150639008432972570679),(999,463924642386993199),(1000,68727262248989),(1002,544971292731113504),(1003,4464621016580431929376),(1004,851282596436689011),(1008,851280397144834163),(1010,2535600813684069037527286506037300),(1011,76473745587107379573063794),(1012,76473745654662473360932978),(1013,1103481976277581939),(1014,1040434330542088306),(1018,517972787932512298),(1020,1121528813870030962),(1023,1139544860908855483),(1025,563012083009683516),(1027,8670956105778502656114),(1028,563012083009585200),(1029,8855491060922825105507),(1030,986407080079573106),(1031,1103484175300837491),(1032,8634112159971199967296),(1033,16711876713),(1034,292766964819165209),(1035,12953321521),(1038,1135043461982617789),(1039,517973337956999210),(1040,8486484121854327742506),(1043,4464630041924447559718),(1045,120897157294488381219569714),(1046,4243233054552609906714),(1047,136354006147224),(1048,120410617782426),(1049,123616834312522906133069849),(1050,563016481593032760),(1051,68725584314442),(1052,562985691307573277),(1054,15435751495),(1056,8670960626971792859293),(1058,19940691821694616254324426744403427366),(1059,5792966772361025167496),(1060,1135039063197351983),(1061,7584186472),(1063,8338914727844826472562),(1064,3431495265910937542679),(1066,14831779872),(1068,34759015656392788417978390),(1069,56630755123222),(1070,68725382578205),(1071,100616656593031),(1072,68725584363552),(1073,106115422724249),(1075,139101174210713),(1076,47833453879321),(1077,307043890308155370335036063782),(1078,118761685926023),(1079,50583440990233),(1080,66528037666919),(1083,136904768675864),(1084,62129655259183),(1087,1080926037338357792),(1088,544997684231815238),(1096,1058466873409683661),(1103,986403780672577675),(1104,68725584298016),(1107,62129319895114),(1110,35737819283481),(1116,1842040971433844776),(1118,127005875183751),(1122,1139540462862344379),(1123,9150666042128452419616),(1129,1139544860908806301),(1133,56630755123282),(1139,563012083009781840),(1141,562985691509030944),(1142,4612231017211802509372),(1146,7584055384),(1148,139103053611165),(1150,132503232192657),(1151,563016481593196636),(1159,972895730301067417),(1165,106114953126033),(1166,986394433816969373),(1167,139100905865373),(1170,132504104444049),(1171,12175328519692197920838),(1174,58830449516621),(1178,4612231017211802509404),(1182,1139516821147566234),(1189,118207768879242),(1198,134704335314994),(1199,981890282352779328),(1200,131957100691503),(1201,486447590205251631),(1204,68724845707293),(1206,7584055328),(1210,136903761952921),(1212,136905372664009),(1213,12886179873),(1214,562985691509096480),(1220,1139547609687875765),(1225,990912328639144093),(1232,98410049232934),(1238,819738705199775883),(1240,986399382491603098),(1241,76473708738656327737770163),(1244,1842034374364004401),(1251,309521281802277595749064212552),(1258,106114214731921),(1263,136905574113449),(1265,517963990832963606),(1266,517963990832963654),(1270,139104932790453),(1271,12953550897),(1275,1121515062055010352),(1278,6973711533054328791094),(1286,563016478237302816),(1288,1747432393037717551),(1290,1819489987075645487),(1291,102816485294234),(1293,106114751733806),(1303,103366643761299),(1304,10470162465),(1313,151044402599570505968350543878),(1319,164380478373928),(1320,517946396499173414),(1321,4169256924873861890073),(1322,563016481593163832),(1326,562982392705753130),(1327,563013732679901244),(1329,1179695),(1332,16913219677),(1334,562985691509047338),(1338,1139531116342124698),(1340,9335151508261589835914),(1344,1892398),(1345,58829979648070),(1348,9298276037809067196448),(1351,106115422920864),(1354,138554572505120),(1355,7969961829223346929810),(1357,1121530463741853863),(1360,1139531114798727325),(1361,139101174456496),(1374,517972787932479526),(1377,106114617516192),(1379,136353804386393),(1382,1049465171511795922),(1389,132504104632497),(1393,75263159357832243644145800),(1394,12886081569),(1398,517972787999858726),(1406,1135033558256771143),(1411,134148002750567),(1417,819740354534367366),(1422,118209782366361),(1425,102816619585704),(1433,990912328102273181),(1437,7674656279363862077585),(1438,12953559227),(1445,1139516821147631786),(1447,118209782145048),(1453,1892458),(1457,1139544861982597307),(1465,508942496047685664),(1467,4280162589091381600311),(1472,222659493994568),(1474,90068884532268669761585190),(1478,224308761436232),(1479,8120770592),(1480,837770148085809267),(1485,7584022560),(1486,4612203994514123972650),(1491,106114684526745),(1496,7674750854955835531409),(1501,4612194960923368480800),(1502,2103176550423162380330),(1504,544965794837422121),(1506,481918149437308975),(1507,2515315931222764106895402796941352),(1518,100615582834826),(1521,9335174029561348661427),(1524,544997684231667760),(1525,136904701452441),(1532,4464404830053214715921),(1536,463924643527843887),(1541,9335137985368885264541),(1542,4243233078744013266991),(1546,1080899648455303200),(1547,544971293066715168),(1548,824242854582960266),(1552,1116992767508578336),(1553,1116998272918454304),(1558,481918149437284378),(1564,1139513522344231066),(1565,4612104892779514535976),(1568,1121528812863652044),(1570,6678442016945168629896),(1575,4464621008333423632416),(1576,68727060914224),(1579,468430991934283823),(1580,544992735355478071),(1583,103916399558813),(1585,130299711725615),(1586,4243192539750297198647),(1588,124259109585010),(1596,4243233079294842822703),(1598,6862706766005708185647),(1599,106114952986769),(1603,9335151511563211907253),(1605,106114953125935),(1607,1134969235685638192),(1609,1966161),(1615,1080990361923018823),(1624,106113610784913),(1625,1117024659184517152),(1627,10201727009),(1633,544997684231733304),(1646,14563549216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569485 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2a19bc6dd0d95 0x4e436541ef83de 0x5be0b786ca8273 0x1b4a19dcac30d95) (w 0x344370433f805a 0xb4077818a8683 0x2dda077c0830dae 0x1514077434b8f8e)) (q (w 0x298c26a869c81df 0x1b5c0ac86cf0182 0x12c458384ca8183 0x56406085a308e6) (w 0x20c36b80550316 0x10a060c6db01de 0x1394271860d171a 0x315c02d8a510df2))) (q (q (w 0x111c01c818b02b2 0x20f464988a710d2 0xcfc2dd86d705ca 0x18a2021c6e10db6) (w 0x1b3c06080430656 0x3bc041833f0dae 0x205c38240438a8a 0x16ac11e40c18316)) (q (w 0x30436c40ef80aa 0x4ac36786d70086 0xeec11c40438106 0x62e2a580428183) (w 0x3a211cca810085 0x186c1df8615006a 0x1f1c10386a30c02 0x67422a828b0dc2)))) (q (q (q (w 0xa2e35a80dd0dbe 0xa2c36a83b50695 0x2f145e081050d6a 0x1b7c36c820d105a) (w 0xed40414105867e 0x424083808c8517 0xc4c2a38c92811b 0xcfc14586b5011a)) (q (w 0x8e40c586df0086 0x8045e2408d8106 0x1b6a083c2b7023e 0x1b84083877d0a8e) (w 0x1b7c36c84c3011a 0x8e4367818b020a 0x4c2046c0430106 0x113c09741058826))) (q (q (w 0x258c2918785050e 0x41407786230962 0x1b6436780430ad6 0x32c442441058106) (w 0xacc15a86b50a8e 0x1b3c09581050dc2 0x234041818b0472 0x219c04f41058086)) (q (w 0x83441680c103d2 0xa4a04fc6d5067e 0x148c3ac83b50552 0x27c07784b112c6) (w 0x1b3c36c819d0ad6 0x234041818b0472 0x147a041c1050daa 0x41436a80830566))))) (q (q (q (q (w 0x1b3c0c586d9033a 0x12da021c2390086 0x5240c386a30f8e 0x198c5ad85250ef6) (w 0xfc27584ed1702 0x1b8436d84c311ea 0xfe19f86df085e 0x10e02a80430d99)) (q (w 0x19340f1823f0291 0x7cc2e38c1703a2 0xcfc21b843b05ea 0x10c36883f31986) (w 0x91c2ed86db09c2 0x10c36f86d7049e 0xbc2041c5450a12 0x1b3c37082b10682))) (q (q (w 0x20c03180430da2 0x93c36f86d7048e 0xaac0d240838086 0x1f5417881e503c6) (w 0x1be4020408d84e6 0x174c4ae8acc813f 0x8c400b40c18bae 0x37423540ef83f2)) (q (w 0x1be40518a42820b 0x1062083c15904b6 0x42637e8765006e 0x8341568107178d) (w 0x7cc3b5823b0212 0x1e92083c1df16e6 0x47e5b982a909ce 0x10a442880c10da5)))) (q (q (q (w 0x5645cd896d04b6 0x1c343888631041a 0x157a097c0430dee 0xcc26f8563031a) (w 0xce11d81df0bb6 0x1dac01981070da5 0x16ec5298b7303e6 0x302019c12f0bb6)) (q (w 0x28c2ff40c18896 0x1ab406086d30df2 0x96c373805904e2 0x1c0403c840514a2) (w 0xce127812f0066 0x10c37b832b0e19 0xaa429e8758820f 0x1cd208fcb73023e))) (q (q (w 0x41c08f808b8116 0x11cc25880ef0da6 0x18a4284824f0066 0x31f436b40338106) (w 0x69c039862e823f 0x96401b800d036a 0x5643b28a5104aa 0xaac0a88bc6801b)) (q (w 0x1bf410682ad14a2 0x4be0ef8659001a 0x4c61478197178d 0x19620c5c0430da1) (w 0x229a006c1df001a 0x1d940ca88790196 0x4c2065c1df097e 0x4bc174826f04d6)))))) (q (q (q (q (q (w 0x142406586fd041a 0xcfc2ed80830b76 0x1e404f8a508197 0x93c0c580cb0e02) (w 0x1e6019833f0c52 0x23e204fcc01067d 0x148c311860b089e 0x27c2638879026e)) (q (w 0x12c419f81070086 0x22c041824f08e6 0xcfc03c84730962 0x20c12786290066) (w 0x7cc13581088067 0x1c0433d81df16e6 0x1b8203cc0430dee 0xcc284818b07ba))) (q (q (w 0x2eec37040838d9e 0xcc045c18b0db6 0x1e6284808300f2 0x56437c80410315) (w 0xcfc36b86cf023e 0x2e6a020c62900f2 0x142439d8749063e 0x114369407988aa)) (q (w 0x1b6c4dc871b0372 0x60413586a904a6 0x1e415888eb12fa 0x10401983530a12) (w 0x1b3a022c6cf0316 0xce01980450116 0x10436b832b0d9d 0xce3148033067e)))) (q (q (q (w 0x3102020c07304b1 0xca022c97504ba 0x84418540338a8a 0x185a03cc44312f2) (w 0x28405180e90002 0xee12b82910076 0x20e36f842f0151 0x96a019c54b0065)) (q (w 0x249a045c0a302ae 0x27e32a864f065a 0x1b62065c0330611 0x32e06580330216) (w 0xea074c44b05ed 0x1b6c15882c505da 0x31942c785970da2 0xcfc10684b30aee))) (q (q (w 0x1b842098250820f 0x40c63286d5020e 0x1b3c4bd84b3041a 0x32c19f86d90dae) (w 0x1cca065c0330086 0x41e39e874102f6 0xc62084c80b0e69 0x15dc1f583c1006e)) (q (w 0x149c294807d0af6 0x1c3a085c34d0a1e 0x1c5c388870b051a 0x83c415411f8e1a) (w 0x32a097c7c30c3a 0xcd45c641319502 0x55e02184c0826f 0x62c26181df00c9))))) (q (q (q (q (w 0x32c09881570b76 0x19636d86cf049e 0x48c1fc808f07bd 0x1f02047c49114ea) (w 0xaac15680a102a2 0x2f1401a88590c4e 0x22c36c819d105a 0x1b6c19f8033041a)) (q (w 0x194098818b0d9e 0x1cfc5f1823c806b 0x19601a8033049e 0x318c3ac408b835e) (w 0xfda065cb730552 0x1dac5b9826b0582 0x12aa091cc4f03be 0xe841378c3b138e))) (q (q (w 0x20243b58b730746 0x4c62928c4f03be 0x1dca0abc3a10bc5 0x247c3d288f909f2) (w 0x2320bdc5a313be 0x1b4436b86df09c2 0x10c01a85db0d9e 0xfc433f408d8db6)) (q (w 0x1b7c12383f28303 0x65e19f818d8dae 0x1b6c0468043049e 0x65e0cb86da811b) (w 0x324c17580f90639 0x31421b82ab05ea 0x2a461082470dbe 0xcc36880830db2)))) (q (q (q (w 0x23426180430d9e 0x232054c035049e 0x2a436d40f99502 0xfc42aa83128153) (w 0x19d425b859f12c6 0xab4303861d0c42 0x196427685c90556 0x1b7c1238c59085e)) (q (w 0x3e419f824f0da2 0x130c02185db0d9e 0x2a436c8035011a 0x22c046c6db0066) (w 0x1b4406586da8117 0x1c441d788f48153 0x6ec5de82ee8197 0xaa45e282030196))) (q (q (w 0xdac305875908de 0x67428a89630a46 0x194258808b0db2 0xcc02185db011a) (w 0x1b82032c6cf006a 0x1b3c368812112fa 0x65a045c04300ca 0xfc021808b049e)) (q (w 0xfe04580650d9e 0x12ba045c0650dc1 0x11d42408559013e 0x8d44dc80cf08fa) (w 0x1b6c47585bb0e36 0xfc01a82f104d6 0x62c367808b0562 0x8d4101803a8117))))))) (q (q (q (q (q (q (w 0x129423a880905da 0xac409985251006 0x1b6437086db067e 0x1b3c032803f0b76) (w 0x22c0c58033006a 0x1b6c06786d8806b 0x1a4401a403b8dc2 0x176c2a38208807f)) (q (w 0xcc01a86d90d9e 0x2ec42d74065807e 0x1bfc0308c0b0eea 0x1ad415481d300ca) (w 0x198417882f50d0a 0x93c123818b17f2 0xd401f86cf0dbe 0x41401340658086))) (q (q (w 0xaa42898c2d0692 0x16342f985f70a46 0xcfc1a1842f0b92 0x1b7c127824700ca) (w 0xfc36c86cf033a 0x9e0198043006a 0x196508820b0799 0x22e0cc81d50ec9)) (q (w 0xd2046c22b0925 0x1412013c027025a 0x13d201ac71507fa 0x95412c82bd03b2) (w 0x19204fc2f105ea 0x1b843818a6d14ba 0x62c367803f033a 0x9e01980270db2)))) (q (q (q (w 0x5442e581830391 0xcbc1e3403384ea 0x75450a850d0c96 0x19645c84ee807f) (w 0x3aa065c14f1721 0x14b43b040cf8562 0x3e601386cc81d7 0xe6c082c1df0ee1)) (q (w 0x486314818b0db6 0xb8c54081250da5 0x20cc32741258dbe 0x24b412683290882) (w 0x1b6436d86d70f62 0xfb421484090b76 0x2e6c25687711502 0x1b3c09286db0736))) (q (q (w 0x4ce09080f90316 0x1b5c41e80cb1579 0x2e6c21489ed02de 0x1b6436d81330da6) (w 0x32e07c8121024a 0x2e6c0fb859d026d 0x1b6c0f286e10736 0x1b84158896d05e6)) (q (w 0x1b6c36c86cf0196 0xe6c08281210316 0x1b52065c18b0db6 0x243c406830d1506) (w 0x10a421f85af169e 0x1b4c36f839b1736 0x32c07c86df0ede 0x1b6c1cd81210db2))))) (q (q (q (q (w 0x1b6c061803a81f3 0x1b3c36880f90b76 0xee06581210086 0x5aa065c1df13ed) (w 0xc1c19086290362 0x2ac0128c450006 0xec409580270d9a 0x25ec5728c9302a6)) (q (w 0xec01386cd0e46 0x3e602186df0da2 0x58413d82ab05dd 0x6742b1852909da) (w 0x1b6454081df10f2 0x1b7c0138c930a96 0x130c02186d10d9e 0x216a07cc6db01f2))) (q (q (w 0x137c04d880f0baa 0x132413382610f22 0x1b6455e84b3029e 0xcfc36b83150c52) (w 0x9c01d86cd01f2 0x2ac09a8266820b 0x114c02682668243 0x9c36687a70c46)) (q (w 0x29b41838170824b 0x2a6c1308201043a 0x1b841588a5f0b1a 0x4843678009024a) (w 0x1b3431486d90e46 0x89c021803b004e 0x10c391818b020a 0x3e4013803b0d9a)))) (q (q (q (w 0xd74078846c820b 0x116420b86d50766 0x1b340e580090136 0x1b5c18a897b004e) (w 0x9e2092c33f0086 0x2ac012885f188a 0x4ce01386cd0256 0x3c437087d9011d)) (q (w 0x2af436a8b9d029e 0x26c36c8459033a 0x4ac0e58009024a 0x1c8c367897b005a) (w 0x1b5c18a80270d9a 0x211a078c33f0086 0x3c43c880a705b2 0x10c391897b0266))) (q (q (w 0x1b2078c0270d9a 0xea036c2d905ae 0x1b52078c10501e2 0xa4406e845b08da) (w 0xecc31186e10562 0x80442d84170852 0xc5413382610136 0x1482092c349067e)) (q (w 0x67425886d918c6 0x1b3c3d084cf032a 0x4ce19f8043062a 0xecc2eb804903d5) (w 0x26c42d84170852 0x492024c31504ca 0x229c1a48133029e 0x1b5c08280f10316)))))) (q (q (q (q (q (w 0xec366833f0d9e 0x2b92078c0f9004e 0x49601d81058086 0x49436d8a8101e1) (w 0x4942a580f08267 0x115c04b41378db6 0x24c00482010096 0x1f645c882610f22)) (q (w 0x1b640ce87a1029e 0x3c409588bd026e 0x1c8c367897b024a 0x1b6c09980270d9a) (w 0x1b52025c0430076 0x97418580810b82 0x99c053800917d6 0x1b6445e81330d9e))) (q (q (w 0x12c0bd86e1026e 0x49436d80f112f6 0x3e401386cd0e46 0x1e8201dc03b0086) (w 0x1b640ce803b029e 0x1b6c09986cf026e 0x169c0a6403b8086 0x2ac6228005045e)) (q (w 0xc401386cd004a 0x12e36f80270d9a 0x1dd43b786fb0da5 0x12c035803b0722) (w 0x940558c4511fa 0x1b3436f803b0062 0x151c01d404b804e 0x602025c04b00d7)))) (q (q (q (w 0x172c0ea82ab0726 0xbc425784ab0b92 0x24e34886df05ea 0x1b3c01d86d70b5e) (w 0x10c368804b0d56 0x1b5a025c03b0a8e 0x1aac367803b0126 0x4ec02185af0da2)) (q (w 0x12e01d85470096 0x298c049c6910075 0xe4c07d404b8096 0x2e3c23f84ad0956) (w 0x9ec13f81d50c1e 0xabc36f82f105e6 0x1ad402186cf0da2 0x2025c0930096))) (q (q (w 0x1d4052861300b2 0xcfc013885b11b6 0x1b7c018842f0016 0x12c19f80270d9a) (w 0x1c8c05f86d70126 0x603580430096 0x112c027802104cd 0x86096803a8017)) (q (w 0x2e34e8b4f0015 0x23ac4be81d50219 0x12c01086e08097 0x10c36886cf04fa) (w 0x9c36680930016 0x5fa005c03b0002 0x2f1455e804b8342 0x151436c87b1040e))))) (q (q (q (q (w 0x1b8415888eb03aa 0x1b44367803b0042 0x441e80930086 0x13e00586d30dae) (w 0x1332010c0210001 0x3fc0e0842b0a62 0x23ac067809112fa 0x24c02780210dc2)) (q (w 0x1b3c01d8553004e 0x1b4c41e86d70da2 0x402005c00b0086 0x151c005402181fe) (w 0x151401d400b8076 0x61c0258bc4809f 0x1b643d88abd040e 0x4b437082b1009e))) (q (q (w 0x1b5c36886cf0076 0x2c19f8043107a 0xec2a380930002 0x1ae1a187e88097) (w 0x1d63fc81750299 0x2447e80190229 0xe943d480490452 0x1b3419f8081091e)) (q (w 0x25ec0288305004e 0x10c082803b0752 0x18fc1e182148033 0x80403b80190daa) (w 0x12f46168bc501ba 0x1b44158804f0db2 0x1b8403a86d70d22 0x11412e830500d6)))) (q (q (q (w 0x41402587230d9e 0x16ec005833f0d9a 0xec01380430002 0x2e13d81ba8003) (w 0x2a8a00cc2890001 0x150a013c0010356 0x2d2c517803b8fd6 0x10e00082cd004e)) (q (w 0x17b424883e50ed9 0x19c2024c00105a6 0xafc28a836b0576 0x4240aa881f182e) (w 0x1cd43a386c50e7a 0xe3429c404b8de2 0x13e38a88110cae 0x207c29186770cb9))) (q (q (w 0x1ae07e896c80a3 0x1b043ea8c17171e 0x15a402886ed0e72 0x252c3ad802880a3) (w 0x1e54237848d1966 0x148c1a483b30cba 0x12cc40f85150aea 0x16c412586d7032a)) (q (w 0x150c3b680090b1a 0x12c028829b01ea 0x42ed81950092 0x12604186d28053) (w 0x41c0ca804f0052 0x146c4d940298bb6 0x13ec2f6849114ea 0x12e00080f305a6)))))))) (q (q (q (q (q (q (q (w 0xa2027c06b0fa9 0x40b686290086 0xa4025897a8053 0x57a014c6290086) (w 0xbc460b81e504f6 0x13f43d982a905e6 0x212c00085230a52 0x13844138881002a)) (q (w 0x13c60b40158966 0x31400a86ed0d82 0x560008aa10dbe 0x18415f84370251) (w 0x42460b8155171e 0x1cd43a386c505c2 0x41c36880150de2 0x4550897b0bb6))) (q (q (w 0x5631480430052 0x144c23783491665 0x1ce439d852511fe 0x80431c81630966) (w 0xa600080f308f2 0x13e39c8b9d0e9d 0x1d0c32487c914a9 0x1452028c6ef0e82)) (q (w 0x1cea035c4b30a56 0x1ae03580758ae2 0x4244b483890a29 0x1d1a035c06b0e92) (w 0x52c518404f809e 0x49c027806b00ef 0x40ca86d90052 0x1c340f98c3a8053)))) (q (q (q (w 0x2e7449a88ed0dda 0x15d2040c0c50dc2 0xecc04081090e9a 0x1ac09380f306c2) (w 0x2060008051009e 0xcfc36b84d90db5 0xa4028804f0102 0xa6000819502da)) (q (w 0x1812040c91d0001 0x1d4270882702e6 0x1de03b800080eb 0x8143e8843701d5) (w 0x3fc5c7885d02aa 0x1d2408486390e9a 0x1d603a86f10e6a 0x20409380771512))) (q (q (w 0x18a400a80290db2 0x190460b86f48107 0xb0c370409391da 0xa8c07981270da2) (w 0x14401480930552 0x136436b40298002 0x1b7c0288029067e 0x18a400a80830db6)) (q (w 0xb34111814c802b 0xd82014c0010932 0x285c15380bb09e2 0x7bc00a40838002) (w 0x2e7437040978032 0x2052c6db0dae 0xb2400040a78432 0x2fe16880008177))))) (q (q (q (q (w 0x2067c2cf0001 0x44400040eb835a 0x3e62db800081e3 0x207bc0f70001) (w 0x3cc00040f581ea 0x3ee14e800081e7 0x207ec2990001 0xa7c00041058596)) (q (w 0x45615180008223 0x2092c2a50001 0xb4c00041298542 0x4de15380008267) (w 0x84a09dc019042d 0x640d1415f8032 0x58e112800082c3 0x20b6c16d0001))) (q (q (w 0xa5c000416f859a 0x5ce14d800082e3 0x20bac0190f1d 0x1c7c000417f8f76) (w 0x60e4c480008303 0x20c3c9fd0001 0x28bc000418b8c06 0x6864628000833b)) (q (w 0x20d1c89f0001 0x24f400041a58e5a 0x6ae5518000834f 0x20d6c9930001) (w 0x2c8c00041af9542 0x6e630880008363 0x20ddc7530001 0x1d5400041c190c6)))) (q (q (q (w 0x72e00c8b848393 0x20e8cb630001 0x2cf400041e38ef2 0x7a65a5800083cb) (w 0x39a0fbc019058d 0x317c00040e78032 0x80e61c800083f3 0x2103c2950001)) (q (w 0x51c000420985ce 0x19e0338000828f 0x2071c0e30001 0x1ffc000420b8f66) (w 0x8461fd8000841b 0x20aec15d0001 0xbfc000421385be 0x85e1808000842b))) (q (q (w 0x210cc2210001 0x17b4000415b82b6 0x8863f68000843b 0x20b3c1670001) (w 0x64304401f803e 0x52e0a58000844b 0x2113c3030001 0x234c00041138226)) (q (w 0x8ae38380008453 0x2117c79d0001 0x1c640004231900e 0x63e0c78000846b) (w 0x20dfc1bf0001 0x2a3c0004145828a 0x8ee50b80008473 0x211ec4990001)))))) (q (q (q (q (q (w 0xa0c000423f8622 0x9363a880008497 0x2128c3270001 0x64121407f80fe) (w 0x94e19b80008487 0x7ba12bc8410001 0x4e400041ef8032 0x7600e80008273)) (q (w 0x212ec65b0001 0x13ec00042618d3e 0x9e627f800084cb 0x213dc7a30001) (w 0x624000427f8706 0x62600c84f68003 0x27a085c0190215 0x18a436c40198032))) (q (q (w 0x17e40b9846a813f 0x11bc28a85230692 0x1b5c4b684b3103e 0x29436d809f032a) (w 0x1b8204fc195013e 0x1fd45ce834904ca 0x1b6c36c897b0dae 0x25c3148195013e)) (q (w 0x15841798630813f 0x29629481b3036a 0x53415481cf03cd 0x25b423781830416) (w 0x3dc07a86db0012 0x60e0d7897b0106 0x6ce3a185710d85 0x20c0f3c0f31529)))) (q (q (q (w 0x5404b809f0306 0x12cc0a240838c52 0x25ec36b86e101e6 0x60c04186db0db2) (w 0x18a400a8097013e 0x177c07d8736802b 0x20c0c780488107 0x18a425e801502da)) (q (w 0x1b840ed86d8812f 0x1b4c0ca84550dbe 0x25c25e816d0106 0x150a04bc629002a) (w 0x27e2d1873f02e2 0x1d7c64f88e715f9 0x8c04d80b9082e 0x137c28181910646))) (q (q (w 0x104400484290bae 0x5c40f583b307b2 0x1b64111833b0352 0x27c0d2814d0da6) (w 0x8e25e816d0106 0xb544b684e31875 0x1b8436c86250da2 0x16ec01186db0dae)) (q (w 0x27c0d2814d02f2 0x543148097097a 0x213c38e80088047 0x213c10f4097873e) (w 0x104205cc4bd0db6 0x1242c283b3075e 0x12f405c86d3031e 0x1b6a024c0150c52))))) (q (q (q (q (w 0x19bc0ff40b9831a 0x1d2c1cf80970b72 0xcf41a841458e52 0x110c18581170d6e) (w 0xc05a811b069e 0x1cdc3cd84691062 0x1d1205ac39f022a 0x2d407b80f919ba)) (q (w 0x213c2ef814500d2 0x5431484bd0db6 0x36a08bc0490046 0x4541548c1703ca) (w 0x1b4c36681e70dbe 0x1b6416a86d081b7 0xaa40f786db0dc2 0x36c0f385bb022a))) (q (q (w 0x18a40118049022e 0x2e9c3634023802a 0x104450d86b1085e 0xd8411583b3029a) (w 0xb6c518404982da 0x4ac024817301e6 0x40c03b4049867e 0x8c314804900ef)) (q (w 0x52c5724049802a 0x126011804901b7 0x1b8436380d10d81 0x63c04080770db6) (w 0x1b3402480db005a 0x4f40c940498046 0x6044d880090a06 0xac29285130692)))) (q (q (q (w 0x2b9436d80f302ee 0xcec370897b0e46 0x6540b6814d013e 0x1de0d286d90256) (w 0x2f4104897501b1 0xac0e7846f01f2 0x62c154814d1006 0x6bc3708115026e)) (q (w 0x1c8c57286db01e6 0x69403b81ef12f6 0x4ac01686d90092 0x18a425e80150046) (w 0x1a0c0598266802b 0x54c09a800502da 0x97c05583728047 0x4d401180fb03da))) (q (q (w 0x2b1c257402382a6 0x20c015c39b03ae 0x12f40a9802302c6 0x54314816d0db6) (w 0x169c0e788c68047 0x1af2024c15303da 0x49c5cd81b3068e 0x3cc024827b01ca)) (q (w 0x44409b81ed0552 0x1260a986db00aa 0x1b7c341819b04cd 0x2cc3d686bc80ef) (w 0x74c0938b9b006a 0x3f40b5876d04ce 0x804053807701e6 0xc00281350092))))))) (q (q (q (q (q (q (w 0xe36d805502a6 0x177c36d802b02a5 0x12f4011800302c6 0x7a001c629002a) (w 0x92454d40058d4e 0x3d4103814d0436 0xc002801d04a2 0x740044023802a)) (q (w 0x8c09b815b01ea 0x7a00ec0150006 0x6c400e40238f56 0xe00a8003000a) (w 0x1b8415488ed047d 0x3cc36d821d0252 0x7602a86df12f6 0x1b7c00e84d902c5))) (q (q (w 0x1b5c19f86d90db6 0x7631480150006 0x5740bf812104a1 0x1c8c4bd801d000a) (w 0x1a4400a80550006 0x1b5c03e86d48007 0x18a40ca80158db2 0x4cc06b401d8006)) (q (w 0x10c00e81150552 0x305c378401d8c52 0xd9c3f2402b8126 0x228410285c7086e) (w 0x18e43da81090e92 0x1cac378874d05c2 0xd6028802b0e6a 0x1494243807d0e75)))) (q (q (q (w 0x314410843706e2 0x13c31c8b9b12da 0x70410986808093 0x13c314806b024e) (w 0xcfc217808880ef 0x13c03b8081805a 0x7da03bc6290db2 0x149429486f503e6)) (q (w 0xac01a8049046e 0x2084027811f00d6 0x1dc0cb803580a2 0xc00e8629032a) (w 0x8040e983448093 0x140409282fd05b6 0x18a403a8127020a 0x18a436c80810dbe))) (q (q (w 0xaa408a404f8dbe 0x14408f86df0056 0x12402781970c52 0x21b200ec003003a) (w 0x1b6c2c08b9b0852 0x63c1298543005a 0xae078816f045e 0x257c60b81870dd5)) (q (w 0x126154813312da 0x10a4217886d0da5 0x4a453c85811736 0x3c40b6804904a6) (w 0x7400186db0056 0x34c36d401d8dbe 0xcfc36c86d70daa 0x760788003003a))))) (q (q (q (q (w 0x1243788c170e21 0x25ec36f802b8552 0x4540018133034e 0xc1a9801d803a) (w 0x10bc25386e08093 0x7436f8049067e 0xc0138352803b 0x1bb403e86ea804f)) (q (w 0x163423785fa8093 0x155c2ac85c7095a 0x1f4395404f8a46 0x9cc02740518e6a) (w 0x1f4397404f8faa 0x124028804f0e72 0x176c08388210ade 0x3c40b98027006a))) (q (q (w 0x76001801d032a 0xc314804306a5 0x1b343ea86d0804f 0x67401d8110806b) (w 0x18a400e86df0056 0xc1a980270006 0x1b6c43886d6803b 0x63c00b81a10a46)) (q (w 0x7636f801d0006 0x324c02784e10ab9 0xac36886cd0dae 0xc00e86df0db6) (w 0x1b5a00ec00306a6 0x18a406a86db0682 0x1b3406d818f067e 0x76001801d005a)))) (q (q (q (w 0x18ac01b80a502c1 0x12b406184a100fa 0x324c36c86d5095e 0x18a401486db0dae) (w 0xc1a98003003a 0x4e40f786d0804f 0x1a4400e80270053 0x9e1008128803b)) (q (w 0x7b421482010845 0x2e6c25984e10336 0x1b6c39787270d7e 0x8040f6402b82a6) (w 0x1ec426c810b0da6 0x41c01586d70dbe 0xd4c36d81530bb6 0x1b5c26c86de8057))) (q (q (w 0x1b6c015833f0db2 0x18a400e80030d22 0x38c125881c8057 0x31a40f680b10012) (w 0xac0b182350376 0x740018629097a 0xd4c00284508057 0x1a4400e802b0006)) (q (w 0xbe2001c02b0052 0x20e435a40058fc2 0x1b7c34986d10dc2 0xa60ca8114803b) (w 0xa015c7c7016d 0x79417c40039502 0x53453181f50077 0x1d9436b40438006)))))) (q (q (q (q (q (w 0x804092404983be 0x14652781ca809f 0x293c121406b836a 0xa40244075836e) (w 0x1b343688b730552 0x814135825480ef 0xc03b86da80fb 0xa431340778086)) (q (w 0x25ec09986db0da2 0xa636686d702b2 0x1d435084a50bd1 0x189c174826f006e) (w 0x1b440ac800d00fa 0x1b3428486d70dc2 0x2af2006c0030db6 0x1b5c36c8159107a))) (q (q (w 0xcfc0018029001a 0x3602180770d9a 0x25ec3918133011d 0x592014c02d0256) (w 0x8bc1168545000e 0x15140064007834e 0xbcc00582f08087 0x148c1b587670552)) (q (w 0x2e2ed881f0a2a 0xaa4027c195009d 0x1ec40ac800b04aa 0x1b7c36c86931846) (w 0x10c36886d70d9a 0x4b4001800d000e 0x9b412a4007801a 0xe43e04075840a)))) (q (q (q (w 0x207c28a800f0a5a 0xe400887c28073 0x1f3c2bb8075041e 0x1b843d8815902aa) (w 0x1b5c3e386df0db2 0x1c02186cd0006 0xea403c81cc8023 0x1b4c28785230ada)) (q (w 0x20f447e838d0716 0x31e43e784df14c6 0x10c36b86d90f62 0x3400880070006) (w 0x20d443540078d9a 0x964050840f0f86 0xc6c03a81550d26 0x1b62008c159157a))) (q (q (w 0x1b3436b8545181a 0x340018007067e 0x360fd82fa800f 0x65436b89ef0ec9) (w 0xc00380bb0476 0x10e0ca823a8073 0x65436d80490da1 0xe400180070476)) (q (w 0x9bc03586268093 0x1ae0ef8b730ed6 0x321a024c0490d99 0x1d9203ac1bf048a) (w 0x1de00180438086 0x27436980c10d39 0xf34107825b0142 0x1c11980771422))))) (q (q (q (q (w 0x1b4400186d702b2 0x33c01340778072 0x1dc36f801d0eee 0x56401c80070da2) (w 0x12200ec0030dae 0x2ec17c40278a8a 0xbd413888768073 0x954096824680ef)) (q (w 0x6540d381250402 0x1e605f81590eca 0x21ac10780130f85 0x91c55e877704b2) (w 0x1b440ec86d90806 0x1e40e98039025a 0x1b5c0ac801d0bb6 0x9c02480070466))) (q (q (w 0x8e2009c6cd0006 0x10c36b401d8256 0x9e00386cd0006 0x56404580111089) (w 0x1b5c36c87b10da2 0xc0138545003a 0x1b3419f80070466 0x9a008c5530026)) (q (w 0x4ac00382390d2e 0x1e00180110026 0x4605d80df05f1 0x1d7419684370b29) (w 0xd7c27087af04ea 0x56400886df0f8e 0x1b5c36686e10db6 0x4611980030a8a)))) (q (q (q (w 0x1d940a681f103c1 0x4e36b819502e6 0x1b3400981e50415 0x1c00185450022) (w 0x7cc16080508023 0x56403e8b7303be 0x1b5c37086d10db6 0xc2a280110a12)) (q (w 0x7c40a640118d9a 0x151415c86df047a 0xc53184d50d3a 0x18a008c01102de) (w 0x1b44284807d00d6 0xc36b81590022 0x25a435a40118d9a 0x2af4531838b124a))) (q (q (w 0x1b6a009c00302b2 0x1b843d88013012a 0x56400886d9157a 0x1272009c0030dae) (w 0x1b4c28a81c300ee 0x137c3d8883d071a 0x56436c8abd18f2 0x4400986d10dae)) (q (w 0x3400240138006 0x5bc0df8087045a 0x364358abc800b 0x1f5417a8185025d) (w 0x66463c800f0386 0x3e0ac807d001a 0x1ec400780050da1 0x4c2ed86d70db2))))))))) (q (q (q (q (q (q (q (w 0x1b340088003000e 0x21fa007c547000b 0xc36d86d103be 0x1d464581aa8023) (w 0x152c00780030022 0x324c3b7400f800a 0xd74075879e8023 0x762a580048027)) (q (w 0x41409f80f300fd 0x25b41a986bb08de 0x48c36886db1926 0x1426186db0aca) (w 0x298c00786e1003a 0x1b3400285470006 0x3e02581ae800b 0x40200ec169003d))) (q (q (w 0x32c36f40279172 0x1b5c5cd8be90852 0x1b4436d81df0a96 0x324c001800500aa) (w 0x324c3eb82408073 0x1402a86d103be 0x258426180030db6 0x151c01cc0030072)) (q (w 0x43401382f08087 0x4341c0402781fe 0x8601081d503b2 0x186400f86670131) (w 0xb0415e817d0093 0x12e2dd82f305ea 0x360e181c50019 0x2c2df81c715d9)))) (q (q (q (w 0x11b402381368017 0x59c134404786c2 0x85c02380f70012 0x16ec2cb8048808f) (w 0x12602581d903aa 0xecc0e180470029 0x12405b85750402 0x1ec409686e10096)) (q (w 0x1b4401c85530a8a 0x1b5c001800500aa 0x151401c40158086 0x29c00580b68073) (w 0xbd415482150402 0x1b44370800d05e6 0x5436f800500aa 0xc01c87b10db2))) (q (q (w 0x322005c0430dae 0x15d403d815f0c66 0x176c2c78a0d0056 0x1b7c01c87b10016) (w 0x1b4402186d7002a 0x1402a824f0006 0xa4079897a800b 0xca431a400b800a)) (q (w 0x3cc0378119079a 0xc3c0bc814c801b 0xd241bc8ae30d12 0x3400485cf004a) (w 0xcfc016812b0b76 0x360798003000a 0x1b7c123842f1069 0x148c2978013001a))))) (q (q (q (q (w 0x158c36c844710f2 0xcfc00586e118a2 0x14391897b15ca 0x3600186d103be) (w 0x1b8423781330bf1 0x25ec2a58565076e 0x21e429186d50776 0x1419f8c93001a)) (q (w 0x3636d86d10006 0x9e41018c8f0db1 0x7445e81f9028e 0x1b440ef872312f6) (w 0x31445ad40138006 0x100200ac6db0dc2 0x27941e6838d00e2 0x278c0ee831308e2))) (q (q (w 0x10bc00a800b0daa 0xcfc00680130dbe 0x1b4436d81df000a 0x222006cc930006) (w 0x37407986d50946 0x8a009c33f005a 0x98408a81370266 0x5fc0a78abd0db2)) (q (w 0xec400386d7003e 0xcfc649883d0026 0x14391897b0da2 0x8a2006c00d0006) (w 0x1b842c680158686 0x3200ec8350b92 0x2af436c40238a8e 0x9600f8545029e)))) (q (q (q (w 0xecc37083250359 0x22446d82e90016 0x9436f842f003a 0xb441e8013000e) (w 0x1b5c006897b0da2 0x1e002833f0046 0x4ac11c8c7f1461 0x32c40e08cb68017)) (q (w 0x532005c12b0016 0x2c003400d8472 0x10c420a4005800a 0x4e18a805e800f) (w 0x6617a81d50031 0x26b200ec00503f9 0x8e3cd87370422 0x1c8c00185471829))) (q (q (w 0x1a7436886cd04e2 0xa6017869c804b 0x22b408e81d50311 0xa404e827d102a) (w 0x1401286d702b2 0x1b3413887230006 0x2a2012c69d0da2 0xa60028003011a)) (q (w 0x1abc36f85af00c1 0x1b4400281630052 0x100a012c0250e46 0x21bc649846f0502) (w 0x9436984310f12 0x9639186d10d3a 0x1b8401081bd004d 0x1a74368827d004a)))))) (q (q (q (q (q (w 0xbba010c7230006 0x145c3a5402580ca 0x1a72013c18f03a2 0xce404d825904ee) (w 0x9c36b85a902b2 0x3bc001839f0d9a 0x1402a854b031e 0x1d741ff40278042)) (q (w 0x16042328429015e 0x83428c858d03d2 0x3bc01380170342 0x1542a2854b0db6) (w 0x9e0108005031e 0x143d2801d002d 0x1b7c3e2869c803b 0x74033858d0d9a))) (q (q (w 0x63c0b780550a8e 0x14a00ec0270042 0x2a5c47e8775105e 0xe7c3a580f70286) (w 0x44c02a8023001e 0x15ac17d818f0cda 0x14010821902de 0x6842b381aa801f)) (q (w 0x258425e800f002e 0x140c78003003a 0x44a007c0270042 0x2a5c58986e90a3a) (w 0x15440687450d1a 0x5e002839f0042 0xbec17c891b0285 0x224424781e303ca)))) (q (q (q (w 0xe7c01080170886 0x3c2a28353000a 0x1b5c26986de802f 0x151436d854b0d3a) (w 0x8402a86cd002e 0x1a7441e8006802f 0x15400b801b0da6 0xa003c54b0042)) (q (w 0x337454b40138026 0x8402a8217073e 0x5e00380050006 0x1b8400b82850da9) (w 0x10c45cd400f801e 0x1b6c34e800f0da6 0xec010400f8a8e 0x3c4b0821915b6))) (q (q (w 0xc0038021000a 0x188a003c0210016 0x14070400b800a 0x6e4004400f800e) (w 0x1c1d5839f01d2 0x33436d4017800a 0x315a007c00f0006 0x1b4c00186d71026)) (q (w 0x95a00bc54b002e 0x25d400b401b891e 0x1b34003800f0036 0x8c413f8c18801f) (w 0x5e003816304c6 0x1514007401b800a 0x1d14004400f8036 0x6e002839f0372))))) (q (q (q (q (w 0x2b4213830d0f9d 0x1e5404b80090962 0x6c3ad844906ae 0xe7c06381b90dae) (w 0xc0078007000a 0x2e436940098a96 0x1b34007854b0012 0x2600280170a8a)) (q (w 0x10a44ba88550079 0x2e00380050016 0x1304005800906a5 0x2142f2400b8006) (w 0x58c0038263163a 0x934018400f800a 0x152c1268152802f 0x140058009001e))) (q (q (w 0x262a2800906a6 0x2e0ac81890eed 0x300402d80a101d9 0xdc00280030026) (w 0xc0ac833f0c4e 0x24366850900c6 0x3e2a586d70da2 0x3ac1318bdd000d)) (q (w 0x3c002816304ba 0x127a004c00912f6 0x3e408781a306ea 0xeac1cf80e90bbe) (w 0x3e0028069000e 0x5d407c87830169 0xeac07485df001e 0x12f40348455000e)))) (q (q (q (w 0x12443d2400f800a 0x2a4001401b8266 0x4c4370401d800a 0x1400186db003a) (w 0x1b64366801d8da2 0x1b62010c5470012 0x24200ec009003a 0x3c369857f107a)) (q (w 0x3e09686e1000a 0x193428583e7106d 0x7344308331138e 0x13cc00786d514d2) (w 0x52430783650cd6 0x9bc135808b008a 0x154c09686e10032 0x8436b8159003a))) (q (q (w 0x16ec36886cd0db2 0x2400380050006 0x140058002801f 0x2c02087768017) (w 0x7642a386d702b2 0x130401a8c2303aa 0x1b4436682470dbe 0x1a005c003001e)) (q (w 0x3e0028163163a 0x1a140e9804d0be1 0x1c002805705e6 0x2f7400082a90006) (w 0x58c0038263003e 0x5a000c6d1000a 0x3c36980110a8e 0x2c00086df000a))))))) (q (q (q (q (w 0x5ec25e87e68003 0xb400d81330dfe 0x24000800512f6 0x1b6c64986948017) (w 0x2c37086d10a8e 0x3e00180090db2 0xaa417489a10249 0x189c25281951006)) (q (w 0x2cea008c0030d2a 0x4436d877511fa 0x1b5c0d2806902b2 0x1c079800f097a) (w 0x1b64002897b0256 0x2c37086d115ca 0x2400180010d9a 0xc5c02c80e68023))) (q (q (w 0x17400983bd081a 0xcfc4bd8103076e 0x436a80090006 0x3c36b800b14d2) (w 0x1962005c6cd0022 0x163436886db07c6 0x2400182470b92 0xcfc00586df085e)) (q (w 0x17242c680150002 0x1b7c217824712f6 0x3e000833f0016 0x77c34a84ed02ad) (w 0x172c36886db0aca 0x4636c833f085e 0x1945e0804f0065 0xaa42f083130666)))) (q (q (q (w 0x1154079803f05de 0x16642e580050006 0x4e21785c90b36 0x4ec0cf80a30c6d) (w 0x2f04019825900e6 0x56002800302a2 0x1c2419986990049 0x1b444bd80130daa)) (q (w 0x5400885530b96 0x3c37085c90b36 0x2c36f8247085e 0x2436c80030d9a) (w 0x892008c001067e 0x22c3bb825900e6 0x166c00a801102b2 0x10bc00786e10b92))) (q (q (w 0x2c36f86d1048e 0x1b6419f80050d9a 0x2e00480030002 0xa007c0050441) (w 0x722008c005044e 0x1c42f800f00da 0xc005825d05ba 0x2b94002897b0012)) (q (w 0x7e400840058002 0x44bd800b000a 0x275400640018012 0x298c00380010282) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h48 h55 h59 h61 h64 h79 h86 h92 h95 h103 h112 h119 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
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
  have good : Claims4 f s2569485 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1235,(R u98 Z2160 98),Z3318⟩,⟨(R u65 Z443 65),Z1413,(R u48 Z2343 48),Z3895⟩,⟨(R Z670 u79 79),(R u34 Z1719 34),Z2692,Z4061⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z2948,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1268,(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),(R u48 Z2446 48),Z3924⟩,⟨Z719,Z1792,(R Z2751 u125 125),Z4121⟩,⟨Z1043,(R u48 Z2025 48),(R Z2991 u50 50),Z1043⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),Z2247,Z3604⟩,⟨Z571,Z1515,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3955⟩,⟨Z820,(R u98 Z1837 98),(R (R Z2801 u86 86) u114 114),Z4160⟩,⟨Z1130,Z2083,Z3087,Z1130⟩⟩,⟨⟨Z398,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3765⟩,⟨Z628,(R Z1551 u86 86),Z2652,(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z941 u17 17),(R (R Z1901 u97 97) u103 103),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z941 u17 17)⟩,⟨Z1192,(R Z2115 u97 97),Z3196,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1245,Z2170,Z3324⟩,⟨(R u65 Z450 65),Z1447,Z2361,Z3903⟩,⟨Z687,(R u98 Z1739 98),Z2700,Z4068⟩,⟨(R u82 Z999 82),(R u39 (R u7 Z1962 7) 39),(R (R Z2961 u123 123) u125 125),(R u82 Z999 82)⟩⟩,⟨⟨Z176,Z1280,Z2223,Z3505⟩,⟨Z542,Z1500,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3934⟩,⟨Z723,Z1799,Z2757,Z4128⟩,⟨Z1063,Z2053,Z2997,Z1063⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1332 82),Z2258,Z3635⟩,⟨Z598,Z1527,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3960⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,(R u127 (R u119 Z2841 119) 127),Z4164⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2091,(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1393 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3799⟩,⟨(R Z640 u15 15),Z1618,Z2656,Z4035⟩,⟨Z952,(R u34 Z1910 34),Z2897,Z952⟩,⟨Z1203,(R u34 Z2122 34),(R (R (R Z3201 u61 61) u64 64) u190 190),Z1203⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1254,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3424⟩,⟨Z489,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2365,Z3913⟩,⟨Z707,(R u39 Z1752 39),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4075⟩,⟨(R u82 Z1012 82),Z2011,Z2968,(R u82 Z1012 82)⟩⟩,⟨⟨Z187,(R Z1287 u81 81),(R u48 Z2230 48),Z3550⟩,⟨Z554,Z1504,Z2488,Z3938⟩,⟨(R u48 Z792 48),(R u34 Z1810 34),Z2768,Z4132⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2062 u103 103) u112 112),Z3010,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z288,Z1343,(R Z2271 u112 112),Z3642⟩,⟨(R Z612 u92 92),Z1533,(R u119 Z2621 119),(R (R Z3966 u15 15) u79 79)⟩,⟨Z922,(R u39 Z1868 39),(R u119 (R Z2855 u103 103) 119),Z922⟩,⟨(R (R Z1176 u71 71) u95 95),Z2097,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z417 1),Z1400,(R u48 Z2330 48),Z3817⟩,⟨Z653,(R (R (R Z1629 u31 31) u64 64) u160 160),(R Z2671 u50 50),Z4046⟩,⟨Z963,(R u34 Z1922 34),Z2921,Z963⟩,⟨Z1217,(R u34 Z2134 34),Z3223,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1262,Z2200,Z3488⟩,⟨(R Z510 u66 66),Z1479,(R Z2377 u112 112),Z3917⟩,⟨Z714,(R u39 Z1765 39),(R u119 Z2730 119),Z4114⟩,⟨Z1027,(R u39 Z2017 39),Z2977,Z1027⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1297 18),(R u48 Z2236 48),Z3561⟩,⟨(R Z561 u79 79),Z1510,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3945⟩,⟨(R u48 Z797 48),(R u98 Z1827 98),Z2781,Z4156⟩,⟨(R u18 Z1087 18),Z2074,(R Z3017 u114 114),(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2285,Z3704⟩,⟨(R Z616 u92 92),Z1542,(R u119 Z2632 119),(R (R Z3976 u15 15) u79 79)⟩,⟨Z935,Z1887,Z2875,Z935⟩,⟨Z1187,Z2109,(R (R Z3123 u92 92) u128 128),Z1187⟩⟩,⟨⟨(R u1 Z424 1),Z1406,Z2335,Z3849⟩,⟨(R Z665 u79 79),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2681,Z4054⟩,⟨Z970,(R u98 Z1938 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z970⟩,⟨Z1227,(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128),Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1236,(R u98 Z2161 98),Z3319⟩,⟨(R u65 Z446 65),Z1414,(R u48 Z2344 48),Z3896⟩,⟨Z671,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2693,Z4062⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z2958,(R u18 Z983 18)⟩⟩,⟨⟨(R Z139 u71 71),Z1273,(R Z2220 u123 123),Z3496⟩,⟨Z532,(R (R Z1497 u95 95) u125 125),(R u48 Z2448 48),Z3925⟩,⟨Z720,(R (R Z1793 u97 97) u103 103),Z2753,Z4122⟩,⟨(R Z1044 u17 17),(R u48 Z2028 48),Z2992,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),Z2252,Z3613⟩,⟨Z575,Z1516,Z2594,Z3956⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1839 98),(R (R Z2802 u86 86) u114 114),Z4161⟩,⟨(R u7 Z1132 7),(R Z2086 u33 33),Z3091,(R u7 Z1132 7)⟩⟩,⟨⟨(R Z400 u71 71),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3773⟩,⟨Z637,(R Z1552 u86 86),Z2653,Z4019⟩,⟨Z948,(R (R Z1904 u97 97) u103 103),(R (R (R Z2884 u55 55) u64 64) u184 184),Z948⟩,⟨Z1197,(R Z2116 u97 97),(R (R (R Z3198 u61 61) u64 64) u190 190),Z1197⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2172,Z3325⟩,⟨(R u65 Z452 65),Z1452,Z2362,Z3907⟩,⟨Z700,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2706,Z4069⟩,⟨(R u82 Z1000 82),(R u39 (R u7 Z1965 7) 39),(R (R Z2964 u123 123) u125 125),(R u82 Z1000 82)⟩⟩,⟨⟨Z184,(R Z1282 u81 81),(R u48 Z2224 48),Z3517⟩,⟨Z546,Z1501,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3935⟩,⟨Z777,(R u34 Z1800 34),Z2761,Z4129⟩,⟨Z1064,Z2056,Z2998,Z1064⟩⟩,⟨⟨Z275,(R u82 Z1334 82),Z2259,Z3637⟩,⟨Z600,Z1529,(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u82 Z907 82),(R u39 Z1854 39),(R u127 (R u119 Z2843 119) 127),Z4165⟩,⟨(R u119 Z1159 119),Z2093,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u119 Z1159 119)⟩⟩,⟨⟨(R Z404 u71 71),Z1395,(R (R Z2326 u111 111) u125 125),Z3800⟩,⟨Z650,Z1620,Z2664,Z4040⟩,⟨Z953,(R u34 Z1911 34),Z2898,Z953⟩,⟨Z1213,(R u34 Z2125 34),Z3220,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1256 u17 17),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3427⟩,⟨Z497,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2374,Z3914⟩,⟨Z710,Z1754,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4076⟩,⟨(R Z1021 u92 92),(R u48 (R u39 Z2013 39) 48),Z2969,(R Z1021 u92 92)⟩⟩,⟨⟨Z194,Z1288,Z2231,Z3553⟩,⟨Z558,Z1507,Z2499,Z3939⟩,⟨(R u48 Z793 48),(R u34 Z1811 34),Z2773,Z4153⟩,⟨(R u18 Z1077 18),Z2064,(R Z3012 u114 114),(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1344,(R Z2275 u112 112),Z3661⟩,⟨Z613,Z1536,(R u119 Z2626 119),(R (R Z3970 u15 15) u79 79)⟩,⟨Z924,Z1872,Z2859,Z924⟩,⟨Z1182,Z2102,(R (R (R Z3120 u92 92) u123 123) u128 128),Z1182⟩⟩,⟨⟨(R u1 Z420 1),Z1401,(R u48 Z2331 48),Z3823⟩,⟨Z654,(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z2673 u50 50),Z4048⟩,⟨(R Z964 u81 81),(R u98 Z1932 98),Z2932,(R Z964 u81 81)⟩,⟨Z1218,(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1264,Z2205,Z3489⟩,⟨Z512,Z1481,(R Z2378 u112 112),Z3918⟩,⟨Z716,Z1766,Z2736,Z4118⟩,⟨Z1032,(R u48 (R u39 Z2019 39) 48),Z2978,Z1032⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),(R u48 Z2240 48),Z3582⟩,⟨(R Z563 u79 79),Z1512,Z2525,Z3946⟩,⟨Z814,(R u98 Z1828 98),Z2782,Z4157⟩,⟨(R u18 Z1089 18),Z2076,Z3071,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2294,Z3726⟩,⟨(R Z617 u92 92),Z1545,(R u119 Z2633 119),(R (R Z3977 u15 15) u79 79)⟩,⟨Z936,Z1888,Z2878,Z936⟩,⟨Z1189,(R Z2111 u97 97),Z3177,Z1189⟩⟩,⟨⟨(R u1 Z426 1),Z1407,Z2339,Z3854⟩,⟨(R Z666 u79 79),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2682,Z4055⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u18 Z971 18)⟩,⟨Z1228,(R u98 Z2154 98),(R Z3228 u125 125),Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1239,(R u98 Z2163 98),Z3321⟩,⟨(R u65 Z447 65),Z1415,(R u48 Z2345 48),(R (R Z3897 u15 15) u79 79)⟩,⟨Z674,(R u98 Z1735 98),(R Z2696 u114 114),Z4063⟩,⟨(R u18 Z985 18),Z1955,(R (R Z2959 u123 123) u125 125),(R u18 Z985 18)⟩⟩,⟨⟨Z172,Z1274,(R (R Z2221 u111 111) u123 123),Z3498⟩,⟨(R Z533 u15 15),(R Z1498 u125 125),(R u48 Z2450 48),Z3929⟩,⟨Z721,(R (R Z1794 u97 97) u103 103),Z2755,Z4123⟩,⟨(R Z1046 u17 17),(R u48 Z2029 48),Z2994,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2253,Z3632⟩,⟨Z593,Z1521,Z2597,Z3957⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1840 98),(R u127 (R u119 Z2834 119) 127),Z4162⟩,⟨(R u7 Z1135 7),(R Z2088 u33 33),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1391 u92 92) u123 123),Z2307,Z3774⟩,⟨Z638,Z1606,Z2654,Z4030⟩,⟨Z949,Z1905,(R u119 Z2888 119),Z949⟩,⟨Z1200,Z2117,(R (R (R Z3199 u61 61) u64 64) u190 190),Z1200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1248,Z2174,Z3327⟩,⟨Z455,Z1455,Z2363,Z3908⟩,⟨Z701,Z1746,Z2707,Z4073⟩,⟨(R u82 Z1008 82),(R u39 (R u7 Z1971 7) 39),Z2965,(R u82 Z1008 82)⟩⟩,⟨⟨Z185,(R Z1285 u81 81),(R u48 Z2228 48),Z3521⟩,⟨Z547,Z1502,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3936⟩,⟨Z789,(R u34 Z1801 34),Z2762,Z4130⟩,⟨Z1069,(R (R Z2058 u103 103) u112 112),Z3003,Z1069⟩⟩,⟨⟨Z277,(R Z1337 u92 92),Z2265,Z3639⟩,⟨Z604,Z1530,(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),(R u39 Z1866 39),(R u127 (R u119 Z2847 119) 127),Z4166⟩,⟨(R u119 Z1162 119),Z2094,Z3111,(R u119 Z1162 119)⟩⟩,⟨⟨Z405,Z1398,(R (R Z2328 u111 111) u125 125),Z3810⟩,⟨Z651,Z1623,Z2665,Z4044⟩,⟨Z960,(R u34 Z1916 34),(R Z2911 u128 128),Z960⟩,⟨Z1214,(R u34 Z2128 34),Z3221,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1259 u17 17),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3445⟩,⟨Z498,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2375,Z3915⟩,⟨Z711,(R u39 Z1763 39),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4077⟩,⟨Z1023,(R u39 Z2014 39),Z2971,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1290 18),Z2233,Z3559⟩,⟨(R Z559 u79 79),Z1508,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u48 Z795 48),(R u34 Z1813 34),(R Z2778 u50 50),Z4154⟩,⟨(R u18 Z1081 18),Z2065,(R Z3015 u114 114),(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u7 Z307 7) 39),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2276,Z3670⟩,⟨(R Z614 u92 92),Z1538,(R u119 Z2627 119),(R (R Z3971 u15 15) u79 79)⟩,⟨Z926,(R Z1877 u33 33),Z2871,Z926⟩,⟨Z1184,Z2103,(R (R Z3121 u92 92) u123 123),Z1184⟩⟩,⟨⟨(R u1 Z421 1),Z1403,(R u48 Z2332 48),Z3847⟩,⟨Z663,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2678,Z4049⟩,⟨(R Z966 u81 81),(R u98 Z1936 98),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z966 u81 81)⟩,⟨Z1225,(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1265,Z2211,Z3491⟩,⟨Z515,Z1490,(R Z2379 u112 112),(R (R Z3919 u15 15) u79 79)⟩,⟨Z717,(R Z1770 u33 33),(R u119 Z2738 119),Z4119⟩,⟨Z1038,(R u48 (R u39 Z2020 39) 48),(R Z2989 u50 50),Z1038⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),(R u48 Z2241 48),Z3585⟩,⟨(R Z564 u79 79),Z1513,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3950⟩,⟨Z815,(R u98 Z1829 98),Z2787,Z4158⟩,⟨(R u18 Z1094 18),Z2077,Z3085,(R u18 Z1094 18)⟩⟩,⟨⟨(R u7 Z363 7),Z1381,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3745⟩,⟨Z618,(R Z1547 u86 86),(R Z2644 u123 123),(R (R Z3978 u15 15) u79 79)⟩,⟨Z937,Z1898,(R (R (R Z2880 u55 55) u64 64) u184 184),Z937⟩,⟨Z1190,(R Z2112 u97 97),Z3194,Z1190⟩⟩,⟨⟨(R u65 Z437 65),Z1411,(R u48 Z2341 48),Z3866⟩,⟨(R Z667 u79 79),(R (R Z1656 u95 95) u128 128),Z2690,Z4059⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z2946,(R u18 Z972 18)⟩,⟨(R Z1230 u86 86),(R u98 Z2157 98),(R Z3229 u128 128),(R Z1230 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1242,Z2166,Z3323⟩,⟨(R u65 Z449 65),Z1420,Z2354,Z3900⟩,⟨Z675,(R u98 Z1736 98),(R Z2699 u114 114),Z4064⟩,⟨(R u82 Z997 82),(R u39 Z1959 39),(R (R Z2960 u123 123) u125 125),(R u82 Z997 82)⟩⟩,⟨⟨Z175,Z1277,(R (R Z2222 u111 111) u123 123),Z3500⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R u48 Z2453 48),Z3930⟩,⟨Z722,(R (R Z1795 u97 97) u103 103),Z2756,Z4127⟩,⟨(R Z1048 u17 17),(R u48 Z2031 48),Z2995,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1331 82),Z2257,Z3633⟩,⟨Z595,Z1525,Z2598,Z3959⟩,⟨(R (R Z827 u79 79) u112 112),Z1850,(R u127 (R u119 Z2837 119) 127),Z4163⟩,⟨(R u7 Z1141 7),(R Z2089 u33 33),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u7 Z1141 7)⟩⟩,⟨⟨(R Z402 u71 71),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3794⟩,⟨(R Z639 u15 15),Z1617,Z2655,Z4034⟩,⟨Z951,(R u34 Z1906 34),(R u119 Z2889 119),Z951⟩,⟨Z1202,(R u34 Z2119 34),(R (R (R Z3200 u61 61) u64 64) u190 190),Z1202⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1251,Z2179,Z3328⟩,⟨Z486,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2364,Z3912⟩,⟨Z703,(R u39 Z1751 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4074⟩,⟨(R u82 Z1009 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2966,(R u82 Z1009 82)⟩⟩,⟨⟨Z186,(R Z1286 u81 81),(R u48 Z2229 48),Z3524⟩,⟨Z548,Z1503,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3937⟩,⟨(R u48 Z790 48),(R u34 Z1802 34),Z2767,Z4131⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2061 u103 103) u112 112),Z3004,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z282,Z1341,Z2269,Z3641⟩,⟨Z606,Z1532,(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z3965 u15 15) u79 79)⟩,⟨Z917,(R u39 Z1867 39),(R u127 (R u119 Z2850 119) 127),Z4167⟩,⟨(R u119 Z1168 119),Z2096,(R (R Z3118 u123 123) u128 128),(R u119 Z1168 119)⟩⟩,⟨⟨Z406,Z1399,Z2329,Z3813⟩,⟨Z652,(R (R (R Z1628 u31 31) u64 64) u160 160),(R Z2670 u50 50),Z4045⟩,⟨Z961,(R u34 Z1917 34),Z2912,Z961⟩,⟨Z1216,(R u34 Z2131 34),Z3222,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1260 u17 17),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3446⟩,⟨(R Z509 u66 66),Z1478,(R Z2376 u112 112),Z3916⟩,⟨Z713,(R u39 Z1764 39),(R u119 Z2727 119),Z4078⟩,⟨Z1025,(R u48 (R u39 Z2016 39) 48),Z2972,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1293 18),(R u48 Z2235 48),Z3560⟩,⟨(R Z560 u79 79),Z1509,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3944⟩,⟨(R u48 Z796 48),(R u98 Z1826 98),(R Z2779 u50 50),Z4155⟩,⟨(R u18 Z1083 18),Z2067,(R Z3016 u114 114),(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2281,Z3697⟩,⟨(R Z615 u92 92),Z1539,Z2630,(R (R Z3975 u15 15) u79 79)⟩,⟨Z934,Z1886,Z2872,Z934⟩,⟨Z1186,Z2106,(R (R (R Z3122 u92 92) u123 123) u128 128),Z1186⟩⟩,⟨⟨(R u1 Z423 1),Z1404,(R u48 Z2333 48),Z3848⟩,⟨Z664,(R (R Z1653 u92 92) u95 95),Z2680,Z4050⟩,⟨(R Z967 u81 81),(R u98 Z1937 98),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z967 u81 81)⟩,⟨Z1226,(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1267,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),(R Z2381 u112 112),Z3923⟩,⟨Z718,Z1780,(R u119 Z2739 119),Z4120⟩,⟨Z1039,(R u39 Z2021 39),(R Z2990 u50 50),Z1039⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),(R u48 Z2242 48),Z3602⟩,⟨Z565,Z1514,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3951⟩,⟨Z817,(R u98 Z1836 98),Z2793,Z4159⟩,⟨Z1129,Z2080,Z3086,Z1129⟩⟩,⟨⟨Z391,(R (R Z1388 u92 92) u95 95),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3756⟩,⟨Z624,(R Z1548 u86 86),Z2647,(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z938 u17 17),(R (R Z1899 u97 97) u103 103),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z938 u17 17)⟩,⟨Z1191,(R Z2114 u97 97),Z3195,Z1191⟩⟩,⟨⟨(R u65 Z440 65),Z1412,(R u48 Z2342 48),Z3868⟩,⟨(R Z668 u79 79),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2691,Z4060⟩,⟨(R u18 Z974 18),(R u98 Z1944 98),Z2947,(R u18 Z974 18)⟩,⟨(R Z1231 u86 86),(R u98 Z2158 98),Z3317,(R Z1231 u86 86)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
