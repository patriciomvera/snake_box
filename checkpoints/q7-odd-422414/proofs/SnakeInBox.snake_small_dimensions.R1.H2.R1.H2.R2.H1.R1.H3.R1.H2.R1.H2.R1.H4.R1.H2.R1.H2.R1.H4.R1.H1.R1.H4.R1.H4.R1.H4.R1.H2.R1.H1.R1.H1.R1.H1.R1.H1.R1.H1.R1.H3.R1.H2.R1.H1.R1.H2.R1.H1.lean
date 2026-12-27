import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (lf 155655) (lf 102816619602099) (lf 130307900334251) (lf 155655)) (node (lf 5570224147) (lf 35738222026781) (lf 2072701) (lf 5570224147)) (node (lf 121506840682651) (lf 50033618214931) (lf 3522875) (lf 121506840682651)) (node (lf 10994736874783114616842) (lf 999920078253801626) (lf 119856968712216) (lf 10994736874783114616842))) (node (node (lf 13355835527) (lf 16443154611) (lf 130307833036972) (lf 13355835527)) (node (lf 1237015) (lf 12953460897) (lf 8658067521) (lf 1237015)) (node (lf 12953329817) (lf 7852466261) (lf 3490135) (lf 12953329817)) (node (lf 7315234859) (lf 1135028616763637916) (lf 105565330604086) (lf 7315234859))) (node (node (lf 13624254603) (lf 12953510057) (lf 134706483585203) (lf 13624254603)) (node (lf 118209782145171) (lf 126457260597382) (lf 3383707) (lf 118209782145171)) (node (lf 10847144912192706764806) (lf 122609976631447) (lf 3391851) (lf 10847144912192706764806)) (node (lf 96218744414351) (lf 1612345848116297766) (lf 128655746220096) (lf 96218744414351))) (node (node (lf 122891) (lf 1531963) (lf 136905641320661) (lf 122891)) (node (lf 3959644179) (lf 128656552321162) (lf 3162411) (lf 3959644179)) (node (lf 7046832169) (lf 136903762026649) (lf 3539321) (lf 7046832169)) (node (lf 11879702701) (lf 8121032745) (lf 136355146301546) (lf 11879702701)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 1071986469458690250) (lf 1204363)) (node (lf 12013707411) (lf 68723570860077) (lf 14020102025498287898684) (lf 12013707411)) (node (lf 990879889489084556) (lf 12470512453668838203410) (lf 3440961) (lf 990879889489084556)) (node (lf 102815948431499) (lf 68725718605853) (lf 138548666662936) (lf 102815948431499))) (node (node (lf 7305658333200028598407) (lf 30239992635415) (lf 16040911023) (lf 7305658333200028598407)) (node (lf 5838675991) (lf 1745097) (lf 3162371) (lf 5838675991)) (node (lf 160532187676712) (lf 16443416787) (lf 3473755) (lf 160532187676712)) (node (lf 15906218155) (lf 1859683) (lf 126456051843126) (lf 15906218155))) (node (node (lf 11476885643) (lf 16711606441) (lf 134156727763122) (lf 11476885643)) (node (lf 963870386017198226) (lf 15638143177) (lf 3408159) (lf 963870386017198226)) (node (lf 100616656707719) (lf 972895731106496662) (lf 3375473) (lf 100616656707719)) (node (lf 1071953480082866318) (lf 131407143526599) (lf 1785946) (lf 1071953480082866318))) (node (node (lf 11745222795) (lf 1414163272303001642) (lf 139104933028053) (lf 11745222795)) (node (lf 6107389979) (lf 13758980237) (lf 3440943) (lf 6107389979)) (node (lf 1450153) (lf 1558296054712647754) (lf 3391869) (lf 1450153)) (node (lf 12953460909) (lf 136904835670185) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 2617368583) (lf 837769598330101906) (lf 1071985919098699946) (lf 2617368583)) (node (lf 14161207443) (lf 68723839311901) (lf 16980541660) (lf 14161207443)) (node (lf 157231907782670) (lf 133605092909203) (lf 3178821) (lf 157231907782670)) (node (lf 129205167055019) (lf 139103053766861) (lf 119857237147676) (lf 129205167055019))) (node (node (lf 900812294652502150) (lf 1396146124410372118) (lf 1657395038865129520) (lf 900812294652502150)) (node (lf 3691175943) (lf 6912925767) (lf 3260675) (lf 3691175943)) (node (lf 12081004712) (lf 16443416725) (lf 3318163) (lf 12081004712)) (node (lf 1062946280693907596) (lf 194621209395299) (lf 119859250413626) (lf 1062946280693907596))) (node (node (lf 11610988683) (lf 16711590041) (lf 68727597867123) (lf 11610988683)) (node (lf 10805780631) (lf 7181393995) (lf 3522847) (lf 10805780631)) (node (lf 127005338427527) (lf 66526426882133) (lf 3424627) (lf 127005338427527)) (node (lf 35737416622125) (lf 1071984270166999206) (lf 138553095848026) (lf 35737416622125))) (node (node (lf 792721504878035080) (lf 102816351084699) (lf 2039929) (lf 792721504878035080)) (node (lf 102814874558603) (lf 1062970472097464460) (lf 3309875) (lf 102814874558603)) (node (lf 1908905) (lf 122610379350227) (lf 3408255) (lf 1908905)) (node (lf 32439284441139) (lf 1925227) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 11208302727) (lf 1482805) (lf 139104127639757) (lf 11208302727)) (node (lf 7748434236364146507923) (lf 1441222253865304112) (lf 1958111) (lf 7748434236364146507923)) (node (lf 157231907782670) (lf 5973385299) (lf 3490127) (lf 157231907782670)) (node (lf 1053937981860438154) (lf 139103053652125) (lf 136349911810076) (lf 1053937981860438154))) (node (node (lf 2885902347) (lf 100617260679318) (lf 1666395641519685682) (lf 2885902347)) (node (lf 100615582834835) (lf 127007083520135) (lf 3449251) (lf 100615582834835)) (node (lf 30239724199943) (lf 1540279456911376406) (lf 3342691) (lf 30239724199943)) (node (lf 1360113478899417102) (lf 16242262243) (lf 136351925076026) (lf 1360113478899417102))) (node (node (lf 112711552966797) (lf 16711491737) (lf 68727597867061) (lf 112711552966797)) (node (lf 1269787) (lf 120410282221707) (lf 3326245) (lf 1269787)) (node (lf 1035923583082487942) (lf 119311441764505) (lf 3252619) (lf 1035923583082487942)) (node (lf 4362477615) (lf 1071983720075411622) (lf 2031736) (lf 4362477615))) (node (node (lf 96767761825928) (lf 102816283967642) (lf 1693423836756508760) (lf 96767761825928)) (node (lf 120409073868939) (lf 1728595) (lf 3506487) (lf 120409073868939)) (node (lf 58827831877675) (lf 122610245066907) (lf 3539327) (lf 58827831877675)) (node (lf 63225878437907) (lf 1630361895557480490) (lf 63225878437907) (lf 63225878437907))))) (node (node (node (node (lf 141838208024582) (lf 133602945179827) (lf 130307900137643) (lf 141838208024582)) (node (lf 3422773267) (lf 68723839311931) (lf 14020102025498824900700) (lf 3422773267)) (node (lf 121506572230797) (lf 63228026183699) (lf 3350935) (lf 121506572230797)) (node (lf 102816082665643) (lf 999919527894007962) (lf 1245208) (lf 102816082665643))) (node (node (lf 11208417415) (lf 1482901) (lf 138554371571884) (lf 11208417415)) (node (lf 1677910035) (lf 12953452704) (lf 1056889) (lf 1677910035)) (node (lf 105563922071704) (lf 7852499029) (lf 3539287) (lf 105563922071704)) (node (lf 4094042157) (lf 1135028616360984732) (lf 117659958689846) (lf 4094042157))) (node (node (lf 10403045515) (lf 12953510041) (lf 133605898215603) (lf 10403045515)) (node (lf 118209782145159) (lf 14564270279) (lf 3211543) (lf 118209782145159)) (node (lf 100617059377319) (lf 122609976533143) (lf 3457387) (lf 100617059377319)) (node (lf 131403384971407) (lf 1612345848116068390) (lf 136352327729216) (lf 131403384971407))) (node (node (lf 3154239495) (lf 33539064487979) (lf 136905641320629) (lf 3154239495)) (node (lf 6107127827) (lf 128657491845258) (lf 3244331) (lf 6107127827)) (node (lf 11879653543) (lf 136903761928345) (lf 3187075) (lf 11879653543)) (node (lf 106114751783081) (lf 136904835915977) (lf 138554169589866) (lf 106114751783081)))) (node (node (node (lf 9799024774) (lf 133603213631667) (lf 1071986469458690218) (lf 9799024774)) (node (lf 14161191059) (lf 68723570860061) (lf 139104664527069) (lf 14161191059)) (node (lf 990878240020267148) (lf 133605092925651) (lf 3506497) (lf 990878240020267148)) (node (lf 129205167038635) (lf 1567303803656110108) (lf 100066027552796) (lf 129205167038635))) (node (node (lf 10268778631) (lf 170427993702438) (lf 131407344877742) (lf 10268778631)) (node (lf 47832447000599) (lf 1745101) (lf 3187075) (lf 47832447000599)) (node (lf 1417385) (lf 14832836821) (lf 3490139) (lf 1417385)) (node (lf 11879686285) (lf 63229100089443) (lf 128655075131446) (lf 11879686285))) (node (node (lf 13624369291) (lf 16711606425) (lf 1099011914909499570) (lf 13624369291)) (node (lf 963870386017198214) (lf 15638012041) (lf 3440927) (lf 963870386017198214)) (node (lf 127005875314855) (lf 999917878962077846) (lf 3482023) (lf 127005875314855)) (node (lf 1071953480082833550) (lf 131407143526567) (lf 126458467762266) (lf 1071953480082833550))) (node (node (lf 11745222791) (lf 1414163272303001626) (lf 139104933028021) (lf 11745222791)) (node (lf 85232590957988797898440714) (lf 15906611405) (lf 3457327) (lf 85232590957988797898440714)) (node (lf 11879653513) (lf 1558296054712647706) (lf 3416479) (lf 11879653513)) (node (lf 12953460905) (lf 136355080093864) (lf 12953460905) (lf 12953460905)))) (node (node (node (lf 4764852231) (lf 1089973376620331187) (lf 1941613) (lf 4764852231)) (node (lf 12013756563) (lf 68723570810909) (lf 16980476124) (lf 12013756563)) (node (lf 19193348118) (lf 133605361344659) (lf 3293509) (lf 19193348118)) (node (lf 129204361715851) (lf 121510733389981) (lf 1277980) (lf 129204361715851))) (node (node (lf 1812062219) (lf 12282388647) (lf 1990771) (lf 1812062219)) (node (lf 5838659591) (lf 6912794631) (lf 3293443) (lf 5838659591)) (node (lf 1368103) (lf 1761367) (lf 3514795) (lf 1368103)) (node (lf 1433647) (lf 133606435250403) (lf 1523770) (lf 1433647))) (node (node (lf 95118293049483) (lf 12953395353) (lf 66528306159701) (lf 95118293049483)) (node (lf 14563877013) (lf 6107521035) (lf 3178789) (lf 14563877013)) (node (lf 127005875298439) (lf 66526426882073) (lf 3506547) (lf 127005875298439)) (node (lf 3288719405) (lf 8781695141208057757862) (lf 1884262) (lf 3288719405))) (node (node (lf 87970460827784) (lf 12550815914) (lf 13872528070710125199448) (lf 87970460827784)) (node (lf 120407060603019) (lf 614415) (lf 3359031) (lf 120407060603019)) (node (lf 15637749897) (lf 122610379350219) (lf 3441023) (lf 15637749897)) (node (lf 63225610018867) (lf 1630362445917470794) (lf 63225610018867) (lf 63225610018867)))) (node (node (node (lf 13355786375) (lf 4094074931) (lf 139104127639725) (lf 13355786375)) (node (lf 86321931657363) (lf 175930450911292) (lf 1949918) (lf 86321931657363)) (node (lf 10805813401) (lf 6241820755) (lf 3277139) (lf 10805813401)) (node (lf 1053944578930204810) (lf 1135028616763703500) (lf 138548935098396) (lf 1053944578930204810))) (node (node (lf 5033385995) (lf 12953510069) (lf 1666395090623021106) (lf 5033385995)) (node (lf 100615582834823) (lf 127008023044231) (lf 3482023) (lf 100615582834823)) (node (lf 56628540203047) (lf 1540278906820018198) (lf 3424615) (lf 56628540203047)) (node (lf 1360113478899384334) (lf 1892455) (lf 138550948364346) (lf 1360113478899384334))) (node (node (lf 918828892453707914) (lf 864791196094234776) (lf 13724936101522781667380) (lf 918828892453707914)) (node (lf 3959660571) (lf 129206375243915) (lf 3211559) (lf 3959660571)) (node (lf 1035927981128999046) (lf 136903762043081) (lf 3375481) (lf 1035927981128999046)) (node (lf 4362477613) (lf 1908841) (lf 2064508) (lf 4362477613))) (node (node (lf 96767761809544) (lf 102816283967642) (lf 16712114409) (lf 96767761809544)) (node (lf 837755303000948874) (lf 50033618231379) (lf 3522871) (lf 837755303000948874)) (node (lf 58827831894059) (lf 122610245001371) (lf 100065759117336) (lf 58827831894059)) (node (lf 11289668611578937106450) (lf 131407546245347) (lf 11289668611578937106450) (lf 11289668611578937106450))))) (node (node (node (node (lf 1138823) (lf 102816485367955) (lf 131407411962059) (lf 1138823)) (node (lf 5570256915) (lf 33539064504349) (lf 14020102025498824900668) (lf 5570256915)) (node (lf 720662262378037388) (lf 12470404365078758055954) (lf 3375425) (lf 720662262378037388)) (node (lf 96218878664843) (lf 1810525) (lf 126454038577176) (lf 96218878664843))) (node (node (lf 13355901063) (lf 2007221) (lf 16040943847) (lf 13355901063)) (node (lf 1677910023) (lf 2654292) (lf 8658034753) (lf 1677910023)) (node (lf 368681) (lf 14564368595) (lf 3359067) (lf 368681)) (node (lf 11879686315) (lf 14967070935) (lf 119858981978166) (lf 11879686315))) (node (node (lf 11476787339) (lf 16711688375) (lf 134156727894226) (lf 11476787339)) (node (lf 819738705199775878) (lf 15638012103) (lf 3244315) (lf 819738705199775878)) (node (lf 96218610196615) (lf 999917878962176198) (lf 3539307) (lf 96218610196615)) (node (lf 792729753094504590) (lf 131407277777123) (lf 138551351017536) (lf 792729753094504590))) (node (node (lf 122887) (lf 33539064487963) (lf 139104664576213) (lf 122887)) (node (lf 3959644171) (lf 14832738507) (lf 3309867) (lf 3959644171)) (node (lf 1384615) (lf 1117012018828214424) (lf 3219847) (lf 1384615)) (node (lf 11879702697) (lf 136904835915945) (lf 138555109113976) (lf 11879702697)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 1071986469458493610) (lf 1105927)) (node (lf 10403111059) (lf 35738221977629) (lf 139104597410012) (lf 10403111059)) (node (lf 990879889489035404) (lf 133605361377491) (lf 3522881) (lf 990879889489035404)) (node (lf 129204227498123) (lf 139103053766869) (lf 102265050841116) (lf 129204227498123))) (node (node (lf 92919001325703) (lf 170427993702422) (lf 8657936489) (lf 92919001325703)) (node (lf 3691175955) (lf 14228750536) (lf 3195139) (lf 3691175955)) (node (lf 1482921) (lf 16443449557) (lf 3539291) (lf 1482921)) (node (lf 15906250925) (lf 194620672491619) (lf 138550679928886) (lf 15906250925))) (node (node (lf 13624500363) (lf 12953493657) (lf 133605831098546) (lf 13624500363)) (node (lf 1253401) (lf 1044953874296258696) (lf 3473695) (lf 1253401)) (node (lf 100617059360903) (lf 999917328870719638) (lf 3539313) (lf 100617059360903)) (node (lf 1071952929991475342) (lf 127008828350631) (lf 128657491050586) (lf 1071952929991475342))) (node (node (lf 95667109314694) (lf 1414163272302936090) (lf 1117027414004367540) (lf 95667109314694)) (node (lf 102814874558611) (lf 14832738445) (lf 3522863) (lf 102814874558611)) (node (lf 15637815465) (lf 1558296054712582170) (lf 3359103) (lf 15637815465)) (node (lf 864788446912544936) (lf 128108541313192) (lf 864788446912544936) (lf 864788446912544936)))) (node (node (node (lf 2617434119) (lf 1089971177462849682) (lf 8389501035) (lf 2617434119)) (node (lf 14161240211) (lf 68723570745373) (lf 139104597410012) (lf 14161240211)) (node (lf 19193348110) (lf 981902380739747986) (lf 3342661) (lf 19193348110)) (node (lf 129205167022219) (lf 139103053766813) (lf 126454307012636) (lf 129205167022219))) (node (node (lf 2885804043) (lf 12282388631) (lf 1666395641519816786) (lf 2885804043)) (node (lf 5838921751) (lf 127008023060679) (lf 3326211) (lf 5838921751)) (node (lf 30239724216359) (lf 48934106587159) (lf 3162467) (lf 30239724216359)) (node (lf 26941189316623) (lf 15705358563) (lf 126456320278586) (lf 26941189316623))) (node (node (lf 11611119757) (lf 16711688361) (lf 66528306159669) (lf 11611119757)) (node (lf 14563942553) (lf 7181262859) (lf 3195173) (lf 14563942553)) (node (lf 819750800968704134) (lf 66526426865689) (lf 3309941) (lf 819750800968704134)) (node (lf 35737416622121) (lf 1044962122311188646) (lf 1917034) (lf 35737416622121))) (node (node (lf 96766553849992) (lf 12550815898) (lf 1693423836756607080) (lf 96766553849992)) (node (lf 120409073885339) (lf 581647) (lf 3408183) (lf 120409073885339)) (node (lf 1400875) (lf 122610379350171) (lf 3473791) (lf 1400875)) (node (lf 32439284424723) (lf 1630362445917470762) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 10134610055) (lf 7852236853) (lf 130307900154029) (lf 10134610055)) (node (lf 99516339658901) (lf 1441222253865304112) (lf 8658067577) (lf 99516339658901)) (node (lf 106113677893785) (lf 7852433491) (lf 3342675) (lf 106113677893785)) (node (lf 1417261) (lf 995415378645057692) (lf 1425454) (lf 1417261))) (node (node (lf 10403029131) (lf 12282405017) (lf 134706483716307) (lf 10403029131)) (node (lf 118207768879239) (lf 126458200129735) (lf 3514795) (lf 118207768879239)) (node (lf 56628540137479) (lf 122610110882003) (lf 3457383) (lf 56628540137479)) (node (lf 1360112928808026126) (lf 57731273482279) (lf 119859653066816) (lf 1360112928808026126))) (node (node (lf 1171471) (lf 1116992775226982552) (lf 13724936103172250435636) (lf 1171471)) (node (lf 6107144219) (lf 129207314768011) (lf 3309863) (lf 6107144219)) (node (lf 1384489) (lf 119311441666201) (lf 3424633) (lf 1384489)) (node (lf 4362477609) (lf 8121032807) (lf 128658296356966) (lf 4362477609))) (node (node (lf 1812127763) (lf 35738222026805) (lf 16712114393) (lf 1812127763)) (node (lf 981870491076804746) (lf 63228026200147) (lf 3359035) (lf 981870491076804746)) (node (lf 58827026554891) (lf 999920078253867210) (lf 102264782405656) (lf 58827026554891)) (node (lf 11289920813158069854226) (lf 131407546245291) (lf 11289920813158069854226) (lf 11289920813158069854226))))) (node (node (node (node (lf 1204359) (lf 133603213615283) (lf 131407411962027) (lf 1204359)) (node (lf 5570453523) (lf 68723570860085) (lf 14020102025498824769596) (lf 5570453523)) (node (lf 990879889489084564) (lf 12470512451469814947858) (lf 3408193) (lf 990879889489084564)) (node (lf 129204361732267) (lf 68725718605909) (lf 128653061865496) (lf 129204361732267))) (node (node (lf 13356032135) (lf 1499191) (lf 16040943791) (lf 13356032135)) (node (lf 3691192343) (lf 1679561) (lf 1056833) (lf 3691192343)) (node (lf 434221) (lf 14832804051) (lf 3391835) (lf 434221)) (node (lf 11611234445) (lf 14967062742) (lf 1490998) (lf 11611234445))) (node (node (lf 13624270987) (lf 12282306713) (lf 134156727894194) (lf 13624270987)) (node (lf 963853893275631750) (lf 13490512009) (lf 3359007) (lf 963853893275631750)) (node (lf 127005338443943) (lf 999917878962176150) (lf 3285391) (lf 127005338443943)) (node (lf 1071953480082866342) (lf 128108608643271) (lf 1753174) (lf 1071953480082866342))) (node (node (lf 385039) (lf 32439015923739) (lf 139104664576181) (lf 385039)) (node (lf 6107127819) (lf 15906480331) (lf 3408175) (lf 6107127819)) (node (lf 15637749927) (lf 1794139) (lf 3375485) (lf 15637749927)) (node (lf 12953460911) (lf 128108608430249) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 1543626759) (lf 133603213598867) (lf 1062978719843958954) (lf 1543626759)) (node (lf 12013723795) (lf 68723839311925) (lf 16980541676) (lf 12013723795)) (node (lf 1812127759) (lf 120410953375891) (lf 3547567) (lf 1812127759)) (node (lf 102816082649227) (lf 121510733455517) (lf 105563585773596) (lf 102816082649227))) (node (node (lf 13490135177) (lf 170427993604118) (lf 8657936433) (lf 13490135177)) (node (lf 5838659603) (lf 1630279) (lf 3227907) (lf 5838659603)) (node (lf 1482925) (lf 16443482325) (lf 3342685) (lf 1482925)) (node (lf 15906218125) (lf 194621209362531) (lf 105565599039546) (lf 15906218125))) (node (node (lf 10537246859) (lf 16711688373) (lf 2007157) (lf 10537246859)) (node (lf 10268893333) (lf 1663051) (lf 3490079) (lf 10268893333)) (node (lf 127005875364007) (lf 1777753) (lf 3391859) (lf 127005875364007)) (node (lf 1450033) (lf 1071984270166999238) (lf 136354072559706) (lf 1450033))) (node (node (lf 10805698701) (lf 1414162721943142426) (lf 1135043461982617780) (lf 10805698701)) (node (lf 120407060603027) (lf 15906480269) (lf 3162419) (lf 120407060603027)) (node (lf 1384585) (lf 1558295504352788506) (lf 3383707) (lf 1384585)) (node (lf 1466419) (lf 136355079848104) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 1089973376486105234) (lf 7315742765) (lf 9597689991)) (node (lf 14161436819) (lf 1581121) (lf 3129472) (lf 14161436819)) (node (lf 19193315342) (lf 1089990970819895442) (lf 3457359) (lf 19193315342)) (node (lf 837765199746654346) (lf 139103053717661) (lf 128653330300956) (lf 837765199746654346))) (node (node (lf 5033287691) (lf 100617327796375) (lf 1666395641519816754) (lf 5033287691)) (node (lf 84023517546404981246148614) (lf 118210990497927) (lf 3350935) (lf 84023517546404981246148614)) (node (lf 56628003282983) (lf 1540279456911474758) (lf 3309923) (lf 56628003282983)) (node (lf 1360113478899417126) (lf 16242229475) (lf 128655343566906) (lf 1360113478899417126))) (node (node (lf 13758603405) (lf 16711688345) (lf 68727597867093) (lf 13758603405)) (node (lf 7969714099905612644488) (lf 129207314784459) (lf 3309861) (lf 7969714099905612644488)) (node (lf 1035927981531660455) (lf 136903762043093) (lf 3342709) (lf 1035927981531660455)) (node (lf 3288719401) (lf 1071984270166769830) (lf 1982578) (lf 3288719401))) (node (node (lf 96767761825932) (lf 12550750362) (lf 1693423836756607064) (lf 96767761825932)) (node (lf 120409073868947) (lf 183623408467982) (lf 3424567) (lf 120409073868947)) (node (lf 58827026571307) (lf 121510733439131) (lf 3506559) (lf 58827026571307)) (node (lf 63225878470707) (lf 1630362445917274154) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 11208351879) (lf 1482931) (lf 139104127393965) (lf 11208351879)) (node (lf 954862087250813074) (lf 175930450911280) (lf 1056893) (lf 954862087250813074)) (node (lf 12953329821) (lf 6241853525) (lf 3424599) (lf 12953329821)) (node (lf 4094009387) (lf 1135028616763703452) (lf 102266795671606) (lf 4094009387))) (node (node (lf 11476770955) (lf 16711606453) (lf 134706483716275) (lf 11476770955)) (node (lf 118209782161559) (lf 117661167575174) (lf 3547567) (lf 118209782161559)) (node (lf 10847144907794660253702) (lf 122609976631495) (lf 3359083) (lf 10847144907794660253702)) (node (lf 97318524510351) (lf 1612345848116297798) (lf 1572928) (lf 97318524510351))) (node (node (lf 3154239499) (lf 1116998272785121432) (lf 139104933028083) (lf 3154239499)) (node (lf 50031738724379) (lf 119860459298954) (lf 3326247) (lf 50031738724379)) (node (lf 3288670247) (lf 136903762043033) (lf 3449251) (lf 3288670247)) (node (lf 106114751783085) (lf 7047274537) (lf 138553901154406) (lf 106114751783085))) (node (node (lf 3422740499) (lf 35738222026797) (lf 136905574121688) (lf 3422740499)) (node (lf 981886983751221386) (lf 63228026216531) (lf 3391803) (lf 981886983751221386)) (node (lf 10994520702001000833034) (lf 999920078253867162) (lf 117657945423896) (lf 10994520702001000833034)) (node (lf 11289920815357093109778) (lf 130307900334283) (lf 11289920815357093109778) (lf 11289920815357093109778))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131a2f3c30d0689 0x17a628284c78ade 0x13a629d855f09d1 0x17622f5c1a705e1) (w 0x14122f6c5d307ba 0x3a408945ef8ade 0x143625f850c8be3 0x133c14f84bd0a15)) (q (w 0x17d606c82748be7 0x16ca2aec55f0ab9 0xecc1e745f781d2 0xd761ae82ac8bf3) (w 0x16d2239c3dd08e5 0x125a2fdc5cb01d2 0x15b2260c4c10ada 0x15bc27e45fd8ade))) (q (q (w 0x14f625d853c89fb 0x125c2fec5fd0ab5 0x18062ad84748bff 0x1522301c16707dd) (w 0xab2302c56d0ade 0x12fc26842f185e2 0x181e0c881cc89a3 0x9ca304c13b036d)) (q (w 0x76414f460b8416 0x183e2bb84968c1b 0x1332308c4cf097a 0xd2a309c4eb0a96) (w 0x3a408a4615817a 0x18660bd81b88c2f 0x13ba30dc20f0015 0x4a40fe84d30ac6)))) (q (q (q (w 0xa66141829889df 0x121230ec22508dd 0x187e24e8459050e 0x18860eb83e10861) (w 0x1334311c5f50229 0x45a312c4eb0976 0x87c1084627814e 0x18ae0d4848e8c53)) (q (w 0x112227ec4fd0a09 0x934098462d88be 0x145e2a585168c5f 0x13da28cc5330a31) (w 0x15bc29244b98972 0x13fe2b584fe89ef 0x12842ed45258992 0x13de27b85668c63))) (q (q (w 0x125a319c4b70a29 0x6b415145738ae6 0x94c31746358926 0xd761ac835c8c5f) (w 0x13aa31bc14f038d 0x15bc27946398976 0x15be25e84f889e7 0x147a31dc4cf045e)) (q (w 0x12e4265451f8abe 0x133c2b782308c7b 0x13ac2a585748adf 0x6ee0dd863f892e) (w 0xa8a276c4bf09d9 0x53c11c464183be 0x19161c882ac8c87 0x133a323c56b0ad1))))) (q (q (q (q (w 0x77c09844bd897a 0x192e28882a48c93 0x12de09484b709b1 0x192226cc0430399) (w 0x124139464983c6 0x63c005464d84ea 0x71a328c59d0c9f 0x64420646538322)) (q (w 0x195e22f84468cab 0x170a32cc56b0a4d 0x11fa2e1c4a1093a 0x145c266465b88be) (w 0x197e24e85d88cbb 0x1762330c4a30bb1 0xa8a331c5bf094a 0x45a332c59d0c92))) (q (q (w 0x12ee27584bb099a 0x13ae14182810b35 0x125c14e85ef0ad9 0xf0e1ee83c28adb) (w 0x9da2f9c5f3022d 0x136624c818f09b2 0x1722333c3ab0ba9 0x15da334c59301ba)) (q (w 0x133e267866b8a66 0x9ca336c611022d 0xe242e4466f8402 0x972338c5930bb6) (w 0x1542339c12b025e 0x17bc29f45518abe 0x169409d85ca8a7f 0x19d62ad84788bdf)))) (q (q (q (w 0x9aa33bc21f04e9 0x12a227ec29b09fa 0xc26986798ac6 0x5dc0be867b8252) (w 0x5f62b5854e82ef 0x12a625584a90005 0x66a255c4510871 0x12fc280454f834a)) (q (w 0x1240258410897f 0x11402384108a03 0x19d61ee86748cfb 0x124233fc1f70b65) (w 0xe343224681889e 0xe0a322c37d071b 0x11b2341c0f7061e 0xddc13b4685865a))) (q (q (w 0x1a262a585428d0f 0x1502345c17b07ed 0x12fc13445418ad6 0x1a3e20a84888d1b) (w 0x14ea348c30d0705 0xa2c2c7453b8abe 0x8c013834c8abf 0x1a5619582ac8d27)) (q (w 0x96a34bc12b04bd 0x5c41f64699843e 0x1a241fb43ed88fe 0x1a760b281588d37) (w 0x19e4288469f8472 0xed2288c2a50006 0x19ea33cc429084e 0x972350c1f103ea)))))) (q (q (q (q (q (w 0x111a351c2a302d2 0x82c11c46a58752 0xe7c15583a08d4f 0xe861058274873f) (w 0x1852354c30d068d 0xcbc222461586ba 0xfa41ad847e8d57 0x1ab60b8847e87d3)) (q (w 0x1abe1a682c3068d 0xdfa358c2ed00e9 0x44a359c38305ca 0x82c22646b58152) (w 0x1ae62b584c88d6f 0x11de24b85fd08ed 0x19642b845fd88a2 0x144235dc49706d2))) (q (q (w 0xecc22246bd85a6 0x1496292826c8d7f 0xdfc1be804b05c1 0x8b431e81168d83) (w 0x1284148829a8d87 0x884220846c8d8b 0xfe4133843a8d8f 0x1b2e20a83f28d93)) (q (w 0x6e00d82c70061 0x1ae429346cd82de 0x3a41b685f10a4f 0xc0417d85108d73) (w 0xb4406e836c85f7 0x150c2a585288603 0xb441fc83690a53 0x150e06d811286d3)))) (q (q (q (w 0x1ec03b80170061 0x125c26781148a97 0x111a367c067099f 0x184408946d18416) (w 0x18f631e822c8da7 0x15ac36ac571092d 0x1b6624286d78ad2 0x148236dc05d0cd9)) (q (w 0x19ae19c84970cd6 0x18442f846dd8562 0x1b5e36b84828dbf 0x15a62b4856b0ae1) (w 0xa922b5c40104e5 0x14cc29045158a2a 0x125c2b484888a43 0x15c60ca861a8ad3))) (q (q (w 0x9bc370c4bf0af1 0x143c27d46e3892e 0x125c116857909f7 0xd1401283468a1f) (w 0x1b9416083448dcb 0x15d62ba84968dcf 0x125a374c0b50225 0x11e22bbc577093e)) (q (w 0x181424b45ff8bfe 0x1bae1ee83be8c0b 0x961ec80250471 0xf42376c4250935) (w 0x1bc61f286ef82ca 0xf62379c0b50459 0x1232301c3cf0c06 0x3a413746f588be))))) (q (q (q (q (w 0x1be615783488def 0xa9237dc0e906d9 0xb5c1be45138a26 0x1bfe1d484448dfb) (w 0x1114226822108dd 0xa9431984de8e03 0x137e22f848e854b 0xdf2295c5330a55)) (q (w 0x1b8424b45338656 0x102402682de8c67 0x18cc13546e18816 0xabc05083488e07) (w 0x1a461d286908e0b 0x1882239c4a308e5 0x12cc00146218946 0x12d625a80028967))) (q (q (w 0xa256c4ad0005 0x12c400144af895e 0x12c626981288007 0x4a2269c4d50251) (w 0x15e424b412989ae 0x13562b18534892f 0x12b226bc56309c1 0x159426944ad8aca)) (q (w 0x12be2ac84ae89a7 0x12ca001c5470005 0x14c428944b38a62 0x12d628184b489c3) (w 0xa62281c3290d8d 0x43c17b42998942 0x147c28b836f0676 0x1b542b985750cb2)))) (q (q (q (w 0x14c611a86288a27 0xb0229ac4c10c01 0x29c28745478042 0x3a4168836e8ab3) (w 0x159632c86d48ac7 0x111a2bcc2d10d75 0x66235dc315012e 0x12407e46c78092)) (q (w 0x1c2604a82748e0f 0x452385c4c10a09 0x12cc278470d8a4e 0x1c4606d826a8e1f) (w 0x1ba219bc2b1066d 0xc9c355471381ba 0x111c194844c8d57 0x122427b836c8e2b))) (q (q (w 0x1c5e145838901be 0xc0238cc5650601 0xbe437f471b8712 0x1c7623784488dff) (w 0x147238fc70b053d 0xbe42244721896a 0x1a9c0a5825e8e47 0x1c9e02e81148e4b)) (q (w 0xdfa352c1ef0d49 0xd32394c0d905f2 0xc0c35e472b8622 0x1cb605386d28607) (w 0x108a397c70b0535 0x2a398c4110352 0x113c21a4733803e 0x1cd6054866c886b))))))) (q (q (q (q (q (q (w 0x9d239bc0d90dd1 0x841a6473983de 0xe5c1cc82ac8e77 0xd1404883168e7b) (w 0xbe41b540918696 0x1d0615a83ce8e7f 0x10222fcc4250bf1 0xc2c22247438766)) (q (w 0x119c223474588ca 0x1d2617382e08e8f 0x126a3a5c11f0545 0x3cc348474d874a) (w 0x1d4622784468e9f 0x1d4e1ec82c507a1 0x1d56248844104e9 0x9d23abc2f50671))) (q (q (w 0xb94370475981ea 0x123a3adc3b30e86 0xaec1a5475d887e 0x1d860f7822c8ebf) (w 0x2623b1c0f104ed 0xa0c2b640998136 0x1c2604b87088137 0xab23a8c3a90ea1)) (q (w 0x5521c7c393071e 0xe4e1e883cf004e 0x1d9611c821f042d 0x1d9e1ad83570559) (w 0xa7a3a0c3e30e81 0xd8415647698a1a 0x106c249436186c6 0x1dae20c82ac86c7)))) (q (q (q (w 0x12423b6c2830535 0x1064249476f88d6 0x9dc04982148ee3 0x135c0bf477384e6) (w 0x82411c44d78962 0x1dde17c83488eeb 0xc0a3bcc20104e9 0x11f422342fd85fa)) (q (w 0x1dee0c582728607 0xc4c226477d8416 0x1e0605381128eff 0x1e0e17582e706f9) (w 0x1d9a3c2c3910de9 0x1e1e18683a50f06 0x1e2623182070891 0x1e163b387870f09))) (q (q (w 0x1112038c05500e1 0x1406246bb8d76 0x1e2e215849a8f0f 0x123a3c6c0d90229) (w 0x140c24a478f8836 0x1e4e154839c8f23 0x1e560ed81dd096d 0x18ba3cbc0b5022d)) (q (w 0xd1a3ccc2a303d2 0x11123cdc3110182 0x9ea3cec30b08c2 0xb24301479f841e) (w 0xaac21047a1879e 0x1e9630d82748f47 0x1ae233ac4c10ce9 0x29c36146b9814e))))) (q (q (q (q (w 0x1ea623384908f4f 0xc0606e870d0601 0x123a386c0230189 0x63c13b47ab835a) (w 0x122614584888f5b 0x1ebe07080e50969 0x1ec60e881d50961 0x1ece07180e70965)) (q (w 0x4a23dac27d0535 0x9da0e8c1d103aa 0xc9422247b781ea 0x1ac0e54325865a) (w 0x72c2a781cc8f73 0x1eee0a383d08a9f 0xb7a3dec20704e5 0x1efe208840b05ce))) (q (q (w 0x9d23e0c1e90545 0xb2c2a547c3841e 0x124a0b9c07b02e6 0xecc39842cb835a) (w 0x118c22347318e86 0x1bfc3654463840e 0x1d0e0a381c68dff 0x1f1613b809304e5)) (q (w 0xdfa3e3c2210429 0x8423e4c2ad0656 0x1f2e22684450442 0xd341a382c30581) (w 0x1132187c30f0f9b 0x88422647cf861a 0x11323e8c30d088a 0x1f4e18687d10422)))) (q (q (q (w 0x5523e4c6b30f91 0x1f561e783d902ce 0x1f5e2d9817b0ba9 0xe723ecc2eb0845) (w 0x1f6e248848f05d6 0x10e23eec1f70871 0x13b40db47df82fa 0x1f8e0fb822a8fc3)) (q (w 0x1f9616482c50695 0xf62202c4050a65 0x1f22299c01f0042 0x1f261a68347056a) (w 0x9a23f3c13b0ba5 0x124a143c1f1050e 0x105424247e9883e 0x1fb622f86d08fd7))) (q (q (w 0x124220cc419091d 0xdc424846878d0e 0x1a1c1fe849b0fdf 0x1d9c35d8629091e) (w 0x111c22280970832 0x4c21fec32508be 0x1ab410f84198f1e 0xff622f844707fa)) (q (w 0xb9e20582e70821 0x6f225dc4bb0379 0x19c336463f8c7e 0x6ea35dc0a70d0f) (w 0x1f9c2d341bb8276 0x1fc6253860c8fcf 0x169a3f9c0a70be5 0x2842ce80670d86)))))) (q (q (q (q (q (w 0x1a3634684968d87 0x5fe0bf84b309c9 0x1cca3fac4990d81 0x1cce0e481c70086) (w 0x60c3fbc2770f8a 0xddc19383168ff3 0x123c197846c8ff7 0x8e23ffc4930ffb)) (q (w 0x187205dc14d0176 0xafa400c4470e2a 0xecc1e842bf8ea6 0x5a40b281c69007) (w 0x106c3fe8362900b 0x201e19383148ffb 0x123c404c2eb0841 0x2036315880b8922))) (q (q (w 0x203e0e681870a9d 0x109c0c3841b0815 0x204e0c182769023 0x111a40ac21f04e5) (w 0xb4438b48178cf2 0x12dc29c83ae8e2f 0x206e18887cc9033 0xb8240ec2af05ed)) (q (w 0x8e240fc3830d66 0x9540984821829a 0x1efa412c24f1047 0x10941eb4827884e) (w 0x19dc10a82749053 0x20b61d585a89057 0x2022023c0470d21 0x2026248848f0322)))) (q (q (q (w 0x209a417c225102a 0x109c30348278322 0x20c60c884108c0f 0x2012391c44f0e45) (w 0x25422448338322 0x89440548358f86 0x201e1bb8806906f 0x20e61a386e50189)) (q (w 0x71241dc1450f71 0x8c0e5483d80d6 0x6b40e3483f803a 0x66a420c4990352) (w 0x2014421c1cb008a 0x21160b481650256 0x3ea423c3dd0861 0x11ac24740fb8096))) (q (q (w 0x1b542a083f49093 0x2136168836c9097 0xc5c04880070581 0xc5e0bd83f48123) (w 0x213e16482c30bf1 0x16a3e4c3a50f91 0x1e403a811f007e 0x176a01fc2a7058e)) (q (w 0x18c42df405b8cbe 0xd4e1a98582858f 0x25c10b46318bb2 0x113210bc2210882) (w 0x18c42e3422185f2 0x214616885e28cbf 0x214e1a282c50dcd 0x126a022c045038d))))) (q (q (q (q (w 0x1140e54855884e 0x5b40b381ca808b 0x21660a3813090af 0x10a424d485b876a) (w 0x1fee04a87fa90bb 0x19522f3c3a50bcd 0xd4c2e34655884e 0x1a3e24f868e86a7)) (q (w 0x20823a1c4290e85 0x4bc3fe48218186 0x20be097882e8ffb 0x17f23fac4270fe9) (w 0x1c06545fd893a 0x83c41a40c98192 0x1cc621287308197 0x26a3adc4250eb5))) (q (q (w 0x6a4210409b8942 0x1c542378446906b 0x1cee00e873a90bf 0xf02430c14d0ec9) (w 0x6a40cd48638756 0x1f32432c1c7008a 0xac42ef486785f2 0xf443a983ee90d3)) (q (w 0x177c1ee85e490d7 0x102c173842290db 0x17741ee85e090df 0x21ce0f1813090e3) (w 0xfe215fc2bf07b1 0xca41a3487585a2 0x21de04680fc8653 0x9d243cc23304e5)))) (q (q (q (w 0x1b1c13a487b811a 0x21f6097866f0d8f 0xfe2400c20b1001 0x6a413945298a52) (w 0x21e643c81c490ff 0x173a440c2010261 0x135a2e7c5990712 0x12c07e44d7833e)) (q (w 0x1baa441c7c504ee 0xf7423a48858756 0x64421387f6910f 0x222e04a844c9113) (w 0x1b92446c30d0889 0x3d41c0488f861a 0x224e290833a9123 0x124241bc12f106d))) (q (q (w 0x1a52281c5030ff6 0x1a561a3834d0586 0x11b244ac3770629 0x1e8e40587ff0f46) (w 0xed433c82bb07ad 0x1e8c0d687fe912f 0x21bc0d6840a9133 0xdac391848690df)) (q (w 0x183c260852b0ace 0x1c8e0fb822c890f 0x201640a88050261 0x8fc44dc2490261) (w 0x183c28c82f6913b 0x1240268690913f 0x22860c187c48d23 0x1642451c2410261)))))))) (q (q (q (q (q (q (q (w 0x45430b88a581b6 0x22a616885c8914f 0x15fa452c0e91149 0x16aa2bfc0b5014e) (w 0x168a455c59f02f6 0x15ee2bf857b0152 0x15fe09d80a70b09 0xfda2d1c13b0fc5)) (q (w 0x125a456c413059e 0x1a541bf47e18fc2 0x22be1d2830d0d66 0xbda458c49f0ae9) (w 0x2d411748b380ce 0x22de06d8780916b 0x1a9245cc1630399 0x11d411583c1089e))) (q (q (w 0x1a962ae84b90a76 0xa7245dc2070e8d 0xe40c0429d83b2 0x108a01cc26904d6) (w 0x19c08b48bd85de 0x23060338114917f 0x171a461c05f0965 0x164a462c3a5016a)) (q (w 0xbfc3ee48c78d8a 0x23260b481ec8fbb 0x842465c415062d 0x5ac0f648cd8012) (w 0xa8a039c07700e6 0x8cc0e3416b83ce 0x62430541ed84e6 0x23461058448919f)))) (q (q (q (w 0x1a5a469c08f068d 0x53c4204697825e 0x235e035861a91ab 0x155a46cc0450396) (w 0xb7420848db8f2a 0x6e4008814091bb 0x81413a41b7836e 0x5600a813e840b)) (q (w 0x4fe1e8885710d5 0x72242bc18f04e5 0x1a241fa48df8326 0x238e29982be91c3) (w 0x12a2319c63304d9 0x128439748e581ca 0x28433648e78506 0x105447088b091d3))) (q (q (w 0x23b6074870291d7 0x23be22687150629 0x72a478c16302b5 0x210c3a148f380ba) (w 0x23de05884a891eb 0x112247cc1e70e95 0x129438f473f8e7e 0x23f6263811491f7)) (q (w 0x23fe36982650a1d 0x124a22ec31d08b9 0x117c24849018352 0x24160fb87029207) (w 0x221a483c1cf0e3d 0x12f445b49098946 0x243605881169217 0x243e0de810f0461))))) (q (q (q (q (w 0xc5e18b87510909 0x4d425880e111c9 0xa1c48782890272 0x13ec27686e304d2) (w 0x23da134c497097e 0xec41e04287815a 0x1a360bd868c8513 0x117621b845d0875)) (q (w 0x1242191c32308b5 0x18c4614751871a 0x239604b82109187 0x23de1d788c30a6d) (w 0xf5208cc6110231 0x6e2414c8290772 0xecc15f46138c26 0x6940d6840c9223))) (q (q (w 0x2456112848e9227 0x11ae097846b1015 0x1d1a306c70b0c19 0xc8422d470b8406) (w 0xfe2190c47508f2 0x1b3a1fcc6d50a82 0x19c30b445b81d2 0x221e252888688f3)) (q (w 0x7fa345c2d10d15 0x63c3b141ff8e1e 0x7b60c181ec8e1f 0x3ae25784c501d5) (w 0x2302262c1a904ed 0x17a408a476389a2 0x6d40e5859c9183 0x6d60e7805d0266)))) (q (q (q (w 0x1672041c08303fd 0x18f437449178d0e 0x1074206463d816a 0x2466367859c883b) (w 0x167248dc2730306 0x62c20e491d9026 0x247e033859c883b 0x9d2490c10104e9)) (q (w 0x7840e4492386ea 0x2a445f49258306 0x7940a181ca924f 0x24ae0b183929253) (w 0x4c2496c6810871 0x24c6123892f847a 0x124a363c6c704e5 0x129c2df49239246))) (q (q (w 0x13420187489267 0x100e16e840c809b 0x4c410584c50ffd 0x28434344c584ea) (w 0x131609584c48e93 0x23f249ac2c10691 0x1cba47ec50501b2 0x7bc38148ff91fe)) (q (w 0x164c06d84ce926f 0x24ee0bd86329273 0x9da49ec87f0261 0x1c07e493f8312) (w 0x1c07f4941800a 0x3a42cf4943800a 0x251e1cc87e8928b 0x183205bc4c3016d)))))) (q (q (q (q (q (w 0x3b400544c3894a 0x10324a4c0f101db 0x251c0c5841b05be 0x1bba4a5c3a50932) (w 0x185a377c49902e2 0x129c38f494d897a 0x16744a7c1d90e3f 0x238e24c88e292a3)) (q (w 0x24c23dfc4990f7d 0xbf41b549538efa 0x81c13a42fd86da 0x255e1ca849292ab) (w 0x25660fb82ff0875 0x111422380970c51 0x1114472844692b7 0x1d763ae827292bb))) (q (q (w 0x8c24a8c9510b7d 0xb9a4afc27303de 0xdcc24942e78ae2 0x1bde0bd86f68ae3) (w 0x1bea4b0c0a1122d 0x120a294c17b0a52 0x694098496389ee 0x218e09d886292cb)) (q (w 0x4520ddc0670375 0x127c2ed496781b6 0x24f649e892292d3 0x4c24b5c24d12a1) (w 0x25ac12981e983d2 0x254409089510546 0x4bc233880a92d7 0x9d432680fc92db)))) (q (q (q (w 0x1bc624c86f092df 0x21324b8c11f0f81 0x3644b9c1150a4e 0x25de192870092eb) (w 0x17424bcc23b1145 0x25e24bdc5bb01d2 0xf2c1da497d8efa 0xf2e35382451002)) (q (w 0x25fe06080c30015 0x1d9411c80970f91 0x1d963b282390126 0x25023e4c20110f9) (w 0xd9243ec10106ee 0xd3416183c90e8a 0x1eac4054981868e 0xd3416183648f57))) (q (q (w 0xf403a42c3868e 0xca4236403d8086 0x1c2c45143298d0a 0x182c215877d080e) (w 0xa8c43e800a88db 0x1a5424846858926 0xed440043298652 0x254342470b8efa)) (q (w 0x1adc13a81a50352 0x1a1610588cf0c16 0x159c2a081ef062d 0xc5e26086d50d1a) (w 0x1a362c680dd0b61 0x1b5a3f5c4510fd5 0x1a2c2cb487d882a 0x101419245918b22))))) (q (q (q (q (w 0x1016186888f0586 0x223a2cbc1af1179 0x3c449f468b874a 0x22f624c8928911f) (w 0x201243dc08f10f5 0x128c423493f8cf2 0x131609784c4908f 0x4c24a5c88f1295)) (q (w 0x6a4098466f8cde 0x26160d281989307 0x1f324c3c7fb0d29 0x1752202c30d080a) (w 0x105418b4989882a 0x249c2c143178516 0x171c121849709a2 0x9dc0d487a2924f))) (q (q (w 0x1bb42e9498b8ffe 0x1814423498d8baa 0x3c40054605882a 0x6da4c7c2770f8a) (w 0x115c0dbc17b054a 0x11dc43683e107ba 0xa962ba86390bfe 0x232c310861f1031)) (q (w 0x17b42ff4457882a 0xa8a1a9c3530c3f 0x206611d860b12ca 0x21b624d84290b39) (w 0x26460a184270ca5 0x175a4c9c2090015 0x21aa4cac5db0bfa 0x26660a789978852)))) (q (q (q (w 0x102a337c1910cdd 0x249c2ce499b884e 0x90c1a985d8933b 0xd4e493859d10ba) (w 0x18162ed86050ba9 0x175c2ed87eb0ba9 0x11442f685348fd7 0x14d62eb85d90bb6)) (q (w 0x82c1da87c910bd 0x14d24cfc53512fa 0x267c42a83b51002 0x2686227888c933f) (w 0x115c1aa8125036d 0x16d42ee8585054a 0x159c2a086050bbe 0x130436a84ed0a92))) (q (q (w 0x89c324859d092e 0x8ec29a8433133e 0x16ca092c1cf0486 0x12242c941b7933e) (w 0xa8c20a811f0ce2 0x159c23a844f111a 0xd4c0db84c10ab6 0xf740928535076a)) (q (w 0x4962e985db0baa 0x122424289a10b9d 0x4c20dbc5990516 0xa9611d824112e2) (w 0xd4c2608567036e 0x17942f084150b72 0x267c1da8535024a 0x6de42a859c824b))))))) (q (q (q (q (q (q (w 0xa221eec1870391 0x138425b8537026e 0x156c23a84590a2a 0x22c426083550a7a) (w 0x160c2f68675033a 0x8ec1f885d30262 0x167421982410486 0x176c092853510aa)) (q (w 0xa4c25b41258bb2 0x159c28a86210fd6 0x67426083550a92 0x160c09884150bfa) (w 0x8ec2ea85930bae 0x16742ed82410486 0x266209bc1250dda 0x1bb41dc81370482))) (q (q (w 0x233c0054137824a 0x1f2406180c10262 0x126c21483cb0482 0xc5c2ea42898dda) (w 0x167437685930b66 0xc5e186837c8527 0xa4a1e5c28b0e21 0xd4c09281370512)) (q (w 0xa94092885d0bb6 0x4de022897e824b 0x502092c1250bb1 0x134c27784db0002) (w 0x68c10d815f0003 0x186437b826d037a 0x133427f863902f6 0xca20afc0e90992)))) (q (q (q (w 0x260c13982350a06 0x1e8c3ff812b083e 0x25e2144c7c91316 0x267414482938ffa) (w 0x11b424d4289824a 0x2a152c1250512 0x10c450832980d6 0x4c44c5898310f2)) (q (w 0xa8411d82410ffe 0x26421a9c2a5024a 0x115e3fe866f03c6 0xd4c151823b1131) (w 0xd4e09282a508ae 0xed43a381831145 0xd4c42a820b0c16 0x1e2a152c125054a))) (q (q (w 0x1bda149c1250526 0x284202435383de 0x134423c81170b92 0x1e3c22784750ac2) (w 0x176409885ed00ce 0x8ec12182410b66 0xa942ce89270f16 0xa4e09282930936)) (q (w 0x174a202c843038d 0x11b62ec84578cea 0x1442244c23b0cc9 0x45405180a500c2) (w 0x164a269c0db0a86 0xd5426984db823e 0x183c25e82430b06 0x11b415285d90b66))))) (q (q (q (q (w 0xa4e14981b30912 0xd32152c8bf0b39 0x1a141e4897f087a 0x1240cc880d133a) (w 0xa24105860b04ea 0x49414986ed0936 0x172409987648513 0x1a1c30b81bd0142)) (q (w 0x125c25e84ed00ce 0x16742d9817b0c1e 0x19c0af8478869b 0x9bc142800082bf) (w 0x47c2c980db04da 0x18e40dc81d703a6 0x12ec26484cd09fe 0xc344c080a1022e))) (q (q (w 0x90c033815f0b92 0x5ec1a684330936 0x1674493898d0b66 0xa4c1dd82270512) (w 0x90440c4001824a 0x49611d82a31132 0x8ec12081e90545 0x6149885d0002)) (q (w 0x11a0dcc1830261 0x11e34881c90e66 0xb0a142c06911bd 0x8340608449065a) (w 0x1a9a144c3110f36 0x30434f42938d3a 0x1a743ba434d8412 0x122646d832088db)))) (q (q (q (w 0x2372066c0cd0585 0x1122161c4270326 0xe541bf44d38616 0x140e02e88e889df) (w 0x1dfa03bc12300ed 0x109c1424511841a 0xd361a6800a850b 0x182a29ac45b0b39)) (q (w 0x24c44545378092 0x15861d588748127 0x8822b3c6ab0735 0x142c14d422183de) (w 0x7340b481b88a17 0x9c1a545998396 0x16e60c7827a8b6b 0x1132269c46509a5))) (q (q (w 0xc3a2e7c20d0622 0xb641be430f8182 0x1816099804485b3 0xee4005897f0e55) (w 0xb6616c86c08c73 0x1022218c1d90861 0x111a332c2e505d6 0x112a337c6ad0d32)) (q (w 0x27a225c327065e 0x654005408b8116 0x178c42685d08d0b 0x1a662b2884c8d23) (w 0x1a441b5868f0b99 0x1c5a2e6c6470cb2 0x17042e28415093e 0x141a34ec58f0b7a)))))) (q (q (q (q (q (w 0x3a41b545cd8b9a 0x149e2f885270d3f 0x17542c188a90d71 0x29c36f46b98b4e) (w 0x121e49b84868d83 0x1c4615382a90735 0x159a31fc13b0c7d 0x159e3ad83b305d6)) (q (w 0x196430b82f30df5 0xe1424b86d509a2 0x1a6634c85d48e2f 0x1cae17c85650d3d) (w 0x1d1e003808f1269 0x37e14580df090d 0x14c2145c3110421 0x258c4264487811e))) (q (q (w 0x13dc4264765882a 0xf1c22244f78d1e 0xd4c223468f88fe 0x14a429683a9097e) (w 0xd4e07482d1109a 0x1114223824f0515 0x127c38b428b848a 0x1c5e34783448a53)) (q (w 0x14a62ed85290b91 0x17223bfc2d10d95 0xadc30a478b88f2 0x1f262bc85d48c2b) (w 0x1fae2ea88a90df5 0x12f41b682f3114d 0x3a436a860f0cb2 0x2354247480d870a)))) (q (q (q (w 0x26640988239087e 0x8f405f8247029e 0x18ec089481992d6 0x15962b287ea9087) (w 0x1fae2e483850cc6 0xa7c13e85ed0911 0x12262ec84810536 0xecc17587450739)) (q (w 0x1cac35f48798eb6 0x14a41c2875b0916 0x14342ad84888917 0x16fc24584970982) (w 0x1fac29484330cc6 0xa9c3c944898b92 0x2843bb869e8917 0x1afe30786df0a56))) (q (q (w 0x1c5c395c3270fb5 0x14a4244845f0e2f 0xed43a287da8eb7 0x122422f875b0eef) (w 0xc44298475b8a52 0x1f941da8853088e 0x9843ad873d07c6 0x14a4244845f08fe)) (q (w 0xc9c22f87da8a63 0x1e4e29385c88eb7 0x1d6c39e87e50142 0x14c4376885305f2) (w 0x122422f847f070a 0x121c31645318a52 0x1a3c1a4475b8682 0x1d6c22f872b0d1f))))) (q (q (q (q (w 0x1cae22f877704c2 0x16742ea83530b91 0x4c431587ab038e 0x111c4ad8233043e) (w 0x1cac39e83e3076a 0x11fc3568261070a 0x1264294848908be 0x21e41f643538a62)) (q (w 0x1afa298c45f0916 0xb142e485bf094e 0x11fc1a985310e7a 0x14a41c2848908be) (w 0xd2c01187d486a7 0x10941d982b50ea6 0x198440685c88913 0x14c447c85348a63))) (q (q (w 0x14c62e4866106a6 0xc9c1a2875b0691 0xbac1f183c7055a 0x4c43c784df076a) (w 0x11fc356828b049e 0x9841a9853108be 0xe142b2428b8a52 0x21e430f43458cc2)) (q (w 0xd1433085d9069e 0x115a1a9c5290516 0x19841a9873d109e 0xa2c1a783450bb2) (w 0x1f6a1a2c5c90a52 0xd14294845f0656 0xd6c294873d0516 0x245a145c28b068a)))) (q (q (q (w 0x12942e24345814e 0x1b421a9c5c30bca 0x113c37f435b8c3a 0x1b5443e85790a82) (w 0x16d414943c785a2 0x3743c044578d4e 0x14a6033863e894b 0x9dc298c2070371)) (q (w 0x20e229ac1011242 0x1c3c3d2456591a6 0x9dc29882748b6b 0x170e0a887b88a63) (w 0x1a9a2f2c2f90df1 0x3b230fc1530186 0x12630583a10092 0x6ec2d346bf8c3e))) (q (q (w 0x81c09841bb8ba6 0x14d415146f98d8e 0x1c3c07685b48a6b 0x176c1e385d481db) (w 0xd0435345b586a6 0x16d61c285b48dff 0x741f281b90399 0xaec0a8834907ae)) (q (w 0x763c480ed0852 0x9cc0ba83690ba9 0x7417c84430752 0x7840d8401d870a) (w 0x225c1f281310306 0xbb43c480ed02a2 0x743b3833d05d6 0xf6200ec5b310ba))))))))) (q (q (q (q (q (q (q (q (w 0xda621482bb02a2 0xa2c2d9801d01da 0x186a00ec39f0b6a 0xf96139827701e2) (w 0x16fc3bf853f0fe1 0x16741d485db0baa 0x1d8c296453f803a 0x14b61c280d906d6)) (q (w 0x26242ed470f84ea 0x1d6e220866e8e57 0x62409882591072 0x1f0c13a82770c36) (w 0x1d8e2d984631292 0x2f4296875b04e9 0x1d8c372875f05f2 0x16cc35f85b30b3a))) (q (q (w 0x1afe44781308a5b 0x1c3a3adc9490f49 0x8c1a482f90882 0xaec30f83d90cde) (w 0x1afc3ad859d0b66 0x14b424c896b0de2 0x1fca011c5b308c6 0x169c2c181d900ce)) (q (w 0x29c45f452d8b7e 0x14b6296859c8e1f 0x1d6e163835f0092 0xb1c3ad861f0a59) (w 0x82c181452d86be 0x16cc29680228607 0xa2c2da801d0a7e 0x16ea00ec5c9073e)))) (q (q (q (w 0x8e02d85b7078e 0x9dc33b81890261 0xa8c0b489490f4a 0xf5c0b883ee8a5b) (w 0x16cc07682bb02a2 0x47c29643ef8852 0x741c2828b0046 0x19cc37c452d873e)) (q (w 0x66229fc2a302d2 0x14fc08082770ce6 0x14b4002861f12d6 0xe1438883ef0046) (w 0x172400e839f0516 0xfbe32088248047 0x14b612a85310202 0x20940d2897504ed))) (q (q (w 0x1754033811f0546 0x14b429fc59d070a 0x7401185c90b66 0x1f2200ec39f0516) (w 0x1c0417c805b070a 0x172400e83b50d56 0x176c16383c68047 0xa8a1e3c3850baa)) (q (w 0x192429a452d8202 0x118c1e3853f04aa 0xed41cf828b0b66 0x762e48023003a) (w 0x15f2011c28b0b65 0x73c3fb43c78c4e 0x195229fc8fb0a6b 0x8b22dac2eb05ca))))) (q (q (q (q (w 0x174c2d386eb0e0a 0xd4c2b9853b0972 0x19243fb43538bb2 0xea40f7820706a6) (w 0x1aac19588d10892 0x16d41cd8327065e 0x740c884270ace 0xcac37343538046)) (q (w 0x15fc1154627864e 0x169c2b984b90a1e 0x21c16981fe8aff 0x25241b5836d001a) (w 0x10cc147827501b2 0x176c2df829b03de 0x13042bf86590a0a 0x16744b5805b0daa))) (q (q (w 0x8c1cf828b070a 0x21e00e856706a6 0x1cfa0ffc11f0d45 0x9d435180d9044a) (w 0x7fa169c3851242 0x1964169836b840e 0xe7c043896b0daa 0x21e02d83530046)) (q (w 0x1a9c1b28149125d 0x6541a6897f08ae 0x182a169c41d081a 0xb94169834d880e) (w 0x189c1cd835b05d6 0xb4e00e85670e22 0xd6e193832f11a1 0xdb6353801f00e5)))) (q (q (q (w 0x248420e83410526 0xbb41cf82d30932 0x1874468839b05ca 0x82c00e856706b6) (w 0x8c1a9808712fa 0x10f41f64087803a 0x73c3a542d38dce 0x1aec2c141bb8376)) (q (w 0x1ab412d42ed8b4e 0xd4e193832f0f12 0xfb22fac2070be9 0x1c441cd8767065e) (w 0x167416382ec865f 0x16cc19785b512d6 0x742b380870516 0x16d40dd859c8517))) (q (q (w 0xa2c0118969065e 0x742b38087073e 0x30c342840e8377 0xa2e22b82d30f36) (w 0x126c145834d0605 0x16d417282eb0e22 0x159c0dd835b0736 0x2272145c01d010e)) (q (w 0xb941458499083a 0x21c011835b0736 0x762e481bb003a 0x22fa043c84f0911) (w 0x19c4b941bb8c76 0x13ec05087608517 0xbe424b8695089a 0x21d2163c3850af2)))))) (q (q (q (q (q (w 0x1a241d4853f02ea 0x15e417c8575088a 0x164c38c85d485a7 0xe142e4866305db) (w 0xcbe43c801c8607 0x1a920ddc0a70375 0x174c2f685090276 0xe6e2ec834d8fe2)) (q (w 0x21542ce85a70cc6 0xa7a1cfc303065e 0x151c1a444898a6a 0x8b409980a10c0e) (w 0x122428284f30456 0x134c19581ef0322 0x742da839d064e 0x1672279c4990916))) (q (q (w 0x169c33184f30736 0xc0c1978023073e 0x130c2ec43038b7e 0xe7e42e839b8b3a) (w 0x198c2e482c70ba9 0x741818399076a 0x169a163c5a7073e 0x21c1a6c5d9069a)) (q (w 0x198c16388550b3a 0x16fc00e83030e7a 0x60c420875c810f 0x225c1f3896d0262) (w 0xb1e076815106d2 0xe6a1cfc4d10a89 0x113c30042c7858e 0x17642f682d30982)))) (q (q (q (w 0xb1c33185c90baa 0x7404384990e7a 0xb4e1c280230606 0x161c0ddc13b0375) (w 0x8842bf439b8bba 0x1602110c6630af2 0xe6c11085cb0376 0x8842d541bb876a)) (q (w 0x16744b581bb0b4a 0xe1416383b505a6 0xc0c01180870e7a 0x230414f41bb803a) (w 0x4c40b181cd00ba 0x9cc0e780d9040e 0x198c0c887f704ee 0x22ec1f381308443))) (q (q (w 0xd3415a83b30bf2 0x6ec4a582210b3a 0x21c39e84990cc6 0x16fc00e83030046) (w 0x6ee339880a810f 0xe1433082ed0b91 0x101c1fd875c8443 0xc44220896e858f)) (q (w 0x1b9c317836485a7 0xb94207818b05a6 0x122c1ce87db05d6 0x88419782c70e8a) (w 0x7404380230936 0xb2434983d485db 0x11044c08565018a 0x4043e18275087e))))) (q (q (q (q (w 0x126c0dd84670d46 0x6941f241bb856a 0x47430a82a30c5e 0x6ee39e83990376) (w 0xed4164c8bb03fd 0x7404382ed0376 0x6944c741bb8046 0x47430a82a30c5e)) (q (w 0x6ec16382c88607 0xbb41cc873d0606 0x7401180870936 0x8844b681fe8377) (w 0x1e62163c01d010e 0x21c11082c7023a 0x1fdc10386488443 0xb1e24c819104e6))) (q (q (w 0x2504188887b1269 0x134c13a896f06ca 0x7a60f581e88593 0xf613b803d01f9) (w 0xbb621f8401091d 0xc0e3a286650739 0x10640f4816f0079 0x81c107843f05da)) (q (w 0x1264181848b0592 0x21c19782c712d6 0x8840dd801d0046 0x1fdc1038872807b) (w 0x24520f4c19104e6 0x1a8c163c8bb0802 0xf41b582731242 0x7401180870442)))) (q (q (q (w 0xf44a581e912d6 0x740dd84990442 0xd4a01ec0870046 0x8c043c7db0656) (w 0x6ee00e803d08be 0xf422f86270fb5 0xd7c38b848b003a 0x7401e845f0376)) (q (w 0x21e22f80868377 0x60c26f81ad0fed 0x9444b586ad0262 0x6ec24c808706be) (w 0x7401e845f0046 0x1a3c4a080c4810f 0x122c3ed83ed064e 0x95c4c182770f8a))) (q (q (w 0xbac3b386ad049e 0x117c0118087091e 0x412043c01d007a 0x33c068800b01e2) (w 0x25aa067c7e50c2a 0x83c06784990fee 0xed40d786570cde 0xf8c40587ab106a)) (q (w 0x33e22f876708fe 0x9e4080810302e5 0x24fc10382511192 0xff420d84010262) (w 0x1d9c23f83e9019e 0x33e39e845f0732 0x260c3d5852d04ed 0xfa4067824f0832))))))) (q (q (q (q (q (q (w 0x117c04384df0e7a 0xf600e8023007a 0x173c1d087070c15 0x33e29b83a0810f) (w 0x41630f80f18016 0x3c20b9c03d0046 0x82c0b9842b1042 0x5ce01e80230936)) (q (w 0x173c31c83c90f99 0x2414483110172 0xf424d8173000e 0x1c9406080fc82e7) (w 0x206448a80cf0f4a 0xd6c1ce82eb0c3e 0x6ec1da80868377 0xf4011801d02e6))) (q (q (w 0x5ce4b58696810f 0x182c06788210332 0x8c10580870092 0x30c0784087807a) (w 0x24c4144836508ae 0x122c43c839d0b6a 0x21c00e877d06b6 0xdb2078c03d0046)) (q (w 0x12408081030186 0x1df407888550742 0x3c601e80870046 0x25fc35381490525) (w 0x103448a81950262 0xe7417582e50b6a 0xf43be835b10f2 0x97a081c499003a)))) (q (q (q (w 0x1a9c4a98149058e 0x40c024860b0186 0x74043802301e2 0xd941a44087807a) (w 0x1dd412183b5079a 0x25bc16980c10b9e 0xd6c10587db0916 0x3c4490812481e3)) (q (w 0x8c105801d010e 0x21c011897d007a 0xc440824087807a 0x2272078c45f11a2) (w 0x1fb407883b50efa 0x7401e80870046 0x1b9c3138090803b 0x3040054023803a))) (q (q (w 0x13f201ec2391042 0x21e0a7823903de 0x1672048c4991009 0x7242ce40f18b32) (w 0x41629083388207 0x1ab2092c0650105 0xc042c6414988c2 0x56a0ccc5b10b6e)) (q (w 0x21ec41c41bb803e 0x93c3b941e9868e 0x88412781b88443 0x15409141b984aa) (w 0x6bc085427980ea 0xa4e1d2830e8513 0x1e2163c613022d 0x364088427984f2))))) (q (q (q (q (w 0xb26297838a8223 0x2492169c17b0dc5 0x3dc1d342e580d2 0x12640a9802485db) (w 0x17403380f0804b 0x36c31e40f18932 0xbfc1b7415383ee 0xc0e40a87728603)) (q (w 0x37a187c3c50769 0x19240e540df8712 0x24cc307432b8932 0xd363ef86d4865f) (w 0x1b54052865905f9 0xbf61c480dd0da6 0xcba1a9c69b0ae9 0x77c3fb432f897a))) (q (q (w 0xe7c3bf435b8306 0x105424f86d886d7 0xe260d6888886db 0x6ee0e481bb038d) (w 0x1f021c5c0970429 0x19da1ccc62f0242 0x5aa1cdc6d301b2 0x113c443416b8242)) (q (w 0xf1648a87fe873f 0x20921e4c3ab1095 0x4bc3b943e58306 0x1124065880687cf) (w 0xfee23382750922 0x22521a9c2d106a5 0xff613a844d0126 0xc9c1bb80950629)))) (q (q (q (w 0x3c0bc867a862b 0x1b4c08a826d006a 0x1b5427f860f097a 0x101e0b4896482f3) (w 0xa0c2b4440f8546 0x106622886d6882b 0xdfa22bc3b30f7d 0x1e8a07dc37d01f6)) (q (w 0x24cc36a437d906e 0x130e0fb86e286ff 0x7b624c81df03d9 0x12cc135827d0251) (w 0x2b405880610d42 0x12fc26886d3022a 0x134e14b8933092e 0xa1c135827d0961))) (q (q (w 0x12fc350850f021e 0x13ce14b8933092e 0x134c09381a302f1 0x134408980ad0e3e) (w 0x49e14b8933092e 0x2407b8709103d 0x7240b1860682f3 0x20c20b1c191084e)) (q (w 0x199c2e944d3884e 0x1d9c1b080c68a13 0x16fc3958430818f 0x197445944319266) (w 0x140413b452d917e 0x14d624c81950a5f 0x10c63b4854d0861 0x25ac32f89950bb1)))))) (q (q (q (q (q (w 0x7b410582450a6f 0xfd422a81768a7f 0x294051862108ea 0x1b4c2a4855b0d12) (w 0x14242f684c10aea 0x17642eb85830baa 0xee406c886b0b3a 0x1ff426286610826)) (q (w 0x12641198245078a 0x82c0f6896b0256 0x12ac2f2889e82ef 0x15441a783550d7a) (w 0x342b984770146 0x172400584510d0e 0x17642eb85db0b06 0x164c35f805b00ce))) (q (q (w 0x176c2c185c905fa 0x14fc1d2859d0bae 0x804104820b03de 0x8d40f6896b0256) (w 0x5de0bb824500b6 0x5de0bb82011145 0x266a100c0a90b8d 0x7b409842098322)) (q (w 0x175a0f6c2410476 0xbf638585d30792 0x941d289490ce1 0x10cc20c83b90a6e) (w 0x62c2ea82fd0bb6 0x25e4139817504ea 0x96122817703da 0x175c42f83a91095)))) (q (q (q (w 0x17540ba872b004a 0x25e4139818b0476 0x12ea012c24502ee 0xf3402e83490402) (w 0x1a9c23686b10266 0xd9401880950126 0xe744b788771282 0x124c23289210916)) (q (w 0x193449e848f0ffe 0x160c0d281a902ea 0x8ec13a840f0486 0x7b44bc82730482) (w 0x94018c24502ee 0x94018805a804b 0x167412285d9048a 0x1d3400e402583da))) (q (q (w 0x253430740318932 0x12a41aa864a82ef 0x28c00780610bfe 0x28e2d989670a86) (w 0x184405189710b25 0x28e2c185d90bda 0x17241d287350b8d 0x53c195805d02ee)) (q (w 0x198412185830146 0x91401285b3025e 0x7b60bb85b28147 0x16ca051c0a312f1) (w 0x16744b880671272 0x28c122866112f2 0x215c43b4025804a 0x7842ce40a38c86))))) (q (q (q (q (w 0x8ee33b81308403 0x14cc407424182ca 0x53c21482bf000a 0xafe1f281c88487) (w 0x50e09881430809 0x1d4217ec45f0f55 0x261a195c2a908d2 0x18940de43558722)) (q (w 0x94499439180ce 0xc5e1d283168793 0x200a1f2c45f0889 0x1c1494469884a) (w 0x11b6250876c8527 0x170a14ec4a70539 0x10a43dd448f8852 0x14ce1538614898b))) (q (q (w 0x1d1a104c3890411 0x129c14d4389812e 0xff622583fc894f 0x17221aac37506a9) (w 0x109c0e443758d72 0x128c33a444b8322 0x106624e84188947 0x11a20ac4a10829)) (q (w 0x127c3b240478012 0x127e1af868a893b 0x20a250c0f90b71 0x1bcc14680330022) (w 0xa6c3cb86e9116a 0x4628684d109f6 0x35a146c1cf11e5 0x206bc05706ba)))) (q (q (q (w 0x1672000c661004a 0x9602e806707ba 0x229a000c2450001 0xe943388199065e) (w 0xf2428542458002 0x164214dc0010b7e 0xa6c14084930826 0x229c26484bd0a82)) (q (w 0x16fc01883a50b66 0x9162ce82450002 0xf2428582810b25 0x16cc45384bd0b7e) (w 0xdd214dc3a50002 0x66433885bf0002 0x209c33e81628333 0x115c466885e82c7))) (q (q (w 0x26640c382091022 0x209a197c3b30262 0x108c37043dd8a6a 0x14fe43781c88a6f) (w 0x6c13c45478cfa 0xcbc108896b0002 0x6b4004867d0a6a 0x1cc421182df0256)) (q (w 0x1e7438a82a90c06 0xaac1d286e10e8a 0x25841a442df8932 0x1433e82c10392) (w 0x108c0d681a90f7e 0xc2c3a2879d00b6 0x126415583a50dc2 0xaae19282a905be)))))))) (q (q (q (q (q (q (q (w 0x1efa16fc7490691 0x160a197c4990a5e 0x14be2d384238ab2 0xd2401080270b31) (w 0x23c43fb40bd817a 0x2c0c7849909b2 0xe2424c896b017a 0x16c0f787cb0a5e)) (q (w 0xe243a2830b0f3a 0x2f619282a90e2a 0x16cc2df828311d9 0xc9602d85db0b92) (w 0x1e7405e80010416 0x1d141d2871503de 0xe264bd8690817b 0x15362ce80670489))) (q (q (w 0x66614b83a50331 0x37c2c9811d020d 0x1f2c2d380930846 0x1c0a06fc5b30002) (w 0x3a406f85bf0506 0xc42ed85c90b66 0x1e7402d871503de 0xe9418584450662)) (q (w 0x3b42c940df8e8a 0x25ac29583690e36 0x17242d384230c1e 0x16c0f785db0baa) (w 0x2f41d282ab0f3a 0x1d1438a80df0416 0x37e24c82e6817b 0x110415a87a10691)))) (q (q (q (w 0xc424c8491055a 0x13140b68742823b 0x5b4172813082db 0x2c24c896b031e) (w 0x12242df42ab841e 0x1752172c35b1266 0xbdc15688a901be 0x1f5403382af056a)) (q (w 0x145c28282e50b3a 0x19a408984cd098e 0x126409886bf0312 0x83c00580bd074a) (w 0x169c1558583014e 0x63c0b640df8416 0x8b427c84bd054a 0xaac2c180a701be))) (q (q (w 0x82c0f785a70016 0x1c3c2c140df841e 0x160c053856f02db 0x1e3408542a58b4e) (w 0xf6409982a48557 0x25ac2ce84990576 0x7bc10580df06d2 0xa9643f849281bf)) (q (w 0xcfc1e7847b088d 0x11bc172c499089a 0xf640b38131054a 0x1134223833f079e) (w 0x2f4018849901be 0x196433086d481bf 0x175407488a906de 0xe9417c85c90b66))))) (q (q (q (q (w 0x4c4172885f06c6 0xcfc1e783d902ce 0x37c0188499089a 0x42c021807482cf) (w 0x84411983d885cb 0x37c0b3833f0622 0x8dc08e42118932 0x4ac24c841f10d6)) (q (w 0x8de018845f0926 0x1264173c47b07a1 0x4c217bc4450466 0xbdc23782370dde) (w 0x8442228167017a 0xbde330852e846f 0xda64528525114d 0xab40b887e90261))) (q (q (w 0xc424c875307a2 0x25ac17b43cf817a 0x1fa408e42f7828e 0x117c1e782f70262) (w 0x11140f780bd0062 0x84411b87cb011e 0x66208ec16701be 0x6c20ccc05d0ce2)) (q (w 0x6c60e0806f80de 0x16dc2c680dd0939 0x72206ec5b10b76 0xc424c81b10bd6) (w 0x6620d8c3a505c6 0x260c0d781c90216 0x96c0ef82a30362 0x55401883a50932)))) (q (q (q (w 0x1a7427584fc8333 0x25a433880dd114a 0x6bc02c810a835f 0xc41d2819904ae) (w 0x1640c3845680b3 0xab417383a502aa 0x1c0437887410262 0x240498089023a)) (q (w 0x113c11b87cb000e 0x59c0f78211088a 0x16605e849901be 0x37e2e985290b4d) (w 0x15e02b85970dc1 0x160c08ec6c10b65 0xe940b3c5c90b4e 0x6ea0d8c9690333))) (q (q (w 0x6c20e0c131030e 0x702108c3a507ba 0xba420441c18932 0x21ba11bc49905de) (w 0x842173c499080e 0x16417381c104b2 0xb9e4b480de8423 0x16406fc17501bd)) (q (w 0x59a174c59d12d2 0x25ac17487bf0a6a 0x8464b483a50422 0xf743df80df0b39) (w 0x844237895d0a6a 0x25a402c80bd074a 0x18740c5889a81bf 0x84629a86d10f7e)))))) (q (q (q (q (q (w 0x19f4085812300e5 0x14dc0cb82370a02 0x27c00080310932 0x37c2e7821112d6) (w 0x152a039c3a5017a 0x42c3708123054e 0x6340d381a901fe 0x1264039812b034a)) (q (w 0x25ac04f80010062 0x2f406f85cf0422 0x42c03b4073874a 0x21bc280867d0082) (w 0x27c03987bf0822 0xc41d2849912d6 0x37c00085cf017a 0x191c24185da8083))) (q (q (w 0x452039c9690992 0x1842091c8a70d1a 0x61c29f418d92d2 0x48c02e88bd0262) (w 0xf7406f8499031a 0x3fa0c6c3a50082 0x15c08541978a02 0x2f4018809f031a)) (q (w 0xf7424c85cf032e 0x15e06f8041074a 0x4c40c385470f7d 0x37c0208057048e) (w 0x1132020c3a50932 0xda202bc311041e 0x7bc19240df89d6 0x924400885f031b)))) (q (q (q (w 0x1bfc35b41978002 0xd0411a844c841f 0x65e1d281968423 0x14e005805305c9) (w 0xc4029802104f1 0x173c05e809f0002 0x6bc1a481970036 0x4c4227847d0496)) (q (w 0x2f41d284450e02 0x83c0cb80010082 0x72a00dc23903de 0x14e24c80450652) (w 0x16fc00081d90861 0x11fc1ed80530b3a 0x42e783c90082 0x83c00d8217067a))) (q (q (w 0xb3417840538472 0x66c0d38017035f 0x71c43282e30016 0xfac4b580450396) (w 0xcf419f805304be 0xc41d284990036 0x40208059017a 0x5e10781970b9e)) (q (w 0x141412284c70555 0x16742df829f00ce 0x78400083c90062 0x6e0d581cf013e) (w 0x25aa029c04301fd 0x5c098801b03c2 0x65c2e78041017a 0x73200bc211041e))))) (q (q (q (q (w 0x173200dc54f030a 0x1a74452829f09d6 0x6140e480dd039e 0x1534000814d0016) (w 0x111c09882f9089e 0x173c1e48499089a 0xe943388017032e 0x8cc020829b00ba)) (q (w 0x92c23740dd802e 0x5c1198446841f 0x3fa107c0bd041e 0x3fe0e4810b030a) (w 0x3fa0c2c0690015 0x5340c2805503c2 0x5644a1810a81ff 0x1264098805501fe))) (q (q (w 0x65c02c8031074a 0x83c04f80dd002e 0x167204fc5cf017a 0x182c0a681750722) (w 0x82c09986bf0016 0x250442b815881bb 0x82c1d080dd01fa 0x173c0cb8017013e)) (q (w 0x249200bc059074a 0x6b40d7409f8932 0x69c0d740dd8356 0x126406e81bb0352) (w 0xcf423d812b0062 0x257423780070f96 0x9c00282e3013e 0x2f41d280410032)))) (q (q (q (w 0x5c0ab815b003e 0x6a00cc12b00b2 0x19c2ce801b8932 0x24c029401f80ba) (w 0x1ce3958072804f 0x19c4039801f0245 0x113c00c8041074a 0x6c200fc01712ba)) (q (w 0x5c4ae846f04ae 0x2242264073817a 0x1ac0c283110216 0xe94013803100aa) (w 0x7c00c80410036 0x1cc4998198803f 0x7e00b801f12d6 0x5d40c182e70b39))) (q (q (w 0x7c00b805904ee 0x169c3968582804f 0x16740c181cc80e7 0x1742044c05d00ce) (w 0x224267409f90a2 0x9c06c89690932 0xd4a00cc01f0032 0x25a42e485d50e56)) (q (w 0x71c0358650803f 0x6cc09881e50396 0x6424c896b004f 0x9c2ce408980ae) (w 0x160c05389690d0e 0x5c24c80890b4e 0x4c2013c0570032 0x9e00c802702ca))))))) (q (q (q (q (q (q (w 0xdb414182550b7d 0x4c42ed85d50b66 0x9c4ae844f08de 0x2f402080170032) (w 0x5c0188490802f 0x167430685be8033 0xf2424c81690286 0x1722013c12b0002)) (q (w 0xf2430784bd0c2e 0x18440914041874a 0x17402085b28113 0x1040e481728083) (w 0x6b44c180010932 0xc448181310926 0x11d2013c017004e 0x1984020c5d90bda))) (q (q (w 0x15cc2ae844f01bb 0x117c07fc66100b2 0x9e00b802712ba 0x19842b9855d0081) (w 0x3fe07f895c8083 0x5dc2ce805d1179 0x19842e485b308b6 0xe94370841b0262)) (q (w 0xc407f87710932 0xc44818017004e 0xc44814027802e 0x19c3d340ff802e) (w 0x10c45c87328247 0xa207ec27b01fa 0x2c0a2802d00d6 0xe9424c80fd031e)))) (q (q (q (w 0xcfc1a0802700ae 0x3f64b580190882 0xb406c87270051 0x3f40768275028a) (w 0xd04499860f097a 0x1104013896b067e 0x25ba016c2530032 0x3f60138057074a)) (q (w 0x9d406c893300e5 0x9c01680fd03fe 0x6600c844101fe 0xd0400c81650d4d) (w 0x126446c4019804e 0x10840ca832e805b 0x3f600282c1054e 0x8415682ef00e9))) (q (q (w 0x2f407e861b056e 0x9c22683a500b2 0x160c07887a68043 0x20fc36140f18b4e) (w 0x1adc22681ef0932 0x2c0108349004e 0x31207ec02700ae 0x3f400284d912d6)) (q (w 0x5bc24980210692 0x5c018816902ca 0x6435b812b00ae 0x11dc2ec4005804e) (w 0x3fc227834f1266 0x66002833d088a 0x6600c812b0c5d 0x641b282a70841))))) (q (q (q (q (w 0x2f41d2849902c6 0x1409580ff004e 0x6601880170926 0x1adc0f7816501e1) (w 0x25ac19e844d004e 0x972002c0050032 0xa9409840198416 0x6ea00cc96b0032)) (q (w 0x60c1058493035a 0x1400c8131054a 0x16400b802701fe 0x2462002c0310932) (w 0x5e02d827701b2 0x126400b81e10ff1 0x1421f84910262 0x78409840178062))) (q (q (w 0x4c424c87f90033 0xe944b888828043 0xfb416282de804f 0x9c20e876708fe) (w 0x12641d9825b12d2 0x124410584430262 0x842ce896b002e 0x5e0188005087e)) (q (w 0x169c2ea836b02d9 0xe94013c5c90bb6 0x844b5859d002e 0x10fc248820b0752) (w 0x167200bc031000a 0x62c0c1896b004e 0x4c41d483a5002e 0x1421f84910416)))) (q (q (q (w 0x4c43bd80178062 0x60c4b5825a8043 0x9e098801704e6 0x16623e833d0891) (w 0x11fc18583e305e1 0xb8c1da80310892 0x69c0d483a50c9a 0x1c3205ec05904e6)) (q (w 0x12641a483d710f6 0x31415a82f0818b 0x2f421e846108f6 0xb8c0d481a700b2) (w 0xd6c4b5864d04e6 0x5c1d28499004e 0x841da80310262 0x16c48d4027800a))) (q (q (w 0xa9413a80d9004e 0x9e0188131002e 0x1662e4828b0ba9 0x2524051859d0ce2) (w 0x9d406c80270c3e 0x4c400b82a5074a 0x1401083b50062 0xcf41ac871c802f)) (q (w 0x9e1d981c08043 0x95c32c805b0da9 0x23e433883750df6 0x17242d985d51152) (w 0x1409881df004e 0x28e00b83a50002 0x5ec264854110e9 0x17242d985d50f16)))))) (q (q (q (q (q (w 0x12f41e3859e817b 0x4062c60f02ee 0xe9403385c912d2 0x5c051896b0b3a) (w 0xad406883488147 0xed4156825d01aa 0x106c20f843d08ca 0x18d424984911206)) (q (w 0x4c401880010146 0x140c1a440a3800a 0x10f41ae81c9079a 0x124420f89831082) (w 0x28c49984990926 0x1409883b512d6 0x4c401882cb0062 0x1514286846c81a3))) (q (q (w 0x1754168872b07e6 0x17242d985bf0bb6 0x5c05180d10752 0x9a068c3a5000a) (w 0x4c44b580d103c2 0x1fcc2c14027800a 0xd14062858081a3 0x59a062c59d00ce)) (q (w 0x24cc00b83a5004e 0x240c34b40278146 0x1e2c10040d58062 0x176c14c8505098e) (w 0x9207ec5bf039e 0x3fe08a80670402 0x139427881fd0071 0x29425484b30f62)))) (q (q (q (w 0x12640e78025022e 0x38407283f1033a 0x3fc04d82830f6a 0x12642e885b10b7a) (w 0x183c25e84c10a0a 0xe64998497097e 0x12640bb80fd0049 0x160c01c85b31266)) (q (w 0xe9406a82270866 0x78409b4025876a 0xa0c2ce8087029e 0x16cc2df80bd01d2) (w 0x941d985c90bb6 0xea41d2849901aa 0x37c2d940259266 0xd24069810b0b7e))) (q (q (w 0x2c0ba81a70576 0x12340f08045038e 0x110c106805d00a6 0x53c321801b087e) (w 0xe9424c83b311aa 0x6e05f896b0062 0x11bc01082a91269 0xc4410684490496)) (q (w 0x9c012801b017e 0x1409880170146 0xe60f082848043 0x28c012824b0319) (w 0xe9400280270262 0xe40054053802e 0x25ac02988210042 0x9c012801b076a))))) (q (q (q (q (w 0x1409880170146 0x9400d83b506c6 0x4c400b80a3004e 0x20ea00bc0050062) (w 0x22200dc1e50932 0x1e7a010c9331112 0x1722012c1911292 0x84012893303da)) (q (w 0xa1400d800b074a 0x72a010c01703ca 0x1264010805d02ca 0x522010c01703ca) (w 0xfa43b5402586ae 0xc422f86f5004a 0x3442d34025802e 0x9e49985bf03b2))) (q (q (w 0x1672010c02112a1 0x5a43538143017a 0x4ac1d483a50932 0x1401083b50296) (w 0x5c41eb4053802e 0x12640a580530686 0x1401083b5002e 0x16ac0af859e80a7)) (q (w 0x3a409340878b4a 0x2262be85810b0e 0x24cc044811d0b91 0xe940ae85bf0b4e) (w 0x2260298021002e 0x1264044884512d5 0x188a044c021002e 0xfe204dc60f097a)))) (q (q (q (w 0x26a051c5d51152 0x79401681cb00ba 0x51c04489330932 0x1400b8021076a) (w 0x25ac013859c8043 0x167403380530042 0x10fc36340218042 0x94c01040278922)) (q (w 0x216c47a402d802e 0x14e0958499076a 0x4330802d0331 0x15aa012c0250042) (w 0x942488493087e 0x28a012c0050062 0x78c3a181750cc2 0xe94248802708be))) (w 0x5c09583a90062 0x1401283b50042 0x4f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(2,1094498969232007348),(8,1072094763853616483907611844637),(10,10847144907794660253719),(11,1094497319427408040),(12,98967926202536),(13,122607291932807),(14,133605495619799),(15,138554170359850),(16,1094497319427506356),(17,69521425977625283500105928),(18,9335147005214067450036),(19,9335146998616460583092),(22,1094497319427408025),(24,133605629862103),(28,129204361732235),(30,7932924208295196278922),(31,60755865109067949080404110),(32,16644882548),(34,1071953480082833547),(35,73451025178174335816687755),(36,1094477526070435974),(38,15906463915),(41,579424553153906724231464738985),(43,1094498968694907027),(44,1053962165746524186),(45,16913465473),(55,8707655931444491198607),(56,6494033124652764741768),(57,100065759723546),(59,7084342443610993705100),(65,34456525915544701768908806),(67,579421831705735479173954584623),(69,954879131560116373),(72,1004405532986278058),(73,133605830647955),(76,63475173277808086433841299),(79,1135035763588563019),(91,118477903405421912725274630),(93,824256600088977543),(98,65893320177543509869330487),(99,9187455941986816770182),(100,117659959230615),(101,134156727574675),(102,74961592138866218083991577),(103,133603213631627),(107,532362579718464875734703906952),(110,206724830904436),(117,27202970889757340920266758),(118,1094477525533565062),(120,67404514345553243231420466),(125,67103500542408130997485714),(129,1071953479747092526),(130,1932092624492609558),(136,157240564826126),(140,70370489188366),(145,30239925592089),(146,34456525915544701768949770),(148,222104838832168),(159,74962182506741865060286606),(169,517961789863288861),(181,12953444505),(187,70374851567630),(188,1053964373293752467),(190,3416435),(191,17531121683048928624328710),(194,96217066496134),(218,130845172359183),(219,15772401710),(220,9187568525932603293871),(221,71939572589096243238879400),(232,1819489987075645487),(244,67103352950441142878912664),(258,102816485163155),(260,1058470169796796589),(272,9187568525932603293866),(285,102815881298074),(288,102815881289882),(289,69823804974938738677637293),(308,38690238179429178918953002),(323,213858702778378),(324,8744747577974642131092),(326,1071952929722081295),(329,1035948325248360595),(332,1441220604597854256),(334,175926223011887),(338,1139531664554606765),(351,75264413790487296104325262),(353,1058470171944280203),(355,216198623455789070),(356,1837519781298339868),(361,4722848400468722704410),(364,8634076146574324023435),(374,1004420377198420115),(381,409875400416641030),(382,1139547611231764657),(384,12765664862997775466522),(385,133053457809578),(391,131407344902371),(394,121510397894811),(395,1094495670428688586),(400,931043344366755122988932988980),(401,13724936101522781741108),(405,139104932815061),(411,1540287703315832914),(422,576524531696025650),(425,576520133112717354),(426,76473487310172899324944534),(429,1071962826737049773),(430,119311441690777),(432,136903761952921),(438,68727262240828),(446,1139547061408841900),(447,3408064),(452,104581381609640745281486940),(453,1089987120515678387),(454,139103053766856),(455,121510733349021),(457,71939646596776408078729384),(460,1581209),(461,102816484950038),(463,1693488158186725441),(464,133603213631642),(481,1612355193964904486),(482,139104865894636),(485,1414199006430904349),(494,8670987650769452753071),(498,1139547611231699154),(499,1089973926376087722),(502,1121530463070650568),(503,136902151102624),(508,576519582752784426),(509,9335146993666779160754),(510,8966135554849025515698),(513,8781713157805120503947),(514,71939720181063231424790694),(515,12081045675),(519,106114953076896),(522,563009333223759931),(524,563016481593196636),(538,1666466560019808338),(549,1058448728581857422),(555,73450914551757489952866442),(558,921139219441970303187357696050),(561,1121529913046163637),(564,1094503917638443174),(565,139104932937909),(566,175930249584699),(569,1693419988130259032),(572,157236270161967),(579,12483715223),(581,121510666248348),(583,127005405601927),(587,3539072),(591,9187573043827760636039),(592,986391134678147211),(593,8121016408),(594,1288079524898250777),(595,21475369020),(596,213856219643910),(597,13651153631026661179442),(598,216055242899462),(599,218254266155014),(600,213308745809960),(601,222652312666118),(602,224851335921670),(603,224853617901608),(604,3449143),(605,211692274780913678),(606,3514655),(607,3547451),(608,3383424),(609,4722884429266077171738),(611,3383583),(615,8590147598),(616,3547423),(617,1058470170803527855),(618,3187043),(619,18438258805648117498970122),(621,12953329692),(623,139104933011692),(624,3317844),(628,2941231),(629,1134992872366907451),(630,3547439),(631,9335052420824926757018),(633,160950038792278780000107315206),(635,4612167954171158822938),(637,3547447),(639,3416379),(640,1071985919098314891),(644,128658296430691),(645,235304078811196),(646,3547457),(647,70372435574806),(648,1094498968963309715),(649,4722776358269995270214),(650,3342420),(652,3514703),(655,3449175),(656,3514711),(659,414381199000559638),(661,3514715),(662,40686628233238),(663,100065759723570),(664,1094477525533655194),(665,999917328266371207),(669,3449191),(670,3481959),(672,3416427),(673,157234122432534),(680,3449203),(686,3449209),(687,7084252354570109820987),(688,13355960682153648021546),(689,1558304301049856059),(694,70373106745392),(696,1139540463063883979),(697,3440768),(698,3473536),(699,3506301),(700,576519582350270546),(701,117659959230487),(721,11437499296285878313007),(755,1094495120471548102),(756,2629919),(758,16644882537),(759,8486484158686758821927),(760,157236270161942),(761,576496489652731918),(762,133603213615131),(763,12482994203),(765,1035947773545725979),(766,68727597850712),(770,1071953480082612263),(771,1058448728514674830),(772,11142297321521979711530),(775,3506304),(776,2351232),(779,157236270161934),(780,11142315338119512449038),(781,1094477525801844870),(788,102266796662930),(789,139104596893867),(790,1139547611231568050),(791,12953419929),(792,136349643120727),(793,576493741612023834),(795,8781690611216795689130),(798,47832447205402),(799,4722830383870988599310),(800,106114617548960),(801,1040432131183337622),(802,9335052420824927125704),(803,3416445),(807,842269349062525062),(809,8781708627814328426662),(811,1139547611231699122),(813,1139547611231748312),(815,136353804386393),(816,2031745),(820,14631010331),(821,576509136654090262),(822,8590114830),(825,136351657074840),(827,12550840474),(828,16040878255),(829,1918659564040838266886),(831,102262299353139),(832,16980344949),(833,8191340775256492564627),(835,8590319638),(836,3481963),(843,136352328163480),(844,1053912687723634714),(847,1558296054712647739),(848,17833685210871661313736710),(852,8966117539351138853014),(853,133605831188693),(855,999917328870744214),(857,999919527894032538),(858,157236001456153),(859,1094498968359362743),(864,576510784042360857),(866,175930249584669),(867,1053945129088696492),(868,7505387856700126030729720984199195),(869,1630371791766306890),(870,13355909257),(871,8590319642),(873,8590147606),(874,3408000),(877,9597616150),(878,576517383058546710),(879,70374851567638),(881,576493191252230170),(882,999917878962176135),(883,8486502191785355919560),(884,157236001693722),(885,1612355193965133894),(886,15772475614),(887,127008761438377),(889,170430141227058),(891,11585037213481465954351),(894,8670969634721743126733),(903,157233854144537),(905,1288079527045947421),(911,532528),(912,186368428949510),(913,1396179110363324438),(916,999920078252826651),(917,16913350765),(919,8590467132),(923,157240565358647),(924,12550619187),(925,999917328870269063),(926,139103053611165),(930,1139544311555875029),(933,12953452701),(934,15973703895),(935,8966104026352293486731),(938,9335146996966924705946),(939,1540279456910983183),(940,120409074057373),(944,170436315242518),(947,136903762043084),(951,139104932823221),(953,1089973926376145066),(956,102816619602074),(961,1067475172176052429),(962,9335174031209609765079),(963,819738705199775883),(964,1121529911972421813),(965,157244792987695),(967,139104597401773),(968,9335169523761758757043),(969,981835301805056022),(970,224854490382385),(971,157236001693710),(979,30239925411854),(980,139104530170037),(981,139104597393585),(982,102816082509963),(983,224854087524358),(985,222657211752454),(987,120409073991837),(990,133603213615274),(994,12550750355),(995,1103514961828012178),(998,8486502191235264069766),(999,1094498968963571890),(1000,1094498968963571893),(1001,73450582456316567458594962),(1003,128655343083563),(1004,138554371711148),(1006,111829918476942290041921591),(1008,576487143736950822),(1009,1396179110363324454),(1011,126456051392551),(1015,1139544861110395091),(1018,8818534579561804955823),(1019,1071959527463968938),(1020,1071959527463968941),(1021,133055739748507),(1023,1139547061408858292),(1028,9335151482422194176171),(1029,139104597393580),(1032,1139539913509036205),(1033,102816082665626),(1035,1099011915781652655),(1037,73450730043779953600913542),(1038,183631797108750),(1039,8634076146023963771018),(1040,968374537145409671),(1041,136902151143596),(1042,16711688364),(1043,8670987648018593210506),(1044,1089998668676251814),(1045,1089973926375932050),(1046,8486321992267675230262),(1047,139100771754159),(1049,1071985916481233065),(1053,1071953480082858119),(1054,792729753094504583),(1056,1067475718978773158),(1057,30239120113686),(1059,1657391190574424112),(1060,139104932954293),(1062,1558304301117038618),(1065,8597218688323234226386),(1066,15772401839),(1068,1040430481714544807),(1070,15503966383),(1072,73146875099735434166681735),(1073,108203104088588605979025455),(1074,71939831077705953421156518),(1075,8486502191231237406803),(1076,1135033558256771143),(1078,15503966254),(1079,9298230999068712509610),(1080,1117021365884239977),(1082,1630361895557619754),(1085,12550594707),(1088,842273747646120104),(1090,13208413755560050876486),(1092,129205167063215),(1094,1099011914909573335),(1096,8191345281055143190685),(1097,1932092074401251350),(1102,16711606444),(1103,70373710807054),(1108,14630608971),(1109,8633913996085943459883),(1110,1630433370859986986),(1111,1094495120403939478),(1114,170430141227046),(1115,1288061932712206361),(1117,1139544311555645621),(1119,19193520150),(1121,222654258888719),(1122,122610243788823),(1123,175932330451009),(1125,13356005718149585920047),(1131,8965959891371196276874),(1136,1914089222441812010),(1137,8523413698179507732623),(1138,950361788171845811),(1139,8389140539),(1141,68726658187306),(1143,8966135553199758000274),(1147,4206317070396749398031),(1148,12953444509),(1149,8120705072),(1150,21543215118),(1151,576496490391199766),(1152,139102986281131),(1153,139104933011676),(1154,4722884429816101527578),(1155,11879317569),(1156,206716307144807),(1157,1932076679426187289),(1158,157233853874183),(1159,767614100285683728870908674075),(1160,73451025250240728497700998),(1161,1071985917487882413),(1166,102815948292142),(1167,1425423),(1169,9335115473419337425074),(1170,1071959527396843662),(1172,1071957328373555342),(1173,589329584920792334981152489639),(1174,13651730146204790177842),(1177,1572993),(1178,69521204589670402100478086),(1181,4722848401019082498074),(1184,119857237680263),(1186,837769592356388891),(1187,139101979648157),(1191,532527),(1194,133603213615258),(1195,139104060399773),(1196,111829881506892948957519927),(1198,9003105606937009897652),(1199,11437823592292419944470),(1203,157234122432526),(1204,2064513),(1205,1425561),(1206,139104530284725),(1207,981887535050621074),(1208,12953428125),(1211,9298276039463033053394),(1213,1135026965348057115),(1217,130304208887976),(1218,1053939631262097546),(1224,8670811988390934077609),(1225,842273747645841542),(1227,9150625516330419552422),(1228,9150625516330956480680),(1229,1062978719843737770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312029c1e300a5 0x167404382550cc2 0xed41dd802700a6 0x141d28433004a) (w 0xb40108001002e 0x164c0f5874a800b 0x160c30784bd094a 0x144b485c90b4e)) (q (w 0x5c0108001005a 0x4440834005874a 0x23e42ce822300ce 0x6d43364017823e) (w 0x164c00b85bf11f6 0x160c05384a5045e 0x15cc25c860f097a 0x16cc0c8801e802f))) (q (q (w 0x6d40e6829902ea 0x45c09985db00ba 0x16fa010c5bf045e 0x17d42d94025918e) (w 0x35a013c46d022a 0xc4076810d0056 0x46c002809d12d6 0xb441d486ca805b)) (q (w 0x115c18885d5089a 0x7242478069030a 0x9ac0ba81ef0376 0xa0c074826d039e) (w 0x4b401685b30532 0x1b542a08497097e 0x25ac01080a10b7e 0x12f42b984b9002e)))) (q (q (q (w 0xc400285a70c1e 0x130428280250932 0x17642ed83a50b92 0x169c00b824d00b6) (w 0x176400280310932 0x5e1d285c900b6 0x1242ce814d0079 0x9c2d98067019e)) (q (w 0x141425e802508da 0x16fc10184c10c1e 0x176c00b80050002 0x1401887a900b6) (w 0x19b40738124802f 0x29c36086d30a1e 0x24cc12885a70b06 0x864219824f047e))) (q (q (w 0xe942e48017000a 0x5e27585b2800b 0x8620489830821 0x9627c82af0209) (w 0xedc21d81ef0c85 0x1d3a013c4330752 0x70c13b402d85ba 0x1ac01580708063)) (q (w 0xf615888848057 0x40a024c87b12dd 0x14e24c805d00ce 0x1a626584b90e45) (w 0x1692035c06505f5 0x1440d4071928a 0x81c2074087800e 0x126a044c27504ee))))) (q (q (q (q (w 0x20b42d5409b800a 0xc9c1bb839c813b 0x169a051c491088a 0x5ec30440bd8c7a) (w 0xe94186873a817f 0x11b42f485f0818b 0x34e003886081a3 0x1adc47780950741)) (q (w 0x25dc37240958416 0x20e01d808281ab 0x5ec30c860911ed 0x230c31f83ae81af) (w 0x75c258812909aa 0x5ec46580d703a6 0xd5c18586e681af 0x17c206fc0050552))) (q (q (w 0x21bc44440ed814e 0x224207ec191084e 0x13c08540ff872a 0x1b4c040836e809f) (w 0x40e307852b01c6 0xa22082c21f0c85 0x24cc47f41078662 0x42df410b852e)) (q (w 0x2c05c8696821b 0x2442088c0010336 0xb3c364411d884a 0x13bc1ca82f90702) (w 0x49e228836c824b 0x9a209bc0010af5 0x7d406b414382f6 0x13b434481f703e2)))) (q (q (q (w 0x35e24b85750286 0xd320a2c7cf0bad 0x5260fb84c30e52 0x36402e86610231) (w 0x42bd835b104a 0x20ec30d41198136 0x63c08c82750a62 0xfec09841198fee)) (q (w 0x52e120816504e2 0x26c0a581190395 0x235a08cc35b0fee 0x70c01882730086) (w 0x108415382bc8063 0xff400584930052 0xaf2021c2710126 0x9d430d8029007e))) (q (q (w 0x18bc00080c90086 0x22ec098816f02ca 0x59401881c5031e 0x19e445d88890262) (w 0xc541f240298852 0xe6433940319206 0xa40c182770062 0x462014c0010cf2)) (q (w 0xa6014835b0c5e 0x4c43de84671011 0xa601481e303be 0x6e4181819106f9) (w 0xf9a018c0290002 0x401480310306 0x407881788053 0x20a436680748063)))))) (q (q (q (q (q (w 0xc41d3849b0856 0x624014800700da 0x18ac23d818b034e 0x4bc0d487ff04ae) (w 0x1c0aa827503de 0x41f381a51056 0xe9a018c12b0052 0xae4005403f9246)) (q (w 0x4cc07b838d1052 0x5d403384bb00b2 0x15ec2ce80d9070a 0x62401f849b0856) (w 0x11ec249818b0052 0x6a43ff82570c56 0xf9c0188271025e 0x117c33940318002))) (q (q (w 0x2f201fc0010c56 0x10e06c827303de 0x4bc2e38089081e 0x16609080010062) (w 0x16401f804304ed 0xc600085c70062 0x12e44af4043904a 0x45c25d84cb02ea)) (q (w 0x1c3a02cc0670276 0xac419c852309a2 0x10c32f859d0ba6 0x1b609b80290b8e) (w 0x167403680590b09 0x42d381370052 0x1b600085a680b3 0x10fc116802507a9)))) (q (q (q (w 0x1b1c405837d03de 0xf4c157866a804b 0x11a418183c50802 0x5c43308025084a) (w 0x4c2012c00102ca 0x15ec01286610736 0x10c02c806d0cbe 0x42e380290062)) (q (w 0x94018862e804b 0xa8c17e8772804b 0x1f5c4b4866108d6 0xa60ba89330002) (w 0x1d9c051830f0cb5 0x137c48182eb0202 0x11ac3b9809b08be 0x25a4330802504ee))) (q (q (w 0x5d4018c9330002 0x218a014c7d70052 0x24ca021c60909d2 0x244c2405980da) (w 0x1eac23587730f8e 0x2617e89330002 0xbf4004846b0425 0x6cc49980010cc2)) (q (w 0x141a3400992d2 0x8b405585c70ece 0xea41fa854509f6 0x121c314809707ca) (w 0xbac20989830062 0x87c0f7890309be 0x95400085a70baa 0x24cc33082570b06))))) (q (q (q (q (w 0xb0408f848a80eb 0xd1c24c83a50726 0x124c23e847b0692 0x1c43d89830c56) (w 0xe2c01282210262 0x1d41dc8213042a 0x6cc000866104aa 0x24cc10f82a30052)) (q (w 0x36c13740078012 0x160c09180588013 0x1c499805b04ae 0x14ac34f400783de) (w 0x24cc04d802480b7 0xfdc16a86a080eb 0x150421781d30b66 0x4d409c81170992))) (q (q (w 0x29c3d384bb058e 0x42d385d50052 0x198412b85831266 0x1fec0f440899266) (w 0x18ac01f849308fa 0x9cc13a86c70352 0x198412b8089004a 0x1c0d989330002)) (q (w 0x13bc2c9403f8932 0x19c01f89688113 0x150421683f4807f 0x18241d5804309ce) (w 0x25e49583d08087 0x174c04b847b0f55 0xfc01480010086 0xbf41dc85d7039e)))) (q (q (q (w 0x24d2021c9330366 0xe4c024848b1282 0x11f423d81010ff6 0x18ac1dc8923054a) (w 0x1d413a849b0352 0x954000802504e6 0x1a407640499266 0xe942e48075814e)) (q (w 0x26c2eb849b012f 0x24cc12b8583007e 0x13d427f80088147 0x2605581f70e46) (w 0xbe41c283710f25 0x2f631689030936 0x2f42eb800909b5 0x16cc05185c70156))) (q (q (w 0x95c09885830092 0x10c1518255049e 0x1c01481b31266 0x198402c85d5007e) (w 0x25c4245400792d2 0x1e3c249847d0046 0x24cc00389690dda 0x8e41289328013)) (q (w 0x95c2c140098012 0x2420d80228053 0x882004c969000e 0x25c2d9803f8316) (w 0x142c185d70046 0x1c0d9800912d6 0x2649980010b4e 0x1e3c22f8001007d))))))) (q (q (q (q (q (q (w 0x1f8c48584f8807f 0xe542c9803f0b66 0x106c22f84930bae 0x95c01185830f1e) (w 0x1bb42e9813b12d2 0x169c00483a5000e 0x169a004c9330002 0x16cc00085c702a6)) (q (w 0x117c2eb8009004a 0x124c1ca85930f1e 0x25a449980070836 0x1f7402d8552807f) (w 0xe1401f85c905fe 0x113c22f84930bae 0x1c2d3878f0836 0x942d980010b8e))) (q (q (w 0x8c49989690012 0x11ac09840078cc2 0x1c2ce81df04aa 0x16ca004c9330cc2) (w 0x167421980750372 0x24cc00085a7000e 0x12e43b0862c807f 0x3b429384cb05f2)) (q (w 0x18ac1c280310b66 0xfc2eb845f1206 0x4c42d38583014e 0x95c12782550002) (w 0x24cc00482a30cc2 0x7bc40b88648013 0x4cc116845f09be 0x1a442184b90bae)))) (q (q (q (w 0x16cc45b80db0996 0x95c2c180a703be 0x167412a846b0262 0x433085a7000e) (w 0x60c018403f9266 0x1fd2018c0070b3a 0x5f40e4843905f2 0x1c8c3d384f500ba)) (q (w 0x113c20f81a903ee 0x240c24884930bae 0x16cc01f8593072a 0x95c2c180a70062) (w 0x11ac098864103be 0x400485a70b92 0x1984003859d04aa 0x8c33040099266))) (q (q (w 0x106c03781c88047 0x8c32081df030e 0x1c2ce8009084e 0x1844003c9691266) (w 0x8e00386da8013 0x175a018c007099d 0x1c336403f810e 0x171409385c08087)) (q (w 0x16600386ce8093 0x6202dc6411045 0x126431b401983ca 0x1be18685d680d3) (w 0x175a03ac2030bad 0x11142eb408788ce 0x28e22485d6812f 0x175a05ec3b30bad))))) (q (q (q (q (w 0x10cc1dc40c98c36 0x3c6003829e81db 0x175a080c4330429 0x1c23a412388be) (w 0x4d618985d6825f 0x175a09bc0070909 0x8342eb41398416 0x54e00385f28297)) (q (w 0x175a0aac433076d 0x1c28741578d6e 0x56e3a285d682b3 0x13020aec0070a25) (w 0x1c24b415f800e 0x59e003857282c7 0x183a0b6c0070da9 0x1c2ba4171800e))) (q (q (w 0x5e6003857882e7 0x175a0c2c0070dc5 0x1c36941898d56 0x6362f385d68317) (w 0x175a0cac7850bad 0x1f4c2eb41978eaa 0x66e3e885d68333 0x175a0cec4630bad)) (q (w 0x195c2eb40cb8196 0x69e40b85d6834b 0x175a0d4c88d0bad 0x22bc2eb41ab8f12) (w 0x6be003889e835b 0x175a0d8c0070ad9 0x1c19041b99206 0x70e00387e08383)))) (q (q (q (w 0x18ca0e2c0070d0d 0x25742eb41c9800e 0x78e003890483bf 0x175a0f4c96d0bad) (w 0x1c28541eb8a22 0x7d600386de83db 0x175a023c0470bad 0x742eb40938126)) (q (w 0x7fe003863e803b 0x175a100c3170bad 0xf942eb40cf819e 0x81e32d85d68407) (w 0x130a105c4330f8d 0x1c36e420d800e 0x84600383f8841f 0xd4a109c3a10bad))) (q (q (w 0x1c0084215800e 0x85e24f85d68023 0xf9a10cc43306a9 0x1c39742218866) (w 0x8ce00382d28447 0x5da11ac0070a5d 0x142eb4177800e 0xb601685d6800b)) (q (w 0x175a039c00700e5 0x26c2eb405780ae 0x8de00389068137 0x24ea11cc9550bad) (w 0x1c34c4241800e 0x34e21980d2848b 0x175a128c6a90bad 0x37c2eb40d581aa)))))) (q (q (q (q (q (w 0x25604a85d681bf 0x40a062c0c50bad 0x4742eb4103800e 0x50e0038142823b) (w 0x52206bc00701ad 0x10cc1be4007800e 0x46608c85d68293 0x16f42d786f70b81)) (q (w 0x96e037881e84ab 0x4fa12ec451025d 0xeac470413f8852 0x7dc119425f82e6) (w 0x25e17c809684d3 0x4da100c2d70401 0x6ea09bc5070c8e 0x5411541bb8306))) (q (q (w 0x5dc2d24015845a 0xf8c103422d8b3e 0x24c04781ac84d7 0x3b2047c199028a) (w 0x72c0e388e3030e 0x24e0a781310932 0x17120ccc89302e1 0x34a0e3c0170abe)) (q (w 0x5c2d7426d8186 0x36c0394017838e 0x9be3208130838f 0x169c0f4882f0cfd) (w 0x265c2e941e98002 0x9e607684511212 0x174a011c0230399 0x73c0df8847027e)))) (q (q (q (w 0xfd41d482a30bb2 0x9e40d3802302ea 0x4cc0f485db0e56 0x12e42a48541045e) (w 0x57c0b682350aba 0x87c2c180a702ce 0x17542d3824d044a 0x9bc1f785d90002)) (q (w 0x10c02e80788047 0x160c053816f02d2 0x42d3802304a6 0x18bc0a481188047) (w 0x20c0394079904a 0xfdc006862f046a 0x32c3fb81750c9e 0x2424227845908a2))) (q (q (w 0x59c0b6855d0a82 0x176403c85db0e56 0x174c13085d5104a 0x3601182a10002) (w 0xa84006812b0375 0x164a006c0230002 0x7cc094829511f2 0x6cc27084dd002a)) (q (w 0x169c0b384b90776 0x4bc18f83e10002 0x114420c81270bfa 0x10a00ac1670aba) (w 0xafc2c1805d014e 0x169c00a85d904ae 0x176c00685d50002 0x21640e540158e56))))) (q (q (q (q (w 0x1e5c06c805d0472 0xd6c00285c70dd2 0x12f400680150936 0x79c00085a702e2) (w 0xd6c0f38078801b 0x36c26d400d801a 0x169c2e380b50316 0x8c00685b30002)) (q (w 0x7d43a685c8802b 0x4842c140798b66 0x42d38079014e 0x36011800d002a) (w 0x47c09081c70b25 0x10ea00ac5b30002 0x142440f82f90e72 0x8c00a84990f5a))) (q (q (w 0x3421481670aa2 0x6b43c3825a80f3 0x364334807900ae 0x5433c849900e6) (w 0x48408f8001001a 0x1e418440738046 0x164c334851b0e26 0x19406c811f0006)) (q (w 0xc6404284bd00c2 0x6642bb80430316 0x2d415885db041e 0x5403985c7004a) (w 0x8c00684290ba6 0xc22001c0010b4e 0x66418c80850e42 0xcc03282b1041e)))) (q (q (q (w 0x1bca006c0430316 0x5625386b504ca 0x1344078828d022d 0x2a40a940238a1a) (w 0x16fa019c24b0b06 0x5e00b80738446 0x1e603080e70229 0x20e19683970929)) (q (w 0x2162c180a70315 0x20f2002c005074d 0x126441940cb83c2 0x45e24c865281cf) (w 0x59c28f87570085 0x4860ee80f08233 0x4c204dc4250135 0x9dc409864f040a))) (q (q (w 0x4fe1408222824f 0x73c0ba805312cd 0x5c40d881c9097a 0x4c20a9c28101b6) (w 0x19c2ce89251252 0xfa0b4c49900ba 0xbc1c7408d811a 0xe94128402f80f6)) (q (w 0x5be1d2868280f7 0x23a0d3c3a504b5 0x6840bf405780ae 0x5fe168887507e6) (w 0x11cc19b844f012d 0x68602c859c812f 0x100a0d8c2b1035d 0x86c25341938326)))))))) (q (q (q (q (q (q (q (w 0x6d411841bb83f6 0x58c27d81f70e3e 0x2de25680b6837f 0x14a0e3c0d90409) (w 0x12f408a820d02ea 0x79c2df41c982e2 0x73c4b581e78e3e 0x72607481c9010a)) (q (w 0x7a6000871f0b7d 0x17240e481f38b4e 0x16cc0e783a5000a 0x12c40ee871e83f7) (w 0x5d40c281f90952 0x194029827f04fa 0x3a40bb822300c2 0x7242d380010b7e))) (q (q (w 0x7ec1d280050b92 0x7642df41858b66 0x1fe409841c98002 0x12640e4859d0492) (w 0x61401880d90ef2 0x7ee40981308393 0x5d437785610ba5 0x264404880ed0baa)) (q (w 0x2463bc81fb0256 0x10dc0de83bd0281 0x6ec22a8175025e 0x137427881d104ee) (w 0x7542c180a50f66 0x1a24048859d12d6 0x1434276855b0aa2 0x57c0b381730086)))) (q (q (q (w 0x38c0e485d902c6 0x1724002803101b2 0x89c0c28261074a 0xc60f480010b7e) (w 0x53c16885090421 0x5d40c881cb0baa 0x17403380530b3a 0x172400284990062)) (q (w 0x7a018c185074a 0x104c12283850926 0x17240ba85d5042a 0x51c0058131038e) (w 0xb441088509091e 0x5d40c1818f0baa 0x17402981cb0896 0x49a048c5c90932))) (q (q (w 0x2072052c14702a2 0x3b42ea83d905a2 0x29624c80a5022e 0xf742ea850902fd) (w 0x2b406c80a502aa 0x24402181150162 0x1a2428c82610b3a 0x5c425e807902e6)) (q (w 0x160a048c5c90b4e 0x2440d9870f12d6 0xc42d38171097a 0xc60c283a5000a) (w 0x160c0f980a70389 0xc40e7859d12d6 0xc40e781e68123 0xb6c48940318122))))) (q (q (q (q (w 0x2961c782008123 0x732071c8550005 0xab2076c1cb080e 0x12c208bc0310d5e) (w 0x42c2d9412783ba 0x3b2085c5bf0b4e 0x10c2ce805d02ca 0xe9a097c499038a)) (q (w 0x60c2ce41418062 0x6ac1bc867682a3 0x60e01885c682cb 0x4c400c890100a5) (w 0x176a029c23f072a 0x1674029818588da 0x10c0e285050b26 0x197c2d9815f02a6))) (q (q (w 0x160c05480010b7e 0x10a029c0310b8e 0x8fc2c180a902d2 0x197c0a085c700a6) (w 0x7dc0ac41698062 0x171c05585b302b3 0x204c11d41ab8062 0x2142ce81b381b2)) (q (w 0x169c05581ab038a 0xc42e3858302d2 0x4b4054812e8157 0x160c01885c70156) (w 0xe32002c0050157 0x4b60dc820707c6 0x16a029c0530009 0x542df824f023e)))) (q (q (q (w 0x12f428284fb0b26 0x57c0b180db0b3a 0x2a404281c502e2 0x562d980310b8e) (w 0x169c11f812f00a5 0x160c054865f002a 0x247200ac0310b8e 0x4c40c581c501b2)) (q (w 0x5942e385830152 0x197c00280ab002a 0x540b2812f0062 0x160c32f80050152) (w 0x1601885c70156 0x164a00ac0a90231 0x6d445a4053872a 0x1400a818280b7))) (q (q (w 0x126401140058b06 0x9c4cc4015829e 0x540508335048e 0x8e002896b021a) (w 0x12642df805b0e3d 0x12f43cb816309f6 0x8c013c5a702e2 0x60c0b6817d02c6)) (q (w 0x41411b80928047 0x43400a80a1048e 0x58c002896b0062 0x16e05a85a6802b) (w 0x60c01180150232 0x16cc492823a8047 0x1ba402e81bf01b2 0x16fc2d380b50f2e)))))) (q (q (q (q (q (w 0x5c425e896b0932 0x96401880150b8e 0x172200ac0050046 0x61c4cd40238bee) (w 0x91c09981311082 0x174c11e82b10786 0x144b581550bb2 0x171c01381670a76)) (q (w 0x12049c031002a 0x2d439140ab8496 0x58c27d85b30b4e 0xc404985c70156) (w 0x1dbc0738130821b 0x82426980fd06e6 0xc41d38093021a 0x540aa800512d6))) (q (q (w 0x23140df80428127 0x44a073c9590b92 0x3f60b884bd0366 0x1401e824b0bb1) (w 0x59c29d80310b8e 0x24c00a85d50ba6 0x142407385b2821b 0x5f424c85bf0b4e)) (q (w 0x171c049801502da 0x3f2073c031021a 0x176400280b504b2 0x14ec002896b007a) (w 0x39c01885c702ce 0x542e980930baa 0x11b200ac10d0b4e 0x5ac00240938a0a)))) (q (q (q (w 0x56002896b002a 0x9aa073c23d0009 0x6e44a3873d06c2 0x176a07ec015000a) (w 0x52c321410d91ce 0x1a4247800b0222 0x53c09881e1008a 0x1012022c0150932)) (q (w 0x51c0f2801b023a 0x5401884990256 0x16fa00dc00512d6 0x1a62c985b302a6) (w 0x39c2d380b50215 0x11ba085c0310b8e 0x102c1bd8373020e 0x61c12181df1022))) (q (q (w 0xc424c80bd0042 0x4c4002896b002a 0x1144b540218282 0x1a40858021000a) (w 0x8601885c7004e 0x1162d088e70b3d 0x422017c11b005d 0x11401786e901b2)) (q (w 0x1540f08171097a 0x25ac01885c70236 0x2ac07e85db000a 0x84085813100d2) (w 0x28a00dc01b0282 0x5403a80870fde 0x15c420640218282 0x8409881870836))))) (q (q (q (q (w 0x504002896b0932 0x5e00b8005048e 0x52c05c80ef0131 0xe4015800b026a) (w 0x46c073813103c2 0x504002896b002e 0x5e0028247002a 0x5c2e9805b0019)) (q (w 0x171c0a08367002a 0xf0a00bc01b0062 0x784015800b0c0a 0x91c11e81310236) (w 0xac40b385930a76 0x16cc2e985d9027e 0x144b584990b7e 0xed40f580310b8e))) (q (q (w 0x50400a801b002e 0x8601385c6802f 0x5e05580170062 0x174c2d388c50019) (w 0x171c1b38015002e 0x5e00d81410062 0x2ec00582ed0425 0x5401881390942)) (q (w 0x840a0800512d6 0x1200ac031002e 0x3b2002c0150732 0x28402e814f020a) (w 0x5c425e818b022a 0x5e0028854802b 0x6e05a809b0b8d 0x1fc0fe88c309e1)))) (q (q (q (w 0x10a400a40218436 0x5607480590b3a 0x16ca013c00510b9 0x49a00ac5c9002a) (w 0x1c7c143827f04fa 0x7d403085a70446 0x542d9802b82ee 0x1640db40158b92)) (q (w 0xc6002849a805f 0x167201cc0170b39 0x9c2ce40458286 0x171a02dc94f00ab) (w 0x16c2df4069835a 0x1724454830080ff 0x26617c892c810f 0x36406d81250b25))) (q (q (w 0x9b4005409b800a 0x43c0d840a38526 0xe0417c82cf0332 0x36c2c9839509de) (w 0x2ae00282b101b2 0x115422987950a29 0x156c2ec80dd11f6 0x16ca05cc07f02be)) (q (w 0xdc25940bd821a 0x62c08a8211001e 0x11740fc826504c6 0x9fc25b81290aae) (w 0x15440b884bd04fa 0x4dc253403782ce 0x2e605c85be81cf 0x222077c39f0921))))))) (q (q (q (q (q (q (w 0x2ac2e94089800a 0x2e403785c700fe 0x16cc06c80db0112 0x43c00640898046) (w 0x2242ed40ab8362 0x28405a80688113 0x208403a80ec80d3 0x13ca03ac427029a)) (q (w 0x1c7c03081dd03b6 0xbe4179836e81db 0x17403a87cd0b92 0x14ac033859d000a) (w 0x44c08a80a102e2 0x33405b40098012 0xb442b1810305f2 0x14ac19985d50b92))) (q (q (w 0x18400280a102e2 0x4541da815b001e 0x89c0c58171097a 0x1fc004807f0172) (w 0x2605c80890b66 0x25a017c005005d 0x174c2e48563066a 0x14ac01783b50baa)) (q (w 0x5c40c5855b0a42 0x1fc00485c702be 0x2242d985d90172 0x156c07785d28013) (w 0x169a05bc01d02be 0x2dc066c5c70dd2 0x1fc0048171097a 0x2604485d90172)))) (q (q (q (w 0xc6c05bc721060d 0xe2404f85630206 0x167403080170bc6 0x17440bb800f00b2) (w 0xccc0c581710a56 0x2405c80890b66 0x9f4191884c813f 0x155c25383b11212)) (q (w 0x18437584b50a72 0x2bc2ef85d110d2 0x3c05c809f0b8e 0x14142d985d102ee) (w 0x5c4295815f0ab6 0x240c581670a76 0x2604485d900fe 0x247a04fc34f0945))) (q (q (w 0x12f408a805d00ea 0x28403787cd02e2 0x124a077c0050316 0xe3407782e10f06) (w 0x1bc35786450096 0x140c580a1035a 0x12d41a885148097 0x17642e98061012e)) (q (w 0x57c2ad802f076a 0x12f408a800f0a42 0x12c2e380af02e2 0x2e403f85db0316) (w 0x45a007c0090112 0x3ec16b83ff0106 0x2341da838d0c8a 0x23c0d6807b0d5e))))) (q (q (q (q (w 0x24066800500de 0x5c425e80a10172 0x22403f800f0316 0xed4052835c8097) (w 0x1bc047807b0d5e 0x29c2cd85c70b12 0x16ec2d6813f016a 0x3c0c580a10096)) (q (w 0x2404480b900fe 0x31403a4009800a 0x12e2638092801f 0x16ca017c023005d) (w 0x240af850508da 0x2cc36280ea8013 0x2ac006803b00fa 0xee0af850506ce))) (q (q (w 0x1722004c0090b7d 0x160a015c5b30056 0x19448640758496 0x34c43385c680f7) (w 0xfe060803e80fb 0x1674043807d0ac5 0x62c02c852b0142 0x8c2e485b302e2)) (q (w 0x2da03ec0050baa 0x14ac03285630102 0x12c0f6861700f2 0xa0c27b838701a2) (w 0x7419981b90bb6 0x184035401d8b92 0x171c15881b102ba 0x1754454807d003a)))) (q (q (q (w 0x174c2e48023005e 0xac00a80090b66 0x760ca812c802b 0x8e04580f3009d) (w 0xbe421d82650445 0x10c08a80a10f9a 0x59c2a88171097a 0xabc0c6402b800a)) (q (w 0x28406180c70a5a 0xe0c0d686b3059e 0x11fa017c00500de 0x1bc091819510a6) (w 0x14c011404b800a 0xa0403b87cd0656 0x88c028824b0142 0x26c09880190316))) (q (q (w 0x9240b38551047e 0x1424015805d0baa 0x9b40aa80a30586 0xdfc2a0894f0b3a) (w 0x2402d85b3002a 0x57c2828185000a 0xf7c01b40198b66 0x17542848223077e)) (q (w 0x14ec2388481002e 0x253c2ce82b102ce 0x642e3810d0ba6 0x662d9800900b6) (w 0x762d9801d0219 0x167403381d90065 0x7600e85c7004e 0x3ec1d180910fb1)))))) (q (q (q (q (q (w 0x2c01680470326 0x14037800f084e 0x6a422780e6801f 0xfc00783b50e56) (w 0x12c2ed828301be 0x23f414e400f8b66 0x3c2ce8067005e 0xfc02585db0506)) (q (w 0x1d2007c01d0b66 0x3c2e3800d0152 0x2400c801d0ba6 0x452006c01506ce) (w 0x12f403d80ed0f5e 0xbe421a400f82e2 0x6600286e707da 0x21b200ec681086d))) (q (q (w 0x140b884bd117e 0xae001859c8047 0x5c425e801b0f16 0x21b200dc5b30046) (w 0x400d807100b2 0x38c2ce401b800a 0xa60538028805b 0x16740c083f10005)) (q (w 0x67c0b884bd08f2 0xd425784e303c6 0x83405680b102ee 0x6c0ac85c901d2) (w 0x1bf200dc06d0b66 0x1142ea402f800a 0xe3c1ae802f0006 0xbe42c983470d5e)))) (q (q (q (w 0x140fb84ab0796 0x14c04c84ee805f 0x1644b380d90b26 0x176c42e859d00ce) (w 0x28405a85c7005e 0x56400285b303ee 0x8d425e8551097e 0x7dc0b8816702c6)) (q (w 0x6c00085d90b66 0x36401381a0805f 0x171c017801b035a 0xa401180a1016a) (w 0x6c0e2802c8037 0x6e00085a7000a 0x16ac45588eb0b59 0x50c2ef4023813a))) (q (q (w 0x7dc134890f0276 0x59c25c817b0046 0x162a011c16309da 0x97c4b3841312ae) (w 0x5ec00085a900ce 0x9a43f3890e804f 0x12f40bd802703ee 0x13b40b384b902e2)) (q (w 0x6c2ea802302c6 0x17bc48740238002 0x1b40fb82690dee 0x12e427684bf0046) (w 0x6c000816702c6 0x177a011c5d502f6 0x1a84118402781ae 0x2fc09d81d703a6))))) (q (q (q (q (w 0x175407280270053 0x58c27681670972 0x1e5c03186e9016a 0x9e2ce8171097a) (w 0xe544ab88ad0701 0x74c350402d800a 0xa42ca402f83ae 0x3940318027005a)) (q (w 0x1ba43cb854301b2 0x17540bd806d016a 0x1674011808f0b8e 0x59c25c8171097a) (w 0x5b42a0816309da 0x9e00d8001076a 0x7d411980210481 0x403885a5045a))) (q (q (w 0x9c2ce80230baa 0xa606b897a8043 0x17c0bd802f0385 0x8cc08a80b10452) (w 0x5c425e80290316 0x243c031802e8053 0x39405f813b03fe 0x59c25c817b0bf6)) (q (w 0x1a82016c16309da 0x68c2ec81c102c2 0x230c0d281c30aaa 0x7bc0f8822900be) (w 0x90408a80ad0162 0x1204016818b0466 0x5c42ad84bd0052 0x6c1da802102be)))) (q (q (q (w 0x167401185d502f6 0xc741824021804e 0x82011c43b086e 0x5e00b80038006) (w 0x4f402180130785 0x4e0b3853b0162 0x147401185a30759 0xfc407087af0a72)) (q (w 0x2d405883670aa2 0x12e40fb8003038a 0x16400b859d02ce 0x1f8a001c0170b3a) (w 0x167400080e90bde 0x16400d81670972 0xe00b859d0006 0x86133802f0c11))) (q (q (w 0x16406c80690389 0x7fc133822a8047 0x17ec0b384b9021e 0x3a4000801b0bde) (w 0x8c40318020804f 0x17ec2f780270086 0x12e400080e901ca 0x6c0b184ed02ce)) (q (w 0x1674001802300b2 0x16cc00085a7002e 0x69447282028007 0x6e002834a802f) (w 0x13ba010c005103d 0x1416c4023800a 0xa60028532804f 0x1a016c00501a9))))))))) (q (q (q (q (q (q (w 0x1407f4007800a 0xbe213859c800b 0x1672019c1910b39 0x63c2ce4035829a) (w 0x11633c859c806f 0x1672023c8270b39 0x181c2ce404f8176 0x166410859c80a3)) (q (w 0x167202dc4a10b39 0xc004405f8196 0x18600185be8013 0x19e01c8063929e) (w 0x4fc02985090039 0x7dc0b3855100c2 0xb2200ec0670b66 0x1054007843b0636))) (q (q (w 0x4fc39585db0a12 0x59c2a881f706ce 0x16cc00e85bf00ce 0x54030400f8006) (w 0x135a007c003001e 0x1540074015851e 0x12442278006801f 0x9542e2858f072a)) (q (w 0x35c0bd826901b6 0xc2d785c103ee 0x19c0078163097e 0x5a003c00f129e) (w 0x1c033822708d6 0x1c0228030800f 0x18405e80630012 0x3403040078b4e)))) (q (q (q (w 0x984001c003000e 0xc0a88148800f 0x1f14105880a8013 0xc004822104e6) (w 0x8c02687908013 0x3d40028759072a 0xe400440058006 0x178c438825c8013)) (q (w 0x360af855b0bc2 0x3e2e9872b04bd 0xa006c175001a 0xe401540178f6e) (w 0x8e2538048803b 0x164c2df82910bb5 0x1414011827701ea 0x1764001800d02be))) (q (q (w 0x2601c8009003a 0x1752006c2770005 0xcc001400f801e 0x8e0648002803b) (w 0xa018c0f90005 0x9c4001403381ee 0x1261398002808b 0xa026c2750005)) (q (w 0x54400140538272 0xde01b800280c3 0xa031c1570005 0x6740014067832e) (w 0x11e023800280d3 0xa028c0510005 0x33c001406b9102 0x16e02d800280db))))) (q (q (q (q (w 0xa008c0070021 0x940014071812a 0x1d64c98002804b 0x5fa001c16f0005) (w 0x1c01d4077800e 0x1e00380148077 0x86200ac0390ba9 0x3640c584930142)) (q (w 0x21240018101009a 0xcec17c80208007 0x1ba405a82b101b2 0x104c16780030b8e) (w 0x174c284825f0422 0x14840b184d10b4e 0x5d4004803902e2 0xe40078015006e))) (q (q (w 0xa400c400382ea 0x21437485c706be 0x13442d385090016 0x3640b3855102c6) (w 0xc00680330062 0x171a001c0390012 0x164c22780110352 0x262d385bf01ba)) (q (w 0x3e0a28045034d 0x57c0b1855b0011 0x3c00280250013 0xe41da8003006e) (w 0x176c01d86e8800b 0xac008c5d30b7e 0x171c0b185a709a2 0x141da8037001e)))) (q (q (q (w 0x202a002c0390006 0x1a441140158246 0x169a00cc3b500c2 0x58c26880190022) (w 0x5401b800f0b8e 0xe400283b500c2 0xb400540058006 0x102007c06f00ae)) (q (w 0xed40d4804b089e 0x6e418a800c8023 0x4401280090406 0x5c0018039076a) (w 0x6240134009800a 0x6a4037800f08de 0x85c042400f8336 0x3406c80310046))) (q (q (w 0xed42d38145001e 0x2400280030072 0x134439b800c8007 0xc2e381630b4e) (w 0x27c00d4003800a 0xabc17a80430142 0x142401e86eb0b8e 0x14f42ec85d30baa)) (q (w 0x13c318400582e6 0x174c00585c7066e 0x51417c81710a42 0x14c0f5806300b6) (w 0xe400183b5000a 0x14030889c800b 0xd402f40098006 0x460048048801f)))))) (q (q (q (q (w 0x34018800f00e9 0x924008806b0012 0x1ca001c003000a 0x87433d40058056) (w 0x4c03c81030242 0x174c2ec85a7000a 0x1344286802b0b7e 0x156c06e800582c6)) (q (w 0x22a410a815f082e 0x5d400e85d50b92 0x11a004c00d0006 0x12006c02f0a02) (w 0x156c07880dd03b6 0x58c0af85bf0a1a 0x17242ea802b1152 0x1740998050800b))) (q (q (w 0x134429e81150782 0x341d4816302e6 0x17b42e980d9000a 0x19a002c0030012) (w 0xdbc0bc80d9070a 0x262e4820305f2 0x176c00f80070445 0x40c03b85090012)) (q (w 0x484454807900f6 0x1434268852b0d12 0x58c0b881730b7e 0xe41da85d50056) (w 0xc2e485a7000a 0x19415981ae800b 0x22a4081807900ee 0x174c2e485d50a12)))) (q (q (w 0x58c0b984d10d12 0x2a003c0030072 0x1c402c803f00da 0xe41da800700a6) (w 0xe02a80050006 0x253c0014005838a 0x29c00240038b7e 0xc00085a70b06)) (w 0x30732 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h48 h55 h59 h61 h79 h92 h94 h95 h103 h112 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u38 := (R u56 (R u40 (R u39 Z2014 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2017 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2021 39) 40) 56)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1262,Z2733,(R u1 Z9 1)⟩,⟨(R u1 Z421 1),Z1503,Z3177,(R u1 Z421 1)⟩,⟨Z701,Z2077,Z3596,Z701⟩,⟨(R Z1046 u17 17),(R Z2326 u125 125),Z3930,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1323 82),(R (R Z2802 u114 114) u120 120),(R u65 Z127 65)⟩,⟨Z512,(R u92 Z1649 92),(R u63 Z3268 63),Z512⟩,⟨(R u72 Z820 72),(R u34 Z2131 34),Z3722,(R u72 Z820 72)⟩,⟨(R u18 Z1083 18),(R Z2379 u112 112),Z4035,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1425 92),Z2948,(R u65 Z227 65)⟩,⟨Z554,(R (R Z1795 u97 97) u103 103),Z3341,Z554⟩,⟨(R Z941 u17 17),Z2209,Z3803,(R Z941 u17 17)⟩,⟨Z1167,(R (R Z2616 u55 55) u59 59),Z4074,Z1167⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1447,Z2994,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u15 Z630 15),(R (R Z1901 u97 97) u103 103),Z3517,(R u15 Z630 15)⟩,⟨(R u18 Z983 18),Z2265,Z3864,(R u18 Z983 18)⟩,⟨(R u72 Z1211 72),(R u56 Z2665 56),Z4160,(R u72 Z1211 72)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,(R Z2747 u125 125),(R u65 Z28 65)⟩,⟨(R u65 Z440 65),Z1509,(R Z3201 u61 61),(R u65 Z440 65)⟩,⟨(R Z721 u94 94),(R Z2089 u33 33),Z3616,(R Z721 u94 94)⟩,⟨Z1057,Z2339,Z3939,Z1057⟩⟩,⟨⟨Z139,Z1355,(R u127 Z2850 127),Z139⟩,⟨(R u15 Z519 15),(R u98 Z1736 98),Z3317,(R u15 Z519 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2151 98),Z3738,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),Z2488,Z4044,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1429 92),(R (R Z2961 u123 123) u125 125),(R u65 Z237 65)⟩,⟨(R Z561 u79 79),(R u98 Z1839 98),Z3462,(R Z561 u79 79)⟩,⟨Z951,(R Z2220 u123 123),Z3826,Z951⟩,⟨(R Z1179 u95 95),Z2632,(R (R Z4124 u48 48) u112 112),(R Z1179 u95 95)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z1469 u31 31) u61 61),Z3003,(R u72 Z329 72)⟩,⟨(R u15 Z634 15),(R u98 Z1938 98),Z3539,(R u15 Z634 15)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z2297 u47 47) u61 61),Z3874,(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u72 Z1222 72),Z2693,(R u72 Z1222 72),(R u72 Z1222 72)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1282 u81 81),(R Z2752 u125 125),(R u1 Z100 1)⟩,⟨(R u65 Z447 65),Z1516,(R (R (R Z3226 u94 94) u125 125) u128 128),(R u65 Z447 65)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2106,Z3632,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1064,Z2363,Z3951,Z1064⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1367 u31 31) u59 59),(R u56 (R Z2881 u55 55) 56),(R Z191 u66 66)⟩,⟨(R u15 Z529 15),(R u39 Z1763 39),Z3323,(R u15 Z529 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2163 98),Z3756,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1126 u94 94),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4055,(R Z1126 u94 94)⟩⟩,⟨⟨(R u72 Z276 72),(R u92 Z1436 92),Z2966,(R u72 Z276 72)⟩,⟨(R u92 Z597 92),(R u39 Z1866 39),Z3467,(R u92 Z597 92)⟩,⟨Z962,Z2226,Z3837,Z962⟩,⟨Z1184,(R Z2642 u123 123),Z4132,Z1184⟩⟩,⟨⟨(R u72 Z400 72),Z1490,Z3071,(R u72 Z400 72)⟩,⟨Z652,(R Z1955 u104 104),Z3560,Z652⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2303,Z3882,(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1236,Z2700,Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1288,Z2787,(R u65 Z117 65)⟩,⟨Z455,(R (R Z1628 u28 28) u31 31),(R u127 Z3260 127),Z455⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z2119 34),Z3686,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1072 u81 81),Z2375,Z3959,(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1393 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),(R u1 Z211 1)⟩,⟨Z541,Z1782,Z3333,Z541⟩,⟨Z934,(R (R Z2195 u47 47) u59 59),Z3774,Z934⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4063,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z293,(R u92 Z1440 92),Z2978,Z293⟩,⟨Z618,Z1887,Z3496,Z618⟩,⟨(R Z966 u81 81),Z2253,Z3854,(R Z966 u81 81)⟩,⟨(R u56 Z1191 56),(R Z2646 u123 123),(R (R Z4139 u48 48) u112 112),(R u56 Z1191 56)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z3096 u28 28) u59 59),(R (R u72 Z404 72) u104 104)⟩,⟨Z664,Z2064,Z3578,Z664⟩,⟨Z1032,Z2315,Z3886,Z1032⟩,⟨Z1254,(R (R Z2726 u55 55) u61 61),Z1254,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1265,Z2736,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z423 1),Z1504,(R Z3198 u61 61),(R u1 Z423 1)⟩,⟨Z706,Z2083,Z3613,Z706⟩,⟨Z1051,(R Z2328 u125 125),(R (R Z3931 u48 48) u112 112),Z1051⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u82 Z1328 82) 92),(R (R Z2805 u114 114) u120 120),(R u65 Z128 65)⟩,⟨(R u15 Z513 15),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 (R u56 Z3269 56) 63),(R u15 Z513 15)⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z2134 34),Z3724,(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1087 18),(R Z2381 u112 112),Z4039,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1426 92),Z2958,(R u65 Z231 65)⟩,⟨Z558,(R u98 Z1827 98),Z3424,Z558⟩,⟨Z948,Z2214,Z3806,Z948⟩,⟨Z1171,(R (R Z2619 u55 55) u59 59),Z4077,Z1171⟩⟩,⟨⟨(R u15 Z317 15),Z1452,Z2995,(R u15 Z317 15)⟩,⟨(R u15 Z631 15),(R (R Z1904 u97 97) u103 103),Z3521,(R u15 Z631 15)⟩,⟨(R u82 Z997 82),Z2269,Z3866,(R u82 Z997 82)⟩,⟨Z1213,Z2681,Z4161,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1274,(R Z2748 u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z441 65),Z1510,Z3220,(R u65 Z441 65)⟩,⟨(R Z722 u94 94),Z2093,Z3618,(R Z722 u94 94)⟩,⟨Z1058,(R (R Z2351 u38 38) u48 48),Z3944,Z1058⟩⟩,⟨⟨(R u72 Z172 72),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2855 u103 103) u120 120),(R u72 Z172 72)⟩,⟨Z522,(R u98 Z1739 98),Z3318,Z522⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3739,(R u82 Z906 82)⟩,⟨(R u82 Z1114 82),Z2499,Z4045,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1430 92),(R Z2962 u123 123),(R u65 Z238 65)⟩,⟨(R Z563 u79 79),(R u98 Z1841 98),Z3463,(R Z563 u79 79)⟩,⟨Z952,(R Z2221 u123 123),Z3830,Z952⟩,⟨(R Z1180 u95 95),Z2633,Z4127,(R Z1180 u95 95)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z1470 u31 31) u61 61),Z3004,(R u72 Z332 72)⟩,⟨Z643,(R u98 Z1948 98),Z3540,Z643⟩,⟨(R u82 Z1008 82),(R (R Z2299 u47 47) u61 61),Z3875,(R u82 Z1008 82)⟩,⟨(R u72 Z1225 72),(R (R Z2695 u114 114) u120 120),(R u72 Z1225 72),(R u72 Z1225 72)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1283 u81 81),Z2753,(R u1 Z101 1)⟩,⟨(R u65 Z449 65),Z1519,(R (R (R Z3227 u94 94) u125 125) u128 128),(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2109,Z3639,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1065,Z2364,(R (R Z3952 u48 48) u112 112),Z1065⟩⟩,⟨⟨(R u1 Z205 1),(R u92 Z1369 92),Z2912,(R u1 Z205 1)⟩,⟨(R u15 Z530 15),(R u39 Z1765 39),Z3325,(R u15 Z530 15)⟩,⟨Z917,Z2170,Z3763,Z917⟩,⟨Z1129,Z2525,(R (R Z4056 u48 48) u112 112),Z1129⟩⟩,⟨⟨Z281,(R u92 Z1437 92),Z2968,Z281⟩,⟨(R u92 Z607 92),(R u39 Z1867 39),Z3488,(R u92 Z607 92)⟩,⟨Z963,Z2233,Z3840,Z963⟩,⟨(R u56 Z1186 56),Z2643,(R (R Z4135 u48 48) u112 112),(R u56 Z1186 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z3092 u59 59),(R (R u72 Z401 72) u104 104)⟩,⟨Z653,(R u40 (R u39 Z1962 39) 40),Z3572,Z653⟩,⟨(R u82 Z1012 82),Z2304,Z3883,(R u82 Z1012 82)⟩,⟨Z1239,(R (R Z2721 u55 55) u61 61),Z1239,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1293 18),Z2788,(R u65 Z118 65)⟩,⟨Z486,(R (R (R Z1629 u16 16) u28 28) u31 31),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z486⟩,⟨(R u72 Z814 72),(R u34 Z2122 34),Z3703,(R u72 Z814 72)⟩,⟨(R Z1074 u81 81),(R Z2376 u112 112),Z3960,(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1421 92),(R (R Z2938 u59 59) u61 61),(R u1 Z212 1)⟩,⟨Z546,Z1792,Z3335,Z546⟩,⟨Z935,(R (R Z2196 u47 47) u59 59),Z3787,Z935⟩,⟨(R (R Z1154 u31 31) u55 55),Z2594,Z4064,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1441 92),(R Z2990 u50 50),(R Z298 u66 66)⟩,⟨(R u15 Z621 15),Z1888,Z3500,(R u15 Z621 15)⟩,⟨(R Z967 u81 81),Z2257,Z3858,(R Z967 u81 81)⟩,⟨(R u56 Z1197 56),Z2647,(R (R Z4140 u48 48) u112 112),(R u56 Z1197 56)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),(R (R Z1499 u95 95) u125 125),(R u92 Z3112 92),(R (R u72 Z405 72) u104 104)⟩,⟨(R Z665 u79 79),Z2065,Z3579,(R Z665 u79 79)⟩,⟨Z1038,Z2317,Z3923,Z1038⟩,⟨(R Z1256 u17 17),Z2727,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1267,Z2738,(R u65 Z24 65)⟩,⟨(R u1 Z424 1),Z1506,(R Z3199 u61 61),(R u1 Z424 1)⟩,⟨(R Z718 u94 94),(R Z2086 u33 33),Z3614,(R Z718 u94 94)⟩,⟨Z1052,Z2329,Z3934,Z1052⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u82 Z1329 82) 92),(R u127 Z2843 127),(R u65 Z129 65)⟩,⟨(R u15 Z517 15),(R (R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u38 38) u50 50),(R u63 Z3271 63),(R u15 Z517 15)⟩,⟨(R u18 Z890 18),(R u98 Z2145 98),Z3733,(R u18 Z890 18)⟩,⟨(R u82 Z1103 82),(R u127 Z2420 127),Z4040,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1427 92),(R (R Z2959 u123 123) u125 125),(R u65 Z232 65)⟩,⟨(R Z559 u79 79),(R u98 Z1828 98),Z3445,(R Z559 u79 79)⟩,⟨Z949,(R Z2217 u123 123),Z3809,Z949⟩,⟨(R Z1176 u95 95),Z2621,Z4078,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1453,Z2997,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u15 Z632 15),(R u98 Z1936 98),Z3524,(R u15 Z632 15)⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2275 u112 112),Z3868,(R u92 (R u82 Z998 82) 92)⟩,⟨(R u72 Z1214 72),Z2682,Z4167,(R u72 Z1214 72)⟩⟩⟩,⟨⟨⟨Z88,Z1277,(R Z2750 u125 125),Z88⟩,⟨(R u65 Z443 65),Z1512,(R (R Z3224 u125 125) u128 128),(R u65 Z443 65)⟩,⟨(R Z723 u94 94),Z2102,Z3619,(R Z723 u94 94)⟩,⟨Z1059,Z2361,Z3945,Z1059⟩⟩,⟨⟨Z175,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u56 Z2870 56),Z175⟩,⟨(R u15 Z524 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3319,(R u15 Z524 15)⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3741,(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4049,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1432 92),(R (R Z2964 u123 123) u125 125),(R u65 Z239 65)⟩,⟨Z565,(R Z1850 u104 104),Z3464,Z565⟩,⟨Z960,(R Z2222 u123 123),Z3832,Z960⟩,⟨(R Z1181 u95 95),Z2636,Z4128,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1471 u31 31) u61 61),(R Z3015 u114 114),(R (R Z352 u79 79) u103 103)⟩,⟨Z650,(R u98 Z1949 98),Z3543,Z650⟩,⟨(R u82 Z1009 82),(R (R Z2300 u47 47) u61 61),Z3880,(R u82 Z1009 82)⟩,⟨(R Z1230 u120 120),(R (R Z2696 u114 114) u120 120),(R Z1230 u120 120),(R Z1230 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1285 u81 81),(R u56 Z2755 56),(R u1 Z102 1)⟩,⟨(R u65 Z450 65),Z1520,(R (R Z3228 u94 94) u125 125),(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z2112 u97 97),Z3641,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1069,Z2365,Z3955,Z1069⟩⟩,⟨⟨(R u1 Z206 1),(R u92 Z1370 92),(R (R Z2933 u59 59) u61 61),(R u1 Z206 1)⟩,⟨(R u15 Z531 15),Z1780,Z3327,(R u15 Z531 15)⟩,⟨Z922,Z2174,Z3765,Z922⟩,⟨Z1135,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4059,Z1135⟩⟩,⟨⟨(R u72 Z287 72),(R u92 Z1438 92),Z2969,(R u72 Z287 72)⟩,⟨(R u92 Z610 92),(R u39 Z1868 39),Z3489,(R u92 Z610 92)⟩,⟨(R Z964 u81 81),Z2239,Z3848,(R Z964 u81 81)⟩,⟨Z1187,(R Z2644 u123 123),(R (R Z4136 u48 48) u112 112),Z1187⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z3093 u28 28) u59 59),(R (R u72 Z402 72) u104 104)⟩,⟨Z654,(R u40 (R u39 Z1965 39) 40),Z3574,Z654⟩,⟨Z1023,Z2306,Z3884,Z1023⟩,⟨Z1247,(R (R Z2722 u55 55) u61 61),Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1306 18),Z2789,(R u65 Z125 65)⟩,⟨Z497,(R (R Z1630 u16 16) u31 31),(R u63 Z3265 63),Z497⟩,⟨Z815,(R u34 Z2125 34),Z3706,Z815⟩,⟨Z1076,(R Z2377 u112 112),(R (R Z4025 u48 48) u112 112),Z1076⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1423 92),Z2946,(R u65 Z225 65)⟩,⟨Z547,(R (R Z1793 u97 97) u103 103),Z3337,Z547⟩,⟨Z937,Z2197,Z3789,Z937⟩,⟨(R (R Z1155 u31 31) u55 55),Z2598,Z4069,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R u92 Z1444 92),(R Z2991 u50 50),Z300⟩,⟨(R u15 Z622 15),Z1898,Z3505,(R u15 Z622 15)⟩,⟨Z970,Z2258,Z3860,Z970⟩,⟨(R u56 Z1200 56),(R u56 Z2652 56),Z4153,(R u56 Z1200 56)⟩⟩,⟨⟨(R u1 Z417 1),Z1501,(R u92 Z3113 92),(R u1 Z417 1)⟩,⟨(R Z666 u79 79),Z2070,Z3589,(R Z666 u79 79)⟩,⟨Z1039,(R Z2323 u125 125),Z3924,Z1039⟩,⟨(R Z1259 u17 17),Z2730,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1268,Z2739,(R u65 Z25 65)⟩,⟨(R u1 Z426 1),Z1507,(R Z3200 u61 61),(R u1 Z426 1)⟩,⟨(R Z720 u94 94),(R Z2088 u33 33),Z3615,(R Z720 u94 94)⟩,⟨Z1053,Z2335,Z3935,Z1053⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R u127 Z2847 127),(R u65 Z130 65)⟩,⟨(R u15 Z518 15),(R u98 Z1735 98),(R u63 (R u56 Z3273 56) 63),(R u15 Z518 15)⟩,⟨(R u18 Z894 18),(R u98 Z2148 98),Z3735,(R u18 Z894 18)⟩,⟨(R u82 Z1108 82),(R (R (R Z2430 u79 79) u103 103) u112 112),(R (R Z4041 u48 48) u112 112),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1428 92),(R (R Z2960 u123 123) u125 125),(R u65 Z233 65)⟩,⟨(R Z560 u79 79),(R u98 Z1829 98),Z3460,(R Z560 u79 79)⟩,⟨Z950,(R Z2219 u123 123),Z3823,Z950⟩,⟨(R Z1177 u95 95),Z2623,(R (R Z4115 u48 48) u112 112),(R Z1177 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1464,Z2998,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z633 15),(R u98 Z1937 98),Z3538,(R u15 Z633 15)⟩,⟨(R u82 Z1000 82),Z2276,Z3873,(R u82 Z1000 82)⟩,⟨(R u72 Z1216 72),Z2683,(R u72 Z1216 72),(R u72 Z1216 72)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1280,(R Z2751 u125 125),(R u1 Z99 1)⟩,⟨(R u65 Z446 65),Z1513,(R (R (R Z3225 u94 94) u125 125) u128 128),(R u65 Z446 65)⟩,⟨(R u15 Z735 15),Z2103,Z3620,(R u15 Z735 15)⟩,⟨Z1063,Z2362,Z3946,Z1063⟩⟩,⟨⟨(R u72 Z185 72),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u56 Z2874 56),(R u72 Z185 72)⟩,⟨(R u15 Z525 15),Z1746,Z3321,(R u15 Z525 15)⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3749,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4050,(R u82 Z1121 82)⟩⟩,⟨⟨(R u72 Z275 72),(R u92 Z1433 92),Z2965,(R u72 Z275 72)⟩,⟨(R u92 Z594 92),Z1852,Z3465,(R u92 Z594 92)⟩,⟨Z961,Z2223,Z3835,Z961⟩,⟨Z1182,(R Z2641 u123 123),Z4131,Z1182⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z1473 u31 31) u61 61),(R Z3017 u114 114),(R u72 Z381 72)⟩,⟨Z651,(R u98 Z1950 98),Z3553,Z651⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z2302 u47 47) u61 61),Z3881,(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1235,(R (R Z2699 u114 114) u120 120),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1286 u81 81),(R u56 Z2757 56),(R u65 Z115 65)⟩,⟨(R u65 Z452 65),Z1606,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u65 Z452 65)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R Z2115 u97 97),Z3684,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1070 u81 81),Z2374,Z3956,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),Z1381,(R (R Z2934 u59 59) u61 61),(R u1 Z207 1)⟩,⟨Z536,Z1781,Z3328,Z536⟩,⟨Z924,(R (R Z2191 u47 47) u59 59),Z3773,Z924⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4060,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u72 Z288 72),(R u92 Z1439 92),Z2977,(R u72 Z288 72)⟩,⟨Z613,Z1886,Z3495,Z613⟩,⟨(R Z965 u81 81),Z2252,Z3849,(R Z965 u81 81)⟩,⟨(R u56 Z1189 56),(R Z2645 u123 123),(R (R Z4138 u48 48) u112 112),(R u56 Z1189 56)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z3094 u28 28) u59 59),(R (R u72 Z403 72) u104 104)⟩,⟨Z663,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3575,Z663⟩,⟨Z1027,Z2309,Z3885,Z1027⟩,⟨Z1248,(R (R Z2724 u55 55) u61 61),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u92 (R u82 Z1316 82) 92),Z2799,(R u65 Z126 65)⟩,⟨(R Z509 u66 66),(R (R (R Z1631 u16 16) u28 28) u31 31),(R u63 (R u56 Z3266 56) 63),(R Z509 u66 66)⟩,⟨(R u72 Z817 72),(R u34 Z2128 34),Z3719,(R u72 Z817 72)⟩,⟨(R u18 Z1081 18),(R Z2378 u112 112),Z4034,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1424 92),Z2947,(R u65 Z226 65)⟩,⟨Z548,(R (R Z1794 u97 97) u103 103),Z3339,Z548⟩,⟨(R Z940 u17 17),Z2207,Z3801,(R Z940 u17 17)⟩,⟨Z1158,(R (R Z2615 u55 55) u59 59),(R (R Z4070 u48 48) u112 112),Z1158⟩⟩,⟨⟨(R u15 Z314 15),(R u92 Z1446 92),Z2992,(R u15 Z314 15)⟩,⟨Z628,(R (R Z1900 u97 97) u103 103),Z3506,Z628⟩,⟨(R u18 Z971 18),Z2259,Z3861,(R u18 Z971 18)⟩,⟨Z1210,(R u56 Z2654 56),Z4157,Z1210⟩⟩,⟨⟨(R u1 Z420 1),Z1502,(R (R Z3118 u123 123) u128 128),(R u1 Z420 1)⟩,⟨(R Z670 u79 79),Z2076,Z3591,(R Z670 u79 79)⟩,⟨(R Z1044 u17 17),(R Z2325 u125 125),Z3929,(R Z1044 u17 17)⟩,⟨(R Z1260 u17 17),Z2732,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
