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
private def s2568132 : Store4 := (node (node (node (node (node (lf 90119) (lf 96218744414351) (lf 990912328639266970) (lf 3539291)) (node (lf 792721504878035080) (lf 12953510069) (lf 136355079848104) (lf 102265050841116)) (node (lf 3959660571) (lf 5839052807) (lf 139104664576213) (lf 3959660571)) (node (lf 100617059360903) (lf 7852466261) (lf 3473695) (lf 100617059360903))) (node (node (lf 11208351879) (lf 12953460911) (lf 139103053766813) (lf 3342697)) (node (lf 14161191059) (lf 864791196094234776) (lf 131407411962027) (lf 128655075131446)) (node (lf 837755303000948874) (lf 7181393995) (lf 136905574121688) (lf 837755303000948874)) (node (lf 1450153) (lf 1540279456911376406) (lf 3178801) (lf 1450153))) (node (node (lf 5033287691) (lf 102816485367955) (lf 133606435250403) (lf 3252619)) (node (lf 47832447000599) (lf 12550750362) (lf 16040943847) (lf 1572928)) (node (lf 990878240020267148) (lf 14832738445) (lf 8658067577) (lf 990878240020267148)) (node (lf 129204361732267) (lf 8120901719) (lf 3522875) (lf 129204361732267))) (node (node (lf 11611119757) (lf 1482931) (lf 131407143297191) (lf 3506559)) (node (lf 963870386017198226) (lf 95509714816837451367415836) (lf 134156727763122) (lf 1917034)) (node (lf 1482925) (lf 12470512453668838203410) (lf 3482023) (lf 1482925)) (node (lf 7315365933) (lf 51133398212635) (lf 3342667) (lf 7315365933)))) (node (node (node (lf 1204359) (lf 1071953480082866318) (lf 8389369947) (lf 3408225)) (node (lf 96767761825928) (lf 12953510041) (lf 1630362445917470794) (lf 126454307012636)) (node (lf 6107127827) (lf 127008023044231) (lf 1135043461982863540) (lf 6107127827)) (node (lf 819750800968704134) (lf 14832804051) (lf 3195173) (lf 819750800968704134))) (node (node (lf 13356032135) (lf 1466419) (lf 995415378645057692) (lf 3506539)) (node (lf 12013756563) (lf 1531963) (lf 1062978719843958954) (lf 105565599039546)) (node (lf 981886983751221386) (lf 1486246157188947978) (lf 14020102025498824900700) (lf 981886983751221386)) (node (lf 1908905) (lf 122610110881991) (lf 3277107) (lf 1908905))) (node (node (lf 11476770955) (lf 133603213631667) (lf 1892455) (lf 3539321)) (node (lf 5838659591) (lf 35738222026797) (lf 1990771) (lf 1753174)) (node (lf 19193348110) (lf 581647) (lf 8658034753) (lf 19193348110)) (node (lf 102816082649227) (lf 5973385241) (lf 3350935) (lf 102816082649227))) (node (node (lf 1171471) (lf 1499191) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 1261056275853262856) (lf 175930450911292) (lf 68727597867123) (lf 2031736)) (node (lf 56628540153895) (lf 120410819158163) (lf 3211543) (lf 56628540153895)) (node (lf 11879686285) (lf 1558295504352788506) (lf 3539279) (lf 11879686285)))) (node (node (node (lf 1006706695) (lf 35737416622125) (lf 8389369941) (lf 3539297)) (node (lf 1812111379) (lf 16711606425) (lf 1630361895557480490) (lf 136349911810076)) (node (lf 85232590957988797898440714) (lf 14564270279) (lf 66528306077785) (lf 85232590957988797898440714)) (node (lf 1384489) (lf 14564368533) (lf 3326245) (lf 1384489))) (node (node (lf 92919001325703) (lf 32439284424723) (lf 14967070935) (lf 3342701)) (node (lf 86321931657363) (lf 32439015923739) (lf 200118431989804) (lf 128655343566906)) (node (lf 10478164998020038606860) (lf 129207314768011) (lf 16980541676) (lf 10478164998020038606860)) (node (lf 58827831877675) (lf 122609976533143) (lf 3408183) (lf 58827831877675))) (node (node (lf 13624270987) (lf 1089973376620331187) (lf 1612345298024710182) (lf 3391869)) (node (lf 118207768879251) (lf 68723570860085) (lf 1666395641519685682) (lf 128657491050586)) (node (lf 106113677893785) (lf 63227757764691) (lf 3195139) (lf 106113677893785)) (node (lf 837765199746654346) (lf 136903762043081) (lf 3506497) (lf 837765199746654346))) (node (node (lf 3154239495) (lf 170427993702422) (lf 197919140266024) (lf 126454038577176)) (node (lf 10268876937) (lf 12953452704) (lf 68727597867093) (lf 10268876937)) (node (lf 10847144907794660253702) (lf 133605361344659) (lf 3522841) (lf 10847144907794660253702)) (node (lf 1433647) (lf 121510733439131) (lf 3424599) (lf 1433647)))) (node (node (node (lf 9597689991) (lf 106114751783085) (lf 139103053766869) (lf 3457383)) (node (lf 3422773267) (lf 12953395353) (lf 130307900334283) (lf 105565330604086)) (node (lf 120407060603019) (lf 14564270217) (lf 136905641238745) (lf 120407060603019)) (node (lf 7046832169) (lf 1761367) (lf 3309867) (lf 7046832169))) (node (node (lf 1138699) (lf 11289920815357093109778) (lf 1859683) (lf 3424627)) (node (lf 1677910035) (lf 1414162721943142426) (lf 130307900154029) (lf 117660629778496)) (node (lf 720662262378037388) (lf 14832738507) (lf 139104597410012) (lf 720662262378037388)) (node (lf 10994520702001000833034) (lf 999917878962077846) (lf 3522871) (lf 10994520702001000833034))) (node (node (lf 10537246859) (lf 4094074931) (lf 128108608413863) (lf 3383707)) (node (lf 118209782145171) (lf 35738221977629) (lf 134706483585203) (lf 128658296356966)) (node (lf 434221) (lf 63227757748243) (lf 3293443) (lf 434221)) (node (lf 4094009387) (lf 136903761928345) (lf 3227973) (lf 4094009387))) (node (node (lf 11745222795) (lf 12282388631) (lf 128108608430249) (lf 136349643374616)) (node (lf 7969714099905612644488) (lf 1745101) (lf 13724936103172250435636) (lf 7969714099905612644488)) (node (lf 127005338443943) (lf 5973385299) (lf 3522845) (lf 127005338443943)) (node (lf 1360113478899417126) (lf 999920078253867210) (lf 3359067) (lf 1360113478899417126))))) (node (node (node (node (lf 155655) (lf 131403384971407) (lf 999919527894007962) (lf 3244381)) (node (lf 87970460827784) (lf 12282405017) (lf 1925227) (lf 105563585773596)) (node (lf 6107144219) (lf 1468229559387742214) (lf 139104664576181) (lf 6107144219)) (node (lf 127005875364007) (lf 7852499029) (lf 3490079) (lf 127005875364007))) (node (node (lf 13355835527) (lf 12953460909) (lf 139103053717661) (lf 3359083)) (node (lf 10403111059) (lf 1116998272919437480) (lf 1071986469458690250) (lf 1490998)) (node (lf 981870491076804746) (lf 6107521035) (lf 2072701) (lf 981870491076804746)) (node (lf 11879653513) (lf 1540278906820018198) (lf 3211569) (lf 11879653513))) (node (node (lf 2885902347) (lf 133603213615283) (lf 15705358563) (lf 3375481)) (node (lf 3691175955) (lf 102816283967642) (lf 16040943791) (lf 136352327729216)) (node (lf 990879889489035404) (lf 15906480269) (lf 1056893) (lf 990879889489035404)) (node (lf 102815948431499) (lf 5973401625) (lf 3178813) (lf 102815948431499))) (node (node (lf 13758603405) (lf 12148170901) (lf 1071984270166999238) (lf 3539327)) (node (lf 963870386017198214) (lf 95509714830349899516968988) (lf 1099011914909499570) (lf 136355146301546)) (node (lf 12081004712) (lf 120410953392339) (lf 3514795) (lf 12081004712)) (node (lf 11879686315) (lf 1558296054712647754) (lf 3359055) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 1071953480082833550) (lf 6241869853) (lf 3440993)) (node (lf 96767761809544) (lf 16711688375) (lf 1630362445917470762) (lf 128653330300956)) (node (lf 3959644171) (lf 126458200129735) (lf 1117027414004367540) (lf 3959644171)) (node (lf 1035927981531660455) (lf 16443416787) (lf 3227941) (lf 1035927981531660455))) (node (node (lf 7305658333200028598407) (lf 32439284441139) (lf 1135028616763703452) (lf 3539307)) (node (lf 14161240211) (lf 33539064487979) (lf 1071985919098699946) (lf 117660227125306)) (node (lf 1286173) (lf 129207314784459) (lf 14020102025498824769596) (lf 1286173)) (node (lf 15637749897) (lf 122609976631495) (lf 3309875) (lf 15637749897))) (node (node (lf 13624254603) (lf 133602945163411) (lf 56631493189671) (lf 3187075)) (node (lf 5838921751) (lf 35738222026781) (lf 63228563054643) (lf 136353804124246)) (node (lf 19193315342) (lf 183623408467982) (lf 1056833) (lf 19193315342)) (node (lf 129205167055019) (lf 8120901657) (lf 3375425) (lf 129205167055019))) (node (node (lf 3154239499) (lf 30239992635415) (lf 1071984270166769830) (lf 105563317338136)) (node (lf 10268893333) (lf 1441222253865304112) (lf 66528306159701) (lf 2064508)) (node (lf 30239724199943) (lf 133605361377491) (lf 3277079) (lf 30239724199943)) (node (lf 15906250925) (lf 122610379350227) (lf 3162451) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 35737416622121) (lf 6241820701) (lf 3309923)) (node (lf 1812127763) (lf 12953493657) (lf 131407546245347) (lf 138548935098396)) (node (lf 102814874558611) (lf 15638012103) (lf 1693423836756607080) (lf 102814874558611)) (node (lf 3288670247) (lf 16443482325) (lf 3162407) (lf 3288670247))) (node (node (lf 11342651529) (lf 63225878470707) (lf 14967062742) (lf 3285391)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 200119438647340) (lf 1523770)) (node (lf 121506840682651) (lf 119860459298954) (lf 16980541660) (lf 121506840682651)) (node (lf 58827831894059) (lf 999917878962176198) (lf 3424567) (lf 58827831894059))) (node (node (lf 11476885643) (lf 1089971177462849682) (lf 131407277777123) (lf 3416479)) (node (lf 100615582834823) (lf 33539064438813) (lf 1666395090623021106) (lf 1785946)) (node (lf 12953329821) (lf 63228026200147) (lf 3227907) (lf 12953329821)) (node (lf 1053937981860438154) (lf 119311441666201) (lf 3522881) (lf 1053937981860438154))) (node (node (lf 122887) (lf 170427993604118) (lf 197920146923560) (lf 128653061865496)) (node (lf 14563877013) (lf 2654292) (lf 68727597867061) (lf 14563877013)) (node (lf 10847144912192706764806) (lf 981902380739747986) (lf 3244315) (lf 10847144912192706764806)) (node (lf 26941189349415) (lf 122610245066955) (lf 3473751) (lf 26941189349415)))) (node (node (node (lf 11208302727) (lf 11879702701) (lf 121510733455517) (lf 3178857)) (node (lf 5570256915) (lf 16711688361) (lf 130307900334251) (lf 117659958689846)) (node (lf 120409073885339) (lf 15638012041) (lf 16712114409) (lf 120409073885339)) (node (lf 11879653543) (lf 48934106587159) (lf 3359023) (lf 11879653543))) (node (node (lf 1006739467) (lf 102816619602099) (lf 63229100089443) (lf 3506547)) (node (lf 1677910023) (lf 102816351084699) (lf 139104127393965) (lf 119859653066816)) (node (lf 8117288054694580748428) (lf 15906480331) (lf 3129472) (lf 8117288054694580748428)) (node (lf 10994736874783114616842) (lf 999917328870719638) (lf 3359035) (lf 10994736874783114616842))) (node (node (lf 11610988683) (lf 7852171315) (lf 131407143526599) (lf 3408255)) (node (lf 118209782145159) (lf 68723839311925) (lf 133605898215603) (lf 1884262)) (node (lf 160532187676712) (lf 63228026183699) (lf 3326211) (lf 160532187676712)) (node (lf 7315234859) (lf 977398781112287384) (lf 3293509) (lf 7315234859))) (node (node (lf 11745222791) (lf 12282290327) (lf 136904835670185) (lf 138548666662936)) (node (lf 1269787) (lf 14228750536) (lf 139104933028083) (lf 1269787)) (node (lf 100616656707719) (lf 6241820755) (lf 3359007) (lf 100616656707719)) (node (lf 1360113478899417102) (lf 8191345281055680184474) (lf 3391835) (lf 1360113478899417102))))) (node (node (node (node (lf 141838208024582) (lf 792729753094504590) (lf 1810525) (lf 3318163)) (node (lf 96766553849992) (lf 16711606453) (lf 59930564976683) (lf 117658213859356)) (node (lf 50031738724379) (lf 127008023060679) (lf 139104933028053) (lf 50031738724379)) (node (lf 127005338427527) (lf 7852433429) (lf 3522847) (lf 127005338427527))) (node (node (lf 11208417415) (lf 12953460905) (lf 139103053652125) (lf 3391851)) (node (lf 12013723795) (lf 1116992775226982552) (lf 1071986469458690218) (lf 136351656640566)) (node (lf 981886983818403986) (lf 7181262859) (lf 68727329366077) (lf 981886983818403986)) (node (lf 15637815465) (lf 122610110882003) (lf 3244337) (lf 15637815465))) (node (node (lf 5033385995) (lf 133602810945683) (lf 16242229475) (lf 3424633)) (node (lf 5838659603) (lf 102816283967642) (lf 16040911023) (lf 138551351017536)) (node (lf 1812127759) (lf 1062970472097464460) (lf 8658067521) (lf 1812127759)) (node (lf 129205167038635) (lf 66526426882073) (lf 3277117) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 16443154611) (lf 1071984270166999206) (lf 85772107743256)) (node (lf 1253401) (lf 1581121) (lf 133605831098546) (lf 138554169589866)) (node (lf 1368103) (lf 133605092925651) (lf 3547567) (lf 1368103)) (node (lf 11611234445) (lf 1558296054712647706) (lf 3457359) (lf 11611234445)))) (node (node (node (lf 9799024774) (lf 1071952929991475342) (lf 68725718605909) (lf 3490145)) (node (lf 1204243) (lf 12282306713) (lf 1630362445917274154) (lf 1277980)) (node (lf 6107127819) (lf 117661167575174) (lf 1135043461982617780) (lf 6107127819)) (node (lf 1035923583082487942) (lf 14832836821) (lf 3260709) (lf 1035923583082487942))) (node (node (lf 1122313) (lf 63225610018867) (lf 1135028616763637916) (lf 3195245)) (node (lf 14161436819) (lf 33539064487963) (lf 1941613) (lf 119859250413626)) (node (lf 51131384569877) (lf 120410282221707) (lf 14020102025498287898684) (lf 51131384569877)) (node (lf 1400875) (lf 122609976631447) (lf 3326259) (lf 1400875))) (node (node (lf 10403045515) (lf 133603213598867) (lf 1612345848116297798) (lf 3219847)) (node (lf 84023517546404981246148614) (lf 68723839311931) (lf 1666395641519816786) (lf 138552827412566)) (node (lf 157231907782670) (lf 1728595) (lf 3162371) (lf 157231907782670)) (node (lf 129204361715851) (lf 136903762043093) (lf 3408193) (lf 129204361715851))) (node (node (lf 122891) (lf 1396146124410372118) (lf 1071983720075411622) (lf 117657945423896)) (node (lf 10805780631) (lf 175930450911280) (lf 66528306159669) (lf 138555109113976)) (node (lf 56628540203047) (lf 120410953375891) (lf 3424537) (lf 56628540203047)) (node (lf 15906218125) (lf 122610379350219) (lf 3277139) (lf 15906218125)))) (node (node (node (lf 2617434119) (lf 1369121227842879528) (lf 8389369885) (lf 3342691)) (node (lf 3422740499) (lf 16711688373) (lf 131407546245323) (lf 1425454)) (node (lf 120407060603027) (lf 13490512009) (lf 1693423836756607064) (lf 120407060603027)) (node (lf 7046766631) (lf 14832803989) (lf 3211559) (lf 7046766631))) (node (node (lf 13490135177) (lf 63225610002451) (lf 761945) (lf 3482023)) (node (lf 954862087250813074) (lf 1414163272303001626) (lf 139104127639757) (lf 136351925076026)) (node (lf 86322065875085) (lf 128656552321162) (lf 16980476124) (lf 86322065875085)) (node (lf 58827026554891) (lf 999917878962176150) (lf 3473719) (lf 58827026554891))) (node (node (lf 13624369291) (lf 1089973376486105234) (lf 128108608643271) (lf 3539325)) (node (lf 118207768879239) (lf 68723570860077) (lf 134706483716307) (lf 136354072559706)) (node (lf 12953329817) (lf 63228026216531) (lf 3260675) (lf 12953329817)) (node (lf 1053944578930204810) (lf 136903762043033) (lf 3547567) (lf 1053944578930204810))) (node (node (lf 3154239495) (lf 1396146124410372118) (lf 136904835915977) (lf 1245208)) (node (lf 14563942553) (lf 1679561) (lf 13724918087124272185396) (lf 14563942553)) (node (lf 100617059377319) (lf 1089988771796639890) (lf 3293467) (lf 100617059377319)) (node (lf 26941189349391) (lf 122610245066907) (lf 3490135) (lf 26941189349391)))) (node (node (node (lf 13355786375) (lf 106114751783081) (lf 139103053766861) (lf 3211625)) (node (lf 10403094675) (lf 16711688345) (lf 130307900137643) (lf 119858981978166)) (node (lf 120409073868947) (lf 1044953874296258696) (lf 16712114393) (lf 120409073868947)) (node (lf 1384615) (lf 1540279456911474758) (lf 3457327) (lf 1384615))) (node (node (lf 1812062219) (lf 100617462112403) (lf 194620672491619) (lf 3309941)) (node (lf 3691192343) (lf 12550815914) (lf 130307833036972) (lf 126456722931776)) (node (lf 990879889489084564) (lf 13758980237) (lf 1958111) (lf 990879889489084564)) (node (lf 102816082665643) (lf 1777753) (lf 3391803) (lf 102816082665643))) (node (node (lf 13758472331) (lf 4094074901) (lf 131407143526567) (lf 3441023)) (node (lf 819738705199775878) (lf 68723839311917) (lf 134156727894226) (lf 136354877866086)) (node (lf 1417385) (lf 12470404365078758055954) (lf 3350935) (lf 1417385)) (node (lf 4094042157) (lf 1117012018828214424) (lf 3342661) (lf 4094042157))) (node (node (lf 95667109314694) (lf 100617327796375) (lf 136355080093864) (lf 95667980976156)) (node (lf 1946378259) (lf 1630279) (lf 136905641320661) (lf 1946378259)) (node (lf 127005875314855) (lf 7852433491) (lf 3408159) (lf 127005875314855)) (node (lf 1360113478899384334) (lf 999920078253867162) (lf 3473755) (lf 1360113478899384334))))) (node (node (node (node (lf 1138823) (lf 1071953480082866342) (lf 6241869909) (lf 3375457)) (node (lf 96767761825932) (lf 12953510057) (lf 58830516477995) (lf 119857237147676)) (node (lf 3959644179) (lf 118210990497927) (lf 139104933028021) (lf 3959644179)) (node (lf 127005875298439) (lf 14564368595) (lf 3178789) (lf 127005875298439))) (node (node (lf 13355901063) (lf 864788446912544936) (lf 1135028616763703500) (lf 3457387)) (node (lf 14161207443) (lf 1116998272785121432) (lf 1071986469458493610) (lf 138550679928886)) (node (lf 981886983818403978) (lf 58829979607051) (lf 68727329235005) (lf 981886983818403978)) (node (lf 1384585) (lf 119311441748119) (lf 3162419) (lf 1384585))) (node (node (lf 10403029131) (lf 102816619585683) (lf 16242262243) (lf 3449251)) (node (lf 3691175943) (lf 35738222026805) (lf 131407344877742) (lf 126458199326806)) (node (lf 19193348118) (lf 614415) (lf 1056889) (lf 19193348118)) (node (lf 129204227498123) (lf 8120901717) (lf 3309885) (lf 129204227498123))) (node (node (lf 918828892453707914) (lf 2007221) (lf 8781695141208057757862) (lf 100065759117336)) (node (lf 1261056275853262868) (lf 1441222253865304112) (lf 2007157) (lf 1982578)) (node (lf 30239724216359) (lf 133605361361107) (lf 3383707) (lf 30239724216359)) (node (lf 15906218155) (lf 1558296054712582170) (lf 3490127) (lf 15906218155)))) (node (node (node (lf 1105927) (lf 1450033) (lf 68725718605853) (lf 3514795)) (node (lf 1543675923) (lf 16711606441) (lf 13355929156955920744490) (lf 133051376877596)) (node (lf 6107389979) (lf 126457260597382) (lf 2039929) (lf 6107389979)) (node (lf 1035927981128999046) (lf 16443449557) (lf 3309861) (lf 1035927981128999046))) (node (node (lf 10268778631) (lf 63225878454323) (lf 1135028616360984732) (lf 3309933)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 68726792478765) (lf 126456320278586)) (node (lf 10478164998020038606868) (lf 129206375243915) (lf 139104597410012) (lf 10478164998020038606868)) (node (lf 58827026571307) (lf 118211661586583) (lf 3359031) (lf 58827026571307))) (node (node (lf 11476787339) (lf 837769598330101906) (lf 1612345848116297766) (lf 3375485)) (node (lf 100615582834835) (lf 33539064504349) (lf 1666395641519816754) (lf 126458467762266)) (node (lf 10805813401) (lf 50033618231379) (lf 3187075) (lf 10805813401)) (node (lf 129205167022219) (lf 119311441764505) (lf 3440961) (lf 129205167022219))) (node (node (lf 3154239499) (lf 170427993702438) (lf 66527500754985) (lf 119856968712216)) (node (lf 119307817394325) (lf 12953460897) (lf 68727329415221) (lf 119307817394325)) (node (lf 56628540137479) (lf 133605092909203) (lf 3490073) (lf 56628540137479)) (node (lf 1062946280693907596) (lf 122610379350171) (lf 3342675) (lf 1062946280693907596)))) (node (node (node (lf 4764917767) (lf 1369129474381414440) (lf 12839492372788973043740) (lf 3424615)) (node (lf 5570224147) (lf 16711590041) (lf 131407546245291) (lf 102266795671606)) (node (lf 102814874558603) (lf 15638143177) (lf 1693423836756508760) (lf 102814874558603)) (node (lf 3288670217) (lf 16443416725) (lf 3244331) (lf 3288670217))) (node (node (lf 900812294652502150) (lf 11289920813158069854226) (lf 193522637176920) (lf 3391859)) (node (lf 1237015) (lf 1414163272302936090) (lf 139104127639725) (lf 138550948364346)) (node (lf 121506572230797) (lf 128657491845258) (lf 139104597410012) (lf 121506572230797)) (node (lf 58827831861259) (lf 972895731106496662) (lf 3506487) (lf 58827831861259))) (node (node (lf 13624500363) (lf 1482805) (lf 131407277777063) (lf 3359103)) (node (lf 118209782161559) (lf 68723570860061) (lf 134706483716275) (lf 138553095848026)) (node (lf 105563922071704) (lf 50033618214931) (lf 3285391) (lf 105563922071704)) (node (lf 1417261) (lf 136903762026649) (lf 3178821) (lf 1417261))) (node (node (lf 385039) (lf 12282388647) (lf 136904835915945) (lf 133051108442136)) (node (lf 14563877001) (lf 1745097) (lf 13724936101522781667380) (lf 14563877001)) (node (lf 96218610196615) (lf 1089990970819895442) (lf 3490077) (lf 96218610196615)) (node (lf 26941189316623) (lf 122610245001371) (lf 3539287) (lf 26941189316623)))) (node (node (node (lf 10134610055) (lf 11879702697) (lf 121510733389981) (lf 3309929)) (node (lf 12013707411) (lf 16711491737) (lf 131407411962059) (lf 126456051843126)) (node (lf 120409073868939) (lf 1663051) (lf 16712016089) (lf 120409073868939)) (node (lf 15637749927) (lf 1540279456911474710) (lf 3522863) (lf 15637749927))) (node (node (lf 2885804043) (lf 133602945179827) (lf 194621209395299) (lf 3342709)) (node (lf 5838675991) (lf 12550815898) (lf 138554371571884) (lf 128655746220096)) (node (lf 990879889489084556) (lf 15906611405) (lf 1949918) (lf 990879889489084556)) (node (lf 96218878664843) (lf 5973401685) (lf 3506491) (lf 96218878664843))) (node (node (lf 95118293049483) (lf 7852236853) (lf 127008828350631) (lf 3473791)) (node (lf 963853893275631750) (lf 68723839311901) (lf 134156727894194) (lf 138553901154406)) (node (lf 1482921) (lf 12470512451469814947858) (lf 3449251) (lf 1482921)) (node (lf 7315267629) (lf 1794139) (lf 3211591) (lf 7315267629))) (node (node (lf 10805698701) (lf 100617260679318) (lf 128108541313192) (lf 100066027552796)) (node (lf 1946378251) (lf 6912925767) (lf 136905641320629) (lf 1946378251)) (node (lf 127004935774343) (lf 5704933397) (lf 3440927) (lf 127004935774343)) (node (lf 1360112928808026126) (lf 999920078253801626) (lf 3490139) (lf 1360112928808026126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ea377c36b0765 0x1bce2e586f18cb2 0x172a37ac1e50689 0xf2c33a46f78cb2) (w 0x51a37dc6e90df3 0x15942e946fd821e 0xbb42b185d08ba7 0x3ec15f46ff8b06)) (q (w 0x1c0e32386448e03 0x159432447058b9e 0x118a324c5850a2a 0xf4c17d47078882) (w 0x1c2e32c859a8e13 0x191632286470c15 0x14ea386c6f10c0d 0x195a387c5670cae))) (q (q (w 0x14ec30387118cb2 0x16ee32c85ba8e27 0x56c2ed86050b1d 0x158430c471585e6) (w 0x9fa38cc4510e2f 0x1c44321471b833a 0x120238ec53b0e23 0xd1417d471f833e)) (q (w 0x16162b28584868b 0xb02390c1cb0419 0x5240fd80fb035a 0x159e2b3857b0b36) (w 0x1a322bdc2490579 0x14ea2cdc6d30816 0x160c2b187238cc2 0x167431a85808e4b)))) (q (q (q (w 0x1ca6165868c8e4f 0x522395c0d50771 0x6cc0fd472d821e 0x1cc6126800c8e5f) (w 0x8dc2c3864b0b4d 0xb3417345a782b6 0x1cce133850c85cf 0x1cd629f84610771)) (q (w 0x160439bc7010291 0x52a39cc59d0ac2 0x984127473b817a 0x1cfe0f385308e7b) (w 0xacc3a0c5bb0b95 0x1d0e2a182cd05d2 0x13823a2c18308c9 0xa4c0b1474789f6))) (q (q (w 0x1836307860c8e93 0x18d42f2474b8ba2 0x179e30785e68bcb 0x17322afc55f0b65) (w 0x17e22d9c6510ca6 0x1d3630385f98cb2 0x15f42dec6530b79 0x197632e853a8e9f)) (q (w 0x1d4629a81eb05e1 0x1c223a4c2990e91 0x60c1034709879e 0x1d562b0859c8ea7) (w 0x496093800b0249 0xad2093c6590b5d 0x158c2db45af8452 0x1d662c182730eaf))))) (q (q (q (q (w 0x15fc2f8c6470be1 0x15fa3aec3a10eb7 0x1d5c13a475f8abe 0x18d432f47618b06) (w 0x7f43b1c53b0b3a 0x167e2b2859e8ecb 0xbc23b3c1bf0411 0x60c13f47698432)) (q (w 0x1db620e82fa8ed7 0x1dbe34d83c10d49 0x160a3b8c6530ca1 0x155c2d445638ac6) (w 0xbca2abc58d0472 0xa640b145a98bae 0x56c2ae85908ee7 0x1646026820c8abb))) (q (q (w 0xaf40548277001a 0xaf23bac1bd0582 0x1de615f877780a6 0x129a3bdc1cb040d) (w 0x13ec26f477d8396 0x1e0622084a48eff 0x178a3c1c1830415 0x194c2fd45e38cb2)) (q (w 0x15142a086c28f0b 0x1e2627d85208f0f 0x1b0a3c5c5e50b01 0x1a923c6c54b0a8e) (w 0x16040a5478f8a8e 0x52a2cec59d0ac2 0x60c10647918eba 0xb3416586928f27)))) (q (q (q (w 0xbac37b86568f2b 0x1bde16f86578a76 0xb0237fc6ff0295 0x164629e81c90b22) (w 0x1b723cbc41f0275 0x72410447998a8e 0x1abc08086888f37 0x198630786608f3b)) (q (w 0x1c940a545838b06 0x1e862a386e88f3f 0x188a3d1c23b0579 0x6cc15b46238cb2) (w 0x584152465985ae 0x191c31c47a582ba 0x62e0ce818a8c73 0x16ce29585b305d1))) (q (q (w 0x1e9e34e816d0d9d 0xba23d4c261057d 0x1d0415a47ab8b96 0x192c2a6474185d2) (w 0x56c00285870f5b 0x6be0d781b50f5f 0x14520dac4eb0a29 0x194c31b47b18796)) (q (w 0x1ece0d981fe8c6f 0x15362a7854d0009 0x17022a7c1e303a9 0x13a429545658aca) (w 0x1ed60b684508b83 0x16d23dbc4150a51 0x15425545618ac2 0x14425547b980a6)))))) (q (q (q (q (q (w 0x139c29947bb809e 0x106620c876c8f7b 0xdb4201476d87f2 0xe3c28547bf823a) (w 0x1f0e13285328f83 0x1ef23e2c3f10581 0x18d431347c7880a 0x15862b086188f93)) (q (w 0xaca30cc6530c49 0x5b413746258aca 0x1f361c985348f97 0x175c2f5c64b0bd5) (w 0x1f461b584028f9f 0x1a0a30bc6470c2d 0xa41dd47d385ae 0xe3417d47d5804a))) (q (q (w 0xe3c18c82fa8faf 0x1f6e114827e8fb3 0x14523eec15d054d 0x10ec35f47df878a) (w 0x98415047e18d7a 0x14840d4847e8fc7 0x6360ce818c88ff 0x1eb42eb47e584fe)) (q (w 0x110a2ebc2f3000a 0x1eba3d6c4c50986 0xa92118c22b0462 0x9fa3f3c2f10342) (w 0x92416247e98492 0x1fb61c7852e8fd7 0x1fbe2a1854b0d89 0x10ae21582f90859)))) (q (q (q (w 0xed2216c249057d 0xcac1ff47f186d6 0x1c2439547f3883a 0x1fd61c984dc8e57) (w 0x11ee23d83d10a41 0xed23fbc1a90a41 0x56a3fcc3bb0622 0xd0404245578aae)) (q (w 0x1e0626087808ff7 0x1ff60a3870d086d 0x1ffe1fc80fb080a 0x2006201833907f9) (w 0x1392401c0bf028d 0x194c2be48058492 0x14ec3888514900f 0x10da404c4e90e23))) (q (q (w 0x1e1432d480b8e26 0x203e29d83e3101b 0x175a408c5430812 0x110426e48138646) (w 0x1d3e3a782b6902b 0xff41fc80550669 0x9c43af814a902f 0x151416f82e89033)) (q (w 0x99426c850a9037 0x124415884d2903b 0x7418a8036903f 0x17ea411c1a71043) (w 0xf9c37e85fb900e 0xd3c2eb4807821e 0x40c1f3434f86ae 0x18d42fe43578642))))) (q (q (q (q (w 0x12441f186278c4e 0x4040a346358642 0x21c00c8036904b 0x10241f340198116) (w 0xf943a68436904f 0x14ec2c181488e9b 0x12d4251458380ee 0x20ae12484de9053)) (q (w 0x1d5e13887570be9 0x9c2416c725028d 0x20be0a3875f8ebe 0x1d76065875d028d) (w 0xbca418c1cf0fd5 0xf2c21b45dd8bba 0x20d6202880a9067 0x194c32dc65b0a75))) (q (q (w 0x19842fa48378ca2 0xbfc330c3a10a76 0x20ee39286fc9073 0x19443298609086d) (w 0x194620a880a8c13 0xaf2329c8370a51 0x183c2fa483d8936 0x20fe0e787308beb)) (q (w 0xae4420c5650cc5 0x174c40d48438a76 0x17542dc48458c22 0x14ec13886630b73) (w 0xecc01383b4908f 0x212418783b29093 0x197e32f853a9097 0x145a426c0cb028d)))) (q (q (q (w 0x181431e471d8e3a 0x213e17984f70bb6 0x1192428c4c10a7d 0x215623b8853833a) (w 0xbca42bc17d08c9 0x32c13845d98bb2 0x1194014830c90b3 0x1c7c236485b88c6)) (q (w 0xcbc254471f88c6 0x217627d852e865f 0xeda42fc10f0571 0xbc041486185fa) (w 0x219608783e690c7 0x14322edc5db05e5 0x219e26e84e504ca 0x1134228819508e5))) (q (q (w 0x21a627d8530832b 0x21ae20485431015 0xbca436c26109c1 0x183c2ff42f38f9e) (w 0x1f3e1c683f88bff 0x202a420c8410a75 0x211421b486f877a 0x128c02b8332908b)) (q (w 0x210415a4871894a 0x14ec40683e490e7 0x1f4621887d0901b 0x1bda3d8c5470f61) (w 0x156400246f78a8a 0x156e2ad80048ab3 0x122a8c5510009 0x155400245538aa6))))))) (q (q (q (q (q (q (w 0x15562c3815a800b 0x56a2c3c58902b5 0x16340ad45898b16 0x56e2c7815a8b17) (w 0x15b229dc6630a75 0x183c2b7456d8c8e 0x15de30785768adf 0x15e22b8c5d50ae1)) (q (w 0x192c2c945798baa 0x163e326862c8b1b 0x161a2a8c64d0aa1 0x19042a945878c9a) (w 0x162632085888aa7 0x122c9c6410bb1 0x18cc2c540058c66 0x15d630285748b17))) (q (q (w 0x176a2acc6050ab1 0x17242d645d58c0a 0x156e2e4855a8b5b 0xb9a2e4c38b1039) (w 0x5141a542e78a8a 0x17c42f283e90746 0x196c32e865f0f0a 0x3418483728bb3)) (q (w 0x9e439e45db815a 0x183e011830e8c0b 0x18b6087832107d1 0x203a319c7850cb5) (w 0x2b426f46418642 0x11bc38a464786e6 0x193641b852a8c97 0x48a331c05303a5)))) (q (q (q (w 0x2ac15f480f80a6 0x21d638785ca903b 0x196c3c2870107c9 0x21e62fd814890ef) (w 0xad243dc5590b55 0xe7243ec2cb0202 0xe243fa487f85fe 0x137c1c584e48feb)) (q (w 0xd2c3c581489103 0xecc22d853e9107 0x324062855a910b 0xb742ae48878296) (w 0x222e18085d69113 0xd5a319c63306ad 0x103c319488d881e 0x223e28684e08c67))) (q (q (w 0x17ba448c87505d9 0xd3427048938ab6 0x1fa40be82a6912b 0x22660348148912f) (w 0xeea44dc36f0775 0xd6c409489d8612 0x228605e882c913f 0xba2451c8751035)) (q (w 0x17941a5487590ea 0x229e119882e914b 0x22a625581e7097d 0xe7a455c0b70771) (w 0x8400648ad8182 0x22c627384cc915f 0x11c2459c5d50c3d 0x14ca45ac5870c3a))))) (q (q (q (q (w 0x3ec42648b78a0a 0x22ee1a683b49173 0x22f6081840f07c9 0xc0a45fc0230775) (w 0x140429943038bbe 0x2306179835e8bbf 0x230e211842505f5 0xfa23f6c38d0fd9)) (q (w 0xeac38f48c5821e 0x23261a683b2918f 0xee41d980a706ed 0x12c60f084b09197) (w 0x156a466c5290a56 0xc1423148cf80e6 0x1c1e260870691a3 0x1304469c4410945))) (q (q (w 0x14041b284dc91ab 0x23663de871091af 0xd8246dc50309bd 0x23761ce83a1012e) (w 0xbc246fc33b0669 0x180c20b48e182a6 0xcf404144178b26 0x238e1a381488c07)) (q (w 0x14fa44ec0db1139 0x18bc46648e58862 0x1b42ad462f8baa 0x11b41898464919b) (w 0x14cc26c82be91cf 0x23ae1a483a091d3 0x10da476c11b057d 0xce443848ef882a)))) (q (q (q (w 0x14c2478c44111a6 0xc241dc48f389ae 0x23de114827091eb 0x195a47cc1170581) (w 0x2b440e48fb859a 0xafc0f18662903b 0x128c0e284be91fb 0x71416048ff8956)) (q (w 0x240e05b88ba9203 0x2416114834d09a1 0xffa483c31f07fd 0x106c17d4909866a) (w 0xc1c1dc441b883e 0x118c01481889217 0x98412a490d88ca 0xf441dc490f84fe))) (q (q (w 0x3141d14911860a 0xf3417d491386b2 0x11d4468491587a2 0x245e06d88f491a3) (w 0x216e231831110b5 0xbea48cc5d305d9 0x14d21ebc3d907ae 0x12d417d491b896e)) (q (w 0x247e08a83fc923b 0x940ce827b0311 0x248618283b908d2 0x14ca414c32b1051) (w 0x12d429a49238a0e 0xb040548252924b 0x1332494c2bd124f 0x10ec495c65d0c72)))))) (q (q (q (q (q (w 0x24be123827e925b 0xafa498c34d076d 0x3ec41649338476 0x227e1a9889e926b) (w 0xaf249bc51d09bd 0x24ee1248939838a 0xfe249ec0bd028d 0x217249fc33f0676)) (q (w 0x24fc48a4941883a 0x13824a1c36b0862 0x25024a2c4ff0486 0xba24a0c9151286) (w 0x184040494385b6 0x191e32384dc928f 0x14fa4a4c14507c9 0x3ec0a4494b898e))) (q (q (w 0x8542c385a2929b 0x168e25b8530842b 0xbea456c3c31159 0x106c1ff48b7916e) (w 0x25462e48536929f 0x10a2322c645086d 0x5a4227495385ee 0x32c0a5495588de)) (q (w 0x175431e84f492af 0xbc4111874892b3 0x25762c286fc92b7 0x257e12f838112b1) (w 0x25861b780d90769 0x258e1b284fd09b9 0x257e296895f0a51 0x13824b2c24d0589)))) (q (q (q (w 0xdc448f4245848a 0x118c18b871e923f 0x25a617c84bc92cf 0x20624b5c731057d) (w 0x140c299496d817a 0x223643c888c92df 0x21e6081887906ad 0x3724b8c5b904e5)) (q (w 0x7ac2984973804a 0x25de08283e492eb 0x324bcc4410e3d 0xb02053c025014e) (w 0x1054422497b8392 0x25f61e5886a908b 0x1a924bfc4410955 0xf1c38a49818796))) (q (q (w 0x41c085855a9307 0x8441098554930b 0x4240868558930f 0x262e16382e89313) (w 0x2636108821302b5 0x13724c7c11b0581 0x82a4c8c38f070e 0x72c160499380f6)) (q (w 0x82c2a7820c932b 0x1e4605f87908a9f 0xaf24cbc17908c9 0xcec19949998486) (w 0x2676255899b894a 0xafa4cfc22305e1 0x152c39149a1849a 0x4fc04e81429347))))) (q (q (q (q (w 0x6ac18d8018813b 0x7ac29a41ab8116 0x234c22088a88637 0x90c27f84de9153) (w 0x26960bc820691a7 0x269e16080a90579 0x52232cc1050cb1 0x10641fe49a98206)) (q (w 0x26b613282529357 0x29e1d980a70771 0x7ea2b0c56108a1 0xe341fe49af8b3e) (w 0x29400649b185f6 0x1374132824e9367 0xc4418749b589ca 0x26e61dd83b5136f))) (q (q (w 0x13924ddc36b09c9 0x26f61b584dd04ca 0xdac4de824f09c9 0x26c640089b0937f) (w 0x118c236819f0311 0x10a24e1c3051383 0x27162998531067e 0x13424e3c23309a1)) (q (w 0x167c0fc49c98c6e 0x2736119826e9397 0x273e18b83130771 0xeec1da8023136d) (w 0x84011846c936f 0xed418289b093a3 0xf741da49b18776 0x27561c4837493a7)))) (q (q (q (w 0xb4611582d10565 0x1f6a4ebc4bb0a69 0x10ec26747db82ca 0x276e27d882a93b3) (w 0x14fa25ac4b50a61 0x14ca24ac49507e6 0xfac29947c58f8a 0x14c43e284970a7e)) (q (w 0x12d448a86470e7a 0x13ec26f84dd015a 0x168c0b144b59322 0x12d43fb82610f8b) (w 0x12aa25ac4fb09be 0x7fa4eec4a50676 0x2f43cf459d8b3a 0x1d8e3b181fe93bf))) (q (q (w 0x1d924f0c0770f3d 0x32c1cf476582da 0x12e40e284a893c7 0xcac1ed829f02c6) (w 0xbec1edc26105ea 0xaa4f2c0ad0e7a 0x17941a5806901c2 0xef417f839d0be6)) (q (w 0x1d5c45645f38d92 0x1b1c34f86710182 0x130c0c585f30eaf 0xfcc198853f001a) (w 0x2b41a68229063e 0x17ce3e586948317 0xe742fb85b90d46 0x1d5c36483bd05fe)))))))) (q (q (q (q (q (q (q (w 0xc640c588ff0986 0xf6c4f2831107b2 0xd3411484b506d6 0x1374056873d1322) (w 0x150c32e418b89be 0x1b6c2f9855f0dd6 0xe9429f84c30d46 0x8a425a818b0c8e)) (q (w 0x62e4c884df09ba 0xf6635981010d19 0x1b244f1875b1099 0x98c0a086a307b2) (w 0x12e423b81630486 0x2354454885b0686 0x191c1f983f507d6 0x12d442884c1074a))) (q (q (w 0xef426f84dd069a 0x2f437f43db9322 0x62e1ed818a87e7 0xf6e16080550665) (w 0x277417d83670956 0x1fdc1308163038a 0x62c26f80ad0e7a 0x32c40c436789ba)) (q (w 0x137424a864687eb 0x12541b583da892b 0x12ac252836705ee 0x58c39e81c513ba) (w 0x2b40c587f704c2 0x1a8a1b3c4df09ba 0x2dc34a80771032 0x273c261822907b7)))) (q (q (q (w 0x148426f84c108fe 0x62e1b3853d0316 0x125636d82ff0695 0x1dc36483f50d45) (w 0xd9c261818b0d2a 0x14ea0c5c4df0452 0x15642cc43678c4a 0x8640b145f38372)) (q (w 0x13140c74625843a 0x205a37fc209040a 0x13445747578a7a 0x269c3adc209040e) (w 0x216e0de88198582 0x22b61f8838906ed 0x22be29883930a15 0x34c13f48d58a6a))) (q (q (w 0x220439940d38302 0x191428a48ff89be 0x98413b82a28c8b 0x239c18649e3833a) (w 0x279e220846c93cb 0x94a4f4c44108c9 0x67410349eb89f6 0x22bc48d49ed8342)) (q (w 0xe241b948af896e 0x1f363e6850a93df 0x14c44f8c33f0979 0x7042a749f38a66) (w 0x12dc25249f5841a 0x27e626181c113ef 0xaf24fdc1bd0581 0x1f3428449fd84c2))))) (q (q (q (q (w 0x102420586928a13 0x27fe3d684de8f9b 0x280634883cb0cc9 0x280e36a83cb0cdd) (w 0x26e2502c40b0d01 0x200419a4a0786de 0x22942fe4a098806 0x9fa2fec3e305fa)) (q (w 0xa6c0b148a58302 0x2672506c2951417 0x13042354a0f8986 0x284e12982be9423) (w 0xbd417c837713a5 0x284e3d48a1293a7 0x1f3434384150dad 0x285e1c68532942b))) (q (q (w 0x27c250cc43b0d3d 0x27c629985310396 0x1c82507c1cb141d 0x72c25547218986) (w 0x225627388949437 0x138250ec1cb13d9 0x27ca50fc9a10156 0xfc44f74a2184ce)) (q (w 0xed442480dc9447 0x289e0bb8992944b 0x82a514c07b0409 0xffa515c01f004a) (w 0x81a516c3310232 0x28be29e81e703d6 0x28c6105804f03a9 0x6840ce815d13da)))) (q (q (q (w 0x28d601a80f89467 0x14c251bc0550241 0x152c4054a398a0e 0x28f619083e69477) (w 0xc3a51fc11b07f9 0x29061bb88cb0012 0x290e18b83110e0d 0x19a4d8c4311361)) (q (w 0x22404281530092 0x1bb2522c2f5062a 0x197a523c5430a8e 0x19e238cc43b0e32) (w 0x19b2524c3c10786 0x2b412a4a4b8796 0x1392526c26509b2 0x292c3654a4f869a))) (q (q (w 0x13143c94a499492 0xecc189884a8f27 0x13e02782069497 0x82a528c4c30a7d) (w 0x67c105404f809e 0x5e40b14a53834a 0x131429f4a558886 0x1774035855a94af)) (q (w 0x22b605588ac94b3 0x1df2377c4310ddd 0x15042e0477d8986 0x269626289a48b83) (w 0x250a452c0db1149 0x5844574a5b8a82 0x297e2a582e894bb 0x20223abc4c30ead)))))) (q (q (q (q (q (w 0x15142d948098a82 0x250e2a289428b67 0x386070800901c5 0x2492071c24d143d) (w 0x13044544a1f883a 0x23c626088f09153 0x23ea4bcc4c112f1 0xb2c32b48fb8a8a)) (q (w 0x298e0f384bc94c3 0x2996440850d09bd 0x243a45fc01f117d 0x240904a678302) (w 0xb7c2d94121800e 0x29a620283fc8b67 0x752535c43b089d 0x29b6103804f03ce))) (q (q (w 0x29be03481650415 0x1d6a538c30f0771 0x239c2404a7380a6 0x6040064a7588ca) (w 0x12944ee84be94ef 0x29ee10e816294f3 0x12424f2c9e508d9 0xe2c1da4a7d8642)) (q (w 0x2a06051812294ff 0xaf2541c113057d 0x28c15f4a8584ee 0x198e33182be950f) (w 0x23fa544c1610f46 0x189c2484a8b8492 0x2a360f382bc8c4f 0x134547ca850409)))) (q (q (q (w 0x2a4e0d682bc9523 0x1b9a54ac23b02c5 0x171254bc6eb09d2 0x15409145c58b16) (w 0x206254cc9a70582 0x139254dc1cb0986 0xdac26e4a9d8156 0x2a861b58848953f)) (q (w 0x2a8e07f80fd0ab5 0xffa552c0bb0ab5 0x17d41d14aa78236 0x2aae0b08a209553) (w 0x17262e488ad0a65 0xed41dd83110fad 0x7142bd8a5c8faf 0x99c5318530955b))) (q (q (w 0x6a424082a505ea 0x2ac61f88372955f 0x27cc46a89690a15 0x1eb4184846a92d3) (w 0x130c2554ab38886 0x25a40f588d4956b 0x29e40f584a4956f 0x2aee18f84029573)) (q (w 0x1702534c34d14d1 0x14aa2a0c541106e 0x1d6a2e0c3e5112a 0x8cc1384837823a) (w 0x27f44f68162912b 0x2af6147816293db 0x125c0e94abf850a 0xd2a24bc1e7098a))))) (q (q (q (q (w 0x1f42560c7230bce 0x269a3e8c05300ae 0xa1c0b14ac3837a 0x2b1e0808686958b) (w 0x2b1a564c1490e5a 0xc844034ac7821e 0x11cc1be88b2900f 0x113c26984cf0332)) (q (w 0x1d5421d81b303f2 0x16c431b85b50e2e 0x7e60b6823304de 0x113e06580bd0cd9) (w 0x19a42a383cb1015 0x16d6081868088e7 0x113c33380bf0d35 0x5b405e8670889f))) (q (q (w 0x22ce0b689cc8cdb 0x1236256831f0919 0xff24e5c9cb0a75 0xdac565c8010fae) (w 0x1dc1a54acd8862 0x9ca568c2ff159f 0x40449e4ad38196 0x2b5e0cd820c95ab)) (q (w 0x27da56cc24311b5 0x10c0dd49f7838a 0x12fa56dc2b3056a 0x1dc0a54add8686) (w 0x2b862fd88bc95bf 0x4f409c8063084d 0x2b96392884c95c7 0x1562573c0770291)))) (q (q (q (w 0xd544e34ae980d6 0x13d42d6863e938f 0x89a27ac25b046e 0x2c1274aeb8342) (w 0x20c0d1822695db 0x88417841a3810e 0xaf413b8206844f 0x2bc60e1857a95df)) (q (w 0xed2579c24909c1 0x5843ee4af5814a 0x2bde0c18a2e8fbb 0x222257cc4110ba9) (w 0x1ec398488985b6 0x2bf6027820b15f7 0x12aa57fc4110bb9 0x90415f4b018662))) (q (q (w 0x5c600a81709607 0xaf2582c0950471 0x7341044b078392 0x1e6a585c7bb1613) (w 0x1f24245479b80f2 0x2c3e4e889e4961b 0x1a12588c55b15fd 0x8a43a14b13882a)) (q (w 0x210642082b68e87 0x21d258ac10b0a99 0x1e7a58bc2cd0a8a 0x66c0c74b19816e) (w 0x14b424283e69637 0x1dc43c285c0890b 0x17060a882f08a5b 0x269258ec0690415))))))) (q (q (q (q (q (q (w 0x31c2a64b1f9462 0x23c00985d69643 0x51c295803b070a 0x193c098812f0292) (w 0x16fc2dd85770ac6 0xb5c0808415056a 0x884470403b8a86 0x4c62a48890811f)) (q (w 0xd5a1c2c54b14c1 0x1bc40a445778bf6 0x172c378893c8b77 0x20b415688468b7f) (w 0x2986205897691c3 0x14ca27cc37d09f1 0x8cc4394b2389f6 0x2c9e1078890964b))) (q (q (w 0x2b52594c29f02c5 0x31c0a54b2b8ac6 0x7fc0a28274965b 0x2c560838b14965f) (w 0xb540b581670aaa 0x210c15982d1165e 0x14ec2b285b90b3e 0xb460618b208567)) (q (w 0xd9a16ac4090a55 0x152c43a43678366 0x133c27c84d29643 0x2cc620c853289f3) (w 0x93a574c07115d1 0x1c940a64b33815a 0x28442238468829b 0x1c9e39381fa966b)))) (q (q (q (w 0x14b6204810f0a59 0x14b259bc44113c9 0x2192296c10f0b5e 0x99c29845af8642) (w 0x2cee21d84d29673 0x12ce15584b30915 0x27ca59ec0cf0019 0x215a59fc1610a0e)) (q (w 0x8fc46d48578352 0x145c1c084f69683 0x186424843818a26 0x2d0e21d84f78cb6) (w 0x5243cf80151629 0x1c8c2b1807703fe 0x160a5a2c65f0eaa 0x1dc3964b47821e))) (q (q (w 0x1a3c27486929693 0x2d3617486c49697 0x1b5211cc87b0471 0x10ca43dc6ed0812) (w 0x72447c4b4f8732 0xba4293843691f3 0x172c3038b518a2a 0x2d4e2bf86f10e06)) (q (w 0x18342e5864316a1 0x2b4a5a8c5b7024e 0xafa537c95714de 0x1bc445c4b55952a) (w 0xbb415185cb0f52 0x2bba5abc20f0342 0x7940a04aef837a 0x15cc0884b598582))))) (q (q (q (q (w 0x26443585538aa6 0x52c0a3816b00d6 0x2d444228ad304e2 0xf0435180cb16a6) (w 0x15ce03b895682d7 0x2632569c0fb0b05 0x79c1604b5b8ab2 0x2b9e2c28ae696bb)) (q (w 0x29ba5afc4370c22 0x5ac33f867d16ae 0x21145a98b510552 0x2024347416b8782) (w 0x19f642282bf0492 0x10e40d68041091d 0x23fc2bd868b0ab2 0x2d2c49d815b0492))) (q (q (w 0x145c28a85250332 0x1c0c17482ed14b6 0x181c30585d30c46 0x2c42247c1d70c22) (w 0x314247843700da 0x3ec0a381490192 0xa3414181630cfa 0x1fbc4228b5302d6)) (q (w 0x1944341416b8782 0x1bac1e087ef02d6 0x1bb4451869082d7 0x53c0b586c3091f) (w 0x1bcc0a445258fde 0x1a3e2b189a28cfb 0x5940fb820b0d29 0x8e20fbc20f00d2)))) (q (q (q (w 0x7dc59742398132 0x167c065882d0f3e 0x1a52379c53b0b72 0x26bc29d4a6f93c2) (w 0x32c3af884c935f 0xb862e282e08ebf 0x21225cc4b9094d 0x160c34a45c5806a)) (q (w 0x19fc16f8b209623 0x6f45884ae595ca 0x3ec3f78ae49697 0x1fbc49a4ae5829e) (w 0x2b9657286a70196 0x1a525a5cb4b0579 0x154a5a8c07713f6 0x1a525a9c06d00e6))) (q (q (w 0xb044fd81ad0de6 0x49c2e582ed02c6 0x1bce11480cb04e2 0x1bcc451c8a30cfd) (w 0x1fbc14b829f057e 0x1bce572814f0a4a 0x32c15f8229108d 0x2b9437986a70fde)) (q (w 0x12e2379c5250522 0xefc2eb44b9838a 0x3fc07e807315cb 0x1054416879f1016) (w 0x53c06586c50d06 0xa4437987ef0d32 0x32c4f045258a4a 0x1ff608187fc8de7)))))) (q (q (q (q (q (w 0x11aa292c1550a49 0x1dc34a4b5788ee 0x2d8e09982be96c3 0x19325b2c3ef057d) (w 0x86c104464d8812 0xfd25b4c1bd16cf 0x2fc56f43f580ee 0x2db6391856316d7)) (q (w 0x2dbe10f81750415 0xf925b8c2971651 0x24321cdc5ff0736 0xb442d44b738336) (w 0xf944d4837900d6 0x14ec40587850b0a 0x40c205882d0cb6 0xde40388a5896eb))) (q (q (w 0x16141f289a906b6 0x196c29d880b0f0a 0x15a21adc1030816 0x1a422b4c0cd0aa2) (w 0xa0c0b14a5996ea 0x20b25bcc28d16ef 0xe6e40587230736 0xb023fec40b0ff9)) (q (w 0x2dc40f3853307de 0x79c4934b7b89f6 0x74c4d3492782c2 0x27cc28382530016) (w 0x14f42928b7b124e 0x141c25b8b708a0f 0x14f429283990866 0x78c0f285c48a0f)))) (q (q (q (w 0x2dc429a82c10832 0x24005811d00fa 0x141c51c886904a6 0x14f429283990866) (w 0x171633182bc8a0f 0x2ca2331c6f30d45 0x10cc15f83ef1246 0x14f42928a8d0732)) (q (w 0x2d9429a49278a0e 0x10cc283892716cb 0x141e29e85250732 0x2132493c54b0d81) (w 0x1ef41e086a30c92 0x1a8a324c0fb07de 0xfd615f822907ea 0x202a324c6e90c92))) (q (q (w 0x1a523dec7110f8e 0x141c3c68b4f0c92 0x237a283c53d0a4a 0x52224ec057093a) (w 0x3ec03b86498d1e 0x141e14885068f8f 0x58c1248b5d11a9 0x237e1468283057e)) (q (w 0x1ef25a7c0b713c1 0x1e343748b5d8782 0x141e29e85250a0e 0x2a6412984d70955) (w 0x149629e82bd134e 0xb7e34682df0dd5 0x2df62e58b7b85d2 0x1a622ddc0fb0b76))))) (q (q (q (q (w 0x2dd635d868316ea 0x1b4a2ddc0770b76 0x5245bfc68d0206 0x16ec5a88b7d0de2) (w 0x1b0434a86c90862 0x16ee283814f0fde 0x2dc25a8c30f076d 0x17544c645bb8b76)) (q (w 0x3fc06385d696fb 0x1bc40a4814b01fa 0x206c42285cb078e 0x1b2c342807701fb) (w 0x3fe35c869b0d9a 0x3f636a80fd0d0d 0x21ac16d83c716f9 0x3f452c889110ea))) (q (q (w 0x260a07ec8a300ee 0x84410982d985b2 0x181c1768b4d086e 0x1a4c4d486f10b96) (w 0x1dc07e86ed0dae 0x3fc2188a1516ea 0x141c2dd814f0fde 0x159c2e540fd8d2a)) (q (w 0x714292853081ff 0x102c2bb4525896e 0x1b4c37080770292 0x21e22b3c68d16fe) (w 0x14942b345778816 0x149614b843116e2 0x1a34369835b0dcd 0x53c29286c886b7)))) (q (q (q (w 0x3fe07f82ec8a4b 0x10da2ddc4130bb9 0x84c16cc2e905b2 0x3fc2e586070422) (w 0x1ba40a4840b0de2 0x1dc3468b7f0da6 0x1e345ba86950862 0x149436486950862)) (q (w 0x141c34a80fd029e 0x141e28386c881fb 0x7fa07ec29101f9 0xb042ad81ad002a) (w 0x177407d8093021a 0x167c2c283c70292 0x1dc29d880b0f3e 0x10c436945258da6))) (q (q (w 0x156c00b8ac08d0b 0x24c08683e10bba 0x14ec3cf85850292 0x1dc2928685080e) (w 0x1e3434a86e90862 0xe6a07ec50701fa 0x404324439b821e 0x1bcc33f807707c3)) (q (w 0x53c283c6950d66 0x149607e86c90a96 0x1b02324c8e110e9 0xefc2ee45258a4a) (w 0x14961488524877f 0x26ba34dc1b31081 0x1b2e3478149055e 0x1e541658b5d0d21))))))))) (q (q (q (q (q (q (q (q (w 0x1eae37887aa8de7 0x1acc0a786f310e9 0x152c29280fd0d92 0xabc0fd45258d82) (w 0x1dc3478ac88de7 0x3f434a86b30862 0x3f6360814f0a4a 0x522292c1090bad)) (q (w 0xb6c2c2898d1312 0x152c43a853b1122 0x228e0e182c08d1f 0x48a470c061027d) (w 0x4e24c1c0070012 0x1b224d7c2c103ca 0x10cc08d869507ea 0x78c078808a87eb))) (q (q (w 0x58c1608061135e 0x46c1fa8933051a 0x1a521fac43301fa 0x152c33147c78f8e) (w 0xa44331c6c90d2a 0x14f40b5848e94b3 0x237c1fa8a590a96 0x1b243318a590f8e)) (q (w 0x1c004812882d7 0x123e087869687eb 0x109446183d71469 0x198e03080b1013a) (w 0x28d63758b170d65 0x23845944a5982d6 0x296421082970f8e 0x275a3e3c0fd0866)))) (q (q (q (w 0x152c28348e1884a 0xa443e3816b0d92 0x7d60fa88408a0f 0x1b2a3e3c54b13c1) (w 0xe0c20b46cb8a96 0x2ca64058a598e22 0x152c16582cd0782 0x1acc3748b2107be)) (q (w 0x5ac36485070866 0x3fe2a580fe82d7 0x5aa283c69500ee 0x545ad4b4d8d0a) (w 0x42416081ad03fe 0xb6c0a480fb021a 0x1e7c59085630b3e 0x1dc2a589a30a76))) (q (q (w 0x1cfc33189ea96b7 0x2dfc14b829f02c6 0x10c416082bf0dd6 0x158c0a480fb016e) (w 0x1dc2a589a30f3e 0x141c5a68b5b0d2a 0xa4434a80fd02d6 0x1a3c17040fd8dd2)) (q (w 0x1dc2a5851304be 0x11c4168861a85c3 0x6b40ff816d05c2 0x52407d810d0582) (w 0x158c2cf86431352 0x268c29d870f018e 0x1dc154854b0f8e 0x198e1848a1085c3))))) (q (q (q (q (w 0x141c108821305c1 0x1a8c07e8695169a 0xb6c2c542e19642 0x33446f856b0dae) (w 0xb040d681ff002a 0x167c0a480fb0126 0x278410882130ac6 0x39407f89a30a76)) (q (w 0x143c13480770a96 0x7fc00a8568819b 0x43408482c1035a 0x158c2cf814901f6) (w 0x3944d1853b13c2 0x33413480770a96 0x2c8434a83990862 0x3360b580fd05c2))) (q (q (w 0x268c2b18b490d65 0x5241578b4481fb 0x268c3658563130e 0x2c8416380770a96) (w 0x33407e84310d5a 0x2a0a066c69502d6 0x262c2aa40fd848e 0xccc25340ff962a)) (q (w 0x14f447081c5096e 0x6a4429416b8862 0x158c39642af8a7a 0x141e2c28b4885c3) (w 0x26722a5c53d161d 0xd04041456b8a7a 0x1a3e49d8b788b17 0x1b2e1f3889f07c9)))) (q (q (q (w 0x1cf23e3c4210a69 0x214e26e84df015a 0x227e26e8b3309bd 0x1b0246fc8f30579) (w 0x8a413a40cd819a 0x20fc4ee48f3857a 0xd461a885d6907f 0x1a0a42fc1b310bd)) (q (w 0x2dc537499d8816 0x277620583569347 0x189e0d9862710c9 0xfa24f5ca9303fd) (w 0x14d2193c10d064e 0x78c0b14a838852 0x2c3e4a682c09527 0x1baa5a2c1010291))) (q (q (w 0x1dc5644b4d8a86 0x88c0b14b5b8d5a 0x2dd61b783b696bb 0x3325bec29316b9) (w 0x336066815512b6 0x256a5c0c16113e5 0x196436a495b82aa 0x1ad437186ed0d22)) (q (w 0x2e0e4d48b5a8cb3 0x2e1635981b30dc1 0x1b225c3c72d0d6d 0x2e0c3404b8981ae) (w 0x17025c5cac91707 0x140c4f945c196fa 0x1de40914b7d82c2 0x2dc4124b8d857e)))))) (q (q (q (q (q (w 0x19bc5a48668971f 0x215629e88549723 0x1b6a5c9c0bf0cf1 0x1ef45c94b9585fe) (w 0x7c406680770f3e 0xa2c0f880cd1492 0x10c42b347bd8d92 0xa043de8163155a)) (q (w 0x166c21b4aad850e 0x2e2c5c9c6f10c0e 0x2ab437d843100ee 0xa2c3de81f1019a) (w 0x267e0a9899e8f7b 0x2ab63598b490da5 0x1ad25cbc99f02c5 0x2e445a48b998796))) (q (q (w 0xa1c5cb4b919406 0x1ef636087bd0502 0x2e6e33d83cb0dd9 0x202a5c1c0771705) (w 0x2e643344b9d942a 0x2e7e5b5867a9733 0x2e8652484311405 0x28542188b130d99)) (q (w 0x10545b586648d9b 0x2c4e0f880cd173e 0x2c4a5b5c4150d21 0x10543464b138e4a) (w 0x141c3084b9f8dd6 0x18042c281468a0f 0x2dae5b586ec9747 0x10dc5cb8b130d99)))) (q (q (q (w 0xa040f880cd1742 0x2e5c3e64b138516 0x33458986fb086e 0x1c4c145828103e2) (w 0xf0c36447cd850e 0x2e844054b138cea 0x2e9637d8436972f 0x1f343604ba78e26)) (q (w 0x17ec51e47bd8f7a 0xe5405a47cd8292 0x10b21cac139027e 0x2e925d4c0df0146) (w 0x3ec20281470e1a 0x219a386c40307f2 0xe3c4254bab9322 0xe4c1fc4bad85ee))) (q (q (w 0x23fc270849f0e66 0x264424f83f8975f 0x48418383dd0836 0x2b341dd83b51372) (w 0x14fc4288baf04f2 0x26441ee412186d6 0xeec1da830508b6 0x2eb4399449f84f2)) (q (w 0xbe41c98816975b 0xa2c0904baf8e66 0x1543e783dc8243 0xeec1da800d060a) (w 0x92c13c889d159a 0x2ebc26e84e10886 0xa2c364836b0242 0x2db407282e50f7a))))) (q (q (q (q (w 0x18442c28ade8243 0x2e0c37e8b5a8f9f 0x28545d286110b0a 0x17c11181ee9763) (w 0x1f9400680b71762 0x25245ad4bb383e2 0x181c2c285f91716 0x28545d88ba50c22)) (q (w 0xfd40a98ae29717 0x2b1425084931766 0xfd614080b511fe 0xcba571c1530285) (w 0x71c5718427067e 0xccc254432f80be 0x2ec60f2806503da 0x4a45d881530271))) (q (q (w 0xfd426d8163065e 0xd9414080b51716 0x2144072834d06de 0x2db4364853f0516) (w 0xcbe09082e50f7a 0x16145c1850716b5 0x18450a8ba50c22 0xeec4108223010a)) (q (w 0x13840b18279136e 0xa2c1978281175a 0x48436480e510a2 0xcbe17287bd16da) (w 0x16f430388330cb1 0xfd650a857d0de2 0x2e0c5ad810f0e99 0x39450a83f51722)))) (q (q (q (w 0x1a411187fa87eb 0x184401b85850296 0x10142138ba505ea 0x36c006805f15c6) (w 0x2b1422e827f016e 0xde14080b511fe 0x11a2283cb870dad 0x17c17d85db139e)) (q (w 0x54c00c405f80ca 0x2b8c21382f50446 0x9dc13c816300be 0xa0405a803709b6) (w 0xd941b7853f01ca 0x1b24145834d07ea 0xcbc17287bd16da 0xcbc29f84c70242))) (q (q (w 0xde0f882e50f7a 0x116c286838f0765 0xa0424f88ff09c2 0x1b24145853f01ca) (w 0xdc17287bd16da 0xbdc4c8884a80bf 0xdc02f844310ce 0x2db4364832f0516)) (q (w 0xde14382e50f7a 0x17e35b810f0dad 0x4865cc88251401 0x2b12197c44311fd) (w 0x127e49d83f58502 0x28c00680db0d91 0x2a240b18af1057e 0x110a2edc249093e))))))) (q (q (q (q (q (q (w 0x1fa41458a8b08ba 0x176e24f853f0bb6 0x196606c80db0019 0x7c401b82870bb5) (w 0xde5b682e50f7a 0x176e400832d0ffd 0x1ffe37588090dcd 0x26c247fc43716d6)) (q (w 0x2a4487827f015a 0x2daa4dbc90f04fe 0x1c4c5d288ff0796 0xa2c1408163133e) (w 0xde143803701ca 0x1ba2389c23b1511 0x1f6404247ff8ffe 0x1384111805b00a2))) (q (q (w 0x58c38685db0766 0x26ec1b5845b0cb2 0x2b7a028c0b70a7e 0x2dc0b1899f1726) (w 0x1ef413c86c900a2 0xa1c145828105ca 0x116c46b83dc80a3 0x88e1da83bb0622)) (q (w 0x21440b1899f0acd 0x88c140836b050e 0xb943de853f0516 0x2db407280510d92) (w 0x25d44f94051806e 0x176e24985348acf 0xebc18e892505f5 0x176c2728881074e)))) (q (q (q (w 0x3a421b802d080a 0x15fc378856d0c0e 0x7c426386c915be 0xa1c13c847d016e) (w 0x1ef429f8b6d0516 0xb6028803705ca 0xed41dd831107b9 0xc4420c891a863b)) (q (w 0xdac1da83bb02c6 0x12dc4cf8a82874f 0x29c1ee82f502c6 0x9fc3f280070052) (w 0x1ef429f84c7074e 0x168a1d3c1f105ca 0xd941d38163149a 0xa1c140802d01ca))) (q (q (w 0x1ef429f81f1098e 0xa2c364803705ca 0xf721d3cb6d00a2 0x58c18884b70fda) (w 0x1b241d383b50776 0x2db407281f1098e 0xdc17287bd0a7e 0xa2c140802d00a2)) (q (w 0xa2c37d402d850e 0xb6072802d00a3 0x58425e83890a71 0x293412a89d306ee) (w 0x1ef429f4311815a 0x20d429943a785ca 0x26da23ec3630a16 0x1ef423e83bb08c2))))) (q (q (q (q (w 0x267c4e2447d85ca 0x9fc39a83870f82 0x285a188c8510622 0xc441da831d0f82) (w 0xa1c1d3847d02c6 0x39436482810516 0x1ef401b802d16da 0x142188cb4f05ca)) (q (w 0x212028c31101ca 0x252a188c04d008e 0xa2c1438163115e 0x7c417287bd0502) (w 0x1440168037074f 0x14650286ac805b 0x11f63e08a7f0a15 0x125c29a840516bd))) (q (q (w 0x3ec17287bd0a7e 0x15ec12482bf00a6 0x12845a08ac48a17 0x14e62bd84c71276) (w 0x29244b089170019 0x125c2858869077a 0x14fc07281f10a72 0xafc02982e50f7a)) (q (w 0xdc016857b0492 0x11f43eb853281cb 0xb0413c85c90d92 0x235425d81e7057a) (w 0x2144389828b12d2 0xe9c0f882e50f7a 0x39401b802d16da 0x1a0408186ac805b)))) (q (q (q (w 0x1b8454b89d8806f 0xb433a40e58dce 0x1bf4343402d8512 0x11cc35a43a7904a) (w 0x11f60f68adc88e7 0x25fa24bc4311541 0x45c451450b8982 0x172626287448a73)) (q (w 0x2a1a2edc53d16dd 0x1eb44f6470d814a 0x1cd62a187b68e27 0x19320b5c53902d5) (w 0x150c422464d8a86 0xb562a182d48e8b 0x58a296c5430a59 0x39436d47a38f46))) (q (q (w 0xbe448440e58dd2 0xdd650483750712 0x110a3dbc1e702c5 0x78c0e947d98926) (w 0x20d645687d68fdb 0x235416081e712d1 0xfe41258a36908b 0x2092451c4e507fa)) (q (w 0x45c00648af817e 0x28fa47fc2c1134e 0x7c42634909869a 0x15ec54982f092eb) (w 0x131434a497f8502 0x130c3bd49b78a7e 0x91c006477b82ea 0x60c2628a7493a7)))))) (q (q (q (q (q (w 0x1e8e0e587a293b3 0x200a355c3c10d55 0x27b6364867507b2 0x874502c28102c5) (w 0x130c2524a178432 0x2a0e016869494ff 0x13cc27881d70c95 0x1c4437586db02c6)) (q (w 0x13c63748a490e3a 0x1abc33888af0d11 0xa1c27844f38d8e 0x1a5452b82810512) (w 0x285c178402d805a 0x1ba437c87fe89e3 0x29442218a8b0d8f 0x1b1a37cc2891506))) (q (q (w 0xdac5d748af8512 0x12144204a17953e 0x285c369840f020a 0x193c37086eb05ae) (w 0x41632d87850e1e 0x58c082899f0d19 0xb414082870d66 0xb645786f90886)) (q (w 0x822082ca510d29 0x294454144858382 0xdac1fc402d805a 0x22be52b8a828df3) (w 0xef445d402d805a 0x1adc5a286929177 0x16540018172942f 0x9640c985870b4e)))) (q (q (q (w 0x217c15b81ff03ba 0x16f43aa81b30e5e 0xe087857d0b02 0x134561807b0019) (w 0x58c42287b7151e 0xbbc140828711aa 0x1dea177ca83005a 0x161e52e87a3043a)) (q (w 0xbbc1788281156d 0xbbe0168a830b0e 0x110c46d81bd1589 0xbbc52882490af6) (w 0x217a016c02d1506 0x28c410342ef8452 0x158c0a989ec8b0f 0x165601682890e46))) (q (q (w 0x169e37483c10d91 0x2b12355c6ab0d69 0x16541408a830ed2 0x6d4276864a8b2b) (w 0x28140eb871d0e22 0x1b6c373870f0c86 0x228a3bdc2870dd2 0x10140a9859b06d6)) (q (w 0x110c016877b1016 0x13c4541859514a2 0x1f6c228402d9506 0xee41a682fd09a6) (w 0xa2437d4451876a 0xc5a4402d805a 0xa1c4bf400380ee 0x13c614082f1156e))))) (q (q (q (q (w 0x58a016c8af0059 0x10ec2284595837a 0x1e8e03c8b088ef7 0x364270838f0639) (w 0x1f6e1b789610496 0x2992422c7ad1515 0x92441884431266 0x228e0c687e89063)) (q (w 0x1b1c29f88451752 0x236e19884c6915f 0x1acc499c2cd14bd 0x172c4bfc6c10dd6) (w 0xb445789ed8e1e 0x91c06c87e4915f 0x3449a8830940b 0x21143ed87e5016e))) (q (q (w 0x22bc363853f0492 0x24d601689ec915f 0x63449748af915e 0x236c29f418d819e) (w 0x1b4c202811707fe 0x1944435880b0d1a 0x22bc0c6800d0dd6 0x1b4c484892a91b7)) (q (w 0x21ac21d84050d1a 0x1b6c370880b0ca2 0x1bac54b86e714a2 0x24143f2465191b6) (w 0x1b9c2d380d7076a 0x22bc32d8637152e 0x24b23f2c651077a 0x35c1da86e1069a)))) (q (q (q (w 0x2a5c37385a714a2 0x19441de87e50db6 0x47c5ce4651915e 0xf040068831022e) (w 0x2114451818d1712 0x63645786510a7e 0x1826204860905a9 0x194613f80ad121d)) (q (w 0x15ea0c6c18d1269 0x70c5aa47e58392 0x8ec4b448318582 0xafc0e781c3108b) (w 0x274c15f48af8582 0x268c45188ae91b7 0x169a457c8db031a 0x2dc3fe86fb01ae))) (q (q (w 0x1a34369835b1146 0x241634a8117023e 0x47408988a306b5 0x22bc482800d0146) (w 0xed4364435b8d2a 0x1a52457c3bd0782 0x24163918563155a 0x1dc0ff844b0695)) (q (w 0xcc43708b850922 0x7d41c2444b863e 0x7d634681490596 0x112c1ff842107b2) (w 0x179c2cf8619120a 0x1c8c29d865b0ac6 0x1acc01686c10d2a 0xe1636d835b031a)))))))) (q (q (q (q (q (q (q (w 0x158c482811903e9 0x1acc36086950e46 0xd6c016838501f6 0xe162b18aac83eb) (w 0x2b44364444b8e46 0xffc1fe831f06da 0x1c8c2f3880b080a 0x2cf41b688ae920b)) (q (w 0x112c48286fb0b4e 0x1a540fa8ad3001a 0x4820fac6db06b6 0x207a090c0b701ae) (w 0xdac33986770876 0xff418f8331069a 0x2e64210882d07fe 0x158c05b80d70242))) (q (q (w 0x196c31b86190e46 0x130c0e68b008243 0xd6e1b284e08663 0x4e2225c0d9125d) (w 0x267435d4677829e 0x242621083fc920b 0x2c62496c5a71015 0x4842d3493580d2)) (q (w 0x1bf43698b290796 0x158c29180b7104a 0x175a090c6b30e46 0x192a4cec013018a) (w 0x297c4c5871d0592 0x27b6203870f0b96 0x121c2264a319016 0xb2416381bb0c96)))) (q (q (q (w 0x25417e88730572 0x16642ad83b907d2 0x22bc2ea85dd069a 0x28c41de83c70b4e) (w 0x43c0ddc72d0026 0xe40f886d31076 0x159439185ff0ac6 0x1acc32e86170a76)) (q (w 0x113601686c112f6 0x16a400980950a99 0x2094209814910e6 0x158c34683d90596) (w 0x2962209c6b30e46 0xe440584130256 0xcc4370441387be 0x111437384510876))) (q (q (w 0x104c1de85a7159a 0x185c4bd8121089a 0x148c32d865d0c6e 0x48636d802d0d82) (w 0x104e40589ed0da5 0xd341b6887f0d91 0x202c202841307fa 0x204a209c7230bea)) (q (w 0x43c39683e90026 0xd341b686d31076 0x1bec2d38b3d115e 0x158c2ff8413078e) (w 0x23401686c10e46 0x48446d86b3001a 0x48636d81f5031a 0x185c05b83bd0ef5))))) (q (q (q (q (w 0x20b440586e10c6e 0x24b455a865b0cba 0x1f942cd84450dce 0x1b6c0fa8117023e) (w 0x484029805501f6 0x185c05b81ba831b 0x20b42b185ff0aca 0x7c4391853b0cba)) (q (w 0x1acc01c802d0d82 0x2c820ddc0fb0da6 0x113634684138596 0x63435981bb0232) (w 0x1b6c01686c103ea 0xed42d3418d8242 0x166c40541bb877a 0x26720fac113023a))) (q (q (w 0x52441686c900da 0x101c4dc87230ac6 0x6ec07d86d31016 0x63400680a30156) (w 0x45422644518242 0x6ec0fa86b308a2 0x63400680a30156 0x1ba4090802d0d82)) (q (w 0x63626187a28243 0xddc17b838714e1 0x7d6502800c8377 0xbb20ddc1bb1371) (w 0x172c52d85d5131a 0x1a521c3c3c70e1e 0x25ec46d444d968e 0x121e080841688a3)))) (q (q (q (w 0x2a722eac0530af5 0x1fd4213477b8152 0xd461ac83508f47 0x2b321acc229149d) (w 0x174417447e581b2 0x8340d085949027 0xa41dc48258416 0x236e0e482c4915f)) (q (w 0x58a1adc50106b5 0x13923b3c6250ece 0xfe2496c24b06de 0x196444d49ed865a) (w 0x205a44dc447001a 0xcfc251481793da 0x1f2c36d49ed8672 0x1f8c26f4a058d46))) (q (q (w 0xe4c27147e38fee 0x28405a44e38712 0x293e0e7800c9463 0x29663728a3d0dad) (w 0x2976011801f0771 0x17ec538c10f07c9 0x2f441d45fb8dfa 0x16be2d786d29513)) (q (w 0x109a2dfc5bf05d1 0x1d8a545c2f505ee 0x92c006476382da 0x33429f4a9d80f6) (w 0x110419f87a2953f 0xd1c43247a391e2 0x16143c2872d1543 0x1014556c53b0cb6)))))) (q (q (q (q (q (w 0x240528b50956b 0x2b4e1b7824e95a3 0x181256ec16904e5 0x16f42964ae3814a) (w 0x1372578c57d0a5b 0x137a580c52108aa 0x180421c856505de 0x43c1908a3d0c4e)) (q (w 0x137c14a8ad285df 0x2ad2313c28b09ba 0x2c041d94ab58a86 0x1bac55a86d295a7) (w 0x16be2d786e0956b 0x19ca395c3070e55 0x190430686e31066 0x280c40548338e46))) (q (q (w 0xf9c1a38ac89407 0x196c39187850ac6 0x14c2584c405021e 0x58c13f84d715ee) (w 0x35c146818313b2 0x51a58cc0cd0506 0x1e142d74b298eb2 0x2c406880f8967b)) (q (w 0x2d5605b85fa9683 0x110419f88d70851 0xbd44a948f191e2 0x242e06d890a92a7) (w 0x17fc05b893114e1 0x2ab2498c7231076 0x2ab636984050f1a 0x2b4c5adc3891389)))) (q (q (q (w 0x2ad455684fb15a7 0x110c46b89c496bf 0x2ab427d8b5f16d7 0xdbc3024b5f956a) (w 0x273c2218a4b09be 0xaa45af88c308ea 0x2ad455684fb0a42 0xe2427d89c48c0b)) (q (w 0x273c5aa86d296bf 0x292c1a68b5f1186 0x1484202860510a2 0x181655a8aad09f6) (w 0x2d561d68ae30e8d 0x2d6c580cb01076d 0x2dac1548b5509f6 0xbbc3704b5b89f6))) (q (q (w 0x159c10386950da6 0x9dc13081630e7e 0x11d422184df10a6 0xaa42028b5b1186) (w 0x2ab427d85210fee 0xbbe302853d156a 0x13ec4a988f108fd 0x249c49886d28c0b)) (q (w 0xbbc30288c30626 0x101455684fb0a42 0x1e8401642ef956a 0xee401289c08c0b) (w 0x1304220830511ce 0x1e8458486d290a7 0x2ab63d08ba49263 0xbbc498808f0899))))) (q (q (q (q (w 0xeda226c6d30f42 0xbec1c483b316aa 0x110c19f847508aa 0xa540b185a310d2) (w 0x13ec29087f70c4e 0x2ad415482ef089a 0x113639486c085df 0xef420287a11015)) (q (w 0xe344e2462785de 0xbbc3138ab509f6 0x189c1e88ab51186 0x2f453742ef85de) (w 0x1bb42a486c48c4f 0x1ccc41547298f0e 0x1fa445788a28f0f 0x24c607d880c915f))) (q (q (w 0x29be34983570dc9 0x1a9455ac1031279 0xf92584c6790d22 0x22f43454b559746) (w 0x223245ec3e30642 0x1d8a446c6e116fe 0x90c2ca4b5b80ee 0x4cc5b182c116bf)) (q (w 0x2bd657a8a2496d7 0x28f25b6c8f912d5 0xafa5c1c8c10212 0x289c5afc2c116be) (w 0x6144c94b8796da 0x2e26089800c9327 0xd344304b8b822e 0x218619086410696)))) (q (q (q (w 0x1b8a5c8c3c71181 0x179405b8861070e 0x202c32f89e1077a 0xd342fe438780ee) (w 0x1fa22fec3b50772 0x2e22430c18701b6 0x14e2bd842d00a6 0x19043584b9390c2)) (q (w 0x171412181629733 0x2dae5b582f0973b 0x2db647c8b8916d9 0x2acc240807b14a5) (w 0x1acc2628b6d030a 0x1fd4463886694a7 0x231e2628a5714a6 0x1ca436083870dd5))) (q (q (w 0x231c20283878d2a 0x1ca6177842b1516 0x1b82463c6410dc1 0x16541064a538642) (w 0xedc235801f08ee 0x2db42628309030a 0x18d43704b89928a 0x136c21c82bd035a)) (q (w 0x18d62028b89069a 0x58c0de821b03dd 0x2db40c28ab308ee 0x13140bc8b569713) (w 0xd044a28b8896af 0x18d448a83a5067e 0x11b231ac6b314ae 0x2e262628309030a))))))) (q (q (q (q (q (q (w 0xbbc359863516da 0x1cc231ac42b0e52 0x2e8e15e82c1022e 0x188c5d4ca7d0dc1) (w 0xb040d684370c0e 0x10e43f7800d022e 0x44c4d04bad877a 0x294c1a54baf975a)) (q (w 0x2ebe2028bae94a7 0x2dc34a87cf086d 0xef45d783090776 0x18d435987ef110a) (w 0x221620282ef0856 0xf94573cae70c01 0xa825d7c40501f6 0xafa5d8c7f702c2))) (q (q (w 0x2ed634a8bb3975e 0x1acc442834d09b6 0x2c02442c2ef0c6a 0x37426d84d7175a) (w 0x14c5c589a1057e 0x11ac23b82a0975b 0x14f44a283b7004a 0xbbc35988610612)) (q (w 0x2ec42e24477819a 0x33423b84db09aa 0x11de17786b310c2 0x2ea25d8ca3d0dc1) (w 0x2ec407d82c1035a 0x10dc30385f90c46 0x3345d68477077a 0x10e435987ef110a)))) (q (q (q (w 0xbbc21587290c6a 0x13643f14477880a 0x58c14f8a250c47 0xafc16087310386) (w 0x1acc4698b8b1342 0x2ebc31182be910b 0x212447a834d01aa 0x2e4c3598695110a)) (q (w 0x14e40b146238d66 0x22165c5896a8a73 0xedc1a684d91765 0x218423687e3004a) (w 0x221434a86b30612 0x14f406688550a72 0x188e35988d30c46 0x19d45c9c0bd15bd))) (q (q (w 0x18442c28bad8d46 0x1a545d9c437175f 0xf5402983bd176f 0x21845db4bb98fde) (w 0xef43f784051772 0x92449b4bb787aa 0x1acc5db8622926f 0xbbc394863508ee)) (q (w 0x58a23bc6d30856 0x25ac16087a90386 0x188e17881a11716 0x61423581a90901) (w 0x13143598b6d0612 0x1acc0a986228903 0x188e215847705de 0xeec1c680d507b9))))) (q (q (q (q (w 0x291c49846359092 0xc2431a834d080a 0x54415246359516 0x90c0ae81e305e2) (w 0x18d416082bf03a6 0xbbc3598861000e 0x11dc2158a8b0902 0x2e7231ac62305de)) (q (w 0x1ca617881a10f4a 0x4cc16087a503a5 0x218431a80cd0e52 0x12043598623000e) (w 0x11dc21582ef1516 0x1da450644818da6 0x188e14d8b5f0266 0x12412181530729))) (q (q (w 0x221416089a1057e 0x2ec21cac29d1716 0x1fb4160463595ce 0x54c178863501f6) (w 0x1a542028395000e 0x1b4c3598623072b 0x10ac17784770902 0x291c2028b9888ef)) (q (w 0x53c03d88628903 0x291c2028b6d1066 0x10ac433834d0902 0x1fd4213834105de) (w 0x10141c384770886 0x2d7c14c8832870f 0x196c3c283e501f6 0x1d8c3504623948e)))) (q (q (q (w 0x6b432080770db2 0x1e141f280fb0582 0x188c3c386950cb6 0xbbc2028481070e) (w 0x1fd4433834d148e 0xe1e36984770886 0x11fa240c1c90019 0x202a311c84b09b2)) (q (w 0x231a31ac3bd0fde 0x18d44258729869a 0x101423b87ef1516 0x2d7c10f8b868c6b) (w 0x196c3c2882701f6 0x14f437586e10642 0xbbc35987ef0c6a 0x158c5d646358856))) (q (q (w 0x252c06687230ec7 0x1fbc23b86350d2a 0x92445280528c6b 0x924402834d176a) (w 0xbbc21586b30c6a 0xbc231ac4770886 0x18945b548338266 0x234c31a83950536)) (q (w 0x110c21582ef0d66 0xe1e369838708ee 0x19a21cac2ef0d65 0x83c40c44778e76) (w 0x1df2431c1310c6b 0x1b023bec33f0672 0x2062431c6e910c6 0x138412188630c4a)))))) (q (q (q (q (q (w 0x1df421383890726 0xe541c381cb0986 0x1dc11489ea90c7 0x1b6c3518a0502da) (w 0xe241c6884a910b 0x211c336826e918f 0x28ea336c65d0abe 0x19b633686671302)) (q (w 0x19b435e87cb0d31 0x2212336c65d0abe 0x197c3aa865d0abe 0x1e8c1ca8a470d2a) (w 0x1f9a3e5c863070e 0x24c6121888582a6 0x1fa41ee817b16ed 0x73c0fa8659115e))) (q (q (w 0x15ea0fac4b9094e 0xce40fa894b8942 0x231c2138787067e 0x7d61c387a31516) (w 0x1e1e1c4839315e5 0x26063f480210345 0x2d8c25c83ad1146 0xd0421581f50a7a)) (q (w 0x1ccc57984270672 0x9241c387a30f0e 0xe5443187cb093e 0xd3443b41f5870e) (w 0xd063f7884b0c46 0x10ae36d816d0d45 0xd041de83d51765 0xd0634a87ef080a)))) (q (q (q (w 0x1f2e42584d508fd 0xe543be834103e9 0x2a2c3d188c7084e 0x2d6c3514341870e) (w 0x71450548638db6 0x11fc31184ff057a 0xef45a6880a8c47 0xd041ca862310ef)) (q (w 0x1e8c54581f5080a 0x1fdc1504341870e 0x188e1c48393128a 0x109c48a839308fd) (w 0x1fbc43143939516 0x1df42538695035a 0x1acc1c9833f0672 0xe1c3d181f505de))) (q (q (w 0x282a177c3410a7a 0x202c1de847f09fe 0x2d341c983390972 0xd0429e82ef072a) (w 0x1e8c54581f5080a 0x293c25442ef870e 0x22bc3e5896101b6 0xd044a589368683)) (q (w 0xce419f8a8b0a7e 0xbbc3c384270efa 0xd061c381f50f46 0xd0429e84b9157d) (w 0xe543c384270672 0x7d6177838703ea 0x1b4a177c1cd0cb1 0x290c42941f583ea))))) (q (q (q (q (w 0xe1e3ac8ade8683 0xe4e34188790d7d 0x13942dc80b711ed 0x19041a6853b0fae) (w 0x2f43fe4427880a 0x1e8e061855a8eb3 0x1f2e2ee806d00e6 0x1a323f7c04f0e61)) (q (w 0x1b8432d878506ae 0x214e369878d06af 0x1bc04a83c70bad 0x9bc139843700ea) (w 0x1c2c093860d03fa 0x5b417685cb0ba2 0x214e2028852926f 0xe1a4a2c8f103e9))) (q (q (w 0x182c16c494b817a 0x29743fd42d98b9e 0x21bc1dc830f003a 0xb642af8273016e) (w 0x24dc10782130422 0x1ba434686db02da 0x1a8c4a9878d080a 0x231c52884290d2a)) (q (w 0xb664a98853128a 0xeda2e7c63505d9 0x59405b87210c1e 0x172c093826f04e2) (w 0xe3411481cb0b9e 0x1df4214838906b6 0x49e29e895303ea 0x1a3437d87590ce9)))) (q (q (q (w 0x1e3409380cd0da6 0x25141ca82d90d46 0x2322093c6c110a6 0x1b4c370864110de) (w 0x230c182878d080a 0x1b8216cc1f5024e 0x109422186d3084e 0xb640fa81270f1a)) (q (w 0x1e141e38b8285b3 0x1a84320865b1016 0xe6416c869d0d4a 0xb663c684c9080a) (w 0x8a421f85611409 0x45c2ac82c30c26 0x3417e8039039e 0xdbc1e9872b0772))) (q (q (w 0x31c06187d70cea 0x5b41c380b7017a 0x1a8c24184c90db6 0xb6452886950682) (w 0x49c1ca88c3084a 0x28bc46f42d983ea 0x11e45be8163037a 0x2db40c28b891566)) (q (w 0x3345d78ba48683 0x1e341a083878d2a 0x35439483b68683 0x1b4c1838ba707a6) (w 0x7d44618b6d0f1a 0xf4e2028395024e 0x19cc213c16d1295 0xd64336443f8db2)))))))))) (q (q (q (q (w 0x19ba1acc78d0c82 0x10fc1ac86cf084e 0xd6435044278886 0x1a5406684270d3a) (w 0x10141a0844307a6 0x49c1ca82d91186 0x19f4176434183ea 0x58c0cd820d00d2)) (q (w 0xaf410780fb0486 0x1e340e588190582 0x10141a0816b070e 0xe5416c853d0f1a) (w 0x49e36081f5024e 0x1b4a16cc7a513e5 0xd0620287a106ae 0xd5e250849311bd))) (q (q (w 0xd661b784d91719 0xd64425874907b9 0xcfc19c84a9038a 0x235c4a98429138a) (w 0x14fc1a0894506ae 0xd060fa8127072a 0x37418b87d508d1 0x135c26c822315ea)) (q (w 0x1f9c09989a1057e 0xc1429f82d90a06 0x1d240f18ba28447 0x88c0a8872b05e2) (w 0x2212111c8c3084a 0x88c22182d995b2 0xe540fa81270682 0x1d240f188fe8447)))) (q (q (w 0xc5e0a8872b05e2 0xc5c111835705b1 0x14fc1a084251186 0x88e0fa8395024e) (w 0x101416cc7a1174d 0x189442d8748862f 0x49c18b80cd16fa 0x88c29e81f5072a)) (q (w 0x3343b48748862f 0x90c312434182a2 0x14f40e582bd1032 0xdbc3868b5086af) (w 0xafc5c683dd1306 0x38786b6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,34458333921665899053891631),(2,220453289410566),(12,7379490355387953250444),(22,1117014766332076160),(27,981886983817609243),(29,68723436568605),(39,1071953480082833547),(40,981886983817895994),(41,1094477526070435974),(47,1135026965348057115),(71,12953444509),(78,990879889489027212),(83,8191327264457341853834),(102,14966702233),(105,824256600088977543),(112,117659959230615),(113,134156727574675),(114,111834936590392112474538034),(126,102816619405459),(127,792320313167213510221227057158),(130,15772401710),(144,9150621010532305518720),(146,119859250954395),(147,74962366929142210520154294),(152,8120705072),(166,70370489188366),(173,222104838832168),(181,76473229064760865743806621),(184,10847144907794660253719),(197,9187577560622870315190),(198,129204428857483),(202,13283268087715086483526),(209,7084333445208368857228),(213,1049435480939233420),(215,32340684347767820887670790),(218,13872528070710057959509),(221,599232500440088165882096926854),(250,1135040711592984791),(251,130845172359183),(252,36272017821517617375404079),(266,234214121745514536),(273,74962366933647459616481462),(275,12953444512),(280,17833685210871661313736710),(284,34456525915544701768908806),(290,1099011913835520147),(343,127008761438377),(345,38690238179429178918953002),(360,213858702778378),(362,1711436585662898236),(364,16644243548),(367,138548934615101),(368,235851351547918),(371,1441220604597854256),(375,8670938089180433309847),(377,2777172),(385,1765467134794194950),(392,96767426257032),(395,74962366987690655144927414),(397,139102986313901),(398,74961592138866218084008086),(403,1558304301049856011),(407,9298276039463570030770),(408,1058470171944280203),(416,122608499794073),(418,8707854111270720045196),(423,409875400416641030),(424,517961791473532934),(427,8966176088343774191791),(428,74055672550918790221095068),(429,1139544310817661106),(435,4722848401019082522671),(442,599233709365912283561411625098),(448,931043344366755122988932988980),(450,235859875414063),(451,344406966321054109416812478457180666953880),(457,70729244699792236700237838),(458,1094496220117393594),(461,576511335945920571),(467,1288149350664855574),(479,27381145687),(491,136903761952921),(492,12483526683),(493,100067236306994),(496,35738087563278),(505,4722659247085215490062),(506,12953510060),(521,4362559517),(523,558497487125119004),(524,139103053766856),(525,121510733349021),(533,126456051392551),(534,133603213631642),(549,968376736504135827),(550,105563585749051),(551,117659959230487),(552,842273747377537158),(569,1116994972370567226),(571,10552375363259330912270),(573,1121530462063894697),(574,16913375373),(575,1121530463070650568),(576,842269349062525062),(578,8781708621766947348622),(579,4575211414528975134747),(582,1630433370859986986),(583,837769592356388891),(586,1504328725218017294),(587,1094495120471548039),(590,15906463915),(591,1094503915020837047),(600,200118431989821),(601,7383693401798299102307407240781868),(602,9335174031210683580598),(604,8781708637711678005421),(625,1094498969097773234),(632,76473708729634283465400480),(633,86446682568592477694132326),(634,36272091640008663909163026),(635,576519582752784426),(636,921139219441970303187357696050),(643,10552672637127211581454),(644,1117027414004564148),(645,1094503917571096746),(658,409873747391102982),(662,15385679000908801212475),(668,842272097640358027),(669,3539072),(672,563016481593065532),(677,8523413698179507732623),(678,213856219643910),(679,71939720181062681064751242),(680,216055242899462),(681,27202970889757340920266758),(682,213308745809960),(683,34456525915544702910005266),(684,222652312666118),(685,224851335921670),(686,224853617901608),(687,3449143),(689,3514655),(690,3547451),(691,139104597393585),(692,25993897478173524536410118),(693,8670987650769452613770),(694,3449113),(695,3514649),(696,3547417),(697,157236001693743),(698,3318043),(699,58829979230222),(700,3547421),(701,133603213631658),(705,8590319642),(706,3547423),(707,71939720181063231424790694),(708,218256548134952),(709,995408228329308296),(710,3186983),(711,3219821),(712,1004405532986228875),(713,3252308),(714,842272098110234792),(717,14631010397),(718,211692274780913678),(719,3547439),(721,139104597401773),(723,16644751449),(724,3178580),(726,3350835),(727,1558374128561127483),(729,563013731270271005),(730,837755298705260571),(732,3547447),(733,27381178397),(734,3416379),(735,4722659249834464329753),(736,106114147655833),(738,1053945129088696492),(740,1044962122311065775),(743,96722847061618768718331969),(745,3547457),(746,1094477526070419595),(747,46180696408070),(748,4722776358269995270214),(749,1004403333962997902),(750,3342420),(751,139104530170069),(753,3383631),(754,3481935),(755,3514703),(757,3187027),(760,3449175),(761,17531121683048928624328710),(762,3514711),(764,3383643),(765,414381199000559638),(766,549710667369743574253500448782),(767,3514715),(769,923349534779752584),(770,136354341593271),(772,4722929496600848564284),(774,3514721),(779,3449191),(780,3416427),(785,5050921696969480116896857270435992),(786,106114953126063),(787,95666102001689),(790,1558304301049856059),(791,114852675792886373452316756),(793,576529478961553437),(795,3416435),(796,3449203),(800,576519582350270546),(802,576527280542285912),(803,9003105606939157643476),(804,576496490391199766),(805,4464585000429071794220),(806,68727262109756),(808,8929174493463661822102),(809,576529479565672540),(811,70373106745392),(812,118209782145162),(813,3408000),(814,3440768),(815,3473536),(816,576509136654090262),(817,8671014676765061988487),(827,707149814161375372),(834,14967038042),(839,1094503914618151065),(845,4722848401019082498074),(853,1117010367815032890),(867,138555110080664),(869,12765664863547799322630),(870,1135029712113606742),(887,1094495120471548102),(888,3383583),(889,91276150149420264703877134),(890,8707854107422429126827),(891,68723839205405),(892,8966117539901095993546),(893,16644243545),(894,157236270161942),(895,55012618834602977764950150),(896,12550815771),(897,3449209),(898,3088705),(899,1094503917638443206),(900,119311441690777),(901,3383599),(902,12550594707),(903,3383424),(904,70376865300568),(905,1022419931495760042),(906,46182978388008),(907,3481959),(908,4722884455657577693222),(909,100617260703894),(910,70376865202264),(911,9150657044280013029574),(912,1058448728514674830),(913,3506304),(914,2351232),(915,1292559484488859662),(917,8191322754810601742471),(918,157236270161934),(919,11142315338119512449038),(920,1094477525801844870),(921,138555110105300),(922,1711436585663037469),(923,157242713587726),(924,166588562423822),(925,157233853964302),(926,102266796662930),(927,139104596893867),(928,4722659249834732961818),(929,806213057138614314),(930,68725382848541),(931,1139547611231568050),(932,12953419929),(933,2892097),(934,4722780864069048614938),(935,1292566082363932698),(936,1139531664957218976),(937,8781690611216795689130),(938,3481903),(939,8818534579561804955823),(941,8781442908838840983698),(942,396364600662482970),(943,47832447205402),(944,1292563332980850710),(945,235857459216431),(946,4722830383871055749134),(947,71938207521027039251513483),(948,106114617548960),(949,1040432131183337622),(950,9335052420824927125704),(951,1117010367546597430),(952,3416445),(953,106114953085081),(954,8781492452833124262022),(955,102816283844747),(956,12550815883),(957,133605830647955),(958,1058467422225785007),(959,1139547611231699122),(960,1094504467595583658),(961,8781690611216795689102),(962,3416411),(963,1094496219781619895),(964,1139547611231748312),(965,2744607),(967,136351656714294),(968,396364600662237198),(969,1040432130981970062),(970,1134992872366907451),(971,66196252509633430609363084),(972,136354877939814),(973,1071959527463968907),(974,1035930179346415643),(975,8590114830),(976,2031745),(977,1842002485707882502),(978,136351657074840),(979,8486484158686758821927),(980,12550840474),(981,157788509052988),(982,16040878255),(983,1918659564040838266886),(984,206716307144729),(985,11142315338119445266446),(986,13208332681418425950255),(987,130304208887976),(988,1071985919098314891),(989,1071985919098216587),(990,1004403330808021039),(991,8191340775256492564627),(992,1117027414004408500),(993,139102986346675),(994,1139544861915381928),(995,139104060399773),(996,3481963),(997,46183179542543),(998,481935743770640398),(999,23689814038),(1000,1094495120404078731),(1001,7084252354570109820987),(1002,999917328870465671),(1004,131407546204387),(1005,74962366933644158732271763),(1006,136352328163480),(1007,13872528070710125060121),(1008,8634112159971199967296),(1009,616567893005251421378190950552),(1010,8966104026351018393747),(1011,9150454355355659141272),(1012,1094477526070509718),(1013,1094477526070542490),(1014,1053939631262097546),(1015,601710797078850408706309668998),(1016,8966117539351138853014),(1017,9335110969269954388122),(1018,133605831188693),(1019,136905573990569),(1020,999917328870744214),(1022,576510785988304918),(1023,138555110080600),(1024,999919527894032538),(1025,157236001456153),(1026,1094498968359362743),(1027,481935743770910742),(1028,68727597850712),(1029,8590688344),(1030,576511335945879578),(1031,981878737481195666),(1032,68725584314442),(1033,235304078811196),(1034,1099011915513651410),(1035,8634076146574324023435),(1036,1071959527463968938),(1037,175930249584669),(1038,14161502355),(1039,7505387856700126030729720984199195),(1040,109412682498185),(1041,13355909257),(1042,8781492451183856763022),(1043,1558314196654440474),(1044,9335124487216131956941),(1045,1099011914909311159),(1046,8590147606),(1047,30239925420054),(1048,842273746907775115),(1049,995401632333406363),(1050,73148203436467520950984854),(1051,71939166783244619765596315),(1052,576517383058546710),(1053,70374851567638),(1054,1067482319538315442),(1055,601710798849949524908637053062),(1056,576493741612023834),(1057,576493191252230170),(1058,626472622208496602912635904172),(1059,70372435574806),(1060,999917878962176135),(1061,8486502191785355919560),(1062,157236001693722),(1063,558510682875265076),(1064,15772475614),(1066,1121523315976691881),(1067,1071983720075288745),(1068,170430141227058),(1069,1071959527463968941),(1070,1139547611231781084),(1071,11585037213481465954351),(1072,8966158069546815512711),(1073,1035927978443661354),(1074,1558296054712582203),(1075,9298276039463033012434),(1076,139104933011692),(1077,8389353560),(1078,134156727763125),(1080,8781713157805590659276),(1081,576493741612089370),(1082,8590467132),(1083,16913211484),(1084,481935743770664974),(1085,1135043460169924701),(1086,1414166021082071069),(1087,1540287703315832914),(1088,133605831123122),(1089,40686628061198),(1090,9150454355355659116696),(1091,1842129483595890698),(1092,1842040971433844776),(1093,391859351834476554),(1094,70730203930502211538493454),(1095,76171477315273469722001586),(1096,8590467120),(1097,186368428949510),(1098,1396179110363324438),(1099,5030639290387257434695406313472150),(1100,19194306586),(1101,579424553117143850369313489030),(1102,8523395679382683443335),(1103,9003105606937009897652),(1104,70372435378201),(1105,73450729886136376067539078),(1106,968374537145409671),(1107,517946396431826966),(1108,9298253517067185127626),(1109,999917878962077719),(1110,133055739748507),(1111,4929195053208780138374133886337174),(1112,1666466560019808338),(1113,11437499296285878313007),(1114,472934039456940072),(1115,1139547609688015048),(1116,157240565358647),(1117,999917324843294803),(1118,104580717175522187203534930),(1119,999917328870269063),(1120,513457642158055442),(1121,139103053611165),(1122,1558295504352788539),(1123,8486502194534135013576),(1125,73148203422957272563351750),(1126,224851335962630),(1127,224851335962634),(1128,9187550532427432255689),(1129,1121529913046163637),(1130,1139547061408858292),(1131,1139544311555875029),(1132,1139531660594716760),(1133,842270998598467723),(1134,846853145309220565352855535686),(1136,139101979648157),(1137,19193749530),(1138,15973703895),(1139,1071983720075436198),(1140,9335146996966924705946),(1141,1540279456910983183),(1142,120409074057373),(1143,1585337445967921181),(1144,626471110792954175489398464668),(1145,11437823592292419944470),(1146,8523395679932774531207),(1147,170436315242518),(1148,102816082534539),(1149,68723839295536),(1150,8633918497494803005611),(1152,129205167038618),(1153,999917878961135639),(1154,981890282352779328),(1155,999920078253408331),(1156,9335052420824926757018),(1157,8191327264457543311495),(1158,71939646596776408078729384),(1159,8929061901822569136274),(1160,9187519002281500024982),(1161,1540294300318351379),(1162,136903762043084),(1163,8523395679932774801543),(1164,238052857880624),(1165,139103993299117),(1166,1139541013624946888),(1167,8966117539901095518355),(1168,574474002033427431583712354478),(1169,139104932823221),(1170,139103993299149),(1171,1572993),(1172,1089973926376145066),(1173,576524531696156754),(1174,1094498968694874259),(1175,842273746773524627),(1176,614091708850375690722106122392),(1177,175930249584699),(1178,10134610048),(1180,129205167079597),(1181,1094503914618151085),(1182,157233853972505),(1183,1067475172176052429),(1184,9335174031209609765079),(1185,175930249584693),(1186,73450914551756390441607324),(1187,6494033124652764741768),(1188,12765561280206009982991),(1189,30239724191769),(1190,19194404878),(1191,8191340768109532520602),(1192,9335169523761758757043),(1193,121510666248348),(1194,13208413748962376736809),(1195,157236001693710),(1196,540496284365783092),(1197,1581209),(1198,238050374803478),(1199,940873120095343190119008665689),(1200,8966117537701804040339),(1201,1121529913046393045),(1202,1094477525197996179),(1203,9150657044280013168838),(1204,9335169527061232910508),(1205,1094477524124123270),(1206,30239925411854),(1207,139104530170037),(1208,238047958712342),(1209,819746951604134034),(1210,131407344877615),(1211,12765561280206010277917),(1212,9150679564477508681926),(1213,102816082509963),(1214,68727597654041),(1215,175938773450938),(1216,40379195057655610229395774183107035271),(1217,119857237680263),(1218,224854087524358),(1219,1747432393037717551),(1220,222657211752454),(1221,1441222253865295925),(1222,1819489987075645487),(1223,120409073991837),(1224,133605831155925),(1225,1071983716719779975),(1226,129205167055002),(1227,8781695141208057569449),(1228,133603213615274),(1229,71939757254718455561928842),(1230,391859348613226506),(1231,12953428125),(1232,133603213394067),(1233,11678179456),(1234,1040428282691272873),(1235,12550750355),(1236,157236269916174),(1237,9335052420824927109274),(1238,1103514961828012178),(1239,6899861494274374975636),(1240,8523382168583801094294),(1241,98416425255046),(1242,8966135548799832473746),(1243,15503966254),(1244,8486502191235264069766),(1245,1094498968963571890),(1246,1094498968963571893),(1247,73450582456316567458594962),(1248,71939609680754869359984774),(1249,589329282504820461436558229638),(1250,1139544860774793372),(1251,111829918476942290041921591),(1252,1878064824006098994),(1253,576487143736950822),(1254,1396179110363324454),(1255,1049460773398061206),(1256,1071983720074961031),(1257,842273747645841542),(1258,1089992620221554834),(1259,139102986543277),(1260,9150625516330956480680),(1261,9335174031210079281335),(1262,190222692999197),(1263,70372435369998),(1264,8590319638),(1265,136352328212647),(1266,8781690634858845749382),(1267,8966189605742276296870),(1268,8966189605742343676070),(1270,1071985919098855629),(1271,995415378779332754),(1272,9335151482422194176171),(1273,139104597393580),(1274,71937949244090909535092874),(1275,9335124487216131694765),(1276,1139539913509036205),(1277,102816082665626),(1278,12550840490),(1279,1099011915781652655),(1280,1116978479696125980),(1281,9150566928850178768986),(1283,73450730043779953600913542),(1284,8634076146023963771018),(1285,136902151143596),(1286,16711688364),(1287,8670987648018593210506),(1288,1058473471284658342),(1289,1089973926375932050),(1290,138553096110173),(1291,10552672619533012271118),(1292,8486321992267675230262),(1293,8781708649256550097071),(1294,1071985916481233065),(1295,139103993290957),(1296,139103925870764),(1297,995413179554291858),(1298,67103352950441142543122578),(1299,1071953480082858119),(1300,792729753094504583),(1301,1071953480082710663),(1302,8670969634721742692491),(1303,1067475718978773158),(1304,954879131560116373),(1305,1071985366658310313),(1306,16912957505),(1307,914332989407846546),(1308,139104932954293),(1310,1558304301117038618),(1311,8191345281055680061597),(1312,4908912643605202259445476209877192),(1313,1094503917571219657),(1314,60755865109067949080404110),(1315,16913465473),(1316,136353804386393),(1317,8597218688323234226386),(1318,134704335896755),(1320,15772401839),(1321,1504330924509675534),(1322,8634098642579275219111),(1323,15503966383),(1324,104581381609640741120475162),(1325,1441220608355999797),(1326,999917878961627271),(1327,21475369020),(1328,1558295504352665629),(1329,130307833036971),(1330,9298276039463032750258),(1331,73146875099735434166681735),(1332,999919524135018579),(1333,13208386729564038815782),(1334,71939831077705953421156518),(1335,104581381609606656260014171),(1336,1558296054712647739),(1337,8781442908837834277003),(1338,9150657044280012767398),(1339,824254950284607626),(1340,9298230999068712468650),(1341,869293696008708268),(1342,1630361895557619754),(1343,1062978719843737770),(1344,981870491076845706),(1345,106115154428032),(1346,102816619511975),(1347,102816283811987),(1348,576510784042360857),(1350,130304678707373),(1351,6899906539067949793422),(1352,56524034368044644707819659),(1353,98967926169768),(1354,842273747646120104),(1355,138554706436213),(1356,981896331747737756),(1357,129205167063215),(1358,8965941876972686794890),(1359,15973335193),(1360,1558296054712459279),(1361,224852074258438),(1362,1841985993033531402),(1363,8191345281055143190685),(1364,1932092074401251350),(1365,16980459701),(1366,193530690732124),(1367,76473708729656273362313368),(1368,8154424767462272884882),(1369,70730720759141332610760839),(1370,1288079524898250777),(1371,9335169527061232910513),(1372,9298230999068712509610),(1373,999919527893614667),(1374,136901480054956),(1375,16711606444),(1376,70373710807054),(1377,102816082665619),(1378,106115154477228),(1379,119857236893723),(1380,1288149350664855566),(1381,8191340775257029165206),(1382,1094495120403939478),(1383,183623408468015),(1384,69521204589670402100715667),(1385,344407132494868182505236944501371737661596),(1386,1288061932712206361),(1387,8781447412438468468878),(1388,1139544311555645621),(1389,777516413555760094553181634604),(1390,1396172513025007638),(1391,19193520150),(1392,1292601818639646749),(1393,12483715223),(1394,400868196799823878),(1396,222654258888719),(1397,105564995961004),(1398,837769598330101899),(1399,8781492452833191387309),(1400,10589525541744317792315),(1401,1099011913835569335),(1403,8744797145060078903469),(1404,27180114013),(1405,8965959891371196276874),(1406,73451025034039356531531942),(1407,27381440605),(1408,616567893005273939377871536278),(1409,102816485163155),(1410,11289920815357093109783),(1411,102816284008587),(1412,86447346507247450219020379),(1413,8781708649254805168267),(1414,1914089222441812010),(1415,157242713522190),(1416,11677990938),(1417,14362542169),(1418,213858971246598),(1419,8389140539),(1420,626472622245376600054529712281),(1421,1035927981732978822),(1422,1071953480082833423),(1423,4827792911429812183138106617438374),(1424,532540),(1425,139104933011676),(1426,4722884429816101527578),(1427,11879317569),(1428,30239120113686),(1429,1932076679426187289),(1430,157233853874183),(1431,767614100285683728870908674075),(1432,139104597270728),(1433,950361788171845811),(1434,1089998668676251814),(1435,73451025250240728497700998),(1436,16980476085),(1437,13651108587333000773682),(1438,1878129702104432699),(1439,139104932937909),(1440,65289927079803932852248712),(1441,4722884455657577725994),(1442,157234122432526),(1443,70374851567663),(1444,157236270161967),(1445,842270998464036890),(1446,2064513),(1447,10134487087),(1448,69521204589670402100478086),(1449,3320675157441081655311),(1450,414381199000289302),(1451,1121523314097250473),(1452,8117409660680814149780),(1454,106114953126056),(1455,1094477525533655194),(1456,1425423),(1457,995398333932773533),(1458,9335115473419337425074),(1459,1071952930192834702),(1460,1071959527396843662),(1462,1094477525533565062),(1463,1071957328373555342),(1464,16711516313),(1465,589329584920792334981152489639),(1466,8966090515553142882451),(1468,12282331289),(1469,1441290429693689921),(1470,139104530284725),(1471,14631010331),(1472,139104597393589),(1474,128655343083563),(1476,1040455773166362759),(1477,102814874558598),(1478,981887535050621074),(1479,157240296693789),(1480,4464625525129271205906),(1481,157233854144537),(1482,15435751495),(1483,9150589446848315621466),(1485,1135043455740772441),(1487,16912711773),(1488,1117015313335664729),(1490,1585403418477854812),(1491,136349643440220),(1492,1630431714545983530),(1493,9298276039463033053394),(1494,157242377830447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48a112c22516b9 0x14c2188c2c10622 0x10a21e9c4d70936 0xc42213c8d713da) (w 0xf4c3e28225034e 0xe1c121824d09ae 0x33429e842712a6 0xe54093894506ae)) (q (w 0x89618b822303ea 0xaf440c824314f5 0x126c59c43118396 0x2d8c3f3835795b2) (w 0xc5c1128931057a 0x3340fa8395024e 0xc5c112816b0622 0xe540fa82230a7a))) (q (q (w 0xe343114127824e 0x13ec1ca816b938a 0x2712111c1f5024e 0x7d409384fb118e) (w 0x88c1ea8ad312a6 0x88e0fa812709f6 0x20620b5c4fb02d5 0x58c0de886903d6)) (q (w 0xf5414b80cd0fee 0xe54111853d02d6 0x5ae0fa812709f6 0xe24580898301b9) (w 0x269c4a989c508fe 0xa5414e87b70582 0x14c419f89150fee 0x49c27d839502d6)))) (q (q (q (w 0x45c09c416b83ea 0x1cac07580ed001a 0x206406640eb939e 0x1f8c12680eb0a7a) (w 0x298c22181ed0efe 0x148423a89f30ace 0x6aa075c4fb122a 0x2bac1618133026e)) (q (w 0x58c3898243052e 0x3ac25a84b70936 0x109448a852108f6 0xb02075c8c309f6) (w 0x1f143db85671066 0x230c23d80eb052a 0x49c27d816b10d2 0x15ea075c1f5072a))) (q (q (w 0x49e496842d101e 0x3409cc5d50859 0xe54111c86102d7 0x22940b5422581d6) (w 0x14fc1248225098e 0x26e2112c0eb072a 0x33c496889b08b6 0x2400587db06de)) (q (w 0x896075853f044a 0x25ac44b80d90245 0x218458c8b390272 0xb0e3c38429067e) (w 0x8941618443024d 0x49e075839503ea 0x74c3ee80cd0e55 0x15ec09c88a505f6))))) (q (q (q (q (w 0x1e1c093842500a6 0x3ac0fa83950492 0x22bc06d816a824f 0x1df45bc87db07ba) (w 0x1e1c4a988f10852 0xe5409381f51276 0x36c4c0413981d6 0x10b40298133026e)) (q (w 0xe5449d813914a2 0x228a09bc0eb024e 0x58c32c87e902f6 0x1df42538b39039e) (w 0x23c4214833f0672 0x7d4075893b0f0e 0xd5c15341398a7a 0x36c3f4868f02f6))) (q (q (w 0x4dc09c80530af6 0x3ac0fa8127072a 0x117c1ee83b6824f 0x24b449782890886) (w 0x254c5c6835901b2 0x4de3c38249138a 0x49c09b8b6309e1 0x3ac1ca824903ea)) (q (w 0x3ac0938395093e 0x2bcc1b78222824f 0x24ec55f413789f6 0xe544ed81370886) (w 0x3ae0fa80eb024e 0x3ac42588c71481 0x229406c800c824f 0x8a43a0413784fe)))) (q (q (q (w 0x58a09cc18304fe 0x1514319416b93fa 0x74e104869482f7 0x8e20fac5f50741) (w 0x13f43fb422380e6 0x8e617f83a2844b 0x1ab435888790d01 0x86010818e854f)) (q (w 0xb0e0a386fd0b69 0xc461da870d1449 0x165218bc2951251 0xce614d8317052a) (w 0xa821abc3c90bb9 0x704223435984ce 0x86c4c9820713ca 0x1840ab4387898a))) (q (q (w 0x7b40a0438d810a 0xe8e05c855a872b 0x156a1e9c7270295 0x7ec04980150086) (w 0x1c2c56f814903fa 0x2220fdc0770de2 0x2440a3438d871a 0x29ca048c0b901ce)) (q (w 0x3bc05a43dd8016 0x50409f839104c6 0x2c16082bf0092 0x6cc4214049822e) (w 0x45e2a488d881df 0x11b2131c07916d1 0x60c2364391898a 0x109e08e8432884b)))))) (q (q (q (q (q (w 0x10fe11981010ebd 0x14ca23cc35507d1 0x27f449444938712 0x128611986b2893f) (w 0x7860f081db056d 0x220a253c4530885 0xfe44d5831f01f6 0xe9c16186ac89e3)) (q (w 0xe9e0e08b668587 0x151629e86250415 0x196a2a4c9270e45 0xc9c29245619392) (w 0xc043c2840d07d2 0xc842ec865b0c82 0xbc044430186aa 0x102421b432780f6))) (q (q (w 0x15ee2b185488a4b 0x22409a801f01f1 0xa9a00fc02f0116 0x1154290405180a2) (w 0x6f410c881888ab 0xd661ac85208b2b 0x81a2dac1eb1535 0x94a010c2090042)) (q (w 0x3ec3d445d5815a 0x9642ab45d9905a 0x72c26185ce8aaf 0x29f426583e88c17) (w 0x55411344cb8642 0x184e59c88d48c1f 0x24a2311c1991169 0x38c511463382c2)))) (q (q (q (w 0x140c15f853309c2 0x52c0638aa28c6b 0x1dec558466d8292 0xdca33ec2bf09ca) (w 0xdce1c483f10156 0x25c1bc80410bad 0x4c2ff897710ca 0x20b439185630292)) (q (w 0x1eba347c80b0202 0xadc01f80130362 0x1c8c2b1882d0292 0x2a4a0d8c65b0b7a) (w 0x1c2e17882b78342 0x440ee825d0f5d 0xbb404880e7032e 0x15aa008c14b01d2))) (q (q (w 0x28dc1fe40918882 0x28840b140e987f2 0x5d454281cb037a 0x9760c08450832f) (w 0x83c10c86f70d81 0x1340de868d151e 0x9745c58ac3001a 0xfe60cb86eb0302)) (q (w 0x38c3748a970b65 0xa0413382850d82 0x1b4c207868d0dd6 0x58c3bb800d023a) (w 0x1bac0ba83f9152a 0x9745c5868d032e 0x17fc23c40e38302 0x6ec39183210d92))))) (q (q (q (q (w 0x1b8407d811f0da6 0x1b9c26284c308a2 0x164400580070fd2 0x2244360419781c6) (w 0x65c103820f0c4a 0x38c0e4827f0476 0x189454882c0832f 0x9fc11d8197124e)) (q (w 0x2b120cbc1c901c6 0x8ec302853d0b2a 0x18e4072425d8516 0x20921fccab70cba) (w 0x91c006823b00f6 0x392207c0e3032e 0x249c32e8639108a 0x103c26184c504ba))) (q (q (w 0x114611480e30fd2 0xfe407d88990409 0x158c22881bd0582 0x103c26284c30e46) (w 0x8ec11480e30fd2 0x28a21fcc25d124e 0x1b044938891041e 0xa3c0b181bd04ba)) (q (w 0x91c006823b07f2 0x25a20cbc0e3032e 0x65c13f423b9556 0x4417440e381c6) (w 0x15bc2b185cb0023 0x1c8c387882d007a 0x65e36089270f3e 0x1b2410281c9026d)))) (q (q (q (w 0x65c3cf83c500d2 0x38c13c827b016e 0x1ba414389270342 0x9765bc81630cea) (w 0x65a1fcc1c913f9 0xfe409b86c9078a 0x2dc374825d0502 0x19d4071827904f6)) (q (w 0xaf20cbcabf16f2 0x38c13c8197037a 0x65e18086d281c7 0x1aca12ec9270cb5) (w 0x210a13cc6d3021e 0x2b8455a43018466 0x14f410c8aee878b 0xad4163815a87f3))) (q (q (w 0x31c03682310ab2 0x161441681490186 0xb94493853b0aca 0xb94493889082b7) (w 0x5640ee81b0881f 0x51c061840f02b6 0xb94493853b0b0a 0x9bc15582e882b3)) (q (w 0x56e17289270326 0x2c08e881d1411 0x8240cd87208363 0x286a0cdc1cb0986) (w 0x249c5a742ab8986 0x223436944518d2a 0x202c534839e88f3 0x37a2b7c65d0be2))))))) (q (q (q (q (q (q (w 0xdda06fc91507ae 0x1f34369438b8716 0xb7c17545b38dc2 0x1e2c56746058d82) (w 0x1ee416046f795be 0x1c9e29e81cf0e27 0x1ef202dc05b010d 0x1e845414729924e)) (q (w 0x72c53f47598516 0xa041fc81628eef 0x3aa143c759050e 0x19121fcc53d11ca) (w 0x292427386458a8e 0xa04284828907f2 0xa062988535080a 0x1fd426e83eb0c8d))) (q (q (w 0x5241c184868c8f 0x1bec40585150e5a 0x197429d87030b0a 0x82403486b30a8e) (w 0xfd410c81e70512 0x148c143853d0502 0xa1c35942818dd2 0x9dc0e0832e890f)) (q (w 0x14f42a282090306 0x1b1c197c21902c2 0x1c8a363c2810512 0x291c03482e185c2) (w 0xfd424386c70502 0xa245cb44878d2a 0xcd2363c281148e 0x28c399840105f2)))) (q (q (q (w 0xdc4125827f09c2 0x267c50a8431070e 0x13c202807b001a 0x86429e82070382) (w 0xe1e0b081830a8a 0xa2c1408a470e45 0x267c50a477d8ac6 0x10543c886648f0f)) (q (w 0x1b342798a1705fe 0x2e843c38431133e 0xa0436383870512 0x7c424382870efa) (w 0xcbc3ff42878516 0xa245d0828700d2 0x7c41458281090e 0x11e2140c75907ea))) (q (q (w 0xa1e375868d00ee 0x2a02144c4090735 0x1a52197c76b160e 0x13145b443878436) (w 0xfd603480770d2a 0x10560ce87a902c5 0x279400389d113e9 0x161a23cc183098a)) (q (w 0x159a243c16302ea 0x9c3f444f389f6 0x117445140278052 0x9fc216877b0f5a) (w 0x117612480090e1a 0x2cc2363c1570115 0x10da282c2f70a0a 0xd8c4d546cd8782))))) (q (q (q (q (w 0x107441a475985ee 0xbec48a890a8efb 0x21401781568f0f 0x1ce40ff478b810e) (w 0xa04493473980ee 0x1be621886f88f1b 0x27a23c8c4fb09b9 0xfe432347af8982)) (q (w 0x1ef62a188ee8c8f 0x14923e2c4c51325 0x13144cb45258a86 0x1f6e2a381208faf) (w 0x1caa304c5430c11 0x16d43bb472b85ea 0x1dde17b88c68b6b 0x7a3f1c0ad15a1))) (q (q (w 0x138c33e401f829e 0x1816493860489c7 0xbaa1f7c3ef0ef9 0x172c175c2e5124e) (w 0x1f6a33ec14b0de2 0x10c43ac477d8a1e 0x1f6e1e086448eb3 0x8e23f3c11f11b5)) (q (w 0x83c58e42398196 0x87c0598a928feb 0x2060a780810286 0x3e6031870901f1) (w 0xaf415f8081026a 0x1dc34a814f005e 0x20606a814900d2 0x4d614981510e15)))) (q (q (q (w 0xb63d082810059 0xa062c485a5042d 0x1a403b84850d29 0xb6145802c890b) (w 0xa2e35d89050725 0xb5c11589590a55 0x1a741e583c90076 0xee2a1866f0d0e)) (q (w 0x14b416b87cd0d15 0x29642a184370076 0x1bc43c287710c0e 0xa2c564802d0afa) (w 0xa9c5638a150992 0x66e3dd819a8077 0x7ac55c87c302c5 0x7343dd87810dfe))) (q (q (w 0xe44006818302f2 0xdbc1d584df1712 0x14f41fc88150882 0x66e0cd8a0e839b) (w 0x27e40488aed14c9 0x58c4ec81c10b6a 0x14b42e642a78882 0x1cb216bc2cd05ce)) (q (w 0x283a173c2cd15e2 0x12fc43843918e4e 0x14b655c82088727 0x20841c645898f76) (w 0xa9c12780cd005a 0x7ac00587bb0e4e 0x22a425f833302ba 0x258c44082f70e3e)))))) (q (q (q (q (q (w 0xbe4218887111ae 0x268c1db42a78a7a 0x1c3dd830f0412 0x12fc0f581e70ad6) (w 0xd9446b8963148e 0x14f417c843110e2 0xa9e4c882f7054e 0x1a7217ccb4f076d)) (q (w 0x15aa1c6c66f017a 0x19ea25fc53d0e26 0x1b522d2c6ed0f62 0x1736204866f0f62) (w 0xedc01180291049 0x2c6c40c468781aa 0x340e4853d0b22 0x1f8c29e80cd0d0e))) (q (q (w 0x190c2e685a48d0f 0x2e942d2ca470e1e 0x26d438786070d0e 0x13742738963148e) (w 0x1f8c46b843106ca 0x17364c882f71102 0x1c42343cba10e21 0x21ec34384091736)) (q (w 0x291c3878607174a 0xa4003854e8d0f 0x35c1db830f0046 0x17341248687019a) (w 0x258c4c882f70a7a 0xd9426e84e71102 0xa9e46b8431054e 0x14f40c1828d14e9)))) (q (q (q (w 0x173615380cd12c6 0xa8e23281a90545 0x1b5c35b868f0d25 0x17344f182a28d0f) (w 0xa9c4b188810a7a 0x291c2d28ba68547 0xd9426e84e712c6 0xa8c153c8d70862)) (q (w 0x49402381428547 0x10c401d40478252 0x183c066403b85ca 0x5460a88768824b) (w 0xa8e1518125054d 0x181c2fc88bd14dd 0x14e450a8a03174a 0x11b44e08179039a))) (q (q (w 0x291c398834d0756 0x10c429e88670a1a 0x1fba153c2490546 0x16960bc87d7034a) (w 0x270a2e6c53d107d 0x17340b182fb0336 0xa8c218853d13ee 0x259c1db419b8492)) (q (w 0x14cc17d84d9060a 0x1c4237fc3f90a7a 0xc8437b47138796 0x1a9436a86e3017a) (w 0x2db434846e38e26 0x1a5438986d50816 0x137427386750dc6 0xbd438f82fd0756))))) (q (q (q (q (w 0x10c429e87a10dfe 0x66c126824901ba 0x66e16c82a70546 0x14f44e085950541) (w 0xa9e124885502c6 0x1644389c2870d29 0x16541ac445988b2 0xeac3c88459121a)) (q (w 0x14e42e682a70752 0x23440b1873105f6 0x10c429e819b10aa 0x1cc20cdc2490546) (w 0x58c29e80cd04c6 0x278a153c19b10aa 0x33429e85910b2a 0xa9c0cd873102c6))) (q (q (w 0x14f40cd80cd0b4a 0x1f5c0d289a48337 0x8a43b08ade834b 0x14f42368165017a) (w 0xd660308084854f 0x24435089dd0cfe 0x7f40ff820f035a 0x15f42c087850eaa)) (q (w 0x3ec5ac43a98d3a 0xea44d481490cfe 0x10c4153869d07ea 0x11b40b2824907f2) (w 0x79458742a78a7a 0xea44a681408753 0xea44d486648753 0x27741ac86648753)))) (q (q (q (w 0x83c0d680910ce6 0x1e143aa81fd03fe 0x1dc1d4857d0b02 0x1c1fc82a70cde) (w 0x93415180b513a2 0x5940bf81630036 0x1a5429e830908da 0x10c40cd8b89019a)) (q (w 0x66e546853482ff 0xeac231851b09bd 0x1434153c53d09ca 0x11b40cf81630336) (w 0x139426f83ab08c6 0xa8c1fc853d02fe 0xd6620486ea82ff 0x1e14370862d0da5))) (q (q (w 0xd343d086b30cb6 0xa9c532891b0862 0x118c236819f02c6 0xfe429e84e50756) (w 0xc35942a782fe 0x11b21d4c6d30dc2 0xeac1b7824f04ee 0xfd629e817f054e)) (q (w 0x12ec53a827d0dfd 0x13ec29a815d0a7a 0x146c232427d87f2 0x137413b853d08b3) (w 0x9f4157816284ef 0xa9c15182770a1a 0x19d213bc3f509ba 0x7540d286950dc6)))))))) (q (q (q (q (q (q (q (w 0x1d3c56441a58f42 0x275c0b1427d958e 0x239c23282fb0352 0xabe15183f90a7a) (w 0x74417e80910349 0x67c0bc8463019a 0x1bfa0cfc53d02ba 0xabc0cf816313ae)) (q (w 0xa8c1fc843109f6 0x29400584dd09ce 0x5fc1fa8277136a 0x285401d419f854e) (w 0x1fc0f741a580d2 0x8220f7c20100ff 0xfe429e81ef0dea 0x6920f7c431066e))) (q (q (w 0x1edc0f682090282 0xa8410c82f103de 0x6241fc84310a7a 0x1b043ca8740834b) (w 0x7b65a686b3158e 0xa740f680650281 0x1961fc8431034a 0x62403281c10121)) (q (w 0x58c17d84590862 0x67c433885511a2 0x24005877b013e 0xfd426e8277136a) (w 0x14f40bf82a70452 0x11f443840658546 0x2a2433a409180c6 0x5fe35186d30d66)))) (q (q (q (w 0x6965a6819f8862 0x58c0f6c1c10041 0x10c41c881a483df 0x7be29e81ee8403) (w 0x1b4c35982e70d81 0xcf425142778dd6 0x2ae2153c53d0686 0x802157c53d056e)) (q (w 0x19415781ef053e 0x6b45a688628403 0x19429e815d14f2 0x692157c2010d2a) (w 0x58c0e281a5819a 0x15ac393817e87eb 0x80406682af07ea 0x2e9a0bfcb4d0862))) (q (q (w 0xe4c1538141142a 0x3340e282bb016a 0xdbc39383910ad6 0x29942868867113e) (w 0xfe4218853d02fe 0x2af20bfcb4d0546 0x20ac2b58733038a 0x55c0d142018e4e)) (q (w 0xa9c3dc87bb0282 0xfe429e839303a2 0x80406680b5005a 0x10c4151817f125a) (w 0x55c17a80188347 0x79c094814110e2 0x5740f181c703ca 0xb41fc853d0346))))) (q (q (q (q (w 0x24b410080cd016a 0x6621882a302fe 0x12c0a08157010d 0x12ac55c87b90f76) (w 0x33405a80190ad6 0xa8c1fc84310a7a 0x660bf802d125a 0xde56480370291)) (q (w 0x14b2025cb4d0e49 0x1a42ed81630382 0x5fc29e804b006e 0x12e21880190722) (w 0x502043c7b90251 0xfe405a804b0122 0x14f449680870546 0x5fc00c84310722))) (q (q (w 0x7042c4856a8097 0x64025828d02c6 0x66218853d02fe 0x12e1b7824d09c9) (w 0x9da043c79504f9 0x2d634a809180ee 0x8320bfc04d0251 0x1a520d1c54f037e)) (q (w 0x71e0c081ad0e72 0x67a0d1c53d0345 0x228435141d1924e 0x1cec33a42018cea) (w 0x26c1bc88c084fb 0x1024292881107ce 0x1b8437586d30642 0x196c39187850c1a)))) (q (q (q (w 0x10c41cc84c9169a 0xfe429940198032 0x1522157c019054f 0x6842438695070a) (w 0x10c40ae802d0a7a 0x158c39686d2870b 0xe4e218878d0e46 0x1aca1fac725006d)) (q (w 0x1f721c9c0690726 0x14f41c98209019a 0x14d40f587b7005a 0xe141fc8b2302c6) (w 0x11bc0ac43858032 0x1b0437482790a26 0x1c0c35986db0d46 0x19427386e10cba))) (q (q (w 0xe1444f84fb0f42 0x8021c9c4310032 0x16bc13c859b0682 0x1e8432d87850d66) (w 0xe1444f84fb0726 0x1a3a1a0c4310032 0xf1c3e543858816 0x1ba4170883b0e22)) (q (w 0x1e8435986a30da6 0xe4e218889f09ce 0xb8434a80690bb5 0x1e8436986b3168e) (w 0x10c443884b702c6 0xfe41c989250a7a 0xfe459180190682 0xfe459143418032)))))) (q (q (q (q (q (w 0x25b222cc0190727 0x2b5c3ad446380ee 0xb161628123009a 0x5dc018807b0055) (w 0x14f416281c9001a 0xeb41a0804b0862 0x33415784d90756 0x3ec44c802a858b)) (q (w 0x2db415f81770062 0x249c3918563058a 0xd0406683ab075a 0xc614c82af09b2) (w 0xd0402584311719 0x3ec493820082ef 0xc40bb8885057e 0xabc26c84590682))) (q (q (w 0xc40ce87e88063 0x2bf2018c341075a 0x73c25f41778a7a 0x1c18782f5097a) (w 0xbec1a180848403 0x80439883070046 0x139421880650546 0x28ac1ed42018682)) (q (w 0x201427282290a7a 0x3410083b70682 0x372151c3410096 0xa8c0038591019a) (w 0x69c29a8201076e 0x641fc81a1033a 0xc4402815d0096 0x1c4437440318682)))) (q (q (q (w 0x137427383bd0f42 0xc60188459074a 0x58a100c2490549 0x80606682010336) (w 0x92429a81eb0041 0x8040b1819b037a 0x641a084590062 0x661fc853d00ca)) (q (w 0x291c16080fb1621 0xc410d885a8063 0x135c29981630a7a 0x58a018c3f90032) (w 0x14f442d80658436 0x267c54c420182c6 0xc4c17c42a38862 0x12e448a852108fe))) (q (q (w 0x11041508b4d0546 0x92426d81630a7a 0x1a5406680310a66 0xfe400c84d70402) (w 0x1b4c20485b28063 0xc421880770dd6 0xb0407d82010d2a 0xfe400c84d70a66)) (q (w 0x10c45d486d28063 0x33434a87630c52 0xc40d681c5037a 0x6412481630872) (w 0x8060b189390063 0xaf40de80cd0541 0x1382151c1630062 0xd12157c51d074a))))) (q (q (q (q (w 0x1384290836508ea 0x1de419b844307f2 0xaf40f281e70862 0x1c344b942c5855e) (w 0xbe629e83b708d6 0x146c17c83050689 0xabc16284d509fa 0xaf419b81e703ca)) (q (w 0xa8c2ca80cd0ef2 0x58c01884310a7a 0x64100844307f2 0xa8c5238b4a8547) (w 0xc40cd82bf01f6 0x1c4a151c3f902c6 0xa8c4308b8b065e 0xc40cd8431057e))) (q (q (w 0x80422183f902c6 0x2cf42be40318032 0xedc35980b70586 0x1f1422f800d06de) (w 0xa9415785450ece 0xb429e803b00d2 0x110c0b182190062 0x8062188a150032)) (q (w 0x1d9c00680ed16e9 0xa8e0b1853d0ed2 0xa8c157c06907e9 0x10c4018845f030a) (w 0x64221829d148e 0x291c157820a830b 0xe941e7888e8547 0x14f40c282a2855f)))) (q (q (q (w 0xa7421882190062 0x80414e82af02c6 0x11040f74185811e 0x58c10c818503df) (w 0x1e7a0c2c02d0032 0x1b5c1c680770a86 0x158c23b86968403 0xb4151c72305c2)) (q (w 0xb403b8201169a 0x61406686950862 0x183c01d41858062 0xee2188a1500d2) (w 0x151422f8877076d 0x8640f784430076 0x29400c84db02c6 0x6140168031049e))) (q (q (w 0xc40d28431142a 0xee0b1899f005a 0x3d418280ed076d 0x140422182fb054a) (w 0x2c8c25b84bb09aa 0xec3a885350a66 0x640b183f9005a 0x117c49a83b68077)) (q (w 0x28bc26a87090412 0x14d429984bb0f6e 0x33401d89270a7a 0xfe400c81630886) (w 0x3b60b183f90636 0x27409f83dd0019 0x1a3207ac14f00c2 0x5ee37086c102f6))))))) (q (q (q (q (q (q (w 0x1f1407a86d30dd6 0xfe429e821b0886 0x58c01d80cd01da 0x7ba076c4310032) (w 0x58c06680ed0436 0xc413b40ed8032 0x18aa07ac4310076 0x19ec53e80bd12ba)) (q (w 0x1b5c35386b70dca 0x2f42048806830b 0x1a8c33a86d30dc2 0x8240d681850d66) (w 0x10e429e80f500d2 0x86c0f7803101da 0x3d600c843102c6 0x249c03b82a30401))) (q (q (w 0xc421880f50d2a 0x110a07ac03b01da 0x19ba0c2c3f91236 0x1a5403b86270546) (w 0xf2c08b86c0834b 0x1b5454486a483df 0x7be49381ef0d6a 0x13dc2af85cb02b5)) (q (w 0x43c0ac865d0e1e 0x19a433c83210262 0x19cc335866f0cce 0x10e40c2844103de) (w 0x640b18b23124e 0xc401d80ed01ea 0x1f72076c43107f2 0x121207ac3f91646)))) (q (q (q (w 0x19ec17382d7041e 0x616335866f0cd2 0x7be10782d70dd5 0x7be0f78729070d) (w 0x52403b83870909 0x16ac11b8ada8403 0x15342ac89870b32 0x83c242814b0176)) (q (w 0x42c24181d70a7a 0x23ec166898b020e 0x1b5c35686bb0402 0x158c38785cb0a7a) (w 0x249c29d85650e46 0xb840f784848403 0x80435989270a7a 0x9a429e84c9030a))) (q (q (w 0x616221843101ea 0x1a403b87830d29 0x1b4c16b82e7041e 0x2c743e641ef8a7a) (w 0x1a5408781830436 0x7bc39486bb0d7e 0x1d0c09b41ef8a7a 0x86c0278207035a)) (q (w 0x1a52100c53d0306 0x102435d82010752 0x9a421884c903de 0x1bac22086b30892) (w 0x14207ac0f5030a 0x3cc0a0828b010e 0x6b40f28309076e 0x86c0278207001a))))) (q (q (q (q (w 0x92c034817f0a5e 0x1dac0d184d709b6 0x14f42208af70306 0x35c06683f90862) (w 0xabc17b8b5080a3 0x92c27082910a1a 0x3d402880d706de 0x58c018803b01da)) (q (w 0x249c43a40878032 0x7be10d818c830b 0x86c0f78a77040d 0x14422181c10496) (w 0xec07a853d019a 0xc400c80ed02c6 0x21c0f7800c8403 0x110c0668201114a))) (q (q (w 0xec07680f500a2 0x246c00c81630062 0x3b407a80510886 0xfe40b180310076) (w 0x2a7413f40318032 0x14f40ba8b6f0cb2 0x14f4513403b8062 0x2a6c1fa4051843e)) (q (w 0x2e2c4b24087924e 0x18c38440ed8396 0xcc0a7809d1682 0x10c404380ed03a2) (w 0x144006803b07f2 0xce018821f031a 0xcc034819d0415 0xce018821f0a7a)))) (q (q (q (w 0x247201dc3cd0449 0x13ec42e803b08f6 0x2e6a01dc03107f2 0x1a8a043cba105ce) (w 0x1dc493867513be 0x3b601980cd0d2a 0xfe437486fb022d 0x1a5407680cd0e52)) (q (w 0x114207ac03b0066 0x3b4018871b0066 0x5d4124809082eb 0xcc34a80ed01ea) (w 0x14cc04840338862 0x1fa426b84870d2a 0x10c429e81a104fe 0x110c0be815d07f2))) (q (q (w 0x24601880190066 0x2441d881a908d5 0x110c018853d02fa 0x1a5a048c0190066) (w 0x3b634e86a10006 0x19bc339810f02b1 0x2a2435940f58cd2 0x1a8c49380f50da6)) (q (w 0xc421881910d82 0x33207ac0910066 0xc429e80f51466 0x158c39b40f58066) (w 0x5dc10580690e46 0x3d4493853d043e 0xc4019844302f2 0x8a42e241598032)))))) (q (q (q (q (q (w 0x157c53e81f304da 0xfcc2be857f0c32 0x19d43518bad017a 0x10c436086d30dc2) (w 0x249c018815d0872 0x1a5407a80190066 0x1dc0488159019a 0x1712019c1590d2a)) (q (w 0xca048c53309ae 0x2c7a07ac0310532 0x57429e844314aa 0x1e8407a819e82b3) (w 0xee01d8033005a 0x14cc29a84d71079 0xee00c83f90076 0x2acc5b6859b05b1))) (q (q (w 0x87452a89a5155e 0x10c4299809109f6 0xb4018815d07f2 0xec22180f50066) (w 0x8740ac40918032 0xa6c3d081a482b3 0x2440ac869501da 0x132401d84430892)) (q (w 0xb401880190862 0x2e9a00cc0f50066 0xcc07a84090536 0x1bac0188019169a) (w 0x6600c84310da6 0x2db40a1802f01f1 0x6405980cd07f2 0xeb4270402f829e)))) (q (q (q (w 0x6411f876b04ce 0x1e7c08682228063 0x2f4544882d108e 0x150c1c986ea8067) (w 0xec29986ec8077 0xee2a3854307f2 0xec27f85030dd9 0xee00c85430a8e)) (q (w 0x1b5c12b84c90065 0xcc092867a8067 0xfe421885330d4e 0x64133803b0032) (w 0xf2c43586d28067 0x10c414a86e90cea 0x209a019c0330032 0xb0c01b8145068e))) (q (q (w 0xee39185ff0ac6 0xce01982930031 0x10c401989270075 0xec36940918da6) (w 0xdbc5c6403b8d0e 0x64218824309c2 0x285404886868167 0x249c1fc84310a66)) (q (w 0x1812048c0b30066 0x244281870f0b96 0x83c01989270032 0x2ce06880ae8123) (w 0x724343817b0da5 0x1f1400680790412 0x3b650a89270886 0x73401081cb0075))))) (q (q (q (q (w 0x249c00c815f0a7a 0x285404880cd0066 0x912010c431054e 0x3b201dc01906de) (w 0xcc218853d0042 0xec1538091019a 0x8413084de8043 0x8600c82670032)) (q (w 0x206c58483cb0cd5 0x172c2b18b9b1402 0x249c38787231016 0x8401989271406) (w 0xfe44b78431142a 0x25241c640918032 0x1bc42fc82c3006e 0xd341748b8d0b96))) (q (q (w 0x84019892709c2 0x285400c84ff0076 0x98421880910726 0x2441c982df0032) (w 0xf141a6886c8077 0x1aec33586830d8a 0xe4c01d84ff0d32 0x6421880210122)) (q (w 0x2a8417040218066 0x4c416b86b48077 0x3b613080188123 0xe32023c0470279) (w 0x5241a388270102 0x2041f386d68103 0x158c0a4882d068e 0xd641c640818e46)))) (q (q (q (w 0x20441680b7005e 0x1de4006825d0f0a 0x3b415f80fb0226 0x844b78033124e) (w 0x8621883f90032 0x17c28387cb1059 0x8420484070d4e 0xcc49387230ac6)) (q (w 0x10c41fc801912de 0x1b5c49986ac805f 0xcc1fc896f0d76 0x20601084310032) (w 0x13841a682791019 0x77c325862281eb 0x14a404883c70a26 0x249c35486b70d6a))) (q (q (w 0x95c27384ff0076 0x249c405870f0c86 0x172c040802f01ea 0x97438787850ee2) (w 0xfe44b780ed124e 0x8421880190066 0x5ac0e380528043 0x9fc0b2816102be)) (q (w 0x64010823f075a 0x16144998506805f 0x21c21b86110ba6 0xbb43a58ba48067) (w 0x2294006818d041e 0x11cc01980770d2a 0x137c221836f0506 0xfe411f82670a66))))))))) (q (q (q (q (q (q (q (q (w 0x843c68019050a 0x149c37540338862 0x21ec59084350e22 0xfe413385330066) (w 0x843c68019050a 0x25f433540338862 0xcc35d86c50d86 0xa1401682830862)) (q (w 0x6401082670a66 0xc405a403387f2 0x14cc01684310066 0x64010826707f2) (w 0xc2017c02f0063 0x10c41b7802f171a 0xbe0108019047e 0x8fc017826709c1))) (q (q (w 0x100a00cc0190042 0x12aa010c3ff13aa 0x7d2017c4a30f6e 0x1a7a018c5b705fa) (w 0xe7417f80338196 0x2bfc21b403b873e 0x21e10182c08103 0x2e32048c0b7108d)) (q (w 0x13ec3fb40b58e1a 0x1a403b81d281db 0x157c44a40f58a7a 0x59459a40f98afe) (w 0x2a404f813a8227 0x123c34e413b84aa 0x3b6076816282b3 0x281a0afc2cb0f55)))) (q (q (q (w 0x1c2a0b5c0090032 0x5d615f82c10486 0xc1452180a711cd 0x29e26084410032) (w 0x14fa0bbc4230bbd 0x150c329417b8032 0x1ac421d86ae82fb 0x64650c86a0831b)) (q (w 0xb041f881331389 0x1dfc1c480ad0e7a 0x1b9c59184fb0f22 0x1f6415087a505e2) (w 0x7ac0f3815d02c2 0xe241f88428833f 0x279a0d2c53309ba 0xdac45f41c78982))) (q (q (w 0x10b434c41cd8862 0x23120e9c95703a3 0x2453341df86aa 0x7ce5d5884883df) (w 0xbdc1e683651095 0x2f437e41f58032 0x88e22a83b28403 0x1ad2112c4c50849)) (q (w 0x2ae454d4245962e 0xb02127c1cb0986 0xbf40894135826a 0x9562108aa68227) (w 0x1772133c0590281 0x9b61ab880b080e 0xfa213bc2131121 0x17fc084882d012e))))) (q (q (q (q (w 0x101408b428b8e46 0xa8e130876a8543 0xe52153c3a306ad 0x97c38a42af872e) (w 0x1c7428981dd078e 0x172c32e870305d2 0x60c3be42c58e1e 0x249c32442d78302)) (q (w 0xb436042d985ca 0x3406787dc85cf 0x2cda0eac02d03aa 0xc7c40f42e98982) (w 0xbe6016844e85ef 0x16a20e3c1c70dcd 0x12d4373431b880e 0xace0d982b2865f))) (q (q (w 0x53219bc9bb0dcd 0x283407d80690f42 0x5ec016844f0b2a 0x2d7c5138730829b) (w 0x20640e4814d057e 0xaec31a8162829b 0x82a1a0c415033a 0x20640bd8341029a)) (q (w 0x13457d414d8b2a 0x1361018087057a 0xac25e82f50615 0x1dec271800d0a6a) (w 0x291418540878576 0x21c15f87310056 0x6743a4802d01c2 0x72456c8163034e)))) (q (q (q (w 0x58c0ce804d040a 0x13143d68ad91536 0x2c8c1b987908057 0x1344ad87a4809b) (w 0x1eb401581bd0582 0x1d240a6402b805a 0x27c2015c02b0b2a 0x8640b189990a06)) (q (w 0x8ea015c02b043a 0xb419c849f0396 0x6f4319404d8056 0xae016802b009a) (w 0x19d4351842b1295 0x6c420c853d11ce 0x136015802d0d2a 0x131c59a88230109))) (q (q (w 0x1f402684330a7e 0x70c0158009088e 0x146c29a81c503ca 0x79c46a829d0e7e) (w 0x284c004818902c2 0xac016863303c6 0x2d94219404d82ba 0x3863af86a2810f)) (q (w 0xf0c3ae81131295 0x1a5401686a30cea 0x1b24043853f098e 0x1cfc28d81c50056) (w 0x5840f388d5053a 0x18cc02682bb01f6 0x13ec3d2404d805a 0x1a92043c02d0e7e)))))) (q (q (q (q (q (w 0x8a427387db0ebe 0x3ec20282bd0a62 0x1d44385829d03d6 0x58436482f102ea) (w 0x44e0aa802d009a 0x8a416080fb01c1 0x1340898087057a 0x2834026c02d0d92)) (q (w 0x6b42af88f281c3 0x5b40a5859d0afe 0x304351411380ee 0x1e644f0414d8cea) (w 0x16145c941758d2a 0x5d417f83a10bee 0x1b240708a490d2a 0x19c20bac2f90056))) (q (q (w 0xac34a81750226 0x292441c411385f2 0x3843c782f90d92 0x44e01681130d3e) (w 0x11a20bac02d0d45 0x8a426b82710062 0xc62e289f30476 0x126c23382fd0cc1)) (q (w 0x13043d7849f0c26 0x6740d487a10062 0x17640b14031805a 0x292422780310f42) (w 0x134070811302ea 0xae01686c90056 0xae015804d0e91 0x2cfc17884f31251)))) (q (q (q (w 0xb45c28b4d0f42 0x1e22018c1ad124e 0x4cc48a81a5094e 0x13ec4348b23067e) (w 0xb0459f892902f6 0xb45a687a10056 0xc40d6804d924e 0x150c3534031970a)) (q (w 0x1fb2070c927005a 0x2cfc49489ad0016 0x13cc493802d0ace 0x44c59f82508227) (w 0x249c01687a109e6 0xed2089cb4d03e2 0x30436489150032 0x122c31585b904e2))) (q (q (w 0x1cf405687910872 0x12b43db804d15c6 0x8a45918869067e 0xb435186e104c2) (w 0x1e8414e86750536 0x54c4a94189924e 0x14f4218890d061e 0x147428d83b7076a)) (q (w 0x1c343db873f0a6a 0xac18b81630012 0x111c12882530baa 0xb43d0829b0312) (w 0x984178803103e2 0xae2089c113124e 0x118c07041898202 0x249c523829d0cea))))) (q (q (q (q (w 0x1b9a070c2290226 0x17fc538411389ca 0x249c0bd802a833b 0x249c14d87a0834b) (w 0x75c1158280834f 0xf4c0b381630d66 0xb9405e896d0b3a 0x249c01686a30062)) (q (w 0xa7459f81a70cea 0xc420d3c9270f42 0x21c29a851d115a 0xafc2e281e70e7e) (w 0xa740d3802b057a 0x7c4493802d0f42 0xaf2043c53d01c2 0x242434641a791fa))) (q (q (w 0x1dc0438b4c8353 0x70e28781f8810f 0x159a0fccb7308c9 0x70c36d81f90a36) (w 0x1b9c043802d0d66 0x3840d384f3088e 0x2d420d3c92703e2 0x243405a89531306)) (q (w 0x147428d8133115a 0x1cfc2238b650336 0x69415f853f03ce 0xa6c016802b057a) (w 0x3e410040b5924e 0x10c43698133817a 0x5ec373853f0337 0x249c14e8675010e)))) (q (q (q (w 0x16c42de8188834b 0x6260608233112a 0x10141f585fb0da5 0x1d1c591853f069a) (w 0x6240a9868c8387 0x1b2406081c30dce 0x19d405a86b3034a 0xa6c14a829d02c6)) (q (w 0x7c449381a705e2 0x1b8404380e10062 0xc40ba89268063 0x1b9a018cb4d0f42) (w 0x267c4a940878e8e 0x168c29a851d024e 0x249c0188b4d10a2 0x3065068926816b))) (q (q (w 0xa7433a40b5816a 0x2d425b80c081c3 0xc5a05acb4d0062 0x66c3598127838a) (w 0x6433a86e70182 0xc40f880b5019a 0x2d6493802d0d46 0x168c27d802d024d)) (q (w 0x273459585b6824f 0x108434681270d66 0x12dc27d85350dce 0xa7406086750b46) (w 0x214436d816d169a 0x1a8c05a84310062 0x1a8a05ac927005a 0x1acc01686c9087e))))))) (q (q (q (q (q (q (w 0x13ec37380b50056 0x14d4210868d0b46 0x2d344938031096e 0x271c0ce863a824f) (w 0x101409386d306aa 0x139c27d85350dce 0xc435185a3096e 0xac359802d0d92)) (q (w 0x3044938b4d016a 0x2cfc0b1402b8f42 0xac34a82190536 0x1aca018c9270f42) (w 0x1a5426481330672 0x249c01686a30056 0x157c47b8746816b 0x8042fd857f069a))) (q (q (w 0x1cfc202804d0d66 0x2d437384fb1646 0x58c3518675017a 0xa7414a829b005a) (w 0x249c01882f10f42 0x8a44ff8a6c8063 0x59413884fb10d2 0x3e4594855f0dce)) (q (w 0x1acc56a81010afe 0xa7433a80bd0432 0x1a5414d8b3f02c6 0xb43d086a30056) (w 0x6f402640b5924e 0x1d5a026c02b0d2a 0x18dc10484d1069a 0x22544b685b100d2)))) (q (q (q (w 0x139c25d81e70466 0x2c8c29985350dce 0x1acc05a868d0842 0xa7433a80bd009a) (w 0x2cfc0b187690432 0xb401886a30da6 0x1e8401586950536 0x3043d04031924e)) (q (w 0x12dc03f8208809b 0x1343b482190382 0xac34a80310986 0x137c373402b924e) (w 0xae0158b4c8063 0x1fe426804d8e4a 0x13dc0dc85930b2d 0x1b9a05ac02b0642))) (q (q (w 0xac3cf40c182d6 0x195a093c0cb01f3 0xac35986c1089a 0x5ae1a383e68267) (w 0x32406288cd0291 0x202c4168563077e 0x2a8a0c4c02b0e46 0x158c1df81d300e6)) (q (w 0x40435487231016 0x626015818901f6 0x66e0398aa30b75 0x66c42682e70d31) (w 0xac39185630d72 0x3ec0e886a88337 0x66c0a48b4512ae 0xac35c87230ac6))))) (q (q (q (q (w 0x6435c86830312 0x66e01585828313 0x1d4a032c21f00c9 0x65c375419d8a7a) (w 0x2420cbc02b0dc2 0xdac37340918056 0x69e11f86e6834b 0x1b9a0dcc2430dcd)) (q (w 0x140c37341c389fe 0x74e27086e683a3 0x1b9a0fcc4410dcd 0x132422342018e62) (w 0x86626a86e68407 0x94a10ec02b05d9 0x13241bb423f8992 0x94e01584368487))) (q (q (w 0x1b9a140c4fb0dcd 0xac28a429b8a02 0xbb601585168573 0x1b9a178c02b0a25) (w 0xdc437342f986ca 0xc461b786e68617 0x14aa18bc4d90dcd 0x92437343398056)) (q (w 0x94626482508493 0x1b9a126c24d0dcd 0x1324222424b8496 0xd0626487c0867f) (w 0x202a0dac02b0369 0xac42343438056 0xd96015874c868b 0x1b9a1b5c4c91195)))) (q (q (q (w 0xac387436f8e0e 0xdce015871086e3 0x19721bbc02b0a75 0xac32d43878056) (w 0xe4e01587228713 0x19021cac02b0cbd 0xac42143978056 0xe7e015882c873b)) (q (w 0x1b9a1d0c02b12bd 0x250437343a38dde 0xea64b086e6874b 0x1b9a1d5c8e90dcd) (w 0xac4c543ad92f2 0xf0e48f86e68763 0x1b9a1e2c9bf0dcd 0x132448743cb937a))) (q (q (w 0x62e0c586e6879b 0x14221e7c8d30dcd 0xac38c43db8992 0xfae4d086e687bb) (w 0x1b9a1f8c02b1255 0x125c37343f38efe 0xfe62648a9687eb 0x25a220ac4c911a9)) (q (w 0xac3ef44258992 0x10de3e886e68853 0x1b9a21fc02b10e5 0xac5604441959a) (w 0xd9e0158366888b 0x1b9a223c02b0cad 0xac1c044519646 0x115628586e68703)))))) (q (q (q (q (q (w 0x272a22cc02b1685 0xac1cd445f8056 0x118e01587fc8737 0x18ba232c02b0ec9) (w 0xac4f044678056 0x11ae015884088d3 0x1b9a236c4c91251 0xac592446f913e)) (q (w 0x11de5be86e688e7 0x39223dc4c90ffd 0xac38e40e58992 0x486015812088fb) (w 0x204a1adc35b0dcd 0xac41d44858056 0x122e2648650890f 0x1b9a0ddc4c90375))) (q (q (w 0x1dec373448f8fca 0x126e01585be892f 0x1b9a09cc02b0271 0x218437340eb81d6) (w 0x128e5b686e6893f 0x1b9a253c6f90dcd 0xac2e7405380a6 0x12d6015880c8957)) (q (w 0x246225bc02b10c5 0x1fac37344b98056 0xdd626483748977 0x1b9a25fc7910dcd) (w 0x13244d644c78f12 0xc06015830089a3 0x20e2008c02b0021 0xac27b44d58056)))) (q (q (q (w 0x10b621686e689af 0x1b321c2c02b0709 0xac2b744d98056 0x1376015866089b7) (w 0x1b9a144c02b0511 0x117437344df8c8e 0x1386015856088bb 0xe2a271c02b16f5)) (q (w 0x13241f7438b8992 0x9e01386e687df 0x82272c4c90c65 0xac30540218992) (w 0x3b607686e689e7 0x3ba27bc96f0dcd 0xac17040ef8056 0x6600c86e685c3))) (q (q (w 0x4ea040c02b0101 0x12c373413b8992 0x57e015815e8097 0x2c9a0bdc17b0dcd) (w 0x5dc37344fb8056 0x9de015827682ef 0x1a6a053c0a70dcd 0xac13644fd8056)) (q (w 0x7be26481ee84db 0x3fa27fc7f10dcd 0x13242ea40ff8056 0x7ce0f986e68a03) (w 0x1b9a0fac1f50dcd 0xac14541cd839a 0xb1601582c48517 0xaca174c2e90dcd))))) (q (q (q (q (w 0x132411d402b8056 0x6260c486e68477 0x1e5a159c44d0d65 0x1204160444d829e) (w 0x69450444c987d6 0xe5421d8b0c8a07 0x14261e086d48a0f 0x27604e8129027d)) (q (w 0xd0a094ca610d21 0x8cc077450b880a 0x137e0fc84de8a27 0xe5228ac32b094d) (w 0x10c41d945178e2e 0x4a609486d48a37 0x1476178870514bd 0x5c6138817104dd))) (q (q (w 0x9c634b82e10d39 0x1102293c475098d 0xf1419b8497014a 0x125e05b839e878b) (w 0x193c12983c908cd 0x1b417045298c0e 0x152c0e082028a57 0x58c29e820b040e)) (q (w 0x2aa41c9452d8306 0xb7c3e986c48a5f 0x14ee3b883888a73 0xe6a2a1c0db03dd) (w 0xb7c3544545880a 0x9e41f245398a72 0xa0423f43e5942a 0x4a609486b48a8f)))) (q (q (q (w 0xf3c076819f0a61 0x90c07540ed8502 0x37414c85c0833f 0xd82121c02d000e) (w 0x14bc1bc809b1126 0xf403982ff09aa 0x148204dc0f9073e 0x1fd40a543618432)) (q (w 0xf3e2e98585043a 0x5220c4cb210311 0x2a922a5c06d021a 0x42446745618172) (w 0x152c2b0814701f2 0x3ac228456784da 0xd0c1ac86d28ad7 0xe3c211853686b3))) (q (q (w 0x108e05e839e871f 0x188a29bc0190865 0xbb617682b909da 0x13b610882130ab9) (w 0x15be1b1877707f9 0x7b22c1c36305f5 0x14f450e41ed82ba 0x17c447580f88b13)) (q (w 0x11a434a4591870e 0x1656203884e8b27 0x61c1d685190315 0xc24053836f038e) (w 0x7e400c800711ea 0xd0c20586d2814f 0x5ee260817a8317 0x1be03a806f0a99)))))))) (q (q (q (q (q (q (w 0x7fc0cd804305a1 0x25412c898700de 0x1ba4139826f0262 0xe1c2af86a30856) (w 0xb940c283950eaa 0x31c0b7827280df 0x61621a83e280eb 0x24cc107885b0d59)) (q (w 0xddc2e9853d043a 0x14f410d81ec86df 0x53c00d894683db 0x1940d1879d031e) (w 0x26c03480fb13f6 0x1b2406580f9073e 0x640ae8297019a 0x2dc406681ed0d46))) (q (q (w 0x6b407a8b448037 0x111c2358563041e 0x63e16581010726 0x7b62a582d10635) (w 0xe4c1a182cb8ac6 0xe5c1bc85a8875b 0x158c2a582d1086a 0xe4436c8393075a)) (q (w 0x6406686cf067e 0x1a7c01986c90862 0xd2c2a883028067 0xe4c07c85e7018e) (w 0x213407d89948607 0x111e20284d88723 0x29c0128309038d 0x13145d68694804b)))) (q (q (q (w 0x13424f80190a7e 0x3ec1d540a781aa 0x1bac1c985ff07d2 0x29c1dd834d1022) (w 0x1b4c19083090032 0x9607580250dc2 0x1a541ea804d1759 0x1dc1d680f8814f)) (q (w 0x1a5436986a3077a 0x8a4215826e838f 0x1a8c52882bd0d2a 0x15416041c5838a) (w 0x138a1d5c1cf08aa 0x11560a486f10b96 0x11ae08e811f0019 0x127e36082b31641))) (q (q (w 0x146608a811d005a 0x15342aa81691399 0xe7c5a280c7007e 0x158c2af82d3059e) (w 0xe4c1c3843f0602 0x1acc07d808d0466 0x1b6c08a868d023a 0x30201fc5190d46)) (q (w 0x1fc36440a38146 0x1a8c07d80a300ff 0x26da01fc03f0a32 0xe4c2b18b4500ee) (w 0x454346811d0d66 0xb9c351403f807e 0x1b241cf818f0196 0x1acc346803f0862))))) (q (q (q (q (w 0xfe07d811d022a 0x101437486fb0c89 0xdc429486ea822b 0x28242418115010e) (w 0x29433a81d309ce 0x1014005844101a2 0x456185803f07fa 0xfc0a68b1309b5)) (q (w 0x58a08ec1150d92 0x20c14b81a103d2 0x106c0a780350112 0x3e41cf806907b2) (w 0xfc1fe811d0196 0x1a8c08a86c90616 0x139c29d83388107 0x32c01f84da823b))) (q (q (w 0x45608a85a70d92 0x1b040e982cd0239 0x1bac185802d0496 0x1a8c0418114823b) (w 0x45608e86b28107 0x45404385a70685 0xfc24783fd080a 0x20e18580830496)) (q (w 0x2408ec201057d 0x20e005803f0106 0x1ba20a6c03f07d5 0x10c4364818f89b2) (w 0xd1c4ab41a1880a 0x68404381150d46 0x135c18f8401080a 0x10c4364803f035a)))) (q (q (q (w 0xdc43038439029a 0xc2c08983930ac6 0x1b0208ac6e10106 0xce458982cd053a) (w 0xdc432784310686 0x58c10d80f48343 0x1a544458b570696 0xbd45c281b7061a)) (q (w 0x100418f83350922 0x1bac0d084050822 0x2c00481c3010e 0x10c4364803f011a) (w 0x139c21c814d0d66 0x1f241c985e703a6 0x44c22186e1072a 0x45608a830b0106))) (q (q (w 0x53637485a706e5 0x74c2738431022a 0xce208ac0830616 0x163c57c817d0962) (w 0x1bac0ca861d0c3e 0x2e540a6850f010e 0x45424181f90db6 0xdc41ca864f0e2e)) (q (w 0x44c0e9843909ce 0x20c21886c90616 0x5361148344822b 0x92c351817d8196) (w 0x20c21886c9022a 0x10c40be86c88107 0x5f61a484dc822b 0x19d405f80f91626)))))) (q (q (q (q (q (w 0x53c09d41a18d92 0xd0c346840500c2 0xa440b185a70826 0x1b0435981a1051a) (w 0x1a8c01689d3047a 0x2c0418431022a 0xd420d41158012 0xa44374413b8116)) (q (w 0x4f416684050a82 0x1a34484814f0dd6 0xfc1c485bd10fa 0x1acc056809f0452) (w 0x27e01686c10106 0x27c041826104a1 0x10145898252813f 0xfc1b8860707fa))) (q (q (w 0x27e08a809f015a 0xfc00489b11371 0x2400589b3013e 0x2b2a04fc115015a) (w 0x454004800b1366 0x1a5209ec0ad007e 0xdc403785cb09e6 0xe4c2b185728387)) (q (w 0x1b2412386a30d2a 0x2b40058a0914a2 0x4f404f8115007e 0x2b61ec8454813f) (w 0x1ba42d383f90571 0xfc04f82be822b 0x7a621d86e0827b 0x42c0398ae502f9)))) (q (q (q (w 0x2340bec39f01f2 0x1b24065813d0d66 0x83c4a38b78847b 0x1f425c814f006a) (w 0xb4360800b0012 0x1dac1488120806b 0xbec031844c848f 0x2bc1238369006a)) (q (w 0x33c1bb849f0162 0x68411e86a3005a 0x27c09e803f0012 0x242449986ea806b) (w 0xfc01686c1093e 0xdc42e5803506da 0xd12031c13d0d66 0x8cc33a80af817a))) (q (q (w 0x183c34a423d8d46 0x2c41ec849f0336 0xfc031823d0166 0x27c041813d0d66) (w 0x45a01ac03506da 0x1ba42d38115088e 0x1b2401686c10522 0x181c01a84310342)) (q (w 0x18e04183710c86 0x18c35180cb02f9 0x23401a84310d92 0x94a01ac13d0d66) (w 0x117429f40638b36 0xb3402986b28107 0x27e01686c10012 0x2ce3598279114d))))) (q (q (q (q (w 0x1b0208acb7f073d 0x1b8211ec02d1642 0xd4369817b0006 0xb7a001c44904d2) (w 0xb436086eb013e 0x1842a2809c813f 0xd4369800b029e 0x2de400480530d66)) (q (w 0xc34a409d8d92 0x27400c82470242 0x92c00480530d66 0x2a7a001c291019e) (w 0xc15980e308ba 0x118a001c02d047a 0x19d43648b13017e 0x4bc04182b280a7))) (q (q (w 0x15842f7835f06fe 0x17e40a483e70082 0x184430385850af2 0xef4031846306ca) (w 0x14c1cc80190752 0x1b4c046868d0b36 0xc33a802d006a 0x159427a82b480a7)) (q (w 0x18241b2861106fa 0x1bac04f84090a4a 0x143c04186b3010e 0x9a401a86d3011a) (w 0xea41de83110496 0x27c59040638032 0x364031831d06b6 0x1b0412580190622)))) (q (q (w 0x10a2031c003005a 0x15fc38186e90b2a 0x1bc4303852504a6 0xec422886c91006) (w 0x101437580fd0d66 0x172c30382530a4a 0x1b2458988030de2 0xc33a805300c6)) (w 0xd4369802d0d82 0x7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,100615179878426),(2,220453289410566),(8,792368073669318855701794308106),(12,14967038066),(13,75264118777687355249541210),(15,7969786159699009413255),(16,67103463626397585247453299),(18,8523377664982630064242),(19,896319142465953906),(21,4612167936026800963631),(22,1581239),(23,8781708649256550039720),(24,134155586650226),(25,69521462717971248150528023),(26,1794195),(27,1288149352678916110),(29,12618608874393092939858),(31,14698111123),(35,66498963696978244131782802),(36,990911227583766667),(37,1017931725836279922),(38,287),(39,1071953480082833547),(40,122607291932807),(45,792728652911591563),(47,1135026965348057115),(50,12081045679),(55,1117019163639423023),(58,170431214968839),(63,14361747482),(64,224323995410520),(67,1139547609016713330),(71,12953444509),(72,10133889074),(77,513466988409577494),(81,1035946122198278258),(83,1121515618656764078),(86,1135009371148263438),(87,3691397145),(89,981886981066121238),(90,264948790447337692915954974730),(96,1035946121862733938),(102,14966702233),(105,824256600088977543),(111,9187455941986816770182),(112,16711688216),(113,12550856879),(114,111834936590387714158649394),(116,67103500542408130997485714),(117,121510666362994),(118,42041886278494134098459275379044712562),(119,481917599077490714),(122,122607359049743),(124,180238),(127,96716463911636486173450246),(130,15772401710),(137,124258908258418),(138,14631010326),(139,1139531660124684353),(142,842257801975742578),(144,1117019166324744326),(146,14966857881),(147,5838921742),(148,104581233963612967367802962),(152,8120705072),(153,105565599793200),(154,869297542957056153),(155,7932924208295196278922),(156,571983612963129057768741756954),(157,66801232000334052570898572),(158,14698373267),(166,12012937238),(168,869290946961055897),(172,981886985562406939),(173,792375319292005981896594251817),(175,157784281145373),(181,1558296054712188943),(184,93702598165046504173453352),(186,1581110),(187,139102516387954),(189,129208120172658),(190,47832715411474),(191,981886983751221391),(194,1558295504822616138),(196,1004408280489803836),(197,14630453277),(198,8634112156672665083962),(199,193530690240599),(200,8634112154473641828406),(202,13283268087715086483526),(203,1135035763588489303),(205,385050),(206,8523400165387843002538),(207,8154442783510117376146),(208,1753240),(209,70730388533078430749868174),(210,120410953375858),(211,100617462112370),(212,9335052420824926732316),(213,1049435480939233420),(215,32340684347767820887670790),(216,1053964373293752467),(218,1693419988063027285),(220,102816485367922),(221,569519521498012310903213572211),(225,9150643532928757710913),(226,93700422025798377165734061),(227,119861331542190),(230,986406525491798130),(232,139104664068210),(233,134154512908402),(234,614088988509009120326826672262),(239,12765664862997775466555),(240,1414190210337841178),(244,128650578813027),(246,1288080626826010647),(247,6863013050369096867955),(249,623996741539576004203577925746),(250,1121522765482598514),(251,130845172359183),(252,129208120270962),(253,227076599054383),(256,842271545871089778),(257,15705333875),(266,234214121745514536),(268,134705409843314),(270,21475369008),(273,616567892562534070508934848722),(274,1040455772025577647),(275,12953444512),(280,17833685210871661313736710),(284,1540287703248683063),(285,1139547060871463027),(287,819754100241612915),(289,869281049879920779),(290,1116994970558857281),(292,102816619585650),(293,100617327632498),(294,102816350888050),(295,1135036313881764015),(297,23623073880),(298,9335052420824390131869),(302,3408064),(305,1071959527396843659),(307,990878240020267147),(310,27381162009),(312,981886985562406926),(315,4362461225),(316,14631256091),(318,157240363769870),(320,139104933027954),(323,1135035763588825135),(324,68725584355387),(325,6107512851),(333,139104664330354),(336,1139477232420061249),(337,1040432131384664214),(339,400834112274907142),(341,1058470170803527855),(343,74055451198996002899206298),(345,105565599793213),(347,12081045675),(348,206716307144792),(353,1288149352678916118),(354,544992733878951976),(357,1932095373539991575),(360,213858702778378),(362,1711436585662898236),(363,999899734335611001),(364,35738087776278),(368,6107389966),(371,1499200),(372,8671010163816297185394),(373,175926223011888),(374,113643491673811018280476716),(375,8670938089180433309847),(376,206716307144808),(377,2777172),(379,7505387883296789250697935456788507),(380,118211795902578),(384,517946396431958042),(385,30830781573450332201140234),(392,118211661160562),(395,134704335839346),(397,26039001179),(398,74961592138866218084008086),(403,792729752423309447),(407,9335174026812032729202),(408,1058470171944280203),(411,1017933926738837618),(412,1711436585662906428),(415,15436898419),(416,1117027412326383731),(417,753752),(418,3691397142),(423,409875400416641030),(424,517961791473532934),(427,27381145625),(428,16913219672),(432,9187523508629973655666),(435,481918149437308975),(437,67103426741923787801411699),(439,67405658012156764789358657),(440,413),(441,8121122904),(442,579423041849184339849221587059),(443,432),(448,113652751979878864227467316),(450,6107389981),(451,420),(452,416),(453,1103501769634365555),(454,981884784526180375),(455,1139540462661181597),(456,10552596058890377551927),(457,428),(458,424),(459,58830046847058),(461,50583642497083),(462,32438948806682),(463,213014),(464,114852565089902833680744537),(465,986407080079966322),(466,9335174018015335997554),(467,1071985915675910286),(469,1058472918575571058),(470,50033685094423),(472,175926223003701),(479,27381145687),(481,8191345281052122964082),(482,8338914727845095194738),(485,1017933926738862194),(486,6863013045421294633075),(487,15975952320762193911830),(489,216198623455789070),(491,136903761952921),(492,12483526683),(493,1117027413601452147),(494,517972787932479526),(496,35738087563278),(498,104581381537565557043978322),(503,76472712537912401219207283),(504,63779392733266),(505,1139547610090455154),(506,986407080079450226),(508,138546586230899),(519,532528),(521,4362559517),(522,1139547061005746291),(523,558497487125119004),(524,139103053766856),(525,121510733349021),(529,3691200537),(530,9335169522659562455155),(531,1004420377198420115),(533,126456051392551),(534,102816619380850),(539,986406527370879090),(544,986406526230118514),(546,4966629390),(549,968376736504135827),(551,117659959230487),(552,139104932823154),(556,517972787932512298),(559,26391433527334),(562,463901001410535438),(563,14020088509751469244500),(564,385046),(565,120409073868934),(566,842273197957398643),(567,9003029023752843591794),(569,517946946456313882),(571,139103925870706),(572,69823804974938738677637293),(573,138555109040216),(574,8121024600),(575,1121530463070650568),(576,842269349062525062),(578,28723126332),(579,6107389974),(581,7785363769252576936051),(582,1630433370859986986),(585,139104597221587),(586,1504328725218017294),(587,1237018),(589,292766964819116057),(590,15906463915),(592,102262299353139),(593,842269348122902642),(595,990912328974811250),(597,11806988166701509853249),(601,7383693401798299102307407240781868),(602,50583642456090),(603,126456051392554),(604,29058670640),(605,842273747041992818),(607,1139547610090717298),(611,1139547610493419634),(612,842269347921576050),(613,896373164769245056595105497114),(616,1103481976277581939),(618,56630755123222),(619,58830449360938),(620,193522167414871),(621,8191340741713736687638),(623,9003069580891253350514),(624,63779392602162),(625,175938773155905),(626,842273197487636595),(630,1842007985212497967),(632,626464763378944827230893162510),(635,139102986346610),(636,921139219441970303187357696050),(637,1450049),(638,481918149437284378),(639,8191340775807120490610),(640,950359589014364275),(641,70730351788231059991249010),(642,139104932815061),(643,517973337956999210),(644,1117012560395837527),(645,1810520),(649,4243233054552609906714),(650,8670960626972464095346),(651,359),(653,986407080080064710),(654,544999333566095420),(658,193522435842136),(659,9335174024612338540658),(661,6107389963),(662,4685788804385340815992760294506611),(663,47834259308566),(667,14967062642),(668,1135012671697158205),(673,7932937721842857205875),(675,9335174024062582718578),(676,3506368),(677,19193880587),(678,213856219643910),(679,71939720181062681064751242),(681,27202970889757340920266758),(682,213308745809960),(683,34456636623030742931537938),(684,222652312666118),(685,224851335921670),(686,224853617901608),(687,3449143),(688,224851805790218),(689,3514655),(690,3547451),(691,19193880601),(692,25993897478173524536410118),(693,1139547609553887346),(694,3449113),(695,8486502193434623385754),(696,3547417),(698,3318043),(699,58829979230222),(701,2351296),(705,986406530055766216),(706,3547423),(707,71939720181063231424790694),(708,1058468520529354921),(709,995408228329308296),(710,3186983),(712,5906292758),(713,1425430),(714,4575319514114775801908),(717,14631010397),(719,3547439),(723,16644751449),(724,3178580),(726,3350835),(727,1558374128561127483),(730,1058470169796796589),(732,3547447),(734,3416379),(738,1053945129088696492),(740,1044962122311065775),(745,3547457),(747,46180696408070),(750,3342420),(753,3383631),(754,3481935),(755,3514703),(757,3187027),(760,3449175),(761,17531121683048928624328710),(762,3514711),(766,549710667369743574253500448782),(767,3514715),(769,923349534779752584),(774,3514721),(775,12953444505),(779,3449191),(780,3416427),(785,472934039456981036),(786,106114953126063),(790,1558304301049856059),(796,3449203),(805,4464585000429071794220),(806,68727262109756),(812,118209782145162),(817,8671014676765061988487),(822,1842129481448529934),(827,707149814161375372),(830,292766964349321230),(834,14967038042),(853,1117010367815032890),(867,7084342443610993688712),(869,12765664863547799322630),(888,3383583),(889,91276150149420264703877134),(891,40686628233238),(893,16644243545),(894,157236270161942),(896,12550815771),(897,3449209),(900,119311441690777),(906,46182978388008),(907,3481959),(912,1058448728514674830),(917,999917328266371207),(918,157236270161934),(919,11142315338119512449038),(922,1711436585663037469),(925,157233853964302),(926,102266796662930),(930,68725382848541),(940,1139531116678127770),(949,1040432131183337622),(950,9335052420824927125704),(951,1117010367546597430),(952,3416445),(953,106114953085081),(954,8781492452833124262022),(958,1035949972367917177),(963,75263823593769874975285383),(965,7084342443610322600071),(969,1040432130981970062),(973,1071959527463968907),(974,1035930179346415643),(977,1842002485707882502),(979,8486484158686758821927),(980,12550840474),(985,11142315338119445266446),(986,13208332681418425950255),(987,130304208887976),(988,1071985919098314891),(990,193522435817501),(991,8191340775256492564627),(994,127005405601927),(995,139104060399773),(996,3481963),(999,23689814038),(1002,999917328870465671),(1008,8634112159971199967296),(1011,986391134678147211),(1017,9335110969269954388122),(1020,999917328870744214),(1024,999919527894032538),(1028,68727597850712),(1032,68725584314442),(1035,8634076146574324023435),(1037,175930249584669),(1038,14161502355),(1042,8781492451183856763022),(1044,9335124487216131956941),(1047,30239925420054),(1048,842273746907775115),(1051,71939166783244619765596315),(1061,8486502191785355919560),(1062,157236001693722),(1064,15772475614),(1067,1071983720075288745),(1068,170430141227058),(1071,11585037213481465954351),(1074,1558296054712582203),(1077,8389353560),(1087,1540287703315832914),(1091,1842129483595890698),(1092,1842040971433844776),(1097,186368428949510),(1098,1396179110363324438),(1102,8523395679382683443335),(1106,968374537145409671),(1109,999917878962077719),(1112,1666466560019808338),(1113,11437499296285878313007),(1115,1139547609688015048),(1116,157240565358647),(1117,999917324843294803),(1120,513457642158055442),(1121,139103053611165),(1128,9187550532427432255689),(1134,846853145309220565352855535686),(1136,139101979648157),(1137,19193749530),(1142,120409074057373),(1148,102816082534539),(1152,129205167038618),(1153,999917878961135639),(1155,999920078253408331),(1156,9335052420824926757018),(1157,8191327264457543311495),(1160,9187519002281500024982),(1161,1540294300318351379),(1162,136903762043084),(1163,8523395679932774801543),(1168,574474002033427431583712354478),(1169,139104932823221),(1177,175930249584699),(1182,157233853972505),(1183,1067475172176052429),(1185,175930249584693),(1191,8191340768109532520602),(1192,9335169523761758757043),(1194,13208413748962376736809),(1195,157236001693710),(1197,1581209),(1208,238047958712342),(1210,131407344877615),(1213,102816082509963),(1215,175938773450938),(1218,224854087524358),(1219,1747432393037717551),(1220,222657211752454),(1222,1819489987075645487),(1223,120409073991837),(1229,71939757254718455561928842),(1230,391859348613226506),(1235,12550750355),(1236,157236269916174),(1237,9335052420824927109274),(1239,6899861494274374975636),(1243,15503966254),(1244,8486502191235264069766),(1254,1396179110363324454),(1255,1049460773398061206),(1259,139102986543277),(1260,9150625516330956480680),(1262,190222692999197),(1271,995415378779332754),(1273,139104597393580),(1276,1139539913509036205),(1277,102816082665626),(1284,8634076146023963771018),(1285,136902151143596),(1287,8670987648018593210506),(1288,1058473471284658342),(1290,138553096110173),(1295,139103993290957),(1302,8670969634721742692491),(1304,954879131560116373),(1306,16912957505),(1308,139104932954293),(1310,1558304301117038618),(1311,8191345281055680061597),(1317,8597218688323234226386),(1318,134704335896755),(1320,15772401839),(1321,1504330924509675534),(1323,15503966383),(1325,1441220608355999797),(1326,999917878961627271),(1327,21475369020),(1328,1558295504352665629),(1333,13208386729564038815782),(1342,1630361895557619754),(1347,102816283811987),(1354,842273747646120104),(1366,193530690732124),(1373,999919527893614667),(1383,183623408468015),(1390,1396172513025007638),(1391,19193520150),(1396,222654258888719),(1403,8744797145060078903469),(1409,102816485163155),(1410,11289920815357093109783),(1413,8781708649254805168267),(1417,14362542169),(1418,213858971246598),(1419,8389140539),(1424,532540),(1430,157233853874183),(1431,767614100285683728870908674075),(1433,950361788171845811),(1437,13651108587333000773682),(1439,139104932937909),(1442,157234122432526),(1444,157236270161967),(1449,3320675157441081655311),(1450,414381199000289302),(1456,1425423),(1460,1071959527396843662),(1464,16711516313),(1468,12282331289),(1471,14631010331),(1472,139104597393589),(1474,128655343083563),(1476,1040455773166362759),(1477,102814874558598),(1479,157240296693789),(1480,4464625525129271205906),(1482,15435751495),(1487,16912711773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e001807f0d45 0x94c292825b0b29 0x1bc438186070572 0x18e0a3882f0afe) (w 0x80412f82b50d65 0x139c0e985950452 0x15fc2de87030572 0xc4400580090afa)) (q (w 0x1b4c20486e900a6 0x7b43694083806a 0x1b4c37480630106 0xd0c00186a3006a) (w 0x27606883b48107 0x6404183bd0df6 0x2d52041c0530622 0x1bac1e484091182))) (q (q (w 0x29406880870cea 0x2341de83b5016e 0xc4400c83990da6 0x21e041803500a6) (w 0x149420284510dd5 0x51c378860704a6 0xf5404e409f817a 0x20c043809f0cea)) (q (w 0x1a8c02980190622 0xe01a86d30006 0x21ac375850b08a1 0x148410c83b280a7) (w 0x14fc22d8453014e 0x9ca041c019005a 0x1c540b4826f160a 0x21c12c80ae810f)))) (q (q (q (w 0x1a8c32683570b5a 0xddc2dc83c9005a 0x8a404889ce810f 0x139c018847f0a42) (w 0x110c07686eb010e 0x1b6c1bb85b9038a 0x75c01686a30552 0x2c4c00c853f0cea)) (q (w 0x17f2018c29d00a6 0x37403b86eb0812 0x12c370832108a2 0x2144012869501d6) (w 0x14fc01884c50106 0xa740298b130032 0xa54505802d07be 0xc41de80528063))) (q (q (w 0x10ac4b883768063 0x81a025c6a30d2a 0x164c26284810c4a 0xddc2dc827502ca) (w 0x2dc114802d0d46 0xc240dc846b0882 0x18943cd4083849a 0xc845678695098a)) (q (w 0xe4c2f380830da6 0xc2400682fd0372 0x341d586e1049a 0x2a1a041c24d0612) (w 0x452043c00d0402 0x2dc043800b0486 0x11ac21b82c08123 0x1102043c0870122))))) (q (q (q (q (w 0x166c25a409188d6 0xd0a04ec6d316fe 0x2762cd809d1176 0x21c0488019026a) (w 0x1a542158274813f 0x2f415f84c90452 0x16e4351809f0cea 0x27204fc02d06ee)) (q (w 0x24400c809f1716 0x1c04001409d810e 0x67a04fc00d0402 0xee41dd804905f2) (w 0x2c00c82bf0106 0x21c048809f013a 0x3ac29982868093 0x1241d584c90d2a))) (q (q (w 0x27404183bb062e 0x640438091013e 0x108c33a4049857e 0x3ec4ad802d0d46) (w 0x162c25340498092 0x73438481550c06 0x6941dd801d07ea 0xa6c18e401d8032)) (q (w 0x1bac20283a50a66 0x69400c87bd04a6 0x181c02483f5077a 0x7433a893d0de2) (w 0x125c024802d0d46 0x24003868d0246 0x18a00ec0fb0092 0x1a8c01886e90df6)))) (q (q (q (w 0x256c33a80bd005a 0x1a8c00e811b0da6 0xafa00ec0fb005a 0x1a8c33a80bd029a) (w 0x764ad801d005a 0x4439d803d028d 0x18442e985850ae2 0x1014351867504a6)) (q (w 0xff405b80db01aa 0xef40d280190882 0x4b4129401187ea 0x1bc42b6860701ce) (w 0x2f424d893d0afe 0x92406d827e8063 0x87c1e581628093 0x1e2c22186950436))) (q (q (w 0x13c419e832b00ee 0xc24375841d0eda 0x1c241dd874505fa 0xc433a872b01aa) (w 0x4407d811b0d1a 0xef40e6801d0d82 0x1f5402486a307ea 0x1a52008c019034a)) (q (w 0x146c17e86f70992 0xc7c25d80dd0e12 0x100c40080b7086e 0x442358091001a) (w 0x4601a81a50032 0x166c52984a316c1 0x1b841c983970bce 0x44369830f02f6)))))) (q (q (q (q (q (w 0xed41dc834d05fa 0x166c1cb40318032 0x70c34a86e111f2 0x1b4c360812100de) (w 0x12b41b084a88093 0xc7c37083a1039e 0xe2440883970ee2 0x1bac204850f069a)) (q (w 0xc4c024805308a2 0x1b4c0068031060a 0xd3418880eb003a 0x4400c83b9076a) (w 0x261c16884688063 0xd1c390869508ca 0xc8c19086e11286 0x14c2a381850dd6))) (q (q (w 0x1b6c00e86d30d82 0xddc2e983930bfe 0x45c1ac40498022 0x70c3708321030a) (w 0xe4c2ff80490dd2 0x9c01483070d46 0x3ac018802514ba 0x641dc83b5069a)) (q (w 0x7400886d30d82 0x424471828a8033 0x158c18d854b0a9a 0xef400783930686) (w 0x7600886d30032 0x2e2c251842d038d 0xef4008818b0d1a 0x51a008c01d0032)))) (q (q (q (w 0x2dc1a282290e02 0x1a8c1c985630022 0x6407185928033 0x13fa008c011016e) (w 0x130c1d340198862 0x960cf89ee803b 0x140a013c4310f7d 0x10c42b740298862)) (q (w 0x1260c383cc8063 0x524029c6f305d5 0xddc2b185d30b3e 0x41c0be40638a92) (w 0x7743114083873e 0x11f4590840f04be 0x6941fe408786e6 0x12240ed85f28123))) (q (q (w 0x29aa04ec32114fa 0x3ec0cd409f8a2e 0x29e087819a814b 0x1aca057c4311459) (w 0xb42067c27908e6 0x1b4c35980b30a56 0x1cf401281d28167 0xc0bb84510502)) (q (w 0x155413c82690166 0x1b0416686eb0566 0x1b42a640038d66 0x1840a140258636) (w 0x3460cd86948167 0x111206ac10d0ab5 0x128435140dd85fe 0x3b629e8b0a81cf))))) (q (q (q (q (w 0x298402083530bad 0x158c2ff814910ca 0x2a5409b40fd8816 0x6740c181bd0392) (w 0x45e2ad826c822b 0x1a141c985630acd 0x4b603986ca8247 0x522081c1031352)) (q (w 0xa4433a412d825a 0x1b4a09ac123025f 0x3d4076813794a6 0x58c00681bf0436) (w 0x50e17e83930bce 0x50a0a6c77516f1 0x3d409b41438506 0xbf41c985e70436))) (q (q (w 0x4dc034808482ab 0xbc0aa81e303ca 0x50c00581630666 0x14f418782f5062a) (w 0xe4c2f3833f019a 0x2092005c2fd0506 0x2c0f781810046 0x2e14180cd0a7a)) (q (w 0x6f425587e109a5 0x7bc0b182290b6a 0x334016853d114a 0x14dc19f828d01ae) (w 0x18e41b885cb0862 0x14f40a64023870e 0x1aec08786a8810b 0x133427580b48287)))) (q (q (q (w 0x43c0c686b10d6a 0x18e41c985630a96 0xab459d40b5870e 0x2d436786ad0da2) (w 0x158c0a481431642 0x2d61c386390726 0x53635d836f0dad 0x2840a6867707c9)) (q (w 0xf6c298800d0156 0x3d43db81e5037e 0xe4c2ff81f1016a 0x58c10d81d7069a) (w 0x28601680cd0a6e 0xbc0e080ed1335 0x2140b1821b0142 0x2c1db834d0046))) (q (q (w 0x14dc29e833f0506 0x35c06681350862 0x2a433b400b851a 0x7941e685390162) (w 0x67408a83db0a62 0x14dc2078b21041e 0x60c173802d0862 0xa343b5816315ee)) (q (w 0x2c06680d70546 0x3dc045400b826a 0x28540a780610436 0x58c20280cd0a66) (w 0xef41a182830682 0x10c429b828d0016 0x2e0918675026a 0x8e1cf81ed0259))))))) (q (q (q (q (q (q (w 0x8cc20781f704e9 0x15a2042c3770b72 0x152c39686fd00e6 0x2e00586a28117) (w 0x16a4050c3c70685 0x1a342cd81028153 0xeb41e385a88157 0xe4c2b1854b05a2)) (q (w 0x9405085dc816b 0xe7c03981090ab6 0x152c37480b501f2 0x9600583930ac6) (w 0x58a00fc01f1715 0x2c4581829f135e 0x14f43cd801f001a 0x3340a7832707aa))) (q (q (w 0x17fc2b18022803f 0x13ec00f40238726 0xa74360802304f2 0x48c33a80250156) (w 0x2c1c985ff0ac6 0x852005c4310a6e 0x9bc16382c90326 0x1b4a00fca5f0262)) (q (w 0x222005c4310016 0x58a012c04701e2 0x1f2044c0b10166 0x29740bf813f00b2) (w 0x224023802501e6 0x9600582270526 0x1452023c32d129d 0xadc10640598836)))) (q (q (q (w 0x1fe417d407d8416 0x240c25a40898016 0x121a050c00b073e 0x3ec26d40ab816a) (w 0x2ce03989848163 0x135a076c109073d 0x2c4a021c043008a 0x2c21940f18016)) (q (w 0x3d62ff848481e7 0x1b2207bc1bd0d29 0x47c41841038016 0x48e1198344822b) (w 0x114426384750831 0x4d604d86ce825b 0x1a520a6c0bf0b21 0x21ac33d41558722))) (q (q (w 0x3c40a6810282d3 0x104417988dc81e3 0x5361c383430be2 0x372078c0f10ce9) (w 0xd440368149008a 0x3242c285f110fe 0x5de26a8377070e 0x5f60c1853d079d)) (q (w 0x14b20bfc00b0b4d 0x2dc14682a309f6 0x33400582e702fa 0x1a8a0bec37701e2) (w 0x5f42c881858196 0x9d20c5c10302fe 0xa5c0b1418d81ce 0x1a400e819f81e2))))) (q (q (q (q (w 0x76078829f01f2 0x68c0b2818d0d45 0xa7c1bb85b9033e 0x3e400e806901e2) (w 0x1ea44fd8162803b 0xe7c07d801d031b 0x1b240c280f1053e 0x62c0be80cd0016)) (q (w 0x215c4ec401d81e2 0x62e01a800c82fb 0x169c0cfc1770db5 0x2c00e81a38d92) (w 0x6fe14880f08373 0x1b2407388590d45 0x2c0e1c3770b72 0x22520e2c1b9037e))) (q (q (w 0x16240b141c78196 0xaac12783ed1246 0x10cc0dc81c50b6a 0xcfc07880cd0016) (w 0x21407c41b9803a 0x51c07d818c810b 0x169a0c6c3930ac6 0x40c0cf800b037e)) (q (w 0x32c0424103803a 0x14f436086b30d46 0x216081800b0d92 0xcc36e829f0319) (w 0x153430d403381e2 0x255c0ca816f00da 0x1b84351843b07ba 0xf0401982ff1226)))) (q (q (q (w 0x17d42b180f1019a 0xe1c30b80850726 0x2c08186c90372 0x1b2400e819f003a) (w 0x172c499401d8016 0x7430780f08067 0x11da00ec0f1019a 0x7427b81d109be)) (q (w 0x230c1eb8526810b 0x74078845111c2 0x5be00e81888207 0x340ea824b0ed5) (w 0x86c027819d0f8a 0x7429e818302c6 0x5be159816e8313 0x87c02882e90b0d))) (q (q (w 0x2c29e815d02f2 0x14607880cd003a 0x5e61bb85d312fd 0xabc2864085810a) (w 0x27e425283f707da 0xbc0e0847908de 0x74005853d03f2 0x3cc0b180f1019a)) (q (w 0x3c40c480cc805f 0xbe0b78085005e 0x2c36481270d45 0x1edc0f5820900d2) (w 0x33429e84210a6a 0xbc0bc80f301e2 0xbe0b7808502c6 0x49e34c8b170d2d)))))) (q (q (q (q (q (w 0x4fa09dc14f0275 0x49c09d884d01f6 0x18410d83930ac6 0x33400586c9029e) (w 0x6fc08186eb01e2 0xbc042816302de 0x3c2017c05101e6 0xbc36d401b8036)) (q (w 0x534209841680a3 0x21fc36086b306f6 0xf7c17f817f0686 0x3cc1c985f50d92) (w 0x14600e80510016 0x7400d4085837e 0xbc079808507be 0x109c216401b80a2))) (q (q (w 0x9243f380d3001a 0x3c4066801d0016 0xf04374402f81e6 0x61400586c90b22) (w 0x6c017800b0d92 0x1ec41b811c8017 0x6f41318b690436 0x3c4066801d0a7a)) (q (w 0x2dc4078401d81e6 0x2e005801b003a 0x2e005812501e1 0x6e0c182a300f9) (w 0x1a5c33f83850d39 0x2dc034801a803b 0xe4c2b1839f0292 0x1ad405a8696805f)))) (q (q (q (w 0x1a9421a83ac80a3 0x102416586a680f7 0x158c0a4839f02d6 0xb1c28e40858726) (w 0x17744c3847109d6 0x542ad854d0c42 0x2c52840158426 0x3360bd86c8816b)) (q (w 0x16a4190828b0a99 0xe4c2b1854b0d42 0x5ac03d84070156 0x158c0a48073073e) (w 0x2e441cb407b8726 0x149435a86b109b2 0x43c084805f0812 0x33606580cc80bf))) (q (q (w 0x16aa069c00b10a1 0x96404a823715d2 0x3ce355852481e3 0x1e4a017c4c5005d) (w 0x1a5200dc01b05de 0xbc34a4103814e 0x2ac351402f8336 0x1b4c359802f0157)) (q (w 0x295a08ec2790dd2 0xd5c04041258016 0x18341538080824f 0x2ec2b089330ba2) (w 0x4160cd81048277 0x21a09fc00b0a7d 0x2d434a414d8782 0xff40238582829f))))) (q (q (q (q (w 0x122a0b7c00b0232 0x15c2a7417b875e 0xefc04040578f26 0x5f20c4c88702ff) (w 0x543d9417d898a 0x18c08581070dc2 0x112403b802f08d2 0x1ba435983770b3e)) (q (w 0x34c101817d0d2a 0x2c540cd8170802b 0x31c0c985550b1a 0xb644e682c9058e) (w 0x1a8c073813114be 0xe1c2af83710b96 0x112400a86e90d66 0x4e40af8b8e802b))) (q (q (w 0x20209cc2cd0202 0x1b020b8c5dd078e 0x205c0064015802a 0x1a320bec00b0786) (w 0x2ab20c6c07707c2 0x1fe405b80d70f9e 0x6340be84050836 0x53436481a5113a)) (q (w 0x34c22481250d2a 0x1acc3748015023a 0x49434a40d78016 0xef4311847c829b) (w 0x77405b82c70032 0x1a8c09882d91642 0xf04224808682fb 0x1b220cac6e90d92)))) (q (q (q (w 0x5f40ca419d8882 0x5408e84490d66 0xe7a00ac0d70dd2 0x1b02058c00b0162) (w 0x2cc1cf4015802a 0x31c3d140b381f2 0x2c544c340b38166 0x1df2029c14900a6)) (q (w 0x1bf428440d78a86 0x4761c985630b22 0xe4c2ff810f00f5 0x5f60d6820480f7) (w 0x35a0cac34d05ed 0x1b40a440d78016 0x1dc1d88052833f 0x1df400780d70d2a))) (q (q (w 0xe4c2b183710b96 0x14e00583770b3e 0x1bc35180e7003d 0xdc42e581a300a6) (w 0x1ba400a83870abe 0x83c0be401f8d66 0x21ac1e3846680a7 0x43c042406f8812)) (q (w 0x1ba042c3930bfe 0x192a037c3710c9e 0x35e17882dd078e 0x18c431f84b309f1) (w 0x18e416382c90aba 0x64c04f40e7870e 0x2c8420780e70332 0xffc0a1409f8876)))))))) (q (q (q (q (q (q (q (w 0x1b02073c00b01f6 0x654073401f803e 0x40434184211212 0x18e435480fb0286) (w 0x2c12e8619070e 0x2c0d281a881cf 0x105c1c183728287 0x50c36483c109b2)) (q (w 0xdc4303810107be 0x9e407d86b30dd2 0x51404d4101803e 0x404375414381ba) (w 0x2c06d877c8203 0x32c0ce41458882 0x102c0b5417d816e 0x1f20b5c3930bfe))) (q (q (w 0x130c0c088a5034e 0x103c029839c80fb 0x1df416b88a50452 0x158c0a480690016) (w 0x540cd86950726 0x14e08086b30dd2 0x63a082c00b0209 0xdc430383c10542)) (q (w 0x1ba402986c90303 0x14c05586d280a7 0xd7a029c6b30dd2 0x14c37540ab9126) (w 0x1a403e8b6080a7 0x26e41c985630292 0x2c1cf80b7034a 0xcd449f8534831f)))) (q (q (q (w 0x1db402a8419031e 0x2dc22081a50ff2 0x1ba202ac00b073e 0x1bac02a86c90302) (w 0x14c080801f002a 0x12641c7808880ab 0x10643b680e90656 0x643fc80a30886)) (q (w 0x2c0d283c50882 0x1b2442686a28113 0x2dc00f80530112 0x1541cf83930ac6) (w 0x1c22044c101002a 0x643fc844300b2 0x1b2433d81a5078a 0x104c06580bd0d26))) (q (q (w 0x2dc04486b70d4e 0x7c00a8055073e 0x14e00580530202 0xca02ac32b0ed9) (w 0x91402940338de2 0x5c4007855a80b3 0x181c044c00b0efa 0xdc408681090147)) (q (w 0xdc405140e98d5a 0x414074810b020e 0x28e00a805300b2 0x1bc56e85110589) (w 0xe1c2af805110d6 0x56449986ad0262 0x1abc24183710b96 0x1be1b885cb1266))))) (q (q (q (q (w 0x24cc074c0510d59 0x1bc1cf83710b96 0x14c00a80a300b2 0x181c07986ac80b3) (w 0x181c02f406f86e2 0x17e356852306e2 0xa2c1f4840d0155 0x17fc0368321147a)) (q (w 0xe4c2b181490026 0x1ab4358805f073e 0xe6400f805900a6 0x1ba02cc053162e) (w 0x1660298059162e 0x102443583bd0141 0x1be0a286b480bf 0x24c064881b0aa5))) (q (q (w 0xf7c0a1809b008a 0x1bc36483710b96 0x7c02c805301f6 0x110a037c0150d5e) (w 0x1dc0f9869500fa 0x6943fc83bb061e 0x22203ec00b00d2 0x1f436480c500da)) (q (w 0x1bc1cf8149016e 0xdc41c986070ac6 0x16400f80530a46 0x14c58b80150d6a) (w 0x3e404c8b5280df 0x148c217812b068a 0x200401880b70d2e 0x540d284410122)))) (q (q (q (w 0x7c02c83df00a6 0xc600580fb00de 0xb7404c8add0aad 0xe1c59083450abe) (w 0x14c01886c90196 0x1a5c00a86af003e 0x1f61cf803180de 0x1d14253841f0d01)) (q (w 0x19a41de87090656 0x1f405b80bd0032 0x7c00a83c50886 0x1bc34b805900a6) (w 0x1bc34b803100fe 0x66065809a802b 0x560298b170029 0x1b0200fc15f0291))) (q (q (w 0x9e40114015802a 0x9e401740238da6 0x1142011c0230d46 0x15ac364839b080a) (w 0x1baa017c6d30d66 0x1cc5964031962e 0x8c0178a3480a7 0x3640604023802a)) (q (w 0x1acc053814e805f 0x23408b808a80b3 0x2dc009806d0376 0xe4c24382e10ac6) (w 0x1acc134800b0732 0x8c35981030a86 0x101c020899c8047 0xe6c0ef848705c2)))))) (q (q (q (q (q (w 0x1b241c985ff0d66 0x1baa011c6d30046 0x3d42d740418512 0x114437582cd0812) (w 0x102037c0eb0d66 0x1b241cd840508a2 0x5402c86b300de 0xa011c6d30046)) (q (w 0xc0416382c902b6 0x172c35180cf081e 0x541c3855f06e2 0x8c35986d3021e) (w 0x3ac22880308007 0x1b240c284868083 0xc36986b30082 0x198a001c023002a))) (q (q (w 0x55c0d54023830e 0xf4c0b7805d041e 0x115c1e680b70cb2 0xa4401a8b85027e) (w 0x22dc52b869500ee 0x2c00a84750832 0x1a32020c0d30006 0x108402cc3d9003e)) (q (w 0x1be4eb88b680bb 0x1f600583d11241 0x1f420c806f02c5 0x80c1478041050a) (w 0x540018a5701a6 0x106c05640418016 0x62c28f891680df 0x11d403780ad02de)))) (q (q (q (w 0x6c34a406f8016 0x1304037806900ee 0x1e400d406f802a 0x6e2608543001a) (w 0xc14488827b1421 0x2b4057800b0836 0x3400d869500ee 0x540378023006a)) (q (w 0x15a00dc0030082 0x106c33e83fb00d2 0x2dc346820f0232 0xf341668139009e) (w 0x11d401a86eb001a 0x5ec0058183098a 0x80c0c18543044a 0x106c02c4023802a))) (q (q (w 0x62c32c8048809f 0x1640b78049806a 0x1dc00a8475009e 0x10400d80230d2a) (w 0x2b7a011c0030d66 0x19d401c813b0066 0x1a5414886eb0092 0x6c01182030b92)) (q (w 0x1acc00180150082 0x8e14881a08037 0x5fa00dc01b002a 0x1bac04180c9130a) (w 0x1061d2812c8067 0x1a5403b805d0a65 0x12600a8281024a 0x11e0058119008d))))) (q (q (q (q (w 0x1acc00d80491469 0x1e7400f401b8006 0xefc1a1401f8d12 0x1b7a027c4050093) (w 0xefc0bb405782fe 0x1be48380dc80b3 0x1260248057080a 0x99a00fc421003d)) (q (w 0xd8c51881570232 0x14cc210868a80af 0x138426984e70876 0x26e41a68b21055a) (w 0x3e40a48b45016e 0xe1c31c83930ac6 0x1e600580b50a86 0x62c0b1820f00b5))) (q (q (w 0x1fe210813302ae 0x19402d8057102d 0x1fc005818b02c6 0x2d4148807900d2) (w 0x6c35986db050a 0x5414785430006 0x3fa02bc6b30062 0x84c10886750176)) (q (w 0x1dc0cd846900c6 0x172c02b86950522 0x15e359801506e2 0x524064898500b1) (w 0x16e1c9856301f2 0x1cc036855b00b1 0x17d417f891300b6 0x1b2436d805b8726)))) (q (q (q (w 0x15e00d86b300ae 0x28d425f80b50885 0xc02b801b034a 0x2fc0974063802a) (w 0x1b2400a86db0136 0x15c00d83df00c6 0xbf41d140638006 0x2dc06d80df0dee)) (q (w 0x100c2208801063e 0x2b3a032c00b034a 0x107c17e84a7063e 0x62c32c87870776) (w 0x16042f2818d0232 0x7d403280fb0292 0x1acc03b81a5005e 0x7c299402f8016))) (q (q (w 0x13c037401f8502 0x2614024800b003e 0x11a430380fb0192 0xbc36483710336) (w 0x1a5400580770d66 0x15c00d801500c6 0x292c290401b8006 0x2c0d28281074a)) (q (w 0x14bc0368350803f 0xbfc065895700a6 0xe4c2b186af0d2e 0xe1c2af81c6805f) (w 0x13e28282fa8093 0x245202bc00b0445 0xd3402b83d100aa 0x80c26784d309ce))))))) (q (q (q (q (q (q (w 0x3202ac00b0872 0x22dc01a868d008e 0x13145c488d10832 0x18e411980550826) (w 0x241c1814047870e 0x3ec085810700ba 0x11c34a819b00ee 0x1a8c00583990892)) (q (w 0x54001801b0d66 0x22c2023c01b0386 0x2c425847f069a 0x225418388aa80ab) (w 0xe1c2af8035001a 0x20a448a804f0016 0xd600a84c30662 0x157c027c42b1399))) (q (q (w 0x27c3704057870e 0x15c34a80350db6 0x97430c85230a1e 0x1a8c3598015067e) (w 0xd6023801b0006 0xbc024805b0d3d 0x6c02380350d92 0xc201aca35005f)) (q (w 0xd400186b30082 0xcc3594041802a 0xdc430380cb073e 0x32c05883bd025a) (w 0xc02086c90d46 0x10600a80350036 0xe4c2b18adf136d 0x23c16140478016)))) (q (q (q (w 0xe4c2b18adf0d2a 0x18b414e838c8093 0x17fc01683b5069a 0x15e00580b70726) (w 0xef41ea81690719 0x33405e86e100ae 0x3ac22886b30092 0x32c0244057805a)) (q (w 0x67a02bc0570d92 0x1b5c0b880b3130a 0xdc430380850daa 0x9202dc3930ac6) (w 0xe3410781530532 0x1dc5a4872f006e 0xb43708a570d2a 0x167c1c98563019a))) (q (q (w 0x11c075800b06ee 0x15c016804701d2 0x4743558590804b 0x15c01286c90196) (w 0x5640cd89b6804b 0x96005802d004a 0xe3433d810f00bd 0xb8a01bc02d053a)) (q (w 0x5ac2e1862504ae 0x76426282d10412 0x11cc0348695035a 0xb842a58b490602) (w 0xe4c2b182e5021e 0xdc36980578a46 0x12406586c9017a 0xa743344037804a))))) (q (q (q (q (w 0x3b42ad826d0093 0x1761c985630a96 0x14c02e80bd0091 0xe4c2b180370d5a) (w 0xb402b805a806f 0x13ac1b94049818e 0x66c4c285dd078e 0x1b541c6860f0d2a)) (q (w 0xb409180c70092 0x2a2012c037004a 0x144076854d0636 0x1ad435680530a96) (w 0xe4c2b18037004a 0x23c34a4025805a 0x56400e819b006f 0x85a012c025005a))) (q (q (w 0x1ecc397816703ba 0x1684181832906ce 0x261458a810b0bc2 0x167c0a680770336) (w 0x1124172823306ee 0x31c06180cb07be 0x2b3c20c89068093 0x14600582fd060a)) (q (w 0x12601280490d65 0x884105816504e5 0x157c0348695098a 0x1241c380f908d2) (w 0x3ec09280d08093 0x1b2402480250882 0x1a8c02380b70196 0xac36f4025805a)))) (q (q (q (w 0x8cc2898b2f02da 0xe1c2af81b30d46 0x19fa023c3770b3e 0x141c5a284ad0f8e) (w 0x6cc016869f00ee 0x2cbc0b686da8093 0x6cc02482330a26 0xe1c2af83930ac6)) (q (w 0x1b8402383770b3e 0x171a024c02d004a 0x25411782e30ab2 0x13f40f0807100d6) (w 0x141c095848710be 0x7434e815904e2 0x15940d982e50d3e 0x76012802d06ee))) (q (q (w 0x144c42f87a7165d 0x148c024801d0466 0x157c2cf8565008e 0x94016838706ee) (w 0x12a00ec6e10366 0xffa023c0cb005a 0x2c21087c7091a 0x1b2402381748093)) (q (w 0x110c34a801d078a 0x13f2023c025005a 0x9c424380ef01e2 0x1b8401681590d3a) (w 0x12e0238695003a 0x15e375805f0da5 0x158c13c884d0d92 0x664118405b8726)))))) (q (q (q (q (q (w 0xb8c09581290702 0x171c31e834d03ba 0x2ba41f9811308be 0x8a4115826b00d6) (w 0x13f40a480c3018e 0x148c13c839f01de 0x190c2b185ff00b6 0xb9402583710726)) (q (w 0x1b840d980250886 0x760238695003a 0x134c267837d06b9 0x17b403a8004808f) (w 0x133c42c837d06ba 0x8cc36d843b09a6 0x941c386390abe 0x12e083810b021e))) (q (q (w 0x12c1e280330d91 0x181c3708443005a 0x9e4012817506e2 0x11c21d86da8067) (w 0xc040db80050bda 0xb41ef83c50466 0x12e36483870c72 0x1b2406180c700ae)) (q (w 0x110c019884d073e 0x5d41c985630dc2 0xfcc1524033804a 0x5840ae815109c2) (w 0xcec25e84e7149a 0xac41a6853307fe 0x12448484210f8e 0x1864221802d07b2)))) (q (q (q (w 0x2c07d80250712 0x5443b9404984f2 0x19c41c286890526 0x3f402340578d9e) (w 0x97c2e185ed05c6 0x6dc26782d1000a 0x8cc180843b03b2 0x21341c3863908e6)) (q (w 0x31c06183930ac6 0x1ec3694005873e 0x15c00280eb08a2 0x30c06380bd0096) (w 0x124426839f0d92 0xe4c2b180330a46 0x110c01682e502ea 0x7600e86e1004a))) (q (q (w 0x72019c31f08b1 0x22cc21e4049816a 0x261430a85ef008e 0xf7c31c8483020e) (w 0x7423480cb018e 0x1a541c3855f0466 0x12434a819b0092 0x43c3d389cc803b)) (q (w 0xe1c2af8695005a 0x1a5400e819b004a 0x5f4234401d8092 0x66a012c19b01f6) (w 0x1a5400e802504f2 0x16200ec1750092 0x743594025910e 0xfcc59984be803b))))) (q (q (q (q (w 0xd3455d84d6808f 0x2c1c3863909a6 0x12e00583b88093 0xeca02bc00b0775) (w 0x2c1da40598016 0x17600587f280b7 0x26aa031c00b06d5 0x2c51f40658016)) (q (w 0x1ae0058a0880d3 0x2422036c00b0241 0x2c485406f8016 0x1ce005872a80e3) (w 0x6c203ac00b06e9 0x2c3c340798016 0x86005802080f7 0x1ed2005c00b04a9))) (q (q (w 0x130c34a407f972a 0x2160e586948107 0x1a52044c1c90d29 0x283c34a408b92f6) (w 0x23e0f885c4811b 0x1a52048c0e30d29 0x120434a4099849e 0x1f60f8807c8137)) (q (w 0x1b0200ac01d0029 0x7c075409f803a 0x13c359401f88a2 0x13e1bb85b904d2) (w 0x7c364807f0db5 0x9a4027832f0872 0x540a783870c2e 0x7401a86a8803f)))) (q (q (q (w 0x27c00f8030809f 0x6436f401f8d66 0x7e069801e8033 0x1afc3f080e70009) (w 0x148c00f801d0d7a 0x5e4027801d006a 0x7a436d4005803a 0x160a680048063)) (q (w 0xbe04f801d005d 0x8cc375802b0dc1 0x7c002802f0d66 0x9a459f8046800b) (w 0x102015c005003e 0x74360802f803a 0x54015801f0886 0xf1400c86c8802b))) (q (q (w 0x9a400e800307be 0x110c04f8015000a 0x27c3598933003e 0x27c01783710b96) (w 0x164f784508007 0x1a8a00ac4af0e29 0x6c04f40038006 0x1f2001c01d0006)) (q (w 0xaa4001401988ea 0xc07b823a8037 0x7e26889f2803b 0x7427282bd134e) (w 0x12744a8402b8006 0x2c476842100de 0xaa005c0030236 0xd1c336402f829e))))))))) (q (q (q (q (q (q (q (w 0x1bac018817109ae 0x16141b886070d46 0xfe41f8403586ee 0x46c035834d0062) (w 0x1b8437480350d1a 0xc0d680890006 0x11e4c780028083 0x8b439a83c70029)) (q (w 0x3941fc87bd12aa 0x1a8c36d86eb0062 0x1c5c1b8864f0c0e 0x561c38639072a) (w 0x1b84023868d0dd2 0xbe0a7802f0082 0x135c1a3829d04f9 0x16140d686a30062))) (q (q (w 0xbc0a786e106ee 0x13e16080028083 0xe7c35180bd01c1 0xbc020804f01f6) (w 0x1b6c01980208083 0xa010c003027a 0x21400140338482 0x1f608f800280df)) (q (w 0xa03fc11b0005 0xaf400140858576 0x28615f8002813f 0xa051c01b0221) (w 0x22400140a781ee 0x2a612680028113 0xa055c7a90005 0x240400140ad903a)))) (q (q (q (w 0x2c64d38002815f 0xa045c08b0005 0x1a4001408d811a 0x2ce00d855280d3) (w 0xa05ac44b0005 0x23c00140bf88da 0x2460488002811f 0xa03cc0790005)) (q (w 0x139400140c1885a 0x26604c8002818b 0xa04dc09b0005 0x5540014027804e) (w 0x4600880028193 0xa00dc01b0139 0x53c3704003822a 0x14d405b83ee813b))) (q (q (w 0x8fc05080fb073e 0x82013ca39004e 0xc7c01386c91172 0xc428384d7095a) (w 0xddc2c286a30db6 0x274017814f035a 0x8d405988e28043 0xf7c095807f0092)) (q (w 0xc941bb858500a6 0x206c346402789ae 0x1b043758031004e 0x841b885cb0d46) (w 0x6b4020814f013a 0x25c0c884d28043 0x152013c0c3012a 0x1b2433a83d500e6))))) (q (q (q (q (w 0xc4006884d017a 0xddc2c2839f0d46 0x1f407d83870c72 0xbc010804f007e) (w 0x214014400d829e 0x2e542974021866e 0x213407d806b069a 0x1a8c1bb85850196)) (q (w 0x110c04480210d92 0x42010c00d029e 0x22e4027400d801a 0x1b241bb86a30b0a) (w 0x360488021001a 0x1dbc1e082390db9 0x1092010c6c90076 0x284053809b0066))) (q (q (w 0x34045833f011a 0xa4004801e8053 0xcfc04680a1014e 0x26027800d0116) (w 0x11ec375822d01ad 0x1b6c35183f901ca 0xe1c31c83710c86 0xa61bb85d314be)) (q (w 0xbe1c3863901c9 0xd4019c0370d19 0x1b84374833f0132 0x1b0201ac33f0132) (w 0xd4014c6e90052 0xcfc0048099035a 0xd3c0104009809e 0x442a580530d92)))) (q (q (q (w 0x2400686d30d46 0xe4c2fa83770b0a 0x4442686c88013 0x132c36940218d46) (w 0x3ec00e86e1005e 0x1f241c985ff0012 0x1bc0d6800d072a 0x20c3dc808c803b)) (q (w 0x1ba400a8032805f 0xcfc01786e10056 0x27a00ac00d0012 0x7406280b1003e) (w 0x34004833f005e 0xcfc01780150052 0x8200ac009001a 0x3ec00a83770b0a))) (q (q (w 0x14c35140098012 0x43401886e10036 0x16140a786d30212 0x561ca87c906ee) (w 0x152c018801b0dc1 0x52401380130da6 0x16140a78015028e 0x18e41ca87c906ee)) (q (w 0x440024013870e 0x4c1f984bf0152 0x34004814f0886 0x1b84029801a800b) (w 0x17c084810d0062 0xddc2c2833f0132 0xf8a004c3950f92 0x1b241aa8957068e)))))) (q (q (q (q (q (w 0x1bac36984090012 0xe4c35185850bfe 0x14008800986ee 0x1340644013801a) (w 0x4e35180130d92 0x14c204834f072d 0xf409a86eb0dc2 0x1b2442680cb12ae)) (q (w 0x1a8c1bb85850022 0x3400280090026 0x12da002c14d0122 0x2605f8005035a) (w 0x3620a81e70849 0xd72009c22d04dd 0x186c30f85eb1312 0xbc4270837908e2))) (q (q (w 0x190c0b3826b1012 0x5606384e906e2 0x7fc0d7819905e1 0x4e00a801303fa) (w 0x2e02004c0ab0011 0x560b0808f04ca 0x2600280a50011 0x4da00dc0770009)) (q (w 0x7600282fd00a2 0xef41ea83ad0719 0x140400c805b00ca 0x5402780a1001a) (w 0x32c0a486c901f6 0xddc07c8585016e 0x2400d8203000a 0x3600480d30d46)))) (q (q (q (w 0x2ca00ac0d30011 0x2b3c19283211036 0x19d41ea804b05fa 0x2f406180b70dc2) (w 0x384360401b818e 0x5242e985e70036 0x158c4ab86c90dd6 0xddc07c80bd0726)) (q (w 0x1dc002800d002a 0xfe4009401b800a 0x16e437586e10dd2 0x167c22483710c86) (w 0x3e406380c306ee 0xe4c2b1814912ae 0x2400d8077000a 0x1a8c00a8005001a))) (q (q (w 0x2e00580468013 0x1ec0c5828f0005 0x9b2006ca1f0eb2 0x3ec00686d301aa) (w 0x3e40cd80b90176 0x2414880770cea 0x2224093400d800a 0xe4c13b860d1642)) (q (w 0x3436086eb0cea 0x24002802d0522 0xc6403986c6801b 0x17417d806700e2) (w 0x1c016800b0eb2 0x156c1368568800f 0x1a005c093021a 0x3c00586d3015e))))) (q (q (q (q (w 0x66c036820f01f6 0x1dc36080f9081e 0x14004802d04d2 0x1e069800d0732) (w 0x2e52d84ed02e1 0x174c37586e9081e 0x1b041c983770c1a 0x14016800d000e)) (q (w 0x11401240078012 0x1b2436d84950292 0xe4c2b185e700ee 0x1e00380d3000a) (w 0x124a006c9d700f5 0x4e02c80630716 0x2b405a846100ad 0x340c5401581b2))) (q (q (w 0x58c00185050832 0x275c48a4003967e 0xbf434680131186 0x17a4300813713ba) (w 0x13a006c6d30dc2 0x230c07d853503ce 0x15dc2c2868d0292 0x6400186d3001a)) (q (w 0x2cfc0b186e1002a 0x1409f8975051e 0x1c00480230406 0xbb2001c00500ee) (w 0x179c00e804b077a 0x103c10883710c86 0x66c07d80f9016e 0x3622480050726)))) (q (q (q (w 0x112400685a7010d 0x36374802d0d82 0x15342d483c70369 0xc40368043001e) (w 0x66c3218093001a 0xc374837101f2 0x1400480770dc2 0xd5c0974003800e)) (q (w 0xa44518400d8102 0x1a403083630282 0x58c19c8405173e 0x342ae825709de) (w 0x172c378814901f6 0x84c108828f14be 0x1954002802d0d82 0x1b4a007c6eb0c22))) (q (q (w 0x157400784ef05aa 0x184432a800d1112 0x1b0410982110dd6 0x7fa007c005005a) (w 0x28c0d6800102e6 0x613483df008e 0x1b4c09b80171311 0x163430385e30002)) (q (w 0x26344c3800d0aea 0x52416d88890126 0x206c52f84e30296 0x3c2e9859f0b0a) (w 0x1b0410984490dd6 0x872000c005005a 0x184400681fb0b96 0x1bac00280010972))))))) (q (q (q (w 0x622000c02d0d82 0x158c07d80750072 0xe4c0cd860700f2 0x1dc3648371032e) (w 0x1584093400d8dd6 0x66c33a860d0086 0xc4148839301f2 0x1b8437580050002)) (q (w 0x174c306800a8003 0x1ba41bb8393081e 0x1bac360800d0002 0x24016800300ee) (w 0x302000c007000a 0x1dc000814901f6 0x11a40024003800a 0x60008010800b))) (q (q (w 0x1e000844f0009 0x1c001c57b0005 0x2401680068013 0x1b240658004800f) (w 0x600180010d46 0x895b000d 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h48 h55 h59 h61 h79 h92 h94 h95 h103 h112 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u38 := (R u48 (R u40 (R u39 Z2013 39) 40) 48)
  have u36 := (R u48 (R u40 (R u39 Z2016 39) 40) 48)
  have u56 := (R u48 (R u40 (R u39 Z2019 39) 40) 48)
  have u8 := (R u48 (R u40 (R u39 Z2020 39) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3914 u8 8) u56 56) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1167,(R Z2327 u125 125),Z3741⟩,⟨(R u72 Z400 72),(R u92 Z1421 92),(R (R Z2699 u114 114) u120 120),Z3945⟩,⟨(R u15 Z621 15),(R u39 Z1764 39),Z2997,(R u15 Z621 15)⟩,⟨Z960,(R u34 Z2131 34),Z3464,Z960⟩⟩,⟨⟨(R u65 Z126 65),(R u72 Z1216 72),Z2365,Z3800⟩,⟨(R u65 Z441 65),(R u92 Z1441 92),Z2739,Z4045⟩,⟨(R Z665 u79 79),(R u39 Z1866 39),(R (R Z3118 u123 123) u128 128),(R Z665 u79 79)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z2195 u47 47) u59 59),Z3545,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u1 Z207 1),Z1267,Z2525,Z3854⟩,⟨Z522,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u127 Z2843 127),(R (R Z4075 u56 56) u120 120)⟩,⟨(R Z722 u94 94),(R u98 Z1949 98),(R u63 Z3265 63),(R Z722 u94 94)⟩,⟨Z1053,(R u48 Z2229 48),Z3596,Z1053⟩⟩,⟨⟨(R u72 Z287 72),(R u92 (R u82 Z1316 82) 92),Z2639,Z3885⟩,⟨(R Z561 u79 79),Z1525,(R (R Z2961 u123 123) u125 125),(R (R Z4158 u56 56) u120 120)⟩,⟨(R u82 Z910 82),(R Z2089 u33 33),Z3335,(R u82 Z910 82)⟩,⟨(R u18 Z1094 18),Z2285,Z3670,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1179 u95 95),(R u48 Z2332 48),Z3759⟩,⟨(R (R u72 Z404 72) u104 104),(R u92 Z1426 92),(R (R Z2721 u55 55) u61 61),Z3955⟩,⟨(R u15 Z631 15),Z1792,(R Z3013 u114 114),(R u15 Z631 15)⟩,⟨(R Z964 u81 81),(R u98 Z2148 98),Z3489,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R Z2377 u112 112),Z3808⟩,⟨(R u65 Z449 65),Z1447,(R Z2751 u125 125),Z4050⟩,⟨(R Z670 u79 79),(R (R Z1877 u33 33) u38 38),(R Z3198 u61 61),(R Z670 u79 79)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2201,Z3559,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z226 65),Z1274,Z2594,Z3864⟩,⟨(R u15 Z530 15),Z1502,Z2912,(R (R Z4120 u56 56) u120 120)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u40 (R u39 Z1965 39) 40),(R u63 Z3271 63),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1063,(R u48 Z2236 48),Z3613,Z1063⟩⟩,⟨⟨Z300,Z1341,(R Z2644 u123 123),Z3924⟩,⟨(R (R Z590 u16 16) u28 28),(R (R (R Z1629 u16 16) u28 28) u31 31),Z2966,(R (R Z4163 u56 56) u120 120)⟩,⟨Z926,Z2097,Z3424,Z926⟩,⟨(R u82 Z1114 82),(R (R Z2302 u47 47) u61 61),Z3688,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1184,(R u48 Z2341 48),Z3764⟩,⟨(R u1 Z411 1),(R u92 Z1430 92),(R (R Z2726 u55 55) u61 61),Z3959⟩,⟨Z643,(R u98 Z1827 98),Z3085,Z643⟩,⟨Z970,(R u98 Z2158 98),Z3496,Z970⟩⟩,⟨⟨Z175,Z1247,(R u127 Z2420 127),Z3817⟩,⟨Z486,Z1464,(R (R (R Z2776 u38 38) u50 50) u56 56),Z4060⟩,⟨(R Z695 u16 16),Z1898,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z695 u16 16)⟩,⟨Z1032,Z2214,Z3574,Z1032⟩⟩,⟨⟨(R u65 Z233 65),(R Z1283 u81 81),(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨Z542,Z1507,(R (R Z2935 u59 59) u61 61),Z4128⟩,⟨Z815,Z2067,Z3319,Z815⟩,⟨(R Z1070 u81 81),Z2257,Z3618,(R Z1070 u81 81)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z2670 u36 36) u50 50) u56 56),Z3934⟩,⟨(R u92 Z605 92),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2977,(R u92 Z605 92)⟩,⟨(R Z940 u17 17),Z2109,Z3439,(R Z940 u17 17)⟩,⟨Z1129,Z2309,Z3719,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1210,Z2361,Z3789⟩,⟨(R u1 Z423 1),(R u92 Z1437 92),Z2732,Z4035⟩,⟨Z653,(R u98 Z1840 98),Z3111,Z653⟩,⟨(R u18 Z983 18),Z2170,Z3524,(R u18 Z983 18)⟩⟩,⟨⟨Z194,(R Z1260 u17 17),Z2488,Z3837⟩,⟨(R u15 Z513 15),(R (R Z1473 u31 31) u61 61),Z2789,Z4068⟩,⟨(R Z718 u94 94),(R u98 Z1936 98),(R (R Z3229 u94 94) u128 128),(R Z718 u94 94)⟩,⟨(R Z1044 u17 17),(R Z2221 u123 123),Z3579,(R Z1044 u17 17)⟩⟩,⟨⟨(R u72 Z275 72),(R u18 Z1293 18),Z2630,Z3881⟩,⟨Z554,Z1512,Z2948,Z4153⟩,⟨(R u18 Z894 18),Z2080,Z3325,(R u18 Z894 18)⟩,⟨(R u18 Z1081 18),Z2269,Z3635,(R u18 Z1081 18)⟩⟩,⟨⟨(R u72 Z329 72),(R u92 Z1370 92),Z2683,Z3938⟩,⟨Z613,(R u98 Z1739 98),(R Z2991 u50 50),Z613⟩,⟨Z950,(R u34 Z2119 34),Z3458,Z950⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2323 u125 125),Z3733,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1171,(R Z2328 u125 125),Z3745⟩,⟨(R (R u72 Z401 72) u104 104),(R u92 Z1423 92),Z2700,Z3946⟩,⟨(R u15 Z622 15),(R (R Z1770 u33 33) u36 36),Z2998,(R u15 Z622 15)⟩,⟨Z961,(R u34 Z2134 34),Z3465,Z961⟩⟩,⟨⟨(R u65 Z127 65),(R u72 Z1222 72),Z2374,Z3801⟩,⟨(R u65 Z443 65),(R u92 Z1442 92),(R Z2747 u125 125),(R (R Z4046 u56 56) u120 120)⟩,⟨(R Z666 u79 79),(R u39 Z1867 39),Z3177,(R Z666 u79 79)⟩,⟨(R u82 Z1008 82),(R (R Z2196 u47 47) u59 59),Z3546,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1268,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3858⟩,⟨(R u15 Z524 15),(R (R Z1498 u94 94) u125 125),(R u127 Z2847 127),Z4077⟩,⟨(R Z723 u94 94),(R u98 Z1950 98),(R u63 (R u48 Z3267 48) 63),(R Z723 u94 94)⟩,⟨Z1057,(R u48 Z2230 48),Z3598,Z1057⟩⟩,⟨⟨(R u72 Z288 72),(R u82 Z1322 82),(R Z2641 u123 123),Z3886⟩,⟨(R Z563 u79 79),Z1526,(R Z2962 u123 123),Z4160⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2091,Z3337,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1103 82),(R (R Z2297 u47 47) u61 61),Z3680,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1180 u95 95),(R u48 Z2333 48),Z3760⟩,⟨(R (R u72 Z405 72) u104 104),(R u92 Z1427 92),(R (R Z2722 u55 55) u61 61),Z3956⟩,⟨(R u15 Z632 15),(R (R Z1793 u97 97) u103 103),(R Z3015 u114 114),(R u15 Z632 15)⟩,⟨(R Z965 u81 81),(R u98 Z2151 98),Z3491,(R Z965 u81 81)⟩⟩,⟨⟨Z139,Z1236,(R Z2378 u112 112),Z3809⟩,⟨(R u65 Z450 65),Z1452,(R Z2752 u125 125),Z4054⟩,⟨Z671,Z1886,(R Z3200 u61 61),Z671⟩,⟨(R u82 Z1012 82),Z2207,Z3560,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2610,Z3866⟩,⟨(R u15 Z531 15),Z1503,Z2932,Z4122⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u48 Z3274 48) 63),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1064,(R u48 Z2242 48),Z3614,Z1064⟩⟩,⟨⟨(R u15 Z314 15),Z1355,(R Z2645 u123 123),Z3925⟩,⟨(R u92 Z594 92),(R (R Z1630 u16 16) u31 31),Z2968,(R (R Z4164 u56 56) u120 120)⟩,⟨Z934,Z2102,Z3427,Z934⟩,⟨(R u82 Z1115 82),Z2303,Z3697,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1187,(R u48 Z2342 48),Z3773⟩,⟨(R u1 Z417 1),(R u92 Z1432 92),Z2727,Z3960⟩,⟨Z650,(R u98 Z1828 98),(R (R Z3093 u28 28) u59 59),Z650⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3498,(R u18 Z971 18)⟩⟩,⟨⟨(R u72 Z184 72),Z1248,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3823⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),(R (R (R Z2779 u38 38) u50 50) u56 56),(R (R Z4061 u56 56) u120 120)⟩,⟨Z701,(R (R Z1900 u97 97) u103 103),(R (R (R Z3226 u94 94) u125 125) u128 128),Z701⟩,⟨Z1038,(R Z2217 u123 123),Z3575,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R Z1285 u81 81),Z2621,Z3875⟩,⟨Z546,Z1508,(R (R Z2938 u59 59) u61 61),(R (R Z4129 u56 56) u120 120)⟩,⟨(R u72 Z817 72),Z2070,Z3321,(R u72 Z817 72)⟩,⟨(R Z1072 u81 81),Z2258,Z3619,(R Z1072 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z2673 u36 36) u50 50) u56 56),Z3935⟩,⟨(R u92 Z607 92),(R (R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u38 38) u50 50),Z2978,(R u92 Z607 92)⟩,⟨(R Z941 u17 17),(R Z2112 u97 97),Z3445,(R Z941 u17 17)⟩,⟨Z1130,Z2313,Z3721,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u72 Z1211 72),Z2362,Z3793⟩,⟨(R u1 Z424 1),(R u92 Z1438 92),Z2733,Z4039⟩,⟨Z654,(R u98 Z1841 98),(R u92 Z3112 92),Z654⟩,⟨(R u82 Z997 82),Z2174,Z3536,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1262,Z2499,Z3840⟩,⟨(R u15 Z517 15),Z1490,Z2799,Z4069⟩,⟨Z719,(R u98 Z1937 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z719⟩,⟨(R Z1046 u17 17),(R Z2222 u123 123),Z3589,(R Z1046 u17 17)⟩⟩,⟨⟨(R u72 Z276 72),(R u18 Z1297 18),Z2632,Z3882⟩,⟨Z558,Z1513,Z2958,(R (R Z4154 u56 56) u120 120)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2083,Z3327,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1083 18),(R Z2271 u112 112),Z3639,(R u18 Z1083 18)⟩⟩,⟨⟨(R u72 Z332 72),(R u92 Z1375 92),Z2693,Z3939⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2992,Z618⟩,⟨Z951,(R u34 Z2122 34),Z3460,Z951⟩,⟨(R (R Z1153 u31 31) u55 55),Z2324,Z3735,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1176 u95 95),Z2329,Z3756⟩,⟨(R (R u72 Z402 72) u104 104),(R u92 Z1424 92),Z2710,Z3950⟩,⟨Z628,Z1780,Z3003,Z628⟩,⟨Z962,(R u34 Z2137 34),Z3467,Z962⟩⟩,⟨⟨(R u65 Z128 65),(R u72 Z1225 72),Z2375,Z3803⟩,⟨(R u65 Z446 65),(R u92 Z1444 92),(R Z2748 u125 125),Z4048⟩,⟨(R Z667 u79 79),(R u39 Z1868 39),Z3195,(R Z667 u79 79)⟩,⟨(R u82 Z1009 82),Z2197,Z3547,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1271,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3860⟩,⟨(R u15 Z525 15),(R (R Z1499 u95 95) u125 125),(R u127 Z2850 127),Z4078⟩,⟨(R u15 Z735 15),(R Z1955 u104 104),(R u63 Z3268 63),(R u15 Z735 15)⟩,⟨Z1058,Z2233,Z3602,Z1058⟩⟩,⟨⟨Z293,(R u82 Z1323 82),(R Z2642 u123 123),Z3918⟩,⟨Z565,Z1606,(R (R Z2964 u123 123) u125 125),Z4161⟩,⟨Z917,Z2093,Z3339,Z917⟩,⟨(R u82 Z1108 82),(R (R Z2299 u47 47) u61 61),Z3684,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1181 u95 95),Z2335,Z3762⟩,⟨Z406,(R u92 Z1428 92),(R (R Z2724 u55 55) u61 61),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u15 Z633 15),(R (R Z1794 u97 97) u103 103),(R Z3017 u114 114),(R u15 Z633 15)⟩,⟨(R Z966 u81 81),(R u98 Z2154 98),Z3493,(R Z966 u81 81)⟩⟩,⟨⟨Z141,Z1239,(R Z2379 u112 112),Z3811⟩,⟨(R u65 Z452 65),Z1453,Z2753,Z4055⟩,⟨Z690,Z1887,(R Z3201 u61 61),Z690⟩,⟨Z1023,Z2209,Z3561,Z1023⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z536,Z1504,(R (R Z2933 u59 59) u61 61),Z4123⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2064,Z3317,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1065,Z2252,Z3615,Z1065⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1362 u28 28) u31 31),(R Z2646 u123 123),Z3929⟩,⟨(R u92 Z597 92),(R (R (R Z1631 u16 16) u28 28) u31 31),Z2969,Z4167⟩,⟨Z935,Z2103,Z3434,Z935⟩,⟨(R u82 Z1121 82),Z2304,Z3703,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1205 u8 8) u56 56),(R u48 Z2345 48),Z3774⟩,⟨(R u1 Z420 1),(R u92 Z1433 92),Z2729,(R (R Z4030 u56 56) u120 120)⟩,⟨Z651,(R u98 Z1829 98),(R (R Z3094 u28 28) u59 59),Z651⟩,⟨(R u18 Z974 18),(R u98 Z2161 98),Z3500,(R u18 Z974 18)⟩⟩,⟨⟨(R u72 Z185 72),Z1251,(R u48 (R u40 Z2446 40) 48),Z3830⟩,⟨(R Z509 u66 66),(R (R Z1470 u31 31) u61 61),Z2787,Z4063⟩,⟨Z702,(R (R Z1901 u97 97) u103 103),(R (R (R Z3227 u94 94) u125 125) u128 128),Z702⟩,⟨Z1039,(R Z2219 u123 123),Z3577,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R Z1286 u81 81),Z2623,Z3879⟩,⟨Z547,Z1509,Z2946,Z4131⟩,⟨(R u72 Z820 72),Z2076,Z3323,(R u72 Z820 72)⟩,⟨(R Z1074 u81 81),Z2259,Z3620,(R Z1074 u81 81)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1367 u31 31) u59 59),Z2681,(R (R Z3936 u56 56) u120 120)⟩,⟨(R u92 Z610 92),(R u98 Z1735 98),(R Z2989 u50 50),(R u92 Z610 92)⟩,⟨Z948,(R Z2114 u97 97),Z3447,Z948⟩,⟨Z1132,Z2315,Z3722,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1213,Z2363,Z3794⟩,⟨(R u65 Z437 65),(R u92 Z1439 92),Z2736,Z4040⟩,⟨Z663,(R Z1850 u104 104),(R u92 Z3113 92),Z663⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z2191 u47 47) u59 59),Z3540,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u1 Z205 1),Z1264,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848⟩,⟨(R u15 Z518 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2802 u114 114) u120 120),Z4073⟩,⟨(R Z720 u94 94),(R u98 Z1938 98),(R u127 Z3260 127),(R Z720 u94 94)⟩,⟨Z1051,Z2223,Z3591,Z1051⟩⟩,⟨⟨(R u72 Z277 72),(R u18 Z1305 18),Z2633,Z3883⟩,⟨(R Z559 u79 79),Z1515,(R (R Z2959 u123 123) u125 125),Z4156⟩,⟨(R u82 Z906 82),(R Z2086 u33 33),Z3328,(R u82 Z906 82)⟩,⟨(R u18 Z1087 18),(R Z2275 u112 112),Z3641,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1381,(R (R Z2695 u114 114) u120 120),Z3943⟩,⟨(R u15 Z619 15),Z1746,Z2994,(R u15 Z619 15)⟩,⟨Z952,(R u34 Z2125 34),Z3462,Z952⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2325 u125 125),Z3738,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1177 u95 95),(R u48 Z2330 48),Z3758⟩,⟨(R (R u72 Z403 72) u104 104),(R u92 Z1425 92),Z2719,Z3951⟩,⟨(R u15 Z630 15),Z1781,Z3004,(R u15 Z630 15)⟩,⟨Z963,(R u98 Z2145 98),Z3488,Z963⟩⟩,⟨⟨(R u65 Z129 65),(R Z1230 u120 120),(R Z2376 u112 112),Z3806⟩,⟨(R u65 Z447 65),(R u92 Z1446 92),(R Z2750 u125 125),Z4049⟩,⟨(R Z668 u79 79),Z1872,Z3196,(R Z668 u79 79)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2200,Z3553,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z225 65),Z1273,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3861⟩,⟨(R u15 Z529 15),Z1501,(R (R Z2855 u103 103) u120 120),Z4118⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u40 (R u39 Z1962 39) 40),(R u63 (R u48 Z3270 48) 63),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1059,(R u48 Z2235 48),Z3603,Z1059⟩⟩,⟨⟨(R Z298 u66 66),(R u92 (R u82 Z1329 82) 92),Z2643,Z3923⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1628 u28 28) u31 31),Z2965,(R (R Z4162 u56 56) u120 120)⟩,⟨Z922,Z2096,Z3341,Z922⟩,⟨(R u82 Z1109 82),(R (R Z2300 u47 47) u61 61),Z3686,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨Z88,Z1182,Z2339,Z3763⟩,⟨(R u1 Z408 1),(R u92 Z1429 92),(R Z2725 u61 61),Z3958⟩,⟨(R u15 Z634 15),(R (R Z1795 u97 97) u103 103),Z3071,(R u15 Z634 15)⟩,⟨(R Z967 u81 81),(R u98 Z2157 98),Z3495,(R Z967 u81 81)⟩⟩,⟨⟨(R u72 Z172 72),Z1242,(R Z2381 u112 112),Z3816⟩,⟨Z455,Z1455,Z2762,Z4059⟩,⟨(R Z694 u16 16),Z1888,(R (R Z3224 u125 125) u128 128),(R Z694 u16 16)⟩,⟨Z1027,Z2211,Z3572,Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R Z1282 u81 81),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨Z541,Z1506,(R (R Z2934 u59 59) u61 61),Z4127⟩,⟨(R u72 Z814 72),Z2065,Z3318,(R u72 Z814 72)⟩,⟨Z1069,Z2253,Z3616,Z1069⟩⟩,⟨⟨(R u39 Z316 39),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2656,Z3930⟩,⟨Z604,(R u92 Z1649 92),Z2972,Z604⟩,⟨Z937,Z2106,Z3437,Z937⟩,⟨(R Z1126 u94 94),Z2306,Z3706,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1208 u8 8) u56 56),(R Z2354 u38 38),Z3787⟩,⟨(R u1 Z421 1),(R u92 Z1436 92),Z2730,Z4034⟩,⟨Z652,(R u98 Z1839 98),(R (R Z3096 u28 28) u59 59),Z652⟩,⟨(R u18 Z982 18),(R u98 Z2163 98),Z3521,(R u18 Z982 18)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1259 u17 17),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3835⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),Z2788,Z4064⟩,⟨Z706,(R (R Z1904 u97 97) u103 103),(R (R Z3228 u94 94) u125 125),Z706⟩,⟨Z1043,(R Z2220 u123 123),Z3578,Z1043⟩⟩,⟨⟨(R u65 Z239 65),Z1288,Z2627,Z3880⟩,⟨Z548,Z1510,Z2947,Z4132⟩,⟨(R (R Z826 u79 79) u112 112),Z2077,Z3324,(R (R Z826 u79 79) u112 112)⟩,⟨Z1076,Z2265,Z3632,Z1076⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u92 Z1369 92),Z2682,Z3937⟩,⟨(R u92 Z611 92),(R u98 Z1736 98),(R Z2990 u50 50),(R u92 Z611 92)⟩,⟨Z949,(R Z2115 u97 97),Z3456,Z949⟩,⟨Z1135,Z2317,Z3724,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u72 Z1214 72),Z2364,Z3799⟩,⟨(R u65 Z440 65),(R u92 Z1440 92),Z2738,Z4044⟩,⟨Z664,Z1852,(R u92 Z3117 92),Z664⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),Z3543,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1265,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3849⟩,⟨(R u15 Z519 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2805 u114 114) u120 120),Z4074⟩,⟨(R Z721 u94 94),(R u98 Z1948 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z721 u94 94)⟩,⟨Z1052,(R u48 Z2224 48),Z3595,Z1052⟩⟩,⟨⟨Z281,(R u18 Z1306 18),Z2636,Z3884⟩,⟨(R Z560 u79 79),Z1516,(R (R Z2960 u123 123) u125 125),Z4157⟩,⟨(R u82 Z907 82),(R Z2088 u33 33),Z3333,(R u82 Z907 82)⟩,⟨(R u18 Z1089 18),Z2276,Z3644,(R u18 Z1089 18)⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z1393 u95 95) u123 123),(R (R Z2696 u114 114) u120 120),Z3944⟩,⟨(R u15 Z620 15),(R u39 Z1763 39),Z2995,(R u15 Z620 15)⟩,⟨Z953,(R u34 Z2126 34),Z3463,Z953⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2326 u125 125),Z3739,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
