import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2498365 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 5973352521) (lf 1099011914909499570) (lf 136354877866086)) (node (lf 5838921751) (lf 7852433491) (lf 3473695) (lf 5838921751)) (node (lf 126456052375686) (lf 68725987057755) (lf 3424627) (lf 126456052375686)) (node (lf 31339772715033) (lf 1908841) (lf 15033172003) (lf 31339772715033))) (node (node (lf 7305658333200028598407) (lf 129207314784459) (lf 2039929) (lf 7305658333200028598407)) (node (lf 972878684850651272) (lf 119311441748167) (lf 3473719) (lf 972878684850651272)) (node (lf 128655344099466) (lf 139103322218701) (lf 3506559) (lf 128655344099466)) (node (lf 1414163272303001626) (lf 130307900334283) (lf 12214362166) (lf 1414163272303001626))) (node (node (lf 1171471) (lf 5033746447) (lf 70926889558125) (lf 1171471)) (node (lf 990895282651873428) (lf 119311441764505) (lf 3539279) (lf 990895282651873428)) (node (lf 1369121227708629008) (lf 123710025212121) (lf 138548129792016) (lf 1369121227708629008)) (node (lf 2072765) (lf 1958119) (lf 128655343566906) (lf 2072765))) (node (node (lf 5570256915) (lf 50033618231379) (lf 8658067577) (lf 5570256915)) (node (lf 6509797393) (lf 9150593986187708924056) (lf 3375457) (lf 6509797393)) (node (lf 1548467) (lf 16242229475) (lf 95667980976156) (lf 1548467)) (node (lf 1745101) (lf 130857723101360) (lf 126458467762266) (lf 1745101)))) (node (node (node (lf 9799024774) (lf 14564270279) (lf 68727597867093) (lf 136355683172466)) (node (lf 118209782161559) (lf 14832836821) (lf 3195173) (lf 118209782161559)) (node (lf 32438747504683) (lf 68725718605901) (lf 3424633) (lf 32438747504683)) (node (lf 12416639129) (lf 16712016103) (lf 102266258800686) (lf 12416639129))) (node (node (lf 109961364447366) (lf 128656552321162) (lf 13872528070710125199448) (lf 109961364447366)) (node (lf 50031738724379) (lf 999917878962077846) (lf 3391803) (lf 50031738724379)) (node (lf 25841409253391) (lf 139103053652125) (lf 9663963152) (lf 25841409253391)) (node (lf 103366643826842) (lf 1071986469458690218) (lf 12214640694) (lf 103366643826842))) (node (node (lf 122891) (lf 183623408467982) (lf 14020102025498824900668) (lf 122891)) (node (lf 221199) (lf 136903762043081) (lf 3408215) (lf 221199)) (node (lf 1466419) (lf 1013431976714764496) (lf 100065759117336) (lf 1466419)) (node (lf 12617973936) (lf 16040911023) (lf 14630469699) (lf 12617973936))) (node (node (lf 14161240211) (lf 50033618214931) (lf 3187075) (lf 14161240211)) (node (lf 417827) (lf 1558296054712647754) (lf 3342691) (lf 417827)) (node (lf 2007225) (lf 893029) (lf 117658213859356) (lf 2007225)) (node (lf 6912811079) (lf 64329148424243) (lf 138553095848026) (lf 6912811079)))) (node (node (node (lf 9597689991) (lf 14027399305) (lf 16712114419) (lf 9597689991)) (node (lf 963870386017198214) (lf 16443416725) (lf 3408175) (lf 963870386017198214)) (node (lf 58827831894059) (lf 139103322218715) (lf 3375485) (lf 58827831894059)) (node (lf 2039993) (lf 1925227) (lf 123156980039726) (lf 2039993))) (node (node (lf 11476770955) (lf 14832738507) (lf 136905641238713) (lf 11476770955)) (node (lf 6107389979) (lf 66526963769431) (lf 3350935) (lf 6107389979)) (node (lf 1360112928808026126) (lf 9298167940976811278492) (lf 117657408552976) (lf 1360112928808026126)) (node (lf 68723570860061) (lf 68726792478797) (lf 136351656640566) (lf 68723570860061))) (node (node (lf 95667176464518) (lf 15101206733) (lf 139104664527037) (lf 95667176464518)) (node (lf 237593) (lf 123709622493337) (lf 3539287) (lf 237593)) (node (lf 63225878437907) (lf 123709823844560) (lf 123155503644696) (lf 63225878437907)) (node (lf 12617973936) (lf 16040927409) (lf 123159664394326) (lf 12617973936))) (node (node (lf 14295441557) (lf 133605092925651) (lf 3449251) (lf 14295441557)) (node (lf 30239724216359) (lf 122610245066907) (lf 3539303) (lf 30239724216359)) (node (lf 1396146674501730326) (lf 1612345848116068390) (lf 128653330300956) (lf 1396146674501730326)) (node (lf 56630687883271) (lf 1666395090623021106) (lf 136354475212896) (lf 56630687883271)))) (node (node (node (lf 13355835527) (lf 1663051) (lf 139104933028053) (lf 13355835527)) (node (lf 101715094462601) (lf 1540279456911474710) (lf 3522863) (lf 101715094462601)) (node (lf 129204361715851) (lf 139103053766861) (lf 3383707) (lf 129204361715851)) (node (lf 33539064487963) (lf 1630362445917470762) (lf 133052584837166) (lf 33539064487963))) (node (node (lf 11476885643) (lf 14027432077) (lf 136905573990584) (lf 11476885643)) (node (lf 120407060603019) (lf 66526963769417) (lf 3342661) (lf 120407060603019)) (node (lf 1071953480082866318) (lf 14967070935) (lf 126453501706256) (lf 1071953480082866318)) (node (lf 16980091067) (lf 139104127639757) (lf 119859250413626) (lf 16980091067))) (node (node (lf 936845489248256140) (lf 123709085524113) (lf 139104060407996) (lf 936845489248256140)) (node (lf 794649) (lf 136904298930329) (lf 3473755) (lf 794649)) (node (lf 133603213631667) (lf 106994141352965631956762658) (lf 133051108442136) (lf 133603213631667)) (node (lf 811075) (lf 15906513073) (lf 133055269191766) (lf 811075))) (node (node (lf 5838675991) (lf 981902380739747986) (lf 3383707) (lf 5838675991)) (node (lf 127005338427527) (lf 990912328639266970) (lf 3506539) (lf 127005338427527)) (node (lf 101167352135830) (lf 1071984270166999206) (lf 11677319203) (lf 101167352135830)) (node (lf 117661167575174) (lf 133605898215603) (lf 16241279077) (lf 117661167575174))))) (node (node (node (node (lf 1138823) (lf 7047094345) (lf 133605831098546) (lf 138553901154406)) (node (lf 100615582834835) (lf 14564368595) (lf 3490079) (lf 100615582834835)) (node (lf 3825541159) (lf 53332555816989) (lf 3506547) (lf 3825541159)) (node (lf 66524279136281) (lf 66527500755017) (lf 15704342563) (lf 66524279136281))) (node (node (lf 13745036271623) (lf 129206375243915) (lf 70926621122665) (lf 13745036271623)) (node (lf 1269787) (lf 999917878962176198) (lf 3506487) (lf 1269787)) (node (lf 7315234859) (lf 123709890863261) (lf 3539327) (lf 7315234859)) (node (lf 1414163272302936090) (lf 130307900334251) (lf 117659958689846) (lf 1414163272302936090))) (node (node (lf 25839664226311) (lf 183623811153990) (lf 70926889492573) (lf 25839664226311)) (node (lf 8117414155484147122316) (lf 123709622509769) (lf 3162451) (lf 8117414155484147122316)) (node (lf 11879702673) (lf 123710025212113) (lf 85772107743256) (lf 11879702673)) (node (lf 16980091037) (lf 1958063) (lf 133053390143546) (lf 16980091037))) (node (node (lf 10403111059) (lf 63227757764691) (lf 8658067553) (lf 10403111059)) (node (lf 6509764625) (lf 1794139) (lf 3514795) (lf 6509764625)) (node (lf 2007219) (lf 16242262243) (lf 100066027552796) (lf 2007219)) (node (lf 14228750536) (lf 130857454665904) (lf 128657491050586) (lf 14228750536)))) (node (node (node (lf 1105927) (lf 15638012103) (lf 13724936101522781798484) (lf 138554706460786)) (node (lf 118209782145171) (lf 16443449557) (lf 3309861) (lf 118209782145171)) (node (lf 58827026571307) (lf 68725718605853) (lf 3449251) (lf 58827026571307)) (node (lf 16711622839) (lf 15638257865) (lf 11677491246) (lf 16711622839))) (node (node (lf 109961364504713) (lf 1679437) (lf 13872528070710125068344) (lf 109961364504713)) (node (lf 3959644179) (lf 1777753) (lf 3440955) (lf 3959644179)) (node (lf 1360113478899417126) (lf 9298167940976811344076) (lf 95667175669776) (lf 1360113478899417126)) (node (lf 102816283967642) (lf 1071986469458493610) (lf 126456051843126) (lf 102816283967642))) (node (node (lf 122887) (lf 1712209) (lf 14020102025498824769596) (lf 122887)) (node (lf 188431) (lf 119311441666201) (lf 3424599) (lf 188431)) (node (lf 32439284424723) (lf 123709958095064) (lf 102264782405656) (lf 32439284424723)) (node (lf 1540280) (lf 16040960233) (lf 15033172035) (lf 1540280))) (node (node (lf 14161436819) (lf 63228026183699) (lf 3293443) (lf 14161436819)) (node (lf 811043) (lf 1558296054712647706) (lf 3424615) (lf 811043)) (node (lf 1548437) (lf 958565) (lf 119857237147676) (lf 1548437)) (node (lf 6912925767) (lf 1666395641519816786) (lf 126458870415456) (lf 6912925767)))) (node (node (node (lf 10134560903) (lf 15638143177) (lf 139104664576213) (lf 10134560903)) (node (lf 963870385950048390) (lf 1761367) (lf 3440943) (lf 963870385950048390)) (node (lf 58827026554891) (lf 123709890977949) (lf 3391869) (lf 58827026554891)) (node (lf 16711622809) (lf 59930565173323) (lf 11677769774) (lf 16711622809))) (node (node (lf 13624254603) (lf 15906480331) (lf 136904835801273) (lf 13624254603)) (node (lf 50031738707987) (lf 53332287348761) (lf 3547567) (lf 50031738707987)) (node (lf 97318524510375) (lf 9298154428528259072156) (lf 119856431841296) (lf 97318524510375)) (node (lf 68723570745373) (lf 68726792478765) (lf 138550679928886) (lf 68723570745373))) (node (node (lf 1187857) (lf 123709085556881) (lf 139104597410012) (lf 1187857)) (node (lf 237585) (lf 136903762026649) (lf 3359067) (lf 237585)) (node (lf 16308953267) (lf 1859683) (lf 10201374744) (lf 16308953267)) (node (lf 581699) (lf 16040730801) (lf 14362124374) (lf 581699))) (node (node (lf 1237015) (lf 133605361361107) (lf 3482023) (lf 1237015)) (node (lf 30239724199943) (lf 999920078253867210) (lf 3178857) (lf 30239724199943)) (node (lf 1396146124410372118) (lf 1612345298024710182) (lf 133051376877596) (lf 1396146124410372118)) (node (lf 127008023060679) (lf 134706483716307) (lf 138553498501216) (lf 127008023060679)))) (node (node (node (lf 11208417415) (lf 6107537483) (lf 16980582645) (lf 11208417415)) (node (lf 119309428007061) (lf 1540279456911376406) (lf 3178801) (lf 119309428007061)) (node (lf 129205167022219) (lf 139103053766813) (lf 3408255) (lf 129205167022219)) (node (lf 33539064422427) (lf 1630362445917274154) (lf 136351119769646) (lf 33539064422427))) (node (node (lf 13624369291) (lf 15906611405) (lf 136904768684216) (lf 13624369291)) (node (lf 981886983818403986) (lf 66526963769369) (lf 3440975) (lf 981886983818403986)) (node (lf 1071953480082833550) (lf 123160269373654) (lf 128652524994576) (lf 1071953480082833550)) (node (lf 16980091067) (lf 16980484301) (lf 123157785346106) (lf 16980091067))) (node (node (lf 936845489248239752) (lf 14027399313) (lf 3129472) (lf 936845489248239752)) (node (lf 794641) (lf 136903761928345) (lf 3490139) (lf 794641)) (node (lf 133602945163411) (lf 106994141370980030466244642) (lf 136349643374616) (lf 133602945163411)) (node (lf 11953940565911115726914) (lf 15638077617) (lf 136353804124246) (lf 11953940565911115726914))) (node (node (lf 47832447000599) (lf 1089988771796639890) (lf 3522823) (lf 47832447000599)) (node (lf 100067236438150) (lf 1810525) (lf 3539307) (lf 100067236438150)) (node (lf 101167352037526) (lf 8781695141208057757862) (lf 12214255651) (lf 101167352037526)) (node (lf 126457260597382) (lf 134156727894226) (lf 16643981413) (lf 126457260597382))))) (node (node (node (node (lf 1204359) (lf 7047159881) (lf 2007157) (lf 136355146301546)) (node (lf 118207768879251) (lf 14832804051) (lf 3522847) (lf 118207768879251)) (node (lf 7046897705) (lf 68725718605909) (lf 3178869) (lf 7046897705)) (node (lf 1405154423445192728) (lf 66527500754985) (lf 16643981347) (lf 1405154423445192728))) (node (node (lf 84122371432583) (lf 129207314768011) (lf 66528306077785) (lf 84122371432583)) (node (lf 3959660571) (lf 999917878962176150) (lf 3522871) (lf 3959660571)) (node (lf 1433647) (lf 139103322218653) (lf 83572547584016) (lf 1433647)) (node (lf 1414162721943142426) (lf 130307900137643) (lf 119858981978166) (lf 1414162721943142426))) (node (node (lf 139279) (lf 183623811153934) (lf 68726792364093) (lf 139279)) (node (lf 990895282651824268) (lf 136904298930391) (lf 3342675) (lf 990895282651824268)) (node (lf 1450159) (lf 123710025179345) (lf 10200834072) (lf 1450159)) (node (lf 12685090993) (lf 16040943847) (lf 136351925076026) (lf 12685090993))) (node (node (lf 14161207443) (lf 63228026200147) (lf 8658034785) (lf 14161207443)) (node (lf 319523) (lf 51133398212635) (lf 3162467) (lf 319523)) (node (lf 1548473) (lf 827491) (lf 102265050841116) (lf 1548473)) (node (lf 1630279) (lf 129757943038128) (lf 133055537627226) (lf 1630279)))) (node (node (node (lf 4764917767) (lf 14564335817) (lf 139104933028083) (lf 138555109113976)) (node (lf 118209782145159) (lf 16443482325) (lf 3326245) (lf 118209782145159)) (node (lf 58827831877675) (lf 123709890978005) (lf 3187075) (lf 58827831877675)) (node (lf 136901614297241) (lf 16712016073) (lf 117659421818926) (lf 136901614297241))) (node (node (lf 1138699) (lf 6241787981) (lf 13872528070709319761976) (lf 1138699)) (node (lf 6107127827) (lf 66526426882133) (lf 3506491) (lf 6107127827)) (node (lf 1360113478899417102) (lf 8265136760400524181660) (lf 100065222246416) (lf 1360113478899417102)) (node (lf 1548349) (lf 1071985919098699946) (lf 128655075131446) (lf 1548349))) (node (node (lf 385039) (lf 6510223433) (lf 14020102025498287898684) (lf 385039)) (node (lf 1812127759) (lf 136903762043033) (lf 3473751) (lf 1812127759)) (node (lf 63225878470707) (lf 123709958095056) (lf 117657945423896) (lf 63225878470707)) (node (lf 1540272) (lf 16040960209) (lf 16241279043) (lf 1540272))) (node (node (lf 7748434236364146507923) (lf 102158438002440724053245970) (lf 3326211) (lf 7748434236364146507923)) (node (lf 1315106069726691362) (lf 1558296054712582170) (lf 3457383) (lf 1315106069726691362)) (node (lf 2007229) (lf 1612345848116297798) (lf 123155772080156) (lf 2007229)) (node (lf 5839052807) (lf 1666395641519816754) (lf 128657893703776) (lf 5839052807)))) (node (node (node (lf 11208302727) (lf 14564270217) (lf 16980549875) (lf 11208302727)) (node (lf 5972893719) (lf 48934106587159) (lf 3457327) (lf 5972893719)) (node (lf 58827831861259) (lf 139103053766869) (lf 3416479) (lf 58827831861259)) (node (lf 16711622809) (lf 59930565173291) (lf 126455514972206) (lf 16711622809))) (node (node (lf 11476787339) (lf 14832771277) (lf 136905574121688) (lf 11476787339)) (node (lf 50031738707979) (lf 66526426882121) (lf 3178821) (lf 50031738707979)) (node (lf 792729753094504590) (lf 15101321435) (lf 123154966773776) (lf 792729753094504590)) (node (lf 1548475) (lf 16980484331) (lf 12482797626) (lf 1548475))) (node (node (lf 114910844559497) (lf 14027432081) (lf 139104597409980) (lf 114910844559497)) (node (lf 794653) (lf 136904298930377) (lf 3391835) (lf 794653)) (node (lf 16308986035) (lf 63229100089443) (lf 126454038577176) (lf 16308986035)) (node (lf 614467) (lf 15906709713) (lf 126458199326806) (lf 614467))) (node (node (lf 47830433718291) (lf 133605361377491) (lf 3514795) (lf 47830433718291)) (node (lf 56628540203047) (lf 999920078253867162) (lf 3391851) (lf 56628540203047)) (node (lf 828762948696850582) (lf 131407143526567) (lf 136349911810076) (lf 828762948696850582)) (node (lf 127008023044231) (lf 134706483716275) (lf 15435874405) (lf 127008023044231)))) (node (node (node (lf 13355901063) (lf 7181393995) (lf 16712114389) (lf 13355901063)) (node (lf 828746454143238280) (lf 1540278906820018198) (lf 3408183) (lf 828746454143238280)) (node (lf 102266259726474) (lf 139103322218709) (lf 3441023) (lf 102266259726474)) (node (lf 32439015923739) (lf 1630361895557480490) (lf 138550143057966) (lf 32439015923739))) (node (node (lf 13624500363) (lf 14832738445) (lf 1121530463204868280) (lf 13624500363)) (node (lf 981886983818403978) (lf 123709622509781) (lf 3457359) (lf 981886983818403978)) (node (lf 1071952929991475342) (lf 1843297) (lf 133050571571216) (lf 1071952929991475342)) (node (lf 139100906021021) (lf 138554371817676) (lf 12483076154) (lf 139100906021021))) (node (node (lf 1204243) (lf 15101206673) (lf 1958111) (lf 1204243)) (node (lf 1946361873) (lf 8265118743802991411352) (lf 3539291) (lf 1946361873)) (node (lf 133603213598867) (lf 133606435250403) (lf 138548666662936) (lf 133603213598867)) (node (lf 1679561) (lf 130857723298000) (lf 123159932829786) (lf 1679561))) (node (node (lf 5838659603) (lf 1089990970819895442) (lf 3408159) (lf 5838659603)) (node (lf 126456052433063) (lf 53332555817045) (lf 3482023) (lf 126456052433063)) (node (lf 100617260679318) (lf 1071984270166769830) (lf 12482723875) (lf 100617260679318)) (node (lf 1646665) (lf 134156727894194) (lf 16912449637) (lf 1646665))))) (node (node (node (node (lf 1204363) (lf 14027399367) (lf 68727597867123) (lf 138554169589866)) (node (lf 100615582834823) (lf 16443416787) (lf 3178789) (lf 100615582834823)) (node (lf 1400875) (lf 51133398294557) (lf 3375481) (lf 1400875)) (node (lf 1515703) (lf 13282128667113555558440) (lf 100067235512366) (lf 1515703))) (node (node (lf 109960827576454) (lf 119860459298954) (lf 66528305946681) (lf 109960827576454)) (node (lf 6107144219) (lf 972895731106496662) (lf 3211577) (lf 6107144219)) (node (lf 26941189349415) (lf 139103053717661) (lf 85771570872336) (lf 26941189349415)) (node (lf 103366643826858) (lf 1071986469458690250) (lf 123157516910646) (lf 103366643826858))) (node (node (lf 3154255887) (lf 183623811121166) (lf 14020102025498824900700) (lf 3154255887)) (node (lf 221207) (lf 123709622509721) (lf 3359063) (lf 221207)) (node (lf 1450129) (lf 123709890961617) (lf 95667712540696) (lf 1450129)) (node (lf 12617973936) (lf 16040943791) (lf 138550948364346) (lf 12617973936))) (node (node (lf 12013756563) (lf 63228026216531) (lf 3162371) (lf 12013756563)) (node (lf 352291) (lf 50033349713947) (lf 3309923) (lf 352291)) (node (lf 1515669) (lf 860261) (lf 10469531676) (lf 1515669)) (node (lf 5839069255) (lf 1990771) (lf 136354072559706) (lf 5839069255)))) (node (node (node (lf 79187223900077411688054791) (lf 15638077641) (lf 136905641320661) (lf 79187223900077411688054791)) (node (lf 963870386017198226) (lf 14832803989) (lf 3309867) (lf 963870386017198226)) (node (lf 32438747488267) (lf 123709890977997) (lf 3219847) (lf 32438747488267)) (node (lf 1515673) (lf 136355080093896) (lf 119858445107246) (lf 1515673))) (node (node (lf 2885902347) (lf 14027432139) (lf 136905641238745) (lf 2885902347)) (node (lf 3959644171) (lf 48934106603545) (lf 3522875) (lf 3959644171)) (node (lf 1360113478899384334) (lf 9298167940976811344028) (lf 102264245534736) (lf 1360113478899384334)) (node (lf 68723570860077) (lf 1941613) (lf 133053121708086) (lf 68723570860077))) (node (node (lf 95667176464522) (lf 6510223377) (lf 139104664527069) (lf 95667176464522)) (node (lf 157231907782670) (lf 136904298930389) (lf 3490135) (lf 157231907782670)) (node (lf 63225610002451) (lf 123709958062288) (lf 119856968712216) (lf 63225610002451)) (node (lf 1507504) (lf 16040927441) (lf 119861129461846) (lf 1507504))) (node (node (lf 117108525703317) (lf 102158438020455122562727954) (lf 3350935) (lf 117108525703317)) (node (lf 1368103) (lf 1558295504352788506) (lf 3506535) (lf 1368103)) (node (lf 1396146674501828630) (lf 1612345848116297766) (lf 126454307012636) (lf 1396146674501828630)) (node (lf 6912794631) (lf 1666395641519685682) (lf 133055940280416) (lf 6912794631)))) (node (node (node (lf 11208351879) (lf 15638012041) (lf 16443662549) (lf 11208351879)) (node (lf 5973155865) (lf 1540279456911474758) (lf 3506479) (lf 5973155865)) (node (lf 90067113590792198824411146) (lf 121510733455517) (lf 3359103) (lf 90067113590792198824411146)) (node (lf 1531963) (lf 1630362445917470794) (lf 128654538260526) (lf 1531963))) (node (node (lf 13624270987) (lf 15906513101) (lf 136905574121656) (lf 13624270987)) (node (lf 120407060603027) (lf 66526426882073) (lf 3293509) (lf 120407060603027)) (node (lf 1071953480082866342) (lf 15101321431) (lf 9664503824) (lf 1071953480082866342)) (node (lf 12685107357) (lf 15906726093) (lf 117660227125306) (lf 12685107357))) (node (node (lf 936828446616682632) (lf 15101206729) (lf 139104597278908) (lf 936828446616682632)) (node (lf 204817) (lf 123709622395033) (lf 3440987) (lf 204817)) (node (lf 16308920467) (lf 106993846205060452603936802) (lf 128653061865496) (lf 16308920467)) (node (lf 680003) (lf 15906709681) (lf 128657222615126) (lf 680003))) (node (node (lf 3691192343) (lf 133605092909203) (lf 3547567) (lf 3691192343)) (node (lf 56628540137479) (lf 999920078253801626) (lf 3457387) (lf 56628540137479)) (node (lf 101167352135846) (lf 1071984270166999238) (lf 138548935098396) (lf 101167352135846)) (node (lf 126458200129735) (lf 134706483585203) (lf 15704342629) (lf 126458200129735)))) (node (node (node (lf 13356032135) (lf 6107521035) (lf 16980549845) (lf 13356032135)) (node (lf 972878684850667668) (lf 122610110882003) (lf 3424567) (lf 972878684850667668)) (node (lf 128654538793098) (lf 123709890928797) (lf 3473791) (lf 128654538793098)) (node (lf 1414163272303001642) (lf 131407546245347) (lf 102266795671606) (lf 1414163272303001642))) (node (node (lf 112160656171146) (lf 8707854109071898132620) (lf 2072701) (lf 112160656171146)) (node (lf 1286173) (lf 136903762043093) (lf 3490127) (lf 1286173)) (node (lf 1450033) (lf 12987084341976316444752) (lf 136349106503696) (lf 1450033)) (node (lf 1548445) (lf 1958123) (lf 126456320278586) (lf 1548445))) (node (node (lf 3422773267) (lf 1728595) (lf 1949918) (lf 3422773267)) (node (lf 6509797401) (lf 9150562459341049888920) (lf 3318163) (lf 6509797401)) (node (lf 1515699) (lf 15705358563) (lf 10469269532) (lf 1515699)) (node (lf 1745097) (lf 130857723297968) (lf 14630559834) (lf 1745097))) (node (node (lf 5838659591) (lf 1744981) (lf 3440927) (lf 5838659591)) (node (lf 126455515504774) (lf 53332555817037) (lf 3391859) (lf 126455515504774)) (node (lf 1515577) (lf 1071983720075411622) (lf 14630469667) (lf 1515577)) (node (lf 7047028807) (lf 134156727763122) (lf 128658296356966) (lf 7047028807))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124a307c20d03c5 0x184e27586118a16 0x142230ac0a30351 0xd741bb45098a16) (w 0xb2e16581e28c2f 0x18662f080b10b7d 0x11e623c851708b5 0x13b230dc5190a2d)) (q (w 0x186c283447388e6 0x183a30ec45b0c37 0x11dc242461f845e 0x188e07a812a8c43) (w 0x11d4312c52108b5 0x11dc29146278906 0x13f4240462988b6 0x79414b462b892a))) (q (q (w 0x18be088812c8c5b 0x18520aec15d0011 0xed41ee4615835a 0xd34141861e8c63) (w 0xcd417b82f50696 0x18d627e84bc8c67 0x18de22d82470a3e 0xd3a31cc19d02e5)) (q (w 0x138c25f463b84ae 0x11c6238849e8c7b 0x2de05b80b90011 0x12b2269c51909a5) (w 0x1454254463f88ea 0x18fe31f84da8c83 0x12e2321c4d30a21 0x191624681db08de)))) (q (q (q (w 0x1292323c51d08b5 0xc740f146298c52 0xb0416546498642 0x2f400380ba8597) (w 0x2f60a481a08177 0x132a325c4750945 0x193e23f864d8a16 0x147a328c47108fd)) (q (w 0x125622d849509fa 0x11dc24c4653825e 0x195618c81e28933 0x120a32bc5150a25) (w 0xb3421c447588ea 0x3b4237848c8cb3 0x6a401c81a688df 0x196e0a281c8891b))) (q (q (w 0x5cc0d086410939 0x197e1ae83a88cbb 0x1324330c51509a9 0x1996128834c8cc7) (w 0x199e23184610be1 0x19a62d384650b61 0x127a335c4730999 0x5b421c449f8c22)) (q (w 0x19b60e582d90c23 0x19be2f584650c01 0x19c62df80a50add 0xf8a290c4e30a41) (w 0x166a339c20d0426 0x140233ac58d0562 0x3d42f045018a16 0x5940d446778b4a))))) (q (q (q (q (w 0x127c098467982be 0x19ee2868466893f 0x19f60768001090e 0x13fa085c10b0226) (w 0x44409841138a2a 0x85610a802689ff 0x119e23484670001 0x166a234c5150921)) (q (w 0x12ba33fc5c50222 0x3d41b9447788ee 0x1a061d78448895f 0xd601a80370759) (w 0xde20281ad08ad 0x13da18ac3150ca9 0x5b4229465589fa 0x70422b468388b2))) (q (q (w 0x1a1e0a681a08d0b 0x13d2344c1110735 0x11a427a468b8a2a 0x12d428684c288d3) (w 0x13d628584ea8987 0xf72346c30f03c5 0xa2c0f1468f871e 0xaf416181e28d23)) (q (w 0x1a5616a81e28d27 0x1a5e21a81690875 0x5f234cc30d0d19 0x5940e6469b81fe) (w 0x19ec25a469d839e 0x72a25ac1db0002 0x1a7e0af867b82c2 0x78a0a5c14b0cf9)))) (q (q (q (w 0x8d41a5467d84ae 0x5640d546a1869e 0x191632280ec8d47 0x1a961a6820d0695) (w 0x78c353c28b08a5 0xcc2354c251079a 0x5e2197c32f03c2 0xcc60ac81a902ca)) (q (w 0xc6618c822105ed 0x115a355c28d07f5 0xf1432f46ad8622 0x22c04680088cbf) (w 0x1abe0ac8402811b 0xd32358c51508f9 0x186c21546b384a6 0x1ad6203861b88b6))) (q (q (w 0xba435bc6610a35 0x118c18086b988b6 0x86c10f84b48d77 0xbcc01d82288d7b) (w 0x8ec1de46bf85ea 0xe740ce83f08d83 0xe042028428833b 0x11741c483e28d87)) (q (w 0x1ac635884d48d8b 0x1b1e13482610969 0x13f4364c51f08b5 0x78a276c4ed0d97) (w 0xf8a366c2d705a2 0xb3c34a46cf8702 0x19f6128867c8d2b 0x1b4610e80a705d9)))))) (q (q (q (q (q (w 0x1362369c6c107b9 0x150a27bc4f709fa 0xa236ac52501a6 0x4602d80590022) (w 0x140a014c30105d9 0x16626d83eb09c6 0x1b5e1fd81630805 0xd7436cc41707f5)) (q (w 0x1b760a483fe8db7 0x5ba36fc147039d 0x1b7c29546298c52 0x133a370c59101b6) (w 0x27a325c16f0c96 0x12f2038c2d100e2 0x1b8e12486cb8d96 0x1b9619b80d90b21))) (q (q (w 0x10ac0b784050db9 0x146427185070946 0xadc14d84c7099e 0x1dc372858d03d6) (w 0x151c0c186db0b2a 0x1bc2b044c78b0e 0x1be0c780d50142 0x26437046dd8b22)) (q (w 0x131c16082a7066e 0x14aa04cc6db03f6 0x26436e46e181b6 0x26626383370582) (w 0x1672038c18f00e1 0x24c03846dd876a 0x26426380070676 0x24e0af843880e3)))) (q (q (q (w 0xe0421b817f02dd 0x138c25184ef06da 0x161c04cc29b099e 0x1ec2a344c78292) (w 0x16340f584c705a6 0xd4c04982ab057e 0x161c20783fb07fe 0x118436e44c78b2a)) (q (w 0xc5c06a85608dcb 0xcd417c8591062f 0x131c2cd86e500e2 0x118c36e40718db6) (w 0x1b7604983fe898f 0x1b7a373c40f057e 0x14ac2a386e9831e 0x1644375c0db01b2))) (q (q (w 0x262377c3370ddb 0xb4c2a3809980f6 0xffc0a480930556 0x1bc62c38595081e) (w 0x35419d80b70ac1 0x8b417640b7867a 0x8b636386bd0486 0xa7402582b504d2)) (q (w 0x136c379c0cf0536 0x138c24184bf099e 0xcd42c780810c4a 0x1bc42cd80b70b22) (w 0x162c377858d03d6 0xb413f85930af2 0xeb41a980a30b0e 0x165422e80710072))))) (q (q (q (q (w 0x7ac37846f58db6 0x1b942cd86e70b1a 0xe41d683530dea 0x117436d859500e2) (w 0x46e08d86a280e3 0x151c04482c1054d 0x164403881fb01b2 0xcea044c6db066e)) (q (w 0x24c34a828905f2 0x2240f0840f07fe 0x1af41c1836c8d47 0x11ac26f84e706b6) (w 0xcf4171833a86b7 0x163c18b82f88677 0xd6c12442f98676 0x1fc03e80cb0002))) (q (q (w 0x12f437980cb83d6 0x121426a84cb09d6 0x12cc28a850b09fa 0x148c28d851d0a3e) (w 0xcd42c7845b0162 0x1a8c2cd82f90b22 0x162c08d858903d6 0xe441f385930af2)) (q (w 0x2242c6802d04fe 0x46e03886db0b2a 0x164418bc0d90a8d 0xffc049869505a6) (w 0xffa1adc1e1081e 0x14aa351c159082e 0xaac022835104ba 0x13ac065829b019e)))) (q (q (q (w 0x120c25f84cf0a16 0x116c18f84e30a3a 0x1a8c2c780bb0c4a 0x166c05b8591066a) (w 0x46c05181eb06b6 0x15e42c580890b1a 0x9fc1c883e70b26 0x1c436d8595005a)) (q (w 0x1a542638590805b 0x166c20783ff0126 0x78401680718dca 0x22628d845a805b) (w 0x32e28980bb8a2a 0xc2c0d680c30ac1 0x146428884470892 0x1674372845b0a2e))) (q (q (w 0x104c148828d0b36 0x163c1fd8405081e 0x894019803b0742 0x133a016c3af005a) (w 0xa6c019c45b0a42 0x1ec061c1eb0077 0x165415582d30a8e 0xffc2c6835d0126)) (q (w 0x46e20786e707f6 0x57420183a30355 0xb0404282a6844b 0xcdc0fd8591062e) (w 0x8b2042c02d0012 0xa74024804b056a 0x132c25e80cf0536 0x142c27e848509aa))))))) (q (q (q (q (q (q (w 0x147428f84b30a2a 0x20405885230a36 0x164419a858f08b6 0x8942c481eb05f2) (w 0x9fc2c985790b16 0x16542cd800900ba 0xc24363405d8b1a 0x12402582b5088e)) (q (w 0x33c14d829d0a22 0x145c24184cf0a32 0x204312845b09c6 0x2dc2c883350b1e) (w 0x1014209859d03d6 0x174051806707fe 0x162c2ca80850b1a 0x241d785930af2))) (q (q (w 0x17608d859b005a 0x100c1d6815d0239 0x784038406788ba 0x2340fd82a680e3) (w 0xadc267829a810b 0x20c312854709c6 0x240ad806d00e6 0x1b4031869a80db)) (q (w 0x166c042858d03d6 0xffc145840f0522 0x1c402e858702b6 0x24033835d0b2a) (w 0xe8436c402d805a 0x6f42b0402d805a 0xc04181859d00bb 0x14ac0c586de80c7)))) (q (q (q (w 0x161a033c59101c6 0x151c0f580670132 0x24c155869505a6 0xffc2c683530292) (w 0x78420786e707f6 0x62436f40678b2a 0x36406d85470a56 0x20e0db81ca80db)) (q (w 0x14ac160802500dd 0x164406c80db0a8e 0x32c223406f866e 0x1be037802c810b) (w 0x161a046c4b903b5 0x20401d406d80da 0x7ac33a806d0133 0x54c1ff406d8b1a))) (q (q (w 0xc7c01f40b7882e 0x14ac012805706a2 0x9241258041008a 0x9a42a386bd0486) (w 0xa7415582b5056e 0x138c25f84cf0536 0x2dc2c380810c4a 0x1b42c883350b1e)) (q (w 0x166c037858d03d6 0x164c2bc858b00ce 0x2c001827f03c2 0x1b6c0388595005a) (w 0x96276836c8017 0xfec016c39f08bd 0x15e27184ce807f 0x1fc033c04b019d))))) (q (q (q (q (w 0x1be146834a80db 0x116c0d284770a45 0x2de0c781ce80e3 0x1292071c1fb0545) (w 0x60c314411b8966 0x6c42b0415d80f6 0xa8c00e82a4837b 0x8961fa86d8803b)) (q (w 0x2c112802d0805 0x682005c00b007e 0x5fc0e7402d8362 0x89608d8172807f) (w 0x3fa071c01d01c5 0x8b60bb81790036 0x13d41b6429182d2 0xa9622d83810a3a))) (q (q (w 0x2c160c3b703c5 0xbe61ae86d68017 0xa5a181c1910871 0x1874216435b83d6) (w 0xefc22f439f8306 0xfd612583508743 0xe041fe83530049 0xa5a20bc4350126)) (q (w 0x33417740338066 0x1fc03e86bd0492 0x135426584bd053a 0x147c28a850b09fa) (w 0x116c241c51b0a3a 0x105c2cd8033056a 0x164c2bc858b03d6 0xa1c141827f04be)))) (q (q (q (w 0x9c42c682730b1e 0x165400583b703c6 0x1b94181859a8067 0x78c14182870066) (w 0xeb2019c00b076e 0xf1422f42b5823a 0x121620883fc882f 0x7e20c9c1930a8d)) (q (w 0xddc252c379003e 0x12a225fc3810973 0x12a60d180bb8176 0xad2263c3890869) (w 0x3ec1bf44cf844e 0x133c00181f909db 0xf141ae815302aa 0x9cc138828707fa))) (q (q (w 0xd7400583b703c6 0x1034229400b8066 0x133e16280e28067 0x5ea289c0b10349) (w 0x18440e5417b831a 0x88418782f2831b 0x1466022852a8a2f 0x151a290c35306d9)) (q (w 0x19d614d861180f2 0x76a351c0b105d9 0x7ac01244b7896e 0x187630e8428804b) (w 0x10440c8867b07fd 0x29c02e85888cf7 0x1b842c8405d8162 0x19ec347867d04aa)))))) (q (q (q (q (q (w 0x19ee1df81e30016 0x14aa0edc4c303b5 0x10e2261c0db028e 0x138c26d46d985a6) (w 0x138e373867a89b7 0xcee271833b0741 0x1a5421a83810049 0xd4c0f0833b0b22)) (q (w 0x163433d840f07f6 0x24a012c59509c6 0x78423185910d2a 0x1152049c40f07fe) (w 0xffc049859d02c2 0xb4c18b4093881e 0xc5c1528434862f 0xcd42c6859103d6))) (q (q (w 0x24c012858f0672 0x103c1fd83530742 0x9633d85950016 0x38a049c3bf0d1d) (w 0xf411342a5857a 0x68218bc3a9074e 0xc7422940bb8176 0x16742c884130677)) (q (w 0x91a271c46108ca 0x92c29584bd008a 0x147c347825d09fa 0x11742cd84e308b6) (w 0x16342ca81eb0dda 0x2c33d80250742 0x12f60d681c8804b 0x961d086ef0049)))) (q (q (q (w 0x13f622d86b705d5 0x147e1a68289069d 0x114a33dc1b70351 0x7ac12146b78c92) (w 0x1b6e19a845e8487 0xf72012c2f90049 0x29c17546e18712 0x116c28d851509aa)) (q (w 0x5e400d817689ab 0x146e1fc83168a2b 0x92c12e8519048d 0xefc005851a8dcb) (w 0x8141b6451b804a 0x142c26584eb052e 0x7ac22d84830a3a 0xa1c28d83fd06a6))) (q (q (w 0x15e42c581e304fe 0x1634012825f0b26 0xe1a102c58f0b2a 0xdac205438786ce) (w 0x9be0eb826e8817 0x45a136c1d704d9 0x3ac1ac411781ce 0xd5e075835686b3)) (q (w 0x1af2085c0e70215 0xd1c354448383aa 0x13ae0eb86c68997 0x2235c46b0001) (w 0x11ec007400188da 0x11b624380ec801f 0x3b223dc48901d9 0x148c22d40ed8916))))) (q (q (q (q (w 0x3e259800e88b7 0x11ea243c50d09c9 0x137c235447b8a1e 0x122626f84b688d7) (w 0xd62000c4b10001 0x7641ab435983b2 0xd661b2835886af 0x132a1abc36506ad)) (q (w 0x19ac1b6448b84ae 0x7ac1a9807b053a 0x62c18b85470b0e 0x10d421c8381032a) (w 0xefc10284610b36 0x1634139828304be 0x1adc2ce859504e2 0x2c01281e3050e))) (q (q (w 0xa740668248840b 0x1984326863505de 0x12c604486470d92 0x11cc1b683530909) (w 0x161c040829d099a 0xf741c080ff02fa 0x1ac0f582510d1e 0x163413c800500ca)) (q (w 0x97c00583a1066e 0x8140f08595004a 0x3fe1df86db077e 0x5a40bc417d882e) (w 0xff41bf80fb040b 0x14032806b03f2 0xcd411381e104f2 0xe9c01e817d066e)))) (q (q (q (w 0x3fc1ae865f078a 0x90a005c00b004a 0x1b2431a80ff843a 0x165c2c7858d02fb) (w 0x38c23085950496 0xa341a4859d0b36 0xfec1458413081e 0x165a121c00b06be)) (q (w 0x9c42c6800b02fa 0x138a0bec59503c6 0xf3c21a43cd879a 0x92c0be83cd0b36) (w 0xa1414182870692 0x5f62c781e30486 0x161a121c24b01fd 0x2a401643cd8316))) (q (q (w 0x2c1af83fa805b 0x5f60be845e890b 0x5f4139830d0d7d 0x19920bec00b03c6) (w 0x190401685610646 0x1dc314402d8112 0x5240ac85870306 0x1adc11b834c8967)) (q (w 0x1624016859d0642 0x1a8416385470966 0x1ac13c81490b1e 0x874177402d83c2) (w 0xff225bc0b10967 0x5f4005835f005a 0x222016c59b090a 0x87435c44cb8cc2)))))))) (q (q (q (q (q (q (q (w 0x9441a482fb09bf 0x2c2cb817d04be 0x1ec34d858689c7 0x1ac31280570532) (w 0x9e42a3800500ca 0xaac16282d90b1a 0xb4242825f09c6 0xb62c7817d03c2)) (q (w 0x1ada242c23b07c1 0x138e230859d0776 0xff2272c6a102f9 0xb14285c27900d6) (w 0xfec271859b09ca 0x5f40f0835f005a 0xd7c36b402d8016 0x1912286c00b09cb))) (q (q (w 0x722287c383070a 0x32c22544318862 0xc8c28dc5610362 0x6f4225451d85f6) (w 0xe601c811e837b 0x5b4291c1a9034e 0x14032869a8cd7 0x1a408f81aa8d37)) (q (w 0x14742c4411f800e 0x2c324859d0cd6 0xbaa0d5c3f7080a 0x1444330844b0c2a) (w 0xd321fbc4790112 0xb4128850d0356 0xc8433241ab82fa 0x5f42cd84610b3a)))) (q (q (q (w 0xb601681ab0822 0x5f4016830f0cc9 0x5f614286aa805b 0x6ae1fe82870805) (w 0xfec07f828b07e9 0x12c4364825f0c6a 0xa1e0f5821d02fa 0xbec19186d10ac1)) (q (w 0x151a1fac3350b1e 0x1e4077859b02f6 0xdc4214858700e6 0x80410180990536) (w 0x1014024804b09d6 0x15c1fd80ff0492 0x97c283863508e6 0x12c423c86c90c4a))) (q (q (w 0x164c14381e30456 0x7ac10e835f0af2 0x163c2ca83370b1a 0x2c2cb802d066a) (w 0x1674230859a8093 0x682025c413081e 0x1742c482ef0c7e 0x167422b81ad0372)) (q (w 0x2041e6405d88c2 0x1b9425d864d053a 0x166c1a8804b0872 0xfec12f828300ba) (w 0x5f40d581490096 0x7ac10e835f03c6 0x163c2ca83370b1a 0x2c2cb802d066a))))) (q (q (q (q (w 0x198c17740498092 0x162404080b1053a 0x1ac34d811f0b0e 0x784286825f04f2) (w 0x163c10e81eb0092 0xb419b83350b1a 0xb600585970b2a 0x12631284db0da1)) (q (w 0xb402ec3c108bd 0x47e1de83dc81ff 0x131a0bdc4cb05d9 0x14641224201881e) (w 0xa1e125825d0407 0xbec18f80490ac1 0x143618586d0879b 0x189431e828706a1))) (q (q (w 0x163c10e81e3079a 0x2c2cb80ff066a 0x167422282ec879b 0x162419d80b10342) (w 0x161c1cb8159075e 0x57432086610d16 0x166c1a981490112 0xa2c1fd83ff0a8e)) (q (w 0xf3414182d10d2a 0xcd42c6858f043a 0x165c0f180ff066e 0xcee350815d8016) (w 0x1221e6c4cb07e9 0xd4c25f40498616 0xd441e6859687eb 0x2c0ae833b04a2)))) (q (q (q (w 0xf3636582448677 0x14aa222c3230d65 0x97c31644bf81ae 0x14760c781ca8a33) (w 0x147230ac25f07fd 0x19ae16f862d837e 0xb640a384bf0a8d 0x1242b0866b0d8a)) (q (w 0x57412881e10676 0x165c01680ff066e 0x11412240498016 0x14ac312821d0c7a) (w 0xd342cb824b04a6 0x16740ae83210016 0x60c30d433b8092 0x92c1298202897f))) (q (q (w 0x1adc36183dc8407 0xc841a882ab0776 0x11e4283859b08ba 0x1674312863d0406) (w 0x2c2cb821d0092 0x1582101c15d0676 0x151c19dc1c301a2 0x115c11b835105b2)) (q (w 0xc841018033081a 0xce024859d02ba 0x1582024c3890da5 0x6e422c420381a6) (w 0x12f60bf84bc8cd7 0xd3234dc25102b9 0xcc2c7830f066a 0x1992019c69b02ba)))))) (q (q (q (q (q (w 0x8042cd415d866a 0xa2418e859d08c2 0x166c16782008d37 0x34c29546a988c2) (w 0x1b341a8825d0d57 0x70c2b0833b0a8e 0x1674025869b08ae 0xb401981e30d52)) (q (w 0xf04024859a8097 0x2c324859d08c2 0xcc0258251005a 0x138c20a859c8017) (w 0xce019804b08c2 0xd4416c80d70a8d 0x166c36281470a56 0x94401680ff0066))) (q (q (w 0xc5a005c00b0096 0x140425d402d875e 0x165c1aa824307d6 0x1634133845f077e) (w 0x1654005859901c6 0x166420382850512 0xd0c18e859d0016 0x78c186858f0b36)) (q (w 0x12e1d784468067 0x29c223864305d5 0x1a3c2c683af04ce 0x166c203845d066e) (w 0xa6207fc00b0b32 0xadc03c82eb0cc6 0x3fc1a7424384ce 0xc742ce831f0ac2)))) (q (q (q (w 0xa2417d830d0b1e 0x165a019c03303c6 0xd4c01640ff862e 0x140428883eb088e) (w 0xb617584d709a6 0x163419dc26709a9 0xbec019805d066e 0xc342c7831f0ac2)) (q (w 0xce005859903c6 0xdb417484db09dd 0x133a223c21d03d6 0xcec2c684bb866e) (w 0xa1417d800b0b32 0xc7c2b0830d0b1e 0x78c1468289098e 0x4fc01f40338066))) (q (q (w 0x44c0a483ee807f 0x13f21fbc08907ee 0x15c14c44cf84ce 0x138e03c862509ab) (w 0x13f62a384ef8556 0x3fa321c1e70905 0xa1c1d783530726 0x44c31e844907d6)) (q (w 0x11e404486250a22 0x70c10140ff880e 0x80c07f859c8407 0x14ac22e82e3035a) (w 0xcdc2c6826704ba 0x1664019834b06a2 0x35c2a3851d0016 0xcc1a8825d0a56))))) (q (q (q (q (w 0xfd421440ff8b36 0x99c277420387d6 0x151c00585990b1a 0x78c07f82bd05a2) (w 0xa1e03c829881ff 0xa5c1cb86550999 0x99c10e81eb06aa 0xfd619a834a8727)) (q (w 0x13be07f858f0066 0xcd435f83bf0db5 0x163c27782830a57 0x3fe01981e301fe) (w 0x120a277c1bf0395 0x72a03ac1e700ea 0xf6c0e74663835a 0x18da34dc1910876))) (q (q (w 0x1a6c1a8463783d6 0x78c07f82cf0066 0x112c0d6851c8067 0xbac2a384d30a22) (w 0x167405384070486 0xbec19186490ac2 0x2c2cc82670066 0x29c18582ea8487)) (q (w 0x90c128835089a7 0xcc35083370b1a 0x198436842438b36 0x163a34dc0890b2e) (w 0x5240d442438486 0x140426b46a98146 0x16602c82e88d6f 0x112a35cc13f0399)))) (q (q (q (w 0x195c0bf86bd8cc6 0xbec20380890d6a 0x166401986650556 0xe0430e46c38016) (w 0x187620383b707ba 0x14240f582030b29 0x87432384b10a02 0x1634133861d0b2e)) (q (w 0x1b0c22e8337068a 0x166420382ab0066 0xca101c59b0016 0xcc19086830776) (w 0x90c2c782030b3a 0x1b0e0e184588407 0x11620edc1db04d9 0xe1a031c2fb00c6))) (q (q (w 0x9b630d8429020a 0xc9e193832903c5 0xba21c3c25f09bd 0x97c362c3a70432) (w 0x96012835d078a 0xbba353c2890d4d 0x70c28e419d833a 0xa8c032827c8d8f)) (q (w 0xe2c1bb42a98552 0xbaa369c1f30782 0x51c0e646db84be 0x1b9e0ee83168dcb) (w 0x1bbe1f0820f07bd 0x9230bc3c50c2d 0xb8c1e2835d0dce 0x1b9e0a383e2804b))))))) (q (q (q (q (q (q (w 0xf14378c35d074d 0x104c13883fa8de7 0x102e20584288827 0x198a37ac41507f9) (w 0x146430b466382fe 0x7741c5811f05f2 0xe0420545198782 0xd6424383770a0a)) (q (w 0x72a205c3530b2a 0x8841d344878382 0xce422f4505876e 0x1be61da86828def) (w 0x18c237dc17f09dd 0x51c0e84631877e 0xa8e0f982a283a3 0x1bf61bf820b06f1))) (q (q (w 0xd743788231062d 0x83410986308de3 0xbdc034827a8dff 0xc3c11085170e03) (w 0x1642110c33503c2 0x146a28bc6eb0a56 0x166c20382fb0626 0x164228dc6eb0b22)) (q (w 0x9ec03486eb0c66 0x146c28bc5170a57 0x164411080ff03be 0x146e2ce85990dd6) (w 0x94412182ab0c39 0x1644019859b077e 0x80c2c842438dd6 0x19f41a6461d8dd6)))) (q (q (q (w 0x1644352861c8e07 0x138c2a3461d8dd6 0xa72271c2ab05ae 0x54424181eb00fe) (w 0xfac1f782ef06ae 0x22432685010cc2 0xc1424484e70c8e 0x7f4058802d0612)) (q (w 0x187422e820303ba 0xe442bc858b0b26 0x163c133859d080e 0x166c37585910b1a) (w 0xbac0cc844a805b 0x1404330865707de 0xb417d86470112 0x163428d858f04ce))) (q (q (w 0x166c2ce8599080e 0x1bac0ae8590805b 0x1afc0ef852a82a3 0x164419a815101fe) (w 0xc4c0de40ff8dd6 0x1bac2c880ff05f6 0x195c2cd8599080e 0x99c25b40ff8112)) (q (w 0x22433080ff0b1e 0x16642c6802d0b2e 0x1642016c5890b3a 0x3fe0ef86eb0e06) (w 0x164419a86a50015 0x84c1a741518dd6 0x11341d783dd02bb 0xcd41df80890cae))))) (q (q (q (q (w 0x2c0ef867d0362 0x7740ae811e8333 0x67a0aec1df0cfa 0xff41b68149072a) (w 0x16541af81eb070a 0x234237815d0782 0xecc1d884050812 0x13d432b844d0896)) (q (w 0x116c323808908ee 0x162c2c981990b2e 0x7f42c6859b0af2 0x6c417d83350016) (w 0xb40a883130ac2 0x16242ce86eb0b22 0x3ec10283fc82a3 0x9e400f806500d6))) (q (q (w 0xbe41c586fd0c2e 0x1ae1df81df06ba 0x57615582d70ce9 0x66637583510b21) (w 0x86c10f806d09d5 0x66417d82ed05d6 0x1884326866102ba 0x7ac22d86470112)) (q (w 0x164c058806b0b2a 0x7f42c4858d0af2 0x77c33e81510b1e 0x1bac2c8802d0016) (w 0xaac28c84e480db 0xbec26f825f069e 0x5442c7858d01fe 0xb400581df0cfa)))) (q (q (q (w 0x191c32686eb0b22 0x1b5a0ccc06d0b2e 0x2c41af82ef04be 0x66422e811f0716) (w 0x165c10e80890cc2 0x7742c4867d00da 0x1644016800b03be 0xb60a8858f0dd6)) (q (w 0xcc2cc82210485 0xca036c6eb0b22 0x99c26f41518cca 0x54417d830f0b1e) (w 0x1644019806d0b2e 0x1b62cc858d0dd6 0x5460ef81dd0a2d 0x186a0ccc2fb07ed))) (q (q (w 0xd3c0e582ab02fe 0x54417d844b035a 0x95c2cd8599080e 0x167403686eb0b22) (w 0x3fa0a8c0890cae 0x163c13384df05f6 0x1b41d0859702a2 0x1b62cc858d0b3a)) (q (w 0x120a07fc3350405 0x6641a8415180fe 0x99c07f825709c6 0x101c03683350b1e) (w 0x16342ce859b0b32 0x1b63758591005a 0x7ac36b825f052d 0xaac28c859506be)))))) (q (q (q (q (q (w 0x191c326834f0b1a 0x1b400582570742 0xffa0ccc6eb0b22 0x161c12f81590522) (w 0x6f62c68099052e 0xa7417480ad02a1 0x12c1ee415185d6 0xd4c1b68381084a)) (q (w 0xab40a8825f0dae 0x5741a882fb037a 0x193427a86610cae 0x16540f586470112) (w 0x16742cd85790b26 0x95c0fe802d0b1a 0x163c22e806d0016 0x1bac2c88199066a))) (q (q (w 0xe2c035811e805b 0x66422e8335005a 0x1b400581dd04ae 0xa6a016c6eb0b22) (w 0xaf41a5404b83d6 0xca035c3370e06 0x1b61a4825704a2 0x5460ef82070551)) (q (w 0x80c0ccc2c30c75 0x5441a741bd866e 0xf041c5811e82a3 0x1ac016411f83ba) (w 0x6f2101c6eb0b22 0xb40198203061e 0xcdc0cc86eb0b22 0xb63758591005a)))) (q (q (q (w 0xcc0ccc2370d05 0x18ea0dec6a5069a 0xb0c0a842038dfe 0x15842c7833b0b1a) (w 0xbec32483250622 0x1bac2c8802d037a 0xeec34141518b32 0x1a411482f6837b)) (q (w 0x81635f827b000e 0x18c418b838b06c1 0xdda110c3b5077e 0x7ac1a885950426) (w 0x137c25882fb03ca 0x8842cb8363043a 0x3fc0ee845d04ae 0xcdc2c68267005a))) (q (q (w 0x16440a883350b1e 0xa6207fc5990dd6 0x54615582d70c22 0x158417d82030d35) (w 0x1a94188858f064a 0x1bac2c880ff0016 0x7b42904203805a 0x120c1d383810b2a)) (q (w 0x8641da8631004a 0xbb42cb826104d2 0x158405386d105d6 0x15e42c982fb064a) (w 0xcdc2c6845d03fa 0x2c12b83350b1e 0x8742058396804b 0x165c13081eb075e))))) (q (q (q (q (w 0x1bfc0a8815d07ba 0xd4415582090426 0x1424330868b004a 0x191c044864d09ea) (w 0x11741f3843f0b36 0xcd42c783370b1a 0x3fc00582570406 0x9601686eb0b22)) (q (w 0x3ea016c107033d 0x3fe1bc8377003e 0x78a024c3c10091 0x1a5a0a8c2c9057e) (w 0x64c0e7415d8712 0x80e0ae80248327 0x8261bb82090971 0x90e16d82d303c5))) (q (q (w 0x183a130c195039d 0x1a5a13dc289046a 0xedc1ee4291871a 0xb4e38082f2857f) (w 0x9406c84c30325 0x83c34b41938b22 0x64c1fa858e85b7 0xcd416d834e8613)) (q (w 0x163c184830f0066 0xd2a16dc0250326 0x187c1a643098622 0xb3c19a833b85a6) (w 0xb142c78695061e 0x64e0c9802505b6 0xd4216dc0ad0905 0x189426d86c505f6)))) (q (q (q (w 0x94434b838906c2 0xefc1488033076e 0x166413380250dda 0x78401942918326) (w 0x92c1a7437783be 0x8c41b083a686f3 0xefc0368389076e 0xaa41058033066e)) (q (w 0xa442c683370d2e 0xddc012819305c6 0x106c21a40338dda 0xbc1d884b480db) (w 0xe741cb81ef03d2 0xe242ca835506da 0x136c27a868b0052 0x191c044826504d6))) (q (q (w 0x162c2c984df0c4a 0x8742cc80250af2 0xe040c983010b2e 0xa434b80248053) (w 0xa601985910b3a 0x2132c3890049 0x16240ce811504d6 0xbfc17e8063011a)) (q (w 0xe742bc858b0b26 0x45a031c397075e 0xbc235848f0162 0x18c26f82ed04d6) (w 0xe5c0f781e90246 0x16541aa836d073a 0x13d4280868b04ca 0x1894323808909b6))))))))) (q (q (q (q (q (q (q (q (w 0x8742cc85790b16 0x16440c980330b2e 0xa2031c3810052 0xa6031802500da) (w 0x7ac2c683370551 0xe0434b406383ca 0x191c27a806306da 0xb8c101859506aa)) (q (w 0x64c01985970b32 0xa60148377004a 0x13f2019c67d057d 0xb142c6826705b2) (w 0x166401480250dda 0x140432340298326 0x10440aa83fe80c7 0x4562068302811b))) (q (q (w 0x10d208bc50b07f5 0x2c16a838d0822 0x9601286ed0052 0x78a014c41d0871) (w 0x2c406741238832 0x78c1dc86828327 0x7a6203844a833b 0x72a0f7c1df0659)) (q (w 0x6e428e42038316 0x5ee058817a84cb 0xed437f86a703c5 0xa460b681ca84d7) (w 0x1ac406742bf82d2 0xbfe02b850285fb 0xa5a1bbc2670531 0x18fc0d1439184ce)))) (q (q (q (w 0x676324819c872b 0xee60e0841b08ad 0x78c0e0823b08a9 0xfd61448213085e) (w 0x113c1fbc191086d 0x166c1dc83f507ba 0x102e231859d08ca 0x116422b83bb0245)) (q (w 0x1152091c38d0382 0x722206c1c10836 0x70420683d70322 0x166c205806d80da) (w 0x102e231859d08ca 0x78c0c8828b086d 0x9ec09186830776 0x1674232859b041a))) (q (q (w 0x78a20cc40b08c6 0x70411a8455051a 0x48e10783d50246 0x64421e84510391) (w 0x48e091840d07b2 0x11942cd840b0832 0x102e2c884630b3a 0xf440e0843108a9)) (q (w 0x106c21b43cb8796 0x102c1e583d18322 0x1194231859b0b3a 0xe4c2cb43cb8b22) (w 0x1a5416283b70b1a 0xebc230859b0556 0xd3416a8648881b 0x105422b441b869e))))) (q (q (q (q (w 0x109620a8454883b 0x162218c63d09f1 0xe4c1aa84410886 0x2c2c6859904ce) (w 0x166c15582d5058a 0x165c1a7821d08c2 0x941e083bf0b2a 0xe4c20d859c8727)) (q (w 0x111c21180588837 0x16610e835504ce 0x1642cc8415022d 0xc7432482c30b1a) (w 0x165c1af834d05f6 0x166c1e083bf0b2a 0x117c1c9859d0836 0xd3c2c780250796))) (q (q (w 0x10d202cc0250796 0x19f41e782cf00de 0x1be01284610b36 0xe4e037848b0b39) (w 0xe4c33e831d0695 0x117c02c806f0b3a 0xf7202cc0250796 0xf42037c1e30476)) (q (w 0x11942cd83b907ea 0x1afa1c9c4630b3a 0xeec1da81e30506 0xe4e1c980248773) (w 0x1a54167830f0e05 0x1a0a1e5c4610b36 0xd321dcc3110772 0xf2c2ce83d18622)))) (q (q (q (w 0x16401283930b22 0xfd410683b887eb 0xe4c2c883cb0b3a 0x1672106c059004a) (w 0x1194231859b00da 0x1b41a7859080db 0xd2a036c20d004a 0x118c2c8867d061a)) (q (w 0x83402c80250b3a 0x834091430d80da 0x1672036c06d061a 0x83402c84610612) (w 0x1b42cd84650b22 0x6442434059804a 0x48e21984ee80db 0x10341b182090b29))) (q (q (w 0x158409183dd0066 0xb3c34a834509a6 0x99c14c84c90cc2 0xaac16a800b0b32) (w 0x163416c854700f2 0x16422e840b066e 0x10bc1ee4123804a 0x48c2ce83bb08a6)) (q (w 0x102c1a283410d2a 0x48e02c802508ba 0x115c104c1690395 0x11842ce81c1041b) (w 0xd0409183098b36 0x16422e80250816 0xcd420c85908247 0x117401281230b1e)))))) (q (q (q (q (q (w 0x6440c6412380b2 0x1152091c123061b 0x7340e583d702d2 0x166c230859d0382) (w 0xc221c9c0250246 0x1582184c0250246 0xd0c19286e70d56 0x16442ce83930612)) (q (w 0x48c2cd846508c2 0x96012805908ba 0xeb202cc16d086d 0x6c4226412386ba) (w 0xd0e10e82ec8613 0x605580af0001 0xe4e191831f03c5 0xfea1dcc31d08b1))) (q (q (w 0x1a321e5c28b0506 0x48409e43dd8512 0xb3c01986948243 0xfd610e839c827b) (w 0xeb41d48233044d 0x16c10b80108817 0x16e18a82f48023 0x100a10bc3b30891)) (q (w 0x11a41cd42f584ea 0x8ec196440d825a 0xfba20cc45708aa 0x641bf441b829a) (w 0x9cc02d4017802e 0x92c367401983c6 0x108e33982c080b7 0xeb61d482330759)))) (q (q (q (w 0x4c2217c1eb048d 0x3d43294433892a 0x10f60408298886b 0x14f2220c0d90ab9) (w 0xf2408044438286 0xff2080c139026a 0x8dc1de413582d2 0x7e21dec3df07c6)) (q (w 0xd741bf44478dfa 0x11360b281a68893 0x117a227c1e506fd 0x57c22643c7878e) (w 0x114633e83e2889b 0x312229c21d0489 0x316191834d0472 0xd7a11cc1e50491))) (q (q (w 0xcca237c3bf0782 0x16aa245c34b0d42 0x6d40e5448f86aa 0x87c10d84ea892b) (w 0x12d622681ca8963 0x101430a44b9836a 0x7740ef83328987 0x78a26fc6a509a7)) (q (w 0xcb2271c25304b2 0xc9c11a8649062a 0x19f408f44e7851a 0x139c22c411f83be) (w 0x8741e6445988aa 0x139e19a86be879b 0xf841f283c1071d 0x140e1da845489fb))))) (q (q (q (q (w 0x142604486610685 0x7ea285c25b03c5 0x7ee13e82a9000a 0x9f60fc800504f1) (w 0xaa61db838b03c5 0x183228bc49909b9 0x146633385f308ca 0x146e2e282b70a95)) (q (w 0x14862d882b70a91 0x14ae15882b70aa1 0x14ac2ad82b30be1 0x174415d854c8567) (w 0xdc60f583708a57 0xace159852b0bb5 0x18ea108c211004d 0x108a295c1dd0d9a))) (q (q (w 0x10ec1de84370516 0xddc17f83f0877b 0xf2422f42ff84ce 0x20e0ca80828793) (w 0x18ca211c04d019d 0x1a4c1a7443b8626 0x14161df85048ac3 0x7a22bcc3c10dc1)) (q (w 0x75c0ed41e988c2 0x4f61df813c83af 0xca0edc4610d69 0xd9c2874033877e) (w 0x13c001805086cf 0x23c0028090809f 0x23e1e286f080a3 0x72a048c1dd0441)))) (q (q (q (w 0x1292110c19100b2 0xdba252c61706ba 0x129c0c2450f86aa 0xf408e418588f6) (w 0xea61d483a708f7 0x11ee32f847b0de5 0x10da1bac37507f9 0x111c1bf44a78712)) (q (w 0x13de27b839c888f 0xfaa2c3c33700b9 0xc8c34943eb84ce 0x16360d980ec8b13) (w 0x16c2114c22f0451 0x16462d7858f880e 0x168a2c9c07906ed 0x9d41fd45218a42))) (q (q (w 0x165602b829c84eb 0x7a2045c08b02f1 0x112a065c4610196 0x1444261c2eb0986) (w 0x165e312847909b6 0xfba0b7c14d02dd 0x11c317406380c6 0x166e052856a87df)) (q (w 0x177223fc50108fd 0x2c42cd459d843a 0x17461e080fe8b37 0x17420d3c1b9034d) (w 0x1dc2a6460f8712 0x4442d646118102 0x1e42d146158b3e 0x15522d1c6110a92))))))) (q (q (q (q (q (q (w 0x16b230ec0f500ee 0x36429a461f88a6 0x8641cd463181ae 0x134124463f875e) (w 0x19960aa86f48cbf 0x3b61b5810301d9 0x106a0c9c04d0325 0x50c0e6441b84ce)) (q (w 0xbb61ca82ec8287 0x1bf41bf801703f1 0x2be0578466872b 0xf82233c2a907c1) (w 0xc7c271467584ba 0x1a5e1a7868d8696 0x1a6e20181ab04f1 0x130a350c1450399))) (q (q (w 0x117a261c6570cc2 0x18b42a646a78786 0x14c406b80d30ad2 0xc0e20883028ad3) (w 0x196e0b0815f0cb5 0x852355c6db07fd 0x5ac04f809d002a 0x8dc366401582ca)) (q (w 0x1c0c167834a813b 0xd3416884e2842b 0x53405d46b58696 0x7240b484568d8b) (w 0x19cc11d81e28d9f 0x3340b946d187c2 0x2ac05740cd8262 0x3cc078846d015f)))) (q (q (q (w 0x1c40cf80cd035e 0x116c23b811b0932 0x4d609a81ca88db 0x43c07980f10295) (w 0x654336410f8212 0xae615c833e8297 0x116a19fc1910395 0xfc0b84225844a)) (q (w 0xc8c34a403f825e 0x1092191c34d069e 0x134098466d876a 0x1b4614486d08db7) (w 0x1472313c627019d 0x27434146e18382 0x276188834d0696 0xd2a319c3250c65))) (q (q (w 0x2c426146e78c92 0x87417643018602 0x2c405e83008987 0x95612a850a817b) (w 0x1152180c111033d 0xfc2285c16902ca 0x54c37a46eb86aa 0x5840b281768ddb)) (q (w 0x1a2610e868882ef 0xc8a378c6950695 0x5d2191c31f0cfa 0xf7a00ac161002a) (w 0x5141164175877a 0x12ba1dec18b0712 0xed430243df83d6 0x1bfe023853c895f))))) (q (q (q (q (w 0x4b2380c1490175 0x2042d2419b8336 0x55429145cf8b9e 0x19fe33f86048e0b) (w 0x123624685150011 0x33a24fc49f02e5 0x11741ca45158146 0x102e22e840a872b)) (q (w 0xdc2126c24d0571 0x99c1f842b981ea 0x17243224371829a 0xb21f8c5df0afe) (w 0x44436d402d835a 0x15fe22d849901ea 0x113a2e4c411086d 0x444289444f81de))) (q (q (w 0x44427b86a28a27 0xddc06382ea89ef 0x3d4287464584ce 0x1b6e06a85708a1f) (w 0x18ba383c0d50ac5 0x18be0d6804d0d72 0x181235cc1b50a39 0x15aa384c60700da)) (q (w 0x36c293470b81aa 0x5b41fe470d81aa 0x18b4386470f82c2 0x1c4e0e781470e23) (w 0x15b238ac0d30a69 0x14d4316871781a6 0x1c4e0c786df0e26 0x33a38ac7150ad9)))) (q (q (q (w 0x1c52315c12f0c56 0x61c0e5470d8e1a 0x36406a85428e2b 0xcf438981bf0e33) (w 0x364292471b8e2a 0x8d4195471d81b6 0x171c08886068e3f 0x159405385b88e43)) (q (w 0x130e05884c28e47 0x1c962b586890ae1 0x48a076c0e501d9 0xf142524123878a) (w 0x936232824c894b 0x43a00ac1650029 0xcd404e410f81d2 0x2f623180bc813b))) (q (q (w 0x14bc023824f0489 0x121e0c38486849f 0xb7a393c1870929 0x16da16fc34f0a3e) (w 0x2a42bb451b8a36 0x14cc06b854e8a3f 0x156406885728b6f 0x149e06b85268e53)) (q (w 0x1cae2a080d30aed 0x14f4396c0d30ae5 0x153406b85308e5f 0x1cc606b853c8a63) (w 0x6fc38a47338ab2 0x1cde366834e8e6b 0x149e36a80d10a4d 0x1a7438a8147037e)))))) (q (q (q (q (q (w 0x14d40df87168dab 0x1c5e0c481cb0dbe 0xd2c39cc2d10e05 0x32c17d87028e77) (w 0x284168872b0e5e 0x5ac00a8087004e 0x1c6c38b852b0dbe 0x1b540c481cb035a)) (q (w 0x15d200ac6d50c5a 0x5429f81bf01a6 0x1b540c486df0396 0x5b41de8436802b) (w 0x80c0e7818b02c2 0x121c00a80278316 0x8b41ba845e802b 0x7140a9816d02ee))) (q (q (w 0x5609280150e2a 0x73a043c0d10a95 0x155a00ac015030e 0x15520c4c5d7056e) (w 0x920e2c5d5056e 0x15ba00ac0150d4e 0x844050420381a2 0x3442ba4211869e)) (q (w 0x51434e422d8ab6 0x15b221bc02506eb 0x15522eac55101a2 0x922ebc53901ae) (w 0x2a41a143ef87de 0x1c5e0d880ca8dab 0x78a043c0870ac9 0x51c34e42a38546)))) (q (q (q (w 0x144a397c5270e57 0x56c04545138292 0x56e14683fe8117 0x38a375c2670dd5) (w 0x5f4195473d8512 0x78411982d28e7f 0x1d0624c81308467 0x1afa0ccc1990d25)) (q (w 0x12ea139c1e104e6 0x12ee162820104e2 0x17a2139c69904e5 0x17a235fc6070686) (w 0x2c4175451f8a3e 0x1d1605885088e87 0xc7c3a3c67d069d 0x1d262658742863f))) (q (q (w 0x1c7638e86310aa1 0xbb23a5c1bf067d 0x158a3a6c0a90362 0xe7e2ba8543073e) (w 0x165a3a7c21d0e99 0x5f419945978e02 0x1c06047835d0476 0x1d461a7825d0a65)) (q (w 0x222261c1110985 0x19843a6857508c2 0x2c410e83430222 0x6c423085968e9b) (w 0x2c43a685710c0a 0x12ee25d848a8e9b 0x9417d84d30e9a 0x1d423a6c3370d4e))))) (q (q (q (q (w 0xcdc3a6856b01a6 0x9431784c28e9b 0xd0c26e84990d4e 0x1d3430385e90a3e) (w 0xcdc1d0833705f6 0x130c19b831e8987 0x7740ef832a8987 0x131e20884c68c5f)) (q (w 0x1cfa219c0f50865 0x1cfe047835d0476 0x1c7a242c2350909 0x17b2100c0490402) (w 0x1b9429d45098a12 0x165c33081ad0686 0x36c05882fb0112 0x142605882fb0a12))) (q (q (w 0x142238fc25f0e91 0xfbc29a47498986 0xfbe09f8147028a 0x1a8c26e84990d3a) (w 0x1d2423185ed0b3a 0x24a3a4c4c305f6 0x33a3a6c2350476 0x79412082a700e6)) (q (w 0x1a8c10d836706da 0x198427a81af06a6 0x9fc142817d0c42 0x116c04486470b2e) (w 0x17c42f5874d0656 0x18bc17d85cb0b02 0x1c4438e436d8162 0xdb42cb81ad0dca)))) (q (q (q (w 0x130c3a4873f05f6 0x65438e436d8162 0x165c0d686e50396 0xdb405884c305f6) (w 0xdb43a5866686db 0x14ca1b6c4c3065e 0x6fc2c0c0db0dca 0x1c462ee832f0b97)) (q (w 0x422bfc57f0b49 0x8d40a383e504c2 0x1c42008c23d0476 0x1afa11ec4c306da) (w 0xdb628c82fb0996 0xffc2a0815f0dbd 0xcac142828d01b6 0x18bc1b6873f0e9a))) (q (q (w 0x8f42f480b10be6 0xa3436e436d8986 0x36c2a044cb850a 0xdb4265832b0022) (w 0x8f6261823d0be6 0xdb60d880a90b2d 0x105a12cc259069d 0x190405e44c3866e)) (q (w 0x11dc28983fc817b 0xd0c27b84dd06a6 0x155a1fec0b1043a 0x36c29d44f781b2) (w 0x14ee3a286068a27 0x942b883b30e49 0x1024353809306ce 0x1a2c28381830856)))))))) (q (q (q (q (q (q (q (w 0x159c2a18563073e 0x11e42ba856f0abe 0xd9e00a836d0112 0x19fc2ba874f0c09) (w 0xd9c23086a70126 0xecc2f14367832e 0xe141c183f10126 0xc24225842d0812)) (q (w 0x169432b85070306 0x6c400a808908f2 0x153c2b585e108c2 0x8ac11d83670bce) (w 0xb0c2c4869300ba 0xbec1a382c5058e 0x5ea184c23d0556 0x5ee2f6821d05f6))) (q (q (w 0xb341a3c0110e39 0x17740bd866706cf 0x14220bdc2890656 0x8f4184817b08c6) (w 0x14cc0a384fc8707 0x8d4317838301b6 0x5ec144832b0476 0xcaa0bdc23d0612)) (q (w 0x5ec1668289068e 0x10d20bdc23d0612 0xd9c0494347808e 0x8d411d817b0e7e) (w 0xa24184862f0656 0x18b4170417b847a 0x5ec1a0862f065e 0x72a184c23d0512)))) (q (q (q (w 0x3642ee438382be 0xd9c18443858a9e 0xa240bd83410656 0x52409a417b847a) (w 0x68c0d28353035a 0x1a9c0128721073a 0x1954303851f032e 0x87426e84d908ee)) (q (w 0x147c2f486070d7e 0x4d4380874c826b 0xb1416185890d26 0x5ec11e82fb066e) (w 0xd7c1c386d6826b 0x24e39f80928347 0x1464049853b0bd1 0x5ec317827b05f6))) (q (q (w 0xa2409a832b0476 0xb342204093847a 0x5ec09a85f30126 0x1b542b64093847a) (w 0x167435141358bda 0xefc377417b8bda 0x104c196423d876a 0x23e047835d0476)) (q (w 0x17720f7c1dd03dd 0x1c22184c5ed07fa 0x11942f3846507fa 0x70420c432d8612) (w 0x1741af84130c92 0x18ec0f743678126 0xa8c1af436786ce 0x77c0ee83fb0547))))) (q (q (q (q (w 0xe7602e835e870f 0x1d0c2f1857f0bc1 0xe74369862509b6 0x94184832d0e36) (w 0xc9421f82fb0d4e 0x24c193838704be 0x1c2c2ee430986ce 0xa8e15186d686cf)) (q (w 0x44433f84650bd9 0x17720cbc197004a 0xbf21c3c5e708ca 0xc2217ec7430162) (w 0xc261d08093082a 0x1b841cec7190ba9 0xe7e1848093066e 0xe7c1f8c1c30d41))) (q (q (w 0x6c07d43fd8126 0xe2c0f982a706fa 0x6e19384e508ba 0x24c17d83fd0e3e) (w 0x1d0207dc39f0612 0xc9c36984dd0c3a 0x97c1f9874305fa 0x6c0cb832d009a)) (q (w 0x19a41f880250e26 0x24c21f82fb01f6 0x6e1cf8309066e 0xcdc00d85810bb9) (w 0x24c1cf81c30612 0x13403b80ce8037 0x3ee2d385510162 0x6c04981c30cd9)))) (q (q (q (w 0x1cd41cf401b873e 0x6e04981150036 0x1d3208ac2c30c91 0x4d2047c1ef011e) (w 0xbec04481150cc2 0x6b420a8418826b 0x65c2ce80a905da 0x4d408a85ed0ada)) (q (w 0x6c14482fb0d4e 0x1c4c17041358126 0x4d41a081ef83de 0x3ea09ac01b0512) (w 0x1a9c012817b0d62 0x3ec1af86ec81f7 0x3ee19282fb00ba 0x19cc0bd851707dd))) (q (q (w 0xb2c0f180fb08ba 0x4d419283290bda 0x24c00d828905f6 0x9ac194808e81f7) (w 0x24c00d80fb022a 0x6c14481ee811f 0x1c7207dc08f067a 0x4d619e81c30dca)) (q (w 0x23a0bdc0d90ab5 0xb2c04980fb026a 0x6c07d80930652 0x23c08a8366811f) (w 0xe1207dc0930036 0x45407d83290596 0x23e04780930036 0x23c16682c50739)))))) (q (q (q (q (q (w 0x23c16483270036 0xa9200dc0930036 0x149a047c337050a 0x122c16384fd028e) (w 0x23c19982350476 0xcbc19b84d300ba 0x155c0688570811f 0x3ee068854e8127)) (q (w 0xb1419b84d30975 0x10ca047c08f065e 0x1241704135808e 0x56a024c62f0512) (w 0xe4a0adc1e3050a 0x8d402441ef823e 0x80414482cd0656 0xcdc162831e8093))) (q (q (w 0xa3432d83fe8403 0xcdc242832b050a 0x8d635381450786 0x75c1a983b1072d) (w 0x1214195827f02fa 0x9341278061028e 0x1a2c27086350686 0x22423c86c90cc2)) (q (w 0xf042c385bb0d76 0x16f41f382fb0526 0x170410e8235004a 0x68c00d85c708c2) (w 0x17042e385c508c2 0x1c12030c01b05f6 0x8d403081a3836e 0x161c0244061811e)))) (q (q (q (w 0xcdc16287468093 0x44365824e83af 0x75c2dd832b08c6 0x17042e38025043a) (w 0x44041871c83af 0x5f40eb82010656 0x6c11a804906be 0x68a024c08f00c2)) (q (w 0x1242dc81b70d42 0xcfa024c08f0036 0x162418f4061836e 0x68e0478083866e) (w 0x16ec38980d90a95 0x8d600d81a303af 0x1aaa126c2850e79 0x6a40e580a302d2))) (q (q (w 0x19840aa81b705f6 0x146411a808f0112 0x80404742358346 0xe840244201846a) (w 0xcac0a884ca849f 0x92142c201046a 0x440a2852f026a 0x8c41d58107090a)) (q (w 0x16ec23182850476 0x6c2e385bf0b3e 0x124100873f046a 0x23c030824f08ba) (w 0x1c6c2dd4011846a 0x5640db848c8093 0x440c5808b0092 0x23c00d82350402))))) (q (q (q (q (w 0x68c2e585dc8023 0x1a9a008c011011e 0xde41224049866e 0x1242978025008e) (w 0xba426c863504b2 0xa8c2e0825f043a 0xc8419b85b905f6 0xe8408a8649063a)) (q (w 0x75c00d8011066e 0x514382401b8036 0x4400d81b9039a 0x19941d1850a8093) (w 0x5540dc81a70396 0x46008801b0092 0x44071824d03f5 0x118c036860a8037))) (q (q (w 0x6e34c801a8093 0x18605f82d90e51 0x1840c681950e51 0x1d2c2b94061817e) (w 0x644014406180c2 0x22e1c483f68053 0xeaa047c3b706be 0x24111823f0062)) (q (w 0x3f402780510042 0x514015815302ae 0x15e41af81f7028e 0x1a54237808f07c2) (w 0xb141ff83fb0cfa 0x175a010c2d905aa 0xeac10c824903d6 0x126431a812d020e)))) (q (q (q (w 0x13414c84d1099a 0xef400585a30a62 0xb141558147028a 0xf8409f82d905aa) (w 0x11bc1af813d076e 0xfe404586950cfa 0x1c0a005c02104be 0x192c14c4021866a)) (q (w 0x2c01081168057 0x45a005c411058a 0x19f41a840218822 0xb3c014400b8016) (w 0xa72005c0610016 0x1b041f240298c9e 0x1a6416a863a8063 0x1461818060809f))) (q (q (w 0x18422f846f0041 0x1441a082c5059e 0xb541ee40218016 0x2e00580510042) (w 0x8612883d5062d 0xd3a028c2030aa9 0x18b42b940618da2 0x1562047c0d50117)) (q (w 0xc2047c08f01b2 0x1b441098325077e 0x51c12e82df069a 0x111434b86950d26) (w 0x1564398808f0bde 0x43c09740318e52 0x116c05d84a90932 0x2a42e685f90dfe))))))) (q (q (q (q (q (q (w 0x72c0d681b50b86 0x51c0a2818f0b32 0x542d784fd027e 0x15cc2f2860b08c2) (w 0x1a6432486090476 0xd3416c86cd0726 0x23c2f7852b069e 0xe4c39640bf8062)) (q (w 0x19f429e82d10696 0x17bc29580bf04ba 0x962018c031011e 0x44403840bf85ae) (w 0x3f6389855881c7 0x182209ac6cd06a1 0x33a024c4650092 0x113c14e40298052))) (q (q (w 0x1174238864d02e6 0x54e13382ee827b 0xdfa0c5c6990699 0xc4410241a38472) (w 0xae0a6802a834f 0x5ca0fbc3250695 0x18ec37341fb829a 0xe9c11783168403)) (q (w 0x81615b82868407 0xffa109c30b06d9 0xa720b6c16d02c2 0x86617780cf0482) (w 0x1cea111c72b0ad1 0x162117c52b0726 0x6442e4405982ca 0x8d638982dc8463)))) (q (q (q (w 0x6ac03482f104f1 0x55438781a90806 0x1ad405f864882ab 0x19e41da80388353) (w 0x12ca01cc50b089a 0x8e62d285ad04ce 0x169211fc3770b49 0x95c34c424187ea)) (q (w 0x93e0e1820c849b 0xf7a12cc0ef0ca5 0x534038427988e6 0x1184005860880e3) (w 0xa1e192834c850b 0x67616882d70339 0xa362f580d90aa9 0xa4e1c984450de1))) (q (q (w 0xa8e22e86f70021 0x1c72152c3610751 0xb2638982a78e56 0x19fc0cb84650b75) (w 0xb2e022852c832f 0x5de0c381770395 0xcea142c2850c15 0xd2c1e8828b0332)) (q (w 0xce0f080328333 0x8ca145c33507a1 0xc2c3a742338476 0xb5e0ee874c859f) (w 0x8216ec3370ac1 0xcd40d34021879e 0x6e19b801a834f 0x4c20d7c1af042d))))) (q (q (q (q (w 0x5210bc39b08d2 0x139a00ac2c9066a 0x1c0c128828304d6 0x17a2135c28b066a) (w 0x14fa145c5e708c2 0x1072164c54108c2 0x13421b42df8382 0x171423085c685c3)) (q (w 0x147c230857485db 0x962178c28b0152 0x5940e78177027e 0x59638a843705c2) (w 0x5e403980ef0c55 0x4fc0c382e102ee 0x1c540b084370d3a 0x59439382ed05e2))) (q (q (w 0x9c39a8487002a 0x9e06c8548802b 0x152a039c4310489 0x145406040bd817a) (w 0x72c0128167009a 0x18c42b681bf0286 0x11d42a8807701a2 0xa8c2d387130c4a)) (q (w 0xb7c00a83370a32 0xa7c18140c18546 0x1a7c060841107fe 0x586342860c8183) (w 0x18320b2c337054d 0x5920b3c411082a 0x59c0b08303059a 0x304151846308ca)))) (q (q (q (w 0x364389855c82c3 0x30415183370d0a 0x6d405e4167857e 0x153c04486e5035a) (w 0xcdc19c871d01b2 0x1c4c0b381610182 0x18b438640bd866e 0xb0c1a440c18e3a)) (q (w 0x2042d541618d1e 0xa2413d806e82cf 0x12e02b804a80df 0xa6414b81eb02cd) (w 0xcd405f818a82cf 0xb74349868c817f 0x1a943484177888a 0x5720bcc32503ee))) (q (q (w 0x1be1c483c100de 0x50a0aec2c50035 0x19e42b241438382 0x61e05180a70162) (w 0x151a0c5c59b0e45 0x814293804d0286 0x135c310864d019e 0x88c17d82eb09ba)) (q (w 0xc9437080150b46 0x99c3944143866e 0xc9437082230286 0x61c0c8822d066e) (w 0xc9437081c10396 0x97c0a1822c83ef 0x1b840c381f707fe 0x6440b4815f064a)))))) (q (q (q (w 0x15aa0a1c1c10396 0x1b840a180fb81f6 0x12aa0a1c335064a 0x204343814d027a) (w 0x61e0a182de827b 0x12da0fbc0d10ac9 0x3ec13386eb0d6e 0x1b8419b8223066a)) (q (w 0x1b840c38729029a 0x53410e85e484b3 0x190431a81a50cbe 0x444067847d0902) (w 0x7940908025009a 0xe54223837f0006 0x62c22e825900a2 0xcdc00a85a3066a))) (w 0x24c0c383630dc2 0x518dc2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733922307694616582),(5,16711950450),(7,130868802688602808906743815),(8,133605495619799),(10,183),(11,1071983720074961031),(12,76473524208164645633589402),(13,8486515705333084250312),(14,999917878962176135),(16,8671019177616581804241),(18,1425454),(19,100065759469622),(20,3210102802479558344718),(21,284752808613771781502900035606),(22,1414234198319259698),(24,16242163826),(25,129208187363533),(26,1071985919098216587),(27,139102985822269),(28,139100771786926),(29,576509136654090262),(31,93702893101278102187851790),(36,133049564938337),(37,1932100870897066006),(39,1121520017173356763),(40,5132029053672563614167873528225847),(43,3514711),(44,16712007869),(45,130853695725649),(46,1892574),(48,8781663611062528377008),(49,576524531696025650),(51,157231907782663),(53,15101296855),(54,2072825),(55,136904701616328),(56,4722884429266077171738),(57,199566729756686),(58,16617195862012337758505627821839409158),(65,123709890945181),(66,576529479565672540),(67,102265051611194),(68,3408000),(69,133051175551004),(70,136905506832571),(71,16241279073),(72,9335142501614104477897),(76,576509136654090295),(78,139103322202265),(87,14351864159359312551942),(91,1441945),(93,576493741612089370),(94,16309280983),(95,1013430326641500305),(96,1835152),(97,576517383058546710),(98,8302034744999134077076),(101,563016481593065532),(102,767614100285683728870908674075),(113,4722848400468722704410),(118,1819518574713471015),(125,119857237655642),(126,133055940280344),(127,8781695141208057626798),(128,6715407572583371096198),(133,264949393987743655112111964166),(135,247607957310063223079140941863),(137,3416435),(138,1139534415615697111),(139,9003105606939157643476),(141,3547447),(143,1135035764461805769),(145,1094503917571096746),(154,1013430876397731993),(158,38386042755015888456309561122382864410),(161,139103322235101),(165,16711950489),(168,136903762043084),(169,12765664862997775466522),(170,1094498969231999163),(173,1094496219177746610),(174,9187514500331542864072),(176,5030626912499423979118774718226640),(178,14967038104),(179,12618608874393092939858),(182,16309174461),(183,11437499272096421175318),(186,9298280540314283737264),(187,1013431976378736785),(188,9335156006915696853149),(189,136349643374689),(190,133605831188693),(194,30225248662408704074989592),(195,139104530211039),(196,8634040080387332194393),(197,119859250954267),(198,16711876792),(201,1288079525166833686),(203,74962034901242087692312619),(204,76473598085216232762212571),(205,91276150149420264703877134),(206,1139539913442271385),(209,100954087628456391711735822),(211,626470808524578760987141374156),(212,1139534415682281617),(213,133605831123122),(215,114852675792886373519155245),(222,16980345037),(226,8486466127797655748697),(232,12617973905),(235,15033909306),(237,563016481593032760),(244,14020088512500852293692),(247,9298212982471113023645),(251,102265050841113),(253,11437499272096353927190),(256,139103322226904),(257,8781713157805590659281),(258,1540297598853333017),(260,2007228),(262,16980345020),(264,557140121031231921920337379462),(265,8965694149300729634845),(266,136904298971356),(267,32644945066118975328665614),(268,856757880895007686586844528662),(272,2040040),(273,1753174),(274,576490992228941846),(276,128656887865482),(278,136349912072312),(279,123709957578905),(280,16712098024),(281,8929291606847599067341),(282,1008925627905638600),(284,856725237389530740534217719834),(286,139103993143472),(287,846816880043501910492797386774),(288,109415830275254040306040874),(289,136903761952921),(294,123709890978001),(295,16980344989),(298,14228791441),(304,16711549081),(306,16980074649),(309,1139534415548604633),(310,931039717589282765552942252104),(311,12470512453668838203410),(313,73450877631247195081187528),(314,1099011914909573335),(316,15680196387296646717487),(318,8043744303020015943879),(322,1135040162104877170),(323,1139534415682732189),(325,1135043460169998426),(326,126458870825062),(328,2007224),(329,9187491980682728808593),(338,73148793799842870928556206),(339,1835160),(340,1067482319941329108),(345,1117015867252736089),(346,71939757254709658328088714),(348,13208337187767973240879),(351,245),(352,130307900211400),(356,1135043455203942416),(357,100065222246415),(359,4612167953619255377949),(361,73148203431966121018425546),(363,1117021915640996045),(365,247615514018863101733507391494),(366,123709488234700),(367,16980533468),(368,15),(374,1135043458022514746),(376,76171477202652687275352091),(378,1094498968963571890),(380,133606435250386),(383,34760233285634986286137366),(384,11585037196439035723823),(385,16712098008),(390,2040024),(394,139103053766856),(395,8781713157805590659276),(396,9335110969269954388122),(401,1121520017173356701),(408,1094477526070411414),(417,1558304301117038618),(419,4722830383871055749137),(427,194620672491619),(428,194621209362531),(429,1540287703315832914),(440,111829881506892948957519927),(442,175),(443,12618090910408166268950),(449,1540275),(451,1117015867520983130),(456,12618090910408166268998),(457,123709890822301),(462,15033663640),(464,1925342),(470,1071985919098724522),(476,1139540463198052540),(483,15772401839),(484,15503966383),(485,133605831155925),(486,576519582283071502),(495,13208332681419566800943),(501,13651113095330339184727),(506,1630361895557619754),(517,8670987650769452613770),(518,32644945066119525420056590),(523,15772475614),(525,111829918476942290041921591),(529,157233317101590),(530,139104530301116),(535,1504258906229702670),(537,4722830383870988599310),(539,46),(541,123709756252314),(542,1540279456911474743),(545,1089968428347703312),(546,1013431975707648145),(548,8966189605742276296870),(552,1071984269764231344),(553,1504261105521393678),(556,1139540462124204220),(557,3539072),(563,71939757286250800383393968),(564,2973999),(565,14942159955973048975366),(566,21270183481367067735327128900281384994),(568,3449143),(569,3481959),(570,3514655),(571,3547451),(572,3383424),(573,8966180598543021457582),(575,3039519),(577,247615514018863101733507317766),(580,14942313105852063088706),(583,8486321992267675230262),(586,1532088),(588,3547439),(591,16624574905800796888285198),(594,8966176093294126874824),(595,136905574113464),(596,576493741612023834),(599,1139547061072363626),(600,247615514129579596624601300998),(602,12617998506),(604,1532074),(606,11811659833),(607,4722911482202137485337),(609,129208120254679),(611,136905507004632),(615,4722884447410435317786),(618,1932092624492707862),(621,3514715),(623,9298172445126194438300),(625,123709286916241),(629,2028466291749516060052333485178886),(630,71939609680754869359984774),(631,1507485),(634,3449191),(635,128653061865569),(638,1117022463920242864),(639,11142315338119445266446),(640,3449203),(641,139104597401788),(642,129207784661197),(646,1558314197728321565),(647,108203104088588605979025455),(649,128652524994657),(652,138555109933185),(653,9150548933144977547322),(654,1540249),(656,9150548930945954291766),(657,1053945679448522926),(659,10470228112),(661,123709957939353),(707,15503990999),(710,122106119917489474559557661),(711,9150404784419448447030),(712,9150675031733708955702),(713,12618090910408166268953),(714,1932092074401251350),(721,117659959230487),(731,119856969154650),(743,981902378725490711),(744,1044962122311057582),(775,1121523315976356014),(776,117657945169943),(777,2941231),(778,8633913996085943459883),(779,1094503917638443206),(780,1035947773545725979),(781,576527280542253112),(783,100953939833753197487767566),(785,11142297321521979711530),(786,3506304),(787,70370489188366),(788,576491542320398358),(790,1286297),(793,1139534415480987802),(794,3481935),(795,576517382991380494),(796,93693927983656080322551830),(797,123709958062281),(798,3514703),(799,1630433370859986986),(800,3416379),(801,2028466291749552949036331521163270),(802,104584701487576381735501911),(803,3440768),(804,139103322218696),(806,3449175),(808,2547999),(810,3481963),(812,1121530462063755417),(814,18136064257745605194104854),(815,183623408468015),(816,3416411),(817,499769),(820,1117015865105063990),(821,139104060407995),(823,1117019166458519654),(824,1035930179346415643),(826,1071986468787191953),(827,8486484158686758821927),(828,12550873242),(829,102816283861146),(830,15101231313),(831,9150639005139001606187),(832,14020592919508079771708),(833,16980476124),(835,11585073225236054728730),(836,13355929156955450859567),(837,3416427),(841,123709622509772),(842,136904298930380),(844,123709890977992),(845,8966135553199758000274),(846,176),(847,179),(848,1540271),(849,1558296054712582203),(852,103366642786331),(854,1139544861244612796),(855,1094498968359362743),(857,1013431976714674321),(858,1013431976714248337),(860,1532057),(862,14020354228727829135452),(865,139104060407965),(866,4722884429816101527578),(867,16979828889),(868,3473536),(870,123709622419609),(871,139102986404016),(873,127008761372873),(875,16309305554),(876,1121530461929537689),(877,128653330301025),(879,1507473),(880,2072729),(881,70373710807054),(884,1253521),(887,130857723044016),(889,1094504467595583690),(890,139104530219186),(892,16980467932),(893,1286201),(894,1071983720075436198),(897,123709958095060),(899,100066027905078),(900,128651182932074),(902,15033663632),(903,16309305533),(905,1835161),(907,4612231017210392829981),(910,15033630864),(912,9298212957725321977899),(916,133051377188978),(917,145),(919,1278104),(921,133051108687986),(923,1013431975909359769),(924,1013431976714772633),(925,123709958095001),(929,1558296054712647739),(933,2039965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2498365,get4 s2498365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2498365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1524049c0d10ac5 0x1b8400a80510243 0x1a1c01b841a80a3 0x14201bc1130c82) (w 0x1b8404381430df2 0x21e370808680a3 0x53401b849d02e5 0xcd40c581430e52)) (q (w 0x542d18223030e 0x14407786e1066e 0x1b8419a80fb010e 0xde00a86e10242) (w 0xde01b8143049d 0xdc0a181bb0419 0x133c354806280a3 0x3dc1b9408784ce))) (q (q (w 0x64424a40f783e2 0x414081836e81f7 0x17041aa85be8207 0x61e24785ac8287) (w 0x12a20d2c3c50891 0x174a05dc0bb021e 0xd942ef85f907d6 0x164c2ad41bb86d6)) (q (w 0x7962ed86090bce 0x1a6c03480650661 0x1c22032c1590d5e 0x6a2034c46508c6) (w 0x99c015415980a2 0x3ac1fa85828057 0xcd438941a981ce 0x28c1428626841b)))) (q (q (q (w 0x1ca42f7867b00a2 0x542d7807701b2 0x1ae434f80310ab2 0xc212cc599009a) (w 0x1242f78285006e 0xcdc2ec403784b2 0x18a2024c0310102 0x4bc08780bb0cc6)) (q (w 0x43e22d8499025a 0x6b40bf80bb02e1 0x43c09f81cd039e 0x16ba05dc45b0236) (w 0x2ea024c0150092 0x16bc2fc85cd009a 0x170c0588049002a 0xdc12c85990bca))) (q (q (w 0x17bc06c80fc806f 0x1a6439d4037806e 0x852024c3350a56 0xc2027c335009e) (w 0xdc04785ef066a 0xde140826e8063 0xf82030c0610699 0x2ee377808f88b2)) (q (w 0x14c01884430d39 0x1ccc069808a8063 0x1f410c40538a7a 0xc4029408b84d2) (w 0x6dc1c1867a8063 0x24c15584be80a7 0xedc0b040fd802a 0xcdc1df867d05ae))))) (q (q (q (q (w 0x130c15e8693058a 0x58632481bc821f 0x40c1f6814d0309 0x144427a8501035e) (w 0x76c20384790c8e 0xd540b0855d08c2 0x15542a985450062 0xbec03541038ab6)) (q (w 0x156c23086bc82c3 0xaac30d817f02c2 0x156c23084790a22 0x440354161858a) (w 0x10140d7c2750023 0x40c1af855d02c2 0x43c2ab85870a96 0xaac16282c30d26))) (q (q (w 0x40c324806a8207 0xeec33541038586 0x40c34982c30c92 0x5141a385468207) (w 0x58600a8549027e 0x7241f281ad0d01 0x1b7c1c0852502c2 0x141c288817f0852)) (q (w 0x155415584790c36 0x118415e867d0b0e 0xb142ad81030aba 0x101c0d7803082c3) (w 0x40c2ae8161080a 0x156c087858706be 0x18ec00d4103858a 0xcdc1a58103066e)))) (q (q (q (w 0xc2081c5870206 0x444236410f834a 0x1194036855a82c3 0x6be18d824e834b) (w 0x69623181a50ab9 0x15420dbc1b90d41 0xe40e541a5834a 0x128a01cc1b70372)) (q (w 0x179a025c1710096 0xa74133854f056e 0x1b40cb41b78536 0x15c431985e2832f) (w 0x33c05180a50162 0x1a40a585ec814b 0x2c40268028837b 0x88c2d1826703d6))) (q (q (w 0x1a42f68015066e 0x197403d82228433 0x137c05481b102ba 0x86410a83230ae2) (w 0x183c2ab85ff01ea 0x13c1b181bd0bc6 0x2c38483e7029a 0x16b4092842100da)) (q (w 0x57603485ed002a 0x1dc0b786510149 0x17b400a85ad009a 0x45403540a580d2) (w 0x2920b7c0510402 0x29600a85ad0306 0xc44028826b0401 0x17fc07a804a8363)))))) (q (q (q (q (q (w 0xaac111807b00ba 0x16b40c1820102de 0x1a42f68051002a 0x80432487388097) (w 0x14402585570a56 0x57433f84610e42 0x1a42f681250b82 0x118407d86048097)) (q (w 0x12e02580390c0e 0x65c2dd84630e41 0x65e0258111024a 0x16fa0dec32503ed) (w 0x46c0b880f500ba 0x60c03d84530982 0xb44297854b008e 0xd34381824b04ba))) (q (q (w 0x5bc11180510402 0x152a0b7c1b10b72 0x5bc19086cd037a 0x144092867f0402) (w 0x12c08880150c2a 0x6e425a416f80da 0x5be083816f0363 0x12e20dcc2790941)) (q (w 0x1bc00d41bd820e 0x7c400784f080df 0x14bc021802301ee 0x6040a786df0216) (w 0x6e40b8817302fe 0x4442da85bd00f6 0x52c2a5400f81ea 0x16fc176800b001e)))) (q (q (q (w 0x18ec037400f8222 0x88c19b82c500d6 0xd8c3078143001e 0x1854176800b07ce) (w 0x49400a816f037a 0x1462007c04b0222 0x3c0cb80fb0362 0x118c301400f820e)) (q (w 0x75432f40238bd6 0x11842ad404383a6 0x118c29a404b8aba 0x1a42f6406f8a82) (w 0x188c309850e80d3 0x169c23185b281ef 0x20433440fb802a 0x11842d8410b802a))) (q (q (w 0x1dc08141438b66 0x7741dd808e829f 0x50e00a8142811f 0x5be2dd84650b89) (w 0x6062bb84630ad9 0x3060e681470181 0x14640cbc74b0739 0x6fc06981808363)) (q (w 0x6540e7814700de 0x30628c80c10362 0x60630184610c01 0x15ba008c0110445) (w 0x16fc0e581bf059e 0x3c0c886030bfe 0x2c1f383630c1e 0x125409280150182))))) (q (q (q (q (w 0x64402786770363 0x2c1f383630c1e 0x6e609280150182 0x6fc2cf82cf0ac5) (w 0x64433b81cb036a 0x3d42d685b3009e 0xd8c307800f0372 0x54060800b07ce)) (q (w 0x13c12041b9824a 0x2c00a85ad030e 0x57424a85c0830f 0xe04110415d8322) (w 0x178207bc00b01ee 0x3dc0c8804f0362 0x1244345818702ba 0xd8c30781b90256))) (q (q (w 0x49400a800b07ce 0x3c34e80c1027e 0x181c2308604809f 0x4940da852281ef) (w 0x44018412b8d3e 0xfd4124835503d6 0x88a008c2e3043a 0xd34035824b085e)) (q (w 0xd54201803082bb 0x88c1ad83df04be 0xc3c1a782dd0556 0xa2c19a815d049a) (w 0x13d431e80470022 0x124c24b868b0c9a 0xd7c0c086230922 0x3c060813f0d3e)))) (q (q (q (w 0x1a740a382c90286 0xd0a008c04f01ee 0x1a641c9828b05e2 0x204067415d85f6) (w 0x17420c3c1430162 0x1c0c1ed827306c6 0x61c1458335069a 0x11d40ae806b0446)) (q (w 0x4b424884970cc2 0x4fc0928015008e 0x1a740a382c9001e 0x13c09582ed01ee) (w 0x460608011023e 0x78c0e0841f08ad 0x306341804f8776 0xe62039c0730735))) (q (q (w 0x3d41aa813108d2 0x116418a804e81ef 0xc6c386411f8382 0x96c0e083d90d9e) (w 0x1cc10e8387023e 0x1b4034800f0496 0x7ec0b7412b8022 0x88c01c80ef0216)) (q (w 0x3dc33786d306f6 0x1054238803106c6 0x2ec09f812d0926 0x54334812b08aa) (w 0xe1c08f82070382 0x3c1258073043a 0x2ee008806d00d2 0x83c05d83d30399))))))) (q (q (q (q (q (q (w 0x1cc10e8387023e 0x704034800f0496 0xa72039c01100da 0x1054200825f0216) (w 0xe1c17a822303d6 0xc4249821d0c9a 0x3d407b8131042e 0x1a7c007835f0cde)) (q (w 0x1b400a866900d2 0xd4c2e840bb8022 0x4b4248868b0732 0x4941c583e3027e) (w 0x1cc00a8069001e 0x68a07bc0bb0782 0x85c27c80ef0c7a 0x42e1e0821d0736))) (q (q (w 0x42c1c383150181 0x1a400783e706c6 0x2ec07b801100da 0x23c0ad804e8183) (w 0x1264096813f09fa 0x1bd41a9839909f6 0xf0407b80c10062 0x1a7c00780730176)) (q (w 0x4403681c100d2 0x1a615f8454809f 0x13402783af0382 0x1cdc293404f8022) (w 0x51c1ec82df064a 0x13c21283bb00a2 0x155a039c1cd0022 0x4403684af014a)))) (q (q (q (w 0x23c34485b6811f 0x4b4248868b0e6e 0x13c028800f009a 0x441dd83af0062) (w 0x51c09f83d900e6 0x107c0d3408f839a 0xc4435683490d26 0x11c20640a580a2)) (q (w 0x17042dc852f043a 0xf6429180a5011e 0xeec0e6813f028e 0x1a7c0078125075e) (w 0x3e039804f0022 0x70400780690021 0x34c2b1400f8022 0x42423580ec8023))) (q (q (w 0x106c07980b50166 0x6b40b981a1033e 0x72c08d84770226 0x134426480eb03b2) (w 0xac1bb82ff02fe 0xf5c152402b829a 0x72c0da80590712 0xefc09281910d3a)) (q (w 0x2e00583e7001e 0x6ac387815f0391 0x174418b82a907ae 0x3c092801506ba) (w 0x4fc02d404f88ba 0x11cc097842f0572 0x134426684990c6a 0x46c01f405981ea))))) (q (q (q (q (w 0x35c164403f8932 0x2c025869d028e 0x192433e80908017 0x1be421283b90622) (w 0x2c0e0800f076a 0x12e12f84d48017 0x18202dc1470ce9 0x105a030c14704ba)) (q (w 0xc2034c00f00a2 0x1ae4176847b0056 0x3c00581250556 0x1a40a180810516) (w 0xdc423f80ce8057 0xbb2039c0810162 0xd4c01880730d72 0xd441288203009e))) (q (q (w 0x88c023873b0056 0x16c164814300d6 0x2c024828b077e 0x842015c069001e) (w 0x88c19b82c7003a 0x136c175825f04ce 0x11ec0188687095a 0x18b40d6816b05e2)) (q (w 0x16c0a181250a3a 0xa2c35c82ed077e 0xbec034800f0092 0x76005818f0056) (w 0x1a72015c4c3001d 0x4f2047c73707b2 0xbc403981ad06a6 0x1ae4176851d0c5a)))) (q (q (q (w 0xc414582670286 0x88c047804d009e 0x741db80490056 0x76034800b001e) (w 0x27c05080130421 0x78c02d828f031e 0x14ac047873b0d9a 0xefc295838f0066)) (q (w 0x4e005801d001e 0xd4c015c6d70061 0xa41ef825f04ce 0x13401f80b109e2) (w 0x7ac04080f505da 0x50c0c086b90516 0xcdc02883350446 0x52c005801d0026))) (q (q (w 0x16414d400b8016 0x118c2ee401383d6 0x644148401d8bd2 0xefc02680128053) (w 0x129c01180fb001e 0x1b400580290322 0x2c15340138556 0x88c01481910cb2)) (q (w 0x2f411a40138026 0x11c02c40338742 0x99c36f835b00de 0x8c07d83bf0446) (w 0x141400e80310556 0xe340f0803306c2 0xa40c884a70442 0x76005806d001e)))))) (q (q (q (q (q (w 0x7432c80770349 0x2c014819101f6 0x69200ec01300da 0x544121822300f6) (w 0x1b407d8013003a 0xa40c884390016 0x70410485028027 0x2c009800f0a32)) (q (w 0x3e0a786108017 0x10da009c0d10a91 0x6ac018400b8016 0x8e00580c2803b) (w 0x2c30283cd0bcd 0xc5c1eb81008053 0x240f08119006a 0x11740b18157022e))) (q (q (w 0x552019c0bd06ba 0x21201ac35d017a 0xfe005836b06d2 0xc32023c00b0c49) (w 0xb2c30f404f868a 0x129202cc0810b9e 0x120a010c35d0042 0x22c040857b0b52)) (q (w 0x15aa02dc0b1019e 0x1a619a85b70c5a 0x15f404082db0c4d 0x1a402d859f0b7a) (w 0x9140f381ed01a6 0xcdc1118045048e 0x18f423a86470c9a 0x92c005862509b6)))) (q (q (q (w 0x16e00a867d04fe 0x14b40408193086d 0x11d402d85330a5e 0xcd411180150c4a) (w 0xa6202dc00b066e 0x1a60568483055a 0x189c0f381ed05ce 0x18f41708247048a)) (q (w 0x92c32386250c9a 0x14a429b804f0a7e 0x14b404083350a66 0x1b600583370446) (w 0x912037c00b0c6d 0x9fc31e82470c86 0x15ec2d4867d0c4a 0x92c03e808100fe))) (q (q (w 0x17c06740738016 0x164423a848300c6 0x84312827f0062 0x16cc2d584eb0cfa) (w 0x92c037857b0b52 0x7b40f3807304ae 0x2c10d821f0446 0x3a4072849e8043)) (q (w 0x9fc33e405f81ce 0x120c01f85fc80c7 0x189c05682e500c6 0x17c00581ed03ce) (w 0x18f412280730042 0x2c12582230c4a 0x33c12282e7053a 0x189432684750c7a))))) (q (q (q (q (w 0xdd401280730c8e 0x88c027806d008a 0xcd4028824b066e 0x13ac03440218016) (w 0x87c10d80cf0bee 0x114c0d481e703da 0x1954123824500b2 0x1b2432684750c7a)) (q (w 0x8401486470c4a 0xcdc111824b066a 0x2c0368045009e 0x28c029856a8043) (w 0x2c19a862701a6 0xcd402280210b9e 0x86036833700b6 0x2b40454029802a))) (q (q (w 0xa612e8028807f 0x1c40a681290449 0x55c01840458016 0x14e1ff8030809f) (w 0x10a202cc35d0061 0x9c4018405b8016 0x1a613b803080c7 0xc2036c00b0895)) (q (w 0x2c314406f881e 0x1ce005809880e3 0xc203bc2f90061 0x2c23c40858c2e) (w 0x23e005861a8117 0x116a048c00b04d9 0x2c32340998016 0x2260058088813f)))) (q (q (q (w 0xc2052c17d0061 0xf9c16940ad8de6 0x2d608b80308167 0xc205dc3cb0061) (w 0x129401840198032 0x23604680308183 0xc2061c00b0dc5 0x48c01840cf8d36)) (q (w 0x3a600584a881cf 0x8ca075c00b0d89 0x2c21940f787ce 0xc4005821281f7) (w 0x42e00584ce8203 0xc208bc3030061 0x5b401841198462 0x48e0058626823f))) (q (q (w 0x66201dc00b0075 0x2c071412587ce 0x4a600584be81c7 0x21a05ec0bd0061) (w 0xf9c0dd40878016 0x4be1f381e48257 0x3f2032c0650061 0x2c0b040fd8016)) (q (w 0x4c626380308017 0xc2019c0330061 0x841a84031806a 0x11c404f40218696) (w 0x4f602b8046806b 0x42a071c14d01c5 0x3542d341438152 0x1c5c2d981150297)))))))) (q (q (q (q (q (q (q (w 0x167c2b182fb0b62 0x152406f85a6829f 0x53c0a8c2cd058a 0x5442b1414f8ac6) (w 0x37c132854882a3 0x32a08ac1150b4e 0x4542d981db0cc6 0xaac17d81510b62)) (q (w 0x1acc29641158ac6 0xb1c08180dd81ba 0x1c1c2d383370d26 0x40e0a781150ac6) (w 0xcdc08182bd0e05 0x14b2081c5630296 0x1d42a4411582b2 0x88c006857b0b52))) (q (q (w 0x340ce8238801b 0x50c054830702a6 0xddc1c880390b3e 0x1694023805709b6) (w 0x40c11185630556 0x2ca006c7070b4e 0x168a01cc2f30506 0x1b34009407585b2)) (q (w 0xc442b1868301ee 0x1c1c2d38051001a 0x3742a4400d8206 0xcd434a830f05b2) (w 0x11c02b83770b4a 0x158c08182230556 0x982009c5630296 0x1524070852d028e)))) (q (q (q (w 0x1d42b185a701be 0x1692009c1030026 0x1d60f4830b0092 0x1e403a81b30309) (w 0x158c2bd85a90b46 0x141c02d81050a22 0x40c111858f0116 0x16cc00985b103b6)) (q (w 0x1522054c2ab001a 0x4c2d8858f01fa 0x1d2059c00d0b66 0x1b3411584890b1a) (w 0xa640ff82630166 0x1c1c2d380a90076 0x163c0ed805b020a 0x144402b80130b62))) (q (q (w 0x16cc04580470a0e 0x158c0818223001a 0xaac2d0857b0b52 0x4e06b852c801b) (w 0xaac01dc6fb03b5 0xa4c009405b801a 0x15c1bb85a5066a 0x88c2d18549008e)) (q (w 0x16c416282d505b2 0x16e00682ab00b6 0x169409281c30d59 0x168c023805706ee) (w 0x14419282ab0446 0x1d6006805b0b66 0x14403a81770025 0x1524006805b0b66))))) (q (q (q (q (w 0x18f422985a48027 0x2742d682cb0496 0x6740ac8287008e 0x16c2d980510026) (w 0x4f41bb400d801a 0x169c19280928027 0x169a02dc54901b2 0x1d606a80d3022a)) (q (w 0x1b1c2b1409380b6 0x158a02dc05b0126 0x48403ac6c700ea 0x70c0bc84568127) (w 0x3642d38051088a 0x16c03a85490126 0x1b3404d80c480eb 0x169c01081cb00a2))) (q (q (w 0x35c06d81c30a92 0x4403a852d00b6 0x167a008c0750a5a 0x342d281010d72) (w 0x14b41298351017e 0x16cc06880d30a92 0x158c0a585630022 0x4d401486b4801b)) (q (w 0x34c2a485a70a5a 0x158c00680d101aa 0x860a58562801b 0x2dc02a818f0141) (w 0xcdc1a784e3051e 0x9742964055858e 0x42c080405b81a6 0x16cc35c859f0446)))) (q (q (q (w 0x29c02a82fb0022 0x3402d80bf0b4a 0x3442a480d30a5a 0x48a006c5630042) (w 0x18b40064021809a 0x16e0a4805280ab 0x5da013c055004d 0x14b40ed8521066e)) (q (w 0x152400885b301ae 0x6442d8817f00aa 0x1d600681bf0396 0x1d42d382bb03b5) (w 0x72c0bf81910b62 0x3400885b3037e 0x169a008c0550a92 0x97c0294027804e))) (q (q (w 0x88c0238057040a 0x9c008817700eb 0x6442d8816902be 0x6fc06b852d0396) (w 0x24e00680550a92 0x16c4049833700e9 0x72c0af81690322 0x15240088027037e)) (q (w 0x48a006c00d00aa 0x3b41f64011808a 0x101402d402786ae 0x15632182e8808b) (w 0x11a02dc2ab0319 0x18f402140758b2a 0xdd42c54043808e 0xc415a40438086)))))) (q (q (q (q (q (w 0x58c05a81e1044e 0xf1422f80bd019e 0x1408780f900b2 0x58c06740058006) (w 0x1641e484ec8127 0x2f404dc005078a 0x16401980ce813b 0x13c00e84668067)) (q (w 0xcc003840b0266 0x13b404e809b0052 0x43c0428059078a 0x24a002c015000a) (w 0x7cc11380b5000e 0xf141d680e703c6 0x7e200ec00500b2 0x39c03182270006))) (q (q (w 0x77c00283c5075a 0x7603b8059003a 0x1403b82a104f9 0x7d403480088067) (w 0xc5c0ee807704fa 0xf40028059078a 0xc5a004c01d015a 0x1641e2800903c2)) (q (w 0xc409d82b48013 0xc00b801f07ae 0xd2405e81f90182 0xe940ef8005078a) (w 0x2ec052801d0012 0xa422f400380b2 0xd22001c3c50006 0xcc03b827d017a)))) (q (q (q (w 0x140f1823b046e 0x472004c0030012 0x3fc0678065000e 0x114405a813302c6) (w 0xf1437e820b03e6 0xc00e800500b2 0x9541f040038012 0x1e0d6819e800b)) (q (w 0x2609b802d038d 0x200bc04308d5 0x10c05740018086 0x2e021800a803b) (w 0x7e047804500e1 0x1c402383e909a9 0xb60c1807b0252 0xbe0cf802f0341))) (q (q (w 0x1c4a018c1eb0185 0x14a019c165066e 0x149a01ec16902be 0x1ac395871d0106) (w 0x6a021c72b0e3a 0xd2c295803300ba 0x6e0198043058e 0x10a022c62d0085)) (q (w 0x11438640438dd2 0x74200dc01b0086 0x144c27b81bf031e 0x64402d40438db6) (w 0x13e01982b3008b 0xfc02ac1ed00a9 0x179c2c281b704ce 0x16615b82af012a))))) (q (q (q (q (w 0x101c0d680870a35 0x157406582670e86 0x14402c855b0a9e 0xaac014835105f6) (w 0x11c26d805708ea 0xcd404481130256 0x1140198223009e 0x97c02a8074808b)) (q (w 0x15c26d8053007e 0x11c15f814908ea 0x161400a852100e2 0x11419a85e70bf6) (w 0x13c014835105f6 0xadc04b80950556 0xfe0198223055e 0xfc02282ab022d))) (q (q (w 0x12c414a8066807f 0x15605886a30e86 0x62428681ef0a85 0xa41a880450006) (w 0x136c2ae854f0556 0xcd401f8033008e 0x1b2001c04f00a2 0x5fc21381cb035a)) (q (w 0x52415f805280b3 0x1d412f805900e2 0x168c00181c503d6 0x22c28880150a42) (w 0xcc11180450ab6 0xaac014835105f6 0x13c01f80510aba 0x150c0fe83928007)))) (q (q (q (w 0x88c022810100aa 0xa41a882fb0066 0x153c2a285530556 0x11c26d84750aba) (w 0x13c0288335007e 0xc15581308053 0x97c046404f808a 0x13c2aa81eb00ea)) (q (w 0xa42a580150b46 0x114111803f0006 0xb411f40038066 0x11c02b812f0b46) (w 0xfe0bd85f08053 0x88c00a800d005a 0x7a016c0330006 0x60c00fc0470096))) (q (q (w 0xb4001803f008b 0x54111800d00f6 0x54014402d8066 0x88c01683350006) (w 0x11400640298066 0xcc111402d8b46 0x97c01e84ee807f 0x11c02b822d0532)) (q (w 0xa4001803f00f2 0xf400a802c807b 0xc019803f0052 0x1440d7839c8053) (w 0xe7401d855c805b 0x4c2a78335005a 0xcc2a680030b46 0xb600a80290ab6))))))) (q (q (q (q (q (q (w 0x10f40e5825f023d 0x11c00f805702fe 0x15242a6855b0006 0x542d18029005a) (w 0x47c0e5401f8066 0x10c2f640298322 0xee0cb801e805b 0x7c068874b0ad5)) (q (w 0x1ec0018013066a 0xcc00a8223001a 0xe2408c403d8076 0xa6412f8028807f) (w 0x1ec001809f0c9a 0xcc00a8223001a 0x190a014c01f007a 0x19141778391060a))) (q (q (w 0x1fc063805709b6 0x99c009804700fa 0x15342a285530006 0x1442ae854f0066) (w 0xfc014803b066a 0x542d180230aaa 0xc00f80290a9a 0x2040fd40038066)) (q (w 0x18b40c580208027 0xc1ba820d004a 0x54111800d0102 0xe00186b90066) (w 0xc1e3401f80ba 0xe405c82288047 0xc4c1a6834b0876 0xecc1cc40298006)))) (q (q (q (w 0x8f400c4033821a 0xa7200cc0030632 0xc60f5803105ce 0x71a01cc06f0db1) (w 0x1e09f8127000e 0x34c2a5862d0ac9 0x13a4013403b81ae 0x2ac0008109002e)) (q (w 0x3ac180802f033e 0x11dc04f8501029a 0x5e07980e50132 0x5c00880c90335) (w 0x26423b8499000e 0x534040807102fe 0x88c04f84710026 0x1e00a800d0036))) (q (q (w 0x5cc0bf80ef0011 0x11dc04f847100e2 0xc6c36140098132 0x1c07a80128023) (w 0x5400d8223001a 0xbda003c09f08e2 0xc18d80110c7e 0x1e00380248023)) (q (w 0x4e07a863901f5 0x4a00bc0810041 0x6c11180810192 0x3a425e81708027) (w 0x4e409d810701de 0x180a010c09f08e2 0x17d4338800b0022 0x334072867701ea))))) (q (q (q (q (w 0x38c0a680a30162 0x27c2388111002a 0x22434580990932 0x22005c025003e) (w 0x2041e18009828a 0x54006801b0446 0x340a6802d0016 0x204004400b802a)) (q (w 0x54006801b0446 0x54006814d000e 0xca003c00b077e 0x126c274814106b2) (w 0x4400e80010c06 0x19c430c80f101e6 0x4c02f812d09fe 0x88c04080a30192))) (q (q (w 0x27c2388111001a 0x22434580990932 0x108c00f80150036 0xdd4012804708ea) (w 0x6c1118081005a 0x1c06d8015001a 0x141c682c08013 0xefc0ca803902ea)) (q (w 0xdc0484005828e 0x7400084f3098a 0x2ac05881ed03ce 0x180415880730532) (w 0x14e40a38019000a 0x11c4009828d0c32 0x27c02f850700ae 0x88c040808b008e)))) (q (q (q (w 0x36c00a800d0036 0x2400f8375004a 0x606480a3000e 0x3400d80170445) (w 0x4003c015000b 0x4a000c375004a 0x341ba8025006a 0x7c00085eb002a)) (q (w 0xdd400380248003 0x182000c1d70002 0x28c21d40078006 0x1c02685270246) (w 0xefc0248375004a 0x6c11180810002 0x14ba003c015001a 0x4c2dc40098076))) (q (q (w 0x15c08d86190062 0x13402380990246 0x7c0038023004a 0x3400d82230102) (w 0x97c0b34007802a 0xa41a582ab0056 0xd7c02380570626 0x400a8007003e)) (q (w 0x1cbc001801b0446 0x1862003c0010092 0x6c11180c90062 0x51401080088017) (w 0x2602680250786 0x16dc00581230082 0x3c395804700ae 0x5400f800d045e)))))) (q (q (w 0x600180070002 0x48c020872b0011 0x6c111800d0102 0x1c000818b002a) (w 0x2001c1b50003 0x600181cb0cf2 0x40518005086d 0x2a)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h90 h95 h96 h97 h114 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2498365 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z1810 34),(R Z2963 u125 125),Z4156⟩,⟨(R u15 Z531 15),(R u34 Z2125 34),Z3464,(R u15 Z531 15)⟩,⟨(R (R Z967 u81 81) u84 84),Z2332,Z3837,(R (R Z967 u81 81) u84 84)⟩,⟨Z1402,Z2647,Z3999,Z1402⟩⟩,⟨⟨Z139,Z1886,Z3071,Z139⟩,⟨(R Z617 u80 80),Z2198,Z3577,(R Z617 u80 80)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2369,Z3885,(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2732,Z4036,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z300,(R u39 Z1971 39),Z3188,Z300⟩,⟨(R Z720 u80 80),Z2253,Z3688,(R Z720 u80 80)⟩,⟨(R (R Z1208 u32 32) u56 56),Z2462,Z3917,(R (R Z1208 u32 32) u56 56)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R u127 (R u120 Z2837 120) 127),Z4060,(R u96 (R u90 Z1539 90) 96)⟩⟩,⟨⟨(R u1 Z424 1),Z2065,(R u63 Z3265 63),(R u1 Z424 1)⟩,⟨(R u16 Z792 16),Z2275,Z3758,(R u16 Z792 16)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3943,(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u98 Z1739 98),(R (R u120 Z2909 120) u128 128),Z4127,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1827 98),Z2977,Z4165⟩,⟨Z548,(R u98 Z2154 98),Z3489,Z548⟩,⟨Z1025,Z2337,Z3860,Z1025⟩,⟨(R u96 Z1426 96),(R u120 Z2678 120),Z4018,(R u96 Z1426 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1901 u97 97) u103 103),(R Z3092 u59 59),(R (R Z191 u66 66) u84 84)⟩,⟨Z628,(R Z2221 u123 123),Z3591,Z628⟩,⟨Z1141,Z2375,Z3898,Z1141⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2748 u125 125),Z4042,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3199 u61 61),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u16 (R u15 Z726 15) 16),Z2257,Z3718,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1235,(R Z2482 u128 128),Z3923,Z1235⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u127 Z2850 127),Z4083,(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z2077,Z3318,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2297 u47 47) u61 61),Z3774,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u34 (R u18 Z2560 18) 34),Z3950,(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u39 Z1752 39),Z2922,Z4132,(R u39 Z1752 39)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1838 98),(R u90 Z2995 90),(R u65 Z115 65)⟩,⟨(R Z563 u79 79),(R u98 Z2163 98),Z3538,(R Z563 u79 79)⟩,⟨Z1038,Z2358,Z3873,Z1038⟩,⟨(R u96 (R u90 Z1433 90) 96),Z2700,Z4025,(R u96 (R u90 Z1433 90) 96)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1936 98),Z3112,(R u65 Z226 65)⟩,⟨(R u15 Z634 15),Z2229,Z3613,(R u15 Z634 15)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2379,Z3907,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1510,Z2761,Z4048,Z1510⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u120 Z2051 120),Z3221,(R (R Z351 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z778 15) 16),Z2262,Z3724,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1254,(R (R Z2487 u80 80) u128 128),Z3931,Z1254⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u120 Z2892 120),Z4115,(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R u90 Z501 90),Z2093,Z3333,(R u90 Z501 90)⟩,⟨Z922,Z2315,Z3792,Z922⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3956,(R (R Z1366 u31 31) u59 59)⟩,⟨Z1766,(R (R Z2938 u59 59) u61 61),Z4139,Z1766⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1852,Z3003,(R u65 Z127 65)⟩,⟨Z599,(R (R Z2193 u47 47) u59 59),Z3543,Z599⟩,⟨Z1065,Z2363,Z3881,Z1065⟩,⟨Z1453,(R (R Z2722 u55 55) u61 61),Z4031,Z1453⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z653,Z2240,Z3641,Z653⟩,⟨(R Z1179 u95 95),(R u127 Z2420 127),Z3912,(R Z1179 u95 95)⟩,⟨(R u96 Z1530 96),Z2787,Z4055,(R u96 Z1530 96)⟩⟩,⟨⟨(R Z403 u80 80),Z2055,(R (R Z3227 u125 125) u128 128),(R Z403 u80 80)⟩,⟨(R u16 (R u15 Z784 15) 16),Z2268,Z3738,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1274,Z2512,Z3937,Z1274⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u120 Z2901 120),Z4121,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u15 Z519 15),(R Z2112 u97 97),Z3341,(R u15 Z519 15)⟩,⟨Z962,(R Z2327 u125 125),Z3808,Z962⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2642 u123 123),Z3981,(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1794 u97 97) u103 103),Z2958,Z4147,(R (R Z1794 u97 97) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z4157⟩,⟨Z541,(R u98 Z2145 98),Z3465,Z541⟩,⟨(R u18 Z972 18),Z2333,Z3840,(R u18 Z972 18)⟩,⟨Z1404,Z2655,Z4007,Z1404⟩⟩,⟨⟨Z146,Z1888,Z3082,Z146⟩,⟨Z618,(R Z2217 u123 123),Z3578,Z618⟩,⟨(R u18 Z1083 18),Z2370,Z3886,(R u18 Z1083 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2733,Z4039,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z306,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3191,Z306⟩,⟨Z722,Z2254,Z3697,Z722⟩,⟨(R u96 Z1216 96),Z2463,Z3918,(R u96 Z1216 96)⟩,⟨(R u96 Z1542 96),(R u127 (R u120 Z2841 120) 127),Z4062,(R u96 Z1542 96)⟩⟩,⟨⟨(R u65 Z443 65),Z2067,(R u63 Z3267 63),(R u65 Z443 65)⟩,⟨(R u16 Z795 16),Z2276,Z3763,(R u16 Z795 16)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3944,(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u120 Z2910 120) u128 128),Z4128,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1828 98),(R Z2990 u26 26),Z4166⟩,⟨Z554,(R u98 Z2157 98),Z3495,Z554⟩,⟨Z1027,Z2339,Z3861,Z1027⟩,⟨(R u96 Z1427 96),(R u120 Z2679 120),Z4020,(R u96 Z1427 96)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1905,(R Z3094 u59 59),(R (R Z193 u66 66) u84 84)⟩,⟨(R u15 Z630 15),Z2223,Z3593,(R u15 Z630 15)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2376,Z3900,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2750 u125 125),Z4044,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z2011,(R Z3200 u61 61),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u16 (R u15 Z729 15) 16),Z2258,Z3719,(R u16 (R u15 Z729 15) 16)⟩,⟨Z1247,(R (R Z2484 u80 80) u128 128),Z3924,Z1247⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u120 Z2886 120),Z4085,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z2083,Z3325,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2299 u47 47) u61 61),Z3787,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u34 (R u18 Z2561 18) 34),Z3951,(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u39 Z1763 39),(R (R Z2933 u59 59) u61 61),Z4135,(R u39 Z1763 39)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1839 98),Z2997,(R u65 Z116 65)⟩,⟨(R Z564 u79 79),Z2170,Z3539,(R Z564 u79 79)⟩,⟨Z1039,Z2359,Z3874,Z1039⟩,⟨(R u90 Z1436 90),Z2706,Z4026,(R u90 Z1436 90)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1937 98),Z3117,(R u65 Z227 65)⟩,⟨Z637,Z2230,Z3620,Z637⟩,⟨Z1156,Z2380,Z3908,Z1156⟩,⟨Z1520,Z2762,Z4049,Z1520⟩⟩,⟨⟨Z353,Z2052,(R (R Z3224 u125 125) u128 128),Z353⟩,⟨(R u16 (R u15 Z779 15) 16),Z2265,Z3733,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u90 Z1265 90),Z2488,Z3932,(R u90 Z1265 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u120 Z2895 120),Z4116,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z512,Z2096,Z3335,Z512⟩,⟨Z934,(R Z2323 u125 125),Z3793,Z934⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3958,(R (R Z1367 u31 31) u59 59)⟩,⟨Z1780,Z2946,Z4140,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u39 Z1854 39),(R u90 Z3004 90),(R u65 Z128 65)⟩,⟨Z607,(R (R Z2195 u47 47) u59 59),Z3545,Z607⟩,⟨Z1069,Z2365,Z3882,Z1069⟩,⟨Z1455,(R (R Z2724 u55 55) u61 61),Z4032,Z1455⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),(R u65 Z238 65)⟩,⟨(R Z667 u79 79),Z2242,Z3683,(R Z667 u79 79)⟩,⟨(R Z1180 u95 95),(R (R Z2430 u79 79) u103 103),Z3913,(R Z1180 u95 95)⟩,⟨(R u90 Z1533 90),(R u120 Z2793 120),Z4056,(R u90 Z1533 90)⟩⟩,⟨⟨(R Z405 u80 80),(R u120 Z2056 120),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z405 u80 80)⟩,⟨(R u16 (R u15 Z786 15) 16),Z2269,Z3739,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1277,Z2513,Z3938,Z1277⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u120 Z2904 120),Z4122,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z522,(R Z2114 u97 97),Z3349,Z522⟩,⟨(R (R Z964 u81 81) u84 84),Z2329,Z3809,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2643,Z3983,(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1795 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z4149,(R (R Z1795 u97 97) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1813 34),Z2965,Z4160⟩,⟨Z542,(R u98 Z2148 98),Z3467,Z542⟩,⟨(R u18 Z985 18),Z2335,Z3842,(R u18 Z985 18)⟩,⟨(R (R Z1415 u26 26) u32 32),Z2656,Z4013,(R (R Z1415 u26 26) u32 32)⟩⟩,⟨⟨Z172,Z1898,Z3085,Z172⟩,⟨(R u15 Z621 15),(R Z2219 u123 123),Z3579,(R u15 Z621 15)⟩,⟨Z1129,Z2371,Z3895,Z1129⟩,⟨(R (R Z1473 u31 31) u61 61),Z2736,Z4040,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3197,(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z723 u80 80),Z2255,Z3706,(R Z723 u80 80)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2466,Z3920,(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u96 Z1643 96),(R u127 Z2843 127),Z4063,(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z447 65),Z2070,(R u63 Z3270 63),(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2285,Z3765,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u34 (R u18 Z2551 18) 34),Z3945,(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1746,(R (R u120 Z2911 120) u128 128),Z4130,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1836 98),Z2992,Z4167⟩,⟨Z558,(R u98 Z2160 98),Z3496,Z558⟩,⟨Z1032,Z2356,Z3866,Z1032⟩,⟨Z1430,(R u120 Z2690 120),Z4023,Z1430⟩⟩,⟨⟨Z194,(R u34 Z1916 34),(R Z3096 u59 59),Z194⟩,⟨(R u15 Z631 15),Z2226,Z3595,(R u15 Z631 15)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2377,Z3901,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1500,(R Z2752 u125 125),Z4045,Z1500⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u39 Z2016 39),(R Z3201 u61 61),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z735 15),Z2259,Z3721,(R u15 Z735 15)⟩,⟨Z1248,(R (R Z2485 u80 80) u128 128),Z3929,Z1248⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u120 Z2888 120),Z4097,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨Z455,Z2088,Z3327,Z455⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R Z2300 u47 47) u61 61),Z3789,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2615 u55 55) u59 59),Z3952,(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u39 Z1764 39),(R (R Z2934 u59 59) u61 61),Z4136,(R u39 Z1764 39)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1840 98),(R u90 Z2998 90),(R u65 Z117 65)⟩,⟨(R u16 Z572 16),Z2174,Z3540,(R u16 Z572 16)⟩,⟨Z1043,Z2361,Z3875,Z1043⟩,⟨(R u96 Z1439 96),Z2707,Z4028,(R u96 Z1439 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),(R u65 Z232 65)⟩,⟨Z638,Z2231,Z3632,Z638⟩,⟨(R Z1176 u95 95),(R u127 Z2411 127),Z3909,(R Z1176 u95 95)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R u120 Z2781 120),Z4051,(R u96 (R u90 Z1527 90) 96)⟩⟩,⟨⟨Z398,(R u120 Z2053 120),(R (R Z3225 u125 125) u128 128),Z398⟩,⟨(R u16 (R u15 Z781 15) 16),Z2266,Z3735,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u90 Z1268 90),Z2499,Z3934,(R u90 Z1268 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u120 Z2897 120),Z4118,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z516,Z2102,Z3337,Z516⟩,⟨Z935,(R Z2325 u125 125),Z3803,Z935⟩,⟨(R Z1388 u95 95),Z2633,Z3959,(R Z1388 u95 95)⟩,⟨Z1792,Z2947,Z4141,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u39 Z1866 39),(R u90 Z3007 90),(R u65 Z129 65)⟩,⟨(R Z612 u80 80),(R (R Z2196 u47 47) u59 59),Z3574,(R Z612 u80 80)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2367,Z3883,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1464,(R (R Z2726 u55 55) u61 61),Z4033,Z1464⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1949 98),(R Z3123 u128 128),(R u65 Z239 65)⟩,⟨(R Z668 u79 79),Z2250,Z3684,(R Z668 u79 79)⟩,⟨(R Z1181 u95 95),Z2435,Z3915,(R Z1181 u95 95)⟩,⟨Z1536,(R (R Z2804 u86 86) u114 114),Z4057,Z1536⟩⟩,⟨⟨Z406,(R u120 Z2057 120),(R u127 Z3260 127),Z406⟩,⟨(R u16 Z788 16),Z2271,Z3741,(R u16 Z788 16)⟩,⟨Z1280,Z2525,Z3939,Z1280⟩,⟨(R u98 Z1735 98),(R (R u120 Z2906 120) u128 128),Z4124,(R u98 Z1735 98)⟩⟩,⟨⟨(R u15 Z525 15),(R Z2115 u97 97),Z3462,(R u15 Z525 15)⟩,⟨(R (R Z965 u81 81) u84 84),Z2330,Z3830,(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2645 u123 123),Z3985,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1799,(R (R Z2960 u123 123) u125 125),Z4151,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1826 98),Z2966,Z4161⟩,⟨Z546,(R u98 Z2151 98),Z3488,Z546⟩,⟨Z1023,Z2336,Z3858,Z1023⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z2670 u56 56),Z4017,(R u96 (R u90 Z1421 90) 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1900 u97 97) u103 103),Z3087,(R (R Z190 u66 66) u84 84)⟩,⟨(R u15 Z622 15),(R Z2220 u123 123),Z3582,(R u15 Z622 15)⟩,⟨Z1130,Z2374,Z3896,Z1130⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2747 u125 125),Z4041,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3198 u61 61),(R u39 Z310 39)⟩,⟨(R u16 (R u15 Z725 15) 16),Z2256,Z3716,(R u16 (R u15 Z725 15) 16)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2472,Z3922,(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u127 Z2847 127),Z4064,(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩,⟨⟨(R u65 Z449 65),Z2076,Z3317,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2294,Z3773,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u34 (R u18 Z2557 18) 34),Z3947,(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u39 Z1751 39),Z2912,Z4131,(R u39 Z1751 39)⟩⟩⟩,⟨⟨⟨Z113,(R u98 Z1837 98),Z2994,Z113⟩,⟨(R Z561 u79 79),(R u98 Z2161 98),Z3524,(R Z561 u79 79)⟩,⟨Z1037,Z2357,Z3868,Z1037⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z2697 u84 84) u114 114),Z4024,(R u96 (R u90 Z1432 90) 96)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1932 98),Z3111,(R u1 Z211 1)⟩,⟨(R u15 Z632 15),Z2227,Z3596,(R u15 Z632 15)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2378,Z3902,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1509,Z2753,Z4047,Z1509⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u39 Z2020 39),Z3220,(R (R Z350 u79 79) u103 103)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2261,Z3722,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1251,(R (R Z2486 u80 80) u128 128),Z3930,Z1251⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u120 Z2891 120),Z4114,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨Z498,Z2089,Z3328,Z498⟩,⟨Z917,(R (R Z2302 u47 47) u61 61),Z3791,Z917⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3955,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u39 Z1765 39),(R (R Z2935 u59 59) u61 61),Z4138,(R u39 Z1765 39)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1841 98),(R u90 Z3001 90),(R u65 Z126 65)⟩,⟨(R u16 Z584 16),(R (R Z2191 u47 47) u59 59),Z3542,(R u16 Z584 16)⟩,⟨Z1044,Z2362,Z3880,Z1044⟩,⟨Z1447,(R (R Z2721 u55 55) u61 61),Z4029,Z1447⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),(R u65 Z233 65)⟩,⟨Z651,Z2233,Z3639,Z651⟩,⟨(R Z1177 u95 95),(R u127 Z2414 127),Z3910,(R Z1177 u95 95)⟩,⟨(R u96 Z1529 96),(R u120 Z2782 120),Z4054,(R u96 Z1529 96)⟩⟩,⟨⟨(R Z401 u80 80),(R u120 Z2054 120),(R (R Z3226 u125 125) u128 128),(R Z401 u80 80)⟩,⟨(R u16 (R u15 Z782 15) 16),Z2267,Z3737,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u90 Z1271 90),Z2511,Z3935,(R u90 Z1271 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u120 Z2898 120),Z4119,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u15 Z518 15),Z2106,Z3339,(R u15 Z518 15)⟩,⟨Z937,(R Z2326 u125 125),Z3806,Z937⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2641 u123 123),Z3960,(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1793 u97 97) u103 103),Z2948,Z4143,(R (R Z1793 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u39 Z1867 39),(R u90 Z3010 90),(R u65 Z130 65)⟩,⟨(R Z614 u80 80),Z2197,Z3575,(R Z614 u80 80)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2368,Z3884,(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2727,Z4034,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1955,Z3177,(R (R Z298 u66 66) u86 86)⟩,⟨Z671,Z2252,Z3686,Z671⟩,⟨Z1182,(R Z2456 u47 47),Z3916,Z1182⟩,⟨(R u96 (R u90 Z1538 90) 96),(R u127 (R u120 Z2834 120) 127),Z4059,(R u96 (R u90 Z1538 90) 96)⟩⟩,⟨⟨(R u1 Z423 1),Z2064,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u1 Z423 1)⟩,⟨(R u16 Z790 16),Z2273,Z3756,(R u16 Z790 16)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3941,(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u98 Z1736 98),(R (R u120 Z2907 120) u128 128),Z4125,(R u98 Z1736 98)⟩⟩,⟨⟨(R u15 Z530 15),Z2117,Z3463,(R u15 Z530 15)⟩,⟨(R (R Z966 u81 81) u84 84),Z2331,Z3835,(R (R Z966 u81 81) u84 84)⟩,⟨Z1394,(R Z2646 u123 123),Z3997,Z1394⟩,⟨(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z4153,(R u34 Z1802 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
