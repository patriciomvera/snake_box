import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (lf 286731) (lf 35738221912093) (lf 132506990739664) (lf 15436914790)) (node (lf 5838675991) (lf 7181262859) (lf 3326211) (lf 5838675991)) (node (lf 827445) (lf 972895731106496662) (lf 126454038577176) (lf 827445)) (node (lf 1466419) (lf 860261) (lf 15369420854) (lf 1466419))) (node (node (lf 11208302727) (lf 4362567728) (lf 134156727763122) (lf 133056611369066)) (node (lf 12416393365) (lf 5369315342) (lf 3350935) (lf 12416393365)) (node (lf 3825606697) (lf 51133398278219) (lf 15369207836) (lf 3825606697)) (node (lf 7852236853) (lf 127558852591782) (lf 131953878499386) (lf 7852236853))) (node (node (lf 13624500363) (lf 1679555) (lf 66528306077753) (lf 13624500363)) (node (lf 120409073885339) (lf 63228026200147) (lf 3187075) (lf 120409073885339)) (node (lf 3288703019) (lf 8389369947) (lf 14362632278) (lf 3288703019)) (node (lf 35737953558569) (lf 59380809351242) (lf 14362894422) (lf 35737953558569))) (node (node (lf 14027202705) (lf 1035937878814244998) (lf 68727262249020) (lf 14027202705)) (node (lf 12953297041) (lf 7852499029) (lf 126453501706256) (lf 12953297041)) (node (lf 1450033) (lf 1794263) (lf 102266258800686) (lf 1450033)) (node (lf 32989308665898) (lf 110016382146554406048989228) (lf 15369683030) (lf 32989308665898)))) (node (node (node (lf 1204359) (lf 95509714816837451367415836) (lf 1990771) (lf 16108003440)) (node (lf 5838659591) (lf 1679437) (lf 3244315) (lf 5838659591)) (node (lf 56628003282983) (lf 8120901719) (lf 138548666662936) (lf 56628003282983)) (node (lf 63225610002451) (lf 1908965) (lf 133053121708086) (lf 63225610002451))) (node (node (lf 13356032135) (lf 12953526449) (lf 68727329415221) (lf 138554572243056)) (node (lf 1946378251) (lf 663629) (lf 3342661) (lf 1946378251)) (node (lf 32438747504683) (lf 50583642456138) (lf 133051376877596) (lf 32438747504683)) (node (lf 30790016974870) (lf 62129454243913) (lf 12885450816) (lf 30790016974870))) (node (node (lf 139279) (lf 1876169) (lf 66528238960696) (lf 139279)) (node (lf 51131384569883) (lf 102158438002440724053245970) (lf 9663963152) (lf 51131384569883)) (node (lf 1433647) (lf 6241820701) (lf 1876003) (lf 1433647)) (node (lf 66524816023605) (lf 130307900137643) (lf 1876163) (lf 66524816023605))) (node (node (lf 3422773267) (lf 7047094345) (lf 139104664395965) (lf 3422773267)) (node (lf 12886179984) (lf 14832836821) (lf 136349106503696) (lf 12886179984)) (node (lf 62126769446959) (lf 753752) (lf 117659421818926) (lf 62126769446959)) (node (lf 103916399648939) (lf 1080994218402152652) (lf 133055269191766) (lf 103916399648939)))) (node (node (node (lf 1597579) (lf 139101174472861) (lf 63779392733234) (lf 16912449637)) (node (lf 100615582834823) (lf 6241755149) (lf 3260709) (lf 100615582834823)) (node (lf 100617059360903) (lf 8120901705) (lf 100066027552796) (lf 100617059360903)) (node (lf 133603213631667) (lf 57181517660230) (lf 12482797626) (lf 133603213631667))) (node (node (lf 1812062219) (lf 614467) (lf 139104664576213) (lf 1812062219)) (node (lf 3959644179) (lf 7583965261) (lf 3318163) (lf 3959644179)) (node (lf 58827026554891) (lf 14832853203) (lf 12214255651) (lf 58827026554891)) (node (lf 101717107957911) (lf 136905372803303) (lf 12885729344) (lf 101717107957911))) (node (node (lf 3154239495) (lf 1026937276964864194) (lf 136905574121688) (lf 3154239495)) (node (lf 14832607389) (lf 133605092909203) (lf 102264245534736) (lf 14832607389)) (node (lf 26391433527310) (lf 105181121517887267174711324) (lf 15704809578) (lf 26391433527310)) (node (lf 106115288719513) (lf 1062978719843958954) (lf 15705071722) (lf 106115288719513))) (node (node (lf 12013756563) (lf 14564335817) (lf 139104060407996) (lf 12013756563)) (node (lf 417827) (lf 1761367) (lf 100065759117336) (lf 417827)) (node (lf 62126769446929) (lf 63229100089443) (lf 136351119769646) (lf 62126769446929)) (node (lf 102816283967642) (lf 62129722499121) (lf 15369715802) (lf 102816283967642)))) (node (node (node (lf 1543626759) (lf 1581121) (lf 134706483585203) (lf 133056342933606)) (node (lf 1253401) (lf 15906611405) (lf 3178801) (lf 1253401)) (node (lf 819750800901554310) (lf 136903762043081) (lf 13087506460) (lf 819750800901554310)) (node (lf 1089971177395601554) (lf 128108608643271) (lf 12483076154) (lf 1089971177395601554))) (node (node (lf 5033385995) (lf 1663171) (lf 1135041812513980628) (lf 5033385995)) (node (lf 6107389979) (lf 132505178546321) (lf 3285391) (lf 6107389979)) (node (lf 129204361715851) (lf 990912328639266970) (lf 12885426211) (lf 129204361715851)) (node (lf 100617260679318) (lf 1080992019110461640) (lf 131954281152576) (lf 100617260679318))) (node (node (lf 79174434898054) (lf 6912794631) (lf 136904768684216) (lf 79174434898054)) (node (lf 213006) (lf 5973385299) (lf 117657408552976) (lf 213006)) (node (lf 96768768688294) (lf 1135028616763703500) (lf 16643981347) (lf 96768768688294)) (node (lf 105565532897432) (lf 68726792478797) (lf 16643981379) (lf 105565532897432))) (node (node (lf 1237015) (lf 6107537483) (lf 3195139) (lf 1237015)) (node (lf 1466531) (lf 48384350666774) (lf 13087473688) (lf 1466531)) (node (lf 132503030849681) (lf 8929260084949279064226) (lf 13087719478) (lf 132503030849681)) (node (lf 68723570860085) (lf 62129386946608) (lf 133055537627226) (lf 68723570860085))))) (node (node (node (node (lf 286739) (lf 68723839311917) (lf 132506990739632) (lf 15704342629)) (node (lf 3691175955) (lf 129207314768011) (lf 3350935) (lf 3691175955)) (node (lf 10773348927599370633250) (lf 1777753) (lf 128653061865496) (lf 10773348927599370633250)) (node (lf 32439284441139) (lf 893029) (lf 126456051843126) (lf 32439284441139))) (node (node (lf 10134610055) (lf 4362534960) (lf 133605831098546) (lf 136355146301546)) (node (lf 7969822186296669536392) (lf 5369282574) (lf 3178821) (lf 7969822186296669536392)) (node (lf 3288670217) (lf 51133398278171) (lf 126454307012636) (lf 3288670217)) (node (lf 1499191) (lf 127008761233574) (lf 133053390143546) (lf 1499191))) (node (node (lf 112159850864778) (lf 1745091) (lf 66528305946681) (lf 112159850864778)) (node (lf 120409073868939) (lf 63228026216531) (lf 3219847) (lf 120409073868939)) (node (lf 4094009387) (lf 6241869853) (lf 14630469667) (lf 4094009387)) (node (lf 35737953558553) (lf 59380809351210) (lf 14630469699) (lf 35737953558553))) (node (node (lf 1812127763) (lf 5973286983) (lf 68727262117948) (lf 1812127763)) (node (lf 12953264273) (lf 14564368595) (lf 128652524994576) (lf 12953264273)) (node (lf 35737416622125) (lf 1786070) (lf 105564793733166) (lf 35737416622125)) (node (lf 32989308665882) (lf 139104396091627) (lf 126458199326806) (lf 32989308665882)))) (node (node (node (lf 1335431) (lf 106115557187741) (lf 64329148555315) (lf 16242221170)) (node (lf 5838921751) (lf 5436448843) (lf 3326235) (lf 5838921751)) (node (lf 30239724199943) (lf 5973401625) (lf 10469269532) (lf 30239724199943)) (node (lf 63225878437907) (lf 1941733) (lf 136351656640566) (lf 63225878437907))) (node (node (lf 9740205152083657170950) (lf 106115490054320) (lf 112434528969722038816768052) (lf 136355683172466)) (node (lf 3959660571) (lf 663625) (lf 3162451) (lf 3959660571)) (node (lf 58827026571307) (lf 50583642456090) (lf 136349911810076) (lf 58827026571307)) (node (lf 30790016876566) (lf 66527500754985) (lf 13087801408) (lf 30790016876566))) (node (node (lf 3154255887) (lf 1745101) (lf 66528238829624) (lf 3154255887)) (node (lf 12684861595) (lf 102158438020455122562727954) (lf 10939924496) (lf 12684861595)) (node (lf 26941189349391) (lf 8389369933) (lf 15435874339) (lf 26941189349391)) (node (lf 66524816023593) (lf 129758144512202) (lf 15435874371) (lf 66524816023593))) (node (node (lf 5570256915) (lf 7047159881) (lf 139104597410012) (lf 5570256915)) (node (lf 12886147216) (lf 16443449557) (lf 138548129792016) (lf 12886147216)) (node (lf 62125695688721) (lf 753744) (lf 119858445107246) (lf 62125695688721)) (node (lf 103366643826858) (lf 1135037413930598604) (lf 136353804124246) (lf 103366643826858)))) (node (node (node (lf 1335443) (lf 105565801365660) (lf 63779392602162) (lf 16913309820)) (node (lf 118209782161559) (lf 14832738507) (lf 3309861) (lf 118209782161559)) (node (lf 127005875364007) (lf 5973286937) (lf 102265050841116) (lf 127005875364007)) (node (lf 133602945163411) (lf 57181517660198) (lf 13087752250) (lf 133602945163411))) (node (node (lf 2885804043) (lf 680003) (lf 139104933028053) (lf 2885804043)) (node (lf 6107127827) (lf 7583965257) (lf 3342691) (lf 6107127827)) (node (lf 90067113590792198824411146) (lf 14832853147) (lf 12215148598) (lf 90067113590792198824411146)) (node (lf 101167352135846) (lf 132506789404873) (lf 15369502784) (lf 101167352135846))) (node (node (lf 122887) (lf 1630279) (lf 136905574121656) (lf 122887)) (node (lf 8117414155484147122316) (lf 8043744303020015894674) (lf 105562780467216) (lf 8117414155484147122316)) (node (lf 26391433494542) (lf 139103053766813) (lf 16107044899) (lf 26391433494542)) (node (lf 136902151184567) (lf 129207784521898) (lf 16107044931) (lf 136902151184567))) (node (node (lf 14161436819) (lf 15638077641) (lf 1139544861982818492) (lf 14161436819)) (node (lf 811043) (lf 48934106488855) (lf 102264782405656) (lf 811043)) (node (lf 91882494582086001678942224) (lf 106994141352965631956762658) (lf 102266795671606) (lf 91882494582086001678942224)) (node (lf 1548349) (lf 62129655578704) (lf 126458467762266) (lf 1548349)))) (node (node (node (lf 4764852231) (lf 35738222010417) (lf 133605898215603) (lf 136354877866086)) (node (lf 48932092846103) (lf 5436432399) (lf 3277107) (lf 48932092846103)) (node (lf 1035923583015338118) (lf 136903762043033) (lf 117658213859356) (lf 1035923583015338118)) (node (lf 1089973376418857106) (lf 128108608413863) (lf 15369453626) (lf 1089973376418857106))) (node (node (lf 11476770955) (lf 1728707) (lf 1135043461982748884) (lf 11476770955)) (node (lf 85232590957988797898440714) (lf 114912656949392) (lf 3309941) (lf 85232590957988797898440714)) (node (lf 129205167022219) (lf 1810525) (lf 12886237248) (lf 129205167022219)) (node (lf 1515577) (lf 1117020816129425608) (lf 136352327729216) (lf 1515577))) (node (node (lf 44533509398543) (lf 127008023060679) (lf 2072701) (lf 44533509398543)) (node (lf 180238) (lf 6241820755) (lf 119856431841296) (lf 180238)) (node (lf 96768768688270) (lf 995415378645057692) (lf 16644333688) (lf 96768768688270)) (node (lf 136352328261784) (lf 68726792478765) (lf 16644595832) (lf 136352328261784))) (node (node (lf 1677910035) (lf 7181279307) (lf 3227907) (lf 1677910035)) (node (lf 1859747) (lf 47834259308566) (lf 117657945423896) (lf 1859747)) (node (lf 132504104607889) (lf 8929278099347788546210) (lf 117659958689846) (lf 132504104607889)) (node (lf 68723570860061) (lf 132507057856721) (lf 136354072559706) (lf 68723570860061))))) (node (node (node (node (lf 9518817198302440800262) (lf 68723839311901) (lf 132506990543024) (lf 15705350250)) (node (lf 5838659603) (lf 981896882577490058) (lf 3211529) (lf 5838659603)) (node (lf 1867938) (lf 5973401685) (lf 131951596797976) (lf 1867938)) (node (lf 63225610018867) (lf 958565) (lf 128655075131446) (lf 63225610018867))) (node (node (lf 11208351879) (lf 106115557171377) (lf 2007157) (lf 138554169589866)) (node (lf 1269787) (lf 4966629390) (lf 3227973) (lf 1269787)) (node (lf 7046897705) (lf 51133398212635) (lf 128653330300956) (lf 7046897705)) (node (lf 31339772698647) (lf 1908841) (lf 136351925076026) (lf 31339772698647))) (node (node (lf 1171471) (lf 1679561) (lf 66527500640313) (lf 1171471)) (node (lf 981870491076804746) (lf 63227757748243) (lf 83572547584016) (lf 981870491076804746)) (node (lf 7315267629) (lf 68725718605853) (lf 14631067738) (lf 7315267629)) (node (lf 66524816023607) (lf 59380809154602) (lf 14631329882) (lf 66524816023607))) (node (node (lf 3422740499) (lf 7047028807) (lf 68726725247036) (lf 3422740499)) (node (lf 10470228112) (lf 14832804051) (lf 131951059927056) (lf 10470228112)) (node (lf 35737416622121) (lf 6241853521) (lf 11677491246) (lf 35737416622121)) (node (lf 32989308600346) (lf 139104127639757) (lf 128657222615126) (lf 32989308600346)))) (node (node (node (lf 1597575) (lf 139101174472891) (lf 64329148424243) (lf 16643981413)) (node (lf 84023517546404981246148614) (lf 6241755211) (lf 3178789) (lf 84023517546404981246148614)) (node (lf 56628540203047) (lf 8120901717) (lf 10940022812) (lf 56628540203047)) (node (lf 92484965266054652776169490) (lf 2007269) (lf 138550679928886) (lf 92484965266054652776169490))) (node (node (lf 84122371432583) (lf 1597507) (lf 139104933028083) (lf 138554706460786)) (node (lf 6107144219) (lf 925777) (lf 3342675) (lf 6107144219)) (node (lf 58827831877675) (lf 50583642390554) (lf 138548935098396) (lf 58827831877675)) (node (lf 30239925518358) (lf 66528037642281) (lf 117660629778496) (lf 30239925518358))) (node (node (lf 3154239499) (lf 1876173) (lf 66527433523256) (lf 3154239499)) (node (lf 14832345243) (lf 133605092925651) (lf 95667175669776) (lf 14832345243)) (node (lf 26941189316623) (lf 6241755165) (lf 15436374118) (lf 26941189316623)) (node (lf 66524816023577) (lf 129758144512170) (lf 15436636262) (lf 66524816023577))) (node (node (lf 12013707411) (lf 14027399367) (lf 139104597409980) (lf 12013707411)) (node (lf 319523) (lf 16443482325) (lf 85772107743256) (lf 319523)) (node (lf 62126769446957) (lf 720976) (lf 15369355310) (lf 62126769446957)) (node (lf 103366643826842) (lf 1135039063399366860) (lf 138552827412566) (lf 103366643826842)))) (node (node (node (lf 1597587) (lf 138551150198940) (lf 63228495937586) (lf 128658296356966)) (node (lf 118209782145159) (lf 15906480331) (lf 3326245) (lf 118209782145159)) (node (lf 127005338427527) (lf 8120901657) (lf 105563585773596) (lf 127005338427527)) (node (lf 133603213598867) (lf 57181517430822) (lf 117660227125306) (lf 133603213598867))) (node (node (lf 5033287691) (lf 811075) (lf 1135043461982863588) (lf 5033287691)) (node (lf 3959644171) (lf 7583965201) (lf 3342697) (lf 3959644171)) (node (lf 102816082649227) (lf 121510733439179) (lf 12482723875) (lf 102816082649227)) (node (lf 101167352135830) (lf 136904835915977) (lf 126456722931776) (lf 101167352135830))) (node (node (lf 385039) (lf 5839069255) (lf 136905573990584) (lf 385039)) (node (lf 1812127759) (lf 8929188018558074372242) (lf 9664225296) (lf 1812127759)) (node (lf 25841342136334) (lf 139103053717661) (lf 16107462768) (lf 25841342136334)) (node (lf 136901614297241) (lf 1941613) (lf 16107724912) (lf 136901614297241))) (node (node (lf 117108525703317) (lf 15638143177) (lf 3162371) (lf 117108525703317)) (node (lf 1368227) (lf 48384350765126) (lf 105563317338136) (lf 1368227)) (node (lf 106114751783057) (lf 133606435250403) (lf 105565330604086) (lf 106114751783057)) (node (lf 35738222026781) (lf 62129655578672) (lf 128657491050586) (lf 35738222026781)))) (node (node (node (lf 2617434119) (lf 35738154893360) (lf 134156727894226) (lf 138553901154406)) (node (lf 12416393367) (lf 5436399631) (lf 3211577) (lf 12416393367)) (node (lf 1035927981061849222) (lf 977398781112287384) (lf 119857237147676) (lf 1035927981061849222)) (node (lf 3825639475) (lf 127558852821190) (lf 126456320278586) (lf 3825639475))) (node (node (lf 11476787339) (lf 1859779) (lf 2039929) (lf 11476787339)) (node (lf 102814874558611) (lf 1728595) (lf 3342709) (lf 102814874558611)) (node (lf 837765199679471754) (lf 6241869909) (lf 1335363) (lf 837765199679471754)) (node (lf 35737953558581) (lf 1117024664621449416) (lf 138551351017536) (lf 35737953558581))) (node (node (lf 360297316978098184) (lf 127008023044231) (lf 68726792364093) (lf 360297316978098184)) (node (lf 10537345169) (lf 6241853525) (lf 9664503824) (lf 10537345169)) (node (lf 96768768655502) (lf 1135028616763703452) (lf 16912449571) (lf 96768768655502)) (node (lf 1531963) (lf 68727060930637) (lf 16912449603) (lf 1531963))) (node (node (lf 1677910023) (lf 7181393995) (lf 3260675) (lf 1677910023)) (node (lf 827433) (lf 14430134471) (lf 119856968712216) (lf 827433)) (node (lf 105564995960976) (lf 1876069) (lf 119858981978166) (lf 105564995960976)) (node (lf 35738221977629) (lf 132507057856689) (lf 138553095848026) (lf 35738221977629))))) (node (node (node (node (lf 1138823) (lf 68723570810909) (lf 132506722107568) (lf 16107044965)) (node (lf 3691175943) (lf 1053954476615417994) (lf 3211543) (lf 3691175943)) (node (lf 1368103) (lf 5973401673) (lf 136349643374616) (lf 1368103)) (node (lf 63225878470707) (lf 1876195) (lf 131953610063926) (lf 63225878470707))) (node (node (lf 11208417415) (lf 12953559217) (lf 68727597867123) (lf 136355548954736)) (node (lf 1946378259) (lf 1712209) (lf 3293509) (lf 1946378259)) (node (lf 1400875) (lf 50033349713947) (lf 131951865233436) (lf 1400875)) (node (lf 30790016974886) (lf 66528037642343) (lf 138550948364346) (lf 30790016974886))) (node (node (lf 3154255887) (lf 1745097) (lf 66528238960728) (lf 3154255887)) (node (lf 1286173) (lf 63228026183699) (lf 85771570872336) (lf 1286173)) (node (lf 7315365933) (lf 8389369941) (lf 827427) (lf 7315365933)) (node (lf 66524279136281) (lf 58830449360938) (lf 1876035) (lf 66524279136281))) (node (node (lf 5570224147) (lf 5973352521) (lf 139104664527069) (lf 5570224147)) (node (lf 12886179992) (lf 16443416787) (lf 133050571571216) (lf 12886179992)) (node (lf 35737416622097) (lf 6174736464) (lf 13087653934) (lf 35737416622097)) (node (lf 32438948806682) (lf 139104396091597) (lf 131955757547606) (lf 32438948806682)))) (node (node (node (lf 1335435) (lf 139100906021021) (lf 63779392733266) (lf 16644874360)) (node (lf 100615582834835) (lf 6241787981) (lf 3195173) (lf 100615582834835)) (node (lf 56628003266567) (lf 5973385241) (lf 95667980976156) (lf 56628003266567)) (node (lf 102816619585683) (lf 1892455) (lf 105565599039546) (lf 102816619585683))) (node (node (lf 1138699) (lf 581699) (lf 136905641320661) (lf 138555109113976)) (node (lf 50031738724379) (lf 663569) (lf 3244381) (lf 50031738724379)) (node (lf 58827831894059) (lf 50033282596890) (lf 11678277678) (lf 58827831894059)) (node (lf 101717107957927) (lf 108807751488355205353373736) (lf 119859653066816) (lf 101717107957927))) (node (node (lf 122891) (lf 1876181) (lf 136905641238713) (lf 122891)) (node (lf 121508719730843) (lf 133605361377491) (lf 100065222246416) (lf 121508719730843)) (node (lf 216198623455920142) (lf 8389369885) (lf 15704342563) (lf 216198623455920142)) (node (lf 94300641405253634983526424) (lf 129758144315562) (lf 15704342595) (lf 94300641405253634983526424))) (node (node (lf 12013723795) (lf 15638012103) (lf 139104597278908) (lf 12013723795)) (node (lf 352291) (lf 16443416725) (lf 10939990040) (lf 352291)) (node (lf 62126769446953) (lf 1859683) (lf 131953073193006) (lf 62126769446953)) (node (lf 103366643761306) (lf 1974385) (lf 14630559834) (lf 103366643761306)))) (node (node (node (lf 873787397950750854) (lf 138551351550108) (lf 134706483716275) (lf 131956831289446)) (node (lf 819738705199775878) (lf 14832771277) (lf 3309867) (lf 819738705199775878)) (node (lf 127005875298439) (lf 136903762043093) (lf 10469531676) (lf 127005875298439)) (node (lf 837769598262853778) (lf 56631426072614) (lf 119859250413626) (lf 837769598262853778))) (node (node (lf 2885902347) (lf 1630403) (lf 1117027414004498644) (lf 2885902347)) (node (lf 6107127819) (lf 132505178579089) (lf 3309933) (lf 6107127819)) (node (lf 129205167055019) (lf 14698569931) (lf 12483584058) (lf 129205167055019)) (node (lf 101167352037526) (lf 136905372803273) (lf 128655746220096) (lf 101167352037526))) (node (node (lf 96216999387275) (lf 6912925767) (lf 1121530463204868280) (lf 96216999387275)) (node (lf 213014) (lf 8929206032956583854226) (lf 13087408144) (lf 213014)) (node (lf 97318524510375) (lf 139103053652125) (lf 16241680498) (lf 97318524510375)) (node (lf 136902151184537) (lf 68727060930667) (lf 16241942642) (lf 136902151184537))) (node (node (lf 116558702747794) (lf 1663051) (lf 3187075) (lf 116558702747794)) (node (lf 1400995) (lf 48384350765078) (lf 10201096216) (lf 1400995)) (node (lf 132504104607919) (lf 8634112179769926238370) (lf 12214362166) (lf 132504104607919)) (node (lf 68723839311931) (lf 62129655382064) (lf 131956025983066) (lf 68723839311931)))) (node (node (node (lf 4764917767) (lf 4362567736) (lf 134156727894194) (lf 131957099724906)) (node (lf 14563877015) (lf 5369315398) (lf 3277117) (lf 14563877015)) (node (lf 7046766631) (lf 1794139) (lf 10469810204) (lf 7046766631)) (node (lf 7852204085) (lf 127558852821158) (lf 128655343566906) (lf 7852204085))) (node (node (lf 11476885643) (lf 11953940565911115726914) (lf 66528306077785) (lf 11476885643)) (node (lf 102814874558603) (lf 63227757764691) (lf 3252619) (lf 102814874558603)) (node (lf 1053937981793255562) (lf 6241869901) (lf 1597603) (lf 1053937981793255562)) (node (lf 66524279136309) (lf 1925227) (lf 14362001475) (lf 66524279136309))) (node (node (lf 360314359609671692) (lf 963880284776317062) (lf 68727262249052) (lf 360314359609671692)) (node (lf 12953297049) (lf 7852466261) (lf 15369109520) (lf 12953297049)) (node (lf 96218677297294) (lf 1135028616763637916) (lf 16912769148) (lf 96218677297294)) (node (lf 33539064422427) (lf 68727060930605) (lf 16913031292) (lf 33539064422427))) (node (node (lf 3691192343) (lf 6107521035) (lf 3293443) (lf 3691192343)) (node (lf 827437) (lf 14430134423) (lf 15369175064) (lf 827437)) (node (lf 131953275027600) (lf 827491) (lf 12214640694) (lf 131953275027600)) (node (lf 68723839311925) (lf 132507057660081) (lf 15435874405) (lf 68723839311925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae0b581710ac5 0x5ac266816909a5 0x5c6156829e82d7 0x141631383150a09) (w 0x124a2b1c0b901ad 0x8fc08184a70962 0x18ce0dd81b48c63 0x36231ac3a707f1)) (q (w 0x4440db46378172 0x6440f546398122 0x18f60b482228c77 0xdb231fc2b506d9) (w 0x65400b46418612 0x7140d3464381f2 0x8760fb821c8c8b 0x191e014825b0235))) (q (q (w 0x1002324c07f01b5 0x44c1cf464b87c6 0x193e18d84588c9b 0x5a328c42d0841) (w 0x5a2e0c5c10a82 0x5a2a2c5c50a8a 0x5a2efc55f0bbe 0x5a29dc5ab0a76)) (q (w 0x11aa29bc5930a6e 0x5a329c38b071a 0x17aa2bcc5790a66 0x19562d6857b038a) (w 0x162a32bc1130371 0x115232cc57b0612 0x130c247465b8636 0x6d2247c103093a)))) (q (q (q (w 0x1504082449d83aa 0x157c08245418bc2 0x14cc082455f8c26 0x128c11f45338b02) (w 0x3dc07c81ea8bc3 0xe2c1c6846c8cbb 0x197632e81050cbf 0x120e08184830929)) (q (w 0x41224ac42d08a9 0x198607a8455071a 0x198e1c3838d083d 0x19960f6803f03d5) (w 0x8aa1e7c137079d 0x10b420f466782ee 0x19ae089815e8cd3 0x19b60fb81f50a59))) (q (q (w 0xe8a337c2050441 0x73a338c237047a 0x5a0e7c60d091e 0x1072247c52f0ace) (w 0x46a2b3c387071a 0x9cc1dd411b81ea 0x114a339c4050806 0x6d233ac389071a)) (q (w 0x15c20c7c08f031e 0x88a2b4c5690612 0xf54201457182ce 0x19e61c583ea8cef) (w 0x11d233dc13f03e1 0x14246867d8982 0x4ac098867f8206 0x1a0618a844a8257))))) (q (q (q (q (w 0x12341c12f02a9 0x87a23ac47708ea 0x714283447783e6 0x109c23146858386) (w 0x1a2608683968d0f 0xde607d838706f1 0x88a345c34f08bd 0xf8c1e6468d838a)) (q (w 0x1a46176835a8d1f 0x1a4e21281f308dd 0x16ae2d581c50bb5 0x11ba34ac1870829) (w 0xb5234bc33b084a 0x4340d342d585ce 0x1a6e1ea84008d33 0x12aa34ec2ed08e1))) (q (q (w 0x130625184ab8982 0x19ee0f880f70cf5 0x5ac2b7816709c9 0x15be1eb846482d7) (w 0xfda34fc1c70b75 0xeec20046a187ae 0x1a8e0c081b88777 0x5a352c3b908a1)) (q (w 0x128a277c4f909de 0x128e11f80050cfa 0x11aa27cc1910371 0x11a410b467d85d6) (w 0xdde1c3837688d3 0xd761ae824b06bd 0x108a1afc2ed0839 0x109c22546a78322)))) (q (q (q (w 0x1aae1a083288d53 0x9e613c827f0945 0x10da13fc205043d 0xa641f546ad8832) (w 0x1abe1eb83c087d7 0xcb2358c0b90659 0x1002359c27d015a 0x9f41e343eb87d6)) (q (w 0x1ade02480d88d6b 0xcb235cc0ab01ad 0x15406c46bb8682 0x1afe0c8841e8d7b) (w 0x1b061d482b307e5 0x412361c2ad07e5 0x36a297c56d0a5e 0x22c17c46c58092))) (q (q (w 0x1b26181836c8d8f 0xdb2365c08b01ad 0xc541b446cd8556 0xc0403c85628d9f) (w 0x1b4e12b82f88da3 0xda236ac34f06d1 0x12a411f46d78682 0x36a36cc2a90953)) (q (w 0xd041b546db8116 0x1b7e12b86c68dbb 0xdaa370c1fb03c5 0xc0c1b446e3855a) (w 0x1b9e15683f68dcb 0x6cc0da80270235 0x1bae05c81e68dd3 0x8fa376c0a50d95)))))) (q (q (q (q (q (w 0x22c0d444a5894a 0xe7c014825e8ddf 0xec422846f1873a 0x1bd6216846a8de7) (w 0x1b9237bc2530601 0xcec37146f98676 0x1bf615683668df7 0x8fa37fc3b908b1)) (q (w 0xdbc20e44a7894e 0x1c0e21d841c8e03 0xa82382c2ad0db9 0x8fa383c2af0092) (w 0x2bc196423f8982 0xf2c02082848983 0x82c0f64709879a 0x1c3612b81708e17))) (q (q (w 0x1002387c1f703c1 0x9c0d947118762 0x74c22a4713836a 0xde611e83788e2b) (w 0xdda036c06d00ed 0x3e40cd407781f6 0x46607a81188337 0x10da169c23b05a5)) (q (w 0xe3421c4377871a 0xdee07d837a886f 0x66212fc23704bd 0x8ec16b419981f2) (w 0x4f607b813c85af 0xa1209fc0f7027d 0x3d408e42858472 0x98611b8260823b)))) (q (q (q (w 0x65a21ac38d0869 0xe3421d419781f2 0xfa61c583e88873 0xee2143c239050d) (w 0xe241de443b8712 0xfb61c583ec877b 0xb520b5c21902d5 0xe3435642d58476)) (q (w 0x191e07a86468d5b 0x10aa1d7c381075d 0x3c40c6442b870a 0xf861c183e0831b) (w 0xb22165c2330595 0x3bc09942c98466 0xdce07983728267 0x73a38bc1d10a65))) (q (q (w 0x3bc09541cf8ab2 0x9e611882788257 0x1223fc47f0009 0x11e400244818902) (w 0x11ee23d800488f3 0x40a002c47d0009 0x1244081447d891a 0x40e2498102891b)) (q (w 0x11ea23cc4c308f1 0x12fc252447b897e 0x1625c80048923 0x11fa246c4b90919) (w 0x12c4253447f8962 0x122e250848a8927 0x5a240c4a10901 0x3ec00b40f581ea))))) (q (q (q (q (w 0x3de07b801681f7 0x5a07cc0f9002d 0x153400b44a18a7a 0x129e2ab8016894b) (w 0x5a258c555002d 0x156c00b44b98a1a 0x130e2a88016897f 0x41200bc4cb002d)) (q (w 0x3c082400b8016 0x4e0098104801f 0xdca082c53f0209 0x1da1b9c37f046a) (w 0xe1c1bd4077847a 0x132e17386ac86f7 0x128207dc23d01f5 0x1724082422d845a))) (q (q (w 0x12862e684a4820b 0x12c2252c5d7094d 0x146425c44a78baa 0x12e62ed84be8963) (w 0x5a25fc5d10985 0x83432e401789ae 0xbec06a82a48987 0x2bc37044d7865e)) (q (w 0x6c60d881968a1b 0x1466007800b01f1 0xcbe05c827d065d 0x107a194c27d0651) (w 0x1012169c2d300e6 0xfc09f453d8532 0xcbe15e832e8a7f 0xbd22a6c0ab03c5)))) (q (q (q (w 0xb941af455184ae 0x107c173842286bf 0x155e33c84008aab 0x36c04480850901) (w 0x80e10184828ab7 0x1aca217c42f0de5 0xaf438045c9868a 0x17560b082208b9b)) (q (w 0x12b22ebc1610445 0x4b4318465d8902 0x19e61d883ea825b 0x1b6a319c1810c65) (w 0xb1c13c46ad8092 0x1b861ea845e84f3 0xcaa380c07f01ad 0x1036231850d081a))) (q (q (w 0x882286c07901ad 0x120425a471983e6 0x1c6e05680d8896b 0xf861f08493096d) (w 0xf761ef83dd0c61 0xfca1efc2570545 0x109422a43f387ae 0x18c60fb8220896f)) (q (w 0xd161a280af0819 0xb22206c0450549 0xd5c128423f847e 0xba433e42c986aa) (w 0xfe409084488cfb 0xf5c22f43ad875a 0x96c1d9839c87f3 0x1c7e02984808e3b))))))) (q (q (q (q (q (q (w 0x1002390c3a50d35 0x100a136c26f04da 0xf2a139c40504e6 0xb3420e472386ea) (w 0xa3414f47258862 0x642404727851e 0x1ca6151829f006a 0xbd417c80670595)) (q (w 0xa1e14a82868e57 0xd4624884af06a1 0xdb2248c2bd0839 0x9bc1cf44af855a) (w 0x8340f7472d8746 0x1c8c14987088e5f 0x105c236470986ea 0x9c413a864a8e47))) (q (q (w 0x192e05f81ee84e3 0x110c231413b8276 0x1cce03c80da8e63 0xdaa39ac4250895) (w 0x58433b4737869e 0x1ce60dd821e8cef 0x12de23181bb096d 0xe7c1ce80290231)) (q (w 0x6ec18184548233 0xbea39dc21f06d2 0x94239ec2c5010a 0x116218cc319062e) (w 0x1c40cc473f83ae 0xc020ccc1eb03de 0x11540db82e70736 0xb9e0ea809308b2)))) (q (q (q (w 0xfca3a0c2bd0601 0xb0413c4743855a 0x1d16153840484f3 0xca23a3c19103d9) (w 0x7fc10f44918922 0x11b4107835a8e93 0x107237ac42d0dea 0x64437442d385a6)) (q (w 0xd160fd83448e97 0x156a3a6c0a501b1 0xd6a3a7c0d90152 0x5bc2414751848e) (w 0x8340f5416d82da 0x124c25d842a8ea7 0x117c0d082df0977 0x19f412841a188ca))) (q (q (w 0x632138c3e304e2 0x190c0f6418d8936 0x19f60c081b28937 0x1d5622982eb086d) (w 0xcaa13bc2770e19 0x83c28840af815e 0x1c361a083430b1a 0xdb23abc1f50441)) (q (w 0x7342c54759855e 0x1d7618a86d68eb7 0x162a3afc6d50a21 0x2d42404761862a) (w 0x7243a447638162 0x87c0cf84628e93 0x59423e476583fe 0x594081476782c6))))) (q (q (q (q (w 0xabc267476982c6 0x1db606081ee8ed7 0x10723b7c17702b1 0xa12171c2eb05c6) (w 0x1dc61e983cd052a 0x1aba0cac19503d9 0x1c40f545cd8b9a 0x1a4095407183de)) (q (w 0x1dd608381528ee7 0x108a3bbc06f01f1 0x44c0db4779832e 0x3dc07a815e8ef7) (w 0x43c084867e8efb 0x11b414c835a8213 0x19d4307477f88de 0x1e0e0c381a68f03))) (q (q (w 0x19fe11a837f0cfd 0xe7a33ec1070cf9 0x109c34047858762 0x60c0fc81e08f0f) (w 0x7e608386a28307 0x1182351c39b0235 0xdc4208478987ae 0x1e3621686be8f17)) (q (w 0xa4c1e881e9032d 0xf961f2846b08da 0x11b419a81e907a1 0xcc4237433588d6) (w 0x65c19b83d303d2 0xf9411d831905a6 0x10b420f841d00e6 0xcd437a42d385c6)))) (q (q (q (w 0xb8c169838b032e 0x107c20e807307ca 0xe2428c42d3885a 0x8ec03982d308a2) (w 0xb4e216841f083a 0xa561e6829507a5 0x1fc171c05501b5 0xcd608681528663)) (q (w 0xbda1e8c2ad0541 0x12bc2c343e58116 0x168405585268f1f 0x1e4e35e852e8f23) (w 0xb8a3cac2e30a5d 0x95c152479780f2 0xa541f683cc8f33 0x4cc23f8496852b))) (q (q (w 0x3c00584a48267 0x2c29b43ed8c16 0x56224bc59b001e 0x3c00580f701ea) (w 0x4c24b479b820a 0x1e7608280f6892f 0x14ea3cdc0130f35 0x16cc005800f0026)) (q (w 0x107c2aa84388a77 0x1556157836a8873 0x1cb412f479f869e 0x10d434e837684bf) (w 0xd041a1852c86ef 0x1a7607a81b8886b 0x1e86295831509d9 0x1e8e2fd831509f9)))))) (q (q (q (q (q (w 0xa823d2c3430a25 0x94c15247a784fa 0x1ea608881b884a7 0x10d428e834f0bf9) (w 0x13ac21384e68f57 0x18fe18a863e89cf 0x1ddc011802702b9 0xee2011c1b70366)) (q (w 0x9d6229845504ea 0x10dc17582470dfd 0x92c15d427584ea 0xbae107876c8497) (w 0xf0a1dcc20d0455 0x9f419646ff825e 0x1dde1b883968edb 0x141a3d6c3090f01))) (q (q (w 0x13ea3d7c3090616 0x1cc0cd44fb862a 0xaf4211419b8832 0x1ebc27d85ea8f63) (w 0x57401e815889f7 0xe2418e8450807b 0x1ebe124838d049e 0x1ece254804d0901)) (q (w 0x14621bdc23d06f5 0x2543d445198026 0x19fe079867e8f53 0x8fa381c5670e05) (w 0xe1425d423f8466 0x4ce07781328977 0xf72173c31705cd 0x3b408443178706)))) (q (q (q (w 0xf3402082848213 0x41428c43dd8796 0x125e2cd84968a33 0xe4a2b0c6bd0ac1) (w 0x1e6c29747b586e2 0x13aa3dbc4070712 0xabc26347b9855e 0xe5612b83948f77)) (q (w 0x1ef6022810702b9 0x9343dfc38b07b9 0x100a3e1c3870f83 0xef23e2c3890716) (w 0x4f21dec39f0e5a 0x4f61e683cb0082 0x2c00780130ef9 0x4c25c472d820a))) (q (q (w 0x1f1e307800b001e 0x17b212fc25f0745 0x7b23e4c5e9084e 0x24c0da453f8a7e) (w 0x1f360c884388f97 0x183c30584270c25 0x177c21383ec8f9f 0x2c00780130972)) (q (w 0x4c07d47d18f9e 0x1f4e1c3800b001e 0x127a3eac01301e9 0xe9c224448d891a) (w 0xb3e167841c893f 0x1f5e05480a70901 0x56a3ecc07d0901 0x14640f847db82f2))))) (q (q (q (q (w 0x1f7e28c81b48fbb 0x5b425447e1804e 0x1f9604880a28fc7 0x7b221bc191086d) (w 0xc241b447e78a32 0x1fae0c381a88fd3 0x13fc007801309dd 0x12fa277c4ff0016)) (q (w 0x1814009800f0016 0x4c00580f68fdb 0x10e63e984388fdf 0x114e23683fd08a5) (w 0x18dc3f8c0ab0a39 0x114c11547f381b2 0x1fd60d9853288a7 0x12823fbc3b10231))) (q (q (w 0x68c0c387f70f16 0x41407a87d30fea 0x1a3c3f681eb0a6e 0x3c00583ed01ee) (w 0x1f4c28c81050026 0x114c212838d085a 0x4bc0f044538cce 0x14ba29bc18703c3)) (q (w 0x1fb429b86678ede 0x83424b81f30d1e 0x146433483ed01ee 0x3c00580f50fa6) (w 0x41421e87810026 0x2c07a87f508a6 0x1e0400785190026 0x1fc2229c105087a)))) (q (q (q (w 0x1bfc3db45378172 0xff41ea820d092e 0xec4250837107f6 0x3c009800b094a) (w 0x1f4c1c585190cd2 0x1ac21fdc3e30fda 0x1bfc297468f84fa 0xfec0f584970f36)) (q (w 0xff41d884a106e2 0x1fb408280f707aa 0x4c00584a507c6 0xe2c28c8669001e) (w 0x3d433343fb8fa6 0x414007800b01ee 0x1bfa333c38b0026 0x1d4c24b476f86e2))) (q (q (w 0x52408c84a10ede 0x129407b83fb0cce 0x4c00587ed0cd2 0x1f4c082800f0a32) (w 0x74c1c583d507c6 0x4343c143fb88a6 0xfb43a98497094b 0x3e407b84a10cd2)) (q (w 0x1f4c0e985330376 0xfb2333c453020a 0x1d4e0cb8669094a 0x74c29981bb03ba) (w 0x11b23b7c4530fa6 0x1dbc2cd87b7841a 0x199c005838d0c02 0x1d4c24b466787f6)))))))) (q (q (q (q (q (q (q (w 0x3c1c686010f6e 0x14cc1fd81bb0cce 0x199e22987d303a6 0x12941ad82cf0c15) (w 0x14cc0dd821108d6 0x180412687d303a6 0xe24228824f063a 0x1edc24b81d70492)) (q (w 0xfec3338013071a 0x4c1c6846d08a6 0x5243fb83fb0cce 0xc7622987d303a6) (w 0xfee0bb87c50f35 0x13ca18ec31d0a5e 0x1fc28044538d9e 0x3c00b4501821a))) (q (q (w 0x4c00584a08ccf 0xfb23a9c601001e 0x43430d43ed8026 0x11c31b476f8b16) (w 0x1fd602a82a48fe3 0x22c0d547f984ae 0x1ff60b482208ff7 0x1ffe1c6838908a1)) (q (w 0x124a37fc3d70dfd 0x7fc1014801868e 0x200e0b684bc8407 0x20161a583470951) (w 0x200e0cf88030855 0x1b32403c1270529 0xd2c40046cd8622 0x45c04881b69003)))) (q (q (q (w 0xef608983bc9013 0x146a405c4811009 0x1cc41b4480d869e 0x1b3424188050e63) (w 0x87a241c749043e 0x2d423a47318e62 0x1e7e3cf851a8e93 0x1362407c04502b9)) (q (w 0x1d8c254481181c2 0x204e04384748ec7 0xcaa2a6c1fb0a99 0xac43f14815847e) (w 0x96012811c8563 0x18c208ec42d08dd 0x109439d47e382d2 0x69406d473b88c6))) (q (q (w 0x35606a81ac902f 0x204a058c0b10e91 0xc441b347498106 0x204e1a0846286cf) (w 0x1012039c073032d 0x58c241481987c6 0x8a241c1f70c62 0x1be422a4023807a)) (q (w 0x143628681b4807b 0x170240dc1bb0bad 0xae420345c1811e 0x15431b42b98766) (w 0x41c03c81b68767 0x14b240ec15501b6 0x87a40fc529084e 0x16f42c68821838a))))) (q (q (q (q (w 0x209623b81ec9047 0xd8a010c0210145 0x3041b1482785e2 0x20ae0b3868c9053) (w 0x1962416c0550db5 0x20be17887590d5a 0x6dc0938107029d 0x7cc052807903de)) (q (w 0x53e11080d901b6 0x444011483182ce 0x2fc3ee4023801a 0x11c4184111826a) (w 0x4d432547dd8a5e 0x53a418c7190c97 0x6da419c52f02c2 0x11c41947338e66))) (q (q (w 0x44425c48338a5e 0xc243d687dd0046 0x18e441884b88fbb 0x16ec4198161031e) (w 0x1d6418485bb0fba 0x1f76074882f031e 0x20be36d87bd0ff5 0x6a405281811049)) (q (w 0x133c0e2808b0d96 0x44400b483389a6 0x199a011c4df0046 0x15426f87330fc2) (w 0x5a011c023099a 0x5840c786391062 0x134c074802302fa 0x1f742748833031e)))) (q (q (q (w 0x57408387fa8047 0x206c02385690376 0x1d6432c86db008a 0xc243ac411185e2) (w 0x44601181110b76 0x446088883309d1 0x13e4266c7d10895 0x15a40d788248ad3)) (q (w 0x6be07488290376 0x4c005800f0d39 0x6ba2b4c519020a 0x14ec3e382f10612) (w 0xc243e684cc835f 0x13360dd87c70fa6 0x8c088809d035d 0xc240e2875e8047))) (q (q (w 0x60438c81ec835f 0x20bc04581610352 0x144437683090ebe 0x6be18481af0daa) (w 0x208a10bc21703d9 0x35c05281ed03e6 0x71404581a90302 0x18ba0d7c1af0b1a)) (q (w 0x1b641b5469d8daa 0x1b6c36580530fae 0xd3c2ac860d0bb2 0xc1c317858b0db3) (w 0x6bc295869d060a 0x1cce01180dd0e33 0x16ec28a83090da9 0xc243af47d78b7a)))))) (q (q (q (q (q (w 0x11ec24480ba8ebf 0x13403486d708f7 0x35c28b850b0216 0x1b543fd81a901b6) (w 0xc243af81c50116 0x42e416858c80d3 0x162a244c1dd00d2 0x14bc244875f905a)) (q (w 0x8c06e87d70e66 0x1b5c061851c8e67 0x12c409a851903e2 0x18e40c786d50a42) (w 0x1f863d583688fbb 0x4d428c81f10186 0xc243ee86130bbe 0x56a3eec639031e))) (q (q (w 0x81409a80570baa 0x1f74317852b0972 0x5522eac18f0c72 0x7c43eec107024e) (w 0x14bc02a85190366 0x29435e47fb8a42 0x175429787fb0d7b 0x12a23fdc3090daa)) (q (w 0x15436688238e9e 0x14bc1b48349069a 0x18442ee83090baa 0x1fee3fd852d0aba) (w 0x5940b18765039d 0x68c04c866f043e 0x8141a785d50a5e 0x3743fd862f0a56)))) (q (q (q (w 0x95c3bb8622839f 0x1ccc0e787d68bab 0x20ba0e7c02301ba 0x1a4288850f1036) (w 0x6ec18486d503ba 0x64435485288a1f 0x202a337c6d5042e 0xda41b6804f0556)) (q (w 0x35c06c8089010a 0x142c287866f014a 0x6ec36a85170a3e 0x1b5428a450f8612) (w 0x85a287c3090a1e 0x35c0d480a50302 0x1632337c1bb0116 0x143c309866f0ad2))) (q (q (w 0x18bc13f852a8a1f 0x6ec04e850f0b76 0x8e01180dd039e 0xb2c05d848b0959) (w 0xc41f281cf80d6 0xdb43b586db0d96 0xe00180ba87cb 0x200425481030916)) (q (w 0xc40e782fb045e 0x22c0de86db0d96 0x11841c181450a66 0xc0c1838455084a) (w 0xd2c1a3834107ca 0x2ee11081210e76 0x40c24580010005 0xd1c1a588010952))))) (q (q (q (q (w 0x8cc17d40018682 0xa743634003845e 0x73e1b6876b0db6 0x411a8233081d) (w 0xe0c0a281bd0d96 0x88423081210a66 0xc0c1838455084a 0x87c05d873b039e)) (q (w 0x5340ae852e8003 0x2ee0b08045020e 0x7740f681f30001 0x19d428c4001818e) (w 0x37400080230243 0xb0c19540018046 0x43768532828b 0x15f402d86dc8003))) (q (q (w 0x22c11180d9099e 0x16e06080a501ae 0xec28c824d0085 0x209423b81ef01a6) (w 0x40dd80a100b6 0x1234104400181ba 0x10e376858c8077 0x37402dc6ad09d5)) (q (w 0x482000c0010b1a 0x29428680a183aa 0x3c3ce40d383aa 0x2840f881b50122) (w 0x7540c7867501a6 0x6000802301a7 0x35c1a7808b0a21 0x1444102873a837b)))) (q (q (q (w 0x1a220dec1bd0d96 0x2940de41cf84ae 0x10e02180010046 0x11520dec1350961) (w 0x48410b42098dca 0x2ee05d81ac8587 0x7cc0f781370f29 0x11de28c821687cb)) (q (w 0x8c00080430585 0x8141a7873a8587 0x12360c086ee8917 0x85c246827f0a21) (w 0x10c00082c30376 0x189433f83c68587 0x29c14d80530382 0xdac0d483e50152))) (q (q (w 0x7f410080d701b6 0x7b40c081ef024e 0x8821f2c08b03e6 0x85c0c080db0176) (w 0x2ee296808b07ca 0x1b1a1f2c7b906d5 0x12042548255060e 0x36c05480a700a6)) (q (w 0xd241a6808b01ae 0x157430885dd0176 0x1eac1b540bb8a5a 0x95418382f8895b) (w 0xb0c05d858c84ab 0x9d2021c0010086 0x2ee33a81130fb6 0x63c25886390f25))))))) (q (q (q (q (q (q (w 0xbc41b180c30916 0x6f213ac0a503aa 0x85a0dec18f0c72 0xb43f242c38322) (w 0x10dc12182ef01f2 0x3e60ea818f08aa 0x6f429780551039 0x7cc10281ef024e)) (q (w 0x4d405d815e837b 0x63c31c84b100ae 0xdc0aa405783aa 0x2140db847b020e) (w 0x36c06c80790112 0x142c02b852f00aa 0xc7c39d834f0a2e 0xbc40de80e906c6))) (q (q (w 0x9d416181d503ba 0x2940a285fc806f 0x3e202bc1910c5a 0x15e02b80c30dca) (w 0x1eac061800b0bbd 0x7540c7867500ae 0x2940ea850c80af 0xde01b80e900ae)) (q (w 0x10c01b80a1042d 0x629d80230002 0x22c288876b0e6d 0x8e02a810b01b6) (w 0x75c09040378a5e 0xda418484e88087 0x1eec32040578aaa 0x1ee432040a18a56)))) (q (q (q (w 0x15c050834f0c5e 0x10c07180df00af 0x7b4113879a8087 0x10f43c086cb014a) (w 0x1dac1b540a183ae 0x131a050c0e30142 0x163205dc5110d5a 0x28405d834f00b6)) (q (w 0x10c07180df006e 0xde07180df00ae 0x10e15782ad09c9 0xa8a02dc1d10241) (w 0x2861b680db05e6 0x41407a40bb8092 0x6d40d98091001e 0x74433a818f00b6))) (q (q (w 0x37c02b8001006e 0x189a000c00101c6 0x7140d4405b8612 0x16f42c6862f0116) (w 0x42e090811081f3 0x42c06e87190fad 0x44604587950242 0x77403481af0a5d)) (q (w 0x4442c540698fae 0x37409080f900d2 0x7b207cc1810216 0xf2085c0d1019a) (w 0xd7419981ed08d2 0xf600080f90216 0x95434e83050db1 0x1a4295858b0116))))) (q (q (q (q (w 0x6bc244852e80d3 0xf43eb80690c5e 0xf600080f90216 0xf40dd848d0a65) (w 0x85c199835c807b 0x401e80698216 0x3e61768436807b 0x3e419d81d50411)) (q (w 0x1f1a01ec001007a 0xf4000833b0fd2 0x1f7a01ec00100d2 0x115433a8069813e) (w 0x38c07c805703a2 0xf401b800101be 0x27c33080568003 0x74400081b50366))) (q (q (w 0xf406f80e3006e 0xf615786dc8003 0x13c202bc05502a9 0x13d204fc6850eb6) (w 0xb8a07cc6850d3e 0x3c3f741118102 0xb6c1a84121820a 0x57e3ff8518828b)) (q (w 0x6be009800f0189 0xb2412883e708e1 0x115422c8433076e 0x1343a485e0837b) (w 0xcb438d82d90516 0xdac1b482670656 0x136056834301ae 0xb6414580510f65)))) (q (q (q (w 0xcac196871b058e 0xd0c1b5836904ce 0x37428e4051815a 0x53c0dd85708413) (w 0x153c028421782ce 0x188429286030b9e 0x9d6026852a84ab 0x1cc2161c5670c15)) (q (w 0xe943614333840a 0x43412b877687cf 0x11a629f81ea8867 0x14ca1f6c60b07d9) (w 0x4841e6447b905a 0x11ec29744898fa6 0x1041e4813e88f7 0x7b423884cb0672))) (q (q (w 0xd4c10780c108de 0x1a5c1b4448b85d6 0xd24411448d8896 0x132e1b683690552) (w 0xf2414344e58d9a 0x11c416a83390082 0x83c060846f023a 0x1b9a020c2eb06a6)) (q (w 0x3d40d9411d82d2 0x11ea143c00b001e 0x197c3f340d381a6 0x93c1ad865285ab) (w 0x1eb4272424f849a 0xdf42a485c70a42 0xbae2b487c700aa 0xce631585d50c35)))))) (q (q (q (q (q (w 0x122c297879705d5 0x11ec41380d30002 0xbae184848c81a7 0x14ea1e4c65f0ad1) (w 0x2741e481f3043e 0x423d80d30376 0x13ac1a084da813b 0xf2602a871a81a7)) (q (w 0x1b223dc5f70a4e 0x1c6c28a406d85de 0x146a177c5af00aa 0x814314448b84fe) (w 0x1342ba44e58a4e 0x14e42d485af0a2a 0x5843a2404d8b62 0x18f4111836b09ca))) (q (q (w 0x1b8420244e5843e 0x7c2286c36b054e 0x14fe28c850f8242 0x16f42d7803d09a5) (w 0x7ac06581f08b7b 0xc6c3ff85190242 0x205c0a940cb86c6 0x13640a9c1670ae2)) (q (w 0x32c1b085ad0af6 0x3a42978055013a 0x98613083008197 0xc6c3ff81af08ed) (w 0xd842a0447786c6 0x32c06e84770bab 0x124c3b440cb813a 0x1a3418681ff08ef)))) (q (q (q (w 0x136c0e286d7043e 0x135426484dd09d2 0xdac15782ab0552 0x133c01e857c8927) (w 0x20ac27544938926 0x124e249862f0b1a 0xd042fd868d0af9 0x1a342c645df82ce)) (q (w 0x34c0b385df0c5e 0x54a249c5bd0926 0x16b42bd84d900aa 0x122a249c49306c2) (w 0x122e2d685ed0caa 0x17ec28e81c504fd 0x18342ac827484ff 0x142c23b42758bb2))) (q (q (w 0xc4415485170a3e 0x1b7410281ff061a 0x9d434687310dae 0xccc2c5427584fe) (w 0x14b213ac2750a22 0x15413a85fd0e36 0x122c1b087ab009a 0x274065849301ba)) (q (w 0x50c01d40cb8a5e 0x50e05287e68077 0x154107865f01b2 0x17bc1a842758a5e) (w 0x12341b282a084ff 0x72401d436584fa 0x15c411081510396 0x9d4074403b82ce))))) (q (q (q (q (w 0x32406c42758196 0x5a402a82210dc6 0x11de1a186b28193 0x6be09081af03e1) (w 0xc6c127815f82be 0x122e06e854106c2 0x12a20fec1fd043d 0x14aa1a4c34d0692)) (q (w 0x32631e81c50192 0x124e2be871b0a21 0xc02064c0550192 0xaf403c830304a6) (w 0x9f419481a9091a 0x15423485250302 0x7141b0851d0a5e 0x11b415b869084a7))) (q (q (w 0xade1f1881908e2 0xadc292836504a5 0x14740e2822302c2 0x14bc02a83610a56) (w 0xd9638d85fa84a7 0x1c406245bd80aa 0x11f20f7c13f03de 0xe0422441fd83fa)) (q (w 0x11d40fe447d870a 0x170c19485ce83fb 0x3b40aa45df8466 0xd0c2ef465581de) (w 0x11f432a81fd0b86 0x20c04381ef005e 0xadc23481810352 0x88c0b0816302ca)))) (q (q (q (w 0x15412985bd038a 0x11ec24983610a5e 0x14bc1b080550192 0xbe2978361009a) (w 0x154064c3650a55 0x58c410849282c7 0xbc0f9804d00aa 0x122c2a0852f06c2)) (q (w 0x274065827501ba 0x1d4010811a805f 0x24c0db831b05ce 0x12c10b402183aa) (w 0x10da025c5ad09b2 0xc6c07484550042 0x75404e804b0f96 0xd8a025c52f005e))) (q (q (w 0x7540c780e90082 0xe6c0de843a8083 0xb5c18082370c8e 0x6440db8021041e) (w 0xc6c049864f01d2 0x12c02083610f96 0xbc0ea8675031e 0x10604e85408043)) (q (w 0xb9c1cd82d70601 0x1b4051802d0236 0x193c0c88455036e 0xd843e5831b0126) (w 0x63c01080dd0082 0x6da010c02f03aa 0x6ec0a7402d8eea 0x13a2025c0550446))))))))) (q (q (q (q (q (q (q (q (w 0x1f7427c404d842e 0x139c286406d8c76 0x13ac39881f300da 0x12c0b0816b02ce) (w 0x12e29780550126 0xd84025821701a5 0x154026852f00aa 0x24c036404b8a5e)) (q (w 0x197c0498568809b 0x84017804b041e 0x15a2025c04101d2 0x104049804b0b66) (w 0x7cc39c404b805e 0x1360c8804d0f96 0x1b628e83330bf9 0x12a427281cb0405))) (q (q (w 0xc3418882a907aa 0x207c36b86dd08be 0x81428b851f0a16 0x14431640758e62) (w 0x1774308855d0a5a 0x324026806d00ea 0x1361b087ab00aa 0xd84049824f0ad1)) (q (w 0x104010852f009a 0xbbc02580dd005e 0x1041b0804b01ba 0x1dac05040218a5e) (w 0x1504017c055105a 0x20b42b940418a5e 0x13605580d88097 0x20b4288805180aa)))) (q (q (q (w 0x10406e852f0096 0x12e01080418a82 0x1b606d80790059 0x13440b3804703aa) (w 0x11e010852f0096 0x156c26583050951 0x28405482ab0552 0x16642c885350ac2)) (q (w 0xd2203ac52f00aa 0x1d3c1b683690556 0x37403a8512813b 0x11e0108541008e) (w 0x11641d885190dd1 0x282051c1d50cea 0x15411081f70f72 0xaac3b180d88153))) (q (q (w 0x2841a3834b0112 0x3260fb873b01b6 0x135426484dd09d6 0x32e02a80a902ce) (w 0x147c28580c90a59 0x15406c80ab0a2e 0x32629780cb01ba 0x28a065c05500d9)) (q (w 0x19d4065816b00d2 0x1a6025852f03aa 0x362051c1d50195 0x1a0c292411b8f22) (w 0x6dc40c80ab020e 0x28403c82a701b2 0x754297811b01b6 0x28c0b0816900aa))))) (q (q (q (q (w 0x14bc064806901ba 0x11c02580210a82 0x112c0dd806c808f 0x28e3ac84d080d3) (w 0x28c06e809d0a25 0x16442cc830900aa 0x2762a085a50a6a 0x13a4051c2af0141)) (q (w 0x32418480688193 0x1540f9846f084a 0x1a605483530442 0x2a60f9821b0919) (w 0x72406c80b10ecd 0x2c6171821f0112 0xc2424184eb0152 0x135426484dd09d2))) (q (q (w 0x154034816702ca 0x2741b1854101d2 0x84297804b008e 0x3640ef81508097) (w 0x14aa034c22100aa 0x19b40fa821b05d6 0x13429540a983e6 0x147c28580b08193)) (q (w 0x2c606c80ab0a2e 0x46e1c28381088d 0x2a402a80b10191 0x27402580dd00d2) (w 0x11c01085410a5e 0x12e05184d2808f 0x12c06e804d0a29 0x163c2a0852f00aa)))) (q (q (q (w 0xb2023c021008e 0x54c2b9809303aa 0x1b7401d402d82ce 0x1344157802d0b4a) (w 0xd8429a85990b2e 0xb607480c700aa 0xee0b386310bf9 0x12e0a983b30af9)) (q (w 0x12c034c3b309b5 0x1a8a025c05506c2 0x6dc0cd83010052 0x7543e5864f08aa) (w 0x14bc18d804b0126 0xa44186827e8053 0x17c366836b06da 0xec22d85c3055e))) (q (q (w 0x1a41d981670bf6 0x1541b0802d0052 0x3a406380210a5e 0xf242894029808e) (w 0x1543f9402d8b2e 0x84297802d0077 0xa406e804706c2 0x15431b85ae8053)) (q (w 0x11c1b080290b1e 0xe72010c0210a5e 0x1222014c23d046e 0xa2c196402d87c6) (w 0x312023c33f06d6 0x6ba003c0070012 0x80c402404b8a32 0x2c009866680d3)))))) (q (q (q (q (q (w 0x3c3fb84a0813b 0x28e00580130fa6 0x232054c519050d 0x9a425d408d890e) (w 0x78433e81548163 0xab435040c5825e 0x3261558366818f 0x3a619682790655)) (q (w 0xe5a0a7c10d0729 0xcc23f415384ae 0x2c00984b08067 0x4bc35a4163801e) (w 0x2c00984a682cb 0x1cc20f416b801e 0x1c8c0f5419b883a 0xf1c1e0812707aa))) (q (q (w 0xeba0d7c36f06f6 0xaac087811f096a 0x1cf43bb83910502 0xdc412b87f907be) (w 0x6de15f84a2823f 0xa0413d82ab021e 0xf7c39e877705ea 0x43e12b83090ff2)) (q (w 0xce20dec12f0dd5 0x61c0de41df8ede 0x1540868682837b 0x168c2c486190c42) (w 0x167c23b851283df 0x1cba0fec0df0766 0x1540a881270e9a 0x7f4102c3b902c2)))) (q (q (q (w 0x28210bc52f0042 0x150407180550086 0x2862978021063a 0x1540a881270331) (w 0x54610683b902c2 0x17cc1d2810d0f69 0xd8432785f50afa 0x840a880a103de)) (q (w 0x1daa050c2170a5e 0x546184836d0db6 0x165a0efc05503be 0x77c2a083610fe6) (w 0x81406f80e300aa 0x85c29780210142 0x161425286148143 0x4ac1e341df8b3e))) (q (q (w 0x169400f83ab04fa 0x8bc0c481850b32 0x69c3c181ab0726 0x7e1b8810d0eee) (w 0xdc400f81650ae5 0x16740de8582803f 0x7e0f781df003e 0x165c0b2c08b0ba9)) (q (w 0x61608687830356 0x1541b0810f0a81 0x15fc29885770b16 0x1faa087c1850afa) (w 0x16742c185f302ca 0x7c0f781df021e 0x6ec0eb84c3003f 0x28629780210142))))) (q (q (q (q (w 0xd840d6808b0a81 0x43e2cf85f5030e 0xe9432781cf0a81 0x7f408783710726) (w 0x47c2a04165821a 0x9f42be805506c2 0x4bc1b886ff078e 0x14c42bb85850b1a)) (q (w 0x7bc21e81650ae6 0x7ec06f8522823f 0x186430e818703c2 0x5962ce85830c2a) (w 0x43c1a280df0a49 0x1052087c59f0c4a 0x61c0f383c7064e 0x1dcc2084185825e))) (q (q (w 0x11041a080e9078e 0x169c12c827d037e 0x8bc0c285350b4a 0x4941c0877704ca) (w 0x3a608683710726 0x61c0aa80d503cd 0x10cc2ea40d5825e 0x43c07480d50b2e)) (q (w 0x42402b40d5821a 0xf6c140819d0316 0x109c1e183c70822 0x162c2c6812f06e2) (w 0x15cc2bf85770b0a 0x47c00f81ef01aa 0x20b42f2405782ca 0x95406ac5f506c2)))) (q (q (q (w 0x4263aa873e81d3 0x43e08687b501d1 0x15ec1b085c90af9 0x14441b8839104ae) (w 0x43e08785850b1a 0x17cc1b0882d0bc5 0x185430e85230b92 0x17e2087c10f0b06)) (q (w 0x53c2f483610b92 0x1864310862d0a52 0x4241d2810f0b12 0x1612084c52f01be) (w 0x11dc29640e981d2 0x4c424084a907b2 0xf0403582c101de 0x9f4194832d078e))) (q (q (w 0x10d4117837104b2 0x47e086877701be 0x1a2c2f386770669 0x1f242f683a700aa) (w 0x4c61d285eb0a36 0x81c0aa81890255 0x109c23180550822 0x17f428e87ab0756)) (q (w 0x96409883610bf6 0x8bc1b883810866 0x99408f810d0eee 0xe0406f810d0eee) (w 0x6040f98468823f 0x109c1a7841108c6 0x47c2c5858d0a22 0x3a4087810906e2))))))) (q (q (q (q (q (q (w 0x84050805701be 0x42f1410f8a5e 0x148c2e485f306c2 0x37c074810f0c3a) (w 0x8429780a100ae 0x37c2e4852880af 0x17a418486de821f 0x18b408785f906c2)) (q (w 0x162431586190c42 0x284010810900ae 0x3a606f80e880af 0xdc4086811f0725) (w 0x28402b81d701d2 0x15c38b80210a5e 0x1a6c30b41098042 0x1e9c1e8845f054e))) (q (q (w 0x17cc02a827d0682 0xc241d285e306c2 0x187421386a90892 0x28407481090c36) (w 0x14bc02b81bb03ae 0x22c2f440e98042 0x2943b685f906c2 0x37c294834f0a1e)) (q (w 0x4340d381ab0302 0x186430586210c5a 0x75c00f80e90b12 0x14bc01080570376) (w 0xecc2cf401f8142 0x144a02bc58501aa 0x8406f8477037a 0x28629780570a5e)))) (q (q (q (w 0x37c052c4770a21 0x8429780570142 0x1d603a85408143 0x356289859706c2) (w 0x4641c480ab02c5 0x354097818703ce 0x15c00f837b01be 0x7e29780a10042)) (q (w 0x15406f804d0a21 0x14bc010801f0ae6 0xa8423b87ba803f 0x15412a805784fa) (w 0x7c26180208143 0x37c07180a081ab 0x17b2050c0210a5e 0x136a074c4d90f3e))) (q (q (w 0xd843d581098aaa 0x37c071800101d2 0x7c06a80a10042 0x14a423b8620803f) (w 0x20b42f440a181be 0x14bc05085f906c2 0x7e010801f0b12 0x2862cf87f109c5)) (q (w 0x15e050805500ad 0x1462cf80510a49 0x1d7a01dc03b0b2d 0xec1b0854102a2) (w 0x37c07180a180aa 0xf4429340d583fa 0x43613e805508ee 0x14ba02bc0570141))))) (q (q (q (q (w 0x286010831d01aa 0x15c0eb86c90929 0x28406f80e30086 0x7e00f852f0042) (w 0x197c050c51908d1 0x8400f80d5841a 0x14cc19a80a2803f 0x85411581610a5e)) (q (w 0x19d4297805501be 0x8c2a040a383ae 0x43e1b084ac8047 0x28e010801f0145) (w 0x15a08fc71b0075 0x8406f80e30146 0x43401d40578a5e 0x18dc2d340a380a2))) (q (q (w 0x8c1b080a2821b 0x8402b80df01c6 0x155a011c01f0a5e 0x92412683890576) (w 0x28e28c843880af 0x1f14095c5d50095 0x282097c00101be 0x38c097822700ae)) (q (w 0x286011801f0042 0x3a2097c3030601 0x38c0008043021e 0x8c05080e981be) (w 0x2a200fc021003e 0x144a011c1050026 0x1d629780c500ea 0x584036c06d0a5d)))) (q (q (q (w 0x840e880748143 0x14bc02a81f300a2 0x14600f802101be 0x1441b0824f0045) (w 0x8400f81d101be 0x144050822a80a3 0x7c01081d100aa 0x8ac06f82150a5e)) (q (w 0x146010801f03a2 0x584297805500d9 0x8400f81d100a2 0x35402b802280a3) (w 0x8400f81d101c6 0x38c0bf405780a2 0x8400f81d10772 0x15c074805700a2))) (q (q (w 0x4f200fc02100a2 0xe2c09040518716 0xf8c3e9813c80af 0x14bc071802e80db) (w 0x1eea017c0210a82 0x1eac02a836b023e 0x1b4297802f06c2 0x8400f80df01c6)) (q (w 0xec3f987a4805f 0x37c020836106d6 0xbc021852f00aa 0x12a017c02101c6) (w 0x1f04025403b8f8a 0x1f0409040418fa6 0x82025c7d30ee2 0xdc2a0406d81be)))))) (q (q (q (q (q (w 0x1b4261804106c2 0xbe0178021003e 0xde3e980510a31 0xdc0da80790f29) (w 0x8400f802f03a2 0xf340f486e8806f 0xe241c583610de2 0x1f4c08280410492)) (q (w 0xb8c24740518046 0x6d4389866500f2 0x150432f800080db 0x1041b0806d0a32) (w 0xdc0c780df00a2 0x8401781d1003e 0x7e02d85e68003 0x8627e83b309e5))) (q (q (w 0x4c007800b0a89 0xde304816a805f 0x42a0811109dd 0x1af416a40518292) (w 0x12fc23b854480b7 0x4c007800b0096 0x1441b0824f02c6 0x84439a846e80a3)) (q (w 0x141c08885ea80db 0x52400084fb00da 0x16a036c36306a6 0x17c4017405b8422) (w 0x84424687c6805f 0x28618a85a480eb 0x1d43d180210766 0x74c036836100b6)))) (q (q (q (w 0x1440a480010376 0x13a418a84c48043 0x16e1b4836b055e 0x1b611581610195) (w 0x14ec02882110042 0x14626f809c8043 0xda415780e101a5 0x131203ac31f06da)) (q (w 0xc54317409d81c2 0x38402d40a98a12 0x1d40548341018b 0x32e0e981490002) (w 0x13ca069c31f0fc1 0xf8423240a18142 0x9f41c282df0252 0x79413382ad0462))) (q (q (w 0xdac26080471026 0x2a405080b903f6 0x1eac0a480010f42 0x74c06580d3063e) (w 0x32e07084da8143 0x1d6406583611021 0x356088850881a7 0xdb415781110139)) (q (w 0x52400080a101a6 0x13ec1b087a2813b 0xd8440685ec81a7 0x43e1b480e98f56) (w 0x13b208fc0810d71 0x406a834f0222 0x43c1b480d58292 0x405080d3013a))))) (q (q (q (q (w 0x1ee204ec1d30292 0x2861b683690682 0x284054834100b5 0x136c1b084d88143) (w 0x27403640a9855e 0x43e3718608813b 0xdb40e984cd0151 0x4a60bd80368153)) (q (w 0x2a407080d501d1 0x52400080d306d2 0x2a603681d3013a 0x1d61b480750869) (w 0x1b8c28281290075 0x28403a80e1086a 0x52400080a9063e 0xee03681d3013a))) (q (q (w 0x13bc1b081110a81 0x19d4011406d805e 0x15431b806c80eb 0x1b60a48001092e) (w 0x14843c0834f0d9d 0x82c011855f09de 0xec0a4800100da 0x1f343c383ec8077)) (q (w 0x157c27787d30f8e 0xec0dd81d300da 0x17da01dc1490002 0xab4282406d8dc6) (w 0x14ea04ec36906d6 0x16e2010c0210076 0x1e0428c403b8dc6 0x2a628c86688143)))) (q (q (q (w 0xcaa06ac33b0139 0x4342fe40e98172 0x4a614b8358821b 0x1822098c4af0c4d) (w 0x864010413d895e 0x41400587d48043 0xe9c226414f801e 0x144c056859682a3)) (q (w 0x58e213878882ab 0x16920b2c56f0bed 0x1f14339416b88a6 0x6161c183e082ff) (w 0xf7a0c5c3bf035d 0x91c125418f855e 0x6b600185be833b 0x3c00980f504bd))) (q (q (w 0x165207ac1050016 0x140c641058612 0x636010852e800b 0x13aa0d7c4270f15) (w 0x13429641b58092 0x146420f41bd8b4e 0x150418487c6839f 0x41608285a483bf)) (q (w 0x13a20f3c1f9072d 0x55c0f541ef8092 0x6ce28c81578366 0x17020fcc2ed0841) (w 0x37427041fb8126 0x816166842083fb 0x36408180190065 0x7940e481cb0282)))))))) (q (q (q (q (q (q (q (w 0x7d406b8757043e 0x78c03c86328067 0x7d4081c0d7043e 0x72606e84da8283) (w 0x1a1a0e5c70709a1 0x8cc0a24207869e 0x6de16281b6828b 0x81210ac1810f61)) (q (w 0xe2c20042058862 0x76422a42178712 0x3e607c85748433 0x131a0b2c1650be9) (w 0x1fc27f421b8092 0x1d7427a42278b02 0x674094424b8b76 0x94e34785f6833b))) (q (q (w 0x1efa12ac0490c91 0x91c1ac4259870e 0x1d9425d4247848a 0xdac16f82a90556) (w 0x1ac2132c8130dae 0x9e631b82758536 0x87a13dc33b0dba 0xa5c29e427f896e)) (q (w 0x1cc413f85fa8503 0xcec13d85af03ee 0x19e42178128850f 0xa2e14c83ba8253) (w 0x1f4c1e542b7852e 0x1bc13042bf8532 0x38408440098012 0x9ec1ae833b0213)))) (q (q (q (w 0x9d40864261850e 0xcec2fe81dd06d6 0x240cb410d84c2 0xfe421f83f28013) (w 0x17ec2fa82ad0dfa 0xb440cb42618bee 0x1be03781b0832f 0x10720d8c7ff0d49)) (q (w 0x107a13ac4510732 0x65e38a841d032e 0x187a086c6f90219 0x9f4357425384a6) (w 0x188c367850284f7 0x1e8c1b442878652 0xe1c1c481188583 0x1e8c15781c88233))) (q (q (w 0x1fca0e4c36906d6 0x2e4196836b0536 0x5e40ae429b8676 0xb2412d86d0858b) (w 0x3a412982bd042e 0x4341b582a7055a 0x1b4212dc33b0536 0x1074164846704da)) (q (w 0x3a412982bd042e 0x1dc1b582a7055a 0xa6c086833b04b6 0x159c17e839c84a7) (w 0x78a12dc3870712 0x7d401980d700ca 0x170c019c51d0a6e 0x7242fd85430bde))))) (q (q (q (q (w 0x72619d82530b5e 0xd6a129c3e304e5 0x1c241ba82990e4a 0x916122875084e7) (w 0x150c2fd80330b5d 0x5fa019c5c30bde 0xca0bfc3e302f2 0x1d0407440338536)) (q (w 0xdaa074c56300f2 0x94a13cc33b04f2 0xab426d85f702f2 0xb041b58001055e) (w 0xd5412c825104f2 0x43419d803306ae 0x75407340338392 0xbfc03786508393))) (q (q (w 0xb94109877e80df 0x66e0cd83990602 0x66a109c2750601 0x1bc21684510392) (w 0x73a037c1dd092a 0x1ffc037819b80ee 0xed40cd406f885a 0x11443ff806f0592)) (q (w 0x1be0868033085a 0x914139802d0361 0x1b20cdc42d0ffe 0xb241db826f01d2) (w 0x1ffc228806f0336 0x43419d8033085a 0x1fc07184fc8067 0x14dc2aa80d709b6)))) (q (q (q (w 0xcc19d829b0afa 0x38406f805a80df 0x16e019806f0676 0x1be1f187d307b9) (w 0x81206ac0df01a9 0x5dc140835b0a32 0x3a6086818d049e 0x66e04981d10fbd)) (q (w 0x3a4127833b013a 0x3a6086803300b6 0x16c0e4c3fb0319 0xd5c037405b8066) (w 0xcc06a80e880df 0x1f4c0cb405b80b6 0x774019805b085a 0xce19d86e5021a))) (q (q (w 0x16e1228273056d 0x16a06ac09f0445 0xd62074c27106ae 0x1742086c2410486) (w 0x43423383cb0eda 0x8e42e2841d0172 0xcec019823d0476 0x16dc35985148067)) (q (w 0xca421285cc832f 0x1c020e7c27d07f2 0x146408540ad815a 0x134413e870683bb) (w 0x67410b81dd0b3e 0x1f140ee816a833b 0xcec0ce80dd02f2 0x85e325849a83bb)))))) (q (q (q (q (q (w 0x7761ae803303b9 0x85a094c7ff0251 0x7742f885970016 0x4a406680d10066) (w 0x407541dd86ba 0x3560b080d481d7 0xa0412882e503f1 0x464125851901aa)) (q (w 0x3740b5874701ba 0x344019833b01d6 0xd740948247019a 0x15c426d40eb83ba) (w 0x15f416081c501ba 0x165c2d785fb0e8e 0x4a40ee852f01d6 0x33406880330676))) (q (q (w 0x3ae2af86f906ba 0xaa411f80b30ed9 0xdac194830d0622 0x138c27484dd0dae) (w 0xf61f282f1007a 0x1bda08cc6430cf5 0x9f419482a5057a 0x776186823e8253)) (q (w 0x45e08b809509f1 0x1d1c01f80bd01ed 0x91c14541f98c76 0xd7c1ac824d052e) (w 0x1df211fc0eb00ee 0x2c009800f00b2 0xd64126828102f2 0x166075807706be)))) (q (q (q (w 0x612123c033092d 0x684132830f028e 0x99c31286030a06 0xda41b585df0652) (w 0x61628c8422828f 0xfbc2048147057a 0xcd42ba414780ee 0x5840a380550b6a)) (q (w 0x10f419d8001080a 0xa6414b8289049a 0x1dc1af823f06b2 0x51e02c852f01d6) (w 0x1afc3a5844f07d5 0xd641268297028e 0xd7c11f8059048e 0x16601780eb00ee))) (q (q (w 0x3ae01980e10339 0xabc03c812909c5 0xda41b582e30606 0x164075835c828f) (w 0xd7419d80590212 0x3ae05e80fa80b3 0x1a82051c25b0145 0x1abc1b984b302da)) (q (w 0x9f42b782ad03fe 0x16642d3858f0b42 0x3ee1c785350b3e 0x42612e81150745) (w 0x190c05e80f703d5 0x3de3258217017b 0x42407b80cf0a7d 0x1f4c1af8359049a))))) (q (q (q (q (w 0xcc204833b01f6 0x168207dc35d00b2 0x4262cf85a704f6 0x84a075c0bf01d5) (w 0x25c20d84170dca 0x7e4075819503da 0x115420b810a81d7 0xdbc084811703b2)) (q (w 0x3ac37280010066 0x3ec1b781090002 0xcc02c835d0146 0x3461ae80d10676) (w 0x168429783d70239 0x3ae2cf85a70b1e 0x2f608c80bf0179 0xc0420c80cd0cf5))) (q (q (w 0x45c1d18219004e 0x2f2013c0eb04ba 0x3c0138119019e 0x1be4075824d0002) (w 0x3ec068835f06b2 0x1641ae80330146 0x4541f383a0804f 0x592051c0f704ba)) (q (w 0x17d41eb80a303e6 0x4742b540a38bee 0x17d42fb83d70146 0x9c2fe85970b5e) (w 0x1641ae80330676 0x28e13085fc804f 0x167c13e80e10395 0x2fe06687e6817b)))) (q (q (q (w 0x1b405e820b04b6 0xd74019833b004e 0x37401e402780b2 0xaf419d8409050e) (w 0x1dc1af835d0e06 0x16419d80a3004e 0x167c19d81ce807b 0x187a051c5a70b42)) (q (w 0x7cc0a140bd8e0a 0x73c2dc827f0d76 0x18a205ec0bd04fa 0x1b9405e40cd8dc6) (w 0xd7c1ac824d019a 0xf401980a300ee 0x2f619d8059004e 0x93405e820b017d))) (q (q (w 0xd7401980a306b2 0x9c03b835f00b2 0xfcc1d481a08147 0xf5c2f785c30dfa) (w 0xcec1ac8289055a 0x17f421e835f0812 0x17cc02c85f70bea 0x9c03b803d0146)) (q (w 0xf60b0868c804f 0x1660d48501034d 0x164278876106d1 0x3e434c4059813e) (w 0x16602c85b50aea 0xafa051c6e30b41 0x1f4c1af40bd8526 0x9e01380bd06b2))))))) (q (q (q (q (q (q (w 0xdac1b482a903b9 0xca4064876d00d6 0x166419d82f10b4a 0x1dc24840bd8b3e) (w 0x1bcc05140bf8b3e 0x2fc216833b0df2 0x102419d80bd085a 0x2f60198597004e)) (q (w 0x166c19d805b0145 0x2202dc033004e 0xd6c172820505d2 0x9c122827300b6) (w 0x175c1294009817a 0x2fe1e4852e80b7 0xcec004806f0145 0x2605e8033004e))) (q (q (w 0x24037c7d305a5 0x188a004c027017a 0x2052064c52b0d66 0x11c133830d0106) (w 0x3361b5836901ae 0x4ca01ec03d0501 0x8040a6801d0062 0x191409486b50eda)) (q (w 0x6a403c8067043e 0x1fb40e283290d1a 0x814174836f0302 0x177c01e835b06be) (w 0xaac0ee401d8676 0xdac1b480b30552 0x147c2928329019a 0x102419d82f1003a)))) (q (q (q (w 0xcc0cb833b0192 0x7601780270676 0xdac15686b30a4d 0xf4371861e807b) (w 0x7619d801d00da 0x742c280a50af9 0xf619884f4803b 0x7600e80410011)) (q (w 0x83c32f800b01ed 0x1540a384da8083 0x88c0b081670572 0x14bc000809d013e) (w 0x104013406d8082 0x140a04fc009003a 0x85402c40a58662 0xcc427e40598652))) (q (q (w 0x29603b80a500b2 0x2942be80590b09 0x1dc04f852f0002 0x197c164833b00da) (w 0x9c00e8009041e 0x4dc28c81ea80db 0x3541294077841e 0x1b403b8001013a)) (q (w 0x83c32f82c90676 0x1b6013801d0012 0x402c871d0139 0x9f4020818b0a5e) (w 0xea020c20f0b6e 0xf201dc3cf07c6 0xa1401d852f0002 0x16bc2ba80410276))))) (q (q (q (q (w 0xcec32f82c900da 0x2400e820f06ae 0xbc4095401d804e 0x74106865f0077) (w 0x31201ec0270012 0x37c00e803d0676 0x57a00ec01d007a 0x2412780e70636)) (q (w 0x25a01ec027003a 0x6c41728213000e 0x1cbc03882450efe 0xc6424a81d70242) (w 0x8343db865f0532 0x10b4004803d063a 0xfa2003c027003a 0x197c18c8451076e))) (q (q (w 0xd5c037842d041e 0x1bd4107865f0592 0x74003835706aa 0x18ea003c0270012) (w 0xea004c747007e 0x2f400ec027049e 0x243d4813e8077 0xec10781f90c76)) (q (w 0x1c01380bd0322 0x144c0bf80be8013 0x9cc2aa84d10146 0x165c00480270676) (w 0x106c180403b8066 0x73427980930f96 0x3a413683dd0376 0x1c01383e300b6)))) (q (q (q (w 0x28c01985a50b36 0x163c01d83570592 0x9c019833b0b36 0x2542b4403b8012) (w 0xd5c107825903f2 0x9c004803b003a 0x66c0b54009800e 0xcc00380090b36)) (q (w 0x42c00e40098676 0x2600380090322 0x2412387d30f19 0x4ba003c027000e) (w 0x16ac0d4844b00f2 0x543538579046e 0x108c0c0800d0022 0x8f411d841d084a))) (q (q (w 0x38400b40098bb6 0x174200bc27d0e0e 0x241ad80170796 0x43420e8467085a) (w 0x8e412085c50b26 0x8ec1218011002a 0xcc003823d001a 0x260ad852e800f)) (q (w 0x360ac802502b5 0x4618783130951 0x56154833f06d5 0x7aa00bc0290de1) (w 0x6cc115401d841e 0x9e13e83c4804b 0x19c16c80350945 0x6402380af0d62)))))) (q (q (q (q (w 0x99c05580d701b2 0x12a200cc36b06d2 0x1192014c305060e 0xf042e7403383ee) (w 0x10aa01ac231046a 0x7dc019846105c2 0xf604881fa8077 0x1eba01fc4810051)) (q (w 0x1462020c67503aa 0x1802023c20d0cbe 0x1441de82b50c6a 0x5d401b83870c1e) (w 0x584010852f004a 0x5dc0c640258456 0x1fb2012c22b004a 0xef414a8601035e))) (q (q (w 0x157c1f687d30142 0x6340c881810a32 0x11c01281e90392 0x16609b83cc804b) (w 0x1f1c3e8868109dd 0x64401281bb03a2 0x74c0504025808e 0x1d2012c025087a)) (q (w 0x81c290404783a6 0x1afc1f681f30416 0xe2c3db8613070e 0x8aa02dc60f071a) (w 0x842b6805b02ae 0x16e02380250046 0x1822033c1770f89 0x1934300806702a2)))) (q (q (q (w 0x13fc01083150a5e 0x11c1c383890c1e 0x8602d81d10376 0x1e6c090822503d5) (w 0x9402d8021031a 0x961b080068043 0x13ec01181bb0e69 0xddc01181d1004a)) (q (w 0x9632f846d08e2 0x16e3cd82250045 0xcec03386fd0c11 0xd840ef805b0ca6) (w 0x94108805b049e 0x14431f84ee804b 0x5dc0ba81d1006e 0x941c5879b0046))) (q (w 0x47c28340258f8e 0x38c2fd83610bd6 0x16e1a7855509d2 0x37c27480d30eb1) (w 0x16e02d852b01c2 0xd04070855509d1 0x18bc01085a500b6 0x6d804a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,1338782651207984607975840436797446),(3,133605495619799),(4,96768432914478),(5,1867911),(6,1035927981665935530),(7,1867915),(8,15052993573043099418649),(9,1867923),(10,745549),(11,1044962122311319752),(12,30226540101139145859285021),(14,1139513522008703133),(15,1117024663345430617),(16,12953542839),(17,15302328503),(18,1139547058120089775),(19,59380809293866),(20,15052993573043837698114),(22,139104396075236),(23,1785946),(25,563009333223759931),(26,15704358979),(27,1966192),(29,921065172587917929112461074484),(30,824242854582894678),(31,2028461339989100619057313886584838),(32,136904567341239),(33,16107307089),(35,16711688375),(37,15772369034),(38,3959660558),(40,1179664),(43,1941675),(44,1062978719843836079),(45,9150454324015550644283),(51,132506520658095),(52,2535548816574497813508442351271970),(54,9150454355905079386232),(57,116010960470195),(70,118477903405421912725274630),(84,1139547611231715554),(86,50031470288921),(88,2434178864865653283477311055216692),(93,5839126545),(99,68727060914224),(101,981890832175677456),(122,127008895680726),(129,824194469963718682),(130,1117010367815032890),(135,16108003420),(136,5838856217),(141,8121000024),(144,1867947),(149,125356876202070),(150,145657470096019569166547312004427082432546),(152,136355548954712),(158,16108003416),(160,824194469896364058),(162,307039356319764441215623823388),(167,1867943),(169,56631426211878),(170,981886983817609243),(177,4612231017211802509372),(182,123616834470152191827386402),(184,7583907910),(193,562982392705753130),(194,133605965447378),(198,12953510062),(199,56630687440910),(204,1089974476467519658),(214,14361845782),(218,138548129792015),(219,19109680895795185690677187267669344262),(222,1135009371148746766),(239,16644751449),(240,481918149437308975),(243,6752183927553227538483),(247,136349106503695),(254,1035914236226486288),(257,123617277192009961460531234),(260,981868841137815580),(269,85771570872335),(270,562985691509096496),(275,125906296438807),(278,80273610948675),(298,3691192337),(303,1040455773099180166),(315,111608014364759),(344,18777373889420711876228171802628988962),(353,15369650290),(354,1085463728604979342),(357,12470512453668838203410),(359,1099011914909573335),(369,385046),(395,2535581007851665260734022372622370),(407,116005658124347),(408,3691372569),(424,2515266406971510306941989988876316),(444,16242229475),(445,16242262243),(470,544999334170198057),(473,6107389999),(502,1982578),(509,16174817455),(518,9597173830),(570,14351864145614343323654),(572,14499438098204019736582),(576,15089733908562725388294),(587,1523770),(590,1121496924475826326),(591,544999334170386488),(596,15052993570294320398402),(597,3187027),(599,925784),(604,1116972981198831736),(609,16980123835),(619,409875400350056518),(631,1245208),(652,1867955),(663,1425454),(665,1490998),(667,119857236893723),(669,1572928),(672,1753174),(678,68723436568605),(680,56630755123282),(685,15089828501748159987722),(687,2064508),(689,6107389974),(691,16309330130),(692,15302320278),(752,14315123807345938333762),(792,68723839295536),(796,828762948495417479),(798,62126769504303),(800,8120885328),(804,3691192334),(806,1044962122311065775),(807,1121523864993988761),(809,16980418780),(811,1040432131183337622),(812,1117010367546597430),(813,1121530462063755417),(814,12507189738243388162054),(815,16980418748),(817,16309330098),(821,1040432130981970062),(824,15503745190),(836,463924642386993199),(838,66524816007216),(841,139102985822269),(842,517967838720778295),(848,563012083009585200),(853,68725584314442),(858,58830449500202),(859,213009),(860,3959660566),(864,62129655570505),(865,7584186472),(866,180241),(869,5838921754),(870,991305),(871,8120926233),(873,56630755123222),(875,8389353560),(877,5838921742),(878,8389353552),(881,925788),(893,1810545),(894,7584055384),(898,8389533787),(901,869297544366366874),(902,6973711533054328791094),(903,562985691509047338),(904,1121528814205984976),(911,15089733908562725429258),(912,132505110683753),(915,6241755206),(916,123615616849935886723506194),(917,102158438020457321854566470),(918,15302254734),(923,8389263389),(929,68727060914280),(935,15089828501748160110606),(937,1884262),(956,8966135548799832473746),(957,1040432681274695830),(958,7158124910807975280774),(960,15369437304),(961,517946396499173414),(962,1121528813870399654),(964,563013732679901244),(967,131953609867318),(972,56630687907854),(973,15302262959),(988,138548129792081),(989,85771571306524),(990,96768767614991),(993,15772459226),(994,16175112368),(999,1135043461781430389),(1001,227),(1004,123615100178949695544115210),(1009,563012080190840879),(1014,1917034),(1018,4966629423),(1022,62126769537071),(1023,16711983320),(1025,19940793260981850140194676532354359330),(1026,15053106169082238533698),(1027,1135039063265132587),(1028,1040432681274515591),(1031,96768768655375),(1046,5838921775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15642ec860d0031 0x16c036852b0682 0x842d280250c5e 0x16e36784ee8043) (w 0x7440118067021d 0x842af834100b6 0x8a010c52f004a 0xba012c1d30082)) (q (w 0x5241b080470042 0x8c114879a8043 0x104033813c8083 0x84012802103be) (w 0x8cc0db4021831a 0x1060b0880e804b 0xe2c305800708d5 0x1f0c0074007871a))) (q (q (w 0x12e1b080478096 0x16e27e807f0af9 0x1aac15e85670309 0x1fb42af802f04fa) (w 0x1de2033c3610096 0x4c0178497065e 0xd8420480070fda 0x76c011401380ce)) (q (w 0xf40dc406d8042 0x53c28c800f00da 0x1024033800705e2 0x1c054801306c2) (w 0x3e1b0840900ce 0x3a009c3430031 0x74095400f8096 0x1c00785190242)))) (q (q (q (w 0xd8420482f100ce 0x15c1e940078fa6 0x22c2c1400f8796 0x7615685b88033) (w 0xbdc17a82570031 0x12e1358804807b 0x2202bc53702a9 0x16ba004c04500aa)) (q (w 0xfda02ac4fd0386 0x40c2dd406782d2 0x842dd81f50042 0x1b629585a50156) (w 0x15041b080130bf5 0x1764036858b0d96 0x1694055860d0ab2 0x156c01440138a56))) (q (q (w 0x1be18482f480db 0x1c62f186410c35 0x18c41b583f10065 0x1de3f1852e80eb) (w 0x2561a3830d0df9 0x25e0a787d30f09 0x153a04ec2a70e41 0x27e07780f30d6a)) (q (w 0x5b420584bd0075 0xf5c0c183c30e1e 0xfd201dc1f70f12 0x1c3c01d840b0162) (w 0x1e2417081830786 0xf5c019828f03ee 0xec134812c8077 0x1a841fa81c1051e))))) (q (q (q (q (w 0x7dc3c482e1043a 0x1c2a019c3d70066 0xaac254403b8182 0x441b4836d067a) (w 0xa7417c4011802a 0x204050c36d01b6 0x1e240cf821e8103 0x32051c16d0406)) (q (w 0x8429d40a587fa 0xcf419f85e08153 0x2c602484ce815f 0x2f611782310fe9) (w 0xfb205fc42307d9 0x183c28c4007800e 0x10241bd40c183e2 0x3260c983ec818b))) (q (q (w 0xfb2066c40906f1 0x10243e740cf859e 0x34e204819881a3 0x115a06ac66307d9) (w 0x9c2c240e78606 0x3a615982b0804f 0x5a034c12500d1 0x31200bc2490712)) (q (w 0x19c43be825f0272 0x5e1c38016818b 0x5e00b87d301e9 0xaea030c06102f9) (w 0x10043e2806102f2 0xe2c1c4824d0492 0x35403982c280c3 0x3ae110853a80e7)))) (q (q (q (w 0x18430486fb0ca5 0x14bc0b480ea81df 0x157c1a0807481d7 0x18242cd853b01de) (w 0xd842f840f580c2 0x1b0440240f581ea 0x15241be83d70146 0x182429d816f0b8e)) (q (w 0x9dc00740f780c2 0x1d431880f70c0a 0x18242cd853b070e 0x3e077855f00c2) (w 0x1d63a980f50a82 0x157c03080770c11 0x1de2cd853b01de 0x14ec07ac8070e1d))) (q (q (w 0x3bc2af859b00c2 0x19342c08187070e 0x166c1c4838700ee 0x39c1b6407780ea) (w 0xcc0d380e90376 0xe7c2c08107030e 0xdf41c683870c9a 0x1d42e385490712)) (q (w 0x10a41a381630c1e 0x1dc30286e30f12 0x18242cd853b03ee 0x3ac077855f00c2) (w 0x157c0fb80610c12 0xce2cd853b01de 0x14bc326800f0ea5 0x3542a0818103c2)))))) (q (q (q (q (q (w 0xd042f880cf00e6 0xe241c683870dc6 0x157c0fb80610c12 0xcc2cd853b01de) (w 0x3540c080f4801f 0xe1c019800f0c0a 0x14ec077855f00c2 0x28c025400f8b36)) (q (w 0x12bc371874302de 0x171c2a4837d018e 0xce03086090a76 0x157a025c061021d) (w 0x16430280ef0066 0x3e007838b070e 0x19c1fa82b300d1 0x171c2a4837d08ba))) (q (q (w 0x14ec31e87fd02d2 0x184304800f0a5e 0x11cc30940338096 0x7cc025833b0066) (w 0xe34007852f0ffa 0x184304853b0716 0x78c0558520801f 0x197c0c381f30422)) (q (w 0x130c2cd858100e6 0x157a019c00f0042 0x3a025c0330e0a 0x71c3c0406181be) (w 0x13fc11381a90376 0x148401d818100c2 0x12c2f886e3069e 0x157c00780210b02)))) (q (q (q (w 0x4f201dc6090066 0x1b0a025c7ff0606 0x15240df8445062e 0x157c04a85810b8e) (w 0x1cc01980d1075a 0xab400780210076 0x183c09e83110c12 0x41c1cf40618096)) (q (w 0x18424f87830c02 0x1cc025860f01a2 0xe1c304803b0b36 0x3c01085810712) (w 0x5ec15d40338066 0x93412484010f8a 0x3c019838b0712 0x1462005c00b001f))) (q (q (w 0x3c3cd4033801e 0x12e00785688077 0x482016c00f0059 0x3c0114061801e) (w 0x19e007872c8047 0x25a034c00f029d 0x1974165400f801e 0x1b4c17d82d900d6)) (q (w 0x35c018805304ae 0xb84401403181b6 0x1e24371821f0442 0x2f41fd856480d7) (w 0x49c206815a80e7 0x8d4118822f078e 0x1a3438885d880eb 0xd403bc2a707aa))))) (q (q (q (q (w 0xefc118822f053e 0x1d40b080730b52 0xd40a5807680eb 0x8bc1e382a5053e) (w 0x16a41df82350462 0xd603980750a5e 0x11a039c1790075 0xd601a85cf063e)) (q (w 0xe2df808b0005 0xd601a85c306c2 0x1d611982350d29 0x1d4001c0070005) (w 0x5dc11185a880ef 0x164052840702c2 0x68c03b8591026e 0x1de01a8003019a))) (q (q (w 0x4dc02c83ff0019 0x3340d180750b22 0xe03b80350006 0xc006c6890ac9) (w 0xd42e58235045e 0xe9432781ac8007 0x13dc1cb8391034a 0x8bc0e281c30bb2)) (q (w 0x6ec01a85cb046a 0xe5c3de82a480b3 0x1d611a8231045e 0x172c02c85a902ee) (w 0x8bc0068003006a 0xe01a85cb046a 0xe4414f809d0781 0x1de11a8231045e)))) (q (q (q (w 0x100c0b080590445 0xf541178391074a 0xc2e782350782 0x16611880350b96) (w 0x100c02c81770b51 0xe441e083a507aa 0x173c11a8231045e 0x3401a85cb0006)) (q (w 0x8d411780350b96 0x8c411784d68007 0x8bc0b8400d8466 0x2f42b240358462) (w 0x8cc117806e80b3 0xd601a85d280df 0x1f4c1e940038006 0x44427b406180c2))) (q (q (w 0x8b204ac5650002 0x75424e86390192 0x6b4185807909ee 0x8bc030828305ea) (w 0xc2bb80950466 0x172a04ac0070b7e 0x1c01a8077002e 0x16fa00bc0950b9e)) (q (w 0x176201ac00700de 0x16fa00bc035002e 0x1c00b85c3001a 0x8cc11a8414801b) (w 0x5e426a400d801a 0x172c06d80750092 0x5c0b885d2802f 0x3200bc231045e))))))) (q (q (q (q (q (q (w 0x8bc00b807903ce 0x172c0018577046a 0x10406d400d80b2 0xb1426a40178446) (w 0x5c415780450ba6 0x8c4117829f054a 0x159400185770226 0x362001c00d017a)) (q (w 0x1f62006c04f016e 0x1c7a01ac00300f6 0xd406b80db0166 0x16c427a8011001a) (w 0x19a020c0030a72 0x1c1b14059808a 0x3cc0a9854a80df 0xc43a9407581da))) (q (q (w 0x14cc00180750116 0x4a003c0070a82 0x1de1b085410c82 0x133c010814109a5) (w 0xabc26880ab0d96 0xd842a080770f76 0x6d41a7821a80ef 0x1e424e80b0812b)) (q (w 0x1ae402681810d96 0x1ee4268854d0156 0xdb204bc7bb055e 0x142c06c80b500da) (w 0xd3c1a5851f0a26 0x25c1b58095037a 0xc03b83610a82 0x48c242802a80db)))) (q (q (q (w 0x22402f805d08f2 0x1b141488063016a 0x131c1a880490d6e 0xc7c28f85130a16) (w 0xdac036845b0132 0x15041b68305060e 0xfa015c00306c2 0x21402784c909ba)) (q (w 0x1ae402686b70112 0x1d3a01fc0030156 0x134429a80290092 0xd34001803f0b32) (w 0x15041b6836b0056 0xabc028402b86c2 0xae072802b007f 0x1760fa80ab0205))) (q (q (w 0x58409380090099 0x7d4055822103ca 0x13602c86da8013 0xea015c0e30055) (w 0x16406d405f82ea 0x22c416852f00c7 0x1de001848080db 0x178204ac00306a1)) (q (w 0xc25440978006 0x28e0018474813b 0x1ca2052c00308f1 0xc01440ab8006) (w 0x4600180108053 0x2ba002c0030009 0xc01840af8006 0xc1c18280948007))))) (q (q (q (q (w 0xc61b5836d0e4e 0xa605587270051 0x15fc055c0770021 0xcc403e807b0a62) (w 0x1da03dc00d05c6 0x36c06b80530166 0x14c42bf8011006a 0x132405540b1801a)) (q (w 0x2cc07080b589ba 0x70c06b80530082 0x2c403f82550c92 0x15205bc099001a) (w 0x16c2be86c50196 0x136a05bc099016e 0x1b1402a852f00be 0x26402d857d05c6))) (q (q (w 0x142c05980aa80ab 0x2b406b80530a3e 0x34058807f0c92 0x10202ac0b700aa) (w 0x57400b80b502ea 0x11402981070312 0x95432481ab0352 0x1ec058852f00fe)) (q (w 0x16ba02fc099001a 0x41c0ae801702ea 0x6ac297804509b6 0x15f417180db0d8a) (w 0x26402a805f00b6 0xa84146836a80ab 0xd84017405b8552 0x14c05980a2805f)))) (q (q (q (w 0x3401a80db01ae 0xd4023809e806b 0xc3c00a8011012e 0x14c002405f8626) (w 0x1ee00680db0ac6 0x2e41d986b702e5 0x28c00282230932 0xb1c03d807d0136)) (q (w 0x151c3618411081e 0xe0c07f80fd0202 0x17c1c2838106fe 0xe42002c00d0346) (w 0xc8c2ff80d9053a 0x181c207860d001e 0xe141c0837f0236 0x1574016855280bf))) (q (q (w 0x4404b8035013e 0xdb419e82ab00be 0x1436b8369095e 0x8401780150082) (w 0x2641b0806f00aa 0x12a008c4ef000b 0xcc32b40158126 0x4600a8010805b)) (q (w 0x6c13180a3015d 0x2cc192829f0542 0xd341044015801a 0x82200dc2dd012e) (w 0x136c00d80a3014e 0x13bc024804f00a6 0x1da00dc361000a 0x21c041809d0072)))))) (q (q (q (q (q (w 0x6c06d805b0542 0xdac1b6801505ba 0x98c02c82a28037 0x1427780010036) (w 0x19c000401b86da 0x364022800509de 0xf54013401b8036 0x34c2388127026e)) (q (w 0x232013c33b0e1a 0x1a4c209402f814a 0xbc03282c703c6 0x36402980270ae6) (w 0x3400a858d01ae 0x400d857d0dba 0x1bc002801109de 0xcec1b682f106c2))) (q (q (w 0x196c2ac400d86d6 0x10440dd8443084a 0x3b40798531034e 0x561b0806f01e2) (w 0xc841e080470c05 0xdfc1c185ef081e 0xdb400a800d070a 0x1400884ef06d6)) (q (w 0x142006c36100de 0x401b803b02f2 0x1427782ad055e 0x361b18005801a) (w 0x13bc002830b0a81 0x56001861a8023 0x20400dc0050a81 0x12ac04b40118022)))) (q (q (q (w 0x1c9c1a382ab0e56 0x13ba013c36906da 0xe43cc40118022 0x1544012804f01b2) (w 0xdb404487270556 0x9612b86d306d2 0x20243bd808f0189 0x5c02281bb0cd6)) (q (w 0x44c008800501b6 0x5c03c802c802f 0x5e00880010152 0x6c00b804d0cb1) (w 0xb60088001000a 0x284017c08b0a65 0xb600d802d002e 0x161c15680290dc5))) (q (q (w 0x2142bf8531001e 0x150403182f30116 0xb400b8001000a 0x2842a040298022) (w 0x1e3a01ac029000a 0xb401a808b001e 0xa400280170a82 0x5e18480a0801f)) (q (w 0x17415781fd0a45 0x142da859d00e2 0x63c27440298022 0x4400980dd03de) (w 0x92009c0050a82 0x1d400983090236 0x3c01480050a82 0x138415780ba801f))))) (q (q (q (q (w 0x167402e852301ba 0x142a080110b6a 0x8e0ea80228027 0x302007c011001e) (w 0x8c25c81350186 0x24405083630612 0x40258079011e 0x6e00d80050022)) (q (w 0xbc031400f801e 0x400285410047 0x14ca007c00f0022 0x1504365800f0042) (w 0x1442012c057000a 0xac008402981be 0x1a412f402b801e 0x92005c0050016))) (q (q (w 0x96008800f01be 0x3c01280df0055 0xfec00040258022 0xa2015c00f0022) (w 0x38c0218737009a 0x94261855f0056 0x842a080110002 0x1aa007c005001e)) (q (w 0x1f4c005402583ee 0x18419b80be8017 0x3400787d30066 0x190436284e88053) (w 0xbcc0f782a28057 0xae015836d0c82 0x5600b85590029 0x142a0803f0055)))) (q (q (q (w 0x4e0058012802f 0xab4012805d0061 0x7c30685bb0c46 0x1d418f81050612) (w 0x4c039854104ae 0x3400b800f000a 0x44000800b0052 0x9c02e8094803f)) (q (w 0xaa400e85a105b6 0x12bc2a8811b0d9a 0x7c098836d06d2 0x150418f825700e6) (w 0x3c0098005001a 0x5e00b80110002 0x9c36682a90289 0x241b68369007a))) (q (q (w 0x15cc32c858b04ae 0x22c00c85750afe 0x150418f800f002a 0x5c0058005001a) (w 0x1e4019849c8013 0xc7c03a80130006 0x3c00880050a82 0xe004800b001a)) (q (w 0xc18f800f000d 0x1502001c00b001a 0x14ca003c00500da 0xe00180070036) (w 0x150400880230001 0x280030042 0x0 0x0)))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h48 h55 h59 h61 h64 h79 h80 h84 h86 h90 h95 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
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
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨(R u1 Z13 1),Z1514,(R (R Z2906 u119 119) u128 128),Z4142⟩,⟨(R u15 Z519 15),(R u39 Z1868 39),Z3327,(R u15 Z519 15)⟩,⟨(R u18 Z898 18),(R Z2220 u123 123),Z3934,(R u18 Z898 18)⟩,⟨Z1235,(R u34 (R u18 Z2557 18) 34),Z4043,Z1235⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R Z2961 u123 123) u125 125),Z4159⟩,⟨(R u80 Z603 80),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3613,(R u80 Z603 80)⟩,⟨(R u18 Z981 18),Z2281,Z3954,(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),(R (R Z2645 u119 119) u123 123),Z4061,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1731 98),Z3086,(R u65 Z239 65)⟩,⟨Z654,Z2070,Z3866,Z654⟩,⟨(R u18 Z1077 18),(R u48 Z2332 48),Z3996,(R u18 Z1077 18)⟩,⟨Z1399,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4082,Z1399⟩⟩,⟨⟨(R u80 Z399 80),(R Z1795 u103 103),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u80 Z399 80)⟩,⟨(R u80 Z817 80),(R u34 Z2134 34),Z3912,(R u80 Z817 80)⟩,⟨Z1182,(R u127 (R u111 Z2420 111) 127),Z4018,Z1182⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z2776,Z4117,(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1525,Z2912,Z4146⟩,⟨(R u15 Z530 15),Z1905,Z3445,(R u15 Z530 15)⟩,⟨Z924,(R u48 Z2229 48),Z3939,Z924⟩,⟨Z1251,(R u98 (R u82 Z2583 82) 98),Z4047,Z1251⟩⟩,⟨⟨(R u65 Z130 65),(R u80 Z1649 80),Z2972,Z4164⟩,⟨(R u15 Z620 15),(R u48 (R u39 Z2013 39) 48),Z3641,(R u15 Z620 15)⟩,⟨Z1025,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3958,Z1025⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2653,Z4065,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 Z1737 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u39 (R u15 Z309 15) 39)⟩,⟨Z681,Z2088,Z3898,Z681⟩,⟨Z1129,(R u48 Z2342 48),Z4002,Z1129⟩,⟨Z1407,Z2736,Z4090,Z1407⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1811 34),Z3222,(R u1 Z423 1)⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u98 Z2154 98),Z3916,(R (R u80 (R Z827 u79 79) 80) u112 112)⟩,⟨Z1191,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z4023,Z1191⟩,⟨Z1478,(R Z2802 u86 86),Z4121,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1542,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4151⟩,⟨Z546,(R u34 Z1923 34),Z3493,Z546⟩,⟨Z960,(R u48 Z2240 48),Z3944,Z960⟩,⟨Z1274,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4051,Z1274⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1666 1) 34),Z2997,(R u1 Z205 1)⟩,⟨(R u15 Z630 15),(R u48 Z2025 48),Z3756,(R u15 Z630 15)⟩,⟨Z1039,(R u111 Z2303 111),Z3983,Z1039⟩,⟨Z1370,Z2678,Z4071,Z1370⟩⟩,⟨⟨(R u15 Z317 15),(R u98 (R Z1745 u66 66) 98),(R (R Z3118 u123 123) u128 128),(R u15 Z317 15)⟩,⟨(R u80 Z713 80),Z2106,Z3902,(R u80 Z713 80)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2354,Z4008,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1426,(R Z2751 u125 125),Z4094,Z1426⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2170,Z3923,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1202,Z2499,Z4032,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),Z2875,Z4126,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1606,Z2948,Z4155⟩,⟨Z565,(R u98 Z1948 98),Z3545,Z565⟩,⟨(R Z964 u84 84),Z2257,Z3948,(R Z964 u84 84)⟩,⟨(R Z1285 u90 90),Z2623,Z4057,(R Z1285 u90 90)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 (R u65 Z1692 65) 98),(R Z3016 u90 90),(R u1 Z212 1)⟩,⟨(R u15 Z634 15),Z2056,Z3823,(R u15 Z634 15)⟩,⟨Z1065,(R Z2327 u125 125),Z3987,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2696 u84 84),Z4075,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u39 Z1765 39),(R (R Z3122 u123 123) u128 128),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z2119 34),Z3907,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2376 u112 112),Z4013,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1441 u84 84) u90 90),Z2761,Z4099,(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨Z512,(R u39 Z1854 39),Z3319,Z512⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3927,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1218,Z2538,Z4037,Z1218⟩,⟨Z1507,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4130,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1515,(R (R Z2907 u119 119) u128 128),Z4143⟩,⟨(R u15 Z524 15),Z1898,Z3328,(R u15 Z524 15)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2223,Z3935,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1236,(R u34 (R u18 Z2560 18) 34),Z4044,Z1236⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R Z2964 u123 123) u125 125),Z4160⟩,⟨Z615,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3632,Z615⟩,⟨(R u18 Z982 18),Z2283,Z3955,(R u18 Z982 18)⟩,⟨Z1341,(R (R Z2646 u119 119) u123 123),Z4062,Z1341⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1732 98),Z3087,(R (R Z296 u66 66) u86 86)⟩,⟨Z664,Z2076,Z3868,Z664⟩,⟨(R u18 Z1081 18),(R u48 Z2333 48),Z3997,(R u18 Z1081 18)⟩,⟨Z1400,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4083,Z1400⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1801 34),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u1 Z417 1)⟩,⟨(R u80 Z820 80),(R u98 Z2145 98),Z3913,(R u80 Z820 80)⟩,⟨Z1184,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z4019,Z1184⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z2781,Z4118,(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1529,Z2921,Z4148⟩,⟨(R u15 Z531 15),(R u34 Z1906 34),Z3449,(R u15 Z531 15)⟩,⟨Z934,(R u48 Z2230 48),Z3941,Z934⟩,⟨Z1254,(R u98 (R u82 Z2586 82) 98),Z4048,Z1254⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1654 u95 95) u128 128),Z2989,Z4165⟩,⟨(R u15 Z621 15),(R u48 (R u39 Z2016 39) 48),Z3697,(R u15 Z621 15)⟩,⟨Z1027,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3959,Z1027⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z2656,Z4066,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1739 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u39 Z310 39)⟩,⟨(R u80 Z700 80),Z2089,Z3899,(R u80 Z700 80)⟩,⟨Z1132,(R u48 Z2343 48),Z4005,Z1132⟩,⟨Z1412,(R (R Z2747 u119 119) u125 125),Z4091,Z1412⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1813 34),(R (R Z3224 u125 125) u128 128),(R u1 Z424 1)⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u98 Z2157 98),Z3917,(R (R u80 (R Z828 u79 79) 80) u112 112)⟩,⟨Z1192,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z4024,Z1192⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2804 u86 86),Z4122,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1547 u86 86) u90 90),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4152⟩,⟨Z548,(R u98 Z1936 98),Z3495,Z548⟩,⟨Z961,(R u48 Z2241 48),Z3945,Z961⟩,⟨Z1277,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4052,Z1277⟩⟩,⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1668 1) 34),Z3003,(R u1 Z206 1)⟩,⟨(R u15 Z631 15),(R u48 Z2028 48),Z3774,(R u15 Z631 15)⟩,⟨Z1044,(R u111 Z2306 111),Z3984,Z1044⟩,⟨(R (R Z1389 u95 95) u123 123),Z2679,Z4072,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1746,(R (R Z3119 u123 123) u128 128),(R u39 (R u15 Z318 15) 39)⟩,⟨Z722,Z2112,Z3903,Z722⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2365,Z4009,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1427,(R (R Z2752 u119 119) u125 125),Z4095,Z1427⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1837 98),(R Z3228 u125 125),(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2179,Z3924,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1205,Z2512,Z4034,Z1205⟩,⟨Z1500,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4127,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1617,Z2958,Z4156⟩,⟨Z575,(R u39 Z1962 39),Z3559,Z575⟩,⟨(R Z966 u84 84),Z2259,Z3950,(R Z966 u84 84)⟩,⟨(R Z1286 u90 90),Z2630,Z4058,(R Z1286 u90 90)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 (R u65 Z1694 65) 98),(R Z3017 u90 90),(R u65 Z226 65)⟩,⟨Z643,(R (R Z2059 u103 103) u112 112),Z3848,Z643⟩,⟨Z1069,Z2329,Z3988,Z1069⟩,⟨Z1394,(R Z2697 u84 84),Z4077,Z1394⟩⟩,⟨⟨Z363,Z1780,Z3177,Z363⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z2122 34),Z3908,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2377 u112 112),Z4014,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1446 u84 84) u90 90),Z2762,Z4100,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u15 Z513 15),(R u39 Z1855 39),Z3321,(R u15 Z513 15)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3929,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1228,Z2539,Z4039,Z1228⟩,⟨Z1510,Z2897,Z4131,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1516,(R (R Z2909 u119 119) u128 128),Z4144⟩,⟨(R u15 Z525 15),(R Z1900 u103 103),Z3352,(R u15 Z525 15)⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R u48 Z2224 48),Z3936,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1239,(R u34 (R u18 Z2561 18) 34),Z4045,Z1239⟩⟩,⟨⟨(R u65 Z126 65),Z1643,Z2965,Z4161⟩,⟨Z618,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3635,Z618⟩,⟨(R u18 Z985 18),Z2285,Z3956,(R u18 Z985 18)⟩,⟨Z1349,Z2647,Z4063,Z1349⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z3091,Z300⟩,⟨(R Z666 u79 79),Z2080,Z3895,(R Z666 u79 79)⟩,⟨(R u18 Z1089 18),Z2339,Z3998,(R u18 Z1089 18)⟩,⟨Z1401,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4084,Z1401⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1802 34),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u1 Z420 1)⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u98 Z2148 98),Z3914,(R (R u80 (R Z825 u79 79) 80) u112 112)⟩,⟨Z1187,(R u48 Z2446 48),Z4020,Z1187⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z2787,Z4119,(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1530,Z2922,Z4149⟩,⟨Z536,(R u34 Z1910 34),Z3488,Z536⟩,⟨Z935,(R u48 Z2235 48),Z3942,Z935⟩,⟨Z1256,(R u98 (R u82 Z2587 82) 98),Z4049,Z1256⟩⟩,⟨⟨Z172,Z1659,Z2992,Z4166⟩,⟨(R u15 Z622 15),(R u48 (R u39 Z2019 39) 48),Z3706,(R u15 Z622 15)⟩,⟨Z1032,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3960,Z1032⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2665,Z4068,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1740 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u15 Z314 15)⟩,⟨(R u80 Z701 80),Z2093,Z3900,(R u80 Z701 80)⟩,⟨Z1135,(R u48 Z2344 48),Z4006,Z1135⟩,⟨Z1413,(R (R Z2748 u119 119) u125 125),Z4092,Z1413⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1826 98),(R (R Z3225 u125 125) u128 128),(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2160 98),Z3918,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1197,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z4027,Z1197⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2805 u86 86),Z4123,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1551 u86 86) u90 90),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4153⟩,⟨Z558,(R u98 Z1937 98),Z3496,Z558⟩,⟨Z962,(R u48 Z2242 48),Z3946,Z962⟩,⟨Z1280,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4054,Z1280⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1669 1) 34),(R Z3013 u90 90),(R u1 Z207 1)⟩,⟨(R u15 Z632 15),(R u48 Z2031 48),Z3800,(R u15 Z632 15)⟩,⟨Z1063,Z2307,Z3985,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),Z2681,Z4073,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u39 Z1751 39),(R (R Z3120 u123 123) u128 128),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z735 15),Z2114,Z3904,(R u15 Z735 15)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2374,Z4010,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1430,Z2753,Z4096,Z1430⟩⟩,⟨⟨Z498,(R u98 Z1839 98),Z3317,Z498⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3925,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1216,Z2525,Z4035,Z1216⟩,⟨Z1503,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4128,Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2959 u123 123) u125 125),Z4157⟩,⟨(R u80 Z597 80),(R u39 Z1965 39),Z3582,(R u80 Z597 80)⟩,⟨(R Z967 u84 84),(R Z2271 u112 112),Z3951,(R Z967 u84 84)⟩,⟨(R u18 Z1290 18),(R (R Z2641 u119 119) u123 123),Z4059,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1695 65) 98),Z3071,(R u65 Z232 65)⟩,⟨Z650,Z2064,Z3849,Z650⟩,⟨(R Z1070 u86 86),(R u48 Z2330 48),Z3991,(R Z1070 u86 86)⟩,⟨Z1395,(R Z2699 u84 84),Z4078,Z1395⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z1792,Z3197,(R (R Z375 u16 16) u136 136)⟩,⟨(R u80 Z814 80),(R u34 Z2128 34),Z3910,(R u80 Z814 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2378 u112 112),Z4015,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1447,Z2767,Z4101,Z1447⟩⟩,⟨⟨(R u15 Z517 15),(R u39 Z1866 39),Z3323,(R u15 Z517 15)⟩,⟨(R u18 Z893 18),(R u111 Z2207 111),Z3930,(R u18 Z893 18)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2541,Z4040,(R (R Z1229 u84 84) u86 86)⟩,⟨Z1512,Z2898,Z4132,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1519,(R (R Z2910 u119 119) u128 128),Z4145⟩,⟨(R u15 Z529 15),(R Z1901 u103 103),Z3424,(R u15 Z529 15)⟩,⟨Z917,(R u48 Z2228 48),Z3938,Z917⟩,⟨Z1248,(R u98 (R u82 Z2577 82) 98),Z4046,Z1248⟩⟩,⟨⟨(R u65 Z128 65),(R u80 Z1646 80),Z2966,Z4163⟩,⟨(R u15 Z619 15),Z2011,Z3639,(R u15 Z619 15)⟩,⟨Z1023,Z2294,Z3957,Z1023⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2652,Z4064,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1736 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u15 Z308 15)⟩,⟨Z671,Z2083,Z3896,Z671⟩,⟨(R u18 Z1094 18),(R u48 Z2341 48),Z4001,(R u18 Z1094 18)⟩,⟨Z1404,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4088,Z1404⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1810 34),Z3220,(R u1 Z421 1)⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u98 Z2151 98),Z3915,(R (R u80 (R Z826 u79 79) 80) u112 112)⟩,⟨Z1190,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4021,Z1190⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z2793,Z4120,(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1536,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4150⟩,⟨Z541,(R u34 Z1916 34),Z3489,Z541⟩,⟨Z936,(R u48 Z2236 48),Z3943,Z936⟩,⟨Z1273,Z2594,Z4050,Z1273⟩⟩,⟨⟨Z194,(R u34 (R u1 Z1663 1) 34),Z2994,Z4167⟩,⟨Z628,(R u48 (R u39 Z2020 39) 48),Z3745,Z628⟩,⟨Z1038,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3982,Z1038⟩,⟨Z1369,Z2673,Z4069,Z1369⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u98 Z1742 98),Z3112,(R u39 (R u15 Z315 15) 39)⟩,⟨Z707,Z2102,Z3901,Z707⟩,⟨(R (R Z1150 u31 31) u151 151),(R u48 Z2345 48),Z4007,(R (R Z1150 u31 31) u151 151)⟩,⟨Z1418,(R (R Z2750 u119 119) u125 125),Z4093,Z1418⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2163 98),Z3921,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1200,Z2488,Z4030,Z1200⟩,⟨(R (R Z1497 u95 95) u125 125),Z2859,Z4125,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1552 u86 86) u90 90),Z2947,Z4154⟩,⟨(R Z559 u79 79),(R u98 Z1942 98),Z3524,(R Z559 u79 79)⟩,⟨Z963,Z2252,Z3947,Z963⟩,⟨(R Z1282 u90 90),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4055,(R Z1282 u90 90)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R u65 Z1689 65) 98),(R Z3015 u90 90),(R u1 Z211 1)⟩,⟨(R u15 Z633 15),Z2053,Z3816,(R u15 Z633 15)⟩,⟨Z1064,(R u111 Z2313 111),Z3986,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),Z2690,Z4074,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z329,(R u39 Z1763 39),(R Z3121 u123 123),Z329⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z2115,Z3905,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1156,Z2375,Z4012,Z1156⟩,⟨Z1439,Z2755,Z4098,Z1439⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z1852,Z3318,(R (R Z510 u66 66) u90 90)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3926,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1217,Z2537,Z4036,Z1217⟩,⟨Z1504,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4129,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R Z2960 u123 123) u125 125),Z4158⟩,⟨(R u80 Z598 80),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3602,(R u80 Z598 80)⟩,⟨(R u18 Z974 18),Z2276,Z3953,(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),(R (R Z2642 u119 119) u123 123),Z4060,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R Z1729 u2 2) 34),Z3085,(R u65 Z237 65)⟩,⟨Z652,Z2067,Z3854,Z652⟩,⟨(R Z1072 u86 86),(R u48 Z2331 48),Z3992,(R Z1072 u86 86)⟩,⟨Z1398,Z2700,Z4081,Z1398⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R Z1794 u103 103),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z377 u16 16) u136 136)⟩,⟨(R u80 Z815 80),(R u34 Z2131 34),Z3911,(R u80 Z815 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2379 u112 112),Z4016,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1455,Z2768,Z4102,Z1455⟩⟩,⟨⟨(R u15 Z518 15),(R u39 Z1867 39),Z3325,(R u15 Z518 15)⟩,⟨(R u18 Z896 18),(R u111 Z2209 111),Z3933,(R u18 Z896 18)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u34 (R u18 Z2551 18) 34),Z4042,(R (R Z1231 u84 84) u86 86)⟩,⟨Z1513,Z2901,Z4141,Z1513⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
