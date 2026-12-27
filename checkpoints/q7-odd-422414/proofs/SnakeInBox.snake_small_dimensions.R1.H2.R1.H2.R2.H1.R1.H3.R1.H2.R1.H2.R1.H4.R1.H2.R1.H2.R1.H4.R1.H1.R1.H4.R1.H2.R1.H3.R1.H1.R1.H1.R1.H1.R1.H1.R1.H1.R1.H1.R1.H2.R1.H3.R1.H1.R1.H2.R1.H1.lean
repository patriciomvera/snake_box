import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953610063926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 7315496973) (lf 62129386946608)) (node (node (lf 43431850270731) (lf 133056342933606) (lf 43431850270731) (lf 43431850270731)) (lf 63225610018867) (lf 6241853525) (lf 66527433523256)) (node (lf 1677910023) (lf 31339772813337) (lf 8389369933) (lf 3342663)) (node (lf 2214813719) (lf 581699) (lf 1108013067185733798) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 548928) (lf 4765048839) (lf 4765048839)) (lf 8633913991695749628042) (lf 43985767317574) (lf 63779392733234)) (node (lf 114908697059469) (lf 133603213631667) (lf 5973368855) (lf 68727262249020)) (node (lf 100065692762246) (lf 136901614280857) (lf 53332488683552) (lf 3309929)) (node (lf 4362346513) (lf 6912811079) (lf 136905372803273) (lf 10469998620))) (node (node (node (lf 1138699) (lf 1015875) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 62127843418129) (lf 68727597867123)) (node (lf 3422724115) (lf 12416622771) (lf 5973286937) (lf 3244303)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 106993846205060452603936802) (lf 11678122000)) (node (lf 1466531) (lf 7047159881) (lf 130307900137643) (lf 15704809578))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 1080978823225868432) (lf 1117027413064843444)) (node (lf 10182981059645284720658) (lf 30790016876566) (lf 1117012018828214424) (lf 3178801)) (node (lf 102265051635850) (lf 68723839311901) (lf 1892455) (lf 10200834072)) (node (lf 100617059360903) (lf 5302214667) (lf 110016824881924623227781164) (lf 1876142)))) (node (node (node (node (lf 1204363) (lf 12482773050) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 15906480331) (lf 132506789224625)) (node (node (lf 5301723147) (lf 133056611369066) (lf 5301723147) (lf 5301723147)) (lf 63225610002451) (lf 14564368595) (lf 136905641107641)) (node (lf 3691192343) (lf 66524816023607) (lf 68725987057693) (lf 3260753)) (node (lf 2147696662) (lf 630857) (lf 62129454243913) (lf 102265050841116))) (node (node (node (lf 10134610055) (lf 1876032) (lf 10134610055) (lf 10134610055)) (lf 3020251149) (lf 1712209) (lf 134706483716275)) (node (lf 114910844559503) (lf 8929043885775664726162) (lf 48384015122454) (lf 2015454)) (node (lf 48932092911641) (lf 1531963) (lf 123710025212113) (lf 3342701)) (node (lf 35736342732817) (lf 6912794631) (lf 1117020816129425608) (lf 12215148598))) (node (node (node (lf 5033287691) (lf 15435874382) (lf 5033287691) (lf 5033287691)) (lf 8707709976289488486540) (lf 62128917192721) (lf 68727329415221)) (node (lf 3422773267) (lf 12685090997) (lf 66526963769417) (lf 3195173)) (node (lf 3959660571) (lf 1548349) (lf 1053968771944571042) (lf 9664225296)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 129207784521898) (lf 16241680498))) (node (node (node (lf 9887797121270329483274) (lf 15704342629) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446929) (lf 7718215763) (lf 16577880295)) (node (lf 117108257235091) (lf 135802102669491) (lf 5570650139) (lf 3309875)) (node (lf 3394471143134332141580) (lf 103916399665309) (lf 57181517660198) (lf 102264782405656)) (node (lf 819750800901554310) (lf 129206375243915) (lf 132507057627309) (lf 16241770610)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 14027432077) (lf 132506722107568)) (node (node (lf 96216999387271) (lf 136355548954736) (lf 96216999387271) (lf 96216999387271)) (lf 92487031319405306755432466) (lf 14832836821) (lf 1121531563521802424)) (node (lf 188423) (lf 66524816023605) (lf 123709890863261) (lf 3162467)) (node (lf 1318945) (lf 1876169) (lf 66528037642313) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 16241279040) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 53331750412361) (lf 133605898215603)) (node (lf 6493974569610265067656) (lf 4094074931) (lf 1777753) (lf 3227907)) (node (lf 119307817394325) (lf 32989308665898) (lf 123710025113761) (lf 3342709)) (node (lf 123705863938193) (lf 13423403142) (lf 59930565173291) (lf 1335360))) (node (node (node (lf 9597722763) (lf 16643981390) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 132506252353741) (lf 112434676543674628493180980)) (node (lf 14161191059) (lf 16443220149) (lf 136904298930389) (lf 3326245)) (node (lf 221195) (lf 68723839311931) (lf 827491) (lf 15369109520)) (node (lf 1876141) (lf 14564270217) (lf 62129722712109) (lf 1335420))) (node (node (node (lf 95118293082253) (lf 16241279077) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 7718199315) (lf 2039929)) (node (lf 99516339658901) (lf 135801968320663) (lf 5503533082) (lf 3326269)) (node (lf 121506572181645) (lf 35738222010417) (lf 128108608643239) (lf 10201374744)) (node (lf 3825541159) (lf 1679437) (lf 1974385) (lf 12214337590)))) (node (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 8707854109071898132620) (lf 64329148555315)) (node (node (lf 1187857) (lf 16644014200) (lf 1187857) (lf 1187857)) (lf 102816485367955) (lf 14832803989) (lf 68727329366077)) (node (lf 100615582834823) (lf 94300641405253634983526424) (lf 53332555800657) (lf 3342691)) (node (lf 6509830173) (lf 125358554317000) (lf 108807751488355205353373736) (lf 128653330300956))) (node (node (node (lf 84122371432583) (lf 1876035) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 53331750412305) (lf 9076897096180008894642)) (node (lf 7674638256168252850312) (lf 7852204085) (lf 6510288969) (lf 3326211)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 1013431976446263456) (lf 83572547584016)) (node (lf 417827) (lf 5973286983) (lf 59380809154602) (lf 1876003))) (node (node (node (lf 10403045515) (lf 126458870415456) (lf 10403045515) (lf 10403045515)) (lf 96768768655502) (lf 123709085524113) (lf 134706483601589)) (node (lf 12013756563) (lf 31339772796951) (lf 123709622395033) (lf 3162411)) (node (lf 102814874558611) (lf 68723570860061) (lf 1876195) (lf 133050571571216)) (node (lf 56628540153895) (lf 5302231115) (lf 68727060930605) (lf 1425475))) (node (node (node (lf 918828891648401546) (lf 1015909) (lf 918828891648401546) (lf 918828891648401546)) (lf 131953275027600) (lf 1744981) (lf 66527500640313)) (node (lf 954862087250813074) (lf 1107986675685179542) (lf 8389402717) (lf 3293509)) (node (lf 8117414157133615939732) (lf 35738154893360) (lf 127008828350631) (lf 131951596797976)) (node (lf 7046832169) (lf 5167996941) (lf 62129454063665) (lf 12214640694))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 10994520700901422022666) (lf 3984911095072614334476) (lf 132507057856721)) (node (node (lf 1140973575) (lf 136354877866086) (lf 1140973575) (lf 1140973575)) (lf 63225878454323) (lf 7852466261) (lf 136905775554793)) (node (lf 3691192343) (lf 66524279136309) (lf 8389369885) (lf 3342667)) (node (lf 2214813711) (lf 614467) (lf 1108012517094375590) (lf 10940022812))) (node (node (node (lf 9597689991) (lf 639040) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 43985767317518) (lf 63779392602162)) (node (lf 88520417992841) (lf 133602945163411) (lf 5973270551) (lf 68727262117948)) (node (lf 1253401) (lf 101717040857240) (lf 53332488618016) (lf 3342697)) (node (lf 6509830161) (lf 6912860231) (lf 9150666052579048063176) (lf 1425443))) (node (node (node (lf 1006739467) (lf 15033172046) (lf 1006739467) (lf 1006739467)) (lf 12684992653) (lf 62128917192777) (lf 66528306159701)) (node (lf 1812127763) (lf 12685058227) (lf 8120901657) (lf 3227925)) (node (lf 1269787) (lf 103366643826842) (lf 106994141352965631956762658) (lf 100065222246416)) (node (lf 1859747) (lf 14027399367) (lf 129758144512202) (lf 16107044899))) (node (node (node (lf 13624500363) (lf 15033401440) (lf 13624500363) (lf 13624500363)) (lf 62125695672337) (lf 1728595) (lf 16712130803)) (node (lf 10182981059645553156114) (lf 30239925518358) (lf 6241804363) (lf 3211569)) (node (lf 102264984453258) (lf 68723570810909) (lf 57731273482311) (lf 10939990040)) (node (lf 127005875364007) (lf 58829174300683) (lf 132507057873101) (lf 15436464230)))) (node (node (node (node (lf 1335435) (lf 12482797626) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 13758980237) (lf 132506990739664)) (node (node (lf 5301723143) (lf 136355146301546) (lf 5301723143) (lf 5301723143)) (lf 63225878437907) (lf 14832804051) (lf 136904835801273)) (node (lf 3691175955) (lf 66524279136297) (lf 68725718491165) (lf 3178841)) (node (lf 2147696654) (lf 11953940565911115726914) (lf 62129454243881) (lf 10469507100))) (node (node (node (lf 11208351879) (lf 15435874368) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 53331750412365) (lf 134706483585203)) (node (lf 114908697043081) (lf 8929061900174174208146) (lf 5906251798) (lf 3162371)) (node (lf 3246879176145877778452) (lf 33539064487979) (lf 123710025212065) (lf 3285391)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 1117024664621449416) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 15704342606) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 101553310987325458780586000) (lf 68727597867093)) (node (lf 5570453523) (lf 12416622741) (lf 66526963769369) (lf 3227941)) (node (lf 3959644179) (lf 35738222026805) (lf 1089997568963535010) (lf 9664315408)) (node (lf 1417379) (lf 15638077641) (lf 1941613) (lf 16643981347))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 11215908654132547092496) (lf 942163) (lf 16577880247)) (node (lf 99516339626131) (lf 101717107859607) (lf 6174687306) (lf 3326259)) (node (lf 121506840682651) (lf 103916399599773) (lf 57181517430822) (lf 10201071640)) (node (lf 1035923583015338118) (lf 15705145547) (lf 1080994218402152652) (lf 16644423800)))) (node (node (node (node (lf 1006706695) (lf 15369453626) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 79174434898054) (lf 16107143280) (lf 79174434898054) (lf 79174434898054)) (lf 102816619602099) (lf 16443449557) (lf 1121531562716496056)) (node (lf 450583) (lf 35737953443865) (lf 121510263619740) (lf 3228003)) (node (lf 2214830105) (lf 1745101) (lf 66528037642281) (lf 10469810204))) (node (node (node (lf 13356032135) (lf 16643981376) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 62127843434569) (lf 1108019665061036242)) (node (lf 7674566190327676371080) (lf 3557187605) (lf 6510288981) (lf 3260675)) (node (lf 119307280490633) (lf 32989308665882) (lf 1013431976714764496) (lf 3252619)) (node (lf 123705863905425) (lf 15436669062) (lf 59930564976683) (lf 639011))) (node (node (node (lf 10403029131) (lf 1015886) (lf 10403029131) (lf 10403029131)) (lf 792729753094504590) (lf 123709085556881) (lf 112434676557187076642734132)) (node (lf 10403111059) (lf 16443154581) (lf 123709622493337) (lf 3162407)) (node (lf 483355) (lf 33539064504349) (lf 860261) (lf 126453501706256)) (node (lf 1876149) (lf 15638012041) (lf 68726792478797) (lf 12215238710))) (node (node (node (lf 112710479126669) (lf 16242221170) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 133604958691475) (lf 66528306077785)) (node (lf 117108525703317) (lf 828762948696850582) (lf 1810525) (lf 3350935)) (node (lf 121508719730829) (lf 35738222010401) (lf 135805324288167) (lf 15369175064)) (node (lf 7046766631) (lf 5436448843) (lf 62129722695761) (lf 12214362166)))) (node (node (node (node (lf 4764852231) (lf 133053390143546) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 44535523139655) (lf 64329148424243)) (node (lf 26939175854093) (lf 133603213615283) (lf 16443416725) (lf 68727329235005)) (node (lf 83573018345606) (lf 101717107974297) (lf 53332555800609) (lf 3178857)) (node (lf 2214797329) (lf 1630279) (lf 136905372803303) (lf 131951865233436))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 15906218155) (lf 62127843434513) (lf 1099011914909499570)) (node (lf 7674638256168252833928) (lf 4094074901) (lf 8120967257) (lf 3350935)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 1013430876934635680) (lf 85771570872336)) (node (lf 811043) (lf 7047028807) (lf 58830449360938) (lf 15435874339))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 96218677297294) (lf 132505178546321) (lf 136905641074869)) (node (lf 14161240211) (lf 30239992635415) (lf 136904298930329) (lf 3244331)) (node (lf 102814874558603) (lf 68723839311925) (lf 1908965) (lf 136349106503696)) (node (lf 56628540137479) (lf 58829174317131) (lf 68726792233005) (lf 1425486))) (node (node (node (lf 918828892453707914) (lf 1876092) (lf 918828892453707914) (lf 918828892453707914)) (lf 131953275011216) (lf 5973385299) (lf 66528238960728)) (node (lf 954862087519248530) (lf 1107986125593821334) (lf 6510321693) (lf 3342661)) (node (lf 8117414157133615939724) (lf 35738154893344) (lf 1108013067185963206) (lf 133051108442136)) (node (lf 7046897705) (lf 6241787981) (lf 62129655578704) (lf 15369420854))))) (node (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 10994736873683535806474) (lf 14027432139) (lf 132507057856689)) (node (node (lf 43431850270727) (lf 15436054630) (lf 43431850270727) (lf 43431850270727)) (lf 32439284424723) (lf 7852499029) (lf 136905641238745)) (node (lf 204823) (lf 35737953558569) (lf 68725987057749) (lf 3178833)) (node (lf 2214780943) (lf 680003) (lf 1908841) (lf 11678220316))) (node (node (node (lf 10134560903) (lf 15033172032) (lf 10134560903) (lf 10134560903)) (lf 3288703019) (lf 43985767284750) (lf 63228495937586)) (node (lf 114908697059465) (lf 133603213598867) (lf 5570617367) (lf 68726725247036)) (node (lf 48930482233367) (lf 136351858475188) (lf 53332220182560) (lf 3244397)) (node (lf 6510092321) (lf 5302181895) (lf 1117024664621465828) (lf 1425571))) (node (node (node (lf 1812062219) (lf 827470) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 53331750363153) (lf 66528306159669)) (node (lf 3422740499) (lf 12148170901) (lf 66526963769429) (lf 3277077)) (node (lf 3959660571) (lf 103366643761306) (lf 106994141370980030466244642) (lf 102264245534736)) (node (lf 434211) (lf 14564270279) (lf 129758144512170) (lf 16107462768))) (node (node (node (lf 7453250302387237781643) (lf 15435874405) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416572945) (lf 696403) (lf 16712130791)) (node (lf 86321931657363) (lf 101717107957927) (lf 6241804315) (lf 3162419)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 57731273252903) (lf 11678187544)) (node (lf 127005338427527) (lf 7181262859) (lf 132507057873069) (lf 15704899690)))) (node (node (node (node (lf 1335443) (lf 12482887738) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 14832771277) (lf 132506990739632)) (node (node (lf 9961593089371192508422) (lf 15704490090) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 92484965266054652776169490) (lf 16443416787) (lf 1121531563521933528)) (node (lf 188435) (lf 66524279136281) (lf 105181121531399715324264476) (lf 3178845)) (node (lf 2147663886) (lf 1679561) (lf 66527500755017) (lf 10469531676))) (node (node (node (lf 13355835527) (lf 15704342592) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 62127843434573) (lf 135805995344083)) (node (lf 97317584773257) (lf 1482805) (lf 5906153494) (lf 3187075)) (node (lf 3246879176145877778440) (lf 33539064487963) (lf 123710025179345) (lf 3277173)) (node (lf 88521223381137) (lf 127007083520135) (lf 1925227) (lf 12483584058))) (node (node (node (lf 5033385995) (lf 16107044942) (lf 5033385995) (lf 5033385995)) (lf 97318524510351) (lf 101553901283135817486237712) (lf 68727597867061)) (node (lf 10403094675) (lf 16443187381) (lf 66526426767385) (lf 3260709)) (node (lf 221203) (lf 35738222026797) (lf 1089999767986790562) (lf 123154966773776)) (node (lf 1482915) (lf 14027399305) (lf 68727060930667) (lf 16644333688))) (node (node (node (lf 95117487743115) (lf 16107044965) (lf 95117487743115) (lf 95117487743115)) (lf 11216124826914660876304) (lf 679955) (lf 16577781943)) (node (lf 117108525670547) (lf 100617327796375) (lf 6174687258) (lf 3211577)) (node (lf 121506572230797) (lf 103916332548268) (lf 56631426072614) (lf 10201186328)) (node (lf 1035927981061849222) (lf 13691871370) (lf 1067481769849749676) (lf 1425532)))) (node (node (node (node (lf 4764803079) (lf 126456320278586) (lf 4764803079) (lf 4764803079)) (lf 129205167055019) (lf 14832738445) (lf 1990771)) (node (node (lf 95667176464522) (lf 136355683172466) (lf 95667176464522) (lf 95667176464522)) (lf 100617462112403) (lf 14564368533) (lf 1121530463204868280)) (node (lf 3691175943) (lf 66524816023593) (lf 1835231) (lf 3260771)) (node (lf 2214830097) (lf 1876173) (lf 108807456308923179341512744) (lf 15369207836))) (node (node (node (lf 7305658333200028598407) (lf 1015872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 44535523123217) (lf 1108019665061036210)) (node (lf 7674638247921714299016) (lf 7852171315) (lf 8120901717) (lf 3285391)) (node (lf 119309428007049) (lf 32989308600346) (lf 1013431976714764448) (lf 3187075)) (node (lf 319523) (lf 1646665) (lf 59380809351242) (lf 1335374))) (node (node (node (lf 11476770955) (lf 15033213024) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 132505178579089) (lf 136905641320661)) (node (lf 12013723795) (lf 1499191) (lf 136903762026649) (lf 3211559)) (node (lf 3959644179) (lf 68723570860085) (lf 893029) (lf 128652524994576)) (node (lf 125356406571170) (lf 8560262142083443769480) (lf 68726792478765) (lf 12483674170))) (node (node (node (lf 112711552868493) (lf 16643981413) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 14228807826) (lf 66528306077753)) (node (lf 117110136316053) (lf 1107986675685277862) (lf 6510321749) (lf 3178821)) (node (lf 6936696433977169445004) (lf 35738221944865) (lf 128108608413863) (lf 126454038577176)) (node (lf 3825606697) (lf 6241755211) (lf 62129722695729) (lf 12214452278)))) (node (node (node (node (lf 2617434119) (lf 136351925076026) (lf 2617434119) (lf 2617434119)) (lf 8633859947400709554314) (lf 44535523139599) (lf 63228563054643)) (node (lf 2951695242168969052168) (lf 133602810945683) (lf 9003002018649834406036) (lf 68726792364093)) (node (lf 100065759912082) (lf 136901614297269) (lf 53332287299617) (lf 3211625)) (node (lf 4362346521) (lf 5302198343) (lf 132506789404873) (lf 133051376877596))) (node (node (node (lf 109960827576454) (lf 16241279043) (lf 109960827576454) (lf 109960827576454)) (lf 12685025453) (lf 62128917192781) (lf 1108019114164240562)) (node (lf 1204243) (lf 7852236853) (lf 6510288921) (lf 3244301)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 1859683) (lf 9663963152)) (node (lf 1368227) (lf 5973352521) (lf 130307900334283) (lf 15436374118))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 132506252353681) (lf 1117027414004498612)) (node (lf 14161436819) (lf 30790016974886) (lf 136903761928345) (lf 3309867)) (node (lf 85772310036618) (lf 35738221912093) (lf 1941733) (lf 9664692240)) (node (lf 10846928731713944436742) (lf 7181279307) (lf 110016382146554406048989228) (lf 15033811040))) (node (node (node (lf 1171471) (lf 128658296356966) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 6241820755) (lf 66528238960696)) (node (lf 1237015) (lf 1515577) (lf 8389369941) (lf 3162439)) (node (lf 8117414155484147122316) (lf 35738154827808) (lf 1108013067185963174) (lf 136349643374616)) (node (lf 1400875) (lf 7315529805) (lf 62129655578672) (lf 126456051843126))))) (node (node (node (node (node (lf 1335431) (lf 12214829110) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 14832738507) (lf 132507057660081)) (node (node (lf 5301739535) (lf 131957099724906) (lf 5301739535) (lf 5301739535)) (lf 63225878470707) (lf 7852433429) (lf 136905641238713)) (node (lf 1677910023) (lf 35737953558553) (lf 68725987057741) (lf 3244369)) (node (lf 1812127759) (lf 811075) (lf 66528037642343) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 827456) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 43435675926542) (lf 134706483716307)) (node (lf 114909770817679) (lf 6863008549520194945170) (lf 5906251846) (lf 2023647)) (node (lf 48932092846103) (lf 136351858458776) (lf 123710025212121) (lf 3309933)) (node (lf 35736342732825) (lf 56630151012359) (lf 1080992019110461640) (lf 12214255651))) (node (node (node (lf 2885804043) (lf 1876046) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 62127843385361) (lf 68727329415253)) (node (lf 5570224147) (lf 16443154611) (lf 66526426865689) (lf 3178789)) (node (lf 237595) (lf 102816283967642) (lf 133606435250403) (lf 9664200720)) (node (lf 827445) (lf 15638012103) (lf 129758144315562) (lf 16241279011))) (node (node (node (lf 9887652997286160605194) (lf 15436914790) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 62126769446953) (lf 7718215763) (lf 16712130743)) (node (lf 99516071190675) (lf 101717107957911) (lf 6241738779) (lf 3277107)) (node (lf 3394471143134332141588) (lf 95509714816837451367415836) (lf 57181517660230) (lf 100065759117336)) (node (lf 127005875298439) (lf 99740291179273090748661770) (lf 130307900154029) (lf 16107552880)))) (node (node (node (node (lf 89070240874630) (lf 123157785346106) (lf 89070240874630) (lf 89070240874630)) (lf 129205167038635) (lf 15906513101) (lf 132506990543024)) (node (node (lf 96216999387275) (lf 133057014022256) (lf 96216999387275) (lf 96216999387275)) (lf 92487031301390908245950482) (lf 14295916693) (lf 1121531563521933496)) (node (lf 3691175943) (lf 35737953542169) (lf 123709890928797) (lf 3318163)) (node (lf 1745010702) (lf 1745097) (lf 66527500754985) (lf 10469621788))) (node (node (node (lf 11208417415) (lf 16107044928) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 44535523155985) (lf 135805995344051)) (node (lf 114910844559497) (lf 3825639475) (lf 5503500310) (lf 3195139)) (node (lf 119309428007063) (lf 33539064422427) (lf 123710025179297) (lf 3309941)) (node (lf 123705863938201) (lf 15436677319) (lf 59930565173323) (lf 524323))) (node (node (node (lf 5033517067) (lf 16241279054) (lf 5033517067) (lf 5033517067)) (lf 97318524477583) (lf 101553901350691461164236816) (lf 112434528969722038816768052)) (node (lf 12013707411) (lf 12685058197) (lf 103972048137830297449857048) (lf 3309861)) (node (lf 3959644171) (lf 35738222026781) (lf 1876069) (lf 9664503824)) (node (lf 1482925) (lf 15638143177) (lf 62129722712141) (lf 1015843))) (node (node (node (lf 95118293049483) (lf 16108003440) (lf 95118293049483) (lf 95118293049483)) (lf 97318524526737) (lf 7718199315) (lf 1117028513516142774)) (node (lf 117110136283283) (lf 135801968418967) (lf 6174621722) (lf 3277117)) (node (lf 121508719763613) (lf 103915929829532) (lf 128108608643271) (lf 123155503644696)) (node (lf 3288670247) (lf 15705137290) (lf 1080994217999302828) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 15906480269) (lf 64329148555347)) (node (node (lf 95667176464518) (lf 16241361010) (lf 95667176464518) (lf 95667176464518)) (lf 133602945179827) (lf 16443482325) (lf 68727329366109)) (node (lf 100615582834835) (lf 66524816023577) (lf 1843297) (lf 3309923)) (node (lf 4362346525) (lf 1876181) (lf 108807751456828358694338600) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 639043) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 62128917192783) (lf 1108019665060905138)) (node (lf 7674638256168252850316) (lf 4094107701) (lf 5973385241) (lf 3293443)) (node (lf 6789122479188201341064) (lf 32438948806682) (lf 1013431976714698912) (lf 3219847)) (node (lf 352291) (lf 5436416071) (lf 59380809351210) (lf 15033172003))) (node (node (node (lf 13624254603) (lf 15369764960) (lf 13624254603) (lf 13624254603)) (lf 96768768688270) (lf 132506252353737) (lf 136905641320629)) (node (lf 14161207443) (lf 31339772796967) (lf 136904298930377) (lf 3309863)) (node (lf 3959644171) (lf 68723570860077) (lf 958565) (lf 131951059927056)) (node (lf 1368103) (lf 1663051) (lf 68727060930637) (lf 1425472))) (node (node (node (lf 112711552966797) (lf 16644874360) (lf 112711552966797) (lf 112711552966797)) (lf 97318457409680) (lf 16242073746) (lf 66528305946681)) (node (lf 117110136348821) (lf 1107986675685277846) (lf 6510321741) (lf 3227973)) (node (lf 8117288054694580748428) (lf 35737953509409) (lf 135805190037671) (lf 128653061865496)) (node (lf 3288670217) (lf 7315497035) (lf 62129722499121) (lf 123157516910646)))) (node (node (node (node (lf 4764917767) (lf 12483264570) (lf 4764917767) (lf 4764917767)) (lf 8633913990596238000266) (lf 43435743043599) (lf 63779392733266)) (node (lf 79724190736521) (lf 102816619585683) (lf 5973368903) (lf 68727262249052)) (node (lf 100065759912070) (lf 136901614297241) (lf 53332488683600) (lf 3260777)) (node (lf 6509830169) (lf 56630151028807) (lf 136904835915977) (lf 136349911810076))) (node (node (node (lf 109961364447366) (lf 16643981379) (lf 109961364447366) (lf 109961364447366)) (lf 11879686285) (lf 53331750395921) (lf 2007157)) (node (lf 1812111379) (lf 7852171285) (lf 8120901705) (lf 3162383)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 63229100089443) (lf 10939924496)) (node (lf 1400995) (lf 7047094345) (lf 130307900334251) (lf 15704342563))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 35737416605713) (lf 1008921229187940496) (lf 1103514964915290292)) (node (lf 7748434236364146507923) (lf 30790016974870) (lf 1008925627771322520) (lf 3326251)) (node (lf 102265051635858) (lf 68723839311917) (lf 2007269) (lf 85772107743256)) (node (lf 10847144904496058220550) (lf 7181295691) (lf 110016824868412175078228012) (lf 1425509))) (node (node (node (lf 1140973579) (lf 131956831289446) (lf 1140973579) (lf 1140973579)) (lf 32439284441139) (lf 7852433491) (lf 66528238829624)) (node (lf 1677910035) (lf 35737953558581) (lf 6241820701) (lf 3211591)) (node (lf 8117414157133615890572) (lf 35737886392352) (lf 1044962122311188646) (lf 10201563160)) (node (lf 58827831877675) (lf 7315628109) (lf 62129655382064) (lf 128655075131446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226e3a082690fad 0x22760da81bb0ad1 0x180244fc3c90731 0x161c43048a19136) (w 0x54c0c448a390b2 0x229e0a18342914b 0x15ea454c153101d 0x161c33d48ab8a8e)) (q (w 0x22be0a98814915b 0x72437c870f0d9d 0x101444f48b18716 0x1b2c39987249167) (w 0x96a2efc1c90bbe 0x78417c48b5842a 0xa841a048b78232 0x22ee08988a49173))) (q (q (w 0xbda45ec34f0f35 0x3f417b48bf822e 0x230e0a9818a9183 0x1d32462c5871141) (w 0x18023a6c1a50342 0x7942c048c78cf2 0x704152800e9193 0x1b9639a86e49197)) (q (w 0x23360e4828f0d8e 0xde2467c30905b9 0xb3433048d186a2 0x19341aa86a091a7) (w 0x95c02e85c691ab 0x82c13885e511af 0x229e1a488a691b3 0x209246dc2c1054d)))) (q (q (q (w 0x166c30648dd835e 0x1af439986c291bf 0x238639986f68d87 0x14e2471c1e30af9) (w 0x1f4400748e588ae 0x1ec63d8800e91cf 0x9523d6c7ad001d 0x240af48e983c6)) (q (w 0x1ea4007415f82c2 0x1ea6104825682c3 0x2182475c1e305f5 0x23b63fb88250612) (w 0x72437687370d91 0xa4435a86e68ddb 0x1bd41c546b58d9a 0x21ec3e881d491df))) (q (q (w 0x72435d86d08fa3 0x1b4633586a88d77 0x752478c05904b5 0x1a442af88f38cae) (w 0x157c31a48f5837a 0xd0247cc55911ef 0x23f61a188fb80be 0x171247fc2150b8d)) (q (w 0x166c44949018a8e 0x78c2c04903910a 0x241e0f1825a920b 0x24261a8834f0f41) (w 0x206a485c36106f9 0x20c2486c79d069e 0xd843f6490f88d6 0x161c2b549118f0a))))) (q (q (q (q (w 0x21d437683189227 0x84c47883448633 0x23c63d2800e8ddb 0x3a48ac4251045) (w 0x14fc42d47b58f6a 0x246616280fa922f 0x246e2ac855f0c65 0x7aa48ec21304ad)) (q (w 0xf2c2d441eb837a 0x1a3a48fc60f0c1a 0xbda490c55b0abe 0x1842491c117053e) (w 0x1532492c3c9079e 0x1faa493c0610b8e 0x140c43149298976 0x9142e3492b8f22))) (q (q (w 0x103c2f7492d846e 0x73c192492f8aba 0x24ce2ae85ec9263 0x24d616082c90685) (w 0x1aaa49bc23503a9 0x436389398e6a 0xd241a1493b8392 0x24fe1e8803c927b)) (q (w 0x222c4a0c3091059 0x1ab435580009287 0x1ab632086228d57 0x9644a2c235043d) (w 0x6fc12d494784b6 0x1df24a3c947037a 0x1f5a4a4c3070612 0x1a8a4a5c7d30612)))) (q (q (q (w 0x14f42e1494d8c82 0x70c2ac854a929f 0x17c03085c892a3 0x16c02e85c892a7) (w 0x255e184837e92ab 0x152a4acc21504ad 0x95a2a5c66b0cda 0x95a4adc23b0482)) (q (w 0xcca4aec237047a 0x172c305495f850e 0x258e320885292c3 0x1f9a4b2c5850d01) (w 0x173435249679136 0x25ae186883292d3 0x1e2a4b6c5cd0bfd 0x73c13d496f86b2))) (q (q (w 0x25ce2d4860a92e3 0x197a4bac4d70731 0x25de3468693059a 0x20b24bcc4c30cfd) (w 0x1a4a4bdc82b0a7e 0x169c346497d8b0a 0x26060f582fa92ff 0x1bd23b1c763001d)) (q (w 0x1bd61c580011272 0x24e613f82851275 0xe624c1c2d10cc1 0x157c4bb498588ae) (w 0x103429a49878d1a 0xe4c27089898a72 0xa841a3498b871a 0x14dc1e48534931b)))))) (q (q (q (q (q (w 0x15262ac8548931f 0x1f4a4c8c3c50761 0xbea4c9c1090da2 0x18ca4cac2a10cd6) (w 0x1ad40e44997892e 0x100411988b08d6b 0x1a941888315090e 0xdec0b381690d46)) (q (w 0x100608281888467 0xbda4ccc2a10c79 0x190433f499b852a 0x267e27c84ea933b) (w 0x26861ec83e10de9 0x65c1b081470465 0xf2c1e185809347 0x269e1b0837a934b))) (q (q (w 0x16d22f6c4130bd9 0x166c30849a98b9a 0x26b620e84ee9357 0x238438349af831e) (w 0x1bd2470c44b0716 0x7724d8c46d08ca 0x1b5c2b685670b16 0x44400086b70e1e)) (q (w 0x12bc08683e10746 0x109400c85891362 0xf841d1856d0ace 0x199434749b387b2) (w 0x13642698398936b 0x26e62c28610936f 0xc5c1bf868104ba 0x25d626889749377)))) (q (q (q (w 0x13ba4c2c4511309 0x17b24dec3df028e 0x26fe308860b0482 0x794007820903a9) (w 0xb1c16883409383 0x27160a281889387 0x271e39c81950ebd 0x2ec05b8023007d)) (q (w 0x272e27c84ee9393 0xf9c35c86f30e05 0x110c2fd43e78002 0x1a4c33047038b12) (w 0x18f416381e905ca 0xf1c23a857d0c66 0x1a9c1d88991071e 0x17942d549cd8a8e))) (q (q (w 0x196432a81d5139f 0x75434889ce93a3 0x18d4244829705ca 0x1a9c1cc89d10c66) (w 0x18f41638660939f 0x167c23a89d38c66 0x160c0f489cf071e 0x1a9c3f087a50af6)) (q (w 0x17141f489cd0a8e 0x151c3f087a50b92 0x196415349cd8012 0x2734319863d0432) (w 0x2435387a50a8e 0x2ac1088064939f 0x3d429d81d5014a 0x134c0d9813b0932))))) (q (q (q (q (w 0xb34160863680cb 0x130c25640f5864a 0x1f8c08183a313ab 0x275e3e98765139e) (w 0x19635380f500c9 0x10a421d86110fcd 0x1e94032803c81eb 0x65c0c440658fc2)) (q (w 0x3cc3eb8785028e 0x21c0c649d98272 0x6440d9874113b7 0x44c269806513b2) (w 0x19c400485150242 0x1963ed89d70fa6 0xb044ebc5e503a9 0x1a9c4ecc69112fe))) (q (q (w 0x1354084876493bb 0x12c41d189df895a 0x1e9432a863713ba 0x1f8c3e986a70fc2) (w 0x278403287ea93c3 0x1fb2032c9cf0fb6 0x278e29089e189f2 0x12b24f2c1a50fad)) (q (w 0x12c44ef49e78212 0x1e9432a863713ba 0x277e3e986a70fc2 0x13ba4f4c5170a29) (w 0x26c44d0842107f6 0x22c25f846d13d7 0x27b60c784ad095e 0xe8c4ef87eb0226)))) (q (q (q (w 0x11e43ef87a30fb2 0x1940a187d30082 0x1964e787e30fb6 0x7524e7c2191319) (w 0x273431982110cb2 0x1a9c3f087a50a8e 0x277e21885248423 0x18dc4ee89750a29)) (q (w 0xe4c3f087a50caa 0x27c610889ef8d4e 0x15144d0858d0acd 0x27ce35b870f0e2e) (w 0x7724fac4f30a41 0x15142b3856d0b1e 0x1adc38787170dae 0x624088810d0002))) (q (q (w 0x1f7c3d187d902a6 0x1f5402085ad0c2a 0x27de3f587db0746 0x61400089f3084d) (w 0x27ce1d18111021a 0x1fac4fb815313da 0x1f543ed83a313e2 0x1f7c3d187d9139e)) (q (w 0x10423c85ad0c2a 0x19410887e305aa 0x1d940cf840093db 0x27744ba84d50fba) (w 0x1f843d286550c6e 0x8440a186a70726 0x196449681d493e3 0xa844fbc6370682))))))) (q (q (q (q (q (q (w 0x1c3c36b49f98d4e 0x40f981dd0d6e 0x444086856d0ace 0x1f644fc87d5114a) (w 0x1043f087a50f46 0x17c2e4853d05aa 0x8443f187db0746 0x14ec22e874093f7)) (q (w 0x63c3f384b1010e 0x159c4f98587095a 0x1f744fc815f0a1e 0x1fac4fd819113d2) (w 0x14f43ed83a313e2 0x27b40a1805f0b92 0x1f7c3d287a30fb2 0x11e42d686150fc2))) (q (q (w 0x19410887e30082 0x8460be878480cb 0x1a7c35085030692 0x126c24b87ed13db) (w 0x1842de86330c7e 0x1a9c2e5806500ae 0x16f603e818c80cb 0x1f6c4f8c3a30959)) (q (w 0x12c426a87650212 0x18dc2a389dd0fc6 0x1a9c3f086550c66 0x16fc1a349dd8f4a) (w 0x27ce35388cb0c7a 0x22404584bf13d5 0x54c0c784ad095e 0x1f543ed83a30226)))) (q (q (q (w 0x1f7c3d187d913e6 0x1e9400780bd08f2 0x26c24f5c7e30fd6 0x22c25f869f0a02) (w 0x63c25684af0112 0x1fb43ed83a30226 0x50c06c86370c7e 0x1e8c3ec87e313d6)) (q (w 0x3c35385cb0fbe 0x27743f587a500ca 0x232c11d821a93bb 0x27ae353863d0b92) (w 0x3f408b89d50ec9 0x1e9400782a301be 0x27cc069898093e7 0x126c3f587db0746))) (q (q (w 0x1f4c15186370caa 0x27ac2a387e313ba 0x1e94032800f0d4e 0x196032839307da) (w 0x266415085bf13ed 0x277627c85209303 0x14824f1c9e513c5 0x1bec1c549eb93ca)) (q (w 0x1fb427c869e8df7 0x275c3f349f38c7e 0x27de08984ac93af 0x275e2b3858713ad) (w 0x91c35083590421 0x125c0ea87ed125a 0x1e9431f86590936 0x275a108c5cb0fc2))))) (q (q (q (q (w 0x18cc31b853d052e 0x26043ea81630422 0x1400187e10f4a 0x91c287807a8423) (w 0x6cc01c80b30a76 0x10a403e80870e82 0x1d944d08421084e 0x12c425f84c308da)) (q (w 0x1f4c08984ad095e 0xe8c4f487dd0422 0x1f644f787eb0fb6 0x11e41c987df0f46) (w 0x19400880030d4e 0xe4c1f642118fc6 0x84603280030422 0x27442bd80330af9))) (q (q (w 0x19410885470c66 0x1963f087a50d4e 0x1f9c108c5870acd 0x274603286a89303) (w 0x1aa24ebc8db0d21 0x180c34649e98cc6 0x27e603289e893df 0x63a4fdc23b0b91)) (q (w 0x27fe08889fd8116 0x19ac500c9f70fa5 0x280e1d189290d52 0x1082502c1b30a71) (w 0xe8c4fb4a078852 0x1f6c1d18a009413 0x28064e8866b0fc6 0x21c505c1130319)))) (q (q (q (w 0x6440d98741141b 0x2682507c7db0a6a 0x1084257808b08da 0x44c0a389af031e) (w 0xe8c3ef87a30fb2 0x283c279850f0f0a 0x12c425f84c30eca 0x274433587d31402)) (q (w 0x27e43f58a030fba 0x1f8c03284790fb6 0x26be4a5868080cb 0x27e6084830d05bd) (w 0x1f74500ca0f0ec9 0x280e25889290986 0x1f52508c3590665 0x130c5004a138682))) (q (q (w 0x19a44e84a018962 0xc417c406580ca 0x18fc34f49d18066 0x285e3f68633142b) (w 0xbf43f085a70d1d 0x26ba50cc11305be 0x28643f589290b0e 0x18a43f187d30fce)) (q (w 0x9f43f684f9142e 0x26bc14b81d4935f 0x178c2f385cb0f4a 0x26be3f080650732) (w 0x13e44d78a150c6d 0x7aa4d7c7ed0b96 0x285e17a82f7005e 0x1a7c0c484e5095d)))))) (q (q (q (q (q (w 0x27dc258853b0322 0x54c19b4a198226 0x1f4c1508a1b8faa 0x172431f81fd1432) (w 0x12b250ec27d0c66 0x136c50fc765020a 0x1f844bf8a218962 0x288c10887ea9447)) (q (w 0x1f9c50e853d0c52 0x234c50b4a1d8fc6 0x18fc50c87d311e6 0x1f6c1d18a1d0c6e) (w 0x172c3d289af0fba 0x179c20784130812 0xe642f187e30fda 0x17ea479c7e100ca))) (q (q (w 0x28044fb49af886e 0xe8c4d787dd143b 0x1f4c3f587db0b0e 0x23cc353866b0cc6) (w 0x1f9c20985cb0fc6 0x1f8403283990bc6 0x18f416381d491e7 0x23cc2a386690c66)) (q (w 0x1e9403283990bce 0x12c428f40658fc2 0xd241a88a1291e7 0x288e246897e9427) (w 0x1f6c512c3a3094d 0x28a60898188944f 0x288e1cc89751445 0x1e12515c1b30ec9)))) (q (q (q (w 0x28b60c8819902ee 0x12c4494863f12fd 0x34451685210d3e 0x1f8423a84f901b6) (w 0x104c1c980650b96 0x27aa516c7ed082e 0x1c3c39749eb89f2 0xae41c586510df2)) (q (w 0x17ec33d8681087a 0x24a44f585870e06 0x1224246897f0fd6 0x1f64516839908f2) (w 0x172c30a87e10fbe 0x27ae3f387e300ca 0x1fac516c53d0421 0x18fc258897f0c6a))) (q (q (w 0x37406889ed094e 0x105c23a87ed01b6 0x172c3f083930826 0xe8c3f3806508c6) (w 0x1d024f6c7e30fb6 0x10a407a853b0366 0x130c3b285fb0fb6 0x1f842f78241144a)) (q (w 0x1f9c2c387db0b96 0x122424587eb0b46 0x1f844f683991446 0x27ac3ee806508c6) (w 0x14f42b340f58fc6 0x27642c286350b47 0x61c27849d98d1a 0x44408689a1084e))))) (q (q (q (q (w 0x129c25f89eb895e 0x1f6c1d189d90fd6 0x1f7c3d287a30fb2 0x1234244847908c6) (w 0x1f8407a85e30732 0xbda07ac7e300ca 0xc417d49d981ae 0x179c0ea49ed8b06)) (q (w 0x288e24686570732 0x18d2517c21b0b91 0xec2518c657052e 0xe2a519c3ed0006) (w 0x44c16f46f78dee 0x3745118634946b 0xc4e64a238a8e 0x17bc11d85c907da))) (q (q (w 0x151c51184750726 0x1e943f0806501ea 0xcc1d849cd8d52 0x28de2bd8a238afa) (w 0x161451b4a398b56 0x28f62d5857a9477 0x28e251fc1530669 0x1f8407a8547139a)) (q (w 0x28e61688342939b 0x28ba520c59b0d19 0x7a42c14a2f87da 0xa6c51780030762) (w 0x18d42a381d5052e 0x17942f18399091a 0x1943f087a5139a 0x289207ac0f50a8e)))) (q (q (q (w 0x1f8c20987db1406 0x26bc3ed49cd8fd6 0x1fac3f385870b96 0x10a42fd49af8fc6) (w 0x122c4d787dd0a66 0x161c4e683990912 0x118c2e587e10fce 0x19a43f180650d4e)) (q (w 0x198c3f5866b0fa6 0x44c25549af81ea 0x1f8c4948a26939b 0x1f6c1d18a1c9407) (w 0xe642458a030fba 0x1f4c3f589af0bc6 0x19a433586630fc6 0x19423180f50d4e))) (q (q (w 0x269c3eb40658fc2 0x26be18f82f881eb 0x280e27c89e50a45 0x1a4a50ec4370a3d) (w 0x6c43a04a278b4e 0x195c14b8636945f 0x17cc50a897e9487 0x28564fb85670962)) (q (w 0x26842e183c10b45 0x1094210808b07ae 0x13cc2f98a188b47 0x1c5c2a28a150ace) (w 0x10cc1c586f90e1e 0x11b423285a30852 0x12c44bf863f095e 0xe8c2d6811313ee)))))))) (q (q (q (q (q (q (q (w 0x28560a984ee8b47 0x170c4cc83d70faa 0x17cc4d984209433 0x1a7c50c853d0ace) (w 0xe8c3ef87a30fb2 0x28bc29d4a198fa6 0x26ca517c4290876 0x28bc21083d7129e)) (q (w 0x286427985030f0a 0x168c510897f0c7e 0x1f643ed83a30a2a 0xfc430a87df0f46) (w 0x1943f387e10732 0x168e3f686a90fc6 0x1d924a7c6f90715 0x14f431949b3862e))) (q (q (w 0x161c45685670c7e 0xc5c0d3837a9433 0x1c5c2a28566834f 0x12d41c586f90e1e) (w 0x1f6c1d18a19097e 0x18543ef87a30fb2 0x1fac2c383f10b5a 0xe642d187e30fce)) (q (w 0x115430745a38fc2 0x288622889729433 0x1aa24ebc4b113ad 0x195c49b4a458a2a) (w 0x159c29e86330b8a 0x182c30783a30b0a 0x1e9452284510fb6 0x1f841cc87e300ca)))) (q (q (q (w 0x278428f49378b46 0x26143ee8929148f 0x19449b89730852 0x1a422d1c5a30fc2) (w 0x67c290493789aa 0x1d943f0897f0962 0x19543f0897f09aa 0xa744eb4a4989f2)) (q (w 0x7542908a430536 0x10a4307823513ca 0x18dc3f087a51406 0x10a447949d789f2) (w 0x159c2c2860b0d1a 0x13e44cf8521093e 0x275c2e383d713ca 0x18cc29e80651492))) (q (q (w 0x23ce3f185a30caa 0x16144ebc3a30acd 0x1f744ba868d0fb6 0x14f41c987e111e6) (w 0x1f8c2d186550c66 0x22b43f348f38fda 0x280e27c8a1c93cb 0x1f8a4c0c9810fc5)) (q (w 0x175c2fd49e593ca 0x292e079849c9493 0x17142e1806307d9 0x177411181d4949b) (w 0xe2c37c870f0e4e 0x280c28f84310856 0x1f7c3d287d90fb6 0xe2e27c85ad0fc2))))) (q (q (q (q (w 0x109237cc3a30421 0x10a43a08a03810e 0x26044b98a4f88ba 0x294e3f587e114a3) (w 0x18cc29e86f90fcd 0x1f8448f4a558fc6 0xa5c08987d294af 0x295c13a81d5095a)) (q (w 0x24a452a897308be 0x1f6c1d18a530fba 0x1f8c1c987e10f4a 0x18cc29e86370fd6) (w 0x1f7449489e294a7 0x168c4798a5293c7 0xe8c4c04a5380ca 0xe8c29e8a5094ab))) (q (q (w 0x1fac3f087db149a 0xe2c4f94a518fc6 0x24a43f6865908f2 0xe4c5298a510fba) (w 0xe2e47980650b46 0x26022d1c4f90a45 0xe4c52686598a7a 0x1fac3f187db0746)) (q (w 0x23ce1c580650cc6 0x1f6c4f9c3a31405 0x25cc22e84290e82 0x198c3f187e111e6) (w 0x14e2479c0650716 0x1a9c501c5370922 0x198c47989e294a3 0x19642e148f38716)))) (q (q (q (w 0x1f6c1d18a01080e 0x28243f146598fc6 0x1f6c3e9865913c7 0x19644c289728cb3) (w 0x1fac33586a700ca 0x23cc1cc838b0cc6 0x28743ed46598fc2 0x291a479c7e713c2)) (q (w 0x24a447989730852 0x1943f086590fba 0x10821c5c38b0cc6 0x28ac4b346598746) (w 0x7541078a1a91e7 0xb1c13e81fd0fc2 0x19a42a3863d0c66 0x1e94032838b1202))) (q (q (w 0x1e9633486a88717 0x182a504c3510661 0x51c2764a1b8b36 0x62a529c785148f) (w 0x29660a38a57810e 0x296e17b802f05e9 0x293252ec0870e81 0x297e1c580650c62)) (q (w 0x27ac25383c10acd 0x18d429e87db0746 0xe6423c848d14be 0x1f843ef87a30fb2) (w 0x27ae3f1838b08c6 0x152248cc0cf1231 0x70415545498386 0x7a60de81e88557)))))) (q (q (q (q (q (w 0x153232fc55f0cbd 0x704154454d8386 0x86e0df821a8553 0x87210fc1bf043d) (w 0x6f40f6421d837e 0x19762af865c83db 0x234a153c1c1054d 0x157c33048d38abe)) (q (w 0x8860df82208cc3 0x169a2d2c55b0b49 0x156c2d54a5f8ab6 0x17be2ae85ee8b57) (w 0x16a22f5c55d0bd5 0x70446d45a98ab6 0x2416336890491b7 0x152a4a2c1bf1289))) (q (q (w 0x19ac4cc454b8386 0x260e24b89829333 0x812520c6651481 0x154c2ca4205836e) (w 0x19462ab86508b2b 0x16622cbc5530b2d 0x155c32945998aa6 0x193e2ab864e8ca7)) (q (w 0xa3a148c1b90521 0x6e4146428f8372 0x7760da81dc851b 0x17722f0c5550bc1) (w 0x6dc10145dd8aaa 0x77e0da81de8407 0x150a1d5c3810755 0x6ec2a045438376)))) (q (q (q (w 0x15160dd85448a83 0x233247ac66311e9 0x1f2c18c48cd8372 0x27060df89c08633) (w 0x249a1f3c38307cd 0xe0c4d049278386 0x26c61c289b09343 0x2530c19b1149)) (q (w 0x1ae400046b78d6e 0x1abe35780008d73 0x2358c6b10001 0x1b1c0e440018d66) (w 0x1b1e36481c88d67 0x722364c6cb0391 0x1b3c0e446cb8d9a 0x1b3639a87108393))) (q (q (w 0x1afa367c7350df9 0x1cd436946bf8e6a 0x1b6639a86d88da7 0x1b1a357c7370d5d) (w 0x1ccc38946c78e6e 0x1ac639986b08dfb 0x1bda364c7330d91 0x1cac38a46f78e66)) (q (w 0x1c2639587088e23 0x2389c72b0e3d 0x1cac36540018e56 0x1ade38786b68d97) (w 0x1b7a387c70f129d 0x1bcc37546df8de6 0x1bc637986f08dd7 0x3a35cc6f30d71))))) (q (q (q (q (w 0x73400741bd837a 0x70e0e1800e839b 0x3a0dfc1bf001d 0x72c00741c18382) (w 0x1bce3de800e8397 0x3a38ac7c9001d 0x1e0c007471f8f8a 0x1cce3e6800e8e57)) (q (w 0x3a39ac7c1001d 0x1c0ea400f8e7e 0x2e00581d4800f 0x150a006c00d03a9) (w 0xe1c2a041d5870e 0x150e1c385448a83 0x15020eac55103a9 0x15442a145418aa2))) (q (q (w 0x15162ac854c8a87 0x249a2a6c55f1305 0x18b4526473780be 0x1cfe1c5806513d6) (w 0x1a343f58a211301 0x129c2b384b10b0a 0x1943f086350a7a 0x1f8c1c5873f08c6)) (q (w 0x12fc25a870e8f07 0x109a3e0c4a70f7b 0x1f1627884af030e 0x1e0c31385c307ae) (w 0x11d406e846300ca 0xe8c1c5873f0726 0x278a3c1c7e30fb6 0x170c3ed84071402)))) (q (q (q (w 0x198c31687d30fd6 0x1cfc3c186a70cd6 0x234a316c38b00ca 0x160c0f482f70d0e) (w 0x35c06e83b10c6a 0xfb41c98475000a 0x19a42e18063146e 0xe2c31685471202)) (q (w 0xf7c32c462d80ca 0x17ec2e687ec8e7f 0x10a439f87da8f07 0x1f360a48a108f93) (w 0x249e29987c90fc5 0x1a844a7c3710cf9 0x9c0f549818bfa 0x2c00381c09307))) (q (q (w 0x27ae0a9840093c7 0x28060c881af0eca 0x269a508c34f06f5 0x13aa510c785062e) (w 0x104c3074a6387be 0x11d406e863494cb 0x29a61de88b094cf 0xdfa535c45113c9)) (q (w 0x163c4584a6d862e 0x8dc10e4a6f8b1a 0x36c538c3470686 0x229c2764a738012) (w 0xcbc2dc4a758d46 0x29e635b86e894ef 0x1f9253dc7bd0391 0x3d253ec62d0f92))))))) (q (q (q (q (q (q (w 0x29f452881911296 0x1f8c28787ed0f0a 0xe6433187eb0cd6 0x249a07ac6a90fc2) (w 0x249e31687e50926 0x1d94528c27d13f1 0x14cc24484d30c76 0x152407a892714fa)) (q (w 0x1fac33587d30fc6 0x1aa43f083990cc6 0x1144d840f58c5a 0x13ac0ed8433124f) (w 0x15ac2fd842709de 0x17342c383df0746 0x25cc3f687e70fb6 0x1f842798413081a))) (q (q (w 0x1f4c3f187a30fbe 0xfc433187eb0cd6 0x18b43f286a901ea 0x29fe0a38a2894fb) (w 0x64427081af0f0a 0x29f43e485370a66 0x198c33587d30fc6 0x1f9435480f50726)) (q (w 0x122c4cb40f58c5a 0x18d4246863c8f93 0x1f5c5108764891b 0x1d040c881b30362) (w 0x21c29d87ed0fd6 0x109c24986550852 0x1f1423186330e7e 0x265e1d183df0f92)))) (q (q (q (w 0x1444510c9bd0f09 0x11d253ec7db09e6 0x26bc3b24a8194e6 0x3f408281d70fd6) (w 0x12b42b5867b0fa6 0x26c41de83bf13ee 0x109c31f80890116 0x1f1423186330e7e)) (q (w 0x1f844cb839907e2 0x1a9c2a487a30fbe 0x1f8c3ed83a307be 0x3d631687e501ea) (w 0x24ca4cbc1550405 0x26be30586110482 0x2a0e3f289a90fcd 0x23bc36e89970d55))) (q (q (w 0xe7411583ff0e1e 0x13ac2788047074a 0x108c21085b50b76 0xf7c3d187d90fbe) (w 0x2a1602a8176932f 0x1ae2543c89b0bfd 0x2a260c68111021a 0xdf2545c35f0d75)) (q (w 0x1a92546c89b1222 0x28f2547c3590a06 0x2a0c29e84210736 0x19545204a918fc2) (w 0xe941ce86f49527 0x13cc2878a20952b 0x1a342c285fa9443 0x17343348a910caa))))) (q (q (q (q (w 0x26f2548c7e50fce 0x28bc3c28a978a06 0x3d43f38a211522 0x1f6c1ef87e10732) (w 0x108a548c62d0fca 0x2976214845d14ba 0x1d9454cc4c31375 0x2a5c3c281af0fae)) (q (w 0x288452e853b0322 0x3d45488a930fd6 0x1f6c1ef87e10732 0x28863f6862d0fca) (w 0xccc3f6869d09dd 0x16d415087d502a6 0x14f413e89f90fa6 0x18cc31b87650fd6))) (q (q (w 0x122426989750926 0xe643ed83df1442 0x19a431687e50fc2 0x10ec2ff49f981ea) (w 0x28860d887411136 0x28ea548ca2f0f09 0x6c429d4a3b8a7a 0x108c043874108a6)) (q (w 0x29f454b8785145e 0x1f943ed83df13f2 0x35c23a4a9b8c5a 0x29f653e87e4953b) (w 0x1d943a0810513b5 0x1e1454fc1af0362 0x29f429d8191152e 0x1f6c54d87e708a2)))) (q (q (q (w 0x29f631687e513f2 0x14da54dc1e705f1 0x14442298aa18362 0x118c1cd87c49547) (w 0x2a0c29e89d3147a 0x1f941ef86690fc2 0x1c5c0a686b6954b 0x754044808b0802)) (q (w 0x1e8c3ec8a83031a 0x2a9e08287e507be 0x2a9a554c1f51199 0x136c3b287d7033a) (w 0x158430a87db154a 0x18b44fc839301ea 0x1c4784aa594fa 0x18da478c00b001a))) (q (q (w 0x75c2c04aa788c6 0xb841cd85851557 0x252c08989f70d02 0xe744d8494b8fa6) (w 0x12b40458089155b 0x270a557c18d0956 0x14f433085bb03fa 0xa8454089d30c6e)) (q (w 0xab418a88cc9503 0x18dc31f86610cfe 0x9f40ff846308da 0xd44199833509e2) (w 0xb5454087d502a6 0x1f7c3f087eb1296 0x1f5c3f286690c2a 0x172c29e85b49297)))))) (q (q (q (q (q (w 0x252c2cd860b146e 0x2a9422887db07be 0x3d43348a7d0962 0x18b43f289f90726) (w 0x18b621d842281eb 0x1f40c5494b810e 0x29f60ff88b093f3 0x1fb2540c1470801)) (q (w 0x25a43f340f581ea 0x15c417a4aa58fca 0x26fa559c68f1563 0x13445494ab58b36) (w 0x2ade23889a09527 0x291a55cc5cb0d3d 0x143c235878509e6 0x3d43f487e10732))) (q (q (w 0x2aee52687e4948f 0x2af629e85cb0b9a 0x183a55fc6650d51 0x9743528ac18b96) (w 0xd643514ac39216 0x187c2d7869e958b 0x186c2764ac789d6 0x1a8a3e6c6a30f9a)) (q (w 0x9f4311461b8c36 0x1f54565ca751593 0x190423584ed02a6 0x12aa566c0f50fd2) (w 0x2b462618acf820a 0x17ea569c1af0eca 0x161c5268ad58b96 0x2b5e3f387e312a2)))) (q (q (q (w 0x28f438b839b0f81 0x158430f853d0a82 0x2b4c29d842915ae 0x2b3428185010f0a) (w 0x1f7c3f087ed0c82 0x16b43f58a470fb2 0x1f0607a87e908d6 0x129a566c46b09d9)) (q (w 0x44420f89a1097e 0x13c40c4818b021a 0x2b663c2814715af 0x172c2e14adb95a6) (w 0x2b7e1b086a295bb 0x1a82570c6410a06 0x172c2f7823b1426 0x187c13e853d149a))) (q (q (w 0x17ba571c7ed0c46 0x2b9e2e48ae58476 0x1f8a570cae10fad 0x14fc1cd8ae9947a) (w 0x11ac1ef89970f8a 0x11e429d84290fb6 0x1fa452387e10732 0x1f0407a85450fca)) (q (w 0x1f6c2358ada8f83 0x1e8c3ef87c10322 0x1fac3f0839908f2 0x1fb23e0c0f50fd2) (w 0x11ac569878515c2 0x1a9c29a80f50fd2 0x1f063f58a470f82 0x230256dc02b0379))))) (q (q (q (q (w 0x12c456748c184fa 0x134c576c76515d7 0x1fa43f0839908d6 0x19fa3e0c7c101ea) (w 0xe744d04aef861a 0x2aea579c3a515e3 0x29742e5853d0b5e 0x19043ed86a10c3e)) (q (w 0x16be07a87e908d6 0x1972390c70f0e41 0x11dc03c849d039e 0x5e40bf815902b6) (w 0x24441a880f30faa 0x2b443b285af0692 0x117423587e10732 0x3d43f48a470a76))) (q (q (w 0x1fb43f587c10fae 0x187c51d867a8b5f 0x1fa42358aea8f83 0x16bc269876501ea) (w 0x2b622d7c7e10732 0x130c3b28a3b835e 0x2aee0c887a30fbe 0x6443d187df1475)) (q (w 0x2b6618b899c9477 0x1fb2575c66d0d51 0x28ec56cc76515b2 0x1f6c23587d71576) (w 0x177438787269477 0x1c742ca4abb8462 0x11e451d471d8d8e 0x3d43f487e10732)))) (q (q (q (w 0x1d922d7c7eb0b5e 0x46409c4a3b959e 0xe6c1d18ae8959f 0x2b843c24ae98fc2) (w 0x2b162818ac495eb 0x22c2574c53d15d1 0x63a57bc5d90bae 0x128c57cc9a1029a)) (q (w 0x297452783a5073a 0x1d0404387a30fbe 0xe8c2124a4f88ba 0x6041ce84ae95f7) (w 0x1aec276837b0df6 0x99c2eb86970d32 0x161430085fb045e 0x1924348868d05fa))) (q (q (w 0x1f7c3f38ae30c7e 0x11ac3ed87a30fb2 0x7c0868af095fb 0x293c0c684a715ff) (w 0x21c3d187df14ba 0x1d040d0845d0e82 0x11e43eb8afd08ba 0x11ac3ed853b0852)) (q (w 0x14d435380f50fd2 0xe642d784d1148e 0x17ea527c7ed0fc2 0x16143c14b018b9a) (w 0x1f9c1cd87e30af6 0x265c52e87c50a7e 0x293c3f2854507be 0x1a9c21487db08d6))))))))) (q (q (q (q (q (q (q (q (w 0x3d43f485350a76 0x16bc2688a4708f2 0x269a3c1c7e10732 0x18fc3c2869105fa) (w 0x1f5c57e8ae3145e 0x1fb43ed81910fce 0x140c561499788d6 0x2a7c3f687851222)) (q (w 0x1aa429889970fae 0x16bc2688a4708f2 0x1e0c0c887e10732 0x265e3ed80f50fd2) (w 0x6c43f3842d1141 0x1e142c2859b11de 0x5340a38a370d56 0xe7427887e302a2))) (q (q (w 0x11ac3e283a50746 0x265c3f2854507be 0x11e43d187d90fbe 0x1e0c2d787e10732) (w 0x1e0e3ed80f50fd2 0x11ac3b28109095d 0x1f8c3e983a3141e 0x1e0c35386650cce)) (q (w 0x16bc2688a470fb6 0x3d43f487e10732 0x1e0e2cd8a368b5f 0x1a8c17e863f0d21) (w 0x265e1a8837c9143 0x1f3628181490f99 0x16bc279851114a5 0x283e07a87e908d6)))) (q (q (q (w 0x291e0a3850309d9 0x1092527c6410fd9 0x21c527861f15d2 0x10a422984510e82) (w 0x16bc2358a0f0a76 0x3d43f487eb0fb6 0x226c5368764941f 0x293e0c881af0fae)) (q (w 0x294e3c2850314a5 0x51c56b84ff09d9 0x1f7c2358ad30f0a 0x1fa43f587db0f46) (w 0x13fe507819101ea 0x1e14507c1b1149d 0x144457a4a5d95c2 0x29743f384510a66))) (q (q (w 0x16bc3f586a71312 0x13fc3f680f50fd2 0x297613e834289ff 0x33407c4a6d8286) (w 0x182a561c17f02f6 0x149c3544ad78b0a 0x29ac23587c095c3 0x3d43f485af0962)) (q (w 0x1fa457086410a6e 0x1f044f24a6b81ea 0x182c2c2867a95c3 0x1f8a574c6410bc6) (w 0xf7c3e283a30f82 0x11ac5708ae90fca 0x1f6c2d78a6b0a5a 0x3d43f486410962))))) (q (q (q (q (w 0xb6431147c18fd6 0x19b44ce87d30956 0x298a4f2c64113ca 0x2ba429b87e509e6) (w 0x16bc23589e508a2 0x1a9c3f580f50fd2 0x1fb43ed87c10962 0x1f8447847c189fe)) (q (w 0x13ac20d851e91e3 0x22c37a49e5894e 0x19ec0fd859494d7 0x11ac4f245958cfe) (w 0x2bd623184ea95c3 0x2bf62e183d709d5 0x2c0e1c5854708c6 0x19f2582c15309e1))) (q (q (w 0x2c1e2c9860103ea 0x188433e85870a81 0x2c1c0e482b1056e 0x17642eb870f0e2e) (w 0x1324262869f0d46 0x2c1e21b8641143a 0x2c1c584c5cd0d3d 0x187a583c4f90c82)) (q (w 0x2c1c3f64b0b88d6 0x1f7c3ec87a30fd6 0x2c3639285dc960f 0x1a7c587c58512c1) (w 0x10a43f686410cf6 0x1f9c3f589290a3e 0xb1c1a14b07960e 0x2c1e4f08b069623)))) (q (q (q (w 0x1832589c38d1499 0x72258ac60f0796 0x2c4c5814b1786be 0x151c4e94b038a8e) (w 0x1142134b198cd2 0x744d086ab09de 0x1c5c2a184ad0ada 0x147c215870f11de)) (q (w 0xe8c4f2846508da 0x2c6458ec7e31637 0x16b4032838f076a 0x1e8c3ec87df0fc2) (w 0x27942318b070fd2 0x5c2134b1f9252 0x26c4590c3a5095a 0x147c02584310856))) (q (q (w 0x1f941ef84ef0b72 0x1e8c3ef85cb163e 0x1f8a58fc92913ca 0xed45268b1b0a8e) (w 0x1f7c2d6838b071a 0x118c3f487a30fb2 0xe8c0ea4b1b93ca 0x12c591c4270b76)) (q (w 0x1c5c59086ab008a 0x10c4215870f11de 0x1f941ef84ef0a3e 0x11b42328b1f1636) (w 0x1e8c3ec87df13ca 0x170a494c929160e 0xae43284b078a8e 0x24a258dc67b0d02)))))) (q (q (q (q (q (w 0xfd4210492993c2 0x5c35c49e187f6 0x2c7e21284210092 0x19a4032859d1155) (w 0x2c9e38b8540964b 0x2ca61ff83f50b69 0xe2a595c6bb0e45 0x2cb63f08b19071e)) (q (w 0x17ba597c3d70845 0x1724032823b071a 0x15f2598c547160e 0x285a599c583078e) (w 0x159a59ac6a711a6 0xb443304ad795ae 0x2ce604486f4966f 0x151c58384071499))) (q (q (w 0x2cf616182a89677 0xb7a59fc347068a 0x56c1a24b4184fa 0x2ba25a2c2191687) (w 0x1fac22884ff0962 0x2ba649487dd0b5e 0x28ea5a3c9850a6d 0x12ba51dc4b109b2)) (q (w 0xa2c4d083a30222 0x187c31184f10a82 0x140427e870f0e2e 0x1f041da815309da) (w 0x16b43d187d90fbe 0x1904562878515a6 0x24a43ee846b0fda 0x2c12562c7e90fd6)))) (q (q (q (w 0x1f942358b0587be 0x26ba562c7e9158a 0x2d2e2998b49879e 0x23ca562cac50fa9) (w 0xd441bd837d062e 0x1f743f581910fae 0xc5446848f39252 0x26cc1bd4b4d84ce)) (q (w 0x14cc3eb84d906a2 0x1f845a389850322 0xe3c49487dd0fd6 0x295652a87e2969f) (w 0x249412e89970fad 0x26145a385330322 0x2d4607a838f0fc2 0x118c1e28ad30a71))) (q (q (w 0x19a4596859d1156 0xe3c3f089850fd6 0x264c3b24b5381ea 0x14e425884d9095a) (w 0x2d4c3f183a31402 0x1f543f68b510a26 0xe3c3f08985071a 0x2b1449487dd01ea)) (q (w 0x18d416682f69327 0x35c06e800d03d2 0x293423a80330bca 0x2cb42ce8b331156) (w 0xe3c1c687e10a8e 0x2d561a887d696a3 0x287e25884d9143d 0x1e143eb85030465))))) (q (q (q (q (w 0x2d5429d81911402 0x1fac3d187d90fbe 0x8ce0a989290fba 0xf641f089ff1361) (w 0x8cc27984ef09da 0x2d443f183a3143e 0x1f7c4c986a702a6 0xed43ea87ed0f46)) (q (w 0x3d41c787e1130a 0x8ce49487dd158a 0x144c5008b490a71 0xe343ea87ed169e) (w 0x3d41c787e1130a 0x8cc49487dd158a 0x27fe23189d29327 0x16740a9854909e2))) (q (q (w 0xf7c4c986a7135e 0x1f844c282330fca 0x3d41c7838d0faa 0x8ce49487dd158a) (w 0x2cc459683d715e9 0x88c0f786ba9327 0x172c2f788d50bfa 0x150c2b58719149a)) (q (w 0x29541d185870a7a 0x1f7c2d689930fc6 0x1f543f687eb0f46 0x2b1407a838d0c2a) (w 0x8cc3f389290fba 0x173453b84ee91ab 0x23543f28aa507be 0x8cc3f387d50fda)))) (q (q (q (w 0xfb4004847491ab 0x150c52a8b31165a 0xe3430a87eb0b5a 0x1c3c38b8233071e) (w 0x14043ec87df09fa 0x3d41da87ed11aa 0x280649487dd158a 0x13c44ffc53d13fd)) (q (w 0x1f940a983df1352 0x13cc4c786a71402 0x8cc3f388f311aa 0x1f5456280f5071e) (w 0x1fb449487dd0fc2 0x1f5657487e88467 0x97435085cb0c25 0x1e143eb890b06e2))) (q (q (w 0x19ec33f81af0b0a 0x14cc0c884b109c2 0x1fac32087e1168e 0x23562d784510726) (w 0x13cc479c46b14c5 0x1f743ea87e511aa 0x1f5a3eac7e91252 0x14cc25884d915b2)) (q (w 0x24a43ee84570fd6 0x28062798aca91ab 0x1fa4320846b11aa 0x1fb411987d50fd6) (w 0x1f0429784fe8fab 0x1fac5698a5289ff 0x235623589290fba 0x14ea529c1111341))))))) (q (q (q (q (q (q (w 0x115c51d88d51402 0x19043ea846b09fe 0x8cc3f687eb0fd2 0x279a3eac9290fba) (w 0xf3c4df4a018746 0x19dc3514a3b8fc2 0x1d9450087e294ef 0x144c25884d916a6)) (q (w 0xe343f08b470a72 0x1f4c07a8457071e 0x24a43ee87d50da2 0x2c944f887e2954b) (w 0xf3c3b2860b0212 0x115c25884d9078a 0x4240c64ac581ea 0x1d043b28ad3810e))) (q (q (w 0x14cc28981b1035e 0x1f4c5528191158a 0x115c1c7838d0da2 0x24a43ee87d501ea) (w 0x115c1c68b4a954b 0x2b1649487dd01ea 0x14e454fc191153d 0x2a9456285131476)) (q (w 0x3d422b838f071a 0x28ee49487dd0faa 0x1e144d1c5031345 0x1f5c54c8765035e) (w 0x1e8c3ec87df0322 0xa8459a8636954b 0x27dc25387d308c6 0x5345294ac58d4e)))) (q (q (q (w 0x2b6627684af09d6 0x16143398ab90c15 0x118c4e9853d0ace 0x13cc56284b515b2) (w 0xe8c50f8aa50a76 0x1e8c3ef87e10fc6 0xe3c11987ed0fd6 0x1f5407a8457076a)) (q (w 0x24a43ee8a3b0d4e 0x16745a889ae943f 0x115c51d86a7143e 0x1f743ea80f5071a) (w 0x23543e047d59252 0x1fa43f689290fba 0x287e06e8a728f83 0x23544c784f314e9))) (q (q (w 0x1f04235862304fa 0x190411989290fba 0x1f063f587ed0fd2 0x12c426c89b31339) (w 0x173422c8a8691ab 0x1e1434c8a209367 0xc5c33f89a706f6 0x24a43ee87eb0fae)) (q (w 0x12c426c87650322 0x1f5a510c9290fba 0x11645278a3b951a 0x263c0c88a210a66) (w 0x1f543f387ed0fd6 0x24a43ee87c101ea 0x1e1448881a6931f 0x1f5c0d48a3a834f))))) (q (q (q (q (w 0x22aa0d4c7410f0a 0x69c51549118cd2 0x7520d3c7d70352 0xf7c3598a830d9a) (w 0x264c35287e506be 0x193432587e315ee 0x1a0433f85870b26 0x12c426c8765062e)) (q (w 0x1fac3d187d90fbe 0xed430a87e70fda 0x6a649487dd01ea 0x264c510c5cd0fc9) (w 0x231444d87e30bfe 0x6a429c842908b2 0x1f9c3f687eb0fae 0x28ae49487dd01ea))) (q (q (w 0x28aa51dc9110fc5 0x1f044c784f30faa 0x1fac4c78513141e 0xe3c1c687d50fce) (w 0x24a43ee87c101ea 0x17fc4558a208f83 0xf0c462889b0fc6 0x3d421484590796)) (q (w 0xc5413383789137 0x1a8c326864b15ee 0x27fc4d448ab8d4a 0x17ba462c3df14c6) (w 0x263e2e48a4d041e 0x2d1452a83ed0a7a 0x231646287e51326 0x26ca0d3ca0f034d)))) (q (q (q (w 0x2b8c29d87e50852 0x1fb4320846b11aa 0x23563eb838d0fce 0x1404082819d155d) (w 0x12c426c81a90eca 0x23543f4889b0a76 0x1fb43f587a30fbe 0x13fc35387d50fce)) (q (w 0x1f5c49487dd0f82 0x1d962358aca8353 0x23143f4489b8c82 0x144c45583491136) (w 0x1f843eb81a909e6 0x1fac3d187d90fbe 0x1f543f382330fda 0xed41c7838d0d4e))) (q (q (w 0x24a43ee87c109fe 0xe8c51d87e48353 0x21c211842507be 0x11641e583c30e82) (w 0x69c0d442338852 0x1f743f587d50fce 0x10b452441a79252 0xe342ce89ae8353)) (q (w 0x19ac15082f489ff 0x8ce11980f48e83 0x2b923e0c6bb0e61 0x1f562e185c90826) (w 0x1b6e36486db0409 0x7a23f5c7210b2d 0x226e2be857b0066 0xbec17c82c10555)))))) (q (q (q (q (q (w 0xbf42588690918b 0x11bc08684ae91ab 0x264e2d083989253 0x26ce28284b30a3d) (w 0x27fe2bd83c5146d 0x135626e84d50731 0x25da507c08914d5 0x103444f4a21892e)) (q (w 0x16844bb489f8922 0x178c3054a2b871e 0x293e2cf89769493 0x27fa52ac35106f5) (w 0x1b5a535c6650b36 0x77a36bc1dd0d6e 0x3641544a738daa 0x25da53ac341068a))) (q (q (w 0x293a543c38f0796 0x17dc3524a4f8cca 0x6443eb83611216 0x1acc36c8202951b) (w 0xe940a689a08db3 0x1f7c4cf8ad909da 0x12cc25c846b0f46 0x1fa43f684f915c2)) (q (w 0xa7c17d499f8fba 0x2b1618e8690954b 0x2b2e1b482930685 0x9da570c2d10cbd) (w 0x1e140d885c5046a 0x183c27985030a76 0x25dc2cd895115fa 0x16bc1c985e308a2)))) (q (q (q (w 0x69c4cf87e11456 0x9de3f4846b0fda 0x2b8e1c783930b5d 0xe7425780c5163d) (w 0x2b9638b87190e1e 0x7416d83e10dad 0x15ac21080c503de 0x2b942a083a3095e)) (q (w 0x17ec34b861f0c46 0x140c3c28a2f0c02 0x1f643ef84f309fa 0xb6e0d4846b0f46) (w 0x14ec5178a8d0f09 0x172c209840f0bf6 0x10cc20d8ad88daf 0x11ac27587a30fbe))) (q (q (w 0x12bc00b8424945f 0x1acc57b86ab073a 0x18042fd826704c2 0x192406487d7145e) (w 0x14f430f86250c8e 0x1e8c3ec87df0b86 0x13ac1eb84ed009a 0x293c2d786d708d6)) (q (w 0x1f844bb858505b6 0x1fb413b87e715c6 0x1fa42d6899f034e 0x191c21989a08b5f) (w 0x7456e869f0bf6 0xe8c257856b0186 0xf5c2d787e312a2 0x161416d84ed09d6))))) (q (q (q (q (w 0x1f8413b89770fce 0x69c2d687a30fbe 0x11ac3f6899f15c6 0x44c25742778fd2) (w 0x1f8c3e982db8746 0x11ac13b86650cce 0x293213bc1a70fd2 0x23cc3f445af8a7a)) (q (w 0x1f743f684f90fca 0x140c54846d784ee 0x185c34f48f389e6 0x2a0c2fd88f314c6) (w 0x173436b83df0fd2 0x166c13b87e50fce 0x1f8433289770b0a 0x1fb436b8ae3034e))) (q (q (w 0x172c1d18ad68c2f 0x14fc54189850b6a 0x1f843f686170fc6 0x9dc3f283df0fd2) (w 0x2ada13bc6d715c6 0x11ac512461788d2 0x23ce4c28a488daf 0x267c23584db15d9)) (q (w 0x9de3f48277034e 0x2b124cfc54713fd 0xd02517c6630cae 0x13fa524c2a1041e) (w 0x40c0c44a4f8792 0x2a3608c8a9a9507 0x249a548c2a10685 0x272c21384310856)))) (q (q (q (w 0xe8c1ef851f1642 0x166c1c587e30fca 0x69c3d187df079e 0x118c50e87e704ee) (w 0x12c43ee84f913ca 0x267c1da8b1c924f 0x1f643ef85ad0716 0x9dc33186150f46)) (q (w 0x1f744f28463034e 0x1c5c591499f8962 0x26c4387804b008a 0x2c844e584310856) (w 0x267c3f283df0a3e 0x13e44f28465124e 0x18543d187d90fbe 0x249e25887dd04ee))) (q (q (w 0x18da4cfc4371601 0x1fb24f2c6570536 0x10a44b04927924e 0x2a6e27c851f0d3e) (w 0x17ec3f285cb1605 0x166c3f38437133e 0x13e413b81a70b0a 0xdd43eb4ab78fba)) (q (w 0x2b1621b86010a46 0xe2c231862715f9 0x18a450987d68717 0x2c5452688f1046a) (w 0x195c27c838b071a 0x1c3a313c277034e 0x13ac25c84b307b2 0x18cc38b8463094e)))))))) (q (q (q (q (q (q (q (w 0x14f430a85ad0a86 0x11400c86f49427 0x119423684310856 0x298c39f89cb084e) (w 0x2b5e1d184f907be 0x1f9a1c5c5a10715 0x1a8c2e5838b158a 0x1f94509863f0d3e)) (q (w 0xe8c2b3856b15ae 0x1f7c2c28ab70fc6 0x9dc33187a30fb2 0xe2e3ee84f9034e) (w 0x69c13b86630d19 0x162c57b4927924e 0x150c3eb856706b6 0x26cc25c870f0e2e))) (q (q (w 0x1f9c21b8a1d0bae 0x1e8c3ec87df0c4e 0xe8c2d686a30c2a 0x172c13b8b030fc6) (w 0xe2c493863f0d3e 0x281a313c7dd09f2 0x172c54d860b093e 0x17343f384f90d3e)) (q (w 0x189c3f283df14c6 0x13e4493863f0d3e 0xe2e3f6838b0fba 0x189e1cd83a31475) (w 0x1f6630585e511e1 0x14f43eeca670c65 0x161457183a30ace 0xe2c07a859f0fc6)))) (q (q (q (w 0x23c60d382770cc6 0xe8c34f8abd0acd 0x1f8c2c287ed071a 0x9dc1c580f50b3e) (w 0x23c6478863f034e 0x13b2493c2a1142d 0x22c4d884af030e 0x189c210842507c2)) (q (w 0x1a7c2eb85cd0fca 0x1fb41da87a30fbe 0x135c478868d0c7e 0x9dc331838b01ea) (w 0x16bc2b347a3834e 0x1f943138b030fc6 0x1a7c2e585cd0be6 0x1a3431f87ed071a))) (q (q (w 0xe2c07a84d711e2 0x1e8c0d382770cc6 0x195c3ec89ae8b5f 0x1f9c4c285a10d1a) (w 0x2b8c33187e10b5e 0x9dc07a84d7071a 0x14ea2d7c1a70716 0x69c26b8a9f0466)) (q (w 0x3d4281878509e6 0x16bc3f682770716 0x69e1ac87cc81eb 0x86a119c18109d9) (w 0x1b1c37142778476 0x183a2d7c26d0717 0x226a313c5e504ea 0x1f6a371c693063e))))) (q (q (q (q (w 0xb1c51c40f581ea 0x129c00f83aa8f0b 0x99c35d47a38956 0x7642b447cd84c2) (w 0xabc46647d98b1e 0x1c3c397864e8fbf 0x1f8631f87dc8e5f 0x1cba3e0c7c10c9d)) (q (w 0x1a9434f82bd0906 0xb7408a81de8fc7 0x1a143ee411585be 0x1fb62a487c88fcb) (w 0x29ca478c0270079 0xa941a34a0783de 0x285e373828c9427 0x127249ec2a11279))) (q (q (w 0x8042dd4a398cba 0x1a042fc837e9477 0x11ac25545f98a4a 0x29ce23584f094cf) (w 0x11ac2534a9b87ae 0x2ade2c38600953f 0xe6255ec8cb0685 0x125c5704ac5892e)) (q (w 0x1a3c249865e95af 0x2b7633386a895b3 0x2b86326864b15ed 0x1a4a571c40b00f1) (w 0x151c51e4ae58cce 0x2bb6476867c95d3 0x2bd601780d70379 0x201257ec2130689)))) (q (q (q (w 0x8541a34b03862e 0x2c762a385c8962b 0x95a58fc3590d49 0x164c57b4b2383fa) (w 0x53c35c4b258b22 0xd6c1bd4b2d8296 0xae43514b318622 0x1ada59ac35b06f6)) (q (w 0xe625a4c14d02a2 0x14cc5a5c5110a1e 0xd2c187837a969f 0xd14161834696a3) (w 0x2d561a7837c96a7 0x1fec006800b02c1 0x15cc12a4b57800e 0x124c24486328ae7))) (q (q (w 0x2d6e048825896b3 0x95a5aec53d0af5 0x8541a24b5f84e6 0x2d8e2a38b5896c3) (w 0x18325b2c27104ad 0x122423a495b92b6 0x2d8e3348b6296cf 0x9625b4c21f04a9)) (q (w 0x122454e4b6b84e6 0x152431d866e953b 0x171420483ec96db 0x1fec5ab4b6f8b92) (w 0x2dc6152834296af 0x3ae075815902f1 0x2dce0bd80cd02fd 0x2b9e583854715cd)))))) (q (q (q (q (q (w 0x2dd61a280d90681 0x5dc0bc824300f1 0x2de60a3818a96ef 0x25da510ca210d19) (w 0x18fc30f497794be 0x247a5bec68d16f7 0x182412b4b7f84e2 0x2e0e161836e9703)) (q (w 0xa9a5c2c0d50381 0x2e1e31e8633058e 0x2cfa5c4c5d50d41 0x78c17c4b8b8426) (w 0x6fc0de825a971b 0x2e460f48582971f 0x9de2e482770b85 0x188a5c9c3cf0b01))) (q (q (w 0x172c2e34b95850e 0xa1c16e4b9787ae 0xe1c2a8893a9733 0x2e7612285ee9737) (w 0x2e7e015802d0b05 0x26e25d0c59b0af9 0xd5419849b98852 0x9240054ba384fe)) (q (w 0x2e9e29f8620974b 0x17225d4c5a10c15 0x1802204c5c50812 0x85407a4bab8876) (w 0x20940d18746975b 0x198c5ac87dc975f 0x20640a2879a9763 0x2ed62f285c49767)))) (q (q (q (w 0x7045cf825700c9 0x9142e4834500c2 0x2ed44bf85c50482 0x236c16089e3041e) (w 0x156c31a80dd0d22 0x198c3198bb10d1a 0xc1d88b9080cb 0x1d345d748db87da)) (q (w 0x1941c787dc8e9b 0x10dc21140658cc6 0x17145ce8344975f 0x1adc36e4b9d8812) (w 0x1c38a4bb18406 0x9525dbc8730016 0x6f40058007037e 0x2b6a5dcc00b000e))) (q (q (w 0x2b6e12b825500b2 0xd141038b75040e 0x84c0df4bbb840e 0x2b6a5dfc345177b) (w 0x345dc4bc196ea 0x2f065e083449773 0x1c005800d0f61 0x9c456d4bc39052)) (q (w 0x78408c82fa978b 0x18d424688d2978f 0x184420789329793 0xf409c4bcb8c1a) (w 0xd1c11b8342979b 0xb041728324979f 0x2f4e336858297a3 0x160a5eacb330761))))) (q (q (q (q (w 0xe8c4154bd78a8e 0x2f6e2a3857c97b3 0xd025eec54b16dd 0x122c23a4bdf8592) (w 0x96c105894697c3 0x81c4ae834497c7 0x2f7e1608bde97cb 0x2f9e21c84491099)) (q (w 0x2fa627c84fb0f41 0x18425f5c1e104b5 0xf7c2104bed930a 0x2fc61ef842297df) (w 0x144a5f9c963109d 0x1fd25fac5351312 0x14fc3fe4bf78746 0x2e4208807a97f3))) (q (q (w 0xf644d84bfb8162 0x8545b74bfd87c2 0x300610a85c897ff 0x2a9a5b6c66916d9) (w 0x15142bf4aa78c7e 0x156c51b4c038cd2 0x144a602c5590722 0x24aa603c38d071e)) (q (w 0x19a42a4492b97d2 0x2dd431d8637042a 0x9625f4cb7101b6 0x94a604cb9f03ca) (w 0x11641cc4c0b8122 0xbc12c4c0d88a6 0x30465c28c0f8052 0x304e35382f905ea)))) (q (q (q (w 0x169a60ac20b1769 0x169e3478691079e 0x197c249838f144d 0xfec5344a278b4e) (w 0x17ec11681f5056e 0x29a62fe86a10d3e 0x2d7260bc39308bd 0x17c1a14b5d8736)) (q (w 0x306616382d11386 0x306e11d824104a9 0x17f260ec4370a45 0xec09c4c1f8b0e) (w 0xe3c4c284fe9843 0x309603e82569847 0x13ba613c9850a65 0x116c1cc4c2987be))) (q (q (w 0x30ae1e785aa88b7 0xf144884c2d8d16 0x1423a4c2f879e 0x130c5774c318762) (w 0x30ce17c82a695df 0x30d62f1859d0731 0x15b261bc06102c5 0x130c3b44c398a7e)) (q (w 0x130c3b34c3b903a 0xf2c2d54c3d900a 0x744122891e987f 0x310e104825a9883) (w 0x2e061e58b8114bd 0x31161c7839308c1 0xbd2623c3df1119 0x12f442f4c49858e))))))) (q (q (q (q (q (q (w 0x16c12a4c4b8ef6 0xbd406a82aa989b 0x78c48f4c4f85f2 0x235e10b88d698a3) (w 0x2392626cc4d04b1 0x18f2629c38d136e 0x64c5414c558cc6 0xd141098b8498af)) (q (w 0xe743f54c598686 0x270a3f5c5530702 0x10dc3fa4c5b842a 0x9401e4c5d9002) (w 0x3186078814098bf 0x502631c4d50642 0x31962d483cf07a6 0x2b8a2a5c5590a95))) (q (q (w 0x15742f64ae380ae 0x290e3338a428bdb 0x278a075c36901d5 0x82c5b249e3801a) (w 0x1cde2ac873698cf 0x28aa493c66b124d 0x64c5404a2b8722 0x2e6e0dd8b9a9503)) (q (w 0x274a61ac55d1869 0x155c397491b9236 0x274e0db8bb08e5f 0x1faa2d3c9210b4d) (w 0x74c63147eb8746 0x1b8e33286e29763 0x2ba257bc55515ed 0x154c5924ae98cd2)))) (q (q (q (w 0x2b862aa8ae0964b 0x25a537c55314dd 0x47a04ac0950006 0x2fa204bc11d000a) (w 0x7445bf411d854a 0x2dfe0048b8a823f 0x1b0635886c10119 0x2e2e24686610c69)) (q (w 0x288a5f4c1e11189 0x288e48886690a8e 0x15a2631c40f08bd 0x15d40f64c698a7e) (w 0x8ec10f45758066 0x1aa2635c255189a 0xe344994c6d8a96 0x31c61d1856a98df))) (q (q (w 0x31ce03e81d704b1 0xfb263ac7190a85 0x15745264c77880a 0x31ee2ac8c79872a) (w 0x31f62ad855d0c19 0x31fe42983a31109 0x169a637cc6f0b51 0x72a640c66703c6)) (q (w 0xa5c1518bc30412 0x15f459985aa9907 0x16141cd8904990b 0x22142c38898990f) (w 0x322e3e487dc9913 0x17142e180630435 0x77636a81dc991b 0x3e22cbcb2b0b2d))))) (q (q (q (q (w 0xb1c17b46d58936 0x2e32595c6670d1e 0xa5c17a4b8d8cda 0x171420485ee991f) (w 0x22042c388949923 0x21f42c3888a9927 0x325e0068b8e992b 0x1c005800d0e65)) (q (w 0x2f542c14c9990ee 0x326e1ef84f097ab 0x2f0264ec3df0b75 0x82c12a4c9f842a) (w 0x328e06983429943 0x21ea652c2a11791 0x329e43b88730c82 0x1ccc4738641176d))) (q (q (w 0x329c003800b001a 0x329e5ba873291cf 0x70a654c2150b89 0x1564003800b001a) (w 0x19b40f18c849957 0x32be14989e2995b 0x223a658c00d0379 0x1bd2659c8930c82)) (q (w 0x89c36c4cb58b9e 0x1bbe36586ee996f 0x57265cc6411009 0x32ee5ba834500c2) (w 0x1ffa65ec5870cf9 0x32fe2e585cd11fe 0x18da135c38b04d5 0x24412d438b8cd6)))) (q (q (q (w 0x330e0ac833e9983 0xa843a0802f05ed 0xbc65782f6998b 0x33263e686fa998f) (w 0xd02665c20704a9 0x130c5334ccd8692 0xac01482f8999f 0xf2c1e4869299a3)) (q (w 0xd1c02c895c99a7 0x8f46264cd58682 0x3366069834699af 0xbda66dc29f05ee) (w 0x172c2fe4cdd81a6 0x324412085c499bf 0x77636381dc99c3 0xbd2363cc6f1795))) (q (q (w 0x338e3368c6f83c6 0x2a9e2768aa70d45 0x2bdc59284bf0cf5 0x339e14382de99cb) (w 0x32aa674cbdf1955 0x343b14ceb863a 0x1dcc00387730016 0x33be50f863699db)) (q (w 0x1cd2678c6a71811 0x21ac006800b000e 0x33d604388c299e7 0x6fa67bc20716e9) (w 0x1ed267cc00d000e 0x211c006800b000e 0x1c86390859899f7 0x148267ec3df1085)))))) (w 0x33fe42f877b0996 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,657604719695413264),(50,9187577560622870315190),(74,11678122127),(75,12215058583),(117,8117409665079062012051),(122,174),(138,10847144913293225115688),(142,9003105586046356021395),(143,9150670557827942441133),(175,12483526811),(176,819735405792378934),(211,68727194738717),(212,563012082808250445),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(228,14905419600110310195234),(229,95117554827398),(230,99515601338502),(234,194621209362531),(238,247604330274300416515931127814),(239,1324114368224616454),(244,100067236438150),(245,126455515504774),(246,126456052375686),(257,1342104577746755594),(258,1342130966025822218),(264,544997684231815238),(269,837765199746654346),(270,1053937981860438154),(271,1053944578930204810),(272,1053944579064422538),(281,50583038074903),(309,247607352588871973286095110160),(315,8670987639222433071242),(326,11289668611578937106450),(327,11289920813158069854226),(328,11289920815357093109778),(339,837769598330101906),(340,1089971177462849682),(341,1089973376486105234),(365,56630352404535),(396,614054529363309102598229131288),(453,1099011913835536562),(469,12027736546106405347334),(499,262466865186225991416331452422),(512,2147696665),(516,129207784546474),(557,8892357580805304320145),(582,1108019114164265138),(618,1121521666105114777),(639,1085496168560591049),(672,194620672491619),(673,194621209395299),(674,16242262243),(676,15705358563),(677,16577749175),(678,136355885326525),(697,9113741038131101425834),(698,128106460790951),(714,108807788399861599707005000),(715,2434149150677748454006948261855266),(716,13282196226605859799080),(721,68725986951200),(722,136355549880550),(723,9187586568372216447160),(724,136355080093896),(725,136355549880520),(727,277328793864097631546246447120),(734,9596829718),(750,13429734148749316948012),(751,2515288693821595256373964144181282),(752,13429788193594314162220),(757,131957302051020),(758,130307833176236),(759,131957301805228),(764,36574175444400737622622240),(779,284756435243643170799032221702),(781,4612203982967640916019),(787,1085496716772614289),(790,508950193568358414),(807,13724918087124272185396),(808,13724936101522781667380),(809,13724936103172250435636),(812,56630218186826),(814,136355885498548),(815,134706416484532),(816,136355885252788),(853,14351864145614343323654),(854,563016481592983602),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(863,3186959),(864,193138594659002634868287946758),(865,2269453),(867,74962293214232306819399852),(868,14647165183078376472610),(869,14794739135668052885538),(870,3187043),(871,3187015),(872,16309272759),(873,3186983),(874,1103480874954039442),(875,63228831531087),(876,247605539200120032794440384522),(877,262473513392650549699564290058),(879,3350827),(881,75264192600716640590872729),(882,3186995),(885,3350835),(886,846779546028261515),(887,11695686131284848214050),(888,3350845),(889,1035908187906162790),(890,2028448957264014187361744988487686),(891,14647165200672710262850),(892,544997684231815247),(893,15052993570294320398402),(894,3252579),(897,508966138433773641),(900,3285329),(903,14942313105852063088706),(904,3285347),(905,3285353),(906,1089951383434608754),(910,2271889873848535090615370251567138),(911,1080944184179867760),(912,2434166482744992868098160277864488),(917,702641815480746012),(919,297140974714950986839901093940),(921,1116972981198831736),(922,1053922586415644778),(923,1090000867430719627),(927,58830784954447),(928,1094477526137757862),(934,15033565217),(945,684627416971264024),(946,842241857580589148),(961,9187586566722344992968),(962,134702725243034),(977,12027736551604634632264),(978,16309346526),(980,792729753295634571),(982,837749804301860922),(984,80273610948672),(986,80273610948686),(990,14942407690241203339330),(992,2434178864865468816020628893401122),(994,45085278945350),(996,1108019114164330709),(998,123616834470152191827386402),(1000,12081004668),(1002,1080993118353596618),(1004,544992186337779753),(1006,1108019665061036244),(1007,282280554205729115229634494482),(1008,1108019114164256885),(1009,20771621605574722358532351492748804162),(1010,75264709163597748948902100),(1013,36271648783040158756298792),(1014,9076892587632847724757),(1101,9076843046387410452654),(1102,6980165667),(1103,125359158403281),(1104,75264709041941176388124729),(1105,9150621011627119288416),(1106,3959685142),(1107,102816283074587),(1108,123157785346075),(1109,20771641885506027784754795814830178338),(1110,544999334170386520),(1111,126456320278555),(1112,2028448957264014187371642338213922),(1113,1026940026280878283),(1114,1058448728514674830),(1115,9076626847213594812551),(1116,1094478076094898346),(1117,3959873568),(1118,8855139778499468304443),(1119,9076626847213796139155),(1120,1107986675684237335),(1121,3959685134),(1122,74357866968201516813566098),(1123,4464621021529240969264),(1124,9076843046385531347079),(1125,1094477525801844870),(1126,282280554095039643588122443794),(1127,544971292731129894),(1128,562985691509096496),(1129,136355885252793),(1130,1121531563520761913),(1131,1062978716488294539),(1132,1085496714558021771),(1133,609136323133337007339762794670),(1134,725165861937872960),(1135,1121528814205984944),(1136,2028478670243140771177216585777168),(1137,9076843046387410460847),(1138,8892344075504450085024),(1139,1117025760575848565),(1140,1040432131049119914),(1141,9076838516396282732694),(1142,1117015865104793657),(1143,14315123807345938333762),(1144,109962371137673),(1145,72846451646456524242059469),(1146,9187573042176412975271),(1147,1108019114365698226),(1148,135256239546546),(1149,846779546229497995),(1150,103366643826827),(1151,1062978718233223343),(1152,1094504467595583658),(1153,1121524408642306150),(1154,1044962120432017583),(1155,1040432130981970062),(1156,85766269542459),(1157,562985690770702365),(1158,8929061886975671803965),(1159,16241025088),(1160,1094503917638443206),(1161,544997684231585830),(1162,43985163255822),(1163,8634085096041432768608),(1164,116560246309013),(1165,9150693079674101858514),(1166,842269899086741643),(1167,9150670557827942875312),(1168,136905708314808),(1169,9076640358562769608851),(1170,132505715417264),(1171,8966153550553824026798),(1172,7718092819),(1173,15033663581),(1174,129206173802669),(1175,131957301846188),(1176,136351858475181),(1177,130307833036972),(1178,102816753819802),(1179,9187586568370404130969),(1180,16616688732438838669006218255830958086),(1181,2028404384168011861222355525255174),(1182,1094477526070411325),(1183,119306676412550),(1184,1053908840372183095),(1185,1117021357562339383),(1186,1053944579265749130),(1187,8633913992245169733770),(1188,1116976274834137143),(1189,62127709175825),(1190,563016481593065532),(1191,4464634540573453688881),(1192,16242229475),(1193,129207784136843),(1194,129207784038539),(1195,544971292731113504),(1196,1058448728581857422),(1197,8892375575410322546830),(1198,103915594293390),(1199,517946946456313882),(1200,132506722107501),(1201,66528306159694),(1202,128101225529400),(1203,131953073455153),(1204,563012083009683516),(1205,1116927895785627673),(1206,563012083009585200),(1207,702630265642000443),(1208,131953543487632),(1209,74962293209726508034818248),(1210,1121521666642092236),(1211,5050929130957461902451834711867592),(1212,66528238567449),(1213,1053968764360220736),(1214,1121531561642492009),(1215,616568497505117774933978185928),(1216,37783396497502685851615297),(1217,126455515504777),(1218,1085492869623087313),(1219,9187586567272167833812),(1220,1013431976446238880),(1221,9150598492535645274264),(1222,1094477526070542490),(1223,8855495625551522644155),(1224,14564253830),(1225,9187564044325960188108),(1226,1094477526070509718),(1227,562985691509030944),(1228,1094498968359362743),(1229,9076626847213997441171),(1230,563016481593032760),(1231,4612194984016132972623),(1232,247613398214211335395356065798),(1233,309521583517061521460642988061),(1234,1108012515953549478),(1235,562985691307573277),(1236,563012083009732682),(1237,1121528813870252208),(1238,414375701240823823),(1239,1085496168627699916),(1240,30226207992195121533763590),(1241,68725986992208),(1242,1121530463204991160),(1243,1026944424662892697),(1244,132502963167313),(1245,72845455022300008735309849),(1246,58830046748701),(1247,8892384613399460028624),(1248,69823878608786598065922194),(1249,134702725243050),(1250,32437740740630),(1251,702645114417455128),(1252,62871522110311706454532236),(1253,68725986902042),(1254,5906251831),(1255,8966176068551893532811),(1256,1107994922089635975),(1257,19949416044135956002979846),(1258,66525151305750),(1259,57181517660239),(1260,9076748444953826705555),(1261,43432856961041),(1262,68725987016736),(1263,436897547668758560),(1264,51132592922694),(1265,125356406628524),(1266,9187586567820447015093),(1267,48383209693209),(1268,16712098014),(1269,3959685145),(1270,74357461319975881103687815),(1271,75264709168105747360973009),(1272,56630755057686),(1273,56630218186769),(1274,121502545149984),(1275,5906153527),(1276,9596829722),(1277,1067482319471329453),(1278,43432454307847),(1279,1108013067185963225),(1280,463919145432834073),(1281,1013431976244936864),(1282,8302034751047790174353),(1283,1765467132310904838),(1284,562985691509047338),(1285,3691249678),(1286,43434400546833),(1287,2028448958170856153064497570005007),(1288,292766415130460189),(1289,1094477525197996179),(1290,6174621755),(1291,14757656497436332810258),(1292,1085497266327126161),(1293,1121528814205984976),(1294,508960090381549647),(1295,1053958323832209555),(1296,75264709159093599699968216),(1297,1094503917638443208),(1298,56630755082319),(1299,616568497431330798639139717300),(1300,3691249690),(1301,9187586567272771813577),(1302,1022383643450728518),(1303,1121529912375042229),(1304,9187586567821520724149),(1305,112163810771143),(1306,3758546994),(1307,1108013067185963208),(1308,614091407615175588478832771220),(1309,481939041164943371),(1310,614092617278932528298211213510),(1311,4027015210),(1312,1121530463808970968),(1313,1121529911972389045),(1314,2015456),(1315,8389279773),(1316,8966176069101918019757),(1317,73752592536779443454320793),(1318,129758144512204),(1319,1085496168560664777),(1320,98414411309081),(1321,247613398214211335395356106770),(1322,562985691509096480),(1323,43432856993809),(1324,43432857018385),(1325,1107986675685277831),(1326,103366643630131),(1327,131957033582792),(1328,32437270921233),(1329,58830046773327),(1330,1085489020191482032),(1331,7718240278),(1332,170160459558587824708729868625326983553058),(1333,1121528813870399705),(1334,103366642786331),(1335,2454431560583041301546289728946210),(1336,8633918497494601515146),(1337,7718125594),(1338,8929070911221921120426),(1339,4612231004565807792185),(1340,11326598117525976858630),(1341,2454419176951112886143465881403426),(1342,145657470096019569166547312004427082432546),(1343,3691249693),(1344,237593),(1345,30238717460505),(1346,66497229585940075653529739),(1347,75264709159091399871307977),(1348,15089733908563664945162),(1349,1012672734756945604285477224482),(1350,9076838516946373910663),(1351,68726724976669),(1352,1094478076094898330),(1353,9187573055923462873301),(1354,2028448958170856148560897942634506),(1355,68726658031645),(1356,8892267458775312760857),(1357,13624041498),(1358,14564352151),(1359,7718240326),(1360,8302034753246813462673),(1361,1013431975707648145),(1362,9076640358011872919699),(1363,74357903825628976409706522),(1364,2312442300053332916468614301057042),(1365,1108013067185733671),(1366,247613095982760934787933880326),(1367,30226392473148856534827030),(1368,74357535129494363737350322),(1369,616568497505077240885111349426),(1370,75264524655623515829674192),(1371,544997684231667760),(1372,130300517449820),(1373,2271899778577775247328590166507581),(1374,8965964399367460831366),(1375,16711999710),(1376,132505111232621),(1377,544757697290793403921059741836),(1378,1103507267864068296),(1379,4612208499213262880850),(1380,98414076256338),(1381,842273747780214938),(1382,7718273050),(1383,65288746488181016082055303),(1384,8120844313),(1385,355814609279721489),(1386,130299712045136),(1387,134706416558269),(1388,75264709159093598961467572),(1389,792729753094414482),(1390,16711925943),(1391,563013731270271005),(1392,2535600817311215543840439949131810),(1393,111611974123661),(1394,1121523865061097655),(1395,8966198612941531087050),(1396,614091710584585833374241325254),(1397,15503966391),(1398,74961665777173691131297888),(1399,66528238559257),(1400,247613398214211334845600251910),(1401,30226244899195719585644562),(1402,116009685147786),(1403,2535581007851665260734022372622370),(1404,2028448958170819259558757159518214),(1405,56630218186766),(1406,846779546028163211),(1407,30226244899195719585644567),(1408,563012083009781840),(1409,9150404751430072582169),(1410,58829375660091),(1411,1094504467595583690),(1412,563013732679901276),(1413,7785570402),(1414,14610325769466728251436),(1415,132505110683753),(1416,1103485275349622938),(1417,129758144512201),(1418,1058448728716075162),(1419,1000293334364091801536485982242),(1420,74962366992199753001500882),(1421,112434676561689027271131220),(1422,1094503917571096746),(1423,563009333223710749),(1424,48383813828615),(1425,96768768458795),(1426,2535600816102142132265419658395682),(1427,222108463186019),(1428,58830449516621),(1429,9187523484988258820246),(1430,15089733922307694616582),(1431,111605799575566),(1432,563016478237302816),(1433,1108012517094400166),(1434,563000535318700064),(1435,136355885252797),(1436,16617053865335653605904364093481017350),(1437,1094504467595583709),(1438,1089975025887764626),(1439,8929066404872709161106),(1440,98410049232918),(1441,846779545692643467),(1442,1058449279075721355),(1443,72846193360510996046315680),(1444,1823994135250690054),(1445,1026944424931295389),(1446,4612231016109069262889),(1447,68917073752784910748811421),(1448,292766414929133593),(1449,102816485294234),(1450,292766414593589277),(1451,100067639132214),(1452,1108019114164297941),(1453,792729752825897095),(1454,1108013067184922695),(1455,1085463728873414798),(1456,1058449279075868826),(1457,1094503917571219669),(1458,1085463729074946190),(1459,14564352146),(1460,70729023428980979902234762),(1461,1085463728604979342),(1462,614092919658015431038170742962),(1463,129207784259722),(1464,1094478076094660755),(1465,8117414157133615882380),(1466,103366643761299),(1467,544755278406032920444406988938),(1468,2147721230),(1469,134697892724818),(1470,75264709114048799748931666),(1471,8929066404873044705419),(1472,8597218681173656813710),(1473,103915862720668),(1474,98416425255046),(1475,74357904041848494076903570),(1476,563013732276863021),(1477,9150693079674101596338),(1478,1040432681274695830),(1479,788210208669253766),(1480,74357461319984127709397126),(1481,9076838535089524097190),(1482,522480784196984887),(1483,129204025663563),(1484,517946396499173414),(1485,29922832695026112912244742),(1486,8855495625550381531290),(1487,1108012517093924999),(1488,9187586566722344992934),(1489,562982392705753130),(1490,584376614251204040031495880843),(1491,522480785875066930),(1492,1121528814205796553),(1493,508963937799503889),(1494,15772115115),(1495,508960089509019662),(1496,75263159357832243644145800),(1497,1080966175620202523),(1498,1085496717980573866),(1499,1089970077414080626),(1500,1026919682899566764),(1501,846779546095444141),(1502,842269349062525062),(1503,6936818041062713081990),(1504,846779546095444138),(1505,12081004608),(1506,8892118868581959295122),(1507,9076622340865188372615),(1508,9150693079674101637298),(1509,1085496168627437740),(1510,534850549165912247018506551430),(1511,102816283992218),(1512,136351858450599),(1513,1040455772025577638),(1514,1108012517094113414),(1515,9076892588182670459046),(1516,126449139376192),(1517,9076892588182737838246),(1518,9113750043681558446218),(1519,102816753819818),(1520,14832787602),(1521,6862977020473640075402),(1522,842269349196808334),(1523,131947905556497),(1524,609139646203506830684535799943),(1525,824254950485901447),(1526,8892375604000980631728),(1527,58829241442374),(1528,58829241442318),(1529,133049028091982),(1530,8302034751048058667164),(1531,100062470922294),(1532,8486321992267675230262),(1533,435806883542358030672054009992),(1534,30226208005707572233650182),(1535,1058470169796796554),(1536,1058470170803527855),(1537,9113745542284175786150),(1538,16510673125),(1539,14832705692),(1540,9076838540035648512135),(1541,6494042137350181625991),(1542,1026944424327389329),(1543,96768768532615),(1544,806241102067851402),(1545,67404403669590202182320266),(1546,1085496717980590253),(1547,1008923428546740368),(1548,134702725243019),(1549,130303873360038),(1550,508960090381475872),(1551,544997684567400496),(1552,65289410570967669760229521),(1553,8892384612849704247497),(1554,96768768688143),(1555,72846193360510996046348500),(1556,58830046748698),(1557,136355549880537),(1558,131957033476281),(1559,1094503917571219657),(1560,116562394153159),(1561,609122721168231740982466625682),(1562,8892398125847945208020),(1563,111612913737874),(1564,517972787932479526),(1565,1116994972370542650),(1566,1116992773347287094),(1567,136355549880529),(1568,9150670554526656102573),(1569,788225053686874251),(1570,131955691233424),(1571,128651182596171),(1572,9076901567341157327014),(1573,1089994265327452249),(1574,96768768655499),(1575,74357866968202067710476454),(1576,614091105974070521880817033383),(1577,72846193360510994770821273),(1578,1121529913046352050),(1579,30238516133913),(1580,6936818041062713122950),(1581,1103511113872875695),(1582,1080963972637270070),(1583,109961297395849),(1584,65288783476248604570755208),(1585,1067476271016509584),(1586,74961998034774437586477204),(1587,1085496714558021774),(1588,517972787999858726),(1589,8744810635517526139046),(1590,15235530935),(1591,9076838516946374115503),(1592,57181517504550),(1593,96768767614991),(1594,224308023345251),(1595,14027415690),(1596,15772459234),(1597,1925349),(1598,16175112368),(1599,15436054599),(1600,75264635363083714307678375),(1601,73448995856160252102754368),(1602,9150693078025170075814),(1603,1040432130981437511),(1604,1117019159747502185),(1605,1108019665061036253),(1606,8707921672960638042284),(1607,9076892560141902586022),(1608,1080993118353195178),(1609,9150675058121249792105),(1610,9150639029324163661929),(1611,68915413334124900717248646),(1612,136351522848888),(1613,58829375660058),(1614,58830449401898),(1615,1058449279075877039),(1616,1058442681200779430),(1617,846779546229465235),(1618,74962477708690240747020471),(1619,74960337634145321691955320),(1620,1062978719843836079),(1621,15235186860),(1622,9150666051479267631279),(1623,1026923531660058796),(1624,8412526040113690525830),(1625,1090003059340124272),(1626,153825742750172195952898288657786420150278),(1627,247606446115881701447854997514),(1628,9150404784419448447030),(1629,914334090999971996),(1630,544999334170386488),(1631,500184299868763656465291255862),(1632,788223404419457159),(1633,6936818042713054355603),(1634,9076892561791237152903),(1635,609135415000036175628993880199),(1636,18777373889419200718953653516160606242),(1637,842269899086995622),(1638,102816283967549),(1639,66528171204630),(1640,1107986675684991111),(1641,1121531561172869304),(1642,6899884020519922909323),(1643,851276548451647627),(1644,842270998262898835),(1645,9076640358562769748115),(1646,9076626847213796155539),(1647,130299712045104),(1648,1080993118353236138),(1649,1040432681274720431),(1650,20771641892937597656624166709823340578),(1651,517946396499173398),(1652,1022419932166848682),(1653,1121521114201645228),(1654,98967590469656),(1655,609140252769575152581956976787),(1656,8523413698176957669511),(1657,128654941454442),(1658,43434668982289),(1659,846779546028318867),(1660,1026919682631098506),(1661,12081004622),(1662,123152483745867),(1663,73148276912643758413807648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc0bc805300f1 0x340e0a387889a03 0x1d9a682c1050ed1 0x1fd2683c113020a) (w 0x3a684c7ff17e2 0x1c379400f8016 0x1bce433800b001a 0xb825dbc00d176d)) (q (w 0x51462b4d0b8226 0x337e12e8cde9a1b 0x343e183819d06f5 0x31ba688c4170bdd) (w 0x328c0de4c6f8d4e 0xbdc01782d11832 0xb1c35382cd05ea 0x2e562358b949833))) (q (q (w 0x344e1e680a50079 0x34562af855b0d19 0x16e02d80511749 0x108c1d183df10f9) (w 0x241534ba5884a 0x34660ce87749a2f 0xe2a68dc32119f5 0x73c193438b8542)) (q (w 0x91c12080b69a3b 0x3486282870e9a3f 0x2f02545c35b1515 0x1f343984d23848a) (w 0x141c28286fa9a4b 0xae4692864e9a4f 0x277e26489de9a53 0xd0a690c5071a41)))) (q (q (q (w 0x84c66a4d2b8532 0x34b61eb8a1499ab 0x34be2fe86750d41 0x17f2698c06b02e9) (w 0x77a699c67d0d32 0x95a0efc6b30da6 0x34de4aa8d35842e 0x2f5269cc08f1239)) (q (w 0x132457b4d3b973e 0x78412c4d3d898a 0x53e0a786aa9a7f 0x1a424dac59b1369) (w 0x1b245864d4189b6 0x2c3661a860e8d93 0x183a61ac5cd0b6d 0x6941bd4d4388ba))) (q (q (w 0x12c4279853a9a8b 0x14d42878c0c9a8f 0x2a8c4db8d498a72 0x35361348baa9a97) (w 0x353e31e848d08e9 0x16ce35285b309dd 0x2c8a6a8ca931309 0x1f412c4b2380fa)) (q (w 0x35560eb82549aa7 0x94e03e81d704a5 0x136c09d4d5785c6 0x43c3554d598366) (w 0x50407281209ab7 0x12c429d4d5d827e 0x332621e8cc89abf 0x7b2100c2010669))))) (q (q (q (q (w 0x6bc29a4d618056 0x11fe23f86529ac7 0x77a329c6d30d65 0x51419941df83de) (w 0x35962d08bec8da7 0x14d26b3cc0d0a75 0x30326b4cb4709a2 0x35ae29a853709a6)) (q (w 0x15a42b683bb0b31 0x249420983988b33 0x52c0a74d6d8c1e 0x356a0a7c6b30297) (w 0x25d429c4d5b8216 0x14e428889749adf 0x1a642ff4d718a6e 0x11fc3124d738c42))) (q (q (w 0x1cc42a0847f8c42 0x150432286209aeb 0x13c2322c7170392 0x1c646ba4d778092) (w 0x2a8622e8aa09aeb 0xbda6b6c4911ad9 0x2f526bcc66b1792 0xf7c50a4d7b8a8e)) (q (w 0x28c63338a309afb 0x35fe11a82410b8d 0x183c30885e91325 0x115622a845a8bd3) (w 0x3243ef445b8bd2 0x30423efc3350662 0x78c5c682f5189a 0x169c1638a269327)))) (q (q (q (w 0x304e6268c129823 0x2da26c0c53f0c49 0x8435b4b69989a 0x36160eb856a9b07) (w 0x19f434084830ca1 0xfde1fb85e09b0f 0xc7c2cf84dd15c9 0x178629f85ba89bb)) (q (w 0x362616182c905e9 0x253e2c3894f183d 0x25d26c5c9750a69 0x6cc6b54d8d88a6) (w 0x363e18d8c609ad7 0x36463ce86410f41 0x1e1a6c9c9dd1069 0x29e41484d958612))) (q (q (w 0x29e627c88988523 0x365e1b4836b16ad 0x188a6ccc2071795 0x7846094d9b88d6) (w 0x2d0e1098b429b3b 0xbea45bc6a7116d 0x34003800b037a 0xdba6cfc6a7195e)) (q (w 0xdbe1a18347046e 0x3686122823b0689 0x1b126d1c1e317a9 0xe1425746c58002) (w 0x96407a4da58702 0x36a603e81d71b4f 0x3241484dab84ba 0x9941bf42918372)))))) (q (q (q (q (q (w 0xd9a6d7c3051b5b 0x13e435143678dde 0x36c62a384088ddf 0x2d26d9c5e70b8d) (w 0xd843c740b58076 0x36de17f86b29b6b 0x8541a28b83068d 0x33026dccbe51707)) (q (w 0x18c40324cc1842a 0x8f446f462b8c56 0x83c6d94631848a 0x264601689909b77) (w 0x137a6dec46b148d 0x9bc12b44df879e 0x1d9a6e0c2071b7f 0x1daa581c9491606))) (q (q (w 0x296a4a4c94912d6 0x2c67c496b8d4e 0x33e63538d1494b7 0x5726e1c4a109d9) (w 0xeaa6e2c00d0016 0xd7435d43ab8dfe 0x1bfe18d8d9e86bb 0x370e2908dc30311)) (q (w 0x1bfe35386ff05ed 0x14840c484e50955 0x2ede4398bb69b8f 0x37266558a5b0b89) (w 0x372e3ad83090e85 0x2c6e6c1bd05e9 0x51c3cd4dcf800e 0x2c461b48b109ba3)))) (q (q (q (w 0x371652d8dc5068d 0x370a6e9ccaf0dfd 0x9f41994dc382a6 0x318e63188de9bab) (w 0x375e2ab85530cf5 0x70a6ecc59b0d25 0xa846628d4f11fa 0x53437a48fd8d4e)) (q (w 0x23f649188fc9bb7 0x1a7c35183fd1575 0x2c4658886909577 0x13dc29183f309dd) (w 0x33140e18d4e9bbb 0x2a326efc6a70542 0x8341a24de18d4e 0xc002815c841b))) (q (q (w 0x368410785c49bc7 0x4dc24a89189bcb 0x278c6e24919827e 0xd1411c81749b8b) (w 0xdac1064de786d6 0xd0c5a288ca841b 0x37ae5458d269bd3 0x3e003800d001d)) (q (w 0x24626f6c2c713c5 0x4644b582f9004e 0x140b149198d4e 0x27744034def8006) (w 0x37ce0a987ee9be3 0x5026fac07302ed 0x2dcc61b4df7807a 0x36445f4c378832))))) (q (q (q (q (w 0x3cc0bb48bf8d4e 0x37ee07881369bf3 0x373e35389e31b9d 0x1bfa6e6c1c11b99) (w 0xd3c39d46ff8542 0x37fe1df872e9bfb 0x1a9c17b81171a9d 0x83c2f282489c03)) (q (w 0x30dc0bd4e0380e2 0x34ee3538d3a986f 0x70a702c4150165 0x1bfa703c54903ce) (w 0x185c2764a499492 0x195c348461789de 0x178c50c4e098642 0x124424c81389433))) (q (q (w 0x15b61d1856c8923 0x2132705c0470d6d 0x33ea706c84b0b9a 0x1e7a707c78f06d2) (w 0xc244284d959b2a 0xc2464c4e118fea 0x343954e1396ae 0x205270ac00b000e)) (q (w 0x3438f4e178746 0x189270cc00b000e 0x38761438e1b88d6 0x1f0c436883b1161) (w 0x387e03e80b69163 0x388630682451795 0x5da711c4f91119 0x3232712c36d0486)))) (q (q (q (w 0x1ada713c5c5046e 0x286a0aac15502ae 0xe3457441578b96 0x38ae23386f49c53) (w 0x26f20ccc1990f15 0x8cc5334e2d89f6 0xf94278423388d6 0xa8c0e04e2f82a2)) (q (w 0x38ce11a8a5a9c63 0x252a71ac1450315 0x346a7494b87be 0x32f440e4e3793c6) (w 0x4e271cc8151032 0x278c6a74e3b805e 0xb0c16886349c7b 0x230c40f4e3f8d4e))) (q (q (w 0x373e0068dce9c83 0x32ac5b78c7914b5 0x25ac08b81bc98f3 0x390e35382f705ea) (w 0x1daa5a0c1131681 0x371a722c1a5033e 0x38f26e3c4bd020a 0x386271ec00d1956)) (q (w 0x1d440074e1990de 0x2c7411d8b06801f 0x392625e877e9c8f 0x1a92725ce0d10a5) (w 0x3e2726c8531c1a 0x393e0ba817b0932 0x1492728c0291329 0x54c40f4e53886e))))))) (q (q (q (q (q (q (w 0x1eac40586c49cab 0x213c21c87588d8b 0x224c4ce888e9017 0x8642e44e579122) (w 0x2c0038cb09cb3 0x396e2c386809963 0x17ea72ec2c70555 0x161c4568a1d0d2e)) (q (w 0x45c4cd4a1d886e 0x289e4908a269337 0x2e9a72fc29719d9 0x398644788871966) (w 0x3852731c1590ec5 0x12f43af4e158f2a 0x399632088ac897b 0xfa733c03d027d))) (q (q (w 0xfe05880b7079a 0x3442058c0231a25 0x56c1064d11848e 0x308e1c88c22841b) (w 0x2caa479c39511e5 0x3546514b2b863a 0x344e13a8e029947 0x2a1a48fcc7d123d)) (q (w 0x154c2cb4a878722 0x1b660db86d88b2f 0x33ba65bc1b7196d 0x15543644cef854a) (w 0x35961c78d648d93 0x24e26a5c1ad1a95 0x7442f449398372 0x116e0e8845a8bd3)))) (q (q (q (w 0x18ca608c9211821 0x3312701c5470cd2 0x19b44714cc58cd6 0x279633189e491c7) (w 0x264a629c39118a5 0xdac68949938cda 0xf261e48a869a27 0x35b2543c66b1949)) (q (w 0x9d422d4ca598fa 0x305e1c78c1688b7 0x21344248bf31159 0x2244730887e9adb) (w 0x224465989789cc3 0x8ec52d49798ef2 0x39ae1cd83d49cd3 0x2712736c5cd10b5))) (q (q (w 0xba41a04e6f820a 0x14e450184e085d3 0x280e281878889c3 0x39c6340899d1911) (w 0x2982739c19b0e75 0x64c7394a61820a 0x134c5a349c7938e 0x173460f4b478a6a)) (q (w 0x39d621d8afa9ce7 0x2f5273bc2451921 0x1c005800d037a 0x1dda73dccab1cf3) (w 0x3f40c64e7d8986 0x3a0614f81c09cff 0x324a000c001142d 0x1dd250bc6811ce2))))) (q (q (q (q (w 0x1b1c48f4e718986 0x1a842818d908d8f 0x12ec4564d918d4a 0x285e50b8e569d07) (w 0x46a737c1931cdd 0x12ec4314e8581ae 0x310662086c69d0f 0x2532744c1fd0669)) (q (w 0x82c12b4a039406 0x29a657b8a689d17 0x3a3640f8e350f41 0x296a747c1910311) (w 0x23c69a4e91840e 0x3a4e0df8c909a6b 0x3a5612b8239007d 0x20c274bc43715f5))) (q (q (w 0x20ac41788351cca 0x35b67298d6c9ccb 0x35b274cc9531739 0x27726b6ce65034a) (w 0x39946b68893034a 0x2a1c6e64d6d8976 0x35b2732c66b0386 0x7ac5524d6d8da2)) (q (w 0xd0c14f81be9d37 0x22944064e9d868a 0x3940d681369d3f 0x34966928d869d43) (w 0x6626c3c1ad02e9 0x6944114199834a 0x3a960d2882a9d47 0x208a753c1a50f61)))) (q (q (q (w 0x4da754c82d1936 0x382a49fc13b127e 0x2142705c1c9002e 0x224444c84f9183a) (w 0xd2c1474eab9ada 0x20cc0d28eaa851f 0xe8c4274d6d9ada 0x6e40dd86249d57)) (q (w 0x3abe0478b5e9d5b 0x2202758c46b1b01 0x3aae53384ad1d56 0x2a7a6d6c3151b59) (w 0x12ec4ee889718fe 0x179408f4eb38da2 0x2bf657e8e9c9d6b 0x208a4ecc0dd13b1))) (q (q (w 0x36c23b4eb797b2 0x35de2358d769d73 0x208a75dc2251199 0x3af641588310dae) (w 0x18f275fc4a50c3d 0x3af2760c0d901b6 0x152448d4ebd834a 0x3b1629f8c9c9d87)) (q (w 0x1b4475e4ec79046 0x20a2759ceb30976 0x11bc7154ebd834a 0x3b265438cc49c57) (w 0x96a765c19d0ed9 0x34cc1bc4e919d22 0x156c2ae860a9d9b 0x3b465d685c49d9f)))))) (q (q (q (q (q (w 0x1a82769c25d04a9 0x1722666c1fd199a 0x72c7494ed59976 0x8fc03d4e938386) (w 0x25a203dc0b30172 0x35344004ed786c2 0x16e276cc7f50e86 0x173440b4edb8b9a)) (q (w 0x122c24b86389dbb 0x2db65b686368c73 0x157c2ad83230d29 0xb2c07d4edf83a6) (w 0xde207dc139027e 0x25243f84ee19212 0x223461488529dc7 0xfae20383ea9dcb))) (q (q (w 0x2a3a635cc6b0c1d 0x1e2c41688350b9a 0x65c39d4a8f905e 0x54c2764ee78342) (w 0x3bae043875c9dd3 0x6c43b48ad30e89 0x210a569c191035e 0x6944164ea39d46)) (q (w 0x6743b74eed90b6 0x64c3b54eef904a 0x6743af41938f16 0x30a419789689de3) (w 0xcbe1ef85cd0b72 0x2902779cdd5154d 0x29dc6a24ef58cae 0x10345324a778a42)))) (q (q (q (w 0x210c614885a881b 0xd640a48ef294cb 0xc2c0ec82e09a8b 0x25fe68a897e9def) (w 0x33d277ccc290ea9 0x65c7784efb8342 0x39b6736885c9de3 0x26a277ecd7d110d)) (q (w 0x11645024eff87be 0x208c0d0874a940b 0x3c0e12e8c7c9e03 0x66441281970f21) (w 0xcd412e8b228333 0x3c1618886b29647 0x20ba783c1530665 0x3bc40c948bd917a))) (q (q (w 0x36d66da88528327 0x20d270fce1f0315 0x396a778c7a1032e 0x1db442487f5061a) (w 0x51c62b4f0990a2 0x3c2e3be879f100a 0x1e62786ca470f1d 0x13ac78683df148e)) (q (w 0x3c46706869e9e1f 0x3c4e14d820713c5 0xd0a55ecb431579 0x2ad2789c3451e26) (w 0x5b470f4ab59d9e 0x7945ad4e1f8286 0x5640df8ada96b7 0x232c5384f1582b6))))) (q (q (q (q (w 0x17c0ac81be94e3 0x70a78bc8b91522 0x38342db4f1982b2 0xd0278dc8531096) (w 0x3c764658159037e 0x3c6255ecb43157a 0x39b44314f1982b6 0x56c0ac87b49cdb)) (q (w 0x3c760ad8f1c9e3f 0x2f02790c20d0015 0x3c8e1bd825d0692 0x3c9624584970715) (w 0x1bd2793c0870e89 0x3c8c1bf4f2987ba 0x1bf637e87249e47 0x1fda392c1a510c1))) (q (q (w 0x17c45c4f2b834a 0x11747734f2d9522 0x2142797c1910a72 0x9741294bf397e6) (w 0x94e1bf818d05c2 0xbda798c2fd06f5 0x367e6cf8caf17be 0xbb40e0802904b5)) (q (w 0xa45f54f33853e 0x3cde66b86ec9e6b 0x1f479cc25701e9 0x3cf61d188809e77) (w 0x261279fc3df0b69 0x195c71b4f418ab2 0x3d271bc6630fba 0x235c07a4f4384e2)))) (q (q (q (w 0x3d1e0cd87469e8b 0x9626b0cd6104ad 0x3d260f68c4d0126 0x3d2e22886031499) (w 0x3d36353852f0d21 0x9527a7c46b095d 0x3d461058d619ac2 0x3c36429846b1e19)) (q (w 0x3d4e0c488a51a05 0x31fc1d18a470f2d 0x3b527aac46b1e1a 0x81c1244ed5842a) (w 0x3d6616683229eaf 0x1a427adc39b0849 0x15127aec31d1892 0x2d6c12a8bd50416))) (q (q (w 0x34745b44f5f84de 0x3d8e65285389ec3 0x3d961b4836b176d 0x10f429183ff0bfd) (w 0x25f64be85fc887b 0x3d9e21584f70a45 0x3d5e1b580711ead 0x3da644b83610f39)) (q (w 0x26d27b5c2690eb1 0x46a624c31d1892 0x26aa7b6c0030012 0x225a50dca1b0482) (w 0x2fc0c44f6f8d3a 0x147a05fc0ff0256 0x6944184f718976 0x3dd60b680b29ee7)))))))) (q (q (q (q (q (q (q (w 0x360a7bbc143031d 0x12b417081c90196 0x19fc2c982b50956 0x171a6c1c2df0d02) (w 0xd444554f79881e 0x1d640d088309ef7 0x65c6a5879c9efb 0x20c47b9885f10e6)) (q (w 0x9140bf4f7f9efa 0x1dea7c0c5ef1a22 0x3dfe4188f7f033a 0x3e27c1c31b176d) (w 0x5ec24a82c50262 0xd141a1805502fa 0x14ea098c15b0012 0x3e160d98495936e))) (q (q (w 0x25427c3c22d0d75 0x24d41934f8983c6 0x3e360478dc09f17 0x1daa7c7c29f19b1) (w 0x1a9c66d4f918336 0x3e4e1728cd499b7 0xa7c0de4f959e6e 0x3e5e17c82f703c2)) (q (w 0x2f4a7ccc6411069 0xc6c17b4f9b83c6 0x2d0c76a4f9d8d4e 0x3c746f44b4397fe) (w 0x1a9c0f389ec9bd3 0x183c4a88f4a93db 0x3d276ac8df0c1a 0x2d9407a4f1d96c2)))) (q (q (q (w 0x3e8603e8da69f3f 0x1a9c1cd857b17b1 0x3e9612a80f49f47 0x3e9e11e82430175) (w 0x32627d4c53f1115 0x101c1f64fab848a 0x3ebe5ff80f49f5b 0x325a7d8c95901e9)) (q (w 0x319c64bc00b000e 0x256e138895a98cf 0x1a44164823714b5 0x3ed61908a5a9f67) (w 0x20627dbcd6101e9 0x78c07a4fb9850e 0x3ef619086949f77 0x3d27dfcadb01e9))) (q (q (w 0x9cc07a4fc184b6 0x2dda7e2c60f1f87 0x152c5b64b778012 0x2f4a5b6c63b0c6e) (w 0x8ac19a4fc79f76 0x2c0c7714fc98462 0x245675b89149607 0x3d2771c90501e9)) (q (w 0x23fc07a4fcb916a 0x1e0e33287829f9b 0x3d2753cea70319 0x10145264fcf92ba) (w 0x9c45dd4fd18b86 0x11ac5f9861e9fa7 0xc5c3b64fd5909e 0x3f6610a8f229faf))))) (q (q (q (q (w 0x3f6e51b83c30af5 0xf0c1d8802d1169 0x151c7ea45798af2 0x3f76780818a9fab) (w 0x1fd468583091045 0x7f412a81d703c6 0x392c2ff85b704ba 0x10a4428884d1096)) (q (w 0x14f47ea87db0a7a 0x3f7e61f8fda9fab 0x214a7eac6a71faa 0x161c214884b1602) (w 0x21444268fd51092 0x3f8456a8fd09fc3 0x3f5442485870852 0x180256ac851109a))) (q (q (w 0x161c214882304d2 0x21444268fd51092 0x82c52d4fe18e96 0x2bdc12a82ad1fc7) (w 0x7bc42987db04ba 0x17ec1d081d70c02 0x303423c85670ad2 0x2b5429e85491fc2)) (q (w 0x10a47ea88490b0e 0x213442387b3106e 0xc5c4114ad590a2 0x159a7eac4c30d02) (w 0x19042a183a18742 0x214c38c8b0115c2 0x7d415c88230f9a 0x14ec2588681115a)))) (q (q (q (w 0x17ec3d98837108a 0x1240464fe18b0e 0xea45a4818b09de 0x7240eb86bf1226) (w 0x38441888c130d66 0x20dc42282fd06ee 0x1f6c12e88510f66 0x2b84429408d84ce)) (q (w 0x23433e8681097e 0x161c3d9883704ce 0x208c279822f10a2 0x1db40d98fe10132) (w 0x21442c385fb1faa 0x1fd47088d0a811b 0x374a35fc1d703c6 0xad453d4fe1822e))) (q (q (w 0x44c16f8d830cfa 0x1db47f087f51c22 0x17d42e783e51faa 0x6fc42585b70b76) (w 0x7f41098207042a 0x211c3d98837108a 0x14f4130826710a2 0x2d6c35386bf17aa)) (q (w 0x230a1f2c25d0fb6 0x20340a9833506ea 0x1f412a81fd07ca 0x9743ed86bf04b2) (w 0x78c68587f487cb 0xf9441146bf83ae 0x236046884907cb 0x14ea53dc19106fd)))))) (q (q (q (q (q (w 0xec09a8d839696 0x1e8a09ac0710176 0x72438786cf08ca 0x17462e885cf0d66) (w 0x29ea7eac69910a5 0x3f5e0d988231fae 0x12c429d8b3b1c95 0xde42e58fd50cfe)) (q (w 0x2b54428884d0bfe 0xac457b88529fcb 0x164c33f8623096a 0x18042ff8fd50b22) (w 0x3f94427846b06f2 0x214442687b3106e 0x187c5ae8a9e9fcb 0x18042c286750cf2))) (q (q (w 0x288a5aec6a708d6 0x174442585471626 0x16142c886790b96 0x2d7442786010bfe) (w 0x21147f283150622 0x214442687b3106e 0x2347eb88231092 0x1746428884d15aa)) (q (w 0x1742589c26f01e9 0x2144426808d156e 0x387c789408d95aa 0x208c1ba8db50fb6) (w 0x1a9434f834917e6 0x13cc423825d0bee 0x234c1c545d190a6 0x2d147d68fcc9c3f)))) (q (q (q (w 0x13bc1eb8fcc9faf 0x172c279878f028e 0x21444268c1f1c1a 0x22ac4114fe590a6) (w 0x2d2c7eb83b50692 0x307c2e58e0d1fca 0x20dc42288530ba2 0x214442688470f66)) (q (w 0x14ac279808d15aa 0x213c2e58b3a9faf 0x21444a68e4d0d4a 0x1d927f2c85309e6) (w 0x1d96429884f17e6 0x27340a18a910fe9 0x28d43fa4fe789da 0x118c5b6838b04fa))) (q (q (w 0x18fc33986751fce 0x21347068f110bfa 0x1f8434f467590a2 0x2cec2a385cb0f92) (w 0x3f941a487650cea 0x13cc42688530ba2 0x2b543538fd71092 0x214a2e8c52b011a)) (q (w 0xed45a5878f1a8a 0x213c23283f311c2 0x54c56684ed09de 0x145c27985d1101a) (w 0x211c41b88450d4e 0x17f22e8c08d0132 0x244c7ea884907ca 0x9f40eb880d0666))))) (q (q (q (q (w 0x18fc17b82f90716 0x1fd4256867b01fa 0x13a434089f705fa 0x213c23188510d4e) (w 0x1a6c42943e588d6 0x20340a98a150666 0x18fc17b838b04fa 0x1fd4256867b01fa)) (q (w 0x1a9c34089f705fa 0x19d6235884f08c6 0x44c3b686ff0fe9 0x1bfe42380fd020a) (w 0x19d23f0ce111045 0xef41df83b707ca 0x29443fa43e590a2 0x14ec249838b0c6e))) (q (q (w 0x28543c7880d0362 0x213c23186a71502 0x2aac685467588d6 0x130c3fa8f09061a) (w 0x1982528c8510eda 0xf3c528838b1596 0x50c40681b10a76 0x13bc50a878f0736)) (q (w 0x130c3538a81095a 0xe643b6810510a2 0xfec7c2876d0cea 0xf9447083f107e6) (w 0x118c2358465109e 0x211c41b88450a2e 0x13b21e7c09910a2 0x1e8c0a888ad090a)))) (q (q (q (w 0x112c38286cf0d56 0x43408883b711c2 0xfc425884ab094e 0x1db40d98f850a76) (w 0x2342e883cf15a2 0x20dc42285170132 0x214442688470f66 0x1fc7ee408d95aa)) (q (w 0x13b424288ef0d56 0x11043d98837108a 0x444086874b088e 0x192c42943cf8956) (w 0xf3c0a886ab11de 0x21443d98837108a 0x4343a584470882 0x3d21e7c4ab0222))) (q (q (w 0x212417e83e5971a 0xdf2223c8ad0cfe 0xf3c223444b8692 0x3f44e687f510a2) (w 0x9a42ff43cf8956 0x2a2c38087a2888f 0xdf42c885930b0e 0x208c78082690c02)) (q (w 0x1ecc42283cf10a6 0xdfa1e7c74b10a2 0x17461348851118e 0xdf418a82b706b9) (w 0x174422086fb06fe 0x12d43d98837108a 0x1e3c0c88851097e 0xd764118269035e))))))) (q (q (q (q (q (q (w 0x14ea220cb551019 0x1d2c1e784b106ba 0xf3e0a1893c86bb 0x13cc276837d0eca) (w 0x21444ab87f48ba3 0x1b3e774880c8ceb 0x1b3c13485d10ce9 0x3c043a5882309e6)) (q (w 0xd2447e435d86ba 0xdfc1be867505fa 0x1a9c4118f0104d2 0xd74235884f0e96) (w 0x17464268ad5011a 0x214c77983511045 0x13cc2e8880d02a6 0xd74235884f0d4e))) (q (q (w 0x213456a808d0eda 0x19d67808e9e8ba3 0x1f6c4828991120d 0x2c6478d85ab03fa) (w 0x12943fa82111092 0x246c29e86750226 0x6bc29d84d909a6 0x118c42888470d4e)) (q (w 0x1db41ae846b109e 0x17444268ad5011a 0x1b3e2818d448ceb 0x1a9c42986750f1e) (w 0x1db41ae846b109e 0x20344268ad5011a 0x3c0413489568ceb 0x1fd2380c74b1046)))) (q (q (q (w 0x9a41be8189079e 0x1bfc4118f010e02 0x1c043fa43cf8e96 0xf3c0e786610716) (w 0x21440d7853b09a6 0xd74235884f08c6 0x6f44ae8cf6879f 0x26543ed8cd5178e)) (q (w 0x2de43fa807d0542 0x62407e81130dfe 0x51c3a581950d4e 0x174433a83cf0f1e) (w 0x1db41ae846b109e 0xd760468ad5109a 0x18fc2a388ad1091 0x39321e7c38b1332))) (q (q (w 0x213454883cf0692 0xc344b243cf90a2 0xe6c1e787f514a2 0x12b423184e5109e) (w 0x6240a18ad1199e 0x66c26181051d3e 0x2343a5835d0246 0x236428884d0d4e)) (q (w 0x1744ae8e3f0015 0x151c58e8b6f1686 0x6446a3435d842a 0x54c0c48a671dd2) (w 0x174608983cf88d6 0x24a33ac6a71909 0x3d7c7b6825b1e6a 0x31bc675831f0416))))) (q (q (q (q (w 0x1bfe2a286a705f6 0x9f437f82870fe9 0x213c235853d0c4a 0x1c064978fd08dff) (w 0x251446287f50ba2 0xc0028031046a 0x160c5ea825b04b2 0x23435386ff1a76)) (q (w 0xb8a2e8c84f101a 0x1fd437fc113050e 0x20342e881d703c6 0x7f419b45d1909e) (w 0x360442547658b92 0x54c27883d70eca 0x1a4a3b2c80d08d6 0x14b466987a394be))) (q (q (w 0x6740c448c78d4e 0x23f63b688e1820a 0xf3a49ec31f1046 0x24f417b88c701fa) (w 0x1bfc3fa876504fa 0x54c04686a703ae 0x297a1e7c849101a 0x3d7437fc68f09ae)) (q (w 0x1a9c17a8c4f058e 0x1a9c37f86908ecb 0x231e5ca880c8dff 0x234463863f0dfd) (w 0xf3c04687650fea 0xf3e42785d112a2 0x24f43fa811319cd 0x54c04683cf05fa)))) (q (q (q (w 0xf3e07a884f101a 0x10043fa831f0ed9 0x82c6df45d19452 0x36ac46888528ecb) (w 0x1fd4089818f1a16 0x17440ce876d063e 0x20340a9808d1046 0x10043b648c785fa)) (q (w 0x14ec0c881af128b 0x1b3c779878f09e6 0x1a14669885306a2 0x23435386ff14be) (w 0x231c1e7880d02a6 0x240470646ff9046 0xcd435081fd0b96 0x54c31f885306a2))) (q (q (w 0x1bfc41183cf101a 0xf3c6a088fc879f 0x20340a9808d0d4e 0x23f21e7c823118e) (w 0x208c1e7869309b6 0x1a9c4068153118e 0x4d43c743cf811a 0x3c040cb825d181a)) (q (w 0x346c32a83790322 0x1a4c34682fd0ba2 0x1a9c470876d09b6 0x303409a45d1908e) (w 0xdec1bc8f0104ba 0x1a3417e8d1b0caa 0x1a9c26d81af0d26 0x2f9452d46ff908e)))))) (q (q (q (q (q (w 0x1f43ed898d1596 0x674687818d0fea 0x1e3c37f876d020a 0x211c2e88143028e) (w 0xd0410387da8ba3 0x1fd408982df04fa 0x1a4c17e831f1a36 0x28d237fc6a709b6)) (q (w 0xd0c3fa827d060e 0x1db447081431522 0x208c2e883490dfe 0x1b022e8c3cf011a) (w 0x5440a683a904d2 0x2384257818d06fe 0x1db237fc105033a 0x12c426d8a67020a))) (q (q (w 0x3e04526884a918f 0x126c3b681af0a7e 0x2884786861f0726 0x18fc166865f0dfe) (w 0x231c349868d05fa 0x213c4a8846b1046 0x20dc35388490ba2 0x23442688470f66)) (q (w 0x15ec29e8b7c8ba3 0xe6c25746ff8d4e 0x1fd408986ff12cb 0x213c23584db063e) (w 0x1a9c4b2857a8dff 0x264429e861e9323 0x1a324c8c84f0c7e 0x1db40828991118e)))) (q (q (q (w 0x1a9c427846b0dfe 0x2d9a37fc5d1011a 0xe6c1c5890519de 0x12c44e684a90fea) (w 0x9f416f87f48953 0x12a423186370716 0x1a243b68a23020a 0xf3c35384db09ae)) (q (w 0x1bfc04682fd0ba2 0x208c27388e08953 0x18fc4268b091352 0x12a442986a70d1a) (w 0x151c425853d011a 0x2382344c6ff0ba2 0x229e0ce837b114e 0x12ba4c8cccd1e35))) (q (q (w 0x16044d4839b09c6 0x44c6858b0903ae 0x1a243b6831f0fea 0x213429e85471096) (w 0x1a3431f82fd0ba2 0x1bfc25488530d4e 0x1afc3714689811a 0x15f4254808d05fa)) (q (w 0x1afe2e886a70d12 0x1a3432b82d50645 0x1bfc04686a70952 0x379450f46bf8d7e) (w 0x238c4cc8d4f01b6 0x33ec35f87f50542 0x12a434686570d12 0xf3c04686a70dfe))))) (q (q (q (q (w 0x34c53844a98ba2 0x31bc17b8f6d0236 0x1a9c5118629198a 0x26a427189cc8d13) (w 0x214c42587f51612 0x231c4278a230d12 0x135c4ff863f0a7a 0x1a4c34784b109b6)) (q (w 0x213435385d10952 0x208a254c3cf011a 0x1db408282df060e 0x1a9c31b827d09b6) (w 0x1a141e7838b0fea 0x12aa2e8c08d0952 0x12c42e8868988c6 0x23426d876d020a))) (q (q (w 0x214c70689908ba3 0x2c5403e8f768d7f 0x1fd408987db116a 0x21242b481d70e82) (w 0x18fc31486bf0a8e 0x23435385d10d22 0xf3c254853d0b0a 0x1a9c26887e48ba3)) (q (w 0x2e744a98b6e8d7f 0x17441e786e3975a 0x13cc0c8853a8dff 0x2c0458481890852) (w 0x353c15087f50226 0x1f9635381431d82 0x26461a283490d41 0x16e429d84e71d1d)))) (q (q (q (w 0x2c04584842909e6 0x276423a44e78226 0x7f427387f51332 0x212c70687e51322) (w 0x18fc32a88530dfe 0x1a9c2e886bf0d22 0x16141e7808d109a 0x50c4a244e78952)) (q (w 0x14ec1a18191035e 0x1a84279827d0692 0x1a4431f8b090c46 0x2c042148f0d118e) (w 0x213435388531c1a 0x12a42c283cf011a 0x212c273884f08d6 0x17465d684088953))) (q (q (w 0x1afe1e78ed10951 0x17461e785d10951 0x17bc1f689531bc9 0x12a435f85d1131e) (w 0x231c34844a9879e 0x139c427808d0d4e 0x14f4427846b16f6 0x1e3a254c4a909ce)) (q (w 0xdac1bd84e7832e 0x81c07a45d18692 0x346c2e883410d7f 0xf3c04688a70eda) (w 0x9f441184a905fa 0x44c25482fd05be 0x2f943ed45d18fea 0x24f40c6814300fa))))))))) (q (q (q (q (q (q (q (q (w 0x1db40828823033a 0x174418e8cfb063e 0x23604683cf0952 0xa843538cdd1bbd) (w 0x63c2528426879f 0x17467608d4e8953 0x167c59982e50d25 0x38bc6ed46ff8d4e)) (q (w 0xe7428084fd09e2 0xf7c3e28a63074a 0xb4416186368fb7 0x154430f47e58d4e) (w 0x6ec2dd48c78aae 0xe043ed4945836e 0x251423587c5118e 0xa1c78347db87be))) (q (q (w 0x63c20f84ae918f 0x3d24c8c4f1128b 0xe405c49a99fb2 0x2d2c7c249ff8122) (w 0x2dc05c84170076 0x31840b68934943f 0x5b603989b71f0a 0x14446fa4a518166)) (q (w 0x314c5a58b4694e3 0x2b5611786a49557 0x2d0e3468f590d25 0x16025a3c5cd0d41) (w 0x36ac1704b559eb6 0x2df606d847496f7 0xa6c71f85d10685 0x9141208c9e8ba3)))) (q (q (q (w 0x37606e82a8972b 0x2812224c4490a45 0x31435a4a0589b2 0xdec16e82e10562) (w 0x2e761bf826704c2 0x1c7235ac2b10d69 0x348c5e5471d83f2 0x6bc5554bcb8c1a)) (q (w 0xb5e16b85989557 0x183c629c25d06fd 0xa6c5f08b6c98df 0xf7c2dc4ccd823a) (w 0x18f4760847499ab 0x8542a44cdd8686 0x36645e54cef8682 0x348e2a38fda9797))) (q (q (w 0x35161b583691771 0x3aa26a3ced90fe1 0x11ac64d490f921e 0x36063fa87ff1937) (w 0x8444154d999006 0x5c0ff893a9b7f 0x6240c58335008e 0x12cc25c86fa9bb7)) (q (w 0x10cc21686fa9bbf 0x142628485229beb 0x4c11682bb1275 0xdfc05f812b03ee) (w 0x1a9205fc18d025a 0x190434f41f786a2 0x97c1328f049277 0x129a706c37d06f6))))) (q (q (q (q (w 0x159c43f4e119362 0x38fe2a38b6e9c5f 0x2842475c66d11d5 0x14fc30f4e8f832e) (w 0x187a768c46b1d53 0x1c7c29f80df08c6 0xd1c58a8213110e 0x3afc0c440df90fe)) (q (w 0x3244443853f1872 0x65c06f81430676 0x152c448888f1966 0x1e6c41786670cd6) (w 0xb241b482cf05ee 0x75c4378caf1c32 0x37e0f1887f03c2 0x65c4ae807d16f1))) (q (q (w 0x37c1b5879b105e 0xcee0cb879a81bf 0x3afe06f81e115f9 0x1e6c76cc5031599) (w 0x224c06c871f02b6 0x223c0f08ebf0286 0x1c7a779c0df1172 0x3bca782c15902b6)) (q (w 0x37c1038341040e 0x22446598ade9de7 0xb3418e882f023a 0x223a08ec79b1126) (w 0x4747cb866b159a 0x386447d871f0a06 0x224c4378ef3195e 0x3c143cd814301be)))) (q (q (q (w 0x112a06fc1e11d7e 0x1d5c57e882f0342 0x954047805904ba 0x84c00180df04b6) (w 0x95411e8e18823b 0xba417d444b8592 0x6841be42e985e6 0x9042e28e6091f7)) (q (w 0x199c70c820704aa 0x26545c68f9712a2 0x474149827d01be 0x2bf6629825495bf) (w 0x2443ab81a105fa 0x2b7c14980df1d22 0x47414f871f10de 0x81c657411d905e))) (q (q (w 0x476437811d15bf 0xba2659cb9f120d 0x37c08e82f30896 0x398618d8e1885d3) (w 0x39843bc84c31cad 0x199c44882e9040e 0x47417982fb05fa 0xdea06fc0df132a)) (q (w 0x47602280bf817e 0x20ec0ce818d0312 0xba6417886d0f86 0x23c13d4e578986) (w 0x84c75fcc4d04b6 0x3c260ce818c9de7 0xbf407e8e571121 0x395e730877901be)))))) (q (q (q (q (q (w 0x395e72b831d1c31 0x395c103844b0681 0xbae06f82eb05ce 0x96c79a80590e3d) (w 0x65c1be444b81be 0xd2456d825d105e 0x112c0f08f050f36 0x112e06f8f8f068e)) (q (w 0x9743ab88fb105d 0x96c12a8f33011e 0x37c1a4844b05da 0x96c02c8f328897) (w 0x112c1a0834505da 0x352c3cd444b81be 0x65c3bc885d0eae 0xdf40ce81a50342))) (q (q (w 0x1aa4178825904ba 0xc5c4bc42f190de 0x22441758e430ef2 0x112c109882f0672) (w 0x37c417834905e2 0x2bd42a4899885e3 0x84c10a874103c6 0x37c17582f115eb)) (q (w 0x3c2441742f18896 0xa438f81170ef2 0x84c07e82f100fa 0xba2178c44b01be) (w 0x1de4261882f062e 0x1c7c72bc11905d3 0x3f4177834301a6 0xbc406f82131122)))) (q (q (q (w 0x395c5c242ef8896 0x224407e82ef05ea 0x112c06f82eb0426 0x1c7c08b82e885df) (w 0x224407e82ef03c2 0xba622580df0426 0x331457a8f8f0e3d 0x2b92177c2eb01be)) (q (w 0x32bc17a42f195b2 0x21bc79a802f040e 0xba433382eb01be 0x21fc31f8ed08897) (w 0x2e1417a81e31902 0x199c17580df0896 0x221c177888f05d2 0x3e3c79a871e85df))) (q (q (w 0xbbe17780df042a 0x32ba225c2d11901 0xbd4177886f19ae 0x1bb417582e90cce) (w 0x3b9c4ed46ed85de 0xcfc6a2884d0eae 0x21bc02c824f011e 0xbb4177821301fa)) (q (w 0x1c7e41786ed01be 0x1c7e38f891d05dd 0x1c7c11e844b1c31 0xd0437682e905d6) (w 0x37c17682ef0426 0x65c48540df8dda 0x2234281879885d3 0x1e640cb882c85d7))))) (q (q (q (q (w 0x2074184880885df 0x20cc0cb879e8897 0x200c7bf8a0a8ddb 0x24760a988188e3f) (w 0x1b2256ccb1501e9 0x19946ec4c8187fe 0x2d065a0834299af 0xcda251c4a31225)) (q (w 0xeb42bf4dd9850e 0x15fe3348bda875b 0x1a84327c4850c9d 0x62a5edc35103ee) (w 0xbfc182834d029e 0x6341bf837d021e 0xccc1a586b29caf 0x36da730c1871ab6))) (q (q (w 0x39840c482df0296 0x8bc64049399272 0x22404589389903 0xdfc72b834d060a) (w 0x1b741024db786fa 0x395e08188a4840b 0x3082730c48f02f9 0x1f47e04c21835a)) (q (w 0x4f4051813a9da3 0x4f624d81388147 0x3dd2784c05d18ed 0x227c6524f1182d6) (w 0xbc633382f0913f 0x954652c27113c5 0x278a799c2931e37 0x199c49082931e6e)))) (q (q (q (w 0x25b27acc2ed05ce 0x38cc79a4f5b886e 0x248474082931b3a 0x21227bac2e70cce) (w 0x213c7bbc84b1d62 0x3dd67ba80f49f03 0x2162777ce451ddd 0x3dd456e4917922e)) (q (w 0x2a8c0d88d8a9eeb 0xe8c7a74aa39696 0x1f9e06f87e69b17 0x3de27c7ca671061) (w 0x84c7994f79880a 0x199c49080f51fab 0xb9e1768f7505ce 0x22327ebc9f10ea5))) (q (q (w 0x3dd2481c9030e7e 0x215a7acc0f51eb2 0x56c4954ebd9d7a 0x3a6610c8e989257) (w 0xfe001806d007d 0x3454767852d08bd 0x3e02036c391072a 0x1f43078429174a)) (q (w 0x9c446c8b651b42 0x3f546cf81e3178a 0x3d41098eaf00da 0xa7c150827d0cce) (w 0x78c513406d9eb2 0x117e3338f371f2a 0x367c49082e51de5 0xa84333821308be))))))) (q (q (q (q (q (q (w 0x1b407a8f590526 0x117e3538c8a80db 0x3e72161c2c31f39 0x19046cd4921852e) (w 0x322e0f18ca0978b 0x38d2779cafb1085 0x13e46e14f3780fa 0x7446a88a1a9b87)) (q (w 0x3dd621d84249aa3 0x26d27c0c93514b5 0x2b924dac31d0cae 0x2f8a572c31f09b6) (w 0x78c5ea8003173e 0xedc1dd85fa9f2b 0x3f764ba86929fab 0xcca7f2c14302ed))) (q (q (w 0xbe2460c1891182 0x303c07a4f599eb2 0x3fa65e380f49fcf 0x3fae01980311329) (w 0x39427f6c1e101e9 0x32ac47b4e518056 0x263411b8f8111ef 0x3fbe16482a10cd6)) (q (w 0x328e45c8ca3037d 0x19ac17b8fef1521 0x2e9c4184fef8542 0x14825d3c82d1056) (w 0x3d6417a4ff18976 0x24407a4f598cce 0x39a62ae8e689fe7 0x1d1a47bc8f714b5)))) (q (q (q (w 0x656773878b032a 0x2ed2479c39311e5 0xe446b24ff5841e 0x266e18d899a9acb) (w 0x29c2659c66d1965 0x3cb46514a718362 0x3a6e0028e9a9947 0x31227aec6671eb9)) (q (w 0x1a9c2e84c498cce 0x2e565ca8ca88ba3 0x26fa44fcc7d113d 0x3b3c4b949bf9d9e) (w 0x288668a8a2092e7 0x1b6a6cfc6a71b3d 0x154c38e46db836e 0x3e563368f948e3b))) (q (q (w 0x38aa0cfc19f1b8d 0x18e466e4dc7870a 0x25de68a89768c73 0x4d250fc55d143d) (w 0x6b40b6413583a2 0x33760d089da82db 0x3a5268acd151f65 0x6b450f4e2b84de)) (q (w 0x4d60d68134943f 0x342a50bc671142d 0x9746a94e959b56 0x2e261ab8b889aa7) (w 0x3d248fc23b123d 0x2a5c4454fb39f2a 0x3d27fbc8990f3e 0x3a745c07d1d16))))) (q (q (q (q (w 0x130c72d400f810e 0x278c08d82fa9ff3 0x3fee0068cb1000e 0x3ff663c8c7b0015) (w 0x11ac0a386ad0f3d 0x3a641078b6e9fff 0x392428484bc9d33 0x245c2b444bd8a4a)) (q (w 0x2162284c85910be 0x11543a685251de6 0x12c4214863103a2 0x183c33386a90a5a) (w 0x38c222ac245047a 0x122460b8637011e 0x199c354852d08aa 0x1834342807d0c1e))) (q (q (w 0x9540f08245047a 0x8f407a823716ca 0x19544c28a4488ab 0x183c0e884550d22) (w 0x1156333823d048a 0x1aa41b78cdb15b5 0x3c02173c2e70cce 0x305e0c68a45974a)) (q (w 0x351411b81cf05cd 0xb9e07a823d03a2 0xbdc354806d1f2d 0xb9e07a866705ce) (w 0x148c27981770979 0x29c28481371c8a 0x90c318809308ba 0x10a430685850162)))) (q (q (q (w 0x2d94122823d0c1e 0x8dc12a81e103ae 0x364004823d01ea 0xb9c0e782ab019e) (w 0x29e22a866705ee 0x4de214845d182d 0x3f409b874d0319 0x11544a885c5014e)) (q (w 0x9143078b6500fa 0x18c407a823d046e 0x45c722818c85cf 0x1424173808f1d4e) (w 0x75c0f0807d026e 0x171405380fd04aa 0x8dc5b2860f12a2 0x3d4306858508aa))) (q (q (w 0x29e3188245047a 0x3ff209bc30706f5 0x345c5c542e7982a 0x32b41058b951c7e) (w 0x11562a382e71ffa 0x9c43078c770b8d 0x12f62f2820b11b2 0x95a284c5ef1499)) (q (w 0x183a318c95519c2 0x10242f18fd11c66 0x6440bc819291b3 0x2dbc4a98344982f) (w 0x338672a8ee499b7 0x58c0af805302fd 0x57e712817880a7 0x345e3b483171039)))))) (q (q (q (q (q (w 0x38fa712c1531019 0x3d447fe4e318416 0x105c20585c29c8b 0x230c681818a8817) (w 0x18c63188b6e9c93 0x14c60b4ea78416 0x1640b14ee58322 0x310e62189469de7)) (q (w 0x3bca800c07d01ea 0x2404950039d82 0x57c07c9005800a 0x3d4103825a81f3) (w 0x39b466a500780fa 0x108a804c84310b6 0x30a41ef900b8306 0x403e1578290a01b))) (q (q (w 0x3582808c2e305c2 0x2294404501383fa 0x228c576501586fa 0x20ca576c85d10c2) (w 0x112c3f747258e4a 0x20bc18488908897 0x391407a50179002 0x124e2498660a033)) (q (w 0x1d7280dc30914a9 0x407604380f504de 0x358280fc26f1a69 0x20222dfc60f0b7e) (w 0x4086411874719ea 0x962811c4f910a5 0x207a013c0270046 0x2426484878906c2)))) (q (q (q (w 0x1c72029c05302f1 0x300407a502594de 0x170c73485c89803 0x189413e88eaa04f) (w 0x40a630a853d12a2 0xc6c4cd88b71b99 0x44c3fe502b8d4e 0x20bc21b8822a05b)) (q (w 0x40c62a39026a05f 0x40ce32b8a3100c9 0x38226c2c5851b09 0x44c4e24e098cc6) (w 0x27345fb902ca06b 0x3afa5fbc4ab094e 0x27c44114ebf842e 0x10c469350379056))) (q (q (w 0x9b281cc5210a4a 0x10c421b8d2715aa 0x2cd411786b284db 0xdf41bd81f50d4a) (w 0x40ee11286da95ab 0x40f619983310096 0x335272fce5f0ef5 0x1164551503f83fa)) (q (w 0x18fc58450419ae2 0x54c2d98a3ea087 0x199c18f8d40a08b 0x4126331897ea08f) (w 0x159c1eb853d0fa9 0x21c6fe504b8842 0x37f64af88c32042 0x20043a1894b0ffd))))) (q (q (q (q (w 0x230c04387589297 0x39226fec1531bfa 0x252e4a58dfd1e4e 0x252c41184410f1d) (w 0x1ffc4ab888a8883 0x2adc419494b905a 0x39aa55bc82f1056 0x2747ba8585006e)) (q (w 0xde134843b1a9a 0x27609f82cb0271 0x1d126fec08f01e9 0x54c6814037806e) (w 0x1dac508875e9a07 0x64c0c481051a0a 0x2c8c1be4a119a06 0x2c8e0cb834f1186))) (q (q (w 0x335a735c2fd1181 0x65c3cb4f2789b6 0x413e0cb8d94a09b 0x38f473482411e75) (w 0x11747c250518d4e 0x1fd452b8742a0a7 0x26c282ac1890226 0x3d282bc0890116)) (q (w 0x150430f5059928e 0x20ac0d088c2a0b7 0x41760438e75102a 0x20644178efb0ead) (w 0x41860d08a56a0bf 0x1d0a831c6a71c79 0x1d4a832c7f10342 0xb46d350678b0e)))) (q (q (q (w 0x41ae6cd884ea0d3 0x41b60c990530329 0x3ada7f5cfeb0761 0x29fa837c39b15d2) (w 0x3cfc3cc87ff032e 0x2de45058786a0e3 0x41d60898804a0e7 0x336e1a0862919b5)) (q (w 0x21fa223c43b088d 0x188a83bc8871d62 0x41e62358acd14da 0x41ee11f80b304f1) (w 0x41f66158c3f0a71 0x2a3283fc3170f15 0x3b2c4114a8d8cda 0x420618f8a8c9d97))) (q (q (w 0x90e12182391171 0xb0e4ae82c3192d 0x1e7c40e81451645 0x2aa2591c0f51066) (w 0xdf411480c10566 0x3060b4816706f6 0x8a60a4834f0669 0x1bea159d07f0ebd)) (q (w 0x18545154aa98772 0x62453682dea0ff 0xfcc1fe85b4a107 0x7ec0f8856887e7) (w 0xa8c06988ea83e3 0x205c29f8814a10b 0x2fe65fc87fea10f 0x2f5a844cbd9084d)))))))) (q (q (q (q (q (q (q (w 0x7f478d4bd78cd2 0x208c73a8337105e 0x54c07a80910e8e 0xbec404827d052e) (w 0xa4414807d132a 0xac0168bd71056 0x2ff42574f1b8d4e 0x1094845c427086a)) (q (w 0x2443a388231d6e 0x443d7882700fa 0x3c6c3f8811301ea 0x3c6e015802d17ae) (w 0x1fc4089908b15f5 0x1d1c4118eb70da2 0x1f478d80f50122 0x20ac00887af104e))) (q (q (w 0x3c6e015802d17ae 0x62a845c31b1785 0x3f47f7508d8286 0x20b41ef9088a11f) (w 0x12c1d386f4a113 0xedc2388469193a 0x14fc614842707e6 0x42461ef8bf114c6)) (q (w 0x1d5a849ccaf05f5 0x34ca84ac82f0342 0x22ac3d2837520ce 0x1cf43ad8dcb0eba) (w 0x419e0d0874f0e92 0x20a43a38aab1f21 0x1ce43a88aaa9f23 0x3e467c8819d0342)))) (q (q (q (w 0x2d2c27983b520cd 0x3e4484a81a10ea2 0x2b9a3a8c1950e9a 0x2fc4211882d07ae) (w 0x1d1c41180870876 0x21c75b8f74a0cf 0x1d443a390671046 0x1d342888f91212a)) (q (w 0x30bc1cc4751832a 0x13e47b84b6396c6 0x3dc645d8808985f 0x96271dc0391c75) (w 0x17344424c5198a2 0x396a2f0c5b90bc2 0x122409c5067862e 0x42664708776a12f))) (q (q (w 0x426e12e8d3f01e9 0x155c2a88b0b10e1 0x1d6c5e2875ca13b 0x225c7398888978b) (w 0x1d5284fc881112a 0x424a758c7531d62 0xbe468e90938ab6 0x428e0ce877ca143)) (q (w 0x2b8e5718d110b85 0x334c348849b0731 0x429668281889a23 0x429e48e88e10ef1) (w 0x2fa2852c3332149 0x39542004be9800a 0xc6c6fd50a98efe 0x425e24790969bf7))))) (q (q (q (q (w 0x353c06d80d71fdd 0x2666150866b1332 0x371410a892d0681 0x34c0ac82cd1d36) (w 0x19ac15088f9079e 0x23e600489990a8e 0x784103827104a9 0x20a40cb87949b8b)) (q (w 0x1ec40cb872a9d37 0x35ac20a89b68e57 0x2d3467244158a72 0x14f477f50ab8d42) (w 0x1e5c2bf857d0f32 0x15f633e8cbd0b0a 0x6a437d87cd1d99 0x118c4e684bf0ce6))) (q (q (w 0x18fc326864b0c6e 0x1e2c17081d70afa 0x44c3c687810f26 0x41c22beca3504fa) (w 0x1e6c2a38681161e 0xc244f8857d0f2e 0x19ce29e82d50226 0x1d405d825d1dc1)) (q (w 0xbf418d8e150f12 0x1e1c08c89191fde 0xe4353891b0ce6 0x576002800302ba) (w 0x57420a8ff30165 0x26dc5b38c0d0dda 0x1425884d309b6 0x3a6c3c78ef10072)))) (q (q (q (w 0x6440cc81931dce 0x402c277415d832e 0x161c1d1904a882b 0xf7c3cc8e030f2e) (w 0x1e6c27986ed082a 0x16145808798882b 0x198c824868d1c06 0x10a424b848b082a)) (q (w 0x281429c8bf50f1e 0x3a6c77881911ad6 0x3cbc3cd8ee70326 0x17dc0fb44158332) (w 0x3212339c9970a46 0x120434f4b0f83ca 0x2a2c37d864b0cfe 0x192e2fe859106f2))) (q (q (w 0x3b3617e87411b29 0x1a82770c90906f5 0x29a2773c3790bea 0x29a618883150cf2) (w 0x24ea805c11917d1 0x1e2a824c51f0be6 0x1e4c2f986a11516 0x3e1a2f9c1fb0f02)) (q (w 0x3e1e35085ff056e 0x176459282af0c89 0x34842f98f870b9a 0x19ec0fd85911a4e) (w 0x1e343c08793115a 0x1e2a2f9c5050c82 0x1e4c2f984c914d2 0x1414320878d0f02)))))) (q (q (q (q (q (w 0x3e1e484878a8be7 0x17cc25d899d0f3d 0x19122f9c7910f3e 0x32f42c98b250562) (w 0x19162ec86410cfa 0xadc7c3832906c9 0x1c3c378864514d2 0x24ec2ec85d70df6)) (q (w 0x1e343c08793129a 0x13241b2c6411612 0x17cc3c8879f098a 0x1914824867a8c8b) (w 0x1e7c32087910be6 0x1504233861e8be7 0x176459286bb0e32 0x1e4c4a6893b056e))) (q (q (w 0x1904584878d0f02 0x22b433f867b03f6 0x1e2a15bc79f0c82 0xef433e860106e2) (w 0x12d41b246458b22 0x190415b894d0c8a 0x23457542b78f3e 0x1e1c4a784470f2e)) (q (w 0x9a41be89570d3a 0x6440d9873b0f16 0x140437d43658be2 0x164c54584fd088f) (w 0x1e4c34e89810b22 0x3d52322c78d0f02 0xe343e2839b147a 0x14f42e18a4d07ae)))) (q (q (q (w 0x1a9c046846b0c3e 0x2c922e1c5f10f2a 0x267433d831109fa 0x172c2e185350962) (w 0x19145a386a10f32 0xd94279878d0f02 0x1e7c32085f3056e 0x130c4ce42b78f16)) (q (w 0x1e7c15b82b30ebe 0xade1848a348567 0x32421b2ce770b89 0x1a022e1c215172a) (w 0xc2c77b81d90946 0x2a4c7a041d98b0e 0x32c46558ba08617 0x1c5c323905a8947))) (q (q (w 0xf841ef86b71342 0x191614b8d4e8be7 0x2d52378c07d12b1 0x1efa127c07d049e) (w 0x1e460db81bb193a 0x2f6a48fc91f1ac1 0x1f3430c89598e62 0x17345d185b71412)) (q (w 0x2562584c351168e 0x60416f49598f9a 0xbfc13f8a550666 0x231c4ac4b5586a2) (w 0x17f25d0cb5506a2 0x282458486191bfe 0x2d1c2428ba30b6e 0x17340fb83fb06a2))))) (q (q (q (q (w 0x18641df8a7c8c33 0x25b42fe830507f6 0xd445a3848511a2 0x2e8430cc5cd03ee) (w 0x173443a883f0f96 0x20745aa881d1116 0x624041814a94fb 0xa3c19a4b09831a)) (q (w 0x34f4292428f866e 0x9a44b645f78bee 0x41046b887590852 0x97479d4b5590e6) (w 0x30a25d0c96d17e2 0x1c5c3878b4909fa 0x1f1c1d283a303aa 0x283a5d1c871107a))) (q (q (w 0x1f14213846508da 0x2e8421684331746 0xf7c66a8eff03fa 0x21c441e87c7011a) (w 0x283e44b888f0b9a 0x2e8e27e846514c5 0x2f6e0d88f6b1061 0x27c20a7cb51029d)) (q (w 0x41843ac4c91820a 0x34f60f28cc1109e 0x34f478c82e90f39 0xd140a18951112e) (w 0x312c2904d3d842a 0x22526ffc85f1897 0x10ac8124e778976 0xaf41168485077e)))) (q (q (q (w 0xdfc33f86810a4a 0x20f43e3837b19fe 0x20c418b81ab0a2e 0x1f7a0d5c77b0996) (w 0x3d8c29b44cb86e2 0x136c5158d828fbf 0x62406384f09457 0x19e439040c7829a)) (q (w 0xa4233cc1fb0782 0x11415d8013065a 0x28a4095812d05be 0x44c7bf883d0e3e) (w 0x12ec72940139006 0x4e26180128577 0x21c43e383711a49 0xff61fe85de8e43))) (q (q (w 0xdfc2fe8601062a 0x1f1c1a6834b0e42 0x337c65445df90e2 0x161c2ef881b193e) (w 0x177e1a485ad0fd2 0x40c0c4832d05bd 0x17fc7b7837c8e43 0x9744188c1d086e)) (q (w 0x1f45af8d39111e 0x213c4ed818d0eb2 0x1fa410980fd1efe 0x33fe1be883099bf) (w 0x336638a8b8519b1 0x22c7b389b114c5 0x277427c83bd109e 0x222443887c70b46))))))) (q (q (q (q (q (q (w 0x3dfc0c4818d008a 0x51c3ce4d2581fa 0x349669288969b07 0x3d0601780291169) (w 0x1c545c280d31629 0x1fa466f8d251e82 0x3f47bf818899bf 0x276c4274d258286)) (q (w 0x1fa469c87591eab 0xbb417188029ec7 0x3dae0eb80fd04fa 0x3dac19f834919fd) (w 0x9740c6807d04b6 0x1fa410980fd1ec6 0x3364692cf7f1a4a 0x1c5c1cf81d499b3))) (q (q (w 0x21435586b711de 0x2fbc3ac84790102 0x10a422e898517e2 0x21cc438883d0f8e) (w 0x1e741b48bb68103 0x3f47bf8189028e 0x1fa462c8cd9040e 0x216692871501a6)) (q (w 0x1dec26d81af18c1 0xbf47ac8803060e 0x200c08c877a873f 0x2d5262cc309062e) (w 0xe7c5db4cd9835e 0xd843ce8c59112a 0x974103837d06fe 0x3dfc3f48c0f04b6)))) (q (q (q (w 0x940178cdf10be 0x225c41880850052 0x21618682e0804b 0x8545ef89c30d1d) (w 0x265c418439f8d4e 0xc244c9880298b3 0x265c1bd825d05fa 0x206c44b83510fd2)) (q (w 0x95c1038f8099bf 0x34960a187e910e6 0x43c53681df05b9 0x1f1c692807d031a) (w 0x97417e856110e2 0x77c1588a3483bf 0xdfc1a4822d1452 0xbf4418880306f6))) (q (q (w 0x1fa4744825683bf 0x225c3ce814506b2 0x97462c4d259036 0x206c44b8d250322) (w 0x206c3ce81911e6e 0x33fe12e8cfe9a4b 0x62a4f3c4c313cd 0x1bc61be825d0de2)) (q (w 0x20c479bc3510669 0x199c17b4f6b912e 0x9cc6a14f6f863e 0x222466a8a0f0b96) (w 0xd241af8b6113a6 0x1d64355883115aa 0x5340a8808b1036 0x63445289db0286))))) (q (q (q (q (w 0x21c441e87c70312 0x3e0642788970fd2 0x1bec6d083f11265 0xe941ce860f0d72) (w 0x2e8c213845d04e6 0x1f1c44483df141e 0x225c3f48871107a 0x3d945b04f87909e)) (q (w 0x5440c1881b1f0e 0x1fa40a18153029a 0x6843ac81970f3a 0x372432d849c9f0f) (w 0x1174606892f01e6 0x12fc5a588950a76 0x12b43b283b50962 0x1f404588891362))) (q (q (w 0x118c02483d9083e 0x13b4277818f1852 0x1dec3ce87591f0e 0x1f1c0ce81970342) (w 0x213c3f4887310e2 0x10826e4cf810322 0x12b425783bd09c6 0x13f428086fb073a)) (q (w 0x22435c88311b92 0x20f43e381850116 0x3726427889710e2 0x206c7ce83511ba9) (w 0x225c4398dd3176e 0x3e245b74dd59062 0x9bc105901f04aa 0x44c3bd88031baa)))) (q (q (q (w 0x37240c780fd020a 0x4344c84dc98fd2 0x172c81f499188da 0x9cc6a184a91e76) (w 0x22241ef8a0f09e2 0x1fa47be89911b92 0x3e1c4184dc9909e 0x282c4014dc99b92)) (q (w 0x38cc3ac8acb010e 0x174c040860f04e6 0x283c66a8c9d0b96 0x21cc0fe82151112) (w 0x372442788970fd2 0x51c3ce814d0286 0xd12040c1531036 0x1e7440d80811eca))) (q (q (w 0x2060a1814702a6 0x206c507c1fd1e6d 0x20c41378dc11e76 0x1f43bd88031baa) (w 0x100451480fd0eb2 0x2040c48a570316 0x1fa444b884f1b92 0x37267b5881a8103)) (q (w 0x44c3bd8dd31005 0x81c0c480fd020a 0x1fa443981fd1b92 0x1c5449584489b93) (w 0x33dc44781e10eb2 0x2d9412d8dc117ca 0x200c03e8d9f0586 0x414089818b0ef6)))))) (q (q (q (q (w 0x1fa4439818901fa 0x11266e4808110be 0x112440d8dc3112d 0x5da224c08110be) (w 0x28c04f84b113ea 0x11240a180fd1d42 0x6b4040885f1ee6 0x244047871501ca)) (q (w 0x3dcc2de409f8fd2 0x206a051c08110be 0x3dcc224892b82a6 0xd0a4fac08110be) (w 0xb8c13e89f51a8a 0x9640eb814310e6 0x3dcc22480a30fd2 0x24aa051c08110be))) (q (q (w 0x28c4018bb71596 0x217c7b984490286 0x34c481540a38102 0xb0c17b8bb7058a) (w 0x6b435387e910e6 0x27d4089880293eb 0x50c05180fd013e 0x20442f8f730892)) (q (w 0x50c49a892a813f 0x3dcc224809f176e 0x360c3ac808110be 0x20442f8f730892) (w 0x9640eb9010813f 0x63403e80450106 0x44c051c7e9107a 0x20442f8f730892)))) (q (q (q (w 0x373407e8f6293eb 0x3e0c4918dd31b3a 0x21cc19489f51006 0x27c7b986a70fd2) (w 0x1124495808110be 0x27e040885f1ee6 0xd8440d8b110f39 0xdf41bf82fd132e)) (q (w 0x12ec44a88310d4e 0x50c2588bb7112e 0x27c12e8f730892 0x225a04fc08110be) (w 0x3dcc04f852109f2 0x217a04fc08110be 0x225c625808109f2 0x27c040885f1ee6))) (q (q (w 0x1e746a2881a813f 0x1fa4439814702a6 0x217c7b98449047a 0x24aa4fac09f0102) (w 0x27d43f4809f1776 0x20442f8f730892 0x206c4cb88969257 0x97411a8831068a)) (w 0x50c04f89f51256 0x20442f8f730892 0x103 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,810742500591001615),(9,599230081112272506031817818137),(18,1089993168164937842),(19,96768768417927),(27,294038529024806127799149902587692237193230),(31,53199119357152700186869899),(41,66497856892333821558685842),(45,71335035919336430667686027),(50,9187577560622870315190),(54,9187482954240879911051),(61,515044717463179285298995609736),(64,16242172018),(66,544965794031935510),(70,131956496654414),(74,11678122127),(75,12215058583),(78,7969808679346279465096),(81,4908778913434058625497054593597457),(83,9187564020133751349421),(88,14026924169),(90,62871559003796005113151628),(95,16617134962784302054722305859055173642),(96,155185376532037884664650669302644708974618),(99,4966318099),(110,1089987120515678387),(111,1080966727188471920),(117,8117409665079062012051),(122,174),(124,36558070215489262838693944951468851343),(125,534854175943384603354314457224),(138,10847144913293225115688),(142,136127569615129002432285129598479695527951),(143,9150670557827942441133),(152,8117544776917985763467),(154,557135888647129120346935074961),(155,292766964819165209),(158,74054676404190571306074248),(165,14351864159359312551942),(167,136123914217843325402955460236763042357254),(170,14942159969718018203654),(171,1121528813870252141),(174,8966094986712948678689),(175,66497783078335928956305556),(176,819735405792378934),(182,37887561937070504306817571568208683144),(201,10470228001),(202,10470162465),(204,15033663521),(207,794649),(211,68727194738717),(212,563012082808250445),(213,73145620441881707365015631),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(228,14905419600110310195234),(229,95117554827398),(230,99515601338502),(234,194621209362531),(236,544997684231462953),(238,247604330274300416515931127814),(239,73148535324721966241169440),(244,100067236438150),(245,126455515504774),(246,126456052375686),(248,56631425966121),(251,563009333223759931),(256,481918149437112331),(257,1342104577746755594),(258,1819512526527094794),(262,102815948316811),(264,544997684231815238),(269,837765199746654346),(270,1053937981860438154),(271,1053944578930204810),(272,1053944579064422538),(276,35738087669789),(281,63228093333537),(289,1094477526070567053),(295,609136625549137739147224154191),(297,52896776793889853436854294),(309,247607352588871973286095110160),(310,4549765824629638897329384956401086600745123856),(315,8670987639222433071242),(326,11289668611578937106450),(327,757653760826854216819632455698),(328,282270278373146871828672757766),(339,837769598330101906),(340,1089971177462849682),(341,1089973376486105234),(345,9150287690829002579996),(347,66524816007218),(349,544997683829006368),(353,564568062502270435742046142606),(363,7301964596777753263759890567290920),(365,56630352404535),(371,1085496717980631215),(372,68723839205405),(373,128653330301021),(375,128653330300961),(376,9187568547372878717108),(389,75264598474125007992398033),(396,614054529363309102598229131288),(407,4612194984015327518779),(413,1080949679992610849),(430,73450914551760239067619503),(434,1080993118353334442),(435,2515266397298923014271456770277404),(439,842272098311438490),(453,1099011913835569335),(463,75264303285683031262011567),(464,57181517660233),(469,14462706763836066160646),(470,8560329705973458714759),(484,1121531563387527369),(487,73450471631719894493651082),(498,127005942538390),(499,262466865186225991416331452422),(501,15705284811),(505,58830449418317),(507,13429788193594314154028),(510,2515288693821595278891962281033762),(512,2147696665),(516,129207784546474),(517,129207784546445),(518,132505983885488),(522,73450434868820735185657884),(542,508960089374588960),(544,4908937406031584681119316816822304),(547,123315045737121698873409602),(549,1116994974383554617),(554,74962477708695191502094511),(557,1121528812594897041),(559,1099011914909606109),(575,112434676557185976996626482),(582,1108019114164265138),(584,8154420235271450837128),(585,136355885293748),(586,68917073743773313178796185),(593,75264709154589450316447916),(596,373842204747317262),(606,132506923163821),(613,18943527341845455222032442575091482664),(618,1121521666105114777),(622,1121523314298642585),(623,1049461873043996824),(624,74961702850853658038632600),(627,85767141990433),(639,1085496168560591049),(644,1080993118353457324),(672,194620672491619),(673,194621209395299),(674,16242262243),(676,15705358563),(677,16577749175),(678,136355885326525),(694,56631426146342),(697,9113741038131101425834),(698,128106460790951),(700,71032915320553545561235631),(702,40878689882194926101227705245991624732),(703,1094503917638443174),(714,108807788399861599707005000),(715,297137347494716228791800496162),(716,108807751488354105707266086),(721,68725986951200),(722,136355549880550),(723,9187586568372216447160),(724,136355080093896),(725,136355549880520),(727,277328793864097631546246447120),(729,4612167954169078308890),(734,9596829718),(735,596758131813980357348623253679),(737,1080993118353318063),(744,1094498969231777973),(750,13429734148749316948012),(751,329432381835976230665545869401326554161184),(752,8486020249993129574442),(756,9187564032779745624237),(757,131957302051020),(758,130307833176236),(759,131957301805228),(761,1393953121746632968303263586001536476629843974),(763,170161290326087664044354274690246740557856),(764,36574175444400737622622240),(779,284756435575684562473986506758),(780,1393959929221801902705929776795895486736629794),(781,4612203982967640916019),(787,1085496716772614289),(789,9187573052623585460403),(790,508950193568358414),(792,1080993118353219754),(796,74357904041854541525115058),(802,9076892583231646769298),(805,1393961290351289868872409633434296028668166178),(807,13724918087124272259124),(808,13724936101522781667380),(809,10884029392041627942946),(812,56630218186826),(814,136355885498548),(815,134706416484532),(816,136355885252788),(825,37783101264017565820608544),(826,9150666051479267958950),(828,277330306792439746886575341625),(836,14160691222),(853,14351864145614343323654),(854,563016481592983602),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,2312442301262406305528384630046738),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(863,12550774955),(864,193138594659002634868287946758),(865,2269453),(866,10220333918252827754502),(867,9150670556728430821548),(868,277331515939561726010775109666),(869,14794739135668052885538),(870,3187043),(871,1108019107385008157),(872,16309272759),(873,32989308665885),(874,1103480874954039442),(875,63228831531087),(876,30225285546889652440727562),(877,32040223802813787805122570),(879,3350827),(881,131957167767739),(882,3186995),(885,3350835),(886,136349911810081),(887,68727262158908),(888,71031291772808704330825754),(889,126455918198886),(890,2028448957264014187361744988487686),(891,14647165200672710262850),(892,544997684231815247),(893,15052993570294320398402),(894,2990435),(895,616563963369134864528970277043),(896,1080993118353498284),(897,508966138433773641),(900,3285329),(903,14942313105852063088706),(904,3285347),(905,3285353),(906,1089951383434608754),(910,277330306866150144393750085666),(911,1089993167829090318),(912,2250768520160596983833),(914,136354475212833),(917,702641815480746017),(919,297140974714950986839901093940),(921,1116972981198831736),(922,1053922586415644778),(923,1090000867430719627),(927,58830784954447),(928,1094477526137757862),(934,15033565217),(936,74962366933647457199980577),(945,684627416971264024),(946,1058442131310518414),(961,1121528813870399688),(962,134702725243034),(968,15704121379),(977,75264709150085300128121016),(978,16309346526),(980,792729753295634571),(982,837749804301860922),(984,80273610948672),(986,80273610948686),(990,14942407690241203339330),(992,2434178864865468816020628893401122),(994,45085278945350),(996,1108019114164330709),(998,123616834470152191827386402),(1000,12081004668),(1002,1080993118353596618),(1004,544992186337779753),(1005,68727195131983),(1006,1108019665061036244),(1007,8892344075503913009312),(1008,136351656296505),(1009,20771621605574722358532351492748804162),(1010,1094497319091937461),(1011,131953946189936),(1013,36271648783040158756298792),(1014,9076892587632847724757),(1029,1089950282312065105),(1101,9076843046387410452654),(1102,6980165667),(1103,132505983983792),(1104,75264709041941176388124729),(1105,9150621011627119288416),(1106,3959685142),(1107,842270991215689753),(1108,123157785346075),(1109,20771641885506027784754795814830178338),(1110,544999334170386520),(1111,126456320278555),(1112,594245071879327059109264850984),(1113,1026940026280878283),(1114,1058448728514674830),(1115,8228076619822955438215),(1116,1094478076094898346),(1117,3959873568),(1118,1080949679992578107),(1119,8228076619821613260947),(1120,74355727132310540476743706),(1121,3959685134),(1122,74357866968201516813566098),(1123,63225945612343),(1124,9076843046385531347079),(1125,1094477525801844870),(1126,282280554095039643588122443794),(1127,544971292731129894),(1128,562985691509096496),(1129,136355885252793),(1130,1121531563520761913),(1131,1062978716488294539),(1132,8892389114799929794740),(1133,609136323133337007339762794670),(1134,725165861937872960),(1135,1121528814205984944),(1136,4362289177),(1137,1044962122311065775),(1138,8892344075504450085024),(1139,1117025760575848565),(1140,1040432131049119914),(1141,1040432131183337622),(1142,1117015865104793657),(1143,14315123807345938333762),(1144,109962371137673),(1145,1085496718383653069),(1146,9187573042176412975271),(1147,9076892557942543712427),(1148,4969792062786372008726957361684627),(1149,35738154827793),(1150,83568118734874),(1151,1062978718233223343),(1152,1094504467595583658),(1153,75264266396644052610711631),(1154,1044962120432017583),(1155,1040432130981970062),(1156,102265050898493),(1157,562985690770702365),(1158,8929061886975671803965),(1159,133056610959386),(1160,1094503917638443206),(1161,544997684231585830),(1162,126449206427662),(1163,8634112177563386011744),(1164,67404403669581404814123143),(1165,9150693079674101858514),(1166,131953878499355),(1167,74962293182678518501597357),(1168,8966122023157207605398),(1169,9076640358562769608851),(1170,132505715417264),(1171,8966153550553824026798),(1172,7718092819),(1174,129206173802669),(1175,131957301846188),(1176,136351858475181),(1177,130307833036972),(1178,102816753819802),(1179,9187586568370404130969),(1180,1115127105272572548936901141727482351823437830),(1181,563016481593196636),(1182,1121498024322383898),(1183,55616491349509745386061958),(1184,1053908840372183095),(1185,1117021357562339383),(1186,369338605187055638),(1187,8633913992245169733770),(1188,136349642858551),(1189,9150639002935414358048),(1190,563016481593065532),(1191,36574286196933771584348221),(1192,16242229475),(1193,129207784136843),(1194,129207784038539),(1195,544971292731113504),(1196,170161124192880507379636556270046649131042),(1197,1085495065290580110),(1198,103915594293390),(1199,517946946456313882),(1200,132506722107501),(1201,66528306159694),(1202,13355335702),(1203,131953073455153),(1204,563012083009683516),(1205,1004403884255756423),(1206,563012083009585200),(1207,702630265642000443),(1208,131953543487632),(1209,9150670557827942711496),(1210,1121521666642092236),(1211,616568497431330798638334640328),(1212,9150675063621358059576),(1213,1053968764360220736),(1214,75264709041973613390823472),(1215,75264709168105197135397064),(1216,37783396497502685851615297),(1217,126455515504777),(1218,1085492869623087313),(1219,9187586567272167833812),(1220,1013431976446238880),(1221,9150598492535645274264),(1222,1094477526070542490),(1223,8855495625551522644155),(1224,5301813267),(1225,1040432681274704047),(1226,1094477526070509718),(1227,562985691509030944),(1228,133605830910135),(1229,1107986125795041427),(1230,563016481593032760),(1231,4612194984016132972623),(1232,247613398214211335395356065798),(1233,309521583517061521460642988061),(1234,1108012515953549478),(1235,562985691307573277),(1236,1058448721131798560),(1237,1121528813870252208),(1238,414375701240823823),(1239,1085496168627699916),(1240,30226207992195121533763590),(1241,68725986992208),(1242,9187573055923462529205),(1243,1026944424662892697),(1244,132502963167313),(1245,72845455022300008735309849),(1246,58830046748701),(1247,1085496168627806416),(1248,69823878608786598065922194),(1249,134702725243050),(1250,32437740740630),(1251,85772108693537),(1252,62871522110311706454532236),(1253,68725986902042),(1254,5906251831),(1255,8966176068551893532811),(1256,1107994922089635975),(1257,19949416044135956002979846),(1258,66525151305750),(1259,57181517660239),(1260,1108001519159402643),(1261,43432856961041),(1262,68725987016736),(1263,544988886527975456),(1264,51132592922694),(1265,125356406628524),(1266,1121529911972421813),(1267,66525151551513),(1268,16712098014),(1269,3959685145),(1270,8523413698177427456135),(1271,75264709168105747360973009),(1272,56630755057686),(1273,56630218186769),(1275,5906153527),(1276,9596829722),(1277,1067482319471329453),(1278,43432454307847),(1279,62870636662092568835793031),(1280,463919145432834073),(1281,56220806559247735596744762),(1282,1013431975439179921),(1283,1765467132310904838),(1284,562985691509047338),(1285,3691249678),(1286,43434400546833),(1287,770184260119650330),(1288,102265051611192),(1289,1094477525197996179),(1290,6174621755),(1291,8929305122037949988920),(1292,1085496716571312273),(1293,1121528813870252205),(1294,37783396483986388673036367),(1295,586851588373261827712784408718),(1296,9187586567272167874776),(1297,1094503917638443208),(1298,56630755082319),(1299,75264709159097997880393908),(1300,3691249690),(1301,41377211440803830062539842121656148121),(1302,1022383643450728518),(1303,1121529912375042229),(1304,1121529913046130869),(1305,112163810771143),(1306,3758546994),(1307,1108013067185963208),(1308,614091407615175588478832771220),(1309,481939041164943371),(1310,614092617278932528298211213510),(1311,4027015210),(1312,1121530463808970968),(1313,1121529911972389045),(1314,8634112133580571549710),(1315,8389279773),(1316,4929207434422819854418668634185878),(1317,73752592536779443454320793),(1318,129758144512204),(1319,1085496168560664777),(1320,310374907388481571281560244770004614103176),(1321,247613398214211335395356106770),(1322,562985691509096480),(1323,43432856993809),(1324,43432857018385),(1325,125356406571179),(1326,103366643630131),(1327,131957033582792),(1328,3959627793),(1329,58830046773327),(1330,1053965464550211610),(1331,7718240278),(1332,1393961290849851779343701017153408306982101026),(1333,1121528813870399705),(1334,103366642786331),(1335,2454431560583041301546289728946210),(1336,8301958157414907936913),(1337,7718125594),(1338,8929070911221921120426),(1339,37783396411922745173442592),(1340,136347495702621),(1341,88515048570928),(1342,614088988508747883508341940279),(1343,3691249693),(1344,237593),(1345,30238717460505),(1346,66497229585940075653529739),(1347,9150679559526753444023),(1348,15089733908563664945162),(1349,123617277192009961460531234),(1350,1040432681274515591),(1351,1080992563898875963),(1352,1094478076094898330),(1353,9187573055923462873301),(1354,2028448958170856148560897942634506),(1355,68726658031645),(1356,8892267458775312760857),(1357,13624041498),(1358,14564352151),(1359,7718240326),(1360,8892344075504718160017),(1361,75264044999740253053100177),(1362,9076640358011872919699),(1363,74357903825628976409706522),(1364,123314123350373469155549250),(1365,8892357587953001930905),(1366,247613095982760934787933880326),(1367,30226392473148856534827030),(1368,74357535129494363737350322),(1369,616568497505077240885111349426),(1370,9187564044875917402320),(1371,9150666050919712948272),(1372,130300517449820),(1373,20771540470983943131799324541116284994),(1374,8965964399368870273158),(1375,16711999710),(1376,132505111232621),(1377,544757697290793403921059741836),(1378,1103507267864068296),(1379,4612208499213262880850),(1380,98414076256338),(1381,842273747780214938),(1382,7718273050),(1383,65288746488181016082055303),(1384,8120844313),(1385,68008940267284168001929271),(1386,960679253107081232129213087776),(1387,134706416558269),(1388,129205167079578),(1389,792729753094414482),(1390,16711925943),(1391,8412557571359201681579),(1392,2535600817311215543840439949131810),(1393,8855495625549374685325),(1394,1121523865665069209),(1395,8966198612941531087050),(1396,614091710584585833374241325254),(1397,15503966391),(1398,74962256289213461228847200),(1399,66528238559257),(1400,247613398214211334845600251910),(1401,30226244899195719585644562),(1402,73449143452635238231269527),(1403,2535581007851665260734022372622370),(1404,2028448958170819259558757159518214),(1405,56630218186766),(1406,6457126128998823690272),(1407,30226244899195719585644567),(1408,563012083009781840),(1409,136351656902713),(1410,58829375660091),(1411,1094504467595583690),(1412,117570471193471488761184273),(1413,7785570402),(1414,72846451650961772264423600),(1415,74962477695182193261142151),(1417,11879686289),(1418,1058448728716075162),(1419,1000293334364091801536485982242),(1420,74962366992199753001500882),(1421,112434676561689027271131220),(1422,1094503917571096746),(1423,563009333223710749),(1424,48383813828615),(1425,136351925371000),(1426,2535600816102142132265419658395682),(1427,222108463186019),(1428,58830449516621),(1429,1121523862846480534),(1430,15089733922307694616582),(1431,111605799575566),(1432,563016478237302816),(1433,1108012517094400166),(1434,563000535318700064),(1435,136355885252797),(1436,16617053865335653605904364093481017350),(1437,1094504467595583709),(1438,1089975025887764626),(1439,8929066404872709161106),(1440,846779544618074167),(1441,9187586561773535674520),(1442,1058449279075721355),(1443,563013732679901244),(1444,1823994135250690054),(1445,1026944424931295389),(1446,4612231016109069262889),(1447,68917073752784910748811421),(1448,292766414929133593),(1449,102816485294234),(1450,338961451164219057876570628632746325270593),(1451,100067639132214),(1452,1108019114164297941),(1453,1040428282691068039),(1454,571995700228919244502520504368),(1455,1085463728873414798),(1456,1058449279075868826),(1457,8966176092744169758924),(1458,1085463729074946190),(1459,14564352146),(1460,8633913992795529773222),(1461,1085463728604979342),(1462,9150684072475383972018),(1463,129207784259722),(1464,1094478076094660755),(1465,8117414157133615882380),(1466,103366643761299),(1467,544755278406032920444407013520),(1468,2147721230),(1469,252231818991026191),(1470,14228807835),(1471,8929066404873044705419),(1472,8597218681173656813710),(1473,8670811983992618975386),(1474,98416425255046),(1475,74357904041848494076903570),(1476,563013732276854829),(1477,9150693079674101596338),(1478,1040432681274695830),(1479,788210208669253766),(1480,74357461319984127709397126),(1481,9076838535089524097190),(1482,1058470169796796589),(1483,129204025663563),(1484,517946396499173414),(1485,29922832695026112912244742),(1486,18943791099827918869356493720864964640),(1487,1108012517093924999),(1488,6272455997144257134671),(1489,68726658080847),(1490,1053968762011246606),(1491,8929278100439850025010),(1492,1121528814205796553),(1493,508963937799503889),(1494,15772115115),(1495,508960089509019662),(1496,75263159357832243644145800),(1497,1080966175620202523),(1498,1085496717980573866),(1499,133052987965554),(1500,1026919682899566764),(1501,846779546095444141),(1502,842269349062525062),(1503,6936818041062713081990),(1504,846779546095444138),(1505,12081004608),(1506,1116971880143011856),(1507,9076622340865188372615),(1508,9150693079674101637298),(1509,8892384613396708196527),(1510,534850549165912247018506551430),(1511,102816283992218),(1512,136351858450599),(1513,1040455772025577638),(1514,1108012517094113414),(1515,1094503917571063974),(1516,126449139376192),(1517,73148313846684093688717361),(1518,9113750043681558446218),(1519,102816753819818),(1520,14832787602),(1521,6862977020473640075402),(1522,842269349196808334),(1523,131947905556497),(1524,74357866968201517417545863),(1525,824254950485901447),(1526,8892375604000980631728),(1527,58829241442374),(1528,58829241442318),(1529,136355683147854),(1530,8302034751048058667164),(1531,126456051728466),(1532,8634112154473641828406),(1533,435806883542358030672054009992),(1534,30226208005707572233650182),(1535,1058470169796796554),(1536,129207784521915),(1537,9113745542284175786150),(1538,16510673125),(1539,14832705692),(1540,9076838540035648512135),(1541,6494042137350181625991),(1542,1026944424327389329),(1543,96768768532615),(1544,75264709159097997880393907),(1545,8228076619823022727334),(1546,1085496717980590253),(1547,8117414153834745462817),(1548,1103504516803125429),(1549,130303873360038),(1550,508960090381475872),(1551,544997684567400496),(1552,65289410557456870878118033),(1553,1085496168560730313),(1554,96768768688143),(1555,72846193360510996046348500),(1556,58830046748698),(1557,136355549880537),(1558,131957033476281),(1559,68727597703248),(1560,116562394153159),(1561,609122721168231740982466625682),(1562,563012083009732650),(1563,4787193422950786419182440184782988),(1564,517972787932479526),(1565,1116994972370542650),(1566,1116992773347287094),(1567,136355549880529),(1568,9150670556728430928048),(1569,8633913992245639692430),(1570,131955691233424),(1571,128651182596171),(1572,9187564043223428407462),(1574,96768768655499),(1575,74357866968202067710476454),(1576,614091105974070521880817033358),(1577,97311141593120),(1578,1121529913046352050),(1579,30238516133913),(1580,8928787144304966893600),(1581,1103511113872875695),(1582,1080963972637270070),(1583,109961297395849),(1584,65288783476248604570755208),(1585,616566985868155841590272065680),(1586,74961998034774437586477204),(1587,8892389114796842541198),(1588,517972787999858726),(1589,72846414644858892733243558),(1590,15235530935),(1591,8892393607393635139616),(1592,57181517504550),(1593,96768767614991),(1594,224308023345251),(1595,14027415690),(1596,129204697268362),(1597,1925349),(1598,16175112368),(1599,15436054599),(1600,277331515939638287204775952418),(1601,73448995856160252102754368),(1602,9150693078025170075814),(1603,1040432130981437511),(1604,1117019159747502185),(1605,8671010146774538379437),(1606,8707921672960638042284),(1607,9076892560141902586022),(1608,56630755057689),(1609,9150675058121249792105),(1610,9150639029324163661929),(1611,1026919682832433294),(1612,136351522848888),(1613,63229099892762),(1614,58830449401898),(1615,1058449279075877039),(1616,1058442681200779430),(1617,8965964399369407094918),(1618,8892357563211104788655),(1619,74960337634145321691955320),(1620,1062978719843836079),(1621,15235186860),(1622,9150666051479267631279),(1623,1026923531660058796),(1624,125356406571175),(1625,8523413676186657964167),(1626,153825742750172195952898288657786420150278),(1627,30225396254380090508771338),(1628,9150404784419448447030),(1629,914334090999971996),(1630,544999334170386488),(1631,500184299868763656465291255862),(1632,8670811983992216232071),(1633,6936818042713054355603),(1634,1094477526137757831),(1635,609135415000036175628993880199),(1636,153824247165813226898073070772647151149090),(1637,842269899086995622),(1638,5030641769895663143927171817840815),(1639,66528171204630),(1640,1107986675684991111),(1641,1121531561172869304),(1642,59380809195562),(1643,1121528813870317752),(1644,338961451164219056969728689969184767828033),(1645,9039999100032365584554),(1646,43435071553553),(1647,73148535320183177677905952),(1648,128655343714396),(1649,1040432681274720431),(1650,20771641892937597656624166709823340578),(1651,517946396499173398),(1652,1022419932166848682),(1653,1121521114201645228),(1654,98967590469656),(1655,8486524694388450672815),(1656,8523413698176957669511),(1657,128654941454442),(1658,43434668982289),(1660,136904567415000),(1661,12081004622),(1662,123152483745867),(1663,1089968424253620256),(1664,544755279439118145865691332752),(1665,12483526683),(1666,102264782405655),(1667,12215058455),(1668,1053942373731975182),(1669,3758546982),(1670,32439284244505),(1671,35738154885145),(1672,616568496914713866637732675733),(1673,8892389092256384262289),(1674,9187586568370605498539),(1675,9150422813657874776121),(1676,1035911484024561697),(1677,1121498023584800846),(1678,136351858401432),(1679,8744693534779314937998),(1680,122408351372412926619615298),(1681,9076892588182737838289),(1682,1089973375210848370),(1683,123315045737123898500644930),(1684,19940793260981850140194676532354359330),(1685,846779546430816403),(1686,13623853115),(1687,37783396483989134968823856),(1689,37783396483986936012668976),(1690,1058442681200550027),(1691,1058470169058599051),(1692,842269899086766219),(1693,1040455773703159951),(1694,4908925024515645452495703092240432),(1695,824255500577259655),(1696,9187586568371209437337),(1697,1085497267669303441),(1698,8412566580757278351517),(1699,1080963975791575094),(1700,68917073752784907527233681),(1701,8412728729584041926801),(1702,508963937799643153),(1703,1108019114163978386),(1704,9187573055923462873261),(1705,96218407903247),(1706,96768768688167),(1707,53199193189111658608508943),(1708,75263934134590289566924945),(1709,14351864157160289263626),(1710,534845714274322056791045767302),(1711,1013430876397371481),(1712,1035927981665935530),(1713,8302034753247350333593),(1714,1121528813467541680),(1715,68917073743777711762178193),(1716,75264524628598619127906464),(1717,8412728729588269785233),(1718,9150666050929243381857),(1719,75264044999740253590356128),(1720,75264044999740253589995677),(1721,309519770608064546719953993776),(1722,1010196553185014907750503055410),(1723,63223663550475),(1724,9150679559526484951190),(1725,9076892588182670196870),(1726,58830046748731),(1727,129206173704365),(1728,1053942376080785434),(1730,128104312660038),(1731,56825306493165181198278796),(1732,1107989424464371878),(1733,63228831457302),(1734,9187505493132019638417),(1735,65288746582760457151651976),(1736,8928926761944890572860),(1737,53332220051488),(1738,9150404801458388541468),(1739,851283146125320246),(1740,1089999764898365466),(1741,7785570354),(1744,130304678666394),(1745,9076838540036118274182),(1746,548886),(1747,11812520078),(1748,11811479567),(1749,3288653839),(1750,544971291791458321),(1751,292764215100571665),(1752,1094503917571121322),(1753,1058458625931321514),(1754,85767141990461),(1755,2028436574841048498591740620718112),(1756,8670811983991545217166),(1757,1058458625931436205),(1758,8389550109),(1759,8486047271590289784896),(1760,842269349196734606),(1761,68725986779168),(1762,8892172917275381571719),(1763,284756435243629658348332335110),(1765,9150404794861318774800),(1767,8412719701495811309740),(1768,131951865233435),(1769,68916999808164484594475158),(1771,8121000024),(1772,517946396431958042),(1773,145657469730896578290034604044681839067154),(1774,53331481591834),(1775,15052993577442018426946),(1776,8523400165938068398215),(1777,10470252679),(1778,1058470169796780186),(1779,6899861494274374975636),(1780,8966176069101917806726),(1781,20771215915288153484462613428554760226),(1782,134705476690092),(1783,12483518599),(1784,819708464401399840),(1785,102266795638811),(1786,123314603015258981840576578),(1787,534850550051387489403224064134),(1788,66498779112442267255906444),(1789,55315034689386229911437448),(1790,9731956875),(1791,8929233021562488848416),(1792,73450582474313923336487065),(1793,1099011915513651410),(1794,66800826302568819349110920),(1795,8634098644228005576842),(1796,1121529912375025817),(1797,16616688715104353277841031299877453839),(1798,960678044181140017559575461905),(1799,851283145453584412),(1800,247614607029336973683879657478),(1801,9150404814659708788793),(1802,98967590502428),(1803,1035930174178779194),(1804,131953476337776),(1805,7718322226),(1806,63228495749175),(1807,74962366888605413948203191),(1808,1085496168627544240),(1809,128649974784093),(1810,12482887707),(1811,8707921672960839467182),(1812,614091710584585833374241366214),(1813,52896887902249042893193350),(1814,58830382293021),(1815,8855473044874511269958),(1816,8966176092740612628618),(1817,125356406612139),(1818,32437740740622),(1819,9187573048776301641900),(1820,74962256289192566078259256),(1821,65288156192370657376477319),(1822,1108019114298212524),(1823,1094503917570834570),(1824,102262903144462),(1825,8228076619823156764810),(1826,8671005642625423638703),(1827,1094503917571096749),(1828,102265050628110),(1829,131957099700302),(1830,1080992559604023356),(1831,465519862336850895076083253388),(1832,1094477526070321287),(1833,508960090113040416),(1834,12483264539),(1835,32439284269081),(1836,1058470170803527819),(1837,544997684231733304),(1838,1103514962096447634),(1839,6752314569879196680216),(1840,66498779342142890883367052),(1841,56523075042764573104979992),(1842,74962366776000577105117318),(1843,534850550051387489403358281862),(1844,15906275499),(1845,74355689684879089001037850),(1846,1080992568462647392),(1847,3959660569),(1848,1035911485299933273),(1849,4612231016111888195632),(1850,508963388043436046),(1851,1117025756146049113),(1852,9076838541138515624108),(1853,1108012517228445868),(1854,1053925883809448025),(1855,10133700622),(1856,842273747645841542),(1857,544999334170386529),(1858,116008678514822),(1859,123153624801369),(1860,94012271190042),(1861,129204428840975),(1862,837755300919640078),(1863,35738087784477),(1864,8412557569709665730702),(1865,1080993112984207494),(1866,30790016966671),(1867,508963389251903502),(1868,1080993118353318061),(1869,15369207841),(1870,6936818045460759527558),(1871,102259816136726),(1873,15033024545),(1874,126450683093025),(1875,1080993118353219757),(1876,522480785875066962),(1877,133056342720534),(1878,7718191139),(1879,1085463728873414795),(1880,8634112133582920499216),(1881,1035949972367810657),(1882,9150670557278186627245),(1883,15435620416),(1884,16242073755),(1885,2312442299146564760276648040136722),(1886,15369764897),(1887,8855495597511828357259),(1888,1108019114163789971),(1889,74962477708694641679433938),(1890,517972787932553258),(1891,517972787932430378),(1892,9150679559526753427591),(1893,10201186337),(1894,614091708628920171944114331676),(1895,16175112400),(1896,11409866767),(1897,96218677297201),(1898,75264561580639609889235120),(1899,4612194984015327404061),(1900,68727194492954),(1901,563012083009536042),(1902,8633913964753821999162),(1903,1121522215793639576),(1904,837755296960413728),(1905,127558852591799),(1906,66497856892329422908178465),(1907,37783212016546748941434936),(1908,6174687291),(1909,79173159346191),(1910,128657893703713),(1911,15033630753),(1912,10469998625),(1913,102264984453263),(1914,9187573055923462799541),(1915,544992183451983894),(1916,8633724795425248198672),(1917,43435071856657),(1918,8855491059272215289915),(1919,563012083009732687),(1920,9664315425),(1921,16175112241),(1922,8855279414832968810608),(1923,4027015218),(1924,14027415695),(1925,1116992773616238712),(1926,10469924942),(1927,1053928083101024338),(1928,66800826086393288456257672),(1929,8966144543904526360730),(1930,6899875013319594303622),(1931,8965964399369407144070),(1932,1022419930287661190),(1933,1094503911664967744),(1934,129205234262170),(1935,842259452384034894),(1936,1026923531458551947),(1937,6899870506965013037088),(1938,1094496219781619895),(1939,9187564043226247004313),(1940,17780452892580211582820877518944419846),(1941,1008906376451637281),(1942,1094478076094898315),(1943,72846082666532452075839521),(1944,101709188136992),(1945,596756014607177867081553363110),(1946,824254950485975175),(1948,11812552846),(1949,11812552719),(1950,1089997561311912007),(1951,59380809351247),(1952,1058448728514551943),(1953,16174686381),(1954,129758144102539),(1955,79169132437529),(1956,8486322025807343648902),(1957,8892389117548709028049),(1958,9187577550726460014753),(1959,7718092822),(1960,8671005642625155195053),(1961,102265050628118),(1962,1089933784134107153),(1963,71333523232276441975726225),(1964,1121499123901980838),(1965,4612194984015663063088),(1966,1121515066753458342),(1967,74357867170859102468620433),(1968,614088988509018130276471324824),(1969,73146911961678590568038422),(1971,53331616178208),(1972,1089956879381569597),(1974,10201784459),(1975,1121496924475826326),(1976,102258876801056),(1978,508950193299922958),(1979,1053968764360048690),(1980,129206643695786),(1981,20771641885506027784754795814830170146),(1983,133055806062625),(1986,68917073743773313178738833),(1989,1116995524341481624),(1990,842269349196734603),(1991,133046813065238),(1992,8892344075500490194977),(1993,56524108186546137139044491),(1994,8523413677836462317741),(1995,74355837817346210112127114),(1996,66528306159680),(1997,1040455772025577647),(1999,132502762373262),(2000,11812519951),(2001,8560307186317866360896),(2002,11812552870),(2003,7674696810111240904840),(2004,9150638968851158327395),(2005,1117023012400824440),(2006,14832722058),(2007,129207784398986),(2008,129205167063182),(2009,1040455771220271277),(2010,9187505471138766872729),(2011,126456052449450),(2012,8855274888140710928435),(2013,15503646887),(2014,9187577554574280925337),(2015,96768433021074),(2016,11409866894),(2017,16174686353),(2018,132506990542993),(2019,127008761233591),(2020,59927343505434),(2021,129205166981262),(2022,129758144315579),(2023,12684992654),(2024,129758144512209),(2025,1085470876840091821),(2026,62129655324743),(2027,8486150840636548497424),(2028,8670811983985437507616),(2029,1108013067185963217),(2030,75264709114055404201541816),(2031,9150693078025170075857),(2032,68916999808164484594475155),(2033,1058471268838662315),(2034,8117288054694178029595),(2035,11812397191),(2036,1107986125593714823),(2037,1094484673970004151),(2038,12282290311),(2039,1094477526070411414),(2040,66526963793952),(2041,9731956871),(2042,1085496717980688557),(2043,1117021360918298703),(2044,544997684231471129),(2045,9076825005597534814360),(2046,15772057772),(2047,9150287690829002063899),(2048,1053944578997272591),(2049,9076892583231847882895),(2050,9866182799),(2051,102815948390415),(2052,1080992568462540842),(2053,74357866968201517417570439),(2054,481935743032877089),(2055,282270278373169389826809610246),(2057,1035927981665935403),(2058,837702519261233174),(2059,1117024661197946937),(2060,1058472368484548784),(2061,4612230989720387510304),(2062,797232250122526735),(2063,1058442131310518411),(2064,102264245583904),(2065,6510321742),(2067,129207784521908),(2068,8375646064413279936594),(2069,8228072115123816439946),(2070,126456051843095),(2071,131947905556544),(2072,1094503917571096756),(2073,1121529913650462901),(2074,32439284269085),(2075,126449743298582),(2076,1010196854678518973768973959200),(2077,32040223802816536584192010),(2078,262473513687866013821801209896),(2080,75264044999740250368745617),(2081,1103450635766685788),(2082,563008783467905083),(2083,1121530462734835865),(2086,1035913683047817249),(2087,9150404801458388541473),(2088,8966185098293821210639),(2089,72846193360509895460462737),(2090,100065222066202),(2091,30226208005708121989464079),(2092,1053944578527314058),(2094,1035930176460546065),(2095,1080966174814896207),(2096,43435071586321),(2097,1094500068743348396),(2098,100065222246433),(2099,4464621029226359300121),(2100,109413219483783),(2101,133048692228146),(2102,72846193360509895460487201),(2103,614091710584585831723093778496),(2105,100066027372558),(2106,136351656640535),(2107,8855491124144945102898),(2108,846779542068420700),(2109,594274089530533616215502471304),(2110,9150666052578712469664),(2111,9187586566721338155123),(2112,1121523313090437255),(2113,6936817975635126517782),(2114,8966158051953823932563),(2115,8634112156672665083962),(2116,1053968761944014862),(2117,833266547921461312),(2118,10402136078),(2119,1094477526070411287),(2120,2332742054721878788398806326329358),(2121,74357534931311790071791766),(2122,131951059927073),(2123,7859263322892843270280),(2124,1053925882802479130),(2125,100614844506161),(2126,1982565),(2127,74962330094207448547991600),(2128,614092617020479928139634638998),(2129,1116976278525190177),(2130,6862873375552018055194),(2131,1080966175351767105),(2132,102264782946336),(2133,170161290386944792446614713809586614599714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae204fc2c111d5 0x2fc4044808b018e 0x11265f78aa907be 0x1492495c0810d51) (w 0x27d60408f7f1cee 0xdea554c6651ced 0x1f345458b470572 0x3f6452a881a9623)) (q (w 0x312e0408f7f0fd2 0x52c1484cf78612 0x342c1718011055e 0x11412c81d703da) (w 0x1c7c0898a2900fa 0x199c25c880311de 0x21c441e87c71552 0x1aa40408f7f0fd2))) (q (q (w 0x225c29284810a0e 0x39dc0408f7f0a46 0x2aa60408f7f0a4a 0x200c1828deb112d) (w 0x20f43e386670972 0xdf41bf86a910e2 0x2aa412e89f51062 0x2047bf85250a46)) (q (w 0x222469e85c293eb 0x223c21e87e30b9a 0xd243f48871107a 0x225c4cb881b06fa) (w 0x14641de80811efe 0x10fc3ac443d93ea 0x2a2c09d8ddf035a 0x200c5db830501e2)))) (q (q (q (w 0x24ac6ff86671fa6 0x20f43e38671087a 0xd2428b87e910e2 0xd843ce837f05fa) (w 0x265c40d802506fa 0x12c40408f7f112e 0x277473b89f50a32 0x10f60408f7f112e)) (q (w 0x213a20dc41b109d 0x26ac79e4519886e 0x213c214843d04ba 0x1b8413647e393ea) (w 0x2e6c35586b9045a 0x62c0c6804d003a 0x2441568715017a 0x313412c84271cd2))) (q (q (w 0x75c0f78dab04aa 0x10e43f1856b0ace 0x22042c2884f1016 0x1f1c4d5860f0c22) (w 0x2047bf8871107a 0x10f412e89f50852 0x222200ec7e9112e 0x2a92136ccf707be)) (q (w 0x337c0f184398cda 0x39fc13688031d66 0x2444278715084e 0x2047bf87e9011e) (w 0x1f400e8895112e 0x1c3c262852084db 0x111421f81c91a42 0x97e5988dad04be))))) (q (q (q (q (w 0x28a221fc1e31d65 0xdec40d834914da 0x200c18488cf14aa 0x9b412c81d7087e) (w 0x97c3ac87e904ba 0x10f444b801d112a 0x21c40408f7f13ea 0x274a136c7c7107a)) (q (w 0x29b42dc818b008e 0xb84087810b0d32 0x7e40f7867d119e 0x206c1a4822d0b5e) (w 0xc244448a5506f6 0x21c441e87c719ee 0x11160408f7f1662 0x6ac08b843919bd))) (q (q (w 0x24442787151d66 0x200c21f8c4d04b2 0x1d64136841b088a 0x17c400e889504be) (w 0x1fa4438883d0f8e 0x9744fa80811efe 0x223a00ec897087a 0x20c44fa801d0a32)) (q (w 0x6ae55f8894803b 0x3162136c1e51981 0x33a220dcd2517b6 0x33dc4184439847a) (w 0x2bac44a8803112e 0xdea21ec081157e 0x15c42e244458612 0x3dfc09b45198c1a)))) (q (q (q (w 0x2d1a2e2c8030102 0x3c9c6a0888f0c7e 0xbf418488950cca 0x200c2e2877b14aa) (w 0x7442f80811efe 0x17161a8843d1112 0xd442e28f311325 0x225c3f480811efe)) (q (w 0x166c7ed89aa8b8b 0x2dec4ab46e18cca 0x1c7c089870f8612 0x1f8e0408f7f1006) (w 0x204370889515d6 0x424a370c43d0a8a 0x19b40f188e31996 0x1dec0738d589017))) (q (q (w 0x2edc5ce8715060e 0x1d6410381d703ca 0x3d8c051825704b2 0x44c514807d112a) (w 0x200c0ef871f0fc6 0x94370888f1016 0x21c43e385c51036 0x7442f80811efe)) (q (w 0x20c421e85450fd2 0x24340d7811a8147 0x2e344e8802501aa 0x19b40f182f517a6) (w 0x15143f4801d10be 0x10f41bf82fd06fa 0x9740408f7f1062 0x1f8c0d540e78146)))))) (q (q (q (q (q (w 0x39e418808101ce 0xbf440d80251719 0x3dfc3f4837f132e 0x20c4051825d0102) (w 0x334c56241ab912e 0x136c29c85351312 0x22543bd86651a82 0xdfc3f182fd060e)) (q (w 0x20c407381ab1006 0x3dfc43980a304ba 0x28e00e885f0102 0x217c4398b4b1ed1) (w 0x6bc7b440e7803a 0x1dec26d80e70a6a 0x22541be837f060e 0x217c0408f7f12ae))) (q (q (w 0x280442741ab803a 0xc2418287c083bf 0x1a941bd84790baa 0x39c1cc8b350d46) (w 0x1f1c29a898909e6 0x2047bf887310e2 0x20c4444801d10be 0x324c6c68758887b)) (q (w 0x21cc4b68b0104d2 0x10a4051801d10be 0x1dec0848eaa8b8b 0x1714447898509a6) (w 0x217c439843d0962 0x20c444480a3003a 0x1d6413481aa887b 0x10f621e88968357)))) (q (q (q (w 0x6ae41881ab111d 0xb7c40d834914d9 0x315c1838d0d1a1e 0x6cc3ce877b0206) (w 0x1b8600e885f0362 0x40c0408f7f1ea9 0x29643ce47158ef6 0x6ac42787151556)) (q (w 0x20c421e86e10eb2 0x217c0408f7f10e6 0x3dfc50641ab803a 0x2b0221ec7590102) (w 0x225c370c6a519fe 0x2047bf84f301ce 0x225426d877a8e2b 0x3dfc1bf8957060e))) (q (q (w 0x1c7e00e885f0102 0x21cc6b5843d109d 0x7442f80810e2a 0x77c3bd443d8356) (w 0x1c5429984b1087a 0x6ac05188810102 0x77e418801d10be 0x1e7444b8ed71061)) (q (w 0x14cc5a784f3087b 0x7442f808110e6 0x77c44781ab1112 0x13cc5a5843c8f83) (w 0x222400e885f10e6 0x47221ec1df111e 0x40c62b818d060e 0x1d643ce81b30ef6))))) (q (q (q (q (w 0x20c438f826917b6 0x1f04258843d0a6e 0x3dfc438883d0f8e 0x6ac00e885f0102) (w 0x225208ec1df111e 0x1e740d88b550026 0xc1c1bd8897134e 0x2047bf8a050ef6)) (q (w 0x222416a801d10be 0x33643ce4013823a 0x7442f808106c2 0x77e53f879c8357) (w 0x22543bd81ab112d 0xdf41bf8957060e 0x3dfc009875904d2 0x1aa2009c8890102))) (q (q (w 0x247c36341ab8cde 0x168444a895704ba 0x4c4478985135e 0x2047bf87e910e6) (w 0xb54051801d10be 0x20c408e838f071a 0x28c73a88808027 0x213c22b8087111e)) (q (w 0x7442f84590eb2 0x170c20d881a823b 0x2047bf87e9112e 0x28c4a8801d10be) (w 0x10f6009841b911e 0x2aac1a88d0f0ef5 0x21cc40d8d251062 0x225c00e885f0102)))) (q (q (q (w 0x5bc0b58b608f83 0x135c337416b980e 0x1f04354816b0a66 0x7442f8081087a) (w 0x1fa400982d50146 0x1c7c418416b823a 0x204472892504ba 0x5be0b5801d10be)) (q (w 0xc2467b85df06f5 0x223c4408f7f1062 0x28c4a8801302de 0x4740b58d6f112a) (w 0x20400e885f071a 0x2040d5411d90e6 0x5ae33880a305aa 0x2047bf81af03bd))) (q (q (w 0x4ea0b7c01d10be 0xe640b785350932 0x21cc01282150812 0x4c05189510102) (w 0x225426d811d0fd2 0x6ae00e885f02d6 0xdf4114825d2025 0x14d45a580e70f3a)) (q (w 0x2047bf87e910e6 0x5bc00e885f0146 0x1dec26d81ab1036 0x7442f82fd060e) (w 0x5ac44a811d05aa 0x312c44b411d9062 0x4e0098831023a 0x12c44db89bb0ef5))))))) (q (q (q (q (q (q (w 0x217c0408f7f10e6 0x1dea08ec831003a 0x25d44db889520ce 0x220400e885f10e6) (w 0x5ae25888310146 0x52411480c10665 0x3dfc438881b121a 0x1e7400988310102)) (q (w 0x4c56e88028183 0x35ac3bd41498102 0x285c13483170eb2 0x2044398895213e) (w 0x12c4418801d10be 0x2d1a0b7c0a3111e 0xdc439889690c9e 0x3dfc43887c71622))) (q (q (w 0x6ae44b88310102 0x16140128b2b05e1 0x6ac4cb85fd1036 0x3dfc17e830f0626) (w 0x4c40188310102 0x6ae33888970b9a 0xdfc4d38bdb0f39 0x5bc26d877b0356)) (q (w 0x3dfc447841b1112 0x20c400e885f0102 0xd846c8416f912e 0x25cc0d785cb0f3a) (w 0x4744dd838d0ef6 0x225c41880a31efe 0x217c29b816f0962 0x52444a8081003a)))) (q (q (q (w 0x4741c680e68293 0x2047bf889506fa 0x52444f825d1062 0x135c073837c823b) (w 0x3dfc44f825d023a 0x217c0a488310102 0x32a4444411d803a 0x104c07389690182)) (q (w 0x223c0b5838d0a22 0x1fa40a484f3023a 0x28c4a8801d10be 0x206a060c8971062) (w 0x9a444489970b86 0x5ac22987590b8a 0x2047bf87e9111e 0x28c4a8801d10be))) (q (q (w 0x39e06088971062 0x213c4db8c910ef5 0x12c406080e708a2 0x220400e885f10e6) (w 0x27cc44040c18146 0x1d6442784290146 0x39e00e885f08ba 0x13cc44b8f7f0dc1)) (q (w 0x20406080e70a66 0x288208ec01d10be 0x2a6444a85a10cce 0xd843ce8aab0ef6) (w 0x39c2998715023a 0x20c40408f7f10e6 0x30444b80131006 0x25f2073c01d10be))))) (q (q (q (q (w 0x222484f85cd0cce 0xdfc40d82fd0b86 0x2047bf87e9132e 0x30444b883112a2) (w 0x200c05180e7111e 0x2f6c820411d8026 0x3e5c17e89a70f3a 0x3dfc3f488730cce)) (q (w 0x1d6444b801d10be 0x20c4073888f04d2 0x20401280131006 0x6c476b879c804b) (w 0x10a4299853909e6 0x22240128c931602 0x2043f485c31a72 0x225c4a8801d10be))) (q (q (w 0x1d6412e80a30182 0x39c447811d04d2 0x1f4461401d9062 0x295426581fd04ae) (w 0x984133801d1036 0x1fa4438811d04ba 0x225c41880811efe 0x4e00980e7111e)) (q (w 0x2f0a00ec6551819 0x3ccc1388ce317be 0x960f182551052 0x95467184390681) (w 0x18b43a3408183c6 0x32bc6bf826f07ae 0x95445a807d1052 0x9441781e31046)))) (q (q (q (w 0x254c3d84025842a 0x2c5404080d31e6a 0x9610a802511d6 0x2f0c051c31b1ed9) (w 0x78c12a88eb1afe 0x176483805d19c6 0x1ec2060c585049d 0x66c461405d80ba)) (q (w 0x39e03e826f0e8e 0x18dc08ec4c31f1d 0x2f0c18e82cd1066 0x35c08b876b01ce) (w 0x19b4483825500ba 0x338c012880903c6 0x1daa02ec8eb01fa 0xb344198e03023a))) (q (q (w 0x35c08b8a5b063a 0x17410582170f62 0x338c47580fd1052 0x20cc261868080bb) (w 0x2f4c3b5858519d6 0xa408c8be30b02 0xbf402e80030062 0x78c33688eb19c6)) (q (w 0x304300405d804a 0x3e3a060c25d0876 0x30441140e7820a 0x3294137882f0e8e) (w 0x241058be304aa 0x20cc7ae82ab1786 0x20a407384b10986 0x9402e81e30cda)))))) (q (q (q (q (q (w 0x321429e8e1a8183 0xa546278ca5063e 0x17413e81e31052 0x1f5c33680250026) (w 0x14f4320862081cf 0x31245ea8833106a 0xaac0e081cf1d7e 0x17413e81e301ce)) (q (w 0x3043b5900b0026 0x9633687d7004a 0x264c12a82c11fc5 0x1740f18829004a) (w 0x302464140258fae 0x3060f1866d04aa 0x38cc5e182411201 0x20a42a382970182))) (q (q (w 0x963eb802500ba 0x1760f1866d17a9 0x15143368b9f0fae 0x66c4ed40e7804a) (w 0x251c0018bd4823b 0x15140f1866d01ce 0x20a456f87d7004a 0x45c68e40e78fae)) (q (w 0x1720a4c21f0396 0x39c7cd88eb0062 0x1763eb80250a8a 0x15143368cb317a9) (w 0x1f5c0f1805d004a 0x39e64384ac80bb 0x313413880a30015 0x5ae01488290126)))) (q (q (q (w 0x12fc25a83db0df5 0xcdc34085bb165a 0x7f4641853d0022 0xb0465282550182) (w 0x2654475880904fa 0x1ebc414858502d6 0x9441688271042 0x1f5c0f1805d1046)) (q (w 0x23aa060c2fd1066 0x2c14b831b1eda 0xb40498c4d04e2 0x17441480c1120a) (w 0x3292060c7d703c6 0x5ae6718993052e 0x9c46a889a518c5 0x3044da84a31436))) (q (q (w 0x78c336882902d6 0x20d2060c05d0fae 0x302429e816f986a 0x95462681fd0f62) (w 0x20b43eb81e30cda 0x2eaa0d5c82f004a 0x77e3a3882f0b0a 0x77c482839b1ee9)) (q (w 0x30441787d704ba 0x40140d587471046 0x8d413d40c18182 0x78c0608259120e) (w 0x28c0b541ab8fae 0x2f0c14b88eb1052 0x96448382350356 0x1f5c02e81e30182))))) (q (q (q (q (w 0xe2c2318ad08147 0x20cc3b580a3128e 0x2f0c4da82cd0636 0x96411a81ab02d6) (w 0x78c41480c1120e 0x28e02e80250fae 0x28c3a380871045 0x130c07386808147)) (q (w 0x422c18e876b1066 0x23ac67180fd05fa 0x1f5c1378bc3052e 0x522060c0a300ba) (w 0x5bc41740e79f16 0x39c18e8e6911be 0x42140fe8993105a 0x14f44758117004a))) (q (q (w 0x1743d882a317aa 0x2d6c0f18255189a 0x19b43eb80a30182 0x28e3208b46804b) (w 0x30624b848b0c6d 0x39e13481a1132d 0x5be1a888a114a9 0x4a0d5c53f1dfd)) (q (w 0x2ff421041df97ae 0x27c425784b90a3a 0x13dc47742358746 0x10ac28f424f89ea) (w 0x6943b7429589ee 0x1d0c04387f48557 0x1d6c043885085e3 0x143c4c28d7087b7)))) (q (q (q (w 0x10e63d280128837 0x4a21ec55f1bd9 0x315400944cb8c7a 0x13de231853d0c3a) (w 0xcca2e2c54714bd 0x4a1a9c3530506 0x21c73a45df9676 0x18b680282568c3b)) (q (w 0x4a327c48d0025 0x38dc00946e193d2 0x1c7e85188328e2b 0x6323accbf11115) (w 0xdf412e81131aae 0xd1c13e88050692 0x32623bdc98d068a 0x20cc3bd86ed06d6))) (q (q (w 0x1d6a3bdc34516a6 0x3b4c5f5809111f6 0xd2459e81e11066 0x1e761a280050ef6) (w 0x329461247a5994e 0x6ac34b88912122 0x21dc3e58875107e 0xf7c2da827d0c42)) (q (w 0x214444c87b18a7e 0x220c3ce87330532 0x1f06445877b0026 0x25443e08fab1951) (w 0x1e7439982990ef6 0x319c2e1479d8f4a 0x22643d8888b12aa 0x2d4c4a8885110ee)))))))) (q (q (q (q (q (q (q (w 0x1e743bd88830026 0x298c34b861e8ef7 0xd1a3cec3df0b6a 0x2a5c44c477b8ef6) (w 0x35d23d2c79f10a2 0x624045810b0d72 0x9b4399804116f2 0x32ec2e489510ac2)) (q (w 0xa6c402801305d2 0x9f464c8caf055a 0xd045ba825d04de 0x20fc3d2888b193e) (w 0x50c3cf88770f96 0xba642886ed1066 0x85417483490de1 0xba637688330286))) (q (q (w 0x8545a98be51931 0x20143768a0a8de3 0x8f41b5825503c6 0x2d4c1a2877b1932) (w 0x1bc6378807d042a 0x1f441981a10315 0x1e963ad86f10286 0x244399815905d1)) (q (w 0xba637880590f4a 0x1e96048808f0e65 0x298c44184851d51 0x4c2a284691f36) (w 0x23bc08988051fde 0x7c0a181510d56 0x3f42138a570736 0x276c0638435085e)))) (q (q (q (w 0x1f2c43a883f0eb2 0x20ca3d8c88b07be 0x214403e87b10342 0x284c00947b185d2) (w 0x7f43ed81590f83 0x172c66a88991fee 0x9cc392888b1a86 0x7f46a28bc08f8f)) (q (w 0x1bb444c85cd19aa 0xda466147e390ee 0x9bc64c86ed0532 0x22423f4c7a5049a) (w 0x214444587c70fc6 0x1d6c3f487a505d2 0x129453147c78f62 0x1f8e42883df084e))) (q (q (w 0xfec47784fd1131 0x7c0a886ab0fc6 0x634213818b076e 0x1f2c43a883f0eb2) (w 0x2f4428888b07be 0x1ec43ad87a50f8e 0x20ba174c2e900fa 0xfee41a882d0146)) (q (w 0x2d4c4e180db0939 0xcec1be40ef81de 0x1e9640c882f117a 0x2c7c2778b971059) (w 0xcd40fe8503208a 0x1e2c0a2883506b2 0xccc30d84ec86b3 0x286c77a84a28c37))))) (q (q (q (q (w 0x23d47c681ea8947 0x3d6449185470386 0x198c18f8999198a 0x37045e141eb89b6) (w 0x44c0c7807d01ea 0x279441681eb0fe2 0x140c2768463152e 0x208c4048ef1028e)) (q (w 0x6540c9878b06b2 0x410c22f41eb8332 0x2e84214853b09e6 0x3bfc66a853d03fa) (w 0x275c3cb47b18b9a 0x1a3429e85470b0a 0x136c331904700ca 0x101c7e689088f8f))) (q (q (w 0x13cc28986a30826 0x18fc32a8c0d0a76 0x10543d887990f8e 0x65c19d878f1de2) (w 0x64c26d8e9b03d6 0x7ae0c88199032a 0x2adc203c1970829 0xc9416080c10cd2)) (q (w 0xa44988bfb04ba 0x126424881410232 0x35ac29c8bf50852 0x66474d819103d6) (w 0xc960c981950072 0xe4c248802900f5 0xa4702407b8072 0x14a403d80fb0a26)))) (q (q (q (w 0x15f43c3407b8072 0x1bb40cb833b209e 0x2343538ef103d6 0x12fc5fe40fb8332) (w 0x3adc52389f70842 0x1e2c3d788270fe2 0x2340f586ed01f6 0x413220ac1991de2)) (q (w 0xd47458f1b15f6 0x18dc2a48bd11afe 0x27484b8e3d0c66 0xebc20a81191232) (w 0x4474d81eb0322 0x1a9c0c981950072 0x1e6204ec199011a 0x6440cb833b0f62))) (q (q (w 0x2a5c4164491811a 0x23477884910f16 0x46409e44918332 0x12445738415013a) (w 0x303422c845318ee 0xc9403d853b0852 0x65439580110072 0x66474d81910326)) (q (w 0x2c80f80f480f7 0x64c0ca84911242 0x36ac300409d9d36 0x244c277841d027b) (w 0x140c089818f0b0e 0x1fc44158eb7028e 0x1bb407d878b105e 0x664778808d03d6)))))) (q (q (q (q (q (w 0x105610b80f4864b 0x328c8288d03031d 0x15f607e8245039e 0x17bc49784130a75) (w 0x27420a85c70afa 0x3a6c19284910006 0x196204ec1910332 0x140c29d87970852)) (q (w 0x273c68184ef09e6 0xc9404e83d700c2 0x66404681911de2 0x3f7c68f409d8922) (w 0x2ba220aca4d0a12 0x255420a838d0762 0x1a9c248809d0a8e 0x3a6c0c8819503d6))) (q (q (w 0x36d4726409d8006 0x1056177900d1046 0x3ec2273c4e71045 0x202457d825d00fa) (w 0x101c1ac882b156e 0x10a42d584151222 0x281429c84f30762 0x7ac001809d1ad6)) (q (w 0x6542738e9b0326 0x18ea04ec1910332 0x2b9c24b882b145a 0x28144c48bf520de) (w 0xc9220ac82f1ad6 0xd242a3834311f2 0x1a9c31b8aa70c7a 0x13bc41683d7082a)))) (q (q (q (w 0x13b44658463152e 0xd640a385031012 0x3bc40f586ed0f16 0x6542738e9b0326) (w 0x1ec00281910332 0x1be43cb4325813a 0x45c6bc853d0a8e 0x101c24880fb0546)) (q (w 0x1ec19281970676 0x7ac37684e7013a 0xddc340407b8326 0x2762c884330c02) (w 0x19fc2c986990c95 0x3ee1ba83731a66 0xc4418a8af71a5d 0x193433f432586f2))) (q (q (w 0x1bec19283770f9a 0x27407d88ab09fa 0x1e043c687930f1e 0x1fc204ec1970676) (w 0x20b41c5906f13ee 0x20bc35189690c7e 0x6c02489b081f7 0x44c4fb818f1faa)) (q (w 0x18fc34c838b0fe2 0x101e23188270f5e 0x101c34f8b250cf5 0x119427780fb06c6) (w 0x140c40484ed08c6 0x20841ac882f028e 0xfc404e878b0f5e 0x136437689b71de2))))) (q (q (q (q (w 0x64c74d807b0962 0xc9203dc1eb0332 0x116a04ec6fb0f9a 0x128c70a86270fda) (w 0x117426d8e090a76 0x28d43c340fb8d4e 0x304792827d03d7 0x1a941cc890906e6)) (q (w 0x1e844b985cb0826 0x7aa060c4f3032e 0x30a46818f251d9a 0x9f44df82ef0ae2) (w 0x125c3e486371c06 0x30427984e70916 0x65c35380fb180e 0x65422e81930322))) (q (q (w 0x30674d807b0332 0x144c0f5cfc30819 0x3060ca807b0182 0x5445908aad084d) (w 0x3c3c61483df0306 0x7a2192c4e705de 0x9cc031821b1832 0x2c1c5eb87dd11b2)) (q (w 0x151c2f18a191b62 0xec41c986a70c4e 0x3f0c6a14363871a 0x101e0cc807b032a) (w 0x1c5c2318b4909e1 0x16d429e81d51236 0xf7c59084070b96 0x18542b0836305de)))) (q (q (q (w 0x139c353878d0f02 0x41b41c9819701f6 0x30429d815d0962 0x64c0cc807b08ba) (w 0x5760c88e9b032a 0x28942f184631d85 0x12c40ae879712e6 0x41b429d838d0726)) (q (w 0x139c353845d0182 0x66403d819701f6 0x64474d81950326 0x26dc2098fc48183) (w 0x3a6c0608d6b1e5e 0x66403d845d0326 0x9cc3eb40c1832a 0x14e44db84130c1e))) (q (q (w 0x1ec0c8845d1ad6 0x6640c981951d36 0x2c642d440fb8182 0x13b4192846311e6) (w 0x3bc428188270f5e 0x12c41f88393071a 0x51c0f5853b09b6 0x6440608e9b0f16)) (q (w 0x64c03d819508ba 0x19e451a415d8332 0x3adc13e89f70ace 0x18dc29e87f11056) (w 0x3c9441683d91c06 0x2a5c27784970f92 0x118c23290530a26 0x1a9c27384ed02ba))))))) (q (q (q (q (q (q (w 0x3bc40a3850301f6 0x208441383591012 0x1ec2f880c10f16 0x3a6c0ca81930332) (w 0x29241a48aa680f7 0x4143f8876b0542 0x62440480fd0226 0x51c41486a70d9e)) (q (w 0x20b2060c8350a06 0x51c28180c11852 0x374a060c823106a 0x3043c540fb9b82) (w 0x1b0c03440c180f6 0x8bc021809b01c2 0x59c3528b3508ca 0x140c523837d02d2))) (q (q (w 0x4345408b7906c2 0x922021c1470312 0xa3c03a901d03fa 0x38f482882c3103e) (w 0x1d7435b80fb0dd2 0x248452b808901ea 0x2104403877f10a6 0x3f408680430f9e)) (q (w 0x2a040c4807d002e 0x18540a38a7f16f2 0x1a61f883950d4e 0x24243c48e6b1dc1) (w 0x1d7c07a873b01f6 0x295c07e878700fa 0x624514818b0802 0x423c83940758d4e)))) (q (q (q (w 0xef437d409b831a 0x2abc35c80e18892 0x54404d81870116 0x31c03a81431a06) (w 0x1e843cc83df1746 0x1e043c687930f1e 0xe54060807b00d2 0xf64277406987e2)) (q (w 0x223428181470086 0x10a47c240fb8f32 0x12943bf875d17de 0x6242008a5709e6) (w 0x51c4de887b09e2 0x2aba0aeca9707be 0xd7c10140e181c2 0x14042e98ad519aa))) (q (q (w 0x1ae435586dd01c2 0x26c0c3808b1692 0x54c681814d02a2 0x1e8403a8ba30286) (w 0x1e043c687930f2a 0x30403480fb02ba 0xf74277406980f6 0x212c28181470086)) (q (w 0x1ec03488530f1e 0xc7464740698182 0x78c48382591c66 0x1d6353807d01ea) (w 0x10c0b483f909dd 0x26e281814706c2 0x1a9c17b80fd0311 0x24d449340e18542))))) (q (q (q (q (w 0x2634150821506de 0x30403d809a81f7 0x3ec6ca89a882bb 0x30403d81431a06) (w 0x1d9471e416780d2 0x1d7c39d80f51242 0x295c07e807d0f0e 0x6240c58a290802)) (q (w 0x1ec0ae878f02ce 0x59e0348c7b0d4e 0x3dbc07a87650879 0x1d7c03e873b208e) (w 0x3f4082818b14ae 0x1ec04d878f0312 0x59e0b380690182 0x3d20b4cb8301e9))) (q (q (w 0x50c681807d1b72 0x1e1c0898189031a 0x576034807b02ba 0x1e840f5ca7f100d) (w 0x340a0aec07b02ba 0x574034814301f6 0xa3e4fc895c81f7 0x1ec10a88b919d2)) (q (w 0x5744cc80fb00d2 0x3ec03d80e101ea 0x39ac1bd40e182ba 0x384484881f0587) (w 0x304353807b02ce 0x27b2060c0fb02ba 0x3e546bd8e3d052e 0x1a9c4cc80f503c6)))) (q (q (q (w 0x1a4060854718f6 0xe4c3028a4c81c3 0x15fc3158475161e 0x30240f28d4f170e) (w 0x3ee2a386a7000a 0x28f4526860504ad 0xe3c1c9821712aa 0xb1c14e87dd039a)) (q (w 0x15d42a38c7b08aa 0x10f20aec6a71af6 0x574032859b1d4e 0x39a431840658a8e) (w 0x29343ee82c705ce 0x194511838d071e 0x1422032c6a70a8e 0x31ec5118bed071a))) (q (q (w 0x38a428441678a8e 0x2c32173c54718f6 0x59c2ba82e71e96 0x38fc718824b1c6e) (w 0x1942468d4f0012 0x1a9c07a80fb1af6 0x38f2032c54718f6 0x151c2e886a71fea)) (q (w 0x31ec1ae80f481f7 0x1a406080e100ca 0x306155876a80cb 0x1a9c818801d12fd) (w 0x7622c845d19f2 0x15c60680611bf1 0x14a070c45307da 0x1a410680f31f9e)))))) (q (q (q (q (q (w 0x14a43538e091c7a 0x59e00485310a5a 0x3ed46a0865b192d 0x1a9c07a82570412) (w 0xc962968cf9181a 0xd8e190865b1a81 0x3d41b7c26f192d 0xd8c2968cf90152)) (q (w 0x37f419240a98d4e 0x14b467c8c0d0152 0x1d5454b873a864b 0x3d44ad8903010e) (w 0x3c345d2807d001e 0x5fa1eec5f10852 0xfe612b895d0472 0x504014831f0241))) (q (q (w 0x2c680280b10272 0x3d4090c3f91771 0x101e07980b107f3 0x4c2a2878307ba) (w 0xd8c1c78cf90a52 0x14c42968c450d4e 0x10342038068881b 0x1a9c1b18cf90a52)) (q (w 0x20aa203c5310a5a 0x3d2206c7530342 0x101c7fe8415897a 0x101e62286a706c6) (w 0x2c407a8b65192d 0x1824719868d0936 0x1a9c1b18c45080e 0x2c62968cf90a62)))) (q (q (q (w 0x101e2968cf91309 0x401c0eb82dd05e1 0x18f45c3827d174a 0xb7621486a71fb6) (w 0x4192224cd0b05e1 0x310c0eb90551a16 0x18a41a084559de6 0xb760a1808d05ba)) (q (w 0x35fc245c06118ed 0x2dcc0bd847505ba 0x38cc71e823f047a 0x3824032827905fa) (w 0x2b944c386930d1a 0x33e429885290d4e 0xb7605884070a5a 0x20044038cbf1e7d))) (q (q (w 0x9f41538a350ffe 0x1a9c3ee86370a7a 0x1152248c475011a 0x11560a1849114ea) (w 0x1406980cd1799 0x171c298852d08aa 0xf2c230840f080a 0x6540328440819b)) (q (w 0x8f4066817b068a 0x38cc13c827b0b8e 0x14c429483210d0e 0x103c12e852d19f2) (w 0xf2c2308411080a 0x336058840705ba 0x3bcc5c385711885 0x2e7c12d44418d4e))))) (q (q (q (q (w 0xd0455e862903ca 0x2dcc0bd84750882 0x197c11e8d7f00ca 0x9e44b8827b1c66) (w 0x297c29885290d4e 0xf2c2308411080a 0x14b467c86a71a82 0x110616e80b1080e)) (q (w 0x33622082fd0199 0x338c32f86291f35 0x378413c89710762 0x297c0669047063e) (w 0x2c420382dd0796 0x1a9c3148ab0819b 0x18f41768bd284f3 0x399c08b847504f2))) (q (q (w 0x14b43538de10762 0x197c52f83cb0a62 0xf2c18f90470162 0x25ac6fb42dd95ca) (w 0xb72220c2c705a6 0xc7c1e58441130a 0x33e42988ae5208e 0x3d216ec0b10a5a)) (q (w 0x3347f3813f004e 0x3572013c52d0a62 0x14c40328027007a 0x14b43538cd305ba) (w 0x4ec62f8140804f 0x334c013865f05a6 0x14c429686a71a82 0x32842a240278162)))) (q (q (q (w 0x1c07a8cf103ca 0x9c19080cd19f2 0x342c6a344418a5a 0x15d6626845583ae) (w 0x15d4049845504b1 0x1614203844101ea 0x2c429686a7130e 0x9c17e82dd019a)) (q (w 0x124480282588883 0x10142a3857101ea 0xf2c34384610fba 0x11566a882fd0d4e) (w 0x124683288c30fdd 0x1f40498f211a16 0x2dcc4e0457580ca 0x15d412b895d0afb))) (q (q (w 0x10441d8858103ae 0x1942988529071a 0x15f22bfc6a71c7a 0x15d412b895d0472) (w 0x15fc1cc89a503ae 0x38f403285310a52 0x26941d845758d4e 0x1a9c2ba81e90b02)) (q (w 0x1a9c83485808aeb 0x15fe0f280f48afb 0x38f422a85750afa 0x14b467c86a70882) (w 0xbf416e80cd0162 0x2e1a220c0270642 0x3584002820708ea 0x1a9c2a480f51e92))))))))) (q (q (q (q (q (q (q (q (w 0x33e43538e3d2032 0x101c4bb44558a5a 0xc8422084550792 0x2c406682dd004e) (w 0x2422013c52d0d4e 0xd2407a8bbb0242 0x2c6298852906f6 0x2e92066ce3b03d9)) (q (w 0x7b6722825900fa 0x1f478490271749 0x7b407a42dd8852 0x14c421480cd0152) (w 0x25fc24d8363011a 0x1a9c296845912ee 0x1e8a066c02708ba 0xc7c06641ed8d4e))) (q (q (w 0x116422e852d03da 0x2c2c00940cd804e 0x18fc3438fdb0a7a 0x20220f6c0cd0d4e) (w 0x3b7440f435986b2 0x242419d8a3f0bf6 0x2a3c404436386b2 0x95c0fe83630162)) (q (w 0x2bc05280f50eca 0x345e7813902be 0x11dc06e80db01ae 0x7b4346849d0b0a) (w 0x14c429484290d4e 0x14b4013845d19f2 0x2c618f832105fa 0x3d45dc8cf10395)))) (q (q (q (w 0x3a42a283250152 0x33419083990162 0x1164229852d19f2 0x90469a40a9804e) (w 0x409c7e88c7711b6 0x3ff422984590d4e 0x15c47af80f481bb 0x1a340548ffd01ba)) (q (w 0xc841cc80b10936 0x116467c86a7063e 0x14b4066802708a6 0x3ff43b280f48153) (w 0x197c24d8141014a 0x2a429686a71a82 0x622058c531004e 0x95c0fe8d0306c6))) (q (q (w 0x34c5c88bcf02ee 0x2e1465881bd1c86 0x2c42a2832517aa 0x29401c80ab0762) (w 0x4ec0a080fd015e 0x14a4214865f0936 0x116422e8cf90a62 0x16146a080cd004e)) (q (w 0x1a9c29680a90d26 0x29432d8c0c814b 0x33e435380a91a82 0x58a052c0270a5a) (w 0x11cc1b58ef302ce 0x3cc24e817702fe 0x1c400e8c0d0caa 0x382471e806501c2))))) (q (q (q (q (w 0x14a43538027014a 0x762968cf90a62 0x429c41740278646 0x2a647480f4814b) (w 0x14b4353823d1a2a 0x37bc71580f4815f 0x2bc5b9817b1de6 0x25fc00e85310a52)) (q (w 0x14b4353845d08b2 0x5fa057c06500e2 0x2bc1b5838b091e 0x38f4013806500e2) (w 0x14c429486a70caa 0x33e4606852d19f2 0x105462240278a5a 0x33e43538e3d004e))) (q (q (w 0x26142e240af8a5a 0x1a341e580af0fba 0x2be2968cf90d4e 0x31dc030806f02f5) (w 0x8e412385c680df 0x14a4032806f1586 0x3d1463b40b18a62 0x2c411e892d048a)) (q (w 0x3361b580648163 0x2c206ec20f19b6 0x2bc71e8655003a 0x2be2968cf90d4e) (w 0x2c62968cf920c5 0x15241858c451585 0x19419189990486 0x9c00e85310a52)))) (q (q (q (w 0x2c605880cd015e 0x50c1a48a452149 0x123c800815f00a6 0x18cc13e82a305ca) (w 0x19545498549091a 0x14a421486a7188a 0x2c405780270a62 0x38600e832300ca)) (q (w 0x1ddc3aa8a61102d 0x41466e40e98e7e 0x5063bb8755105a 0x2343a9807517e1) (w 0x1da477d876a82cf 0x7b4082811c83db 0x504074808d02ce 0xc8c0708407011a))) (q (q (w 0x742968cf90852 0x38f405880af004e 0x9e2968cf90d4e 0x3d2057c6a71cf5) (w 0x3ecc2a28db30416 0xc8c2308405015e 0x33e432f840712fe 0x1a9c1e4801d0a5a)) (q (w 0x3b40b140b1804e 0x484104823902f6 0xb7407a8b8112ba 0x38630485310a52) (w 0x384074ce251279 0x18244a88ed507ba 0x1a9c3468a4113de 0x9c009852d19f2)))))) (q (q (q (q (q (w 0x7419180b1188a 0xb744ad80f481c3 0x3a6013895101d2 0x3a47ed84150a89) (w 0x1a9c19180e10d0e 0x2c46228027003a 0x1a9c7fd83228163 0x14b467c80b101c3)) (q (w 0xdac56140b1803a 0x9547c9809281d3 0x81c6e2827116ca 0x241c2a28d3a81db) (w 0x25dc2028dbb03c6 0x81c0768c4508c2 0x3d435383c90a5a 0x33e4058832301c2))) (q (q (w 0x2c6013801d0a5a 0x3ff43e887db19e5 0x31dc784803e81db 0x23405482dc807f) (w 0x8dc11e845d0646 0x38aa054c5451f9e 0x47629880f51a7e 0x48607a82071421)) (q (w 0x126c0e589ed12fd 0x5ec0bf8ef3067a 0x9240908ac316e6 0x14a408e80a100b6) (w 0xbf42968cf90a62 0x114c2f585450646 0xf2405880a908ba 0x2c4c00e80270d4e)))) (q (q (q (w 0x322c07a405b8162 0x2c4c01f902712a2 0x74298832300b6 0x3d2013c0b1004e) (w 0x9c070403f96b6 0x9e00e852d19f2 0x16e44387db1125 0x201c054c7db0ffd)) (q (w 0x2f540eb82e10163 0x16c300825d1812 0x1a9c009854501ea 0x70a070c08d1a0e) (w 0x28405580db006a 0x5e42b8856f00d6 0x19431a863702fe 0x28629885290d4e))) (q (q (w 0x5e460b83431ea5 0x303424e847701b6 0x14a422e897f0142 0xb2c1608cf90a62) (w 0xc7468380970592 0xb3434683cb003a 0x25e29686a7004e 0x3d42b885bd04b1)) (q (w 0x271c03280e10e02 0x11844bf841102fe 0x14c4294842912e2 0xb2416581cf05fa) (w 0x161400e831d1a0e 0x9c166868d0796 0x28604b852d0d4e 0x1408ecf4901e9))))) (q (q (q (q (w 0x340424e806508ee 0x114452084070c12 0xc7434680970142 0x73c16682cb0592) (w 0x14b429486a7004e 0x1f41fc40278a62 0x63204bc5310a52 0xf7404b8ba51d96)) (q (w 0x195424d80131daa 0x10a468384070cb6 0x1174348801d19f2 0x1a4c304860319ae) (w 0x28601386a70a5a 0x126c76a80971749 0x3c04203865b0caa 0x11743488cf90852))) (q (q (w 0x1a4c304860319ae 0x48601386a70a5a 0x14a404b908d02f1 0x373c0538d110a62) (w 0x1a4c304845119f2 0x284353852d004e 0xb4468040978242 0x14a404b81cf05a6)) (q (w 0x14b401386910a62 0x25e228845d0d4e 0x1940098ed507b9 0x180c66b845d012e) (w 0x101c32d86930c12 0x1a9c29680270d22 0x3d647dd8a5e812f 0x14b4013869319a6)))) (q (q (q (w 0x1c02050c0970d4e 0x20b429e80a79d32 0x20d423587db0c3e 0x14b401386910c7e) (w 0x4c04b808d0d4e 0xddc1708d968243 0x9540c681d70326 0x341c4e18a751e76)) (q (w 0x28a46cc416384ba 0xd0c070814306ee 0x297c5dc843d05a2 0x58c103825d0b0a) (w 0x17ec2e580f51fa2 0x7467c84290c02 0x1a4c2c28cd30d22 0x25c353852d004e))) (q (q (w 0x16a070c1210142 0x25c04680e1014e 0x24b453a40a78026 0x22d410a8ffd1e12) (w 0x25442b880f518b6 0x1a4c05080a70a8a 0x1a9c29680270d22 0x11ac4a28a728143)) (q (w 0x1dac404810502a6 0x53c40b40a78026 0x9642b88fd10f7e 0x297c03e808b1602) (w 0x23846d2818d2152 0x334c00e8105033a 0x17ec11785cb04ba 0x25c046860104ce))))))) (q (q (q (q (q (q (w 0x14b401386930b0a 0x1b6a070c4290d4e 0xccc539804f0506 0xd445808153066a) (w 0x4c07087690efe 0x17ec117909d01ea 0x23430080a704ce 0x14b401386930b0a)) (q (w 0x28405284290d4e 0x1b22027c01d012e 0x8f456140a1845e 0x1c423040a7847e) (w 0x303407c40e180ee 0x95412b85712006 0x2b0c074823701ea 0x297c71e80a701c2))) (q (q (w 0x7467c85310a52 0x195c04b8cd30d26 0x14b401386910caa 0x7602780650d4e) (w 0x23440a98dab031d 0x372c3ae87451a16 0x1d12013c1130342 0x33d43ab404f94aa)) (q (w 0x198465587dc812f 0x1d12074c01d0d4e 0x3f407cc9db114a 0x486353829705ee) (w 0x1fba027cdcb009d 0x13c04380e71416 0x3402027d0551caa 0xb2c164817f0822)))) (q (q (q (w 0x234090804e82c7 0x13e046905f2042 0x1ec482e8d231059 0x14b435388350e8e) (w 0x317c09d41218a62 0x59e63080f1079a 0x7b60d0819d0e71 0x58c027812102ce)) (q (w 0x261461f808d20be 0x14b429480e903a6 0x13e032801d0a62 0x39542a3896d102d) (w 0x21c52b88c320ba 0x10a482f81a104d2 0x48441740e9811a 0x1be43a94121811a))) (q (q (w 0x1d743d887550a8e 0x484074875b0eae 0x1f7461f808d0a7a 0x73c0e88661130a) (w 0x14c429686a7009e 0x13f4855404f803a 0x54c3118acd0506 0x1d143a4864106a2)) (q (w 0x1d1c3ab873d0eba 0x2072074c46b0eb6 0x4174461837f16ba 0x21c00e842904d2) (w 0x234074905f0342 0x3e8c2124121803a 0x190430f853d187e 0x21c09088351066))))) (q (q (q (q (w 0x234074846b0852 0x211a074c01d0026 0x4860e981d101da 0x13c00980e9130a) (w 0x44c1788d08809f 0x11dc06d8b7681d3 0x3dc68082d1093a 0x6220b1c393039e)) (q (w 0x418441a41679e02 0x916429875d1caa 0x1094211811115e1 0x1ebc413818f1322) (w 0x21c67a81a102a6 0x4e447882fa848f 0x363c1b642498d4e 0x3d403e8b65007a))) (q (q (w 0x46408b818f00a6 0x14a4079824901fa 0x31141c785310a5a 0xccc13e833503fa) (w 0x54c470873906a2 0x11e412282470e8e 0x1cea01ec429009e 0x1d1c01e906d0136)) (q (w 0xe5c2948429048e 0x13c62284790726 0x1aac706403d848a 0xd44041807f021a) (w 0x3c0441188c3114a 0x21143d988510e96 0x74122803d106e 0x108c57f818c807b)))) (q (q (q (w 0x202404381a1084a 0x203440887ab0e8a 0x13c23c8429007a 0x1e9c3fc89a0807b) (w 0x54c0c789910226 0x1eac0898af88137 0xe9404d87ef1022 0x21c2128423073a)) (q (w 0x389408981668137 0x11e4214809b0fea 0x1d1a027c03d009e 0x1d143a188bb004e) (w 0x9e00e803d009e 0x255c66a869d2019 0x22d41bc81fd0eaa 0x11240eb8dab04b6))) (q (q (w 0x1d0c3ae874b0612 0x4a01ec0f500fa 0x14b43ed804f8f62 0xf43a3409b8a62) (w 0x743ad80270852 0x268425a84aa807b 0xe942748167829a 0x1094211818f073a)) (q (w 0x743ad8429007a 0x44c39e874b0e9e 0x122c47f403d8e86 0x3bc5a98adb0c0e) (w 0x3ff410a852d0a52 0x31ec01384bd130a 0x391c17340ef81ea 0x24b41078a74848f)))))) (q (q (q (q (q (w 0x24bc7e64257839e 0x268212bc02704ae 0x220c3dd82dd896a 0x12ac12b824710ca) (w 0xf5c0c784e9029a 0xe741cd80ef15f6 0xf40438425074a 0x21c2118429003a)) (q (w 0x4a12bc429007a 0x12941eb85f3048e 0x1094211839b073a 0x1e9c3fc87f3100e) (w 0x4340898111205a 0x21c57d80ef04ae 0x3be214801d007a 0x63c43489b102cd))) (q (q (w 0xe741d283e107b2 0x108c0748bf10f22 0x10a40778759084a 0xf601e8087003a) (w 0x208c0c68e9506fd 0x1fd40898f010fc2 0x340201ec03d003a 0x14c429480f31c1e)) (q (w 0x2344c28451004e 0x229a077c165108e 0x333c0b3c0130542 0x4a123c105062e) (w 0x214c032878f1b7a 0x90c23b8a3884af 0xdac0bc817f02b2 0x95c07780f3039e)))) (q (q (q (w 0x208c4c282470eda 0x14a4423808d10a2 0x9c00e85310a5a 0xf3456740ef807a) (w 0x5fc0ac80e10396 0x3fa2070c36b02f2 0x72c56482438d4e 0x14b429480e101ca)) (q (w 0x9c106803d0a62 0x292c75c817884af 0x14f46b9430b81e6 0x9a4813827d06fa) (w 0x224444582430342 0x39432081cb0eb6 0xc2c4c280e104ae 0x10a41b5820d00de))) (q (q (w 0x9c298852d0a52 0x73c32e8013007a 0xacc3cd406f803a 0x1e62106ca4701c3) (w 0x1bc1068a47082a 0x1f6c2358121003a 0x3ba037c0ef0026 0x50c0b4420d94ae)) (q (w 0x291c39d8799041a 0x1f6c2358027032a 0x3b20b4c0ef0026 0x14c4296852902c6) (w 0x26140b1c01301de 0x1bc009812102d2 0x63407e8dd282d3 0x9c3aa80870342))))) (q (q (q (q (w 0x2692121c0ef007a 0x118439b834705da 0x4640e182191ef2 0x1c044a88fe11ba6) (w 0x1bc0b4892f0486 0xf401386a70fb6 0x1be009812101de 0x9a44428b5d06fd)) (q (w 0x379c0b141699cea 0x50c0a387a101e6 0x5a44498985041a 0x22643ae80870342) (w 0x10a4009812100de 0x3bc013801d0a62 0x3c64542898c80df 0x92408c81170386))) (q (q (w 0x14a422b898501e6 0xa8403285310a5a 0xf401389990ab2 0x2cdc23a838a82c7) (w 0x5a67f78a91022e 0x56c1e784751c3d 0x58c622816902b2 0xf4013801d00ca)) (q (w 0x1182037c06f02c7 0x3e8c20783cb0c06 0x187c29e84251fa2 0x190423580ef0852) (w 0x20b441a801d1066 0x1d1c41a80870fb6 0x3bc0b1801300de 0x21c012891480df)))) (q (q (q (w 0x15e42a241638e8e 0x265485088e30b02 0x78c013801d0d4e 0x58c0f68e7f007a) (w 0x21c0378429007a 0x2bec3ba416981de 0x7b40b4818d020a 0x1bc214803d02c6)) (q (w 0x5a607a80ef010e 0x5a43ad82470e71 0xf40778163004e 0x9e0378429003a) (w 0x1c5c35b8b491321 0x3cec0fe8cd50a86 0xe1c0dd80890116 0x3f444fd870080df))) (q (q (w 0x10a42118ba507ae 0x3be013845d011a 0x1c0443f873f110d 0x1bc12e826f0bfe) (w 0x23407780f50852 0x21fa037c02708ba 0x10a439f88850f62 0x117404685310a5a)) (q (w 0x32544434163804e 0x3f442e5806e82d3 0x3f6c0b1816900df 0x117400e86a70b0a) (w 0x1ba106c615004e 0x36ac2b5406f8c2a 0x221c43e86010746 0x10a40b1806f174a)))))))) (w 0x834013845d011a 0xdf 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,810742500591001615),(9,1982578),(14,136904298979537),(18,15503646784),(19,123710025113744),(27,294038529024806127799149902587692237193230),(30,1013432525732102288),(31,127005405356167),(33,562991739225505821),(39,4564094347367044905296932207681615),(41,66497856892333821558685842),(45,1080992561147805775),(46,133056410607680),(50,133605764096156),(52,1094503367412801692),(54,9187482954240879911051),(55,73450730061799854567989347),(58,75264598429087362182471695),(61,16308731937),(64,69823841746828046554751146),(66,544965794031935510),(70,131956496654414),(74,11678122127),(75,8855085735304879366176),(77,68010305542500814718591055),(78,1393961290351127569981499384304173086635622434),(79,8523229028602338467990),(80,277331515939561726011110653986),(81,4612231017211802509372),(82,131953878827120),(83,544757696995631995089851752600),(84,8633895950355446489142),(87,1040456873214902444),(88,1053942376080990262),(90,62871559003796005113151628),(95,16617134962784302054722305859055173642),(96,123155503128600),(99,4966318099),(102,8966131052347232051373),(110,74055672627485482249838765),(111,1080966727188471920),(112,9150666010240803037212),(115,563012080190840849),(116,1053942378027155479),(117,8117409665079062012051),(118,98967590166607),(119,8486520211132204589070),(122,174),(124,837748700829974550),(125,73451135930705171695001787),(138,10847144913293225115688),(142,1035927981665681542),(143,9150670557827942441133),(144,1876083),(152,8117544776917985763467),(154,557135888647129120346935074961),(155,292766964819165209),(158,508963937866539023),(160,1053925885352951887),(164,5030616993865876554747850454548614),(165,14351864159359312551942),(167,136123914217843325402955460236763042357254),(170,14942159969718018203654),(171,1121528813870252141),(174,41210997076768326332452484241056718982),(175,66497783078335928956305556),(176,819735405792378934),(177,8966153571447162413163),(179,6899906504975706423321),(180,9150666053128802877545),(181,73451135912689120964960431),(182,37887561937070504306817571568208683144),(183,616568496471582116971853340704),(201,10470228001),(202,10470162465),(204,15033663521),(207,794649),(211,68727194738717),(212,563012082808250445),(213,4612203994514123972687),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(228,14905419600110310195234),(229,95117554827398),(230,99515601338502),(234,194621209362531),(236,544997684231462953),(238,247604330274300416515931127814),(239,1058472919313989746),(244,100067236438150),(245,100063879888925),(246,83572547919905),(248,56631425966121),(251,563009333223759931),(256,481918149437112331),(257,1342104577746755594),(258,1819512526527094794),(264,544997684231815238),(269,837765199746654346),(270,1053937981860438154),(271,1053944578930204810),(272,1053944579064422538),(276,35738087669789),(281,63228093333537),(282,255045874817302855722714972166),(290,12483428476),(295,14315123814493904764994),(297,52896776793889853436854294),(303,170161290062386623800236490140612949180433),(309,247607352588871973286095110160),(310,8671010148973494280327),(315,8670987639222433071242),(316,606664070090601118095044444343),(326,11289668611578937106450),(327,851276548450549786),(328,282270278373146871828672757766),(330,53332220174413),(339,837769598330101906),(340,1089971177462849682),(341,1008889883777048600),(345,9150287690829002579996),(347,66524816007218),(349,544997683829006368),(353,74355689707397637027921946),(363,7301964596777753263759890567290920),(365,56630352404535),(366,2454419176951223607151299230056454),(371,74962367014719950362820780),(372,1116995523670302840),(373,128653330301021),(375,128653330300961),(376,100065222246415),(396,614054529363309102598229131288),(407,4612194984015327518779),(413,1080949679992610849),(425,517946396297633818),(428,12483526720),(430,73450914551760239067619503),(434,1080993118353334442),(435,2515266397298923014271456770277404),(439,8412526042863006523534),(453,1099011913835569335),(463,75264303285683031262011567),(464,57181517660233),(469,14462706763836066160646),(470,8560329705973458714759),(493,136349106503695),(498,127005942538390),(499,262466865186225991416331452422),(501,15705284811),(505,58830449418317),(507,13429788193594314154028),(509,8855491064221560995900),(510,2515288693821595278891962281033762),(512,2147696665),(516,129207784546474),(517,129207784546445),(518,126453501706273),(525,616566985757479887895876862109),(540,15503966322),(542,16443138220),(543,8191178623677325320289),(546,544971293066715168),(547,123315045737121698873409602),(549,1116994974383554617),(557,1121528812594897041),(559,1099011914909606109),(575,112434676557185976996626482),(582,1108019114164265138),(584,837769595913158670),(585,136355885293748),(586,68917073743773313178796185),(593,616568497468228790935942267088),(596,373842204747317262),(606,132506923163821),(613,1108009767241400434),(618,1121521666105114777),(622,1121523314298642585),(623,1049461873043996824),(624,74961702850853658038632600),(627,10469621793),(635,1121494170394583091),(639,1085496168560591049),(644,1080993118353457324),(652,72846488553457116522037415),(672,194620672491619),(673,194621209395299),(674,16242262243),(676,15705358563),(677,16577749175),(678,136355885326525),(694,56631426146342),(697,9113741038131101425834),(700,71032915320553545561235631),(703,15503515783),(714,108807788399861599707005000),(715,297137347494716228791800496162),(716,108807751488354105707266086),(721,68725986951200),(722,136355549880550),(723,9187586568372216447160),(725,136355549880520),(727,277328793864097631546246447120),(729,4612167954169078308890),(735,596758131813980357348623253679),(737,1080993118353318063),(744,1094498969231777973),(750,13429734148749316948012),(751,1062978720179658866),(752,8486020249993129574442),(756,9187564032779745624237),(758,130307833176236),(759,131957301805228),(761,1393953121746632968303263586001536476629843974),(763,170161290326087664044354274690246740557856),(764,36574175444400737622622240),(779,284756435575684562473986506758),(780,1393959929221801902705929776795895486736629794),(781,4612203982966097403930),(782,62129319829521),(787,1085496716772614289),(789,9187573052623585460403),(790,792729753094348944),(792,1080993118353219754),(796,74357904041854541525115058),(802,9076892583231646769298),(807,1108009767442727026),(808,13724936101522781667380),(809,10884029392041627942946),(816,136355885252788),(825,37783101264017565820608544),(826,9150666051479267958950),(836,14160691222),(853,14351864145614343323654),(854,563016481592983602),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,2312442301262406305528384630046738),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(863,12550774955),(864,193138594659002634868287946758),(866,10220333918252827754502),(867,9150670556728430821548),(868,277331515939561726010775109666),(869,14794739135668052885538),(870,3187043),(871,1108019107385008157),(872,16309272759),(873,32989308665885),(874,1103480874954039442),(875,63228831531087),(876,30225285546889652440727562),(877,32040223802813787805122570),(879,3350827),(880,16711925874),(881,131957167767739),(882,3186995),(885,3350835),(886,136349911810081),(887,68727262158908),(888,9150643509288452178040),(889,126455918198886),(890,2028448957264014187361744988487686),(891,14647165200672710262850),(892,544997684231815247),(893,15052993570294320398402),(894,2990435),(895,616563963369134864528970277043),(896,1080993118353498284),(897,508966138433773641),(900,3285329),(903,4464404830052208001039),(904,3285347),(905,3285353),(906,9187505493681439604850),(910,277330306866150144393750085666),(911,136349643374625),(912,2250768520160596983833),(914,136354475212833),(919,297140974714950986839901093940),(921,1116972981198831736),(922,1053922586415644778),(927,58830784954447),(928,1094477526137757862),(934,15033565217),(936,74962366933647457199980577),(945,684627416971264024),(946,1058442131310518414),(957,74961887160650264221007992),(961,1121528813870399688),(962,134702725243034),(968,15704121379),(974,4612203991214984937551),(978,1080966175620202544),(980,792729753295634571),(982,837749804301860922),(984,4929182674110618491742973124763727),(986,80273610948686),(990,14942407690241203339330),(992,842266599142613106),(994,45085278945350),(996,1108019114164330709),(998,123616834470152191827386402),(1000,12081004668),(1002,1080993118353596618),(1004,544992186337779753),(1005,68727195131983),(1006,1108019665061036244),(1007,8892344075503913009312),(1008,136351656296505),(1010,1094497319091937461),(1011,131953946189936),(1013,36271648783040158756298792),(1101,9076843046387410452654),(1102,6980165667),(1105,9150621011627119288416),(1106,3959685142),(1107,842270991215689753),(1108,123157785346075),(1109,20771641885506027784754795814830178338),(1110,544999334170386520),(1111,126456320278555),(1112,594245071879327059109264850984),(1113,1026940026280878283),(1114,1058448728514674830),(1115,8228076619822955438215),(1116,1094478076094898346),(1117,3959873568),(1118,1080949679992578107),(1119,8228076619821613260947),(1120,74355727132310540476743706),(1121,3959685134),(1122,74357866968201516813566098),(1123,63225945612343),(1124,9076843046385531347079),(1125,1094477525801844870),(1126,282280554095039643588122443794),(1128,562985691509096496),(1129,136355885252793),(1130,1121531563520761913),(1131,1062978716488294539),(1134,725165861937872960),(1136,4362289177),(1138,8892344075504450085024),(1139,1117025760575848565),(1140,1040432131049119914),(1141,1040432131183337622),(1142,1117015865104793657),(1143,14315123807345938333762),(1147,9076892557942543712427),(1150,83568118734874),(1151,1062978718233223343),(1154,1044962120432017583),(1155,1040432130981970062),(1156,102265050898493),(1157,562985690770702365),(1159,133056610959386),(1160,1094503917638443206),(1161,544997684231585830),(1163,8634112177563386011744),(1165,9150693079674101858514),(1166,131953878499355),(1168,8966122023157207605398),(1172,7718092819),(1175,131957301846188),(1177,130307833036972),(1178,102816753819802),(1179,9187586568370404130969),(1180,1115127105272572548936901141727482351823437830),(1181,563016481593196636),(1183,55616491349509745386061958),(1184,1053908840372183095),(1185,1117021357562339383),(1187,8633913992245169733770),(1188,136349642858551),(1189,9150639002935414358048),(1190,563016481593065532),(1191,36574286196933771584348221),(1192,16242229475),(1193,129207784136843),(1194,129207784038539),(1195,544971292731113504),(1196,170161124192880507379636556270046649131042),(1197,1085495065290580110),(1198,103915594293390),(1199,517946946456313882),(1200,132506722107501),(1201,66528306159694),(1202,13355335702),(1203,131953073455153),(1204,563012083009683516),(1205,1004403884255756423),(1206,563012083009585200),(1207,702630265642000443),(1208,131953543487632),(1209,9150670557827942711496),(1210,1121521666642092236),(1212,9150675063621358059576),(1213,1053968764360220736),(1216,37783396497502685851615297),(1217,126455515504777),(1218,1085492869623087313),(1219,9187586567272167833812),(1221,9150598492535645274264),(1222,1094477526070542490),(1223,8855495625551522644155),(1224,5301813267),(1226,1094477526070509718),(1227,562985691509030944),(1228,133605830910135),(1229,1107986125795041427),(1230,563016481593032760),(1231,4612194984016132972623),(1232,247613398214211335395356065798),(1233,309521583517061521460642988061),(1235,562985691307573277),(1236,1058448721131798560),(1238,414375701240823823),(1240,30226207992195121533763590),(1241,68725986992208),(1243,1026944424662892697),(1244,132502963167313),(1248,69823878608786598065922194),(1250,32437740740630),(1252,62871522110311706454532236),(1253,68725986902042),(1254,5906251831),(1257,19949416044135956002979846),(1258,66525151305750),(1260,1108001519159402643),(1261,43432856961041),(1262,68725987016736),(1263,544988886527975456),(1264,51132592922694),(1265,125356406628524),(1266,1121529911972421813),(1267,66525151551513),(1269,3959685145),(1272,56630755057686),(1275,5906153527),(1276,9596829722),(1278,43432454307847),(1279,62870636662092568835793031),(1281,56220806559247735596744762),(1283,1765467132310904838),(1284,562985691509047338),(1285,3691249678),(1286,43434400546833),(1287,770184260119650330),(1290,6174621755),(1291,8929305122037949988920),(1292,1085496716571312273),(1294,37783396483986388673036367),(1295,586851588373261827712784408718),(1296,9187586567272167874776),(1297,1094503917638443208),(1298,56630755082319),(1299,75264709159097997880393908),(1300,3691249690),(1301,41377211440803830062539842121656148121),(1303,1121529912375042229),(1304,1121529913046130869),(1305,112163810771143),(1306,3758546994),(1307,1108013067185963208),(1309,481939041164943371),(1310,614092617278932528298211213510),(1311,4027015210),(1313,1121529911972389045),(1315,8389279773),(1318,129758144512204),(1319,1085496168560664777),(1320,310374907388481571281560244770004614103176),(1321,247613398214211335395356106770),(1322,562985691509096480),(1323,43432856993809),(1325,125356406571179),(1326,103366643630131),(1327,131957033582792),(1329,58830046773327),(1330,1053965464550211610),(1331,7718240278),(1332,1393961290849851779343701017153408306982101026),(1333,1121528813870399705),(1335,2454431560583041301546289728946210),(1336,8301958157414907936913),(1337,7718125594),(1338,8929070911221921120426),(1339,37783396411922745173442592),(1340,136347495702621),(1341,88515048570928),(1342,614088988508747883508341940279),(1343,3691249693),(1345,30238717460505),(1347,9150679559526753444023),(1348,15089733908563664945162),(1349,123617277192009961460531234),(1350,1040432681274515591),(1352,1094478076094898330),(1354,2028448958170856148560897942634506),(1355,68726658031645),(1356,8892267458775312760857),(1357,13624041498),(1358,14564352151),(1359,7718240326),(1360,8892344075504718160017),(1361,75264044999740253053100177),(1363,74357903825628976409706522),(1365,8892357587953001930905),(1369,616568497505077240885111349426),(1370,9187564044875917402320),(1372,130300517449820),(1373,20771540470983943131799324541116284994),(1374,8965964399368870273158),(1375,16711999710),(1377,544757697290793403921059741836),(1379,4612208499213262880850),(1381,842273747780214938),(1382,7718273050),(1384,8120844313),(1385,68008940267284168001929271),(1386,960679253107081232129213087776),(1387,134706416558269),(1388,129205167079578),(1390,16711925943),(1392,2535600817311215543840439949131810),(1393,8855495625549374685325),(1394,1121523865665069209),(1395,8966198612941531087050),(1396,614091710584585833374241325254),(1397,15503966391),(1398,74962256289213461228847200),(1399,66528238559257),(1400,247613398214211334845600251910),(1401,30226244899195719585644562),(1402,73449143452635238231269527),(1405,56630218186766),(1406,6457126128998823690272),(1408,563012083009781840),(1409,136351656902713),(1410,58829375660091),(1411,1094504467595583690),(1412,117570471193471488761184273),(1414,72846451650961772264423600),(1415,74962477695182193261142151),(1416,67959316865511071794822338479277752352),(1417,11879686289),(1418,1058448728716075162),(1419,1000293334364091801536485982242),(1420,74962366992199753001500882),(1421,112434676561689027271131220),(1422,1094503917571096746),(1424,48383813828615),(1425,136351925371000),(1427,222108463186019),(1428,58830449516621),(1429,1121523862846480534),(1430,15089733922307694616582),(1431,111605799575566),(1432,563016478237302816),(1433,1108012517094400166),(1434,563000535318700064),(1435,136355885252797),(1436,16617053865335653605904364093481017350),(1439,8929066404872709161106),(1440,846779544618074167),(1441,9187586561773535674520),(1442,1058449279075721355),(1443,563013732679901244),(1444,1823994135250690054),(1445,1026944424931295389),(1446,4612231016109069262889),(1447,68917073752784910748811421),(1448,292766414929133593),(1449,102816485294234),(1451,100067639132214),(1452,1108019114164297941),(1453,1040428282691068039),(1455,1085463728873414798),(1457,8966176092744169758924),(1459,14564352146),(1460,8633913992795529773222),(1461,1085463728604979342),(1462,9150684072475383972018),(1463,129207784259722),(1464,1094478076094660755),(1465,8117414157133615882380),(1468,2147721230),(1470,14228807835),(1471,8929066404873044705419),(1475,74357904041848494076903570),(1476,563013732276854829),(1477,9150693079674101596338),(1478,1040432681274695830),(1479,788210208669253766),(1480,74357461319984127709397126),(1481,9076838535089524097190),(1482,1058470169796796589),(1483,129204025663563),(1484,517946396499173414),(1485,29922832695026112912244742),(1487,1108012517093924999),(1489,68726658080847),(1490,1053968762011246606),(1491,8929278100439850025010),(1492,1121528814205796553),(1494,15772115115),(1495,508960089509019662),(1496,75263159357832243644145800),(1497,1080966175620202523),(1498,1085496717980573866),(1500,1026919682899566764),(1501,846779546095444141),(1502,842269349062525062),(1503,6936818041062713081990),(1505,12081004608),(1506,1116971880143011856),(1507,9076622340865188372615),(1508,9150693079674101637298),(1509,8892384613396708196527),(1511,102816283992218),(1513,1040455772025577638),(1514,1108012517094113414),(1516,126449139376192),(1518,9113750043681558446218),(1519,102816753819818),(1520,14832787602),(1521,6862977020473640075402),(1522,842269349196808334),(1523,131947905556497),(1524,74357866968201517417545863),(1526,8892375604000980631728),(1527,58829241442374),(1528,58829241442318),(1529,136355683147854),(1531,126456051728466),(1532,8634112154473641828406),(1534,30226208005707572233650182),(1535,1058470169796796554),(1536,129207784521915),(1537,9113745542284175786150),(1538,16510673125),(1539,14832705692),(1541,6494042137350181625991),(1542,1026944424327389329),(1543,96768768532615),(1544,75264709159097997880393907),(1545,8228076619823022727334),(1546,1085496717980590253),(1547,8117414153834745462817),(1548,1103504516803125429),(1549,130303873360038),(1550,508960090381475872),(1551,544997684567400496),(1552,65289410557456870878118033),(1553,1085496168560730313),(1555,72846193360510996046348500),(1556,58830046748698),(1557,136355549880537),(1558,131957033476281),(1559,68727597703248),(1560,116562394153159),(1561,609122721168231740982466625682),(1562,563012083009732650),(1563,4787193422950786419182440184782988),(1564,517972787932479526),(1565,1116994972370542650),(1566,1116992773347287094),(1567,136355549880529),(1568,9150670556728430928048),(1569,8633913992245639692430),(1570,131955691233424),(1571,128651182596171),(1574,96768768655499),(1576,614091105974070521880817033358),(1577,97311141593120),(1581,1103511113872875695),(1582,1080963972637270070),(1584,65288783476248604570755208),(1586,74961998034774437586477204),(1588,517972787999858726),(1589,72846414644858892733243558),(1590,15235530935),(1591,8892393607393635139616),(1592,57181517504550),(1593,96768767614991),(1594,224308023345251),(1596,129204697268362),(1598,16175112368),(1599,15436054599),(1600,277331515939638287204775952418),(1604,1117019159747502185),(1606,8707921672960638042284),(1608,56630755057689),(1610,9150639029324163661929),(1611,1026919682832433294),(1612,136351522848888),(1613,63229099892762),(1614,58830449401898),(1615,1058449279075877039),(1616,1058442681200779430),(1618,8892357563211104788655),(1620,1062978719843836079),(1621,15235186860),(1622,9150666051479267631279),(1623,1026923531660058796),(1624,125356406571175),(1626,153825742750172195952898288657786420150278),(1627,30225396254380090508771338),(1628,9150404784419448447030),(1630,544999334170386488),(1631,500184299868763656465291255862),(1635,609135415000036175628993880199),(1636,153824247165813226898073070772647151149090),(1638,5030641769895663143927171817840815),(1640,1107986675684991111),(1642,59380809195562),(1648,128655343714396),(1649,1040432681274720431),(1650,20771641892937597656624166709823340578),(1651,517946396499173398),(1652,1022419932166848682),(1653,1121521114201645228),(1654,98967590469656),(1655,8486524694388450672815),(1657,128654941454442),(1658,43434668982289),(1661,12081004622),(1662,123152483745867),(1665,12483526683),(1666,102264782405655),(1667,12215058455),(1668,1053942373731975182),(1669,3758546982),(1671,35738154885145),(1673,8892389092256384262289),(1674,9187586568370605498539),(1675,9150422813657874776121),(1676,1035911484024561697),(1677,1121498023584800846),(1679,8744693534779314937998),(1680,122408351372412926619615298),(1683,123315045737123898500644930),(1684,19940793260981850140194676532354359330),(1685,846779546430816403),(1686,13623853115),(1689,37783396483986936012668976),(1690,1058442681200550027),(1691,1058470169058599051),(1692,842269899086766219),(1693,1040455773703159951),(1696,9187586568371209437337),(1697,1085497267669303441),(1698,8412566580757278351517),(1700,68917073752784907527233681),(1701,8412728729584041926801),(1702,508963937799643153),(1703,1108019114163978386),(1704,9187573055923462873261),(1705,96218407903247),(1706,96768768688167),(1709,14351864157160289263626),(1711,1013430876397371481),(1712,1035927981665935530),(1713,8302034753247350333593),(1714,1121528813467541680),(1715,68917073743777711762178193),(1716,75264524628598619127906464),(1717,8412728729588269785233),(1718,9150666050929243381857),(1720,75264044999740253589995677),(1723,63223663550475),(1726,58830046748731),(1727,129206173704365),(1728,1053942376080785434),(1730,128104312660038),(1731,56825306493165181198278796),(1732,1107989424464371878),(1733,63228831457302),(1735,65288746582760457151651976),(1737,53332220051488),(1738,9150404801458388541468),(1739,851283146125320246),(1741,7785570354),(1744,130304678666394),(1745,9076838540036118274182),(1747,11812520078),(1748,11811479567),(1749,3288653839),(1751,292764215100571665),(1755,2028436574841048498591740620718112),(1758,8389550109),(1759,8486047271590289784896),(1760,842269349196734606),(1761,68725986779168),(1762,8892172917275381571719),(1763,284756435243629658348332335110),(1765,9150404794861318774800),(1767,8412719701495811309740),(1768,131951865233435),(1769,68916999808164484594475158),(1771,8121000024),(1772,517946396431958042),(1773,145657469730896578290034604044681839067154),(1774,53331481591834),(1775,15052993577442018426946),(1777,10470252679),(1778,1058470169796780186),(1780,8966176069101917806726),(1781,20771215915288153484462613428554760226),(1783,12483518599),(1784,819708464401399840),(1785,102266795638811),(1786,123314603015258981840576578),(1789,55315034689386229911437448),(1792,73450582474313923336487065),(1795,8634098644228005576842),(1796,1121529912375025817),(1797,16616688715104353277841031299877453839),(1799,851283145453584412),(1800,247614607029336973683879657478),(1801,9150404814659708788793),(1803,1035930174178779194),(1804,131953476337776),(1806,63228495749175),(1808,1085496168627544240),(1809,128649974784093),(1810,12482887707),(1811,8707921672960839467182),(1813,52896887902249042893193350),(1814,58830382293021),(1815,8855473044874511269958),(1816,8966176092740612628618),(1817,125356406612139),(1818,32437740740622),(1820,74962256289192566078259256),(1822,1108019114298212524),(1824,102262903144462),(1825,8228076619823156764810),(1826,8671005642625423638703),(1828,102265050628110),(1829,131957099700302),(1831,465519862336850895076083253388),(1832,1094477526070321287),(1833,508960090113040416),(1834,12483264539),(1835,32439284269081),(1836,1058470170803527819),(1837,544997684231733304),(1838,1103514962096447634),(1839,6752314569879196680216),(1840,66498779342142890883367052),(1841,56523075042764573104979992),(1842,74962366776000577105117318),(1844,15906275499),(1846,1080992568462647392),(1847,3959660569),(1848,1035911485299933273),(1849,4612231016111888195632),(1850,508963388043436046),(1852,9076838541138515624108),(1854,1053925883809448025),(1856,842273747645841542),(1857,544999334170386529),(1858,116008678514822),(1859,123153624801369),(1860,94012271190042),(1861,129204428840975),(1862,837755300919640078),(1863,35738087784477),(1864,8412557569709665730702),(1865,1080993112984207494),(1866,30790016966671),(1867,508963389251903502),(1870,6936818045460759527558),(1871,102259816136726),(1873,15033024545),(1874,126450683093025),(1875,1080993118353219757),(1878,7718191139),(1879,1085463728873414795),(1880,8634112133582920499216),(1881,1035949972367810657),(1882,9150670557278186627245),(1883,15435620416),(1885,2312442299146564760276648040136722),(1886,15369764897),(1887,8855495597511828357259),(1888,1108019114163789971),(1890,517972787932553258),(1891,517972787932430378),(1892,9150679559526753427591),(1893,10201186337),(1895,16175112400),(1896,11409866767),(1900,68727194492954),(1901,563012083009536042),(1903,1121522215793639576),(1905,127558852591799),(1906,66497856892329422908178465),(1907,37783212016546748941434936),(1908,6174687291),(1909,79173159346191),(1910,128657893703713),(1911,15033630753),(1912,10469998625),(1915,544992183451983894),(1916,8633724795425248198672),(1918,8855491059272215289915),(1919,563012083009732687),(1920,9664315425),(1921,16175112241),(1922,8855279414832968810608),(1923,4027015218),(1925,1116992773616238712),(1926,10469924942),(1927,1053928083101024338),(1928,66800826086393288456257672),(1929,8966144543904526360730),(1930,6899875013319594303622),(1931,8965964399369407144070),(1932,1022419930287661190),(1933,1094503911664967744),(1934,129205234262170),(1935,842259452384034894),(1936,1026923531458551947),(1937,6899870506965013037088),(1939,9187564043226247004313),(1940,17780452892580211582820877518944419846),(1941,1008906376451637281),(1942,1094478076094898315),(1946,824254950485975175),(1948,11812552846),(1949,11812552719),(1952,1058448728514551943),(1953,16174686381),(1955,79169132437529),(1958,9187577550726460014753),(1959,7718092822),(1960,8671005642625155195053),(1961,102265050628118),(1963,71333523232276441975726225),(1964,1121499123901980838),(1965,4612194984015663063088),(1966,1121515066753458342),(1967,74357867170859102468620433),(1968,614088988509018130276471324824),(1971,53331616178208),(1975,1121496924475826326),(1976,102258876801056),(1978,508950193299922958),(1979,1053968764360048690),(1981,20771641885506027784754795814830170146),(1986,68917073743773313178738833),(1992,8892344075500490194977),(1996,66528306159680),(1997,1040455772025577647),(1999,132502762373262),(2000,11812519951),(2002,11812552870),(2003,7674696810111240904840),(2004,9150638968851158327395),(2006,14832722058),(2007,129207784398986),(2011,126456052449450),(2012,8855274888140710928435),(2013,15503646887),(2014,9187577554574280925337),(2015,96768433021074),(2016,11409866894),(2017,16174686353),(2019,127008761233591),(2020,59927343505434),(2021,129205166981262),(2024,129758144512209),(2026,62129655324743),(2027,8486150840636548497424),(2029,1108013067185963217),(2030,75264709114055404201541816),(2034,8117288054694178029595),(2037,1094484673970004151),(2038,12282290311),(2039,1094477526070411414),(2040,66526963793952),(2041,9731956871),(2044,544997684231471129),(2046,15772057772),(2047,9150287690829002063899),(2050,9866182799),(2051,102815948390415),(2052,1080992568462540842),(2053,74357866968201517417570439),(2055,282270278373169389826809610246),(2058,837702519261233174),(2059,1117024661197946937),(2061,4612230989720387510304),(2063,1058442131310518411),(2064,102264245583904),(2065,6510321742),(2067,129207784521908),(2068,8375646064413279936594),(2069,8228072115123816439946),(2070,126456051843095),(2071,131947905556544),(2073,1121529913650462901),(2074,32439284269085),(2075,126449743298582),(2076,1010196854678518973768973959200),(2077,32040223802816536584192010),(2078,262473513687866013821801209896),(2080,75264044999740250368745617),(2083,1121530462734835865),(2090,100065222066202),(2091,30226208005708121989464079),(2092,1053944578527314058),(2095,1080966174814896207),(2098,100065222246433),(2101,133048692228146),(2106,136351656640535),(2107,8855491124144945102898),(2108,846779542068420700),(2109,594274089530533616215502471304),(2110,9150666052578712469664),(2111,9187586566721338155123),(2112,1121523313090437255),(2113,6936817975635126517782),(2115,8634112156672665083962),(2116,1053968761944014862),(2122,131951059927073),(2124,1053925882802479130),(2125,100614844506161),(2126,1982565),(2129,1116976278525190177),(2132,102264782946336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc106c5ab1fb5 0x117422c801d0d4e 0x3cec597406f804e 0x73c11d8241204e) (w 0x2342148fd10e02 0x21f210cc02708ba 0x1782121c16918e2 0x4f4121424787be)) (q (w 0x10a4077824702d2 0x4c10c805b003a 0x4f6013845d011a 0x7435381fd041a) (w 0x5a6013845908ba 0x116400e86a70419 0x3252106c02708ba 0x9742ff86010b62))) (q (q (w 0x834077813d1e76 0x4c10c805b02d2 0x23400e842900de 0x187a037c02708ba) (w 0xcca077c46b0c82 0x1ffa09ec15306a2 0x4f440b8999056e 0x4c246827d105a)) (q (w 0x22344358c0d01de 0x9c00e86a71116 0x3bc009416980de 0x3f6c0b18883110a) (w 0x10a4353873f187e 0x9c22e808d003a 0x1be10c816900de 0x58e28085d70d3d)))) (q (q (q (w 0x5a60a883e109e1 0x19a106c14d1321 0x100c2ff8147045a 0x14042eb84ef0d4a) (w 0x1ae435886fb0d7a 0x8344d084230112 0x151c43f87bb10ca 0xe0429e80ef0026)) (q (w 0x19e1d2839d0746 0x268435c844709d5 0x4c235820d02d2 0x21d43e588830a8e) (w 0xe8c1ce83a500ce 0xd4441940678702 0x7440e8153066a 0x90e6df882e8433))) (q (q (w 0x91e40c82111029 0x9c22e83510485 0x91c51f806f0a7a 0x86407780130a8e) (w 0x171c0fe88ff0a7a 0x1f407a8765125e 0x19c21083d7084a 0x1bc2ac8c0d08f2)) (q (w 0x9c04c845d011a 0x3a4a033c429003a 0x78c08b8f5f1d7e 0x117435390292016) (w 0x1bc2a38013004e 0x207c70e880701ea 0x151c009846b0a7a 0x2bcc211421980de))))) (q (q (q (q (w 0x273433b82e0848f 0x160440381d70226 0x15e410a8c3f0102 0x18943bf827d0432) (w 0x4c235861f15a2 0x226429e86a70a8e 0x1bc00e806701ea 0x159a040c02708ba)) (q (w 0x204644888518fe 0x1bc29e80671126 0x19e00e802708ba 0x334040c3691955) (w 0x30fc2c081e71e2e 0x743538feb00ca 0x1514013845908ba 0x268210cc06f0a92))) (q (q (w 0x10844fb8011097e 0x1602124c39b0762 0x342c0eb82490b56 0x1efc434820d1282) (w 0x1a9c04d87ff1116 0x1564606847908b2 0x74013845d011a 0x1bc03385490852)) (q (w 0x24145e383b08137 0x9f484c85ab01ea 0x205c1a881530666 0x26c10c87b1105a) (w 0x1164298852d0d4e 0x74013845d011a 0x1bc03385490a8a 0x8342e98b38803b)))) (q (q (q (w 0xe741d285b50846 0x21b44438bef07be 0x14f400e883b0f86 0x1bc2ac8c0d08f2) (w 0x10a4013845d011a 0x22465a401d80ce 0xe945f8820d0b6a 0x22346238bef073a)) (q (w 0x21e43e788411126 0x11e429e8067003a 0x2340378559181a 0x76214802708ba) (w 0x9e3dd88651341 0x7d414382ff2079 0x1be1388ca080cf 0x4a04dc5472065))) (q (q (w 0x198c00942198cd6 0x95e14b80128493 0x4a14bc29b0025 0x195c009429b853a) (w 0xc2e31a8012853b 0x4a190c6330025 0x18ec00943238c6e 0xd8e2a38012864b)) (q (w 0x15121c3c8cb0025 0x18a400943c98c2a 0xf3631780128797 0x4a154c6150551) (w 0x185423b43cf88e6 0xfe6334801287bb 0x4a201c6150cdd 0x195400942a18542)))))) (q (q (q (q (q (w 0xa961528012880b 0x2542151c2a30025 0x18544c344078c2a 0x105648d80128823) (w 0x4a220c6d10025 0x290c0094447932a 0x114e58c80128893 0x4a22ac9110025)) (q (w 0x2c1c00944578f92 0x11863ee801288b3 0x4a239ca2f0025 0x2d64009447795d2) (w 0x122e30a88c488f3 0x2dfa246cae70025 0x1854510448f8c2a 0x14a630a8ad68937))) (q (q (w 0x4a296c615144d 0x2f24009453196e2 0x151e54380128a8b 0x4a2b7cb8b0025) (w 0x185447345719446 0x15e645c80128aeb 0x4a2bec7410025 0x2794009438b8716)) (q (w 0x164e5c380128b23 0x4a2d4caa70025 0x353c00945b19462 0x171630a8c108b7b) (w 0x29d22f0cb1d0025 0x380400945eb8c2a 0x180e30a89788bff 0x4a314c615142d)))) (q (q (q (w 0x3994009462f9d92 0x18d676080128c67 0x4a31bcabd0025 0x3c5c009463b9e5a) (w 0x192e78980128c7b 0x4a32ac6cf0025 0x18545f9462b8c56 0x19664c680128caf)) (q (w 0x4a32ece3d0025 0x2db4009465f9bd2 0x17462e880128cc7 0x4a1aec35d0025) (w 0x3334009466995ea 0x18e631c80128cd7 0x4a337ca910025 0x117c00946798fca))) (q (q (w 0x1ac630a8ba688bf 0x4a35ecd510025 0x3fbc00946c391ee 0x1b4630a8b3e8d9f) (w 0x4a36ece510025 0x185448747019c62 0x1cde81980128e57 0x4a39dc61520d5)) (q (w 0x2d8c00946458c8a 0x1d2630a909c8e83 0x28aa3a5c61517d1 0x185472e47598c2a) (w 0x1d463a880128f1b 0x4a3d1c9990025 0x185402e47b19e36 0x5ae0b5801280bb))))) (q (q (q (q (w 0x4a251c4a30025 0x248400946159c12 0x1ee03d80128f8f 0x4a03ac0750025) (w 0x574009406980d2 0xb9e173801282bb 0x4a07dc0fb0025 0x9e4009406580ca)) (q (w 0x336066801284f3 0x4a06ec0dd0025 0x372c3a340138136 0x14d401e853a8137) (w 0xb3421e82f4807b 0x20623e4c1cf0d4e 0x3b1c41547d7917a 0x14c62988bbe8fbb))) (q (q (w 0x2a3f1c5031851 0x18fc351400b84de 0x1fa621485228fcb 0x16da3f6ccd50fe9) (w 0x212442588038a7e 0x3de07b817c9017 0x31a23f6c7ed0ffd 0x110c664481b8b0e)) (q (w 0x1fc414386b08887 0x203c729880c9043 0x136c68348319032 0x20f60a181889077) (w 0x200241fc4b114cd 0x8042a048418146 0x80636686ab0296 0x1c6c35985d90b29)))) (q (q (q (w 0x8061a886a10402 0x15042ca835f0145 0x1b9c38887130d96 0x187c2b18201051a) (w 0x1fe425283bb0d5a 0x19ec0fd87f30f4e 0x12c44ce83110c82 0x2a7c533810d0222)) (q (w 0x299a0fdc4b10fe2 0x2014100c4db1a0e 0x7ee40384b103f6 0x1aac0a88d770315) (w 0x149429083b7049e 0xede533810d0222 0xeee7c2801d1ad5 0x12963c381970fe1))) (q (q (w 0x352c2b1cf2b0fe1 0x26da2cac4a50ff6 0x36419146cd94e2 0x3cc0b88d668e27) (w 0x3cc0998d6682e3 0x1252079c03b1696 0xec5a580730156 0x4ce2ca90648157)) (q (w 0x1cc4db81710271 0x5c626d86148273 0x5fc5be81fb0cf1 0x26dc26986cd00e6) (w 0x4cc0c887fb0a4e 0x129407890650ac6 0x2f7c1268f10892b 0x20147bd87ef126a))))))) (q (q (q (q (q (q (w 0xed401d8bb118c2 0x14ec2798b4b0a22 0x9cc5ab8801092a 0x1fe43f887d304de) (w 0x6443fd87f30f4e 0x158c00e84a5100e 0xc8a126d0650266 0x35c1a881530c36)) (q (w 0x5b401481610fde 0x2e416082cd00d6 0xec6108c610176 0x1fc429d84f31696) (w 0x6443fd80f1092a 0x7435384a5100e 0x93483281330ac6 0x5845be871282db))) (q (q (w 0x7ec26984db166e 0x5dc29d817f00b2 0xec01c80f31696 0x2d5c03880bb016e) (w 0x74832824d02da 0x1fec09986a70ac6 0x1fc2099c4a50322 0x4ce0998767033a)) (q (w 0x393a0b0c27d0645 0x35fc7d6800900c2 0x18611f823d0a76 0x2fa0b6c4630641) (w 0x10040a887f11606 0x1fe409181050986 0x201409987f30f4e 0x1fbc4ff863682ef)))) (q (q (q (w 0xdfc52a834904ba 0x18da126c13306f6 0x740d889ff1b2e 0xe40488a50892b) (w 0x9bc5ab8d970c6e 0x740d887fb092a 0x23341128334892b 0x265c1a8813d02a6)) (q (w 0x93418a84950fde 0x7409987f91662 0x5dc3b3820d100a 0x1fc40d887f5100e) (w 0x4d45ab424d8fa6 0xa74349801d1686 0x125612686a70d1a 0x5cc46186370fdd))) (q (q (w 0x2e405d807d0122 0x2d2c099849507a6 0x1fec00e81b10a76 0x1a4417e837e82e7) (w 0x9bc3f88b57053a 0x1a9c099817304ba 0x3bfc3ff4173849a 0x1c5440080130a7a)) (q (w 0x1fec137827316ae 0x1cc4f887fd1392 0x135c4ba84d11a0e 0x1fec0b984b109b6) (w 0x201c3fa801d0362 0x263a0b9c7d3049a 0x126c83f859f080e 0x25341a49078849b))))) (q (q (q (q (w 0x1fbc12688051972 0x14442758ee907ae 0x14ec3ff84f31696 0x5cc0fd87db08d6) (w 0x1a9c00e88070fea 0x35220b9c1b10ff6 0x5dc3b3424d8362 0x1256683818c82ef)) (q (w 0x6c46a5904102ed 0x12520b9c7fb02e6 0x5de3a180870266 0x342224dc7f502e6) (w 0x116673a87fd08b2 0x5cc3a1861d0fe9 0x1252252c7fd1002 0x5cc0d7813305e2))) (q (q (w 0x201416e84ea892b 0x83423586d70222 0xed447286a720fe 0xbc42798b4b031a) (w 0x5cc24a803d0fea 0x1e9c3fc87fd094a 0x7ee0fd81330ff6 0x1c64402854101dd)) (q (w 0x1f6c54481af0eb2 0x1a9c00e88071a0e 0x15843fd87f30f4e 0x295c0a889db03f6) (w 0xb7609981730e86 0x276c16e8aab1a0d 0x1fec0b9874305e2 0x216ec7f50266)))) (q (q (q (w 0x150430f8625056a 0x7c2748b490e2e 0x2fc421180c302a2 0x276c52b8f751186) (w 0x1fcc3d3874305e2 0x1d0c21d87f50266 0xb7440081730fea 0x124200fc1fb0ac2)) (q (w 0x11620fdc17305e2 0x200421488b3081e 0x134c3a18aab0a6e 0x1fec4db82f10fea) (w 0xb760b9803d003e 0x3a43fe839b08ed 0x17c421d8e751eea 0xbc43fa87430ff6))) (q (q (w 0xd1411f821c81d3 0x365c098817b0c96 0x1fec4b9860f01f6 0x5cc01e801f03f6) (w 0x10d44774131803a 0x178c3ff8d091746 0xb7407488010262 0x4440a181510d56)) (q (w 0x201c0c690550186 0x26dc1f887f505e2 0x1fe401e84db09b2 0x1d0c09987f30f4e) (w 0x3a600f87fb02e6 0x298c2a484630829 0x1bea098c7ff09fe 0x54435c8e11096a)))))) (q (q (q (q (q (w 0x415421780c30222 0x30e57d83a3031a 0x16741ae83631135 0x201409880c30ffa) (w 0x4cc3f987a70ff2 0x26141da84f30e86 0xbc43fa86a70ff6 0x2ea41208b568187)) (q (w 0x261406186151aca 0x7c0fd81731556 0x3a45a584d90a1e 0xf5c24640c38ff6) (w 0x2bec3fe8d090846 0x20043fa82f10876 0x1d0c07485110186 0x30e24d801f02e6))) (q (q (w 0x5da074c5c31135 0x5cc3fa80c3035e 0x1c8c16b847e8187 0xc1436586bb0e5a) (w 0x81c6b0413185fe 0x5de7a180f502e7 0x2ea120cea510b1 0x2e4a05dc27500e2)) (q (w 0x34426542d7878a 0x58631f816085bb 0xbc623384850c3d 0x6f21d0c3bf0741) (w 0x2dac4ff80b700d6 0x190457741bd84e6 0xfc60848a66877f 0xf22217caf109d5)))) (q (q (q (w 0x96412a8d3b0416 0xf2221ac1e31772 0x85c1e4439f873e 0x10d222ccb8f17aa) (w 0x34ea21ac6a7180a 0x95412c82150792 0x9b40e18bfe88cf 0x167c16b8b428387)) (q (w 0xb5e53c886084db 0x301418e8ceb1cf1 0x1e2c281894c88ef 0xfec4194491906a) (w 0x150437e85dc892b 0x1e0c535907e8937 0x167c20844a58cca 0x25bc41a4411871e))) (q (q (w 0x3b643c345639212 0x1a6c3114595900e 0xa1c235895f159a 0x293439f886a8b87) (w 0x15741ca8559108e 0x6bc4d387948d37 0xee479446fd8322 0x13ac563804d0906)) (q (w 0x11ac5668a67095e 0x204c07a8ca910d6 0xb84673828903b6 0x15742a7855905be) (w 0x74c3e888390f72 0x14d408984f303a2 0x1a9c5e18edf0dfa 0xbf433387fb0de6))))) (q (q (q (q (w 0x1f442af855b0d2a 0x7440e982490cca 0x136c1f887728ccb 0x199c3fd86650962) (w 0xcb440943f18492 0x11ac56690790d5a 0x21dc2ba894d0692 0x74c0e887d107e2)) (q (w 0x10a434d466589e6 0x1dcc0d786958a72 0x21dc35384b10986 0xc24414471387e2) (w 0xe5428987130cfe 0x1bcc1f88877072e 0x199410c87fb07f2 0x1a521cac1d303a2))) (q (q (w 0x19dc3b98bc30dfa 0x7440e984b10986 0x1a561f888770d4e 0x11747c881132105) (w 0x396c3ca886f12e6 0x7dc70983611026 0x1a9c2ae83911786 0x74437983f110ee)) (q (w 0x1a541a487fb03a6 0x13cc3e883950d32 0x74c0e883f90de6 0x21ba1c8c6650432) (w 0x384c72d83791e06 0xfe4379821910ee 0xfc441481d303a2 0x1ee40ec8ae0872b)))) (q (q (q (w 0xde45e141d99072 0x7644378c7d04ba 0x1a8c1ca84bf0cee 0xfc443b83910d4a) (w 0xfe437984f30fa2 0x8643fd81d303a2 0x358c3ca41d98cca 0x1dcc4e68a470962)) (q (w 0x21dc353846b15de 0x7643e8839187e2 0xfc40e881d30aea 0x14d437e8772872b) (w 0x384c72d84b10986 0x1a9c0e881d31786 0x1bcc16a83f110ee 0x7443e8839507f2))) (q (q (w 0x32f21cac1d903a6 0x22b425a84bf14d2 0x19b45e185750de6 0x153c1ca87fb0432) (w 0xfc443b88390f72 0xe560e981d10fa2 0x74c336869b0de5 0x156c305842903a2)) (q (w 0x153e1ca886f0aba 0x7440e9800f15f5 0x15742ad860b0852 0x15d41c8400f908e) (w 0xfc4007886707f2 0x7640e981d10fa2 0x15742ad860b08ba 0x153c3fd839510de)))))))) (q (q (q (q (q (q (q (w 0x7662e68802801f 0x1f4400785a310ad 0x211a0e8c1d303a2 0x3c42b886f086e) (w 0x7460e884291d9e 0x3e0e8800f1d79 0x157c2ac812108c1 0x19ea007c00f072e)) (q (w 0x12ec2fc41218962 0x110c29141d18612 0xe4625889f683a7 0x20221cace871131) (w 0x25921cbc5631212 0xe521f8c46301fa 0xe5633e86810c82 0x27021ccc00f0731))) (q (q (w 0x3c51e4443801e 0x156600789848a9f 0x26da2adc00f12e9 0x3c229455d801e) (w 0x36007800c88a7 0x1352003c00f000d 0x3c5a744d5801e 0x158e00789e28abf)) (q (w 0x309a2bac00f1819 0x3c5ee45f9801e 0x1a560078bec8ccb 0x32ba34cc00f1771) (w 0x3c663469b801e 0x1c4e0078d708dfb 0x374a38ac00f1a95 0x3c52d471b801e)))) (q (q (q (w 0x1d660078dce8e87 0x192a3b9c00f1d21 0x3c790464b801e 0x1e560078b4a8f07) (w 0x19723dcc00f192d 0x3c1dd465d801e 0x1f4e0078d448777 0xd723f9c00f1555)) (q (w 0x3c719435d801e 0x204e0078aa28ff7 0x3f72414c00f1961 0x3c8204839801e) (w 0x213e0078ca4908f 0x31423a0c00f0e81 0x3c6b44857801e 0x3ee00780fa90bf))) (q (q (w 0xdba057c00f015d 0x3c03a436f801e 0x5ae007816a80eb 0x106a251c00f0945) (w 0x3c005441b801e 0x1b3600786cc8017 0x2aa079c00f01e5 0x3c09c40ab801e)) (q (w 0x3e007824c8273 0x1fda042c1090109 0xdcc5a0424d9176 0x9bc7ab48678692) (w 0x21be4768a3490d7 0xdec1be84851a51 0x1092438cb4712d2 0xfe42c04247848e))))) (q (q (q (q (w 0xc7437e8f58884b 0x28d237ec1cf0cce 0xc1c68788e1065a 0x21de3e98c9e90e7) (w 0x151a43dc1a106fd 0x74354488199d2 0x223e23c84609113 0x3a72369c34f0da5)) (q (w 0x354c0c64895968a 0x1f1441b489786fe 0xe061c283830702 0x5721c1c57f03bd) (w 0xd8c2c985bd0c56 0x2c34173415d87f2 0x92c14d80130c9e 0x243808b6f1ffa))) (q (q (w 0x10e400e835d02ba 0x11541b183f91722 0x5f2009c38303be 0x389c151863505ba) (w 0x3eb42e081bf0816 0x1e8c13b8b6f07da 0x11d45f08e6082bb 0x5f40d786d4837f)) (q (w 0x167c33042dd82f6 0xc8416e84570f2a 0x18c5da8365037e 0x1914813882900ae) (w 0x1940ae800912a6 0xe0c22a836307f2 0x10e40ef801303c6 0xb9441c84528027)))) (q (q (q (w 0xfe420483991666 0x128c074405786c6 0x11d402b859308a6 0xf1c1f680090b7a) (w 0x17841fc83990786 0x4c1b184090e82 0x18e0be806480af 0x4c2048a330bc1)) (q (w 0x15e1b18057071e 0x3a6168823706d9 0xc8422986850ae1 0x4c1b183f91862) (w 0xc43438c3282bb 0x37426580050066 0x118461883b10ae2 0xfe439b85330cba))) (q (q (w 0x3760ae801306c6 0x37606e8c3108a5 0x3f4452685df071a 0x29320aec01306c6) (w 0x5761b1815d0726 0x181407d825904ed 0x15c40018b9f0066 0xe3c00985330762)) (q (w 0x5742e08393091a 0xd8c23c845700ae 0x3ee1fc888907f2 0xe64209840f01b9) (w 0x37607d815d0026 0x16f43d180090435 0x1184125843d1136 0x2ccc1e3848d0d2a)))))) (q (q (q (q (q (w 0x4c1b183f9071a 0x15c0ae823b0b82 0x7a2009c0dd01f6 0x393a02bc2210f46) (w 0xb74295879509ba 0x7a43d180e900ca 0xb1c20a84430d52 0x17c02a85bd08ea)) (q (w 0xfe423080030012 0x1e8c0f1822080ab 0x3763ca806480bf 0x167c074c3990832) (w 0x87411d82391136 0x4c02f801d07f2 0x164c19e83390c96 0xfe42de8475082a))) (q (q (w 0x15402f843907de 0x2f3c361405f8026 0x3ee31a85d1054a 0x144a074c01d01d1) (w 0x18c0aec52b02ea 0x18a0bac0d100c7 0xe340ba84cb019e 0x8ec11c895d01d2)) (q (w 0x15c12880fb043e 0x10e402f80050c6a 0xfe4009805507de 0x15e2cf8b4280ab) (w 0x17e1fc82a30732 0x79c39a8d7d0f59 0x18b2031c3f90b26 0x3940ae8c21047e)))) (q (q (q (w 0x2d0c28883990a4e 0xa8c0f483990b3e 0x234031800501aa 0x132c20a8ab5087a) (w 0x13cc00e801307f2 0x18e1a285110a4e 0x15ec09d859f1605 0x12bc685839b05fa)) (q (w 0x3eec3ca81fb0226 0x75c02a87c100ca 0x2df400280d117aa 0x115c231847501ae) (w 0x346293852b07f2 0x17c4ae8c210125 0x154288879500c6 0xa8c5ea81e900ca))) (q (q (w 0x2431a80cf01aa 0x132c16380af000a 0x115c068841508be 0x3a202fc52707f2) (w 0x368402a82391666 0x2bc06683f9068a 0x2f543ca8de280ab 0xcc1c340639666)) (q (w 0x301c2cf87830af6 0xb1c1fc806301ba 0xfac2c9805508be 0x105422f84cb058e) (w 0x4c1fc845701a2 0x1bfc06e403380be 0x34426584150066 0xce1fc84570a4e))))) (q (q (q (q (w 0x15604481510315 0x1f479d8b5306dd 0x18e1b48d2a80bf 0xb7c533863f11a9) (w 0x20432540d18c46 0x356541876e8103 0xa840ac8f190b79 0xda41b580070432)) (q (w 0x9bc60540dd8af2 0x3ee134887a81d3 0xe6206fc0df1031 0x2d4c3dc415d8cb6) (w 0x203a0bac21517ca 0x3d20dfc521114a 0x11480741df912e 0x28a450582e31a16))) (q (q (w 0x3d1c3b541e98702 0x27c468c41ed83da 0x3f417c8d068437 0x1a9c447421d8d4e) (w 0x8866f887f6843f 0x74a11cc30714a9 0xd9c27d838106ea 0x19720e9c26104ce)) (q (w 0x8ee2e886a7172a 0x111c0ac83631c0d 0x46431d866f0f46 0x159c1dc867a847f) (w 0x1bf400342518b1a 0x1144f086f484ef 0x268421384eb09e2 0xe0423584bf096a)))) (q (q (q (w 0x6ec2b687ba854b 0xdac32e42dd836a 0xb9e353863d06d2 0xb0a190c2710c1d) (w 0x356c12742c38d4e 0x1494290843100aa 0x254c247435d8702 0x1f6c442436397fe)) (q (w 0xd9e43e884906cb 0x3d402f8dc10e85 0x1404477438380fa 0x1aac2f984eb0902) (w 0x5a4257839d074a 0x11ac5fb902d041a 0xe0444288650f76 0xe3e1c08a94870b))) (q (q (w 0x12c43ba81af0a75 0xe3c25784a7020a 0x1eec27984fd0a02 0x1e5c0b4820d10ca) (w 0x2b2c63c4393948e 0x20541eb8de51cb2 0x2b3477484eb0286 0x11ac52387970726)) (q (w 0xe142038885003a 0xe4e2038c00870b 0x28a403e814302e9 0x83c2f543b19416) (w 0x1f5c1bd43c386d6 0x382c71a43c7905e 0x1e94141822503ea 0x6241998335078e))))))) (q (q (q (q (q (q (w 0x1e6c40c886d0f86 0xe04417833b0fae 0xfae1c38ad8878f 0xf1a204c63701e9) (w 0x2ac09c43c79766 0x4e635384108157 0x91a205c4e31449 0xd2409b42478852)) (q (w 0x1024207c19d026f 0x21fa204c005105e 0x16141cd8565084a 0x21434089e703ae) (w 0x3c44884b1061a 0x395c0cd8757108e 0x632042c4091032 0x44c4268087212a))) (q (q (w 0x2143bc87150eae 0x2142208800810b 0x1b346108398810b 0xc8c06d83cf14e2) (w 0x14c206dc0e5212a 0x6440028159026e 0x2004417877901ea 0x4de04281af0882)) (q (w 0x20641e7c7211a1d 0x11044008307026e 0x6440d78779105e 0xe3c1c84085810a) (w 0x13cc27e85010a76 0x27dc1e08e2e826f 0x107c5fe85430026 0x3ba42778c291dfa)))) (q (q (q (w 0x22435c8719026e 0x22ec0c789fd0322 0x21b43e18819123a 0x38621c8c3810226) (w 0x5641c38063179e 0x2400288010722 0x224c00e808d017a 0x125c29d4387810a)) (q (w 0x3dbc06d88d30926 0x1de408b899b1c86 0x1a9c0048191033a 0x20bc1518085003a) (w 0x18f440c40db870e 0x20bc002834906a2 0x206448e82c28813 0x36c20487e7105e))) (q (q (w 0x2160428893070e 0x1c543ab8cf51099 0x206448e84010ef2 0x206448e83510586) (w 0x36e44987e7105e 0x6743bc87152129 0x1e521c3c82f01b6 0x4d2204c53b1842)) (q (w 0x3c1445f836d047a 0x102429386cd16e6 0xe1c353801d1336 0x1de407281170156) (w 0x36c0c89095033a 0x273206dc005105e 0x11ac06d88010962 0x3bc448436d810a))))) (q (q (q (q (w 0x1f5429e84070272 0xdb429d87951f5a 0x24046801d00b6 0x1c5444981af010a) (w 0x10460ba80f4870f 0x104e426805b200a 0x10961c3808502b2 0x44c1c390951149)) (q (w 0x109440c80db1002 0x20640a18412870f 0x200408988a50312 0x1de43ab819b01b6) (w 0x101a0cdc085070e 0xefc3ea88910272 0x14ec44987951f5a 0x3c426801d00b6))) (q (q (w 0x2004042800906da 0x66c1c3877901b6 0xb7c2078a5c8013 0x24740c44085860e) (w 0x66c0ac80848337 0x240c88779105e 0x36c40083870226 0x246e881888013)) (q (w 0x21419d882e810b 0xf1a042c1130012 0x21440087e7017a 0xe244d140858012) (w 0x1f0c44888930086 0x1ec417879b10da 0x1b841c08009010a 0x2140048065010a)))) (q (q (q (w 0x15403f844c8013 0x93c37b8d5b0e0e 0x1ef2021c38109ea 0xe0435b40858702) (w 0xdb61c086b881b7 0x1bea1c3c38111dd 0xe0435543898702 0xf1e1c086ae877f)) (q (w 0x22aa207c3810e5d 0xe045a444138702 0x110e1c08b2c884b 0x29ba229c38113a5) (w 0xe0467244558702 0x11d61c08d2088af 0x356a23cc3811a4d 0xe040a5448d8702))) (q (q (w 0x125e1c08aba8297 0x552148c3810521 0xe047bd41558702 0x13d61c08dda894f) (w 0x2fa27dc3811271 0xe046db40bf8702 0x14861c08dde8a27 0x1b022b2c3811be9)) (q (w 0xe0481c456d8702 0x15e61c086188ae3 0x53a2c6c38114d1 0xe042f9414f8702) (w 0x17061c085f68b27 0x2c22000c3810001 0xe0412f45df8702 0x17861c08dea84bf)))))) (q (q (q (q (q (w 0x272127c381049d 0xe041db409d8702 0xede5de80f48703 0x3d206ec0dd0cb1) (w 0x58416f45318a62 0xd2456a41618cfe 0xad414884f08be7 0xb7c0b0867f08c6)) (q (w 0x29e0e780a68bef 0x217a1fcc3f90945 0x73c1e1441b8836 0x128e2df85488787) (w 0x122a23bc66708ed 0x6522dfc66d03ce 0x1fc230cc74d1f22 0x188e1be880912be))) (q (q (w 0x20b440b901b1115 0x2232315c88d0ffe 0x18b63e7887909ea 0xe1a31bce531125) (w 0x8ac229463b877e 0x8ae1ef8c9d0b6a 0x112418e89d916cd 0x19a407a444988e6)) (q (w 0x374150821905ee 0x152411f863c8c8b 0x15bc3e8820f046e 0x374322831f0636) (w 0x8640ce807b0efe 0xdea06ec8350542 0x3f444b420f8692 0xa8441a81e311d6)))) (q (q (q (w 0x151c17e80f50a92 0x50c1474237903e 0x8541a08b151102 0x8dc40f82a101ea) (w 0x19a441e8658842b 0xa8410c82f701fa 0x50c200423781ea 0x1f443bf82070cb2)) (q (w 0x8dc10a831d063e 0x3d210ac0f50652 0x37410a42138426 0x214c77588c281bb) (w 0x68404c80dd103e 0x8564038099906a 0x1dfc2e4902b1cd1 0x31fc2b388e10a7a))) (q (q (w 0x183c30883ed0b0a 0x9cc2208d351432 0x39543ae845d01ea 0x20d406e82d5042a) (w 0x31fc2b54215910a 0x31ac30881d70b0a 0x2643ae845d04e6 0x3d410a888501ba)) (q (w 0x1d14253875a8133 0x3534670873d0e9e 0x206484a88c281bb 0x13cc7f9802501ba) (w 0x30b42d5853b076a 0x161403e801d011a 0xc9c0d7802d0b02 0x19466882fb0582))))) (q (q (q (q (w 0x14014802b0916 0x9c463540dd8d4e 0x6bc06e80bb012a 0xb04011801d064e) (w 0x122c0328cd105f6 0x1a9c00280290056 0x37604b88188177 0x9464e81fd15f9)) (q (w 0x6440d880950282 0x167c04687950a76 0x2ec2cd868b063e 0x7429e85490b02) (w 0x19466882fd005a 0x14014802b0916 0x230c68240bb8d4e 0x1f404a81ed112e))) (q (q (w 0x6c47d38e4e8283 0x504810421580e2 0x50600e821503da 0x3741a880fb0e89) (w 0x1d1206ec37b1c82 0x425421d875d027a 0x234c22f423781ba 0x3e9c6c3817b0932)) (q (w 0x8dc5d2423f80e2 0x306c08f808d2112 0x6bc18f823f012a 0x7405d85830282) (w 0x8c016807d1bde 0xbec160827d05fa 0xac245806519a2 0x2ee35380050052)))) (q (q (q (w 0x425457d80fb0ea5 0x35fa06ec0dd046e 0x4d47d3817b1f5a 0x6bc00e800300e2) (w 0x12f406e808c8283 0xc9c0a08095812a 0xbf4011807d1bde 0x334417d82c104fa)) (q (w 0x2ec3d8801300ca 0x14014802b0916 0x85404a40dd8d4e 0x4c3d880dd063e) (w 0x1f46f7801d0176 0xb0413e82fd0046 0x122c0328cd105f6 0x1a9c00280290056))) (q (q (w 0xbec24582c10cba 0x14015802919a2 0x4f43bf402b8d4e 0x396c2618c3b012b) (w 0xdfa05dd0a31a32 0x2ee05280bb2136 0x41ea059c0ab0165 0x6cc05c800704de)) (q (w 0x2e600e80390636 0x6742c38d330efd 0xdfc1bc90a31a32 0x3fe441940dda136) (w 0x29406e882b0ed6 0x20bc30e8746814b 0x2f1c4b341419056 0x1d1409e88d104fa))))))))) (q (q (q (q (q (q (q (q (w 0x50482f80fb048a 0x1a9c17e80a50172 0x3d2052c08d0056 0x67445240b9916e) (w 0x2ec68b8095020a 0x25ac13e802b0172 0x7f47e040b9814a 0x244c0a981d7066e)) (q (w 0x2024415882f1066 0x25ac13e80b917b2 0x296046802b014a 0x4c82c40b9804a) (w 0xac00280030b7e 0x3a2412d40bb83ce 0x4643bf80f506a2 0x79c01588e10176))) (q (q (w 0x2e605c80a502a6 0x251c29e80ef0025 0x207c40e80f50cea 0x79c01580030172) (w 0x9f409e40a5814a 0x40844cb82448173 0x9743fd902b03da 0x78412d825916d6)) (q (w 0x294015800301ea 0x1d1401c80b2814b 0x6440cb81a10f12 0xd7c18a86b28167) (w 0x2ee598837d06fe 0x4402a83bf2136 0x1da408c80b28367 0x207410681b3033a)))) (q (q (q (w 0x1eac40f8809101a 0xac00e80a51022 0x1940d7813e814b 0xbe445b878d1306) (w 0x411c08c84db12d6 0x1a9c002831f2102 0x95c3dc40b3814a 0x7845f1874b05f6)) (q (w 0xac07a86a70006 0x305c1cb90148367 0x25ac29382c500a6 0x1f2418e8f5d1e9a) (w 0x37bc35380051b12 0x97400380b3014a 0xac0018be3181e 0x6cc07a802f01fa))) (q (q (w 0xe3c28084ea8057 0x3d041e48bd2805f 0x35fa018c1e70062 0xd141e481431536) (w 0x1dcc3fd823d1a76 0xc417d82930d36 0xac35380f508ce 0x29ec29d403183ce)) (q (w 0xc74191866b153a 0x1dcc12e8d890f92 0x9400e86a7181e 0x111c00986dd0542) (w 0xac0f3857d05fa 0x3ac2018c0f50062 0xbec5d2827d0876 0x96c79a80e900fa))))) (q (q (q (q (w 0x3714103808d01be 0x3d40f083290d4e 0xc401585490f46 0x3f434d82fa814b) (w 0x784353808d1b16 0x15243d1836701ea 0x2ce01580a50062 0x20f2074c09116d5)) (q (w 0xbec1a181ed01fa 0x1ee434d8d892056 0x78407486a70006 0x1b1c149884e8367) (w 0x2cc0d9802905f6 0xac35380a504ee 0x29607a81e10062 0x2ffc45a84070db9))) (q (q (w 0xc407a81e1014a 0x2ffa015c0030056 0xc6015800318da 0x29600285bf0025) (w 0x7b4724851102f9 0x2ce164831b0596 0x203440a861d01bd 0x2f148108e411412)) (q (w 0x7b46fd81948367 0x9f40d981e78322 0x142457180b305e6 0x244011807d000e) (w 0x7f433384071bde 0x29400186650416 0x1401481e10916 0x34146c540b38062)))) (q (q (q (w 0x42a452a880d102a 0xbcc13e8a088367 0x8560d982fd1a2e 0x390410a87f31c91) (w 0x1c0f386672042 0x19940fe820b0166 0xac00280030916 0x244011807d03c2)) (q (w 0x11040148031014a 0x190465e40078056 0x3744158833106a 0xe44c540238c06) (w 0xe341d78035015a 0x1ee44b8802b0a12 0x29412c800317c6 0x1c45a854b0cce))) (q (q (w 0x862014c1e105f2 0xc7416082fb0046 0x29401482fd0636 0x22d40018be30f72) (w 0x3f42001c1e1000e 0xf1401a40238c0e 0xa629c84e107a2 0x7f481082152151)) (q (w 0xa40c880e904b6 0x9642df84070046 0x14220848b0cce 0x7840038003116a) (w 0xdf481040238056 0x8c3f98195072e 0x22d412c80e904ba 0xac00381e10006)))))) (q (q (q (q (q (w 0x12c400787468007 0x27144f889db0f16 0x202441180251056 0xc4c0a740238056) (w 0x1dfc43c87cf0312 0x345a014c997069a 0xdf41bf802915ba 0x97401580110046)) (q (w 0xc08c80fd04b2 0x8e0f08007116a 0x1da43bf8351147d 0x27544194029833a) (w 0xa40128eb70ed6 0x6440f68193108e 0x96c0fe802b0046 0x22d4001811901fa))) (q (q (w 0x3d4001c1e1000e 0x289431f816c800f 0xf8c51d4023915a 0xc624686b28053) (w 0x67442e87150ef1 0x20bc19d9095034a 0xccc16c8188806b 0x24648e8a288073)) (q (w 0x1aca052c0470db5 0x69440440ad877e 0x3760d288348167 0x27da08cccab204d) (w 0x2b320b6c3a30976 0x173466a41e189e6 0x12e425989a083cf 0x1b5c235820d0f8a)))) (q (q (q (w 0xe8c21342158746 0x8fe7dc8800846f 0x93a04fc09f1719 0x21e402a89df091a) (w 0xd0a127c4f90f9e 0x9de707878f1e3e 0xf9a147c71d0cf9 0x272c276804908e2)) (q (w 0xb263d988532046 0xefa165c143179d 0x22c00042d9829a 0xbe602a818d114a) (w 0x207217dc08b0c2d 0xc9e0a181531596 0x109a17dc2fb0315 0x20ca19dc08b074e))) (q (q (w 0x54c404438d8922 0x62c02182fa874f 0x13e449d40438312 0x73404781bc85f7) (w 0x13141c341ad835a 0x6f602a848d06ba 0x10ac21884370085 0xa6c14e83228087)) (q (w 0xb3416083228537 0x253428182b28583 0x3843d042b38ce2 0xebe34c80f481c3) (w 0x96a059c0b3101d 0x218a12cc2590ff6 0x65c3c440dd81ba 0x257c1b98ce6878b))))) (q (q (q (q (w 0xf8e0d0875487a3 0x20921f3c19701c1 0x190417d86a106a2 0xfb635d838885f7) (w 0x2c0a223ceaf01e9 0x19f2233c317004a 0x123c07a448b9dce 0x12660d0809a891f)) (q (w 0x2cd42188483081d 0x2774377861b14ee 0x37741a884f90b46 0x81606d8204881f) (w 0x129e4528f670379 0x1a02221c08b0885 0x622259c5251372 0x6c61c44e1829a))) (q (q (w 0x1342dd45038032 0x9d432e404b8096 0x1b474042758d4e 0x1e0c7318bce80db) (w 0x2f9407a452599da 0xc7460c86908a8f 0x192c07a454b8d4e 0x50c03e85468adf)) (q (w 0x35606a8a0b0afb 0x15f60c4857d0319 0x130c20083271645 0xb0e1a882c28b03) (w 0x16ae3b5858382a6 0x16068548c3b0b02 0x30f45818d0719cd 0x3ffa2c0cc3b0b02)))) (q (q (q (w 0x1f2c193814d05f2 0x1004082889910a2 0xc9e16a82ad0986 0x366c17c81110001) (w 0x190410680550003 0x1d843be877f0eda 0xca415682d5064e 0xda41c642f98b02)) (q (w 0x36ac1a1837f0692 0x2c0c16f82e104fa 0x6340c481431a0e 0x160417c8c3d1a0e) (w 0x341c161876a85f3 0x27ac193c8a502a6 0xf6a1c6cc3b2152 0x10040c681430706))) (q (q (w 0x21c1c4c3020a 0x190410680551662 0x1df43bf876d0ed6 0xbe416a83830ec2) (w 0x13aa000c38d0652 0x107c0d882f9826e 0x1f2c78583db041a 0x2c9a2c0c89910a2)) (q (w 0x10940778d8b0fb6 0x130c3b0877f0eda 0x11424f801b0b02 0x341c0c681891e9e) (w 0x743a48001187a 0xd7c35040018a2a 0xefc1c386b30bb6 0x78c0d982dd0626))))))) (q (q (q (q (q (q (w 0xe9c022808b01ea 0x1d24200818d1c4a 0x46c2a580bd2152 0x18fc21e82f701fa) (w 0xab418e8f5d0d22 0x425886a7039e 0x12dc26085150056 0xdbc7458ffc817b)) (q (w 0x22943ed8745102e 0x3d40c6808700fa 0x42a420081051c4a 0x15f4076411b817a) (w 0x33ec0368bce8367 0x100408281430366 0x405e811b0056 0x1b429240bd8a2a))) (q (q (w 0x1d7c2d587690a96 0x2f43bf846b148e 0x428a84b10056 0x1eac4d0802e817b) (w 0x11ac72b820d095e 0x6340458401008a 0x10047a98e2503f6 0x145468390a90e92)) (q (w 0xbe05e84b70982 0x1a9c49a87850d21 0x33ec13e8bce8237 0x11ac0d987f501a2) (w 0x10040a1811b0d4e 0x341c00084b1005e 0x5d43bb4001817a 0x1da403e814301ea)))) (q (q (q (w 0x22ec0c681890fb6 0x43bf876d0ece 0x152a000c0bd1a0e 0xe94217402f8962) (w 0x1f2c7a7846b041a 0x130c25b812510a2 0xd2483c8c3a817b 0x25342358ee90c82)) (q (w 0x13cc05e877d0efe 0x12c400e81910a76 0x2f600085150e92 0x34627983a71599) (w 0x2f0c03682cb1599 0x14ec279802b005e 0x4258801d0322 0x2b32017c0bd0a2a))) (q (q (w 0x14a468a41758286 0x5d435383470686 0xbc09982df04fa 0x14ec279819d01a2) (w 0x12c428a801d0322 0x40948125017a 0x1e5409c8392805f 0x1d7c3b4877707ae)) (q (w 0x291c77487db09d6 0xbc3bf876d08d6 0x64429d84f3017a 0x12c428a801d0002) (w 0x3c6456583828003 0xbe01587a300ca 0x7f41c385d319a9 0xec402f83bf1116))))) (q (q (q (q (w 0x54407a83db0116 0x624270818d0286 0x4141c6802f187a 0x226443a88510f96) (w 0x145426184c1096e 0x38ac3a2402f8002 0x63407a807d010e 0x1974015852b114a)) (q (w 0x435384b108e6 0x6c407c405f8a2a 0x74258805f0a76 0x3a7c000851500ca) (w 0x205a02fc02f020a 0x2f640f8819009e 0x346258852b114a 0x22943f78ad31ea5))) (q (q (w 0xfe400980d10a76 0x2062068c01d0962 0x75c2108b6b0aca 0x1d140f489a106da) (w 0x1f4043808b0746 0x20543f7815101ea 0x13840c687ab1022 0x3a7c06888a50312)) (q (w 0x12dc260810500be 0x17e01785150002 0x19432e8f19179d 0xac23982a10f46) (w 0x50c08d40d18d4e 0x1a9c2be81890cba 0x13da09cc10501f3 0x4e402f417584fa)))) (q (q (q (w 0xbe00084b1005e 0x401582e700c9 0x1daa02fc515071a 0x7a40eb8b03112e) (w 0x341c505808b01ea 0xe34194805f187a 0x17e017876d0002 0xbc3bf83270ed1)) (q (w 0x34468380f8805f 0x1454258805f005e 0x130c38f402f8002 0x184745405f805e) (w 0x20bc027882d031e 0x2f0c41a850f08b6 0x19476581ed074e 0x740c8853b08e6))) (q (q (w 0x428a81250962 0x186017819d00be 0x3ba443489fd17f9 0xe4477f8153142a) (w 0xfe4670853d017a 0x14ec27980130066 0x159a07cc20d003a 0x5d44d080270aa6)) (q (w 0x285477489fd093e 0x14ec27980f902a6 0xa140dc84b1003a 0x4cc16f88091d96) (w 0x4940c8819d00c2 0xbc25b84c10252 0x9e02f80010a2a 0x14ec032826d0f29)))))) (q (q (q (q (q (w 0x34400e802f0322 0x1454000805f004e 0x12ba030c6a70962 0x20ac75b856702ea) (w 0x75c5a180610b0a 0x1a9c0ce82df05c2 0x3440998129024a 0x1454000805f004e)) (q (w 0x27f2013c02f0962 0x28547748bfd0942 0x3a141c5405f82a6 0x18f478c854d0d9e) (w 0x401587a300ca 0x1df425f805f1876 0x9c3b887610eda 0x740c8853b09e6))) (q (q (w 0x18601784b10a2a 0x1de43af8c230f29 0x39f429e8eff152e 0x14ec00080130066) (w 0x1dfc258801d0322 0x1454013802f0eda 0x3d462d8660824b 0x105413e85490646)) (q (w 0x194581850f05be 0x17c61d80010d4e 0x13cc3b88761097e 0x12c400e81910a76) (w 0xe8c2578463187a 0x1df43b681251ce2 0x9c0308d07005e 0xed43ca40618a2a)))) (q (q (q (w 0x1a9c32a805f0ebe 0x64429d84f30002 0x1dc4258801d005e 0x9c3b6877f0ec2) (w 0x3bfc3bc41258a2a 0xfe43bb81298a7a 0x64429d80130066 0x1dfc258801d005e)) (q (w 0x9c00080610eda 0x9bc0f641758a2a 0x3d432e80cd1776 0xe8c25784630b22) (w 0x34468381750eea 0x1db403081250ed2 0x1454000802f004e 0x2fa000c6a70962))) (q (q (w 0x45334027808a 0x1bc407a402f820a 0x2fe18b816680c3 0x552068cb0f01e9) (w 0x121425584ed020e 0xaf41a8865108ca 0x41c05f880e820f 0xaf435d81c90e62)) (q (w 0xdfc1bd81f9045a 0xbc00086810cfe 0x218418b88550f6e 0x2fe777819f104a) (w 0x3d2083c3b101e9 0x1a240b041259e46 0xc3408481558d4e 0x40cf88610fee))))) (q (q (q (q (w 0x55205fc0bf005e 0xdac3254175861a 0x324444140818102 0x27c43fe41b390a2) (w 0x385c04641fb8fea 0x2a6485484ad14aa 0x9b618b801d0002 0xac136820f0cbd)) (q (w 0x4c81b831700ca 0x4c00081fb0002 0xbc00981b3020a 0x6ca0fdc001017e) (w 0x424017801302ea 0x42605f800103f6 0x5d6765821b206d 0xbc00981fb820a))) (q (q (w 0x42600080bf0212 0x222c44c87db10a1 0x9740f18c12841f 0x86e1a8837d01ea) (w 0x226410d82e71039 0x59c40e421b900a 0xac10d82fd14aa 0x1a44198899100a)) (q (w 0x9f4453881c82cf 0x59c4a482df0472 0x226401788330e3e 0x2fc08481050366) (w 0x119c81b41678002 0xe2c36241b3862e 0xafc243846301c6 0x4ac25684ab002a)))) (q (q (q (w 0x1384022863f025a 0x6240c6867f114a 0x30a00ac06902ca 0x59c0d9801502aa) (w 0x2fc01780690002 0x119c0b340158212 0x1a6000801502ea 0x1614256839b1dc5)) (q (w 0x55409940bf8d02 0x540ba8069017e 0x560008167005e 0x29541a4863d1a09) (w 0x52034cd0706f6 0x88c72f4015820a 0x2fe3b087710d66 0xefc0208fed0ec5))) (q (q (w 0x87417b82a3017e 0x1a9c17e83150622 0x341c07e877d0ec2 0x10600a8111021a) (w 0x1dbc15589dd0efd 0x5405fc76b0002 0x1dd4533801281c7 0xbf433f410993e2)) (q (w 0x1b5c320877507ca 0x543bf877d0002 0x10602080688257 0x2ff41b68c750741) (w 0x8dc57d83e100d3 0x1dd45128041030a 0xac095801300ca 0x3f4683810d0222)))))))) (q (q (q (q (q (q (w 0x38c3bf876d0212 0x16b43b087710002 0x2a7a020c0150ed6 0x1f6c3b640e38702) (w 0x1dfc00a80410eee 0x12c0c54109802a 0x1dfc00089dc8257 0x754115412d802a)) (q (w 0x15406389f1114a 0x1b3a0b3c3df1642 0xac2d587691e2a 0x3d40b380fd1a0e) (w 0xdb405d871904ba 0x31c02a8b21077e 0x1dbc032876d07be 0x1d843b88001025a))) (q (q (w 0x4243b587770efa 0x4b602080150efe 0xe2c19180b90ed1 0x25843bc40b98d4e) (w 0xdcc2c28b470d42 0x1dac000867f0cf6 0x4b4060801d0efe 0x10400a877d0eee)) (q (w 0x1d9c58182de8183 0x118c19180b904fa 0x1dac00086a70956 0x18fc00a877f0212) (w 0x12a427840b98182 0xf7c05c8181030a 0x1043bb812d1d96 0x1a9c2244015802a)))) (q (q (q (w 0x2aca05cc0150083 0x1d6414e85b104ae 0x192060c6a708ee 0x13940df41098186) (w 0x2f3a096c1890956 0x6240a1812d0542 0x435380b90cba 0x3f5c0d88e2a8173)) (q (w 0x1f4043807501ea 0x40c4818d1c4a 0x1a9c020865d0056 0x19401582e7002a) (w 0x10601781050172 0x24d424484df0d1d 0x164420081430236 0x41400086a7025a))) (q (q (w 0xb7a03ac015053a 0x22c43983070522 0x63474f83a7008a 0x2e608481050312) (w 0x149c29780eb16cd 0x19405c81390b22 0xbc00a82ad00ea 0x3543fb40758082)) (q (w 0x19740968041033e 0xbc08286a700ea 0x9c1d340d58002 0x6340e381c50602) (w 0x41400080b90312 0xbc02080d50212 0x2b0c03b855a804f 0x334293852f09a2))))) (q (q (q (q (w 0x35403280270272 0x5435380750cba 0x75c1704027805e 0x6c2b64041912e) (w 0x166c1cf84a480eb 0x8746c28b2a8173 0xc7400089f101fa 0x149c77240d5802a)) (q (w 0xa6c1918691058a 0x118c2c882c10cf2 0x30414e8d070956 0x5400086a7015e) (w 0x67401240c19dde 0x134405389c881d7 0x29e038853b09ae 0x149c3ca80eb00ad))) (q (q (w 0x7b400e80c1014e 0x6443538eef0326 0xbe00a802f004e 0xbc013800103f5) (w 0x23aa017c0bf004f 0x16ac3b480f500da 0x299c07e8d070056 0x1b5c3ba877f002a)) (q (w 0x9c01780010eda 0x2a7c27e8af080af 0x4440c0823309e2 0x11ac5338057021a) (w 0x1dfc3b087710002 0x1de202bc0270eda 0x75477f85b502ae 0x154590836d0e32)))) (q (q (q (w 0x1d8400a8001018e 0xf7c2b0877f003a 0x1db402b80130eee 0xca036c027005e) (w 0x30405386bd0252 0x1ddc036819103da 0x1db43bf801d0026 0xbc013805700ca)) (q (w 0x13cc2d4406d802a 0x7b413e80a7017f 0x16ac1a880950322 0xb9c676876902a6) (w 0x27c4683802b01aa 0x19403687750746 0x4353876b00ae 0x1db43bf801d002a))) (q (q (w 0x1162000c027005e 0x241c5468b8d022e 0x63444b807d05fa 0x560f180010d4e) (w 0x10d4013c2fd18a5 0x5407e8b8d013e 0x1ee200ac0f5004a 0x19a017c11b17ca)) (q (w 0x19e673805786e2 0x265a036cda110d5 0x564031409580ce 0x4815869880c7) (w 0x1fd40e8884c814f 0x28343a940c190a2 0x57467d40d58ffa 0x346c26a869120fe)))))) (q (q (q (q (w 0x144a075c0010d4e 0x3262033c11300ce 0x38a08dc0012056 0x4a625d89dd0f9e) (w 0x203a096c4bb13b9 0x36147ae4139849a 0x418f86a70d26 0x2bec4dc856a82af)) (q (w 0x16144ad415d8746 0xe8c0ae856b00fa 0x1f4017415d84e2 0xbe0c4818d0286) (w 0x41da0b3c27102e5 0x25c06f4173847e 0x172410b811a812f 0x4441eb8157054a))) (q (q (w 0x1b5c6c587c50962 0xe8c4948c1508d6 0x254c58a411b81da 0x46a0abcbff0d36) (w 0x30543a4838505ba 0x46e28a8015080e 0x389441182c310a5 0x30540ab811b101a)) (q (w 0x46e07a8015080e 0x3a9c10b902b01d9 0x3b604680010c62 0x54203811b01ea) (w 0x357c33d411b8a2a 0x195c4288795035e 0x55e00e80011e1a 0x64e623846b0f89)))) (q (q (q (w 0x67e3ed8583102d 0x64c0cf83a70e55 0x67e08d83670746 0x81c1388d5502b9) (w 0x362c07e819f0e36 0x5408d83670002 0x18fc823865682bb 0x212c235853f0c3e)) (q (w 0x57407a41b38002 0x145400a83670366 0x3f46c5415d8236 0x23400a819e837f) (w 0x3c520cfc15d0a2a 0x1d543cc806d04de 0xac23581ab148e 0x1c6a036c08d00b6))) (q (q (w 0x1874000806d037e 0xd9c1d1819300b6 0x46c00a815d011a 0x5607a819f0a2a) (w 0x1d141398a1f1a85 0xe9c72a807d012a 0x6347a989db1be6 0x1d2400e80010312)) (q (w 0x165202dc0150a2a 0x16c08980c31be6 0x201202dc0150a2a 0x2e429e880701de) (w 0x2bc02d83630762 0x3d42d68015097a 0xdb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1826968),(1,1058469619772547207),(3,129207717257351),(4,131956496031856),(5,810745251450986635),(6,12081004691),(7,1013431976445845649),(9,129208120254578),(10,122607828361248),(14,15101321425),(15,1013409982253522998),(17,609134808101840860123291648079),(18,15503646784),(19,101716704370720),(20,481939041500487691),(21,123710024900743),(23,75263860491747876179017750),(24,247604632505755320172889169930),(25,8523413699279623790706),(26,131956294418465),(27,294038529024806127799149902587692237193230),(28,2213875032562933694490),(30,8302025743846790660240),(31,127005405356167),(32,6456653190564138975254),(33,2332724721747239028818221570719770),(37,58830448975883),(39,4564094347367044905296932207681615),(41,66497856892333821558685842),(42,5301862411),(43,284758249259498832057036365873),(45,596754503412973796661643567136),(46,127005874872384),(47,30226540092139094302744610),(48,1117021912754765944),(49,102816485187731),(50,123710024679538),(51,2332739577934330968068003052404768),(52,1271286773155658889189731627197092486910656518),(54,72846451641950168452554784),(55,1085496714558021798),(58,23576673073276019672211466),(61,10469916705),(64,8375664078812259500146),(66,1824024376250146892),(70,131956496654414),(72,1080966172666945568),(75,72542301473417835322138656),(76,8892366595149639155826),(77,1116992772810154000),(78,170161290326065377195007249060017912315938),(79,1040432131384664214),(80,277331515939561726011110653986),(81,4612231017211802509372),(82,32040223802813787805122575),(83,8228072112375037526154),(84,8633895950355446489142),(85,68007981018575742337949837),(86,247603725516224686323537100806),(87,127008559759532),(88,1053942376080990262),(89,123157785034785),(90,62871559003796005113151628),(93,960679253881880512021227913248),(94,39881586514535153940689252088105525306),(95,74357092168889734665830426),(96,74962256072970853146959904),(97,123707273224246),(99,4966318099),(102,8302039239802601447538),(104,9150693078025170075783),(106,8486322008210258124832),(109,1823976541990764550),(110,15033401377),(111,1080964527627829306),(112,1117024659453141020),(113,4243201550248153727008),(115,563012080190840849),(116,1085463728604979335),(117,75264524606069072762658894),(118,594282251587826645256298160243),(119,68727597850722),(121,68007981018575742270840969),(122,174),(123,66498779238556251163148428),(124,22747195273323793792205850676215956782344285995030),(125,62126769504273),(131,129205166071840),(132,1013432523919605814),(138,10847144913293225115688),(140,129206173728940),(142,1035927981665681542),(143,9150670557827942441133),(144,119305132736616),(146,842266593169178656),(148,544998783542108192),(149,481939038346002443),(150,68727597703200),(152,1382809556954945009567326466928780366997454882),(153,12214255649),(154,557135888647129120346935074961),(155,306288693402230076750398199150492424224778),(156,1008908583326973984),(158,68723839295538),(160,1080990364070436928),(164,5030616993865876554747850454548614),(165,1751932692922064902),(167,16616668450025910065458444061949239302),(170,67402079069040153991766038),(171,74961702855352853914779726),(175,66497783078335928956305556),(176,609129972398562387859543089174),(177,68727262289997),(179,8892366574258851537069),(180,5503574027),(181,8892371076209278574706),(182,544992186270867511),(183,616568496471582116971853340704),(184,1121520014421336178),(185,72544183289034427643879536),(186,1035911483084775446),(187,1085493966584332461),(202,10470162465),(204,15033663521),(205,1080966172666757142),(211,68727194738717),(212,563012082808250445),(213,4612203994514123972687),(214,4888575752246745695502678029901958),(217,70730462486692305954463822),(222,20106601917391464455243027384373608471),(224,98416089710726),(225,71032915140390865211629706),(228,14905419600110310195234),(229,95117554827398),(230,99515601338502),(232,4464621025926280831008),(233,168798831366707085937167541117200558858274),(236,4612203994514123972650),(238,247604330274300416515931127814),(239,747633276029763606),(240,14832001050),(243,563012083009577002),(244,34456525929048354161082374),(245,100063879888925),(246,10201727009),(248,56631425966121),(251,563009333223759931),(256,9187491977932741435480),(257,1342104577746755594),(258,32038157726939636452900870),(262,647187),(263,136355146301555),(264,544997684231815238),(265,12550758539),(266,34760417793613067293310982),(268,16577388658),(271,1099002568859394162),(272,1008906377995141152),(276,35738087669789),(277,32342381592346035103023110),(281,63228093333537),(282,255045874817302855722714972166),(283,56630151036942),(284,4611978784842451255321),(285,8670987650767372279922),(288,126458870415393),(289,8855473049821910712384),(290,12483428476),(291,63170063802024917978988558),(292,16712130674),(295,36573585130571031933878295),(296,544999333499256905),(297,52896776793889853436854294),(299,100617462112370),(300,98967791911054),(303,20771641853318679663110293528640749585),(309,247607352588871973286095110160),(314,8892335045212833456242),(315,6899884018868037468188),(316,606661047702247088627119480946),(326,11289668611578937106450),(327,20106926473090275236347991073147420706),(328,34456525915544701768908806),(330,53332220174413),(331,102816485367922),(336,102816619585650),(337,100617327632498),(338,2454456318477317125394549623111686),(339,837769598330101906),(340,819754100241612915),(345,5755947167478973341756),(347,66524816007218),(349,544997683829006368),(352,1108000969470681202),(356,284758249148876923753703006214),(363,136354475212893),(364,1751918948556816390),(365,56630352404535),(366,15435685923),(371,8228090130620629434482),(372,1116995523670302840),(373,128653330301021),(375,128653330300961),(376,63228496027733),(380,2509116976351068788735937501522473647884877834),(381,8264704361503472320571),(389,1108019663919792242),(396,614054529363309102598229131288),(400,1085497266528444589),(401,1108019662846050418),(402,1099002567986659442),(407,4612194984015327518779),(413,56630151036935),(425,517946396297633818),(428,12483526720),(430,247617327555184481319606550551),(433,8670987630975827435635),(434,1035891143395295311),(435,128658296430694),(438,1841990940500246534),(450,71032878418065889830944847),(451,1747451636638908488),(452,1837523629186318408),(455,247613398214215838445227622410),(456,39881403930747573818489364917470552082),(458,9150593933404640444472),(459,12483526717),(460,14228750536),(467,12482773019),(469,14462706763836066160646),(470,8560329705973458714759),(471,12081037484),(472,1058448728513765408),(475,102815814008966),(477,1013430876128878737),(479,1751918947952836614),(481,8670811987840976789619),(482,837755296960430113),(483,1769933346462318598),(484,15705333875),(485,134705409581170),(486,135804921208946),(487,2398342472750273396761),(488,34759015656392787813941270),(494,14161166451),(497,1053921484755968033),(499,9150666010240131538977),(501,8670811972445465002098),(502,247613398103517349159771635746),(504,14161600663),(505,58830449418317),(507,13429788193594314154028),(508,9187564043225643221106),(509,8855491064221560995900),(510,2515288693821595278891962281033762),(512,2147696665),(513,1117028512710443123),(514,136905641074802),(515,15436898419),(516,4564077013788643414880456306491537),(517,463921894816079947),(518,126453501706273),(519,37782510887127570012438554),(520,129205166882958),(521,2535600816101810032318700593840162),(522,9150693070327313481842),(525,9187564039927510597789),(530,222653386547206),(540,15503966322),(543,8191178623677325320289),(544,14899667058),(545,15089792469102850433039),(546,544971293066715168),(547,132502560841867),(549,1116994974383554617),(553,2140020494574620327942),(554,299613227610234533879222730786),(555,2535600817008984088943378785697826),(557,1121528812594897041),(559,1099002568859426930),(560,1108019663920070770),(570,14942425704640249831496),(572,15053106169082507141192),(575,112434676557185976996626482),(581,37783396497502682965573688),(582,1751930493898776586),(583,842273196212314227),(584,702628070041321532),(585,136355885293748),(586,9150666053121085014076),(587,2535588436399407120580972234022984),(588,9150404794861318774817),(589,33853944816855327812714540),(593,72846267156486791007436975),(594,1121528813870399603),(595,2454419179369075232862613281194016),(601,72844274430684240670031904),(606,132506923163821),(613,1108009767241400434),(622,1121523314298642585),(627,10469621793),(634,17780452833154253255857309269333590034),(637,136123747942639491146247041674997001175046),(639,1085496168560591049),(641,517972787932028935),(644,1080993118353457324),(649,247611886540355916106073128992),(652,72846488553457116522037415),(656,1837523630058840140),(662,75264709150085297980473459),(664,846779544618713202),(672,194620672491619),(673,194621209395299),(674,9150693070325501280370),(675,102815948292238),(676,15705358563),(679,74962477695182193261347014),(684,132506252378321),(686,123709622419609),(687,8302034751047790559389),(689,12081062060),(690,15053052125886106181711),(695,103366643630194),(696,123315045737123898165157920),(697,9113741038131101425834),(698,123709286916241),(700,170161124172583240076370522944585802842146),(703,15503515783),(705,8228072084330108117024),(710,170161290386944797283166628070484345298978),(712,1121511768487010418),(713,170160293181962032263581980713076035567622),(715,297137347494716228791800496162),(716,108807751488354105707266086),(721,68725986951200),(722,136355549880550),(723,9187586568372216447160),(727,277328793864097631546246447120),(729,4612167954169078308890),(734,1108009765093654642),(736,20771641885508748052226288127494602784),(737,563013179299782682),(738,75264709150085297980465267),(744,1017936123883069554),(750,13429734148749316948012),(751,14351832620417891352593),(752,2535548817784198423395765091368994),(756,9187564032779745624237),(757,6936818044912748806259),(758,130307833176236),(759,131957301805228),(761,960698596842568313522247450656),(763,334857955936052289531010676468022771793926),(764,8892344075504718643412),(767,68312536884846371527663730),(778,1121515066619011186),(780,132506050494497),(781,4612203982966097403930),(782,62129319829521),(785,56221765744870032618553370),(787,1085496716772614289),(788,8855473049823051710520),(789,9150639005139538362400),(790,4746390874520297897741140134936594),(791,9150602976892342558834),(793,74960300722629581623836786),(794,1108009763550158962),(795,8854995655066598891552),(796,74357276830019895254466674),(797,247613398103517339262421909510),(807,1108009767442727026),(809,10884029392041627942946),(811,136347294523470),(812,842273747041992818),(814,135252011221106),(816,136355885252788),(817,9150684067525970772082),(825,37783101264017565820608544),(828,1004418178309595250),(844,98967859093676),(845,102816619585708),(854,563016481592983602),(856,8634112118189757825074),(857,14315123789751604543522),(858,2312442301262406305528384630046738),(861,15089887040847405711394),(863,12550774955),(867,9150670556728430821548),(868,277331515939561726010775109666),(869,14794739135668052885538),(872,6899902032168378056819),(873,35738087735325),(875,63228831531087),(876,30225285546889652440727562),(879,3350827),(880,16711925874),(881,131957167767739),(882,3186995),(885,3350835),(886,136349911810081),(887,68727262158908),(889,126455918198886),(892,544997684231815247),(897,508966138433773641),(900,3285329),(903,4464404830052208001039),(904,3285347),(905,9187491980683265704093),(906,1013431972486389905),(910,277330306866150144393750085666),(911,136349643374625),(914,136354475212833),(917,128650578493466),(921,1116972981198831736),(922,1053922586415644778),(925,63779392569394),(927,58830784954447),(929,12081004715),(932,942181),(934,15033565217),(936,74961592165871318744317985),(946,1058442131310518414),(957,74961887160650264221007992),(961,102816418078859),(968,15704121379),(970,123709890822301),(974,4612203991214984937551),(977,124257364795506),(980,792729753295634571),(986,80273610948686),(988,98967791960206),(994,45085278945350),(995,8228072115122340020338),(998,123616834470152191827386402),(1000,12081004668),(1001,851283145722814621),(1004,544992186337779753),(1005,68727195131983),(1006,1035891143394983978),(1007,8892344075503913009312),(1008,136351656296505),(1009,563008782595235866),(1010,134698563764284),(1011,131953946189936),(1012,114905475416096),(1013,36271648783040158756298792),(1014,1053942375611023402),(1017,1085491220153868441),(1025,517973337956999210),(1029,8634112117639532363818),(1033,9187491980682728808593),(1037,4464630041924447559718),(1040,70730646769448624687939643),(1048,8855446063957603205152),(1052,9187586561774139834552),(1053,1121520016837492759),(1055,14563565590),(1056,594266229594006014790428229686),(1059,9187491980680044454033),(1063,1085466478256726191),(1067,74962293209700666021634190),(1075,6899775873648209354785),(1079,9150593966938469621810),(1080,20771621605576233774097302412956287008),(1083,1058448728581857437),(1098,71031328720404924974973062),(1102,6980165667),(1105,9150621011627119288416),(1106,3959685142),(1108,123157785346075),(1110,544999334170386520),(1111,126456320278555),(1112,594245071879327059109264850984),(1115,8228076619822955438215),(1117,3959873568),(1120,74355727132310540476743706),(1121,3959685134),(1123,63225945612343),(1124,9076843046385531347079),(1128,562985691509096496),(1131,1062978716488294539),(1134,725165861937872960),(1140,1040432131049119914),(1141,1040432131183337622),(1142,1117015865104793657),(1150,83568118734874),(1154,1044962120432017583),(1157,562985690770702365),(1161,544997684231585830),(1163,8634112177563386011744),(1166,131953878499355),(1177,130307833036972),(1179,9187586568370404130969),(1181,563016481593196636),(1183,55616491349509745386061958),(1185,1117021357562339383),(1189,9150639002935414358048),(1190,563016481593065532),(1191,36574286196933771584348221),(1193,129207784136843),(1194,129207784038539),(1195,544971292731113504),(1196,170161124192880507379636556270046649131042),(1198,103915594293390),(1199,517946946456313882),(1201,66528306159694),(1204,563012083009683516),(1206,563012083009585200),(1208,131953543487632),(1209,9150670557827942711496),(1213,1053968764360220736),(1216,37783396497502685851615297),(1227,562985691509030944),(1229,1107986125795041427),(1230,563016481593032760),(1231,4612194984016132972623),(1236,1058448721131798560),(1238,414375701240823823),(1240,30226207992195121533763590),(1241,68725986992208),(1250,32437740740630),(1253,68725986902042),(1254,5906251831),(1261,43432856961041),(1262,68725987016736),(1263,544988886527975456),(1264,51132592922694),(1269,3959685145),(1272,56630755057686),(1275,5906153527),(1276,9596829722),(1278,43432454307847),(1281,56220806559247735596744762),(1283,1765467132310904838),(1284,562985691509047338),(1285,3691249678),(1287,770184260119650330),(1290,6174621755),(1294,37783396483986388673036367),(1298,56630755082319),(1300,3691249690),(1306,3758546994),(1307,1108013067185963208),(1311,4027015210),(1315,8389279773),(1319,1085496168560664777),(1321,247613398214211335395356106770),(1322,562985691509096480),(1323,43432856993809),(1327,131957033582792),(1329,58830046773327),(1330,1053965464550211610),(1331,7718240278),(1337,7718125594),(1339,37783396411922745173442592),(1340,136347495702621),(1342,614088988508747883508341940279),(1343,3691249693),(1349,123617277192009961460531234),(1355,68726658031645),(1359,7718240326),(1360,8892344075504718160017),(1372,130300517449820),(1375,16711999710),(1379,4612208499213262880850),(1382,7718273050),(1386,960679253107081232129213087776),(1388,129205167079578),(1390,16711925943),(1394,1121523865665069209),(1397,15503966391),(1398,74962256289213461228847200),(1400,247613398214211334845600251910),(1405,56630218186766),(1408,563012083009781840),(1409,136351656902713),(1410,58829375660091),(1416,67959316865511071794822338479277752352),(1417,11879686289),(1419,1000293334364091801536485982242),(1421,112434676561689027271131220),(1428,58830449516621),(1432,563016478237302816),(1434,563000535318700064),(1435,136355885252797),(1443,563013732679901244),(1446,4612231016109069262889),(1448,292766414929133593),(1449,102816485294234),(1453,1040428282691068039),(1455,1085463728873414798),(1459,14564352146),(1460,8633913992795529773222),(1468,2147721230),(1476,563013732276854829),(1483,129204025663563),(1484,517946396499173414),(1485,29922832695026112912244742),(1490,1053968762011246606),(1492,1121528814205796553),(1494,15772115115),(1495,508960089509019662),(1506,1116971880143011856),(1509,8892384613396708196527),(1520,14832787602),(1522,842269349196808334),(1523,131947905556497),(1527,58829241442374),(1531,126456051728466),(1532,8634112154473641828406),(1534,30226208005707572233650182),(1537,9113745542284175786150),(1545,8228076619823022727334),(1550,508960090381475872),(1551,544997684567400496),(1553,1085496168560730313),(1556,58830046748698),(1557,136355549880537),(1559,68727597703248),(1562,563012083009732650),(1563,4787193422950786419182440184782988),(1564,517972787932479526),(1568,9150670556728430928048),(1569,8633913992245639692430),(1570,131955691233424),(1571,128651182596171),(1574,96768768655499),(1582,1080963972637270070),(1584,65288783476248604570755208),(1586,74961998034774437586477204),(1588,517972787999858726),(1591,8892393607393635139616),(1593,96768767614991),(1599,15436054599),(1600,277331515939638287204775952418),(1604,1117019159747502185),(1606,8707921672960638042284),(1612,136351522848888),(1613,63229099892762),(1621,15235186860),(1622,9150666051479267631279),(1627,30225396254380090508771338),(1628,9150404784419448447030),(1630,544999334170386488),(1631,500184299868763656465291255862),(1642,59380809195562),(1648,128655343714396),(1649,1040432681274720431),(1655,8486524694388450672815),(1657,128654941454442),(1661,12081004622),(1662,123152483745867),(1665,12483526683),(1667,12215058455),(1669,3758546982),(1673,8892389092256384262289),(1675,9150422813657874776121),(1676,1035911484024561697),(1679,8744693534779314937998),(1686,13623853115),(1690,1058442681200550027),(1691,1058470169058599051),(1692,842269899086766219),(1696,9187586568371209437337),(1711,1013430876397371481),(1718,9150666050929243381857),(1727,129206173704365),(1728,1053942376080785434),(1733,63228831457302),(1735,65288746582760457151651976),(1737,53332220051488),(1738,9150404801458388541468),(1745,9076838540036118274182),(1747,11812520078),(1748,11811479567),(1751,292764215100571665),(1758,8389550109),(1761,68725986779168),(1763,284756435243629658348332335110),(1771,8121000024),(1772,517946396431958042),(1774,53331481591834),(1783,12483518599),(1785,102266795638811),(1799,851283145453584412),(1804,131953476337776),(1806,63228495749175),(1808,1085496168627544240),(1809,128649974784093),(1810,12482887707),(1814,58830382293021),(1818,32437740740622),(1820,74962256289192566078259256),(1824,102262903144462),(1825,8228076619823156764810),(1826,8671005642625423638703),(1829,131957099700302),(1833,508960090113040416),(1834,12483264539),(1835,32439284269081),(1837,544997684231733304),(1846,1080992568462647392),(1847,3959660569),(1849,4612231016111888195632),(1856,842273747645841542),(1857,544999334170386529),(1862,837755300919640078),(1863,35738087784477),(1866,30790016966671),(1867,508963389251903502),(1871,102259816136726),(1873,15033024545),(1875,1080993118353219757),(1878,7718191139),(1881,1035949972367810657),(1882,9150670557278186627245),(1883,15435620416),(1885,2312442299146564760276648040136722),(1890,517972787932553258),(1893,10201186337),(1896,11409866767),(1900,68727194492954),(1901,563012083009536042),(1908,6174687291),(1910,128657893703713),(1912,10469998625),(1915,544992183451983894),(1916,8633724795425248198672),(1920,9664315425),(1923,4027015218),(1926,10469924942),(1927,1053928083101024338),(1932,1022419930287661190),(1934,129205234262170),(1935,842259452384034894),(1939,9187564043226247004313),(1948,11812552846),(1960,8671005642625155195053),(1965,4612194984015663063088),(1968,614088988509018130276471324824),(1971,53331616178208),(1976,102258876801056),(1978,508950193299922958),(1979,1053968764360048690),(1996,66528306159680),(1997,1040455772025577647),(1999,132502762373262),(2000,11812519951),(2002,11812552870),(2004,9150638968851158327395),(2006,14832722058),(2007,129207784398986),(2011,126456052449450),(2014,9187577554574280925337),(2015,96768433021074),(2016,11409866894),(2017,16174686353),(2019,127008761233591),(2020,59927343505434),(2021,129205166981262),(2026,62129655324743),(2034,8117288054694178029595),(2038,12282290311),(2040,66526963793952),(2041,9731956871),(2046,15772057772),(2051,102815948390415),(2052,1080992568462540842),(2059,1117024661197946937),(2061,4612230989720387510304),(2063,1058442131310518411),(2064,102264245583904),(2065,6510321742),(2068,8375646064413279936594),(2069,8228072115123816439946),(2071,131947905556544),(2074,32439284269085),(2075,126449743298582),(2077,32040223802816536584192010),(2083,1121530462734835865),(2091,30226208005708121989464079),(2106,136351656640535),(2108,846779542068420700),(2110,9150666052578712469664),(2111,9187586566721338155123),(2115,8634112156672665083962),(2116,1053968761944014862),(2122,131951059927073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e4cb805714a9 0x201c04ac8bb103d 0x44c3878a0a8173 0x250a08dc807106a) (w 0x190433e80a90fb6 0x161400a820f0236 0xf2461184a5146e 0x1b628a86a700da)) (q (w 0x6c1dc83c70755 0x5440a68a67095e 0x44c5058a2908d6 0x158403687b30fea) (w 0x44c6c5406d802a 0xd8c02d415d900e 0x16b40368407002a 0x57408980a880b7))) (q (q (w 0x3d402d83671b16 0x41e202dc06d002a 0x2b5483f83490cae 0x14ec1df84f30f2a) (w 0x3a7c25784b10752 0x11ac0a8814d14ce 0x214c0898a29035e 0x21243d987f51e1a)) (q (w 0x4353805b1046 0x5428a8749003a 0xec405c405b80da 0x36f43c3406d900e) (w 0x107c27541938186 0x11ac10684af026e 0x340c02b81af0f56 0x28a41d88089074e)))) (q (q (q (w 0x1b40c981131416 0x1d2400e80010b5a 0x5402d808d01ea 0x136c017406d8a2a) (w 0x2e408d8113041e 0x5407a8001100e 0xbe2017c06d0a2a 0x12bc3cc841f035e)) (q (w 0x29fc3c887db041a 0x1d2400e800108d6 0x2a450580890226 0x16c28a808d00da) (w 0x14ea00ac02f002a 0x12bc258818103c2 0xbe2358191153e 0x190c53983f50a19))) (q (q (w 0xa3444c81531dd2 0x187c31f82b5208e 0x1c5c37485410c4a 0xe941df80db0e1a) (w 0x5940b4802f0746 0x3bc43e7846b041a 0x16e16a851710a6 0x45c3cf81ad0eb5)) (q (w 0x2bc2cd81a101de 0x241402e853d2052 0xac00084bd1f36 0xbc1cd846b148e) (w 0x1404227406d803a 0x164c38284eb0846 0x1b407a411b877e 0x7400a85ad00b6))))) (q (q (q (q (w 0xba09bc0010a2a 0x5409b83850746 0x2da09bc515003a 0x15ec4aa8c8d0c0a) (w 0x187c13e853d04ee 0x1ed432b806b0e76 0x2bc18d899b1e4e 0x64400086a700da)) (q (w 0x11ac3138f0d0056 0x1ae00e802f0736 0x1b61398d37014d 0x3ba42f184f30775) (w 0x189c000880d191a 0x383c44a4165803a 0x101c03681651e3e 0x65c313846b00d6))) (q (q (w 0x4dc4118f011e1a 0x542d6805b0056 0x1ae0008515003a 0x299c1df870b099d) (w 0x187c07e81b90c8e 0x14f481480ef0c4a 0x145c000812301da 0xe941ce80f508d6)) (q (w 0x11ac106802f02d2 0x16b402d808d003a 0x1ac000801d002a 0x20fc29d405b8a2a) (w 0x13ac53984f30302 0x6444298c4708d6 0x29cc0c1811a80d7 0xe7441685930342)))) (q (q (q (w 0x8340b483a3074a 0x1b623587910fb6 0x308c252858502ad 0x1b40d988490af6) (w 0x1d2428b86a70be2 0xe6c02d806b0792 0x145400e8015005e 0xe8c7e3887c80db)) (q (w 0xe6c036808d0fb6 0x16c03583c9005e 0x16e28a801d002a 0x13ac30f848315e1) (w 0x14ec38b84f30a82 0x5a41d284b101b6 0x11ac0178a67041a 0x64442987cf02ba))) (q (q (w 0x164a036c1330226 0x299c1dc8d8b074a 0x3aa076c46b1d5a 0x2534428808d0c4e) (w 0x3c3471288670a22 0x53407688231e02 0x13cc56684eb0286 0xbc53384b10a76)) (q (w 0x4cc089819108d6 0x1d2402d85ad00da 0x1b628a801d002a 0x1e54563907f0cad) (w 0x534076808d1096 0x13cc7878acd09d6 0xbc53384b10a76 0x1d240c886a708d6)))))) (q (q (q (q (q (w 0x44c036801d00d6 0x145400a805b0266 0x1a9c0158da2802b 0x1ae061878680b7) (w 0x3602036c7951abd 0x95c17a40eb9452 0x435381e30636 0x21c471140ed802a)) (q (w 0x21c208dc3510ce6 0x218c42d812386a2 0x4de3db885510ba 0x1cfa0abc26f1ea1) (w 0x2244441888b086e 0x2042e8415d90a2 0x2d9c30a4165802a 0x54000859100c6))) (q (q (w 0xa5c1b48cee8327 0x23aa0cfc0150ba2 0x5260e581490546 0x3a434c8c4d11d2) (w 0x78c00a816b04e6 0x23a45ad8148835b 0x32ac1378c4d1826 0x540f181ad195a)) (q (w 0x6b64ac85788293 0x3ad41398d35014d 0x30747f88850814f 0x3a8c0b682408367) (w 0x72c1518e42837f 0x445b8015203e 0x2c3d487b8838b 0x194c08a400b811e)))) (q (q (q (w 0x2be07680ae811f 0x1e5404b8997006d 0x8f4046817b0a4e 0x164626825d04e2) (w 0x310c03e809300a2 0x6bc00e8245015e 0x54009800100ca 0x940f185150056)) (q (w 0x145400980ed0292 0x22942254037802a 0x44c0c483a70082 0x10628a80150212) (w 0xa4201bc0f5006e 0x22404582b1065a 0x1a8c5058a29146a 0x1a3417e863f19c2))) (q (q (w 0x13742cf81091072 0x143c288808d0732 0x136c29d83f909e6 0x743538013006e) (w 0x400a8065035e 0x1f1c08c40378a2a 0x206407e83d7097a 0x21c30e89db084e)) (q (w 0x203440a87450746 0x160c028c0150002 0x16601b9021048a 0x150c01180850e2d) (w 0x161c10881a90a7a 0x205440f80df0746 0x543538811103a 0x3ff204bc515011a))))) (q (q (q (q (w 0x3f403e87c70eca 0x29c04b88a51186 0x5401b800100b2 0x159202cc0f50b5a) (w 0x8c00b848106da 0x229402a8bef041a 0x224c4468e4119c2 0x22643e78879110a)) (q (w 0x2644298c7f103e 0x14542a480150d4e 0xa8c00581c08047 0x1d14265800b84ae) (w 0x8dc3e2808708c6 0x205440b83a307be 0xac00a86a7101a 0x4082053c5150a92))) (q (q (w 0x5400540af8b06 0x17fa005c5150056 0x5400086a70a8a 0x29c00580ae81bf) (w 0x8c07a80a7806e 0xdc02c854901be 0x8c02080f48047 0x14407e88a48047)) (q (w 0x3a9c1e581c505ee 0x5c432e8037097a 0x145482380150d4e 0x1060118001063e) (w 0x152467080a70bfd 0x13cc01b80f50082 0x6bc00e84db0a76 0x418f801500ca)))) (q (q (q (w 0x2d201bc5150046 0x3d43a2807104de 0x21c1d38e5502de 0x6340c48e9f00fa) (w 0x1e5427981710cba 0x8c26d853b0d4e 0x19400081af003a 0x5401b81090226)) (q (w 0xac17340238a2a 0x197201bc515002a 0x1f40a18be502ca 0x424089818d0312) (w 0x19401186a7006e 0x8e07a80150a2a 0x5435381670cb9 0x5400981488083))) (q (q (w 0x14ea028c0ed0a2a 0x13cc67188eb025e 0xcd419985b304fa 0x1d141f1815306a2) (w 0x740008051048a 0x5428a80130322 0x14601180250342 0x411c572831f04f1)) (q (w 0x54000805b00a2 0x1cc49f40518a2a 0x14c0bf8def01a6 0x118c33c82c102f2) (w 0x14ec258855d0956 0x145400e80150d4e 0x407880230322 0x29f42aa841280a7))))))) (q (q (q (q (q (q (w 0x2f41c8835103ee 0x7400a8791041a 0x145467080230322 0xe44027882c80b3) (w 0xed427f820d00b2 0x13cc293879519c2 0x4c0328191003a 0x145401180150212)) (q (w 0x33c06c815e809f 0x12ac2318663054e 0x14ec02984b10926 0x540328191003a) (w 0x23202cc0230a2a 0x1643ca804f09fe 0x44c0098065003a 0x13e28a80150212))) (q (q (w 0x2341da879101f1 0x136c29d83f90f2a 0x40848113009e 0x1940118191003a) (w 0x13e00a85150026 0x43e380fd00a5 0x21a45fe4053802a 0x13c02880f480b7)) (q (w 0x182c31f8ab8809f 0x3c45f08c650646 0x197418d899b04ae 0x43538099097a) (w 0x64428a801d002a 0x235a028c4f30046 0x363c2f7803b04f6 0x64400081cf2056)))) (q (q (q (w 0x5428a80650046 0x2214108889280e3 0x171a04ccc7f1132 0x1a9c32e820b1a5a) (w 0x7dc0a040a7802a 0x29c1ea85cb0076 0x118429e80990b4a 0x14404b80710cc2)) (q (w 0x149c28785110f2a 0x19400e800109e6 0xac1d986a7002a 0x1462d68515009e) (w 0x157400e85e312e5 0x1c6000851509b2 0x257404981350389 0x106461b83e9047a))) (q (q (w 0x157401585e700ee 0x8c0c8801d0a76 0x14c32e80010a2a 0x1a9c00a806500a2) (w 0x1be43ad40518a2a 0x50484a81a10ea6 0x14407a40538046 0x143c330845e80a3)) (q (w 0x87a03bc515002a 0x24e03b853b0926 0x7400a80df04ae 0x25e01181910a2a) (w 0xd4429d827d017d 0x38944298071027a 0x144411808d101a 0x7435380970a92))))) (q (q (q (q (w 0x5403280230322 0x1d12028c515009e 0x8c0d0849911a2 0x17e02f9036812f) (w 0x91404b88271012 0x424089825d04e6 0x13cc02782dd00a2 0x540328795076a)) (q (w 0xb3422f40978a2a 0x25c30884a318ca 0x13c0118191003a 0x19400080f100a2) (w 0xb0204cc0150a2a 0x102463083d507e2 0x169429e80530076 0x73c07880990a12))) (q (q (w 0x8c0c8801d0002 0x1e542888527009e 0x145400a80650d4e 0x7404b84a28133) (w 0x25e028804f0a2a 0x14e02981570cb9 0x26403b853d012e 0x1943538051009e)) (q (w 0x58204bc515002a 0x27c423188830612 0x14ec2588bf7206e 0x7435380f5012e) (w 0x424089804f0322 0x8c28a801500a2 0x63c74a88d0812f 0x203471288530fc2)))) (q (q (q (w 0x14408481131046 0x4ea04cc515002a 0xb3420a85bd01ae 0x149c28782c705a6) (w 0x152402c845f00ee 0x4240898099012e 0x64400086a700a2 0x145400a80650046)) (q (w 0x15a42064051809e 0xf2c0e282f503ae 0x1a9c25e8ea70a7a 0x197407a8023002a) (w 0x411c00a81710d4e 0x14545728585063e 0x16843ca40598002 0x7426d853b00ef))) (q (q (w 0x457280230322 0xcbc3a240978a2a 0x42240d087550eba 0x4254176825b00fa) (w 0x72c005813f0412 0x19404b8a5f07a6 0x13cc0b886a70cba 0x64400e84db0a76)) (q (w 0xa8c572802b0046 0x13c02c85490bfe 0x144000831f0a2a 0x232005c0f5002a) (w 0x194572800b00ee 0x14426d853b002a 0x64428a801d0002 0x28543a2400b8046)))))) (q (q (q (q (q (w 0x35fc0a083d70342 0x197472284bd02ae 0x14ec27981710d4e 0x74000805109b6) (w 0x5407a80230322 0xae02785150016 0xc8405e835100bd 0x1a8c34f85cb0aaa)) (q (w 0x1524670845f0c7e 0x197416e80f50056 0x42408984f302e2 0x14ec3538795076a) (w 0x74000805109b6 0x5403280230322 0x2e28a804f0016 0x2c046845b1e01))) (q (q (w 0x5c429d865d0a1e 0x4353805109b6 0x1940118191003a 0x1d6a005c0150a2a) (w 0x107c074809b0bee 0x63c0f28089010e 0x105404081431e32 0x27dc4e683a508c6)) (q (w 0x1e5429d84b109a6 0x64400e800109fe 0x4c35381130652 0x19400580370212) (w 0xae0118515002a 0x13b42778c2900b5 0x50c040404f93fa 0x4c0898791009e)))) (q (q (q (w 0x19400580370212 0x1e541da8515002a 0x145403284f30066 0x232478c4033802a) (w 0x153c00a80811856 0x1a9c000851509b2 0x14ec25889f70736 0x64400e802b0066)) (q (w 0x19400580370212 0xae0118515002a 0x3d2027cdd710e9 0x1b40aa402b8056) (w 0x23442887e109fe 0x64400e80130056 0x2c01b81090226 0x5428a802300ca))) (q (q (w 0x14f402080528057 0x67c35380370476 0x2c00a851500ca 0x152404940418056) (w 0x64400e819f0082 0x5428a80650046 0x1972020c02b0016 0xb02028c0150d4e)) (q (w 0x1440318c6117c2 0x344c29d87950076 0x64400e800100e2 0x1a9c00a85150046) (w 0x10602080f48077 0x7400a85d10125 0x14601181910a2a 0x104046803b1e01))))) (q (q (q (q (w 0x8c01580510a92 0x2c00a851500ca 0x14ec01980f48057 0x64400e800109b6) (w 0xce28a802b0046 0x19746bf887701e9 0x64c3c18fad0d4e 0x14ec00a80650016)) (q (w 0x74000802b09b6 0xee28a80230322 0x1a8c63f8c47084d 0x75c803908906e6) (w 0x18fc13e82df05c6 0xec2a4845f0c72 0xdc08481130066 0x426d853b09e6))) (q (q (w 0x3340118191003a 0xac0c986a70cba 0x5428a800b00ca 0x3c0413a85e88067) (w 0x19742878033011a 0xac26d81930a76 0x64400e80010d4e 0x5428a80650046)) (q (w 0x27c12c40018016 0x26b4291400b83c6 0x760008440802b 0x62c07e807d0015) (w 0x457540238312 0x1314045863a8057 0x9740de84b3031a 0x112c40e837f13be)))) (q (q (q (w 0x37cc7b388110f56 0x22a41d38153029a 0x277c0de403380aa 0x3d9c408881d0fde) (w 0x277c1af828e806f 0x11143208b3106fe 0x39543d5844b103a 0x22a41d381531be6)) (q (w 0x13e412788068077 0x62c0c4801505ae 0x1fdc80d88628083 0x104412880f10c2) (w 0x17c42b0803b0083 0x3f2424d403b8056 0xf6406e82fb01de 0x11ac0a98b0509e2))) (q (q (w 0x158401d80b30e4a 0xdc407403b8be2 0xec00e8032806f 0xce01d801d0082) (w 0xee4e5841d185d 0xd441bc8a0705c1 0x1edc41288ed078e 0x63c4fe80890076)) (q (w 0x8340a981330226 0x283c12a403b8e4a 0x9cc01d81e3004a 0x40a986190ac2) (w 0xcc05980dd01ea 0xd7c266871c804b 0xdec1bf899d0cfa 0x19043d587691a2e)))))))) (q (q (q (q (q (q (q (w 0xe5c5014033903a 0x207c59880330fe6 0x17c42b08809103a 0x1fc2019c001004a) (w 0x1fe481d403b8226 0x28fc1bd828303ea 0xe5c7838623118e 0x14608980c28083)) (q (w 0x10446385ad0161 0x54c4528051072e 0x2c01d88c30112 0x230c07e807d01ea) (w 0xce0128033114a 0x14e427984b10465 0x64430c845d0a6e 0xce00080250066))) (q (q (w 0x5aa020c0010871 0xa42028c1e31ec2 0x6340c482df0116 0x97402887ef0226) (w 0x1e243f98d1706fe 0x15440f8a971662 0x440b881d1012 0x94019801301ea)) (q (w 0x44c54b806a80a3 0x3d4005862b0172 0x229446180fd00fa 0x94019801300a2) (w 0x14e452787948017 0x186403d845d0a6e 0xcc009800b0322 0x3d2005c001004a)))) (q (q (q (w 0x2c71280138046 0x1fd480d88528047 0x96411880d10a2 0x2074225899d103d) (w 0x2c01180248067 0x9600086a88047 0x1fc04182b10521 0xdec0c6818905be)) (q (w 0x3a8c3f984e680a3 0x8c029c0011d96 0xa040e9400b8016 0xdc1bd82df0b46) (w 0x2064262843712ae 0x20743f7844b101e 0x20443d58831101a 0x11c13380308047))) (q (q (w 0x230c452834d0696 0xa1c19983370a26 0x21d43e588051122 0x13241ae403182a6) (w 0x1f0c436819b094e 0xaec00580311002 0x8c060800b0062 0x13ea01bc00b0056)) (q (w 0x255c044805984ce 0x6241a6810f1186 0x2154430885d12be 0xdc42187f70f6e) (w 0xac005802302a6 0xde04281c88047 0xcc320835b02c6 0xdec1308267103e))))) (q (q (q (q (w 0x1fbc225881912ae 0x16e40887ab103a 0x2c01580911001 0x21e402c895680bf) (w 0xd341a888070f9e 0x7c159880680b3 0x224045805912be 0x54c018805f1186)) (q (w 0x2c011802b00b6 0x7c51487f4803f 0x2c015805b02a6 0x7c0058034803f) (w 0xe3c25740238002 0x14f481482f101fa 0x1edc018c0f5195a 0xf4202cc1a510aa))) (q (q (w 0x164099805b8226 0x834278816907b2 0x2cc454846b159a 0x7c0d2800b1d46) (w 0x36c1d28a9e80b3 0x5a42a08717010a 0x1f6c0778163041a 0x203440e881f0c82)) (q (w 0x17e23588110f56 0x3c0410681690061 0x11ac27883f51d5a 0x1c7a018c153159a) (w 0x19600086ed0e2a 0x1c3400d8049077d 0x143414584af031e 0x3bc178862501fa)))) (q (q (q (w 0x3ab4656853d2052 0x2b3423584f107ea 0xc403280f502a6 0x65c0d2800b0e92) (w 0x7c011805900be 0x54c1e8400b8ac2 0x2c099811300be 0x2e00f85610046)) (q (w 0xe9c45280130075 0x2c02e40139012 0x4cc2e18834803f 0xe9c4048013003e) (w 0x17f2005c0410016 0xd2009c5530aaa 0x1c543ad401f8002 0x141c29140238e3e))) (q (q (w 0x255c40340318856 0x22c27d4049932e 0x63413082670112 0xa0c22b40598a26) (w 0x3fc40d9889080bb 0xe24262857080bf 0xcc2032c03113be 0xe4747406d83fe)) (q (w 0x632038c145069e 0x110c0c44077821e 0x42c1b64081831a 0x3d2040c081021e) (w 0x13d2041c07d10ae 0x1fe43d382af018a 0x51403886d3138a 0xdec1be8d9503ea)))))) (q (q (q (q (q (w 0x40d43c5408d872e 0xe940a540919012 0x21c7ba86b3031e 0x25b43a381f904c6) (w 0x44c21485751602 0xada049c8270f5e 0x2843504097850e 0x26e0008eb28133)) (q (w 0x1a8c35083151901 0xd4452a89971662 0x1edc43088630c82 0x54c30d409f901e) (w 0x29e1a8889914f2 0x125a057c81d1132 0x168c4ee84c50992 0x207c32080b189f2))) (q (q (w 0x4a205ac5ad1022 0xd4437740bd90f2 0x2d405e80bf8c82 0x17c42d6809f015e) (w 0x13242c6867c813f 0x161c32088ad098a 0x207440c881f102a 0x2262057c8110f56)) (q (w 0x13e433940b5817a 0x2bc05a80bf1122 0x115a05ac09f0016 0xdec13384810622) (w 0xd444c08997129a 0x218c32088ad0b0e 0x1edc430885910ba 0x2c04f80b5101e)))) (q (q (q (w 0x174c12f844c813f 0x19405d893b0a46 0x1bac372870908ea 0x148a05ac6e70dd2) (w 0x1784262845507e6 0x1f64019867d06be 0xa3416a8309088a 0x94431080cb016a)) (q (w 0x190430f85f11662 0x207c40a9087015e 0x20443d5881d102e 0x26c04b88068067) (w 0x2c04f80331132 0x7fc2ea85b6812f 0xcc0538096815f 0x262053c00b013e))) (q (q (w 0xdec2838311062a 0x1efc1a8899714ee 0x10fc08f8b688133 0x1a842e580f50002) (w 0x2d61a8899704ba 0x1fe43d3825107d9 0xc545c48bf90ffa 0x141c28283090622)) (q (w 0xd4453b837b0132 0x29c32080b50c82 0x27c01985f1012e 0x3acc44c40978016) (w 0xc241ca40998002 0x224c6448099100e 0x1c0c23c40999132 0x22444b48b110b9a))))) (q (q (q (q (w 0x21d43e588831116 0x221c3df85c0814f 0x22c429f8250816b 0x8bc05a80a310fe) (w 0x29dc35085070a0a 0x7d405386411662 0x2641a8899714aa 0x27c0058033012e)) (q (w 0x2ca423e83ec8067 0x2cc41288b8903ea 0x265c30f837b129a 0x2164431864106a2) (w 0x203c3db885510c2 0x27c019891710b6 0xfdc2dd40338016 0x1cc423f832b0b6e))) (q (q (w 0xd2c1a686bb0e52 0x7fc11785b6812f 0x7e40f78c688133 0x14fc1bd837f012e) (w 0x1e5c3f98774813f 0x1fc0c540a38002 0x40407f814f01b6 0x72435985af0bbe)) (q (w 0x1d74258800e814f 0x163c1328681016b 0xc5c1bf80a70002 0xd2c1a687f30efe) (w 0x21e440f85f1072e 0x40ea05dc0010f9e 0x1e847468229008e 0xc5c18a877f0fe6)))) (q (q (q (w 0x2ec1bd837d0622 0x22140008879103e 0xcc44c800b0b5a 0x2fe0008aa0817b) (w 0x514369828b0c59 0xc543bf87f30f42 0x2ec1bd8311062e 0x2c05e881f110a)) (q (w 0x2ee00088990066 0x307c300823107f9 0x161c188831506e2 0x8a40528e34817b) (w 0x5c1458204814b 0x1b4c0db8225008e 0x30611489c51c6a 0x2f431480fb0169))) (q (q (w 0x1f3c43c8885072e 0x2d600085ad1126 0x1dfc3ae871501c1 0xdf418b82690182) (w 0xcc2d680b506f6 0x224c40f800b1132 0x77205ac0010176 0x1f3c43c8309062a)) (q (w 0x207c1a6834b0042 0xfcc2e785fa817b 0x120c1dc8388819b 0xdfc3148cbd0f9a) (w 0x21e440f834b017a 0x14fc108881b0f9e 0x2f64498885111a 0xc4418a826103b9))))))) (q (q (q (q (q (q (w 0x2f41bd837d088a 0x206c1088021019a 0x322405a888d0a7e 0x221443c87cf1126) (w 0x8605d88990016 0x54c19a8225014d 0x29544cb81f506a2 0x1e7c3f9877d16a2)) (q (w 0x1f2c40e89970182 0x2d600085f110ea 0x21c49d83f50845 0x1d14214880d0b96) (w 0x115400786110c1a 0x97425884c70b0a 0x267433e839706be 0x345c3b4837b06fe))) (q (q (w 0x8459886410066 0x400588150f56 0xc5428580a08177 0xdec1be894d0d42) (w 0x2ec3f983970f12 0x2cc432085f10f56 0x8401985ad016a 0x161444e40a18002)) (q (w 0xffc051860d0d92 0x30418b85cb045e 0x2534350825d03ea 0x2841a8899714aa) (w 0x2c05a86411662 0x16b401985f10042 0x2d600087f28143 0x29e0fa830f014d)))) (q (q (q (w 0xb540a283530631 0x1df43f9808d0f3e 0xdec0fa8099014e 0x222c1a889970a7e) (w 0x21d43e58883103a 0x17c401080330016 0x1b2a04cc0010142 0xe5c37386a10baa)) (q (w 0xc2418a87f3051a 0x43d588111a2e 0x174c594893a814f 0x19f41af847b08aa) (w 0x32c053837b133a 0x421c30f8b310c42 0x19043d58815102e 0x9441788388814f))) (q (q (w 0x1d843ba853f0d76 0x1efc36440bb8eee 0x14cc2c28120817b 0x1e3a065c0010c26) (w 0x20c71a80a315f6 0x1fcc214800b011a 0x8bc05d80bd0196 0x1a842e5855507fe)) (q (w 0x7d4188831709e6 0x265c1bd894d04ba 0x29c1a886410be2 0x2c01980a10132) (w 0x2072041c0010042 0x13cc7f2408d93d6 0xa0c59a80ab0666 0x1df418c811701ca))))) (q (q (q (q (w 0xc69a8733011a 0x15c07088050362 0x3d443a85ad0182 0x7d412e80e70eb6) (w 0x265c130835106f6 0x159a001c891103a 0x191c1c485891faa 0x25a45a38b111652)) (q (w 0xc44585cd0a7e 0xd444cb837b03ea 0x1f2c441881d1122 0x176401b400390ea) (w 0x260459883150bae 0x206445685870cfa 0x190440887ab102a 0x724042867a806f))) (q (q (w 0x155443f87bb0bea 0x1f0c364408d845e 0x227424084568133 0x23404c8587115a) (w 0xffc1bd831103ea 0xd44350822f129a 0x2364cb80030c82 0x187c128847d1161)) (q (w 0x2342e6887f0a7e 0xc4435083ff045e 0x265c1bd894d03ea 0xc01b83510c82) (w 0x8400580830066 0x31414184f48007 0x20d2010c1890666 0x209c05840338006)))) (q (q (q (w 0xc41980330c82 0x1daa01bc5f10b5a 0x69c3c587f30802 0x20941d380011012) (w 0xde0018033006e 0x2c4158e83105d 0xc41980330c82 0x4fc07990208107)) (q (w 0x69c3c588dd0276 0x62407e88251012 0xe9c0c481270ed6 0x32f425882fd0106) (w 0x20ac01b882f115a 0xc41980330c82 0x25ec07740378016 0xc4198033006e))) (q (q (w 0xce00e80038016 0xe41bd40378172 0xd440a98033100a 0xa42041c037103a) (w 0x342c51a815103b6 0x20543f7844b1452 0x3aea046c0030016 0x6241998335021a)) (q (w 0x406c18a8df30ff2 0x2341a8804914aa 0xc0418b310066 0x1ad416f4033806e) (w 0x155435040379dee 0x3bdc35a40498aae 0xdec16f835f0192 0x23627987e48107)))))) (q (q (q (q (q (w 0x5641180151185 0x2024452801d0075 0xa92001c0030066 0xe8c1068d8b0222) (w 0x90475180338dae 0x21543db87250016 0x22ba01dc003034a 0x2660c08e251b16)) (q (w 0xbc2408185048d 0x2b346c5820d0dae 0x1f2c44188510746 0x1c5468c402f8e92) (w 0x65c20687970143 0x400580030076 0xbc3a482dd0066 0x2c001803b0132))) (q (q (w 0x26045a6805c8147 0x214c35684fd0b0e 0x11ac566884d12c6 0x203442487b300a6) (w 0xec04c802f0146 0x1a9201dc00b0006 0x26c202ec4ef172e 0x22c04489f1097e)) (q (w 0x2662788237030a 0x289425784bf14a5 0x140427e809909c6 0x2992051c3a3041a) (w 0xcd40fe80a300ba 0x21543db80dd06a2 0x2c6a02ec1a51086 0x13bc23283d9010a)))) (q (q (q (w 0x1c44396871709da 0x264042840a814f 0xe8c38b80a713c2 0xf7c4f08098810b) (w 0x244a053c3a31852 0x127c0c789b10032 0x307a00cc4a1097e 0x22b472d869706ee)) (q (w 0x2c02e82408157 0x6944548725101e 0x1934245405d8006 0x28420640bb8622) (w 0xc01d807b0016 0x8a050c00100ba 0x17401d807b0342 0x12ba011c0010006))) (q (q (w 0x38941d1823709d2 0xc05081810306 0x4440348afa817b 0x29c4f883e1030a) (w 0x14c034c46d05ba 0x12c427684ef009e 0x117405f853909e6 0x403d81910c32)) (q (w 0x29c0428542809f 0x84443c8053913a 0x7c2c3885318fe 0x2f40278034810b) (w 0xec02e80a10046 0xd6000800b0006 0x6a41f0801900d1 0x13bc2768587113a))))) (q (q (q (q (w 0x3c0438a88fc8033 0x13c042807b0032 0x1740508023017a 0xd400580030076) (w 0x2ec04e40a78002 0x2ac40684bf06a2 0x29c28084fd0146 0x17405e804f010a)) (q (w 0xd42c3889d0076 0x2c00180a10046 0x15544a78048813b 0x21401a809d0aae) (w 0x28401180bd009e 0x2c001803b00ba 0xd65af80f48047 0xa5451280690131))) (q (q (w 0xe9c75184bb0066 0x2c41588270f5e 0xc0118833104a 0x14c05180188077) (w 0x13c41782430b0e 0x209c3d783a70066 0x208c01d882b1066 0x2c00180231d6e)) (q (w 0x8e0008abf0007 0xdfa01dc001157d 0x1da027c30504ce 0x44410a40538116) (w 0x1eac40a880d1b16 0x456e405d9022 0x2e203bc00300d3 0x5c6ee82c9081e)))) (q (q (q (w 0x17445288c302a6 0x17603b80230b5a 0x402e86e10005 0x44c29084ac80bb) (w 0x154029836d0746 0x205c1ef80c71ece 0x1eac40a880d0fde 0x370c05c40859022)) (q (w 0x8c02e8085810a 0x8e03b813900ee 0x17643480571119 0x6ec3df8c350f9d) (w 0x43704099836e 0x2862028936813b 0x76c0c6801b1225 0x89c102401b821e))) (q (q (w 0x376408581b7008e 0xb8a023c01712be 0x2eba053c18d18e6 0x136044818b009a) (w 0x22640a8d8b1019 0xb5c25d89dd0c6d 0x14e202fc05f2046 0x429940ab8002)) (q (w 0x2f600085348177 0x17e2060c0010abd 0x438940c58002 0x32e00087148193) (w 0x204a066c0011ad9 0x483e40cf8002 0x35e000884681a7 0x1f7a06cc0010ea1))))))))) (q (q (q (q (q (q (q (q (w 0x420d40df8002 0x3e000800e81cb 0x27c2000c0010c31 0x92c07a40e78962) (w 0x3b62b980f481d3 0x3d2078ccbf01e9 0x1ee407a40f384a6 0x3ee3e980f481f3)) (q (w 0x3d207fcbcb01e9 0x213c07a41019a72 0x42e3bd80f48213 0x3d2086c2e901e9) (w 0x70c07a406f80de 0x29e05380f4821f 0x3d640f86411c71 0x4562ab85510c41))) (q (q (w 0x2022044c1130111 0x46645d81178046 0x2cc06e81530b85 0x35a090c119023f) (w 0x50441141278362 0x3dc40c8835901ae 0x622094c0030242 0x15c7208e55008e)) (q (w 0x16b4023c287022a 0x1d12097c0890252 0x6441e281a101ae 0x16e72a805a826b) (w 0x4d402d8351118d 0x4bc09480030242 0x4a609a88088243 0x48600181210139)))) (q (q (q (w 0x3a5c089808b0469 0x4be4138825105e 0x40e183810303bd 0x5209ac09d0005) (w 0x20941d3883509f2 0x47c2d68117008e 0x214c02b8822802b 0x272023c287022a)) (q (w 0xf3a00ac003002a 0x19a08bc77f060e 0x11c3e78287022a 0x224143811500ae) (w 0xc04e8f710b5a 0x15e0948002808f 0x231a033c047002a 0x6440728067072e))) (q (q (w 0x4840018015008e 0x2c00ac003013a 0x7bc0da808e808f 0xdfc5cc834d0696) (w 0x19e143811506f6 0x56023803b0029 0x3872023c04d0101 0x3bb412080b30a7e)) (q (w 0x162040c0150232 0x4547bb811305ba 0x6ac4164059850e 0x20ac41a882f1046) (w 0x22400a8059011f 0x16600a82d502e6 0x4a440e844b01e9 0x3d602c808105aa))))) (q (q (q (q (w 0x11bc0f981db0159 0x18943248c390ace 0x208475b80af0052 0x20d4411882d12f6) (w 0x45416a87af1056 0x35c3aa4029850e 0x2b60c882ef0342 0xc014805b0fb6)) (q (w 0x3d404082871eee 0x2c02cc01500b2 0x2ca005c0590076 0x35c3ae405780ae) (w 0x1660c88ef10342 0x1b642dc83df1019 0x17345058a29008a 0x21c41af835b009e))) (q (q (w 0x20443d580030ce2 0x5440b800b1032 0x15e02b8809103e 0x11c28283c10711) (w 0x394c60e899f0062 0x209c3d780571046 0x209441a882d105e 0xd5c1354031802a)) (q (w 0x25b44b4858b06aa 0x11e28e851b1602 0x68c0238eb713ed 0x20bc41387af00ae) (w 0xc44128835105a 0x165a023c82b002a 0x12e44b4835506ae 0x141c3f5405b8a36)))) (q (q (q (w 0x7e402d89f70a3e 0x40bc7ad899f1366 0xc33880571046 0x20d4416882f0f5e) (w 0x158400a8031104a 0x26408d4031808e 0x11e1a880490ce2 0xd441bd891d0071)) (q (w 0xc023803100ae 0x15c01880950016 0x15c0058137002a 0xc40018671002a) (w 0xbfc13f8a348073 0x21747368863035a 0x3bb40d287b710aa 0xc33880310072))) (q (q (w 0xc602b800b002a 0x136c048800f2041 0x15a01cc0310006 0xe601c876b1cae) (w 0xf4279816f0171 0x136c12481af0196 0x1e4c3c08122808f 0x11c3d087990f36)) (q (w 0x15c00582d500e2 0xc33880390062 0x1d840914047802a 0x8e402487770ef2) (w 0x19c4023811706a2 0x2c02b80390006 0x13cc3524039802a 0x136c04980bd06aa)))))) (q (q (q (q (q (w 0x35c2e681ed188a 0x20b441a88230192 0xb7a023c01f0322 0xae413f80bd1076) (w 0x1a945a381ad09e6 0x2b41a885cd0092 0x7c04c804700b2 0xb5403d80030ce2)) (q (w 0x64401880570016 0x4c2005c0150072 0x45429f809700da 0x1ac2018c305050e) (w 0x4aa01cc8331f32 0xa2416f404780fe 0x16640ed80db091a 0x2a2c0e486b30e46))) (q (q (w 0x1261bd835b06be 0x172c34e87e90c1d 0x9747db81fd1006 0x221202bc37b06fe) (w 0x3eda018c7cf0062 0x265c504825d03fa 0x1f3c04f40318062 0xa1c08a8a5500ce)) (q (w 0xa440440318062 0x11c0244029802a 0x3940d887451b5e 0x2c2f8837b072e) (w 0x5440b88110f56 0x1260018671103e 0x2d43c48a971019 0x20402483070ed2)))) (q (q (q (w 0x421c40b80290016 0x12640f8815002a 0xb5400186710061 0xa402e800b0be2) (w 0xc600a8049050e 0x204001813d00b1 0x22414380310052 0x5416a80848053)) (q (w 0x1443a24031901e 0xe5c07281b10226 0x2024014800b06f6 0x23406240498006) (w 0x136c6a080a1072e 0xbf41838769016a 0xa400182490092 0xc4005881f1012))) (q (q (w 0x1cc49940319176 0x183c03e8d1f016e 0x1cfc1ef8429046e 0x1d341208fc31d46) (w 0x126776819100f6 0xc400a80290016 0x1ec0728002802b 0xc40c880290016)) (q (w 0x3f0c06f400b802a 0x2d40ca401588ba 0xc01d800a8053 0x860f880208017) (w 0x89413382af0149 0x8a41be833306f6 0x1fc2018c145069e 0x14603b800b0046))))) (q (q (q (q (w 0x8202dc5a3100d 0x514747834f0a7e 0x30c3fe87870062 0x1fc43f787a70ff2) (w 0x14400180690016 0x2c03488008043 0xec09a80210006 0x1dc09940218006)) (q (w 0x8601080318016 0x8c00580690fe1 0x5141cb88c08047 0x1fc43c58667063e) (w 0x8405a800b1012 0xabc52b85ae80bb 0xdf4199822503ea 0x5141a7822906f6))) (q (q (w 0x1e9c3fc87f50f0e 0x842f8800b0fde 0x8405a806900cf 0x86001802300ba) (w 0x276c3c581270e8d 0x14400181051cde 0x843b588231012 0x2c06180668007)) (q (w 0xc403b800300a2 0x1db46c587748007 0x223463f8c388017 0xca40014021910a) (w 0xc61e680248047 0x2262028c4030049 0xa02ec88303b2 0xa6400140678526)))) (q (q (q (w 0x1c614b800280db 0xa039c3690005 0xcf40014077975a 0x2060ad800280ff) (w 0xa042c1590005 0xd1400140898682 0x2461a18002811b 0xa049c3470005)) (q (w 0x8c1014095867e 0x2661508002812f 0xa04fc6bf0005 0xa7c00140a18426) (w 0x2be19c8002814b 0xa059c36b0005 0x8c22940b7891e 0x3167d780028173))) (q (q (w 0xa064cfcb0005 0x1a6c00140d78a8e 0x396078800281bf 0x32da078c0230db1) (w 0x18bc00140f58046 0x4563198002820b 0xa08bcf1f0005 0x49400141199e32)) (q (w 0x47e2b780028237 0xa090c6590005 0x3c7400141238bd6 0x49e56c8002824b) (w 0xa07dc0fb0005 0x3fc00141298fce 0x4ae368800281ff 0xa080c1010005))))))) (q (q (q (q (q (q (w 0x1b8c001413187d6 0x4de3d18002826b 0xa030c0610005 0x2d4c001410b8216) (w 0x43608680028273 0xa09dc3b70005 0x43c001413d82ee 0x4fe2988002821f)) (q (w 0xa0a0ce810005 0x1044001406380c6 0x52601181e8828b 0xa083c1070005) (w 0x8c115414b8786 0xe4d48002829f 0xda041c0230105 0x28a440040238046))) (q (q (w 0x4e406b80f8806f 0x222c76d889881af 0x28a4089808282a7 0x21fc4488893202e) (w 0x20043e1886d105e 0x23b41bd88248107 0x55e7d4888282ab 0x3e920acc3490111)) (q (w 0xaf45cd415b84ba 0x6c02a80c7009e 0x216443087f702aa 0x744110415f904a) (w 0x16a0b0c4bb1b26 0xf7c445405b98ba 0x3a8a0b1c15310a2 0x37400f8241143a)))) (q (q (q (w 0x17c0ae80dd8976 0xc409a415d80ee 0x42c06e805e8063 0x1dc80440dd82ba) (w 0x115c350415d83fa 0x27c41818677096a 0x9f40898a351dee 0x57404680930692)) (q (w 0x21643db884310c6 0x3743fb885d10c2 0x6240b0907481bb 0xde06e8143006e) (w 0x1fd20b0c4070269 0x21320b2c7fd1d8a 0x3120b3c87f1d8a 0x6fc392416992a6))) (q (q (w 0x53a01bc0370266 0x154576826102be 0x23b441280c706fe 0x1fdc42d8cfd0036) (w 0x210c42c886110ba 0x1f40eb80c882bf 0x5a429e818b0ad2 0x228c42c814302be)) (q (w 0xcc00c40c990ba 0x210c06488630146 0x218442c88550f6e 0x3740a1803710ba) (w 0x5a405b80c48033 0x28e063814e806f 0x311c29f804d00a6 0x224c442888d10a6))))) (q (q (q (q (w 0x202a026c407026a 0x59c44340b79c96 0x1d2064c0b7086e 0x54427584af083a) (w 0x11ac0898a0b029a 0x2f9c06481b701d6 0x16c02685a309f2 0x6404e8407026a)) (q (w 0x1ebc0978ea2809b 0x13409981a50482 0x640b0809c809b 0xef421690568033) (w 0x1cfc4f882370f8a 0x216c4218cfd0746 0x21543db81130032 0x1343fb885d10b2))) (q (q (w 0x20d418480028033 0x23b40018824809b 0xde20380368007 0x136403804d1131) (w 0x277405886770235 0x41c3fc88050fe2 0x1dc2d685f1009a 0xdc04e80030032)) (q (w 0x3fcc08c81308007 0x1d342238035018a 0x1dc01b80030332 0x97436340038032) (w 0x1754078404d92ae 0x155c2aa869e80b7 0x208c0b6882a80eb 0xdb2058c8330fe2)))) (q (q (q (w 0x19402980550512 0x208c41387af0072 0xe641a88330fe2 0x53a026c13d0099) (w 0x14c02a80c988e2 0x2144445815714c6 0x25a026c04d14f2 0x19437782270dbe)) (q (w 0x201c65c816500aa 0x1fe43ff88050fea 0xc00c8039009a 0x31c0de80228073) (w 0x214c1ef8f6713be 0x1f3c43c8885111a 0x255c222822d025a 0xb641c3404d8612))) (q (q (w 0x30a4531847b0862 0x168c02980551ece 0x29e4428888b13ba 0x13443a87cb1132) (w 0x20140968806809b 0xc01c80b1009a 0x3b1408980228073 0x14c02a822d0172)) (q (w 0x209447680c712ae 0x216c430815519fa 0x216442a87b71086 0x8e00180390fee) (w 0x15402980c90f39 0x20d4411897b105a 0x534281836c8073 0x3ac50585210096)))))) (q (q (q (q (q (w 0x14fc4ee85a307e6 0x1ecc42288531096 0x28a025c09d1092 0x22144468c470a7e) (w 0x298c2ee404d80aa 0x191c234835f0d3e 0xefc393838915aa 0x10c0a6842506da)) (q (w 0x13e42d180750862 0x1547b38053009a 0x17c401c804b0f22 0x2cd402d4039813a) (w 0x15427c81f10b6a 0x1fc40b2805707be 0x1ffc5fc87f5100e 0x27401c87f90ffa))) (q (q (w 0x14c67e80a28073 0x210c42d891700aa 0x8c04e80390fee 0x122011c0030032) (w 0x90475181131b16 0x6400180230266 0x5a44aa81448007 0xc00e8407018a)) (q (w 0x8e25d80e28033 0x3fb404080850399 0x3f040858f9f1932 0x3b1471681fd0f3e) (w 0x43444188511116 0x6400180cd0136 0x218401988428033 0x6442c88550f6e)))) (q (q (q (w 0xc0348003003a 0x14fc19d814e8007 0x1f74416401987be 0x10e4ab88348073) (w 0x10a024c0e50fd9 0x13a42dc81530b9a 0x10e0898a29095e 0x30c3c3890b100d)) (q (w 0x10c041404b8fe2 0x14c3f040439296 0x14e0898d0b0292 0x201a02bca0b1b52) (w 0x2cdc18540498092 0x20c02b804880b7 0x1dc1f781fd00a2 0x39cc41a40498142))) (q (q (w 0x241be88331056 0xc09f813b0692 0xdfc17f8b1680af 0x31fc212804f06fa) (w 0x10c00981b51d6e 0x440418a2900a6 0x9744a5804b00ae 0x7f402880030092)) (q (w 0x51c035401380ee 0x208a021c18b1416 0x118c41587f105b6 0xb441a4832506fa) (w 0x9743a1811f00e2 0x27c2a480130d8e 0x24a009c05100ee 0xc602880130062))))) (q (q (q (q (w 0x1e1c4038a970fe9 0x89405c40498ffe 0xf7c66a8c1f018e 0x208c02a801b0b9a) (w 0x11144158835105a 0x13e06180488037 0x13c222801b105d 0xc404683490006)) (q (w 0x3eda00dc0130216 0x4e4049801b0212 0x295c3a340138026 0x2104403401b9046) (w 0x12a018c8050ffe 0x1dc7db404b9452 0x14c12e804a80a7 0x12e00981430006))) (q (q (w 0x222029ca29009d 0x12c029405780b6 0x4e00180130286 0x12e03980b31955) (w 0x64400a802903d9 0x32c2588174802b 0x39c01e4029801e 0xa478080d9081a)) (q (w 0x1ec09981910226 0xf604f87428053 0xc00980510051 0x362c1b2887c8027) (w 0x3d41be4029816e 0x3cc12e82ff060a 0x1f401481fd1e72 0x14c0218113008a)))) (q (q (q (w 0xc3a4808f009e 0xb3c24e405182c2 0x1413e83dd0122 0x4741d780a70d06) (w 0x1564012813d01fe 0x14c0c3804f08ba 0x4c02880370086 0x3ef400540058006)) (q (w 0x3a407c81030cb6 0x17cc010400b8c12 0x75c2798091077e 0x440dc827d0512) (w 0x4740538da7000a 0x35c0fe80390016 0x13c022818700fa 0x1d2409e80530086))) (q (q (w 0x11742ac80370026 0x352002c00300a2 0x3047e18f0d1b16 0x2ec2f68ba90c1e) (w 0x299c258813d000a 0xdc0218053030e 0x50c001801300a2 0x274001803700a6)) (q (w 0xdd44b440058026 0x23c056805912da 0x13cc0558429003e 0x54005c191017a) (w 0xc0098005006e 0x142588200800b 0x4c04e80030026 0x33ec0d587d0800b)))))))) (q (q (q (q (q (w 0x463798cf31c32 0x2b3453983df05d5 0x1e2c3f188348027 0x2552010c82d1046) (w 0x49c0908141080e 0x140018007028a 0x101c00e400780ee 0x1e003800502d2)) (q (w 0xbcc07e8fa10319 0xdec1be82fd04ba 0x2de404580da806f 0x3ec15680e10392) (w 0x3a40fa82610022 0x15401b837b06fa 0x1e4401c809f0252 0x10e1a481fd016e))) (q (q (w 0x10cc62380330b25 0x4445d284f1005e 0xa423581850302 0xce3a480b70f22) (w 0x1d240fe81290086 0x2441068549026e 0x4dc0fe80b70006 0x2e92021c549000a)) (q (w 0xca022c0870876 0x10a019c0b7041a 0x1404f80df000e 0x14658980de8087) (w 0x4047d28fed0281 0x3ddc0228bc500a2 0x10c090809304fa 0x10e0028129000e)))) (q (q (q (w 0xc7417b80fd0051 0x27c3a180df003a 0x14333800703fa 0x169c168852c8053) (w 0xd24333837b05fa 0x1ce4067875e808b 0x65c0d084d709b6 0x1c001800b033a)) (q (w 0x48402280948017 0x14633385c4808b 0xbf4172815b06fd 0x23c005804500a2) (w 0x1402180290242 0x3a4363400b800e 0xd240484029813e 0x4243634037806e))) (q (q (w 0xe4014803700ce 0x7400a81fd013e 0x1c00280030016 0x1540638018806f) (w 0x20ac416882307be 0xdf412e8c408033 0x6404680438692 0x7400a8007006e)) (q (w 0x1a400280030016 0x5c0c4400b800a 0x17444540178316 0x369c01382f28033) (w 0x3841b082b2804f 0x4ec7f68026806f 0x3f40268037010a 0x62c0c4801700fa))))) (q (q (q (w 0x6401c80b70066 0x1fc0fe81430006 0x1c00281290016 0x41431a81148033) (w 0x152400280190432 0x6600580a1000e 0x1f407e80270035 0x1b1a00dc18b0312)) (q (w 0x54014801b1f86 0xc04f807f0032 0x2c0a18005000e 0x9744fc8f388033) (w 0x50c0ac849506fa 0x6e00c80070016 0x1c03980b30021 0x6c0cb80e10112))) (w 0x460038019011e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,16174415905),(1,1884384),(2,1884342),(3,1925350),(4,131956496031856),(5,1884314),(6,12081004691),(7,123709554925713),(8,1117024664419713139),(9,1053928082429829146),(10,16175079457),(11,2147696647),(12,16644882603),(14,1499250),(15,16107044897),(16,128653329956890),(17,4464630034776950325280),(18,246),(21,1892535),(23,74961887331756809799344154),(24,74962256307204765497393206),(26,132502560841870),(29,2040039),(30,1474731),(31,127005405356167),(32,1892466),(33,74962293200719306161659936),(35,481939038346027019),(36,128655075541046),(37,15235260573),(39,128657961435190),(43,74962477632121349896224882),(47,1117024664016396320),(48,136355213688952),(49,12147990675),(51,12282405043),(52,2039991),(54,12148170899),(55,132506923147430),(57,12685058205),(59,1925291),(64,10537361547),(66,10537361555),(68,12617924778),(70,12617859226),(72,12617924762),(73,11946770586),(76,12282388594),(79,1417387),(80,1400971),(82,12282388627),(83,792663774342676502),(84,8633895950355446489142),(87,12685041835),(89,12684992669),(90,132506251927705),(94,123709823844512),(95,1085491220019650705),(101,123705595469969),(104,9150693078025170075783),(105,1117024664621424800),(107,11409768590),(112,1117024659453141020),(117,1053942376080605210),(118,1112517216568737962),(119,68727597850722),(123,66498779238556251163148428),(132,132503232209073),(134,16644169848),(135,1058472915824156810),(139,86322065752142),(145,846776797584769139),(146,15772123290),(147,15772041370),(149,819748601005752435),(153,12214255649),(154,16108052706),(156,12148097178),(157,11476811910),(160,100617327558790),(165,1058445979601313907),(174,131956429119584),(177,1117021358502322218),(180,15772434587),(204,15033663521),(243,563012083009577002),(245,100063879888925),(263,136355146301555),(268,16577388658),(296,544999333499256905),(340,819754100241612915),(347,66524816007218),(470,8560329705973458714759),(484,15705333875),(499,9150666010240131538977),(509,8855491064221560995900),(546,544971293066715168),(584,702628070041321532),(586,9150666053121085014076),(652,72846488553457116522037415),(676,15705358563),(684,132506252378321),(689,12081062060),(703,15503515783),(807,1108009767442727026),(854,563016481592983602),(886,136349911810081),(917,128650578493466),(922,1053922586415644778),(929,12081004715),(934,15033565217),(970,123709890822301),(1005,68727195131983),(1079,9150593966938469621810),(1177,130307833036972),(1190,563016481593065532),(1208,131953543487632),(1213,1053968764360220736),(1261,43432856961041),(1306,3758546994),(1331,7718240278),(1337,7718125594),(1343,3691249693),(1409,136351656902713),(1428,58830449516621),(1537,9113745542284175786150),(1571,128651182596171),(1591,8892393607393635139616),(1613,63229099892762),(1621,15235186860),(1667,12215058455),(1763,284756435243629658348332335110),(1808,1085496168627544240),(1896,11409866767),(1900,68727194492954),(1912,10469998625),(1916,8633724795425248198672),(1920,9664315425),(1926,10469924942),(1979,1053968764360048690),(2002,11812552870),(2015,96768433021074),(2016,11409866894),(2017,16174686353),(2038,12282290311),(2041,9731956871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2452350 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x3fb400dced10315 0x2040098f0c804f 0x640a180270282 0x1400380110016) (w 0xbc3568c468027 0x4c7bb846b14e6 0x50c001801104fa 0x15a008c0070016)) (q (w 0x4410c80990c9e 0x640038549000a 0x371c02387468023 0x1f430f8b29006a) (w 0x62c320894d04a2 0x20cc41a897b002e 0x1ebc4158827105a 0x740a183490086))) (q (q (w 0x4400a800b0112 0xc00280070032 0x2940848fbe8007 0x64008800300ce) (w 0x14034800b000a 0x1653f80308007 0x7aa003ca7f0fe1 0x384002800706c2)) (q (w 0x1e039803c800b 0x2e0938091000a 0x12540cb800701c1 0x49c04883490016) (w 0x208c0f38834800f 0x1c020400b905a 0x1fda003c0930006 0x25c2008c05f10de)))) (q (q (q (w 0x28d40538b030196 0xaa4002804f0226 0x1c13e80770022 0x58c15b804e800b) (w 0x4400280090016 0x1dc00381fd04fa 0x58c184800a800b 0x1dc0fe8a35003e)) (q (w 0x1c13e80050266 0x92002c0030082 0x8f47d280078aee 0x4ac09c8125001a) (w 0x260018005026a 0x4341fd84450061 0x1404680d70692 0x65c24840098012))) (q (q (w 0xd24655814b01c2 0x18409281350272 0xfec05983e68017 0x4ac1a4800d021a) (w 0x2c046813901ae 0xc0208009000a 0x201c05487f4800b 0x83c22284908013)) (q (w 0x2441a480730012 0x2e04f80770e86 0x363c581470041 0x1f3c43c802310c5) (w 0x20b43ed88228023 0x214c4ed875c8027 0x156403c80f6802f 0x5c0098c6f08a2))))) (q (q (q (q (w 0x1e545818d07017e 0x16741d64017816a 0x4c15b80088033 0x105c49940098022) (w 0x243ca801702fa 0xb14057827d0142 0x4ec107857f0032 0x141e4874300da)) (q (w 0x1dc005809f0006 0x3415b80488013 0x2c13e820f0012 0x18c3a1400980ee) (w 0x1d347e1803f0276 0x27c00480150332 0x1462004c0050006 0x158c084806f0bca))) (q (q (w 0xc00281270272 0x24049400b8012 0x940768e20801b 0x3404681390212) (w 0x2c0048003000a 0x3aa002c0030082 0x1dc004c0050286 0x13cc77c8f008017)) (q (w 0x57407080bd001e 0x6940d081970962 0x4cc089872b14ce 0x140a1800b0322) (w 0xfc09d400d80ee 0x6643a680851f86 0xc006800b002a 0x2e0018041000a)))) (q (q (q (w 0x5a40a180070035 0x2400180050016 0x25c40258122800f 0x2040b48fbf021e) (w 0x3ba004c003010a 0x4d477886ed0a7a 0x1c00580050012 0x45c64d87348013)) (q (w 0x360a180850102 0x340708ed91de1 0x34c3a6400d8286 0x3f040168ff31806) (w 0xf24006857f01a2 0x2c00280030012 0x3efa004c0070322 0x40cc8fc3010a))) (q (w 0x140038009002a 0xac00180410016 0x1803b0006 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h107 h109 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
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
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4046,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R u34 Z1924 34),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z304,Z4155,Z304,Z304⟩,Z1239,(R u34 Z2128 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z517 15),Z1397,(R u45 Z2337 45),Z3651⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1663 1) 34),(R Z2645 u119 119),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4065 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1075,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z383,Z1274,(R u43 Z2174 43),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R (R Z564 u79 79) u107 107),Z1436,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3799⟩,⟨(R u15 Z785 15),(R u43 Z1754 43),Z2690,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z194,(R Z4101 u126 126),Z194,Z194⟩,(R u82 Z1115 82),Z2027,Z2966⟩,⟨(R u1 Z414 1),(R u82 Z1316 82),(R u43 Z2232 43),Z3385⟩,⟨Z617,(R (R Z1495 u95 95) u125 125),Z2511,(R Z3900 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z2736,Z4008⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,(R Z2060 u103 103),(R Z3017 u126 126)⟩,⟨(R Z483 u2 2),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2273 u107 107),Z3545⟩,⟨(R (R Z668 u79 79) u109 109),Z1516,Z2594,Z3920⟩,⟨Z960,(R u45 Z1867 45),Z2779,(R Z4027 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4050 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,(R u98 Z1937 98),Z2904⟩,⟨⟨(R u15 Z315 15),Z4159,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1251,(R u98 Z2145 98),Z3113⟩,⟨(R u43 Z522 43),Z1401,Z2345,Z3692⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u34 Z1719 34),Z2653,Z3945⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4072 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1082 18),Z2011,Z2947⟩,⟨Z389,Z1285,(R (R (R u43 Z2192 43) u47 47) u171 171),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z584,Z1447,Z2463,Z3817⟩,⟨Z791,(R u43 Z1766 43),(R Z2697 u84 84),Z3984⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4108 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1126,Z2031,Z2972⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),Z2240,Z3489⟩,⟨(R u45 Z628 45),Z1500,(R Z2537 u97 97),Z3904⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z4012⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4143,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1202,(R u45 Z2070 45),(R u127 Z3055 127)⟩,⟨Z489,Z1371,(R u45 Z2294 45),Z3560⟩,⟨(R Z695 u142 142),Z1532,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3924⟩,⟨(R Z964 u84 84),Z1888,Z2795,(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1059,(R u98 Z1944 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,Z1260,(R u98 Z2154 98),(R Z3120 u128 128)⟩,⟨(R u43 (R u15 Z530 15) 43),Z1407,Z2370,Z3765⟩,⟨Z777,(R u98 Z1737 98),Z2664,Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4076 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2016,Z2958⟩,⟨Z400,(R u18 Z1293 18),Z2223,Z3321⟩,⟨Z604,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2470,Z3849⟩,⟨Z818,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2707,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4112 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,Z2051,Z2990⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2261,Z3496⟩,⟨(R u45 (R u15 Z633 15) 45),Z1504,(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),Z2757,(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,Z1212,(R u45 Z2083 45),Z3071⟩,⟨Z497,Z1387,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3604⟩,⟨Z715,Z1617,Z2624,Z3932⟩,⟨(R u18 Z972 18),Z1905,Z2859,(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,Z1955,Z2921⟩,⟨⟨Z353,(R Z4167 u126 126),Z353,Z353⟩,Z1267,(R u98 Z2161 98),Z3195⟩,⟨Z546,Z1418,Z2446,Z3774⟩,⟨(R u15 Z781 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2673,Z3956⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,(R u82 Z1108 82),Z2020,Z2962⟩,⟨Z404,(R u18 Z1303 18),(R u43 Z2228 43),Z3327⟩,⟨Z613,Z1478,(R Z2486 u128 128),Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4002⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4135,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1180 u95 95) u119 119),Z2055,Z3001⟩,⟨(R u65 Z449 65),Z1344,Z2267,Z3517⟩,⟨Z650,Z1510,(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨Z926,(R u45 Z1854 45),Z2768,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4151 u126 126),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1233 u84 84) u96 96),Z2117,Z3091⟩,⟨(R Z509 u66 66),(R Z1392 u95 95),(R u45 Z2332 45),Z3639⟩,⟨Z720,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2636,Z3936⟩,⟨(R u18 Z983 18),(R u34 Z1912 34),Z2878,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1044 u23 23),(R Z1929 u166 166),Z2897⟩,⟨⟨(R u15 Z305 15),Z4156,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1242,(R u34 Z2131 34),Z3099⟩,⟨(R u15 Z518 15),Z1398,(R u45 Z2339 45),Z3670⟩,⟨(R u15 Z726 15),(R u34 (R u1 Z1666 1) 34),(R Z2646 u119 119),Z3942⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4067 u96 96) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z384,Z1277,(R u43 Z2179 43),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z565,(R (R Z1441 u84 84) u96 96),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3800⟩,⟨(R u15 Z786 15),(R u43 Z1763 43),Z2694,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4105 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1119 82),Z2028,Z2968⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),(R u43 Z2233 43),Z3415⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2512,Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z4009⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4140 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1198,Z2064,(R u127 Z3045 127)⟩,⟨(R Z484 u2 2),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u45 Z2281 45),Z3546⟩,⟨(R (R Z670 u79 79) u109 109),Z1519,Z2597,Z3921⟩,⟨Z961,Z1868,Z2782,(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4051,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u15 Z318 15),Z4160,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1254,(R u98 Z2148 98),Z3117⟩,⟨(R u15 Z524 15),Z1403,Z2349,Z3725⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u34 (R Z1729 u2 2) 34),Z2654,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4073 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),Z2013,Z2948⟩,⟨Z392,Z1286,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3317⟩,⟨(R Z588 u140 140),Z1452,Z2465,Z3823⟩,⟨Z796,Z1769,(R Z2699 u84 84),Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4109 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2033,Z2977⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),Z2242,Z3491⟩,⟨(R u15 Z630 15),Z1501,(R Z2538 u97 97),(R Z3906 u103 103)⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z2753,Z4013⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,(R Z1203 u23 23),(R u45 (R u43 Z2076 43) 45),(R u127 Z3057 127)⟩,⟨Z491,Z1375,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3561⟩,⟨Z701,Z1534,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3925 u96 96)⟩,⟨(R Z966 u84 84),(R (R (R Z1899 u97 97) u103 103) u109 109),(R Z2800 u126 126),(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4058,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,(R u98 Z1948 98),(R Z2911 u128 128)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4164 u126 126),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1262,(R u98 Z2157 98),(R Z3122 u128 128)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1411,(R (R Z2380 u109 109) u126 126),Z3769⟩,⟨(R u15 Z778 15),(R u98 Z1739 98),Z2665,Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4077 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1095 18),Z2017,(R Z2959 u125 125)⟩,⟨Z401,(R u18 Z1296 18),(R u43 Z2224 43),Z3323⟩,⟨Z606,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2482 u128 128),Z3854⟩,⟨Z821,(R (R (R Z1798 u97 97) u103 103) u107 107),Z2710,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4113 u103 103) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1176 u95 95),Z2052,Z2991⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2262,Z3498⟩,⟨(R u45 (R u15 Z634 15) 45),Z1506,(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2761,(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z288,Z4148,Z288,Z288⟩,Z1218,Z2100,Z3085⟩,⟨Z498,(R Z1388 u95 95),Z2329,Z3613⟩,⟨Z717,Z1618,Z2629,Z3933⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z2871,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,Z1959,Z2922⟩,⟨Z356,Z1268,(R u98 Z2163 98),Z3196⟩,⟨(R (R Z560 u79 79) u107 107),Z1423,Z2448,Z3793⟩,⟨(R u15 Z782 15),Z1746,Z2678,Z3957⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,(R u82 Z1109 82),Z2021,(R Z2963 u125 125)⟩,⟨Z405,(R u18 Z1305 18),(R u43 Z2229 43),Z3328⟩,⟨Z614,Z1481,(R Z2487 u128 128),Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4005⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1181 u95 95) u119 119),Z2056,Z3007⟩,⟨(R u65 Z450 65),Z1355,Z2268,Z3521⟩,⟨Z652,Z1513,(R u98 (R u82 Z2583 82) 98),Z3916⟩,⟨Z937,Z1855,Z2773,(R (R Z4022 u23 23) u103 103)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4152 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1234 u84 84) u96 96),(R u34 Z2119 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R Z510 u66 66),(R Z1393 u95 95),(R u45 Z2333 45),Z3641⟩,⟨Z721,(R (R (R Z1629 u31 31) u64 64) u160 160),(R Z2641 u119 119),Z3937⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1046 u23 23),(R u98 Z1932 98),Z2898⟩,⟨⟨Z307,(R Z4157 u126 126),Z307,Z307⟩,Z1247,(R u34 Z2134 34),Z3111⟩,⟨(R u43 (R u15 Z519 15) 43),Z1399,Z2341,Z3689⟩,⟨(R u15 Z729 15),(R u34 (R u1 Z1668 1) 34),Z2647,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4070 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1077 18),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z386,Z1280,(R u43 Z2185 43),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z572,(R (R Z1442 u84 84) u96 96),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3813⟩,⟨(R u15 Z787 15),(R u43 Z1764 43),(R Z2695 u84 84),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4106 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),Z2029,Z2969⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),Z2235,Z3417⟩,⟨(R u15 Z621 15),(R (R Z1497 u95 95) u125 125),Z2513,Z3902⟩,⟨(R u18 Z887 18),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z4010⟩⟩,⟨⟨⟨Z244,Z4141,Z244,Z244⟩,Z1199,(R u45 (R u43 Z2065 43) 45),(R u127 Z3049 127)⟩,⟨Z486,Z1369,(R u45 Z2283 45),Z3553⟩,⟨Z671,Z1521,Z2604,(R Z3922 u23 23)⟩,⟨Z962,(R u45 Z1872 45),Z2783,(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4053 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z323 u23 23),(R Z4161 u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1256,(R u98 Z2151 98),(R Z3118 u128 128)⟩,⟨(R u43 (R u15 Z525 15) 43),Z1404,Z2355,Z3742⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z1735 98),Z2655,Z3947⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4074 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),Z2014,Z2952⟩,⟨Z396,Z1288,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3318⟩,⟨(R Z590 u140 140),Z1453,Z2466,Z3847⟩,⟨Z814,Z1782,Z2700,Z3986⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4110 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1158,Z2034,Z2978⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),Z2243,Z3493⟩,⟨(R u45 (R u15 Z631 15) 45),Z1502,(R Z2539 u97 97),Z3909⟩,⟨(R u82 Z903 82),(R u98 Z1838 98),Z2755,Z4014⟩⟩,⟨⟨⟨Z276,Z4145,Z276,Z276⟩,(R Z1205 u23 23),(R u45 (R u43 Z2077 43) 45),(R u127 Z3062 127)⟩,⟨Z492,Z1381,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3582⟩,⟨Z706,(R (R Z1548 u96 96) u126 126),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3928 u103 103)⟩,⟨(R Z967 u84 84),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z2804 u126 126),(R (R Z4033 u23 23) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4059,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1064,(R u98 Z1949 98),Z2912⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4165,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1264,(R u98 Z2158 98),(R Z3123 u128 128)⟩,⟨(R u43 Z532 43),Z1412,(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),Z3771⟩,⟨(R u15 Z779 15),(R u98 Z1740 98),Z2670,Z3954⟩⟩,⟨⟨⟨Z139,(R (R Z4078 u96 96) u126 126),Z139,Z139⟩,(R u82 Z1103 82),Z2018,(R Z2960 u125 125)⟩,⟨Z402,(R u18 Z1297 18),(R u43 Z2226 43),Z3324⟩,⟨Z611,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2484 u128 128),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4133,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),Z2053,Z2994⟩,⟨(R u65 Z446 65),Z1341,Z2265,Z3500⟩,⟨(R u45 Z637 45),Z1507,(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z1850,Z2762,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z289,Z4149,Z289,Z289⟩,Z1224,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3086⟩,⟨Z501,(R Z1389 u95 95),(R u45 Z2330 45),Z3632⟩,⟨Z718,Z1620,Z2630,Z3934⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2872,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4063,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1072,Z1962,Z2932⟩,⟨(R Z378 u136 136),Z1271,Z2166,Z3197⟩,⟨(R (R Z561 u79 79) u107 107),Z1424,Z2453,Z3794⟩,⟨(R u15 Z783 15),(R u43 Z1751 43),Z2679,Z3958⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4097,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u82 Z1113 82),Z2025,(R Z2964 u125 125)⟩,⟨Z406,(R u18 Z1306 18),(R u43 Z2230 43),Z3375⟩,⟨Z615,Z1490,Z2488,Z3898⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2732,Z4006⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,Z2057,(R Z3013 u126 126)⟩,⟨(R u65 Z452 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2269,Z3524⟩,⟨(R (R Z666 u79 79) u109 109),Z1514,(R u98 (R u82 Z2586 82) 98),(R Z3917 u126 126)⟩,⟨(R Z938 u23 23),(R u45 Z1860 45),Z2776,(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z300,Z4153,Z300,Z300⟩,Z1235,(R u34 Z2122 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z512,Z1394,(R u45 Z2335 45),Z3642⟩,⟨Z722,(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z2642 u119 119),Z3938⟩,⟨Z1023,(R u34 Z1917 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4049 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,(R u98 Z1936 98),Z2901⟩,⟨⟨(R u15 Z309 15),Z4158,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1248,(R u34 Z2137 34),Z3112⟩,⟨(R u43 Z521 43),Z1400,Z2343,Z3691⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1669 1) 34),Z2652,Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4071 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),(R (R (R Z1984 u47 47) u55 55) u167 167),Z2946⟩,⟨Z388,Z1282,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),(R u127 Z3258 127)⟩,⟨Z575,(R (R Z1446 u84 84) u96 96),Z2462,Z3816⟩,⟨Z789,Z1765,(R Z2696 u84 84),Z3983⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4107 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),Z2030,Z2971⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2239,Z3488⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1499 u95 95) u125 125),Z2525,(R Z3903 u96 96)⟩,⟨(R u18 Z898 18),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z4011⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4142,(R Z268 u2 2),(R Z268 u2 2)⟩,Z1200,(R u43 Z2067 43),(R u127 Z3051 127)⟩,⟨Z488,Z1370,(R u45 Z2285 45),Z3559⟩,⟨(R Z694 u142 142),Z1525,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3923⟩,⟨Z963,Z1875,Z2789,(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4056,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1058,(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z329,Z4162,Z329,Z329⟩,Z1259,(R u98 Z2152 98),(R Z3119 u128 128)⟩,⟨(R u15 Z529 15),Z1406,Z2368,Z3756⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1736 98),Z2656,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4075 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2015,Z2953⟩,⟨Z398,(R u18 Z1290 18),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3319⟩,⟨Z601,Z1455,Z2468,Z3848⟩,⟨Z816,(R (R (R Z1793 u97 97) u103 103) u107 107),Z2706,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4111 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1161,Z2037,Z2989⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),Z2249,Z3495⟩,⟨(R u15 Z632 15),Z1503,Z2541,Z3910⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2756,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z281,Z4146,Z281,Z281⟩,Z1211,(R u43 Z2080 43),(R Z3068 u107 107)⟩,⟨Z495,Z1383,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3602⟩,⟨Z713,(R (R Z1552 u96 96) u126 126),Z2623,Z3931⟩,⟨(R u18 Z971 18),(R (R (R Z1904 u97 97) u103 103) u109 109),(R Z2805 u126 126),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,(R u98 Z1950 98),Z2920⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4166 u126 126),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1265,(R u98 Z2160 98),Z3194⟩,⟨Z541,Z1413,Z2435,Z3773⟩,⟨(R u15 Z780 15),(R u98 Z1742 98),Z2671,Z3955⟩⟩,⟨⟨⟨Z141,(R Z4079 u103 103),Z141,Z141⟩,(R u82 Z1107 82),Z2019,(R Z2961 u125 125)⟩,⟨Z403,(R u18 Z1299 18),(R u43 Z2227 43),Z3325⟩,⟨Z612,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2485 u128 128),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3999⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4134,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1179 u95 95) u119 119),Z2054,Z2995⟩,⟨(R u65 Z447 65),Z1343,Z2266,Z3505⟩,⟨(R u45 Z638 45),Z1509,(R u34 (R u18 Z2561 18) 34),Z3914⟩,⟨Z917,Z1852,Z2767,(R (R Z4019 u23 23) u96 96)⟩⟩,⟨⟨⟨Z293,Z4150,Z293,Z293⟩,(R (R Z1229 u84 84) u96 96),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3087⟩,⟨Z504,(R Z1390 u95 95),(R u45 Z2331 45),Z3635⟩,⟨Z719,Z1623,Z2635,Z3935⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),Z2875,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4064 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1074,Z1971,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z380,Z1273,(R u43 Z2172 43),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R (R Z563 u79 79) u107 107),Z1430,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3797⟩,⟨(R u15 Z784 15),Z1752,Z2681,Z3959⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4099,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u82 Z1114 82),Z2026,Z2965⟩,⟨(R u1 Z411 1),(R u18 Z1308 18),(R u43 Z2231 43),Z3382⟩,⟨Z616,(R Z1494 u95 95),Z2499,Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2733,Z4007⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1196,(R Z2059 u103 103),(R Z3016 u126 126)⟩,⟨Z455,(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2271 u107 107),Z3525⟩,⟨(R (R Z667 u79 79) u109 109),Z1515,(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨(R Z940 u23 23),(R u45 Z1866 45),Z2778,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4154,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1236,(R u34 Z2125 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z513 15),Z1395,(R u45 Z2336 45),Z3644⟩,⟨Z723,(R (R (R Z1631 u31 31) u64 64) u160 160),(R Z2643 u119 119),(R Z3939 u126 126)⟩,⟨Z1032,(R u34 Z1922 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
