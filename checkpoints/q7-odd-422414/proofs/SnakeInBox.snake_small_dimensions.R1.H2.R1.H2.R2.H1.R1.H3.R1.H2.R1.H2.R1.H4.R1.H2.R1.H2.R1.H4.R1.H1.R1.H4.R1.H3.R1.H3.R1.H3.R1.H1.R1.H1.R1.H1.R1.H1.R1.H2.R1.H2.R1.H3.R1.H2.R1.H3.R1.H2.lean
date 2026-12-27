import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2404182 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15435874371) (lf 548871) (lf 548871)) (lf 58827831877675) (lf 123709085573265) (lf 134156258083004)) (node (lf 43433863553039) (lf 32439284441139) (lf 53332287332377) (lf 3391803)) (node (lf 5838659603) (lf 11658617006051033448476) (lf 123710025212113) (lf 3441003)) (node (lf 123705863938193) (lf 5302231115) (lf 1126029114627145898) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 128657893703776) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 118211795902611) (lf 3449251)) (node (lf 1187857) (lf 1482931) (lf 136903762026649) (lf 3293509)) (node (lf 1253401) (lf 614467) (lf 15436898466) (lf 3228021)) (node (lf 827437) (lf 7315529805) (lf 15839592656) (lf 12482723875))) (node (node (lf 110512261243017) (lf 15906218125) (lf 16443449557) (lf 3522847)) (node (lf 3422740499) (lf 12282290327) (lf 190221686292506) (lf 3424599)) (node (lf 221195) (lf 98530627489893313900199942) (lf 127558852821158) (lf 3506559)) (node (lf 56628003266567) (lf 43435743043599) (lf 16712114389) (lf 16644333688))) (node (node (lf 11476787339) (lf 96218677297294) (lf 122610110881991) (lf 3457327)) (node (lf 86321931657363) (lf 1414163272303001642) (lf 15101304989) (lf 3440993)) (node (lf 121506572230797) (lf 5973286983) (lf 15638012073) (lf 136349106503696)) (node (lf 1384489) (lf 999912930287337614) (lf 2056379) (lf 12214640694)))) (node (node (node (node (lf 1204359) (lf 123159127523406) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 14027432081) (lf 8658034785)) (node (lf 5301723143) (lf 3959873587) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 84023517546404981246148614) (lf 12685107373) (lf 123709890961617) (lf 3178861)) (node (lf 123156108116112) (lf 7181262859) (lf 15906726093) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 16643981413) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 1744981) (lf 3383707)) (node (lf 114908697059469) (lf 1548469) (lf 136903761928345) (lf 3342663)) (node (lf 119307280490633) (lf 1679561) (lf 893029) (lf 3375481)) (node (lf 1417379) (lf 14832738507) (lf 129757943038128) (lf 13825064995))) (node (node (lf 1138699) (lf 26941189316623) (lf 16443416725) (lf 3309861)) (node (lf 10134659219) (lf 12282306713) (lf 6510321749) (lf 3211609)) (node (lf 102814874558611) (lf 127007486189767) (lf 1908841) (lf 9663963152)) (node (lf 100617059377319) (lf 1504245711217672206) (lf 2039929) (lf 113261375242286))) (node (node (lf 13624500363) (lf 3288719377) (lf 972895731106496662) (lf 3211569)) (node (lf 117110136348821) (lf 103916399583387) (lf 15101321431) (lf 3162467)) (node (lf 8117288054694580748428) (lf 7047159881) (lf 1630362445917470794) (lf 95667712540696)) (node (lf 11879653543) (lf 44535523123217) (lf 16846332093) (lf 12482797626)))) (node (node (node (node (lf 1335443) (lf 136353267253326) (lf 1335443) (lf 1335443)) (lf 96218878664843) (lf 15101206673) (lf 3187075)) (node (lf 113809185431691) (lf 102816485367955) (lf 123709622509769) (lf 3440961)) (node (lf 118207768879239) (lf 851282596235411612) (lf 1013431976714764496) (lf 3285391)) (node (lf 417827) (lf 129206509461643) (lf 1941709) (lf 10469810204))) (node (node (lf 13355901063) (lf 4094042157) (lf 6241853525) (lf 3211543)) (node (lf 7674566190327676371080) (lf 16443154581) (lf 9150562459341049888920) (lf 3440975)) (node (lf 1946378259) (lf 1630279) (lf 56631493189671) (lf 3187075)) (node (lf 1482925) (lf 15906513101) (lf 203417436569682) (lf 15033172003))) (node (node (lf 2885902347) (lf 1360112928808026126) (lf 47834326425623) (lf 3260711)) (node (lf 10403111059) (lf 16711491737) (lf 6241755165) (lf 3440987)) (node (lf 102265051635850) (lf 118211393151111) (lf 13282196222757233557544) (lf 102264245534736)) (node (lf 100617059360903) (lf 122609573945543) (lf 1693423836756607064) (lf 126455514972206))) (node (node (lf 774704907479523466) (lf 11879702701) (lf 53332287348821) (lf 3326259)) (node (lf 1237015) (lf 1126003273486385306) (lf 1843297) (lf 3424615)) (node (lf 8117414157133615890572) (lf 13490512009) (lf 138004616011947) (lf 113259898847256)) (node (lf 11879653513) (lf 12396576851988690042896) (lf 16443613405) (lf 12483076154)))) (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 696403) (lf 3293443)) (node (lf 113811198697611) (lf 1482805) (lf 119311441666201) (lf 3178821)) (node (lf 819738705199775878) (lf 21475885116) (lf 1013430876934635680) (lf 3424627)) (node (lf 1466531) (lf 5436448843) (lf 15906709713) (lf 11677319203))) (node (node (lf 92919001325703) (lf 12685025453) (lf 14832804051) (lf 3408159)) (node (lf 7674638256168252833928) (lf 170427993702422) (lf 6241804315) (lf 3211601)) (node (lf 3959660571) (lf 56630687948871) (lf 1612345298024710182) (lf 3383707)) (node (lf 56628003282983) (lf 8707854109071898132620) (lf 2007157) (lf 15436374118))) (node (node (lf 10403029131) (lf 792729753094504590) (lf 1540278906820018198) (lf 3309867)) (node (lf 14161240211) (lf 1531963) (lf 15101305045) (lf 3178845)) (node (lf 10478164998020038606860) (lf 1035945575462789254) (lf 136904835915977) (lf 123154966773776)) (node (lf 6715398561535624495238) (lf 999913480378728646) (lf 16712114393) (lf 12214362166))) (node (node (lf 1140973579) (lf 11879686289) (lf 53332287348761) (lf 3473719)) (node (lf 3691192343) (lf 4094124077) (lf 1585337444088905816) (lf 3228009)) (node (lf 19193315342) (lf 15638143177) (lf 1126029664987136170) (lf 126454038577176)) (node (lf 15637749897) (lf 123709085573321) (lf 137455329968348) (lf 13825065027))))) (node (node (node (node (node (lf 548883) (lf 15704342595) (lf 548883) (lf 548883)) (lf 32438747488267) (lf 14027448465) (lf 3129472)) (node (lf 3154239499) (lf 3691421747) (lf 66526963769417) (lf 3440955)) (node (lf 3691175943) (lf 103916399665309) (lf 123710025212065) (lf 3457387)) (node (lf 123705863905425) (lf 7181279307) (lf 1941613) (lf 95667980976156))) (node (node (node (lf 4765048839) (lf 136354475212896) (lf 4765048839) (lf 4765048839)) (lf 8633913991695816810658) (lf 14363033811) (lf 3482023)) (node (lf 10035389090457605750792) (lf 12685058227) (lf 136904298930377) (lf 3342661)) (node (lf 1261056275853262868) (lf 680003) (lf 15705333922) (lf 3309941)) (node (lf 827445) (lf 5436448781) (lf 15839592624) (lf 12483584058))) (node (node (lf 756688309946753158) (lf 1433647) (lf 14564368533) (lf 3178789)) (node (lf 5570224147) (lf 100617260679318) (lf 190221686226970) (lf 3473751)) (node (lf 483355) (lf 98531217785703672605851654) (lf 1044962122311188646) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 1504246261309063238) (lf 16712114357) (lf 100067235512366))) (node (node (lf 13624270987) (lf 1450033) (lf 118211661586583) (lf 3506479)) (node (lf 99516339626131) (lf 1414163272303001626) (lf 14832803997) (lf 3490145)) (node (lf 121508719763613) (lf 7047028807) (lf 136904835670185) (lf 85772107743256)) (node (lf 3288670247) (lf 1712209) (lf 16846250171) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 13825253454) (lf 1335431) (lf 1335431)) (lf 90067113590792198824411146) (lf 15101206729) (lf 1056889)) (node (lf 5301985295) (lf 3959840787) (lf 123709622509781) (lf 3277117)) (node (lf 100615582834835) (lf 12685107357) (lf 123709890961569) (lf 3244397)) (node (lf 123156108083344) (lf 99740291179273090748661770) (lf 15906726061) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 5973385299) (lf 3162383)) (node (lf 97317584773263) (lf 1482901) (lf 9150593986187843240136) (lf 3342667)) (node (lf 14563877013) (lf 1745097) (lf 958565) (lf 3424633)) (node (lf 1482915) (lf 15906480331) (lf 7852548179) (lf 13825761358))) (node (node (lf 1812062219) (lf 1360113478899417126) (lf 9003002018649834406036) (lf 3326245)) (node (lf 10403094675) (lf 16711606441) (lf 6510321741) (lf 3277145)) (node (lf 102814874558603) (lf 113812943986823) (lf 66527500755017) (lf 10939924496)) (node (lf 96218610196615) (lf 114912858300615) (lf 66528306077785) (lf 117659421818926))) (node (node (lf 86321394720907) (lf 3288670225) (lf 999917878962077846) (lf 3195187)) (node (lf 810733705035423890) (lf 846779546229620890) (lf 15101321423) (lf 3309923)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 1384615) (lf 53331750412305) (lf 16846266589) (lf 113262180548666)))) (node (node (node (node (lf 89070240874630) (lf 123159664394326) (lf 89070240874630) (lf 89070240874630)) (lf 129204361732267) (lf 8265082710607389065360) (lf 3195139)) (node (lf 96216999387271) (lf 102816619585683) (lf 136904298930391) (lf 3506497)) (node (lf 118209782161559) (lf 8657543217) (lf 1013431976714764448) (lf 3482023)) (node (lf 811043) (lf 113263389532298) (lf 1941677) (lf 126454307012636))) (node (node (lf 13356032135) (lf 11879686315) (lf 5973385237) (lf 3375385)) (node (lf 7674638247921714299016) (lf 1499191) (lf 9150593986187843141784) (lf 3457359)) (node (lf 1946378251) (lf 47834058006599) (lf 1612345848116297798) (lf 3219847)) (node (lf 98967590600866) (lf 14027432077) (lf 203417436569650) (lf 15033720928))) (node (node (lf 5033385995) (lf 97318524510351) (lf 1540279456911474758) (lf 3309863)) (node (lf 12013723795) (lf 100067639099544) (lf 53332555767837) (lf 3473755)) (node (lf 102264984453258) (lf 127007486173319) (lf 16712016103) (lf 9664225296)) (node (lf 127005875364007) (lf 114912858267791) (lf 1693423836756508760) (lf 128654538260526))) (node (node (lf 918828891648401546) (lf 97318524493969) (lf 66526426882133) (lf 3359031)) (node (lf 1677910035) (lf 1126002723126591642) (lf 53332555800657) (lf 3457383)) (node (lf 1812127759) (lf 14564335817) (lf 130307900137643) (lf 117657945423896)) (node (lf 15637815465) (lf 123709085573325) (lf 16443613373) (lf 126456320278586)))) (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 712787) (lf 3326211)) (node (lf 113811198697607) (lf 4094074931) (lf 136903762043033) (lf 3195205)) (node (lf 963870386017198226) (lf 175930450870320) (lf 1859683) (lf 3506547)) (node (lf 1859747) (lf 6241755211) (lf 15906709681) (lf 11678277678))) (node (node (lf 110511187370119) (lf 11879686285) (lf 16443416787) (lf 3440927)) (node (lf 1204243) (lf 170427993604118) (lf 6241738779) (lf 3244369)) (node (lf 3959644179) (lf 47834057990151) (lf 128108608643239) (lf 3408255)) (node (lf 56628540153895) (lf 1695823) (lf 8121131093) (lf 15704342563))) (node (node (lf 11476770955) (lf 96768768688294) (lf 122610110882003) (lf 3359023)) (node (lf 14161436819) (lf 33539064487979) (lf 123709890928797) (lf 3244381)) (node (lf 121506840682651) (lf 1035945575865442438) (lf 136904835915945) (lf 9664503824)) (node (lf 8486285992611741450374) (lf 936862535504150670) (lf 16712016089) (lf 113261912113206))) (node (node (lf 1140973575) (lf 11879653521) (lf 66526426882121) (lf 3506487)) (node (lf 5838675991) (lf 4094124061) (lf 1585337444088905808) (lf 3309929)) (node (lf 157231907782670) (lf 15638012041) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 1400875) (lf 14027448521) (lf 137455329968316) (lf 14362001475))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981379) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 15101206733) (lf 2056415)) (node (lf 5301723147) (lf 3959857203) (lf 53332287234073) (lf 3473723)) (node (lf 5838659591) (lf 12685107381) (lf 123710025179345) (lf 3506539)) (node (lf 88521156264080) (lf 7181295691) (lf 1639370194458083372) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 15435874405) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 14228807826) (lf 3514795)) (node (lf 79724190736521) (lf 12148170901) (lf 123709622395033) (lf 3162439)) (node (lf 10268893333) (lf 811075) (lf 827491) (lf 3342709)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 15839396016) (lf 548899))) (node (node (lf 900812294115631238) (lf 26941189349415) (lf 16443482325) (lf 3195173)) (node (lf 3422773267) (lf 12282405017) (lf 190221015138330) (lf 3490135)) (node (lf 3959644179) (lf 98531217821732469624815622) (lf 127558852591782) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 1504246261309063182) (lf 16443416757) (lf 102266258800686))) (node (node (lf 11476885643) (lf 3288719405) (lf 999917878962176198) (lf 3522863)) (node (lf 99516339658901) (lf 1414163272302936090) (lf 14832738461) (lf 3514795)) (node (lf 121506572181645) (lf 5973352521) (lf 1117020816129196200) (lf 10200834072)) (node (lf 7046766631) (lf 53331750412365) (lf 16846332141) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 90068884478223274941366282) (lf 123709085524113) (lf 1056865)) (node (lf 81605370723237347941498886) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3350935)) (node (lf 118207768879251) (lf 12685058205) (lf 123709890896033) (lf 3309933)) (node (lf 319523) (lf 129206509478091) (lf 15906726093) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 6241820755) (lf 3244303)) (node (lf 114910844559503) (lf 2007221) (lf 8265118743802991411352) (lf 3359055)) (node (lf 7969714099905612644488) (lf 1745101) (lf 1892455) (lf 3449251)) (node (lf 1417385) (lf 13758980237) (lf 7852548147) (lf 14362001443))) (node (node (lf 2885804043) (lf 1360113478899417102) (lf 1761367) (lf 3162407)) (node (lf 12013707411) (lf 16711606425) (lf 6510321693) (lf 3359067)) (node (lf 85772310036618) (lf 127008023060679) (lf 66527500754985) (lf 95667175669776)) (node (lf 127005338443943) (lf 122609573945547) (lf 13872528070710125199448) (lf 123156980039726))) (node (node (lf 95118293082253) (lf 11215841098488869093392) (lf 999917328870719638) (lf 3277107)) (node (lf 954862087250813074) (lf 1126003273486450858) (lf 14967038159) (lf 3342691)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 15637749927) (lf 53331750395921) (lf 16846266557) (lf 117660227125306)))) (node (node (node (node (lf 1105927) (lf 14362124374) (lf 1105927) (lf 1105927)) (lf 102815948431499) (lf 1728595) (lf 3227907)) (node (lf 113809185431687) (lf 819754100241744018) (lf 123709622509721) (lf 3522881)) (node (lf 118209782145171) (lf 21475328048) (lf 1013431976714698912) (lf 3359091)) (node (lf 1368227) (lf 128656552321162) (lf 15906480301) (lf 128653330300956))) (node (node (lf 7305658333200028598407) (lf 12684992683) (lf 7852499029) (lf 3490077)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3490127)) (node (lf 3959660571) (lf 56630151028807) (lf 1612345848116297766) (lf 3416479)) (node (lf 1368103) (lf 15906611405) (lf 203417436438578) (lf 827427))) (node (node (lf 5033517067) (lf 97318524477583) (lf 1540279456911474710) (lf 3162411)) (node (lf 14161207443) (lf 136351657132200) (lf 53332555702301) (lf 3490139)) (node (lf 1286173) (lf 963883583378350214) (lf 15638257865) (lf 113259361976336)) (node (lf 127005338427527) (lf 122609573945487) (lf 136905641238745) (lf 136351119769646))) (node (node (lf 918828892453707914) (lf 11879702697) (lf 53332287348809) (lf 3408183)) (node (lf 47830433718291) (lf 1548349) (lf 70925010313297) (lf 3506535)) (node (lf 19193348118) (lf 15638077641) (lf 129207851638955) (lf 123155503644696)) (node (lf 1384585) (lf 14027448525) (lf 16443482301) (lf 128655343566906)))) (node (node (node (node (lf 4764852231) (lf 15033213024) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 5839151123) (lf 3350935)) (node (lf 783705509597364358) (lf 7852171315) (lf 136904298930389) (lf 3227973)) (node (lf 963870386017198214) (lf 21475885104) (lf 7181492323) (lf 3539315)) (node (lf 434211) (lf 7315497035) (lf 15906513073) (lf 12214255651))) (node (node (lf 92919001391241) (lf 15906250925) (lf 14295916693) (lf 3473695)) (node (lf 1543675923) (lf 1396146124410372118) (lf 5570650139) (lf 3359063)) (node (lf 221203) (lf 56630151012359) (lf 128108608413863) (lf 3441023)) (node (lf 30239724199943) (lf 44535523139599) (lf 8121131061) (lf 15704809578))) (node (node (lf 13624254603) (lf 96768768688270) (lf 119311441748167) (lf 3408175)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 15101305037) (lf 3318163)) (node (lf 86322065875085) (lf 1646665) (lf 16712016073) (lf 126453501706256)) (node (lf 8486322021408760414342) (lf 999913480378728590) (lf 136905574121688) (lf 117659958689846))) (node (node (lf 3154255887) (lf 797232803100295312) (lf 66526426882073) (lf 3522871)) (node (lf 47832447000599) (lf 4094074909) (lf 1585337444088873040) (lf 3342697)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 1126029664986939562) (lf 136349643374616)) (node (lf 32438747504683) (lf 114912858284177) (lf 137455329837244) (lf 15033172035))))) (node (node (node (node (node (lf 1138823) (lf 117661569302606) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 123709085556881) (lf 2048222)) (node (lf 3154239495) (lf 32439284424723) (lf 66526963769369) (lf 3506491)) (node (lf 5838921751) (lf 103916399599773) (lf 123710025179297) (lf 3539307)) (node (lf 123156108116120) (lf 5302214667) (lf 1941739) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 15704342629) (lf 13355786375) (lf 13355786375)) (lf 8633913990596238000266) (lf 14363025554) (lf 3547567)) (node (lf 97316511015053) (lf 16443154611) (lf 136904298930329) (lf 3211591)) (node (lf 10805780631) (lf 11953940565911115726914) (lf 860261) (lf 3252619)) (node (lf 1384611) (lf 14027432139) (lf 15570960560) (lf 1335363))) (node (node (lf 900812294652502150) (lf 26941189349391) (lf 14832803989) (lf 3260709)) (node (lf 5570256915) (lf 16711606453) (lf 1810525) (lf 3539287)) (node (lf 3959644171) (lf 118211393167559) (lf 127008761233574) (lf 85771570872336)) (node (lf 88859811120682653817520134) (lf 1504246261309030414) (lf 136355885252788) (lf 11677491246))) (node (node (lf 13624369291) (lf 3288719401) (lf 999917878962176150) (lf 3178801)) (node (lf 117108525703317) (lf 1414162721943142426) (lf 1008927826794610844) (lf 3539297)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 1925227) (lf 10939990040)) (node (lf 7046832169) (lf 53331750412361) (lf 16846332125) (lf 136351656640566)))) (node (node (node (node (lf 1335435) (lf 128656685744206) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 14027399313) (lf 3162371)) (node (lf 96216999387275) (lf 102816619602099) (lf 119311441764505) (lf 3375425)) (node (lf 100615582834823) (lf 12684992669) (lf 123709622460577) (lf 3342701)) (node (lf 352291) (lf 113813212455051) (lf 15906726061) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 136355146301546) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 7852433491) (lf 3457297)) (node (lf 6493974569610265067656) (lf 16443220149) (lf 9150593986187843240088) (lf 3408207)) (node (lf 1269787) (lf 14228750536) (lf 57731273482279) (lf 3539321)) (node (lf 1482921) (lf 14832771277) (lf 6644457523) (lf 14362632278))) (node (node (lf 5033287691) (lf 1360113478899384334) (lf 48934106587159) (lf 3211559)) (node (lf 14161191059) (lf 16711590041) (lf 6241820701) (lf 3391835)) (node (lf 102265051635858) (lf 127008023109831) (lf 13282128667113555558440) (lf 100065222246416)) (node (lf 127005875314855) (lf 114912858300559) (lf 1693423836756607080) (lf 11677769774))) (node (node (lf 112710479126669) (lf 97318524526737) (lf 1777753) (lf 3309875)) (node (lf 954862087519248530) (lf 1126003273486450842) (lf 123160269340878) (lf 3408231)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 1630361895557480490) (lf 10201096216)) (node (lf 1450153) (lf 53331750363153) (lf 16846135485) (lf 123157785346106)))) (node (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 129205167038635) (lf 5839167571) (lf 3260675)) (node (lf 113811198713999) (lf 837768498751226002) (lf 136903762043081) (lf 3547567)) (node (lf 118209782145159) (lf 175930450870320) (lf 1013431976446263456) (lf 3391859)) (node (lf 1400995) (lf 1679437) (lf 15906480301) (lf 136349911810076))) (node (node (lf 84122371432583) (lf 15906218155) (lf 14564368595) (lf 3359007)) (node (lf 7674638256168252850312) (lf 170427993702438) (lf 6241804363) (lf 3539279)) (node (lf 237595) (lf 56630687899719) (lf 1612345848116068390) (lf 3359103)) (node (lf 30239724216359) (lf 15906480269) (lf 203416228479026) (lf 15435874339))) (node (node (lf 9597722763) (lf 96218744414351) (lf 1540279456911376406) (lf 3244331)) (node (lf 12013756563) (lf 136351522816152) (lf 12839366271999003951132) (lf 3539291)) (node (lf 10478164998020038606868) (lf 1035941177416278150) (lf 15638257833) (lf 117657408552976)) (node (lf 127005875298439) (lf 122609439662223) (lf 16712114409) (lf 102266795671606))) (node (node (lf 1171471) (lf 11879702673) (lf 66526963769431) (lf 3424567)) (node (lf 1677910023) (lf 4094124085) (lf 12987084341976316444752) (lf 3211625)) (node (lf 19193348110) (lf 14027399305) (lf 1126029664987136202) (lf 10201374744)) (node (lf 1908905) (lf 114912858316945) (lf 15906611389) (lf 136351925076026)))) (node (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 679955) (lf 3416479)) (node (lf 927820697673220230) (lf 7852236853) (lf 123709622493337) (lf 3260741)) (node (lf 963870385950048390) (lf 581699) (lf 106993846205060452603936802) (lf 3195253)) (node (lf 827433) (lf 6241787981) (lf 15638077617) (lf 12215148598))) (node (node (lf 110511187435657) (lf 15906349229) (lf 14832836821) (lf 3490079)) (node (lf 1812127763) (lf 12282388647) (lf 190221686292554) (lf 3408215)) (node (lf 3959644171) (lf 56630687883271) (lf 127558852821190) (lf 3473791)) (node (lf 56628540203047) (lf 44535523106831) (lf 13724918087123332661300) (lf 16643981347))) (node (node (lf 10403045515) (lf 96768768655502) (lf 119311441748119) (lf 3440943)) (node (lf 1220629) (lf 32439015923739) (lf 123709890863261) (lf 3375457)) (node (lf 121506572230805) (lf 5436416071) (lf 16712016041) (lf 128652524994576)) (node (lf 8486322024707295297670) (lf 999913480378695822) (lf 2056427) (lf 123157516910646))) (node (node (lf 5301739535) (lf 1466419) (lf 66526963769429) (lf 3359035)) (node (lf 3691175955) (lf 4094009373) (lf 123710025212121) (lf 3391851)) (node (lf 123705863938201) (lf 1663051) (lf 9224435015574619766954) (lf 10469269532)) (node (lf 58827026571307) (lf 15101206735) (lf 137454792966332) (lf 827459))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20c618f83250a65 0x20ce0c681930a69 0xf7241ac373065d 0x18da41bc3e106d6) (w 0x20ee34788398e72 0x1cb432f483d82ea 0x20fe24387788cbf 0x5d2420c7390d1d)) (q (w 0x21163fb88438286 0x1a521fbc3f707b9 0x211e18e86958c4e 0x20fe416883f103d) (w 0x18fc18e86250d25 0x212e396872a9093 0x213618e85cf0d22 0xcba427c1430fdd))) (q (q (w 0x1ce432d44998932 0x214e41c872890a3 0x1cac42ac72d0dc1 0x215e2e884fd0e57) (w 0x180a42cc8390dbd 0x1cda42dc6290e6e 0x180c36f885d8e72 0x19fa430c4fd10bf)) (q (w 0x188c379467f8e72 0x1d72432c53910c7 0x2174394486780fa 0x21a6420865a90bb) (w 0x20d2435c02907bd 0x21be1ef886d874e 0x1902438c38f065d 0x86c13048738c4e)))) (q (q (q (w 0x21de0df824a90eb 0x93409781fb05e1 0x18a431b865b02ee 0x18de3a086028c53) (w 0x196e30186270e85 0x1c4c31e46418c82 0x41c42148798cc2 0x14e40da82c290f7)) (q (w 0x21fe0a1817690fb 0x932437c86f07c1 0x1a3c18e4881840a 0xdbc29e85649107) (w 0x169c1d885a28a7b 0xdac1b9846a910b 0xd5c1fa832e910f 0x21e40bb488986d6))) (q (q (w 0x223607c81789117 0x223e11a82370bf5 0x1682448c67f0d1d 0x10dc43648938b0e) (w 0x225e0e98540912b 0x177244cc5870aed 0x106c22c489b8aba 0x227e3d78012913b)) (q (w 0x1a4c371c6e50dc5 0x228e38986b29143 0x102c28b48a58e7e 0x22a63068774914f) (w 0x198c35ac6e50d69 0x188631086769157 0x1b32456c85909f5 0x22be36f86cd8e72))))) (q (q (q (q (w 0x1a02458c6250d0d 0x22d631c88b38e6a 0x1fba458c8b10da9 0x18343f748b78616) (w 0x1ece3d980129173 0x1a8a3d1c7a30025 0x22ee32583270c3a 0x137426c83f9065d)) (q (w 0xf6245ec5130a2e 0x1cf430148bf869e 0x13741f985148e7b 0x22f4252849f065e) (w 0x196c33e48c189d6 0x230e26c832e8cb7 0x123c24c48c589ba 0x231e0e9825a8933))) (q (q (w 0x1982464c8a10635 0x340a748cb8c46 0xfcc197414f82a2 0x19ce39c867282a3) (w 0x1b02466c6250cf5 0x234631d88cf8e5a 0x1ce435e48d388ae 0x18ea46ac7290d7b)) (q (w 0x1e7c00948d78c42 0x2366389873e8f3f 0x199246dc6030cc2 0x233c35846658c4e) (w 0x237e0e982c291bb 0x1f9a470c2890579 0x238e3ef87dd08ee 0x18fa472c6bd0dbd)))) (q (q (q (w 0x23043ed46258c4a 0x1ebe3d781b29183 0x192a473c699064d 0x16d230ec1a50c3a) (w 0x98230fc61f0e2e 0x1784303464b80be 0x23ae274860691d3 0x23b6177806505d9)) (q (w 0x23be0ca81990585 0x19d2478c21b04b5 0xaf417188f39166 0x23de14482e291eb) (w 0x1ab247cc4eb0c0d 0x1b3a356c6df0e72 0x23f635f88fb8e6a 0x206a47fc41b0981))) (q (q (w 0x228c31e49018c16 0x205a482c3c71207 0x16442d249078aa6 0x183430588229213) (w 0x243643186c29217 0x93c32fc65f0ced 0x243e2f686068cef 0x1984311863d02f1)) (q (w 0xf64031809c8cc3 0x234c0bc491187be 0x245639686b09227 0x1cda48bc1d304c1) (w 0x2106301831b1082 0x24663f982fb0f25 0xbc248dc84902f1 0x192e30282190c96)))))) (q (q (q (q (q (w 0x4a3cdc79b0025 0x57c07748ef91de 0x4a48ec0cb088e 0x147441047ab8f56) (w 0x248615280ee923f 0x972491c1370f1d 0x249e04c89258432 0x169a330c661049d)) (q (w 0x108423348899112 0x76a247c48f1253 0xdd42b241db832a 0x1e4a495c5a50b46) (w 0x1b943a0492d826a 0x5e231fc63f0e83 0xde42d3492f8c82 0x11dc3ea493186e6))) (q (q (w 0x8fc2be49338f96 0xd4c1ef4935846a 0x24e6134831c926f 0xe5249dc72d0e31) (w 0x1ce438a493d874e 0x24fe0d882d48e2b 0x174a4a0c1ef04f9 0xf8c1ef49438e52)) (q (w 0x251e15482ee928b 0x224417149498542 0xada4a5c3191123 0x1cc4307494d8cbe) (w 0x6940028643129f 0x81e0ff820712a3 0x16924a9c7350e2d 0x1cd4377495584c6)))) (q (q (q (w 0x21a418d47178e2e 0x183c0024869849a 0xdac1ac460f8c22 0x15ba308c3e107ba) (w 0x8cc11349578a3a 0x1a0439a865c92b3 0x1a0614482b88cbb 0x1a3c4adc2f50631)) (q (w 0x8143ea495d85de 0xfec197495f8fee 0x189e313868892c3 0x19e2290c19b0a41) (w 0xbcc3f746238c46 0x1602344c27f0512 0x16024b1c06500ce 0x174a4b2c06100c6))) (q (q (w 0x161c2bc49678e56 0x25ae2dc85b292d3 0x25b60da81fb04c1 0x17f24b7c44509cd) (w 0xada4b8c5b905ea 0x161c2fc497391e6 0x25de14485b692eb 0x171a4bcc5cb0b61)) (q (w 0x16e42fe497b8882 0x23cc170497d898e 0x25fe389870291e7 0xabc2fc49818d0a) (w 0x8e412e49838bfe 0x7a412e4985846a 0x188e31186f2930f 0xb924c4c2050ad9))))) (q (q (q (q (w 0x1bfa4c0c56d1302 0x262e33a86ff8e6a 0x1c024c6c3fb07bd 0x16c42b487190e5a) (w 0x263e31382e08e33 0x150a4c8c5550b41 0x98c2d34993836a 0x265e22285fe932b)) (q (w 0xd5a4ccc3ff0a21 0x266e236846706da 0xf82396c72d0de1 0x614289499d869e) (w 0xbc019846c933f 0x268e21f832e9343 0x26961d7888708ce 0x11aa4d3c34707b1))) (q (q (w 0x7cc2b24895912a 0xcba4d4c5a10b4a 0xc424d5c48b0922 0xd4423649ad8472) (w 0x26c632f824a935f 0x25524d9c4a3065d 0x9fc16149558b06 0x26de0d682d6936b)) (q (w 0x173a4dcc4390849 0xfe40a849bb8b72 0x26f61ff83d887f3 0xb0c4dfc1eb03b5) (w 0x1d9e3b380129383 0xc9c002894f0d31 0xa0414389508d33 0x69e0d380128503)))) (q (q (q (w 0x1092143c40b065d 0x22ec0d2494f886e 0x14541b985129177 0x271622085f89387) (w 0x17724e3c1390f19 0x1f43a749c983ee 0x234422a49cb8f86 0x273e42c84f8939b)) (q (w 0x18e24e8c0fb02e9 0x21742e847358e6a 0x217c27c485d8c06 0x274e47d873a90bf) (w 0x1a624eac603097e 0x15124ebc381070e 0xb924ecc37506d6 0x22d609a89d1116a))) (q (q (w 0x276e15c88d702f1 0x27762b782df0b6d 0x169a4dec4eb1379 0x239427e49df8aa6) (w 0x1cd436748e588ae 0x50c26188430d9f 0x107420b86988e6b 0x129424f832e882f)) (q (w 0x27862a485a6883b 0x278e18e85d304c6 0xa1a4d9c49d1365 0x4dc2614287880a) (w 0x1c4c36949e5870a 0xe142b784bf0e06 0x4c10881b28e07 0xcba4f3c1d5039a))))))) (q (q (q (q (q (q (w 0x27a649885a30b2a 0x27ae15382af05d9 0x21660bb885909f9 0x11a4f6c13502e9) (w 0x9605c80b5004a 0x27be276834f08d9 0x24424c3c98704c1 0xf724f8c3df0056)) (q (w 0x13e24f9c06700be 0x5da4fac4c1115e 0x22c31fc6030c7e 0x16c4372871a93ef) (w 0x1a3435549f98daa 0xe2e002838b0c36 0x1aae1c6858d0aed 0xae4466c8cd0d89))) (q (q (w 0x27f617787c493f7 0x5d446bc8d70571 0x1b0442a84f893ff 0x115446881788d83) (w 0x2806266885e90ab 0x1502469c8d302e9 0x13f2501c1cf0aae 0x1d043624a0587ce)) (q (w 0x281e22b87418c06 0x1e0a39dc73b0c05 0x282e2668a098616 0x1bca351c6a3064d) (w 0x1772379c60311b2 0x1b9436248d98b32 0x28360838a068d8b 0x180c17386270e85)))) (q (q (q (w 0x19f634b867c941f 0x1a5e30182b90e86 0x2846232803108cd 0x284e1ee802d07b1) (w 0x284a50ac02907c1 0x19f415e4a1787fe 0x28441ab84649433 0xf6450983589423)) (q (w 0x287624985109437 0x1e0a50fc72d0a65 0x41c0ba4a2182d6 0x289646c85109447) (w 0x156c513c1eb0a81 0x156c0e785409453 0x1a7634e83269457 0x14fc2a0803306a9))) (q (q (w 0x28be1a98546945b 0xb9a518c5530bb9 0x1b7c27d4a338286 0x1cde30187370e72) (w 0x130a39cc38d1435 0x44c25a4a358286 0xc9a51bc46508da 0x7942a846a18d42)) (q (w 0x284251cc5330a72 0x28243e24a3b8926 0x1b52504c143026e 0x1a41c946d58dca) (w 0x1bc251ec5790aee 0x131c2fc46f1922a 0x180c4e984c0922b 0x145421f851693a7))))) (q (q (q (q (w 0x290619c83c2947f 0x11924ccc4eb1331 0x154c2d04a43869e 0x22964528602948b) (w 0xf1a523c07f02ed 0x1c4c23586b30662 0x180c497873f01e2 0x24140bb46b380fe)) (q (w 0x1fc3a6490580fe 0x33606689209493 0x76214bc199052d 0x6540ef41d9832a) (w 0x148e0cd852283bf 0x88214ac1990529 0x65c1114221832e 0x89e0cb82268447))) (q (q (w 0x772112c1970449 0x13b445f41dd832a 0x24860cb8958917f 0x8324acc4e91439) (w 0x149c2a7420d831e 0x287630684fc8a9f 0x15421a2c31f0689 0x14ac2df45518a4e)) (q (w 0xa360c8828c8b7f 0x16120e1c18d0385 0x63c10545858a52 0x71e0c681c68417) (w 0xd0a0e2c18d0389 0xc7c1a04343863e 0x147e0c9851e8683 0x26ba247c10d091d)))) (q (q (q (w 0x13ac50b49af89da 0x22f627588bc942f 0xe2a4f3c19713cd 0x63c103438b8642) (w 0x275e19089d6840f 0x220a20bc323082d 0x186400248838c16 0x186e30d80048c33)) (q (w 0x12309c6130009 0x185c00246158c2a 0x185e32181a4800b 0x692321c6450349) (w 0x19240d246458c8e 0x191e34d8326834b 0x180a193c69f064d 0x1cfc30146498e86))) (q (q (w 0x18be389862e8c07 0x1ba231ac6e50c69 0x1cc4352469b8e62 0x18ae398862a8d3f) (w 0x1952326c7310c99 0x1ccc33546558e62 0x1a96399871e8cd7 0x190a309c7330c25)) (q (w 0x1ccc32346438e66 0x1b9639386f88c8f 0x1852374c7270e41 0x1c9c34e46158e4e) (w 0x194638886508d3b 0x1912002c7110009 0x1c4419346458e22 0x186636e8618864f)))))) (q (q (q (q (q (w 0x19c2350c6dd0d41 0x1a3430d46718d1a 0x6560ca80128c37 0x4a0d5c1ab0025) (w 0x65c009419b8336 0x6660cc8012832f 0x4a0d4c1a90025 0x1ee4009468d8f4e)) (q (w 0x1be63c080128dbb 0x4a388c7c10025 0x1d2c00947138f7a 0x2e00581b28027) (w 0x6ca007c00f0365 0xc9428f40118022 0x7b429e41b38a4a 0x14f648685328a3f))) (q (q (w 0xf2238fc46f0ba5 0x1c86262845902e6 0x180c47d88cf1146 0x2902393c73b0e7a) (w 0x23ec3574731870a 0x1cfe45982e28e67 0x1d0e007800b0331 0xc623a5c14313a1)) (q (w 0xed42d2478185f6 0x152c2a688ba8f4f 0x1ef603282248f73 0x1f0600480d51381) (w 0x5da486c85b0d1d 0x235422a4a418d9e 0x1cfc31c48d58ba2 0x292e09b8a228e7f)))) (q (q (q (w 0x5da526c5911351 0x29461e48a4f9206 0x294e31b86d513c9 0xf6452ac0630729) (w 0x40430d4a5787be 0x1cea52cc179020a 0x29241e24a5b91f6 0xc72524c3e30822)) (q (w 0x60428a4a5d921a 0x298626f840714bf 0x1f22531c1e70c39 0x29961bf8385117e) (w 0x3c008800b0f35 0x29a60fd89ea94cf 0x282403f8a4f0789 0x29ae03b8176949f))) (q (q (w 0x246a536c13713a1 0x8e413e4a6f820e 0x16842d285ff0aae 0x18940ba4a718b22) (w 0x107c4eb4a738c6e 0x29de26084c314eb 0xf0a53cc733097d 0x1a5418c4a7b8662)) (q (w 0x29fe09b89d294fb 0x29fa46ac0fd11a9 0x2a063e58a7f8836 0x12fc541c6d50de9) (w 0x2a161c283390a66 0xc62543c8eb0f95 0x1b3c2604a89921a 0xf22546c9d11517))))) (q (q (q (q (w 0xd641ef4a8f9146 0xe54548c063000e 0x274a54aca1b1527 0x11240b54a978836) (w 0x282409b85fd0f06 0x11ec2294a09825e 0x40408283c113ae 0x1b143128a7302ee)) (q (w 0x1cec47d84c50c6e 0x1e643e78a090783 0x4dc1e04a998852 0xa244ff4a9b8f06) (w 0x2a7618585fc93ff 0x105425b8a7b08c9 0x2a86078846a953f 0x1152551c02b0329))) (q (q (w 0x11bc07d86370d8a 0x106c24f8aa58ed2 0x1152553c48b0f96 0xbd45444aa981f6) (w 0x16c2556c5fd1557 0x1a8437d4aaf8b72 0x11f407d88549563 0x1f2454c832e9567)) (q (w 0x144c27487cb0836 0x2a9c3ea88c31332 0x161c51e4a99865e 0x2a6e0bf8a9a956b) (w 0x1e643e7847d0ed2 0x1e643e78a9a956f 0xc644b885d09537 0x1b1c35e86950e52)))) (q (q (q (w 0x2a6c3b48aa91573 0x26643e4841b156e 0x2aa609b863e9537 0x230c2148a9b150d) (w 0x1bdc2a74a87865e 0x25fc36146f78c86 0xce428e84530ad2 0x2ab254dc41b070a)) (q (w 0xcbc54c8a870882 0x1e6a543c7d51186 0x1fc5594a9980c6 0x18dc35a8a48955b) (w 0x2ace17d8a889493 0x273607d89cd13a1 0x177c3e983851491 0x2a1c30285110f92))) (q (q (w 0x2a9c46189991186 0x4bc0b54a49865e 0x230c2e08974950f 0x28b2553c32f1492) (w 0xce43e88ab78aa6 0x13a43e5841b0e4e 0x1f4c29183850c0e 0x2a9e3e48a49154e)) (q (w 0x2aee30d86a90685 0x2a9a55ec12f02e9 0x17042fc48f991f2 0x2afe20a8466954f) (w 0x1802560c58b0b45 0x14442e088d91556 0xcbc24e88f90c0a 0x17e2461ca491186)))))))) (q (q (q (q (q (q (q (w 0x101428c48f98b72 0x1f02524c8c3118a 0xabc2ff47c181b6 0x2b1620288c29587) (w 0x5fc3a68aad0ed1 0x133c2604aad8302 0x4dc39d83c111f6 0xabe15785c68783)) (q (w 0xf0655683c10f05 0x13a4267c7cb0836 0x1f3c4628ac50a22 0x29243ea87c90f32) (w 0x4bc13f82ee9493 0x2b1649d86d0955b 0x3b24fcc9f9097d 0x2b1e0b8816d0196))) (q (q (w 0x2752564c5490b41 0x164446149d5870a 0x17e415785fe9597 0x18142028514855f) (w 0x13741968acb055e 0x1a9c1a24acb9186 0x2b3e1d48576959b 0x2b462d182630635)) (q (w 0x2b4e2b4822f0b09 0x282c2ff4ad58ade 0x23e442e4a0b898e 0x14405f861a91f3) (w 0x1a8c1c2856d098a 0x12fc199833b0996 0x23ec37f845308aa 0xe1439e873b119e)))) (q (q (q (w 0x161c19787d30852 0x1f1c3e785830b22 0x741a24ad78f32 0x1340448698868b) (w 0xcc41e183c907ce 0x16ac2e685490a7e 0x1f4450484c5083e 0x15a42b6832f0a3a)) (q (w 0x1f1c3e785830b22 0x159c29183850f32 0x131c47c87d495b3 0x161c56c87d291f3) (w 0x23ec37f86b511f2 0x1cf439d86371096 0x132426584c70faa 0x217247cc7c90f9a))) (q (q (w 0x1c2c56a85ab8b56 0xe144ea84190d3a 0x217a56cc73b0dfe 0x15a247cc7cd11f2) (w 0x1f4c1c28adb8a3a 0x17fa56ec5830b0e 0xd1256fc4c712b6 0x15a41e283c30a3a)) (q (w 0x160c2c387d3070a 0x1a5437f86b515be 0x1a9c324873b0c6e 0x1f3c26584f30c8e) (w 0x11fc23b84830f8e 0x13941974ae18faa 0x2b962ff8ae389c6 0x279450484e30f05))))) (q (q (q (q (w 0xcbc3e983850986 0xc72271c5910b0e 0xf8c2d28a0984c6 0x1f242718ae789f6) (w 0x1cec47d86490d2a 0x1f2457086370dc6 0x1c3a271c7cd11f2 0x10fc4e248f98c3a)) (q (w 0x4bc09c89fc938b 0x2b8613c8a6693fb 0xaba56bc41b15ad 0x27742624ae9938a) (w 0x23ec1c28a3495d7 0x1a9c1a24aed8e76 0x13cc32383c50786 0x7a42d343458906))) (q (q (w 0xf0c2ab83e30a82 0x1194074833114ce 0x2a1c2624aef8896 0x2b5a543c415087a) (w 0x2a1c57787cb1266 0x1f4457684cd0f06 0x16442c98add065e 0x18142f285ed0bd6)) (q (w 0x1bfc31b86b5070a 0x17843e2873b11f6 0x2a1e2ef87d30a46 0xd1454f851d15d5) (w 0x1324265838509e6 0x15242e94a9f889a 0xcc41e183e30b42 0x50c2624ad788ca)))) (q (q (q (w 0x2a7c56b841515df 0x24ec1c287c70f9e 0x1bfc47d873d1096 0x2bb431b86b50e76) (w 0x2bb620d8aee95af 0x2a1c56b4af18f96 0x1f5439d88fb15e2 0x1f142ef87d3070a)) (q (w 0x2882543c6050bc2 0x1312510c12f0272 0xcbc2218a210b56 0x17b42f585910ad2) (w 0x1f142ef87d30b06 0x1cec37f88fb0bc2 0xf9456c45ab88de 0x1802510c4f707ce))) (q (q (w 0x168256bc44112b6 0x17340b885490766 0x18042dc897b0562 0xf8c4d44ad988de) (w 0x299c56884fd0aae 0x2b6417a830f061a 0x13343c18ad7065e 0x11bc2d58a21098e)) (q (w 0x1a5442586e3150e 0xe14324873d0c6e 0x1f3c27185df0fa6 0x1f243ea87cd0f8e) (w 0xcc420a846489c7 0x28860f181a48b57 0x11ac23280d50849 0x1a542c38ae6950f)))))) (q (q (q (q (q (w 0x29da568c7d30c92 0x4dc53981770032 0xfac3a6817d0f06 0x29de3cc87cf09f6) (w 0xd3456bc5550a7d 0x1f4428e8ad495b3 0x1cec37f84e315b2 0xe141dd85670a46)) (q (w 0x1cdc1f2869d0e16 0x121c3b48a7715a2 0x1f3c499848308fe 0x1b5431284f10f8e) (w 0x217c3ea86370dc6 0x29de2f1860689c7 0xd12568c11303b1 0x161c56e87d3070a))) (q (q (w 0x132426587c70f9e 0x2a7c3e2434588ee 0x18142ef85e10fa6 0x24ec37f834515be) (w 0x1cec35a86d50d2a 0x1f3c31b86490e7a 0x11bc27187d50f8e 0xf8c4f143459266)) (q (w 0x18dc37184e389fa 0x2b76291853e953f 0x1b8c34a884b09c5 0x138e31b86490e7a) (w 0x14fa1a2c3450faa 0xdac2d04adf869a 0xdd42d14af186de 0xd342a24af38b4a)))) (q (q (q (w 0xeb61d680b095eb 0x15a257bc0f102e9 0x1c2a57cc3a50736 0x187437e46e58dca) (w 0x2bf653e86e695f7 0x2bfe2a3836f0a81 0x2c0617983090449 0x1682564cac90a65)) (q (w 0xa8c14a4b0387c6 0x2c1e17982f1160b 0x224a456c8ad02e9 0xae2584c37306f2) (w 0x52c1784b0b84fe 0x1e6a587c21f161b 0x14523cdc111021a 0x41422c4b11850e))) (q (q (w 0x2c561c28aee9627 0x141e56585071491 0x114a58bc10513ad 0x85c1784b198672) (w 0xcac1b58a869637 0xcac1a68a86963b 0x2c7e58e8516869b 0x2b2a590c0f1157d)) (q (w 0x124458f49c39386 0x13843c18a7f0f96 0x1f344e184c7118a 0x212c38f49c3868a) (w 0x16442d085490e7a 0xd143e6850f0faa 0x1f341dd88c31492 0x217238fc9c3068a))))) (q (q (q (q (w 0x1f3c2674a498b72 0x1f541a287cd0f32 0x2c7428844cf9386 0x1f3438f84cf0922) (w 0x155429044cf868a 0x177c2c38893147a 0x1e0c2638a528e3f 0xd143e684cf09c2)) (q (w 0x294c38f87d294a7 0x133c46284dd0a1a 0xd143e683bb1386 0x1f441bc853e899f) (w 0x131c19883390a32 0x148c1c289d50e4e 0xca4205871f0fa6 0x1f2c20d83bb0a0e))) (q (q (w 0xd143e684cf09d2 0x13a43e5841b0782 0x1f543cc87cf099e 0xc621a2c3450f9a) (w 0x7621e0c85d12e2 0x16442fc44cf8066 0x1504267853e8a0f 0xb0c1508296899f)) (q (w 0x7bc5708412852f 0xcba4e1c5a30b42 0x12341974a538aba 0x156429f4acb892e) (w 0x15662ac8ade95c3 0x2b7e29f836d1459 0x12a625484a1065d 0x20d621f83af1069)))) (q (q (q (w 0x170c11c81ef14cd 0x25d42a985ff0b46 0x24d42ff4b1f8b0e 0x232427e4b238b1e) (w 0x168417a826307c6 0x161c2a985ff0b46 0x282457948c988de 0x2c9e16081d8964b)) (q (w 0x2ca62c783090bfd 0x2cae2e183050bf9 0xbc4596c0d70529 0x3ec4724b2f85da) (w 0x185c32a820a91cb 0x1cf449d85b09663 0x2cd614982c29667 0xa3c1774b37822a))) (q (q (w 0x4bc5394b398606 0x2cf65148a669677 0x177c2c7830f0bfd 0x15f41bf89f8967f) (w 0x299c51e82330a36 0x16e42e181ef075e 0x28c42d184c71126 0x177c2c38b1f0aa6)) (q (w 0x2d061a283bb0836 0x270c27d88a11649 0x131c2e183e3075e 0x2c7c2a98a310b42) (w 0x177c3e683bb0b0e 0x177c30349c3868a 0x2c960f785a2963f 0x2d162c38b438abe))))))) (q (q (q (q (q (q (w 0x8cc5a3c5c314cd 0xe9c1d485a512ea 0x2d142bb8a3d0af2 0x14845a4c5df0b0e) (w 0x270e1a283bb1386 0x230a5a5c23304f9 0x1f0a5a6c32b065a 0xb1c5a7c76901fa)) (q (w 0x158c5334b51859e 0x158e2c6858f1186 0x12fc447837f0afd 0x17e44e484c714ce) (w 0x177c5a885630bae 0xb445a745638836 0xdfc2624b4f8596 0x1e0c3e2857f0272))) (q (q (w 0x17fc59f8b29046a 0x1e0a2bfc58f0bbe 0x13842fa84c113fa 0x2d3c533857f098e) (w 0x17742dc85b504fe 0x158c20d85df16a2 0x1b1436a893b08b2 0x148419c86370e7a)) (q (w 0x270c20d8b410fa2 0x13a43594563868a 0x25641f184070e9a 0x2a1c1b788c3118a) (w 0x1f2c4e18b4d09d2 0x224a2b1c3450ac6 0x270c5a68563050e 0x15fe2f08a0a8ac7)))) (q (q (q (w 0x1ace186830f14cd 0x186a4e1c5530689 0x1f145758209083e 0x132c264857f0d46) (w 0x15bc3cc87c70f9e 0x82a4fec5690b06 0x14430c86590286 0x27f44ea84c3083e)) (q (w 0x15a419e8335045e 0x1f4428e85330ade 0x1cb449d86ff1386 0x18dc39e873b0daa) (w 0x1f4c1c287990f8e 0x282e2a487cd0ac6 0x29ea59ec5931679 0x29ee2d0853f07c6))) (q (q (w 0x17742e18b3d967a 0x16cc16d83189683 0x15fc3e285dd0b72 0x14742b4856f0b06) (w 0x24ec37f8b410fa2 0x1cf439d868f0d6a 0xe14291885b0c6e 0xd143e685630fa6)) (q (w 0x1ad459e4b4f9416 0x1f4c1c285230c6e 0x282c2ee85c30ac6 0x17841794b3d868a) (w 0x16cc13f82df0f8a 0x4bc0fd85dd0b72 0x24ec37f84c30ade 0x18dc39e873b0daa))))) (q (q (q (q (w 0x2d3c59e87d10a3a 0x1f4c1c283451416 0x13a45434a0b8ac6 0x2cf619883390f96) (w 0x270c31b86b51681 0x158c29187d3070a 0x1b942c24b41868a 0xd9c1d0822f1472)) (q (w 0xf0c29985690ade 0x1cec35a872d0dfe 0x147459e86370e7a 0x282c5a68b410fa2) (w 0x1f3c2b187d3070a 0x29d22b1c3450b92 0x2cfc3c146e58832 0x1802505c4c7099a))) (q (q (w 0x20d44644a758d66 0x270c2b183451126 0xf8c44948c98bbe 0x299c2cb8a7a967b) (w 0xd1456582c71456 0x18dc35a89c30ac6 0x158c1dd8ade94f7 0x2d0658f85231386)) (q (w 0xf0c5a7c3e30b4d 0x1504267833103d2 0x1ad45a08a7b0a7e 0x270c58f85230c6e) (w 0xe1458f87d294f7 0x118429f4a7b94f6 0x29ec464852315be 0x1f342b183bb1386)))) (q (q (q (w 0x163448a84f888c3 0x1b7c3e6846f1596 0x158c2ef85d510b6 0x106c58c48c9868a) (w 0xcd44fe84f8922b 0xe1428e8533067a 0x1f342a488c90fa6 0x1cb436a885b0dbe)) (q (w 0x1cec37f873d1276 0x18dc36289150f96 0x158c23784610fa2 0x1f3459e84fc9193) (w 0x158c237885b0dbe 0x13e43e648c99192 0x270e237885b0dbe 0xcd44fe4a7b8ac6))) (q (q (w 0x2c6628e8385067a 0x14e41f3801b13f9 0x29ec58c83c30792 0x23243e983850a3a) (w 0x1b54396893b0dfe 0x18dc39e873b0d6a 0x11863e684610fa2 0x1f2c20d84a71549)) (q (w 0x158c1a284610926 0x11863a08914868b 0x133a2b1c93b0e79 0x9e42d447419452) (w 0x17f435987829193 0x17f253dc4c7099a 0x3e40ba4aa5847e 0x2cf62c985fa9633)))))) (q (q (q (q (q (w 0x286a5a0c34f0a7d 0x14ca5a8c3d906da 0xcc43e88b538a3a 0x2d5e1ec88bf16ab) (w 0x11925acc33116a5 0x2d5620a8a4316aa 0xf745adc07710fd 0x2d7e0f188ba96bb)) (q (w 0x19a25b0c1430981 0x11aa334c26d0c86 0x12fa435c35110d6 0x2d565ab837f16aa) (w 0x181c2a485e50b41 0x1f4c5aa85490bba 0x1b541a287c9163e 0x2d5e39e872d0c6e))) (q (q (w 0x270c5ab83e30e6d 0x14842bb4b578f9a 0xf7403b8a5896c7 0xd143e487990f8e) (w 0x152419f853294b3 0x16e406285dd0c1e 0x2d9628e85b10b6e 0x16c42db829d0b7d)) (q (w 0x2da62e0832e96cf 0x1f441fa8a3107f6 0x239c3518a5916ca 0x1f3c58f87d30706) (w 0xd143e487990f8e 0x1cb4312847108ea 0xdfc42f873d1276 0x1b5425f84c100a6)))) (q (q (q (w 0x1692029c41b0c6e 0x2d962c58a5984f2 0x1f345ab80530f95 0xb343a040539386) (w 0x270e553832e8e83 0x22fc4358a9907bd 0x841a14a99869e 0x11aa553c45508a6)) (q (w 0x290c1a78a9901aa 0x2d5e499885e9533 0x177c197858d055d 0x2db62ef897496d7) (w 0x2dbe1958347150d 0x1da25b8c06107b9 0x11bc243846b0f36 0x1b4442585d28f37))) (q (q (w 0xcb451b8415097e 0x18c015839503b2 0xf7c532846f06f2 0x14c3ea8a99117e) (w 0x151c0f685490fa6 0x2c7c2918b41069e 0x13da368c3450f92 0x15243ea87cd12ce)) (q (w 0x2d04368805307c6 0xd143e48b1f0a46 0x1da40038ad089ef 0x11bc243879b08d6) (w 0x2d042a381ed09ee 0x14c3ea87cd069e 0xd143e48b1f0a46 0x13de02987cd16ae))))) (q (q (q (q (w 0x119a368c72b09f1 0x15a420a84bd15ee 0x26a42e585830b62 0x217c2378b6f16aa) (w 0x189428e83450f92 0x24ec39686370daa 0x1f4439d86ff0e7a 0xf8c27d44bd8faa)) (q (w 0x2d5c42d86df097a 0x191c35344bd8fa6 0x2c7c27b84bc8e57 0x139a029c0530f9a) (w 0x6ec29a44bd8656 0x4bc0bb44f78a9a 0x259e08381788f37 0xf7251bc3a91345))) (q (q (w 0xe341fb4a658722 0x22fc1d585a087ef 0xf6254cc3f50aa6 0xfd44b04ad1871a) (w 0x269e1fd89a692c3 0x183a39cc3290e71 0xcba5aac617018a 0x2d5e2c38b09138a)) (q (w 0x169a5b9c8470dcd 0x29541ef4b7583de 0x12aa52ac34f117e 0x295a5bbc329065a) (w 0x19b41464b79868e 0x1d062a9874096f7 0x216c34786df15cd 0x1a843914ae78b0e)))) (q (q (q (w 0x12fc5b3838316fb 0x18dc39d86d512a6 0x1da43a087d10a3a 0x24cc23a847108f2) (w 0x1f4c291885f08ee 0x1f1c3e7841b15ce 0xd143e484ed0f96 0x14ca029c0530f9a)) (q (w 0x75c5174ae786ce 0x75c1a98544945f 0x2e065ad83de96ff 0x1b7c31284fd07c6) (w 0x17843e2885b0c6e 0x181a5c1c3450f92 0x13b41a78b8309da 0x2e0e1a287c90f9a))) (q (q (w 0x13b423580d51485 0x2e0c3e54b85869e 0x168c0f485449707 0x177c2ff86b30aae) (w 0x3444f74b878b0e 0xe441104b8981b2 0x282c2bf85770af2 0x186a5c5c5df0b0e)) (q (w 0x14cc387841f0046 0x161457582090a6a 0x168411787c50a92 0x16442b4856f0afe) (w 0x1f1c1ec8a5706fe 0x1f4c28e84cb0f32 0x12ec53583dc8aff 0x16842c1856906fe))))))))) (q (q (q (q (q (q (q (q (w 0x15fc19885330a92 0x254c39684fd07c6 0x1b7c31286d50dfe 0x216c31b873b0e7a) (w 0x14845c587d30a3a 0x1f2c2768b830fa2 0xd143e480530f9a 0x2bae1a78b8694d7)) (q (w 0x2bac5c1c5211715 0x131c3e684cd0f06 0x2bae1a287c900a6 0x11ac0f6802f164d) (w 0x13b41a785470a7e 0x236453a4b2788de 0x27f253ac5c11392 0x2bdc25d817900f6))) (q (q (w 0x1f54241846b01e2 0xfec3a6832f14ea 0x131c2bf840307ea 0x11bc27684cd0f06) (w 0x2b522bfc7d30a3a 0x28e42e585b1096e 0xda435086fb0e1a 0x1cb42bf83310a66)) (q (w 0x189436a86ff12a6 0x147431b873b0e7a 0x1f4c2918b270fa2 0x1f3c3e58a6b15d6) (w 0x132c1a287c90f8e 0x15fe3e680530992 0x28e6473869f154d 0x174a535c2f50635)))) (q (q (q (w 0x212c2298a3906c6 0x29d636f86e10d7a 0x168c34a826314d5 0x1acc2d885570e3a) (w 0x25d428d85ff0b72 0x1e0c2638b8b0b0e 0x106c3e68053099a 0x177c1a287c90afe)) (q (w 0x14c1a287c91706 0xb1c0ec4ad58f9a 0x16840f4823d14ce 0x1b8427e83e30b4e) (w 0xcc41a98453119e 0x2bae2a9853f0a82 0x16443598a490c01 0x148c29f8a570aae))) (q (q (w 0xdfc5ae4af78faa 0x21cc47d8143098a 0xcc422986c70d7e 0x131c2f087c515ee) (w 0x14c57584cd0f06 0x15fc20d8ad50a46 0x2bde1a287c90f9a 0xabe1968591055d)) (q (w 0x29ec53585571329 0x1a5442e85b90bfa 0x295c19884530d8e 0x1f542638af7055e) (w 0x2b54291805315d6 0x1f243e6857f0836 0x29d427e4995868a 0x14b43e387cf07c6))))) (q (q (q (q (w 0x29d63e48aeb0faa 0x171457bc59314cd 0x1acc53d832f0bfe 0x1e0c26385570aaa) (w 0x17145334b27899a 0x7a411e832f14f6 0x169c2d085410692 0x18141578b270a7e)) (q (w 0x1f245758a75132a 0x132426584c7068a 0x15fc20d87cd00a6 0x186a4cacad50a46) (w 0x30435189fd0712 0x114c2db8021066e 0x1b5437f895308aa 0x147431b873b0d8a))) (q (q (w 0x2b543e989950fa2 0x132c3cc87c70f9e 0x106c3e680530992 0x2d1c53d47998afe) (w 0x1d024cac5df1416 0x14c16889950a46 0x2e2c3e447418f9a 0x265602987cd068a)) (q (w 0x147439d895316cd 0x1f4429089950fa6 0x1a843b487230e82 0x11dc499847508f2) (w 0x15fc226841b0f32 0x1f1c3e784cb0992 0x2b82029c0530f9a 0x7a40ec457f8692)))) (q (q (q (w 0x1e665be8b668e83 0x173a3e7c3b1065d 0x106c22a4933853e 0x27f620d8452932b) (w 0x215607d841b10a9 0x282e25f88fd08b1 0x151c4f8c0ab13e1 0x29ee45882e494eb)) (q (w 0x210256ac8c516d5 0x98c2ea860105ea 0x23142c885a50b42 0x2d341fc84a31366) (w 0x2b861a287c900a6 0x13ac1a78a7507bd 0x29d65a683f90b4a 0x6c411c85c70c01))) (q (q (w 0x29d4258818304fa 0x16942d089a903e6 0x2b542c885150a46 0xfe427588c3118a) (w 0xd143e48053169a 0x2c2452b48c395c2 0x230c53ac32906da 0x14c5a683f909d6)) (q (w 0x1a8a461c3450f92 0x19c614e828d0ce2 0x23142638b6f1501 0x230c28884e10f06) (w 0x1f242758b4d07f2 0x1682029c053068a 0x170c2fe43458bb6 0x230e30687cc87f3)))))) (q (q (q (q (q (w 0x2a062fc88350bb9 0x145c28a84a31189 0x142c2c685f895c3 0x142e2ef89b30baa) (w 0x276a575c3391209 0x29e43984b0981f2 0x147429e4a79870a 0x1f443e98339122a)) (q (w 0x16842a485530a16 0x26cc24985910f96 0x17c42ee450b88de 0x23142ae85a10a7b) (w 0x1f24570850b0a22 0x182c3ea450b9186 0x142e029850b164f 0x101402989b3164d))) (q (q (w 0x1f4c1c28a4e968f 0x166430085f90bbe 0x10443a683e30f92 0x1d3614385c109b2) (w 0x1772527c6b50e09 0x2c9c14385c10e9a 0x14c461850b168e 0x4dc52089e48a17)) (q (w 0xb92520c07f0e9b 0xdfc5054b478c4e 0x2d7633e82ba969b 0x2dae19783b50b41) (w 0x14a311c6230a65 0x4e44e64b7d8c1a 0x178435987c50f06 0x7cc2ea85f90c02)))) (q (q (q (w 0x106c2c885a50b42 0x23141f987cb0ed2 0x128c4d98493094e 0x11bc5be87cd0a16) (w 0x2d32359c053164e 0x106c3b483dd01f6 0x1f2c4a081830156 0x295c2c98331068e)) (q (w 0x157444985a10b4e 0x2314263850b117a 0x1f34359851109ba 0x1ace0298b2716fa) (w 0x1aca3b4c28911e9 0x2df43e6850b07fe 0x1ace2a9853e8a17 0x1c8a3c1c3f31365))) (q (q (w 0x17542d047c58c32 0x27362c885f911eb 0x13fc3028b4d9366 0x142c02988c30a0a) (w 0x1c82461c053164e 0x1bd435a86c50daa 0x1f4c1c2851d0a66 0x148419c8b490836)) (q (w 0x1f242a485530fa2 0x1f3427487cb09d6 0x142e28580530c1a 0x169c2d081ef15ed) (w 0x17742e085c3050e 0x14c30687cd0a16 0x14e0298b271186 0x15aa285c12b02e1))))) (q (q (q (q (w 0x4e4260472183f6 0xbc06a81948f9b 0x1f4e1a8846a8fa3 0x230e266830b0f09) (w 0x93257bc2fb15f9 0x106c4fa4afd83f6 0x2c9e37384fa93eb 0x21ba5a4c1fb04b9)) (q (w 0x26bc1a8846b086e 0x2e0e243885e96fb 0x2e1e09d813f0c35 0x2e2e13282670c2d) (w 0x2e3609e81410c31 0x2e3e26f84db065d 0x24225c8c2f70631 0x99c0d249098812))) (q (q (w 0xa8c1794b9384ca 0x3c3cf4b9585e2 0x13642ff4b978022 0xac12a87409733) (w 0x2e5e0058b968e83 0x9725cdc09304bd 0x86c1784b9d84ee 0x167412e4b9f8bc6)) (q (w 0x2e8e138825c9743 0xf8256ec55315b9 0x7741304ba58132 0xa8c2fe4ba7930e) (w 0xe2e027838a8547 0x248612f892104c1 0x244a5d4c5e10bfd 0x9dc12f491381f6)))) (q (q (q (w 0x2eb60e685409757 0x22be27c88af097d 0x23f626288fd08a5 0x2ebe2bc83ab0725) (w 0xcac2594bb18b02 0x1b144ca44af895e 0x2ece530841c8967 0x18da5dac14902d5)) (q (w 0x38c5da4bb78c1a 0x5b4065817081c7 0x7e41bd80248197 0x7b40ee40258172) (w 0x254048879e976b 0x2eee0e6825a9773 0x2ef617880d705d9 0x26525dfc2390b49))) (q (q (w 0x5da5e0c6df0d7a 0x148c2a34bc3826e 0x2b264318ac8978b 0x2f1e1a8809507bd) (w 0x2f26380872d0a69 0x15aa038c23b00e1 0x1c5c2d84bcb8b06 0x11943e8846a8e2f)) (q (w 0x6b4138892a979b 0x2f46332824c979f 0x104a5e4c1b51791 0x24f41ef4bd3874e) (w 0x225644a83de927b 0x9825eac219160d 0x2e9a5ebc197032a 0xf7c1ee834f00d2))))))) (q (q (q (q (q (q (w 0x151c0f681d897b3 0xa2415b4bdb8a7e 0x197632e82e497bb 0xd444d7843708d5) (w 0x2f86201875897bf 0x25cc1714be384d2 0x2f961a7854692e7 0xa5a5edc34f17b5)) (q (w 0x6e44a84be7937e 0xa242da41c18382 0x2fae290857a97d3 0xd0618f872b0681) (w 0x148a395c6650495 0x22544f74bed8722 0x21ba44ac34f133a 0xada22ec43708ba))) (q (q (w 0x151a5f7c68f0ce6 0x2de25f8c02b005a 0x169a443c329110e 0x2c041774b7983ee) (w 0xd2e1a5898c9603 0x92a4c6c5530a81 0xf8c4f04bf3836a 0x165e2cb85fe97eb)) (q (w 0x23125fbc51d0ad5 0xd4c5e243498692 0x2fee29184ce97f3 0xe524dac1b51369) (w 0xdb41ac4bfd8752 0x30062ae85a097ff 0x300e2bc83ab0b01 0x3016045807d0ea9)))) (q (q (q (w 0x24ba603c339078d 0x41c22a4c098116 0x303609a878a9817 0x162c2bc4c0f8fd6) (w 0x304e08389da9823 0x19624c7c98f0c91 0x1e8a60ac20b0c32 0xf1260bc00f0016)) (q (w 0x65412d47338e66 0x3066007800b032e 0x97412d805f1545 0x305e0088c169547) (w 0xbaa60dc29505dd 0x8640cb4c1d852a 0x30865de8aa2983f 0xbc260cc0111831))) (q (q (w 0x308e1078c219842 0x30962fd84450b8d 0x1b442e84c278bfe 0xbcc11a82ee8da3) (w 0xa8415f82d49853 0xd4c01a4c2b83d6 0x30be57f8354985b 0x96a618c2a905d9)) (q (w 0x2ca2619c1ef03d6 0xc242c785df184a 0x309619885469653 0x171a61ac309165d) (w 0x164c5e74997932e 0x83c4c282f0979f 0xd5c1958424986f 0xa846184c3988d6))))) (q (q (q (q (w 0x30ee47d88fe9863 0x169a61cc94f1871 0x74414b4c3d850e 0x31062918540987f) (w 0x310e3f784cd0f0d 0xf0a622c5870b45 0xe141e24c47870a 0x312e19883c89893)) (q (w 0x12fc1988a8f0da5 0x31360e882c2951f 0x306a627c5e31761 0x1b044ca4c1b9292) (w 0x314628e87e28d83 0x313a629c1eb04bd 0x86c2c04c4f8436 0x2fbe5f7831698ab))) (q (q (w 0xcba62bc4a70a25 0x97a203c407081a 0xa1a62cc029005e 0x23142734b999732) (w 0x316e2228ae3075e 0x8dc30285ff111e 0x84c6084c5d846a 0x8dc11e825a98bf)) (q (w 0x97c030822698c3 0x7ac0d68c3318c7 0x23741e14c6583de 0x2b0c4ba4c6788a6) (w 0x316c2ff49758b0e 0x154c2d14ac38bf6 0x18dc35a83c498b7 0x1dc12e4c69870a)))) (q (q (q (w 0x170c18285fa98d7 0x24ec2db4c6d8bc2 0xb44185818498df 0xa1c2884c718bfa) (w 0x17ea63ac5c118e7 0xaa43004c778b0e 0xe142614c798b86 0x31f6207832e98f7)) (q (w 0x28ea63fc263108d 0x1bc42994a3b89d2 0x1c5e38b85329903 0x1094543800906ad) (w 0x3216102856a9907 0x93a643c55b0a81 0x11f446a4c899156 0x322e26385fe91ab))) (q (q (w 0x286c1ac83a914ad 0xc3c3004c8d8c0a 0x183452e4c8f95c6 0x147443286029923) (w 0x1fdc23e876c90cb 0x11dc23e87749927 0x1df423c8822992b 0x121c3b94c95992a)) (q (w 0x106c2624c979026 0x325464b881a9933 0x11941b78a10992b 0x208423c877a992f) (w 0x3276030825a9937 0x97a5ecc09917b1 0xedc0394c9d993a 0x5ac0b885ff00b2)))))) (q (q (q (q (q (w 0xca420e88a6993f 0xffc2088c049943 0xca41ca88369947 0x329e4d58516994b) (w 0x186a654c08b0fb5 0x12d2655c6a30106 0xcba656c44301ca 0x3644dc4caf8b8a)) (q (w 0x2cae2f08b2a9373 0x290a4cec4ed1339 0x178c5874a4389da 0x269e27689a6961f) (w 0x2f1a071c30301c5 0x443a14bc789da 0x32c61fd8c008e87 0x25d25efc4ed17bd))) (q (q (w 0x45c62649758bbe 0x2c761b98b1c989b 0x2dba435c4ed10d5 0x177c5914b6f89da) (w 0x29d61b98a749647 0xc62594c1b11651 0x13b452a4cb38c1a 0x2d5e2ef8b5694ab)) (q (w 0x2f62472c47911c9 0x13b44434bd9800e 0x22562768894910f 0x70260ac18f1829) (w 0x149c3dc41c1831a 0x2ae63058ab88f73 0x4724f1c60b13c5 0x2dba08dc11b0012)))) (q (q (q (w 0x13b45ec411d892e 0x2f560068bd497b3 0x1c7a22dc45b08b9 0x13b45be445d8652) (w 0x1854316808c8e3f 0x32d613b8c3c96fb 0x14d235ec6bd13f9 0x8dc1134cb78a3a)) (q (w 0x32ee2b980691973 0x32e612d8c9d1971 0x32f603b81b504bd 0x266a65fc3a70725) (w 0x84c2914cc1882a 0x74c0e4892a9987 0x331e37285b0998b 0x27f2664c0690c21))) (q (q (w 0x1a41104ccb919e 0x17f2666c5790aee 0x445eb4ccf89c2 0x3c008871099a3) (w 0x30bc2a34cd38016 0x1af635e86de985f 0x131266ac9951025 0xe142b74cd7870a)) (q (w 0x336e2dc885699b3 0x53266ec0090299 0xdec0234cdf81a2 0x33862f085fc808f) (w 0x15da671c3b700e9 0x309a1e7c5a5079e 0x164c2ff4ce58bc2 0x33a620d85b099cf))))) (q (q (q (q (w 0x33ae2c989971679 0x26aa676c23705d9 0x440cd4cef89be 0xbb2678c00b001e) (w 0x1d0a679c56b03f6 0x440ca4cf5851e 0x1916322868a99ef 0x2ef417880670299)) (q (w 0x33e607d89948d17 0x4c609981310c35 0x33d2099c0f70c35 0x33ee17982f1060e) (w 0x15e267ec5e10bf5 0x171c2fe4cff8bc6 0x265e4cb8cfc9a03 0x119c236836d1345))) (q (q (w 0x340e23e89949347 0x2a12682c2391939 0x17844a34a858836 0x18dc35a83c8928f) (w 0x3c00887669a0f 0x18344244d098016 0x3c00587129a17 0x190443f4d0d8022)) (q (w 0x4400581969a1f 0x3c00587aa9a23 0x16442094d138022 0x1f6a68ac5a30b4e) (w 0x2a1268bc80d037e 0x177c4b44a858a3a 0x34662a984ce92d3 0x20224c0c2051301)))) (q (q (q (w 0x262c15b4d1b870a 0x1cd24c5c1bf190a 0x14744c54d1d870a 0x10bc558498b8512) (w 0xd8c0f38551073a 0x14e42b785b70b66 0x8144c5824b0a6a 0x25fc43188cb0a3a)) (q (w 0xadc33a89530cf2 0x327233ac1bf0512 0x262e0d4867983ba 0x1dca558c5d70b45) (w 0x29e268fc10701f2 0x8143f24d218836 0x2ac43004d238fae 0x349e26684fa9a4b))) (q (q (w 0x2e0a694c6090e6d 0x2c3d94b838c12 0x1ca695c00f0022 0x34b60b8816b00b2) (w 0x2f72697c60910c1 0x89c12e4d318cb6 0x1e1a699c0070056 0x34de0a18d35826e)) (q (w 0x34e63b680fb0fd9 0x347c3b580fb0fb9 0x1f9462487da9a77 0x93443c887e9a7b) (w 0x350600780129a7f 0x3c008800b0db9 0x35160df8bdc9a87 0x6fc125865f17b9)))))))) (q (q (q (q (q (q (q (w 0x1fbc410881f040a 0x6fc330465f8fbe 0x22ac1e24d4780fa 0x1f469f48ab849a) (w 0x1cae39586489a93 0x352e3f381bf1059 0x169a665cccb0c75 0x22c1e44d4d8806)) (q (w 0xaea6a8c3391a9f 0x4d458c4d53820e 0x355e0fd824a9aab 0x4360868111032d) (w 0x33a26acc5c31215 0x20c30c4d5b8a36 0x357e3628cd49abb 0x3586134807d1235))) (q (q (w 0x20aa5f4c41b17d1 0xf1c1e28339070a 0xb3c1688d129ac7 0x26de0d889b69acb) (w 0x1e3253dca7b0985 0x333e30282fb199e 0x27fe3ee8d3b13fd 0x2d2630c1d318c1)) (q (w 0x97a6b3c241047a 0x1f40bb41cb8396 0x35226b5c1431ad3 0x120c3504d6d840a) (w 0x9cc3d74d6f88fe 0x120c5024d7184de 0x35ce14882ee940b 0x227a0e2c01f0389)))) (q (q (q (w 0xc143d74d758292 0x87412e4d778612 0x24926bdc9651af3 0x25fc2b54925811e) (w 0x35fe04c825c9afb 0x153a6c0cbf1185d 0x4fc3074d83837e 0x321e0e68c869b0b)) (q (w 0x19226c3c4110b49 0x9c43d74b47968e 0x1b43d74d8984ea 0x363633e8bdc9b17) (w 0x363e27584010a2d 0x363a6c8c1431295 0x101a5d9c4eb1766 0x107428b851309b6))) (q (q (w 0xa246c844db94c2 0x2d2603b8b489b27 0x97a6cac17705ca 0x6d412d4d9780ee) (w 0x21cc3138d949b33 0x366e0da82589b2b 0x10726cec1030c1d 0xd9434c43f387e6)) (q (w 0xc3418787ae9b3f 0x368e2ab8c449b43 0x164c2ff8af315c5 0x97c1eb85469b4b) (w 0xdec1bb85a69b4f 0x36a623f86a286ef 0x2ed26cacd950c91 0x7b465c4bb58056))))) (q (q (q (q (w 0x36942c38c3d0f5e 0x2da6d5c4e10bfe 0x18344204dad807e 0x2e626d7c2631026) (w 0x14646d086050b3a 0x206c25382750a26 0x36bc0bf88410c16 0x10bc2df4b9984c6)) (q (w 0x36be3268616885f 0x98c6d8cc911025 0x333c2e282869b67 0x9d428985190f5e) (w 0x182c40d84a704e2 0xbd46d9817f14ba 0x5fc62b4ccf84c6 0x183430588131036))) (q (q (w 0x2e666678b9898af 0x36842f9855f0b45 0x182c168881a999f 0x315c6c84db39b26) (w 0x17f26c8c2890c0a 0x1f726d9cdb31b42 0x333c6d54d939b26 0x204c40d85c30b82)) (q (w 0x36cc6c9860d0c16 0x1fb43ee8d911732 0x7ec635887e999f 0x50c31b8a0f0c4a) (w 0x315e3028c571b23 0x36463ee82891b21 0x206c2e185c11b55 0x3644306860b1026)))) (q (q (q (w 0x1f741448c570bfa 0x2e6466782f50fda 0x164c3d74b998fda 0xa2409a894a98af) (w 0x1462667c2fb0fba 0x1d5c0c18d918822 0x129c4cc8807148e 0x183430588131036)) (q (w 0xb8c3438625199e 0x2e643c682fb026a 0x2e663f687dd0512 0x333e3ee82890fd9) (w 0x210a4ffc14313fd 0x364e340867b0c4a 0x1f743f68b991a76 0x10ac1cc86989733))) (q (q (w 0x3fc081804f1b57 0x28d426084f909f6 0x1b54371884310fe 0x183417186870c4a) (w 0x13841ae88130286 0x1eb440a87fb15c6 0x4d44484db3898e 0x36d613183149123)) (q (w 0x13646dbc55d1879 0x204c40d8db9918a 0x36d418c860d0c16 0x1f746d9878d1122) (w 0x40c0268daa9123 0x130427c84fb01fe 0x5d40bb82e7146a 0x20e433f86cd0dc6)))))) (q (q (q (q (q (w 0x36ae0a1868f0d26 0x13c17388b11469 0x3fc081860f009a 0x36ce0a1817502ee) (w 0x1d5c0be840f1b59 0x36cc03b861704d6 0x1eb440a87fb02ee 0xfc26d6c2630286)) (q (w 0x1ae4106826b070a 0x1a843238659034a 0x13ec02a842b0732 0xb9c51a84c109f2) (w 0x20e445988fb0dbe 0x36ac18e8dad0c72 0xd7440981430c1a 0xbdc3c68ae309c2))) (q (q (w 0x1fec44882f905f6 0x90c3ee87ad102a 0x10ac5af4891898e 0x130415a84f905f2) (w 0xc645c8831d0732 0x22b447d86210dbe 0x18e431d88391b56 0x50c42187350c1a)) (q (w 0x2b8c270835d1026 0x131c3d688150ff6 0x4d439f8d54856b 0x34ec15a878d05f6) (w 0x333c5cc88910ee6 0x283a15ac7dd0fda 0x11042fe4735828e 0x145424f84068e7f)))) (q (q (q (w 0xa244a548918a26 0x7dc6228c6496bf 0x31966ca87ec9733 0x210a62bcb9918ad) (w 0x22cc47b4d5590e6 0x1cda6d5c6391b2b 0xd8c2a84dad899a 0xcba6d9c5350a72)) (q (w 0xed62d28931076a 0xada479c8f3056d 0x81440c4db5836e 0x4ee09d8d849b77) (w 0x3fc6ce4d858c2e 0x6f40db82809b3b 0x263a6dec1fd0406 0x6dc4a8498f840a))) (q (q (w 0x286650c864892a3 0x26ca6dfc0f10575 0x137e28a851709be 0x35124e3c9c70fd9) (w 0x18346a2c6490cfa 0x1f7469887ec9b83 0xc5a6e1c8130c1a 0x22cc34a82e1048a)) (q (w 0x370c144873b0c92 0xad43e587dd0fda 0xcba6e1c8130c1a 0x17044b04dc58b22) (w 0x16cc21785b69b8f 0x1a6c39281b3085f 0x1cd26e4c6170c3a 0x16dc06186190406))))) (q (q (q (q (w 0x283a39ac73b12a6 0x1cd40d982050276 0x6f40d286170d36 0x1a5c33e8bdd1b6a) (w 0x1fec6e082890c92 0x1f2c3ee87ad102a 0xbe4409860d056a 0x1cd63f68dc305ee)) (q (w 0x18624d8c9b1056d 0x26426e0c147028a 0x16f42d94dc393b2 0x372e37581a50366) (w 0x18626aec0871ab9 0x19f415b413f827e 0x161c2d24dcd8c92 0x9a43ab84111b9f))) (q (q (w 0x23cc6dd8dd184c6 0x182c6a248f397de 0x7f430c8dca97df 0xb8c17080bf0406) (w 0x19cc33f87150572 0x20646e883170d1e 0x2fbc3d688150ff6 0x182c47981b7037a)) (q (w 0x206c3058ccf131e 0x1f7415a87cb0e6a 0x158c2d942e18fda 0x6dc30b869b0366) (w 0x182c3d688151362 0x367430b45638b72 0x80c32d8db50572 0x177c6e885fd0ac6)))) (q (q (q (w 0x1eb440a87fb1032 0x158e2708bef0c16 0x373232dc41114bd 0x2fc09f469b8c16) (w 0x1eb43fd8697141e 0x1a6c0de81b7034a 0x1e346678563040a 0xbd417c82fb05ee)) (q (w 0x1eb440a860b05c2 0xad43e587dd0fda 0xed209fc81b0e6a 0x19040bd42e1887e) (w 0x158e28d896a876b 0x177c2c389690bf6 0xb9c0fd82051032 0x169a34dc8b312a6))) (q (q (w 0x158c51848f387fe 0x24ec40b89070a82 0x25cc34181b5037e 0xa24253814311ee) (w 0x5dc65185188ac7 0x1e3431c84e102fe 0x158c17a82fb0d36 0xa244ff84a70286)) (q (w 0xad43e587ed0fba 0x144a09fc13f0e6a 0x19dc5ee42b5918a 0x19de43c824c8ac7) (w 0x1eba341c60d1511 0x1eba34dc2c70596 0x1b2424447358abe 0x8f42be48798c8e))))))) (q (q (q (q (q (q (w 0x165452949078466 0x31f24b5c5a50b4e 0x27fe4b589b18812 0x294e13d82790f5d) (w 0x17ea05ac06d0169 0x9d45cc4a5f8552 0x2fbe1568a5e9733 0x1a3c40d8c95153d)) (q (w 0x204c306885b0e52 0x15244dd8c8e953f 0x1ebc62b85a315e6 0x1e341318a9f058a) (w 0x1a3c39482fb063a 0x1fb45cc885b1512 0x206c09f88130c1a 0x31f628e85b69377))) (q (q (w 0x1694667caf31585 0x1a4c3718d269a8b 0x1e3417d8db58632 0x2bcc2eb83e3191e) (w 0x362462b85a30b4a 0x18343f682c70d36 0xbd43004c57827e 0x315c4dd4dbb898e)) (q (w 0x98c52e49bb9026 0x372e263885e98af 0x220a6e6c10b113d 0x3554324488390b6) (w 0x26ee4dd87ca9aab 0x7bc3d7823919d5 0x374e2ef858717de 0x13ec2dc84c716d9)))) (q (q (q (w 0x1a4c42586e30b9e 0x2b0c17a83190d22 0x311457983e30a92 0x18342c38dd31b9e) (w 0x374e40985df1036 0x201a6eac40f1321 0x23e42c24dd793ee 0x10a419a869c91f3)) (q (w 0xcbc3858533100e 0x16142a484030812 0x168c2d28af30eae 0x2974131826904ca) (w 0x32142b78583073a 0x81440a87fb0a3a 0x1cb439d86ff102e 0x204c30687ed0e7a))) (q (q (w 0xe742c24dd99032 0x1bfc642856f1bb7 0x321453e87069bbb 0x168c2a085830a36) (w 0x169a53ec557039e 0x5aa6efc555081e 0x3684571817d01ca 0xb943d7812f138e)) (q (w 0x1fb4102813f14fa 0xb1409f4de19bbe 0x36844e382e49bc7 0x5b26f2c7ed05ea) (w 0x271c0368ae302fa 0x8141728de1025e 0x171a4e3cddf0fda 0x1b464781710892))))) (q (q (q (q (w 0x5f46f187af0b26 0x271c17d878d15c6 0x2a7c3138a031bca 0x1d5c6ef85230c92) (w 0x4fc6d8826304d2 0x206410288130c1a 0x26ec6e98dd90fda 0x1e341198da48893)) (q (w 0x1a417a82fb0442 0x14844b485771082 0x161c2ef860d0fda 0xbd46da878c8443) (w 0xf8c2af8ac31b42 0x98c6e78c4515e6 0x18342ef85870442 0x6e447c42218486))) (q (q (w 0x32142b7824b073a 0x1cec30186ff1196 0x210417c82f70a3a 0x1fb410287ad102a) (w 0xe743878584938f 0x2a7e642856f0c3a 0x1cec4c786ff050a 0x8143d688150a3a)) (q (w 0x271c13282670fda 0x14746ee873a931f 0x263c17b861d0e1e 0x8144e3826704ca) (w 0x205440b82211032 0x88630687ed0f5a 0x13ea4e3c2390d35 0x271c2ff84c716e6)))) (q (q (q (w 0x224c62283e304c6 0x154c30685df0b0e 0x31024e3c13f0442 0x1a3c428824b036a) (w 0x1eba5b9c2050636 0x98c62d859314fa 0x154c16387ed16e6 0x323a53ec819027e)) (q (w 0x29145788a2d1b8e 0x28ac29f87af0b26 0x29f417d878d0a46 0x8842a982c7138e) (w 0x4fc409860d0fda 0x2b92110c9bb0892 0x1bfc2b744499baa 0x271e28e89bb8e76))) (q (q (w 0x36ca515c2f50d05 0x375a37ec61d0dfa 0x21fa572c4eb0286 0x60426f4b738116) (w 0x22c3ab88070802 0x50c0bb8d6b1b63 0x36d6305831c9b67 0xdfc1c28611100d)) (q (w 0x9740e881fb138e 0x1dc6da826304be 0x205c31b862510fe 0x4fc3f6881b0c16) (w 0x16941ff8c2e9ba7 0x98c12f8cb917e2 0x374c29181d3063a 0x2c7c40c885b0d1e)))))) (q (q (q (q (q (w 0x206c3058221027e 0x8846e88882985f 0x30bc3e5881b0c16 0x3746305885a9107) (w 0x36d46e9cd5d1725 0x1894142828b10fe 0x20543fd8637141e 0x50c102860b0f5a)) (q (w 0x20646e8868f0fda 0x206c61787cb1106 0x6146d086009107 0x168413b82750baa) (w 0x16442028b110b4a 0x26cc253849d09ba 0x2314647899e985f 0x169457985d70822))) (q (q (w 0x1a6c6c485930b46 0x88461782c7059a 0x205a4cfc13f1106 0x263e40c898f14fa) (w 0xbec3c686411b65 0x267c3e58221131e 0x263e4418b1f0fda 0xf7c40b854916b1)) (q (w 0x328c4038a450b42 0x189443f80770116 0xb94342868710c6 0x1f2c11082050286) (w 0x1a1658f88190fda 0x1a1434dc5930d35 0x35246d84685827e 0xbec189878d1a7e)))) (q (q (q (w 0x1f2c102898f0d0a 0x206411087ed133e 0x1f2a342c883163e 0x98c632888395ca) (w 0x182c42d868f0636 0x8843f681431036 0x7ec5ce498f8d0a 0x15b403b8757133f)) (q (w 0x189437f887f148e 0x20641c286370e76 0x201c2c187ed0b0e 0x13ac0a1881b0c16) (w 0xbec3c684e10bfe 0x263c17a82210fda 0x26224c7c6850c0a 0x263c4414989870a))) (q (q (w 0x884342881b0c16 0x140422e48838fda 0x13fc44d498f918a 0x29f630285f9118a) (w 0x170414385d70b41 0x1a144418a7d15cb 0x4fc441869b0442 0x8145f985408443)) (q (w 0x1a6e4d985128d0b 0x2202441c1831121 0x302a32ec2050cba 0x9fc4ae48818972) (w 0xc1c5cb48919072 0x1f4537495d8606 0x106c2da4a6f84d2 0x2c3610c8b0c94fb))))) (q (q (q (q (w 0x3c44ca4b598c0a 0x3c0ca82c297e7 0x30be67a80110016 0x24ba632c5571a99) (w 0x8dc1784da180ee 0x113c2da4db1847e 0x36d62af8b969b67 0x374618f832308b1)) (q (w 0x14a6eac625176d 0x1dc0da824904be 0x19dc4b34dd784c6 0x3766083892e8cef) (w 0x19226eec33107b5 0x37861348bd197a2 0x288a135c26b0639 0x18e246bc10711ae))) (q (q (w 0x19141804c3b9876 0x19163208a228603 0x19da6f1c29b0601 0x261a33bc26900fa) (w 0x19143c249878132 0x8fc11c8c5a9bcb 0x37a603f892e9bcf 0x207a6f5c09b04c1)) (q (w 0x41c34b4ded948a 0x37c623b84f89bdf 0x23b24fac13713e9 0x1f46f048ed8c0a) (w 0x156c2a24de183f6 0x37ce6eb89668ab7 0x18140b1815b05dd 0x37d616687de82c7)))) (q (q (q (w 0x216c6fbc68f1271 0x157c13d85a69bf3 0x9bc12e4dfb8806 0x1bc1974dfd841e) (w 0x380604581789bff 0x72412f4e0381f6 0x7bc12f4e0584e6 0x3442704c1c91c0f)) (q (w 0x2cac14a4d11801e 0x29f2705c14902b6 0x1d3a53ec73b12a6 0x9fc0298de10d2e) (w 0x383e1678b2c9c1b 0x1d3a708c1fb17a1 0x14c70681071bc2 0x5bc2c680729bc3))) (q (q (w 0x8dc00680e1044a 0x383630285ff052a 0xc2c0be8de105e1 0x105c2da4de18c0a) (w 0x21c4a987910efe 0x24bc39d81370282 0x254c6d94e1394e6 0x16e4029873b1c26)) (q (w 0x8dc2ff84e7072e 0x1d0c302888f0b82 0x36ce13f860505e2 0x36ca6f0ce0b1bc1) (w 0xb443a18309165a 0x2cb616784751bc2 0x36ce11b8dcb0bfd 0xb443a14dcb8c0a)))))))))) (q (q (q (q (w 0x18146d98de1859e 0x230a6d9c60505e2 0x9fc6d9885f1bde 0x273a596cb2d1c1e) (w 0x1d624e7ca4b099a 0x36ce3ef817d14de 0x1f7c6d9892311ad 0x2cb6029827f165a)) (q (w 0x8dc6d9c2d11a21 0x58c1768b2b0bfe 0x1302707c6050616 0x131c709c6d5089e) (w 0x8dc2ff863714e6 0xbb409782d11a22 0x3856167860505de 0x385e008800f0299))) (q (q (w 0x386618482cf1bf6 0x386670c8db305e5 0xb3c3028e150612 0x1e3c3208a4a9c2b) (w 0x372c32287de9c37 0xbb416782d11a22 0x372e30282ef025e 0xc1418486051c31)) (q (w 0x383c0c48e151b96 0x1a2c2be4b2d965a 0x163e30282170b1e 0x1a2e13c85930b49) (w 0x1d62596c2cd1659 0x7ec30687df0cee 0x5f43028e0b05e2 0x16442ff46778616)))) (q (q (q (w 0x19da6e5cae3065e 0x1a2c67a4677859a 0x9fc46b87de8d17 0x37ec3458e159246) (w 0x19dc0c4860d0806 0xc241828d2a8cef 0x6fc2c98dec8d17 0x18841678d531a56)) (q (w 0x100c3c78a4b0c76 0x6243068df51bf6 0x14c59686771c1e 0x382c70882f08cef) (w 0xc2c03e82690c0a 0x14c0be8757059a 0x36744734b2d8c1a 0x2f0c21583990106))) (w 0xd9443984c10986 0x1cdc324885f11f6 0x4dc2668a730e76 0x1bdb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(18,70427603630808318149271692),(35,1049431082355728518),(41,1425454),(56,797222905616375946),(90,62870636653085369849487502),(101,8117414157133615882380),(102,116560246309013),(113,8117409665079062012051),(134,968367938397724810),(141,117659959230615),(142,136903627759817),(152,15089733908563463725062),(153,123615100178949695544115210),(157,14351864159359312551942),(159,117660227911766),(167,12483526811),(168,1013426478418354376),(177,8228243255208392794269),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(210,14905419600110310195234),(211,92918531571846),(212,95117554827398),(213,99515601338502),(217,194620672491619),(224,2089335797133173826439968242941962),(225,10846928735012546469894),(226,10847144907794660253719),(227,10847144912192706764806),(229,792729753027199111),(236,819750800968704134),(237,1035923583082487942),(238,1035927981128999046),(239,1035927981531652230),(259,2170465435547780508135207559380998),(261,10994520702001000833034),(262,10994736874783114616842),(272,14362820694),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(309,175930450714641),(320,16616688732438838669006218255830958086),(323,15101231313),(326,11289668611578937106450),(330,100067639189650),(331,837770147146154130),(337,1126034062026645683),(343,137455598272717),(346,1013431976446197920),(368,121510599196848),(384,247606446115881701997610811420),(403,14794739153262386675778),(416,247614002861602096447494873094),(417,12027736546106405347334),(418,136905037127888),(420,1040455223813464263),(421,999912930219769991),(422,1040453574210543817),(443,13490323593),(453,262466865186225991416331493382),(470,62871706699349633019265160),(474,70370489188366),(480,11807042228035825639512),(487,75566571647587285466480783),(505,1013429227197423769),(507,8670969627573977489550),(508,1126036810805772469),(515,123709286916241),(523,247614305056154502556540813318),(526,123709622419609),(535,13726043988679308247090),(548,9224435013373046005905),(557,977399330801049742),(558,129206576595145),(560,576517383058546767),(583,999917329071677587),(588,119311441690777),(596,136903761952921),(599,1117015867454570648),(601,235851150450710),(606,1008927826257715356),(615,8560329705972183711912),(621,8302034720258042044561),(623,9187491980683265704093),(625,70376865144920),(635,13208413748962376736809),(643,137455329837261),(645,66498926812497295967461516),(655,136355079839911),(656,1884387),(657,1917155),(670,1121526614914212056),(679,1621353597059530792),(680,1621361843598065704),(684,1121523315976626377),(685,1121523314097201318),(689,2176963525068665962510),(703,1121523315976560841),(706,200118431744044),(711,8670974120727036666012),(715,1126020866880536749),(725,999917878961135687),(735,1675405039931916340),(769,3473536),(775,14351864145614343323654),(776,69521425946094037854437510),(777,14499438098204019736582),(778,14647012050793696149510),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,229255959691314),(784,3449143),(785,1400676665629884486),(786,3514655),(787,3547451),(788,124830815094026854568681486),(789,3186959),(791,3481873),(794,3514653),(795,3506304),(799,8590147598),(800,2351232),(801,14499591230488700059682),(802,70374583099418),(803,14499591248083033849922),(804,3539072),(805,8228094636420488282251),(806,3186983),(808,3285287),(810,3186987),(813,1013431976714281105),(814,32340979549718945017839630),(815,579425459885164924444906749999),(816,216198623187353614),(818,3547439),(820,247603725700719154157431570448),(821,3219763),(824,19441987887311658655405553198144315410),(825,3383607),(826,297137951994645632740961476655),(827,5050874655852118023756911257788503),(828,69519950035413760782459014),(830,3547447),(831,3383611),(832,170428262178838),(833,794684),(834,747785909949320968928634470447),(836,75566128632955950789484595),(837,1008910232930549856),(838,80273610948675),(842,3547457),(843,70372435574806),(844,2028448957264014187361744988487686),(845,9187491980684071370912),(846,14647165200672710262850),(847,3187015),(848,14942313105852063088706),(849,15052993570294320398402),(850,3219829),(853,1126029114627186893),(854,2892111),(857,136904701657286),(858,3514703),(862,194069708595270),(864,4722803382616941322262),(866,3514711),(870,3383643),(871,2842911),(872,4722911482202741768280),(874,3514715),(878,1035908187906162790),(881,3514721),(882,30226208005707572233650182),(884,3252597),(888,2941263),(889,2941056),(891,259998239548003133278107533346),(892,702641815480746012),(894,59485386955573298366970991795922845730),(895,3416427),(897,3948044635120364806186),(904,1116972981198831736),(905,1053922586415644778),(906,3383667),(907,4280113056093288677446),(908,4280131072690821414986),(911,968387729405624455),(912,1630397080600928354),(915,4722758341122505392198),(917,576487143736950822),(918,3449191),(920,12322906983028797079631),(921,1562793056464879630),(922,9187528005080359206998),(923,70375254491216),(924,71032878404550149388493005),(925,3408000),(926,3440768),(927,1126020867686047932),(928,100067437764751),(929,98968060395688),(933,157236001726489),(934,481935742965358606),(947,684627416971264024),(948,2213875031462281166870),(960,175930450862109),(961,1121520016837714127),(972,7504788689187307978678088982134850),(973,19194404878),(975,819735405792378934),(977,837749804301860922),(979,121509995192496),(981,927821796849270862),(983,963869287847886934),(985,1008886590141939808),(988,2454431560583041301546289728946210),(990,1053937981860438171),(992,1035943925054292115),(994,13761568335255637671942),(998,1558296054108479517),(999,130306356682952),(1000,116009685147786),(1001,8191327264457945694343),(1048,196819561537603),(1049,196819561537571),(1050,14832836817),(1051,999912930287362190),(1052,3383583),(1053,2629919),(1054,21542158358),(1055,9150621011629736509529),(1056,8590426160),(1057,19193618454),(1058,1288165845353037846),(1059,29059186736),(1060,19261292592),(1061,3449209),(1062,576527280542384176),(1063,123157785346075),(1064,3383599),(1065,3088671),(1066,48384350298126),(1067,4722911482202741735504),(1068,4722803380417380696078),(1069,3383424),(1070,70376865300568),(1071,70375254491224),(1072,70375254458448),(1073,3481959),(1074,576519583088295974),(1075,1035907085977903119),(1076,4722636725238720970766),(1077,972895730972352647),(1078,119311240405195),(1079,8191331766408306016398),(1080,954876934080757899),(1081,3547423),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,2434136767347830231678982132613144),(1085,157236001726519),(1086,108205613165563492789141574),(1087,19193618446),(1088,12617991829567029305371),(1089,1013431976714248337),(1090,15570935984),(1091,1053960524197863574),(1092,8560325194677115814022),(1093,20334198798),(1094,157233853964302),(1095,137455329452203),(1096,10589557101030798262323),(1097,15772483792),(1098,1040449725315334286),(1099,1044962122311065775),(1100,137454725906634),(1101,136905573990601),(1102,188022327394326),(1103,963850593868234838),(1104,2892097),(1105,3481935),(1106,2744448),(1107,1013431976446206112),(1108,123155503915032),(1109,24181431311148993462222862),(1110,4722803382616403951638),(1111,4722803382616941281354),(1112,2842939),(1113,3416379),(1114,3210003717241516040217),(1115,1008910230916694074),(1116,123157785616442),(1117,2028448957264014187371642338213922),(1118,123709555335328),(1119,1040449725382910154),(1120,8301854576272678174774),(1121,6973711533054597242934),(1122,15101305032),(1123,1040432131049119914),(1124,1062977069368320145),(1125,3481903),(1126,2810167),(1127,3449175),(1128,2810143),(1129,396364600662245398),(1130,38690090862199362336251929),(1131,47832447205402),(1132,1121530463540412625),(1133,2482304),(1134,2810191),(1135,1040432131183337622),(1136,1396148323769171990),(1137,9150593984536427307062),(1138,4722803379867625242649),(1139,14315123807345938333762),(1140,1818811),(1141,16779059415),(1142,1004406083547447435),(1143,824241204979908742),(1144,1058448728581857446),(1145,127558450012336),(1146,1121531013229125840),(1147,1414163272303042586),(1148,32946918275615548856664098),(1149,3416411),(1150,3247018815225405685786),(1151,190221686333466),(1152,136353804197974),(1153,2744607),(1154,360331405596770321),(1155,1126029113016328365),(1156,13758759057),(1157,16644833409),(1158,2629760),(1159,15906619581),(1160,67103057766500568564629638),(1161,396364600662237198),(1162,1540287703315832911),(1163,1040432130981970062),(1164,1035930179346415677),(1165,70371965583374),(1166,121508115734677),(1167,1053965465020031072),(1168,8633913992245169733770),(1169,123155772080155),(1170,842269899086766219),(1171,932347939015483531),(1172,8191327264458348347539),(1173,1117022465396441256),(1174,1035913683047768091),(1175,8590114830),(1176,14564270256),(1177,13872528070709319540789),(1178,1126029113016426669),(1179,8523395675534191083655),(1180,175930450763793),(1181,3449203),(1182,70730351734181270345859210),(1183,136351657074856),(1184,97318457409680),(1185,1855553423341846616),(1186,999912930018443345),(1187,102816485359770),(1188,137451504312474),(1189,576493741612089370),(1190,166579703005222),(1191,14564352146),(1192,136123914015001899112730721856100543578118),(1193,3416435),(1194,13959536689),(1195,1630361895893024810),(1196,1121520017039089872),(1197,21476384896),(1198,6973711533059362496566),(1199,9150422825756194070571),(1200,14228791503),(1201,1126029114626760843),(1202,1126029114626662539),(1203,157236001693710),(1204,15772434602),(1205,1121512869407883437),(1206,96216797241383),(1207,1103505068840812700),(1208,137453718380605),(1209,2213875031463086571546),(1210,15772385461),(1211,1666385743700254775),(1212,13651135607830917881938),(1213,136355885293748),(1214,137451570896989),(1215,3481963),(1216,32644945066126123295170586),(1217,137454792966325),(1218,103915594293390),(1219,932341341543014539),(1220,13355929156954645553199),(1221,569507430690109531080629567622),(1222,136904701657254),(1223,1058469622457278670),(1224,129757875929289),(1225,1044962122311188519),(1226,188022394642454),(1227,9224489059317353767092),(1228,123709823844559),(1229,69521425950599287017750662),(1230,1040449725315760270),(1231,96216999378987),(1232,999917328870465671),(1233,8191349782456284315798),(1234,8191349782456284356758),(1235,118211393175753),(1236,1117022465396703432),(1237,123709622509772),(1238,851282596235452572),(1239,968389382498336903),(1240,14228791441),(1241,136904298930380),(1242,100615380688935),(1243,16644415640),(1244,14832787611),(1245,576519582752784426),(1246,123708951314630),(1247,126455515504774),(1248,8486326530506415587462),(1249,9224493562919128760520),(1250,137454792941781),(1251,576519583088328746),(1252,136905573990569),(1253,819750799357165583),(1254,9224493554122834444493),(1255,4722803380417850695709),(1256,157236001456153),(1257,70374918864922),(1258,576519582350196815),(1259,247613398214211335395356065798),(1260,127007620407462),(1261,30239925387278),(1262,916185040805901156987932467227),(1263,136904701509808),(1264,13960085609),(1265,1693529395711385688),(1266,1558304301116940317),(1267,8523206506205483950226),(1268,1044954424790089901),(1269,1126034609567867050),(1270,157234122432534),(1271,1040449725517127830),(1272,4503209977636230425253699359350927),(1273,999913480378343563),(1274,4722803382616941322269),(1275,70374046162970),(1276,522471439019425866),(1277,188569935560726),(1278,188022394642502),(1279,1121512867260375185),(1280,70375254458397),(1281,127008761110697),(1282,12987084355170791448649),(1283,576509136654090262),(1284,21476286592),(1285,3394592767815082098710),(1286,576509136654090295),(1287,576493191252230170),(1288,69521425955105635693084872),(1289,999913480378728583),(1290,8191286724913869807751),(1291,123708951314567),(1292,576490992228941846),(1293,69521425946094587946287304),(1294,193520556769360),(1295,1896072624640639046),(1296,122105197364106410166902818),(1297,157236001693722),(1298,75264635349595458031550680),(1299,127558852821161),(1300,136904701657257),(1301,1548385),(1302,8560329705974331457736),(1303,1040455772629557383),(1304,136905574113496),(1305,172627285393450),(1306,190221686227003),(1307,121510599155912),(1308,465523227633248939804593254790408115388482),(1309,75264118786712700272099528),(1310,9224435015574619799756),(1311,1013431976244936864),(1312,481935742965358609),(1313,1040450275608510671),(1314,136905037242576),(1315,157235464585233),(1316,134698765328472),(1317,157236001693725),(1318,1117019165385400520),(1319,2974031),(1320,355825057190330382),(1321,963869288183242838),(1322,8634116676221453066444),(1323,8634076139976448901318),(1324,129756332138641),(1325,2842752),(1326,1048624),(1327,137455329968309),(1328,1013431975707648145),(1329,123616539322239865447612450),(1330,8670969628123867496587),(1331,810743601982406702),(1332,1126034609567866923),(1333,175934545068080),(1334,157236001480729),(1335,576508584750604305),(1336,75566387112582658221523088),(1337,8590147606),(1338,122060355002569),(1339,15772401851),(1340,32342566118349514568499279),(1341,3394534208924291514394),(1342,70376529518642),(1343,70374918905885),(1344,9224493567318249242833),(1345,2941275),(1346,3948071662766114136143),(1347,999917878962192582),(1348,1048636),(1349,157786093273114),(1350,414378999977033753),(1351,7342218517587398574094),(1352,569519521350406864456052703371),(1353,4746653366775841286068112920764616),(1354,579425459811504063240736440520),(1355,70374918905882),(1356,1121523315238363341),(1357,3984978661712146915407),(1358,1126034062026694813),(1359,492746647754446132791208009302057658155042),(1360,999917878962077719),(1361,792729753094414482),(1362,1126034063167815853),(1363,846849518089030855946956030024),(1364,8590172174),(1365,1548416),(1366,1126003273485410331),(1367,203426093613138),(1368,136905641263280),(1369,8590417949),(1370,1126029114627178700),(1371,9187519004480456212680),(1372,1544872125906493528),(1373,2068998919981883390543564107759622),(1374,19194404886),(1375,999917878961684563),(1376,129208186962093),(1377,1126029663242092732),(1378,3039579),(1379,544757697290793403921059741836),(1380,15680795426521300615238),(1381,136903762043084),(1382,14462706768234112671750),(1383,9224435015574619922637),(1384,8670969628123868012742),(1385,110025605509579661912916011),(1386,1117021915305377992),(1387,127008761258182),(1388,127008761372873),(1389,1630362445917511754),(1390,136904903024838),(1391,8560329705974532849870),(1392,1121520017173250208),(1393,14832697501),(1394,136905641263329),(1395,13208332681419164295238),(1396,1126036262123962585),(1397,3800421136337515790353),(1398,190221350682683),(1399,190221015138363),(1400,15839338695),(1401,15839338672),(1402,1044962121573015718),(1403,194072392720413),(1404,1630361895557636173),(1405,13318999609771288756258),(1406,1360181098931675150),(1407,127008761258150),(1408,75566497644411818020651146),(1409,15839592529),(1410,103916064104594),(1411,9224214310052061986962),(1412,30239925411854),(1413,170436315242518),(1414,9224218816400803995787),(1415,1058449279075721355),(1416,1013431976714731680),(1417,1540278906820018183),(1418,1558304300445851707),(1419,2028456387322359833842973107478546),(1420,157233853972505),(1421,9224430486133851660442),(1422,122060220801225),(1423,1925342),(1424,999917878961135639),(1425,129207381868717),(1426,15839592617),(1427,1945625414278545488),(1428,136355213959341),(1429,136903963140277),(1430,338958294024535913001479125429538930827350),(1431,9224218816401273946282),(1432,2028384577127457100133599765872650),(1433,70376529608786),(1434,842273746773524627),(1435,968376736504135827),(1436,9224214310602556022938),(1437,10402922518),(1438,137455329575085),(1439,129207381631133),(1440,1044962122311327951),(1441,16712040617),(1442,16712032425),(1443,576493741612023834),(1444,96768767647759),(1445,797232803033186448),(1446,9224493556871814914256),(1447,15570698321),(1448,69521425959608685430431946),(1449,1612347497450889286),(1450,16616688715106468934918845048620662790),(1451,15772360908),(1452,8228094636420488208523),(1453,19194306619),(1454,238047958712342),(1455,576493741612130330),(1456,190221686292539),(1457,1126029664987168970),(1458,129206576324753),(1459,13726043988679308509266),(1460,136905641001160),(1461,1044956623813607624),(1462,16376488156),(1463,118761685901513),(1464,8191291231262544846987),(1465,157235464855599),(1466,15570960553),(1467,1117015867454570701),(1468,13960085673),(1469,14757656497436332810258),(1470,1582191371073917348503010435743750),(1471,1044962121035997319),(1472,10552537523642242220091),(1473,66526963793945),(1474,1040450275608486035),(1475,15089733922307694616582),(1476,1040449725315375251),(1477,14315123789751940145186),(1478,1823994135250690054),(1479,123709890822301),(1480,175930450862133),(1481,14905419600110645796898),(1482,1126002723327918234),(1483,819754099772031030),(1484,12483682473),(1485,792729752825897095),(1486,96218677125262),(1487,1058449279075868826),(1488,1067468022397354126),(1489,96218878656654),(1490,8191286724913870004363),(1491,8486322025257252274310),(1492,129757137567931),(1493,96218408689806),(1494,1044962122311000233),(1495,75566534713555746016280714),(1496,9224430507025847632010),(1497,8301967166263631487121),(1498,1049465169229701263),(1499,3506273),(1500,7637771781922016583734),(1501,1040428282691272873),(1502,1126003273486385299),(1503,129756332269741),(1504,194069708595222),(1505,19193372686),(1506,128658364219558),(1507,968388282986668167),(1508,1634898480936575074),(1509,1630433364417462314),(1510,8191327264457341853834),(1511,136354878316717),(1512,576487143736950798),(1513,8265082710607321956496),(1514,9224214310052397531275),(1515,788210208669253766),(1516,7933036814229268979851),(1517,69823804979453883109982342),(1518,170428262178854),(1519,968391031765778567),(1520,1008921229388414992),(1521,8265082711149895884847),(1522,1040455773166624934),(1523,69520097640890996886749318),(1524,1666395639640449079),(1525,1062978720112394410),(1526,124808462950539),(1527,16779149493),(1528,127008760782983),(1529,188026622509143),(1530,11812020305),(1531,1630362445917511722),(1532,1053969320290599047),(1533,8634121188615428358312),(1534,128657693171850),(1535,1035947225669755014),(1536,136905037054153),(1537,1126029114627170474),(1538,113259361722383),(1539,12322888959833724805134),(1540,70374046162966),(1541,1540279456911474743),(1542,927827290380263451),(1543,927843788289327131),(1544,1126029114626908330),(1545,47832447205390),(1546,163425616307353245215308726278),(1547,837768498281513018),(1548,810744701695393960),(1549,9224218816401273733266),(1550,56826413423925238221193362),(1551,842269349062525062),(1552,9224218816400871252138),(1553,9224218816400871252141),(1554,127008760971335),(1555,1126036262123700404),(1556,1126002723126616218),(1557,16644464807),(1558,69823103782471361639809159),(1559,6899906541266771706006),(1560,137451504312490),(1561,11745444009),(1562,9224214310052733231274),(1563,9224214306203972616334),(1564,569519521387313862849040892038),(1565,157786093314074),(1566,127558450053296),(1567,6863013050369096958087),(1568,128658431598758),(1569,1008908581582118970),(1570,15772483760),(1571,1504261104783188038),(1572,1504261104783187982),(1573,1504311682250915854),(1574,968374537145409671),(1575,8670987641421523443850),(1576,1035927977034801206),(1577,96768768680078),(1578,9224430507025579335855),(1579,1450112),(1580,96768768532615),(1581,136905037242544),(1582,1004417629291913387),(1583,1126029114626924717),(1584,1067480117562171565),(1585,70729023428980979902275750),(1586,1040445325188604049),(1587,26599578134329822517215302),(1588,576519581544865806),(1589,96768768688143),(1590,136905036882101),(1591,231453774987314),(1592,619045284277963150819650183312),(1593,1013431976714764500),(1594,9187582054326020571352),(1595,137455329960124),(1596,136905037152437),(1597,1558304301116940314),(1598,1666390692912054322),(1599,29059588224),(1600,1508763056686776390),(1601,569519521424225368697598492872),(1602,13355929156955920621615),(1603,1121523315976298665),(1604,1508732266602610702),(1605,137454792704093),(1606,5091464235976343886985853390094470),(1607,1099008064873668765),(1608,794672),(1609,9150422813659485626426),(1610,1117015867252736089),(1611,70428415494743934782554318),(1612,190221350682650),(1613,8634085116382599127127),(1614,96768768655499),(1615,619036517499519420876337610896),(1616,1013431975439237273),(1617,123709084262415),(1618,8634076139426289926282),(1619,8302034750498034778272),(1620,927841582420713487),(1621,16617053857906804222925970537476907014),(1622,74961665934843113161072789),(1623,134703866249397),(1624,136905037045961),(1625,21475631164),(1626,1044958822836592785),(1627,1612347497450889254),(1628,8744810635517526139046),(1629,130305752514731),(1630,96768767614991),(1631,114912791191690),(1632,69521425950597084236267603),(1633,124806315221163),(1634,9150648010689123573927),(1635,7504778785666993673114043092844550),(1636,569519521350402341061121892486),(1637,157785824878662),(1638,75566571647587284057178284),(1639,1126029663241994416),(1640,54408119017795615619891334),(1641,1116991675178483832),(1642,12618581870388051640342),(1643,1558304300445851674),(1644,1630361895557521450),(1645,9039481123396947476560),(1646,85772309971079),(1647,85772310077578),(1648,134155184079035),(1649,1067447680156934282),(1650,1117022462577959092),(1651,137453718962349),(1652,203417436569687),(1653,1126036258902409389),(1654,9224439493333106442413),(1655,1013431426757615773),(1656,124806650757288),(1657,896344153243159276059278270562),(1658,842273747646120104),(1659,6641602578041531351174),(1660,188022394642457),(1661,75564763632450092364177562),(1662,134156257820859),(1663,1062978719843836074),(1664,9224489050522871365812),(1665,1540297598852866070),(1666,851276548451647627),(1667,576504187979350030),(1668,810742502202212376),(1669,19261038640),(1670,1053941280395296874),(1671,8590417934),(1672,98967590625448),(1673,927840490828922958),(1674,8560298169780883816592),(1675,8486430115490425069607),(1676,9187519004478308466856),(1677,1008919573410086987),(1678,481935742965604374),(1679,117657945169943),(1680,3948067153118837211215),(1681,8633913996085943459883),(1682,1121526064352821424),(1683,1585337444088807453),(1684,66526963794000),(1685,1008905284121591904),(1686,544755279439118145865691332752),(1687,66526963761232),(1688,70372704051238),(1689,70729023428980979902242951),(1690,102265050841115),(1691,12483526683),(1692,963872585039691799),(1693,117659959230487),(1694,100953939941889616323723278),(1695,265738769448386574),(1696,54408008319304680359378960),(1697,1035926881885814886),(1698,137454792704176),(1699,3800277003555106373649),(1700,265738769448386577),(1701,9150620988537844391975),(1702,127557241798801),(1703,1504245711217672239),(1704,12322888959833657655343),(1705,170430141227046),(1706,8590417942),(1707,1360181098931675174),(1708,134705208270977),(1709,203424885801047),(1710,14942159963120948363279),(1711,15828315339213513621526),(1712,70371898474513),(1713,100953940049923780578500622),(1714,1121509568456892494),(1715,8744693534779314937998),(1716,157233317101585),(1717,157234122579985),(1718,481917598943272977),(1719,122408203798460336674799682),(1720,7896017208799139078230),(1721,9224218816401206624403),(1722,64684431138816591129526358),(1723,963874236656844886),(1724,1058442681200525451),(1725,9224430507023834407051),(1726,1914089222441812010),(1727,932341891634380939),(1728,8523413693231168536719),(1729,108807197905861517624279079),(1730,2028404386283927211470834052063238),(1731,129757473013905),(1732,963869288183488598),(1733,64684172933940255078326358),(1734,238048227287078),(1735,1013428677307007121),(1736,1013430876934242449),(1737,3959873558),(1738,1878034033922203674),(1739,96768768655375),(1740,96768768688167),(1741,792729753094307879),(1742,14351864157160289263626),(1743,16617155289764583561958757454873444358),(1744,9597616150),(1745,129208119853225),(1746,1126003272748212381),(1747,69823805015482679726301350),(1748,1010195645752699359689353789506),(1749,1292566082364039194),(1750,70375254392861),(1751,10884029392041627942946),(1752,1126030211521290394),(1753,1121495274805878937),(1754,9187527987488173162550),(1755,1121520016502104240),(1756,136904298963120),(1757,134156257042493),(1758,2028404386284037923464322595741730),(1759,170434436194342),(1760,14942159969718018203654),(1761,129757875871910),(1762,15906537672),(1763,136905641042127),(1764,61479228956678916948735770943967002658),(1765,1126016468498481309),(1766,64684283546847403920375894),(1767,15772287152),(1768,188022327369750),(1769,247607957051781782249547120655),(1770,2351201),(1771,3288653839),(1772,70374583099406),(1773,200118431735852),(1774,936862535503691847),(1775,127007083331729),(1776,136901211553945),(1777,247606446115877198397983440924),(1778,6715317474746729463834),(1779,136904701354157),(1780,70374045958161),(1781,932341341542989959),(1782,316942876781513334218327080989),(1783,70374583099442),(1784,12987084355170791555159),(1785,1288077325875159079),(1787,226507985641489),(1788,8590319633),(1789,136903090577553),(1790,842269349196734606),(1791,954873082702602381),(1792,157235464757270),(1793,1288077327485755417),(1794,824254950418817166),(1795,96218610188430),(1796,100617059377294),(1797,75262532173047782775693467),(1798,2486832569359604651334987967713249708720988304),(1799,75263860361138538244448409),(1801,15827720795342619492375),(1802,8264961098570821009495),(1803,810742502202245275),(1805,8264843976938936262711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404182,get4 s2404182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac1cc80871955 0x13042618bc3083e 0x217c47d836510e6 0x133439d87370c92) (w 0x184c3184cab826e 0x32ac3c64df58212 0x1fec0298b2d1c23 0x204c30687ad102a)) (q (w 0x32aa596c4ed0cee 0x14c3d688150ff6 0x204c707878d09da 0x204c3068b2d09da) (w 0x24e233bc4ed0cee 0x37e43a74b2d8d2a 0x9fc48580531bde 0x17444be84f89c1f))) (q (q (w 0x1a44349884b0dc6 0x19dc0be8e0e92fb 0x386613f8dee9c1f 0x387613c827b0e85) (w 0x238c3c284cd13e9 0x27d648584ed1c32 0x27d270cc477139d 0x20ba4fac6771c1e)) (q (w 0x37e43b04e0f8b0e 0x38862c3875e9c3f 0x217c2638a490bf9 0x387c23b8a498c0a) (w 0x387e0be830b00a6 0x20a43df8cab0f2d 0x1eec6554e23900a 0x38963ca88271006)))) (q (q (q (w 0x2ca659482c919e9 0x16dc1af851d1471 0x1e243c8841b13fa 0x24ec26684cb0992) (w 0x1cf442f88610d8a 0x11dc5948e250c6e 0x9fc02983bb1c46 0x19dc48589f51c3e)) (q (w 0x8dc2c3822493eb 0xc2c2ff82ed11da 0x24ba0b1c60502c6 0xc7251cca5d1bae) (w 0x2ca634a88731be6 0xc026f9ce2300a5 0x37bc1338265053a 0x1e4452e885d1512))) (q (q (w 0x273e23b89cf0efe 0x11dc4e78a010f09 0x273e02982d91be6 0x27d433b890b02c6) (w 0xb241628c2e9403 0x18141848cec9bdf 0x163e184858e99db 0x29ca70fc47710b9)) (q (w 0x384e42f86371c26 0x389618282ad19f9 0x29cc36284b908a9 0x11dc713c63710be) (w 0x38a66768def01e2 0x17fc2dc84c70da1 0x11dc555860519fa 0x28040b18df31c52))))) (q (q (q (q (w 0x58e33b890b13ea 0x35843ac817d1c35 0x1b4648587df020e 0x27d616482c51a55) (w 0x5f4500cdf90eb1 0xbf45c94df380a6 0x2f0c6ae831d0632 0x29cc34786250202)) (q (w 0x248c70dc85b0c6e 0x1ff46f98e298f1e 0x14c0b1881d0f62 0xbb20b1c6771216) (w 0x5f47084afd95fa 0x58c6fc87569c57 0x13b402986771216 0x20543d688131c56))) (q (q (w 0x19dc48581630ff6 0xbba0b1c4ed00a6 0x23b411246779c1a 0x15e2476c60505da) (w 0x15e63028cf11a22 0x2c6e30283091635 0x1134706c16309dd 0x36c63028db09c57)) (q (w 0x21a6134808110d1 0x8cc2e08ccf12d5 0xc246d882f1167a 0xc246734e2d8c0a) (w 0x265a718c6051c5f 0x37e43aa4e339b62 0x38de2ab8a2c9c6b 0x1d0a71ccdd502ed)))) (q (q (q (w 0x38ce30282ef1c66 0x2cba71dc1ad0612 0x37b43c54e3d8c0a 0x1f6c3fc87a91016) (w 0x37de41c8df69c7f 0xbca720c60f0e11 0x27da721c7431a22 0x38d40294e459246)) (q (w 0xfac5968b269c8f 0x6fc4ef875c964f 0x7ec126825104c6 0x19940bb812f05e2) (w 0x2edc32483e30c4a 0x392659386050e6e 0x14a725cb270e9d 0x14c6028e4b1c92))) (q (q (w 0x149425b8b669c93 0x1b2c36483270d4a 0xe6c21883610912 0xf141e384fd0642) (w 0x2cb435b86e70e3a 0x19dc178432787d6 0xbb2244c30b0c0a 0x382c67686779b66)) (q (w 0x392426385ff0912 0xb3c0c4830b1c8e 0x3452244c1630c0a 0x36943a1855715ea) (w 0xadc0da81bf0eba 0xc0417782990536 0x98c1328267025e 0x19f418e831902ee)))))) (q (q (q (q (q (w 0x1d6c324869510e6 0x18147258b270e92 0x14c185815505b2 0x14c2778e35180a) (w 0x1ad427983c48d4b 0x1b261c286371492 0x17fc6fc87611c42 0x38d43528605098e)) (q (w 0x14c0c48c050616 0x122630681630912 0x1a9616885931a55 0x2b8c716894115e5) (w 0xb3c35285ff02b6 0x12240c4830b0c0a 0x18a6314868e82b7 0xc2c0ad890b1272))) (q (q (w 0x1d6404082690312 0x58c30284891012 0x378433b415b80a6 0x139a244c2cf0c0a) (w 0x170433bc5a50812 0x38c459e859304f2 0x122624486cb8c0a 0x18146888e1705e5)) (q (w 0xc246f082d115eb 0x12260be82cf0912 0x18fa365c3090d95 0x18a418e463f9246) (w 0xf946d446298c0a 0x281427d84f90262 0x1a4c41c86e302ee 0x134c35141318d1e)))) (q (q (q (w 0x38fc40444d389aa 0x19da26ac90b02fa 0x2cf42c98e31088a 0x312c23446778c0a) (w 0x105407886b508de 0x27544ed8bb71492 0x23b43ca827f070a 0x25ba68ac0530116)) (q (w 0x373c2ff8cfd0812 0x34524b7c6050b0e 0x19dc4b787950d92 0x22c3cb862904c6) (w 0x9e433b46c980a6 0x9345348cd28cef 0x25bc67e826304f6 0x232c4f2882f1c1e))) (q (q (w 0x2f0c31c863d11f6 0x19dc0458605099a 0xbc45de814c94d3 0xc6268ac605044a) (w 0x4c6098861705fa 0x149c2e788531785 0x183c09848538a56 0xc8c4ea88028263)) (q (w 0x6344a682509b53 0x120c66d494d831e 0x131c26985fd07ce 0x4c630281310c36) (w 0x253409884cd1b51 0x40c68a804910a6 0x23b413f89db01fe 0x98c132826712de))))) (q (q (q (q (w 0x22c3648a690c52 0x1e12098c67700a6 0x1f843ce87d91956 0x4c602981310d93) (w 0x4c2429c2fd0c39 0x4c64858aab1216 0x242c27784d51c8a 0x14c0ad817d0912)) (q (w 0x1834409415b82c6 0x1356166815a8913 0x21e24b7caab0c51 0x13f41b0839b0992) (w 0x1b9c1e383c509f6 0x1d841f58b2d0d6e 0x29a640288291046 0x18742a485bd0b9d))) (q (q (w 0xf8c1f286a30b4e 0x34a4394847f0906 0x1d243ad885b10be 0x99413482670ea6) (w 0x3014723862904c6 0x164c6174b2d80a6 0x131c2ff82c9058a 0xc2c0898605165a)) (q (w 0x4847238a691be6 0x62426a890b02b6 0x14c0b18e0d180a 0x32ac3c541899c56) (w 0x20243fc87a91016 0x334a534c17d00a6 0x1694712827904f6 0x279427d83e31c1e)))) (q (q (q (w 0x18e441c88fb0dbe 0x208c3cb84cd1786 0x942596c0530116 0xbc430d81fb003e) (w 0x1a8c09780bf0282 0x11fc24183e502ee 0x34a4497866510e6 0x1e443bf864910be)) (q (w 0x2aa404586050f12 0xc246f74cdb8116 0x846834cdb99b6 0x50425d86a30c36) (w 0x1b8c0bb8a05017e 0x192431b892f10e6 0x13243c487910efe 0x44c66d84cd0996))) (q (q (w 0x22c596863f0116 0x242c0b18a6900a6 0x5f40ad8e0d09aa 0x50c709415b8312) (w 0x41c6aa875082c7 0x62602989cb00fa 0x13563eb8a6f0ea1 0x88402981891a1e)) (q (w 0x291231fc15b0313 0x161c2be881f079a 0x198441081fb037e 0x9a403e8d6d1a92) (w 0x18343ef8759020e 0x14c302863f1172 0x291231fc15b0442 0x32ac3c349cb8b0e))))))) (q (q (q (q (q (q (w 0x1e843f487f114d3 0x50c2668de494df 0x14c3068a6f02c6 0x21ec17d8daa94df) (w 0x1f7c3c789230fde 0x5f4537c22114de 0x18fe277815b0c7e 0x2cb66048c0f14e5)) (q (w 0x35aa66dcdd510f5 0x242c66d874f1bee 0x242c02984d50da2 0x13560ad82210c7e) (w 0x35543fb8e190f0d 0x190443d46d1820e 0x242c36887ef1a2b 0x50c2668e128da3))) (q (q (w 0x1b443ef87d70f0a 0x13540be890b0442 0xb3426ac15b0c7e 0x1b466ea887e8c7f) (w 0x339a6d4c205141d 0x37e43a84ce7861e 0x29a26f0c0531b67 0x1fa43f88de102fa)) (q (w 0x29a60ad80530f42 0x387c3b08d0b1ad5 0x181417a85fd0b72 0x342e4208163098e) (w 0x35745a382f71725 0x404312887f048e 0x1d6c0a18a730c6e 0x342c13487530e92)))) (q (q (q (w 0x216c2a489429a17 0x13343cb84771a9a 0x5f452e826302c6 0x8840298a691a16) (w 0x1e3a31fc63f02b6 0x35ac3ac817d1c36 0x1fbc0a186370c4a 0x18fc40e87b10ffa)) (q (w 0x18fe0ad822100a6 0x2e2a534c2f51491 0x13ba6f0c1770276 0xb745e8463f8c7e) (w 0x17325e8cdd502ee 0x34aa6f2c52b0a4e 0x242a52cc6a514b2 0x135431f8df3859a))) (q (q (w 0x373c5798bd289ab 0x18fe30285870afa 0x18340908327164d 0x13b43f5844d0b92) (w 0x2c9e3068db2864f 0x36ce30684ed1c69 0x36ce6d98dd516e5 0x2dca16ec2dd0499)) (q (w 0x36cc5934df78c82 0x2c9e26a815b00a6 0x36f417182f71b91 0x20743ef81bf036e) (w 0x17240fe87fd0f62 0xc720fec2cd036f 0x1a3c12781fd1216 0x34fc45989531196))))) (q (q (q (q (w 0x18e431e88391ada 0x1d640a18b7304d2 0x301459387ef1012 0x1354276815b00a6) (w 0x2c9e306831c83fb 0x1a3c59382631b9d 0x20e436f84fb07c6 0x27943fa860d1786)) (q (w 0x310c5e1863911f6 0x2c9e3f587870116 0x1a1c18d824705c9 0xe8c6cf46878d26) (w 0x13ec27c8433017a 0x1b8c0ab81591086 0x133434386350c4a 0x202c606878b05f6))) (q (q (w 0x22c04187f90f52 0x1b4430684ed010e 0x13b40ad8053164e 0x2f60fe817d09aa) (w 0xdfc0abc3e30789 0x1a945a2857d14b2 0x13b44048605059e 0x208431b890b02b3)) (q (w 0x228c17281fb040a 0x18e431e86251166 0x248c0458b7305f6 0x2f43f788090f1e) (w 0x56c02981fd02fa 0x18a205ec4d509da 0x1834420860d05ea 0x1ebc0838b9682b7)))) (q (q (q (w 0xb3c1688629060e 0x9a403e8dd502f2 0x2c2c17741fd8c1a 0x29cc324812f0cfa) (w 0x41c30683a38c0a 0x14c0fe87570e9e 0x18346fc41fd9456 0x7f616681fc8867)) (q (w 0x1d8423b830b1491 0x7f430684330eae 0x18346ec41fd80a6 0x18d6219805289ab) (w 0x1d6c3a487531955 0x183402986350e8e 0x33b468841fd83fa 0x354a31ac60505da))) (q (q (w 0x1a1e30686490cfa 0x161c6e782790af1 0x2d613c80b49617 0x2e5a606c1bf0d0d) (w 0x37ec676c0b5059e 0x24bc03b8c0d0806 0x100c6764c0d8c1a 0xa646d88db499db)) (q (w 0x98c5c985a51a9a 0x1f84082815b171a 0x41c20187d90f3a 0x1dc5dc81491c72) (w 0x30340838dfb19da 0x192459486868293 0xb3c6784b298c1a 0x37ec68c80b51773)))))) (q (q (q (q (q (w 0x1dc59487e30806 0x183449780530292 0x98c20189de981b 0x303408387e314ba) (w 0x52630680530292 0x37ec05a82cf0f5d 0x1692606c0770806 0x37ec52987af1b62)) (q (w 0x5dc09782cf0806 0x3034306864910e6 0x183453941498292 0x359c5dc4c0d820e) (w 0x100c6fd8d19148a 0x6fc60681370f26 0x1dc02980bd0d0e 0x1b2630680530d92))) (q (q (w 0x7f405e814909aa 0x1e146ea8bc289ab 0x7f40a486c909aa 0x183465544d5817a) (w 0x1e343d688150ff6 0x14c05e814909aa 0xd0c44e414983fa 0x186c34386a9037e)) (q (w 0x1cf453988cf027a 0x20c04381070c1a 0x11dc23a87bf100a 0x217c467888089ab) (w 0x1354083873d14e6 0x41c497860d00a6 0x40422a44d58c1a 0xd9c35184170c36)))) (q (q (q (w 0x13242fe85b90b9a 0x212c46784c70996 0x181439e885f10c2 0x21c041830b0d0f) (w 0x1e743f0860d00a6 0x2e2c18e46a98fb2 0x5dc0a086868d93 0x19244978873020a)) (q (w 0x1f9c354830b1103 0x1f843ce87d911c6 0x13560a4860d09aa 0x1aa63248a3916b9) (w 0xe642614a398c1a 0x132c39d873711f6 0x5cc6ce88e716bb 0x1834241847f1472))) (q (q (w 0x1fec40a87ad0106 0x2e2e306830b1492 0xc025dccb8d02ed 0x1cf4544884b1266) (w 0x9941338d4d0a92 0x2e2c185862904c6 0x20543d687dd1036 0x1834029815509aa)) (q (w 0x13560a481fd05b2 0x1e32314c60d139d 0x20543d687dd1bda 0x52426a86290ff6) (w 0x526277860d00a6 0x85417844d5859a 0x2540eb8c2c8c53 0x2ce2499c037021e))))) (q (q (q (q (w 0x52c6ba49cf8c0a 0x18d46758cf49673 0x181416482c5132e 0x6c467546358616) (w 0x2e2e036816c932f 0x3372606c2c91c65 0xc2433b4c2d800e 0x18d416482c51c2e)) (q (w 0x7f60fe814909aa 0x33760078cf5128d 0x38ec57ac74315e9 0x18d40fe82c9058a) (w 0x18a20a4c14909aa 0x35020fec605060e 0x390a26ac00b0022 0x18a630283050612))) (q (q (w 0x5260a483bb09dd 0x18d6003800902a5 0x54a05ac4030169 0x1b72675c011001e) (w 0x44678800f1a32 0x50c3eb4ced8016 0x33ae1688cea9a7f 0x33ac18782791b49)) (q (w 0x18340c48605059e 0xfc62b80b899d7 0x1b40b68ae307fa 0x2e5a1fec60d061e) (w 0xb3c1688c171a2a 0x8840c48ceb07fa 0xc3c5c541898c1a 0x2f40c484ee87fb)))) (q (q (q (w 0x165a0c4c2cd0292 0x165e187860509ca 0x29ba5c5c2691ad9 0x62616681490312) (w 0x2d1a537cb290fad 0x1a1c17a8841048e 0x189408281770106 0x1f9c0a18bb714e6)) (q (w 0x1f843ce87d911c6 0x18340298a6f19b6 0x25f418e46878442 0xfc24bec60d0c0a) (w 0x389a537c69d0d76 0xbd44be4b298c1a 0x25f623b860d1082 0x2e4c1868d5d1101))) (q (q (w 0x305c42f82991886 0x100c16485a50b26 0x25f413182690ea2 0x1fdc23b8b290202) (w 0x18343d087e90fe2 0x257c417488180a6 0xbdc6e9887e92fb 0x29cc5a386250202)) (q (w 0x257c0a1860d176e 0x98c20185a51c1e 0x201441487bf1922 0x257e029860d1a16) (w 0x29741238a69168d 0x50c5db862510fe 0x14c440895f08ee 0x62434382210c1a)))))))) (q (q (q (q (q (q (q (w 0x18345e841498292 0x5260a484ee8313 0xb441858da51a25 0x98c6f6878b059e) (w 0x14c30287db1922 0x202c3d487f90c1a 0x1a1e166814909da 0x14c0adc08b02b5)) (q (w 0x157c1678cec9103 0x257e2d285a71b62 0x1cdc534c4bb0789 0x4bc131895e9653) (w 0x6fc3ec8df492bf 0x9440c6801f12be 0x48430282f103f6 0xf8c555812f089a))) (q (q (w 0x5dc0a0813d1652 0x24bc31286b50cca 0x22c3068bb70c92 0x524343888100a6) (w 0x18945dc4687859a 0x257e51c8bb70206 0x352c51cc5570b4d 0x5dc59482b707c6)) (q (w 0x192431286b50cfa 0x1f9c045860d176e 0xa646698a890536 0xc2c6d2895f1726) (w 0x98c13487610262 0x2014306860502b6 0x204404587bf1052 0x1f9c029814909da)))) (q (q (q (w 0x56c4084bb98d0e 0x36c467a415b89da 0xf8c17782c90b4a 0x1ad40bb8b29025e) (w 0x18343028bb70c4a 0x22c0ad826305ea 0x5245dc84ed1022 0x56e341868700a6)) (q (w 0x924180829b056d 0x99c1328ded1512 0x1834324867d14ba 0xadc2418d828d0f) (w 0xa7c14d8a490b9e 0x1a1c4af86fb1726 0x99c17a867d0e52 0x2974544864910b6))) (q (q (w 0x202c3d487f90c1a 0x369433b468785b2 0x1f6c6f786778c0a 0x9a43aa82630d0e) (w 0x44c6488a8905ea 0x13b430686870fb6 0x377c6e284488d0f 0xa7c18044498c0a)) (q (w 0x18342e7852b12bf 0xf8c13f894d13c2 0x5dc0978b2905de 0x189435a87291786) (w 0x18343028bb710b6 0x253617a808b05b2 0x25325dccbf50b9d 0x2204131826504ce))))) (q (q (q (q (w 0x56c02981490d0e 0x5dc5dc8b28929b 0x216c32086b50e52 0xc0414f860d176e) (w 0xb6409881550c83 0x994131808b0b92 0x1d3c3ce87e104ce 0x1a1c4408269129a)) (q (w 0x4c6029815b0292 0x942084c6310211 0x4c4341463191b6 0xbbc1478c0c8263) (w 0x2edc3128177025e 0xbd42e4808b0c0a 0x1a1c098868300a6 0x4c60a4815b00a6))) (q (q (w 0x62431281031bc1 0x22c3068bb71812 0x3674364415b85ee 0x18343248a730d2a) (w 0x202c3d487f90106 0x1f6c02982f70da2 0x13b43f586830286 0xb3c5a28b0a8313)) (q (w 0x217c21589d50fea 0x1d446ce88e70992 0x5041f183e507ce 0x1fa43f887d7064e) (w 0x2dcc0bb8b290f42 0x2edc60486250d6a 0x1d1a193c08b0c1a 0xc9c0c4468785f6)))) (q (q (q (w 0xc9e02981490262 0x20a43df815b0fcd 0x62419387f7100a 0x1a0c02981490262) (w 0xb241628cd282b7 0xbd417d87971b4a 0x1a3c13183190c0a 0x20445b988391092)) (q (w 0x14c0ad82cd0fee 0x4c40a484ed0c1a 0x1fc43d0864082b7 0x99c13282630116) (w 0x2c9c0aa8c9100a6 0x62602984ed0fd6 0x2e4c5ae8d6f1491 0x1fe43d4880b1922))) (q (q (w 0x50c17a84ed0c1a 0x2942193c2f700a6 0xc9a320c31f0642 0x56c30681891bee) (w 0x1a0c02981490262 0x1f7c17a83a28263 0xb442018a588293 0x232c57e415b859e)) (q (w 0x259c4ed863d04fe 0x23b20c4c1070c0a 0x1d62193cc6d0b0e 0xc4c0c4807d02b6) (w 0x14c3ef81070292 0x204c41184ef05ea 0x4c441182cd0262 0x9a403e81888293)))))) (q (q (q (q (q (w 0x204c185815b0eb2 0x9a418a418989de 0x1a2c1938a588627 0xb4420186cb1c2a) (w 0x20e434783130eb2 0x13bc0c4878f1496 0x1f7c0a4882300a6 0x208a0a4c1311026)) (q (w 0x5260a48131059a 0x31920c4c60b0d51 0x41c0c4431384f6 0x14a0c4c1310fbe) (w 0x4c40a4860b1402 0x1dc3cd8db0864f 0x34ac13180b50b4a 0x100c30582c9063a))) (q (q (w 0x18dc31282c509de 0x38a430586490d2a 0x14c05e8189064e 0x182c3fe87b1103a) (w 0x52609888130292 0x35b46a481b7049d 0x56c3ac826900fa 0x232c31b890b0286)) (q (w 0x18f431288b312a6 0x50c0298a230c72 0x204c3ef81490fde 0x2d44fa415b8262) (w 0x35ac43f875900ee 0xb3448586370c4a 0x5243f78053017a 0x2c205ac15b0262)))) (q (q (q (w 0x36ac525415b80d6 0x1fbc17d81431026 0x4c405a878f0292 0xb344858e1a8313) (w 0x2d43c781890fbe 0x1ff43d8881d00a6 0x5243f781431026 0x34aa05ac4ef0262)) (q (w 0x5dc0978e2d05a2 0x276456141498fde 0xb44522868b0313 0x93c0da81bf103e) (w 0x1a940a4863d1196 0x18144b7890b059e 0x1fbc27688090116 0x39c22441498fbe))) (q (q (w 0xf40df812d103e 0x7ec14c8d2b04a2 0x22dc1788b930cee 0x5dc3c7812f171a) (w 0x199407881031786 0x18dc3248c090c4a 0x1ff43d8881d0c0a 0x1d6413187ef0116)) (q (w 0x19dc69541b784d2 0xc9e16882cf0d16 0x1264193890b036d 0x98c13487591212) (w 0x202405e87df0292 0x1fbc02980b509da 0x37cc52e40bd8262 0x19da0dbc0bd0293))))) (q (q (q (q (w 0x1d641648def0d16 0x44c0db826304d2 0x1fbc05a8053017a 0x7dc51340bd8262) (w 0xc9e5af87de836f 0xbe417b820312a1 0x93412780ff0206 0x1a54332817b062e)) (q (w 0x207431b86490c4a 0x22c3ef87fd0f62 0x5ee0a184ed1012 0x6fc40f81891489) (w 0xb3c3528563036a 0x22c302817b1216 0x5ee3ef84ed1012 0x18fc5e1890302b1))) (q (q (w 0xc3c11c82350f1e 0x242c1678b451a56 0xbd432e8821064e 0x13b4404808b02f6) (w 0x2f402981490286 0x29620a4c131016a 0xb3c16886a5199e 0x242c6fb417b8c0a)) (q (w 0x98c276880902f6 0x20220bdc2690eb2 0x62602984ed1bee 0x5641e28d1b1041) (w 0x18f411a83e31146 0xb4443f8d2b14b2 0x5ec0c4890b059e 0x2f40a482690eb2)))) (q (q (q (w 0x2d427688090116 0x130205ac0530262 0x2ec205ec4c30dca 0x20d40b441318c0a) (w 0x56618187ae8293 0x3c00580110df1 0xc3c1868c1682f7 0x11d41f388608313)) (q (w 0xa2420d85b68407 0xc9e11e80ae862f 0x30921d1c28912e5 0x8145194449836a) (w 0x19762c88a448ac7 0x131233bc4cd13c9 0x3442352c1410712 0x1b2e0f986c98466))) (q (q (w 0x1b463fa86770f0d 0x20aa372c1bf196d 0x336237cc80f122a 0x4d40bb48818a3a) (w 0x1fd46b5875e916f 0x236e04587ea9197 0x21fc484cbc30f0d 0x33c46888130929b)) (q (w 0x11e407d8e268263 0x1dc4243881092a3 0x25ce24387f692df 0x27d668984ed0f5d) (w 0x1db2484c8db1211 0x3ec681497392e6 0x289e6b487569403 0x1de2519c08b1785))))))) (q (q (q (q (q (q (w 0x1b3c63d4a4988f2 0x161c6664a5982ee 0x22fc1d585a495fb 0x50c3a84b2794aa) (w 0x2ca60bc817500fa 0x66a5d8c32d0969 0x2f9a5dcc115022e 0x1f063e082970066)) (q (w 0x11aa5e8c2f502d5 0x87c2c04c0d869e 0x3c0058cf6843f 0x250e42d8942984b) (w 0x5e40ba814311b5 0x11b41b684b498cb 0xd3c43744b588ce 0x333e2dc8600999b))) (q (q (w 0x255a0edc03303b5 0x222c1264cdb840a 0x326e64d88189117 0x33ae3b684790fd9) (w 0x33b63b184790f19 0x33de3b080811021 0x338a023c1f9008d 0x52c0fe41f98482)) (q (w 0x62618581888297 0x33320fec5df15f9 0x17845804afd89da 0x2cc60c78b309603) (w 0x36da5d9c17d1765 0x5f426d4ccd8656 0x23e629488f889b7 0xa0242bc60910ad)))) (q (q (q (w 0x6b44c542818322 0x28163048a049317 0x2972671c60b1271 0x9e44ff4d0b8c16) (w 0x34561878da493ff 0x350618f89fd0ff5 0x34426a4c19905e5 0x35843a84d4b846e)) (q (w 0x35a64918a729acf 0x28fe28b8a3f0961 0x35be289849f1621 0x11f640c847d0ef5) (w 0x1fba6bac1c911e1 0x2dea3f6c7ed08ee 0xddc0224b7b800a 0x14d4011834086ef))) (q (q (w 0x2a861988aa08683 0x14d202ac0551661 0x4d41714b319b32 0x2afe2378abe9b07) (w 0x2f0a6ccc6251299 0x367e3c3875100fa 0x23142ff4da59a1e 0x318e631825a9b57)) (q (w 0x14e23f6c7ed0fed 0x105419885b7136a 0x3c44dac46708d6 0x36d61078d109b67) (w 0x35e26dbc1c91939 0x1ac0c34d79811e 0x37726dec0b70166 0x4544e04dc987c6))))) (q (q (q (q (w 0x26fc59a49c18526 0x23be08988ee937f 0x374e16180db052d 0x1784178830919b9) (w 0x375410a8cdc9bab 0xbbc149819699bb 0x44c6e64dd585e2 0x37666aa87f29b9b)) (q (w 0x29926eecd550fd5 0x119c1104a658122 0x25ca6f0c46f08ee 0x25ce07881131086) (w 0xbca3b3c8ef0ecd 0xb5a477c21b0526 0x1d9c0d381ab0242 0x17841858dd48243))) (q (q (w 0x80c1f7808c8ecf 0x186c30a86a30c5a 0xcba30ac0190202 0x123e247849916de) (w 0x1312316c04f1931 0xdfc64c4ded8186 0x21fc03b8df38c22 0x1b54312881b0286)) (q (w 0x217c55f84c09beb 0x186a55fc6370daa 0x1a8a6fbc6a30c5a 0x64c2db4e0b8996) (w 0x1a8c30d8e0d8322 0x27f40828101066e 0x15b2709c41b132a 0x1b147094e158b06)))) (q (q (q (w 0x2f2e0fd8bca9c2f 0xc2c17881af19ca 0x2dc270cc5e119ba 0x23c5ce4b7180d2) (w 0x386e20d88ae811f 0x31f2580c2931601 0x86c6a44c7d8836 0x2222477c5e311de)) (q (w 0x2226486831d04c6 0x1b140068bf317cd 0x23a411084770c6e 0x1cf442589e297e7) (w 0x2f9a6a4c85b0d1e 0x18945f984e312e6 0x2f9e474800d0c6e 0x21fa5f9cc391335))) (q (q (w 0x385c31b46158c2a 0x132c264873d1276 0x1fca61cc04910be 0x265461c87b70c2a) (w 0x13242658d411bca 0x34bc31286c51096 0x12431b873d10be 0x185611084770486)) (q (w 0xa6469484cb0f71 0x8445b88d1107c6 0xc74131823104ba 0x14dc0c983250d06) (w 0x1a3c39e872d0a72 0x1ee604c847f10b6 0x18ac30e826b0119 0x239c35182f905ee)))))) (q (q (q (q (q (w 0x21fc5ae86830032 0x20943f98dd90286 0x7243dc87b71002 0xa5c19883bb036a) (w 0x120c4b9846b17e6 0x1a3c271846f08fe 0x3431b885b0c4a 0x23a430a82430092)) (q (w 0x2e842bd408d97ce 0x8741c8809907ba 0x18ae526832e8c2b 0x19c23dcc2751b6d) (w 0x27f42db8b3306be 0x24ec31b86c50836 0x1a9470946718e7a 0x2e025d0c41b0df2))) (q (q (w 0x1a3c4f14b818662 0x1f046f049e38e52 0x11dc110897308d6 0x18dc31284e308de) (w 0x8d44cb497391d2 0x2f9e2ef81fd12d2 0x1fd405d851d0ce1 0x1eaa338c7f30f46)) (q (w 0x1b7423089fd1702 0xf8c31b86c50c4a 0x26a23d5c47710c2 0x295c1ec83290756) (w 0x2e866f28ba09703 0x2e843db86a50c1d 0xd7c4738b810df2 0x26544fe83310042)))) (q (q (q (w 0x2ec6f283e30836 0x37946a086710f56 0x1b5449d84c90996 0x217c43087290d8a) (w 0xacc42d86370e7a 0x23a4046822108ee 0x7241e7825e8ce3 0xabc008839304ea)) (q (w 0x177c2c3857712ea 0xf3c2638e1a879f 0x25a42bb837f032e 0x19c45e785df0b0e) (w 0x234474822108ee 0x18aa338c52112e6 0x222237cc32d07ea 0x11ac2108dd30a3e))) (q (q (w 0x454271846f1bc2 0x23447486710242 0x9d40e4825a811b 0x216c34783c08243) (w 0x25a411a81fc8783 0xa8e15382a283fb 0xf62153c7b919b9 0x62c69644e392c2)) (q (w 0x1eae63f86e68ce3 0x1ee6033805f0c21 0xf7a444c40314c9 0x2f9c4be49738806) (w 0x29963ea8269049a 0x204403b833112e5 0x1b14604892f08b2 0xdc45484ba18c6e))))) (q (q (q (q (w 0x24430883df0162 0x11c447343718806 0x354423082030702 0x41430783711022) (w 0x1df40be8ba10202 0x1efc40d841b12a2 0x1ad40248829100a 0x20b4711806b0c6e)) (q (w 0x2fcc0788e0086e3 0x147470c4c399022 0xdc461c8889105e 0x18947118df90ec2) (w 0x1c4439d86ff0c6e 0x255a1b8c08d105a 0xf74417897d06fe 0x1d844088be70806))) (q (q (w 0x21fc6b58b7300ee 0x189437f83710fee 0x20b43ea86370e76 0x29921b8c08d0a42) (w 0x206a444c7d500fa 0xcc443249579be6 0x116c0da846d12fb 0x24ec4ab89b5052e)) (q (w 0x1cf407886d50e5a 0x20bc28e8d550c6e 0x1c4441686150132 0x18563fb81430a42) (w 0x35e40fd8881105d 0x291c3b08277011e 0x18dc39d86250dfe 0x1fdc0a186151022)))) (q (q (q (w 0xdc4388882d054e 0x3c44df408f811a 0x206c3b0841b1742 0x1f5404789c11bf2) (w 0x1be41ca42a7811a 0x2f9c652840307ba 0x2dcc3b080771022 0xa9c3fb888910fe)) (q (w 0x18dc32486250cca 0x14843ea808f001a 0xcfc58942a7811a 0xa74146866d000a) (w 0x1b5449d86a50b6e 0x18dc39e8b330d8a 0xb64477882f0a3a 0x106c40287bf0566))) (q (q (w 0x1fdc6fa8bb6800b 0x34416881b000a 0x234153808f0176 0x11ac12b845a800b) (w 0xbd419882eb08da 0x20bc0da868310ca 0x3414988ef166a 0x32b43384371822a)) (q (w 0x1be466989b5091e 0x221c0908b9d0a3a 0xf3c03b8227105e 0x131c43f8797179e) (w 0x1cb449d82f505f6 0x1cf43418abf0c4a 0x45400684f10c6e 0x141b887f70286))))))))) (q (q (q (q (q (q (q (q (w 0x20b404782a70a42 0x1a4c18c4005811a 0x1c9c58b845886e3 0x1184101833908e2) (w 0x80e31b86c50836 0x20ba22dc5e11ba9 0x131c1c28bcf079e 0x1fdc0a18abf098a)) (q (w 0x105434182f508b6 0x80c40d81151336 0x1440886370daa 0x20b441487bf0a42) (w 0xa9c04780bb001a 0x75c5fc4005811a 0x74404d8920811f 0x9840f78db48407))) (q (q (w 0x10944d742a784be 0xf7a1e7cbdf0012 0x1a1c3a8445b80c6 0x18562488b6e891f) (w 0x18aa247c48f0631 0xffc249848b0922 0x1f561b783568d0f 0x2e145e6819b17c9)) (q (w 0x147438b419b869e 0x22261c689aa910f 0x22fc4d485891355 0x22264cc84911112) (w 0x2952477c43b08c9 0xe524abc8bf0752 0x7c402149af800e 0x1d2021c5a706fa)))) (q (q (q (w 0x2c405b81f18476 0x26fe2a98ade936b 0x3ba4e0cb0505e5 0x1692077c12d0556) (w 0x1b3c5b04a659972 0x6fc3184abf9086 0x1e9e1d787a68c63 0x145e20681830a2d)) (q (w 0x29ea582c60b1021 0x346c102813905f6 0x2d2253dc8210f1e 0x377a589c2e504c6) (w 0x161c5794b4984ee 0x12f619484bc96df 0x23125c2c2050e05 0x29043a84ba18922))) (q (q (w 0x29063f587f50f0e 0x2e6a5efcbc30f15 0x1b41124b9b83aa 0x10545474bf980d6) (w 0x2232547c46708d6 0x7342ad488d9206 0x52e0a5800e8ab7 0x308261cc0f91c01)) (q (w 0x31fe18c826305ea 0x32b621c843f1421 0x1e4a6a0c2631aad 0x31fc18e4a339466) (w 0x161c56189a898ff 0x355e2af85a09aa3 0x1cce1c28733097d 0x35ae5088cad1905))))) (q (q (q (q (w 0x33be5c78cef0699 0xaec13180771b35 0x21cc33e831d02f2 0x4540cb4d798d2a) (w 0x30ba626c2c3189a 0x30cc617c6051862 0x192e682864a9b37 0x169450d83ab1525)) (q (w 0x3ec4694d0587fe 0x36d6153805291a7 0x11526dbc25d00a5 0x32041e449fb93f6) (w 0x1c5fe4c818672 0x11625fecc8d1436 0x15744624c8d91a2 0x304c3f14dd98bba))) (q (q (w 0x3f44fd4c13902e 0x377e01581dc93f7 0x1f8c3f982891825 0x10142cc8a3c9827) (w 0xb9445887cc9bc3 0x96c5da825c9be7 0xe146b18818976b 0x210c69a4df5878a)) (q (w 0x83c3d74d3582ea 0x385e19c889c9c27 0x30d270cc07f02f1 0x2a841e34c358bc2) (w 0x386e03581689543 0x387e24084850d45 0x22aa711c2ad05a5 0x30f2455c385040a)))) (q (q (q (w 0xab42e082d303de 0x389e202865c9c4b 0x24a2714c09107bd 0x1b40c34115822a) (w 0x45c3e949298166 0x22c1e347d389da 0xf9426584fa9c57 0x38ce079861a9c5b)) (q (w 0x31e21680c70d31 0x2fc00f80510c35 0x38040bb824f049a 0x7e045883910a2) (w 0x2da126c593177d 0x170451849299252 0x291411e89de977f 0x38e62c58c5a9c6b))) (q (q (w 0x2c2606c4ed1819 0x5840af812d106a 0x56e048815a9c77 0x1bc0b481290171) (w 0x38fe13188408253 0x390e0c1841d0a31 0x161c52283f516ad 0x37ac04c81989c8b)) (q (w 0x24f649e83e09c93 0x2b162db8ac50989 0x2452725ccf505e5 0x151a46ecc0711ba) (w 0xcc49e4e4d83a6 0xaf422484589c9f 0x36aa224c621119e 0x14a6d5c58716de)))))) (q (q (q (q (q (w 0x4d447b4e518cea 0x395635a8c489ca7 0x17ec12682a91a55 0x18342d0855f0c0a) (w 0x30143a64e579216 0x29b23a6c4ed1012 0x106c2d8871d10e6 0x1dd428e874d1026)) (q (w 0x2d43c78821098e 0x165c60185ff00a6 0x1484119823904e2 0x1704695832f13fe) (w 0x157c72b85b90b86 0x29142d08c01103e 0x183448586050b4a 0x14c5f18d6c8b2f))) (q (q (w 0x24d43ac8ba31042 0x18141e6840307aa 0x223c45c84ef0e3b 0xaa44e48d2b0d16) (w 0x12f42738ac30b82 0x20d41d7890b0c0a 0x27e2273c5970c1a 0x15f44b4837f0a36)) (q (w 0x14c04087331042 0x34ac11982710836 0x7bc5f787590b72 0xdd420788091502) (w 0xf8c3028cb115e6 0x208453c880886eb 0x170420d896912c2 0x207c27385f90a42)))) (q (q (q (w 0xf8c6f3830f18ba 0x242c40983751586 0x139e2cb86050c1a 0xaa42738b431a55) (w 0x242c30283751586 0xdd630688130b2e 0x152419c88871041 0x8d42d1881f0c7e)) (q (w 0x2d0c69582391bce 0x106c4d889611012 0x260c2fc85b90b82 0x18141ba84c70bfe) (w 0x183440985971216 0x18146ac8a5e86eb 0x5c2988cc689cf 0x28c71583c5103e))) (q (q (w 0x254c31788a313b2 0x198431c863d036a 0xf8c3d8881d1c02 0x59a00bc35d00fe) (w 0x11a44dc8425019e 0x12f40c5801701e2 0x14c05a883515e2 0x8ec13885ff1586)) (q (w 0x16e430282630472 0xdd44b088090eb2 0x26c42738b431a56 0x18342cb890b0b82) (w 0x228c68d83c4802f 0x2f0c49a863d1042 0x2bcc3c78ac317a6 0x202403f80171a2a))))) (q (q (q (q (w 0x17044d889610eb2 0x2d0c69583e30c0a 0x1834273890b0b2e 0x14c03b8ba2802f) (w 0x25a44108a7b14b2 0x4e427688090a42 0x131c45c878f06ea 0x223c1848de7061e)) (q (w 0x34ac00b85fb0bf2 0x181430684e71686 0x22c6da40179216 0x151440f40a380ee) (w 0x311a067c3310672 0x33c22b86c31146 0x11bc1f185871042 0xb2c3ef80fd03d6))) (q (q (w 0x20d42fe82a91a56 0x204c2cc85930c0a 0x236425487751596 0x33e48580170b22) (w 0x14c40f8be31a8d 0xf443ac825f0a8a 0x33c4048d4d07aa 0x7ac16587df01fa)) (q (w 0x204c3ba82a91a56 0x20d456584a90bfa 0x164c485860511b2 0x5c2cc859d0b22) (w 0x1bfc3908b2e819f 0x5e414486390fde 0x181403f80f91612 0x207c3ba851d0fbe)))) (q (q (q (w 0xdac29f82cb05a2 0xcbc29187591012 0x170469589b112c2 0x166406785f30b86) (w 0x16442c985831216 0x33e00b85871042 0x34aa1bac55f16e9 0x2c62212c2d1059e)) (q (w 0x1e3c49189e50d9e 0x17f43ef8ae3098e 0x177415482c70aba 0x2b2c27744e78c0a) (w 0xeec4108d5909ce 0x164421287750b0e 0x139e48580170b26 0x33c27383751a55))) (q (q (w 0x139e48580170b26 0x1fbc4a3812f1519 0x17f420d84c7157e 0x34ac6ac82a90542) (w 0x13b440980fb06ea 0x10943ba84e71012 0x242c3028593019e 0xa2446b4017802e)) (q (w 0x5e3068016819f 0x157c1658e250bb9 0x13fc2828b4c884b 0x27f2212c605084a) (w 0xaa42fe44e78d8a 0x165e30285c30a8b 0x10a317c60517dd 0x15741ad817f0302))))))) (q (q (q (q (q (q (w 0xa1c1978aff0a32 0x3c2e089b3032a 0x33c466980110016 0x13ac27485910b26) (w 0x18142fe85ff0c16 0x1092021c01709c2 0x38dc416435b85a2 0x171c38c832b0a3a)) (q (w 0x206c2dc841b0a46 0xd6c7078811070a 0x182c27584e90b0e 0x18142fe85ff0b06) (w 0x5c2708043084b 0xdd428289c88087 0x14c2cd8c188c7f 0x26cc1c289810bba))) (q (q (w 0x13ac31f8d131a1a 0x41c3b446618b06 0x32e40da81c90fce 0xe144c0805304ea) (w 0x19846698e0f1022 0x19862c184eb0286 0x198460b835b0fed 0x18145b685070bf2)) (q (w 0x5c30584e90442 0x19862f98ae48a0f 0x104419c89050ec1 0x155c2d2882d07c6) (w 0x50c592860b03e6 0x198466988110fee 0xc3c11085070be6 0x13a402182f50616)))) (q (q (q (w 0x5c270860b09d6 0x11644688e188087 0x6043be876101f6 0x2b7c198851902fe) (w 0x147441685550a7e 0xcbc20d85230e32 0xabc1438567070a 0x171440d8e0f1022)) (q (w 0x160c2fe85b90b86 0x13840218983061a 0x5c27584e90c0a 0x60c3b040438c16) (w 0x29b452385190efa 0x20b4439855515be 0x1c64262851d0dae 0x148c143832f0836))) (q (q (w 0x4dc40d85b90b8a 0x141e408838512ea 0xb942628209082d 0xccc26888b311f6) (w 0x294452c86390676 0xe1409b807f148e 0xcee47d8c988667 0x390c3be8a6d0c72)) (q (w 0x1fdc19987610822 0x141c2fe82f5060a 0x160c2c88e0f070a 0x1efc408881b1306) (w 0x20ba199c1371052 0xce420d87170a3a 0x16e42a4882d08ba 0x20442fd85a11322))))) (q (q (q (q (w 0x14c4cf856c882f 0x1fc045897f0ec2 0x279452c86d300ee 0x105c2c18e0f070a) (w 0x131c46285010552 0x13a440d86050666 0xcce09b84eb1022 0x22c2d3827500a5)) (q (w 0x23142808a590ac2 0x383c6698425098e 0x13ac30588110b26 0x263a20bc605184e) (w 0x7cc669442589d6 0x141e12685a10b4a 0x17e42dc8d5b1479 0x206c2758605084a))) (q (q (w 0x1986283840509d2 0x19841e28385105d 0x18e431e89531146 0x10443b0807f148e) (w 0x13ac408850707c6 0x1df416487e68a0f 0xcec31c8a6d1496 0x8fc7078cd3070a)) (q (w 0x4dc19984170a0e 0x13a43cb881b1022 0x1d72199c60b09d6 0x2e74130874f03a6) (w 0x15a42b6851d03f6 0x292c26286d312fe 0x291c1c280770836 0xcee0bb808b00a6)))) (q (q (q (w 0x105e1108b2b0f5d 0xcec283c6cf0989 0x344a19dc41b070a 0x3432330c4eb0b2e) (w 0x105c330833b0b2e 0x161c2fb85f30c7e 0xccc2748583047e 0xc42367c0170086)) (q (w 0x270a188c62f15ea 0x93428084050816 0xccc3028b430622 0x1b3a38bc0170086) (w 0x2d0a367c717026e 0x5ea38bc63f0be6 0x1c8611f85f70b2e 0x1e4c3a3814315d5))) (q (q (w 0x379c1f184110f0e 0x1c84188824d0612 0x1b3c3c5878d0e2e 0x10c19984eb09d2) (w 0x30044624311802e 0x1b3e30285ff0a02 0x13fc38bc5f11bb1 0x343409b833a8e43)) (q (w 0x17f42e1835b02f6 0x164c2c385830c0a 0x1b3c39083330d9e 0x170c6ec433b8666) (w 0xd6c4d98af5082e 0x1982390c4e90442 0x164c1ad89b30e2e 0x1644390833b0b22)))))) (q (q (q (q (q (w 0xccc18886cf0b26 0x2b7a00bc043002e 0x39042c240438a46 0xcce1d483928623) (w 0x181a10fc5e3043d 0x2c668433b802e 0x70460a435b801e 0x8bc062829d067a)) (q (w 0x14d44ee80510a52 0x16c42db85331062 0x1cb42628cd90ad2 0x1ac447d86ff12a6) (w 0x1461c2851d0d5e 0xf74059805d03f1 0x706166818480bb 0x20821c9c60d1a55))) (q (q (w 0x2312330c7591ada 0x242c30ac9990c2a 0x17746ac83928d9f 0x32c42ae87178b26) (w 0xc5417d878e8e43 0x21fc41c868f0c1a 0x180449084e500ee 0x22e42ef81dd17b2)) (q (w 0x31b45f782c70552 0x98c43589410726 0x16442d085d71532 0x18540f78721065e) (w 0x1982399c6cf12c2 0x25a445c86618c1a 0x9c41198cfd00a6 0x98c2908733049a)))) (q (q (q (w 0x16442d085d71532 0x18540f78721065e 0x3712399c6cf12c2 0x1ccc2d385a50aba) (w 0x24d2399c6cf12c2 0xe4c232824d0796 0x177c5f784390bf6 0x5c30a858716da)) (q (w 0xf2e36785c11392 0x17be00b85ef0c0d 0x112c09280c901d5 0x2f8c32f40c988ce) (w 0x118c3e080eb8c1a 0x197e1e9825d00a6 0x4444c580eb00a5 0x2f8a075c39305a6))) (q (q (w 0x96c02986610c1a 0x197c23580eb0582 0x22e42f780c90842 0x9341848239046a) (w 0xaa41c98593191e 0x272400b86150656 0x1b3c5df83cb0b82 0x19d43ef40c98e66)) (q (w 0x20743fe881f1042 0x327402980eb8c1a 0x22e416381ab03ba 0x16642f0839310d6) (w 0x18042fe85930b36 0x18542e484210872 0xf2c2e089c90bba 0x1a02169c6cf177e))))) (q (q (q (q (w 0x20843ef851d0c46 0x22e22f7c60d103e 0x152400b85ef11d2 0x18ea2f7c0f10bba) (w 0x1e3c28e89ed143e 0x22e4306881f1042 0x181c2c98c8f0bc2 0xcc42f782c70726)) (q (w 0xb4c233846501e2 0x27242a483cb0192 0x18542e08bbf0bba 0x5c399832b0d9e) (w 0x12344b083448193 0x93413e43cb8192 0x2b2c2c883ca8bdf 0xc241c943cb8192))) (q (q (w 0x2f1230acc6d19fa 0x25ec300462384aa 0x197e13e81b1049a 0x16942d085570c46) (w 0xd3c57e88890b22 0x124431588c5065e 0xf2c48583ff0916 0x14844b440c98192)) (q (w 0xf2a311cb4b0797 0x1584579862304a6 0x2bc45c083df0b42 0x5c4cc88c51322) (w 0x1fda2b0c90b07fe 0x1a5418a46238c16 0x1e5c17d87cd0dae 0x98c27084c70c16)))) (q (q (q (w 0x137452b836f11e6 0xffc00b8999118a 0xb64110841b1216 0x2ef44f9814c862b) (w 0x242c1ff801705e2 0x138406483150c46 0x15842c385eb0bee 0x32920a6c90b1332)) (q (w 0x5345b8822504a6 0x161c52b836f11e6 0x137446285610b26 0x5c48583ff1332) (w 0x8962e085dc829b 0x89a18ac59f12c2 0x8cc00b8b7111d2 0x37ca18ac14d062a))) (q (q (w 0x1e3c20d82fb0272 0x185445c85618c1a 0x17040fd81ad0b26 0x26466446cf898e) (w 0x1cce1118227000e 0x168c3a6c55f0c29 0x1b3c39988d90ed3 0x12241fd801715c6)) (q (w 0x25845df85c10192 0x1b3e0a6831507fe 0x1802443c60d103d 0x1cca444c593046a) (w 0x2efc367888911d2 0x32400b89610b82 0xe5450d46cf829a 0x169c5b885910aba)))))))) (q (q (q (q (q (q (w 0x3442468c9df0b4a 0xd2452b48d78552 0xc5436788d08693 0xc560a680c9002e) (w 0x1b3e16882cf1a21 0x17ec468c9c911ad 0x291439c488f911e 0x1ce66588961065e)) (q (w 0x5c39c85c1111d 0x177c2c380c9029a 0x167c2ee4315862a 0x235e3068820911f) (w 0x33e30680cf0fbd 0x8143968b3100a5 0x147453688b50c76 0x22d6306878f0eea))) (q (q (w 0x323c0a180cf059a 0x157c45c82a90726 0xc542d187690a92 0x2efc44380c90912) (w 0xfd419785c1111e 0xffc46b814d07f6 0xcbc2e088d905ea 0x33e0a683fb07ea)) (q (w 0x131c57182050ac1 0x23643b486011172 0xfd419785c1111e 0x15861ff88d707f6) (w 0x2640a780dd0329 0x2ed401582c1057e 0x14a0cac25b04ba 0x10e422381950ac2)))) (q (q (q (w 0x17743b4860115c6 0xc5444780cf11b2 0x2efc2e080c90912 0xffc1fd83f5065e) (w 0xcbc5df83cb029a 0xc540a683fb07ea 0x16442ae8a94819f 0x373c2d289df0b4e)) (q (w 0x9341548392832b 0x18042ef8bfc857f 0x154c2cd85d70bf6 0x177218ac1950aba) (w 0x1c5c2d043cb9ab2 0x5c06482bf062a 0x33e0a680cf06ea 0x2314658855d0a79))) (q (q (w 0x33e0a680cf1332 0x235c1028bf7110d 0x18343ef414d9172 0x260c1268392888f) (w 0x182c41745618bfe 0x223e3058cd28e2f 0xafe4858375057d 0x2606067801714e9)) (q (w 0x262e31c86ff15b5 0x244c4c7c60b0ef9 0x6142fe830b0442 0x29c4197841d0882) (w 0x33c23780c90132 0x2604462851500ee 0x267e48583ff002e 0x11bc24f89130ef9))))) (q (q (q (q (w 0x1692489c60b00ee 0x16441dc817f00e2 0x1c6462832f0962 0x1c430589131035) (w 0x32450d80cf133e 0x14541ee89bd0662 0xffc00b8981118a 0x332c43f40719216)) (q (w 0x1c42f082210c46 0x26f41ee833100ee 0x32400b890b07fe 0xcba038c0cf08de) (w 0xffc24e8a1b1c4e 0x250412a8c408773 0x6542a98e451c6a 0x26040388a1b07ba))) (q (q (w 0x244e00b80c9019e 0xb1c45c8bdd088d 0x379c300499f9656 0x19f44cf83930b26) (w 0x15044fe81b50d8e 0x2b7419885231452 0x324244846f0aa6 0x11041fa8b57106a)) (q (w 0x22d24cfc0cf12c2 0x8e445c85a30a92 0x1804647861505ea 0x26040d685931112) (w 0x33c22080c90912 0x1f1245ac88711ae 0x243c2d147c58042 0x5c154839303de)))) (q (q (q (w 0xac16381dc921f 0x2e6465c825d0726 0xb2c16383928057 0x1ccc015805301d6) (w 0x17f42ce85e11172 0x22d42ed890f0c02 0x12a45ab88350b92 0x267c4b0844107ea)) (q (w 0x33c4c083b91226 0xae03880170192 0x1802038c07710a9 0x16842ea855f0bde) (w 0x5c1fa8591032a 0x2d5a1dcc0cf0192 0xe3601580cf071a 0xffc1c686f91525))) (q (q (w 0x260406480171216 0x1c468445ef8056 0x11bc0c2830d06b6 0x6541388275082e) (w 0x33c0158a37002e 0x180406485ef1302 0x129c1dc85a10baa 0x5c5708981146e)) (q (w 0x17bc06789b30756 0x33c24e81510056 0x1f12038c5ef1302 0x26544fe8b6701ea) (w 0x3d620d88cf1276 0x160c30085db121d 0x147407a87010ad2 0xe543ba8049116a)))))) (q (q (q (q (w 0xfd421484410942 0x182c1bf846f10da 0x221c06484890bde 0xac51b87b10ffa) (w 0xe344108981019e 0xd12024c0710c1a 0x12454883950756 0x32400b85ef071a)) (q (w 0x1260158981019e 0x1c620d814311f9 0xafc2fe85e11172 0xcbc52b84410662) (w 0x39145228a370b22 0x5c4858489133e 0x2604067846f0192 0x3d6024802b06fe))) (q (q (w 0x27020a8c60b0f2d 0x164c182888f1406 0xee62f085f90bfa 0xee411080710c45) (w 0xffc1ef83310a46 0x34034806300ce 0x10fc24e838d072a 0x32400b832d0882)) (q (w 0xac1bf80cf08de 0x1692038c0f50092 0x12862d085570cbe 0xcc449e82550a8d) (w 0x148c20d814311fa 0x260c2f082210c46 0x155c2508271111e 0xeac1c785a50b42)))) (w 0xffc20e8a37071a 0x11bc06480170962 0xac1bf8981019e 0xae03880f50092)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,614087780911355069657749913697),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,1826945),(15,124836680667683414369230882),(18,70427603630808318149271692),(21,136353334558849),(33,8634121188617777496270),(35,128103306305670),(36,126457729908865),(40,12359800471727045754959),(41,1425454),(42,247610677356250354299502420008),(46,4807480784314668964044092661153928),(70,614087780911355058662230925409),(71,1053969320290738311),(81,842272097505501199),(90,123160269013145),(94,856684733725530249477381898246),(99,16617236416925606785221221818539524102),(101,8117414157133615882380),(102,116560246309013),(103,118761148514433),(113,8117409665079062012051),(117,579425459885146880910949834799),(119,534854175943384603354314457224),(122,123159195025537),(132,118477903405421912725274630),(134,968367938397724810),(138,8191327264458348617875),(141,117659959230615),(142,136903627759817),(144,100617059385513),(148,36558171682014199202284711022618157201),(152,71032620078056829302931594),(153,123615100178949695544115210),(157,14351864159359312551942),(159,117660227911766),(164,65591937173778705698422924),(165,8228090128972100378763),(166,896339319089573957319850295343),(167,12483526811),(168,136349911883804),(171,1504317179809054734),(172,64684505060910222651138134),(173,62871780292669494613074056),(177,576514084792098875),(189,810742502202245148),(196,103915124400186),(202,9187478465486337466544),(203,94018043199622),(204,98416089710726),(205,69823657410009292784877702),(210,14905419600110310195234),(211,92918531571846),(212,95117554827398),(213,99515601338502),(217,194620672491619),(219,15503999145),(224,1121496923335000208),(225,10846928735012546469894),(226,10847144907794660253719),(227,10847144912192706764806),(229,792729753027199111),(236,819750800968704134),(237,1035937327380496551),(238,1035927981128999046),(239,1035927981531652230),(248,918831641232777354),(252,130302598029450),(254,1058470169931104430),(257,70729798237272470224715911),(259,2170465435547780508135207559380998),(261,10994520702001000833034),(262,10994736874783114616842),(271,1058470170803527819),(272,14362820694),(273,1053944579064430763),(274,136904768684245),(275,1053944578930204810),(294,13960192173),(309,175930450714641),(320,2028404386284037923462673126735878),(323,15101231313),(326,11289668611578937106450),(330,100067639189650),(331,837770147146154130),(337,137453718905011),(339,842272098110193806),(343,137455598272717),(346,1013431976446197920),(351,123159262503041),(361,65289927318524403541049473),(366,91276150149420264703877134),(368,121510599196848),(384,247606446115881701997610811420),(392,269893900589953972688499326982),(393,127007485927569),(394,75264229453665793757274300),(395,1666385744035799095),(403,71635238106271946609098888),(409,121509860958346),(413,2048129),(416,487301631484064890391735115939970007236679),(417,12027736546106405347334),(418,136905037127888),(420,579425762153675467284199104716),(421,999912930219769991),(422,1040453574210543817),(429,810744151738220686),(440,28723642428),(442,16711811241),(443,792725903058739334),(453,262466865186225991416331493382),(457,1008905284121591937),(465,270248416926547994),(470,62871706699349633019265160),(474,70370489188366),(476,41211017349272293643665034581116076161),(480,1126020861712605272),(485,9187523506980705968257),(487,118211392749703),(505,1013429227197423769),(507,8670969627573977489550),(508,1126036810805772469),(510,8117346603139205382289),(515,123709286916241),(523,9187469458284666486870),(526,123709622419609),(530,129207717585117),(535,13726043988679308247090),(537,6509944849),(547,123157517180982),(548,1042415336882693115867868577814),(557,8191291231262612177035),(558,129206576595145),(560,576517383058546767),(574,8634040080387332194393),(580,123159664664662),(583,11806753962476375638032),(588,119311441690777),(596,136903761952921),(599,1117015867454570648),(601,235851150450710),(602,614085967522769794793001386134),(606,123160135016604),(615,8560329705972183711912),(617,123314123386407213708361757),(618,810742502202146832),(621,1013431972486389905),(623,9187491980683265704093),(625,999915679401984198),(627,235851150450758),(635,13208413748962376736809),(643,157785422118938),(645,66498926812497295967461516),(651,8302034751047320412305),(655,136355079839911),(656,1884387),(657,1917155),(670,1121526614914212056),(674,137455329837237),(679,1621353597059530792),(680,1621361843598065704),(684,1121523315976626377),(685,1121523314097250473),(688,75566571598044391097565313),(689,1414189110826254383),(700,8707921671310967931048),(703,1121523315976560841),(706,200118431744044),(711,1058468520529338524),(715,136904164737205),(725,999917878961135687),(735,1675405039931916340),(769,3473536),(775,14351864145614343323654),(776,69521425946094037854437510),(777,14499438098204019736582),(778,75264635345091306299129985),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,229255959691314),(784,3449143),(785,136351925149754),(786,3514655),(787,3547451),(788,1004406633303179418),(789,1117019165653860552),(790,1558293301570953227),(791,15839518901),(792,4722830383870988599310),(794,12483518599),(795,3506304),(799,1121530462735163561),(800,43435205804046),(801,14499591230488700059682),(802,70374583099418),(803,14499591248083033849922),(804,3539072),(805,8228090126223656927371),(806,3186983),(808,3285287),(810,3186987),(813,1013431976714281105),(814,136904701509837),(816,70730425237390097400594479),(818,3547439),(820,247603725700719154157431570448),(821,3219763),(824,4543804506497413293108400376414352),(825,3383607),(826,297137951994645632740961476655),(827,1558304301452484637),(828,69519950035413760782459014),(830,3547447),(831,3383611),(832,170428262178838),(833,794684),(834,747785909949320968928634470447),(835,1035951623917723855),(836,75566128632955950789484595),(837,1008910232930549856),(838,80273610948675),(842,3547457),(843,70372435574806),(844,2028448957264014187361744988487686),(845,9187491980684071370912),(846,14647165200672710262850),(847,3187015),(848,14942313105852063088706),(849,15052993570294320398402),(850,190222692925451),(852,8590385174),(853,1126029114627186893),(854,2892111),(857,136904701657286),(858,3514703),(862,194069708595270),(864,4722803382616941322262),(866,3514711),(868,98967926169768),(869,128105185681579),(870,3383643),(871,136900741783705),(872,104580717310647218790326330),(874,3514715),(878,1035908187906162790),(881,3514721),(882,13208350699117684908079),(884,3252597),(888,2941263),(889,2941056),(891,259998239548003133278107533346),(892,1117019165318291656),(894,59485386955573298366970991795922845730),(895,3416427),(897,3948044635120364806186),(904,1116972981198831736),(905,1053922586415644778),(906,3383667),(907,136355146375274),(908,4280131072690821414986),(910,4543811935649507332753128168357947),(911,968387729405624455),(912,75263897385247020460343425),(915,4722758341122505392198),(917,576487143736950822),(918,3449191),(920,12322906983028797079631),(922,9187528005080359206998),(923,70375254491216),(924,75264340192681429619605711),(925,3408000),(926,3440768),(927,1126020867686047932),(928,100067437764751),(929,98968060395688),(933,157236001726489),(934,75264635345096256584638593),(947,6899906528621179781254),(948,75264635345091306299195521),(960,175930450862109),(961,1121520016837714127),(972,7504788689187307978678088982134850),(973,19194404878),(975,819735405792378934),(977,837749804301860922),(979,14832738480),(981,23690879104),(983,963869287847886934),(985,1008886590141939808),(988,69521425946094034700296326),(990,1053937981860438171),(992,69521020050158875686846614),(998,1558296054108479517),(999,130306356682952),(1000,116009685147786),(1001,972895730905047175),(1002,1049465170840576134),(1014,9150593984536695742522),(1048,196819561537603),(1049,196819561537571),(1050,14832836817),(1051,999912930287362190),(1052,3383583),(1053,2629919),(1054,21542158358),(1055,9150621011629736509529),(1056,8590426160),(1057,19193618454),(1058,1288165845353037846),(1059,29059186736),(1060,19261292592),(1061,3449209),(1062,576527280542384176),(1063,123157785346075),(1064,3383599),(1065,123616354679154344234074141),(1067,544999333096521808),(1068,4722803380417380696078),(1069,3383424),(1070,70376865300568),(1071,70375254491224),(1072,70375254458448),(1073,3481959),(1074,576519583088295974),(1075,1035907085977903119),(1076,4722722300228710776849),(1077,972895730972352647),(1079,8191331766408306016398),(1080,954876934080757899),(1081,3547423),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,2434136767347830231678982132613144),(1085,157236001726519),(1086,108205613165563492789141574),(1087,19193618446),(1088,1630361895893065770),(1089,1013431976714248337),(1090,15570935984),(1091,126458870636646),(1092,134155183956139),(1093,216198623455821838),(1094,184171888844814),(1095,1116991675178483841),(1096,10589557101030798262323),(1097,15772483792),(1098,1040449725315334286),(1099,1044962122311065775),(1100,137454725906634),(1101,136905573990601),(1102,188022327394326),(1103,963850593868234838),(1104,2892097),(1105,3481935),(1106,2744448),(1107,1013431976446206112),(1108,123155503915032),(1109,32341717509559933328547854),(1110,4722803382616403951638),(1111,4722803382616941281354),(1112,2842939),(1113,3416379),(1115,157234122432526),(1116,123157785616442),(1117,2028448957264014187371642338213922),(1118,123709555335328),(1119,1040449725382910154),(1120,8301854576272678174774),(1121,6973711533054597242934),(1122,15101305032),(1123,1040432131049119914),(1124,1062977069368320145),(1125,10552591554738914148399),(1126,2810167),(1127,3449175),(1128,9187577545776375890091),(1129,396364600662245401),(1130,38690090862199362336251929),(1131,128657893892202),(1132,1121530463540412625),(1133,927843781712404495),(1134,3800425643785501401102),(1135,1040432131183337622),(1136,1396148323769171990),(1137,9150593984536427307062),(1138,4722803379867625242649),(1139,14315123807345938333762),(1140,1818811),(1141,16779059415),(1142,70730388542092227409985708),(1143,9039904513996642492614),(1144,1058448728581857446),(1145,127558450012336),(1146,1121531013229125840),(1147,1414163272303042586),(1148,4021732510230617849890),(1149,3416411),(1150,3247018815225405685786),(1151,190221686333466),(1152,136353804197974),(1153,2744607),(1154,360331405596770321),(1155,1126029113016328365),(1156,10552465453950152687663),(1157,16644833409),(1158,2629760),(1160,67103057766500568564629638),(1162,1540287703315832911),(1163,1040432130981970062),(1164,1035930179346415677),(1165,70371965583374),(1166,121508115734677),(1167,1053965465020031072),(1168,8633913992245169733770),(1169,123155772080155),(1170,842269899086766219),(1171,932347939015483531),(1172,554660008236503444125805297800),(1173,1117022465396441256),(1174,1035913683047768091),(1175,8590114830),(1176,14564270256),(1177,8523328107792261324935),(1178,1126029113016426669),(1179,8523395675534191083655),(1180,175930450763793),(1181,3449203),(1182,8634076139426088599690),(1183,136351657074856),(1184,97318457409680),(1185,70376865202264),(1186,999912930018443345),(1187,102816485359770),(1188,137451504312474),(1189,576493741612089370),(1190,157242646298638),(1191,14564352146),(1192,70375254450201),(1193,3416435),(1194,13959536689),(1195,8634116679520457720015),(1196,1121520017039089872),(1197,21476384896),(1198,6973711533059362496566),(1199,289708194589033360018655952924),(1200,14228791503),(1201,1126029114626760843),(1202,1126029114626662539),(1203,157236001693710),(1204,15772434602),(1205,1121512869407883437),(1206,96216797241383),(1207,9150512885652569923662),(1208,137453718380605),(1209,999912930018467982),(1210,15772385461),(1211,1666385743700254775),(1212,13651135607830917881938),(1213,136355885293748),(1214,896286701772398630),(1215,3481963),(1217,137454792966325),(1218,103915594293390),(1219,932341341543014539),(1220,13355929156954645553199),(1221,1292592473864724554),(1222,136904701657254),(1223,136349643448344),(1224,129757875929289),(1225,1044962122311188519),(1226,188022394642454),(1227,137455598010541),(1228,123709823844559),(1229,69521425950599287017750662),(1230,1040449725315760270),(1232,999917328870465671),(1233,8191349782456284315798),(1234,8191349782456284356758),(1235,118211393175753),(1236,1117022465396703432),(1237,123709622509772),(1238,851282596235452572),(1239,128656552321159),(1240,14228791441),(1241,136904298930380),(1242,515044717463179285298995609736),(1243,16644415640),(1245,576519582752784426),(1247,9187519004480657604814),(1250,137454792941781),(1251,576519583088328746),(1252,136905573990569),(1253,136904970133712),(1254,9224493554122834444493),(1255,8228090130622240235674),(1256,157236001456153),(1257,70374918864922),(1258,576519582350196815),(1259,247613398214211335395356065798),(1261,30239925387278),(1263,136904701509808),(1264,13960085609),(1265,226513354956888),(1266,1558304301116940317),(1267,8523206506205483950226),(1268,1044954424790089901),(1269,1126034609567867050),(1271,1040449725517127830),(1272,4503209977636230425253699359350927),(1274,8228058599376661692494),(1275,70374046162970),(1276,522471439019425866),(1277,3247018815224130453529),(1278,188022394642502),(1279,136903426154641),(1280,188024609234969),(1281,127008761110697),(1282,1585333595798102089),(1283,576509136654090262),(1284,21476286592),(1285,3394592767815082098710),(1286,576509136654090295),(1287,576493191252230170),(1288,69521425955105635693084872),(1289,999913480378728583),(1290,8191286724913869807751),(1291,123708951314567),(1292,576490992228941846),(1293,69521425946094587946287304),(1294,193520556769360),(1296,122105197364106410166902818),(1297,157236001693722),(1298,75264635349595458031550680),(1299,10552501459652729757722),(1300,136904701657257),(1301,1548385),(1302,8560329705974331457736),(1303,1040455772629557383),(1304,136905574113496),(1305,10552573523844911456303),(1306,190221686227003),(1307,121510599155912),(1308,127007553093801),(1309,75264118786712700272099528),(1310,9224435015574619799756),(1311,614086269754220192650973413528),(1312,70729761343769477317886010),(1313,1040450275608510671),(1314,136905037242576),(1315,157235464585233),(1316,8486186877131357364311),(1317,157236001693725),(1318,1117019165385400520),(1319,2974031),(1320,355825057190330382),(1321,963869288183242838),(1322,8634116676221453066444),(1323,8634076139976448901318),(1324,481935742965334030),(1325,2842752),(1326,1048624),(1328,1013431975707648145),(1329,123616539322239865447612450),(1330,8634013077484957196454),(1331,810743601982406702),(1332,12322843919989092868110),(1333,175934545068080),(1335,247613398288011824690650169360),(1337,8590147606),(1338,122060355002569),(1339,15772401851),(1342,70376529518642),(1343,70374918905885),(1345,2941275),(1346,3948071662766114136143),(1347,999917878962192582),(1348,1048636),(1349,157786093273114),(1351,549710667369743574252695142414),(1355,70374918905882),(1356,1121523315238363341),(1357,3984978661712146915407),(1358,1126034062026694813),(1359,492746647754446132791208009302057658155042),(1360,827011049595584393299989028878),(1361,792729753094414482),(1362,1126034063167815853),(1363,846849518089030855946956030024),(1364,8590172174),(1365,1548416),(1366,1126003273485410331),(1367,203426093613138),(1368,136905641263280),(1369,8590417949),(1370,1126029114627178700),(1371,9187519004480456212680),(1372,1544872125906493528),(1373,2068998919981883390543564107759622),(1374,19194404886),(1376,129208186962093),(1377,1126029663242092732),(1378,441397848425512986),(1379,544757697290793403921059741836),(1380,15680795426521300615238),(1381,136903762043084),(1382,14462706768234112671750),(1383,9224435015574619922637),(1384,8670969628123868012742),(1385,110025605509579661912916011),(1386,1117021915305377992),(1387,127008761258182),(1388,127008761372873),(1391,8560329705974532849870),(1393,14832697501),(1395,13208332681419164295238),(1396,1126036262123962585),(1398,190221350682683),(1399,190221015138363),(1400,15839338695),(1401,15839338672),(1402,8228090128972368904348),(1403,194072392720413),(1404,1630361895557636173),(1405,13318999609771288756258),(1406,8523373161384681005198),(1407,127008761258150),(1408,70729060353993773749002378),(1409,15839592529),(1410,136353267327054),(1411,9224214310052061986962),(1412,30239925411854),(1413,8670974131721683140753),(1414,9224218816400803995787),(1415,1058449279075721355),(1416,1013431976714731680),(1417,94907133470422605081296911),(1418,1558304300445851707),(1419,2028456387322359833842973107478546),(1420,157233853972505),(1421,1058468520529338522),(1422,122060220801225),(1423,1925342),(1424,999917878961135639),(1425,129207381868717),(1427,8634116676221453066416),(1428,1288131757673406486),(1429,136903963140277),(1430,7600896313669523464214),(1431,9224218816401273946282),(1433,70376529608786),(1434,842273746773524627),(1435,968376736504135827),(1436,7896048723000072126550),(1437,10402922518),(1438,137455329575085),(1439,129207381631133),(1440,1044962122311327951),(1441,16712040617),(1442,16712032425),(1443,576493741612023834),(1444,127007083323537),(1447,15570698321),(1448,69521425959608685430431946),(1449,1612347497450889286),(1450,16616688715106468934918845048620662790),(1451,15772360908),(1452,8228094636420488208523),(1453,19194306619),(1454,70375254368282),(1455,576493741612130330),(1456,190221686292539),(1457,1126029664987168970),(1458,129206576324753),(1459,13726043988679308509266),(1460,136905641001160),(1461,1044956623813607624),(1462,16376488156),(1463,15772229808),(1464,999913480378474635),(1465,157235464855599),(1467,1117015867454570701),(1468,13960085673),(1469,1338782651207984607975840436797446),(1470,1582191371073917348503010435743750),(1471,1044962121035997319),(1473,66526963793945),(1474,32342381650906028492415023),(1475,15089733922307694616582),(1476,1040449725315375251),(1477,58827831894033),(1478,1823994135250690054),(1479,123709890822301),(1480,175930450862133),(1481,14905419600110645796898),(1482,1126002723327918234),(1483,819754099772031030),(1484,12483682473),(1485,1040428282691068039),(1486,96218677125262),(1487,1058449279075868826),(1488,123709890961623),(1489,96218878656654),(1490,8191286724913870004363),(1491,8486322025257252274310),(1492,129757137567931),(1493,96218408689806),(1494,1044962122311000233),(1495,75566534713555746016280714),(1496,9150593986187239162008),(1497,1013423726149181585),(1498,8597218666330316988586),(1499,3506273),(1500,1022435325195247754),(1501,1040428282691272873),(1502,1126003273486385299),(1503,136904701575381),(1504,194069708595222),(1505,19193372686),(1507,968388282986668167),(1508,1634898480936575074),(1509,1630433368712503394),(1510,8191327264457341853834),(1511,136354878316717),(1512,8117288054694580748349),(1514,9224214310052397531275),(1515,788210208669253766),(1516,7933036814229268979851),(1517,69823804979453883109982342),(1518,170428262178854),(1519,1288142753595244558),(1520,1008921229388414992),(1522,1040455773166624934),(1523,1117021915372273838),(1524,1666395639640449079),(1525,1062978720112394410),(1526,124808462950539),(1527,16779149493),(1528,127008760782983),(1529,69521425950597084236365958),(1530,11812020305),(1532,8633859946850014077069),(1533,8634121188615428358312),(1535,1035947225669755014),(1536,136905037054153),(1537,1126029114627170474),(1538,113259361722383),(1539,12322888959833724805134),(1540,70374046162966),(1541,1540279456911474743),(1542,1040450275608486038),(1543,927843788289327131),(1544,1126029114626908330),(1545,8486466146493447061518),(1546,163425616307353245215308726278),(1547,837768498281513018),(1548,810744701695393960),(1549,9224218816401273733266),(1550,56826413423925238221193362),(1551,842269349062525062),(1552,9224218816400871252138),(1553,9224218816400871252141),(1554,98967590600871),(1555,1126036262123700404),(1556,1126002723126616218),(1557,16644464807),(1558,10470252679),(1559,67404514350052445080846486),(1560,137451504312490),(1561,11745444009),(1562,842273197957423274),(1563,9224214306203972616334),(1564,1288072927828631577),(1565,157786093314074),(1566,127558450053296),(1567,6863013050369096958087),(1569,1008908581582118970),(1570,15772483760),(1571,1504261104783188038),(1572,1504261104783187982),(1573,1504311682250915854),(1574,64986515114354248252702858),(1575,8670987641421523443850),(1576,1035927977034801206),(1577,96768768680078),(1578,9224430507025579335855),(1579,1450112),(1580,96768768532615),(1581,136905037242544),(1582,1004417629291913387),(1583,1126029114626924717),(1584,1067480117562171565),(1585,8633913992795529773222),(1586,1288142755608256534),(1587,26599578134329822517215302),(1588,576519581544865806),(1589,96768768688143),(1590,136905036882101),(1591,231453774987314),(1592,619045284277963150819650183312),(1593,1013431976714764500),(1594,9187582054326020571352),(1595,137455329960124),(1596,136905037152437),(1597,1558304301116940314),(1598,1666390692912095282),(1599,11807042209897038299264),(1600,31435871780660140250316814),(1601,569519521424225368697598492872),(1602,13355929156955920621615),(1603,1121523315976298665),(1604,1508732266602610702),(1605,137454792704093),(1606,1292580927314640918),(1607,1099008064873668765),(1608,794672),(1609,9150422813659485626426),(1610,1117015867252736089),(1611,70428415494743934782554318),(1612,190221350682650),(1613,8634085150470546735193),(1614,96768768655499),(1615,619036517499519420876337610896),(1616,1013431975439237273),(1617,123709084262415),(1618,8634076139426289926282),(1619,8302034750498034778272),(1620,927841582420713487),(1621,38689316013368326393970717),(1622,69521425977623634031263944),(1623,134703866249397),(1625,21475631164),(1626,1044958822836592785),(1627,1612347497450889254),(1628,8744810635517526139046),(1629,130305752514731),(1630,96768767614991),(1631,114912791191690),(1632,69521425950597084236267603),(1633,124806315221163),(1634,9150648010689123573927),(1638,136904298799280),(1639,129757137567861),(1641,1116991675178483832),(1642,12618581870388051640342),(1643,1558304300445851674),(1644,1630361895557521450),(1645,13355924651155659382831),(1646,842273746907775115),(1647,85772310077578),(1648,134155184079035),(1649,175929981001745),(1650,1117022462577959092),(1651,137453718839453),(1652,203417436569687),(1653,7896044216647773003834),(1654,7895909108658951888924),(1655,8523409194030594711709),(1656,124806650757288),(1657,896344153243159276059278270562),(1658,842273747646120104),(1659,9150512881256066572303),(1660,188022394642457),(1661,75564763632450092364177562),(1662,134156257820859),(1663,1062978719843836074),(1664,9224489050522871365812),(1665,1540297598852866070),(1666,579425459922220559778547564720),(1667,576504187979350030),(1668,810742502202212376),(1669,991280),(1670,1053941280395296874),(1671,8590417934),(1672,98967590625448),(1673,927840490828922958),(1674,137450766049437),(1675,8486430115490425069607),(1676,9187519004478308466856),(1677,1008919573410086987),(1678,481935742965604374),(1679,117657945169943),(1680,3948067153118837211215),(1681,8633913996085943459883),(1682,1121526064352821424),(1683,1585337444088807453),(1684,66526963794000),(1685,1008905284121591904),(1686,544755279439118145865691332752),(1687,66526963761232),(1688,70372704051238),(1689,70729023428980979902242951),(1690,157242646298646),(1691,12483526683),(1692,963872585039691799),(1693,117659959230487),(1694,100953939941889616323723278),(1695,102266795638811),(1696,1360184405720948774),(1697,1035926881885814886),(1698,137454792704176),(1700,114357800214616),(1701,130304208887976),(1703,1504245711217672239),(1704,9224489058770416631996),(1705,170430141227046),(1706,8590417942),(1707,136905037054121),(1708,134705208270977),(1709,203424885801047),(1710,14942159963120948363279),(1711,15828315339213513621526),(1712,70371898474513),(1713,100953940049923780578500622),(1714,1121509568456892494),(1715,6862837384138931429398),(1716,1008892087028678678),(1717,69521425977624183921295560),(1719,1013431976714305689),(1720,7896017208799139078230),(1721,9224218816401206624403),(1722,8670811988390934077609),(1723,963874236656844886),(1724,15975668591234340282390),(1725,9224430507023834407051),(1726,1914089222441812010),(1727,932341891634380939),(1728,8523413693231168536719),(1729,1414163272303001629),(1730,2028404386283927211470834052063238),(1731,129757473013905),(1732,963869288183488598),(1733,64684172933940255078326358),(1734,238048227287078),(1735,1013428677307007121),(1736,1013430876934242449),(1737,3959873558),(1738,1878034033922203674),(1739,96768768655375),(1740,235857727684622),(1741,67404514350054094482522262),(1742,14351864157160289263626),(1743,10552375365464125554735),(1744,9597616150),(1745,129208119853225),(1746,86445058993882121242009614),(1747,69823805015482679726301350),(1748,4722848400468722704410),(1749,1126029114559922352),(1750,70375254392861),(1751,10884029392041627942946),(1752,1067475719784079514),(1753,7505377985522599339563604582875159),(1754,842272097506017326),(1755,96768432914478),(1756,136904298963120),(1757,134156257042493),(1758,554660008236408864685138469000),(1759,170434436194342),(1760,14942159969718018203654),(1761,129757875871910),(1763,136905641042127),(1764,932356183070220359),(1765,1126016468498481309),(1766,6752197464743073595478),(1767,15772287152),(1768,188022327369750),(1769,950361788238839958),(1770,75564800543959784178663558),(1771,3288653839),(1773,200118431735852),(1774,927843786410278934),(1775,1035927981128999055),(1776,75566534745091940000866510),(1777,247606446115877198397983440924),(1778,1693423836756484184),(1779,136904701354157),(1780,70374045958161),(1781,932341341542989959),(1782,1558286154745438227),(1783,842273747176202390),(1784,12987084355170791555159),(1786,100953940049993599566864398),(1787,3858165046749624543627380540409872119138213894),(1788,8590319633),(1789,136903090577553),(1790,842269349196734606),(1791,954873082702602381),(1792,157235464757270),(1793,1288077327485755417),(1794,824254950418817166),(1795,96218610188430),(1796,100617059377294),(1797,123314123386407214513717314),(1798,24830951459),(1800,4340821931163030522749803087388706),(1801,64684431242410379890196566),(1802,1630433364417265706),(1803,1540287703248658454),(1804,157235464552465),(1805,66496823744058005491163275),(1806,98968060436625),(1807,123314123386405014953541657),(1808,130301792436240),(1809,134702389592216),(1811,136904701649101),(1812,8191291231262276198539),(1813,1504246261309030447),(1814,1585337444088799309),(1815,137453718954157),(1816,122610311979181),(1817,123615100178949695544049670),(1818,136904701509805),(1820,1121525515335106733),(1821,4482808710675648085050571413897352),(1822,8228094636420958159018),(1823,11879317564),(1825,8302025739450220486801),(1827,927837190414663758),(1828,62568515887658852229988495),(1829,75564763632451192010113178),(1830,1040455772025577647),(1831,70730351734161475378430087),(1832,430839405393967932055610679351),(1833,1414163272303042589),(1834,1932103069383385102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c038ce271365 0xae07a802b0092 0x12600b80710a21 0x169425880ab15f9) (w 0x1c6194832d0b22 0x295c19888d3131d 0x32611086230286 0xf7a067c4030055)) (q (w 0x23142d28af10156 0xb1c07540f59b1e 0x22e41c985c9148a 0x9dc02980f51216) (w 0x16942d081f304f2 0x177c2f0802b0bd6 0x3ae00b80cf0676 0xe4c6ac82bf0c01))) (q (q (w 0x242c6fd85a504f2 0x5c06780eb0a22 0xb4c22540f58056 0xcbc2ee83150556) (w 0x16442f685e50726 0x37ec39080f50b26 0xac07585111216 0x3ae00b80cf0676)) (q (w 0xb1c267897f0299 0x9dc2cd86c300a6 0xcc4244819513fa 0x16441c98a571596) (w 0x33c2f085830b26 0x11bc2ef8523002e 0x242c6fd833b01d6 0x26bc5a840f58056)))) (q (q (q (w 0x53652b8acb17fe 0x33c48580f50689 0x21cc69a40f581d6 0xa5c69d84570d8e) (w 0x2ffc0ed80090062 0x9dc05583df0662 0x1a1c1108d0504f6 0x29d423785df0bc2)) (q (w 0x60419d888301d6 0x3d406780170a2a 0x295406440318056 0x1454018804900e2) (w 0x178401580f51106 0x5c067833b0bbe 0x222a018c0eb08de 0x14c03b8143040a))) (q (q (w 0x9dc1ee88b911ae 0xb8451b88c504c6 0x177c0758a750062 0xac067833b0bc2) (w 0x1834404402b802e 0x2b2436140318056 0xce454d89150b06 0xfa43ac40498a3a)) (q (w 0x10b427a83230d3a 0x10bc16f8c7b098a 0x9c437483930532 0x1614029870b04ee) (w 0x311c66c8201040a 0x1ad436a86ff12a6 0x172429986f50dde 0x147401883851216))))) (q (q (q (q (w 0x107c26240718a52 0x1c24386860f1b82 0x63c10482010b0a 0x1bbc36a86ff19b2) (w 0x2b12064c3850dea 0xc42067c41f0516 0x31ea075c2090402 0x1b5407ac2e51b76)) (q (w 0x336438387050c4e 0x76e1c280cf01d6 0x1c0c49d84350b61 0x239c66c84190e02) (w 0x51c0a2860f01d6 0xcf4064883303b6 0x14a4038831f066a 0x1c62038c51d0062))) (q (q (w 0x24ec25c8b67086a 0x2072064c5690e02 0x82407a41db8c1a 0x51406740f5828e) (w 0x131406484be819f 0x186c39286a30832 0x8c19a80f5019e 0x20c441985350a66)) (q (w 0x1c14313872d0daa 0x1c42b487070e02 0x16842a485d50abe 0x2b2c1cb85910b4a) (w 0x11bc28e80490912 0xe140ed890b0b92 0x8e44388d70062 0x161c4e683a916c5)))) (q (q (q (w 0x242c01185df16ae 0x355c2ea86148047 0x1c648585871126 0x242c2d085d50e99) (w 0xc42378a9a8193 0x164456580f58912 0x1c446b80c90b06 0x242c44380231172)) (q (w 0x164456580428047 0x8c2a98a451126 0x1d62011c90b0056 0xc404080718c1a) (w 0x177c45588d68193 0x5c47441478062 0x22e40a3860683b7 0x98c1f1801703b6))) (q (q (w 0x237444341478046 0xf8c018890b18b6 0x3d44df888683b7 0x1abc37f85690a36) (w 0xc40158385078a 0x10245ab88d707c6 0x123424481db0b06 0x11bc0a3890b1362)) (q (w 0x175444240f58046 0x293c2b741db8c02 0x14741c28205078a 0xc445c81fd11ae) (w 0x1e6c17941fd8486 0x15bc2d981fb04fe 0x1abc43986ff12a6 0x14741c283c50d6e)))))) (q (q (q (q (q (w 0x16e42ea8c4511ae 0x76c0fe85e10bf2 0xec462d88870a42 0xac0a380f50826) (w 0x20d41f180311216 0x221a07ac02306e6 0x319c19883390d66 0x12241f1846f0836)) (q (w 0x26c41c2890b091a 0x8c2048b5711ae 0x10245ab85230062 0x8c07a80c9028f) (w 0x3d60a380228193 0xe4a0a3cb1f0a45 0x316c6438c7904e2 0x31e41c941fd9216))) (q (q (w 0xafe485827104ea 0x6d41e286f10a69 0x2614169c25b00ee 0xb4c12e42df9112) (w 0x33645e48c9c85a7 0xb7c16981fb044e 0x1da446b851d070a 0x168c2a485d516da)) (q (w 0x7f444382bf03b6 0x3d420983b1028e 0x20d41b980c900a6 0x242c018802307c6) (w 0xf12011c02b002e 0x1cb435a8535197a 0x147466c87010e0a 0x8c4d987168193)))) (q (q (q (w 0x3261c280c881eb 0x8c01589b31609 0x3240fd82d2828f 0x20b2064c3850a3a) (w 0x76e011860b1366 0xf8c2ef80c901e9 0x7f60118405028e 0x142400b89c51621)) (q (w 0x27ea169c0230a1e 0x182c3f3877d0512 0x319c1988547198a 0x26ac20e82210836) (w 0x76c2a98623070a 0x177c0fe852301ea 0x15240a382d30bc2 0x10141f1846f0b46))) (q (q (w 0xce40ed41fd8046 0x106c1c28adf18ce 0x3d42f082210a46 0x223c4ba89831356) (w 0xf8c237802b160a 0x26cc01184050a12 0x7f42cf827104ea 0x26ca0fec023080a)) (q (w 0x10a169c023080a 0x161c4d585990056 0x10e011840503fa 0x10c0ed8a9b1201) (w 0x51c07a82d31356 0x11bc0fe85830b0e 0xf12021c023080a 0x1d8467b82691912))))) (q (q (q (q (w 0x76c2a381b50c16 0x106c63383310672 0x3d429183851202 0x122c24e814716ae) (w 0x10141f1846f0056 0x8c02180530822 0x10c14380228087 0x1df407e87e68087)) (q (w 0x241aa41fd8c16 0x169c0f483b90a86 0x223c0ed81fb0aae 0x164c1828a9b0ada) (w 0x178457485fd0b06 0x131409781430c46 0x1b0c35f897f11f6 0x10c220832b08de))) (q (q (w 0x148c07a8147070a 0x2d5c24589010836 0x1274015843f065a 0x25544c442d38046) (w 0x1b4c332897f0496 0x50c10284c50dae 0x14c19d85e10c46 0xcc42a381b503a6)) (q (w 0x26544fe81db03fa 0x148c20d82d3122a 0x2d5c48080f5070a 0x122c24e849f028e) (w 0x10c011846f065a 0x814045888a81eb 0x1784311802b160a 0x169413185df0e2e)))) (q (q (q (w 0x342c3b041478086 0x6140aa84d683fb 0x88434e84950db6 0xf1420c841b06be) (w 0x190447d88a3098a 0x18e431e8a5114b2 0x8c2788a4700fe 0x2c143058829070a)) (q (w 0xcbc1cb87170056 0x9dc0fe80f51322 0x5c28a85a504c6 0x51c02980230086) (w 0x2b7a0a3c5df0bc2 0x92e19789ab06f2 0x13742c88143028d 0x3d4011802b0496))) (q (q (w 0x24020a3c5e10c46 0xca424881db0092 0x1c5c29181470c56 0x3d4021846f0bbe) (w 0x1260158b050046 0x23ec57484c7097d 0x2a6c20d86bf0b06 0x76c4808385122a)) (q (w 0x2c14011846f1356 0xaba0a3c7170056 0x148c12541db89ba 0x1240ed8b57028e) (w 0x12601180f50056 0xd12011c0231366 0x12401180f58b22 0x60428940238086))))))) (q (q (q (q (q (q (w 0x325c2ee404389c2 0x229c15a40499462 0x7bc1508d10828f 0x17dc66682f105de) (w 0x92e2c985e1118a 0x170415acc830845 0x131419e8dc085a7 0x1c8c29988331062)) (q (w 0x1c142df872d0daa 0x14742b487190e02 0x10e414c8b2b1172 0xcbc1c988870852) (w 0x15242ae855f0aa6 0x235c1c2890b0b92 0xea46ab856085bf 0x177c2bb8ab5074e))) (q (q (w 0x1772188c90b0056 0xa1c2d043458b72 0xee61438a44871b 0xfa62998a830989) (w 0x14442f889911189 0x2314286845c8813 0x1c5c4778b6c8827 0x228c1e283850833)) (q (w 0x2f0c482863d0662 0xf8c639807f026e 0x242c01180170a22 0x182c3b0817f0f2e) (w 0x5c01181470306 0x296438b44239216 0x2314286845d026e 0x1e5c03f8423098e)))) (q (q (q (w 0x5fc0c1860b0ec2 0x8c48581470056 0x4dc3cb4423802e 0x14c0458a590c16) (w 0x2a1c38b836f196a 0x2314286818508ba 0xac26384d909c2 0x5c011890b028e)) (q (w 0xcc420c44238846 0x228c1e283c7070a 0xf8c639887f0c7a 0x8c28888e90c46) (w 0x106600b890b0846 0x1062216c60b0ec1 0x1444208842d00fe 0x5c011890b0846))) (q (q (w 0x263c0bf81508833 0x242c0bc8bc301f6 0x2ad42dc8d5a8847 0xe1438b85df16da) (w 0x18f44a988a3078a 0x101428684230c72 0x242c0a3802b07c6 0x106448080170046)) (q (w 0x1444015841288af 0x8c485814708ae 0x27940a8445d802e 0x18e447d845d0e2e) (w 0x144426384e10846 0x8c485814708ae 0x54620c8901002e 0x188c0fc805b1841))))) (q (q (q (q (w 0x17ac38b8d1d0166 0x231407d837b0bee 0x169c2d28dcf098e 0x60c13b8511131e) (w 0x14c21684110086 0x54403b808b00fe 0x242c0a384191202 0xcea059c023002e)) (q (w 0x2cc4628c010bd6 0x5cc22c41518a1a 0x1ac447d88cf098a 0xe1419c87310d5e) (w 0x7e455b875c83f3 0x102c208807f0836 0x148c0a8851107c6 0x8c01580170ace))) (q (q (w 0x2db20a8c0b3089a 0x104403f875f16d2 0x106628884050816 0x36e2211c4130ebd) (w 0x1fc029842304ee 0x5c0a884190116 0x51c05980230056 0x2ad20a8c023002e)) (q (w 0x108e5df85df0a42 0x221c2118d2111ad 0xf8c1d789b1177e 0x131c05980230056) (w 0x152454288d68847 0x277c2d38dcf110e 0x9dc05984c70846 0x106c28e83e88847)))) (q (q (q (w 0xe1459588b90286 0x164c46b83390726 0x373c44385490abe 0x2cc4ef85a70b4a) (w 0x235c20d81f887d3 0x17045df8b6d110e 0x108c1f483e31362 0x1fc029807104ee)) (q (w 0x2cc01181510116 0x235c2a480c882a3 0x2efc5b685dd110e 0x8c1f189b10b82) (w 0xb7a0fcc2770166 0x160c2c98591082a 0x169c2d28dcf192e 0x8c015801713be))) (q (q (w 0x2efc65642df8166 0xb7c20789b103f2 0x1fc029807104ee 0xac00b84890116) (w 0x1c60a880b30046 0x15742ee85f10719 0x3220a8c4d9118a 0x17743ae85490b3e)) (q (w 0x1fc14385c1177e 0xf8c2088ca300a6 0x1c40a885110832 0x1c60598023002e) (w 0x358a064c53d0b51 0x170431e8b6d1146 0x1444639896707c6 0x5c44388170fc6)))))) (q (q (q (q (q (w 0x2cc01182cb00e2 0x144c0bf878482a3 0x5dc69d8447026e 0x1c400b817912ce) (w 0x7e605980230596 0x1444449838511ad 0x228c60383c907c6 0x5c19c81f90c7a)) (q (w 0x2cc2af80710046 0x17042088c7083f3 0x31cc28885130bc2 0x8c00b84890442) (w 0x2d1429142df8166 0x7e40a8438d9452 0x546059838d05be 0xe140bc89030791))) (q (q (w 0xcc422388d701f2 0xb445438c731152 0x5445a289c90b82 0x8c1658071002e) (w 0x7bc06441518166 0xe342af8d6b163a 0x18f44518df483f3 0x16a469d83e302f2)) (q (w 0x27242f881ef05a2 0xb2c2af8071168a 0x2cc0a881f9071a 0x54600b802b0046) (w 0xe4c2c982790b45 0x323c2e089fe83f3 0x160c4c542df8b26 0x22e4300838510fe)))) (q (q (q (w 0x25d4595830d11ae 0x221c1f4c3931ab2 0x2cc2ae855305be 0xf2a20cc15100e2) (w 0x10640fc83cb8046 0x14a0fcc1510166 0x22e413182bf0cc2 0x2cfc67385e10b46)) (q (w 0x2cc1e583930b26 0x12220fcc1f902a2 0xe1428e8c971902 0x2cfc64788d705a6) (w 0x8c01580170b26 0x221c2ae854900e2 0xfa405981f90aa6 0x2cc0fc8553110e))) (q (q (w 0x3aa0fcc15100e2 0x15a42b78af91066 0x1bfc396833d019e 0x190452c8a510a3a) (w 0x21fc0a186390c76 0x2cac46b88b9070a 0x221c2a4807112ea 0x932067c0b30aa6)) (q (w 0x14430083c507c6 0x1224508841505a6 0x235c1c2851d1902 0xe4c2c985210622) (w 0x15742a98887019e 0x8c01580170a92 0x1460a880710166 0x1222067c60d1245))))) (q (q (q (q (w 0xcc4262841b150e 0x23ec011801714a2 0x7e406781770c72 0x2c8c46b41f980e2) (w 0x17040fc837f070a 0x14405980230bba 0x22e41448b0880a3 0xb1c59588a9088e)) (q (w 0x2cc0288393059e 0x1772028c15100e2 0x23420fcc0b30046 0x17ec1bf857d126a) (w 0x23ec2ef85870986 0x5dc52c863911ae 0x7e42ae8ae3019e 0x131c03880b30046))) (q (q (w 0x179c19d40cf80a2 0x2e12028c051019e 0x884520851d0836 0xb345478c351826) (w 0x9c40c28053024e 0x131c27082790466 0x229c63980c91c6a 0x5c195855d0816)) (q (w 0x14403880230056 0xe142b381b10166 0x29640a18a40819f 0x17fc67384110612) (w 0xac00b88c50a22 0x164c02880710046 0x17e2093c0cf0ace 0x5c09384c718ea)))) (q (q (q (w 0x164c05980510046 0x28cc66d8d9e824f 0x6141668bb500a6 0x379c11c82350bba) (w 0x178405985e9061e 0x21cc2088513024e 0xf1435786ff0d6e 0x5c028851107c6)) (q (w 0x49e03883850046 0x5c0938c750c01 0x164c02880b30046 0x33e02880cf118a) (w 0x136446282871801 0x1442c980b3024f 0x18e46ca87e483f3 0x4dc5e187f5059a))) (q (q (w 0x6143ca85e105ea 0x2db464785f90c02 0x144419585c10822 0x33c0a381f918e6) (w 0x1c401180170b26 0x3432067c0b300a2 0x17045b686010552 0x170c2ee41f998e6)) (q (w 0x7e42c385991a1a 0x49e09381f98a22 0x49c2f8889b065d 0x49e0fc84d909ba) (w 0x4dc0a1824b0f0d 0x131c2708a59025e 0x136451241f998e6 0x8c05980510b82)))))))) (q (q (q (q (q (q (q (w 0x33c09381f9002e 0x2cc038815100a2 0x16c20fcc0170046 0x15243578953068a) (w 0x147419c8c810792 0x21fa125c41b070a 0x1fca126c1430a0e 0xee215fcd4318da)) (q (w 0x12420b4311977e 0x296420a841b098e 0xafc2e18143049a 0x49c1c283111a86) (w 0x1c40a880cf0056 0x2cc02881f9002e 0x16ac52842bf8046 0xb640a1824d0442))) (q (q (w 0x49c15f824b070a 0x14400b8151019e 0xcee01180b300e2 0x131c45181570a21) (w 0xe140bb8a590c7a 0x105c2058a3a868b 0xafc12583110a22 0x544067812703f2)) (q (w 0x1c402880170056 0x1e1a125c0230166 0xb4a15fc17b18da 0x144412586010816) (w 0x4dc15f84e10312 0x7e4188833b068a 0xac00b80cf024e 0x1440a880710046)))) (q (q (q (w 0x236430040518166 0x170c28882a900e3 0x1f6c5da8e508167 0x70440687f91016) (w 0x344c3f58c8f1112 0x17e42af859f0bc2 0x2cc0a3860b044a 0x203c28884110816)) (q (w 0x31cc5df85c116da 0x2c140188023002e 0x170446c80510056 0xac582851118e6) (w 0x5c01180510062 0x9c46b281848167 0x143406484e104ee 0x51c05988c50aba))) (q (q (w 0x2c1401880170046 0x30d2067c0510056 0x19d468987eb0466 0x14c2ee81ef0b86) (w 0x1fe440587db019e 0x157428680c90c16 0x2cc209880f118a 0x8c0188147160a)) (q (w 0xac028880d002e 0xb3413c8184819f 0x33c16582c71a26 0x51c28680c909c2) (w 0xc4462855d002e 0x1440158b050166 0x102451840cf8046 0x51c059850d019e))))) (q (q (q (q (w 0x8c0288b050062 0x203a00bc0170056 0x177c3f585230d0a 0x13ec26385ff0bc2) (w 0x1a3c34988510dc6 0x98c13887c91272 0x316c1f187551012 0x38d44ff8de70622)) (q (w 0x2efc00b8d130b26 0x28c42e1838d0aa6 0x16442bf832e8047 0x258471a8a4519e2) (w 0x2efc1c685c30046 0x98c64840239462 0xdd42e189991a56 0x16842ee85930be2))) (q (q (w 0x91418e402b8b4e 0x1cb437f85350ad6 0x216c39e873b0d1e 0x350c28e8c1914ce) (w 0x164c2c3859b1a1a 0x157c2a480170b06 0x5c52e40318056 0x1694059c26300a3)) (q (w 0x219a018c031019f 0x306a093c8cb16a6 0x5462f08009185a 0x23b412f8d3b1b41) (w 0x774303801709da 0x2b8c2c3859b02a2 0x15742f08b2b18da 0xb3c0d8802b0abe)))) (q (q (q (w 0xc416382a90542 0x2443388da482a3 0x3692048c01700ee 0x2446de8671024e) (w 0x1cf431b872d0c4a 0x14c19884210356 0x65452b89990896 0x5c30385eb14ca)) (q (w 0xaa415581b10a92 0x15742c8832f0b36 0x157c0ee81510b0e 0xb3c02385c3058e) (w 0x1d42048c02b0062 0x1f40a181ab1b7a 0x24bc53980dd00ee 0x2b8c21c8053029e))) (q (q (w 0x165c5328d3b0236 0x11c04884ed09d6 0xb3c2af801703ba 0xc416382ab0542) (w 0x15742c8832f0b36 0x11e0a885870056 0x29cc01281431acd 0x2b8c029818700ea)) (q (w 0x13ac2cb8bb51a76 0xb3c015855d002e 0x6c40a88227058e 0x11c06740258062) (w 0xc4154831510d6 0x1c01240918056 0x16442c3859b008e 0xc404884ed0c5e)))))) (q (q (q (q (q (w 0x5c49740258056 0xc6467889c8057 0x1fba012c0230049 0x34ac3458c5d0e3a) (w 0xc6434986e309f6 0xbd41fd83ff07c6 0x2b0c2fc84c7002e 0x17044e488d917de)) (q (w 0x11e1fd860512c2 0xbd4048c0171511 0x1fbc3c0878e819f 0x243439b80dd802e) (w 0x5c2c98ac30bc2 0x46e1ff83fb07c6 0x5c08d87371a55 0x1c208dc3ff07c6))) (q (q (w 0xfec4b08ae30b82 0x94067811b024f 0x25842e089c88237 0x31b208dc0250236) (w 0x21cc2e18d3511b2 0x5461f184fb0dce 0x61e07889a51a75 0xb1c0c381511ad1)) (q (w 0x49c0388439059e 0x46c2e189610552 0x9402383ff002e 0x371c0678070808f) (w 0x5c18c411b898e 0x9408d804682a3 0x11e2c38ac2804b 0x46e2bb83a71479)))) (q (q (q (w 0x61e2f08ab30fd5 0x1e2c0c38aab1679 0x164c2ee855d191e 0x61e16582c71a26) (w 0x70662f89ff1c8d 0x23e413381b90e55 0x814642856f073a 0x1e2a0dcc73b0dfe)) (q (w 0x1f241388d150f02 0x14742d982850372 0x1a3c49d81c1101e 0x8a43d4885b0e7a) (w 0x7061388c228373 0x9e44d885d70191 0x164c2ff8df90eaa 0x1fac18481c10f92))) (q (q (w 0x16e42e085210372 0xb1c689880d030e 0x8c01280170596 0x201c6d98ddc8193) (w 0x2ccc396893b0836 0x177c407851d0e7a 0x16e406486050bc2 0x944068017030e)) (q (w 0x12440340c98046 0x16dc18b85b9082a 0x147439e893b0b66 0x177c3f5880f0512) (w 0x12640686050bc2 0x3c42288469100d 0x152429986970662 0x105439e872d0bba))))) (q (q (q (q (w 0xa242d985b70b72 0x1f6c39e893b101a 0x5c01280230192 0x6e64ad85fc830f) (w 0x131c2f88b030e6d 0xc245a18d1283f3 0x17cc67942258bfe 0x1bfc02482250b06)) (q (w 0x170c0c387eb0e76 0x24ec2dc85b304fe 0x1f6c01180170e7a 0x7e2112c0250192) (w 0x23ac4fa88090abe 0x170c00b86070382 0x11a20fcc8070bea 0x345c43283311b7e))) (q (q (w 0x203440381f90f92 0x1fac39e86210092 0x16e45998415030e 0x3243ed8023002e) (w 0x2ccc20d8225004a 0x17ea0fcc0170b72 0xc6417a8c7f1796 0x152429a8d170f92)) (q (w 0x61c3f581f90bba 0x1cf43968049101a 0x216c347873b0dfe 0x9401180c90fb6) (w 0x94406851d002e 0xccc5b641878046 0x1242c3857700d2 0x5c01180c90fb6)))) (q (q (q (w 0x940c3880f12d2 0x157c71f8c4483f3 0x17fc17a82351a26 0x1a40fc85c30666) (w 0x1f6c02489690aee 0x161c00b80230192 0x14840128187101e 0xdac29f40238046)) (q (w 0x106c5534049945a 0x7e600b8696830f 0x18da112c6c508b1 0x18146144233802e) (w 0xafe30f873a8497 0x1692169c0171081 0x140453b43158806 0x14ec56087ae8677))) (q (q (w 0x86c6c4825b1776 0x227c59c8d7286eb 0x390c0b089488727 0x178c5fc439d80de) (w 0xa844a4816705d6 0xa405843b98556 0x2e3c6b743cb825a 0x189411943e99942)) (q (w 0x3c4204c17507f7 0x1cfc2554413825e 0x14a20cc36d15c6 0x5dc03b8a270396) (w 0x10640ae812c8843 0xd421084db015e 0xc2c097817700ee 0x8842f08b390072))))))) (q (q (q (q (q (q (w 0x106616881eb03de 0x4b4073815f1a01 0xc0414f85d108de 0x1a3c18c831d0462) (w 0x106431d88391096 0x1eb440a82d11036 0x6bc18582d902aa 0x104c59c803903c2)) (q (w 0xe611085e1002e 0x1eba209ca530171 0xc9e072815d064e 0x10662ec82ad05a9) (w 0x58427c87ab0171 0x10642fe84c7106a 0x204c59c80370bc2 0xe4185846f002e))) (q (q (w 0x4b2210c4db0442 0x5d403b80f1064e 0x4b2193c12f02ee 0x2e405b815d0052) (w 0x39c4d84423806e 0x5c41568d8a885b 0x13ec26385fd085a 0x5c131842307c6)) (q (w 0x1a3c36f85e1063a 0xc2c21083271072 0x88459c80370072 0xc9e00b84db1026) (w 0xc72211c15f1751 0x108c09680f1107a 0x108e59c8037025e 0xc2c211841919f9)))) (q (q (q (w 0xc9c00b82210072 0x108e4d880b88073 0x2ce401b80e702ba 0x5845d4442d84c6) (w 0x10840968029015e 0xc9c01c8263085a 0x88459c80370616 0x5e444889da8073)) (q (w 0x181407881eb0146 0x2e2193c017035e 0x7bc203851902ca 0x1f74193812d01ce) (w 0x2ecc403817d027e 0x9ec0944165807a 0x59427f8505083a 0x21240bb416582fa))) (q (q (w 0x1bc185850a864f 0x4fc0be84ff083a 0x5f46c8442189b6 0x57c28083ca885b) (w 0x2ce401b842d02c2 0x1b220afc4db02fa 0xbc41778167054a 0xc1c0ac41618c0a)) (q (w 0x5860b080b882b3 0x584036839d0f5d 0x5f45c78501007e 0x5860ac84db0c0a) (w 0x5ac28c80e7080d 0x10840af815902c2 0xc9a0b0c13f02fa 0x2c405c807704c6))))) (q (q (q (q (w 0x57c282841d00de 0xf40b28017025e 0x4fc0be84db02c2 0x25c6b881ca82bf) (w 0x2ce401c84ef016a 0x6bc0af817d027e 0x2a60548148812f 0xc6414d82310601)) (q (w 0x276c48d88390d1e 0x205409680f102f2 0x55416c87dd0f5a 0x1dc09f801703c2) (w 0x1ac0f784228293 0x52407080e7034e 0x37fa0b0c17d007a 0x7dc4d880b906fa))) (q (q (w 0x39c0b0802d03de 0x52601e817d0292 0x1a3c21a801f0d45 0x12a440d831d0ba2) (w 0xf942638a530252 0x13f427c83e307ce 0x205442386e70e5e 0x204c0be87fb0f5a)) (q (w 0x25c00b81af02be 0x2a42d3401f88de 0x2a60be81f70256 0x1f2c403801f04c6) (w 0x24e04b8093012a 0x2a60a480970151 0x131c0d380e102d1 0x1b9c40384f902b6)))) (q (q (q (w 0x2b43e58847003e 0x2a41318273014e 0x5f40a4846f0126 0x5c01e815f1026) (w 0x2f4418c401f812e 0x36d2049c017106a 0x4b40f580f11c02 0x1b9c34a88730126)) (q (w 0x100c50e80e7100e 0x294c05b83e31362 0x6bc0af881302fa 0x7c04b813f007a) (w 0x12c14d8b548127 0x5e415c82bb0036 0x22b437388730cfa 0x8c40b584c709f6))) (q (q (w 0x2a618e831905ea 0x12c062861b1c15 0xae415d84fb0036 0x19cc371817902ea) (w 0x2a434786931072 0x2dc241847f07c6 0xb440f780f11036 0x1fec3d68815025a)) (q (w 0x57c409817d0fba 0x25c00b803d03c2 0x24e049846f003e 0x69c197836b0069) (w 0x7ac057806b00de 0xf40be812503de 0x24c00f80e101ce 0x1ac0f780b680d7)))))) (q (q (q (q (q (w 0x7e01e817d003e 0x2cec035c949027d 0x37f43d78605002e 0x24e078801f027e) (w 0x252420c8e3b0bf9 0x24c1c98037025a 0x2d646fe87af01ca 0x7c0ac817d0c0a)) (q (w 0x1ac14a4093827e 0x4fc00f815905de 0xe409f85e10012 0x4fa035c17d0126) (w 0xe4c70940978bc2 0x1ac04b8b0d05e2 0x5640be80930072 0x2c2035c13f003e))) (q (q (w 0x3943d7806d1362 0x1eba049c17d01ce 0x5f40b3806d0772 0x85444f409782b2) (w 0x24c60e87af006e 0x56404b80e101ca 0x1ac05a8039003e 0x1ae0af813f02fa)) (q (w 0xaec11881e30601 0xa6400b831d0632 0x1a3c0b3806d0f5e 0x18ec41c80e10c42) (w 0xa40bc8b39023e 0x1f743d6881501e2 0x5640be815505b2 0x1ac03b813f003e)))) (q (q (q (w 0x8c40f383008053 0x212c18e83190ba6 0x13e437386e10d2a 0xb3c237881b002e) (w 0x2943d7812d0532 0x5ac0b384c700da 0x55416c87ad102a 0x5640af881302fa)) (q (w 0xa4035813f003e 0xe404a84ee8053 0x4fc0af817d1672 0xf8c209403980d6) (w 0x211c13184228127 0xdc04984fb0dce 0x227c0308c1c8127 0x5b426380170126))) (q (q (w 0x38407287af00da 0x1ac01c802901ce 0x57c409801f02b2 0xd5200fc13f02fa) (w 0x388c2ee4029805a 0x1ae6f381c08073 0x1b612e8ddf04b5 0x145a049c13714e5)) (q (w 0x25e44188c5094a 0x296539812f1291 0x1312054c01710b5 0x2b61c28cd90b5e) (w 0x150a057c1d51bd5 0x73412f85a707a6 0x3163d78d890aae 0x178418289eb19f9))))) (q (q (q (q (w 0x49610d896881c3 0x180c4bf83850ad9 0x147c1e885a68253 0x97417486288257) (w 0x17842cc83d51586 0x56612b8c208293 0xe5406283db060a 0x5242d285910b26)) (q (w 0x734095853f0aaa 0x4942f086071b4e 0x98c2e4813f124e 0x155461e40c59a16) (w 0x31ca095c8c509b2 0xf042fe846f0b8a 0x1a3c18c82f50256 0x79c37b414990b6))) (q (q (w 0x1a8451082b682b7 0x1cdc2b583e50b5a 0x17f42fd84c70b06 0x250c2e7847f0b72) (w 0x5244098a0502b6 0x1fec3d688150532 0x1ca436f852d04c6 0x180c4bf86490cfa)) (q (w 0x1a3c18c823105ea 0xdac014414990b6 0x73451c825f0a86 0xe1470a40298aae) (w 0x524277812b0bfe 0x7ec10780290f5e 0x25fc18c8c7f05ea 0x201c42d86030d1e)))) (q (q (q (w 0x20642f087dd018a 0x342c131813f024a 0x160c6a24029802e 0x31fc17a81fb0ad6) (w 0x180c347897f0632 0xa440b851d10b6 0x178400b8d0b04c6 0xa609f81251032)) (q (w 0x160c63687350b45 0x31fc0fd820f0ad6 0x216c347813f0bc2 0x282400b860312fe) (w 0x205c28e885b0d1e 0x12b2062c0171032 0xb3c27f836d087e 0x105c3d785c31462))) (q (q (w 0x154c03586070a7e 0xa440d80c5190e 0xa609f85e1024a 0x30c2035c17f07d1) (w 0x86c29083750bc6 0xa609f80290a46 0x1a8409784d10985 0x16c413f842b05e6)) (q (w 0xda42a786fb0b66 0x1fec40a85d10b9e 0x204a062c37f0bc6 0x2db426384fb0676) (w 0x1b8c40d80c50b72 0xe3436687151096 0xc6c34786910d26 0x98c00b878d07c6))))))))) (q (q (q (q (q (q (q (q (w 0x368c17a830b1126 0x1ebc59781e10aae 0x14b428d80e1186a 0x4fc2f1857d0a42) (w 0x2dba062c5230b0e 0x49656189b104fa 0x168413185491099 0x206c09281498b4a)) (q (w 0x16e400b87af0b86 0x33f42f185ff088a 0x3392092c13f0b0e 0x14840d78587071a) (w 0x349c409415b8a46 0x1a4c40386e307fe 0xc2c18d88690f1a 0x1d5c1f1815b05ea))) (q (q (w 0x148c2ab827b1126 0x56e13180170a42 0x4fc3d783050249 0x4940ad8da2824b) (w 0x7ec29080290f96 0x148c09f80c5042e 0x49662b85a6818b 0x134a0adc5c10371)) (q (w 0xc6400f878d10a6 0x56c40d8c95140a 0x4fc13382650bc2 0x1f2c3fd87ad102a) (w 0x131c20888131362 0x216c36f868f14ba 0x104440988610e6e 0x205a00fc02907c6)))) (q (q (q (w 0x7ec31882511326 0x20642f185811bc2 0x201c3ab8081070a 0x10cc409415b86fe) (w 0xf141e3833102b6 0x1ad400f87570102 0x201c32486370cca 0xa43e587dd027e)) (q (w 0x206a00fc3e3018a 0x1e34185812719c6 0x204c2018757099a 0x2184347846f07fe) (w 0x1f2c09f885b0e6e 0xffc40983e30052 0x496092801f803e 0x33f2093c74107bd))) (q (q (w 0x56e0a485b91aee 0x4ac5718e111025 0x1ebc18285c50bfa 0x1eb440a85e10b26) (w 0x56c2cd87cb0ff6 0x155c00f8029027e 0x4942a9881b0aaa 0xcbc2c8815a82bf)) (q (w 0x15542a9881b02be 0x49400f813f0aae 0x206437986e4827f 0x373c6a0896882b7) (w 0x15240ad86490cca 0x205c3ee81bf024a 0x1f2c062801f027e 0x161c3de401f8052))))) (q (q (q (q (w 0x17845f78c311292 0x7e00b801e8053 0x31617787bd05d9 0x49618383031831) (w 0x1f9409fc41b19ad 0xea41ec415b8fb6 0x10ac027869882bf 0x2d743e68a350186)) (q (w 0x18940bb80190daa 0xd9409a8a730c6e 0x1a8a061c73710be 0x1cc209ac47108ea) (w 0x2f0427e4161914a 0xbec5a3416588f2 0xfbc47341678272 0x1b5464c416987da))) (q (q (w 0x5c078892e834f 0x5c39d41b980ee 0x85613880528397 0x95e0d685931255) (w 0x2eea13ec289141d 0x2d5c011429584ea 0x1db407e816485d3 0x15a440141658fde)) (q (w 0x1ce2179c321064a 0xbdc30b43058b12 0x1a5c0b98d9d05c6 0x5c32486270502) (w 0x1d602b80748503 0x3552171c3a70759 0x7cc449430781f2 0x5fc28a41f39b9e)))) (q (q (q (w 0x7a443a432789c2 0x38f219dc21b04ba 0x37321aac5fd13d6 0x129456a436d821e) (w 0x13ac05a4375893e 0x41c646896686fb 0xb8641a82e08727 0x1d121cec91f103d)) (q (w 0x60434d43a988f2 0x30421d6cb8f14c2 0x240c6a743b98bc6 0x2fb44ce43cb9c02) (w 0x86c67f43d197ca 0x7ac4a48d1087a7 0xfa600387b887b3 0x104e03289170f71))) (q (q (w 0x72660c81c918c5 0xe9e1f083a707bd 0x22f428a8a751189 0x24c4639441787fe) (w 0x157c2d34419865e 0xeec56580248843 0x10ae04a834a8847 0x3152216c5df18ed)) (q (w 0x85c1dc44338bc6 0x236304808c842f 0x9aa1dcc00d1601 0x13ac20b426b8c16) (w 0x11160f98b0a882f 0x2ad20cdc4ed0335 0x13a465344478bbe 0xa60d8802888af)))))) (q (q (q (q (q (w 0x104a1bac4a706e9 0xc8c063441380be 0x3ae0c780ea818f 0xf020a4c60b0291) (w 0x14ec2bd43c18c16 0x2e8c0318beb0b46 0x9c4109825b0b16 0x122600b831a88bb)) (q (w 0x23224ac21b04b9 0x1c209408d8b92 0x12762ef8d508827 0x36aa023c5df008d) (w 0x17841aa449f8bbe 0x12863048caa86ab 0x354a252cab908a9 0x98c6cb44ab9bae))) (q (q (w 0x1c57e8bcc8963 0x2f6c5f28bf1069e 0x20dc3e783dc899f 0x134e5d1805289a3) (w 0xcea098c00f0261 0xa8c3a144db92ca 0x136e26d8c4e89eb 0x15f227cc5571759)) (q (w 0x117413885a5197e 0x168222ec58b0426 0x162408d85a50d96 0x1640b844fd9806) (w 0x14a02cc153029e 0x50c3f5414f9bfa 0x142655285f88a0b 0x1f7c3ba83070fdd)))) (q (q (q (w 0x142e02f8152860f 0x846490821104c1 0x1436004800d013d 0x111a0a7c08b029d) (w 0x293c1e244fd89fa 0x142c0b7450f8ad2 0x1640b5405780ae 0x142e724826080b3)) (q (w 0x145e2bb8d4b0b01 0x116228fc3ff16e1 0x237a22cc2bd119a 0x146c29085b704fe) (w 0x150e08387e28a7b 0x10fe21f883516d5 0x355a210c2750841 0x116c4d345558b12))) (q (q (w 0x4a222dc34712c2 0x10341d6455783f6 0x104422b440d89be 0x23d4300445794c2) (w 0x16822b0c59109bf 0x106c46a456d8bd6 0x15ee47d81ca8adf 0x31ea2bec017152d)) (q (w 0x164c03a457f94b6 0x1d66c380b70172 0x1d22c0c2ab0259 0x140426e84e1014e) (w 0x282405c40758a06 0x5c281850100ea 0x47a03ac0a90d1e 0x3400780ef058a))))) (q (q (q (q (w 0x7bc11d81f1000e 0x13a403a80b1016e 0x140426e84d909c2 0xbba03ac4ff0a06) (w 0x4b42c080cd123a 0x8dc2d240a78c0a 0x97c12e81eb184a 0x2532058c2ab0a02)) (q (w 0x13842758c0507f6 0x2dc0588052816f 0x1e143c087d68163 0x5c0da82c11aa6) (w 0x14c6b0848e816f 0x188434780b704be 0x3c469a863b1072 0x13a411080b1025a))) (q (q (w 0x1d400b84ff0a06 0x2bd2058c0b309c2 0x169c2c9802903ee 0xa627085010b4a) (w 0x18140538cdf07b1 0x864054868f12b6 0xa412f825d041e 0x140c26c80b30162)) (q (w 0xa6270801709fe 0x3ba053c0770055 0x13ac014850d0372 0x136428184ff00ea) (w 0x98c1bb402989c2 0x5c42d868f063a 0x231401d803f0082 0x30ec69a40298052)))) (q (q (q (w 0x131c27482211a6e 0x2a2c0ba403b89c2 0x275458d8794807f 0x4bc09b878b02f6) (w 0x1e32020c41b007e 0x13ac01d80410126 0x138400b84c709d2 0x1d5c03b814e8083)) (q (w 0x1b5c4398a4702ee 0x4dc07b835d017a 0x88457a8773118a 0x1e3440a87ad100e) (w 0xa426384e909d6 0x1d8a03ac04109c2 0x10403a80fb14fe 0x5c01484e1098e))) (q (q (w 0x14040f78b788083 0x1e043b140418082 0x192407d8d390d2a 0x1d6110801714e6) (w 0x34ec00b86050149 0x201c4f288188127 0x18dc36a8a970f1a 0x24c1478947025e)) (q (w 0x5c26384e909d6 0x109402084e10052 0xbec36a83708083 0x34e43b1841b0982) (w 0x34dc110801701f6 0x138426384e90076 0x1d2014c0410052 0x1e2a01dcd3709d2))))))) (q (q (q (q (q (q (w 0xb14612404185f6 0x3c416180531c12 0x29cc3eb807711b6 0xafc5258bc304fe) (w 0x189469b87870836 0xc6a03ac0170c6e 0x1a5417d8d0f1626 0x1e12049c6490c4e)) (q (w 0x24c0bd8be90592 0x29600b873d1276 0x294029808b1299 0x5c31b86251a6e) (w 0xec2fe85b900ea 0x181401484e90442 0xa42fe82ad09d6 0x81440740a58c0a))) (q (q (w 0x24c2c382e500a6 0x1d4052878b0082 0x5c27586490c4e 0x13a4110803b1a6e) (w 0xa42fe85b90bfe 0x18142ff85930c0a 0xee00b8aab0052 0x1d603b808b1b6d)) (q (w 0x3552049c4071c85 0x6cc59940a5802e 0x135c21a843108c2 0x183c30c86d90dd6) (w 0x13145b08381070e 0x106c11986d5162a 0x1d943b780170286 0x41407d81010ee2)))) (q (q (q (w 0x55427584f1014a 0x2c627482210076 0x381460b818907f1 0x1fc3a8818107fa) (w 0x24bc029812f00ee 0xa43028c0914e6 0x1f5c27587eb0076 0x13a469c80170d52)) (q (w 0x2ae44ca40b78162 0x181405b8c930fee 0x2c469c82210052 0xf400840b189d2) (w 0x3441208073025a 0x1640b58171001a 0x171c4bd832d01ce 0x327c0378092807b))) (q (q (w 0x5fc302802902e2 0x17f202cc03b0162 0x181401485ff007a 0x33c01d80b102fe) (w 0x1ce06a8426807b 0x24e073812d0896 0x3942fe85c500b1 0xa430281b1061a)) (q (w 0x146202cc03b0162 0x2c40bf84a7050e 0xa42fe85c10076 0x2de02c803d0c0a) (w 0x2c2e080450125 0xb4414384110816 0xf4253851909d2 0x2c40bf802900b2))))) (q (q (q (q (w 0xee01d80b7061e 0x13d4688818905d9 0xf616c860515ea 0x7ac01180a3125d) (w 0x13a400b82cb1a76 0xec595803d05a2 0x176431f40458052 0xa4595803d008a)) (q (w 0x9d46d140458076 0x41c03b83b480b3 0x7ac00f815b04be 0xab401e82750592) (w 0x13ac17780c5025e 0x181401485fd0076 0x13a400b81cb11f6 0x4a453e88188127))) (q (q (w 0x29f440340a3802e 0x7ec1648b2e8163 0x13d415180b10146 0xec275809304fe) (w 0x17f42dc85ff0b06 0x13a400b86050052 0x14c04581768127 0xbc401e8121025e)) (q (w 0x17f401d89eb165e 0x18dc31286050052 0x33e43bd403d802e 0x28e417881908fa) (w 0x17fc2c185570079 0x24c30280290146 0x11400b86370d8a 0x28043b8403d89d2)))) (q (q (q (w 0x24c01e88071022 0x13ac00b86370d8a 0xf606784e9008a 0x15e429081ef1b45) (w 0xf42c3844712ea 0x181401484eb055e 0x259c3c2403d808a 0x41c3f340459786)) (q (w 0xec718803c8127 0x2ab415f40298052 0x66a01dc41b152e 0x21ac45f83df00c6) (w 0x28e1a08532807b 0xd6a058c2ad0a89 0x30a05bc985058a 0x15a205cc4cd002e))) (q (q (w 0x277a061c3990742 0xc12062cc5b0762 0x14743f940cd865a 0x31443f240cf8fea) (w 0x3be23b886081cb 0x21da08fc06d0169 0x5c3244121840a 0x161c5678446825b)) (q (w 0xfac430414f8bbe 0x7d414782d682f7 0xd601a82c3006e 0x284c2d285950729) (w 0x33a440a41eb800e 0x114a0f8c52b0a4a 0x21846af41f588ee 0x1d6211dcc950c6e)))))) (q (q (q (q (q (w 0x9063ab874512a2 0x14c147c26900a1 0x13ac05a80170482 0x2cc12f424191d2) (w 0x90404d82a383a2 0xb0c0fb8cf48483 0xaae201824083ef 0x32640c081370ec5)) (q (w 0x285c1a5837f147e 0x1dcc120809509d6 0xe7c2648a6e8587 0x27f4430885f066e) (w 0x1b541618c950eea 0x1de43b782330d8a 0x5c1dd87730eee 0x3522161c2410142))) (q (q (w 0x392a172c017192a 0x178c10b857304f6 0x6041ca8c2d00ba 0x26a451f80270756) (w 0x13ac50b834b07be 0x1761208095000e 0xb9440d89511045 0x5c15582c300ba)) (q (w 0x161c1ca405d8a42 0xd2c50989a90756 0x17404a8007016a 0x26d2155c2410806) (w 0x60c50b806b05c6 0x1c20182ab09d6 0x90402e8037012a 0xf8c200823a806f)))) (q (q (q (w 0xd40788933002e 0xdc1a9809503ae 0x30c400540358482 0x23c2ba831316ca) (w 0xd449b83db0c0a 0x25401b8353145e 0x90404a82a30482 0x24a201bc2cd006b)) (q (w 0x9c1ed405d89d6 0xcb40f5839500ba 0x100c4ff82171c3a 0xdc04a80070a42) (w 0xb2c163800b0482 0x18140f54027806a 0x8dc11f858b05da 0x9c2018279062a))) (q (q (w 0xd416582c70016 0x154c5bf40278482 0x1802013c035004e 0x942c985d905c2) (w 0x297417a82630016 0x5c16382cb1512 0x2461f40358776 0x1760038202806f)) (q (w 0x744107827104b5 0x2560148096811f 0x225a04bc10f006d 0xfcc289410f8a46) (w 0x33c44c641838a2a 0x167c09341d7984a 0x49e1a78b4117ca 0x207a0f5c02f0e3d))))) (q (q (q (q (w 0x1dc24a42039492 0x8d46f38bb4842f 0x64c66c87ba8477 0x15fc4044241831e) (w 0x1ec09d42799042 0x1c4203dc17902ea 0x60422b42a38132 0xb0e5c88d848557)) (q (w 0x218426483e70d45 0x1b8c7168e1f10be 0x99c52e42e18c6e 0x4f46f68a7285c7) (w 0x5da172c6370daa 0x21044398263042e 0x2dbc02342178c92 0x6b40f68c62808f))) (q (q (w 0x38d42a98048860b 0xd0615088de8627 0xd4e1f080691279 0x387a12cc1fb04b1) (w 0xa7c45d43719c66 0x173c118836508fe 0x1cf442583191286 0x2cd218cc85b0d1e)) (q (w 0x11c6e7436583a6 0xdde2cd8bb4808f 0x250a1c0c3291499 0x42c4db4387802e) (w 0x333a1ccc2270352 0x152418d85cd05ea 0x16442d285a104c6 0x216c34a8729050e)))) (q (q (q (w 0x122c4d5846f0c92 0x124446284930efa 0xc142d3431b802e 0xe861348744860b) (w 0x116a08dc3ff0235 0xd3c01e43ab8656 0x311a01ec4e907fe 0x15b430343b1914a)) (q (w 0xa1c4628a8706de 0xdbe18d84e918e6 0x1d8c3b6830b1751 0x143c09b81430b06) (w 0x1dec28e8385068a 0xf8c1968521088e 0x10443a2807f0ef2 0x26643b884e90a22))) (q (q (w 0xd1618d836f09b2 0x25d459f80591a11 0x37e463480530ef6 0xd34462818500fe) (w 0xf43b884e9028e 0x28400b831b068a 0x1444208874507c6 0xc6c274834d118a)) (q (w 0x2a8470c403d868a 0x132c47340a180fe 0x1fc3ed41478992 0x1fc40841858e9e) (w 0xa41a4431b8ec2 0x1dd407e8cd4868b 0xdbe33986328693 0xf721dac0f90079)))))))) (q (q (q (q (q (w 0x366433143d987fe 0xfe620d845887e7 0x347a0d3c1a70cf5 0x19c5d243b5876a) (w 0x2e24276834f0e22 0x86c4e3882e87fb 0xf841bf882d03f6 0x5c27683510136)) (q (w 0x10040f58dea8803 0x1c420f5c6350136 0x100659b82610432 0xcc44328a77105d) (w 0x101e00b80d908da 0x87c5d2897d105d 0x6d4203871100ce 0x20b427685210802))) (q (q (w 0x85a10fc01707fa 0x5c2f18bbd05ea 0x329410f8358842f 0x5dc03b8ba7127a) (w 0x4bc10b86370c4a 0x14b4068800d0012 0x2aac5de4217802e 0x1f9a10fc0170c0a)) (q (w 0x237c40d84018c8a 0x87c10b882d1712 0x5c09780d101ae 0x288c018863a81a3) (w 0xf843f38331020e 0x26403384131036 0x4bc057871107fa 0x1c4401384008063)))) (q (q (q (w 0xc4097844d07d2 0x10cc41740d7802e 0x6d4198852110ca 0x2640338261174a) (w 0x206a10bc017105a 0x85c38881eb01ae 0x29ac17640d78062 0x188434782bd04fe)) (q (w 0x85e00b863b1072 0xbd40538e3f04b9 0x315c12e421f802e 0xa4c17543e9802e) (w 0x26404d871101a2 0x206a1f4c21f07d2 0x6d44f7833107f2 0x29c1308ba7127a))) (q (q (w 0x1f9c00680db01a6 0x9fc5cf860507d2 0x34e10f82f105d6 0x34c28581b51431) (w 0xbac13f83e90fce 0x37aa069c017043e 0x34c003809b1c9e 0x87c1788b9f0c0a)) (q (w 0x9fc0d382bc81a7 0xf842f1837f05da 0xfa43f3821f127a 0x2a8c12a81b5025e) (w 0x206c019800701a2 0xce05780d303d6 0x2be302821702e9 0x2bc0188033174d))))) (q (q (q (w 0xfa43f381b504aa 0x3445518263025e 0xa8c130403181a6 0x34c06880311bd6) (w 0x210413181248063 0x21cc03b8bc30f2e 0xce00b82f50c92 0x2be149829105a9)) (q (w 0xaa466980331309 0x34461980af05d6 0x35fc04d81a88067 0xbc46698239130a) (w 0x26e0198c33172a 0x13b461780931035 0x8e401880d701e2 0xc60198aa31866))) (w 0xc41768c2b0a15 0x18c0330136 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,614087780911355069657749913697),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,129),(15,14362787926),(17,16711876686),(18,136903694868558),(19,963884132261617799),(20,1843423),(21,180238),(24,75567014243322822305071224),(26,136903090692231),(27,837770147750133895),(28,9187523502580377649304),(29,75564800543929545058386007),(30,123709487775768),(31,50583038017558),(32,927827290380279867),(33,1013431976445845649),(34,1288129559455784974),(35,15772123312),(36,8560329705974331482318),(40,48),(41,1425454),(42,247610677356250354299502420008),(43,544750443661985150461935739019),(44,129208119845033),(46,8634008573885799587975),(53,123709957578905),(54,8486322025807343861928),(56,9187577547977211388092),(57,14363025559),(58,96768432398351),(61,117578587792402862385053713),(70,8486502173637977514081),(71,842273747377692807),(72,60),(74,15100747921),(75,837770147750158471),(80,827030392630063734068028760081),(81,59485062437019639940397353020015870024),(82,483350),(83,1171478),(84,413),(86,109420552303951541581463578),(88,16779018421),(89,177),(90,123160269013145),(91,6973693514812562284686),(92,3689785700193608679453),(94,856684733725530249477381898246),(97,1630361895557537869),(98,136904701485232),(99,2028471242300489109506482273075206),(100,136903694671950),(101,8117414157133615882380),(102,9187537016679942447309),(103,1053968769124950074),(110,1441275038544396384),(112,129754922918058),(113,8117409665079062012051),(114,1053968768856514614),(117,269903270134089960476169617414),(119,576527279267176528),(122,136903761985741),(132,118477903405421912725274630),(134,968367938397724810),(135,1053969871657164975),(138,8191327264458348617875),(141,9224435015574619955409),(142,136903627759817),(143,569520126145240954462455267481),(144,91277847448039477437923375),(146,6973711529761297465501),(147,69823805010983480225874097),(148,576520133112619050),(149,127008694313136),(150,432),(152,8670974130622171545768),(153,123615100178949695544115210),(154,123314123386405015691821122),(157,14351864159359312551942),(159,1558304300781395994),(163,14315123814493904764994),(164,129756331712628),(165,8228090128972100378763),(166,616564870211069025041126121676),(167,129207784677582),(168,2621500),(171,1504317179809054734),(172,75564800543955937297490063),(173,104580717400733504317603866),(175,8191349778607792300230),(176,4722848424660461813839),(177,576514084792098875),(178,554653358258849150405563596855),(179,70372703944733),(180,117269494288329120636485649),(189,576514084523597841),(193,8302034753246746378393),(194,927841588460568591),(195,103375185313602399407554632),(196,103915124400186),(202,9187478465486337466544),(203,94018043199622),(204,98416089710726),(205,8523368657784717525126),(210,14905419600110310195234),(213,99515601338502),(217,194620672491619),(219,15503999145),(220,1237135),(224,1126003273486426285),(225,10846928735012546469894),(226,10847144907794660253719),(227,10847144912192706764806),(228,70729023460508926341406892),(229,416),(235,1121523312889266344),(236,819750800968704134),(237,137455598313677),(238,1035927981128999046),(239,1035927981531652230),(248,24832032869),(249,15772287145),(250,12618117935304398225478),(251,8597025012095827361942),(252,3691397142),(254,136349105913872),(257,8486511163792654278743),(259,2170465435547780508135207559380998),(261,10994520702001000833034),(262,10994736874783114616842),(264,8633913992245639692430),(266,11879686190),(272,14362820694),(273,1053944579064430763),(274,1932092074401251350),(275,1053944578930204810),(281,428),(285,75264229305029411720257709),(288,199027308748835),(293,1004405533187612826),(294,45084943278094),(299,136354878324909),(300,792729752825872427),(309,175929980952593),(316,70730425516612727025139738),(318,576493191587774490),(320,16616688732438838410733783525577801734),(323,15101231313),(326,11289668611578937106450),(327,385041),(330,127005338452137),(331,837770147146154130),(339,842272098110193806),(341,1013431976378736785),(343,137455598272717),(346,69521425955103986492752072),(351,70376529477682),(353,53171716227433859639980225094431760390),(361,491568),(366,91276150149420264703877134),(367,1121506269989150865),(368,123315156417588339818381337),(369,8590319657),(370,8590540819),(372,136904969912398),(377,199027308986435),(384,247606446115881701997610811420),(386,8634013077484957196457),(387,8264979114618329759840),(392,1121526065091322072),(393,9187519004480456212653),(394,129756265054353),(395,1666385744035799095),(396,174244678546574956252896109736903309590562),(397,1117005966950203407),(403,1013431975908974745),(409,121509860958346),(413,1058448728514699406),(416,1040432131384664214),(417,12027736546106405347334),(418,70730683856649286686728396),(420,846818694612989590738297348151),(421,999912930219769991),(422,1040453574210543817),(425,8634076139426088837262),(426,8228238752159125389482),(429,810744151738220686),(434,8523238035801190350995),(438,824242854582894678),(439,2547993),(440,16617317561419301641822431885672923142),(442,129207717535897),(443,8744806156107557232810),(446,122609439457433),(448,136354878587085),(451,8121024600),(453,262466865186225991416331493382),(454,16711999657),(457,391858252256043022),(460,614088988509009120326826672262),(462,1053968771675086944),(464,684626311486234648),(465,270248416926547994),(467,999912930488664206),(468,5608458770086332391440),(469,999917328669417611),(470,9187491980682728808593),(472,576519581544865862),(474,123705259122711),(476,8633918500243380584595),(480,137453718413400),(485,355825057190502422),(487,118211392749703),(488,8523364149784292212875),(489,1062978719843836079),(492,1013431975842234510),(505,166588495134734),(507,8670969627573977489550),(509,287),(516,213014),(518,9187491980680044454033),(523,15101190304),(524,8302034753247082283184),(526,123709622419609),(528,136903157735593),(529,136903627759820),(533,999912930219794567),(534,16376488124),(535,13726043988679308247090),(537,1058470170803527855),(543,127558181658824),(546,1058468521938682001),(548,1042415336882693115867868577814),(558,1126029113284747437),(560,576517383058546767),(580,21475328048),(586,1058448728581857422),(588,119311441690777),(590,1117021915640823996),(591,129207717298352),(592,36573695829042725338234909),(594,75565980838290694884442134),(596,136903761952921),(597,1396163716932050959),(599,1117015867454570648),(600,96218407903247),(601,235851150450710),(602,614085967522769794793001386134),(606,123160135016604),(615,571996610649976672760817434798),(616,8744756606617729450126),(617,95119165472814),(618,810742502202146832),(621,75566534713555744942579881),(623,9187541519180259524796),(625,999915679401984198),(627,235851150450758),(635,13208413748962376736809),(636,127008761045161),(638,1126029114627178676),(642,113262180548635),(643,157785422118938),(644,137455329837229),(651,9224430507025579278504),(655,1013431975841980555),(656,1884387),(657,1917155),(670,13651613032277540520018),(673,1035927976699158551),(679,1621353597059530792),(680,1621361843598065704),(682,1121525513791840425),(684,1121523315976626377),(685,1121523314097250473),(688,9187469459936350150844),(689,1414189110826254383),(694,138004280352976),(695,4722911482202070376473),(701,347),(702,6174728218),(704,7969808679346279465096),(711,1058468520529338524),(715,136904164737205),(735,1675405039931916340),(769,3473536),(775,14351864145614343323654),(776,69521425946094037854437510),(777,14499438098204019736582),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(784,3449143),(786,3514655),(787,3547451),(788,1004406633303179418),(790,1558293301570953227),(801,14499591230488700059682),(803,14499591248083033849922),(805,8228090126223656927371),(806,3186983),(808,3285287),(810,3186987),(813,1013431976714281105),(814,136904701509837),(818,3547439),(820,247603725700719154157431570448),(821,3219763),(825,3383607),(827,1558304301452484637),(828,69519950035413760782459014),(830,3547447),(831,3383611),(832,170428262178838),(833,794684),(835,1035951623917723855),(836,75566128632955950789484595),(838,80273610948675),(842,3547457),(846,14647165200672710262850),(847,3187015),(848,14942313105852063088706),(849,15052993570294320398402),(850,190222692925451),(853,1126029114627186893),(854,2892111),(858,3514703),(862,194069708595270),(864,4722803382616941322262),(866,3514711),(868,98967926169768),(871,136900741783705),(872,104580717310647218790326330),(874,3514715),(878,1035908187906162790),(881,3514721),(882,13208350699117684908079),(892,1117019165318291656),(894,59485386955573298366970991795922845730),(895,3416427),(904,1116972981198831736),(905,1053922586415644778),(915,4722758341122505392198),(917,576487143736950822),(918,3449191),(923,70375254491216),(926,3440768),(928,100067437764751),(929,98968060395688),(933,157236001726489),(947,6899906528621179781254),(961,1121520016837714127),(972,7504788689187307978678088982134850),(975,819735405792378934),(977,837749804301860922),(979,14832738480),(983,963869287847886934),(985,1008886590141939808),(992,69521020050158875686846614),(1000,116009685147786),(1001,972895730905047175),(1002,1049465170840576134),(1014,9150593984536695742522),(1048,196819561537603),(1050,14832836817),(1052,3383583),(1053,2629919),(1055,9150621011629736509529),(1057,19193618454),(1058,1288165845353037846),(1059,29059186736),(1063,123157785346075),(1067,544999333096521808),(1068,4722803380417380696078),(1070,70376865300568),(1071,70375254491224),(1072,70375254458448),(1073,3481959),(1074,576519583088295974),(1079,8191331766408306016398),(1080,954876934080757899),(1081,3547423),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,2434136767347830231678982132613144),(1085,157236001726519),(1086,108205613165563492789141574),(1087,19193618446),(1088,1630361895893065770),(1089,1013431976714248337),(1094,184171888844814),(1098,1040449725315334286),(1099,1044962122311065775),(1100,137454725906634),(1104,2892097),(1105,3481935),(1111,4722803382616941281354),(1112,2842939),(1113,3416379),(1115,157234122432526),(1120,8301854576272678174774),(1121,6973711533054597242934),(1122,15101305032),(1123,1040432131049119914),(1124,1062977069368320145),(1125,10552591554738914148399),(1126,2810167),(1127,3449175),(1135,1040432131183337622),(1136,1396148323769171990),(1137,9150593984536427307062),(1138,4722803379867625242649),(1139,14315123807345938333762),(1140,1818811),(1144,1058448728581857446),(1145,127558450012336),(1147,1414163272303042586),(1149,3416411),(1150,3247018815225405685786),(1151,190221686333466),(1155,1126029113016328365),(1156,10552465453950152687663),(1160,67103057766500568564629638),(1164,1035930179346415677),(1165,70371965583374),(1169,123155772080155),(1170,842269899086766219),(1174,1035913683047768091),(1176,14564270256),(1180,175930450763793),(1181,3449203),(1182,8634076139426088599690),(1183,136351657074856),(1184,97318457409680),(1186,999912930018443345),(1188,137451504312474),(1189,576493741612089370),(1190,157242646298638),(1191,14564352146),(1192,70375254450201),(1193,3416435),(1195,8634116679520457720015),(1196,1121520017039089872),(1198,6973711533059362496566),(1199,289708194589033360018655952924),(1200,14228791503),(1201,1126029114626760843),(1203,157236001693710),(1204,15772434602),(1205,1121512869407883437),(1206,96216797241383),(1207,9150512885652569923662),(1208,137453718380605),(1209,999912930018467982),(1210,15772385461),(1211,1666385743700254775),(1212,13651135607830917881938),(1213,136355885293748),(1215,3481963),(1217,137454792966325),(1219,932341341543014539),(1222,136904701657254),(1226,188022394642454),(1227,137455598010541),(1228,123709823844559),(1229,69521425950599287017750662),(1230,1040449725315760270),(1232,999917328870465671),(1233,8191349782456284315798),(1238,851282596235452572),(1240,14228791441),(1241,136904298930380),(1245,576519582752784426),(1247,9187519004480657604814),(1251,576519583088328746),(1252,136905573990569),(1253,136904970133712),(1254,9224493554122834444493),(1255,8228090130622240235674),(1256,157236001456153),(1257,70374918864922),(1259,247613398214211335395356065798),(1263,136904701509808),(1264,13960085609),(1265,226513354956888),(1267,8523206506205483950226),(1268,1044954424790089901),(1271,1040449725517127830),(1272,4503209977636230425253699359350927),(1275,70374046162970),(1276,522471439019425866),(1278,188022394642502),(1279,136903426154641),(1281,127008761110697),(1282,1585333595798102089),(1283,576509136654090262),(1285,3394592767815082098710),(1286,576509136654090295),(1287,576493191252230170),(1288,69521425955105635693084872),(1290,8191286724913869807751),(1293,69521425946094587946287304),(1294,193520556769360),(1296,122105197364106410166902818),(1297,157236001693722),(1300,136904701657257),(1301,1548385),(1303,1040455772629557383),(1304,136905574113496),(1306,190221686227003),(1308,127007553093801),(1313,1040450275608510671),(1314,136905037242576),(1315,157235464585233),(1317,157236001693725),(1322,8634116676221453066444),(1323,8634076139976448901318),(1329,123616539322239865447612450),(1330,8634013077484957196454),(1332,12322843919989092868110),(1338,122060355002569),(1339,15772401851),(1342,70376529518642),(1347,999917878962192582),(1356,1121523315238363341),(1358,1126034062026694813),(1359,492746647754446132791208009302057658155042),(1364,8590172174),(1367,203426093613138),(1368,136905641263280),(1373,2068998919981883390543564107759622),(1374,19194404886),(1379,544757697290793403921059741836),(1381,136903762043084),(1382,14462706768234112671750),(1384,8670969628123868012742),(1385,110025605509579661912916011),(1387,127008761258182),(1388,127008761372873),(1393,14832697501),(1395,13208332681419164295238),(1398,190221350682683),(1399,190221015138363),(1400,15839338695),(1401,15839338672),(1403,194072392720413),(1404,1630361895557636173),(1405,13318999609771288756258),(1406,8523373161384681005198),(1407,127008761258150),(1411,9224214310052061986962),(1415,1058449279075721355),(1418,1558304300445851707),(1419,2028456387322359833842973107478546),(1420,157233853972505),(1421,1058468520529338522),(1422,122060220801225),(1423,1925342),(1424,999917878961135639),(1427,8634116676221453066416),(1428,1288131757673406486),(1429,136903963140277),(1430,7600896313669523464214),(1431,9224218816401273946282),(1433,70376529608786),(1434,842273746773524627),(1436,7896048723000072126550),(1439,129207381631133),(1444,127007083323537),(1447,15570698321),(1451,15772360908),(1453,19194306619),(1454,70375254368282),(1455,576493741612130330),(1456,190221686292539),(1459,13726043988679308509266),(1464,999913480378474635),(1465,157235464855599),(1467,1117015867454570701),(1468,13960085673),(1469,1338782651207984607975840436797446),(1470,1582191371073917348503010435743750),(1473,66526963793945),(1475,15089733922307694616582),(1476,1040449725315375251),(1477,58827831894033),(1478,1823994135250690054),(1480,175930450862133),(1481,14905419600110645796898),(1482,1126002723327918234),(1483,819754099772031030),(1484,12483682473),(1485,1040428282691068039),(1486,96218677125262),(1487,1058449279075868826),(1488,123709890961623),(1491,8486322025257252274310),(1492,129757137567931),(1493,96218408689806),(1495,75566534713555746016280714),(1496,9150593986187239162008),(1499,3506273),(1500,1022435325195247754),(1501,1040428282691272873),(1503,136904701575381),(1507,968388282986668167),(1510,8191327264457341853834),(1511,136354878316717),(1514,9224214310052397531275),(1515,788210208669253766),(1516,7933036814229268979851),(1517,69823804979453883109982342),(1518,170428262178854),(1519,1288142753595244558),(1520,1008921229388414992),(1522,1040455773166624934),(1523,1117021915372273838),(1524,1666395639640449079),(1527,16779149493),(1529,69521425950597084236365958),(1530,11812020305),(1533,8634121188615428358312),(1535,1035947225669755014),(1536,136905037054153),(1538,113259361722383),(1540,70374046162966),(1541,1540279456911474743),(1542,1040450275608486038),(1543,927843788289327131),(1546,163425616307353245215308726278),(1547,837768498281513018),(1548,810744701695393960),(1551,842269349062525062),(1552,9224218816400871252138),(1553,9224218816400871252141),(1554,98967590600871),(1555,1126036262123700404),(1563,9224214306203972616334),(1564,1288072927828631577),(1569,1008908581582118970),(1570,15772483760),(1572,1504261104783187982),(1573,1504311682250915854),(1574,64986515114354248252702858),(1575,8670987641421523443850),(1577,96768768680078),(1580,96768768532615),(1581,136905037242544),(1583,1126029114626924717),(1584,1067480117562171565),(1585,8633913992795529773222),(1586,1288142755608256534),(1589,96768768688143),(1591,231453774987314),(1593,1013431976714764500),(1596,136905037152437),(1598,1666390692912095282),(1599,11807042209897038299264),(1605,137454792704093),(1607,1099008064873668765),(1608,794672),(1610,1117015867252736089),(1612,190221350682650),(1613,8634085150470546735193),(1614,96768768655499),(1618,8634076139426289926282),(1620,927841582420713487),(1623,134703866249397),(1625,21475631164),(1627,1612347497450889254),(1628,8744810635517526139046),(1629,130305752514731),(1631,114912791191690),(1632,69521425950597084236267603),(1633,124806315221163),(1634,9150648010689123573927),(1644,1630361895557521450),(1646,842273746907775115),(1648,134155184079035),(1650,1117022462577959092),(1651,137453718839453),(1653,7896044216647773003834),(1654,7895909108658951888924),(1655,8523409194030594711709),(1656,124806650757288),(1661,75564763632450092364177562),(1662,134156257820859),(1665,1540297598852866070),(1667,576504187979350030),(1668,810742502202212376),(1669,991280),(1670,1053941280395296874),(1671,8590417934),(1672,98967590625448),(1673,927840490828922958),(1674,137450766049437),(1676,9187519004478308466856),(1677,1008919573410086987),(1681,8633913996085943459883),(1682,1121526064352821424),(1684,66526963794000),(1685,1008905284121591904),(1686,544755279439118145865691332752),(1687,66526963761232),(1688,70372704051238),(1689,70729023428980979902242951),(1690,157242646298646),(1691,12483526683),(1692,963872585039691799),(1693,117659959230487),(1694,100953939941889616323723278),(1695,102266795638811),(1698,137454792704176),(1701,130304208887976),(1703,1504245711217672239),(1710,14942159963120948363279),(1721,9224218816401206624403),(1722,8670811988390934077609),(1724,15975668591234340282390),(1725,9224430507023834407051),(1726,1914089222441812010),(1727,932341891634380939),(1728,8523413693231168536719),(1729,1414163272303001629),(1731,129757473013905),(1734,238048227287078),(1737,3959873558),(1741,67404514350054094482522262),(1742,14351864157160289263626),(1748,4722848400468722704410),(1750,70375254392861),(1751,10884029392041627942946),(1752,1067475719784079514),(1760,14942159969718018203654),(1761,129757875871910),(1763,136905641042127),(1764,932356183070220359),(1765,1126016468498481309),(1767,15772287152),(1768,188022327369750),(1769,950361788238839958),(1770,75564800543959784178663558),(1771,3288653839),(1773,200118431735852),(1777,247606446115877198397983440924),(1778,1693423836756484184),(1779,136904701354157),(1780,70374045958161),(1783,842273747176202390),(1784,12987084355170791555159),(1787,3858165046749624543627380540409872119138213894),(1789,136903090577553),(1793,1288077327485755417),(1795,96218610188430),(1796,100617059377294),(1798,24830951459),(1803,1540287703248658454),(1804,157235464552465),(1805,66496823744058005491163275),(1807,123314123386405014953541657),(1808,130301792436240),(1811,136904701649101),(1812,8191291231262276198539),(1813,1504246261309030447),(1814,1585337444088799309),(1815,137453718954157),(1818,136904701509805),(1820,1121525515335106733),(1830,1040455772025577647),(1833,1414163272303042589),(1834,1932103069383385102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce29f859f07bd 0xec2018c5e10061 0x195c19e869d15ce 0xe144dd820b182a) (w 0x24e00b873d0e5a 0x27da04dc4dd0689 0x9bc1ad40af802e 0x5c59640d184e6)) (q (w 0x35e2918d8081a7 0x56a06dc0171811 0x177c5fd415b9446 0x6a600b831c834f) (w 0x173a0f5c0170ba5 0x5c27d4217802e 0x8e600b891a843f 0x283212ac01710bd))) (q (q (w 0x5c393426f802e 0xa4600b885c84e7 0x180a149c0170e79 0x5c50742a3802e) (w 0xbae00b88e485ab 0x2bda176c01708c1 0x5c5c8431d802e 0xfa600b8860868b)) (q (w 0x2cca1fcc01710c9 0x5c39b43fd802e 0x101e00b894a8803 0x271a209c0171a0d) (w 0x5c3954425802e 0x58e00b8162884f 0x24e221ac0171bc9 0x5c5ae4447802e)))) (q (q (q (w 0x114e00b86c08897 0x254222bc0171bd1 0x5c5af4459802e 0x118600b8d0e88b7) (w 0x12236c017115d 0x5c63f4005802e 0x123e00b8d7888fb 0x38b2248c01713a5)) (q (w 0x5c42344c1802e 0x9f600b827c89af 0x2aa20b2c01702c9 0x5c4dd44dd802e) (w 0x4a600b812889e3 0x37c20b0c01702c1 0x5c50344f5802e 0xafe00b82be89f7))) (q (q (w 0x59a27fc01710b1 0x5c6d44167802e 0x140e00b856e8a03 0xea183c017060d) (w 0x5c171403b802e 0x9e600b827885c7 0x34c2285c01714f9 0x5c170450d802e)) (q (w 0xb0e00b82c285c3 0xb920bdc01702f5 0x5c6d642e5802e 0xc6600b83188a1f) (w 0xec2077c01701dd 0xa42894017802e 0x144e17d80908763 0x32ba28ac1fb04f9))))) (q (q (q (q (w 0x14662ff85fd0b22 0x267429fc1290fb5 0x1f6c2ce8bd88a8b 0x15140ee812904be) (w 0x1f940038583035e 0xf6426687de8a8b 0x7c09487db0afa 0x1e143f281390a8a)) (q (w 0x35f22a2c5830fae 0x203c2abc2a30a3a 0x160c094456f901a 0x7ec2b8856f03f6) (w 0xad450845738b06 0xb1c69d42b58c0a 0x17944e486cf1a96 0x15d611082371c2e))) (q (q (w 0x11cc0808b1704e5 0x11bc2ba882f08f6 0xce4176841b1c2e 0x1b143dd88270442) (w 0x29219cc5710466 0xce45f9847381e2 0x89c3fa8007001a 0x15bc2b9882b0bc2)) (q (w 0x15c40fd85830c0a 0x14543fa4339846e 0x97a23dc5710bc2 0x148c0e988970b36) (w 0x15c411b822300c2 0x15cc23d87e48ae7 0x17843fa83390286 0x1784113447b8ae2)))) (q (q (q (w 0x11ee2b8823708f6 0x15022b9c1290fd5 0x5ba2a0ccb90b36 0x14343ed457581d2) (w 0x7ec2c185730252 0x15040e981b508f6 0x15c411b82230a46 0x1f9219cc5e10672)) (q (w 0x105458a447b8a7e 0x133418e821e8a1b 0xc763fb88230f2e 0x133423b86bd09e9) (w 0x4e417d83a289eb 0xe8e27a87ef0fbe 0x11dc15b88cd13f9 0x1e1c3c2878f0512))) (q (q (w 0x59218ec31d0746 0x27f42a286c71b1a 0xc74011846f0952 0x74c4f382210aea) (w 0x17b41dd81fb133a 0x19400685910bd6 0xf8c268851f00b6 0x32ec03083e10662)) (q (w 0x2dc42ce8c9d036a 0x88c11383390c0a 0x5962b882370bc2 0xc763f781670f1d) (w 0x143c3ca83f90f25 0xfe43f9431d863a 0xdbc09143a38fea 0x1dec15d84870247)))))) (q (q (q (q (q (w 0xdbe41787e51042 0x1de441f81230575 0x3c41b783f90fc6 0x110c21e80e708ce) (w 0x15d40b781c901be 0x1844211831d0c0a 0xcc464e81b502ca 0xf8426883e30b3a)) (q (w 0x16c0308b710a3e 0x88c65d800700ca 0x17b42f58591044e 0x15c40fd86050bc2) (w 0x5b202dc339046e 0x96a030c0cb02a6 0x17841608c9d0732 0x1802032cc590bbe))) (q (q (w 0x1dc4a240df906a 0x1fcc37287d681cf 0x131c12a41238fea 0x1fbc621825482a7) (w 0x5b6144850082cb 0x2e843ef846f02a5 0x11bc266825482a7 0x1f9c2f083c082df)) (q (w 0x1e12111c15308de 0x124c3ef816f82de 0x11bc12a42238446 0xdbe2898784863b) (w 0x88e11183998fae 0x2d5a268c3291761 0x17840ed4501939a 0x129c20e85130fae)))) (q (q (q (w 0x34ec3c2816f0fbe 0x11bc11986c5132a 0x8ca0b7c223003e 0x7c69d82238966) (w 0xf6c1c7893c894f 0x1dc0c2878315a2 0x11bc27d802b0662 0xa425183ad1366)) (q (w 0x34ec249801f02de 0x11bc253438f8926 0x138423783c0875b 0xe3e0b7838f0fce) (w 0x1dc0c28afd0d0d 0xe3c2f087d708c2 0x5bc1d6848b0556 0xf8c72a438f8052))) (q (q (w 0x8cc46087e5030a 0xdd404a8183064e 0x1384014838f02fe 0xa94177418382de) (w 0x1a942c687e4854b 0x51c461860f1752 0x287412a835f098e 0x1f643ce87e10952)) (q (w 0x1b7c0c187df08de 0xc9e11986d50152 0x183c0a0862d02ed 0x34bc12a835f028e) (w 0x18941118101020a 0x1f9c1bac2330daa 0x40436289fd064e 0x106c1118233020a))))) (q (q (q (q (w 0x1f643ce87e1003e 0xc9e0c187df08de 0x95426385e1055d 0x11bc19384990936) (w 0x2b1a1c7c1830fbe 0xcb4268806f1656 0xac42fe43ad8616 0x32c0b8844301da)) (q (w 0x32e0b7830b0bc2 0xc2c2f0815d0549 0x102407884b481db 0x253c076816b025e) (w 0x12bc065830b01c6 0x11044bd816f0306 0x131c0b7830b19c2 0x32c1d68aca8197))) (q (q (w 0x116400f816f098e 0x9540c187df0ed6 0x32e0c187df08de 0x2ea459583b7158d) (w 0xc2c565848d09ca 0xac40d88d2c81c7 0x13440a98ce112f6 0x5bc18580cb01c6)) (q (w 0x1f7c3b58459003e 0x1f9a065c38f0306 0x2a4237872903d6 0xbe4531805081c7) (w 0x16ec2de80910d46 0x38c1b3829101db 0x1b7c50e8255073e 0x1e743f087e70152)))) (q (q (q (w 0x60c3ef846f0fb2 0x1692071c0cb0fae 0x60c3ef83e907c6 0x228c151415388de) (w 0xa40c1804282bb 0x5c64ae8b9e82d7 0x7ae27081831331 0xf141e3833513ad)) (q (w 0x8cc07b80f30d6a 0x1f6c0c284290056 0x14444cc8c7307c6 0x1e743f0802909c2) (w 0x282152c76b02d6 0xa92158c51107c6 0x5fe3f1818302fe 0x60c0bf84e10761))) (q (q (w 0x34ec67782b082ff 0x1d3c70c802900d6 0x1f6c0bf818302d6 0x7ac11986b50c4a) (w 0x164c05985a882d7 0x103c464417f8aba 0x6b4159893e83d7 0xac62f08e2e854b)) (q (w 0x180219ac289057d 0xde41b989970ada 0x25ec2c98c8f061e 0xc2467243738362) (w 0x15740f543098362 0x31ca0f5c59305be 0x18042e0828709be 0xc3c2c9802909c2))))))) (q (q (q (q (q (q (w 0x2084090881e86f3 0x4b41f486650fde 0x98c1388053034e 0x175426f89e907c6) (w 0x17040d682b308de 0x4862c982b10c02 0x69e3028b1d0569 0xa243fa81610fe5)) (q (w 0xacc0d3801f0a16 0x34620b0c3e30776 0x69e0d68c5b04e2 0x7c0298be90245) (w 0x24ec15a82710a92 0x30042d285a10e5a 0xeec0d381610526 0x170429181210046))) (q (q (w 0x18046738b3f0b72 0xc3c2c982b30562 0x5fc571412386f2 0x1fc3ac417f8246) (w 0x228c41081eb1892 0x14840a782a30802 0xad601183bb098e 0x241c0ec8007197d)) (q (w 0x9c42f385231b86 0x316c51881a715c6 0xeec0bf83e3056a 0x164c0d682b30046) (w 0xd220bfc12306f2 0x7c1498255119e 0x5fc2378acb0952 0xde409184c709ca)))) (q (q (q (w 0x5fe1b981238566 0x148c5718af115ad 0x48c18789970bbe 0xf8c00b41d98b26) (w 0x11cc3fa87eb0292 0x215a15ac4671486 0x1ac1f187ef0fda 0x140c19a876d0292)) (q (w 0x265c30283090836 0x76430081230b72 0x5262268593061e 0x7c23283310569) (w 0x181418482b30292 0x16e40bf89970bbe 0x48c0d885c70876 0x164c18781d90c02))) (q (q (w 0xad623984668293 0xa2415a850b003d 0x171c21d81490fee 0xacc0ec86010b72) (w 0x18142c983090362 0x5fc091830f132e 0x52405982568293 0xbec22d41238246)) (q (w 0x48c3ca87f50272 0x58209cc5df0bc2 0x48430080230b72 0x178419684050f4e) (w 0x177c29182a5034e 0x4862c985a50566 0x9f44bf88811259 0x175406f41498546))))) (q (q (q (q (w 0x8ec0fd81490046 0x69c09181ad00da 0xacc2ef8523054a 0x164c2d185a50272) (w 0x24b439686e481bf 0x37c029816d0526 0x69c09185a30a92 0x164c2ef8523054a)) (q (w 0x109a06fc1390566 0x5b4102892d037e 0x37c131827100a6 0x148c15281a70246) (w 0x4e415985930bbe 0x13644d9807081bf 0x143c19787ef0b82 0x169417a83e30242))) (q (q (w 0x1e1c059809115e6 0x164c2f082a501be 0xbd46a240718246 0x1c42c980b30122) (w 0x37e13386fc80e3 0x4860d6820f00d9 0x2ba091c2fb1ca5 0x71415b4139826e)) (q (w 0x21fc3d141498572 0x11843eb416180ee 0x2b2c22c801e82ff 0x60c3ef84a90ed6) (w 0x153c0f38050838b 0xe1c3f341d98a5a 0x1bec0ec8591148a 0x1f643f084c90d42)))) (q (q (q (w 0x9541f4839f07c6 0x76623781830fbe 0x8c41b380ed12bd 0x32cc1c3829103ce) (w 0x132c34787e70352 0x95405483e9038a 0x1f643ce87e108de 0x60c3ef816f02aa)) (q (w 0xca419384ac81db 0x7160c180ed065a 0x16d4203829f0b7d 0x21fa0a2c28b028a) (w 0x1c8c0a2860f0106 0x841af86a111ce 0x88c20d89fd0992 0x24ec46783e904aa))) (q (q (w 0x1f5c11986250526 0x7c5bb85c9038a 0x1f643ce87e108de 0x1f0c1cb81830fbe) (w 0x5f4071414581da 0x3b40c184d102de 0x1f6c0ec86f881c7 0x38c3a783eb07de)) (q (w 0x11bc26883e9016a 0x3b419481830fbe 0x24ec25b879883b3 0xa4c27883ef0992) (w 0x1f8407283e904aa 0x34f211dc7e50fb2 0xfac0408a1d0d5a 0x348c11d84cf0fb6)))))) (q (q (q (q (q (w 0x1552040c7c30a46 0x1a4c3718a1d07c6 0x2e5c17a82690912 0x163459f89830bfe) (w 0x13fa11dc4e50bbe 0x1f6c65483eb0286 0xcb411d808109da 0x17243eb87c3072e)) (q (w 0x2e5c13d81528103 0xb7c2c884df061a 0x3b40b784e50652 0x11bc040874f07c6) (w 0x3b40b7814503b2 0x11bc1f481830fbe 0x372a040c1830fbe 0x5bc04085e10616))) (q (q (w 0x206076832d0652 0x160c2c681fb08f5 0x13941858ba906aa 0x516076816f09da) (w 0xca40c184ad11d2 0x23a20a9c0ed065a 0xfac3ed81d989da 0x1f7c2378b7707d2)) (q (w 0xc9a11dc0ed0306 0x5f43a7823b0936 0x7120a9c16f02a6 0x32e0a980cb028a) (w 0xd7c01081011bed 0x88c23084c90286 0xfa446788fb13fa 0x7c12a82930396)))) (q (q (q (w 0x1f643ce87e108de 0x3b41cb81830fbe 0x1f920a2c0cb0fae 0x13b41fb85af09e2) (w 0x1d3c3ed82e7098a 0x1e4042804d009e 0x72c47d88b30286 0x2df2027c46100ee)) (q (w 0x186c30782e102d2 0x132407b80f3009e 0x9541f48461014a 0x11bc3ec879d0fc2) (w 0x90c07681830fbe 0x1dac06587d70102 0x612040c1450936 0xfa41f180e307ba))) (q (q (w 0x32c3eb846100ee 0x11bc04081830fbe 0x54e30282ae828b 0xdfc0b482e50c1d) (w 0x54c07181450e9e 0x29402784c90032 0x9541f484c708c2 0x32c3eb808116ee)) (q (w 0x1f643ce87e108de 0x13e07681830fbe 0x148a040c93b0525 0x7bc0db8bbb0436) (w 0x38e1d487588197 0x96c12f821b01ad 0x28c415681d681af 0xe2076c27504e2))))) (q (q (q (q (w 0x8941194145871a 0x5a607d822282a7 0xda0b7c8a10351 0x21c42714117822e) (w 0xf820e2c4ed0756 0x89607880a709da 0x27412d82630471 0xaa04ec7d1032e)) (q (w 0x6e41f0419780fa 0x8e60a185068373 0x13c434782470351 0x1d7c28e802b0152) (w 0xdfc009875d0722 0xb041e84013832e 0x1f4c11280130336 0x4e07880d508be))) (q (q (w 0x9820cbc2391085 0x1f4c5eb80690582 0x4c02980d508be 0x18c04e4013844a) (w 0x354078801300ee 0x4e112845f0fa6 0x3c405384ed12e5 0x1ca009c0730026)) (q (w 0x386a009c01308c6 0x13b458f406382fa 0x22c4262409d80e6 0x35fa053c14311ee) (w 0x2f6c093809906a6 0x2e9a0cdc52309da 0x66c0ef809906a6 0x4c01784ed179a)))) (q (q (q (w 0x1cc22f8463013a 0x66e1a98260805f 0x18c69a41df8132 0x19c1f040639652) (w 0x8cc312806300be 0x1c08c81df00a6 0x10e421e80d501e2 0x13b422f8463150e)) (q (w 0x4c04e8073005e 0xa4c1448c6e80bf 0x1c4c36e87a30a3a 0x19e2768a1480c7) (w 0xe5403380630f3d 0xcb406a841500be 0x13b422f8463150e 0x148c039802f17ca))) (q (q (w 0x6e2017c013013a 0x118c543832d072a 0x27403984ed08be 0x1a42f08b0680bf) (w 0x1dc1f08409025e 0x3c4017805f0056 0x118c276801301aa 0xfec0bb401380e6)) (q (w 0x14c10284f0805f 0x17e3f483250642 0x4e52180131819 0xf22031c0770499) (w 0x13c435a81fb18d6 0xc94190831f0466 0x342c522880480cf 0xf0c17983e30b06)))))))) (q (q (q (q (q (q (q (w 0x8cc0e586b50dfe 0x98c2b38321063e 0x1ad46a7406780ce 0x1ce190831f0466) (w 0x19e3fc806700a6 0x27654c8acb0025 0x1c6c36281071ba1 0xc8c19282890b6e)) (q (w 0xe9a06ac8e90fd2 0xc8c190849900c6 0x65a031c013069e 0xc84031876f01f2) (w 0x1fec47487e90646 0x2a72031c06701aa 0x1fa43c48953155e 0x65c26384cd0d7e))) (q (q (w 0x1fec0838a0b1ba2 0x181427584ed0ffa 0xc8418f806700c6 0x3092031c323064a) (w 0x21d419d8c370606 0x11643b74067973e 0x1e24097806706fa 0x292c51180770fd2)) (q (w 0xc8c18f839310f6 0x21cc30280631006 0x1fec0838dd10d8e 0x131c4fc406789da) (w 0x10b42c385b90bfe 0x181419183250642 0x4c206ac0631006 0x86c1818119852a)))) (q (q (q (w 0x1fa20dcc60508ba 0xc8c19081b9014e 0xbd403380631006 0x1242053c7fd01aa) (w 0x29c3c484cd026e 0x1dba053c7fd0646 0x2d40458d4f111a 0x19c3fc80a70f8e)) (q (w 0x19e190831f0ffa 0x13a43fc82730ff5 0xc7c03380a789d6 0x11a033c3230642) (w 0x6a40a8826305ea 0xc8c1928976808f 0xc8c1908aee81ab 0x35604080d48373))) (q (q (w 0x19c0318a771005 0x1fe2031c0d50fd2 0x2cc2d3406780e6 0x86c1e9837703bf) (w 0x148415980d50fd2 0x3543f4422580c6 0x167426d806c8473 0x86c21983d3079a)) (q (w 0xacc30280d50fd2 0x35611280630a42 0x35606a8a770471 0x14e4112c8630545) (w 0xc7c06a87c7037e 0x3560318801064a 0x14cc2a480b30b45 0x160c18f82930e5a))))) (q (q (q (q (w 0xc94151897f0ad2 0x18c40080d51006 0xc7c0fa40638642 0x15ec0dc40d58646) (w 0x7d604085b68373 0x8e6275809b0a21 0x7d6191832503e9 0x23a43f4423b84fe)) (q (w 0x93617d8d82848f 0x21f212bc1530ff5 0x7d4149827f0e5a 0x9ce64887fc84b7) (w 0x98c124825f0f8d 0x1dc29c81b504e6 0xc7c149802b0e5a 0x96c0788801064a))) (q (q (w 0x1f64192831f1002 0x6e43f4425b80c6 0x1e241878c248373 0x13346ea81cf1292) (w 0x11b40068b351712 0x27bc1e7846f129e 0x1ff419183210026 0x73e03187d904b6)) (q (w 0x1dbc17583e31395 0x1ff418f8b1f016a 0x3752139c24304b6 0x23f4185812f161e) (w 0x201427a84770f12 0xc8c190831f04e6 0x18c3ec80270ffa 0x1cc3fc81cf0ff6)))) (q (q (q (w 0xf2a039c1b90bc6 0x95a0e7c321063e 0x6e4191831f03b2 0x1cc07881cf0ff2) (w 0xc8c18f815280e7 0x13b40cb8246839f 0xc8407881cf0ff6 0xee402f41978646)) (q (w 0x10dc0e2868d1712 0x200c009834f13de 0x18c3ec8a2f0486 0x20120e2c52304b6) (w 0x1b143b780d5059a 0x1fec0e7823301f6 0x1f643fe8197038a 0x1ce033807300c6))) (q (q (w 0x21cc0d484b102f1 0x2eac3a940d58d2a 0xf0c1e483eb00ee 0x1ff40ae8321063e) (w 0x1f1c03187d903a6 0x237a0cbc25b00e6 0x96c03987c70476 0x2ee20e2c0630fb2)) (q (w 0x1fec03b8be507a2 0x71407881cf02f2 0x4b443981970ff2 0x1f6403987c703a6) (w 0x21ba039c25b00c6 0x13ac1a780130916 0x200c474805e832f 0x13ac033405f963e)))))) (q (q (q (q (q (w 0x17e3e3807300be 0x190c14682f90121 0x7940e1864f0cd6 0xa7439685391062) (w 0xc7c0fa83fd0526 0x43d287ff064a 0x90c03183230006 0x23a2033c80100be)) (q (w 0xc8c190831f014e 0xa403940a780e6 0xb5c03589ac838b 0x180446f82a900ca) (w 0x16c42db85b904fe 0x280c46285410102 0x181c58f852315fe 0x19c0e980a7038a))) (q (q (w 0x17c0398323064a 0x70a032c0630fb2 0xc7c29c883103ca 0x90c0318001064a) (w 0xb1c153400180be 0x1944000880103a6 0xf2414680770cda 0xa4c35a829d0e5a)) (q (w 0xc7c11981f507fa 0xc8c00183250642 0x19402f80630fb2 0x63fc81b905b2) (w 0x1cc27588e90371 0x5040bb40018002 0x3cc0994003810a 0xc0c6b9405f8002)))) (q (q (q (w 0x1960e68e0680c7 0x19e3ba80f90811 0x201a039c83b02a1 0xd6a040c77113a2) (w 0x86c19d8c37172a 0x4ce2018bc6814f 0xcc41a7826f003d 0x4f400e8aba8373)) (q (w 0x10240a984750096 0x420d82230056 0x307c0318742838b 0x73e17782f1186e) (w 0x205a0a7c14f12e9 0x165c0eb41d98406 0x79671a89df04f6 0xf9c0018d9d028d))) (q (q (w 0x8cc1f482550c4a 0x258c5ea41f58002 0x5a101c605189e 0x4279814706c2) (w 0x184c1f38acc8477 0x1ad408183c50792 0x91e00082330056 0x38aa0a7c14f09f9)) (q (w 0xefc1f4415d82ba 0xa4021425789f6 0x96e27482aa8087 0x9be1c28ad319b1) (w 0x1aec001807907e1 0x13240a3869d1b3a 0x410342738002 0xa460008618840f))))) (q (q (q (q (w 0x1a82152c0010c35 0x447342a98002 0xab600086a28557 0x183a157c0010c8d) (w 0x430942b58002 0xb7e0008b8c8583 0x3052175c001170d 0x46ae42f38002)) (q (w 0xc260008d9c8607 0x128209dc0010275 0x46e0430f8002 0xc860008e1e863f) (w 0xa02075c00101d5 0x443c42818002 0x4d600081348647 0x2df205cc0010171))) (q (q (w 0x417043258002 0xb0e00082c285c3 0x1ea193c00116f5 0x418c407b8002) (w 0x24e00080928633 0xdc20a3c001028d 0x41ba43298002 0xcd659c82208003)) (q (w 0x29a19dc4eb0a3d 0x178454e40a78bc6 0xd4e2ef88988693 0x318a093c4ed024d) (w 0x177c0a743679a66 0x360068056829f 0x287410f84cb0641 0x5dc16e848880af)))) (q (q (q (w 0x4b431286950cca 0x375c47042dd8466 0xad4155432180a2 0x15a411782f286e3) (w 0x32da179c38519b2 0xe7c0634225844a 0x95c01540c786be 0x74c13b8a6484af)) (q (w 0x1fac701876c86e7 0x3ee07d874486eb 0x1fac3f98d391c2d 0x1e404283f086f3) (w 0x51c15782b50d72 0xa92157c4c90996 0x4d408281010282 0xfa401581770996))) (q (q (w 0xdf611986250802 0x31321c7c68f0351 0x14ec47842a18542 0x18146bd43918406) (w 0xadc4b682e68727 0x5dc03b81850512 0xe3c41c86730cfe 0xb9e107847c830b)) (q (w 0x9d41c7c0b11a25 0x181426382b1072f 0x13e460c439f89da 0x7ec2b78ad90a32) (w 0x160c1cf83a99842 0xac43c5830b1752 0x202430284c7099a 0xe7e27484ed0a46))))))) (q (q (q (q (q (q (w 0x13b429186050751 0xe5c5d485830562 0x28ac15884ed0c0a 0xe5e27484ed1012) (w 0x107c15683890549 0x124422584c30032 0x1b5409b84dd0812 0x15240ef42ad8466)) (q (w 0x203428e80c30146 0xab43c58ae315b2 0x11fc396897f07c6 0xa4c15184010906) (w 0x202c226881104aa 0x13a427688090f52 0x30e18e80228147 0x148c40483970146))) (q (q (w 0xe7c276880f09d2 0x14840708118863b 0x117410d89690b0e 0x13b418e80e18c0a) (w 0x2e7413181848233 0x1f6c13e81fb04ba 0x118403b85050682 0x4643f580a501e2)) (q (w 0x1484032813109da 0x11742308077029e 0x13b408c87eb0c0a 0xc34571851880cb) (w 0x28c24b80228263 0x344c098838f098e 0x19440785230c0a 0x202440580b90f16)))) (q (q (q (w 0x4643f587a909d2 0x14543ed406589da 0x28e13a8e0904ba 0x28c03282711a29) (w 0x2e4230878b00ee 0x20243d4880b0c0a 0x46428287eb09d2 0xb8c0d2406589da)) (q (w 0xa44048834505f2 0x1a3c043808301e6 0x202c0548461014a 0x1dc402987eb0f52) (w 0x13b42748065016a 0x102422583288147 0x4dc043808304aa 0x202c3c58bdf099a))) (q (q (w 0x46611986250f52 0xd241ae85c11b95 0x61626381470616 0x3cc19482b504aa) (w 0x1ea440584090896 0x30c405818485c7 0x20c171813d056a 0x344a043c7a9010e)) (q (w 0x16942d38db10abe 0xa944e7805707c6 0x3cc131812f0282 0xac26b817701ee) (w 0x1b7c3128119010e 0x18140548233025a 0x2d43b887a91016 0x202403280530146))))) (q (q (q (q (w 0xf0202bc4e909da 0x25bc5c18087898e 0x202430280571022 0x13a403280b50ee2) (w 0x924648405789da 0xac096867d0576 0x1dc402b87db01f2 0x20240328053016a)) (q (w 0xb8202bc4e909da 0x3cc3ce87e1054a 0xc06d8c3901ee 0xa92032c2330c4a) (w 0xac2048089027a 0x1e743f082e100be 0x28e11986250006 0x3e415d81b501a9))) (q (q (w 0x19f403280a300a6 0xe6c2004065825a 0x8cc35a83e5078a 0x22409e82b48147) (w 0xc02f802b0812 0x10ba02fc2330c4a 0x17c0c88193033a 0xb8415482ab0e46)) (q (w 0x1b7c26082931276 0x121424084870152 0x29404483268187 0x8cc31280030056) (w 0x2dcc523826c81f3 0xc9c0d486670286 0x107c07c80f7056a 0x68c3da85b307fa)))) (q (q (q (w 0x14ac29281a1033e 0x24ec054868f0186 0x189400182b30526 0xefc29940c38466) (w 0x79425c882502ee 0x10d43ad83fd1052 0x1ca429585270a4a 0x1cb411986250152)) (q (w 0x3e61f184c70526 0x9043a489750889 0x3e417082ab00be 0x131c26483e307ce) (w 0x30c12a8a1d02f6 0x1b7c4bf80650982 0x17e02b80a90546 0x25d4098852315b1))) (q (q (w 0x9ec51c40658c0a 0xb1c0f781d68187 0x2f207cc9df1c6a 0x2efa05ec1770112) (w 0x3e44d88119891a 0xa3414d81508283 0x98c0b7821e82f7 0xf8c2ff8c5b098e)) (q (w 0x181407c8de70b26 0x17c16582c71a12 0xcf41e440f9859a 0xb9438482b50112) (w 0x1dec1c2851d04de 0x25fc35a8765029e 0x8cc31280030546 0x2a436f84c102df)))))) (q (q (q (q (q (w 0xb340c2c5210ef2 0x17c02b84ed01f2 0x64e1738dee81f3 0x1f541ab836b03bd) (w 0x74401682a6833b 0xb1405a819d006e 0x64e3028192805b 0x1fdc2d885bb0125)) (q (w 0x1fc43f980cf0fea 0x8cc31280030286 0x5dc05f82931276 0x8cc312802b0146) (w 0x2dc6a58c268127 0x1814049807700ea 0x2cc11484150486 0x24e05a8dd3184a))) (q (q (w 0x145c1098393175d 0x374c61280b30126 0xb1401684690326 0x181429080a90d1e) (w 0x2d407c805709da 0xb6164811309d2 0x181404882f5184d 0xb2446f874318c2)) (q (w 0x13a405a81130682 0x1422016c0f9005a 0xa5a049c4c70c0a 0x24c6f78011184a) (w 0x11bc12a82c512f6 0x3e408982c9005a 0x1de4290816e805b 0x34240658b988127)))) (q (q (q (w 0x131c3b18ce700ca 0x6143028d290a1e 0x13b402b80f90efa 0xb5a032c02d00be) (w 0x28e44638c9d0542 0xf8c1f5874504ee 0x13b40c281d300ca 0x17c07c802d00ae)) (q (w 0x28e5348d2880cb 0x36c468481ed03ed 0x28c1f185a70b4a 0x1d8c097876d139e) (w 0x2bc5b9826301e2 0x22c26b80db0272 0x189435a806500a6 0xb43be8233025a))) (q (q (w 0xb602f805701f2 0x152415b81e30631 0x98c17785a704fe 0x1a3c0a88d0b05ea) (w 0xf8c096867d0152 0x13044ef809280cb 0x1df41f180a90dbe 0x50c3b680650166)) (q (w 0x13043b28777025e 0x1963b580a90dbe 0x10240bb82730179 0x1d943bb83e700ca) (w 0x130411986d50c4a 0x1963b580a90dbe 0x165c68480d118a5 0x28143bd877d167e))))) (q (q (q (q (w 0x1dc3a282ab0476 0x5dc523830900a6 0x1d943bb8409015e 0xc05486df0982) (w 0x10c426382330c4a 0x51a049c4cd0ec6 0x741b080b7856a 0x4f425d83c3078a)) (q (w 0x10041f48093017b 0x189435a800300ca 0x1dac3bb87650466 0xc05e40658c0a) (w 0x4b433e83208127 0x10040498056817b 0x8cc35a862507d2 0x14dc6eb8050817f))) (q (q (w 0xf0c25b8b670366 0x8ec502836106d2 0xad43768725028e 0x40c07f8085054a) (w 0x15c05f840902ee 0x1ad431280a90dbe 0xa4c49d872d0466 0x2161f484010862)) (q (w 0x7ec10d858308f5 0x181446183550bfe 0xb0408440bf898e 0x101c4b882be8197) (w 0x1f5c06580c1083e 0x10240bb8089017e 0x181404280030126 0x17c0168065016a)))) (q (q (q (w 0x13a422684ed00ae 0x8cc35a862507d2 0x1e72042c401098e 0x24e0c8818d056e) (w 0x15a43f880e1104d 0x16c42d984b70512 0x14ac29285290fc2 0x24ec4bf8093010a)) (q (w 0xa4c15184010cfa 0xb403280b5025a 0x13a4276805700be 0x2d240988b96810b) (w 0x7ec3c28377052a 0x373c3f2847b0cee 0x169c30282330daa 0x2d413b85a50b06))) (q (q (w 0x13a4276805f00ca 0x2141f183eb0e9e 0x5fa049c02d00ae 0x8dc11f8b2f00ea) (w 0x9dc2d280930362 0x19405a86050e9e 0x13a4276805f005a 0x15c04283eb07c6)) (q (w 0x1d468a894c8127 0x8dc11f823d165e 0x8cc31286050362 0xf8c13a8b78817f) (w 0x306413b84d48197 0x2fc1f580b50196 0x5f425e80b0817f 0x2c627486050b02))))))))) (q (q (q (q (q (q (q (q (w 0x2c408886790219 0x1b42b2893106f6 0x13a405a8277035e 0x2d2430281308163) (w 0x2fc1f185a70162 0x19405a8277010a 0x13b402b805f005a 0x9f462140cb89d2)) (q (w 0xef403a84c303f6 0x1b543128d37129a 0x2d413b80cb0466 0x17c0328093010a) (w 0xb427684e900ae 0xe1403187948197 0x13740bb8247025e 0x90411986250006))) (q (q (w 0x34605d82a312fe 0xabc155847f04a9 0x7ec094882f104e 0x3440448075056a) (w 0x249412081ab0176 0x14b45cd80cb0722 0x181413b85a70162 0xf941f383e3016a)) (q (w 0x189400182a312fe 0x24c05f85830466 0x113402f8065010a 0x13b42748057005a) (w 0x4c456c875c8127 0x19dc2b487470a3a 0x161c7108523070a 0x1b541f586050126)))) (q (q (q (w 0x160c151897f0466 0x17c0328085017e 0x13b42748057005a 0x7d423f82aa8127) (w 0x8cc31280030612 0x98c13b81fc8163 0x19405a80930b4a 0xfac1f1805f005a)) (q (w 0x13a42768057010a 0x9dc16784d48127 0x2141f580b504e2 0xb4032809305a2) (w 0x13b4274805700be 0xddc1678d4a8177 0x2ec2d285a713be 0x2141f180b505a2))) (q (q (w 0x17c01680650126 0xb627684e900ae 0x5dc13e81fb00e9 0x19a202fc2330c4a) (w 0xadc17b82f903c6 0x17a032c1511a16 0x208202fc1430166 0xb5429080ad029e)) (q (w 0x1d412f81fb03a6 0x118436a897f00ee 0x1f7c0a182330546 0xb4276805700be) (w 0xb43f780b309d2 0x2bc029405f89d2 0x15c3f7814300be 0xe7202fc4e9005a))))) (q (q (q (q (w 0x24414f85b3029e 0xb7c3378b9302f6 0xac347893b01ee 0x50429080a90526) (w 0x9a405a87590eea 0x20743d884ed0486 0x4f4159805f05b2 0x34aa042c4e9005a)) (q (w 0x14c16581251846 0x248c4e78605010a 0xbc097802d09d2 0x83c67d408580be) (w 0x220440f40939a56 0x148c41081fb036e 0x24c0d68d751b36 0x71a049c9cf0c0a))) (q (q (w 0x85c2d982510a5e 0xbc40bd85bd03f6 0xbd4329866f1726 0x1dd407b809105be) (w 0x24c02980b504ce 0x1ca449d897f01e2 0xa8c01586950cca 0x208c09680a90526)) (q (w 0x4bc491813d010a 0x1ec402b8605005e 0xacc02f82d9103a 0xbe02884e9005a) (w 0x74c1c2839d09e1 0x7ec10d825f1042 0x1dc045807500a6 0x13a40168057005e)))) (q (q (q (w 0x2b415b402f80be 0x2163ef81fb1042 0x21409780631245 0x2e6c0e687b31a56) (w 0x20841c284f1073a 0x7ec1078219036a 0x1d412f84950eb2 0x1b54302807700fe)) (q (w 0x25fc096867d0466 0x5640e740638546 0x18140e681d5024a 0x151c1c28c4a80eb) (w 0x1d447885231042 0x20841ce82f280eb 0x4bc03a85210406 0x5dc08180ff0f1e))) (q (q (w 0x14c031802b09ba 0xa8c4bf86b505b2 0x1f7c11986250006 0x30e405a877480c7) (w 0x8cc31280630486 0x13a4276802f0fbe 0x2cc02f802d00ae 0x9840f786c8805b)) (q (w 0x10e4197402f84be 0x17e13b805280af 0x2c2031c02700b9 0x2a436f80a50982) (w 0x21600e82a480eb 0xe1a049c08905d5 0x2882056c3e917ea 0x1fd42658bdd0552)))))) (q (q (q (q (q (w 0x16e42de85fd0bc2 0x4b433e88270f76 0x2ee263847f0906 0x2fe0d284cb0551) (w 0xa0c15c8b210b69 0x2ec10b81e7017e 0x2a439488270f76 0x4b433e81cb12a6)) (q (w 0xb423f848308de 0x8c417a84771032 0x98c4f082168177 0x15c4d140bf87c6) (w 0x20ac2fe859115b2 0x1fd429a85e119fa 0xaec5ee85ad01e2 0x4b433e8523056e))) (q (q (w 0x206401682930e5a 0x15e2e585b908ee 0x203c0df80131055 0xc641f683e50cd2) (w 0x172c2de805703c6 0x8c405d8401017e 0x6a440c809105ea 0x1a3c41387bb08ee)) (q (w 0x15e23780a90e52 0xfe205dc13d0811 0x1dd200dc01b003a 0x38c1f584c70802) (w 0x8c3b985c113fe 0x1dd4237802d192a 0xac44d68ab0817f 0x164c05f85ff19ce)))) (q (q (q (w 0xb464a85c30c0a 0xec144876c817f 0xb43b986050a16 0xa24285403b8ed6) (w 0x33b2065c02d0ee6 0x34ec185803f026e 0x1dd40658ceb0076 0x106c64a82cb0ed6)) (q (w 0x21201dc02d0ee6 0x2ec20481530096 0x13cc09a8d3b06fa 0x1ddc20d803b0996) (w 0xb2c3b987750eca 0x2fc684802d192a 0xb464a85b90b86 0x1dcc20d8b608077))) (q (q (w 0x352c178403f805a 0x33ac31489490bf6 0x8cc09786d5007e 0x27243ba86050afa) (w 0x1dcc2378c950076 0x1424684403f805a 0x2164e486050b2e 0xec04284c7007d)) (q (w 0xee237802d192a 0x7a01fc6051291 0x163a042c02d058e 0xb41108b1b066a) (w 0xcd40a58766817f 0x32e0168221003e 0x32c67684cd0559 0x13bc01a80bf1936))))) (q (q (q (q (w 0x1eb400f8481090a 0x11e404287af102a 0xb2c0168c950076 0xb464a8479003e) (w 0xb427740858076 0x18943a5803a817f 0xb404288130466 0x248c66e876681a3)) (q (w 0x2fc01a89d1025e 0x8cc312803b192a 0x3443f7802d1026 0xfc68840e1810a) (w 0x19c09786890496 0x3440fc87ef04fe 0x3843ef80fd0c0a 0xb404288130076))) (q (q (w 0x54c29882ba81a3 0x1f7c51480fd03b2 0xff433e82cb0a36 0x204c01d841b025a) (w 0x3444e485b9010a 0xa4237802d192a 0x204c04382548077 0x5a401686051036)) (q (w 0x131c25240858076 0x21e302841b08a6 0x212068c3311c99 0x427340858052) (w 0xa43ba8001976e 0x1dcc3b287770076 0x216042877d005a 0x2cac3c682cb0195)))) (q (q (q (w 0x95401a84c7099a 0x7c042803b09de 0xb401488130442 0x202c3d480c68197) (w 0x7412b825507d2 0x1154204802b0096 0x31e27d82330d8a 0x32e01d81690195)) (q (w 0xd7c0c3869f028d 0x9541f486c513fa 0x108402940e18466 0x13bc1dd80e081c7) (w 0x1dcc3ba87770076 0x3e629680cb005a 0x51c07ec6a50569 0x140419b877b0213))) (q (q (w 0x131c1f1802513fa 0x40408288fb119e 0x72c149825507d2 0x1ddc04286050446) (w 0x106c27787750eca 0xec016877305da 0xa406580f90ef2 0xd9432581988077)) (q (w 0x3540788def11be 0x7c110802703a6 0x352013c03b005a 0x21601d80b503a6) (w 0x14f401783d71c99 0x106c04280f10682 0x21601d80b503a6 0x148c16081910891))))))) (q (q (q (q (q (q (w 0x741a180a70d4e 0x12c09787ed06c2 0x21ec0a980bb00ee 0x238c08389671446) (w 0x14b401d80b5010a 0x18941dd8293025a 0xb40e589530466 0x13bc09680270836)) (q (w 0x76016803b016a 0x8840e980b301ad 0x142025c02d003e 0x259c096867d0956) (w 0x12a042c2330c4a 0x1f7a013c12d004e 0x330c463404b810a 0x1441eb82631c9a))) (q (q (w 0xd0446f802f0e86 0xec05a81d30592 0x7c4070804a810b 0xb40e589530197) (w 0xeec11180f1010a 0xec05a8027017e 0xea00ec01d0a5a 0x21600e8027859a)) (q (w 0xfe01f8c3706b5 0x123a06bc2cf0075 0x34fc06b835b0426 0xec168812d014e) (w 0xac03b8409025e 0xaf40c881c4814f 0x35c1ad8211036a 0x1024096867d1a7e)))) (q (q (q (w 0xb400f802b00ee 0xfe302803e81af 0xfc42780a701ad 0x1024015812f00ee) (w 0xb44042852d016a 0x2fc1dd803b003a 0x32641c58176814f 0x8cc36a86250896)) (q (w 0x34fc0b8804481af 0x159c06b812f02e6 0x41408082330c4a 0x12fa022c1070f3a) (w 0xad409a81470706 0x1143f286a5054a 0x4143ce87df08ea 0x29c22781070202))) (q (q (w 0xb4405f83bb03e2 0x1b5400e803b016a 0x7c0e589530466 0x1fba022c02d010a) (w 0xcc405e855b007e 0x13ec09780770fbe 0x2d4204802b018e 0x21400f801d0076)) (q (w 0x2d3a053c045005a 0x1f7c50e855301da 0x2d40538107009e 0x2a436f801d0076) (w 0x1140168085003e 0x741dd80ca803b 0x7c0e58953008a 0x76296802d010a))))) (q (q (q (q (w 0xb4110836d1bdd 0x41c04340458076 0x7c3f687f70fae 0x11400f4085805a) (w 0x2fbc6884045805a 0x25a41a983cd03e6 0x148405f8c5f0b0e 0xec05a8605003a)) (q (w 0x29e164803a810f 0x4d408081050549 0x2f607081c50896 0x582063c2c50075) (w 0x2d4007835b0022 0x189406380118076 0x2d405380970466 0x2f3c05a40978076))) (q (q (w 0x25c013801d0076 0x3c455e8b94804f 0x37bc10c8987001e 0x3e01d8605008a) (w 0x97411f83d50b49 0x116138820f0382 0x18141198625001e 0x1c4410c8030801f)) (q (w 0x37bc0858477059a 0x37bc07882230076 0xb405f800f00c6 0x2fc022803b016a) (w 0x3e01d80b50c0a 0xec05a80f101a9 0x23c32587b2808b 0x2d40228def166a)))) (q (q (q (w 0x30405d40458076 0x1a941fe829d064e 0xfe419f841b18fa 0x1b544a98045036a) (w 0xe7411981cb025a 0x204c3d88821103e 0xacc01382d9001e 0x3e043802d003a)) (q (w 0x238a013c2750609 0xb400f808510f6 0x8cc31286cf008b 0x2d400e8099174e) (w 0x3c05f80070076 0xfa46e489fc80c7 0x2645d3806900c6 0x7c01d80b5000e))) (q (q (w 0x7411986c5001e 0x42031c0bf005a 0x8cc312803b059e 0x44167800a8023) (w 0x3c01d804505a2 0x1b2005c2330c4a 0xfa41f180270166 0x89c00e800f0016)) (q (w 0xec05a808700c6 0xf8c64584008017 0x47c11b82350b4a 0x181400581ad04e2) (w 0x3c00e803b016a 0x72c4a983168017 0x2c3f787df073a 0x3c00f8087003a)))))) (q (q (q (q (q (w 0x1dc01f400b805a 0x18940ba802b025e 0x9c409040118466 0x1edc2a181c4804f) (w 0x10941c182aa807f 0x7ec00d80bb056a 0x41c4b3841b0d4a 0x238c018882f0f7e)) (q (w 0x8cc36a8625003e 0xc60e5895303e2 0x31f43528299064d 0x4143ce87e5172e) (w 0x4422781070202 0xec05a803105a2 0x1b5416c802d003e 0x11d40e589530466))) (q (q (w 0xb400f847708e2 0x1e7408487e48023 0x1b1400f8c0b0202 0xcdc19f84510daa) (w 0x44111825513fa 0x2fc1dd81f1007e 0xec05a8027003e 0x8cc362800b001e)) (q (w 0xb400e81cb12a6 0xb400f804b010e 0x41407e400b801e 0x106c0b181470202) (w 0x1fb4422882f0f7e 0x3e110847508ee 0x1182005c0290015 0x1f5c69f80bd0c5a)))) (q (q (q (w 0x383411986d50fbe 0x4620d81cb12a6 0x41c51181c5109d 0x254c0f88e0d0022) (w 0x106c11981cb0c4a 0x36bc0a44011803e 0x74c1a0802e803b 0x1f5c05c8784804f)) (q (w 0x130a014c7e10f3a 0x1e5a016c401077a 0xa243bf879100ca 0x1a540168c43099a) (w 0x374014812d0cfa 0x5dc5238077004e 0x3c447d86250d2a 0x72c119812d00a6))) (q (q (w 0xa669b80af0812 0xf8c1f583730ea1 0x213c0a187f5002e 0x3c403b8026802f) (w 0x8cc312840902ee 0x148c0688016805f 0x5e017800b163e 0xac23f808906e1)) (q (w 0x281413180b1015a 0x1fc43d087f700a2 0x50c09e8d3f0982 0x189400186e3109e) (w 0x260c67840318466 0xd34110403b99ce 0x1394571857d16ae 0x53c02c803b098e))))) (q (q (q (q (w 0xee00585df0b0e 0x1fdc3eb8a050161 0x8cc37184c10fe2 0x7d4184823a807f) (w 0xc41487e7105e 0x119a022c2330c4a 0x2c02787e50a1a 0x149413788268097)) (q (w 0xc2405880598e12 0xfc0228a050096 0xc37184c1005a 0x3c4119862502ee) (w 0x192031c2410812 0x1fbc41187df0512 0x9041108063103a 0xc4523803b02b6))) (q (q (w 0x72c37f88fb0776 0x19f434a82330c4a 0xa400b8243025a 0x81c0108412802f) (w 0x305c2b983850532 0x28e42c185930fea 0x1fc41dd85a51b9e 0x98c13383e30043)) (q (w 0x4f43fb84d70146 0x2bc632887f109e 0x8cc35a86250776 0x4b400b80530116) (w 0xa601f87ee802f 0xaac1c282e50569 0x189400187e10fca 0xc2402c40318466)))) (q (q (q (w 0x1324502803100ea 0x1b8c260802d008a 0x22420480030482 0xc6119862502ee) (w 0x35201dc00b163d 0x3934198841302e6 0xfe09681d3005e 0x1d44022c25b0441)) (q (w 0xed43b684571a06 0x1d4202cc00b00d6 0x34d452383b51106 0x98c09580591a6e) (w 0xe1401f87d71a16 0x189401d85230fea 0x2c3fb82330d8a 0x98c2088020807f))) (q (q (w 0x135c133813d0ea2 0x22c05780db051e 0x5c096803f00a6 0xc6c04a83b48043) (w 0x1ac3c8403f8fce 0xa241da824d00ca 0x9040ad82210096 0x1fc0a183bb008e)) (q (w 0x14c0788077004e 0x14c013803f0016 0x23ec37f86250cfa 0x1a3c07880771166) (w 0x72c119812d015e 0xeec05480a508c2 0x5e0108143002e 0xa141818b9300a1)))))))) (q (q (q (q (q (w 0x14c31385630516 0x203c017812d08c2 0x202c3d487eb0a0a 0x26643f64021802e) (w 0x50c4fe8ae308de 0x8cc01786c51a6e 0x2bfc5f283310442 0x182013c1d31c9a)) (q (w 0xcc714806f0156 0xd3c52a8b2712ae 0x2017c00b0806 0x62401782210fda) (w 0xc3c14787870ea2 0x1fc43d087f70fde 0x8401380531406 0xf72000c03b0a46))) (q (q (w 0x38341bf80bd17c2 0x8840f8841b1932 0x1dc041807d112a 0x118447d895301e2) (w 0x50c29681cb014a 0x14c00b80010016 0xec2918021004e 0x1fdc05489e28003)) (q (w 0xd3c4f88b26805f 0x2c1ff819717ca 0x32641bf83d88067 0x72c23088fb00ee) (w 0xbc0a180330442 0x26c20b851108de 0x84013800107fe 0x6005803b0a46)))) (q (q (q (w 0xbe40f182090501 0x342c13e8bdd0206 0x1f6c052846108b6 0x1fac2828811101e) (w 0x4b433e880b0f52 0x213c24c80668043 0x2c9c1f183f507d2 0x4c093846f009e)) (q (w 0x46291852d0022 0x16442d287410a8d 0x60c0dc8a5707be 0x441ff823908de) (w 0x401d85230042 0x295a000c00b002e 0x7d2008c00b02be 0x4e05280750906))) (q (q (w 0x5e10682910cb1 0x1e5a013c00b0c0d 0xbe3fb87e70246 0xce01580930811) (w 0xcc08180ff0549 0x34c12d8c048067 0xfe119862502f2 0x11e3f586d10fdd)) (q (w 0x1e5202ccd1b1931 0x18641087bb0172 0xb9400a82b50e11 0xe14001808d04de) (w 0x1fd43eb80cf0982 0x1e843f587f70fde 0x8cc31280a90dbe 0xdc02940158016))))) (q (q (q (w 0x2940468b7301e2 0x1894410880f105e 0x2fca031c00b0466 0x19e005800501b2) (w 0x119c03380370f81 0x2022036c00b08d6 0x119c20a806d162a 0x1b600582330daa)) (q (w 0x19e00580671335 0x244a789a1052d 0x3aa004c00b00ce 0x336417285690112) (w 0x202413c8af908c2 0x241ce884f1a36 0x18c42180f100da 0x14840a782330c4a))) (q (q (w 0x4bc09f88108013 0x160058005011a 0x20c1af8e0d016d 0x1b1423089fd0836) (w 0x954149893b0466 0x1401b805307d2 0x8cc36a8625001e 0x3c4149893b03e2)) (w 0x8840528101020a 0x2c00100c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644890810),(1,19193782283),(2,5030617005351741855834142682128443),(4,7342846364302889979658636421947451),(5,223),(6,66497856892332171687223435),(7,57494912200933245791932194031108104281),(8,1053963822799904966),(9,36573695829049872969293858),(10,7342846365512037200734546756583478),(11,262457192598933338477446643718),(13,58830784421895),(14,51509653890049695051188111275354030114),(15,14362787926),(16,9150639016134923698254),(17,16711876686),(18,136903694868558),(19,250),(20,614085966194455529570485682199),(21,180238),(22,12765583798753701347343),(23,11585672273263982772344),(24,7343089005991124888661103858901018),(25,15089792469104259776522),(26,136903090692231),(27,837770147750133895),(28,9187523502580377649304),(29,235),(30,123709487775768),(31,8302003220351363178518),(32,927827290380279867),(33,123709554925713),(34,1013412181277024342),(35,104580717481811498394419258),(36,8560329705974331482318),(37,856725237278850295332877066294),(39,14564114486),(40,48),(41,1425454),(42,247610677356250354299502420008),(43,8633621220331608547383),(44,104580348465810799044780058),(45,16846266539),(46,8634008573885799587975),(47,11879456814),(48,8634085118581622472763),(49,5030617007165499520137560635293755),(50,53175407677985481763499624482178613264),(53,123709957578905),(56,1417271),(57,2351164),(61,14352854951277334020113),(64,10552501493742019657754),(70,8486502173637977514081),(72,60),(74,15100747921),(78,136904701567183),(80,827030392630063734068028760081),(82,483350),(84,413),(86,96765144211544),(87,5301985306),(89,177),(97,127007553036433),(98,136904701485232),(100,136903694671950),(102,9187537016679942447309),(103,1053968769124950074),(110,1441275038544396384),(111,487304289940056460222226387314046782455842),(113,136903157686318),(114,1053968768856514614),(115,999912930017943567),(117,32947176530036429013794822),(118,1121523315305226415),(119,66526963753040),(122,136903761985741),(125,684626314036174864),(135,1053969871657164975),(138,8191327264458348617875),(139,968376186748395655),(140,136904701567189),(141,9224435015574619955409),(142,136903627759817),(150,432),(153,118211392708743),(157,1751932692922064902),(162,9187523510828996673688),(166,616564870211069025041126121676),(167,15772434638),(168,2621500),(171,1504317179809054734),(173,104582635988231160192491546),(174,43985767284783),(178,1008908581582078010),(179,3959767069),(181,123707273224246),(182,481917599413035034),(191,102266795638798),(196,103915124400186),(202,9187478465486337466544),(205,70730351734178520023482510),(210,14905419600110310195234),(211,9187541525228177244333),(220,8523328116590300037175),(225,10846928735012546469894),(228,70729023460508926341406892),(229,416),(235,1121523312889266344),(237,137455598313677),(238,1035927981128999046),(245,136900808777873),(250,30226724555076230629834775),(252,3691397142),(261,10994520702001000833034),(262,10994736874783114616842),(266,11879686190),(272,14362820694),(274,58830852251686),(275,1053944578930204810),(281,428),(285,117269752556264099083395151),(288,199027308748835),(298,6510313560),(300,792729752825872427),(309,175929980952593),(311,13430860047556111097932),(318,32439284351002),(320,2028387053914156230609478617219078),(323,15101231313),(327,385041),(328,1823976541990764550),(329,420),(337,424),(341,1747451636638908488),(342,264949395131644472207471820829),(346,1751918947952836614),(353,792311850465047722738653028358),(361,491568),(366,32438814629902),(370,606227),(372,136904969912398),(377,7342497225311909192203862630547462),(384,247606446115881701997610811420),(387,1008908583327432800),(388,1751930493898776586),(392,1121526065091322072),(393,9187519004480456212653),(394,129756265054353),(397,1117005966950203407),(399,1823990286959992838),(401,297135835857889432578000748568),(402,193132550029904561722414415878),(404,2028481147634191950828891317288966),(409,121509860958346),(412,138004615774379),(413,123708951060619),(421,999912930219769991),(425,15772434634),(429,810744151738220686),(435,8633913992795529773191),(439,100066027593782),(442,86445796998757453740326959),(444,846820508001962256544255631418),(448,136354878587085),(454,16711999657),(460,102266796474422),(462,1053968771675086944),(464,684626311486234648),(465,8634112156669644849190),(467,999912930488664206),(474,123705259122711),(500,6510280784),(505,166588495134734),(508,58830784872486),(512,6510313552),(516,213014),(518,9187491980680044454033),(523,15101190304),(524,8302034753247082283184),(526,123709622419609),(529,136903627759820),(533,999912930219794567),(535,13726043988679308247090),(543,127558181658824),(547,21475221521),(549,6510190618),(555,5301780497),(557,32989308706842),(560,483342),(583,1950154857327812630),(590,1117021915640823996),(591,129207717298352),(608,193520556695629),(617,95119165472814),(632,58830449360938),(635,13208413748962376736809),(642,113262180548635),(649,483357),(652,1126020866544992437),(656,1884387),(657,1917155),(680,1621361843598065704),(683,59380809392170),(684,1121523315976626377),(688,9187469459936350150844),(689,1414189110826254383),(702,6174728218),(776,69521425946094037854437510),(779,14315123789751604543522),(782,15089887040847405711394),(784,3449143),(786,3514655),(787,3547451),(806,3186983),(810,3186987),(813,1013431976714281105),(814,136904701509837),(818,3547439),(820,247603725700719154157431570448),(830,3547447),(832,170428262178838),(833,794684),(842,3547457),(853,1126029114627186893),(858,3514703),(866,3514711),(874,3514715),(892,1117019165318291656),(895,3416427),(918,3449191),(1063,123157785346075),(1081,3547423),(1083,11142297321521979711530),(1087,19193618446),(1088,1630361895893065770),(1105,3481935),(1115,157234122432526),(1122,15101305032),(1125,10552591554738914148399),(1140,1818811),(1145,127558450012336),(1147,1414163272303042586),(1151,190221686333466),(1156,10552465453950152687663),(1160,67103057766500568564629638),(1164,1035930179346415677),(1181,3449203),(1182,8634076139426088599690),(1184,97318457409680),(1190,157242646298638),(1196,1121520017039089872),(1200,14228791503),(1204,15772434602),(1205,1121512869407883437),(1212,13651135607830917881938),(1222,136904701657254),(1228,123709823844559),(1240,14228791441),(1241,136904298930380),(1247,9187519004480657604814),(1263,136904701509808),(1293,69521425946094587946287304),(1306,190221686227003),(1315,157235464585233),(1338,122060355002569),(1359,492746647754446132791208009302057658155042),(1379,544757697290793403921059741836),(1381,136903762043084),(1393,14832697501),(1398,190221350682683),(1400,15839338695),(1405,13318999609771288756258),(1418,1558304300445851707),(1420,157233853972505),(1423,1925342),(1451,15772360908),(1453,19194306619),(1465,157235464855599),(1477,58827831894033),(1481,14905419600110645796898),(1483,819754099772031030),(1486,96218677125262),(1503,136904701575381),(1511,136354878316717),(1518,170428262178854),(1523,1117021915372273838),(1529,69521425950597084236365958),(1535,1035947225669755014),(1538,113259361722383),(1543,927843788289327131),(1547,837768498281513018),(1554,98967590600871),(1569,1008908581582118970),(1570,15772483760),(1581,136905037242544),(1585,8633913992795529773222),(1596,136905037152437),(1618,8634076139426289926282),(1620,927841582420713487),(1627,1612347497450889254),(1632,69521425950597084236267603),(1634,9150648010689123573927),(1669,991280),(1670,1053941280395296874),(1676,9187519004478308466856),(1682,1121526064352821424),(1684,66526963794000),(1685,1008905284121591904),(1687,66526963761232),(1690,157242646298646),(1691,12483526683),(1695,102266795638811),(1701,130304208887976),(1703,1504245711217672239),(1731,129757473013905),(1737,3959873558),(1763,136905641042127),(1767,15772287152),(1773,200118431735852),(1777,247606446115877198397983440924),(1779,136904701354157),(1789,136903090577553),(1793,1288077327485755417),(1811,136904701649101),(1818,136904701509805),(1820,1121525515335106733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x18c002884f00b1 0x88400082330daa 0x240008521029e 0x1600081cb0dfe) (w 0x1f7c3ed8d3f0061 0x1b5437f8015000a 0x14840a782330396 0x14840a740058002)) (q (w 0x4a00ac0010013 0x144c020818f0f22 0x37401788f704fa 0x1a3c1598d37008e) (w 0x189c11986d50152 0x8ac6f14013825a 0x54444084f703f2 0x1fcc06780291a16))) (q (q (w 0x1e843f587f70fea 0x2a434782b30fe2 0x72c37f82930e5a 0x4e00981550002) (w 0x8cc36a81430061 0x291c03240298566 0x1ec440e882316e6 0xa240108029109e)) (q (w 0x2a434782b30026 0xa4c31082330c4a 0x16ca009c1cb0dfe 0x8618085bd0536) (w 0x1600280150025 0x10ac50d83810729 0xa3c3a884030266 0x234003805d00a6)))) (q (q (q (w 0x1e1a009c00b0fee 0x1e843f88c43055a 0x55401040158fde 0x2b423f8483002a) (w 0x13dc0a882630462 0x1400987d71a16 0x1fd43f787a10fe2 0x4b434a80cf0fe6)) (q (w 0xa4c49d872d0fee 0x3aa009c0010076 0x64278856905ca 0xc8a00ac0a508c2) (w 0x3c1948369089a 0xcc41f484290a66 0xf741f083e312c2 0x1bfc00a837f0712))) (q (q (w 0x6431286d50e5a 0xa4c0e5844b00ee 0x118405282330a3a 0x1efc416882f0286) (w 0x3e00580011052 0xf8c1a880ef0441 0x1be41ca83dd07c2 0x2d6c00580070696)) (q (w 0x3c04682330c4a 0x4c01d80050002 0xe9400a40078016 0xaaa010c569146a) (w 0x9ac2a581c30c9a 0x10a41fc85331716 0x100c4b083310eb2 0xdfc1c183dd07c2))))) (q (q (q (q (w 0x6439686ff0042 0x72c36a869500ee 0x4b423080a50526 0x2074411881f0466) (w 0x86005839d1042 0x34bc29984b712f1 0xf841f183311a52 0x1bfc00a837f07ba)) (q (w 0x72c225872d1276 0x3940bf80770526 0x1c3f18d3f0fca 0x140008021001e) (w 0x1e00580130076 0x9f403b825900a5 0xa240a184610ac6 0x6d402b812d0c4e))) (q (q (w 0x188413182b7015a 0x3c14482931a16 0x4c003803b000a 0xa041358324801f) (w 0x3fc10082090d1e 0x9f40b680a90036 0x208c40f8461014a 0x213c41087b1103a)) (q (w 0xeec0008007001e 0x16009803b000a 0x66a003c5df0d55 0x2042007c0530016) (w 0x2664288831b02ae 0x1ad43cb84e10086 0xdfc005823302ce 0x76c2bb81fb16ae)))) (q (q (q (w 0x14842ef858712d2 0x15ac6ed84f08027 0x1c3c392842f05b6 0x24ec17b82f90c3a) (w 0x78c11240158526 0x14400a81e70037 0x1bfc00ac51d0122 0x4c41780218396)) (q (w 0x20b43df8829000a 0xcca009c7f70002 0x94c2058af107be 0x161c24f849d0bfe) (w 0xa6005821d0bbe 0xb4c131811b1b9d 0xa417a85df0b0e 0x14845f3896906a6))) (q (q (w 0x5da014c0050002 0x3cc161829100f2 0x185c334807b01ee 0xed4340402f834a) (w 0x1ac03f894c8063 0xd1c11040418016 0x23140088d3711fe 0xe0420e8999098e)) (q (w 0x1d4402087eb07fe 0x1b54312806b012a 0x15a2021c00b0466 0x160c2a6855700aa) (w 0x318c0da8cc5196e 0x11e12187f50fe2 0x123c607833b044d 0xed458c866908ae)))))) (q (q (q (q (q (w 0xbf402387d709ee 0x8cc312812d0f0e 0x1e843f882930e5a 0x14411882630eda) (w 0xa6402340558486 0xa6c0fc40478392 0x1f5c27b83b50602 0x2f3c02a8155008e)) (q (w 0x1e843f882930e5a 0x8c413180cf0fe6 0x155a023c04300a2 0x15242c18225048a) (w 0x15613188f3062a 0x1541ba80451211 0x11c029828f0ea2 0x8cc312804300a2))) (q (q (w 0x4c04887f30fea 0x72c37f8029000a 0x15f411040438002 0x23140088d37068e) (w 0xe0420e8999098e 0x1d1c020878b07fe 0x6a008c06b012a 0x1e443b1802f0a9a)) (q (w 0x6e3ca87930efe 0x974208800d013d 0x159402d85a711e6 0x106419580e90a32) (w 0x2c2c881af09c2 0x7241b38c63198a 0x1a3c018801b02d6 0x188411986250152)))) (q (q (q (w 0x90c02882630526 0x8cc3128011179e 0x81454f400d8016 0x1dfc3c880118a3a) (w 0x196a00dc7950f26 0x1d6c008402f8016 0xbc3af875d0e92 0x9a4133801b09c2)) (q (w 0xbe4028800d00a6 0x1417a82fb05ee 0x72c37f80290026 0x604880430002) (w 0x14a002c00b00d5 0x2cc622400d80ba 0xcba008c0010aa6 0x93a009cacb177e))) (q (q (w 0x62c6028ac707e6 0x379c13882cd00a6 0x7a463c8c25034e 0x16441d783b304c6) (w 0x4c19680c50cba 0x44c681b50ab2 0x277c07689408027 0x154c0248313137e)) (q (w 0x400885230026 0x9dc1638d188027 0x38d44ef80c303ae 0x26c408c80488037) (w 0x148c00985530036 0x43a008c0010022 0x353a009c00b163e 0x195415a820b067a))))) (q (q (q (q (w 0x15a4137822f0e12 0x13c437f84c10006 0xb9436f86250d6a 0x2a411983850396) (w 0x1fcc3f580cf0fea 0x3304110401b8f42 0x2bb42628029806e 0x1b5407883bd00a6)) (q (w 0x8cc0528461015e 0x203a018c00b0286 0x203440587a90042 0x3492010c0010b92) (w 0xd6c17a82710b26 0x131c16382cb0122 0x2bc200807700a6 0x50c010803108c2))) (q (q (w 0x1484000814f0036 0xa458a40318022 0x1b54078805300b2 0x1fbc1198409015e) (w 0x2c410884f1012 0xa600880310076 0x7d2018c0110011 0x10bc10685250476)) (q (w 0xbdc17c87250cb2 0x3fc01983090522 0xb4144827d11ee 0x12c5b980030482) (w 0x3c400c82210042 0x50c052846102b6 0x8cc36a86250b92 0x4b431382931276)))) (q (q (q (w 0x6c00081cb0dfe 0x4601880290022 0xb4416780711a55 0xa400887df060e) (w 0x164c5cb40118002 0x3b401c82cf18b6 0x6e2a9804f071a 0x2c01580e707d1)) (q (w 0x13411680168043 0x116c13e80ff031e 0x11aa00bc1770032 0x2c28840198016) (w 0xae00589108053 0x29d2016c00b11d1 0x2c65240318016 0xde00586108067))) (q (q (w 0x65201cc00b17e5 0x2c0a640418016 0x116005893c8087 0xe9a023c00b0229) (w 0x2c20640498016 0x13600580cc8097 0x14a005c00b0141 0x90c015405583a6)) (q (w 0x15e5ce80528057 0x346202cc36700a5 0xd6c029405b8486 0x18e631805280bb) (w 0x14a009c01300a5 0x6c0294065822e 0x14ac29285b28037 0x185c09d801680a7))))))) (q (q (q (q (q (q (w 0x364c11882f70206 0x4b4439868300a2 0xa24149893b00a6 0x12e0c0804a802f) (w 0x1e1dd800705d1 0xbdc0f1818d0039 0x2440288bdd05f2 0x24ec029812d0cfa)) (q (w 0xa200ec2890526 0xb3c0eb4029918a 0x98c031406785a2 0x1384017406b836a) (w 0x18042c88042805f 0x38c60b81890b86 0xfa412a83e3098e 0xec1dd802508de))) (q (q (w 0x1fbc008800100e2 0x1be141830080db 0x6d40ee82b703c2 0x98c118806300b2) (w 0xec159809100a2 0x19f43f887a100e2 0x41c0104075825a 0x274237801f0372)) (q (w 0xacc00883bb004a 0x7e03687ef0002 0xeec012846f02c9 0x7e000801f0022) (w 0x7841b18afb0aa1 0x6d40ee83a3196e 0xbf4131806300b2 0x1c4048805105fe)))) (q (q (q (w 0x1fd43f887a10b92 0xec149872d0fe6 0x1ba010c2b30002 0x14415b823104ce) (w 0x166096867d0122 0x18e0ff826510ed 0x14402c82fd01bd 0x1e842e480cf0122)) (q (w 0xa4c39681bf0fe2 0x4096866500c6 0x16601d87f50fe6 0x164291838d00b5) (w 0x401d82b3003e 0x5400b8820803f 0x2f7400e818d0376 0x72c37f812d0cfa))) (q (q (w 0xa4c49d828900a6 0x7c00085c90076 0x2f740358050802f 0x4b433e80710076) (w 0x2e4c18f827c803b 0x6340de82f7048a 0x19f45ee809100a2 0x24ec1448053025a)) (q (w 0x5e00f80170526 0x7e02c802100e9 0xbc48c401d803a 0x111c0df80910eba) (w 0x1a3c00b8bdd003a 0x7c096867d0152 0x26cc0338144803b 0x5c00e85531c4e))))) (q (q (q (q (w 0x5e00080710566 0xa200ec21512d5 0x7e249811d07fe 0x86022803306b1) (w 0x400b804f0045 0x2b8c2b040238776 0xf8c0b280430312 0xb2c01d87ef07d2)) (q (w 0xeec012803108de 0x3092014c0230002 0x1a400784d3058e 0x3401b802117fe) (w 0x74163805c801b 0x34211848d07ea 0x1dc2308028801b 0xb2c1dd8025001a))) (q (q (w 0x36011803b0002 0xffc007c0f50085 0xec1dd8025001a 0x22dc3b1400d8002) (w 0x148c10a8e38803b 0xb1c165898d03ae 0x8c00680550002 0x42908006801b)) (q (w 0x7ac1638d0c800f 0x209c46580611bf6 0x8cc31280290046 0x8600680070002) (w 0x11bc1f483e3001d 0x3e1dd8001004a 0x20743d88015103d 0x72c37f8021001e)))) (q (q (q (w 0xa400080070b92 0xeec02682e8800f 0x379c6e38600801f 0xb2c61285931c6a) (w 0x10fc0078523131a 0xeec01282c70062 0x8c007c09d0aa6 0xaa003c001000e)) (q (w 0x26cc5ff80490156 0x9420b801f0082 0xd400383ff0776 0x3c00680010046) (w 0x44003c0010046 0x1f5c0b5836e801b 0x72007c00d002e 0xe62008ce030116))) (q (q (w 0x3400282cd002e 0x124c06440058002 0x762708958802b 0x1d4405280f10071) (w 0xa1c005804700ca 0x1c025801d07c6 0x228c09688730926 0x3cc179400b8546)) (q (w 0x253469a80030112 0x1c00487f5019e 0xe0068005007a 0xb1c02f8d4b1b0d) (w 0x1dc17d874700ae 0x34dc4a68091148e 0x1bfc09688730006 0x5400582cb0396)))))) (q (q (q (w 0xe000800d001e 0x2600385050101 0xde2005c12d10e6 0x292007c221000e) (w 0xce46c3401f81f6 0x1fc00f805700be 0x2c007887f00ee 0x9c11986c5000e)) (q (w 0x14110812d10e6 0x1f6a001c003001a 0x1c00b87d716e6 0x25341f1801c8017) (w 0x2c00a808b02ba 0x6419882330c4a 0xc003803f01e2 0x2e000800d0926))) (q (q (w 0x380c16e804b0741 0x8cc312808b0022 0x8cc31283750012 0x1c00180050002) (w 0xe0058221001a 0x154c00b80130035 0xbec03988b6800b 0x1f5c0b58ca90f0a)) (q (w 0x160028007002e 0xb2c188859303ad 0x141638e271366 0xb40008003001a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h15 h16 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h114 h119 h120 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2404182 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4091,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1032,Z2046,(R (R u126 Z3229 126) u128 128)⟩,⟨Z310,Z1236,Z2236,Z3591⟩,⟨(R u15 Z525 15),(R Z1525 u62 62),Z2463,Z3805⟩,⟨Z818,(R u45 Z1854 45),(R Z2752 u119 119),Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,Z2094,Z3333⟩,⟨Z353,(R u92 (R u82 Z1316 82) 92),Z2265,Z3639⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2538 u97 97) u114 114) u121 121),Z3845⟩,⟨(R u18 Z896 18),(R u34 Z1917 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3985⟩⟩,⟨⟨Z187,(R u82 Z1121 82),(R u98 Z2157 98),Z3467⟩,⟨(R u1 Z420 1),(R u92 Z1375 92),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3719⟩,⟨(R u45 (R u15 Z633 15) 45),Z1768,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨Z936,Z1971,(R u126 Z3003 126),Z4014⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1181 u95 95) u119 119),Z2201,Z3540⟩,⟨Z486,(R (R Z1469 u31 31) u61 61),(R u126 Z2371 126),Z3760⟩,⟨Z706,(R u34 Z1801 34),(R u120 Z2692 120),Z3916⟩,⟨Z970,(R Z2010 u119 119),(R u127 (R u126 Z3154 126) 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4105,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,(R u120 Z2053 120),(R u63 Z3270 63)⟩,⟨(R u15 Z318 15),(R u57 Z1248 57),Z2247,Z3596⟩,⟨Z536,(R u126 Z1535 126),Z2472,Z3810⟩,⟨(R (R Z827 u79 79) u96 96),(R u45 Z1872 45),(R u120 Z2782 120),Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2117,Z3341⟩,⟨Z383,(R u92 (R u82 Z1325 82) 92),Z2269,Z3651⟩,⟨Z606,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R (R u120 Z2911 120) u128 128),Z3993⟩⟩,⟨⟨Z194,Z1135,(R u98 Z2163 98),Z3495⟩,⟨(R u65 Z434 65),(R u92 Z1428 92),(R u45 Z2330 45),Z3726⟩,⟨Z650,Z1778,Z2647,Z3898⟩,⟨Z948,(R (R Z1984 u47 47) u55 55),Z3071,Z4022⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1190 32),(R Z2220 u123 123),Z3546⟩,⟨Z504,Z1481,(R u127 Z2414 127),Z3765⟩,⟨Z719,(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3922⟩,⟨(R u82 Z997 82),Z2018,(R u126 Z3210 126),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1052,(R u120 Z2057 120),Z3318⟩,⟨Z330,Z1267,Z2254,Z3616⟩,⟨Z547,(R Z1547 u96 96),(R Z2482 u128 128),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,(R u126 (R u120 Z2793 120) 126),Z3953⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1087 18),(R u34 Z2128 34),Z3424⟩,⟨Z401,(R u82 Z1334 82),Z2273,Z3683⟩,⟨(R u15 Z619 15),Z1746,Z2610,Z3866⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3999⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1155 u31 31) u55 55),Z2185,Z3503⟩,⟨(R u65 Z443 65),(R u92 Z1440 92),(R u45 Z2338 45),Z3737⟩,⟨(R (R Z668 u79 79) u109 109),Z1790,(R Z2673 u56 56),Z3902⟩,⟨Z960,Z1989,(R (R Z3094 u28 28) u59 59),Z4028⟩⟩,⟨⟨(R Z294 u66 66),(R u120 Z1212 120),Z2224,Z3561⟩,⟨Z512,(R Z1497 u95 95),Z2435,Z3787⟩,⟨Z723,(R u98 Z1829 98),Z2735,Z3928⟩,⟨(R u82 Z1008 82),(R Z2034 u56 56),(R u126 Z3220 126),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,(R u57 (R u45 Z2070 45) 57),Z3325⟩,⟨Z342,Z1288,Z2258,Z3632⟩,⟨(R Z559 u79 79),(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),(R Z2487 u128 128),Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R u120 Z2897 120),Z3981⟩⟩,⟨⟨Z175,(R u82 Z1113 82),(R u98 Z2148 98),Z3462⟩,⟨Z405,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u45 Z2283 45),Z3690⟩,⟨(R u45 Z628 45),Z1763,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z924,Z1955,Z2965,Z4006⟩⟩,⟨⟨(R u65 Z225 65),(R Z1176 u95 95),(R (R Z2196 u47 47) u59 59),Z3524⟩,⟨(R u65 Z450 65),Z1447,(R u126 Z2367 126),Z3742⟩,⟨(R Z695 u16 16),(R Z1796 u97 97),Z2681,Z3909⟩,⟨Z964,(R Z2005 u119 119),(R u92 Z3113 92),Z4036⟩⟩,⟨⟨(R u15 Z302 15),(R u120 Z1224 120),Z2230,Z3577⟩,⟨(R u15 Z518 15),(R u32 Z1502 32),(R (R Z2458 u16 16) u47 47),Z3795⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1839 98),(R Z2748 u119 119),Z3934⟩,⟨(R u82 Z1012 82),Z2042,(R (R u126 Z3224 126) u128 128),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4093,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R u120 Z2047 120),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z314 15),(R u57 Z1239 57),Z2240,Z3593⟩,⟨(R u15 Z529 15),Z1532,Z2465,Z3806⟩,⟨Z821,(R u45 Z1860 45),Z2753,Z3943⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1071,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3335⟩,⟨(R Z378 u16 16),(R u82 Z1319 82),Z2266,Z3641⟩,⟨(R (R Z588 u16 16) u28 28),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2539 u97 97) u114 114) u121 121),Z3848⟩,⟨(R u18 Z898 18),(R u34 Z1918 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3986⟩⟩,⟨⟨(R Z188 u66 66),Z1129,(R u98 Z2158 98),Z3488⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3721⟩,⟨(R u45 (R u15 Z634 15) 45),Z1769,(R Z2643 u119 119),Z3886⟩,⟨Z938,(R (R Z1979 u47 47) u55 55),(R u126 Z3004 126),Z4017⟩⟩,⟨⟨(R u65 Z233 65),Z1182,Z2211,Z3542⟩,⟨Z491,(R (R Z1470 u31 31) u61 61),(R u126 Z2374 126),Z3762⟩,⟨Z713,(R u34 Z1802 34),Z2693,Z3918⟩,⟨(R u18 Z971 18),Z2011,(R u127 Z3165 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1044,(R u120 Z2054 120),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u15 Z320 15),(R u57 Z1254 57),Z2250,Z3602⟩,⟨Z541,(R u126 Z1536 126),Z2474,Z3813⟩,⟨(R (R Z828 u79 79) u96 96),Z1875,(R u120 Z2783 120),Z3949⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),(R u34 Z2119 34),Z3382⟩,⟨Z387,(R u92 (R u82 Z1328 82) 92),Z2270,Z3670⟩,⟨(R u92 Z607 92),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R u57 Z2920 57),Z3994⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1151 u31 31) u55 55),Z2166,Z3496⟩,⟨(R u65 Z437 65),(R u92 Z1429 92),(R u45 Z2331 45),Z3729⟩,⟨Z652,Z1779,Z2655,Z3899⟩,⟨Z949,Z1985,Z3085,Z4023⟩⟩,⟨⟨Z275,(R u32 Z1199 32),(R Z2221 u123 123),Z3555⟩,⟨(R Z506 u66 66),(R Z1494 u95 95),(R u127 Z2416 127),Z3773⟩,⟨Z720,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨(R u92 (R u82 Z998 82) 92),Z2020,(R u126 Z3211 126),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4115,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1053,Z2059,Z3319⟩,⟨Z332,Z1273,Z2255,Z3618⟩,⟨Z548,(R u32 Z1621 32),(R Z2484 u128 128),Z3830⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u97 97) u109 109),(R u126 (R u120 Z2794 120) 126),Z3955⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1103 82),(R u34 Z2132 34),Z3432⟩,⟨Z402,Z1341,Z2274,Z3684⟩,⟨(R u15 Z620 15),Z1751,(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1944 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4000⟩⟩,⟨⟨(R u1 Z212 1),Z1158,(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨(R u65 Z446 65),(R (R u92 Z1441 92) u96 96),Z2342,Z3738⟩,⟨(R (R Z670 u79 79) u109 109),Z1791,(R u120 Z2678 120),Z3904⟩,⟨Z961,Z1991,(R (R Z3096 u28 28) u59 59),Z4029⟩⟩,⟨⟨(R Z296 u66 66),Z1214,Z2226,Z3572⟩,⟨(R u15 Z513 15),(R Z1499 u95 95),Z2446,Z3789⟩,⟨(R u15 Z735 15),(R u98 Z1836 98),Z2736,Z3929⟩,⟨(R u82 Z1009 82),Z2039,(R u126 Z3221 126),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R u57 (R u45 Z2076 45) 57),Z3327⟩,⟨Z345,(R u18 Z1293 18),Z2259,Z3633⟩,⟨(R Z561 u79 79),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2488,Z3840⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R u120 Z2898 120),Z3982⟩⟩,⟨⟨Z176,(R u82 Z1114 82),(R u98 Z2151 98),Z3463⟩,⟨Z406,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u45 Z2285 45),Z3691⟩,⟨(R u15 Z630 15),Z1764,Z2624,Z3882⟩,⟨Z926,Z1958,(R u57 Z2968 57),Z4007⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1177 u95 95) u119 119),Z2197,Z3536⟩,⟨(R u65 Z452 65),Z1452,Z2368,Z3745⟩,⟨Z701,(R Z1798 u97 97),Z2682,Z3910⟩,⟨Z966,(R Z2007 u119 119),(R u92 Z3117 92),Z4038⟩⟩,⟨⟨(R u15 Z305 15),(R u120 Z1227 120),Z2231,Z3578⟩,⟨(R u15 Z519 15),(R u32 Z1503 32),(R (R Z2459 u16 16) u47 47),Z3799⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1841 98),(R Z2749 u119 119),Z3935⟩,⟨Z1023,(R u120 Z2043 120),(R (R u126 Z3225 126) u128 128),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4099,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R u120 Z2051 120),(R u127 Z3255 127)⟩,⟨(R u15 Z315 15),(R u57 Z1242 57),Z2241,Z3594⟩,⟨(R u15 Z530 15),(R u126 Z1533 126),Z2466,Z3808⟩,⟨(R (R Z824 u79 79) u96 96),(R u45 Z1866 45),(R (R Z2779 u56 56) u62 62),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4141,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3337⟩,⟨Z380,(R u82 Z1322 82),Z2267,Z3642⟩,⟨(R u92 Z594 92),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3989⟩⟩,⟨⟨(R Z190 u66 66),Z1130,(R u98 Z2160 98),Z3489⟩,⟨(R u1 Z423 1),(R u92 Z1423 92),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3722⟩,⟨(R u45 Z637 45),Z1770,(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨Z940,(R (R Z1982 u47 47) u55 55),(R u126 Z3010 126),Z4018⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1184 32),(R Z2217 u123 123),Z3543⟩,⟨Z497,(R (R Z1471 u31 31) u61 61),(R u126 Z2375 126),Z3763⟩,⟨Z715,(R u34 Z1810 34),(R Z2697 u114 114),Z3920⟩,⟨(R u18 Z974 18),Z2013,(R u126 Z3208 126),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1046,Z2055,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z323,Z1256,Z2252,Z3613⟩,⟨Z542,(R u126 Z1545 126),Z2476,Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R u126 Z2787 126),Z3950⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3385⟩,⟨Z389,(R u92 (R u82 Z1329 82) 92),Z2271,Z3680⟩,⟨Z613,(R u98 Z1739 98),Z2594,Z3861⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R u57 Z2921 57),Z3995⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1153 u31 31) u55 55),Z2170,Z3498⟩,⟨(R u65 Z440 65),(R u92 Z1430 92),(R u45 Z2333 45),Z3733⟩,⟨(R (R Z666 u79 79) u109 109),Z1780,Z2656,Z3900⟩,⟨Z950,Z1986,(R Z3092 u59 59),Z4025⟩⟩,⟨⟨Z287,(R Z1205 u56 56),(R Z2222 u123 123),Z3559⟩,⟨(R Z509 u66 66),(R Z1495 u95 95),(R u127 Z2425 127),Z3774⟩,⟨Z721,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨(R u82 Z1000 82),Z2026,(R u126 Z3212 126),Z4054⟩⟩⟩,⟨⟨⟨⟨Z88,Z4116,Z88,Z88⟩,Z1057,Z2064,Z3321⟩,⟨Z333,(R Z1285 u121 121),Z2256,Z3619⟩,⟨Z554,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z2485 u128 128),Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1903 u97 97) u109 109),(R u120 Z2795 120),Z3956⟩⟩,⟨⟨Z139,(R u82 Z1107 82),(R u34 Z2134 34),Z3456⟩,⟨Z403,(R (R Z1362 u28 28) u31 31),Z2275,Z3686⟩,⟨(R u15 Z621 15),Z1752,(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨Z917,(R u98 Z1948 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4001⟩⟩,⟨⟨(R u1 Z213 1),Z1161,(R (R Z2193 u47 47) u59 59),Z3517⟩,⟨(R u65 Z447 65),(R (R u92 Z1442 92) u96 96),Z2344,Z3739⟩,⟨Z671,(R Z1794 u97 97),(R u120 Z2679 120),Z3906⟩,⟨Z962,Z1993,Z3111,Z4032⟩⟩,⟨⟨(R Z298 u66 66),(R u120 Z1215 120),Z2228,Z3574⟩,⟨Z516,Z1500,Z2449,Z3791⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),Z2745,Z3931⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u120 Z2040 120),(R u126 Z3222 126),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4133,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,(R u45 Z2077 45),Z3328⟩,⟨(R Z347 u79 79),(R u18 Z1297 18),Z2261,Z3635⟩,⟨(R Z563 u79 79),(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),(R u57 Z2499 57),Z3841⟩,⟨(R u18 Z887 18),(R u34 Z1911 34),(R u120 Z2901 120),Z3983⟩⟩,⟨⟨Z184,(R u82 Z1115 82),(R u98 Z2152 98),Z3464⟩,⟨(R u1 Z408 1),(R (R Z1367 u31 31) u59 59),(R u45 Z2294 45),Z3716⟩,⟨(R u45 (R u15 Z631 15) 45),Z1765,Z2630,Z3883⟩,⟨Z934,Z1962,(R u57 Z2969 57),Z4008⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1179 u95 95) u119 119),Z2198,Z3538⟩,⟨Z455,Z1455,(R u126 Z2369 126),Z3756⟩,⟨Z702,Z1799,(R u120 Z2690 120),Z3912⟩,⟨Z967,(R Z2008 u119 119),(R (R Z3118 u123 123) u128 128),Z4039⟩⟩,⟨⟨(R u15 Z308 15),(R Z1229 u96 96),Z2233,Z3579⟩,⟨Z522,(R u32 Z1512 32),(R (R Z2460 u16 16) u47 47),Z3800⟩,⟨Z814,Z1850,(R Z2750 u119 119),Z3938⟩,⟨Z1025,Z2044,(R (R u126 Z3226 126) u128 128),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4103,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,Z2052,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u15 Z317 15),Z1247,Z2242,Z3595⟩,⟨(R u15 Z531 15),Z1534,Z2468,Z3809⟩,⟨(R (R Z826 u79 79) u96 96),(R u45 Z1867 45),(R u126 (R u120 Z2781 120) 126),Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1074,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3339⟩,⟨Z382,(R u82 Z1323 82),Z2268,Z3644⟩,⟨(R u92 Z597 92),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3991⟩⟩,⟨⟨(R Z191 u66 66),Z1132,(R u98 Z2161 98),Z3493⟩,⟨(R u1 Z424 1),(R u92 Z1424 92),Z2329,Z3724⟩,⟨(R u45 Z638 45),Z1777,(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨Z941,(R (R Z1983 u47 47) u55 55),(R (R Z3015 u114 114) u121 121),Z4020⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1187 32),(R Z2219 u123 123),Z3545⟩,⟨Z498,(R (R Z1473 u31 31) u61 61),(R Z2377 u109 109),Z3764⟩,⟨Z718,(R u34 Z1811 34),Z2700,Z3921⟩,⟨(R u18 Z983 18),Z2016,(R u126 Z3209 126),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4109,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,(R u120 Z2056 120),Z3317⟩,⟨Z329,Z1262,Z2253,Z3614⟩,⟨Z546,(R u126 Z1546 126),Z2479,Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,(R u126 Z2788 126),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),(R u34 Z2125 34),Z3395⟩,⟨Z400,(R u82 Z1332 82),Z2272,Z3682⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3864⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R u57 Z2932 57),Z3996⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1154 u31 31) u55 55),Z2174,Z3500⟩,⟨(R u65 Z441 65),(R u92 Z1436 92),(R u45 Z2336 45),Z3735⟩,⟨(R (R Z667 u79 79) u109 109),Z1789,(R Z2670 u56 56),Z3901⟩,⟨Z952,Z1988,(R (R Z3093 u28 28) u59 59),Z4026⟩⟩,⟨⟨Z288,Z1211,Z2223,Z3560⟩,⟨(R Z510 u66 66),(R Z1496 u95 95),(R (R Z2430 u79 79) u109 109),Z3786⟩,⟨Z722,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2029,(R u126 Z3213 126),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1058,(R u45 Z2065 45),Z3323⟩,⟨Z336,(R Z1286 u121 121),Z2257,Z3620⟩,⟨Z558,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z2486 u128 128),Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R u126 Z2799 126),Z3959⟩⟩,⟨⟨Z172,(R u82 Z1109 82),(R u98 Z2145 98),Z3460⟩,⟨Z404,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u45 Z2281 45),Z3688⟩,⟨(R u45 (R u15 Z622 15) 45),Z1754,(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z922,(R u98 Z1950 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4005⟩⟩,⟨⟨(R u65 Z221 65),Z1167,(R (R Z2195 u47 47) u59 59),Z3521⟩,⟨(R u65 Z449 65),(R (R u92 Z1446 92) u96 96),(R Z2355 u62 62),Z3741⟩,⟨(R Z694 u16 16),(R Z1795 u97 97),(R u120 Z2680 120),Z3907⟩,⟨Z963,Z2002,(R u92 Z3112 92),Z4034⟩⟩,⟨⟨Z300,(R u120 Z1218 120),Z2229,Z3575⟩,⟨(R u15 Z517 15),(R u32 Z1501 32),(R Z2456 u47 47),Z3794⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1838 98),(R Z2747 u119 119),Z3932⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2041,(R u126 Z3223 126),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,(R u57 (R u45 Z2083 45) 57),Z3331⟩,⟨(R Z348 u79 79),(R u18 Z1306 18),Z2262,Z3637⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1663 1) 34),Z2511,Z3843⟩,⟨(R u18 Z893 18),(R u34 Z1916 34),(R u120 Z2904 120),Z3984⟩⟩,⟨⟨Z185,(R u82 Z1120 82),(R u98 Z2154 98),Z3465⟩,⟨(R u1 Z417 1),(R u92 Z1369 92),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3718⟩,⟨(R u15 Z632 15),Z1766,(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨Z935,Z1965,(R Z2991 u62 62),Z4013⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1180 u95 95) u119 119),Z2200,Z3539⟩,⟨Z459,Z1464,Z2370,Z3758⟩,⟨Z704,(R u34 Z1800 34),(R u120 Z2691 120),Z3913⟩,⟨Z969,(R Z2009 u119 119),(R u127 (R u126 Z3152 126) 127),Z4041⟩⟩,⟨⟨(R u15 Z309 15),Z1235,Z2235,Z3589⟩,⟨(R u15 Z524 15),(R u32 Z1514 32),Z2462,Z3803⟩,⟨Z816,Z1852,Z2751,Z3941⟩,⟨Z1027,(R u120 Z2045 120),(R (R u126 Z3227 126) u128 128),Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
