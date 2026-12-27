import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2493993 : Store4 := (node (node (node (node (node (lf 90119) (lf 129205167055019) (lf 6510223437) (lf 2056415)) (node (lf 43433863553039) (lf 3691405331) (lf 15101272277) (lf 3219847)) (node (lf 12282159251) (lf 138001260109995) (lf 7181492323) (lf 16644333688)) (node (lf 1466531) (lf 5436416009) (lf 139104127393965) (lf 138553901154406))) (node (node (lf 2617368583) (lf 12685025453) (lf 941365585509941392) (lf 3195173)) (node (lf 1187857) (lf 4094074901) (lf 9150593986187708924056) (lf 138548129792016)) (node (lf 1946378251) (lf 8389107765) (lf 57181517660198) (lf 113261912113206)) (node (lf 30239724199943) (lf 58829174300683) (lf 7785300018) (lf 30239724199943))) (node (node (lf 110511187435657) (lf 97318524510375) (lf 14564368595) (lf 3350935)) (node (lf 3422740499) (lf 30790016876566) (lf 8389369885) (lf 10469269532)) (node (lf 102264984453258) (lf 458800) (lf 8121032745) (lf 138550948364346)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 2039929) (lf 8486285992611741450374))) (node (node (lf 11476885643) (lf 3288670225) (lf 14966907031) (lf 3342681)) (node (lf 117108525670547) (lf 8120639513) (lf 15101321423) (lf 12215148598)) (node (lf 213006) (lf 56630151012359) (lf 1126029664987136202) (lf 15033213024)) (node (lf 15637749897) (lf 114912858300615) (lf 16980599019) (lf 15637749897)))) (node (node (node (lf 9518817198302440800262) (lf 8633913990596238000266) (lf 53331750363153) (lf 3195139)) (node (lf 5301723143) (lf 100617462112403) (lf 16711950553) (lf 10939924496)) (node (lf 48932092846103) (lf 1126003273486450858) (lf 1876069) (lf 102266258800686)) (node (lf 1417379) (lf 14564270279) (lf 7315726385) (lf 1417379))) (node (node (lf 4765048839) (lf 15906349229) (lf 679955) (lf 3326245)) (node (lf 114908697043081) (lf 12148170901) (lf 5570650139) (lf 95667712540696)) (node (lf 3959644179) (lf 103916399665309) (lf 128108608413863) (lf 126456051843126)) (node (lf 88858040197222780681601030) (lf 113813212455051) (lf 8121131093) (lf 88858040197222780681601030))) (node (node (lf 1812062219) (lf 792729753094504590) (lf 14832836821) (lf 3260741)) (node (lf 12013707411) (lf 12282380438) (lf 53332555702301) (lf 10469531676)) (node (lf 414364153013288972) (lf 811075) (lf 136904835670185) (lf 1876035)) (node (lf 3288670247) (lf 15906611405) (lf 66527500640313) (lf 3288670247))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 118761350283414) (lf 3342691)) (node (lf 1237015) (lf 33539064487963) (lf 53332488683600) (lf 1335363)) (node (lf 123705863938193) (lf 15503794375) (lf 1126029114627145898) (lf 136354475212896)) (node (lf 58827831894059) (lf 936862535504150670) (lf 2072701) (lf 58827831894059)))) (node (node (node (lf 1204363) (lf 7315234859) (lf 123709085573325) (lf 3326211)) (node (lf 113809185431691) (lf 837768498751226002) (lf 16711884953) (lf 9664225296)) (node (lf 119307280490633) (lf 1548349) (lf 958565) (lf 11677769774)) (node (lf 1876137) (lf 15638077641) (lf 7248609328) (lf 1876137))) (node (node (lf 11208351879) (lf 26941189349391) (lf 5973385299) (lf 3309863)) (node (lf 7674566190327676371080) (lf 1098981675319574676) (lf 5503533082) (lf 113259898847256)) (node (lf 483355) (lf 139100906021021) (lf 127008761233574) (lf 12482797626)) (node (lf 127005338443943) (lf 1679437) (lf 66528305913909) (lf 127005338443943))) (node (node (lf 5033385995) (lf 96218677297294) (lf 16443416725) (lf 3211591)) (node (lf 14161207443) (lf 3825655849) (lf 139103322218701) (lf 15369207836)) (node (lf 6936696433977169445004) (lf 1745097) (lf 59930565173323) (lf 16912449603)) (node (lf 3288670217) (lf 1695823) (lf 66527433523256) (lf 3288670217))) (node (node (lf 112710479126669) (lf 97318323159184) (lf 66526963769429) (lf 3244397)) (node (lf 3691175955) (lf 32989308665898) (lf 123710025212065) (lf 15033720928)) (node (lf 123156108116112) (lf 15503777927) (lf 7315742765) (lf 15704342629)) (node (lf 90068884478223274941366282) (lf 1712209) (lf 68727262117948) (lf 90068884478223274941366282)))) (node (node (node (lf 1105927) (lf 7315365933) (lf 123709085573265) (lf 3244303)) (node (lf 113811198697611) (lf 7852171315) (lf 136904298930377) (lf 15369109520)) (node (lf 972861642219094152) (lf 8389107771) (lf 2007269) (lf 136351119769646)) (node (lf 1026919682631073954) (lf 5302231115) (lf 7852417075) (lf 1026919682631073954))) (node (node (lf 13356032135) (lf 26391433527334) (lf 7852466261) (lf 3277107)) (node (lf 1204243) (lf 31339772698647) (lf 8389402717) (lf 126454038577176)) (node (lf 102814874558603) (lf 4094107697) (lf 7047274537) (lf 15369453626)) (node (lf 127005875364007) (lf 7315529805) (lf 136905641074869) (lf 127005875364007))) (node (node (lf 13624254603) (lf 3288719377) (lf 14564352151) (lf 3293515)) (node (lf 7748434236364146507923) (lf 3825639449) (lf 139103053652125) (lf 138548935098396)) (node (lf 8117414155484147122316) (lf 1876181) (lf 59380809154602) (lf 126457662455886)) (node (lf 11342766217) (lf 43985767317574) (lf 16712106200) (lf 11342766217))) (node (node (lf 1140973579) (lf 32439150206995) (lf 53332287234073) (lf 3309941)) (node (lf 10268893331) (lf 138001394393267) (lf 1013431976714698912) (lf 15436374118)) (node (lf 417827) (lf 5973286983) (lf 8389500973) (lf 16912449637)) (node (lf 129204361732267) (lf 5436465225) (lf 1139548161054572732) (lf 129204361732267))))) (node (node (node (node (lf 548871) (lf 129204361715851) (lf 53331750395921) (lf 2048222)) (node (lf 3154239499) (lf 3959840787) (lf 16711885013) (lf 83572547584016)) (node (lf 12282159239) (lf 138001260109979) (lf 106993846205060452603936802) (lf 16912449571)) (node (lf 1859747) (lf 7047159881) (lf 1067481769849749676) (lf 136355146301546))) (node (node (lf 4764852231) (lf 11879686285) (lf 1008921229187940496) (lf 3227941)) (node (lf 360314359609671688) (lf 7852236853) (lf 6241804363) (lf 85772107743256)) (node (lf 3959660571) (lf 8389107757) (lf 57181517430822) (lf 123157516910646)) (node (lf 56628540203047) (lf 7181262859) (lf 6577340466) (lf 56628540203047))) (node (node (lf 900812294115631238) (lf 97318524510351) (lf 14832804051) (lf 3178821)) (node (lf 5570224147) (lf 30239925518358) (lf 68725987057749) (lf 95667980976156)) (node (lf 1286173) (lf 581699) (lf 108807751456828358694338600) (lf 13825065027)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 66528306077785) (lf 8486322021408760414342))) (node (node (lf 13624369291) (lf 401449) (lf 122060287918278) (lf 3318163)) (node (lf 117108525703317) (lf 94300641405253634983526424) (lf 1827023) (lf 12482723875)) (node (lf 180238) (lf 12027628456416746422278) (lf 1126029664987136170) (lf 15369764960)) (node (lf 1400875) (lf 114912858300559) (lf 16980598971) (lf 1400875)))) (node (node (node (lf 1138823) (lf 1417261) (lf 5436416017) (lf 3227907)) (node (lf 5301985295) (lf 102816485367955) (lf 15101272217) (lf 95667175669776)) (node (lf 396347555212083220) (lf 1126003273486450842) (lf 827491) (lf 11677491246)) (node (lf 1482915) (lf 15638012103) (lf 7315529777) (lf 1482915))) (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 14295916691) (lf 3162407)) (node (lf 114910844559501) (lf 16443154611) (lf 6174687306) (lf 100065759117336)) (node (lf 221203) (lf 139100906021045) (lf 127558852821190) (lf 128655075131446)) (node (lf 88859811084653856798556166) (lf 129206509461643) (lf 8121131061) (lf 88859811084653856798556166))) (node (node (lf 2885804043) (lf 96768768688294) (lf 16443449557) (lf 3293509)) (node (lf 14161191059) (lf 12282282134) (lf 68725987057693) (lf 113260167282716)) (node (lf 121506840682651) (lf 696387) (lf 1049465172316979368) (lf 15435874371)) (node (lf 3825541159) (lf 14832738445) (lf 66528238960728) (lf 3825541159))) (node (node (lf 95118293049483) (lf 97318457409704) (lf 122060287819926) (lf 3309929)) (node (lf 1677910035) (lf 33539064422427) (lf 6510313560) (lf 13825064995)) (node (lf 123705863905425) (lf 15503843527) (lf 1941613) (lf 138553498501216)) (node (lf 58827026554891) (lf 999913480378728590) (lf 68726792364093) (lf 58827026554891)))) (node (node (node (lf 1335435) (lf 4094042157) (lf 114912858316945) (lf 3350935)) (node (lf 96216999387271) (lf 1482805) (lf 136904298930389) (lf 113259361976336)) (node (lf 720660063086346376) (lf 4094124085) (lf 1876195) (lf 15369355310)) (node (lf 1482925) (lf 15638143177) (lf 7248412720) (lf 1482925))) (node (node (lf 13355835527) (lf 26941189316623) (lf 6241820755) (lf 3162411)) (node (lf 7674638247921714299016) (lf 1499191) (lf 1810525) (lf 123155503644696)) (node (lf 3959644179) (lf 139100905971869) (lf 1908841) (lf 113262180548666)) (node (lf 100616656707719) (lf 5436448843) (lf 112434676557187076642734132) (lf 100616656707719))) (node (node (lf 5033517067) (lf 1450033) (lf 9003002018649834406036) (lf 3342663)) (node (lf 12013756563) (lf 3825655833) (lf 123709890863261) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 1876169) (lf 59930565173291) (lf 123159127523406)) (node (lf 7046832169) (lf 44535523139599) (lf 136905641238745) (lf 7046832169))) (node (node (lf 112711552966797) (lf 1466419) (lf 53332287332377) (lf 3309933)) (node (lf 3691175943) (lf 32989308665882) (lf 123709890961569) (lf 1876003)) (node (lf 123156108083344) (lf 1035941177416278150) (lf 68726792478797) (lf 15705350250)) (node (lf 90068884532266470469812234) (lf 53331750412365) (lf 68726725247036) (lf 90068884532266470469812234)))) (node (node (node (lf 1006706695) (lf 11879686315) (lf 123709085556881) (lf 3162391)) (node (lf 113811198697607) (lf 4094107701) (lf 123709622395033) (lf 126453501706256)) (node (lf 972865490711134344) (lf 68723570860077) (lf 1892455) (lf 138550143057966)) (node (lf 1368103) (lf 7181279307) (lf 6644457523) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 26391433527310) (lf 5973385237) (lf 3309875)) (node (lf 1543675923) (lf 30239992635415) (lf 6510321693) (lf 128653061865496)) (node (lf 85772310036618) (lf 4026990640) (lf 66527500755017) (lf 126456320278586)) (node (lf 127005338427527) (lf 5436448781) (lf 1135043461982748852) (lf 127005338427527))) (node (node (lf 10403045515) (lf 401455) (lf 14967054487) (lf 3342667)) (node (lf 46732801122323) (lf 8120639541) (lf 1008927826794610844) (lf 11677319203)) (node (lf 8117414157133615890572) (lf 125358554317000) (lf 58830449360938) (lf 128656685744206)) (node (lf 15637749927) (lf 43985767317518) (lf 136905574121688) (lf 15637749927))) (node (node (lf 1140973575) (lf 3959857203) (lf 66526963769369) (lf 3342709)) (node (lf 100615582834823) (lf 103916399583387) (lf 1013431976446263456) (lf 15704342563)) (node (lf 811043) (lf 7047028807) (lf 110016824868412175078228012) (lf 16913309820)) (node (lf 102815948431499) (lf 6510223439) (lf 1139548160517701820) (lf 102815948431499))))) (node (node (node (node (lf 548875) (lf 129205167022219) (lf 5436448785) (lf 3162371)) (node (lf 5301723147) (lf 92484965266054652776169490) (lf 14564368537) (lf 85771570872336)) (node (lf 819738705199775878) (lf 138001260044443) (lf 126459139874978) (lf 16912769148)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 1135037413527748780) (lf 138554169589866))) (node (node (lf 2617434119) (lf 15906250925) (lf 1728595) (lf 3260709)) (node (lf 88520417992841) (lf 4279914871868140961812) (lf 6241804315) (lf 10200834072)) (node (lf 237595) (lf 8389107741) (lf 56631426072614) (lf 12214640694)) (node (lf 56628003266567) (lf 99740291179273090748661770) (lf 2007157) (lf 56628003266567))) (node (node (lf 900812294652502150) (lf 97318524477583) (lf 16443416787) (lf 3195205)) (node (lf 10134659219) (lf 100617327796375) (lf 53332555767837) (lf 100066027552796)) (node (lf 51131384569883) (lf 614467) (lf 136904835915977) (lf 15033172035)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 66528306077753) (lf 8486322024707295297670))) (node (node (lf 13624500363) (lf 401425) (lf 999917878626533526) (lf 3162467)) (node (lf 954862087250813074) (lf 1531963) (lf 1843297) (lf 12483584058)) (node (lf 88521223381137) (lf 12027736542807803314182) (lf 1062978719843958954) (lf 126458870415456)) (node (lf 58827026571307) (lf 114912858267791) (lf 16846250171) (lf 58827026571307)))) (node (node (node (lf 1204359) (lf 3288703019) (lf 6510223377) (lf 3260675)) (node (lf 81605370723237347941498886) (lf 102816619585683) (lf 16711885001) (lf 100065222246416)) (node (lf 396347555212083208) (lf 1126003273486385306) (lf 860261) (lf 113261375242286)) (node (lf 1417385) (lf 13490512009) (lf 7047094321) (lf 1417385))) (node (node (lf 13355786375) (lf 1433647) (lf 14228807826) (lf 3211559)) (node (lf 97317584773257) (lf 16443220149) (lf 6174687258) (lf 102264782405656)) (node (lf 3959644171) (lf 103916399599773) (lf 127558852821158) (lf 136351656640566)) (node (lf 88859811120682653817520134) (lf 113263389532298) (lf 8389566549) (lf 88859811120682653817520134))) (node (node (lf 5033287691) (lf 96768768688270) (lf 14564368533) (lf 3342661)) (node (lf 10403111059) (lf 100617260679318) (lf 139103322218709) (lf 123155772080156)) (node (lf 86322065875085) (lf 11953940565911115726914) (lf 1117020815994978472) (lf 15704342595)) (node (lf 7046766631) (lf 15906480269) (lf 66528238960696) (lf 7046766631))) (node (node (lf 112710479093899) (lf 97318457409680) (lf 122059885166742) (lf 3342697)) (node (lf 1677910023) (lf 32439015923739) (lf 6510313552) (lf 13825761358)) (node (lf 88521156264080) (lf 13893165191) (lf 8389501035) (lf 15435874405)) (node (lf 58827831861259) (lf 999913480378695822) (lf 68727262249052) (lf 58827831861259)))) (node (node (node (lf 1335443) (lf 3288702989) (lf 123709085573321) (lf 3162383)) (node (lf 113809185431687) (lf 3825639475) (lf 123709622493337) (lf 123154966773776)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 1908965) (lf 126455514972206)) (node (lf 1876141) (lf 15638012041) (lf 6979977264) (lf 1876141))) (node (node (lf 11208417415) (lf 25841409253391) (lf 7852433491) (lf 3244331)) (node (lf 7674638256168252850316) (lf 31339772796967) (lf 6510321749) (lf 10201374744)) (node (lf 3959644171) (lf 139100905906333) (lf 8121032807) (lf 123157785346106)) (node (lf 127005875314855) (lf 6241755211) (lf 139104933028053) (lf 127005875314855))) (node (node (lf 10403029131) (lf 3288719405) (lf 14967054547) (lf 3162443)) (node (lf 14161240211) (lf 8120639543) (lf 139103322218653) (lf 128653330300956)) (node (lf 8117414157133615939732) (lf 1745101) (lf 59380809351242) (lf 13825253454)) (node (lf 7046897705) (lf 44535523106831) (lf 136905574121688) (lf 7046897705))) (node (node (lf 918828891648401546) (lf 32439284441139) (lf 66526426865689) (lf 3285391)) (node (lf 10256632912558071889926) (lf 32989308600346) (lf 1013431976714764496) (lf 1876131)) (node (lf 319523) (lf 1646665) (lf 68726792478765) (lf 16643981413)) (node (lf 102816082665643) (lf 5436465229) (lf 1139548161054703836) (lf 102816082665643)))) (node (node (node (lf 1543577607) (lf 12684992683) (lf 123709085524113) (lf 3211543)) (node (lf 783705509597364358) (lf 3825639445) (lf 136904298930329) (lf 128652524994576)) (node (lf 1269787) (lf 68723570860061) (lf 57731273482311) (lf 102266795671606)) (node (lf 56628003282983) (lf 7181295691) (lf 7785431122) (lf 56628003282983))) (node (node (lf 84122371432583) (lf 26391433494542) (lf 7852499029) (lf 3211577)) (node (lf 1812111379) (lf 30790016974886) (lf 8389369941) (lf 136349643374616)) (node (lf 102265051635858) (lf 491576) (lf 66527500754985) (lf 128655343566906)) (node (lf 127005875298439) (lf 7315628109) (lf 1117027413064843444) (lf 127005875298439))) (node (node (lf 11476787339) (lf 3288719377) (lf 14564253847) (lf 3342673)) (node (lf 86321931657363) (lf 3825541145) (lf 1135028616360984732) (lf 11678277678)) (node (lf 1812127759) (lf 1630279) (lf 129207851638955) (lf 136353267253326)) (node (lf 11879653513) (lf 43985767284750) (lf 16712007896) (lf 11879653513))) (node (node (lf 3154255887) (lf 32439284424723) (lf 66526426767385) (lf 3252619)) (node (lf 10268893319) (lf 138001394393259) (lf 1013430876934635680) (lf 15704809578)) (node (lf 1368227) (lf 5973352521) (lf 139104127639757) (lf 128658296356966)) (node (lf 129205167038635) (lf 53331750412305) (lf 9335178535360133824700) (lf 129205167038635))))) (node (node (node (node (lf 548883) (lf 8633859947400709554314) (lf 6510223433) (lf 3187075)) (node (lf 3154239495) (lf 102816619602099) (lf 15101272265) (lf 9663963152)) (node (lf 1253401) (lf 846779546229620890) (lf 128658163130530) (lf 100067235512366)) (node (lf 1384611) (lf 14027399367) (lf 7315726417) (lf 138555109113976))) (node (node (lf 4764917767) (lf 12684992653) (lf 696403) (lf 3309861)) (node (lf 114909770817679) (lf 12685058227) (lf 6241738779) (lf 10939990040)) (node (lf 3959660571) (lf 95509714816837451367415836) (lf 128108608643271) (lf 15369420854)) (node (lf 56628540137479) (lf 129206509478091) (lf 8389599349) (lf 56628540137479))) (node (node (lf 1138699) (lf 96218744414351) (lf 14295916693) (lf 3227973)) (node (lf 10403094675) (lf 12282380454) (lf 68725987057741) (lf 102265050841116)) (node (lf 414364153013288980) (lf 680003) (lf 136904835915945) (lf 827459)) (node (lf 1384489) (lf 15906513101) (lf 66528305946681) (lf 1384489))) (node (node (lf 7453250302387237781643) (lf 97318524526737) (lf 122060287918230) (lf 3309923)) (node (lf 954862087519248530) (lf 33539064487979) (lf 53332555800657) (lf 548899)) (node (lf 123705863938201) (lf 13893181639) (lf 1126029664986939562) (lf 128657893703776)) (node (lf 58827831877675) (lf 999913480378728646) (lf 138555311341754) (lf 58827831877675)))) (node (node (node (lf 1335431) (lf 4094009387) (lf 101553310987325458780586000) (lf 3293443)) (node (lf 96216999387275) (lf 819754100241744018) (lf 14564270233) (lf 102264245534736)) (node (lf 119307817394325) (lf 1126002723126591642) (lf 893029) (lf 123156980039726)) (node (lf 1482921) (lf 14564335817) (lf 7248609360) (lf 1482921))) (node (node (lf 10134610055) (lf 26941189349415) (lf 1744981) (lf 3260711)) (node (lf 114910844690577) (lf 16443154581) (lf 6174621722) (lf 10201096216)) (node (lf 221195) (lf 139100906021037) (lf 127558852591782) (lf 138550679928886)) (node (lf 100617059377319) (lf 128656552321162) (lf 8389566517) (lf 100617059377319))) (node (node (lf 2885902347) (lf 96768768655502) (lf 16443482325) (lf 3162439)) (node (lf 12013723795) (lf 3825655861) (lf 123709890928797) (lf 10469810204)) (node (lf 121506572181645) (lf 1679561) (lf 1925227) (lf 16643981379)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 66528238829624) (lf 3825606697))) (node (node (lf 95118293082253) (lf 97318457376912) (lf 1777753) (lf 3178861)) (node (lf 3691192343) (lf 270248416591036442) (lf 6510280784) (lf 15033172003)) (node (lf 123156108116120) (lf 127007486173319) (lf 7315742797) (lf 15436914790)) (node (lf 90067113590792198824411146) (lf 999912930287337614) (lf 68727262249020) (lf 90067113590792198824411146)))) (node (node (node (lf 89070240874630) (lf 7315267629) (lf 114912858284177) (lf 3211535)) (node (lf 113811198713999) (lf 4094074931) (lf 136903762026649) (lf 9664503824)) (node (lf 972865490711134356) (lf 4094124061) (lf 1941733) (lf 128654538260526)) (node (lf 1876149) (lf 1663051) (lf 7852548179) (lf 1876149))) (node (node (lf 13355901063) (lf 216198623455920142) (lf 6241853525) (lf 3309867)) (node (lf 7674638256168252850312) (lf 31339772796951) (lf 6510321741) (lf 15369175064)) (node (lf 102814874558611) (lf 1135011022027194524) (lf 7047274569) (lf 12483076154)) (node (lf 100617059360903) (lf 6241787981) (lf 139104933028021) (lf 100617059360903))) (node (node (lf 11476770955) (lf 3288719401) (lf 14564352199) (lf 3195211)) (node (lf 14161436819) (lf 66524279136281) (lf 139103053717661) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 1876173) (lf 59380809351210) (lf 15369617486)) (node (lf 11879653543) (lf 43435743043599) (lf 16712106216) (lf 11879653543))) (node (node (lf 1171471) (lf 3691421747) (lf 66526963769417) (lf 3277173)) (node (lf 100615582834835) (lf 32438948806682) (lf 1013431976714764448) (lf 15435874339)) (node (lf 352291) (lf 5436416071) (lf 8389501005) (lf 16644874360)) (node (lf 96218878664843) (lf 53331750412361) (lf 1139548161054703804) (lf 96218878664843)))) (node (node (node (lf 1543626759) (lf 15906218155) (lf 1008921229322191048) (lf 3178789)) (node (lf 927820697673220230) (lf 7852204085) (lf 136903761928345) (lf 136349106503696)) (node (lf 1946378259) (lf 4094074909) (lf 57181517660230) (lf 12214362166)) (node (lf 56628540153895) (lf 5302214667) (lf 7785431090) (lf 56628540153895))) (node (node (lf 92919001391241) (lf 25841342136334) (lf 6241820693) (lf 3277117)) (node (lf 1812127763) (lf 30790016974870) (lf 8389369933) (lf 138548666662936)) (node (lf 102265051635850) (lf 491568) (lf 8121032777) (lf 136351925076026)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 1135041811574325428) (lf 6715398561535624495238))) (node (node (lf 13624270987) (lf 401453) (lf 14161600663) (lf 3211609)) (node (lf 99516339626131) (lf 8120639529) (lf 1843423) (lf 12214255651)) (node (lf 213014) (lf 56630151028807) (lf 138004481532075) (lf 138552290541646)) (node (lf 15637815465) (lf 43435675926542) (lf 136905574121688) (lf 15637815465))) (node (node (lf 5301739535) (lf 3959873587) (lf 12691900403601361141784) (lf 3187075)) (node (lf 12282175639) (lf 102816351084699) (lf 1859683) (lf 16643981347)) (node (lf 1400995) (lf 7047094345) (lf 139104127639725) (lf 136354877866086)) (node (lf 102816082649227) (lf 5436465169) (lf 1139544861982818492) (lf 102816082649227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a2a3c4c50f0af5 0xf623c5c26504b6 0x1da43ae878d87f6 0xd0c1a4851e8f1f) (w 0x5d40bd85208f23 0x1e561c7835a8f27 0x8ea3cbc78b0b29 0x14d43b4479980fa)) (q (w 0x11ec35c479b8eca 0x57a3cfc5350f3b 0x1e8e39f87a18262 0x25c3d2c41307d5) (w 0x1dfc3ce87648f4f 0x1ea608e830a8f3b 0x1cd23d5c2650681 0x123c1ad47ad8262))) (q (q (w 0x1ebe29a85ca891f 0x1a6a3d8c1310e75 0x76c2a647b3881a 0x1ede01783ec8f6b) (w 0xfb43cac3bf0f29 0x104c20b835a8f73 0x19c633e86708f77 0x191a3dec57b0c46)) (q (w 0x15ee1a6857b0ce2 0x8e2338c20104a1 0x78c18647bf8346 0xb2a3e1c11d0f83) (w 0x1f1e07d87c5836e 0xb223e4c25b0681 0x4c40b047cb81d2 0x1ee63dc83ee8f9b)))) (q (q (q (w 0x8ea3cbc5350f2d 0x17242ca47cf83d2 0x1f4e1a084ef0fa3 0xaf23eac41907d9) (w 0xe3c23547d785aa 0xda40e047d9870e 0x17c2b347db8072 0xc443d447dd849a)) (q (w 0x1f7e07781628f53 0x14b23cac4410f29 0x12442ee47e18372 0x1f9624e85dc8fc7) (w 0x5a3f3c705002d 0x1b9400b46f18de2 0xd34309864c8dcb 0x10541ad47e98c52))) (q (q (w 0x13dc27d84d1099a 0x1fb61b583e68fd7 0xd6c268841109f1 0x13843f5849b092a) (w 0x1344266835a8fd7 0x123e242848e8fdf 0x4f609f80110279 0x5a09fc41106b5)) (q (w 0x17d237ac35b0dea 0x17d23f8c5170a32 0x1fce1ad85bd078e 0xb32370c6e1002d) (w 0x12442ec47f58372 0x1c8c16a87688fef 0x18f434086208ff3 0x1fac397463d830a))))) (q (q (q (q (w 0xd323f5c7270e42 0x14642fb47fb8c86 0x1c140cc47fd8a2e 0x184c31447058ef6) (w 0xa743268613830a 0x16c128429d869a 0x1ffe2f186028c53 0x200618580610611)) (q (w 0x200e0be81810599 0x612402c2010495 0x9fc17947bd8f7a 0x20262708602900f) (w 0x1492405c36707d9 0x17c04e480d8b36 0x94204ec3ed07ce 0xc5c36c480f8372))) (q (q (w 0xc9419f48118632 0x1cec18b86d29027 0x205e0ff8250902b 0x206636183250e35) (w 0x206e36a83250f09 0xb8a40ec5350a45 0xc32171c7750c7a 0x18a630081ff0c52)) (q (w 0x5a31ec6dd002d 0x1bb400b46dd9006 0x200e28087668ddb 0x1b32073c2a901cd) (w 0x7fc126481f824a 0x119a411c0991043 0x209e24288258856 0x175a0e0c17d0381)))) (q (q (q (w 0xb22414c5150a32 0x1daa415c0f7051a 0x159a416c6cd0982 0x1612417c21d0452) (w 0x108a418c517078e 0xd02211c35106aa 0xefc1d7483384b2 0xfb241ac3ed07de)) (q (w 0x169c2f8483786da 0x20ee1f883ec9073 0x187c41ec67f0c09 0x7ac41fc1850012) (w 0x16a42e7484183ca 0x2116188830a9087 0x22423c2d50f05 0xfb2302c6070c0a))) (q (q (w 0x14042ad4607806e 0x212e13f82be9093 0x1af2426c3110679 0x1c62427c2d305aa) (w 0x1c1a428c73f03d2 0xc443e0485385aa 0x215613f82f68f83 0x141242bc1a30a49)) (q (w 0x15a2282c1830a26 0x15a242cc06100c6 0xd0242dc05d00be 0x78c128485d85aa) (w 0x169418885f890bf 0x218e13f85a290c3 0x17e2432c44b0b79 0x17d2433c4b30b4a)))))) (q (q (q (q (q (w 0x932434c5fb055a 0x932435c21d0442 0xaac2de486d83ae 0x21c622785fa90df) (w 0x1d7a32ac67f0ca9 0x15b42f948738b4e 0x21de13982c890eb 0x119c1b3848106b5)) (q (w 0xe241b9487988da 0x11aa43dc46d08ce 0x21fe243887d86ce 0x110c27a83e108d5) (w 0x21fc43c835b0882 0x22062b6859290ff 0x11b2441c36b07dd 0xd6a442c0350072))) (q (q (w 0x64c13848878892 0x1e563ca846a9113 0xd6a445c44b06b5 0x11b2446c481090e) (w 0x12641ad488f86da 0x224e13982cc9123 0x9b6137818d04d9 0x10b2137c5330bb9)) (q (w 0x105409f48958886 0x225e2f28560827f 0x190a353c6a7002d 0x190e1a68009107a) (w 0x9d613a827d107d 0x10b20c3c187002d 0x1104216427d81aa 0x2266236846b107b)))) (q (q (q (w 0xf1427b489b8066 0x1fa40c2489d89f6 0x13e41c784f68fd3 0x228620684ee913f) (w 0x1c1c451c07d0d19 0x229e2fc871a914b 0xf161e283cb0165 0x12aa1e5c5a70b9d)) (q (w 0xe7c32148a98972 0x122423343998732 0x22b6192833c9157 0x13d427b81690841) (w 0x168a457c35506a2 0x114a176c55b05da 0x1552458c45f08ba 0xe3402248b38ada))) (q (q (w 0x4c4257402d805a 0x126c24a835a916b 0x22462498890916f 0xe7445cc125095d) (w 0xaac15683089177 0x22fe03f8160917b 0x11b2460c12302bd 0x12ba461c4e306d6)) (q (w 0x21b412848c58972 0x18c02d83ea90db 0x23260458160918f 0xe9430886410cb5) (w 0xb842e848cb8012 0x15f42b048cd8d52 0x163a468c3a7119f 0x1c22469c537080e))))) (q (q (q (q (w 0xfec2c748d58616 0x236625d84ea91af 0x13ba46dc06900cd 0x132c27548dd87ee) (w 0x238619886c291bf 0x238e25c84bb0e36 0x13aa453c4b9114e 0x12cc45348e58972)) (q (w 0x1936326834c914f 0x147a473c1170d51 0x3fc35448e98a6a 0x23b61f884ec91d7) (w 0x119a477c3f10b1d 0xbca01bc463006e 0xdcc23148f1863a 0x12242ec48f3806e))) (q (q (w 0x23de24484f491eb 0x23e61e483c709e9 0x1aa247dc4450bb1 0x1e2c17088fd82d6) (w 0xb2247fc5910ba2 0x151c2ee490181a2 0x191e323834c9207 0x1ed629587b50a61)) (q (w 0x24160f183970acd 0x11a2483c13105ed 0x12e4276490986ba 0x24360ed854a9217) (w 0xffc27e81690d15 0x3fc250490f87e2 0xd32488c46308da 0xb8419e464b8c96)))) (q (q (q (w 0x245610b857a9227 0x4c409288e10e11 0x245e474871491c3 0x1c5248cc07502b1) (w 0xb84475491b8f5e 0x17d438d485390a6 0x118a475c4b30972 0xd741ee491d86d6)) (q (w 0x247e0b180e908d6 0x247a490c2d30681 0x1fc345491f80fe 0xfc420c87969247) (w 0x39e06480e6924b 0x6fa148c1810521 0x5f40e241bf82fa 0x16f628c85bc838b))) (q (q (w 0x141a2dfc5190b7d 0x60414745078306 0x8260bf8208851f 0x70a103c17f040d) (w 0x14642dd41c382fa 0x160e28b85828b77 0x15322a5c5150a95 0x145c2c2454d8a2a)) (q (w 0x1fb627187ec8b0b 0x21ba432c51910c9 0x137c47b486f8a32 0x7c60bb81f091ef) (w 0xd923edc17d0fb5 0xd141d243658686 0x7ce0bb81f2874b 0x16ca2a1c50d0a85))))))) (q (q (q (q (q (q (w 0x5e414245b38a22 0x6a60ba81a8850b 0x6b20f7c17703dd 0x5d40d541ad82ea) (w 0xd8e1a183628357 0x209a281c17b0a05 0x138c447482781f2 0xb8e37f82e2911f)) (q (w 0x232a457c4cf115d 0x5dc42048cb868a 0xe661a283989083 0x223f9c7f10fe5) (w 0x1844004460f8c1e 0x182630480088c23 0x22305c60b0011 0x187c0c240098c1a))) (q (q (w 0x187e31081848c1b 0x612310c6230309 0x189c0c246238c4a 0x1896322834c830b) (w 0x19921a6c6490699 0x19fc32746278cfe 0x185633f86148c8b 0x18aa30dc67f0c35)) (q (w 0x19fc319462b8cfe 0x192634086568c67 0x187a304c6810c11 0x1a04312461f8d02) (w 0x182e33e860a8c4b 0x191a310c67d0c41 0x19d431746478cfa 0x2633a80088c5f)))) (q (q (q (w 0xd32311c6750c45 0x198c32c434d8cea 0x183e331860e8c9f 0x1842325c6630c95) (w 0x5f400b46118c82 0x62e0c5801682fb 0x5a0c1c183002d 0x60400b417f82fe)) (q (w 0x6260c480168303 0x5a320c6e9002d 0x1c0400b46578df2 0x198e37e80168cb3) (w 0x66200bc689002d 0x4c0cc400f801e 0x5600a81988027 0x66628583490a05))) (q (q (w 0x21ba281c5130a0d 0x137c43c4507888a 0x19d6270887e8ccb 0x19f61f8841b0f2d) (w 0x19fe237848b1199 0x23c2340c35d07cd 0xce42e64689824e 0x1be62c885ef0dd3)) (q (w 0x1bf6009800f0301 0xc64380c78b067d 0x21be18b833c8f2f 0xd0243cc37d0fd1) (w 0x66c165487f85c2 0xf9c02f83ae919b 0x22cc38b48f187da 0x10643c58592924f))))) (q (q (q (q (w 0xc8c309492987e2 0x1e2c40c833e9257 0x24be26088ba925b 0x243c36149318d86) (w 0x106c0b484f89267 0x74c309493589a6 0x24e6129833e926f 0x4c00a800f0c79)) (q (w 0x1fc1ff83da9277 0x24fe03b8160927b 0x18f24a0c11d0961 0x11b24a1c1010206) (w 0x20642f8494586e2 0x1c6c2d384cf0966 0x251e389835b099a 0xf624a4c4290731))) (q (q (w 0x251c38c494b86ba 0x113c22485d8928f 0x251e4a3871306b6 0x12b24a6c56d0bd9) (w 0xc742f886890b32 0x1a26384831d824e 0x17c24a7c5990be1 0x25462d384c1064a)) (q (w 0x119c4a9c0e902bd 0x255e19885f892ab 0x239a4acc4df0c05 0x13da429c85305c2) (w 0x49436148e789be 0x2576018817c92b7 0xf2a3e5c2730f95 0x16942ce495f85c2)))) (q (q (q (w 0x258e092816092c3 0x1b0a4b2c05f0c79 0x248c0b1496792a2 0x57c09286c302d2) (w 0x180423380e90e1a 0x247449287149247 0x180427a84f71246 0x1c6c45789669247)) (q (w 0x12c2492c6010bc2 0x1c5c1ce88af12b6 0x10943868601124a 0x251c38c89591246) (w 0xcfa492c71306b6 0x1c6c384895b8632 0x1c6a4b3c5e10bca 0x24a42b5856d0bfe))) (q (q (w 0x259c38b87010622 0x180427a84190f16 0xd6c4918445124a 0x25644a387190e26) (w 0x248e389835b0902 0x24962bc85770fd1 0x163a4b3c5a50bb1 0x16d42ec49698ada)) (q (w 0x1c34457893092d7 0x248c389835b0926 0x25b608e815e9263 0x1a224b7c42508cd) (w 0x1b0c38b84c10bca 0x124c30088af1262 0x248c4ac871306b6 0x24c64b5871a8d13)))))) (q (q (q (q (q (w 0x1c4c1ad84930d12 0x15b449446899246 0x1e5c38485e50e2e 0x13d434489310832) (w 0x124c4a389590c02 0x1a26491871306b6 0x24a634484df1139 0x180a480c0d71201)) (q (w 0x21fc35444f189e2 0x1fca498c1670f16 0x1b0c4a8871b10d2 0xd5420d83c71262) (w 0x16f23f9c7190d12 0x137c27a4947855a 0x24a427887f312e3 0x1fce0b4893089e3))) (q (q (w 0x1c024a8c9510d86 0x106c49886c3062e 0x13442f184f50e12 0x13c430089510e36) (w 0x13c638c86891252 0x56c0ab80c701c9 0x24a61ce84aa8e03 0x11bc245895f0d51)) (q (w 0x17ea4a8c7191263 0x13e24a3c5f5128e 0x1a2426883c709be 0x1ed433e871492bf) (w 0xfc41ce83d906ba 0x178427c87170a06 0x1c4c4af89470c02 0x1a24268871906aa)))) (q (q (q (w 0x13c438689510e36 0x24ee389893a8cfb 0x238e25988e30bf5 0x1e344afc02306c9) (w 0xbd24b9c3fb07b6 0x6143848311041a 0x16942d588a70bf2 0x229e25986db0e22)) (q (w 0x66445384a30b39 0x199c4b9839d094e 0x14fc312864b0ca2 0x163c2c985350a82) (w 0x12d425b870b0e22 0xfec27448a787f6 0xc44429833c92eb 0x23ac4a385fb08a2))) (q (q (w 0x229a429c4b30e32 0x214e38c88530ad6 0x12401186110ca5 0x1e341ed89730852) (w 0x25de1fd84ab095e 0x135e26b84d906b5 0x1c344bcc3fb09d9 0x163a4bdc70d10a6)) (q (w 0x15544b9878d0a3a 0x1c6c4bd870e8a3b 0xfec23784e892f7 0x229c387497d8e1e) (w 0x251a453c70d0e32 0x229c2b588eb0896 0x1c344be84b30e1e 0x13ac38748a78e36))))) (q (q (q (q (w 0x229c4bd48eb88de 0xbb617684b0914f 0xbb421384290c85 0x163c2ad856f03da) (w 0x1c5429a850106be 0xf6c1ae80230f6a 0x1c4438983fb0f1a 0xe7438c86db0e16)) (q (w 0xf64328895e92f7 0x11dc273862507b6 0x25fe09884b092fb 0x1c224c0c2e10b9d) (w 0x178c38b850312f6 0x1c3c38d88a70bc2 0x169c2f648a78e1a 0x16540e785cc92f7))) (q (q (w 0x14d40cc49838a82 0xa5c14d859f0b9a 0x192c3338983030a 0x17b42f885790aee) (w 0x169c4ba847708e2 0x12e42d3894d07f6 0x173c251897c9307 0x6642d582db0b3a)) (q (w 0x97c3258667030a 0x164c29a85410a7e 0x12d425b83fb0b1e 0x13941e888a6930b) (w 0x1c2c36d87191306 0x1e2c3e948a78e22 0x11ec36186a902ca 0x261e27684ef0976)))) (q (q (q (w 0x214a4c4c42508c5 0x260c38d87170bc2 0x261c388870b0db6 0x11bc4bc871907f6) (w 0x184421482ec90a7 0x14042ad804b03de 0xf6c4be857106c2 0x214c1ce851d0f1a)) (q (w 0x1894328864d0db6 0x1c4425b86470c6a 0x261c45383750e16 0x25e425a871907f6) (w 0x251c2b5898490a7 0xfec4c388a706a2 0x1c5c2f089790966 0x1b6c38c89830e36))) (q (q (w 0x6124bec7110e16 0x16542d589838392 0x14d428087af0a42 0xfec28e89730ae2) (w 0x1944429897d073a 0x12dc25a86250c96 0x261c453837512f2 0x1b6c385871107f6)) (q (w 0x344216451d8e32 0x167a429c46b08c6 0x179430148a789fe 0x25f607f81be92e7) (w 0x14aa4c2c07f0f99 0x257c1ec498786d2 0x3fc235495f87b6 0x263615b82849317)))))))) (q (q (q (q (q (q (q (w 0x2512453c273114d 0xef448a49458206 0x14d448ac58f0b2a 0xef41da8554931f) (w 0x19b6309866c9323 0x14b24c9c5a71299 0x11aa4cac5310716 0xa9c147499786e2)) (q (w 0x266e187830d1333 0x267610281390619 0x267e07e80f90c79 0x14aa4d0c39d12fd) (w 0x171c2f849a386ba 0x23f440c8912934b 0x97c0c248fd925a 0x269e0fe8584925b))) (q (q (w 0x225a47ec7f311f9 0x13da4d3c569134e 0x1c3c26f893111fa 0x26a638c871b0a3a) (w 0x26ae1a8838710a5 0xda61a8836910a5 0x248c4d6c9ab09f5 0x23f42f8881909a6)) (q (w 0x169c4d484b31262 0x1c3c26f871b0e32 0x3a44b748198a3a 0x248e21285a091fb) (w 0x6642ce493184e6 0x19f644f867c9353 0x19f43f784871359 0x1c3c40c83d10e26)))) (q (q (q (w 0x16ac496467d8a3a 0x210c2e783410c96 0x23fc17085410a7e 0x210e36d870b0e22) (w 0xb8433f85890681 0x122c354846f1086 0x1c3c34483b109e2 0x13c633e87190a3a)) (q (w 0x13c424389ab09e9 0x22ea278c51d0e1e 0x3b41cc467f8966 0x12bc0af84270852) (w 0x5ac3548125095a 0x1652421c6db0e22 0x1a2c47fc3ff04ca 0xda438a85351086))) (q (q (w 0x135427983750d86 0x19f427884b30fde 0x147438788190e26 0x147438784df0e32) (w 0x173c430833c89e3 0x19f6309867a8a3b 0x2066310863503e1 0x6fa421c2830b41)) (q (w 0x24b6296852b0072 0xd6a4d6c46f0bb1 0x261a4d7c48d0906 0x40c4cb49878a8a) (w 0x127c24b835a932f 0x127e23784ea892f 0x17624d8c5450bb9 0xfec27749b38b7e))))) (q (q (q (q (w 0xcf24dbc46f136b 0x14a416549b98632 0x26ee07f85dd08d6 0x17ea4dec5b70bad) (w 0x17e24dfc57f065e 0xa3a4e0c5b70656 0xc244e1c30d01a6 0x271e03b80b2938b)) (q (w 0xc94409858b0be5 0x183431981ee9393 0x273603f81629397 0xb324e7c3fb1215) (w 0x11a2166c101051a 0x176416584450a52 0x11a24e8c0ff0bba 0xa1c18549d3884a))) (q (q (w 0x273c38d49d58652 0x240c49d49d78e1e 0x15fc19a85fa93b3 0x16dc4ec49db8bc2) (w 0x12ec36189db0bb2 0x178430149d98966 0x275c4ec897893bb 0x163a4ecc4f10e1e)) (q (w 0xbd24efc56b04de 0xe7c253863303e2 0xd7c3c4878d0cde 0x177429989150b1e) (w 0x1c2c388833f04be 0xc441fd84b5096e 0x277c47185fb0e12 0x1c3c2a784b307f6)))) (q (q (q (w 0x275c2f084f10bd2 0x1c3c4bc89d90e2a 0xd441aa86888cdf 0x243c4e486c2922b) (w 0x243e2b583c90b1e 0x1a2c44b89850e11 0x13d420d83c7077e 0xf0447b49c98966)) (q (w 0x24d43cb49d7877e 0x225c384831d0d86 0x27244eb8533121e 0x17741c586890a4e) (w 0x1c6c26f891510a6 0x16fa293c66f09e2 0x23d43cbc54b031e 0x1774429838b0a4e))) (q (q (w 0x19bc48a84f109be 0x243e2db85d88a4f 0x106c34584df123d 0x1a243f788f707e2) (w 0x214c29387130716 0x13c4337891509be 0x19be2ee84f08a4f 0xfec4b445278a4e)) (q (w 0x19bc299871712d3 0x2726293870f0e36 0x24ea471c5e311c5 0x214a49dc333066a) (w 0x17ec2ff86010b6a 0x12cc25d86c31276 0xde44bb493b86ba 0x163c2b5893b12ea)))))) (q (q (q (q (q (w 0x146c2a383fb0f1a 0xe7427886db0e16 0x1c5c29989c90e1e 0x10a4308493b8a4e) (w 0x193438482ed03da 0x1c4425b84b511c6 0x15ac2ad86db0e16 0x4c40f742ed8aaa)) (q (w 0x10a4027860f0c6e 0x8441768929095e 0x156c2aa836106be 0x24ec38a85010a3e) (w 0x1c5c1ce86db0e16 0x14cc4e4870f0a4e 0x24ee1f8894a91c7 0x24ca337c8e30cdd))) (q (q (w 0x17b2471c4b30982 0x163c47189290b2e 0x15b4337839d124e 0x177429985270e2e) (w 0x214a2cbc71b09e2 0x249e1ae88e389be 0x137c47b893b10a5 0x149c38b839d09e2)) (q (w 0x1c4c2cb87ef122a 0x177427885450cde 0x161c2aa459789e2 0x140449383d90a3e) (w 0x19bc48a85970e2a 0x149e2938717073a 0x149a2cbc4271291 0x13c4244870f136e)))) (q (q (q (w 0x15ac2fb44f18a4e 0x19be077815e8a4f 0x147a499c36b0a55 0xd7438a893b8a02) (w 0x252e1f387ed1293 0x109448e894908c5 0x252c1cb88a91293 0x25de03b87cc92eb)) (q (w 0x2726278870d07d6 0x27241cb81311189 0x180c462c5e50e12 0x13c438689750e2e) (w 0x4c425649758a66 0xdb43db846a9393 0x25d64ba871a8f6f 0x180c2b688c50e2d))) (q (q (w 0x25d42ea85a50bda 0x25ac1ad48c58e36 0xd9c28285610afa 0x15862f083e70fda) (w 0x252c1cb89490955 0x277438b826f1293 0x231646284f10e1a 0x233a4bac09107dd)) (q (w 0x26ac429835b07c2 0x23b446243e18bc2 0x18f2462c70f11d6 0x16ca467c0950122) (w 0x23ae2ce85a30532 0xfb24ecc5b506b5 0xdac3f687b712ca 0x259607481628f6f))))) (q (q (q (q (w 0xdac3db80d108d5 0x15f44a347b7923a 0x17c24a3c5e106b6 0x1c2438d85a70632) (w 0x1c6430185e50bc2 0xd9c42949df918a 0x233c21149e186a2 0xdac48e88530856)) (q (w 0x11ac4cf86a893c7 0xb224cfc46f08f6 0xd544a1891101ae 0xc41d7863d037e) (w 0x1fb41f6839300be 0x14c40ed88c50f6e 0x277c281893306d6 0x1c3a488c4f10e1a))) (q (q (w 0x244648883f109d2 0x11ac354800b12f9 0x2444237847b133e 0xdac499853103b6) (w 0x140c46287190e1e 0x2446278870d13be 0x1894014865106c5 0x101c20085a90a42)) (q (w 0x1c4448b891b0a6a 0x250e38a84f10e16 0x13c438685351291 0x1c64275846f0e2a) (w 0x8342ab494991da 0x72c0c285710b22 0x16ac2e885210c96 0x14d420384010b52)))) (q (q (q (w 0x1b6c38587111236 0x1c5a4bec7150a02 0x189432849499292 0x277c488894893cb) (w 0x184a462c8c50e1e 0x1482488c25f04c6 0x5820cfc53d033e 0xc40df453d823a)) (q (w 0x221e1e088869293 0x18f44efc3ab07d5 0xe9c3d2463d919e 0x279e1d383e68f4b) (w 0x23124f4c6390509 0x2316278870d09c6 0x23524f5c64b0cf1 0x235608e88e10262))) (q (q (w 0x156a4f6c37f0a3d 0x12e438d49ef83da 0xfb24f8c70f118a 0x1c2427783f112ee) (w 0x27ce278870d0bc6 0x180a4fac83d1185 0x138c1b589f309c6 0x13c438689f10e1e)) (q (w 0x1c1c14688d493e7 0x5843e687df0e12 0x11ac068891c91ab 0x14ba4fbc36b09c6) (w 0x33446149f983ae 0x233c41b49fb81aa 0x55231ec4e30c7a 0x1aa447080dd02ca))))))) (q (q (q (q (q (q (w 0x20de03b88d502c2 0x1c1a467c48312d5 0x123c35482d70596 0x174422988b10336) (w 0x246c29a85a50a46 0x10ac07088cf0e32 0xe9c1ae836706b6 0x18f441b83eb07da)) (q (w 0x27c425987130bc2 0x138c46284bb0d86 0xfc438a84f10e1a 0x1c3c450868b09de) (w 0x1484014851e81c3 0x128c2aa82ed0b0e 0x17a4280897d11d6 0x101c32586790e2a))) (q (q (w 0x12dc25a870b0e22 0x1c6216bc8c50e1e 0xbdc467859b1286 0xd9c02584b106b6) (w 0xfb43088397074e 0x1e8403b801f07d6 0x4dc08e870902c2 0x1c5c31e80e10172)) (q (w 0x101c345864d05ae 0x1c4c27788a107e2 0x27c436d870b0e22 0x12ec36184b5096e) (w 0x1c34271870f118a 0x267a070c9f309e2 0x233c1f787190756 0xdac3db885313c6)))) (q (q (q (w 0xb5e23784e30e1e 0xbb62738477131d 0xd6c1f083a70ac1 0xbb438c88cf13c2) (w 0x153c16b87150a0a 0x17a438587110e26 0x231438784e3096a 0xb5e23784f10e1a)) (q (w 0x214c22285d90f69 0x1c4c1b5891d06d2 0x2552176c46f09c6 0x16942ce8425094a) (w 0x147c38c85330baa 0x1c3427188c5122e 0x1c54280846f09e2 0x14d44c488ea87c3))) (q (q (w 0x19e41b180290a42 0xde43fd864b0c8a 0x1c2c38883e106ba 0x12d425b89f10bd2) (w 0x1c34271870f118a 0x1c54280846f09e2 0xb5c38b850305da 0x27c4278870d01c2)) (q (w 0x14ac1c987b481c3 0xbb6188833e85af 0x23aa1f0c40709dd 0xd542c1445393d6) (w 0x17442c68340894b 0xdac1f6456189de 0x13ec49a888c8c7b 0x1c3448a813f09c2))))) (q (q (q (q (w 0x3840b4871309e2 0x38424489508d17 0x4fc27084f50db7 0x13c438680e1122a) (w 0x13ea387c71b0e26 0x1c3c2698711911a 0x38448a813f09c2 0x1ede38984f10e1a)) (q (w 0x245409f84e11015 0x1a2438984f10e1a 0x10b4232483781c2 0xd9c04e800d005e) (w 0x38448a813f09c2 0x20dc38984f10e1a 0x134c34487b709e6 0x27634580e10e1e))) (q (q (w 0x1c62232c6db0e35 0x1c5c4c9894b04de 0x130418e8709112e 0x141447c86c30e36) (w 0x27426e83c10fda 0x245409f846509ea 0x1c3407084e10e26 0x1224070409d89e2)) (q (w 0xf063f78946863b 0x24541e0848701c1 0xc74070809d0e26 0x1c54280891688cb) (w 0x13841f6863d06ba 0x1c340708915027e 0x58403b871309e2 0x13e43f986c3024a)))) (q (q (q (w 0x245409f84e10fde 0x27438984f10e1a 0xc7618e871901c2 0xc741a7838911e1) (w 0x4fc27084650e2e 0x13c438680e1122a 0xbb42ff431d8e26 0x13d44f087ee88cb)) (q (w 0x1c4c48a813f063a 0x384278870d09c2 0x16dc2fc409d813a 0x13e424c87ee81c3) (w 0x1044448431d89f6 0x13ce22585be89e3 0x49c256463d8bae 0x1a2e3fc85cc8d13))) (q (q (w 0x1b6e01a80d102f9 0x7ca386c36d08d5 0x1b12387c60d0c66 0x12e425d872f0662) (w 0xeec21d829c8e27 0x5240a381cf042a 0xa76245846a842b 0xc3a38ac2e10e59)) (q (w 0x11043dc47178402 0x1c6e447836d08d6 0x1ede29f85411249 0x1fce094812d0c21) (w 0x20de16d83210679 0xc8419e829f0be1 0x95412b860c912f 0x4ac097860e9163)))))) (q (q (q (q (q (w 0x134c267835a918b 0xcf246ac4f5119f 0x612470c31305b2 0x1e9a47cc25504ae) (w 0xa9c18747a7874e 0xc5c19f4915861a 0x5400986e0922f 0x169c2ce491b8e4e)) (q (w 0x246e007891a9287 0x93a4a3c3310619 0x804186494b8126 0x2641f749518bca) (w 0x21b40e1825092ab 0xa9e15385f892fb 0x9424c4c04d1195 0x178c2fd499f8072))) (q (q (w 0x27ae0d8852c93c7 0x15a42b183c30759 0x246e393891a93e3 0x5524f9c935116d) (w 0x56a4fec0df026e 0x70a4ffc157018e 0x2443704a0183b6 0x6c41254a03812a)) (q (w 0xc340698308940b 0x554113807481a7 0x1244359422782a6 0xfb2503c2d30ff2) (w 0x8f2504c36d012a 0x1e5c2ec4a0b8336 0x16942ed47978bba 0x283e155828e941b)))) (q (q (q (w 0x284623186db08d5 0x602509c8b30ed5 0x1e541f64a15819e 0x15d62ba85ee8f2b) (w 0x266a50bc20f107d 0x6e41654a1983fe 0x5fc0be82509437 0x14c40ed81be943b)) (q (w 0x9fc15e41bf8a56 0x281e5038722943f 0x6fa510c36b0a61 0xa4416441bf86d6) (w 0x288e16581c1031e 0x28960d2819d107d 0x1dda513c5330b21 0x14142b24a299052))) (q (q (w 0xd0c4f283628acb 0x1454499876e93cb 0x96c4904a2b8a26 0x28be1d58502945b) (w 0xdac44187951185 0x110422b87b88f2b 0xd24285883e9463 0xe4c1c5846a9467)) (q (w 0xc40198530946b 0x28e62d385cc946f 0x19a51dc4a108cd 0x133c09f4a3d83c6) (w 0x221c27c4a3f89f6 0x290e2c085fa9483 0x702449c19b1125 0x17844044a458a52))))) (q (q (q (q (w 0x2926280859e948f 0x292e2b183c30ad1 0x2936045807d0d25 0x1b32527c08b02c5) (w 0x12e42564a51864a 0x295609186ca94a7 0x164252bc3fb07b5 0xc641784a5984b6)) (q (w 0x7bc307863694b7 0x4c00786e494bb 0x5f41254a5f8e72 0x2986009800f02fe) (w 0x934125805b12b9 0x297e00a8a5e92bb 0x5fa531c28f060d 0x34c4ae4a6583fe))) (q (q (w 0x298600a8a6092bb 0x7d44aec95d0619 0xc3c10e830a94cf 0x29a619789c4843b) (w 0x158a438c8710b79 0x15fe2f081f90afe 0x29ae0fa886b0619 0x11ac1b983510859)) (q (w 0x16ee43885ba94db 0x21c625c84bb0db1 0xa42536c83d14d9 0x140c2964a6f81ae) (w 0x1cd425d86c694e3 0x29d61ce83d894e7 0xf7a53bc39d07b5 0x17944f84a7986ba)))) (q (q (q (w 0x29f650a830e94f7 0xd3c1aa842d1475 0x29fe2d386a09477 0x137627b889d09b9) (w 0x227618380cf14c5 0x160a540c5010e51 0xcac1844a838792 0x29ee1008a7a950b)) (q (w 0x20b2543c2010ad1 0x2a0c2fc482d90e2 0x412544c5f71507 0x29c2545c467006e) (w 0x10741ad4a718bca 0xd4127441b8836 0xb1c546ca15005e 0xe4c4864a8f8596))) (q (q (w 0x1772548c5d70bb2 0x16fc2258351121a 0xedc43c4a939522 0x163c10981cf0536) (w 0x21e62c885ef0bda 0xc2a54ac42d08d1 0xaac15688bd00c2 0x8941254a978c02)) (q (w 0x1741044a99843e 0x14d42c84209849e 0x263254ec25b1537 0xa724c6c2950182) (w 0x1dc126429d89be 0x16dc19585f6953f 0xe742574aa18bc6 0x214c00683729547))))))))) (q (q (q (q (q (q (q (q (w 0xe4c2a64aa5885a 0x2aa62a3852c954f 0x138420c809707d5 0x2ab627183ea9557) (w 0x2abe26b83350bfd 0x1532558c5010a49 0xaac5374ab38722 0xd441aa842094df)) (q (w 0x2ade1ce8784956b 0x23ca55cc2ab058d 0x92a55dc4630716 0x11142164abd80ba) (w 0xb1c0678290957f 0xfc427a4ac18596 0x13342c185fe9587 0x80c3ee4ac586aa))) (q (q (w 0x2af655e824e8fbb 0x2b1e0ef81db049d 0x1c82564c2650b25 0x22c3904acb87f6) (w 0x19340418610959b 0x2b4606a8894959f 0x2702486c5151219 0x138c44149c18bc6)) (q (w 0x2476271891c9107 0x26fa4cec5e51339 0xca44fe49bf8bc2 0x28262718a0893fb) (w 0x26aa37ec0150df9 0x138c4f049ab871e 0x28ce0bd8a3293c3 0x269a44cc6011131)))) (q (q (q (w 0x138c3ca49a78bca 0x29760bb8a5c8f2b 0x2aba548c8291521 0x120c4e84aaf832a) (w 0x2496287892493a3 0x28923dbc50d0f6d 0x12344f04a2582ea 0x28660088a1895a7)) (q (w 0x1c6a22ac4551461 0x87c2c1471b89c6 0x182c30c808c8b07 0x297e39c8a5e9463) (w 0x1fa2384c8c90e11 0x14042904ad58432 0x2b662b787e895af 0x280601c85291401))) (q (q (w 0x2a4256dc42510f5 0x26542a64add8372 0x14d43c3454d8a5a 0x108427a49958f02) (w 0x10861a883550886 0x150a56fc62d0351 0xffc3a9466d8cda 0xaac1644ae18d2a)) (q (w 0x292c2c24ae38bae 0x14d43c14a4b8ac6 0x5450e4ae58efa 0x4c00a865895cf) (w 0x156a574c777001e 0x3409d4aeb873a 0xe561ca804495db 0x2ca577c5e30bf1))))) (q (q (q (q (w 0x18f42ee4af1812e 0x2bce07f82c88c7b 0x223257ac21f0611 0x169c3bd4af789a6) (w 0x169c3f34af98eee 0x3c00980150cb2 0xa1c37e4af995f2 0x2bf600a817c95f7)) (q (w 0x272a57fc4c10dad 0x188c31f4b01841e 0xc34031813a8c7f 0x14044744b0381a6) (w 0x2c1e2278796960b 0x2572584c5350b99 0x1842585c5e50402 0x184208fc121023e))) (q (q (w 0x1034276412181da 0xc341968afa961b 0xa1c1834b0f861e 0x2bec1644b118652) (w 0x2c5601a81b31627 0x17da58bc9110c99 0x17942b14b198bc6 0x16ee2dd8b189637)) (q (w 0x2c6258ec3110611 0x16f2541c5e31506 0x2a0c2f185bb094a 0xe441c785dc894b) (w 0x16ee14385be871f 0x2af2588c1391621 0x3341644b1f8442 0x19c2590c28d060e)))) (q (q (q (w 0x8942b14b2390b6 0x187c56f4b259496 0x2ca608082c8964f 0x1292595c1b9058d) (w 0x111401b44a5850e 0xc2a279c4f30b7e 0x1a9a2dfc5e30656 0x3c35b8013002a)) (q (w 0x6bc1654b2d8d6e 0x2cc60fa80d2965f 0x2cce00a800f02fd 0x54009800f0dd9) (w 0x68c3904b358eae 0xa241634b378eb2 0x125e24b85de9673 0x1caa59dc39d0ea5))) (q (q (w 0x1bc259ec71d03d2 0x2cfe0098015001e 0x56c0aa805500e9 0x2d0e098866e9683) (w 0x4c45a2c1250d8d 0x1cac53b8720968f 0x2d2e00980169693 0x195a59fc763167d)) (q (w 0x1dbc0098015001e 0x2d3e0d1823c969b 0x68c3bf4b5180fa 0x96419f4b538e5a) (w 0x2d5e04583de96ab 0x8f411c804b142d 0x1e263c4859096b3 0xcf25adc25b067d)))))) (q (q (q (q (q (w 0x3f40bf4b5d85a6 0x22c3a94b5f81f2 0x2d8e07487a096c3 0x58a5b2c0830c1d) (w 0x16944d64b6780fa 0x146428a85d4935b 0x1cac0d1877c96d3 0x9aa5b5c23d0f9e)) (q (w 0x2db605a80b103ba 0x24aa5b7c4b302ad 0x169c3d7492b8642 0x11c423b864a96e3) (w 0x131c261864c96e7 0x131e23b88dc8987 0x6f60de80fb0595 0x6b246ec53f0c99))) (q (q (w 0x6b611c823b0042 0x6aa5bac28b0615 0x2b1c2a64b77804a 0x17142f74b798a5a) (w 0x18ac0d64b7b8b22 0x18ac0d541ad8c1a 0xef42bd4b7d8c1a 0x2dfe101824c8af7)) (q (w 0x2ce45604b8190b6 0x208604788209673 0x24925c1c0990499 0x13aa5c2c47108ee) (w 0x18124d2c33d134a 0x12742ec4b87825a 0x2aa60d88aa89713 0x13ea5c5c56d0aad)))) (q (q (q (w 0xbca5c6c4e10832 0x2e4618c8b8f8262 0x27cc5c64b9384fe 0x12cc27e49f389c2) (w 0x13dc267841a972b 0x24d445b8b9789f6 0x2e6e13f8b8e9733 0x93a5cec19b0585)) (q (w 0x66c1244b9f80ee 0x2e8e206890a9743 0x1812265c4cb09d9 0x104445b4ba581e6) (w 0x2ea61be8642974f 0x1a225d5c401162d 0x10d42d946898976 0x18ae315860c975b))) (q (q (w 0xbca5d7c40d1591 0x248a5d8c3170246 0x106c27e49238b4a 0x2ed6226815a9767) (w 0x106a5dbc40d0b25 0x2ee627b84f9092a 0x58a5ddc4bb09d9 0x96c4ad4bbd81e6)) (q (w 0x2f0615c8162977f 0x18345c3c129170d 0x2e960788ba49787 0x17c25e2c4b91071) (w 0x7a41784bc78972 0x4fc44884fa9793 0x22425e5c4cf09a6 0x134e27c84fb09a6))))) (q (q (q (q (w 0x2eb62cf8bad0b45 0x184c313867b0332 0x4cc30746278c1a 0x16ac2cf4133826a) (w 0x2f3633381850332 0x150a5b2c08716c9 0x8642c9859106fe 0xc645e245438426)) (q (w 0x189432f847e978b 0x282e50582ca8cbf 0x286c1638abd1519 0x14045c54a8d8372) (w 0x2a441558a92979f 0x2a3e55e8a8e97a3 0x1ef23e5c7cb02bd 0x2d8c50d4bd385be))) (q (q (w 0x152c1c985d896c7 0x26f60c789bd0b6e 0xbb25eac39707d1 0x66c5604bd784b6) (w 0x2f6e29a859497b3 0x16525eec1af1581 0x22c3e64bdf84de 0x2f8e0f482f497c3)) (q (w 0xb2a5f2c2531519 0x1ba454d4be781d2 0x2f9c0af46e98a6a 0x1f2c5c74be78372) (w 0x2e3e44884f68f97 0x1b125dcc16b1771 0x12e43c34be985aa 0x2fb6015811897d7)))) (q (q (q (w 0x21725f7c265067d 0x1f0411d4bf184b2 0x217439747c1867e 0x78c0cd823697e7) (w 0x474074830d0596 0xcfc0b081630622 0x4e458742378c02 0x2fde03b816297eb)) (q (w 0x19325fcc82d09d5 0x1f411e4bfb897e 0x20e43b44bfd84b2 0x93c04e4bff864a) (w 0x1dc0cd82331803 0xd741f44c0384a6 0x9861308340980b 0x18fc1934c0785a2))) (q (q (w 0xb2231fc297064f 0x2644364c0992a6 0xc3402b81589817 0xb3c47c4c0d8c02) (w 0x304619286ca981f 0x1832609c03f0231 0x29ac04e4c15859e 0x306604d8250982f)) (q (w 0x306e20683fb0d25 0x200254bca970025 0x151c29748018c02 0x113e22785ba8a5f) (w 0x7d460ec2670499 0x213c38a86aa983f 0x9a40d7824e8e2b 0x2cce0098b32909f))))))) (q (q (q (q (q (q (w 0x4dc0a589c1051d 0x30860f1823a8297 0x81c0ac857d00e9 0xa3c10f801101ba) (w 0x46203ac6010bf6 0x16d414780e7019e 0x1bf4487803f0bb2 0x159201fcb69121e)) (q (w 0xd6a611c57d074e 0x4c09d4c258a92 0x15ac2c84c27802a 0xcbc1958b3e9853) (w 0x20c5d287fa9857 0x12bc4b184310766 0x13b4275837d095a 0x30b609284bb02be))) (q (q (w 0x10c41d98087159d 0x12b425789630852 0x12ec27684eb06fa 0x182430e4acf824a) (w 0x10343464c2f81ea 0x217460181629863 0x18041978af49867 0x30d619289a495eb)) (q (w 0x270a03ac0750615 0x87e3008193043e 0x18041848801040d 0x1d745f88692840f) (w 0x1a7c16a868c9387 0x173c43384ea986f 0x5f416348678c02 0xd6426d87f09873)))) (q (q (q (w 0x271226dc60106ae 0xe741ef4c3b8c02 0x1d5461686ca987b 0x30fe39087430dd6) (w 0x2f1a620c25b0b29 0x310e3af86cb064a 0x1d4c36688bb0ecd 0x311e25c86a0988b)) (q (w 0x39a624c08b12c5 0x25e46214c4b88a2 0x310e24885d90b4a 0x1d4c626cc490d99) (w 0x314660d84ec989f 0x25e43af8ba30d25 0x2d561888b5498a7 0x3084300853d061a))) (q (q (w 0x29346298c4704b2 0x8f229ec4e3013a 0x2f0612c88331782 0x14f4610c7230d2a) (w 0x14f604e84e3149a 0x594627882d1885 0x14f604e84e30a7a 0x23e24e1c9c30e41)) (q (w 0x11c41908c438c96 0xb54472833d10ba 0x1a4434386970d3e 0x242c1fe83f707e6) (w 0x1a341fe890a98a7 0x2fc43504c5398a6 0x270c62987870e5e 0x22b24e1ca4d1842))))) (q (q (q (q (w 0x1c843ae86cb05aa 0x30b436b4bf18ebe 0x30863a787750dfe 0x1b2436786c11885) (w 0xc84238847707e6 0x2694472890b064a 0x1cb24d2cc2110ba 0x26964d286c5186a)) (q (w 0x22c4d289630db1 0x2ffa4d2c82d17e2 0x26943b586cd105a 0x138c29e89c302ca) (w 0x83c193453d813a 0x180403a830c934b 0x30943f140758662 0xc241038b330afa))) (q (q (w 0x16d403a814b15ea 0x314425985f90bf6 0x243c5b481710662 0x14f427186010922) (w 0x52e16a87c880eb 0x2692103cbc10d3e 0xcfc11d82df05b6 0x1a3439682591066)) (q (w 0x17a410387250dbe 0xb940b88a4d0286 0x14f42718075013a 0x1d4c0408bc080eb) (w 0x1c8c04e84e30d2a 0x5140b0407580ea 0x96c045833f12f2 0x51610f8af48103)))) (q (q (q (w 0x304a103c165187d 0x4ec59980f9018e 0xfc40083090616 0xfe248890f0c02) (w 0x25e425981450bf5 0x2f5c26d803f0c02 0x58201fc165040e 0xfc62740c7903e)) (q (w 0x1314326403f82ca 0x30fc3a9413b8992 0x20436b414582ca 0x1b12040c7c905aa) (w 0x206045808112c6 0x81e0bb8175047d 0x1b5a040c0810139 0xcf210fc08b12c6))) (q (q (w 0x20462644c585aa 0x1d40b2803f028a 0xfe271809d0a7a 0x27440718bed0381) (w 0x3fc16581db0922 0x14a42a540758fc6 0x1d421684690fb6 0x1f8c0b882cb03b6)) (q (w 0xfc415849101fe 0x27442948a9480eb 0x312c08c803d0382 0x1f8c2ec82cb03b6) (w 0x594579849101fe 0x1d601f882b00ea 0x2743c58a4d046d 0x20e201fc4e3007e)))))) (q (q (q (q (q (w 0x2b3c3654081864a 0x1d4c3a186eb0eaa 0x2720a2c165013a 0x9411f421f843e) (w 0x4bc186861103c6 0x584326811d017e 0x58c238847707e6 0x1b3c36084eb09da)) (q (w 0x258c04586010d92 0xf7a11bcbd70116 0x129c3268611004e 0x58426380bf025e) (w 0x1b2436786c102c6 0x8dc25d84b7096a 0x22c10f80c70116 0x1d42718145013a))) (q (q (w 0x282a01fc03f02ca 0xbda03ac16301d2 0xbca063c2c904e6 0x7a417b414584e6) (w 0x1d60458074843f 0x8ea11bc12302c1 0x13260b082eb85d6 0x136e288850d0b95)) (q (w 0x282a29ec90f1581 0x9645e0871d01fe 0x1f6e2718a4d0d1e 0x138c400ca4d0f99) (w 0x1f6e01f809d0fb6 0x1cd4419cbe10ea5 0x1ccc62486c6934b 0x2ec1dd8ba89387)))) (q (q (q (w 0x1e8427684eb0876 0xc5c25d81470292 0x1bac3aa8a550d96 0x21c04580830e86) (w 0x2bca05dc7cd09c6 0x2ec4e1414784e6 0x594271803f013a 0xfc04e89a50fb6)) (q (w 0x514579403f89c6 0x5160e582388177 0x1f0a0a4c12b0c85 0xcfc0af82390622) (w 0x30cc16043bb8c02 0x13b41d984ae8877 0x23140b047c3896e 0x1f0630087c08fb7))) (q (q (w 0x27524e1c1fb0619 0x1bc0ab49d18c02 0x282e0058aec93ab 0x29560098afb0b7d) (w 0x180458781fb1669 0x270a54ac9d10eae 0x130a4e1c601065a 0x545a54aed9256)) (q (w 0xaac37e4af5801e 0x2c00681409697 0x2f06472872e9753 0x54a5f6c1310e39) (w 0xcd44ea4bf180e2 0x1d045d1868e93ab 0x3086071815297ff 0xcd430084d91485))))) (q (q (q (q (w 0x17740ed8ac09867 0x30e60c08c38986b 0x10ea61fc1d90595 0x10ee527875d05aa) (w 0xe92621c4b70fd1 0x22a4256856d00a2 0x17b423f83b90862 0x24ac2d2865b0cc2)) (q (w 0xdf41a082d10bb2 0x124408388e51216 0x12e439087550dd6 0x2962083c4e30ebe) (w 0x1f8c19385330432 0x30b41a082d1059e 0x138c3aa86eb0e86 0xb9404e81070bd2))) (q (q (w 0x96c19f84e30e42 0x4e454a4107813a 0x76c0158c4b0dda 0x45c41587e30bb2) (w 0x3fc16582c90236 0x1244271803f020e 0x58408e87c0820f 0x274330c08b08ff)) (q (w 0x13b425383da8f83 0x30b612d809c952b 0x1f6a083c1070f82 0x198221dc43b01e6) (w 0x274271875d04b6 0x294c1934107820e 0x2b3c0ae820f0186 0x66c1dd823916b2)))) (q (q (q (w 0xd0416d82df0596 0x1d54375874305ca 0x11fc04380ff09c6 0x52c390825b067e) (w 0x96c3e043bb89c6 0x41e083809d0776 0x11a21ddc61d01e9 0x29bc0ed802b148a)) (q (w 0x2bcc2ec82cb0236 0xb441a0402b8fc6 0x57c5d288b10c1a 0x1bac3a1808308ff) (w 0xc5418987cd0eaa 0x18760988721013a 0x2d9419f8c0f0679 0x18743e687a101e2))) (q (q (w 0x1d0c37587550e42 0x1876271809d0e66 0x22c0b083fb1529 0x1f6e18b86848f83) (w 0x27408387c10c39 0xb3c5d288b08c3b 0x1cc439b871d025e 0xcf45f081610dc6)) (q (w 0x1f060458a4f067e 0xae07f84910055 0xac39f8be10eb9 0x138c04e803f0c3a) (w 0x20c21d402b820e 0xc4c42e847f11f2 0x1d543908131062a 0x138c39987430dd6)))))))) (q (q (q (q (q (q (q (w 0x52c38e403f8b82 0x1c8201fc03f17c2 0x138c01f87c1098a 0x1d4399403f813a) (w 0x27401f8c2d09c6 0x7a41d284b08877 0x193c5b282f70186 0xb7c579818504e6)) (q (w 0x57c3e180830682 0xc4c18a81310992 0x138c3aa86eb0e86 0x1f0c5b9886688ff) (w 0x1d7c23f833911f2 0x138c3a186eb0eaa 0xc4c04e81310622 0xfc21d8be10632))) (q (q (w 0x10ee04e81070056 0x8fc1ef839d03e5 0x18140cd8633004e 0x4bc09582cb1162) (w 0xcf4527870905b6 0x22c39b87310dc6 0x1ccc19f809d04aa 0x95601f80ff09c6)) (q (w 0x10ec12a81310175 0xae083802b007e 0xfe0d185430309 0x1daa05dc219064d) (w 0x4c43e541078b4e 0x138c330875284ab 0xac04e825b0e6a 0x10ec27188328877)))) (q (q (q (w 0x2202015c09d0056 0x165c256443b87f6 0x18044f8447f895e 0x150e0cd82388993) (w 0x1d6a2cbc4b90f01 0xca459a461d8ada 0x2fa436b464f8d96 0x1c8416a875c8cc3)) (q (w 0x246c16a8ae88e13 0xcd41998a5e8f83 0x219e25a864c9067 0x46a458c4b90f09) (w 0x1f0c326411b987e 0x20c043815d0c22 0x241e0f4890693e3 0x274a45dc4bb1175))) (q (q (w 0x86c5994a4588de 0x1cf445d86c694a7 0x2a560d18ad69177 0x1b125b9c50115d5) (w 0x1c84395872f125e 0x24f61ce893c97d3 0x303e39d8b090e7d 0x1cca616c7cd0e81)) (q (w 0x24f434a4c3f8116 0x1f344b186c69893 0x313623d873e9897 0x1cca34cc69915e9) (w 0x138c59a4af589c6 0x1afc23d8786989f 0x313662686ac98a3 0x1b2a629ca4d02c5))))) (q (q (q (q (w 0x58c0af808b024a 0x315e30e875e98ab 0x31663af861d0be5 0x316e2f685870b95) (w 0x1a3a62ec1310e81 0x58c0af807d0262 0x31861aa84a098bf 0x318e08081030305)) (q (w 0x3132632c45d0bb9 0x2b8c31e4c678f42 0x1d040f4878495c7 0x25d61d5897498d3) (w 0x28ac16b83690f69 0x14aa635c51b06d6 0xe4c4d94c6d8a2a 0xa1c31e854b06a2))) (q (q (w 0x2be43d7876e9367 0x31be1438ae915f6 0x1a7c3d98a7f0f5d 0x31ce294885298e3) (w 0x15a263ac36b08d5 0x3c57e4c77840a 0xe242504afd8026 0x1742250c46708da)) (q (w 0xdac3dc4c798a6a 0x13a662d84e898f7 0x1ac262dcc731581 0x150c1634c7387f6) (w 0x31f601c81c08a87 0x1abc35286b5159d 0x140435d4c7f8d46 0x320e0348b6e9903)))) (q (q (q (w 0x6d60da81df0a59 0xe525dbcbb70d3d 0x4e44e1439583c2 0x20ce19888329387) (w 0x2a5a591c5e51645 0x138c63d4a978a32 0x19b6286866c98f7 0x272a210c4410841)) (q (w 0x5dc580444182ee 0x27ce0b289f29397 0x2e622bdc50f0af5 0x13845e54b0182ca) (w 0x9d60bc82749733 0x2f42549c8291525 0x138c6354bcb9052 0x30d60c78c3497a3))) (q (q (w 0x31ae3ac88730f5d 0x1a72638c40d18e1 0x1d9a642c5910ada 0x13043634c878ada) (w 0x17441e589949913 0x133c5da84f69917 0x32361148a4a976b 0x1532647c28d0301)) (q (w 0x244f44c918372 0x27a62d386be8013 0x192a649ca8d0139 0xa44f2440b8816) (w 0x10842164c958a42 0x325e5fb82488843 0x326629c85370fd1 0x102a64dc0530881)))))) (q (q (q (q (q (w 0x2f72202c185080a 0x249443c440b831e 0x327608e88be97bb 0x2a6a4b7c46f12dd) (w 0x82412545278a4e 0xd740cd881c8413 0x32862358c9f8596 0x168c651c8930a49)) (q (w 0x119c235842506ba 0x329e2058c90994b 0x23a2654c28d1651 0x15b45db4cab86ba) (w 0x13ba5dbc7870f06 0x14046524c7198e2 0x1d045b8873a995b 0x2dfe0478b7e995f))) (q (q (w 0x1e7462885351471 0xb843e44cb19916 0x2cc034816e9967 0x96c11c4cb5816e) (w 0x1afc5b886b8996f 0xfc46024cb985c2 0x139465c8cb09977 0x1aec2b688789973)) (q (w 0x31443c887930d6a 0x171c23d84710f3a 0x13946588cb90b92 0x894418487992e6) (w 0x264126856507d6 0x3142418c2030756 0x21e465c8c4d178a 0x195c5b887e690f3)))) (q (q (q (w 0x15c43a887e896e3 0x1e143d78a9b0b52 0x25cc47287030f02 0xb6c200840709b6) (w 0x96c64584ef05be 0xc4418347e9813a 0x307c1298c6f067e 0x31ac41188c71816)) (q (w 0x31c44da83f1011e 0x2dc25e2c1ff09de 0x21e43f48bc51056 0x119c49882c88fd3) (w 0x3fc36e493181fe 0x11bc2d3893096e3 0x1e1407f8cac9263 0x11bc4b989310f02))) (q (q (w 0x16823f4c8790fd2 0x224e40e85a71126 0x256c2d3858b0bdd 0xcfa5e2c7810632) (w 0x19340c28911062a 0x1e4c3d7843d0c96 0x136c5e285350f22 0xb7c16d8401080e)) (q (w 0x32bc64584ef09d6 0x24c43c047e98fd2 0x66c235835d103a 0x21e407f846f0596) (w 0xcbc52a47e98fd2 0x52243cc5e3061a 0x16a425b8407010e 0x13ac277816302be))))) (q (q (q (q (w 0x7ec52a41498f5e 0xfec3e9487990f2 0x1ad40a4493184b6 0x17f20a4c6af0d4a) (w 0xc4452aca9d0ad6 0x13ac19f85a50966 0x2f162f1825b0f5e 0x2745e28cb30d71)) (q (w 0x2b3c3694bc58fd2 0x2b3e37b874b0eda 0x140420089e50a3d 0x58c35d87d3010e) (w 0x96c63f8331133a 0x11c423d89310d6a 0x31fa635c0e908ee 0x160c2fe4c6f8272))) (q (q (w 0xcc44ce8443061a 0x139451d8c7f085a 0x11bc233847b0bc6 0x119c164850718de) (w 0x1e7c65486a718d6 0x2f14237847b0f3a 0x141e04e87e909ca 0xc2c10281fb0949)) (q (w 0x2f5c3f485e3061a 0x5fc53e41fb813a 0x1b72252c5e301ee 0xbb42f1830b051a) (w 0x1296252809d04b6 0xc34185828d02fd 0x1fa40fd84a48f3f 0x12cc52a41fb8a0e)))) (q (q (q (w 0x2743d784eb0b4a 0x2b3c5eb84a58bc6 0x7ec3f4809d0272 0x195c09b8ace9477) (w 0x295417684a494ab 0x7ec51d809d04b6 0x304c0b844a58fd2 0x704165411b8236)) (q (w 0x119c21684470236 0x1394008813901fe 0x3fc65486dc8237 0x129423781fb0236) (w 0xb840a4411b8a0e 0x1e8439d41498f92 0x5c4633814882e3 0x3a4023811b013a))) (q (q (w 0x101c433414981fe 0x3ac27784eb0c22 0x4451141fb88f6 0x141e04889de894b) (w 0xb7c16d850f15a9 0x2a7420087910f26 0x96c5ad87d30f92 0x135c4ea46dd8a6a)) (q (w 0x219e0588b6d0082 0x52608d81490949 0x104c26b8c2106b5 0x1a40488867082e) (w 0x20c0fd8c2e894b 0x1e843e187cd010e 0x1eba0fdc2b30262 0x101c36e84710b52))))))) (q (q (q (q (q (q (w 0x44a36ec25b17b6 0x272089c0dd02ca 0x1bdc0fd46dd8dba 0x2e439d876d0e96) (w 0x52408d86dd0cae 0x15444c7411b813a 0x12c425684e70b1e 0x52623b84710a6a)) (q (w 0x12920fdc46f08cd 0xb1464b44a582ca 0x244409d455181d2 0x1bac3a186cb080e) (w 0x26d427784eb09b6 0x6bc40e8b4c8dbb 0x11ac165835d0336 0xcf416d86dd08de))) (q (q (w 0xcfc12988230aa2 0xcc4195832f03fe 0x7fc186830f0622 0x18543fd45518bc6) (w 0x23420384b50c2b 0x26d427784eb1142 0xcfc10c8a9a8dbb 0x10f432689110c26)) (q (w 0x31e43d782df05b6 0x136c29a87910f26 0x1b7400f81708f27 0x1e4c3a5873b0f9a) (w 0x13ac26d8401080e 0x3fc63344db89de 0x233440e46dd81d2 0x244418982f290cf)))) (q (q (q (w 0x139c30287d30182 0x1f0c25687fb0c9a 0x5c43e68131003e 0x1bdc3a5876d0e76) (w 0x11ac212835d10ce 0x11c423b86dd03f6 0x1b7602384db08de 0x185620386150119)) (q (w 0x1fa42a8822d0db9 0x101c3c945518236 0x1e4e27784eb0802 0xd74474850b0291) (w 0x254c233846b084a 0x14d43c8879308de 0xfec46387588293 0x1b4c25d84ed07e2))) (q (q (w 0x4742f481390292 0x46c11687e90dba 0x32a461c41498aa2 0x1b760808ca08aa3) (w 0x11ec36e8b710d4d 0x2602353c79308de 0x186c17b80f50b32 0x1f3425887fb0096)) (q (w 0x5c40008135096a 0x1cec3b6874b09b6 0x13bc203840109d6 0x1d6404b83eb072e) (w 0x13bc4da83f10f66 0x615980b9045a 0x1e7407f890103f5 0x154435386570002))))) (q (q (q (q (w 0x60a4811b09ca 0x3d62f183310f3d 0x259208dc5e10ad1 0xe5c51e413580ee) (w 0x1d7445985570122 0x1a42b6843b0a02 0x1b5c4ce8bb70f06 0x1e1c5ad88130622)) (q (w 0x19f20a4c25b0efe 0x14042ab8bad0ae2 0x9cc0f182050f06 0x1f24185830d0536) (w 0x1dd437f8b5b0622 0x17a42f18879038e 0x1c643bf87770292 0xc1c0f185428293))) (q (q (w 0x19641468b5b0622 0x52638c825b0292 0x310a0b8cbbf0f0d 0x13b421b85390a6e) (w 0x7ee20688a10b2a 0x3ac16e8a2516b1 0x21c3ae84a50d7a 0x1bfc3d187cd0116)) (q (w 0x96c3bb87750e9e 0xc4c18a80470e32 0x1bfc0fd869f0e7e 0xc4c18a87750e9e) (w 0x1cfc48b86d716b6 0x5c438c87c904b6 0x52439f87190efe 0x21443c441718002)))) (q (q (q (w 0x19cc0c282390a72 0x1f0c0418b65144a 0x1d3c37f81310f9a 0xc545df80b90eea) (w 0x96c39f8b5b0626 0x5240b886590e32 0x1e1a0a4c0010efe 0x94c43c81719026)) (q (w 0x1d74047882310da 0x13b420683fb0d3e 0x7fc00087770976 0x307c57441fb8292) (w 0x2e8c34f808f10da 0x178c4a344a583fe 0x1b5c58884a50f0e 0x5240ff800103f6))) (q (q (w 0x17cc131892483f7 0x1e1c2188813064a 0xe5c14985bf0956 0x307c42783eb15d2) (w 0x101c3ae869f012e 0x13b44bc83f1081a 0x1d3c37f84bb09d6 0x109408080d8894b)) (q (w 0x2ba41cb80df0956 0x25c60f884f07d6 0x25e434f83f10eba 0x1e1c25c8ba309da) (w 0xa3425286d701ea 0x52400081fb0cb2 0x10c414a8b1681bf 0x13ac3e182f3080e)))))) (q (q (q (q (q (w 0x49c5dd8689067a 0x3d618b84bb122e 0x1654084853905c5 0x12c2084c40d1142) (w 0x182c1cb81fb8186 0x234034861900ce 0xbdc0f181090d3e 0x3a400f82c904e6)) (q (w 0x2643d181310f9a 0x52411682b307a2 0x1dd407a86d7008e 0xc4c18a86ff0e9e) (w 0x1cfc3bf8341067e 0x3262084c00101be 0x25e42ca84b7096a 0xc4c084875d07f6))) (q (q (w 0x1d3c37f833f062a 0x37c39f877f0eea 0xa4c57441098002 0x93430c81f70c42) (w 0x1bfc1e8808d109e 0x23c023822d0eea 0xe3405944a58d3e 0x11bc23583730fb2)) (q (w 0x7c252875d136a 0x1a43d187cd01d2 0x97c131869f011e 0x1b5c084825304ca) (w 0x1dd43a786ff01ea 0x406f873f0292 0x426206861481eb 0x12b2252c3150c25)))) (q (q (q (w 0x147a26dc4eb12de 0xc4c2cd86130a72 0x12c417a82f7062a 0x19344f2804d0096) (w 0x2622084c4070212 0x109465284b10a02 0x424277846f08ce 0x1f3400f84db096a)) (q (w 0x1d3c37f87a10f86 0x4c408080b90eea 0x150e11683d10213 0x1e3c1ba80890731) (w 0x214c1ae837307ba 0x25e4215846f086e 0x1d7443d83fb136a 0x196405c81010a86))) (q (q (w 0x52406f873f01ea 0x1dfc3ba86ff09ca 0x3a426d40df8002 0x1b5c25d80f582be) (w 0x47400081390293 0x47407a442b81be 0xddc4f244db81be 0x11bc29289b509de)) (q (w 0x14041658ca50336 0x7c07487750f06 0x46c39f87a10f9a 0x184031877f0a0a) (w 0x1e1c25b84b50856 0x406f84db0972 0x47409b814880c3 0x37c00080610cb2))))) (q (q (q (q (w 0x101c4f887cc8293 0x3d427787a1096a 0x1dd43a786ff0e32 0x119c23780b9023a) (w 0x196439f80cd01aa 0x37c0a4800100c2 0x3d4116810881eb 0x3343bf887b07a2)) (q (w 0x37c030865901aa 0x600081490e7e 0x168a030c45102b1 0x21ea06fc17902f6) (w 0xb7c13040f594da 0x5264808a228213 0x462130c2ab054d 0x2ac2153c389071a))) (q (q (w 0x21cc524438d86ba 0x136e006889a8857 0x2da22a1c5850ac9 0x121c4f045518912) (w 0x94c126878a8b0b 0x186e1c583728c2b 0x288216bcc6d05ad 0xdac4fb8a110306)) (q (w 0x19ce129824a8c43 0x153233ecb070bb1 0x1562344c17d030e 0x7fc4be46a78ada) (w 0xe1e1c384628dbb 0x1c663c28aa30ebd 0xce019802f08d5 0x1e2639380ef0d6d)))) (q (q (q (w 0x27323c5c07f0d41 0x5a4356868f01de 0x68c11f478f82ce 0x1e4e1ce88b2847f) (w 0x1e7620e816b09f5 0x144c0c885151259 0x1ece24387ee8f3f 0x1d7a3ecc7150681)) (q (w 0x258c36547e99822 0x219e30e85ec90a3 0x226e34d81a30d19 0x2422463c1bb1295) (w 0x18742ab48cd884a 0x14ba30ec75f0eb6 0x6ec298452f8362 0xfec1ee437186e2))) (q (q (w 0x24b6643876a9213 0x251e09c81370dd9 0x293a4a5c9c30025 0xc444ae496f81de) (w 0x23ca4c0c33d04a6 0x1a3a224c4430892 0xa8c193498980fe 0x26064c083409387)) (q (w 0x2a924eacc490ecd 0x1d72224c8f30892 0x2bdc1b449df90e6 0x1dc5d049e5919e) (w 0xd040b182c104a6 0x27de5978b1293e3 0x272314cb1f0c51 0xc40e14a23849a)))))))))) (q (q (q (q (q (w 0x28ee44885dc8063 0x28f60af87a11689 0x15a247dc8fb0859 0x136a52ac2011606) (w 0xcc31044db805e 0x7d4115403389c6 0x29a62f18a688457 0x1932536c06902a5)) (q (w 0x324a53ec47308f2 0x2b3e19f8b5b04a6 0x2ca255ccab90bb1 0x40441242898512) (w 0x2cc037816e904b 0x13b41de859282df 0x40c38643bd8802 0x12dc276470d89c6))) (q (q (w 0x1bc1154ad587e6 0x28d42a5422b865a 0x2bde0758610946b 0x10fe21f80bd0c85) (w 0x13c01281cb142d 0x58411e823b017e 0x2da05fc29b02c6 0x138c63a416f82de)) (q (w 0x19b60ea866c942f 0xcfa0d6c1450359 0x57a581c341017e 0x2f6075810b017a) (w 0x17741c5890d0595 0x2c1e015849108d6 0x392055c0ab02b5 0x55c22682a9021e)))) (q (q (q (w 0xc34185805702b2 0x13f258bc1390022 0xc945ad44fd916e 0x1e6612e8798963f) (w 0x2d1660c80990301 0x2a4654882ad1525 0xb240db828d02f9 0x179438b4b6d8596)) (q (w 0x2dc601c88348e2f 0x1e0a5dbc5010f05 0x179463b4bc5873a 0x4c0078ae69823) (w 0x2b9e2da85d4801f 0x272609c24b0139 0x27742814c2184a2 0x1a3442e869e985f))) (q (q (w 0x312625984aa9887 0x319e26a816909ed 0x272635cabb0ba9 0x2d3c38e4c6d8116) (w 0x317a5b5cb6b0e76 0x21bc3664c6f81d2 0x2d743594c718e6a 0x259c2cf4c758e46)) (q (w 0x31de07f8a1a92cf 0x942547c1af151d 0x96c2c94c7f927e 0x325e13282ec990f) (w 0x1cca3e8c7d10681 0x78c17b4c99922e 0x30760fc8c1c9943 0x872521c32f1485))))) (q (q (w 0x232404e421d8c02 0x5dc0bd855a994b 0x32be50d809c995b 0x141453d4cb181d2) (w 0x254e08e89529973 0x127a65ec11d127d 0x64c135449f8966 0x15b42f74cbf831e)) (w 0x22cc64d85569983 0x934018824a9937 0x63 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150621010532305518689),(4,1338782651207984607975840436797446),(7,8412526041763293757582),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(21,123160269013145),(22,109412682498185),(24,8486322025807343861928),(25,1040450275071090826),(27,122060287918215),(31,549956122638183637055299689040324820525090),(48,74054823978158554413744268),(58,100610615935023),(64,68727597662237),(78,1425454),(85,544756790596415182150296567953),(93,2515288692006767599849477475942428),(94,48382269923347),(95,247607957383859204923966373902),(99,824241199140651034),(105,1126003273486385299),(111,671779),(112,9335178538107838890165),(115,116560246309013),(122,8486502186283435180166),(131,1135030259520807008),(132,8120508433),(137,5792966772361025167496),(141,1139539913509257386),(143,15089733908563463725062),(144,123615100178949695544115210),(153,14942159969718018203654),(154,1237135),(157,123314123386407213708361757),(158,12483526811),(159,1026944424327389391),(162,256731570193645609),(163,12282175539),(164,69521019991610430659412102),(165,8120623151),(183,554660008236503444125805297800),(184,1135043453592666141),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(204,194620672491619),(207,544992186337779753),(212,10846928735012546469894),(213,10847144907794660253702),(214,16949685328359529442341665865445228578),(218,1040455771018895529),(222,127005875183751),(223,8523413689381267292294),(224,1035923583082487942),(225,1035927981128999046),(226,1035927981531652230),(247,10994520702001000833034),(248,10994736874783114616842),(249,10994736881380184383498),(253,40683675246611),(259,3154403342),(260,8633913992795529773222),(266,1115162498626862568999740453831568170053509146),(270,1004405533187612826),(271,481917599077490714),(275,544755278406032920444406988938),(277,71333523232276441975726225),(283,3959660558),(287,463901001343385614),(298,12281413691),(304,1139548159443640499),(310,11879694480),(311,16711876713),(314,2028404386284037923462673126735878),(318,14228807835),(322,11289668611578937106450),(324,12282405011),(327,100067639189650),(328,102266662445202),(334,123708346933398),(339,905332936777318548),(358,102816619479187),(363,1117019716349272262),(369,614054529363309102598229131288),(373,2250768515762013560846),(374,1548336),(398,76473745596118427655340192),(403,2515266397298923014271456770277404),(422,14794739153262386675778),(433,1468216364308684806),(434,1468229558448218118),(436,127008492945609),(440,127008761045127),(451,999917878626623689),(454,109408588455974),(455,16711819465),(458,128103306305670),(460,247613398214211335395356065798),(466,12175328513094859710474),(477,14462490561363849658374),(478,6510190640),(480,76473708734157127096631496),(482,8154384215269987958920),(485,68727597629496),(496,6510280777),(514,2028448958774950037906251193794577),(517,102266863739049),(525,1026944424327389329),(528,8302034748298876829840),(529,123159598211216),(533,76169927239274392038522930),(541,563008783803605040),(543,16617236399593237087901235419493253126),(544,247605539200129040543652315146),(548,8486502194534202065096),(551,9298262516566905512115),(553,2515315926688997054387065165774914),(554,1026940026213752974),(562,1139544861982818352),(575,30226540047099247187935238),(583,125358889861273),(587,9187577554575086420121),(591,14832836705),(592,74961665957367710313808022),(594,123616354679162591376637986),(609,123315045737123898500644930),(610,8120664119),(611,66526963687497),(612,8670987650768647307402),(613,68725986951197),(617,75264044999740253589995677),(619,1139536064882999453),(621,14899339399),(622,76170628670472686065156252),(628,4612231017760484458584),(632,9187505493132019638479),(633,1135041811171410055),(638,68917073743773313178796185),(641,1917155),(642,1884387),(643,8670969628123867521163),(654,9335178522158275690552),(659,76473782561643821368401968),(663,1121523314097250473),(670,9335174016363987919014),(673,76170997641376359534395562),(677,128108541313192),(678,1117019716348870822),(680,16711983329),(688,66526963761208),(690,1062978720112394410),(698,563013732276863021),(701,307042076882487431396084695084),(703,1139539913509036205),(705,130307833036971),(706,15101190345),(715,1135033556780458077),(729,13724936103172250435636),(733,9298262511619103187123),(734,136355885252788),(735,1139513522210095258),(770,14351864145614343323654),(771,8191291231259122057351),(772,14499438098204019736582),(773,14647012050793696149510),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,93468153200689),(781,1049465170840576134),(782,9298212968718693679146),(783,14499591230488700059682),(784,8523395679932237561990),(785,14794739135668052885538),(786,14499591248083033849922),(787,20605468086292753856943703840346406946),(788,8228090126223656927371),(789,10884029392041627942946),(791,3285287),(793,3186987),(798,138555177107636),(799,2515266397298923009767857142906908),(800,80273610948675),(801,2028448957264014187361744988487686),(802,3187015),(803,14647165200672710262850),(804,3219787),(805,14942313105852063088706),(806,15052993570294320398402),(807,62266653421680964301078556),(810,3187019),(811,1035908187906162790),(812,1116972981198831736),(815,297135835857880420980431011864),(816,1116992773615460380),(817,1053922586415644778),(818,8412728722990328021142),(822,297137347494716231541116469282),(823,3691200537),(824,1058448728514674830),(825,96218677297201),(826,8412728721340859244694),(830,9298280535915499290824),(831,121503216164893),(832,999913480378728519),(836,9150625516328473149574),(837,74961665777173691131297888),(844,810742502202146832),(851,68726657990698),(877,116009685147786),(878,69520134529876093897367686),(880,819735405792378934),(882,837749804301860922),(884,544999333834842173),(886,927821796849270862),(888,1008886590141939808),(890,7822338331537795268742),(892,563016481660305512),(894,1026919683100868776),(896,544757697290793403921059741836),(898,1135006073687965820),(900,1117005969499996217),(902,118761148833927),(903,2150183023526277184971203076702218),(904,8412728729587464896672),(905,6973711533054597242934),(906,136351656902713),(907,1058448728716075162),(908,9298212968720438624282),(909,1026934524561440903),(964,125906296438807),(965,1134986279256711183),(966,53331616153670),(967,68008940267284168001929271),(968,6980165699),(969,68726658187343),(970,1040456872140914830),(971,9298280535915163713736),(972,3154460689),(973,1117019166458323040),(974,8302034751047320412305),(975,127008962429102),(976,483350),(977,136351925075990),(978,8670969627573977489550),(979,8670969627573977735313),(980,1126002723125698587),(981,458769),(982,123157785346075),(983,66528238952536),(984,126456320278555),(985,1139536065151607001),(986,9150625517433353994438),(987,309521583849251543470790049826),(988,68916963049800271264268430),(989,1026937277300465809),(990,2515288693821595256373964144181282),(991,463901001410535466),(992,9150404814659709632569),(993,6510190618),(994,100617059221639),(995,100617059246215),(996,458799),(997,100609340956698),(998,483342),(999,481917598943272974),(1000,66526426824752),(1001,66526963695664),(1002,8302034746099316695182),(1003,66524144877606),(1004,136351656902704),(1005,702640710801121296),(1006,9224435015571264102539),(1007,3691192334),(1008,1044962122311065775),(1009,16712007833),(1010,136904768757913),(1011,1134987379708313724),(1012,1135020366264647741),(1013,68008792688825782694953014),(1014,127007553347786),(1015,1139536065151606984),(1016,139105000005852),(1017,15089733922307694616582),(1018,1040432131183337622),(1019,16712106137),(1020,1117015865104793657),(1021,14315123807345938333762),(1022,139105000005820),(1023,16980361403),(1024,113259361820719),(1025,1053965465020031072),(1026,1058448728581857446),(1027,32989308706842),(1028,16779059407),(1029,999913480378720398),(1030,463916396049752102),(1031,1040432130981970062),(1032,138548934582331),(1033,8389001245),(1034,1035930179346415677),(1035,842269348726947979),(1036,2150183021712667094620374800023562),(1037,1135035759427665981),(1038,66527366266918),(1039,123155772080155),(1040,842269899086766219),(1041,932347939015483531),(1042,999917878827737235),(1043,122060086124691),(1044,2040037),(1045,102816619372691),(1046,138553498763357),(1047,1126029113016426669),(1048,76170997641386255474614411),(1049,1139514620849135674),(1050,8634076139426088599690),(1051,8389599285),(1052,68727597662268),(1053,999912930018443345),(1054,14564352146),(1055,2028404384168011861222355525255174),(1056,2170465435547780508135207559380998),(1057,63777177821203),(1058,1126002723126460477),(1059,1117021357562339383),(1060,58830784905258),(1061,32439351566358),(1062,1548344),(1063,824254950418817166),(1064,113260167282702),(1065,122060287934662),(1066,32439284351002),(1067,463924642386993199),(1068,1126029114626760843),(1069,1126029114626662539),(1070,8120623152),(1071,96218408665131),(1072,1139548159443116093),(1073,53881573171255),(1074,136355885293748),(1075,8634004036746570596430),(1076,1139548160517701813),(1077,103915594293390),(1078,96218677321870),(1079,3959881757),(1080,138548934877277),(1081,1135020363916157006),(1082,68726658138172),(1083,12282150963),(1084,76472970648196653763477643),(1085,8486502188486216564870),(1086,999917878425231510),(1087,8120565785),(1088,68726658039856),(1089,127007486197902),(1090,122059884912775),(1091,1026942225639629000),(1092,99517681959056),(1093,1103507267595632840),(1094,125359426838732),(1095,115462613680263),(1096,1121521666642092236),(1097,55313890833607878395969606),(1098,14832787602),(1099,8389361717),(1100,138001998069906),(1101,8486322008206566809616),(1102,56826413423925238221193367),(1103,1013431976714641568),(1104,6510280721),(1105,819734300642893839),(1106,819750799357165583),(1107,15235178612),(1108,68725986967626),(1109,1121520017173266582),(1110,8389066781),(1111,8302034751048126152861),(1112,1135035756072149085),(1113,68726658187338),(1114,6174621755),(1115,1026944424662892697),(1116,6174621725),(1117,8633913981795178242106),(1118,1126034609567867050),(1119,5301813265),(1120,3959660566),(1121,127007687565462),(1122,1823994135250690054),(1123,1040428282691068039),(1124,5301985306),(1125,262466865186225991416331452422),(1126,118757322809415),(1127,1026944424931295389),(1128,9335178530411660304589),(1129,59380540907593),(1130,68917073752784910748811421),(1131,59380608016463),(1132,6510280733),(1133,61057026490673648194666635),(1134,123314898185690955624579138),(1135,68725987016733),(1136,3959857177),(1137,123709555376326),(1138,8389402712),(1139,123709823844512),(1140,66527366496326),(1141,13724936103170975367250),(1142,14026547292),(1143,14026637416),(1144,8634076139976448901318),(1145,8486502191785020342472),(1146,16712106209),(1147,136904298954960),(1148,14905419600110645796898),(1149,136903694901394),(1150,122060286877719),(1151,6979969041),(1152,14161469587),(1153,136904701575337),(1154,1126029664985899051),(1155,58827831918639),(1156,53331616120846),(1157,8389402704),(1158,128108541313191),(1159,139104932790453),(1160,1842027226665984034),(1161,8120664089),(1162,1126002723327918234),(1163,3959816221),(1164,4462635249165255837419295248351370),(1165,819754099772031030),(1166,127008090243279),(1167,999917869901406225),(1168,3691380761),(1169,16443400242),(1170,309517956149306867213540851746),(1171,123709555376199),(1172,58830046773327),(1173,15089999657227509891106),(1174,1135035763991093344),(1175,68726658031645),(1176,66526963687471),(1177,127558852821199),(1178,1013431975707648145),(1179,123616539322239865447612450),(1180,1450044),(1181,58830852251718),(1182,7181295633),(1183,1171482),(1184,10402545738),(1185,68727597711442),(1186,1040453573807628423),(1187,7600900817820719300686),(1188,819750800968704143),(1189,68916999808162835058630795),(1190,68727262240860),(1191,563000536526716979),(1192,1058449279075868826),(1193,1269911),(1194,8191286724913870004363),(1195,9335178535359059812509),(1196,2048225),(1197,8389091376),(1198,9224218816400871252138),(1199,12027736547206386761800),(1200,16442474578),(1201,237582),(1202,1237006),(1203,136903693975602),(1204,563008784273514575),(1205,139104932790485),(1206,1269782),(1207,43434400669721),(1208,123709823844560),(1209,15772401851),(1210,8670969627573507727499),(1211,1171515),(1212,6510313551),(1213,68727597793372),(1214,8486322025257252274310),(1215,5503533115),(1216,1126002722925264952),(1217,122105197364106410166902818),(1218,5302083601),(1219,136904701657289),(1220,837748700830187535),(1221,999917877821104281),(1222,1378133375638200343),(1223,20605488368702659740253697723727413314),(1224,58830449516621),(1225,68727597785180),(1226,1135043460975263849),(1227,1040453574210281607),(1228,103916064104594),(1229,9224214310052061986962),(1230,1058449279075721355),(1231,896312544523829383),(1232,58829375660091),(1233,127558852821063),(1234,1008919578711687215),(1235,9298217483320551882939),(1236,1594338046877941842),(1237,14899880137),(1238,16711065689),(1239,136904500256972),(1240,136904701575369),(1241,76171514150201076277993640),(1242,6510280783),(1243,14563418191),(1244,8389091384),(1245,9187519002281566986393),(1246,139104932905141),(1247,1139539913106481325),(1248,1139547609687875765),(1249,2515308499047396165929477815418908),(1250,9224218816401273946282),(1251,7674638247921580048399),(1252,6174687291),(1253,247606446115881703097323814922),(1254,5301780497),(1255,8389402703),(1256,8228090130622240235674),(1257,118760544583763),(1258,1053965467771469903),(1259,136904298832075),(1260,9335174032309725266120),(1261,1139539913106366621),(1262,16980467934),(1263,1135043459364593742),(1264,14497210569),(1265,1139540462862303419),(1266,8523422706478811422877),(1267,8670969628123868012742),(1268,1134990677102207000),(1269,1044962122311000233),(1270,463924643125338182),(1271,481939041164943371),(1272,788223397036744726),(1273,8412728721337704718481),(1274,1040450824826962066),(1275,8412557571358933221526),(1276,1044962120431968425),(1277,127007485812883),(1278,8117409665079062012051),(1279,8117414157133615882380),(1280,128106460790951),(1281,7637771781922016583734),(1282,1040428282691272873),(1283,1008925625757204537),(1284,114363102011527),(1285,10470252679),(1286,136904768684149),(1287,134702389682322),(1288,999917877820973194),(1289,9298167878296594546762),(1290,98416425255046),(1291,127008090218646),(1292,9224214310052397531275),(1293,127005875363990),(1294,788210208669253766),(1295,32439351566374),(1296,127008761307302),(1297,96768432914478),(1298,2089335797133173826439968242941962),(1299,15637250096),(1300,1876088),(1301,15369625702),(1302,3691372569),(1303,124808462950539),(1304,1582191371073917348503010435743750),(1305,29922832695026112912244742),(1306,1049465171914064022),(1307,127008760782983),(1308,68727597760568),(1309,1121523865866739916),(1310,12483526678),(1311,564568668182836511250916311197),(1312,564568668182818492454092210336),(1313,9335178522163913646253),(1314,108861718208595),(1315,139103993340111),(1316,63778855903282),(1317,9298285042264240914602),(1318,113259361722383),(1319,5301985302),(1320,1008892086827352125),(1321,1026919682966642856),(1322,75566534713545849337929884),(1323,53331616153614),(1324,7248609327),(1325,68723436568618),(1326,163425616307353245215308726278),(1327,837768498281513018),(1328,8412526042313250930856),(1329,56826413423925238221193362),(1330,842269349062525062),(1331,9224218816400871252141),(1332,9334894774494990540970),(1333,9224214306203972616334),(1334,66496823744058005491163275),(1335,134704335896755),(1336,1130531065322496166),(1337,1008908581582118970),(1338,58829241442374),(1339,58829241442318),(1340,109406709170190),(1341,8670987641421523443850),(1342,123314123386405014953541657),(1343,1134986279055695888),(1344,1035927977034801206),(1345,9335151508261589967020),(1346,9335178504020361101482),(1347,9224430507025579335855),(1348,9335178535359999344812),(1349,8191327261707488919698),(1350,127005875372207),(1351,100617126535337),(1352,1135044010731610279),(1353,1135044010731536551),(1354,481942341645951023),(1355,9039909001650465210507),(1356,130303873360038),(1357,66527702081584),(1358,66527702081583),(1359,96768768688143),(1360,1139547610761617589),(1361,58830046748698),(1362,69521425955103986492752072),(1363,136355079987368),(1364,1121523315976298665),(1365,1013423729169260689),(1366,114363102478478),(1367,9335151509361906786461),(1368,58830784872486),(1369,136355079921832),(1370,117112015798416),(1371,1135035757279961163),(1372,1121515066753458342),(1373,8597218688323234185422),(1374,96768768655499),(1375,16443400338),(1376,102266863780006),(1377,1013431976714764369),(1378,76473561155699287719903404),(1379,128104850071694),(1380,7248412689),(1381,927841585306673206),(1382,927841582420713487),(1383,15503646780),(1384,14832787611),(1385,16711803081),(1386,6510207053),(1387,58830852251686),(1388,18112901908010467452966108524538298402),(1389,8486502186283435081811),(1390,1121530459916198055),(1391,14462490573459618586630),(1392,1008919575893114961),(1393,1135044010865778838),(1394,1117021365884239977),(1395,1139547610493419733),(1396,1116991675178483832),(1397,58830449401898),(1398,2535548817784198423396314847182882),(1399,1139544860908814523),(1400,62871780364736984255660168),(1401,12282380441),(1402,122608029384762),(1403,123615100178949695544049670),(1404,9298276004824792498293),(1405,8412557571359201657000),(1406,1026919682631073959),(1407,1116978477884440669),(1408,8412728729584041926801),(1409,3689646078708750237710),(1410,66527634972742),(1411,75264118782191506042331286),(1412,66528238952504),(1413,1058449279075877039),(1414,6510313489),(1415,619038935314314707081465405594),(1416,6899906541816393212043),(1417,8412557571358731862166),(1418,8412557571358731853959),(1419,75565981270691241404899467),(1420,1139544861982556347),(1421,1062978719843836074),(1422,1126002723126591549),(1423,8388993053),(1424,846779546565165203),(1425,8670987630975357599883),(1426,9298285042264240955562),(1427,2028374673607142817089751238328326),(1428,12282380435),(1429,127005875388591),(1430,810742502202212376),(1431,100617059377302),(1432,9224218816400804126867),(1433,1026919682631098536),(1434,927840490828922958),(1435,8486430115490425069607),(1436,102266863665299),(1437,1008919573410086987),(1438,8633913996085943459883),(1439,1008905284121591904),(1440,544755279439118145865691332752),(1441,3959873561),(1442,62568515887658852229988495),(1443,12483526683),(1444,8634004068080235757582),(1445,1103507265045233832),(1446,1035926881885814886),(1447,463901001410535438),(1448,463901001410535441),(1449,9150620988537844391975),(1450,12683960337),(1451,43435675926575),(1452,136123914136696357036982884273683326713862),(1453,491567),(1454,4026982425),(1455,94018513068170),(1456,1008919572671488015),(1457,127005875363899),(1458,14942159963120948363279),(1459,3154296849),(1460,16711983320),(1461,70730646787499302584705038),(1462,842273747377504394),(1463,6936696433977169379421),(1464,70730351734161475378430087),(1465,58830784946218),(1466,9224218816401206624403),(1467,10847144907794660253719),(1468,9150625516330419536014),(1469,4612231013359954632752),(1470,2069053383298060412922936460328966),(1471,1058442681200550027),(1472,9224430507023834407051),(1473,932341891634380939),(1474,2535600814892773518725530872250402),(1475,14351864159359312551942),(1476,136905574064281),(1477,68726658187306),(1478,1013428677307007121),(1479,75264044999740254395662496),(1480,8389091378),(1481,8389091383),(1482,1013428677374115933),(1483,68917073752784907527233681),(1484,75264044999739703767072925),(1485,4027015223),(1486,91812912316438),(1487,96768768655375),(1488,792729753094307879),(1489,8389402641),(1490,14351864157160289263626),(1491,8412728726838752960665),(1492,12483518599),(1493,2028481146123219314910669719347234),(1494,13724936103170975105074),(1495,7248551953),(1496,3959832605),(1497,68917073743777711762178193),(1498,68010268667061703579771020),(1499,1117021358502240355),(1500,8412728729588269785233),(1501,6510215197),(1502,3691102215),(1503,8389091375),(1504,1135007168165773366),(1505,2028404386283927211470834052063238),(1506,1117021358502043723),(1507,68727262158908),(1508,481918149437308975),(1509,1135044010731528359),(1510,8194393093405079719267378466717730),(1511,68726658228266),(1512,136354945843407),(1513,20605488376131206670254114306051637282),(1514,936862535235256395),(1515,1548335),(1516,102266863779879),(1517,66527366348848),(1518,1393954483208407668336018004288269117213179938),(1519,136903693828144),(1520,5302083631),(1521,481918149437284378),(1522,127005875363889),(1523,127005875363866),(1524,9298212968724331462710),(1525,1135043453593067613),(1526,102266795638811),(1527,491537),(1528,66498483964537087903039633),(1529,1135007169977983024),(1530,619038935314314707081465405579),(1531,1171478),(1532,1135030261869453400),(1533,123315045737121698873409602),(1534,3154427921),(1535,1135009370343219258),(1536,96768164479022),(1537,3288653839),(1538,936862535503691847),(1539,3691323409),(1540,12282380314),(1541,932341341543014539),(1542,552187755378176438376726691979),(1543,9150620990736599302200),(1544,1058470170803527819),(1545,96768433111086),(1546,117269494108169190139822114),(1547,9224214305103185821742),(1548,932341341542989959),(1549,113259362132049),(1550,1058442131310518414),(1551,842269349196734606),(1552,93469629595694),(1553,9335110973667195592874),(1554,9187528012779088347305),(1555,8412526040113757782171),(1556,15905652784),(1557,9335061411529963667552),(1558,138550948364302),(1559,16980402398),(1560,819734303528853558),(1561,1139533315029967005),(1562,1121515066954801321),(1563,1116992772810154000),(1564,100615112966278),(1565,8228094636420958159018),(1566,58829174259726),(1567,927843781712404495),(1568,6979977263),(1569,1116992772810080272),(1570,8634085146072768577628),(1571,1134986277444886544),(1572,14831730762),(1573,12483526670),(1574,9150422813660022513722),(1575,1004401684494221390),(1576,9298275989428407902297),(1577,113259361722390),(1578,113260167028758),(1579,1135035762783133774),(1580,9298212968718291025980),(1581,576949881964397215745100406964),(1582,138550948364315),(1583,102264245444630),(1584,9150593986187239162008),(1585,124806851911818),(1586,136904768544919),(1587,9335065933273478963345),(1588,9298212957725321977899),(1589,75264635318068610969780430),(1590,11677589519),(1591,102264716001327),(1592,1008908581582143544),(1593,927825092632256536),(1594,1008906382290452540),(1595,127005875363993),(1596,66527366414392),(1597,8523422702080093708430),(1598,1035937327380496551),(1599,96218677297178),(1600,1053925882601431064),(1601,56825417187140971892138077),(1602,8633724813568867958800),(1603,7248412719),(1604,837755300987248698),(1605,9298276032309159985208),(1606,76171551075240812253520042),(1607,842273747645841542),(1608,9150625516330956480680),(1609,127005875372078),(1610,2109625644654627942976574546575431),(1611,1548305),(1612,927843783054589981),(1613,20771378199325900062912591993648807976),(1614,10402521105),(1615,896316941227991143),(1616,94012204007450),(1617,6752183927553227538483),(1618,11677589530),(1619,9150625516331157872815),(1620,12550856851),(1621,109409527980130),(1622,7181254691),(1623,127005875159086),(1624,127005874307095),(1625,8120557593),(1626,554660008236408864685138469000),(1627,3154460710),(1628,8671005655820032925834),(1629,932356183070220359),(1630,1269903),(1631,12148154542),(1632,68727262240828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2493993,get4 s2493993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2493993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e72661c0d7051d 0x2ee43f7879d8936 0x26061008980998b 0x2602663c1bb1831) (w 0x16dc54449818bca 0x94c1764cc98326 0x22f458c4ccb8496 0x1562195c5e30656)) (q (w 0x91c4ae4b19873a 0x58c079811e999b 0xca4530411f82c2 0x79c41f4ccf865a) (w 0x58417a804b003e 0xfd43264cd182be 0xd450a43f587f2 0xbd21fcc6710e2e))) (q (q (w 0x20fa669c127062e 0x74400d82130542 0x4341a080bd0216 0xc642f940bd82c6) (w 0x100c20487fa83a3 0xfb41c488868543 0x1224224438987d6 0x26c2201c4df11ee)) (q (w 0x2f419e44498932 0x9440478270817b 0xe245c64499957a 0x13e42708419012e) (w 0x1cfa1c4c4e10832 0x126c520483f85aa 0x1b1a4d8c41909c2 0x26c45c64a41916a)))) (q (q (q (w 0x22e645c8a409363 0x5d436486cf017d 0xcfc1a08963047a 0x27403b89f304a6) (w 0x106427083eb0712 0x17841d740bf9362 0xd242aa874c8713 0x2f0c0b049b1868a)) (q (w 0x3cc16782d1062a 0x27ce0b18341067e 0x2e9417983130c19 0x2e1c60a4a4182ba) (w 0x9d4520815f057e 0xeac101856884eb 0x21404482749483 0xd044f9831505a2))) (q (q (w 0xb9c19e49f3867e 0x2af60e481cf057a 0x13e220fc8af083d 0x19c25c6c4d502ce) (w 0x75e100824d03ae 0x30562fc88bd1875 0x25c0478a051971 0x32e60eb820104d2)) (q (w 0x335608c80a5022d 0x125624a849b0781 0x125a055c0af0155 0x125e55085b70afa) (w 0x335e3b58a570ebd 0xc3266cc103191d 0x200c3b2496d92da 0x2f1e1888bc69007))))) (q (q (q (q (w 0x2e3a66dc25b1101 0x2e3e467893502d2 0x13c609f84f112d5 0x134626885e31485) (w 0x1b52521c45b0c05 0x1b4a66ec1251492 0x33760af8cdd024a 0x1842dd4cdf8b4a)) (q (w 0x24b452c4061889e 0x338e2b8844099c3 0x33640ff82c504a1 0x339604e80e917ee) (w 0x203c12481df1365 0xb14143863d026a 0x392673ccd903fe 0x135c30181590056))) (q (q (w 0x33a641485dd0a92 0x33a44d784d9162d 0x63402b8a830b6a 0x267409c8879061a) (w 0x290a02bc5e31052 0x240c66e499d8bc6 0xa1c13985810dfa 0x17642d2882901d2)) (q (w 0x290c2c1896c9487 0x15c4ce85e301d2 0x3364672822d050e 0x309437e4057851a) (w 0x278c02b89bf0afa 0x26742ec85b50bba 0xc3202bc829050e 0x314a2c1c5e312a6)))) (q (q (q (w 0x15240f0835b078a 0x17417f887903be 0x17742da80570b06 0x3364074899d0bb2) (w 0x1d4a02bcce51052 0x17642378a4f09d6 0x3a4259844f00bb 0x39217fc05719ca)) (q (w 0x55c2ec810f089a 0xa1c146806102b2 0x1840348c5280c3 0xbfc67280e90272) (w 0x172087c05719b2 0x151c087882d19be 0x18f467280e904e6 0x14c202ec057050e))) (q (q (w 0x25e440f410f88c2 0x219c3af41579192 0x17642d2882d02ae 0x55e281853108ba) (w 0x55c09c806b00c1 0xbfc02e86fd1366 0x20a466c82c5050e 0x25b202bc05719ca)) (q (w 0x3a402b85e5040a 0x3a462a405799b2 0x4e4606405d99ca 0x113c02e8451115e) (w 0x336424485d90b76 0x178c4ac405d80ae 0x15e02b805d00c3 0x15a02ec83d11f5)))))) (q (q (q (q (q (w 0x25aa02bcce517ae 0x306c570406b8926 0x22c449d859682af 0x220a17fc35d19c2) (w 0x1ffa227ca21145e 0x19f22c1c05709c6 0x32d21e2c3c5135e 0x104e24489af0826)) (q (w 0x33822cbc4f51969 0xfc420c82ff09da 0x3fc20984630b2e 0x17431e85331052) (w 0x1a8217fc829078a 0x96c0b1807d190a 0x77c2a481e105fe 0x3364074828d1366))) (q (q (w 0x274143863d0a66 0x160c673805712e6 0xb1409a844f026a 0x15c271805719b2) (w 0x2c6a17fc2cb00af 0x29dc3b343c58402 0x1526133809c8827 0x1c8426f813f09a5)) (q (w 0x165e1bf866c8b07 0x22042ddc6730139 0x1064269463d99b6 0x163a336c16909be) (w 0x21ca339c37706f6 0x6bc10448838bc6 0xefc1f648af94c2 0x4740a943bf87de)))) (q (q (q (w 0x23ee04b83ec82a7 0xb1a4a9c5291219 0x98414742ff85fe 0x26760c98a6884c3) (w 0x2a1a0d9c1b305fd 0x124c57349b38bca 0x2fe0b580be8927 0x2062310c4e30c41)) (q (w 0x137c388481982ee 0x125e0cb84968e23 0x107a24ac49d0929 0x1c9c2c1441f86a2) (w 0x160e100824c893b 0x29524dfc5c10001 0x178c60a4a2f8bca 0x107e1aa841e9487))) (q (q (w 0x322a52ac0ff160d 0x12e443a4a618b82 0x2a1e1298b9e94d3 0xdac0058c7b1421) (w 0x2b860df8a21146e 0x207218dc31b0ae9 0x1fc34c45759806 0x12ac08e8b6e8d33)) (q (w 0xbfc5604ae78962 0x2c5e0d7809c960f 0x2a4a4a9c38b12a5 0x200c2904b1b831e) (w 0x4040c44b6f8eca 0x2c941264b9f8206 0x1540ad4bd790b6 0x1cfa02ac141027a))))) (q (q (q (q (w 0x281209ec6ad05c2 0x2724f5c9eb03be 0x4c43994c0d983e 0x309629485dc982b) (w 0x314e3598b430e69 0x2f5c2644c558e46 0x4404f44c98c02 0x24b458c4bd7801a)) (q (w 0x335a642c7530ece 0x2532645c75f156e 0x3fc5974cb58972 0x1f42597c4df0056) (w 0x1e6c3454cd784ca 0x20fc38e468b8ed2 0x104e20987528f37 0x44a41fc2d51371))) (q (q (w 0x12e43af411381f2 0x337603b87de99b3 0x1d0266fc0f901b1 0x204640886c7064a) (w 0x94202ac05502a9 0xb741a04b45968a 0x19340c2891119c3 0x315a672c65f0c96)) (q (w 0x339e2ca859107f6 0x183224cc2030931 0x73c2f98897042e 0x130a2f9c33f067a) (w 0x83440c4ce98706 0xbc617982f1009e 0x330210ac37d0429 0x10745c74ceb8b4e)))) (q (q (q (w 0x107c20d441d89a6 0x319c44f888a883f 0x106420f44d389aa 0x107e49a8711111a) (w 0x1f6a388c3910a95 0x1f6e40387cd00fe 0x222e346893d0e55 0x312a3edc1310fb5)) (q (w 0x1f6e44587db1312 0x1f6e3ed8c990d95 0x1f6c3f28c770e21 0x9b40c6825302da) (w 0x1c442ee47db815e 0x1f960dc8ac08e23 0xd542de818d0e22 0x2a2a388c26d0326))) (q (q (w 0x222e1288bd7157e 0x17744458a0110a5 0x86c3ed81670e22 0x10440c983550b7a) (w 0x13dc4f180af04da 0x178430084f50bfe 0x1c4611082250bf6 0x6341c889d91565)) (q (w 0x3a451e4391832a 0x10c3ec81670232 0x63412987b506de 0x178428189e3032a) (w 0xe44249845106a2 0x2bc55a85ff0e22 0x17ec30084f509ee 0x25f21b7c221044a))))))) (q (q (q (q (q (q (w 0x86c231803707ca 0x2bc55a85ff088a 0x17ec30084f509ee 0x9b41b78221044a) (w 0x180427a84f7015e 0xde11082250bf6 0xdbe395885d0f05 0xdc2deca3b0b79)) (q (w 0x1c441c881950326 0x17fc2fd860109ea 0x16f201bc221044a 0x1e0a2dec1950326) (w 0x14dc37f874f15b2 0x164c28685350a72 0x15bc46e47db8b2a 0x1bdc3be877f0c26))) (q (q (w 0x1f6c28681d50e96 0xcfc14d85950b26 0x16f421784930682 0xe4401b826d0fc2) (w 0x17fc10582530e22 0x2bc1f885e10a06 0x17ec30084f509ee 0x238a01bc221044a)) (q (w 0x13340ca87ef0716 0x1fba01bc5dd006e 0x1caa136c4d50da2 0x15ac1c8c7211632) (w 0x133618b86ca8927 0x288a2decbe10139 0x272368c0770116 0xffc56447119616)))) (q (q (q (w 0x227e64a851e9117 0x155246ec2e10d45 0x14821d9c3b30772 0x1cea471c1d50396) (w 0x1caa49ec73d0a02 0x7a43df49899502 0xe061c0843e93b3 0x190a21fc63703e5)) (q (w 0x109c575804f06c2 0xf7c1d983770852 0x29dc49485011546 0xeac4aa4643873a) (w 0xff61fe84ee9403 0x1564424856d0f01 0x96403e8b028ab3 0x1d9c4018a1284b3))) (q (q (w 0x1e0419286d29427 0x2a064b985029477 0x25b65ad831112d9 0x2a2e39a8bbf0ed5) (w 0x223a303c02f0c0d 0x343868103107a 0x2ad641489ae911f 0x1b7600580990db9)) (q (w 0x742564c4df1989 0x7464ad84ed0b16 0x1f4a444c18f1111 0x6ec5bc4ad984b6) (w 0x204419e4b8f946e 0xb7c2e48bdc992b 0xa545e645c985b6 0x1b342f4887097bb))))) (q (q (q (q (w 0x1edc14b8bcc90e3 0x169c2e68b090a82 0x15dc32585c90af2 0x1b04367883912f6) (w 0x2f362d3894d0d92 0x1b3436b847108ee 0x1b3443884e910e2 0x1672274c6d70b4e)) (q (w 0x184c3348199084e 0xa6c2bc88718f6e 0x1b04367883912f6 0x7542d3894d0d92) (w 0x169c3d785cf0b96 0xce42ca4c998dae 0x331629f837d0b9a 0x96440883c50d85))) (q (q (w 0x13fc26e816b0d0a 0x10c4351859d09be 0x33145e6842f08ea 0x11bc41c897b0ad6) (w 0x1b3c4a686d51932 0x169c2f486c90d82 0x1f8226ec4e90dae 0x14cc36984df1502)) (q (w 0x17ac36286f90dd2 0x256c19f885d0d8e 0x1a1412c82650d86 0x1b2436086cf02d6) (w 0x24ac25e8bfa8dd3 0x17ac37c853f0a82 0x150636486c10d9e 0x172c16d84bd0f6d)))) (q (q (q (w 0x137c27b846f0796 0x1b2436085410bde 0x13a426e86e90966 0x1b2a2a0c6d70b4e) (w 0x193420c83b512be 0x20dc48886850ca6 0x1b3c15987d919ae 0x11f423a86c90d82)) (q (w 0x13d41f885a71612 0x137425986a309be 0x150446e83cb08de 0x1f821dac4e90dae) (w 0x1f244b986c30a06 0x137c1da86c5192a 0x2c242e686d30a66 0x169c2f4854111ba))) (q (q (w 0x158a1dac4e90dae 0x2e9c27b4475991a 0x99434e447d89f2 0x13a601a871a89bb) (w 0x150651081bf1292 0x13ea361c3bf06b5 0xe1c47946e98912 0x1be65158ae0870f)) (q (w 0x1b0e1b58a2b0d85 0xe6433385ad1351 0xe7e1cf839d0c1e 0x5dc0bd8aeb0df5) (w 0x1d9c55187528ccf 0x57c03d8b8691bb 0x5a420f407b82c6 0x162c5c284ee883f)))))) (q (q (q (q (q (w 0x2ed40378ac491e7 0x13e449a841b09a6 0x2f0a037c4d509be 0x2c9458544d391c2) (w 0x11d62f2820108ea 0x13bc25a83f70c99 0x13e656a8a7d09d6 0x57a4a4c25719c1)) (q (w 0x1ef20fdc12b03f6 0xbc33843b98772 0x17944e247bd806a 0x132e1fd84ca9353) (w 0x22f610085e51179 0x6360c681db0411 0x20d2070c60101c1 0x922104c3ef00ca))) (q (q (w 0x2bdc53e4a8183c6 0x330414f833c958b 0x27e257bc9111256 0x10444f349f983be) (w 0x2a9e2448aa693cf 0x1eba585c5c50679 0x1af435b83c113d2 0xe9c3f686b913d3)) (q (w 0x1adc446848708de 0x2c9635884890902 0x4fc26f868111d1 0x1af424086b70d62) (w 0x8bc60946818912 0x66c1bb87db04a6 0x23a42aa81e30422 0xe5c44f855b0a42)))) (q (q (q (w 0x1ebc34085ab0b52 0x1ad435c85010a6a 0xec424486bd08de 0x1a0635d86b7111a) (w 0x12243edc50317a1 0x4fc59286b10d02 0x1a0624086b70d62 0x1204243846f13d1)) (q (w 0x21c24f4c4890d72 0x1932438c5a70432 0x21c44bd84bd1256 0x1ad435786a50536) (w 0x2f72438c53f03aa 0x12f42bc87b70c96 0x1a9443885f10bde 0x7542d386b50d5e))) (q (q (w 0x169c1e585cb0a7e 0x1adc44683b108de 0x1af44f4851b0a9e 0xf0435f45798912) (w 0x1adc24484810af2 0x1f8438a4579890e 0x14ac1ae8b57013a 0xf2c1ce85cb0a66)) (q (w 0x178c28186bf0b4e 0x122435e846f12b2 0x1ede34085790d76 0xffc3da835d14e9) (w 0x21bc50d871490e3 0x2d5c49a809d0d46 0x21c41ae845d0d06 0x223426f85030f6a))))) (q (q (q (q (w 0xe743db86ad0912 0x1adc2bc86bb0d02 0x107c3414487890e 0xc44488833e8f6f) (w 0xd7c2688a830c9a 0x169c2d488e90d7e 0x17443d7829f0b4a 0x11bc35a86af0d4a)) (q (w 0x1a0435b888d0762 0x140424486bd0a6a 0x15e435d84870d72 0x15c40f3855689a3) (w 0x23a41af864d0c26 0x1ebc14f88e30b52 0x140426886ad0ba2 0x1ad435786a50a6a))) (q (q (w 0x1adc44683b108de 0x1ae434085790d76 0x121e24486bd090e 0x134618883390a4d) (w 0x149e20f81230d45 0xcfc13286830f96 0x2b0a2bcc4df0d6e 0xce4351859509aa)) (q (w 0x1a0624384df062e 0x1aac3418527100d 0x1a0419f857904ca 0x137c35b85dd0a66) (w 0x9943db4527890e 0x1adc43783410d46 0x96465847b789be 0x1ae420f868300f6)))) (q (q (q (w 0xc5429a86a30c1a 0xb7c2bc8681062e 0x149c35e871505b6 0x1ad435786a50f6e) (w 0x256a03dc4df0d6e 0x15e4355452784ca 0x107c3518123100e 0x1afc18c85270d06)) (q (w 0x1ab426f86b700f6 0x15e64b986ba80f7 0x12cc03d84df10ea 0x14043c946818d7e) (w 0x614462847e8f6f 0x22c11e819d034a 0x1aec23a86a904b6 0x1ae428286b10f6e))) (q (q (w 0x233c1ba89e513c2 0xc9419183210d46 0x1abc35286bf0d02 0x121c26f86b70d6a) (w 0x11fa0d2c4b300f6 0x1ac44b1815f003e 0x12cc35a86a513c2 0x1adc3f78375090e)) (q (w 0x69426a86a3024a 0x137c3ff807a834b 0x9944408578864b 0x160c49786ba88ff) (w 0x1ac43518b1f013a 0x1064057841f014e 0x1ec35b847f0d06 0x13d41f883250d7e)))))))) (q (q (q (q (q (q (q (w 0x137c0d2848709ee 0x12d425b87fa80f7 0x1a3403f8720814f 0x1a7c03f875c815f) (w 0xc9628c8b4a834b 0x2f5223fc0ef00f5 0x29bc233448786ba 0x1a0626f86e88af3)) (q (w 0x1aa635180ef1479 0x2552374c9af121d 0x138c1b5865900c6 0x21243c1487193f6) (w 0xe5c3bf81e30402 0x138c1b6809b07de 0x21242748c189093 0x13a65d4809b0eee))) (q (q (w 0xb3412881ff0cb1 0x2ac44b987829093 0x24be06a846d06ba 0x30444aa838d0f05) (w 0x66c497865900c6 0x1dfc27185051092 0x300c1a0438d90e2 0x57c4b188498572)) (q (w 0x1dc41a835d1562 0x474100878312c6 0x1b5c396877f09c6 0x21c436e8659026e) (w 0x1dc1c6897c925f 0x334006811d02c2 0x27ec3bf40cd8a36 0x331c43840cd819a)))) (q (q (q (w 0x2ac44d98782871b 0x25540cd835d0a0a 0x1dfc04c806304a2 0x21c4274865890e3) (w 0x2dc460c438d871a 0x2fdc43644e98136 0x1404220855690e3 0x4bc14d856d0646)) (q (w 0x31fc19f87870f06 0x1dd42f185e50682 0x94c0e3822d05ca 0x34a49ac24b0efe) (w 0x92c129893505da 0x21b4605809b0cb2 0x24d606b88c285db 0x3a41768a71061e))) (q (q (w 0x33412581df10e2 0x302c436809b0cb2 0x2fac19886d685db 0x122c3b484eb12c6) (w 0x3bc35e811908de 0x9cc50a82c30192 0x66c03b80d3061e 0x26c32c80cd03b2)) (q (w 0x6bc3968c0b10da 0x99444041d985da 0x22cc1cb83e707e2 0x1e0c2808ab106ba) (w 0x18042f185e50f0e 0x66c0d8877f03b2 0x21b404b869f05da 0x301c202863c83b3))))) (q (q (q (q (w 0x1a7c2d685af0416 0xa2c04b859f15d2 0x1cb44be81c304e6 0x1dd43a78b21060e) (w 0x1e1c00681d90dfe 0x334280851b0bc6 0x333a176c5e50f06 0x258c36b833f04a6)) (q (w 0xf9e188877700ee 0x21ac4be828915d1 0x76428d82ed07ce 0xdac41a42ed801a) (w 0x7641f385e50c02 0xf9e176877f0022 0xf9c1838a151269 0x4400682ed0efe))) (q (q (w 0x230c01842ed819a 0x285406b8ae90442 0x34c1878915051a 0x3400880cd05da) (w 0x26c0c4403183b2 0x2ba4110886b1706 0xc40ec8915061a 0xc4271838c819b)) (q (w 0x13a432c40cd819a 0x25541cb88b285db 0x1dfc2808ab106ba 0x14ac55983ec871b) (w 0xe340ec850306d6 0xbb404c82510336 0x1e1c2f287830062 0xc606686010bc6)))) (q (q (q (w 0x33603b89651435 0x332a0ecca770f05 0xbb60068999036e 0x109426d888504a1) (w 0x18043c185010b46 0x1dfc176830d12a2 0x30ec43d42ed84e6 0x35c1468a150062)) (q (w 0xbb617686590516 0xcc42fa867f0dad 0x15542b587b70f0e 0xbb417c875d073a) (w 0x1dfc280859f0b4a 0x29ec3c182730062 0x1e0a176c5050062 0x178c2f287870f6e))) (q (q (w 0x1e0a17cc0310eba 0x1d743c387b708ea 0x2244b1438d8062 0x1554108842914ba) (w 0x14041ce8aeb0b46 0x1b5c0d78b230f06 0x1d3c1c6833110f2 0x1d7411682e50eee)) (q (w 0x286418680470a0a 0x1dfc018827305f2 0x27b453a42ed85da 0x297431a83610c8e) (w 0x7be1ce855b03de 0x1e0c2f187b70f0d 0x1dfc1768717061e 0x2ba2176c0310eba)))))) (q (q (q (q (q (w 0x178c48a830d065e 0xcb457f85f085f3 0x24541868ae90622 0x192a1c6c2f90f0e) (w 0xf7c1ed83b106ee 0x1f741cb83ad0b5a 0x8a61148221105e 0xf7c1bb802706c9)) (q (w 0x8a43c181d9073a 0xb4430681850c8a 0xb0c15e838d053e 0x1d7437f87750e9e) (w 0x9cc105851b0062 0x66c5358077061e 0x88412581b90e5a 0x29ac5744229861a))) (q (q (w 0x8042f2891503ae 0x2ba411487868497 0x80448a82ed05f2 0x286c4cc42298bca) (w 0xc3c04f8bd70f7a 0x9a412585e5061a 0xc411482ed140a 0x33450c42298402)) (q (w 0x1794176824b0452 0x1962066ccbd0402 0x762114c093011e 0x3343ae807707fe) (w 0x24a421884ea8497 0x4bc30280a70ff6 0xfcc1ef8161004e 0x1dc0ec816307ee)))) (q (q (q (w 0xe7437f87750e9e 0x2e43ae80cd0f06 0xbe6125869f0452 0x1dd43a7864306c9) (w 0xe741ef80270dfe 0xcc403743658eba 0xedc3fd84bd0f0e 0x18440b4865306ca)) (q (w 0x9c09786d70c0a 0xf7c0b0896306ee 0x1dd43a781d902c6 0x1e0c1ce87770dfe) (w 0x1da405c869f0eba 0x92c34f822905f2 0xc2a013c0cd00ee 0x15b43c385e3192e))) (q (q (w 0xb3449780970d3e 0x28843bf85010aae 0x91c04c809b0cb2 0x78c06687830a06) (w 0x5820ecc0270062 0x76413985a30952 0x28843bf85010ab6 0x91c0f1878300ee)) (q (w 0x33428180270062 0xbcc4a784ac804f 0xb7c4928b7a819b 0x1934488833b05b6) (w 0x8a660f8b1283b3 0x23243af8bbf0e65 0xb360fc84c88497 0xbe61348267001d))))) (q (q (q (q (w 0x26a21b2c08f0139 0xe742ac438d83fa 0x12fc2bb85ec875b 0xfce474873a87cf) (w 0x73c13f82cf05e1 0x23e04788da880b 0xc54177820d067d 0xb4416782b70c1a)) (q (w 0xf543dc875a85df 0x16442ca855300ee 0xd7412d8cb7047a 0x3fc248857887ab) (w 0x12f630087f715e6 0x4400689af0c41 0x136e628876a8993 0x155a274cb3b1425))) (q (q (w 0x1d643ad85538a02 0x15de16a85cc8ab3 0x201a2bcc4251341 0x1cea093c127062e) (w 0x2b5a2d7c73d1562 0x165c2c845f18a6a 0x77c0c645978b26 0x17842f183930a96)) (q (w 0x165403b883a831b 0x17842f1860116d6 0x1cec54a871c8727 0x101c5d545f58e7a) (w 0x13bc47084b50c6b 0x2aba31ec4eb1242 0x246c36285818b02 0x3bc2c08b2c8c87)))) (q (q (q (w 0x1e241ad86430d52 0x3152321c5e30f42 0x167456084a309d6 0x191e2f185a50b6e) (w 0x1d2c35c863d0e51 0x18f233fc6f70eda 0x1b0436286cf0d92 0x2eb231ec4bb0d46)) (q (w 0x26f456046a98cee 0x163444f46c98bc6 0x1c744da84071242 0x1cdc39d893d0d5a) (w 0x1f7627584ef076e 0x9fc2cf8b431901 0x101c2c3889e905f 0x26243238555136a))) (q (q (w 0x19fc417872b0e4a 0x13ac1db84b50fba 0x11bc2d28c5509de 0x1b242f184890922) (w 0xf5429146478bc2 0x178430081a30a42 0x148633f876487ab 0x96c1ae8393166d)) (q (w 0x1c8c49d8ad7136a 0x17d429083d50e56 0x175c299818d013a 0x124423785e30c8e) (w 0x28a42f084830912 0x1cca0c6c6c90b82 0x1c821c9c735136a 0x2d0c39143d5936a))))))) (q (q (q (q (q (q (w 0x178c23783930d66 0x94465f80b28a43 0x190c42a807703c6 0x18f403881310f9a) (w 0x13ac1f88c1b0976 0xe4c29083d509de 0xb422e835b0596 0x288428a85470ba6)) (q (w 0x120c0c6852d0a62 0x11bc24684910912 0xb62f085030bc6 0x11a2059c27f043d) (w 0x13ac391418d95a2 0x123623784b30912 0x1c9c3d9849f0e45 0x1484040872e8a43))) (q (q (w 0x1b14259848d0e5a 0x1c5424587228103 0x1b1423783cb11be 0x11bc46c448d8e5a) (w 0x1b1424587230c7b 0x147638a851c8c87 0x123439785e30c86 0x206040846f0e5a)) (q (w 0x1c8c246c63d0d89 0xf02040c0810912 0xf061aa834f0912 0x122424587150679) (w 0x1b1418b848d0e46 0x3182040c0810e3a 0x2394391448d869e 0x122c38a463d88de)))) (q (q (q (w 0xf2e23785c10796 0xf2e1e584890e59 0x1cb426a846f0a39 0x2041e5872f0912) (w 0x1ca44c48caa8a3b 0x2bc63d841107da 0x178c38e87cd00ee 0x120420f83c10a3a)) (q (w 0x1c9c244872d111a 0xf2c39784df0102 0x2bc1f88a768783 0x11f45c687eb0e56) (w 0xf040b384951592 0xf2c39784d509be 0xc2a1e0c0810e4e 0x44405843cb8552))) (q (q (w 0x1c44ff815b1406 0x26d445087210d1a 0x13ac1f884b30e26 0x11bc393848f09de) (w 0x4461e087230102 0x123403889c10e01 0x17e224ac33106aa 0x56c22680e5055e)) (q (w 0x20419885e313fe 0x178c0a683ca81cb 0x3a4250414d8662 0x5340aa811d02be) (w 0x39419889fd107a 0x112c43280810782 0x12cc040833115de 0x39424a89ae81cb))))) (q (q (q (q (w 0xf0404087270966 0xf04391846f09d6 0x27041e6870081cb 0x26bc24184d913c6) (w 0x64c5a0414d8662 0x14845778865055e 0xcc4072814d091a 0x2f041e080810e4e)) (q (w 0xf04391846f0222 0x167427f8bd081cb 0xc54309864d0866 0x16343948721067e) (w 0x1b7c39287af136a 0x13ac1db871d0e3e 0xdfc23783c10e46 0x1cb42e282df05b6))) (q (q (w 0x1934252833e8223 0xb7c2d484070c6a 0x1c942e885cb05b6 0x1cb438e871f0dbe) (w 0x11bc27784eb076e 0xd020a6c3c10e46 0x17143268315126e 0x5562d485ab1616)) (q (w 0xdfc0aa81110b9d 0x13bc27583b7029a 0x1c7c36f87250e5a 0x1c741e0872308de) (w 0x53c5d940e581ca 0x2a427e40e381c6 0x10602088cf00e2 0x1c445b80e30229)))) (q (q (q (w 0x38e0b48b968153 0x44639384df0782 0x44434682650fb1 0xffc49383dc822b) (w 0x133c5cc849d015e 0x1c9c08888e70d1a 0x28fc473414d8782 0x1c9c47f872109be)) (q (w 0x444346414f8a6a 0xf040a6872d029e 0x15b464d414d8e52 0xc8c23a872b1312) (w 0xb64383833f0e3a 0x994293834105ba 0x5a4355868d04b2 0x1c94397814d02ce))) (q (q (w 0x536282871f0dbe 0x53e1328bdf0fb1 0x13d4346816707e2 0x137c26a8c6709ee) (w 0x247a0a6c3c1029a 0x137c4f284f507e2 0xf0439381110d1a 0x53a088c721029a)) (q (w 0x13841e084f702ce 0x233c20c868d07e2 0x53e3938111082a 0x23540b384490229) (w 0x5341e0872709f6 0x446088814f09c2 0x2bb208ac0730e01 0x9b42ff414d83aa)))))) (q (q (q (q (q (w 0x56e0fb8b82829f 0xaf2136c7f918e1 0x1c721e5c2bf16ee 0xf0431e43cd8f9a) (w 0x105639389ae87bb 0x1b0c57080971861 0x146c393872109c6 0x140c1fd8355069e)) (q (w 0x11bc1e0872309de 0xdfc0aa89c2869f 0x17442e781d30426 0x1aac38a87d91226) (w 0x239425b872d091e 0x11bc27584ef082a 0x1c9c38f86df0e4a 0xf0439180810286))) (q (q (w 0x2040b280e482ab 0x3960aa83c1091a 0x1234277802b1862 0x5541e0872308de) (w 0x12d4251845286ff 0x13bc275855b0812 0x1cac38f87251312 0x1be41fe87208813)) (q (w 0x140c59e84090a36 0x2d542fd43fd8e0e 0x102626c85e10afa 0xff42718acd0f99) (w 0x1c1c1d883550812 0xec62e0871d0e5e 0xff61e083fb0e45 0x2cf41a789890ab5)))) (q (q (q (w 0x5541cb83a70e56 0x2cf42a9434f8e0e 0x1ca42b5857d0e56 0x1c841a787ed079e) (w 0x1a3403883f107fa 0x13641bf846f0762 0x554383872f0102 0x11bc27783c10e46)) (q (w 0x15521a7c3c10e46 0x1694275859d0946 0x1fb44c4872b0ad6 0x1c8c4ab89b50e42) (w 0xf1c1e1846f0782 0xcc42f185fb0afa 0x1cbc04084d9069e 0xe421a7c3dd02aa))) (q (q (w 0x290c2b5857d03c6 0x1cbc26c833113c6 0x20423784e311ca 0x2060aa83c10e46) (w 0x11bc04087ff1781 0x1caa040c3c10e46 0x138c3d2859b0ab6 0x1a3439082f70962)) (q (w 0x1e4042804b009a 0xdfe3e680770262 0x181427c82a11461 0x3b4075837f0c22) (w 0x13bc3e687a1096a 0x1c7c36f872509d6 0x5541e0872308de 0x20438e834f045a))))) (q (q (q (q (w 0x2ba1a7c4910d56 0x13bc1f880e507d6 0x20438e87cd00ee 0x11bc1a783c10e46) (w 0xe9e27183d48723 0xe5c15081fb0c09 0xe9c07283910d1a 0x1e841bf84b5003e)) (q (w 0xd3c27584ef0f9a 0x1c9423780810e3a 0xf04391871f0dbe 0x2b1c007408182aa) (w 0x1c844da872281cb 0xa8618a862682ab 0x1dea1a7cbeb0ed1 0xc4418c8317029e))) (q (q (w 0x53e28b851906a6 0x23a21bfc3110675 0x109c2cd81d906f2 0x12c425784bf0f5e) (w 0x17841cb870515f2 0x142428985630aca 0x2d343a486f30a2e 0x1ddc0cb8191032a)) (q (w 0x1dcc5ec85f083b3 0x1ddc179827b03b2 0x53c5a682f503c6 0x4c40ca81970322) (w 0xb2a0ecc5510e72 0x137c0c8846d18fa 0x1bd4102896c8723 0x10b41c880e90206)))) (q (q (q (w 0x17941e2809d1952 0x145c1ac835706a6 0x1ada0ecc51303b2 0x11bc24585d105c2) (w 0x1404474835d10a6 0xd6429a81d90ee6 0x2d3426f85510eee 0x7660cb8191032a)) (q (w 0x22c11e819b0a59 0x1d5a102c5150a26 0x27412d82051266 0x145428981d90fc2) (w 0x144c28a893283b3 0x122c5ca8aa2840b 0xb043c4815d02d6 0x1a643b98a7507e2))) (q (q (w 0x1c9c0c88197032a 0x1ce40a78b9a86a7 0x145c28983c5029f 0x15443e0835306af) (w 0x65c0c882050eae 0x14b40cd8727032a 0x144c28a81d90f3e 0x81628a85131346)) (q (w 0xb04074829d0f11 0x65c0c885510f82 0x1f0214ec727032a 0x6540c881971052) (w 0x81461e875686a7 0x1e7a102c76f1456 0x1dbc102877306ae 0x1ddc14e835d103a))))))))) (q (q (q (q (q (q (q (q (w 0x8160ec87271052 0x2be4584852d0edd 0x6441a985150a26 0x8140cd8195032e) (w 0x8160ec88290eee 0xa761a9884d0ff9 0x1c9c14e85e3029d 0x1f120a7c20503b2)) (q (w 0x1f8400081d98206 0x53c3b185150a26 0xa7631a84ec840b 0x313c3f884b312f1) (w 0x1d8c0ca8191032e 0x2c121a9c603029e 0x214c515877706ba 0x25e4237875716d2))) (q (q (w 0x53c3b1835909d6 0x8143e043578966 0x17fc188833d1052 0x64428b851906ae) (w 0x1dcc3008195032e 0x12b2102c3530bc2 0xe8c30281330852 0x6742ad860d030a)) (q (w 0x12cc0108b4d0a02 0x66c2ff87cf0a5a 0x8e41888313062a 0x27412d81e9067e) (w 0xd4c2f08773040a 0x145428485190a26 0x6443a486f30a2e 0x4ce39c8195032e)))) (q (q (q (w 0x1d8c0cec4b903a1 0x1ce40998705029e 0x4ce0cb8191032a 0x15b457b88d30985) (w 0x1d8c3a486f30a12 0x33a2102c263029e 0x25e44b4826315ee 0x1bcc284843b136a)) (q (w 0xd5e0a787630e92 0xd042c881d51255 0x142410284c3067e 0x15b446987490de6) (w 0x3392102c14f0ec6 0x225c19184390802 0x21d44a684eb09da 0x1d5c51588d3040a))) (q (q (w 0x1bcc284856d06ae 0x1dcc0a787630e92 0x4cc28b8513078a 0x1fc424f8b6886b3) (w 0x17041ac877b0bc6 0xd66099814f0ec6 0xd4e09985e306a5 0x1d5c51582051325)) (q (w 0x1ddc1a9870506ae 0x144c1e2877306b2 0x6540cb81910a2e 0x1c344df41338266) (w 0x176c49987770f82 0x25e42378757189e 0x145428c851309d6 0x6443e4814f0ec6))))) (q (q (q (q (w 0x4cc04e8195032e 0x1644203814c8323 0x1bcc28485eb190e 0x96c0a787630e92) (w 0x4cc04e87c916b6 0x17fc3bd414d8322 0xc440c884b3029a 0x1464099809d16b6)) (q (w 0x9745a841338a2e 0x53e0998ac8829b 0x3a45fb84e307dd 0x4d609a83ee8323) (w 0x210411882d90681 0x25240fd855b010e 0xeac34e850102c6 0x1a4434180170d36))) (q (q (w 0x6565b383970d2e 0xc4402e89130d3d 0x2ff43418c5f060e 0x18c227819b058a) (w 0x6440ca862100ca 0x34422c870d01fe 0x111c09f419581d2 0x12cc573815902e6)) (q (w 0x109425884ab168e 0xcfc18883070266 0x94416283ed00b2 0x194031824d04a6) (w 0x34422c870d143a 0xe5c07f8195013a 0x30e202cc4e30322 0x1c34068805900be)))) (q (q (q (w 0x310202cc19108b2 0x200c00085db0a66 0xb1c04e82730b46 0x138c2128251089e) (w 0x11141f884590e1a 0x1d9429a8b6e832b 0x24342ed80010ed2 0x17645e841978336)) (q (w 0x1c342718195032e 0x105c281844508b2 0x138c1f684190f76 0x1941d580590122) (w 0x1c3461c81330322 0x1cd202cc0d108b2 0x117c02c41918f42 0x6560b28a6c80b3))) (q (q (w 0x106412d807d1885 0x1a6c54a869c832f 0x23b430342058d1a 0x89c51e425d8972) (w 0x3a43de814102e6 0x50606881050016 0x50404e897318dd 0x110c223835500b2)) (q (w 0x138c22c845f10a6 0x89e27189728283 0x27450087a10dc9 0x3f4271822718be) (w 0x117c06880e90282 0x1dc41d858e8283 0x19640b1856b0a6a 0x60c2f0896b0ac6)))))) (q (q (q (q (q (w 0x15a41cb84aa844f 0x12e43d086e50bca 0x1bc45a682270fce 0x60c0c4818b0c42) (w 0x3a407e8b5f030e 0x117c42980d1084a 0x3172113c4e308b2 0x644074815f04ba)) (q (w 0x89c082897301d2 0x97627180d100b2 0x13bc3d087ff1899 0x6421a9c4e301d2) (w 0x9744b583530ffe 0x89c0828a0907e2 0x214c068805901d2 0x504271845908be))) (q (q (w 0x117c271814112ea 0x195c0a680168283 0x217c2ad40178dc2 0x6463d0871c829b) (w 0x6443d0879b13e1 0x6fe0df81c48323 0x6fc36e87f717a1 0x18c0ca8a3d006a)) (q (w 0x23c4211809107de 0x3a45088035020a 0x140c0688abf00b2 0x110c22383550282) (w 0x138c22c845f10a6 0x2461048250806b 0x65451e41bf8132 0x18c1f741c598be)))) (q (q (q (w 0x6fc04e81c500b6 0x344074800b020a 0x117c4298443088e 0x50401a84e308b2) (w 0x1404431405b80b2 0x18e33186570dca 0xfba0dfc90b18b9 0x1b820e2c4e3005e)) (q (w 0x16c1d781c500c6 0x214c1aa80d1084a 0x2884271845908be 0x1640a08503006a) (w 0xd541d7813480b7 0x138c22c845f10a6 0x12aa09ac14100c7 0x178c4cd41c5905a))) (q (q (w 0x4741cb8065038a 0x58c03b83ef02be 0x14cc2ed8c36838b 0x229444d82050582) (w 0x47403e81c5032a 0x41404e815f02c6 0x16c09a800b0dba 0x111c22180351442)) (q (w 0x3a44298abf0a06 0x138c02c80d1084a 0xd60a0845f08b2 0x13d202dcc690f31) (w 0x11642718135912a 0x150a0a0c0d1006a 0x50420883e30236 0xcc0bf81890306))))) (q (q (q (q (w 0xd422c80d1005e 0x1f044f8403380c6 0x1b8400b85d9013a 0x61c0c4818b0c42) (w 0x16406880e902fe 0x4fc222841908b2 0xcc01a84e307da 0x180a00bc13308be)) (q (w 0xfbc27182510abe 0x96c3ec411b89c6 0x3f408d809d11ea 0xfb409f8445002e) (w 0x16436d80630066 0x4cc01a845f09c6 0x2740cb8162802f 0x34402c80e9026a))) (q (q (w 0x1742718459006a 0x1b740c8403381a2 0x111428187f717a2 0x25541f68065027e) (w 0x4140198a010132 0x117c01a80170016 0x344074805909c6 0x12143dc40178266)) (q (w 0xce09984e308ba 0xd6a01ac133083d 0x4cc3f740598266 0x196099848e80c7) (w 0x19d2068c1330cc9 0x4cc09f40fd8266 0x4d6099888c8237 0x1ee209fc1330f69)))) (q (q (q (w 0x4cc44841418266 0x56099801482ff 0xc72009c1330025 0x4cc26b41878266) (w 0x656099871a8323 0x1bf20cbc1330f29 0x4cc22a41c58266 0x89e099841a840b)) (q (w 0x2bea128c133110d 0x4cc587425d8266 0xd4e0998b14863b 0x2c021abc1331771) (w 0x4cc61343598266 0xe460998b3286b7 0x233a1d3c1331295 0x4cc4fb43ab8266))) (q (q (w 0x3e099800e875f 0x2fa1d8c133199d 0x4cc52940bf8266 0xf0e09987ba8783) (w 0x19b21e2c13317e9 0x4cc45743c78266 0xf560998afc879f 0x10721eec13309e1)) (q (w 0x4cc2a043e38266 0xff6099847c87d7 0xbe2037c13300dd 0x4cc11442f98266) (w 0x102609986e88453 0x102208c1330991 0x4cc05440418266 0x38e09980e28153))))))) (q (q (q (q (q (q (w 0x8aa072c13301c9 0xe04086413384ce 0xbfa085c3b70216 0xd02115c19306a6) (w 0xd244a143538572 0x5c50b4381868e 0x2a7c1ef43b7923a 0xd141a1855b03c6)) (q (w 0xd0c5ab44158692 0xd244314417868a 0x1076398841b868e 0xc644dc840512b5) (w 0xd1c1a2897e883f 0x10ee20b87428847 0x110e1a383451151 0x11261a4834310ad))) (q (q (w 0xc4431182d10675 0x170447585f70cee 0x96c1a586e70e8e 0x168c13b859d0b4a) (w 0xd2e3a883470692 0x1d3c16a8b1d0675 0x15ac3a885e30696 0x168c2aa88b304e6)) (q (w 0xd142ad81e303ca 0xcee12d83470692 0x16742d28c490bf1 0x17941a38349068a) (w 0xb541c0875106fe 0x1aba1a5c25b0e9e 0x1d2c1db8491145a 0x1c2c20b87430892)))) (q (q (q (w 0x1c2c19d874d0696 0xd2e107870e8677 0xeda19dc33b0839 0x338c2ad437f8912) (w 0x138c4b9874d1362 0x147c2d1853904ee 0xd241a2834305ca 0x8b41a380050e8e)) (q (w 0x163a5841d0676 0x1dc2c386711361 0x14941ef83d90336 0xd241a283430a3e) (w 0x143a1874b0676 0x250438b4005883a 0x4a1c0c347068a 0x302c2f1899d150a))) (q (q (w 0x331c45986410ea2 0xe043a6855b03c6 0x141598349068a 0x9cc2d140138676) (w 0x10741a383490026 0x1abc5a187308027 0xcec0cb803307f2 0x144fd83b70022)) (q (w 0x1d144f381348703 0xe0404b86911142 0x11bc1b584e30676 0x1aba09ac005076e) (w 0x104424883bf19ba 0xdac09a850305ae 0x1400984e3076e 0xf541958750800b))))) (q (q (q (q (w 0x22cc2b581e304d2 0x26c42ad8415029a 0x1a4460f83490e9a 0x106c39883d907fe) (w 0x1d0c1ef80770676 0x25cc1a28343000a 0x106c3a2873109be 0xd0c00287430f1a)) (q (w 0xd242d14005868a 0x4d61398013868e 0x5363a887ff0e61 0xd0c271878d0e85) (w 0x4a16bc745068a 0xbfc398432b9946 0x66c009833f05d2 0xd24002871f0a4a))) (q (q (w 0x1c2a19dc74b0686 0xcec1298233049e 0x40c0cd89bf0e9e 0x58c0af80770a4a) (w 0x1438f83490686 0x3a416b874b0e8a 0xd241a1874b0656 0x1cc216bc0050e3e)) (q (w 0x1e840a6432b8846 0x1d1407484e30886 0x53443b8012829b 0x53621d80050e3e) (w 0x58a19dcc631435 0x1e321c0c341150e 0xd163a283450686 0x53438581350fe9)))) (q (q (q (w 0x4d6002871f05ae 0x1dc510844f18c5 0x1d0c09a80e902c6 0x53438581b9068a) (w 0x4d616b80050e3e 0xdac1db84810281 0x32cc357414189c2 0xedc244848b0e9e)) (q (w 0x1c2c09a84170e86 0x1d3c24485d4829b 0x16943c8853311d2 0xd1c1a483430b3a) (w 0x4d60a6874b026a 0x14943c881cd0351 0x1400183490686 0x1d2a001c135045a))) (q (q (w 0x18e431780031656 0x16741398299050a 0xd1c00383490026 0xb9409a80050e3e) (w 0x6cc1c840038656 0x4bc0b040058456 0x3ac0904007810a 0xca45ba40138006)) (q (w 0x4d62f285028243 0x168a0a6c66f0d65 0x31b20d9c51f119a 0x73603b86ed143a) (w 0x70e33881d70385 0x3a115c08b166d 0x8040eb8a6b122a 0xb5e2d38cb48533)))))) (q (q (q (q (q (w 0x12ec14ec0030539 0xcae12f8263064e 0x2c0a1a1c7090f91 0x8f40ba83530e4a) (w 0xd160018a4f0116 0x65a1a1c34304b6 0x4840e2434781d2 0xc2c1868a6b14ca)) (q (w 0x147c1bc85ca8693 0x1b4411b43f98a76 0xcfc17a825303c6 0x29a17ac3170246) (w 0x13ac1fb8007174a 0x28621fbc00309de 0x10463008a7b10b2 0x139c053837914e9))) (q (q (w 0x76c17f44158006 0x12445e844178bba 0xcb41c6441b876e 0x75c65c8bd6871b) (w 0x2a602080a8883b 0x2d21d5c49b0755 0x106405f80b70082 0x2de1d583fc8083)) (q (w 0x13ec27b84cf0235 0x1f2a05bc167016e 0x137c01a40bf8632 0x46e0018840806b) (w 0x183a1d5c0030c15 0xc30843fd8006 0x10ee001898e8847 0x192a1a6c0030699)))) (q (q (q (w 0xc3fd44438006 0x112e001864c8893 0x1812226c0030c49 0xc304444f8006) (w 0x115600188c488a7 0x297222cc0030fe5 0xc512445d8006 0x11f60018b5888bf)) (q (w 0x2d92240c0030985 0xc5d244858006 0x123e0018b86891b 0x4ea24ac0030af5) (w 0xc581413b8006 0x12760018a7c8937 0x9d224fc00319a1 0xc08f42758006))) (q (q (w 0x2f600180bc823f 0x197a250c00313e5 0xc1fa44a58006 0x130e0018a3087eb) (w 0x852264c0030c69 0xc12c42158006 0x135e00185c884b3 0x134a270c00309f1)) (q (w 0xc1cf44d38006 0x139e00188f2873f 0x7ba004c0030011 0xc57641ef8006) (w 0x29e00180a689e3 0x42a27cc0031589 0x1ea419e40038006 0x13ee26f88aa8217))))) (q (q (q (q (w 0xa6227ec4df18cd 0x137c0c342998bca 0xe360c9838c830f 0x13bc27684b70939) (w 0x144e4fa83b68a13 0xbae0b082eb067d 0xcfc19e8265186d 0x7dc11180668a2b)) (q (w 0x1cf441f878280cf 0x6520fbc7850e56 0x84422e42238136 0x8461ce8aeb0aaa) (w 0x183228bc1310495 0xcfc1a0832305be 0xbc3e24519906e 0x57c16e84d2805f))) (q (q (w 0xc5435f87790e06 0x11540c244d392b6 0x57c16e851d8646 0x1cdc37186ad0e82) (w 0xcfc1a0829b09a6 0x3a412782530032 0xbc33887c501f6 0x17844ac402f836e)) (q (w 0x40c0ca402f805e 0x134e1d089ee832b 0x16c406d82790549 0x113430f831305b6) (w 0x36e0d4862d08a6 0x206213cc48d0c19 0x1f3418a82a58096 0xb4413f82f310aa)))) (q (q (q (w 0x4bc001444d859e 0x1f7c27584ef0036 0xe077810d02be 0x2c6200dc44f0c19) (w 0x1364204410d8ada 0x2e02070c33301c2 0x88418643338c02 0x286a10dc6010436)) (q (w 0x12c261410f821e 0x136624680a68813 0x1c0c3bc8007098e 0x251c18545218972) (w 0xcfa29dc64f0d96 0x13ac276833d042a 0x17c19d4215824a 0x7e454c880f0ace))) (q (q (w 0x126202fc1b90c02 0x286c2308c6313f2 0x14140dc8503151a 0x17e282850300be) (w 0x43a0e8c1d10e65 0xb22087c05f0372 0x14cc13985dd08b6 0x1d6c2808ad70b3e)) (q (w 0x2b7454985a50afe 0x64c27187590336 0x2e7a0fcc193160e 0x64c1658ac10c52) (w 0x1d6c2bf82cc8677 0x1d7419d819b0be2 0x43c3ac805f03f2 0x94c61441f989c6)))))))) (q (q (q (q (q (q (w 0x1d6c10183330ac6 0xb3630085350be2 0x1d7c66c8a9703a1 0xb343ae89bd15ba) (w 0x6dc1ea82890dda 0x137c3a9819b035e 0x138c087875900be 0x205c60a405f83f2)) (q (w 0x28540b1815f00ee 0xb2c16380e90206 0x1d7a02fc4e300be 0x7d44ce89c5178e) (w 0x274c2d0410f8326 0x1ccc3d0827f01d2 0x12444a985a5021e 0x1c8430087e30fee))) (q (q (w 0x138c26f875300be 0x57c08e821c83a3 0x1ac45a180ef15ea 0x138c02f872103a2) (w 0x3bc16982c083f3 0x1d7c66c8866843b 0x16941ea890f117a 0x1f8c3fb849103b6)) (q (w 0x66c390821d0d62 0x138c26f875300be 0x113c17741f983f2 0x215400f80f10096) (w 0x305450f87cd0f42 0x87637587550e66 0x11dc23889110895 0x158442e87d7052e)))) (q (q (q (w 0x1bac3aa8709098a 0x130a160c75d0e42 0x2c3425782cb809a 0x7e43e182c0859b) (w 0x66c26f8753043a 0xb06271805f0e42 0x47418583110989 0x18040fc875d0582)) (q (w 0x17c390819b043a 0x49416641f989c6 0x1bac36588510976 0x7440ed8324843b) (w 0x1ac438487e30fee 0x9cc16182bd01de 0x17c390819b03f2 0x78408941d189c6))) (q (q (w 0x43c62780e517ae 0x1fdc2d282ab141e 0x1d4c30087090fc6 0x2922089c4df09c6) (w 0x18c40c281ab0546 0x97c3ad816108aa 0xcf44c08c0304c6 0x9cc08982bd0682)) (q (w 0x3c410e86eb0eaa 0x8b402f872101e6 0x78627184df0ea6 0x300c15c810b02c1) (w 0x24c4a3410b86a6 0x94c188824f0616 0x1eac1a0833d0d26 0xdc4481853a8127))))) (q (q (q (q (w 0x10443ad8ad70eb2 0x1694087859f09fe 0x1f8c3fb84910a66 0x42c04982b70e12) (w 0x3c410e814303c2 0x137c3a9860101e6 0x138c02f8721045a 0x44c422409383a2)) (q (w 0x1b2c1298381067e 0x1dc08e8125049e 0x1804049816302be 0x24e0e8805f09c6) (w 0x1dc12782531241 0x1c8404986b10fbe 0x24e0e884e300be 0x1f3442a807710bd))) (q (q (w 0x7440498733182a 0x17e271805f0e42 0x13ac049c407014d 0x4c27c844f0a12) (w 0x1d540af87c301d6 0x1d54049410b8dd6 0x13ac200849c8127 0x113c21185090126)) (q (w 0x21c041810b0256 0x126a049c6eb0eaa 0x1d54049810b84b6 0x27401586b10dd6) (w 0x137c271875300be 0x2b0422d8ab880bf 0x224095844e8127 0x1c009816302be)))) (q (q (q (w 0x5ec4b386fe8027 0x1384224801302f2 0x11cc23d846f15aa 0x224004401388f2) (w 0x43e00381630f42 0x44e286850f11ad 0x4e02f89b50026 0x16cc16c82a30679)) (q (w 0x286c17f809283a3 0x137c01580938372 0x1a9435a810a83c3 0x27402f808b0026) (w 0xf7a0f0c1e10126 0x30d20fcc08906c2 0x30cc596421d882e 0x25ac10e837500b2))) (q (q (w 0x12d423786a3094a 0x25e44da89bd1776 0x2b544e786bf07f6 0x17210ec5c10d6a) (w 0x124430d84691202 0xac07f87c70fc6 0x137c27181e1043a 0x24f202ec01300be)) (q (w 0x9345bf8b471942 0x29405681650452 0x111c08b81190086 0x168c2168c3906a2) (w 0x10e3e384251202 0xaa461c83a70521 0xd4415380c901ce 0x9cc021846906e6)))))) (q (q (q (q (q (w 0xac2718af30f8e 0x10e59780ff09be 0x10c26f8c770055 0x2c22021c05f136e) (w 0x1f4448885ab05b6 0x26d4238844b07f6 0x2b5435286b50d72 0x1f42052c6bd098e)) (q (w 0x2941fd89b517ca 0x17402186bd00be 0x22c085405d8026 0x1a9402e809d014b) (w 0x4c02f80430d6a 0x243c07285dc8087 0x131c35d86bd13b6 0x27403b8449082a))) (q (q (w 0x57c4648161091a 0x1c56a86a50d6a 0x1a8c23784370966 0x113c053405d8976) (w 0xf641ed802306f2 0x174056c12b094e 0x242c27684ef0d7e 0x1ad4352800707f6)) (q (w 0x1c056405d8d56 0x13bc276805f015b 0x45c0b2882c81cf 0x1fdc07282af121e) (w 0x39626f802b0fc6 0x23ac0cc88490a45 0xde41c183d90946 0x242c0538415098e)))) (q (q (q (w 0x108c22786690cf6 0x58407980f1010a 0x10dc02f80e702be 0x124a053c4ef09da) (w 0x290c2fd81e30402 0x39e25986010e26 0x168208cc4530775 0x30421482f310c2)) (q (w 0x224073871d0232 0x2b4397815f02c2 0x1804053890b000e 0x4c021805d0056) (w 0x13bc26f84e300be 0x1bfa053c4ed0966 0x167c2e385a50fee 0x5d40bd86df057a))) (q (q (w 0x44c05340e782f2 0x10c02e84ef01ce 0x462009c05f0026 0x1c3e687a10112) (w 0x17c1fd80128087 0xfdc23884488027 0x1b4202ec007091a 0x29e0b0885503c6)) (q (w 0x29e05382530941 0x39e09887610dde 0x1d9419284d10ed1 0x1dac50d82c901c2) (w 0x256c1a080e90d9a 0x18043d082f50f96 0x17c07387230262 0x99c26f8013167e))))) (w 0x39c39182530816 0x4c26f805f0e6a 0x1c3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150621010532305518689),(1,30226724555063586246115353),(2,9187320822454533054599),(3,647179),(4,143617366974359995321851920390),(7,810744151738220686),(9,1826913),(10,98967590600851),(11,14161666199),(13,247603725516224686323537100806),(19,1116995523670302840),(21,123160269013145),(22,1139548711145906342),(23,1058469619772547207),(24,9150517408498885935224),(25,977394928861765774),(26,15100780689),(27,9335174021313803460781),(31,549956122638183637055299689040324820525090),(32,68009715026031669142495374),(33,2914851305713219862546),(42,66497856892333821558685842),(43,1121499123834839191),(44,14228750536),(45,9298212957725321977873),(46,2454419179369075250884158616256535),(47,1826894),(48,16980385979),(49,139103322218696),(50,14564294809),(51,61057284826165919385501835),(53,139104932864213),(55,76473192180265072360398993),(58,100610615935023),(61,15100739608),(64,14564114486),(71,61057211016662830317445259),(72,70730351734178520023482510),(73,1121523315775037615),(78,1425454),(82,54980883374114),(83,3689704631551756877850),(84,68007981018575742337949837),(85,66498631664601462463430801),(86,247617327739696971799891034139),(87,927841588460568591),(89,481917599413035034),(91,1013431975841865881),(93,2515288692006767599849477475942428),(94,30226392369542974757060618),(95,100613703032858),(99,824241199140651034),(102,563000534983204890),(104,1013425378772484246),(105,1126003273486385299),(109,11053721273032683642795678513014332971750082560006),(111,671779),(112,1004404983364706449),(113,1013431976445845649),(114,5050872177855127843450018191229021),(115,1008859098391207991),(122,8486502186283435180166),(126,1013423729303707798),(131,1135030259520807008),(132,8120508433),(133,54978735783950),(134,68726658031658),(135,23878277419964107283677202),(136,123707273224246),(137,6778789967),(138,4462655061344409536269463927890072),(140,16321753051493542756696070),(141,264949393471234821048244518918),(143,1842002486446235662),(144,9224214309501433757843),(147,3959873565),(153,8707705472140105195665),(154,16846184635),(157,15052993577442286829597),(158,1116994972370288697),(159,1117019716349132998),(160,127008694198414),(162,256731570193645609),(163,12282175539),(164,69521019991610430659412102),(165,8120623151),(166,1008889885857603610),(167,139103321661585),(169,8117288054694178029595),(170,1008919578443186230),(171,123159127916625),(173,932341891634405515),(183,554660008236503444125805297800),(184,1135043453592666141),(190,91819019944070),(191,136904298930380),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,1139547610023592096),(196,95117554827398),(197,99515601338502),(198,995414278193504406),(200,139103053611165),(202,113811735560327),(203,127007485771918),(206,8389402683),(207,544992186337779753),(210,1117005966950203407),(212,10846928735012546469894),(213,10847144907794660253702),(214,16949685328359529442341665865445228578),(217,7969669036968149532722),(218,1040455771018895529),(222,127005875183751),(223,1135009367188963355),(224,1035923583082487942),(225,71032878246906568029356166),(226,98968060395688),(230,927821796849270799),(232,13724936103172250435609),(235,1058448728514699406),(236,12282355847),(247,1193230081073897596169519801971692696416436234),(248,10994736874783114616842),(249,10994736881380184383498),(251,9298276034512546087018),(252,56630151036935),(253,606227),(258,119311173279886),(259,3154403342),(260,8634076139426088837262),(264,264948790004498734957665009670),(266,3689785714487326949405),(269,1004405533120503962),(271,481917599077490714),(273,113811198754951),(275,123709286916241),(277,8486430115488344629263),(283,3959660558),(287,463901001343385614),(293,1135020368277659674),(296,121510599155912),(298,12281413691),(300,54978735783953),(302,842273747646120104),(304,9335178522162370076818),(310,9150593969143265067104),(311,16711876713),(314,2028387053914156230609478617219078),(316,247604632505755320172889169930),(318,14228807835),(322,11289668611578937106450),(324,12282405011),(327,100067639189650),(332,1058448728514576526),(334,30226724573093377717182498),(336,168799994562910239596414903790239901614114),(338,262473513392659557448776220687),(357,193141315184890684246576979974),(363,68727597785185),(369,614054529363309102598229131288),(373,32438814629902),(374,74961887160650264221007992),(375,960671695807917995166426939415),(376,2150183024130998385228195511517224),(380,810745251450986638),(383,136901748514982),(397,563013732276854829),(398,75564763632450092364177562),(403,2515266397298923014271456770277404),(405,2515266408180214662035046272475170),(417,136353267761199),(418,100060860121135),(419,127007485706263),(420,5071067922891428093070946549743750),(421,2150183024433192946639856491315210),(422,1805998431794724936),(423,1135043460572577885),(425,30239791308823),(427,1013431976714248337),(428,1013431972486389905),(429,810742502202245275),(433,1468216364308684806),(434,79724190720046),(436,127008492945609),(439,1117021362663014448),(440,127008761045127),(447,136904701649103),(448,96218407960598),(451,8486502191785020367054),(452,1139548708125892746),(454,1058448728984494237),(455,16711819465),(456,98967590625448),(457,1008919578711621690),(458,128103306305670),(460,247613398214211335395356065798),(463,20771256487531676735806756017280270342),(466,12175328513094859710474),(469,1787947744971800582),(470,1135033557115854890),(471,842273747377684630),(472,6973711529761297465501),(473,58830449418317),(474,136349911851036),(475,15503917263),(476,2515288693821595278891962281033762),(478,6510190640),(479,999912930488664206),(480,98967926169768),(481,116562259992721),(482,75564763632450092364177547),(483,1121520016166199441),(485,88859811129698100147765288),(486,102266795638798),(487,70729023460508926341406892),(490,98967590600871),(494,1139547610023600335),(496,6510280777),(497,9187491980680044454033),(499,8389558349),(501,8523413689381267292328),(505,8486340009964115378234),(506,1837523629186359375),(507,30226724555076230629834775),(508,544999333499256905),(510,1823976541990764550),(513,9187514500330670375112),(514,262473513687866016570915823662),(516,193132550362018013742803050502),(517,102266863739049),(520,71032730835096759883448495),(521,8634085146068741914638),(522,117269752556264099083395151),(525,127008761307289),(526,8670897558982810214547),(527,4612163454967430438958),(528,8302034748298876829840),(529,1841990940500246534),(533,76169927239274392038522930),(541,2515318404382648894073937710415944),(543,14905446625006609326090),(544,247605539200129040543652315146),(545,1824012830304206920),(548,1747451636638908488),(549,1837523629186318408),(550,32040223834346132827652122),(551,1751918947952836614),(553,1769933346462318598),(556,1842004685469474822),(558,17531121683048928624328710),(559,255045873156951779398740230154),(562,1139544861982818352),(570,1135036313881764015),(574,16616587303057544092882480982233595910),(575,123705259122711),(576,15053106169082507141192),(578,1823983689890152463),(579,936862531476611143),(582,1751930493898776586),(583,1751932692922064902),(586,37480722275694266527842348),(587,76473745627647470988599449),(589,450386354170511374),(591,2170465433734650055646644197867538),(592,3689704631551756992546),(594,36271464338120168576712728),(606,1130540408151400601),(609,193132550029904561722414415878),(610,8120664119),(611,66526963687497),(612,30226724537062931430776866),(613,68725986943005),(614,927827290380279867),(617,481939041500487691),(619,2535600817008504383525471132262434),(620,247617327739620396859310399498),(621,9298276029012705771609),(622,128652524994609),(624,1837523630058758169),(627,309521583849215497080444092450),(628,76170960747899207499472992),(632,309515236545922659105659748386),(633,1135041811171410055),(636,2028481147634191950828891317288966),(637,136904298872982),(638,1139534415279661201),(641,1917155),(642,1884387),(643,8670969628123867521163),(649,127007485771922),(650,136351656837180),(651,1135020368277757999),(652,14315236417679198126114),(654,309515235217572420619851751430),(656,76166791184687772165660695),(659,8389091345),(663,1121523314097250473),(670,9335174016363987919014),(676,97318390079534),(677,128108541313192),(678,1117019716348870822),(681,59380809392170),(684,8634112167667311427626),(688,66526963761208),(698,544992184458682383),(699,66528238960695),(700,116005658026043),(704,9335151492319476555933),(705,1058448728581857422),(706,15101190345),(715,297138254189013385769539436578),(727,8634112156669644849190),(733,93469628833838),(734,11677589563),(735,1139513522210095258),(760,66527634972710),(761,14315236406133789261858),(762,70730646787499306342891567),(774,14315123789751604543522),(777,15089887040847405711394),(778,93468153200689),(782,9298212968718693679146),(783,14499591230488700059682),(785,14794739135668052885538),(787,20605468086292753856943703840346406946),(789,10884029392041627942946),(793,3186987),(799,2515266397298923009767857142906908),(802,3187015),(804,3219787),(810,3187019),(812,1116972981198831736),(816,1116992773615460380),(817,1053922586415644778),(819,15704121379),(823,3691200537),(825,7248355399),(830,9298280535915499290824),(832,136904298856608),(836,9150625516328473149574),(837,9150621011631749890144),(851,68726657990698),(852,14757953771298709995570),(865,69823657391990495759155302),(872,96768432398351),(878,8486434621845811880075),(882,837749804301860922),(886,927821796849270862),(888,1008886590141939808),(896,544757697290793403921059741836),(900,1117005969499996217),(904,1058449279075876910),(905,6973711533054597242934),(906,136351656902713),(907,1058448728716075162),(908,9298212968720438624282),(965,1134986279256711183),(966,53331616153670),(967,68008940267284168001929271),(969,68726658187343),(971,9298280535915163713736),(973,1116994974383554617),(974,1013431975439179921),(976,483350),(977,136351925075990),(978,8670969627573977489550),(979,8670969627573977735313),(981,458769),(982,123157785346075),(983,66528238952536),(984,126456320278555),(987,68726658228303),(991,463901001410535466),(993,6510190618),(994,100617059221639),(995,100617059246215),(996,458799),(997,100609340956698),(998,483342),(1000,66526426824752),(1001,66526963695664),(1002,8302034746099316695182),(1003,66524144877606),(1004,136351656902704),(1005,136355147210959),(1007,3691192334),(1009,16712007833),(1010,1040433780786364591),(1011,1134987379708313724),(1012,1135020366264647741),(1018,1040432131183337622),(1019,16712106137),(1020,1117015865104793657),(1023,16980361403),(1024,113259361820719),(1025,1053968771675086944),(1026,1058448728581857446),(1027,32989308706842),(1028,16779059407),(1029,999913480378720398),(1030,463916396049752102),(1031,1040432130981970062),(1032,138550948626493),(1033,8389001245),(1034,1035930179346415677),(1036,262473513392659557448776220682),(1037,1135035759427665981),(1038,66527366266918),(1039,123155772080155),(1040,842269899086766219),(1041,932347939015483531),(1042,999917878827737235),(1043,122060086124691),(1045,102816619372691),(1046,138553498763357),(1048,76170997641386255474614411),(1049,1139514620849135674),(1050,8634076139426088599690),(1051,8389599285),(1052,68727597662268),(1054,14564352146),(1057,63777177821203),(1059,1117021357562339383),(1061,32439351566358),(1063,824254950418817166),(1065,122060287934662),(1066,32439284351002),(1067,463924642386993199),(1068,1126029114626760843),(1069,1126029114626662539),(1070,8120623152),(1076,1139548160517701813),(1077,103915594293390),(1078,96218677321870),(1079,3959881757),(1081,1135020363916157006),(1082,68726658138172),(1085,8486502188486216564870),(1086,999917878425231510),(1087,8120565785),(1088,68726658039856),(1089,9261193369337891561550),(1092,12148154512),(1093,7248404497),(1095,13893034119),(1097,55313890833607878395969606),(1099,8389361717),(1100,138001998069906),(1102,56826413423925238221193367),(1103,257522661701004387570382635080),(1104,6510280721),(1105,819734300642893839),(1107,15235178612),(1108,68725986967626),(1110,8389066781),(1112,1135035756072149085),(1113,68726658187338),(1114,6174621755),(1116,102265051119690),(1117,8633913981795178242106),(1118,1103511113872875695),(1119,5301813265),(1120,3959660566),(1121,127007687565462),(1123,1040428282691068039),(1124,5301985306),(1125,262466865186225991416331452422),(1128,9335178530411660304589),(1129,59380540907593),(1131,59380608016463),(1132,6510280733),(1134,8634085146068742012954),(1137,56631425966121),(1138,8389402712),(1139,123709823844512),(1140,66527366496326),(1143,14026637416),(1146,16712106209),(1147,136904298954960),(1148,14905419600110645796898),(1149,8191291231262276444305),(1150,122060286877719),(1151,6979969041),(1152,14161469587),(1154,1126029664985899051),(1155,58827831918639),(1156,53331616120846),(1157,8389402704),(1159,139104932790453),(1160,1842027226665984034),(1162,1126002723327918234),(1163,3959816221),(1164,4462635249165255837419295248351370),(1167,999917869901406225),(1168,3691380761),(1169,16443400242),(1173,15089999657227509891106),(1174,1135035763991093344),(1176,66526963687471),(1177,127558852821199),(1180,1450044),(1182,1053968769124950074),(1183,1171482),(1186,1040453573807628423),(1187,7600900817820719300686),(1188,3154452505),(1190,68727262240860),(1197,8389091376),(1198,9224218816400871252138),(1199,12027736547206386761800),(1200,16442474578),(1201,237582),(1205,139104932790485),(1207,43434400669721),(1208,123709823844560),(1209,15772401851),(1211,1171515),(1212,6510313551),(1213,68727597793372),(1214,8486322025257252274310),(1217,122105197364106410166902818),(1218,5302083601),(1219,136904701657289),(1220,1053968768856514614),(1221,999917877821104281),(1222,1378133375638200343),(1224,58830449516621),(1225,68727597785180),(1226,1135043460975263849),(1227,1040453574210281607),(1229,9224214310052061986962),(1230,1139513522277163178),(1231,896312544523829383),(1232,58829375660091),(1234,1008919578711687215),(1235,9298217483320551882939),(1237,14899880137),(1238,16711065689),(1242,6510280783),(1244,8389091384),(1245,9187519002281566986393),(1246,139104932905141),(1247,8486502173637977514081),(1250,9224218816401273946282),(1251,7674638247921580048399),(1252,6174687291),(1253,247606446115881703097323814922),(1254,5301780497),(1255,8389402703),(1256,8228090130622240235674),(1258,1053965467771469903),(1259,136904298832075),(1260,3948067134974747607087),(1262,16980467934),(1263,1135043459364593742),(1269,1040455770481967273),(1277,127007485812883),(1282,1040428282691272873),(1283,1008925625757204537),(1285,10470252679),(1286,136904768684149),(1287,134702389682322),(1288,999917877820973194),(1289,9298212981921289076810),(1292,9224214310052397531275),(1294,788210208669253766),(1295,32439351566374),(1296,127008761307302),(1297,96768432914478),(1299,15637250096),(1302,3691372569),(1303,8670987631525918793884),(1305,29922832695026112912244742),(1306,1049465171914064022),(1307,127008760782983),(1308,68727597760568),(1309,1135033560404377661),(1310,12483526678),(1312,9224430507025914781835),(1314,108861718208595),(1315,139103993340111),(1317,9298285042264240914602),(1318,113259361722383),(1319,5301985302),(1320,1008892086827352125),(1322,9187514499779236577433),(1323,53331616153614),(1324,7248609327),(1325,68723436568618),(1327,837768498281513018),(1328,1135033558055452728),(1329,56826413423925238221193362),(1330,842269349062525062),(1331,9224218816400871252141),(1332,68726658179132),(1336,1130531065322496166),(1337,1008908581582118970),(1338,58829241442374),(1340,109406709170190),(1341,8670987641421523443850),(1343,1134986279055695888),(1344,792729752825872427),(1348,9335178535359999344812),(1349,1135030263882711087),(1350,127005875372207),(1351,100617126535337),(1352,1135044010731610279),(1354,481942341645951023),(1357,66527702081584),(1358,66527702081583),(1360,1139547610761617589),(1361,58830046748698),(1362,69521425955103986492752072),(1363,128108205908136),(1364,1121523315976298665),(1365,1013423729169260689),(1366,114363102478478),(1367,9335151509361906786461),(1368,58830784872486),(1370,16711885004),(1371,1135035757279961163),(1373,8597218688323234185422),(1374,265742617873309737),(1375,16443400338),(1376,102266863780006),(1381,927841585306673206),(1382,927841582420713487),(1383,15503646780),(1385,16711803081),(1386,6510207053),(1387,58830852251686),(1388,66526963695663),(1389,8486502186283435081811),(1391,14462490573459618586630),(1393,1135044010865778838),(1394,1117021365884239977),(1400,62871780364736984255660168),(1401,12282380441),(1403,123617277223554399500304418),(1412,66528238952504),(1414,6510313489),(1416,6899906541816393212043),(1419,100616656707630),(1420,59380809195562),(1421,1135044010731446439),(1423,8388993053),(1427,2028374673607142817089751238328326),(1428,12282380435),(1432,9224218816400804126867),(1434,927840490828922958),(1436,102266863665299),(1437,1008919573410086987),(1438,8633913996085943459883),(1439,1008905284121591904),(1441,3959873561),(1442,7637758287067730985106),(1443,12483526683),(1444,8634004068080235757582),(1447,463901001410535438),(1449,9150620988537844391975),(1453,491567),(1454,4026982425),(1455,94018513068170),(1456,1008919572671488015),(1457,127005875363899),(1462,842273747377504394),(1465,58830784946218),(1468,9150625516330419536014),(1470,2069053383298060412922936460328966),(1471,1058442681200550027),(1476,136905574064281),(1477,68726658187306),(1479,1117019716348928135),(1480,8389091378),(1481,8389091383),(1486,91812912316438),(1488,792729753094307879),(1489,8389402641),(1494,13724936103170975105074),(1495,7248551953),(1496,3959832605),(1499,1117021358502240355),(1501,6510215197),(1502,3691102215),(1503,8389091375),(1506,1117021358502043723),(1508,481918149437308975),(1509,1135044010731528359),(1511,68726658228266),(1512,136354945843407),(1513,20605488376131206670254114306051637282),(1514,936862535235256395),(1515,113259563843727),(1516,102266863779879),(1517,66527366348848),(1520,5302083631),(1521,481918149437284378),(1523,127005875363866),(1524,9298212968724331462710),(1526,102266795638811),(1527,491537),(1528,66498483964537087903039633),(1529,1135007169977983024),(1532,1135030261869453400),(1535,1135009370343219258),(1536,96768164479022),(1538,936862535503691847),(1539,3691323409),(1540,12282380314),(1542,842268247806033966),(1543,9150620990736599302200),(1545,96768433111086),(1546,113262180548635),(1547,9224214305103185821742),(1550,1058442131310518414),(1552,93469629595694),(1553,9335110973667195592874),(1554,1121523315305406631),(1557,9335061411529963667552),(1558,138550948364302),(1559,16980402398),(1564,100615112966278),(1567,927843781712404495),(1568,6979977263),(1570,8634085146072768577628),(1571,1134986277444886544),(1573,12483526670),(1574,9150422813660022513722),(1577,1008908581313708087),(1579,1135035762783133774),(1580,9298212968718291025980),(1581,576949881964397215745100406964),(1582,138550948364315),(1586,136904768544919),(1588,9298212957725321977899),(1589,75264635318068610969780430),(1593,927825092632256536),(1594,1008906382290452540),(1596,66527366414392),(1601,56825417187140971892138077),(1602,9298212978621546233898),(1604,837755300987248698),(1605,9298212978621546463246),(1607,842273747645841542),(1608,9150625516330956480680),(1609,127005875372078),(1614,10402521105),(1615,896316941227991143),(1618,11677589530),(1619,9150625516331157872815),(1620,12550856851),(1621,109409527980130),(1622,7181254691),(1623,127005875159086),(1627,3154460710),(1629,932356183070220359),(1632,68727262240828),(1633,116010692018355),(1636,9335178538108778414261),(1638,75564800543955937297490063),(1641,3959767069),(1642,7969682573058819367055),(1644,1135020362305347662),(1645,68726658039855),(1646,9597018137),(1647,7748434236364347834515),(1651,9298212968719096487984),(1653,68727597785148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2493993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4407481e3018d 0x1c8c09887cd0f42 0x137c009805f01ce 0x3844c28694818f) (w 0x4c02f8735018e 0x1cd40988ca509be 0x31e26f801300be 0x2a3c1d88a67167d)) (q (w 0x2744300825b013a 0x47400984df103e 0xc72070c0c702c2 0x126a073cb3f03ea) (w 0x4c26f87610dde 0x78643f87688333 0x66404e8a8f01cd 0x180408e881f13a2))) (q (q (w 0x38426f8013018e 0x200c2ad40e182c2 0x93c3b381b9073a 0x1b4404e81e30402) (w 0x17c07080770116 0x38606384df0026 0x237425988691909 0x78c3b38b190ad6)) (q (w 0x474090881e81cf 0x6c43788b3f01ce 0xe742ad8803118e 0x78c0fa81ff0ece) (w 0x1b4412785830d2a 0x39e300807700fe 0x6ec1d88ccd0691 0x29e2090c6010362)))) (q (q (q (w 0x1d9c0ccc531073a 0x48609088050a06 0x10443b388030421 0x1b3408e81210a0a) (w 0x258c0b080f301e2 0xb9404e80e702c6 0x1aca073c723000e 0x39c116896f0056)) (q (w 0x137c27180e10e46 0xae063801300be 0x138c04e8b610935 0x137c00987610dde) (w 0x1d9a070c02b04a6 0xc444e58a2f16e6 0x904378833f078a 0x14143b281af036e))) (q (q (w 0xb64654809305fe 0xb943b0860105ba 0x8b40158253018e 0x4c02f800701c2) (w 0xac129834109be 0x4c015825303c2 0x327434a409389be 0x3fc1d782670436)) (q (w 0x17c26f80930d66 0x38401580c70026 0x1fdc45e88dc8127 0xd043b48a0701ca) (w 0x1a5413382f910ba 0x57c45f807701d2 0x94c063805f02c2 0x24c39180e10056))))) (q (q (q (q (w 0x17e26f84e30026 0x1fdc0ef82ab0781 0xc443f1830d0616 0x47442e833f0ed2) (w 0x94c063860100be 0x4c04987230056 0x2484359405f89be 0x94c049872300be)) (q (w 0x4e26f80130056 0xed2015c07b0d65 0x17e2e088390982 0x1b62049c4530ca1) (w 0xcc1db40c7876a 0x122c27b4033832e 0x2d40ee804481c3 0x4c23640b18162))) (q (q (w 0x396009898a816b 0x118a073c2490139 0x25c04e4017802e 0x6be309844a8243) (w 0x119c02c80d517e1 0x4c07c80dd104e 0x77600989ba81f3 0x3320efc3730319)) (q (w 0x104a066c3190972 0x81423641e196c2 0x12b2102c01308d6 0x86e009815f11fa) (w 0x8763d08ad500b9 0x260a114c08908b1 0x1cf425b8a1f0886 0x169c3c285f90bc6)))) (q (q (q (w 0x1dc437d85a50b56 0x936259847108ee 0x99e0c284b70885 0x9dc15f88fd0b41) (w 0x9342e681d304ce 0x11dc23787710df6 0x84c188801308e2 0x9362c685cc83a7)) (q (w 0x13b412685ab0539 0x11c41b7833d03a6 0x170415987710df6 0x936095815e83a7) (w 0x99e01080231561 0xa4602780510ab5 0x2720a2c1cf0289 0x75c04e41f583ea))) (q (q (w 0xa9e297809c83af 0x272160c3150359 0xa6404e42cd971e 0xbd647286be8533) (w 0x18c217cc29102c1 0x10120d5c1ab07fa 0x26d43ac431d8672 0xcce08886c4864b)) (q (w 0x8f219dc62b0795 0xf4c257434984b6 0x131c02e436f89da 0x2b5439b873f0e3a) (w 0x1cac2bc846680bb 0x1cba1c1c0130102 0xdbc1a784b90a42 0x247a1d3c16102be)))))) (q (q (q (q (q (w 0x17439a43af88de 0xed600989dc80bb 0x1e1c1ddc319100d 0xb8408c43c18e5a) (w 0x1c5443743c58506 0xf2e05786c5029e 0x1f341a3c077068d 0x53c34743d38f42)) (q (w 0x7240f6827487bf 0x215450f80f3062a 0x1e843e6880710ba 0x1d743ad87210e12) (w 0x1d543758733182a 0x10465b1809c880b 0x2f9a1e0c1310781 0x2b64276809d015a))) (q (q (w 0x1cfc39a83fb136a 0x104e39b86e30e66 0x329a20bcbe70139 0x4c46528013185e) (w 0x11661d281fa88ab 0x6b408c865503d2 0xb6c16f83150c1a 0x1f0c041808705c2)) (q (w 0x42c3e48b5b0f42 0x1d745b1809d04b6 0x146c22a87550dd6 0x105a08cc1310566) (w 0x4643a984179192 0x145c20841198262 0xcaa08cc4130232 0xcf415f890b04ee)))) (q (q (q (w 0x11c41fd885d00ba 0x1cfc38e879b0e6a 0x1cdc37183930e66 0x12c13182788823) (w 0x1cb213cc3150626 0x4c43ba86ff014e 0x87423b83f68827 0x10b42238054843b)) (q (w 0x594233836901f2 0x210c1cc40558026 0x125446b850d0b86 0x109453a878d01be) (w 0x97c235846706ba 0x11c43e8808901d2 0x1e84276846f08ee 0x17a41fd89b50f9a))) (q (q (w 0x4c41d380130826 0x2c3403c84d881f3 0x64402a869302c2 0x11bc23b80e906d2) (w 0x1ac418884cd0ebe 0x201c1dd856102be 0x1d7439087090cde 0x4c407c87550dd6)) (q (w 0x3e600981190822 0x2140b2c26304e9 0xc5407987cd10ba 0x1d843b4880702be) (w 0x3e43a987230dde 0x3e608c84110262 0x2ea08cc31100a9 0x1eac084888b05b6))))) (q (q (q (q (w 0x5a44ee806e8177 0x2d1c09280bb0d1e 0x17a418886e30e6e 0x12a41cf40bb8026) (w 0x23fc1ed801d070a 0x9941ff80a3139a 0x329a00ec12b00fe 0x43c04e859f09fe)) (q (w 0x105c09582b3149e 0x329c45387f480ff 0x3a40ae810b013a 0x1d042d3883700fe) (w 0x1cfc56784170176 0x3e439b86e30e66 0x28e098841680ff 0x2f9c04e80351499))) (q (q (w 0x4c43e68acf099a 0x1fe07c807f0146 0x11fc051c0351479 0x129c0af40bb829e) (w 0x1624246895f12f6 0x1834329853f0b1a 0x169c190892b0b9a 0x1a3c00380bb0e82)) (q (w 0xcf43d5825f04c6 0x1cfc38e879b10ba 0x42639b86e30e66 0x1a5c42e831502c9) (w 0x43e05785150d0e 0x53c23f81110795 0x1de40b2885c870b 0xc5418c872f0e06)))) (q (q (q (w 0x44402f872e82cb 0x43c1c28165100e 0x1f343d080850112 0x4240988413117e) (w 0x17e28d80f900fe 0x38626a816701c1 0xeec26686b10ebe 0x17c39088070cde)) (q (w 0x146c03f81090262 0x1f4a02fc01301f2 0x2f203fc265081a 0xcc356813d189a) (w 0x1b8c39b816300ee 0x5740858cae8067 0x1cdc097803301d2 0xd1c0b040338dc6))) (q (q (w 0xce39a803302be 0x6e454688891581 0x1a3c12c80bd813a 0x203a07cc6e30e6e) (w 0x329c04b85030aba 0x10440841099556 0x1dc09e814f02d6 0x42404e810b0f92)) (q (w 0x1b8c39b8acf01f2 0x17a019c05f0066 0x180a019c03307a6 0x158439a41098026) (w 0xf4c087c73f0f36 0xcc02f83b708de 0x1b5c05b87d882cb 0x4c39f8265122e))))))) (q (q (q (q (q (q (w 0x53c23f815e868f 0xf0409883470d3e 0x5021a3c73f0e5a 0x2743d5868f012e) (w 0xd1c38e879b0296 0xce02f803302ca 0xcc3e680770281 0x1e82019c16500be)) (q (w 0x143c2c8405f843a 0x7a40d640978a1a 0x5964ad8bf28283 0x6b60f883fd0c6d) (w 0x87600983af09dd 0x57c06185a91085 0x184c247844f0896 0x21c04183150c1a))) (q (q (w 0xb6c16f8401080e 0x1f2456c810b16b6 0xc4c131833a868f 0x22413a4385862a) (w 0x58c12f8263010a 0x53c342439f8942 0x1ccc4bc8734874f 0x1cb409386d6875f)) (q (w 0x24c439a43bb8e7e 0x1bac1a343c18e66 0xe1426243478eaa 0x6e459c8c38870b) (w 0xfde0ba8cb68797 0x8a60b1822902bd 0x1dd437f80a50eb9 0x1b8c61f810a8823)))) (q (q (q (w 0x22ec39a44478e6e 0x1f1404e44558e66 0x11860ec89be88b7 0x17a234cb190ab1) (w 0x49c26681770d9e 0x9b41dd880710aa 0x17e1598b4708aa 0x67c15f820d0c7d)) (q (w 0x17442e84c516e6 0x1cf43cd873b127a 0x1cdc37187330e7e 0x17c0a180330566) (w 0x17e540809c80bb 0x50e0098195137d 0x12d43e882170929 0x26d446b84c707f6))) (q (q (w 0x1cd439f8733075e 0x26fc04a814284db 0x16ac19543af8026 0x21742628c0f08e2) (w 0x43e38e879b021e 0x1fc347826d075e 0x1cfc39a873b0a6a 0x17a401987370dc6)) (q (w 0x1f14000426d8a9e 0x1e8c396809d01d2 0x30521d7c0130822 0x23241a343bb9262) (w 0x4c23043478776 0x11c41fd843a8777 0x1c940aa8979098e 0x2741dd87290e42))))) (q (q (q (q (w 0xcc2f483af068e 0x1046209875c82ab 0x305424781130c19 0x215403b8a808827) (w 0x940e4841302c2 0xc4c18a819b02ea 0x13143eb82531096 0x274208885d05aa)) (q (w 0x554159827f0686 0x21ec48080f4804b 0x20620aac01303b2 0x21742d5820d157a) (w 0x554391868b10aa 0x1e84003809d01d2 0x1d843b4875317c2 0x9601980250f5a))) (q (q (w 0x55600981950001 0x18dc17787c903e1 0x12c18a83fd089e 0x1cb442a880701e2) (w 0x1f3400f807702aa 0x1dd437f87a30262 0x4c44789be82ab 0x16641fc889e83e3)) (q (w 0x12c417b84b50b36 0xbde026804b116a 0x7ec30b86490749 0x2f4a1d2c4c3011a) (w 0x1f2454e8313062a 0x7c17b83a516b6 0x1f343d087c300fe 0x1c9436f8bed0a6a)))) (q (q (q (w 0x17a17bc0330e52 0x58442a80770466 0x1f5c129819b0262 0x7c417b827f10ba) (w 0x17e1e8803302aa 0x55603b8c9f0409 0x16ac12f82630549 0x1a2c42e88550296)) (q (w 0x1e8407481550e46 0x1d843b487650f9a 0xcc012805f0f5a 0x17e136854f0bd2) (w 0x2df20aac5e111a1 0x97c13180f30626 0x21741cf84c50fae 0x1db437b872904fe))) (q (q (w 0x11c421d41f18eb2 0xfec4da8979098e 0xd1c1e042338226 0xacc1d783bb013a) (w 0x104439f426d8066 0x17a402e871c85ef 0x1234114405d80be 0xd84224844b01b6)) (q (w 0x98c269851f1322 0x14d4280817504be 0x7c42f887d108e2 0x44c1fd89b512f2) (w 0xbdc263805d004a 0x17c1368343080a 0x223c00040258066 0x17600980250066)))))) (q (q (q (q (q (w 0x1cdc371810f0e7d 0x130c603827481b7 0x2cc42a81e703da 0x4c43e680f301e2) (w 0x1bfc3c187a30e5a 0x7ec261410f8eea 0x20d41f78047072e 0x4c03b83d1045a)) (q (w 0x241c04183c4808f 0xd74023809d0f92 0xf343d088e904ce 0x1cac39486df1312) (w 0x17a406d810f00fe 0x17c01283d100ba 0x7b426141f18066 0x74c098885502c2))) (q (q (w 0x15840ba80f301e2 0xb540a587d7057e 0x43c03f81f104fe 0x941e8805d01b6) (w 0x96019805f0bd2 0x7ec22784270891 0x26841af899100bb 0x1d4c46e8b3b09a6)) (q (w 0x36e3b086ef0ece 0x117a048c0130121 0x20c2b883130506 0x43e54e8b5b120e) (w 0x36c08780910139 0xd7401480770336 0x1d9447487cd0be2 0x1d9c39a87610ed2)))) (q (q (q (w 0x17c01288030f5a 0x1bdc0a040258066 0xe1202fc77d0eda 0x9fc42e82d50296) (w 0x2463b686f70e52 0x215206dc01311f5 0x59439784c504f2 0x30b43d080770286)) (q (w 0x43e62e87790e06 0x17320a0c48f0c19 0x1ebc238847709ae 0x1d0439d85350b4e) (w 0x50e39b86e30e7e 0x1e1c119810f0ebd 0x6740a1854f0f02 0x43e01280330286))) (q (q (w 0xb8417881470d65 0xcf4391826305b6 0x14d418c857712b6 0x1d943b58a8b0b4e) (w 0x43c39a87610ed2 0x43e01280330a9e 0x59623780e509b5 0x25401e80fb0075)) (q (w 0x26d4170875f0d7e 0x1e1c4df81650ba2 0x291201dc013132a 0xafc2d1856101d2) (w 0xec397827f05aa 0x23a4350819b06ba 0x1e14280807f0be2 0x120201dc7810f0e))))) (q (q (q (q (w 0x21d457b856d11a6 0x1dd437f877f0f06 0x33ac37d84e6807b 0xf42d388370bde) (w 0xc644ad89b9039e 0x9401981430076 0x10cc0d7403b821e 0xfe418d81cf1322)) (q (w 0x167419e8839106e 0x1dac2d3831912b6 0x1bbc3b087690eca 0xec40187670e6a) (w 0x960198025021e 0xa0c13d8131093d 0xee37f87750b3e 0xf60f382170aad))) (q (q (w 0x156c00f804d07f9 0xba4173815f02c2 0x61433d8bad0506 0x13618983150c26) (w 0x7442cc843d1391 0x53c33d86bd175a 0x99414f869f1222 0x238c026833f0076)) (q (w 0x14043c386ff0eea 0xd04131804c8077 0x1e0c280803b067a 0x1dfc39f8787076a) (w 0x9401987750dfe 0x1a8423780e28077 0x38e23f884a812b 0x2a6c2ca82190771)))) (q (q (q (w 0x14d416d82df0672 0x22e41fa82ca81f7 0x1ab42c780ed01d6 0x15ac51e8c4b0966) (w 0x17dc2fc814f09fa 0x16a4237868f0c26 0x97c13185a50b56 0xd046078c790f56)) (q (w 0x9418880fb0f92 0xec29a86e30e6e 0x17842a780330e76 0x4f413283de81db) (w 0x2c9a087c33d067e 0x2a6c347857104b2 0xb6c16f8339029e 0x1b8c39b813d05aa))) (q (q (w 0x2ec0d44143821e 0x16ac347861f0c5a 0x303c3d5825f04c6 0xa40a187c90682) (w 0x1cf449e85f107e6 0x1b8c39d810f01da 0xcc01d80250e6e 0x3b63d583a68177)) (q (w 0x43e66982a5046d 0xe9a0a1c56b11dd 0xa0c0d6416584ca 0x8c4106804b003e) (w 0x230411b8bb102ee 0x9640d441af99a6 0x23a401486850c5a 0x14042f8814f0c3e)))))))) (q (q (q (q (q (q (q (w 0x205436a86c10d9e 0xb8416f807b05aa 0xc5c170807b01c2 0x74600983150626) (w 0x147c0e9c02915bd 0x98c2f885010c3e 0x1b0436785350f92 0x1ba0f3c8150daa)) (q (w 0x17fa037c69b02d2 0x11bc2d284f50286 0x1bc29a8c791612 0x38c0f384d50f56) (w 0xc5418983170622 0x1be00981d10682 0x74403780e101d9 0x23a2037c013062e))) (q (q (w 0xf412d861f03a6 0x1a9435c85010be2 0x1db201ec6bb0d6a 0x92424f819b0be2) (w 0x78c03b8283013a 0x2ec40d78be302ee 0x5940918cd3046e 0x94c19e82df05b6)) (q (w 0x95408840e1867e 0xb8416f803d01c2 0xcf419f84c505b6 0x9405d83b500de) (w 0x25201ec0330076 0x204407d8a610f56 0x153c38187790f02 0xd64063406f8026)))) (q (q (q (w 0x9940d786bf0d42 0x1bc19e833f05c2 0xcc01d80250a9e 0x1be009803d0e82) (w 0x6a4464805b081d 0x18b4247856f06ee 0x183454d85950cba 0xb7c19c86130c3e)) (q (w 0x1e14381877905aa 0x1d0418a83130052 0xecc2b7858e80b7 0x10e41bc844a812b) (w 0xd045308b091222 0x1de43a0831300b6 0x140447485f10e06 0x2c9a02dc7810f0a))) (q (q (w 0x2d6c16d82df04be 0x16c19e833f098a 0x17c44748029012a 0x265403787850a02) (w 0xf43c087790e06 0xec01284e50066 0xbc41398b288053 0x73c39f877505b2)) (q (w 0x2dfc32c854f067a 0xee04e802f04a6 0x2a417984b302a5 0x3dc06e827b112e) (w 0x196401d86bd05c6 0x1cb40b4802f16fe 0x153c0d7841f018e 0x2efc04e87750bd2))))) (q (q (q (q (w 0x73c12985270d3e 0x256c12f8319067a 0x19cc28f403b8e7e 0x26442d6844b0a6e) (w 0x140443a8cc115ee 0x73c01d87830ada 0x1cfc18c895b067a 0xee3ba86ff0efe)) (q (w 0x119c1ae84251125 0x1e6c09e80ff01ca 0x1ebc29a846f0b9a 0xf600985a70e76) (w 0x4445df814705e1 0x73c2f481af018e 0x143c19e82db05aa 0xec2d383190bde))) (q (q (w 0x17bc03d856d12b6 0xc642d3833d05c2 0xcc012803b007a 0x9ec24f40258052) (w 0xa60af82f30182 0xee1fd80ad12f1 0xf60098103137d 0x4c1e1880b00b1)) (q (w 0x98c12f827480b7 0xbba037c4a1010a 0x57c3d58079091a 0x2a6111809c812b) (w 0x86a05dc14f0e29 0x37625c88e508de 0x121422788f90a31 0x17ba070c8370106)))) (q (q (q (w 0x162071c5110a1e 0x1d02072c06510fa 0x3b634786ad029e 0x1a4a07bc5b500b1) (w 0x165413284dd14ea 0x14cc429813d86ba 0x942ec85b50026 0x940ab83b50bba)) (q (w 0x51e2778c528287 0x2020a9c2070935 0x22fc34a4147828e 0x13bc0b2c7530f5a) (w 0x50e0ab814308de 0x13b466c821d188d 0x50e0b2814302ae 0x4620b2c90f0fc9))) (q (q (w 0x3a436586b10966 0x2d0c10d88070233 0x1ccc60a87a1024e 0x16d462d41a987f6) (w 0x13340b78225155e 0x7a411d833f00ee 0x96c3998b350eb6 0x2742a283f107f6)) (q (w 0x5944cb8395076a 0x2b2c48781dd0a8e 0x4c01281430352 0x243c3f285bc82df) (w 0x1ba0d4c7530e6a 0x1c8c1cf87cd003e 0x1d843a981a9039f 0x940b787350dde)))))) (q (q (q (q (q (w 0x180c0dc802c82df 0x271c11d41a98026 0x1d6c4a281e9072a 0x2cd414489dd107a) (w 0x1b2c2c0807104d6 0x1ccc12d8ab511b2 0x151c2a283f107f6 0x27424885d308de)) (q (w 0x269400980250352 0x940a181a9013a 0x2d0c639407182de 0x746040839318a6) (w 0x11bc012849100e2 0x1c601285dd02de 0x1bbc3b081cf0ea5 0x12d4256416f8e6a))) (q (q (w 0xc54309844b084e 0x1f2416e82d9067e 0x1ccc3758c150d62 0x1004203825b0eaa) (w 0x6a404e89a507f6 0x74401280710922 0x94038846f0922 0x2741378c4080e3)) (q (w 0x13ba0e7c90f0fca 0x15f448241d188de 0xf6c12d823b0bc2 0x1d4c5b08ab503c2) (w 0x73c0d4809d03a2 0x3bc02a86ac8353 0x2b40af883301d2 0xe4c27684b314e6)))) (q (q (q (w 0x15639b86e30e3a 0x94c2358529049d 0x1e842ca807701d2 0x15400985330f9a) (w 0x1c42ee81a90a8e 0x57a02ac0250286 0x2d0c40384ed0232 0x1ccc60a8721024e)) (q (w 0x50c03881a900aa 0x2cc3ad4055804a 0xd143998c150e42 0x15404e825b13ba) (w 0x9403881a902de 0x12440a340558026 0x1c40d4805508de 0xc645674055804a))) (q (q (w 0x466399875f00e3 0x1c43b5414387f6 0x98c1a040718e6a 0x4640df8416828f) (w 0x1d7a038c0710286 0x2b2c1fd87331726 0x50e48587408233 0x1c0c3978c5d014d)) (q (w 0x29e0a181131216 0x464053890b0ebd 0x1c602a807102de 0x51a053c3fb0e65) (w 0x2245de411985a2 0x51e3e28ada8113 0x29c48589dd0e81 0xdd41b941a98026))))) (q (q (q (q (w 0x7c27c846b094a 0x1c23784b501d2 0x13b43d087cd0f86 0x1de438183fb09de) (w 0x4c42e081d9076a 0x2f8404e80cd0026 0x1d7a066c1a90262 0x4c406680dd076a)) (q (w 0x1c22740cd8352 0xe7420a836103f6 0x1cf42778a7509da 0x1b8c39d8733014e) (w 0x1dc427041a98e6e 0x109402184231342 0x199c07a887b0172 0x1f34074801f010a))) (q (q (w 0x6a415980130f42 0x98c47183408087 0x3743e58501009a 0x1d643aa86eb0eb6) (w 0x4c42e081d90086 0x132021c0250352 0x2d6c06e81bf8a02 0x1d54375875b1292)) (q (w 0x29545f086b10eb2 0x6a40988043013a 0x9403885c1019a 0x3074427800e8087) (w 0xed405f876a819b 0x6a602187ad0e6a 0x3a404e81471341 0x1d4c39a815f1192)))) (q (q (q (w 0x6a400987670f5a 0x2e82021c0710086 0x215415e825303c6 0x27413f844d0942) (w 0x1cbc3af87790e06 0x4c403b80dd0496 0xdd455241478f9a 0x3bc23384a512d6)) (q (w 0x10dc0a1815f01d2 0xec56a897908de 0x1ccc38e8393014e 0x4c2e087370dc6) (w 0x2e41ba83988077 0x10b455283d901be 0x11ac233835d084a 0x44c4da846f12d6))) (q (q (w 0x4c41b784b507f6 0x3a4012854f028e 0x4c3d087cd003e 0xc54025801a814f) (w 0x201c42a80f10626 0x1d5437587210232 0x1f34098801f014e 0x1c4012803b0f42)) (q (w 0x44c03740a78086 0x7c07483830cce 0x201a037c7cd0f42 0x1c843ad8119037e) (w 0x1bc3ac87550dd6 0xec2e0813101ba 0x29c0218071004a 0x13201dc04302de))))))) (q (q (q (q (q (q (w 0x1e12021c51f0a72 0x1e02037c771083e 0xc5413a40a794b6 0x42c5ad812d010e) (w 0x25820a3c1190166 0x1c0a0b7c5d9084a 0x5dc0bd86fb1716 0x72c0ba81aa82f7)) (q (w 0x124417a86b28353 0x6a416141ab88de 0x6a613f884b0252 0x124403b87cd0d59) (w 0x3a407783b7032e 0xedc24186c2832f 0x58a0dfc0130a36 0x4c05b41cf832e))) (q (q (w 0xfbc4cf897c816f 0x14e400d41d18026 0x167c0d980c30546 0x6ce07482f30b46) (w 0x13aa0e9c0dd0f01 0x11bc0d5819f069e 0x144415181b30c1a 0x83c0f6859f091a)) (q (w 0x201c13f88550a02 0x67e0af80ef01e6 0x12044bc8b0d0119 0x2361d584230c32) (w 0x69c0b180231039 0x83c0d6402381e6 0x215407881770096 0x5840d5c01f100e)))) (q (q (q (w 0x6ce23b83e0835b 0x7662d7835d0409 0x3cc078809306c5 0xa0413b811a8127) (w 0x7760b182c3010e 0x13c10683fd087d 0x3cc0ae823f169e 0x14452b404f81e2)) (q (w 0x392028c08502c2 0xd9c03280170026 0x1d7200bc01300b2 0x31aa02cc7590856) (w 0x19144af40858026 0x242c39740e5882a 0x79e56981be83c3 0x118a0f6c01308d5))) (q (q (w 0x4c1f641f18026 0x8660098466842f 0x214a10dc013104d 0x4c3ff421d8026) (w 0x89600983688447 0x1e9a114c0131355 0x4c4b942378026 0x9260098a10847f)) (q (w 0x13ca125c0131575 0x4c3d2424f8026 0x9ae009835684ab 0x26fa136c01306b1) (w 0x4c000426f8026 0x9e600988308003 0x141a07ac01301e9 0x4c3ce427b8026))))) (q (q (q (q (w 0xa960098a34853f 0x2a9215fc0131069 0x4c41242cb8026 0xb6e00983be85b3) (w 0xe1a16ec01307c5 0x4c10442e38026 0xba6009891e8413 0x1f52177c0130841)) (q (w 0x2dc06340138026 0x60e0c1868885e3 0x272101c2030139 0x6dc04e42018402) (w 0x26e04d809c836f 0x2720ddc1bb0139 0x6e404e41ff83fe 0x91e123809c8373))) (q (q (w 0x272122c2450139 0x90c04e40998132 0x6c60d8809c8487 0x272134c2690139) (w 0x208c04e42418482 0x70611681c085eb 0x27217bc86b0139 0x8dc04e431990da)) (q (w 0xc6e4be809c846f 0x2721a3ca1d0139 0x281404e43579432 0xd7e4ae809c86b3) (w 0x2721b3ca7b0139 0x2bc404e43699556 0xdce407809c86df 0x2721bacb310139)))) (q (q (q (w 0x8b40a443799922 0x9e613c809c8293 0x2721c1caa90139 0x8b452a437186e2) (w 0xe1e5b6809c870b 0x272007c00f0139 0x1c5c04e4393945e 0xe661d8809c872b)) (q (w 0x2721d3ca410139 0x208404e43ab879e 0xec65a2809c875f 0xfaa1d9c9eb0139) (w 0x1f1c04e422d845a 0xeee36e809c8773 0x2721dfc4750139 0x23c04e42ed85da))) (q (q (w 0x9e013809c811f 0x272018c0310139 0x2de404e43c194ca 0x56e0ad809c878b) (w 0x272099c1330139 0x70c04e43818702 0xf3620e809c8387 0x272033c0670139)) (q (w 0x33404e402f805e 0xf3e205809c819b 0x2720b2c1650139 0x36c04e4047808e) (w 0xf2e1e5809c81b7 0x176204ec1d10139 0x179c08440f781ee 0xf661298c0083a3)))))) (q (q (q (q (q (w 0x5a1efc19b1841 0x92a00bcab512d6 0xf862ee85d91246 0x3de5698ab501ed) (w 0x2d3c3df804b0695 0x167a1a5c6e30e76 0x28a1f1c5110a16 0x17a4076868f01de)) (q (w 0x28c1ff82e88147 0xd2a051c4890e66 0x96c5ad8119059e 0xf82174c7370f92) (w 0x1ac113434b8912 0x16c21784c880d7 0x1a3c11b81210286 0xcf41a087ab0642))) (q (q (w 0xf863a087370dc6 0x50c20684010749 0x69c0b1815f0092 0x1cec371854f0572) (w 0x14cc506404987a2 0xd7421285230b42 0xb0c07481ed0432 0x239421784a4874b)) (q (w 0x101c200823700b6 0x58c03b814317fe 0x124402483a5056e 0xec1f082d30d5a) (w 0x1d0439a87370b82 0x12639d8025076a 0x3cc306848f0359 0xd0442582130626)))) (q (q (q (w 0x16e13f83e3067a 0xae40d3848f02bd 0x124418a83a50c1a 0xb3c18e86bf067e) (w 0x1e0408c805b05a6 0x153c1f1841f0e06 0x12413f83b5004a 0x20c04382748093)) (q (w 0x46418a8703185a 0xf8c1da8b5b177e 0x6b62a782e904fe 0x12441d240498092) (w 0x1e0435f82378346 0x9d613f8bbf145a 0x1ea15bc16905b9 0x28f43d5816705a6))) (q (q (w 0x34420c80e90d1e 0xd5422288e711ee 0x2b4c47a87970cfa 0xb4c3d540d18912) (w 0xf1c05b868f0d5a 0x94068804882cf 0xe3c33e40d1876a 0xba6244868111ce)) (q (w 0x1ab4132816b0d1d 0x1e3c4088b5d067e 0x34439982e9063b 0x1260128049076a) (w 0x30b462e81ab02bd 0x34613f83e3083e 0x13ec47a84450f2d 0xed42a780d08357))))) (q (q (q (q (w 0x502024c1ad0092 0x3bc1c041418342 0xcc02441a185a6 0x7240ba833a835b) (w 0xd0450f83150626 0x5d613f83e3067a 0x79a0e4c48b0431 0x1c40e7833b80ee)) (q (w 0x25c2038c1ad0092 0x3a410c41cf80c6 0x65e0cb87a08703 0x2d6c08c82cf0541) (w 0x9fc1f187030f92 0x6b41bf80708543 0x7445f438f8092 0x28f424685f2803b))) (q (q (w 0x1a3c16e88111912 0x1ccc18e8007003a 0x146c37187370e82 0x1c41da81ad0092) (w 0x153c068801d871e 0x2efc1504071876a 0x146c2a78071003a 0x6b41da85c10092)) (q (w 0x1ab41698002803b 0x1cdc371846f0922 0xcf419583408007 0x167415a8277084e) (w 0xd742d28ab10b3e 0xd54001821d0bb2 0x1cec39b86e301ee 0x17a400e873d127a)))) (q (q (q (w 0xfc41cb8aac8007 0x2ffc0a188b30242 0x1cf439a80030e82 0xe012801d127a) (w 0x1bec02d81310899 0xa2024c27f07c6 0x1704280804d0262 0x4642f4827f07c6)) (q (w 0x3c4079840880b7 0x1e843e68855012a 0x9fc1f1805b0f62 0x16e00e81190092) (w 0x37c65684a910a9 0x464024805b02ee 0x12601283d1003a 0x4c40cf405b8006))) (q (q (w 0x74a038c01d02f6 0x1daa038c0710f62 0x7403780711722 0xec02d800304fe) (w 0x1d6c119877c8007 0x1dfa02dc7670f06 0x1dc0ec40718122 0x57c0b080e90576)) (q (w 0xc844e54091803a 0x1374136847e812b 0x49c250839f0daa 0x2dc36940d18eb6) (w 0x5d416981270d72 0x14041a58070824f 0x23d2038c27f0566 0x2d1a0a1c59f0b4a))))))))) (q (q (q (q (q (q (q (q (w 0x940a1809102ce 0x246001801d127a 0xf6c259858b08c9 0x7bc148804b1546) (w 0x167c21a84290b4a 0x15c42b58b730b46 0x59e1ce85550ade 0x12c41ed843307e9)) (q (w 0x184c148804b1546 0x15c40b382770882 0x1ccc5b9839d0aaa 0x1cec39b86e30122) (w 0x7408c873d127a 0x2545f7868e8123 0xe5c029873306d2 0x1d045e788b30f6e))) (q (q (w 0x24f439e81190122 0xc00e87370e76 0x14040a1802480a7 0x12602480528123) (w 0x9fc0378091024d 0x14c00e80490006 0x1be24480848093 0x92042c6fb01a1)) (q (w 0x167c21285a500de 0xf8c04280710b46 0xc029804904fe 0xa043544003803a) (w 0x83c133811b0c46 0x2d6c1678349196e 0x1f240d185350a72 0x1cec49e85f50e7a)))) (q (q (q (w 0x7415986e30e6e 0x8dc35d40498006 0xc024827f0efa 0x52c5168783003a) (w 0x287a029c01d0006 0x2f240d189d90672 0x50465b406f84fe 0xfdc18983150232)) (q (w 0x14c0f480b31792 0xc024827f07c6 0xfa439940498bd2 0xe5c1eb83f100ee) (w 0x22cc66d834906ba 0x1cf43a081a310ae 0xc00e873b127a 0x9d40fb40538092))) (q (q (w 0x124001801d0566 0x1bc053407180a6 0x14c038827f03d2 0xcc001c0030092) (w 0x4b401081a88093 0x6fc66e86ac8043 0xc281803b0836 0x742818987003a)) (q (w 0x28a029c0490006 0x14c024800306fe 0x48445086828093 0x106c0df846f140e) (w 0x154037c987076e 0x146c0ba82d30566 0x124019801d0a06 0x4f40f840558006))))) (q (q (q (q (w 0x169429985a1084a 0x17642ee814f07e2 0x122403d806312e2 0xdfc13f8503130e) (w 0xcc02a82d3003a 0xc28d804902ea 0x133c40888748093 0x239c34782270966)) (q (w 0x1ccc18e888b0d02 0x1d042b6837f0912 0x14c012801d0e7a 0x12602480558006) (w 0x140c159806f0075 0x146c0ba82d3003a 0x18e00180490066 0xb0c0b1802102bd))) (q (q (w 0x109427d80e904fe 0x1ec5c485a50b42 0x18c0ba82d304fe 0xc28d80490066) (w 0xcc0cb80528043 0x1e12024c03b0006 0xf8c0bd8bbf028e 0x28b4076405384fe)) (q (w 0x84371873704b2 0x5dc1fb40498092 0xc540a3862680c7 0x4643e48b5b059e) (w 0x9fc1f185e90b82 0xcc28d85e90092 0xe01080630006 0x84001805300aa)))) (q (q (q (w 0xc8c2cb4003803a 0x72010c56d003b 0x96c3e48b5b059e 0x12441db401d8296) (w 0x1265df87848067 0x1cba029c07905f1 0xc38e8723033a 0xa240664055876a)) (q (w 0x223c5ff86e50242 0xed4571406f876a 0x152c44783470202 0x1c61da827915a6) (w 0x9e41e7806f12ee 0x1be02a8025076a 0x1cd43b587ad017d 0x15602a83b500de))) (q (q (w 0x1e84074816f0431 0x944c480810e3a 0xa2037c00300aa 0x15241b7407991c6) (w 0x21638081730786 0xb6c1ae8bd90b5d 0xcd40c881148123 0x1dc0908c4b02e6)) (q (w 0x3dc25e83550122 0x297c084805515a6 0x9403789bd079e 0x64403980848123) (w 0x1b04021408586aa 0x1b5440a85010d9e 0x814022835d010a 0x170456980f7097a)))))) (q (q (q (q (q (w 0x1e8407485e9111e 0x1f3403b800f05ee 0x1f2c18b83cf137a 0x9403781090262) (w 0x1540e8809100aa 0x1160ad83aa8087 0x10c0018081076d 0x424016853c80ab)) (q (w 0x10c02a81b9004a 0xdcc10183ca80df 0x21404c83ca810b 0x10c02a8085911e) (w 0x6e42818a208087 0x1bc02181d080ab 0xc5c0d7833e8087 0x43a037c0030e3a))) (q (q (w 0xcf41068263052a 0xc5c669833f05e6 0x153c03740918246 0xc02181110d8a) (w 0x1bc1e7807080df 0x2b4c16c879680e3 0x1c401240a38912 0x25dc05186e480e3)) (q (w 0xed4017827900e2 0xbe021806f004a 0xd742aa85890a3d 0xda40908013072e) (w 0x140448b82650d1a 0x1cac08886c50e52 0xbc02180030e3a 0xe2401b80448027)))) (q (q (q (w 0x2ab44eb880902fe 0x10c4de83dd001e 0xf3c01785e7005e 0x23da01bc0431012) (w 0xf744b186c709aa 0x2b4c1ee81ce808b 0x1f3402240718912 0x9401b80770086)) (q (w 0x10c40485e70026 0x98c0144013805e 0x1b7c38e833f0053 0xc5c09180030e4a) (w 0x1c7402181110d8a 0xbe001806f0e56 0xbc02a8013010a 0x3ec3e440138026))) (q (q (w 0xfc4243402f96b6 0x1f2418982c0806f 0x3da021c25b16b6 0x1a3403b872f04aa) (w 0x9412c82eb177e 0x96c39286df0e3a 0x132022c0130006 0x2d6c3e4804d828a)) (q (w 0x1cac39286df1312 0x2cf438e80250b82 0x10a02ac0030026 0x2cf45df80550a36) (w 0x1c9436f871d008a 0x1122022c0130006 0x2e4454844f0862 0x9ec55686e5072e))))) (q (q (q (q (w 0x2394485837d07e2 0x1d0202ac7370dc6 0x20c12a805501ee 0xef43478077010e) (w 0x1cd412d82590216 0x11444786e30e6e 0x3da02ac013004a 0x1414012806f82aa)) (q (w 0x2ad40a48218810b 0x57c35080e904aa 0x30b462e807700fa 0x94022888f177e) (w 0x15404280a38026 0x1cdc03b8152810b 0x940f3801304b6 0x1541e98084814f))) (q (q (w 0x216012807100ab 0x1a3c059c3c71021 0x1cdc12d8259067e 0x2fe00980250dc6) (w 0x21602a80850146 0x3e2051c37f0049 0x1140098b5b0166 0x28c04240b3804a)) (q (w 0x19e45d6405580aa 0x21c04184850012 0x10a406085a28013 0x42c14d8009049a) (w 0x1cdc49e87c916b6 0x942e080030dc6 0xd8a042c01300aa 0x14e4291859506ee)))) (q (q (q (w 0x114c328845f030a 0x25c0418087090a 0x3ac1c286ba8147 0xa0c094821f02be) (w 0x17a066c013004a 0xbac14d83150146 0xc12d8b5b0f92 0x18c066801307a2)) (q (w 0x2140098055008a 0x110a02fc5e9008b 0x234c20081850b5a 0x238c25c81e50bda) (w 0x15b466d8b5b0536 0x1cec49e87c9179e 0x2efc03187370e7a 0x4c02a8a8b008a))) (q (q (w 0xa6c010404580be 0x1141e980a68043 0x7a4280804c808b 0x1140388024809b) (w 0x1e043bc804c80bf 0x2d6c3e4817b0092 0x942e080bf177e 0x17c022801300aa)) (q (w 0x25c63480428093 0x96c059806312b6 0xc02f80490a36 0x4e022801300aa) (w 0x140403c403b8076 0x244091886f062e 0x1c9408887290d8a 0x116001871d0dbe))))))) (q (q (q (q (q (q (w 0x1772024c0350d35 0x11424483cf054a 0x1772026c03b004a 0x28f401a82ef0496) (w 0x404009803b0912 0x94022804d01d2 0x4c22340458076 0x1340098800809b)) (q (w 0x13345ad4055808a 0x15415b81311192 0x94009804d0076 0x1ac0c34045808a) (w 0x15615b8b5b1022 0x48c18b8029122d 0x1c9408886c50122 0xec001871d0dbe))) (q (q (w 0x204401681648053 0xec08481b9056e 0x2f4014402d808a 0xa4567802d008a) (w 0x1a8a014c045004a 0x293415b805502d6 0x4c4a481cb047a 0xb9c31387c904b6)) (q (w 0xc4c18b831503d2 0x2d6c4ad80970086 0xc12d804d00c6 0x1704022851b0076) (w 0x1bc2001c029004a 0xb94001401384de 0xf5c08f813a804b 0x2f3c3c3402992f2)))) (q (q (q (w 0x211c51c402d8efe 0x1cac3c1878515ca 0x1cbc38180288077 0x18742ad88e90a1e) (w 0x6cc2808553179e 0x1e0426587588053 0x24b42a940298052 0x131439740438eca)) (q (w 0x17ac5d7404599d6 0x137434e833f161a 0x10e0218766809b 0xa02ac2870005) (w 0xca4001405f8516 0x1c62f2800280d7 0xa03cc1fd0005 0xc0c00140858402))) (q (q (w 0x28e09c80028123 0xa053c3050005 0xc2400140b3826e 0x2fe1868002817b) (w 0xa066c30b0005 0xcc400140d18bc6 0x3b6187800281d7 0x7ca07bc3070005)) (q (w 0x9414240f9804a 0x43e17e80028203 0xa08ac1f50005 0xc04001411f83fe) (w 0x49e14680028247 0xa094c32f0005 0xbec001412d865a 0x4de41580028263))))) (q (q (q (q (w 0xa09cc2f50005 0x1c4c001413b8446 0x50611f8002827b 0xa069c0d30005) (w 0xd5c0014143934e 0x51e012845c828b 0xa0a4c35f0005 0x298c001415b913a)) (q (w 0x59e1b3800282cb 0xa0b7c0251319 0x2a840014175982e 0x5fe538800282f7) (w 0x11020c3c25d0005 0x16fc0014191804a 0x6761ba8002832f 0xc9a0cfcb110005))) (q (q (w 0x30ac00141a9804a 0x6be6068002835b 0xa0dfcca90005 0xe1c00141cb928e) (w 0x7464e28002839f 0xa0ecc3930005 0xe6400141e5872a 0x7be388800283d3)) (q (w 0xa0ebc1d70005 0x15c00141f385fe 0x7d64cd800280af 0xa0fbc8830005) (w 0x267400141fd892e 0x8061d7800283ff 0xa030c0610005 0xefc00142038776)))) (q (q (q (w 0x87e1768002840b 0xa111c9150005 0xc40014027804e 0x89e1e080028063) (w 0xa099c1330005 0x140014233991e 0x4d609a8002800b 0xa0e1c1c30005)) (q (w 0x9419542378532 0x92e1c68002847f 0x842001c3cd0005 0x940274211804a) (w 0x2560128094809f 0x3a004c0250011 0x83c19f40258632 0x26242d1420d841a))) (q (q (w 0x3c607880c10186 0x1e1a106c20d028d 0x65212ec7830d4e 0x2c5c0f9409b8136) (w 0x98e5e581f2832b 0x1dfa136c7f90679 0xe415f4275976e 0x9ee5078a8884f3)) (q (w 0x9fe2f887d70e51 0xa0662389930d41 0x66c2f882d70f01 0x1fc14081211802) (w 0x1ca45e7872e8507 0xa0c129885d050b 0x78c021803b005a 0xa0e282813b040a)))))) (q (q (q (q (q (w 0xa1e2b68b730f01 0x8fa145c3ad00b1 0x4640d4423f8ef2 0x5e42b685710e5e) (w 0xa4022828b052e 0xec234850f005a 0x78c02182830053 0xa0e282813b040a)) (q (w 0x9cc09083df04fd 0xc4403f80f70502 0x81401d821f008a 0x41c345407f8a0a) (w 0x1fe10f807f020f 0xfec0cd85bb0fa5 0x3dc139805904fe 0xec10f80450622))) (q (q (w 0x13a403f8505040a 0x814141807f0076 0x85203fc5050276 0x1b7c39286c5027a) (w 0x3ae18880eb098a 0x7ec08c82a31465 0x1c8c1368023000e 0x2ab209ec7650ed2)) (q (w 0x44c3aa42158242 0x78656581e08227 0x9b612e8bc50eb9 0xa060f180851909) (w 0x1dc2808cab057d 0xa2e101816103a6 0x2aa146c0a70211 0xe425780db0966)))) (q (q (q (w 0xec40c588890552 0x76405e80d303a2 0xc410180eb03de 0x14141028569072e) (w 0x9e2055c11d00e2 0x5241d8818b048a 0x3ac05e80d303a2 0x36e018820301a2)) (q (w 0x2ac06d828b0075 0xa0c018807f023a 0x1ca45b987208157 0x169425985fc81b7) (w 0x16242c585cd09da 0x52642e82d50ad6 0x5243bf8b730eb9 0x17a402d846901b6))) (q (q (w 0x29c04281310052 0x36e055807f03c6 0x4c6038885902cd 0x3ac069827b0179) (w 0x842069c1ff01a2 0x57c079805101e2 0x34c396875d04ea 0x36c08e85e900b6)) (q (w 0x1fc05585050262 0x12c078820c81a7 0xa40af816101e6 0x141409880d303c2) (w 0xa6055807f023a 0x6b40c682610179 0x75c032800d06da 0x3440428c230386))))) (q (q (q (q (w 0xd742ba83408097 0x1dc02582bf0ff2 0x5340af80e902c2 0x1d943b48723023a) (w 0x1da403f81070406 0x1414098404b8052 0x97c09e821080cb 0x7ec1a080070d16)) (q (w 0x1d9c59d80230ff2 0x1d4c3b287690e46 0x1fc014804b00ca 0x4c40a281668047) (w 0x25e433380ac8053 0x44c025c3fb136a 0x8644b5827c80cb 0x124410d879680ff))) (q (q (w 0x51a055c6bf0fce 0x232c5e78875041e 0x86421288a901be 0x239425c840108de) (w 0x3cc05480ab1216 0xf440b187df01d2 0x2c32056c12f0256 0x99c2ad84c3094e)) (q (w 0x2f638187850a02 0x69c454880d0585 0x1dc4556808d072e 0x2f3c1f884070df6) (w 0xc6c0f180bd1216 0x57415f835d06da 0x80c1e880ad00ee 0x4ac5698505040a)))) (q (q (q (w 0x26b42f6408d825e 0x1e042b688e50972 0x85434640ad8efa 0x242c5d1839707e2) (w 0x1cac4c4872f1166 0x141410280ad011a 0x2a407780aa811b 0x57c06e80e90e5e)) (q (w 0x8c1018ad3011a 0x7ec10840238276 0x14040288089011b 0x1e043c2875f156e) (w 0x1562054c505040a 0x2b61fd80ab98ae 0x16b40c88539113d 0x140405ec20f0546))) (q (q (w 0x315c3ad8c590bda 0x44c03284010eb2 0x12e44858505040a 0x2b406e80d3825e) (w 0x2a4472890b06fa 0x8c282820503c2 0x141410240238276 0x129c0b040a9876a)) (q (w 0x27404a807710ea 0x284c0f183970746 0x1dac3b387610086 0x1c8c05481190276) (w 0x200c108409d8046 0x2cec003808903f6 0x2a43b3809d0ea6 0xa2011c0230e46)))))))) (q (q (q (q (q (q (w 0x232014c0710a0a 0x1e043c28ab70a02 0x9bc018409d800e 0x2c00040a98136) (w 0x2e04280a902ce 0xe9c1198b290025 0x141403880230136 0x4c442d82368027)) (q (w 0x2c3b4801302ce 0x2e03880230a0a 0x25ea009c09b0001 0x18e41a684bf0ae6) (w 0xfe421384290202 0x169c41b859d0b3e 0x1d94159813b0ed6 0x1da440187670ec2))) (q (q (w 0x4e011800b0026 0xf40f6883d0169 0x3428088e906ba 0xfec072400d8002) (w 0x1d64192839d12f2 0x3608981b3001a 0x9d41ce80510119 0x400c800d0eba)) (q (w 0x662f4805b001b 0xf63ad88b112f1 0x62a006c019001a 0x8a00cc0a30166) (w 0x36009800b001a 0x7ec00381f90421 0x1d9c4018b3b0ea6 0x4c00680518eca)))) (q (q (q (w 0x24ac19f400b8016 0x148c22584c90a72 0x7cc454819b084e 0x2ab410b839706ba) (w 0x4841f88401080e 0x1e1402684ed112e 0x1bec3be87711162 0x11a006c1410276)) (q (w 0xd7413381250d82 0x67c558816302be 0x30e4113819b01d2 0x61c14481f30592) (w 0x28409081af001e 0x6a2007c88f032a 0x2eec2b888e30536 0x10345d787ab067e))) (q (q (w 0x4e38186a104ca 0xe8c1cd84070179 0x242c5e78875129a 0x140400984b91166) (w 0x143c5d786968027 0x4ec1e8800f0026 0xd02009c00d0282 0xc8c2d684c90b2e)) (q (w 0x15b443a894d112e 0x1db43c084b91216 0x170400680130dee 0x36011800b0276) (w 0x1eac19f88e30129 0x504007401384ca 0x1dac0098042801f 0x1d9c40180530ec2))))) (q (q (q (q (w 0x1d9c00786950eca 0x50409d800d0eca 0x1fa006c0230016 0x89a007c15f01d2) (w 0x3b2002c115000a 0x3a402b815f023a 0x4c22d80f48027 0x672009c0d1000a)) (q (w 0x4c06880150252 0x34a009c195137a 0x315c05580dd11a6 0xd8404e40438ebe) (w 0x10c1fd879314ea 0x74a01ec03d0a02 0x4c01e875900ca 0x8c0058141001a))) (q (q (w 0x2e0a0800d00a2 0x3611181750049 0x4e0148a470409 0x34440440238a0a) (w 0x2ec19e403d8016 0x207439640438a2a 0x1eac02440478e52 0x11c2f882d51476)) (q (w 0x66c1ec885c808f 0x2c104835d008e 0xec142802d008a 0xbc423f404783c6) (w 0x11c03b816312c6 0x78c005803b050a 0x11e00580230276 0x11a2024c47f0d89)))) (q (q (q (w 0x78c055803b050e 0x2c01180470276 0x58c4b18048808f 0x136409872e8093) (w 0xd0442e80b70cc2 0x66c60982530fb2 0xc4407b827304fe 0x87c005803b008a)) (q (w 0x2c011804700c2 0x2fc188804280a3 0x10e005804701a2 0x217439487b70e5d) (w 0x9fc0cd8c1304a6 0xc4407b827300b2 0x144021803b008a 0x11c10f800b0046))) (q (q (w 0x44402686c48047 0x1160888be88087 0x6a026c2850e55 0x35455f401b8742) (w 0xa7c50581de80a3 0x14e245803504d6 0x1cb43958ceb0e5d 0xafc01c8c2080af)) (q (w 0x24fc01cc2030636 0x11c011811d0282 0x16e030800a80b3 0x14c0d2861510b9) (w 0x584074847f00ee 0x474005804502be 0x16401480470046 0x2e74073402380b6)))))) (q (q (q (q (w 0xa60b18077015e 0x2a023c04508fe 0x5b2009c5050026 0x89c66f84191232) (w 0x93c1aa844511ee 0x1e5c33e85b908a2 0x122456982e911ea 0x80c08a8123021e)) (q (w 0x2c011803d1012 0x2b4c07481aa80a7 0xe403b81630912 0x8c005803d00a6) (w 0xb2c171403d8026 0x111447a40538452 0x14e24482e300a6 0xd442ee838b0439))) (q (q (w 0x14e24480530806 0xf60058023007a 0x2c08e8489001d 0x7c2007c03d0046) (w 0x14447b803907ca 0x202447a867d014e 0x3c029848915a6 0x8c0058013007a)) (q (w 0x4e0df8226801f 0xaa011c00f0136 0xc4419e82e115e6 0xea407e403981ee) (w 0x264162802500ce 0x49c11983b10272 0x2c272803900aa 0x8c018800f0136)))) (q (q (q (w 0x2b4c2a585dc8047 0x8c00581950912 0xa241c84023801e 0x3c08181ce804b) (w 0x4e007811f0026 0xac1dc80ff01e9 0xb1407a403185c2 0xd041298c13036e)) (q (w 0x87c01c81270062 0x8c00584e50026 0x940024013801e 0x160078195022a) (w 0x98c07b8a91058d 0x2c009800500c2 0x7c0af4005801e 0x474604400b82c2))) (q (w 0x3c00281090122 0x3e18880be800b 0x4e00281e50fb5 0x7e2818bd10009) (w 0x140c00282cd044d 0x43c084402383ca 0x211c5348786804b 0xc60f0833d098a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019163707097185),(1,1058459173472329774),(2,1884206),(3,647179),(4,2515315926082910686966831789522959),(5,212999),(6,1125993375666913326),(7,137450363240509),(9,1117006518987997230),(10,98967590600851),(11,1139547608815599769),(12,99516339675270),(13,17780452880200810451998235929377652742),(14,4612172463265928306722),(15,136355147014190),(16,309521281543996140074788323362),(17,9150386795312189685806),(18,1548459),(19,136349039394862),(20,510086308804388743936496484374),(21,10201333784),(22,9298276032309093031978),(23,37481164997557534188757026),(24,76171477274737772661055548),(25,136904701501593),(26,15100780689),(27,932323193627697223),(29,9298276034515498877034),(31,549956122638183637055299689040324820525090),(32,68009715026031669142495374),(33,1135030813369745456),(34,9298212979171302752310),(35,343043510339234927090794274784207947841582),(36,1013409982186717198),(37,1053897294896291867),(38,9298212981918470160426),(39,32040334496790677607899159),(40,16443400347),(41,136904634540238),(43,9298276034512276652086),(46,247613095872071463696177643526),(47,12148170899),(48,2072801),(49,385059),(53,12685058205),(55,1139547610694828239),(56,2056427),(58,100610615935023),(60,15772000427),(61,15100739608),(64,14564114486),(66,15771983918),(68,5302050823),(71,61057026490673648194641966),(73,23576710133417695477161994),(75,827440),(81,10537361547),(82,54980883374114),(88,515043508537341656271311437958),(89,10537361555),(90,14094483606),(95,137451571331226),(99,138555109376028),(102,137451571396762),(104,2072827),(110,8389402650),(112,309521583516948913874618408966),(113,8389435452),(118,137450900242586),(120,1053968768855891987),(123,103366039781530),(124,1342130966025822218),(125,307045703659991320075237269538),(132,250),(133,54978735783950),(134,68726658031658),(135,16845873323),(137,13825253473),(138,11611234350),(140,450601),(141,264949393471234821048244518918),(143,11476754478),(145,16845791403),(150,12684992669),(153,1062944630352519214),(154,2056419),(155,12282175635),(157,253),(159,1117019716349132998),(160,235),(161,1135036313881903306),(165,8120623151),(167,139103321661585),(169,54978802999310),(170,1139539913509298381),(171,123159127916625),(173,6936795525814429106327),(178,6936795525814429106322),(183,168229104672791),(184,1135043453592666141),(189,139104932954293),(190,91819019944070),(191,138004280434854),(192,98416089710726),(193,1117019710979915910),(194,14905419600110310195234),(196,95117554827398),(203,139100369076378),(204,8523413666836244979726),(208,91263156469785),(215,95117487751214),(216,127004935774254),(217,8120967241),(218,1040455771018895529),(220,127005875298350),(221,127004801294382),(222,127005875183751),(223,1499283),(224,1035920284480225327),(226,98968060395688),(228,123709152239766),(229,927827845304074318),(230,927821796849270799),(238,264949393581915285490501992470),(240,1135020368009633846),(242,129204562903086),(243,136904701501582),(244,851277097871843374),(246,14497136790),(249,16711606438),(250,1125999973810520210),(251,1130516764288786510),(253,606227),(254,9335174026812435374233),(255,139100436144298),(256,96766755168302),(259,3154403342),(260,1053956125547126926),(268,14497235094),(270,14497251526),(273,137451101569178),(274,15503917257),(275,94018043166766),(277,8486430115488344629263),(278,8523413689381267243055),(287,623959260079286398260521345058),(288,97318256042030),(289,97318255845422),(291,94019452526638),(292,118760544723082),(293,129204831494301),(294,180243),(296,121510599155912),(298,1058459725644046478),(300,54978735783953),(302,9298276034508116017194),(308,97318121644078),(310,9298276034513887756330),(320,9298167932727319068718),(326,1400987),(327,100067639189650),(334,30226724573093377717182498),(339,1121523314097201198),(347,136904298438801),(358,1117019716348600366),(375,1013425928460714128),(379,103915459821614),(409,123707272380444),(413,136904701501455),(417,136353267761199),(418,100060860121135),(423,1135043460572577885),(425,30239791308823),(428,1040428282355720238),(429,810742502202245275),(434,79724190720046),(440,127008760717358),(444,9150625516330956423214),(447,136904701649103),(448,14497234967),(449,1121523315976249390),(456,98967590625448),(466,9187451382855408959526),(473,1040455770146414638),(475,15503917263),(478,6510190640),(482,9150625516329815359534),(490,98967590600871),(499,8389558349),(510,1823976541990764550),(525,127008761307289),(549,1837523629186318408),(556,12175328513094859251722),(559,255045873156951779398740230154),(574,16616587303057544092882480982233595910),(578,1823983689890152463),(589,450386354170511374),(610,8120664119),(622,128652524994609),(632,309515236545922659105659748386),(637,136904298872982),(641,1917155),(642,1884387),(649,127007485771922),(654,309515235217572420619851751430),(678,1117019716348870822),(688,66526963761208),(706,15101190345),(715,297138254189013385769539436578),(760,66527634972710),(774,14315123789751604543522),(777,15089887040847405711394),(793,3186987),(817,1053922586415644778),(832,136904298856608),(886,927821796849270862),(900,1117005969499996217),(906,136351656902713),(908,9298212968720438624282),(965,1134986279256711183),(981,458769),(991,463901001410535466),(996,458799),(1003,66524144877606),(1005,136355147210959),(1007,3691192334),(1009,16712007833),(1012,1135020366264647741),(1019,16712106137),(1020,1117015865104793657),(1025,1053968771675086944),(1037,1135035759427665981),(1039,123155772080155),(1046,138553498763357),(1059,1117021357562339383),(1070,8120623152),(1081,1135020363916157006),(1088,68726658039856),(1092,12148154512),(1095,13893034119),(1100,138001998069906),(1105,819734300642893839),(1110,8389066781),(1113,68726658187338),(1119,5301813265),(1121,127007687565462),(1124,5301985306),(1134,8634085146068742012954),(1137,56631425966121),(1140,66527366496326),(1156,53331616120846),(1157,8389402704),(1173,15089999657227509891106),(1177,127558852821199),(1180,1450044),(1190,68727262240860),(1201,237582),(1220,1053968768856514614),(1226,1135043460975263849),(1242,6510280783),(1255,8389402703),(1258,1053965467771469903),(1263,1135043459364593742),(1277,127007485812883),(1283,1008925625757204537),(1296,127008761307302),(1297,96768432914478),(1299,15637250096),(1302,3691372569),(1305,29922832695026112912244742),(1307,127008760782983),(1309,1135033560404377661),(1317,9298285042264240914602),(1320,1008892086827352125),(1324,7248609327),(1343,1134986279055695888),(1354,481942341645951023),(1358,66527702081583),(1363,128108205908136),(1368,58830784872486),(1370,16711885004),(1382,927841582420713487),(1387,58830852251686),(1421,1135044010731446439),(1423,8388993053),(1444,8634004068080235757582),(1447,463901001410535438),(1449,9150620988537844391975),(1453,491567),(1455,94018513068170),(1494,13724936103170975105074),(1514,936862535235256395),(1515,113259563843727),(1517,66527366348848),(1524,9298212968724331462710),(1532,1135030261869453400),(1536,96768164479022),(1538,936862535503691847),(1545,96768433111086),(1552,93469629595694),(1554,1121523315305406631),(1564,100615112966278),(1570,8634085146072768577628),(1579,1135035762783133774),(1580,9298212968718291025980),(1586,136904768544919),(1594,1008906382290452540),(1601,56825417187140971892138077),(1605,9298212978621546463246),(1609,127005875372078),(1627,3154460710),(1629,932356183070220359),(1633,116010692018355),(1636,9335178538108778414261),(1642,7969682573058819367055),(1645,68726658039855),(1651,9298212968719096487984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2493993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1dc2e6890903ed 0x140bf83c50a66 0x8fc278829c8073 0xf543eb829302f2) (w 0xd7401c819b0362 0x11bc2388225027e 0x44c08c81b30ac2 0xb540688503000a)) (q (w 0x273c3ae403990ba 0x78401880390f0e 0x9406680d10502 0x960f28013022a) (w 0x1bfc12e80890035 0x211c167825f0eea 0xcf419f84c50e12 0xc4409d80570232))) (q (q (w 0x2e40f2801303c6 0xe7412e401b8046 0xcf42628709108e 0x137408686928063) (w 0x1c1fe403d8d42 0x2243818779030a 0x31c3f488ad063e 0x1eac109803d006a)) (q (w 0x9b408c82d510ba 0x33406880450062 0x4c0f180250036 0x1e01180b903ca) (w 0xb5412980271445 0xc4402b833d067e 0x1c07680f701a2 0x48c084400783ca)))) (q (q (q (w 0x50400f4013800e 0x7fc11181c48037 0x131402b401f81a2 0x2fc0068311004e) (w 0x13b401c834e801b 0x1fe438483fb03c2 0x2d22011c33f0682 0x1dc01381570fae)) (q (w 0x8c1298a230402 0x140c002854d0336 0x5ac24581168047 0xaf4161871501d2) (w 0x9610082530086 0xbbc02380e90391 0x8c01288890052 0x60c14781930552))) (q (q (w 0x15340cd82cd04e6 0x1fe2011c503000a 0x1c54384848b136a 0x8642378081057a) (w 0x9cc01180d7019e 0x140c002854d0336 0x4c003801f001a 0x2f5a006c1410036)) (q (w 0xd641478c2104d2 0x6c006818f0362 0x1e0098007000a 0xdac51082470411) (w 0x140428503010a 0xc4449c81e8801b 0x7e14680068027 0x60a011c1a117d1))))) (q (q (q (q (w 0x9600280b30146 0x31c1a082d502e1 0x288c129802517d2 0x140b0807706e2) (w 0x140c00f8007023a 0x1e09d81410036 0x6e1bc81b51925 0x6c00fc1350211)) (q (w 0xac2003c005000e 0x7b405a85d30196 0xe0c1c8852b00be 0x43c08a80850a06) (w 0x6e00280070212 0x1774157845701b1 0x17c00d85290bae 0x21428183830722))) (q (q (w 0x6e08a8005000e 0x16e429585d30439 0x21428183830722 0x960038115000a) (w 0xac4012852918c9 0x43c02f801b018a 0x140c1c183910212 0x2140038115000a)) (q (w 0x1f7c48486b08037 0xadc012c28103c2 0xe0c1c8805f032e 0x1400380850a06) (w 0x1240124027822a 0xabc66a8027804e 0xe4402f81970bb2 0x45404285030706)))) (q (q (q (w 0xa603b8005000e 0x962488aa70049 0x47c0148b5f004d 0xe0c1c8805f032e) (w 0x1c08a80850a06 0x27c0128077000a 0x14c4600835d00ee 0x47c006801b0a5a)) (q (w 0xe44113805f032e 0x1c04285030706 0x1a006c115000a 0x14006824303ce) (w 0x94c67382808037 0xd41384025810a 0x8c0b5802a804f 0x16541f886811112))) (q (q (w 0x9401384e504a6 0x90429685330036 0x89c02f8197001a 0x21428183830722) (w 0x3608a8005000e 0x21428183710009 0x412006c28d001a 0x4d400dc5130836)) (q (w 0x8e006800503ea 0x3dc0ad8cc31185 0xdac1538015025a 0x8c0068005000e) (w 0x1dac5288c74804b 0xcc416846f09d6 0x1c09d837f076e 0x31d2012c025000a)))))) (q (q (q (q (q (w 0xdfc019882d09d6 0x11bc00280070276 0xc4403582ad0bb2 0x8c012805f01ee) (w 0x712011c00d000e 0x79412581f50006 0x4c0b2400380e2 0xf2409981728027)) (q (w 0x1224039815102b2 0x1c10c8491156a 0x56c66180c9025a 0x4c00a812d01ee) (w 0x1400185030766 0x2752001c023001a 0xbdc1b2815709da 0xc4462c83370312))) (q (q (w 0x207a009c13b105a 0x322c0b080e30096 0x4c00a82f700ee 0x4ec416831118b2) (w 0x962758c448027 0x56c661821908de 0x4ec416801301ee 0x1428183b30006)) (q (w 0x4e0118141001a 0x1dc177838102c5 0xcdc0c482f706ca 0x9e00384890276) (w 0x8846098c250491 0xecc0138011002a 0x1c24480050a06 0x56c66184fa8023)))) (q (q (q (w 0x1c009801101ee 0x5040018023001a 0x304c04782708007 0x22640ac852904a2) (w 0x1fdc55a810500da 0x175c2a280f70302 0xaac00280070bb2 0x1ac07b805f0552)) (q (w 0xc1118193031e 0x2fe45034011801a 0x176419e846f0912 0x92009c311055a) (w 0x17642378489105a 0x4ec00980f70556 0xc008822300e2 0xe00680070046))) (q (q (w 0x50428189fb0035 0x662008c003000a 0x72c0be8663039a 0x4e00280b30146) (w 0x1e2c2b686870b2d 0x1fa440d82cf117e 0x6bc129833f0682 0x82c0b080771446)) (q (w 0xecc009835b17d2 0x170428d81410a06 0x4408e80050276 0x4e003800d0006) (w 0x20b438c80dd11b9 0x1ec02887f6802b 0x3a4077801509f6 0x5045f4811d02be))))) (q (q (q (q (w 0xc00880130032 0x28da001c0070276 0xc0dd8c21003e 0x7ca001c005001a) (w 0x1400380030372 0x1e144ca8a948007 0x1ca2002c72f0f02 0x25c5a982d5005e)) (q (w 0x96c65b80630f92 0x32dc115823a800f 0x934519400d84b6 0x12141f384588023) (w 0x61404185a70cb6 0x25c11d8b530c26 0x96c65b83230642 0xf445ad8063000e))) (q (q (w 0x1e41c881c70686 0x4e0f180030a9e 0xec016814b0099 0x78c0018013002b) (w 0x13c0b040138276 0x75452c401982c6 0x82c2b581850037 0x3440078b5a803f)) (q (w 0x292a007c0130006 0x25c0388563003e 0x6c08d401f84b6 0xec00a80050ada) (w 0x21c05c8485003e 0xa6c04b849b02ca 0x1f2412d80630622 0x4c001850516b6)))) (q (q (q (w 0x55400b4005801e 0x14143df800d0d72 0x11f2006c00304b6 0x78c11a81650172) (w 0x28b408c800d001f 0x1f2414d8311000a 0x18c24d808716b6 0x36001825b012e)) (q (w 0xd14006806f0e41 0xc12d80050a0a 0x167c2b88010801b 0x1fdc29985a514b2) (w 0x2d6c3e4829b0fc6 0x18c24d8083010e 0xad4001825b012e 0x32dc3be86b906a6))) (q (q (w 0x96c3e481e30f7e 0x460018119145a 0xff423e866b007d 0x46400881650172) (w 0xa6c18880050b82 0x21c0068b5b0f92 0x25c031849b0106 0x932008c00304b6)) (q (w 0x444c4800901e2 0x17a400285c10936 0x2d6c3e4829b00c6 0x34001825b012e) (w 0x1e0428e815e8013 0x2d6c11c87bf06a6 0x21c3e482cf0232 0x18c12d80970216))))))) (q (q (q (q (q (q (w 0x42c043800f001b 0x46404b8311059e 0x96c5ad87c900c6 0xe5c02e84aa801f) (w 0x242c25c84070802 0x10c12a87230286 0x1dc0438083159a 0x964085825b0d1a)) (q (w 0x3c36f87250e5e 0x18cc07c400f8a0a 0x1df401087808023 0x78c05c81648027) (w 0x4c0d187bf08fa 0x126c18882cf010e 0x1f240318119012e 0x2b3200ac25b16b6))) (q (q (w 0x8d45588077006e 0x1cac0858cdb1166 0x1ca43978989009a 0x3c00a86df0e4a) (w 0xb3c15e400f8b82 0x24007401584ee 0x46a002c0050006 0x3cc12b8ad70a1a)) (q (w 0x58c5a7801901e2 0x54a004c177002a 0x62007c235045e 0x2ad41d24017840e) (w 0x1a00cc0030346 0x17a42a780030462 0x8e40f18222800f 0x68c0028071000e)))) (q (q (q (w 0x1e001854f002e 0xc003814b0efd 0x641398196800f 0x1ae429981fc802f) (w 0x15f400b8a2d14b2 0x14003817b0ad6 0x1c411140078006 0x5c0f1800c802f)) (q (w 0x1e0018005000e 0x177a006c0110c19 0x5ec2db856b144e 0x1b7c2f480fb0e5a) (w 0x7ec22f40118e4a 0xc8c0f18397196e 0x4439780170286 0x20c56688a304aa))) (q (q (w 0x2d6c08587c900ee 0x1c94394808104b6 0x14142a780070dbe 0x1e00180050526) (w 0x14e4052809303b9 0xdec28681eb02ee 0x460d18ab1152a 0x83c00880830019)) (q (w 0xb4465b8009012e 0x96c5ad87c900c6 0x3614980098346 0x1dfc008c0d11991) (w 0x1f2416a83110026 0x3437b825b16b6 0xfc45ea855a801b 0x23a45ed823506ba))))) (q (q (q (q (w 0x2ac2009c0770be2 0x3c1f88397180a 0x1cbc0268cdb1166 0x2b34009872d0022) (w 0x42c12d831100ee 0x1ca44c4872b16b6 0x1c00686df0e4a 0x1a7a002c0050006)) (q (w 0x1f4343869701c2 0xb3c15c847c800f 0x1f245ad825b0232 0xc00586f70eda) (w 0x22005c11d02be 0x3c400581a3002a 0x504002811d02be 0x4c5d640098006))) (q (q (w 0x2d6c12d816f0536 0x1cac39489890f92 0x19e431d88c90e42 0x5840af80f1090a) (w 0x5040018005023a 0x2e2f480090dbe 0x164c1cb8cbb0a49 0x15b445982350462)) (q (w 0x1cac3948989009a 0x1c84005872f00ee 0x47400488c902c2 0x1600180050282) (w 0x58c12d83530479 0x315c00e40098006 0x2404586eb0ebe 0xc09d80050a36)))) (q (q (q (w 0x76c11640098282 0x5042818a211266 0x2600180050012 0x78439189630665) (w 0x4ec0048003159a 0x140048081076e 0x2612d8074800b 0x2e12d80970149)) (q (w 0x1d6c3e4802116b5 0x24375875f04b6 0x50400180050a36 0x112a006c5c10276) (w 0x13c4495894d0b5a 0x14041de840711c6 0x1d6c3e48b5b1102 0x1d54375875f0ea6))) (q (q (w 0x3412d80090eb2 0x4ec0a08003000a 0x253416f84f0801f 0x1d6c3e48b5b0366) (w 0x1d7c3a9875d13be 0x3c00487550dd6 0x4ec0a08003000a 0x3c0068052801f)) (q (w 0x25340e58c82801b 0x21cc3af87e90dda 0x53c09b816b037a 0x1a4c17083110d62) (w 0x1d6c12c87c916b6 0x243aa86eb0eba 0x3c0a08003000a 0x53c3584009801a)))))) (q (q (q (w 0x2a74170869318ae 0x25c3ac875d04b2 0x18c12d87c90016 0x504001800d0012) (w 0x30c2d04009801e 0x143c52c400b8182 0x18c085400d8a1a 0x2419d8003001a)) (q (w 0x7cc58d81c0801f 0x4ec007888f0006 0x1f6a007c0050012 0x4600780090282) (w 0x200c085825b0025 0x343b287670ed2 0x5a402086b8802b 0x1dfc34d8a3b05c2))) (q (q (w 0x1e142808012802f 0x10405840138f0e 0x6620c816900d2 0x1a7c53f800b0499) (w 0x2c7c0638019000e 0x30e403080170026 0x2d6c12d8077010e 0x9640df810b0f92)) (w 0x400a8585001a 0x440a0800300c6 0x223c0028009001e 0x50012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h16 h31 h32 h45 h55 h56 h57 h59 h61 h64 h79 h92 h95 h96 h97 h107 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2493993 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1064,(R u56 Z2025 56),(R u127 Z3255 127)⟩,⟨Z310,(R u57 Z1251 57),(R u107 Z2250 107),Z3868⟩,⟨(R u107 Z554 107),Z1491,(R u57 Z2499 57),Z4014⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),Z2799,Z4157⟩⟩,⟨⟨(R u1 Z100 1),(R u82 Z1113 82),(R Z2060 u120 120),Z3489⟩,⟨Z353,(R u18 Z1305 18),Z2275,Z3917⟩,⟨(R u15 Z620 15),(R u32 Z1513 32),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4038⟩,⟨Z934,Z1868,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),Z934⟩⟩,⟨⟨Z185,Z1156,(R u98 Z2145 98),Z3613⟩,⟨(R u1 Z420 1),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u45 Z2339 45),Z3941⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R u56 Z2665 56),Z4064⟩,⟨Z966,(R u98 Z1936 98),Z3071,Z966⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1199 32),(R u107 Z2214 107),Z3732⟩,⟨Z492,(R u32 Z1413 32),(R u127 Z2416 127),Z3984⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1765,(R Z2747 u119 119),Z4133⟩,⟨(R u82 Z1012 82),Z1985,(R u127 Z3152 127),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1074,Z2029,Z3319⟩,⟨(R u15 Z318 15),Z1264,(R u107 Z2255 107),Z3899⟩,⟨Z575,(R Z1495 u95 95),Z2541,Z4018⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R u56 Z2872 56),(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1120 82),(R u57 (R u45 Z2083 45) 57),Z3496⟩,⟨Z392,(R u82 Z1322 82),(R u45 Z2294 45),Z3922⟩,⟨(R u15 Z630 15),Z1532,Z2630,Z4044⟩,⟨Z938,Z1882,(R u57 Z2968 57),Z938⟩⟩,⟨⟨(R u1 Z205 1),(R Z1176 u95 95),(R u98 Z2154 98),Z3637⟩,⟨(R u65 Z440 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2344,Z3947⟩,⟨(R (R Z695 u16 16) u142 142),(R u34 (R u1 Z1669 1) 34),Z2693,Z4088⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z3091,(R u18 Z971 18)⟩⟩,⟨⟨Z275,Z1214,(R (R u107 Z2220 107) u123 123),Z3774⟩,⟨Z512,Z1453,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3991⟩,⟨Z818,(R u107 Z1780 107),(R Z2752 u119 119),Z4139⟩,⟨Z1038,(R Z2007 u119 119),Z3177,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1083 18),Z2039,Z3327⟩,⟨Z330,(R Z1286 u121 121),(R u107 Z2259 107),Z3904⟩,⟨Z606,Z1500,(R u34 (R u18 Z2561 18) 34),Z4026⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1132,(R u34 Z2119 34),Z3505⟩,⟨Z401,(R Z1337 u92 92),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3928⟩,⟨(R u45 (R u15 Z634 15) 45),Z1536,(R (R Z2646 u119 119) u123 123),Z4051⟩,⟨Z950,Z1905,Z2981,Z950⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3644⟩,⟨(R u65 Z447 65),(R u32 Z1399 32),Z2369,Z3954⟩,⟨Z718,(R u98 Z1736 98),Z2706,Z4101⟩,⟨(R u18 Z982 18),Z1958,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 Z982 18)⟩⟩,⟨⟨Z288,(R (R Z1234 u96 96) u120 120),Z2235,Z3813⟩,⟨(R u15 Z524 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2465,Z4000⟩,⟨(R (R Z827 u79 79) u96 96),(R u107 Z1792 107),(R u56 Z2757 56),Z4143⟩,⟨Z1046,Z2011,(R (R (R Z3200 u61 61) u64 64) u190 190),Z1046⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1094 18),Z2046,Z3385⟩,⟨Z342,(R u18 Z1297 18),Z2266,Z3911⟩,⟨(R Z615 u92 92),(R u32 Z1504 32),(R u98 (R u82 Z2587 82) 98),Z4032⟩,⟨(R u82 (R Z916 u66 66) 82),(R u45 Z1854 45),(R u57 Z2922 57),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3559⟩,⟨Z406,Z1349,(R u45 Z2332 45),Z3934⟩,⟨Z652,(R u32 Z1617 32),(R u56 Z2654 56),Z4058⟩,⟨Z961,(R u34 Z1917 34),Z3007,Z961⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1190 32),(R u107 Z2200 107),Z3668⟩,⟨Z455,(R u32 Z1406 32),Z2375,Z3960⟩,⟨Z722,(R u98 Z1742 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4108⟩,⟨(R u82 Z999 82),(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 Z999 82)⟩⟩,⟨⟨(R u15 Z302 15),Z1241,Z2241,Z3848⟩,⟨(R u107 Z542 107),Z1480,(R Z2485 u128 128),Z4006⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R u56 Z2768 56),Z4151⟩,⟨Z1053,(R u56 Z2017 56),(R Z3226 u128 128),Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1065,Z2026,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u15 Z314 15),(R u57 Z1254 57),(R u107 Z2252 107),Z3895⟩,⟨(R u107 Z558 107),Z1492,Z2511,Z4015⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),(R Z2802 u120 120),Z4160⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1114 82),(R Z2063 u120 120),Z3491⟩,⟨(R (R Z378 u16 16) u136 136),(R u18 Z1306 18),(R u45 Z2281 45),Z3918⟩,⟨(R u15 Z621 15),(R u32 Z1515 32),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4041⟩,⟨Z935,(R u45 Z1872 45),(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),Z935⟩⟩,⟨⟨(R Z190 u66 66),Z1158,(R u98 Z2148 98),Z3632⟩,⟨(R u1 Z421 1),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2341,Z3943⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2671,Z4079⟩,⟨Z967,(R u98 Z1937 98),Z3085,Z967⟩⟩,⟨⟨(R u65 Z238 65),(R u56 (R u32 Z1200 32) 56),(R (R u107 Z2217 107) u123 123),Z3756⟩,⟨Z498,Z1418,(R u127 (R u107 Z2425 107) 127),Z3985⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R Z1768 u43 43),(R Z2748 u119 119),Z4134⟩,⟨Z1023,Z1988,(R u127 Z3154 127),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1076,(R u56 Z2030 56),Z3321⟩,⟨(R u15 Z320 15),Z1267,(R u107 Z2256 107),Z3900⟩,⟨(R (R Z588 u16 16) u140 140),(R Z1496 u95 95),(R u34 (R u18 Z2551 18) 34),Z4020⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R u56 Z2875 56),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1126,(R u107 Z2094 107),Z3498⟩,⟨Z395,(R u82 Z1323 82),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3923⟩,⟨(R u45 (R u15 Z631 15) 45),Z1533,(R (R Z2641 u119 119) u123 123),Z4045⟩,⟨Z940,Z1894,(R u57 Z2969 57),Z940⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3639⟩,⟨(R u65 Z441 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2345,Z3949⟩,⟨Z701,(R u34 Z1716 34),(R Z2696 u120 120),Z4091⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 Z972 18)⟩⟩,⟨⟨Z281,(R (R Z1230 u96 96) u120 120),(R (R u107 Z2221 107) u123 123),Z3799⟩,⟨(R u15 Z513 15),Z1455,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3993⟩,⟨Z821,(R u107 Z1789 107),Z2753,Z4140⟩,⟨Z1039,(R Z2008 u119 119),Z3197,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1087 18),Z2041,Z3328⟩,⟨Z332,Z1288,Z2261,Z3906⟩,⟨(R Z612 u92 92),(R u32 Z1501 32),(R u98 (R u82 Z2577 82) 98),Z4027⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1135,(R u34 Z2122 34),Z3517⟩,⟨Z402,Z1341,Z2329,Z3931⟩,⟨(R u45 Z637 45),Z1545,Z2647,Z4053⟩,⟨Z951,(R u34 Z1906 34),Z2991,Z951⟩⟩,⟨⟨(R u1 Z213 1),Z1182,Z2166,Z3651⟩,⟨(R u65 Z449 65),(R u32 Z1400 32),Z2370,Z3955⟩,⟨Z719,(R u98 Z1737 98),Z2707,Z4105⟩,⟨(R u18 Z983 18),Z1962,Z3111,(R u18 Z983 18)⟩⟩,⟨⟨Z293,Z1235,Z2236,Z3816⟩,⟨(R u15 Z529 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2474,Z4002⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1795 u97 97),Z2761,Z4144⟩,⟨Z1048,Z2013,(R (R (R Z3201 u61 61) u64 64) u190 190),Z1048⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1103 82),Z2052,Z3422⟩,⟨Z345,(R u18 Z1299 18),Z2267,Z3912⟩,⟨(R Z616 u92 92),Z1509,Z2594,Z4033⟩,⟨Z917,(R u45 Z1860 45),(R u57 Z2932 57),Z917⟩⟩,⟨⟨Z139,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2132 34),Z3560⟩,⟨(R u1 Z408 1),Z1355,(R u45 Z2333 45),Z3935⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2655,Z4059⟩,⟨Z962,(R u34 Z1918 34),(R Z3013 u121 121),Z962⟩⟩,⟨⟨(R u65 Z231 65),(R u56 (R u32 Z1191 32) 56),(R u107 Z2203 107),Z3670⟩,⟨Z469,(R u32 Z1407 32),(R Z2377 u109 109),Z3981⟩,⟨Z723,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4109⟩,⟨(R u82 Z1000 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z3121 u92 92) u123 123),(R u82 Z1000 82)⟩⟩,⟨⟨(R u15 Z305 15),(R u57 Z1242 57),Z2242,Z3849⟩,⟨Z546,Z1481,(R Z2486 u128 128),Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2778,Z4152⟩,⟨Z1057,(R u56 Z2019 56),(R Z3227 u128 128),Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1069,(R u56 Z2027 56),Z3317⟩,⟨(R u15 Z315 15),Z1256,(R u107 Z2253 107),Z3896⟩,⟨(R Z559 u79 79),Z1493,(R (R Z2538 u97 97) u121 121),Z4016⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R Z2805 u120 120),Z4161⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1115 82),Z2064,Z3493⟩,⟨Z384,(R Z1311 u154 154),(R u45 Z2283 45),Z3920⟩,⟨(R u45 (R u15 Z622 15) 45),(R u32 Z1516 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4042⟩,⟨Z936,Z1875,Z2965,Z936⟩⟩,⟨⟨(R Z191 u66 66),Z1161,(R u98 Z2151 98),Z3633⟩,⟨(R u65 Z434 65),Z1381,Z2342,Z3944⟩,⟨Z681,(R u34 (R u1 Z1666 1) 34),Z2681,Z4085⟩,⟨Z969,(R u98 Z1942 98),Z3086,Z969⟩⟩,⟨⟨(R u65 Z239 65),(R u56 (R u32 Z1202 32) 56),(R u107 Z2218 107),Z3765⟩,⟨(R Z509 u66 66),Z1447,Z2435,Z3986⟩,⟨Z814,(R Z1770 u43 43),(R Z2749 u119 119),Z4135⟩,⟨Z1027,Z1991,(R u127 Z3165 127),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),(R u56 Z2031 56),Z3323⟩,⟨Z323,Z1273,(R u107 Z2257 107),Z3901⟩,⟨(R (R Z590 u16 16) u140 140),(R Z1497 u95 95),(R u34 (R u18 Z2557 18) 34),Z4022⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R u56 Z2878 56),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1129,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3500⟩,⟨Z396,(R u82 Z1332 82),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3924⟩,⟨(R u15 Z632 15),Z1534,(R (R Z2642 u119 119) u123 123),Z4048⟩,⟨Z941,(R (R Z1900 u97 97) u109 109),(R u57 Z2971 57),Z941⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),Z3641⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),Z2367,Z3952⟩,⟨Z702,(R u34 (R Z1729 u2 2) 34),(R Z2699 u120 120),Z4093⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 Z974 18)⟩⟩,⟨⟨Z282,(R (R Z1232 u96 96) u120 120),(R (R u107 Z2222 107) u123 123),Z3800⟩,⟨(R u15 Z517 15),Z1464,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3994⟩,⟨(R (R Z824 u79 79) u96 96),(R u107 Z1790 107),(R u56 Z2755 56),Z4141⟩,⟨Z1043,(R Z2009 u119 119),(R (R (R Z3198 u61 61) u64 64) u190 190),Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1088 18),Z2042,Z3382⟩,⟨Z333,(R u18 Z1290 18),Z2262,Z3909⟩,⟨Z613,(R u32 Z1502 32),(R u98 (R u82 Z2583 82) 98),Z4028⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1141,(R u34 Z2125 34),Z3521⟩,⟨Z403,Z1343,(R u45 Z2330 45),Z3932⟩,⟨(R u45 Z638 45),Z1546,(R u56 Z2652 56),Z4056⟩,⟨Z952,(R u34 Z1910 34),Z3003,Z952⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1184 32),(R u107 Z2197 107),Z3661⟩,⟨(R u65 Z450 65),(R u32 Z1401 32),Z2371,Z3956⟩,⟨Z720,(R u98 Z1739 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4106⟩,⟨(R u18 Z985 18),Z1965,(R (R Z3118 u123 123) u128 128),(R u18 Z985 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1236,Z2239,Z3823⟩,⟨(R Z536 u43 43),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2482 u128 128),Z4004⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2762,Z4149⟩,⟨Z1051,(R u56 Z2014 56),(R Z3224 u128 128),Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z1107 82),Z2055,Z3424⟩,⟨(R Z347 u79 79),(R u18 Z1302 18),Z2268,Z3913⟩,⟨Z618,Z1510,Z2597,Z4034⟩,⟨Z924,(R u45 Z1866 45),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),Z924⟩⟩,⟨⟨Z172,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2134 34),Z3582⟩,⟨(R u1 Z411 1),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u45 Z2335 45),Z3938⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2656,Z4060⟩,⟨Z963,(R u34 Z1922 34),(R Z3015 u121 121),Z963⟩⟩,⟨⟨(R u65 Z232 65),(R u56 Z1192 56),(R u107 Z2205 107),Z3696⟩,⟨Z486,(R u32 Z1411 32),(R Z2380 u109 109),Z3982⟩,⟨(R u15 Z735 15),Z1746,Z2745,Z4112⟩,⟨(R u82 Z1008 82),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1247,Z2243,Z3854⟩,⟨(R u107 Z547 107),Z1482,(R Z2487 u128 128),Z4008⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2787,Z4153⟩,⟨Z1058,Z2020,Z3228,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1072,(R u56 Z2028 56),Z3318⟩,⟨(R u15 Z317 15),Z1262,(R u107 Z2254 107),Z3898⟩,⟨Z565,(R Z1494 u95 95),(R (R Z2539 u97 97) u121 121),Z4017⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R u56 Z2871 56),Z4167⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1119 82),(R u57 (R u45 Z2070 45) 57),Z3495⟩,⟨Z388,(R u82 Z1319 82),(R u45 Z2285 45),Z3921⟩,⟨(R u45 Z628 45),Z1525,Z2623,Z4043⟩,⟨Z937,Z1881,(R u57 Z2966 57),Z937⟩⟩,⟨⟨Z194,Z1167,(R u98 Z2152 98),Z3635⟩,⟨(R u65 Z437 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2343,Z3945⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 (R u1 Z1668 1) 34),Z2682,Z4087⟩,⟨Z970,(R u98 Z1943 98),Z3087,Z970⟩⟩,⟨⟨Z244,Z1211,(R (R u107 Z2219 107) u123 123),Z3773⟩,⟨(R Z510 u66 66),Z1452,Z2446,Z3989⟩,⟨Z816,(R u107 Z1777 107),(R Z2750 u119 119),Z4136⟩,⟨Z1032,(R Z2005 u119 119),(R (R Z3175 u109 109) u121 121),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1081 18),Z2033,Z3325⟩,⟨Z329,(R Z1285 u121 121),(R u107 Z2258 107),Z3902⟩,⟨Z604,(R Z1499 u95 95),(R u34 (R u18 Z2560 18) 34),Z4025⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1130,Z2117,Z3503⟩,⟨Z399,(R u82 Z1334 82),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3926⟩,⟨(R u45 (R u15 Z633 15) 45),Z1535,(R (R Z2645 u119 119) u123 123),Z4049⟩,⟨Z948,(R (R Z1903 u97 97) u109 109),(R u57 Z2972 57),Z948⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3642⟩,⟨(R u65 Z446 65),(R u32 Z1395 32),Z2368,Z3953⟩,⟨Z715,(R u98 Z1735 98),Z2700,Z4099⟩,⟨(R u18 Z981 18),Z1955,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u18 Z981 18)⟩⟩,⟨⟨Z287,(R (R Z1233 u96 96) u120 120),Z2223,Z3810⟩,⟨(R u15 Z518 15),(R (R Z1468 u31 31) u157 157),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3999⟩,⟨(R (R Z826 u79 79) u96 96),Z1791,(R u56 Z2756 56),Z4142⟩,⟨Z1044,(R Z2010 u119 119),(R (R (R Z3199 u61 61) u64 64) u190 190),Z1044⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1089 18),Z2044,Z3384⟩,⟨Z336,(R u18 Z1293 18),Z2265,Z3910⟩,⟨(R Z614 u92 92),(R u32 Z1503 32),(R u98 (R u82 Z2586 82) 98),Z4029⟩,⟨(R u82 Z914 82),Z1852,(R u57 Z2920 57),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1150 u31 31) u151 151),(R u34 Z2128 34),Z3524⟩,⟨Z404,Z1344,(R u45 Z2331 45),Z3933⟩,⟨Z650,(R Z1552 u96 96),(R u56 Z2653 56),Z4057⟩,⟨Z960,(R u34 Z1916 34),Z3004,Z960⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1187 32),(R u107 Z2198 107),Z3663⟩,⟨(R u65 Z452 65),Z1404,Z2374,Z3959⟩,⟨Z721,(R u98 Z1740 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4107⟩,⟨(R u82 Z997 82),Z1971,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u82 Z997 82)⟩⟩,⟨⟨Z300,(R u57 Z1239 57),Z2240,Z3847⟩,⟨Z541,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2484 u128 128),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R u56 Z2767 56),Z4150⟩,⟨Z1052,Z2016,(R Z3225 u128 128),Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1109 82),(R Z2058 u120 120),Z3488⟩,⟨(R Z348 u79 79),(R u18 Z1303 18),Z2269,Z3916⟩,⟨(R u15 Z619 15),(R u32 Z1512 32),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4036⟩,⟨Z926,(R u45 Z1867 45),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z926⟩⟩,⟨⟨Z184,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2135 34),Z3602⟩,⟨(R u1 Z417 1),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u45 Z2337 45),Z3939⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R u56 Z2664 56),Z4063⟩,⟨Z964,(R u98 Z1932 98),(R Z3016 u121 121),Z964⟩⟩,⟨⟨(R u65 Z233 65),(R u56 (R u32 Z1197 32) 56),(R u107 Z2211 107),Z3726⟩,⟨Z491,(R u32 Z1412 32),(R u127 (R u107 Z2414 107) 127),Z3983⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1752,Z2746,Z4113⟩,⟨(R u82 Z1009 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z3123 u92 92) u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨(R u15 Z309 15),(R u57 Z1248 57),(R Z2247 u43 43),Z3866⟩,⟨(R u107 Z548 107),Z1490,Z2488,Z4013⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2788,Z4156⟩,⟨Z1063,(R u56 Z2021 56),(R Z3229 u128 128),Z1063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
