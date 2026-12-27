import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2087246 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128654538260526) (lf 155655) (lf 155655)) (lf 1360113478899417126) (lf 7852466261) (lf 139104664527069)) (node (node (lf 79724190736521) (lf 15033213024) (lf 79724190736521) (lf 79724190736521)) (lf 16443220149) (lf 53332555817045) (lf 3473719)) (node (lf 3825410071) (lf 103916399665309) (lf 66527500755017) (lf 3309929)) (node (lf 6510092313) (lf 1679437) (lf 64329148555347) (lf 102264782405656))) (node (node (node (lf 9597689991) (lf 136351656640566) (lf 9597689991) (lf 9597689991)) (lf 62125695688721) (lf 1540279456911474758) (lf 8657969249)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 1135030266232471756) (lf 3178821)) (node (lf 6107144219) (lf 680003) (lf 59930565173291) (lf 3391859)) (node (lf 56628003282983) (lf 14832738445) (lf 2007157) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 15033172032) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 66526963769431) (lf 3211543)) (node (lf 86321931657363) (lf 136901614280857) (lf 63229100089443) (lf 3342675)) (node (lf 102264984453258) (lf 127008023060679) (lf 68727060930667) (lf 3539325)) (node (lf 3825541159) (lf 7583965201) (lf 134706483601589) (lf 12215148598))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 8929061900174174208146) (lf 136904298930389) (lf 3244331)) (node (lf 3691175943) (lf 103366643826842) (lf 1612345848116297798) (lf 3318163)) (node (lf 221199) (lf 15638077641) (lf 1974385) (lf 9664225296)) (node (lf 102816082649227) (lf 50033618214931) (lf 13872528070709319761976) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 138550143057966) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 16443416787) (lf 139104597410012)) (node (node (lf 114908697059465) (lf 133055940280416) (lf 114908697059465) (lf 114908697059465)) (lf 31339772796967) (lf 68725718605909) (lf 3391803)) (node (lf 119309428007063) (lf 103916332548252) (lf 108807456308923179341512744) (lf 3441003)) (node (lf 352291) (lf 6241787981) (lf 1666395641519816786) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 12482986042) (lf 11208351879) (lf 11208351879)) (lf 91882494649641645356941328) (lf 14564384979) (lf 3187075)) (node (node (lf 5570453523) (lf 138554169589866) (lf 5570453523) (lf 5570453523)) (lf 35737953558569) (lf 1135028616360984732) (lf 3293511)) (node (lf 6107127827) (lf 1679561) (lf 1630362445917470762) (lf 3342709)) (node (lf 56628003266567) (lf 5033746447) (lf 68727329415253) (lf 10469720092))) (node (node (node (lf 9597722763) (lf 16107044928) (lf 9597722763) (lf 9597722763)) (lf 102816619602099) (lf 66526963769429) (lf 3490079)) (node (lf 99516339658901) (lf 1531963) (lf 133606435250403) (lf 3473751)) (node (lf 121506572230805) (lf 126457260597382) (lf 68727060930637) (lf 3441023)) (node (lf 7046897705) (lf 123709085556881) (lf 139104664330421) (lf 1335360))) (node (node (node (lf 139279) (lf 131955757547606) (lf 139279) (lf 139279)) (lf 7852171315) (lf 123709622395033) (lf 3408175)) (node (lf 100615582834835) (lf 35738222026805) (lf 128108608643271) (lf 3162467)) (node (lf 237593) (lf 15638012041) (lf 13577380161132188991536) (lf 9664503824)) (node (lf 837765199679471754) (lf 102158438002440724053245970) (lf 136905574121688) (lf 16644333688)))) (node (node (node (node (lf 89070240874630) (lf 117659958689846) (lf 89070240874630) (lf 89070240874630)) (lf 96768768688270) (lf 16443482325) (lf 3129472)) (node (node (lf 114910844559501) (lf 15704342629) (lf 114910844559501) (lf 114910844559501)) (lf 1396146674501828646) (lf 105181121531399715324264476) (lf 3522875)) (node (lf 828746454143238280) (lf 4362575929) (lf 132506789404873) (lf 3244397)) (node (lf 1400995) (lf 14027432139) (lf 134706483716307) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 128655343566906) (lf 13356032135) (lf 13356032135)) (lf 16107577488) (lf 14430134471) (lf 3326211)) (node (node (lf 14161191059) (lf 136355683172466) (lf 14161191059) (lf 14161191059)) (lf 66524279136281) (lf 6510321753) (lf 3490125)) (node (lf 50031738707987) (lf 1630279) (lf 130307900334251) (lf 3424633)) (node (lf 100617059360903) (lf 183623408467982) (lf 112434528969722038816768052) (lf 128653330300956))) (node (node (node (lf 10403045515) (lf 14362001475) (lf 10403045515) (lf 10403045515)) (lf 133603213615283) (lf 136903762043093) (lf 3195173)) (node (lf 954862087519248530) (lf 32439015923739) (lf 827491) (lf 3391835)) (node (lf 121508719730829) (lf 7047028807) (lf 110016824881924623227781164) (lf 83572547584016)) (node (lf 58827831877675) (lf 132505178546321) (lf 2039929) (lf 1335386))) (node (node (node (lf 3154239495) (lf 15033172058) (lf 3154239495) (lf 3154239495)) (lf 12416622771) (lf 51133398278219) (lf 3522863)) (node (lf 118209782161559) (lf 68723570860085) (lf 127558852821190) (lf 3359079)) (node (lf 204817) (lf 7181279307) (lf 132507057856689) (lf 133050571571216)) (node (lf 4094009387) (lf 133605092909203) (lf 2072701) (lf 102266258800686)))) (node (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 35737416622125) (lf 1761367) (lf 8658067521)) (node (node (lf 936845489248256140) (lf 16912449637) (lf 936845489248256140) (lf 936845489248256140)) (lf 101717107957911) (lf 123709890863261) (lf 3440961)) (node (lf 972878684850667656) (lf 8657575993) (lf 131957033582792) (lf 3408241)) (node (lf 1482915) (lf 14832771277) (lf 134156727894226) (lf 10469269532))) (node (node (node (lf 109960827576454) (lf 138550948364346) (lf 109960827576454) (lf 109960827576454)) (lf 63225878454323) (lf 972895731106496662) (lf 3514795)) (node (lf 12013756563) (lf 66524279021593) (lf 15101305041) (lf 3457359)) (node (lf 102814874558603) (lf 6912925767) (lf 129758144315562) (lf 3375485)) (node (lf 819750800901554310) (lf 6510223433) (lf 136905641320661) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 16241279043) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 123709622509721) (lf 3326245)) (node (lf 47830433718279) (lf 1414162721943142426) (lf 1892455) (lf 3539291)) (node (lf 990895282651873420) (lf 14027399367) (lf 139104396091597) (lf 95667175669776)) (node (lf 58827831861259) (lf 50033618231379) (lf 66527500640313) (lf 15436374118))) (node (node (node (lf 96216999387271) (lf 16107044954) (lf 96216999387271) (lf 96216999387271)) (lf 12685090997) (lf 1558296054712647706) (lf 3309875)) (node (lf 963870386017198226) (lf 68723839311917) (lf 1908841) (lf 3539303)) (node (lf 794641) (lf 58829979607051) (lf 132506990739632) (lf 10200834072)) (node (lf 7315365933) (lf 5973385299) (lf 14020102025498824900700) (lf 11677679662))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417102) (lf 7852499029) (lf 139104664527037)) (node (node (lf 97316511015053) (lf 126458870415456) (lf 97316511015053) (lf 97316511015053)) (lf 16443154581) (lf 53332555817037) (lf 3506487)) (node (lf 5972893719) (lf 139100906021045) (lf 66527500754985) (lf 3342697)) (node (lf 6510092305) (lf 5436448843) (lf 64329148555315) (lf 10201071640))) (node (node (node (lf 10134560903) (lf 138550679928886) (lf 10134560903) (lf 10134560903)) (lf 62126769446957) (lf 1540279456911474710) (lf 8657969217)) (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 1008927826794610844) (lf 3227973)) (node (lf 32437539397643) (lf 811075) (lf 59930564976683) (lf 3424627)) (node (lf 56628540153895) (lf 15906480269) (lf 68727597867123) (lf 10469507100))) (node (node (node (lf 2885902347) (lf 827456) (lf 2885902347) (lf 2885902347)) (lf 92484965266054652776169490) (lf 66526426882121) (lf 3244315)) (node (lf 99516071190675) (lf 101717040857240) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 1286173) (lf 118210990497927) (lf 62129722712141) (lf 3359103)) (node (lf 7046766631) (lf 62128917192777) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 112159850864778) (lf 14362124374) (lf 112159850864778) (lf 112159850864778)) (lf 1482805) (lf 123709622493337) (lf 3309867)) (node (lf 5838659591) (lf 103366643761306) (lf 1612345848116297766) (lf 3375457)) (node (lf 188431) (lf 14027399305) (lf 62129722695761) (lf 117657408552976)) (node (lf 129205167055019) (lf 63227757748243) (lf 136905641238745) (lf 16241279011)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 97318524510351) (lf 14832836821) (lf 139104597409980)) (node (node (lf 114910844559503) (lf 136354475212896) (lf 114910844559503) (lf 114910844559503)) (lf 31339772796951) (lf 68725718605901) (lf 3440955)) (node (lf 119307280490633) (lf 138551150198964) (lf 108807751456828358694338600) (lf 3457387)) (node (lf 417827) (lf 7315529805) (lf 1666395641519816754) (lf 10201374744))) (node (node (node (lf 13355835527) (lf 123157785346106) (lf 13355835527) (lf 13355835527)) (lf 132503030849681) (lf 119311441748119) (lf 3195139)) (node (node (lf 10134659219) (lf 133057014022256) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 1843415) (lf 3342663)) (node (lf 3959644171) (lf 1745097) (lf 1630362445917274154) (lf 3252619)) (node (lf 56628540137479) (lf 183623811153990) (lf 68727329415221) (lf 123155772080156))) (node (node (node (lf 10403029131) (lf 16241279040) (lf 10403029131) (lf 10403029131)) (lf 100617462112403) (lf 66526963769417) (lf 3522847)) (node (lf 117108525703317) (lf 33539064487979) (lf 128658297348258) (lf 3490135)) (node (lf 121506572230797) (lf 1646665) (lf 68727060930605) (lf 3473791)) (node (lf 1400875) (lf 132505178579089) (lf 1117027414004367540) (lf 14362001443))) (node (node (node (lf 3154255887) (lf 133055269191766) (lf 3154255887) (lf 3154255887)) (lf 4094107701) (lf 136904298930329) (lf 3440943)) (node (lf 118207768879251) (lf 35738222026797) (lf 128108608643239) (lf 3260771)) (node (lf 237585) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 126453501706256)) (node (lf 1053937981793255562) (lf 133605092925651) (lf 136905574121656) (lf 16912449571)))) (node (node (node (node (lf 1105927) (lf 12214550582) (lf 1105927) (lf 1105927)) (lf 96768768655502) (lf 14832803989) (lf 8658067577)) (node (node (lf 114910844559497) (lf 16107044965) (lf 114910844559497) (lf 114910844559497)) (lf 1396146674501828630) (lf 139103322218709) (lf 3277117)) (node (lf 972861642219094152) (lf 4362575921) (lf 136904835915977) (lf 3342701)) (node (lf 1466531) (lf 14832738507) (lf 134706483716275) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 131953878499386) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 14430134423) (lf 3350935)) (node (node (lf 10403111059) (lf 138554706460786) (lf 10403111059) (lf 10403111059)) (lf 66524816023605) (lf 6510288977) (lf 3359055)) (node (lf 50031738707979) (lf 5839069255) (lf 130307900137643) (lf 3449251)) (node (lf 127005875364007) (lf 1712209) (lf 112434676543674628493180980) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 737347) (lf 11476787339) (lf 11476787339)) (lf 133602810945683) (lf 119311441764505) (lf 3227941)) (node (lf 1237015) (lf 1414163272303001642) (lf 860261) (lf 3440987)) (node (lf 846763051944411276) (lf 5973352521) (lf 139104396091627) (lf 85771570872336)) (node (lf 32438747488267) (lf 132506252353681) (lf 66528306077785) (lf 15033172003))) (node (node (node (lf 122887) (lf 827482) (lf 122887) (lf 122887)) (lf 12685058227) (lf 51133398212635) (lf 3178801)) (node (lf 118209782145171) (lf 68723570860077) (lf 127558852821158) (lf 3424615)) (node (lf 532505) (lf 7181393995) (lf 132507057660081) (lf 136349106503696)) (node (lf 7315234859) (lf 117661972979858) (lf 68727329366109) (lf 11677466670)))) (node (node (node (node (lf 2617434119) (lf 128655075131446) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 48934106587207) (lf 8658034801)) (node (node (lf 936845489248256136) (lf 128658296356966) (lf 936845489248256136) (lf 936845489248256136)) (lf 100617327796375) (lf 139103322218653) (lf 3473729)) (node (lf 972878684850651272) (lf 11806492703664571351088) (lf 136355080093896) (lf 3457393)) (node (lf 1474722) (lf 15906513101) (lf 134156727894194) (lf 10940022812))) (node (node (node (lf 1138699) (lf 548928) (lf 1138699) (lf 1138699)) (lf 32439284424723) (lf 1777753) (lf 3547567)) (node (lf 14161240211) (lf 101717107974297) (lf 15101272273) (lf 3490127)) (node (lf 85772310036618) (lf 5839052807) (lf 1062978719843958954) (lf 3391869)) (node (lf 1035923583015338118) (lf 7583965257) (lf 136905641320629) (lf 11677319203))) (node (node (node (lf 13624500363) (lf 16643981379) (lf 13624500363) (lf 13624500363)) (lf 133603213598867) (lf 136903762043081) (lf 3211559)) (node (lf 47832447000599) (lf 103916399648939) (lf 57731273482311) (lf 3178845)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 131957302051020) (lf 100065222246416)) (node (lf 90067113590792198824411146) (lf 63227757764691) (lf 13872528070710125199448) (lf 15704342563))) (node (node (node (lf 79174434898054) (lf 16241279066) (lf 79174434898054) (lf 79174434898054)) (lf 12416622741) (lf 1558296054712582170) (lf 3359031)) (node (lf 963870386017198214) (lf 68723839311901) (lf 66528037642343) (lf 3178857)) (node (lf 794689) (lf 99740291233316286277107722) (lf 132506990543024) (lf 10939990040)) (node (lf 1433647) (lf 6241820755) (lf 14020102025498824900668) (lf 123156980039726))))) (node (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 1360113478899384334) (lf 14564368595) (lf 139104664395965)) (node (node (lf 114908697059469) (lf 128657893703776) (lf 114908697059469) (lf 114908697059469)) (lf 9002857885867424759956) (lf 68725987057755) (lf 3522871)) (node (lf 5973155865) (lf 139100906021021) (lf 66528037642313) (lf 3359083)) (node (lf 10625756967207180632080) (lf 6241755211) (lf 64329148424243) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 12482773050) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 1540279456911376406) (lf 8657838145)) (node (node (lf 3422773267) (lf 133056611369066) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 1135030266232471708) (lf 3293509)) (node (lf 50031738724379) (lf 630857) (lf 58830516477995) (lf 3178869)) (node (lf 30239724199943) (lf 5436432455) (lf 66528306159701) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 15435874368) (lf 5033385995) (lf 5033385995)) (lf 92487031301390908245950482) (lf 48934106505241) (lf 3408159)) (node (lf 99516339626131) (lf 136351858475188) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 6241624093) (lf 127008023044231) (lf 62129722712109) (lf 3383707)) (node (lf 3825606697) (lf 101553901350691461164236816) (lf 139104933028021) (lf 12483584058))) (node (node (node (lf 112160656171146) (lf 126458199326806) (lf 112160656171146) (lf 112160656171146)) (lf 3825639475) (lf 136903762026649) (lf 3326251)) (node (lf 5838921751) (lf 102816283967642) (lf 1612345848116068390) (lf 3490145)) (node (lf 1812127759) (lf 15638143177) (lf 62129454063665) (lf 9664413712)) (node (lf 129204361715851) (lf 63228026183699) (lf 136905641238713) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 12214337590) (lf 1335435) (lf 1335435)) (lf 97318524477583) (lf 16443449557) (lf 139104597278908)) (node (node (lf 97316510998665) (lf 138553498501216) (lf 97316510998665) (lf 97316510998665)) (lf 31339772698647) (lf 68725718605853) (lf 3473723)) (node (lf 119309428007061) (lf 138551150149788) (lf 108807751488355205353373736) (lf 3539307)) (node (lf 811043) (lf 7315628109) (lf 1666395641519685682) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 12483076154) (lf 11208417415) (lf 11208417415)) (lf 11879694480) (lf 14564384967) (lf 3227907)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 1835222) (lf 3293515)) (node (lf 6107127819) (lf 1745101) (lf 1630361895557480490) (lf 3375481)) (node (lf 88858040197222780681601030) (lf 183623811153934) (lf 68727597867093) (lf 10469810204))) (node (node (node (lf 11476770955) (lf 16643981376) (lf 11476770955) (lf 11476770955)) (lf 133602945179827) (lf 103972048137830297449857048) (lf 3326241)) (node (lf 117110136316053) (lf 33539064487963) (lf 133056343859362) (lf 3178841)) (node (lf 121508719730843) (lf 5436416071) (lf 110016382146554406048989228) (lf 3506559)) (node (lf 32438747504683) (lf 132506252353737) (lf 1135041812513849524) (lf 14362632278))) (node (node (node (lf 3154239499) (lf 136353804124246) (lf 3154239499) (lf 3154239499)) (lf 7852204085) (lf 136903761928345) (lf 3457327)) (node (lf 100615582834823) (lf 35738222026781) (lf 128108608413863) (lf 3309923)) (node (lf 532509) (lf 1663051) (lf 13577380161131920359472) (lf 128652524994576)) (node (lf 1053944578863022218) (lf 118211795902611) (lf 136905573990584) (lf 16912769148)))) (node (node (node (node (lf 1543626759) (lf 123157516910646) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 16443416725) (lf 8658067569)) (node (node (lf 792713258540826760) (lf 16241279077) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146674501730326) (lf 123709890928797) (lf 3350935)) (node (lf 972878684850667668) (lf 8657575997) (lf 136905372803273) (lf 3285391)) (node (lf 1859747) (lf 15906480331) (lf 134706483585203) (lf 136349643374616))) (node (node (node (lf 84122371432583) (lf 133053390143546) (lf 84122371432583) (lf 84122371432583)) (lf 32439284441139) (lf 118211661586583) (lf 3449251)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 66524816023593) (lf 12987084341976316444752) (lf 3408207)) (node (lf 85232590957988797898440714) (lf 6912811079) (lf 129758144512202) (lf 3187075)) (node (lf 127005338427527) (lf 6510223437) (lf 112434676557187076642734132) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (lf 102816619585683) (lf 123709622509769) (lf 3260709)) (node (lf 3691192343) (lf 1414163272303001626) (lf 893029) (lf 3473755)) (node (lf 990878240020267148) (lf 7047094345) (lf 132507057873101) (lf 9663963152)) (node (lf 58827831894059) (lf 1080978823225868432) (lf 66528306077753) (lf 15033720928))) (node (node (node (lf 385039) (lf 15435874394) (lf 385039) (lf 385039)) (lf 12148170901) (lf 50033349713947) (lf 3162419)) (node (lf 118209782145159) (lf 68723570860061) (lf 127558852591782) (lf 3457383)) (node (lf 794649) (lf 6107521035) (lf 132506789224625) (lf 138548129792016)) (node (lf 4094042157) (lf 133055269986450) (lf 68727329366077) (lf 11677491246)))) (node (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 48934106587159) (lf 8658034785)) (node (node (lf 936845489248239752) (lf 131956831289446) (lf 936845489248239752) (lf 936845489248239752)) (lf 101167352135846) (lf 139103053717661) (lf 3522881)) (node (lf 1269787) (lf 581699) (lf 136355549880520) (lf 3482023)) (node (lf 1368103) (lf 14027432077) (lf 134156727763122) (lf 95667980976156))) (node (node (node (lf 1812062219) (lf 14362001472) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 66526426882133) (lf 3383707)) (node (lf 14161436819) (lf 136901614297269) (lf 123709823844560) (lf 3178833)) (node (lf 102265051635858) (lf 6912794631) (lf 129207784521898) (lf 3416479)) (node (lf 1035927981061849222) (lf 7584096337) (lf 139104664576213) (lf 11678277678))) (node (node (node (lf 9887652997286160605194) (lf 16912449603) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 6863008549520194945170) (lf 119311441666201) (lf 3309863)) (node (lf 3691175955) (lf 846779546229620890) (lf 57731273482279) (lf 3244381)) (node (lf 990895282651824268) (lf 15638012103) (lf 138554371817676) (lf 102264245534736)) (node (lf 90068884478223274941366282) (lf 63228026200147) (lf 13872528070710125199416) (lf 15704809578))) (node (node (node (lf 95667109314694) (lf 16643981402) (lf 95667109314694) (lf 95667109314694)) (lf 16443187381) (lf 1558295504352788506) (lf 3408183)) (node (lf 963870385950048390) (lf 68723570810909) (lf 62129454243913) (lf 3228009)) (node (lf 4362313753) (lf 129206375243915) (lf 132506722107568) (lf 95667712540696)) (node (lf 26941189349415) (lf 7852433491) (lf 14020102025498824769596) (lf 11677769774))))) (node (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 1360112928808026126) (lf 14832804051) (lf 139104127525053)) (node (node (lf 97316511015049) (lf 131956428636256) (lf 97316511015049) (lf 97316511015049)) (lf 1499191) (lf 53332555816989) (lf 3359035)) (node (lf 119307280507017) (lf 139100905971869) (lf 66528037642281) (lf 3391851)) (node (lf 319523) (lf 7315497035) (lf 63228563054643) (lf 10201284632))) (node (node (node (lf 10134610055) (lf 117660227125306) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 1135030266232406172) (lf 3342661)) (node (lf 3959644179) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3309941)) (node (lf 56628540203047) (lf 5436432399) (lf 66528306159669) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 15704342592) (lf 5033517067) (lf 5033517067)) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3440927)) (node (lf 117110136283283) (lf 136351858458776) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 86322065875085) (lf 117661167575174) (lf 68726792478797) (lf 3408255)) (node (lf 7046832169) (lf 132506252353741) (lf 136905641074869) (lf 524323))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 4094074931) (lf 136904298930377) (lf 3359023)) (node (lf 84023517546404981246148614) (lf 1548349) (lf 1612345298024710182) (lf 3514795)) (node (lf 157231907782670) (lf 14564270217) (lf 13577380161132188991568) (lf 123154966773776)) (node (lf 129205167022219) (lf 102157552558725185994768402) (lf 136905641107641) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 96768768688294) (lf 14564368533) (lf 139104060407996)) (node (node (lf 114908697043081) (lf 15435874405) (lf 114908697043081) (lf 114908697043081)) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3506491)) (node (lf 119309428007049) (lf 35738222010417) (lf 136905372803303) (lf 3178861)) (node (lf 1368227) (lf 100344827939109294114947084) (lf 1666395090623021106) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 126456320278586) (lf 13355901063) (lf 13355901063)) (lf 16107577518) (lf 14564384919) (lf 3293443)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (lf 66524279136297) (lf 1843297) (lf 3342667)) (node (lf 6107389979) (lf 14228750536) (lf 130307900334283) (lf 3408249)) (node (lf 88859811120682653817520134) (lf 183623811121166) (lf 68727597867061) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 16912449600) (lf 13624254603) (lf 13624254603)) (lf 102816485367955) (lf 123709622509781) (lf 3178789)) (node (lf 117110136348821) (lf 33539064422427) (lf 133056612294818) (lf 3359067)) (node (lf 121506572181645) (lf 5973286983) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 58827026571307) (lf 123709085524113) (lf 1135043461982617780) (lf 737315))) (node (node (node (lf 122891) (lf 138552827412566) (lf 122891) (lf 122891)) (lf 7852236853) (lf 9150593986187708924056) (lf 3506479)) (node (lf 118207768879239) (lf 68723839311931) (lf 127008828350631) (lf 3342691)) (node (lf 794653) (lf 6107537483) (lf 132507057856721) (lf 131951059927056)) (node (lf 3288703019) (lf 133604958691475) (lf 136904768684216) (lf 100067235512366)))) (node (node (node (node (lf 2617368583) (lf 12214640694) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 9003002018649834406036) (lf 8658067553)) (node (node (lf 936828446616682632) (lf 16643981413) (lf 936828446616682632) (lf 936828446616682632)) (lf 1396146124410372118) (lf 139103322218701) (lf 3375425)) (node (lf 7969822186296669536392) (lf 4362543153) (lf 136355549880550) (lf 3375473)) (node (lf 10773348927599370633250) (lf 13758980237) (lf 133605898215603) (lf 138548666662936))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 63225610018867) (lf 14430036119) (lf 3482023)) (node (lf 14161207443) (lf 66524816023577) (lf 15101305049) (lf 3440975)) (node (lf 102814874558611) (lf 56630687899719) (lf 129758144512170) (lf 3219847)) (node (lf 127005875298439) (lf 7583965261) (lf 139104933028083) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 16107044931) (lf 11476885643) (lf 11476885643)) (lf 133603213631667) (lf 136904298930391) (lf 3309861)) (node (lf 5838675991) (lf 1414163272302936090) (lf 958565) (lf 3490139)) (node (lf 990895282651873428) (lf 7047159881) (lf 139104127639757) (lf 10939924496)) (node (lf 58827026554891) (lf 1728595) (lf 66528305946681) (lf 15435874339))) (node (node (node (lf 96216999387275) (lf 15704342618) (lf 96216999387275) (lf 96216999387275)) (lf 16443154611) (lf 1558296054712647754) (lf 3277107)) (node (lf 963853893275631750) (lf 68723839311925) (lf 127008761233574) (lf 3506535)) (node (lf 532497) (lf 7181262859) (lf 132506990739664) (lf 85772107743256)) (node (lf 7315267629) (lf 1744981) (lf 68726792364093) (lf 117659421818926)))) (node (node (node (node (lf 4765048839) (lf 133053121708086) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 47834326425623) (lf 8658034753)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 101167352135830) (lf 139103053652125) (lf 3547567)) (node (lf 3959660571) (lf 614467) (lf 1925227) (lf 3359091)) (node (lf 30239724216359) (lf 15906611405) (lf 133605831098546) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 737344) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 48934106603545) (lf 3244301)) (node (lf 7748434236364146507923) (lf 136901614297241) (lf 1859683) (lf 3162451)) (node (lf 102265051635850) (lf 98531217821732469624815622) (lf 1941613) (lf 3473789)) (node (lf 3288670247) (lf 6510223377) (lf 139104664576181) (lf 12214255651))) (node (node (node (lf 86321394720907) (lf 14362034262) (lf 86321394720907) (lf 86321394720907)) (lf 8929043885775664726162) (lf 136903762043033) (lf 3326247)) (node (lf 5838659603) (lf 103366643826858) (lf 56631493189671) (lf 3342685)) (node (lf 221207) (lf 14564335817) (lf 138554573168844) (lf 9664200720)) (node (lf 90068884532266470469812234) (lf 63228026216531) (lf 13872528070710125068344) (lf 16107044899))) (node (node (node (lf 1187857) (lf 16912449626) (lf 1187857) (lf 1187857)) (lf 12685058197) (lf 1810525) (lf 3424567)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 62129454243881) (lf 3260777)) (node (lf 4362280977) (lf 13691871370) (lf 1990771) (lf 100065759117336)) (node (lf 26941189316623) (lf 6241853525) (lf 14020102025498287898684) (lf 126455514972206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22de11082270fe5 0x22dc3ac821f0ebd 0x22e61de83aa916f 0x15b245dc35f065d) (w 0x1d1437848bd916e 0x22fe399866a8de3 0x230644184fb1115 0xb82461c7450d2d)) (q (w 0x18ec34e48c58166 0x231e08e82e08d3b 0x1a64398c7330e61 0x232e26484f09193) (w 0x199a466c45d065d 0x13ec2ed48cf8e8a 0x234e3a6861091a3 0x235e32488d58c72))) (q (q (w 0x236631e87430c21 0xadc2ef48db8e5a 0x1b8c3a2874291bb 0x1d1434348df8c22) (w 0x1a9437086568d0f 0x177a470c327032e 0x18dc37a48e391b6 0x2342473c4e711cb)) (q (w 0x230c33348e991b6 0x1d0c3a287168ccf 0x192a461c6110ada 0x1cac38848eb8c76) (w 0x153e193854f0d46 0xa82476c1e30429 0xb7a477c0ed0362 0x18ec3a748f184ae)))) (q (q (q (w 0x34c14f48f38c22 0x23de46d85da91eb 0x18d447cc7490c21 0x13ec45e48fb8de6) (w 0x23f60ea8202917b 0x23fe0bd81770ecd 0x42480c1b509e9 0x19d2481c19304b6)) (q (w 0x65c122864f0e6a 0x19d61568290848b 0x173a482c2ef0635 0xbc42fd490784fa) (w 0x14e2484c6130b5e 0x231a485c21100aa 0x9c412e48c785ce 0x243e2a98576921b))) (q (q (w 0xc9c36e872b0d45 0x117c2f74911891e 0x245623585ee9227 0x209248bc5b70b39) (w 0x4248cc84f060a 0x18f439c491b8f9a 0x247637386e48c7b 0x1aea48fc71d0d71)) (q (w 0x19be33789218dce 0x4231ac6350cfd 0x1b3a491c1370272 0x18e434749258e8a) (w 0x24a639e8688924f 0x249c36b492b8c8a 0x20ac182888c924f 0x24be30c888c925b))))) (q (q (q (q (w 0x423e8c7d10021 0x1f5400847c98f92 0x1f163e280108fab 0xcba479c8f30d09) (w 0x2332498c4970926 0x6cc10748cd88a6 0x24d631b866c9267 0x4f249bc69b040a)) (q (w 0x19ea09ec13f0016 0x8cc16a413f8e8a 0x24e639986c68cf7 0x2cc07e46478c8e) (w 0x1f063e080109277 0x1844336871d0e95 0x19c249ec2050cdb 0x24e435b46718c76))) (q (q (w 0x2044156886c8d6f 0x6cc151493f907a 0x250e39e873a9283 0x17b231cc6390c91) (w 0xab4445494588be 0x66a4a3c8151082 0x1a8419347cd8f9a 0x1fb63f6819a9293)) (q (w 0x18ce0cb86330cb1 0x66a32cc5b70bd9 0x63c2f6894b8b76 0x253e02b82de929b) (w 0x78c107495185c2 0x25560f1853892a7 0x166a4abc9290cf9 0x132429b49598b6e)))) (q (q (q (w 0x25763a286b292b7 0x1b144afc73d0da1 0x1864309884c8d8b 0x258e2db85e892c3) (w 0x259630d86231099 0x259e434850f10c9 0x25a630b86131115 0x21324b5c5590af5)) (q (w 0x222a4b6c8410c3a 0x25b64b686250c3e 0x1fca4b7c8e50d91 0x22fc33f49718c3e) (w 0x22fe0d984f48cff 0x1ee24b9c1b30429 0x21224bac2ef05da 0x212a4bbc84d09f6))) (q (q (w 0x20224bcc83f07be 0x13924bdc79d05f6 0x1ef4008497d89f6 0x2606260888492ff) (w 0x21c24c1c27501a1 0x6ea4c2c7ab0242 0x1b9c3a641bb831e 0x3a412a829e8e9b)) (q (w 0xd7c1b2857c930f 0x262e31b871a9313 0x263602c8539099d 0x1c124c7c39b0abd) (w 0x1ccc39147058e8a 0x1c7a4c9c68b1323 0x14fc2bc49958e8a 0x15e41cd855c932f)))))) (q (q (q (q (q (w 0x1cf433e49998afa 0x72c11982de8cfb 0x18f631e871e9337 0xb8238fc72d0bc1) (w 0x1cba4cec27104f2 0x19fc103472f9286 0x268639a8626933f 0x268e0cb80030c9e)) (q (w 0x17724d2c1cf03ae 0x1cf439049a789f2 0xd9e1b380388e43 0xa4d4c2ad108d) (w 0x1c62313c6290c4e 0x168c2c646299286 0x26ae39e86688e33 0xab43ca49ad8d12))) (q (q (w 0xab43f949af8556 0x69c10349b18fde 0x18ee31d86909367 0x14d2348c5a30bf9) (w 0x69c27349b5897e 0x13360ca84cc936f 0x1a024dcc6870e71 0x16429e46378c6e)) (q (w 0x15429e49bb80ae 0x13ec38f49bd80a6 0x26fe2a985368e3f 0xa424e0c5a10b15) (w 0x154c30449c392ae 0x255e4ab82d2938b 0x1a344e3c71d0e15 0x183c14086089393)))) (q (q (q (w 0x18de31b86f49397 0xb5a4e6c23d05a9 0x27260ea852b1392 0x1c224e7c73d0e0d) (w 0x162429387230e66 0x1c8e31d82d28e13 0x1c1a4e8c5110aed 0x69c14847079356)) (q (w 0x274e29f85769357 0x1afe35087350d7d 0x1dba4eac4f909c1 0x87c4ebc803043a) (w 0x22dc4eb49d983f6 0x276e2a085fe93af 0x15aa4eec2b11099 0x1ccc37949df8a82))) (q (q (w 0x278e205832e93c3 0x16842d185e91099 0x279e28d857693cb 0x27a62278455065d) (w 0xcba33fc67f0401 0x19f436849eb88ce 0x27b629c88468cfb 0x17a42f7827d0b99)) (q (w 0x27c622385de93df 0x18de27286370529 0x17a24f9c2710585 0x271c29549f58a32) (w 0x27e60dd82a293ef 0x1a823bdc77b0021 0x1a8619380031342 0x268611a823b1345))))) (q (q (q (q (w 0x18144fdc2810b9d 0x27fe1e6832e93fb 0xb92500c2570545 0x18944274a0384ae) (w 0xd6c1a34a058c2e 0x129419684a6940f 0x129e13c819a894b 0x282612b82e1053e)) (q (w 0x42505c4110b31 0x167a506c0f301ea 0x92c14f4a0f84ae 0x284e39e86449423) (w 0x1d1a50ac5a311c5 0x184423b8a1792be 0x286e30b84851433 0x8f423c867d0525))) (q (q (w 0xdd4350467d87be 0xd6427a4a1d86de 0x13242cc4a1f86c2 0x129e25385ec9443) (w 0x163a511c39f0ab9 0x176a168c52d05a2 0x15042934a258b42 0x284e50986d0944f)) (q (w 0x28a61f083d90d41 0x139c27084ff0359 0x28b63a586109457 0x23ec5154a2f8e3a) (w 0xc31786e10cba 0x37c1ba833901c6 0x5c27e8a29084e 0x1ae427384e1075e)))) (q (q (q (w 0x1ccc38e86c70de6 0xdd419c87490e96 0x118c197401786de 0x13e42be4a2b88d2) (w 0x11844f54a31842e 0x27fe1e389fe93d7 0x28ce1b9812108f5 0x1b5a511ca230aed)) (q (w 0x1c7436a48d591aa 0x11dc385c70b146b 0xb7a51bc3730a5a 0x1dda51cc2770502) (w 0x11ea51dc75102d6 0xa942ef4a3d890a 0x29063a38610947f 0x15a246dc8db0bc1))) (q (q (w 0x195c0cb84ff044a 0xbe419386a50dc2 0x17e42ff840104de 0x159a27fc7170e72) (w 0x66a521c4fd0786 0x29162cc859f04ee 0x13241a3832b07e6 0x29262e0819a948f)) (q (w 0x166c525c24d0335 0x11f2526c32f1492 0x159c097871b146a 0x1fec50483bd0fe2) (w 0xf5c1f984ab0866 0x186c52287f90f7a 0x14442898803100e 0x13e40dc8a4d0656))))))) (q (q (q (q (q (q (w 0x13243de84f109ee 0x5543ce4a098a7e 0x1d143678a3d0242 0x187424285f90e72) (w 0x105420888071012 0xcbc2d085b90b7a 0x12ac1a085990ff6 0x1fe45048a470862)) (q (w 0xdf402780590a7e 0x1ef429e853706da 0x9721bec00b0992 0x16642cf81e70b82) (w 0x2c3de84c906fa 0x10c6119859c86fb 0x1fca504c8f30525 0x291e3fd8a3582f6))) (q (q (w 0x118c08a80cd0335 0x293651786b8819b 0x9c42ce4a4f8762 0x1fea162c2c504fa) (w 0x10c2528c4ab02ea 0x1a0c2ef82930b42 0x1b2c3a286e70e5a 0xce422384250d86)) (q (w 0x1ffc06a8a510fee 0x1fbc3be82b106fa 0x29462558a468863 0x332529c1790eb1) (w 0x5dc3f940cd858a 0x1ef406642c58eb2 0x29562a98808819b 0x2c25680fd0199)))) (q (q (q (w 0x33652884310ba2 0x10c62f682710335 0x13e42f582a50525 0x1b9c34186f709c2) (w 0x8cc3f784250d96 0x119406d877c8d07 0x11443fb83390d06 0x167425f84310876)) (q (w 0x1fbc3de85b90b32 0x295440146838ffe 0x295e30d861314ab 0xdf43418807019a) (w 0x188430b8a54819b 0x1144218859c86fb 0xef42b346838b72 0x296625784ac94ab))) (q (q (w 0x28741d5838908f5 0x110c1f08a5b9452 0x59c212842700e6 0x297e0f38a0294bb) (w 0x1df407884530871 0x1fec066834902ea 0x29242cc4a618956 0x29963de8a638992)) (q (w 0x27ac2564a6194c2 0x1ef42dc859d0862 0x1382533ca61065a 0x1bb42638a1d0a02) (w 0x1382534c62f0dc2 0xec2535c6ed098e 0x37c0b1800314d2 0x2974534c33901c6))))) (q (q (q (q (w 0x1b4436386f30d72 0x1cf4399871d0c96 0x1d1c3a4874b0d3e 0x1fe4308812f0e9e) (w 0x1fc419c8a67100e 0x1ff43dd87f514be 0xec1fb851f0afe 0x29943ff8a610fee)) (q (w 0x5d43be4a5d819a 0x27ac23287fb14cf 0x1ef42dc859d0862 0x16f41864a6d865a) (w 0x95c2ce82df0b82 0xf4c3ac430d9246 0x200c21d8069097a 0x29a427d842502ce))) (q (q (w 0x1b2c39986f309c2 0x1b9c3a486490d76 0x4f44698611092a 0x29643fd830d0ff2) (w 0x12fc19c8a6d100e 0x297408e80570a7a 0x1eec3fa8a610fee 0x147c2bf87fd0f7a)) (q (w 0x29943ff803b07ee 0xdf43fd40cd819a 0x16e42ce843113d6 0x334186ca57100e) (w 0x2902066c32d0f7a 0x248e39d837d8e7a 0x56c3ce4a5d8bf6 0x17e42fd848d05ce)))) (q (q (q (w 0x1d0c3a2873902b7 0x201c4048a570c22 0x16e42de84150822 0x14bc3fc85990b42) (w 0x14fc066804f00b2 0x18443a686ca819b 0xce43a6c4250a5f 0x11943be80db14c3)) (q (w 0x132421887ff0876 0x1a0c2cc859d0fee 0xb92341c7bd0b72 0x2996481859f0a62) (w 0x299c22980eb0871 0x4425583490ff6 0x296a533c7bd019a 0x109c03780730886))) (q (q (w 0x1b1c35c8167084a 0x1ccc38e864b0da2 0x1d243a5869f0e7a 0x394097874f0e8e) (w 0x1fc419c87f90c22 0x1ff43dd87f514ca 0x1ef4008809f07ee 0x192e3fb87ff100e)) (q (w 0x110c2fc848b1451 0x109c39c806f00e6 0x1b2c3a28167084a 0x184437387430c92) (w 0xce43fc80e511a6 0x16742d085bd1012 0x1fdc325811d0172 0x1eec3fa87ff14ce)))))) (q (q (q (q (q (w 0x334008853f0ffa 0x192634188070f7a 0x167c29e890303d1 0xcb43de830c8c97) (w 0x28341a48438861b 0x111c36584248d07 0x3a4469877d0dce 0x4412c80bf01a6)) (q (w 0x2cc4fc4a0d8f7a 0x1a0c3fb8339141a 0x10342dc8415100e 0x19243f782590b3a) (w 0x192c26487ff061a 0xdfc3de80cd0022 0x1e72066c32d019a 0x121c4048649860a))) (q (q (w 0x248c2fc464b890a 0x1d1a506c4850d07 0xc9a39dc73b0e7a 0x1ef452446a78d4e) (w 0x2924525859c9493 0x12540324a498f7a 0x1d6401a8097097a 0xec41d9806700d2)) (q (w 0xf843be8a1d0756 0x109c21d8443088e 0x1b9c35d86cb084a 0x29243f780e511a6) (w 0xce451a87fb0ff2 0x29b44038a510fee 0xcb43fe87bb0fea 0x334009800507ee)))) (q (q (q (w 0x1ef4531830d0ffe 0xc3625f853c819b 0x13ec35dc8fb09c1 0x17a2524c80311f7) (w 0x28bc38d4a4b8ade 0x1b2a517c5670e37 0x3943a646cb8dce 0x298e039816694b7)) (q (w 0x1cec2ff4a6581c6 0x299e177873b8c22 0x1aea524ca490ffd 0x13fc3f94a69897e) (w 0xb6431d874e89ff 0x23a44014a6d8c22 0x1a1634f868491d3 0x1a7e06d82b11411))) (q (q (w 0x12d2524c3391491 0xbd416a48df91be 0x29c6072829294df 0x29ce212871d0d91) (w 0x13fa53ac685052d 0x1b8c38b84b51486 0x1fd430887430e8a 0x200c30a87fd0f76)) (q (w 0x121440183bd0ffe 0x20242aa83810a7e 0x13fe066832f0aae 0x1ccc36380d70849) (w 0x290e3be86110e92 0xa7414f802d0375 0x29e621d84bc94ef 0x4bc5364a7b94b6))))) (q (q (q (q (w 0x29ec3f782570fe2 0x29f6119853d0396 0x27d421d846b1485 0x290c47d88069487) (w 0x185453e84bf0b26 0x1bd247dc7ff1006 0x241c53b46f594e6 0x29ec3f7894b1487)) (q (w 0x1fdc19c88fb0b3a 0x1ef427f87fb0956 0x18541cd839f072a 0x1ffc2ab88091006) (w 0x1fe4066832f0aaa 0x3342648a44819b 0x10244fa40cd8f7a 0x108227fc32f13d6))) (q (q (w 0x13ec27048fb8a5e 0x201c539c4bf148b 0x168421d89f50b36 0x1b1c379815b0842) (w 0x1d243a287330e72 0x2f405886110e86 0xe8c1f988090176 0x14fc1968557073e)) (q (w 0x1fe440180cd07ae 0x1fec25587f70672 0x12f20adc7ff146a 0x29fe2b38a7d8766) (w 0x1d143598a7d0755 0x37c50e8a7f0e2e 0x1084213844301c6 0x101c40384fb0a5e)))) (q (q (q (w 0xcbc27f83f7080a 0x1ff43dd87f502b6 0x200c06683d70a7e 0x12ac3fb83390ff2) (w 0x56e3ff8a350ff6 0x201c404855709fd 0x1fec0ad8a570c2a 0x56e0668803146a)) (q (w 0x10c427c8a690b35 0x59423e44318bd2 0x38c06f8a1d0762 0x1b4436386b9084e) (w 0x1d2c39e87330e3a 0x184427fc7470e92 0x10c440388fb0886 0x1ef43dd87f50672))) (q (q (w 0x10141fb83d70ffa 0xfac3fb87f90812 0x3340ad8555065e 0x18643f944318ffe) (w 0x154c404843111f7 0x7a429e415b82b6 0x16ec126859a8863 0x101c253860c94d3)) (q (w 0x155c2db832f080a 0xdfc0028346894f 0x1a8e351832694ff 0x132405e894b0b35) (w 0xfcc196855e9503 0x28d43fd84ab1502 0x1ef406684a702b6 0x159c31485f89503)))))))) (q (q (q (q (q (q (q (w 0x13cc01883469507 0x13e4543c4f1150b 0x2a2e28e84f09513 0x1a22546c12f05ad) (w 0x1a2616b837d86fa 0x1fcc1778a8f825e 0x20240e581e70fe2 0x441ca85570a7a)) (q (w 0xfac1f88345065e 0x2a4626480cd0f7a 0x2a44549c51d150d 0x56c2648a811516) (w 0x143c2f44a818ff2 0x10c61bf84309523 0x141a381b909ed 0x66c12682510862))) (q (q (w 0xfac204859b0992 0x1ef45408555065e 0x10c60ad84c9019a 0x27ac19784090bd1) (w 0x200c3fd85550a1e 0x129c40486150c2e 0x56c2188a57100e 0x1822066c0cd0f7a)) (q (w 0x4bc16c415b8b6e 0x129e15f82a08863 0x20243fd893102b5 0x1fca52bc6150c42) (w 0x29aa4bdc5fd12f6 0x28a431784fd0dc2 0xdd41f080150006 0x22e41d78421084a)))) (q (q (q (w 0x1d1437b86b30d86 0x12d437286e30dce 0x1d62359c3bd0672 0x1acc3fd46c380d2) (w 0x11fc24b843b0ff2 0x20242db815b13ea 0x27d42d085f88d67 0x296c270843b0ac6)) (q (w 0x1bcc3a187450e72 0x1b9630887490e66 0xd5c535c4bf09c1 0x1cc1b68a1d0a6a) (w 0x29ea540c3af0756 0x1bb426386e508fe 0xeec19386a50dc2 0xf841ec8a810766))) (q (q (w 0x1b1c37986b9084e 0x1d243a587330e3a 0x147c0728a5b0c22 0x35c3be46e58672) (w 0x11ac540c42514f7 0x4bc23d4a958876 0x283c1b687f1152f 0x5c1d54a998a6a)) (q (w 0x2a6425f84e10ac6 0x1ff43dd87f50bf2 0x1d1439c87ef0672 0x1d1c39e86d10e86) (w 0x1ae43a487330de6 0x5a54cc74b0e3a 0x29f41d5836d136a 0x27d42d08a9908fe))))) (q (q (q (q (w 0x1c7436386b9152a 0x18443a4874b0e66 0x1fd419c84ad0dca 0xe042bf87fd0f76) (w 0x295c52887f7065e 0x1fe43ff80cd1006 0x295c52887f70d66 0x15fc3fe87bb0fea)) (q (w 0xe043ff80cd0a3e 0xc9a00bc803065e 0xadc3be46b38d4a 0x1b9625f85988d73) (w 0x1bcc46884e10b42 0x1d243a287330e5a 0x1c7627d861b0e86 0x16642cf82770b9d))) (q (q (w 0x1d2e19c86ba8e87 0x1c7630d871d0c21 0x1b8437684c70d75 0x110c21e83270d4a) (w 0x1eec3fa83390e3a 0xe0428f857f0ffa 0x200c40384fb0c36 0x5c52887f70ffe)) (q (w 0xf2c2bd4017865e 0x139c0e1850c8d4b 0xf1c4f346bb89c2 0x182c139819a8e3b) (w 0x1662468c5b70b3a 0x1bcc27084bf1296 0x186430887490e66 0x15dc19c84f90fe6)))) (q (q (q (w 0x291c25583c70fee 0x3343de88d11012 0x234600b832f0ffe 0x4bc09086490fe1) (w 0xf2c52987fa8c93 0x33446889e713fe 0xc9a00bc017065e 0x1b9c36b43278d7e)) (q (w 0x17a427c874a8d7f 0xcb451a87fb13d6 0x5c2dc8599097e 0x1b5e3ff8a510fee) (w 0x1d2e3fd86250fe5 0x23ec404815b0926 0x1b5e00b80cd0dae 0x105a468c8e90ffd))) (q (q (w 0xdf416a48e98196 0x252e02d837e86fb 0x200a4dac5370a6a 0x1822529c7ff148a) (w 0x1fec2de8a958926 0x2a66309861d1012 0x1ffa54dc6091011 0x29341d74a499492)) (q (w 0xf4c1d9875900d2 0xce425f8a4913ce 0x291c3ff8807136a 0xcb44038a990fee) (w 0x294436b80cd002e 0x184450b8478802f 0x285e49886088daf 0x7a254cc3390755)))))) (q (q (q (q (q (w 0xcb44a54a9d85b6 0x2a1c2f184bc9297 0xe4430787430956 0x16644a5832f0726) (w 0x167c29a805b153a 0x33400b895b0992 0x15da00bca470f7a 0x48423c47bd8a1e)) (q (w 0x18443a3873d0da2 0x1d1439c897a8da3 0xa72367c4790d9e 0x201a39ec29f005a) (w 0x26d23a2ca570c36 0x1d1e00b80cd0b2e 0x1bcc210835709c1 0x13fc3a487330d8e))) (q (q (w 0x166c25f83390c22 0xcbc1fb84090e8e 0xf5c3fe87bb0fea 0x1fe43ff87f7002e) (w 0x1b1e057898289ff 0x982265c1950995 0x63c0dc42618326 0x133e0ca84ce8373)) (q (w 0x7a212fc19304bd 0x6440f641e98322 0x7ae0c881ea83db 0x9720dec18f0379) (w 0x64c486425d8326 0x1cce20889fc8de7 0x14220eec18903b9 0x135c2d9450989a6)))) (q (q (q (w 0xcfe18e833e8b67 0x77a1bdc31f06f5 0x134c28541df8312 0x1436269850c8a17) (w 0x16c22dac4d70b69 0x62c12345b189ae 0x90e0c58242848f 0x15420d6c1870359)) (q (w 0x13542a6455189aa 0xf9e19083e68a9b 0x76a1f4c32107d1 0x61c0d741db8312) (w 0x13160c684c4835f 0x131a261c18d0985 0x62c12244c7831a 0x1d1e0c8819a848b))) (q (q (w 0x26923a4c1951319 0xc7c50e490d8312 0x25ee1908a289297 0xa004c0090335) (w 0x18c4001462f8c5e 0x18ae31580028c63 0x65a001c62d0005 0x19440cb462d8c9e)) (q (w 0x194632981968c9f 0x65a329c655032d 0x1ac41c741978cae 0x18463a78610871f) (w 0x1ba21c7c6e7071d 0x1cdc31546558e6a 0x193e39b864e8c57 0xa32bc72b0df9))))) (q (q (q (q (w 0x1cac32840038e56 0x1a8e39586a28ca3 0x1bfa358c7150dd5 0x1c5432946e78e2a) (w 0x1aa637086a88ca7 0x18ba356c6e10d59 0x1b84359462f8dc2 0x193634a864c8d67)) (q (w 0x199232fc6950cbd 0x1a5431846658d2a 0x63e0c780108c63 0x420ccc1990021) (w 0x6440084195832a 0x64e0c980108323 0x4234ac7d90021 0x1f8400846e18fca))) (q (q (w 0x1bae3cd80108dd3 0x4237ec7e90021 0x1d5c00846ff8fba 0x36006819a8023) (w 0x1312007c00f0335 0xc8c261419b8646 0x131619184c68987 0x130a0cdc4d10335)) (q (w 0x134426244c389a2 0x131e30c8904898b 0x1d2238ac61b1179 0x25bc270472b80ae) (w 0xfac47d84fe8e6b 0xcbc2048a171012 0x294a27fc0cd002e 0x13e42f488070e3a)))) (q (q (q (w 0x278421084e10876 0x166c25f88f91272 0x5c27f83d7019a 0x10f4359471d8ffe) (w 0x1d2621087378886 0xec23a7c8fb1011 0x1d5e23e842702ca 0x28b44af8939123e)) (q (w 0xdb43cdca4111f2 0x33438e85910a6a 0xfcc05e87f907ae 0xce400b84ff065a) (w 0x1c763ff84ab0fee 0x12fc2cd85bb001d 0x109c36488e509c2 0x6ec15187ef01ca))) (q (q (w 0xf1c4f3857709f2 0xce438e87451006 0xfcc00380b7017a 0xf5c06684ab0fee) (w 0x13fc19687ff002e 0x64c1a283f289ff 0x25c4403471d817a 0xa7c13e800e8fb3)) (q (w 0xd1c2cd84f70372 0xfcc00380b7017a 0x16c255837f065a 0x13fc264895b0a6a) (w 0x2a6227fc0cd002e 0x28b448f87dd86e6 0x1f960928a6e8fc3 0x6ea14cc2990de5))))))) (q (q (q (q (q (q (w 0x240c947e9804a 0xdcc23e48bd801a 0x15ea4b7c12f120b 0x2f42cd4983873e) (w 0x140c470498d87e6 0x2dc4fc45018a02 0x7ac17249a5800e 0x27f600580bb13f3)) (q (w 0x11e250ec8d90d2d 0x1ce44af85fd118e 0x15aa463c8d91482 0xb3c2954a298e36) (w 0x29044af896e859f 0x16dc3a74a5387ae 0x29be317867894af 0xb5254ec19d0541))) (q (q (w 0xce42104a9f823e 0x2a8e06b84229543 0x2a9e3be8aa58a5e 0x200a554c43b08d6) (w 0x1d161cd83c70e8a 0x279a35bc6b70761 0x282a555c8030ab2 0x10242cf4a0b880e)) (q (w 0x103453e4aad8b36 0xf5c48f85990fba 0xdcc505879b145a 0x28cc3ce4aaf8672) (w 0x2ac63fc847f0932 0x1df2559c9fd07e5 0x35c0ce8807094e 0x13942ed87ef01a6)))) (q (q (q (w 0xd4c1aa8a5b084a 0x1684037807312f6 0x1b2c2cc87dd0762 0xf5c396891f11ca) (w 0x1e6c46c8a2d11a6 0x1ff4557832f0702 0xce41b984cb0f76 0x1fe43ff84ab0fee)) (q (w 0x201a3eec4ff1002 0x16f42dc88090c26 0x17b413888bc955f 0x10144b88807156b) (w 0x2ab4557859907de 0x1f7427f84cb065e 0x186c5558742956f 0x201a555c32d0ba2))) (q (q (w 0x132c2cc8aab14ae 0x1f7455b874509fe 0x109c362847c8fbb 0x1fbc3f880e5025e) (w 0xfcc05e89a513fa 0x2adc19687dd07ae 0x1fdc3fc83730672 0x13fc40087ff0956)) (q (w 0x234c35f8a328fbb 0x4c609881da934b 0x28b24fec55d0aed 0x200c5138a57938e) (w 0x4c43134aab9002 0xe3435989490cc6 0xfc19d833303e6 0x149c296847708fa))))) (q (q (q (q (w 0x271c35f83ad0756 0x1ff451688d3123e 0xfe1b987bb0fea 0x552098c55b1529) (w 0x22dc2b54ab7809a 0x2aee17c86329573 0x12fc1d583311515 0x2af64698aab1242)) (q (w 0x1a8255fc5b91521 0x289a560c33b0666 0x1e7425f8a330e16 0xdcc23f84951416) (w 0x17a427c8a2e9587 0x200c2a08abd0b72 0x200c5618a7d1002 0x1fe41b9832f0fba))) (q (q (w 0x1e7255ec4ff1002 0x269623f8495134a 0xf4c361c6c30759 0x12345194ac38766) (w 0x248456184bc958b 0xcbc55e89a511a6 0x13fc40087f906e6 0x1b961eb86e4934b)) (q (w 0x257c4e7847d0a4e 0x2a54324853f1482 0x202449885bd0c1a 0x1fe41b9832f134a) (w 0x11ea4d2c4ff1002 0x4bc16a88090bee 0x95c29f87f1152a 0x257c4e787ef0a4e)))) (q (q (q (w 0x8cc520869f1252 0x16743be8807097e 0x118c4f5840d0b32 0x1fe41b989a5080a) (w 0x200419784ab0fee 0x2354558469f89fe 0x2a2625f8a88934b 0x273c38b8a270ace)) (q (w 0x1ad62a086b512ba 0x1a43ac83c90979 0x269453e86b5075a 0xdcc255869f0fba) (w 0xfca35ac4ff1002 0x26944004a95816e 0x1ad440183c7097a 0x7aa35ac4ff0d3e))) (q (q (w 0x18c437749a592a2 0x2af652683ac9563 0x1fca314c6290bf5 0x2b1e235877d02e6) (w 0x34007800912fd 0x2b261eb859c92ff 0xcc427c819d09e9 0x39452d85e1052a)) (q (w 0x25ea4d8c7ef1362 0x72c51c4acb8666 0x167425f85cf0a5a 0x2ace12b8ab30e86) (w 0x177c13182b50489 0xf842ce85a10b9e 0x11f411981d107ae 0x4bc17782d505ae)))))) (q (q (q (q (q (w 0x26c41438ab30fe2 0x257c4e7872d0c6a 0x290446c88f91252 0x20042bf87fd100e) (w 0x26c63f987f70be2 0x11ac559c1730ef9 0x12ac1b987f31362 0xcb43ee86b50876)) (q (w 0x1ad627f88010d3e 0x1b0e1d983c90d85 0x149a4d8c1d111c1 0x1acc25f81970a8a) (w 0x13e428283fb150e 0x11ec23e82b50566 0x168432488e30bb6 0x1fd43fe8a170c1e))) (q (q (w 0x125c1c087dd0f76 0x273c4af880706e6 0x12ac46c872d1482 0x200434f86b51012) (w 0x2a4a1fdc7f309fe 0xfec29f8527097e 0x273c1b987dd0876 0x13fc40084ab1482)) (q (w 0x1b0c24b84bd1006 0x1ad440488d31242 0x1a7c27f880106e6 0x285c2df897e87f7) (w 0x1ad440483fb0ab2 0x2b1c25e43fb8d3e 0x125c1fd815b0736 0xfee35a88090d3e)))) (q (q (q (w 0x200440185410e75 0x1a7e275829c8a8b 0x150451446b58bd6 0xfee1fd87f88d87) (w 0x201c50bc461157d 0x28a630a86131006 0x13fc0988a170fb1 0xcbc5148809155e)) (q (w 0x1fca27fc7dd07f6 0x2a4e1fd8a298c46 0x143c2bb85590e9d 0x25c44038a931006) (w 0xfec27f87450fba 0x13fe1f2894a87f7 0x17e23a2c9230bf9 0x1b1421149718a7e))) (q (q (w 0xf7c22380d708f2 0x12fc29f89b49527 0x264439c85890bf2 0x2abe23c86d3124a) (w 0x12ac3fb83df0da1 0x1fe424a879d08fe 0x1b461fd8805065e 0x15ea55fc4ab0fed)) (q (w 0x161423c4ac78a7e 0x17f23f2c5fd0fca 0x8cc2c64acd8b0a 0x231e52088c70e42) (w 0xf7c557812f0fe2 0x2b3e1fd88050b46 0x1334568c55f1369 0x1bb4198874895a7))))) (q (q (q (q (w 0x162425f84c31516 0x290446987210d96 0x2b3c2458ad309b2 0x1fd43fe88090b46) (w 0x20141ef851f100e 0xf7c36b474987f6 0x1e7420a8156959f 0x47432481210c1a)) (q (w 0x2b560b687f295a7 0x1a8c22183330841 0x2b541b784910dba 0x234c4af86cb08fa) (w 0x1ff45698acf1482 0xf7c1fb84af0fea 0x1b4419787490be2 0x1a8e1fd8805100e))) (q (q (w 0x2afa36ec53f0a69 0x12fc56846a38d46 0x1ffa56ac5890e93 0x13041988ad79516) (w 0xf7c1b9803f0f36 0x12f425583b30fee 0x2014368832f07ee 0x1a8c1fd84cf1002)) (q (w 0x2b66090879c8d47 0x23d256dc029031d 0x1b2c21148f58466 0x2a9621d8aa495bb) (w 0x1fdc1ef84630efa 0xfec402832f089e 0xccc4a546a38d46 0x1c02570c33b15bf)))) (q (q (q (w 0x18c438147018d66 0x12f41e982c495c7 0x176a162c6a30da2 0x2a92351c5891512) (w 0xfec40287f707be 0xb1422784630efa 0x154c4da42c5865e 0x2a2655884c2889f)) (q (w 0x108429389c70d91 0xf7c1b983390982 0xcc419c8ad6954b 0xb1616287f89563) (w 0x2b0e46989211585 0x238256bc4bf1561 0x109a572c54b0a92 0x11e4353815f0666))) (q (q (w 0x8942a485f30c66 0x13e42b6856703ee 0x2b542d085ab0bd2 0x1c5c49c89910d7e) (w 0x200c46c88f911a6 0xf7c3dd87f50ffa 0x5dc3ac4ae78be2 0xfdc3f98ae707a6)) (q (w 0x1fdc3fc84bd0766 0x1b441fd88050956 0x2b9e19782c508c2 0x200c27c853f145d) (w 0x170c4e285e90c12 0x12f41d98ae71012 0xcbc16284610da2 0x2ba62a0856695cf))))))))) (q (q (q (q (q (q (q (q (w 0x13c456984f91012 0x200c19887ff08fa 0x1e6c26087170d7e 0xfc46c88d31586) (w 0x2b9c40084cf06e6 0xecc3fb87f907be 0xfec40284bd0956 0xb1423086d107ee)) (q (w 0x143c543403f865e 0x123409287e4858b 0x1f9619c84e08da3 0x202409085a30d9d) (w 0x11fc24c89310f3a 0xfec40283df007e 0x48424684788d9f 0x16842d18a9a9587))) (q (q (w 0x162456b83ae9537 0x23e446989911242 0xf1c3ac80691536 0x12f41d983c90736) (w 0x12ac3fb83df0d9e 0xfec4028807007e 0x2a6e140860e8d9f 0x1fe2569c2810b95)) (q (w 0x8cc17046cf8d9e 0x1a8a573c11d15af 0x234447c89910e62 0x15dc27c88f691a3) (w 0x1ffa575c5a30aaa 0x264439883390d46 0x20041b988f90f36 0x1fdc1ef88d115d6)))) (q (q (q (w 0x10ec01f84ab0976 0x201c1fd88050b46 0x23461b98a188d47 0x23e449c8ab10841) (w 0xfec2ab8559099e 0x2b4c3074a19807e 0xf7c50c4ab18c12 0xfec40284ab0fee)) (q (w 0x125c1fd832d1562 0x1fe43518809007e 0x14d2351c6cf0876 0x28664da86cf8726) (w 0x183a193c32707d1 0xcfa1f4c47f0c96 0xef41d688b90032 0x2b4e03986a08c97))) (q (q (w 0x1422575c3bd11bd 0x2bb647185db0392 0xf400c86310d55 0x22e41d6864b07ca) (w 0xf61de847708f6 0x192e24e849f065d 0xa0c3054aef8c1e 0x1924577879c95e3)) (q (w 0x5841d646498242 0x2bd61eb847695e7 0x2bde29a836d08ed 0x2be600b84c907ae) (w 0x1772168c2d108f9 0x716283856d038a 0x153257dc5410bf1 0x13e44e94afd8e22))))) (q (q (q (q (w 0x2c0613b82e095ff 0x26d2581c34109e1 0xd842bc4b058652 0x2c1457c4b078af6) (w 0x13243a14af98992 0x109400a83b0960b 0x132429a4b098676 0x178413685b29617)) (q (w 0x16f41f5859884db 0x9b613685da8b67 0xeaa586c5bf0b35 0x18c2587c389070a) (w 0xebc1d58041002a 0x2c4e19884f09623 0x13c439284f904d9 0x12fc3ff819b0caa))) (q (q (w 0x1c960b183ae84db 0xebc1d5804106f5 0xe341c2852686f7 0x195e32b8710962b) (w 0x5a388c6330e05 0x157a00bcb050656 0x33658580cd0652 0x2c5e27b835d09e5)) (q (w 0x26d258cc06f0d41 0x2c6e2648b0b0726 0x2c7617085930c15 0xb94171827304bd) (w 0xd7c1b2890e963f 0x2c8e11982929643 0x2a9a592c13905c5 0x109a553c43b08d2)))) (q (q (q (w 0x9044a5833901c6 0x16242c6847d0986 0x290449c899112be 0x122435986ed11f2) (w 0xd2c0978aaf0916 0x1fd43fe86a30652 0x20242d1851f0f76 0x1fec3fb87f907be)) (q (w 0x9064028807146a 0x1fe4557c3df12dd 0x9044008a4112be 0x9063f888050fee) (w 0x2c9e11282b5098d 0x6e42cd827d053d 0xc405b80bd001e 0x144458b88cb07e6))) (q (q (w 0x2ca619584c9002e 0x2a0621d84691501 0x2cae51a84bd0ff5 0xdbc1ba8a6512f5) (w 0x11fc532c47b08f2 0x24e44af8a811656 0x184447c8a4111d6 0x4bc59487ff0672)) (q (w 0x1fc43fb87bb0ffa 0xcac4ff87f90696 0x28d43fd824107f6 0x2cb61eb87429657) (w 0x144409784cb08fa 0xdcc520895f13fa 0x1fc44ff8b2b1002 0x9041fd832b0652)))))) (q (q (q (q (q (w 0x2cae3fc8a350ff6 0x33400b836d15e9 0x11dc1b7873695eb 0x1bb43a183d70842) (w 0x292419c84bf098a 0x1ff428f8af50ffe 0x15fc3fb88070fea 0x1fec12083fb0656)) (q (w 0x23e449c87f9146a 0x1cde5958a4112be 0xdcc2a082cf08f5 0x202439b88010a8a) (w 0x273c4af87f90fe2 0xb3e59588031482 0x5c1bf800b07e5 0x147c2628a49019a))) (q (q (w 0xca42bf87f7100e 0x1acc3768b2b0656 0x122c3fa87fd0912 0xd2c3fc8809059e) (w 0x28d43fd824107f6 0x14ac0e88196802f 0x20041b985411212 0x1eec3f98b27002e)) (q (w 0x184434e87f1100e 0x200c5208943139e 0x1ff424486b31656 0x2024167848b0fea) (w 0x9041fd834b0ff2 0x2cb200bca350ff6 0x11fc46340cd897e 0x906071894a83a3)))) (q (q (q (w 0xf3455381d10979 0x168c3fc83df0d46 0x1fdc4048807100a 0x74651a87fb002e) (w 0xf5c12b8a430b39 0x1fdc52d84210fde 0x11dc0948240859f 0x15da120c479084e)) (q (w 0x138427c85d312e2 0x9041eb8743097e 0x12f423f82cf087a 0x27844af89431502) (w 0xce447c8a411272 0x201c3dd87fd0ffe 0xcac00b87f71012 0x7441fd83cd0696))) (q (q (w 0xb3e51a87fb0ff2 0xb3c2888b2913f9 0x7441fd8329079a 0x28520e8ca350ff6) (w 0xb3e21d84690d72 0x15042a2c3cf1571 0x1cde2a088008d73 0x1cda484c8cb0ffd)) (q (w 0x22dc3ff856b1196 0xf3c1b083590e2a 0xc6a38ac3fb0766 0x16b457282b5044a) (w 0x1cde2ff85fd0b5e 0xdcc46880cd144d 0x2922066ca41139e 0x3344008af50e92))))) (q (q (q (q (w 0x20041d986b8819b 0xf7c1678ad5097a 0x264440188090b46 0xca4516898b11f2) (w 0x11a455942cf8fe6 0xb3c4028715097a 0x262c3fb8809100e 0x1a8c0e88803145a)) (q (w 0x1fcc51a87fb0ff2 0x168c1ef88c6859f 0x1ae406688048d73 0x202440382cf08fe) (w 0x29044af80170fee 0xca43fc81d11006 0x28d43fd86a30656 0xce44848800802f))) (q (q (w 0x1a41d683af06e6 0xf3c1b083590eb2 0x15242b340cd8766 0x12ac00b41d1876e) (w 0x27f200bca350ff6 0x1332167c3290a22 0x154c48789b50a22 0x1ffc1b284f08d73)) (q (w 0x11fc1988339097a 0x133c1b988d10f36 0xca41e686b91002 0x1fdc1ef80170d46) (w 0x28d43fd87f90956 0xecc2a246b9900a 0x11a453d84228a8b 0x14fc2a247158876)))) (q (q (q (w 0x15161958ab1097a 0x11fc24d8ad908f1 0x1afc4c587150a8a 0x200c4698a2d0d96) (w 0xf7c00b86a30d72 0x1fec3fc84ab0fee 0x6b22a2c805146a 0xae415880d90cbe)) (q (w 0x178427284250dde 0x292427d8339098a 0x201c28f88cb0ffe 0x278449c85450afe) (w 0x36640188f90e62 0x29aa158c2570539 0x14d427c87ff0676 0x154c4878af91296))) (q (q (w 0x20041ec83e106da 0x484519847908f6 0x1ff423f849b0f3a 0x12ac3fb834b0f76) (w 0x197e1fd83cd0ff2 0x14fc1b9826d0a4d 0x15dc40083d90672 0xd9459087151502)) (q (w 0x197c25e843b06b6 0x2784398895f139e 0x201c47c8a411272 0x12ac3fb857f0be2) (w 0x15141fd83cd0ff2 0x197e00b8a350ff6 0x59a066c0cd07f5 0x150c4bd812d00de))))))) (q (q (q (q (q (q (w 0x9b44a588010a4e 0x107c19c833b01b2 0x2a043be83d907c2 0x11a41ad83650e2a) (w 0x201c3dd87fd0876 0xd2c2bf80170be2 0x1fe43fb854507f6 0x273c47c87311272)) (q (w 0x200c46986391482 0x28d43fd84ab0cbe 0x1e740908a6481b3 0x36425e847f0936) (w 0x257c48f8639019a 0x1ff45208a2d11a6 0xfec1a580170f76 0x1fe425587f70a8a))) (q (q (w 0x34200bca350ff6 0x36608c811b0156 0x9b629a839f0abd 0x1516328866103b9) (w 0x182232fc0310371 0x197c27846a38ab2 0x9c4130465f89e6 0x109a35cc2a30542)) (q (w 0xcba38ac3e301be 0x2c0a3a4c45b08a2 0xd6c54347598a26 0x1194197480789e2) (w 0x1bc569446d88da 0x25c620889ee918f 0x22ea51ac50f1522 0x27ba45dc40b0732)))) (q (q (q (w 0x15da524c32b0a2a 0x144c4f74a658aaa 0x6b4317865c94d7 0x1714181860c835b) (w 0xb8c05c825e8cbb 0xd844f74a7b85be 0x26442c44a818656 0x13044ea4aa791f2)) (q (w 0x13e42784ab38672 0x2b4e094894a9573 0x10e256ac36d0db9 0x17b4150840909da) (w 0x102615f80f10bde 0xb8256cc2bd0bd9 0x173257ac3010492 0x17144bf4b038502))) (q (q (w 0x26d41c989c51653 0x12f2595c5530a6a 0x1afc57b8b2d88fe 0x27bc28784cd11a6) (w 0xfc1968555078e 0xf7c00b8a471492 0xfa57bc7f9100a 0x2c42597c32b065a)) (q (w 0x1acc19984270146 0x6b2588c6ed0dde 0x6fc00d828f06ea 0x109c27283ab0146) (w 0x163458884c30672 0x15b42b385f30b12 0x1ff423f848914fa 0x7441ef87bb0fea))))) (q (q (q (q (w 0x6b61cd84bc8147 0xe9412045f3873e 0x11dc3dd87fd0776 0x541d7424187be) (w 0x2b943138333084e 0x159c11282230c5a 0x2943f982410ada 0x16242c785a90b56)) (q (w 0x1fd43fe8535097e 0xdb423c80450f76 0xfc2f983df08ee 0x264405186bf14d6) (w 0x248436588f913c2 0x13e446c871711a6 0x2bdc4018b2f13de 0x147c52380171012))) (q (q (w 0x252a120c8050ff2 0x17e42b385a90776 0x1394050801b0dba 0x1ffc2668339084e) (w 0x11e423b836d0482 0x1afc4f089910146 0x1c5c39c89210d96 0x13e446c88d311f2)) (q (w 0x1ff457b89ef1006 0x2cbc00b851f0f76 0x20141ef8809148e 0x6e5238abf0ff2) (w 0x24c42ab8b290c11 0x12fc4da40a3807e 0x17ce59485e88483 0x5c52380a30a26)))) (q (q (q (w 0x36c3f740a38036 0x17b416082bd0efa 0x1b2c213897f0b8a 0x28c3ff833911a6) (w 0x5c40287f907be 0x6e5238abf0036 0xef42a085811505 0x23441b988031556)) (q (w 0x200440287f9090a 0x10c2a386a08147 0x14b4293833d066a 0x143c3ff84c109c2) (w 0x27844e78a3d0146 0x29041ee83e50d7e 0x1ff446888d311f2 0x201400b87bb0fea))) (q (q (w 0x1fe4242880106e6 0x171c4bf40a389f2 0x28c00b89ef0bd2 0x28e00d87fb1012) (w 0x1e74307830712fd 0xf236ec47f090e 0x234457583df069e 0x22e42b3853f0dba)) (q (w 0x13642878803077a 0xdcc00b87bb0fea 0x1c5c27c80a30ff6 0x234c35f892111b2) (w 0x20143fc801b1002 0x7641f28630807b 0xfa435387f105a2 0x1fd43fe84830902)))))) (q (q (q (q (q (w 0x149c29f852d0f76 0x198c09781da85a3 0x11ec1f280430c5e 0xcd40f982d111a2) (w 0x13842968527067a 0x273c01e87ff0982 0x290435f89e11322 0x1eec3fa88d311f2)) (q (w 0x6c4008373100a 0x13e405187fb0ff2 0x5c2f980a2807b 0x11fc53e403d807a) (w 0x23442c085f88147 0x1c5c39c85670146 0xdcc40288d91556 0x200c2a0803d0ff2))) (q (q (w 0x13e4287801b1002 0xf4597801713de 0xce455f42d19012 0x138427c89ee87d3) (w 0x130447c89e107d2 0x200440282d10ffe 0xf459780170036 0xf7c324847c85a3)) (q (w 0x6c4008373100a 0x6b455f82d10ff2 0x24c401f88d30d7e 0x5c289803d05a2) (w 0x29f458983aa807f 0x24841ef88d108fe 0xf401f880511a6 0x133c40087f906e6)))) (q (q (q (w 0xfe01e8abf0036 0x7cc35d86570aa1 0x14b41aa838b0ac6 0x273c1d584e10a4e) (w 0x23e4520892113c2 0x1ffc26083e911a6 0xf416885f1007e 0x1ff400d880106e6)) (q (w 0x20143fc80170ba2 0xf61ee84fe8037 0x2a8201fc7211481 0x27fc53241ad87be) (w 0x1fdc1ef8aa883e7 0x6c00b8a4708ae 0x6b200dc7f9100a 0x16ec56c42d18a5e))) (q (q (w 0xfa612b82e087bb 0x1672240c3bd15d1 0x1382241c5bb04a2 0x13fe36484bf11ca) (w 0x14be19883391211 0x1606197855902b5 0x12fc324c98d0b31 0x12ac3fb833909c2)) (q (w 0x13e459788f913c2 0xfec32bc5130ffe 0x1aee00b801b148e 0x150425f89b51001) (w 0x27842fc84e10a7e 0xce446c88f90e72 0x202419484ab0fee 0xfec28987ff09f2))))) (q (q (q (q (w 0x168400b801b148e 0x95c53b46bb8d76 0x1d6626487588dbb 0x25ec213816508f1) (w 0xeac1d7837500e6 0x200452887f70a5e 0x1afc2fc85490a82 0x234c39c89210d96)) (q (w 0x1eec3fe87f911b2 0x17a42d088090696 0x291c1fd84670d76 0x13820b2c0170036) (w 0x14bc57c87ff0482 0x14fc2a085631002 0x1ce435f89e10bf2 0x1fdc46c88d311f2))) (q (q (w 0x202419487f90956 0x119c35d85e90b42 0x5c00d8a4707f6 0x16ec4bf416582ca) (w 0x59440185150bd2 0x291c00d83fb08ce 0x33425e4165802e 0x234c49084ab0fee)) (q (w 0x119c0b2847f0ff2 0x5c00d8a4707f6 0x16dc32b85e8819b 0x291c1fd8467019a) (w 0x1b4200bc0170036 0x1554197401b85ea 0x59626084e0819b 0x6ea120c5c70bd9)))) (q (q (q (w 0xafc32f43fb8a1e 0x4bc0b3452f8bde 0xcbc2ab8ab08ac7 0x1aee19584a28caf) (w 0x1b4611182250c65 0x68e28181a309c5 0x140e35987270b61 0x140a3bec39313c5)) (q (w 0x65a3cec26f0802 0x16e42cc47bb8552 0x17e23fac3eb0fe3 0xe23cec5ff0f3a) (w 0x284c0b347fd804a 0x14ba45cc12f08f6 0x76429649098a1e 0xcb42ac8ab092ff))) (q (q (w 0x278e196855a931b 0x1082509c3df0845 0x240c1704a4787be 0x1a5c39c873694a3) (w 0x236438f4a6591b2 0x11dc36284268e3f 0x249e49382d694d7 0xa7253ec9310cad)) (q (w 0x22ec2f44a838466 0x23ec00b4aa98c12 0x1d3e3a7801691f7 0x1822555ca29002d) (w 0x2afe2ac85770bc6 0x2022393c62f0e4d 0x28a440188fb157e 0x1d2c25d84b713d6)))))))) (q (q (q (q (q (q (q (w 0x1d2e00b87d9002e 0x248436586bf0ead 0xdcc26084e10dee 0x201459583df1002) (w 0x1ffc3ee84cd0672 0x1fdc27c850f0a2a 0x18943fd87f90956 0x2aac401874f0fe6)) (q (w 0x1d2c3a785f3002e 0x173200bc0170fb2 0xd9428e45f3881a 0x16bc2d68ae48e97) (w 0x1d5e09284788e9f 0xb8a3ecc4c91515 0x72c10147dd83c2 0x1ffe15b88208ff3))) (q (q (w 0x131a400c4c90a79 0x141c5724803943a 0x4ac31848098a0a 0x86c31648fb824e) (w 0x4b43174a298432 0x5ec4064aab8252 0x126424a832e95b3 0xe2e1c5855095d3)) (q (w 0x65a1e5c3cb12d5 0xb922a8c2190436 0x1f024b5c2e304e6 0xb8a57bc00f001a) (w 0x2457b4af98602 0x2ae625f8ab895ef 0x2c4620684050b31 0xb8a589c0790425)))) (q (q (q (w 0x10141f94b2983c6 0x2cbe139860c9657 0x27aa598c1ed0429 0x2a52599c46103e6) (w 0x1adc0d64a95880a 0xe541bf41ad8672 0xb8235bc53d0a6e 0x4dc0ab4b3584b6)) (q (w 0x2b40ae40c5818a 0x157c58540ad82b2 0x9442dd859a966f 0x2cee2e985f89673) (w 0xb7a372c6e5144d 0x55259ec2e30172 0x117c3c44b3f80c6 0xb5a5a0c2ab128e))) (q (q (w 0x25c42f44b4385ce 0x2d1628c89ee92e3 0x64a5a3c19d0429 0x9dc12e4b49816a) (w 0x2c7a5a5c59f0b32 0x6cc1504b1f83c2 0x6440c78214969b 0x2d460dc84f6969f)) (q (w 0x20524d6c9ad05ad 0x270c16a4b419682 0x2d4e0f4853c9387 0x13d2383c7070a55) (w 0x2d0c3074b5586ca 0x2d5e11e858c9687 0x13e42d086290ad1 0x802314c5ef0bda))))) (q (q (q (q (w 0x8f41484b598ce2 0x199e333820096b7 0x2d7619184d11345 0x2d7e34b813f0521) (w 0x13da302c6051605 0x2372581c0290056 0x67454148dd888e 0x1cbe39785fa9507)) (q (w 0xb4a5b0c50f09e5 0x20fa5b1c23505e2 0x26240664b658556 0x2d9e27681ba819b) (w 0x9725b4c5150aed 0xe4c139853b05b6 0xb6e2ab86090c16 0x2f416d87490c91))) (q (q (w 0x2c442db859b0b32 0x166c2cc80bd156a 0xe5429e42db8b6e 0x10a432443958a6e) (w 0x2dae19c83ae8a77 0x81a5b6c3c10ad9 0x394211466d8cda 0x21040bc875e96df)) (q (w 0x14ec2cc4b7191fe 0x2f455a453b9622 0x14ee2cc853b0b36 0xeb255ac623115d) (w 0x188452a4b73877a 0xe542af853694ab 0x1c8e391861096eb 0x243704b7785de)))) (q (q (q (w 0x243e24b79801a 0x63c10747c5801a 0x2dee00680090322 0x844107805115b5) (w 0x1f1600787c495b7 0x2dea5becb3d15b5 0x2df41714b7b801e 0x182c20885ca96fb)) (q (w 0x1cbc2ee4b7f8c1e 0x2e0600787c88e5f 0x2e025c1c1e10012 0xa8a5c0c009001a) (w 0x241a5c2c1b101da 0x20fa5c3c59b155a 0x2c5c1a34b8986e6 0x2e3626484f69717))) (q (q (w 0x2e3e42283391079 0xb7a5c8c4c909e5 0x2ec2ce4b9384f2 0x2e5e19884f6972b) (w 0x2e4a5ccc40707e5 0x63c1514b9384e2 0x2e764ff857c9737 0xeaa5cfc5530af1)) (q (w 0xdcc1d64ba186e6 0x2e9619883b09747 0x182a5d3c1b10545 0xdbc4bd4ba98b6e) (w 0xe7c2ad4bab86ea 0x2ebe0f186b6975b 0x12a2564c5a11591 0x2cd25d8c3290656)))))) (q (q (q (q (q (w 0x2eb43064b35972a 0x12ac1f94b958c16 0x2c0c0da8212975b 0x2d7e5af831a9767) (w 0x2ed61e483cf065d 0x2ede013802d0425 0x14642f74bb99692 0x28e402b82e09777)) (q (w 0x15a25dec2770502 0x44a5dfc21f09f6 0x27fc1674bc1806e 0x2a6c4e24bc38656) (w 0x143c2bc4a9b8aa6 0x2f1e1b98abc978b 0x11ea5e4c5530c15 0x15045174bcb86e6))) (q (q (w 0xc1c3064a2f8c2a 0x2f3e0ea8528979b 0x2f461b2835b1195 0x2f4e1a3800707e5) (w 0xcba337c66f0409 0x183a5eac5550a22 0x187445a4bd788fe 0x21024b4c969111a)) (q (w 0x28b2497ca05125e 0x29aa473c4c111ce 0x111c3c04a0587be 0x111c3bf4a6b906e) (w 0xd8428e4bd99042 0x165405e826097b7 0xcb41ea4bdd84ee 0xdcc4544bdf8656)))) (q (q (q (w 0x2f8e13b829c97c3 0x83a31ec63d0bf5 0x2d41304be580a6 0x242a5f3c2a1053a) (w 0x2f94109490b83ca 0x12c1d1806297cb 0x2fa60ab815d0c1e 0x26642f5840d0199)) (q (w 0x93c17040cd8bde 0xb8c0f08b4897d7 0x78c51c4bed85c2 0x13e027806497df) (w 0xe25f8c5c7065d 0x32408d4bf38046 0x2fde23682c117eb 0x146c1b283690235))) (q (q (w 0x10ae2158a9497f3 0x277a302c4110c09 0xc0406249df8c2a 0x22f600788bc818b) (w 0x276a348c6130d21 0x3d45d349db8c2a 0x2d760c68b5c952b 0xc9a5d3c61b177d)) (q (w 0x135c28143278642 0x120631084808a07 0x2baa50ac6131429 0x186c0e24aeb8c42) (w 0x10262288408838b 0x2022228c4d515c9 0x13543a7480989a6 0x140626985008e9f))))) (q (q (q (q (w 0x3ea314c6150c51 0x74207cc0f9000e 0x96c59a40fb8c2a 0x96e0058b1e83a3) (w 0xeba572c61916ed 0x1ae19c83bf00d6 0x2c7e55685cf0b35 0x2a1259ac1b10d71)) (q (w 0x6f2542c8cb0992 0x7b2276c03109da 0x13925bbc20f17ca 0x6741094bbf8672) (w 0x2ff637784c497f7 0x22825ffc39106fd 0x2ec2cf4c018672 0x30161268b809807))) (q (q (w 0x1472603c05715b5 0x22fa604c4f3162e 0x22d2605c4f90662 0x7a2606c8a109f6) (w 0x14dc29a8c0f80b6 0x256c6078b0a9823 0x142e388850a981f 0xa7a388c49b0c19)) (q (w 0x229a609c5eb04ee 0x2d3a60ac89b09f6 0x3c37e4c17801e 0x13da37ec009001a) (w 0xdcc4f64b8b9716 0x168c43749ed86da 0xdcc2964c1990d6 0x15dc1d189fc9837)))) (q (q (q (w 0x3076078829e93fb 0x162260fc257170d 0x12644f44c2187be 0x34007819493d3) (w 0x92445e4c238012 0x309e007818e984b 0x1a4a2a1c5430d41 0x168c41046938ca6)) (q (w 0x16409d4c29903e 0x284a615cb3d05c6 0x2f644084c2d81ae 0x30be27d85dc97b3) (w 0x109a618c1e316f9 0x30941724c338d96 0xc0412482dc986b 0xac4016829e85bb))) (q (q (w 0x309414f4c3784ae 0x172a61dc02d1873 0x278e5ca8b7f13c6 0x30f6265834509e9) (w 0x30fe01480270541 0xd7e1b0835f0bdd 0x310612b82490b99 0xb72621c1b10429)) (q (w 0x2cc14f42dd8272 0x311e079829e988b 0x1a42624c1b30539 0x17f2625c6131246) (w 0x1ce4564c4791592 0x313646988d90d7e 0x176a563cac70bf5 0x184c22888090886))))))) (q (q (q (q (q (q (w 0x314611e8292989f 0x308a31ec63d0b15 0xaf46114c539726 0xbbc11e863c98ab) (w 0xc0c170463d8c32 0x316616185ec98af 0x1dea49bc9370635 0x316e004800d001e)) (q (w 0x1bfa2c6c03f0b19 0x1bfe007800d0012 0x1ea262ec24b0539 0x1c1c47e4c5f823e) (w 0x143c32f470783aa 0x318e2db85ea98c3 0x21d2380c7010a19 0xdcc4384c658982))) (q (q (w 0x317e0978c5e98cf 0x31a60ce81cb041d 0x31ae07280d50f09 0x1f5231bc1a70c6d) (w 0x31b6006800f0012 0x5740ab804b00c5 0x1dfc06b881080c7 0x3543c64c6b98d6)) (q (w 0x2e8c40d4c6f834e 0x46006801098e3 0x18425bcc00f16f1 0x18545164b5996b2) (w 0x31d603a83b098e7 0x39414a4c778672 0x199e333831a98f3 0x77263dc2511619)))) (q (q (q (w 0x31f616982d50086 0x64263fc3a30abd 0x25b2640c0eb01de 0x2222641c92f0b8a) (w 0x234a642c88d0b7e 0x23140c74c879906 0xa7c0168281177a 0x322613b827d053a)) (q (w 0x158a645c5bb1111 0x3236438856380ea 0x320c23f82ef0e89 0x47c3d581571082) (w 0x168403a8167023a 0x3232647c2830502 0x32244158c870c72 0x9f413b829f01a6))) (q (q (w 0x251c5044c8d8ff6 0x8f4648c8151906 0x20542df85c51112 0x24bc4694c93991a) (w 0x324c4468c8f0c72 0x321a647c7fb01a6 0x47403a81670c72 0x9dc647882b05c2)) (q (w 0x321e06987fb0502 0x1422647c23d1915 0x251c2ef85dd06ae 0x143c06645099116) (w 0x1c0c28485c5178a 0x69c31988871106 0x85c0df8219043e 0x1f4c4408203040e))))) (q (q (q (q (w 0x1fec13e85a104c6 0x1cc430886711082 0x323440a8c8311f2 0xa5c6478946819b) (w 0x322a284c815052a 0x8ec2618c910b16 0x65c319862f0dde 0x21540e981d5039a)) (q (w 0x168413187d31102 0x6940cf88f91322 0x18443428509034e 0x2b92381c8151906) (w 0x16ec4468889047a 0x131c6424c8b8b8a 0x7fc645894718a2 0x1a142848703019a))) (q (q (w 0x20543fd86110d3a 0x14266418841191a 0x454381c1730f11 0x222c4a388e30876) (w 0x323413e82830b42 0x32166418841190e 0x65c036c06d0c5d 0x6940ff831b05f2)) (q (w 0x282414a823f033e 0x1a743e9888110aa 0x15a211fc6110d0a 0x221c27c86330a96) (w 0x130c63084f30dde 0xa24441858b097e 0x2204100819d034e 0x20543fd82630fa6)))) (q (q (q (w 0x28b44c586110ce2 0x1532645c8f91322 0x17f42fd8713071a 0x86410f830f0c66) (w 0x1ce411f82a91916 0x223444488d9019a 0x147c64285c50b76 0x2ef451c81cb03d6)) (q (w 0x1f4c44085091056 0x20543fd85a104c6 0x8fe6418841191a 0x10ec06a81150f11) (w 0x16ec445894711c6 0x321c13e82830b42 0x323440a823f1906 0x2d740cf820481ab))) (q (q (w 0x7341be858b0626 0x20ac11e812f03a6 0x19c44c881cb05be 0x1d430888f9019a) (w 0x168413180dd01c2 0x21043fd828104ee 0x205411f88711906 0x33606a8889191a)) (q (w 0xe206ac3df16ad 0x226a11fc3630112 0xebc1d6833906e6 0x276445b88488a13) (w 0x1c4e30c88028a9b 0x1fee311861f1159 0x11643d384991455 0x22de11780989007)))))) (q (q (q (w 0x16724ecc1730f19 0x249c23d4b5784ae 0x21bc38887a6924f 0x20f2388c2ef05da) (w 0xdcc42f4b5d8c32 0x32160bd8860977b 0xc6a55dc2f71575 0x3b415048c99192)) (q (w 0x15fc5f34c87836e 0x323609b8bea9917 0x246a59dcb3b0969 0x17542fd4c8f826e) (w 0x323448d45d58ad2 0x17742fa85689923 0x325658b832e9927 0x159a64bc12f10bd))) (q (w 0x1d3c39b86a70712 0x16bc2d6834f0da2 0x1cc452285dd0bc2 0x262c472869d1286) (w 0x31cc3088a4111f2 0x1d3e27d82ef044a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1474695),(6,1474699),(7,1474707),(8,810728206940291088),(11,1425454),(13,7708172398800220013494626989596701),(30,284756435538809090376894529542),(31,3039360),(39,112163810410637),(49,8117486230120816607376),(53,12322888965331752443921),(54,122406174417886808991981574),(81,123709554401361),(86,990895282651816076),(98,990894734506696851),(102,1103505066156212320),(106,111829918476942290041921591),(108,65289816507438526236926088),(124,117659959230615),(125,1657393389933232205),(152,76473561182725834091962572),(158,12483526811),(159,3383607),(173,1139547611231781084),(178,13208386729564038815814),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,99515601338502),(205,194621209362531),(209,13208413748962376736809),(214,34760417753075723381850126),(215,10847144912192706764806),(220,100067236438150),(221,126455515504774),(222,126456052375686),(226,113652604392412726822567977),(232,1099011912359174291),(237,10994520702001000833034),(238,10994736874783114616842),(239,10994736881380184383498),(244,102266259726474),(245,128654538793098),(246,128655344099466),(249,8892389116998885998797),(287,114908562792582),(288,1121515068766748853),(289,11289668611578937106450),(290,282280554095039643588122443794),(291,11289920815357093109778),(301,8929066404873044705419),(302,837769598330101906),(303,1089971177462849682),(304,1089973376486105234),(310,9298240006267967611082),(332,837771247530205330),(344,1094477526137757862),(354,9187564043226314358984),(359,9298244509318174605513),(360,4722884453457749278807),(365,9335174031210683580598),(366,6899906541816393212043),(390,129206173646947),(403,282280555275775397087943393298),(415,12027736550504451858438),(431,136903225057464),(435,119306676412550),(445,100957481266341228285886534),(446,576493741612089370),(453,13429788193594314203180),(455,129661279064764051601571852),(458,129207784546474),(485,1139543210634641553),(494,1121529912375042229),(499,12470404365078758055954),(500,1094478076094898330),(509,9187564044322335940742),(516,9187518998433074962585),(533,14564352151),(536,1414180314733232170),(551,1139543212648317132),(552,2535581007851665260734022372622370),(566,136903761952921),(576,13577366650333239771233),(577,1121529911972421813),(594,138553499295900),(595,1121496923670519958),(609,194620672491619),(610,194621209395299),(611,11806479192865622130736),(613,15705358563),(614,16242229475),(615,16242262243),(630,128106460790951),(639,1544859473737998406),(640,2454431560583041301546289728946210),(641,297140974714950986839901093940),(644,100953940049925980071526414),(645,2434149150677748454006948261855266),(646,13282196226605859799080),(663,75264192600716640590872729),(669,136905574211810),(673,153825742750172195952898288657786420150278),(674,2150183021712667094620374800023562),(678,1080959577744613423),(679,2515288693821595292415957181939756),(680,122105197422654854925770786),(689,1288079525166833686),(704,76473745663681218024734920),(710,576524531696025650),(728,13724918087124272185396),(729,1139544311555875029),(730,13724936103172250435636),(746,63145794043468081231188187460934246448),(761,1135041812513890484),(770,134706416558269),(776,3539072),(787,14351864145614343323654),(788,616559428347343398083389521968),(789,14499438098204019736582),(790,14315123789751604543522),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,31435871654542306642878486),(796,3514655),(797,3547451),(798,309520072913351472564232740919),(803,2810143),(804,1099011914909532372),(805,139103053611165),(806,3350817),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,3187043),(811,76473708765686172443377864),(812,1139547611231617208),(814,1139547609687875765),(815,1044962122311057582),(818,3350827),(819,316932297315487604913977245734),(822,576486593645559822),(823,1508732266602610702),(824,3547439),(826,11437526296992653131814),(829,1414228693312036890),(830,2332704912893443004169322554933270),(831,1400645875545751590),(833,576529479565672540),(834,3547447),(835,3383611),(836,576493741612023834),(840,14020088512500852293692),(841,11695686131284848214050),(842,1035908187906162790),(846,3547457),(847,8597223194669492920498),(848,2028448957264014187361744988487686),(849,1139544862318362829),(850,1085497266327126161),(851,15052993570294320398402),(852,3318087),(854,3318091),(856,3285347),(857,14942313105852063088706),(858,75264635322574957228515506),(859,129207784259722),(860,8929061901822569136274),(861,1008927826257715356),(863,3514715),(865,4722929494952654798896),(866,2842967),(867,116560246309013),(869,3514711),(871,1062978719844114637),(872,123616834470152191827386402),(875,576511335945879578),(878,8966153550553824026798),(880,1089951383434608754),(882,896342341883292443312474710090),(883,3285353),(884,1080944184179867760),(885,702641815480746012),(888,3383655),(889,837771247731761298),(890,1616840650576674838),(894,16644472952),(895,15704948842),(896,2434166482744992868098160277864488),(897,123155503644737),(898,3383659),(899,32644945066125572801159182),(900,35063092006408789468790858),(901,2974043),(904,604182749144672084602846158907),(905,562985691509096496),(906,1540294300318351379),(908,13651153631026661179442),(909,3022976),(910,8523350641186648252554),(911,4722911480553876947000),(912,3416435),(913,576493741612089386),(914,183623811121175),(915,13761568335255637671942),(917,1090000867430719627),(919,316950433453554850310979551288),(920,3449209),(921,136355885326525),(922,1544791853705740358),(923,34714232180086052712446159812967899255549509206050),(925,576529479028670524),(926,101167352135815),(929,9298276039463033012434),(930,576529479565541436),(931,1474731),(932,136903762043084),(933,136355549880537),(934,576509136654090262),(935,11693407059937574534086309702197354215650137350178),(939,12765561280206010277917),(940,9187573052624927908041),(957,684627416971264024),(958,121510599155912),(973,4722776358269995270214),(974,4237315833064303522959802078134545244209348674),(989,1000285777286411092848921640994),(990,1121528814205984976),(992,819735405792378934),(994,12483723322),(996,80273610948672),(998,14362771542),(1000,80273610948698),(1002,1008886590141939808),(1004,74962367014719950362837190),(1006,846779546028163211),(1008,4722848424660730306640),(1010,1612345848116297815),(1012,126455515504777),(1014,16912908412),(1016,1121529913046376658),(1018,1121529913046393045),(1020,1360181098931675150),(1021,136355549028417),(1022,109962371137673),(1023,9150404751430072582169),(1024,1094503917571096746),(1025,8302030247994227081244),(1027,1044962122311344342),(1028,2535600816102142132265419658395682),(1115,8855373999770321404044),(1116,3394610777814538043406),(1117,14832836817),(1118,1474739),(1119,1044962120432017583),(1120,9150621011627119288416),(1121,576522881690370096),(1122,846779546229465235),(1123,247613398103517356855681761295),(1124,13909421528067460235312),(1125,1094503917638443206),(1126,119311441690777),(1127,3383599),(1128,576519582350270546),(1129,3506304),(1130,2842752),(1131,2351232),(1132,3383424),(1133,576527279736946744),(1134,113643749955257344492838937),(1135,576514084792107088),(1136,2028448957264014187371642338213922),(1137,576527280542253112),(1138,3481959),(1139,4722884455657577693222),(1140,73752592536779443454320793),(1141,3547423),(1142,1058448728514674830),(1143,828762948495417479),(1144,1094478076094898346),(1145,2547840),(1146,101167351095319),(1147,576527280542384216),(1148,3440768),(1149,15089733922307694616582),(1150,11142315338119512449038),(1151,15033565249),(1152,1044962120431952007),(1153,1094477525801844870),(1154,1558304301049856026),(1155,1135043461982617785),(1156,75264524642109967362801817),(1157,1062978716488294539),(1158,2170465435547780508135207559380998),(1159,1139543212648366288),(1160,2028478672963555933725056765018140),(1161,1121523864993988761),(1162,1121523865665077401),(1163,1139547611231568050),(1164,851266649557827642),(1165,963850593868234838),(1166,3514721),(1167,3481935),(1168,3514703),(1169,3121280),(1170,3383643),(1171,27808651491857247890653210),(1172,3416379),(1173,2580767),(1174,8264992611671437213754),(1175,16913268865),(1176,139103322218696),(1177,1040432131049119914),(1178,3481903),(1179,316932297315487604913977212942),(1180,3449175),(1181,963870386218524806),(1182,576487143736918030),(1183,1117010367546572857),(1184,1040432131183337622),(1185,3416445),(1186,1121530462063755417),(1187,1117015865104793657),(1188,14315123807345938333762),(1189,247615514018863101733507317766),(1190,1121529912375050407),(1191,846779546229497995),(1192,103366643826827),(1193,1058448728581857446),(1194,1062978718233223343),(1195,1400652473420890154),(1196,1139547611231699122),(1197,1094504467595583658),(1198,3383631),(1199,3416411),(1200,16644055165),(1201,1139547611231748312),(1202,16644055153),(1203,9187528005075795230806),(1204,138555109933185),(1205,102816485294234),(1206,16644833409),(1207,1558304301049856059),(1208,9298280542513307295960),(1209,1040432130981970062),(1210,1134992872366907451),(1211,1117024656030490688),(1212,133046746112064),(1213,2028466291749516060052333485178886),(1214,13208413754460270542886),(1215,13355924648406880313355),(1216,8634085096041432768608),(1217,1085489020191482032),(1218,123155772080155),(1219,842274297670213779),(1220,132505715417264),(1221,3481969),(1222,9335169527061703000269),(1223,138554573168849),(1224,3449203),(1225,3039547),(1226,3383667),(1227,132506721845357),(1228,1135039612953886896),(1229,103366642786347),(1230,102816753819802),(1231,1400645325454360590),(1232,16616688732438838669006218255830958086),(1233,2028404384168011861222355525255174),(1234,8633923006042299809963),(1235,13873000952519625441336),(1236,1053908840372183095),(1237,11437445227251558137903),(1238,1364623676401860634),(1239,1116976274834137143),(1240,145657470096019569166547312004427082432546),(1241,11142297321521912561678),(1242,129758144512204),(1243,13208332681418425950255),(1244,3121467),(1245,129207784136843),(1246,129207784038539),(1247,1139543212648317098),(1248,1666466560019808306),(1249,18136064262251954405949466),(1250,1139544862318485724),(1251,3481963),(1252,32644945066126123295170586),(1253,139104060407989),(1254,11585073225236054728730),(1255,3416427),(1256,1085497268072218825),(1257,132506722107501),(1258,1612416766616289350),(1259,1080959577744744497),(1260,126454038577217),(1261,14020088508102268911676),(1262,1116927895785627673),(1263,13577366650333239574576),(1264,3449191),(1265,76473708765688922161774772),(1266,8560262096448073392192),(1267,9150670557827942711496),(1268,1013431426757615773),(1269,136904298930380),(1270,1062942976655319104),(1271,9298280542513307254996),(1272,113643749955257344492765209),(1273,101717040849048),(1274,9187577558973267247304),(1275,1914089222441615402),(1276,8633918497494601515146),(1277,1135043461982617789),(1278,9298244509318241714317),(1279,132506252378321),(1280,1094477526070509718),(1281,1094477526070542490),(1282,34760011924705551143452694),(1283,119311374540934),(1284,576491542320398358),(1285,133605831188693),(1286,4722929496601989488731),(1287,1094498968359362743),(1288,828762948898046099),(1289,12618090910408166268950),(1290,563016481593032760),(1291,9187573055923462873301),(1292,129758144512221),(1293,563003285842837578),(1294,2629760),(1295,127007620407462),(1296,1099011915513651410),(1297,9298244509318241820880),(1298,13873054995715153789016),(1299,13356005721448725102666),(1300,117269494144196338226946082),(1301,123709622419609),(1302,3473536),(1303,563012083009781840),(1304,132505110650929),(1305,1558304301117038621),(1306,76171514204273961841959128),(1307,3948044635120968810538),(1308,134702725243050),(1309,85772108693528),(1310,12765709902292852490266),(1311,13872784779737511657560),(1312,3408000),(1313,623996742240588306150480822446),(1314,13208413754460270772294),(1315,12618090910408166268998),(1316,9298280542513911234761),(1317,9187577559523492823249),(1318,2744448),(1319,70373710807054),(1320,8965964399367460831366),(1321,950329897300746299),(1322,1657386792527921249),(1323,2973824),(1324,1753185),(1325,576509136654090295),(1326,576529479565672508),(1327,8966176068551893532811),(1328,576517383058546710),(1329,157231907782663),(1330,174245343505405999321032553800880154443810),(1331,4722929492202868973627),(1332,1121529913046130869),(1333,9150422813659485626426),(1334,576493191252230170),(1335,11326598117525976858630),(1336,1396163716999209010),(1337,13208891140419489685574),(1338,1950088878576943126),(1339,1035929081647349934),(1340,123709823778905),(1341,8929070911221921120426),(1342,76473708765686172778922184),(1343,963882484068057287),(1344,9298280542512233455817),(1345,101167351095335),(1346,8966176093294126874824),(1347,1044962122311319752),(1348,262474119589653374185372729350),(1349,9150666051479267770566),(1350,1414180314800414762),(1351,576510784109502506),(1352,1121530463808970968),(1353,36574249208860685067567129),(1354,968374537145409671),(1355,1558296054712582203),(1356,1504258906229702730),(1357,1139543212648267957),(1358,101167351906343),(1359,1414163272303001629),(1360,1540287703315832914),(1361,1540279456911474713),(1362,34760602292582301121052759),(1363,576524531696156754),(1364,9335174031760506552529),(1365,14942272563556993163270),(1366,133605831123122),(1367,12765664871794137030715),(1368,9335169527061367455956),(1369,13208918158718316372055),(1370,1135039056150757441),(1371,8117337594290481823883),(1372,127006881423459),(1373,123617277192009961460531234),(1374,70374113493006),(1375,76473745654662473696542925),(1376,2028456387322249135360833805762570),(1377,1558314196654506013),(1378,1558314197728321565),(1379,940907275312159028905834872892),(1380,63145348115199028455494669118218928154),(1381,2028466291749516060051783729364998),(1382,940873120095320660024565923891),(1383,4722884447410435317786),(1384,1135039063265132748),(1385,247615514018863101733507391494),(1386,129207783759947),(1387,103366643630131),(1388,12214607926),(1389,792729753094414482),(1390,1932092624492707862),(1391,2028466291749552949036331521163270),(1392,247615514129584100224161562642),(1393,13318846477486608433158),(1394,562985691509047338),(1395,103366642786331),(1396,123709890822301),(1397,62128917282904),(1398,7627077366491404415415201427030088),(1399,1139540461520126109),(1400,1139540460714762389),(1401,183623811153947),(1402,842273747780214938),(1403,12215287862),(1404,842272647530389658),(1405,114852675792886373922201692),(1406,14610325769466728251436),(1407,132505110683753),(1408,1103485275349622938),(1409,127008760782983),(1410,76171477315286115515269330),(1411,132506990485680),(1412,12619077197077225750535),(1413,1094504467595583690),(1414,1139544311555596466),(1415,183624683593798),(1416,133605831155925),(1417,792729752825897095),(1418,1630361895557636173),(1419,127008761258150),(1420,2028448957264014187361744988528646),(1421,1094504467595583709),(1422,76473524271219437389439130),(1423,9298276039463032750258),(1424,1139543212648243401),(1425,1396214294534086678),(1426,846779545692643467),(1427,96718677800186443045756969),(1428,1058449279075868826),(1429,119311374639250),(1430,123709555343453),(1431,1139544860908757171),(1432,8633913992245169733770),(1433,9187564045425740357849),(1434,73146875099735434166681735),(1435,76171292834334579537576138),(1436,1121529913046163637),(1437,63145469524914422804438884659992690768),(1438,103366643761299),(1439,66498447057536491931697290),(1440,67707852753721205614714937),(1441,94910011955220149545811994),(1442,623997044361407791259610415304),(1443,96218677100583),(1444,98416425255046),(1445,8966135548799832473746),(1446,1040432681274695830),(1447,788210208669253766),(1448,8523413684433464967302),(1449,8670987639222433071242),(1450,1040450824424702118),(1451,1099011913835569335),(1452,576487143736950822),(1453,11437499272096421175334),(1454,117656402239574),(1455,316932297315487608762469318694),(1456,1121528813870399654),(1457,11585118260682304167978),(1458,49481848905753),(1459,1049448126262599814),(1460,1121528814205796553),(1461,1504258906229702670),(1462,13577380161131920097297),(1463,1540279456911474743),(1464,1835152),(1465,1504264404458881038),(1466,1135039063265132714),(1467,1053944579198673062),(1468,16241819762),(1469,12081037487),(1470,846779546095444138),(1471,9335169527061367193780),(1472,1474624),(1473,842272098110234688),(1474,824256600088977543),(1475,9298276039463032791218),(1476,7181262912),(1477,1040455773099180166),(1478,1094503917571063974),(1479,126458199072832),(1480,1094503917638443174),(1481,102816753819818),(1482,1139544862251368636),(1483,127008760971335),(1484,121510397894802),(1485,6752310054184538947718),(1486,1085495068646342832),(1487,1139543212648366256),(1488,1504261105521393734),(1489,1504261105521393678),(1490,183631797108750),(1491,111225640025577860217970735),(1492,1139547611231781052),(1493,247615514129579596624601300998),(1494,123709286932626),(1495,1058470169796796554),(1496,138553297805468),(1497,1040455770549117063),(1498,123709286916241),(1499,96768768532615),(1500,806241102067851402),(1501,9187559539076259971256),(1502,117654925525067),(1503,1612345848116207654),(1504,7969898747490334834833),(1505,9298244509318174744777),(1506,1121528814205984944),(1507,576519582283071502),(1508,1139544862318485692),(1509,1558304301117038618),(1510,1139544860908757149),(1511,13355929156955920621615),(1512,1094503917571219657),(1513,963886882651439303),(1514,8892398125847945208020),(1515,139104060145757),(1516,9150548930945954291766),(1517,136355549880529),(1518,134704335896755),(1519,131955691233424),(1520,1135035757280059467),(1521,1103483076057931942),(1522,96768768655499),(1523,8929061902373466046630),(1524,9335043396579684941968),(1525,846779546430816403),(1526,6936818041062713122950),(1527,1103511113872875695),(1528,1121531011081502901),(1529,109961297395849),(1530,7969822201690302128264),(1531,9187397382547679944840),(1532,9150634525729301405844),(1533,96768768458791),(1534,224308023345251),(1535,14027415690),(1536,1135033558256771143),(1537,1094498966211616915),(1538,133602945163328),(1539,792729752087707787),(1540,1117024664487215270),(1541,1040432130981437511),(1542,9298276032309361516649),(1543,8966180598543021457582),(1544,1062978719843827886),(1545,9187523484988258820246),(1546,9150639029324163661929),(1547,810744149724708998),(1548,9298249001915302977622),(1549,1630361895557619754),(1550,968375087236792473),(1551,76171477315281164759933111),(1552,13651113095330339184727),(1553,1859764),(1554,12550856883),(1555,98967254810758),(1556,9150675031733708955702),(1557,914334090999971996),(1558,12618090910408166268953),(1559,113643749955257346237980728),(1560,1058449279075877039),(1561,1932092074401251350),(1562,102816619511962),(1563,1094477526137757831),(1564,102816686727318),(1565,842274297670328455),(1566,8634121186418619629703),(1567,101167351849095),(1568,9298262511619103187123),(1569,824254950485901447),(1570,828762948696760467),(1571,968375087236792467),(1572,1040432681274720431),(1573,563016481593065532),(1574,601692661014597148005957599258),(1575,4192710258614144095408718211193115768867061794),(1576,11437499272096421175318),(1577,124807120625834),(1578,136904432885943),(1579,1139513522210095258),(1580,9187577545775906193560),(1581,12080840728),(1582,828762948898177171),(1583,10469466139),(1584,9187564043226314096814),(1585,1139547611231748280),(1586,1035891143395270746),(1587,123152483745867),(1588,96768767647783),(1589,117659959230487),(1590,15033860192),(1591,8486186851289478258711),(1592,100953939833753197487767566),(1593,28455182449),(1594,183623408468015),(1595,1504258906229653551),(1596,1396163716999208998),(1597,1139544311555645621),(1598,777516413555760094553181634604),(1599,138554573168781),(1600,968367938397724810),(1601,134705208270977),(1602,123159664312385),(1603,1040432681274515591),(1604,134702725259445),(1605,6863017558368784269427),(1606,846779546430840979),(1607,64684431138816591129526358),(1608,529895163227562166648887623766),(1609,62481180045575623294736281731837919280),(1610,1040455772965273766),(1611,117653516017691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087246,get4 s2087246 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087246 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f464cc1e50421 0x32760d882129937 0x189a64fca8f10bd 0x186464f412b8256) (w 0x32860e5883d05de 0x209a651c50f0bd5 0x11ac2f64ca19942 0x5544018114994b)) (q (w 0x194457e4ca78286 0x32a65ea857a95fb 0x131a655c3d30af5 0xd6434e857d042e) (w 0x2f542fd88cb0e82 0x166c55685a1065e 0x256c264853f0aaa 0x138a656c2ef0c32))) (q (q (w 0x8d424584890a02 0x83c1be8c4d033a 0x239410b81ef025e 0x28b43898c9f10be) (w 0x1f2c428859b097e 0xbbc656886510da 0x13e44cb4c9f8c32 0x85c4cbc5dd0bf6)) (q (w 0x2364389872d0e72 0xbbc30c8c9f0b42 0x1d3c3894c9f90da 0x12fc26488650c32) (w 0x24fc64f886916ea 0x1f2c431885110da 0x1d3e41e85f11022 0x11ac2f682c10f99)))) (q (q (q (w 0x21840b98785193f 0x85c5634cad82f6 0x27fc46c87130e72 0x218465685a10b72) (w 0x2b1e177861902f6 0x1f32657c46b1909 0x1e1465785ed0b76 0x2b1e56382a50556)) (q (w 0x11fc5da846b0979 0x5cc2fe87630f0a 0x23643898739044e 0x218465685a10b72) (w 0x21a4177861902f6 0x138c1448c7c995b 0x14dc32884bf0cc2 0x23942fd853f0a96))) (q (q (w 0x184451687390c76 0xaa4177861911b2 0x17bc2d084f9054e 0xaac3c28caf0bda) (w 0x2b1c4348cad054a 0x7ec3e5886310ca 0x168452e4ac790ce 0x256c264853f0a76)) (q (w 0x1864408874f158e 0x1d3e433883d05de 0x13743a0868516b5 0x306439785fb0c7a) (w 0x18642f8886d127e 0x2044435883d05de 0x18f630c88d889bb 0x17a45408a4b0a31))))) (q (q (q (q (w 0x17fc2d0847f097a 0x27ac31e87390bf6 0x18642f8817b10c2 0x14fc26e853f05de) (w 0x219426683950a6e 0x57c50444dd907a 0xbbc30c863d86fa 0x2044435823d107a)) (q (w 0x162c4c98c7c8e5f 0x14dc32884bf0cc2 0x1ce42fd853f0a96 0x17b44b385a111b2) (w 0x1e14642846b0bde 0x24fc15482a70556 0x137426c872f054a 0xbbc30c87cb10c6))) (q (q (w 0x21ac11e8867107a 0x13760fd874f1022 0x25ba328c43b1659 0x257c2cf885f07ae) (w 0x147c26586191482 0xd341934661907a 0x11f41d883ad01ba 0x2a5c2458489052a)) (q (w 0x674033812f06e6 0x85c107821110be 0x1c4c342891f12be 0x218c3088a2d1482) (w 0xcba397c57f0c32 0x1cbc4084741806e 0x66c5de8a268e5f 0x1b4439c86ef0e0a)))) (q (q (q (w 0x259c2a086290bf6 0x11ac2f685ef0b42 0xa9c1558785190a 0x136439782a5127e) (w 0x1f2c431857f0cc2 0x20f417786191022 0x325c1be44dd89ba 0x8f417786190cc3)) (q (w 0x1374408883d10d6 0x2db226ec8271942 0x15c48d4227844e 0x167c55683f28e5f) (w 0x8445db872e8e9f 0x148c23d472f8166 0x257c56445238bfe 0x6741074a819286))) (q (q (w 0x24ae4958166958f 0x189a564c1730f09 0x8cc3304b2d81c2 0x20f4177861909ba) (w 0xc1c3e644dd904e 0x269e2d089a6977b 0x46408d80c101f9 0x18342df87cc98fb)) (q (w 0x32b626e886f1943 0x6f2657c1d905ad 0x2ef46504cb18052 0x1d5e24387569943) (w 0x12f22dac3fd0b69 0x32844354cb387a6 0x218424d8811047a 0x209c0b687a702f6)))))) (q (q (q (q (q (w 0x32d641e84dd10de 0x209c65a863d1021 0x32de5da84bc996b 0x329465cc46b0b86) (w 0x32ca65dc2a5127e 0x188c436886908d6 0xb9c6564cb38c3e 0x126c65d8cb3196a)) (q (w 0x5dc3b1816d0f4e 0x5ec43081730f0a 0x32b626e886f107a 0x9f4088808d02b9) (w 0x28243e680d30192 0x1d8c659816d0f4e 0x21840b9878502ee 0x2b1c5ad4cbd82f6))) (q (q (w 0x29b4563c6850396 0x21ac11e8cbd0c22 0x32d41738711195a 0x217c0978cbb1966) (w 0x1e143b187a70936 0x5cc0bb816d10c2 0x21bc408882702f6 0xdf226ec83d09ba)) (q (w 0x321441e4711847a 0x17fc32885e090c3 0x15ec2be853f09f2 0x874434876307a6) (w 0x1cb439c8217043e 0xbbc30c88d90e26 0x32ce0e98626995b 0x198431c828b02cd)))) (q (q (q (w 0xbbc30c871311a6 0x2722145c85f025e 0x3846594cb586e6 0x8ec0b382d71452) (w 0xa2c31c863b046a 0x214446986110cc2 0xbbc30c87cb10c6 0x204403a885f025e)) (q (w 0x209c3fb886f107a 0xe7c197428b89ba 0x32ce2bd89890cc3 0xa424abc9570521) (w 0x219a157c2af033e 0xa3c0b34cbb83aa 0x49c095428f840e 0x4ae06e8b2c824f))) (q (q (w 0x74c0d2819f1341 0x112c25a4b2d839a 0x1c8e0ea8722997b 0x68a4d1c19f1345) (w 0x8ec4d0863117fa 0x32fe5cf88688347 0x16d62c585b50b1d 0x1954660c7290986)) (q (w 0xb6a661c62d0c66 0x269c27942db8992 0x19d24d3c4c90b36 0x4cc42f467f8cfe) (w 0x13e427d8cbe8267 0x7410284e5042e 0x15a44344cbf802a 0x13cc4df853f09f2))))) (q (q (q (q (w 0x162a4adc4c912b6 0x1bb40cb84c30b4e 0x331e10b8204998b 0x1b2664c0151341) (w 0x2f412e406d80e2 0x217c020847c80e3 0xf5c2ee81c71342 0x13242cd859f0b42)) (q (w 0x1afc3e5886310a2 0x8cc47c873111a6 0x1a1414a80150402 0x13743fb82071022) (w 0x71e41386110ce2 0x15ea660c6ef1981 0x1d8c1e98ccb8aa6 0x85c10f821d10d2))) (q (q (w 0x68c65f8294999b 0x734467813f0de2 0xc6c333869703a6 0x218c4288867199a) (w 0x68e0d3861f0f96 0x1bc63e5885100d9 0x18d416b815f0529 0x26cc334866b1252)) (q (w 0x75433385510de2 0x218c11a823b0346 0x68e0d3861f0f96 0x2d7c4ab8ccd1975) (w 0x19ac11e81a28cd7 0x2e9a0d1c1a70c3e 0x80443488cf0e2e 0x1bc629f8ccd0aa6)))) (q (q (q (w 0xa54020821b1991 0x1a142958201040e 0x290430889cf0ce2 0x14fc37888670403) (w 0x218c42882cb0c1e 0xb9c0d3861f0f96 0xbb43d3849b05d6 0x23cc33a41a38346)) (q (w 0x187c0d381a30ceb 0x21a42838cc88347 0x1cc44df85dd052a 0x74c0e685a1027e) (w 0x166c34b86990396 0x132418d89370cce 0x1f2c4318851199a 0x8f443582330c3e))) (q (q (w 0x15ec29f82008d33 0x864434876307a6 0x199c10b821f043a 0x214434c886703aa) (w 0x219430f87cb10c6 0x21b441e893f0346 0x13743fb828b10c2 0x269a333c8271022)) (q (w 0x1a6630f8ccd1192 0xb5a378ca1d0635 0x1c343d3863b0246 0x14445e789311942) (w 0x66c2bd857d0a7e 0x1d8c4d0865507a6 0x87410c8a2910d2 0x219c3788217043e))))))) (q (q (q (q (q (q (w 0x6940cf8b2d0d32 0x8d44358667033a 0x218c4288233047a 0x68c432861f0f96) (w 0x2184436883d127e 0x204426e87f70516 0x256c4354123904e 0x74c0e6862f198a)) (q (w 0xb5416980a10396 0x1a1c4ca898b0526 0xc6c34b869b027e 0x218c4288867199a) (w 0x6740d188650f96 0x187c335819f034a 0x24fc30f81230e46 0xa2c430886d107a))) (q (q (w 0x209c40884dd0fee 0x2c5c0ce81c68247 0x187c2648557065e 0x219416582cd05d6) (w 0x1fdc436893f0346 0x18342de860f09ba 0x20f417687a70936 0x21ac09182e710c2)) (q (w 0xa2c4138811047a 0x218c4288200827f 0x2f3a0e3c61f0f96 0x18b432a819b14ae) (w 0x4fc43381c7033e 0x8f4165860f0a7e 0x68c30f87cb10c6 0x13743fb886d127e)))) (q (q (q (w 0xba417582e71022 0x48c17687a70936 0x2184145883d104e 0x13242de8c94827f) (w 0x21ac01f858a838f 0x18b432a84c3038e 0x218c33f819d033e 0x219c432861f0f96)) (q (w 0x4ac316403f8b42 0x23cc1578293038f 0x18342ab803f03a6 0x21444338ccd0c1e) (w 0x68c30f87cb10c6 0x187c33a403f8936 0x284099862e8347 0x1f2c4288a0914da))) (q (q (w 0x68c0d2819f032e 0x1e9c09f803f03aa 0xb9c17582ed05d2 0x20f449f861f0246) (w 0x204441387cb10c6 0x218414584dd0fee 0x102c659403f90da 0x48e46b81668143)) (q (w 0x71a099c4bf1381 0x48c0e9813f839a 0x1f2c431885114da 0x16dc64f41a380ea) (w 0x18f20e3c83d1592 0x67c0d14201847a 0x1a1442f8b5b025e 0x804174823d0c22))))) (q (q (q (q (w 0x4cc54842019022 0x2644432896709e6 0x270c345819d034e 0x8f42358c97139a) (w 0x188c564831510d2 0x68a099c8110402 0x325c408886b047a 0x4cc15482a70632)) (q (w 0x204441381c710d6 0x218414584dd0fee 0x2a0201fc83d007e 0xa7a099c485025e) (w 0x13245c541a3970e 0x4bc33d8132838f 0x8061b98a968267 0x2d3414e8be51771))) (q (q (w 0x9e4305428b8366 0x3a448d42cb84fa 0xbb61e889d0859b 0x15f218ac19d09c9) (w 0x2bba18cc51107a2 0x273c29642ed85da 0x137626083d19482 0x18f613982790539)) (q (w 0x2a5a333c33509c1 0xa2c28d466b88fe 0x8ac2be809d021e 0x303c60c88f68ceb) (w 0x15540f989e709f2 0x26b447e467b90da 0x19ec433867f83aa 0x18433a87f700ea)))) (q (q (q (w 0x11ac2318a2b08d2 0xbbc30c803f0876 0x1e9c4138c9710de 0xf4c0b9878502da) (w 0x218441e81770ec6 0x2c1c29f873a8cf7 0x1a6615d8bf48d0f 0x126419780370f9a)) (q (w 0x19ec25e869b892a 0x1e9c3b1878507a6 0xfc0b6817702e6 0x1fda33dc83d10c2) (w 0x155433a8867196a 0x11ac4c48a2b00c2 0x14fc42f803f104e 0x19d643083d30af6))) (q (q (w 0x125424c8687065d 0xf4c33a84bd08fe 0x5cc3d387630f0a 0x85c64b816d02ee) (w 0x21bc30c82ef0cf6 0x19d641e8861104e 0x28ac2ac8bbd0c1d 0x1e1424d83d3097a)) (q (w 0x5dc0b987a70ec6 0x218441e867502da 0xa7c08380968ceb 0x57431e8273041a) (w 0x8363e682bb0192 0xa7c65380b91235 0xd4083810b00ee 0x83404e8099021e)))))) (q (q (q (q (q (w 0x83625e8a2b00c2 0x24e3e680930d31 0x19ee41382a50e25 0x224047872f02a9) (w 0x19ec044c1150236 0x12ec5da80cb0126 0x1e9c437803f041a 0x1e140bb876302da)) (q (w 0x24e41e886102e6 0x42c03e8051194d 0x2640878035020e 0x28ac030822f013a) (w 0xa946564107897a 0x20f4413886f10da 0x34c091410b90c2 0x32c0858115021f))) (q (q (w 0x1d408384bb176a 0x325c31180930fee 0x1e9c33a8869104e 0x1e140bb876302da) (w 0x24e41e886102e6 0x219c28c84eb1369 0x171c29f854117ce 0xf3c1e48bb50b72)) (q (w 0x12f465285ef0c52 0xfc049846b057e 0x21a4413886f05de 0x1e140bb87630cea) (w 0x24e41e886102e6 0x224083c2bb0f99 0x83425d8bb50196 0x24c10b821f0fee)))) (q (q (q (w 0x1e9c33a8869007e 0x1e140bb876302da 0x22641e886102e6 0x12dc0bb869b0ec5) (w 0x1e9c0b987850112 0xfc41e886102da 0x24e65086568113 0x1c1c494853f1685)) (q (w 0x75447e83730cd2 0x1fdc03a809310ce 0x12f4106846908c6 0x1e9c4138861007e) (w 0x1e140bb876302da 0x572049c83d02e6 0x41c08d808f177a 0x41e25d8bb50196))) (q (q (w 0x11ac3fb821f0125 0x1e1408384bd041a 0x5dc0b987a70ec6 0x209c64b885f02da) (w 0x21a4430883d007e 0x1e9a049c0890cea 0x24c24d810782da 0x226430883d0112)) (q (w 0x91a049c2ad0f3d 0x9408b410b94de 0x8360f08b24822f 0x2e6a123c1391869) (w 0x30940078009001a 0xc32181348c53 0x190e0d98b8a826b 0x7fc32bc213002d))))) (q (q (q (q (w 0x7fe10b8067033a 0x19a60c580a50215 0xe5217fc69305fd 0x3943cf46758992) (w 0x1a1e19c89b68cf7 0x1a4e2ca85970a75 0x139c1b681cb0619 0x69c19c8c77040e)) (q (w 0x1a6e30a8886861b 0x81a386c4850e89 0x1d4101472f80ea 0x26bc3ff877e8e77) (w 0x26bc4ee87828e8b 0x4d63e781348f97 0x17b23ffc41918d5 0x2562464c5c50582))) (q (q (w 0x3409d48cf9846 0x69c49e48d7801e 0x22b42a988a691e7 0xa7c15d862891ef) (w 0x24fe15d8c6c926f 0x14da4abc9a505bd 0x1d6a4adcc230e8e 0xa724b3c773055a)) (q (w 0x240068989831e 0x269603a83ae932b 0xb924d3c3011601 0xb924d6c8bd0e8e) (w 0x6ea46bc74711ae 0x117c20480cb022e 0x45e15f80f10542 0x2daa204cc25126d)))) (q (q (q (w 0x352337c1a70cde 0x268249bc9cd1326 0x23245c0499383a6 0x26be119837c9343) (w 0x26de26b84d30bb5 0x2222467c8bd119d 0xb5416d82e91986 0x69c0cf8b2d1106)) (q (w 0x21543e98881102a 0x174444681cd110a 0x270407884a69383 0x143c2f744a7833a) (w 0x217c07288129383 0x274609486a09387 0x1d3a3fcc7f905c5 0x277612b8c37032a))) (q (q (w 0x1b1a50ec139191d 0x103e08c8111081e 0x4246bc8bd11ad 0x26b2008c009001e) (w 0x9dc45e4a578606 0xa84012840e94df 0x502207c0ed0e7a 0x1a52564c005000e)) (q (w 0x3c611800d18c2 0x2fc42f646958012 0x2bbe5fb846d006e 0xc1c577849f0c19) (w 0x552577c2c10b8a 0x14542f74b0180c2 0x46a592c46d065e 0x3240884b438072)))))))) (q (q (q (q (q (q (q (w 0x265645e899496b7 0xcfa4c4c1931311 0x266c1034b5f869a 0x26cc19f499b8522) (w 0x18c433186ab03be 0xc74094812d1556 0x39e32080e683bf 0x19060c48187040d)) (q (w 0x2f740128b670871 0x30742f682a10232 0x3c422f82bf1226 0xaec1268c1c8cc7) (w 0x140e1aa85029367 0x2d9e09c81370fa9 0x9245cdc2bb14ed 0xb9c18987f8974f))) (q (q (w 0x3360668c6c8ff3 0xa5a5dcc5531109 0x1eec14a4297933e 0x8d4596816700da) (w 0x18e434281cd0476 0x234c308868906fa 0x1d3a036c2ef0c32 0x59a0e6c29f01d2)) (q (w 0x234c31c837d11ea 0x1c8c54182068477 0x1eee308867103aa 0xdd41d68b5f0761) (w 0x1aac47ac1670256 0x1fe455d862d023a 0x267e03a82f705f2 0x2aac2fd854b032d)))) (q (q (q (w 0x143c0b385a1110e 0xa9c14689130bda 0xc6c15289471682 0x8140d2819f133e) (w 0x248434e86710e72 0x234c30888d90c72 0x106442a87d31102 0x23cc441888d10e2)) (q (w 0x12b440a892f00ea 0x2a424cfc17b002e 0xc046364a83819a 0x220c0d3899b9336) (w 0x1a14338845f1506 0x266a541c0170c22 0x266e0b687ab00ea 0x14b41d884bf172d))) (q (q (w 0x2aac47a4b2d98ce 0x1d42a88a290d52 0x15442d789968aa3 0x222c4cd81a5034e) (w 0xc4c18b87ab1506 0x1a14396873902da 0x236431c89210ce2 0x87c44388d30c22)) (q (w 0x24bc446899f042e 0x106442a87d31102 0x5c256807510e2 0x10e22a8c17b102a) (w 0x17742cb888b08be 0xbfc131826f04be 0x13dc18d84f903e2 0x3bc1a2828d09ea))))) (q (q (q (q (w 0xb7c08e8b6702ce 0x6740cf82e3167a 0x1cb410182050396 0x220c31c869d0ce2) (w 0x23cc469861111b2 0x20ac03a87d31102 0x7c63d5892d102a 0x7c44b68aef18d9)) (q (w 0x17c40b688ff0f56 0x97e4648c6c83e3 0x220c1768b2d1771 0x6740d381fd125a) (w 0x271c0b6899b0f56 0x28b449086710d0a 0x25b44a388d30c22 0x1d9c1e588cd04be))) (q (q (w 0x85c10f821d110e 0x20542a885f103e2 0x20ac00b84ad00ea 0x310460e41f182f6) (w 0x117c15f81170bda 0xa8401283fa822f 0x244c44381fd8232 0x25b4311845f057e)) (q (w 0x103c1fd426f81e2 0xafc48981170542 0x3c4204411781e2 0x5ec41581f1095a) (w 0x1324066853a83e3 0xa364a38712819b 0x2222176c16d0f55 0x220c1468711019a)))) (q (q (q (w 0x2214497881511e6 0x1d444682ef0cfe 0x5c43881f1025e 0xa9411d40cd82f6) (w 0x1d444682ef0e26 0x33400b8871025e 0x3360f8817b125e 0x1a241be80e11325)) (q (w 0x1f4c440806d051b 0x86c10c82ef10aa 0xbfe4d98c6c80db 0x75411c8afd0bf5) (w 0x1a241be848b0e72 0xfee2d18c4b11b2 0x222c1fd82ff1111 0x86c03688150cc6))) (q (q (w 0xbbc066821f0432 0x1f4c440892f111a 0x7c409782c9002e 0x1b60bd84ad10e2) (w 0x221429f8c670e0d 0x268a066c2db1752 0x38417582e903a6 0xc6c101820501ba)) (q (w 0x18e434e867102ce 0x22044a388d30c22 0x74e40a88550fa6 0x26440ea84a70409) (w 0x23e453686710c76 0x334444823d0c22 0x1d4479888303a6 0x20542f88871025e)))))) (q (q (q (q (q (w 0x25b422f825e819b 0x2222066c0cd05d3 0x74c388888305b6 0x19fc442881511e6) (w 0x1d406682e705d2 0x3a066c871025e 0x67415086b90576 0xbfc3088671040a)) (q (w 0x9bc07882c900ea 0x12b40f88017019a 0xa32066c06d02f6 0x234c31c81670626) (w 0x86c10c812f00ea 0x74e42a87d31102 0x2054189893f0475 0x1d412f896d03a6))) (q (q (w 0xf2c4668871025e 0x1d9c10b821f110e 0x7c403680cd043a 0x1b600b817b095a) (w 0x182a066c3a1012d 0x29120e9cb7f04ee 0xee465e41f18672 0x11ec01e84788433)) (q (w 0xb042dd85ec807b 0x8762aa86a48437 0x8ee20584130225 0x1eda137c33909cd) (w 0x3c37540938126 0x1f12146c00d0012 0x32c08a42db860e 0x3c37442e988ca)))) (q (q (q (w 0x163a175c00d0012 0x238217fc23d07be 0xf2e43987cf10a6 0x16642cd80bd0de5) (w 0x1664038859a817b 0xfee1608b8080e3 0x2aa4487441398c6 0x1e8a232c50f0aa6)) (q (w 0x121c30684a79232 0x1a52243c5f108fe 0x754397455189b2 0x19fe3088671034e) (w 0x13044258c7b1701 0xecc2bd853f0a4e 0x2dcc1d682171092 0x1d441f837311e6))) (q (q (w 0x28b44e388d31242 0x1c3234ac67f104a 0xb8c4a482e707fa 0x29c08e83b50c4e) (w 0xd3419e81cb03ae 0x81c50d8a3d075a 0x1d441f83730762 0x19fc4128695109e)) (q (w 0x184449086bf0ce2 0x20ec3e3884311a6 0x132c42387f3034e 0x1d418643fd908a) (w 0x184433888d31242 0x21144068a2d11ca 0xdb45b98848861b 0x258a33fc53d137e))))) (q (q (q (q (w 0x2e7c4bb469588be 0x133427184f90d2a 0x1a56422867f097e 0x2a5c1dc833d03bd) (w 0x121451e83ad0762 0x12d459d879c867b 0x139c2bf8351074a 0x12fc266853f09c6)) (q (w 0xdb41b7853d0a72 0x1a544278485067a 0x81c10b81cb03de 0x20f403a883f11e6) (w 0x19c439c88e5061a 0x28b449086bf123a 0x210c469861111b2 0x69c420883b0f8e))) (q (q (w 0xc3628f880d108a 0x4743d183051639 0xff219ec16702de 0x20343f98841061a) (w 0x117c4d0430d80da 0x25b449783fd895a 0x26a186c06d061a 0x940ce8695998e)) (q (w 0x1a965a884f71606 0x2094387812b0679 0x73c0eb853f0716 0x133c296852703aa) (w 0xcc43af86a5097e 0xeb41d883b3077e 0x248433889c716e6 0x234c3088a2d0c72)))) (q (q (q (w 0x203441d87c706e6 0x4ae2f887f3108e 0xecc1df86a50ebd 0x4ac41f41cf8662) (w 0x1fcc03a830d1082 0x73c1d6412b80da 0x2e240e7c7f30762 0x234c30889210ce2)) (q (w 0x1fcc03a830d1082 0x9445c0433d80da 0x47441281cb05ca 0x271c51e8a970a5a) (w 0x12144698a2d0d7e 0x20fc25f884106e6 0x4ac427833d099e 0x2952095c06d108e))) (q (q (w 0x19c438b81cf15aa 0x234c30888d91242 0x242427c8849067b 0x2104256845f0a5e) (w 0x1fcc03a812b061a 0xfec489438b80da 0xf409781de877f 0x14e40e58207034a)) (q (w 0xdb41a7853f0a96 0x2dcc5758a55075e 0x13e42878849077a 0x26844278485077e) (w 0x210c256841908be 0x1d428f88410f8e 0x234c35f89210fe6 0x236438b86110ce2))))))) (q (q (q (q (q (q (w 0xc341c584c91096 0x20fc036880d0256 0x121441f41df80da 0x98c0cb81f50bfe) (w 0x213c1fb8b810d66 0xed41dc855317aa 0xcc419e83af1092 0x67c27984f709f2)) (q (w 0x14fc1018207033a 0xdb429e85350396 0x20ec3e38843039e 0x234c490880d0fe6) (w 0x236439c86110ce2 0x1684173860a833f 0x8f4097858b0e22 0x72c147858a839f))) (q (q (w 0x315c16f85a1023a 0x2e0418181d30c16 0x234c31c81cf104a 0x23e44c886110ce2) (w 0x73e41f85531096 0xb640b385a7027d 0x8f409782af0b16 0x163c48c8ad6827f)) (q (w 0x5bc08e84750f46 0x18e43f9807502ce 0x209447c899111a6 0xd44512848683a7) (w 0x1aac19f844b0432 0x74c06e80e10c62 0xdd42568419027e 0x210441d87c71086)))) (q (q (q (w 0x247431c87f300ea 0x184431d868511a6 0x23e44c888d90e5a 0x2dcc1d7883f0be2) (w 0x21040e78849077a 0x21343f9807509b2 0x37642588d31242 0x4740b380e10079)) (q (w 0x1c3410c82e705c2 0x247435f8639090a 0x209441f85a311a6 0x168c2c58233047a) (w 0x132442580dd109e 0x23e44c8819f097e 0x203442087c71086 0xf642687f300ea))) (q (q (w 0xf206ec3290fb1 0x4ac186806d03be 0x3862878412807b 0x133c2328c830aa1) (w 0x188442480e118c2 0xc3401e892f12da 0x143201ec06d1082 0xee40d481c315c6)) (q (w 0x1c5447384e106ee 0x130419c8c7716d6 0x24e451688e5123e 0xff408b40e191f2) (w 0x1584070883d0cc6 0x1744420883b0f8e 0x1b43f9803d00ea 0x21245c48b7281c3))))) (q (q (q (q (w 0x1d4516891f01c2 0x38603687f31082 0x59a08bc0750fe5 0xa8433980d3024e) (w 0x6740d481a10452 0x1eec47e820703ea 0x18e4516893503aa 0x1b74412412b91a6)) (q (w 0x2dac03583bd0256 0x247c423883b0f8e 0x4fe3f98845145a 0x251460e86591881) (w 0xafc22f87f50cc6 0x67c09f883c833f 0xafc070884b022e 0x211c422803d1082))) (q (q (w 0x1a82070c06d0996 0xdc41dc81a907b6 0x1c54473842106ee 0xce42208c7716d6) (w 0x23e449c8a2d123e 0x7542048824827f 0x3c441f83730a5a 0x28b44e3813f107a)) (q (w 0x1f1c42184c100ea 0x4aa09fc7f31076 0x166441285a1147e 0x10841de83d7141e) (w 0x247c49c83af00d6 0x236451688f90e5a 0x110419c883b0f8e 0x210409f884b022e)))) (q (q (q (w 0x384426803d0996 0x1b442287f3108e 0x4ae4d98b8080d7 0x4fc425806b107a) (w 0x211c070884d1082 0x1ae036803d108a 0x11b459282411701 0xef429a88490aaa)) (q (w 0xce463b83af06da 0x1fcc15f8841149a 0x2652070c06d007a 0x20f43318ba7130e) (w 0xf415f811701c2 0x1334036806b108a 0x102401d8b5281c3 0x38c1ed86a70c62))) (q (q (w 0xdb41da83b901a6 0xebc38a84250842 0x23e448f893918ee 0x20ec3e38843145a) (w 0x110403a83390fe6 0x133442588450fe6 0x168c506403b909a 0x19fc29b884f0a7e)) (q (w 0x22f208bc8d31242 0x67415182a10576 0x19c408b81cb040e 0x3c403a883f0c22) (w 0x384426803b107a 0xf4420884b099a 0xee036806b0fe6 0xec5c0824d1735)))))) (q (q (q (q (q (w 0x1e8a01dc06d007a 0x7f4489406b82de 0x12b415f845f01e2 0x1b442086211092) (w 0xee01e803b12da 0x198a070c1d50861 0x12b415f80f11872 0x30e4412413f807a)) (q (w 0x1fcc308863b01c2 0x25b460e8233107e 0x1b401e80f1027e 0x68615d8b80833f) (w 0x211c01e84ad033e 0x57c23c419f80da 0x11f20e7c3df1426 0x14e20e9c12d06f2))) (q (q (w 0x11742ab8ab10efa 0x10e442788cd08a6 0x163c2c583d70b46 0x72c08b84bf09de) (w 0xa84119819d040e 0x184433880f1183a 0x20fc47c8991109a 0x12b403a81a11096)) (q (w 0xec01e87f31082 0x1b40cf813f12da 0xec09584ac8077 0x1f2201dc06d007a) (w 0x3c3a7403d8272 0xb4089406d917a 0x4ae45e874e822f 0x4fe13982810b35)))) (q (q (q (w 0x67e21984290229 0x77e3108617115d 0x7f641981d51145 0x1ada114c00f1329) (w 0x2e52120cc230e8e 0x394591428f8b7e 0xb844a8813a855f 0x1e440c088488277)) (q (w 0xcf60ba8782861b 0x308c095433f82f6 0x243e8412b801e 0xcfa1c5c00f001a) (w 0x12bc0fd83b58076 0xefe45e89588773 0x21fa1fdc0271401 0x22a21fec839025e))) (q (q (w 0x14f2209c83903aa 0x24613443183ce 0x9dc130444b801a 0x1e84090882888cb) (w 0x14360748a10890f 0x14be110871b16d9 0x262229bc5410d05 0x276c43c455183ce)) (q (w 0x198e01c81188b4f 0x153211fc021047d 0xc04646454d83f6 0x19fe14387fe8ce7) (w 0x89a16dc30505b5 0xaf460942278c46 0x1a9605a88c48d43 0x142a10cc61d0431))))) (q (q (q (q (w 0x214c09a44d389a6 0x142e30b870c826b 0x1cda354c61d1675 0x16f409846ab8c46) (w 0x16f630a86c28263 0x2212099c6170265 0x29ac41346c38a82 0x1c1e0b887528dbb)) (q (w 0x1c1a386c1690f65 0x21d2383ca3b02d2 0x1094509870f8672 0x1c6e1e08b6a8e27) (w 0x34007818f1715 0x308c3d5c0090e6f 0x219c223878e8f77 0x1ffe0d98c088feb))) (q (q (w 0x220643284470f19 0x1e42462c0b701ed 0x72c16b470d8e1a 0x23d617a8a9e91c3) (w 0x6ba2d5c5ab0485 0x193c122865b0002 0x13545e740018316 0x99c0df800109a2)) (q (w 0x38416b820703ea 0x311a000c1d511fa 0x2cc5f640e184aa 0x6fe03b8c98835f) (w 0x2802122c19116e9 0x168c28541bb8376 0x142e208859c84cf 0x193e0ca8c1f1311)))) (q (q (q (w 0xf232dc17b1091 0xf60b787a3026e 0xb8c17082550321 0xb3607882cc82df) (w 0x2112035c17b00d5 0x5ec3e448ff82f6 0x211c482883e9213 0x4541b38110921f)) (q (w 0xf60bd803c86cf 0x244e0c5818d0b1d 0x5ba48cc2bb053d 0x9dc597416f8fba) (w 0x24b605c8c028fbb 0x1d0a49fc17b1701 0x130460d49518996 0x258e50584a092b3))) (q (q (w 0x12d451e83830a01 0x1b8c4af85af0b5a 0x236452088e311b6 0xbbc0994383890a) (w 0x1d1c10a41339252 0x25de649831a8a03 0x25a122c1950489 0x89c40e498780ca)) (q (w 0x143c40342278eb6 0x46413d80d09327 0xc8c54440d18226 0x265e3e5880c932b) (w 0x266e30d8613115d 0x267e4548bcb10fd 0x21da4d0c8d51795 0x185445645a78b4e))))))))) (q (q (q (q (q (q (q (q (w 0x5b43a949a38c26 0x4bc23c475382ee 0x283609789a0937f 0x211a508c8d5137d) (w 0x20fa512c88502f6 0x1c0c4204a2982f6 0x28fe4928bca9477 0x29ae00b822b0ebd)) (q (w 0x1e0a541c16d0f51 0x2a7e3d18a8982d2 0x1e3a554c1730eed 0x169a558c8470302) (w 0x21e22d3c83f05de 0x26bc62642018402 0xe7c50584a895ab 0x2b5256bcb1b0992))) (q (q (w 0x4bc56a4ae3824a 0x20fa57ec2ef15df 0xcac2504a839506 0x16ec5484b1d8652) (w 0x2c961eb8a109647 0x2bba596c4ab16e1 0x12ac177892f08fe 0x19b60d3866c965f)) (q (w 0x1282506ca0d108d 0x15ec2ce8399080e 0x8ac11985a10a7e 0x5c16a85fd0bfe) (w 0x24940ea863b0e72 0xdcc5e589270db2 0x24bc23f8a25025e 0x283417784ab165a)))) (q (q (q (w 0x1b66255892f08fe 0x1b64492ca2910e1 0xe7c4b146d98956 0x1672493cb1b0992) (w 0x12842038411117a 0x258e1ee822b043a 0x2a433281dd14d9 0x12841fb83270d4e)) (q (w 0xec0fd822b043a 0x26fc10c837506de 0x257c48e82f3152e 0x106452088d315aa) (w 0x12ac28f857f08fe 0xcd419341dd825e 0x13e437984e1013e 0x17b42f4859d097e))) (q (q (w 0x12841fb84111416 0xec1158963043a 0x2a5c4df836f07ae 0x290447c895f13c2) (w 0xb242bf847f0832 0xcfc0ee884d0956 0x20ec420884516e2 0x249c4978b2f1086)) (q (w 0x260a04fc4ab0db2 0x27c49241dd8732 0xe7c4f3409f8956 0x5ec42746d98732) (w 0x12ac4b1c88d0de7 0x211a04fc09f1307 0x257c56a8bcb05de 0x11fc506c12f1482))))) (q (q (q (q (w 0x2cb604f89a315ab 0x11fc59689230b4d 0x2b8a491c09f1346 0x174c51742f585ea) (w 0x2b8e1de8aeb0a6e 0x112422885f50389 0xef4575821914aa 0x2124422884109f6)) (q (w 0xbbc17887c71076 0x247438b872d15de 0x8664d188d311b2 0x222c42681331481) (w 0x11fc25589270432 0x4ce491809f1346 0x21d4356833506f5 0x152c2d78b1b032e))) (q (q (w 0x17f419283bb0a7e 0x248459386ab0bfe 0x2904469869d1286 0x214c28f847f0c22) (w 0x268c17787cf10e6 0x4cc41f887d10f2 0x249a099c09f1246 0x2b543ac8ad715d2)) (q (w 0xd5c33342198266 0x29b41fc80a9064e 0x72c09789bf15d6 0x21244228841097e) (w 0xe041c985350a72 0x128429f84d505de 0x168420886830bfa 0x2b542558b1d13ea)))) (q (q (q (w 0x23e44af894313c2 0x11fc20c82191482 0x4ce099809f0afe 0x149c24083311571) (w 0x2574382898b1742 0x15041de87390e7e 0xa6210cc37313b6 0xafc60e40b5816a)) (q (w 0x185430c88488533 0x27e04f813305e3 0x27c099c4ab1249 0xc9e0bd888c813f) (w 0x260a19ac1770ee9 0x266c45a409f813e 0x20fc0be87a887f3 0xbd43d144818f0e))) (q (q (w 0x5b4554466792c2 0x258457e86668d5b 0x116423f848108ae 0x120604f89e9013e) (w 0x199e426817b1115 0x11fc39fc92f1419 0x12044928481124e 0x1b0e36188868eb3)) (q (w 0x2bba39fc73f1249 0xa242734923925e 0x12d460e83a5101a 0x24744f08233152e) (w 0x23e453682a512be 0x4bc1c18a4111a6 0x1f1c41d8841108a 0x24bc49182ef05e6)))))) (q (q (q (q (q (w 0x14d429c84bf0396 0xe7c21d847f0cce 0x2494205846f0726 0x128458e847f0e7e) (w 0x1d64240809f0816 0x20fc0c088708513 0x117c51d42f38f0e 0x1204144845f067e)) (q (w 0x8044514289813e 0xe0e1b98a268403 0x1e5c427817d0f71 0xa2404f845913d2) (w 0x27c1448962813f 0x25943fd8848813f 0x1a3c35f875682fb 0x2212144c2d707ae))) (q (q (w 0xbb4420440b9562 0x319c54b42ed80d6 0x8ac109446f910a 0x12d661187fe8903) (w 0x139e255803b1366 0xc62237c8d508dd 0xc1c14743198456 0x10e40758b4b1846)) (q (w 0x29044af89bf07ae 0xb241a0831909ce 0x11bc19f803b05da 0x1cfe2558b7112da) (w 0x44a3acc22b160d 0x22f23fdc0c101d6 0xf5c2cc859f0b7e 0x132c520895f137e)))) (q (q (q (w 0x27c23f864b0e7e 0x249425582ed12da 0x16cc251473f8956 0x128e58d84c9073e) (w 0x2c6c3008b251441 0x1aea2d9c09f08fe 0x1dc48446bb8652 0x7dc1b7854e8fff)) (q (w 0x112452a856d152e 0x2bac27d87170d7e 0x212446c88d3077a 0x5ec421883b109a) (w 0x154c3ac454f91fe 0x1e40ce80328eb3 0x6442718c810686 0x26d429c84bf03ca))) (q (q (w 0xe945394343806e 0x14fc30085670b32 0x1d6444388c10686 0x26fc54b83d706da) (w 0x1fec38b86bf13c2 0x234c47c803b006e 0x5cc441878911b2 0x21c444588410b66)) (q (w 0xcbc5b8896d08fe 0xbb424f849d0e7e 0x1c21a1c09f0956 0x139c30080bd17ea) (w 0x1d642a78b1b0992 0x28a419f803b006e 0x1274197834b0686 0x25b45b882ed093e))))) (q (q (q (q (w 0x11fc39f851f0956 0x2f604f85f10592 0xd0e31086251091 0x210444386231421) (w 0x2d448b43a590e2 0x12ac17640b58866 0x166c13888bc893b 0x127432585130996)) (q (w 0x2f42db85e90cb2 0xb2c4ad44e7813e 0x1aec25189f50aa6 0x128e25585b70cb2) (w 0x233c464833f0749 0x14541ae843907ae 0x2d427384a30c96 0x16dc32c85e90956))) (q (q (w 0x27c164847f017a 0xbb422a8930816b 0x220a05ec09f016a 0x2c845e888870e3e) (w 0x21043c482b708de 0xcfc4b6843b1116 0x2f4325849f119a 0x11fc04f80b5096e)) (q (w 0x2f424f88cd05e6 0xbce05a809f096e 0x116c04f864b0179 0x213a04fc0b505e6) (w 0x2d64b088b50c3e 0x2a7a05ec4ab0949 0x168437242f38d5a 0x290429b88d1139e)))) (q (q (q (w 0x5b442743a586e6 0x268c1fc44558f72 0x21fc30c883e87f3 0xdcc56187b088b7) (w 0x5ac3af446f88ee 0x2114336880c893f 0x94445e44a380ea 0x139e1068a50894b)) (q (w 0x20aa285c4070a15 0x12ac2a7c82502f6 0x129417045b3813e 0x19660da8b128c43) (w 0x4e409b819115b5 0x1ab61808b7a8cdb 0x8ac32c866d09ce 0x2f425585b316e2))) (q (q (w 0x15c09b81908d77 0x1e22372c8f107d2 0x12ac42081730076 0x1aee35d84ab076a) (w 0xf5c25588d11449 0x282c23f80b50e86 0x1d7239fc6bb0996 0x20ac0ee822b0306)) (q (w 0x27c41284ab0942 0x60e35d84cb1416 0x3c006807b169d 0x12840ee822b0012) (w 0x282c0c18b390956 0x60e39f86bb0996 0x60c01d833f18d9 0x1cfc2d984ab1672))))))) (q (q (q (q (q (q (w 0x60e09986bb0996 0x2dc235dc1370329 0xe94443473f916e 0x21223acc88d110a) (w 0x2d44278847074a 0x2d423f875902f6 0x277a3acc1830956 0xef438287170626)) (q (w 0x10c51f87168e0b 0x199436881db13be 0x289c295819b0dde 0xef417c82f70e0a) (w 0x20ac1b982190a82 0x20b441c88251066 0x7ec26c87c31062 0x8662418c2283b7))) (q (q (w 0x308c1608a370815 0x102e25f82df0396 0x102c332c3011845 0xf5c2cb85910bda) (w 0x102e255847f0432 0x76c20584290431 0x102e23f857f0956 0x16461a281b509ed)) (q (w 0x240c09b819105bd 0x139e10684e70b2f 0x1644273814d1359 0x11fc0ed840b1672) (w 0x12ac0c1809f0afe 0x1aea0a6c0bd0eb2 0x1b0c44641db8272 0x1aee19f8a3a8817)))) (q (q (q (w 0x536255814d0076 0x1e1a2cbc1390b2d 0x2b8c43e46c382e6 0x4ca382c4ab10e2) (w 0x1c1443c4133829a 0xfe43ac887f10ee 0x213a0a6c18308fe 0x642178c2f1156a)) (q (w 0xc3444343f983c2 0xe9432d8886861b 0x12ac1788963144a 0x1e721d2c47f0306) (w 0x2bac517894309fa 0x185443988531482 0x21c41c083bd0a82 0x15fc23f84ab0942))) (q (q (w 0x21dc43f85d11416 0xe9443a818310f2 0x4ce09984cb029a 0x25520a6c17b1049) (w 0x16720c1c39f0726 0x12842038411094a 0x16cc09984ab0306 0x13f60bb876a874b)) (q (w 0x18d45048c6f0521 0x6043bf470591f2 0x1c163a28705102a 0x211440689971355) (w 0x1c1647c86350e0a 0x101c208859d0466 0x5c01d86d90942 0x249c4b48b1d074a))))) (q (q (q (q (w 0x42a3acc1330956 0x4c19080a906ea 0x4742cb847908f6 0x15fc17382f705c2) (w 0xc32054c2330316 0x1d14054831b043e 0x2a419e88408153 0x1c144af869712c6)) (q (w 0xec4b48a4111b2 0x2f404f847f002e 0x12ac49383a50b66 0x2d5a054c7590266) (w 0x1cfa05ec4070822 0x10cc0dd8a010052 0xe841cc8b1d0db2 0x2f45218b570942))) (q (q (w 0x2a412b8133124e 0x2a62d983a50956 0x2232085c1770eb9 0x282a0ddc1df0d36) (w 0x60c25084070432 0x10442418c5883bf 0x19c439d4219880e 0x72c0ee82170c22)) (q (w 0x12841cf83930a72 0x14e210cc92f0432 0x10a41cf84830e8e 0x5c10c877d0e92) (w 0x153c58e81df0076 0x27c09980a90956 0x1d2420889f483bf 0x28ea10ccb1d0942)))) (q (q (q (w 0x24bc251830d82f6 0x14e401d80170396 0x8641cf83930306 0x2a404f854f03be) (w 0x27e2558133124e 0x15420c1c21f0e75 0x14e462a8c3701c2 0x12841cf83930a6a)) (q (w 0x12ac05485b3017a 0x12ac492809f0266 0x2a60bb8764813f 0x2032070c16d0f61) (w 0x812099c79f02da 0xa3c00441df80ea 0x6d42c88c3d0a22 0x2210cc30509ce))) (q (q (w 0x139c10c84cb18f6 0xec1864219860a 0x192c24d8219051f 0xc3604f849d0b66) (w 0xe860f184a505bd 0x126c186828f060a 0xa3e04f849d0b66 0x86642082190769)) (q (w 0x210410c83a10769 0xc1424d864b051e 0x27e04f85b3093a 0x8661f4805711e1) (w 0xa3e3d0816d1049 0x1a4204ac09516e1 0x642186c2d51372 0xe861518a9501e6)))))) (q (q (q (q (q (w 0x18a46128b93053d 0x64c0138214874b 0x310a1dac2550536 0x2afc4f544a1804e) (w 0x22cc30c884a894b 0x17a42e28b788a9f 0x2de22a8c4670a2a 0x170c2f6860d04f2)) (q (w 0x2de22c8c559065e 0x164430786090502 0x154449884a51262 0x84400b44a58a9e) (w 0x170c52586088aa3 0x27fc23083cd1262 0x27ca252c54f094a 0x15542658ca318aa))) (q (q (w 0x36c53a86f88a9f 0x203442284e1034e 0x16465c78783107a 0x228406d82ab0c6d) (w 0x21bc3cb8c011046 0x1bd22c8c5910c32 0x203442284e101b6 0x1dd22cbcb8f0f06)) (q (w 0x165c30c879702fe 0xfc2c880170456 0x10ec6118251049a 0x119c2c0846b08ae) (w 0x15dc27c84bf0466 0x27ac2a7857b0f7a 0x11ac2ce859913fe 0x5fe5ae886e807f)))) (q (q (q (w 0x22842a7c7350841 0x153c42245919802 0x5fc2c88619171e 0x10ec2658b3309f2) (w 0x116a2a7c4bf08ae 0x1b244e3852706e6 0x203406dc0db0846 0x208a22dc783108e)) (q (w 0x1864454879701b6 0x14fc62a817f08b6 0x153c3de8ca30992 0x115c21d84bf13fe) (w 0xf5c233858108d6 0x1864406403f807e 0x18643cb40db9046 0x1864422445b8f06))) (q (q (w 0xfc324454f9142 0x18643f6403f88ae 0x165e0b8875e8b23 0x16445c045998f06) (w 0xfc2dd84670b02 0x19242dd806c807f 0x17a42dd812a80db 0x27fc25e44678a2a)) (q (w 0x109a01fc03f0b03 0xb042ce8c6b07ae 0x256c2c8cc5504e2 0x1b2c2c88c228b67) (w 0xce425f84e10dee 0x36c15f845a8b23 0x12f2314c0e501ae 0x165a31bc03f08c2))))) (q (q (q (q (w 0x97415f845b02e6 0x105c2ce827b015e 0x195a22dc5b90bda 0x13940338075033a) (w 0xecc48f88e516d6 0x29c406d45978672 0x167422d823316ae 0x1a04364842707ae)) (q (w 0x153c19c86290b2e 0x292c2ba815b02fe 0xa94255863707a6 0x11842f485ed09f2) (w 0x129401f85b9142e 0x16e42c885ec807f 0x132a06dc4a91416 0xcb42f686490b66))) (q (q (w 0x14d461185bb073e 0x1b20adc39f0726 0x13fc0ad445b8996 0xe7c1c9845b0a6a) (w 0x153c19c80db065a 0x16e433040db82fe 0x36a0adc5e90aee 0x2ba40ad84f90a1e)) (q (w 0x12ac25c84b708ce 0x109a06dc03f094a 0x27ac233415b8c8e 0x24c20bfc4971262) (w 0x115c22dc5e90a2a 0xfc06d85b702fe 0x1ec109417f894a 0x2daa230c1bd17ca)))) (q (q (q (w 0x26d2233c3b300ce 0x842252c3c70ade 0x219a27fc20f1962 0x14f2284c3730a12) (w 0xb0a28ac1e31856 0x2f8c2f6454f84fa 0xc045bc4591857a 0x16ce0bd884a8b2f)) (q (w 0x191e15e8be31945 0x195e002800b01ed 0x110630e844111bd 0x25a330c3310849) (w 0xe6c29c46818296 0x18641778a648d37 0x1bd60058c068db3 0x1e4a336c6590cd9))) (q (q (w 0x12f20c0c1810076 0x7d431946f79456 0x6060c088888c67 0x2e3a37cca13107d) (w 0x1e0a382c331117e 0x257c23e417182e2 0x3d607a87c88e6b 0xa7c0d88255031d)) (q (w 0x6cc27b473f8542 0xee61dc88408e93 0x14565d7820d0a29 0x12920adc15b02cd) (w 0x2f142bc857b099a 0x1d662e28b808af3 0x1e764b6892f0c16 0x6ac1f283790e4d)))))))) (q (q (q (q (q (q (w 0x138c3ab847b0b6a 0x1a2c47286bf1322 0x2734260868d0d1e 0x132c09f884b047a) (w 0x17c44b685d1108e 0xb9c420883b0f8e 0x1e8c0928263108a 0x16720d5c92f060e)) (q (w 0x14e426681cb0512 0x20fc09281ab0a6a 0x17b43d1847f0efa 0x9e418382731396) (w 0x2da427c8b810502 0x24bc4b687bd0aee 0x1e7417388410686 0x272c45d85ec824b))) (q (q (w 0x2e040d5c28104f2 0xa263ce892f12da 0x203414f842f0959 0x9cc41285ed024a) (w 0x2e04181828104f2 0x24bc4b6879d0512 0x182432582ec824b 0x188c4438b69125e)) (q (w 0xa264b681250c4a 0x25b414485c518d9 0xa260928625125e 0x25b464181ab0c15) (w 0x18946368289125e 0x11b412f4125824a 0x188c44385590e06 0x25b449781251082)))) (q (q (q (w 0x25b4160833e8357 0x2c34425425f8356 0x24e42938a13097e 0xa2636a86d3138e) (w 0x97c2f6846d0679 0xd0c2ac896d1906 0x6ac312892f024a 0xcc42788b8e824b)) (q (w 0x18940928b8084bf 0x12fc12f41258356 0x12f409241ab884e 0x4bc09084a6867b) (w 0xde61ef847c8687 0xd0c2ce82891096 0x101406b860d04e6 0xcbc5c08783081a))) (q (q (w 0x14fc2ac83731456 0x20f4665857b108e 0x12dc21d883f0956 0xa262f881250976) (w 0x15c41a1c9cb1701 0xd9409284b70512 0x31dc0348a6a8513 0x15e429a836d035a)) (q (w 0x138426088470aaa 0x1084364891f11ca 0xf7c4228b8f099a 0x36c28789eb0c6e) (w 0x12ac41e8289016a 0x12dc21d84f9107e 0x1e8a0d6c1250976 0x1e0c5c0830702d2))))) (q (q (q (q (w 0xbc42f1846b0c1a 0x49425b81ad02fa 0xa2613c860c835b 0x2e041b2c5c50bda) (w 0xbc40be81ad080b 0x2e0446482f288db 0x6b4092846d0936 0x17b2236c2f102fa)) (q (w 0x1e8a253c5c50596 0x9fc578449f893e 0x2e0416582f30236 0xd0c24d893106d2) (w 0x212a271c1ad024a 0x1b5432488e502ca 0x28cc4228b8f0996 0x24c430087a30a22))) (q (q (w 0x12ac23f849b0926 0x211c27c8125107e 0x59623684e30aa6 0x138c0b2856f0679) (w 0x2e020b2c1ad08da 0x4bc412811d134e 0x26745c0433d907e 0x209419e85ed09c7)) (q (w 0x20fc0d6811d025e 0x2fea19ec165016a 0x1d7c3f984e50456 0x19c034807511ca) (w 0x13e4213815b0d92 0x20fc41e80db07be 0x2d42878b8f108a 0x494255846d02ca)))) (q (q (q (w 0xba406485cc82b7 0x18a43c185ed022a 0xcf40ad80d301ae 0x15fc0d684ab107a) (w 0x59405a846d01b6 0x2a7440641ad824a 0x34c072862909ca 0x48436a815b11ca)) (q (w 0x2e3c0d687a31586 0x36c28783df108a 0x11b40b2884f016a 0x20fc255883d09f2) (w 0x18a40d5415b824a 0x11ac4f285ef0b12 0x24e44c881690f06 0x12341ef84790da6))) (q (q (w 0x213c17880b501b6 0x49441f84ab107a 0x11ac179416582b6 0x1d642f441ab824a) (w 0x1e8c0b2815b0356 0x15dc25c83428357 0x19f20d6c15b024a 0x2034425882501ca)) (q (w 0x72c15d86491726 0x149c2958783097e 0x11ec36a89c702d2 0x9f4306847f0926) (w 0x211c5c0837304f2 0x5f40d6853f0aa6 0x12ac41e82a50356 0x1e8c0b28125107e)))))) (q (q (q (q (w 0x1fcc5a6880c82d3 0x1d406980e5108a 0x212c1d88a050982 0x149c25f864904be) (w 0x11ec36a891f138e 0x20f423f84930c02 0x14fc0b4815b0956 0x6b42a9884706e6)) (q (w 0x49441f87a302ca 0x109c362890e8357 0x4fc42583df05d3 0x1fcc3828c490996) (w 0xb9c18188251392 0x14fc0ad84ab107a 0x20fc2a9884706e6 0x5a414f80d3024a))) (q (q (w 0x6b45c081ab0fba 0xba219ec7a302ca 0x212c26783df04be 0xcf430685bf05d3) (w 0x12ac41e829f01a6 0x5a40ad8125107e 0x2e040d587dd0aa6 0xcf63d18165035a)) (q (w 0x20fc25582e91079 0x149a174c15b024a 0xf5c25f890f0e16 0xba42df859d161a) (w 0x1f7419e880d01ca 0x211c5c083730356 0x20f40d6853f0aa6 0x594092883f0956)))) (w 0x1658f46 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174781966),(1,14647012050793696149510),(4,1474695),(6,1474699),(7,1474707),(8,12080775184),(11,1425454),(13,7708172398800220013494626989596701),(29,15033811097),(30,102814740168801),(31,9187564039927376126066),(39,112163810410637),(49,8117486230120816607376),(53,1278049),(54,1121529913046384852),(56,9003105606937009897652),(68,14362820694),(73,9150404801458388541468),(74,1008903083084841096),(79,16309264599),(80,1085489020795486384),(81,123709554401361),(84,9664413761),(86,990895282651816076),(90,16913465473),(94,1094496219781619895),(98,990894734506696851),(102,8154397742011788673160),(104,65289816381322892860866696),(106,111829918476942290041921591),(108,65289816507438526236926088),(109,9298280541963080966258),(110,74962367014719950362878150),(112,128653330300993),(115,118477903405421912725274630),(122,7932924193449842917440),(124,117659959230615),(125,1657393389933232205),(131,117658213859393),(133,102264245592122),(135,83021718044686),(139,7969745625102869921927),(145,70370489188366),(146,1835137),(147,14351864159359312551942),(149,16309207220),(152,76473524289237686672859340),(153,12215091254),(154,27202970889757340920266758),(157,846779546229506194),(158,12483526811),(159,133605830926517),(166,12483043386),(173,15637422144),(178,1085453280760823834),(180,833251701628076058),(183,6936818045462168944774),(184,10201071633),(190,16644964481),(191,1121528813466951794),(192,1089994266803847233),(193,1360149214235320362),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,99515601338502),(205,194621209362531),(207,968389930710671508),(208,101717107744832),(209,76171477315281164491440278),(214,1139543212714631232),(215,6936818041062511763590),(220,100067236438150),(221,138554573062273),(222,126456052375686),(223,1058442681200550027),(226,113652604392412726822567977),(227,8966176092743229816966),(230,73450582433781526690152601),(231,104584701487576381735501911),(232,1099011912359174291),(233,1558304301049856011),(237,1022419930287661190),(238,132505983885488),(239,166029477404710),(244,102266259726474),(245,128654538793098),(246,128655344099466),(248,13208413754460270772311),(249,8892389116998885998797),(254,8855491099955487432747),(255,3288653839),(256,12766227891567956033595),(262,846779546028187787),(268,1094478076094898315),(269,1121529912375025817),(270,1085496716571312273),(275,111230030661435568656228406),(276,12349530292),(285,995412625906122888),(287,14026924169),(288,15772057738),(289,11289668611578937106450),(290,9298240006262598221958),(291,842273747042017419),(301,8929066404873044705419),(302,837769598330101906),(303,1044959372725772352),(304,1089973376486105234),(307,4612231017210728636476),(310,9298240006267967611082),(311,1612345298024849446),(324,1139544860908789941),(325,1040432681274704047),(326,12080873500),(327,12483526714),(331,16624574905800796888285198),(332,1121514516997619865),(343,1396214296614469687),(344,1094477526137757862),(354,9187564043226314358984),(357,139104060121269),(358,6752197464743073595478),(359,9298244509318174605513),(360,4722884453457749278807),(365,139100905775162),(366,6899906541816393212043),(372,8929278044911022850070),(373,16107602032),(374,1835164),(376,16913399937),(377,1278104),(378,73446966471072129072193565),(383,111829881506892948957519927),(390,309521584070553912365539541018),(394,1612380482799722566),(396,1085494517279613073),(403,138553498501185),(410,138548129792065),(415,1245281),(431,136903225057464),(434,1139547609688113333),(435,6789090952341408055430),(444,12765664862997775466522),(445,100957481266341228285886534),(446,576493741612089370),(449,13356005721448725102683),(453,1474650),(455,129661279064764051601571852),(458,129207784546474),(464,64986515114354248252702858),(466,102816619511958),(474,56524034381555443589898378),(476,15032909871),(479,1139547611231699124),(485,27203930336646697224339496),(488,576519582752784426),(494,1121529912375042229),(499,12470404365078758055954),(500,1094478076094898330),(508,842269349062525062),(509,8965959893569615552647),(510,138550948364315),(514,1139547609688113216),(516,102816619372694),(517,9298240005718076661856),(519,828762947220349063),(521,9298212957725321977899),(533,14564352151),(536,1058470170803527819),(544,544988887400505424),(549,1474727),(551,1139543212648317132),(552,2535581007851665260734022372622370),(554,16912711804),(557,76473745668184817987723480),(560,8486322025807343648902),(562,1103514962096447634),(563,1504317184104259671),(567,104580717175522187203534930),(576,1085463728604979342),(577,1121529911972421813),(579,102265050841115),(590,1761436),(591,10470162496),(592,824254950485975175),(593,8486321999411614703658),(594,8892389117548709028049),(595,1139547610761855157),(602,9150666051476381925551),(609,194620672491619),(610,194621209395299),(611,11806479192865622130736),(613,15705358563),(614,16242229475),(615,16242262243),(617,297137347494716228791800496162),(622,4722884455657577725994),(625,102816753598528),(627,8965964399368870273158),(630,128106460790951),(638,126453501706305),(639,1035927981665935530),(640,98967791911054),(641,2434178864865653283477311055216692),(644,827014676889547573699134709774),(645,133605495578802),(646,828762948898070675),(650,1058470169864003759),(657,63145347830456800377835441619514777626),(663,576522881690099729),(667,4722929496602325114972),(669,136905574211810),(673,153825742750172195952898288657786420150278),(674,2150183021712667094620374800023562),(678,131951059410991),(679,134702591033496),(680,96768432914478),(689,1288079525166833686),(700,75264561580639609889235120),(704,1085491220020134100),(710,576524531696025650),(712,1121515066753458342),(715,1089975026223128690),(716,10201727040),(723,114856808354456190638047291),(725,757657087291571744494617780242),(728,13724918087124272185396),(729,16241279073),(734,563012083009585200),(746,63145794043468081231188187460934246448),(761,1135041812513890484),(770,134706416558269),(776,3539072),(784,133603280773274),(787,14351864145614343323654),(788,9298280511170312593431),(789,14499438098204019736582),(790,14315123789751604543522),(791,14942159955973048975366),(792,15089733908562725388294),(793,123616354679158742884614178),(794,3449143),(796,3514655),(797,3547451),(798,103916131229862),(800,166029410197518),(801,8523413693229625106566),(803,9187564043223428407462),(804,1099011914909532372),(805,139103053611165),(806,3350817),(807,623996742166607659126263726214),(808,123709017530457),(809,14794739135668052885538),(810,3187043),(811,117657945956491),(812,1040428282691068039),(813,16107044961),(814,1139547609687875765),(815,1044962122311057582),(816,1540340479873966102),(817,65289373785565913397985414),(818,124807254859933),(819,16644833400),(820,282270278373146871828672757766),(821,1558366973212573755),(822,69822365957758154433585297),(823,31133049948863736691679246),(824,3547439),(825,102816485187731),(826,1094503917571121322),(829,819740899927097367),(831,83568722632727),(832,66800826086393288456257672),(833,576529479565672540),(834,3547447),(835,13208332681419566800943),(836,576493741612023834),(840,14020088512500852293692),(841,136905506840755),(842,747778653221185014048957448206),(844,7969817698090674757768),(845,1058460825156141226),(846,3547457),(847,8597223194669492920498),(848,1121523862846480534),(849,1139544862318362829),(850,103366643605651),(851,15052993570294320398402),(852,7708187196958688130282974519984208),(853,4237577169922119083631047376055497164277121058),(854,851283145722814621),(856,3285347),(857,14942313105852063088706),(858,75264635322574957228515506),(859,129207784259722),(860,8929061901822569136274),(861,1835160),(863,3514715),(865,10201284673),(867,116560246309013),(869,3514711),(871,1062978719844114637),(872,123616834470152191827386402),(875,576511335945879578),(876,20771641885506027784754795814830170146),(878,9150548933144977547322),(880,1089951383434608754),(882,8965964399369407144070),(883,3285353),(884,1080944184179867760),(885,702641815480746012),(888,576496490458316848),(889,16912449633),(890,96768768565387),(891,1013430876397731993),(892,12618090908758831530006),(894,16644472952),(895,15704948842),(896,2434166482744992868098160277864488),(899,10470228112),(900,35063092006408789468790858),(902,131951865561200),(903,126449877704775),(904,4722884429816101527578),(905,12618608837559453409302),(906,1540294300318351379),(908,13651153631026661179442),(909,12322934004626560786446),(910,8523350641186648252554),(911,4722911480553876947000),(912,3416435),(913,4722848401019082522671),(914,183623811121175),(917,1090000867430719627),(919,166029410254886),(920,3449209),(921,136355885326525),(922,1878051077896093722),(923,1040455773099294854),(925,166029477404714),(926,101167352135815),(927,6899911046515867697290),(928,954875281457422473),(929,9298276039463033012434),(930,1116992773347090489),(931,1474731),(932,1040455772025577647),(933,136355549880537),(934,576509136654090262),(935,1094498968627724434),(937,10470162497),(940,139104933027904),(957,684627416971264024),(973,4722776358269995270214),(981,127008761364660),(989,15503900852),(992,819735405792378934),(994,12483723322),(996,80273610948672),(997,136349642858551),(998,14362771542),(1000,80273610948698),(1002,1008886590141939808),(1004,74962367014719950362837190),(1006,139102986346675),(1008,4722848424660730306640),(1010,1612345848116297815),(1012,126455515504777),(1014,16912908412),(1016,1121529913046376658),(1018,8634040080387332194393),(1020,91280799156778150899605518),(1022,109962371137673),(1023,6457018031068129837153),(1024,1094503917571096746),(1025,8302030247994227081244),(1027,1044962122311344342),(1028,2535600816102142132265419658395682),(1072,15034138710),(1088,8486466127797655748697),(1115,8855373999770321404044),(1116,3394610777814538043406),(1117,14832836817),(1118,1474739),(1119,1044962120432017583),(1121,576522881690370096),(1122,963886328935800966),(1123,247613398103517356855681761295),(1125,1094503917638443206),(1126,119311441690777),(1127,139104933011636),(1128,576519582350270546),(1129,3506304),(1130,2842752),(1131,12550832284),(1132,3383424),(1133,576527279736946744),(1134,113643749955257344492838937),(1136,1414224295265525786),(1137,576527280542253112),(1138,3481959),(1139,4722884455657577693222),(1140,73752592536779443454320793),(1141,3547423),(1142,1058448728514674830),(1143,828762948495417479),(1144,1094478076094898346),(1145,4722830383871055749134),(1146,1414199006430904349),(1147,9335169524304802873450),(1148,3440768),(1149,15089733922307694616582),(1150,11142315338119512449038),(1152,1044962120431952007),(1153,1094477525801844870),(1154,1558304301049856026),(1155,1135043461982617785),(1156,80273610948705),(1157,1062978716488294539),(1158,2170465435547780508135207559380998),(1159,1558374119434092570),(1160,2028478672963555933725056765018140),(1161,203417369329699),(1162,1121523865665077401),(1164,824258249557745814),(1165,963850593868234838),(1167,3481935),(1168,3514703),(1172,3416379),(1173,173174826385422),(1174,133605830647955),(1176,139103322218696),(1177,1040432131049119914),(1178,3481903),(1179,287236849089221411937397956634),(1180,3449175),(1181,963870386218524806),(1182,576487143736918030),(1183,1474657),(1184,1040432131183337622),(1185,3416445),(1186,1121530462063755417),(1187,1117015865104793657),(1188,14315123807345938333762),(1189,247615514018863101733507317766),(1190,1121529912375050407),(1191,846779546229497995),(1192,76171477315285565692346578),(1193,1058448728581857446),(1194,1062978718233223343),(1195,1053945679448522926),(1196,13355960682153648021546),(1197,15839617204),(1199,3416411),(1203,9150404794861318774800),(1205,102816485294234),(1207,1558304301049856059),(1208,9298280542513307295960),(1209,1040432130981970062),(1210,1134992872366907451),(1211,511845830827585578781057061702583154311216),(1212,133046746112064),(1213,2028466291749516060052333485178886),(1214,13208413754460270542886),(1215,13355924648406880313355),(1216,8634085096041432768608),(1217,16913195132),(1218,123155772080155),(1219,62871669594184056575180936),(1220,828762946549137542),(1221,3481969),(1222,9335169527061703000269),(1223,138554573168849),(1224,3449203),(1225,9187564043226314383574),(1226,32040297801453765893636102),(1227,1116992773347082297),(1228,1135039612953886896),(1230,102816753819802),(1231,12766281934764289785882),(1232,576519582350270490),(1233,136355549028477),(1234,183623811121199),(1235,1103484725190959258),(1236,1053908840372183095),(1239,806214706070511642),(1240,145657470096019569166547312004427082432546),(1242,129758144512204),(1243,1693423836756484184),(1245,129207784136843),(1246,129207784038539),(1247,1558296054712647739),(1248,1121528813870317752),(1249,117659958722583),(1250,1139544862318485724),(1251,3481963),(1252,32644945066126123295170586),(1253,139104060407989),(1254,11585073225236054728730),(1255,3416427),(1256,16617195854582279560451134473835200518),(1257,132506722107501),(1258,1612416766616289350),(1259,1080959577744744497),(1260,126454038577217),(1261,14020088508102268911676),(1262,73450139590326567721648266),(1264,3449191),(1265,76473708765688922161774772),(1267,9150670557827942711496),(1269,136904298930380),(1270,1062942976655319104),(1271,9298280542513307254996),(1272,113643749955257344492765209),(1274,9187577558973267247304),(1275,1914089222441615402),(1276,8633918497494601515146),(1277,1135043461982617789),(1278,9298244509318241714317),(1279,132506252378321),(1280,1094477526070509718),(1281,1094477526070542490),(1283,119311374540934),(1284,576491542320398358),(1285,133605831188693),(1287,1094498968359362743),(1289,12618090910408166268950),(1290,563016481593032760),(1291,9187573055923462873301),(1292,129758144512221),(1293,563003285842837578),(1294,7896048723000072126550),(1295,127007620407462),(1296,1099011915513651410),(1297,9298244509318241820880),(1298,15705309290),(1299,13356005721448725102666),(1300,794714),(1301,123709622419609),(1302,3473536),(1303,563012083009781840),(1304,132505110650929),(1306,76171514204273961841959128),(1308,134702725243050),(1310,12765709902292852490266),(1312,3408000),(1314,13208413754460270772294),(1315,12618090910408166268998),(1316,9298280542513911234761),(1317,9187577559523492823249),(1318,2744448),(1319,70373710807054),(1321,950329897300746299),(1323,139100906021018),(1324,1753185),(1325,576509136654090295),(1326,576529479565672508),(1327,8966176068551893532811),(1328,576517383058546710),(1329,157231907782663),(1331,4722929492202868973627),(1332,1121529913046130869),(1334,576493191252230170),(1335,2007219),(1336,1396163716999209010),(1339,1035929081647349934),(1340,123709823778905),(1341,8929070911221921120426),(1342,76473708765686172778922184),(1343,963882484068057287),(1344,8458366497383761163934009743867930),(1345,1278042),(1346,8966176093294126874824),(1347,1044962122311319752),(1348,10201071645),(1349,9150666051479267770566),(1350,1414180314800414762),(1351,576510784109502506),(1352,1121530463808970968),(1353,36574249208860685067567129),(1354,968374537145409671),(1355,1558296054712582203),(1356,1504258906229702730),(1357,1139543212648267957),(1360,1540287703315832914),(1361,1540279456911474713),(1362,34760602292582301121052759),(1363,576524531696156754),(1365,14942272563556993163270),(1366,133605831123122),(1367,12765664871794137030715),(1369,13208918158718316372055),(1371,8117337594290481823883),(1373,123617277192009961460531234),(1374,70374113493006),(1376,2028456387322249135360833805762570),(1377,1558314196654506013),(1378,1558314197728321565),(1379,1072109273214080733941170888747),(1380,12483518599),(1381,2028466291749516060051783729364998),(1382,940873120095320660024565923891),(1383,4722884447410435317786),(1384,1135039063265132748),(1385,247615514018863101733507391494),(1388,12214607926),(1389,792729753094414482),(1390,1932092624492707862),(1391,2028466291749552949036331521163270),(1392,247615514129584100224161562642),(1394,562985691509047338),(1395,103366642786331),(1396,123709890822301),(1397,62128917282904),(1398,7627077366491404415415201427030088),(1401,183623811153947),(1402,842273747780214938),(1403,12215287862),(1404,842272647530389658),(1405,114852675792886373922201692),(1407,132505110683753),(1408,8117490716677812420753),(1409,127008760782983),(1410,76171477315286115515269330),(1412,12619077197077225750535),(1413,1094504467595583690),(1415,183624683593798),(1416,133605831155925),(1418,1630361895557636173),(1419,127008761258150),(1420,2028448957264014187361744988528646),(1421,1094504467595583709),(1423,9298276039463032750258),(1425,9187573055923462799541),(1427,96718677800186443045756969),(1428,1058449279075868826),(1429,119311374639250),(1432,8633913992245169733770),(1433,9187564045425740357849),(1434,73146875099735434166681735),(1435,76171292834334579537576138),(1438,103366643761299),(1439,66498447057536491931697290),(1441,65289373785565913263767686),(1442,623997044361407791259610415304),(1443,96218677100583),(1444,98416425255046),(1445,8966135548799832473746),(1446,1040432681274695830),(1448,8523413684433464967302),(1449,8670987639222433071242),(1450,1040450824424702118),(1451,1099011913835569335),(1452,576487143736950822),(1453,6789217056979600720008),(1456,1121528813870399654),(1457,11585118260682304167978),(1458,49481848905753),(1459,8264983604474263158880),(1460,1121528814205796553),(1461,1504258906229702670),(1463,1540279456911474743),(1464,1835152),(1466,1135039063265132714),(1467,1053944579198673062),(1468,16241819762),(1469,12081037487),(1470,846779546095444138),(1472,1474624),(1473,842272098110234688),(1474,824256600088977543),(1475,9298276039463032791218),(1476,7181262912),(1477,1040455773099180166),(1478,1094503917571063974),(1479,126458199072832),(1480,1094503917638443174),(1481,102816753819818),(1484,121510397894802),(1486,1085495068646342832),(1488,1504261105521393734),(1489,1504261105521393678),(1490,183631797108750),(1493,247615514129579596624601300998),(1494,123709286932626),(1495,1058470169796796554),(1496,138553297805468),(1497,1040455770549117063),(1498,123709286916241),(1499,96768768532615),(1501,9187559539076259971256),(1503,1612345848116207654),(1504,7969898747490334834833),(1505,9298244509318174744777),(1507,576519582283071502),(1508,1139544862318485692),(1509,1558304301117038618),(1510,1139544860908757149),(1513,963886882651439303),(1515,139104060145757),(1516,9150548930945954291766),(1517,136355549880529),(1519,131955691233424),(1520,1135035757280059467),(1521,1103483076057931942),(1522,96768768655499),(1523,8929061902373466046630),(1524,9335043396579684941968),(1525,846779546430816403),(1526,6936818041062713122950),(1527,1103511113872875695),(1529,109961297395849),(1530,7969822201690302128264),(1531,9187397382547679944840),(1532,9150634525729301405844),(1534,224308023345251),(1535,14027415690),(1536,1135033558256771143),(1538,133602945163328),(1540,1117024664487215270),(1541,1040432130981437511),(1542,9298276032309361516649),(1544,1062978719843827886),(1546,9150639029324163661929),(1547,810744149724708998),(1549,1630361895557619754),(1552,13651113095330339184727),(1553,1859764),(1554,12550856883),(1556,9150675031733708955702),(1558,12618090910408166268953),(1559,113643749955257346237980728),(1560,1058449279075877039),(1561,1932092074401251350),(1562,102816619511962),(1563,1094477526137757831),(1565,842274297670328455),(1567,101167351849095),(1570,828762948696760467),(1572,1040432681274720431),(1573,563016481593065532),(1574,601692661014597148005957599258),(1575,4192710258614144095408718211193115768867061794),(1576,11437499272096421175318),(1577,124807120625834),(1578,136904432885943),(1579,1139513522210095258),(1581,12080840728),(1582,828762948898177171),(1583,10469466139),(1586,1035891143395270746),(1588,96768767647783),(1589,117659959230487),(1590,15033860192),(1592,100953939833753197487767566),(1593,28455182449),(1594,183623408468015),(1595,1504258906229653551),(1596,1396163716999208998),(1598,534854781291855221996496420998),(1599,138554573168781),(1602,123159664312385),(1603,1040432681274515591),(1604,134702725259445),(1605,6863017558368784269427),(1608,529895163227562166648887623766),(1609,62481180045575623294736281731837919280),(1613,1058470169058599051),(1614,824255500577259655),(1617,1121530463808970936),(1618,1121530462734844057),(1620,72846451650961772264423600),(1621,1085497267669303441),(1623,11585037196439035527179),(1627,1013430876934668433),(1628,76473745672679621185970321),(1632,8276139231400080858977336694308914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087246 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f42f7846b1511 0x4943d1816902ca 0x1d642f5416582b6 0x183413c8b8082d3) (w 0x5a4202849b0bce 0x594092849b02b6 0x39414f880c82d3 0x16fc13e82e901a6)) (q (w 0x2e0418387dd0c1a 0x5a40be81ad0aa6 0x494255883d0936 0x27f40ae416982ca) (w 0x2ccc2f982810506 0x17bc2f584b70976 0x17a413e8b8082fb 0x5f431482e91666))) (q (q (w 0xbc405a80db0afe 0x12ac41e816502d2 0x5f20b2c15b024a 0x2d406d857f09c6) (w 0x209408e815b05e2 0x59409087a3025e 0x1d1a0adc125107e 0xb6c30682e3134e)) (q (w 0x20943d1815b0936 0x59408e812f0242 0xbaa0adc125107e 0x16020b2c15b0c46) (w 0x156437e85c313d6 0x183c0ad861f02ca 0x5a6092849b0c1a 0x2dea0bec1730f21)))) (q (q (q (w 0x27242f480170ae2 0x14fc37f89eb06e6 0x1f141c5812f0dfa 0x5944e286a30c12) (w 0x6ae092815b0c3e 0x15dc57b85e50451 0xb6c09789ff126e 0x126c01f85c30716)) (q (w 0x1bf430185a105ce 0xc1404481650356 0x187c255816905ce 0xfe092849b02b6) (w 0x227c28888070979 0xf7c26787090982 0x27fc28f8373065e 0x22b443e898d1162))) (q (q (w 0x16fc2e4886d11ee 0x14fc30685a10b8a 0x126c01f89cb060e 0x188c30f81250956) (w 0x5b43db403f82b6 0x56a0b4c61f02cb 0x235c18441ab82da 0x6b2174c9cb035b)) (q (w 0x6b617484b7094e 0x10ec6518aa50f5d 0xa343d8836504f2 0x14fc2a986070c06) (w 0x6ac3d487a7035a 0xfc0b4817f0956 0x24c20d5c12502b6 0x6b630784b916d2))))) (q (q (q (q (w 0xba625b860108b5 0x18342e2816d0519 0x5a40d682e902d2 0xfc0ad81250356) (w 0x6ae0b687b282d3 0x56c311803f02d2 0x18640b687b8807f 0xcd20b4c03f02b6)) (q (w 0x186431188af07a6 0x15fc5248ae9097a 0x2d431188af01b6 0x56c30c8125007e) (w 0x5cc3cb40db82d2 0x2d406d846b02d3 0x4940ad8619007e 0x340048c16807f))) (q (q (w 0x17b413c8746816b 0x4965c98a7a81b7 0x2cfa0adc23305b1 0x9f45f141ad8016) (w 0xba63a2899685b3 0x1f22178c1731091 0xfd420b433d8166 0x10161ef84788687)) (q (w 0x236222dc3df084d 0xe444da446d807e 0xd6427844a78a6a 0xac47644e3950e) (w 0xd662778359068e 0x102219bc33709c1 0x2ba425e44ef81d2 0x16064838b568a23)))) (q (q (q (w 0xbd22dac4471545 0x4fc00642f5891a 0x78c26486b70a2a 0x178e18282de8a2b) (w 0x1afc5098651137d 0x29b22f3c3df0d96 0x17ce0e585eb807e 0x234a303c03f1481)) (q (w 0xfc504461f807e 0x189601f8aa68c47 0x2772314c6cb0c3d 0x1cba31bc257188a) (w 0x107c1d84651833a 0x2a0a33ec92102ce 0x24b43a7468b8936 0x142628483ac8d1b))) (q (q (w 0x122423e81d313a1 0xcec199895f0916 0xdcc3cd8a4111a2 0xa04139859c83a7) (w 0x135c2688aa68d1f 0x6240c6852c8d47 0x1a8c18e81d28a5b 0x273c29683df0f36)) (q (w 0x59a0e9c3731482 0xea4213452d80ea 0x1b1623e86a382ce 0x1b2603c80350135) (w 0x1d1c115820d1922 0x20f4083822b16fa 0x1b5618087cc8da7 0x1b4c41e816d0f4e)))))) (q (q (q (q (q (w 0x1b4c1e988608da7 0x5cc41e46d38112 0x1b4e36987850e07 0x87404e814b0ded) (w 0x9c450e8957006a 0xf4c3e6899d04f2 0x1e1404486d30076 0x41e41e81070e06)) (q (w 0x1f32382c16d1079 0x17c04c805315f2 0xdc57486f680a7 0x1c2604c809b0746) (w 0x1c2450e805300f9 0xe8c51540538076 0xd4013809d0232 0xf4c2bd870900a6))) (q (q (w 0x41c38287a70076 0x22436987030f0a 0x57425b811280a7 0x41e01a8083004e) (w 0x1bdc5fa814b1339 0x25c1d1c0611456 0x3241808035020e 0x54c04683a2820f)) (q (w 0x1e140648107143a 0x1f34180883d02e6 0x32141e9808900a6 0x1c143d34053907a) (w 0x204089405380a6 0x28b2040cbed02a6 0x1b54040408d93ee 0x20638287a70112)))) (q (q (q (w 0x41e25b8b011455 0x246c060808100f9 0x1c143d381730f0a 0x1264580407d907a) (w 0x1b4e36a81528103 0x54401b8bed0225 0x3143e646d595d2 0x22436986d5018b)) (q (w 0x1e1448d80c1020e 0x1c143d3883d02e6 0xdc35281128dab 0x2240628ae902a2) (w 0x1e1448d80c1020e 0x20f438287a702e6 0x55425c88b6818b 0x41c03e86d5018a))) (q (q (w 0x1c143d3891b0182 0x20f40b9878500a6 0x1e9c02f86d280fb 0x1f32060c0890e0a) (w 0x1e9c03e80c10192 0x20f40b987850e0a 0x2044479886480fb 0x3063a58c3f09ea)) (q (w 0x25c04e8079045d 0x1f401a8053018b 0x5cc3c280cb176a 0x54638287a7107a) (w 0x544030814f0ded 0x1c143d380cb176a 0x54641e81730f0a 0x41c08d899d0f99))))) (q (q (q (q (w 0x1e1403e803502a2 0x1e9c41e808902e6 0x1d4091407d8e0a 0x244180815c82a3) (w 0x54400b8bb70a02 0x44c069802d004e 0xd408e803f0976 0x287441e81730f0a)) (q (w 0x22438287a700fa 0x1bdc03080c48123 0x1e1401a80530122 0x1f450e883d02e6) (w 0x24604487050f4e 0x52c0898027012d 0xd404888030972 0x287441e81730f0a))) (q (q (w 0x22438287a700fa 0x43406087f68123 0xac014821708d6 0x27425e806700f2) (w 0x51c0a48bb5012e 0x1e1401a80910196 0x14c03e8a1d02e6 0x1e9c41e8089007e)) (q (w 0xae41e8c850e0a 0xac3b181771079 0x14e31c861e8057 0x1f62f4854f0bdd) (w 0x2462a0861514b9 0x94409f868d05c1 0x31601f88f28183 0xdcc60d858708f9)))) (q (q (q (w 0x9445cc859c821b 0xdcc046414783a2 0xb7c0f184ca811b 0x52e01f86108293) (w 0x20320a8c4c909c5 0x25e44874155844e 0x89e1ef890483a3 0x23e22a7ca451089)) (q (w 0x168c341468d807e 0x1b56270889c8da7 0x30941758279053d 0x1ecc0b688488e07) (w 0x1c0c0d8816e8e0b 0x4dc09c86e882df 0x1cfc15d870c8e13 0x1c0c61282eb129e))) (q (q (w 0x5be0d8816f0e12 0x1c0e3b781771091 0x78410a870b80ee 0x5dc3b7470d82de) (w 0x1ba4124850100f2 0x5bc424870d04aa 0x95658189728493 0xbaa178c2f10f21)) (q (w 0x924151470d8576 0x1c34178416f82de 0x85403b82308493 0x92414e470d97ca) (w 0x6c438487048e4f 0xed2384c2e50e4e 0x1c2414d82150e16 0x3b417843b582de))))))) (q (q (q (q (q (q (w 0x9240f0829d1692 0xbc2124c3b502de 0x9240d886e901d2 0x5be1da816f03c2) (w 0x211a124c1d310f1 0x10921dac7b102da 0x25ea374ca471386 0x296c5b781a506a2)) (q (w 0xac4049879f11b6 0x234c365816d0f42 0x1cc44db8187033a 0x39440641a591f2) (w 0x209409082b102ce 0x6943db47098f46 0x6740eb870902da 0x23ac102820311fa))) (q (q (w 0x69601f86110ce2 0xed20b2c1651099 0x696541802b034a 0x75e43c812f1065) (w 0x1c8a1e8c03f07a1 0x8f45364709807e 0x1c8e0b987508e17 0x47e47a811f1255)) (q (w 0x299c2fd84030b61 0x16c646c873905de 0x20d445281d516b1 0x22ac0bf88b08e4f) (w 0xb320bfc6150c26 0x11a453e42cd81da 0xaec1c5473f88c6 0x28645d80a08e8b)))) (q (q (q (w 0x1dd43abc177109d 0x115c65280f68eb3 0x1cee2a6873a8ec7 0x29823bec98f094d) (w 0x2604441479d807e 0x1f360b9878e8f7b 0x13a3fbc33908b5 0x5cc427404f872e)) (q (w 0x1be637c883c872f 0xe4434d47fb9096 0x1a6e10682ec8723 0x200e5c5843709ed) (w 0x201e457821f109d 0x21123b1c7630bd9 0x79c5ba481189fa 0x21b6505864890c3))) (q (q (w 0x56a443c24d1231 0x1504423415b8396 0x15b42b38807043e 0x26743a3488b807e) (w 0x22de15f8914915b 0xd361a683510acd 0x28020bfc17f1165 0x1bc245dc031005e)) (q (w 0xa41fd46f1807e 0x230622388da87f7 0x642456c8ad1405 0xa7a0c8c8f10d4a) (w 0x211a352c257115a 0x309414e48ad843e 0x237e10f81fc9193 0x7ca24fc753093d))))) (q (q (q (q (w 0x27c43641f3865a 0x4c6196813090db 0x642286c2bb0a19 0x6242a241918432) (w 0x1516235873e8433 0x1ba229bc6150a6d 0x186c64946158832 0x1cfe0f182108dd3)) (q (w 0x1b4a30dc61b0e3d 0x186453346138c26 0x128e01f84a28c33 0x44a000c12f0001) (w 0x306a369c061119a 0x1c3c42f44df89be 0xa8a284c509075e 0x112c00488bd01ee))) (q (q (w 0x3412040f7801e 0x426f82068e1f 0x107c23e400183aa 0x209c3d0812102ce) (w 0xdcc1d883730002 0x756526871a8003 0x142226fc05917fd 0x1d430f871f9242)) (q (w 0x1c7e38f88d2904f 0x23de30f892116d5 0x2eba47ec7dd1179 0x1d1c1ca486190c2) (w 0x24160ab82f291ff 0x572483c3fd133d 0x12e0a0813d0096 0x20da09ec30b02ad)))) (q (q (q (w 0x241248ac781056e 0x2c03d49178096 0x2f8443f491b800e 0x2214205808c923b) (w 0x2bca0ddc1bb10e2 0x167a205cbcb06e6 0xdcc50d83d7117a 0x31b437f87ed0716)) (q (w 0x294a491c70f0956 0x1f1437e8b4b0c3a 0x1bfc007838b18da 0x248c03885b70956) (w 0x16de163822880e3 0x342db82cd0545 0x1c420c844b117a 0xbb2038c923077e))) (q (q (w 0x1c3c03843bf82b2 0x16de47f844e80e3 0x22f43a385e311ad 0x1cba038c92300e2) (w 0x10342e745e38ce2 0x18761b98526881b 0x13fa038cc2300e1 0x1b4a27fc57b0a62)) (q (w 0xc04273815d006a 0x324255803b013e 0x10bc08d44e780e2 0x10cc08c442f8222) (w 0xa0c13a859d0852 0x2fa214c071085e 0x8410940bf81d6 0xbec41c4021804a)))))) (q (q (q (q (q (w 0x2f32012c9750f42 0x12c0ab42fb8b7e 0x9d413982530097 0x27c24e807104a2) (w 0x1843a08428885f 0x16740ae85c104fa 0x3245b8842f0d1e 0x1c424e84ab0d76)) (q (w 0x9e40254429813e 0x10cc1f8819f09ce 0x2dc435d80c90852 0x1c404f84ab093a) (w 0x67e3a3853c80e3 0x1c2a214ca190979 0x8cc4a0442f807e 0x15fc25f84cd0b1e))) (q (q (w 0x143447789888867 0x39440c44e78576 0x1bf60b9884a8da7 0xc52385c5bb0a75) (w 0xce4369431589f2 0x1c323a0c4230842 0x2984422470d83ca 0x72c04647c5807e)) (q (w 0xe361c689109247 0x284a492c5a10a6d 0xafc65246298c52 0x24ae0e5853c924f) (w 0x88611080750cdd 0x28b2337c03f159d 0x12ac015492d807e 0xce42608a44925f)))) (q (q (q (w 0x1b1c061813a926f 0x44a09dc0d90236 0x1924a7c11904f6 0x255e24b849b0092) (w 0x267452b874705c5 0x474090812f0f42 0xf7c2ce87b492bb 0x14e423c860107ae)) (q (w 0xdcc32287b112be 0x11fc45c816706da 0x22e64a7828c8c03 0x8bc3d0820b0c01) (w 0x9c449d855305c2 0x1ec414682bb0596 0x59c322895f1796 0xb9c45c80d3004e))) (q (q (w 0x11fc3d387a30636 0x85c03382a5007e 0x43c4a742cb92ba 0x43e033803f096e) (w 0x43c300c16d1701 0x255c04e895d0596 0x12dc25c849b0956 0x43e23686970d16)) (q (w 0x3406882bb01f9 0x25c03280050016 0x124c24d84ab021e 0x43e25b84b9092e) (w 0x14f41178c490999 0x1b2c22d42cb8aa6 0xdac19888d30e4e 0x156c1158571002e))))) (q (q (q (q (w 0x3f414e819d0596 0x13c10b8005009a 0xfc04b809b00ca 0x24f2027c08901a6) (w 0x27400b819d042e 0x3f40248077053a 0x13c03380270332 0x4ec30583f30b3a)) (q (w 0x9fc14186c70186 0x43c08d811901b2 0x125c249849b0956 0x1a2c01f84b70972) (w 0x13e24d849f1262 0x126c24f80371261 0x317c243404f809e 0x126c02782f280cb))) (q (q (w 0x30e0b687a0809f 0x179a06cc6010519 0x127c0b687b5176a 0x5b43cf410f9506) (w 0x43c06980e51232 0x12ac044803f11a6 0x12f41b1811a821f 0x43c0e8854514fa)) (q (w 0x171414185c904fa 0x1afc03280d90fba 0x1834147803f11a6 0x13c255808905e6) (w 0x1ed455787b081b3 0x234c35f816d0f52 0x14341a1810e8277 0x14e4184860304fe)))) (q (q (q (w 0x1c4423e879f06da 0x1ea43da854507be 0x234c35f813b02da 0xdf411986890396) (w 0xb9c02782f30186 0xfc255808901b2 0x11ac4e040c380ca 0xfc46a81d0821f)) (q (w 0x9fc28683428277 0x2ed44f686030612 0x72c25e880d08fa 0x2a3c388875f0d7e) (w 0x4ec2a2816b11a6 0x1e8c412884b07be 0x36417380c3107e 0xfc2558089009e))) (q (q (w 0x2132061c2f300ca 0x12fc5158a4506ca 0x155c4228b8f0612 0xdb44f688010a7a) (w 0x30c179804f0956 0x1a3c18440d9907e 0x36423e816b87ae 0x23e40e586bf13c2)) (q (w 0x20944248a8f11a6 0x30c032803f107e 0x18e433e40d985ce 0x21d40f8887c83a3) (w 0x252c2218820851f 0x37c14f88170f7e 0xffc06980e501c6 0x1eba165c421084e)))))))) (q (q (q (q (q (q (q (w 0x1b5c165833902da 0x234c35f86cb08fa 0xd0c14788788687 0x12fc26488f913c2) (w 0x16fc13c813f194a 0x12ac044804f0fba 0x3640b5830900ca 0x36606182f3007e)) (q (w 0x3940fe80011159 0x59c10282071506 0x1afc338863b138e 0x184451686391242) (w 0x19401f808911a6 0x440d413f80ea 0x2a0c06980e50546 0x18ec4e3819d02ce))) (q (q (w 0x18e449086bf0ce2 0x234c3088a2d027e 0x19401f808900ea 0x59c0b6867a8003) (w 0x5ae0b68092827f 0x19c10882170636 0x1afc34e890f027e 0x5c46986110c72)) (q (w 0x2c286800103da 0x9e41eb83f3194a 0xc243ee85bf0d1e 0xfc2558089009e) (w 0xb9c2bf82f300ca 0x606c80c30262 0x36603380750aa1 0x4aa098cbb50ded)))) (q (q (q (w 0x18342df813f8956 0x6061804f0002 0x127c061c3d30ded 0xbcc027855903fb) (w 0x272c18440018002 0x602780010c1e 0x12c0ab8c451019 0xc1c306827d0506)) (q (w 0x13c0b988fd1702 0x2cc0ab43098002 0x9f4141829f0096 0x316c47e83070c1a) (w 0x402783090efe 0xd0e2618aa68613 0x1e5217dc2fb0255 0x116e426836582e6))) (q (q (w 0x12ac000804f05f5 0x121e37e879285f7 0x124e01f8a09047a 0x224184867f0f96) (w 0x124a24bc2fb0956 0x126e044867f054a 0x1e1a155c2ab0f25 0x354243454596ca)) (q (w 0x181c24987210a8a 0x12ac04485a10cfe 0xaaa06ac2fb0612 0x1b2c2a287fb1426) (w 0x17b421d88d30926 0x125c01f80d50936 0x224184867f05f6 0x5cc41240d58956))))) (q (q (q (q (w 0x12a06ac0d50f02 0xaae2e580cb001e 0x5745f480610261 0xbee00080d5009e) (w 0x406a813f0555 0x59a155c04f0c1a 0x5dc42243098c72 0x756034803f03aa)) (q (w 0x124e40681770eb5 0x2092054c0a9107d 0x89c37f410b8216 0x1c3c16d8b79025e) (w 0xaac303895f0716 0x12ac044813f0002 0x105c05b83f4844f 0xbea155c0cb0226))) (q (q (w 0xc1c064860d0b92 0xbee00080d5009e 0x125e1cd870f0ab5 0xbac0088b8b03a9) (w 0x1c3c267844b0012 0x12f424b86091972 0x13c17d822708d6 0x46255808901aa)) (q (w 0x242e180390555 0x444ff83d3079a 0x89c23584bd0956 0x406a804f05f6) (w 0x617d8227119e 0x23f43a382db05bd 0x1974008c2c911ae 0x4206ac001009e)))) (q (q (q (w 0x128a113c001009e 0x674604829d0306 0x4c43c841838e5e 0x1cec0c1884902e6) (w 0xfc30880170ce2 0x17240e581e30a62 0x155c30682df04fa 0x89c4e587dd0606)) (q (w 0x4c606a8001009e 0x60e43c808d1145 0xf7c19c82cb08f9 0x219c452889b159e) (w 0x1b2c303895f011a 0x21da113c03f11a6 0x217c43d828f18ca 0x2a1c0c182270557))) (q (q (w 0x72c62b851d023a 0x9f451c87dd0652 0x18344f1853f0ab6 0x23e44f084cf0c1e) (w 0xc0c0084183807e 0x12ac0008183044f 0x4c602780d50262 0x5dc054808d0ed9)) (q (w 0x72c061802b0276 0x417082df023a 0x13c307853f131a 0x12ac06a8131007e) (w 0x4209dc04f11fa 0x13c30680011472 0x21f446e87868307 0xb2e01f885f107e)))))) (q (q (q (q (q (w 0x22943fa8c2d0f1d 0x60a16dc8a710ce 0xb6c307853f1246 0x168446c872d0596) (w 0x1b2c09d804f0c1a 0x12ac06a803f11a6 0x60e0fe82f28277 0x409d81fd860a)) (q (w 0x3540278131131a 0x154c0fe860e8277 0x13c098898d0276 0xd1a06ac0d50002) (w 0xa940d241319176 0xcc43ec8b8e8277 0x271c30e80e0834b 0x13c11340e1945a))) (q (q (w 0x74439a41fd8002 0x1d41b986070c3e 0x18342df8010844f 0x402780d503fa) (w 0x217c49b88748003 0x1632008c87d10ee 0x13e1ef8acf15ce 0x21e445181d310d1)) (q (w 0xfc403821f1156 0x7f615f8c8681ab 0x2922144c27d0511 0x3bc3e442db8afe) (w 0x14c0b342eb81d6 0x154c367844e80a7 0x12f41d988c285f7 0x1d7c01f852e8607)))) (q (q (q (w 0x882227c4f91092 0x2124422880d0782 0x23cc3ad42218ebe 0x8841e0c1770ed6) (w 0x46401580ed00ea 0xfc1b485130956 0xc0a110cb710a9a 0xc0e23584f915d2)) (q (w 0x113c15f80750781 0x11ac18185130442 0x15345b8849f007e 0x121422042218e06) (w 0xda652d880c8607 0x56208bc035022d 0x3b40b8427f84fe 0x13742a088a08783))) (q (q (w 0x308443144418a56 0x135c2688873112a 0x125e61282a2889f 0x2d6a24dc0071669) (w 0x2dc35244a38576 0x95c507874f0176 0x4dc13e88d689a3 0x137600580710c6e)) (q (w 0x1baa295c0750a11 0x313a297c7c902da 0x24422a2c5fb164e 0x12fc57d8383162a) (w 0x1ebc5c884f30f62 0x30bc221843d09f2 0x1e943d688e30bba 0x25da2a8c8f90e62))))) (q (q (q (q (w 0x174c07d86a70da2 0x16741eb8b6f0886 0x15442d085af0b5a 0x1cc449c8295033a) (w 0x23e44a1869d0d0a 0x1e8c01f86070c22 0x3943d287990f5a 0x181c4e78a710466)) (q (w 0x18443428a2d1316 0x2bfc07040fb807e 0x1ebc3d984c911b6 0x3941568a6101f6) (w 0xa32070c4bf007e 0x3843cf840f0576 0x2cac5da81650e86 0x5ec21d846308d6))) (q (q (w 0x422a8419000e 0xbb417987531506 0xffc2fc40e182da 0x2aec35385ad11c6) (w 0x236439c86970636 0x236438b85690a0a 0xa941588092881f 0xac6076849a8127)) (q (w 0x17ec2b5826b0c65 0x154624586a684d7 0x2d822a9c2ad14e1 0xd0a2abc44b1846) (w 0x18bc4a586ed0b52 0x1d3a1a1c37506e6 0x306c3ed4559849a 0x22122adc189031a)))) (q (q (q (w 0x1ca42d845ad9342 0x2b9436885830b63 0x271c2a08b630a52 0x244308863b18e6) (w 0x1b442d845bf85de 0xdf40af82928b63 0x184434282a7046a 0x4bc247423585de)) (q (w 0x8f44e683c311ea 0x1b442d886df0d4e 0xe2417786110c76 0x15a2153c2350c32) (w 0x2b942df85830a06 0x271c4c58b630a52 0x100c308863b18e6 0x18641c482ef0122))) (q (q (w 0xd544d843c38a82 0x15a415483890786 0x31cc4c584c70b7a 0x24420186110d3a) (w 0xaa62a0861905de 0xe2649085250755 0x18bc1d780150849 0x289c23880a707ce)) (q (w 0xd441ab83890b1e 0x225c42d87e70d4e 0x271c46986cb1242 0x268c520872118e6) (w 0xbbc04884030ac2 0x20dc0ec85410c32 0x130426940158d82 0x159400a8325162a))))))) (q (q (q (q (q (q (w 0x1b4430c8c73138e 0x15844d185410b62 0x1f9c1118197106e 0x28ba00ac897044a) (w 0x8f44e68015054e 0x1f9c15485bf0b62 0x184431d889710b6 0x24420185611346)) (q (w 0x229c2a0861905de 0x15844d18235106e 0xc144784015906e 0x2e8c10b80d8832f) (w 0x12245e541d98b7a 0x66c37686b31556 0x21643f1833b0672 0xf844634223912a))) (q (q (w 0x88c3cd83b107b2 0x72c0ec83b70776 0x21ac1b9808d0706 0x225442c87e30956) (w 0x234c35f89210a82 0x22ac0bf8a2d138e 0xf64468417f9166 0x178445842238912)) (q (w 0x11fc25e843b08d6 0x15f429f84f90bfe 0xc4c45583d31956 0x1cc44028217043e) (w 0xfc520894311f2 0x5dc3b880011166 0x308a11ac84b090e 0xd440f86b70946)))) (q (q (q (w 0x1b8453888a501a6 0x4e4119822702ce 0x1fe416f8b3d023a 0x80c17388350396) (w 0x1dc411a831b098e 0x5b40bb80750f6a 0x12ac43d88b310d6 0x121c42588050002)) (q (w 0x23e431a88d30c72 0x236434b8a2d126a 0x198427a4235807e 0x1aaa153c4f90bb2) (w 0x15a41dd84510912 0x2dd426682a71186 0xab440f82a101a6 0x225442c87e30566))) (q (q (w 0x262c46986cb1096 0x236434b8a411286 0x80c0e588b3054a 0x1d410281c1033a) (w 0xfc5168935100a 0x28c46141c19156 0x17bc2d084f90bfa 0x704458846b194a)) (q (w 0x250c455817f114a 0xc44152803f1482 0x21ec4258235062e 0x21ac00088b3090e) (w 0x292428840a38956 0x91c41a41c188d6 0x3b45a48167025e 0x207c14e82a101a6))))) (q (q (q (q (w 0xf4c0e088b1055a 0x8140e5819d0146 0x1d43da87710406 0x443d816d02ee) (w 0x121c4258805062e 0x28b449a88d30c72 0x60411a82a5007e 0x176438040a39096)) (q (w 0xa120c0c1c906ae 0xfc34441c18582 0x1a9c1c0855c846b 0xcec199857b0c62) (w 0x88c1d883d30456 0x1f8c452837302fe 0x22cc051889510b2 0x247c255886b10f6))) (q (q (w 0x5fe000803f145a 0x20d40bf85971651 0x4bc094812d02c2 0x1ed443d80a3023a) (w 0x28e0bb877102da 0x32c4ad85c7082d 0x12f41e98bb5131e 0x10ec2218ae91162)) (q (w 0x22944bd874d0696 0x1041b783a900e6 0x11ec0b38bcb07ae 0x1ed43b880a308f2) (w 0x5cc0b681770f26 0x21ac43d88950fc6 0x18e4520895f0956 0x5fe000803f11a6)))) (q (q (q (w 0x109c1a984710755 0x122c35383330e9a 0x18c4425817f0912 0x1f8c0b1807300de) (w 0x21ec459889510b2 0x23e449c84ab10d6 0x401f8a2d123e 0x246417789ae82ff)) (q (w 0x22cc2048b79106a 0x207c4258001007e 0x34c06b80e50f26 0x12ac435817f02ce) (w 0x5fe01f88d30c72 0x88e1f080df0d89 0x12ac435887b02fe 0x29044af88f91272))) (q (q (w 0x5fe01f88d30c72 0x28e0bf80a31095 0x28e05185b31111 0x2e020bfc50f1331) (w 0x91e6128c491726 0x91a142cc531891 0x14419e424783c6 0x22fc21b865680a3)) (q (w 0x8c45c085710576 0x6cc10789410a72 0x25cc02a80771892 0x54c17940558f92) (w 0x2e0431e807b0106 0x15400580e90156 0x6cc4b9820f00a2 0x11fc48240559282)))))) (q (q (q (q (q (w 0x1e0c41f812f1526 0x213451080a3107a 0x1d1c15e827d0c7a 0x2dc05980e90156) (w 0x1540f283a10f92 0x250412388250366 0x230442640559892 0x1e0c41e84f918aa)) (q (w 0x3b454a84f509ee 0x31241528055005e 0x1560d9803f1282 0x1d7a055c03f11b5) (w 0x18b2107c22b0782 0x49c2b482d303f2 0x184453687170c76 0xae4107884911b2))) (q (q (w 0x13d40e584f90156 0x2edc01784a1042e 0x1ae43e482630026 0x20ec3e3803f04c2) (w 0x8cc41281b31086 0x2f9a055c24700aa 0x91c0d9824b058e 0x2aa0fcc0ff00aa)) (q (w 0x6cc0fc86b90cae 0x2ae2e880ff048e 0x7e602a824b1701 0x15a416985f50b15) (w 0x1c5c31d87211982 0x23643088a4111f6 0x72c27c84bf14da 0xbc25084f509ee)))) (q (q (q (w 0x1c3410b87c90026 0xaf4323828b1092 0x7e413086b904c6 0x1f1c01f80ab109a) (w 0x147c0d984d91076 0x28c02a8233104a 0x16445c040ab848e 0x2ac21d8447109a)) (q (w 0x1fca055c83d0366 0x54c3d141f983f2 0x144024884f023e 0x1c344b98bc900ce) (w 0x9cc13a80d303ca 0x119413086b90326 0x8cc41281b303f2 0x2ac3c182b100aa))) (q (q (w 0x152024c7f3048e 0x1dc2cc4051980a 0x1ae461f8b4901e2 0x6cc45e824b04e2) (w 0x25cc123805100aa 0x92c07a86b88157 0x6cc05581e50e8e 0x1240288055048e)) (q (w 0xec2024c7f300a2 0xcc402488471712 0x28b448f87f30e92 0x1242678067007e) (w 0x3c43b186ba80a3 0x12426781b31716 0x15600580050fe6 0x1d7c5c580f102e1))))) (q (q (q (q (w 0x1ae402a8c090456 0x14005827704e2 0x1441098b310e8e 0x1fcc02484cf0366) (w 0x18f40d74051984a 0x1560f08b830332 0x1d1c11582bb0b31 0x15460481ed17ca)) (q (w 0x1444a08c49005e 0x6cc02484cf0e92 0xaf43a3402f8fe6 0xbc3f980511892) (w 0x133c12a8802805f 0x1fcc0d9802f0092 0x25041388b80805f 0xbe3f9802f169a))) (q (q (w 0x245a024cc0b0849 0x2a540798191013e 0x9ec0d089410c7a 0xbc1268c490366) (w 0x122028c7f31702 0x111c46988db0d96 0x1e0c4268051107a 0x34c15281a1057a)) (q (w 0x2e0412689411892 0x12601787f3007e 0x2e82028c5a30121 0x13041c14055949a) (w 0x2ae5c680a2813f 0x1e0c079c17b0f11 0x112440486a881eb 0x28542ee84b30962)))) (q (q (q (w 0x1ce439686e30b46 0x1d6a08fc61711b2 0x111c43e417180d2 0x109421383df0f0e) (w 0x64e2cf80a28323 0x6861eb84bf0b0e 0x1c6a0d7c3d715b9 0x2f1c43e41ed80d2)) (q (w 0x28a0fcc03f114e 0x2ec20b420f80e2 0x31e063896b1472 0x442782f5107d) (w 0x91e01f87a305da 0xdf436b87391599 0x2a0a125c03f11b2 0x1ce4494895f0036))) (q (q (w 0x213c05188d91482 0xfc3d182ed0002 0x2c8c2ab401b848e 0xafc4a688c8848f) (w 0x120c5c0425588d6 0x48424686d707ae 0x441284551506 0xfc17687a30036)) (q (w 0x11fc492886c84c3 0x72c0ec83b3097a 0x15041c1808d097e 0xfc51689c7123e) (w 0x13e43f287ae83b3 0x14ec2f484bf0992 0x1a1c3cf428b88d6 0x9543d784bf002e))))))))) (q (q (q (q (q (q (q (q (w 0x9458d842912aa 0x12a42fe839f0726 0x16e45da84bd08fe 0x7643d8828b0b42) (w 0x23e446c89e10e72 0x6ac00084551506 0xbcc235826102da 0xfc01582ed093e)) (q (w 0x261a12ac2ed0956 0xd4196823b004e 0x12a401380cc8477 0xd425c823b01a2) (w 0x5ac07d879e819b 0x594035816d0356 0xbb4000845504aa 0xeac2218baa81a3))) (q (q (w 0x20345c78ac314b6 0x3443d187c71086 0x247c12a81650056 0x1154520895f145a) (w 0x3ee01f82ed0002 0x3ec076894f0255 0x127c01a80131506 0x7643d840fb85e6)) (q (w 0x211a0b5c16d0356 0x257c0b587a3158a 0x2a0c00084551482 0x3ea0b5c03f05da) (w 0xf245ff816b166e 0x14bc06684bd0766 0xbcc24f80010956 0x221c00640cd85da)))) (q (q (q (w 0x7fc2b6400d85e6 0x13ec4be847b074e 0x48424680e50246 0x21244068845171e) (w 0x59401580d10f46 0x1c5c47c89e104aa 0x1154520895f11b2 0x3ee01f82ed0002)) (q (w 0x19411dc52d002d 0x12f2130c1e703ca 0x14e42af898f073e 0x5ac00680d304c2) (w 0x3ec00088d30c72 0xfc17684ab1506 0x1ebc1d98a98801b 0x11ec23f848d097a))) (q (q (w 0xdb402c8a5f00ca 0x247c4af80fb001a 0x12ac0158a2d1482 0xbb4541800108aa) (w 0x1f62006c03f02d6 0x13245688329068e 0x12ac12a816b001a 0x3600282ed0002)) (q (w 0x132417084dd01f5 0x1674626859f05ce 0xf5c4af8ac5108e 0x209436b89031482) (w 0x1e8c00d8121091a 0x2a0c00084550956 0x34066800705da 0x7c43d74059807e))))) (q (q (q (q (w 0x27840d184bf0992 0x34447c825901d2 0x1640b681ab02d6 0x594000800d019a) (w 0xbb4255802b04aa 0x236a006c03f05e6 0x14141dd856d062e 0x16601f88d90e2e)) (q (w 0x238c28385f5081d 0x1cc418983110dd2 0xfc46c871711f2 0xad422885d4819b) (w 0x34601f831b0566 0xc5c36885af11c5 0x1aac24486a701a2 0x1c5c39c8059019a))) (q (q (w 0x1e943d688d90d2e 0xfc0b681ab0f32 0x2d5c0d2836880b3 0x17f44ed85a1108e) (w 0x25ea066c03f1092 0x48c1a680190082 0x2d5c40680e514b6 0x210c3e385a10bea)) (q (w 0x176a00cc03f07ae 0xbf400c86831012 0x1ce44af847b019a 0xf5c1ec87310e2e) (w 0x1b5c47c88d91482 0x2124090848d104a 0x1e8c3e3883b0036 0x11541c08a8300b2)))) (q (q (q (w 0xac0b280011456 0x3421d846908b2 0xfc12a82ed05e6 0x11ac10d828c801b) (w 0x166538879e8033 0xc4428580bd0466 0xe7c2ff832f004a 0x5b43dc89e70a7e)) (q (w 0x162012c03f08fe 0x2f2c03280bd0126 0x8cc51183b509d6 0x1044505859d1442) (w 0x11fc520895f080e 0x236439c8bb1004a 0x2a0c00c88f90c6a 0x4255802b02da))) (q (q (w 0xbb424f83d305e6 0x2b2a02cc03f001a 0xdcc1d8801f025a 0x11bc03a82051796) (w 0x8ac58d8017076a 0xe040ee839f042e 0x2ec401280590952 0x1eb43cc83d308fe)) (q (w 0x18d400c84ab0056 0x24d446c873911f2 0x29044af8a2d123e 0x43dc800d1506) (w 0x5b417682f3093e 0x2b2c1d8401f807e 0xdcc0b0812d1612 0x24e41da846f1796)))))) (q (q (q (q (q (w 0x257c516891f11f2 0x6e2012c03f1482 0x8ac02d81e91912 0x2c2c5c6864911fe) (w 0x13242aa821d0cea 0x1661948347065a 0x5c46d80750275 0x15dc10b822b09f2)) (q (w 0x640b284ab1956 0x60c1c082f302da 0xf4c00f84bd0876 0xfc176800d093e) (w 0xf5c555847c80cb 0x12fc0cd87430dda 0x2c24032853f0a4e 0x136402c83b506e6))) (q (q (w 0x643d287990afe 0x271c48f88f91272 0x2a0c520895f145a 0x60c196816d0002) (w 0x7c25e80e10876 0x34255802b07a6 0xfc24f82f305da 0x15541eb895080b3)) (q (w 0x1643d789e71542 0x12f4194832d0876 0x23e449c801f0306 0x4255802b07a6) (w 0xbb4006816d0032 0x6601f849f05e6 0x89c4f384c9108d 0x2e0400b821b0182)))) (q (q (q (w 0x12dc1cf81dd0456 0x146a00fc32907a6 0x941eb81f3160a 0x123442187c70dae) (w 0xcb4194800108aa 0x12f4235843b0702 0xac3d18121003e 0x12ac00d88251506)) (q (w 0x3424f83d30032 0x7e01f82ed05e6 0x296c270818114e1 0x20344228b8f0466) (w 0xdbc510859d097e 0x104450580bd108e 0x30c2548ac508f6 0x27844af83d707b2))) (q (q (w 0x290436b801f0c6a 0xac090848d11f2 0x12ac41284551506 0x20ec421801b0002) (w 0x342b080190f46 0xfc24f82f305da 0x26d42b88210801b 0xcb40f289bd1516)) (q (w 0x94c32481990656 0x13b4264870f04ee 0x2b4200cc071038e 0x4aa00dc4c901ba) (w 0x7e26480710182 0xfc26b84d50d05 0x13e4271852a804b 0x1c1438b89211116))))) (q (q (q (q (w 0xecc25588d911a6 0x16601f84cf0002 0x19616085c71949 0xf4c04580b5045d) (w 0xafc07e407180ca 0x8fc089811b004e 0x14ac00b408b9236 0x24e469892116f6)) (q (w 0xecc25584cf058a 0xfc5ef80650656 0x2dec4138016817b 0xecc25580bd142e) (w 0x1943878bdf00ca 0x13342538826817b 0x8b2061c3b30956 0x17a420a808b016a))) (q (q (w 0x1945ef80bd0aea 0x5c2045c4bb0956 0x86c09540bd98f2 0x22c4ff8230819b) (w 0x3762c9869e81a3 0x3742cf829b09ed 0xd1c33180e9175a 0xd8425d84ab190e)) (q (w 0x22c00085cd0a32 0x22dc1b082bf124e 0xa0c39e8b4281c3 0x27fc07040fb84ee) (w 0x249c15f836101f6 0x38604584bb116e 0x2edc07dc221002d 0x46401080fa81fb)))) (q (q (q (w 0x17bc4ff80d101fa 0x31f2010c08b0976 0x38400680210072 0x8625d835f0956) (w 0xa0c08a8bf30235 0x32941af80210b9a 0x8604584bb0002 0x3ee01082c10011)) (q (w 0x1c5c31a8c7902a9 0x3f60ce88d911f2 0xfc255802b17ca 0x1ec07e82128277) (w 0xfc255802b0276 0x1534461870280f7 0x27fc07d807b002e 0xecc00089ef09f2))) (q (q (w 0x384068808b0976 0x4ac01f8021054a 0x8601082c10956 0x142203dc1170379) (w 0x12ac387821300ce 0x42af84a68117 0x5a068c3d30792 0x142403a80710116)) (q (w 0x13341d9807b01a2 0x2d144fa841500ca 0x234c49084bb079e 0x12ac000802107a6) (w 0x12ec5dd82bf007e 0x19601083cf07a6 0x1942f28c2309c5 0xfd203dc4ab0582))))))) (q (q (q (q (q (q (w 0x12e403d8417001e 0x1ee25582c10976 0x1c402c8b7b002d 0xb04197807b0196) (w 0x841e783c907a6 0x1cda02cc2c10e1e 0x46c01a870f099e 0x425585cd082a)) (q (w 0x16465280650042 0x171c5da40658976 0x8402c8ca500ca 0x8625d84ab019a) (w 0x1eea02cc03f1185 0x3dc16140658956 0x74c37f40718956 0x438787ed0716))) (q (q (w 0x84038407b807e 0x5c44582f080e3 0xfc00088d90e2e 0x228c12488ae8117) (w 0x74c40d40cd807e 0x67414a88131046 0x15b410b8bb31716 0x1c5c31a808b019a)) (q (w 0x28c26788d911f2 0x42558c6b0056 0xcc0ca408b807e 0x17c042808f0176) (w 0x5740ab84eb09d2 0x12e4006859b0b3a 0xfd405d8904810b 0x27d40428bb5082e)))) (q (q (q (w 0x9ec13884b907a6 0x12ac15e80f904f2 0x9f42f483610042 0x1c1a042c4bb00e2) (w 0x12e41ea839d02ba 0xd84010827904f6 0x12ec038827d0bd2 0x118400b40e1810a)) (q (w 0x341fa80c3000e 0x27fc2ba8063082e 0x3841e38a911496 0x9e415e85e9010a) (w 0x12ac038827d04f6 0x24a038c4bb0972 0x27fc2e385b90af2 0x27042f683b30956))) (q (q (w 0x12ec2f785750ade 0x67a042c03f00e2 0x72c1b680d51472 0x12ac10383ad040a) (w 0x234c49080750002 0x24e01f86110ce2 0x159c445853f094d 0x236438b80931092)) (q (w 0x14640d984eb002e 0xecc00088c9033a 0x17bc27c835f0bda 0xfc04284bb00e2) (w 0x211c25f877c8127 0x20fc1ef81d3154e 0x17b42d08001109e 0x28c04284bb00e2))))) (q (q (q (q (w 0x30e01f84ab0056 0x13e428c83170115 0x1642b3853f094e 0x13e41af80210766) (w 0x21425d80710bde 0x236438b80c30126 0x214010817d007e 0xf7c361408b8186)) (q (w 0x30c04584bf154e 0x168401084ab0056 0x28c25d80710bda 0x35c2b1408b807e) (w 0x87c3c18825107e 0x234c31c82f100b2 0x24e01f84f9002e 0x4bc1ef86a306f1))) (q (q (w 0x1e0c412883f01ae 0x24e4303895f0146 0xfc469863911f2 0x11c11c82188187) (w 0x4bc16b837d06f2 0x1e5c3c382ef145e 0x7ec05181730f02 0x113c4af89290126)) (q (w 0x159c0fb86070e42 0x30c11288d90e2e 0x1c42f784f900b2 0x417883b30976) (w 0x214255808b0112 0x4fa010c03f0042 0x12ec03885ed0b76 0x7fc0b340218042)))) (q (q (q (w 0x1d7463c84c7025e 0x3940bb89670eea 0x11e25580890002 0x42e78c230c91) (w 0x18a038c0210956 0x9ec13c815d073a 0x7540a88846810b 0x4427875f03b2)) (q (w 0x22e25580890976 0x3241b18bf30229 0x5dc391409397ea 0x2a404580930187) (w 0x27fc5ed8703010a 0x8425d84b900e2 0x12242a24071801a 0x1a5c39687390472))) (q (q (w 0x4bc46c858d159e 0x1d743b085a305de 0x1d7c3b787550eea 0x21601f83df0ee6) (w 0x12ac04480a902ee 0xeba045c0010042 0x248425f8bdb04be 0x21342d188d3154e)) (q (w 0xecc034808b109e 0x28c054808507be 0x401084ab0112 0x1c603889ff007e) (w 0x3944e1817118e1 0xfd405d81ac810b 0x33c0318281082e 0x12945424063865a)))))) (q (q (q (q (q (w 0x38c56f408b8992 0x59c11183af075a 0x24e431c89210d7e 0x1f1c42188f911a6) (w 0x1a40548177025e 0xa8a049c03f0112 0xc2a067c1130ffa 0x3a402580390d32)) (q (w 0x12e406580cf01da 0xdf4119832b0976 0x4bc0b9875105de 0x1d64049875f0eca) (w 0x41d9807107ee 0x12e40c1803f0956 0x42c0388bdf065a 0x1efc40b894a8073))) (q (q (w 0x4bc0b3822301ca 0x39456981228127 0x24c405882d0f86 0xccc19d8177107e) (w 0x22403483af075a 0x18e447c89390956 0xfc46986bf1242 0xe403883f70766)) (q (w 0x1d6c023875e80e3 0x18d431c80710eca 0x236447c88d30d2e 0xe601f80210072) (w 0x1db404685f70815 0x854476831b0396 0xab405e819d03fe 0x1d943ba84ab0056)))) (q (q (q (w 0x18d446c86970eb6 0x234c35f892111f2 0x403a801700ce 0x7640514047807e) (w 0xac25d81d300e3 0x1d7a049c03f0956 0x1dcc01c83b3008e 0x10f421140478042)) (q (w 0x11d405ec1291296 0xeb409183330676 0x24e44908047075e 0x1dcc1d988f911a6) (w 0x1d943aa87690042 0x12ac015875b01ca 0x137c4aa4047807e 0x31c4b58adb0ae6))) (q (q (w 0x1c3c0f184bb0972 0xeb2063c03913fe 0xfdc49083af15be 0x1efc40b89ff11a6) (w 0xecc06f80e501c6 0x2940b340e1807e 0x30a431c894b0b1a 0x22c46983f70146)) (q (w 0x208c40c897b13fe 0xecc47b87bf102e 0xcec19980e1079a 0xfc1b783750056) (w 0x62c0c382968117 0xfdc4ff40a58312 0x252c012889881ef 0x48c094847301ee))))) (q (q (q (q (w 0x29401f833b0666 0x24841d680e10116 0xfc1d9802b11a6 0x59c1d68475084e) (w 0x234c49c86391242 0x31c00b80e111f2 0xac010804700d2 0xfc00083b30956)) (q (w 0x5c0e5873a804b 0x44c789550a72 0xdb430886710072 0x1a455e803f004a) (w 0x9601f83b3008e 0x59c448897b0179 0xccc19d837506de 0xeb40428ba30ab6))) (q (q (w 0x18e449089c7075e 0x23e44698a2d1272 0xac1d9802503f2 0x11c03480210956) (w 0x1ea012c0a9007e 0x12ec25c84ab00c6 0x11e24f89ff0146 0x287a031c1770ed9)) (q (w 0xf5439582e50536 0x3b40ca81e70722 0x1df426684ef0812 0x74c023898f00c6) (w 0x28c01280390002 0x11e0008335007e 0x6540ed8ab71405 0x32c06780ed01d2)))) (q (q (q (w 0x12ec25c83cd13fe 0xe42688257001a 0x2d5a042c0250956 0xfa407489fb175a) (w 0x1602045c0010d4a 0x4dc09c8637175a 0x340428bdf0116 0xe401084ab0002)) (q (w 0x11c0544025804a 0xe6255802b004a 0xe6c1b0856f07a9 0x12fc1d784a704be) (w 0xecc4698aa71242 0x12ac41e883f07be 0x213c010884d0b46 0x74c423803f0002))) (q (q (w 0x1d7c41f884f00d2 0x940518039107a 0x9601f80010956 0x9401cc0c30b31) (w 0x18bc5558222804b 0x72c04684c50dda 0x634037807301b2 0x1c7a023c03f0646)) (q (w 0xecc00084ab0efa 0x21601f802507a6 0x1df444e87e11145 0xecc02382170ad6) (w 0x23e449c88d90e2e 0x234c04286bf0c72 0xfc000802507a6 0x22840ec889c808f)))))))) (q (q (q (q (q (w 0x12ec1d980010fc2 0x22e01f802507a6 0x11a05ecc151145 0x2f4023c4a70a7e) (w 0x12ac27c84e30116 0x15fc01283d30042 0x11e2bf80468187 0xce44f081ff09c9)) (q (w 0x228c44d88f900b2 0x12ac04580470e3e 0x30c01283d30766 0x14742714047807e) (w 0x8425580470187 0x11e01283d3079e 0xf4c1e780210a39 0x1df443b40c7804a))) (q (q (w 0x138c43a84fb145e 0x21f443f8879018e 0xecc00084ab008e 0x11e01283d30042) (w 0x226a067c0d10049 0x1102068c0bd177e 0x162070c03f06e6 0x38405e80d103fe)) (q (w 0xecc25580850556 0x271c47c89e10042 0x28c06780cd145a 0xfc000802507a6) (w 0x12ac0e580c3017b 0x941e783d30042 0x8425580c281a3 0x30e01283d3079e)))) (q (q (q (w 0x15ac02c85211829 0x21405e80d9042e 0x33c06680d10186 0x11c05188d90e2e) (w 0xf4c01083b30002 0x12ac015803f004a 0xe0c0678866808f 0x217c4348607139e)) (q (w 0xf4c00084ab10de 0x2a9a02cc047004a 0x21601f83df0b46 0x2f609782ef05a9) (w 0x20c426885531035 0x8cc4238877017a 0x2ed404280a3155a 0x12ac43b88a71152))) (q (q (w 0x16402380250042 0x184431d88f90c6a 0x28a061c03f0002 0x22c44f88a1010a) (w 0x12ac3f08bdb09c6 0x941e980210766 0x30c0008059008e 0xa3a045c03f019e)) (q (w 0x22c43c80c709c6 0x8425588f913c2 0x164023802507a6 0xa3c42f4047807e) (w 0x2c3c1c3868280b3 0x1cc31886af06f6 0x24841d583af0082 0x20fa020c03f11a6))))) (q (q (q (w 0x313c2b585fb061e 0x10420d8a1504ca 0x2a9c2c581c507c6 0x16426480a30b46) (w 0x1cb439c89e11322 0x21e446c88f90e2e 0x21f442987cf10fe 0x2ed41fb84bf10be)) (q (w 0x8401283d3008e 0x147c00084ab0766 0xdd423e4041807e 0x4a41114059825a) (w 0x4840fa805c80e7 0x11ec2ff838f0ad6 0x1a9c31f848b0a92 0xeb403786310006))) (q (q (w 0x1f5c44780731296 0x1afc05184c9113a 0x1ce449c86391242 0x23e446980850e2e) (w 0xce418e84bf11b2 0xe01f833b0666 0x252c318855108ed 0x18e435f807300b2)) (w 0xf7c47c88d31272 0x1f9c44f84c90146 0xccc19d8003112e 0xe01f831d0672))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072801),(1,337599989592372822650122399294460017565712),(4,1474695),(6,1990812),(7,1474707),(8,886440030163260555902432714842),(10,614088988508747883508341940279),(11,1425454),(12,5030639291597696085481913452978310),(13,76171477315288864562929862),(15,133606435250363),(16,16711950545),(18,15101206672),(21,1753174),(23,1089998115698114606),(28,1245328),(29,15033811097),(30,102814740168801),(31,129),(32,129207717470298),(35,15168446673),(36,127005874454574),(37,8117414171427267051666),(39,465521976776258930930501771351),(40,4612231017211802509372),(41,1745010702),(42,576519582283071558),(44,190221619183627),(49,128652524994625),(50,15503990964),(53,1278049),(54,1121529913046384852),(56,68010046909775366771794011),(57,12766687287315840819219),(61,123707138662487),(62,1121523865061081240),(64,8301958157414907936913),(66,4612231017210795745367),(68,14362820694),(70,576520133112717354),(72,563013732679901244),(73,8301976154218479575131),(74,1008903083084841096),(79,109412398879118454434881627),(80,132505983983792),(81,1982578),(82,247723820377620494),(84,1179738),(85,1058472919313989746),(86,990895282651816076),(90,12081029262),(94,11585118278275161350194),(95,64987511238522682488291475),(96,1094498968627798197),(98,463901001410535438),(102,9298240005710761820247),(106,623994928667409458959724453935),(108,11812552719),(109,1121530462130905259),(110,74055672618481581798391991),(115,118477903405421912725274630),(121,123155503390744),(122,15033630744),(131,68010083947400695183999121),(134,896373164769245056595105497114),(135,9187564043226247004313),(143,2535600816706752579986630627459106),(146,8929070911222122463402),(147,14351864159359312551942),(149,16309207220),(152,8966081500107618345143),(153,12215091254),(154,27202970889757340920266758),(158,76170444040882567483965588),(163,73753441109525380510212277),(164,8486524694388450672815),(165,432),(166,12483043386),(173,1414228700761120794),(180,138548666662977),(183,1080966727188471920),(191,9298280541963685781680),(199,91819019944070),(200,103372307846721725492936726),(201,124258908258418),(203,9335146978823103660189),(204,99515601338502),(208,97863179329587),(209,76171477315281164491440278),(215,1932160244524965910),(221,9298240005718076555306),(223,1058442681200550027),(224,75264635128894884081246356),(230,73450582433781526690152601),(231,104584701487576381735501911),(232,15827698274045075341326),(233,4722929496052166516823),(235,131953878499355),(236,73450545549268138234568795),(237,1022419930287661190),(238,132505983885488),(239,166029477404710),(244,102266259726474),(245,128654538793098),(246,1504264404861640721),(248,13208413754460270772311),(254,1121523313090437255),(256,12766227891567956033595),(262,846779546028187787),(263,1761394),(269,1121529912375025817),(270,1085496716571312273),(275,481935193746563098),(276,12349530292),(282,32989308600346),(285,157241839927318),(288,15772057738),(289,11289668611578937106450),(290,9298240006262598221958),(291,1121529914053157080),(293,37783175028475312430604314),(301,8929066404873044705419),(302,837769598330101906),(307,4612231017210728636476),(309,37363873246775840956120998896548033385493688549410),(310,9298240006267967611082),(311,1612345298024849446),(319,8117382630286755537036),(322,69823841746828046554751146),(324,139102986379445),(332,1121514516997619865),(343,1396214296614469687),(344,8929061901823173140615),(354,9187564043226314358984),(357,13873068553795116367962),(358,824242854582894678),(359,9298244509318174605513),(360,4722884453457749278807),(364,134702456807590),(365,9298280541962477576307),(366,6899906541816393212043),(372,136351656902713),(373,968358042658750528),(374,1835164),(376,16107372656),(377,1278104),(378,8965694149300729634845),(381,1139543212648317149),(383,111829881506892948957519927),(385,4612231007314721300560),(388,235846989168654),(390,309521584070553912365539541018),(394,1612416770911297606),(396,1085494517279613073),(403,138553498501185),(411,13208337187768711700553),(415,1245281),(417,11693407051768969978620065752717767249644155453446),(428,581901642305997168734142685359),(434,136349643374657),(435,6789090952341408055430),(444,12765664862997775466522),(446,576493741612089370),(449,13356005721448725102683),(453,1474650),(454,2211030263823540322784191168659484),(458,129207784546474),(459,16912449561),(465,4564057200401929059070350218862728),(466,102816619511958),(476,15032909871),(479,1008927275427774604),(485,27203930336646697224339496),(488,58830449360938),(494,1121529912375042229),(508,842269349062525062),(509,1094477526070321287),(510,138550948364315),(514,12765664863547799822362),(516,102816619372694),(518,1135043461982658740),(521,9298212957725321977899),(532,8707921672963255632080),(533,14564352151),(535,517946396431958042),(536,1058470170803527819),(537,111834013960417611940257874),(549,1474727),(551,203425893236837),(554,16912711804),(557,16644243576),(562,1103514962096447634),(563,1504317184104259671),(566,413),(576,1085463728604979342),(577,1121529911972421813),(585,12214992950),(587,102816619479190),(589,8929061901823173116039),(590,1761436),(593,6752323568832181616776),(602,9150666051476381925551),(609,194620672491619),(610,194621209395299),(611,11806479192865622130736),(613,15705358563),(614,16242229475),(615,16242262243),(616,1094498968627798199),(627,824258249356419210),(638,126453501706305),(639,596758131813980357348623253679),(640,98967791911054),(646,100617461899411),(648,1013428677374443677),(650,1094503917570973871),(657,63145347830456800377835441619514777626),(662,157233317101590),(667,563013732679901276),(673,153825742750172195952898288657786420150278),(679,108207346902780901425987648),(684,8966135550998654394514),(685,199027308847139),(689,1288079525166833686),(710,576524531696025650),(712,1121515066753458342),(723,114856808354456190638047291),(725,757657087291571744494617780242),(726,70730425165314363635752986),(730,1540297598853333017),(731,1139543212648317108),(734,563012083009585200),(753,238047421874214),(757,32438948806682),(761,94012204007450),(770,134706416558269),(771,416),(776,3539072),(777,563016481593196636),(778,12618392664777339625542),(780,563009333223759931),(781,544997684231733304),(783,428),(784,133603280773274),(785,30790016974870),(786,63779392733266),(787,14351864145614343323654),(788,517963990832963606),(789,14499438098204019736582),(790,14315123789751604543522),(791,14942159955973048975366),(792,15089733908562725388294),(794,3449143),(796,3514655),(797,3547451),(798,103916131229862),(800,166029410197518),(801,8523413693229625106566),(804,1099011914909532372),(805,139103053611165),(806,3350817),(807,623996742166607659126263726214),(808,166037463359530),(809,14794739135668052885538),(810,3187043),(812,1040428282691068039),(813,16107044961),(815,1044962122311057582),(818,124807254859933),(819,16644833400),(820,282270278373146871828672757766),(821,1558366973212573755),(822,69822365957758154433585297),(823,517964540790104090),(824,3547439),(825,102816485187731),(832,66800826086393288456257672),(833,576529479565672540),(834,3547447),(835,13208332681419566800943),(838,420),(839,133604757184693),(840,14020088512500852293692),(841,136905506840755),(842,747778653221185014048957448206),(844,7969817698090674757768),(845,1008909683174793355),(846,3547457),(848,1121523862846480534),(850,1094477526070411414),(851,15052993570294320398402),(853,4237577169922119083631047376055497164277121058),(854,851283145722814621),(856,3285347),(858,75264635322574957228515506),(859,129207784259722),(860,8929061901822569136274),(861,1835160),(863,3514715),(865,10201284673),(868,7674638264415126954119),(869,3514711),(873,1035927976699158551),(874,108207716328554185647472710),(875,576511335945879578),(876,20771641885506027784754795814830170146),(878,9150548933144977547322),(882,8965964399369407144070),(883,3285353),(884,7627097172625338603273428251639856),(888,35738154893360),(889,16912449633),(890,96768768565387),(891,1013430876397731993),(892,12618536779965415292950),(897,16107307120),(900,481918149437308975),(901,136905506963637),(902,1080993114930593931),(903,1925300),(904,4722884429816101527578),(905,12618608837559453409302),(906,1540294300318351379),(908,13651153631026661179442),(910,8523350641186648252554),(912,3416435),(914,183623811121175),(917,1090000867430719627),(920,3449209),(921,136355885326525),(925,1360219038525284394),(926,101167352135815),(927,1058448728581857422),(928,12618608874393092939858),(929,9298276039463033012434),(930,101717107744858),(931,1474731),(932,1040455772025577647),(933,136355549880537),(935,1094498968627724434),(939,16912449553),(940,16912613500),(957,684627416971264024),(973,4722776358269995270214),(974,56630755123222),(981,127008761364660),(990,8634112177563386011744),(992,819735405792378934),(994,1035876298645831702),(996,80273610948672),(998,128653061865537),(1000,80273610948698),(1002,1008886590141939808),(1012,126455515504777),(1014,16912908412),(1016,1121529913046376658),(1018,8634040080387332194393),(1019,12618090917005437362198),(1023,6457018031068129837153),(1024,1094503917571096746),(1027,1135039055814598703),(1028,2535600816102142132265419658395682),(1032,15436218470),(1072,9298240006267967332527),(1078,134156727894237),(1088,8486466127797655748697),(1091,1094475326912929942),(1115,1121523865665069209),(1118,1474739),(1119,1044962120432017583),(1122,963886328935800966),(1124,102816686727334),(1125,1094503917638443206),(1126,119311441690777),(1129,3506304),(1132,3383424),(1135,72544183090809514660061227),(1136,1414224295265525786),(1137,576527280542253112),(1138,3481959),(1139,4722884455657577693222),(1140,73752592536779443454320793),(1141,3547423),(1142,1058448728514674830),(1143,828762948495417479),(1144,1094478076094898346),(1148,3440768),(1152,1044962120431952007),(1155,12766281934768450797660),(1156,80273610948705),(1157,1062978716488294539),(1158,2170465435547780508135207559380998),(1160,2028478672963555933725056765018140),(1161,203417369329699),(1162,9150422813657874776121),(1163,8117414171426931507346),(1164,824258249557745814),(1166,138554169589835),(1167,3481935),(1168,3514703),(1171,1121530462734835865),(1172,3416379),(1173,129207784521771),(1174,424),(1175,1843286),(1177,1040432131049119914),(1178,3481903),(1180,3449175),(1183,1474657),(1184,1040432131183337622),(1185,3416445),(1186,1121530462063755417),(1187,1117015865104793657),(1188,14315123807345938333762),(1189,247615514018863101733507317766),(1191,972877035583225992),(1193,1058448728581857446),(1194,1062978718233223343),(1196,13355960682153648021546),(1199,3416411),(1203,9150404794861318774800),(1205,102816485294234),(1207,1558304301049856059),(1208,9298280542513307295960),(1213,2028466291749516060052333485178886),(1214,13208413754460270542886),(1215,13355924648406880313355),(1217,16913195132),(1218,123155772080155),(1223,138554573168849),(1224,3449203),(1225,9187564043226314383574),(1226,32040297801453765893636102),(1230,102816753819802),(1234,183623811121199),(1236,1053908840372183095),(1242,129758144512204),(1243,1693423836756484184),(1245,129207784136843),(1247,1558296054712647739),(1251,3481963),(1253,139104060407989),(1254,11585073225236054728730),(1255,3416427),(1257,132506722107501),(1258,1612416766616289350),(1259,1080959577744744497),(1260,126454038577217),(1264,3449191),(1267,9150670557827942711496),(1270,1062942976655319104),(1271,9298280542513307254996),(1272,113643749955257344492765209),(1276,8633918497494601515146),(1280,1094477526070509718),(1281,1094477526070542490),(1283,119311374540934),(1285,133605831188693),(1289,12618090910408166268950),(1290,563016481593032760),(1296,1099011915513651410),(1298,15705309290),(1300,794714),(1301,123709622419609),(1302,3473536),(1303,563012083009781840),(1304,132505110650929),(1306,76171514204273961841959128),(1310,12765709902292852490266),(1314,13208413754460270772294),(1315,12618090910408166268998),(1319,70373710807054),(1324,1753185),(1325,576509136654090295),(1329,157231907782663),(1332,1121529913046130869),(1335,2007219),(1336,1396163716999209010),(1339,1035929081647349934),(1340,123709823778905),(1343,963882484068057287),(1344,8458366497383761163934009743867930),(1345,1278042),(1346,8966176093294126874824),(1347,1044962122311319752),(1349,9150666051479267770566),(1350,1414180314800414762),(1355,1558296054712582203),(1357,1139543212648267957),(1360,1540287703315832914),(1363,576524531696156754),(1366,133605831123122),(1369,13208918158718316372055),(1373,123617277192009961460531234),(1376,2028456387322249135360833805762570),(1377,1558314196654506013),(1378,1558314197728321565),(1379,1072109273214080733941170888747),(1380,12483518599),(1384,1135039063265132748),(1388,12214607926),(1391,2028466291749552949036331521163270),(1392,247615514129584100224161562642),(1396,123709890822301),(1397,62128917282904),(1398,7627077366491404415415201427030088),(1402,842273747780214938),(1403,12215287862),(1409,127008760782983),(1410,76171477315286115515269330),(1413,1094504467595583690),(1416,133605831155925),(1419,127008761258150),(1420,2028448957264014187361744988528646),(1423,9298276039463032750258),(1429,119311374639250),(1432,8633913992245169733770),(1435,76171292834334579537576138),(1438,103366643761299),(1443,96218677100583),(1444,98416425255046),(1445,8966135548799832473746),(1446,1040432681274695830),(1448,8523413684433464967302),(1449,8670987639222433071242),(1450,1040450824424702118),(1451,1099011913835569335),(1459,8264983604474263158880),(1461,1504258906229702670),(1463,1540279456911474743),(1464,1835152),(1466,1135039063265132714),(1467,1053944579198673062),(1469,12081037487),(1470,846779546095444138),(1472,1474624),(1474,824256600088977543),(1475,9298276039463032791218),(1477,1040455773099180166),(1479,126458199072832),(1481,102816753819818),(1484,121510397894802),(1486,1085495068646342832),(1489,1504261105521393678),(1490,183631797108750),(1493,247615514129579596624601300998),(1494,123709286932626),(1495,1058470169796796554),(1498,123709286916241),(1503,1612345848116207654),(1504,7969898747490334834833),(1505,9298244509318174744777),(1509,1558304301117038618),(1513,963886882651439303),(1515,139104060145757),(1516,9150548930945954291766),(1517,136355549880529),(1525,846779546430816403),(1527,1103511113872875695),(1530,7969822201690302128264),(1531,9187397382547679944840),(1532,9150634525729301405844),(1534,224308023345251),(1536,1135033558256771143),(1542,9298276032309361516649),(1544,1062978719843827886),(1560,1058449279075877039),(1561,1932092074401251350),(1562,102816619511962),(1563,1094477526137757831),(1565,842274297670328455),(1567,101167351849095),(1572,1040432681274720431),(1573,563016481593065532),(1576,11437499272096421175318),(1578,136904432885943),(1581,12080840728),(1582,828762948898177171),(1588,96768767647783),(1589,117659959230487),(1590,15033860192),(1593,28455182449),(1594,183623408468015),(1595,1504258906229653551),(1596,1396163716999208998),(1599,138554573168781),(1603,1040432681274515591),(1604,134702725259445),(1605,6863017558368784269427),(1613,1058470169058599051),(1614,824255500577259655),(1620,72846451650961772264423600),(1623,11585037196439035527179),(1627,1013430876934668433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087246 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc16b82ef1099 0x212202ec021106e 0x2914417408b8a9e 0xbbc04540c39066) (w 0x11c25f802507a6 0x28c26480c3151a 0x278431d805d010a 0x255425f88f90c22)) (q (w 0x5c4c785390396 0xc1d5836d134a 0x11c5da83f70082 0x84012807f07a6) (w 0xe01f80010766 0x6cc074870d0489 0x941e984330562 0x11c26480a30002))) (q (q (w 0x5c57089a480bb 0xbfc1bc882300ba 0xfdc25f883907fa 0x22641d98025176a) (w 0x28c1ef80010fd6 0xeb202ec0470992 0x22e03a89a515c2 0x3945b785d70529)) (q (w 0xa1427a8823033a 0x1741ac81e317b6 0x16d42c787970466 0x132405183df154e) (w 0x22d44c88635097e 0x22643f5808b002e 0x18e435f80730006 0x234c49088f91272)))) (q (q (q (w 0xfdc02084ab0042 0x941e98047176a 0x10601f80010766 0x30344508c0109c1) (w 0x12fc00188af0082 0x234c49088f913c2 0x8401283d3008e 0x12ac015803f0002)) (q (w 0x6dc33286e48007 0x4c40068bdb09ea 0xf3c1e980210956 0x11c26584cf004a) (w 0x4c221894a8083 0xcc41a383ab14b6 0x147427a405d807e 0x26a463c819d00ba))) (q (q (w 0x18e449086bf00e6 0x1f6c44886351272 0x206c47c88d3114e 0x2ed41fb83cf0126) (w 0xecc010802507a6 0x11c00184cb0956 0xd1a02ec03f125e 0x147400b88bf170a)) (q (w 0x8cc3e680730116 0x247c49c86390d7e 0x31cc47c88d306fa 0x211c41882ef025e) (w 0xfc1fb87db1122 0x12ec02e804103b2 0x941e98bb5079e 0x133c25583b30042))))) (q (q (q (q (w 0x24bc02380030996 0x51417b81848083 0x9ac048853713e2 0xf2c35385af0c9a) (w 0x149c29481ef06e2 0x1ce44e385070a0a 0x15042de87170e5a 0x21dc46c8a2d145e)) (q (w 0x21f443988530f9e 0x12fc03f84af0082 0x940238bb507ee 0x24bc00183b30042) (w 0x151c58c4021807e 0xcec29383ad00e6 0x248435f89c70666 0x1541b989390c72))) (q (q (w 0x228c47c88d3145a 0x21e442b87df1126 0xfdc25f892f0042 0x941e98047176a) (w 0x8601f80030766 0x1cc293806f0a85 0x271c199833b1746 0x24e431c89210d7e)) (q (w 0x23e44698a2d00aa 0x21fc45788a9123a 0x21bc44c87eb10ba 0xfdc25f80030042) (w 0x941e98047176a 0xfc00084ab0766 0x2c142e08a208007 0x96264870a8043)))) (q (q (q (w 0x28a020c24d0145 0x94c051404784a2 0x1762dd80a280ab 0x28a03fc59d0145) (w 0x15fc267408b8992 0x30e01f85de8127 0x1772063c03f0bb5 0xfac05140cf807e)) (q (w 0x3861f780a281a3 0x28a07bc3f10145 0xfc2b540f98b2a 0x3f601f85fe81f7) (w 0x28a085c03f0bf5 0x16e4051411784ae 0x4862bf872a8237 0x27ba091c57f0999))) (q (q (w 0x1d0c05141318afe 0x4fe50080a28277 0x28a0a2c03f14b5 0x232c0514151960a) (w 0x59601f879a82ab 0x2bb20b5c03f11c5 0x282c0514171807e 0x60655680a282fb)) (q (w 0x28a0c1c57f1469 0x192405141859616 0x6561ee80a28313 0x28a0cdc03f05a1) (w 0x15fc35c419f9622 0x6ae59b80a2834b 0x25c20d6c57f04b5 0x15fc30241b98afe)))))) (q (q (q (q (q (w 0x71601f88e6837b 0x28a0e3cb870145 0x2a1405141d5963e 0x78e61b80a283b3) (w 0x1a0a0f7c8f10145 0x2d5c05141f3807e 0x7de24180a283eb 0xdf20fccb4b0145)) (q (w 0xfc52741ff807e 0x86601f85228423 0x28a110ca690145 0x2a0405142238e9e) (w 0x20040514225807e 0x68e0d180a2845b 0x28a11cc03f136d 0xfc38841cd839a))) (q (q (w 0x91632780a2847f 0x28a124c6e50145 0xfc36b424d8c42 0x28c01f82f484a3) (w 0x95634980a284a7 0x28a12bca030145 0x15fc092412b8256 0x1b603680a2824b)) (q (w 0x28a060c0c10145 0xfc0e942598a2a 0x51e0a380a283a7 0x28a046c03f0119) (w 0x21b4051425b8d1e 0x98635280a284bf 0x28a132c03f0b19 0x1fc4051426b87f6)))) (q (q (q (w 0xa1638580a284f7 0x13a06ac57f01a9 0x65c051404f807e 0xa2e2ac80a2832f) (w 0x113a146c03f0b59 0x15fc24d428f8afe 0xfe01f8342852f 0x28a14dc57f08c9)) (q (w 0x15fc01742a789a2 0x91e12380a2805f 0x28a10dc21b0145 0x3405142a9910e) (w 0x6600c80a2801b 0x28a00dc01b0145 0x374051401f803e 0x8601080a281bb))) (q (q (w 0x1d7a012c0250145 0x5040ac40a392ce 0x32bc26140ad815a 0x49e32a8627024e) (w 0x1bec316854b02e1 0x49e177810b024e 0x130c0b882f900a1 0x19dc35886e70ca6)) (q (w 0x189426d81270486 0x205c20f83510e32 0x264439c880f0f7e 0x7240a5863b0d1a) (w 0x168c236872d018e 0x38c21d8a150566 0x1854015405181be 0x244455d8c4a824f))))) (q (q (q (q (w 0x284c21183db0d4e 0x2034093835100a2 0x1164515802b0702 0x50c40787bf102e) (w 0x187c36584af0266 0x11b439680c70392 0x14621d8a150b46 0x168c348838d0215)) (q (w 0x285402882e8824f 0x204a028c43b0ba2 0x31ac30f86cb1426 0x208422b846b0056) (w 0x2032028c43b00a2 0x208a0a0c77f02e6 0x2852028c0510002 0x2b6440a4171854a))) (q (q (w 0x1bda155c0010393 0x53c65b42b18006 0x23c37b414f8196 0x23e01b8ae900c2) (w 0x184515814f0225 0x53e235821a8227 0x34c5c985631015 0x2ba401b8bc117ea)) (q (w 0x3242498003097a 0x204c30f86390266 0x2ec5d642b38392 0xad4028825a856b) (w 0x118c083806102ba 0xacc028c4b71456 0x52c33882030396 0x1fbc03a8af70192)))) (q (q (q (w 0x85c24981c90266 0x124c02881c8820f 0x1a02028c1330192 0x202c4ce8b930416) (w 0x2fdc5fa88210db2 0x2ba424c834b006e 0x207402884bd08fe 0x2034083822b15ee)) (q (w 0x208c40787bf102e 0x72400181330556 0x92c03f41078926 0x202c05b82ef025e) (w 0x17c1d180270f82 0x27404d827104fa 0x2ba401b8bc117ea 0x14440684bd08fe))) (q (q (w 0x4cc15588230192 0x124c0e488130006 0x1fa028caf7020e 0x1440a0409d8466) (w 0x41e1ef826480a3 0x2d52099c0ef0fa9 0x168404e414186b6 0x7261aa8336813b)) (q (w 0x1b2404c805f031d 0xa420c7c22b0902 0x10bc18881cb168e 0x24a43468635139a) (w 0x11da105c23d0c0e 0x10ec314424b95be 0xaae1dc804884cb 0x506289814100f9))))))) (q (q (q (q (q (q (w 0xace15e8c550f55 0xb6a15ccc330c3d 0x4c2161c2c51326 0x31a098c32b0a26) (w 0x109c01542c58876 0xf5c0698331086a 0xb46255803a858f 0xb9c18882af05c1)) (q (w 0xaf461d88c8855f 0x21540bd883a85a7 0x21440b2885285ab 0xc7c18e82d50956) (w 0x67c0c441658642 0xdfc00f8b52833f 0x88c5378189065a 0x2ac0da808b041e))) (q (q (w 0x88a16ac005000e 0x95400c42d794de 0x6604581f90446 0x940c08ca90035) (w 0x1adc387820900aa 0x412c80190016 0x22c5a8820f0006 0x6616a80ab02aa)) (q (w 0x2d4c35b85331821 0x112a00dc20f054e 0x83c00d800b0516 0x2ac00c81b30116) (w 0x62400582d68033 0x8b4197834106fe 0x6e00c808b072a 0x6c0c0825504f5)))) (q (q (q (w 0x34453f40258116 0xcac00c8395045a 0xd1a055c08b0036 0xcac00c8009041e) (w 0x9405580210036 0x12ac095401b8002 0x662010c08b050a 0x2f4c0ea834501ee)) (q (w 0xca401081510e3a 0x400c808b136a 0x9600d818500b6 0x22c012832d1369) (w 0x7c1098b52804b 0x1458180310ae2 0x64107834703b2 0x419681ab0656))) (q (q (w 0x22c00d80250a66 0x5441078bd2803f 0x7c00080190042 0xa9c00581e88043) (w 0x824537865f0446 0xd040d58b9d0312 0x22c1948b1706ba 0x9429980010032)) (q (w 0x66010801f0036 0x13c408a851305d1 0xae463c8331054a 0x1440a580e50d0a) (w 0x1b40d1401b95d2 0x2e2c0ce800d0036 0x3e405b80070162 0x12dc0be83d707e6))))) (q (q (q (q (w 0x6e12f820f0056 0x97c0c9827700c9 0x1340a9401b8036 0xc045f5401f80ae) (w 0x96332824c8043 0xc22018c20f0959 0x1dea026c61f00ea 0x914111829902e6)) (q (w 0x4e409b81db0f92 0x65c1808009022e 0x5bc419405783de 0x1b6361883e80b7) (w 0x31aa045c79d13b1 0x67a055c0d30542 0x8445e40b1841e 0x34617082e307f2))) (q (q (w 0x2207bc2fb1535 0x9bc3eb40f985a6 0x4aa09cc187031a 0x54610782490602) (w 0x6b208dc11b00fd 0x22820aacbaf1376 0x2194256800103a6 0x16da0b7c89b10ea)) (q (w 0x4bc2f940f781ee 0x6fc41786b7047a 0x1dac01d822b02aa 0x20640ba81790f1a) (w 0x55643a8123095e 0x11dc1ff848b1291 0xccc19d8627007e 0x1b4c03980590572)))) (q (q (q (w 0x12ac43283df0e82 0x1b2c35f81551106 0x223c3eb861f0c72 0x48c07b88a110ea) (w 0x594560415582ca 0x5d453c842082eb 0x1f5c23f84890916 0x18e43658073111e)) (q (w 0x5e630f86bf00b2 0xdb42188af50481 0x26fc23b811d105e 0x2b0c3d781790cde) (w 0x21941ef861f0d7e 0x228443a80030956 0x3de0aa812301ee 0x14fc07e82e702b1))) (q (q (w 0x3dc29a826d18fe 0x322a0aac5f10246 0x23c089415998ba 0x5d421d8144811f) (w 0x11fc244848b097a 0x5141ab86d48227 0xea45d584c50032 0x26fc23d8bcb0402)) (q (w 0x1bc31886ef0226 0x20cc0eb805314c6 0x39443c88930fbe 0x187c35f814b11d6) (w 0x44e0b2892d11ca 0x5e625e8bc115d1 0x18ba0bec1651219 0x594318418182ca)))))) (q (q (q (q (q (w 0x61e0b28626830b 0x1aaa0c4c1650c55 0x594404418d82ca 0x65e0b286688327) (w 0x47a01fc165007d 0x594093411f82ca 0x15e02b8256824f 0x2760b5809d0c45)) (q (w 0xf5c134819708f9 0x596311809d02d6 0x732060c20f0181 0x13fc2654197841e) (w 0x68e0db81a4833f 0x5dc5748cb70ee9 0x1e5c22c884f08aa 0xc9c1968329072e))) (q (q (w 0x92418087ec8357 0xaec3f641ad83c6 0x5cc0068797035a 0x161414941ad909e) (w 0x1c3a061c2ad0186 0x18e429680d30552 0x213c0b987970c3e 0x1d1a0e6c1ad07fa)) (q (w 0x12fc3cb853d09ce 0x300447284e102e6 0xdfc27c886f125a 0x6fc10e857d0956) (w 0xf4c0e680170456 0x228442787570eea 0x12ac600886e839b 0x15f40ce84f909ca)))) (q (q (q (w 0xf4c11588e516ee 0x6b43ab8775125a 0x21ba0eac1cd1142 0x22a443f84ab044e) (w 0xff40e681d5002e 0x4bc11341ad835a 0x736412883f108e 0xa8c0d282710255)) (q (w 0x1c0148027187e 0x2f43cb40298956 0x276430d84470dba 0xbc4044836500da) (w 0x25a0eac6071252 0xaec004408f811e 0x13ec3748796812f 0x1bc41b289d902e6))) (q (q (w 0x766236872d0e2e 0x85c10f8c9d002d 0x111c30d41d983b2 0x7644228783109a) (w 0x7b43af41d985e2 0x7620f1c8451092 0x12ac04482a5012e 0x275a0ecc0010052)) (q (w 0x1d410282170136 0x5c150819d0fd2 0x7a600188ef01da 0x5cc3cb80bd0f0d) (w 0x7a40ea891503db 0x24b449a80290956 0x8cc00086071252 0x8ea0eac1d90e7a))))) (q (q (q (q (w 0xa840e580d3042a 0x25f4097819d0bd6 0x2114424884d107e 0x8cc0ea8b8f104a) (w 0x18e447281d90e7a 0xa4255861f125a 0x68c069856283ab 0x73430f80190c72)) (q (w 0x2094024883f03b3 0x7542558089000e 0x2f4209801683d3 0x641198b310bd6) (w 0x1c00281a30546 0x24a409781b70052 0x8520f7c0010c0e 0x1e5c00b82ef11c2))) (q (q (w 0x7bc06980ed0a5a 0x181c31c892902e6 0x6dc01480010c3e 0x7a40ea81f9825e) (w 0x25e04b8c868403 0x75410081730f02 0x25c03641e983d2 0x12204bc1d503d2)) (q (w 0x12ac044800703b2 0xaec03241d583f2 0x20940b98781190e 0x1c2443b41d583aa) (w 0x68c15180190466 0x1c0b9878701da 0x21fc41f82ef036e 0x2a20d1c8290002)))) (q (q (q (w 0x68c00b81d98902 0x25c01481b703aa 0x7660d881d883ab 0x13920f4c7450541) (w 0x7a40ce82051462 0x1d40b9878701da 0x24d447281d9002e 0x20fc43a8339125a)) (q (w 0x13e45df84fc83b3 0x77a0f4c57d0136 0x6743f481e9042e 0x2f20efc1fb0006) (w 0xa8c0d680bd8466 0x77c2b180d3034a 0xa404b81d9000e 0x18e400184ab0112))) (q (q (w 0x24b447289350c3e 0x40ea86071252 0x48c1548b80834b 0x34c06b8b530f06) (w 0x73463a856306da 0x18e449081a5171e 0x76400281fb0c3e 0x224014809703aa)) (q (w 0xe20d2c0030956 0x12043a381d589ce 0x69400b81b1042a 0x25e04b8029000a) (w 0x1e843ae8035011d 0x1e04076816d02ee 0xc04b882502e6 0x1fa408c408f8052)))))))) (q (q (q (q (q (q (q (w 0x3b423582a111de 0x25e04782bf03fa 0x24d401c80750d29 0x6740148003125a) (w 0x5cc3c04119812e 0x76604b82f2834b 0x46600b87e90231 0x464151823303d9)) (q (w 0x43038929034a 0x10405a4119812e 0x77e0d882970546 0x4640d181ef0349) (w 0x25c01481df002e 0x12dc13a81568053 0x18f415e85910e7a 0x764004808f1592))) (q (q (w 0x19aa014c029005a 0x111435f84bd1756 0x1e7430f82b90876 0x12ac0018b8f108a) (w 0x35c41f88430f8e 0x23c0268048811f 0x20fc3c1812f01ae 0x22404b8029104a)) (q (w 0x27e2014c4ab0026 0x11da026c1170032 0x10fc56f81750916 0x1341ef86f90572) (w 0x35c296811d025a 0x1f1c0148013000a 0x1afc03981fb1086 0x18e4255883d0d96)))) (q (q (q (w 0x4427883f0c3e 0x8cc083404d8092 0x2134151813f0b46 0x1343c181fd01da) (w 0x4427883d107e 0x1360db80290956 0x163c3f381d31329 0x26442d1807300b2)) (q (w 0x41c31c86cb0d7e 0x23e1ef861f0d1a 0x25e01480ed0811 0x130c2c485ab0b1d) (w 0x6140c086ef0cf2 0x74c03980590ef2 0x1b2c31c83df02e6 0x1a344c8861f0d7e))) (q (q (w 0xa41648013050e 0x13404b816909b2 0x4e255802b0002 0x33c25f84f909e5) (w 0xa942d182330b16 0x3b4643887d0546 0x26440b9878703fa 0x21fc236868d0e5a)) (q (w 0x1340db80010026 0x51c21584bc8027 0x140431e82d900fe 0x4fc13581170006) (w 0x4c01484ab036e 0x3400c805703d6 0x4e01480050026 0x13601587f700d9))))) (q (q (q (q (w 0xa9c0b7861f0d96 0x276442240978996 0x3b430f86cb009a 0x2eb403f404d81a6) (w 0x1d1c4f382d90656 0xe2083c003045e 0x14c407c81070136 0x45c153800d00ae)) (q (w 0x9c0768097009a 0x1c0698023005a 0x7ec01484ab0006 0x178c0a540238026) (w 0x3402b819d0396 0xb60118029027e 0x194401184970051 0x48c00286b70396))) (q (q (w 0x4c016814b0ce2 0xb40f583a4805b 0x8c0fd8029000a 0x21bc04f88668047) (w 0x1fdc0698496805b 0xb2402d8011005a 0x5bc01180170362 0x271c472861f0d96)) (q (w 0x12ac26582a7125a 0xa407c80010026 0xe603c8480805b 0xe400281d50169) (w 0x9c24b404d8362 0x6c4014802d009a 0x9aa013c023002e 0x9c5d788ed0246)))) (q (q (q (w 0x4c01180170362 0x25fa002c0050052 0x1e43ff401386ee 0xb3415f81148047) (w 0x199c028808908be 0x9e625823f0cde 0x7fc30382330449 0xcfc06584af004e)) (q (w 0x2c379848500d6 0x1540074027829a 0xb6070811a8053 0x199c181820f0111) (w 0xef42578029005a 0x18d43928c508053 0x31cc3468051123e 0xcc41a482a50556))) (q (q (w 0x114c1f68439022a 0xa4337808901d6 0x12bc0a6802705de 0x1ac19f80cb0656) (w 0x1c3798485077a 0x199c181802a804f 0x3c12781c1017e 0x4dc0ab8411080e)) (q (w 0xcfc0658a29095e 0x4bc013400f80d6 0x28a4379800f029a 0xa42007c3bd05ce) (w 0x18d411e842f18d2 0xaac346822b00a2 0x4541a482a505a2 0x114c1f68439041e)))))) (q (q (q (q (q (w 0x12bc5b88a5901d6 0xcac514812f000e 0x9e035833f0196 0x264364805f1211) (w 0x2dc4011806b067e 0x11fc3094029895e 0x13623f866e805b 0x209202bc3390421)) (q (w 0x39a02dc83f025e 0x1dc0c7406b8312 0x5fc0dd40978332 0x11fc14889cb128e) (w 0x23429f828d021a 0x205443881cb110a 0x4740108984811b 0x19643ea8c6d011a))) (q (q (w 0x22141b983d10f7a 0x1d9c0e581e1033a 0x1a406c82130e7e 0x187c35f887100ce) (w 0x24b44e3814b0d0a 0x6d435680d080cf 0x13dc1b98ba4811b 0x2344a98093110a)) (q (w 0x52c563842e811b 0xec097823f0622 0xc443886bb1082 0x19b404640998956) (w 0x19c1e889210f7a 0x72c51283730c3e 0x1aec01d8b7d1862 0x2dc4176803110e2)))) (q (q (q (w 0xbb404c882b0d5a 0x12ac35d803b050e 0x2362738c6c80cf 0x59c1d8801d00d5) (w 0x256400981cb01b2 0x4bc3e988830f7a 0x56c4a0401386e6 0xf94009401d9266)) (q (w 0x232009ca2512de 0x271c00e8013037e 0x18e449086bf0c76 0x3fc30f814b125a) (w 0x2dc401886bb0076 0x4e438812f102a 0x3c400984091055 0x1aec20c8067102a))) (q (q (w 0xbbc0d540138956 0xdc46681ff0c96 0x45411982730096 0x246406484a3025e) (w 0x31b441582bb0a1a 0x3c44208b710812 0x12ac43886bb093a 0x2b422e864a803b)) (q (w 0x20c03b888d129e 0xbb410582ef010e 0x1aec01d8b711082 0x8fc17382c90026) (w 0x21c4097801d00a2 0x3142033c4ab0062 0x1a1403380d30622 0x74028814b047e))))) (q (q (q (q (w 0x4bc0188c6d1082 0x4ca033c4ab10e2 0x824019406b81d6 0x4444a78125085a) (w 0x32400e8079006a 0x20ac180820d00d6 0x31b45b882ed00ce 0xc435d80130076)) (q (w 0x843ea40138956 0xc04106801316ce 0x31b417680671056 0x4e25586bb0076) (w 0x1c127803d05c1 0x1e0098b3d0e8e 0x252004c0091211 0x233401980610412))) (q (q (w 0x4444a78125085a 0x324077803509ce 0x2dc401182ed1212 0xec00980310012) (w 0xec34d80070956 0xd44a740078956 0x27b4335400981de 0x76005801f0096)) (q (w 0x28f454b8bd71305 0x14421781cb13da 0x3ec29f801d09ce 0x11b430f87170d7e) (w 0x3241de817b025e 0x85c115893f0cb6 0x2dc41768a290062 0x4c255803b029a)))) (q (q (q (w 0x233408a401d800e 0x2b44c180610512 0x28a4003847f090a 0xbac17680c916e2) (w 0xcba00fc4ab0026 0x4545e0827d11d2 0x55c03080bb119a 0x2dc400380ad0096)) (q (w 0x12ac17582ed0192 0x3c013865a8043 0x47c32d400f829a 0xc34007832f03ba) (w 0xb0432586671306 0x4545e08909054a 0x98c00e8b710012 0x28a409782ed0192))) (q (q (w 0x14411e82eb0f8e 0xec0a6803109ce 0x8400f80070956 0x196a003c01302f6) (w 0x1c21d80a115d6 0x4c0bd801f0042 0x745bd4007803a 0x1e255803b000e)) (q (w 0xe6401b80cb065d 0xa404a8153077e 0x2c02f80770dea 0xbb45b8801d000e) (w 0x1e255803b0026 0x25144c182670ccd 0x24fc140830704f2 0x1c1768a2905ce))))))) (q (q (q (q (q (q (w 0x1aec25580310026 0x17403f40078956 0x9c403f400980aa 0x9fc040400b84fa) (w 0x124174400f80c2 0x5dc0514013856e 0x10c02283d0803b 0xaf464485ec803f)) (q (w 0x8e00384ac8043 0x92a010c43b0041 0x6441ef80730676 0x10fc081887d0fce) (w 0x13c36e4027888e 0xf7c4df85a305ce 0x1e543c387971896 0x12f423f8001004e))) (q (q (w 0x1b2c31c843b0006 0x1c84147861f0d7e 0x1c01586bb0c0e 0x16c337883e804f) (w 0xa6003802b08fe 0x8601380211701 0xb9417081bd01b5 0x474337806c8063)) (q (w 0x14431182330062 0xac0b980290042 0xc25e847f000e 0x40c013843b0d76) (w 0x4c40aa4021820a 0x1e3c1b687f715d2 0x11dc08e815f0eee 0xf7c2028ac303a6)))) (q (q (q (w 0x9c01087870f2e 0x11b436586bf0e72 0x1c01580010c3e 0x1aec00184bd08fe) (w 0x1c441840218876 0x441c8833004f 0x1c0ca812a8053 0xce11981a08063)) (q (w 0x1c015844708b5 0x22445318baa806b 0xe0c0978a97137e 0x241c25f80290226) (w 0x400c801b048e 0x273c00184bd08fe 0x18e436580730c0e 0x2ba201dc61f0d7e))) (q (q (w 0xc25e800d0282 0x1aec01080350062 0xcc15c403d8876 0x13e44228b8f09c2) (w 0xa540ce807d007a 0x52c346868513c2 0x41408181730c46 0x8401a803100a2)) (q (w 0xce003802b0876 0x26fc5d5841d14c5 0x7d201ac12f152e 0x76c3998261118a) (w 0x14153800d0492 0x1afc01a86dd0042 0x1e54221861f0c72 0xcc3c587790f0e))))) (q (q (q (q (w 0x1aec00184bd08fe 0xf6003802b0876 0x1e443bb8bc315d1 0x1fd425f8383158a) (w 0x12f401080190036 0x1e5c3c3843b0006 0x181c4e7861f0d7e 0x1aec0008033000e)) (q (w 0x5c5f785ce8087 0x8cc0d384cb00fe 0x125431182950276 0x1a14010800d05d2) (w 0x1afc01a86dd0296 0x1e1c221861f0c72 0x12f423f878b0ef2 0xf5c5ec843b0006))) (q (q (w 0x10c44083390572 0xf4635802b0f2a 0x1aec0008033000e 0x1ddc1a58ae8807b) (w 0xac0108253006a 0xc25e847f000e 0x1e1c3bc878b0876 0x187c35f86390f2e)) (q (w 0x10e35d80010066 0x1e3c25f83830f21 0x12f400c801b048e 0x1e5c3c3843b0006) (w 0x181c4e78021007a 0x11635d80010066 0xae41eb81f70255 0x31ac022878d0672)))) (q (q (q (w 0xf402187810062 0x10ec010802b0066 0x284c43e4021800e 0x187c0d7809c8063) (w 0x1cb42d182ca8067 0xf6314846d10fe 0xe5c01e81011429 0x1c01580010042)) (q (w 0x1f1201ec45b0d76 0x11606b80438116 0x1c015803d0032 0xaa027c0210d76) (w 0x5440e64055800e 0xba4009800500bf 0xf4006845b056e 0x1aec02780550086))) (q (q (w 0x17c02440138042 0x3402a800502e6 0x17c019805080bf 0x116c01e80430026) (w 0x8435d804f00aa 0x62009c05501ae 0x1e1c3ce878d0c52 0xa7c119808e8067)) (q (w 0x1e54010819b02e2 0x4c3cb80070f0a 0x6145fe81c8807b 0x15c5b583751756) (w 0x1b2c4f08aa102c6 0x1e3430f868d1242 0x37c071803d0032 0x401980d318d6)))))) (q (q (q (q (q (w 0x1e2c01087870046 0x147c00387850ef2 0x30c21140338026 0xf639886351272) (w 0x1e0c009800101e5 0x74c3c340438026 0xcc3c780070f0a 0x4c02187970026)) (q (w 0x1fc05e8780809f 0x274c3c8405583ea 0xc4427c80910216 0x1e0c010816b018e) (w 0x1ce439680030f2e 0x1e543c780f508da 0x17e01980130086 0x8cc3bf82e90c45))) (q (q (w 0x108c1eb807f00aa 0x1e5c02787830042 0x24a430f86cb0f0e 0x10c00387850c0e) (w 0x10e02f85a10026 0x57c0b181d108f9 0xdcc30f86bf0086 0x1e3c00387850f0e)) (q (w 0x1ad2009c0130066 0x8a402e82210082 0x1a82019c0070566 0x278406980ab062a) (w 0x84003868d0f3a 0x18a2021c013057a 0x1c015802101ae 0x12dc48b404f80da)))) (q (q (q (w 0x2403f85ed04ea 0xf5c0fb800b04b6 0x31ac34689390846 0x84032803300ba) (w 0x1aec00980070056 0x112009c04f0013 0x4c003802b0042 0x291c2448ade8027)) (q (w 0x1b2c35f81cf08fa 0x187c06f80e302be 0x1e2c01083df0c52 0x1e1c00387850ef2) (w 0x4c35d80010f2e 0x10c62d40098012 0x1e3419c879d18d6 0x1c3c280210012))) (q (q (w 0xabc09340098026 0x24e401e80308027 0x8a2010c9390df2 0xc6004874509ce) (w 0x8ac24084670af9 0x224273807a8067 0x1c5ba886103ca 0x211a01ec0010012)) (q (w 0x201c41e883f03a6 0x10e03a820501aa 0x6cc00b814b0ce2 0x1fda022cb8b033a) (w 0x13e43f882301ca 0x10ec0af804d0979 0x187c3658a470572 0xe14248404d87be))))) (q (q (q (q (w 0x4bc4df85a506f2 0x9a44938243116a 0x130c2c785890b42 0x60436d86ed0cf2) (w 0x13419c833b030e 0xf7c039814300b2 0x12bc43f84550fd6 0x187c35f86cb0c72)) (q (w 0x15614386070e42 0x3a43db80970ee5 0x1942878177010a 0x22fc01784bf0866) (w 0x1c8400481fb0e92 0xf7c56180050c0e 0x134198861f0d7e 0xbe00180070056))) (q (q (w 0x11dc1d6848b0789 0x24840c3803f0d7a 0x5d202ec61f0d7e 0xfc23b848b0912) (w 0x17e00b80750c82 0x16419d8333005e 0xc1ef8073009a 0x187c35f86cb0c72)) (q (w 0x1c84147814b0ce2 0x1364003802b0c0e 0x48400782b0805f 0x312c29f847f1822) (w 0x2441482ef0216 0x79c16e400f8b46 0x21f43e88097001e 0x1d14032810f0a1a)))) (q (q (q (w 0xbc41f8a830152 0x154002846d0e72 0x4003802b0a3e 0xbe00480230006) (w 0xc61158c9b0061 0x80c23f831301f9 0x14fc2aa81cb0562 0x31dc1b685350a7a)) (q (w 0x2a4018801700ea 0x3dc19c804d107e 0x11b439c802f0246 0x52c338861f1242) (w 0x1c015851f00aa 0x2401180030002 0x61c366844c805f 0x34c0c585a90c52))) (q (q (w 0x10cc042858f0b12 0x2407f803d097e 0xf7c3038721095e 0x16419d833300be) (w 0xc1ef8073009a 0x187c35f86cb0c72 0x1c84147814b0ce2 0xc6003802b0c0e)) (q (w 0x2d34624870d1691 0x1400481b30e8a 0x249c43e405f8046 0x322c5a4829b001e) (w 0xa9414e82a102b2 0x140048829098e 0x3c0ed8c34801f 0x80c0ce81cb1716))))))))) (q (q (q (q (q (q (q (w 0x5c03a821f040a 0x2a0c054887900be 0x1a5c26c8031107e 0x52c338846d0e72) (w 0xac28f8055000a 0x240018001000e 0xc2007c023005e 0xac001804d0672)) (q (w 0x24ac1014031800e 0x21e463b821f06da 0x1d4018883f10ea 0x3c091803d002e) (w 0x2428f8055005e 0x187c49080010006 0x1c015814b0ce2 0x99425e400f8046))) (q (q (w 0x11dc1bc847f02be 0x1afc43f891d07be 0x58402e402f8c3e 0x211c01f817706f2) (w 0x16419c833b0666 0x18e42ad81d300e6 0x273c30f86bf0d96 0x12bc2b083df0c0e)) (q (w 0xbc3038721051e 0xac0268001001e 0xc60118003000e 0x1d240ce8043002d) (w 0x74c19c889b1716 0x19c402683310062 0xbc04980050296 0x4003802b001e)))) (q (q (q (w 0xb12018c0230006 0x21f427c84bd0b46 0x2f0c1618a8715d2 0x24c0008003000e) (w 0x80c131817c807b 0x85c1c580750352 0x70c019857d002e 0x714270819d09f2)) (q (w 0x5bc19c84c10e2a 0x11b43968003007a 0x19c430f86cb1242 0xa3c34689e10296) (w 0x21dc00386070e42 0x24c00280448067 0xc454180a90066 0x3c0018001005e))) (q (q (w 0xf601180070056 0xce426089d5116d 0x33401e816f0022 0x2a0c05488770066) (w 0x24007802f0062 0x1a344f080010006 0x3e01180070056 0x11dc2c4840115bd)) (q (w 0x12f4376847f0986 0x16419d843b0302 0xf7c026862900e6 0x18e443f87eb009e) (w 0x1c8430f86bf0d96 0x4602880e50c0e 0x1b2c3fb833b007d 0x244c314834f0c3e))))) (q (q (q (q (w 0x4a4303872107be 0x12f423f866f08ee 0xf7c02686290876 0x394018c61f0d7e) (w 0x3c28f801100a2 0xac3038721051e 0x8c0018001000e 0x87457482b0807b)) (q (w 0xfe004822b0632 0x10e23581830979 0x314441484430025 0x21f401082ad087a) (w 0x5c296811d0086 0x1a342578009007e 0x187c31c846d0e72 0x144072814b0d0a))) (q (q (w 0xa3c007851f0022 0x1c01586070e42 0x2a454180030002 0x8c01e883f02da) (w 0xb6c309887c8027 0x10a423f8ae90a7e 0x48c389843b097a 0x39430f86cb0026)) (q (w 0x3c28f801100a2 0xac3038721051e 0x2a0c0018001000e 0x1442009c023007a) (w 0xc004846b0262 0x64c016403f8002 0x29c406784bd046e 0xab42d1843d0876)))) (q (q (q (w 0x1cb4346887d0042 0x3940a5868508da 0x2b42010c7cf107e 0xfc25e81230932) (w 0x4c43c802108d6 0x147c008803d1506 0xa3c00080030012 0xac01186070e42)) (q (w 0x460078051000e 0x181c390828f0061 0x4003802b005e 0x2acc0dc40138006) (w 0x11ac01f84bd02de 0x21dc01980cd0042 0xbc0098a830152 0x3c02880e50022))) (q (q (w 0x278400080030012 0x8c003802b0d1a 0x1c0028642801f 0xaec020829c8023) (w 0x4e00780090366 0x7dc3398b2b0435 0x860078009000e 0x30402383010291)) (q (w 0x8ac5bd402d801e 0x734044402f896a 0x71c0cb4031800e 0x8c000800f0012) (w 0x8c00281508067 0x1c095403d801e 0xba021c00f007f 0x42425e40138026)))))) (q (q (q (q (q (w 0x8cc23f8c491282 0x7fc4af89430432 0x4bc1778607046a 0x2a43ac875d00c6) (w 0x400180090026 0x5dc00780230032 0x372009c1fb0092 0x4c49388b7057e)) (q (w 0x8c00780090022 0x2cc03083668023 0x55c025815d1592 0x108c1eb825b0016) (w 0x3c25e843b1456 0x1c01580230006 0x632009c0090192 0xbbc30c801509aa))) (q (q (w 0x156c03980290226 0x1b2c31c8003001e 0xac0a5869d0c3e 0x8c0008907000e) (w 0xa62d38828802b 0x540898071108d 0xd2c167802900e6 0x11fc25b8ae9120e)) (q (w 0x257c00c800d0006 0x18e43038943139e 0x3c028861f0d96 0x8c00080070056) (w 0x2bc05c813c802b 0x108c1eb807f04ba 0x12f4009843b081a 0x3c00680010006)))) (q (q (q (w 0xbe003802b0046 0x187c36580e5002a 0x56003802b00a2 0xd2c014855b0075) (w 0x91c23f8ae9120e 0x250c00a846b097a 0x394303895f139e 0xac001800900a2)) (q (w 0x64000800d000e 0x4a00ac00f0046 0x3c00482a901a6 0xb3c57480138256) (w 0x1b2c0068003000e 0x3c00c80150c3e 0x75a01dc0230002 0x3c2968563004e))) (q (q (w 0x22445d540278046 0x1165e5847b04a2 0xa4013815f01c6 0x12dc57489070696) (w 0x34003802b08fe 0x250c4af800f0032 0x190430f86390c0e 0x8c000814b0ce2)) (q (w 0x54008801700ea 0x81c46f8204804f 0x281c3a584f5033a 0x19c401d8027097a) (w 0xc00380750296 0x8c00c8031000a 0x540088017001e 0x12f406e801a800b))))) (q (q (q (q (w 0x11ac49388b7057e 0x3c0048015000a 0x1601180010006 0x15dc2d0853f03e5) (w 0x3245cc8bf900fe 0x4ac15d850d0082 0xc0078009035a 0x11fc00380230002)) (q (w 0xdc118890a8023 0x2427386990abe 0x3c011800d0002 0x228452288ae802b) (w 0x8c0008c01116a 0x10a013c0070056 0x12645748011002a 0x14007800d096e))) (q (q (w 0x15544f340118046 0x8c2348a2b0006 0x4400940158012 0x187c365800f001a) (w 0x10453b4011800e 0x4e00780090576 0x5dc3b581f10ee5 0x1c01581e30e06)) (q (w 0x4400980428053 0x173c12f4011800a 0x8c000800f092a 0x12f420680b08027) (w 0xcc02080318026 0x8c0008003001e 0xcc00884ca8067 0x46002800f001a)))) (q (q (q (w 0x5dc00e84c70eb9 0x209401a87c4803b 0x2a43ac801d1086 0x181c4af82170456) (w 0x52c34e861f0c72 0x4e4008805101ca 0x1c015868d13c2 0x2ba41a5847f000a)) (q (w 0x8c007800d0002 0x2fe413e825e803b 0xc00e857d033e 0x240648011000a) (w 0x760078023001a 0x2fd41b582c70015 0x12fc014803702f2 0x32400e8ad10a2e))) (q (q (w 0x1b2c49080030012 0x1434689e10c3e 0x45748499096e 0x4ac011800f001a) (w 0x20ba00ec00f000e 0x31e2014c8750ac6 0xa40d380c5062e 0x39403a852d00b6)) (q (w 0x272014c0070056 0x1e741eb889f055a 0x12f421d87410f8a 0xc0148017003a) (w 0x1a1430f86cb0c72 0x14407280050296 0xac011800f0022 0x2dc08a401d800e))))))) (q (q (q (q (q (w 0xa0c13e813b0446 0x4c25b849504ee 0x74265802f04be 0x1b2c008805101ca) (w 0x1c01580090c3e 0x8c000800f001a 0x53c01f4005800a 0x3c00280090046)) (q (w 0x1dcc0b280a8800b 0x1a41d480390146 0x76c02981b500de 0xf5c09d8025023a) (w 0x118c0a28b6f0676 0xb3c57484bd0876 0x39416480030012 0x1b2c303895f0032))) (q (q (w 0xf402880010c3e 0x8c007800d000a 0x112008c0070056 0x474012401394c6) (w 0x394054855b0026 0x181c4e7895f0032 0xf4028861f0c72 0x8c007800d000a)) (q (w 0x4e1a580070056 0x4ac15a800b17e9 0x3c0048007004a 0x2ba400980370046) (w 0x11fc25b801b092a 0x1400680010012 0x76a009c00f0046 0x3c012874b1202)))) (q (q (q (w 0x2401184691516 0x12f421d81450662 0x14400180110026 0x3c0068005007a) (w 0x46003802b0046 0x25ea009c239112d 0x7c09a401b825a 0x12fc009801b10ee)) (q (w 0xcec1eb80a70276 0x5145b783810666 0x2421d8a2b08c6 0x1cb430f86cb0032) (w 0x3c011800108da 0x4aa009c0070056 0x19c439d81cb12d6 0xc16780070296))) (q (q (w 0x3c01180190002 0x244ce8bf48033 0x2ba400c80370256 0x14b408e8013097a) (w 0x4400b8075014a 0xb240a180030012 0x14430f863901ca 0x3c0068005007a)) (q (w 0x46003802b0046 0x3c006802d007d 0x15a009c011000a 0xce415c805308ea) (w 0x14407280a91022 0x3c0068005007a 0x6603a80070056 0x19cc5fa8b990015))))) (q (q (q (w 0x12f457480370086 0xc0048007002a 0x632005c00f0046 0x223c422889d055e) (w 0x4740138687113e 0x250c34e868513c2 0x181c0a5868d00a6 0x5c03a80a50022)) (q (w 0x1c01580e50026 0x34002803d00a2 0x2b441a584bf001e 0x12f423f849915d2) (w 0x6400580010006 0x140088013002e 0x2e0078023001a 0x223c43a801b0e81))) (q (q (w 0x1e7436583330676 0x39430f8053028a 0x28ac1c080070056 0x294004800b0876) (w 0x1c01580e500ea 0x34002803d00a2 0x4c00b8023001e 0x30401840078022)) (q (w 0x8c0008003001e 0x400384ca8003 0x14007800d0022 0x4010803e8003) (w 0x78005001a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h95 h96 h97 h103 h109 h114 h119 h123 h125 h128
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
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2087246 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3220⟩,⟨⟨Z380,Z4133,Z380,Z380⟩,(R u82 Z1332 82),Z2330,Z3577⟩,⟨(R u16 Z571 16),Z1532,Z2655,Z3799⟩,⟨(R u16 Z796 16),Z1905,Z2920,Z3924⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1192,(R (R Z2191 u47 47) u59 59),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z417 1),Z4157,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1392 u95 95) u123 123),(R Z2376 u109 109),Z3632⟩,⟨(R u15 Z622 15),(R u34 (R u1 Z1668 1) 34),Z2707,Z3835⟩,⟨Z924,(R u98 Z1949 98),Z2965,Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4070 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,Z2229,Z3424⟩,⟨Z486,Z1436,Z2499,Z3706⟩,⟨(R (R Z670 u79 79) u109 109),Z1780,Z2755,Z3879⟩,⟨(R u18 Z972 18),(R u39 Z2021 39),Z3001,Z3984⟩⟩,⟨⟨⟨Z288,Z4115,Z288,Z288⟩,Z1286,Z2261,Z3521⟩,⟨(R u15 Z529 15),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1837 98),Z2859,Z3904⟩,⟨Z1063,Z2077,(R Z3096 u59 59),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z386,Z4138,Z386,Z386⟩,Z1343,Z2335,Z3591⟩,⟨Z601,(R (R Z1547 u86 86) u96 96),Z2670,Z3805⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4055 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1208,(R u111 Z2197 111),Z3318⟩,⟨⟨(R u1 Z426 1),Z4161,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1399,(R Z2380 u109 109),Z3649⟩,⟨(R u15 Z631 15),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨Z936,(R u39 Z1971 39),Z2971,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4075 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1262,Z2235,Z3465⟩,⟨Z497,Z1447,Z2525,Z3721⟩,⟨Z704,(R (R Z1795 u97 97) u103 103),Z2767,Z3883⟩,⟨(R u18 Z985 18),Z2052,Z3010,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4120,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u18 Z1297 18),Z2267,Z3538⟩,⟨Z541,Z1501,Z2623,Z3765⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z1841 98),(R Z2881 u55 55),Z3910⟩,⟨(R Z1070 u86 86),Z2088,(R (R Z3118 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4039,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z395,Z4143,Z395,Z395⟩,(R (R Z1363 u31 31) u59 59),Z2355,Z3596⟩,⟨(R Z612 u80 80),(R u16 Z1618 16),Z2679,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),Z2946,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1234 u84 84) u86 86) u96 96),(R u111 Z2207 111),Z3327⟩,⟨⟨(R u65 Z441 65),Z4165,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1404,(R u16 Z2448 16),Z3677⟩,⟨Z637,Z1746,Z2733,Z3860⟩,⟨Z960,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2989,Z3956⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1268,Z2252,Z3489⟩,⟨(R Z510 u66 66),Z1464,(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨Z717,(R u34 Z1802 34),Z2779,Z3895⟩,⟨Z1032,Z2056,Z3071,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z4124 u109 109),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u82 Z1316 82),Z2281,Z3543⟩,⟨Z548,Z1507,(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R u16 (R u15 Z782 15) 16),(R u39 Z1855 39),Z2898,Z3915⟩,⟨(R u18 Z1081 18),Z2106,Z3177,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1184,Z2170,(R u63 Z3268 63)⟩,⟨⟨(R Z403 u80 80),Z4151,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1370,Z2370,Z3616⟩,⟨(R Z616 u80 80),(R u16 Z1625 16),(R (R Z2696 u84 84) u114 114),Z3827⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4064,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1242,(R Z2220 u123 123),Z3337⟩,⟨(R u65 Z449 65),Z1414,(R u111 Z2463 111),Z3684⟩,⟨Z652,(R u39 Z1763 39),(R (R Z2750 u119 119) u125 125),Z3873⟩,⟨(R Z964 u84 84),(R u39 Z2016 39),Z2994,Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4097,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,Z2256,Z3496⟩,⟨Z521,(R (R Z1473 u31 31) u61 61),Z2594,Z3741⟩,⟨(R Z721 u80 80),(R u98 Z1826 98),Z2793,Z3900⟩,⟨Z1043,Z2065,Z3091,Z4006⟩⟩,⟨⟨⟨Z332,(R Z4129 u109 109),Z332,Z332⟩,(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3560⟩,⟨(R Z561 u79 79),Z1515,Z2647,Z3792⟩,⟨(R u16 (R u15 Z786 15) 16),Z1872,(R (R Z2907 u119 119) u128 128),Z3920⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),(R Z3198 u61 61),(R Z4024 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3221⟩,⟨⟨Z382,Z4135,Z382,Z382⟩,(R u82 Z1334 82),Z2331,Z3578⟩,⟨(R u16 Z572 16),Z1533,Z2656,Z3800⟩,⟨(R u16 Z797 16),(R u34 Z1906 34),Z2921,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4049,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1197,(R (R Z2193 u47 47) u59 59),(R u63 Z3273 63)⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1393 u95 95) u123 123),(R Z2377 u109 109),Z3635⟩,⟨Z626,(R u34 (R u1 Z1669 1) 34),Z2710,Z3837⟩,⟨Z926,(R u98 Z1950 98),Z2966,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4071 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1256,Z2231,Z3445⟩,⟨Z488,(R (R Z1441 u84 84) u96 96),Z2511,Z3716⟩,⟨Z671,Z1781,Z2756,Z3880⟩,⟨(R u18 Z974 18),Z2028,Z3003,Z3985⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4116,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1288,Z2262,Z3524⟩,⟨(R u15 Z530 15),(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1838 98),Z2871,Z3907⟩,⟨Z1064,Z2080,Z3111,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1158,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z389,Z4139,Z389,Z389⟩,Z1344,Z2337,Z3593⟩,⟨Z606,(R (R Z1548 u86 86) u96 96),Z2671,Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1218,Z2200,Z3319⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1400,(R u127 (R u111 Z2414 111) 127),Z3651⟩,⟨(R u15 Z632 15),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z937,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2972,Z3952⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4076 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1264,Z2240,Z3467⟩,⟨Z498,Z1452,(R (R Z2537 u97 97) u114 114),Z3722⟩,⟨Z706,Z1799,Z2768,Z3884⟩,⟨Z1023,Z2053,(R Z3015 u114 114),Z3995⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4121,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1299 18),Z2268,Z3539⟩,⟨Z542,Z1502,Z2624,Z3771⟩,⟨(R u16 (R u15 Z779 15) 16),Z1850,(R Z2883 u55 55),Z3912⟩,⟨(R Z1072 u86 86),Z2093,(R (R Z3119 u123 123) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4040 u109 109),Z88,Z88⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),(R u63 Z3265 63)⟩,⟨⟨Z398,Z4145,Z398,Z398⟩,(R (R Z1364 u31 31) u59 59),Z2367,Z3602⟩,⟨(R Z613 u80 80),(R u16 Z1620 16),Z2681,Z3817⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z2947,Z3937⟩⟩,⟨⟨⟨Z139,Z4061,Z139,Z139⟩,Z1235,(R u111 Z2209 111),Z3328⟩,⟨⟨(R u65 Z443 65),Z4166,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1407,(R u16 Z2453 16),Z3680⟩,⟨Z638,(R u39 Z1751 39),Z2736,Z3861⟩,⟨Z961,Z2011,Z2990,Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4083 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1271,Z2253,Z3491⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3737⟩,⟨(R Z718 u80 80),(R u34 Z1810 34),Z2781,Z3896⟩,⟨Z1037,Z2057,Z3085,Z3999⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4125 u109 109),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u82 Z1319 82),Z2285,Z3545⟩,⟨Z554,Z1509,(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨(R u16 (R u15 Z783 15) 16),(R u39 Z1866 39),Z2901,Z3916⟩,⟨(R u18 Z1083 18),(R (R Z2112 u97 97) u109 109),Z3194,(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,Z2172,(R u63 Z3269 63)⟩,⟨⟨(R Z404 u80 80),Z4153,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1381,Z2371,Z3617⟩,⟨(R Z617 u80 80),(R Z1628 u31 31),(R (R Z2697 u84 84) u114 114),Z3829⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u114 114),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨Z194,(R Z4065 u96 96),Z194,Z194⟩,Z1247,Z2223,Z3339⟩,⟨(R u65 Z450 65),Z1423,(R u111 Z2466 111),Z3686⟩,⟨(R (R Z666 u79 79) u109 109),(R u39 Z1764 39),(R Z2751 u125 125),Z3874⟩,⟨(R Z966 u84 84),(R u39 Z2017 39),Z2995,Z3981⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4099,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1280,Z2257,Z3500⟩,⟨Z522,Z1478,Z2597,Z3742⟩,⟨Z722,(R u98 Z1827 98),(R (R Z2802 u86 86) u114 114),Z3901⟩,⟨Z1044,Z2067,(R Z3092 u59 59),Z4007⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),(R Z4130 u109 109),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u82 Z1328 82),(R (R Z2300 u47 47) u61 61),Z3572⟩,⟨(R Z563 u79 79),Z1516,Z2652,Z3793⟩,⟨(R u16 (R u15 Z787 15) 16),Z1877,(R (R Z2909 u119 119) u128 128),Z3921⟩,⟨Z1129,(R u34 Z2122 34),(R Z3199 u61 61),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3222⟩,⟨⟨Z383,Z4136,Z383,Z383⟩,Z1337,Z2332,Z3579⟩,⟨(R u16 Z584 16),Z1536,Z2664,Z3801⟩,⟨(R u16 Z803 16),(R u34 Z1910 34),Z2922,Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4050 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,(R (R Z2195 u47 47) u59 59),(R u63 Z3274 63)⟩,⟨⟨(R u1 Z423 1),Z4159,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1394,(R Z2378 u109 109),Z3639⟩,⟨Z628,(R u34 Z1719 34),Z2719,Z3842⟩,⟨Z934,(R u39 Z1959 39),Z2968,Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4073 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1259,Z2232,Z3462⟩,⟨Z491,(R (R Z1442 u84 84) u96 96),Z2512,Z3718⟩,⟨(R u16 Z687 16),Z1792,Z2757,Z3881⟩,⟨(R u18 Z981 18),Z2037,Z3004,Z3986⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4118,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u18 Z1290 18),Z2265,Z3525⟩,⟨(R u15 Z531 15),(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨(R u15 Z735 15),(R u98 Z1839 98),Z2878,(R Z3908 u109 109)⟩,⟨Z1065,Z2083,Z3112,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4035 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1161,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z391,Z4140,Z391,Z391⟩,Z1349,Z2339,Z3594⟩,⟨Z607,(R (R Z1552 u86 86) u96 96),Z2673,Z3809⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1229 u84 84) u86 86) u96 96),(R u111 Z2201 111),Z3321⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1401,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3668⟩,⟨(R u15 Z633 15),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z938,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2977,Z3953⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4077 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1265,Z2249,Z3475⟩,⟨Z501,Z1453,(R (R Z2538 u97 97) u114 114),Z3725⟩,⟨Z707,(R u34 Z1800 34),Z2776,Z3885⟩,⟨Z1025,Z2054,(R Z3016 u114 114),Z3996⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4122,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1303 18),Z2269,Z3540⟩,⟨Z546,Z1503,Z2630,Z3773⟩,⟨(R u16 (R u15 Z780 15) 16),Z1852,(R Z2884 u55 55),Z3913⟩,⟨(R Z1074 u86 86),Z2094,(R (R Z3120 u123 123) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4041,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),(R u63 Z3266 63)⟩,⟨⟨(R Z400 u80 80),Z4147,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1366 u31 31) u59 59),Z2368,Z3613⟩,⟨(R Z614 u80 80),(R u16 Z1622 16),Z2690,Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z2948,Z3938⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,Z1236,Z2211,Z3333⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1412,(R Z2456 u47 47),Z3682⟩,⟨Z643,(R u39 Z1752 39),(R (R Z2747 u119 119) u125 125),Z3866⟩,⟨Z962,(R u39 Z2013 39),Z2991,Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4085,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1273,Z2254,Z3493⟩,⟨(R u15 Z518 15),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3738⟩,⟨(R Z719 u80 80),(R u34 Z1811 34),Z2782,Z3898⟩,⟨Z1038,(R Z2060 u103 103),Z3086,Z4000⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4127 u109 109),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u82 Z1322 82),Z2294,Z3553⟩,⟨Z558,Z1510,(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R u16 (R u15 Z784 15) 16),(R u39 Z1867 39),Z2904,Z3917⟩,⟨(R u18 Z1087 18),(R (R Z2116 u97 97) u109 109),Z3195,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4046,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,Z2174,(R u63 Z3270 63)⟩,⟨⟨(R Z405 u80 80),Z4154,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1389 u95 95) u123 123),Z2374,Z3619⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R (R Z2699 u84 84) u114 114),Z3830⟩,⟨Z917,(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z3943⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4068 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,Z2226,Z3341⟩,⟨(R u65 Z452 65),Z1424,(R (R Z2487 u80 80) u128 128),Z3689⟩,⟨(R (R Z667 u79 79) u109 109),(R u39 Z1765 39),(R (R Z2752 u119 119) u125 125),Z3875⟩,⟨(R Z967 u84 84),(R u39 Z2019 39),Z2997,Z3982⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4101,(R Z268 u2 2),(R Z268 u2 2)⟩,Z1282,Z2258,Z3505⟩,⟨(R u15 Z524 15),(R Z1494 u95 95),Z2598,Z3745⟩,⟨(R Z723 u80 80),(R u98 Z1828 98),(R (R Z2804 u86 86) u114 114),Z3902⟩,⟨Z1046,Z2070,(R Z3093 u59 59),Z4008⟩⟩,⟨⟨⟨(R (R Z352 u79 79) u103 103),(R Z4131 u109 109),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3574⟩,⟨(R Z564 u79 79),Z1519,Z2653,Z3795⟩,⟨(R u16 Z789 16),Z1888,(R (R Z2910 u119 119) u128 128),Z3922⟩,⟨Z1130,(R u34 Z2125 34),(R Z3200 u61 61),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3223⟩,⟨⟨Z385,Z4137,Z385,Z385⟩,Z1341,Z2333,Z3589⟩,⟨Z600,Z1545,Z2665,Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),Z2932,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,(R (R Z2196 u47 47) u59 59),Z3317⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,(R Z2379 u109 109),Z3641⟩,⟨(R u15 Z630 15),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨Z935,(R u39 Z1962 39),Z2969,Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4074 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1260,Z2233,Z3463⟩,⟨Z495,(R (R Z1446 u84 84) u96 96),Z2513,Z3719⟩,⟨Z702,(R (R Z1794 u97 97) u103 103),Z2761,Z3882⟩,⟨(R u18 Z983 18),Z2051,Z3007,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,(R u18 Z1293 18),Z2266,Z3536⟩,⟨Z536,Z1500,(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1840 98),(R Z2880 u55 55),Z3909⟩,⟨Z1069,Z2086,Z3113,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z392,Z4141,Z392,Z392⟩,Z1355,Z2351,Z3595⟩,⟨Z611,Z1617,Z2678,Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),Z1929,(R (R Z2938 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1230 u84 84) u86 86) u96 96),(R u111 Z2203 111),Z3325⟩,⟨⟨(R u65 Z440 65),Z4164,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1403,Z2435,Z3670⟩,⟨(R u15 Z634 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2732,Z3859⟩,⟨Z941,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2978,Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4078 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1267,Z2250,Z3488⟩,⟨Z504,Z1455,(R (R Z2539 u97 97) u114 114),Z3733⟩,⟨Z715,(R u34 Z1801 34),Z2778,Z3886⟩,⟨Z1027,Z2055,(R Z3017 u114 114),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4123,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u18 Z1306 18),Z2275,Z3542⟩,⟨Z547,Z1504,Z2636,Z3774⟩,⟨(R u16 (R u15 Z781 15) 16),(R u39 Z1854 39),Z2897,Z3914⟩,⟨(R u18 Z1077 18),Z2100,(R (R Z3122 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,Z2166,(R u63 Z3267 63)⟩,⟨⟨(R Z401 u80 80),Z4149,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1367 u31 31) u59 59),Z2369,Z3614⟩,⟨Z615,(R u16 Z1623 16),(R (R Z2695 u84 84) u114 114),Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),Z2958,Z3939⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1239,(R u111 Z2214 111),Z3335⟩,⟨(R u65 Z447 65),Z1413,(R u111 Z2462 111),Z3683⟩,⟨Z650,Z1754,(R (R Z2748 u119 119) u125 125),Z3868⟩,⟨Z963,(R u39 Z2014 39),Z2992,Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4095,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1274,Z2255,Z3495⟩,⟨(R u15 Z519 15),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3739⟩,⟨(R Z720 u80 80),(R u34 Z1813 34),Z2787,Z3899⟩,⟨Z1039,Z2064,Z3087,Z4005⟩⟩,⟨⟨⟨Z329,(R Z4128 u109 109),Z329,Z329⟩,(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3559⟩,⟨(R Z560 u79 79),Z1513,(R (R Z2646 u119 119) u123 123),Z3791⟩,⟨(R u16 (R u15 Z785 15) 16),(R u39 Z1868 39),(R (R Z2906 u119 119) u128 128),Z3918⟩,⟨(R u18 Z1089 18),Z2117,Z3197,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4047,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,Z2185,(R u63 Z3271 63)⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R (R Z1390 u95 95) u123 123),Z2375,Z3620⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1666 1) 34),Z2700,Z3833⟩,⟨Z922,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4069 u96 96) u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,Z2227,Z3375⟩,⟨Z455,Z1430,Z2488,Z3697⟩,⟨(R (R Z668 u79 79) u109 109),Z1770,Z2753,Z3877⟩,⟨(R u18 Z971 18),(R u39 Z2020 39),Z2998,Z3983⟩⟩,⟨⟨⟨Z275,(R Z4114 u109 109),Z275,Z275⟩,Z1285,Z2259,Z3506⟩,⟨(R u15 Z525 15),(R (R Z1495 u95 95) u125 125),Z2610,Z3749⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1836 98),(R (R Z2805 u86 86) u114 114),(R Z3903 u96 96)⟩,⟨Z1048,Z2076,(R Z3094 u59 59),Z4009⟩⟩,⟨⟨⟨Z353,(R Z4132 u109 109),Z353,Z353⟩,(R u82 Z1331 82),Z2329,Z3575⟩,⟨Z565,Z1525,Z2654,Z3797⟩,⟨(R u16 Z794 16),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2912,Z3923⟩,⟨Z1135,(R u34 Z2128 34),(R Z3201 u61 61),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
