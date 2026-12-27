import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2561602 : Store4 := (node (node (node (node (node (lf 548871) (lf 63225878454323) (lf 14564384981) (lf 3391835)) (node (lf 117110136316053) (lf 103366643761306) (lf 128658297356515) (lf 119856431841296)) (node (lf 1318945) (lf 12175328519691929477186) (lf 202317387923504) (lf 15369355310)) (node (lf 32438747504683) (lf 114912791199888) (lf 3227941) (lf 133056342933606))) (node (node (lf 1663117) (lf 7852204085) (lf 120960977617098) (lf 3457383)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 15369175064)) (node (lf 10805772432) (lf 6241787981) (lf 133605831098546) (lf 113262180548666)) (node (lf 15772115115) (lf 119861130461395) (lf 3309875) (lf 15772115115))) (node (node (lf 25840603766799) (lf 1396146124410372118) (lf 53332555702301) (lf 3539313)) (node (lf 32437673615379) (lf 98531217785703672605851654) (lf 15638012073) (lf 11677319198)) (node (lf 30239724199943) (lf 44535523106831) (lf 208914994790492) (lf 16241279043)) (node (lf 26941189349391) (lf 14295916693) (lf 3522881) (lf 26941189349391))) (node (node (lf 114910844559497) (lf 12416639145) (lf 6376054863) (lf 3359103)) (node (lf 121508719730837) (lf 99135754527527676485877768) (lf 1941613) (lf 13825064995)) (node (lf 3825541159) (lf 5436465229) (lf 3514795) (lf 14630559834)) (node (lf 3288719401) (lf 119311441748167) (lf 3408207) (lf 3288719401)))) (node (node (node (lf 4764852231) (lf 92487031301390908245950482) (lf 14564384921) (lf 3342685)) (node (lf 17044108140563) (lf 103916399599773) (lf 827491) (lf 128652524994576)) (node (lf 2214846489) (lf 129207314784459) (lf 63228563054643) (lf 102266795671606)) (node (lf 10994520702001000833058) (lf 50033618231379) (lf 3309863) (lf 10994520702001000833058))) (node (node (lf 1400987) (lf 16443154611) (lf 120410617757850) (lf 3309929)) (node (lf 1253401) (lf 1876173) (lf 128108608413863) (lf 95667980976156)) (node (lf 811043) (lf 14027432139) (lf 13724904574675183108148) (lf 12483076154)) (node (lf 7315234859) (lf 1744981) (lf 3506487) (lf 7315234859))) (node (node (lf 43432789794823) (lf 101167352135846) (lf 121510733389981) (lf 3309941)) (node (lf 10404368998033204142098) (lf 127008023060679) (lf 1630362445917470794) (lf 13825064990)) (node (lf 88858040197222780681601030) (lf 12322848423588720590862) (lf 3129438) (lf 13825253454)) (node (lf 1360113478899417102) (lf 14832803989) (lf 3227973) (lf 1360113478899417102))) (node (node (lf 7674638247921714299016) (lf 833265998702641304) (lf 53332555800609) (lf 3473791)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 7315742765) (lf 1876003)) (node (lf 7046897705) (lf 53331750412305) (lf 3211535) (lf 133055537627226)) (node (lf 401453) (lf 118761685926086) (lf 3539279) (lf 401453)))) (node (node (node (lf 92919001391241) (lf 133603213615283) (lf 51133398212635) (lf 3490145)) (node (lf 47832447000599) (lf 21475295280) (lf 1876195) (lf 95667712540696)) (node (lf 6509830175) (lf 14698537163) (lf 1666395090623021106) (lf 119858981978166)) (node (lf 11745468587) (lf 50033618214931) (lf 3326251) (lf 11745468587))) (node (node (lf 10537279629) (lf 9002857885867424759956) (lf 6510321755) (lf 3457387)) (node (lf 119307817394327) (lf 47834058006599) (lf 127558852591782) (lf 113260167282716)) (node (lf 1876137) (lf 14832771277) (lf 2007257) (lf 13825065027)) (node (lf 15906218155) (lf 6241853525) (lf 3473723) (lf 15906218155))) (node (node (lf 9961593105863934074886) (lf 1515577) (lf 121510263619740) (lf 3187075)) (node (lf 120409073885339) (lf 126458200129735) (lf 130307900334283) (lf 827422)) (node (lf 127005338443943) (lf 113813078204559) (lf 3227907) (lf 133054732320846)) (node (lf 792729753094504590) (lf 48934106587207) (lf 3162439) (lf 792729753094504590))) (node (node (lf 1812127763) (lf 172627285393434) (lf 12986944728738600517664) (lf 85771570872336)) (node (lf 18144022454295) (lf 15638143177) (lf 130307833233580) (lf 100067235512366)) (node (lf 15637749927) (lf 6510223433) (lf 3490077) (lf 15704342624)) (node (lf 97318524493969) (lf 1777753) (lf 3342675) (lf 97318524493969)))) (node (node (node (lf 109962438312073) (lf 133053390684339) (lf 12765570287955624935450) (lf 3309923)) (node (lf 30238650327047) (lf 581699) (lf 1892455) (lf 113259898847256)) (node (lf 6509830161) (lf 1679437) (lf 133605898215603) (lf 126456051843126)) (node (lf 15772000427) (lf 120410953392339) (lf 3457327) (lf 15772000427))) (node (node (lf 112710479126669) (lf 31339772698647) (lf 6241869853) (lf 3408241)) (node (lf 7969822190145161560200) (lf 56630687948871) (lf 7047274537) (lf 126454307012636)) (node (lf 125356406571176) (lf 15906480269) (lf 1908921) (lf 827459)) (node (lf 15906349229) (lf 7852433429) (lf 3375425) (lf 15906349229))) (node (node (lf 13892968591) (lf 3825639449) (lf 6510338079) (lf 3416479)) (node (lf 10478164982626875818004) (lf 7047028807) (lf 129758144512170) (lf 16241279006)) (node (lf 126455515512999) (lf 114363102445710) (lf 3350935) (lf 15369683030)) (node (lf 96768768655502) (lf 12617996333166656897094) (lf 3195211) (lf 96768768655502))) (node (node (lf 5570256915) (lf 102816351084699) (lf 63229100089443) (lf 102264245534736)) (node (lf 10551960966121102983190) (lf 58829174317131) (lf 7315529777) (lf 117659421818926)) (node (lf 12416524425) (lf 101553310987325458780586000) (lf 3473695) (lf 15704342629)) (node (lf 97318323159184) (lf 53332287332377) (lf 3539287) (lf 97318323159184))))) (node (node (node (node (lf 1161964990027153414) (lf 32439284424723) (lf 119311441764505) (lf 3473755)) (node (lf 116560313385109) (lf 846779546229620890) (lf 133056343867619) (lf 9664462864)) (node (lf 18144022470673) (lf 120410416455883) (lf 202317119488048) (lf 126455514972206)) (node (lf 58827026571307) (lf 114912791167120) (lf 3309861) (lf 133056611369066))) (node (node (lf 1269903) (lf 12416622771) (lf 990912328639266970) (lf 3539303)) (node (lf 12215058583) (lf 1679561) (lf 1612345848116068390) (lf 128653061865496)) (node (lf 319523) (lf 7315529805) (lf 2007157) (lf 117660227125306)) (node (lf 1053944579064430763) (lf 133055269994707) (lf 3359031) (lf 1053944579064430763))) (node (node (lf 43432789811215) (lf 101717107957911) (lf 6510321693) (lf 3359091)) (node (lf 50029859659795) (lf 98531217821732469624815622) (lf 1049465172316979368) (lf 12214255646)) (node (lf 56628540203047) (lf 43435743043599) (lf 25502318700) (lf 117661569302606)) (node (lf 26941189316623) (lf 14832836821) (lf 3547567) (lf 26941189316623))) (node (node (lf 114910844690577) (lf 12416639129) (lf 6376054815) (lf 3383707)) (node (lf 121508719730829) (lf 14027399367) (lf 893035) (lf 14362001443)) (node (lf 7046766631) (lf 53331750412361) (lf 3547567) (lf 15369715802)) (node (lf 3288719377) (lf 119311441748119) (lf 3440975) (lf 3288719377)))) (node (node (node (lf 4764917767) (lf 92487031319405306755432466) (lf 14564368537) (lf 3318163)) (node (lf 17044108140551) (lf 103916332548268) (lf 860261) (lf 133050571571216)) (node (lf 53328528793625) (lf 14698520779) (lf 1666395641519816786) (lf 12214362166)) (node (lf 10994736874783114616866) (lf 63227757764691) (lf 3162411) (lf 10994736874783114616866))) (node (node (lf 1663131) (lf 12685090997) (lf 1810525) (lf 3342697)) (node (lf 84122774184073) (lf 1876181) (lf 127008828350631) (lf 100066027552796)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 16443662549) (lf 15369453626)) (node (lf 3288702989) (lf 5973385299) (lf 3522871) (lf 3288702989))) (node (node (lf 43433863536647) (lf 101167352135830) (lf 121510666338508) (lf 3342709)) (node (lf 10404369013426366930962) (lf 127008023109831) (lf 1630362445917470762) (lf 14362001438)) (node (lf 88859811084653856798556166) (lf 12322848423038629232654) (lf 3162371) (lf 15369617486)) (node (lf 1360113478899384334) (lf 16443416725) (lf 3260741) (lf 1360113478899384334))) (node (node (lf 7674638256168252850316) (lf 1531963) (lf 53332555735073) (lf 3506559)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 893005) (lf 15435874339)) (node (lf 11879653543) (lf 5436465169) (lf 3244303) (lf 827488)) (node (lf 401449) (lf 118761685926038) (lf 3244369) (lf 401449)))) (node (node (node (lf 110511187435657) (lf 133603213631667) (lf 50033349713947) (lf 3514795)) (node (lf 30238650327059) (lf 21475295264) (lf 1908965) (lf 100065759117336)) (node (lf 6509830173) (lf 15772278987) (lf 134706483716307) (lf 12214599734)) (node (lf 129204361732267) (lf 63227757748243) (lf 3359023) (lf 129204361732267))) (node (node (lf 11611021453) (lf 1499191) (lf 53332555816989) (lf 3539307)) (node (lf 101715094462601) (lf 56630151028807) (lf 127008761233574) (lf 119857237147676)) (node (lf 1482925) (lf 15906513101) (lf 2007225) (lf 14362001475)) (node (lf 12685025453) (lf 7852466261) (lf 3506491) (lf 12685025453))) (node (node (lf 11745239183) (lf 3825655861) (lf 6510338139) (lf 3219847)) (node (lf 14698373275) (lf 1646665) (lf 130307900334251) (lf 1875998)) (node (lf 127005875314855) (lf 114363102478534) (lf 3260675) (lf 119861129461846)) (node (lf 96768768688294) (lf 48934106587159) (lf 3342663) (lf 96768768688294))) (node (node (lf 3422740499) (lf 172627285327898) (lf 12986944728738600452128) (lf 9663922192)) (node (lf 18144022454287) (lf 8560262142083443769480) (lf 130307430383788) (lf 102266258800686)) (node (lf 12416589993) (lf 53331750363153) (lf 3359007) (lf 16241279072)) (node (lf 97318457409704) (lf 53332287348821) (lf 3359063) (lf 97318457409704)))) (node (node (node (lf 1171597) (lf 3825639475) (lf 12765570287405265141786) (lf 3342691)) (node (lf 47830836371463) (lf 614467) (lf 57731273482311) (lf 117657945423896)) (node (lf 88521223381137) (lf 5436448843) (lf 134156727894226) (lf 128655075131446)) (node (lf 12550791339) (lf 133605092925651) (lf 3506479) (lf 12550791339))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 6510321749) (lf 3457393)) (node (lf 1269787) (lf 47834057990151) (lf 13282128667113555558440) (lf 128653330300956)) (node (lf 1368103) (lf 8707854109071898132620) (lf 15638143161) (lf 1876035)) (node (lf 15906218125) (lf 14564368595) (lf 3408193) (lf 15906218125))) (node (node (lf 113261375783055) (lf 3825541145) (lf 6376087639) (lf 3473789)) (node (lf 10478164982626875817996) (lf 5973352521) (lf 129758144315562) (lf 11677319203)) (node (lf 126456052383911) (lf 113813011087502) (lf 3416479) (lf 128657222615126)) (node (lf 96218677297294) (lf 12617996333166656897046) (lf 3244363) (lf 96218677297294))) (node (node (lf 5570453523) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 9664225296)) (node (lf 10551960966121102983182) (lf 58829979639883) (lf 7047094321) (lf 119858445107246)) (node (lf 15637749897) (lf 114912858316945) (lf 3490079) (lf 15705350250)) (node (lf 1466419) (lf 53332287234073) (lf 3211609) (lf 1466419))))) (node (node (node (node (lf 1543626759) (lf 63225878470707) (lf 14564384969) (lf 3490139)) (node (lf 116560313417877) (lf 102816283967642) (lf 133056612303075) (lf 9664503824)) (node (lf 2214846493) (lf 129206509478091) (lf 1990771) (lf 128654538260526)) (node (lf 58827831877675) (lf 114912656949392) (lf 3326245) (lf 58827831877675))) (node (node (lf 1400975) (lf 12685058227) (lf 120960977617050) (lf 3178857)) (node (lf 14362542231) (lf 1745097) (lf 1612345298024710182) (lf 10469228572)) (node (lf 352291) (lf 5436448781) (lf 7852679253) (lf 119859250413626)) (node (lf 1417261) (lf 133055538430163) (lf 3424567) (lf 1417261))) (node (node (lf 43433863553039) (lf 101717107859607) (lf 105180088500219139439820828) (lf 3391859)) (node (lf 50031738740763) (lf 118211393167559) (lf 1925227) (lf 12482723870)) (node (lf 56628003266567) (lf 12322848423588720623686) (lf 25502318684) (lf 119860592590926)) (node (lf 25841409253391) (lf 16443449557) (lf 3178821) (lf 25841409253391))) (node (node (lf 6493974569610265067656) (lf 12416622745) (lf 6375989279) (lf 3408255)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 7315742797) (lf 14630469667)) (node (lf 3825606697) (lf 5436465225) (lf 3383707) (lf 126458467762266)) (node (lf 401455) (lf 119311441649815) (lf 3457359) (lf 401455)))) (node (node (node (lf 4765048839) (lf 102816619602099) (lf 14564270233) (lf 3375457)) (node (lf 30238650343447) (lf 103915929829532) (lf 893029) (lf 85772107743256)) (node (lf 2214846481) (lf 15772262603) (lf 1666395641519816754) (lf 113261912113206)) (node (lf 10994736881380184383522) (lf 63228026200147) (lf 3244331) (lf 10994736881380184383522))) (node (node (lf 1663147) (lf 12685058197) (lf 53332555817045) (lf 3359083)) (node (lf 119307280507029) (lf 125358554317000) (lf 127558852821190) (lf 102265050841116)) (node (lf 1417385) (lf 15906480331) (lf 16443662517) (lf 126456320278586)) (node (lf 11879686315) (lf 6241820755) (lf 3359035) (lf 11879686315))) (node (node (lf 43433863667727) (lf 101167352037526) (lf 121510666338460) (lf 3252619)) (node (lf 12550643867) (lf 117661570236615) (lf 1630362445917274154) (lf 14630469662)) (node (lf 88859811120682653817520134) (lf 114912858300615) (lf 3187075) (lf 126457662455886)) (node (lf 1360112928808026126) (lf 9003002018649834406036) (lf 3293509) (lf 1360112928808026126))) (node (node (lf 7674638256168252833928) (lf 32439015923739) (lf 53332287299617) (lf 3539327)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 892973) (lf 15704342563)) (node (lf 12416524455) (lf 6510223437) (lf 3244315) (lf 1876064)) (node (lf 401425) (lf 118761685827734) (lf 3162451) (lf 401425)))) (node (node (node (lf 109961364504713) (lf 102266796671155) (lf 12765570287955625001034) (lf 3539297)) (node (lf 47830836371475) (lf 21475229728) (lf 1941733) (lf 102264782405656)) (node (lf 2214797329) (lf 15772377291) (lf 134706483716275) (lf 12214640694)) (node (lf 12550774955) (lf 102157552558725185994768402) (lf 3408175) (lf 12550774955))) (node (node (lf 13758505101) (lf 31339772796967) (lf 6241869909) (lf 3285391)) (node (lf 7969822190145161576596) (lf 56630687899719) (lf 1908841) (lf 10469769244)) (node (lf 1876141) (lf 15906611405) (lf 16443449529) (lf 14630469699)) (node (lf 15906250925) (lf 5973385237) (lf 3522875) (lf 15906250925))) (node (node (lf 13892722831) (lf 3825655849) (lf 6510338135) (lf 3375485)) (node (lf 119859250954395) (lf 5436416071) (lf 129207851638955) (lf 15435874334)) (node (lf 127005875364007) (lf 936862535504150670) (lf 3293443) (lf 14362083414)) (node (lf 792729753094504590) (lf 48934106488855) (lf 3424585) (lf 792729753094504590))) (node (node (lf 5570224147) (lf 1414162721943142426) (lf 12986944728738332016672) (lf 95667175669776)) (node (lf 17044242358287) (lf 1663051) (lf 7315726417) (lf 11677491246)) (node (lf 11879653513) (lf 5436416017) (lf 3408159) (lf 15435874405)) (node (lf 97318457409680) (lf 53332287348809) (lf 3424599) (lf 97318457409680)))) (node (node (node (lf 1269901) (lf 7852171315) (lf 121510733439179) (lf 3359079)) (node (lf 47832447049751) (lf 680003) (lf 57731273482279) (lf 119856968712216)) (node (lf 10805805208) (lf 6241755211) (lf 134156727894194) (lf 133053121708086)) (node (lf 129205167055019) (lf 133605361361107) (lf 3522863) (lf 129205167055019))) (node (node (lf 17043571204103) (lf 1396146674501828630) (lf 53332555767837) (lf 3482023)) (node (lf 32437673631771) (lf 56630151012359) (lf 15638257865) (lf 133051376877596)) (node (lf 30239724216359) (lf 1695823) (lf 134155989614776) (lf 15435874371)) (node (lf 1433647) (lf 14832804051) (lf 3473729) (lf 1433647))) (node (node (lf 1187857) (lf 12416639157) (lf 6376087631) (lf 3506557)) (node (lf 121508719730843) (lf 7047094345) (lf 1062978719843958954) (lf 12214255651)) (node (lf 126456052433063) (lf 1712209) (lf 3449251) (lf 133055269191766)) (node (lf 1450033) (lf 12617996333166656798742) (lf 3342667) (lf 1450033))) (node (node (lf 99516339658901) (lf 103366643826858) (lf 106994141370980030466244642) (lf 113259361976336)) (node (lf 10551960966121102950414) (lf 12175256455500821782594) (lf 202317388120144) (lf 11677728814)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 3522847) (lf 16241279077)) (node (lf 32439284441139) (lf 12691760790363645214744) (lf 3342681) (lf 32439284441139))))) (node (node (node (node (lf 2617368583) (lf 63225610002451) (lf 119311441666201) (lf 3244381)) (node (lf 1237015) (lf 103916399665309) (lf 1876069) (lf 126453501706256)) (node (lf 53328528793629) (lf 13893214411) (lf 64329148555315) (lf 133052584837166)) (node (lf 58827831894059) (lf 1728595) (lf 3162407) (lf 58827831894059))) (node (node (lf 1663119) (lf 12148170901) (lf 120960977551514) (lf 3211625)) (node (lf 14362787991) (lf 1745101) (lf 128108608643271) (lf 10469269532)) (node (lf 417827) (lf 7315628109) (lf 7852679221) (lf 12483035194)) (node (lf 3288703019) (lf 133055538446547) (lf 3473719) (lf 3288703019))) (node (node (lf 25840603750407) (lf 100617327796375) (lf 121510733455517) (lf 3424627)) (node (lf 10404224882845128286226) (lf 127007486189767) (lf 59930565173323) (lf 548894)) (node (lf 56628540137479) (lf 12322848423588720623630) (lf 25502253148) (lf 13825212494)) (node (lf 1360113478899417126) (lf 16443482325) (lf 3195205) (lf 1360113478899417126))) (node (node (lf 7674566190327676371080) (lf 12416524441) (lf 53332555800657) (lf 3441023)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 7315742765) (lf 786467)) (node (lf 7046832169) (lf 6510223439) (lf 3178761) (lf 128657491050586)) (node (lf 3288719377) (lf 118211661586583) (lf 3490127) (lf 3288719377)))) (node (node (node (lf 9740061028098951421958) (lf 133602945179827) (lf 1794139) (lf 3408225)) (node (lf 47830836387863) (lf 3825606689) (lf 958565) (lf 10200793112)) (node (lf 53328528793617) (lf 129207314800843) (lf 1666395641519685682) (lf 117659958689846)) (node (lf 102816082665643) (lf 63228026216531) (lf 3309867) (lf 102816082665643))) (node (node (lf 909820593553129612) (lf 16443220149) (lf 53332555817037) (lf 3391851)) (node (lf 101715631349911) (lf 1630279) (lf 127558852821158) (lf 10469531676)) (node (lf 1482921) (lf 13758980237) (lf 1103514964915290292) (lf 128655343566906)) (node (lf 12684992683) (lf 7852433491) (lf 3391803) (lf 12684992683))) (node (node (lf 9961593097067841052678) (lf 100617260679318) (lf 121510666272924) (lf 3449251)) (node (lf 14698127515) (lf 126457663258823) (lf 1630361895557480490) (lf 786462)) (node (lf 100617059377319) (lf 114912858267791) (lf 3195139) (lf 128656685744206)) (node (lf 96218744414351) (lf 1761367) (lf 3342661) (lf 96218744414351))) (node (node (lf 1543675923) (lf 172627285393450) (lf 12986944728738600517712) (lf 83572547584016)) (node (lf 8117414157133615890572) (lf 14027399305) (lf 130307833233612) (lf 16241279011)) (node (lf 11342766217) (lf 53331750395921) (lf 3277083) (lf 15435874400)) (node (lf 97318524526737) (lf 118211594469526) (lf 3277139) (lf 97318524526737)))) (node (node (node (lf 109962438246537) (lf 133053122248883) (lf 12765570287955625000986) (lf 3162467)) (node (lf 47832446984211) (lf 175925618933792) (lf 2007269) (lf 10201096216)) (node (lf 6509830169) (lf 1053962173398221003) (lf 134706483585203) (lf 15369420854)) (node (lf 129205167038635) (lf 102158438020455122562727954) (lf 3440943) (lf 129205167038635))) (node (node (lf 13758603405) (lf 31339772796951) (lf 6241869901) (lf 3375473)) (node (lf 7969822190145161576584) (lf 56629748359175) (lf 7047274569) (lf 15369207836)) (node (lf 1876149) (lf 14832738445) (lf 1908953) (lf 786499)) (node (lf 12684992653) (lf 7852499029) (lf 3350935) (lf 12684992653))) (node (node (lf 113811198713999) (lf 3825655833) (lf 6510338127) (lf 3391869)) (node (lf 1286173) (lf 5973286983) (lf 129758144512202) (lf 15704342558)) (node (lf 100067236446375) (lf 114363102478478) (lf 3326211) (lf 14362124374)) (node (lf 96768768688270) (lf 47834326425623) (lf 3162443) (lf 96768768688270))) (node (node (lf 3422773267) (lf 103916399648939) (lf 1859683) (lf 100065222246416)) (node (lf 10551681742394114621454) (lf 50033081294923) (lf 7315726385) (lf 113261375242286)) (node (lf 15637815465) (lf 6510223377) (lf 3440927) (lf 15436914790)) (node (lf 97318457376912) (lf 53332287348761) (lf 3490135) (lf 97318457376912)))) (node (node (node (lf 1400973) (lf 3825639445) (lf 121510733373595) (lf 3424615)) (node (lf 47832446984199) (lf 811075) (lf 1612345848116297798) (lf 10201333784)) (node (lf 10805805200) (lf 7315497035) (lf 134156727763122) (lf 12482797626)) (node (lf 15772016811) (lf 133605361377491) (lf 3162419) (lf 15772016811))) (node (node (lf 43431850270727) (lf 1396146674501730326) (lf 6510321741) (lf 3506545)) (node (lf 50029859676187) (lf 98530627489893313900199942) (lf 15638257833) (lf 286750)) (node (lf 56628003282983) (lf 44535523139599) (lf 7852630109) (lf 15704342595)) (node (lf 26941189349415) (lf 16443416787) (lf 3506497) (lf 26941189349415))) (node (node (lf 26940249612303) (lf 101717107875993) (lf 6376087583) (lf 3539325)) (node (lf 121508719763613) (lf 7047159881) (lf 129207784521898) (lf 12482723875)) (node (lf 1384489) (lf 53331750412365) (lf 3482023) (lf 14630518874)) (node (lf 3288719405) (lf 12617996332616565440534) (lf 3359055) (lf 3288719405))) (node (node (lf 117108525703317) (lf 103366643826842) (lf 133606435250403) (lf 117657408552976)) (node (lf 10551960965571011592206) (lf 12175328513094859710530) (lf 202317388120112) (lf 11677769774)) (node (lf 1400875) (lf 114912791199944) (lf 3178789) (lf 128658296356966)) (node (lf 63225610018867) (lf 12691792317210304249880) (lf 3359067) (lf 63225610018867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf23c2c39f07d1 0x19d23c3c68303ce 0xd123c4c1ed03ca 0xab23c5c36708ae) (w 0xb8c1ab478d85d6 0x198c30e478f86b6 0x15ce33185728f23 0x1e5607c87938b72)) (q (w 0x3e23cbc6630b71 0xdec1ab4799818a 0x158c2e0479b80ae 0xa5c2b085be8b83) (w 0x7b414b479d8af6 0x1e8606287268f3f 0xab23d1c47f0959 0x198c2c94407880e))) (q (q (w 0x44422c84748f4b 0x1d94062872c8f4f 0x1eae2b9860c8f53 0x15843d6c66b0a91) (w 0x3f43d8c57b0f5f 0x159433085488f67 0x1ede331860c8f6b 0x19823dcc7ab0f4d)) (q (w 0x1ef630687bb8cc6 0x1f0623a87bf8a92 0x19ca3e1c6630b59 0x182c2c147c586ee) (w 0xa843e3c12b0b9a 0x18862af86208f93 0x1ee407c47cb894a 0x164e3cb85928f73)))) (q (q (q (w 0x92a3e6c30f0841 0xe7c21047cf84a2 0x1f4e194878c8fa3 0xab23eac6630c6d) (w 0xab23ebc37b06fa 0x1e3c16847d98676 0x158c2be47db86b6 0x1f7e0ce81da8fbb)) (q (w 0x18da3f0c143038d 0x84c13e47e38f4a 0x1f9e0f282968fcb 0x1fa62a485630cd9) (w 0x1fae2cc863d0af1 0x92a3f6c4550a91 0x4ec12747ef810e 0x199c2a447f1894a))) (q (q (w 0x1fd606280fa8fe7 0x8c21347f78222 0x1fee18887f986b6 0x1ff622984590d99) (w 0x1ff43af845f0d9d 0x1b140c381c88ffb 0x43434147ff8d82 0x19442cf48018222)) (q (w 0x4ac104857f0b3f 0xb8c17583ec8413 0x13f43ea861c9007 0x75c01384da8c3b) (w 0x15942dc8292900b 0x42c04680fc900f 0x202e11182149013 0x1f4a406c7c30b71))))) (q (q (q (q (w 0x19342e447d38776 0x11141508607101f 0x20460aa84ae8c0f 0x204e14a879301f9) (w 0x205632b86590c1d 0x16fc40bc6130c21 0x179240dc4731033 0x9b4120481d8c7a)) (q (w 0x179e30985e6903f 0x15742d2459b8b36 0x16963d584728abb 0x208632b86590b75) (w 0x16ba411c6630bfd 0x209e2ba88258cb2 0x16aa414c2cb06a5 0x100c20347e98fd2))) (q (q (w 0x101e2af85988807 0x8fa415c5bd0396 0x198c2d1482d84a2 0x20be2e082948b47) (w 0x9c22d1c5a30b71 0x15842d4483183f6 0x20ce32785f48b53 0x16a412045778aee)) (q (w 0x18f433448358af6 0x72c2ccc5490b32 0x16762b1859c906f 0x6440eb48398396) (w 0x20f60aa824e9077 0x15ea41fc6590cad 0x98c12545618ac2 0x21063ac81388af7)))) (q (q (q (w 0x1612421c5c50541 0x1f1a2acc12b0ab2 0x76a10fc2a1043e 0x1f1e0cd858580b2) (w 0x1b3a422c311084d 0x1472423c46308aa 0x212e2488849892e 0x213613f802904f9)) (q (w 0x1362427c8190529 0x20ac14a485188fe 0x214e22a84729057 0x183442ac6630bbd) (w 0x180242cc34910af 0xb141ac485b8cb2 0x217e40e857890bb 0x8b41e480e10109))) (q (q (w 0xd640138352845b 0x218e188842090c3 0xb4432c15503b5 0xd641ab82d110cf) (w 0xe3c3b2486980b2 0x1e5c330486b8f02 0x1b12436c549052a 0x1e7407e47c78f8e)) (q (w 0x1d5422c86ca8f3b 0x116436a4847908e 0x11e436b486f8ede 0x1dc2439c6d910e3) (w 0x11643b9887588f2 0x11643b6487390e6 0x2fc3af48778da6 0x1fac07e48798d6a)))))) (q (q (q (q (q (w 0x184c335487b8396 0x21fe2af863a90fb 0x220601584db0909 0x220e35a84390ebd) (w 0x221624a833309e5 0x221e15282a70709 0x9ca444c6630c59 0xe1c214488b830e)) (q (w 0x191e3278646911b 0x223e00f802500c9 0x18b2321c6630c85 0x208414948918f2e) (w 0x225644486549127 0x225e111822b04fd 0x15fc44cc6510a95 0x60c44dc12b0006))) (q (q (w 0x191632c8644913b 0xa5244fc13b0949 0xa450c1c90b26 0x132a2a5c54d0a96) (w 0x18e22a6c5650c5a 0x19642ca462d907e 0x22961de84509147 0x1322406c80d04e5)) (q (w 0x158c2da48a789c6 0x22a60a184a48ac7 0x1952241c4910905 0x22b613888ab8f86) (w 0x22be014802b09bd 0x137a458c30f06b5 0x177a459c025004e 0x157c2de45df8faa)))) (q (q (q (w 0x115c22c86c88fab 0x1d1c23286ce916b 0x1ff418788b5916a 0x1f563ea863a916f) (w 0x22e638984590d85 0x8f245dc2050a21 0xbca2d1c2930b46 0x116436048bd896a)) (q (w 0x116436b48bf8dfa 0x18f431848c18ee2 0x75a462c5b11187 0x75a463c1af0366) (w 0x61c26648c982d6 0x233632c862e9197 0x231613988c50995 0x9ba467c479099d))) (q (q (w 0x1f8c0e448d18ac6 0x18be451862e8fc7 0x175a2f6c6510bd9 0xc3c21445d78ca2) (w 0x234e27185469147 0xfbc1f582e5059d 0x235e1cf842891ab 0x187a46cc4e30a01)) (q (w 0xb2c1ad48db8c9e 0x237e011835691bb 0xfac470c3c30559 0x1092471c3311006) (w 0x1f4c1f648e58656 0x71c24e84ca8fa7 0x18dc2ca863109fe 0x16c42b2855b0abe))))) (q (q (q (q (w 0x138c13985ad0b5e 0x4b40fa449d830e 0x1f8c28041f583ee 0x156e20381c883ef) (w 0x151a2afc16d02b1 0x15962b285b18caa 0xa8400188990b89 0x7f4101889a8b8b)) (q (w 0x1f8e0c388c48c63 0xa1244cc213049d 0x116c37d489b8426 0x124424048c58df2) (w 0x1bdc22b86fc8903 0x23a617282cc91cf 0x113a475c84f08e1 0x11d2226c44d054e))) (q (q (w 0xac1ad444f86ee 0x18fe309863e91db 0x146a477c39f07d5 0xe7421288f1878e) (w 0x23d6187835291e7 0x23de37880410ced 0x23e6198833700d1 0x1482472c8e50851)) (q (w 0x12ac24148fb8426 0x23fe32c857491fb 0x1992480c7bf08e1 0x152420a890390b6) (w 0x1712482c4530862 0xb8c258490785ee 0x209c139490985da 0x109401584209217)))) (q (q (q (w 0x133c1368510921b 0x10542b285fe921f 0xf9c1f283cc8acb 0x23fe47f86009223) (w 0xde4150880f0bd5 0xe441c485c486f3 0x127c25c81488bd7 0x19a42a44149894a)) (q (w 0x1062489c63d101f 0x181248ac2fb017e 0x2f407c47af8f5e 0x24661988426922f) (w 0x1640eb83570052 0xb2c1f7491b8622 0x247e2188418923b 0x237a464c8c903b5))) (q (q (w 0x19942a448df8056 0x248e3c482949243 0xbfc2ab85b70bb9 0x18fc30849258006) (w 0x249e109851c8c7f 0x24a62a182210525 0x24ae25b837109f9 0x8f2496c1110d81)) (q (w 0x16a42fb47e98fd2 0x24be08c86748b53 0x3e2498c9130bc9 0x10c3d949338f62) (w 0x24de1b384fc926b 0x226a49cc031005d 0x10c4480493b8342 0x24fe0b58158927b))))))) (q (q (q (q (q (q (w 0x195c4a0c6591241 0x17da4a1c5430caf 0xf7443ec54910fa 0x1ec63d88798928b) (w 0x15024a3c4431201 0x173c15049498cae 0x13cc09684c28b9f 0x147c1f582430a7a)) (q (w 0x1c04153852b0802 0x114c088893c9297 0x4bc261853c929b 0x1924a7c2151016) (w 0x9a41c280af0166 0xa0429e88df0046 0x6d40dc81bb0986 0x253c10884f3025a))) (q (q (w 0x146c28f83eb09a6 0x2be153852b0802 0x127a134c8210a8d 0x252c05744d38c3a) (w 0x253436040af8e02 0x252e02a83848c3b 0xb441a9835b054e 0x18ee489863a929b)) (q (w 0x2bc4a6491389fa 0x15243dd85b0815f 0x117427084310f77 0x19843db846e929b) (w 0x1bf23dbc5490862 0x184c2fb494d929a 0x251604e89448bef 0x1bec057894d0ded)))) (q (q (q (w 0x9d42b1866c815f 0x22ac2a3494d8a92 0x1bcc4a9c27112a3 0x147c05d81fb01a6) (w 0x10a4210842b078e 0xb3a057c4e1015e 0x250a4aac3e90626 0x146c29184e1118a)) (q (w 0xf144aa831509a2 0x2be05784d10a36 0x134630a85c10525 0x14f22d5c5c30b55) (w 0x1efc237495784c6 0x184c32e854692b3 0x14ac28d465d8c22 0x2be057847f12b7))) (q (q (w 0xfa24aec5ab0481 0x1ac33a495f859e 0xec02f810103ba 0x2586168835280bf) (w 0x43c23987ab01f5 0x1b0433a80c506ee 0x114c1ab803b00aa 0x114c3dd49638de6)) (q (w 0x14024b2c4e10862 0x259437e496786ce 0x259421086fa92cb 0x2bc1568335065a) (w 0x13843dd40af8e02 0x25464a8826e92d3 0x24124b5c92d08e5 0x17c1a4496d870e))))) (q (q (q (q (w 0x18dc2f184750a02 0x17d4331864f0c1a 0xd9c22a83d90be6 0x144c01484de80bf) (w 0xab41968335084e 0x259437d8701073a 0x27407c45f3815e 0x170c2be86c112df)) (q (w 0x25a42a484690cda 0x109c05d84550de2 0x1bdc15c805f066a 0xccc19c832d12c2) (w 0x1bf41cf86f90e06 0xe7415684e1070e 0x1c0405789650df6 0x1a441f885f312ae))) (q (q (w 0x11f426984b507ee 0xa842e6860b0c32 0xe1c02f83f507e6 0x1b6c28284c50dea) (w 0x1bdc1b382b90dfe 0xccc18c833912c2 0xe7415686fd065a 0x1bec1cf86f90e02)) (q (w 0x138438180af12ca 0x12fc0a984ae80bf 0x14b4107851c8afb 0x255e01484268be7) (w 0x137a2e4c5c90541 0xab4196833512ae 0x1c044b286fb073a 0x17e02f847f015e)))) (q (q (q (w 0x16ba057c2cd0959 0x250613985af9282 0x11ca4abc22f04fd 0x1ecc36049658c1a) (w 0xd7423683570076 0x258c1bd892e92d3 0x18344b484730342 0x10c42a486610cc6)) (q (w 0xfac043830508a6 0xc1426d861d07e2 0x114c3db461d80be 0x257c1f886f706ce) (w 0x187638082ad0c3a 0x184c33588e70a91 0xd9c1f8846f0c22 0x237c37b88e712be))) (q (q (w 0xc24210842b0662 0xab430e86fb11ca 0x92a308c6fd0e02 0x44423945358a6a) (w 0x152433086630c1a 0x46430688528c3b 0xdec33086750cc6 0xc144b0854906ba)) (q (w 0xf7a335c6f908aa 0x51c2f58907012e 0x182c30c847d094a 0xfd41f982a10b9a) (w 0x187c2f2846f0f16 0x193c31e860d0bea 0x198433386690cc6 0x15241b382b908aa)))))) (q (q (q (q (q (w 0x1bd433586f70beb 0xc6426286ff0db6 0x1bc43818701055a 0x19d621886f908aa) (w 0x198c306811310a5 0x1bdc1b385490cc2 0x112419886a912c2 0x1bec18484210856)) (q (w 0x1c0415684550cea 0x184428286fd0df2 0x52400384a48ceb 0x182c30c858908fa) (w 0xfd41f982a10b9a 0x187c2f2846f0692 0x198c327863d0c1a 0x1bd433086670cd2))) (q (q (w 0xae422a86ff0db6 0x5c4261414986ce 0x1bdc0a485488c33 0xc6426285050cd6) (w 0x1be422a82330e06 0x1fb437c466b8862 0xcc44b086f70292 0x1bec18484210856)) (q (w 0xc6426285050cd6 0x184437c8701055a 0x52633a82330e06 0x1846296820f0a3d) (w 0x1bc20a4c1490df9 0x1bfc36d86f50bea 0x19ae23b849e8beb 0x10822e6c5cd0541)))) (q (q (q (w 0x117c2a446758612 0x1fb623b851a8f6f 0x3ea3dfc7bf08e5 0x214e2f2863d0af2) (w 0x259242cc85908e9 0x16b4218810b0cc6 0x117c06282750dfa 0x2841ae86c10d22)) (q (w 0x5fc379894f06ae 0x255426d81a1004a 0x1c0420083eb12be 0x184c302427583f6) (w 0x198c306896a8b5b 0xd7421885490cc2 0x1bf420788c512c2 0x1e2c17b85f48c0b))) (q (q (w 0x84c30286f70572 0x136c0bf826f0de6 0x7ec02f84c50a0a 0x170c2da86fd0862) (w 0x19a431e85e50cda 0x231438186f90a92 0x13d42d845b5881e 0x240423983d1093e)) (q (w 0x187c33086630c1a 0x24b42a486670c9e 0x18042da82f5082a 0x10c42a486650cb2) (w 0x1be420788c50dfa 0x11dc02f82750e06 0x524295851f0a36 0x13d6069842884eb))))) (q (q (q (q (w 0x136c2dac0290851 0x1bca2e1c40112aa 0x5fc05d8279129a 0x17d60fd84db0852) (w 0x1bdc15c89310f15 0x147c2fa82f5061e 0x170c37c84550a56 0x17c13a86fb0dfa)) (q (w 0x17fa0a4c1490e06 0x27411e42758f2e 0xf3603f83cc8b87 0x11c22fac5af04e1) (w 0xb426b44d189a2 0x1982300c4d90bff 0x11ca302c549100e 0x187e21887b70f7a))) (q (q (w 0x19662a48903082d 0x1e2a330c2b90689 0x11fc2ff46638572 0x17c0a485ff90a2) (w 0x199616583e88293 0xd22333c04301f5 0x18f41f685e5055e 0x15243d98669010e)) (q (w 0x18f612b82968bcb 0x14ba334c02706b1 0x124c261452f892e 0x13ce24a84f28987) (w 0x13c2277c49509dd 0x4940c544f1892a 0xb0e14c82c28317 0xbfa180c29b0601)))) (q (q (q (w 0xa6c17e42ff8536 0x636092818c85fb 0x14a225dc48b0975 0x49c1054529891e) (w 0xe5e14e83968417 0x6221cac29d0729 0x48c0a64189824a 0x52e091814a829b)) (q (w 0xafa160c2990581 0x4a423d42bf8532 0x11f6094847c88f7 0x1e62379c4591011) (w 0x114c48f479788be 0x1ede22c87f68f33 0x2492104c1270411 0x49444e47bd8536))) (q (q (w 0x201e14d89068fef 0x17aa404c4531279 0x11643dc45eb853a 0x187e22c861e8f73) (w 0xa2aac5550005 0x153c00145578aae 0x15462a880028a9f 0x4aa001c5530005)) (q (w 0x160409545538afe 0x4ae2c1812a8aff 0xa822c0c5c70541 0x175417042a18b96) (w 0x1526336854885c3 0x15c2170c64f05c1 0x194430b45718c26 0x171e32885d08b07)))))))) (q (q (q (q (q (q (q (w 0x162a2c3c6510b0d 0x194c2ec458b8ca2 0x153e329854e8b97 0x15422c0c6530b01) (w 0x19342bf45518c9a 0x172632685c88aff 0xa82001c6350005 0x182c2aa42a18c6a)) (q (w 0x173630585cc8aab 0x155a2c8c5b70b21 0xa7c23d45578b6e 0x11f614f847c88f7) (w 0x11f223dc48908f5 0x1244242447d8912 0x16de231896e890b 0x25122e8c0291101))) (q (q (w 0x3d41a545d588c6 0x20cc40e841b07be 0x24843f9880f10b6 0x182e17d86608bb3) (w 0x202a309c4e309f9 0x19542a246178486 0x18ec28046358f6a 0x19363ea85008c77)) (q (w 0x9c22d0c5550b41 0xc0c4b0464f817a 0x194e1de88f08ca3 0x198628e83bf0a41) (w 0x1c1445388c3101d 0x26c04a85568cdb 0xac42e2488181fa 0x1f5414a489d8576)))) (q (q (q (w 0x239e21c8914918b 0xa523f6c3870fd9 0x193414a426984d2 0x23c60ee82948c9b) (w 0x147a481c5570be1 0x4ec2584907870e 0x247e2dc8294922b 0x10c1b58853068d)) (q (w 0x24960c287c890a7 0x1f3a3ddc4e30f75 0x138c31d47cf83f6 0x24be17e84c88c77) (w 0x159627182fb0ac9 0x13ca498c81d0695 0x251626f893d8362 0xd34241894f89ae))) (q (q (w 0xfb21a6c3e90cca 0x2441ed4955810e 0x1fbe0fd87ee92c3 0x2432314c5cd0c51) (w 0x86412449638732 0x13b427587c892cb 0x155c2e982c089db 0x253e187894e92d3)) (q (w 0x25624b7c38707d5 0xd9c4b5495986ce 0x25c63d6881712d7 0xfa24b9c4e30a81) (w 0x1e2c20a82af070e 0x25de1d283e892eb 0x135a4bcc2c90959 0x10c44b8497b88fe))))) (q (q (q (q (w 0x25f605083ec92e3 0x25fe190831d0689 0x26061a480050aad 0xf641ee8075072d) (w 0xe5c4c085f09307 0x26161ec83dd00ea 0xa824c3c3630562 0xe1c2f7814905a6)) (q (w 0x1bd437f83d91306 0xe740a442a18e0e 0xe520a4c701055a 0x17be286850b00f6) (w 0xd124c1c0cf084d 0xe7c48649898602 0x263618a89829317 0xc9e193831d0991))) (q (q (w 0x522315c5590c55 0x205423841498612 0x11c24c7c545102b 0x1ec48148199032) (w 0x1ee285850d0bde 0x13ca4c8c0cf11ad 0x137c02f81b10546 0x12ba02fc47f12f6)) (q (w 0x85a4c9c4b305ce 0x26561428281044a 0xa5a2d2c5a501f1 0x33414049978b72) (w 0xf624cdc1a11333 0x1e8c381499d8572 0x25be043896e933f 0x2e24d0c2130491)))) (q (q (q (w 0x5fc1374085810a 0x112422382ac9347 0x137c19a893c934b 0x16340c5493d89ae) (w 0x175c421457f8afe 0xae418e858d9312 0xec41b3866307ea 0x18a631484ba934f)) (q (w 0x59c16f843b087e 0x13f4280847308ea 0x203c3d6887f102e 0x26ae2ef85009353) (w 0x11ca1f0c3e10845 0x12ba32ec4430cba 0x88c10c49ad82ae 0xf7a4d7c24f049a))) (q (q (w 0xab24d8c393012a 0x142a4d9c4050802 0x175c23d898907a2 0xfd429f88430b06) (w 0x13ac3d3847307e6 0x26a4323881d102e 0xd9c3f9880f0f5a 0x12f425643d18222)) (q (w 0x1e2c15682af0b07 0x26d626b82f50612 0x14fc4da847700f5 0x138402484730876) (w 0x1794323881d102e 0x1fcc40787ad1352 0x25e203dc3670932 0x258c03d45e5897a)))))) (q (q (q (q (q (w 0x1b6c37a86ff0e02 0x1bf437d86c10e0e 0x7a414a407b8df2 0x22404585550256) (w 0xa4c07c825b04b2 0x109c2e087dd0176 0x1e9c18486910c2a 0x1ec1f889b30812)) (q (w 0xd9c08883d10df2 0x1b6c37a86ff0e02 0x131436086fd0e0e 0x11ba03dc4990df6) (w 0xab21e8c43b07e6 0x1562348c40d0816 0x14042e784b903d2 0x1bfc495892909fa))) (q (q (w 0x135a380c6db0dea 0x10fc38084e1062a 0x20fc08884730876 0x205c407887f1242) (w 0xd9c2a485c10f5a 0x120c37d86c10dfa 0x1e3203dc07b0e06 0x18723c6c3c30662)) (q (w 0x1ec37e83670856 0xe8c210407b8d82 0x1bfc08889a89253 0x18a24b1c4990dea) (w 0x140416f816782ce 0x138c4b1497989fa 0x14324b1c70506ce 0x15640c485270402)))) (q (q (q (w 0x26a636d86ff0b22 0x173c21d85250a81 0x14040d384b91352 0xbe449584cb09fa) (w 0x1bfc336836709c6 0x195431b84790dea 0x23343f986470f6a 0x258c38187051242)) (q (w 0x1ec36086fd0e0e 0x85e10b827c80f7 0x17722a0c4f90a8d 0xd244c480490aae) (w 0x622336c2b91362 0x142a4b1c5530b16 0x12b24d4c7f30c8e 0x25c403d49b5896a))) (q (q (w 0x8bc297407b8dfa 0x26e600880b6936f 0x231428149bb84ce 0x26f617a84dc918b) (w 0x21f643e838f1339 0x17a29ac5350a39 0x25d202fc4bd0292 0x10820a4c8551046)) (q (w 0xab24bac335065a 0x84c13f499d8662 0x27061b38612937f 0x179c2fb843b1309) (w 0xd9c15c87ad12b2 0x14b4108851e9387 0x10fc4c38166938b 0x270c4ac83d10a02))))) (q (q (q (q (w 0x18341b384e31382 0x17dc2f387b50c6e 0x25c437e41678f5a 0x18344b586fc92e3) (w 0xae44cf496b8f6a 0x269c4e14987855e 0x2704382805f0e06 0x141436d86f50dfe)) (q (w 0x179c3da86370dfa 0x10ac4c586f90f5a 0x1ec4b886fb12d6 0xfd42e4405f896a) (w 0x261c4c482a10bb6 0x141437a86ff098a 0x25e423487008543 0xa8438284e302ce))) (q (q (w 0x1b6c37a86ff06ce 0x195431b85b90a0a 0x1eb42fb85e70f6a 0x1be437e843f0876) (w 0x1bec4b5842b1316 0x17e02f807b12e2 0x24a203dc3a10a35 0x59e4a7893d054e)) (q (w 0x1f32150c2cb0959 0x1541ad46db8776 0x210c2eb82fe8dff 0xf1c1df87cc8e03) (w 0x1c161fb89608e07 0x11cc2d884f90529 0x15243da85c10c1a 0x14f22d8c6fd125a)))) (q (q (q (w 0x2586291892d84a2 0x109a0b3c30f02cd 0x2c160496b934a 0xd5a160c3db07b2) (w 0xc4c26f8971804a 0x1b6e1e186da92f3 0x15624c3c8df084d 0x3f24cfc1e903d6)) (q (w 0x86c10449a7813a 0x271e17a83569387 0x17362e686490a51 0x24ea324c32b11c1) (w 0xc4c1ab49c981a6 0x27361cd895a9397 0x852334c6691051 0x8142d149cf844a))) (q (q (w 0x17c42286f68b47 0x110c37d86a9019e 0x16c421586fd0862 0x16c61dd83a480bf) (w 0xab22c1c2c70b05 0xe3c1ed46a98666 0x21161c783d88df7 0x9224e8c2c50f09)) (q (w 0x167c10549d383f6 0x275617a86628b3f 0x136a475c43111d5 0xed410f49d7833e) (w 0x3640b281ab064a 0x44436141ab81b6 0xfc41578858843f 0xed622b83eb07de))))))) (q (q (q (q (q (q (w 0xa5242cc19d0509 0x137a40dc4311036 0x68414249d988fe 0x27763ea88d893b7) (w 0x277e14482870271 0x15124f0c0c10aad 0x154a4f1c2930442 0xa520efc1df03c2)) (q (w 0x30c2aa480d901a 0x279e12c829293cb 0xa12182c3050f35 0x26d24f4c281044a) (w 0xeec28d49b588ee 0x67414043c5878a 0xf1623f83c493d7 0xe824f6c05906b5))) (q (q (w 0x56c0ed49ef8776 0x141447e49f19192 0x25ec23f894491fb 0x844296851c928b) (w 0x1fb63f688a693e7 0x3ea4fac15103a5 0xab24fbc0bf08be 0x1dc3fb49f9858e)) (q (w 0x72407b851113c6 0x16743ee8643107e 0x190431b86390b82 0x137c460887311b2) (w 0xe1c09f8145010e 0x1bf41f687730906 0x10ac3c688d70852 0x1fec012802300b2)))) (q (q (q (w 0x12643b5876d0e6e 0xec3fe88470d9e 0x3de45a835306ba 0x1ff41f380230851) (w 0x4fe45a8351108e 0x14443b984590db1 0x1e2414885b90c86 0x934127825103f6)) (q (w 0x50c26f88b910e6 0x10a445f8483070e 0x154011805911ae 0xd4409d87fd004a) (w 0x211c45a82cb10de 0x102434f4145827e 0xc4445a435184ae 0x8c1ad46398ffa))) (q (q (w 0x1bf645a88470596 0x2ec069849d0d89 0xcc426b84271182 0x211c40183850666) (w 0x1264241805d0ffa 0x5140e5449d8a0a 0x230446c86410b3a 0xd4c1ab803b12f2)) (q (w 0x22d424c8483093a 0x127628286cf06ee 0x1bf440189190709 0x1ff445a88471052) (w 0x10a447188de9173 0x127436c49198842 0x22e44378919073e 0x22d4423887700ba))))) (q (q (q (q (w 0x7ec456449d8ffa 0x22b6270851f0a8e 0x7521a6c4db069a 0x236445f813b03ba) (w 0x1e4443f888b094a 0x195432d88730f86 0x230424088d30ca6 0x34c01486c5069a)) (q (w 0xfa443782af069e 0xf0c1e380bb0dfa 0xd7421084290856 0x22d43fe82ad0732) (w 0x22d41888877108e 0x22d41bd837d0ffa 0x22d402a8356869b 0x10a43fe434d869a))) (q (q (w 0xab41e18424869f 0xd3631c834c9173 0xd6c3c680230845 0xfa448cc31106a6) (w 0x1ff445a884710ee 0x27f6198838493f7 0xb141a6834f11be 0x218c42388b513f6)) (q (w 0x1ff418887fd116a 0x14943e4434f916a 0x132c28581850a4e 0x14f23e4c8890c86) (w 0x258428549ff8a46 0x18dc2e086430f3e 0x4640f688d90c82 0xddc15689b305da)))) (q (q (q (w 0x1ff43fd88b48c87 0x1b3c43b86430662 0xe641c3834d0ce6 0x211c3fe839f0db2) (w 0x190c18883528c87 0xe7c43988c1116a 0x190e1a788470ffa 0x1f24252813b0f8d)) (q (w 0x236445f86370f22 0xc1c18c81ed093a 0x134c15684b9096e 0x190c15782c507ce) (w 0x1b64439837709c6 0xd3c1c3839f0732 0x22d442388771182 0x1b4436386bf0ffa))) (q (q (w 0xd3e1a686730d9e 0xab424ec33312f1 0x135c4238877058a 0x23d2321c8b7116a) (w 0x137c0d88643110a 0xe7c1cc848309ae 0x22dc3fe88b5108e 0x23d43c683e88f3f)) (q (w 0x22b424147c78f9a 0x34c26f84db0d8a 0xcc415687030052 0x22dc21480bb0856) (w 0x1f3442387c7058a 0x237c43b87fd116a 0xd3c45b879f0852 0xd3e24c87fd116a)))))) (q (q (q (q (q (w 0x136c31b84e10a01 0x72c24287fb8f4a 0x1142456c2a103ce 0x109c1cc8335134a) (w 0x12cc24287c709b6 0x235c41488771212 0xd6c01287fd0dfa 0x1b5442382cb0c72)) (q (w 0x72a3e3c8b5069e 0xbb445647fb8ff6 0xd742138331055a 0xb2c1ad803b1052) (w 0xd34339887711ae 0x22fc01287fd0dfa 0xb2c31c835b00b2 0x22d41a786d5108e))) (q (q (w 0x19921a6c7c70276 0xd341cc86399232 0x21dc1a786d50596 0xd363fe88b5108e) (w 0x21dc3fe82cb0c71 0x237a1a7c8b5108e 0x239421086398662 0x1ff445a86fd8606)) (q (w 0x1c9c27089528f8f 0x7ec01480d309b6 0x235c215851f0176 0x1ff445b87cd0e06) (w 0x27ec16287c7055a 0x116443b8847116a 0x194c4314703869a 0x1f1c15687030902)))) (q (q (q (w 0xb141a787fd10ee 0x1c0e42388b513f6 0x1f1e29e83c710c5 0x4fc1ab835d0c25) (w 0x12d424f87910c6e 0x21cc46082af0f8e 0xc441a7886f0e06 0xfac3fe88b513f6)) (q (w 0x224a09fc8470802 0x111c35a88d3020a 0x1ff445a88630856 0x4fc128834d08b2) (w 0x16d426f413f9182 0x120c3fe813f116e 0xab209fc34f0e06 0x27ec162813f0dfa))) (q (q (w 0x22d43fe8877108e 0x22d43fc87fc827f 0x246c2dc88f0869f 0x12e425b88bf0f92) (w 0x22d427184d30fc6 0xe1c373876b0e6e 0x1ff409f839f0ee6 0xc641a68459108e)) (q (w 0x1c9c35a810310de 0x109c05d80d3019e 0x120c32188c110e6 0xd3c15782cb10de) (w 0x22d41ae837b0d06 0x4fc1cc82ad073e 0x116443b87fd108e 0x1ff445a8987069a))))) (q (q (q (q (w 0xd3c16287f8869f 0xd3e3fe8847116a 0xd3a269c8c3114d 0xd3e3fe88b50622) (w 0x72a2dac0551169 0x22fc311859d0f0e 0x16d40a28059094a 0xd4c1ab82af0076)) (q (w 0x20a4437879f10e6 0xe7c1a68459116a 0x4fc1a7841d108e 0x3dc41c41458ffa) (w 0xd7446c810d0c82 0x22fc0208787058a 0x10743c7837d0d06 0xd3c19882ad116a))) (q (q (w 0x1ff40a288770732 0x1e7c460886f108e 0x3de1a68459027e 0x2424242813b0ff5) (w 0x3dc176835d095a 0x10741cf878f004a 0x22fc0208787058a 0xcc4156837d0d06)) (q (w 0x211c09f8399069e 0x22d40a288770ffa 0xb144f6834d08b2 0x10740a28331055a) (w 0x1ff409f8399069e 0x3de43b8847116a 0x4fe0d982250519 0x10a421383bd1339)))) (q (q (q (w 0x8521a6c2e3028b 0xd3e290851b0452 0x14822dac7d306b1 0x8a42904643873e) (w 0x148237ec39f0a36 0x1c0e1cf86fd042a 0x22e23c3c19b1329 0xfbc1f588e505ca)) (q (w 0x7b44ee82948f23 0x1f1e0aa824c8f3f 0x12b4259817102ad 0xd461a887128f93) (w 0x12ca3e9c33509e5 0xabc25247e38596 0xd6c1a683568ff3 0x1fee16482ac869b))) (q (q (w 0x92a3fec2cb0f91 0x564097816d0432 0x138426d4839935e 0x162c2a9484785ea) (w 0x143e322850e90c7 0x8ea437c59d038d 0xa843bb4873840a 0x18f243bc4910926)) (q (w 0x16d448e463d83ca 0x71a2dac2cb11ba 0x6fc13745938b26 0x130e261853c837f) (w 0xfb2449c1b909e5 0xef421348ad8592 0x271a45ac4f50746 0x4ec4e948b786ba))))))))) (q (q (q (q (q (q (q (q (w 0x16742b181c704de 0x22fe1de83a29173 0x9ba460c1430edd 0x11e4286491983fa) (w 0x136419684de9237 0x114026867292a7 0x1b24020867c92f3 0x20243a2498792f2)) (q (w 0xae41a4499d8e8e 0x274e1b58502938f 0x1c4a4eec04d0f65 0x2741ed48c19182) (w 0x2806046879c93f7 0xd1a501c9050d9d 0x224c1404a0586ce 0x14f2449c95309b2))) (q (q (w 0x1522503c2eb05da 0x26ac3c548d191a2 0x137c26c82f509c2 0x15542c749ab86ce) (w 0x8c0eb4a098312 0x4e2506c2811417 0x264c1664a0f8da6 0x284623f84ae9327)) (q (w 0x284e0b9816d03a5 0xe8250ac2af0965 0x231c1404a17877a 0x5b40e84a19831e) (w 0x10cc3564a1b82e6 0xbec1a244338e4e 0xabc4988602943b 0x110c3594603882a)))) (q (q (q (w 0x11e438c49318862 0x288601388d6943f 0x220a483c523120d 0x138c36b48839262) (w 0x289605183ea9447 0x66c513c05303ad 0x1b344c686a49453 0x28ae21584310886)) (q (w 0xe061c082a30705 0x11ca1c1c0f70f69 0x23342654a2d86ce 0x16742fc4a2f9242) (w 0x28c617d84188bf3 0x25da519c0d10849 0x138c4894a35859e 0x23ae07b88ea9227))) (q (q (w 0x1b3251bc1870995 0xb943d14a398862 0x11fc24e42f185e2 0xc4c4a2831312f6) (w 0x251625f84ae893b 0x72a51dc3150741 0x7944d54a3d8b36 0x77403449ab8d9e)) (q (w 0x28fe0e681c7130e 0x19cc4bc836b0691 0x26ac360497980d2 0x22cc36482af03ae) (w 0x11fc0cc84d9036a 0x254436249ab893a 0x254c515817f0342 0x180427986cf09c2))))) (q (q (q (q (w 0x254623f81fb1356 0x5bc4bc859b147d 0x283c44286c102d6 0x5fc0d8819f003e) (w 0x28ea360c13b0d92 0x137c4a982ad0592 0x254433085210da6 0x3dc360497988fe)) (q (w 0x25ec459849d055e 0x283c25f84af005a 0x147429689790332 0x283a24ec47f12a2) (w 0x67c0cc87c90be6 0x1e8c23f84b302e2 0xbd450146c1893a 0xe74366838709be))) (q (q (w 0x12f4156852b0a36 0x1b044a9849d0f46 0xd5a24ec6d308fe 0x1f2c40746c1861e) (w 0xfdc3a147a388f2 0x940e947cb8d32 0x20160cf880492a3 0x1b624a8c95103b1)) (q (w 0x5c40ec4979893a 0xac4314417182ee 0x532314c48b0532 0x189c2c385810002) (w 0x122c0b184bb0c4a 0x58e17480168003 0x200433981190d9d 0x18961b3870c8b0f)))) (q (q (q (w 0x27ba400c07d0171 0xf1c4db49ab87c6 0x18662498618936f 0x1bea4fdc46313f5) (w 0x12442e846fb88b6 0x182e22e860a8ba3 0x239a333c4650ccd 0x11541e848e788ba)) (q (w 0x117e22f87f487a3 0x269a3fac4631361 0x11643d649a788c6 0x173624785cc9363) (w 0x21f2380c29b0e01 0x494504487d88ba 0x18a615c86289407 0x214a328c2a30ca1))) (q (q (w 0x1234276485388ca 0x206e229881a89db 0x1762231c4631101 0x119433645d988ca) (w 0x115622a87048cdb 0x281222dc45b1089 0x115c516470588ae 0x220622b8958908b)) (q (w 0x1422b2c45d0ac9 0x10922b5c5510ad6 0x11e425049598856 0x2816112824a8943) (w 0x282624884950c01 0x28ae307883f11a5 0x120a516c0291415 0x18ac25d4a3b8a32)))))) (q (q (q (q (q (w 0x1a0c1b587468c57 0x29061078484947f 0x290e26c895309e5 0x1f6a259c9930965) (w 0x146421449938626 0x1bec3aa4a45890a 0x133a523c7730ebe 0x2841254a4985f6)) (q (w 0x29361c7850a9497 0x4e220ec41d07d1 0x83409c4a4f8922 0x294e1df852e94a3) (w 0x211252ac39f0a35 0x22c2ab4a2b9456 0x2966068842694af 0x136a52dc31509e9))) (q (q (w 0xa241404a5d8fa6 0x18b446c4a5f94a2 0x297c142462d91a6 0xa1c106827a94bf) (w 0x29864cf85ce84f7 0xfac1f782e511c1 0x84c106852e91c3 0xa1401188c68a5f)) (q (w 0x9ee066827a94c7 0x136213eca6304f9 0x19ca531ca43036a 0x5541244a6583ce) (w 0x25661c3895894cf 0x241e20b89070a89 0x1eb43da85ad0caa 0x29ae15c86c894d3)))) (q (q (q (w 0x1b5a4c2c2b91309 0x8f224ec6d9093a 0x984527423d840a 0x255c4934a6d84ba) (w 0xa401688d692af 0x29c63a5813894df 0x29ce3a681430e19 0x1d7a53ac0bd0d65)) (q (w 0x29d253bc74705f6 0x23434d4a75818a 0x61c38d469b813a 0x2fc3564a798e12) (w 0x1a4c047870e94f7 0x1db409c469b8d36 0x1dde3bb81388e1f 0x166e0e4859b068d))) (q (q (w 0x1e42437c86f0a91 0xbac3c24791873e 0x1341a54a7d85c6 0x27411f4a7f8572) (w 0x137c51d82849503 0x28ee27a80d30342 0xa52541c533124d 0x4241494a8583ca)) (q (w 0x80c1204a8784ae 0x2a2e0c5826e9513 0x4aa19cc33909e5 0x2a3624781610442) (w 0x2a3e132825d0145 0x21ea548c04d0e8d 0xe42254a93809a 0x291a01cc0e901ca))))) (q (q (q (q (w 0x5d40f94a478bee 0x147a0bac06b00ce 0x6d40354a958426 0x135c3ad4a978376) (w 0xbd423b84e1098e 0x1d0c328894e898f 0x1b2a328c35d06ce 0x170414a8a998222)) (q (w 0x2a6e3aa80f70a92 0x290c53181b91419 0x192a506c19d09b2 0x3dc2a44a9d933e) (w 0x1efa550c5c1153f 0x15063da86550a82 0xb5c468820109d9 0x131c26c878b02fe))) (q (q (w 0x11dc371873309c2 0x3dc407881d0eaa 0x24ac24d858c898f 0x59c3a184c709fa) (w 0x21fc3ab87330eba 0x194407b880f103a 0x12643aa875b0ea6 0x86c545416788ee)) (q (w 0x11f430d8591133e 0x19443e081670a0a 0x10c421f843b0ea6 0x1d5c2a485630a82) (w 0x7a407b84990dc6 0xa4c506872303d6 0x1be43aa8a991542 0x11dc3ad8a9b03ca)))) (q (q (q (w 0x10ec11085cc82cf 0x234c2a18293087e 0x10ec2e7449b89c6 0x24ac24d44c7887e) (w 0x1ed42dc86370caa 0x2a74294449b89c6 0x2a6424d46518442 0x3dc399816708f2)) (q (w 0x5fc52141678eaa 0x1ed618a84de8937 0x1be254ec18d038d 0x2a2a551ca0d03ca) (w 0x2a64149821b0b5e 0x1d540f281e9133e 0x1644371875701ee 0x186c54d8aa10b5f))) (q (q (w 0x1c8a0b3c16708f6 0x1d6c23b81671546 0x14144b241679536 0x244c16f87c09547) (w 0x8844cf84c706e2 0x2a6446985430526 0xe0c07b87550caa 0x138c37187570e66)) (q (w 0x1b8e3aa8a99052a 0x1b8a552c15512a1 0x59e0b386e39542 0x246213ec19b04f9) (w 0xac4494aa782fe 0x2aae1ce82ac9553 0x1b02556c19f0b09 0xddc3a1867f00ae))))))) (q (q (q (q (q (q (w 0xa42557c35d06ce 0xec1ac4ab184a2 0x2ad602a89ca9567 0xc143e68aab0eb9) (w 0x262429f87430bde 0x1f0416f82d709fa 0x17742f88aaf05a6 0x10ec2d787530b9e)) (q (w 0x19142158431087e 0x150443f881d0b82 0x1ccc40785491242 0x19fc0b387590eae) (w 0x1d5454c80f703da 0x1d6c54d81e50df2 0x1c8c0ce8a2682cf 0x79437c81dd02ce))) (q (q (w 0x1d6c54d81ed0cfe 0x13f60cf81d682cf 0x20ea0b3c6e302cd 0x230c265454180a6) (w 0x17be21884728b5f 0xb0a33fc05903ad 0x28ea161c5570ba6 0x1544c946e3862a)) (q (w 0x1c8e0a889448df3 0x18123aac4e3145d 0x127a3acc4590222 0x19841d0475d85ae) (w 0x216c48346618a42 0x4ec0e8483b907e 0x17be1bb85ee920f 0x7524a2c0990a95)))) (q (q (q (w 0xb6c2e241d582fe 0xc941dc806f000a 0x3e423884730a8a 0x195406d80d901f6) (w 0x1f0c2b88561102e 0x2f422182710b66 0x10c42d2406f88b2 0x298206cc459018a)) (q (w 0x8142fa40db86da 0x1e3c4fe8356864b 0x27f60f2886c8773 0x2512513c0c10a95) (w 0x61c46849458126 0x28ee0c081c6945f 0x722530c69b0d95 0x31441d47eb8fd6))) (q (q (w 0x11fc2594a998862 0x22cc014834c9537 0x20c454c4aab89be 0x17ec1fe4a99818a) (w 0x6d426d4aaf8b02 0x61c1374ab7835a 0x9bc03b89c29573 0xd8c1a249c384e6)) (q (w 0x17742e783010566 0x2a2e1008a8a9577 0x9c255ec591133e 0x15cc3e187970fde) (w 0x2afe06282950b72 0xd52560c4790a21 0x8ac1244ac385ea 0xacc24f4ac5844a))))) (q (q (q (q (w 0x232e17d88ca958f 0x1c42564c14f12c9 0x16841054acb9012 0x16860cd89988417) (w 0x32e2a8856d0195 0x2b3614c829d07bd 0x82e09380770415 0x204a567c4310a89)) (q (w 0xae44544ad18082 0x2b56129855295a7 0x2b4256bc0490195 0x1043384ad183c6) (w 0xddc1b3867c95b3 0x2b7625f84b095b7 0x18d256fc3c70a5d 0x7bc0eb46358862))) (q (q (w 0x1a3a571c18f15c3 0x2461e7869b0122 0x762572c04d01f9 0x105a573c1f1029e) (w 0x20da574c5ad07a6 0xabc22d48378286 0x1eb4574893295d7 0xd9c3e04ae99202)) (q (w 0x78c02288a095db 0x259e0f2896695df 0x2112578c31509b5 0x1a02579c9670c7e) (w 0x10f42e74af58862 0x314574443d8882 0x50c51e89c68883 0x2ba60fd85f4947b)))) (q (q (q (w 0x1d4e3a9809d0e21 0x106257bc0c30b89 0x24843df885b0636 0x6541404af9885e) (w 0x2bf6062870895f7 0x39a57fc02b0675 0x26e2580c44700fe 0x1f405a49b984be)) (q (w 0x2c1616e85cc9607 0x2852583c03100cd 0x5b42574a1588ee 0x2bfe57f80ea9613) (w 0x31e2a8856d018d 0xe3c482456d80f2 0x2c3615c84a49617 0x2c3e1448287141d))) (q (q (w 0x29c2588c4e30e9d 0x2d2589c6b1050e 0x283a58ac40b00fe 0x144258bc26504ce) (w 0x2c1a58cc205071e 0x5bc0ac4b1b8026 0x2c76218876682b3 0x6de14581b701cd)) (q (w 0x6fe10281bf10e5 0x4e2439c38b0b89 0x50c2504b1f835a 0xbec05f88528943) (w 0x2c86083891690a7 0x7de0bf84e103ed 0x2c8e08881170d1d 0x25ea592c2af0961)))))) (q (q (q (q (q (w 0x19e24bdc9d90362 0x110c3584b278082 0x259656289649653 0x20a595cb110a8d) (w 0x2cb607280eb0792 0x19e2597c32b005d 0x3e40208681018a 0x33c2114b3181fa)) (q (w 0x1bfe18986fe8847 0xfb2599c88509b5 0x8a410c4b358596 0x10ce2198724966f) (w 0x1c921f2c3e511d1 0x236259cc6ad017e 0x1e5c3594b3b86ee 0x138c4a44b3d922e))) (q (q (w 0x2cfe1bb86709293 0x13c42778333152d 0x1ac177801889df 0x6ec19c401980ca) (w 0xbbe0918a8c8377 0x24219cc1ef0a81 0x11844e340918466 0x271e22e8a1c8a83)) (q (w 0x29fa50ec4591641 0x11945494a7f88c2 0x255e1068956951b 0x28122f7c4530bdd) (w 0x122c3154a058456 0x258e09289628c57 0x214a549c10d15a1 0x11642d241038206)))) (q (q (q (w 0x1be083806e88b3 0x27722d2c1270c61 0x114c54c446588ca 0x117622e8a308c63) (w 0x2aea229c4530c69 0x11844c2445788ae 0x18d601388b488c3 0x1dc20d8c1b10271)) (q (w 0x29ac36a485389c6 0xdae1b58540930b 0x290a4eecacd0e65 0x1644c94a318372) (w 0x255615789549487 0x9ca15fc5d3057d 0x4bc56445d382fe 0x1ffe3ff86d694d7))) (q (q (w 0x4e254bc10f089d 0x2ccc4e5418f831e 0xb40eb49cb8626 0x75c5058a209533) (w 0x14c27e4a2194de 0x71e0f281c69577 0x2212564c1170d29 0x75c26d8357036a)) (q (w 0x2b360cf831300b2 0x13b2568c3c70a3d 0x25aa590c6ed0e7e 0x5fc4504b33819e) (w 0x3343524b41850a 0x164e2c982949687 0x1c0241cc5051071 0x2d1620c8417075e))))) (q (q (q (q (w 0x1a923dac19f0f69 0x1b225a3c1130222 0x44436a4b498222 0x2d3600980669697) (w 0x1f6a076c22701d9 0x4a42884b4f861e 0xb44b84b51824e 0x22cc53181d692e3)) (q (w 0x2b061c78ac094c7 0x2d4e36485650dad 0x22d2531c19f14c5 0x282a5aac281005a) (w 0x8c3ed4b5783ba 0x10ac2104b598056 0x1b5c22e86c896b7 0x2d7e0668b4696bb))) (q (q (w 0x1b4a5b0c6530895 0xe4c43946d38222 0x18c6412863090e7 0x16cc14987cf04e1) (w 0xc3c1a645b38b7e 0x76c0b9818e8b7f 0x66c14247cf83b2 0x22d606988b496c7)) (q (w 0xcb6153832d1251 0x24a618580d3084d 0x20ba5b2c1e50395 0x79427f4b6783ca) (w 0x2dae18888b496d3 0x136a048c09114c1 0x138c5904a6192e2 0x1fee3fd87849643)))) (q (q (q (w 0xc5a5b6c19b13e1 0x234c3b34b6f8656 0x20fc42d841716e3 0x2d4c3664b7381ee) (w 0x3dc062841696a7 0x2d265a4874696eb 0x8225bbc1110ee1 0x444366420980e6)) (q (w 0x2dee5bb86d696f3 0x1eba436c0f710d9 0x2df622e87af81ee 0x1eea346c1090d19) (w 0x3dc48047bb81ee 0x116022859a96ff 0x29a607b8ae914d1 0x3dc543808d0f29))) (q (q (w 0x20c6418883a8f2b 0x2a1e15182a50895 0x29a2574c1dd10d9 0x2de43af4a69818a) (w 0x11fc19a8b609703 0x1f0c41845ff8bfe 0x1b5a418c5b90b76 0x10ac534842b0f76)) (q (w 0x2dc632b8b7096c3 0xfa442a82af138d 0x159446983870caa 0x3dc4184b8386ce) (w 0x2e1630788449063 0x1b225c3c5ff16c1 0xb7c5634a6994d2 0x5fc137821d0b9a)))))))) (q (q (q (q (q (q (q (w 0xecc26b84db08ee 0xbdc19a888108a6 0x1b5436386cf05ea 0xef45ba84150896) (w 0x257c07b842b070e 0x236c5b08a8714d2 0x24843f9856310b6 0x14142158b870a92)) (q (w 0xabc4da454981ee 0x21fc4e384c91382 0x195432d88551112 0xbec46984e306ce) (w 0x26d61318a4a8cb7 0x1efa525c6310ae9 0x10ac5bc87bf81ee 0x15243a2875f06ce))) (q (q (w 0x52607b81488a93 0x2052346c1050d19 0x1d1c34c8b2b022e 0x2204429481581ee) (w 0x3dc490883f0a8e 0x102440a83f10856 0x2056215854907e2 0x7740f2880500bd)) (q (w 0x3140848831052a 0x10ac3af86cf0d3e 0x10241e1844b066a 0x2c8c480483181ee) (w 0x10ac20488151062 0x152607b854907e2 0x1d1240ac4e31195 0xbec453483186ce)))) (q (q (q (w 0x1b24086867c9197 0x21140a4860c9203 0x1ad408286ce94d3 0xd9c3644ac7968e) (w 0x2d860f28290968f 0x2caa302c0f70c09 0x1fb232bc0f70cae 0x25242b288cd0a46)) (q (w 0x234a3f6c2fb1242 0x136a44ac8cb112a 0x10ac5b849498342 0x1fb607b87ec96e3) (w 0x19da5bcc8211509 0x63a5c3c6870286 0xef4568418f8422 0x166607b859895a3))) (q (q (w 0x105422e803f0ad9 0x183442a8823068e 0x3dc17d836908e6 0x117608886c4807f) (w 0x1b1c35f803f0ce5 0x63c13f403f8dae 0xe1c301418f8502 0x15b607b83eb07da)) (q (w 0x180e3f28029137d 0x1dc222ec45d0e4d 0x26ac29a47e58aca 0x1cbc32d87268a6b) (w 0x7a44b149ab8e42 0xa4c14a84cb04a6 0x19540af85c11112 0xa245958a4f0cbe))))) (q (q (q (q (w 0x11dc0de89c50b42 0x26fe588874f0e92 0xa1432a817f0a99 0x14642d080dd1656) (w 0x2c443868b49137e 0x10ac4d584770e9e 0x225644a87708a9b 0xec29187cf0a79)) (q (w 0x1f7441f80fd159e 0x1b5c42286150c1e 0x3dc2488a6905f6 0x99c00880b88f9f) (w 0x1f3c2c38b23137f 0xa2406f8a4f112a 0x168425584a701c2 0x27141f583e9010e))) (q (q (w 0x2d8a3e7c4770856 0x29a628c85a101ba 0x26ac53487cf0a99 0x95c268454d8856) (w 0x1d1c3868699022e 0x2b6c1da44d181ee 0x2c8c01781f10076 0x4e444a89f50146)) (q (w 0x1684144827701ba 0x14c419b851f09a2 0x15341f884091366 0x29a44e2849108ee) (w 0x2682268c42b1356 0x134454a81550a66 0x134621589ab14d2 0x15363a78b110995)))) (q (q (q (w 0x4e20a8c15115b9 0xaa42d082890e46 0x134432989f30896 0x2dbc2a4842b1356) (w 0xd9c31644d1889a 0x1cbc393805f03ca 0x28923e7c0f70e42 0x213428a853d04ce)) (q (w 0x26640ca89c5149e 0x1f3c1f484a70c06 0x10ac2a4844d09a2 0x45c40c863c9333) (w 0x3dc3a3870d0d32 0x232c44887e69033 0x1a8a448c77106a2 0x2224524871b0c7a))) (q (q (w 0x11c430a860d0b82 0x2cb40bf81011122 0xfc423b80cd0502 0x288c579488981ee) (w 0x17c44488189123 0xfc44e2842b0c06 0x12444d983370812 0x13443e7899901ee)) (q (w 0x22262158549089a 0x151a465c0cd04fd 0x14644654999907e 0x113426887cf1112) (w 0x2a12444c42b0a92 0x2cac32f85c11692 0x261c45046f78dee 0x5fc012817503ca)))))) (q (q (q (q (q (w 0x146422582850662 0x15243e78a25077a 0x11dc44a8b2300be 0x2d02465c0f70856) (w 0x440f28587130e 0x99c29e80b90a2a 0x1bdc25f805f1196 0x3dc21585490f9e)) (q (w 0x29b40a982489197 0x1f3c46589ab8426 0x1852465c42b0a92 0x27d6591847116ce) (w 0x102440c889501ee 0x38c06e88cb07e2 0x26ac02f80df01c2 0x22241448287149e))) (q (q (w 0x152422684770f9e 0x1f3e07b84d10856 0x18dc56484090291 0xd9c27188d915e6) (w 0x1c9c02f82fb03ca 0x52607b87210e5e 0x1bda40ccb7911a5 0x28fc02248898856)) (q (w 0x3dc3b8868305f6 0x11408d8174808b 0x28c0bf8025032a 0x17c0f280cd0502) (w 0xbec026856d01ee 0x3dc02f87710d9e 0x145c584853c808b 0xfa2b6c4bf144a)))) (q (q (q (w 0x21c0f28587151a 0x5ac0b783eb11f2 0x14f425785170276 0x4e425f856d04ce) (w 0x9fc1408025032a 0xaa406b842b019a 0xcdc198804513e6 0x17c21581491112)) (q (w 0x10ac0a4860301ee 0x161c4df8a24807f 0x1c3c2b28819070e 0x11607b805f0ee2) (w 0x2bbc0ba8b830d11 0x16a28bc17f004a 0xa14017856d137e 0x5d42c385168adb))) (q (q (w 0x11409c856d004a 0xa2407b805f13e6 0x1142be8138808b 0x38406f828913e6) (w 0xaa4444803f01ba 0x10ac0a483370662 0x7940268a00807f 0x1c4c1a886cf0d3e)) (q (w 0x1b3c34f810901ee 0x10241f8805f13ea 0x23ea022c0f70dee 0xfc02282130a6a) (w 0x1f3c329844b0292 0x11342a4842b09a2 0x3dc5b8403f96de 0x1dc201fc03f008b))))) (q (q (q (q (w 0x3761f887ed1102 0x15945bb83670c3d 0x257c1c387e516a6 0xfc32b8a8701ba) (w 0x1b1201fc0450856 0x11639383670c3a 0x3761de83c312bd 0x52615482ab0895)) (q (w 0x152421580450e41 0xcac19a894901ee 0xfc2ff80dd0896 0x3dc3f9403f950e) (w 0x87e10f8712808b 0x1b3a155c0f70cb1 0x1ad43b886830206 0x37451a41038ebe))) (q (q (w 0x3dc07c40dd807e 0x3f607b80fc81f3 0x11d2195c0f707b1 0x3dc238433781ee) (w 0x3ee07b80fa8787 0x106207fc0f701fd 0x3dc20b43d981ee 0x105607b8414882f)) (q (w 0x11ba20cc0f708e5 0x3dc1ee444d81ee 0xf7e07b83de87bb 0x106a1edc0f707b5) (w 0x3dc1a3441b81ee 0xd2607b8348868f 0xd2a1a2c0f70689 0x3dc409434b81ee)))) (q (q (q (w 0x11c607b87b288df 0x1e72239c0f710f5 0x3dc227447581ee 0x134607b8916889f) (w 0x250a28bc0f70fd1 0x3dc490453581ee 0x15b607b87ac8a93 0x26222ffc0f7101d)) (q (w 0x3dc4c0461d81ee 0x195e07b894c8c3f 0x25fa32cc0f71265 0x3dc32e46f781ee) (w 0x163607b858c8cbb 0xb0202fc0f700bd 0x3dc3e042c181ee 0x1eb607b88d08f3b))) (q (q (w 0x1e8a3d9c0f71225 0x3dc4d447a381ee 0x166e07b859a8f83 0x1d522fac0f70be9) (w 0x3dc517475581ee 0x18ee07b863a8f9f 0x20ea3f2c0f713f9 0x3dc43747e981ee)) (q (w 0x110607b84408fdb 0x28f23f9c0f7106d 0x3dc57c480f81ee 0x20de07b89409027) (w 0x24d241dc0f71525 0x3dc192486f81ee 0x21ee07b8b3c864b 0x251a444c0f71661))))))) (q (q (q (q (q (q (w 0x3dc4ee489581ee 0x234607b898e9197 0x2d1247cc0f715d9 0x3dc3d8491381ee) (w 0x245e07b8ae48f63 0x239a07bc0f7152d 0x75c02f48e78f5e 0x24ce2fb83dc9243)) (q (w 0x24634d80910d85 0xf7a49ac1d900bd 0x1e5c53d45778aee 0x10c07e494181f2) (w 0x251e18188289287 0x10624a4c9550691 0xc407347ab8f56 0xfe41fd85ce929b))) (q (q (w 0x2556157834887f3 0x7744bfcaa500bd 0xd624c0c295150a 0x10bc20c498980aa) (w 0x8a4529498f86be 0x234a114c24b07d6 0x217c38249a98856 0x26fe05e80fa9357)) (q (w 0x297a4eec0890aad 0x5cc53549f581a2 0x1fae3f580fc93fb 0x28062b9860d066d) (w 0x1712512c91706ce 0x1062517c3ad00f2 0x5a43154a3590ae 0x8a6114853c947b)))) (q (q (q (w 0x155409582530521 0x72409e81410302 0x4ae2e0859d0396 0x2e236cc1110db1) (w 0x2a7a534c0e70f1a 0x2a3607f8a7b8fba 0x2c1a549c33309b5 0x1b643b94a9580aa)) (q (w 0x2a5e55082908db3 0x2a8619d802700d5 0x18da564c83f0a91 0x28b402f4add8706) (w 0x2bb60ee81e515cb 0x195a222c6090889 0x215c1a44609830e 0x23d242bc367066e))) (q (q (w 0xd1a577c2eb05ca 0xaaa2efc8d90bbe 0xe3c20d4af3871e 0x23fe47f841a95f3) (w 0x3ea2fcc5f907bd 0x4e2584c5e90fba 0x2b0a598c26704ca 0x1640174ac38076)) (q (w 0x2cf618888df12e2 0x22d25a0c1db00bd 0x217c33348b5805a 0x2c241a34667868e) (w 0x22d645a81a29613 0x3ea4cbc383132d 0xe3c20b4b458082 0x2dbe01d847096a7))))) (q (q (q (q (w 0x19625b8c38f07bd 0x9444cb4b778176 0x21ec4a0872496f3 0x1a7c43c879490f7) (w 0x29ec43d47958e26 0x2506323804490f3 0x140a5c1c42b0831 0xb8c2564b8995ba)) (q (w 0x17dc2b64b8b815e 0x2e3e4a08510971b 0x1fa25c8c2050a2d 0x64c57047e98872) (w 0x2e4e5c683de95c3 0x19625cacb110a69 0x7944cb4b97813a 0x143e28785489733))) (q (q (w 0x10dc21a8af70835 0x159415d82b110b6 0xaee17d85d90a92 0x2bde24784890f81) (w 0x2e6e0928129099d 0x176457b82990575 0x15244668b9b071e 0x13407f42bb85f6)) (q (w 0x3fc1a183de95ef 0xbec2ef4b9b8836 0x2e7640e85fe8bbf 0xf0a5cfc2510c09) (w 0x1e4c07c4ba18862 0x4bc09981f28f27 0x2e8e46185fe83e7 0x3ea29ac4e30a69)))) (q (q (q (w 0x56c0e94ba58ae6 0xd6418189f8974f 0x10624fcc7d706ae 0xd9c19b4ba986ee) (w 0x2cee0f68b3a9757 0x1efa5d6c30914b1 0xbec20d4baf8862 0x1c3438d838f1763)) (q (w 0x2b242a34bb38e22 0x2ed607e86c29593 0x2ede1f983f50b9d 0x182a333c0430ccd) (w 0x110c3df460b973a 0x2eee0f6886c9773 0xae4499c9330ad9 0xdbc1b98842977b))) (q (q (w 0xd64172864886df 0x41414942e586ae 0x2f06086886c977f 0x66c50d80230509) (w 0x76c02981f89437 0x1e4c1494bc392a2 0x2f16082886c8f27 0x1b32267cba3099d)) (q (w 0x2e8e22d83dd0ea6 0x166609d85990395 0x2ac61c185b91561 0x17a5e3c85900bd) (w 0x257454f4bc98fca 0x2f2e0bf87ac92bb 0x299232bc2050cad 0x16743ee81c901fa)))))) (q (q (q (q (q (w 0x209e413864e979b 0x1cfa175c2eb0709 0x2f3e14d829f0992 0xf741ef83ab072d) (w 0x150c1db852897a3 0x14a61c186551592 0x117a3eac7d512cd 0x3d4138445f94f6)) (q (w 0x145c5138ad497a7 0x158c2d28bd30cb2 0x67c26f4bd3953e 0xc3c5554bd58626) (w 0x25564aa83ec9557 0x1f7a3eac7d51509 0x2f5e0ce81d702d6 0x11ca5ecc04d0695))) (q (q (w 0x15dc4d344738082 0x22942144bdb813a 0x43443748a5884e 0x161c574895090df) (w 0x18ea5eec24700a6 0x274c3394bdf86ce 0x1d34560874293a7 0x1d0e3a287510e9e)) (q (w 0x2c8c34f81090d9d 0x21d643a876e9583 0x208614a8821159d 0x2b3e36784650e8d) (w 0x2f8636b89c10d91 0xf6a5f1c3f70cdd 0x1144198b7f12b2 0x2f960f288d892b3)))) (q (q (q (w 0x1b225b8c2b916e1 0xca454949d393a6 0x26cc34880a49527 0x246e48d876697cf) (w 0x21ae5de886b07b5 0x59a5f4c85316d1 0x17dc323874310d6 0x258a3a1c56d008a)) (q (w 0xf8c27a44e789ce 0x1b3a435c0d316aa 0x217c5ec49639472 0x794410485f922e) (w 0x2d5636786cd122f 0x11943a389170e89 0x2434291808716aa 0x84c56f820d14a6))) (q (q (w 0x161c066894c922f 0x76a529c101158e 0x2d56123819b17ba 0x14bc29e4bdd9792) (w 0x2fae121807f015a 0x20c1e584010a79 0x90c1068beb014a 0x15045a58be897d7)) (q (w 0x15b41c185e70c6e 0xdfc153897702ce 0xb3c036889306ba 0x12fc0bd81770906) (w 0x124c29b8a5f0982 0x109c5298beb096a 0x9c01d805f0426 0x2d5402d801b0046))))) (q (q (q (q (w 0x2f745a48ac70202 0x2e406e80a480b7 0x130425f817b12d6 0x8b4249853714be) (w 0x18d43a14bed8502 0x28456046358046 0x12c424188930c6a 0x2fb429e83f107ca)) (q (w 0x404563805b136e 0x9c011828117ba 0x90c043821303f6 0x1924017405b848e) (w 0x2c8c52980e30eda 0x10c43a240e3958e 0xa0407187e48c6b 0x2c8e02686d481c7))) (q (q (w 0x3345f6cac70fc9 0x1014200808301c6 0x22bc3a140e38142 0x1db25f7c48301a6) (w 0x2fc63f286d38da6 0x1d0c21284f50c92 0x10341d18bef1126 0x120c07180a50816)) (q (w 0x21c1f883e50962 0xf2c52940e380be 0x17c56f852f122e 0x5dc03243cb96aa) (w 0x33452f803102f6 0x124c0808ac70b0e 0x28fa297cbc907cb 0x2d54297491795b6)))) (q (q (q (w 0x38c29e452f80b6 0x84c0fd805b0a5e 0x2d541238243041a 0x1fac507405b8796) (w 0x7944c3801502fa 0x5602f858703ea 0x1b2436789631121 0x38c232899c81c7)) (q (w 0x40401c8ac681c7 0x1004041801501c6 0x21ac3a180a1080a 0x21c29e84af07e2) (w 0x161a00ac48500be 0x1efa01cc10100ca 0x294567811b1262 0x5141bf82a712ee))) (q (q (w 0x21c447806906ba 0xb3c016801f004a 0x1fac32089d281c7 0x38c0f28987179a) (w 0x12fc0bd81770072 0x124c29b81390982 0x7c0168015096a 0x9dc13c81950342)) (q (w 0xf2c02d817f004a 0x84c0fd8b5500be 0x91c1218087041a 0x16e4b187be802b) (w 0x33444140e38d9e 0xc41c2417b81a6 0x1e3c1ab802f006e 0x5243c6853c82fb)))))))))) (q (q (q (q (q (w 0x2fac1888a53136e 0xa241f2817d02ea 0x2d54121821304ee 0x5402a80cd0202) (w 0x2f7456385870062 0xf2445a844a8293 0x6544b883310142 0x266c0758b2d01ca)) (q (w 0x33401881490502 0x2f740808ac70b0e 0x54106821316aa 0x23741898484802b) (w 0xcc00c41498fc6 0x5f60ce84d88033 0x11020fac1e50a05 0x7bc02f420d8862))) (q (q (w 0x9de16e8a3c8487 0x9e60b688970271 0xe16014886516b1 0xf2609c814f12a1) (w 0xf2e1ad832906b1 0x234a1f2c82709a1 0x2ec07344659106 0x19643f785f48983)) (q (w 0x1d0e02b83588a5f 0x932254c4a90c31 0x9f409c4015802a 0x1d2c109855f04ba) (w 0x79455847eb82da 0x914109883d00be 0x21445ca47eb8fd6 0x148c30181950372)))) (q (q (q (w 0x29c4117884c8fdf 0x1fbe0a982130fde 0x15360e3862f0a99 0x1b2421c81051031) (w 0xa14317c0d30e8a 0x1d3c589854d02fe 0xa1431786b08a9b 0x180c2a681950512)) (q (w 0x249c23b847f0e9e 0x17c0a9813b0426 0x17a2a6c7ef02aa 0x16e4542829516ae) (w 0x1b2408280f90ae6 0xa1405d80cd0d62 0x2402317c0870426 0x164c3f7c101111e))) (q (q (w 0x17c0ac893f03ca 0x4ec317817f0336 0x153410987eb0496 0x29bc4f287448a9b) (w 0x1cc436480a501f2 0x5342c480870dc2 0x228400384990ae6 0x7942c984810b72)) (q (w 0x1fbc02f8a83150a 0x5cc0bc8a1b0342 0x6bc538815f04be 0x2134115862f02fe) (w 0x8cc2a688991342 0x29b4493414d8426 0x180c4d081af0a66 0x2d0c3f486cc82bf))))) (q (q (q (w 0x16e42dd857301f2 0x21c05d80d30fce 0xa1401181db00be 0x2b1c4d082510426) (w 0x84c0af8285019a 0x5e6576829482bf 0x1fa42dd454d8b72 0x3e45a186cd02f2)) (q (w 0x84c563854d0ae6 0x21c06980cd0176 0x12041f388fa8a9b 0x4e22c9c35b0fb6) (w 0x12ac28e8957092e 0xb41ad859302a6 0x226c49d81af004a 0x180c109815f0a9a))) (q (w 0x9e4527884882bf 0x5b4109889b035e 0x9f42af41af8456 0xd6c54184ab149e) (w 0x8ac0d7802b0046 0x57c127824b02da 0x5360a682130c06 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,1805979736741134342),(10,842274297670426790),(12,53199119393185895722131598),(28,792711609139134497),(31,1094496220117393614),(34,420),(45,981838050449686558),(47,1425454),(55,247617326743437667335059791901),(61,9003105606939157643476),(66,534854176828936409132123234440),(72,117659959230487),(87,8560329705974331457736),(99,163425615864568328805763137542),(101,222849156487367541195838472198),(108,29319808793396580555415574),(109,2028481146123219314910669719347234),(110,69521389070625237620080840),(113,119852136398878),(118,66497856869826268782346380),(123,1585320401054195729),(124,1288047087694594070),(125,1288047087694594062),(126,1288047087694561294),(127,1288046537603203086),(129,8634058096986408353871),(149,71946493676244855658828510660783128590),(159,103915862761628),(162,8412701700842472407194),(164,8929264581400738447502),(165,10847144907794660253702),(166,133603213631566),(168,127006881996969),(172,126455515504777),(177,109412682432649),(179,1753174),(184,128104850071694),(186,62870562861605474578579596),(188,21476106272),(189,12550627421),(190,1062978719843836079),(196,1342104577880981547),(197,1342130966160048171),(198,1342130966965354539),(199,73450656103665879947215002),(213,25942769225122153660684405521057138665577108447258),(216,1067478468093370536),(219,544750745893543643508466991252),(221,1941645),(223,777520040665255826518918438959),(227,166029410254886),(234,792729752825872427),(239,14315123789751940145186),(249,12148154542),(250,202317119488047),(251,8744526850458294542350),(260,282280554095039643588122443799),(261,34456821090472030252523526),(262,3579078225698459222047),(267,8929070911221921120426),(271,12214255649),(276,73148572348830995663216790),(278,14832607381),(286,11437499272096421175318),(289,97318390079534),(308,59379802308640),(314,2842945),(315,31738066265497961972989986),(317,842273747780321437),(336,1044962122311327951),(341,50583642456090),(349,4243233072146943696927),(351,15052930516600733884422),(352,846849518089030855946956030024),(353,252565762575990229080561827846),(368,127243279833567804797796360),(370,8412710712440176369806),(373,119311039037584),(375,1819518574713471015),(376,1094503917571219657),(382,1486237360290627659),(383,1486246156383649867),(384,1486246157188956235),(386,1058459725644292241),(402,63225878470682),(403,1630361895557636173),(405,1540279456911474758),(406,8929291605748087439565),(411,1585320401054597152),(412,11745468561),(418,1504246261309063238),(419,1504246261309063182),(420,1504246261309030414),(421,1504245711217672206),(422,8412701699742960402574),(423,1094498968359354550),(424,977399328853983289),(437,12322888959833657188366),(439,117269494288329120636485649),(444,2028478670243140771177216585777168),(448,14027440272),(449,413),(450,7896138809287613046926),(458,12470404365078758055954),(459,12470512453668838203410),(474,532377691032703401500782886926),(476,995409330659524750),(481,1585320401323098144),(482,1094503917571219669),(484,8412539555311223431340),(485,113813212414094),(486,73752592536779443454320793),(488,1585320400987529296),(492,1558296054712582170),(493,1540279456911474710),(494,1540279456911376406),(495,1540278906820018198),(496,66499000730108219589451930),(498,2176940998273362272278),(508,123314123386405014953541657),(513,1026940026482163865),(515,3481903),(522,1558296054712647754),(523,1558296054712647706),(524,1585320401323032608),(525,1558295504352788506),(526,8154447287659701821638),(529,990912328639266973),(537,981886983817895994),(542,123314123386407213708361757),(544,29319845736439718850330655),(546,123313975794438577060413468),(550,1585320401323098192),(551,1585320401054203921),(553,7785422939),(554,12618009843415447429145),(555,555396320233986056471815510634630555992130),(556,29319845686869884500394006),(557,12618090910408166268998),(558,12482723873),(559,409860003831472142),(560,3813882065134531181969828853543102339344777250),(561,1012721393541574235948188950542),(562,208921840287851),(567,216190376380383246),(568,17594266599438),(569,14508844000472858901004305),(570,2066251526631850164238),(573,194620672491619),(574,194621209395299),(576,15705358563),(577,16242229475),(578,16242262243),(589,129207784276011),(590,127001244287006),(592,108203104088588605979025455),(596,128106528039079),(601,1040455773099507878),(605,1621353597059530792),(608,8117288054694178029595),(609,9003047054645235482792),(611,15052993577442286829634),(615,58830449360938),(616,10551803340134145040406),(617,233653402353738),(627,269903271019497643369119965224),(630,32946327961798488759795746),(631,1067481765285863566),(632,15906717868),(633,15906472108),(634,120410617757883),(638,129204428857486),(647,63779392602162),(651,30790016974870),(660,204516814061620),(663,6789226010294664552474),(666,950379),(672,12322888959833724805134),(676,416),(677,1751936541212688390),(679,1769950939722170374),(680,1787965338231652358),(681,14315123789751604543522),(682,1823994135250616326),(683,1842008533760098310),(684,15089887040847405711394),(685,1914056233065988110),(686,3449143),(688,3514655),(689,3547451),(690,481935743771099215),(693,193138595101796551330933891078),(694,428),(696,3514653),(697,3383583),(699,1292580927314640918),(701,100617260572822),(702,127008761110697),(703,262473513392659557448776220706),(704,14499591248083033849922),(705,127008761307337),(706,113811198918822),(707,1179681),(709,3186987),(710,454634856505781752285016908601761049657410),(712,3350827),(716,91812442529806),(717,24181431311148993462222862),(718,3547439),(719,14352080331592878678034),(720,103366643802269),(721,4243016880121228558358),(722,247607957310063223078939590662),(724,2810167),(725,3547447),(726,3514715),(727,1914089222441812010),(728,133055538471123),(729,15791237168294516752410),(730,8523422700980246069390),(731,10551929453568162258970),(735,8670996655768945770638),(736,3547457),(737,11437373169657520209951),(738,247613398103517356855681761286),(739,3187015),(740,14647165200672710262850),(741,3219787),(742,35365286459720864111280180),(743,15052993570294320398402),(744,133056746512539),(745,172634801659930),(746,396364600662482975),(747,3187019),(748,27506272499040244306853919),(751,3948013103325701865486),(754,127008761372873),(755,3514703),(757,247615514129579597174357114886),(758,3187027),(759,1585320401255530513),(761,133605830877365),(762,3959832602),(763,3514711),(764,1364638521352568854),(767,424),(768,15839617250),(769,133603280773303),(770,458784),(771,2028478672963555933725056765018140),(772,481917599077490714),(773,3948067152569081397327),(776,133604757135541),(777,202317321011280),(779,102266997989527),(780,128108541313191),(782,827043686533867342118183862342),(783,8296332496021207130562548075782162),(784,3481959),(786,927841585306673206),(788,31737512876698645807292456),(789,31738066224962816010682402),(790,58830046756912),(792,15385678985515638415391),(794,981897974974750798),(796,121509928083611),(797,7181303856),(798,1441182120482701337),(799,3023201),(801,1094498968963571890),(802,3416435),(803,3449203),(804,1026942225639629000),(806,59378997002272),(807,1414162721943052317),(808,35365286531782855188946978),(809,133605831188693),(811,517946396431958042),(812,17594266632214),(813,8522877700546430197839),(814,486442091438931997),(816,1094498968896454834),(817,12322888965331752706122),(818,1040450275608510671),(819,24181431311140196295327761),(820,1040449725382910150),(821,1612413468148555846),(822,31243321878943707634555287773012210295862385197087),(826,1058466873409683661),(831,113811266068650),(838,85772107784223),(840,125358889861273),(845,963870386016215063),(852,1067478470241165512),(864,1058466322915647630),(873,1876001),(876,16241279009),(877,1058466323519676623),(881,129208053096635),(889,10551974489564368805902),(891,1504253408134668358),(892,1058472370632253585),(893,12618090910408166268950),(894,1094498968963571893),(895,129206509420689),(896,32040223946947669793529928),(897,8966135553749580988598),(898,1504255607157899278),(903,98967590600800),(913,127008761045161),(929,936862535235526801),(937,8043744286519219970071),(938,7181451306),(940,6510018591),(942,13208337187768711716937),(955,1035926881885814886),(962,1094495120471548102),(963,1089973926376104090),(964,11678122033),(965,1504255607157899334),(966,125359158403281),(967,113813011112078),(968,8966144560948835467414),(969,252219173399379990),(970,65893172486485231494496287),(971,10551947470165694996502),(972,1558298803491651610),(973,932357836364963985),(974,53332220182560),(975,58829241057297),(976,837722313356206107),(977,517972787932479526),(978,3383599),(979,1585320401054597151),(980,8486484160886587252763),(981,1292586425543950368),(982,3959832618),(983,347),(984,409860003831472150),(985,7181500496),(986,129207784661167),(987,10551974509357457203214),(988,29319698112917294823981078),(989,876636),(990,32039412254177977467813894),(991,53332488618016),(992,63779392733266),(993,3383611),(994,79171347423262),(995,1040432681274695830),(996,1040455772025569454),(997,7896134288640320413774),(998,1058466873409683663),(999,58827831918639),(1000,1094495670428688586),(1001,15906611372),(1002,486442091371946016),(1003,1026937277300465809),(1004,584376615431939793531317059724),(1005,1035945575932575886),(1006,3547423),(1007,1058448728514674830),(1008,11142297321521979711530),(1009,1040455773166624934),(1010,385056),(1012,15385679030045859094554),(1014,26391433527334),(1016,108205613165563492789141574),(1017,463901001410535438),(1018,12618090908207934595091),(1019,2170465435547780508135207559380998),(1020,1612398074918617126),(1021,601708682971479263127449272524),(1022,8523413693780991590574),(1023,91282533294896190184472590),(1024,65288783476248604570755208),(1025,118211527385238),(1026,129758144102575),(1027,2028466290842674116885172300431366),(1028,53332421574688),(1029,102266998014131),(1030,265738769112760346),(1031,255041945181199821217651351566),(1032,1044962122311065775),(1033,436899196801646618),(1034,13355924644558925160495),(1035,3514721),(1036,58830046486560),(1037,436899197003104288),(1038,3481935),(1039,93693927983656080322551830),(1040,522470889196224544),(1041,3383643),(1042,3416379),(1044,1040449725382910154),(1045,216198623187435534),(1046,1396217593001721878),(1047,29058531360),(1048,981897974974726225),(1049,3449175),(1050,1292563332980850710),(1051,3959767066),(1052,8486340044054076768371),(1053,25840603807761),(1054,1040432131183337622),(1055,3416445),(1056,963869287847886934),(1057,14315123807345938333762),(1058,1585320401323024416),(1059,129204025663563),(1061,16309330098),(1063,23689822240),(1064,1094504467595583658),(1065,15704367200),(1066,3383631),(1067,3579064710502268796942),(1068,1058448728716075162),(1069,3416411),(1070,968388282987126926),(1071,23879015370789649801011222),(1072,13960339654),(1073,11031603344631304355874),(1074,1040432130981970062),(1075,1040443126635159694),(1076,7896143326083057901743),(1078,393248),(1079,43432789852177),(1080,1053905541636317214),(1081,2332724718724998253256492586385414),(1082,1053968764360220768),(1083,125908511481958),(1084,8043618171432110120982),(1085,86446239720617418101612566),(1086,4243215057748501389391),(1087,3481969),(1088,53332488683599),(1089,14631010397),(1090,15906513068),(1091,14295900304),(1092,708167595791243854139286085654),(1093,1414189110826229786),(1094,120410080493651),(1095,792727553399988360),(1097,1058470169796755610),(1098,53332219789341),(1100,1094477526070509718),(1101,1094477526070542490),(1102,2028456387322359838346025126608914),(1103,1612380482732572742),(1105,1058466323049865370),(1106,986400482137440410),(1107,199018786078794),(1108,13208332681418425950255),(1109,3121467),(1110,1040450275608436886),(1111,15772434587),(1112,1058466322848465038),(1113,15772434575),(1115,113808983597131),(1116,130873009199293903900368938),(1117,13651108582383788974135),(1118,7969930299079226622057),(1119,133055739773139),(1120,1035927976296177703),(1121,3481963),(1122,57179973746720),(1123,103915594293390),(1124,96218677321870),(1125,188030850195478),(1126,3416427),(1127,13355960682153647882282),(1128,522470889263661088),(1129,25502244956),(1130,1035946125889749142),(1131,1094495120404332698),(1132,202317320814640),(1133,3449191),(1134,1040449725315760270),(1135,13960339611),(1136,8412710711340798935190),(1137,8412710711340798976150),(1138,120410617782426),(1139,481935193209561117),(1140,119311374598343),(1141,436899197539975200),(1142,113812742299790),(1143,1094495120471548054),(1144,21476286496),(1145,1094498968963555482),(1146,1058466322915647686),(1147,6715398548333900587023),(1148,53332220174368),(1149,1094498968359362743),(1150,124807925784691),(1151,1292583126337929242),(1153,1526756559844163590),(1154,53332421525578),(1155,792729753094307879),(1156,127007620407462),(1157,157783878352922),(1158,14765744338),(1159,7505387856700126030729720984199195),(1160,73752592532275843088703636),(1161,57491484122094753617131021208209915930),(1162,127558852591655),(1163,13825605713),(1164,1414162722278776874),(1165,916146359274931756155043266610),(1166,1040449725517127830),(1167,27649245216),(1168,96768432914478),(1169,175933538566176),(1170,145657470096019569166547312004427082432546),(1172,120960977576123),(1173,1657384043413250121),(1174,134155989614649),(1175,896368328807712184897381187660),(1176,119857237205085),(1177,48384350666774),(1178,96768164479022),(1179,1657384043480358991),(1180,7453250304037310570638),(1181,1094503914618151066),(1182,129207784677578),(1183,126455716888743),(1184,371),(1185,10551893412126692392977),(1186,14351864157160289329175),(1187,8523382168583667310797),(1188,100953275899579284265820174),(1189,941366135265755279),(1190,8117288054694580748433),(1191,1058470171944542412),(1193,129207784546474),(1194,100953275899617767240359950),(1196,66194370657973198062354454),(1197,133605831123154),(1198,30239925518358),(1199,8486475169637500305608),(1200,127557845295161),(1201,14630494238),(1202,8929075414271926919334),(1203,1657384043010449455),(1204,252563344724350999822212415494),(1205,8412701696994047139994),(1206,116004987035722),(1207,118761684885527),(1208,13960339627),(1209,208914994782300),(1210,130306826453197),(1211,8929206035155875692742),(1212,129208119345182),(1213,1094503917571096749),(1214,972895730301067417),(1215,127005875372078),(1216,175937364090912),(1217,120960977551517),(1218,1035941169831927838),(1219,113259361722383),(1220,114363102445713),(1221,133605428519127),(1222,129207382007965),(1223,12986944727088460570656),(1224,1094495120404332701),(1225,1058472370632253582),(1226,1089973926376063130),(1227,3758489632),(1228,27985281116),(1229,129205234262173),(1231,1842027226665984034),(1232,1094477526137757862),(1233,172634801659954),(1234,1026942225773822109),(1235,10551929453568162258958),(1236,25503178859),(1237,1292586424671485966),(1238,8560329705972183711912),(1239,1089973376687325334),(1240,28723388447),(1241,125358889951436),(1242,118209782366361),(1244,65288746528717261354746001),(1245,7969754636150751019153),(1246,1062978719843696715),(1247,10551803340134145040398),(1248,1657383493724545103),(1249,6368958896100904042723409526079528),(1250,133604757168309),(1251,12322906976431257542726),(1252,1094503916765667511),(1253,1058459723429658766),(1254,133605831139541),(1255,103916332564659),(1256,8966104026902922125513),(1258,12323339328593695793231),(1259,129758144315567),(1260,1094503917571096746),(1261,129205167079578),(1262,123615100178952994213257222),(1263,1026924631440031901),(1264,123615100291544634567647238),(1265,1711543786435682336),(1267,175925417476121),(1268,102816485294234),(1269,1058449279075868826),(1270,113813011087535),(1271,119861331804371),(1272,1035927981598785678),(1273,133605830910133),(1274,68916852234211894783967389),(1275,10551947455322220896270),(1276,69823878784447326914224270),(1277,12617969311018801094687),(1278,8929061901823307538601),(1279,127557845844085),(1280,1292586425275514912),(1281,19949416053143706691321862),(1282,103916131229846),(1283,134154445988024),(1284,1925349),(1285,96768768688283),(1286,129207784399023),(1287,98967590600734),(1288,1094503917638443174),(1289,101716571013289),(1290,127004733890631),(1291,121510666354899),(1292,842269349196808334),(1294,10551974491763392094230),(1295,8486321992267675230262),(1296,1094495120404119727),(1297,15704367134),(1298,29319698108421941600968726),(1299,117570471193471488694116358),(1300,102816149790865),(1301,481938492617252896),(1302,11812593819),(1303,2028471242300489109524074929020934),(1304,1067482319471222954),(1305,990912328639144093),(1306,1508759207657734176),(1307,13355929156955920621615),(1308,119853277749278),(1309,11142099159290017587238),(1310,31738066224965565326655522),(1311,113259362123857),(1312,1053967119656853683),(1313,1058472370632253615),(1314,8634098664021563957402),(1315,129666223359703027364331542),(1316,13355924648408021327914),(1317,10589525526351154995231),(1318,13651113095330339184727),(1319,124806650757288),(1320,8412557571359201657000),(1321,120958829625377),(1322,1099011914909573335),(1323,123615100178952994213257234),(1324,990912328102273181),(1325,129207314825403),(1326,1058467422024335530),(1327,68915671624569631903293594),(1328,1062978718636040394),(1329,15772434607),(1330,79168125919262),(1331,1040432681274720431),(1332,37887237359087562859652910133361606792),(1333,8929061902373466005673),(1335,133605361377451),(1337,8486430115490425069607),(1338,981870484633411611),(1339,981897975645864011),(1340,8633913996085943459883),(1341,287),(1342,1094495120404390089),(1343,100949106358957323512569887),(1344,11437373169657520111647),(1346,21475221536),(1347,14832845001),(1348,11437247068317056942099),(1349,777516413888008653463013933100),(1350,17044175241230),(1351,12416622743),(1352,927794302950825999),(1353,129206643695786),(1354,7674777867757506666632),(1355,458800),(1356,111612242813070),(1357,8966176092743230144678),(1358,747805852612901954708832616486),(1359,432),(1360,584374197137547163711541747852),(1361,6863017558368784269427),(1362,127005875372207),(1363,1414224295198384181),(1364,1058470170870636714),(1365,1058471271926030543),(1366,129206509232294),(1367,247614909629780805311978291224),(1369,114363102445583),(1370,129206576603281),(1371,129206173704365),(1372,1414189110826254383),(1373,129204428857489),(1374,67963150245877619886192060354712141858),(1375,55617339620463924637597727),(1376,1245217),(1377,936862535234707471),(1378,103916131229862),(1379,1277985),(1380,884828),(1381,8043600124601765904416),(1382,15772278959),(1384,133605495578802),(1385,108202661326189092844003375),(1386,117269494108169190139822114),(1387,14955417426364607916704153666395979791),(1388,5756032695184325312527),(1390,369),(1392,1058442131310518414),(1393,842269349196734606),(1394,11812429870),(1395,824254950418817166),(1396,1450016),(1397,12618469225971206258775),(1399,1058466323519627465),(1400,129758144454826),(1401,517964540790104090),(1402,981863890114289680),(1403,10551893420373029634070),(1404,12765664862997775466522),(1405,103366643785882),(1406,6863008500583537827867),(1407,584374197137547170308611612812),(1408,66196547657538609962229900),(1409,65288783476248604570755222),(1410,289712427452832603640900894772),(1411,7674566196924947480712),(1412,24181431311140196295327758),(1413,517967289569173578),(1414,13208332681419566997542),(1415,851283145185796126),(1416,128656685768782),(1418,7859141725703172726934),(1419,101716369547294),(1420,111829881506892948957519927),(1421,62871558931740610635374734),(1422,1053962166686457949),(1423,1026919682966642856),(1424,8633567165039774171176),(1425,1035883994690215951),(1426,127558852329543),(1427,6862837345655286128655),(1428,927827291655610446),(1429,1711496515086417998),(1431,8154384211972057055372),(1432,125356742115481),(1433,1026941125121343645),(1434,1040450275608486038),(1435,134706416271539),(1436,8043618171433854951451),(1437,202317320953873),(1438,986402681496395916),(1439,702640713217220636),(1440,93469629595694),(1442,10551749296938616569873),(1443,113256207884318),(1444,13825064993),(1445,126450683093025),(1446,62871558931738411075223692),(1447,8671005662968670707854),(1448,203417369329699),(1449,12765664863547799822362),(1453,120410617757789),(1454,104580717400684026562592794),(1455,102814739865633),(1456,21475295279),(1457,102816284008602),(1458,166029410222094),(1459,29058523168),(1460,202317388120111),(1461,1089991520709894331),(1462,1035930730847658126),(1463,78617229123606),(1464,103367400792108542871592982),(1465,15385638519639512858650),(1466,12765561280206010277919),(1467,85214298890262),(1468,12415533088),(1469,15704342561),(1470,481935743771074586),(1471,53332488683552),(1472,14630469665),(1473,1585388571379499040),(1474,1873550777474736160),(1475,8486322008206566809616),(1476,6979977264),(1477,8560329705974331482318),(1478,343),(1479,63228495937586),(1480,517946396499173398),(1481,47834259308566),(1483,391843406298734618),(1484,3758481440),(1485,57496048109911269118111202800784588822),(1486,335),(1487,1515552),(1488,1585320401255989280),(1489,846816881224395287228716867654),(1490,1860004240370647054),(1491,8486322025807343861928),(1492,1585320401322639377),(1493,1585320401054588960),(1494,8670960626971792859293),(1495,53332421509152),(1496,12765628834200420999194),(1497,7018293144695921571928420030791706),(1498,10552357294983006568462),(1499,123314123386405015691821122),(1500,53331682918429),(1501,262161),(1502,463919145969901590),(1503,175925618794525),(1504,3221479441),(1505,788224504199708838),(1506,3221479453),(1507,1058448728715903022),(1508,1425440),(1509,11476099122),(1511,199027308986435),(1512,846853145309220564801958363154),(1513,136123914096138964260731154650880610000902),(1514,129207784562863),(1515,1058448728514699406),(1516,12322780866295170981919),(1517,26297162157928485549760526),(1519,58830382293040),(1520,13577857593819712462878),(1521,5608458770086332391440),(1522,202317320814639),(1523,125358889861271),(1524,1657453312712900655),(1526,1277999),(1528,1876015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561602,get4 s2561602 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561602 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c200ac0150491 0xcd4196415f892a 0x66096801882db 0xe120d7c1250afd) (w 0xa7451741b18046 0x9e61e78ba2849f 0x244a13ec29d10e5 0x10c432d432d891e)) (q (w 0x153617a878a870b 0x3f22afc0d316c5 0x1aa41ab457f9356 0x53c02f45938f1e) (w 0xb9e17384a88c5f 0xc5a254c4e30cb9 0x8c00c43178652 0x8c01381448033))) (q (q (w 0x185e30b851e8653 0x1dba32dc2570c09 0xe1c20b46a99696 0x1ede52587b68fcf) (w 0x3ba3f5c4f30c01 0x3a206ac0d5003a 0x2b8c02f41b7836e 0x209e40d86cc8fdf)) (q (w 0x2e9a424c0c51761 0xbcc3ec484d8326 0x8fc10d820a85e7 0x3ac563420b8482) (w 0x28fc33347d98202 0xbec36787470d06 0x199e3af87470ee2 0x2aea435c253133d)))) (q (q (q (w 0x7b4339487383de 0x3ea413c8271123 0x2a4436748979402 0x1bce01d86f29143) (w 0xcaa06ac0d501d1 0x22fc21448b58572 0x55455648bf884e 0x135c0af84de9203)) (q (w 0x244e1888b3282bf 0x16a612085a907bd 0x1f42493c3151321 0x7bc2c34951862a) (w 0xc7414d858c92af 0x67c5e14991868a 0x26ae3c4886c933b 0xf0c19b8363098d))) (q (q (w 0x9bc0d381ae936f 0x6ae16d81aa93a7 0x27960f781f1141d 0x1682500c12f1452) (w 0x28065638a01161e 0xd2a50dcb8d0df5 0xd1a517c5ff103a 0x29d459c4a3f85f6)) (q (w 0x29b60c388369497 0x17a2f5c0490bd5 0x2bf43884a7195ce 0x2a0e0f2850094eb) (w 0x10643d383f50879 0x1e9e46b803e887b 0x9540ef8a3b0aa5 0x25c54441df84a6))))) (q (q (q (q (w 0xc6c19184c89477 0x1cbc23c872c8647 0x287e50f871a9513 0x1b6e36d8aef0559) (w 0x26fe54f87dd137d 0x7de26b81f709bd 0x27b226fc58500bd 0x14dc25645858626)) (q (w 0xf1417882ac8a6f 0xf161ae8bae85e3 0xe3c548c0c50835 0x2ac60fd8b8e955b) (w 0x1efa417c1e3105d 0x21d44534abb958e 0x14e400a4acf8ee2 0x1df4526875695b7))) (q (q (w 0x1d5e24784890ec2 0x291e2b6879d148d 0x1982526c82f153d 0xc4c4eb4adf8426) (w 0x29861898a6093af 0xba571c05916d9 0x237c183803512e2 0x13e4564403580aa)) (q (w 0x1d52576c86d0f7e 0x2ba40eb4aef88f2 0x2bf60f6884e83af 0x1eea589c09d1725) (w 0xd5c1888b2d9106 0x2cfc55a80550d76 0x1aea599c6b506ba 0x2cb61898311165a)))) (q (q (q (w 0x14c516834d08c9 0x7b432a805f0ce2 0x18ec1c181dd03ca 0x11965968b330d6e) (w 0x1efc21584271261 0x2a0c49046b7958e 0x136c4e584e1156e 0x18dc35b80290046)) (q (w 0x2cb423286bb0706 0x1efa232cb330d6a 0x119435886b786ce 0x2482596cac70d6a) (w 0x18ec599c1dd03ca 0x2cb449883150d76 0x1ac41b3802d004e 0x5e2596c6b508ca))) (q (q (w 0x10ac4988427158e 0x2cb454f85c10d6a 0x119435883671576 0xec5ed41798d6a) (w 0x28c426c4465855e 0x24c60f686888d63 0x257a518c3cb0559 0x257e15284010736)) (q (w 0x2aee30688550689 0x3b610a89cf01d9 0x273e16588771461 0x14f2518c6650736) (w 0x83c33046178c2e 0x4a452486ec965b 0x2df43a34b39824a 0x192c2944b3f8ee2)))))) (q (q (q (q (q (w 0x1eb44cf85070a53 0x230c27189190996 0x14d454f85630bfe 0x14a64cf85288c97) (w 0x192c2838b0509fd 0x21fc48c84cb0f5a 0x2a7c2b185ff1186 0x2b241908535076e)) (q (w 0xb74492450789c6 0x13fc12a83210a0e 0x17fc43f82910c76 0x14d41db8a9f0b82) (w 0x289a283c4e31592 0xf607e80f9007a 0x192e21a83890ac9 0x173a383c7e50e0d))) (q (q (w 0x2dfc3ce842d06c6 0x15b440b898f07f2 0x78412d89969233 0x96e36c870683c3) (w 0x30c32c80750835 0xd1a383c56d0b5a 0x109417a842b146a 0x2e0c21049258852)) (q (w 0x2c242b982f50c1a 0x108649280bb01f6 0x2ee430285710355 0x6ae221856d112a) (w 0x13f22b8c6d910d9 0xd9c5dc44fd83ba 0x1f41328230924b 0xe4404a8b9a8463)))) (q (q (q (w 0xd9c1ea83488723 0x88c41e499791f2 0x20f6016835a8447 0xfe251ac6d9175d) (w 0x88430249dd93ba 0x131c582c99f0a6a 0x1efc3ce8b0985be 0x18dc46c87b30e82)) (q (w 0x1df436c87830706 0x263435e47418dde 0x1b643df842b1772 0x1af651a87690e82) (w 0x1a2a36cc6d90525 0xd9c1bb87510e86 0x14a23a0c35d04b6 0x55436c871d04a6))) (q (q (w 0x76409d84a30f02 0x1d4434582af00ae 0xddc27c84fb0e82 0x1bbc2b881dd06ce) (w 0x11446d825b0efa 0x96e35e83830b72 0x9d614a82750f31 0x1dca27dcb9d138d)) (q (w 0x31407f425b84b6 0xbd44d484268ae3 0x74c02f468b914e 0x1af60f68bc083a7) (w 0x250a36cca2900bd 0x105a377c0431292 0x14421e9c46907a6 0x10bc421471d80ee))))) (q (q (q (q (w 0x190c12d442f885a 0x18c6318825a8c87 0x196423880bd164d 0x96a3a0c47115b2) (w 0xe1c2fc45218a42 0x1d0e2d2826e8bf3 0xe1c23b85090a41 0x15c602685708a13)) (q (w 0x250a021c04306d5 0x83c4f2436b906a 0x17a3a8ca67154a 0x424337476980a6) (w 0x43434747738ce6 0x9c2086c773022a 0x30c1c84115818a 0x1a3e1438a4e8723))) (q (q (w 0x594102825313a5 0x1df602989388ee7 0x108a254c1070951 0x2572211c311134a) (w 0x71632b8205038a 0x96a3c0c85104b5 0x141410c439f873e 0x83e107825a8433)) (q (w 0x96a108c21104b5 0x147412d452d8a5a 0x146e28d825a8a3b 0x96a28fc51f04b5) (w 0x1414242447f88fe 0x145628a825a890b 0x96a28cc51904b5 0x14141d245138a26)))) (q (q (q (w 0xe6e1cd825a874b 0xe8a1cec39d04b5 0x14141d343a38a0a 0x84e109825a874f) (w 0x1742295c52b04b5 0x235c12d45d18a0a 0x120e28284828f07 0x96a3ccc8fb04b5)) (q (w 0x24ec12d483591e6 0x226644c825a90a3 0x25da308c61104b5 0x194c12d48d78a0a) (w 0x23ce4e6825a8ca7 0x96a3c2c78504b5 0x274412d407b80f6 0x1c0e381825a91f7))) (q (q (w 0x26ba37ec6fd04b5 0x27cc12d49398a0a 0x1e1e28287869277 0x96a4a1ca5504b5) (w 0x271412d49779342 0xd3e1a7825a9343 0x96a4d4ca6f04b5 0x29f412d48ef91de)) (q (w 0x1e463c8825a935f 0x96a2f9c5f304b5 0x276412d46618cc2 0x85e2828216938b) (w 0x25924bdc97b04b5 0x141453549658a0a 0x5b6282816c939b 0x2daa4e8ca2104b5))))))) (q (q (q (q (q (q (w 0xfc12d49d98a0a 0x1f463e8825a807f 0x96a301c60304b5 0x1fec12d418f831e) (w 0x226e44d825a8ff7 0x8a24f2c50513f9 0x284412d42298a0a 0x5360a6825a93e7)) (q (w 0x26523f4c7e904b5 0x14142d849958a0a 0x52628281488b63 0x96a425c84b04b5) (w 0x141445f495b92b6 0x25464a8825a917f 0x96a3d3c7a704b5 0x1edc12d4927924e))) (q (q (w 0x262e4c5825a8f6f 0x96a4fecb2d04b5 0x14143ab42f185e2 0x185e30b825a8eaf) (w 0x96a508ca3104b5 0x141459b49c99392 0x257e4af825a9443 0x291a514cadf04b5)) (q (w 0x2a6c12d45058a0a 0x28d6568825a9463 0x71a12dc75104b5 0x1d463928767030e) (w 0x4e2523c3f10a79 0x174a52ac1f103de 0x11e42d745d38ac6 0x1d343a785af8bfe)))) (q (q (q (w 0x22ae455854294d7 0x4ec0aa875100bd 0x140413b84fe8ea3 0x1cb4250870884ef) (w 0xdc406d4a6f8e5e 0x29f62158b7e81b7 0x2a6e39388f90e41 0x3fa304c2050c11)) (q (w 0x44c44a4ad18092 0x225638986ab07e2 0x3a4041822704fd 0x3a61dd889501a2) (w 0x89e0b3869b12b1 0x20c073832f1365 0x28cc1dd80e9050e 0x2254068871714b2))) (q (q (w 0x1a4c085822714fa 0x2254068871307e2 0xeec1d140838812 0xfc45bf842b1466) (w 0x1c4c08888950e26 0x44438940838106 0x1b0c38983f11012 0x20e36180830e22)) (q (w 0x2e22074c1b30515 0x7ec28f410b896a 0xa2e41b8708844f 0xcbe2b988550ddd) (w 0x2cca1d1c6bd0ced 0x21b441b857382fe 0x1bbe06784248d37 0x2832197c32f123d))))) (q (q (q (q (w 0x87c5b3491f88fe 0x1043f94a33953e 0x19fe0c8867e94b3 0x1ace35981070ebd) (w 0x7942de887f09fd 0x1c5c4d94a7d950a 0x106256cc39f11ca 0x1c4c10f83671576)) (q (w 0x1e1447d82af0e1a 0xab421582f515b2 0x20d4212878311ca 0x296c38b8481073e) (w 0xe7c47289b30ff6 0x1c0a41ac7170e06 0x194c41a4abb81a6 0x34c21248359576))) (q (q (w 0x20d61cf8703106a 0x23441388523044d 0x2ec069821f0e12 0x10ac1cf86490f4e) (w 0x1c4c5d586150ac6 0xfc438687171316 0x2ed2113c405043e 0x1f7420f8791010e)) (q (w 0x1c5c38983c30c2a 0x262c21583f1043e 0x3ec36144058076 0xec20287830176) (w 0x18543ee878d05ca 0x87c38b87130786 0x89c4c5842b07e2 0xd7422c86c2844f)))) (q (q (q (w 0x1c4c45180bb11be 0xe7c10f86650902 0x21c4c5842b106a 0x15d2172c22711de) (w 0x136c26884e11332 0x26a438486c30d56 0x87c20f8a5b124e 0x23bc043898b0856)) (q (w 0x1e0a202c39f044e 0x1b0a202c405062a 0x151432f87dd09a2 0x23bc043842b043e) (w 0x120416489a50d56 0x1c5c1138785106a 0x1bc361441f9316 0x107c291851f03f6))) (q (q (w 0x1c2c36e87150e12 0x1c4c4d286ab073e 0x1e1441a84810592 0x10144c58717044e) (w 0x217c0ed86f080df 0x13d44d482f5004e 0x1204255806f0d86 0x20d41cf821f080a)) (q (w 0x23bc0438785055e 0x1be172870d044e 0x108a113ca330de1 0x225438b82ad0776) (w 0x1c6c50f892e85cb 0x160c42185d709c6 0x1c34385871505a6 0x1b6c17284850e36)))))) (q (q (q (q (q (w 0x23343ce83210e1a 0x2dfc21d87170a92 0xfc438988090e22 0x87c3ce8367043e) (w 0x1f02172c71307e2 0xb021c5c38b076e 0x87c47c42c1871e 0x2b2a202c70d0777)) (q (w 0x484202879b0606 0xb94389821f07e2 0xddc3ce4405844e 0x19dc389821f07e2) (w 0x20c44a84050236 0xeee1f883ba8107 0x3ec2e7809b13c1 0xec21d837307ba))) (q (q (w 0xd4c1ab8677055e 0xeec38683030f36 0xc6438586dd0e2a 0x20c38486c3044e) (w 0x1144198b7f05ca 0x1e741ae856d0ac2 0x1c4c1f8821f02ce 0x2c04a85c486e7)) (q (w 0x9e450d842d05aa 0x1e7441983730e22 0xfc40b38b7f008a 0x87c38586dd0e2a) (w 0x1b0c17283190e26 0x24641b7856a8633 0x22c04485570a96 0x1e7422f87b1085a)))) (q (q (q (w 0x1c2c36e871516fe 0x6f438983f1043e 0x20c38486c3044e 0x20e18c84090d26) (w 0x20c38880cf1129 0x1c34181879a86df 0xd4a1b9c21f11f2 0xda4386830307c2)) (q (w 0xd741b783730cee 0x20c38884490f3a 0x225410f83f10632 0x20e11382e50e26) (w 0x1c4a0b8c1710271 0x89e10f870d11f2 0x1d1a172ca150a21 0x2f8c34143038f96))) (q (q (w 0x6360d4818c8633 0x14ba1b4c13b1649 0x854425436f84a2 0x2fc402f4373826e) (w 0x10c43698aec8777 0x95c38b43e18eda 0x102410c824b0d42 0x944212853d07c6)) (q (w 0x1b4c57682930856 0x4dc3b68493092e 0x1a6a202c3830b72 0x26d435081170046) (w 0xc942fa871703f6 0x1cac3b684050176 0x131a08bc3e10ec6 0x121c2718b051256))))) (q (q (q (q (w 0xf863b6873b0dd2 0x253c0af89d50e95 0x10c43b183e10ef6 0xaa42488aed052a) (w 0x4c42b685e70eda 0x2104154c6d3026e 0xe0c2dc8637022e 0x4dc09a81310eee)) (q (w 0x101624d87ac822f 0x36c1288a47066d 0x814283823b0da6 0x204425787170276) (w 0x124c24384970922 0x205c08b873b0dd2 0x14d4293843b0ada 0x1dec3dd8a9f0b56))) (q (q (w 0xeec3b6872b1412 0x20441548776822f 0x21040fd87cf00be 0x1d8c4a183731096) (w 0xe0c21885b90c6e 0x124c24b84910f76 0x4d409b81310eda 0x1012154c1170e56)) (q (w 0xaa43bd884b03f6 0x1cac09a8491022e 0x211458489c0822f 0x1ba42438bdf11f2) (w 0xe0c31b876d0e76 0x18dc1f0886c8553 0x1d2c43b87bb0706 0x26c440b86d30552)))) (q (q (q (w 0x4d409b8131141e 0x12440be877b0eda 0xaa61dd8117092a 0x36c4cf8bb70f39) (w 0x121c302886d0442 0xaa4420873b0dd2 0x4d4098843f0876 0x14d4369876d026e)) (q (w 0x1254248817d0ef6 0x2de208bc3bb022e 0xfcc4f1853d01b6 0x1efc2dc865507e2) (w 0x121c24b838316fe 0x1db439d86e90926 0x4dc09a82a91082 0x45e36981170262))) (q (q (w 0x161a098c1e714b1 0x4643f2413580aa 0x1f1441341378ce6 0x16409b805e82fb) (w 0x5344ec83a6826f 0x12d43d941e7867a 0xd743eb83bf0a7a 0xf7c1f882af1312)) (q (w 0x1b5c022883307b6 0x45c36583870df2 0x19cc1ae879e8553 0xf7c15783590b0e) (w 0x264c36b80451066 0x1b3c13182a9026e 0x2943658387010e 0x98c12d88868553)))))))) (q (q (q (q (q (q (q (w 0xe9c1d082a510d2 0x22e4320425b8552 0x12d427181e509fe 0x17c0c382630a7a) (w 0xe9c1df825b093a 0x1b1415489ef0742 0x15409b425b83ce 0x20cc1ef82af06b6)) (q (w 0x1b3c12d8311008a 0x2943658387010e 0xa9631d86d684b7 0x2622154c35b0626) (w 0xdce02a82a906ba 0xdcc09b87c50551 0x4de12d86cf07ce 0x15402f8a9913d9))) (q (q (w 0x4dc0ee889103ca 0x262209bc25b07ce 0xaa608b825b8fae 0xdce02a87d706a9) (w 0x2dba1ddc35d0a01 0x4dc05080871582 0x1016020847087c3 0x23fa1f0c3e106b5)) (q (w 0x19e4444841f818a 0x96414b44878d02 0x11c2dc87f70382 0xe0c0f08707099e) (w 0x1a240a6847908e2 0xc441898681090e 0x1a1433d866f0d0e 0xe1c20282f5067a)))) (q (q (q (w 0x5244848a108383 0x78c23941498932 0x784142848683c3 0xac0a4813b048e) (w 0xe1c0e08311005a 0xf841ac810d05ea 0x21c09b83e30142 0x78620f87968383)) (q (w 0x70402f802d03ad 0x9c1f080a1021a 0x2b045cc410d87c2 0x94405081db00be) (w 0xb40868055048a 0x12d40fa41c187c2 0x17c1c186370a7a 0xefc1ae83e303b6))) (q (q (w 0x78e30c853c83af 0x78420a84310e4d 0x18dc2ce88230ea2 0x12d414281f50c82) (w 0x78c43282a100be 0xe1c04381d7048e 0x12141df835d07c6 0x1f5c1be8ac10736)) (q (w 0xbd4050813706b2 0xc4408680550382 0xf84015802d0626 0x2acc238410d822e) (w 0xd541be81448383 0x2b1c06781350b0e 0x39a0ebc1170622 0x4d42c3803111da))))) (q (q (q (q (w 0x39a0f1cac70202 0x78a0fac0210056 0x75c50b83a10782 0x91c240866083af) (w 0x916123866083c7 0x78e43281e303b5 0x7863af81e10e4d 0xc4c08683a703c5)) (q (w 0x1c920f1c027005a 0x216c20d87671116 0x21ec5258575104a 0x46c41d848686fb) (w 0x78c02f837d03ea 0xe1c04382f50626 0x285c09b80a503ae 0x4340f383a10782))) (q (q (w 0x17c53d888883c7 0x2ddc073437d93da 0xdf61be811b0062 0x21e21d3cb6f06b5) (w 0xf040f381e306fa 0x75c0438a170742 0x78e09b810d014a 0xe9a0f3c11706e5)) (q (w 0x43409b81d7010e 0x2e4a086c1e30622 0x21c0b382af070e 0x2532086c10d07ce) (w 0x1284344411b8236 0x1b3a09bc6770d0e 0x1b5c33987b306ee 0x78e08680a683af)))) (q (q (q (w 0x78c1cd83e704b5 0x11d4071425b822e 0x281c128858703ca 0x136c2898333055a) (w 0x9418988b306ba 0xec1cd805f10c2 0xf9c0438059022e 0xd6a071c1e304b6)) (q (w 0x78c1f380e30626 0x1c9401e884281c7 0x10fc39a86e50ec2 0xec457a85610862) (w 0xf63df856d0f3a 0x96e46b88870381 0x1b3418983c506a5 0x21c2c3825b0d9e))) (q (q (w 0x78c1f183e701c6 0x38e0f183e70dfe 0x24240ab812d1109 0x94194848309b6) (w 0x22c41878aab0b0a 0x38c1cf811711ea 0x38e0f183e7021a 0x1b3c3e28a650c75)) (q (w 0x27fc3e0425b8dae 0x1a2409b8479096a 0x20b402288db0262 0x4c654f85ab0286) (w 0x1a1c3b7810f0809 0x87c47b8470826f 0x1ff412d81370262 0x21c0f389ed00be)))))) (q (q (q (q (q (w 0xf9c1f1810d070e 0x78c1cf84850732 0xd6a098c31101c6 0x28e420a813785ea) (w 0x1b3436783e7070e 0x78c098856d0b5a 0x17c53287f284b7 0x96c01d805900aa)) (q (w 0x96e08686c30daa 0x10bc10d826d0b3d 0x105411f824100ee 0x133c2d685ab0836) (w 0xa8423b856d153e 0x4ec17a82d305da 0xe1c0a488dd139e 0x1b3436786c70da2))) (q (q (w 0x17a0a4c39b0932 0x42c258426d8b32 0x16402f8a6504da 0xe6c3eb81490076) (w 0x4343618131010e 0x19a41ae80e30dae 0x78c12d83e707c6 0x1ecc36b410b822e)) (q (w 0x121425684b506ba 0xf9c12d86690216 0x572085c0e303c6 0x21e20a4c7870ffa) (w 0xac08d8149158e 0x2184443805506b6 0x42c08680870146 0xef41e080e3090a)))) (q (q (q (w 0x78c1f183e711ae 0x7d456340e38262 0x20f40ed41498202 0x46c43d415d80b2) (w 0x6c1ad425b9112 0x10ca0fac0e703ea 0x1acc07f8417038a 0x40410f81f51496)) (q (w 0x8c47640ff84b6 0x15842d680ff038b 0x28c0ae805f0ada 0xf040858387010e) (w 0xf8c1f388d7077a 0x4340f180e30262 0x2ec016899481c7 0x11c401d835b0cb2))) (q (q (w 0xf041de80e314a6 0xf8c086808711ae 0x42c0f1813107ce 0x19ec5c3820a81c7) (w 0x17c47b8041008e 0x11c42d5826b15c6 0xa12020ca9f0cb2 0xb417682a10a32)) (q (w 0x19a424c835b1422 0x1643c4846e805b 0x1040e2802d0076 0x42c1f180870552) (w 0x78c1f380e30736 0x21c0e0402d821a 0x784169803c8083 0x27b41e582f5055a))))) (q (q (q (q (w 0x158401d888900be 0x45c1c3856d08e2 0x45c1cd835d0fae 0x4c4043802d0082) (w 0x78c1f380e30216 0x845a682ac805b 0x1f5c02a81e7060e 0x4042c38021822e)) (q (w 0xf9c08680a3005a 0xb60f180e30736 0xddc46c863f0bdd 0x1061d2803e807b) (w 0xde01b8b2f01d5 0x38e15384490081 0x100a07fc1170559 0x45c471410b822e))) (q (q (w 0x4c608b8138821b 0x1e3209cc1171365 0x45c4d2415d822e 0x71608b86908383) (w 0x5120f0c1170b69 0x45c1a64145822e 0x7d608b8a5083c7 0x2382105c11714bd)) (q (w 0x45c3c8425b822e 0xaa608b896a84db 0x1fea0c7c117031d 0x45c59842ad822e) (w 0xca608b8a68860f 0x277a1a6c11713e9 0x45c58f4373822e 0xe8608b87d686fb)))) (q (q (q (w 0xf221d3c1171555 0x45c5f343bf822e 0xf1608b85928783 0x244a179c11705e5) (w 0x45c4fc43c9822e 0xf8608b85be8797 0x1b6a178c11705e1 0x45c21143e3822e)) (q (w 0x101608b8a548807 0x39208bc11702e1 0x240c1cb417180fa 0x2ef45c983ab00f2) (w 0x11c432c80490572 0x21b41db865080f3 0xe5e29a87bb0c0a 0x161a20fc8910529))) (q (q (w 0x20bc30a44239402 0x43c213842b1752 0x1ccc04e88ca821f 0x19940168b348867) (w 0x1cca239c13908df 0xa5223ac6c71626 0x22ea243c2930ee6 0x2f62248c29d053e)) (q (w 0xa6c5484493973a 0x25042484495853a 0xa6c14c84928923 0x43404384588927) (w 0x125e3d78494821b 0x1254363449b8d8e 0x1246248871e892b 0x128614f82991151))))))) (q (q (q (q (q (q (w 0x18f2256c4d30bfd 0x11bc20486971582 0x1cc421984a10e7a 0x114249883311b6) (w 0x1bd436383830b72 0x10ce21986c68927 0x237c083835d1771 0x228c0e086af0e6e)) (q (w 0x41e1cf88fb12a2 0x41c250c4970e69 0x124c1198ae30e3e 0x124c1198ae2820f) (w 0x1c7c38184a0895f 0x41c24084af0943 0x2b8c25041078466 0x128624982330902))) (q (q (w 0xf8c1cf897513ad 0x12bc38f84970e6a 0x1b1c24981070942 0x41e14e829908ea) (w 0x1cfc5e784e7099d 0x144425c81ff141a 0x236c32388c3093e 0xa6413580450bfe)) (q (w 0xa7439c829f0536 0x120c2488493037a 0x1cda083c73d020e 0xf8e2ff881d0f16) (w 0x41c398829b0532 0x106c0698734820f 0xa7414d88590176 0x125e256873e88eb)))) (q (q (q (w 0x16b414f829b08ea 0xa7c55884930ada 0x1cfa23ac491053a 0x1c0c2194491914e) (w 0x16b42fb84950e6a 0x247c38f847f0ada 0x8cc249810708ea 0x41e14f829b092e)) (q (w 0x2b1c38f81871019 0x1cfc05d80d3019e 0xa645ce878a8867 0x25ec39f44758536) (w 0xc4445381530262 0x15ec131820f049a 0x21c19583f70d2e 0x1145c988c31066))) (q (q (w 0xa7c14d82990bfe 0x41c3858737053a 0x93413186968927 0x1294195813b07ee) (w 0x2e4c3108833010e 0x124c39e85ff008a 0xa7c14c84750e62 0x1cdc083870b053a)) (q (w 0xc540af43f78e66 0x184423f857d08eb 0x124e083870b073e 0x1b1c38f8a1d0d5d) (w 0x235404389c9124e 0x41c385839f0e6e 0xcf41fb829f0922 0x178446685e90fba))))) (q (q (q (q (w 0xa6414d87370f16 0x12542498490892b 0x178446683f7053e 0xa6414d87370f16) (w 0x10ac1ae810c8923 0x1b1c08888df021b 0x1cdc3e688a30176 0x124439883f7073e)) (q (w 0x1bd40f284328927 0x1b1c563810d167a 0x1e0c05d801d019e 0x1cc42498311121a) (w 0x1cdc1fb839f0922 0xfde24d871e821b 0xa6c14c83e30299 0x1cd41fb81070e16))) (q (q (w 0xa7c5c7410d821a 0x1fc2086c10d053a 0x43402281fb11b6 0x1b1c088886c821b) (w 0x76437a429b8e6e 0x4ec14d81dd0386 0x11c446d803b094a 0x44414f8299008a)) (q (w 0x21c39e87370d8e 0xa7c14c873d021a 0x2602086c1070e16 0x4440e1ca9f0b82) (w 0x1cdc083870b0d8e 0x5744144107821a 0x1144486410d88de 0x41c0448a568533)))) (q (q (q (w 0xa6e347818e8113 0x1c400582d90585 0x1345128857112e 0x3fa005c10706ce) (w 0x2f5c0ad429d8732 0x2c8c539429f8fbe 0x28644f481308587 0x96a0cec19d17ae)) (q (w 0x213216cc44b077a 0x242c07c43e3825a 0x10ce12783da87ef 0x1a0a248c4bf13e5) (w 0x22b2249c6cf0d7a 0xfaa24ac0ff05e2 0xbc617884950736 0x245c0f2898703ed))) (q (q (w 0x17cc09841f780d2 0x7da24ac47f0afa 0x4c4248816b02de 0x29f20b5c47f1166) (w 0x147425a80ed158e 0x5ac097852d135a 0x17c2708333092a 0x6840f087a709ae)) (q (w 0x7c186819f0332 0xbc44a988af1166 0x12c2a5401f88fe 0x244b440ed820e) (w 0x19645c983f50186 0x41c1c78a1b08e2 0x4a458686ea825f 0x14ac28f416b8246)))))) (q (q (q (q (q (w 0x7864cb847082df 0x13ea0fbc36f0c09 0x41c233842f05ae 0xdbe083889c85e3) (w 0x16dc01d80bb0339 0xe8455a4467934e 0xfa402a82ea8923 0x1052175c35b06a6)) (q (w 0x102423744958756 0xa240cb8216892f 0x271423f8aa8842f 0x5944e1449b8342) (w 0x17042b182950526 0x12b62d0805e8943 0xd0649983410f39 0x90417781470aa9))) (q (q (w 0xbbe083809d0b86 0x11961f0846511e9 0x95c04681090b45 0xd740ee806c8213) (w 0x12e640b85b2895f 0x1542268c1070fed 0x41c00144d3820e 0x139e08385548007)) (q (w 0x118a289c1070aad 0x41c2e44463820e 0x154608388428a5f 0x16022aac1070b9d) (w 0x41c2a54557820e 0x153e083854e8a97 0x17322c0c1070c3d 0x41c3364585820e)))) (q (q (q (w 0x1636083858c8b27 0x13b22ccc1070c0d 0x41c4f044ed820e 0x16860838a028b3f) (w 0x131a230c10708c1 0x41c22b44c7820e 0x168e083894488af 0x289a2d2c1070b49)) (q (w 0x41c06545b5820e 0x16fe0838ad68197 0xfe2063c107018d 0x41c09543f9820e) (w 0x17160838bd28257 0x2aba1bcc10706f1 0x41c5db45c9820e 0x15ae083856a8b9b))) (q (q (w 0x26da06dc10701b5 0x41c21e45cf820e 0x141e0838506887b 0x1d0a0d5c1070355) (w 0x41c21745d7820e 0x17a608389dc885f 0x226a03cc10700f1 0x2ec5d24107819a)) (q (w 0x10450b46078b72 0x85e09982168083 0x2472308c68d0f29 0x2fb230cc46f0b62) (w 0xe7c0d8805f019e 0x18f652686708c3f 0x18f44df8a4d0cf1 0x18f452686728c7b))))) (q (q (q (q (w 0x2c6a31ec05f158e 0x161c56081350742 0xf260808ac70792 0x2cf403481ad0345) (w 0x79c01882e9005e 0xc4402a83a10922 0x6b618881e28347 0x68c0d680591355)) (q (w 0xe741e4833d029a 0x18f20d1c3110852 0xcf40a6803b00b2 0x68e0d181ad00aa) (w 0x1ffc344810f0ee1 0x248c2dc87a51032 0x10ac01d80550f12 0x78c02f8311084e))) (q (q (w 0x3fc434833514c2 0xcf40a681a3028a 0x10a41ce83c90f06 0x1e3a087c311084e) (w 0x51608780230622 0x24320d1c8190e5d 0x6b6087861f0c72 0x272c1dc8ab70031)) (q (w 0x264c12d80a1023a 0x6b407f86530902 0x51418880230052 0x43c30f80cf121a) (w 0x1f0c2dc89808033 0x2b1c05d81a304e2 0x219402f89c50856 0xf1c28f81fb0052)))) (q (q (q (w 0x641ab833101fe 0x24340a283110046 0x187c19e814d019e 0x2ba45164019821e) (w 0x2f22087cac71792 0x7e208ecac700b2 0xc4445f414593ca 0x10a401688388347)) (q (w 0x78a0d6c0190622 0x43e188810f023a 0xc4408ec05903c5 0xbaa0fcc10f019e) (w 0xc4420182a3058a 0x6b606781ac84b7 0x43c06781a30031 0x3ac11282188347))) (q (q (w 0x125c29d81210496 0x263401684850542 0x43412d80550036 0x6b40d188dd08de) (w 0xc4408780cf03f2 0x4d44d540198032 0x43618881e300aa 0x34c08e801901a6)) (q (w 0x16da00cc3110032 0x1c4a087c09d0aee 0x47638d86ab0952 0x11944d3835d0f55) (w 0x4360fc810c8243 0x28d410a81331109 0x264c24183c50fa2 0xc441d384db0d82))))))))) (q (q (q (q (q (q (q (q (w 0x34c01180290032 0x2ee435241a3821a 0x182433c41ad8d9e 0x3ec5a288f70d12) (w 0x78e02f856d0ac2 0x158404e88f701f5 0x59c2b68741042b 0x2ec00c81e30e06)) (q (w 0x120408680d3019e 0x78e0fc805f0346 0xb441748ae900d1 0xd3c1ce83a103ce) (w 0x7401183110e06 0x34c0d1848103c6 0xbf200ec019021a 0x28dc26785dd09ca))) (q (q (w 0x1c6c53c87090a26 0x27404a86dd143e 0x1c22034c549119a 0x158c05d8a7904e6) (w 0x6408680d3153e 0x78e0fc805f0346 0x144c25b82bf0f45 0x1cb436f8a6f0286)) (q (w 0xc9439741e78c12 0x1a40f1809303ce 0x158446d80fb000a 0x742b680450cb2) (w 0x17c05d840f067a 0x43406981a303f2 0x29b4362401d8032 0x33c56340698dae)))) (q (q (q (w 0x68c034801d03c7 0x17c08680bb01a6 0x78c086401d83f2 0x138432e86ce80d3) (w 0x17c30486d709b6 0xd7401480bb03f2 0x64361806906ae 0x33c35280230622)) (q (w 0x68e08680d30d8a 0x1b140d18a6d0939 0x34c05d81f900be 0x19620d1c10d003a) (w 0x7e41e5856d042a 0x7446e81670176 0x6408680230622 0x14f20f1c1a300d2))) (q (q (w 0x5741e3851f1016 0xe741a7890d094e 0xd5c1ad80d303c6 0x43418880190046) (w 0x29e414541e3803a 0x2ec0fc8b9700be 0x59c0d1806901a6 0x8c188801d11ba)) (q (w 0xf920f3c019021a 0x116435a8727040a 0x43c1c387cd0856 0x34c06780bb013a) (w 0xd5c1ae835b055e 0x59c0f181a300d2 0x8c18881e711ba 0x1c4a00ec01d021a))))) (q (q (q (q (w 0x138400e86ab0cba 0xd7403481e709b6 0xa4067802306ae 0x661888019021a) (w 0x168200ec39f0849 0xbec52484c90352 0x43606782a880d3 0x93a087c6f70b99)) (q (w 0x11c20d1c2d50642 0x1fd42df41e38682 0x76a0f3cb710572 0x67c5318477113e) (w 0x17d411b865883f3 0x89623f834e842b 0x96e13381c50171 0x57a139c2630169))) (q (q (w 0xd9c210428b949e 0xafe2348af28543 0x1e8a0d5c1ab10d9 0xae451742d18276) (w 0xbf60cf8af085d7 0x28f21a0c2df0b91 0x88c3e3434f85be 0x22e04585e88447)) (q (w 0xe9e02482bd0695 0x2416b854b085d 0x30c2088345068e 0xf16460895c868f) (w 0x1b3c3938b750ebd 0x168c54643c9889a 0x4f40a085530b6a 0x16740e481cb0302)))) (q (q (q (w 0xb2407f43e5953e 0xaa618582a88807 0xcea210c30d156d 0x5cc1be446589de) (w 0x2b1a254c1d903b6 0xf9402f44c99306 0x2e443be8221051e 0x3cc078817f0a8a)) (q (w 0xe0c2fa87ad0caa 0x1b9c3b586cf040a 0x8862c3845d158e 0xd2428182af1179) (w 0x19c036803b03ba 0x72c48a86a887cb 0x133e54f859d0fe6 0x133c01d8bcb005d))) (q (q (w 0x161c563803103ca 0x17c4d1877c899f 0xf9417682e3099e 0x18dc2f3856306ce) (w 0x8841c1856d153e 0xc422e8101040a 0x161c5608013158e 0x98c05b42219692)) (q (w 0x404110821f0142 0x4c224810b0856 0x1e9c2c38ac10382 0x2b1c06784c90032) (w 0x3ac03e80e88443 0x1074176c0310236 0x4c033806505c6 0xc2c580810b01fe)))))) (q (q (q (q (q (w 0x2b040808031004e 0x8840678587158e 0x12bc0e54221958e 0x2a7c2f3859d0692) (w 0x258c20a430b8ada 0xbec2f0885b1092 0xa9c1bf43e5938e 0x2dec153c01f074a)) (q (w 0x2e0422e835d07ca 0xb3c1578b490442 0xe1c56080a105c6 0x2e041ae84fa87cb) (w 0x10761578b490442 0x7c30084ab1271 0x42c199841d16f6 0x2b0405083e507d6))) (q (q (w 0x2b021f2c2e3059e 0xccc1bf441d8812 0x940558038895f 0xcc4549811b05da) (w 0x40430085d106fe 0x161c56380311582 0xf9425783e7044a 0xfaa112c2e3059e)) (q (w 0xb8c1678225054e 0x2dea112c221083a 0x2e041ae822509f6 0x8961578b490442) (w 0xc92153c39b07d1 0xfa41de83318982 0xef603f82a70202 0x10140308a8f1001)))) (q (q (q (w 0x56c3c08b7a87cb 0xa420d81d105f6 0xdfc07383330176 0x19400880130156) (w 0x2b04080805307ca 0x161c56380311692 0x13ac1d9834083a3 0x114c0f28b890792)) (q (w 0x1b44367896312ce 0x16b40e8805f0ae2 0x15b430686370ac2 0x2e041ae83cf0706) (w 0x2b044be80a91692 0xe1c1f6808708ba 0x10741f4804111ae 0xc41de8221044a))) (q (q (w 0x87c22e8587158e 0x2b04112841d12fa 0xb5c33586008083 0x13ac22685c9096e) (w 0x205c46d84e11446 0x1b442b680451592 0x2a41e781111472 0x2b0423786a90752)) (q (w 0x5be1cd816e83a3 0xc9410f80a104e5 0x40408a81fb02de 0x20940628ac700fe) (w 0x7443678ac10a92 0x2e041bd83a10216 0x884560858708ba 0xbb2020c04106ba))))) (q (q (q (q (w 0x5be03680670046 0x101401d87f300bd 0x2ac036806703ba 0x1aa0e8c03100fa) (w 0x35408d80e90046 0x74410f411b8062 0x5ba0e8c1010142 0x7441f6416f8062)) (q (w 0x4d401182cf01ce 0x4c01884090d52 0x161c5608ac702de 0x46a0e8c1010082) (w 0x56c05581db03e6 0xa4167897d07da 0x74403582ed11be 0x8840b780110026))) (q (q (w 0x2b1c0188ac10812 0x56e08080410b0e 0x441e380b30985 0xd454a80ff05b2) (w 0x8840ad8a8701ba 0x2b042048587158e 0x24e206ec1010082 0x25f4131822905ce)) (q (w 0x74610f815b8142 0x11bc01f845d064a 0x2e0406280dd0442 0x1e2a0f9c22108ba) (w 0x136c2e482f505ae 0x138427585e70a4a 0x15b4229888102fe 0x74410287ad1592)))) (q (q (q (w 0x1b44367838516f6 0x2e0422e80a903e6 0x11bc01f842b1692 0x74606e83cf0442) (w 0x2d406a822b0235 0x2841f583a500fe 0x2b1c02082210202 0x5ba08dc1d10b0e)) (q (w 0xe941f580ab8156 0x2b1c020810100fe 0xcc411081d10b0e 0x1174080811b043e) (w 0x7442c38ac70062 0x5be48882a68237 0x2d40b7846501fd 0x6cc098822f0456))) (q (q (w 0x1ac4e280110026 0x354011802900ce 0x10408080e70292 0x2b1c01880dd0442) (w 0x2d608d81d10b0e 0x161c02081010155 0x2ae56380b503a2 0x440368173016d)) (q (w 0x3a40dc8aa081ab 0xb2407f80d50262 0x10408080ab07da 0x7442c3803101ba) (w 0x2b1c05a807f00fa 0x3fc0da8afe8157 0x1ac00880130262 0x2ac3ec802300ce))))))) (q (q (q (q (q (q (w 0x74405a807d00fe 0x40456385870062 0x10656084090082 0x4c4d78027160d) (w 0x34400e87830382 0x161c5638ac10202 0xfc075406b8082 0x40406684910062)) (q (w 0x3344ed40ab8082 0x8ea05ac041158e 0x1fcc54f85ab051e 0x17c01d86a90286) (w 0xc43be802f138a 0xf1206ac587158e 0x21c24d83e912da 0x19c02f880305c6))) (q (q (w 0x9c08580ff17ae 0x7ec06a82f5061a 0xa1c0988011016a 0x2b0408080ab0512) (w 0x161c018806b1702 0x334428821f0342 0x2972055c041158e 0x39401f82890626)) (q (w 0x684055807f14a6 0x3340358ac10202 0x161c56380310082 0xbcc16486a88157) (w 0x5dc08580ff0fe6 0x404036833b03ba 0x1df402f8107043e 0x44529807f0076)))) (q (q (q (w 0x1f6414482870262 0x1ac0178135007e 0x1045638031019a 0x177a036c5871582) (w 0x13c4036835d03ca 0x17c0558b7b1702 0xa245a4803b0efa 0xbc09a803f0fb2)) (q (w 0x161c01880cd00d6 0x392017cac70082 0x18b2036c07d050e 0xbec2cd804d12c6) (w 0xca403f83a11692 0x19c0ee817306ba 0x17c0988011111e 0x5fc0ca819b004a))) (q (q (w 0x2ac5bd806b1702 0x3342c3803100da 0x4040208ac1158e 0xe8403f8328816b) (w 0x19c032831702e6 0xb1407f40658022 0xdc01f807f0042 0x4c414480eb01ca)) (q (w 0x2d4017802700ca 0x33401880ab00da 0x2b04020810100d6 0x2bea010c587158e) (w 0x2b1c0208289019a 0x3344ca8020805f 0x26e2010c041158e 0xbc09880210142))))) (q (q (q (q (w 0x10740808ac10b0e 0x2b0456380cd00da 0x18ea010c1010082 0x2dec03381dd06ba) (w 0x840d08025111e 0x33403681310022 0x2b1c56080410202 0x161c018802f0b0e)) (q (w 0x8d41374021958e 0x3b42a981df0302 0xa3c12a82530256 0x25bc15540258b3a) (w 0x176c180402f8cb2 0xb5419b403789a6 0x10fc26385cd07ba 0x106024859e807f))) (q (q (w 0x19600380090f45 0x1602033c2050481 0x17a035c09507aa 0x54402f406d9432) (w 0x1b9403c87648143 0x2d60fd85088157 0x3560a18ad30482 0x17a06ec46700bd)) (q (w 0xa240c740e7833a 0x247c02f40e98536 0x24190843281d7 0x11c45bf85f705aa) (w 0x1d7c2b689330cb2 0x286c37287610a0a 0x1d2437081a281db 0x240f18b7f0f3a)))) (q (q (q (w 0x17dc1ed865908e2 0x46e499810b8ada 0xf72095c39d12b5 0x2ef42fb87470216) (w 0x78c3b7410b8ada 0x15aa085c10b0e9a 0x171c21741498012 0x17dc22d82d50582)) (q (w 0x5462b68b7f0f3a 0x1b54364887d0d99 0x17b42a8416f8d96 0x5de429854282e7) (w 0x42e08589851265 0x1bdc1b1827d1169 0x1e7404d8833103a 0x2ef402285ff16fe))) (q (q (w 0x139c2c4418f8572 0xe3c392414b8296 0x656286850b040a 0x2c0a0cec7a10ebd) (w 0x27403341a384ca 0xae437b859280cf 0x2ea20dac84506ce 0x7462a5856b085e)) (q (w 0x144a0f9c96315d9 0x173404a82218136 0x5460a8812f1026 0x27436e818f0e19) (w 0x1d32112c09d0e2a 0x43c422422991f2 0x894085410f80d6 0x152c24585508217)))))) (q (q (q (q (q (w 0x150423c8049093e 0xd9c0da86f70fea 0x8960b588450572 0x121a115c3b3100d) (w 0x152441283830b72 0x542132c7e5045f 0x19145a8871314ea 0x6720a8c38f0a92)) (q (w 0x54404e85b7025e 0x1584322875716a2 0x59c1c7856d0a92 0x9ce2db8bb282a3) (w 0x1dc214dc4a90f8d 0x1b9c3b582ab872e 0xb161cb87668583 0x1eea0f7c1ef07c5))) (q (q (w 0x2d1c0d642d592c6 0x1b741cb871a835b 0x14a428342d98e2a 0x1ae03585cc85c7) (w 0xb9e23e85130c35 0x88e0aa82230535 0x10c43df833f07b1 0xa6e2b6856101f6)) (q (w 0x1982176c7070a95 0xc5e08a82f383f6 0x21c04e801f02cd 0x27f44bd828a803f) (w 0x2192145c47f0626 0xb2e1658059107a 0x154a189c63515d9 0x16b414d43298b46)))) (q (q (q (w 0x17a14dc0c50ada 0x123427f43318446 0x2b140b843338916 0x10140148031014a) (w 0x5540ec88650446 0x10fc20c402980ae 0xfe42e7417186be 0x7660b882590ab2)) (q (w 0x18342cf81710b99 0x78c1c186590092 0x1242e241e388e2 0x21b423881e903d6) (w 0x1094154829c8447 0x123449b4259819e 0x49c3d6429d8916 0x2f410a8bbe8553))) (q (q (w 0x3f21a0c3830b72 0x2ec4ac43638132 0x48c0e3437b8cb2 0x11c4020865886ff) (w 0xe1600e81668083 0x1d7a02bc0570795 0x2ec41b439b967e 0xece483805e874b)) (q (w 0x1c1c2b485cb05fd 0x154a028c56b00a2 0xbfe06285b50ec2 0x2ab404a831d0f79) (w 0x15aa18ec00515e6 0x6f41ad82f50e0e 0x132a1dec03b067a 0x131a1e3c18509d2))))) (q (q (q (q (w 0x2c1427183c99256 0xd9c1a388448797 0xe8442e80fe87ab 0x7ac0f485c487b7) (w 0x10ac4a843dd90da 0x2b3402f43e3908a 0x7e60fc805e87cb 0x10c440483f1005d)) (q (w 0xd2c18d8036805f 0x12342a140378a82 0x1dc2df431b891e 0x4c21f3c51708e2) (w 0x92c126820f029e 0x161c01086f8829f 0xf644238546883b 0x2f421ecc7bb16f6))) (q (q (w 0xdc2f885e31066 0x3c407980c10b3e 0x3c601081670572 0x88c22f800507b9) (w 0x1241ee442f8e26 0x1d1c217875e8867 0x10be39386e70ed6 0xa5a232cadd0539)) (q (w 0x12407e429783d6 0x452233c59f0112 0xd9c2b18721040a 0x11f63128831153e) (w 0x1f9a243cbaf0e49 0x20c30683eb1046 0xc940b38419010e 0x314106843101b2)))) (q (q (q (w 0x26412982fe841b 0x88c30281eb03d2 0x1b94388832510da 0xbfe2438465041a) (w 0x121c17f820d0e89 0x8360e1842f08fa 0x187217fc3670e41 0x155c16b82df0c26)) (q (w 0xa6c189447d8b96 0xa5a14dc83105fe 0x1241b1429784aa 0xa6e14d8bae8627) (w 0x1c943b086e50445 0xd8c00f82c486c7 0x1d1438887610dca 0xb160e1820d0536))) (q (q (w 0x1c4c3d8801f0555 0x1c9c373876b0ebe 0x83610681c3058a 0xda162c0870971) (w 0x6dc52540378bce 0xbfc5d741b78176 0xb3e16982ce86c7 0xd9c42282c501b1)) (q (w 0xd8c062802e81b3 0xbc415e82ec8917 0x1e7427d87bf05f6 0x1cb439082ff0e5e) (w 0x116a15ec7290dbe 0xc741b785130b9a 0x204c2168005012a 0x31422087b108be)))))))) (q (q (q (q (q (q (w 0x16b42fb84c506c6 0x1143238b510ada 0xad422d42ed871e 0x144c2aa85cd0452) (w 0x204c2168005012a 0x31422087b108be 0x1d5c5a882ed057a 0x15b402285f70c8e)) (q (w 0x8342458167071e 0xb5c2c080408453 0x3040ec83fd08ae 0x7dc0f581e90bf6) (w 0x21b4149817108fa 0x1efc1d887610dca 0x13142b685e70f3a 0x18342dc84c5036a))) (q (q (w 0x17dc2f383830c6e 0x2582020c6e50ada 0x1ecc29a8293096a 0x59c1fa8224836b) (w 0x1040da876683b3 0xe0c3ce85b907e2 0x1c943b288310e8a 0x3f2020c20d0452)) (q (w 0x215430a87dd1292 0x13f414a42258c1a 0x1edc318803b0b76 0xa5431885ba8453) (w 0xd8c114805f03ca 0xce41df42298082 0x10c406c42bd880a 0x82206cc363018a)))) (q (q (q (w 0xa4c3cb81150436 0x7a42e087dd0ac6 0x234c134865f03d6 0x1d3c3a486351622) (w 0x8a41b1823301b2 0x138440240d98082 0x20fc14a854703ba 0x211430a860f0b82)) (q (w 0x14c59988c48413 0x97429e84b5033e 0xacc297421b8a5a 0xc0440e85db0692) (w 0x8a607e857f0af2 0xec5708ae70261 0x21bc340821b0452 0x1a7210dc4c50ec2))) (q (q (w 0x14645d5857b0116 0x21c07a83b5044a 0x22e3b086e50436 0x1f7442a846708ad) (w 0x2eac34e86150c1a 0x1b9404583f10812 0x1632045c4c50ec2 0x16cc15785e7059e)) (q (w 0x1d9410d808707da 0x10ec21f84c50ec2 0x1ee210dc7450412 0x86c1f88bab058a) (w 0x10fc41887650116 0x298c3a282090876 0x26c07a80368117 0x15b40fb82b9012a))))) (q (q (q (q (w 0x131404581670156 0x1d143f2805f0e4a 0xe5a01bc7650dca 0xdc3b386e50ec2) (w 0xde106804101b2 0xdc0ce81f70e4d 0x10617f8486806f 0x21c3a983dd12a9)) (q (w 0x88c04c83f10bce 0x1d14388879d0ada 0xa6c37287611062 0xdc21780370082) (w 0x22e49e8426806f 0x11d204cc1e51189 0x36623f857d0be6 0x1d3c3a486e1072d))) (q (q (w 0x78c07a81f68413 0x11446d816b0eea 0x63e2e6818e841b 0x124127871d0a25) (w 0xfe404480fd0cb2 0xfec3978a89064e 0x120c0ad86950f6a 0xfc43df86df0e52)) (q (w 0x15b42b082ff0f3a 0x23340ec80450c8e 0x18342f385f711b6 0x1142a4805f0762) (w 0x1efc3ce83830ada 0x103c39682ff0fca 0x86e13089cc83b3 0xfec436899f098d)))) (q (q (q (w 0x6d437686a313ce 0x23e414e83f102b6 0xe0c31b85b906ce 0x70c24187b50d6e) (w 0x7820adcbc9006e 0x8340f0c56d0bce 0x5c418d818e8453 0x1fd40f080490a26)) (q (w 0xe0c32a860d0572 0x5ac114856d0bee 0x56c0b3804511b6 0x56e0e1803703b2) (w 0x14440fd8b9f0495 0x11c404388d5070e 0x15aa0ecc0450c8e 0x19435e81f70182))) (q (q (w 0x1ed43a7847903b2 0x1c843a68483037a 0x8a601b8bc90dc2 0xad425b837105c1) (w 0x10fc263800f0b9a 0x21b435e8aed03d6 0x23c2da859f0ace 0x1d3423880fb0136)) (q (w 0x11437087210e92 0x2af2007c56d0ac2 0x3d42b5803f00ca 0x2bb40fb81e90182) (w 0x6f4007886d0d7a 0xe0c30686e10e92 0x15b42fb87210e9a 0x8a40b38a9f0ac6)))))) (q (q (q (q (q (w 0x3e5e481c302b6 0x148c05d88ab04e1 0x148428d842503f6 0x2114215890c81eb) (w 0x183401b800f073e 0x16042e6415b8706 0x23e2114c6f7012a 0xbfc15c8079021e)) (q (w 0xe0c30687290e5a 0x236c0b5856d0bce 0x8a403c410f808a 0x211414e820d0572) (w 0x43c0f0836711f2 0x236c0ad816702d6 0x11430686370bce 0x70c20783830ada))) (q (q (w 0x1e120adc037001e 0x21c1e0885f055e 0x10a413688e505ea 0x263459441e1873e) (w 0xe5c576874f0856 0x3c0ad87490dc2 0x15cc577400f806e 0x76401d815b90da)) (q (w 0x17c3da877110ea 0x1dbc24180370fca 0x16620ecc00f0386 0x127c17c838b096e) (w 0x1dc443a8acf11a6 0x17c0fb80bd0f6a 0x7640b382b90fca 0x1142a488db119a)))) (q (q (q (w 0x1dbc24183830caa 0x1c9c01b840f0386 0x70e00787470ed6 0x16142cc821d0c9d) (w 0x7661db836506c2 0x7745528be500bd 0x234c2a181d911b2 0x16f43e1883f10fe)) (q (w 0x214c4c085b90b76 0x1c9c20780d90ee2 0x1f4a0ecc7470ed6 0xbf448684510842) (w 0x7de1cf892713a2 0x1284123805303a9 0x7b40f488d50d06 0x150c134865f03ba))) (q (q (w 0x190c07a85230856 0x7dc24088531286 0x257c1cf876b0466 0x181c54240538e4e) (w 0x14c02f88a103c2 0xaaa029c1d90e8e 0x1a0c131814f10e6 0x23c02f80430d3e)) (q (w 0x1e43f285e7010e 0x1dbc02981670ada 0x1dac3a381c303b2 0xdc207800f0dce) (w 0x10e1f38658801f 0x144c13e835f0879 0xfd43fa8b9303ce 0x2744d385b70626))))) (q (q (q (q (w 0x1c84384810b0572 0x183439486df0e5a 0x15b42fb85610706 0x23e3bc822e80a7) (w 0x195404e831b03c5 0x1fd411040f58706 0xae40b881e30b9a 0x3d438c87150216)) (q (w 0x17dc1c1860d02d6 0x42e02288db0ada 0x3ea0a7c1ed065d 0x158418983dd0b3e) (w 0x67c0ed41c38ada 0xa841f4803b11fa 0x21cc27941d5890a 0x2f42e941d985fa))) (q (q (w 0x211435584db0c2a 0x1c3421580e3066a 0x197427082fc817b 0x2f421380cf0d56) (w 0x19dc0ea81d90612 0x1c340418625029e 0x205ec4850e12 0x13ac42282df0876)) (q (w 0x1f54112800b1056 0xf3c026809903ca 0x4740e082588003 0x17c05e85e50f6a) (w 0x1b7404186250002 0x3c24c80370e1a 0x1ab4215898c8003 0xe0c3068925108a)))) (q (q (q (w 0x24b4302400b890a 0x2d6a04cc3e9094e 0xfc409c83c30612 0x144429183870132) (w 0xe0c30682050a1a 0x121423b80450c8e 0x26400587208133 0x1ecc16f84ba8017)) (q (w 0x11f431387b50e5e 0xa5c422805f0876 0x2a6c17f87e502e2 0x16e424c840f0e52) (w 0x179c1c186370c1a 0x401b800b0ada 0x131423282648017 0x1f940da808e8133))) (q (q (w 0x2f61b383830b72 0x49409487550dd9 0x23e41f880bc81c7 0x400580998132) (w 0x102406d81b48017 0xa4c21d869904a6 0x4241328aed10da 0x2c3a487210dc2)) (q (w 0x600083830b72 0x18940f1817100d5 0x1c5438486dd044e 0x179c1c1860d0e1a) (w 0xb8ada 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,571993285513546264448990445599),(1,220454363217926),(5,510087517951240493341574692895),(7,927843790100889631),(10,102816686727334),(12,1794255),(14,990912328974418034),(15,8671010108833265868823),(16,1761313),(18,589421233734336549391709442841101262397458),(20,571992983318971371129811476625),(22,14161666199),(23,7932536850888888934426),(26,114363102503057),(27,981897980946939935),(28,792711609139134497),(30,3948040130968699535377),(31,8276094731444385803449840840212502),(32,8043708259921694244896),(33,14955417406556963600005026047397691414),(34,420),(40,144294845125146091801228233523530016350214),(41,38219483515763388572233747956448362527),(43,8523382166934332498065),(45,981838050449686558),(47,1425454),(50,517972787932028935),(51,93695994163116321102151711),(52,7342497225312352008643822783447046),(54,842268248410013742),(55,986406528108871734),(60,2312449737668424247267662166745110),(61,9003029041347177382002),(65,119309226369078),(66,534854176828936409132123234440),(68,1841990941372784663),(69,1058470171944501402),(71,70726403676006759702839328),(72,117659959230487),(76,4243188029551720980512),(80,127006881947694),(85,4665493985154719288114523450630166),(87,8560329705974331457736),(90,6644457523),(99,17530678898132519078739974),(101,27202970916779489044348934),(106,7261870192064704909931283600498710),(108,1058472920723415154),(109,30226724537062931430776866),(110,708172733762614003680923615263),(113,1916963),(115,1058448727105191982),(116,68613440133636077340803186),(117,1058472918575366190),(118,539806538902922684068173963286),(120,155186373676203131736270024878639024398342),(122,240186664672791697777955700767),(123,1585320401054195729),(124,1288047087694594070),(125,1288047087694594062),(126,1288047087694561294),(127,14228750536),(129,8634058096986408353871),(131,842273747042017394),(133,38219483505839618086344333670782074911),(134,120410080870557),(135,313094008960965313897971608870522101956639),(138,1414180314733232159),(139,1049437680969285774),(141,62263258774868300262531094),(144,2620635682577669083426277507141292302430101518),(149,124259512524914),(151,19109721485375612037220243545558081558),(152,12081004712),(154,13892706337),(155,113812742193227),(156,14564384972),(159,103915862761628),(162,56221802917644587175641203),(164,23576673127328011427905551),(165,30829305680793253087166470),(166,102816619053134),(168,36225803781362843976263949142540419103),(172,126455515504777),(173,639574376186699808),(174,14832836817),(175,1058470170803470504),(177,109412682432649),(179,1753174),(181,1612415116274950179),(182,1067473522573025395),(183,69521278372140892583297054),(184,1585320400450592800),(185,1526775254897754184),(186,62870562861605474578579596),(187,208922913701984),(188,1277980),(189,12550627421),(190,981863890113789982),(196,1342104577880981547),(197,1342130966160048171),(198,1342132619454136363),(199,555359932556746787041540696226421193048095),(202,916141522391061676920597569591),(206,981886979790856219),(209,7969808679346547925142),(213,3689785682599610654746),(214,927827291655110686),(215,32040223802814887383883816),(216,963884131993116827),(218,1441270635195662368),(219,544759510605735849569378623515),(221,1941645),(223,777520040665255826518918438959),(225,1012665178195782736859827011615),(226,14564294809),(227,166029410254886),(232,3925067284006893389602117517322305109514903558),(233,96768433111086),(235,128652524978206),(239,7870322672225898957079418149060642),(247,8671005642625088069777),(249,119853277249566),(250,842273747646120104),(252,13208927180760709382190),(260,1053955570153406496),(261,6899906535768945041562),(263,100617462112370),(264,102816485367922),(265,102816619585650),(266,2176972536115204710426),(267,8670811987840976789619),(268,102266662445171),(269,837770147750289523),(271,12214255649),(273,247611886318976961277103169558),(277,19441987904646748472609581715368853510),(278,14832607381),(279,34760528474056617219178528),(280,9002857884217955819673),(286,11437499272096421175318),(289,97318390079534),(290,68312352552513622515048562),(301,7527032778381721763976),(306,4243228573493239406624),(308,59379802308640),(310,986406526230118514),(313,470998320466051795553780915749505871372314),(314,3579078218550895443994),(315,911156513674562002119505051682),(316,103371201177185291808202822),(317,842273747780321437),(318,284756435391235138336973930502),(325,581901641973955774306785230962),(331,175925551767584),(332,986404880721215644),(334,202316918300751),(335,8671005645374336917646),(336,66196436693304502038814734),(338,128648229552158),(339,972895731307823218),(340,3959767075),(342,69823546729544850863652978),(349,4243233072146943696927),(350,100617394970769),(351,34760196392147388622708762),(352,128650511646752),(353,69520835506110756309753871),(357,1040449725315604655),(360,752164366870962246),(362,14630608926),(364,1053942376013676576),(369,282282973902249921840582918178),(370,111834161457776018038775858),(371,4206335084794386464774),(373,463918595677175822),(375,51509958133631061579194132508990234642),(376,960673812940915499691307376719),(377,1017933376915390515),(383,927843784329928762),(385,963883580156223566),(386,1058459725644292241),(387,12416549017),(389,3245544581513081584834207688212494),(393,10551893424771143294983),(395,777494657023771288320912875551),(396,684626314170916880),(397,3113061),(401,1630361895557537869),(402,63225878470682),(404,247604632505755320172889235479),(405,1540279456911474758),(406,7018003432872599576237763172302874),(408,1040432129304018990),(409,24696889392),(411,1585320401054597152),(416,265742616732360733),(418,1504246261309063238),(419,454633859523945114543345161980447652306971),(420,1504246261309030414),(421,1504245711217672206),(422,8080516178031825715357),(423,31738066301526758991953954),(424,977399328853983289),(436,127558851551271),(437,195611150781955346336275677201),(439,247614305093061503704348508178),(441,103916399558813),(444,247617025176164644919093821456),(445,66192267688615845080326166),(446,98967926169768),(447,166029410254883),(448,14027440272),(449,413),(450,990912324880449622),(456,856757880895007686586643243027),(458,12470404365078758055954),(459,513469188103487520),(461,8634058124470977789978),(462,120410819158130),(463,120410953375858),(464,116562259992721),(465,100065222246431),(466,10402357290),(467,12322888955435275247623),(473,792727002435403815),(476,995409330659524750),(477,202324166148144),(478,34397790741342739308932007512756051974),(479,824257699667894444),(482,69519949675059811975553046),(483,1630361895557357613),(484,123324010890775817366544477),(485,7464191684445751428183154479087648),(486,73752592536779443454320793),(488,1585320400987529296),(489,856683826994317094600625569815),(490,479173069921986525033259859857750337249307),(492,114860718775951298901843994),(493,7933054828629254611086),(494,247605841542210358849799577606),(495,1540278906820018198),(496,1058466322848104590),(497,871580820129452313876338696224),(498,15772278830),(507,2176904969476343283734),(513,1040449725651321031),(514,98967926202513),(515,3481903),(522,1558296054712647754),(523,1558296054712647706),(524,1585320401323032608),(525,1558295504352788506),(526,129208052998177),(527,175931524382750),(529,102816081518622),(537,247611886318976961277103169551),(546,123313975794438577060413468),(550,1585320401323098192),(551,1585320401054203921),(553,7785422939),(554,12618009843415447429145),(556,29319845686869884500394006),(558,12482723873),(560,465561775529117575924051373723523234783266),(561,123623216985037856403873806),(567,127008090284239),(568,17594266599438),(569,127008023109836),(573,194620672491619),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(579,8043618138999738548256),(585,1179744),(586,12765561280206480253002),(587,127008023109785),(589,129208119943282),(590,127001244287006),(596,833264898855452814),(598,103366643654702),(601,1040455773099507878),(611,1837523630058872904),(616,264949393471234821048244518918),(623,113810863341614),(627,222653386473478),(630,4021768550023289962530),(632,15906717868),(633,15906472108),(634,120410617757883),(637,481935193277063238),(643,32342455289248690408390690),(647,63779392602162),(649,224852409729030),(650,134705409581170),(651,30790016974870),(652,124808731189362),(654,134155586650226),(655,134154512908402),(660,4206344092544605233186),(661,16443416690),(662,16443154546),(666,950379),(667,127008761389254),(676,416),(677,213857293451270),(678,1504313882482171974),(679,216056316706822),(680,1747451636638908488),(681,14315123789751604543522),(682,1837523629186318408),(684,15089887040847405711394),(685,1914056233065988110),(686,3449143),(687,120409074057391),(688,3514655),(689,3547451),(690,481935743771099215),(693,23575750736072334194630662),(694,428),(697,9529860139),(702,127008761110697),(704,1012735900393213761052850970642),(705,127008761307337),(706,4317051569790144544820),(707,1179681),(709,3186987),(710,55497419007053436558229603100800909382),(712,3350827),(716,247617025508246573941046968348),(718,3547439),(720,2140029502325308669958),(722,30225322453892447099748358),(724,26297162157928486757777430),(725,3547447),(726,3514715),(727,517973337956999210),(728,119861331779699),(731,10551929453568162258970),(736,3547457),(737,11437373169657520209951),(738,16616546745664767841152858179516882950),(740,30226429398166602210934808),(742,15052993577442018517068),(746,396364600662482975),(747,777456569993672701235324846086),(748,27506272499040244306853919),(754,127008761372873),(755,3514703),(757,16617195862012035674647215643683971087),(759,1585320401255530513),(761,124257096343666),(762,3959832602),(763,3514711),(764,1364706691409035286),(767,424),(769,103366643867762),(770,458784),(773,3948067152569081397327),(776,8043600157041654235167),(779,73753035258635561605455986),(780,8523377664983972364403),(782,827043686533867342118183862342),(784,3481959),(786,927841585306673206),(788,31737512876698645807292456),(789,31738066224962816010682402),(791,100616656707630),(794,981897974974750798),(797,7181303856),(803,3449203),(805,481935193746874447),(806,59378997002272),(811,517946396431958042),(812,17594266632214),(813,3691249689),(816,1017933376915914866),(817,12322888965331752706122),(819,70730204155692638603051034),(826,1058466873409683661),(831,113811266068653),(837,14021155919491226230882),(852,15435874337),(856,129207784415402),(862,253969),(876,102816149545006),(881,129208053096635),(887,120960977617053),(889,10552181678238582693913),(893,12618090910408166268950),(894,1017933926738862194),(896,32040223946947669793529928),(897,8338914727845095194738),(898,1504255607157899278),(899,409868250168680467),(903,98967590600800),(913,127008761045161),(937,8043744286519219970071),(939,1666451723256750181),(940,6510018591),(942,13208337187768711716937),(948,9731956782),(962,986407080079966322),(965,1504255607157899334),(969,252219173399379990),(972,1017928977057505394),(974,53332220182560),(977,517972787932479526),(979,8154429267762761384050),(980,8486484160886587252763),(982,3959832618),(985,7181500496),(988,29319698112917294823981078),(989,876636),(991,53332488618016),(992,63779392733266),(996,1040455772025569454),(999,58827831918639),(1004,990895282450432033),(1005,1035945575932575886),(1006,3547423),(1007,1058448728514674830),(1008,11142297321521979711530),(1009,1040455773166624934),(1010,385056),(1012,15385386260885707923482),(1013,129207784538284),(1014,26391433527334),(1015,842268247806033966),(1017,463901001410535438),(1018,12618090908207934595091),(1020,1612398074918617126),(1028,53332421574688),(1031,255041945181199821217651351566),(1032,1044962122311065775),(1033,436899196801646618),(1034,13355924644558925160495),(1035,3514721),(1037,436899197003104288),(1038,3481935),(1039,93693927983656080322551830),(1040,522470889196224544),(1041,3383643),(1042,3416379),(1048,981897974974726225),(1049,3449175),(1051,3959767066),(1055,3416445),(1058,1585320401323024416),(1063,23689822240),(1065,15704367200),(1069,3416411),(1073,11031603344631304355874),(1074,1040432130981970062),(1075,1040443126635159694),(1077,15089887043596923052066),(1078,393248),(1080,1053905541636317214),(1082,1053968764360220768),(1087,3481969),(1088,53332488683599),(1089,14631010397),(1090,15906513068),(1091,14295900304),(1094,120410080493651),(1095,792727553399988360),(1096,9664077854),(1097,1058470169796755610),(1100,842273746773524594),(1101,842273747041992818),(1104,113256140496911),(1105,1058466323049865370),(1106,986400482137440410),(1107,199018786078794),(1108,13208332681418425950255),(1111,15772434587),(1115,113808983597131),(1120,1035927976296177703),(1121,3481963),(1123,103915594293390),(1124,96218677321870),(1126,3416427),(1127,13355960682153647882282),(1129,25502244956),(1133,3449191),(1135,13960339611),(1138,120410617782426),(1139,481935193209561117),(1140,119311374598343),(1141,436899197539975200),(1143,986407080079573106),(1144,21476286496),(1145,124259244089458),(1148,53332220174368),(1150,124807925784691),(1152,1058472919918108847),(1154,53332421525578),(1159,7505387856700126030729720984199195),(1163,13825605713),(1165,916146359274931756155043266610),(1168,96768432914478),(1170,53331615809565),(1172,120960977576123),(1173,1657384043413250121),(1176,128652524994609),(1177,48384350666774),(1178,96768164479022),(1181,124257364779122),(1183,126455716888743),(1187,8523382168583667310797),(1189,941366135265755279),(1195,97318524526625),(1201,14630494238),(1202,6973707030560253460595),(1203,1657384043010449455),(1208,13960339627),(1209,208914994782300),(1210,130306826453197),(1211,842274297670320242),(1212,129208119345182),(1215,127005875372078),(1217,120960977551517),(1218,1035941169831927838),(1221,120960977657970),(1222,129207382007965),(1223,12986944727088460570656),(1224,55497419007054343473973257905663180870),(1226,842273197286178931),(1229,129205234262173),(1230,1058442131243597990),(1231,1842027226665984034),(1232,115461271756914),(1235,10551929453568162258958),(1238,8560329705972183711912),(1245,7969754636150751019153),(1246,1062978719843696715),(1250,1058472919582457970),(1255,69823399137573463825432678),(1257,6368939089060275454118814315561000),(1265,1711543786435682336),(1268,102816485294234),(1269,1058449279075868826),(1270,113813011087535),(1272,1035927981598785678),(1275,10551947455322220896270),(1277,12617969311018801094687),(1279,127557845844085),(1282,103916131229846),(1285,96768768688283),(1287,98967590600734),(1289,101716571013289),(1295,8634112154473641828406),(1296,134702658117747),(1297,15704367134),(1300,8338910223695779127410),(1301,481938492617252896),(1304,8671010163818981802098),(1305,12214255663),(1306,121510330515570),(1307,13355929156955920621615),(1308,119853277749278),(1309,11437373171306787553299),(1311,12322906976431257542670),(1312,1053967119656853683),(1313,1058472370632253615),(1314,8634098664021563957402),(1315,134155989352537),(1319,124806650757288),(1329,15772434607),(1331,1040432681274720431),(1333,70730646877534465519370282),(1334,58827831894042),(1336,824251650273296430),(1337,8486430115490425069607),(1339,981897975645864011),(1341,287),(1343,100949106358957323512569887),(1344,11437373169657520111647),(1345,202317387923503),(1348,8634112156672665083962),(1349,777516413888008653463013933100),(1350,17044175241230),(1355,458800),(1357,927843783725760544),(1358,747805852612901954708832616486),(1359,432),(1361,6863017558368784269427),(1363,1414224295198384181),(1366,104576326557677776622018591),(1372,1414189110826254383),(1375,55617339620463924637597727),(1376,1245217),(1377,936862535234707471),(1379,1277985),(1380,884828),(1383,13356496678130075566154),(1384,10551893411576601034759),(1385,108202661326189092844003375),(1386,117269494108169190139822114),(1389,128105655492774),(1393,1035941726299537583),(1394,11812429870),(1397,12618469225971206258775),(1398,6510313504),(1399,63229100089386),(1401,517964540790104090),(1403,10551893420373029634070),(1404,12765664862997775466522),(1406,23689691153),(1410,15089918592433411866656),(1413,517967289569173578),(1415,851283145185796126),(1416,128656685768782),(1418,7859141725703172726934),(1419,101716369547294),(1420,111829881506892948957519927),(1422,1053962166686457949),(1424,8633567165039774171176),(1429,1711496515086417998),(1433,11409670193),(1436,1630431714076123171),(1437,202317320953873),(1440,93469629595694),(1443,113256207884318),(1444,13825064993),(1447,8671005662968670707854),(1449,12765664863547799822362),(1454,104580717400684026562592794),(1455,102814739865633),(1456,21475295279),(1458,166029410222094),(1460,202317388120111),(1464,103367400792108542871592982),(1465,15385638519639512858650),(1469,15704342561),(1472,14630469665),(1474,1873550777474736160),(1476,6979977264),(1477,8560329705974331482318),(1478,343),(1481,47834259308566),(1488,1585320401255989280),(1493,1585320401054588960),(1494,8670960626971792859293),(1495,53332421509152),(1501,262161),(1502,463919145969901590),(1506,3221479453),(1507,1058448728715903022),(1514,129207784562863),(1516,12322780866295170981919),(1519,58830382293040),(1520,13577857593819712462878),(1522,202317320814639),(1524,1657453312712900655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561602 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b4021886b0b99 0x1ca436f892502e2 0x10e04e83830c1a 0x10c033812301e9) (w 0x27408d80450aba 0x2eec003856a80d7 0x1b8403387e50182 0x269c2db806b0e42)) (q (w 0x1142b0855d0016 0x103c00081670ada 0x1c6a000c00f006e 0x6d4355842b131a) (w 0x20c312892515da 0x2f61c185b90e1a 0x3d61d8865b0b91 0x12dc3d9898d0e5d))) (q (q (w 0x2114356842b01ea 0x2a6c17f892502e2 0xe0c30687290e5a 0x992084c0bd079e) (w 0xfc41c185b9036a 0x264084411b91f2 0xf2c4364099817a 0x1b84132810995da)) (q (w 0x2643a687490e42 0x2661c18637017a 0x29cc0608bbb0ad5 0x269c2db86e1000e) (w 0x14c005810b00ce 0x15842ae809902ce 0xdc000856d008a 0x10ac4c54001801e)))) (q (q (q (w 0xab447280bb08b2 0x21c25386170a56 0x1c0c1cf88ef0f0a 0x23405d87b880a7) (w 0x102409c869511ca 0xe7c17f805307e2 0xa741ee405380de 0x158418982a101c6)) (q (w 0xe7c1c1856d0c6e 0x11fc029820908fe 0x3c01b806f0e06 0x2c0b340538002) (w 0xf7409282a88017 0x11c40248043053a 0x10e1c18637013a 0x21b4576886b007d))) (q (q (w 0x10c3a486e10c0a 0xe0c2b6860d0bee 0x59c005809d06f6 0x3c01b840f00a6) (w 0x2e037800a8087 0x1260b081230295 0x14e19b8ba11061 0xfac1f683990805)) (q (w 0x3040248240811b 0x273a024c205047a 0x2f624c846f0802 0x5ca085c2d301fd) (w 0xbbc4698395087e 0x246c28883c7075e 0x157432a820508f2 0x152446680450c8e))))) (q (q (q (q (w 0x3143b086e50182 0xe0c31b84e31256 0x47601787648183 0x482094c12905cd) (w 0xe12090c3870856 0xf542158725021e 0x1ca439088f9108a 0x179c1c1860d0dbe)) (q (w 0x15a2087c0bb0ada 0x13e002804f0a9e 0x17bc33c407180e2 0xa744c8414b8e4a) (w 0xfcc1b388450572 0x2d1c02d414f87ea 0xf8c0a7816680b7 0x27c06a8b92829f))) (q (q (w 0xae45698a3b0252 0x2a7c2d584c50286 0x14420b9c04511b6 0x13844de41b588f6) (w 0x55e0de81568383 0x17a0cfc19f00bd 0x66c02f41938326 0x5560aa805e8337)) (q (w 0x17a0e7c1cf00bd 0x7c402f405980b2 0x6460c8805e83ab 0x17a0ecc8c700bd) (w 0x6f44d641db9192 0x78e182805e83c3 0x1f220f3c9f100bd 0x282c02f41f1837a)))) (q (q (q (w 0x826509805e83ef 0x17a106c7df00bd 0x204402f421d90ca 0x5d60de81748443) (w 0x17a112c9ed00bd 0x298c02f42279486 0x91e0de893e8453 0x17a0acc1bd02b1)) (q (w 0x27ac02f41bd8e46 0x9665ea805e849f 0x17a132c55f00bd 0xefc02f41b18362) (w 0xa6e533805e84e3 0x17a150c90100bd 0x2b8c02f42a9933a 0x45e08b805e8557))) (q (q (w 0x17a156c40500bd 0x108c02f42b38cfe 0x3a6074805e856b 0x17a14fc29f00bd) (w 0x12a402f4145828a 0xb3e4ab805e858b 0x17a10dc21b00bd 0x219c02f42e1877a)) (q (w 0x7be0f7805e85cf 0x17a165c2cb00bd 0xaf402f405780ae 0xa6014805e857b) (w 0x12ca02fc02102cd 0x2c6423f42ed949e 0x2d4c0b342fd88ee 0xc0609d8b4085ff)))))) (q (q (q (q (q (w 0xe3c5c9800903a1 0x3b439283f50186 0x27405d803b07c2 0x1b1439385b7134e) (w 0xe0c30686df0e52 0x59c19e8a9f0fba 0x68c4dd8a0e81db 0x123c244850c83a3)) (q (w 0xddc1b68050860b 0x2ec1f084870e4a 0x51c23886590076 0x1cb436f84c50472) (w 0x12d44ff4051867a 0xabc1c384a30a1e 0x90404383ed07d6 0x11446d8a9f0b56))) (q (q (w 0x20241d485c88627 0xdc41b681e307b6 0xf84243814b0e4a 0x11c432c803b0176) (w 0x10240288313046e 0x1d6412882570d2a 0x1b1400080ed079e 0x15b440b87270e52)) (q (w 0xc1411740518e5a 0x1314022864701db 0x1f94028822f840a 0x2b240bf81c080a3) (w 0x1b3c4b187ad120a 0x2e041c78325018a 0x1f620e0c20500be 0x13840dd8ac90856)))) (q (q (q (w 0x5fc05d84d90d62 0x117410287ad064a 0x6d2028c0510906 0x152c0dac61b0726) (w 0x152a0ddc5590aa6 0x77c1208a3b013e 0x13b417a849483bf 0xdc44f183570a8e)) (q (w 0x2ebc404843106ba 0x640a5872500aa 0x15b440b85ad0dbe 0xe0c2dc82970caa) (w 0x16dc1f181668627 0xc4c390810f0082 0x1b142b68561102e 0x128a087c0510e4e))) (q (q (w 0x15ac27b83138012 0x8543d48bbb0a52 0x21b402288db08e2 0xa4c12986550636) (w 0x1b3a10ac3830b72 0x80c10a81f383e6 0x274c0938235046e 0xa4c18d816504a6)) (q (w 0x131419e801910da 0x19542dc810f00a2 0x85654f85630706 0x15ac27b83130e99) (w 0x236c35e85290446 0x195418d886d008a 0x16e4149847104a6 0x8dc11a81270706))))) (q (q (q (q (w 0x158c12989d30406 0xa4c4368165153e 0xe0c32a831b0b72 0xf8c01f81668407) (w 0x1b3c364899f15da 0x274c09382370406 0xa4c18d816504a6 0x18342dc84c510da)) (q (w 0x2a7c2b183830caa 0x1b3a01fc56d0bee 0x59601b812780b6 0x43c0288215007e) (w 0x109c01d8120807f 0x43e18783e11146 0x89a01fc7e5007d 0x80e01f81218042))) (q (q (w 0xfd456484eb0b19 0x2d1c1e8846108d2 0x85602f82b90222 0x10ac2cc86750215) (w 0x14ac2a1854509d6 0x42e18d840f0a46 0x17d4120814701e1 0xeac085851f03f6)) (q (w 0x2742ea8b93070e 0x103c18d82150d9e 0xe0c32a860d098a 0x17dc2f38a9f0b56) (w 0xae456380d70ada 0x236c5a4816b0d52 0x1612078c05f008a 0x13841fa84db154e)))) (q (q (q (w 0x22041e882f505ee 0x2d1c22986631592 0x183402f81111472 0x179c54f85630706) (w 0x12dc1ff410b8ada 0xe24289849f0bfa 0x17545c98ad1016a 0x2740ce81150722)) (q (w 0x3c45c0810b0d9e 0x2d2405482b902d6 0x144354845d1582 0x158c3ee803f00be) (w 0x15b42d685f7153e 0x2a6101804511b6 0x5fc027881f07b1 0x1afc0f281c70fe6))) (q (q (w 0x161c02e81111472 0x2e0402f81431476 0x95402385a4816b 0x2d8408a87f30302) (w 0x2d436781e5038e 0x2d2400c8b810636 0x1aa422e814302e6 0x16e401f805f00a2)) (q (w 0x16ac2ce83830caa 0x15b42d68a9f0ac6 0x2ec087403f8152 0xfd438040518b6e) (w 0x1c9c58587248153 0x1e604e8078816b 0x27c06480030add 0xe28b85f5012e))))))) (q (q (q (q (q (q (w 0xe742058a350799 0x6fc14840c98a56 0x3c62e085ab0ac6 0x42e04f81410481) (w 0x652087c0f1153d 0x1c820b5c0450c8e 0x1ae362872700d6 0x1314035820501d9)) (q (w 0x22a076c0450c8e 0x5ce3f58309115e 0x195c28880bb1119 0x6560228647040a) (w 0x6fe39380010d89 0xe1c29e84a707d1 0x143428882510a46 0x16ac23b8205047a))) (q (q (w 0x6fc0228647153e 0x21c239802102e6 0x23601f8139011a 0x1c9c362845d00a1) (w 0xc3c26d817f032a 0x1aa028ca9f0fba 0x13540ca406b88ba 0x9020cac47702fe)) (q (w 0x1c141eb803b0602 0x341a542038f16 0x27419280f30092 0xbd410186cf00ce) (w 0x3b45a4819509b6 0x126403582050a22 0x2a7c2d5840f007e 0x114323856d0bce)))) (q (q (q (w 0x9f2006c47700a2 0xac454186bf09d6 0x1c143c58367009a 0x1b9c01280f080a3) (w 0xbd43f28b4900a2 0x144418284db0726 0x1ac10281950216 0xe0c31b8477081e)) (q (w 0x179c54f85630b56 0x6402286470ada 0x360b38173001a 0x6fa028c4f3011a) (w 0x6540df406b88ba 0x136c00c800d0042 0x36028830902e6 0x191c2888205037d))) (q (q (w 0x844a38387008a 0x340b6888512ea 0x1440b98477007e 0x70417e8b80801b) (w 0x191c01f822f00a3 0x252c1ad408d808a 0x14f425e84a706a6 0x714183816b0a46)) (q (w 0x115426b869508ee 0x1c9405a838f05ea 0x15b42fb808d0e4e 0x11cc0b384f3001a) (w 0x104393408d807e 0x2340068041845e 0x191c028805e816b 0x3b601f8051808a))))) (q (q (q (q (w 0x23405a806b001a 0x19e457e814a811b 0x5f436740b58e4e 0x78c11780b482d7) (w 0x78c2c3800d011a 0x3b4035408d811a 0x34046804101db 0xfc028845c8083)) (q (w 0x3402080518fca 0x11cc0a886c4801b 0x8cc39280b503c6 0x6419e803f0932) (w 0x1872020c7e5045e 0x2362ee855505ae 0x1040df87e5045d 0x94c12a81ae8083))) (q (q (w 0x1afc36887ad0006 0x44c207805f098a 0x4940dd40b58222 0x954085830504de) (w 0x16ac2b1864704a6 0x2d454f8045021e 0x2d6102805f098a 0x19c2e1816115a9)) (q (w 0x13140c586cf0b16 0x1dac373820500be 0x942ac81b48217 0x42c5b0825304aa) (w 0x16e42d585630c8e 0x1eb41c18a9f008a 0x2d4373876b0e8e 0x1264262845d040a)))) (q (q (q (w 0x10402f800d034a 0x2482012c019007e 0x64c2c382cf00aa 0x940288041001a) (w 0x940768040801b 0x11fc12c400d801a 0xfc00687e5004b 0x14602187268083)) (q (w 0x1b9c3b584330e8d 0x14400f804308e2 0x34262849d0082 0x5fc1d2401f807e) (w 0x11fc18a89c50116 0x2e02020c03f001a 0x2a7c2b18041062e 0x8423f84c5093a))) (q (q (w 0x7c22e803f001a 0xbd40c288ce801b 0x1c3ed85c50092 0x269c2db80670076) (w 0x2a7c2d587dd013a 0xc140b38549119a 0x7e0228647040a 0x144417c83ad0889)) (q (w 0x21d45678ac90386 0xd0437388530e8e 0x152446682330132 0x191c1028305081e) (w 0x3d201fc00d008a 0x2bb447c8171096e 0x1b5436786c917c2 0x18dc30683cf007e)))))) (q (q (q (q (q (w 0x191c10283050706 0xfe006806b008a 0x27437382230e8d 0x191c10283050002) (w 0x2d1c08d4041808a 0x59c02086cf0d92 0x814182808f007e 0x114323801900d6)) (q (w 0x15445b403f801a 0x1c9c0a58487114e 0xe0c3068a890e5e 0xfc0068549119a) (w 0x3406083248083 0x22e3d4811c80a3 0x4543af405180a2 0x264028801e8133))) (q (q (w 0x16e404780e3052e 0x3454f85630706 0x7cc0208205007e 0x7e01f8165007e) (w 0x16ac033812305dd 0xfe102805f153e 0x1afc283828f0005 0x23341e38527007e)) (q (w 0xc142868b190a92 0x191c23c85110726 0x35c02f8205008a 0x2dec354845d158e) (w 0xd3a00fc00d003e 0x2eec343403f83d2 0xec1aa87208083 0xabc17a834306ba)))) (q (q (q (w 0x22a44538be516ca 0x1cb4544872f0286 0x2a7c2ce83830c6e 0x1524466804511b6) (w 0x7a028c01f001a 0x8143e740998fca 0x50c0ef805e816b 0x1bb43bf809901e2)) (q (w 0x1441028305016a 0x16742d58647003e 0x7e0068a9f008a 0x269c2db80070091) (w 0x1a52003c067013a 0x6fc24b80bd0de6 0x2a7c3ee801f0d8a 0x113c33740498e4e))) (q (q (w 0x2f41f8835100aa 0x1462f2846f092e 0x27409780190e49 0xcf42c1804902ce) (w 0x1264242872700d6 0x7c362800d0dbe 0x19e16f84c68093 0x141c11181e90651)) (q (w 0x7c02186e70e8e 0x1143238205060a 0x2f8401f8baa8087 0x1b3c35f86c910da) (w 0x183400f84990086 0x94c00683830c6e 0x1542b9403f84aa 0x1c20f886d0f5a))))) (q (q (q (q (w 0x8cc01f805102ce 0xe0c30685b9090a 0x81454f85ab0fba 0x181412b800d011e) (w 0x1e00f80490932 0x170c001840f05a9 0x14d42938507051e 0xc1454f85ab00be)) (q (w 0x2b1c06b80450c8e 0x2dec10287ad024a 0x1e003845d001a 0x4941bf401f8fca) (w 0x10e22e801e807f 0x3400f87cf16f5 0x1e0218205000e 0x1cbc39486df072d))) (q (q (w 0x1174003800d003f 0x102c1ce83cc8087 0x12602b852b088e 0x1dfc0a382b70945) (w 0x6bc2eb8b2109ee 0x7a429483970876 0x2a7c2b180e315da 0xc6c436804511b6)) (q (w 0xa4c12a82530caa 0x10c00383830b72 0x2345884051801a 0x1a8c344879d0092) (w 0x10fc27c8b1d0d76 0xe5c221843b0862 0x2bb45dd8529133e 0x15b42f3886d01c6)))) (q (q (q (w 0x94c1c186550636 0x34003865b0c0a 0x3400382c100a2 0x7f400140498fca) (w 0x10c431d828f0a52 0x38c27187bb08d6 0x195418d81130222 0xe5bd805f0706)) (q (w 0x94c0fe85c30d9d 0x1b9c3b5885305c6 0x2dec54f85ab0006 0x34003804300be) (w 0x1b441cb40038092 0x3fa003c6d70d7e 0x10c4576400d858e 0x10e00187130e22))) (q (q (w 0x15b42d6890f15f1 0x152446680450c8e 0x7741dd4049871e 0x19e402a892106ae) (w 0x229c59d817f05ea 0x1c9c54484e315de 0xe0c31b872f0e5a 0x2bb2028c549119a)) (q (w 0x22c02bc15b163a 0x1dbc0ad877080d7 0x1641f2801900d6 0x6402b876480d7) (w 0x1f6c17a8acf155a 0x1524466856d0b5a 0x1ac0b383e500a2 0x15e498886c80a3)))))))) (q (q (q (q (q (q (q (w 0x138c576831b0791 0x38c231804100ae 0x1f741c186550c6e 0xec02a8493153e) (w 0xf94035816700a2 0x1b3c08486d68083 0x10436a86bf0da2 0x1061f283830c6e)) (q (w 0x104021806f169d 0xc02082d90006 0x10c02a83a28087 0x19e2021c0030d86) (w 0x1460ee82ad007a 0x1c92035c2b304e1 0x146397872700a2 0x1be3b38b3b0d01))) (q (q (w 0x234c18f82db0659 0x23ac40d882104d2 0x1bc21880c504ea 0x16f4411883f10fe) (w 0xcf414a85b90b76 0x22434f408b82d6 0xc8421a85550f26 0x9a41ba825104c6)) (q (w 0x6743418abf0c9a 0x1b9c3b5875f10a6 0xab40b580510116 0x642f9806b03ba) (w 0x10c02083e50902 0x640a887108083 0xc04186c308de 0x10e0208499067a)))) (q (q (q (w 0x2e2028c0410542 0x20403080630816 0xdf40a283a104c6 0x24d40c88971014a) (w 0x1f8c10d8331043a 0x14402c8155090a 0x2f2021c0410086 0xb62028c4730546)) (q (w 0xc0208043004a 0x2c40db83f680c3 0xee428a8617015a 0xab408b81bd02d6) (w 0x98c14d820f0262 0xb40bf8191014a 0x87449a82e7010e 0x64165801f0662))) (q (q (w 0x1040308155004a 0x48400fc0590086 0x1241888b80804b 0x15423c87db05ea) (w 0x17c01085870d52 0x4c416782b2805b 0x154538802d0be6 0x945bd84810b0e)) (q (w 0xc00f821f08ba 0x161c0148ac6804b 0xc10f80210202 0x28ca00fc01f004a) (w 0x7a012c01f0006 0x11dc3e040298fca 0x138429f82f509ba 0x5fc0c08277155a))))) (q (q (q (q (w 0x2a5c42d86370402 0xe0c2fa883715e6 0x67437381e50a92 0xe3c24c801f0222) (w 0x117402f80191702 0x1132016c029083a 0x205c380837107ea 0x2b242b68525063e)) (q (w 0x1b3c51c8453120a 0xcf41c7802d0da2 0x645c0805f098a 0x15f4145402d8052) (w 0x107400c802d08fe 0x960148021004a 0xe841ac80350019 0x2e040628a6c801b))) (q (q (w 0x945bd845d003e 0x1b5a00fc0190052 0x7c012801905aa 0x1b0c0008712803f) (w 0x2a2a000c01f0006 0x7a404685590b22 0x20941d8843f03d6 0x1efc4368baf103a)) (q (w 0xd9c2ff85490f3a 0x1afc36886c90d9e 0x131400f81bf001e 0x2c01b40258002) (w 0x7c00186c30e26 0x2074306814e8017 0x17fc1c188f910fe 0x7c364840f098a)))) (q (q (q (w 0x1b3c02d89790daa 0x94005801f001e 0x72c1b48348804b 0x963f280248053) (w 0x23e43d98b0500cd 0x19341b386d10d7e 0xd9c36b8a231456 0x9400786cf0d92)) (q (w 0x3a000c001003e 0x1c000800b003e 0x1c42000c001004a 0x914518400b975e) (w 0x7e2007c47f01b2 0x1aa415c80258ed2 0x17fc3108b4900be 0x2ef2016c001003e))) (q (q (w 0x12d40438a21148e 0x4ec24f824d0492 0xb45bd87a308f2 0x2d2415c8ac104c6) (w 0x17c35485ff0c42 0xc000821f003e 0x12042f982bc805b 0xae42ff8621004a)) (q (w 0x7c354805f1692 0xb40008003043e 0x5641238038804b 0xb401d830a805b) (w 0xae4080813b02b2 0x1b3a016c05f0d52 0x2e0201aca7f0cc6 0x17d405d84130852)))))) (q (q (q (q (q (w 0x21c0fd8b93070e 0x2b04131824d0492 0xde17a805f0572 0x2dec26e84e112cd) (w 0x5fc0c384771142 0x11740e384a50396 0x17c00f8b490572 0x4ec01b404183ca)) (q (w 0x9401a82f50082 0x21fc203881d0c42 0x2d2422e86a90bfe 0xc000821f00be) (w 0x161c0004025803e 0xbb41548a40806b 0xa6c25982cf03aa 0x8400f815512fe))) (q (q (w 0x2b041318035004a 0xde0018001043e 0x3941c780cf1701 0x1f40fd85110062) (w 0x2594551824908ee 0x84080801f0966 0x2b0402f8263158e 0x5d2020c003043e)) (q (w 0x394077815d0046 0x4cc502807d0346 0x98c080824b0432 0xc40018001043e) (w 0x24cc1fa827c8087 0x13ac0b486291726 0x2d1c4b383d11712 0x72c450804d0096)))) (q (q (q (w 0x21c0f283330522 0x18342dc8ac70086 0x49456083830c6e 0x191c020813b038e) (w 0x101c01a8025008a 0x7c5a4805f0bfe 0x1f62020c001006e 0xc3458a86b10896)) (q (w 0x3c45780330332 0x54c2f9813102be 0x7c51880d908fe 0x10413180210202) (w 0xd40128ac1158e 0x3e0018001043e 0x28dc31985631571 0x7ec22e8b7b08ee))) (q (q (w 0x7c01082490966 0x2dec271803704c6 0x2b0401a8025001e 0xce0008003043e) (w 0x10ac29e852312e5 0x43421384bd081a 0x13345c082f5019e 0x1654466883f102a)) (q (w 0x138c019813b038e 0x11740078b7b030e 0xdc131801f1692 0x2b0401a8025158e) (w 0x60008003043e 0x1b8c000400384d6 0x1dbc42985ae801f 0x1d3449286b8803f))))) (q (q (q (q (w 0x2654000402595de 0xd60cd80008067 0x200fc01f0ee1 0xa1c00040378422) (w 0x10e0cb80008083 0x2024c1a10001 0x344000406181a6 0x19e066800080c7)) (q (w 0x2035c2810001 0x9fc000407d8506 0x20e14280008103 0x2044c0030311) (w 0xa24000408b8426 0x23e3cc8000811b 0x204cc8990001 0x13d400040a59126))) (q (q (w 0x2c649d8000815b 0x205ac0030b41 0x1b400040bd841a 0x3060fa800080db) (w 0x2062c20b0001 0xc54e40cd92ee 0x3464d08000819f 0x2069c27b0001)) (q (w 0xc06540d98db2 0x38e3f780008197 0x2063c003018d 0x24a400040ed961e) (w 0x3c65af800081df 0x2084c4ad0001 0x226c000410b8c06 0x43e1278000821b)))) (q (q (q (w 0x208acbc70001 0xdcc0004117869a 0x4760a680008237 0x2090c2650001) (w 0x5ec0004015802a 0x4be15580008247 0x2099cadb0001 0x27a400041459452)) (q (w 0x52e001818c828f 0x20a6cbad0001 0x3ac000414f856a 0x3a6074800081d7) (w 0x2083c1070001 0x39c0004151853e 0x56e4cd800081cf 0x206ec0dd0001))) (q (q (w 0x126c000415d842e 0xe00180688003 0x211417a842b1305 0x942718a6b099a) (w 0x17fc46183830c1a 0x1a60ed8130804b 0x14420afc1a710d9 0x24c0398075143e)) (q (w 0x1d60af80b480e7 0x1b60a3806d00d1 0x24e35d89250e9d 0x9604980750049) (w 0x9435a8b331789 0x3ec002803b00c6 0x19640398a9f0fba 0x11432380330176))))))) (q (q (q (q (q (q (w 0x140d686ce800b 0xd400c803300c6 0x11e43454005801e 0x2dec56386a900c6) (w 0x17fc32a88c3000a 0xeca002c00f0706 0xba412d40258076 0x23406f87850262)) (q (w 0x8b414c813901fe 0x9b400e88e50146 0x4ac030839f00d6 0x1400784810dfa) (w 0x94120401d806a 0x16ac3ee809d134e 0x7ec478800705b2 0x6ac35540078106))) (q (q (w 0x6b2012c6dd0e2a 0x2ec03180250b6e 0xe0c2dc8167000e 0x1d1a003ca9f0fba) (w 0x1b3c3b786e700f2 0x59c20780070e26 0x3c01a8019003a 0x71405b4007800a)) (q (w 0x4421580a701de 0x23409887bb04ce 0x2b042c3806300d6 0x2dec0588035158e) (w 0x1400381010042 0x482002c00f0902 0x18bc00a40078116 0x249433e401184c2)))) (q (q (q (w 0xa540f680d902f2 0x6408b806b0366 0xe0c2dc80110182 0x14090803500c2) (w 0x230c030868a803b 0x21d41c185ff0caa 0x1c007801d0ee2 0xd408b4007800a)) (q (w 0x140038ac70022 0x1e14e8748800b 0x3da005c6250015 0x15ac28988130b9a) (w 0x1d4c04a809b0dba 0x59c07c85b701f6 0xe0c3068a9f0fba 0x3e02286470eae))) (q (q (w 0x23e44228b39068d 0x179c1c1860d06ce 0x1c2ff88c30ada 0x22200ec3830c6e) (w 0x24ac0d385510b16 0x2bbc2718bdf0876 0x1d943b38171108a 0x18dc30687450ec2)) (q (w 0x2c4453540258706 0x74595407386ce 0xe0c32a84830452 0x52203ac02f0862) (w 0x30c20a83df067e 0x9cc1c7809d134e 0x1cc092807502ce 0x945d7843106ee))))) (q (q (q (q (w 0x2c3ee85f70b5a 0x16c1148a9f0ada 0xb7c3ae40738906 0x1d940b8884501ea) (w 0x17fc310860d0e8a 0x1e61c18637000e 0x245c05d876901cd 0x14c03c8baf005e)) (q (w 0x8a423b83830c1a 0x14097800b079e 0x59c53d80dc80a7 0x4bc002800b00a6) (w 0x2ec01d80e680a7 0x3d203cc0f901fa 0x21140b884e31256 0x1d143b2876711f2))) (q (q (w 0x18dc00383cf0c1a 0xd9c59540898706 0x19540448baf0862 0x2ac3a240898706) (w 0x742188b2a8127 0x27404983830caa 0x1f7404481670b6e 0x16c029800b153e)) (q (w 0x2e002812f00e6 0x53a00ec05502a1 0xfb2005c00b0222 0x21c1a882390ff2) (w 0x37403c829302ce 0x17fc2e087dd0c42 0x1c4c1148477153e 0x14e005876f0d9e)))) (q (q (q (w 0xec469841101f5 0x7c567817f03ce 0x1dac36783970ee2 0x1f743b8875f0dce) (w 0x17fc46183830caa 0x2c0028053153e 0x7c00e8586803f 0x1c3c0ea81d2803b)) (q (w 0xe1c25280d10276 0x120c2ff8b930c42 0x1d1c15c822908ee 0x67c2c3801d03de) (w 0x7c02f809d0ede 0x7600587130d9e 0x176416d83610bd5 0xae43058bbd05d6))) (q (q (w 0x1dc4097874714ee 0x7c02f809d003a 0x1dbc3b586e70ebe 0x1400587130d9e) (w 0x7615782d08017 0x7e1f685b107dd 0x5fc1ad801d1681 0x229c577805505ea)) (q (w 0x1d943b3847900de 0xe3406d886c803b 0xd741ab82f5120a 0x15c3df89e300aa) (w 0x17043768779163a 0x230c00e8655153e 0x8a41c186370bfe 0x1a9c17040538906)))))) (q (q (q (q (q (w 0x19641578065017e 0x21c06987a308e2 0x5412580350276 0x38c09880c104ba) (w 0x15e008805d00aa 0x20a032c4310f75 0x38c06080350362 0x72037c01100aa)) (q (w 0x18dc2ff88c300ca 0x14c24182290706 0x14e02a80e2803b 0x196010806f0b0d) (w 0x73c098825d0029 0x72037c0110322 0x76002800b00ca 0x1dc402b8bbb0d05))) (q (q (w 0x74367876f0ebe 0x120c114800500ca 0xe442c0401d8016 0x263c15c8b71031e) (w 0x1d9c3a7875b06ce 0x2a7c3ee86ed0efe 0x16b42fb85e70c1a 0xe0c31b80070ada)) (q (w 0x16c03a802480af 0x1ce31a8b2a80cb 0x1c1c59c80090a95 0x13ec4228a3f05e2) (w 0x1cc1b388f905f6 0x19542f388c3000e 0x15c012860d0c6e 0xe0c2b685ff00ca)))) (q (q (q (w 0x8a400e800500b6 0xe9c00140078906 0x1762001c2fb08f2 0x53c15c838f05f6) (w 0x2dec3548b811692 0x230c001400980be 0x15b438385ff0bce 0x1d7c3b88a770e8e)) (q (w 0x2400386cf0ede 0x142418229003a 0x1e01d8b328007 0x1fa436680fb052a) (w 0x185430785c10fba 0x5e405d8883108a 0x4740cf8115020e 0x2dcc5c240098116))) (q (q (w 0x43408380bb1106 0x12040478387006a 0xc08e80050012 0x1c4fb40098016) (w 0x1fa42dd8575052a 0x45408381790176 0x1592003c08b033e 0xe1c0c8810d0246)) (q (w 0x1dc4058808f0e1e 0x1b3c3af80070902 0x47400880050012 0x3a2003c00b0006) (w 0x84563814500ce 0x2c0088003000e 0xd40194003800a 0x1c4447386aa800b))))) (q (q (q (q (w 0x1e361871b0e1a 0x1c6c3868a2b0e25 0x186424b80a28013 0x1b3401e86728017) (w 0x7644886cf0dae 0x1da448b87bf0205 0x1954595828d03b2 0x1d7a012c8830706)) (q (w 0x220c57986cd001e 0x19c030800b02ce 0x1405d8003067a 0x1a9421c8b5c8017) (w 0x23f400f400f8d9a 0x21c07d803b017a 0x2ec2b686590ac2 0x216c17f8752803f))) (q (q (w 0x49c2a48659003e 0x7e44182290176 0xe6c3df802f1061 0x16dc0b380bb1106) (w 0x15b42b085ad001e 0x19c00f80bb000e 0x1e002800b00c2 0x2e029805500d1)) (q (w 0x140038067158d 0x4e43d3833a800b 0x82428a853d11d2 0x13c40de80a1097e) (w 0x9c035808d0236 0x1643b483810036 0x1e001806d0106 0xfa407f85190bc9)))) (q (q (q (w 0x3e09c8003054e 0x12ac16488f301fd 0xc3d3833b001e 0xc0c1b58318801f) (w 0x2dc0eb89fb0122 0x14dc25a8539171a 0x2416680af002e 0x22941c3842b0546)) (q (w 0x7ec52280ad084e 0x3c053802502ce 0x4b40dc81d30276 0x1c08f828d027e) (w 0x1da4013801b0702 0x1ac04180eb00b2 0x14001803500da 0x3e01180688013))) (q (q (w 0x14200bc08d0211 0x1164308401b8046 0x14c429980850122 0x221c255816300f6) (w 0x48c00e822506ba 0x137c030802b11be 0x4b400b811f0036 0x14075800b001e)) (q (w 0xd400480bb0006 0x199c42784188017 0x90c48b80610246 0x3c0fb80bb03ba) (w 0xd4004800301d6 0x6f2004c0050016 0x5fc09884cb08ee 0x19c0018007002e))))))))) (q (q (q (q (q (q (q (w 0x2dec27185ff1186 0x140758009158e 0xd40a340078006 0x16ec14a4009800e) (w 0x2b9409181dd16e6 0x34405d838700c2 0x1407580070012 0x10411840098006)) (q (w 0x14b40048ac71582 0x160028007006e 0x45408780c5027d 0x12140998220800f) (w 0x43400881d3000e 0x5412e82c500de 0x8c002800302aa 0x55400a825d058a))) (q (q (w 0x1f94001c003000a 0x4040728ac6800b 0x7243f082c2800f 0x52a004c1e5038e) (w 0x8ea005c1a910c6 0x20a007c1ff04a6 0x2304001401182fe 0x71c0fd8010802f)) (q (w 0x27408880170482 0x17fc203821f00be 0x4600180450aba 0x2a0c2a3846b0d9d) (w 0x3c0e382550016 0x1b4436a814316c2 0x87c26280110d7e 0x18dc2dc8549107e)))) (q (q (q (w 0x15742ff84070706 0x2dea008c003008a 0x954103804709a2 0x3c0e382410396) (w 0x44419980171502 0x17c001809d03ca 0x101c1c18637043e 0x3e022855d0bfe)) (q (w 0xabc4c2835d1585 0x2f940f288a70396 0x1b5c43881430f46 0x101c008800f0daa) (w 0xe0c2ff88cd0c6e 0x87c02f80030a92 0x50c3f6400f800a 0x5e2ad85fe8023))) (q (q (w 0x136a00dc0d507bd 0x5200ec3150092 0x1fd200fc26102a6 0x32c103839305ca) (w 0x2bdc0e5813b0282 0x158404e8b491142 0x2a7c2ce856d0bee 0xfc02f80450c8e)) (q (w 0x4442078a9f0b3a 0xc00281e5020a 0x12d40a584fe8047 0xabc27384b10b1e) (w 0x72c5c9813b0282 0x22841c78391002e 0x158404e8b491702 0x16742b685ad0bee))))) (q (q (q (q (w 0x17c1c18637153e 0x8c54f859d007e 0x1410f811103ca 0xca011c4c50006) (w 0x2284031801702fe 0x1408881e5158e 0xaec5c040258006 0x1402f8b7b1692)) (q (w 0x2a32011c023004a 0x87c04e81111142 0x2ec001800500be 0x52011c023001e) (w 0x72c09d801584c6 0x167456088a103ca 0x140118111153e 0x9600c80238006))) (q (q (w 0x9e021808d00f9 0x10429e84bf149d 0x148c0fd8081060e 0x7c423b850b0a22) (w 0xabc022864702ba 0xae02f838f1726 0x2a3420d803b026d 0x7c2017c56d0b5a)) (q (w 0xbc05d802b090a 0x27ec5c983f1055e 0x2b1c011821f013a 0x17dc5c0838f1582) (w 0x1402f80030ada 0x1fc003402b804a 0x4d4006803100ce 0x8c015801f0236)))) (q (q (q (w 0x145608ac70b0e 0x2e4c157802e800f 0x4d401880388057 0xaa017c159048e) (w 0x87c007809d0176 0x2e041c780070046 0x96002805f004a 0x94015c02f0029)) (q (w 0x161c00380230006 0x1e0028ac1158e 0x18dc4b384e10039 0x1b3c5ef83830dae) (w 0x76001800703ca 0xd1416982070455 0xb3428585110656 0x7842588477055e))) (q (q (w 0x17dc2f3838f02ae 0x8e02286470ada 0x404001803102e9 0x31c4b18af2804b) (w 0x2e2c23b8511040e 0x1b341c786bf0042 0x17c0228647000e 0x4b4012402f800a)) (q (w 0x1b4435f80210046 0xec3668ac70b0e 0x1674014804b005e 0x12d42b685e7153e) (w 0x740f2805f1712 0xc10f86c9168e 0x1c00286cf0226 0x3b40ad82a4803b)))))) (q (q (q (q (q (w 0xc0f28ac7003e 0x2d1c002801d0047 0x5ba00ec0070d9e 0x2ec03186cd057e) (w 0x292012c05f0042 0x4ec3d186d70092 0x1c36a8483002a 0x13ac0544029801e)) (q (w 0xbe28083d1089a 0xd742368aeb06a5 0x258c48282f5005e 0x79436786d1098a) (w 0x18dc2b688170bee 0xe3c19e80030706 0x17c00380190d9a 0x31c1e9402f800a))) (q (q (w 0xf7c13c8097013e 0xbc24281f1055e 0x1b3c08986bf043e 0xc2b685ad0bee) (w 0x1c00c86cd071e 0x72a017c00500be 0x4ec20b86fb00e2 0x8c00a896308da)) (q (w 0x64366838f005e 0x1b3c08c8ac10d7e 0x16b42fb800703ca 0xc54f859d0ada) (w 0x7419e800500be 0x26140128028802b 0x2b0456386cf00be 0x7600a8007000a)))) (q (q (q (w 0x1436780f1001d 0x161a003c007002a 0x1c5608ac70056 0x140018015003a) (w 0x3e15c801a800f 0x200acac10009 0x3c0014001800e 0x76224814c801f)) (q (w 0x157441988db0035 0x228415c81cb0b2e 0x6e001805f1692 0x2b1c031813507c1) (w 0x12dc2c24023800a 0x150c5b48435086e 0x954129800b07b2 0x1574079817f1502))) (q (q (w 0x442d6883f0c6e 0x15241c180450fe6 0x6c0118b810ada 0x274262800703ca) (w 0x1b9c3b5821f00be 0x435481111182 0x22000c003000a 0x3840bf86ef0bf2)) (q (w 0x4c05c80810106 0x18c00180c901fe 0x261400a801d038a 0x10a2004c00712f2) (w 0x169c1c3881d0a9a 0x22008c2410b52 0x440fd8027162e 0xc36a8143002a))))) (q (q (q (q (w 0x1c4bc898500c6 0x188c2ce80ce8013 0x139c0d28ad30b1e 0x21c04b81d10252) (w 0x794407804b0012 0x17c08084c5168e 0x25e436a81430d7e 0x740e28003043e)) (q (w 0x540038005158e 0x142c380231692 0x4a2004c0010d9e 0x3c569804b012e) (w 0x151a007c0070006 0x2e12a82530016 0x2c11f8097009d 0x7940e387f3001e))) (q (q (w 0x101c001814300be 0x20fc2ae883311b6 0x258c2a480450bfe 0x161c02e84c50012) (w 0x1b4435f8005043e 0x1c00089790daa 0x1c02481068003 0x60028ac70002)) (q (w 0x29c00682511629 0x260fd85c3026a 0x32c12980770a2d 0x60c0a0813d0c56) (w 0x228457b80170396 0x444373809d1692 0x15b42b085ff080e 0x2f9416e801900be)))) (q (q (q (w 0x35c24c8be903ca 0x2b1c08883830c6e 0x1410f800116f6 0x5da005c40f0006) (w 0xf140fd851d0a46 0x195404e800b0902 0xc00381110706 0x1402f821f0002)) (q (w 0xd841b78bd88017 0x2d2453b864b0722 0x216c373876b16f6 0x207402288330a92) (w 0x17c2b685610bfe 0x10d43dd400d9702 0x1982007c32306f2 0x24003800f08ee))) (q (q (w 0x2f9416e800d067a 0x84080801517d2 0x18dc3b5858700ba 0x15244668b7b0706) (w 0x2b1c08880450aba 0x17c10f80010006 0x26002800b1702 0x2424082f30789)) (q (w 0x8404e81110016 0x17c10f80010006 0x2d1a004c007000a 0x18dc3678be50032) (w 0x45bd80090706 0x2dea005c003000a 0x2c51c80010f76 0x600486cf000a))))))) (q (q (w 0x26406680b3111d 0x73400b813b03ba 0x5fc00a80070006 0x42a004c5ff080e) (w 0xb4066400b800e 0x47400a825f003e 0x2b1c00180010062 0x360028587000e)) (q (w 0x2402680ed0015 0x408e8107001a 0x140808ac70b0e 0x70006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h79 h95 h96 h97 h112 h123 h125 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u124 Z3071 124)
  have good : Claims4 f s2561602 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1242,(R u124 Z2252 124),Z3735⟩,⟨Z501,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3908⟩,⟨Z777,(R Z1877 u5 5),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4027⟩,⟨Z1025,(R (R Z2061 u112 112) u120 120),Z3491,Z4155⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3789⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3933⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125),Z4053⟩,⟨(R u69 Z1069 69),(R (R Z2112 u73 73) u97 97),Z3560,(R u69 Z1069 69)⟩⟩,⟨⟨Z308,(R (R Z1367 u31 31) u59 59),Z2344,Z3832⟩,⟨Z630,Z1769,(R u124 Z2693 124),(R Z3963 u79 79)⟩,⟨Z934,Z1965,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4097⟩,⟨Z1132,(R u98 Z2152 98),Z3619,Z1132⟩⟩,⟨⟨Z398,(R u124 Z1429 124),(R u63 Z2399 63),Z3880⟩,⟨Z716,Z1824,Z2753,Z3993⟩,⟨(R u18 Z972 18),(R u56 Z2014 56),Z3337,Z4125⟩,⟨(R u32 Z1187 32),Z2198,Z3682,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1259,(R u124 Z2259 124),Z3749⟩,⟨Z513,Z1534,(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨(R u32 Z783 32),Z1886,Z2932,Z4034⟩,⟨(R Z1044 u5 5),Z2065,Z3505,(R Z1044 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3799⟩,⟨Z565,(R u98 Z1740 98),Z2630,Z3943⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R Z2989 u60 60),Z4057⟩,⟨(R u18 Z1083 18),Z2117,Z3578,(R u18 Z1083 18)⟩⟩,⟨⟨Z318,(R (R Z1389 u95 95) u123 123),Z2364,Z3848⟩,⟨(R Z640 u5 5),Z1780,(R (R Z2721 u55 55) u61 61),(R Z3969 u79 79)⟩,⟨Z938,(R Z1983 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4106⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3635,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z402,(R Z1441 u96 96),Z2448,Z3884⟩,⟨Z720,(R u98 Z1829 98),(R u62 Z2762 62),Z4002⟩,⟨(R u18 Z985 18),Z2020,Z3384,Z4130⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2217 u111 111) u123 123),Z3688,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨Z184,Z1268,Z2285,Z3762⟩,⟨Z522,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3922⟩,⟨(R u32 Z787 32),(R u69 Z1893 69),(R (R Z2938 u59 59) u61 61),Z4040⟩,⟨(R u69 Z1052 69),Z2077,Z3525,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z275 69),Z1337,(R u62 Z2332 62),Z3806⟩,⟨Z598,Z1751,(R (R Z2645 u119 119) u123 123),Z3949⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),(R u128 (R u124 Z3109 124) 128),Z4079⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3594,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z323 u5 5),Z1394,(R (R Z2381 u112 112) u126 126),Z3866⟩,⟨Z654,(R (R Z1796 u67 67) u97 97),Z2732,(R Z3973 u79 79)⟩,⟨Z950,Z1997,Z3321,Z4111⟩,⟨(R Z1176 u95 95),Z2172,Z3642,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2458 u64 64),Z3896⟩,⟨Z725,(R u98 Z1839 98),(R (R Z2801 u120 120) u126 126),Z4017⟩,⟨(R u82 Z1000 82),(R u56 Z2028 56),Z3456,(R Z4136 u112 112)⟩,⟨Z1214,Z2223,Z3706,Z1214⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1286 u73 73) u81 81),(R Z2300 u61 61),Z3773⟩,⟨Z529,(R u34 (R u1 Z1663 1) 34),Z2594,Z3928⟩,⟨(R u32 Z797 32),Z1905,Z2958,Z4044⟩,⟨(R u69 Z1059 69),Z2091,Z3540,(R u69 Z1059 69)⟩⟩,⟨⟨Z288,Z1349,(R u62 Z2339 62),Z3827⟩,⟨Z617,Z1763,(R u56 Z2654 56),Z3955⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1950 98),(R u128 (R u124 Z3115 124) 128),Z4087⟩,⟨(R u82 Z1120 82),(R u34 Z2137 34),Z3614,(R u82 Z1120 82)⟩⟩,⟨⟨(R u69 Z342 69),(R u32 Z1406 32),(R u63 Z2392 63),Z3875⟩,⟨(R Z694 u30 30),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3328,Z4117⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),Z3663,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z424 1),Z1490,Z2499,Z3902⟩,⟨(R Z747 u31 31),Z1855,(R u56 Z2875 56),Z4023⟩,⟨(R u82 Z1010 82),Z2033,Z3464,Z4143⟩,⟨(R (R Z1234 u96 96) u120 120),Z2236,Z3724,(R (R Z1234 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1247,Z2253,Z3738⟩,⟨(R (R Z509 u66 66) u73 73),(R Z1498 u125 125),(R (R Z2538 u81 81) u97 97),(R Z3909 u112 112)⟩,⟨Z779,Z1880,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4028⟩,⟨Z1027,(R (R Z2062 u112 112) u120 120),Z3495,Z4159⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R u82 Z1316 82),(R Z2324 u111 111),Z3792⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3935⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),Z2965,Z4054⟩,⟨(R Z1071 u81 81),(R (R Z2114 u73 73) u97 97),Z3572,(R Z1071 u81 81)⟩⟩,⟨⟨Z309,Z1370,(R u62 Z2345 62),Z3833⟩,⟨Z631,Z1770,(R Z2696 u120 120),(R Z3964 u79 79)⟩,⟨Z935,Z1971,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4103⟩,⟨Z1135,(R u98 Z2154 98),Z3620,Z1135⟩⟩,⟨⟨Z399,(R u124 Z1430 124),(R u63 Z2401 63),Z3881⟩,⟨Z717,(R u98 Z1826 98),(R u62 (R u56 Z2755 56) 62),Z3995⟩,⟨(R u18 Z974 18),Z2016,Z3339,Z4126⟩,⟨(R u32 Z1190 32),Z2200,Z3683,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1260,(R u124 Z2265 124),Z3756⟩,⟨Z517,(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨Z784,(R u69 Z1887 69),(R (R Z2933 u59 59) u61 61),Z4036⟩,⟨(R Z1046 u5 5),Z2067,Z3517,(R Z1046 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u82 Z1325 82),Z2329,Z3800⟩,⟨Z593,(R u98 Z1742 98),Z2636,Z3944⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R u124 Z2994 124),Z4058⟩,⟨(R u18 Z1088 18),(R u34 Z2119 34),Z3579,(R u18 Z1088 18)⟩⟩,⟨⟨Z319,(R (R Z1390 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3849⟩,⟨(R Z643 u5 5),Z1789,(R (R Z2722 u55 55) u61 61),(R Z3970 u79 79)⟩,⟨Z940,(R Z1984 u55 55),Z3317,Z4107⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3637,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z403,Z1447,Z2450,Z3885⟩,⟨Z721,(R u98 Z1836 98),(R u62 (R u56 Z2767 56) 62),Z4005⟩,⟨(R u82 Z997 82),(R u56 Z2021 56),Z3385,(R Z4133 u112 112)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2219 u111 111) u123 123),Z3691,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨Z185,Z1274,Z2294,Z3763⟩,⟨Z524,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨(R u32 Z793 32),(R u69 Z1894 69),Z2946,(R Z4041 u112 112)⟩,⟨Z1053,Z2080,Z3536,Z1053⟩⟩,⟨⟨(R u69 Z276 69),Z1341,Z2333,Z3809⟩,⟨Z599,Z1752,(R (R Z2646 u119 119) u123 123),Z3951⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R u128 (R u124 Z3110 124) 128),Z4081⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3595,(R u82 Z1113 82)⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1395 32),(R u63 Z2385 63),Z3868⟩,⟨(R u69 Z664 69),Z1799,Z2733,(R Z3974 u79 79)⟩,⟨Z952,(R (R Z2005 u111 111) u119 119),Z3323,Z4114⟩,⟨(R (R Z1177 u95 95) u119 119),Z2174,Z3651,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2459 u64 64),(R Z3897 u79 79)⟩,⟨Z726,Z1850,(R (R Z2805 u120 120) u126 126),Z4018⟩,⟨(R u82 Z1007 82),Z2029,Z3460,(R Z4138 u112 112)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2224,Z3716,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u18 Z1290 18),(R Z2302 u61 61),Z3774⟩,⟨Z530,(R u34 (R u1 Z1666 1) 34),Z2597,Z3929⟩,⟨Z814,(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z4045⟩,⟨(R u69 Z1063 69),Z2093,Z3542,(R u69 Z1063 69)⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),(R u62 Z2341 62),Z3829⟩,⟨Z618,Z1764,(R Z2671 u60 60),Z3956⟩,⟨Z917,Z1955,(R u124 Z3117 124),Z4088⟩,⟨(R u82 Z1121 82),(R u98 Z2145 98),Z3615,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R u32 Z1411 32),(R u63 Z2394 63),Z3877⟩,⟨(R Z695 u30 30),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3331,Z4119⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),Z3665,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1494 u95 95),Z2511,Z3904⟩,⟨(R Z748 u31 31),Z1866,(R u56 Z2878 56),Z4024⟩,⟨(R u82 Z1012 82),Z2041,Z3465,Z4144⟩,⟨Z1235,Z2241,Z3726,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1248,(R u124 Z2257 124),Z3739⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1499 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3910⟩,⟨(R u32 Z780 32),Z1881,Z2912,Z4029⟩,⟨Z1032,(R (R Z2063 u112 112) u120 120),Z3496,Z1032⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3793⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),(R u62 Z2971 62),Z4055⟩,⟨Z1076,(R (R Z2115 u73 73) u97 97),Z3575,Z1076⟩⟩,⟨⟨Z310,Z1375,Z2351,Z3835⟩,⟨Z634,Z1777,Z2700,(R Z3965 u79 79)⟩,⟨Z936,(R Z1979 u55 55),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4104⟩,⟨Z1141,(R u98 Z2157 98),Z3632,Z1141⟩⟩,⟨⟨Z400,(R u124 Z1436 124),(R u63 Z2402 63),Z3882⟩,⟨Z718,(R u98 Z1827 98),(R u56 Z2756 56),Z3997⟩,⟨(R u18 Z981 18),(R u56 Z2017 56),Z3341,Z4127⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2205,Z3684,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1262,(R u124 Z2269 124),Z3758⟩,⟨Z518,(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R u32 Z785 32),(R u69 Z1888 69),(R (R Z2934 u59 59) u61 61),Z4038⟩,⟨(R Z1048 u5 5),Z2070,Z3521,(R Z1048 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u82 Z1331 82),Z2330,Z3801⟩,⟨Z595,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R u124 Z2995 124),Z4059⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3589,(R u82 Z1103 82)⟩⟩,⟨⟨Z320,(R (R Z1392 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3854⟩,⟨(R u69 Z652 69),(R (R Z1794 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),(R Z3971 u79 79)⟩,⟨Z941,Z1985,Z3318,Z4108⟩,⟨(R (R Z1155 u31 31) u55 55),Z2166,Z3639,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z405,Z1464,Z2453,Z3886⟩,⟨Z722,(R u98 Z1837 98),(R u62 (R u56 Z2768 56) 62),Z4007⟩,⟨(R u82 Z998 82),(R u56 Z2025 56),Z3445,(R Z4134 u112 112)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2221 u111 111) u123 123),Z3697,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1282 u73 73) u81 81),(R Z2297 u61 61),Z3764⟩,⟨Z525,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨(R u32 Z794 32),(R u69 Z1898 69),Z2947,Z4042⟩,⟨(R u69 Z1057 69),Z2086,Z3538,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z277 69),Z1343,(R u62 Z2335 62),Z3823⟩,⟨Z614,Z1754,Z2647,(R Z3952 u112 112)⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),(R u124 Z3113 124),Z4083⟩,⟨(R u82 Z1115 82),(R u34 Z2132 34),Z3596,(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1399 32),(R u63 Z2388 63),Z3873⟩,⟨(R (R Z667 u73 73) u79 79),(R u34 Z1800 34),Z2745,(R Z3975 u79 79)⟩,⟨Z961,(R Z2006 u111 111),Z3325,(R Z4115 u112 112)⟩,⟨(R Z1178 u119 119),Z2179,Z3654,(R Z1178 u119 119)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),(R Z2460 u64 64),Z3900⟩,⟨Z735,Z1852,(R u56 Z2871 56),Z4020⟩,⟨(R u82 Z1008 82),(R u56 Z2030 56),Z3462,Z4141⟩,⟨(R (R Z1232 u96 96) u120 120),Z2228,Z3719,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u18 Z1297 18),Z2307,Z3784⟩,⟨Z531,(R u34 (R u1 Z1668 1) 34),Z2598,Z3930⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z4047⟩,⟨Z1064,Z2096,Z3543,Z1064⟩⟩,⟨⟨Z305,(R (R Z1364 u31 31) u59 59),Z2342,Z3830⟩,⟨Z621,Z1765,(R u124 Z2681 124),Z3958⟩,⟨Z922,Z1958,(R u124 (R Z3121 u123 123) 124),Z4091⟩,⟨Z1129,(R u98 Z2148 98),Z3617,Z1129⟩⟩,⟨⟨Z353,(R u124 Z1424 124),(R u63 Z2396 63),Z3878⟩,⟨Z707,(R u34 Z1811 34),(R Z2751 u125 125),Z3983⟩,⟨(R (R Z969 u67 67) u81 81),Z2011,Z3333,Z4121⟩,⟨Z1182,(R Z2195 u59 59),Z3670,Z1182⟩⟩,⟨⟨Z497,(R (R Z1495 u95 95) u125 125),Z2513,Z3906⟩,⟨(R Z749 u31 31),(R Z1874 u5 5),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z4025 u112 112)⟩,⟨Z1021,Z2044,Z3467,Z4147⟩,⟨Z1236,(R Z2247 u60 60),Z3732,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1251,Z2258,Z3745⟩,⟨Z512,Z1532,Z2541,Z3912⟩,⟨Z781,(R u69 Z1882 69),Z2921,Z4031⟩,⟨Z1038,Z2064,Z3498,Z1038⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3794⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u98 Z1739 98),Z2623,Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R u62 Z2972 62),(R Z4056 u112 112)⟩,⟨(R u18 Z1077 18),(R (R Z2116 u73 73) u97 97),Z3577,(R u18 Z1077 18)⟩⟩,⟨⟨Z317,Z1381,Z2362,Z3837⟩,⟨(R Z639 u5 5),Z1778,Z2706,(R Z3967 u79 79)⟩,⟨Z937,(R Z1982 u55 55),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),(R Z4105 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3633,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z401,(R u124 Z1440 124),Z2446,Z3883⟩,⟨Z719,(R u98 Z1828 98),(R u56 Z2757 56),(R Z3999 u112 112)⟩,⟨(R u18 Z983 18),(R u56 Z2019 56),Z3351,Z4128⟩,⟨(R u56 Z1192 56),Z2211,Z3686,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z1265,Z2276,Z3759⟩,⟨Z519,(R u32 Z1623 32),(R u34 (R u18 Z2561 18) 34),(R Z3919 u79 79)⟩,⟨Z786,Z1892,(R (R Z2935 u59 59) u61 61),Z4039⟩,⟨Z1051,Z2076,Z3524,Z1051⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1332 82),Z2331,Z3803⟩,⟨Z597,Z1746,(R (R Z2642 u119 119) u123 123),Z3947⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),(R Z3016 u126 126),Z4060⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3591,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z322 u5 5),(R (R Z1393 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3861⟩,⟨(R u69 Z653 69),(R (R Z1795 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),(R (R Z3972 u79 79) u112 112)⟩,⟨Z948,Z1991,Z3319,Z4109⟩,⟨Z1167,Z2170,Z3641,Z1167⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2456 u64 64),Z3895⟩,⟨Z723,(R u98 Z1838 98),(R (R Z2800 u120 120) u126 126),Z4011⟩,⟨(R u82 Z999 82),Z2026,Z3446,(R Z4135 u112 112)⟩,⟨Z1211,(R (R Z2222 u111 111) u123 123),Z3703,Z1211⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1285 u73 73) u81 81),(R Z2299 u61 61),Z3765⟩,⟨Z528,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨(R u32 Z796 32),(R Z1899 u97 97),Z2948,Z4043⟩,⟨Z1058,Z2089,Z3539,Z1058⟩⟩,⟨⟨(R u69 Z282 69),Z1344,(R u62 Z2337 62),Z3826⟩,⟨Z616,Z1756,(R u56 Z2653 56),Z3954⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),(R u128 (R u124 Z3114 124) 128),(R Z4085 u112 112)⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),Z3613,(R u82 Z1119 82)⟩⟩,⟨⟨Z336,(R u32 Z1400 32),(R u63 Z2390 63),Z3874⟩,⟨Z671,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),(R Z3976 u79 79)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3327,Z4116⟩,⟨(R (R Z1179 u95 95) u119 119),Z2185,Z3661,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z423 1),Z1478,Z2488,Z3901⟩,⟨(R Z745 u31 31),Z1854,(R u56 Z2872 56),Z4022⟩,⟨(R u82 Z1009 82),(R u56 Z2031 56),Z3463,Z4142⟩,⟨(R (R Z1233 u96 96) u120 120),Z2230,Z3722,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u18 Z1302 18),Z2311,Z3787⟩,⟨Z532,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),(R Z3931 u112 112)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),Z4051⟩,⟨(R u69 Z1065 69),Z2102,Z3553,(R u69 Z1065 69)⟩⟩,⟨⟨Z307,(R (R Z1366 u31 31) u59 59),(R u62 Z2343 62),Z3831⟩,⟨Z622,Z1768,(R u124 Z2682 124),(R Z3961 u79 79)⟩,⟨Z924,Z1962,(R u62 Z3194 62),Z4093⟩,⟨Z1130,(R u98 Z2151 98),Z3618,Z1130⟩⟩,⟨⟨Z361,Z1428,(R u63 Z2398 63),Z3879⟩,⟨Z713,(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3985⟩,⟨Z970,Z2013,Z3335,(R Z4124 u112 112)⟩,⟨(R u32 Z1184 32),(R Z2196 u59 59),Z3680,(R u32 Z1184 32)⟩⟩,⟨⟨Z498,(R (R Z1496 u95 95) u125 125),Z2525,Z3907⟩,⟨(R Z750 u31 31),(R Z1875 u5 5),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4026⟩,⟨Z1023,(R (R Z2058 u112 112) u120 120),Z3488,Z4153⟩,⟨Z1239,(R Z2249 u60 60),Z3733,Z1239⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
