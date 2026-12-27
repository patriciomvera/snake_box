import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2484265 : Store4 := (node (node (node (node (node (lf 155655) (lf 63225610002451) (lf 14966988961) (lf 3547567)) (node (lf 44533509398543) (lf 1532061) (lf 130307900334251) (lf 3424627)) (node (lf 6107389979) (lf 119860459298954) (lf 1666395641519816786) (lf 102265050841116)) (node (lf 58827026554891) (lf 48934106587207) (lf 139104597410012) (lf 131953878499386))) (node (node (lf 79187223900077411688054791) (lf 3825639475) (lf 133056612294818) (lf 3490127)) (node (lf 3422773267) (lf 581699) (lf 110016824881924623227781164) (lf 3441021)) (node (lf 19193348118) (lf 8707854109071898132620) (lf 68727329415253) (lf 12483584058)) (node (lf 7315234859) (lf 16711885013) (lf 3547567) (lf 16107044950))) (node (node (lf 2885804043) (lf 1396146674501730326) (lf 128108608413863) (lf 3473755)) (node (lf 1237015) (lf 56630687883271) (lf 16175194287) (lf 100065222246416)) (node (lf 10773348927599370633250) (lf 16174948557) (lf 2039929) (lf 16644333688)) (node (lf 1360113478899384334) (lf 8191345281055680184474) (lf 3473695) (lf 16912449637))) (node (node (lf 25839664226311) (lf 12416639157) (lf 136905372803303) (lf 3309929)) (node (lf 31337759301641) (lf 14027399305) (lf 132507192107217) (lf 12214255640)) (node (lf 819750800901554310) (lf 133605361361107) (lf 136905574121656) (lf 12214362166)) (node (lf 62125695639569) (lf 14832853197) (lf 3506479) (lf 62125695639569)))) (node (node (node (lf 1204359) (lf 102816619602099) (lf 122060556402848) (lf 3260741)) (node (lf 10035389090457605750792) (lf 1482909) (lf 8781713157805590528170) (lf 3178869)) (node (lf 120409073868939) (lf 6241755211) (lf 134706483716307) (lf 10469810204)) (node (lf 102816082665643) (lf 1540279456911474758) (lf 8658067577) (lf 704579))) (node (node (lf 13355835527) (lf 12416622771) (lf 958565) (lf 3277139)) (node (lf 12013707411) (lf 11953940565911115726914) (lf 139104127639757) (lf 3441023)) (node (lf 10805813393) (lf 183623811153934) (lf 139104933028083) (lf 14630469667)) (node (lf 15906218155) (lf 51133398278219) (lf 3391755) (lf 14630559834))) (node (node (lf 80396297311661228071944203) (lf 101167352135830) (lf 1044962122311188646) (lf 3318163)) (node (lf 3691192343) (lf 1646665) (lf 1080995317913796782) (lf 119856431841296)) (node (lf 1368103) (lf 16174948497) (lf 66528306077753) (lf 102266258800686)) (node (lf 792729753094504590) (lf 1810525) (lf 3195173) (lf 136354877866086))) (node (node (lf 3154255887) (lf 136351858475188) (lf 131957033582792) (lf 3457387)) (node (lf 10330573028832560988180) (lf 1663051) (lf 132507057856689) (lf 14630469656)) (node (lf 3288670247) (lf 133055135768722) (lf 70926889558125) (lf 126456051843126)) (node (lf 11879702673) (lf 139103053766861) (lf 3408183) (lf 11879702673)))) (node (node (node (lf 1335443) (lf 102816619585683) (lf 1859683) (lf 3162443)) (node (lf 7674638256168252850316) (lf 2072733) (lf 1941613) (lf 3424633)) (node (lf 10478164980977407000588) (lf 7315628109) (lf 134156727894226) (lf 133051376877596)) (node (lf 129204227498123) (lf 1777753) (lf 3162371) (lf 16107044931))) (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 56631493189671) (lf 3408215)) (node (lf 12013756563) (lf 14228750536) (lf 139104396091565) (lf 3277185)) (node (lf 319523) (lf 7583965261) (lf 139104664576181) (lf 15436374118)) (node (lf 1941677) (lf 1558296054712647754) (lf 3490065) (lf 133055537627226))) (node (node (lf 11476885643) (lf 31339772813337) (lf 66528037642343) (lf 3342691)) (node (lf 3691175955) (lf 7047094345) (lf 70926084186193) (lf 131951059927056)) (node (lf 56628540203047) (lf 47834460741651) (lf 13872528070710125199416) (lf 11677769774)) (node (lf 1071952929991475342) (lf 51133398229021) (lf 3309863) (lf 136355146301546))) (node (node (lf 122887) (lf 172627285327898) (lf 59930565173291) (lf 3309933)) (node (lf 1946378251) (lf 6107521035) (lf 1085498367919587504) (lf 16107044888)) (node (lf 7046832169) (lf 14564368595) (lf 1711438235534524524) (lf 136351656640566)) (node (lf 16174686353) (lf 14832738461) (lf 3522871) (lf 16174686353)))) (node (node (node (lf 2617368583) (lf 6863008549520194945170) (lf 106994141370980030466244642) (lf 3359055)) (node (lf 5570207763) (lf 1515681) (lf 68726792478765) (lf 3219847)) (node (lf 10805813403) (lf 14832771277) (lf 133605831098546) (lf 11678277678)) (node (lf 6862972516324592599178) (lf 48934106505241) (lf 3350935) (lf 14630469718))) (node (node (lf 13422895238) (lf 31339772796951) (lf 1612345298024710182) (lf 3539287)) (node (lf 15944596496403) (lf 56630687899719) (lf 1135037413930401964) (lf 85771570872336)) (node (lf 1368227) (lf 7583965201) (lf 136905641074869) (lf 16107462768)) (node (lf 26941189316623) (lf 122610379350227) (lf 3391773) (lf 15704342629))) (node (node (lf 24740957921293) (lf 66524279119897) (lf 66527500754985) (lf 3457383)) (node (lf 5838921751) (lf 15638012103) (lf 13577312604388730732592) (lf 10469212184)) (node (lf 88859811120682653817520134) (lf 63227757748243) (lf 136905641238713) (lf 133052584837166)) (node (lf 26941189333009) (lf 12839492372788973043788) (lf 3359023) (lf 138554572243056))) (node (node (lf 79174434898054) (lf 102816351084699) (lf 1630362445917274154) (lf 3457393)) (node (lf 3959644179) (lf 129207314784459) (lf 1990771) (lf 10469269532)) (node (lf 58827026571307) (lf 16443449557) (lf 139104664527069) (lf 119859250413626)) (node (lf 63225610018867) (lf 14967087321) (lf 3473723) (lf 63225610018867))))) (node (node (node (node (lf 155659) (lf 63225878437907) (lf 14832836817) (lf 3178821)) (node (lf 44531361882121) (lf 2072763) (lf 130307900137643) (lf 3473779)) (node (lf 50031738707987) (lf 128656552321162) (lf 1666395641519816754) (lf 10469531676)) (node (lf 58827831861259) (lf 48934106587159) (lf 3129472) (lf 133053390143546))) (node (node (lf 9597689991) (lf 3557187605) (lf 827491) (lf 3539279)) (node (lf 5570256915) (lf 614467) (lf 139104396091627) (lf 3359103)) (node (lf 19193348110) (lf 5436432455) (lf 68727597867093) (lf 1335363)) (node (lf 7315267629) (lf 16711885001) (lf 3383707) (lf 16241279062))) (node (node (lf 5033287691) (lf 1396146124410372118) (lf 131407143526567) (lf 3490139)) (node (lf 1677910035) (lf 98531217821732469624815622) (lf 16040943847) (lf 102264245534736)) (node (lf 1482915) (lf 14027432081) (lf 70926621122665) (lf 16912449571)) (node (lf 1360112928808026126) (lf 999920078253867162) (lf 3490079) (lf 128658296356966))) (node (node (lf 1140973575) (lf 136901614297269) (lf 132506789404873) (lf 3342697)) (node (lf 48929945346057) (lf 15638143177) (lf 132507192074449) (lf 12482723864)) (node (lf 1035927981531652258) (lf 120410819158163) (lf 136905573990584) (lf 12214517814)) (node (lf 11879702701) (lf 16980353243) (lf 3522863) (lf 11879702701)))) (node (node (node (lf 1335431) (lf 133602945179827) (lf 122060556337312) (lf 3293509)) (node (lf 6493974569610265067656) (lf 2072757) (lf 1071986469458493610) (lf 3252619)) (node (lf 837755303000948874) (lf 7315497035) (lf 134706483716275) (lf 126454307012636)) (node (lf 96218878664843) (lf 1540279456911474710) (lf 8658067569) (lf 14630469699))) (node (node (lf 11208417415) (lf 1482931) (lf 1892455) (lf 3293523)) (node (lf 10403111059) (lf 1679561) (lf 139104127639725) (lf 3473791)) (node (lf 1319069) (lf 183623811121166) (lf 136905641320661) (lf 14631067738)) (node (lf 1450157) (lf 51133398278171) (lf 3457291) (lf 126458467762266))) (node (node (lf 11476770955) (lf 101167352037526) (lf 1071984270166769830) (lf 3514795)) (node (lf 5838675991) (lf 5436416071) (lf 1974385) (lf 9664503824)) (node (lf 30239724216359) (lf 1080978823225868432) (lf 70926621024345) (lf 11677491246)) (node (lf 1071953480082866342) (lf 68725718605909) (lf 3227941) (lf 138553901154406))) (node (node (lf 3154239499) (lf 1531963) (lf 136355080093896) (lf 3506539)) (node (lf 10330573028832560988168) (lf 6107537483) (lf 132507057660081) (lf 827416)) (node (lf 3825541159) (lf 1744981) (lf 70926889492573) (lf 128655075131446)) (node (lf 16174686383) (lf 16980353237) (lf 3424567) (lf 16174686383)))) (node (node (node (lf 89070240874630) (lf 133603213631667) (lf 63229100089443) (lf 3244363)) (node (lf 7674638256168252833928) (lf 16979959965) (lf 68727060930667) (lf 3449251)) (node (lf 1279072873654468628) (lf 14027432139) (lf 134156727894194) (lf 136349911810076)) (node (lf 129205167055019) (lf 66526426882133) (lf 3187075) (lf 16241279043))) (node (node (lf 13745036271623) (lf 2007221) (lf 1612345848116297798) (lf 3424599)) (node (lf 14161240211) (lf 1630279) (lf 132507057627309) (lf 3309953)) (node (lf 352291) (lf 5436448785) (lf 134706483601589) (lf 15704342563)) (node (lf 15906218125) (lf 1558296054712647706) (lf 3522833) (lf 136354072559706))) (node (node (lf 13624369291) (lf 31339772715033) (lf 62129454243913) (lf 3359079)) (node (lf 5838659603) (lf 7047159881) (lf 70926084186161) (lf 133050571571216)) (node (lf 56628003266567) (lf 63228026200147) (lf 13872528070710125068344) (lf 126455514972206)) (node (lf 1450033) (lf 68725718605853) (lf 3326247) (lf 138554169589866))) (node (node (lf 3154239495) (lf 1414162721943142426) (lf 59930564976683) (lf 3285391)) (node (lf 3959660571) (lf 7181262859) (lf 1085498367919390896) (lf 16241279000)) (node (lf 7046897705) (lf 14832804051) (lf 1711438235534524508) (lf 138550679928886)) (node (lf 1080961229026328720) (lf 16980353181) (lf 3211577) (lf 1080961229026328720)))) (node (node (node (lf 4764852231) (lf 8929061901273753084066) (lf 133606435250403) (lf 3408207)) (node (lf 1812127763) (lf 1450145) (lf 68727060930637) (lf 3375485)) (node (lf 1812127759) (lf 15906513101) (lf 2007157) (lf 12214255651)) (node (lf 8633859947400709554314) (lf 66526426882073) (lf 3449251) (lf 827478))) (node (node (lf 13422952585) (lf 30239992635415) (lf 131407277777123) (lf 3359067)) (node (lf 29139004497941) (lf 6912925767) (lf 1135039063399170220) (lf 9663963152)) (node (lf 1400995) (lf 62127843418129) (lf 1117027414004367540) (lf 16241279011)) (node (lf 25841409253391) (lf 121510733439179) (lf 3522845) (lf 16107044965))) (node (node (lf 42333143965709) (lf 66524279021593) (lf 66528037642313) (lf 3506535)) (node (lf 10134634630) (lf 13490512009) (lf 13577380161132188794928) (lf 286744)) (node (lf 127005875364007) (lf 63228026183699) (lf 136905641107641) (lf 136351119769646)) (node (lf 62125695688745) (lf 12839352759550854397980) (lf 3408175) (lf 136355683172466))) (node (node (lf 95667176464522) (lf 102816283967642) (lf 1630361895557480490) (lf 3482023)) (node (lf 6107127827) (lf 120410282221707) (lf 64329148555347) (lf 10940022812)) (node (lf 58826892337163) (lf 16443482325) (lf 16980549869) (lf 12483076154)) (node (lf 32439150206995) (lf 14967087313) (lf 3506491) (lf 32439150206995))))) (node (node (node (node (lf 9518817198302440800262) (lf 92484965266054652776169490) (lf 14832836769) (lf 3195205)) (node (lf 10035244958226898321416) (lf 16980074669) (lf 1071986469458690250) (lf 3506547)) (node (lf 50031738707979) (lf 1679437) (lf 1666395641519685682) (lf 10469687324)) (node (lf 90067113590792198824411146) (lf 48934106488855) (lf 1958111) (lf 136351925076026))) (node (node (lf 10134610055) (lf 7852171315) (lf 860261) (lf 3244369)) (node (lf 5570453523) (lf 680003) (lf 132507057873101) (lf 3383707)) (node (lf 19193315342) (lf 5033746447) (lf 68727597867061) (lf 704547)) (node (lf 11879686315) (lf 136354006204616) (lf 3424519) (lf 16643981398))) (node (node (lf 5033385995) (lf 101717107957927) (lf 1071984270166999238) (lf 3539291)) (node (lf 47830433718291) (lf 15436677319) (lf 16040943791) (lf 9664225296)) (node (lf 1482925) (lf 16174948553) (lf 70926621122649) (lf 16912769148)) (node (lf 97318524510375) (lf 999920078253801626) (lf 3522847) (lf 131956831289446))) (node (node (lf 3154255887) (lf 16711622839) (lf 136904835915977) (lf 3391851)) (node (lf 10330428896601853558792) (lf 14564270217) (lf 132507191877809) (lf 548888)) (node (lf 1035923583015338118) (lf 133605361344659) (lf 136904768684216) (lf 119858981978166)) (node (lf 97318524526737) (lf 14832853149) (lf 3162419) (lf 97318524526737)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 122060287901856) (lf 3342661)) (node (lf 7674566190327676371080) (lf 1417373) (lf 1062978719843958954) (lf 3375481)) (node (lf 1286173) (lf 6241787981) (lf 134706483585203) (lf 128653330300956)) (node (lf 129204361732267) (lf 1540279456911376406) (lf 8658034801) (lf 15435874371))) (node (node (lf 13355901063) (lf 16443154611) (lf 57731273482279) (lf 3342675)) (node (lf 12013723795) (lf 1745097) (lf 130307900154029) (lf 3506559)) (node (lf 1319057) (lf 183623408467982) (lf 136905641320629) (lf 1335397)) (node (lf 15906250925) (lf 51133398212635) (lf 3375377) (lf 128657491050586))) (node (node (lf 11476787339) (lf 100617260679318) (lf 1071983720075411622) (lf 3162467)) (node (lf 47830433718279) (lf 7047028807) (lf 62129722695761) (lf 126453501706256)) (node (lf 56628540153895) (lf 1728595) (lf 66527500640313) (lf 11677646894)) (node (lf 1071953480082866318) (lf 51133398294557) (lf 3309861) (lf 131957099724906))) (node (node (lf 122891) (lf 172627285393450) (lf 136355549880520) (lf 3539307)) (node (lf 1269787) (lf 7181279307) (lf 132506789224625) (lf 15435874328)) (node (lf 7046766631) (lf 5973385299) (lf 68727329366109) (lf 131953610063926)) (node (lf 11879686289) (lf 14832803997) (lf 3473719) (lf 11879686289)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 1204243) (lf 1135009372759752860) (lf 62129722712141) (lf 3473785)) (node (lf 1279072873654468620) (lf 14832738507) (lf 134156727763122) (lf 138548935098396)) (node (lf 129204361715851) (lf 48934106603545) (lf 3293443) (lf 16643981379))) (node (node (lf 22541666230281) (lf 1499191) (lf 1612345848116297766) (lf 3473751)) (node (lf 14161436819) (lf 5839069255) (lf 139104127393965) (lf 3342721)) (node (lf 417827) (lf 7583965257) (lf 139104933028053) (lf 15704809578)) (node (lf 1433647) (lf 1558296054712582170) (lf 3424531) (lf 138553095848026))) (node (node (lf 13624500363) (lf 66524279136297) (lf 62129454243881) (lf 3408231)) (node (lf 3691175943) (lf 14027399367) (lf 13577380161132188991568) (lf 136349106503696)) (node (lf 56628540137479) (lf 63228026216531) (lf 13872528070709319761976) (lf 128654538260526)) (node (lf 26941189365777) (lf 68725718556701) (lf 3244331) (lf 133057014022256))) (node (node (lf 385039) (lf 12550824107) (lf 1630362445917470794) (lf 3375473)) (node (lf 6107144219) (lf 58829979607051) (lf 1085498367650955440) (lf 16643981336)) (node (lf 1400875) (lf 16443416787) (lf 1711438235534458972) (lf 12482797626)) (node (lf 1466419) (lf 9298154428528259072156) (lf 3391803) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 8929061900174174208146) (lf 128658297348258) (lf 3440975)) (node (lf 3422740499) (lf 12416589985) (lf 68727060930605) (lf 3391869)) (node (lf 157231907782670) (lf 15906611405) (lf 68727597867123) (lf 12215148598)) (node (lf 8633913990596238000266) (lf 66526426865689) (lf 3482023) (lf 15435874390))) (node (node (lf 1138699) (lf 1396146674501828646) (lf 128108608643239) (lf 3391835)) (node (lf 46731190542357) (lf 5839052807) (lf 16175194347) (lf 10939924496)) (node (lf 1466531) (lf 62127843385361) (lf 1135041812513849524) (lf 16241680498)) (node (lf 1360113478899417126) (lf 122610245066955) (lf 3408159) (lf 16241279077))) (node (node (lf 1171471) (lf 11511025036863824265240) (lf 66528037642281) (lf 3539303)) (node (lf 12215050386) (lf 14564335817) (lf 13577380161131920359472) (lf 1335320)) (node (lf 127005338427527) (lf 102158438002440724053245970) (lf 136904835801273) (lf 138550143057966)) (node (lf 62125695688721) (lf 12839492372788570325020) (lf 3440943) (lf 138554706460786))) (node (node (lf 95667176464518) (lf 1532085) (lf 131407546245323) (lf 3539313)) (node (lf 3959644171) (lf 129206375243915) (lf 64329148424243) (lf 95667980976156)) (node (lf 32438747488267) (lf 16443416725) (lf 16980549853) (lf 126456320278586)) (node (lf 32439284424723) (lf 14967054545) (lf 3522875) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 92487031301390908245950482) (lf 122060556402896) (lf 3227973)) (node (lf 10035389090457605750796) (lf 16980074653) (lf 1071986469458690218) (lf 3539315)) (node (lf 120409073868947) (lf 5436448843) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 90068884532266470469812234) (lf 47834326425623) (lf 1949918) (lf 138550948364346))) (node (node (lf 11208351879) (lf 7852204085) (lf 893029) (lf 3162451)) (node (lf 82814444134824463330082835) (lf 811075) (lf 132507057873069) (lf 3408255)) (node (lf 157231907782670) (lf 183623811153990) (lf 112434676543674628493180980) (lf 1335382)) (node (lf 1417387) (lf 1794139) (lf 3522823) (lf 16912449622))) (node (node (lf 5033517067) (lf 101167352135846) (lf 1071984270166999206) (lf 3244381)) (node (lf 1677910023) (lf 13423403142) (lf 16040911023) (lf 9664380944)) (node (lf 12081004706) (lf 14027399313) (lf 66528306077785) (lf 100067235512366)) (node (lf 131403519221927) (lf 999919527894007962) (lf 3178789) (lf 133056342933606))) (node (node (lf 139279) (lf 16711622837) (lf 136905372803273) (lf 3441003)) (node (lf 10330573011789929414664) (lf 15638012041) (lf 132507057856721) (lf 704536)) (node (lf 1035927981061849222) (lf 119860996235410) (lf 2072701) (lf 12214640694)) (node (lf 132503030849709) (lf 139103053766869) (lf 3309875) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 133602810945683) (lf 120960776274080) (lf 3162439)) (node (lf 7674638247921714299016) (lf 2072749) (lf 1071985919098699946) (lf 3408249)) (node (lf 1279038238836817932) (lf 7315529805) (lf 133605898215603) (lf 131951865233436)) (node (lf 129205167038635) (lf 1540278906820018198) (lf 1729453183732744304) (lf 15704342595))) (node (node (lf 13356032135) (lf 1515701) (lf 57731273252903) (lf 3359063)) (node (lf 14161207443) (lf 1745101) (lf 139104396091597) (lf 3539327)) (node (lf 1335331) (lf 1712209) (lf 139104664576213) (lf 15435874339)) (node (lf 1417357) (lf 50033349713947) (lf 3457297) (lf 131956025983066))) (node (node (lf 13624270987) (lf 1515577) (lf 1908841) (lf 3309923)) (node (lf 47832447000599) (lf 5973352521) (lf 62129722695729) (lf 128652524994576)) (node (lf 30239724199943) (lf 50033618231379) (lf 13872528070710125199448) (lf 119858445107246)) (node (lf 1071953480082833550) (lf 68725718605901) (lf 3326245) (lf 133056611369066))) (node (node (lf 3154239495) (lf 172627285393434) (lf 1925227) (lf 3178861)) (node (lf 1946378259) (lf 7181393995) (lf 1085498367919587536) (lf 15704342552)) (node (lf 3825606697) (lf 6241820755) (lf 14020102025498824900700) (lf 133053121708086)) (node (lf 16174686381) (lf 16980353229) (lf 3506487) (lf 16174686381)))) (node (node (node (lf 1543626759) (lf 133603213598867) (lf 106994141352965631956762658) (lf 3342667)) (node (lf 3422724115) (lf 1515697) (lf 68726792478797) (lf 3187075)) (node (lf 1279072873654419468) (lf 15906480331) (lf 1099011914909499570) (lf 11677319203)) (node (lf 129205167022219) (lf 66526426882121) (lf 3326211) (lf 16912449603))) (node (node (lf 40133852274697) (lf 31339772796967) (lf 1612345848116068390) (lf 3490135)) (node (lf 7748434236364146507923) (lf 6912811079) (lf 1080994218401956012) (lf 9663873040)) (node (lf 811043) (lf 5436416017) (lf 139104933028021) (lf 16107044899)) (node (lf 26941189349415) (lf 1558295504352788506) (lf 3424537) (lf 15435874405))) (node (node (lf 15944059559947) (lf 66524279136281) (lf 66527500755017) (lf 3424615)) (node (lf 5838659591) (lf 14564270279) (lf 13577380161132188991536) (lf 138548129792016)) (node (lf 88858040197222780681601030) (lf 50033618214931) (lf 136905641238745) (lf 131953073193006)) (node (lf 62125695688749) (lf 68725718491165) (lf 3309867) (lf 136355548954736))) (node (node (lf 96216999387275) (lf 12550824091) (lf 1630362445917470762) (lf 3441009)) (node (lf 50031738724379) (lf 99740291233316286277107722) (lf 1085497268139327664) (lf 16912449560)) (node (lf 32438747504683) (lf 14832836821) (lf 1711436585663037532) (lf 12482953274)) (node (lf 32439284441139) (lf 1827035) (lf 3440955) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 1482805) (lf 133056343859362) (lf 3457359)) (node (lf 5570224147) (lf 12349472928) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 157231907782670) (lf 14832738445) (lf 66528306159701) (lf 12482723875)) (node (lf 1417261) (lf 66526426767385) (lf 3514795) (lf 15704342614))) (node (node (lf 1812062219) (lf 1396146674501828630) (lf 131407277777063) (lf 3440987)) (node (lf 98966516703378) (lf 6912794631) (lf 16175194343) (lf 95667175669776)) (node (lf 1859747) (lf 12396716465226405969936) (lf 1135043461982617780) (lf 16643981347)) (node (lf 1360113478899417102) (lf 999920078253867210) (lf 3440927) (lf 16643981413))) (node (node (lf 1140973579) (lf 11511308765289750364200) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 12215050374) (lf 15638077641) (lf 132507192107241) (lf 11677319192)) (node (lf 127005875298439) (lf 102158438020455122562727954) (lf 136905574121688) (lf 102266795671606)) (node (lf 62125695672337) (lf 14832853205) (lf 3457327) (lf 138555109113976))) (node (node (lf 95667109314694) (lf 1532077) (lf 130307900334283) (lf 3391859)) (node (lf 6107127819) (lf 129207314768011) (lf 63228563054643) (lf 100066027552796)) (node (lf 58827831894059) (lf 9003002018649834406036) (lf 16980484317) (lf 128655343566906)) (node (lf 63225878470707) (lf 14967054497) (lf 3350935) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca24fc427093d 0x10d23f0c2a1054e 0xac23f1c131026e 0x1940df47e585ba) (w 0x194e35286528fcf 0x195c3f4c6930bb9 0x1fb608081208fd7 0x19da3f7c6930d21)) (q (w 0x137433bc6910d26 0x1fc620d84448d23 0x153a2ecc6a50bb1 0x4043be47f388a2) (w 0x1a8c2c147f58f56 0x1a9435145a38b46 0x10cc329868c8fef 0x19623fcc4510fe6))) (q (q (w 0x1fdc34647fb8b3a 0x1fcc3fec5830fef 0x1f9618987e48fff 0x1a8c400c6a50ce9) (w 0x1712401c58309ba 0x201e09188058b42 0x20262c186af0202 0x6f22d8c64b0b61)) (q (w 0x176433a480b82a2 0x203635685828bb3 0x1702407c5c30b3e 0x1ba2408c5df0cf6) (w 0x30412448138196 0x205e0808122902b 0x4a40cc17f037d 0x179210bc13d042e)))) (q (q (q (w 0x50410385c70d2e 0x206e118853e8bcb 0x20762c485250ae1 0x207e0ed845d09ad) (w 0x20860e6804f0915 0x862411c8110245 0x128c27748258452 0x102c1b887e4904f)) (q (w 0xfdc1e283c30812 0x191c34586069053 0x4a1edc3db0552 0x19ec30f482b8e4e) (w 0x160c19586ab105b 0x20c61a2840c905f 0x1784310c64b0c41 0x166e2cd85ea9067))) (q (q (w 0x17ea31dc6a50c75 0x1a7c2fa48358b3e 0x190a41cc5bd106f 0x1cac0094835906a) (w 0x20ee31d869a8e57 0x4a41ec7450025 0x6ac14a47218e42 0x1664306483f853e)) (q (w 0x210e2e782a91083 0xac2422c6a90b05 0x72a423c3ef07d6 0xf8c414484982b6) (w 0x21362ce85de9097 0x7d4137484f8382 0x108c213847490a3 0x21562cf85ee90a7))))) (q (q (q (q (w 0x18ca42bc5c30482 0x216e2df88598d26 0x1a94317485d871a 0x21861c6868d10bf) (w 0x19f2431c59b0b7d 0x90a432c4dd0b42 0x219e0ff85c310aa 0x4a434c5a10c71)) (q (w 0x19ec355471d8e3a 0x21ae0e085830bbe 0x704436c5a10bc5 0x216430e486f8c72) (w 0x62e0c581cc90e3 0x1a72439c3e90561 0x167c2e148758d3e 0x21e60f1814690ef))) (q (q (w 0x47a43dc7450eba 0x167c2f0487d90ba 0x51a2cfc5c30382 0x180c15447278e4e) (w 0x1d163a2814690ff 0x16660a085990b9d 0x51a2e7c5290ac5 0x4e42b188818a5a)) (q (w 0x22160c9848a9107 0x90c13788370bd1 0x22262948512910f 0x1862445c41b090d) (w 0x1a7c31e488d8d4a 0xecc448c631111f 0x2256294855e9127 0xcac44bc82d0b81)))) (q (q (q (w 0x1e84230879c9133 0x17c4434838c9137 0x22763fd863490d3 0x17aa08ec59f0239) (w 0x162c378459f8fd2 0x4f412345eb8dee 0x226409247e98272 0x16742e08124913f)) (q (w 0x8ac12345df8bbe 0x228e42e81249143 0x1a4c30e48a58e9a 0x56c4508878914f) (w 0xd543d547e98fd2 0x1c6400948798f8e 0x177e2ef81c09143 0x592454c4b309dd))) (q (q (w 0xb7c23548ab8272 0x1c2a456c4f309e2 0x1ab2457c77d01e6 0x22ce2e188b18c96) (w 0x13d245ac80f0249 0x19e245bc2dd05c6 0x6c424548b98b3a 0xc6c25d48bb834e)) (q (w 0x22fe0bf8270917b 0x1a02460c14504d1 0xc5418148c38d26 0xa52462c3c3078e) (w 0x1a342aa48c7845e 0x1a3e43a868e9193 0x66a465c59f0385 0x16420cdc27b034e)))))) (q (q (q (q (q (w 0x142e388cd8d2e 0x5e40c088cf8282 0x234e34f867e91a3 0x195633f869f0ca9) (w 0x16462c985910009 0x176a2c9c1a50339 0x235e2fa88d58d3e 0x1d6a0b1c13902c5)) (q (w 0x70a46cc78502fe 0x16842fe48db82a2 0x237628e85728b43 0x10e246fc4110909) (w 0x4fc20f48e182a2 0x16762ce85ec883f 0x238e0ba8491090d 0x2396026804f091d))) (q (q (w 0x1552464c4511191 0x128c24348e788a2 0x1866400861891d3 0x21ca400c4a30b01) (w 0x235433f43e787ce 0x21ce08383c28cff 0x73246ac67b0cd1 0x1962475c1a70356)) (q (w 0x7fc137459d8b3a 0x199634f866491db 0x199a477c4eb096d 0x140423a86810d26) (w 0x23c62d0826c8d03 0x189a2ecc5d9037d 0x1842313c6030d2e 0x4ec0cd46118d2e)))) (q (q (q (w 0xb94049419b84f6 0xefc083836891e7 0x124c2ba4107878a 0x23de24984da91eb) (w 0xac247cc6930cad 0xf841df48fb87c2 0x23fe18a83c291fb 0xac2480c46b09dd)) (q (w 0x130c20f49038746 0x8c429e4905891a 0x23ea483c55f0aca 0xe6c2a9490987be) (w 0x10dc2ce82409217 0x2436234855e8b3b 0x135a487c8d508f1 0x6c445e442d885a))) (q (q (w 0x178e43285e29223 0x4a432c8ab0499 0x8bc14f46dd8dba 0x24560a281f31227) (w 0xaa400288cd0c05 0x2e401b80330c07 0x233607480eb017a 0x245e26384c50839)) (q (w 0x24660fb81fd119d 0x246e2be82330a7d 0x2476141828107e9 0x144a48fc3450561) (w 0xc6420449218822 0xabc1d28923881a 0x113c2b049258556 0x102c3f28408924f))))) (q (q (q (q (w 0x24ae109827a9253 0xa7a421c8430281 0xb74204492d8356 0xde42c0492f8816) (w 0xd0427082b11263 0x24d629485809267 0xb1a49bc5a104dd 0x84c126493985ae)) (q (w 0x24f61bd85109277 0x24fe3a380650d81 0xf1a445c4c31115 0x9dc08548ff91fe) (w 0x32c09049418162 0x251610985189287 0x48a4a3c69f0b79 0x252e13789499072))) (q (q (w 0x253609683430815 0x1fde2c187f70aa5 0x223c353494f8a3a 0x254e2c183b112a3) (w 0x3ae01a825b01d5 0x255617582f10c05 0x250c4abc83904e1 0x14c181495981e6)) (q (w 0x4924adc3c3077e 0x51a4aec23f10c6 0x158c2c0822f0362 0x1024094834a92bf) (w 0x258615782ad080e 0x11d24b1c31d0971 0x118427a49658926 0x18f24b4c58512cf)))) (q (q (q (w 0xed43f68947928e 0x1614494496b8202 0x25b61a786029253 0x25be1c6838901a6) (w 0x55a4b6c35712d9 0x25c621c843308aa 0x19ec4b9c6ab0b05 0x25c432cc65912eb)) (q (w 0x142ca86490ba2 0x34c17882bb01ae 0x64229896d071e 0x187c21c84330656) (w 0x1a4c33d86330cae 0xbc415d86a90d56 0x113c27a497185d6 0x240e1d0890292ef))) (q (q (w 0xed248fc341123d 0x15924bcc2ef01ea 0x6b44b1497b853a 0x19024b1c4f509de) (w 0x482334c6690cf6 0x8c01c497d81e6 0x48a4bfc0930122 0x1d4459c5831166)) (q (w 0x140432586849303 0x250c36f49838c86 0x261e1098512930b 0x15944c4c4ab0a7d) (w 0x8b40b08245028e 0xd9c22385110a32 0xb1c49c82ad05b2 0x262e20d8585090e))))))) (q (q (q (q (q (q (w 0x51c4c6c4a708d9 0x26324c7c5330a56 0x82c12281470ac6 0x263c288851306e2) (w 0x26240a3498d8562 0xd9c2888519045a 0x5844c682ad08ca 0x161438c8445089a)) (q (w 0xbfc17e898b0836 0x161438c848f090e 0x8624c4c00d0836 0x144428c81970a66) (w 0x3438c841b1312 0x26360fa85149317 0x215611f88550c6d 0x154c11f851b1319))) (q (q (w 0x1a94325868d0bde 0xe6c1c6862f0c6e 0x1d4c064874d0576 0x1d1c36f82571316) (w 0x218e431823e8c5f 0x51a4c6c4a30eb9 0x24341148991894e 0x93c11f49938ac6)) (q (w 0x196c219844f0ac2 0xe3431b864b0bde 0x1b7a4cac1f50e8e 0x1d3415d8995019e) (w 0x145420889930722 0x1d1c38c852b0a22 0x26343ab49958ea6 0x18bc4c6c58d0b12)))) (q (q (q (w 0x18be4c589950eb6 0x262e1c5885b0249 0x4824cac80f0241 0xc341da485d90ba) (w 0x265e4b68955064e 0x51a0cbc1971255 0x262428881910a66 0x264a0c8c7190836)) (q (w 0x266629585151206 0x6444cdc2af0e32 0x10e422c8156933b 0x193c2e884190866) (w 0x34c00285950c92 0x171432b812101ae 0x1abc35486010d26 0xfdc3a785830202))) (q (q (w 0x13e43a887170e96 0xaec3a4803d08de 0x65c4ce875b0e9a 0x18bc0c88753046a) (w 0x267606d8248832f 0x145429988bb028d 0x1742299c5850426 0x5b40ab85950c92)) (q (w 0x34c21c8433000a 0x1a4c3f6865701ae 0x160c32586a90b86 0x1d3c2998749101a) (w 0x1c6438b874b07ee 0x123c2088235007a 0x1d3415d858500a2 0x18bc0cb81910ea6))))) (q (q (q (q (w 0x26344cc875a807b 0x1c640c8803d032f 0x1a9c2c1403d855e 0x1a74299c69f0323) (w 0x26524ccc5710c5f 0x26344cc499f8202 0x14ac297875b0eba 0xf423f85110a36)) (q (w 0x17445a403d8922 0x160c458863688ff 0xaec4d0c38d1163 0x1b7c4d2c0cf1347) (w 0x106c4c987530722 0x14ac28885150e9a 0x120413d49a78e32 0x265a240c2170a32))) (q (q (w 0xe3c0368071072e 0x18cc30f8127071a 0x1a4c33d85c50c7a 0x1aa435586010d3e) (w 0x36408086af0d4e 0xaec1fb874f0b06 0x1c5c3a584810e92 0x4c04a836b0ea2)) (q (w 0x1d343a9875b0e32 0x15bc1e7896c812b 0x1a6c0368071072e 0x1a94093838d071e) (w 0x192c35185c30c6e 0x1d3c06c880d0b06 0x14bc3ae82bb07ee 0x3b405885150a36)))) (q (q (q (w 0x1d2c3a9874d012a 0x4c24887510e2e 0x269c3ad8719007a 0x85c0d48198812b) (w 0x85e2c28519091e 0x65e1578719032d 0x192c1cd86370719 0x2dc060880d0dbe)) (q (w 0x2de38c8013042a 0xaec05b80ab10c9 0x14ac1be875b0e9a 0x2543a382150a2a) (w 0x85c20d8753032e 0x25638c803d0026 0xabc04a83f70601 0xa1c37e403d807a))) (q (q (w 0x2de06586de812b 0x85e34e869f0d4d 0xaa2143c62f0add 0x2dc1c6437d8c1a) (w 0x1aa434986330903 0xe6c36f45c38b06 0x1d3415d85c30c1b 0x1a763a9899b0eb6)) (q (w 0x263c222802f088d 0x1a724c7c41b0a22 0x161401e898f032e 0x1964219403d8e32) (w 0x1d5c32cc451032f 0x26464c8890c931f 0x157a4cbc32f080d 0x6a4247499b89ce)))))) (q (q (q (q (q (w 0x26a61d08992934f 0x26824d5c64b0c6d 0x1c409349a181b2 0x85c2ba49ad81ae) (w 0xf4c37e42178b06 0x9cc2d086ae935f 0x18042f849b18b06 0x160c11f86af0be3)) (q (w 0x26d606782571367 0x19e24dbc24f053d 0x26e626a867992ea 0x18cc34985bf0241) (w 0x130c01e85869377 0x240c486403d8d3a 0x145420d89a88d3b 0x26343ad852b0a22))) (q (q (w 0x170a01ec719007a 0x101c3a683910576 0x1d4c3ab875d0b16 0x12a4252831d0636) (w 0x22aa4d4c03d0562 0x26f612382490056 0x15bc09083ab071d 0x1a4c34d85c50c66)) (q (w 0x1abc35486a50c02 0xeae06c85830d46 0x84c3a481011361 0x146c0ba83ab0e8e) (w 0x26c60fa8511091e 0x170e48683910b85 0x142c2e186590eb5 0x1d5c2c589b10822)))) (q (q (q (w 0x206c4de45c38ea6 0xeac3a388810cb3 0xaec2e185150a36 0x1c644d485850e9a) (w 0x162c25683170922 0x1d4c254875d0eae 0x170e01e82b1094a 0x170c3a783f7077d)) (q (w 0xf4158831d062e 0x22061d284068b87 0x144428c822d028d 0xac425685c30836) (w 0x243201ec719007a 0x12f42c345c386ea 0x26c606c81209353 0x192c356858b0b05))) (q (q (w 0x101c1c883890c6e 0x12a418e831b0eba 0x170a31bc74d069a 0x18da2e1c2b11206) (w 0x1d5c2e1874d0576 0x101a31bc753007a 0x240c1ba83731336 0xf431b84a50562)) (q (w 0x1ab63fe85548c6f 0x135419c894d0d7d 0x160c35186a50cea 0x2634248875b08a2) (w 0x18dc3ab831d0eb6 0x26ec1c449bf8ea6 0xaec1cd80cb01ea 0xac44b086df0dfa))))) (q (q (q (q (w 0xdcc3a7874d12c3 0x26fc158836106e2 0x18dc3ad803d069a 0x18341c446378ea6) (w 0x18de4d486369377 0x10444dfc4510865 0xe4448685130eb6 0x195c2b883890a36)) (q (w 0x1a94349869b0c66 0x2d42c186a30d52 0xabc25483670eba 0x1d5c01e834d0922) (w 0x18dc3a682bb07ee 0x22c44dd46378ea6 0x18dc2e189c18eb6 0x1d3415d803d069a))) (q (q (w 0x12a42e146378ea6 0x26342c5875b0eba 0x18de01e87570c6e 0x65a4e1c8590715) (w 0x264c22785130822 0x22c41c441978abe 0xcb408d83b69327 0xe3c06b80d312aa)) (q (w 0x19ec31e86330c3e 0x1aa4355869f0d26 0x65c4e049c58d4e 0xdc41a687190576) (w 0x1294158874d06ea 0x65e3a9803d0c6e 0x1d6c2b182671321 0xdc41ba8197131a)))) (q (q (q (w 0x1c6431b84a50562 0x2bc1244197807a 0x2636174848e8c6f 0x14b415884ad028d) (w 0x664247499186ea 0x14b410585129383 0xdc41b9895e938f 0x257e25485290562)) (q (w 0x27261808007058d 0x65c4e5c4c30b0d 0x181e30382a8939b 0x106c05a89910a25) (w 0xc0400389889323 0xabc25d81a9091e 0x106c1d3899106ce 0xf44af81970986))) (q (q (w 0x1d3a4afc9cd0e32 0x27344af898987ee 0x111c01782c692bf 0x113c4e6c4451323) (w 0x274631a8388939f 0x9c24e9c46d0889 0x14cc2fa49d58202 0x27322fac2710a67)) (q (w 0x106c261895f08da 0x11842af495f832e 0x270618089c093af 0x1c16381610899) (w 0x51c105820d1382 0xdd428984c30836 0x129c25282b106c2 0x106c01e871912be)))))))) (q (q (q (q (q (q (q (w 0xdd42af403d832e 0x257e0808272832f 0x162c3ae88471269 0x2766096840c9383) (w 0xaec4d089db8722 0xce435f832f0ea6 0xebc09049dd8eae 0xaec19380d9071e)) (q (w 0x18cc35786010b8a 0x19ec30f86a90d26 0x27743a985830d56 0x27043a3874d13bb) (w 0x23f24efc03d0eae 0x27863a788fd85f2 0x24d24efc2b113be 0xed24f1c75d07de))) (q (q (w 0x35c4b7895501fe 0xe241c68357069e 0x18cc353869f0c7a 0x1afc4ed86a90d26) (w 0x1d2c1978339066a 0x1d5c18287510e2e 0x257a4b7c7530576 0x12340fa874902ea)) (q (w 0x25c42088519128a 0x1d2c4b7832705d2 0xaec11a87510e2e 0x187c35786010bfa) (w 0x1d4c2c186ab0cf6 0x17f601e87571382 0x102c4b7c1290d7d 0x1afa4edc32f0672)))) (q (q (q (w 0x101c1a189e580ce 0xc9c1d483890722 0xf4c37e89db0656 0x18cc30f85fd0792) (w 0x1aa435586930cf6 0xf43ab89c10b06 0x277c15887530576 0x278c15889e10e9a)) (q (w 0x10ca1d4c03d0562 0x121416985fd8822 0xc9c03882e912aa 0x13341d549db8656) (w 0x192432784190866 0x276c19a82a90c16 0x187c1c78357069e 0x19ec28d86330cae))) (q (q (w 0x1aa4355890d0d26 0x3644d085830722 0x12021d5c2bb08de 0x4041da49db8722) (w 0x12144a282e90e92 0x25c419349df8b0a 0x277c2088433099a 0x1d4438b874b0ade)) (q (w 0x1a9434d87470576 0x1a9c34f863d0d46 0x187c35486930cae 0x103a266c6ab0cf6) (w 0x25be197833912de 0xc9c17488df12e1 0xf241e986fd12de 0x276c486851b099a))))) (q (q (q (q (w 0x1a4c33d86330c3e 0xeac2c186a90d56 0x1d4438b874b0576 0x1d34158830509f2) (w 0x1d4c01e87571382 0xea44c483a90b0a 0xea6158803d13c6 0x14421d5c60b0551)) (q (w 0x10cc28d84cd8822 0x1a4c34686570fe6 0x163435186a90d4a 0x8b429f460b88a2) (w 0x160a351c5110a32 0x182e3ad858d0c16 0x1a9615488410ba5 0x182a3fec7fd0a9d))) (q (q (w 0xaec3a6875b0c1a 0x1d5c1d487530e9a 0x10e40b6845e8753 0xd04480416d8866) (w 0x210611585148c17 0x237e0f781470a5a 0xf438c834109e6 0x25c61d484bd0562)) (q (w 0x40407a80950e91 0x25c448f8900812b 0xea61d484bd007a 0x187c33d85c10245) (w 0x277e033832b12e3 0x12f44f0c3f70b0d 0x189e31382a893c7 0x192c32149e786be)))) (q (q (q (w 0x240c4d4890c8c87 0x192e1d4852b055e 0x2fa486c109078d 0xfec1bf80a9051a) (w 0x237c11484f3028e 0xabc38c89030ac6 0x1a742c2852b0a2a 0xf4325852b055e)) (q (w 0x1ffc3ab40a98752 0x237e4c787528c97 0x153a325c64b0ea5 0x11441cd80cb10c2) (w 0x12f43ab86df0576 0x27a6306864a90c3 0x101c157812d0695 0x21842c349eb8812))) (q (q (w 0x1d4c054875b0e9a 0xaec4c748618a36 0x10443ad87530e9a 0x218405484bd0a22) (w 0x15418048618b0e 0x1fe24c7c487090a 0x14cc13747f98c1a 0x1d4c4df875693db)) (q (w 0x229e453865693df 0x14bc4f8c3eb0b01 0xcaa4f9c5890eba 0xcbc35f861f00ce) (w 0x1aac48083490cf6 0x1d6c4f9858311be 0x16043ae46ab8b0a 0x27de06c874693eb)))))) (q (q (q (q (q (w 0x1d343a982bb0d55 0x27cc43085110822 0xf41d480a90eb6 0xaec3fc87568d57) (w 0x25d430f47f98ea6 0x25d6033882e8c3f 0x24041a4832f0d7e 0x263c15d84110ff2)) (q (w 0x16143a9875b07ee 0x21843a686ab0a36 0xea4157875b13e6 0xeca054c0a9007a) (w 0xea607b858312a2 0x1aae20583770819 0x237a3fcc8470b01 0xaec19348618576))) (q (q (w 0x9d40d3819891bf 0x130c242805512a3 0x2a4445841b0a32 0x13ba054c719007a) (w 0x3d41d949f988c2 0x160c353869f0c7a 0x27ee03388b48d4f 0x192a4fec2490e8d)) (q (w 0x25843ad49ff8722 0xabc1b883730b86 0x12f42c280a9069a 0x59412649618ea6) (w 0x12f42c289dc82cb 0x2bc05a81650e8e 0x1c644b083670012 0x5963a6874f0152)))) (q (q (q (w 0x19c38cc12d0d7d 0x18f434f85bd0246 0x1bf407a83b30c7b 0x2776033812292c3) (w 0x171409586fd01ea 0x160c35f86af0c02 0x171620384090686 0xcbc3a982bb12e9)) (q (w 0xf8420383430d7e 0x25d41c8899292eb 0xd843a682b10576 0x1d4c054834d02ca) (w 0x16343ad41658b0a 0x1d5c0b289759382 0xc020b2c03d097a 0x264e245827b00a6))) (q (q (w 0xcbc1a489e50655 0x280613285629383 0x59401e850f131d 0xb4c2194a038152) (w 0x1a4c31986570712 0xaec2c189c50d52 0xdd450185130822 0x1c5c3a582b106d6)) (q (w 0x1d34054834d0ea2 0x1072319c74f0ea6 0x4f410e441d827e 0x58609c8160843b) (w 0x662210c13f0841 0x4ec0ce41998276 0x59e09c8166833b 0x86210dc13d0435))))) (q (q (q (q (w 0x4f44124219827a 0x164e09d85928caf 0x246a354c13f122d 0x4f44a8482586f6) (w 0x1fce2c687f2922f 0xb0a293c4290a4d 0xa8c17b42c38542 0x61e099818685ef)) (q (w 0x81a22fc42508bd 0x4d41024207826a 0x55e0988156840b 0xd7a250c4270941) (w 0xa941ae435f854a 0x616099818486bb 0x105a0acc13102b1 0x4dc20a4417826e))) (q (q (w 0x106609b8418882b 0x179240fc58d103d 0xa5c3f445e5826a 0x234609988d08fd3) (w 0x24ca48dc2a312a9 0xa944b649338806 0x16562ca800492a3 0x82002c5970009)) (q (w 0x169c01045978b4a 0x16962d580488043 0x29a024c5a90091 0x171c0a040a78b6a) (w 0x16a62e481408b4f 0x5022d5c5cb0281 0x181415441418b9a 0xaa630482a88b6b)))) (q (q (q (w 0x163a2c1c6af0b05 0x1acc2c745c78d62 0x163e35a858e8b93 0x1222dcc69f0b71) (w 0x1a4c2db40498d3e 0x165e34985968b6f 0x16ba053c693014d 0x19ec2d245af8cf6)) (q (w 0x16ce30085b28b4b 0x822ddc6010b75 0x1a5c32640218c02 0x173634b860e8b97) (w 0x16d22d4c6990b51 0x1a2c2d545b58d32 0x180634586068b57 0x1852154c6730551))) (q (q (w 0x192431546058c92 0x165632485948c0f 0x174a1d5c6490755 0x17fc00245d38bfe) (w 0x4e609c8012800b 0x4a0a1c1430025 0x4bc009413f827e 0x4ee09d8012825f)) (q (w 0x4a09ec13d0025 0x1cb400945ff8e46 0x183e39880128c13 0x4a30ac73d0025) (w 0x1bec009462b8e72 0x19363a080128c93 0x4a339c7350025 0x2c0a340138d7a))))))) (q (q (q (q (q (q (w 0x3e00781468017 0x105a008c011028d 0xa9c20a4147854e 0x105e1538418882b) (w 0x10520a3c423028d 0x108c20b44158846 0x106618d88ee882f 0x10ca33dc3451265)) (q (w 0x1044067838f113a 0x263c36f87470576 0x157c2b1844f04ca 0x59431985890eb6) (w 0x1d341b08371069a 0xdd43fc875d0ea6 0x18ce01e80a90562 0x157c3ad860b13dd))) (q (q (w 0xe242198391089e 0x1044422885911f2 0x5941a6803d0a26 0x182e3a980a90c66) (w 0x1a2e1cb83930755 0x46c19646938712 0x20b434bc3b7071e 0x21144b9888f10b2)) (q (w 0x121417486998322 0xd3401e860b0a12 0xd9c05a874f02ca 0xaec0548633055e) (w 0x42284c7530e9a 0x121c28981a50a5a 0x18d43fd84330822 0x9343a380d9071e)))) (q (q (q (w 0x2404277844f1156 0x25d43ab834109e6 0x2bc05a82bb0a12 0xf43a683670012) (w 0xabc3a980a9069a 0x5944f081650c66 0x42284c9cb02cb 0x5841248231034e)) (q (w 0x2d41638513089a 0xabc1b38009015e 0x15428483f70602 0x106c44584c3090a) (w 0xf601e80a902ca 0x20b40b2c2ef11bd 0x182e3a6850992e6 0x1d4c19787550e9e))) (q (q (w 0x101c3ae875b0b12 0xde4297852b06f6 0x18ce01e841d0a22 0x1d3401e85090ea9) (w 0x13843ab469f8ea6 0x157a357c9f30b1a 0x1abc3ad85c309c6 0xdd4203832f0d3e)) (q (w 0xac4319837306e2 0x223c30d45c38e9e 0x1a7e41b826e8c67 0x9ba357c2650e8d) (w 0x170c2c346b181ee 0xd841ef895a8b87 0x170e01e82b10b86 0x4f2359c0b50a25))))) (q (q (q (q (w 0xd9a35ac00f0016 0x250a359c5110d66 0xeda35ec6df0202 0x1c8e08086fb85de) (w 0xfc41d980f70df9 0x21dc35e472d8792 0x223c0c84731901a 0x1ce617789528e6b)) (q (w 0x1fe239ec31d09e5 0x16343ae8757095e 0x19c4ae47418b12 0xabc20e86b2913b) (w 0x171246fc03d0b86 0x107415786a307de 0x13222e2c03d0b86 0xd0432548ef8682))) (q (q (w 0x254e14d84f69267 0x168c346854f089e 0x24cc20589ff095e 0xabc20e86a307de) (w 0x1d6c28d803d0b86 0x1d3c46f85c50722 0x115c22c88428b8b 0x255631785729267)) (q (w 0x1d7428d896d8792 0x271646f85c50a52 0x2714203832f0c15 0xf43aa874f0ea6) (w 0xbd424c84748c17 0xae41d589510282 0x5ac12881550862 0x26cc121838d069e)))) (q (q (q (w 0x84c3a380cf0716 0x1d2433289ab0be2 0x1cc40c8880d0b06 0x182c1c8874d0dbe) (w 0x1d2c3a8851903ea 0xc143a9841d0e2e 0xf43aa874f0b86 0x237c2e285290eba)) (q (w 0x10c61e485728573 0x171600480af10c9 0x66a305c0f50df9 0x1d720cdc00d0166) (w 0x1cc628d884712da 0x219620388ef0b0d 0x170c46f803d0e62 0x19e633c84da8e63))) (q (q (w 0x1d1a477c2af0749 0x26ac1c580cf0b8a 0x1d341b386df101a 0xd3428687310722) (w 0x237c2e182af0572 0x404033894a8573 0x1afc0fa82830e92 0x1d741f7894d0a32)) (q (w 0x170c20e875b0b12 0x251c4a14731807a 0x252e36f80f512f2 0x27161f886fd0792) (w 0x1b7c06480671149 0x253420386bf0722 0x1d1c3a682bb138a 0x10743a98755128a)))))) (q (q (q (q (q (w 0x27162e18341007a 0x15da4f7c9430e99 0x21d413883b508e6 0x1b7a4f9c837111e) (w 0x3dc4f985bd13de 0x1d541e483f10dfa 0x27be3a4875d0a36 0x250c1e989f30b79)) (q (w 0x4ac36f86fd0202 0x1d244f7840b0e9a 0x162c3ab8341138a 0x1d5439885290eba) (w 0x1cc628d85c3007a 0xedc4e2c9470245 0x1d2408082ef00ce 0xfbc4a686bf0506))) (q (q (w 0x27be3ad85890eba 0x27fe157819b06cd 0x31c10385950bcd 0x25ac04b82230192) (w 0x1c5c3a581130dbe 0x15dc0c1847301ee 0x168434d86b104e2 0x191431d80f70b76)) (q (w 0xf241f8872d0dfa 0xd3428d87550e9e 0x18c41c540978eba 0x40406583d313e6) (w 0x4ac1c886df0dfa 0x25c20584070e9a 0x1d5c1a089ff0e92 0x27bc294875d0b16)))) (q (q (q (w 0xae4398834d0a1a 0x1d5427c88df0a36 0x25e3a785c3007a 0x2c413b81190215) (w 0x21dc4a142078a32 0xae636f8223901a 0xbec18982070815 0xf8420e88ff077e)) (q (w 0x11ce1f08864840f 0x22c42ddc0cb0715 0x1cc61c8872d8dbe 0x81c1a6874d08e6) (w 0x81e2e18097007a 0x16343ab83411101 0x25c1f082af0eb6 0x1d5a239c2070b86))) (q (q (w 0x219618d834112ea 0x1d5c27b81ef0015 0xbec18b813d12ea 0xefc058852d0aae) (w 0x22c647f85110a32 0x32c46fc0670249 0x20144a686bf13df 0x22c41a685bb0c72)) (q (w 0x101c1c8874d0dbe 0x1074103847310ca 0x170c04b83e1007a 0x81e34f85bc812f) (w 0x26c2239c8710659 0x12bc48045c381ea 0xdcc49e469f8eae 0x144c1ba85189163))))) (q (q (q (q (w 0x19c38c840e9203 0x5941968379065e 0x25cc1a6882d0a22 0xaec17788b10d32) (w 0xfc44bc86fc927b 0x27ce1fb874f0792 0x1c44a882cf0901 0x26ac0b2832d00da)) (q (w 0x1a644b9880d105a 0x1d4449e82b1060a 0xaec177841d0e2e 0xfdc3a787530e9a) (w 0x120601e8755012e 0x14ac3ae85890eb5 0x20d4137493d8a5e 0xa0c04a8749076e))) (q (q (w 0x1aba4ffc5890eba 0x187442c838f01b2 0x187649e85631382 0x1d1c35f80d91139) (w 0x103c1278265025a 0x1d6c34e85630c3a 0x14441a6837113fe 0x22c448081f5127a)) (q (w 0xaec177841d0562 0xfdc3a787530e9a 0x120401e8755012e 0xcb40f889e48c3b) (w 0x1d5c41684f30d3b 0xc744f989750c82 0xfdc3a782ef0b0a 0x1d3415d803d0eaa)))) (q (q (q (w 0x18744328753012e 0x1a7c35146af8902 0x1a7e15785410b1a 0x3d444ec9710659) (w 0x4ac35f86fd00ce 0x20b434e49ff825a 0x276c2ab863509ea 0x162c3ab89ff081e)) (q (w 0x1a7c3ad85290eba 0xbbc2c2841d0a22 0xf43aa83f70e9e 0x1d4c04b874d0576) (w 0x1abc240861d10ca 0xe3c44883b68903 0x1d1c3a480d90202 0xd9c05a85c50336))) (q (q (w 0x18741578481069a 0x1d343a782ef0576 0x1d543a9809707ee 0x190c4bc4097807a) (w 0x12fc2c34481901a 0x259430ec7570b8b 0xbbc4b988d50d3b 0x1d543a784110eba)) (q (w 0x1a7e1ef83eb1162 0x1d720c2c1030309 0x11d424889f10d3a 0xbbc208897311aa) (w 0x25c2e289ea8d3b 0x1d3c34e86af86f2 0xac434f875512b6 0x12e234ec03d012e))))))))) (q (q (q (q (q (q (q (q (w 0x27ae27784f5035a 0x1d5c4b288d512e5 0x1a7c3574a038eaa 0xac404b869d0a22) (w 0x6142c8469d807a 0xc441d5887f0bae 0x10415e82b50342 0x11d423d83b1076e)) (q (w 0x23543218329064e 0x1d444b9880d105a 0x10617787170e96 0x12da0c2c947076d) (w 0x16522ebc9f10362 0xaf401f86af81f6 0xca419383b70c9e 0x1044168643028e))) (q (q (w 0x1c5c3a58973101a 0x10ac3aa84f905de 0x101c197874d06d6 0xd841b8874f0d3e) (w 0x25c158869d069a 0x34c002469d807a 0x274a34fc12501ae 0x188420883270566)) (q (w 0x275a502c80d1406 0xad43014a078a56 0x19a44b24a09857a 0x22c437e841112f2) (w 0x19a617783c907da 0x14ac2af844f1371 0x1d543ab8493140a 0x1bf41e9894a940b)))) (q (q (q (w 0x1d5c3348a0512de 0x1d342c282b1012e 0x1a741fb874f05de 0x1bf2334c03d0eaa) (w 0x252e1e483ed0902 0xd244f2c9e50651 0xf4c4bc4a05865e 0x282c09586fc9417)) (q (w 0x1884502840f141b 0x252c0c8880d111e 0x1d3c17782b10cd2 0xf43aa869d07ee) (w 0x11d41a684cc8cd3 0x6444478665076e 0x14bc4f880950922 0xbbc15886690eba))) (q (q (w 0x1d5434e83f70e9e 0x40413744cd807a 0x1d1c10987490cd3 0x7d40c889b5106e) (w 0xde428a86df0eb6 0x1d3c26683711206 0xac434e83f70e9a 0x3d431e8978899b)) (q (w 0xfc437e83c91246 0x186c4478a0c8c7b 0xd0c35f80670652 0x248c31e8407065e) (w 0xf43aa84cd05de 0x1a764b786fc8c7b 0x12024a5c73513e5 0x10444e749f187a6))))) (q (q (q (q (w 0x19d44b284d5139f 0x124c30d888d0cca 0xd0c094840e911b 0x223419480670d7e) (w 0x252c4f886fd12de 0xbbc2c284cd012e 0x223601e87550c7a 0x27ea4a5c94b0ea9)) (q (w 0x283635f89f38196 0x1bf40948a0f8dbe 0xd044a5840f13e2 0x18f43a6888d0eae) (w 0x18f601e8755099a 0x51c446c0050ca1 0x27c630f83289297 0xfc41a181290815))) (q (q (w 0x441b385109423 0x250c357864e9427 0x21dc0a3806d00e2 0x1d2c4068a03116a) (w 0x32c3aa82ef0e2e 0x10ac27c874d0dbe 0x9c2357c03d012e 0x143164a159292)) (q (w 0x1abc2e28096942f 0x4400588a09433 0xd3428a48a1801e 0x19b440281249437) (w 0x1afc065847500ce 0x7c436f84910822 0x11844b484ef139a 0x18f4177874d074a)))) (q (q (q (w 0x28642668341055e 0x1d5404b86af097e 0xad44a8463d807a 0xe2c1c6807100da) (w 0x10ec50946af824a 0xa6414585870ac2 0x25c4194443b8a52 0x2544b8c06712d3)) (q (w 0x286612b87f69427 0x284e35f82ef1425 0x25a6033833912d1 0x2796197834313c9) (w 0x250a50ec8ef0999 0x1b7c37e8a1f81ea 0x28742074a218256 0x21dc3a683ef1442))) (q (q (w 0x1d74406862113ca 0xf43aa82ef0c7a 0x7d449049e5899a 0x20dc332826f08ea) (w 0xa0c3a489430b7a 0xbbc3a689218dbe 0x254248803d0eaa 0xfbc4f289350a52)) (q (w 0x18f631e875d099a 0x85a4f2c2990ac5 0x1d543ab82178926 0x1cd639a83b4943b) (w 0x270a4b1c46112c5 0x11d24e1c5bf0736 0x124c33c4a238cca 0x23be47784068cf3)))))) (q (q (q (q (q (w 0x2612512c34d0715 0x3b415c4985900a 0xfdc4a68a0e8573 0xd341e14a2787c2) (w 0x250c514c38b01da 0x203443b89ab0196 0xa0c007810a9457 0x1d3208cc1190516)) (q (w 0x133431e874f144e 0x18f61d08a06899b 0x162c2c487570eb6 0x248604a8920940f) (w 0x12443aa874d05de 0x1d7449e803d0ff2 0x25c26682b1140e 0x289c4f0874e944f))) (q (q (w 0x281c3ae85d7097e 0x25c01e82b1127a 0x258c3ad493d899a 0x1d743ab8589097e) (w 0xf418e884712ea 0x133449e8865012e 0x281e2c6861c92c7 0xefc1e283650231)) (q (w 0x1d7418b84b50876 0x1d6c157858b12ea 0x258c04b840b140e 0x1874266893d10ca) (w 0xa3c4504119812e 0x16243a0875d0a62 0x248221dc4cd127a 0x25d43ae84910a52)))) (q (q (q (w 0xbbc3a684cd0b16 0x1d5408c83f70e9e 0x187621d875b007a 0xe4436f80cb0d5d) (w 0x201442c8a21081e 0x104423a866d0cce 0x118427789cd0922 0x10ec3ad861d0eae)) (q (w 0xfdc3a6874f05de 0x1c5c3a881190b0a 0xc1404b803d0eaa 0x258c266893d10ca) (w 0xed41ad891a807b 0x12043aa41198766 0x10ee248856e86b7 0xe2a266c83b0765))) (q (q (w 0xe6c06583b31122 0x12444c7461d86aa 0x1a6c280856f0822 0xecc31f863b1186) (w 0x1d341aa86a68c77 0xbbc511861a8ccf 0x1d54209849302ca 0x88a30dc74f131e)) (q (w 0x1bf436f866d81ea 0xfb4357c74d0d4f 0x1d0615883df0e9e 0x10cc1d886430cb5) (w 0x228241dc2ef0576 0x251c1d9486584ce 0x224636f80f51286 0x15ca490c1d3136d))))) (q (q (q (q (w 0xeca266c0f7099a 0x24f62b986b109fa 0x186626a8619064d 0x1d644b1c51d12a9) (w 0x263430c4975807a 0x263c24884bb0352 0x1d4c20f84510576 0xacc34949b78eae)) (q (w 0x104420a89d30c9e 0x203446989ab0a02 0xcbc4db842b0322 0x4ac204840f0b0a) (w 0x25d41e983cf0dfa 0x1d2c3a8875d0a3a 0x11bc1d3875b0e82 0x1a4e01e875906aa))) (q (q (w 0x187636f80f50c39 0xe22353c12b0d4d 0x35c192891b072e 0x21dc4ca812301a6) (w 0x223c1db880d1356 0x1d4404a89758322 0x26de1aa836b0e2e 0x1a4a503c85b023d)) (q (w 0x1d643ad82b1136e 0x12ea349c74d007a 0x1d4a4dbc48f0352 0x104c1598a2393a6) (w 0xd5417780410d32 0x103c2c2832f0e9a 0x1d04158836b0812 0xf421087550eb2)))) (q (q (q (w 0x223c1db46938d26 0x1a9e353874c944f 0x32c4e146938d26 0x270e36f83551442) (w 0x1cc240ac1f51029 0x1d64516c74d06aa 0x1a4e3498a2f807a 0xaf4518c2b51235)) (q (w 0x270450280fb1467 0x18d4402882d023e 0xe6c065838b0c72 0x1d3438b87510dbe) (w 0x27061a486bf00ce 0x28d64c784e71399 0x28de208851b0a01 0x262a51cc3ab0cc1))) (q (q (w 0x270251dc39b0196 0x103c1aa82b106d6 0xf43ac87410e9a 0x1402349c75b0d26) (w 0x273c2a749c191a6 0x289c0c849cf8a02 0x1a4e5178692947b 0x1d4a517c0671165)) (q (w 0x270c3a64a3f8b8a 0x18d2520c03d0eb2 0x104c1c4847511aa 0x290e1aa82ef0576) (w 0x1a4e3ad8a410d25 0x21f615d806710f9 0xae61fb82b90785 0x183415c834d0e59))))))) (q (q (q (q (q (q (w 0x288a396c7410e9a 0x1d6a511c2b30576 0x1a4e349874f0e5a 0xe6c065887d147d) (w 0x19c51d472d8dbe 0x18845024a418dbe 0x272c3254a05901a 0xcbc2054a458a3a)) (q (w 0x4b439686be948f 0x3b41fb8a050816 0xfdc1df82e90786 0xae615c874c8e5b) (w 0x1bf4524c0f313b9 0x292e096812b0d7e 0x1332526c583100a 0x104451144cd87a6))) (q (q (w 0x127424d8842949f 0xa7c0e984dc893b 0x7ca2a4c24f0a92 0x15520f9c29f0356) (w 0x153c33a868d0a92 0x63c43245498d1a 0x146c0fa85631326 0x104446185010a0e)) (q (w 0x264e488898f108a 0x29462b284ed053d 0x264e4c9827f10ca 0x7fc28d8a010e8d) (w 0x104446185070a02 0x1d24488898f108a 0x26143434a539326 0x28d428d84110a02)))) (q (q (q (w 0x1d343a7835513ae 0x20be15d882e930b 0x1afc03389850ea6 0x1d240808a530692) (w 0x103c19785851326 0x1d341fb874f06aa 0x1d04204803d0eb2 0x159c15886930742)) (q (w 0x113c24889b8930b 0x20042af85810eae 0xcbc4c2875d0a6a 0x1a4c1d08741081e) (w 0x124c26a49858562 0x111404a844f0eba 0x1d5c1598753076e 0x1a6420986750c86))) (q (q (w 0x1042d1880d140a 0x26143aa842105de 0xcbc3a6874f06aa 0x1024207858507ee) (w 0x1d041b5803d0eb2 0x10615886930742 0x101c2c384bd0695 0x256c2718196930b)) (q (w 0x101c4c2834b032f 0x26161fb85870742 0x22d24c9c5a10d61 0x1a9c0204a058196) (w 0x4b44c24a358e9e 0x10415886930e82 0x14d42c04041946a 0x261628d85628e83))))) (q (q (q (q (w 0x24f61e980f71279 0xf241f8861d0df9 0x187601e87590082 0x28d607a83d30765) (w 0x27d628d851d13e9 0x18842808a4f0655 0x27d4422880d1186 0xc6c1a086bf00ce)) (q (w 0x1874207832f0686 0x248c2c2874d06aa 0xf43ac875b0082 0x27d652086be8c3b) (w 0xf4c4b04a4f8252 0xf341d949618dfa 0x3d40c88975111e 0x14ee119853a92eb))) (q (q (w 0x25d652789750df9 0x18763a786a70c39 0xec2353c8c30c7d 0xf244b149839306) (w 0x2956249857094a7 0x64443a8a450eaa 0xe4420583410eae 0x1d640208a530a3a)) (q (w 0x1fbc4e74a45807a 0x192e32588451186 0x1294277844f0ff9 0x273c3a947fd8a3a) (w 0x1a6446187ef0576 0x1ff43aa82ef108a 0xff43a683550c96 0xe440208a450b0a)))) (q (q (q (w 0x1d6c01e87590a3a 0x216451183888c97 0x108420588450b0a 0xf425484af0636) (w 0x16024e7c04107de 0xd544e7453b8a76 0x14ec01e87590e9a 0x1041f7803d055e)) (q (w 0xe443a7864b0eba 0xc54242464b8c3a 0x189c1ae49cf931e 0x121417483b086bb) (w 0x106c261834d0c4f 0xddc4984a238152 0x1542522c53b1263 0x295e22e84dd02de))) (q (q (w 0x1fc252cc2ab131d 0x296451147f18986 0x288e1d384c30836 0x1a8a52cc1f109e9) (w 0x5c1964a5b8836 0x121252ec2bd071a 0x29862618a5f8836 0x153c2aa82270a4d)) (q (w 0xc3418483268a4f 0x10c00b80048613 0xd7a00bc32b064e 0x298e1c4838d013e) (w 0x1114344844f0a4d 0x10443a981470b96 0xd7c00b862c8a4f 0x27e1c4838d013e)))))) (q (q (q (q (q (w 0x18a405482c90551 0x1d441c48a63069a 0x2282316c7590e96 0x8e44fe46898512) (w 0x93c060850503ea 0x2de05b838a8473 0x12124fec64f0829 0xa7a531c4a505f2)) (q (w 0x10c17b4a6583e2 0x209a533c32b064e 0x8e41c54827897a 0x296c15680a88473) (w 0x42417f83c48153 0x29a617483288213 0x29ae22682d9088d 0x263a536c06d0c05))) (q (q (w 0x29be20d8a5f062a 0x29c616e82e3104d 0x29ce1e280b306d1 0xabc1f082f911fa) (w 0x294c3ad4a7587ee 0x20a409689f494a7 0x1fda4fac74d0eb6 0x2164461860d0472)) (q (w 0x294c15c834d108a 0x1d743ac851d0e9a 0xe443fe42b98eb6 0x1d6c25e83410c3a) (w 0x4ac325460d8082 0x294e48f840a8ffb 0xd54527892f0ff9 0x1ff63ad874d0e9e)))) (q (q (q (w 0x246c15d80d7071d 0x14141db84150406 0x2164461888f0a02 0xeac32788450322) (w 0x40431d83cf0796 0x161432582ab0592 0x1c5c3a587510ffa 0x133437e8a4f08de)) (q (w 0x1d3c1aa875d0a3a 0xae44b6875b0e9a 0x1d6c3ae87590a3a 0xabc5268a528407) (w 0x2cc4fa42b987ee 0xab431dc34d06d2 0xfdc15c869312b6 0xae452a87568573))) (q (q (w 0x21d43ad87590a3a 0x147421887550322 0x64443a875b0eb2 0x1d3c1aa87228573) (w 0x1d540c8888f0572 0x1d743ac874d0406 0x3b442842038e92 0x24ba15cc3c30a2a)) (q (w 0xf42c188051496 0x292c206469387ee 0x124427787fd85c6 0x64440288750aea) (w 0x247c1fb84bd0b06 0x27aa428c03d055a 0xab448f82ab0ffa 0x7d4238826c8ffb))))) (q (q (q (q (w 0xaec22c85130866 0x1ff425f8753083a 0x1494291837d0b32 0x15cc24c84970a36) (w 0x168447c88750aea 0x160c4228191100a 0x1d2c3a888510eaa 0xb243a6875b0e2e)) (q (w 0x1a4c1e483f7007a 0x1ff63a4875d0406 0x272c428c8610ea5 0x148c1d5864f082e) (w 0x21d42ba85730936 0x1d5c50e846f0322 0xfdc34983c90ffa 0x1d743ad874b0ea2))) (q (q (w 0xb2427c87490e9a 0x922101c203007a 0x440b085130462 0xbc25380af016a) (w 0x29ac3f8898f06ce 0xaac20d80a908c6 0x1d32054c4bd055a 0x26b44a842318d7a)) (q (w 0xed41d982eb05e2 0x160c40282308d27 0x80e101874f0e92 0x1043ac8a750c19) (w 0x1041a088ee8463 0x1d3c1aa87388c1b 0x1d5430683c907c2 0x1d643a680410462)))) (q (q (q (w 0x1d6c31d872c8463 0x294a306c2ad0e9a 0x18ee156875b1386 0x1d6428e84310c19) (w 0x21d43ae82310eb6 0xf2431d460d8322 0x18343a783550e72 0x1d7411889a90eaa)) (q (w 0x1872118c7590e9a 0x18361fb864b07fe 0xd543ad8a4f12c1 0x35c48d463b8e9a) (w 0x18ec4b6840e8c97 0xd5430683450e62 0x147411883f70e9e 0x1d343ae875b0eb2))) (q (q (w 0x1af615d83888463 0xaec351834d1375 0x21642e28753083a 0x1d343ad89a9108a) (w 0x1cb6118803d055a 0xd3410986590a29 0x1d344d083890e8e 0xec407d864a8cb3)) (q (w 0x13ba325c3b3071e 0x10cc22785470876 0x192c1a686a30822 0x103c1e486590726) (w 0x223c43a89db1442 0x644402885911f2 0x1d4c15d8583108a 0x1d743ad87170ea2)))))))) (q (q (q (q (q (q (q (w 0xb2415682030e9a 0x1614118803d068a 0x10ee39683f70e9e 0x10ec23180a913d5) (w 0xd14396858507ee 0x2a6118803d0556 0xf844408313020d 0x1872083c041055e)) (q (w 0x1041578107074a 0x2d40cd41078406 0x130c4ad819b86d2 0x14743a689e90b0e) (w 0x10c415682ab0eb2 0x1d6428e819110ea 0x8e44a742318eba 0x211446188590722))) (q (q (w 0x10c449742398a3a 0x41c118874f0c76 0x2a40c888750406 0x1d6c3ae87590a3a) (w 0x1b7c0968a0c820f 0x283a218c74d0463 0x24ba21dc407068e 0x151e083803d0862)) (q (w 0xaec3168331013d 0x161c50e84c30ea6 0x10341c889550a46 0x1d743ad87170e96) (w 0x188442288590e9a 0x13e40548757101a 0x151c1d383c9020e 0x193c185868a813f)))) (q (q (q (w 0x105c19384d50a92 0x1d4c42882bb08a2 0xb5450e846f0fe2 0x1d4404f832f05be) (w 0x1d343ae875b0e96 0x22e440686210b46 0x13e4054875712e6 0x151c1e48107007a)) (q (w 0x1d4a04fc74d0462 0xa0410145498fe2 0xaac156854707ea 0x27e04f8107007a) (w 0x2444222861b0ea5 0x103c19782df05aa 0xd5428082390822 0x230c3ab875d0a3a))) (q (q (w 0x41e155874f108a 0x1d54208891b12c9 0x1fc4222834f06ae 0xaf406587530716) (w 0xb8c4ed86df0576 0x1c5c3a8839105ae 0x15243aa42398592 0xca419582ef0576)) (q (w 0xb7c16a86bf00ce 0x103c2a3c32f068e 0x1d6c08387590472 0x211442c874d0eba) (w 0x203431081910cca 0x18342c280a90eae 0x247404f83f70e9e 0xab415583f70406))))) (q (q (q (q (w 0x1d3c510809f0c1a 0x160c402809f07ee 0x126c26a409f8e9a 0xd0402040a98662) (w 0x27aa083c407068a 0x80e15584bf08c6 0x8e62de888f1469 0x10418d82af0a75)) (q (w 0x20c2198c92f0816 0x199c3a7454994e2 0xf241f983e30dfa 0xcc63ac809f0662) (w 0xf1230dc4af0a75 0xda400680b30606 0x8c4198430392b6 0x118c20f42318e9a))) (q (q (w 0x128c25e8827131e 0x1d4c17184448663 0xf2415982bb081e 0x108417787390d32) (w 0x16141a283310eaa 0xd5404f860d0556 0x8c41fb874f0e9a 0x8bc45043318eb2)) (q (w 0x136c0e9828f053e 0xe4405b461d865e 0x103c248861c816f 0xeca29dc2ad0a76) (w 0x14ec1e483f30c16 0x26ac32188b9016e 0xcc43ab880d12e6 0x1d341aa809f0c1a)))) (q (q (q (w 0x1d6411883f70e9e 0x1d343a7835512ea 0x1d443ac823107ee 0xd6a118c75b0e2e) (w 0xfcc37e83c90a92 0xf449783e30e9e 0x127a198c09f0462 0xc9c2e582eb0cde)) (q (w 0x1d6c42882bb082e 0x8c427c809f0ace 0x13740d1874d0ea6 0x1fc43a9845109aa) (w 0xb7c16a84810eaa 0xf243ad840d065e 0xf8c3a783f30dfa 0x27c118803d125e))) (q (q (w 0x1d5c4b988b9105a 0x174c0ab41a38662 0x194412d8257019a 0x105c2aa8437071a) (w 0x1d4c42884510576 0x13e43ad846f0fe2 0x1fbc47c88590462 0xd6c240c757108a)) (q (w 0xb5c171874d0dbe 0x1bf41e481a30722 0x24bc1f1874f07e6 0xcc404f8231007a) (w 0xcc610982468347 0x113c3a982bd0bf9 0x209c511891b090a 0xd3c1ab82e90946)))))) (q (q (q (q (q (w 0x25e41d983b50eaa 0xf241f986fd01ea 0x161416487170ea2 0xd141fb874f0e9a) (w 0x149c23a435b807a 0xd3c15d849105de 0x2dc4ed84ef0eaa 0xe4416b82e314e2)) (q (w 0x223c332835b081e 0x64442c88f90fde 0x13e42b3875b108a 0xfdc3a7874d0b0a) (w 0x8c401e83450346 0x151c01e435b813e 0x3fc0368126893f 0x1d5423a849512a2))) (q (q (w 0xaf424085271236 0xd3c1ab83870576 0xb8c05b89db0dbe 0x1c5c3a8839105ae) (w 0x13e404f85670eb6 0x1614118803d0592 0x21641fb874f0e9a 0x64433288450fde)) (q (w 0xd6c3ab880d10ee 0x3d434940b78346 0x103c1e483f30dfa 0x20b443b849f016e) (w 0x6444b9880d111e 0xb2404f87170ea2 0x1d3c3a68231007a 0x27e21881a307ee)))) (q (q (q (w 0x158205bc8970651 0x184443f41a38a36 0xbc0b0423194ce 0xe3a1adc447088a) (w 0xac2218c35901a6 0x7fc3a4448188ce 0x994432874704fe 0x111416b89cc8a4f)) (q (w 0x151e1bd89068a77 0x241a2a4c46113ae 0x13ba2e9c2ad08ce 0x119448345fd894a) (w 0x183653983be8c17 0x38e04480e30249 0x187629b82630ac1 0x55e0ab85950ba1))) (q (q (w 0x17461d5866102d9 0x113c23384d50ead 0x18ee4e587528c5b 0x192e15682df120d) (w 0x19663a783f71395 0xc9c15682e90c19 0x1d3453a82bb0082 0x2034310866187ee)) (q (w 0x101c19786590ea6 0x277232cc74f07ee 0x3b426a867d100a 0x241c35f83c5089e) (w 0x10415783430626 0x27c203832f0c96 0x1d7432c87550926 0x1d3c1fb81070eae))))) (q (q (q (q (w 0x196619c8718820f 0x1b403880050c2d 0xaec218832b14ce 0x1d5c05486590e9a) (w 0x241c2e9840d089e 0xfdc38b874b0c96 0x18842d186750eba 0x1d4c3ac880d1356)) (q (w 0xf7c1f080410c16 0x11bc04f874f020e 0x1964249862c8863 0x241c2e9840d0eae) (w 0x1d741fb87550c96 0xf8402085a30cea 0x27c3a7810707be 0x198431d41078862))) (q (q (w 0x101c197880d0c42 0x1d3c1fb810707c6 0xabc189860c8863 0x41c1f184070c5b) (w 0x140231dc74f07ee 0xc0a325c8451186 0x10c431d8041055a 0x1d3c1fb810707c6)) (q (w 0x3b41a688fe820f 0xfdc06581210716 0x26ac43b86df0722 0x1d343a78903101a) (w 0x14f2083c09f020e 0x14dc45044318466 0x13cc40081a50c77 0x263c2438313062a)))) (q (q (q (w 0x198625184bd090a 0x189c1e48a21081d 0x107c40688770c86 0x12941a0890708c2) (w 0x12f42e98041055e 0x41c3ac8355013e 0xab415780408c4f 0xe3c04e80168ccf)) (q (w 0x193c32883ab056a 0x8ec1788156802f 0xc9c04e8169003a 0x105415d838f086e) (w 0x15b42808505002e 0x1bf44b784dd09aa 0x1d441e483cb07a6 0x2a41aa87170e96))) (q (q (w 0x135432c840e802f 0x19d4248831d0636 0x149c2b141578b46 0x104428085070a36) (w 0xd541d882e9090a 0x182c02081570986 0x23e446180170c86 0x203431089ab108a)) (q (w 0x241c22785a30cea 0x1d7431387570cce 0x1d64083846f013e 0xdf41ca86de82af) (w 0x5a63a58751066a 0x140b4811b0655 0xe3c21b809b003a 0x55c3a982bb0712))))))) (q (q (w 0x5c1d983b1008a 0x190c47c88c30152 0x211433a86211356 0x1d5c22785a3101a) (w 0x1c5c3a58627120e 0x1d74333809f08de 0x1d34083875906aa 0x69c2088486802f)) (q (w 0x160428d863b0a02 0x130c02088470952 0x12ac208898e803b 0x157c28d863b0a02) (w 0x230c00e82ab08ca 0x27c1d384c3108a 0x41c3ac8355002e 0x3b))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,12081004679),(7,12081004683),(8,12081004691),(9,657604719695413264),(11,76171255918317984795328558),(14,599234011929395047754617249838),(16,130868802688602808906743815),(30,133604085973038),(36,126033247002113479417102347),(74,1139506369343635483),(75,1094501166711423022),(79,136351119835182),(83,127242468005662085500534803),(91,157785287901198),(113,708183912710852071506625830926),(117,84629271881429188815798289),(131,1089966775925948462),(132,8670969634721742938251),(140,57491443542417847953801364110403911686),(142,1771099121151069306894),(151,80273610948643),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(160,14905419600110310195234),(161,99515601338502),(163,194621209362531),(172,10847144912192706764806),(176,100067236438150),(177,126456052433063),(178,12322906983029065572432),(179,126456052375686),(182,7302553858654636807934968194465862),(194,1292583126337929242),(195,10994736881380184383498),(197,8781442908839042203787),(200,3408000),(203,338961285294703048514827667893209276227788),(204,837765199746654346),(205,8929278090550621724846),(206,1053944578930204810),(209,136904768422005),(249,1080965077316927632),(257,9298244509318174605513),(258,11289668611578937106450),(259,157783878418458),(267,576529479364337756),(268,837769598330101906),(269,1089973376620331187),(270,1089973376486105234),(273,70374582861849),(280,55497419007053436558229601451265015874),(284,1292601818639646749),(323,576529479565672540),(340,14794739153262386675778),(348,777500098112332844917403041851),(353,12027736550504451858438),(379,12175328519691929477130),(385,73148646162831639393763532),(388,183624683593798),(408,1094477526137757862),(429,8781695141208057626798),(430,2312442308819152052944432278290450),(431,12470512453668838203410),(446,15052993570294320398402),(468,4722780864068645773341),(469,14942313105852063088706),(493,247616118703174372530829410332),(499,139103053766856),(522,194620672491619),(523,194621209395299),(524,1067481768574460076),(526,15705358563),(527,16242229475),(528,16242262243),(534,911162558709718156508953706535),(536,138554908754132),(541,549711876332686405693550026798),(559,13282196226605859799080),(569,188571210792974),(575,9597616150),(576,1121528814004502732),(590,20771479616325677961960456857401491490),(591,100954271996789344669720622),(592,13429788193594314162220),(614,38690238436154151035953181),(644,4722848424660730306640),(665,2580608),(669,1071984270166999257),(675,76171514217785310546993368),(676,76171514204273961841959128),(705,3539072),(711,1837539574789636208),(712,14351864145614343323654),(713,1053944579265749130),(714,14942159955973048975366),(715,127242025229758921382625287),(716,15089887040847405711394),(717,3449143),(718,31435871654542306642804758),(719,2548015),(720,3547451),(721,3383424),(722,128451098641342737766514699),(723,14315123789751604543522),(724,14499591230488700059682),(725,14647165183078376472610),(727,3481873),(728,3514641),(729,3547409),(730,14499591248083033849922),(731,3449113),(732,3416349),(733,1540279456911474713),(737,1288079527045947421),(738,16175128798),(739,1801510777770672240),(740,1819525176280154224),(741,3187043),(742,3187015),(743,1139547611231617208),(744,487304290122605574901487301315249060757570),(745,9298280542513911234761),(747,9335151511563212071116),(748,1661854653933240334),(751,216198623187353614),(753,11179303431549678649392),(754,282280554095039643588122443794),(757,138554572283928),(760,3547447),(762,70372703944730),(766,8892402629447505281229),(767,80273610948675),(768,14647165200672710262850),(769,2028448957264014187361744988487686),(770,3318091),(771,3318099),(772,80273610948709),(774,8929224051753676865738),(775,1035908187906162790),(776,3187019),(778,1089951383434608754),(780,38689795678274731679236166),(781,76473708765689470978261197),(782,1139547610493149365),(783,2744448),(784,3514703),(789,1080944184179867760),(790,8929224051753676841165),(791,3121280),(793,2842959),(795,950360688727310483),(798,1121529914053157077),(801,3514715),(804,702641815480746012),(805,576524531696156754),(806,1116972981198831736),(809,3383655),(810,3039591),(811,837771247731761298),(816,626472924403062543464963358766),(818,3416427),(819,117109666349102),(820,172629432950834),(822,576510785921196057),(825,1053922586415644778),(827,3088753),(828,4722929494952654798896),(829,1139543212916678865),(831,3039535),(832,35063092006408789468790858),(836,95669055627310),(839,3121529),(840,13909421554458692288560),(843,856757882665895117662961877062),(844,4722776358269995270214),(846,66498889855932910140768284),(847,123623216985055448723996682),(849,9298276039463033012434),(850,10884029409635961733186),(851,3039579),(852,16040878255),(853,122060086575264),(854,576527279736946744),(855,783712105660112942),(856,1414180314733232157),(857,1099011914909565140),(858,98968060395666),(862,1540287703315832914),(878,80273610948632),(893,1558304301049856026),(910,819735405792378934),(912,837749804301860922),(913,1558304301049856059),(915,12081004630),(917,981864992377716826),(922,576511335945814042),(924,576519582350270546),(926,8892402621749313249456),(928,1139547610761887957),(930,138550546104444),(1008,196819561537603),(1009,196819561537571),(1010,119311240405195),(1011,1360113478899417105),(1012,127005875380399),(1013,2941231),(1014,157236270161942),(1015,3449209),(1016,1094503917638443206),(1017,13872496542763753201752),(1018,1035947773545725979),(1019,576527280542253112),(1020,139104597409992),(1021,3481959),(1023,4722911482203815600216),(1025,576522881690370096),(1026,3547423),(1027,29058351118),(1028,70374851567630),(1029,11142297321521979711530),(1030,3506304),(1031,2351232),(1032,2482463),(1033,119852807938071),(1034,101167351095319),(1035,157236270161934),(1036,11142315338119512449038),(1037,1135043461982617785),(1038,1711436585998581813),(1039,13577348635934796931113),(1040,71939794188715908004135051),(1041,20334198798),(1042,16645005533),(1044,120960977207450),(1045,80273610948694),(1046,3481935),(1047,576517382991380494),(1048,1085489570484134048),(1049,2744623),(1050,2842939),(1051,3416379),(1052,2580767),(1053,264950604278852041718247383122),(1054,1134987379708313724),(1055,9297996783847455588508),(1056,134156727763125),(1057,2028448957264014187371642338213922),(1058,3440768),(1059,16980353224),(1060,8781690611216795689130),(1061,139102919065754),(1062,3481903),(1063,1914056233065955342),(1065,199018786103370),(1066,1544765462205054998),(1067,1292563883072208918),(1068,3449175),(1069,2810143),(1070,396364600662245398),(1071,3383639),(1073,1292563883072307222),(1074,1121498023719174190),(1075,10588949044705714552854),(1076,1400667868462891030),(1077,576487143736918030),(1078,3547439),(1079,1544761063621574670),(1080,2810191),(1081,8191345281055680061587),(1082,3416445),(1083,3514655),(1084,8929260079443331440723),(1085,1135006074023149614),(1086,3800425643781877055505),(1087,14315123807345938333762),(1089,9187573042176412975271),(1090,8781713157803979792559),(1091,2176963526167573512214),(1092,1139547611231699122),(1093,1094504467595583658),(1094,13097485548602093813766),(1095,3416411),(1096,52591667764021332007043101),(1097,1544785255830536218),(1098,1139547611231748312),(1099,2744607),(1100,157785287868430),(1101,1121524407836917846),(1102,40686628061198),(1103,43985162911758),(1104,98967724851246),(1105,396364600662212622),(1106,6419863292904126726158),(1107,2941263),(1108,8892402627796627202221),(1109,126455515504774),(1110,9150670558927857172656),(1111,1035930179346415643),(1112,133605831188693),(1113,8590147598),(1114,8590114830),(1115,1085498366644265136),(1116,3481969),(1117,130857655943341),(1118,1135039063399211180),(1119,1414189110826229786),(1120,136351858475181),(1121,3449203),(1122,8634076146023963771018),(1123,1135009373095297180),(1124,124524082331787358871683128),(1125,1400645325454360590),(1126,3122240455364105195389349438561857214248787978),(1127,2028404384168011861222355525255174),(1128,2170465435547780508135207559380998),(1129,3416435),(1130,3481963),(1131,2580783),(1132,9150422825756194070571),(1133,11142297321521912561678),(1134,14020102025499160502364),(1135,19193315345),(1136,13208332681418425950255),(1137,1071985919097937963),(1138,1071985919098216587),(1139,113643749955255696299327544),(1140,9335137999664885547178),(1141,130853629173902),(1142,1414193508872806426),(1144,238048227246122),(1145,65591900464948588764602508),(1146,14020102025498623565916),(1147,111225898334040836727767088),(1148,3449191),(1149,121510733447368),(1150,1058467972921311437),(1151,999919527894032538),(1152,133605831123122),(1153,16711885004),(1154,8929300621744508846250),(1155,9298280542513307254996),(1156,14832853192),(1157,113643749955257344492765209),(1158,8191340772507713495179),(1159,1914089222441615402),(1161,12148146336),(1162,1080963428049485968),(1163,98417969029258),(1164,16616688732438838669006218255830958086),(1165,247615514018863101733507317766),(1167,16174973137),(1168,10737885233),(1169,122060287877280),(1170,136354341691552),(1171,136905573728361),(1172,1076481271449346208),(1173,1094477526070542490),(1174,12349448352),(1175,122060556279968),(1176,139104060383445),(1177,20106703344301110340738612848971055138),(1178,1139547611231781084),(1179,238048227246106),(1180,14564253830),(1181,1094477526070509718),(1182,7708172398800220013494626989596701),(1183,819750799357165583),(1184,98416760938634),(1185,157236001456153),(1186,1094498968359362743),(1187,2842911),(1188,21139505166),(1189,282281160218219458583758716934),(1190,122060556312721),(1191,4722929499351238246456),(1192,2028466291749516060052333485178886),(1193,1085497268139327649),(1194,70377133736028),(1195,157783878352922),(1196,391845605993062425),(1197,8634076146574324023500),(1198,252231819058135054),(1199,1414180314733232170),(1201,576529479901274204),(1202,13356005721448725102666),(1203,9187564047074940551344),(1204,62127373238289),(1205,414381198463688726),(1208,43985431379985),(1209,3473536),(1211,1085498366040080489),(1212,1558304301117038621),(1213,1121523865061040289),(1214,157234122432534),(1215,7674746351356409421964),(1216,8590319642),(1217,35063091961364546388115530),(1218,136903694680181),(1219,1099011914909311159),(1220,122607224176686),(1221,396364601467518990),(1222,1071985919098437707),(1223,8781713157805590659276),(1224,8781695141208057774279),(1225,1950108670390321181),(1226,8590147606),(1227,122060556402769),(1228,70377133736044),(1229,9187577559523492823249),(1230,828762948696686726),(1231,70374851567638),(1232,576509136654090295),(1233,576517383058546710),(1234,4722830402015614918681),(1235,8781717661405217898669),(1236,16175161566),(1237,3514711),(1239,6420169567918512365614),(1240,157236001693722),(1241,576491542320398358),(1242,4722911466257004249113),(1243,623994324130726197704858894538),(1244,576522881959002192),(1246,1035929081647349934),(1247,13208413754460270772294),(1248,1878064824006230098),(1250,23286988814),(1251,1121529913046130869),(1252,981896882577539271),(1253,15772475614),(1254,1071984270166999240),(1255,8781713157805590683866),(1256,1909574626355855430),(1257,74962256325246109491986630),(1258,172629432950826),(1259,1121530463808970968),(1260,122060287901841),(1262,19193348113),(1263,43985162944529),(1264,1949915),(1265,16175161563),(1266,136905573990561),(1267,2312442310028077872559061452996626),(1269,76171219038350535755956428),(1270,70372704010266),(1271,157236001447953),(1272,70374113493006),(1273,70374582853649),(1275,819750795531894807),(1276,9187564047075276284112),(1277,8590114833),(1278,222108463186019),(1279,6420192067223676305454),(1280,136905573990583),(1281,594281947437473454887581335598),(1282,70374582853646),(1283,188567989174286),(1284,2028456387322249135360833805762570),(1285,1558314197728321565),(1288,122059549286545),(1289,76470978206140122545127470),(1290,32438411804686),(1291,12507189738243388162054),(1292,4722911482202137485337),(1293,134156727500883),(1295,1288079527045734425),(1298,1540347076943732758),(1299,1878051077896093722),(1300,846818090371742449085144326166),(1301,67103500542363044443512857),(1302,8006670624701570310190),(1303,8590147601),(1304,2028466291749552949036331521163270),(1305,247615514129584100224161562642),(1306,1558314196654506013),(1307,1666466567536140370),(1308,13318999627365622546498),(1309,544983389170769934),(1310,576510785586020378),(1311,1085489567664750638),(1312,6420011921040094904337),(1313,34760602292582301121052759),(1314,9335169527061367455961),(1315,122060555944017),(1316,157234122432529),(1317,1288125161744588846),(1320,9187564034978836054176),(1321,1085489570752659616),(1322,14020102025498824941675),(1323,931042135440921994812029796393),(1324,1085498367650955409),(1325,76171477315286115515269330),(1326,12619077197077225750535),(1327,8966189606292300816586),(1328,1094504467595583690),(1329,8892402629447102718157),(1330,132503500488849),(1331,100957481266341228285886534),(1332,183632065593358),(1333,1071983720075436198),(1334,2028448957264014187361744988528646),(1335,73451025254746528289628378),(1336,1139543212648243401),(1338,133056679338189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2484265,get4 s2484265 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2484265 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc2b1826313ed 0x3dc17483b68083 0x69c37e8749091a 0x22842558293050a) (w 0x190c1c783550082 0x107c15d880d1356 0x41c1aa801d0ea6 0x1d3400b809f0eb2)) (q (w 0xf241e9869c802f 0x1ce427d856e803b 0x19d434d84d5003a 0xbbc3ac85a31406) (w 0x1d543ab8493020e 0x241c2278461002e 0x763ae8667013e 0x241a020c2bb0e99))) (q (q (w 0x23e40208433089e 0x743a98413108a 0x27c00b87550eb2 0x2541db401d8cce) (w 0x1d54177875906aa 0x1d3400e8107002e 0x24e200bc80d0c86 0xd5435e401d805a)) (q (w 0x2a648f85fc8137 0x41c3ac8a2d002d 0x41e1b28518802f 0x145208dc0c90241) (w 0x22820abc52d041a 0x5a625e84ef094e 0xaec21984110d65 0xa4e42288f90e9a)))) (q (q (q (w 0x1d4c2278667074e 0x27c00b803d08ca 0x12340c78748866b 0x104452588650eaa) (w 0x10cc248849305d2 0x188447c84d5064e 0x2034422867510ee 0x10343a682bb0b46)) (q (w 0x1d7419a874f07ee 0x11943a982df089e 0x5c01e83a30ac6 0xfdc4ec4365813e) (w 0xce435f83350e9e 0xf416f83a306ca 0x255219ac09f002e 0x1d7419a83658a36))) (q (q (w 0xcd41b2855e866b 0x27c00b803d0746 0xa7427b43358eba 0x168c34d856f0922) (w 0x5a44f585851062 0x157c2b2851b0a5a 0xcd43ab891f08ce 0xf41d182ab0cce)) (q (w 0x5a63ae809f002e 0x4ac207861f093d 0xf2404f83a30e9a 0x5c01e83d30dfa) (w 0xcd60b4875d0e9e 0xcd43a683f70875 0xf41d181690792 0x1aba0b4c09f002e))))) (q (q (q (q (w 0x101c1f1874f07e6 0xe8c294855f05be 0x5a404f8017007a 0x199c1fb8292866b) (w 0x157c2328753089e 0xf41d181690a52 0x5e19a809f002e 0x10ca04fc1a90331)) (q (w 0x14e42b141698826 0xcd616f855e8527 0xd961f387410561 0xf9e09180f10d3d) (w 0x10ee147828b1141 0xac224fc0d90249 0x13ee2518a711262 0x862293c0d90fd9))) (q (q (w 0x6c427945398456 0x251c093456d83de 0x111417189d28adf 0x182e4d586848bfb) (w 0x228230dc2af0c35 0x51c23d46278962 0x19661aa838a8c77 0x262a333c3550711)) (q (w 0x2322337c0cb06aa 0xd5444846858b46 0x1a4e41a82708d17 0x183234ec0cb0249) (w 0x91a357c90307c2 0x14dc2b1471983ea 0x228429b85608e5b 0x1d52398c1ef10ca)))) (q (q (q (w 0x240c252874d1486 0x1d6c2c587570722 0x4623a0c4910b12 0x16f415f82b7111e) (w 0xf4c07a89dd13be 0x1c5c3a8812b0dfa 0xade07a89688233 0x4ac09686fd0d7e)) (q (w 0x102c1d18846857f 0x1043a94717881a 0x1d46033866e8e97 0x16023fec0c912b9) (w 0x247c29a83eb09ce 0x19ae310866a9003 0x200629a88010abd 0x15ac4c14827923e))) (q (q (w 0xd5452184130ad2 0xe8c01e874d0eb2 0xbbc2c4875b0722 0x20d64e28a0a8ad7) (w 0x1afc37e806701ea 0x15ac206812d0256 0x12fc25e87530eaa 0x15ae00b858b0eae)) (q (w 0x1d4609687510d7d 0x1d62428c9c10c61 0xf43a686df0ea2 0x15ac3ae87170746) (w 0x1044ff47518722 0x150c4c148618816 0xbbc20983551076 0x13dc0f788a09077)))))) (q (q (q (q (q (w 0x1d6435985310af2 0x211c171874d1076 0xbbc43083c907d6 0x12f43a98755083a) (w 0x1d6c2c68757097e 0x161c2b5875d0ea2 0x277a298c74f002e 0xce407a87530082)) (q (w 0x4b43aa86bf0986 0x1bf420682bf05de 0x1d74298840707e6 0x1063a785870ad6) (w 0x157c2bc873109ed 0x211c020875708ce 0x15ac3ae8531080e 0x25e2020c74f0b0e))) (q (q (w 0x19c398c0f5138a 0x4b425e86bf0eaa 0x1043ad858d0eae 0x101c1e483f30dfa) (w 0x15ac3ae8531081a 0x1062c380170e9e 0x1d641bd81190811 0xe8435f803d0abe)) (q (w 0xd14271875306d6 0x1d6c25f891f0692 0x5c2c585890eae 0x16841384119865e) (w 0x26c246863902ea 0x1d642618753083e 0x1d5417789688137 0x1d2437e80f70136)))) (q (q (q (w 0x1d3435f82830522 0x240c18d83130686 0xf43ab858d0eb6 0x5c1c882dd0cf6) (w 0xcd204dc1190eba 0x1d2a19ac03d0a52 0x3d44ef87550986 0x4b437e82ef0d7e)) (q (w 0xcbc204812b057e 0x1d7404d88270eae 0x161c020874f0232 0xb7c2be855e857f) (w 0x4643ae82bf108e 0x1d3c2c380410136 0xd2450987548137 0x1d6c2c68757097a))) (q (q (w 0xcbc08c875d0136 0x1d3c00b85870082 0x4ac34586fc8083 0x13bc2ab85808137) (w 0x7fc49b4119895e 0x118422242bf8d0e 0xacc15d8753097e 0x1afc03380cb114a)) (q (w 0x1d3453a86df0842 0x240c01e83e1129a 0x16243ab875b0746 0x1d72298c3910b16) (w 0x104298843b8876 0x21d42bb4531802e 0x32424881250b7a 0x99414e874709ee))))) (q (q (q (q (w 0x19c2af85650a36 0x119c09686bf0dbe 0x162c2c487570eb6 0xf7c1f0875d0562) (w 0x101c20683c907c6 0x15ae2988041002e 0x32c2bbc2bb113d 0x19c3a68a3f0cf7)) (q (w 0x1d5c1a486bf0dbe 0xcbc00b875d0b16 0x18b41a546878ad6 0xf8c204812d05be) (w 0xa642b24335866a 0xf8c204856b066a 0xcd629880410d0e 0xd1429a899b06c9))) (q (q (w 0x1a1c19a891f0682 0xcd62b585310082 0x17041df882d14d1 0xcbc520869d069a) (w 0x1d741f180670dbe 0xd2435f80410b12 0x1d6c2b5858d0eae 0x1063a68017066a)) (q (w 0x162c3ae80951285 0xa7c0f78688812b 0x14ec3a943358aba 0x13bc05487410842) (w 0xff451a86fd066a 0x18c444783a11206 0x18e440280950eae 0xf43ac83550716)))) (q (q (q (w 0x1b7c06583910746 0x1042c283ff0e9a 0x4643ae4335802e 0x201404a8757066a) (w 0x32c1aa838b0c72 0x240c01e86df0eb2 0xff41fc83910746 0x10400b85850e9a)) (q (w 0x1d6c2c4843a812b 0x262400b8095066b 0x162c21d40958082 0x19c33d4365802e) (w 0xd2435f86df0877 0x11843a9840f065e 0x4ac4d7809a8a63 0x119c04b87590a62))) (q (q (w 0xd943ab809508c2 0x1041fb874f0e9a 0x7bc0d884f08137 0x16142b288650a63) (w 0x158c1bd84308ad7 0x18b42b688648c5b 0x119c04d809707f6 0x16143ae856b08c2)) (q (w 0xd943ab80950082 0x26ac32186968137 0x104c219865b0c42 0x19841aa875505de) (w 0x25c20f82bb0eb2 0x113c23084670ea6 0x26c1fb874f0e9a 0x25e02083650eae))))))) (q (q (q (q (q (q (w 0x14dc48f862709dd 0x26c04b855f0a6a 0x1042c283650eae 0x5e00b8335012a) (w 0x1062b083790a79 0x127204ac4170865 0xeca04bc5250a46 0x106c4e9409b81ee)) (q (w 0xac0578138866b 0x1dc41cd86e086cb 0x189e20d848e8ad7 0x196e22d845d0939) (w 0x1792330c2ef0ec9 0x3fc2ca467b8142 0xfb4158468781f6 0xc3c250468987e2))) (q (q (w 0x1a2e115827a8943 0x1a5e008800f0e39 0x1a5a34ec1eb0395 0xdc428846978016) (w 0x32c37046df86f2 0x1d0620d86de8dfb 0x1d1e33383551125 0x7423a4c37711f5)) (q (w 0xefa2c9c1cf0b26 0x228a3a5c3c50166 0x2a4481474f8196 0xc5c18040a98742) (w 0x1a5a3a8c48f090e 0x25fa3a9c28d0512 0x26da3aac09305ce 0xac23adca5f0836)))) (q (q (q (w 0x14b4289475d85c6 0x9f434b420d841a 0x3d4091482784fe 0x21860a481c09077) (w 0x14022a3c5470abd 0x21b443046558caa 0x79e0f388ac90cb 0x17622f1c5e30381)) (q (w 0x4f22ecc8f702fe 0x8b410c4881815a 0x161a448c5190a22 0x56c12548938982) (w 0x4ec09c81d0914b 0x23be0b0844c9193 0x9b247dc8d704e1 0x27c24248d791ae))) (q (q (w 0x167c121409f891e 0x1b0a2cfc15111b6 0x7fc28248db83ba 0x247646985049223) (w 0x8f2498c86d0379 0x108c467423d83fe 0x235c0e14937854e 0x9c014844c91af)) (q (w 0x9b40a487188053 0x1c6643685a1037a 0x111a347c68f0ae1 0xcbc4bb493988c2) (w 0x25860fb826c92ab 0x25b602b8059119d 0x13ba4b7c0b90225 0x1d742b0497588ce))))) (q (q (q (q (w 0x9d410c475d8cae 0x160418a822b091a 0x9d424643158952 0xf121ddc5810776) (w 0x161a4bbc48f0b0a 0x25da23ec47d077a 0x11f413a857f04ee 0x1acc2b086570776)) (q (w 0x2d418a82b105c6 0x1b7c29485130a22 0x8a414286b484eb 0x2d413a85630cae) (w 0x9d629485130a22 0x9de2438317091d 0x1aca142c33913bd 0xeee2c3831587ee))) (q (q (w 0xf1223ec2bb0655 0xce426e497787c2 0x262603a88b49307 0x3641c5498b8192) (w 0x26be1718468935b 0x25de1fb82f912ed 0x4f424684ad0015 0xbe44bb810904f2)) (q (w 0xe8c1fb89030e92 0x26bc2b086570452 0x1acc2888513016a 0x3cc38741098dbe) (w 0xc544e542798f02 0x1ad2084c1090dbe 0x1d74247820d031e 0x12f43598a63077a)))) (q (q (q (w 0x2d436f81091352 0x121a084c5130a22 0x2572106c4bd094e 0x6c4243431581b2) (w 0x1ad413f8656877b 0x144405a85630452 0xcb2084c1090a26 0x160a114c7c50576)) (q (w 0x2c30a465791e2 0x78c005475d801e 0x25760f186b491e3 0x25de0e581a70339) (w 0x1c86007800b0e41 0x7340e484c702cd 0x18ce3198328936f 0x2c09d81390395))) (q (q (w 0x4439049bb801e 0x26ee00889ba8e43 0x270628989011035 0x12e24e1c4c10395) (w 0x271627884f50636 0x11324ecca6b058d 0x106c22349db8836 0x13361aa84cc93d3)) (q (w 0x79a4fac2b30899 0x27de25881e78982 0x13140c684ab090d 0x280e25388ac93ff) (w 0x13d2506c6a90a25 0x131c2c34a0f923e 0x166432881469427 0x28861778326943b)))))) (q (q (q (q (q (w 0x112a511c2ef0651 0x14743e74a2d8986 0x1b5c28e86d2947f 0x290e28e87b09483) (w 0x292e25e84bf0839 0x2542526c4130ed1 0x286a527c2f105d6 0x9f44dd4a1b8a36)) (q (w 0xab41fa4a5f84fe 0x298e49783f58556 0x1022538c3f5081d 0xac2539c3c90722) (w 0x73a1a1c343068e 0x83253ac0250056 0x26bc2b14a77831a 0x159253dc56114f3))) (q (q (w 0x14f41bc82ad08d2 0x6b40e54a7d94f6 0x135a53fc5850352 0x247c1014a8188a2) (w 0x12fc2784203855a 0xbbc4f84a8388c2 0x2a161fb895a93e3 0x11aa029c0530215)) (q (w 0x42e27984f7097e 0x283a543c91f080d 0xed2544ca870b0a 0x5d44244a8b85de) (w 0x229e4538432951b 0x26e232ac6550865 0x11da4dcc58b0926 0xb5c3f84a8f82fe)))) (q (q (q (w 0x241b342d785c6 0x20cc0e04a91858e 0x2a5612582189527 0x118e25284630561) (w 0x1cd254bc265048d 0xe6c371473581ee 0xb7c2364a998f0a 0x1b741cd864c9537)) (q (w 0x2a7e1328564953b 0xd2a550c4c50b0d 0x1f4a551c2ad055e 0x71c2c34aa585de) (w 0x2a9e0078138838f 0x872026c04d0395 0x2b61258247015a 0x20820e3c1c7048d))) (q (q (w 0x1340e74821832a 0x19643058506809b 0x10bc0e0460b86aa 0x2aae0f786969553) (w 0x1d8a556c0f30dfd 0x6b420c46fd8dfa 0x221626288848833 0x23da4fcc4bf13f1)) (q (w 0x4435a48f78b16 0x23762c488dc8d6b 0x24da47ac58b11e9 0x13144104937826e) (w 0xd76152835c9043 0x1ffa054c4bd0151 0x16244a747ff8b1a 0x295e2c68a56929f))))) (q (q (q (q (w 0x196a24ec4270939 0x109c04b465b884a 0x24ce2128932812f 0x1f2357c3a10d5d) (w 0x37a03dc07b000e 0x23f203ec0dd0012 0x130c3ad40dd87ee 0x1d6e25e8a0281bf)) (q (w 0xcd247ec4c314dd 0xfdc35743358986 0x17662c585d88d5f 0x14fe480853f0a25) (w 0x26463f8841b1321 0x59a501c4130869 0x672220c02f0882 0x29be0e5804d0352))) (q (q (w 0x12e2557c9031401 0xaec21b44b98556 0x2ace18983009563 0x22ae10e80091155) (w 0x79a55ac2bb0f95 0x13040d881a71092 0x96012824a83cf 0x161a25cc4b908d5)) (q (w 0x56c53d484987fe 0x111c535846c956f 0x1f2c22887de888f 0xdcc1a584069573) (w 0x66255dc2ad055e 0x156243848500aa 0x158255ec4430a25 0x8b41244abf8466)))) (q (q (q (w 0x82c1234ac18ac2 0x71e10581c69587 0x2b1624382770975 0x2b1e3e384510fb5) (w 0x2b263e184510fa1 0x3c464c0111191 0x183a565c1e311e2 0x78c478800f0022)) (q (w 0x3c008864c91e3 0x27642264acd8016 0x15cc04b857493b3 0x1e8c28e87a6959f) (w 0x2b4e177847a95a3 0x2da56ac3f71425 0xe256bc11f05de 0xfdc1e242e785ce))) (q (q (w 0x2b6610989c0878b 0x260a56dc3550a01 0xcf424e4add88a2 0x20f428e875c95bf) (w 0x2c00780110c9a 0x3c008813e907b 0x82435a4ae18016 0x2b96008813895c7)) (q (w 0x1b4a573c3750a79 0x14743ea4ae98672 0x12543014aeb8fb2 0x1c4c1e987b2892b) (w 0x2bbe28e877095db 0x32c32c4af18ede 0x2bd62b5876295e7 0x1257bc2330ac5)))))))) (q (q (q (q (q (q (q (w 0x45257cc0f101de 0xdf257dc04500ae 0x22e447b4afd872a 0x2416482848a95ff) (w 0x2c060158ae30491 0x92581c39b0cb1 0xb742b24025804e 0x12e44e242dd85be)) (q (w 0x27160ad82468973 0x258a582c39b0ffd 0x286c2b949638b12 0x168c321869b0766) (w 0x10454f4a1b901a 0x196c1cb854e8083 0x8fa583c589093a 0x99c5704b0983fe))) (q (q (w 0x4436e4b0b8ac2 0x19ca36ec00b001e 0x2c36008800f0016 0x4ea587c0671011) (w 0x14fa588c0110016 0x1c1a589c26515c2 0x48c40b8b1581e6 0x2c66230835a962f)) (q (w 0x19fe281867f0379 0x70c21c832508f5 0x17e442687fb11aa 0x104c0a8817f04da) (w 0x12f4450860f161a 0x2c6e0ff84c1097e 0x10d4281844f0345 0x104c0a887fb1186)))) (q (q (q (w 0x9b430785f90bee 0x8d40da817f1632 0x1a7445041a383fe 0x2c6c4748b0d0346) (w 0x1d7409d82830e42 0x4e457086b51112 0xa3c008800f0016 0x91c34b413b8516)) (q (w 0x4400581390276 0xa2c147800f0d6a 0x5fc079870c8277 0x16f441b826d04de) (w 0x14a42b041a3962e 0x23a651c845e8d3b 0x2c5251cc4130f55 0x100c2c04b158202))) (q (q (w 0x14d448f4b198abe 0x1fe258cc4f71632 0xa5c58c855908ce 0xa742074b198276) (w 0x14d42bc891f1512 0x2c6425789030abe 0xa642074a898276 0x119c27388471637)) (q (w 0x2c6425789031512 0xbbc4b5413b8276 0x2a2625f835a92d7 0x13044dd4b1988c2) (w 0x36406486e6963b 0x16760a8859c963f 0x2c863af817f0ed5 0x1c013819d0399))))) (q (q (q (q (w 0x2c9607a87009647 0x2c9e37180cb0eed 0x1daa37ecb1f0df9 0x3c0094b299446) (w 0x44005860e9657 0x443ae4b2d801e 0x2cbe0a885de8ebb 0x1b0c3be80c900ca)) (q (w 0x20cc1944b318dc6 0xe6c3374833837e 0x2cd60fa89bc9667 0x1f22498c9310b05) (w 0x25ca59bc77102a2 0x1d41964b398b16 0x90259ec2bb1677 0x3cc08d4b3f81b2))) (q (q (w 0x5ac11381409683 0x1d42ef416b8852 0x2d1603a81249687 0x2442035c06b0b29) (w 0xbbc3e1491186aa 0x2d1e19583290576 0x862547c493151d 0x84c28a4b49801a)) (q (w 0x1a4e34983b49697 0x48a53fc15b14fd 0x149450e4b4d80ca 0x640ac4b4f8a3a) (w 0x1e7200cc1bd037e 0x2b8c123415988a2 0x2d4e04b84d496a3 0x16425aac02913b1)))) (q (q (q (w 0x11842b040fd81fa 0x40437e899496af 0x2d6e06088b496b3 0x1c12231c46309e5) (w 0xd242794b5d81e6 0x2d861b883a496bf 0x103420483ed0685 0x2d9637e812096c7)) (q (w 0xd9a5b3c51b14a9 0x90a5b4c5191202 0x1bf41204b6b8292 0x1fb25b7c14916db) (w 0x17ec43b8b718dfa 0xd341778a3c96e7 0x1e8428c879f0b16 0x161c26086a9098a))) (q (q (w 0xa343934a3d8202 0x7ac5b781ca96eb 0x5d45ac858b0f42 0x16fc41b859b04e2) (w 0x4043b18b710b7a 0x2dbe3cc8a3d0b0a 0x28343d08b670f3d 0x20a2506c4c1098a)) (q (w 0x1c145b3c3e50256 0x161a5b8c0ed01e6 0x28360c88875141a 0x28342c588930f41) (w 0x1ddc5b78a0d87ee 0x8cc0d8872696df 0xffc20089e509e6 0x1e943d081eb053e)))))) (q (q (q (q (q (w 0x16145ac85890b16 0x1ddc5068799147a 0x9ba506cb6f049e 0x21dc5b24a3d96e6) (w 0x28f25acc26f0bf6 0x1d8c0ff87990202 0x7fc5b88b58947b 0x1ddc3d18763147a)) (q (w 0x2d661448b74947b 0x49a506ca0d1479 0x2d961388a3d9072 0x2dbe0808b710f31) (w 0x14b45b8c2670ac5 0x35606a859096e7 0x1bf45b782070241 0x81e50681f50eee))) (q (q (w 0x59a506c94712f1 0xfdc2034b75804e 0x2de61fb83c296ef 0x10225bdc467141d) (w 0x28ba5beca530742 0x20dc4764b7f81e6 0xa2c14787269703 0x81e10387a71707)) (q (w 0x226c31e84bf141d 0x117a5c2c79d0f42 0x117e21a8439059a 0x13cc45b831d0561) (w 0x1d563aa84f6970f 0x8ee0e1823b024d 0x159207cc0f901f9 0x2dbc2fa40fd8152)))) (q (q (q (w 0x1e9c3d285890eee 0x22ce2c488b29713 0x6ec48c825516d9 0x1e244f688b300de) (w 0x2dbc3b187250f36 0x160c2f8817702fa 0x34406a42558b12 0x1e9412a8b8881a3)) (q (w 0x1ddc10387a70e9a 0x74c0a88b8481ab 0x1d412ac1bf0386 0x20dc42681910b16) (w 0x21b411d48b38bf2 0x8ee406858310ee 0x2db643b86fd024d 0x162c12a8b898bc2))) (q (q (w 0x9cc03a87630476 0x8ee5b787631166 0x203212ac3e11205 0x105c22f48b396da) (w 0x2e142cc86510cc6 0x1e6c0e081d303b2 0x2e162a084f90e4a 0x5f40a7814b1231)) (q (w 0x3440934b8b82ee 0x76432e85a7100a 0x1c943cd8789170a 0x244c39340d18382) (w 0x4b41a484f3094e 0x7040e980d10d8e 0x162c3d084bd1716 0x1e6c3c481f71166))))) (q (q (q (q (w 0x5f45b787630e4a 0x3460bf879f02ee 0x2dbc1378b6d0bf5 0x22cc5c480d09167) (w 0x1e9c06a823b16de 0x1d4103874d0eee 0x22ca068c2070e9a 0x1d8c03a87a303fe)) (q (w 0x81c3bb80d10e9a 0x3560bf865681a3 0x81e0e089210481 0x20c211dc8c1118d) (w 0x240c20646579206 0x10341f889028e9b 0x106c13a43f18816 0x1ae037806a84eb))) (q (q (w 0x13ca037c0b50431 0x230625188b3897a 0x49a1bbc377170d 0x2e0c0684127901e) (w 0x2db6423840881a3 0x112651684210891 0x27625b7c811037d 0x6b42454b858836)) (q (w 0x12cc24041a5834a 0x9b2240c4f309ea 0x29d44404b8782fe 0x56c4528247009a) (w 0x29ec1168a7c9103 0x205640a826e94eb 0x1a72283c4130a0d 0x29e22e7c5cf135e)))) (q (q (q (w 0x200a30ec61d0a6e 0x199423d469d88a2 0x91a4d7c4130322 0x205a53cc22b045e) (w 0xdc0444a7d80ea 0x2e264818408806f 0xfc25c6c347108d 0x20621f6c3ed123e)) (q (w 0x26f247dc17f11f6 0x2e3e132846103d6 0x2e46388851d0e29 0x204609288110385) (w 0x2e4e15082a5071d 0x6e45cac1cf002d 0x6e60e9805d0292 0x23825cbc41b0e19))) (q (q (w 0x23ac00b48e18576 0x143428781089733 0x6c40d58a828a1b 0x2e7613f8ae29737) (w 0x20ec1aa891d0b79 0x2e860f281cc973f 0x2d120c7c18f0419 0x3c588420d8196)) (q (w 0x2e8e57c837c9623 0x121a5d2c0650da9 0x2e9e2c28ae11622 0x3c5d4c139048d) (w 0x3d43d74bab8016 0x21941254bad8e1e 0x2ebe402883a90cb 0x2a4c23e4bb18b06))))))) (q (q (q (q (q (q (w 0x3044324a9382a2 0x27b2432c8b50b06 0x10942a74bb383ea 0x3643b24bb58852) (w 0x3ec3014bb78f32 0x2eee57189bc9773 0x2cae00580111655 0x1d7a5dec22d0d69)) (q (w 0x1ad45d54bbf8202 0x4f609e8ba89757 0x22725d4c8d90fa1 0x13725e0c2a10546) (w 0x232c1214bc38cb6 0x1804312833e9197 0x18960a489d8867f 0x1d425aac58516a9))) (q (q (w 0x52449847518b0a 0x2f1e2968562978b 0x19225e4c1511561 0x1926007800b0022) (w 0x1df25e5c2bb0e15 0x443154bcd8576 0x210a5e7c00f0016 0x2f463d487290f16)) (q (w 0x1cdc3dd87911085 0x121c0d3805497a7 0x1bc2894bd58b0a 0x14b42b0406f8a22) (w 0x2f66155833497af 0x257a4fac14913e9 0xbd41db495f82fe 0x54450142f581fe)))) (q (q (q (w 0x2f6e07981229407 0xada5d7cbaf0c89 0x445b442b785de 0xa2c5704bdd8d6a) (w 0xa2c5664bdf851e 0x1ad45b44be1851e 0x8ac119851297c7 0x2f9e07988be97cb)) (q (w 0x1f325f4c7850e26 0x2eaa5f5c78102fe 0x5fc46b4bab8022 0x236e46d878091af) (w 0x1d7a5f6cb810b79 0x2c443a84aad955a 0x3cc35c4bef95c2 0x2d743bb4bf18d86))) (q (q (w 0x2fce03288b496bb 0x2b845f14bf58d8e 0x2c3954be38022 0x2652395c011001e) (w 0x4043c24bf781e6 0x1d44324bf98f66 0x20142d980e290cb 0x16ce131872c81c7)) (q (w 0x1cb631381a914c1 0x492530c20d0ded 0x5245614bfb80ca 0x2fee0658bfa9587) (w 0x48c4a180650d6d 0x2d365a686c697fb 0x1c52530ca610f4d 0x2ffe37b87a7143e))))) (q (q (q (q (w 0x2b2600c94f0eb9 0x2b442b94c0394f2 0x2a2a2b9c7a70f4a 0x36a602c123128e) (w 0x26f4123824902be 0xa34144875c980f 0x265442c8a289813 0xf245154a29908a)) (q (w 0x1c341468b0c9457 0xa34144872a9817 0x222635a8888981b 0x303e25e84a300a9) (w 0x30462e2828f083e 0x304e12384430a31 0x305613086b51625 0x305e3c381010f69))) (q (q (w 0x2a9e1468289154d 0x1072589c2611625 0x24ec1328ad90886 0x2b32221c2130492) (w 0x1f4249dc7451802 0x2b040204ad997d2 0x253c3ea4ac184ca 0x1fcc3854be98fb2)) (q (w 0x5fc3e94c019722 0x9fc5dd4c198f0e 0x10fc0204bbb84ca 0x306e132858704fa) (w 0x2b925f4cbe90fad 0x2d32572c00f0016 0x3d43bc4c1d96ba 0x136a610c701183f)))) (q (q (q (w 0x118454f4bc39786 0x14ce2998ad89847 0x26f2612c4911209 0x22ac0564c278456) (w 0x124c51f48ab937a 0x1f0c28e8a54947f 0x30a63e287cb0f8e 0x30ae4be87ed0e0d)) (q (w 0x9f4609800f06c9 0x84c124858704fe 0x208c0df43318662 0x208e47a87ae86cb) (w 0x22c04882e10071 0x1934342862a8117 0x24f43d942e18c1e 0x1e143ef87130fb6))) (q (q (w 0x5ae098816a8c1f 0x1cb2313c4c30c4d 0x130c4c8462b8986 0x1cb626388808c9b) (w 0x2aea440c58d1501 0x4dc5a7499186e2 0x2aee1568b7a9503 0x24625a7c1351715)) (q (w 0x9940204919826a 0x2dee2c48bc28083 0x2a02297c52f0bad 0x162c33c45d78852) (w 0x2a0660d8b508cf3 0xa843c986670f11 0x1e84575890a96a3 0x2c42575c6f10fae)))))) (q (q (q (q (q (w 0x196c2b84b8b8352 0x1fbc43a83d50a9e 0x21140c8896304b2 0x2b7a5e1c51d129e) (w 0x1374292852304b6 0x135e2a7855509ae 0x3042f3806b0249 0x7d41108249040a)) (q (w 0x8d4325850306b2 0x21144618583100a 0x281437b406b849e 0x816520851d00ca) (w 0x179e3788bfb0da1 0x1b64502c0651409 0x28143774adf8d72 0x29545304c138d9e))) (q (q (w 0x201410285e71826 0x29862d185830d36 0x306e3668a050dd9 0x20142f387ff1396) (w 0x29865308583040a 0x30b63698a050de5 0x25b40424a6194c2 0x31c061825904b6)) (q (w 0x2fd44a785ad01c2 0x1e8403281dd0b46 0x1e2438287a30d8e 0x1b9c3d387250f36) (w 0x28143d245ad94c2 0x16b4502c6d50dea 0x7d413d8a988b5b 0x14140ba80ed01e6)))) (q (q (q (w 0x230c1c181bf17fa 0x211445a884d100a 0x1940ee89730b06 0x1bdc37886b70a3a) (w 0xe0e1cd86d90de6 0x31c19d8ba31699 0x160c5fa80e3100a 0xe741cf806503ba)) (q (w 0x1e2438286c70f42 0xe0c37387250f36 0x1aa071ca050b5a 0x192c28182a5026a) (w 0x306a035c8451186 0x26a460984130b8a 0x2b7c5fe80f300d6 0x160c10288050fee))) (q (q (w 0x258a035cc2d01c6 0x21dc1f3837d07ae 0x1b941cb8393101a 0x1adc03286db0dd6) (w 0x133437442058736 0x1bcc10286f68707 0x1ae035839b0db2 0x2d340ea80f1119d)) (q (w 0x16c443b896d010a 0x96c06380c301c2 0x253c45a880d04b2 0x1943c4879b0e4a) (w 0xf5c2b940858d8e 0xe7c5a68af906fa 0x31c43b869b073a 0x22d440685a3010a))))) (q (q (q (q (w 0x1c143d186c700ca 0x1e9c392879b0f12 0x2814035c06b0dce 0x26f2042c12b025a) (w 0x209451440c39626 0xd3436486c31696 0x21dc092838b00ca 0x922063c80d1356)) (q (w 0x30459382130532 0x1b541cd86b681c3 0x38409280c700ca 0x21dc5fe80f501e6) (w 0x4ac096880d15be 0x9fc06140c7810a 0x30e2c384c30426 0x110a070c39b0ded))) (q (q (w 0x30460e85870186 0x6d440688b510ee 0x21406386c700ca 0x216141812d0256) (w 0x3cc5938bf30d85 0x30745fe8adf0187 0x214063c80d10ee 0x2ff2042c12b025a)) (q (w 0x203456f88770186 0x84c19889bc8187 0x32c4be420584ca 0xcc61e4899684b7) (w 0x30c04281b51775 0x2a021f3c12d0256 0xf9c042826504fe 0xf9e096812b0186)))) (q (q (q (w 0x30460e8b9d0491 0x19440688b510ee 0x21413283e70d8e 0x31c141812d0256) (w 0x11f21f3c12d0256 0x4ac0634443905a 0x2141f38205025a 0x7743674085836a)) (q (w 0x1a42063c17f17d6 0xe92102c555065e 0xd2c1f3c40d0d56 0x29cc4a744cd924a) (w 0xc04482450592c6 0x16c654c87768b5b 0xe6c54c83830db1 0xf4c4b143838a3a))) (q (q (w 0x1e943cc8b590e0a 0x3dc38a46918f4e 0x1de41e987009453 0x22e43c78b7a94c3) (w 0xea2539cb390cf2 0x1ecc576878506aa 0x1c9c1cd87f68753 0x2a0636e883d159a)) (q (w 0x1f7a54eca9d05c1 0x247a1d4c7130752 0xb8c1f34adf87be 0x2ae25a5c40d09ee) (w 0x1bca5a6c6ad129e 0x2ffc3da4ba39286 0x2fd60658b0297e7 0x1bcc3d18a1f0e21))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c50f864897fb 0xa0413e872b0dba 0x2ffe406887704fe 0x7ca609c0651075) (w 0x93c5404c1b836a 0xa241468c1b1503 0x246a071c08501c6 0x27400f82cd0df2)) (q (w 0x199c1e989ed076e 0x7e08083550cb2 0x1e2c394845b0939 0xe941b5801f0f5e) (w 0x29842b881730812 0x14745da854f0792 0x87c1c1850512c6 0x1a3414a8a6317e6))) (q (q (w 0x211442c85a30d36 0x203443b8191111e 0x30345fa86dc803f 0x211442c801f0512) (w 0x2fcc1278504803f 0x7c0f6828d053e 0x2b3200fc80d10ee 0xea404ec289051a)) (q (w 0x2ff200fc691003e 0x38c00f87b11812 0x2ffc042880d10ee 0x1b741cd8726803f) (w 0xe6c51540e39276 0x1b743a2872712c6 0x2b32166c27f04fa 0xb341c1c27f04fa)))) (q (q (q (w 0x9f43ae42cd803e 0xb3616683a984fe 0x199e20587e50c19 0x43422d85ff07b5) (w 0x2f3c005800f0022 0x1b6c32d43db852a 0x1bc2348c20d0dca 0x1e82348c691041a)) (q (w 0x1a44392878916f6 0x153c1b583db043e 0x24bc1978391074a 0x109c188840b0812) (w 0x14744b185710792 0x168c34d868d0cea 0x6ac0e9880d10ee 0xa244be87148623))) (q (q (w 0x1bdc3c387450196 0x21dc0d583110f4e 0x96c38a4311901a 0xe963d386f70f0e) (w 0x93c5408505051a 0xe9c1888913053e 0xb344068877003e 0xa24566401f810a)) (q (w 0x25f404e87128623 0x1e9437a87850196 0xb344068877003e 0x2766048710803f) (w 0x1e8c3c180cb12fa 0x203443b801f0de6 0x38c566401f859a 0x1aa071c24f04c2))))) (q (q (q (q (w 0xa0413e8acd03e2 0x7c13f80e3053e 0x15458640e3810a 0x139427580751032) (w 0x74c0da83e50816 0x1d72166cae10e42 0x32c1668c0d1606 0x1ac5ac82890dba)) (q (w 0x7c0f881ab010a 0x211442c81f1140a 0x7c0718973109a 0x1ac06187a4859b) (w 0xa340d88b4b0692 0xb34489829f1502 0x7e00f808501c6 0x3c0088139152d))) (q (q (w 0x6ac13e86b50016 0x2c0088aa680d7 0x232061c295015a 0xd0c4a6831f00fe) (w 0xb9c603800d155e 0x9942b183a10ac2 0x8cc53c89bd02be 0x6d40f980c30456)) (q (w 0x99414f806b0356 0x1582046c01f010a 0x9941158233171e 0x10423088aa8187) (w 0xa7c035808d0186 0x2140da801f04ca 0x10615d87aa803f 0x136a046c38d0cb2)))) (q (q (q (w 0x38e248857f148e 0x7ce4068877162d 0xf8c166ca450811 0x26c1e482cc85cf) (w 0x38c173872b06aa 0x168c0c88675111e 0x1c843ae8bcf0c92 0xa3c14881d31706)) (q (w 0x7c145829f0506 0x4cc30140e3810a 0x3342fa83d1008e 0x2d4404d83b7018a) (w 0xe6c1aa8b0301ee 0x644447884510b2 0x444e582e08137 0xb9c25b800b001e))) (q (q (w 0x116c28f809b0e56 0xe6c35687f7084a 0x1b743908649124a 0x2f845c1875d179e) (w 0x93c141828f0522 0x21400f828b01c6 0x3dc425872a8137 0x2c340bf85f501da)) (q (w 0xa4460887210c92 0x6d404d828f0506 0x26e042801f0516 0xa3c056cae50159) (w 0xa2c04d82650506 0xa9c352401f803e 0x2a3c23c8019060e 0x66249817f11ee)))))) (q (q (q (q (q (w 0x210a04dcc15003d 0x148c22e845b0676 0x242c26b86790a4a 0x1e0454c86c30efe) (w 0x1e1c3bd87750e3e 0x19d43bb86e30f0a 0x62071c5a30d1a 0x1174228845b0a46)) (q (w 0x1ab43fb8bb51572 0x19942d1868d0cea 0x664b9884d0322 0x103437b832f0cf1) (w 0x6600c83910736 0x1f24249842d151d 0x5fc49880190fbe 0x64433285a30cea))) (q (q (w 0x1f0c1cd86848033 0x6600c87d10dde 0x1e7c166c4931101 0x643d387a50f3a) (w 0x287200cc5a30cea 0x2a3c40f881d0846 0x19436b42e18926 0x168c34d867505c2)) (q (w 0x206421581910cca 0x24c40988973109a 0x213440c8ba502fe 0xcec1d542e792e6) (w 0x117422d814116f6 0x242c35685250a46 0x1e3c37787b90736 0x1f4c3cf86cf0e66)))) (q (q (q (w 0x8d400c82e70fa2 0xb9e2d1868d0cea 0x38c17385e70f41 0x2dea071c80d10ee) (w 0x1e34366872f0672 0x1fdc22885250a46 0xb9e2d186750d5a 0xc7e35b8add0dd9)) (q (w 0xb9e35682e71571 0xe6c3638add0f39 0x168c33a831f05ce 0xc7e19c847c85cf) (w 0x1e9436a87c9174a 0xb9e4b9882d05ce 0x1f321edc3390bb1 0x161a216c78101aa))) (q (q (w 0x8cc53c89bd157a 0x2e4c3c444b78416 0x24bc1e48ace89cb 0xa5c43244eb8592) (w 0x9fc589450583a6 0x2c9c4c4451f8426 0x214282829f0a3e 0x4d4170454f803e)) (q (w 0x13ac4bf42e181aa 0x1ab4539845d065e 0x242c1cd85250a46 0x1e7c399878f0dde) (w 0x1a6c346867505c2 0x10ac0c886650b46 0x256438a40198032 0xb863d38c190dee))))) (q (q (q (q (w 0x8d407180190a65 0x6bc0cf824f09f2 0x153c04d828d05c2 0x141414f801f0a3e) (w 0x9e41384019810a 0x26c146801917d6 0x147c2a78191106e 0x7c0428505053e)) (q (w 0x28421185e48033 0x5fc1388a8f103a 0x15d2071c49301aa 0x196c1d582e187ae) (w 0x148c356814108b6 0x1bbc485839b0a4a 0x1ccc3c787b91816 0x1a6c34680e30f3e))) (q (q (w 0x64433288370b46 0x2b34146853281c7 0x89433d45338a3e 0x1bdc48580d504e2) (w 0x1f043d387d31832 0x76c0eb853301c6 0x93c48984f9046a 0x64441b85a30d1a)) (q (w 0x7c042829f0a3e 0x1ab40b885e481c7 0x67c1cd85250142 0x2f3c378890b04e2) (w 0x1e843dd8beb085a 0x6407187d70fb2 0x168c0c8868d106e 0x244c27c82350a9e)))) (q (q (q (w 0x141414f851f049e 0x103200cc01f010a 0x104419786a30dbe 0xe244df84dd069a) (w 0x1a5442f86531172 0x114415d85550d1a 0x1ddc3c28a990efa 0x1cbc04b890a81c7)) (q (w 0x114422d86ed0f1a 0x5c626d84dd08ba 0x89620688f312fd 0xcbc26e817102b1) (w 0x168c45c868d044a 0xe6c10241599672 0x1e9c37b8ab9044a 0x7ec48d415982b2))) (q (q (w 0x1cc118849d0d62 0xc9c24d845508a6 0xdac41b84dd08fa 0x64445c882d09b6) (w 0x2ce415d832f0686 0x1f7c38987c9044a 0x1e543d2873f0f7e 0x6bc07182e702b2)) (q (w 0x147c127809b051a 0x11bc0428505053e 0x1ce00f80191396 0x1b1435d84eb0999) (w 0x5041eb83aa8137 0x1c2c40e857501c7 0x116c267878d0e5e 0x12720acc42508a2))))))) (q (q (q (q (q (q (w 0xe6c29286e50db6 0x15542a884d5072e 0xcbc1a1836b02b2 0x305414681af044a) (w 0x2ce445c829f049e 0x5662d1869b0d1a 0x1544197839f16a5 0x13ac22883e70aaa)) (q (w 0x1b9c39287890f3a 0x1a3434d809b02b2 0x93c59c85a31172 0xe6c356409b853e) (w 0x26c3d386f71572 0xcaa04dc29f049e 0x894197815980ea 0x2ce40d782bb105a))) (q (q (w 0x1f7c56687c90daa 0x76c0eb809b0f4a 0x1414489807303ba 0x7c00c89cb010a) (w 0xd7c178873480e7 0x33430383d70b22 0x5042d38bd3018a 0x1494291838d0712)) (q (w 0x1fdc42c845908ae 0xaec422870f0d5a 0x1f140cf828d0736 0x1eec3c08bcf0de2) (w 0x1f643d087910e6e 0x644e580730fae 0x244c14f824f0a3e 0x7c27c80850a0a)))) (q (q (q (w 0x1b7c45884088033 0x12dc5864073883a 0x6d42c1871902fe 0xa7c0d581d3003e) (w 0x153c00c89a9010a 0x3540fa8b128137 0x247a062c261161a 0x3140d88b4b00e6)) (q (w 0x64042801f1352 0x1ce04d82970a9e 0x3c008813913b1 0x1bba04dcae10016) (w 0x1ca062c79f0736 0x2a7200cc0190b8a 0x1c9c005800f0022 0x2094414872a80e7))) (q (q (w 0x17d428980ed01ee 0x192406a817f03ea 0xa445ef8721161a 0x2141458283051e) (w 0x102a066c01f0032 0x24a424640d587c6 0x2404289857b104a 0xa3c5ef8b110d6a)) (q (w 0xa2c00f8587019a 0x1fca00cc0850032 0x1fca00fc8810cee 0x3d450340858d1e) (w 0x124c28e801e819b 0x56c2638446803f 0x1e841cd86f082e3 0x76e16688f083af))))) (q (q (q (q (w 0x8163568b4d158d 0x8c63ce839b0dd9 0x1e043be839b003d 0x1b8c3bb87870f06) (w 0x96c37b401f8efe 0x22043ff849315a2 0xb3451f87d2859b 0x300461488810ffe)) (q (w 0x38607087a6859b 0x31411888810926 0x9e44a142cd859a 0xb34173c7a10de2) (w 0x19d4346869b10ee 0x7e00f85a3101a 0x1c4c166c0cb17ed 0x1e9437a878507af))) (q (q (w 0x217c15d838c87cf 0xe6c28e87f30d1a 0x1e0c3c0877d164e 0x1e1437187770f0e) (w 0x290433a8982885b 0x111e22887ff0b46 0x111c4578a2f0d99 0x9e4065887c888f)) (q (w 0x1f143d086d10de2 0x237437b4447888e 0xe6c2b944538de6 0x101c1e4845388a6) (w 0x19d434d84dd065e 0x75c1c884510b46 0x1bd20ebc4470462 0x2b121ebc7a507ae)))) (q (q (q (w 0x111e262827f0326 0x1a843f787f31659 0x1b74249839b0ae2 0x1c9c41e8745179e) (w 0x115613e827f161a 0x124c54c851d0109 0x1e1c3c187810efa 0x972042c77f0eee)) (q (w 0x77c2d485f304b6 0x5bc5688a41044e 0x8143ff8bb51802 0x203443b85a30d1a) (w 0x211447c84510fc6 0x104c1c289be83bf 0xe6c36c86f312fa 0x2b4452a87a6844f))) (q (q (w 0x1a6c0ef80c5044e 0x21dc42288f90b46 0x96c3874227901a 0x30a411387a10de2) (w 0x168c406869b10ee 0x7e22a801f010a 0x32c1c18bf70f09 0x7c3d287130dea)) (q (w 0x9fc22388a0803f 0x2f0c376408584fa 0x1cbc3c687cb0f8e 0x168c3468c0103be) (w 0x1adc5bf86d883bf 0xe7c24e42278736 0x15440f08259073a 0x1e9c36386e70ae2)))))) (q (q (q (q (q (w 0x89c3f187e115a2 0x23e40ef823108a2 0x168c422868d0d36 0x9e411141df885a) (w 0x75c0ef87a10de2 0x7c042842d07ae 0x1cb400b401f883e 0x4ac096801f010b)) (q (w 0x6411a82990536 0x77e25c88ac83af 0x78600c8893002d 0xf4c5c841d783ae) (w 0x15c452185750ae2 0x2ad4033874e8447 0xe6c3d386d70dee 0xe0a113c7a70dee))) (q (q (w 0x121a12ec44708aa 0x6400b4385898a 0x97620f825d073b 0x9741cfca13002d) (w 0x7a400f425d8032 0x6400b87e9046a 0x2b3441e8b04803f 0x2d6447886dd179e)) (q (w 0x1fa40f1801f0512 0x2fa200fc019002e 0x18bc2294205840a 0x8141c884090792) (w 0x974540828d07ce 0x7c14f824f1226 0x6400b8a1303ae 0x97648989ba803f)))) (q (q (q (w 0xf5e00b81eb0982 0xf5c0f781e7002d 0x7e00c81d7003e 0x5c354827d0a7d) (w 0x19220ebc5870426 0x1c8439386dd059a 0xcc447a41c7838e 0x384166c3911372)) (q (w 0x3863428451018a 0x1df4376825b0e15 0x96c38943318f3a 0xf9e3d286f50f0a) (w 0x26e219ec33d0755 0x204092442d8102 0x1b0c59389b909ae 0x135a229c6e30efe))) (q (q (w 0x22d435c870d085a 0x1a3433a80cb04b6 0x10b640688770b46 0x26e426b80810245) (w 0x10b43cf86c716ba 0x21dc2d1868d0cea 0x204440442d901a 0x3cc24989b90246)) (q (w 0x10b435b86d90dde 0x168c346867508a6 0x1f8c3f0880d10ee 0x20642288f908a2) (w 0x114404082cd0189 0xcc417383a507ce 0x1a6c43b812b025a 0x5c55085a3101a))))) (q (q (q (q (w 0x284c00f801903ae 0x1ca040c019002e 0x78c0e342cd851a 0x75c00b8081053e) (w 0x38a0e3c01f0032 0x25c0398575033e 0x148c397878d0e16 0x1a1422e845b0a4a)) (q (w 0x93c13085550aa6 0x1a6c3468bb5038e 0x2d8415c40978b46 0x2bb428d8409125e) (w 0x124c2ba85710792 0x8c2071c7850fa2 0x71c04b824f01c2 0x1a6c0408aa101c6))) (q (q (w 0x5c0c888370b46 0x25e00f801903ae 0x1f2c0e3824f01c1 0x1a6c55080970fbe) (w 0x25e00c80170b46 0x78c14481db1619 0xb32070c29f03a6 0x384071c261049e)) (q (w 0x168c33a8019002e 0xa7c0f1831081c3 0xa2443d41db81c6 0xe6c356824f053e) (w 0x3843d386f71572 0x5c550809703b6 0xb8204bc0810032 0x148c0cf8933092e)))) (q (q (q (w 0x242c03985550a4a 0x1c3c0e3824f04c2 0x1cdc2d1869b0d1a 0x1f343e287d90f22) (w 0xe6c00c80171542 0x25c3d087d70de2 0x78c1448bce80e7 0x25c03980e3053e)) (q (w 0x1ce0408019002e 0x56c263804d12ed 0x2a8403980818fd2 0x7c00c81d7002e) (w 0x3d456b401983c2 0x25f40798814803f 0x1ce2c185a1100a 0x1c3a04bc81512f9))) (q (q (w 0x9e404b40e18256 0x160c2d088050e1e 0xcec19e40978f02 0x71e03386d681c7) (w 0x4b413c89dd0da1 0x76e0ee83da83af 0xd9215cc0f304dd 0x1d447d42cd80ca)) (q (w 0x1940ed42e181e6 0x26f411588aa83b7 0x1e0c5f387ce8623 0x74c430433b8e22) (w 0xe961e988dc867b 0x1de43808c130d85 0x16f441b88be87b7 0x33458143e78202)))))))) (q (q (q (q (q (q (q (w 0x1a14127813c819b 0xa2c005800f0022 0xe6c36e413d851e 0x1c9c5668b2d027a) (w 0x64145828f179e 0x4f603386d48033 0x620ebc12b03ad 0xf9c53e401983c2)) (q (w 0x64509839c83c3 0x844104895c8033 0x8260ad82470e5a 0x41a108c0cb0de1) (w 0xd542834107842a 0xe3415d87c6842b 0x2d431b439d8cb2 0x10b64d487d087cf))) (q (q (w 0x1fe2229c3051199 0x3a22ac2ab0952 0x265a0c5cacb0316 0x77442744578722) (w 0x11760f78b1088b3 0xd86157836112b5 0x12763b588bf0ebd 0x279225bc4610a75)) (q (w 0x8ec14f44b98a52 0x133648483608477 0x133e2c685890fb1 0x1eb226aca290f69) (w 0x29bc27944d79046 0x13ae03a801689bb 0x14162c4858b0fad 0x5c0f589130315)))) (q (q (q (w 0x1b220c5c05d00ea 0x141e4cf88b500ce 0x147e4a381010765 0x3244fd45238fda) (w 0xbbc07b86928a4b 0x153e5d98a1a8a67 0x1d445f8839162d 0x14b44eb4551962a)) (q (w 0xc6618c873c8aa7 0x153a28fc51f14f9 0xd1c206454f81ee 0x15ce26787de8aab) (w 0x4822ecc2ef12c9 0x16343e645e590ae 0x16343d745e78fa2 0x32440846038f66))) (q (q (w 0x18be0f784f68c0f 0x1f122aac12d0aa9 0x1b5231bc7c90b1a 0x2d92329c58d0672) (w 0x2ebc51a465b8192 0x15ce28285728cef 0x1dc433dc0f50235 0xf6a347c6f50e26)) (q (w 0x1de43c387010472 0x1f345d6883487b7 0xa1a349c0670d23 0x1b0234ac4930b16) (w 0x2d12350c6cd02a2 0x1db437886a58192 0x1b7e03386c28d8b 0xec238ccae11111))))) (q (q (q (q (w 0x254238fc2ef0c66 0xcb4199805f00c6 0x17e15d82ef02ca 0x1792031c1191205) (w 0x14dc3ae411981ea 0x25d423381ad0abe 0x1d72392c3a31576 0xac429a8563045e)) (q (w 0x1d72257c4af0962 0x13cc2c081ab0466 0x2172257c847095e 0x18c25747358196) (w 0x3f2031c725108e 0x111427a8421053a 0x21f415987c708c2 0x4b436980670e9e))) (q (q (w 0x1ec207ec6f30196 0x1f1c51a854916ee 0xe443ee82bb0702 0x174c1638a2c895f) (w 0x165c3e3814908c2 0x105c00a803302da 0x132c5058a4f0f9e 0x1f7439d87bd0a82)) (q (w 0x32c1c788f900ce 0x11bc4f5472590b2 0x24241f082f708ce 0xd7c1fb83bf0006) (w 0x172c30887250f62 0xaa443f865f0c52 0xba41a683330b6a 0x12bc196838f0656)))) (q (q (q (w 0x1ef41c88399072a 0x4b436980670f26 0x216403186f30196 0x3d44f087b08007) (w 0x223c416800301fa 0x4942de85bf0b82 0x1b4c03386f30196 0x1bca001c7a3025a)) (q (w 0x29ba07ec3910e6a 0x13cc00b8149094e 0x7bc13f859d0bca 0x113c3ae876f0dfa) (w 0x151c127826704ca 0xaec07e840f0c5a 0x1f3a07ec0630f46 0x99c60285650152))) (q (q (w 0x14c4369875d00ce 0x3f43e3846114b2 0xfdc3d883d301ea 0xc03187dd0b0e) (w 0x73400b4003813a 0x247c1d0880080c7 0x99c149409d8006 0x107c24387ce81fb)) (q (w 0x69c1e980f5180a 0x1d743d88b9b0362 0xe842c380fd07ee 0xc6048711123e) (w 0x1b4c033809d0fba 0xcea001c0030692 0x5fc0e185db106e 0x9fc3b7878302a2)))))) (q (q (q (q (q (w 0x302414f875d04ca 0x1f1c25e87cf1226 0x13043ac8075097e 0x21dc4ee409d8006) (w 0x1e0c19d80f30bf6 0x7c436942938e22 0x12f4604809d0526 0xea400184c10eb2)) (q (w 0x4ac14986d2813b 0x12f41d4809d025a 0xe00184c10eb2 0x129420e84611615) (w 0x12c245409d8966 0xc409f82fd0642 0x83c0b1807b00fa 0x7bc01d86b50416))) (q (q (w 0x107416281f103d6 0x292c04e84f313f2 0x1454288891f1206 0x834376404b8746) (w 0x122c174832d0576 0x201441681bf02ea 0xe2c31c863510da 0x2cbc44d409d80ea)) (q (w 0x1d437e809d0ec6 0x132c0f58b8f007a 0x13cc0e983a30722 0x292c20e80a9094a) (w 0x2c2a04ec903123e 0x2744fc84610966 0xd34287891f1206 0x12fc25b409d8096)))) (q (q (q (w 0x4fe04e83ba8153 0x862149c8550715 0x8ac35a821984fe 0xea6402820c85fb) (w 0xcc21ddc4730711 0x1f0a239c8050576 0x52446b84878576 0xe2c0608b270496)) (q (w 0xeee1dd84730c72 0x1e7c5ae8949170d 0xc8417483bb0eee 0x4ac35a8075035e) (w 0x247c4818a5309be 0x261c10582650ac2 0x12f4260803d05fa 0x2d41fb80a9027e))) (q (q (w 0x27428986b303ea 0xe8c1c8804b069a 0x276598875e8097 0x155c2968ae10a75) (w 0x240c45484bf0096 0x12c2ab84bf123e 0x544437838c8153 0x1a438e813f819e)) (q (w 0x4e415d803d152e 0x1ad40f881eb0026 0x2cb436e8011001e 0x12cc0e987270016) (w 0x247c4818a0f09de 0x1d3a009c3a30722 0x12cc317413980ea 0x2cb415d81388417))))) (q (q (q (q (w 0x1c9c105852d0dba 0x130401e852d0416 0x2a4009891f1206 0x155c29683a30722) (w 0x247c20740138096 0x2aec233897a807b 0xa745e38ba68097 0xac425284f303de)) (q (w 0xf448f84070096 0x7bc240403d897a 0x1acc2968bdc8097 0x10742a98ae08153) (w 0x2a1c1fb804b0152 0xf6009803d123e 0x4c01e8585150d 0x157c2968be28027))) (q (q (w 0x2aec4ba8467035a 0x129c0d284f2807b 0x14ac58d85628097 0x30aa09cc0130742) (w 0xdfc1a683db016e 0x20840c580bf002e 0x122c1748301001a 0xa3403781a7083a)) (q (w 0x10045f186fd04fe 0xd2419782af07ee 0x18f407e8a010b0e 0x24d42af84ed09c6) (w 0xe8429581391336 0x5245ca40138026 0x11f421b805d00ea 0xaec197882d0ff6)))) (q (q (q (w 0x4e009800280df 0xf205fc85b071d 0x292c48f88471206 0xfac1f783e30d66) (w 0xc543b4403d8a52 0xa6441841398f3a 0x62e233856507ee 0x62c1fa828d17c5)) (q (w 0xf4233855f0a5a 0x229a01ec0030026 0x1d409c847d0576 0xcbc1fd8893002e) (w 0x93c0fa84a709e6 0x104420e80d1089e 0x28042af85630a2a 0x14ac31e83731162))) (q (q (w 0x2dcc5f1827f03de 0xc6415880130006 0x2dcc01e8be303de 0x4c48480030026) (w 0x1cc43804139807a 0x1eb20c5c7790efe 0xd34138851f02fe 0x7d42de8519106e)) (q (w 0x62c0d18b15162e 0x2a4146827f00ea 0x130445880171212 0xf409c84bd1496) (w 0xf600180130792 0x14b42ad892d17b9 0xc2c38a4b0d66 0xf41fc84050742))))))) (q (q (q (q (q (w 0xf41d187490026 0x174c48440038026 0xc27c813b04aa 0x101c15781968027) (w 0xf61fb84bd150e 0x2eec4de81f50775 0x4e600b86fd070e 0x65e24e88ed1799)) (q (w 0x9fc13e82bb1659 0x3b44a089bd032e 0x21641c5834d11fe 0x4942de85bf106e) (w 0xc4209cc0170272 0x4e445141979776 0x4e627c81970dfa 0x20ac068819b10e5))) (q (q (w 0x58c03e80310272 0x1d44a9855d032e 0x199c01d812b00f6 0xc5c17d8341129a) (w 0x1834162830305d2 0xf41c883a10746 0x12fc26080170026 0xfdc00184f9097a)) (q (w 0xc605b81248027 0x101a009c01313c1 0x5fc4ac403b9212 0xaec034813e807b) (w 0x26f411688aa80f7 0x1f61328c231402 0x2de3be89590e15 0x26ec25384211399)))) (q (q (q (w 0xc6c507890301fa 0x2aec2308a8309ea 0x69c52f8b228273 0x4e40b38027039a) (w 0x69c52f819c804f 0x9e013804d0396 0x1361a084e7131d 0x158a05bc0b70dd9)) (q (w 0x8cc4d4813f87fe 0x4ec14f812b052a 0xc27c80270326 0x59e13389ba82c7) (w 0x65e4e18b750399 0x13e409c816702c6 0x6340cb41638006 0x13e409c802702c6))) (q (q (w 0x107c02640278006 0x4e62798a8309e2 0x58e1778b470f3d 0x65e3d5847d0f31) (w 0xaec1aa80bf0249 0x1bf4596872b0e4e 0x148a0cdcbbb04fe 0xd540cec0cb07a6)) (q (w 0x1d1432486dd0e42 0xe4403e41a38e56 0x6961c783890dfa 0x4040d288070c71) (w 0x13e409d835507b6 0x129c24541a5836a 0x22743d6817505d2 0x1de42a880f312b2))))) (q (q (w 0x6960d287070dd2 0x1df438588790339 0x2ad415d86ed0f56 0x1d409d84f9034a) (w 0x3420cec13b0346 0x1d40cd819d1156 0x26720cdc4f9036a 0x9403c800d043a)) (w 0x26ec13f802711d6 0x4ac0cd801703d6 0x9627c8013025a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16712081522),(2,15089733908562725388294),(5,12081004679),(7,12081004683),(8,12081004691),(9,16712081627),(11,1425454),(12,136354341511296),(14,14564253847),(15,3948013103322346209294),(16,130868802688602808906743815),(18,616566986126437266474732363891),(19,9187564047071651954863),(20,1071983720074961031),(24,43985431347214),(27,82209907541635740163252238),(29,999919528296710344),(30,3947995077380172652569),(32,1035947767103152199),(36,126033247002113479417102347),(37,8892402629445894619309),(38,72846562340434514227708113),(41,914332989407846546),(42,71939794188743396533059756),(47,55497439296893703018447289698463531025),(49,1071953479747092526),(53,136901748514993),(55,128457149925582521682944087),(57,828762945340530717),(61,255042247670801051667463872529),(62,75264561580628611484278958),(64,1053969318881452207),(66,1040432681274703918),(69,6493974569610265067654),(70,103371644061172647422779414),(74,108211921663782136115421254),(75,72542412194436117655715952),(77,130857387327660),(78,69520097636370898410143791),(79,71939757254709658328088714),(83,127242468005662085500534803),(84,9187573047676253143212),(86,8929061902373466046636),(91,8486340029205837439018),(95,1292580927314640918),(97,1121528810648805553),(98,128650981490777),(99,594281947880267333963476230187),(102,299616249482075197641676996622),(104,12483739734),(106,1139532766213963936),(110,129207314825421),(111,76171292834334579537576138),(112,131952200777756),(113,122407908650548009959440401),(117,84629271881429188815798289),(124,14351864159359312551942),(126,136903694917813),(131,1094498968963309715),(132,9187577560622870315190),(133,9150670557826466250928),(140,3357559653233391280150),(141,157233853972505),(142,1771099121151069306894),(147,70370489188366),(151,80273610948643),(156,616567288468608691962296090800),(157,16980582641),(158,136349106503695),(159,1121530462600626337),(160,14905419600110310195234),(161,99515601338502),(163,194621209362531),(171,1121529911972421813),(172,183623811121199),(176,100067236438150),(177,100953940049925979601723406),(178,12322906983029065572432),(179,9187550507135309045932),(180,13208386729564038815814),(181,1819518574713471015),(182,7302553858654636807934968194465862),(184,9150666051479267631279),(194,1292583126337929242),(195,10994736881380184383498),(197,70730204065627242857185294),(199,1085496717980688557),(200,3408000),(203,12323460989005083574286),(204,837765199746654346),(220,130845172359183),(227,138548129792015),(235,1288161447306862704),(237,4612194984013112664081),(239,623996742093050394455605379244),(240,58829979476015),(243,9150670528687260426413),(249,981870489264152590),(257,1135039612953878729),(258,5111781311528574055189794104475704),(259,767614104159522502347782799374),(260,1040434330609311919),(262,157236001628185),(264,131948912238615),(266,111829881547431942942285874),(267,576529479364337756),(268,819754100241834130),(269,1089973376620331187),(273,7707939644315490162491626085097580),(274,8191291214217295831180),(275,1135033559599251577),(276,100954161410866409458188302),(280,126451958202457),(284,1292601818639646749),(285,76171477058551796005601436),(286,11437499272096421175334),(298,136904030511321),(301,1288077326143430681),(302,1071953480082882720),(314,9335174031210683621558),(315,1071985919098724522),(316,1080966175620202523),(322,62127104802833),(323,576529479565672540),(329,26599578134316626766872598),(340,14794739153262386675778),(347,508965587872096273),(348,172627285393437),(351,1670898687632924698),(353,12027736550504451858438),(358,216198623455821841),(363,1094503917571219657),(366,136903225057464),(368,481917598943272989),(371,1288161447306821744),(378,1558304301049856011),(379,12175328519691929477130),(385,73148646162831639393763532),(388,183624683593798),(399,12322934004626560786446),(408,1288155949748682854),(410,74962367014719950362837190),(413,94909606117824643493412911),(414,1360184405452513294),(415,277328795044833385046067396624),(417,14228791441),(429,8781695141208057626798),(430,282280555275775397087943393298),(431,12470512453668838203410),(432,8966171584196203208917),(434,216198623455821838),(443,8892402621749917253808),(446,15052993570294320398402),(449,16644530296),(450,1062978719843737770),(462,103372086837060417840930838),(463,15503966254),(466,14020088512500852285469),(468,238050106269721),(469,14942313105852063088706),(478,1071985919098462378),(482,120960977551514),(491,132502695182382),(499,116010826260627),(502,9187564038278176047261),(504,1121518366965891229),(506,1135028616763613340),(522,194620672491619),(523,194621209395299),(524,130307833077937),(526,15705358563),(527,16242229475),(528,16242262243),(534,1117025213638180970),(536,138554908754132),(541,463918595743883281),(544,128106460790951),(545,1914086472320417806),(547,9298240006267967332527),(548,1089998668676251814),(553,3122383375952297372136621685297776514333548554),(554,139104597401805),(555,122060555362385),(556,15680241395252085268494),(558,132503232192683),(559,891425031574052344718489354278),(561,596759038692839543301761269936),(574,1504258906229702670),(575,9597616150),(579,1053968763756142663),(586,153825742750172195952898288657786420150278),(590,94909310753744476157894682),(591,157236001693710),(592,13429788193594314203180),(604,1139547611231617185),(614,8966171584196136050888),(615,138554572284025),(618,9298140883638609731611),(619,114856808354507320143347802),(622,596759038655833440422230089894),(626,22951780374),(629,1425423),(637,1139543212648243404),(642,136355549028477),(643,981863892194385942),(644,4722848424660730306640),(646,9187573052623585460403),(657,414381199000559638),(658,70372435370001),(659,1288079527045980215),(663,9335147007963584700620),(664,132507124957357),(665,3948017612971300962333),(668,102266796662930),(671,9298276039463032750258),(676,76171514204273961841959128),(679,73446966471072129072193565),(681,9187573055923462799541),(682,122060287844497),(693,1116992769119412278),(694,132507124760749),(695,190767012429838),(697,138555110064257),(699,463918595743858702),(705,3539072),(711,1837539574789636208),(712,14351864145614343323654),(713,71939720181062681064751242),(714,14942159955973048975366),(715,127242025229758921382625287),(716,15089887040847405711394),(717,3449143),(719,31131869222130632009891854),(720,3547451),(721,3383424),(722,128451098641342737766514699),(723,14315123789751604543522),(724,14499591230488700059682),(725,14647165183078376472610),(726,73148720008353628869181578),(727,3481873),(728,136351924822074),(729,1139547609419407541),(730,14499591248083033849922),(731,3449113),(732,3416349),(733,1540279456911474713),(737,1288079527045947421),(738,16175128798),(739,1801510777770672240),(740,1819525176280154224),(741,3187043),(742,3187015),(743,9335174031211019157688),(744,487304290122605574901487301315249060757570),(747,37783396502000237560561704),(748,13356005721448725102683),(751,216198623187353614),(753,316946806048744545341571121166),(754,252231818252861462),(755,1117024664687747178),(757,138554572283928),(760,3547447),(762,70372703944730),(766,74962256325246109492125894),(767,80273610948675),(768,14647165200672710262850),(769,1117024663614005338),(770,3318091),(771,2029353540382831616014),(772,80273610948709),(773,34760233285634986286137366),(774,8929224051753676865738),(775,517286693199944774364586859855298941681784),(778,1089951383434608754),(780,38689795678274731679236166),(781,9335169527061703000269),(782,76473745650164369412513973),(783,2744448),(784,3514703),(786,1071983720074887207),(787,1094503917571096746),(789,1094503917571096749),(790,9298280542512569057464),(793,190770636734478),(795,1117024664419311718),(797,109420847483397314911485994),(801,3514715),(804,98967590502428),(805,576524531696156754),(806,1094503917638443208),(809,1116971881083052113),(810,35063091988392191936053318),(811,9187564038277035532448),(812,12618090910408166268950),(813,2176963521768721686542),(816,981884781506158646),(818,3416427),(819,73148203431966121219752096),(820,172629432950834),(821,2974031),(822,576510785921196057),(823,4243161012903637884942),(825,1053922586415644778),(827,562999986703540238),(828,563012083009585200),(829,1288079524898250777),(831,287236849347309189185243791398),(832,35063092006408789468790858),(834,4722911480553876947000),(835,14942272563556993163270),(836,14832697501),(837,102816485294234),(839,10552654602935479500891),(840,4868357726706999575875812679983118),(841,4868357726706999575875812679983121),(842,563013732679901276),(843,100067639132214),(844,4722776358269995270214),(846,4722911480553876881456),(847,123623216985055448723996682),(848,8486322008206566809616),(849,9298276039463033012434),(850,157233854144537),(851,3039579),(852,16040878255),(853,122060086575264),(854,576527279736946744),(855,1121529362820833482),(856,1414180314733232157),(857,1099011914909565140),(858,12081062060),(862,1540287703315832914),(866,1288161447038025775),(878,12081004568),(879,102264245534735),(893,1558304301049856026),(894,1490967),(907,1139547609822265504),(908,1139547611231322284),(911,3948017612972844777486),(912,102266662387770),(913,1558304301049856059),(915,12081004630),(917,119858848432218),(918,1040432681274704047),(922,396364600662245401),(924,576519582350270546),(928,1094503917571219669),(930,138550546104444),(931,34760011924706101771681818),(933,999920078253801619),(934,1121518366966251680),(935,396364600662237198),(936,8670987650769452613770),(937,12215099446),(938,72846488431829688939323532),(941,9150670557278186635437),(942,133052987965554),(1010,119311240405195),(1011,1360113478899417105),(1012,127005875380399),(1013,2941231),(1014,157236270161942),(1015,3449209),(1016,1094503917638443206),(1018,1035947773545725979),(1019,576527280542253112),(1021,3481959),(1022,252231819058159630),(1025,576522881690370096),(1026,3547423),(1028,70374851567630),(1029,11142297321521979711530),(1030,3506304),(1031,2351232),(1032,211692274780913678),(1033,119852807938071),(1035,157236270161934),(1037,1135043461982617785),(1039,13577348635934796931113),(1042,16645005533),(1043,12550848566),(1046,3481935),(1047,576517382991380494),(1048,1085489570484134048),(1049,2951812344557387202574),(1051,3416379),(1052,2580767),(1053,157236269916174),(1055,9297996783847455588508),(1056,134156727763125),(1058,3440768),(1059,16980353224),(1060,15973687457),(1061,139102919065754),(1062,3481903),(1064,1544798451580813394),(1065,199018786103370),(1068,3449175),(1070,396364600662245398),(1073,1292563883072307222),(1075,10588949044705714552854),(1076,1400667868462891030),(1077,576487143736918030),(1078,3547439),(1080,2810191),(1082,3416445),(1083,3514655),(1084,8929260079443331440723),(1086,3800425643781877055505),(1087,14315123807345938333762),(1089,9187573042176412975271),(1090,1062978718233223343),(1091,2176963526167573512214),(1093,1094504467595583658),(1094,13097485548602093813766),(1095,3416411),(1096,8966135548799832473746),(1097,16175055023),(1098,1139547611231748312),(1099,2744607),(1100,157785287868430),(1102,40686628061198),(1103,43985162911758),(1106,1040432681274695830),(1110,9150670558927857172656),(1111,1035930179346415643),(1112,133605831188693),(1113,1085497268340654256),(1114,8590114830),(1115,1085498366644265136),(1116,3481969),(1117,130857655943341),(1118,1135039063399211180),(1119,1414189110826229786),(1120,1139543212648169648),(1121,3449203),(1122,8634076146023963771018),(1123,1135009373095297180),(1124,71937727883161473654014086),(1125,16624574905800796888285198),(1126,3122240455364105195389349438561857214248787978),(1127,2028404384168011861222355525255174),(1128,2170465435547780508135207559380998),(1129,3416435),(1130,3481963),(1132,9150422825756194070571),(1133,8855274904080005603375),(1134,1711436585998639196),(1135,19193315345),(1136,13208332681419566800943),(1137,1071985919097937963),(1138,1071985919098216587),(1139,113643749955255696299327544),(1140,2434166482744992868098160277864488),(1141,130853629173902),(1142,1414193508872806426),(1143,71939609680754869359984774),(1146,1711436585461702748),(1147,13577366650333239574576),(1148,3449191),(1150,8966180598543021744346),(1152,133605831123122),(1153,16711885004),(1154,1090000867967975594),(1155,9298280542513307254996),(1156,14832853192),(1158,8191340772507713495179),(1159,1914089222441615402),(1160,111829918476942290041921591),(1161,12148146336),(1162,1080963428049485968),(1163,98417969029258),(1164,2028404386284037923462673126735878),(1165,247615514018863101733507317766),(1166,1878064824006098994),(1167,16174973137),(1168,10737885233),(1169,122060287877280),(1171,136905573728361),(1173,1094477526070542490),(1174,12349448352),(1175,122060556279968),(1178,1139547611231781084),(1179,29922832695026112912244742),(1180,9187564047074940698790),(1182,7708172398800220013494626989596701),(1183,819750799357165583),(1184,98416760938634),(1186,1094498968359362743),(1187,2842911),(1189,282281160218219458583758716934),(1190,122060556312721),(1191,563016481593032760),(1192,2028466291749516060052333485178886),(1194,1085498363892015185),(1195,157783878352922),(1196,391845605993062425),(1197,8634076146574324023500),(1199,11585037213481465954351),(1200,1414162722278776874),(1203,9187564047074940551344),(1204,62127373238289),(1205,481935743770910742),(1206,16616688715103144019930474951534026758),(1207,10478164980977407041555),(1208,43985431379985),(1209,3473536),(1212,1558304301117038621),(1214,157234122432534),(1215,7674746351356409421964),(1216,8590319642),(1217,13577380161131920097297),(1218,136903694680181),(1219,1099011914909311159),(1220,8590319638),(1221,70372435550233),(1222,1071985919098437707),(1223,8781713157805590659276),(1224,1080985970655518864),(1225,1950108670390321181),(1226,8590147606),(1228,70377133736044),(1231,70374851567638),(1232,576509136654090295),(1233,576517383058546710),(1234,4722830402015614918681),(1235,8781717661405217898669),(1236,16175161566),(1237,3514711),(1238,1540279456911474743),(1239,4722884455657577725994),(1240,157236001693722),(1241,576491542320398358),(1242,4722911466257004249113),(1243,6715407572583371096198),(1244,563012083009781840),(1245,1071955679173271724),(1246,1035929081647349934),(1247,13208413754460270772294),(1248,9298276039463032791218),(1249,1085464278964977830),(1250,1040432681274720431),(1251,1121529913046130869),(1252,981896882577539271),(1253,15772475614),(1254,1071984270166999240),(1255,8781713157805590683866),(1256,1909574626355855430),(1257,74962256325246109491986630),(1258,172629432950826),(1259,1121530463808970968),(1260,1071983720075149446),(1261,8966189605742276296870),(1262,19193348113),(1263,43985162944529),(1264,1949915),(1265,16175161563),(1266,136905573990561),(1267,2312442310028077872559061452996626),(1268,8966189605742343676070),(1271,157236001447953),(1272,576519582283071502),(1273,70374582853649),(1274,1071983720074371111),(1275,9335169526511208620205),(1276,1121528814205984976),(1277,8590114833),(1278,222108463186019),(1279,1139539913509036205),(1280,136905573990583),(1281,108203104088588605979025455),(1284,2028456387322249135360833805762570),(1285,1558314197728321565),(1286,1292591923102179357),(1287,1085498367650988208),(1288,122059549286545),(1289,15503966383),(1290,32438411804686),(1291,12507189738243388162054),(1292,4722911482202137485337),(1295,1288079527045734425),(1296,1504261105521393734),(1297,1504261105521393678),(1298,1540347076943732758),(1299,1878051077896093722),(1303,8590147601),(1304,2028466291749552949036331521163270),(1305,247615514129584100224161562642),(1306,1558314196654506013),(1307,1666466567536140370),(1308,8486484121854260568154),(1309,544983389170769934),(1310,173174826385422),(1316,157234122432529),(1317,16175194339),(1318,8486321992267675230262),(1319,247615514129579596624601300998),(1320,9187564034978836054176),(1321,1085489570752659616),(1323,113652604392412726822567977),(1325,76171477315286115515269330),(1326,12619077197077225750535),(1327,130854434504879),(1328,8043618171438351753274),(1329,9298158932127147884700),(1330,132503500488849),(1331,100957481266341228285886534),(1332,183632065593358),(1333,1071983720075436198),(1334,2028448957264014187361744988528646),(1336,76170370389029657582502044),(1338,76171514204273412018733235),(1339,1085496717980590253),(1340,12282405030),(1341,1121530463741853880),(1343,8744797145060078903469),(1346,1053963273782313164),(1347,1085489570752692436),(1348,8892375605650314936494),(1349,1558304301117038618),(1350,8781690611216795689003),(1351,109412398870107956040917039),(1352,981901281160921287),(1353,31133049948863736691679246),(1354,56221839824645732097507474),(1355,136901480038566),(1357,136355549880529),(1359,136904768684215),(1360,15772401839),(1361,131955691233424),(1362,1135035757280059467),(1364,91277773661069779199713294),(1365,1085467577835462710),(1366,837769596718465051),(1367,136905573892279),(1368,1612345848116207654),(1369,119860794843274),(1370,1135033558256771143),(1371,75264635363083714307678375),(1372,9298276032309361516649),(1373,1121528814339956912),(1375,136904768422069),(1376,9298280542513306984598),(1377,1094475876803190823),(1378,76171182144862937689718954),(1380,9150639029324163661929),(1381,1071955679240380558),(1382,136351522848888),(1385,1630361895557619754),(1386,15503941807),(1388,94909827478753528008081455),(1389,13651113095330339184727),(1391,132505984000209),(1392,15235186860),(1393,102816619585708),(1394,12081004711),(1395,1135041812513841332),(1396,1089950282312196177),(1397,931007081019916751981895352376),(1398,9150566931049000927325),(1399,9150404784419448447030),(1400,9150675031733708955702),(1401,12618090910408166268953),(1402,136351656386614),(1403,136903694680245),(1404,15089733908563463725062),(1405,10478165006266375741451),(1406,1010189298486272970121208676377),(1407,15680295474736128458800),(1408,6899911046515666509959),(1409,103367622207080622914215958),(1411,4192710258614144095408718211193115768867061794),(1412,11437499272096421175318),(1414,128654941454442),(1415,70374851567633),(1416,12081004715),(1418,119857236893723),(1419,1288149350664855566),(1420,9187564043226314096814),(1422,1085466478055383212),(1423,450583),(1424,8633913996085943459883),(1426,837755298705260571),(1427,12482723863),(1428,100953939833753197487767566),(1429,98967590404112),(1430,126455918198886),(1431,3800277003555106373646),(1433,4464630029828476837902),(1434,1035929081647317043),(1435,9150620988537844391975),(1436,28455182449),(1437,183623408468015),(1438,1504258906229653551),(1439,1396163716999208998),(1440,1288061932712206361),(1441,26391433494550),(1442,19193520150),(1444,837769598330101899),(1447,247607957310063223079140941863),(1450,1040455773703159951),(1451,1121530463808970936),(1452,1286230),(1453,10134487054),(1454,102265051070491),(1455,1085498367919128721),(1457,999917875270754449),(1458,265735469504053262),(1459,14698127514),(1460,1094498968896159890),(1461,1396207697397170198),(1462,1139532766012571808),(1463,1292559484488859662),(1464,136905573990581),(1465,136905506881717),(1466,126456052375695),(1468,120960977617050),(1470,1121528813266370720),(1471,70372703838225),(1472,1878064270491967514),(1474,8966189605742276034694),(1476,1121518367771558048),(1477,15906275499),(1478,139103053684881),(1483,8966158076141804273692),(1484,130853494702126),(1485,136905372786861),(1486,12550856883),(1487,35063091929836597465554958),(1488,8781438404139701903502),(1489,1288162541986045978),(1491,1062978719642452140),(1492,9150639005139001606187),(1493,101167352152236),(1494,1080983767806246939),(1496,70374851321870),(1497,98414881103898),(1499,119858981978135),(1500,16617195854582279560451134473835200518),(1502,16443138220),(1503,837769592356388891),(1504,4496506894),(1506,752171509736661034),(1508,13208337187767973240879),(1509,1035913682041233436),(1511,131953476337776),(1512,539769061058762446553242501160),(1514,8707921672963121168558),(1515,1121529913448792245),(1516,74962367014719950362878150),(1517,157234122432526),(1520,16980574328),(1521,133605293981868),(1522,16309305525),(1525,8855491099955487432747),(1526,1292596318933803034),(1527,8670974137219241312394),(1528,837755302261776400),(1532,1117012566838542363),(1533,1288077325338091537),(1537,1089973376754573478),(1538,481935743770640398),(1543,76473450479738993033724076),(1547,1135026965348057115),(1548,9298212957725321977899),(1551,981886977240703003),(1552,981886983817609243),(1553,1121528813870317751),(1554,1090000315997306989),(1555,1035929081647374510),(1557,1288149350664855574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2484265 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e119813f1125 0x1ddc35888391075 0x920cec7990e0a 0x1f426080258336) (w 0x99400184f91846 0xffc2e2808c80fb 0x23b43b2807d0722 0x16f42df883710b2)) (q (w 0x1c1c374825b0196 0x4c0958003162a 0x1f41ff85c4811b 0x4843f68b2480fb) (w 0x275c51b84448337 0x19641c783910566 0x16f42df88d310b2 0x118403e86fd0336))) (q (q (w 0xc1aa812b097e 0xaec51a870a8347 0x21641c78355156a 0x66c2de85bf111e) (w 0xc09d83550346 0x2343bc41a38256 0x264c322408d8026 0x1bdc1248a3503ea)) (q (w 0x2c9c06582650db2 0xd540d180c10dfa 0x4ec001812b011a 0x68e4ab8120811b) (w 0x674132807d1669 0x4ac0da807501a2 0x9203ec08d0026 0xc27c8c0302b6)))) (q (q (q (w 0x7ac260802704ca 0x42012c07d002e 0x2a5c58080db04fa 0x99413f8ae30492) (w 0x170c1aa8238804f 0x1c9c39587450c92 0x4ec095827d104e 0x9fc00180270026)) (q (w 0x162c3a24025804a 0x1f61338027979e 0x1c3c3d083550ced 0x15da046c58b0f5e) (w 0x1f543e38ae900ce 0x1e9a0cec6d30f46 0x19c18f41a58506 0x82c14186d68417))) (q (q (w 0x1704416858b025a 0x8e614187ca843b 0x8e410e88df0dad 0x1bf4263858b034a) (w 0x69652f8283025a 0xcdc1ca88f90ba1 0x227c3a785bf0666 0x19c20982bb024a)) (q (w 0x1bc436887a10f8a 0x6943c887bb0f9a 0x297c26384c5033a 0x1bf4012812d0a82) (w 0x24344a083c6834b 0x17c17485190f5e 0x20b41c78229069a 0x16fc2e0833710b2))))) (q (q (q (q (w 0x19c15d8125113e 0x1f3436887a10f8a 0x17e37e87370f76 0x1444294820b0dad) (w 0x2164416838f069a 0xaec2c585bf0b82 0x1b5c3d388df0f96 0x131402f858b0506)) (q (w 0x4ac2c286a9098e 0x69437e8025025a 0x2ad40c9862680bf 0x25a44ef87d305d2) (w 0x1ed419c80f5056e 0x1f6438a86d70f4e 0x9fc44181ca8417 0x1eba10ec1930532))) (q (q (w 0x162c38786d10d26 0x12e410e820b0473 0x17c2c383f707fe 0x94096812b034a) (w 0x5fc419405f8536 0x77404241a585de 0x30446f408583a6 0x19f40a488050496)) (q (w 0x82e03a89830bc6 0x72a10ec3770819 0x49215bc1e3031a 0xbee03282c596de) (w 0xbf6003800d01b5 0x6b4188c4bf12cd 0x2d3c120431593f2 0xc662bf84f6862f)))) (q (q (q (w 0x2412190cb4f0381 0xb9401c43778636 0xb960ee87e68073 0x282a1bfc897063d) (w 0xeee03380f50ade 0xe3a1edc0bf023d 0x166c42c824313ea 0x161409c43ef8b0a)) (q (w 0xd541db413987ee 0x11ce29b8b7088cf 0x24e0d581af0125 0x254215fc2bf1221) (w 0x223c13883b70306 0xaf415a83d1106e 0x277444e8c050b7a 0x120617780f500ce))) (q (q (w 0x2f3a257c0670da1 0x14443ea44b388e6 0x11d432c834d0822 0x223c3328859076e) (w 0x1f342de85bf05de 0x1bc425480cb143e 0x6c425983911206 0x12443d083f70f5e)) (q (w 0x12d625a8bce8967 0x1b4416d82d5011d 0x48c4ee844500ba 0x19143e2880508ca) (w 0xbbc34083b70826 0x6b40d987cd0842 0x12d41588bcf0956 0x14d429487d506aa)))))) (q (q (q (q (q (w 0x1244259851b0a6e 0x1e841fb87af0b0a 0x6ce50f86f0811f 0xbbc20884850f99) (w 0x234c1db850105d2 0x16f40d942db911e 0x14a43ea835505b6 0x70400b41b38a36)) (q (w 0x3c00588c885b7 0x19c44c88de8967 0x3d40c285c2896b 0x5440ff867e830b) (w 0x137e1f18302896f 0xe22149c1ff0525 0x293c19444e790a2 0xad442c882d0716))) (q (q (w 0x12d42df85c1057a 0xafa277c067024a 0x32c25a44f181ee 0x143e4188b6c89ef) (w 0x16d43fd865f02d9 0xb4c15182ed0d06 0x1a0428084250a96 0x104c15d865509ce)) (q (w 0x10961aa838e8547 0x66e615819b0ef1 0x144e2428313131d 0x147e4e682d50889) (w 0x16ea29ac12d053d 0xf4c2a745378736 0x23ac5f2800e8a77 0x106c3138751009e)))) (q (q (q (w 0x151e0c983f70b0a 0x73a2a5c18d1741 0xe3a2a7c5851596 0x58c19445519356) (w 0x156e48e819082c7 0xf2c1db82f51771 0xaf415a888f079e 0xbbc34c81910e72)) (q (w 0x1576119884085eb 0xef62c2818d0779 0x18242ff835505e9 0x1d745628673025e) (w 0x2c44008800f0016 0x2b84393856717c6 0x4be3958bcf0b16 0x157e21484230c95))) (q (q (w 0x1586099813708f5 0x1a642af82a105e9 0x644332856106aa 0x7fc334455f85de) (w 0x1bfc13e87010ac3 0x27bc36c456f8512 0xe3a2bbc12d0d72 0x16761db811f064a)) (q (w 0x1c0412481010182 0x984144827d0456 0x15be1aa8a350ade 0x1c1449e827d0eed) (w 0x9f406845bb8512 0x26ac2b785ba8ba3 0x20dc447887510ee 0xfdc0978191101a))))) (q (q (q (q (w 0x287c379456f8b0a 0x21dc3d182890e22 0xfdc097856f101a 0x2e5c5f2456f8b0a) (w 0x1c2415d82f50e16 0x223c51a838f0df2 0x20344d584e50322 0xbd41a6855c85eb)) (q (w 0xa0440b877685eb 0x742b245bb80ce 0x243c4b9401d8496 0x178e1178abe8ba7) (w 0x1c9a2ffc26717ad 0x162c4cc460984fe 0x182406846118926 0x2dd40e540d18ba2))) (q (q (w 0x1bf416245d1839a 0x18a626085d08c13 0x5a2e9c2ef0ba5 0xd5437d462f83d6) (w 0x18f63b787650ed6 0x4ac3608a490dfd 0x31c46d4645825a 0x1da20e1c1c10386)) (q (w 0x19563b8858d11ce 0x12ba334c6590ec9 0x6bc5e744af825a 0x1d5c0f489130122) (w 0x17403380750da2 0x10e2257c32f095e 0x1f143ab841702a6 0x21fc26184c50b96)))) (q (q (q (w 0xc1c1a78a4f0bce 0x223c19683b31516 0x18d4318882d0ff6 0x1cdc3c8838d0e8e) (w 0x60456946738f76 0x19de2e58591028e 0x11e40a381811119 0x19dc43f830f08ea)) (q (w 0xe2c32c834f06ae 0x1f343ab88d510b2 0x130c26386410c7e 0xaec19187c5076a) (w 0xf8c3018673057a 0xb241d187a10ae6 0x12bc3dd87370f22 0x21fa187c3910792))) (q (q (w 0x19641a783570cee 0x1d5c46a88590716 0x131c320863f0f9a 0xc8c3e283b50986) (w 0x1e4415e82cb0576 0x252301c7bb0e6e 0x293c2ca82d10c9e 0x2561ab82ef05e2)) (q (w 0x102c1f983f10ae5 0xc3e108830e85a3 0x18fe1c887350de1 0xf8c48483a30ae5) (w 0xc1410886028c83 0xf24187863f0562 0x19045d687af0722 0x103435582d10f42))))))) (q (q (q (q (q (q (w 0x84619785850816 0xf8c3d78bad0769 0x5ec25042d18792 0x1f343388ad308ea) (w 0xc3420d89510756 0x3341a783b50faa 0x17f43d78bad0822 0xe2c168840b07ee)) (q (w 0x1f14447866510b2 0xaec19185bd0b7e 0x49415982bd0596 0x1cdc3c8870f0e9e) (w 0x15cc19784af0f76 0x1f5c1cd80cb0a0a 0x16f444782d082f7 0x1d3c092840f0646))) (q (q (w 0x12bc065839b02f6 0xcbc2b982910fae 0xa3c5e7417b8de2 0x22ec5e7430d8516) (w 0xc8c39a839116e6 0x1f5444783b505d2 0x287c04686910b7a 0x1ebc1e98bad0de2)) (q (w 0xc343ec83f70e1e 0x1f12187c4af02f6 0x1d3c3ea82bb11fa 0x1bc418e808d0d22) (w 0x19041c889030f5e 0x1f64187840b081a 0xcbc257870f061a 0xa34097408d82f6)))) (q (q (q (w 0x1f641fb830f8512 0x234197829107e2 0x23610887a102f6 0x43a0bdc41b0ea1) (w 0x54c21b42118106 0xefc02983c282a7 0xc36186857280a7 0xc7605e836f0221)) (q (w 0x1d3c18282cb0756 0xe4448180cb0716 0xb442e484070f42 0xcbc3dd87910ace) (w 0x15c18685410de2 0x223c2dc812d0da2 0x48c2df88590b7a 0x12bc095870f01e2))) (q (q (w 0x131c3ab4305811a 0x3743e682290302 0xd3408a83d30f5e 0xe4448180cb0716) (w 0x16e419784070f42 0x216402b85bd0092 0x48c2e0882d0b7e 0x452024c58501e2)) (q (w 0xc143ec80490792 0x16e418686f10b0a 0x1b4402b81230b7a 0x1c3c07884af025a) (w 0x1eba024c08d0256 0x4561da80dd93c2 0x3c408a83d301b9 0x160206ec12b0e1e))))) (q (q (q (q (w 0x23c3d087af0366 0x1f64168830507ee 0x16f4447804901ba 0x1c3c25780f10246) (w 0x126186808d0256 0x23e16782cb0e9d 0x39c1c580830639 0xccc1d580bd072a)) (q (w 0x17243d080cb011e 0x4b436887bb0f22 0x1504378812b0e1e 0x16dc2de85b9061a) (w 0x12bc09185bf10b2 0x32c07340dd811a 0x3c620387a10722 0x456065839501cd))) (q (q (w 0x6ce1ea80bd0225 0x16e4378812b0e1e 0xb2e25781230b7a 0x11941fb890901e1) (w 0x93c51a85650f5e 0x39c07283910702 0x164405c82110196 0x22743d082bd0452)) (q (w 0x1eec39b879110fe 0x1c3c09686d1065e 0x16e402486f10256 0x16fc2db85bd111e) (w 0x12bc09185c1105a 0x23418680dd0596 0x37604787a08093 0x12bc06e83330091)))) (q (q (q (w 0x234378812d0da2 0x9fc13e8bce8093 0x4b419986d081bb 0x454041811681cb) (w 0x163c1be83d5017a 0x20b419682bd15f2 0x16fc2e085b90b6e 0x32c04781250b7a)) (q (w 0x1b443dd87370f22 0x1c3c2a086f1025a 0x124257830d01ca 0x1263d0808d0256) (w 0x23409580dd04f1 0xf6c1ca89e6811f 0xc8c3d080cb0e6a 0x1bc43dd8791074e))) (q (q (w 0x39627c82c9060e 0xe8c09584b907e9 0x3c44b780e481e3 0x16e4378812b0e1e) (w 0xf2425781230b7a 0x3961d1832f080e 0x113c23281690f89 0xf8c17b89070646)) (q (w 0xe8c1568307074e 0xaa42e340f18faa 0xfd41d9856706a6 0x3943ea80f10f5e) (w 0x150409587bb0f22 0x16f44478049060e 0x23c09185bf11f2 0xf24164808d095e)))))) (q (q (q (q (q (w 0xc341d1832f080e 0x37c0b687c481cb 0x197c3278567082e 0x16d41d587d50b8e) (w 0x1f341ca83550552 0xbbc065873507b6 0xfdc3d787a10646 0x1e4415582c901ca)) (q (w 0xc342a086f10f76 0x23e4024830705d2 0x12bc04781230b7e 0xee1fb803a81cb) (w 0x5b420b846f0472 0xeac2e3865f0c9e 0xe441ca82a90b6a 0x1e843dd87910e6a))) (q (q (w 0x3c63e2854109f2 0xbdc32f841302d9 0xf6c1ca83550b6a 0x1f543d080cb0e6a) (w 0x1e4419b832301e2 0x1b44095832f0f76 0xc342a086f1025a 0x16fc47c8049060e)) (q (w 0x234257808f0246 0x39a078c7c501ca 0x2f418e836d0106 0x130c20d86248107) (w 0x5401985970faa 0xe9c4a883550d22 0x32c38787bb0e6e 0xec3d740bd8f42)))) (q (q (q (w 0xe5415485c7017a 0x32c39a83db0722 0x16fc3dd87910f42 0x3c419b83230246) (w 0x4b4368832f01ca 0xc342a086f10256 0x12bc0478049060e 0x6cc300403b811a)) (q (w 0x1c3c3dd8791066e 0x12bc09185bd0b72 0x1b4430986050b92 0x1504378812b025a) (w 0x23c0248307061a 0xf2457d40bd811a 0x16e439a8391080e 0x1ebc1fb81230b7a))) (q (q (w 0xcbc17883230f42 0x124257808f0de2 0x4ac38780bd0076 0xee046812d0da2) (w 0x26ea024c64308cd 0x157c3d7408f84fe 0x1f4c1e9870c817b 0x39e0a4886a81cb)) (q (w 0x3c63d781010f01 0xa7a08ac4b11159 0xda2035c26500d6 0x2b9a08bcaaf055e) (w 0x9941f3811704fa 0x5a641c82b8822f 0x3cc0b6ca3d04dd 0x1f5400187da8367))))) (q (q (q (q (w 0x1bca108c58b0b12 0x264430642299682 0xefc02889050946 0x14630a82ff078a) (w 0xc6203832f0061 0xe8c11cca3b0fb5 0x1e8c37980cb0062 0xf0c1a683630562)) (q (w 0xf8c3a582e900ce 0x25a44d487d48553 0xba417c82a901da 0xf8c02883e30e96) (w 0x4ec11c40518da6 0x183417480308473 0x32c03382391322 0x102409686f30da6))) (q (q (w 0xc61a687a307c6 0x199c004812d00a1 0xc41b8836909be 0x2aca018c95b07c6) (w 0x1942ef4051809e 0x36405f849e8473 0x161445e8512817f 0xb2634887ae8553)) (q (w 0x1a2450881291711 0xb3e15d84248597 0x24e2168c31306ed 0x225c59d42f7897e) (w 0x64c1c242f9968a 0x14441dc86b285ff 0x2ecc12443059162 0x107c02a43078182)))) (q (q (q (w 0x1c3c03a82c880ab 0x2a440d42c98fb2 0x25145b4890107ce 0x2c42189c213130e) (w 0x7a414f4353845e 0x240c2b24363825a 0x5a60b4897c86d3 0x1ae436c8bfb0e09)) (q (w 0x2f3c2c68acc86ef 0xece145828f070b 0xd5429143b98ae6 0x7d40608168877f) (w 0x5a61328a970496 0xa7456684a71165 0xae40fa824704c2 0x2f6c2de883715b2))) (q (q (w 0x1e1436a871300ca 0x91e095812d0b12 0x2b34125c5890e89 0xfd65ed837687ab) (w 0x10960e085e110ee 0x2c9a257c2110fb9 0xb321fac12507ea 0xc1c4ca42cd81e6)) (q (w 0x12c65ce8a96860f 0x99453a843f1581 0x9f412583828973 0x1e9c0328b328497) (w 0x1f7c36b86f70f6a 0x24ac0d383528a47 0xc0a1a9c2130492 0xdd630d895b06ea)))))))) (q (q (q (q (q (q (q (w 0x163e20483790ccd 0x27a22dac34d12b5 0xabc29745c78986 0xfa61f4861a8a5f) (w 0x31a06ac3f701a9 0xf4c29940c784d6 0x12e25e804a87a7 0x92a17fc1b105fd)) (q (w 0x15cc57545c98506 0x33606580cc8bfb 0x1372301c58d0d39 0x138c02644dd8982) (w 0x88e2c48222809b 0x252102c4cf0409 0x10f424440958646 0x64c26281cc8913))) (q (q (w 0x1f603e8572899f 0x1872271c58d0d09 0xfdc26f426384c6 0x8162a0820489bf) (w 0x1bda302c101117d 0x19c05f46138a6e 0xfdc54346158576 0x2de41a684e68c3b)) (q (w 0x1c4420982bb07c6 0x3b438688af16ba 0xaec2da84e68c4b 0x1ddc3be841307c6) (w 0xc2273c7830efe 0x3cc312403187c6 0x5c0bf8075142a 0x101c14d84e11376)))) (q (q (q (w 0xa2c14785c50a1e 0xdd418183710b02 0xfa4273829112b6 0x1bba181c3e30b8a) (w 0x18e440285b584b6 0xaec4ad834d0712 0x1e7c3e1870d07c6 0xfa42e284e70606)) (q (w 0x3cc50a43038522 0x18960bf870509cf 0x3142d882310546 0xa442e284cb0606) (w 0xdac00c8031069a 0x26ec00b80750922 0xa2c147858109c2 0xdc420383750536))) (q (q (w 0x15041f4895b09be 0x18943bb403187c6 0xaec03789d08463 0x1bc51d86ec80df) (w 0x1bc118879e80df 0x1d401885430a8a 0xa6c27089bb002e 0xdc42c084070516)) (q (w 0x171400c84df06ea 0x256c1a68291051e 0x143c2a083e907c6 0x256c26f83710506) (w 0xc62a083e907c6 0x20fa037c07509cd 0x1bc00b4231984e 0x1c5400b87871832))))) (q (q (q (q (w 0x641f1858907ca 0x6a445642a387ee 0x89e2c482268607 0xa8c13e827f0e89) (w 0xfdc00c83e30b12 0x1ba1bac3830547 0x1c4c1ba87851752 0x224c1f280170546)) (q (w 0xfdc00c83e30ae6 0x89e096822680df 0xf8c2b989a900dd 0x1d3a037c3f70032) (w 0x19c15d843b08ae 0x1714151c7c90f4a 0x6437a857300de 0xdd609686d507ee))) (q (q (w 0xcbc3d2843b0f91 0x1bd420583490daa 0x1bc00c857306ea 0x642b985c507ee) (w 0x17142b9437587ee 0x10221f2c3f70032 0x10ec37b43e9844e 0x115e20587a7065e)) (q (w 0x102c22b83490dad 0xf942c487cb044e 0x64037857306ea 0xf96141837587ee) (w 0xf0c05580b10491 0x115e329830c8787 0xf9c1fb806f0785 0x3cc3c243c38532)))) (q (q (q (w 0x138613c858d0e26 0x139e36a858d0da1 0x1e822a1c58d17c1 0xd3437887d70a6e) (w 0x16fc42c80530a86 0x6427084e713ba 0xf941ba806f07ee 0xf0e1e1812b025a)) (q (w 0x14c4ad81070c35 0x1bd415186d480a7 0x278c2e28031020f 0x1bc1ba812d0786) (w 0xaec376403187ee 0x1dda151c5370712 0xa8c3cf8b5d117e 0x16fc41b8859020e))) (q (q (w 0xe4403a83f50b7a 0xd84449861d002e 0x1074029834d0062 0xf941e185c513c6) (w 0xfdc1ba812b025a 0x13ec542403180de 0xfdc529834106e2 0xa2c1c2805381aa)) (q (w 0xdd400c828f0812 0xc6018806f07ee 0x13044fb828b1375 0x15dc382406f83d6) (w 0x10ec3d541078256 0xa8e3cc86e90d92 0x1adc363866d0d71 0x1ba44f986c886c3)))))) (q (q (q (q (q (w 0x20ec08343718f32 0x19c1bac80f020f 0x4ac018837106c2 0x56c26e4361825a) (w 0x1ecc06583ba8713 0x1c4c36a87d10f4a 0x89c1ddc7df0dea 0x4ac0188a7f094e)) (q (w 0x10040f584f3025a 0xf0e1b085730b0a 0xd341aa855d0421 0x19c15d83d507b6) (w 0x1e943d980cb01ea 0x1bd438986d50f92 0x4ac01882270fbe 0x8461e18361025a))) (q (q (w 0x844396826107a9 0xd842b981eb0786 0x148c2c48ba88423 0x2f940cc84af0ea2) (w 0x10f406082fd1022 0x8ac53c82490292 0x13d41ea82610b92 0x16142b9812d0062)) (q (w 0x84400b80750802 0x9f412342fd86c2 0x1e940658b430292 0x10042b985890dea) (w 0x91e1b08211002e 0x32c2578ac31685 0x91c37b87a70a46 0xc40e9829d1756)))) (q (q (q (w 0xd841088017025a 0xd540a98094848f 0x16fc1ed889d11f2 0x83407a843b0576) (w 0x1f243d287b30196 0x1efc37a87130daa 0x113c11387950e7e 0xc412384f505fa)) (q (w 0x16142b9812d0256 0x84400b80750802 0x282c3e8409586c2 0x54e3ef87130f66) (w 0x1614200856d0129 0x1e9a04ac3610ae6 0x1f7c37b8715019a 0x1e1406583be8423))) (q (q (w 0x162437a87a515da 0x16243da42478422 0x162436a429d8f66 0x26a41dd42fd8dae) (w 0x2542b9812b0b12 0xeee09683610062 0xeec3ef85c5044d 0x2561b08573012a)) (q (w 0x20dc3e186050ef9 0x31439a43bb8b7a 0x2cf415d82ef0dde 0x1ddc4af879e877f) (w 0x5c0fa83bb077e 0x130425f8519128a 0x20dc07a85871496 0x20ec2e0882d0b7a))))) (q (q (q (q (w 0x32c2e2839c8777 0xeec3d186f30736 0x20ec2df8859069a 0x1e7c51d86ee8777) (w 0x223c1dd83b705de 0xeee07a883b0b7a 0x161c3a784bf1795 0xefe38286d90736)) (q (w 0x161c3a784bf0081 0xeec3cc86e90736 0x6842504041877e 0x19c40a3847b08ea) (w 0xccc04183ab0c9e 0x264088408392e2 0x191c2c8805907b2 0x1ca4300887f17a2))) (q (q (w 0x25b204cc7a90f16 0x96404c831d06a2 0x20c17982ed119a 0x1ea43c587290b1a) (w 0x2661cd80cb01d6 0x26458a82830ef1 0x16fc2dc86650b6e 0xad415d82bd0b7a)) (q (w 0x32c51d874f024a 0x1c1c36487ad0736 0x4ac01887990dd2 0x26604a8567025a) (w 0xf444298083067d 0x16e41778979003e 0x16dc2de8665111e 0x7e07a8bc10b7e)))) (q (q (q (w 0x5f400b862f0711 0x15c2d282830efe 0x293c277833312a2 0x1ccc3dc86cf0f86) (w 0xad415d82bd003e 0x32c29b874f069e 0x17042c685670736 0x7e07a85bf10b2)) (q (w 0x169400b862f1519 0x21fc37680570cee 0xaec15e835712a2 0xedc1e883cd066e) (w 0xbbc4bc8971113a 0x1b6c37786eb0d6e 0x199444785c1003e 0x7e07a8bc10b7a))) (q (q (w 0x1ddc037895f002d 0xb0c215841d128a 0xd742e68001014a 0xf3419b834d10fe) (w 0x25c444e83b707a2 0x1e8c3cf82ef12f2 0x2f0400f86c70f36 0x20dc200858501ea)) (q (w 0x26408385bd111e 0x4ac09680950082 0xf7460240018062 0x254430080ff0c8e) (w 0x13bc52e82b50666 0x32c177834f0e9e 0x1b643868a3b0736 0x1be438487050d72))))))) (q (q (q (q (q (q (w 0x216441680010e06 0x4ac08385bf0b82 0x26404a8567025a 0x13ba000c58d061a) (w 0x1eec39b839b0196 0x7e2c684e70de2 0x26a414588bb174d 0xba400f84bd0946)) (q (w 0x10604a812d0652 0xcbc22b829b1181 0x15da037c095025a 0x10431188051076) (w 0x2e9a020c06f0256 0x128c4d4828b051e 0x117446040838f42 0xa8c200828b1116))) (q (q (w 0x1ec425e84a30b0e 0x1bc04180410f5e 0x25409680310002 0x33436e40018b1a) (w 0x106393872b0c92 0x4ac018828f0516 0x65a000c001012a 0x2f8404a406f82c6)) (q (w 0xdc41ba80018002 0x6000812d0062 0x20e09281071025 0x452020c0410eb9) (w 0xa2c4dd81cf02b6 0xd8427384c103d6 0x17403a80670d7e 0x609680950002)))) (q (q (q (w 0xee426088eb07ad 0x1740008075002e 0x2660338b2a812b 0x1b1c36b82f50add) (w 0x92406080670d92 0x984144828b0456 0x25400c80310132 0x1d400b88eb07ae)) (q (w 0x642c2805d0002 0xe6c27140a5812a 0x7a4475825c819b 0x25400c858500ba) (w 0x2562758001014a 0x2c35a80db0499 0x244c052c01115ca 0x1d52075c00103e2))) (q (q (w 0x3ac083c1af0362 0x3ae000834903e2 0x13cc085858514c5 0x7bc0d8828f051a) (w 0x1f4c60c85328223 0x23641e941158e2a 0x4542c487130fa2 0x16243c34115836a)) (q (w 0x18cc1da41478f0a 0x65e0f781e682c7 0x1c4a0d0c2470539 0xa7407b84d50b12) (w 0x5fc4d480e481ef 0x58c31185a104e2 0x44419780950652 0x3dc0cb8017053a))))) (q (q (q (q (w 0xa3c00c827f028e 0x58e0188001051a 0x58c17785890859 0xc41478019053a) (w 0x79c4d487d283cf 0x6414e816305de 0x4520b1c031051e 0x12bc174862b01ca)) (q (w 0x68407b897103c2 0x39617e829d028e 0x22ec3e880c50d59 0xca41b882e905de) (w 0x22b422780e50c3e 0x58c00b85850a62 0x6c4088832f032e 0x9fc0f7883f049e))) (q (q (w 0xc40a2828d051e 0x3960758001012a 0xa7c53c81d301cd 0xf5c04a88c7052a) (w 0x102073c00101ca 0x9f41c18ae10626 0x39404a803101ce 0x3040a4811c81cf)) (q (w 0x98404a8a790492 0xf5c000891303a6 0x51c07b83d50456 0x39c07280010496) (w 0xf458640e78062 0x2b840da8721181e 0x192436e82830e4e 0x3941eb80e70516)))) (q (q (q (w 0xf542fa403d8002 0xa241eb817f0522 0x39e0728001007a 0x64075c00f17dd) (w 0x6d40188c0f07aa 0xf41448ae107ae 0x39a088c00101ca 0x1c840888b0d0202)) (q (w 0xc401e82890e56 0xf601e828101ca 0x1d1400c8585025d 0xf40188283070a) (w 0x7ca072c27d04fe 0x1e6436387770b76 0xd5451a837681cf 0x254406887701ce))) (q (q (w 0xf42828191111e 0x1614187803101ca 0x14141b88031007a 0x1bca088c031007a) (w 0x21dc0738111041a 0xf42828095101a 0x22d2088c03101ca 0x238a08ac0cb0a0a)) (q (w 0x1bb426d82e50836 0x180c45c884d0dde 0xce40ee8b3903b6 0x1adc37a86f10dc6) (w 0x1dda08ac505022a 0x4763cc86c7161e 0x4720b1c31f0f55 0x14142c28095022a)))))) (q (q (q (q (q (w 0x44401880e5007a 0xf4018830e8223 0x106c0b841158b0a 0x476072803d0102) (w 0x1e6436481630f5d 0x1ae418f870a82c7 0x58c0738bb10e1e 0x25cc406882d10ee)) (q (w 0x29e415b812e81cf 0x454073808102b6 0x2540188111002e 0xf4282858501ca) (w 0x81424980c48103 0x107c30783bd0446 0x64443a888f106e 0x25fa073c5670a0a))) (q (q (w 0x22ec02883010556 0xb9c073853f083a 0x56c122880d10ee 0x69c47581cb00ee) (w 0x244c14a81af049e 0x16140f48363022a 0x3942b3803d0a0a 0x14600080810062)) (q (w 0x244011804f00fd 0xba4194832f0126 0x1de0f681af1176 0x39e07280010461) (w 0x25fc011803914e1 0x6bc19780930122 0x4bc0f6807700de 0x25401880e704c2)))) (q (q (q (w 0x2042b38585007a 0x29e2011c0510002 0x2540008913067a 0x1dfc29d870c8073) (w 0x175c54740918f5a 0x23d4308881f14c2 0xb9c56c80910926 0xe4097819f00ee)) (q (w 0x20b443b80230856 0x199443a88b9109a 0x6444b9880d106e 0xf42828585012a) (w 0x5c00080810062 0x8e08a80e500a2 0x14744a786110189 0x93c03b85fd0676))) (q (q (w 0x183c01c883f025e 0x21d4426882d0fde 0x25cc4228837111e 0x5c08a80230322) (w 0x159c282808100a2 0xf404a80010062 0x1f72011c58501ca 0x8c04a87b50422)) (q (w 0xa3c07540518062 0x2041478b0c8103 0x20601880510516 0x2c541aa82ef144d) (w 0x1c8439587270322 0x14414783850eba 0x24601880e5007a 0x74c2b98c191789))))) (q (q (q (q (w 0x244489828b14f2 0xf4000808108de 0xeda040c02301ca 0x1c0407a811f070e) (w 0xcb417786050eee 0x96c374409185de 0x2443cc87790e0e 0x20dc07280950062)) (q (w 0x25cc4168191111e 0x1e7a048c80d10ee 0x2443bf870d0b6a 0x246072880d10ee) (w 0xc4049c28f17c5 0xf41dc8090818b 0x136421786368123 0x189c0e0849109b6))) (q (q (w 0x5d445c884d0916 0x277c1b285c105d2 0x77419c812312d2 0x44658a8c1e81cf) (w 0x1e844068457003d 0x39c43b87d70f5e 0xf404a81110246 0xc4048808101ca)) (q (w 0x5d44c6401f8b0a 0x1c2c17283290836 0x25cc301884d105a 0x1c3c2c6833903ba) (w 0xf404a801f0e26 0x7e04880810b0a 0x1b0a073cc17145d 0xc400f84e703e6)))) (q (q (q (w 0x7e072803d012a 0x21b403b803917c5 0x25440685830c42 0xee42c28031036a) (w 0x24400f8001007a 0x33437b401f8102 0x1f2c3ef87d90f4e 0x8c01e811d018a)) (q (w 0x7a44898363049e 0x1045f040398002 0x244c01c8051051e 0x5c04a803103d2) (w 0x1c82000c001003e 0x144147838503e6 0x39401e80950062 0x15cc0f98786803f))) (q (q (w 0x254018801f0516 0x7e01180e5007a 0xe62b980e70dad 0x39401e80310516) (w 0xe2020c0010046 0x400f80410126 0x8c072803d0062 0xbbc024875c8003)) (q (w 0x2c3408080c5101a 0x3ac390872b0e8a 0xa241dc828d16b2 0xf401880230002) (w 0x16343c2400181ca 0xee400c401f8f02 0x10ea000c03d0002 0x4b437b86d70672))))))))) (q (q (q (q (q (q (q (q (w 0x24b414780198b16 0x2caa011c00104ca 0x1adc3a783910b66 0xc609680010672) (w 0x98c36e843b1655 0x4b4018842b0002 0x173c05640318576 0x994018806b0516)) (q (w 0x29ea018c42b0002 0x64035883f0466 0x99421580230062 0x96a00cc10d0002) (w 0x5240e085e110ee 0x74c3f48a79002e 0x1ac14f8787107e 0x8e086800104ca))) (q (q (w 0xeac12f839501d1 0x16a40a080b90be6 0xc602c805b12da 0xd4018821f0e89) (w 0xaf415a8089010e 0x170427b85b70b5e 0x49419c80850b7e 0x8c09686d70196)) (q (w 0x1d0c3e087cb0dee 0x9942a082350f2e 0x8e00c858b0002 0x8c01cc28b0149) (w 0x3a201ec28f0047 0x7ec110800515fa 0x2ec06580f304de 0x8240a482da8083)))) (q (q (q (w 0xc402087870962 0x21c01a805b00ae 0x16dc2d7884d0112 0x170415e82b5106e) (w 0x49427b85bd0b7e 0x1b5c0658339010a 0x1f043e5812d0dee 0x24b401e87970e86)) (q (w 0x150411a80190046 0x662c5800104ca 0x1e9c011c28f0071 0x71a00cc0190b16) (w 0x8ac4e24031825a 0x1d404c801704c6 0xa3c0008265025a 0x2adc27540358062))) (q (q (w 0x20fc01eca790466 0x99401a892d0072 0xc201ac58b0002 0x6401a806b0506) (w 0x6608680010b16 0xc63e2847d0f41 0xd4c1fb84b90b0d 0x3040768bad0492)) (q (w 0x75c09281230962 0x1b44033800104ca 0x220c08b4035825a 0xf141e3827f0c82) (w 0x9e45d684b107ee 0xba4000826501da 0xd42e0882d0652 0x4b43688067021a))))) (q (q (q (q (w 0x10600c80230076 0xf9c27783c10f5d 0xffc06d87a10156 0x41328391080a) (w 0x4b436887370f76 0x8cc05240498182 0x5a401580491402 0x1e0415c81f50492)) (q (w 0x9942de883701ba 0x1704416832905d2 0x1b44033810d006a 0x64011803b025a) (w 0x56c01840518002 0x10fc24440318076 0xc400b89bd17d6 0x1242b280510362))) (q (q (w 0x7d40ba82490056 0x1e040b482b904e2 0xca4174804101ba 0x16f42e08837105a) (w 0xec3688067006a 0x41328023025a 0xb9a015c019021a 0x1d40e085e110ee)) (q (w 0x8cc0a48ab7002e 0x74c01c883f14f2 0xac035829f125a 0x4132810d0032) (w 0x1c542c5870e8033 0xe405282890057 0x640008265125a 0x4ac01c87148063)))) (q (q (q (w 0xa3c018858b0032 0xc400c812b0e2a 0x6401880e10b16 0x6ac01e80a48033) (w 0x21ac0008265053e 0x5241198ab7002e 0x74c0d580a514f2 0x640008265053e)) (q (w 0x21dc07985768063 0x4132880d060e 0xd601880190256 0xe6517812b16b9) (w 0x99401c80730d71 0xc4096812b006a 0x237a01ac0010032 0x19c593877706fe))) (q (q (w 0x4b401a86c30efa 0x413280970062 0xd6018812b0032 0x400c8265012d) (w 0x5a01cc0310256 0x5240ad85c108b2 0x19c000816917b6 0x23dc0e9872c807b)) (q (w 0x17040ed88b9002e 0xf438285770e1a 0xce4095800104ca 0xf45bf8714807b) (w 0x2d6c452403d8256 0x12600082650083 0x5242e3801d0891 0x7741058425089e)))))) (q (q (q (q (q (w 0x19c01e8049002e 0x4b4000801904ca 0xce401a80310256 0x2bfc3bf401d8072) (w 0xffc1fa89cb0b82 0x5c105844f153e 0xce4095812d0032 0x99401c80850f0e)) (q (w 0xc403380350002 0x99400e80670082 0x7601a80190002 0x7435c80730d85) (w 0x4b4000801904ca 0x29200cc0310256 0x8c00c827d04fe 0x7630f806e8033))) (q (q (w 0x292011c12d14c9 0x99414f81ab0186 0x2018c0190002 0x600c8031004a) (w 0x662c2840109e5 0x3aa018c2bb05f1 0x2d2429f403594ee 0x63417f89ff02f6)) (q (w 0x106c01a80eb02e2 0xe625d898e806b 0x174201ec18d02f5 0x30840914041831a) (w 0x3d437f4049962e 0x15e55287b480a3 0x123a02cc66b0651 0x103a035c4851716)))) (q (q (q (w 0x1be2068585139e 0x1ce3b480cf0dd9 0xe2a03bc00101a1 0x422040c6bd00e6) (w 0xb2a042c52d138e 0x145a043c3f1068e 0x2aa419540898aae 0x1d4549409180ea)) (q (w 0x251c50f409383ba 0x25e58a8c20812b 0xfdc147828b17c5 0x1ecc15d89be8133) (w 0x1d403140a58f56 0x1b02031c58500ba 0x203406c887713ba 0xcbc20740ab932a))) (q (q (w 0x8543538722815b 0x2fb44be40bb86aa 0xfdc04b80bb0e0e 0x7fc00086fd00ee) (w 0x46c4a387228177 0x30637688790f56 0xe64036807112a1 0x217444e818507a2)) (q (w 0x1cec38882ef12d6 0x2ec37987b10f7a 0x2641fb80970576 0x2ee00086fd00ee) (w 0x2cec0ff82ef0f61 0x170441b882d04e6 0x1d40bf811f0b7a 0x1c1598593002e))))) (q (q (q (q (w 0x3045aa89d9089a 0x25c03b85850176 0x108400086fd07ee 0x121c1c740bb8132) (w 0xd542df885907de 0x1f3c3d6811b03fe 0xfdc04b80bb0dde 0x108400086fd00ee)) (q (w 0x25431e40bb8132 0x2ec37087650dfe 0xfdc04b800100ee 0x11cc07540958132) (w 0xba41c8856b1176 0x223c42c83b70716 0x287c1aa85bd0b7e 0x1b843b787650dfe))) (q (q (w 0xa3c3ae40bb8b0a 0x2e04061c28b0183 0x1dc04a80bb0b7a 0x1bf40cd8099012e) (w 0x1dfa04ac3f70002 0xba417787211176 0x1e141c8818508e6 0x1d7c581865906aa)) (q (w 0x1b8c3bc87830e02 0x66c2df8859012a 0xfdc04c80770b0a 0x2b9204ac0010dfa) (w 0x25604a828f0516 0x192a04cc86712f9 0xa4404a40bb882a 0x3165df8764812b)))) (q (q (q (w 0x1eb204ac2830129 0x1e643d880a51472 0x36e012802a819b 0x38616081550871) (w 0x3963bf84130ef9 0x276a073ca4d0ed5 0x146c34a40e98986 0x1d0416b82b0821b)) (q (w 0x26bc24987ca8223 0x2b6c3cd411588f2 0x10a421187a90f7a 0x1ecc57986f4822f) (w 0xe2a08ec7a50fb6 0x2bc1a9412f9356 0x84c4a28b690166 0x2ce1e7837c815f))) (q (q (w 0x56e2c480030e25 0xbda0b1c3550525 0x11120b4cae515c2 0xa3400840898112) (w 0x148405d40118512 0xbbc2ca891b0c9e 0xa6c52f40bb85e2 0x4dc569873282e3)) (q (w 0x244c047417b8266 0xc0c314408f8982 0x244c56641858982 0x4045f68816831b) (w 0x6860328810832f 0x19e451181d300c5 0x75e06482fa838f 0x32408d825710c5))))))) (q (q (q (q (q (q (w 0x10244a6890283b7 0x7ee0ee82fa83cf 0x2422102c0c90471 0xfdc5be83e10cae) (w 0x30c257898a8413 0x1d6437980010ede 0x213419082cc8187 0x102a105cbdb0b82)) (q (w 0x1534474420d843a 0x30a0b9c17305a6 0x20e45ed42139542 0x8a43b742158572) (w 0x12bc2c188050002 0x2a8210ec7830e22 0x2542c34223812a 0xd5c069859c8453))) (q (q (w 0x1c4414087828463 0xfdc3d880f50202 0x1e8c40688771746 0x84c11cc095095e) (w 0x30c11c8a128427 0x19e414587dc848f 0x7ac0f187d50eba 0xcbc3e780c303a6)) (q (w 0x1f1c21d87a28493 0x4b436986f3048e 0x244c060424b865e 0x1bcc4d287a28183) (w 0x12bc12387c70722 0x1f54047821c849b 0x10241e4868911ea 0x12bc2d1869b049a)))) (q (q (q (w 0x30c12580c10fba 0x30612487cf0472 0x13d4123800308d5 0x30406181eb0982) (w 0x1f742578216843b 0x1f543e783c9108e 0x3240ce4217843a 0x91c09686f3033b)) (q (w 0x30410b840b043a 0x6140ef40c18472 0x61626081eb1576 0x77e2aa85250da5) (w 0x8e412b84e30722 0x85e06082470f8e 0x8e406081df0de5 0x1f5410b87da83bf))) (q (q (w 0x30c1238235030a 0x77a0c2c0c10de6 0x30415581851206 0x1ec40b287a2830b) (w 0x1f3c26f82470f8e 0x203431082ad0556 0x596060832f030a 0xf8c388867b0f61)) (q (w 0x1b4a0efc6f307e6 0x102c09686fd13f6 0x77c11c8165046a 0x5962c18805030a) (w 0x22da0c2ca0d0cf5 0x16343ea84c103d6 0x30c20687170fb6 0x1e8a061c4af0472))))) (q (q (q (q (w 0x101c42c8391073a 0x61433d83c90b7e 0x4ac38887cf048e 0x61611c86f30192) (w 0x30c0c284df0f61 0x30e25782ad0556 0x1bcc1a382470339 0x59406080c3068a)) (q (w 0x95c27140c18426 0x304000876e8187 0x5962618b848183 0x23720c2c3911431) (w 0x3b41a68b790792 0x20144d581210a6e 0x168c2c1880d0d36 0x48600081850eca))) (q (q (w 0x1c620c2c61f1441 0x77e5b9819d851e 0x9b2109c0e90181 0x6de0ff823d036e) (w 0x1b2210bc0670d81 0x1db210ec7af03f6 0x1bf211ac6f1019e 0xe6c3d942398002)) (q (w 0xe341c783550dd2 0x2cfc0b781c0848f 0x21342df859b0296 0xc5c0ed416f8b82) (w 0x5b20edc0f304ae 0x5dc09985a701f2 0x2d3c0a7814b0376 0x2c840bf878f0f72)))) (q (q (q (w 0x3e6000801704d6 0xaec080807507b5 0x406886fd06aa 0x10843d68b190f86) (w 0xc01284f90412 0x5b63e68001036a 0xf8c04a80530a1d 0x16fc2cd81da80a7)) (q (w 0x4ac3868b410192 0x1e3c3dc80010ed6 0x76e43482408377 0x17143e181510576) (w 0x143c1c880d1019e 0x43b582570376 0x162460c86ef012a 0x6d43bf816d1752))) (q (q (w 0x9f458641bb8f9a 0x3e20ddc1bb04fe 0x177c3fe80f984a2 0x31c03a80c90416) (w 0x4b4377870d0d9e 0x43b581b50256 0xa0c3bf878f0f72 0x6ec265858b0fa6)) (q (w 0x70c2978342818f 0x1dac0ff8b4f0182 0x1dfc3c787b90002 0x179c06387170506) (w 0x162c3e980950996 0x3e411f40c78376 0x166c42680c70486 0x32409285bf0b82)))))) (q (q (q (q (q (w 0x43b581b500ea 0x162c3e982830efe 0x62a063c6ef0376 0x3e61e483e307e6) (w 0x9040a885c50ef9 0x288c31185f10377 0x1b8c0348257019e 0x102c19783490d86)) (q (w 0x1de400080d1012a 0x7c418c41c380a6 0x1b0c03480f88493 0x211c20182e30492) (w 0x2ea400f850f0386 0x45908095036a 0x1c7a07cc0c702fe 0x1a406080d106aa))) (q (q (w 0xd0c16f86c3112a 0xfac42384030ef2 0x70e19783c907c6 0x1de451188710cb1) (w 0x24d406780c10c1a 0x1a418d80d10dc6 0x2a8c1a583910fca 0x79c49784090d86)) (q (w 0x4ec38b832f0386 0x5fc0008b2101f2 0x3e61418095018e 0x23820e1c27f07a9) (w 0x904124c5ed0ff6 0x2cb40a884130497 0x1b7434b8b19019e 0x4001827f15c2)))) (q (q (q (w 0x9fc013424d836a 0x93c0e1824d04b3 0x4068827d018e 0x1ec59641c381f2) (w 0x2b8436e8b2b1632 0x6d401380231556 0x4068827d0722 0xa7c0e9892d01f2)) (q (w 0x70c49683d50386 0x172203dc0f904fa 0x33c12541c384fe 0x2cb436e841302a2) (w 0x412782670d2e 0x18b40568a928497 0x209c5958b2d00d2 0xa7c01181d304fa))) (q (q (w 0x13e413f80010496 0x13e42108b190006 0x6d400081c30006 0x34403d80f9018e) (w 0x9f412c407b8002 0x1b5c2c586d0815b 0x8040fc88d0849b 0x90411f814b029e)) (q (w 0x1dcc2c5876c84b3 0x1ec056425b8002 0x8432e407b81f2 0x18401980e10582) (w 0x80401188d10d86 0x90c127825104a6 0x1dec06782490482 0x1b8c0a8817f0eea))))) (q (q (q (q (w 0x5fc3be81470006 0x108458c80e501a2 0x162c3c0800309f2 0x1ec5908c19028e) (w 0x5fc0da800101f2 0x162c3e04021818e 0x77459740238f76 0x18603287d90f96)) (q (w 0x2b203dc27d004d 0xdc1d540e18506 0x44c02d836f01c6 0x2e407780a7021e) (w 0x1ff4128814111a2 0x52c2df81790266 0x16f42dc85df029e 0x32409285c10b5e))) (q (q (w 0x114c481403780ca 0x96406081df0722 0x16dc2cd8037046e 0x19409285df0b7e) (w 0x1b0c46d8c190192 0x4b42c586e30e02 0x1dd45f5801f0256 0x40708b210ef6)) (q (w 0x31c0c0817f0266 0x166c0dd401f8042 0x95c04a81250b7e 0x1b0c5d4814700ca) (w 0x6d409680250dc6 0x7c01080c702fe 0x9fc01285c8806f 0xde0108037003e)))) (q (q (q (w 0x16e37b85890de9 0x1dc42c482830ee5 0x43af8001004a 0x29c37e8036814f) (w 0x31c0bf8021003e 0x1fac501401f8002 0xde49380219016 0x29e3b985890ee1)) (q (w 0x16c17e82fb0192 0x1bda05cc001004a 0x1ff405340c78b16 0x417e805b00ca) (w 0x142c21040e1825a 0x236a071cb1916ae 0x1bf4072c2c50366 0x4095812d01b6))) (q (q (w 0xd0c11240ef8ae6 0x1f2c2c587c481f3 0x394008802a821f 0x460fa80010a72) (w 0x24006807f0115 0x6bc29c80ef0022 0x34406c802704fe 0x8ac0fa81b50002)) (q (w 0x932008c07504b6 0x7c008407f80ca 0x22e14786b48023 0x1ad2008c22b0022) (w 0x4600881ab0456 0x39600080650c11 0x1bf412781510231 0x209c3248b2d0e56)))))))) (q (q (q (q (q (w 0xa0413f829f0026 0x13e4210821b1632 0x6d400080250006 0x54a077c0110456) (w 0x2314412837907d2 0x22b42c285110d46 0xfd2089c00d083a 0x44c25f8b5f00ea)) (q (w 0x9b42fd88770c86 0x86c0a380b1016a 0x9fc0d8828d0a72 0x7d400f800107aa) (w 0x2c607780110456 0x2cb2053c001014d 0x2ef400180e3006e 0x6ac55583d5161a))) (q (q (w 0x405881d3052e 0x44115801f036a 0xde2cf80b68023 0x46115808b0021) (w 0x166c40589210479 0x9b42fc85f7109a 0x1c52045c15103fe 0x255c5a040b182b6)) (q (w 0x270406040b581e6 0x4400f80a70116 0x1d9205bc42b083a 0x1d4c10486ff07a6) (w 0xc0b6808b0ee6 0x132c00f8001016e 0x1a40c5408b8532 0x824390828d14c2)))) (q (q (q (w 0x22c0a387870d86 0x181a045c299045e 0x29c17e815100ca 0xa7a05bc02500b6) (w 0x22e00f80b70116 0x54400086fd0341 0x9fc00088271656 0x22e00f808b04fa)) (q (w 0x2de3e585890f91 0x70c5968ae11631 0x38e000827f04fa 0x2cb2077c0251225) (w 0x3bc1e9870b051a 0x1df43e182090f56 0x13e42108b190f96 0x7c00080250006))) (q (q (w 0x3be0da808b01c6 0x40c6828d0475 0x162404581b501c6 0x3cc32d411381de) (w 0x16c389811980ca 0x7c2c481130256 0x3bc0a382fd014e 0x44e0da808b01c6)) (q (w 0x4ac02d81190e29 0x411d4119814e 0x4660a381190283 0x464144828d07a9) (w 0x38c07782fd0226 0x22e00f81b50116 0xc4414f824b01a1 0x41ea8b0d0006))))) (q (q (q (q (w 0x244a077c349025a 0x41c0774113825a 0x22c0898349025a 0xa24166870a8117) (w 0x74c0f78b2d0efa 0x108458c801f0116 0x6d4000800309f2 0x7bc596827d01df)) (q (w 0x13e42108b190d42 0x7c40da80010006 0xb3437f41078116 0x2aac13e82890ebe) (w 0x74c350810702a2 0x2c6400f808b03e2 0x400184f90842 0x198423d4107836a))) (q (q (w 0x43b580e70412 0x9f43bf40e78006 0x1caa089cb0d02da 0x466009827d15a6) (w 0x1d143908569096d 0x11dc22781190bc6 0x199400184130042 0x3ba010c1bd0bb6)) (q (w 0x44c01086cd01c6 0x6f42ed866501ce 0x13e42108b19020e 0x132c0da80010006) (w 0x7c40e980b903de 0x1f42010c01f0116 0x1722071c7d30b12 0x39e010808b03de)))) (q (q (w 0xbbc19682bb01a1 0x11f406840ef8002 0x41e000840b065e 0x104c089c5190181) (w 0x34435e88e1069a 0x41c56f840d0722 0x1a4077829d07ee 0x178442c88f90c42)) (w 0x107405b880b0bba 0x74c05c80110002 0x7c417e80a7003e 0x3be01080e30116))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,16712081522),(2,15089733908562725388294),(5,12081004679),(7,12081004683),(8,128654873993263),(9,16712081627),(11,1425454),(12,1085497267535085729),(14,8634112174265723387918),(15,128651517878315),(16,9298280541963684945967),(17,138554572284005),(18,16712081569),(19,1135039059573702785),(20,1071983720074961031),(21,1135039057962737692),(24,463918595341410326),(26,614091710400100373839918563503),(27,38219077793266198979665625055636930574),(28,623994324130717185557264957612),(29,131950053294161),(30,601709892007997357694217724042),(32,71939757272713061050212525),(36,1288149352678916110),(37,1085496716772851885),(38,8892389117548708970705),(40,819740900195745819),(41,139104395944096),(42,599234918808312798646732439724),(43,1135035763588563019),(44,199566729756686),(45,138555109154840),(47,9187320821904978485377),(48,623994323835069286799552725009),(49,122607359049743),(53,1071985919098699956),(55,71335294344911141847302304),(57,1035927976699158551),(59,86),(61,1135039060043464833),(62,1135039059909247105),(63,9298239956233677561871),(64,12618608874393092939858),(65,1288149351000629262),(66,1121529913650462901),(67,1121518363744641169),(68,5050921702107968311141783144284338),(69,9298244509314482970671),(70,1080951880157102161),(71,1085470326346080416),(72,100956448244176647748976687),(73,34155954825249610090799121),(74,2072799),(75,119859250954267),(76,4243016879570331869206),(77,130857387327660),(78,69520097636370898410143791),(79,71939757254709658328088714),(82,886440030015632504590749614167),(83,138555109154870),(84,9187573047676253143212),(85,819734305609277466),(86,138554572759169),(87,1094498968896233655),(88,9298244466430375247900),(89,1010196854678500961020067512386),(90,265742617403432985),(91,1135043460975304806),(92,623994623520963620959473229866),(93,11693407051768969978620065752717767249644155453446),(94,594277110037081025294103306327),(95,391858252256043022),(96,1982578),(97,4464621029226359218201),(98,981886985562406939),(99,138547123068952),(102,886440030458426484283300257882),(104,1491030),(106,139102919458976),(109,9298280497977985343516),(110,16107659376),(111,76171292834334579537576138),(112,76171476945932660209238063),(113,1135043461243740266),(114,26391433527313),(115,9298244509315221168175),(116,1094503917571063974),(117,1058468522609770668),(119,9298244509318106849327),(120,1080983769819512859),(123,76171477202652687275352091),(124,8191309228615805313164),(126,136903694917813),(132,9187577560622870315190),(133,9150670557826466250928),(134,1103450635766685788),(135,1135039062928793702),(136,1094503917571219660),(137,124258908258418),(138,7342856267819662037427588050796586),(139,203425893269605),(141,157233853972505),(142,12618689972180458864728),(144,36057905843616694573881031557210382358),(147,70370489188366),(151,1932092624492707862),(156,75264561580639609889218736),(157,16980582641),(158,136349106503695),(159,1121530462600626337),(160,9298276008123595751580),(161,99515601338502),(163,1135043458022514746),(169,104581381672699938305441912),(171,1121529911972421813),(172,183623811121199),(176,100067236438150),(177,284753715345052498620337020950),(178,1094503917570801798),(179,9187550507135309045932),(180,1121528813870022828),(181,1819518574713471015),(183,10588822941716588077070),(184,130854434496673),(185,277330306792439746886575341625),(189,199027308847139),(194,576519582283071558),(195,10994736881380184383498),(199,1085496717980688557),(200,3408000),(203,517963988886544398),(204,837765199746654346),(205,1288149352678916118),(206,139104933011636),(209,32438411804694),(210,32342123342433154566053902),(219,777520040665255826518918438959),(220,130845172359183),(227,827011350129533536353362075728),(235,2029358046731506491409),(237,26599578080273431238328342),(239,139104933011672),(240,58829979476015),(243,1121518367771197585),(249,981870489264152590),(253,508932599234871313),(257,1135039612953878729),(258,2029358046731238055953),(259,767614104159522502347782799374),(260,136905372688544),(261,16616688732438838669024236502295650318),(262,8892402622299068825760),(264,76171476923411917253074958),(265,1058472919313989746),(266,32438948700174),(267,100065222246415),(268,819754100241834130),(270,72543592605861715365937174),(273,16980467887),(274,8191291214217295831180),(275,1135033560740143225),(276,2072814),(280,104584702257691367991099411),(282,1080963973643952151),(284,23),(291,103372308143959300899389462),(294,1135039057157431312),(298,136904030511321),(301,138554572283958),(314,9335174031210683621558),(315,1071985919098724522),(316,1080966175620202523),(322,62127104802833),(323,576529479565672540),(334,1135043460169998426),(340,623994324019996187069093912748),(351,35063091929836598069747738),(356,76171182126839188633288751),(358,2176931999321182937105),(359,12618090917005437362198),(360,1090000316467355818),(366,136903225057464),(368,481917598943272989),(382,1135043455203942416),(386,1099011914909606109),(388,183624683593798),(394,1121528813870252205),(408,1288155949748682854),(410,74962367014719950362837190),(417,14228791441),(429,8781695141208057626798),(431,12470512453668838203410),(433,12349464721),(436,136904768585912),(446,15052993570294320398402),(463,15503966254),(466,14020088512500852285469),(468,238050106269721),(473,139104865878145),(490,1135043457620213889),(502,9187564038278176047261),(523,194621209395299),(524,130307833077937),(526,15705358563),(527,16242229475),(528,16242262243),(536,138554908754132),(544,128106460790951),(545,1914086472320417806),(547,9298240006267967332527),(554,139104597401805),(559,891425031574052344718489354278),(561,596759038692839543301761269936),(563,12765664862997775466522),(574,1504258906229702670),(575,9597616150),(576,264949394910261011578374823953),(586,153825742750172195952898288657786420150278),(590,94909310753744476157894682),(591,157236001693710),(601,1071955679106138254),(602,43985162911761),(614,8966171584196136050888),(615,1058448728581857422),(619,114856808354507320143347802),(626,22951780374),(632,35063091929836598069747741),(643,981863892194385942),(644,4722848424660730306640),(646,9187573052623585460403),(649,8781713157805590659281),(655,1071984270166999249),(659,1288079527045980215),(664,132507124957357),(666,12349472913),(675,8966176092743833968815),(676,76171514204273961841959128),(677,8781708621217057087630),(679,1004401684695531662),(680,1932092074401251350),(681,9187573055923462799541),(682,122060287844497),(685,576524531696025650),(686,16309174453),(687,4722929496052166516823),(688,1414193511020322871),(697,138555110064257),(705,3539072),(711,9039994589288060379296),(712,14351864145614343323654),(714,14942159955973048975366),(715,127242025229758921382625287),(716,15089887040847405711394),(717,3449143),(720,3547451),(721,3383424),(723,14315123789751604543522),(725,14647165183078376472610),(726,73148720008353628869181578),(728,136351924822074),(737,1288079527045947421),(738,16175128798),(741,3187043),(743,9335174031211019157688),(744,8781686107067412504746),(745,576520133112717354),(748,13356005721448725102683),(751,216198623187353614),(753,16712007861),(754,252231818252861462),(757,138554572283928),(760,3547447),(767,136905507012789),(773,34760233285634986286137366),(777,12618707921701272477778),(778,463918595878346769),(780,38689795678274731679236166),(783,2744448),(784,3514703),(787,1094503917571096746),(789,1094503917571096749),(790,9298280542512569057464),(797,109420847483397314911485994),(801,3514715),(802,1288129559791099958),(804,98967590502428),(805,576524531696156754),(806,1094503917638443208),(810,931005871429744064899861381174),(812,12618090910408166268950),(818,3416427),(820,846816880043501910492797386774),(823,4243161012903637884942),(828,563012083009585200),(835,14942272563556993163270),(836,14832697501),(837,102816485294234),(839,10552654602935479500891),(843,100067639132214),(847,123623216985055448723996682),(850,157233854144537),(852,16040878255),(855,1121529362820833482),(857,1099011914909565140),(858,12081062060),(866,1288161447038025775),(878,12081004568),(879,102264245534735),(894,1490967),(907,1139547609822265504),(912,102266662387770),(917,119858848432218),(930,138550546104444),(934,1121518366966251680),(935,396364600662237198),(936,8670987650769452613770),(937,12215099446),(941,9150670557278186635437),(1010,119311240405195),(1016,1094503917638443206),(1018,1035947773545725979),(1019,576527280542253112),(1021,3481959),(1025,576522881690370096),(1026,3547423),(1028,70374851567630),(1030,3506304),(1032,211692274780913678),(1046,3481935),(1047,576517382991380494),(1049,2951812344557387202574),(1051,3416379),(1052,2580767),(1053,157236269916174),(1058,3440768),(1059,16980353224),(1060,15973687457),(1061,139102919065754),(1062,3481903),(1068,3449175),(1078,3547439),(1082,3416445),(1083,3514655),(1086,3800425643781877055505),(1087,14315123807345938333762),(1089,9187573042176412975271),(1090,1062978718233223343),(1091,2176963526167573512214),(1093,1094504467595583658),(1095,3416411),(1096,8966135548799832473746),(1103,43985162911758),(1110,9150670558927857172656),(1111,1035930179346415643),(1114,8590114830),(1116,3481969),(1118,1135039063399211180),(1119,1414189110826229786),(1121,3449203),(1125,16624574905800796888285198),(1127,2028404384168011861222355525255174),(1129,3416435),(1130,3481963),(1133,8855274904080005603375),(1135,19193315345),(1136,13208332681419566800943),(1138,1071985919098216587),(1141,130853629173902),(1142,1414193508872806426),(1143,71939609680754869359984774),(1148,3449191),(1152,133605831123122),(1153,16711885004),(1156,14832853192),(1160,111829918476942290041921591),(1161,12148146336),(1162,1080963428049485968),(1163,98417969029258),(1164,2028404386284037923462673126735878),(1165,247615514018863101733507317766),(1167,16174973137),(1169,122060287877280),(1174,12349448352),(1178,1139547611231781084),(1179,29922832695026112912244742),(1182,7708172398800220013494626989596701),(1183,819750799357165583),(1189,282281160218219458583758716934),(1191,563016481593032760),(1192,2028466291749516060052333485178886),(1194,1085498363892015185),(1196,391845605993062425),(1200,1414162722278776874),(1204,62127373238289),(1209,3473536),(1214,157234122432534),(1216,8590319642),(1218,136903694680181),(1220,8590319638),(1223,8781713157805590659276),(1226,8590147606),(1231,70374851567638),(1232,576509136654090295),(1233,576517383058546710),(1235,8781717661405217898669),(1236,16175161566),(1237,3514711),(1238,1540279456911474743),(1240,157236001693722),(1241,576491542320398358),(1242,4722911466257004249113),(1243,6715407572583371096198),(1244,563012083009781840),(1245,1071955679173271724),(1247,13208413754460270772294),(1249,1085464278964977830),(1252,981896882577539271),(1253,15772475614),(1257,74962256325246109491986630),(1258,172629432950826),(1266,136905573990561),(1272,576519582283071502),(1277,8590114833),(1278,222108463186019),(1284,2028456387322249135360833805762570),(1287,1085498367650988208),(1289,15503966383),(1291,12507189738243388162054),(1292,4722911482202137485337),(1297,1504261105521393678),(1298,1540347076943732758),(1303,8590147601),(1304,2028466291749552949036331521163270),(1305,247615514129584100224161562642),(1306,1558314196654506013),(1320,9187564034978836054176),(1321,1085489570752659616),(1323,113652604392412726822567977),(1325,76171477315286115515269330),(1331,100957481266341228285886534),(1332,183632065593358),(1333,1071983720075436198),(1334,2028448957264014187361744988528646),(1348,8892375605650314936494),(1349,1558304301117038618),(1352,981901281160921287),(1354,56221839824645732097507474),(1357,136355549880529),(1361,131955691233424),(1366,837769596718465051),(1368,1612345848116207654),(1370,1135033558256771143),(1372,9298276032309361516649),(1380,9150639029324163661929),(1381,1071955679240380558),(1386,15503941807),(1392,15235186860),(1394,12081004711),(1398,9150566931049000927325),(1399,9150404784419448447030),(1400,9150675031733708955702),(1402,136351656386614),(1403,136903694680245),(1409,103367622207080622914215958),(1411,4192710258614144095408718211193115768867061794),(1412,11437499272096421175318),(1414,128654941454442),(1416,12081004715),(1422,1085466478055383212),(1423,450583),(1424,8633913996085943459883),(1427,12482723863),(1428,100953939833753197487767566),(1435,9150620988537844391975),(1438,1504258906229653551),(1439,1396163716999208998),(1440,1288061932712206361),(1442,19193520150),(1455,1085498367919128721),(1457,999917875270754449),(1458,265735469504053262),(1459,14698127514),(1460,1094498968896159890),(1461,1396207697397170198),(1465,136905506881717),(1468,120960977617050),(1470,1121528813266370720),(1478,139103053684881),(1484,130853494702126),(1485,136905372786861),(1487,35063091929836597465554958),(1499,119858981978135),(1502,16443138220),(1504,4496506894),(1508,13208337187767973240879),(1511,131953476337776),(1514,8707921672963121168558),(1516,74962367014719950362878150),(1517,157234122432526),(1521,133605293981868),(1522,16309305525),(1526,1292596318933803034),(1528,837755302261776400),(1532,1117012566838542363),(1543,76473450479738993033724076),(1554,1090000315997306989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2484265 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2414e80f71515 0x47a07bc3c91212 0x41e053810101b2 0x13b426684211511) (w 0xa741fb840b14a6 0x21dc07b80d1020e 0x6fc2ed85e1111e 0x2e40da800100d2)) (q (w 0x7c417e801f03a6 0x39c0a380e30116 0x8607782030042 0x1b7202cc05908f1) (w 0x1d40798b650192 0x192439080010d2e 0xa0c148828f0516 0x86010808b803e))) (q (q (w 0x2e600086fd1021 0x38e3e9858b0f99 0xca423c84d10119 0x2e600f80b8811b) (w 0x1e040ff81fd1295 0x5440a7813101ba 0x39e179879104b6 0x39c13680dd0f01)) (q (w 0x38c00f847908ee 0x39e0108665106e 0x18ea06ec02101b9 0x24640ff85cb008a) (w 0x2584138826d0b4e 0x39c24c80dd0f02 0x8c00f87910fb2 0x53c0a5813101c6)))) (q (q (q (w 0x20dc010825b02a2 0x1a9412d40458cca 0x1bdc0df85e110ee 0x7c022858b03ba) (w 0x1b12022c021049a 0x176c2de81bf03ba 0x7c000824d008a 0x135c02b40458042)) (q (w 0x1194046890905de 0x199443a86210792 0x176c2f081e70bc6 0x74c0d581bf004e) (w 0x38c2b98585003e 0x1eba046c021025a 0xbbc02b80dd8b16 0x6dc3c040e781c6))) (q (q (w 0x188c26985f10b42 0x39c194883300b2 0xdec1b985150182 0x89407c832f07be) (w 0x93c03e81af03ce 0x4b4056808d053e 0x7c0a8810f008a 0x96c2b985850022)) (q (w 0x44a008c02101c6 0x1161a6841109fe 0x31a008c0110171 0x96c0008235019e) (w 0x1d4045801080b3 0x1c5c5c681e68023 0xb22046c095025a 0x161c07283f703ba))))) (q (q (q (q (w 0x4ac1268011003e 0x46010808b025a 0x1bc445f88390235 0x1e1a05cc2790f02) (w 0x2e42c586f7016a 0x9c146827f0056 0x38c12d801f1226 0x2d600880210116)) (q (w 0x8404582e101c5 0x1bda05cc0b503a6 0x1e1a063c24d03ae 0x8404580b9015a) (w 0x39e0eb86f081cb 0x162c05c80ad0f01 0x2e6010808b01ca 0x39604580210159))) (q (q (w 0x22c12d801f01cd 0x39e05a81d30042 0xfdc3d780750349 0x1e04073824d010e) (w 0x4407185730076 0x2e401580b503a6 0x46072808b0042 0x7b4072c289004d)) (q (w 0xac008858b018e 0x7c05a81d30172 0x46010808b04b6 0x7e3c0858b0f0d) (w 0x5aa010c0dd0f69 0x41408181770b2a 0x9bc1368911029e 0x17c42d088d30486)))) (q (q (q (w 0x18e43188137054e 0x7fc0b186590c16 0x4044c282be8117 0x22e12d808b0722) (w 0x8fc2f488370ac1 0x96c0ff808b049e 0x1141c7408b80b2 0x7d43fd89ab11c2)) (q (w 0x90444385ed0bde 0x222c08781510576 0x1f408081a70362 0x30402c825b049e) (w 0x2d600880210116 0x2141d1841b08d1 0x9c05cc5ff16e6 0x22c06080b5125a))) (q (q (w 0x7a045c0210022 0x4068808b015a 0x2b605c819c8117 0x1bf403a866f0439) (w 0x240c06882d102ea 0x2b406080010722 0x25438b808d0022 0x2c442d640b58116)) (q (w 0x2b405a8923001e 0x23404a89150022 0x102205ac1b50116 0x2d425489030afe) (w 0xa3c04580950022 0x1f94357408b8116 0x35404684091546 0x2b61fb80ad07c6)))))) (q (q (q (q (q (w 0xe3403484430c69 0xe4419782bb049a 0x2d6204840b03ce 0xcbc15d8069113d) (w 0xe8c2aa874d049a 0x16405a890907c2 0x272c056810f01a2 0x44000808b07ee)) (q (w 0x3ac253806e80b3 0x18b42a48267083e 0x4ec4d483f907f6 0x22e00184f90026) (w 0x2b60f784a70271 0x178c23084e900a9 0x2b4075891304fa 0x4c00884bd036a))) (q (q (w 0x2df2001c00309f2 0x164001c0030116 0xc00840138022 0xcbc04986b68007) (w 0x272c38b808d0dda 0xc37885eb012a 0x400986e101a2 0x82c13740038022)) (q (w 0x16f4371883701e6 0x1940ee849f0506 0x1b6437885eb01a2 0x1b8437286eb0d6e) (w 0x94095812d0002 0x272c00840138006 0x61c023832880ab 0x198c22f841703fe)))) (q (q (q (w 0x16ac2cc85d50ca2 0x20b412182410442 0x7640ea859b11f2 0x16fc2e087370076) (w 0x4942c585df1022 0x43c064806102a2 0x11bc011824d00fe 0x236c04e403b8022)) (q (w 0x15f44f240598002 0x22bc4b44061880a 0xba401887c50d9a 0x4427c841f091a) (w 0xc40ba80368063 0xec49a80c103fe 0x34403a80590a82 0x2792018c0010dfa))) (q (q (w 0xc4254857b1206 0x18400882830256 0x9400980550076 0xc60018541025a) (w 0x2441748c2509b1 0x444b482850646 0x774166817501e6 0x43b4875f0d82)) (q (w 0x115448181de806f 0x10ac01b40558a52 0xdc4e58768806f 0x22e4426882d00aa) (w 0xa0c3af8bdb0b82 0x1db412d86ff127e 0x440da80010062 0xc012812b025a))))) (q (q (q (q (w 0x80415e89368063 0x2fc28082f103f2 0x67c1aa8467173e 0x3f429580eb0182) (w 0x159428d84650562 0x3d41ff825b027e 0x223c095802b0042 0xfdc04185bd11a6)) (q (w 0x40688025012a 0x15614c8002806f 0x9fc29e841b17a9 0x440da8145095a) (w 0x8cc0134059855e 0x15409f803700b2 0x1fc01d808302de 0x2541fb80d104b6))) (q (q (w 0x4b401280130062 0x4400085410006 0x129414d810a8007 0x15cc20080110556) (w 0x2f940754013812a 0x4420d898f094e 0x28d438940318b0a 0xde1aa82111606)) (q (w 0xfdc2b980130061 0x5cc2f24013812a 0xd3c1758b3710fa 0x2bb407a8a35076a) (w 0x43ef87bf0e26 0x15cc265829d014e 0x2dc5e48227016e 0x139401b80c10026)))) (q (q (q (w 0x16fc447885911f2 0x4ac04182fd0b7a 0x1bf4068805b025a 0xfdc14e80a70002) (w 0x4e001809500ea 0x1bdc12b839b03b5 0x74c4aa40378b12 0x1fec0e0847d1792)) (q (w 0x18e431a886d105a 0x2ef428c403b82a2 0xcbc02584110a22 0x2cf423e88e105d2) (w 0xd341d486230cba 0xdc37a803b071e 0x29c00881510576 0x1ba01bc0750ae6))) (q (q (w 0xe440188341094a 0xee008841b07ee 0xc41a682af14b5 0x406886390716) (w 0x441fb80950ae6 0x21b42f882068063 0x12c01d80308097 0x25403a80a70ae6)) (q (w 0x1d4448b8b688063 0x5240b280070012 0xdc05b841b0062 0x437e80d1036a) (w 0x4c008858507ee 0x24b2018c003012a 0xde00083d504d2 0xdc13e8197028d))))))) (q (q (q (q (q (q (w 0x3040098075014e 0x2541fb829d0062 0x81417e40138006 0xc60e9857303e2) (w 0xc053805b1226 0xc601880a68077 0x61c48c82bd01a1 0xcbc25a8329008e)) (q (w 0xbf4053846f0002 0x4942e0882d025a 0x2dc15980e8808f 0xcc21a81610b2e) (w 0x24640608417002a 0x9f40a3817d03fe 0x194402384f5089e 0x1efc2d585990baa))) (q (q (w 0x90c12082570f2a 0x16fc099859b11f2 0x4940ec81d51022 0x81403280c90062) (w 0x12f401d812d05fa 0x42b980a700b6 0xc008846f036a 0x4ba018c28b043e)) (q (w 0x4c4e54033869a 0x7c45af40138022 0x7c41a4820c8077 0x54400980b6808f) (w 0xa2c0018031014e 0xc600183b28027 0x6d45708283181d 0x4c018828f0022)))) (q (q (q (w 0x95c10a87128063 0x3040ff892d01c2 0x1a40d3828d1116 0xec3ad814705fa) (w 0x12f40f784a704fe 0x15cc053805b07aa 0x400982690062 0x5a001c0030022)) (q (w 0x342008c0030446 0x146c2c7872b09e2 0xb7420c88470b02 0x131c2e787170182) (w 0xecc32480950452 0x40f5829b052e 0xa441478003002e 0x722008c0110516))) (q (q (w 0x3c005808d00f2 0xc00b8b1115ca 0x2e145828f0022 0xc00b8b1d0765) (w 0x44005828b051e 0xa2c14780010d2e 0xa3c14582830e42 0x3e0f5808e8017)) (q (w 0x15cc0f58913006d 0x4600180170016 0x4e00581b107a9 0x2c2018cad502a5) (w 0x2d9413680f303fe 0x16f441b812b0ae6 0x4b417e8067024a 0x4400580a7163e))))) (q (q (q (q (w 0x3043138030806f 0x90402781ff04ae 0x5740a480790486 0x5d42e889c3039a) (w 0x413e8147006e 0x5c2b984c103d6 0x223c095805b0006 0x4942df859b0b7a)) (q (w 0x2c7c09682fd00ce 0x4c008800b014e 0x642e288ac8027 0x15cc26081eb0026) (w 0x440058003002e 0x4e11985630023 0xa7c0b38b9b0ba1 0x40f584c1004a))) (q (q (w 0x660088003002e 0x5540c18bc1119d 0x17408780e3029a 0x7dc0fe84c7098a) (w 0x9c413781cb0392 0x179441b81490262 0x7c5a080f30b7a 0x67c146827f0056)) (q (w 0x93c03e85eb163e 0x96c0018017053e 0xc600580190046 0x14641a6861501a1) (w 0x2fb413780c103ea 0x4ac06d800101e6 0x20dc354810f0022 0xc00b88df0b7a)))) (q (q (q (w 0x4b4126825b163e 0xde00580190062 0x401b805f003d 0x2c00c80310022) (w 0x42e88003002e 0x38a01bc003002e 0x220c0d8888b0902 0x93409580db0046)) (q (w 0x2b540108135025a 0x7c0ff80c101a2 0x904127824302e2 0x17409285bf0b36) (w 0x96c58f8149039a 0x4400580190062 0xdc26381cb0002 0x22201dc003002e))) (q (q (w 0x10f401d8391144a 0x3440fa88590882 0x5c400f81ff0182 0x4942df859b0486) (w 0x2c7c0a481cd00ba 0x131c00881cb04b6 0xc40018017006e 0xee000800b0032)) (q (w 0x93c01d88490ac9 0x4942df859b0482 0x72c0e6814900ba 0xc458f8037098e) (w 0x96c0088003002e 0x7a018c00b0032 0x178c00840378132 0x6400581e3004e)))))) (q (q (q (q (q (w 0xee00180170062 0xa2413e80370055 0xc40f1802704b6 0x6437e8003002e) (w 0x2a201bc0010016 0xe8401b80c115aa 0xc4001801703c6 0x440a4803b087a)) (q (w 0x158c07e8430806f 0x9c03e803716e6 0xc400c800b03c6 0xde0088003002e) (w 0x6400581e300f5 0xee00180170062 0xec00f80f311d9 0x2c00c825b0182))) (q (q (w 0x2c0f180e48097 0xc00b80310032 0x16f441b804a809f 0xdc0e8805d17b6) (w 0x7c027802b098e 0x5c00580190076 0x4cc240403b8006 0x38c0ab801f12b2)) (q (w 0xacc1c580e9069a 0x3442df874f10b2 0xe4441d85eb163e 0xec56a8b730042) (w 0x131c01b81d100ba 0x8c12d80110002 0x13c01581e3004e 0x5c01881e9049a)))) (q (q (q (w 0x8600580190006 0x11a40f185e3004d 0xc4008800b0746 0x640108003002e) (w 0x9c03e80128043 0xc4010800b03c6 0x4e00c8003002e 0x4414f81a702cd)) (q (w 0x5c26081eb0026 0x6600880250006 0x7e0158959003d 0x5c14f812b00be) (w 0x34400981750006 0x2c00885eb0002 0x440d3807c8023 0xa2413e801e8023))) (q (q (w 0x4068801302ea 0x7e588800b0bd6 0x4c00580190021 0x78c00f80128017) (w 0xc00b800b03d6 0x1eca005c5830007 0x4600187d113e2 0x22d2009c003145d)) (q (w 0x154c0b440198006 0x434182401f862a 0x71c197840f0792 0x17642e9841102ea) (w 0x25cc46a882d0926 0xc4c040218006 0x263c27489b68047 0xabc0ca88e513a6))))) (q (q (q (q (w 0x83c3598143055a 0x106c2c28035045a 0xe2012c1650882 0x9e20d858517b2) (w 0x106c5f2818f17c5 0x153c4758ae48057 0x109c14340318b0a 0x12ca01ac0030852)) (q (w 0x200a01bc58503ca 0xc4c440398006 0x12e2c2809a8077 0xec00b847f0061) (w 0xc600180010dfa 0x1d14395855f1619 0xc04a83f701d6 0x156001880c809f))) (q (q (w 0xc3e680bd0fb1 0xc6133803080b3 0xff4018840114a1 0x8cc01c8bce80b7) (w 0xcbc14f81d30356 0x159422785630802 0xc602d83fd0062 0x3645db82171651)) (q (w 0x106c026864c80b7 0x2ac24f80c4809b 0x19c001880d10ee 0x17e00083f700ee) (w 0x1b2436185270d81 0x4406887700be 0x17e00183f700ee 0xff42af80210181)))) (q (q (q (w 0x18600180d10802 0x1b3c267827d1595 0x5c00786d100c2 0x10042c2805d00ea) (w 0x1b2404a86d700be 0xe4c1c5406587ee 0xebc034c0fb1236 0xca409382b5057a)) (q (w 0x216431080650656 0x1b541978845101a 0x1b2435d86cb0062 0x34436080d907ee) (w 0x100400740658006 0xc417400f80be 0xcac518832880bf 0x247c406836b0c42))) (q (q (w 0x36406b871b0ece 0x1be001832f01a6 0x246c2ad80a1023d 0xdac0608af110ee) (w 0x254448f804d101a 0x1c6c3b387730ed2 0x1bc1a2832f00be 0xbc406882bd056a)) (q (w 0x232a026c00305d6 0x1e609981350262 0x1f0203dc36b123d 0xeb403d891b006a) (w 0xaf415a812701f6 0x1bc02680790006 0x34440686210652 0xebc1c78003065e)))))))) (q (q (q (q (q (q (q (w 0x21dc310811f0652 0x1bc422880d10b2 0x194033800f002e 0x25419780d10062) (w 0x9a007c00307ee 0xd604a83f70c56 0x13600189fb00c9 0xba405d80350181)) (q (w 0xca415982b5070e 0x1dcc40686210656 0x1cc38d87670ec2 0x13406980d901ae) (w 0x194033805f001e 0x25419780d10062 0x2544034400f8006 0xbc4175811f0f72))) (q (q (w 0x288c0bd82b5057a 0x2354195832900b6 0x25cc42c88770c42 0x3c0088845101a) (w 0xc4068832f07ee 0x3e001806500ce 0x19c0078bb70031 0x3e000806507ee)) (q (w 0x193c2ca86870461 0x18c0ba85d3082e 0xa9c09b806d00e2 0x269c15440118006) (w 0xca400e82e90a26 0xcbc04a83f70b0a 0xd6001800f0692 0xaa43e285090f99)))) (q (q (q (w 0x440e981e509b6 0x168c33a832f07ee 0x190c43b884510b2 0x188401a8075002e) (w 0x2540078349101a 0x843e240118006 0xcbc04a85090f96 0x3c1a4840107fa)) (q (w 0x2b243e640218006 0x144c2488010809b 0x147c010804d0023 0xc41fb8585089e) (w 0x16e27c800f0692 0x13e41fb85850021 0x23e40dc84368023 0x1f0c42280390576))) (q (q (w 0x84008801d0f9a 0xd2419783f70b0a 0x46001805b001e 0x4400ec46d0a3d) (w 0xd241a380310b0a 0xc42364011801e 0x16e0078349068e 0x51430c82e900d5)) (q (w 0x1eb428982a90922 0x1eac15d84511372 0x1ed43d7805b0a3e 0xfdc2c280110f66) (w 0xd24018832f012a 0x29a2008c003001e 0x6a40d6806b00c6 0x161428982a9028a))))) (q (q (q (q (w 0xd24197809507ee 0x2ac43e1405f801e 0xbbc08a4065809a 0x6e401c40698006) (w 0x334034804d00ca 0xc41978585006a 0x25cc46a884511f2 0x2034310805f00b2)) (q (w 0x25400783490182 0x74026c00307ee 0xd24018858502ea 0x72032c00f068e) (w 0xd241a380310b0a 0x11c4564401d801e 0x18c0e984db0072 0x19400e8035009a))) (q (q (w 0x19d4310805f00b2 0x4406085a3101a 0xc4197809507ee 0x1dc001800f0692) (w 0xd5428e864a8023 0x26d4377401d8006 0x24040fa80010ed6 0x1f4c1a1801d0182)) (q (w 0x3c01887ad0fa2 0x2541fb80770022 0x7406040358006 0x147c01087c90f96) (w 0xcbc2c285091536 0x4400783490062 0x17c01a809500ee 0x147c05240218006)))) (q (q (q (w 0x23e401087af00b6 0xc41fb8585108a 0x1dc008800f0692 0x46001861f0006) (w 0xa1a010c0a50f31 0x185c53383090616 0xcac0218071000a 0xc4068621064e)) (q (w 0x136c0e98534806b 0x253c1278221160e 0x295c1ac80350702 0x30428e864b0a06) (w 0x23e446180210836 0x168c42286750d1a 0x1e2c39487b50f5e 0xdac20887990f66))) (q (q (w 0x3c1a480110686 0xfdc04a832f0062 0xeda010c00308de 0x8c201ac0ff05e2) (w 0x126c2ba403981f6 0x1b4002837d079e 0x1edc01c891b0652 0x30420d87c50e5e)) (q (w 0x216443b86210c86 0x2114406801d0d36 0xaec15084110b46 0x10e00182bd056a) (w 0x246c00280b30761 0x21dc3218039006a 0xd54422880d10b2 0x1cfc3e4841b0182)))))) (q (q (q (q (q (w 0xad415e80430f7e 0x1600182a10576 0xd601889d50f09 0x27543c089bf0ef9) (w 0xd400e80c10836 0x21142c188f90b42 0x122c0ba88850822 0x56400b854b117a)) (q (w 0xc9c174832b00ba 0xd0c1b58021000a 0xc400783490022 0xc2c28095065e) (w 0x5645198328800b 0xd54309403580ea 0x143ef841b0182 0x2034310884510b2))) (q (q (w 0x25400880210062 0x2ad421940218006 0x1f640108ab90f96 0x211447c8411000a) (w 0xd24008880d0c42 0xc04a8031001e 0x93c1b1400580ee 0x541cb891a8043)) (q (w 0xacc16383271342 0x11b422540158006 0x8459f8149002a 0x190c01c8035002e) (w 0x166c42c88770c42 0x20343e887330f72 0xd1c030876b108a 0x3c1a4834306d6)))) (q (q (q (w 0x10742c2832f0062 0xc03b8011000a 0x18c34f40158002 0xbcc176817506fa) (w 0x116c23a847703a6 0x124c33c887711aa 0x1eb440689731372 0x1ecc3d4878b0e52)) (q (w 0xd0c1b58411002a 0xcbc018800f0022 0xc03b800507ee 0xe424b8a6c802b) (w 0xad415e84750652 0x21dc310864311aa 0x25cc0c282ef10b2 0x1eec3e68845101a))) (q (q (w 0x543d787910e6e 0xd0c1b5841100ee 0xcbc00783490022 0x56001800507ee) (w 0xe423a806d0929 0x235415a82bd1446 0x216443b86210c86 0x21144068973030a)) (q (w 0x1ed43ec87d300ae 0x1e9c3e087430f2e 0xdac2088005002a 0x3c1a480110686) (w 0xc1fb8095065e 0x3e44580c0800b 0x302008c41b0109 0x14540604015841e))))) (q (q (q (q (w 0xd620d80c08063 0x26ca021c0030ae1 0xc4d0404d8006 0x16652d80c080af) (w 0x168a02dc7f10181 0xc3fb405f8006 0x196001884480c3 0x302034c0030321)) (q (w 0xc4ca406b9202 0x1be001893c80db 0x302039c6b30181 0x4240604079866a) (w 0x1f606f80c080f7 0x30203fc64d0181 0x2da406040839122 0x22e13a80c08113))) (q (q (w 0x7ca047c6270181 0xc4cf40918006 0x26600185068127 0x30204dc50d0181) (w 0x151c060409d97c6 0x29600189a28143 0x302053c0030abd 0xc2e940a98bfe)) (q (w 0x2b62ae80c08157 0x30201ec03d0181 0xc50c4085810a 0x2ce00188088163) (w 0x45a05ac1110181 0x13e408e40b789f2 0x2be05780c08173 0x302001c0030241)))) (q (q (q (w 0x94060401f803e 0x9e01380c0804b 0x302015c02b0181 0x1bf403640118022) (w 0xa0c4be875e8177 0x1bf437f805510ee 0x2de4076806c817b 0x240c1f0838b069a)) (q (w 0x1544d586590eca 0x2fe37e80d10722 0x1dc457780030dc1 0x26ac37e8659017e) (w 0xe4405e877300aa 0x192001c75301a2 0xc205ec65910b2 0x1bf400c403183ea))) (q (q (w 0x3060948b62817f 0xc2062c44706b5 0x154402a40318a36 0x3361c88056818f) (w 0xdb40518a1706bd 0x1c415d80a5018e 0x28e00c806d007e 0xa843c48b1f018d)) (q (w 0x43b040c7854a 0x8645de40c7818e 0xac04f40d3845a 0xab415780790602) (w 0x130c04480d300e6 0x84c0ae815f006a 0x22203cc0070012 0xd403c807b01a6))))))) (q (q (q (q (q (q (w 0x1e6109815f0012 0x23ba069c0951395 0x1e426180351426 0x22404d802481ab) (w 0x9a012c0350106 0x54008806b08c6 0xf43a880eb038a 0x2540508025001a)) (q (w 0x130c47780d5000a 0x1e4109805b006a 0x12ac02c40118002 0x3c1228bbd06d2) (w 0x130c13b82b114d6 0x15e42034015806a 0x7c0624025812a 0x54041802500b2))) (q (q (w 0x1cc006808906ce 0xac416a82d90602 0x9dc05a808f001e 0x5600880350986) (w 0x130c13b89c9011d 0xd400a82ad0022 0xb42ac8a94802b 0x9fc0898009005e)) (q (w 0x1cc54882c700fe 0x4401a8085013a 0x2454880588013 0x130c4c782ab0013) (w 0x7e0698011006a 0x130c00f82af131d 0x73c04f401f806a 0xa401784e90056)))) (q (q (q (w 0x130c163807f000e 0xabc03e82ad0022 0x5400f848301a6 0x240084007806a) (w 0x662004c00701a6 0xd6c04480af001a 0x283c03981c5177a 0xaac53582d900fa)) (q (w 0x34c00880350986 0x5400f81a90906 0xda003c009000e 0x2602e80630d16) (w 0x64c475868b0965 0x31c504400d898a 0x174076800c8023 0x127a006c49f1362))) (q (q (w 0x5602a887700ea 0xf3c20780110199 0x2f2008c3c90796 0x2c7c036401f8722) (w 0x9e063887e804b 0x1a1a014c0c70b21 0x31c051402b818e 0x184018804c805b)) (q (w 0xc60008644805f 0x10201bc3ed16f9 0x13f4097403d898a 0x33c058804d00aa) (w 0x24c3d9404184ae 0x1660118016809b 0x1b202dc0c90075 0x62400b406181f6))))) (q (q (q (q (w 0xec02e8b9880c7 0x132035c5850032 0x24a026c39b0196 0x1dc02686e90472) (w 0xec2039c3f70b62 0xe419281290022 0x1f7c39f868f027a 0x190c4d588770f66)) (q (w 0x29c4fe401180aa 0x1bdc015801d059e 0x441cd86db0dd2 0x91c01f83810036) (w 0x34437e801900da 0x234c05b800115ea 0x1402a80691356 0x13a002c3f7012a))) (q (q (w 0x8bc57b401180d6 0x6c00880d08037 0x437e80050722 0x9c24b80aa800b) (w 0x2401487d102ea 0x5c09e8071001a 0x6443b80ed01fe 0x15403680610076)) (q (w 0x32c039800115ea 0x1ecc3ef87bf0e7e 0x1dc1cd8399072a 0x272004c09507ee) (w 0x32c006c06b0036 0x112008c3f700ee 0x44004401b83ea 0x1b62004c0050722)))) (q (q (q (w 0x2bd42e180118502 0x1cc02a88770002 0x241fb86e90dce 0x437e800c8013) (w 0x141fb83910012 0x1bf40208668800b 0x2602a89ab0172 0xba006c0cb0149)) (q (w 0x7612b80550066 0xfdc03b80010011 0x343e44009800a 0xa34144804a801b) (w 0x402a88770d1e 0x1dc1fb87b3001a 0x144036400d800a 0x74013c7530eca))) (q (q (w 0x1dc006800907ee 0x2600086fd000a 0x42006c3f70dd1 0x24c03686e301ea) (w 0x3400086fd0012 0x23ac0b340098012 0x17436481e906c6 0x16c00c88df002e)) (q (w 0x2f40058765100a 0x34400480050b0a 0x3600086fd07ee 0x104400d8b6b0899) (w 0x1ac02540118b0a 0x21641c5834d015a 0x1bf4068800500ca 0x27200dc00d0002)))))) (q (q (q (q (q (w 0x2041a680ad00d6 0x344006806510b2 0xfdc00d80050dfa 0x78c01e400d8002) (w 0x2a4298809c8037 0x6a00ec58508c2 0x8e405e401b8002 0xfdc37480050dce)) (q (w 0x743784029801a 0x17c44d680110bb2 0x1bbc15989ab0cca 0x15c02a80690016) (w 0x2943768029000e 0x1bdc00086e10dfa 0x1b9c1fb80950dd2 0x160028009001a))) (q (q (w 0x1bfa004c8df0d85 0x2c7c3a9400d8ea6 0x3e248800e8023 0x2c2200ec0050b0d) (w 0x1942cd80990042 0x1b0c00f80c08043 0x5c46f80210ef2 0x1dc06c8b450336)) (q (w 0x7e002805510ee 0x10243b98555108d 0x12401883a5042e 0xc3b2875f0dfe) (w 0x21dc00f87710ea6 0x402f80550d36 0x2d141cf401f800a 0x1dc06c805510ee)))) (q (q (q (w 0x7841cf4029800a 0xa43b2875f0ed6 0x400f8007800e 0x1554484401f800a) (w 0x3b45b3402b8812 0x14096802a805f 0x5c00a80768057 0x8a019c01f15aa)) (q (w 0x1d7c3a986ff01e6 0x7c56a80170066 0x21c361401f8002 0x4ac00b88df0042) (w 0x1dc06c819b168a 0x1400f805510ee 0x1bc04687728043 0x1a6c32185a1042e))) (q (q (w 0x17c02a800b0122 0x43a986ff0eca 0x7c00080210ebe 0x1e0028001000e) (w 0x146c0ba800f0085 0xd437e807b0346 0x21d441b80f3093a 0x1bfc03a8bdb0b7a)) (q (w 0x1bf40fd400f8ebe 0x22c360876d1642 0x3c3b9808d0276 0x5c03b80150ea6) (w 0x1c00f800115aa 0x3cc00986c0801f 0xc3af86ff0056 0x1c00780290ea6))))) (q (q (q (q (w 0x9540f340038002 0x2ea003c0050056 0x8bc4dd400f81da 0x13141b181e90036) (w 0xec46f80170d86 0xc02a8877164e 0x1ba402680c28027 0x24c07887f517f2)) (q (w 0x5d4136401580da 0x7fc121814903a2 0x2c2d080650b36 0x1314006801900ba) (w 0xec036801701e6 0x1be4016400b8002 0x3cc03b8b670662 0x154036887701da))) (q (q (w 0x3600583a70006 0x2e00982390015 0x1fd4394802d00ed 0x2c001806d0126) (w 0x2e0098239001a 0x1b2006c005008d 0x43a98b1f005e 0x1c0f481408027)) (q (w 0x19c5f8812d1096 0x1324036801901da 0x4c001800b003a 0xe4412786548037) (w 0x85c015800706c6 0x1db437f803117b6 0x4c00d8b1f0ebe 0x17c346805510ee)))) (q (q (q (w 0x2c00e84c90002 0x7ac0a040078006 0x2c7c55681228017 0x2c00b803b00ea) (w 0x21dc003820900a6 0x1e009800100aa 0x21dc03688df17e1 0xc43af400b80aa)) (q (w 0x1c096800b163e 0x4c000805510ee 0x1b8c0618784800f 0xe4400a877d0f02) (w 0x21c06080770dfa 0x43a9812b000e 0x42001c0050006 0x264004400b8002))) (q (q (w 0x21dc00380030016 0x25c012400380aa 0xe00380030013 0x40018239004d) (w 0x8bc1344003800e 0xdc00081f1053e 0x1b7a002c0050256 0x2c7c00280190132)) (q (w 0xc00380010ea6 0x342608058800b 0x1c00280970006 0x1c00280088007) (w 0x1d9410b80b28013 0xc004800b8ebe 0x2a001c0070002 0x25c001812d004a))))))))) (q (q (w 0xe0008007000a 0x9ec001400584fa 0x260318002800f 0x2c42001c27f0005) (w 0x1ad2004c009000a 0x2400380050006 0x2fc03a8001001e 0x2)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h84 h94 h95 h96 h97 h107 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2484265 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1251,(R u112 Z2470 112),Z3620⟩,⟨Z363,(R u96 (R u94 Z1529 94) 96),Z2733,Z3837⟩,⟨(R u15 Z634 15),(R (R Z1900 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),Z3945⟩,⟨Z1039,Z2172,(R (R Z3224 u125 125) u128 128),Z4061⟩⟩,⟨⟨Z113,(R u18 Z1290 18),(R (R Z2539 u97 97) u114 114),Z3686⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1663 1) 34),Z2779,Z3876⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1955,Z2971,Z3986⟩,⟨(R u18 Z1083 18),(R u112 Z2261 112),Z3339,(R Z4120 u107 107)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1366 u31 31) u59 59),Z2630,Z3738⟩,⟨Z512,Z1766,(R u127 Z2841 127),Z3901⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2051 112),Z3071,Z4014⟩,⟨(R (R Z1154 u31 31) u55 55),Z2324,Z3464,Z4151⟩⟩,⟨⟨Z306,(R u96 Z1421 96),Z2678,Z3799⟩,⟨Z573,(R u98 Z1838 98),Z2888,(R Z3923 u76 76)⟩,⟨(R Z964 u84 84),Z2096,(R (R Z3119 u123 123) u128 128),Z4036⟩,⟨Z1201,(R u112 Z2357 112),Z3542,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1262,(R (R u112 Z2484 112) u128 128),Z3637⟩,⟨(R Z378 u16 16),(R u96 (R u94 Z1538 94) 96),Z2749,Z3842⟩,⟨Z664,(R u34 Z1910 34),Z2946,Z3953⟩,⟨Z1051,(R (R Z2191 u47 47) u59 59),(R u63 Z3265 63),(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3703⟩,⟨(R u65 Z440 65),(R u34 (R Z1729 u2 2) 34),Z2787,Z3883⟩,⟨(R u112 Z818 112),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2992,Z3997⟩,⟨(R u82 Z1109 82),Z2281,Z3363,Z4125⟩⟩,⟨⟨Z218,(R (R Z1390 u95 95) u123 123),(R Z2644 u123 123),Z3756⟩,⟨(R u15 Z518 15),Z1799,(R Z2855 u103 103),Z3908⟩,⟨Z917,(R u112 Z2057 112),Z3086,Z4018⟩,⟨(R Z1176 u95 95),Z2329,Z3489,Z4156⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1444 u76 76) u84 84),(R (R Z2696 u84 84) u114 114),Z3806⟩,⟨(R Z588 u16 16),Z1852,Z2898,(R Z3930 u76 76)⟩,⟨(R u18 Z971 18),(R (R Z2114 u97 97) u107 107),Z3188,Z4044⟩,⟨(R u96 Z1216 96),Z2363,Z3574,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1273,Z2488,Z3661⟩,⟨Z403,(R u96 (R u94 Z1542 94) 96),Z2753,Z3860⟩,⟨(R Z693 u16 16),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨Z1059,Z2223,Z3317,Z4095⟩⟩,⟨⟨Z139,(R u82 Z1329 82),Z2610,Z3718⟩,⟨(R u65 Z449 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z3890⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2014 39),Z2998,Z4006⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2297 u47 47) u61 61),Z3397,Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1397,Z2652,Z3774⟩,⟨(R u15 Z524 15),(R u34 Z1811 34),Z2873,Z3914⟩,⟨Z935,Z2068,(R Z3093 u59 59),Z4026⟩,⟨(R Z1181 u95 95),Z2338,Z3505,Z4160⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2707,Z3816⟩,⟨(R u15 Z620 15),(R u39 Z1867 39),(R Z2907 u128 128),(R Z3936 u76 76)⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),(R (R Z3199 u30 30) u61 61),Z4048⟩,⟨(R u96 Z1228 96),(R u112 Z2370 112),Z3579,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1282,Z2513,Z3680⟩,⟨(R u1 Z415 1),(R u96 (R u94 Z1644 94) 96),Z2762,Z3868⟩,⟨(R u94 Z700 94),(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),Z3982⟩,⟨Z1070,Z2232,Z3328,(R Z4114 u107 107)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z1344,(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨Z460,Z1754,(R Z2804 u114 114),Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2021 39),Z3007,Z4010⟩,⟨Z1135,Z2303,Z3452,Z4143⟩⟩,⟨⟨Z261,Z1410,Z2656,Z3789⟩,⟨(R u15 Z531 15),(R u98 Z1828 98),(R Z2882 u55 55),(R Z3918 u76 76)⟩,⟨Z941,Z2080,Z3112,Z4031⟩,⟨Z1188,(R Z2350 u48 48),Z3536,Z4164⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1490,(R (R Z2724 u55 55) u61 61),Z3829⟩,⟨(R u15 Z630 15),Z1886,Z2912,Z3941⟩,⟨Z1027,(R u98 Z2157 98),Z3220,Z4055⟩,⟨Z1239,(R u112 Z2462 112),Z3594,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1254,(R u112 Z2472 112),Z3632⟩,⟨Z366,(R u96 (R u94 Z1530 94) 96),Z2736,Z3839⟩,⟨Z637,(R (R Z1901 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z3947⟩,⟨Z1043,Z2174,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4062⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1296 18),(R u34 (R u18 Z2551 18) 34),Z3688⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1666 1) 34),Z2781,Z3880⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1959 39),Z2977,Z3991⟩,⟨(R u18 Z1089 18),(R u112 Z2266 112),Z3341,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1367 u31 31) u59 59),Z2633,Z3739⟩,⟨(R u15 Z513 15),Z1770,(R u127 Z2843 127),Z3902⟩,⟨(R u82 Z903 82),(R u112 Z2052 112),Z3082,Z4015⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2325 u125 125),Z3465,Z4153⟩⟩,⟨⟨(R u39 Z307 39),Z1424,Z2679,Z3800⟩,⟨Z574,(R u98 Z1839 98),Z2891,(R Z3924 u76 76)⟩,⟨(R Z965 u84 84),Z2097,(R (R Z3120 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨(R u96 Z1210 96),(R u112 Z2358 112),Z3543,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1265,(R (R u112 Z2485 112) u128 128),Z3639⟩,⟨Z400,(R u96 (R u94 Z1539 94) 96),(R Z2750 u125 125),Z3854⟩,⟨(R Z665 u79 79),(R u34 Z1911 34),Z2947,Z3955⟩,⟨Z1052,(R (R Z2193 u47 47) u59 59),(R u63 Z3266 63),Z4083⟩⟩,⟨⟨(R u65 Z128 65),(R u94 (R u82 Z1319 82) 94),Z2594,Z3704⟩,⟨(R u65 Z443 65),(R u98 Z1735 98),Z2788,Z3884⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2994,Z3998⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2283,Z3366,Z4127⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1392 u95 95) u123 123),(R Z2645 u123 123),Z3763⟩,⟨(R u15 Z519 15),(R u34 Z1800 34),Z2859,Z3910⟩,⟨Z922,(R Z2060 u103 103),Z3088,Z4020⟩,⟨(R Z1177 u95 95),Z2335,Z3491,Z4157⟩⟩,⟨⟨(R u15 Z314 15),Z1447,(R (R Z2697 u84 84) u114 114),Z3808⟩,⟨(R Z590 u16 16),(R u39 Z1854 39),Z2901,(R Z3932 u76 76)⟩,⟨(R u18 Z972 18),Z2117,Z3191,Z4045⟩,⟨(R u96 Z1217 96),(R u112 Z2367 112),Z3575,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1274,Z2499,Z3665⟩,⟨Z405,(R u94 Z1546 94),Z2755,Z3861⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3959⟩,⟨Z1064,Z2226,Z3318,Z4097⟩⟩,⟨⟨Z146,(R u94 (R u82 Z1332 82) 94),(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨(R u65 Z450 65),Z1746,Z2795,Z3891⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2015 39),Z3001,Z4007⟩,⟨(R u82 Z1121 82),(R (R Z2299 u47 47) u61 61),Z3399,Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1402,Z2653,Z3784⟩,⟨(R u15 Z525 15),(R u34 Z1813 34),Z2874,Z3915⟩,⟨Z936,Z2070,(R Z3094 u59 59),Z4028⟩,⟨Z1182,Z2339,Z3506,Z4161⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1473 u31 31) u61 61),Z2710,Z3823⟩,⟨(R u15 Z621 15),(R u39 Z1868 39),(R Z2909 u128 128),(R Z3937 u76 76)⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),(R (R Z3200 u30 30) u61 61),Z4049⟩,⟨(R Z1231 u84 84),(R u112 Z2371 112),Z3582,(R Z1231 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1283,Z2525,Z3682⟩,⟨(R u1 Z417 1),(R u96 (R u94 Z1646 94) 96),Z2767,Z3873⟩,⟨(R u15 Z735 15),(R u98 Z1943 98),Z2965,Z3983⟩,⟨Z1072,Z2233,Z3333,(R Z4116 u107 107)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z1355,Z2621,Z3733⟩,⟨Z471,(R u39 Z1763 39),(R Z2805 u114 114),Z3898⟩,⟨(R u82 (R u65 Z862 65) 82),Z2027,(R Z3015 u114 114),Z4011⟩,⟨Z1141,Z2307,Z3458,Z4145⟩⟩,⟨⟨Z262,Z1414,Z2664,Z3791⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u98 Z1829 98),(R Z2883 u55 55),(R Z3920 u76 76)⟩,⟨Z961,Z2083,Z3113,Z4032⟩,⟨Z1189,(R Z2351 u48 48),Z3538,Z4165⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3830⟩,⟨(R u15 Z631 15),Z1887,Z2920,Z3942⟩,⟨Z1033,(R u98 Z2160 98),(R u94 Z3221 94),Z4057⟩,⟨Z1241,(R u112 Z2463 112),Z3595,Z1241⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1256,(R u112 Z2474 112),Z3633⟩,⟨(R Z374 u16 16),(R u94 Z1535 94),(R Z2747 u125 125),Z3840⟩,⟨Z638,Z1905,(R (R Z2935 u59 59) u61 61),(R Z3950 u107 107)⟩,⟨Z1044,Z2179,(R u127 Z3260 127),Z4063⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1297 18),(R u34 (R u18 Z2557 18) 34),Z3691⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),Z2782,Z3881⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u39 Z1971 39),Z2978,(R Z3995 u107 107)⟩,⟨(R u82 Z1103 82),(R (R Z2273 u76 76) u107 107),Z3343,(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1369,(R Z2641 u123 123),Z3741⟩,⟨Z516,(R (R (R Z1793 u97 97) u103 103) u107 107),(R u127 Z2847 127),Z3904⟩,⟨(R u82 Z910 82),(R u112 Z2054 112),Z3083,Z4016⟩,⟨Z1156,(R Z2326 u125 125),Z3467,Z4154⟩⟩,⟨⟨(R u15 Z308 15),(R u96 Z1427 96),Z2681,Z3803⟩,⟨(R Z586 u16 16),(R u98 Z1840 98),Z2895,(R Z3926 u76 76)⟩,⟨(R Z966 u84 84),Z2109,(R (R Z3122 u123 123) u128 128),Z4040⟩,⟨Z1211,(R u112 Z2359 112),Z3553,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,(R (R u112 Z2486 112) u128 128),Z3641⟩,⟨Z401,(R u96 (R u94 Z1540 94) 96),(R Z2751 u125 125),Z3858⟩,⟨Z671,(R u34 Z1916 34),Z2948,Z3956⟩,⟨Z1053,(R (R Z2195 u47 47) u59 59),(R u63 Z3269 63),Z4091⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),Z2598,Z3706⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),Z2789,Z3885⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2995,Z4003⟩,⟨(R u82 Z1115 82),Z2285,Z3392,Z4128⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R Z2646 u123 123),Z3765⟩,⟨Z521,(R u34 Z1802 34),Z2871,Z3912⟩,⟨Z926,Z2064,Z3091,(R Z4023 u107 107)⟩,⟨(R Z1179 u95 95),Z2336,Z3495,Z4158⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2699 u84 84) u114 114),Z3809⟩,⟨Z618,(R u39 Z1855 39),Z2904,(R Z3934 u76 76)⟩,⟨(R u18 Z974 18),(R u34 Z2119 34),Z3194,Z4046⟩,⟨(R u96 Z1222 96),(R u112 Z2368 112),Z3577,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z88,Z1277,Z2511,Z3668⟩,⟨Z406,(R u94 Z1551 94),Z2756,Z3862⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3960⟩,⟨Z1065,Z2227,Z3325,Z4099⟩⟩,⟨⟨Z158,Z1341,(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨(R u65 Z452 65),(R u39 Z1751 39),Z2799,Z3892⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2017 39),Z3003,Z4008⟩,⟨Z1129,(R (R Z2300 u47 47) u61 61),Z3405,Z4132⟩⟩,⟨⟨(R u65 Z239 65),Z1403,Z2654,Z3786⟩,⟨(R u15 Z529 15),(R u98 Z1826 98),(R Z2880 u55 55),Z3916⟩,⟨Z937,Z2076,(R Z3096 u59 59),Z4029⟩,⟨Z1185,Z2348,Z3521,Z4162⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u94 Z1478 94),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R u15 Z622 15),Z1872,(R Z2910 u128 128),(R Z3938 u76 76)⟩,⟨Z1023,(R u98 Z2151 98),(R (R Z3201 u30 30) u61 61),Z4051⟩,⟨Z1235,Z2380,Z3591,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1286,(R (R Z2537 u97 97) u114 114),Z3683⟩,⟨(R u1 Z420 1),(R u96 Z1649 96),Z2768,Z3874⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1948 98),Z2966,Z3984⟩,⟨Z1074,Z2239,Z3335,(R Z4118 u107 107)⟩⟩,⟨⟨Z194,(R (R Z1363 u31 31) u59 59),Z2624,Z3735⟩,⟨Z472,(R u39 Z1764 39),(R u127 Z2834 127),Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),Z2030,(R Z3016 u114 114),Z4012⟩,⟨(R (R Z1151 u31 31) u55 55),Z2313,Z3462,Z4147⟩⟩,⟨⟨Z300,(R Z1415 u32 32),Z2665,Z3792⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),(R u98 Z1836 98),(R Z2884 u55 55),(R Z3921 u76 76)⟩,⟨Z962,Z2088,Z3117,Z4033⟩,⟨Z1192,(R Z2355 u48 48),Z3539,Z4166⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u96 (R u94 Z1527 94) 96),Z2729,Z3832⟩,⟨(R u15 Z632 15),Z1888,Z2922,Z3943⟩,⟨Z1037,(R u98 Z2163 98),(R u94 Z3222 94),Z4059⟩,⟨Z1247,(R u112 Z2466 112),Z3596,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1259,(R (R u112 Z2482 112) u128 128),Z3635⟩,⟨(R Z377 u16 16),(R u94 Z1536 94),(R Z2748 u125 125),Z3841⟩,⟨Z663,(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨Z1048,Z2185,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4064⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3697⟩,⟨Z429,(R u34 (R u1 Z1669 1) 34),Z2783,Z3882⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2990,(R Z3996 u107 107)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2276,Z3349,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1389 u95 95) u123 123),(R Z2642 u123 123),Z3745⟩,⟨(R u15 Z517 15),(R (R (R Z1794 u97 97) u103 103) u107 107),(R u127 Z2850 127),(R Z3907 u107 107)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u114 114),(R u112 Z2055 112),Z3085,Z4017⟩,⟨Z1162,(R Z2328 u125 125),Z3488,Z4155⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u96 Z1433 96),Z2690,Z3805⟩,⟨(R Z587 u16 16),(R u98 Z1841 98),Z2897,(R (R Z3929 u76 76) u107 107)⟩,⟨(R Z967 u84 84),(R (R Z2112 u97 97) u107 107),Z3177,Z4042⟩,⟨Z1212,Z2361,Z3560,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1271,(R (R u112 Z2487 112) u128 128),Z3642⟩,⟨Z402,(R u96 (R u94 Z1541 94) 96),(R Z2752 u125 125),Z3859⟩,⟨(R (R Z692 u16 16) u30 30),(R u34 Z1917 34),Z2958,Z3957⟩,⟨Z1058,(R (R Z2196 u47 47) u59 59),(R (R Z3290 u32 32) u48 48),Z4093⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u82 Z1325 82) 94),Z2604,Z3716⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),Z2793,Z3886⟩,⟨Z830,Z2011,Z2997,Z4005⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2294,Z3395,Z4129⟩⟩,⟨⟨(R u65 Z233 65),Z1394,Z2647,Z3773⟩,⟨Z522,(R u34 Z1810 34),Z2872,Z3913⟩,⟨Z934,Z2065,(R Z3092 u59 59),Z4024⟩,⟨(R Z1180 u95 95),Z2337,Z3496,Z4159⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2700,Z3810⟩,⟨(R u15 Z619 15),(R u39 Z1866 39),(R Z2906 u128 128),(R Z3935 u76 76)⟩,⟨(R u18 Z981 18),(R u34 Z2122 34),(R Z3198 u61 61),Z4047⟩,⟨(R u96 Z1223 96),(R u112 Z2369 112),Z3578,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1280,Z2512,Z3670⟩,⟨(R u1 Z414 1),(R u96 (R u94 Z1643 94) 96),Z2761,Z3866⟩,⟨(R (R Z697 u16 16) u30 30),(R u98 Z1937 98),(R Z2962 u123 123),Z3981⟩,⟨Z1069,Z2231,Z3327,Z4101⟩⟩,⟨⟨Z159,Z1343,(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨Z455,(R u39 Z1752 39),(R Z2802 u114 114),(R Z3895 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2018 39),Z3004,Z4009⟩,⟨Z1130,(R (R Z2302 u47 47) u61 61),Z3434,Z4141⟩⟩,⟨⟨Z249,Z1404,Z2655,Z3787⟩,⟨(R u15 Z530 15),(R u98 Z1827 98),(R Z2881 u55 55),Z3917⟩,⟨Z938,Z2077,Z3111,Z4030⟩,⟨Z1186,Z2349,Z3524,Z4163⟩⟩,⟨⟨Z329,(R u94 Z1479 94),(R (R Z2722 u55 55) u61 61),Z3828⟩,⟨Z628,Z1877,(R Z2911 u128 128),(R Z3939 u76 76)⟩,⟨Z1025,(R u98 Z2154 98),(R (R Z3202 u30 30) u61 61),(R Z4054 u107 107)⟩,⟨Z1236,(R u127 (R u112 Z2411 112) 127),Z3593,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1288,(R (R Z2538 u97 97) u114 114),Z3684⟩,⟨(R u1 Z421 1),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2778,Z3875⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1949 98),Z2968,Z3985⟩,⟨Z1076,Z2243,Z3337,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1364 u31 31) u59 59),Z2627,Z3737⟩,⟨(R (R Z506 u66 66) u76 76),(R u39 Z1765 39),(R u127 Z2837 127),Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2037 u48 48),(R Z3017 u114 114),Z4013⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2323 u125 125),Z3463,Z4149⟩⟩,⟨⟨(R u39 Z304 39),(R Z1416 u32 32),Z2673,Z3794⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R u98 Z1837 98),Z2886,(R Z3922 u76 76)⟩,⟨Z963,Z2089,(R (R Z3118 u123 123) u128 128),Z4034⟩,⟨Z1198,(R u112 Z2356 112),Z3540,Z4167⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u96 (R u94 Z1528 94) 96),Z2732,Z3835⟩,⟨(R u15 Z633 15),Z1898,Z2932,Z3944⟩,⟨Z1038,Z2166,(R u94 Z3223 94),Z4060⟩,⟨Z1248,(R u112 Z2468 112),Z3613,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
