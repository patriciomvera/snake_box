import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 66526426882073) (lf 9664053264)) (node (lf 9961448974183116652550) (lf 31339772796967) (lf 123709823844512) (lf 14362632278)) (node (lf 88520954929289) (lf 4362534960) (lf 63779392602162) (lf 12885737536)) (node (lf 1400995) (lf 1663175) (lf 3326211) (lf 16912449648))) (node (node (lf 4764917767) (lf 35737416622097) (lf 119311441666201) (lf 85772107743256)) (node (lf 3422740499) (lf 35737953558569) (lf 57731273482311) (lf 12214255662)) (node (lf 221203) (lf 1679561) (lf 112434528969722038816768052) (lf 917571)) (node (lf 56628003282983) (lf 102158438002440724053245970) (lf 3244331) (lf 56628003282983))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 5570650139) (lf 133051108442136)) (node (lf 954862087519248530) (lf 33539064422427) (lf 108807751488355205353373736) (lf 105565330604086)) (node (lf 86322065875085) (lf 1646665) (lf 66528305946681) (lf 138552827412566)) (node (lf 7046897705) (lf 16443416787) (lf 3293509) (lf 7046897705))) (node (node (lf 15944059559947) (lf 133603213631667) (lf 123709890928797) (lf 10469900316)) (node (lf 100615582834835) (lf 68723570860061) (lf 68727060930637) (lf 117660227125306)) (node (lf 123705863938193) (lf 12175328511995280900106) (lf 68727262117948) (lf 16242221170)) (node (lf 90068884532266470469812234) (lf 119311441748167) (lf 3342697) (lf 90068884532266470469812234)))) (node (node (node (lf 1597575) (lf 26941189316623) (lf 66526963769417) (lf 9664225296)) (node (lf 1187857) (lf 30790016974886) (lf 106994141352965631956762658) (lf 835619)) (node (lf 119307280490633) (lf 12953452704) (lf 134156727894226) (lf 136352327729216)) (node (lf 1384611) (lf 7583932433) (lf 3211543) (lf 1384611))) (node (node (lf 13355786375) (lf 62126769446957) (lf 136903762026649) (lf 100065759117336)) (node (lf 5570453523) (lf 66524279136281) (lf 57181517430822) (lf 1597486)) (node (lf 3959644179) (lf 1876173) (lf 136905641320661) (lf 16643981379)) (node (lf 56628003266567) (lf 1089987672217763986) (lf 3277107) (lf 56628003266567))) (node (node (lf 2885804043) (lf 32439284424723) (lf 5503533082) (lf 10469359644)) (node (lf 1677910023) (lf 32989308600346) (lf 128108407095464) (lf 123157516910646)) (node (lf 990879889489084564) (lf 729161) (lf 66528238829624) (lf 15033253984)) (node (lf 11879653513) (lf 14564368533) (lf 3342667) (lf 11879653513))) (node (node (lf 95118293049483) (lf 8929043885775664726162) (lf 139103053717661) (lf 376867)) (node (lf 118209782161559) (lf 68723839311917) (lf 110016824881924623227781164) (lf 12483084346)) (node (lf 123708011454617) (lf 630859) (lf 16980541676) (lf 16913309820)) (node (lf 3288703019) (lf 118761685926086) (lf 3342701) (lf 3288703019)))) (node (node (node (lf 1335443) (lf 26391433494542) (lf 103972048106303450790821912) (lf 9664503824)) (node (lf 6493974569610265067656) (lf 100617260679318) (lf 827491) (lf 917539)) (node (lf 972865490711117960) (lf 680003) (lf 2007157) (lf 15033172035)) (node (lf 1482921) (lf 1513262256455483408) (lf 3227941) (lf 1482921))) (node (node (lf 11208417415) (lf 91882494582086001678942224) (lf 136903761928345) (lf 13087473688)) (node (lf 14161207443) (lf 35737953443865) (lf 62129454243913) (lf 1876014)) (node (lf 837755303000948874) (lf 56630687899719) (lf 139104933028053) (lf 123159664394326)) (node (lf 100616656707719) (lf 6241820755) (lf 3277117) (lf 100616656707719))) (node (node (lf 11476770955) (lf 92484965266054652776169490) (lf 8389402717) (lf 10469531676)) (node (lf 3691175955) (lf 12550750362) (lf 59380809351210) (lf 12214681654)) (node (lf 1745010702) (lf 15638012103) (lf 16712106200) (lf 138553498501216)) (node (lf 1400875) (lf 1761367) (lf 3277139) (lf 1400875))) (node (node (lf 918820095555379338) (lf 4094074931) (lf 1135028616360984732) (lf 12482723875)) (node (lf 963853893275631750) (lf 95507501207548606221221916) (lf 62129722695729) (lf 136351925076026)) (node (lf 1008911880453062808) (lf 893005) (lf 139104597410012) (lf 16643981414)) (node (lf 7315267629) (lf 118211594469526) (lf 3342709) (lf 7315267629)))) (node (node (node (lf 1543626759) (lf 26941189365777) (lf 123709622509769) (lf 9664593936)) (node (lf 792721505079378056) (lf 100617260679318) (lf 1876195) (lf 16643981347)) (node (lf 3959660571) (lf 1728707) (lf 68727329415253) (lf 835651)) (node (lf 1876149) (lf 7718232147) (lf 3162407) (lf 1876149))) (node (node (lf 84122371432583) (lf 97318323159184) (lf 9150593986187708924056) (lf 15369175064)) (node (lf 86321931657363) (lf 94298575369917379513745432) (lf 66528037642313) (lf 16241279022)) (node (lf 51131384569883) (lf 14430052551) (lf 9298276040562678857908) (lf 14362165334)) (node (lf 3288670247) (lf 7852499029) (lf 3178821) (lf 3288670247))) (node (node (lf 11476885643) (lf 133602945179827) (lf 53332555767837) (lf 10469810204)) (node (lf 5838659591) (lf 35738222026781) (lf 68727060930667) (lf 138550679928886)) (node (lf 88521223381137) (lf 1044953874296258696) (lf 68727329366077) (lf 1876074)) (node (lf 58827831894059) (lf 48384350765126) (lf 3260771) (lf 58827831894059))) (node (node (lf 1140973575) (lf 7852236853) (lf 123709890961569) (lf 1597475)) (node (lf 48932092846103) (lf 35738222010417) (lf 1990771) (lf 117660629778496)) (node (lf 352291) (lf 15906480331) (lf 3227907) (lf 16643981418)) (node (lf 11611234445) (lf 53332287348809) (lf 83572547584016) (lf 11611234445))))) (node (node (node (node (lf 1138823) (lf 1062946280693907596) (lf 66526963769429) (lf 100065222246416)) (node (lf 9731956875) (lf 31339772796951) (lf 1859683) (lf 15033172003)) (node (lf 119307817394327) (lf 1581232) (lf 63228495937586) (lf 12885770304)) (node (lf 1466531) (lf 1630351) (lf 3350935) (lf 136355683172466))) (node (node (lf 4765048839) (lf 62126769446959) (lf 136903762043033) (lf 10200834072)) (node (lf 5570224147) (lf 35737953558553) (lf 56631493189671) (lf 12482723886)) (node (lf 3959644171) (lf 1745097) (lf 112434676543674628493180980) (lf 1597552)) (node (lf 56628540153895) (lf 133605092925651) (lf 3309867) (lf 56628540153895))) (node (node (lf 900812294652502150) (lf 63225610018867) (lf 6174687306) (lf 136349643374616)) (node (lf 1237015) (lf 32439015923739) (lf 136904835670185) (lf 12214362166)) (node (lf 121506572230805) (lf 598087) (lf 66527500640313) (lf 15033213024)) (node (lf 11879653543) (lf 14295916693) (lf 3342661) (lf 11879653543))) (node (node (lf 24740957921293) (lf 133602945163411) (lf 139103322218701) (lf 133051376877596)) (node (lf 118207768879251) (lf 35738221977629) (lf 68727060930605) (lf 123157785346106)) (node (lf 123708011454621) (lf 13758980235) (lf 68726725247036) (lf 16643981413)) (node (lf 102815948431499) (lf 119311441748119) (lf 3178861) (lf 102815948431499)))) (node (node (node (lf 1204363) (lf 25841409253391) (lf 53332287234073) (lf 13087408144)) (node (lf 3288473615) (lf 30790016974870) (lf 125359560868002) (lf 1335398)) (node (lf 720660063086346376) (lf 1597507) (lf 134156727894194) (lf 138551351017536)) (node (lf 1417379) (lf 7584096329) (lf 3277079) (lf 1417379))) (node (node (lf 10134610055) (lf 35737416572945) (lf 136904298930377) (lf 102264782405656)) (node (lf 12013707411) (lf 35737953542169) (lf 56631426072614) (lf 14362001454)) (node (lf 3959644171) (lf 1876181) (lf 136905641320629) (lf 16644595832)) (node (lf 56628540137479) (lf 1089988771729391762) (lf 3309875) (lf 56628540137479))) (node (node (lf 5033287691) (lf 63225878470707) (lf 1810525) (lf 100066027552796)) (node (lf 3691192343) (lf 32438948806682) (lf 59930565173323) (lf 12214640694)) (node (lf 990879889489084556) (lf 860233) (lf 66527433523256) (lf 15033303136)) (node (lf 15637815465) (lf 16443482325) (lf 3244369) (lf 15637815465))) (node (node (lf 112710479093899) (lf 8929061900174174208146) (lf 139103053652125) (lf 1335342)) (node (lf 118209782145171) (lf 68723839311901) (lf 139104127393965) (lf 12483117114)) (node (lf 123708011454609) (lf 6241755211) (lf 16980541660) (lf 868454)) (node (lf 4094009387) (lf 972895731106496662) (lf 3285391) (lf 4094009387)))) (node (node (node (lf 1597587) (lf 25841342136334) (lf 123709622509781) (lf 15369109520)) (node (lf 720655664502898824) (lf 12282380454) (lf 860261) (lf 1335408)) (node (lf 1269787) (lf 811075) (lf 68727597867123) (lf 1876035)) (node (lf 1876137) (lf 1728595) (lf 3260709) (lf 1876137))) (node (node (lf 13355901063) (lf 106114751766673) (lf 9150593986187843240136) (lf 117657945423896)) (node (lf 12013756563) (lf 66524816023593) (lf 62129454243881) (lf 835630)) (node (lf 85772310036618) (lf 56630687883271) (lf 139104933028021) (lf 14362124374)) (node (lf 92370185240710) (lf 7852433491) (lf 3309885) (lf 92370185240710))) (node (node (lf 13624254603) (lf 92487031301390908245950482) (lf 6510321693) (lf 13087506460)) (node (lf 5838659603) (lf 102816283967642) (lf 59380809154602) (lf 12214730806)) (node (lf 213014) (lf 13490512009) (lf 136905574121688) (lf 835685)) (node (lf 58827026571307) (lf 48934106587207) (lf 3211609) (lf 58827026571307))) (node (node (lf 918828892453707914) (lf 7852171315) (lf 1843297) (lf 12483584058)) (node (lf 963870385950048390) (lf 95509714816837451367415836) (lf 7584194609) (lf 138550948364346)) (node (lf 1008911880453062800) (lf 7315628109) (lf 3162371) (lf 16912449638)) (node (lf 7315365933) (lf 1777753) (lf 3252619) (lf 7315365933)))) (node (node (node (lf 2617368583) (lf 62125695688749) (lf 136904298930391) (lf 133050571571216)) (node (lf 792721505079361672) (lf 35737953558581) (lf 1908965) (lf 16644333688)) (node (lf 237595) (lf 1859779) (lf 68727329415221) (lf 1597542)) (node (lf 1026919682631073954) (lf 5839151123) (lf 3211559) (lf 1026919682631073954))) (node (node (lf 92919001325703) (lf 105564995944592) (lf 6241804363) (lf 10201382936)) (node (lf 99516339658901) (lf 1531963) (lf 66528037642281) (lf 16643981358)) (node (lf 414364153013288980) (lf 13490512007) (lf 2039929) (lf 14362214486)) (node (lf 3825541159) (lf 7852433429) (lf 3195205) (lf 3825541159))) (node (node (lf 13624369291) (lf 102816485367955) (lf 68725987057741) (lf 15369207836)) (node (lf 5838921751) (lf 68723839311931) (lf 62129722712141) (lf 105565599039546)) (node (lf 106113677893785) (lf 1663051) (lf 68726792364093) (lf 917605)) (node (lf 58827026554891) (lf 48384350765078) (lf 3309923) (lf 58827026554891))) (node (node (lf 3154255887) (lf 12148170901) (lf 15101296856) (lf 1335363)) (node (lf 88520954929301) (lf 35738154893360) (lf 64329148424243) (lf 123158187999296)) (node (lf 417827) (lf 13758980237) (lf 3260675) (lf 16912449642)) (node (lf 15906218155) (lf 66526963769431) (lf 85771570872336) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 26941189349415) (lf 53332287332377) (lf 102264245534736)) (node (lf 9731956871) (lf 31339772698647) (lf 63229100089443) (lf 1876003)) (node (lf 119307280507017) (lf 1581216) (lf 134706483716275) (lf 12885819456)) (node (lf 1859747) (lf 13557612686) (lf 3244303) (lf 138554706460786))) (node (node (lf 10134560903) (lf 62125695688721) (lf 136904298930389) (lf 10939990040)) (node (lf 3422773267) (lf 66524816023607) (lf 57181517660230) (lf 12885426222)) (node (lf 221195) (lf 1876169) (lf 112434676557187076642734132) (lf 16241279043)) (node (lf 30239724199943) (lf 133605092909203) (lf 3211569) (lf 30239724199943))) (node (node (lf 1138699) (lf 63225878454323) (lf 6174687258) (lf 138548666662936)) (node (lf 1677910035) (lf 32989308665898) (lf 136355080077512) (lf 13087719478)) (node (lf 720662262378037388) (lf 5973286983) (lf 66528238960728) (lf 15369764960)) (node (lf 11342766217) (lf 14832836821) (lf 3211591) (lf 11342766217))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 123709890863261) (lf 136349911810076)) (node (lf 100615582834823) (lf 68723839311925) (lf 110016382146554406048989228) (lf 12483076154)) (node (lf 106113677861009) (lf 112163810721930) (lf 139104664527069) (lf 16644874360)) (node (lf 94569476931722) (lf 119311441649815) (lf 3244397) (lf 94569476931722)))) (node (node (node (lf 1335435) (lf 26391433527334) (lf 66526963769369) (lf 117657408552976)) (node (lf 216182128902242312) (lf 30790016876566) (lf 1089996469384528034) (lf 868387)) (node (lf 972861642219094152) (lf 581699) (lf 134156727763122) (lf 14362001475)) (node (lf 1482915) (lf 6510157841) (lf 3178789) (lf 1482915))) (node (node (lf 11208351879) (lf 62126769446953) (lf 123709622395033) (lf 105563317338136)) (node (lf 10403111059) (lf 66524816023605) (lf 1908841) (lf 15033172014)) (node (lf 102814874558611) (lf 1026937276964864194) (lf 139104664576213) (lf 16912449603)) (node (lf 88858040197222780681601030) (lf 1744981) (lf 3211577) (lf 88858040197222780681601030))) (node (node (lf 2885902347) (lf 63225610002451) (lf 6510321749) (lf 102265050841116)) (node (lf 5838675991) (lf 12550815914) (lf 59930564976683) (lf 15369420854)) (node (lf 990878240020267148) (lf 7047159881) (lf 136905574121688) (lf 133055940280416)) (node (lf 15637749897) (lf 14832803989) (lf 3342673) (lf 15637749897))) (node (node (lf 95118293082253) (lf 1482805) (lf 1135030266232471756) (lf 12214255651)) (node (lf 118209782145159) (lf 68723570810909) (lf 130307430383788) (lf 12483166266)) (node (lf 864779649611399312) (lf 7315497035) (lf 16980476124) (lf 917606)) (node (lf 7315234859) (lf 118761685926038) (lf 3277173) (lf 7315234859)))) (node (node (node (lf 873787397950750854) (lf 1450033) (lf 136903762043093) (lf 9664512016)) (node (lf 792713258540826760) (lf 12282380438) (lf 893029) (lf 16241279011)) (node (lf 1946378259) (lf 1630403) (lf 66528306159701) (lf 1597541)) (node (lf 1482925) (lf 5839167571) (lf 3309861) (lf 1482925))) (node (node (lf 13356032135) (lf 106114751733905) (lf 8265118743802991411352) (lf 123155503644696)) (node (lf 14161240211) (lf 66524816023577) (lf 66527500755017) (lf 868398)) (node (lf 102264984453258) (lf 12027664485213765386246) (lf 9150688575524852891828) (lf 15369683030)) (node (lf 100066766635142) (lf 6241853525) (lf 3326269) (lf 100066766635142))) (node (node (lf 10403045515) (lf 92487031319405306755432466) (lf 8389369885) (lf 117658213859356)) (node (lf 47832446984211) (lf 35738222026805) (lf 58830449360938) (lf 133053121708086)) (node (lf 213006) (lf 15638143177) (lf 16712007896) (lf 1876070)) (node (lf 58827831877675) (lf 48934106587159) (lf 3318163) (lf 58827831877675))) (node (node (lf 1171471) (lf 4094107701) (lf 6510321753) (lf 12885426211)) (node (lf 1253401) (lf 95509714830349899516968988) (lf 7584161841) (lf 12885450816)) (node (lf 1335331) (lf 7315496973) (lf 3187075) (lf 917610)) (node (lf 7315234829) (lf 53332287348821) (lf 3187075) (lf 7315234829)))) (node (node (node (lf 4764852231) (lf 35737416622121) (lf 123709622509721) (lf 136349106503696)) (node (lf 1204243) (lf 31339772813337) (lf 1941733) (lf 16912449571)) (node (lf 3959660571) (lf 11953940565911115726914) (lf 68727597867093) (lf 868419)) (node (lf 1368103) (lf 63227757748243) (lf 3309863) (lf 1368103))) (node (node (lf 110511187370119) (lf 105564995911824) (lf 6241804315) (lf 10201415704)) (node (lf 117108525703317) (lf 33539064487979) (lf 108807456308923179341512744) (lf 16912449582)) (node (lf 414364153013288972) (lf 14430036103) (lf 66528306077785) (lf 133055269191766)) (node (lf 3825606697) (lf 14564368595) (lf 3227973) (lf 3825606697))) (node (node (lf 13624500363) (lf 133603213615283) (lf 68725987057693) (lf 10469818396)) (node (lf 47832446984199) (lf 68723570860085) (lf 62129722712109) (lf 12482797626)) (node (lf 123705863938201) (lf 7181279307) (lf 68727262249052) (lf 1876080)) (node (lf 58827831861259) (lf 48384350666774) (lf 3178857) (lf 58827831861259))) (node (node (lf 3154239499) (lf 16443154611) (lf 15101296800) (lf 1597603)) (node (lf 84122774184073) (lf 4362567736) (lf 63779392733266) (lf 12885729344)) (node (lf 811043) (lf 15906611405) (lf 3285391) (lf 16241279088)) (node (lf 11879686285) (lf 53332287348761) (lf 9663963152) (lf 11879686285))))) (node (node (node (node (lf 1335431) (lf 26941189349391) (lf 66526426865689) (lf 105562780467216)) (node (lf 79174434898054) (lf 30239992635415) (lf 106993846205060452603936802) (lf 1335397)) (node (lf 119307817394325) (lf 12953452704) (lf 134706483585203) (lf 133053792796736)) (node (lf 10773348927599370633250) (lf 7584096333) (lf 3326223) (lf 138555109113976))) (node (node (lf 11208302727) (lf 35737416605713) (lf 123709622493337) (lf 10200924184)) (node (lf 5570256915) (lf 66524279136297) (lf 57181517660198) (lf 548910)) (node (lf 483355) (lf 1745101) (lf 139104933028083) (lf 16241942642)) (node (lf 56628540203047) (lf 963886882651390098) (lf 3162419) (lf 56628540203047))) (node (node (lf 1812062219) (lf 63225475784723) (lf 6174621722) (lf 10469269532)) (node (lf 47830433718291) (lf 32989308665882) (lf 136355080077480) (lf 117659958689846)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 66528238960696) (lf 15033221216)) (node (lf 15637749927) (lf 16443449557) (lf 3342663) (lf 15637749927))) (node (node (lf 112709673787531) (lf 6863008549520194945170) (lf 139103322218653) (lf 138548935098396)) (node (lf 118207768879239) (lf 35738221912093) (lf 110016824868412175078228012) (lf 15369453626)) (node (lf 123705863905425) (lf 1679437) (lf 139104597410012) (lf 16912449637)) (node (lf 1417261) (lf 118211661586583) (lf 3309933) (lf 1417261)))) (node (node (node (lf 1597579) (lf 26391433527310) (lf 66526426767385) (lf 123154966773776)) (node (lf 79724190736521) (lf 30239925518358) (lf 1876069) (lf 1335402)) (node (lf 972865490711134344) (lf 614467) (lf 133605831098546) (lf 14362894422)) (node (lf 1417385) (lf 7584096273) (lf 3195173) (lf 1417385))) (node (node (lf 13355835527) (lf 62126769446929) (lf 136904298930329) (lf 10201096216)) (node (lf 12013723795) (lf 66524279119897) (lf 66528037642343) (lf 827438)) (node (lf 102814874558603) (lf 1630279) (lf 139104664576181) (lf 16913031292)) (node (lf 88859811120682653817520134) (lf 5973385299) (lf 3277113) (lf 88859811120682653817520134))) (node (node (lf 5033385995) (lf 63225878437907) (lf 6510321741) (lf 105563585773596)) (node (lf 47832447000599) (lf 12550815898) (lf 59380809351242) (lf 12214648886)) (node (lf 1812127759) (lf 14564270279) (lf 16712106216) (lf 136354475212896)) (node (lf 1044931881915957384) (lf 16443416725) (lf 3162451) (lf 1044931881915957384))) (node (node (lf 112710479126669) (lf 3825639475) (lf 1008927826794610844) (lf 12215148598)) (node (lf 819738705199775878) (lf 68723570745373) (lf 7584194665) (lf 133053390143546)) (node (lf 1008894837687255184) (lf 761933) (lf 139104597410012) (lf 16241279078)) (node (lf 4094042157) (lf 118761685827734) (lf 3309941) (lf 4094042157)))) (node (node (node (lf 1105927) (lf 35737416622125) (lf 119311441764505) (lf 9664544784)) (node (lf 792721505079378060) (lf 12282282134) (lf 958565) (lf 16241680498)) (node (lf 1946378251) (lf 1663171) (lf 66528306159669) (lf 1876163)) (node (lf 1876141) (lf 63227623530515) (lf 3326245) (lf 1876141))) (node (node (lf 7305658333200028598407) (lf 105564995944616) (lf 9150562459341049888920) (lf 10201374744)) (node (lf 14161436819) (lf 66524279021593) (lf 66527500754985) (lf 917550)) (node (lf 1286173) (lf 12027736542807803314182) (lf 9298262528114529304756) (lf 14362132566)) (node (lf 1384489) (lf 7852466261) (lf 3350935) (lf 1384489))) (node (node (lf 11476787339) (lf 102816619602099) (lf 68725987057749) (lf 123155772080156)) (node (lf 3691175943) (lf 35738222026797) (lf 1941613) (lf 136351656640566)) (node (lf 180238) (lf 14564270217) (lf 2072701) (lf 868453)) (node (lf 32438747488267) (lf 47834326425623) (lf 3162467) (lf 32438747488267))) (node (node (lf 1140973579) (lf 7852204085) (lf 6510313560) (lf 12886237248)) (node (lf 31337759301641) (lf 1581121) (lf 62129655578672) (lf 13087801408)) (node (lf 319523) (lf 14832738507) (lf 3195139) (lf 16241279082)) (node (lf 11879686315) (lf 66526426882133) (lf 3219847) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 62125695688745) (lf 136903762043081) (lf 138548129792016)) (node (lf 1812127763) (lf 66524279136309) (lf 2007269) (lf 16912769148)) (node (lf 3959644179) (lf 1679555) (lf 68727597867061) (lf 1597546)) (node (lf 30239724216359) (lf 7718199315) (lf 3162411) (lf 30239724216359))) (node (node (lf 92919001391241) (lf 1466419) (lf 6241738779) (lf 10201464856)) (node (lf 954862087250813074) (lf 33539064487963) (lf 108807751456828358694338600) (lf 102266795671606)) (node (lf 121506840682651) (lf 963880284776317062) (lf 66528306077753) (lf 136353804124246)) (node (lf 7046832169) (lf 14832804051) (lf 3260741) (lf 7046832169))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 139103322218709) (lf 10469851164)) (node (lf 84023517546404981246148614) (lf 68723570860077) (lf 68726792478765) (lf 13087752250)) (node (lf 106113677893777) (lf 7181262859) (lf 68727262249020) (lf 16241279077)) (node (lf 90068884478223274941366282) (lf 47834259308566) (lf 3260777) (lf 90068884478223274941366282))) (node (node (lf 3154239495) (lf 1499191) (lf 15101264032) (lf 14362001443)) (node (lf 119307280507029) (lf 4362567728) (lf 63779392733234) (lf 15369502784)) (node (lf 1368227) (lf 14832738445) (lf 3293443) (lf 16643981424)) (node (lf 15906250925) (lf 66526426882121) (lf 10939924496) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2630782250d59 0x1a92273c49509cd 0x181a3c5c225045e 0x1e2e3c586010446) (w 0x1e3618683130949 0x1e3e0bb817d094d 0x1d3a3c8c07b041d 0x18ea3c9c747095e)) (q (w 0x1e5e2578795881a 0x1dfc3a5840d0c7d 0x1e6e09381528f33 0x1e543a3479d8de2) (w 0x44c16747958ee2 0x1086210832c8f3f 0x18523d0c4af0a89 0x16523d1c76d071e))) (q (q (w 0xc740c385c10baa 0x1e9e1c786168f4b 0x18723d4c1a70419 0x98414a47ab871e) (w 0x1ebe13082cc8f5b 0x19823d8c2230601 0x36c3cd47b388a6 0x1ede16c86608f6b)) (q (w 0xa623dcc0c30529 0xe3c30347bb833a 0x1efe09381548f7b 0x523e0c1d9041d) (w 0x169a3e1c18304ca 0x61c129858d0bea 0x1f1615282888b4f 0x13da17dc2db05f5)))) (q (q (q (w 0x55a3e3c21f0976 0x57437d47c98196 0x17cc2de47cb82b6 0x1f3e21185548f9b) (w 0x1f4638786810029 0x1f4e34f872f0029 0x19de37b86770029 0x19ce36f86730029)) (q (w 0xcb43eac46308f9 0x1f5e23f842d084e 0x1f66231845f0659 0xb1a210c4170841) (w 0x127c2b347db847e 0x19bc00a47dd893a 0xa9439f466f8d8a 0x1b5a3efc6f90d8e))) (q (q (w 0x1f8636486c707f6 0x66a3f1c4230aa1 0xa943a747e5838e 0x16a23f3c6c90df6) (w 0x15f62c982550afa 0x1a0639a86810335 0x15a23f4c5b90639 0x66a3f5c49d093e)) (q (w 0x165a34fc7690d3e 0x15422c1c1870b06 0x7dc16645978a4e 0x14ac3f247ed8606) (w 0x5fc2a88555093e 0x126424f850a8fcb 0xb3c02c82cc8fdf 0x5fc0c182988fe3))))) (q (q (q (q (w 0xc5418c83f08fe7 0x1fde293850a8feb 0xcfa3fcc1690609 0xb64333433f862a) (w 0xbac17f47fb85b6 0x1ba416c865c8ffb 0x200625784a88fff 0x19ae33586a90029)) (q (w 0x1fce3fa87f30029 0x302401c4850e91 0x46c32b40c184f6 0x126424f8508900b) (w 0x6ce0bf81b2900f 0x202637481190cb9 0x153a405c2570599 0xa52406c49b093e))) (q (q (w 0x2046070880f84be 0x204e35583fb0d75 0x205632b84550ea1 0xb8440bc1d90591) (w 0x206e11083009033 0xfae18a831907d5 0x15ca40ec38f0e75 0x42c6881f8bea)) (q (w 0x74c0ed8821830e 0x20960ec82129047 0x209e3bc82a50e05 0xa42414c35b099d) (w 0x15cc0004291847e 0x7dc18145738aea 0x20ae28985008aeb 0x20b615182a50c85)))) (q (q (q (w 0x20be37881d90d75 0x20c635082a50d49 0x1582419c1a70425 0x69c25548358a26) (w 0x61424c848c906f 0x20e61528300891b 0xbf241dc4af0a95 0x14442b5483d85b2)) (q (w 0x21061c7863e907f 0x1832421c24b0a05 0xf1c29a4845871e 0x212603d860e908f) (w 0x1352425c44b107d 0x17d42e7484d890a 0x14c42b545cf8b72 0x1adc1108618909f))) (q (q (w 0x2142429c22310a3 0x13642b148518f16 0x215e154870890ab 0x106442cc33907dd) (w 0xef41df847a90b7 0x217e170864e90bb 0xe12430c3c50659 0xcb2431c02d006a)) (q (w 0x1b02432c4130832 0xfc2433c2a9052e 0x10ac1964869867a 0x21b60ec86da90d7) (w 0x1522437c3bf0659 0x63c11d48718802 0x8fc169423b847a 0x1c042428702847b)))))) (q (q (q (q (q (w 0x12b4288854c90e7 0x18c4312801490eb 0x440f85b88c4b 0x92441045b9863a) (w 0x62400a481f8482 0x21de241850a8313 0xcb41e384ed0acd 0x21ee08e865490f3)) (q (w 0x21f635082a30c4d 0x1422245c4990915 0x1ec301487f8796 0x1af2441c6a11103) (w 0x15f40c348858ad6 0x221e1bf80948afb 0xeec1ba81f50f49 0x15842b182ad0566))) (q (q (w 0x4ee17e813b027a 0x143a09ec0cd02a5 0x5ac23e41f584c2 0xeee289854886eb) (w 0x4ea444c4510885 0xfb209dc2eb0236 0x141c29a488b8836 0x1364267488d84fa)) (q (w 0xa41a98042911f 0x22460ad83048053 0x172a449c127088d 0x172e1c8831d0f9a) (w 0xe6e1cd83950b71 0x1f3621684270659 0x54a435c42510d5 0x16dc2e448958232)))) (q (q (q (w 0xd8600083610b02 0x54a2e4c2610a15 0x114c23b48978236 0x226e06d81529133) (w 0x11da44ec2350611 0x70c0d9489f8896 0x228e03a81569143 0x11da452c45d08ed)) (q (w 0x170c18e48a788a2 0x22a625784a48b87 0x5a43eb48ab8d6e 0xf1c1e5847a8faf) (w 0x22be0b3847e915b 0x22c606782a90515 0x22ce1f4803307d9 0x11ea45ac2e1058d))) (q (q (w 0xfcc2aa48b787e6 0x22ee1f984769173 0x6ca45ec41b0aa1 0x22fe14982950062) (w 0x1542460c1270595 0x2c414a48c3877a 0x16f62de831c918b 0xa2a463c35b0885)) (q (w 0x49c16448c981b6 0xaa40b486269197 0x159a418c6a11062 0x71c26448cd8a4e) (w 0x23460728294919f 0x15a2469c0c302ad 0x170418e48d58a4e 0x143c13e85388b83))))) (q (q (q (q (w 0xfcc2a848d78a12 0x173e2e7831c91b3 0x154246dc4290aa1 0x1e8435b48dd878a) (w 0x22ae45586b291bf 0x11fa46fc8df0d65 0x159a470c47d078a 0x46c22248e38fb2)) (q (w 0x1194324844b11cb 0x23a6151830091cf 0xa4a475c8df0d75 0x1232476c2950062) (w 0x2ac060448d8636 0x122e0c2848a8183 0xe9a135c18304d5 0x127c29a43a78632))) (q (q (w 0x14de24f85368a6b 0xea2134c18304d1 0x6040f243a98632 0xeae18c83aa83cb) (w 0x14e2133c18304cd 0xc5c1b24539893e 0x13b624e84ec86cb 0x1312263c49b098d)) (q (w 0x126c26444c58936 0x214617b88508993 0x211a0dac17f0369 0x127c4464847893e) (w 0x77e0bc81de911b 0x148a25ec4930979 0x5e40f04523892e 0x12fe24984be83c3)))) (q (q (q (w 0x1492260c4930981 0x125c2904525892e 0x9560bd82548a43 0x942129c17b04a5) (w 0x5dc0d6425182f6 0x13a624a84e8835b 0xe82272c49509c9 0x5dc0d743a18622)) (q (w 0xcde1868336835f 0x122219ac30d0669 0x5f4243448982fa 0x169e0bd85a6890f) (w 0xd82433c2b510cd 0x5e44114361861e 0xe6e188839a9047 0x22bfc57f0001))) (q (q (w 0x15dc00045818b02 0x15e62bc80008aef 0x61a000c57b0001 0x163c0c3457b8b1a) (w 0x163e2c881868b1b 0x61a2c8c593030d 0x16ec18e41878b2a 0xc762df831c8b27)) (q (w 0x16622cac5f50bad 0x17d42cf45998bea 0x15de2fb85768b3f 0x164a2c6c5f70b19) (w 0x17cc2bc45938bee 0x163e2f9858e8af3 0x17622ddc5f30b79 0x17ac2ef45bd8bd6))))))) (q (q (q (q (q (q (w 0x62f580008b7f 0xc722c8c5eb0b21 0x17542bf431d8bd6 0x17062ea85c08aff) (w 0x16d22c3c5b70b0d 0x16dc2c045b58b6e 0x5fe0bf80148b03 0x520c6c18d0029)) (q (w 0x5d400a4185830a 0x6060c0801482eb 0x520c1c1830029 0x19ec00a418b8316) (w 0x175634380148b6f 0x522ebc68b0029 0x1a4c00a45d98d2e 0x17ae34d80148bbf))) (q (q (w 0x522f9c68f0029 0x1c0cd40158bfe 0x36006819a800f 0x66a008c0110335) (w 0xc4c244419b8cfa 0x121e18984868913 0x121a244c4910911 0xc6c24544878922)) (q (w 0x17de1e0888c8beb 0x5d20c2c31b0309 0xc2c2db41758cf2 0x16de38a85d48617) (w 0x175a0cdc7170335 0x1c9c2ec45d58e36 0x176639185de8baf 0x17ca2efc72b0bd5)))) (q (q (q (w 0x182c00a45eb8e3e 0xffc1fb85c0802b 0x17fe08e88b48be7 0x182e354848b0a11) (w 0x1aa4358832d115a 0x19f617c85468cf7 0x19ea343c4f70abe 0x1aa4358832d10ba)) (q (w 0x1a2e01381b28cf7 0x1a3e00680070305 0x189c349c1270279 0x1924232847d02ba) (w 0x119423e46978bfe 0x11f234dc5ff0c92 0x32c14547178896 0x1a8442ec2a90e37))) (q (q (w 0x1af2446c23f04c2 0x2234351869b0faa 0x8fc23f841d0c4e 0x1a6e19380b7074e) (w 0x1f561c988e708f5 0x20c635088310e35 0x1d4446c35b0709 0x49c0aa8449115b)) (q (w 0x8fc41882610d46 0x1f541f0841d0c4e 0x142c05b83a70d36 0x19ec19386a90916) (w 0xf8635d860b0726 0xf6c06782950d41 0xe9c31380b1016e 0xfcc20d842f0d56))))) (q (q (q (q (w 0xf8430583930aa2 0x142a1f0c67b064e 0x11ea305c3a7016e 0xc9c35888d708c6) (w 0x1f561a487a48d37 0x19ec354848b0d35 0x20c615a83008d37 0x144445ac3f311bd)) (q (w 0x1a6e1f0869b0d76 0x235e25a84b70f49 0x1574473c4d90d6d 0x1af428886b50896) (w 0x11ec1f0869b0a4e 0xd7c26f84ce91df 0xcc42e0839b030e 0x6ec14e81ab0946))) (q (q (w 0xa2c14783dd072a 0x98435080cf07b6 0x1aac31386970d46 0x23bc1f9841b085e) (w 0x1a9c357850f047e 0x1acc354848b0cd2 0x1af435a867b06ce 0xe561f0869b0a4e)) (q (w 0x119432482e10ac1 0x1640f2439b8896 0xb3c166819509bf 0x1aa435887d90a72) (w 0xe6e1cd86a28d2f 0x1aa43ec86bd0d2e 0x141c28883270d62 0x19ec1f0839508f6)))) (q (q (q (w 0xe4c3cf84448d2f 0x11ec35e839b0896 0x144433d86970a4e 0xe6e1f083950a0e) (w 0x14441cd88b50d75 0x2314350469787c2 0xe9c31383db019e 0x1a5c20d842f0d56)) (q (w 0xe4c283839b07e6 0xf8433d8327072a 0xe6e2bf85aa872b 0xf8616c8119058d) (w 0x226a33dc0cd07b5 0xefc43f46978236 0x142c1e0850e8d37 0x1ad444786b690ff))) (q (q (w 0x23be1748582916b 0x11f2478c0b1074d 0x160a479c46502c2 0xe4c28648f5837e) (w 0x23de03a81548a1b 0x192447cc11b0279 0x23ee0b481630c4e 0x1ada43bc23f10ed)) (q (w 0x55a47ec6b510aa 0x214417f48ff81b6 0x240e1bc856c9203 0xb3a482c1c30525) (w 0xe64222490784c2 0x1ad424288aa9213 0x242435583e9065e 0xefc1e2844b0236)))))) (q (q (q (q (q (w 0xe5435c84610c92 0x1acc35486b1065a 0xe64472490b8d76 0xf2c46e490d8d56) (w 0x242c35486b1065a 0x242e10a830891bb 0x15842ff84fb0889 0x244646e8480921f)) (q (w 0x1ee2489c2150605 0xfcc33d4915847e 0x24661548548922f 0x1aac48bc399122d) (w 0x109c31383950d72 0x1ac419689110826 0xad41dd49118d52 0x247646e847a9237))) (q (q (w 0x23ec352891b1109 0x109c1e386ab0c4e 0x244448e83f30826 0x237435486b1065a) (w 0x109e1ca86b90d76 0x221627184e10f49 0x55a46ec5310aa1 0x171c19b4911819a)) (q (w 0x109448e43378b02 0x1aa4358832d084e 0x171e1c983ec884f 0x243e22a811d121d) (w 0x246e08d84550889 0x189a462c0b71189 0x574352878b1062 0xb3a418c16102c6)))) (q (q (q (w 0x173c1d0491d847e 0x247e225856c8b9f 0x12f2490c43b09f9 0x11ac19644bd8382) (w 0x24962b6892388d2 0x1ac4354811b0c92 0x24a62c185e8924f 0xfcc495c4770d59)) (q (w 0x24be26c855c925b 0xfbc1f480b10751 0x13962f284e49263 0x24ce2a582770a45) (w 0x24d629683a30a11 0xfba499c9330a89 0x14bc285493781d2 0x24ee15981869273))) (q (q (w 0x12f62a284bd0a91 0xc1a49ec28304a1 0xdec049493f82be 0x250e06181529283) (w 0xdae1b9836b099d 0x24ba4a2c5830bc1 0x30408649478a26 0x15ac28382ce9293)) (q (w 0x253609782d09297 0x253e07380e30cd5 0xbfa4a8c16308f9 0x15042b0495385b6) (w 0x4ee22a813a92ab 0x14024abc0c30b8d 0xa4a4acc23f0726 0x30c3d6495b84c2))))) (q (q (q (q (w 0x46c34b81530d42 0x257641f85488d2f 0x77a4afc5830be1 0xcb22d0c58f0b42) (w 0xcb220ac41f082a 0x1542214c4310852 0xb6c17e44318a6e 0x258e299854e92c3)) (q (w 0x9a24b2c5330ad5 0x259e16682d10166 0x54a4b4c257059d 0xfc087496b8226) (w 0xc8c193842692db 0x13240c88536884f 0x133c26b891e92df 0x25c61cc867a923f))) (q (q (w 0x106c21786ab0c4e 0x25d6295855092e7 0x54a4bbc44b0ad5 0xb9417e49798196) (w 0x182e305850892f7 0x243a4bec261117d 0x72c264490f85c2 0xcbc24284a492ff)) (q (w 0x260e0dc87a49303 0xda40f585190a36 0x13442ae84f70716 0x121426c88b5094e) (w 0x1ad435986b711fa 0x1ae433486a70d5e 0x16342d24985895a 0x261435e42318462)))) (q (q (q (w 0x157447386b48b4b 0x16942a685110d7a 0x129425685548b4b 0x121446e8931065e) (w 0x169435c86b50d66 0x214041866a8b4b 0x24b42d286ac8cd7 0x12b419984a48b4b)) (q (w 0x1444052854d0ae6 0xcce24284fd0a06 0x13f428182730a49 0xd7419987e891cf) (w 0x111402786b50d66 0x11dc1fc83f50886 0xe6433486a70d5e 0x1ab42d286ab0d72))) (q (q (w 0x213c1964333925a 0x213e1a885548b4b 0x146e28d824309fd 0x24b619183391261) (w 0xfa41df83c10ad5 0x251c19786bd1262 0x1acc24286b71156 0x1aec23b83f30d72)) (q (w 0x13dc0f484d09157 0x17040dd818709ba 0x145428b854b094e 0x237c257838b070e) (w 0x19a435386af0d6e 0x204c4c2c6b3090a 0x1ae435a86bb1156 0x261e2c985c49157)))))))) (q (q (q (q (q (q (q (w 0xcce19988ab0d59 0x160a455c32308dd 0x169a4c4c229045a 0x57c182498b84de) (w 0x17042f78520931b 0x263e1bb88608a43 0x14824c8c5110c15 0xe1c290c279076e)) (q (w 0x264e1c585630aba 0x26561d280eb07d9 0x15724cbc5290a11 0x264a290c5630a42) (w 0x1abc35e86b509b2 0xccc27c86ad0d4e 0x24aa4c9c92b0d6e 0xccc4c9852711b2))) (q (q (w 0x740ab49938d76 0x6e425483350042 0x17042c981870b8a 0x15741c381ef0a3e) (w 0x1ad426c88fd09ee 0x19a435386af0d7a 0x12bc20183fb0812 0x1adc356892b0d66)) (q (w 0x6ac04049999326 0x1a8402284a902ae 0x30c074894f065e 0x252a4a7c3ed07d2) (w 0x49c351892706fa 0xd6c1c28339065a 0x1114221866b0226 0x161c4a78393074a)))) (q (q (q (w 0xe3c1c386010b86 0x12bc35386af0d62 0x100c359848b126a 0x189c35486b70812) (w 0xfcc29d8813081a 0x1ab449589931332 0xc9c21943338666 0xddc43744338642)) (q (w 0x18062d482508b0f 0x1af2335c5c10bdd 0x204e19986ad08a2 0x247a437c3bd0751) (w 0x12144c288e70876 0x17042f786b30aae 0x1a9c35786b70716 0xccc356844f089a))) (q (q (w 0x247e35c88130d6a 0x1ab619984750d59 0x149c475491f923e 0x25dc40948eb8a22) (w 0x1ab447543338666 0x13b2356c91f1026 0x1ab41994813864e 0x152c27a83008667)) (q (w 0x247e1cc83da8d5b 0xfa2493c39907b1 0xb3a495c339074a 0x31c2dc494b8f86) (w 0xf6c01083310a32 0x189c1cc892709fa 0xfcc20d842f0d56 0x31e33486a70d5e))))) (q (q (q (q (w 0x7ac28c83431305 0x129425384f704f2 0x112c25688fd0aba 0x1344063847b0aaa) (w 0x121445a835f06ba 0x19a435386af0d72 0x1ad426c86b30666 0x21f2063c6bd0d6e)) (q (w 0xb6c18086a3120e 0x4fc352878b11fa 0x11c40b0816302ba 0x10ac23f847b0896) (w 0x109c06383950642 0x31e35e86b70666 0x144c4a389211169 0x31c35d86b7090a))) (q (q (w 0xd7635e86b50d66 0xfcc20c899111bd 0x1aec354848b084e 0xd7435c8395018e) (w 0x20c423846698666 0xc84334847f08f6 0x1aec1ae86b9072a 0x1adc1998427018e)) (q (w 0xfcc4b98332818f 0x1ac43ec856a86bb 0x19a619980c70d52 0x1a84357c23f0525) (w 0x189c1cc82a90a06 0x19a420c842d0d56 0x1444253854b033a 0x1acc46f8485095e)))) (q (q (q (w 0x1adc1ae86bb0d6a 0xd761f986b90666 0x1f64225892d1219 0x11ec23386490d72) (w 0xccc35486b106ba 0x23ac305435d818e 0x1aa41f984190916 0xd741ca80c7084e)) (q (w 0x165c06346698666 0x2392358c66906ba 0x1ace19c83e90726 0x240416c86970d45) (w 0x1a94200862702ce 0x1aac30588fb11d6 0x122c35886bb0d66 0x11ec22584670c92))) (q (q (w 0x1aa4213866908fe 0xccc1ae8395018e 0xcce0ff8568818f 0x153c1aec3c70a6d) (w 0x109e1c385c2872b 0x5fa245c11d0889 0xfba313c0310162 0xe3c3644669867a)) (q (w 0x15ec2cf81e08d2f 0x1aa61c786028d47 0x1b4a358c41d07dd 0xad436b46978d2e) (w 0xacc13a81868d67 0x103445346b583e6 0x12e425d88848d7b 0x1aa635486d29063)))))) (q (q (q (q (q (w 0x48c2c0487d8d92 0xab44bd48b5823e 0xbf413b856091bf 0x8742bd48e585ca) (w 0x4942bf48eb842e 0x118419648fb8242 0x240623d88fd88ca 0xbf2486c37109d1)) (q (w 0x61a490c2d50556 0x19ba4a7c217043a 0x25ce3668011001a 0x25ca4bbc2b30b05) (w 0xef42844973800e 0xef41d3497b878e 0x261602583609307 0x24ca478c3bd11e1))) (q (q (w 0x1b344b9466b8cd6 0x25ce47987cc9267 0x24c04b81c90051 0x214041866e8053) (w 0xb4405982cc9323 0x266608d81549327 0x266e19e80850709 0x15424cec19d0421)) (q (w 0x9a24b7c55512de 0x189c1f7499f84fa 0x9f4133462787d2 0x20824d0c50f0a12) (w 0x76410649a383d6 0x21a41de83ee934b 0x9ac14a43bd867a 0x269e14b81b30322)))) (q (q (q (w 0x26a60d481a11041 0x15ac2b4837d08dd 0x26b611286049357 0x83414781d10479) (w 0x26be4068764847b 0xcd24d8c59f0af5 0xa224c3c30d130e 0x88c47449b38496)) (q (w 0xc4c248882091d3 0x7ec100805e936b 0x26e62898546936f 0x17a4ddc43907d9) (w 0x67435749bd83a2 0x1d1a357c20d058a 0xf1c2a749bf834e 0x90416e82c49383))) (q (q (w 0x13ae275856c85bb 0xa424e1c48509a1 0x13642af4291833a 0x271e1a7833e938b) (w 0x18603080631041 0x842031c48509fd 0x26fc36449c9834e 0x1bb408c8660937f)) (q (w 0x273608d86609397 0xb124e7c7a30e8d 0x1c2eb49d185b6 0x19ca4e9c761001a) (w 0x44373800d000e 0x15a41e5853493ab 0x4433b49d78ada 0x276637f8007001a))))) (q (q (q (q (w 0x17ea4edc3bf074d 0x199a4eec661071e 0x18824efc45108a6 0x26ea4f0c665081a) (w 0x26ee19083270752 0x186a4f1c7ab0efd 0x1b3a4f2c61f0a26 0x7dc16849e7890a)) (q (w 0x27ae1be84ec93d3 0x2052286c5110a19 0x27ac2b5481593be 0x22cc07749df8ad2) (w 0xd5446749eb87da 0x15524f6c54f0aa2 0x14dc1e38323119e 0xdbc3ea43c793da))) (q (q (w 0x15740f781bd04ea 0x13da3eac4f70abe 0x27c611189ef895e 0x11fa246c5050919) (w 0x28449e450582d6 0x10544c1493d84de 0x27d60ec84d093e7 0x11f24fbc5f10a45)) (q (w 0x121425549f982d2 0x1bc4200862a93f7 0x1d141fd89ae93fb 0xfec200863493ff) (w 0x190c1fe874e9403 0x10343194a019402 0x2dc1354a038e62 0x1cfa502c27d0a0e)))) (q (q (q (w 0x1f42501ca011406 0xff43a647f38fe6 0x17d42874a078c82 0xa4c057826a9413) (w 0x1f3423f4a0b852e 0x213e42783e8941b 0x283e1f985551405 0x1ca420c8410bf1)) (q (w 0x1194506405380a6 0x283605d811080e7 0x28462e1807d0b01 0x233a478c3e311e1) (w 0x59444e48cf8936 0x263e18b898e913b 0x1a3a2c3c3190b0d 0x5f44da468f8022))) (q (q (w 0x27ce18c89f2936b 0x173a427c41f109d 0x20344f645cf8622 0x221624a888493db) (w 0x26a2418c4931061 0x124c46b49a982ee 0x1a3e0cd868e91af 0xbfa509c41f1259)) (q (w 0x7ec2764a1585b2 0x15e42c28080942f 0x15e602d83648103 0x142a2c2c6e713a9) (w 0x4c229cc87f0a72 0x1e92098c003000a 0x121425349d583e6 0x9ac00281b29433))))))) (q (q (q (q (q (q (w 0x287601582969437 0x287e006819b02fd 0x16b62c685ad0571 0x1e1a510c98f08f9) (w 0x6b2511c773095e 0x251425f4a258b36 0x1dbc2578782897f 0x1dac2578778928b)) (q (w 0x3400885de944f 0x1cc2514c765000e 0x1d02515c74d123e 0x2b41674a2d8a26) (w 0x137e26f82ce945f 0xa52405c1951016 0x17d429c4a3181d2 0x13f251ac2611467))) (q (q (w 0x11944324a378732 0x28ee0b583049473 0x28f64be81c312b5 0x1d943b085130ed1) (w 0x1f4c28989d2947f 0x1c00680110bbe 0x95c34747d3947e 0x1e04289877c9483)) (q (w 0x16c62c885b09487 0x4ca522c5130dad 0x291e4c982d100b6 0x151a1e5c3cb12dd) (w 0x4542c04a49895e 0x5941824a4b822e 0x8cc11a8a40949b 0x29460198296949f)))) (q (q (q (w 0x9844ad80310529 0x1fd41a788608063 0x247a430c3ed07e2 0x204c29a4a538802) (w 0x287229ac9df13ae 0xcec1c24813805a 0x106c21780f0943b 0x98412b853694ab)) (q (w 0x14d40ff89d68a6f 0x289252cc30314af 0x3ac14a4a5b8b1a 0x297e1f181f494bb) (w 0x1436222850d0ac1 0x15121cac3950aa9 0x2986442883107fe 0x298e15480cf0519))) (q (q (w 0x1892532c24b0515 0x1c31c800d0022 0x1c2f54a678c72 0x29a63ac8011001a) (w 0x29ae00880070301 0x18ca536c5270a9d 0x1b42537c0db0196 0x1932538c6bf03b2)) (q (w 0x3343704a738236 0x3343634a758c56 0x18ea53bca6f0c52 0x5253cc1a70196) (w 0x1c2ea4a7b801a 0x29f63aa800d0022 0x185a4e9c01113a5 0x1dc253fc1d900f6))))) (q (q (q (q (w 0x1e42540c6d7034e 0x119c23d4a8383b2 0x2a1e06d828c950b 0x84410680491345) (w 0x139e27384f69513 0x1f14253851110ed 0x74410648778a8e 0x2a3611182fe9517)) (q (w 0x61a547c249051d 0x2a4624b81bb04ee 0x55a549c07d0afd 0x144446c4a9580f6) (w 0x153246cc56108ee 0x1c1254bc49f0936 0x27d23c5c8530f16 0x1c3c3e64a9989b2))) (q (q (w 0x107439a865508ca 0x24c0e482369537 0x78c3d74a9d812e 0x2a8605783ec953f) (w 0x54a551c233060d 0x1ec0aa4aa594ee 0x1702554c127154f 0xad417e4aab88ae)) (q (w 0x23be17288ee955b 0x170a557c04903c1 0x842558c45b08ae 0x2aaa557c20d155e) (w 0x39414b445b88b6 0x83c00d81ae9557 0x96c1674ab3841a 0xb5c16a8976956b)))) (q (q (q (w 0x25de11182ff0f62 0xa7e153829f0b05 0x51255bc12d0fa1 0x16645594ab980ca) (w 0xee43d04abb8af6 0x100c2cc84771566 0x25dc16b85c30af6 0xacc15682ff03b2)) (q (w 0x262421345998f62 0xbf44aa8476884f 0x25de091857292ab 0x1392559c42f0aa1) (w 0x136426844e58b1e 0x25ce4b9847e8b1f 0x2af6163828302a5 0x21fe287887f074d))) (q (q (w 0x158c266c4cd088d 0x2b060ad8308957f 0x15ca561c1630609 0x2e40794ac581ae) (w 0x1202563c10f0222 0x7741644ac98f9a 0x119c0ae847c9597 0x2b3e229848a959b)) (q (w 0x15aa568c3b30a49 0x35c0ab4ad38a4e 0x47c091857300fe 0xbf417f8abd11d6) (w 0x48c14d82fc8247 0x2b5611189528247 0x1b1c17e81271579 0x1b843a086f905b6)))))) (q (q (q (q (q (w 0x12ac1a384c095af 0xa140ab4ad9894e 0x1ce40ec88ca95b7 0x764485820c9197) (w 0x47c12482ca9217 0x854560863295bb 0xb8432a87c10f92 0x57c0cf890a9583)) (q (w 0x1ec2b9860d0af6 0x2b74560807d00fe 0x232c17082df0caa 0x1c3439c81d905ba) (w 0x1aac363867f0e66 0x232e370874115ae 0x242e109814f051d 0x15ec4bbc11f12ed))) (q (q (w 0xb7c0d2819f1583 0xb2c16282dd1216 0x2b160688ac485bb 0x158256bc16b0611) (w 0x7641624add88a2 0x1194435847e95bf 0x1c34091446588fa 0x1b1c37c867f0e66)) (q (w 0x140a091c6ab0dc2 0x121c568c4ff15a2 0x15ec2c185950be2 0x87403e881e95c3) (w 0xaf4109820d0032 0xb5c0d387c5051a 0x48c39f87df0e6e 0x1b8436386ab0df2)))) (q (q (q (w 0x2b8e38687330cfe 0x182a572c9770595 0x149c56984690bea 0x14941dc844488d3) (w 0x642bf80a30a02 0x8442f881d70582 0xbe40c38583041a 0x92c4d9828f0542)) (q (w 0x1c340d384690e7a 0xb5c2ab867f0e66 0x14ec16c865505aa 0x4ac094857e83af) (w 0x2b8c0eb87368257 0x1b1c37086f90246 0x832091c8cb0d56 0x69c39c81d91226))) (q (q (w 0x145c27f41d78e6e 0x11a62ed8187090e 0x1aac36381d70dc1 0x1a6c2d241238246) (w 0x75e3058323064e 0x99a2d2c07f1525 0x16942ed4267816e 0xedc4fb45db8912)) (q (w 0x1f5c53b469b8b06 0x232e21788ae8faf 0xb6c398845112a9 0x244e39f86e10e82) (w 0x10462c985d30821 0xb2416280a51315 0x1cc422888d88b27 0x244c370874105b6))))) (q (q (q (q (w 0x9f41e345d38df2 0x121428148d993da 0xaf448684d09227 0x22ee22588ba921b) (w 0x1e824aac0e10fa1 0xd544bf498b8a22 0x248a4bfc59714da 0x165c5368ad306aa)) (q (w 0x13241aa855093ef 0x277a4b1c9630a66 0x24e2549c1950a66 0xedc291493984b2) (w 0x1832291c5470a96 0x24a42744ae380f6 0xe1c1c585989253 0x21ec37045998446))) (q (q (w 0x93c2f88ad090f7 0x6ec02589a90b06 0xc0426a87c1041a 0x1ccc386873d090a) (w 0x75a573c1d90cfe 0xb5c16a8ae70a4e 0x1cd439b85f505fe 0x88c29d85570e1e)) (q (w 0x1cea0ebc7390e76 0x19fc399870d0b32 0x1cfc398812304fe 0x166639c86ab0dc2) (w 0x2b9e2c185e115b1 0x1b82574c2230e75 0x1be42cc86ab03ae 0x2b5439d45998ba6)))) (q (q (q (w 0x2bae0b084648ba7 0x27ba576c5a5129d 0x11ea33ec4af0cfa 0x174c3554847908e) (w 0x174e37c86e10e82 0x195426b84670ad9 0x1cfc39b89f1142a 0x166437c873b0d56)) (q (w 0x1aaa2ccc6e10ba6 0x1be4370859903ae 0x2ba435541d78ba6 0x11f20ebc1d70df2) (w 0xc140eb459982ce 0x198c28986668ba7 0x2bbe453870a95d3 0x952578c2a50c95))) (q (q (w 0x11443c342558736 0x2bce013810c8737 0x140257ac96b059d 0x20e436c4af78732) (w 0x2bee1fd88a695f3 0x253a48ec91d0515 0x20140a94afd8afe 0xc3418883de95ff)) (q (w 0x5ec05282549603 0x2c0e115830084ab 0x220c0aa4b058542 0x16c62d882f2960f) (w 0x432584c9430529 0xa6c2bd410d807e 0x2c36061896a9617 0x2662583c89b160d))))))))) (q (q (q (q (q (q (q (q (w 0x27a41814b0f9106 0x2c4609982ce93d3 0x1dfa589c8970cc9 0x2c5623b838f07f6) (w 0x153c1e283550869 0x1bc19643c58aa2 0x2c6600781e4962f 0x1ace41686b30c51)) (q (w 0x20b641688570c59 0x66e0cd800d14d5 0x111242bca4b0b85 0x1ec30c4a6b87aa) (w 0x2c7603d82109637 0x28423f8c7f11621 0xe7c1d7836900fe 0xd2422284471332))) (q (q (w 0x284608d845308ee 0x197c3ab871d0d1a 0x29ac0a94b118eee 0x10f41ed4a6b88ee) (w 0x1d8221ec47702a6 0xe1c2dc4807900e 0x137e26f82cc963f 0x11da4e9c76113a5)) (q (w 0x5fc149484b9096 0x2c86228878082ff 0x302591c4510c3d 0x15409940c1879e) (w 0x206c56d8210964b 0x28443be4adb8442 0x198439086910eb6 0x2bce57981b2964f)))) (q (q (q (w 0x29aa4cec99d052d 0x1ec56d4b29824e 0x55c061899c95b7 0xb2a596c07b1657) (w 0x1ee444a4b2f847e 0x76416547b9847e 0x1efa599c23f1663 0xb6c4a982c9040e)) (q (w 0x1f6c5844b35824e 0x125c24985448fb7 0x2cde160820e9613 0x83259cc4750889) (w 0x4842dc4b3b8376 0x29ac0908b1e967b 0x170a535c3f507f2 0x111a58fc44d0716))) (q (q (w 0xb3a59fc44f06d2 0x1b40494b419482 0x2d160f18a9c9687 0x1ccc33f8a110ca9) (w 0x2ada5a3c73d0e1a 0x1b40a54ab7825e 0x19404180929693 0xc00281329697)) (q (w 0x2d3e44f814a969b 0x29ea5a8c8ef1561 0xe5253dc0070022 0x1409a4b538396) (w 0x229c36c41358006 0x2d5e09386be96ab 0x5fa5acc2211505 0x71414b417f8306))))) (q (q (q (q (w 0x2d7603d899896b7 0x1de25afc4511651 0x1c8457e4b61905e 0x37a57ec2230eb6) (w 0x5dc10945898b12 0x88c41c4b6382f2 0x14de29b855096cb 0x12aa5b3c03f0215)) (q (w 0x97416744838906 0x2bc6578866496d3 0x24ce49982a51451 0x3400380110bb1) (w 0x1d6c39087a4800f 0x714345400d8d22 0x10a403380908023 0x2d6c0874091820a))) (q (q (w 0x154428884fc820b 0x2d6e03a83848d17 0x170a535ca6b08ed 0x1fc0a78581167e) (w 0x7644604b6b80fa 0x8fc13086db16db 0x2dc6508864e96df 0x11225b9c23f16d9)) (q (w 0x66a5bac12506be 0x69c50c4b7783ee 0x1bac554861696f3 0x1bb452486f096f7) (w 0x6544ef4b7d8dd2 0x1bb40ec877496ff 0x3a44a48a309703 0x6440ca82389293)))) (q (q (q (w 0x26b64d686ec9707 0x14be0ca852f13bd 0xc0a5c2c103052d 0x2e1e1f985550396) (w 0x1cea3dcc7b90bfd 0x33421e4b89887a 0x2e2e37c843d87fa 0x1a5c6ca950c19)) (q (w 0x103437840078eba 0x66e0cd82cc971f 0x1812309c61314f5 0x1e1a53dc15700f6) (w 0x18aa5c8c645081a 0x29d453d4b8f971e 0x2c8c1c78b209727 0xd9450e4b2188ee))) (q (q (w 0x27fc39a4b958642 0x2e5e119800693ff 0x17e25ccc0cd1529 0x2e6e0aa813d00f6) (w 0xe525cecaa70c19 0x6440e181cb12b6 0x52c1e680be973f 0x26bc34743cd828a)) (q (w 0x165c1aa84c89743 0x130c21a4ba394da 0x25ee536859712f6 0xa5407880ad120d) (w 0x19aa536c2610062 0x1e841c5836f0772 0x174a5d2c477095e 0x8d40b745d382be)))))) (q (q (q (q (q (w 0x13225d3c3050606 0x153e2a8854f083e 0x2ea618181fd0299 0x5ba5d5c2330605) (w 0xc145d5846d1752 0x10e419083250d1e 0x3b414b803507de 0x23c42a8446d826a)) (q (w 0x24fc5d34ba9940a 0x2634422493f846a 0x8fc2ff86550e76 0x1b843cd80c3052a) (w 0x49c37948458e82 0xfcc5d58b20974f 0x2ea442784c90aaa 0x203445f82590d1e))) (q (q (w 0x10343d58798909f 0x1eae07a84731642 0x11dc5c7889513c1 0x1eac4c689e1902a) (w 0x211442780f508e6 0x11b2427c0c3087a 0xef450280bf0a9e 0x96414b81b310d2)) (q (w 0x2114427829504c6 0x96621e80f508e6 0x11b607a847313c1 0x1812422cb871641) (w 0x55c0a9807b024e 0x24fc42287aa909f 0x96623980f504b2 0xa5c3d5c1c30605)))) (q (q (q (w 0x27860c88a32908b 0x7d2519c065012d 0xa542fa855511e2 0x25f414981c7146a) (w 0x96612c82611016 0x28d60ca82390605 0x2e3240cc1191031 0x1b842ff865502be)) (q (w 0x9f4182854f0e82 0x22fc11f80af04d6 0x2e1e0618259087a 0xc1451a815f08d9) (w 0x2e1c45f80af04d6 0xa5a236c2590186 0x2e1e406829511b2 0x1bc43c385ff0cc9))) (q (q (w 0x1ec3df86ec8bff 0x2c8e23b8b23071e 0x2ea63c083bb0ef9 0x183422e85d30ca9) (w 0x280c39d838f08ee 0x286a5d5c4730e82 0x11b414a8297146a 0x1e8432e4a3584b2)) (q (w 0x7643bd4ae995d2 0x2ba422e8bad8de6 0x17fc23b820d1702 0xc14181815f042a) (w 0x6cc01a83ef07e6 0xa5414b823f033a 0x11b45c38bab146a 0x11b612c843d01ea))))) (q (q (q (q (w 0x3d4239893f1645 0x23141f645ff88da 0x1ec0ab80c3134e 0x71c50785550c3a) (w 0xfcc0c88a0b0362 0x11b42ff840d127e 0x11b612c80f508e6 0xc0a2ffc2571015)) (q (w 0x1fb450f480b949e 0x1dfa49fc80b0526 0xd5421849a79752 0x95c1ca84c90646) (w 0x1e843aa4431917e 0x1c5148a410fa6 0x27943d047d384ae 0x283e30e87a30c32))) (q (q (w 0x22fc3e981971015 0xadc0c347d38862 0x2ea422d81e7055e 0x1c84348875b000e) (w 0xe342ff87810efe 0x11dc3e98a0f071e 0xe3623682590862 0xc0a22dcb9f0605)) (q (w 0x1ec50787d3846a 0x2114507c0c302ae 0x964236838d08b6 0x12ac1c38986871b) (w 0x121426c84d10416 0x30c0ab807f0ef2 0x1de250fc77f0ec6 0xa5411f8503090a)))) (q (q (q (w 0x1e0c50f83ed0726 0x287e5c88a030f2a 0x96407a84730862 0x102c20283f308da) (w 0x28a621e838d081a 0x1034514845b143d 0xe341f984050816 0x3d4239825908da)) (q (w 0x4fc5a64259887a 0xcce19989de871b 0x149c2cb88f10a11 0x23c644b865c88db) (w 0x2c241dc878d0cd5 0xe1c1c587a1095e 0x2c4c47884770f66 0x17d4236884f131a))) (q (q (w 0x96406184f90aae 0xfc41a7843888db 0x2db439c4a1f87da 0x149c4f64a298dc2) (w 0xc841b28862946b 0xc19e86270872 0x189e3d581b28873 0x1fd449a8a350872)) (q (w 0xa5c11f85f51452 0x10f407a8473052a 0x22fa21cc46d04b2 0x2e3a236c2930f56) (w 0xfcc2cb8a298f36 0x2dcc3bc4b238186 0xfcc2cb8295171e 0x3d421c840d1646))))))) (q (q (q (q (q (q (w 0xefc2b8443984b2 0x26ec1d4819509da 0x2de05b8a0504d6 0x9aa591c27d04d5) (w 0x71c0d988bf000a 0x15542a885331416 0x6a422c8986973f 0x174c25384a50caa)) (q (w 0xe1c4fa860d09de 0x11dc242838b071e 0x1cdc39d86e10e72 0x9aa22cc7330e7a) (w 0x9ae45f854f0a66 0x9ac0c887ab1415 0x21a4313426b81d6 0xa5414b89ed140a))) (q (q (w 0x1932135c45904d6 0xee42e188b51496 0x12bc3d0878f0f1a 0x1ecc4788b090716) (w 0x55c4c6807f1626 0x11dc1b7884f02a6 0xc9c0c788788a9f 0x287c0d983390656)) (q (w 0x2dc43483ed07e2 0x30c14a82970fea 0x116423b844b0a9e 0x2de07a826b08e6) (w 0x54c0ab807f1169 0x239c1c983ed0186 0xdb42e085c30bde 0x1de424289f509aa)))) (q (q (q (w 0x1ca434c876316c2 0x280c5c787950f06 0x1014205840d173e 0x3d423980b707e6) (w 0x96421e84390aae 0xc1c1c68180816f 0xc64462826b8ada 0x7940fa81fb03ee)) (q (w 0x1ebc16780590bea 0x96405b838d84c2 0xb4409f856c8873 0x29040b781f703fe) (w 0xa5c0e18a4088b3 0x174e3f58303052a 0x183411f8235117d 0x1ce4242838f09fe))) (q (q (w 0x189e39e87370e76 0x1fac45f893f08b1 0xb4222cc3050606 0x1fac09f89231632) (w 0x1eae4518384827f 0x4fc2b684ed06f2 0x5bc2aa841f07ca 0x11640c782350396)) (q (w 0x11cc06180ed01d6 0x4fe18183050bfe 0x7fc0b78a131249 0xa543fa85d3149e) (w 0xccc2888627027e 0x1fac2398303060a 0x3d421c85ff14b2 0x2de12c80b7087a))))) (q (q (q (q (w 0x7dc0fd80b504d5 0x2a7c3d781f5059e 0x2a0c30c413f84c2 0x17ea12cc6ed0eea) (w 0x9ae1c786051032 0x9ac20fc38f0c3d 0x8540b282590f4e 0x9664488303060a)) (q (w 0x2e72135c1ff0471 0x2e0c181443990f6 0xcf619e81b288b3 0x2522276c0350365) (w 0xfb414b83a3038a 0xe2c18e462781d2 0x147428f82b90b5e 0x12bc1c387a10a96))) (q (q (w 0xc763dc86208573 0x147645f8a1b1415 0x26342d7c0b71081 0x18ac322831d0f73) (w 0x13644f7431d816e 0x187c30b86191033 0x96612c831c9083 0x1df43ba8a4300c5)) (q (w 0x21e628989c4863b 0x1db43b9876f0ed6 0x231644887b8916b 0x54c473c9150595) (w 0x18f448ac1d911e3 0x18ac46286210232 0x26a41064925816e 0x28d45c28308927f)))) (q (q (q (w 0x23c24a4c59712fe 0x1bc4332811916c2 0x96449288c51292 0xfec29d854e91e3) (w 0x4643288ba48a9f 0x1e9a404c8091396 0xb2c5c081d9149a 0x8fc3d3cb091012)) (q (w 0xfec2a780c3052a 0x13e449288c50aae 0x24522a7c8f104b2 0x23142a7873910f6) (w 0x1b841fd8ba48a9f 0x1b9436e86ed0dd2 0x96427c85570a9e 0xcf41f7454f91e2))) (q (q (w 0xcf607482970c4e 0x189e27c85570f4d 0x1b743768ba50dd1 0xcf41f986270dca) (w 0x155c2a78a31047e 0x96427c8925118a 0x53c473425991e2 0xcf63df879b03b2)) (q (w 0x1b743268a110ddd 0x2c4419e86710dca 0x1f9212cc259118a 0xa5453685f514be) (w 0xcf6130895b0fda 0xcf422dc45b0861 0xcf612c80b70c86 0xc24081855513c1)))))) (q (q (q (q (q (w 0x25f451e8295038e 0xcf42a7c26112b6 0x116c12c462784b2 0x116c52689e288b7) (w 0x299a19ec33d0c4e 0x9842ff87ed13c2 0x18fc497863c88b7 0x117422d86410a26)) (q (w 0x14ec12c87b90c42 0x116e19e80b70c8a 0x116a313c45d0cb5 0x251a2a7c2590a9e) (w 0x1c534868f0c4e 0x1852313c9d30d3e 0x44c0aa807b1082 0x202c10a81f705a2))) (q (q (w 0x95c31381970606 0x96422d8891117e 0x2e32313c33d0a9e 0x30c0748a0f07f6) (w 0x189c22d833d0a76 0x227431388450a9e 0xa5a19ec45b0c4e 0x54c1f980c315e6)) (q (w 0xb44225811308ee 0x7dc2b685690182 0xc0c11c826b0fda 0x96419e85af1122) (w 0x40c2aa8a568183 0x63c0c883050ba6 0x16bc0e1895b0396 0xcf412c83030182)))) (q (q (q (w 0x8d42ff8a668183 0xc1406081650466 0x2de12c80b70606 0xc142aa81030ba5) (w 0x18fc1fe873a8183 0x18ac1fe86e08473 0xcf622c839484b3 0x15e222cc5130f41)) (q (w 0x5dc548445b86ee 0x15e611a8b968a9f 0x15aa2d7c0af145d 0x124c25f462788be) (w 0x139624a84e4897f 0x24a239cc15912e5 0x5ec40f47a7892a 0xf1e40683c68f73))) (q (q (w 0x242404c80d11b1 0x2c243354091801e 0x14b629686268cd7 0x1db2048c1030121) (w 0x185a18ec77f063a 0x21c2313c4f709b2 0x18fc3bf873b1486 0x66e347819a9017)) (q (w 0x1d2240fc1f703c9 0x1e24596484589b2 0x21ee0b288718c1e 0x1fc03e839d066d) (w 0x12e40ab83db07ba 0x18d43d08545019a 0x1a0c3a787111402 0x2dc3a7851310f6))))) (q (q (q (q (w 0x1cc43a8874d0e96 0x1f2c32b439d816e 0xf7606681190c6a 0x144c03d89110c89) (w 0x2e6430c487b93ca 0x4e44a348c58c7e 0x2ba43b588b51736 0x188209cc8c51446)) (q (w 0x4e245ac5fb1732 0x21ec2a288c50f42 0x186c5cc86408273 0x18404641398272) (w 0x32406282af056e 0x8945c683bb01ee 0x1cf4306873b00f6 0x19fc399870d0caa))) (q (q (w 0x18609c86330e82 0x18743218b990e7d 0x27f2030c061011b 0x44c08c823f05a6) (w 0x83c5cd850103a2 0x1ec112815707aa 0x191431f85f90a26 0x3de20086210c82)) (q (w 0x3241c488571739 0x1cec203840f171a 0x1ccc38686550c1a 0x18407b86330cfe) (w 0x58c0b58169011a 0x57c3074061873a 0x3340ab8aff00f6 0x23605b87310c6a)))) (q (q (q (w 0x55413081190dc5 0x1ec0ab80c3052a 0x5943e5860f0cae 0x18405b82f7011a) (w 0x22d408d8b9a811b 0x2340b1816b02d2 0x30c3d6843881ef 0x3dc306807b02ae)) (q (w 0x2340b5816300c2 0x2362ff8a5880c3 0x1f2c32b81190dc6 0x55c0aa80cd0c6a) (w 0x33451540f785ee 0x183c0b28a030c6a 0x2dc39880f700f6 0xb440fd853481ef))) (q (q (w 0x2e6c5ce413993ae 0x17fc09c82af8226 0x18407b816902d6 0x22d408c8b928273) (w 0xb4e21c82b79736 0x58c0b581690272 0x2bfa07bc06101ee 0x5940af8635019a)) (q (w 0x55c1ee81548273 0x1ec09c860e8713 0x79209cc6e30712 0x1ebc16780590fda) (w 0x3dc17b813904c2 0x4fa09cc0b70e62 0x79409980130bea 0x9843d782cf00b2)))))))) (q (q (q (q (q (q (q (w 0x58c0b5816905a6 0x18603080f70272 0x3de05b88710e95 0x1b8c1818a4f059d) (w 0x195c40681130232 0x57c31a80cd02a6 0x1cc403080f702ca 0x33444a40f7816e)) (q (w 0x54c08d88b48273 0x10c40e382970186 0x1fe40b58163067a 0x58c15b80f700c2) (w 0x4fe07b87f902d6 0x1ec0ab80c3170d 0x5ac030813f0c1a 0xc078406181ee))) (q (q (w 0x27a40f2825f0ba6 0x5ac15782d1059e 0xb4c07b80610ff2 0x3dc0b587f902c6) (w 0x5ac0b182d280c3 0x3dc3fc806114da 0x3de18c850880c3 0x7645c082250c2d)) (q (w 0x11fc4708436827f 0x152c1dd8a22838f 0x1860308304855f 0xade30f8b5d0ccd) (w 0xb4e30d8b5d0cc5 0xcf632286930de5 0x1c321c4c19116a5 0xcac305439d9602)))) (q (q (q (w 0x97c0c143d5893e 0x1b841fd86e287bb 0x103e0008600880f 0x269c2a582af1289) (w 0x10de5d28772855f 0x1d3c3a888190e91 0x187221cc74b0e8e 0x2cb430c45ff965a)) (q (w 0x1a4e59686148c03 0x17fc3498b2d1081 0x31c05b843902d6 0x15e43004439842a) (w 0x10e41824601842a 0x70c28e44398606 0x76435746e19416 0xc140b186608d5f))) (q (q (w 0x20665c186e08f97 0x171a420c8850fa9 0x23421c45c787e6 0x2cc2046c439071a) (w 0x1b8c3a4823f0232 0x26340b588bf0cae 0x2dc37088190322 0xc0c0468305018e)) (q (w 0x8fc572857a871b 0x27bc149827509ba 0x6740d081a90a8e 0x1e4c0ec86af041a) (w 0x1d0c38886830e92 0x1b8c3a587470e9e 0xce43ec856c8d07 0x27bc1f484d7062a))))) (q (q (q (q (w 0x17fc34987a107e6 0x127c2fa89390c02 0xe3419985110d06 0x2dc0308303042a) (w 0x18604680c70872 0x1822ffc905117d 0x1a0c0b585ff0a0e 0xc0c10a83330a22)) (q (w 0xe3404680c7016e 0x1d2a030c3050872 0x2363bf873b07f6 0x235a1c6c4070de1) (w 0xa4425544078a2e 0x180612f8a5c8873 0x1e6432084af1371 0xabc20687951722))) (q (q (w 0x1a4e15a87b08d07 0x26404a806502e1 0x7160e281b28d5f 0x1c1438584590e0d) (w 0x116432046e18e02 0xad431f86450c76 0x25a429c44598dc2 0x10da3c9c2610bea)) (q (w 0x2c2445384378e5a 0x115c28f88d69033 0x15242a5821706de 0x18fc15a895308ee) (w 0x1c843c0876d0dda 0x206406387050d22 0x1a0a40cc06109f2 0x1f5222cc47308b2)))) (q (q (q (w 0x1e3c31b863d09b2 0x1e545c887990f1a 0x150c2a0840d0806 0x184239868308b2) (w 0x30c4b5879288b3 0x1a0e22c8261052a 0x1166341881908b1 0x170c4a988df1311)) (q (w 0x188c317862d070e 0x2e3c5c887990c6e 0x116420684030812 0x116623980610d06) (w 0x1374341c72d0f49 0x1dec3d089ef0a2a 0x229c34e87730f0a 0xab41c3838b1612))) (q (q (w 0x31c11182af0566 0x1e02370c0610dc2 0x1b86370872d914e 0x3a41f689590529) (w 0x1c1c37c85130f4b 0x1c7444247d58e16 0x1a0a40cc92f0d1a 0x7cc40c86838d3a)) (q (w 0x150415984f7092a 0x9d423a83870a86 0x1f541118a8d0f62 0x102420183fb07e6) (w 0x2323eac061018e 0x1f54521877d0f4a 0x1b841f9845908e6 0x1e9613a88848dc3)))))) (q (q (q (q (q (w 0x3a43eac5f510fd 0x1b8413087ad1022 0xa44280481988b2 0x2212148c8010a26) (w 0x1a0c16d86dd0ce2 0x13dc1c3849503e6 0x2a342a182b3055a 0x88c20484030f62)) (q (w 0x1f1c26c87028d07 0x1bf4380870b0572 0x27c437442b98dea 0x2c2421b8ad50ab6) (w 0xae427c8a8d08ee 0x31c13f806101ea 0x1cb422c88190dc2 0x6a409485728573))) (q (q (w 0xe1c40084450fd2 0x1b6c33b804508a2 0x1bf433a87010e16 0x100c06386830dea) (w 0xcbc1c989950812 0x75c07483ed07de 0x1b8415c83f307f6 0x4a603084591032)) (q (w 0x7c41b681a10019 0x147c2b184a905f6 0x222456e853d0a82 0x1db42048403018e) (w 0x1e0422886ed05b6 0xe4c19781290e0a 0x75c07483ed07de 0x206415c83f307f6)))) (q (q (q (w 0x1c1a094c06108b2 0x1f520d0c6f9123e 0x1fc59e42b984c2 0x54c28a844f0716) (w 0xbee3d0847702ae 0x31c33a86fd0dea 0x155c5d280450186 0x103433b86fd0dea)) (q (w 0x3ac5c544378c5a 0x3ae3168701086e 0x22840e280830d5d 0x181c239883b10ce) (w 0x18b42068701071e 0x2dc2075c0eb0cee 0x18045c541c5825e 0x2d3a075c62d01d6))) (q (q (w 0x10de327815900ca 0x3a407082b90341 0x284421b44598186 0x19dc33a86fd0dea) (w 0x2044383838f0c0e 0x10de06384590f5a 0x19d437e86f50389 0x19dc0968b70838b)) (q (w 0x1eb43838437038a 0x19d437e86f508b2 0x56455c4437818e 0xea450883c30c9e) (w 0x71433a86fd0dea 0x78c5a041c58e0e 0x7143de445985a2 0x3a41f686770f5a))))) (q (q (q (q (w 0xfcc1fd86f91022 0x18407580c7086e 0x2c15c40eb8252 0x18dc17d8640838b) (w 0x15ba15cc62f0c46 0x144422589f109ae 0x18ea17dc7a108ee 0x31c17d84378d26)) (q (w 0x190228fc0eb0252 0x188c31786211422 0x28443b745638c6e 0x1a2438c87530cba) (w 0xe1c4c384a48d07 0x55c31e807f090a 0xfec48386370c82 0x30c2048403081a))) (q (q (w 0x1643d785628dc3 0x1b8620686e1025e 0xefc1688a170add 0xfb423989bb0752) (w 0x15be1f984731406 0x17dc2b7812f0ac5 0x1b843d683ed052a 0x1e543cb86010c4a)) (q (w 0x147c1f9840d1406 0x147e063812908e6 0xb3c0f182570a69 0x4a40e2856385a2) (w 0x158a0e2c51f01d2 0x4a40e285638f5a 0x98448f8726838b 0x15be16882cf0302)))) (q (q (q (w 0x30c07480e10fa2 0xe2c5b5820e81c3 0x1e8423b80d30772 0x16dc0ba830b0ade) (w 0xb3c0e8825f0fe6 0x384063822305a2 0x175412f82ce81c3 0x97c0c040e181c2)) (q (w 0x3820bac2d1059e 0x38628f80eb038a 0x1a0c185c2fb018d 0x31c09789430f5a) (w 0x38408980eb0252 0x175409686828adf 0x31c58687ad0616 0x3ac09480e10ade))) (q (q (w 0x414086817281c3 0x416074895481d7 0x1fcc086c01302e9 0xfec28f81c5020a) (w 0x6cc14b417381c2 0xfb41d483c301d6 0x4bc4a187ad168e 0x31c23980610016)) (q (w 0x4b45a340eb8226 0x4143d687f30c02 0xfcc1fd817301d6 0x38628f80c701c2) (w 0x54c3be843f1099 0x1dd40e8826108ee 0x170a075c2d1059e 0x1604227844d096a))))))) (q (q (q (q (q (q (w 0x31406484770a96 0x1d6c390869101d6 0x1e6431f82b5008a 0x1db4030870508e6) (w 0x2345c440eb81c2 0x158c23980c301d2 0x236070812901d6 0x384046810d0bb1)) (q (w 0x1eb40618896811b 0x31c0978661164e 0x4b43d68b2681d7 0x23407585d9015a) (w 0x2e92046c0e1018e 0x1ec415a86370c5e 0x3ae3cd86da81c3 0x13e415c41058186))) (q (q (w 0x3863d880e1056a 0x382086c79b0dd1 0x184082810d1452 0x23406381290aae) (w 0x432070c0c3008a 0x75c07583fb05f6 0x18406180e101d2 0x38604680c70252)) (q (w 0x31423b8581163d 0x2d2454e40eb881a 0x114c327815900ca 0xb2a082c4770896) (w 0x2dac40080a10416 0xfec2018409130e 0x1fc075862d020a 0x2cfc30387bf00ea)))) (q (q (q (w 0x1b6c093879b071e 0x1bd437e86750e02 0x2ce2082c045018e 0xfb4093810d8726) (w 0xc2c1f98b8f1406 0x5ce063843708e6 0xacc156849513a9 0x27c41c3878d0f1e)) (q (w 0x7162578a8d0f62 0xae617d84030812 0x2a7402089231691 0x56403282fb8126) (w 0x1d5400787a30106 0xfb2185c8990cba 0xfec0eb810d821a 0x1ba4093830b07e6))) (q (q (w 0x18408281730572 0x4a404680e1018e 0x3c04182fa81c3 0x2c7c594410580ca) (w 0x1604000858b01be 0x1efc03f807d01d6 0x37e093879b167e 0x1bd406380eb84fe)) (q (w 0x27436d86750dfa 0x38404680610cee 0x2e9428a87a082e7 0x1e340e284950806) (w 0x716257838b13e2 0x3aa15cc2b9018d 0x1ba43a987190d12 0x4a415c85d5013a))))) (q (q (q (q (w 0x31c0b980e1011a 0xe144c0870281c3 0x12bc37e86f5174a 0x18b4074810c81d7) (w 0xfcc1fd840d03ae 0x154380855701d6 0x37a02ac11300b6 0x27433a86fd0dea)) (q (w 0x31c13f80550cee 0x24ec3d840558db6 0xb54226838b0b82 0x2a3423b8b3f05ae) (w 0x1d4c38c86890226 0x38402a81c50dd2 0x4a42ab80c700c2 0x2ccc14a40df811a))) (q (q (w 0x1e540eb80e90ed6 0x71437480df07f6 0x44c063855708e6 0x4a404680e100aa) (w 0x2bf449f405580c2 0xb2413880a105ae 0x1a443ba8b8116da 0x1bb4093875b0e42)) (q (w 0x3860ac810481bf 0x1efc03f807d01bd 0x18437687050f36 0x1543b6808d018e) (w 0x2360ac814480ab 0x26f206fc0410125 0x223c268808306b6 0x1de403284d9090a)))) (q (q (q (w 0x1e0c3fe866513c6 0x88c3b887870f26 0x13744af40eb8efe 0x1de424284d115a2) (w 0x8fc13081d10f06 0x1ec416782d104ea 0x6dc3b18699151a 0x1d94075855708b2)) (q (w 0x5d43bf86bb0ee2 0x2b543c340eb8e56 0xac44d48a88820b 0x1fc0708643018a) (w 0x1ca434c879d0f7e 0x1aec11187650ec6 0xb5416b80450efe 0xe3c30e86f10e12))) (q (q (w 0x1bc450a8665151a 0x1c243bf87b10446 0x1dc408286bb00c2 0x3ac378877f0d76) (w 0x38602a80610e12 0x834259882f09cd 0x16944d485e7030e 0x49c3df8b3f00fa)) (q (w 0x2743b187290d32 0x2a3416a82d715aa 0x1c2435d82230de2 0x3ac07085df00c2) (w 0x15438487710efe 0x28c2e740e180c2 0x41616b858281d7 0x43623b85c70889)))))) (q (q (q (q (q (w 0x1cfc0a980d914d5 0x4a63b187290d32 0x4a40a980c30219 0x1dfc097866508a6) (w 0x384022811300aa 0x30c5b98294821b 0x1de437886bb0f3a 0xa52086c055021a)) (q (w 0x4342ef80ad0166 0x140a02ac0e100aa 0x244a056c17b02fa 0x27ec38140e18732) (w 0x2c0a086c7010e0e 0x229c37941298566 0x5d613e856a82e7 0x141de83a910d1))) (q (q (w 0xae620d8a96838b 0xb4217dc4191259 0xc541f4405780ae 0x88c27b430b8632) (w 0x1d94395832c877b 0x1f6221fc41b0832 0x219423f44e78672 0xf2e1e585508a3f)) (q (w 0x1b4c3b681a70f89 0x20b436045638d6e 0xbc01583ee8adf 0x1b340658638805f) (w 0x16de09384448b17 0xa322e7c0a10b4d 0x11922efc2a70346 0x58423f45e782c6)))) (q (q (q (w 0x1896422874a8bef 0xfb44d080af0a1d 0x1aee19088aa8d07 0x1f62370c2ad0af5) (w 0x1edc382472d8832 0x1e5e35983008f27 0x180a3ccc41d08fd 0x27aa3dbc615034e)) (q (w 0x18943a847bd9542 0x1f5651c847e8c4b 0x1b4a408c2a510ed 0x16c240cc76d034e) (w 0xccc181482d84f2 0x21364cc864e908b 0x16648380590f5d 0x294207bc31b01ed))) (q (q (w 0x1e6c539431b806a 0x1940a3485782a6 0x101420585c290cb 0x19a6076866890cf) (w 0x552438c27d13d9 0x2c07848778232 0x6ec4d1487b8006 0x83c04f804d003e)) (q (w 0x9d40ab81550422 0x12fe0e084be803f 0xbfa442cb3b1575 0xa5a455c301003e) (w 0xfbc2aa8351119e 0x8d44e948b58846 0x23165b389d2846b 0x11f211ac2350611))))) (q (q (q (q (w 0x22bc30d407380e6 0x51c084809a919f 0x41c05f410980de 0x5340a583c904f6) (w 0x2c16882cf00a2 0xbac5464107825e 0x1e46112879084f7 0x112222dc45b0709)) (q (w 0x178c27448d78732 0x7cc0f682c891b3 0x15be359856e83db 0x1c3a470c24b051d) (w 0x100433d48e78616 0x23c603b81548cf7 0x24163878af70e4d 0x2ad2488c11b12f1))) (q (q (w 0x24a489c7d1156e 0x22440eb49158056 0xec072810a924b 0x229c03987309253) (w 0x24e639a870f07e6 0x2c3455b803b021e 0x1ec439d493b924a 0x10bc40e8730927f)) (q (w 0x1cfc3ef8548903b 0x44c47b481d903a 0x18341f9881c91ef 0x50c2b58511021e) (w 0x2adc01d8b0d0216 0x2494448893b0e82 0x42c0a088f70126 0x249455b803b161a)))) (q (q (q (w 0x1a040ff809a8077 0x42a40ec0bb0282 0x2076089881d1286 0x207244fc89f0ad5) (w 0x1d0240ecab70072 0xec40e48f79272 0x2454087403b924a 0x44455b80390282)) (q (w 0x15ea0a0cab70072 0x23da40ecac50542 0x2c3408581430ada 0x249455b80390282) (w 0x1c3c39c403b8076 0xfc56341418e6a 0xd6458b414382b2 0x50c015810e91ef))) (q (q (w 0x1ab20a1c03f02b2 0x1bc214873f0fbe 0x1be439a870f0fbf 0x1cec0a183f31122) (w 0x26e01f81590136 0x26c10a88ab0d55 0x1c3433f873300ea 0x24a04dc8910df2)) (q (w 0x56439a870f0fbe 0x26c44886f9007e 0xcc47b80928287 0x43c05e80b901e6) (w 0x1c3c0e581430222 0x26c01f81590e6a 0x26c01f81590132 0x56408841438e76)))))))))) (q (w 0x1f7e0a183f3007e 0x624196803306b1 0x72c032806f021e 0x2f405c80990126) (w 0x26c0a183f30fbe 0xfc0ac87350e1e 0x7f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600816),(6,33853022344527157685223464),(8,1368201),(10,657604719695413264),(15,247607957383859204923966373902),(20,7342524800849396482188),(23,118761685377159),(24,133603213631623),(29,529893348842600477235247980630),(31,64684246725420150080806998),(41,918845935957803149),(42,136351723864161),(43,102814673133707),(44,133603213631627),(48,16644579511),(49,522480785875066930),(57,8412728714191080497305),(64,163421989087055435124835434502),(70,5792971277609987088524),(72,5050884557557899726109563908374667),(86,7718191139),(91,106115153797167),(96,626472924070831977511016300697),(99,46),(111,7416311777693990502540),(112,517972787932618802),(117,282280555275775397087943393303),(123,16376553667),(130,1012665177679282912195445588002),(131,990911227583766667),(132,4462667440744359578133654846775441),(134,1089976667638071334),(145,117660227911766),(148,66524815892497),(149,14942159969718018203654),(152,102265051635847),(154,12483518599),(156,47832715468825),(157,309521583517061521460642988061),(158,5838684185),(159,6862837346205176291371),(160,8301998689811487137878),(185,1135009367189028922),(186,139102986346675),(191,873798942822842502),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,14905419600110310195234),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(205,1026923531458674856),(208,8929188007554702639126),(214,10846928735012546469894),(215,10847144912192706764806),(217,11275657350),(218,12215181446),(226,133055336595591),(227,9150598488137263218840),(235,117660630597718),(239,10994736874783114616842),(240,10994736881380184383498),(242,11544125578),(246,59927343505434),(250,1094498968359362743),(280,2271877479334687806636249575604240),(282,73147133340640018621931634),(284,963853890657984601),(285,12886352016),(286,56522963911882987398283286),(296,11289668611578937106450),(297,11289920813158069854226),(298,282270278373146871828672757766),(300,7896044216647773003834),(307,950361788171845811),(308,1089971177462849682),(309,130304007536784),(317,563012080190742557),(328,3712052377263437794663902611128390),(335,123617129618052973334986786),(343,9298276038906229751864),(347,1134992877669023791),(348,136904567431383),(361,1089956881395236911),(366,2535548808413768866215935795871778),(381,133056008216777),(389,14497276099),(397,13356163207),(398,1135043461780471858),(409,16980541617),(410,1468220762355195910),(411,252561531298705554139634548742),(414,1135009370880311383),(415,117661167575174),(430,1135041812513890484),(432,32039338462675541940060166),(434,13691871370),(437,58830449516621),(442,123709823656081),(452,1135044011536818345),(454,9150593984536695742522),(458,1135044011537268916),(461,1135043453593067613),(462,14361845782),(464,12470512451469814947858),(467,117661972979858),(468,133055135768722),(469,133055269986450),(477,563016481593032760),(478,508966138500620335),(482,9187577550176570228888),(483,1135044011536842919),(485,9298280542512569057480),(486,54407565547911714012545164),(490,133606032556246),(494,7158178974346951868550),(496,35738087735325),(501,118761685803158),(515,20106946762928426961919654196513439778),(519,1338782651207984607975840436797446),(520,2434136767347830231678982132613144),(522,9187505488733838868674),(527,1134986279256989793),(528,8412692696941886718105),(531,18777373921608059592012769921887248418),(532,9187505488733100589209),(536,9298280542510287085736),(537,1117015867454570701),(539,5608355196091868127279),(540,6752183927553227538483),(542,6510272537),(543,8302012232500166361208),(556,8412557571358463312011),(557,121509323694222),(562,9187505493130475733149),(564,67128468243458542767206983551720685602),(566,12953510066),(577,124801482539046),(579,194620672491619),(580,194621209362531),(581,50583038287901),(582,16443531443),(606,108807788399861599707005000),(607,297137347494716231541116469282),(608,13282196226605859799080),(610,16644907208),(611,16644907176),(612,15638003880),(614,490951189429837850),(623,12550815916),(626,277331515939561726010775109666),(627,76472970819354333478969538),(628,13429788193594314162220),(629,139102986543277),(630,13356040359),(642,123709555220625),(646,8965919329282165276698),(653,563013181917028405),(654,1089973376687440040),(655,8412728725738905682080),(656,20771621605574722358532351492748804162),(657,112434676561689027270869044),(658,13724936103172250435636),(662,139104530211029),(663,16980533429),(666,1139547061408399532),(667,76171514087164425658622131),(668,9298276039463032750258),(679,1819518574713471015),(689,819721660151636018),(695,1116998272919207993),(697,14351864145614343323654),(698,12953428139),(699,14499438098204019736582),(700,869293696008462448),(701,14315123789751604543522),(702,2312442300355490579888528234397714),(703,14942159955973048975366),(704,15089733908562725388294),(705,15089887040847405711394),(706,837768498281513018),(707,1026942225236975816),(708,118477903405421912725274630),(709,125906296438807),(710,14499591230488700059682),(711,563012083009732650),(712,14794739135668052885538),(713,2312442300960211771139970346336296),(714,3187043),(715,139104933011672),(716,123709823328401),(719,3186987),(720,2150183021712667094620374800023562),(722,14942159963120948363279),(723,282280554095039643588122443794),(726,2028399433919380983149711151349784),(727,12550594707),(728,2515266397298923014271456770277404),(730,3350845),(731,6174687291),(732,2028448957264014187361744988487686),(733,14647165200672710262850),(734,3285347),(735,3285353),(736,14942313105852063088706),(737,15052993570294320398402),(739,118207567044691),(740,1099011914909311159),(741,30226687643572036574920720),(743,282280554095039643588122443799),(745,9334921798841735151766),(746,80273610948710),(747,1089951383434608754),(748,80273610948720),(749,282281160218219465731658104847),(751,544992183451983894),(755,9187505493130476003485),(757,80273610948714),(761,122408203798455938494070850),(762,227),(763,123709554925713),(767,12282380465),(768,118210050842771),(773,1099011914909532372),(777,810742502202146832),(786,138553498378336),(787,5313225305311158861840),(820,118761685704839),(821,2515318406800537372743199611224130),(823,819735405792378934),(825,837749804301860922),(827,864771402066083904),(829,66526292623385),(830,36574286196933771584348221),(832,963869287847886934),(833,73450582442805770187129014),(835,37783396497502685851615297),(837,1121515062189375570),(839,1026919683100868776),(841,544997681681260569),(843,123157516566545),(845,2515308503280075520234416035397666),(847,1135006073687965820),(849,2150183023526277184971203076702218),(852,100065222598710),(854,544997683224911928),(855,554655172533130406168439644296),(856,1013428126947156118),(857,1116992773347090489),(858,1000292125770471208420668547106),(861,123160135016604),(862,68727597703193),(880,960678044181140015910979174434),(907,15100805213),(909,30790016974873),(918,76472970819354333613318338),(924,8412728714190879137937),(964,1008885488952279089),(965,105562780344367),(966,6980165699),(967,6980165667),(968,62125561430033),(969,864776897878794299),(970,1117015863091576921),(971,1116992773347090480),(972,123709487841433),(973,483350),(974,136351925075990),(975,12550815771),(976,544999334170386520),(977,9664512097),(978,20771479616320841815933116225465679906),(979,307042983687456028022492430370),(980,463901001410535466),(981,13557612566),(982,133603213631638),(983,133603213631658),(984,62126769504303),(985,85769423954013),(986,5838954551),(987,819734300173066256),(988,2028404386284037923462673126735878),(989,100617260548135),(990,7969961829223347151000),(991,483342),(992,481917598943272974),(993,8965991420966902775942),(994,544971292731129894),(995,544997684566941737),(996,3691192334),(997,123708011053084),(998,8412728726838417309849),(999,136904768675993),(1000,963850593868234838),(1001,12953395345),(1002,68917073748280760425775261),(1003,626466576952119163117052018711),(1004,9335079445721964413122),(1005,100609340956698),(1006,16980418780),(1008,9150593984536427307062),(1009,136905573982361),(1010,1121529912374952103),(1011,9150593972441799458873),(1012,14315123807345938333762),(1013,2072805),(1014,106115422896301),(1015,16309330098),(1016,102816283852946),(1017,6752183951195412414550),(1018,14430003350),(1019,1139547611231699122),(1020,15101075609),(1021,1134992872366907451),(1022,68723839205405),(1023,837755299443515453),(1024,544997684231585830),(1025,1008869545362612320),(1026,123155772080155),(1027,15369650290),(1028,1135044011536834727),(1029,76171477310770965713387576),(1030,2040037),(1031,102816619348115),(1032,73446708122085550532780070),(1033,12282093703),(1034,138553498763357),(1035,481918149437284378),(1036,100063074705447),(1037,35737886384145),(1038,16616688747294723750950572454926540810),(1039,11879669898),(1040,2028404384168011861222355525255174),(1041,2170465435547780508135207559380998),(1042,481917598876090382),(1043,1116998267818156087),(1044,111607678853218),(1045,563016481592983602),(1046,2515308499047396165929477815418908),(1047,1116994970223206443),(1048,2535600816102142132265419658395682),(1049,463901001343385614),(1050,563016481593065532),(1051,463924642386993199),(1052,66524816007216),(1053,544997684231733304),(1054,35738087784477),(1055,16980344949),(1056,11419275138694105665279225301307527153371190722594),(1057,517967838720778295),(1058,16980541633),(1059,9150688575524651630772),(1060,1008885487811026959),(1061,139096073445464),(1062,105563585773582),(1063,102264245444630),(1064,9664208945),(1065,79169199677487),(1066,563012083009683516),(1067,12483526678),(1068,118761685852310),(1069,123709488177302),(1070,66524144877593),(1071,7084252354570109820987),(1072,8412710711340798935190),(1073,13557358727),(1074,66496823744058005491163275),(1075,123314123386405014953541657),(1076,118211594076295),(1077,9187505493132019597506),(1078,7084387452663326171179),(1079,133055471313042),(1080,136901345829031),(1081,105560834596928),(1082,136903694131305),(1083,3959660558),(1084,4612231017211802509372),(1085,117657945956491),(1086,123157517303862),(1087,1094498968627724434),(1088,819734300642893839),(1089,100065222246415),(1090,16949685328359529442341665865445228578),(1091,8154384215269987958920),(1092,68725986967626),(1093,1121520016703504534),(1094,13288718411),(1095,563012083009732682),(1096,12953297049),(1097,6174621755),(1098,3959660566),(1099,237590),(1100,6510280733),(1101,5838921754),(1102,106114214731921),(1103,139104596271192),(1104,11879637126),(1105,1171478),(1106,68725987016733),(1107,8389402712),(1108,544997684231815238),(1109,30225580753343826241011726),(1110,13288169487),(1111,123709554892945),(1112,544983387359035417),(1113,118761685926023),(1114,1121514516997415062),(1115,15101296729),(1116,16712007769),(1117,14832836705),(1118,136905574064343),(1119,12282380456),(1120,3959832618),(1121,136905573966035),(1122,4908788834487560870160056357888114),(1123,13623853138),(1124,47832514355250),(1125,136904298406033),(1126,1139547611231781084),(1127,8929237560349105733648),(1128,100617260572807),(1129,1237006),(1130,139104933011692),(1131,63227757674522),(1132,14315231909132372639788),(1133,136905573965977),(1134,139104932790485),(1135,68727597441077),(1136,517946396431925270),(1137,76473561164708137047490754),(1138,68725651284021),(1139,14497112150),(1140,508942495712141337),(1141,117269494144196338226946082),(1142,12282380423),(1143,123617277192009961460531234),(1144,1744969739),(1145,123708816728209),(1146,123616539322239865447612450),(1148,5838708761),(1149,1823994135250690054),(1150,8412728729037172129949),(1151,5838921742),(1152,8412728726288393060509),(1153,139102986543307),(1154,1089988770655010866),(1155,133603213631642),(1156,63228093325338),(1157,2029367053930761338907),(1158,7383104138712821802452667733532716),(1159,68727194738717),(1160,3691225113),(1161,64684431246904081698046038),(1163,119304729845785),(1164,544999332492271641),(1165,8389279773),(1166,842257796472168470),(1167,63227824889878),(1168,35738087759897),(1169,9335079443521531822237),(1171,63227824889926),(1172,6752269527285920596103),(1173,1094493471136882835),(1174,133055404237001),(1175,563013732679901276),(1176,1089989871509602502),(1177,74960116241692341310070841),(1178,1139544311555875029),(1179,972895730301067417),(1182,1378133375638200343),(1183,963817603619815471),(1184,7564079388915934544008),(1186,1117025756146180201),(1187,4612231017211802509404),(1189,8965991420965225054342),(1190,102815746990219),(1191,122105197422654854925770786),(1192,123709823656093),(1193,68723839295536),(1195,118761684885527),(1198,1139531660124684344),(1200,68723839295544),(1201,139104932503720),(1202,139104932823221),(1203,1089973926376145066),(1205,1269782),(1206,7969754636150751019153),(1207,9298280542512233480392),(1208,63227824889881),(1210,136905506881717),(1211,14351864159359312551942),(1212,3691200537),(1213,626472924476808986263375126680),(1217,119311374639250),(1218,32039338462675541940101126),(1219,30226318708690562383929350),(1220,123616834470152191827386402),(1221,1103448436743397464),(1222,12953297041),(1223,1026942225639629000),(1224,819735406262214710),(1225,12550750355),(1227,1121529913046376658),(1228,237582),(1229,118211057164423),(1230,824241198402494478),(1231,1103514961828012178),(1234,481917598943272998),(1236,2089335797133173826439968242941962),(1237,1139544861177446556),(1238,837748699420827695),(1239,1876088),(1240,11031603344631304355874),(1241,517946396499173414),(1242,29922832695026112912244742),(1243,8744666513181148037259),(1244,563016481593163832),(1247,1008906378531954727),(1248,136904768692437),(1249,517973337956999210),(1250,563013732679901244),(1251,119311374540934),(1252,463901001410535438),(1253,102265051283483),(1254,10469900315),(1255,15033565286),(1256,562985691509047338),(1259,1139547061408858292),(1260,864790096045736000),(1261,121510397894802),(1262,85771571437596),(1263,16980541612),(1266,9298248963432396005392),(1267,819718361281486902),(1269,7969961829223346929810),(1270,16712106151),(1271,544997684567400496),(1272,4464621031976145002543),(1273,9187505488733570433170),(1274,486447590205251631),(1275,9335174031210213556381),(1276,123709823656089),(1277,517972787932479526),(1279,125909115519065),(1281,1117015867252736089),(1282,134704335896755),(1283,8929233021562488823895),(1284,16309174450),(1285,1089973376687440038),(1286,7969808679346547925128),(1289,136905439764681),(1292,517972787999858726),(1294,111064164450439),(1295,74961665925842512922214550),(1296,8412728726838350250144),(1297,1135043453861634153),(1298,14462490573459618586630),(1299,136347026014313),(1302,9298122849998177460310),(1303,102816283811987),(1304,118209782366361),(1305,6493974576207536177291),(1307,63779392733271),(1309,15101075601),(1310,133603213631665),(1311,1135043461781430389),(1314,9150404784419448447030),(1315,111612980969628),(1316,544999334170386488),(1318,12953264273),(1319,68915893003520062491336849),(1321,544998782669103126),(1322,9187491977930661314694),(1325,2028374673607142817089751238328326),(1328,170161290386944800003175935223805742743586),(1329,544983387358937113),(1330,517946396499173398),(1332,98967590600810),(1335,117657945169943),(1336,837769589873303595),(1337,102265050841115),(1338,963872585039691799),(1339,117659959230487),(1340,684577383084515351),(1341,837748699420811286),(1342,98967590600806),(1343,648550785088839695),(1344,1116992771199459367),(1346,139103322177693),(1347,47832514355238),(1348,136123914136696357036982884273683326713862),(1349,94011465785382),(1350,62126769537071),(1351,265742617134940179),(1353,16980582581),(1354,3154296849),(1355,16711983320),(1356,4612194984015730008111),(1357,8302030247994227081244),(1358,7084324431411037716620),(1361,106114483224721),(1362,117659959230490),(1363,3154329617),(1364,3959808017),(1365,100616455266439),(1366,66524816048153),(1367,90068884532268669761585190),(1368,123315045737123898500644930),(1369,136905574064281),(1371,7896048723000072126550),(1374,270248417060904986),(1375,4612167954169078308890),(1376,2028404386283927211470834052063238),(1377,15101075613),(1378,14351864157160289263626),(1380,68917073743771113484451993),(1381,481918149437112331),(1382,139103321694361),(1383,53331817357341),(1384,112434676557185976996626482),(1385,139104933011676),(1386,563012080190840879),(1387,123708011577489),(1388,108807751488354105707266086),(1389,35737819275281),(1390,68727262158908),(1391,481918149437308975),(1392,168799994745461830155495944966730982686754),(1393,963849490866233359),(1395,19940691821695221934719340174572306466),(1397,9187505493130475708561),(1398,2028404388097315963414624241598479),(1399,1135012665723912256),(1400,9150404801458388541468),(1402,12550815766),(1404,9297978736459637071920),(1405,68727597703255),(1410,35737819226129),(1411,100065222516762),(1412,8121000024),(1413,960671696029278924051612762146),(1414,1269911),(1415,100065222246429),(1418,1116946040076558353),(1421,79172353777679),(1422,26391433494545),(1424,138548129570904),(1425,1103514962096447634),(1426,85772310036623),(1428,53332488675387),(1429,100608535552014),(1431,98410250453018),(1432,481917599077490714),(1434,68723839295535),(1435,2250768515762013560846),(1437,256731570193645609),(1439,6510190618),(1441,6383294111765278867592),(1442,475425498677160138348350767243),(1445,720662261773983880),(1446,10470252679),(1448,20771215915288153484462613428554760226),(1450,1135007168165773366),(1451,102266795638811),(1452,481920898216353809),(1453,13557612559),(1454,3154354193),(1455,68725987008571),(1456,136351925076011),(1457,3154403342),(1458,544997681681326127),(1460,133603213615258),(1462,58827831918639),(1463,73449327915570172111880239),(1466,7181320203),(1467,1026919682966642856),(1468,4243233079294842822703),(1469,102264245927983),(1470,1116994969954369592),(1471,16980541621),(1472,102262097961003),(1473,12148154512),(1482,110510449180807),(1486,963849490866233370),(1488,810746350761476216),(1489,139104933011624),(1490,2515318406800869481699318296150082),(1491,138550948364315),(1494,1135009369000632363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb204dc8bb1419 0x78c02f837701be 0x52c05e80b90fa2 0x1cd4387806d028a) (w 0x2f60ac803b0246 0x2ec0a280651225 0xfc0ac803b0d02 0x1a0205ec0bd0246)) (q (w 0x5240a2806d0136 0x50401d803f0e62 0xee05e803902b2 0xec05d8b430d01) (w 0x2f401c8159007e 0xfe03a88d28077 0x23c085406d8076 0x1b401d8159028a))) (q (q (w 0x48c0428ab680db 0x15c3e8408f8076 0x23c03680b9010a 0x8da01dc1230076) (w 0x55a02bc191032a 0x14444ef406d94ee 0x195453b8896811f 0x26e182815f02ca)) (q (w 0xc0417382e31039 0x46c1118a8d02a6 0x23a4319803b0caa 0x19fc399809b0df2) (w 0x1f457186c70e1a 0x88c4e4403b8d56 0x26e35586c70df2 0x26c182816500d9)))) (q (q (q (w 0xec4e4409b8076 0x1aac04d860d044a 0x22ba01dc7370d8e 0x26e2cc87d9085a) (w 0x15f205dc0a10af9 0xa7412a40bd84e2 0x144426b867c8217 0x1ce0ae8072821f)) (q (w 0x1cea091c28115b1 0x4fc4d6403b8076 0x16e209fc2110426 0x224c05183af0096) (w 0x55400c8b3f0916 0x11dc1a4811902a6 0x640ea88208283 0x54c0aa82c90092))) (q (q (w 0xfd41fc85c28287 0x47416c82c88293 0x1f6423c8358853b 0xfd6289855c875f) (w 0xbf4113822b0dc1 0x21ac23d422785fe 0x4b409785d88917 0x16e64b582d0825b)) (q (w 0x195637882a50db5 0x19f60c58189046d 0x1aae23f842d1441 0x5dc3288659003d) (w 0xbfc18089990422 0x1ce410a80c7109a 0xe44e3401f80ea 0xdfc00f8093070a))))) (q (q (q (q (w 0x11fc2cc841d0f9a 0x1bb200fc7f90d56 0x92c16546ab824e 0x1b86111820c8d8f) (w 0x1cde03d82251391 0x1f4637789a50eed 0x15ea3efc2d5030d 0x53c56282c705aa)) (q (w 0xa2c4bb8b0a903b 0x20763dc881d02a6 0x6f414482bd05f9 0x207c18148218372) (w 0x1e6a449c2d1109b 0x2cc59248f78196 0x106c55980f08167 0xc8c1aa85369227))) (q (q (w 0x95c13083950992 0xc5c18a83848647 0x60e12f8183007e 0xd5605b884902ad) (w 0xe1229bc8030e8d 0x15b44b7480386ca 0xc9c1bb8379086a 0x3941c283650642)) (q (w 0x60c40980ed0066 0x4cc449484984c2 0x212412f830502c6 0x72c5bb85b89127) (w 0x9841ca880d0186 0x29c2bf491584ae 0xac402381870a02 0x54c0ab82e50ab2)))) (q (q (q (w 0x1c0c31e82ff0602 0x138c3bb868d0e3a 0x156627b849509b2 0x134a492c223018d) (w 0x88c1038703111a 0x1c0a49cc157018e 0x156449c84d9124a 0x14e1bd80528ab3)) (q (w 0x2641c2818f02c2 0x1ec30c8323012a 0x204c06186b702ae 0x60c4248033004a) (w 0x2540fc81e48d6f 0x1ec30f82d103f3 0x54c0ab8113018e 0x30c11f86b70ab2))) (q (q (w 0x940728813002e 0x12b40c188930066 0x245412b8261072a 0x1ade23183648ab3) (w 0x1adc23d890310d5 0x13aa449c80d070a 0x224c2ac44eb88c6 0x212401988130012)) (q (w 0x10a407841838306 0x18c32f4559882a 0x1972424c11b0cc6 0x54c42488938236) (w 0x1c1c54686b89093 0xf041d449158efa 0x41e2358106924b 0xb420f1c1e30405)))))) (q (q (q (q (q (w 0xd74489493980a2 0x1e04111870a86bb 0x21bc49285509227 0xc0c0e5832290df) (w 0x24ee12b8261072a 0x40c35d84c90aa9 0x2534135816f0ada 0xc14181880d16ee)) (q (w 0x1564083816e8207 0x63c0e585550182 0x203400780030206 0x1f62060c3050606) (w 0x1fe423d80f11426 0xc0c52780c114aa 0x95c12f82611276 0x20340c1800f0006))) (q (q (w 0xd4422d84588183 0x2122081c80d0986 0x203400781031246 0x41e2a885110aaa) (w 0xb44028814d1091 0x2fc028c1530226 0x24e40a546bb8186 0x212407d814b825e)) (q (w 0x14c408386bb00a2 0x30c11f85510a22 0x97c0c1826104ae 0xe141f2833e80a3) (w 0x1442ac832106c6 0x60c406800f0006 0x14606188a304be 0x41e44385590795)))) (q (q (q (w 0xcfe001835d0d5d 0x3a419f847b0d5d 0x4440ac8848867f 0x15444b78511079e) (w 0x41c19f80f10122 0x203400780030186 0x187c31386188123 0x2443c5815700f6)) (q (w 0xc8c0e584c3039a 0x60c061825f047e 0x31c12b8395095a 0xfc02882610182) (w 0x14617585fa807f 0x1d3431a89710e61 0x183c3c48b1c8123 0x193c47c86f88183))) (q (q (w 0x1b1423241078c5a 0x7361a584be8307 0x13b42b6881308b5 0x63c16884311142) (w 0x225432b425f8606 0xcfe0b5815f0dc6 0xd763a587890421 0x30c05b833f0609)) (q (w 0x225454a85fa867f 0x58c061839594f6 0x31c19f80c306aa 0x29fc09f433f860a) (w 0x2c74302413f841a 0xc0c10a813e86ab 0xcfc14b819d018e 0x4fc4d68354827f))))) (q (q (q (q (w 0xa5c0ce80c71476 0x8cc5d0413f867e 0xa5c29d83030386 0x21c4030833f052a) (w 0x18419f8295052e 0x67409f874b0182 0x31c05b833f052e 0x4fe5d1851c8183)) (q (w 0x8fc288853709fd 0x28f42ff83330e9a 0x31c06080b70606 0x28f41c48322816f) (w 0x2dc030830308da 0xfc14b40b78182 0x7dc12f43238526 0x20242e9830303fe))) (q (q (w 0x3040308323007e 0x97c3f684de84bf 0x28bc52a425f8182 0xc43f682950fca) (w 0x184191825f04c2 0x1eb2030c0c1016e 0x2c3448340b78b5e 0x63c45f40c18f5a)) (q (w 0x1be4070870684bf 0x1c1a199c7030e02 0x18e381870100c6 0x259a19fc4c3117d) (w 0xfec3d04355832a 0xf3e0d883228713 0x25c04a803902e1 0x11b61118b808863)))) (q (q (q (w 0x1422209c413087d 0x12641ea443f8a4e 0x7e0b3801e87ab 0x42225fc1790b41) (w 0x1b340c1410982b2 0x130e29d80548307 0xaba276c0e91169 0xcec19642af8a76)) (q (w 0xde61bc83648ab3 0xc8a0cdc7eb0335 0x28144f645a1833a 0x1d3429b84a68ba7) (w 0x21743a745ff8e8e 0x1bc2313c6c90c6a 0x8ea357c62b056a 0x99428746bb8126))) (q (q (w 0x9bc12a4731874a 0x1f96147828d0f13 0x1dfa32ac6550d7d 0x21263698705054a) (w 0x25820a0c4530281 0xe4c48d485d854a 0x193417586f2910f 0x2cc22d47fb8ff6)) (q (w 0x239c27383e89143 0xac418044e787a2 0x170c0c38989116b 0x2b72208c4110b82) (w 0x1e9620184090f4a 0xea49dc0db0d9d 0xe120ebc1d700c2 0x27bc36b49438056))))))) (q (q (q (q (q (q (w 0x12fa4a4c6d30d9e 0xb1c162804d03d2 0x12fe288892e858b 0x28224a6c8f30a3d) (w 0xf7a131c263074a 0x25561cc892701f2 0x1c0c36888390ef1 0x1bdc37f87d892b3)) (q (w 0x196c32987d892b7 0xf543b0495f88ce 0x25a60938a7287ab 0x25be17e8a8d1091) (w 0x222c11f89050915 0x14442758197124a 0xb3401f89930ad6 0x1db2245c56d03f6))) (q (q (w 0x1cec3be877501c2 0x65424588469117 0x24245ce448b8ad6 0xd4c2a68095128a) (w 0x3c22d87d9138e 0x12b45a681330166 0xccc445822309ee 0x15942258061032e)) (q (w 0x31c089820103fe 0x264c16882cd047e 0x122c23384d703f6 0x139c1f288a08167) (w 0x13ac0cb80b310c2 0xb44166845f0752 0x122c23381fb1326 0xd4408188028167)))) (q (q (q (w 0x267403a85550992 0xc8a081c0c70446 0x63c43580090366 0x40c4454201832e) (w 0x139c12f823f00c6 0x14440c7880f124a 0x8040cb80610916 0x65405989d70ad2)) (q (w 0xfc12f410389d6 0x65405989d70206 0x15b42338132807f 0x16448380b703f6) (w 0xeba02cc03f0f5e 0x2ce0cb818f098e 0x80a05bc1fd0d75 0x264038878b1516))) (q (q (w 0xd405980c7016e 0x118c14b819d0022 0x235440984670012 0x119c42b401180c2) (w 0x4600880c300b2 0x193a038c07b018d 0xaa415a864b00c2 0x35454740b38c42)) (q (w 0xda41b884ce81ab 0x7040dd84a68207 0xe8c20b83ec8267 0x1bac24286e883fb) (w 0x80e4f386d08403 0x1bea12fc1d90f51 0x1bdc37f88e30716 0x1e8428883410e16))))) (q (q (q (q (w 0x28621a0c4d909ae 0xd0433585c10a9e 0x20ec25786f50dfa 0x136c26c84dd0f42) (w 0xecc1dc84428683 0xd0638087a10682 0x7821a9c5e10981 0x20a41c243698b46)) (q (w 0xd40ce8a1909de 0x1c0c3828707090a 0x1a2a01ac08500c2 0x22e425684a507a6) (w 0x1c1c3808703090a 0x18b21d7c3f300c2 0xfec20086fb115e 0x1841f983af0e12))) (q (q (w 0xa5c06181a0875f 0x19dc3808035075e 0xd0201ac0610df2 0x134c57587090802) (w 0xe1409c835b0c9e 0x1bfc07280330c5a 0x76438280850dee 0x18435286db0e06)) (q (w 0x6865b782988273 0x18435287030272 0x18437c86fb0182 0x1c2c008856c8273) (w 0x135c26c816100a6 0x8542698099012a 0x1c0c38281d9041a 0x9c43180c706b6)))) (q (q (q (w 0x21437d8139033a 0x4603080c10db6 0x8341ad84f309a5 0x764382819d10c6) (w 0x14e35286db0e06 0x159c38485110711 0x2aac3164139919a 0x112c030847707fa)) (q (w 0x135c26c870b0272 0x184381835b09a6 0xe1401981a08273 0x76438287010272) (w 0x30435286db0e06 0x304042805300c2 0x19dc37c801100c2 0x1122008c03500c2))) (q (q (w 0x1e443824035824e 0x1b6c03081d90c0e 0x14e06380610e06 0x103c05280d302a1) (w 0x13f4139807b16ea 0x1c0424283330732 0x9fc06380c10e0e 0x19dc00b86750dea)) (q (w 0x4402982bb0c0e 0x4603087030df2 0x186c029c07b1155 0x88402941398e4a) (w 0x54640f81f880a7 0xb420d0c863052d 0xbac32e41f982a2 0xcc0d042998ee6)))))) (q (q (q (q (q (w 0xc5ca4333870a 0x1a243a980528683 0x1cca1adc6150e32 0x125c248875f146e) (w 0x1c3433f80528713 0xc00280110c1a 0xebe0608389018e 0xcce199802b0341)) (q (w 0xece30a80e10c2d 0x1ec38e868d1155 0xebc1ad83b301c2 0x140088851018e) (w 0x38606083890006 0x3841adc6950271 0x140088851018e 0x38606083890006))) (q (q (w 0x386070823f11d9 0x18d415a87b10e95 0x101a1d9c74f075f 0x1c8434881ef0772) (w 0x2ab418085490efa 0xdbc15a854b0d26 0x10f439f43d388ee 0xc002801107a6)) (q (w 0xe2c2e086b487a7 0x113454689f10d5a 0x190c311862f0c7e 0xecc23b836f07a6) (w 0xe2400180050022 0xad4356436f9406 0xdbc3b8876d0c76 0xc00280111406)))) (q (q (q (w 0x1dc421b876c86df 0x152401f808e8767 0xdbc15a86931016 0xfe00180050022) (w 0x1cfc3c189710c85 0xdc428a85ca87a7 0x249c4f887a10662 0x18cc31786410c7e)) (q (w 0xe2404483d3007e 0xecc070836f08e6 0xfe00180050022 0xfdc4f883710b95) (w 0x18cc317863f07fe 0x100415a893e8663 0x128c28143318662 0x11c0908a89081e))) (q (q (w 0x22ac13a82b112aa 0x88c54687b1027a 0x1a64321877f0732 0xcc439f87290f06) (w 0x5c13f83b3007e 0xaec00180050022 0xdbc23983890112 0xfe01880c701c2)) (q (w 0x8da044c11b0c41 0x26400f80b70326 0xf242ac433182ce 0x24a44b680370866) (w 0x2dc11b81930386 0xe419880e50132 0xde0308009010a 0xccc0ac8151148d))))) (q (q (q (q (w 0x21401c80370006 0x240a01bc03f01c2 0xe140fc836508b6 0x38404280031012) (w 0xc8c01380310636 0xde01b83cf117e 0xfe37189530ea1 0x2de4a98bad1181)) (q (w 0x10c201fc03f02e6 0x85442980850212 0x44428803e81c3 0xdc00180c7000a) (w 0x4c4070803e8213 0x184084894102b2 0xdc00180050022 0xfcc1bd8377018e))) (q (q (w 0xb419084c90aaa 0x9f409f8333004e 0x39414a823f13da 0xd9401b8aab0362) (w 0x54a013c0030666 0xd04264402d94ea 0x1d4201fc8130aaa 0x386371874b15aa)) (q (w 0xd0421a84c91381 0xfe0138813007e 0x88c48989610dd9 0x88c05b41098602) (w 0x2e044e887808263 0xe2c2e041318262 0x11dc22b82e9030e 0x96454683870556)))) (q (q (q (w 0x1bb431586710de6 0x3841ce81310dca 0x30c11f897b0212 0x6c414b82931416) (w 0x17d401f8191036e 0xc002801100c2 0x9e01380c7006e 0xfe355813d0c7d)) (q (w 0x11ec0ae837708e1 0x10fc4cb81a108fe 0x23442468a051646 0x140728ab3085e) (w 0x11ec1bb83648213 0xb209fc0030263 0x5343fd8969058e 0x10ac435898f06f6))) (q (q (w 0x4409a823f027e 0x1408480bf0006 0x2824004849f0666 0x14a41d3852b0a4e) (w 0x17d4284402d800a 0x4d600283a7005a 0xb409a84250aa1 0x4d61f9891e805b)) (q (w 0x18e454b89170ec1 0x25a4575884e827f 0x8fc05b417382a6 0xa4c111819112c6) (w 0x14008803f1416 0x2de06381d70006 0x6c445f88710a39 0x2de0168109016e)))))))) (q (q (q (q (q (q (q (w 0x2405b8a7502e5 0x31c08481d7027e 0x106c334402d805a 0x2dc01b802d016f) (w 0xa5c2e98294805b 0x9e01380ed10d2 0xdc01880ed0389 0xd62013c02d004e)) (q (w 0x21a2016c33b007a 0x2c43d6403181da 0xf613081f510fe 0x112422383b10741) (w 0x26205bcb3f06c2 0x240428039003e 0x16641bf87cc8073 0x150c420408588fe))) (q (q (w 0xfd2084c2ad0566 0x2934327413f89de 0x2774277855f11de 0x2ac40e086470cb2) (w 0x194432c85450972 0x192a0b9c0b30a26 0x5ca0d0c061053e 0x684327417388ea)) (q (w 0x196432687fb05be 0x19920d0c5570c8e 0x19940b984750776 0x9c423441738cae) (w 0x151c52484bb1062 0xbc20d8c4e30a26 0x42413a81a10576 0x170c2e085b50362)))) (q (q (q (w 0x20d41fa84e309c2 0x24bc32886470cb2 0x199420184090a26 0x1512084c1730cae) (w 0x144c0b98109027e 0x24bc32f41098cca 0x192209fc6650a26 0x5a42fd864f00a6)) (q (w 0x1944323865902ce 0x5ce09f81090e2e 0xfcc09f844b08f5 0x19940b980b30776) (w 0x1ea42ed41098212 0x122209fc1d90f82 0x61c2ca85a51066 0x4fc10d821f0af6))) (q (q (w 0x11f209fc1d91532 0x50a0b9c47f0e5a 0x28414186cb0d86 0x54c115826f02f2) (w 0x254c17e82c9058e 0x298c3a741a185b6 0x25da0d8c6c90c6a 0x1e60ab815300f2)) (q (w 0x11f20e1c1611299 0x248456041f588ce 0x1b544e4876e83f3 0x1ae4112807b00c2) (w 0x231211bc77d0c36 0x8d212cc1651546 0x244432042359546 0x57c33180610daa))))) (q (q (q (q (w 0x2ac11b8259046a 0x198a055c0af04b6 0x1ec30d815f1222 0x1ae418280cb02ae) (w 0x15ea057c0610daa 0x84c107819f0432 0x45c1688ac503a2 0x1c9434a815702aa)) (q (w 0x198c03086d50ebe 0x5940ad861b00f6 0x1ae40578641060a 0x184055826904da) (w 0x32c52686408157 0x44c03086d502a6 0x2bc553861a815f 0x2ae05581130d72))) (q (q (w 0x1ae45538a4d0c35 0x2bd2057c0ab0f3e 0x18436a80cb0156 0x1e6a055c0af0c82) (w 0x83409382cb050e 0x18436a8307042a 0xb4a057c6ef03b2 0x2be057816b02c6)) (q (w 0x1dda08bcaa90c35 0x2be05586b9015e 0x1b5410a825f016d 0x1a5400085d100c2) (w 0x5943b783090e4a 0x1f406d80d10c82 0x1efc0a988f70032 0x1ae409380610daa)))) (q (q (q (w 0x2ac37780af0e9a 0x2ac37786b9022e 0x2ae3d8877c8003 0x438386b90546) (w 0x168437040af8c82 0x2de16b81eb0dde 0xe2c3c185c30b06 0xad4155844d089e)) (q (w 0x1ec454684770562 0x1d7c39286950efa 0x45e00087070d72 0xaac1c380b70821) (w 0x1c9434a87b1151a 0x438386b90ebe 0x10343c1840b080a 0x11cc08b8a070efa))) (q (q (w 0x2be05786d50c82 0x7ac37785a10419 0x438386b905ae 0x1c1c35c821705fe) (w 0x87445a40b78002 0x8843af835a822f 0x1ae400087070c36 0x83e0008914833f)) (q (w 0x54c08a8aeb0cc5 0x1fc2bd8573018a 0x1e0c45580b700fa 0xad415582f90daa) (w 0x45c39387610546 0x1c943af80530c36 0x438386410d2a 0x83c057874d0d72)))))) (q (q (q (q (q (w 0x438386b90156 0xbac39c86628157 0x186c057c09b0f0a 0x1c9c3b0881b05fa) (w 0x405587070d72 0x1ae4111877c816f 0x4e2107c0010e0e 0x1d843af86950136)) (q (w 0x438386b90e4e 0x175a10cc20f0156 0x27401c801f1466 0x4e445580750b4a) (w 0xbac0c3866302ba 0xbfc10c878505d2 0x1e0c15982ad041e 0x1d843af87250d2a))) (q (q (w 0x2ac38386b90e4e 0x2ba01cc0b70002 0x438387270ec2 0x1a5417f81390156) (w 0x438386b90ebe 0x27411088ce813b 0x10bc00087070d72 0x173a01cc0ab0072)) (q (w 0x1f445b681bb050a 0x1e6c35c875f0eee 0x9d437782d70dde 0x1c1c11187b1151a) (w 0x15204ec6b90002 0x1b5439e81c509da 0x54c06180d101a6 0x2ac01c874d0242)))) (q (q (q (w 0x83426684f6815f 0x6ec0e084530236 0x1d343bb818705e6 0x88c3d88a8d04ea) (w 0x1c1c3af86950072 0xaec2d986b90002 0x2e433e409d813a 0xfcc0888099005a)) (q (w 0x113419684770082 0x170c0378065075a 0x5641c584ad153a 0xb9c0f9866309ee) (w 0x1d843af872503ce 0xe1c54680ab0e4e 0xe435c874d0446 0x24ba016c0010e0e))) (q (q (w 0xd240a48411076e 0x229c59a8451155e 0x61c04e81bb0566 0x9d43a68387005a) (w 0x1f42c087b1151a 0x2bc2d285a300fe 0x88c39288ab00ea 0x4383875f0072)) (q (w 0x63be86950d72 0x67a016c3f31131 0x9dc17e40018002 0xe64c488ef138a) (w 0xa5a04ec53f05f9 0xe5c28140ab91a6 0x17942b985bb048e 0x13c427487a70bc6))))) (q (q (q (q (w 0x12c00e81f1037e 0x2864109820d068e 0x2be24284d506da 0x2de1f9883f0f41) (w 0x18e431f84190fb2 0x18ec20d86430c62 0x18b456b85f88173 0x8540638223044a)) (q (w 0x18fc25784d909ee 0x18ec31e80b90c8a 0x31a05cc41b0c86 0x272431d411193e2) (w 0xb6454286208273 0x11ea0a4c62d0172 0x524322419f8172 0x18b41118953151a))) (q (q (w 0x526063863f0c56 0x111428683930f79 0x112c0a480b90182 0xd441e541bb8c8a) (w 0x190c1c983e90aaa 0x112c05c8835088a 0x6ee0dd80010c8a 0xd4441a85550c85)) (q (w 0x188447e84611262 0x18c431c80010236 0x6ec322844b0172 0xbc4638a1c83cf) (w 0x3041f480ef0726 0x23f419c892b10b6 0x52405c86310c72 0x79c044802f8896)))) (q (q (q (w 0xbc31040898376 0x1914316808905d6 0xbac31088fd125a 0x18c431c86450112) (w 0x24b2017c62d0172 0x18e431887d90172 0x1adc4cd4089805e 0x304077816d0006)) (q (w 0x224495885b0a3e 0xbc23184670fb2 0x52405c86310c72 0x89409c402f833e) (w 0x18fc030862900f6 0x1412044c0c7005e 0x17e205cc02f0172 0x1fa2044c0b90112))) (q (q (w 0xb7205cc44d089e 0x92409f413983b2 0x4fe09c824b0482 0x526030857506a9) (w 0xb4408980611549 0x9ac181416d8aea 0x5b20cfc18f0ada 0x2c543a7416d8ff2)) (q (w 0x18458341bb8c3a 0x7dc168811303cf 0xec18281650606 0x22c431a41f380c2) (w 0x1d3a0fbc4770d92 0x112c50181f708ee 0x8cc0ff819f11aa 0x5b4030803b0606))))))) (q (q (q (q (q (q (w 0x7cc2ba82cd047e 0x149c4ef41498292 0x11dc048416d8292 0x112c2aa83f308f2) (w 0x5240cd83030396 0x14cc048c16d060a 0x9ac0b583c4833f 0x2440c88303060a)) (q (w 0x137a048c19f0ad2 0x2c0f2419f8292 0x25944b3819f133e 0x1840b680910ad6) (w 0x1edc53140918292 0x55c03d85f90c3a 0x220c0ab416d80c2 0x31c53b816d033f))) (q (q (w 0x28ec03080910076 0x112c23b862683e7 0x18457a823f02ea 0x244501806114ee) (w 0x26fc0d8417583e6 0x5b63e9816c8363 0x66c0b6843d0c51 0x7cc0d8814902ea)) (q (w 0xec04880c714ee 0x33c369409180c2 0x69c53140cf8c7e 0x5b621e803a8293) (w 0x26fc307807b06b9 0x1840f3803a82eb 0x24418281650226 0x36c3db828e8363)))) (q (q (q (w 0x36c34b41e78c06 0x31c03081e7152a 0x5940d882cf047e 0xec048830502d2) (w 0x5a4044409180c2 0x79e06580888363 0x29da0f9c32f1119 0x20fbc0cb0112)) (q (w 0x7cc25541ff8a1e 0x79e0f38a6e83e7 0x2107c5390001 0x223426a42198a16) (w 0x1c143c982fe8443 0x289c3ba42338dda 0x75c01e803a846b 0xe6428984fc807b))) (q (q (w 0x1bb445486e8846f 0x10344258918848f 0x96e12e800084b3 0x212ec5090001) (w 0x13e413442618f86 0x9ae27c83a884d3 0x2149c5270001 0x13e41d542978746)) (q (w 0xac61d28000853f 0x2169c5070001 0x99400042dd8a52 0xb7e296800084cb) (w 0x2173c4f91261 0x182c00042f1926a 0xc1e4ba800085e7 0xf1a184c4f91425))))) (q (q (q (q (w 0x1fdc000431b89f2 0xcc627c89e48643 0x2199c4f9147d 0x2354000433b8b92) (w 0xd2627c89d68683 0x21a8c4f90a69 0x165c000435595a6 0xd6e4fb800086b3)) (q (w 0x259a1aec87f0001 0x14bc000436189f2 0xabe27c82ae86df 0xc721b8c4f90a39) (w 0x13e417d431d89f2 0x43627c810c85f7 0x20e2c4f90389 0x204400043778d06))) (q (q (w 0xe5e4a5800086ff 0x21cec43f0001 0x30400040f781ee 0xe8627c886e8183) (w 0x17fa031c4f900c5 0x1fbc00043a389f2 0xea627c8924874b 0x21d5c9970001)) (q (w 0x1cc4000426384c6 0xece5b48000875b 0x21c4c4f90711 0xf400041fd83fa) (w 0xf63c986ec8003 0xb22070c0e10df5 0x47422a82e1157e 0x1bac4fd86e8823b)))) (q (q (q (w 0x2b7c13c850085c3 0x2b3c33243c5848a 0x5a40f343c78e9e 0xf2e2578a188793) (w 0x1afa0e6c1cd09ed 0xf3e37586e916f2 0x1b021e9c38b084d 0x17b456843f796f2)) (q (w 0x1c041fb870287fb 0xffe1258b3087ef 0x112c20d84770d91 0x22ec364440187e6) (w 0x101636286cd0e5a 0x229436484790609 0x1b6441a82eb0d82 0x112c20086d7080a))) (q (q (w 0x1b22200c64b07e6 0xeec45286b3083a 0x101636b864b07e6 0x1b24016c02d0c95) (w 0xdd458744078836 0x10144ae86d8881b 0x107420686c10ade 0x192c1f9802d0d92)) (q (w 0x100620386d70802 0x2522202c56f12b9 0x15b436984d7045e 0x10b404d87d90c06) (w 0x1b2436286cd085e 0xfcc48f8a77005a 0x1b02203c4010076 0x1b3448f84070fae)))))) (q (q (q (q (q (w 0x100401d83f30d8a 0x29da016c02d0d92 0x4d401d4407885e 0x1b22206c401026b) (w 0x1b6432583f3114a 0x1004016840d080e 0x157c27886d2880f 0x20d2206c2eb0ffa)) (q (w 0xbbc2d6441188aa 0x334206841105da 0x704325866d0d96 0x100401d8a450a8a) (w 0x1b6420386d70776 0xfcc48f83f3005a 0x27e2016c4010076 0x1b34016842d11fa))) (q (q (w 0x2b2c24342ed8d8a 0xbbe2ca857312ee 0x17742bd84e30979 0xbbe16d855f05de) (w 0x121c25e82e910f1 0x16a42de85bf0b22 0x13f425082ef04a2 0x1b2c1eb83471056)) (q (w 0x15140e086c30cda 0xfcc1dd82ad0a26 0xea128c0d301b2 0x94448f42ef924e) (w 0xec17686c105de 0x15ba128c3f3083a 0x14ec1dd82511586 0x247a128c02d07e6)))) (q (q (q (w 0x106c217803b14ee 0x9461f982510dae 0x106c53b841b0269 0x11f40b18404826b) (w 0x4d436b846707e6 0x2b3401682510db2 0x4d601682510db2 0x4940aa804b11ad)) (q (w 0x11dc1a180b90ae6 0x94648f80d301b2 0x23d418042ed924e 0x27429f85c305ae) (w 0x2b2204ec5150a2e 0xbbe02088fd00de 0x1b212ec39304b9 0x2d2c1b2838500ea))) (q (q (w 0x17dc0e3834f06ae 0x1ce40e1846511e6 0x1b636286cd02c2 0x67e0368a77033d) (w 0x71e0b187d512a1 0x15bc301881b0d41 0x1b340cf81c70d82 0x1b34039806d0d8a)) (q (w 0x14a0c1c1830d8a 0x180c361866d0d96 0x58c360806d033f 0x2d42036c6a10306) (w 0x257c2b841838382 0x17840918ad08383 0xa842c885830bda 0x87457341238536))))) (q (q (q (q (w 0xeee17e86da869f 0x15f21ebc2a505f9 0xa2414680a104e6 0x10063df86be84e7) (w 0x29a4202c12707fd 0xd5c1f444078b0a 0x1b22014c0930052 0xd5e1f98135114e)) (q (w 0x10a4314841502d9 0x4d436486c50d9a 0xc140af86a882db 0x103609a86c9005a) (w 0x7bc1a5809d1059 0x2ab42a58549037e 0x1084314856f0f2e 0x103436082ed0076))) (q (q (w 0x5b4453844f0dae 0x19b436583f308ee 0x4dc36686c50d86 0x27609a86c9005a) (w 0x11dc27e843b099d 0x80c36884d70a22 0xfcc09a86c90ad6 0x1b64016846b0ada)) (q (w 0x1b22016c357013a 0xe6c3a7409d96aa 0xbb643c869e82db 0xd2e3fd885f0e15) (w 0x1ea21abc4d91385 0x7043b4439b8446 0x127c19282db05b2 0x15a43b441c1893a)))) (q (q (q (w 0xcec3ac8485046e 0x1d9424e849f0932 0x65c3408a7d101a 0xdc2192c1930332) (w 0xc941ea81990326 0xb1c11f8218864b 0xdc6093849f0932 0x7043f582ed0eb1)) (q (w 0x6640c989d90dce 0x1d941b8875d032e 0x6640c989d90382 0x70640686e7032e) (w 0x10742a582b50c71 0x22a419782e707e6 0xcac2578759090a 0xc94406876513b2))) (q (q (w 0x126424f81c10676 0x6640c9819714fa 0x1ac42c541c18eba 0xae4499828d0186) (w 0x65c0cc819313b2 0x203449942b98d9a 0xbb60cb81930332 0xcbc3ae88010ea9)) (q (w 0xbb454387350572 0x65c0cc819313b2 0x704366880d0eca 0x29f40d380c68573) (w 0x1b340cb81930332 0x201a0e0c2b90382 0xae60cc83a504ce 0x130a0e2c0ed0389))))))))) (q (q (q (q (q (q (q (q (w 0x1d9449982ed8cd2 0x127c23b83f30aa6 0x1ec40e087450936 0x65c0cc819313b2) (w 0x60a192c75d018e 0x123c2ad84f70716 0x7043a287130d0a 0x27643d88a8d0446)) (q (w 0x31c0cb81990326 0x1da20c1c3250eba 0xc9422581830ae2 0x1a7a0c1c49d093e) (w 0x1d1422587dd08a2 0x64c0cc81970382 0x60c0e089fe864b 0xc940e0874508ee))) (q (q (w 0x27bc10d82728307 0x251c3e381a70a82 0x1d64063892f09b2 0xfcc54b87650eaa) (w 0x1b34342848f08ee 0x64c3f5869f00c2 0x60c15d8199032e 0x64c3f5869f08a2)) (q (w 0x7063ae8199032e 0xfd42a382a70f49 0x1a143aa84af0f42 0x1d943ae86cd0e26) (w 0x70415c880d0666 0x1a7c228818300c2 0x6640cb81930fd6 0x1154448865a8383)))) (q (q (q (w 0x26bc15483f50c72 0xe940c180610d9a 0x1b34147828d047e 0x2a6a139c18300c2) (w 0x11c40f380db026e 0xdd40b5847f04e6 0x29f40d387370c26 0xcac19484d9018e)) (q (w 0x60c3ae80610d9a 0x64c2ab81c10e8a 0x7063ac8199032e 0x65c0cd80610571) (w 0x9ce0c181930332 0x66c1398407018d 0x64c0cc81c10ed2 0x60c03086cd032e))) (q (q (w 0x64e14f80c08307 0x1eaa0cbc0830709 0xb4442741998186 0x31c0bf805d00b6) (w 0xf8c33481990632 0x1b6a02dc0c30162 0x27c20cdc6ed0f62 0x1bec3a587470c4a)) (q (w 0x15423d856b0e9e 0xb9c1d483a1077e 0x1bea0e0c66900c2 0x18402a874f075e) (w 0x1554169833e84e7 0x17dc42b42a78aa2 0xa5c19682a704e6 0x19a418c81c10182))))) (q (q (q (q (w 0x30c1b18183018e 0x66407483e30162 0xf8c334817f00b6 0x280a02dc0b10632) (w 0xdc0eb83db08f6 0xe4c06180f1004e 0x16c05889db1306 0xcec3cd858481e3)) (q (w 0x6240c2818b031a 0xa7c1e080f101ca 0x2c418c80c3074e 0x213c06340e580b6) (w 0x1944b5814681e3 0x51e42b80f102b2 0x276c1d383c30326 0x16c072887b0186))) (q (q (w 0xe4c1ef405b8162 0x56443240e5865e 0x39406081d6830b 0xf9c05880c3053e) (w 0x654134405b80b6 0x39616882cf03ca 0x6261a587fb0db5 0x1b4430b87370ed5)) (q (w 0xc9c401418b8eea 0x3cc01580330006 0xce05883a700b6 0x1afa0c6ca950c29) (w 0x61442b41938f36 0x51c0774199909e 0xf0c05880c30006 0xf8c1f382e7077e)))) (q (q (q (w 0x210a0a3c05b0066 0x17ac2ea8673090a 0x51c1b289430cde 0xb9c19380b10726) (w 0x16c01983e307ce 0x54c08980e4828f 0x51c02d80b10186 0xe1402e85b881cb)) (q (w 0x51c072815700ea 0x39601983e70186 0x1fc30487b70fc9 0x114063888300f6) (w 0x1160a981570576 0x3bc061812f030a 0x394058805b0006 0x65c02e8a46828f))) (q (q (w 0x30c0a38185808a 0x16c01983e701ca 0x3ec0a58184828f 0x3941f380c3028e) (w 0x16c00180ef0066 0x37c2c341478162 0x20c0cb806502b2 0x17416840df8306)) (q (w 0x176451812f070a 0x11bc1b181970089 0xa5c061814700ba 0x16c01983e701ca) (w 0x25a406f80f080bb 0x2eb43c840df82a6 0x3f45a541478f02 0x31c0cc884f01f6)))))) (q (q (q (q (q (w 0x30c0a9811312d2 0xf9c061805d01be 0x16c00180ef0066 0x30c078405d8162) (w 0x54038815681bf 0xa3c085828c802b 0x1ec0d386090bf2 0x54c0ab80471106)) (q (w 0x5c07380c7031a 0x30c06f82bb002a 0x39402e805b0162 0xb440c940158066) (w 0x9bc36e825480e3 0xa3c146823d0586 0x11c03881a70f52 0x5c0a981570226))) (q (q (w 0x1e6c2dc86e880e3 0xdec04a821500e2 0x266c0a88365018e 0x16c06180250056) (w 0xcc072801500ba 0x44c1cb8672802b 0x30c00a81530f36 0x39418c805d0162)) (q (w 0x960988384802b 0xac07788af010d 0xf8c02d80b1004a 0x9600a803307ce) (w 0xefc13580450729 0x11fc23d816702ba 0xc07780c70186 0x54058805b004a)))) (q (q (q (w 0x1bc200ac03307c6 0x2d1402f4025878e 0x4bc0328159131a 0x26dc03481e28057) (w 0x2a543db4033825e 0x11602f81d1041a 0x1e2c49c812f0186 0x16e09780c7060a)) (q (w 0xeac196806b0089 0xcc34781cf098a 0x4040ad823b0f16 0x30c4f5802b00b6) (w 0x984097825b018e 0xddc459830b03fe 0x2062015c1830bea 0xce3db89bf071e))) (q (q (w 0xe040154045841a 0x6d41f483390706 0x112015c0151166 0x1e2c09782d103a2) (w 0x69c4fd4045818e 0x16e33785d50bd6 0xb8410688e114e1 0x30c3c580450066)) (q (w 0xfa4197802b00b6 0x11600a88b3018e 0x2d2c07e896b0119 0x30c03289eb02b2) (w 0xfa4197802b00b6 0x11400a88b3018e 0xac44889ea8057 0x3c0e38061002a))))) (q (q (q (q (w 0x18400180f30306 0x1ac0ad81448057 0x114097884e808b 0x3fc2108363032e) (w 0x30c063802b07ca 0xc07780f3001e 0x2402015c18300c2 0x60c0e140458306)) (q (w 0x1760c1832c80b7 0x108202fc1830fb1 0x60c20a40698306 0x1c60c1892280d7) (w 0xd6a043c18313e5 0x60c22c408d8306 0x2c60c188fc812b 0x7a039c18300e5))) (q (q (w 0x60c04d401f8306 0x37e0c18b768137 0x212072c18315d5 0x60c0b940858306) (w 0x3c60c182ee81df 0xc02079c1830bcd 0xc3c01a40fb850a 0xc3441b40358622)) (q (w 0x7ac35140fd8626 0x1a9c07e871881ff 0xd601a86dc81fb 0xd407e80c10d85) (w 0xc441898502806b 0x42e21c8101806a 0xbfc15f83230db9 0x12ac0ce81010dea)))) (q (q (q (w 0xc4c07e86c300c2 0x1a9a080c719061a 0x130c39481010412 0xf7c38684ab01da) (w 0xc4c186815702a6 0x1c4407e86c30622 0x1c6408580c30e32 0x3f43618313061a)) (q (w 0x1ca420d854c81db 0x1e3425687211152 0xc4c18684fd0a22 0x1c6401a80ed0622) (w 0x12b42a6872881db 0xf643c683f30a7a 0xc4c18684fd0a22 0x1c3438c80350622))) (q (q (w 0xb5c17e403581da 0x3f643984d481db 0x227a080c22f0601 0x11c3c4410b8526) (w 0x226c47f828f150e 0xa841804131806a 0xd41e94145845a 0x84c02681548297)) (q (w 0x23ac4a78ac50b4a 0x158c14680a104e2 0x1d6c40c896f1072 0x21243bf86d30d22) (w 0x4c20a8c03505ee 0x55c180807f0412 0x7419b417381b6 0xf7c1fc80470242))))))) (q (q (q (q (q (q (w 0xe6448f815702a6 0xd142a24183806a 0x21da0c2c4b5094a 0x1bb411982c9040e) (w 0x164a0c6c03d0cc2 0x64e17f82fd037a 0xd44128aed0419 0x6662428774832f)) (q (w 0x7c04c80f1012d 0xd402980c681e3 0x70653286ec836b 0xfb20e1c9cd02a5) (w 0xd441140e381c6 0x4ee01a813a838f 0x15fa0e7c0350be5 0xd42c041e3806a))) (q (q (w 0x8ce01a85c083cb 0x170a11dc0350fd1 0xd42b9423d806a 0x9ce01a857684b7) (w 0x23ea14fc0350a41 0xd44d442a7806a 0xb0e01a8a608573 0x1692173c0351511)) (q (w 0xd456242ef806a 0xc3601a87b88617 0x4aa12ac03504a9 0xd45d2412b806a) (w 0xc4601a88aa861f 0x50a189c03510cd 0xd440e4143806a 0x50601a8140864b)))) (q (q (q (w 0x14a040c0350101 0xd40fc4053806a 0xca601a840e83f3 0x4fa03cc03500f1) (w 0xd4057413f806a 0x2e601a80b8815f 0x94209cc0350271 0x42c3c04035806a)) (q (w 0x27243d1410b914e 0x1b4c10a80c71636 0xc140b2830300c2 0xc1c2bc847302de) (w 0xc0c08583f3060a 0x22444f5823882df 0x1fb44c982d302de 0x15540e5800701be))) (q (q (w 0x42c1f983070aa2 0xa32003c0610606 0x37e36980c71032 0x1c8c2ec8261145d) (w 0x2c01581c282df 0x1e62015c0c302de 0x111207ac0f50362 0x11da0b7c9cd0f66)) (q (w 0x6c63d9816f0b8e 0xac07a874b1122 0x31c40c828e8387 0x18fc06582cf047e) (w 0x70e03086d30386 0x18fc07a81b10e95 0x70c09686611222 0xae030802b0da6))))) (q (q (q (q (w 0x25e431f412d969a 0x184369812d1122 0x22440b7412d8226 0x3d43a588690726) (w 0x2472015c02b01ce 0x1c3bf82a90196 0x1d2c03086d30c7e 0x1f2a003c02b025a)) (q (w 0xac31f80071222 0x1c6a003c0610da6 0xcec10c86d3047e 0xfcc2fa85490a22) (w 0x1dfc0038705056a 0xae20e863f0836 0x1143c0891b0cc1 0x304063815106b2))) (q (q (w 0x1c382872310b6 0xae01583ed0726 0x114444484cb053d 0x42c1ac834d0f02) (w 0x12a43ba81510a76 0xd9c06388190956 0xce4060876d00ba 0x1d2c38287230eb6)) (q (w 0xe4c14b832f000e 0x11601583ef07da 0x1c14073c151018d 0x1141f9810b0182) (w 0xae003802b0e96 0xfa40ff832f0905 0x18fc1478423047e 0x37c40c82a31092)))) (q (q (q (w 0x1c382876d018e 0x1b4c01580150186 0x1fc0f240078182 0x55459b82fe8057) (w 0x3d608c82c8808b 0x1c0c375885d0ef1 0x31a085c77b0da2 0xacc2bd412d82ea)) (q (w 0x237c17f830105d2 0x5d64e5818c82df 0x15ea0c6c51104b9 0xb5c09141b18616) (w 0x254c17f8301090a 0x1a443ad87751072 0x77441083248387 0x1db40e186c70f7e))) (q (q (w 0x3b43ba86910eb6 0x1bb435581c101ae 0x706436870281db 0xbf2057c0af1385) (w 0x70e29282ab04f2 0x2e20e5c1270db5 0x9cc2c4421984b6 0x946154883a8473)) (q (w 0xc7c1e8841311cd 0x986177818684bb 0x198214bc2730b89 0x10a084c6670212) (w 0x10e04980970392 0xfa2049c0b504d5 0x216c19c8015802a 0x8f2058c4810162)))))) (q (q (q (q (q (w 0xa402140b58b06 0x15e02b80968053 0x11120e4c2230621 0x185a183c15312ae) (w 0x1843688737149a 0xc7e063876b0eea 0x24440c5898d0cbd 0xc7c31e80610da2)) (q (w 0x13d43ba418b818e 0x52c3ba431f8a8e 0x1c0c4ac831f0a2e 0x1d5c346818b0806) (w 0x54a18fc53b04fe 0x744fd432b8242 0x13c26a401b8036 0xa9c4a7401d809a))) (q (q (w 0xcb60de8b3a809f 0x96a01ac035124d 0x26140aa433396ea 0x60a19bcb3f11ae) (w 0xcca0c1c6891276 0x2ca405c80d301b2 0x1e743bc86990732 0x75c1fc83fb071a)) (q (w 0x1b643da86f28173 0xcce036864a81b3 0x1b2435f81410c95 0xc3a19dc6cb0cda) (w 0xc3c36b433f87f6 0x64a1a5c6cf0d96 0x11b41084193842e 0x2c243b1434d8426)))) (q (q (q (w 0x16e02d81d686b7 0xd60eb838d0069 0x11ea1b1c09b0c09 0xb5c3ef437180be) (w 0x96c0f182270252 0x94c17785aa8253 0x94e13880a1044f 0x7d21bacb5f0d91)) (q (w 0x16c42b41f582c2 0x26c31581e714a6 0x1954356405b8dbe 0x1a34130437b8de2) (w 0x13da130c5a71662 0x22121c0c493092a 0x4140a1438383b2 0x11341c580d3047a))) (q (q (w 0x1b44594879b167e 0xab415986cb0cda 0x41609382a50fce 0x168a1c2c95315f1) (w 0x6ba0efc1df03c6 0x1fc17782e70b3a 0x20f20d7c04505fe 0xe5608c82d9157a)) (q (w 0x6ba1cbc1b50c09 0x1ab411182b3055a 0x1a420d7c7750d1a 0x64a1d0c1770dc2) (w 0x1e045c0895305b6 0x50a0c9c6ed0eb6 0x1b2c336826f0142 0x4641ca83e1112a))))) (q (q (q (q (w 0xbf417f8af1037a 0x2b410c43a58312 0x249c1cc807d0686 0x8e2056c4770f7e) (w 0x1b9401a4219849e 0x52a01ac6e30ce2 0x20e45be84030a2e 0x8e635f865506f6)) (q (w 0x247c06980ad0069 0x31c0eb83890172 0x5e02a8017038a 0x19c437882390dd9) (w 0x2c1419240358dca 0x1b1c0ea81dd0102 0x1efc06b80d107fe 0x1de43ce86d7024e))) (q (q (w 0x1b4a056c7630d32 0x86205cc84901da 0x2db403e8105056a 0x1e6c00d80c70f62) (w 0x1b44367866d0802 0x5c01a80ad0172 0x5540ee808081db 0x34418f81270d8e)) (q (w 0xa2c356817701ae 0x92c1528b650f8a 0x2b405c838f01da 0xae200bc017006a) (w 0x1f426e82d5049e 0x31c4f88a8d16da 0x1d1c3a587bf0796 0x1d2437187430e9e)))) (q (q (q (w 0x1a241c14017802e 0x75a01ac76b0ea6 0x243456840ad9462 0xb5c2c185e90be2) (w 0x49c0a140b985aa 0x1d8c27f824f048a 0x7c426840ed8d32 0x6e450c410583aa)) (q (w 0xbf418080b9037e 0x12c0f140b9890a 0x54c0aa84d50032 0x2b4412782bf057a) (w 0xb5c2c181870be2 0xee42db414385aa 0x190c56881c309f6 0x18744c4809b0be2))) (q (q (w 0xbfc076822f04ee 0x1a643b181330286 0x3b624287870e56 0xbf4180822d0285) (w 0x1dfc3bc848501da 0x1d8c34c87710de2 0x23c40f140ed802e 0x1e406480c503f2)) (q (w 0x1e60c3857b0462 0x17ea064c1e714c9 0x8bc1b141b98136 0x1b7c17e82ff0d5e) (w 0x13740298a5a8387 0xbe404d89ef0c0a 0x1abc15282ad0566 0x70c33886e50dbe)))))))) (q (q (q (q (q (q (w 0x166c02d81ac83ab 0x8b428b86050b1a 0xc045be81010452 0x91c01181d50336) (w 0x1bb437582010796 0x5c37286710dd2 0x4040dc405b81da 0x6e20eac03d0ca6)) (q (w 0x6e63308653045e 0x12400c824f03bd 0xf840bc820703d2 0x77614e889510ee) (w 0x136c2b881cf1315 0x75c0c3846709ae 0x188c31d80b313de 0x18f431f802f0c6e))) (q (q (w 0x166c02981ac8167 0x163445480230bf6 0x196424283cb0136 0x1ffc32f86530c8e) (w 0xbe405982a5007a 0x2cc56682b50566 0xb6415a82b305f2 0x2892059c2d705aa)) (q (w 0x163425281df8046 0x1ec411683cb090a 0x197c3238659095e 0x1e201ec03d0ffe) (w 0x7d442986190456 0x1e6348875b0c7e 0x20ea0fac1f50c29 0x1e408081f5116e)))) (q (q (q (w 0xb64064803d08ce 0x2cc18082d705aa 0xf456681d4807b 0x22a201ec2d90166) (w 0x414111858d03be 0x188c31d84850796 0x1e631e863f0c6e 0x4640ee8817018d)) (q (w 0x1e456682ff0372 0xf5c15682b50566 0x16c01e82fd05fe 0xe4201ec0ed002e) (w 0x136c1a181ad028e 0x16344f785cd0b36 0xa9415982f90b06 0x1dec3c0869d0ece))) (q (q (w 0x1bcc16b82d50046 0xedc1a2823c80b7 0xc041578a491312 0x1d9c37982d500b6) (w 0x121445483cb0d3a 0x16e3c087730ef6 0xab4159822914b5 0xbf417f83d7151a)) (q (w 0x22a4011810300b6 0x1e043bd84850796 0xf43b987670d3a 0x8e076801708e6) (w 0x129201ec41d03ad 0x146411e84b10686 0x21544e2803906d6 0xbf40de8779090a))))) (q (q (q (q (w 0x1bc43bf82db12a6 0xe63b186990ee2 0xfb419783930521 0x73c0eb80e9126e) (w 0xacc27084e3030e 0x1a1c46f86550d5e 0x1e8425783f30a8e 0x1b9433886e90dda)) (q (w 0x73c0eb405b8a26 0x18ec01787a1030e 0x2b2017c63f0c46 0xb142a2823f039e) (w 0x1a2456a84f1030e 0x7c424a82db0eda 0x2ce34884e480f3 0xed411f82c30159))) (q (q (w 0x12bc3d082c50f1e 0x1b403c80b315aa 0x6f42ab81dd0212 0x125417e82ad054a) (w 0x157c0f8883506e6 0x254c01c851305b6 0x6141d8800c80f3 0x13643b6848509fa)) (q (w 0xdcc0f8802f00f2 0xab415a855f092a 0x254c17e8835037a 0xe402d82db0a26) (w 0x1a92006c023002e 0x12c12782450572 0x1c0437e80fd0596 0x8e4fa80c6802f)))) (q (q (q (w 0x137400b81d90d49 0x129c0e581550046 0x1b6c3808873095e 0x3438487050e06) (w 0x2df413c814a801b 0x1afc32a883907ae 0xfcc1c6840305da 0x1b9423986ab061e)) (q (w 0x3437486f10ce2 0x1abc45b895c802f 0x119c37886df00e6 0x15b4087856a8047) (w 0x5c01186e2805f 0x1f1200bcba712d2 0x49c00b40238346 0xe60da861c802f))) (q (q (w 0x12e18783f305d9 0x70c42d805f005d 0x1b9436f804b0dc6 0x54c06186f30dd2) (w 0xe5a02dc6f10dda 0x29d419f86e30136 0x1b9436f805b03ae 0x54c37986e90ce2)) (q (w 0x1a6a02dc6f10dda 0x2df4116822904f2 0x195441c83bb1076 0x34376805b0d7e) (w 0x1bc433886e5002e 0xde42b6405b8dd2 0x1de45ac861d1336 0xe4c22280c70896)))))) (q (q (q (q (q (w 0xe02a80030062 0x187416c81610cc9 0x1de45ac82ff01de 0xc3a780c70446) (w 0x2cba001c77f0e56 0x17d43bc835d105e 0x26c01c4079800a 0x190c03c80550e9e)) (q (w 0xc0eb8153019a 0xe39586990ec6 0x1dfc0638b610735 0x1dc43c380030dae) (w 0xe02d8017001a 0x1d1c31d809b0c29 0x1de03b81288073 0x112c14a82d30ad5))) (q (q (w 0xbb401883f308ee 0xc626181530186 0x2cc40d7830f0ee9 0x34c1fd823f06b6) (w 0x31c01881d706ba 0x9fc26180050bea 0x3402d800302a6 0x23cc58d4005802e)) (q (w 0x216c063805d02ea 0x173a018c7f50e96 0xb5416b80798566 0x31c54687b11662) (w 0x2b613f87490e86 0xb5416b802f0069 0x31c54687b10446 0xc4056885b00be)))) (q (q (q (w 0x9fc3fa85f505e2 0x26c30c402f8186 0x1d6c3a5803f00ee 0x27c2018c7230d22) (w 0xacc01a8261092a 0x1ec411182d505ae 0x34c01880c7151a 0x64002802f03ae)) (q (w 0x3413f815302aa 0x1600b805b0006 0xb5416b80790595 0x25bc53887b10d96) (w 0x3407380c716ca 0x140a9805b0006 0x3c43224005802e 0x187c0c482b502c2))) (q (q (w 0x6d43a88a8d0f62 0x1a743b3804b018e 0x1dcc3df80750e5e 0x3402d80030f02) (w 0x21404b402f800a 0x1d4430f8167003e 0xcf4069833f00ee 0x343c0802f03ae)) (q (w 0x1d4397869d0ece 0x54c02d87bf0032 0x5c00180050ee6 0x1bc020805c803f) (w 0x7f40ac80970132 0x199c03b86450c3e 0x344065821503ae 0x1b641c280d9072a))))) (w 0x1d400c80c3003e 0x1a7439787bf02a6 0x3400180050ece 0x1c05b002e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,124259176169558),(1,1116998273187414081),(3,118210050277488),(6,136352328269939),(8,963870935370252352),(10,118761685827735),(13,517972787932028935),(14,58830448975883),(17,4464575972337149952041),(18,9150593969141519941714),(19,16711606407),(20,532377691401886016692835942534),(21,15089648340169805389834),(22,119309226369078),(25,1008906381753180199),(26,252557601773228939233039081516),(27,117660295028871),(28,9334926255706278658064),(29,14362787926),(30,1013429225653477462),(33,60452194623461913275760774),(34,292766414593712142),(39,247607654820326878592253517830),(40,5756032738067560767504),(41,450395700019347473),(42,136351723864161),(43,7084364963807684051084),(44,1139534413333717165),(46,116561924391106),(48,1581239),(49,864754907847589938),(52,977399330331181209),(53,1121515618656944322),(54,123707273224246),(56,1139532215182966941),(57,123708078530713),(64,13903901385238838151036934),(67,1121515618388508818),(68,123709487775768),(70,1139547607942799474),(71,16979951733),(72,139102583791803),(73,116562393784435),(74,842273746907775115),(77,1139534413803233425),(78,1135030263614210102),(85,12282281998),(87,20605366676720917908702815054700265506),(88,8302007728899330670749),(90,247613398103517349159771635746),(91,9335043412520187338855),(92,168799994745476686947235540693787955626018),(93,2312442300355490579888528234397719),(94,2312442301262406305528384630046738),(96,12550856818),(99,46),(103,819738702582046743),(106,391845606865551379),(111,100063074779158),(112,9298167925031744307247),(113,972895731106128019),(114,1121520015293784209),(117,282280555275775397087943393303),(120,68009235410685752694153358),(121,1121520015294079133),(122,32989308600349),(123,16376160370),(125,292764215570391063),(126,7084067697090454093866),(127,2150183024433192946639856491315210),(131,963875883843780672),(132,1135043456009134108),(133,9298276011422801903722),(134,864754355071877158),(136,544997684567400513),(139,35737282355225),(142,68726657867805),(145,1382809556954945009567326466928780366997454882),(149,1823990286959992838),(150,123157517303904),(152,34457595853724774448676870),(153,56631425966121),(154,1013429225384730678),(156,309517352276634317415055220770),(157,37783396425422548939063325),(158,5838684185),(159,309519165923802806174831992866),(160,450413293010698269),(161,168799994745464305431037877496514831777826),(162,62126769496105),(164,4464575984431777832985),(168,1116992770662735919),(182,1135043460572577885),(183,117270416733627992190091298),(185,34457595885251622315941935),(186,864793393506418735),(191,873798942822842502),(192,873792345753075846),(193,819718360945926231),(195,14905419600110310195234),(196,1135012671697158205),(197,1581162),(198,124252666609747),(201,76169189337988992493600815),(203,17780452845533653648742641614165655570),(204,63229435633763),(205,864793386929291311),(207,819734301381148719),(208,55010736960404953053216785),(216,247604632505755320172889169930),(217,11275657350),(221,9150593946049359609943),(224,864793387331870763),(226,118209782014067),(227,264949393471234821048244518918),(228,4169414556358378012686),(229,105565599039515),(230,2434168959531839468935591106019362),(235,14362820694),(240,10994736881380184383498),(241,1823976541990764550),(242,1841990940500246534),(243,123705259122711),(246,59927343505434),(249,639567778512724006),(251,1013409981917487127),(254,968391028141899890),(255,124258908258418),(256,102262299713594),(257,100063276458038),(263,9298276030114096889970),(272,891790798726381610),(275,282266651374322593258453221391),(281,1824012830304206920),(282,16643866729),(283,563016481593114711),(285,1747451636638908488),(296,4464621029226359218201),(297,282268767068293895154347204623),(298,34456525915544701768908806),(300,1139477232688226329),(301,1751918947952836614),(302,123709488128120),(303,3948067134974747607087),(305,118209782112370),(306,102816350888050),(307,950361788171845811),(308,819754100241612915),(309,116562393710707),(313,1769933346462318598),(317,563012080190742557),(329,139104933027954),(331,1472695771055865862),(332,1134992874849968189),(335,2535598340524258100406781188079688),(339,222653386547206),(344,118211661160562),(347,1134992877669023791),(348,255045873156951779398740230154),(361,134704335839346),(366,136905641074802),(367,139103322153074),(368,837732757307605030),(371,16616587303057544092882480982233595910),(374,972895729293926497),(375,1823983689890152463),(376,1139534964968824946),(377,1099002568255373426),(381,123709488177267),(387,118761684959258),(388,136903627710579),(389,1751930493898776586),(390,247605841542286926641138581510),(391,307045703955184262902748815448),(392,3689641575109122867214),(393,15052993577442018426905),(397,1135044007375986803),(398,1135043453257646130),(400,1139547610090455154),(401,136901748514982),(404,143617366974359995321851920390),(405,180243),(406,31339235852329),(408,9297807598024261525520),(409,123707272380444),(410,1468220762355195910),(411,284758249148917433060605181958),(413,1008908583327465526),(415,307045703955184262902748815447),(416,139104932954226),(420,1139547061005746291),(421,614073270185647084743821033526),(422,837705267973242894),(423,1338197175528056898270826382047299242083794978),(424,1139547057247584371),(425,15053083657681976754216),(426,139104932823154),(427,4612203994514123972650),(428,139104932790386),(432,842273197957398643),(434,13691871370),(436,14905446625006609326090),(439,16980025458),(440,1139534415280013506),(442,8264961068879376244790),(443,68312278770055771986509938),(447,36574212369422328770519078),(448,7584129072),(452,14362239077),(462,1139547610090717298),(464,35737282363427),(465,1008869545429696550),(466,5111781296415008845489578898366523),(470,1017931725836279922),(473,102816485163122),(478,508966138500620335),(482,4243233067197262110767),(484,1013416029835419671),(485,4464630041924447559718),(486,54407565547911714012545164),(487,6863008513781033025583),(491,66524816048183),(494,7158178974346951868550),(501,118761685803158),(507,7084369442665547694127),(510,120897157294488381219569714),(511,4243233054552609906714),(512,102266795638798),(514,517972784979566639),(527,1134986279256989793),(607,1103450635766685788),(623,12550815916),(630,136903627563161),(642,123709555220625),(653,563013181917028405),(657,112434676561689027270869044),(667,123153020641376),(695,1116998272919207993),(701,14315123789751604543522),(702,2312442300355490579888528234397714),(706,837768498281513018),(711,563012083009732650),(712,14794739135668052885538),(719,3186987),(727,12550594707),(728,2515266397298923014271456770277404),(748,80273610948720),(751,544992183451983894),(762,227),(768,118210050842771),(810,9150449853955188408377),(827,864771402066083904),(829,66526292623385),(853,12483166235),(862,68727597703193),(880,508942495175229478),(923,508963386433069073),(968,62125561430033),(970,1117015863091576921),(972,123709487841433),(973,483350),(976,544999334170386520),(980,463901001410535466),(984,62126769504303),(987,819734300173066256),(989,100617260548135),(991,483342),(994,544971292731129894),(996,3691192334),(999,136904768675993),(1005,100609340956698),(1008,9150593984536427307062),(1009,136905573982361),(1014,106115422896301),(1016,102816283852946),(1017,6752183951195412414550),(1022,68723839205405),(1024,544997684231585830),(1026,123155772080155),(1031,102816619348115),(1034,138553498763357),(1035,481918149437284378),(1036,100063074705447),(1037,35737886384145),(1042,481917598876090382),(1043,1116998267818156087),(1045,563016481592983602),(1049,463901001343385614),(1051,463924642386993199),(1052,66524816007216),(1058,16980541633),(1062,12953411722),(1068,118761685852310),(1069,123709488177302),(1081,105560834596928),(1082,136903694131305),(1086,123157517303862),(1088,819734300642893839),(1089,100065222246415),(1091,14160994333),(1095,563012083009732682),(1096,12953297049),(1097,10469818395),(1099,237590),(1101,5838921754),(1102,106114214731921),(1106,68725987016733),(1107,8389402712),(1108,544997684231815238),(1110,13288169487),(1118,136905574064343),(1121,136905573966035),(1124,47832514355250),(1125,136904298406033),(1132,14315231909132372639788),(1133,136905573965977),(1134,139104932790485),(1135,68727597441077),(1138,68725651284021),(1140,508942495712141337),(1148,5838708761),(1151,5838921742),(1157,2029367053930761338907),(1159,68727194738717),(1165,8389279773),(1175,563013732679901276),(1182,1378133375638200343),(1191,122105197422654854925770786),(1196,1116998272918831152),(1197,9335065932722649694272),(1204,12483526683),(1207,9150449851748313432111),(1212,3691200537),(1217,119311374639250),(1219,30226318708690562383929350),(1222,12953297041),(1224,819735406262214710),(1228,237582),(1229,118211057164423),(1237,1139544861177446556),(1240,11031603344631304355874),(1241,517946396499173414),(1242,29922832695026112912244742),(1244,563016481593163832),(1249,517973337956999210),(1252,463901001410535438),(1254,10469900315),(1255,15033565286),(1256,562985691509047338),(1269,7969961829223346929810),(1270,16712106151),(1271,544997684567400496),(1272,4464621031976145002543),(1274,486447590205251631),(1277,517972787932479526),(1292,517972787999858726),(1295,74961665925842512922214550),(1297,1135043453861634153),(1302,9298122849998177460310),(1318,12953264273),(1336,837769589873303595),(1339,117659959230487),(1340,684577383084515351),(1344,1116992771199459367),(1347,47832514355238),(1350,62126769537071),(1353,16980582581),(1361,106114483224721),(1363,3154329617),(1367,90068884532268669761585190),(1369,136905574064281),(1382,139103321694361),(1384,112434676557185976996626482),(1386,563012080190840879),(1389,35737819275281),(1391,481918149437308975),(1392,168799994745461830155495944966730982686754),(1395,19940691821695221934719340174572306466),(1399,1135012665723912256),(1405,68727597703255),(1422,26391433494545),(1424,138548129570904),(1429,100608535552014),(1432,481917599077490714),(1434,68723839295535),(1439,6510190618),(1451,102266795638811),(1452,481920898216353809),(1453,13557612559),(1454,3154354193),(1455,68725987008571),(1457,3154403342),(1458,544997681681326127),(1462,58827831918639),(1466,7181320203),(1468,4243233079294842822703),(1469,102264245927983),(1471,16980541621),(1472,102262097961003),(1473,12148154512),(1491,138550948364315),(1494,1135009369000632363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x232409281ab04a9 0x1afc32a889b150e 0x442002c00d0dd2 0x1ba437586ed09b2) (w 0x1f6a00bc0030de2 0xc00b82db024e 0x177c05e828a802f 0x954011857a803f)) (q (w 0x48400f80d70616 0xfcc183401f824a 0x2c2011c451114e 0x8c371841d02ba) (w 0x7c0a980cb0c56 0x237c1eb818905d2 0x1bc437486bf0caa 0x155c36f86e50ce2))) (q (q (w 0x7e00680170006 0x28402480190101 0xb240aa881702f6 0x49c0d08153058e) (w 0x155c085801f05b6 0x1200fc0170006 0xdd2002c6f111be 0xe94093889b00da)) (q (w 0x42c00f81d7000a 0xe0018557002e 0xbbc12d894f02dd 0x172002c8df00fa) (w 0x111200bc06910b2 0x2d7c204840301d6 0x1bf43858aef08a2 0xc2a00fcb3f0f36)))) (q (q (q (w 0x8ec360839316ea 0x102420182ed06ee 0xcfc18781d707e6 0x2cfc00f85570e0a) (w 0x1c2437e8675001a 0x1c0c2fa81cb0e02 0x7e00186db0f36 0x216c4ad80b708f5)) (q (w 0x1ec303402f8186 0x334316809b018e 0xbe37b802f03ae 0x75c131899b0fe5) (w 0x19409e86c106ca 0x25c31681e700de 0x22c303816101e2 0x136432789ef042a))) (q (q (w 0x1c14017870b023a 0x30c03a801f0df6 0x72c381879b0f7e 0x1c2436d86f7001a) (w 0x172001c0030e02 0x2d8c188400d8a62 0xbe4e88772803f 0x5f4346858f0d39)) (q (w 0xb7446d403182f2 0x10644e8584807f 0x1b4c538858f0db1 0x1dca025c2030da2) (w 0x5dc0d387530272 0x12c12583ff1216 0x78c2d9404b83b2 0x28412282f500b7))))) (q (q (q (q (w 0x205c0f6807f00fa 0x270c09b879b16da 0x19b419d8b570802 0x1840ec82f70d9e) (w 0x1840258557080a 0x4fc3b9404b8316 0x86c186405f8ea6 0x94c40b4077843e)) (q (w 0x19b4200879b1662 0x12c0c5806116ae 0x12442534079818e 0x5ec02f80770926) (w 0x1e0202fc1d9041a 0x1f402f874b0046 0x5540eb80d7050e 0x49c44d81531662))) (q (q (w 0x124c0df830c80bf 0xbd409b80250a46 0x16cc2f7839303de 0xbbc19081ff041a) (w 0x904143828300fa 0x34406b817b047e 0x54c598881702aa 0x1e402f8557024e)) (q (w 0x62c0ec85f505ee 0xa7a012c0c70096 0x8c3b9404b870e 0x9c4113815480bf) (w 0x2cc440b81530142 0x34414b833480ef 0x2ba03cc0db01ae 0x90c0e3408186ae)))) (q (q (q (w 0x55c147807f049a 0x75c3e7862a810b 0x20404280db0196 0xf2c25684b30de2) (w 0x19c437283cf05c2 0x18435f81a70dd6 0x1e425440818dd2 0x4944e4838b09ea)) (q (w 0x69c3718671029e 0x9403086bf0dd2 0xdbc55180408117 0x59404580230de6) (w 0x36c06581d70c56 0x1ba439b86050dc6 0x31c04080610d7e 0x952020c0250dda))) (q (q (w 0x1fc03e808b84de 0x54c0ab828f051a 0x31c0d380810082 0x1bb403086bf0dd2) (w 0x22c1464025804a 0x11c0d3807f051e 0x7a40f183688083 0x53c41989c9009a)) (q (w 0x2002026c0d101ae 0x5400b408180f2 0x5602e833900d2 0x5e0a9804102ad) (w 0x79c1e4879903ad 0x1afc020c02501b6 0x1414441405d80c2 0x1a603081350f7e)))))) (q (q (q (q (q (w 0x1bc2020c04102a5 0x1ba4376862b04a2 0x11fc0f383f30f36 0x1b40b180f300e6) (w 0xf2045c02500c2 0x1da01ec1e701b6 0xf433686d100d2 0x11fc0a9805d018e)) (q (w 0x1a64b4802500c2 0x1743df80411105 0x1064b4806102a6 0x10202ec08b00d1) (w 0x22c02e802502d6 0xf41f581d68083 0x49c0a9889b0186 0x9402086c50dbe))) (q (q (w 0x1104165402580c2 0xe7201ec245078a 0x1542020c32104ce 0x94001400d801a) (w 0x1760fe80148007 0x3540bc80dd05cd 0x1a60d387a9051e 0x32045c1830e8d)) (q (w 0x3fa006c30900d6 0x1ba44e487a90092 0x1a2457040498ce2 0x12412582d700d2) (w 0x2a340a287b104ea 0x2344d540498446 0x124427f40698526 0x26c303406b892e)))) (q (q (q (w 0x12a443a8500811b 0xfbc1f6832f0726 0xec211828f0186 0x1243228099834e) (w 0x9fc56a88e90ee6 0x2b6125806b0a76 0xff2058c1990ed9 0x6c0e38591049a)) (q (w 0xa6c1a686e103d6 0x69c25784b3151a 0x1bac36d86ed0336 0x1b943748201079e) (w 0x31c13f80250ce2 0x97c27889f48037 0x1c14381887307ee 0x262059c27f0e02))) (q (q (w 0x1dd43b5863d0092 0x2cc125806b04fe 0x14ec01280c70036 0x1dd45b288e90ef2) (w 0x94063801b0166 0x97c17c89b28093 0x2661258adf034e 0x1b840c381a50255)) (q (w 0xb5c04c876d028a 0xffc56f83a105aa 0x1ac059804903b2 0x31c012801b0496) (w 0x2cc36d401b8aae 0x22b2024c0c7004a 0x223c1a6806b865e 0x1bb437981a7106e))))) (q (q (q (q (w 0x31c37482010dd6 0x42a059c01b0092 0x9fc0128775015a 0x2cc00d8049018e) (w 0x76404c802e815b 0x6c05980ad0496 0xe8200dc0c70092 0xba40e6402f82f2)) (q (w 0x88c4ac404989b2 0x2a4c02040998eea 0x2b600d827f0083 0x1fc059c0d105cd) (w 0x69c00b829b0542 0x1ba43d88a8d0392 0x1b6c11186e50ce2 0xa7c23b40b7804a))) (q (q (w 0x6c05b80c68193 0x17d4056401b8dda 0x19d409f40ad8006 0x1c0c382801b0dfa) (w 0x31c01280ad0e16 0xa0409582ca816f 0x2eb40c386e1034a 0xb5416b82a10ece)) (q (w 0xc454687b115aa 0x31c05b80ad0036 0x9241408196819b 0x1a444e882fd0482) (w 0x1dd45c082db0eb6 0x2b400d80cd0f02 0x1dea00dc0c7016e 0x16c2056c77515aa)))) (q (q (q (w 0xa240f7821d0486 0x1ea205bc2fd0602 0xd3a066c1d3042e 0x35617e830105ca) (w 0x2ea06cc2a115cd 0xa2414682e5043a 0x75a05dc2fd0602 0x1c2c0e5802316be)) (q (w 0x9437d80250db6 0x39e1c5804a81bb 0x3a626c8451114e 0x1bac37686f30dc6) (w 0xc241b840eb8dca 0x3b629d825d0836 0x1b82077c0250381 0xcb40a140ff8f76))) (q (q (w 0x80c54687b10203 0x10436886cb0cda 0x1b04001853b0bea 0x29c436986bf004a) (w 0x2b5400d86d9018e 0x1b4c01286bf0d82 0x622020c0c70036 0x14c17f860501ca)) (q (w 0x1b6c37681038446 0x9433886e50dbe 0x193a082c0c70006 0x1ec487860701ca) (w 0x9437b870b0f7e 0x42e08280c70006 0xc06380250205 0x40e37686e50ce2))))))) (q (q (q (q (q (q (w 0xbbc19485ef15a1 0x16a087c07f00fa 0x137412782f500fe 0xf40a087bf06be) (w 0x13544e188171662 0x3bc37d88730396 0x1bf438287010e06 0x31c01286db0cea)) (q (w 0xe7c050850280b7 0x72413a810f0656 0x1bb4100819b151a 0x6c01286710dca) (w 0x44606380030a76 0x12a419b83430669 0x12cc0ec82c10746 0x171415c8187041a))) (q (q (w 0x1f403f82ef04e6 0x13b431e41198702 0x54c06980c503ae 0xc127811f1662) (w 0x46401a40c5818e 0x1ec4022827505ae 0x31c00d8223151a 0xcb40a182c8808b)) (q (w 0x1dd405886ab0172 0x1143ad876d1702 0xc29d802f018a 0x16c08880c70082) (w 0x8ca022c5570083 0xe2c1c381870a32 0x4cc22881d30aba 0xd5c26c8a8d04ea)))) (q (q (q (w 0x1bb437482010336 0x2cd401786e50dd6 0x31c01280e10082 0x1da020c04501ba) (w 0x1b6c33a87030396 0x116063801b004a 0xa4c1ce88c300d1 0x14ec36f80eb00b7)) (q (w 0x16a05cc5f50006 0xc2fa829301ee 0x2e9c03b80ac80b7 0x2e459a805b00ef) (w 0x31c00d8045005e 0xbbc10f8186808b 0x16e15c8825041a 0x11205cc3870191))) (q (q (w 0x9d402440418082 0x1264c18358808b 0xf426e80d300b5 0xd7c4e181d702a6) (w 0x3f438080ed0396 0x19d436d80030082 0x3bc01287030dfa 0x39432f403d818e)) (q (w 0x10400180c716f6 0x764242810080b7 0x31438f805a818b 0xb5c1c4802f006a) (w 0x2a343d882d905aa 0x14ec00d80ed0222 0x88c2ab80410006 0x5d201ac0c7007a))))) (q (q (q (q (w 0x1dd45ac861901ca 0x9439187050dda 0xf602080c70006 0x2b43b987670189) (w 0x2b5454687b10062 0xc29d81050216 0xf401a8041018e 0x62407a864e8063)) (q (w 0x3bc3c8860701ca 0x31c01286db0dee 0x22f417940358006 0xf614982df0bea) (w 0xf401280350e09 0x9600180410062 0x1da01ac6df0205 0x6c017803515aa))) (q (q (w 0x104018803d018e 0x940c980250006 0xc401e80c70036 0xd62001c0030082) (w 0x1241ce401b885e 0xc615d8002804b 0xd63b883570f0d 0x1dec11a88271371)) (q (w 0x1dfa020c6d10ef2 0x95c0014035806a 0x1de097800280b7 0xa056c2cd0005) (w 0xb3c00140c585a2 0x37601881e08193 0x24f2070c2650005 0x16bc00140eb8062)))) (q (q (q (w 0x3d60188aae81df 0xa07bc0310b61 0x25400140fd8c02 0x4064078002812b) (w 0xa081c7f10005 0x137c001410586c2 0x30606080028217 0xa088c7ed0005)) (q (w 0xc42be41198646 0x16602c8002823b 0xa08fc3ad0005 0xdc00141278766) (w 0x2460488002806f 0x4c2094c3dd0005 0xc40b9412b8062 0xe0038002825f))) (q (q (w 0x2f2003c0310099 0xc400b404d8062 0x2de01880b6802f 0x43a05dc0310175) (w 0x80c28140318062 0x2f606880a10146 0x43e36783570db1 0x1b4c001889b0001)) (q (w 0xfb446e80928003 0xe1c26c829e8127 0x4c636586d30da2 0x1b62038c0710299) (w 0x1b04036864b0ffa 0x23fc08d83328267 0x209ac03b02aa 0x43c3694001939a)))))) (q (q (q (q (q (w 0x744062410f8da2 0x55400c8152826f 0x4e61fd8b208033 0x46e1f9811b060d) (w 0x324134800b1099 0x1cdc30e40c9818a 0x288c5bc413d8ee2 0x4fe36c87730ef6)) (q (w 0x5061448a790515 0x1b643b987370c3d 0xd240fd83508287 0x52e19589b4828f) (w 0x1c020a6c1510e09 0x53409f8b6506ae 0x53e0208035021e 0x51c0e880c9018e))) (q (q (w 0x55c003815482bb 0x5760ae80c4800f 0x18b401d842307dd 0x21406180cb01b6) (w 0x434259832f015e 0x1bf40d3870307ee 0x32438086c10cea 0x436063855702ba)) (q (w 0x3d60f589b101e9 0xef427f84dd0295 0x1f3c3f184ad0a22 0x1fc54687b104ea) (w 0xe04017831100fa 0xea0a5c0c70446 0xa04239814b0116 0x1dac31d803901f6)))) (q (q (q (w 0x1ec40e887a90dc2 0x88c1c0802f00a6 0x314063814511d2 0xcaa01cc10d02ba) (w 0xe41018031017a 0x155c0ae853b0622 0x2a343d88275005e 0x31c08682230702)) (q (w 0x22e09b87a88073 0x2f406b82e3038d 0xc0406f82fd043a 0x2bc0668123016e) (w 0x1c14058877513f6 0x1d6c369876d1032 0x31c2ab80390d22 0xe60ae853b0192))) (q (q (w 0x21205bc59f01b9 0x12cc0ed80c580f2 0x69c1ab89fb0962 0x1bf4385870307ee) (w 0x1dca06ec7010cea 0x22c022c76b008a 0x88c54687b1005e 0x1ac4fd40fb81ba)) (q (w 0x1b440e4888f0416 0x1b643608203021e 0x3ec33686cb0d9e 0xa6c144406b8a76) (w 0x36406a40fb8486 0x3560588775019a 0x1e0440c870501f6 0x1a443ad86d30eda))))) (q (q (q (q (w 0x324063803900d6 0x18a01cc15d0a76 0x35c0e382430a2e 0x27ec0578085017a) (w 0x1c0c1fb81a7096e 0x1c2436086750dfa 0x124c0e3406b8e02 0x2f406b821d1432)) (q (w 0x3ec0ab89c9000e 0x96c46c400782f2 0x270c26a81a906da 0x7941a940c98426) (w 0x8440108347037e 0x15ea010c9fb1432 0x3d437040b7816e 0x88c54687b10542))) (q (q (w 0x42c13e8b7e81b3 0x85404540f5832a 0xac189408b8606 0xe1c3e48047022a) (w 0x1d1c32e8979114a 0x1d4c3b687730c76 0x5ac0af808b0d12 0xc141818b8302ca)) (q (w 0xd1c03c402b81ea 0x2de44fd81db008f 0x1b8417c8381010a 0x1ec401782a10132) (w 0x2a4c035896f02a2 0x312035c1a70aae 0x124c0ed81790966 0x69c4fd8b79068e)))) (q (q (q (w 0x1040a7814d010b 0x21403e80b68083 0x1b84003838103d6 0x2a343d8802f0542) (w 0x1e0d380dd0446 0x1d6c3c080d50e09 0x10429d80070d22 0xbe13681a700d6)) (q (w 0xa940228a930ee1 0x1c041118a8d0f62 0xac01786890eda 0x3d409b810e8057) (w 0x82c1978220805f 0x10603a83cb1152 0xe4063802b005d 0x1844002861c8057))) (q (q (w 0xb9a017c07b0bfa 0x88c0a2829b050a 0x1db438087b1151a 0x1d1a01cc6890ea6) (w 0x18ec0b2805f0f32 0x54c0658aa70c2a 0x44c063889b0076 0x27ec258807880d7)) (q (w 0x185c2fe808596f2 0x11c253408b834e 0x69c34880b1106e 0xfbc2118622808f) (w 0x27ec258832f00f2 0x32c061818b16f2 0x12cc0e34079834e 0xf2c01a851b0926)))))))) (q (q (q (q (q (q (q (w 0x4fc0c5848516f2 0x2f400c804700f2 0xec0aa807d02a6 0x1ac0d381131136) (w 0xe201ac0c70056 0x44c0a980c70032 0x37407d800680f3 0xd403c81a7008e)) (q (w 0x54c0aa80bd00fa 0x1e063802b0226 0x185431d8a4d0071 0x2bc4fd4035818e) (w 0x18f431b86230073 0x22c0828a4d03a2 0x32c2ab804701ea 0x19d203cc1a700fa))) (q (q (w 0x212045c1790742 0x3ec06c4085834e 0x22c04287570e06 0xd40d38079008e) (w 0x55405e80cb00fa 0x44c0a98aa70032 0x1e0158007018e 0x3ac13a804115a1)) (q (w 0x1b0436987b1151a 0x16ac36886cf0406 0x54c05e82ef0bde 0x31c015811302aa) (w 0x662ab80070cda 0x3d40828093028d 0x30c01680190122 0xac089800702a6)))) (q (q (q (w 0x223c10581f28033 0x1b3c10186d3021e 0x6436c80750da2 0xac089800702aa) (w 0x8241464007818e 0x61c06b82a68033 0x1bec57d87088057 0xd646f804e805b)) (q (w 0x11e15682e305f9 0x13e085805b06a1 0x7406482050041 0x765b1809f090a) (w 0x1405380a51055 0x860a9815700fe 0x16e05080a30a01 0xe203cc07f0009))) (q (q (w 0x23a01cc2070412 0x8fc04a8063031e 0x44c08082950cee 0x1840ab81550186) (w 0x1dc0384063804e 0x9ac033802902e2 0xc241938677017e 0x184276800d01fa)) (q (w 0x462006c007004e 0xe6427e851113da 0x21cc549800d0df2 0x18c03d860700ea) (w 0x360038061018e 0x3b404d80e5020d 0x18c03d8607001a 0x360038061018e))))) (q (q (q (q (w 0x88c3b6801d0ee9 0x55c0aa8b2b042e 0x16c0a9401d8a76 0x7ac17380f7022a) (w 0x6cc3708511036e 0x9d408c819d13da 0x22c3d88a8d0446 0xef43ad402980c2)) (q (w 0x13f2031c493092a 0x144401884ff0152 0xc0408c89ed04ea 0x1dd4058803905fe) (w 0x1fc03180290eda 0x155c045800d003a 0x14ec030827f018e 0xcaa006c007004e))) (q (q (w 0x64418d401d81a6 0x3401381190366 0x16c002400d800e 0x1cfc3a08a2d0042) (w 0x234385400580fe 0x193c4cc891b00f6 0xe6433d862d00e6 0x31c38486f90df6)) (q (w 0x3bc07f402180c2 0x31c05681d10302 0x10405540278252 0x1c0c38483cb033a) (w 0x1c0443980610e0a 0x1040e4402980c2 0x1d2c3a4874f0a6e 0x13a018c0630e8e)))) (q (q (q (w 0x3c431d403980b2 0x185414c82b502c2 0x1214020404f8ee2 0x10a020c7870ef6) (w 0x10e0b0806501e2 0x1874198805b0655 0x9ec0848043005e 0x5fc01c804f0082)) (q (w 0x1ec4546807500fe 0x18c02980fd0392 0x154014803105f6 0x16606380610116) (w 0xa5411f80390639 0x10c4e681530186 0x16430c85d90106 0x18c029803105f6))) (q (q (w 0x18404580fd0052 0x82014c055018e 0x1c006802900aa 0x3c402b83cc8043) (w 0x1dc005816100ca 0x1fc00e802e8017 0xbc0058026805f 0x13c020827b0212)) (q (w 0x1ec45468075000a 0xc401c80530392 0xe24030808b00aa 0x1e02002c0c70052) (w 0x1dfc39d80b1046e 0x840188039000a 0x18404580550052 0x16003800d018e)))))) (q (q (q (q (q (w 0x1c00281c5006d 0x1e016870a800b 0x206c17e80510c3d 0x3600280c08017) (w 0x2ea010c0cb002d 0x37a013c301042e 0x1b4a014c7b1019e 0x524384402d8f62)) (q (w 0xa431686c10e02 0x8438040298ade 0x304063862d0d82 0xf40344021800a) (w 0xbe00285f505e2 0xbc2b787b10041 0x1406080c70006 0xe740708048805f))) (q (q (w 0xbc00285f50642 0xbc01d80c70052 0x7a014c0050182 0x5c31d402f80c6) (w 0xc600280c711d2 0xaac17482b905cd 0x2a34195807f00fa 0x1b640ab81170f62)) (q (w 0x19b436586290d9e 0xc606382230062 0x1b4c31f82a301bd 0xb9a01bca770062) (w 0x9d453c80d10542 0x4cc07c809c8073 0x18c04580390c52 0x1ec4546802f00fe)))) (q (q (q (w 0x88c00280c10062 0x8401b8003018e 0x8601480050182 0x39a00cc01902ad) (w 0x1bf40028aef08a2 0xa6385870309b2 0x1a6454080270f0d 0x9e00280c70ec6)) (q (w 0xe741be808706b1 0x17d408f83550682 0xc600280210122 0x18ec3b882590e8d) (w 0xb4c0af8102806f 0x30c0658a1f0bf2 0xbc40018737002e 0x211404885f5023e))) (q (q (w 0xc401b80c7060a 0x42a01bc0050042 0x4f201cc0210222 0x504044816b0552) (w 0xc140488003006e 0xc401c823f018e 0x1b5a01bc021000a 0xfcc01b86cf0f42)) (q (w 0x144401c82d313d6 0x17d408f8031108a 0x18400280910006 0x102c02540318042) (w 0x136432e845d114a 0x1db43a38615131a 0x5c03d87530ee6 0x1406380cb02ae))))) (q (q (q (q (w 0x18d4074863e806f 0xc401b86370c8a 0x14010818b0a76 0x54c00b8892806f) (w 0x8403080c703ee 0x8401b80f3000a 0x102c2288130806f 0x18a429d809d0d92)) (q (w 0xc403080370db2 0x27aa01cc0050042 0x1408f841b110e 0x84030806d0c96) (w 0x10647c803a807b 0xe4036864b007a 0xdc36c86290bea 0xde018802100c2))) (q (q (w 0x1dcc3ca88a70e8d 0xc20480808073 0x18d401188a7024a 0x32c31186450c86) (w 0xe40d3801714ee 0xdc0188005018e 0x31a01cc02100c2 0x83a01ec005002e)) (q (w 0x1ac0a08127047e 0x18ec3b882a90bea 0x31c01c81f7007a 0x18401b8031000a) (w 0x63449740398042 0x10400184551236 0x1b432585f50da2 0x1b5c36c86bd0d92)))) (q (q (q (w 0xc401b80390c52 0x860108061000a 0xf2018c92f083d 0xde360870101b6) (w 0x1f14249817b0099 0x1dca01cc1a706fe 0xf43b8874715f6 0x225c2fd404181b6)) (q (w 0x8415880e28087 0x108c1ac4049800a 0x1419080e1004a 0xa438240258042) (w 0x2cc01e40298df6 0x18c0458045034e 0xbc150829b00fe 0x31c11187b1151a))) (q (q (w 0xa40028003005f 0x11629d85f5004a 0x36c017803d0ed9 0x9401480450076) (w 0x2e2014c5f50a76 0x114426c84f70962 0x1b4c01282230db2 0x31c365853b000a)) (q (w 0x1b2436885f50d9e 0x1bea014c0290d82 0xa943b8404595de 0x13601e812f0097) (w 0xe2c4008403130d 0x1740018367061e 0x30c06d80d70076 0x1c2438081a7007a))))))) (q (q (q (q (q (w 0x8400286fd0df6 0x13e2ab8029018e 0x1f401e80cd0361 0x7240a287710536) (w 0x18c0458b650f62 0x31c00280030132 0x4bc00b804a80a3 0x13c028803b01b6)) (q (w 0x5e01480c7000a 0x27c420184dd0169 0xacc156838b0696 0x54016800306ce) (w 0x17d4010800505e2 0x1b44365866d0aae 0x5606386cf0dae 0x5401d833f0da5))) (q (q (w 0x1b0436486d70d9e 0x142ab80170d96 0xc2c11d40158052 0x1740118367024a) (w 0x100c204803b0186 0x1c040228007007a 0x1bf437d87090e16 0xa401080050cea)) (q (w 0xa840154007802a 0xf4066802311ca 0x1de43c3816d004e 0x1d8c3b886990e9e) (w 0x5e020803b018e 0x1a2402f80350ee5 0xe406340278ea6 0x9c3a3402b800a)))) (q (q (q (w 0x6406880d70056 0x20e41eb8217043a 0x10401d8017054a 0xa40638015000e) (w 0x25c037805c800f 0x7c0ab82150186 0x192c090815900f2 0x12409d89910046)) (q (w 0x180c1f987e10812 0x1b5c36c8053114e 0x19b436586c10d92 0x140638015000e) (w 0x1e00680290042 0x5601080050035 0x193a00bcacd0041 0x47200cc60716ba))) (q (q (w 0x33406887c5043a 0x185c2fd8839008e 0x10c3db85fd0c22 0x64002861d0c2a) (w 0x31c00c8adb018e 0x31c00a8019033e 0x1c00b80210136 0x1c4658020802b)) (q (w 0x181c39b8704802f 0x5c06386c10e02 0x191c03d83108033 0x125417582f90bf6) (w 0x2acc288855d0ac2 0x11ec00582b70896 0x8421780c700e6 0x6400b8015000e))))) (q (q (q (q (w 0x246c039864e8017 0x30c20e83ed0726 0x1c2c01b803d0076 0x5e01086c10e02) (w 0x31c0018b65005d 0x1c00a8017000a 0x4cc11186d28033 0x5406380170032)) (q (w 0x36c0264019800e 0x1e200dc005018e 0x1b2c36b86d9003a 0xec09a801b0cda) (w 0x31c00580170032 0x1e0068015000e 0x27bc4e7400b860a 0x4f426b8303042a))) (q (q (w 0x244001806110fa 0x293400285f5004a 0x360638021000e 0x183c2fd811b08ed) (w 0xe3c4028aa6802b 0x342b6844b002a 0x2934063800b02b6 0x1404880030042)) (q (w 0x2934003400b800e 0x12fc0a1400d8042 0x18406380030fc6 0x62c010800d0016) (w 0x200bc007000a 0xbcc09685110062 0xfc0c585f5002e 0x1c0308021000a)))) (q (q (q (w 0x60058815001a 0x5411280331639 0x205400680050006 0x1c03080c70016) (w 0x4b409c81ba8007 0x205400080030076 0x34005800700c2 0x600380211122)) (q (w 0x1fc06d87b70255 0xec09a807b1102 0x5a40068799018e 0x1c000802100c2) (w 0xe0048001800a 0x2002c3190001 0x3c0004007862a 0x2e00980008013))) (q (q (w 0x2006c3170001 0x1c54000400f8cf2 0x55c06183f08027 0x400380050e1e) (w 0x72400886c4800b 0x142ec83d111fe 0x4c00080090016 0x1c5ad8003001e)) (w 0xc7001a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h40 h45 h55 h59 h61 h64 h79 h92 h94 h95 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2233,(R Z3900 u87 87)⟩,⟨(R Z323 u39 39),Z1343,(R (R Z2487 u104 104) u128 128),Z3996⟩,⟨Z596,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4073 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u119 (R u103 Z1996 103) 119),Z3327,(R Z4164 u120 120)⟩⟩,⟨⟨(R u1 Z103 1),Z1190,Z2258,Z3918⟩,⟨(R u1 Z420 1),Z1399,Z2597,(R Z4017 u87 87)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1735 98),Z2989,(R Z4095 u120 120)⟩,⟨Z924,Z2088,Z3521,Z924⟩⟩,⟨⟨Z185,Z1236,(R u45 Z2294 45),Z3937⟩,⟨(R Z510 u66 66),Z1455,Z2673,Z4035⟩,⟨Z702,Z1799,Z3087,Z4123⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3639,(R u18 Z985 18)⟩⟩,⟨⟨Z249,Z1274,Z2368,(R Z3957 u120 120)⟩,⟨Z541,Z1510,Z2767,Z4054⟩,⟨Z818,(R Z1875 u39 39),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4148⟩,⟨Z1048,Z2198,Z3800,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1135,Z2240,Z3904⟩,⟨Z353,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2512,(R Z4005 u115 115)⟩,⟨Z606,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4077⟩,⟨(R u82 Z901 82),(R u40 Z2027 40),Z3424,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1197,Z2265,Z3923⟩,⟨(R u1 Z426 1),Z1404,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4021 u87 87)⟩,⟨(R u45 Z637 45),(R u98 Z1740 98),Z2994,Z4099⟩,⟨Z936,(R Z2115 u109 109),Z3559,Z936⟩⟩,⟨⟨(R u1 Z206 1),Z1247,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R Z3943 u87 87)⟩,⟨(R u15 Z517 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2696 u115 115) u120 120),Z4041⟩,⟨(R Z720 u94 94),(R u40 (R u34 Z1810 34) 40),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4136 u117 117)⟩,⟨(R u82 Z1008 82),(R u98 Z2158 98),Z3670,(R u82 Z1008 82)⟩⟩,⟨⟨Z281,Z1285,Z2374,(R Z3981 u87 87)⟩,⟨Z548,Z1515,Z2779,(R Z4059 u115 115)⟩,⟨Z822,(R u40 (R u34 Z1906 34) 40),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4152⟩,⟨(R u18 Z1077 18),(R (R Z2217 u111 111) u123 123),Z3817,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2247,Z3910⟩,⟨Z400,(R (R Z1388 u92 92) u95 95),(R u34 (R u18 Z2551 18) 34),(R Z4009 u120 120)⟩,⟨(R Z617 u92 92),(R u34 (R u1 Z1668 1) 34),Z2965,Z4085⟩,⟨(R u82 Z907 82),(R u40 (R Z2033 u39 39) 40),Z3491,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1205,Z2269,Z3927⟩,⟨(R u65 Z447 65),Z1411,Z2653,(R Z4027 u87 87)⟩,⟨(R Z665 u79 79),Z1754,Z3003,Z4115⟩,⟨Z951,(R u34 Z2122 34),Z3602,Z951⟩⟩,⟨⟨(R u65 Z226 65),Z1256,(R u45 Z2332 45),Z3947⟩,⟨(R u15 Z524 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4045 u117 117)⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u98 Z1828 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4140⟩,⟨Z1023,Z2170,Z3703,Z1023⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1293 18),(R Z2380 u109 109),Z3985⟩,⟨(R Z560 u79 79),Z1521,Z2872,Z4063⟩,⟨(R Z826 u79 79),(R u40 (R u34 Z1917 34) 40),(R (R Z3229 u94 94) u128 128),(R Z4156 u115 115)⟩,⟨(R u18 Z1089 18),(R (R Z2222 u111 111) u123 123),Z3849,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1185,Z2254,(R Z3914 u120 120)⟩,⟨(R Z404 u104 104),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z4013⟩,⟨(R u15 Z621 15),(R u98 (R u65 Z1694 65) 98),Z2971,(R Z4091 u115 115)⟩,⟨(R u82 Z914 82),(R u45 Z2076 45),Z3498,(R u82 Z914 82)⟩⟩,⟨⟨Z172,(R (R Z1231 u87 87) u120 120),Z2275,Z3933⟩,⟨Z486,Z1415,Z2664,(R Z4031 u87 87)⟩,⟨Z681,(R u103 Z1777 103),Z3017,(R Z4119 u117 117)⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3632,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1265,Z2342,Z3953⟩,⟨(R u15 Z530 15),Z1503,Z2755,Z4049⟩,⟨Z814,(R Z1850 u104 104),Z3195,(R Z4144 u117 117)⟩,⟨Z1038,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3771,Z1038⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1306 18),Z2474,Z3990⟩,⟨Z575,Z1617,Z2912,Z4068⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3321,(R Z4160 u117 117)⟩,⟨(R u82 Z1108 82),Z2228,Z3895,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1126 u94 94),Z2235,Z3901⟩,⟨(R u103 Z330 103),Z1344,Z2488,Z3999⟩,⟨Z598,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4074 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u119 (R u103 Z2003 103) 119),Z3328,Z4165⟩⟩,⟨⟨(R u1 Z104 1),Z1191,Z2259,Z3920⟩,⟨(R u1 Z421 1),Z1400,Z2610,(R Z4018 u87 87)⟩,⟨(R u15 Z632 15),(R u98 Z1736 98),Z2990,(R Z4096 u120 120)⟩,⟨Z926,Z2093,Z3524,Z926⟩⟩,⟨⟨(R Z191 u66 66),Z1239,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3938⟩,⟨Z512,Z1464,Z2693,Z4036⟩,⟨Z704,(R u40 (R u34 Z1800 34) 40),Z3091,Z4133⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3641,(R u82 Z997 82)⟩⟩,⟨⟨Z261,Z1277,Z2369,Z3958⟩,⟨Z542,Z1512,Z2768,Z4056⟩,⟨Z819,(R u103 Z1882 103),(R (R (R Z3201 u61 61) u64 64) u190 190),Z4149⟩,⟨Z1057,Z2200,Z3810,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1141,Z2241,Z3905⟩,⟨(R u40 Z363 40),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2537 u115 115) u117 117),(R Z4006 u115 115)⟩,⟨(R Z612 u92 92),Z1659,(R (R Z2960 u123 123) u125 125),Z4078⟩,⟨(R u82 Z902 82),(R u40 Z2028 40),Z3427,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1199,Z2266,Z3924⟩,⟨(R u65 Z440 65),Z1406,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4023 u87 87)⟩,⟨(R u45 Z638 45),(R u98 Z1742 98),Z2995,Z4100⟩,⟨Z937,(R Z2116 u109 109),Z3560,Z937⟩⟩,⟨⟨(R u1 Z207 1),Z1248,Z2329,Z3944⟩,⟨(R u15 Z518 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2706,Z4042⟩,⟨(R Z721 u94 94),(R u40 (R u34 Z1811 34) 40),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4137 u120 120)⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3691,(R u82 Z1009 82)⟩⟩,⟨⟨Z282,Z1286,Z2375,(R Z3982 u87 87)⟩,⟨Z554,Z1516,Z2799,(R Z4060 u117 117)⟩,⟨Z823,(R u34 Z1910 34),(R (R (R Z3226 u94 94) u125 125) u128 128),(R (R Z4153 u115 115) u117 117)⟩,⟨(R u18 Z1081 18),(R Z2218 u111 111),Z3823,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2250,Z3911⟩,⟨(R Z401 u104 104),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z4010 u120 120)⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),Z2966,Z4088⟩,⟨(R u82 Z909 82),Z2064,Z3493,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2270,Z3929⟩,⟨(R u65 Z449 65),Z1412,Z2654,(R (R Z4028 u87 87) u115 115)⟩,⟨(R (R Z666 u79 79) u109 109),Z1766,Z3004,Z4116⟩,⟨(R (R Z966 u87 87) u115 115),(R u34 Z2125 34),Z3603,(R (R Z966 u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1259,(R u45 Z2333 45),Z3948⟩,⟨(R u15 Z525 15),(R (R Z1499 u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4046 u120 120)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1829 98),(R (R Z3121 u92 92) u123 123),(R Z4141 u115 115)⟩,⟨Z1027,Z2172,Z3726,Z1027⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1297 18),Z2435,Z3986⟩,⟨(R Z564 u79 79),Z1525,(R u40 Z2875 40),Z4064⟩,⟨(R Z827 u79 79),(R u34 Z1922 34),Z3317,(R Z4157 u115 115)⟩,⟨(R u18 Z1094 18),Z2223,Z3854,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1186,Z2255,Z3915⟩,⟨(R Z405 u104 104),Z1395,(R u98 (R u82 Z2583 82) 98),Z4014⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 (R u65 Z1695 65) 98),Z2972,(R Z4092 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u45 Z2077 45),Z3500,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z175,(R (R Z1232 u87 87) u120 120),(R u45 Z2281 45),(R Z3934 u115 115)⟩,⟨Z497,Z1447,Z2665,(R Z4032 u87 87)⟩,⟨(R (R Z694 u16 16) u142 142),(R u103 Z1779 103),Z3071,(R Z4120 u120 120)⟩,⟨(R u18 Z972 18),(R u34 Z2137 34),Z3633,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1267,Z2343,Z3954⟩,⟨(R u15 Z531 15),Z1504,Z2756,Z4050⟩,⟨Z815,Z1852,Z3197,(R Z4145 u120 120)⟩,⟨Z1039,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3773,Z1039⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1322 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3991⟩,⟨Z592,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2922,Z4070⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z3323,(R Z4161 u117 117)⟩,⟨(R u82 Z1109 82),Z2229,Z3896,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1130,Z2236,Z3902⟩,⟨(R u103 Z333 103),Z1349,Z2499,Z4002⟩,⟨Z600,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2947,(R Z4075 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u103 Z2006 103) u104 104) u111 111),Z3385,Z4166⟩⟩,⟨⟨(R u65 Z116 65),Z1192,Z2261,Z3921⟩,⟨(R u1 Z423 1),Z1401,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4019 u87 87)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1737 98),Z2991,Z4097⟩,⟨Z934,Z2106,Z3546,Z934⟩⟩,⟨⟨Z194,Z1242,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3939⟩,⟨(R u15 Z513 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2694 u115 115) u120 120),Z4037⟩,⟨(R Z718 u94 94),(R u34 Z1801 34),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4134⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),Z3644,(R u82 Z999 82)⟩⟩,⟨⟨Z275,Z1280,Z2370,Z3959⟩,⟨Z546,Z1513,Z2776,Z4057⟩,⟨Z820,(R (R Z1903 u109 109) u117 117),Z3220,Z4150⟩,⟨(R (R Z1072 u87 87) u117 117),Z2205,Z3813,(R (R Z1072 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2242,Z3907⟩,⟨(R (R Z374 u16 16) u136 136),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2538 u115 115),(R Z4007 u117 117)⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z4081⟩,⟨(R u82 Z903 82),(R u40 Z2029 40),Z3488,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1200,Z2267,Z3925⟩,⟨(R u65 Z443 65),Z1407,Z2647,(R Z4025 u87 87)⟩,⟨Z650,(R u98 (R Z1745 u66 66) 98),Z2997,Z4101⟩,⟨Z938,Z2117,Z3582,Z938⟩⟩,⟨⟨(R u1 Z211 1),Z1251,(R u45 Z2330 45),Z3945⟩,⟨(R u15 Z519 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2710,Z4043⟩,⟨(R Z722 u94 94),(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z4138⟩,⟨(R u82 Z1012 82),(R u98 Z2161 98),Z3696,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,Z1288,(R Z2376 u109 109),Z3983⟩,⟨Z558,Z1519,(R (R Z2802 u117 117) u120 120),(R Z4061 u120 120)⟩,⟨(R Z824 u79 79),(R u34 Z1911 34),(R (R (R Z3227 u94 94) u125 125) u128 128),(R (R Z4154 u115 115) u120 120)⟩,⟨(R u18 Z1083 18),(R (R Z2219 u111 111) u123 123),Z3847,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1182,Z2252,(R Z3912 u115 115)⟩,⟨(R Z402 u104 104),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z4011⟩,⟨(R u15 Z619 15),(R u98 (R u65 Z1689 65) 98),Z2968,Z4089⟩,⟨(R u82 Z910 82),(R u45 Z2065 45),Z3495,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1225,Z2271,Z3931⟩,⟨(R u65 Z450 65),Z1413,Z2655,(R (R Z4029 u87 87) u117 117)⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1768 u39 39),Z3015,Z4117⟩,⟨(R (R Z969 u87 87) u115 115),(R u34 Z2128 34),Z3604,(R (R Z969 u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z231 65),Z1260,(R u45 Z2339 45),Z3950⟩,⟨Z528,Z1501,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4047⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1839 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4142 u115 115)⟩,⟨Z1032,Z2174,Z3756,Z1032⟩⟩,⟨⟨Z300,(R u18 Z1299 18),(R u40 Z2446 40),Z3987⟩,⟨Z565,Z1526,(R u40 Z2878 40),Z4065⟩,⟨Z830,(R u34 Z1924 34),Z3318,(R (R Z4158 u117 117) u120 120)⟩,⟨(R u18 Z1095 18),Z2224,Z3866,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1187,Z2256,Z3916⟩,⟨Z406,Z1397,(R u98 (R u82 Z2586 82) 98),Z4015⟩,⟨(R u45 Z628 45),(R u34 (R Z1729 u2 2) 34),Z2977,(R Z4093 u117 117)⟩,⟨Z917,Z2080,Z3505,Z917⟩⟩,⟨⟨Z176,(R (R Z1233 u87 87) u120 120),(R u45 Z2283 45),(R Z3935 u117 117)⟩,⟨Z498,Z1452,Z2670,(R Z4033 u87 87)⟩,⟨(R (R Z695 u16 16) u142 142),(R u103 Z1790 103),Z3085,Z4121⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3635,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1268,Z2345,(R Z3955 u115 115)⟩,⟨Z532,Z1507,Z2757,Z4051⟩,⟨Z816,(R u45 Z1860 45),(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4146 u120 120)⟩,⟨Z1043,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3793,Z1043⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1323 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3992⟩,⟨Z593,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4071⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z3324,(R Z4162 u120 120)⟩,⟨(R u82 Z1114 82),Z2230,Z3898,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1132,Z2239,Z3903⟩,⟨(R (R Z347 u79 79) u87 87),Z1355,Z2511,Z4003⟩,⟨Z604,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2948,Z4076⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 Z2025 40),Z3390,Z4167⟩⟩,⟨⟨(R u65 Z117 65),Z1196,Z2262,(R Z3922 u87 87)⟩,⟨(R u1 Z424 1),Z1403,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4020 u87 87)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1739 98),Z2992,Z4098⟩,⟨Z935,(R Z2112 u109 109),Z3553,Z935⟩⟩,⟨⟨(R u1 Z205 1),Z1245,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3941⟩,⟨Z516,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2695 u115 115) u120 120),Z4039⟩,⟨Z719,(R u34 Z1802 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4135 u115 115)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3651,(R u82 Z1000 82)⟩⟩,⟨⟨Z277,Z1282,Z2371,Z3960⟩,⟨Z547,Z1514,Z2778,Z4058⟩,⟨Z821,Z1905,(R (R Z3224 u125 125) u128 128),Z4151⟩,⟨Z1076,Z2211,Z3816,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2243,Z3909⟩,⟨Z380,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2541,(R Z4008 u117 117)⟩,⟨(R Z616 u92 92),(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),Z4082⟩,⟨(R u82 Z906 82),(R u40 Z2031 40),Z3489,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1202,Z2268,Z3926⟩,⟨(R u65 Z446 65),Z1410,Z2652,(R Z4026 u87 87)⟩,⟨Z652,Z1746,Z2998,Z4102⟩,⟨Z941,(R u34 Z2119 34),Z3585,Z941⟩⟩,⟨⟨(R u1 Z212 1),Z1254,(R u45 Z2331 45),Z3946⟩,⟨Z522,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4044 u115 115)⟩,⟨(R u15 Z735 15),(R u98 Z1827 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4139⟩,⟨(R Z1021 u92 92),(R u98 Z2163 98),Z3697,(R Z1021 u92 92)⟩⟩,⟨⟨Z288,(R u18 Z1290 18),(R Z2377 u109 109),Z3984⟩,⟨(R Z559 u79 79),Z1520,(R u40 Z2871 40),Z4062⟩,⟨(R Z825 u79 79),(R u40 (R u34 Z1916 34) 40),(R (R Z3228 u94 94) u125 125),(R Z4155 u115 115)⟩,⟨(R u18 Z1087 18),(R (R Z2221 u111 111) u123 123),Z3848,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z88,Z1184,Z2253,(R Z3913 u117 117)⟩,⟨(R Z403 u104 104),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z4012⟩,⟨(R u15 Z620 15),(R u98 (R u65 Z1692 65) 98),Z2969,Z4090⟩,⟨(R u82 Z912 82),Z2074,Z3496,(R u82 Z912 82)⟩⟩,⟨⟨Z139,(R (R Z1230 u87 87) u120 120),Z2273,Z3932⟩,⟨(R u65 Z452 65),Z1414,Z2656,(R (R Z4030 u87 87) u120 120)⟩,⟨Z671,(R Z1769 u39 39),Z3016,(R Z4118 u115 115)⟩,⟨Z970,(R u34 Z2131 34),Z3613,Z970⟩⟩,⟨⟨(R u65 Z232 65),Z1262,Z2341,Z3952⟩,⟨(R u15 Z529 15),Z1502,Z2753,Z4048⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1840 98),Z3177,(R Z4143 u117 117)⟩,⟨Z1037,Z2185,Z3765,Z1037⟩⟩,⟨⟨(R u15 Z302 15),(R u18 Z1303 18),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3988⟩,⟨Z573,Z1606,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4066⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3319,(R Z4159 u117 117)⟩,⟨(R u82 Z1103 82),Z2226,Z3868,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1189,Z2257,Z3917⟩,⟨(R u1 Z417 1),Z1398,(R u98 (R u82 Z2587 82) 98),Z4016⟩,⟨(R u15 Z630 15),(R u98 Z1731 98),Z2978,(R Z4094 u117 117)⟩,⟨Z922,(R u45 Z2083 45),Z3517,Z922⟩⟩,⟨⟨Z184,Z1235,(R u45 Z2285 45),(R Z3936 u120 120)⟩,⟨(R Z509 u66 66),Z1453,Z2671,Z4034⟩,⟨Z701,(R Z1796 u115 115),Z3086,Z4122⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3637,(R u18 Z983 18)⟩⟩,⟨⟨Z244,Z1273,Z2367,(R Z3956 u117 117)⟩,⟨Z536,Z1509,Z2762,Z4052⟩,⟨Z817,(R u45 Z1872 45),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4147⟩,⟨Z1046,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3797,Z1046⟩⟩,⟨⟨(R u15 Z317 15),Z1341,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3995⟩,⟨Z595,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4072⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),Z3325,(R Z4163 u120 120)⟩,⟨(R u82 Z1115 82),Z2231,Z3899,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
