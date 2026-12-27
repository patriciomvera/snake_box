import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2483903 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136354475212896) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082665643) (lf 5369315398) (lf 66528306159701)) (node (lf 96216999387275) (lf 102816619585683) (lf 118761685926038) (lf 3178789)) (node (lf 963870386017198214) (lf 136901614182553) (lf 105181121517887267174711324) (lf 9664503824)) (node (lf 417827) (lf 1876173) (lf 66527500755017) (lf 117659421818926))) (node (node (node (lf 9597689991) (lf 133056611369066) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 123159329734856) (lf 139104933028021)) (node (lf 3422740499) (lf 12416622771) (lf 66526963769417) (lf 3309875)) (node (lf 1269787) (lf 103916399648923) (lf 6510313560) (lf 10201374744)) (node (lf 1026919682631073954) (lf 126457260597382) (lf 15906726115) (lf 15369420854))) (node (node (lf 900812294652502150) (lf 11879702699) (lf 118211795902611) (lf 136905574121656)) (node (lf 29139004497941) (lf 30790016876566) (lf 136904298930377) (lf 3277139)) (node (lf 85772310036618) (lf 68723570860061) (lf 133606435250403) (lf 15369207836)) (node (lf 100617059360903) (lf 15638143177) (lf 139104127393965) (lf 138550948364346))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 16443449557) (lf 139104597409980)) (node (lf 47832446984211) (lf 3825655833) (lf 1810525) (lf 3285391)) (node (lf 8117414157133615939724) (lf 4094107697) (lf 56631493189671) (lf 15033172003)) (node (lf 11879653513) (lf 6241755211) (lf 64329148555347) (lf 133055269191766)))) (node (node (node (node (lf 1204363) (lf 15704342629) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 1712209) (lf 68727597867093)) (node (lf 44533509398543) (lf 6863008549520194945170) (lf 1777753) (lf 3309861)) (node (lf 396347555212083220) (lf 1116994424628641944) (lf 123709890863261) (lf 136349106503696)) (node (lf 1466531) (lf 5839069255) (lf 108807751456828358694338600) (lf 15369355310))) (node (node (node (lf 11208351879) (lf 138554706460786) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 1728595) (lf 2039929)) (node (lf 5570453523) (lf 12685090997) (lf 123709622509781) (lf 3178821)) (node (lf 6107144219) (lf 103366643826858) (lf 123709622460577) (lf 133051108442136)) (node (lf 56628540153895) (lf 7047028807) (lf 15772442795) (lf 136351656640566))) (node (node (lf 5033287691) (lf 1450033) (lf 133055135768722) (lf 2072701)) (node (lf 117108525703317) (lf 101717107859607) (lf 9150593986187843240136) (lf 3244381)) (node (lf 414364153013288980) (lf 8389107757) (lf 1876069) (lf 136349911810076)) (node (lf 8486285992611741450374) (lf 6107537483) (lf 1925295) (lf 1876035))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 1761367) (lf 1139544861982818492)) (node (lf 47832446984199) (lf 3825639449) (lf 53332555816989) (lf 3342709)) (node (lf 213014) (lf 491568) (lf 56631426072614) (lf 15435874339)) (node (lf 15637749897) (lf 14027432139) (lf 63779392602162) (lf 827482)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 663625) (lf 112434676543674628493180980)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 53332287348809) (lf 3309863)) (node (lf 119307280490633) (lf 33539064487963) (lf 1135030266232471756) (lf 10939990040)) (node (lf 1417379) (lf 5839052807) (lf 1117020816129425608) (lf 136351119769646))) (node (node (lf 13356032135) (lf 15906218125) (lf 63228026216531) (lf 66528238960728)) (node (lf 10403111059) (lf 16443154581) (lf 136904298930391) (lf 3293509)) (node (lf 3959644171) (lf 102816283967642) (lf 123709823778976) (lf 95667980976156)) (node (lf 56628540137479) (lf 3837319128084159971336) (lf 7315742797) (lf 12482986042))) (node (node (lf 9597722763) (lf 401455) (lf 7852433491) (lf 68727262249052)) (node (lf 1677910035) (lf 101167352135830) (lf 51133398278219) (lf 3260771)) (node (lf 103914386186389) (lf 139100906021045) (lf 958565) (lf 12214255651)) (node (lf 3825541159) (lf 7181262859) (lf 7315726385) (lf 16643981379))) (node (node (lf 3154255887) (lf 92484965266054652776169490) (lf 48384350765126) (lf 3260675)) (node (lf 100615582834823) (lf 8120639513) (lf 68725718605853) (lf 83572547584016)) (node (lf 88521223381137) (lf 680003) (lf 15504007367) (lf 16241680498)) (node (lf 58827831877675) (lf 15906513101) (lf 134706483585203) (lf 16241279066)))) (node (node (node (node (lf 4764852231) (lf 128658296356966) (lf 4764852231) (lf 4764852231)) (lf 3020251149) (lf 6510223433) (lf 136905641320629)) (node (lf 1204243) (lf 7852204085) (lf 66526426882073) (lf 3309867)) (node (lf 7969822190145161576596) (lf 32989308665882) (lf 1135028616360984732) (lf 10201096216)) (node (lf 1876137) (lf 118210990497927) (lf 59380809351242) (lf 117659958689846))) (node (node (lf 92919001325703) (lf 26391433527334) (lf 102157552558725185994768402) (lf 136905641238745)) (node (lf 14161240211) (lf 31339772698647) (lf 136903762043033) (lf 3342663)) (node (lf 50031738707979) (lf 4094124061) (lf 63229100089443) (lf 117658213859356)) (node (lf 100617059377319) (lf 13490512009) (lf 8389500973) (lf 126456320278586))) (node (node (lf 11476787339) (lf 401425) (lf 14564368595) (lf 139104664527069)) (node (lf 47830433718279) (lf 1515577) (lf 50583642456138) (lf 3342697)) (node (lf 121508719763613) (lf 139100905971869) (lf 2007269) (lf 14362001443)) (node (lf 7046897705) (lf 15705145547) (lf 7248609328) (lf 14362124374))) (node (node (lf 122891) (lf 100617462112403) (lf 119311441748167) (lf 3350935)) (node (lf 118209782145159) (lf 101717107875993) (lf 53332555702301) (lf 102264245534736)) (node (lf 88521156264080) (lf 1679561) (lf 1908841) (lf 16912769148)) (node (lf 58827831861259) (lf 8707854109071898132620) (lf 134156727763122) (lf 15369764960))))) (node (node (node (node (node (lf 1138823) (lf 138553498501216) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 5369315342) (lf 66528306159669)) (node (lf 96216999387271) (lf 133603213631667) (lf 972895731106496662) (lf 3195173)) (node (lf 963870385950048390) (lf 833265998702641304) (lf 139103322218709) (lf 126453501706256)) (node (lf 811043) (lf 1876181) (lf 66527500754985) (lf 11677679662))) (node (node (node (lf 10134560903) (lf 136355146301546) (lf 10134560903) (lf 10134560903)) (lf 11879686315) (lf 114912656949392) (lf 9150688575524852891828)) (node (lf 5570224147) (lf 12685058227) (lf 53332287234073) (lf 3326259)) (node (lf 1946378259) (lf 103916399583387) (lf 6510313552) (lf 15369175064)) (node (lf 1368103) (lf 1646665) (lf 15906726059) (lf 126456051843126))) (node (node (lf 1138699) (lf 11745452199) (lf 133605092909203) (lf 136905573990584)) (node (lf 46731190542357) (lf 30239925518358) (lf 123709622395033) (lf 3293523)) (node (lf 102265051635858) (lf 4094074909) (lf 1053968771944571042) (lf 126454307012636)) (node (lf 127005875364007) (lf 15638012041) (lf 1067481769849749676) (lf 14362001475))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 14564368533) (lf 139104597278908)) (node (lf 3691175943) (lf 8120639543) (lf 53332555817045) (lf 3178869)) (node (lf 8117414155484147122316) (lf 4026990640) (lf 57181517660230) (lf 15033720928)) (node (lf 15637815465) (lf 6241787981) (lf 64329148424243) (lf 136353804124246)))) (node (node (node (node (lf 1335435) (lf 15705350250) (lf 1335435) (lf 1335435)) (lf 129205167022219) (lf 6510223437) (lf 68727597867061)) (node (lf 114909770817679) (lf 8929043885775664726162) (lf 53332287348821) (lf 3326245)) (node (lf 396347555212083208) (lf 1116994424494424216) (lf 139103322218653) (lf 138548129792016)) (node (lf 1859747) (lf 6912811079) (lf 136904835915977) (lf 126455514972206))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 50033618231379) (lf 66528306077785)) (node (lf 10134659219) (lf 12416622741) (lf 136903762043093) (lf 3195205)) (node (lf 50031738724379) (lf 103366643826842) (lf 123709823844560) (lf 136349643374616)) (node (lf 30239724199943) (lf 5973352521) (lf 1062978719843958954) (lf 138550679928886))) (node (node (lf 2885902347) (lf 3288719405) (lf 1744981) (lf 68727329366109)) (node (lf 954862087250813074) (lf 100617327796375) (lf 8265118743802991411352) (lf 3342685)) (node (lf 414364153013288972) (lf 8389107741) (lf 827491) (lf 138548935098396)) (node (lf 8486322021408760414342) (lf 7181279307) (lf 1892527) (lf 15435874371))) (node (node (lf 1171471) (lf 63225878470707) (lf 48934106587159) (lf 3162371)) (node (lf 84023517546404981246148614) (lf 8120639541) (lf 68725718605909) (lf 3252619)) (node (lf 213006) (lf 458800) (lf 15638257891) (lf 15436374118)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 63228495937586) (lf 1876058)))) (node (node (node (node (lf 1006706695) (lf 16644874360) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 794705) (lf 112434676557187076642734132)) (node (lf 7674638256168252850316) (lf 3557187605) (lf 66526963769431) (lf 3326247)) (node (lf 119309428007061) (lf 33539064422427) (lf 1008927826794610844) (lf 95667712540696)) (node (lf 1482915) (lf 6912794631) (lf 1049465172316979368) (lf 138550143057966))) (node (node (lf 7305658333200028598407) (lf 8707709976289488486540) (lf 50033618214931) (lf 66528238960696)) (node (lf 12013723795) (lf 1499191) (lf 123709622509721) (lf 3342661)) (node (lf 6107127819) (lf 1548349) (lf 123709555343520) (lf 100066027552796)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 7315742765) (lf 123157785346106))) (node (node (lf 10403029131) (lf 3288719377) (lf 6241853525) (lf 68727262249020)) (node (lf 1677910023) (lf 828762948696850582) (lf 51133398278171) (lf 3309923)) (node (lf 121506572230805) (lf 103916399599773) (lf 1876195) (lf 12215148598)) (node (lf 3825606697) (lf 58829979607051) (lf 7315529777) (lf 16912449603))) (node (node (lf 139279) (lf 92487031301390908245950482) (lf 48384350765078) (lf 3285391)) (node (lf 118207768879239) (lf 66524279021593) (lf 68725987057749) (lf 85771570872336)) (node (lf 123705863938201) (lf 811075) (lf 15504007335) (lf 16643981347)) (node (lf 32438747488267) (lf 15906611405) (lf 133605898215603) (lf 16643981402)))) (node (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 6510223377) (lf 139104664576213)) (node (lf 1812111379) (lf 4094074901) (lf 66526963769429) (lf 3326251)) (node (lf 7969822186296669536392) (lf 32989308600346) (lf 1843297) (lf 117657945423896)) (node (lf 1482925) (lf 127007083520135) (lf 59380809351210) (lf 12214550582))) (node (node (lf 92919001391241) (lf 26391433527310) (lf 102158438002440724053245970) (lf 136905641238713)) (node (lf 14161436819) (lf 30239992635415) (lf 136904298930389) (lf 3293515)) (node (lf 85232590957988797898440714) (lf 8389107771) (lf 106993846205060452603936802) (lf 10469720092)) (node (lf 96218610196615) (lf 14564335817) (lf 110016824868412175078228012) (lf 128655343566906))) (node (node (lf 13624270987) (lf 97318524526737) (lf 14832804051) (lf 139104664527037)) (node (lf 47832447000599) (lf 3825655861) (lf 50583642456090) (lf 3178861)) (node (lf 121508719730837) (lf 139100905906333) (lf 1892455) (lf 14362632278)) (node (lf 12416524455) (lf 13691871370) (lf 7248412720) (lf 15369683030))) (node (node (lf 3154239495) (lf 133602945179827) (lf 119311441748119) (lf 3162391)) (node (lf 819738705199775878) (lf 136901614297257) (lf 68725987057693) (lf 117657408552976)) (node (lf 123156108116120) (lf 1745097) (lf 8121032807) (lf 100067235512366)) (node (lf 90067113590792198824411146) (lf 5436432399) (lf 133605831098546) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 15435874405) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 5369282574) (lf 68727329415253)) (node (lf 95667176464522) (lf 133602945163411) (lf 118761685827734) (lf 3227941)) (node (lf 1253401) (lf 1116994424628740264) (lf 123709890928797) (lf 128652524994576)) (node (lf 1368227) (lf 125358554317000) (lf 8121032777) (lf 123156980039726))) (node (node (node (lf 13355786375) (lf 138554169589866) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 123159329734800) (lf 9298262528114529304756)) (node (lf 3422773267) (lf 12148170901) (lf 66526963769369) (lf 3277117)) (node (lf 1946378251) (lf 102816351084699) (lf 6510280784) (lf 126454038577176)) (node (lf 30239724216359) (lf 5436416071) (lf 130307900334283) (lf 128655075131446))) (node (node (lf 1812062219) (lf 11745452175) (lf 133055269994707) (lf 1121530463204868280)) (node (lf 86321931657363) (lf 101717107957927) (lf 136904298930329) (lf 3342675)) (node (lf 102265051635850) (lf 8389107765) (lf 1089997568963535010) (lf 128653330300956)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 1135037413527748780) (lf 737347))) (node (node (lf 95118293082253) (lf 32439150206995) (lf 16443482325) (lf 139104060407996)) (node (lf 5838659591) (lf 66524279136297) (lf 53332555817037) (lf 3277173)) (node (lf 8117414157133615890572) (lf 4026990640) (lf 57181517660198) (lf 1876003)) (node (lf 12416524425) (lf 7315529805) (lf 63779392733266) (lf 138552827412566)))) (node (node (node (node (lf 1335443) (lf 16241279077) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 663629) (lf 66528305913909)) (node (lf 6493974569610265067656) (lf 8929061900174174208146) (lf 66526426882133) (lf 3162407)) (node (lf 101715094462613) (lf 1531963) (lf 139103053717661) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 56630687899719) (lf 136904835915945) (lf 128654538260526))) (node (node (lf 11208417415) (lf 15906250925) (lf 63227757764691) (lf 66528305946681)) (node (lf 12013707411) (lf 16443187381) (lf 119311441764505) (lf 3227973)) (node (lf 3959644179) (lf 103366643761306) (lf 1013430876934635680) (lf 138548666662936)) (node (lf 56628540203047) (lf 7047094345) (lf 1941613) (lf 12482797626))) (node (node (lf 5033385995) (lf 3288719401) (lf 5973385299) (lf 68727329366077)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3318163)) (node (lf 121506840682651) (lf 95509714816837451367415836) (lf 860261) (lf 11677319203)) (node (lf 1384489) (lf 7181393995) (lf 15705358510) (lf 15704342595))) (node (node (lf 1140973579) (lf 63225610002451) (lf 48934106488855) (lf 3187075)) (node (lf 100615582834835) (lf 3825541145) (lf 51133398294557) (lf 3187075)) (node (lf 180238) (lf 581699) (lf 128108608643271) (lf 15704342563)) (node (lf 1400875) (lf 13758980237) (lf 134706483716307) (lf 15435874394)))) (node (node (node (node (lf 1543626759) (lf 16912449637) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 663569) (lf 139104933028083)) (node (lf 7674638256168252850312) (lf 7852171315) (lf 53332287348761) (lf 3162411)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 1135030266232471708) (lf 100065759117336)) (node (lf 1417385) (lf 98531217821732469624815622) (lf 1925227) (lf 102266795671606))) (node (node (lf 84122371432583) (lf 1433647) (lf 63227757748243) (lf 66528238829624)) (node (lf 14161207443) (lf 31339772796967) (lf 136903762043081) (lf 3162439)) (node (lf 6107389979) (lf 4094124085) (lf 1013430876934635680) (lf 102265050841116)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 68726792478765) (lf 12483076154))) (node (node (lf 13624254603) (lf 401453) (lf 7852466261) (lf 68727262117948)) (node (lf 3691192343) (lf 101167352037526) (lf 51133398212635) (lf 3342691)) (node (lf 121508719730843) (lf 139100906021037) (lf 1908965) (lf 12482723875)) (node (lf 3288670217) (lf 99740291233316286277107722) (lf 7047094321) (lf 14362034262))) (node (node (lf 3154255887) (lf 92487031319405306755432466) (lf 48384350666774) (lf 3293443)) (node (lf 118209782161559) (lf 101717107974297) (lf 53332555767837) (lf 95667175669776)) (node (lf 123705863938193) (lf 630857) (lf 127008828350631) (lf 16644333688)) (node (lf 58827831894059) (lf 14832738445) (lf 134156727894226) (lf 16912449626)))) (node (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 123709085556881) (lf 139104664576181)) (node (lf 3422724115) (lf 7852236853) (lf 53332287332377) (lf 3162419)) (node (lf 7969822190145161576584) (lf 32438948806682) (lf 53332555800657) (lf 10201284632)) (node (lf 1876141) (lf 127008023044231) (lf 59380809154602) (lf 123157516910646))) (node (node (lf 110511187435657) (lf 26391433494542) (lf 102158438020455122562727954) (lf 136905641107641)) (node (lf 7748434236364146507923) (lf 30790016974886) (lf 123709622493337) (lf 3342667)) (node (lf 102814874558611) (lf 68723570860085) (lf 106994141352965631956762658) (lf 123155772080156)) (node (lf 100616656707719) (lf 15638077641) (lf 139104127639757) (lf 133053390143546))) (node (node (lf 11476885643) (lf 97318524493969) (lf 16443416787) (lf 139104664395965)) (node (lf 3691175955) (lf 31339772813337) (lf 50583642390554) (lf 3244397)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 57731273482311) (lf 737315)) (node (lf 15637749927) (lf 1679437) (lf 6979977264) (lf 126458199326806))) (node (node (lf 122887) (lf 102816485367955) (lf 118761685926086) (lf 3211543)) (node (lf 963853893275631750) (lf 136901614297241) (lf 68725718491165) (lf 9664413712)) (node (lf 319523) (lf 1876169) (lf 7047274569) (lf 102266258800686)) (node (lf 90068884478223274941366282) (lf 5436399631) (lf 2007157) (lf 128657893703776))))) (node (node (node (node (node (lf 1335431) (lf 15436914790) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 4966629390) (lf 68727329415221)) (node (lf 95667176464518) (lf 133603213598867) (lf 118211594469526) (lf 3260709)) (node (lf 31337759285257) (lf 1116994424628740248) (lf 139103322218701) (lf 133050571571216)) (node (lf 1400995) (lf 1630279) (lf 8121032745) (lf 11677769774))) (node (node (node (lf 10134610055) (lf 136355683172466) (lf 10134610055) (lf 10134610055)) (lf 11611234445) (lf 123159329702032) (lf 9298276040562678857908)) (node (lf 5570256915) (lf 16443154611) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 3959660571) (lf 846779546229620890) (lf 123709890961569) (lf 128653061865496)) (node (lf 56628003282983) (lf 5973286983) (lf 130307900334251) (lf 133053121708086))) (node (node (lf 2885804043) (lf 792729753094504590) (lf 117661972979858) (lf 136904768684216)) (node (lf 99516339658901) (lf 101717107957911) (lf 136903761928345) (lf 3211609)) (node (lf 1286173) (lf 4094009373) (lf 1089999767986790562) (lf 133051376877596)) (node (lf 6715398561535624495238) (lf 1663051) (lf 1925351) (lf 15033172035))) (node (node (lf 112710479126669) (lf 63225878454323) (lf 16443416725) (lf 1139544861982818492)) (node (lf 5838921751) (lf 66524279136281) (lf 68725987057755) (lf 3309941)) (node (lf 1812127759) (lf 491576) (lf 57181517430822) (lf 1876131)) (node (lf 15637881001) (lf 7315628109) (lf 63779392733234) (lf 15033172058)))) (node (node (node (node (lf 89070240874630) (lf 16242221170) (lf 89070240874630) (lf 89070240874630)) (lf 8633859947400709554314) (lf 6510223433) (lf 112434528969722038816768052)) (node (lf 7674566190327676371080) (lf 3825639475) (lf 48934106603545) (lf 3211559)) (node (lf 101715631349911) (lf 33539064487979) (lf 139103053652125) (lf 10200834072)) (node (lf 1384611) (lf 6912925767) (lf 136904835670185) (lf 133052584837166))) (node (node (lf 13355901063) (lf 15906349229) (lf 63228026200147) (lf 66527500640313)) (node (lf 14161191059) (lf 16443220149) (lf 123709622509769) (lf 3260741)) (node (lf 6107127827) (lf 846779546229620890) (lf 123709823844512) (lf 10469269532)) (node (lf 56628003266567) (lf 7047159881) (lf 8389501035) (lf 117660227125306))) (node (node (lf 5033517067) (lf 3288719377) (lf 6241820755) (lf 68726792364093)) (node (lf 1237015) (lf 101167352135846) (lf 9150593986187708924056) (lf 3162467)) (node (lf 86322065875085) (lf 103916399665309) (lf 893029) (lf 11678277678)) (node (lf 3288670247) (lf 6107521035) (lf 7315726417) (lf 16241279043))) (node (node (lf 1140973575) (lf 63225878437907) (lf 47834326425623) (lf 3195139)) (node (lf 118207768879251) (lf 8120639529) (lf 68725718605901) (lf 3219847)) (node (lf 1745010702) (lf 614467) (lf 15638257863) (lf 16241279011)) (node (lf 58827026571307) (lf 14832771277) (lf 134706483716275) (lf 15704342618)))) (node (node (node (node (lf 2617368583) (lf 16913309820) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 6510223437) (lf 136905641320661)) (node (lf 7674638256168252833928) (lf 4094107701) (lf 66526426882121) (lf 3244331)) (node (lf 7969714099905612644488) (lf 32989308665898) (lf 1135030266232406172) (lf 102264782405656)) (node (lf 1482921) (lf 127008023060679) (lf 59930565173323) (lf 12214362166))) (node (node (lf 92918464454791) (lf 26941189349391) (lf 63228026183699) (lf 66527433523256)) (node (lf 12013756563) (lf 31339772796951) (lf 119311441666201) (lf 3211591)) (node (lf 50031738707987) (lf 4094124077) (lf 1859683) (lf 10469531676)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 8389501005) (lf 15369453626))) (node (node (lf 10403045515) (lf 401449) (lf 7852499029) (lf 68726725247036)) (node (lf 5838675991) (lf 100617260679318) (lf 50033349713947) (lf 3309929)) (node (lf 121506840682645) (lf 139100906021021) (lf 1941733) (lf 12483584058)) (node (lf 7046832169) (lf 129206375243915) (lf 7248609360) (lf 123159664394326))) (node (node (lf 3154239499) (lf 102816619602099) (lf 47834259308566) (lf 3326211)) (node (lf 118209782145171) (lf 136901614297269) (lf 68725987057741) (lf 100065222246416)) (node (lf 123705863905425) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 16912449571)) (node (lf 58827026554891) (lf 15906480269) (lf 134156727894194) (lf 15033213024)))) (node (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 123709085524113) (lf 139104933028053)) (node (lf 1812127763) (lf 4279914871868140961812) (lf 66526426865689) (lf 3277107)) (node (lf 7969822190145161560200) (lf 103916399648939) (lf 53332488683600) (lf 123155503644696)) (node (lf 1876149) (lf 126458200129735) (lf 58830449360938) (lf 12214640694))) (node (node (lf 900812294115631238) (lf 25841342136334) (lf 133605092925651) (lf 136905574121688)) (node (lf 46732801122323) (lf 30790016974870) (lf 136903762026649) (lf 3162451)) (node (lf 102814874558603) (lf 68723570860077) (lf 106994141370980030466244642) (lf 10469810204)) (node (lf 127005875314855) (lf 14027399305) (lf 139104127639725) (lf 136351925076026))) (node (node (lf 13624369291) (lf 97318457409704) (lf 14832836821) (lf 139104597410012)) (node (lf 5838659603) (lf 3825655849) (lf 50033282596890) (lf 3342701)) (node (lf 8117414157133615939732) (lf 1135011022027194524) (lf 57731273482279) (lf 1335386)) (node (lf 12416589993) (lf 5436448843) (lf 1990771) (lf 128657222615126))) (node (node (lf 385039) (lf 133603213615283) (lf 972895731106496662) (lf 3293467)) (node (lf 963870386017198226) (lf 136901614280857) (lf 105180088500219139439820828) (lf 123154966773776)) (node (lf 352291) (lf 1745101) (lf 7047274537) (lf 11677491246)) (node (lf 90068884532266470469812234) (lf 5033746447) (lf 68727597867123) (lf 133055940280416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd2416c54f0b75 0x1002417c25904a2 0x20ce40088318826 0x20d61b683730ac5) (w 0x20de0be81830ac9 0x1c2241cc3bb0709 0x20bc2ee483b84b2 0x20fe038823a907b)) (q (w 0x21063fd857b1001 0x15ec421c4a50e49 0x211e09a8168908b 0xcaa424c7f30f7e) (w 0x210c3fd484b8162 0x4841954843903a 0x213e12c836a909b 0xe12428c1350f65))) (q (q (w 0x15ec31844b7896e 0x1fb409a87b890a7 0x215e178863490ab 0x63435886cd0d11) (w 0x76c168485986ee 0x217616c82d090b7 0x177242fc3e91071 0x4d40b548618af6)) (q (w 0x219637586dc90c7 0x219e0c685bb0d0a 0xddc2dd88650d59 0x21960d682388b77) (w 0x21a609081ed0659 0xcb2435c28305a1 0xa0c194486d8242 0x21c6128836a90df)))) (q (q (q (w 0x21ce1b383390e75 0x121243ac0cf05a1 0x15ec41e487781e6 0x21e60fa823a907b) (w 0x149443dc62f0bb9 0xa1c007487d86d6 0x1bb434e487f8312 0x1a760c682730d02)) (q (w 0xd92440c2e30579 0xab431348838676 0x182c19e8652910b 0xecc1dd8484867b) (w 0x2136199884c910f 0xa22444c0d502d9 0x8a4330488b8542 0xcec1b3488d844a))) (q (q (w 0x1b2437586ac911f 0x17e227fc4ff06ee 0x1d6c00748918c2a 0x1ecc1ab88029127) (w 0x1d7e3af800e912b 0x225e3d8813d027e 0x3a44cc779001d 0x1d5c00747638ec6)) (q (w 0x226e33c86b28eaf 0x227628385030709 0x198225bc4ad096d 0x67c2ab855906ba) (w 0x240a1489f833a 0x1d9c0074143828a 0x98418c4145870a 0x155c2ac865e8ecf))))) (q (q (q (q (w 0x188c1f8865e9143 0x1d4c00748a3870a 0x1e6417187e28ea7 0x1e6424987a8914b) (w 0xb8c40048a78f3a 0xbf416848a98f3a 0x9d4339869e9157 0x1d6c0d046738d0e)) (q (w 0x1aa41bb475b8fb6 0x155c2ac8660915b 0x205c3bc81a0915f 0x63433c868a8ef3) (w 0x1a2e30a86428cf3 0xca2458c5590bed 0xb5a459c32b00ba 0x17da45ac1850312))) (q (q (w 0x185431f48b78c2a 0x206c21887ec9173 0xcec19c874a9177 0x22fe1a58368917b) (w 0x23063dc83390e85 0x230e3a383390f79 0x2316398834b0f25 0x3a463c57b0acd)) (q (w 0x22d400748c98e9e 0x232e29c87fc916b 0x1f9a152c2a50199 0x17d2466c73d0252) (w 0x722467c5530ab2 0x156432048d1830a 0xa0416848d38aaa 0x124c3c848d581da)))) (q (q (q (w 0x13c43f348d78f02 0xc6a46cc73d1006 0x65c18348db83ea 0x93c1b543078612) (w 0x1e6c0d687ec8613 0xa84154832a91bb 0x2386376866a91bf 0x238e0c680010d02)) (q (w 0x18d20f7c1ef03ee 0xb8c41141f78c02 0x239e13082cc91cb 0x19ac00048e98346) (w 0x17fc2f4466b8cda 0x23ae11182108cdb 0x1caa476c33306cd 0x1dea477c2e105c6))) (q (q (w 0x17fc32a48f185c6 0x23d60d6856891e7 0x15160c585530a89 0xdaa2afc55f0579) (w 0x15ec31b48f785c6 0x17f4199866291f3 0x836195820c91f7 0x198a47ec4610c45)) (q (w 0xabc32f48ff8bfa 0x9ac18c49018cca 0x24160fa859c9207 0x167a483c5fd0cc1) (w 0x16b433249098a72 0x24360d682bc9217 0x1aa435fc6ed0d7d 0x24462bc8562921f)))))) (q (q (q (q (q (w 0xcc2489c5af0cad 0xed41d0491583da 0x176a48bc4870902 0x216c46849198b5e) (w 0x246e22f838490b7 0xe1248ec0310909 0x12bc1c2491f88c2 0x13041c249218952)) (q (w 0x249613082d69247 0x1512493c1950615 0xe12494c5ab0b8e 0xab4312492b88b6) (w 0xd72496c63f0c8e 0x15e4323492f8546 0xc0a499c2d91263 0x79c2c949358542))) (q (q (w 0x234249bc63f0c86 0x216c16b493983b6 0x1c46388800e9277 0xddc00088e10d51) (w 0x172c2e485428d53 0x98c13488e291c3 0x1974157862684c7 0x63e0c7800e927b)) (q (w 0x24fe31f85591259 0x17da4a0c3bd0709 0xa0c16b49438a6e 0x14cc1f7852e928b) (w 0x25262bc8640928f 0x217e298885f0a5d 0x14ba4a5c2830661 0x197a4a6c5310776)))) (q (q (q (w 0x4ac39c494f88c2 0x154c2a149518faa 0x14541bf85168a87 0x145e20d85248a2b) (w 0x17d243bc4b710ed 0x12d431f495388ca 0x79c32149558b1e 0x198c3c941e78c7e)) (q (w 0x19ce339818c92af 0x25661f783f50121 0x17ea4adc0d702d1 0xcec18c495d8506) (w 0x25862ff863492bf 0x258e1e483cf0d51 0xd9a4b2c4b10901 0x5d421149678696))) (q (q (w 0xdfc1bd852b0a5e 0x167c18a85ea92d3 0x25b62d7859892d7 0x1aa24b7c13509b9) (w 0x11c406f89718856 0x10cc4b8497388ea 0x158c2bf81b292e3 0x1b3434889758ad2)) (q (w 0xe3c07280010cea 0x25c423b80df079e 0x158c20280170afa 0xf241e7838f0ad2) (w 0x130c25e838492ef 0x248e25d892292f3 0x25ee1e6812909b9 0xca24bec3cd0b3d))))) (q (q (q (q (w 0x5aa4bfc2a7055e 0x49c0b4498180e6 0x24c01080409307 0x1fc0b54021812e) (w 0x261e417836a930b 0x262638982f10c6d 0x6342bf82570bb1 0xddc35886cd0d12)) (q (w 0x195c22a829d0692 0xa0c2fb498b8ca2 0x15f420c85d6931b 0x264620985d6931f) (w 0x186c3c984e70ca1 0x9842fc49938bfa 0x265e13082be932b 0x1df24cac5fd1329))) (q (q (w 0x1cc0b649998656 0x267616c82be9337 0x14824cfc0e708e9 0x39c0b449a189d2) (w 0x2696105894a9347 0x14924d3c40f0a49 0x138429049a98826 0xccc0b187309357)) (q (w 0x26b6328865309e2 0x11d24d7c06b02d9 0x13ec29049b1871e 0x26d61ab87309367) (w 0x26de27384e90f26 0x1e124abc4e712ae 0xbe416a49b99352 0x139c29049bb837a)))) (q (q (q (w 0x255e2708956937b 0x1c4a359c6b306ed 0x17f442949bf8232 0x270e09081689383) (w 0x17d430b89c10f21 0x271e4cf877a938b 0x1c4a4e4c57b0ac5 0x27243c549cb81ea)) (q (w 0x273e06a82be939b 0x26e24e8c33b0ef9 0x1e2423e84891242 0x16842fa49d386fe) (w 0x271a4ebc61713ab 0xcec32b49c7871e 0x17d429b89c893b3 0x264e2d6838f1326))) (q (q (w 0x1e024edc20b10fd 0x1cc24c9c7911326 0x271c3c549dd89e2 0x22c030800e938f) (w 0x108c14281430462 0x17ec4ae89690b8a 0x16842d1852f0a56 0x119430d846106fe)) (q (w 0x271c4ea87890e9e 0x1e044eb89930f0a 0x1e2c3c183a113a6 0x14bc0bb84228117) (w 0xdfc23285a38a56 0x126438989d50b8b 0x1e143c8808b0912 0x274c3c089d71326))))))) (q (q (q (q (q (q (w 0x22e3c587830742 0x5b24c9c4090801 0x1bd403989c781ce 0xc624e9c52f02ee) (w 0xe8423e49d78682 0x15402f89ac93bf 0xdfc2d6878307b6 0x1e4c23284670bfa)) (q (w 0x22c2d285f50c36 0x22e1a0873080ab 0x1c4a2d2c4090bad 0x26f43c249ad93a6) (w 0x1e2407c84811242 0xbc24049d386fe 0xb9c4e749e188fa 0x1c4c4e989cf8ef6))) (q (q (w 0x9842558791095a 0x12244f084610bf2 0x17bc4e249d393c2 0x16842fd49c58f16) (w 0x27164ea89c50b43 0x24da4f1c38f1399 0x235c30b89e58f12 0x279e244805513a6)) (q (w 0x1e4424c85c50e25 0x1e044ea84890c2e 0x279c3c2805513a6 0x275202ac783138a) (w 0x15602a87930c36 0x26b22e2c0e7057d 0x1524d6c4890932 0x27844ef40558b8e)))) (q (q (q (w 0x147c4c7898a938b 0x1e2c3c3874d0efe 0xf742d684e70826 0xe144e9c5bd0f26) (w 0x176a4efc78900aa 0x12c449b49e78826 0x27ae258852a93d3 0xe3c38980d708e9)) (q (w 0x14ac3c08489098a 0x1e24153862713d6 0x277c3c2878b13aa 0xe142de83f307e2) (w 0x234202ac0550f12 0xb3c16889d5805a 0x15602a85a093bf 0x27522d0c1350639))) (q (q (w 0x275616782d1032e 0x1e0a488c9110c8d 0x136a02ac5c700aa 0x117449b49ed826a) (w 0x274c1c2845913df 0x26424e9c0550f12 0x274c3c8857b0b5a 0x274e3c1878b0f0a)) (q (w 0x27c61f983f10a55 0x27ce21f84b1070a 0x27d621484710f01 0xfc4295848908e1) (w 0x27de3c0842907e6 0x27be1c2892313dd 0x27bc3c0838f13ed 0x1e2402a89d313e6))))) (q (q (q (q (w 0x12cc4c449f38f16 0x5dc38949898912 0x176431b882f05e2 0x262c0ba89dc93ef) (w 0x175c2ec83ab105e 0x1e0c4c4852d13ee 0x15ec3c3874d0efe 0x11c2296c3dd0f16)) (q (w 0x14fc2b1498b871e 0xddc35886cd0da6 0xe3c4c58497091a 0xfc43c9852d0f02) (w 0x1dfc1ee85bd07e6 0x16542ef87870e9a 0x274c02a84290b5a 0x1e2c4f987910af6))) (q (q (w 0xe3c24c84708a5b 0x14aa4eec5a30e26 0x1e241c2845908b6 0x15602a89d30a5a) (w 0x1542d6857b0b49 0x1563c589f30f22 0xb42296c1770de9 0x9ec2fb49d3816a)) (q (w 0x1ab41bb49f38c32 0x27e6157832a8d5b 0x147a02ac5c700a9 0x138428f49fb89ce) (w 0x27ec3c986150cbe 0x104c4e2848900aa 0x27fe30a865e93fb 0x27124fec9fd0f05)))) (q (q (q (w 0x27f43c28a018962 0x280e31e82d093fb 0x148a502c3870905 0x12242904a0789ce) (w 0x11da505c4e11413 0x6c44b8896301c2 0x1b34369853f0ad2 0x122c1e783770d62)) (q (w 0xe3c28f88310922 0x1d343bf8a0d8826 0xe141ee85950f0e 0x1e043bd878b0f12) (w 0x104c2914a0f89ce 0x1e0a509c4e11423 0x231432a4a0f941e 0x24dc28485fd142b))) (q (q (w 0x267c50bc4890a56 0x1e2c1c786490f12 0x19c3984a198812 0x286427084f107f2) (w 0x286e20484150dea 0x39c23b84d702d1 0x28763c5838f0802 0x13c442f81750e61)) (q (w 0x286450d86f509c2 0x1e241c28a1d082a 0x1e143bd878110bf 0x1544fe85df141e) (w 0x28343c24a0f8f06 0x27fc27085070f06 0x1dfc3bd8a0f0f26 0x16542ef87870e9a)))))) (q (q (q (q (q (w 0x1e043c4838507ba 0x28363c5805513fa 0x14fc4ba80170ad1 0x1ac436686d30d22) (w 0x1014248848b06ee 0x1e1c3a6877f0a3e 0x147a4bac413071e 0x7742c94a0f8826)) (q (w 0x16542ef897483bb 0x1e04159878b07ba 0x1e241c2878309ce 0x13724baca0d13fa) (w 0x3944b989630266 0x11c423a84330856 0x1dfc2048411142e 0xf743c487870e9a))) (q (q (w 0x25ce3c5838f0c92 0x9843be81ed0b41 0x14dc2fd895d0b56 0x25cc20083c712ee) (w 0xacc3c3874d0efe 0x168602a878b071e 0x1bd24b9c5fd0ca9 0x1054298897782ea)) (q (w 0x1cc37a4a178812 0x1224295841d1433 0x101420084d108e2 0x13842788731142e) (w 0xe143c5838f0b42 0x1e244ba8785141a 0x16863c189fd0f02 0x141c2448a0f0f09)))) (q (q (q (w 0x18544ff893709c2 0x1e241c285a10f26 0x25dc29a45a180aa 0xdda4bac409082a) (w 0x139c3c146b18d62 0x27142448977941e 0xb9c31b49fd8f0a 0x286e29b85f4941b)) (q (w 0x15ec42985630bfa 0x17ec1538626943b 0x27343c84a1f8bea 0x1e243248a1f0a6e) (w 0xddc44d8692939b 0x159430482f30366 0x1dfc50688530c6e 0x1e442bd87870e9a))) (q (q (w 0x1e243248a1f0a6e 0x1e2c4e6838b0726 0x271424484b30e26 0x1e241c283dd13fa) (w 0xe3c2b1489b8b42 0x1e2c3c889cd8af6 0x16843248a1f0a6e 0x226e44d87810f12)) (q (w 0x14924feca1d0f15 0x2714506c4130912 0xbc41b34a218f0a 0x271424486309447) (w 0x288444e865f0bfa 0x1e442bd878900aa 0x226c3c9878b0b42 0x235c1c789fc9443))))) (q (q (q (q (w 0x27f63c087910f16 0x20f2512ca1d0f21 0x289e2958409083a 0xe3c3c88a250912) (w 0x1e044fe8785113a 0x1e2c44d87931442 0x16862d08789070a 0x16ea44dc413140d)) (q (w 0x1cc20149fd843e 0x4a44da877c9443 0x1cc20249b5826a 0x243c1bb4a258dea) (w 0x27fc4fd8792921f 0x24dc209848908be 0x27ee30b80550f12 0x1e12514c4bf0c85))) (q (q (w 0x248c49b49fb93f6 0x185c1bf878913f6 0x13724fdc7830b42 0x235c4de4a2b8256) (w 0x1e4c23089fb138a 0x1e2a516c5a10c36 0x10242924a2f90a6 0x28b651687829463)) (q (w 0x1c4c2bd84990c61 0x20f43c545a38b46 0xbc446283669467 0x108c51ac1770e26) (w 0x14bc295837f12d2 0x27142d18780946f 0x1e441bf8a2d0f0a 0x11842fe878b13f6)))) (q (q (q (w 0x175a2d1c5a108ca 0x25dc3c24a2d8b6e 0x197c3c984890952 0x1542d185a108be) (w 0x1e2c1c78a1c8b43 0x1e442d087810912 0x27343c045a193f6 0x14dc3c889778f16)) (q (w 0x168c4fd89c50bea 0x12a44e245a18b42 0x27ee2098a2c8b47 0x272e47882f11395) (w 0x1e4a50ec5030cbd 0x28e627084e70cbe 0x148a51dc9e30f15 0x4ac26d4a3d89c2))) (q (q (w 0x14c422f8532947f 0x290e44e865e9483 0x20c2522c38f0801 0xcec18b4a47871e) (w 0x16862e385a09493 0x1e2c21f89e30f01 0x136a4f1c5a10a6e 0x29363c18a4b8242)) (q (w 0x29341988a3f0ef9 0x136a526c7830e62 0x10a45264a4f8252 0x278c1c2850909c2) (w 0x16842f985a90f12 0xb9c168877a949b 0x12cc389863705b2 0x25dc513848908f6)))))))) (q (q (q (q (q (q (q (w 0x15ec2d085f30a6e 0x1e244f183850f16 0x262c3c04977949a 0x1e4449b89e90912) (w 0x10a43c485ed12ee 0x14aa4bbc78b0b42 0x168422c845b1326 0x14ac24489f493c7)) (q (w 0x278c1c283eb07d2 0x1e041c785a10f12 0xfa602a85ab078e 0x1e2a4f1c489145d) (w 0x1e421f4c97707d2 0x116422d89ef13ba 0x1684214878906fe 0x66c10649dd8f16))) (q (q (w 0x722106c627127a 0x72616882d703b6 0x1543a7885f0419 0x17dc3c489dd0c92) (w 0x1074512420d92ee 0x12244cf485f8812 0x1dec106885f0a56 0x2d405c80bb0392)) (q (w 0xe1422380050012 0x16843c4874f13ba 0x1e2c3c0838f0f06 0x26b431b420d87d2) (w 0x2d40e4877b11e2 0x1e44223857b000a 0x290c4ff845d0be2 0x1e041068793113a)))) (q (q (q (w 0x168402a87890e9e 0x138452740558f16 0x1cc20e4c5090e62 0x10a4527420d949e) (w 0xe14284873109c2 0x1e0c02a8789087e 0x4a44c043e98b42 0x15ec4c48a268e9f)) (q (w 0x1e2c2f889e90f22 0x217e3c4843f070a 0x267e24283870809 0xdaa4d6c16d019e) (w 0x1cc4d649dd85c2 0x10744fac6f5135b 0x1e42512c52b0812 0x289424484b1145e))) (q (q (w 0xfa442f85f70bfa 0x1e2402a843f070a 0xa9202ac9770b42 0x62c2a140ad815a) (w 0xa360c4828c854b 0x188a0e3c185038d 0x156431243e98ab2 0x151e0c585468a87)) (q (w 0x842145c1890515 0x61c1074211830e 0x72e0c281ca841f 0x2212144c1890511) (w 0x156431346238ab2 0x170e2ab85c28c4b 0x164a2c8c5550b21 0x62444545938aaa))))) (q (q (q (q (w 0x217e2ac88fc8c4f 0x2382442c18711d5 0x119449e488b8316 0x7f60bf81fc91c3) (w 0xe52308c5510c21 0xdbc1ea439586da 0x7fe0bf81fe87ab 0x184a2c4c54d0b11)) (q (w 0x154430746138aa2 0x9d60c082748c1f 0x9c2139c18104e5 0x5f40d942718302) (w 0x10f61b8843c8367 0x10ea21cc3710871 0x5fc0fd443b86e2 0x6de0be81b683f7))) (q (q (w 0x14f20dac17d0369 0x60c29d453d8306 0x14fe0c1853e8a77 0x1a72475c0f11375) (w 0x14144b4469d8302 0x7be0bf81ee91fb 0x25c249ec36f12c5 0x2284451496386e2)) (q (w 0x19d633a80009147 0x233bc6770001 0x19c4000466f8cde 0x19c6340818c8003) (w 0x632340c6830319 0x1a1c0c646838d0a 0x636344818c8d0b 0xdda343c6ab06ed)))) (q (q (q (w 0x1bb436743778d5e 0x1aae37686b48d13 0x1a3233dc6ed0cf5 0x1bb434a468d8dda) (w 0x19be377866e8d2b 0x1a1a340c6ef0d01 0x1bac34146878dde 0x1ab637586ac8d07)) (q (w 0x2357c6e10da1 0x1b8434240018dc2 0xdde37083768d0b 0x1aea33fc6cd0cfd) (w 0x1b3436146b58d9a 0x19d636686748d77 0x1a4a358c6cd0d61 0x1a9c34d46938d4e))) (q (q (w 0x1a8e35386a28d37 0x3a33bc6a70ced 0x64c0074185830a 0x62e0c5800e8327) (w 0x3a0c3c187001d 0x64400741898312 0x1a9e3b5800e8323 0x3a361c771001d)) (q (w 0x1c0d0400f8eea 0x2e00581a0800f 0x14f2006c00d0341 0xdcc29d41a186e6) (w 0x14f61b9853e8a77 0x14ea0d0c54b0341 0x152c29e453b8a96 0x14fe2a985468a7b)))))) (q (q (q (q (q (w 0x23822a3c5531115 0x123435846cd8ab2 0xb4c3bd46cf892e 0x11dc0b3840685a7) (w 0x171c02a46d189be 0x1b861e68a4480ab 0x1e343c186eb8f02 0x14ac4e2878b0812)) (q (w 0xa942fa846108ca 0x290c3c946ed80aa 0x15ec2eb85ad0b5e 0x1bbe02a878d0f12) (w 0x1e0402a86e10f19 0x1e2c3c48385087e 0x116c22c852b0812 0x1e0c3c483850dda))) (q (q (w 0x1dae20486e08ddb 0x189a3b8c12b13ad 0xa942fa4775858e 0xd84319488b80aa) (w 0x25a62ec865311c3 0x25c600580070311 0x5cc389813512b5 0x1bbe20486ee92ef)) (q (w 0x10a437781c90a55 0x1bbe1e684de8393 0xce41b349bb826a 0x1df2512c2f113af) (w 0x9844e782831376 0x111c0e484b30e26 0x1e3415285f70176 0x1e0c376837f00aa)))) (q (q (q (w 0x1e4444584290f16 0x25dc3b585308393 0x1dae3b887310a12 0x13843b8c3cd09b1) (w 0x36c49d877a92ef 0x1405a80bb08e6 0x13143c084470e26 0x10a44f284890962)) (q (w 0x1bb41bf81c91116 0x111c05d85f68393 0x287c2838a269117 0x273e3c8837f0f12) (w 0x273a4f2c3ab10b1 0x154376878b054a 0x2916178836a939f 0x278a526c24906d1))) (q (q (w 0x7244e787910bfa 0x16042c18858939f 0x29461a5865493c7 0x17f427085090e62) (w 0x7244e786150f26 0x27143754a538dda 0x1e2c529852b0812 0x1bae02a878d0f06)) (q (w 0x6341e985b50b31 0x15841c686b112c6 0x10ac0e882dd0362 0x11cc15f82c308ea) (w 0x1df4141877b01b6 0x13143c087130ed6 0x98437584890962 0x1d343bf87870bf6))))) (q (q (q (q (w 0x1bb41ee878b054a 0x1e4c02a878d0f06 0xb760e489cf0c2a 0x1384284808b0ca9) (w 0xe3602e820e8117 0x189419583290336 0x24ea2b0c89d0d9a 0xd7a375c005016a)) (q (w 0x894107476b844a 0x2e44e7c3310656 0x1e242b04a538012 0x22e045877c8ac3) (w 0x1e2444e87930ac2 0x17c42fe805506fe 0xb743c58791144e 0x136a2b0c6ed0392))) (q (q (w 0x1e0c513c655109a 0x22c27087930852 0x20bc2ed408b8f26 0x295e189859c94ab) (w 0x102420e85af14a9 0x18543c9808b0a56 0x1543c686ed0ac2 0x72416e85f10bfa)) (q (w 0xb6416888f08117 0x294c223847b0c6a 0xb742f8837f0912 0x7242fe808b0f22) (w 0x26ea2b0c6ed00aa 0x15843be88f18852 0xb7402a878d0f06 0x36c375877a8ac3)))) (q (q (q (w 0x1e04223871308e6 0x12242b084b1098a 0xb7421485f10116 0x22e0e486ed06fe) (w 0xc620e4c6750d41 0x158619c82dd824e 0x1c4c375c0d708e5 0x632376c489098a)) (q (w 0x4a44d14a5384ae 0x254e22d895294ab 0x29662fb845d0bf5 0x1e4c52dc3cd12d9) (w 0x254c3c687830a6e 0x4dc0fd4a5d8a06 0x28744b6879294bf 0xf3429b85990b5a))) (q (q (w 0x185c51b879094c3 0x2984230861b146f 0xe1452e878d0f06 0x1e32530c0550f12) (w 0xe1c2004a6392da 0x29742308a3694cb 0xe1453085f50c36 0x19aa51bc0550f12)) (q (w 0x1ac4456869914be 0xe441c4821b07ce 0x167c26c84df008e 0x1e1c20184010b32) (w 0x297e1e6874d0efe 0x2986331822f0b85 0x4bc33a4a1d943a 0x137c3698391008a))))))) (q (q (q (q (q (q (w 0x297c0d084030802 0x177c1e6874d0efe 0x1e04225855b0f1a 0x1e0c52e852b0812) (w 0x28dc214843f08b2 0x1540458789070a 0x28de1a486788117 0x297641788c506d1)) (q (w 0x297e1c883890d51 0x1cc4533c4f112f5 0x286650c840294d3 0x176a50dc4291435) (w 0x5d437a882f082a 0x29b64ba873094d7 0x266a537c0b5088d 0x5d438986f501ae))) (q (q (w 0x5d42984a7182e6 0x2864539c509083a 0x299c3988509142e 0x154045878d079a) (w 0x1f42088962942f 0x74c34e4a1980f2 0x29de124836a94eb 0x232253cc6770d89)) (q (w 0x2326005800d000e 0x288253dc4290bf1 0x102420e86f5079a 0x141c3c6852b14fb) (w 0x29f653e878c94ff 0xd0c1a382ef11c5 0xdac00a806d01be 0x20bc0b5816906d2)))) (q (q (q (w 0x5dc39886f50252 0x133453e853102e6 0x1dfc3c3879114fe 0x141c02a837f0e9a) (w 0x285c3c987810116 0x35c4da816880db 0xfc429584c50e26 0x1b430a89ff0cc6)) (q (w 0x285c3c985070f02 0x17041c6406d8116 0x141c332832b0652 0xccc4178368871b) (w 0x2a06173863494ff 0x10741f88a7f0cc9 0x22c50b87930a0e 0x1cc20a840294ff))) (q (q (w 0x2a1647686649507 0x22c50b87930a0e 0xa0c1c64a8785e2 0xe344eb877c871b) (w 0x198c2fe8a810ef6 0x16b4535873111da 0xbc42988489150e 0x14ac25987130f22)) (q (w 0x1e4c045850714fe 0x15602a806d142e 0x1544ff83f113d5 0x285c3c9850700da) (w 0x4a44ad40558116 0x22e130894280db 0x21721c6c9130f19 0x1543c1494384c2))))) (q (q (q (q (w 0x285e221848680ab 0x285253fc4371279 0x1e3c2ff850509c2 0xe14281879300aa) (w 0x293a50ac7910f12 0x117c49b4a4f8862 0x28543c4838508ca 0x171c3b8878c950f)) (q (w 0x15bc23e4a898862 0x2a1c31f8a890f02 0x119422d845f09c2 0x1e3c3c483850f06) (w 0x19522b7ca1500aa 0x178c32a4a158682 0x289c13085e8950f 0x136c09a8a898efa))) (q (q (w 0x1543c785ff0862 0x1c4c24c86ea9517 0x1cc42978a8d82e6 0x15bc3c98a8b09e2) (w 0x1543c784310f22 0x5dc03687129517 0x10c426d406d8846 0x1cc4233815e951f)) (q (w 0x4844da81290cc6 0x24f424b84709523 0x5ac06f80e507fe 0x2a44549c4df02d2) (w 0x10c4225874d0f0e 0x1cc40948a929523 0x1e1c5458a91151a 0x1e241c2844b0e9a)))) (q (q (q (w 0x1e3c21887910ade 0x11743314a8b80aa 0xd9c2408333118a 0x4a41788169019e) (w 0x108c39881770e26 0x14ac3c4838511fa 0x2942548c56f0a5e 0x5a2528c5ff09e2)) (q (w 0xccc1b44a95819e 0x1e045488790952f 0xbc44df4a8b9516 0x20ba4dfc2d91396) (w 0x15bc2974a9182ea 0x21d613088749533 0x1baa54dc2f112c1 0x10c425e87130912))) (q (q (w 0x1e241c284a90f02 0x1bae54580550f1e 0x1b5a545c5fd0bc9 0x37c49e46d78d62) (w 0x2a7e2ff85e4953b 0xb42550c12902d5 0x16bc3294aa3952a 0x1bae3758782954b)) (q (w 0x216250ac4f11429 0x175a553c5b90b6e 0x12ec54c4aa98b5e 0x2a663c483850dd6) (w 0x12ec555c4230a55 0x1e02556c789070a 0x27bc3988a0100da 0x2a6455585c702ea)))))) (q (q (q (q (q (w 0xe1425d856f0a56 0x1b63c186eb0f12 0x15bc556817514d1 0x197a4f7ca990dd6) (w 0x29a630f8a6194c2 0x1bac2b789ef0f26 0x1b43c68789070a 0x10a4240406d8f06)) (q (w 0xb642fe86428adf 0xcec1b449ef8caa 0x4a427884da9533 0x2abe4a3806c955b) (w 0x1e323a7c74f0de9 0x29443c94ab192f6 0x1e24284889d0e62 0x1543c7878300da))) (q (q (w 0x20bc52287129567 0x24044514a4582e6 0x29143988a510f26 0x1b41bf841d07e2) (w 0x228e02a878f0f22 0x240639884f10419 0x4a454984ed09b5 0x294615783e889db)) (q (w 0x10c454684ed0e61 0x2acc451852a9527 0x228e3c18aaf0f22 0xcaa557c1751489) (w 0x121a559c12104c2 0x28545444ab58056 0x142439884e10bfe 0x12cc54d87129513)))) (q (q (q (w 0x2a2421887811537 0x171c53e4a898912 0x14c40368489145e 0x1e3c0368a890bfe) (w 0x1992517c79100aa 0x14c2528c65f14a2 0x2944036850707e2 0x1b4283805506fe)) (q (w 0x228c3c18a2f0f26 0x29f62e3878c945f 0x10ea464c7891191 0x10a43b8490f921e) (w 0x13844db86649513 0xe5600c8394936f 0x2ade20984031062 0x1df419982150635))) (q (q (w 0x180c4ab8663031a 0x13843a687870bfa 0x255c26885e492af 0x2adc1e684d50a76) (w 0x1a1c35886b70da6 0x176c2bd85870b0a 0x13943bf87870bae 0xd9a4abc41309c6)) (q (w 0x19942338333137e 0x13843c88a3914a2 0x26fc2d68956937f 0x124c46b87910bbe) (w 0x19dc35c48d78f22 0x2adc21b80450032 0x136426e88310806 0x143c1c246b98826))))) (q (q (q (q (w 0x1cc433289578a1a 0x26d63c48129136a 0xf3453e49bf89ba 0x253e22f894e9473) (w 0x29f6090812b1331 0x137a4a7c94f14a1 0x1adc1ca496b92d6 0x147434384030802)) (q (w 0x74c31946b78942 0x14ea55bc5870bba 0xa5c2f386330af6 0x1b4c55b818d0522) (w 0x19542dc85b70d62 0x283c250849b0ca2 0x194255bc4130bfe 0x17fc55b8ab98b5e))) (q (q (w 0x20bc43e4ab789ce 0x1294398871302e2 0x2aee291852509d2 0x1d3455b88d70f25) (w 0x104c55d87870efe 0x14942448a110f22 0x2d422448d78826 0x218a55bc48508fa)) (q (w 0xd240c64abb80e6 0x100c1ca8400957b 0x272e4e5836a872b 0x15ec3c58a390d6d) (w 0x1e1c28e84930bae 0x16b427184e50efe 0xc5c09b82728d6f 0xb8c0c682150636)))) (q (q (q (w 0x7341b3836905d6 0xd6c1ac877d1192 0x1adc33289b70666 0x13a439884e10e9a) (w 0x1ac446b84e70f26 0x1e4425083770d3e 0x138c272877f0f0e 0xa6430843779422)) (q (w 0xddc4d446b78c6e 0x186c21f85f486ef 0x1ade35b863091af 0x121251cc29d06cd) (w 0x18742fb4abf81ea 0xf8c1f084008c3b 0x12400a86769583 0x2322561c4050802))) (q (q (w 0x1b242804ac586b2 0x10a42fa46c98d5a 0x17940548438958f 0x1241ea4ac98bce) (w 0x27f21eac4050802 0x27f62eb85dd07ce 0xe1c2424acb8af6 0xf9c1f08598959b)) (q (w 0xdde1bb8782959f 0x11f2568c6790db1 0xcac4e84ad3872e 0x2b562ff8ab893a3) (w 0x2b5e1988355041d 0x2b6633185f10655 0x2756312862313a9 0x121256dc2af0c49))))))))) (q (q (q (q (q (q (q (q (w 0xa8c1454add873a 0x2b86198832d15bf 0x82c571c13f0659 0xe3c072847695cb) (w 0x137c29d826f127a 0x1ac436985e50bd2 0x4d426d84ef09d6 0x1dfc3c38a2f0746)) (q (w 0x1cc454685950e9a 0x10c43c985ff142a 0xddc3c287810f06 0x26ea50ac78f0f22) (w 0x1e343c18ae78862 0x1df43c78781142a 0x95c1778882942b 0x13641e486ce9107))) (q (q (w 0x1b4c50f842908e2 0x28ec1c785370a7a 0x1e242ca85c70f16 0x1e043c8877f0f0e) (w 0x285402a837b0bbe 0x2ba63c183770f0a 0xf342d78a5709b9 0x1e4c574878d071a)) (q (w 0x28ea1c6c7830efa 0x1e442ca853d0b8e 0x1ac436985df0f02 0x13bc3bf878709d6) (w 0xe8c3c18793071a 0xddc3c28a1500aa 0x16740f8818c94af 0x1e341e685af067a)))) (q (q (q (w 0x1e443a6888314ae 0x1e1c27586b10efa 0x1e4c1c684ef0efe 0x285402a83a30f06) (w 0x240219ec3770f0a 0xddc3c28791151a 0x19521c6c7810862 0xe3451749018c5a)) (q (w 0x1e4c1bb87850f06 0x13845134a158f1e 0x17a4130838d129a 0x1e1450a87830862) (w 0x17fc19e878106ee 0xcf63c887930f1e 0x5dc398882f117d 0x1934535438d82e6))) (q (q (w 0x18d44b383670e62 0xddc3c2879105e2 0x1e1424484c30e26 0x291452e4a1586ee) (w 0x253450a852b083e 0xcf402a87930f22 0x297250ac3770f0a 0x1a240d04a2f946a)) (q (w 0xd241e6867114c6 0x2a9c2e386570f1a 0x161c30586090f16 0xbc431b86350af6) (w 0x1e1c24484c30e26 0x1e4c3c8874d0efe 0x1e1402a83a30bbe 0x16bc3c64a3586ee))))) (q (q (q (q (w 0x20bc3c585db0b8e 0x20f6204841f107a 0x1e4c3c88a350a66 0x28d61bb878500aa) (w 0x28d2522c5c70f15 0x1e0c19e8a1509c2 0x1e4450a8519155e 0xcf402a837b06f2)) (q (w 0x15219ec3770f0a 0x9540c6483d907a 0xbbc12b8364942b 0x19543058609154e) (w 0x2abc5174a358cae 0x28b62068a2c945f 0x2ada52bc4891535 0x14ba52ec37b0766))) (q (q (w 0x1e1419e8a57145e 0x1e443c9878f06ee 0xdec1cb8ab694d7 0x2a6e52e8532951b) (w 0x195446285090dd6 0x29ac2708a57145e 0x1e4c3c8878f0bfe 0x1bae1bb8785067a)) (q (w 0x12bc3c8883d0a65 0x1e1419e86eb00aa 0x15ba19ec79306ee 0x28bc19e46eb819e) (w 0xcf61bb87850f22 0x294241ec4290bd1 0x14c403683f106fe 0x12bc54d48c5929a)))) (q (q (q (w 0x1cc43c18a4f0f02 0x2314270889d0a16 0xddc3c2833d0f12 0x180c50a48c58f1e) (w 0x7dc31a836b0d62 0x27dc17885870b0a 0x7de3a6877f0f0e 0x5cc0bb874f0e61)) (q (w 0x1e14036837f099a 0x17441b5474f86ee 0x12240fb82f11312 0x228c3a784b30e26) (w 0x1e1403683dd0f06 0x23143c8878f06ee 0x1e04549878283ef 0xddc3c2874d0f0e))) (q (q (w 0x1d3e46287910f1e 0x102420f8a8d1465 0x7dc3a784af0a56 0x7de3c883770f0a) (w 0x1d343c3843109d9 0x34c49e44ed8f22 0x13740b4842f086e 0x5dc389812909b6)) (q (w 0x17723a7c74d0f0e 0x262620a88a384b2 0x1e2c2bd874f0dea 0x1e0c2768781151a) (w 0x142c29383a30e62 0x23140fb84e1113a 0xddc3c2833d0f12 0x8320fbc7910f1e)))))) (q (q (q (q (q (w 0x171c519420d8a16 0x102420f897b0f1a 0x1cc427087910a66 0x1544a687830a16) (w 0xcf41bb878503ee 0x36434981b289db 0x11d436a82f305ce 0xe3c29e86370ace)) (q (w 0x171c3c58a3b0af6 0x7dc2ef87910b2a 0x130c3c087131562 0x13842768489095e) (w 0x25343c1850b0e62 0xddc3c281f700aa 0xa0c16740d9867a 0x47c05580cc85cf))) (q (q (w 0x23ec1b340ab823a 0x13b617882f38c6a 0x256c4c0852d0e25 0x2abc39887830252) (w 0xddc3c2879101b2 0x221c41789ca8a5b 0x14b43c0852b083e 0x1e140fb80550f22)) (q (w 0x13b4389469386ee 0x1e4434984890986 0x7dc1bb878500aa 0x1bac26d41f7867a) (w 0x138409484ed82d2 0x1e0c28587310a4e 0xddc3c280d903ee 0x3662968781067a)))) (q (q (q (w 0xd9a0fbc6790dd1 0x1a5c0fe433d85b2 0xe6424243778d06 0x1a4e36b85888a5b) (w 0xb5c16a82a10519 0xb6424486428daf 0xdaa375c3670a42 0x37c23b482f85b2)) (q (w 0x12ac1c248c5886a 0x3e456e44ab896a 0x131c25f838491f7 0x131e27b8522897f) (w 0xc6a4e5c4651259 0xaa446449f7824e 0x75e0eb8692945f 0xb40ed82c9038d))) (q (q (w 0x239a0e3c4850aee 0xbdc320469385b2 0x19d434848e78c42 0x113c3594a338366) (w 0x16fc1aa86649477 0x18841a88662949f 0xcb405b828a94af 0xef44964a6b8652)) (q (w 0x19dc35e4a9386f6 0x10141ea807900fa 0x7ea35ec38f118a 0x1e4a54dc6710d2a) (w 0x2abe3c187851136 0x190a558c28105ad 0x10a42414ae985ee 0x2bae15785428907))))) (q (q (q (q (w 0x2bb62df835b0cc9 0x2b1633181e71589 0x191c47382fb1191 0x16b42df85d70af2) (w 0x163417d864695df 0xa442af85e695e3 0xb6412a8367031a 0x1dec35885790c8e)) (q (w 0x2bbc4c785db0bae 0x1d343bf87870b5a 0x7f418d455f839a 0x1b6c1e784d50d2a) (w 0x175c1c5882d1062 0x954323857913fa 0x1e1c1b3836905b2 0x104c27184e50efe))) (q (q (w 0x26dc332877d0666 0x188446484130abe 0x1cc45768ac50bfa 0x138427284e309d2) (w 0x36432487850b2a 0x1e2c3c78783155e 0x157e3c28a110b8e 0x1b6e1bd837f00d9)) (q (w 0xe2423b80a11585 0x27f636986d50d62 0x6c15d83cf1465 0x159c20080a1039e) (w 0x27f429d838f08ee 0x175c32585e50bd2 0x13c439889750bba 0x1dfc3c384e109d6)))) (q (q (q (w 0x192e51684310e9a 0x1acc1c6848f0e25 0x1e1c20484110a66 0x59c202438d8efe) (w 0x27c00d8677071a 0xe3c23884770ace 0x136402685c70f16 0x15e4516864b09b6)) (q (w 0x1d343bf8789125a 0x157c36d80d90b2a 0x1e0c3c784310f26 0x164c0cb8542871b) (w 0xedc2e389e9091f 0xe343c0892d156e 0x157c36d80d90f12 0x1c4c06d877a871b))) (q (q (w 0x190c17f82f70c97 0x163c46449758c42 0x27f62de85bf00da 0x17a413082bb05a5) (w 0x68c06785fd0c76 0x22341e385aa8577 0x79c27088c909b2 0x25d44fe82bb0cbe)) (q (w 0xaee2bc85670862 0xb4e17d83010c95 0x16ac09583c709bd 0x293c11287310efa) (w 0x192e2df866515da 0x197426d8a7d0e61 0x232432584e10a16 0x17f42f4826105a6))))))) (q (q (q (q (q (q (w 0x10c44ba863f0c8e 0x15141c784770576 0x1e0c21885c70f16 0xe3406c855f0f1e) (w 0x107445186f48577 0x1b444e89eb0812 0xe343c48579076e 0x1e042af86db156e)) (q (w 0x2a12169c0d90576 0x1e24036889d0b7a 0x1d3c4c3454585b2 0x14cc270850b0e62) (w 0x15141d18a5d13d6 0x191c16c878f0f06 0xb4c06c82bb0f02 0x2aa215dc55f071a))) (q (q (w 0x15e43c682d38826 0x18fc2fe8ab8871b 0x1e0c273878d01b2 0xaec3c28793071a) (w 0xd641ad88c8871b 0x138427487310cca 0x10c41d386b88a8b 0x16b42a28771141e)) (q (w 0x163420988310bae 0x3643a6877f0ab6 0x15e41c68785079a 0x1e3c3c182bb0f1a) (w 0x7e421b86768abf 0x26dc359877d12d6 0x1dfc3c384e509c6 0x16642d6859f0e9a)))) (q (q (q (w 0x1a6409a81fa8c97 0x137421b804b0cea 0xe2c10d864b0ee2 0x158c2cf85990726) (w 0x1dfc2af878b0a72 0x1e341e6878f0e9a 0xe343c287830576 0xea40eb455f8af2)) (q (w 0x104c41885db0bae 0x18a43bf87870b5a 0x102453241d78ab6 0x15140ed85768c97) (w 0x191c0eb8831070e 0xd9a2a2c4e309ca 0xb642f386b9861e 0x1df431f86470bfa))) (q (q (w 0x16642cf85ad136e 0x1e3c2a2878b0a72 0xaec3c683cd0a7e 0x3641c687850f06) (w 0x75c4df45458abe 0x1e04546838507ba 0x1e243b88431085e 0xaec3c683cd0f1e)) (q (w 0x187c2a287850f06 0xe3406c855f0c7e 0xc54198877c83af 0x18fc2fe85e704c2) (w 0x13742cf812103da 0x15140eb878b0a72 0xf343c780d90abe 0x75e3c182bb0f1a))))) (q (q (q (q (w 0xc5627084f114d9 0xc543b885e10ca1 0xf343c78a630bae 0x1e342d781d70f06) (w 0x1e2449685790576 0x1e4c0eb86db01b2 0xe3c55b8780862b 0x25d4423438d870e)) (q (w 0x27ac52b87810efa 0x15162e083f11192 0x1e3c21889b509bd 0x1e0c15d878d079a) (w 0x192c55b455f862a 0x15142af878113d6 0xaec3c683cd01b2 0x227403686db0f06))) (q (q (w 0x162c0eb8789062a 0x26622a2c0d90b1a 0x9841b383330622 0x10c426f85e90242) (w 0x191c16c863f0bfa 0x1e0c1e685450f1e 0x157e06c82bb0f1a 0x22741c3899313d5)) (q (w 0x157c3c08a8d038e 0x1e341e6853f0f12 0x191c18a87830576 0xc5606c81d70a8a) (w 0x10042b185cf0b31 0xc543c58539071a 0x1e341e681d70db6 0x75e3c787830576)))) (q (q (q (w 0x75a15dc42f14fd 0x262a18ac785141a 0x12244dc438d8862 0x1e0421886ec8a8b) (w 0x75c06c83150962 0x17da0ebc7830f1e 0xedc23e43159406 0x1864574455f8b42)) (q (w 0xa0c10283288b43 0x192e19e82d08bc3 0x5a2376c22f0cc5 0xa0c195474f81aa) (w 0x186413f85f88efb 0xa9456387709063 0xd141b348a38f1a 0x25ae1c78a449193))) (q (q (w 0x144a3c2ca110f09 0x18544ff866106ae 0x198c1178a2e92eb 0x190c3c284e113fe) (w 0x1514557861503ce 0x14622a2c0d903ae 0x1e164f585331522 0x1462445c88b0be9)) (q (w 0x27ac299899382ea 0xde43c285dc9333 0x15426083bd0af2 0x75c2a280d90db6) (w 0x26d604f86748f0b 0x258c369847709b6 0x158c1e780170a7a 0xe3c20084050ace)))))) (q (q (q (q (q (w 0x16dc2d787850f02 0x1d343bf87870bae 0x15e43c983a30bbe 0x151402a858b0f16) (w 0x14aa3bfc0d903ae 0x105437a85331326 0x13041bc86db0efe 0x75c2a28055077a)) (q (w 0x274237ac78301b2 0x10a42f884db0242 0x36402a84c108fa 0x17f432a83330f06) (w 0x27d23bfc54503ae 0x1b6c3bf83b31332 0x130437a863f06f2 0x3642a281d700aa))) (q (q (w 0x59c26d46db8f26 0xf3c03e896308ee 0x1e044b58401080a 0x16dc2d7878d0db6) (w 0x1d343c387830ca2 0x18fc2fe87930746 0x151402a84c10dea 0xdaa1e7c0d903ae)) (q (w 0x17f43c986510ba6 0x1bd432382d90c7e 0x75c2a280550982 0x1e021e7c3cf01b2) (w 0xef44f5853514e2 0x15140eb80550982 0x107c4c346db81b2 0x1b6c32382d90a56)))) (q (q (q (w 0x1cc427080d90982 0x75c2a2805509e2 0xf3e1e787930f06 0xef4295820d0f05) (w 0x13041e786150c7e 0x3640eb854500aa 0x185431f855f0852 0x3640eb80550982)) (q (w 0x19c2106c3cf0a8a 0xd0c0e7853d0d12 0xdac2b38563068e 0x8343c0838f06ce) (w 0x15e42ef874d0f0e 0x162c3c5864305b2 0xef4295850b0e62 0x15426086150c7e))) (q (q (w 0xf3c2a280d903ae 0x162c3c188a30b2a 0x13041e786150c7e 0x3640eb854500aa) (w 0x18fc1de852b09c2 0x15426083cf0c2a 0x36606c81d70a8a 0x24da0ebc1e30b25)) (q (w 0x184a106c37b0c3e 0xd1e2f285eb052a 0xf3e0b8806502b9 0x18fa2a2ca690709) (w 0xb64322455f877a 0x16f452846db8bfa 0x33c0b646f5870a 0x1dfe1bd85128e9b))))) (q (q (q (q (w 0x1e1612a82570cf1 0x160e2c181a90ac9 0x1e1e35886e70c1d 0x1e1a3c5c1f70c1d) (w 0x12023c6c29d08aa 0x19423c9c44301ee 0x211a3c6c6570f1a 0xa8c14448a381ce)) (q (w 0x261e143833092d7 0x9c2495c3eb1255 0x1ac437349938d3e 0x26661d685628dcf) (w 0x11224dbc1f90b3d 0xc0432349b988b2 0xfc41c249bf8b1a 0x27d6175867893a3))) (q (q (w 0xdaa4fec37f0b85 0x175629286370baa 0x11c2501c43108e5 0x21fc1954a2f8862) (w 0x1bd644e86f49467 0x2272522c6210c85 0x294629985310982 0x150a531c22d0cc1)) (q (w 0x29a63208a6588c2 0x2a9a536c1ed0b35 0x18ca538c60b0c12 0x2d40c24a7d9152) (w 0x1a540ff4a7f805a 0xd5c3994a858ce2 0x2a4627384e90f56 0x8ea557c2070659)))) (q (q (q (w 0x12cc2424ac583da 0x2ba619c8368958f 0x61a576c2f10f51 0xd2c3d54aef80ba) (w 0x2bd625287a895e7 0x2bde2c28587154d 0x2be609681310ced 0x1952464c2eb1191)) (q (w 0x2bee1a283670532 0x2bf6125824d0ce1 0x2bfe09781330ce9 0x2c0628485050709) (w 0x9340c64b038a56 0x2c3a94b058496 0x1cca3a9c7a1001a 0x2bce284850715e6))) (q (q (w 0x1d4a583c2ef0cf1 0x11642fa4753800e 0x11642234b0988c2 0x2c36054869c9617) (w 0x1ada537c45914dd 0x1e843a946b78dce 0x1d4e143832a8dcf 0x25c0f483c30041)) (q (w 0x8ac11686648043 0x9fc30c85f68787 0x286e50d896c961f 0x2c4619680b70651) (w 0xb8445484b90e3d 0x2c560d1823c9627 0x24da4e5c9cb0c7d 0x1912247c92d091e)))))))) (q (q (q (q (q (q (q (w 0x984459492d8bfa 0xa2e153828a962f 0x2c6623e8a7f0909 0x6224dcc9b90909) (w 0xa9c1444b1b8166 0x194a58ec5fb0bea 0x85c4714b1f8b6a 0x2c8e1038ae09643)) (q (w 0xb52592c2591531 0x7d411c4b278386 0x2c4e589879c9653 0x144a595c8531001) (w 0x2cb6331866107e6 0x2cbe32385790bb1 0x19c2598c8d31025 0x9ac15e4b338d2a))) (q (q (w 0x2cde12889dc966b 0x2ce61b9854b11c5 0x2cee1e083b70909 0x190c0f382a90605) (w 0x2bae32e8aea967b 0x18ca566c4891599 0x94411d4b3f8bfe 0x2b5e56b832a9683)) (q (w 0x8e242bc49910ad 0x17043324b438346 0x24960d18924968b 0x179a5a3c5390fe1) (w 0x18544c64b498a72 0x16ac18f82889697 0x197c33083eb0546 0x12ac4454b4d8b7a)))) (q (q (q (w 0x17dc2fa80bb169a 0xc0a5a7cb090c2a 0xa2444589750966 0x67c0cc85571662) (w 0x2d343148b09169e 0x18542fb85f50176 0x16fc1aa86609663 0x189c150855512e2)) (q (w 0x2cc432181e70c7e 0x18542fb85f50176 0x1e74444871e9663 0x2d361c784049113) (w 0x3645a0c07f1681 0xa240f68209169f 0x2ec1e08593032e 0x5b25a8c5f70bea))) (q (q (w 0x2cdc38f4b5380fe 0x2d5e4c88b558f3a 0x3645acc25106d1 0x1bfa5aec33316b7) (w 0x2d741964b5f882a 0x2ec2c981970512 0x17d41e085c90bee 0x1ac4d4888896bb)) (q (w 0x2b940bd48898912 0x11e44448033031e 0x222c25884b908f6 0x65c14483211612) (w 0x11e62fb85f50176 0x5aa444c34b16b1 0x2c244454b6180d6 0xf5c0b2814096c7))))) (q (q (q (q (w 0x16b42d583eb07da 0x32c2e480d916ae 0x11e45b184b10972 0xc840f481dd0af2) (w 0x2ec0cb828916ba 0xe145a885930bee 0x15542fa8b090782 0xfb648680d887af)) (q (w 0x1fea23cc9a90f39 0x172423c83ed1352 0x190416c888b0962 0x12242fb826107ae) (w 0x3621ebc5c71612 0x53428c490d930a 0x3625a8c52b0a66 0x2d762e48b5796a6))) (q (q (w 0x171c49b8b3b019e 0x2d8e1eb863f0aaa 0x100a5b2c0cf16a5 0xe3c2034b678826) (w 0xdec5b1888a96d3 0x18fc2aa85c7126e 0x19d434c43d787ae 0x1c3614b6383f6)) (q (w 0x1d5a5b5c80f0016 0x2db63db800b000e 0x72e12385cb0395 0x11225b6c00d16d9) (w 0x11941f44b6f88b6 0x188a5b8c6650cc2 0xca2311c5f714b2 0x2e42fc4b738552)))) (q (q (q (w 0x2dde1aa8a6a96eb 0x170a5bcc45b088d 0x2dee331866107e6 0x1bb432f4b7d911a) (w 0x15dc2e3853e8cbf 0xa861508b728ddb 0x2dce0ef81db048d 0x2dfe27384e90e95)) (q (w 0x1c725c0c5470bed 0x245a5c1c7f3094a 0x1b540d04b858b96 0xf342004b878cf2) (w 0x2e2e1e684029713 0x72a5c6c443122d 0x70416b4b8f96e6 0x1cec27d87f49723))) (q (q (w 0x17fc4104b9396fe 0x14bc4a38518972b 0x2e6630a8660972f 0xca25cdc5390f45) (w 0x17f453d4b9d86a2 0xde41bd851894f7 0x23665c988d8973f 0x3ea5bacb750ea5)) (q (w 0xe125c9c48113c2 0x144a5d0c41d083e 0x11944ab83ef113a 0x190c1e081dc9747) (w 0x7743234ba58c82 0x2e942a1846106f6 0xa5c1f189e483bb 0x19442eb821d03a6)))))) (q (q (q (q (q (w 0x109a1f1c5d90ca6 0x1762212c42506f2 0x279612884278af6 0x2e8e3308ba30cc9) (w 0x2e9e31083510cc1 0xe825d4c3cd09b9 0x2eae2248ab7000a 0x18425d6c1f50b35)) (q (w 0x162c1c24baf8dd2 0x2ece29c85689763 0x2ed624984990e3d 0x2ed439584951001) (w 0x1f5c252871a976b 0xdec1bf8422976f 0x2ed45db87e29773 0x2ede1e68824976b))) (q (q (w 0x2eee23e83b71389 0xb5416780b30519 0x2efe204852a977b 0xdfc28185c30cd1) (w 0xe4079811c8cd3 0x2f0e12c85da9783 0x2f1623e83b70c8d 0x2ed25e3c27d0655)) (q (w 0x2c6a5e4c4890c8e 0x2f2e195832d040e 0x2f36270890b0bb5 0x47a5e7c9210a65) (w 0x11ec5374bd1818e 0x2bae2328aea94df 0x25c25b7c0b916dd 0x3e45c84971801a)))) (q (q (q (w 0x29761dd8a5c9723 0x2f1259cc1831671 0x233c50f4bc5896a 0x243e1b8890e943f) (w 0x1e1a106c3830419 0x5fc5b147878aa2 0x2e964698ba496c7 0x2bda553c54f154d)) (q (w 0x153c5384af78a9a 0x278e2a689e294e3 0x2160428003010d 0x21e07f80050201) (w 0x2c8a07fc28716e9 0x8a42e141018012 0x2db63db8b6c9647 0x189652c86250bed))) (q (q (w 0x1b5a55ac0271569 0x14e42b24b758382 0x2f5600f81b297a7 0x245a5ebc38f0acd) (w 0x144684bd98852 0xe3c40f428d851a 0x2f761d0848497b7 0x17ea5efc1c31749)) (q (w 0x15ec4154be18172 0x116c5554be3903e 0x6ca555c37b06fe 0x2b442c44be58d1e) (w 0x32e23380ca95a3 0x1902233c5730bed 0xa9c16842af855e 0x15ec4134be78c82))))) (q (q (q (q (w 0x15ec4114be99036 0x340074beb9032 0x2fb640980070016 0x12025f7c4290ddd) (w 0x6e41664bf188ba 0x2fce07a82d0859b 0x24525fac2830c45 0x10c42f249158242)) (q (w 0x2fe6284892097ef 0x204c40785ff102d 0x22642ff8b6a97f7 0x1c005800d001e) (w 0xb14194489997f6 0x340c54bfb848e 0x2ff62a980070016 0x6125ffc27712e1))) (q (q (w 0x10543834c01801a 0x301610b8a9a9807 0x1ea2352c6850d49 0x17c0a04c078bfe) (w 0x123a02fcb11065a 0x15ec319448f88ca 0x16bc2e487a49813 0x49409186769817)) (q (w 0x34e06986768247 0xcc45ff83530659 0xb9c01682d0981b 0x2ffc1684c0f8506) (w 0xc2a608c02d037a 0x1e143594c13820a 0x121c1da891a982b 0x105448c491b8902)))) (q (q (q (w 0x306624c8a02982f 0xfa260dc50b0281 0x27f65bd8b7113fa 0x9c16a4c1d855a) (w 0xeec3234c1f8052 0x9dc2a14c21877a 0x2c419845438506 0x30963408be49847)) (q (w 0x1952613c0f705a1 0x101253dc4db14f6 0x125c3184c298812 0xafa615caa715ee) (w 0xbec5fe4c2d84d6 0xd441954c2f85ee 0x27e64fc898c9863 0x1c42619c3030c85))) (q (q (w 0x1c391800b001a 0x8045884c358e46 0x340038186986f 0x30ee093873a9873) (w 0x1fb261ec6150c81 0xf343f34c3f8a72 0x30ee09a8c3a9883 0x1c6a621c3cd12dd)) (q (w 0x1d8a622c0e701aa 0x311e005800d000e 0x1eba624c1290e69 0x1e62625c71701ae) (w 0x3136622871501ae 0x313e0d680d50e49 0x311a628cb8b0f49 0x1c3534c478ff2))))))) (q (q (q (q (q (q (w 0x314e403800b001a 0x8f25b5c00d16d5 0x6b440e4c55835a 0x1fc2034c578f52) (w 0xb0262dc38f18b3 0x11c5904c5d81ce 0x1d3a62fc23d0472 0x17f40454c61824e)) (q (w 0x22e31988810aca 0x8e2631c3870065 0xb841b34c6583da 0x9a613482c298cf) (w 0x3be07780f3030d 0x31a62ac85550c7d 0x100c1c783cd1031 0x77c12f4c6b880a))) (q (q (w 0x23c0f0825e98db 0xa0c2fc425f8126 0x31c623084cc98df 0x31ce2a385a9041d) (w 0x1ac2493c19b124d 0xd1451b4c7589e6 0x126c25086b0946f 0x31e63c286e898ef)) (q (w 0x18cc24d829d0c22 0x31da63dc3670c6e 0x31de2eb85250b62 0x13dc27982990f0d) (w 0x16bc489865306ce 0x13dc27986b298fb 0xa6463c860e98ff 0x29fc105897e9903)))) (q (q (q (w 0x257443582e70c4a 0x21ae5fa898d0506 0x31d253fc4a1134d 0x9443c04c7589ee) (w 0x17fc3058b869907 0x32164528366970f 0x8e411d8017036d 0x2f1e09e8bc6836f)) (q (w 0x2c1a643c01b0369 0xda44388337066a 0x4f44494b0784a2 0x2f1e5e388929913) (w 0x1762645c13d0655 0x6da646c6330c9a 0x214a647c6710d1a 0x1a3429081b708ae))) (q (q (w 0xcdc35986710936 0xbac1b481f5160e 0x2a9a0dbc87105de 0x2f542b24b0785de) (w 0x1f525eac57b1392 0x1a340da4c91826a 0xf9c2dd4c938ce2 0x126c2508aa68b77)) (q (w 0x24064808520992b 0xd9c53f867918fe 0x4c43354c979192 0x326e26286429933) (w 0x1f5a64ec5af0b35 0x327e24484c51352 0x2e82650c5c90fbd 0x328e299852f0a0a))))) (q (q (q (q (w 0x2a92652ca7312f2 0xcec15285f70bfa 0x329e65085cb0b2a 0x10e2654cc910631) (w 0x17ac34286050d82 0x7c409681350bce 0x32ae19d8a490632 0x38c161801702d9)) (q (w 0x7e40f8812d1672 0x1f6452483191956 0xb6c135833b0eb2 0x329c3f0888f05be) (w 0x329e3d787991942 0x32ae18c82b702d1 0x32b62fd8a59088d 0xb0a657c4e10a55))) (q (q (w 0x31d40c64cb18346 0x16bc169898f0afe 0x32d60d182469967 0x32e61618cb780d6) (w 0x257a65dc4f10fa9 0x38c335495f9922 0x329c130895e9923 0xd0416e495f8f5e)) (q (w 0xd641ad875a85bb 0x1f944ff8c848683 0x196c5c04ca792be 0x257c3f28333194e) (w 0x329c32e8b80994f 0x1f72653c95f0fca 0x1f8c45285cb1812 0x1f9433185fd0c2a)))) (q (q (q (w 0x105c60a4cbd92be 0xd9c291849b066a 0x22942fe863511ee 0x1f0c5cc86610fc6) (w 0x32fe3cc87590fb2 0x1f5c65f86591701 0x13844ab850b0746 0x1ebc3ed8ca7197a)) (q (w 0xc6a653c95f0fca 0x260437d41f983f2 0x1f9430a8c84997b 0x1ebc39c833912be) (w 0xda24afcca71702 0xccc1b14c8584b2 0x329e18882be86c7 0x13a451f4cbf82d2))) (q (q (w 0x330e22886129983 0x19aa662c68d0ce1 0xc7406e80e3008e 0x331e09a884710c6) (w 0x332629c85cb0fb9 0x1f82497c22f125d 0x1ebc130826b12be 0x17f441e495f8f32)) (q (w 0xb7c6638670907b 0x1e643ac87d90f86 0x333612b86709997 0x1d643ec87c3198e) (w 0xcd43ea8ccb06d6 0x257c3cc8ca9066e 0x2e8429a495f8f5e 0x332e262861f198f)))))) (q (q (q (q (q (w 0xc72667c6151701 0x118c0b24cd18272 0x334e230866288c7 0x14bc29884bd1741) (w 0x333c49789fe99ab 0x333e30a8662925f 0x177266bc4e90a45 0x38c0b649499292)) (q (w 0x4c4335807b19b3 0xda46558afd025a 0xb6c1b34cdb86ce 0x1fc11d4cdb99b6) (w 0x337e1288a9899bb 0x1d643ec87c319b5 0xcec3c08cdb8f32 0x33864af87af0fca))) (q (q (w 0x338e17281a50579 0x19c464cc12d1931 0x324606e8c9099cb 0x2672673c1f5062d) (w 0x14244914ce9819e 0x1eba675c5310a66 0x336e4af878119b6 0x330e2f38cc30bd5)) (q (w 0x19e434486e90a76 0xb7c16d8ced8ce2 0x33c622b861099df 0x54126807704c5) (w 0xb04187823f0472 0xcdc0d6824d9102 0x1f643e1824c99e7 0x21e2126c3370eb2)))) (q (q (q (w 0x1f7c2cf804904a2 0x1f0c18782630b8e 0x33d63ac83370fb2 0x167c18e804d1369) (w 0xafc2e387df03ea 0x19c434481a119ea 0x9340d581a5031a 0x1f7419a83370bbe)) (q (w 0x336c3f188a519e6 0x1ebc3cc895f0f02 0x9363e187d90eb2 0x10e433a81f319a1) (w 0x179c2f586010146 0x326418e46bb8d76 0x1a2435d853b03ea 0x338c0d5818d0ce2))) (q (q (w 0x1f8413582bf166a 0x1f643e18cf3049a 0x257c3c087990eb2 0x1ebc66d8335066e) (w 0x1c6a126c8a50fc6 0x18fc12884bf13ba 0x222c29b85650af2 0x1854667850d0a1e)) (q (w 0x136a35dc1ad0fb6 0x17a430987d508ae 0xc4c00a86750146 0x8e411e86e903e6) (w 0xb7c1b0818d0cf2 0x1f841358b350586 0x1f643e181ad0d76 0xcdc19986490eb2))))) (q (q (q (w 0x18a419c8739066a 0x15045d687de83e7 0x16b4286888b0a6e 0x1f7430a8b99199e) (w 0xd845948cee8d77 0x26d61358337057a 0x1f52594c1390fa9 0xc745948675026e)) (q (w 0x1ba4661853b03ea 0x63433886790d12 0x9ac4da81ab034a 0x1f0c0f986bb0fc2) (w 0xccc32487590fb2 0xce439c8335066e 0x1ebc66d824d0c52 0x33844af87810f32))) (w 0x3e7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(16,70427603630808318149271692),(42,1094498417932353582),(47,914334090999971996),(54,1013422079767593006),(66,11678122127),(67,117659959230615),(69,73446708122085549928800294),(85,534854176828936409132123234440),(86,116560246309013),(101,1103480874954039442),(105,123615100178949695544115210),(108,1425454),(119,968367938397724810),(127,1099011912359174291),(128,8929066404873044705419),(145,15089733908563463725062),(161,12483526811),(162,7822338331537795268742),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(208,194621209362531),(217,10846928735012546469894),(218,10847144907794660253702),(219,1349340741981462390956924974522742712308195362),(227,574474002033400409435051335854),(228,11326598117525976858630),(229,55012618834602977764950150),(235,128108541313201),(238,623997044361362754161677336743),(243,136905573990569),(247,2170465435547780508135207559380998),(249,117660227911766),(251,13761721467540317995042),(252,481918149437112331),(253,10994520702001000833034),(254,10994736874783114616842),(255,10994736881380184383498),(262,1139547610359202005),(263,1053937981860438154),(264,1053944578930204810),(303,62870562861605474578579596),(305,16616688732438838669006218255830958086),(308,265742617134940179),(312,11289668611578937106450),(313,11289920813158069854226),(314,11289920815357093109778),(324,837769598330101906),(325,1103514961828012178),(326,599232499111751435999570624679),(336,102816753819818),(338,15705358563),(343,1121523863249158325),(349,284756435538809090376894529542),(358,6789226075725204103318),(361,68726658236513),(366,68723436568605),(371,1094477526137757862),(377,1139531660124684344),(387,136351858475160),(388,3758481425),(394,75264598406563314047271062),(414,1515580),(416,9335016375532414804054),(419,112434676557185976996888658),(433,12684034096),(443,2150183021712667094620374800023562),(454,517970588104065111),(458,12027736550504988753992),(481,139102986313901),(487,56825896802486888877424785),(490,12175328519692197920838),(491,9187577560622870315190),(497,20771540461079818354592964227447070754),(500,1117027414004367540),(502,783682963769843762),(530,15034097808),(531,66527702081584),(540,12470404365078758055954),(541,12470512451469814947858),(542,12470512453668838203410),(561,66498926925102680015872140),(563,1099011915244781735),(572,123157516845110),(577,972895730300797011),(583,5111783788315420777692592915284168),(597,1121521666105204940),(603,1026940026482163865),(607,1121521666105114777),(611,68725986951245),(630,972895723186774042),(639,2028478672963555933725056765018140),(650,138553499295900),(651,6510280721),(662,972895730502123655),(669,194620672491619),(670,194621209395299),(671,16242262243),(673,9298262511619103187123),(674,76473745623141674552754376),(675,1859759),(687,1121530462131069129),(688,3959832605),(695,118761685434451),(705,544992186337779753),(708,13282196222757367775272),(712,136355080093896),(713,128108541313192),(720,1121529912375042229),(721,8486515702034347999432),(722,14026637416),(733,2515288693821595332952751874785324),(737,130307833036972),(738,47832514355250),(746,66526963761208),(752,8966176069101918019757),(775,13724918087124272185396),(776,13724936101522781667380),(777,13724936103172250435636),(782,1139544311555596466),(785,9298276039463032791218),(786,9298276039463032750258),(787,837771247731761298),(805,100617260548156),(815,139104597278893),(820,76473561155699287719903404),(821,14351864145614343323654),(822,563016481592983602),(823,14499438098204019736582),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,3186967),(831,3318043),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(835,14499591248083033849922),(836,3187043),(837,1139547611231617208),(838,3186983),(841,824250001340702771),(842,3186987),(845,3350827),(846,282280554095039643588122443794),(849,3350835),(850,11695686131284848214050),(851,1035908187906162790),(852,2028448957264014187361744988487686),(853,3187015),(854,14647165200672710262850),(855,3285347),(856,14942313105852063088706),(857,15052993570294320398402),(858,3318091),(859,20605488388510002600252167781001789506),(860,32439351533611),(862,2332739578841431260239334627360802),(863,3187027),(865,1089951383434608754),(868,2515266406971510306941989988876316),(870,136355885326525),(871,122408203798455938494070850),(872,409875400350056518),(875,8929061901822569136274),(877,1121523865060548665),(880,481941791085092944),(883,819754099772031030),(885,1121530454144155708),(886,1089998668676251814),(887,58829979664410),(890,626472622208501129055070486728),(904,684627416971264024),(934,1237006),(935,3691200537),(937,1094478076094660755),(939,837749804301860922),(941,963869287847886934),(943,80273610948698),(945,1008886590141939808),(947,98410317701146),(949,1135011022027186332),(952,58830046847058),(954,837771247530205330),(956,1135006073687965820),(958,1094478076094898330),(959,1008927826257715356),(962,1842027226665984034),(963,297140974714950986839901093940),(965,2434178864865468816020628893401122),(966,20771621605574722358532351492748804162),(969,1094493471136735379),(1046,13429788191944845393964),(1047,1515568),(1048,1121529911972421813),(1049,1117015860943863878),(1050,6980165699),(1051,6980165667),(1052,1026940026280878284),(1053,136349106503729),(1054,134704335314994),(1055,26391433527313),(1056,1117019166458323040),(1057,9150621011629736509529),(1058,8486186887577254764633),(1059,6107389974),(1060,136351925075990),(1061,846779546229465235),(1062,102816283074587),(1063,458769),(1064,1008908577555570715),(1065,66528238952536),(1066,126456320278555),(1067,66528238821401),(1068,2028448957264014187371642338213922),(1069,69519986937908557633470598),(1070,100617260548153),(1071,1117027414004408500),(1072,66527366348848),(1073,6107389966),(1074,463901001410535466),(1075,2515288693821595256373964144181282),(1076,103366642720795),(1077,76171477315286115179520183),(1078,103366643761179),(1079,1094478076094898346),(1080,458799),(1081,85767947247672),(1082,101167351095319),(1083,8412683683694915035271),(1084,481917598943272974),(1085,544984488548442160),(1086,66526963695664),(1087,1094477525801844870),(1088,66524144877606),(1089,68727597391913),(1090,1053944579265749130),(1091,118211527385238),(1092,8388993053),(1093,1099011914909532372),(1094,139104596893867),(1095,8389091384),(1096,1139547611231568050),(1097,963850593868234838),(1098,8264992611671437213754),(1099,707150362641645626),(1100,76171477310752275358351477),(1101,8389402715),(1102,1139536065151606984),(1103,139103590367388),(1104,16980418780),(1105,50033618018359),(1106,1117010367546572857),(1107,9150593984536427307062),(1108,1117015865104793657),(1109,1121496924475826326),(1110,14315123807345938333762),(1111,16980418748),(1112,133606032556210),(1113,103366643826827),(1114,824241204979908742),(1115,1139547611231699122),(1116,1139547611231748312),(1117,1089997560506671187),(1118,138548934582331),(1119,8389001245),(1120,1035930179346415677),(1121,1089973374874959933),(1122,63227757641747),(1123,66527366266918),(1124,8389599285),(1125,8634085096041432768608),(1126,123155772080155),(1127,16309330130),(1128,1035923583082487942),(1129,16711983288),(1130,842274297670213779),(1131,1139544311555875029),(1132,138553498763357),(1133,481918149437284378),(1134,1035927975893524519),(1135,102816753819802),(1136,544999333566062641),(1137,2028404384168011861222355525255174),(1138,1117021357562339383),(1139,1139547610493149365),(1140,828762946816860199),(1141,100616656593031),(1142,1548344),(1143,136349642858551),(1144,116005658124347),(1145,563016481593065532),(1146,463924642386993199),(1147,8120623152),(1148,66527366414392),(1149,1040450275608289415),(1150,123709555384477),(1151,139102986403957),(1152,4612231007314788188217),(1153,517946946456313882),(1154,486447588594638895),(1155,139104060145781),(1156,517972787932512298),(1157,139102986403949),(1158,1425434),(1159,282280555275775397087943393298),(1160,9187451427388851503174),(1161,68726658138172),(1162,102816282927131),(1163,1035946125889290374),(1164,68726658039856),(1165,8412710711340798935190),(1166,972895728220422279),(1167,1103507267595632840),(1168,1026944424662982860),(1169,1121521666642092236),(1170,100615380688935),(1171,136351858401432),(1172,1090000867967975594),(1173,1026942225236975816),(1174,1121523865061097589),(1175,626472924476781945422278418588),(1176,136903694680169),(1177,136903694032953),(1178,833265998635532440),(1179,9187577553475574890696),(1180,1035929630799093894),(1181,8486326530506415587462),(1182,247615514018863101733507317766),(1183,9298280542513307254996),(1184,1049464071731683532),(1185,100615380738099),(1186,1094477526070509718),(1187,123709555318944),(1188,1121530459982528560),(1189,1094477526070542490),(1190,123709823721632),(1191,9335169527061367455961),(1192,963856087936098331),(1193,133605831188693),(1194,1121530462063894697),(1195,1139536064882999453),(1196,8154384215269987958920),(1197,5838684185),(1198,1094498968359362743),(1200,563016481593032760),(1201,2028466291749516060052333485178886),(1202,1121520016703504534),(1203,8389066781),(1204,563016481660305512),(1205,851282596369686674),(1206,68726658187338),(1207,50583642390587),(1208,1026919683100868776),(1209,134698563764284),(1210,626472924476854022259514900667),(1211,121503216263250),(1212,1026944424662892697),(1213,58830046847005),(1214,58830449500202),(1215,134702725243050),(1216,213009),(1217,3959660566),(1218,385050),(1219,1094477525197996179),(1220,851985),(1221,56630755123282),(1222,1099011914909311159),(1223,59380540907593),(1224,7248609377),(1225,14757656497436332810258),(1226,133604756594739),(1227,98410049232918),(1228,463924643125338182),(1229,180241),(1230,101708516966422),(1231,972895727078998030),(1232,53332421574685),(1233,5838921754),(1234,8966176068551893532811),(1235,6510280777),(1236,794712),(1237,14831853656),(1238,118761684860945),(1239,1171478),(1240,56630755123222),(1241,68725987016733),(1243,481939041164943371),(1244,8929192521607073153170),(1245,58829979664443),(1246,68725987041368),(1247,1121523315305160857),(1248,134698295418968),(1249,1269782),(1250,1035946675981140168),(1251,5838921742),(1252,66527366496326),(1253,76171514204269013838307544),(1254,66527366496343),(1255,8633918497494601515146),(1256,1067478470241165512),(1257,950360688727310483),(1258,623996742240588306150480822446),(1259,3959881757),(1260,68726725247035),(1261,8966176068551625236614),(1262,3691380761),(1263,8486331036855090659496),(1264,118761685926023),(1265,2454431560583041301546289728946210),(1266,66527702081583),(1267,7248551984),(1268,75264635318071910108684488),(1269,1121520017039089872),(1270,50583642456123),(1271,9187451394952519974969),(1272,130307229155533),(1273,1121529913046130869),(1274,123617129618052972596756514),(1275,32989308600349),(1276,73450582312183786861117594),(1277,68726456852557),(1278,76473708765685620539818156),(1279,1139547611231781084),(1280,9187514500331140169928),(1281,517963990832963606),(1282,972895731106103367),(1283,68725987041360),(1284,14563418204),(1285,14832836705),(1286,1777761),(1287,6510313560),(1288,794716),(1289,1810529),(1290,14905419600110645739554),(1291,1094492920239800467),(1292,247615514129579599923404619791),(1293,9003105551406370283594),(1294,76473561155699288189870284),(1295,9298276039463033012434),(1296,5369315345),(1297,8120664089),(1298,66524413141017),(1299,56523849670887885788373074),(1300,1121530461929537689),(1301,414381198463688733),(1302,8389460045),(1303,517963990832963654),(1304,14026547288),(1305,8965964399367460831366),(1306,309521583517151596751792603170),(1307,15089999657227509891106),(1308,7852195893),(1309,123314123368387317909225538),(1310,14831853648),(1311,414381199000559645),(1312,123709354016928),(1313,9335151509363786260680),(1314,1139547609419415733),(1315,56631359103050),(1316,68723436568618),(1317,85218325913682),(1318,1450044),(1319,1139539913106481325),(1320,9335174022963675136160),(1321,14905419600110645772322),(1322,50033617985565),(1323,1139547609687875765),(1324,133605831123122),(1325,68726658187355),(1326,133055337078985),(1327,2028456387322249135360833805762570),(1328,1139544861848600780),(1329,1139544858761240749),(1330,1135041812513890484),(1331,68726658129949),(1332,76171514204269013099806900),(1333,8929070911221921120426),(1334,94015492808802),(1335,14564352151),(1336,309521584144417456451582492706),(1337,123708816728209),(1338,2312442300053332916468614301057042),(1339,1450040),(1340,12507189738243388162054),(1341,73448811145479500027363354),(1342,74961665777173691131297888),(1343,8120967241),(1344,544999332492271641),(1345,606225),(1346,2150183023526277184971203076702218),(1347,4612203982967640916019),(1348,116005658132571),(1349,134697892724818),(1350,1089998117913944265),(1351,517964540790104090),(1352,57128644878783260614418486),(1353,76171514204266814009647305),(1354,1237018),(1355,1548336),(1356,8389091376),(1357,2028384577127457100133599765872650),(1358,2028466291749552949036881277018118),(1359,563016481593114706),(1360,6107144206),(1361,101167352135706),(1362,68727262240828),(1363,309517956149306867213540851746),(1364,68726658236496),(1365,1013428677710078096),(1366,68725584314397),(1367,846779546028163211),(1368,842273746773524627),(1369,103366642786331),(1370,118211594018951),(1371,1089989871509602502),(1372,68727262240860),(1373,6107389969),(1374,122106119917489475364913186),(1375,972895730301067417),(1376,6241755206),(1377,123615616849935886723506194),(1378,94011465785358),(1379,1013428126947156118),(1380,102158511920029105136517204),(1381,20605488368702659740253697723727413314),(1382,118207567044679),(1383,58830449516621),(1384,2434149150677748454006948261855266),(1385,1040450275608510665),(1386,563016481593188444),(1387,76473192009122789901680778),(1388,76473524199153047258488986),(1389,1135043461982617789),(1390,1040450275608019079),(1391,1089975025887764626),(1392,8929066404872709161106),(1393,846779545692643467),(1394,1058449279075721355),(1395,517972787127312443),(1396,3959816221),(1397,134706416558269),(1398,1116992766971658265),(1399,94018647244934),(1400,1121523315305275561),(1401,8302030241399103266870),(1402,9150404769024406110233),(1403,309521583849251543470790049826),(1404,15089733922307694616582),(1405,8389361717),(1406,14315123789751940145186),(1407,14942272563556993163270),(1408,1026944424931295389),(1409,8412728726288929980573),(1410,14905419600110645796898),(1411,2535600814892293826818421094252578),(1412,133605831155925),(1413,119311374639250),(1414,282280555164959807612756787240),(1415,1121529913046163637),(1416,103366643761299),(1417,8265118744350733107257),(1418,91812442529806),(1419,103366643507251),(1420,972895730300936330),(1421,98416425255046),(1422,8966135548799832473746),(1423,563013732276863021),(1424,16616688737389691836617105506075492358),(1425,130307833036971),(1426,8389091345),(1427,1040432681274695830),(1429,9150593930655056003160),(1430,9335151502765642449052),(1431,1121515066819969072),(1432,9335174031210683580598),(1433,11031603344631304355874),(1434,517946396499173414),(1435,3691372569),(1436,29922832695026112912244742),(1437,128107534688406),(1438,9187577545776375971992),(1439,563016481593163832),(1440,385066),(1441,91812442529834),(1442,1139531665762648237),(1443,1089929940608770138),(1444,522480785875066930),(1445,9335174031210079281335),(1446,56630687957006),(1447,1425450),(1448,76170628643448889009602715),(1449,385046),(1450,1008906382290452527),(1451,1425430),(1452,491567),(1453,1425468),(1454,1925142),(1455,123154966773841),(1456,1171482),(1457,163425616307353245215308726278),(1458,1237039),(1459,6510166030),(1460,56630687907854),(1461,8929251051358054056050),(1462,837768498281513018),(1463,133055739748507),(1464,9335169527061367193780),(1465,833262149740863630),(1466,73146875099735434166681735),(1467,76473487157030168680571050),(1468,121510397894802),(1469,1139544861848338604),(1470,1139544861848338603),(1471,1134992874514653275),(1472,134156727500975),(1473,1116976276981891161),(1474,968389380350853254),(1475,2535600817310809674953263623241762),(1476,58829979648070),(1477,58829979648014),(1478,8966153565944704819334),(1479,55919534564749182701256838),(1480,968374537145409671),(1481,7969961829223346929810),(1482,8929278042715825545322),(1483,9298172441827256565916),(1484,1139547611231781052),(1485,8486321992267675230262),(1486,1139513522210095274),(1487,138553297805468),(1488,1026944424327389329),(1489,9335115476167445512380),(1490,1121530463070388391),(1491,1139547610761617589),(1492,58830046847002),(1493,73148498561854702704287944),(1495,15053101674829869383732),(1496,9187528014429429596364),(1497,517972787932479526),(1498,1117015867252736089),(1499,1135035757280059467),(1500,14295900304),(1501,1049465171511795922),(1502,8929061902373466046630),(1503,123709823844433),(1504,65289927187896921448718471),(1505,7248412689),(1506,1121514518809747640),(1507,529895163227562166648887623766),(1508,8560298174177856389209),(1509,6936818041062713122950),(1510,1139514066059526192),(1511,8412728725739174199456),(1512,65288783476248604570755208),(1513,517972787999858726),(1514,88860512317665723365572648),(1515,57181517570086),(1516,1035946121862627411),(1517,1135033558256771143),(1518,8486475169636828758150),(1519,9187577528183787217063),(1520,1094498966211616915),(1521,1135043460975263849),(1522,14462490573459618586630),(1523,9187523484988258820246),(1524,1117025763930816617),(1525,1117021365884239977),(1526,1116991675178483832),(1527,116005658124314),(1528,1103500670391722134),(1529,968375087236792473),(1530,76171477315281164759933111),(1531,522480785270988887),(1532,8412728729038313152669),(1533,465521978879489530049099808910),(1534,124806650757288),(1535,8412557571359201657000),(1536,68915413320611904489603206),(1537,133050571571281),(1538,2028392006581302911773276692037642),(1539,9150404784419448447030),(1540,66528238952504),(1541,819751347838361654),(1542,68915671624569631903293594),(1543,1094477526137757831),(1544,68915671629080378624761991),(1545,1116994424494424089),(1546,247613398103517356856889974818),(1547,68726657777681),(1548,4464630029828476837910),(1549,9335065932719629418634),(1550,626472622319213121990771024044),(1551,101167351849095),(1552,136903225057464),(1553,842270998262898835),(1554,2028374673607142817089751238328326),(1555,968375087236792467),(1556,14026326030),(1557,20771641892936387919147812837428363298),(1558,517946396499173398),(1559,1121521114201645228),(1560,1139513522210095258),(1561,75264635254996223537774744),(1562,810742502202212376),(1563,846779546028318867),(1564,8412526040113959207050),(1565,10469466139),(1566,1139547611231748280),(1567,1035891143395270746),(1568,123152483745867),(1569,58830046847035),(1570,117657945169943),(1571,1008905284121591904),(1572,837755298705260571),(1573,963872585039691799),(1574,117659959230487),(1575,8486186851289478258711),(1576,8633895931661399801870),(1577,1035926881885814886),(1578,463901001410535438),(1579,9150620988537844391975),(1580,4966629423),(1581,56630687907887),(1582,47832514355238),(1583,136123914136696357036982884273683326713862),(1584,32439284244505),(1585,6124994650490130194503),(1586,94011465785382),(1587,4026982425),(1588,16711983320),(1589,8634112104443983560718),(1590,101716705263788),(1591,1099011913835569335),(1592,9150688561780017922200),(1593,124806113878154),(1594,122408351372412926619615298),(1595,1002768005775273026318007664706),(1596,1679897640080646178),(1597,2515318406800537426793540622884898),(1598,309521281802273094897074978876),(1599,123315045737123898500644930),(1600,297140974715023048830978760738),(1601,117659421818929),(1602,491537),(1603,10847144907794660253719),(1604,64684431138816591129526358),(1605,846779546229514387),(1606,4612231011160998477872),(1607,16949685320931284596141119062757670946),(1608,14351864157160289263626),(1609,2069053383298060412922936460328966),(1610,2535600814892773518725530872250402),(1611,2535600812172690321006524727885858),(1612,14351864159359312551942),(1613,1121530462734844057),(1614,68726658187306),(1615,1121515618589417558),(1616,117659489091670),(1617,8412728726285708402833),(1618,8412728695499181465745),(1619,2250768520160596942870),(1620,963817603284295730),(1621,270248417060904986),(1622,1094498968627724434),(1623,123709555343453),(1624,91812912316438),(1625,20771357907012776060223271383727439906),(1626,792729753094307879),(1627,792729753093464079),(1628,53199193189111658608508943),(1629,963839045975851037),(1630,117657408552986),(1631,274752016621166614),(1632,436899197137412125),(1633,112434676557185976996626482),(1634,10884029392041627942946),(1635,68917073743777711762178193),(1636,7895994656711577985110),(1637,5132066197918555916760076021604497),(1638,14315123789751940120610),(1639,1139547611231649980),(1641,1139531666568159420),(1642,8412728728484731625617),(1643,53332421509149),(1644,3691102215),(1646,3221610538),(1647,8389091375),(1650,2028404386283927211470834052063238),(1651,481918149437308975),(1652,101714959458354),(1653,9187505493131415257245),(1654,168799994745461830155495944966730982686754),(1656,13724936101522781741108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2483903,get4 s2483903 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2483903 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63429d86030bcd 0x254c2a2424d8da6 0xa2235dc37b06fe 0xeb42c442898176) (w 0x257e28586648b13 0x26d633c8455175d 0x1f92594cc4d057d 0xb425d6c7af111e)) (q (w 0x95465946238c46 0x172c3ee85c90fbe 0x1f643e18a991202 0xbac19d87d70eb2) (w 0x325a480c7e30f5e 0x1f0c19d8a990496 0x1e0417787590fb2 0x1f5c3d787e31202))) (q (q (w 0x31f2125c7e5175a 0x104c2d785d70afa 0x172c2e487dd0fbe 0x1ebc3f2833b0f86) (w 0x1f5c2ef824b0c52 0x1a1c36384a69203 0x1fc43187d4894f 0x1b1e3d789010f02)) (q (w 0x211a375c9730dd5 0xcec3754901819e 0x32cc30386528dd7 0x16bc3758a9904aa) (w 0x172c2e487dd0fbe 0x1f5c3ac87d90f86 0x1e02303c7e10676 0x1f943d7860719be)))) (q (q (q (w 0x772125c6c70496 0x17aa0eecba5054e 0xb6453b46078a72 0x1bae63d836a8d8f) (w 0x224a5d6cbb51351 0x33145ea4baf81da 0x14e412b8255066a 0x15ec375836b06ce)) (q (w 0xacc3ac87d90fba 0x1bae3d787e303e6 0x148a63dc41310f9 0xda41998413179a) (w 0x30f41e081d698fb 0xf044ab41d78d16 0x325e3458c3d199e 0x18842c983c10c85))) (q (q (w 0x105c51d48e791ce 0x122433c85250a42 0x179c2f2864704ce 0x15e42be857f0426) (w 0x2e942b2875b0bfa 0x1f0c5de81a30372 0x1f840f987590fb2 0x2dea51dc7af0fba)) (q (w 0xa8e0cd86210546 0x184230ec27b0c39 0x1846319863708aa 0x21f420b8419036d) (w 0x94454b41b784a2 0x32ce128882e974b 0x185435dc6bb1115 0x336e3108b7a99a3))))) (q (q (q (q (w 0x17243c0825118f9 0xbac63b8a1498fb 0x104c2bd836905de 0x1e042e587dd0dd6) (w 0x1f8c3ac87d90f86 0x1f643e181b6942b 0x1f8c0f982b30eb2 0x21f20dbca150f5e)) (q (w 0x172c375841306c2 0x1bae0db87e30f02 0x21e63d7807f10f1 0x5ac0b6801b1931) (w 0x21e457e807f047e 0xcd43ac87d90f86 0x6dc37587af03ea 0x1f5c63e87df0c92))) (q (q (w 0x28ec3108948836f 0x1ce464b87e11992 0xda41b5833905b2 0x104c3d787db152e) (w 0x6e46688bbc847f 0x1f6c1a0835905f6 0x188451d434183e6 0x1f8432183599992)) (q (w 0x12241b3892f05b2 0x1f7c291852509c2 0xd0419984130b96 0x92c63e81b70a8e) (w 0xd643f043418fae 0xd9c667866305b2 0x1aca1acc52309c2 0x19943c285ad131e)))) (q (q (q (w 0x13842298335159e 0x3324291852506b2 0x1d643ec87c30fc2 0x333a1acc7dd0f5e) (w 0x8fc1a083591426 0x31f43ef85cb0826 0x8fe12581b70fae 0x8fc1a0cb590f01)) (q (w 0x2d0c5de43598666 0x284c12886630c42 0xce416c8739192e 0xd64128836910e2) (w 0x6dc11f878103ea 0x1ebc3ed8c7d0fbe 0x6de12587d703e6 0x2c3211fc07f10c5))) (q (q (w 0xc6c18c81f1051e 0x32942de84228497 0x5cc3328531129a 0xbc439c871b0a16) (w 0xda41b583330672 0x109a1acc2510fb6 0x2412375c57b11c2 0x1f6c35d4879879a)) (q (w 0x6e45de46bb8c2a 0x984067864a91c3 0xcec0f98ca902d2 0x1f943d787d5026a) (w 0x2416491852e8c97 0x248a497c0cf05a9 0x16b44af4949883a 0x1764199873912bf)))))) (q (q (q (q (q (w 0x1f742bd836915d2 0x1f8a50ac7e30b96 0x16b443c435986b2 0xce439c850b0cca) (w 0xd643ef8b590666 0x192c0db8a150f02 0x16621acc7af0faa 0x2ba4199873912be)) (q (w 0x1f841e68cc906d2 0x151c2e486bb0fbe 0x8fc3c048798faa 0x1ebc1ac887912bf) (w 0xd663ea864b036e 0x254429c824b09bd 0x5dc3468ca517aa 0xbc4175871b0ce2))) (q (q (w 0x1d643ed87d906ce 0x95c0db81f30566 0xd6412c86fb04aa 0x23fa125c7af0faa) (w 0x1ce4319868d8a16 0x92c199833906c2 0x1f743ef857b079a 0x6dc11a85cb0b92)) (q (w 0xd643d787d50c96 0x1ebc3ea895f0fc6 0x100c65b8564836f 0x7b42cc85d30ba2) (w 0x1f841e68cc91212 0x172435d87dd0fbe 0x9243ea85470b96 0x1f541ac81b712be)))) (q (q (q (w 0x33520dbc64b0f5e 0x93c41f424b82ee 0x192e171836686b3 0xb8c39946bb8f56) (w 0x20fe218866c8f5f 0x1fca0e4c1c904e9 0x2b8a13ac82b09ce 0x4fc6064879840e)) (q (w 0x242655982be91ff 0x1dae195876b0661 0x5aa4a8c8d90a41 0x10c42f4495f80f2) (w 0x60405281c8942b 0x28ee2d78bc28393 0x1a941a64ae38836 0x1952352c291069b))) (q (q (w 0xb6c3384b0d89ce 0x17c42f983d697ab 0x269e24889a698ef 0x36263ec0cf1385) (w 0x29a43234ca980fe 0x32de249852094d3 0x132a668caeb0c85 0x190c320845f0782)) (q (w 0x33566268b528997 0x2bb64778aed0e29 0x30e2670c0d716a5 0xbfc3214c398016) (w 0x185444546218c42 0x33be23584da99c7 0x33ce006800b0281 0x311e1aa8351188d))))) (q (q (q (q (w 0x5a267ac2d90611 0x11ca677c52119de 0x33de290816909a6 0x2daa67cc4170d51) (w 0xb8c37b4b6b901e 0x94463d4cfb8e12 0x279e12889e698f7 0x2a8267ec185059d)) (q (w 0x23dc3d54cff80fe 0x340e3f486c89a03 0x1aca682c34306cd 0x502683c4f909ea) (w 0x1f32684c32d1622 0x342e1b887c50ee2 0x23ca58acb1505a9 0xb643234d0d8696))) (q (q (w 0x344609a8cee9a1f 0x5aa614c3871851 0x33c58a4d13824e 0x345616c8b1582da) (w 0x5ac189c3130475 0x18c268bc36900fe 0x2c5268cc5510a9a 0x27d41b34b1599ea)) (q (w 0xf3438249f59a0e 0x346e11f87e699eb 0x33fc39a4d1d8f66 0x39c3cd4d1f8f62) (w 0x4bc3544d218faa 0x148c0978cf89a47 0x33e6245849119de 0x139429183df09b9)))) (q (q (q (w 0x322609f8c889a4b 0x349e00180050281 0x34a60058bff1861 0x31fa695c1ed19b9) (w 0xd2c4154d2d946e 0x4d43ca4d2f8e92 0x34ce30f86429a63 0x33f258ac0711629)) (q (w 0x34541b54cfd8312 0x19f40754d1580fe 0x16fc1ad8b988cfb 0xbd413d8bf286b7) (w 0x34d611f87be84f7 0x2c5269bc25111ed 0xa643294b15849e 0x150e2a186429a73))) (q (q (w 0xc1269dc4131231 0xaec26d4d3d83be 0x6b45eb4d3f89ba 0x35061c7856897af) (w 0x1d226a1c34f0eb5 0xb8c5f647af8f5e 0x1ac04946e78dce 0x209427387ee8127)) (q (w 0x3516116808c97db 0x4de09b81390ce9 0x148209cc35512e1 0x10b43544cf999f2) (w 0x19045f38a649a8f 0x33c5ab4a658c8e 0x3526274897a97cf 0x137a241c4890905))))))) (q (q (q (q (q (q (w 0x30e21e9c13307a6 0x352439a4d4b8446 0x6b45e94d4d8f76 0x2a0e1e68a829a9f) (w 0x354640c8c091045 0x354e3dc8c090f7d 0x28426aac8630f81 0x1f9439c8d5789f6)) (q (w 0x35c67b4d5981ea 0x12943df4cf7892a 0x1cb4252882a9ab7 0x356e6ad87169abb) (w 0x1f926afc4fb0e91 0x20aa24ac72d092a 0x33fc3a54d5f9abe 0x1d603a86fc9ac3))) (q (q (w 0x1bf403a82530479 0x94e4b888b680eb 0x21aa35bc4570d6d 0x9c4a2486b8a82) (w 0x121c01889169ac7 0x2c2450f4d6585aa 0x35566aa87f49acf 0x35a63e081350fe9)) (q (w 0x35ae07b80f90315 0x1efc41582dd0e91 0x106424e86b285bb 0x1c6004d6d882e) (w 0x298c5bd4c018016 0x35be67f874894c7 0x120424383b5099d 0x217c5f883e89ae3)))) (q (q (q (w 0x105c20c86b697e3 0x15ec292852110a6 0x2d0e5a182ce8d6f 0x1cd46b9c1290f61) (w 0x234601888d09aeb 0xa364ef828d1779 0x2e524efc5af084d 0x211c39d4b958b5e)) (q (w 0x17fc4294bbd9306 0x212e059884a9aef 0x28724fcc27713f1 0xdf45494a1d8a06) (w 0x2b462a68ad09527 0x2a6a555c4591555 0x5fc6024a9b82fe 0x2e1e0c18b86980b))) (q (q (w 0x32922ddc54f0b75 0x1f146814ca582e2 0x98e0c082629a07 0x28720eec8d303b9) (w 0xeec549461b8c36 0x2a4e2a88b86943b 0xae55a802b1371 0x13324dcc5af0ff9)) (q (w 0x24a2266c5331482 0x25845f143db87b6 0x118c2974a418c6e 0xe3c3f644638a0a) (w 0x2e1e23a8a03156b 0x1fb26bcc4151699 0x222a6bdc7430256 0x6226bec5590706))))) (q (q (q (q (w 0x44c94d7f8502 0x18dc5208be89327 0x1f7424c87249483 0x360e2ff872c9b03) (w 0x1f926c2c6090d65 0x1efa6c3c8030926 0x2041234d898c6e 0x15fc2be88589b17)) (q (w 0x363e0278a9a9b1b 0xf8a470c19711c1 0x2b4c1c24d91954e 0x364e244856e95a7) (w 0x231a6cac953143d 0x15a26cbc3870346 0x10a41c385eb124a 0x309a2b4c481090a))) (q (q (w 0x14e42b449258502 0x36661428c268ad3 0x3574394857b167d 0x366e52084a51086) (w 0x3dc2fc84611ae1 0x36762218793050a 0x367e38882f110e1 0x1cb43928d770e51)) (q (w 0x90c4bf4d7785e2 0x2e045fa862505ce 0x18926d0c2830a8e 0xa0c4d282a513f2) (w 0xa0c42d894493f3 0x368e19d8a2290b7 0x366a5d6c51b1759 0x24ea6bbc51b1aee)))) (q (q (q (w 0x2c1a6d2c28101ee 0x2d646cd8969052e 0x1c3c38c87290bfe 0x126c2508d5d108a) (w 0x146c06c8d77094a 0x1c9c2d783e2960f 0x357441a88370e42 0x18b4252849b1086)) (q (w 0x146c6cd8d770c5e 0xf8c2e48b0687c7 0x367c4e189f887c7 0x367449d80cf01b2) (w 0x146c1f182831b42 0x23243c243e3975a 0x1c644fd86b31532 0x357442287210e1e))) (q (q (w 0x129424d84a11ab6 0x2ac21f1c3e31352 0x2162422c8d51272 0x3b442247d38fa6) (w 0x1f4e3bb87d2908b 0x22d242ccc7b01b1 0x305421348d581ea 0x1dbc3e7881b1273)) (q (w 0x18ac2ff8b9513f6 0x2c1e250849b0aa2 0x15ec5cac5af12d1 0x20825d6c7dd0fbe) (w 0x2b525cacbe9172a 0xdac6a8878518fe 0x152c1308bf305b2 0x17942f4818306e6)))))) (q (q (q (q (q (w 0x3d42408429172a 0x12244648b07175a 0x15a256ac4a10926 0x20a46c3882501ea) (w 0x146c2e48ad5103e 0xf8c4d488590912 0x62c5fa8cfc8ad3 0x146c09f895095ab)) (q (w 0x35642498ad513f2 0x211456a89f9027e 0xf8c2b48da110b6 0x1eb43aa8aa68ad3) (w 0x153c11087d30676 0xbac43e85d9082e 0x21c45ac862f05de 0x1f4e12884a10936))) (q (q (w 0x1b5a422c33706d1 0x3624a8c2d70176 0x1f4e2b489a90fa6 0x1acc16a8785105d) (w 0x231c4fd854b0346 0x15ec41a88370ac6 0x139c48949fb9192 0x1ee43f688190676)) (q (w 0xe1c250849b13f6 0x6dc07a8489090a 0x104c5c449fb8926 0x17244fd88250fea) (w 0x3d424283870fa6 0x26a42448493036e 0x34a21f1c3e30ad2 0xb9a2b4c32d06aa)))) (q (q (q (w 0x15c67981b916e6 0x21bc198835106aa 0x34a23e9c283040e 0xcb22b4c5690406) (w 0x2b1419849fb98ca 0x2c1e58d8330954f 0xcb41958281030d 0x2e5607a8bae96e7)) (q (w 0x2eb63dc88470fd9 0x21825d7c25110f9 0x165c5654c658826 0x137c26d851d0bae) (w 0x165e250849b0af6 0x12242498481036d 0x2c405c89a91a53 0x2c45ca87109aa3))) (q (q (w 0x35de4d782469ab3 0x28426cdc0cf0596 0x1f5439c8d9f89d2 0x28443c28d069b43) (w 0x1ce43ac87c30fb2 0x6e44638c529b4f 0x121416a83870346 0x122424984a11b4e)) (q (w 0xd9c16c82eb1352 0x81c1b482491b36 0xccc1ab835106aa 0x366e103832d0662) (w 0x19e41b48221084d 0xbac22b86b30f0a 0x20dc47c885305de 0x346668c857b106a))))) (q (q (q (q (w 0x3d46ad88471705 0x31e43084da7819e 0x18cc1b3836b053a 0x1b5c16a85df05b2) (w 0x231c4e481a30a96 0xc62308c57b106e 0x21f40508785066a 0x22b4359851d0cd6)) (q (w 0x4d400a8d2509b6 0x1ee43f68bad10c6 0x18443b487cb100a 0x34a42428429070e) (w 0x126c25081b71b4e 0x244d484890926 0x1b5e32486118086 0x1b5a5d6c1051ae1))) (q (q (w 0x1b5e42c83e31b36 0x148420b84191a31 0x2d1c3f74c798a4a 0x152c2cb85c9128a) (w 0xe1c46389c90346 0x368424084850852 0x31e42448493152a 0x1fb22cbc57b106a)) (q (w 0x4fc2cb87431b3e 0x192430881210c92 0x165e36b885907c6 0xb32308c0f71561) (w 0xd541b3800d05b2 0x2dcc5ca8c310666 0x224c38d87db0502 0xb644928cfc859b)))) (q (q (q (w 0xb345b9833306ce 0xb3663c8493094a 0x148412a841913e9 0x2fca36bc3690a4a) (w 0x124c42187dd05f2 0x30e43a181cd0dae 0x30c4199835706aa 0x1a9c1408b730662)) (q (w 0x1da43e58805100e 0x2542166c51b059a 0x1e4c69484851b2e 0x235438846d781ee) (w 0x12940db86d70e23 0x1b5e63c84890926 0x96419983cf0e05 0xdac1b38c530e86))) (q (q (w 0x1fb416c82f51982 0x2bc05d81b9184e 0x1e4c69489510852 0x124c42181b701ea) (w 0x1a9c3dc89a90912 0xf8c28d82cd0dae 0x304a057c59710b2 0x1c4467e818f0326)) (q (w 0x12946ac88b4859b 0xbd63538c790926 0x22b400a867b01d5 0x1ce46928aa102d2) (w 0x128424087d50fb2 0x122424984a50936 0xacc2bd883518f2 0xf3e65b87dc81d7)))))))) (q (q (q (q (q (q (q (w 0x13a41e78a090901 0x4f407587ed0e86 0x2e405880990242 0x3ae057859705ea) (w 0x3ac0578d5105e9 0xd5c5b940af8b2e 0xbd6035874c81d7 0x1d245728d3b1045)) (q (w 0x20ac5ac88bf0666 0x16cc0fb43cf84a2 0x208c29c859b1986 0xa0c0f6820b104e) (w 0xcac196829704c2 0x1dcc5ac833310e2 0x19242b481cd1022 0x1e4440e8813079e))) (q (q (w 0xb640f68b4283ef 0x2d641998871064e 0x9440fb800f0502 0x8fc3c841f78f22) (w 0x2bc0fb87f30f7e 0x15a46068d5e83ef 0x20450882470372 0xda412482590e12)) (q (w 0x2bc409832d0666 0x20aa193c1f7040e 0x367c3a480eb1136 0x3ae05783270fe6) (w 0x1064226828f1829 0xd9c2908d250632 0x2ba40958cd71982 0x3632193c33909d2)))) (q (q (q (w 0x28442ee84e509c6 0xda419b83350826 0x207440887d10ee6 0x2bc3f980eb0f7e) (w 0x269c54e8a46879f 0x2421f1ca1109c6 0x12141d088870772 0x26a424483e3036e)) (q (w 0x212443180cf002a 0x964384808100c6 0xc9c3a483cf0492 0x20443e887730fe6) (w 0x207407587bf03ee 0x34e41b340eb815e 0xf3e051890e864f 0x134449e801508ed))) (q (q (w 0x2d345238a110916 0x104c4d489a7071e 0x26440887730fe6 0x20743f180eb001e) (w 0x364c26d43e3815e 0x44c18544a58a42 0xb5c05e81b90556 0xa142218d990f26)) (q (w 0x1f449e40bd81ee 0xe8420288330746 0x114c3f98ab7070e 0x26a450884410912) (w 0x3dc05e89170826 0x3ac007809907c6 0x20443b9851b03ee 0x39467c40bd815e))))) (q (q (q (q (w 0x1f443b987e302d2 0x33c25240eb9022 0x13a4075811382d2 0x2bc09f87490fe6) (w 0x3ae05e80430242 0x39406f84e30d51 0x1fcc69288491a22 0x48440887d10ee6)) (q (w 0x1f8c3df89a70086 0x33c5f7891683ef 0x7dc3df8121108e 0x1fcc41180bd01d6) (w 0x34d43f941f7815e 0xf8c2e4879087c7 0x2bc07581f707c7 0xc64067894281d7))) (q (q (w 0x1f8a0fbc16906ce 0x13a408984a599de 0x48409e87490fe6 0x2f405780eb001e) (w 0x10c419a82728227 0x11c26f831b063a 0x1acc35086770092 0x218c07284e30d62)) (q (w 0x34944d38849094a 0x20443e887730fc6 0x1fcc3df80990242 0x2e405882b3122e) (w 0x44c05e80eb001e 0x11645ee40af815e 0x17aa05ec44906f6 0x181a075c1810306)))) (q (q (q (w 0x2f448b41138862 0x11661e68c58817b 0x2dca252c23f01b1 0x62456b44d1955e) (w 0x165e05d89d289d3 0x181e1da83b90235 0x1a7233dc9f915a9 0xb34449469d842a)) (q (w 0x2de05b8be08d4f 0x351a36bc53912f9 0x2fd46074435886a 0xae002802a8e23) (w 0x1e461bc85bd1485 0x17ea41ac61713d1 0x2b5a142c2850886 0x2440bc48438502))) (q (q (w 0x250e2588c6891ab 0x8f2164c2c90c8d 0x35ac50b49a784a2 0x1ec24e9c53f0316) (w 0x123c49b49f5964a 0x43c3458b9e891f 0xd2c48949f982e6 0x290e4b9863e942f)) (q (w 0x190c0f389350bed 0x66418188d2926b 0x262437b4a9d833e 0x2ac62d7859c955f) (w 0x1cd43dd8a170f81 0x1f7c50b87e495af 0xecc23e4b438e72 0x2dce1058186968f)))))) (q (q (q (q (q (w 0x1fd21ebc5f107ad 0xf625f0c8251752 0x244c3f743d987d6 0x304e5f084db17df) (w 0x30563d080d50e45 0x266a63cc0730e15 0x5d438b86f901aa 0x1fc62a4cb782e6)) (q (w 0x33be3d2881919af 0x33e63fe8c4112dd 0x15be067856f1825 0x28fa68cc33b17dd) (w 0x29ea694c9c50852 0x1d9e19d81350ece 0xb8c4474a7b89c2 0x310e62188249a6b))) (q (q (w 0x34e61bc837b0a21 0x27b26a3ca891389 0x14dc6ca4d518852 0x2b4e4678ad29ab3) (w 0x357e2708a7b1a31 0x283c55c862b1551 0x154c312462b8826 0x6a41604d6b833e)) (q (w 0xe2c1ea42e585ca 0x171c0c687ed0d6a 0xdd420885b90c16 0x220c51a86570caa) (w 0x1fa43e2859509c2 0x29ec3f9833b0eba 0x2ec431f43759abe 0xf56282850918d2)))) (q (q (q (w 0x182e32385cb038d 0x24da35ac08500c1 0xfd4010493798d2 0x15b42fa4d5f87de) (w 0x3543994d718c7e 0x35c66b8847c9b1b 0x34626c9c45b08ca 0x346653d84e10b8e)) (q (w 0x13845cf8973126d 0x25ce1ba8d190676 0x34660ba8b250df9 0x1bf416c825906c9) (w 0x34642998ba11842 0xdd44b985051602 0xdd653d833b0fd6 0xdd44b9ca130fcd))) (q (q (w 0x171c412437594f6 0x171c6214d198ee2 0x310e1ba87f509c2 0x13845cf8d290e95) (w 0x34a61ba8c430fea 0x36560ba841f0a65 0x5d455dcabb0e15 0x14cc5d08aba9b2f)) (q (w 0x205c69485051b2e 0x271255dc3750fea 0x138455d8d391aa2 0xdd662183750fea) (w 0x202a55dca111005 0x34a62148c438ee2 0x1d9c3f98da30e39 0xdd425884b309c2))))) (q (q (q (q (w 0x354629087e68ecf 0xdd424484e114f6 0x172406c47678ece 0x1cb445e8a2294f7) (w 0x12c42598bf91056 0x288e3b3881706ea 0x20941528a89143d 0xdd450588029513)) (q (w 0x1d121baca230ece 0x2ef23b3c771147e 0x10a42408a23819e 0x289439d47678ece) (w 0x28963b387f30e3a 0x1d9c37e8c3b1301 0x107c0bb85328ecf 0x138451287671b2f))) (q (q (w 0xc34285889f113a 0xe6443b476786ea 0x1f9c5c18520944b 0x1cf46208a2a9b33) (w 0x28443f34d9b8ffa 0x2c7405985fa9b3f 0x284467c4da18902 0x1d9c6cf876709c2)) (q (w 0x2404240476789c2 0x138409a84db0852 0x2d6e2e48b5a9203 0xdd4285873b0672) (w 0x1d9e3b389010fce 0x1d9a3bfc3790efd 0x3e429647679426 0x240651f873c8a5b)))) (q (q (q (w 0x24d251fc25106c9 0x29444fc85f7058e 0x162c1de8b3b054a 0x18fc634868b113a) (w 0x1ad40c84da38c2a 0xc0c47d85cb1abe 0x121235ac3f502f6 0x189c45b856d1446)) (q (w 0x8ac44686b505fa 0x144c59682a906ba 0x79c6b8844308b6 0x185431f868b07b2) (w 0xdd43b38da30286 0x1dfc30a8937061a 0x50e1ba87671b46 0x2eec2fb84430ee9))) (q (q (w 0x255c2c58b3b054a 0x31a4345830d0286 0xdd43b386150c7e 0x22745118b3a8287) (w 0x189e30a863f18d2 0x1854313877f126d 0x211c3f346278b8e 0x255c59d80cf1422)) (q (w 0x13840a186270a16 0x1d9c30a863f18d2 0x275c39e414386ea 0x368456982a48c4f) (w 0x1d9e257889c8d6b 0x227c3b38a091b35 0x13841ba8143061a 0x233e69488ce8eeb))))))) (q (q (q (q (q (q (w 0x288e3f584b71b31 0xc6244fc89f0ecd 0xce42148853132a 0x1cf448087fb0256) (w 0x1dd42e385211002 0xdd444f848909c2 0x227c6a88143061a 0x12241ba830d09c2)) (q (w 0x138467c49018286 0x171c47c87fa932b 0x12dc38f82f1132a 0x50c24487f91002) (w 0xdd4480850f0a16 0x288c0a184e11412 0x1384480850b0a1e 0xdaa25bc14306ea))) (q (q (w 0x282c3f3490195da 0x50c25b84b10eea 0x265646787ea8eeb 0xdd4270877512ae) (w 0x1dd60a184b7096a 0x10441c5857d0761 0xd9c3c281070d66 0x52406080c306d2)) (q (w 0x1c7c39e87fb0256 0x12243fb87c70ec2 0x148419984b90962 0x28243f340c18912) (w 0x2cb428983dd0182 0x1dd42e3861508be 0x12dc25884e106ea 0x14843fc40c18286)))) (q (q (q (w 0x12c425a80c112ae 0xdd40a18489096e 0x363438640c189c2 0xa0c4ea40c396a6) (w 0x2bb41b34107931a 0x2bcc69b8d2e8287 0x249c49243758286 0x349c02e8187041e)) (q (w 0x2d64199886f0656 0x15428c83750506 0x13840608ad70b96 0x1d121d8c515173e) (w 0x10a426d81290ee2 0xec41528a1f096b 0x25ec41243b189c2 0x12d44e244b78696))) (q (q (w 0x15be2b78168896b 0x4a43a589130e89 0x2a4c4b6456f8ade 0x23dc1e68ab904ae) (w 0x1d2c3a487450692 0x13842b78af3096e 0x15d431147758a2a 0xa0c07a82d7090a)) (q (w 0x1454259855b0eea 0x12cc28c8b9f096a 0x14540608ad70762 0x17f450d43b189c2) (w 0x12d61e68ab90ee2 0x15d63dd8a5b0f81 0x12dc3d782bf0e65 0x9842ba8c6f0ade))))) (q (q (q (q (w 0x246c2fc8537019e 0x116c23289530952 0x13841d8838306fe 0x2ab21d8c5150182) (w 0x2e7c29389c50852 0x1cd43e085c70a2a 0x24c0b544b78182 0xda44c082490df2)) (q (w 0xfd439a834b0252 0x3043e0851907de 0x15be22d85a28127 0x171c2b784b70125) (w 0x24e5cf85150762 0x12de4a2891d10b5 0x7b42d585f30661 0x48403f82510476))) (q (q (w 0xfac21484e109b6 0x14642e4805507e6 0x149c4e28515173e 0xec42e3856f0126) (w 0x15bc5cb8b9f0a2a 0xec45cf85150b8e 0x29bc693893a8a4f 0x27542d485f91296)) (q (w 0x12cc1ba8283020e 0x24c2e480550a4e 0xec42e3856f0a32 0x2fba049cb9f0a2a) (w 0x1fd439d834b09c2 0x2d6402a43758126 0x1cec1a583750b92 0x14545cf80930fea)))) (q (q (q (w 0xdd6094874e8127 0xec639587490f52 0x2092293c7710f75 0x305c37945a39a8e) (w 0x358412888bf0e8a 0x358444480c28bf3 0x2564115886e8187 0x504679805700ba)) (q (w 0x1e4c47d876b0082 0x30c57885a10506 0x15456b85f902ee 0x2e7c06084e10b96) (w 0x12c46c9851918d2 0x1fba020c5150126 0x1043fa873b142e 0xb240e5404189c2))) (q (q (w 0x8ac0ca82470b26 0x174242832906be 0x349c0a083a100ae 0x17342588ad70ed6) (w 0x12c449b85f10c32 0x13840208a010886 0x14540498b9f0182 0x31a46c988348083)) (q (w 0x1045cb40558962 0x24c2588b9f00aa 0x5043b540418a2a 0x2ab43e040558416) (w 0x30402a87b10e6a 0x18642f885ed0b56 0x24ac28c83f3126e 0x28042b784290886)))))) (q (q (q (q (q (w 0x12c463480410b8e 0x1065cf85150126 0x15613f820112e1 0xcaa049c8791465) (w 0x273a02ac32d00aa 0x10a450240c390fe 0xb2624d890e8397 0xd7e0e280f91289)) (q (w 0x1df402e813d030d 0x1384293451590de 0x149e3b887fc8a33 0x2b4a18aca6f0629) (w 0x15be282850917f2 0x1dc42148d5914b5 0x17e627087bb0f82 0x208c26d884d1469))) (q (q (w 0x1dc43e6876d1012 0x17cc58083a31a32 0x15bc21484e10aa6 0x94469546198aa6) (w 0x188e0ac814d065a 0x56c08f8aed06c9 0x2c6409f89fb0666 0x9442bb81c70346)) (q (w 0x188c29983bd077e 0xe5c30c85cb01b2 0x13846218bf91602 0x141430c8a1f0852) (w 0x26343668514838f 0x71e30c81c706be 0x1ff21b2c13d0315 0x14841dfc803096a)))) (q (q (q (w 0x28441df46198912 0x17e40e383bf89c2 0x182a0e3c0c10082 0x17b4580858b072e) (w 0x12c41ea8ad318d2 0x1ff21eac5050a12 0x47a2fcc80314b6 0xcaa305c3010076)) (q (w 0x61c19446239496 0x24c3bac87f027a 0x4fc43f409390f2 0x2e4a3e3c329065a) (w 0x22cc2f786450602 0x20c45fe884b041e 0x322c0c346458902 0x1f1c322820310fe))) (q (q (w 0x11f42b689e10a2a 0x1042e585370aea 0x17e22b6c1c70182 0x122429b85f98a42) (w 0xd9609f83648c8b 0x15b41ea84e10c89 0x292a2b6c041038e 0x1f1e195864589c2)) (q (w 0x1f1a426c9b91005 0x15d42b684290be6 0x17e22b6c0c10a6e 0x1fc55345f98912) (w 0x6fc16747c784a2 0x1f1a0dfc283185e 0x15d406c81e70bde 0x5542fc80c10a6e))))) (q (q (q (q (w 0x15b41a9834f17fa 0x1041ea85370aea 0x172c0e384e10182 0x3642d789e68adb) (w 0x15d63dd87c10f66 0x1dd22f7c35f0a29 0x17c449a45f9827e 0x26fc3e3cb930eeb)) (q (w 0xcb443f82031872 0xe042fc87530656 0x17e61ea8575161e 0x3cc32287750655) (w 0x17e44f08add0852 0x15d42f783d50aea 0x244c38540f387aa 0x1641ac825f0e0a))) (q (q (w 0x182c042405983da 0x2419880610f8e 0x2c3c061800b00b2 0x1661a9833301b2) (w 0x1640618af10015 0x15da02cc353161e 0xe740038b190b1a 0xd4c0ac80590006)) (q (w 0xe04079815502b6 0x15d458783f507de 0x2d5202cc4e107aa 0x122406c80618a42) (w 0xc544ae40858972 0x16404280c38506 0x15b44a985110aea 0x13840e383d50b96)))) (q (q (q (w 0x1661ec80410182 0x2162968d370f35 0x1e6c1718b17057d 0x244a079c7f30a2a) (w 0x2143af80f30666 0x121406785cb0f06 0x2c042b783970886 0x1fd43f584e117f2)) (q (w 0x1fca042c7f30fde 0x138404287e70c56 0x2163f787b10fea 0x367a079c33317dd) (w 0x138402c808507aa 0x294a02cc0410182 0x323457f8349068a 0xb8c1d184db146a))) (q (q (w 0x20643d28b010af6 0x342c3b688091046 0x1c443b888cf1512 0x146427080930022) (w 0xa944a98a1f0852 0x216060804100b2 0x19543b68a711045 0x1dc41d181cd0cae)) (q (w 0x2a246858b0112e2 0xd3c1a98625119e 0x287c21484e10666 0x33ba0adc2a512a6) (w 0x41c06c877104a2 0x14640ad84e1010a 0xa944a98a1f0852 0xefc02080c100b2))))))))) (q (q (q (q (q (q (q (q (w 0x1acc1728a36810b 0x182420680cf17de 0x1944554879b090a 0x1f1404987110732) (w 0x1fd42d7875d0fd2 0xe8c3f9857b0fde 0x3ce27080f282b7 0x1fc1288c550f35)) (q (w 0x3cc0ad8783020e 0x254c2708bf91602 0x1fb43fa87eb054a 0x3cc31587e681e7) (w 0x1fd43d887ef0fe6 0x10406084e1010a 0x138425a408580b2 0x188a079c7c10f76))) (q (q (w 0x21dc21489350be2 0xa94049839913c2 0xef4521415b98d2 0x56c199815919d6) (w 0x31a4580850909c2 0x984674415b8962 0x10a42fd8481178a 0x56c41287ab0ee2)) (q (w 0x31a458082a509c2 0x30407985cd0962 0x56e0208059010a 0x252c0e3c207030d) (w 0xa1428a85cd02aa 0x2c040ad82a50a5a 0x21407984b118d2 0x3ce02080590182)))) (q (q (q (w 0x56e4e285f1126d 0x168c214889b0a4d 0x3cc69c8619138a 0x2d42079c4e100b2) (w 0x18fc1998055077a 0x2ae42fe8bef12aa 0x138428484b11602 0x1fac3fa87ef12a6)) (q (w 0x3cc3d88059054a 0x97e02080850182 0x283c554857d0f19 0x104c2d787e90f8a) (w 0x97c28887e707ba 0x18a44a985df09c2 0x3cc3f687ef0fea 0x173402c82a5010a))) (q (q (w 0x28b4359405980b2 0x19342bd84270f0a 0x354c3dc829d0c12 0x1e5417185c7146a) (w 0x1efc3d687b50eaa 0x172402c40858f82 0xe8c270808481e7 0x162042c7b71602)) (q (w 0x69c599425f8b8e 0x8f41a4834503fe 0x1ee403f8a350476 0x1d5c021825104be) (w 0xe8c042852d0f26 0x1042708bf91602 0x1d543db80590b2a 0x1f043df87ad0f6a))))) (q (q (q (q (w 0x21607980c101b2 0x1ecc3dc825118c9 0x1efc02c80850b8e 0x21606080f301b2) (w 0x2aba12fca111001 0x24043d18ca50af6 0x269a172c2511a6e 0xb961728c5700fe)) (q (w 0x362045c2e30115 0x16407985c705ca 0x6b404542e58082 0x1e24409808b8af6) (w 0x171c17288070f42 0x19ea172c0f300b2 0x2c043c9852d06ca 0x21ac6b5810717f2))) (q (q (w 0x10428282e50506 0xb96079808500b2 0xc5622d845f1389 0xd6615f8c4f0579) (w 0x1e7438a8af50a41 0x18921accaed06b2 0xcac198834f0b52 0x10a42d48a1e86cb)) (q (w 0x4840aa84db0652 0x315a1cec4e106ca 0x46a1dfc2bd1a6e 0xefc16c8bc102ae) (w 0x276c61c80ef0072 0x17cc2d5820b040a 0x55e13f8261138a 0xfb462b85d50ff5)))) (q (q (q (w 0xefe24480d9057a 0x12241df8a0f1625 0x364130835902ae 0x28443ce415789c2) (w 0xd640ab839c86b3 0xfcc1f584e1062a 0x21402083150a22 0xb9402c85c71a72)) (q (w 0xe0c288415781e6 0x554437439d8702 0xc5408383650b52 0x1642e38d390082) (w 0x119463741078506 0x41c0ab436588b6 0x21407982e5073a 0x41e3638646810b))) (q (q (w 0x172406c825119ad 0x16406087b90f2a 0x2e4a0abc04107aa 0x1d4c19585a907ae) (w 0x5640a68173065a 0x245426d414d8962 0x11f421485f10476 0xecc128807f0c7e)) (q (w 0x13840a68ceb077a 0x3642588c691602 0x164042815701e6 0x2c5437c414d8082) (w 0x1d34443415782ea 0xb940ab8cea85cb 0x172406c807f1602 0x5340208c6900b2)))))) (q (q (q (q (q (w 0x55e06080850962 0x5544a589a5030d 0x1e4c29681570a2a 0x12c46348b01029a) (w 0x53604280590082 0x3040abca130f65 0x289c55d42e5829a 0x24dc0ad84290bfa)) (q (w 0x12e4030415b938a 0x364270815b0912 0x27142f6893680c3 0x1724030808482b7) (w 0x53469c85c705ca 0x79c619406180b2 0xe7622d84651062 0x1e4c07c8b730b55))) (q (q (w 0x252a0adc4b702b6 0x30c2d4886f02aa 0xfcc69c804102b6 0xd9428885c907d6) (w 0x2140a685c700c2 0x1d2030c2e500b2 0x1e0c3f681ad1b2a 0x2fe458080f30b8e)) (q (w 0x1e6c3f580590082 0x1844b9407580c2 0x26943af407580ea 0x2c043c9852d112e) (w 0x25cc3d887eb17f2 0x16406080750082 0x25dc3d8404180c2 0x140c35a84290f76)))) (q (q (q (w 0x1663db87670a0e 0x3642e3808b0f71 0x1863ca87bf0b92 0x29444fc83750e2d) (w 0x185431f8b3b077a 0x22743ca87b100c2 0x142c39a87b70ece 0x166060804100b2)) (q (w 0x148c290840b0591 0x55a030cba9014e 0x1e9202cc0c100b2 0x1d63cd873312f6) (w 0x33c042c5cb16ad 0x22743b38397090a 0x30e02084e1132a 0x246c2fd80cf132d))) (q (q (w 0x3ce27087710852 0x1c9c6cb884f0e09 0x3cc3a281290e9e 0x208a0a6c2a505c6) (w 0x26540a6874912f6 0x34140e4414d89c2 0x4940b682bf00fa 0xb8c38e80d50e9e)) (q (w 0x213c37e41258fe6 0x1fcc17181251b2e 0x3042ef814d0e76 0x22743b38d0b0a0e) (w 0x10427080c3132a 0x1ff203ac4e100ea 0x367c508873d12f6 0x35ba03ac4e100ea))))) (q (q (q (q (w 0x1fb2061c0d91a6e 0x36406187f30116 0x22e03a85c70b92 0x22c3cd8cff0e65) (w 0x1d603a85c901b2 0x22e5088d371001 0x10403a850b09c2 0x1e72061c5cb01b2)) (q (w 0x36406187a918f6 0x10403a850b0b96 0x1f9c07987fc8187 0xa9427088ef1422) (w 0x24c04580d881e7 0x143c27080f3144a 0xd5c45789570a16 0x30c020807500b2))) (q (q (w 0x1e9403087708117 0x1e6c3d4879f0f3a 0x177c27084690116 0x22bc4ab83a30a16) (w 0x10403a805906ae 0x97c69b835880c3 0x138403085c901b2 0x18602080750a16)) (q (w 0x75a03ac4b11b45 0x2a0c37f408b83be 0x1484049c7e70ffa 0x840f28c3c8187) (w 0x5ec04580c3012e 0xfd424484b912e2 0x24dc1aa838107de 0x235c5878b2d0a26)))) (q (q (q (w 0x13842e582a51702 0x1d43bf861500b2 0xe72010c04100c2 0x2844049408b88be) (w 0x31b40f280c3812e 0x3ce0bd858d187a 0x1732092ca11188d 0xfbc1fa812501e6)) (q (w 0x22c596851306aa 0x1d430a805909c2 0x86010804100c2 0xc5445b81391659) (w 0x18430a8059054a 0x94a045c77f0082 0x2cb41aa80f397fa 0xbfc0458d7108b6))) (q (q (w 0x12e4634868b03ce 0x185402c80750042 0xcba010c04100c2 0x2e6407d85a71a4e) (w 0x31dc52889f9167a 0x2eec1de8b3b0886 0x164258889d0c7e 0x2cc42a985c70c2a)) (q (w 0x1d602080610042 0x1dfc18a8ba51659 0x18542e480d900ea 0x10403080210b8e) (w 0x62409f815c8043 0x2cec512810d021e 0x8c445b8935050e 0x162c64b8b7b054a))))))) (q (q (q (q (q (q (w 0xd5c45784ab0c7e 0xa845fe40758c2a 0x1d459885bf0b4e 0x18542878c9712aa) (w 0x25d41ab88af12ae 0x84287850d0a16 0x86020805900c2 0x138439a897b0f75)) (q (w 0x1eca02cc0c10f62 0x16428580619422 0x16602080c109c2 0x1df4437852d15dd) (w 0x1564366889d0ece 0x121203ac285131a 0x22743b3839717ce 0x1d42a982a50a8e))) (q (q (w 0x22e02c80210082 0x1763be805d10dd 0x79417c817b0185 0x119c00582e703be) (w 0x17432e835106aa 0x1384234835f0d4e 0xfbc1c082830082 0x22c1b2851307ea)) (q (w 0x1a9a061c02100b2 0x26345c886cd00ba 0x11a406182a50b9a 0x30e01080590506) (w 0xa144e98571122d 0x246ce844301da 0x8404580c3000a 0x83c51289268117)))) (q (q (q (w 0x1745c88c0f070a 0xd5c28a886f115e 0xa0c1b2808b0a1e 0x22e010804100b2) (w 0x22c2e48d1f01b1 0x15ec6c440c38182 0x2894244871705e2 0x171c05787b90a5a)) (q (w 0x143c28589570f66 0x22c01080410186 0x30e06087bf0f6e 0x154c3b38be7096d) (w 0x10403a85c70b92 0x1d601080c30116 0x3e41668ba500b9 0x3646ce84cf096e))) (q (q (w 0x43e1aa85e081db 0x2fcc17c800710b5 0x172407680f504f6 0x1dfc2e385130702) (w 0x43c1b2828300ea 0x84061808b0082 0x21bc0f68b4e80eb 0x30c03a83570b92)) (q (w 0x1d602080210116 0x227431f8b651675 0x22e3db8615113e 0x1dfc2e38a09126d) (w 0x1854270808b0f66 0x1642e480d90182 0x2db2045c04100ea 0x255c25589550b42))))) (q (q (q (q (w 0x1edc30a850f06b6 0x8406080590116 0x2ff202cc04100ea 0x1741a88355037e) (w 0x110c5a5835f0316 0xb42045c61518de 0x43c617868b14de 0xa0c637808b054a)) (q (w 0x1d402c86151696 0x2eaa010c0410042 0x10601089c5062a 0x1665808bf91519) (w 0xb5c5c880f7030d 0xf3463587de80eb 0x306668852a8117 0x30e0b488471891))) (q (q (w 0x8ca015c0270055 0x128c35940ed8402 0x172c06c410f893a 0x309a09ccb59024b) (w 0x1394291414d84f2 0xd2c3a341558816 0x2cec2c941579052 0x5ee12c870682b7)) (q (w 0x8e20c3c0d10ced 0x744590418b83a2 0x8ec04f804b0036 0xa5c0b6816b047a) (w 0x19e451b8326837f 0xbec5b541d798fe 0x8ee0ec8ad08463 0x323a129c6651051)))) (q (q (q (w 0x6fc1b4418b8316 0x26c0b441bf86d6 0xc7204dc0d10212 0x2d643c7425f83ea) (w 0x9ee10e867884f3 0xdac1b381cf146d 0x17e02f89288543 0x612164c2811845)) (q (w 0xb5416881c10502 0xb3662d80d8830b 0x208a172c43109bd 0x295c3ad42e78a72) (w 0xbfc61c42f9836e 0xd5419642ff8602 0x142c0ba852e862b 0xd665dd863e864f))) (q (q (w 0x1c321adcbab0889 0x11da1afc73919c2 0x189c3d943658862 0x2ef406187b086eb) (w 0x227401e80aa872f 0xe7643d836a8157 0xb921dfc3551689 0x306c33243d5879a)) (q (w 0x1f7c547882087af 0x22c20143d99752 0x137c1e98d228117 0xe441c484ef09d6) (w 0xe261e686d10ee2 0xe462a8854b0bc9 0xfae0bf81830b3d 0x1b441c8836d0711)))))) (q (q (q (q (q (w 0xe261e683eb0862 0x11da1c8c07f02dd 0x5be26f816f07fe 0xfae0678b2701b1) (w 0xe454a833d0229 0xd4c1a781510eb6 0x54664481210666 0x131437d88a5109d)) (q (w 0x12244de87d7194a 0x1e464843ed8fb6 0x23241a4867107eb 0x1f0c3ac87d906ce) (w 0x1e6416c83010fc6 0x4840b58169039a 0x11141f6811c888b 0x1f5463e8c890072))) (q (q (w 0x334c2644445836e 0x45a1dac3b512ae 0x329404683b5029e 0x5ac0358033197a) (w 0xe40a881210fb6 0x76c0ef81b71912 0x11143f28c7d0602 0x131428b87d6876b)) (q (w 0x229431a445b8912 0x2d8222dc45b0fc6 0x122422d445f8242 0x198c2fe811d0df6) (w 0x31f41da811502a6 0x1f940a88c890072 0x274222dc1b7088a 0x117c22d808f0776)))) (q (q (q (w 0x3240a781530cca 0x1f941da8115023a 0x1f6c01c8c7d088a 0xed60db81511912) (w 0x31c0a78d450eb5 0x18f415683048777 0x170441c8096860b 0x31c0a7875b045a)) (q (w 0x2a5408a44458fb6 0x4842308305088a 0x11144d58662888b 0x12243eb8c89006a) (w 0xfb61f687e4888b 0xed40a887d5088a 0x11163ed8ca5036e 0x1ac06783bb022d))) (q (q (w 0x1114090816b02d2 0x6dc6448035076a 0x2a54417811c8777 0x111664480350242) (w 0x4540a9866507d9 0x1f54222882f18fa 0x6dc644803502a2 0x3b464141538776)) (q (w 0x924063814f0eb6 0xc1433083ec81db 0xd43ea8c7d022a 0xeec0a980ed1912) (w 0x4560db8151076a 0x3b408a8a95022d 0x54409083bb02a6 0x6dc6448035076a))))) (q (q (q (q (w 0x4561a98d4281db 0x3b20a7c7db1949 0x1d3408b415182e2 0x34dc3f1415380d6) (w 0x2041808781060b 0x1e64081818f023a 0x5c401d8153018a 0x474180830482a7)) (q (w 0x54c04180270f02 0x9e01d81710f32 0x1f0c3ac87d9037d 0x1f8c45285d482a7) (w 0x1f6c180c067097e 0x9c244814f0fae 0xc145188096860b 0xec0a787d702e2))) (q (q (w 0x1e02013c0270912 0x9c124825d02a6 0xc04047402780d6 0x5c43ed85250812) (w 0x9c01d814f0fae 0xc0603f81be812f 0xc1643886471149 0x77c0f18781012e)) (q (w 0x28c404a409784ba 0x53c3eb8171012e 0x57a04bc0270076 0x10241b38333147a) (w 0x47c16c81df012a 0xec0a787d702e2 0x25c244802702a2 0xe141d98032823f)))) (q (q (q (w 0x2340318067031e 0x5c408681df03b6 0x43606280c90076 0x2340f580671281) (w 0x78c182878082a3 0x40c016815104ba 0x5c43ed810d023a 0x25c24480270076)) (q (w 0xb608f80c50192 0x63c1c2802f0789 0x78c0318067023a 0xb404a808f03be) (w 0x122408f80c9018a 0x5c43ed8027012e 0x282c5e840278076 0x1945098160805b))) (q (q (w 0x9c08a87d70077 0x5c40a780ed03e6 0x5740318bc680cf 0x5c4076875b018e) (w 0x19c0f98027022a 0x19446f875a80c7 0x4540b880ed02ba 0x1d6c01681f3004e)) (q (w 0x1f5c0af815d00ca 0x3b40f98027022a 0x18c01a8171029e 0x31c01d875a805b) (w 0x9c08a87d7005a 0x5c40a780ed03e6 0xb615482ae804f 0x16bc3f283551731)))))))) (q (q (q (q (q (q (w 0x20bc321403b8b5a 0x1854283892300c7 0x1d6a033c7db199e 0x16bc01d87e5174e) (w 0x131438d403b8b5a 0x23e16c82e10c8e 0xca204bc4bf0605 0xec29b827f14da)) (q (w 0x65c58785410fbe 0x15ac01640c583e6 0xb60f98b0f018a 0x31619985cb0681) (w 0x10642d7834903ad 0x1f9424485250a42 0x23c61e86470fae 0x1f7c5ac836b05b2))) (q (q (w 0x1d643ec82510b8e 0x23e2c681cd0f86 0x3b64b68d8f0b35 0x23e3cc808f0249) (w 0x19e42ec86d90b11 0x2d641b5834505be 0x132a081c2511232 0x18543ed868b097e)) (q (w 0x43404b8062821b 0x333c5cc806707e6 0xec08187e50c2a 0x1e0412885c70fbe) (w 0x1e643ac87d903e6 0x314314855b0fb6 0xb4047875b0426 0x944092402d8b96)))) (q (q (q (w 0x1e6401687e311ee 0xee4388780805b 0x148a031c4bf0d15 0x9440a940679ada) (w 0x23e3c0807f0f02 0x365a04bc41b0a45 0x92c44e80c58986 0x436626816c8207)) (q (w 0xb0414880a10ce5 0x95c12a8367057a 0x1f6416c811586d6 0x7cc18687990eb2) (w 0x1d643ec8114823f 0x32bc3eb414f861a 0x2aa41698ab90812 0x191c2fe87e50af2))) (q (q (w 0x1f7c64f86430d16 0x2294170871b0b92 0x1e643f0811f029e 0x23a08fc1f3011e) (w 0xd84597414f8b92 0x16bc32185fd0ca6 0x229416c814f0fbe 0x1c6c4528c9f0fca)) (q (w 0x1f720a7c79905c2 0x20b417c8bb3137e 0x1e1433286df06aa 0x26442ee85ad043e) (w 0x149425383af074e 0x138427a84f90826 0x1f0c3ac87d903e6 0x327c32482db05c6))))) (q (q (q (q (w 0xb8438d811f029e 0x1f5c50888a50f32 0x2ac665411f8e72 0x5dc31086430c3e) (w 0x191c2bc89888157 0x2ac0a9c6fb02a3 0x327c16c87db023e 0x1e64170871b029e)) (q (w 0x9c0a9411f914a 0xb8438d8c9f023e 0x47e3cc82d9114a 0x95c1a682910579) (w 0x51c1b3836b043a 0x192418687590fb2 0x1d641fa816a829f 0x98419581210f86))) (q (q (w 0x95c33882bd0582 0xdac199821d0686 0x1ce43ac87d906ce 0x7cc3cc811f029e) (w 0xb040138c4c829f 0x259c12c87390df6 0x47c0a787e506d6 0x32ec5a1411f8f32)) (q (w 0x131405587e5029f 0x2d0a055c7390fb6 0x54e39c87e509f6 0x1f843ee85391985) (w 0x327c3ad868b137e 0x54c324835506a2 0x1ba401380ab0fae 0x9643c2871b0df6)))) (q (q (q (w 0xb8417182db056a 0xd9c1b482d9114a 0x1d643ec81f30666 0x5762ca811f0f32) (w 0x2dec3ee85fd1691 0x57e2ca8195137e 0x148a0c7ccc90fc1 0xad4270836b0ba6)) (q (w 0x1d6c2d6815f0cca 0x29ac0f682010b36 0x7cc08f808f0f32 0x336a0afc7e1193e) (w 0x63c0af42af8336 0x57e2ca82af011e 0x17d410680ff088d 0x57c0168615054a))) (q (q (w 0xb60f98595193e 0x1ac468384170a45 0x12841a1818d0cf2 0xd9c12b82550936) (w 0x1f8c45288f70baa 0x1e643e187590fb2 0x19e033852081ff 0x57e20c84a30a49)) (q (w 0xd0c33c80671a0e 0x27741b3825704aa 0x3fc016871b05c2 0x1e643e187590fb2) (w 0xa44594402d82ba 0xd9c12b8255069a 0x9c38d82e113ba 0x1d643ec802d0e72)))))) (q (q (q (q (q (w 0x19240f9830d0f32 0x106c5e68096805b 0x57401686fb04b2 0x19c0af81d6805b) (w 0x2774150825704aa 0x1bec013871b05c2 0x1f940a985af15c6 0x1f0c3ac87d9005a)) (q (w 0xb62ca811f0f32 0x29457f80450275 0x5b415f8169002e 0xd140c6867f189a) (w 0x1c6c170836712ce 0x1e643e187590fb2 0x95c08f81f3061a 0x53c39c406784aa))) (q (q (w 0x277204bc7e5004e 0x1e6404b871b00ce 0x305a033c7e50b2a 0x1f9403386fb04b2) (w 0x1c6c64f815080cf 0xdac16c88a505c2 0x2aa04bc79904b2 0x2294170871b004e)) (q (w 0x40a013c79905b2 0x24243a740a58fb6 0x1c6c0f98799189a 0x25c37d8027014a) (w 0x57401687d700ce 0x16b437540278b2a 0x9c650402d8bfa 0xf342ce4027811e)))) (q (q (q (w 0x5b4071812280cf 0xf543d2408f82d6 0x7c447140978f36 0x5ac18d8047002a) (w 0x124435940a582d2 0x103435940ab8916 0x280c3cd40ff8822 0x4ac19c831a823f)) (q (w 0x87414d88e28277 0x26c08481d50026 0x26e0b6810b06d6 0x1020a7c5ff0ca1) (w 0x2ba020c9eb0962 0x15c12341518b96 0x54e07882cb1636 0x11404dc09b06cd))) (q (q (w 0x57e4e1832c82bb 0x14e44d884891221 0x13c43a2418f871e 0x348423a41d5904a) (w 0xb8c3df41d7945e 0xa8643987b083e7 0xc72157c9c70f4d 0x94411c42b584d6)) (q (w 0xdcc2cc87cc8473 0x113421e42f986de 0x183a181c47508ee 0x33940b5430588ae) (w 0x38c16d82df066e 0xd060b6836b06d2 0x324418c83350ce1 0x32645ea43b582ce))))) (q (q (q (q (w 0x98c1da8169057e 0xb7c03c807d04c7 0xda41b58341066e 0x74c35c82bc8683) (w 0x23f421043b5839e 0xf160b9894c8777 0xcb21f6cd5b1351 0x5cc29843f38282)) (q (w 0x3c45ca43f58a16 0x12f426186f48837 0xdec1e085428843 0x9dc1418a690b26) (w 0x111646587fa8783 0x1f743fd8cf70e49 0x63c3fe44478fda 0x2fb222dc7ff0fae))) (q (q (w 0xc7c33284951552 0x17742d68249048e 0x13845e485790bae 0x116c2098a111352) (w 0x3642e485cb088e 0x307c16580cf16ca 0x35fc07c80f1058e 0x5d448244478506)) (q (w 0x57a22dcb0114e6 0x78c0038d4b0456 0x29a46bf88d3019e 0x117e13b82c70506) (w 0x6342f480a70ce9 0xd1432682ed008a 0xda41b5816902da 0x20843b687cd0e4e)))) (w 0x17642a785af0b72 0x8c3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(16,16309264599),(19,14362787926),(21,133055336538247),(22,1103512208954679357),(29,117659421818936),(32,9187514500331140153544),(42,73450656103665879947215002),(44,73148535509391543813988509),(46,1094478076094898315),(47,73148720008337135053914268),(48,123157785313338),(49,76473745663674070125183129),(51,59380809293866),(54,1013422079767593006),(58,64986515114354248252702858),(66,1892374),(67,117659959230615),(69,8634112172064217104398),(71,15089733920108671377422),(73,128657894015072),(75,8633895944856009097242),(77,247614606660330014823837515786),(82,17780452848009836217045239751548026898),(85,123314123386405015691821122),(86,116560246309013),(87,1117019163707097185),(91,133605830647955),(94,8929260077797285707910),(96,75264561508571018922795192),(97,102265051111446),(98,123708548259985),(101,1103480874954039442),(105,123615100178949695544115210),(108,1425454),(117,7718191139),(118,20771378199325900062912591993648807976),(119,968367938397724810),(121,76473745663674068514472104),(127,1837523629186359362),(128,8929066404873044705419),(129,1139536065151049873),(131,136904768684209),(134,117659959230478),(135,123314123386405014953541657),(137,4243233078744281964594),(138,34458075469071241793814562),(143,6715132805171774930966),(145,15089733908563463725062),(146,1892398),(155,122407096840672632358789126),(156,1892412),(157,50031738830877),(161,136351656902716),(162,7822338331537795268742),(166,968375087236817043),(167,563016481593196636),(168,1116993324646973537),(169,453140160302919072618091061399),(170,6510305357),(171,1135040157474242621),(173,1049465171444301974),(174,2028458857761423481437976642371599),(175,103366643761174),(183,409875400349663254),(189,133050571571249),(194,6899911046515867697290),(195,123615100178949695544049670),(196,98416089710726),(197,16949685328359529442341665865445228578),(198,14905419600110310195234),(199,75262421190802579173072918),(200,95117554827398),(201,99515601338502),(208,194621209362531),(217,10846928735012546469894),(218,10847144907794660253702),(219,14362820694),(223,3689646078708750237710),(227,842269349062525062),(228,282270278373146871828672757766),(229,972895727079022663),(234,9298212941231439978587),(235,7896026181907694411846),(238,76171514204267911373545639),(243,136905573990569),(247,2170465435547780508135207559380998),(249,1116994966062047287),(251,100609340956698),(252,481918149437112331),(253,10994520702001000833034),(254,10994736874783114616842),(255,10994736881380184383498),(262,1139547610359202005),(263,1053937981860438154),(264,1053944578930204810),(280,75264561328408890006929522),(284,3154460710),(285,297137347494716231541116469282),(287,6107389999),(293,1026944424863801489),(294,67128468243458542767206983551720685602),(297,8929287102146378956914),(303,481917599077490714),(305,16616688732438838410733783525577801734),(308,265742617134940179),(312,11289668611578937106450),(313,11289920813158069854226),(314,1135043453593067613),(316,133052584837180),(317,123616354679158742884614178),(322,1094498968694874259),(324,950361788171845811),(325,1103514961828012178),(326,599232499111769452597506064552),(336,102265051103288),(337,1139547610627350707),(338,15705358563),(343,1089971173032910862),(346,517946396431958042),(349,284756435538809090376894529542),(356,842273747041968275),(358,95664424542282),(361,68726658236513),(366,9298276008122253246514),(370,517963990765748250),(371,9150638968851158327395),(377,1139531660124684344),(378,1237135),(380,15704358979),(383,9187505471138766872729),(384,450396249842376738),(385,102158438020456770957393938),(386,13724918087124272259124),(387,136351858475160),(388,3758481425),(393,2250768515762013560846),(394,1139513521673158810),(403,1139534415279661201),(414,1515580),(416,3689646084756601176098),(419,112434676557185976996888658),(422,2515266397298923014271456770277404),(428,9187577553474769576146),(429,8929260078351202803912),(431,963856092365185052),(433,12684034096),(434,517963990765715478),(442,1008908581582143544),(443,2150183021712667094620374800023562),(452,563013182521303127),(454,517970588104065111),(456,3154329622),(458,12027736550504988753992),(459,12483526678),(462,66526426824752),(472,9150404801464227528795),(474,265742617873309737),(477,7969952821475813163165),(479,1139531665762640045),(480,623997043918447217419348238504),(481,139102986313901),(482,1013430875927584921),(487,282280555275775397087943393303),(489,58829979664395),(490,517972787127312410),(491,76473265967241366862971018),(492,8929278091642146611226),(493,8929287110393790283914),(497,136355213951096),(500,1117027414004367540),(501,1040432681273638935),(502,1116994972370608186),(505,6936818038314068230282),(506,1139534414742790297),(525,824242854582894678),(528,626472622208501129055070527641),(530,15034097808),(531,66527702081584),(538,19109680895795185690677187267669344262),(540,12470404365078758055954),(541,12470512451469814947858),(542,12470512453668838203410),(546,8634112177563386011744),(547,75263897254629435650531466),(556,58829979566127),(557,9187505493130878361745),(559,623997042332009209932635365514),(560,4908922525965883100340075886723078),(561,8301994203254759858316),(572,123157516845110),(577,968382781602865235),(583,623997044361362754164160659656),(594,11677687867),(595,2434136767347830231678982132613144),(597,1121521666105204940),(607,1121521666105114777),(611,68725986951245),(613,75264635291046463315312792),(614,74961702814824861019668632),(616,6936818045462168944774),(628,626468388938715869480406302854),(630,972895723186774042),(639,2028478672963555933725056765018140),(669,194620672491619),(670,194621209395299),(671,16242262243),(674,76473745623141674552754376),(675,1859759),(687,1121530462131069129),(688,3959832605),(692,76472970648196653763477643),(705,544992186337779753),(712,136355080093896),(713,128108541313192),(715,116010826260627),(722,14026637416),(733,307042076882487431396084695084),(737,130307833036972),(738,47832514355250),(746,66526963761208),(771,7416487435122425118868),(775,13724918087124272185396),(776,968376736504135827),(777,13724936103172250435636),(781,9335147004664445837516),(782,1139544311555612853),(786,9298276039463032750258),(805,8120664119),(815,139104597278893),(820,76473561155699287719903404),(821,14351864145614343323654),(822,563016481592983602),(823,14499438098204019736582),(824,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(830,118477903405421912725274630),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(835,14499591248083033849922),(836,3187043),(837,1139547611231617208),(838,1139534413400612981),(841,824250001340702771),(842,3186987),(845,3350827),(846,2312442299146564760276648040136722),(849,3350835),(850,2515266397298923009767857142906908),(852,2028448957264014187361744988487686),(853,3187015),(854,14647165200672710262850),(855,3285347),(856,14942313105852063088706),(857,15052993570294320398402),(859,307045703955139225257006268482),(861,1135007169977983036),(862,2332739578841431260239334627360802),(863,3187027),(865,1089951383434608754),(868,2515266406971510306941989988876316),(871,122408203798455938494070850),(872,409875400350056518),(875,517972787932651562),(877,1121523865060548665),(880,481941791085092944),(883,9150404814659709632569),(886,1089998668676251814),(887,58829979664410),(890,626472622208501129055070486728),(904,76171477315281164759916679),(935,3691200537),(937,1094478076094660755),(941,963869287847886934),(945,1008886590141939808),(947,9335079445721964552407),(949,9298001285247925452954),(952,58830046847058),(956,1135006073687965820),(958,1094478076094898330),(959,123160135016604),(962,1842027226665984034),(963,297140974714950986839901093940),(965,2434178864865468816020628893401122),(966,20771621605574722358532351492748804162),(968,9335151508814030446797),(983,1116992773615460380),(1001,626471110534501579180253347979),(1046,13429788191944845393964),(1049,1117015860943863878),(1050,616567590294190183953049755848),(1051,6980165667),(1053,136349106503729),(1054,134704335314994),(1055,4612231017210325950514),(1056,1117019166458323040),(1057,626468388938756412872705859722),(1058,3959816237),(1059,6107389974),(1060,136351925075990),(1061,103366643605651),(1062,1135035763991093344),(1063,458769),(1064,1008908577555570715),(1065,66528238952536),(1066,126456320278555),(1067,66528238821401),(1068,11677933665),(1069,73450729886136376067539078),(1070,100617260548153),(1071,1117027414004408500),(1072,66527366348848),(1073,6107389966),(1074,463901001410535466),(1075,2515288693821595256373964144181282),(1076,103366642720795),(1078,103366643761179),(1079,1094478076094898346),(1080,458799),(1082,101167351095319),(1084,846779546028187787),(1086,66526963695664),(1087,1094477525801844870),(1088,66524144877606),(1089,68727597391913),(1090,1053944579265749130),(1091,118211527385238),(1092,8388993053),(1093,1099011914909532372),(1094,139104596893867),(1095,8389091384),(1096,1139547611231568050),(1097,963850593868234838),(1098,8264992611671437213754),(1100,76171477310752275358351477),(1101,8389402715),(1102,1139536065151606984),(1104,16980418780),(1105,50033618018359),(1107,9150593984536427307062),(1108,1117015865104793657),(1109,1121496924475826326),(1110,14315123807345938333762),(1111,16980418748),(1112,133606032556210),(1114,824241204979908742),(1115,1139547611231699122),(1116,1139547611231748312),(1117,1089997560506671187),(1118,138548934582331),(1119,8389001245),(1120,1035930179346415677),(1121,1089973374874959933),(1122,63227757641747),(1123,66527366266918),(1124,8389599285),(1126,123155772080155),(1128,1035937327380496551),(1129,16711983288),(1130,515036255019335474890482483336),(1131,1139544311555875029),(1132,138553498763357),(1133,481918149437284378),(1134,1035927975893524519),(1135,102816753819802),(1136,8929061902373466005673),(1138,1117021357562339383),(1139,76473745605103084304244904),(1140,828762946816860199),(1141,100616656593031),(1142,1548344),(1144,116005658124347),(1145,563016481593065532),(1146,463924642386993199),(1147,8120623152),(1148,66527366414392),(1150,123709555384477),(1151,68915671624569631903293579),(1152,136351656902704),(1153,517946946456313882),(1155,139104060145781),(1157,139102986403949),(1158,1425434),(1161,68726658138172),(1163,1035946125889290374),(1164,68726658039856),(1167,1103507267595632840),(1168,1026944424662982860),(1169,1121521666642092236),(1170,968376736571383955),(1171,136351858401432),(1172,1090000867967975594),(1174,1121523865061097589),(1175,101167352037399),(1176,136903694680169),(1177,136903694032953),(1179,1121530463070650568),(1180,20106764191529921295749887990199386146),(1182,247615514018863101733507317766),(1183,9298280542513307254996),(1185,136904567431383),(1186,1094477526070509718),(1187,123709555318944),(1188,9187505493132019638417),(1189,1094477526070542490),(1190,123709823721632),(1191,9335169527061367455961),(1192,8929174493463661822102),(1193,133605831188693),(1196,8154384215269987958920),(1197,5838684185),(1198,1094498968359362743),(1199,213003),(1200,563016481593032760),(1201,2028466291749516060052333485178886),(1202,1121520016703504534),(1203,8389066781),(1204,563016481660305512),(1205,851282596369686674),(1206,68726658187338),(1207,50583642390587),(1208,1026919683100868776),(1211,121503216263250),(1212,1026944424662892697),(1214,58830449500202),(1215,134702725243050),(1216,213009),(1217,3959660566),(1218,385050),(1219,1094477525197996179),(1220,851985),(1221,56630755123282),(1222,1099011914909311159),(1223,59380540907593),(1224,7248609377),(1225,1338782651207984607975840436797446),(1228,463924643125338182),(1229,180241),(1230,101708516966422),(1231,972895727078998030),(1232,53332421574685),(1233,5838921754),(1235,3154427918),(1236,794712),(1238,118761684860945),(1239,1171478),(1240,56630755123222),(1241,68725987016733),(1242,2515308503280075520234416035397666),(1243,481939041164943371),(1245,58829979664443),(1246,68725987041368),(1248,134698295418968),(1249,1269782),(1250,1035946675981140168),(1251,5838921742),(1252,66527366496326),(1253,76171514204269013838307544),(1254,66527366496343),(1259,3959881757),(1260,68726725247035),(1262,3691380761),(1263,563016481056284720),(1264,118761685926023),(1265,2454431560583041301546289728946210),(1266,66527702081583),(1268,75264635318071910108684488),(1269,1121520017039089872),(1270,50583642456123),(1271,9187451394952519974969),(1272,130307229155533),(1273,1121529913046130869),(1274,102262970728465),(1275,32989308600349),(1278,76473708765685620539818156),(1279,1139547611231781084),(1281,517963990832963606),(1283,68725987041360),(1284,14563418204),(1285,14832836705),(1286,1777761),(1288,794716),(1289,1810529),(1290,522480784801194034),(1291,68726658138141),(1292,247615514129579599923404619791),(1294,1135044011537080521),(1296,5369315345),(1298,8412683683695116361863),(1300,1121530461929537689),(1301,414381198463688733),(1302,8389460045),(1303,517963990832963654),(1307,15089999657227509891106),(1308,7852195893),(1309,68726658039825),(1311,4026990639),(1312,76171477310779759725838392),(1314,1139547609419415733),(1315,56631359103050),(1316,68723436568618),(1318,1450044),(1319,1139539913106481325),(1322,50033617985565),(1324,133605831123122),(1325,68726658187355),(1326,133055337078985),(1327,2028456387322249135360833805762570),(1328,1139544861848600780),(1329,1139544861848338609),(1330,76171514204269010885206166),(1331,68726658129949),(1332,9298280542513306992820),(1333,8929070911221921120426),(1337,123708816728209),(1338,2312442300053332916468614301057042),(1339,1450040),(1340,12507189738243388162054),(1341,1925166),(1342,74961665777173691131297888),(1343,8120967241),(1344,544999332492271641),(1345,7181393937),(1346,2150183023526277184971203076702218),(1347,4612203982967640916019),(1349,134697892724818),(1350,1089998117913944265),(1351,517964540790104090),(1352,57128644878783260614418486),(1354,1237018),(1355,1548336),(1356,8389091376),(1357,247605539200129040543652315146),(1358,136904567079064),(1359,563016481593114706),(1360,6107144206),(1361,101167352135706),(1362,68727262240828),(1364,68726658236496),(1365,123709354041488),(1367,100065222656054),(1368,68726657990698),(1369,103366642786331),(1370,126449877704775),(1371,1089989871509602502),(1372,68727262240860),(1374,122106119917489475364913186),(1375,972895730301067417),(1376,6241755206),(1377,123615616849935886723506194),(1378,94011465785358),(1379,1013428126947156118),(1380,102158511920029105136517204),(1381,20605488368702659740253697723727413314),(1382,118207567044679),(1383,58830449516621),(1386,623996742166607659126263726214),(1388,76473524199153047258488986),(1389,1135043461982617789),(1391,1089975025887764626),(1392,8929066404872709161106),(1394,1058449279075721355),(1395,517972787127312443),(1396,3959816221),(1397,134706416558269),(1398,136351656902713),(1403,309521583849251543470790049826),(1404,15089733922307694616582),(1405,8389361717),(1406,14315123789751940145186),(1407,14942272563556993163270),(1408,1026944424931295389),(1409,8412728726288929980573),(1410,14905419600110645796898),(1411,6899847980176555196550),(1412,133605831155925),(1413,119311374639250),(1414,563013731606028348),(1415,1121529913046163637),(1416,103366643761299),(1417,8265118744350733107257),(1421,98416425255046),(1422,8966135548799832473746),(1423,563013732276863021),(1425,130307833036971),(1426,8389091345),(1429,9150593930655056003160),(1430,9335151502765642449052),(1431,1121515066819969072),(1434,517946396499173414),(1435,3691372569),(1436,29922832695026112912244742),(1439,563016481593163832),(1440,385066),(1443,972895731106586825),(1444,522480785875066930),(1446,56630687957006),(1449,385046),(1451,1425430),(1452,491567),(1453,1925180),(1454,1925142),(1455,123154966773841),(1456,1171482),(1457,163425616307353245215308726278),(1458,1237039),(1459,6510166030),(1460,56630687907854),(1461,1089970077414260850),(1463,133055739748507),(1464,9335169527061367193780),(1466,73146875099735434166681735),(1467,76473487157030168680571050),(1468,121510397894802),(1469,1139544861848338604),(1470,1139544861848338603),(1471,1134992874514653275),(1472,134156727500975),(1473,1116976276981891161),(1474,968389380350853254),(1475,1035891142120103958),(1476,58829979648070),(1477,58829979648014),(1478,8966153565944704819334),(1479,55919534564749182701256838),(1480,968374537145409671),(1483,9298172441827256565916),(1484,1139547611231781052),(1485,8486321992267675230262),(1486,1139513522210095274),(1488,1026944424327389329),(1489,9335115476167445512380),(1492,58830046847002),(1494,74961665925842512922198041),(1495,66526963695663),(1496,9187528014429429596364),(1497,517972787932479526),(1498,1117015867252736089),(1499,1135035757280059467),(1500,14295900304),(1501,1049465171511795922),(1503,123709823844433),(1504,65289927187896921448718471),(1505,7248412689),(1509,6936818041062713122950),(1511,8412728725739174199456),(1513,517972787999858726),(1515,468430991934283823),(1516,1035946121862627411),(1517,1135033558256771143),(1518,8486475169636828758150),(1519,9187577528183787217063),(1520,1135035757280067610),(1521,1135043460975263849),(1522,14462490573459618586630),(1524,1117025763930816617),(1525,1117021365884239977),(1526,1135035756072149085),(1528,9150688575523980214422),(1529,968375087236792473),(1530,76171477315281164759933111),(1531,522480785270988887),(1533,465521978879489530049099808910),(1534,124806650757288),(1535,8412557571359201657000),(1536,1026919682631073959),(1537,133050571571281),(1538,247606446115881703097323814922),(1539,9150404784419448447030),(1540,66528238952504),(1541,819751347838361654),(1542,68915671624569631903293594),(1543,1094477526137757831),(1544,68915671629080378624761991),(1545,9298212906045457006618),(1546,125906296438807),(1548,4464630029828476837910),(1550,626472622319213121990771024044),(1551,101167351849095),(1552,136903225057464),(1554,2028374673607142817089751238328326),(1555,968375087236792467),(1556,14027382798),(1557,20771641892936387919147812837428363298),(1558,517946396499173398),(1560,1139513522210095258),(1562,810742502202212376),(1563,846779546028318867),(1564,1026919682631098536),(1565,10469466139),(1567,1035891143395270746),(1568,123152483745867),(1570,117657945169943),(1573,963872585039691799),(1574,117659959230487),(1576,8633895931661399801870),(1577,1035926881885814886),(1578,463901001410535438),(1580,4966629423),(1582,47832514355238),(1583,136123914136696357036982884273683326713862),(1584,32439284244505),(1585,6124994650490130194503),(1587,4026982425),(1588,16711983320),(1592,9150688561780017922200),(1593,124806113878154),(1594,122408351372412926619615298),(1596,138548129792015),(1597,8120967215),(1598,1269911),(1599,123315045737123898500644930),(1600,297140974715023048830978760738),(1602,491537),(1603,10847144907794660253719),(1608,14351864157160289263626),(1609,2069053383298060412922936460328966),(1610,2535600814892773518725530872250402),(1611,76473745663674069051441309),(1612,14351864159359312551942),(1613,1121530462734844057),(1614,68726658187306),(1617,8412728726285708402833),(1618,1026944420635943057),(1619,2250768520160596942870),(1620,1425423),(1621,270248417060904986),(1622,1094498968627724434),(1624,91812912316438),(1625,1515567),(1626,792729753094307879),(1627,8301872591221211742263),(1628,53199193189111658608508943),(1631,274752016621166614),(1632,436899197137412125),(1633,112434676557185976996626482),(1634,10884029392041627942946),(1635,68917073743777711762178193),(1638,14315123789751940120610),(1639,1139547611231649980),(1642,117659959230511),(1644,3691102215),(1646,3221610538),(1647,8389091375),(1648,5838856217),(1649,9335174031210079502548),(1651,481918149437308975),(1653,9187505493131415257245),(1654,168799994745461830155495944966730982686754),(1656,13724936101522781741108),(1657,8412526040113757782171),(1658,1053921483749416976),(1659,53332421566489),(1661,1116992772810154000),(1662,828762946549137542),(1664,1135007169977983024),(1665,37480131907821365445066780),(1667,123314123386407213708361757),(1668,846779545692635274),(1670,563016481593065501),(1671,136904768684089),(1672,436899747497435195),(1673,3959660558),(1674,12281315375),(1675,3959816239),(1677,123151745245231),(1678,123157785346095),(1680,117659958722583),(1682,53332421484570),(1683,10470252679),(1685,11476009007),(1686,2535548817784198423396314847182882),(1688,837769592356388891),(1689,1139547609419653304),(1690,68727597391927),(1691,8120623151),(1693,68726658179120),(1694,1116994424628740273),(1695,284756435575738605669514952710),(1696,56631426211878),(1700,58830382391325),(1701,1026919682966642856),(1702,8633913981795178340410),(1703,4243233079294842822703),(1705,9150620990736599302200),(1706,138550948364302),(1707,8389402653),(1710,9298275989428407902297),(1713,8965959893569615552647),(1714,8486470663287348846742),(1715,9298276039463033053394),(1716,138550948364315),(1721,102258473934875),(1722,102265050841115),(1723,792729753094504470),(1724,56630687440910),(1725,1035913683047768091),(1726,133606032556246),(1727,842273747645841542),(1728,8486466127797655748697),(1729,9297843626821280489496),(1730,1010196855453372303454191026242),(1731,9298167937122211668057),(1733,6494042137350181625995),(1736,1393954483208407668336018004288269117213179938),(1746,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2483903 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d439c81290fa9 0x1fba04ac6fb012a 0x167423b88210862 0x91c0f683fb07fa) (w 0x5b4044809516ae 0x2262eb840902d2 0x1fbc04ac38f06c9 0x94406c85cb1032)) (q (w 0x2242d788210fbe 0x89c107408988c2 0x1c2c204832d0122 0x2d6403885dd0666) (w 0x207a048c0d904a2 0x48404885cb031e 0x1f94412816902da 0x33c13080891052))) (q (q (w 0x3c460f80110596 0x15e46bf80f90046 0xb1c223828314d2 0x1512044c45f04ee) (w 0x162c003889d077e 0xefa048c6ed0b1a 0x904436418f8a0e 0x27c431c81eb02d2)) (q (w 0x63c2838b7b0cca 0xc7c5268246841f 0x63c4b8820f0666 0x142c10083f2841f) (w 0x163c29580c1000e 0x191c10683851842 0x2442e6820f1246 0x9dc14082830112)))) (q (q (q (w 0x8c60f82cb019e 0xb1c22388d3005e 0x8e0678b5d1afe 0xbe25584bf01f9) (w 0x2263f88b490fdd 0x4a43a38b490e89 0x4a43f640c18112 0x3060b480c10e86)) (q (w 0x2262f484310111 0x191c24489a90125 0x25c4107c1e304ba 0x9dc16388d30456) (w 0xb2c0118207048e 0x2714504809286cb 0x19942708b6f0efe 0x25c41e0822d04b6))) (q (q (w 0xd945e58879041e 0xb2c13b85cb048e 0x81c16388d30006 0x33c4d782830046) (w 0x8c00180fd0b92 0x117422440938502 0x83c2e58bba841f 0x24c25886430c8e)) (q (w 0xc07e82c70506 0x24e06c82810046 0x172c53185fd0181 0xa0c13084d102a6) (w 0x81c0498003019e 0x3f606c80230b92 0x172c12381e30781 0x9dc1418a6905ea))))) (q (q (q (q (w 0x8c10382cb058e 0x3f643c80fc82a7 0xbd606c81530046 0xfe21b2c5c906c9) (w 0x196c1b2805b00a2 0x1904212802f15d6 0xa0c0f1825d0c8e 0xc842b480030502)) (q (w 0xbd401182c711a6 0x33c6bb80d902a6 0x36401182070596 0x172c2e480c0805f) (w 0x54c067826106ae 0xa0c64d85fd01b2 0x3f41638093005e 0x2d9401180d902a6))) (q (q (w 0x146105805e805f 0x34ca02dc2030465 0x104c5af405f8976 0x3062738d108127) (w 0x101207ec25b01b1 0xeb411d4153882a 0x76c46f8c388407 0xe941d485d68467)) (q (w 0x5a443a8318858f 0xd9601782d485eb 0x212a014c0291ac5 0x22c21d2c2c9044a) (w 0x252c112823317fa 0x76e15481db0506 0x2d41d28c7312b9 0x1df2164c0090592)))) (q (q (q (w 0xa0c16882d703b6 0x151c2b9885a83b7 0xb2416b81db016e 0x2dda164c283000a) (w 0xd9416743a58336 0x6f41d6c2fb06cb 0xf060398708877f 0x186a1f9c6150be9)) (q (w 0x146d243f986fe 0x10962a98d7c87fb 0x2892223c3810f21 0x24421445f86f2) (w 0x119663489ca88c3 0x20d2233c8af1745 0x5fc1bb449586f6 0x1086262842086ef))) (q (q (w 0x10d20ebc46903ad 0xdec1dd437186e2 0x10d6634848e8777 0x2ba028cae500a1) (w 0xdf422f448f8c52 0x12561c1849488bf 0xeea24ec2f711cd 0x18a4520437f86fe)) (q (w 0x11400b81c88777 0x9740638d4a8947 0x2360b8808d02ca 0x1f52063c33f163d) (w 0x22e0458405156a 0x3620b2cc3b1ae5 0x91c2e641718372 0x17a404488ba867f)))))) (q (q (q (q (q (w 0x12d66b48be08113 0x12de38b82f10f7d 0x12fe22182870bf5 0x1fd2264c1290e65) (w 0x213403344cf976e 0x722268c7e70ffa 0x8bc4b844f5851e 0x13e645b8ccf13fe)) (q (w 0x13ee400884114f9 0x20020f9c1f30f29 0x8bc4ff45099352 0x34d43f9422f999e) (w 0x143e19d8c668a1b 0xda412c8cfb06cd 0xdd645483748a23 0x22f439a834b0f81))) (q (q (w 0xcec13588288a27 0x1e8a28ac31b063a 0x11cc238838f01ce 0x14942078c7e88e3) (w 0xebc63f45178a42 0x149e10a83768a33 0xc5e18c83170096 0x14b6675841f08b5)) (q (w 0x247a2a1c37f1741 0x15ae2858327129a 0x29cc5e789210a85 0x15b617e8c9a8a87) (w 0x15be37b8a830f49 0x141c281819d1761 0x241c2f245718786 0x15ce115822d0862)))) (q (q (q (w 0x4846bd832d0f71 0x8ac2b98539151e 0xf0c28584e10446 0xcb43dd45738ae2) (w 0x1d1454781210256 0x8ac28582230ae6 0x1cea2b9c3c309c2 0x18ec1b2457595d2)) (q (w 0x15d43d8866114d6 0x66c12485650346 0x8b45cc85790446 0x1fb429c850b0456) (w 0xf0c2b987ef0ae2 0x300c12d82cc8ae7 0x20843f883cd0dc2 0x8ac1168b991036))) (q (q (w 0x1f8212dc5710ae6 0x68c2b242cd956e 0x198429c863b06ca 0x6dc3ee87df004e) (w 0x96c1668ab70af2 0x6742b8889d076e 0x8ac1168b990a06 0x28ac3ca425b8786)) (q (w 0x13622b8c7330f36 0x15c45eb87ed1176 0x14414681b701b2 0xedc2e483db156e) (w 0xf1c31d889d0b16 0x15e412d89290cc2 0x88c0ce81950336 0x141c281850b09c2))))) (q (q (q (q (w 0xf0c115822d1732 0x14e44e44107820e 0xaac08b4223871e 0x1d0444e4117823a) (w 0x1094407422b8a16 0xaae61d8d7484b7 0xd7a1e1c50b072d 0x22721afc07f1542)) (q (w 0x18540f343c78b16 0x109603387a483cf 0x15c63f689cd0fe5 0x5a407389810ded) (w 0x15d603e89628ae7 0x1c1a2c4cd310f35 0x16b42d2458d9312 0x15c461f87ee8b43))) (q (q (w 0x29822b8c7d50fe2 0x168e1bc837b07d2 0x19c3ef8a151041 0x1fcc42b871c8b4b) (w 0x10545e145a78faa 0x15dc035833e8b53 0xecc1de816b058a 0x1514491852b1842)) (q (w 0x293c0c7819d0a7e 0xca41968121045a 0xcfe1aa86650452 0x349a1dec2510bb5) (w 0xd7c2d3437f86fe 0x1b60368bb90206 0x169c21b8b630b49 0x2fa4081807d0bd2)))) (q (q (q (w 0x172c2eb8bb902d6 0x23fc17c806d046a 0x6541bf81910086 0x63c1868213033a) (w 0x98458885ad0bfa 0x8a419681210652 0xd543328a4f0b46 0x217c295840907d2)) (q (w 0x1b60cd865f067e 0xcfc0368a9517e1 0xcb4090865f0336 0x1b61aa86650452) (w 0x16fc102805107b5 0x16a028c355031e 0x6740298923020e 0x504029c355031e))) (q (q (w 0x173461b8201065a 0x142c1aa819b16e2 0x1fb202dc05100da 0x1fcc3f787d50446) (w 0x2f7c1ec8570820f 0x91c5fd82cb1aca 0x48419484e10b9a 0x1124684832d00ae)) (q (w 0x8b411485031622 0x142c028805b0cb2 0x2a3202bc35500da 0x2acc2f4405b9242) (w 0x13841aa8431151e 0xb6401d806d0bfa 0xfa4491858b0c8e 0x172c281818f0336))))))) (q (q (q (q (q (q (w 0x1b40ce889d00ae 0x2a3c5d487de8077 0xec446832d0242 0x1b402884e106aa) (w 0x62c4348ba88077 0x9e4128834306d6 0x1dbc3a3878f1042 0xacc109803b101a)) (q (w 0x156c28584e106aa 0x1b402880570b96 0xe6c0488b708077 0x11842748229038a) (w 0x6540cd832d0ad2 0x15c2e5805106aa 0x62e036819d113a 0x624162839b0121))) (q (q (w 0x248c2c580530c8e 0xd540c7819b16e2 0x67444e805700a2 0x1c72028c18b00da) (w 0x16a437e810319c2 0xca458880510b5a 0x1f543c182511a56 0x172c1aa819d0076)) (q (w 0x16c44e403b80ae 0x63c0ce80570076 0x8a41eb403b80da 0x21bc02e877d0592) (w 0x29d201dc3550076 0xda410c809d0526 0x1460a5814906ce 0x1c32029c0051719)))) (q (q (q (w 0xe9c359405785e2 0x1b6070826880b7 0x2461ef83e50b31 0x2760ec81d10ac9) (w 0x79c63482a901e5 0x1202070cccf0d16 0x1ee2079c43f095a 0x1e920a4c7bb0a72)) (q (w 0x7d4432414b9736 0x62e11780e08313 0x18c34589230995 0x4d426f40638c2a) (w 0x16bc40f41958862 0x93c03881be838b 0x79e17888f880e3 0x8162928b2b0ff5))) (q (q (w 0x84e3ef895b0e4d 0x1fa44068bf70fb1 0x1c2a10cc5510a96 0x88e37e8709107e) (w 0x209c41489df1041 0xccc0af422d9036 0x337c401415f96b2 0x145ba424f8f66)) (q (w 0x198c32f835c84d3 0x2e405a81da84f3 0x2d6141895d195a 0x27620edc08301b1) (w 0xa4e54c85230ba6 0x2c32154c5391939 0xcfe1b385210c5a 0x36421afcd6713c1))))) (q (q (q (q (w 0xdfe17582ef0c5e 0xe6e28f85cf029d 0x1cfc2e78a370ca5 0x9ea1ebc1d90e5e) (w 0x9ee32985db052e 0x16e457b828f0499 0x31d41eb827b0b5e 0x18c40ec858518fe)) (q (w 0x1cdc397873f10a6 0xdfa13dc4f30bfe 0x1cbc39f827b0942 0x9ee27985ff0e6e) (w 0x2a921ebc9610e91 0x161c564853b146e 0x1b4c35f86331812 0x128463f8c75115a))) (q (q (w 0x13dc13d83d70926 0x1cbc39f8b7f09e6 0x1d242ff86490e6e 0xa44126427b8e7a) (w 0x18cc604858715ee 0x1ac41bf85b90bfe 0x1cfc479814f0b6e 0x17fc55c87370e5e)) (q (w 0x1d2424d84a1049b 0x18c21ebc27b0e7a 0x1cf413d83d70736 0x1cea13dc7490bfe) (w 0x1b5429d85e5085e 0xa5c2dc8af70cf2 0x1cbc39f88f3029e 0x7642ff8ab90e6e)))) (q (q (q (w 0x17fc42986350c62 0xd842ee414f8e92 0xe6e2c283ab0c66 0x1bcc03885c90e61) (w 0x127c3868b9702ee 0x23cc1cd824d0896 0x2ae43a2814f0912 0x192439b872f0e7e)) (q (w 0x53e13d87490bfe 0x9641b4864f0b51 0x1aca126c1770de6 0x28dc39d84eb09de) (w 0x193c4b485850b0e 0xe6e39b872f0e7e 0xbac39d84eb15ed 0x14bc24489610c62))) (q (q (w 0x1cdc397839b0ca6 0x9ec0a7824d09c2 0x1cc20a7c7490bfe 0x30243a188710b96) (w 0x1d242ff814f00ae 0x10244f58092829f 0x93612c87048127 0x271213dc4b10a65)) (q (w 0x110c4b5439b968e 0xeae30a83f30bee 0x333a1ebcb250de1 0x33043a243ab8756) (w 0x60c4be876c87b3 0x2ea43fe43df82fe 0x5a40378c9887d3 0xd5c437406f82da)))))) (q (q (q (q (q (w 0x1c2454187f28887 0x208c142800f0102 0x5d42a14285854a 0xa16142882688c3) (w 0xa43df88630fe5 0xa6413806b050a 0xa1616c8a77048d 0x2564332808d05b9)) (q (w 0xe144278709006a 0x89c493845f01e6 0x221410882250452 0x251413082d9050a) (w 0x70407c8b9105aa 0x1fca046c8130006 0x23448b84291376 0x1ac411807f01b2))) (q (q (w 0x8460b58169019e 0x99c13781d30149 0x209c18c836906ce 0x20443e887730422) (w 0x11841e042119046 0xce43a481511002 0x4d43f941519026 0x5460a8816a844b)) (q (w 0x177c0a880290119 0x166a014c2250422 0x1492046c17f0306 0x19a20a8c5d3192a) (w 0x2e842b5846300ca 0x196285853114e6 0x33ac38384091475 0x1dc2108c80f0a5a)))) (q (q (q (w 0x5ea113c4eb0856 0x35c4d8417b82ea 0x138c20786b28453 0x55408785210a4a) (w 0xc04128878e850b 0x1e3c40687cf0ede 0x5a405184de85bb 0xc440e4442b825e)) (q (w 0xafc022829b0026 0xabc4d181090216 0x4e3d380e70f9e 0x4a084c48905e5) (w 0xf9443340138932 0xa6e2e482dc8217 0x2ba157c0d5197d 0x172c5708331005e))) (q (q (w 0xc00482071386 0x2ed2004c0cf05ba 0x2b7c07c80f10046 0xcc41968b1b0166) (w 0x33c0b481211352 0xe2c5c444638a36 0x167c45681a1081e 0x138c26a866b0da6)) (q (w 0x1fc409784e515fe 0x208440687cf0ede 0x5b40228a1100fa 0x33c23181ed02d2) (w 0x2616e85c90012 0xda41248d8b0b19 0xbc165833317d2 0x172c0808331065a))))) (q (q (q (q (w 0xb2e63e82dd040e 0xb2c36180b1160d 0xd5c2d7882888c7 0x19c0b481290e8e) (w 0xa6c41080cf0fe2 0xb745e5846303da 0x2c616586c30162 0x1f3c0b684a302d1)) (q (w 0xa9c01189fc8597 0xcb41008b7d0516 0xefc41342a78656 0x319c5b582f10f4e) (w 0xccc1a8835506ce 0x1c1c0818729054e 0xc16e880f1336 0x33c0b48121000a))) (q (q (w 0xa6c00487ff0162 0x1e9c07887288013 0x842153c2e305e2 0x19c3f8446382e6) (w 0x127e41088290b5e 0x7b457080230661 0x4840028003093e 0xa6c05880cf02d2)) (q (w 0x115407f40238012 0xeec55489690f0a 0x8b45f488c9054e 0x172c2d78023104e) (w 0x208405880091052 0x20343e7876f0536 0x172c16e400985ba 0x203c0bd80648047)))) (q (q (q (w 0x80401d83a48163 0x27f40dc83ac854f 0x2dec194897f17fe 0x127e0c282dc875b) (w 0x127c156823113f9 0xb7440783ad040e 0xb2c15f423196f6 0x8c43d3811501aa)) (q (w 0xce41a18009054e 0x2c439487471186 0xdac12c87070206 0x203c406876f0536) (w 0x5ba058c33305ba 0x19da08ac43301be 0x2e2c03c807d0856 0x20845c4805b079a))) (q (q (w 0x114c40687cf0ede 0xa6c292852309ca 0x5be0f6824680b7 0x1fc2087c187021d) (w 0xa641b3405b80b6 0x61e3c28a37154a 0x191c522858f16d5 0x16e209805a8463)) (q (w 0x70e0e081c3091d 0xb2e0b48ca706cd 0x203c44e8b0102ad 0x94a0abc05b0ffe) (w 0x14bc0b987470696 0xb8439484c502ae 0x209c1b4836b0666 0x94e02d87ff11ee)))))))) (q (q (q (q (q (q (q (w 0x16d417182df0f15 0x195432b83670896 0x13840ab838515f6 0x20343b7852f128e) (w 0x208402d87ff101e 0x2fa44a487068687 0x203c48c8aa904b2 0x1024011805b0ffe)) (q (w 0xd0e4108343075b 0x209c5f48aed0c6d 0x16c3ff84bb097a 0x94a219c4890046) (w 0xfc4129c70704b2 0x14bc21983851742 0x203c1a18829113a 0xd0e159805b0ffe))) (q (q (w 0xe145d089f104a5 0x2ee402d87ff101e 0x16c3ff83430a52 0x1ef41998ab284a7) (w 0xb846308c67057e 0x1d1c39480d50e9e 0x16c3ff817502ee 0x1ca2129c34304a6)) (q (w 0x23dc1708827098a 0xd0e02d87ff06d6 0x10ce3a38a171051 0x14ac58184e1113a) (w 0x208402d87ff101e 0x2c04219449f84a6 0x1ffc40784e1113a 0x572219c82100b6)))) (q (q (q (w 0x3543a7816d05c2 0x96438381770e52 0x122421985310686 0x20343e7876f093e) (w 0x576129805b0ffe 0x8443f08013104d 0x259c3a3846102ea 0xb841b380b11052)) (q (w 0x1ffc40780c50e52 0x57441082b300b6 0xd2c23187468027 0xf12108c05b0ffe) (w 0xa9c11842538a16 0x84441482531186 0xb6417088270e52 0xda41b588f70686))) (q (q (w 0xb74009870704b2 0x574410805b0ffe 0x1fc437082cc8027 0x4a0aec0231036) (w 0x1ca2009c2dd0b92 0x248c4bc882703ce 0x206c02d87ff101e 0xc620f3c4890046)) (q (w 0x230c095813b00a2 0x1d1c009880d0f7a 0x16b4610846680a3 0xda42ed82d90666) (w 0x832095c40906d6 0x9643838ba10976 0x16c3ff880f0256 0x2c41b3412b8046))))) (q (q (q (q (w 0x40c39482f10163 0x4ac4138be90b1a 0x8c02d87ff101e 0x16c05887fe8257) (w 0x163408187288163 0x1ffc407857b05e2 0x4ee011881b00b6 0x12c43f086e10fe1)) (q (w 0x172441080231036 0x84602d87ff05ba 0x191c44e83b702b9 0x172441082110a56) (w 0xb6409d882700be 0x1ffc16e880f0162 0x209a02fc12b00b6 0x2c416c813b0462))) (q (q (w 0x142c3f880510076 0x203c29584e1113a 0x1e9c095805b0ffe 0x8a43f040518026) (w 0xde441387290082 0x300c0f3813b0206 0x16c3ff880f0162 0x17c011881b0256)) (q (w 0x1ca2028c0510912 0x96417887070496 0x203c413822d0776 0x1224028805b0ffe) (w 0xc14552405f8046 0x61c1b086e91226 0x144414880d0ede 0x15e40048a648163)))) (q (q (q (w 0x2c454c85d90f7a 0x1e9c16c82e905da 0x14441485af0026 0x5ec3a340098c52) (w 0x1ca4004836b12ce 0xa6c410805f098a 0x144414805b0ffe 0x2602d87ff0a62)) (q (w 0x244c009c5c91041 0x13840f3837902ae 0x14441482dd0012 0xb741d680128013) (w 0x2600480511052 0x208411685af165d 0xb741b582d90b92 0x8c00480511052))) (q (q (w 0x5d450b87468027 0x1ffc295853309c2 0x24028882900b6 0x208400982590e0e) (w 0x285a02fc2dd0b92 0x15f43a386b309fa 0x2e84554844b11fa 0x20840c3805f0812)) (q (w 0x96412b85c90e0e 0x14441480090026 0x16c3ff80231036 0x1f3c406880f05ba) (w 0x360c42940098ede 0x279406c40138dea 0x8e39585ad0b92 0x214c2ee860901fd)))))) (q (q (q (q (q (w 0xccc332872d146e 0x15ec39087190e1e 0x21c4177836904a2 0x8c2e480d904a2) (w 0x84258872b0912 0x4c00440238e4a 0x1224011872b0e46 0x12c439284a9095e)) (q (w 0x1c3c18040138b8e 0x1c4c12887210e32 0x7d45a040238b96 0x16e23086f080a3) (w 0x24e202fc5ff1549 0x214c20882990c12 0x1c3c2d78aa90c6e 0xf7424487210e32))) (q (q (w 0x4c39387231242 0x1c94258872b0af6 0x29cc13c40b18046 0x26244c6861d0de2) (w 0x18dc4298aed0bfa 0x1224058872d113a 0xa943918921095e 0x12c4395857b0026)) (q (w 0xda2058c0230e4a 0x2dec35983330f0a 0x2724396838b031e 0xa642fe85ff0c02) (w 0x1c64387863710a6 0x24841ee84890e42 0x12c4395857b0e46 0x1c9405880090a72)))) (q (q (q (w 0x4ae00987270046 0x19e42d981f10b35 0x18044e4838b0d66 0x18dc4298299013a) (w 0x2429c812b0e2e 0x1c64387857b0162 0x24841ee84890e42 0x1c9400987270e46)) (q (w 0x4e258872b0046 0x22e2011c0210011 0x1a32058c18b078e 0xd9c604870d0666) (w 0x49c386412b93ae 0x1bc417a813b88c2 0x55e391836904b2 0x1c342ee850b177d))) (q (q (w 0x55c0aec33906c2 0x15ec09582d915da 0x572095c0130e56 0x4ec481415d8026) (w 0x55c12c87150de2 0x191c2bc815d06d2 0x4ee009872305b2 0xdac386825900b5)) (q (w 0xfaa02dc72313ae 0x1184378806f00e2 0x15ec38686710e4a 0x55c0ae8339066e) (w 0x1cac57682eb05de 0x1c3c02d82d90276 0x16e39187210e32 0x2209dc50b0a5d))))) (q (q (q (q (w 0x55c38a405b80b6 0x275c09382d91206 0x2c9437884610e1a 0x1c8c02d872d0676) (w 0x235a02dc7170012 0x1bc20abc3f90a82 0x842958ba100e2 0x1c8438c870f02ae)) (q (w 0x1c4c009805b0e46 0x2a6439641578b96 0x172c389825102ae 0x4ac38b41578e2e) (w 0x223a095c1570e4a 0xf5a0aec33b13de 0x62c4f5872d1742 0x4c391817b892a))) (q (q (w 0x63e0ab805b0e2e 0x104455287851b09 0x2aa4516833b1192 0x4ac2bd872d1532) (w 0x1c64387818f0e56 0x55c39287170e42 0x1e41bb831a831f 0xcec464888304aa)) (q (w 0x1cb466f8a9910c6 0x4d4390872b0256 0x5ec38b818f0e3a 0x16c38b80130e46) (w 0x16e02d802102ae 0x4ae2e58b590e25 0x11f423283b70869 0x23cc26d872b0852)))) (q (q (q (w 0x1384009871d0256 0x4ae01080090e5a 0xedc479893f0e55 0x1c345808505156e) (w 0x1c8c004871d0252 0x4ac39684e10026 0x14e452d412b8042 0x63457f8d3e82af)) (q (w 0x1fc11e81a7035e 0x1c9c2e4871304a2 0x2402c872502ae 0x2c0438e83a30042) (w 0xd2c1a483450e1a 0x1c64387872d0256 0x16627087230e42 0x2a840b480151a7d))) (q (q (w 0x1384390870f0012 0x4a4391889d0746 0x164285870d0e3a 0x2a8438e40598042) (w 0xe6c22e8a608257 0x1fc06c85cb0b92 0x2e8420e870d0256 0x1642958723064e)) (q (w 0xd5c485412b8026 0x1bc40bc84091786 0x164095852b0a5e 0x1c9a02dc01300b6) (w 0x1c448c80d90b92 0x1c8438c870f04b2 0x1c9c533871c8257 0x1c3444480d90b92))))))) (q (q (q (q (q (q (w 0x1c8c09586f108c2 0x14ac204805b0e5a 0x22b2009c0590026 0x2dea02cc4e309ca) (w 0x1cc37b405b983a 0x1c7424c87f28257 0x5ee23a84770862 0xfa0c7c0d50025)) (q (w 0x11fc08d8607004a 0x69e2fd8008807f 0x220d7c0e7004d 0x63c62241e79122) (w 0x8460398d78831f 0x8a64118b8b0fe5 0x17f424484b30409 0x2e142fa847d01f6))) (q (q (w 0x11843a440fb8a8e 0x137c02c81291002 0x19ac07d84290ee2 0xf0403e83870716) (w 0x20443e882291712 0x10ac40e88130ee6 0x17243f98823079a 0x92c23083b081f7)) (q (w 0x104c20a88010e12 0x204c3f9802101f6 0x104420685748043 0x1b84368816d01f7) (w 0x1dcc40887f3079a 0x1f8c073838f1046 0x1ea44c3881d0042 0x172402180031296)))) (q (q (q (w 0x50e19981428043 0x20ea102ccb902d9 0x20e12482470106 0x121456384890a11) (w 0x39c3f180830062 0xda41248205019e 0x9840a187a90666 0x21fc4a5832d0662)) (q (w 0x2a5a010c3310042 0x8456f81c10106 0x1f8a018c32d000a 0x2ec58d8113122e) (w 0x2440e8031001e 0x208c3f982610042 0x172441140318b92 0x20e3f9882b02ae))) (q (q (w 0x10dc5b1807d1541 0x25f42f585990436 0x17244118539079a 0x1fcc04183570e92) (w 0x10c11a830d0fa2 0x20740048261065a 0x2e22010c0310042 0x1a5c1c986ad1332)) (q (w 0xf342cf81fb16c6 0x8601083308063 0x22041c3cd080d 0x14c0044113930e) (w 0xc6454384da80a7 0x20604080d88287 0x55e0db80b5004d 0x452102c431153d))))) (q (q (q (q (w 0x27243dc4115825e 0x9ac16d83168453 0x9fc004422d83a6 0x94e2fb80088463) (w 0x2213cc5f50011 0x177c224427f90fe 0xb3630a80088537 0x2216ec43f0011)) (q (w 0xa0c00442f58be2 0xc0630b80088507 0x217a143c2870011 0x177c49f43058bbe) (w 0xeb64ae80088687 0x221d8c9ff0011 0xfe400443c5928a 0xf5e2ef8ab6878f))) (q (q (w 0x221f5c8d70011 0x296400443f992a6 0x10762ef8a1c8823 0x22219c5df14b9) (w 0x2b64004443f9116 0x112e2ef894e8893 0x22231cb090011 0x177c0804467961e)) (q (w 0x11962ef84648203 0x2223ec7530011 0x2e04004447f916e 0x128e5fa8008893f) (w 0x22254c6250011 0x177c44c44ad981e 0x12f64c68008895f 0x22265c86f0011)))) (q (q (q (w 0x177c4fe44e99732 0x13de58e800889df 0x2227ec9f30011 0x1a2c0044503999e) (w 0x14a664b80088a3f 0x2229fc61d0011 0x177c0ee4541995a 0xeee2ef83ba83bb)) (q (w 0xf6a146c5df0519 0x177c47043db8bbe 0x125624a80088a87 0x2542015c5df0055) (w 0x177c05e45458bbe 0x15a63888008817b 0x222b5cad50011 0x2dc00445718fa6))) (q (q (w 0x17602e8008816f 0x2b7a02ac0550011 0x177c21a45758bbe 0x16164a58008886b) (w 0x221adc5df06b5 0xfcc004458799c6 0xa2e2ef828a87e7 0x2b822c5c77d0011)) (q (w 0x177c210458d8bbe 0xb2616480088843 0xe92107c5df041d 0x8bc00443a58bbe) (w 0x3860708008845f 0x145227cc4f90011 0x12fc00445158bbe 0xeae1d58008897f)))))) (q (q (q (q (q (w 0x22221c4430011 0xa4004406380c6 0x2262ef80888053 0x9a210cc5df0431) (w 0x62c00442698bbe 0x3ce07980088317 0x221afc35f0011 0x177c15340b5816a)) (q (w 0x2c60588008854f 0x2202dc5df00b5 0x2aac14d400982ae 0x168e01b81ea82af) (w 0xcb22d2cd5d1005 0x2ea223ec47d038e 0x14e42cd45a789e2 0x19c61f859a8b57))) (q (q (w 0x1eec5d987b88b6b 0x17062bd8bd28b7f 0x80e2ed82030bb1 0x1e5224ec1970939) (w 0x17363dd87b91a9e 0x1eca2efc6e51985 0x9ac12f45e19352 0x12c4290879c84bf)) (q (w 0x1e722f6c48909c2 0x17be3d087671416 0x1ea42f78d0d0f55 0x17b639984e10bda) (w 0x26cc57684b30f39 0x1ea4399848912c2 0x17c6506879c8bdf 0x2bb417945f38966)))) (q (q (q (w 0x17bc3d585f30beb 0x17b62f684890f52 0x17be24489a10f35 0x17ce39984b10f3a) (w 0x17b22f7c5ef0e65 0x16b42d445ed8be6 0x40c44e86f70896 0x1e743d084c50986)) (q (w 0x12245018c4d0bde 0x130e2f6879b004e 0x47a2f7c4c51899 0x17ce2f680270912) (w 0x1ccc24489b30f39 0x130c2f985ef0f56 0x174432945ed8bda 0x301c318834b117e))) (q (q (w 0x130c3d585ed0f52 0x14ea261c4890e66 0x1a243358c9903f2 0x7e42dc867083f3) (w 0x17a0fcc33b0ca6 0x1abc342853b0692 0x15740fc82710d3e 0x1e7c237866d0bca)) (q (w 0x18c40ec87970ea2 0x12244b082eb0bfe 0x9a0fcc0df01ca 0x28dc47941d783ae) (w 0x11cc21686b309fe 0x75c1d481f91406 0x12cc4bc802707ba 0x1e843cb87510f3e))))) (q (q (q (q (w 0x76428d84c3028e 0x12244b085ff0c62 0x1224314896115da 0x116c4cd86f683af) (w 0x9c626811e83f3 0x75c3d484b1098a 0x1e840fc411f8912 0x12c462684c30982)) (q (w 0x142c24485f483af 0x47c3d581d70f52 0x2e2c3cd41d78986 0xfd43d2812b0812) (w 0x1eac0eb84210206 0x47e26187a1023e 0x2c040648111198d 0x10a413c403d807a))) (q (q (w 0x4cc576809a8193 0x41406b849912b6 0x1ea43cb87510f3e 0x4462628cd48137) (w 0x1e6a0ebc1751945 0x329401387150136 0x1e8423081750a5a 0x7e662688468137)) (q (w 0xc2213cc94d18e1 0x1bdc2e4877b15da 0x105462843098136 0x1e6c04d86f70612) (w 0xc2604d86f700e6 0xea63d185c718a1 0xe1c1eb442d9af2 0x84420a8405004e)))) (q (q (q (w 0x14bc37b85050256 0x10163d1811f0136 0x1e940a585af01d9 0x1dec1b483490b92) (w 0x2c941b582ed05d2 0x1c5437b807104b2 0x1eac202817302ea 0x3b63cb87510f3e)) (q (w 0xdac16c89310bb9 0x5cc20482591202 0xc9c297852b0dee 0x3b608f80ed0a16) (w 0x17942f582951325 0x135c57f86d30a76 0x100c04f8133003a 0x26040a988631716))) (q (q (w 0x1d4437b812b1336 0x26c37b84150f2e 0x76076855b0f36 0x199204fcc4d1335) (w 0x3b61ab83f507e2 0x1bdc29884090859 0x1e6c09584b3004e 0xea214ac09b0a5e)) (q (w 0x8c20a8027169a 0x26c37b82950256 0x43214ac01d0f36 0xa54184410d8046) (w 0x74095810c85db 0x14bc258809e803b 0x26c37b82ed003a 0x5cc184401d852a))))))))) (q (q (q (q (q (q (q (q (w 0x24cc557410d803a 0x96408684b106d6 0x5cc04f809b0dee 0x7604d86f7003a) (w 0x199a04dc1d91a59 0xb8c319409f8456 0xafc64382bc821b 0x47e08f85f083b3)) (q (w 0x24f2115c63d0609 0x9d440042958922 0xbb602f877884eb 0x1d02182c3cd0fe5) (w 0x1faa184c17312ce 0x25dc45043a99406 0x205a202c5c91016 0xccc19d8339013e))) (q (q (w 0x27e2ab855906fa 0xd72216c4e10ccd 0x67c33088a10a16 0xd762ab819d0ab2) (w 0xa3614682d9147d 0x6642e485c701b2 0xea425e445b833e 0x35c1b3809f0f6e)) (q (w 0x1c8c24482d90eb6 0x15b463488d31286 0x6740cc85590aa6 0x14e410243a9833e) (w 0x1724202880b0ef2 0x10c40ce8199033e 0x10162a98559097a 0x154c2ac838d0979)))) (q (q (q (w 0x6640ce8c530eb6 0x2b141ed438d833e 0x155c1c0804300ee 0x337410d81fe8087) (w 0xf94359869b0086 0x1524405842710c2 0x156425e830d0f92 0xd8c33040438aa6)) (q (w 0x8142f288170c5a 0x123424b80430a72 0x101406c8251071a 0x15642a984bd0862) (w 0xea440987eb0aae 0x67c0ce875b18a6 0x8d414640438332 0x67c0cc87b7013e))) (q (q (w 0x814450881680ef 0x3642e4880b0a72 0x314c54784e100ee 0x6743ad87b7026a) (w 0x10c12d8199033e 0x10e1d488130fd6 0xc6403bc26104a5 0x81609a85590aa6)) (q (w 0x116c1ae82ed1015 0x67c0cc87b7013e 0x27c4098205033a 0x27e1d487eb0f6e) (w 0x12cc468830b05a9 0x6640cf8481090e 0x514105815e840b 0xa6c10280cf01f2))))) (q (q (q (q (w 0xdf42e480d907fa 0x10c1d483830702 0x154c2ac809f097a 0x18dc1788722828b) (w 0xe1c1eb84890966 0x51440585391392 0xea440983830af6 0x156404f84bd0086)) (q (w 0x6640ce8c530aa6 0x11644054043833e 0x68c2bb85c7070e 0x15542a9807f047a) (w 0x10c2e580d904a2 0x172c65440438fd6 0x33c5638c14813f 0x6644a186e70582))) (q (q (w 0x5163d0819d033e 0x67c16c88d30dcd 0x31a20afc19d0332 0x20a102ca9d098a) (w 0x20e3f58807013e 0x20e04185c71015 0x5141c388c7100e 0x204c0af8c5d0fb6)) (q (w 0x27e02187a1040a 0xe1c2bb838f18a5 0x154c0cf843108ee 0x68c2aa819d0332) (w 0xe0c2ac8553087e 0x6743ad80e70fd6 0x10c3d08199033e 0x8c297409f813e)))) (q (q (q (w 0x30542598309028b 0x82e021815f013e 0x154c1058077057d 0x10c3d0815f0ab2) (w 0x201c1c3808280ef 0x12bc2448c0907ae 0xe0c3bc807712c2 0x6740cf819902be)) (q (w 0x10c04f82051026 0x57c47688ae80ef 0x1752021c0770086 0x9a203bc2e30926) (w 0x27e057808381f2 0x10c3fc8a131141 0x95c0c3851882bf 0x34ec4d48a1105a6))) (q (q (w 0x1fe43e487650a92 0x28443fc42058086 0x8143bc420b8086 0x6642e4880b02be) (w 0x26a0afc19d033e 0x193c1de85d90832 0x1fe43e487650a92 0x21c45ac82510086)) (q (w 0x10e105815f01b2 0x13840218667102d 0x3645ac83330416 0x10e2ab855902be) (w 0x361c415409b8206 0x57e16c82ce8207 0x40a0ccc29b0045 0x67631986370bfe)))))) (q (q (q (q (q (w 0x22720cfc0430709 0x10c49042058086 0x8d602189e88417 0x3212dc0431245) (w 0x10c005400d8086 0x1e02180068017 0x2c0a146c0430955 0x10c5d042cf8086)) (q (w 0xc260218bfe85db 0x3042185c0431819 0x10c294435d8086 0x92e021824a86c7) (w 0x33ca1bec0431949 0x10c61c43818086 0x15602180548707 0x2f3a17fc04305fd))) (q (q (w 0x10c60043858086 0x8ce0218232871b 0x13e21d4c0430841 0x10c29643bd8086) (w 0xff6021846087b7 0x192031c04300c5 0x10c05840658086 0x101602185708163)) (q (w 0x75a01ec0430079 0x29e421e40438086 0x26c423b844d014e 0x5a4022807d071e) (w 0x115c64041d782da 0x2a94489836706d2 0x11cc21481e68843 0x36e06d82bf04c2)))) (q (q (q (w 0xd920f3c4e10315 0x66e0cd82f706ba 0x316215cc2b906d5 0xd7606c836f06da) (w 0xcec447822d1531 0x113610b8a84887b 0x10042e785c905f1 0xdcc1b7836d0ac6)) (q (w 0xd742e587cb06ba 0xd762a384a285f3 0xdb60cd83bf0705 0x26c07684230a61) (w 0x32a076c50b129a 0x32e0b0816302e6 0x58603c813302d5 0x34617c80d101a5))) (q (q (w 0x1a069c2ed13d5 0x33c1c84163877e 0xd740de80d9078a 0x6f62568163000e) (w 0x4f40908a951169 0xd3c1a981bd027e 0x6f609084cb0886 0x17aa1a7c9810e05)) (q (w 0x13d20e5c5630396 0x271c1618c5d008a 0x161a1a9c2f91346 0x1e7c0df435d88c6) (w 0x1fc11e817d0572 0x8f612882f916a6 0x16042b183a70c61 0x58e0cd81628573))))) (q (q (q (q (w 0x137c0228ac10d51 0x123449e840709b2 0x66e17c8431092e 0x1da21b7c3dd033d) (w 0xdce0be81831a82 0x103c0b08c9100b1 0xe4617c85250a42 0x147402c83a71711)) (q (w 0xe2440f43bf85f2 0x110e17c8a5e8713 0x1e00383091739 0x11660b585c91951) (w 0x14c2157c2af18cd 0x7ba1c2c3850a0e 0xbe436741ef85f2 0x617c800088b7))) (q (q (w 0x19da230c2f90ce9 0xbe4565446385f2 0x11ce17c86c888df 0x1aca243c2f91159) (w 0xbe4343448d85f2 0x126617c866a892f 0x2b0a251c2f90cdd 0xbe43c644ab85f2)) (q (w 0x12be17c8786895b 0x2bfa260c2f90d79 0xbe457c44c385f2 0x13e617c8b6289eb) (w 0x48a27fc2f913c5 0xbe4615412385f2 0x146617c8c5e8a0f 0x324228ec2f918fd)))) (q (q (q (w 0xbe464c452985f2 0x14ee17c85ba8a5b 0x7222a4c2f91a0d 0xbe409b41c985f2) (w 0x154e17c86b6826f 0x2920dfc2f9037d 0xbe413140a585f2 0x23e17c808e84c7)) (q (w 0x129a1a0c2f90681 0xbe405544a785f2 0x3fe17c80fe8157 0x1c228bc2f90a2d) (w 0xbe41bf407185f2 0xa1617c828486ff 0x1ba0a8c2f902a1 0xbe4018406f85f2))) (q (q (w 0x155617c8d2c8063 0x43a02cc2f900b1 0xbe40eb410f85f2 0x6f60de858483af) (w 0x592115c2ad0455 0x6645bc4165828e 0x5ac18983688333 0x1eec69a8822855b)) (q (w 0x11ca17cc8250f4a 0x149456084910916 0x126424343138a46 0x23e456688c68aaf) (w 0x166410d84f88ab3 0x2a8a10dc3cd12fa 0x1fc0df433d867a 0x15c606c856d84a2))))))) (q (q (q (q (q (q (w 0x15de1b386930631 0x214c4c585fd0191 0x16061e889b68193 0x183405f8265053d) (w 0x125c340833505d6 0x2fe0d9868f0946 0xdda132c5290ce1 0x218c19b829f808e)) (q (w 0xb7c1358319056a 0xebc11d449785b6 0xda41b589a9052e 0x29fc29480588477) (w 0x139c3bb881502c2 0x1f409784628b77 0xa14068816d02d2 0x3460b087510f3e))) (q (q (w 0x102c20183e10a45 0x184c1748a3887c3 0x6fe12881be85d3 0x173e03e8393080d) (w 0x641d3849900b1 0x4bc26a84010806 0x128c33e405982c2 0x218c423807d09ab)) (q (w 0x126c24345ed82c2 0x17be0b085290722 0x53a2f8c0130e3d 0x13c631488f309e2) (w 0xa6a0a7c14f0e95 0x91c06c45f38172 0x54c67a84068beb 0x101e33c848c82a7)))) (q (q (q (w 0x191c24489a91625 0x115425745f785b2 0x50c19f8afb081e 0x139c50389bd161a) (w 0xec20a1cd250676 0x5542f7433f8b7a 0x17bc0b443b1908e 0x128429184e500b2)) (q (w 0x20243b689a90826 0x13d603e84f4895f 0x17e600b80191765 0x12e025804d0b3d) (w 0x11b606f846d0955 0x1fb2100c20101b1 0x5a22fdc75d03ae 0x132600e879b0992))) (q (q (w 0x36a305c55518cd 0x1345b440db85c2 0x262c1b8807902d6 0x14940728ac1081e) (w 0xdc61c789b10a42 0x8b2207c8510fcd 0x2b04260422d86c2 0x13065088413071e)) (q (w 0x2262fe82610111 0x158c24c854d090d 0xf445a6853900fa 0x104c2608ac1118a) (w 0xdcc508838f148e 0x1fd44fa86fc87a3 0x184e2308b048c1b 0x1fd43d588a30f81))))) (q (q (q (q (w 0x185e66f843c8c2b 0x11e230cc01d0e65 0x268c04b461b914e 0x18762498552812f) (w 0x93230fc33b0841 0x33140ec4621954a 0x11b623680aa83b3 0x14f4064845b0da5)) (q (w 0x1bca29bca2d0a6e 0xfec26e46238422 0x29fc2f746258a46 0x5543da87bf0f2a) (w 0x189e29483be8bdf 0x47c3d288f10901 0x17be2f787b2823f 0x63a315c3fd036d))) (q (q (w 0x18b63d483c10136 0x275a293c79f0a4d 0x4ac399809b15da 0x18d604d86f88c5f) (w 0x1efc0f989610f81 0x18e6060879c8c6f 0x129231dcbaf0249 0x2614092463d8b96)) (q (w 0x11c12b82648c7f 0x218c4238337066a 0x9ac18c831d0682 0x4d440887730f52) (w 0xec4250839084cb 0x59c0df81248723 0x1ed43aa863f010a 0x18ac06140858c7a)))) (q (q (q (w 0x26c38b818f1832 0x26c1fe82788187 0x16a437e8175064e 0x142c33286630b5a) (w 0xccc19d82ab0fea 0x2143d881390c7e 0x4e604d87aa810b 0x17721c8c391108d)) (q (w 0x1a8211dc4130476 0x148a139c27308c2 0x18fc4d483b180b2 0x1ed43aa87b30826) (w 0x18ec3f9462b8c7a 0x18ae31587e70826 0x121468183871581 0x6dc067833b0672))) (q (q (w 0xd9c24484a10936 0x26a403b85230596 0x18aa03bc2e30f62 0x153c2ec4085810a) (w 0x102c263462b8a9a 0x131e54c8d008817 0x7f431dc4610d31 0x18fe47b87be83fb)) (q (w 0xcdc19a825703b1 0x1e403e82628c83 0xd040b6825504ae 0x8ee422823a8c8b) (w 0x39429682eb15f9 0x2d4c4c282ad06ce 0x17242b8407f80fe 0x15c604d86f2855b)))))) (q (q (q (q (q (w 0x1ea43a4826b0ac1 0x153c4c8464f8f7e 0x190432546518a9a 0x123424d85168c83) (w 0x275a28bc40b14fe 0x195609383391956 0x5a232bc17d0471 0x118a27ac16d09ea)) (q (w 0x196627a80e301ba 0x196e40887730ad9 0x19763da87550ad9 0x1d4414780a10149) (w 0x19542b089830f3e 0xda43d781d3024e 0x1eca32fc51306ce 0x1f9a334c7b11a9a))) (q (q (w 0xf643fe43e987d2 0x26ec15043d98fde 0x9a42cb80bc8543 0xa8416c898501b2) (w 0xaac240842907b2 0xa863348397019e 0xf663f38c4105c9 0x27da335c083091d)) (q (w 0x1cfc1c8466f8672 0xad432a817f0e76 0xaac33483750c9e 0x85435243758566) (w 0x192c36b8583057e 0x1ee40a485ef11ee 0x1d543df87bb03e6 0x21415987b10f6a)))) (q (q (q (w 0x3621bac375028e 0x87c29d45ef996a 0x29fc20984e3073a 0x1efc03089a91322) (w 0x1ee43d8857b0f66 0x165432480850f7e 0x33c13480ae80c3 0x196c42487a901b2)) (q (w 0x193e24989a88a77 0x104c2374669836e 0x11e45088a7f0936 0x19a433587a30f3e) (w 0x192429d8c7b01b2 0x9943f94673810a 0x14b4328867084cb 0xad4035816e8ceb))) (q (q (w 0x6c0e7867502d6 0xcd419b81a302fa 0x192c44082490596 0x36413288f705c6) (w 0x19cc159826b047a 0x68c16c85588037 0x245c05e85450b2e 0xe3c0cd45598106)) (q (w 0x66e06f84311316 0x180c10a83b506ed 0x1e7427d82b511ee 0x33c0cd81b70ab2) (w 0x211c0b080d900fa 0x20043fd8d1b10c6 0x1f9c20787610fee 0x19c200dc0850036))))) (q (q (q (q (w 0x66e09a852d0fd2 0x18603085950035 0x19c4294852d12bd 0x95c0718367066a) (w 0xd04322822d04aa 0x3640db809f0f52 0x1dcc408865b0982 0x11ba116c7bf103a)) (q (w 0x324a15ac49b0942 0x95412b80e3066a 0x23dc322864b1102 0x20143b487a304d6) (w 0x26a415a8a1086ef 0x175a15ac6510826 0x11be2d683b581fe 0x14ec334866b10b1))) (q (q (w 0x1efa260c0850566 0xdd43ca426584ca 0x13d21bac0610c92 0x121c24680bf0a52) (w 0x16042b18acf0726 0x14e40be825504ae 0x17041ce849b0af6 0x104c4d48a1106ee)) (q (w 0x29fc1ba801b0ca2 0x214260823d04ca 0x126421784868037 0x26ec1c58acf0856) (w 0x1f9c1f48c410b02 0x7c3fb87610ffa 0x20043fd89c90b82 0x111420787fd0f66)))) (q (q (q (w 0x6e04280610036 0x23dc1718d370c81 0x20143b487a304d6 0x2fe124816e80c3) (w 0x5be19d85ff1619 0x126c250837f0c65 0x1ee42bd85ff10a6 0x1ed43aa87bf0f82)) (q (w 0x207c15a882a84cb 0x139c11643758b2a 0x214c3f6422d8526 0x27c42c4293961a) (w 0x185c3cd409f810a 0x27c0b783778fd2 0xcec1498493036e 0xdd4042822d0bfe))) (q (q (w 0x6c2ca808504ca 0x5be5f981b6813f 0xc5c283871f04c2 0x114c16c82eb05e2) (w 0x23cc1b3879d04ae 0xcec4b4810d1532 0x93c2ff88530af6 0x1fdc40087fb1006)) (q (w 0x165404f87b30ec2 0x145a04fc01b010a 0x244291410d8d46 0xd242aa849b09fe) (w 0x192c2c186370c66 0x43413882b305c6 0x232415c85e70152 0x1ee40a485ff0bca)))))))) (q (q (q (q (q (q (w 0x1d543df87bb0f82 0x2afc2d240a98f6a 0x40e4d484890206 0x17540ce80cf0905) (w 0x9ac17182bf0bd6 0x27241c381030f56 0x20ac412853917c6 0x263c28e4103903e)) (q (w 0x208c48981870b5e 0x4364088773103a 0x194c02f876d02a1 0x74c08685ff1192) (w 0x40c19d8a99111e 0x27c00d80850152 0x2b3c22784068153 0x232415c80c703a6))) (q (q (w 0x2a642f2836711e6 0x1fec40185ff0676 0x1ecc3b087f71002 0x27c05484450ffa) (w 0x29200dc0850036 0x179c1378267044a 0x166a04fc7731022 0x1ba054c1f1043e)) (q (w 0x1cac38481b701ae 0xfd433881750416 0x10242bf85310a56 0x16b42de85db0bb2) (w 0xd843a4850b0cca 0xccc19c8335066e 0x2d6c3df87731022 0xff413c866280df)))) (q (q (q (w 0x26c285832702ea 0x275c19987090e92 0x1efc0378367109e 0x54024846080df) (w 0xc3c0b4816b0b3e 0x1ba4661826f0622 0xcd419b8679031a 0x115c4f687f2818f)) (q (w 0x1cac66182e90bc6 0x1c243c2809b0dd2 0xda404f82590532 0x1dcc408809d018e) (w 0x31a04fc5391056 0x27c1b3836b04ae 0x20ac03788230a72 0x20443b9881d0f7e))) (q (q (w 0x10a037c01b010a 0x30b204fc70b0912 0x88408540c7831e 0xbbc1b084270bba) (w 0x1982081c57b05d6 0x180c300867908de 0x354c12a82570bfa 0x1ed4199810306d6)) (q (w 0x1ee4037857b0eaa 0x18d2085c595010a 0xd9c1b484b704b2 0x16cc0388c24821b) (w 0xd8404d84270df2 0x12dc17182eb05de 0x54608687550f6a 0x1a3c3d880c30365))))) (q (q (q (q (w 0x95c30186f90d02 0xdac6a9884f04aa 0x8a400f815110e2 0x42c3dd81490b82) (w 0x1ed43aa87b9021a 0x30e042806f0036 0x1c8438781030e49 0x5cc09d410b85e2)) (q (w 0x5463a1813b8752 0x4ec397873f0205 0x42e2ca810b02a2 0x15c20a8c87114f5) (w 0x42c0a8419d909e 0xa7c689410b8672 0x168429841518cde 0x142c19381750896))) (q (q (w 0x954378815100ae 0x1c942bd825904a2 0xbbc17882eb0e42 0x82e12c857083e3) (w 0x11c00a826f03f9 0x15840bf8237042a 0x7f633789831a26 0x7c40fe813b0415)) (q (w 0x1654085836706d2 0x30c00d808500de 0x199c22d89c08217 0x63428585ad0b62) (w 0x1c9402b8427036e 0x1c9c00987210e1e 0x1a3c03881b280af 0x1a044e4801f0de6)))) (q (q (q (w 0x1cfc29c85c10136 0xb8c46087450e5e 0xbc4177836100ae 0x4d41a7413b8666) (w 0x21840f8c7ed0136 0x15c09d83f50812 0xccc17882ef06c2 0x15e19b83350672)) (q (w 0x158c09dc01f17c9 0x95c2e085390d02 0x1cbc39f857b10e2 0x192112c8c10e8a) (w 0x199a032c70302ea 0x12242fe852b0b42 0x1942bd88f91812 0x31c112850b109e))) (q (q (w 0xcdc19a83390666 0x23e2032c05706d6 0x5cc29781f10912 0x15c032819d0a16) (w 0x4ec4e440578672 0x170405482510d02 0x1c8438787250a72 0x170440240658e4e)) (q (w 0x36412380a50346 0x5fc0f6806b04de 0x344c2b081fd11b6 0xbac10581270cde) (w 0xda4124836705de 0x15ec2d0844a8153 0x5cc1fa852f03e2 0xbbc03280a90a16)))))) (q (q (q (q (q (w 0xda432582eb05e2 0x30c085805706ce 0x15e042806f0036 0x40c1dd884f013d) (w 0x1ddc40a881f0a26 0xdf40a740658b2a 0x9640fe872d0e16 0x1941b3836905e2)) (q (w 0x214037801b0b2a 0x6ca032c0570f82 0x19c4347852d130a 0x205417182ef0d02) (w 0xcdc19a801f0eee 0x16c42eb409f8f82 0xe9c24640918122 0xeec604878508aa))) (q (q (w 0x1f0419a809f06d6 0x27242e08777102a 0x27e40f88250a72 0xbac17782551849) (w 0xd9c1b4864b16b2 0x272400f8091013e 0x19441285390b82 0x207c40a877717c6)) (q (w 0x7e037808500ae 0x29ea02bc4b3036d 0x158a032c7bf19be 0x1814246857d058e) (w 0x244c5528187159e 0x19441185af0a72 0xcec54c836703a6 0x20443b9881d0f7e)))) (q (q (q (w 0x231c474866c80cb 0x2afc24083870852 0x63422d81b701ea 0x12dc17785b70b72) (w 0x25a446482d903e6 0x214c2bd84890c66 0x17fc3da87550f72 0x63422d81b680df)) (q (w 0x1c3c392801310a6 0x98422d816e8123 0x17440c683170c62 0x153c19d876919be) (w 0x141c0b7409f843e 0xc5c41b845304c2 0x27c66f857b10a6 0x19240fe814f003a))) (q (q (w 0xbac17182d903a6 0x23cc1f3854f06ce 0x1942ff833b0ca6 0x87c04885af1532) (w 0xbc4329854f07ce 0xd9c47981d305d6 0x1bc19d85ff1532 0x7c042801b00ca)) (q (w 0x28413380a48037 0xec200fc1690632 0x1ed42a980658826 0x1ec43dc87bf0eaa) (w 0x198a037c0850036 0xb61998665005a 0x1ecc2858091821a 0x2143df87b900de))))) (q (q (q (q (w 0x2202037cd690556 0xc44071819b0352 0x192c165821d066a 0x4d43ae88f705c6) (w 0x3cc22f836e813f 0x2e0c0db841b090e 0x154c249849b0942 0x123c00180110a5a)) (q (w 0x27c2c487e90eba 0x27e09a87f30fda 0x3645ac810310e1 0x1332052c5950b92) (w 0xff40ba82ed129a 0x1bf2054c50b0136 0x2941e380a91312 0x1fa404f840f0af6))) (q (q (w 0x4d43f987ed0eba 0x2146b482ab00de 0x70c16a406f8036 0x29607c848e813f) (w 0x70c01a8c631711 0x123c20983ed056a 0x1eca01ac7b90f7e 0x36437c80350122)) (q (w 0x1ee432e80231302 0x1ac0b480cf0f82 0x2463df87b102d6 0x1be401a809b0f65) (w 0x1f0432e898101b2 0x244625816b00d6 0xd63d88169019e 0x95c12a829d1369)))) (q (q (w 0x23dc1b388f91aa6 0x6c01a879503e6 0x1efc3aa87b500de 0xa201ac0850f72) (w 0xa632d80d90b92 0x200428483c90155 0x1e404d883308c6 0x1dcc40883c1071e)) (w 0x35c06f872b0fe6 0x6dc0b48863002a 0xa63f9881d0052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,76471457997162163891142791),(4,124259176169558),(5,98967590600843),(6,98967590600851),(7,1116972981198831736),(9,123709487775768),(13,16644522099),(14,123707273224246),(15,284758551490931217715052167194),(16,74961887160650264221007992),(17,14832820338),(19,14362787926),(20,5132063717503455806736312197144602),(21,118207097659507),(22,1139531660124807229),(23,1121499123834839191),(24,1193230081073897613502191509241534831472558090),(26,136351925108794),(29,1139534413333717165),(30,68007981018575742270840969),(31,4381532852081048213366829793575056),(32,9187514500331140153544),(33,123709554925713),(37,58830448975883),(40,7181131823),(41,1035946121862733938),(42,6936818041063652671602),(43,1013429225653477462),(44,247617327739705983947015208987),(45,76473708729631534552023155),(46,846779546564911218),(47,563016481593188412),(48,8486321995566747009083),(49,76473745564587181741637746),(50,3689785713939517292571),(51,59380809293866),(54,391845606865551379),(55,136351925108763),(56,54978735783953),(58,64986515114354248252702858),(59,6862733784307219431479),(63,36573695784003431335059490),(64,79724190720046),(65,7932937721842857205875),(66,16644890810),(67,117659959230615),(68,9039958564886335610967),(69,1053968771003842574),(70,7248633891),(71,1842002486446235662),(73,1121517267923894353),(74,517970588104056854),(75,1053942376081055770),(77,139103321661585),(78,56631425966121),(79,6789226074074258546785),(82,8486470648441726771297),(85,15052993577442018517068),(86,116560246309013),(87,1117019163707097185),(88,9335174024612942643314),(90,1017931176080760946),(91,124255217016946),(94,8486470630299449475187),(95,788221203784802347),(96,563003285842878523),(98,123708548259985),(100,8338473319550704877655),(101,4969747492410194540301355496652940),(104,819708464602726425),(105,9187491979584224264337),(108,1425454),(109,76473745082632744527650841),(112,9335174018565024350322),(117,7718191139),(118,9335065914028267380889),(119,968367938397724810),(121,968391028141899890),(125,247615514129579599920585891850),(126,97318390079534),(127,224307083640913),(128,6899902034917157068915),(131,9150639029330941730906),(132,1139531666567405624),(135,2028481147634191950828891317288966),(136,9187491977934889467951),(137,842266599142613106),(138,6107619347),(139,7969808679346279465096),(143,579420924863652700973338943542),(145,1841990941238583302),(146,1892398),(149,100065222246415),(155,14942272559708702466054),(156,8301854572423850983478),(161,563003285842649114),(162,1013428677843878002),(164,8634112156672665083962),(165,8634112154473641828406),(166,968375087236817043),(167,1135043456009134108),(168,262473513650940997178052902941),(169,1053921483749376014),(170,6510305357),(171,1013425924434165875),(173,1049465171444301974),(174,1121515062860415035),(175,100617260679225),(176,745483),(177,1121499123834781831),(178,12482486299),(184,100616656707630),(189,9150269670931055558678),(194,6899911046515867697290),(196,3948067134974747607087),(197,1139547609688113266),(198,14905419600110310195234),(199,123705259122711),(200,95117554827398),(201,99515601338502),(202,517963990765748283),(204,121510263677074),(205,17833574498879822239064070),(207,14228750536),(208,194621209362531),(211,124258908258418),(215,117659958435863),(217,10846928735012546469894),(218,10847144907794660253702),(219,14362820694),(222,842273747042017394),(223,54978735783950),(225,824254950284402785),(226,1135033557250302054),(227,842269349062525062),(228,34456525915544701768908806),(229,534855082268629758326092873778),(234,9298212941231439978587),(235,4206321569051258929174),(236,16949685325883951595234815622439567394),(237,79724190687278),(238,76171514150199426742018163),(243,1139547609418842205),(247,264949393471234821048244518918),(249,1116994974383554617),(251,100609340956698),(252,963870386016706619),(253,10994520702001000833034),(255,10994736881380184383498),(256,102815948431406),(257,297138254189013385769539436578),(258,139103322218696),(261,9335065896985366503452),(262,1139547610359202005),(263,134704335569011),(264,6912925713),(265,1053959970750283802),(268,14362239077),(269,264948790447220592726694248454),(273,76171476869363772042919952),(275,563008783401017429),(276,8486340009964115378234),(277,134704738541683),(279,1139547609687761010),(280,102816485367922),(281,6899915544067912818842),(282,9187577553475373555912),(284,3154460710),(285,4427677998182557941794),(286,1490991),(287,6107389999),(293,123709823328401),(294,128652524994609),(297,134155586650226),(301,136904298930380),(303,4243233054552609906714),(305,2028387053914156230609478617219078),(308,6863013050369096867955),(313,282266651374322586110553833478),(314,1135043460572577885),(317,1121520016703488160),(319,842271545871089778),(321,102816619585650),(322,1837523630058856473),(323,102816350888050),(324,950361788171845811),(325,1103481976277581939),(326,136903762043084),(330,16617317566374991582866159095785865222),(333,116562393710707),(336,4746653367380378014365373456154739),(337,1139547610627350707),(338,15705358563),(339,9335065914029274144883),(340,563013182521401386),(341,12483526683),(342,15771402274),(343,32439351566361),(346,558512881361805409),(349,284756435538809090376894529542),(356,102816619323506),(358,139104933027954),(359,1013428677374443677),(361,68726658236513),(366,118211795902578),(370,517963990765748250),(371,9150638968851158327395),(374,123709286916241),(377,1139531660124684344),(378,134704335839346),(380,9298276034512546087018),(383,1121498023584948377),(384,136905641074802),(385,102158438020456770957393938),(386,136347495784523),(387,136351858475160),(388,842273747646120104),(389,6899906535768945041562),(393,307039356467338396004591910940),(394,1139513521673158810),(395,2150183024130998385228195511517224),(414,100617259810842),(415,9335174026811630264434),(416,450392402021449762),(417,9298280537014675341427),(419,112434676557185976996888658),(422,2515266397298923014271456770277404),(423,126453501706266),(425,34457595853724774448676870),(428,9187577553474769576146),(429,8486475167988299923571),(430,9335174021863626686578),(431,76171477238713925323776114),(433,9335174000970690699378),(434,1121499123901980838),(438,9187320822454533054599),(440,34760417793613067897724962),(441,15435751459),(443,6715177856012730974267),(446,123705595469969),(448,810742502202245275),(449,98967590625448),(450,1139534415212970144),(452,76170812655968332265775191),(454,98967590600871),(456,36573695829056470039060514),(458,12027736550504988753992),(459,12483526678),(461,1035946675981140177),(466,9334894774494520754291),(469,626472923849592661209804882034),(470,1017928977057505394),(474,1837528028575203412),(478,76473745587108476802629746),(479,117269752556264099083411545),(480,136349106503695),(481,1139534415615442966),(482,842273746773524594),(483,1139539363686424690),(487,282280555275775397087943393303),(488,569487178489055024874254925896),(489,58829979664395),(490,517972787127312410),(491,972895731240714355),(492,8264659317809341980698),(493,1121520013012082833),(495,15704219683),(496,6510190606),(497,136355213951096),(501,1139534964968824946),(505,1139547610090717298),(508,124259646742642),(510,123709487816849),(514,76471457997163812218822770),(517,8389402701),(519,123157785346075),(520,124259109585010),(526,1135044009322422387),(528,37783359595004040105656354),(530,8633895941007986835498),(531,66527702081584),(533,6107512851),(534,1139544861982556253),(537,118211527385203),(538,76171514150219770190430323),(540,12470404365078758055954),(541,12470512451469814947858),(542,37783175091530654948974638),(543,1099002568255373426),(545,247614305093047990154204168202),(546,8634112177563386011744),(547,1139544861915750605),(548,76472675608380615521681522),(550,2150183024433192946639856491315210),(556,1925146),(559,118210990121095),(561,1841990940500246534),(562,9298280537015010918515),(563,1121520564580032626),(566,247617327592114012010758553623),(568,1035927975759634514),(569,307039356319764441765379637276),(572,123157516845110),(574,6936818041062712983666),(575,1139547610090455154),(579,1747451636638908488),(582,1837523629186318408),(583,1035928528602734689),(586,9187514500331140194418),(587,2332739577934773662903074805891098),(588,1751918947952836614),(590,1139547610358931637),(591,134152365400178),(593,1769933346462318598),(594,11677687867),(595,297135835857889432578000748568),(596,9298276030114096889970),(597,15089796978749791723538),(598,2535598340524258100406781188079688),(599,8633621220331608563767),(602,1135035761441079388),(606,1099002566443196530),(607,1017931725836279922),(609,1824007879146037254),(611,1135007169776148528),(612,123707272380438),(613,846779546565165170),(615,138554169589835),(616,1135035763990986794),(618,212942008510136900825406062598),(628,1139547610761625714),(630,972895723186774042),(631,76473708729631534216478835),(632,5755947167478973161532),(635,8338874179505261527154),(636,17531121683048928624328710),(637,9150621011631749890144),(638,1121520564311597170),(641,1139547609687883890),(644,136354475212888),(646,1116961433104900151),(647,68723436609561),(648,136351656837180),(649,138550948626493),(650,9297676959546045972506),(651,1837537375564890209),(652,16616587303057544092882480982233595910),(654,15053106169082507141192),(655,1139547609419415666),(659,3691661007475349764659511394893834),(660,1751930493898776586),(667,2535600816404262902211482709942359),(670,194621209395299),(671,1139534962821079154),(672,1017931175476478066),(673,6863017558368448749683),(674,7785363769252576936051),(675,1859759),(676,15052993577442286829597),(682,309515236545922659105659748386),(683,247613398103517339262421909510),(687,1121530462131069129),(692,76171477238698530349047922),(693,623996740100554288130782445682),(694,6711271458),(695,1053942378027245622),(697,100065222516762),(698,851280397144834163),(699,6752256010983238492186),(706,842273747041992818),(707,9335174021863425343602),(708,102266795638811),(709,846779546565034098),(710,6899902032168378056819),(712,136355080093896),(713,128108541313192),(721,70124486732194071538966663),(723,563008783400542234),(724,884753),(725,517973337956999210),(730,1035891143462445098),(733,76166791184687772970967063),(735,70730646787462470421659686),(737,130307833036972),(738,47832514355250),(742,579425458483194323611368767535),(743,6912819207),(746,66526963761208),(751,120897157294488381219569714),(752,123157785280570),(758,27506235501955558878150674),(759,792727002435403815),(760,118207701319704),(761,116562393784435),(762,792727004046802990),(763,9187523506980638867513),(764,517972787932028935),(765,1035890592498507798),(771,7416487435122425118868),(773,2535548817784198423390266123894809),(774,138550948528218),(775,13724918087124272185396),(776,968376736504135827),(777,247603725700723652258024210438),(778,1135009372893577303),(780,123707272380444),(781,1117015867252981814),(782,37481165033586331208130647),(783,37783359595004040105648162),(784,8633724813569673363505),(785,702640713619922972),(786,436899747496935439),(787,17780452924772093471508899635946250250),(789,827440),(790,76473708689095835007508495),(791,626472621581073100175135129615),(796,67706561076262051099664438),(797,1346594981489491974),(798,15502893115),(799,1116994966062030896),(802,450392402021335062),(805,8120664119),(807,8120967255),(808,827489),(810,3959873565),(811,3154460707),(812,1842004686878818314),(814,12482723887),(815,76171477058551794662989883),(823,3959767069),(833,14647165183078376472610),(834,14794739135668052885538),(842,3186987),(846,2312442299146564760276648040136722),(853,3187015),(861,1135007169977983036),(872,409875400350056518),(875,517972787932651562),(877,1121523865060548665),(880,481941791085092944),(887,58829979664410),(945,1008886590141939808),(949,9298001285247925452954),(952,58830046847058),(962,1842027226665984034),(983,1116992773615460380),(1046,13429788191944845393964),(1051,6980165667),(1054,134704335314994),(1059,6107389974),(1062,1135035763991093344),(1063,458769),(1065,66528238952536),(1066,126456320278555),(1070,100617260548153),(1073,6107389966),(1074,463901001410535466),(1080,458799),(1086,66526963695664),(1088,66524144877606),(1091,118211527385238),(1095,8389091384),(1097,963850593868234838),(1098,8264992611671437213754),(1101,8389402715),(1108,1117015865104793657),(1109,1121496924475826326),(1119,8389001245),(1120,1035930179346415677),(1123,66527366266918),(1124,8389599285),(1126,123155772080155),(1130,515036255019335474890482483336),(1132,138553498763357),(1134,1035927975893524519),(1138,1117021357562339383),(1141,100616656593031),(1146,463924642386993199),(1147,8120623152),(1150,123709555384477),(1152,136351656902704),(1158,1425434),(1161,68726658138172),(1163,1035946125889290374),(1164,68726658039856),(1170,968376736571383955),(1174,1121523865061097589),(1175,101167352037399),(1179,1121530463070650568),(1182,247615514018863101733507317766),(1202,1121520016703504534),(1203,8389066781),(1206,68726658187338),(1207,50583642390587),(1216,213009),(1218,385050),(1223,59380540907593),(1229,180241),(1230,101708516966422),(1231,972895727078998030),(1233,5838921754),(1235,3154427918),(1236,794712),(1238,118761684860945),(1245,58829979664443),(1246,68725987041368),(1250,1035946675981140168),(1251,5838921742),(1252,66527366496326),(1259,3959881757),(1262,3691380761),(1264,118761685926023),(1269,1121520017039089872),(1272,130307229155533),(1283,68725987041360),(1286,1777761),(1288,794716),(1292,247615514129579599923404619791),(1296,5369315345),(1300,1121530461929537689),(1303,517963990832963654),(1307,15089999657227509891106),(1309,68726658039825),(1311,4026990639),(1316,68723436568618),(1318,1450044),(1322,50033617985565),(1325,68726658187355),(1329,1139544861848338609),(1331,68726658129949),(1339,1450040),(1341,1925166),(1343,8120967241),(1344,544999332492271641),(1349,134697892724818),(1351,517964540790104090),(1352,57128644878783260614418486),(1354,1237018),(1355,1548336),(1356,8389091376),(1357,247605539200129040543652315146),(1362,68727262240828),(1364,68726658236496),(1368,68726657990698),(1372,68727262240860),(1374,122106119917489475364913186),(1379,1013428126947156118),(1383,58830449516621),(1389,1135043461982617789),(1395,517972787127312443),(1398,136351656902713),(1413,119311374639250),(1416,103366643761299),(1425,130307833036971),(1426,8389091345),(1430,9335151502765642449052),(1434,517946396499173414),(1435,3691372569),(1436,29922832695026112912244742),(1439,563016481593163832),(1449,385046),(1452,491567),(1456,1171482),(1459,6510166030),(1460,56630687907854),(1468,121510397894802),(1469,1139544861848338604),(1470,1139544861848338603),(1474,968389380350853254),(1475,1035891142120103958),(1476,58829979648070),(1477,58829979648014),(1479,55919534564749182701256838),(1480,968374537145409671),(1492,58830046847002),(1494,74961665925842512922198041),(1497,517972787932479526),(1500,14295900304),(1501,1049465171511795922),(1504,65289927187896921448718471),(1515,468430991934283823),(1516,1035946121862627411),(1517,1135033558256771143),(1518,8486475169636828758150),(1520,1135035757280067610),(1525,1117021365884239977),(1526,1135035756072149085),(1529,968375087236792473),(1538,247606446115881703097323814922),(1540,66528238952504),(1541,819751347838361654),(1545,9298212906045457006618),(1552,136903225057464),(1555,968375087236792467),(1556,14027382798),(1560,1139513522210095258),(1562,810742502202212376),(1563,846779546028318867),(1565,10469466139),(1568,123152483745867),(1573,963872585039691799),(1574,117659959230487),(1578,463901001410535438),(1582,47832514355238),(1587,4026982425),(1596,138548129792015),(1602,491537),(1614,68726658187306),(1621,270248417060904986),(1624,91812912316438),(1625,1515567),(1626,792729753094307879),(1627,8301872591221211742263),(1638,14315123789751940120610),(1644,3691102215),(1647,8389091375),(1651,481918149437308975),(1654,168799994745461830155495944966730982686754),(1656,13724936101522781741108),(1659,53332421566489),(1662,828762946549137542),(1671,136904768684089),(1672,436899747497435195),(1674,12281315375),(1675,3959816239),(1678,123157785346095),(1680,117659958722583),(1682,53332421484570),(1683,10470252679),(1690,68727597391927),(1691,8120623151),(1693,68726658179120),(1694,1116994424628740273),(1700,58830382391325),(1705,9150620990736599302200),(1706,138550948364302),(1707,8389402653),(1727,842273747645841542),(1728,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2483903 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e412b825504c5 0x218c07180918682 0xa43d481690153 0x20443b9882b0fe6) (w 0xd4037801b010a 0x1c9404d87028053 0x1bbc3d240c38ff6 0x2eb426a40c78f36)) (q (w 0xc72081c42b0852 0xb64130836b017e 0x123c04f81c31722 0xd3c01681f6817f) (w 0xf3408189ba8217 0x11a43fe87e70ec2 0xbc40844103819e 0x26c17685f10a56))) (q (q (w 0x8c03c810b0206 0x2fc15283eb002a 0x5a4067816b00d6 0x6c159898501b2) (w 0xd40148459010a 0xb6417940bf80de 0x124c508809f09c2 0x26ec23580c88207)) (q (w 0xa943fe87fb0fce 0xbbc0d988c68193 0x30c084cc09071e 0x260403c84a30d1e) (w 0x35c159808506e6 0x5ac0b480df01ca 0x3241e3843f0bfa 0xa944c280d90206)))) (q (q (q (w 0x6dc0b480cf08b2 0xa400d8085017e 0x1fb205fc06f006a 0x19443b487a30722) (w 0x7431740c9856a 0xb406141038f3a 0x192c0b480d51302 0xb60b580230206)) (q (w 0xb40db89a30205 0x104c03b402d82d6 0x13dc21480c71376 0xa940b480cf00a6) (w 0x268c30d40778b2a 0x146c0648077036e 0x6c04280bf005a 0xb603780350052))) (q (q (w 0x1b1203bc09b15d9 0x113c05fc43b08c6 0x12d426789bb0856 0x36403c85c9104a) (w 0x218c00a8777130a 0xd423481690fea 0x30e016801b00de 0x42419a8cf11751)) (q (w 0x1ba434785770a7a 0x118c25181a30daa 0x2f6c03c88c71392 0x207c3fa8777130a) (w 0x30c0db80df0566 0x1fd443180150036 0xb40b480cf006a 0xa60378029010a))))) (q (q (q (q (w 0x30e3bb88150121 0xa43d587f510c6 0x1fd44318169002a 0xa601a806f005a) (w 0x118a016c23f14f5 0xd624785170022 0x1832037c65d14f5 0x12cc0b9853505da)) (q (w 0x1c7420780f501e6 0x1fa41b382f1006a 0x4d4098812d0eba 0x1924011806f0676) (w 0xa41f184590556 0xed201ac0850036 0x15ec3c286090c9a 0xb8c47b88c91aa6))) (q (q (w 0x1ee43aa87b50c96 0x3332064c5891a6a 0x23dc32585290692 0x23243da87550f2a) (w 0xbbc29341038052 0x131c4478d350636 0x261403c81030676 0x5ac0b488c90b2a)) (q (w 0x21401a83e30192 0x14da01ac0290c92 0x1ee41c782290af6 0xc5a064c1b70f6a) (w 0xbbc03f80e504e6 0x223c3f687e903ae 0x4d4098812d1532 0x16541b980c90676)))) (q (q (q (w 0xd446481b70036 0xacc01483e3010a 0x6c40e4407f88b2 0x268c62e85c50266) (w 0x1ee43d8879503e6 0x1a72064c01b010a 0x5a418c831b01be 0x34d417785890f3e)) (q (w 0x32419d84c7111e 0xd40db88c900fe 0xa4324801b07c6 0x95412b8a9a806b) (w 0x19742d7842700ce 0x23243dd87b90f6a 0x1fe3d881330f7e 0x10ac26f84eb017d))) (q (q (w 0x5403c83cd1752 0x1eec03f816902d6 0xa404287550f62 0x1fe234801b006a) (w 0x46408e803d0c19 0xf615584b302e6 0x27c008861301b1 0x3d401e840f091e)) (q (w 0xb6417582f10e3a 0x1d743f48a9906ce 0x4d4098812d0fe6 0xcec0fb833b0c92) (w 0xf6014808500fe 0x1f404fc46301fd 0x1b841e6822716d2 0x4bc09987550f6a)))))) (q (q (q (q (q (w 0x89c04f40ff8f62 0x1d543da86e102c2 0x3fc0b480df01ca 0x6dc3dc87b10f76) (w 0x39412a819a813f 0x1fb454c81d303ae 0x4d444788c90eba 0xcec0fb81350fe6)) (q (w 0x21401e81b7013e 0x6e01a80290036 0x139c4de848909d9 0x162409a850c807b) (w 0x2842f6879a813f 0x5a418c8cab0302 0x223c5768105013e 0xa4234807f0676))) (q (q (w 0x2324064407f8036 0x7431c40c98f7e 0x197c04f89a30f36 0xbe403f81b70192) (w 0xa432480350036 0x15442a786528037 0x207404a87f28053 0x2da450c8400806b)) (q (w 0x1f0203fc38f09be 0x27e37c87170136 0x9641268b890df9 0xf8428040c98bba) (w 0x196422981670d96 0x1fa429285230c8a 0x162409881350eba 0x95c1b540e582ca)))) (q (q (q (w 0x40e50387c081ff 0x1d7411d41058f62 0x347432e82510c7a 0x156c31485cb01b2) (w 0xb7c07f41098036 0x42e03e8cd881ff 0x4361348bd9036d 0x14a08cc2f70299)) (q (w 0xb4037405381ee 0x10ac0b08498805b 0x148c1e683bf0726 0x104c3dd85251712) (w 0x4763da87550f72 0xe8c1d0820d07ad 0x26ec4048284825b 0x26421485ed08c6))) (q (q (w 0x1e41ef80bd122e 0x211c43180cf002a 0x20c08e82b308d2 0x424016811d094a) (w 0x118c0558a2e825f 0x12400a80df0886 0x211c4318d2509c6 0x4ce09a8d11032a)) (q (w 0x1be21880eb00de 0x3ac03781330239 0x4bc0db84310432 0x1fa4156406f8212) (w 0x4b4239411d8eba 0x1b6a096c7e90fea 0x2aa4552888f0af2 0x51c096412f8676))))) (q (q (q (q (w 0x4b600d80830542 0x4b40db849107a1 0x1fbc29c8acf025e 0x114c2b680d9023a) (w 0x104c29285230912 0x1ec43f6875d0fd2 0x1be00d810900de 0x4b619f828d0315)) (q (w 0x104c423846d1351 0x139406088150eee 0x11ec16a412f9a22 0xef41f982fb0372) (w 0x8c08181338316 0x197437080d9036e 0x13f43dc84130f76 0x43c2f64103854a))) (q (q (w 0x1f442389a90856 0x25bc20184e500f2 0x133c40a87770826 0xacc099889b08d2) (w 0x8c08182a509fa 0x43e0818135121a 0x4bc09dc35d0315 0x43c0db8d1109c2)) (q (w 0x42401682a50206 0x1fd2016c06f0036 0x18a401181330c3e 0x1fa42b680d90f62) (w 0xa9427e87ef0eba 0x1522081c01b023a 0x37c18984910956 0xe3c4d485230c3e)))) (q (q (q (w 0x1fbc08181b70bf6 0x1d743f48413023a 0x1bc01687b10fda 0xb6084801b0c52) (w 0x1be016840f08b1 0x3641ec810d1375 0x1ecc0b48985019e 0x40e3fe840f0fce)) (q (w 0x1f44dd80a3017d 0x13ac423886302c2 0x4cc401833b1226 0x1f9c01184690ec2) (w 0x1e407d407d89fa 0xe3c5b486e10da2 0x14406c807d036e 0xa943fe8c410206))) (q (q (w 0x1d843fb87e700de 0x6c01687b30ff6 0x7b465a402d8212 0xd0428a82bd0492) (w 0x1ddc06c826b092e 0xf44c287ab102a 0x146431813500d6 0x129c10683a306b5)) (q (w 0x33c06a806f8902 0x114c0828169036e 0x55450889a30912 0x1e542f0841300ca) (w 0x18a43da87550f62 0x2641d1893c80fb 0xa6c1ad840101d6 0x121424083870852))))))) (q (q (q (q (q (q (w 0x19444d48489041a 0x4d431284e30826 0x33c00d859500a2 0x1464238863002a) (w 0x42c04880e502d5 0x1d743f484130f36 0x3ac14a40bf86ee 0xb944d4848b01be)) (q (w 0x540db82190862 0x211c431813500a2 0x42400d807d017e 0x1f02028c595005a) (w 0x281c291848903ce 0x37e3d884131352 0x50c00a80c30f55 0x30e09a884710c6))) (q (q (w 0x62a072c023025a 0x39c30a84790912 0x304688884709c2 0x39606f80e5036e) (w 0x33c6908091133d 0x149432280e30912 0x1d743f484130f36 0x6c02880df01ca)) (q (w 0x19440484051805a 0x54067811f07be 0x25c0db8863108e 0x15f40e540e5826a) (w 0x33c69080e7094e 0x14e42448453159e 0x148c135864501aa 0x104c3cd80bf0a4a)))) (q (q (q (w 0x3943f6875d0fd2 0x42400d862900fa 0x185203ec051005a 0x30468884e10276) (w 0xeac06140bf836e 0x2fc06f82a50046 0x1fd205fc0df054a 0x187c2708d210756)) (q (w 0x1e6c3f785230c8a 0x2fc3ae87e90826 0x144152807d01be 0xb4084801b0c52) (w 0x1e74054884680a3 0x1ecc3b087f70fce 0xdc2016c02d00a2 0xbec2a140518156))) (q (q (w 0x2a6524881e80fb 0x4c403d833704c5 0x3fc12f81bf16b2 0x24dc2148a8a8157) (w 0x15e42fb40bf938a 0x60c3b48b350aca 0x32743bb40c182fa 0x30e0bf81830eda)) (q (w 0x37e229860b094d 0x207a072c3011451 0x284207dc7ed007a 0x1672081c4630a3a) (w 0x1fa40818049008e 0x5ac2d7803d131e 0x5b400c88c6820b 0x722084c0e30362))))) (q (q (q (q (w 0x1ec16182c1051e 0x2d9a086c045035a 0x1e603c816b009a 0x4360b4810d02d9) (w 0x43e3dc80950f61 0x15e0c780e700ad 0x476508864f04e9 0x47e1df86ab0729)) (q (w 0x4be23f828907e5 0x1f0437c84151551 0x1fd420a8b888263 0x100209ac70b17b6) (w 0xf3452d855d082a 0x1ec43dd81310df2 0x82406c41318f82 0x50e0e080d88277))) (q (q (w 0x3620a3c1bb01b1 0x91406c414d840e 0x5be12e80d882cb 0x3620c3c24301b1) (w 0x151c06c41958482 0x40608080d88337 0x3620cecb8501b1 0x127c06c41a9971e)) (q (w 0x6ce5c880d88363 0x3620dccc0b01b1 0x15406c41bb986e 0x1d603a80d880ab) (w 0x3620c2c18501b1 0x8406c41c1854e 0x70e20280d88043 0x3620e3c1c701b1)))) (q (q (q (w 0x1f406c41c988fa 0x4ce09980d880fb 0x2eea041c08301b1 0x3663238643107a) (w 0x1462096c0230259 0xb0c036817f01d2 0x1132036c1ad10ca 0x1ee462a8865008e)) (q (w 0x1da467640e98eaa 0x3a4135833700da 0x2d6407f8871052e 0x18c281406d84a2) (w 0x2d64438833305b2 0x15442a585e680c7 0x1b74060868283cf 0x8841f2882d01d2))) (q (q (w 0x15e42ee85d90a9e 0x94432482b30bee 0x2f5c40240c1852e 0x304013806d0a9a) (w 0xacc5ac80ff10e2 0x13a2060c6490c52 0x2d6403183330b7a 0x29ec2ca80c1025a)) (q (w 0x28431d40638036 0x540bf821703fe 0x2cd415e82c1008e 0x3060d68c5510ca) (w 0x2cd419a81a519d9 0x1ee43b4826b066e 0x3061288a3f0182 0x1be406a83fd072d)))))) (q (q (q (q (q (w 0x26b2096c649013e 0x4b6258812d082a 0x27a0d2c0e7021d 0x1d543da8b3700e2) (w 0x27e25880d880e3 0x21c403682d9004e 0x192431485950566 0x1c4135801b03ce)) (q (w 0x36653d80630c92 0x2d6407f82db01d1 0x3a63da887104a2 0x111c12d8cb30a3d) (w 0x18c53d80d9059a 0x15e449640638036 0xe1c21485670bd2 0xb0c06784850902))) (q (q (w 0x6b406cc0270972 0xb6440f806d0e5a 0xacc4388cdf166e 0x7c613581e70c52) (w 0x10d20bac17507b5 0x12c413d852f083a 0x9640bb86f883e7 0x144c63383690e2e)) (q (w 0x6940134177996e 0x18c159817703e6 0x1c2a0f9c01b005a 0x1d2c02b82590086) (w 0x1ddc32a86450682 0x7cc13581e7087a 0x10e01680630b2a 0x7c20f9c3db0df1)))) (q (q (q (w 0x6c02180e900c6 0xa432240438b2a 0xc5c15b81810676 0x223c54c81d305b6) (w 0x9a074c33b0052 0xacc0738057028a 0xe5c4cd81f280af 0x10c031817700ae)) (q (w 0x2420a2c01b005a 0x1ddc40a8d550216 0x514031859501d2 0x5cc2898b588123) (w 0x15e5a9818f00ae 0x10c031802d0122 0x1cb417082ae8087 0x10e2e3804280c7))) (q (q (w 0xcd40e7817d03b1 0xd9c1b58b35066e 0x2062048c26b03ce 0x3a63fe8823056a) (w 0x9a030c0611039 0xacc00d81a5025a 0xd14602412d805a 0xb6c12a8a9a828b)) (q (w 0x13c0a2836706d2 0x4b43e082a912da 0x1ee40a487bb01fe 0x63a027c0430f6a) (w 0x19143a2824d06fa 0x6ba096c6550682 0x18416c8645013e 0xacc0c185390122))))) (q (q (q (q (w 0x199a030c26b03ce 0x100c27085d3152e 0xc402580471752 0x179c22884370bfa) (w 0x16cc2d686d70bd6 0xc61e685990b62 0x4b2025c4b106b1 0xdcc32240918eda)) (q (w 0x79c159802701ce 0x17f400d804b04d6 0x1842f585e70852 0x13c13581e70122) (w 0x177a025c043005a 0x17e40f7868504da 0xb6c4d38239042e 0x6b42bd857f16b2))) (q (q (w 0x5242e687bb10e2 0xacc3aa87b50f72 0x362027c04b0086 0x1c9c03681ad05b2) (w 0x79c15988190182 0x10c025804f04d6 0x34dc59b88230c52 0x2cd2030c0430096)) (q (w 0x339c0d6818906c2 0x4dc46e406d84d6 0x3fc11c818d0356 0x339c32b8335066e) (w 0x79c03081f504be 0x12c159804f04d6 0xffc4d3404f8c92 0x1f040d688f512da)))) (q (q (q (w 0x10c3dc81490f76 0xbe2030c04f0096 0x12c02182b303e2 0x2a2048c061009e) (w 0x24413581f500da 0x12e025804f00c2 0x144c489404f824a 0x1be417684e10a0a)) (q (w 0x5dc2d4827b0a5e 0x1eec3e085af0962 0x2092030c01b0086 0x79c0618cdf0156) (w 0x1c4027406d84d6 0x5fc32b4071805a 0xcdc0558cec8123 0x3fc4388b5905b6))) (q (q (w 0x9ac0f386490c52 0x2142ad864900e2 0x12e02780910096 0x12c036865d009d) (w 0x80a025c043009e 0xa8c097404f8692 0x12c02182b308fe 0x1c600d819b00db)) (q (w 0x131401380db0e2d 0xa9405884890962 0x1154307408580da 0x2aa204fcab90a42) (w 0x155420c8525075e 0xd1451b86e9013e 0x1ecc00d86290842 0x4c204fc7b50eaa)))))))) (q (q (q (q (q (q (q (w 0x2a63dc804307fa 0x2a6c2ce83cd03ad 0x39c4e389a3008a 0x16bc3dc80a9004e) (w 0xd1415980ff013e 0x18a421083490a26 0x12c3da87550036 0x1c43e080430f76)) (q (w 0x268c02681448153 0x684013896d0b36 0x16bc054855b00c2 0x28dc36a82b3013e) (w 0x12c00d86290842 0x3fc3aa87b50f76 0x13603887c10086 0x18602682510c7d))) (q (q (w 0x1c5c1b180e51659 0x2d644ee82d90666 0x184166825110e2 0x1462030c04d0096) (w 0xb6c16f807b01ba 0x2d640df81ad021a 0x1ed43aa87b910e2 0xb6c027407b84a2)) (q (w 0x34dc128887116b2 0x12b4290404f8ab6 0x106420b82df0aaa 0x94448c887116b2) (w 0x1843e085af1a6e 0x1ed43aa804b0f66 0x18602680430f76 0xacc69b80850f7d)))) (q (q (q (w 0x18402680430096 0x16bc027807a80c3 0x12c02680610f82 0x13602187bb0eaa) (w 0x8c0ae8615004d 0x13140b9852f09c2 0x1cfc397861e809f 0x1954027874b0e8a)) (q (w 0xb4026804b0566 0x10c038801b0c52 0x1c9c387861e809f 0x18c19d850f0052) (w 0x1c400d8629009e 0xa6021804b009a 0x13638584cf1441 0xa9405884b10221))) (q (q (w 0xb402582b300da 0x15c00d80290086 0xa601680290096 0x2a6200fc09d003d) (w 0x542021c825049a 0xd9c10a8257051e 0xce433783690632 0x2de40c5404b824e)) (q (w 0x281c3cd404f9616 0x36045c340578f56 0xd60bd838f006a 0x275c19c8539003d) (w 0x1e8c399804b024e 0x1e543a8879f003a 0x12c3a2401f8052 0x16fc5d9850b1012))))) (q (q (q (q (w 0xecc0d18a7b13d6 0x11041ad8343070e 0x56c05e84850a8a 0x20c258807d12ca) (w 0x186016801b003e 0x23f40ab8bbb0685 0xb4258839707fa 0xe6c1e189ea80c7)) (q (w 0x3dc031820d0536 0x12c400f8061019e 0x2302030c02d0036 0x26040fb870307fa) (w 0x7c03088550f72 0x77416a4061805a 0x1be417e809b1156 0x43c10880cf1896))) (q (q (w 0x26c3864063836e 0x35c0fb85130672 0xb40ba83971876 0x6dc016801f00db) (w 0x1c12038c01b00c2 0x29ec10886fd15ce 0xb400f806300e2 0x18e00d8061036e)) (q (w 0x1ee442a806d069d 0x7c03081b700c6 0x34a00fc01b005a 0x4e2030c4950046) (w 0x1840fc804b0b4e 0x1ccc19c8c850dee 0x743cd801b0b12 0xb401487950f3e)))) (q (q (q (w 0x28ec3dd4029803e 0x26ec382404b8df2 0x10a40258b250dfa 0x27ac049804d0736) (w 0x12c401180610266 0xb453d82a509fa 0x1fa025c029003e 0xf3437082ab081a)) (q (w 0x1ed43d887bb02ea 0x1b4014404d8eaa 0x18e1e385868053 0x12c0db80290099) (w 0xa6016801b14f6 0x4d459287010c3d 0xa409880430186 0x18a402581b700c6))) (q (q (w 0xb400d8a7b054a 0x187c40f4029803e 0x29ec152881900c6 0x201400d804b0c52) (w 0xb401487b90ed2 0x18ac2b6401b803e 0x345a00fc09104a2 0x49400d865d04a2)) (q (w 0x50c16a401b803e 0x123c3b1401f81e2 0x1c7404a87248053 0x20945ed8bb2805b) (w 0xc3400d4043903e 0xffc04785488097 0x1d443c2404d9422 0xb8c175887d0a92)))))) (q (q (q (q (q (w 0xaa4415406d94fe 0x239459f4071903a 0x1e94411882517d6 0x1eac3bb804c80f7) (w 0xaa42cf89c90a9e 0x13653f85390b56 0x1360268d57103d 0x1f63fd884d0b55)) (q (w 0x1ff203fc05f0d75 0x9dc00d407d80fa 0x21613e801a8107 0x6a047c2310035) (w 0x4ec00d409186a2 0x27613f801a8127 0x6a04fc3250035 0x4fc00d40a98642))) (q (q (w 0x2c609e801a8157 0x6a060c3290035 0xcbc00d40c3865a 0x35e195801a81a7) (w 0x6a06cc3570035 0x12c0fd40db8662 0x3c6141801a81cb 0x6a07bc2010035)) (q (w 0xa1c00d410d829a 0x446140801a821f 0x6a093c31f0035 0xc8c00d412d86aa) (w 0x4c60258894825f 0x6a099c3ad0035 0x112400d4135878a 0x4e6548801a826f)))) (q (q (q (w 0x6a089c1130035 0x119c00d413b9622 0x406080801a827b 0x6a09fc04b09f1) (w 0xc2c00d41498612 0x54625e801a829b 0x6a0adc4cb0035 0x6ec00d415d9862)) (q (w 0x5ee025834c82ef 0x6a0bfc9250035 0x15ac00d41838ad2 0x17602e801a8313) (w 0x6a02ac0550035 0x184400d41a18ed6 0x6ae2c2801a834b 0x6a0c2c1850035))) (q (q (w 0xd9400d41ad8b16 0xbe017801a835f 0x6a0dbc2330035 0xe9400d41bb8b1a) (w 0xee01d801a837f 0x6a0e7c4bf0035 0x70400d40b5816a 0x86010801a8383)) (q (w 0x6a0e1c1c30035 0x72400d41c7838e 0x74e6bf801a8393 0x6a0ebc36d0035) (w 0x58c00d40ed81da 0x6f60de801a82c7 0x6a0ecc04b06a5 0x1c00d41ef862a))))) (q (q (q (q (w 0x6e164801a800f 0x5120f8c04b0435 0x12c01841458096 0x85410b83688063) (w 0x28c0a585ea8097 0x4fa050c0dd0142 0x11c09f404b8096 0x208c558882a8147)) (q (w 0x11fc0938b7a827f 0x1ac2f7414b859a 0x7ce07389c70586 0x17d2003c12d000d) (w 0x6ba0facb6114ee 0x6ba0fbc2fb02e2 0x22a41b341af83ba 0x7e6173881c83bb))) (q (q (w 0x5fe0d281b702fd 0x302007c029001d 0x21427740298666 0x71a0d2c127010b) (w 0x1fca042c0f7010a 0x19442098a1100da 0x7741b387af1a92 0x1924074833301b2)) (q (w 0x1b404280d680db 0xa2c5be408594f6 0x1b406b8085000a 0x1b4061408594f6) (w 0x207a036ca7b010a 0xf9c2d784730dae 0x284453f85b50936 0x21603881e71352)))) (q (q (q (w 0x16cc3d580ff02f5 0x21414881810b5e 0x153c038804d00fe 0x1f4026c07b0b6a) (w 0x1f60368a7b03da 0x1fc042c3330185 0x29ec03d802100ff 0x1e6a036c06d00fa)) (q (w 0xccc508864b0272 0x124c4f0800880fb 0x2df417a89a90912 0xa9403e81c901ae) (w 0x5a2004c06d0126 0x1e40328a110c4e 0x1dcc3d485090fe6 0x192407480091022))) (q (q (w 0xa7459c40098126 0x4240b0842b01fe 0x1fec400879d03ba 0x167c2d984fb0273) (w 0x1ff43f38c4100ce 0x260f680930012 0x24061807d0041 0x24061833303ba)) (q (w 0x49c56d81b08013 0x1fd403c810280cf 0xf742ab41038fd2 0x40c0cf84af07a6) (w 0x33c06e84850732 0xafc0be84890936 0x4417188810baa 0x15a081ca7f0ca2))))))) (q (q (q (q (q (q (w 0xc1441140578826 0x98402b8103027e 0x10a416e806701ae 0x9c0e781c706be) (w 0xa940f6806d023a 0x15a036c0090126 0xccc01080090c96 0x1342036c06d0186)) (q (w 0x772081c1ed0126 0x1b408180c30666 0x1b5c3cd40098012 0x17f4216406d8f46) (w 0x17442e986330a46 0x40e47b82e30b5a 0x40c40e86d70fe5 0x192407485b500da))) (q (q (w 0x7b4049812f009a 0xa2c5bd417b8012 0x67e09d80c10303 0x7c20d8c1bf00fa) (w 0x5a407180790142 0x6c43d481f90fe6 0x5ec090864901d2 0x12a0bdc00914f6)) (q (w 0x5ac07180470142 0x5ec02b804d02d2 0x11e004812114f6 0x126c29483cb090d) (w 0x2342ce85d50092 0x12653f810305c6 0x37402482550145 0xf3a024c01511ee)))) (q (q (q (w 0x31c30e849b1a4a 0x1243d184790f36 0x1944324816902d6 0x1924074807d14fe) (w 0x284403c86268093 0x1ea428487f302d2 0x3a432880490ee6 0x48453d80470c92)) (q (w 0x16ec5f040478012 0x15ec41b81050fea 0x1260b480e301ba 0x1243b981051055) (w 0x1260b480e301ba 0x12441184af0fdd 0x15c08e802701f6 0x240908a7b008e))) (q (q (w 0x95409c81f08013 0x10ac1b5816109f6 0x1ff462081091152 0x1f9c3fd88010f3a) (w 0x11ca004c00914f6 0x2fc1d1848d0246 0x14e42448453159e 0x1fbc4d4810b1422)) (q (w 0x1e6c3ae87e90fda 0x28441ef8058808f 0x12632884131352 0x11e53d8649008e) (w 0x1b042298439068d 0x26a450885390dc6 0x1fbc03c85290002 0x2843cd875d0fda))))) (q (q (q (q (w 0x138c244806e8003 0x11a431486251352 0x34940b480cf02d6 0x354068404d8ca2) (w 0x5ac00a8001009a 0x18a4234804702d2 0x1fb2000ca7b0c92 0x3ac032404787a2)) (q (w 0x124424580470862 0x9c10c89a9012e 0x382000ca7b0002 0x13c011822f141a) (w 0x423f83f3021e 0x60048a7b054a 0x136240820d0be5 0x42c027c42b03e1))) (q (q (w 0x2094267853900f2 0x16653d87f5103e 0x854243869501c9 0x16bc69d84f3131e) (w 0x102c50880790552 0x1963f487ed0fde 0xf601e8a7b0091 0x10c44e383fb09b1)) (q (w 0x281c273803d004e 0x29ec02b805900ca 0x263c2bf80de807b 0x284420585af05a6) (w 0x1fb43f787f51352 0x194423486290eba 0x10ac24c83be80b3 0x26a40b0810b1422)))) (q (q (q (w 0x19443bb8825099e 0x17ea02cc0591136 0x9c4d180e70092 0xf453d805700b2) (w 0x4da000c0090002 0x48446684e10262 0xfcc21484df0ee2 0x108201ec7e70c92)) (q (w 0xf440184d1028a 0x42c21581f1088a 0x1ff407f8c4102c2 0x243148a7b054a) (w 0x1f9c3b087f70f3a 0x14e402740018002 0x58440f8825099e 0x122413081ca8013))) (q (q (w 0x14e42bd80a50366 0x1fcc3f681071352 0x10ac025403d815e 0x441e686d700f2) (w 0x124c08f404b815e 0x26a41e68a110826 0x12e3288a7f0096 0x7e41e68079009d)) (q (w 0xf405780110096 0x12e32480e9007b 0xf4027cbed1421 0xf653d80010096) (w 0x584025c5cf03e1 0x1ff42228c410856 0xf402bc7fb0fce 0x70c56d403d94f6)))))) (q (q (q (q (q (w 0x3c0e3805d037a 0x54420881b300a6 0xa9401e80f1016a 0x30d2007c00114f6) (w 0x64c0c882fd19ee 0xf60fb8cfd1126 0x1660b480cf0099 0x17607b81d7038d)) (q (w 0xbc0b4812101b5 0x8ac531402f819e 0x6140f785f5009a 0x58c0a1802b000e) (w 0x17401780bd0006 0x5da001ca7b03ee 0xc003c00d025a 0x12aa001c1f7093a))) (q (q (w 0xe3c04a8051022a 0x1fbc3ef841302aa 0x36328876d1032 0x26a42458491008d) (w 0x98401840478faa 0x2c09680c10063 0xc416b400b8a72 0x14e4005803d0286)) (q (w 0x1c02e802f0ca2 0x1e53d800d03ee 0x1c3ee804907a9 0xc24e800d008e) (w 0x1943fa400394f6 0x2e241c98008800f 0x1c29c841314b6 0x12407d400b809e)))) (q (q (q (w 0x1262005c0070016 0xefc21583df0032 0x2e240b08a111716 0x194420989a9079a) (w 0xc005800d000e 0xe000800f14f6 0x5841e685390095 0x29ec0018056800f)) (q (w 0xccc46c8c128007 0x6ac0ad81bd0242 0x4cc029842900ba 0x29ec152847f016a) (w 0x4007800301e2 0xe07b814a8003 0x13ba005cadb04a5 0x1dc1b3400d824e))) (q (q (w 0x35c007c3330a22 0x29ec0e381a50033 0x602018c0f70002 0xc400280190aea) (w 0x6607b800114f6 0x1fb43fa82a90fdd 0x16d436b81c48063 0x29ec0f6803100f6)) (q (w 0x1fc03d40198032 0x6400780c2807b 0x8453d803d0002 0x6e421240198032) (w 0x11e00781c8807b 0x3482024c08f02b9 0x12e0b689c70ade 0x32c18385a302f1))))) (q (q (q (q (w 0xfdc2598591070a 0x2c8c4f8837907e2 0x8c0078b7d0cca 0x12c013404d800a) (w 0xf0417185c48097 0x12e013804b0256 0x2bb462685c50991 0x1504130804b0136)) (q (w 0x51c002804d004e 0x404982a5008e 0x3dc00c80490706 0x23dc09f4047832a) (w 0x118c362830309ae 0x11dc022817d014e 0x39c4d189c703b2 0x1ccc45f87aa808b))) (q (q (w 0x42c0ec4049803a 0x1044033404d81ce 0x1e6c01e87aa809f 0x72404e804e807b) (w 0x49c005404f821a 0x2b1c614852a80a3 0x5b4067818f0966 0xd3c2bd80c880a7)) (q (w 0x102416c82bf02ce 0x14ac1e0838703d6 0x3bc56380390b22 0xe622f84b30496) (w 0xe4576818f057d 0x24c086800100a6 0x35c130803d028e 0xd7c16e805100aa)))) (q (q (q (w 0x11c02781ed0046 0xe600c8093054a 0x2bb40f580c50b21 0x17141c1803705b2) (w 0x1504130808f0096 0xa9407b804d0346 0xf401380050126 0x64000804f0072)) (q (w 0x24c02382a503da 0xde54b81c8800b 0x2f0408d81730159 0x77c48084b301de) (w 0x14402a80d703c2 0x924086835f05ba 0xdac16d8abc8073 0x2f6c26180ff06d2))) (q (q (w 0x11431585fb02fa 0x9c07389a3009a 0x12401b80110072 0x402380050492) (w 0x24c15281ed0032 0x34840948618800b 0x9c0b6816b138e 0x1ccc53387aa8033)) (q (w 0xde3cd801d0f4a 0x30c19980010c96 0x840008a7b001e 0x1c0a002c0050186) (w 0xe663c87050552 0x1e9201ec0b9041d 0x65c01f404580da 0x13bc04d82b1007a))))))))) (q (q (q (q (q (q (w 0xf62598b7b00b6 0xff40628d2717b9 0x260401c803f8966 0x25c013816b007a) (w 0x5a4022818f019e 0x24c07b812f0242 0xf6002800103da 0x11e199864b0781)) (q (w 0x7040cf800f0001 0x12653d803d0002 0x11c09d81570901 0x33c0c784b3007e) (w 0xdc0b4816b004e 0x140908001012e 0xf60248a7b007a 0x9407681170951))) (q (q (w 0x63c2598ac702e6 0x71c00e8169019e 0x43409081cf0282 0x26c01b4025813e) (w 0x15cc0b489a3189a 0x4012803f804e 0x1409082a5007a 0x3c060402594f6)) (q (w 0x745408012801f 0x120469384890966 0x198c2fe82f5033a 0x8c316800f0152) (w 0x4840b480cf02d6 0x2e00580c0801f 0x6a2023c1730a5d 0x3341d086071a7a)))) (q (q (q (w 0x2c04780471a4e 0x63c2598ac701e6 0x33c035800f006e 0x484000816902d6) (w 0x73c0118025000a 0xfc01e8a7b054a 0x4002812114f6 0x4ac65885f4800b)) (q (w 0xdc0c7816d00d6 0x5ac0c7812a801f 0x9601f806102d2 0x12242588471004d) (w 0x10cc1ad839a807b 0x1a417f88d4808f 0xedc1dc850b0c8e 0x1044f5827b06f2))) (q (q (w 0x5940ca83d7008e 0x1260e084b1041a 0x12e06b808916f5 0x96404d8a550df9) (w 0x319c1b4802d0416 0x39c025833301b2 0x7b40228049004e 0x40e08a7b000a)) (q (w 0x7cc264402d8202 0xfc00c824902ce 0xccc4b2802706d2 0x30c13080b30176) (w 0x1401681bb01b6 0x8d2016ca7b0002 0x10cc1cd804708ba 0xedc1eb40458962))))) (q (q (q (q (w 0x1044f5837b08ca 0x2062020c4b1008a 0x11601880950712 0x9841998a4d03e5) (w 0x1140f680db0186 0x104013803701ce 0x29ec0008005005a 0x4842588058805b)) (q (w 0x29ec0028001007e 0xfa01bc02d0242 0xb409080370082 0xb6002800114f6) (w 0xf1c0c581130331 0x66c53d800307e6 0x5cc63380128007 0x4e06b81a10666))) (q (q (w 0x7201bc55f0469 0xdc17a81a10026 0x8c29789eb0736 0x107c18089368027) (w 0x18841b4401d85da 0x10a4199847717b6 0x71a01bc1a701ae 0x78c043800f0066)) (q (w 0x164c0f48173073e 0x1a440da86231842 0x5c16c84c30c8e 0xafc0d1817d03a2) (w 0xdc130810f0586 0x745dc843f0bfa 0x2954035852f0a56 0xfc0b384c90bf6)))) (q (q (q (w 0xc00980270032 0xb40cd813d14f6 0x3082007c001000a 0xdc2118261133a) (w 0x10fc2fe801d07de 0x2ae43a2401787f2 0x343c15f401d8e96 0xdc02a82610b1e)) (q (w 0x740ba82cf02b2 0x10fc2fe80170a66 0x295400784e107f2 0xfc0b384c90bf6) (w 0x4f400980270032 0xb40018a7b0336 0x1c9a001c001000a 0x134c15f8ab905c2))) (q (q (w 0xfc26485fb04c2 0x11d42148bdb034e 0x10fc62685fd007a 0x12ec262802700c6) (w 0xe82007c4890962 0x121444381731a4e 0x8c067852f13d6 0x48401f802502d2)) (q (w 0x29ec0cd800f0006 0xe0008005005a 0x2a3c17283cd03a9 0xbc45f985f0800b) (w 0x34c199836705b2 0x4e0a480da801f 0x36041800d01e1 0x5c400bc15f06cd)))))) (q (q (q (q (q (w 0x57419983830033 0x29ec001800d01ae 0xe40a9400d81ee 0xcc0a7838707fa) (w 0xb640f28967109e 0x3e40048149030a 0x440a1802b0366 0xc53d80310002)) (q (w 0x740bf81c6803b 0x3408680f703da 0x1044028401d8006 0xc00e80f1035a) (w 0x760068a7b054a 0x35c1998187002d 0x88c37d40178006 0x1cc20a808a8047))) (q (q (w 0x1f7c02f87e2804b 0xb640c280cf006a 0xc15280b506ce 0x84c2d785b4804f) (w 0xd141a4818d0986 0x8641ef8009004e 0x29ec1528003016a 0x74c0e6801111d6)) (q (w 0x2d401880170292 0x3dc086800d003a 0xc53d82a503da 0x1ac52685f4801b) (w 0xb54067833302da 0x5c4199836705b2 0xec06180db0292 0x46001800d0002)))) (q (q (q (w 0x17c400f80f50179 0xd9a00bc2d905e2 0x44400b801d810a 0x3e0d58021001e) (w 0x53427880430fc9 0xccc0d581a302e2 0x3f40a440178186 0x2040e9401f82de)) (q (w 0x7c00b85f503b6 0x36c13080250046 0x84008800f020e 0x428d800d0356) (w 0x1f72006c00314f6 0x11401887df000e 0x127408c82d1019e 0x52404c801b05ee))) (q (q (w 0x7b407b805d0706 0x1e00181f714f6 0x72007c03b0025 0x3c06d81af05b2) (w 0x340fb80070356 0x33f2006c0030002 0xaea007c1b3184e 0x137426d83a30eb2)) (q (w 0x462708205151e 0x208c40c848910a5 0x16b42e185b513e2 0x5ac00a81688027) (w 0x4c3328011002b 0x16c00781070432 0x27c08681ed0242 0x29ec5bd85fd0006))))) (q (q (q (q (w 0x4006812f01ee 0x2d40c38074801f 0x29ec1528003001e 0x3e006809f021a) (w 0x13c2008c0711045 0xb5a009c14f0696 0x4c05881c70286 0x5a400a80cf0012)) (q (w 0x7b409080310022 0x29ec001800d013e 0x2dc0c44011801e 0xc00780110306) (w 0x340868a7b054a 0x20c05484ee801f 0x36400c83808023 0x4406083330122))) (q (q (w 0xec53d800f001a 0x4d2008c0010006 0x5c41c64013952a 0xec008853f0026) (w 0x3409082a50002 0xcf2008ca7b0006 0x3c00681210052 0x24bc0b440138006)) (q (w 0x50c00bc1f505b2 0x142d387de8033 0x53c05e81070012 0x33c00c81d30156) (w 0x3c0908169002a 0x44009800d0222 0x2a002c00314f6 0x4400280f10822)))) (q (q (w 0x3c53d82a50006 0x2172003c007000b 0x1c1998367005e 0x1c0608003000a) (w 0x6bc16280168013 0x2407881490076 0x40068121000e 0x494001800503ee)) (w 0x3452001c23d0003 0x1800104a2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h32 h39 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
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
  have good : Claims4 f s2483903 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4139,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1051,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2968⟩,⟨Z329,Z1273,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨(R Z563 u79 79),Z1440,Z2354,Z3910⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2655,Z4023⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),(R (R Z2058 u103 103) u120 120),Z3004⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2240,Z3560⟩,⟨Z618,Z1479,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3932⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1795 u97 97) u103 103),(R u119 Z2727 119),Z4043⟩⟩,⟨⟨(R Z191 u66 66),(R u119 Z1159 119),Z2094,(R (R Z3119 u123 123) u128 128)⟩,⟨Z471,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2266,Z3703⟩,⟨(R (R Z666 u79 79) u109 109),Z1510,Z2525,Z3954⟩,⟨Z960,(R u98 Z1839 98),Z2799,Z4064⟩⟩,⟨⟨Z244,Z1235,(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z528,(R u32 Z1400 32),Z2329,Z3823⟩,⟨Z721,(R u32 Z1617 32),Z2610,Z3999⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),Z2920,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4143,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,Z2011,Z2977⟩,⟨Z363,Z1282,Z2223,Z3495⟩,⟨(R (R Z588 u16 16) u140 140),(R Z1445 u96 96),Z2370,Z3916⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1751 39),Z2671,Z4027⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),Z2064,Z3071⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),Z2250,Z3632⟩,⟨(R u15 Z622 15),(R (R Z1495 u95 95) u125 125),Z2479,Z3937⟩,⟨Z926,(R u34 Z1802 34),(R u119 Z2739 119),Z4048⟩⟩,⟨⟨(R u1 Z207 1),Z1182,(R (R Z2115 u97 97) u109 109),Z3177⟩,⟨Z498,Z1375,Z2270,Z3745⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1515 32),Z2541,Z3959⟩,⟨Z966,(R u39 Z1854 39),(R u127 (R u119 Z2847 119) 127),Z4088⟩⟩,⟨⟨(R Z298 u66 66),Z1247,Z2170,(R Z3229 u128 128)⟩,⟨Z532,(R u32 Z1406 32),Z2333,Z3849⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4005⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,Z1074,(R u56 (R u39 Z2017 39) 56),Z2990⟩,⟨Z402,(R u18 Z1293 18),Z2228,Z3505⟩,⟨Z606,Z1453,(R Z2376 u109 109),Z3921⟩,⟨(R u82 Z902 82),(R u39 Z1764 39),(R Z2694 u120 120),Z4032⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),Z2076,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2255,Z3639⟩,⟨(R u15 Z632 15),(R (R Z1499 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3943⟩,⟨Z937,(R Z1824 u164 164),(R u56 Z2756 56),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u56 (R u32 Z1191 32) 56),(R u34 Z2125 34),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z513 15),(R (R Z1390 u95 95) u123 123),Z2281,Z3771⟩,⟨Z703,Z1533,(R u34 (R u18 Z2561 18) 34),Z3983⟩,⟨(R u18 Z972 18),(R u39 Z1868 39),(R u56 Z2872 56),Z4099⟩⟩,⟨⟨(R u15 Z308 15),Z1256,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3323⟩,⟨Z546,(R u32 Z1413 32),Z2339,Z3895⟩,⟨Z814,(R u34 (R u1 Z1668 1) 34),(R u119 Z2632 119),Z4012⟩,⟨Z1032,(R u98 Z1943 98),Z2948,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4153,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1082 18),(R u56 Z2028 56),Z2995⟩,⟨Z406,(R u18 Z1303 18),Z2233,Z3524⟩,⟨Z614,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2380 u109 109),Z3926⟩,⟨(R u82 Z909 82),Z1781,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4039⟩⟩,⟨⟨Z175,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2086,Z3111⟩,⟨(R u65 Z450 65),Z1349,Z2259,Z3651⟩,⟨Z638,(R u32 Z1503 32),Z2499,Z3950⟩,⟨Z948,(R u98 Z1829 98),(R u56 Z2768 56),Z4059⟩⟩,⟨⟨(R u65 Z232 65),(R u56 (R u32 Z1202 32) 56),(R u98 Z2145 98),Z3220⟩,⟨Z521,Z1394,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3800⟩,⟨Z713,Z1545,(R u98 (R u82 Z2587 82) 98),Z3995⟩,⟨(R u18 Z985 18),(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1264,Z2198,Z3328⟩,⟨Z558,Z1428,Z2344,Z3902⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1735 98),Z2647,Z4016⟩,⟨Z1043,Z1955,(R (R Z2961 u123 123) u125 125),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4140,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2969⟩,⟨Z332,Z1274,(R Z2220 u123 123),Z3489⟩,⟨(R Z564 u79 79),(R Z1441 u96 96),Z2367,Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2656,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1103 82),(R (R Z2060 u103 103) u120 120),Z3015⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),Z2241,Z3561⟩,⟨(R u15 Z619 15),Z1481,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3933⟩,⟨Z917,Z1799,(R u119 Z2730 119),Z4044⟩⟩,⟨⟨Z194,(R u119 Z1168 119),Z2106,(R (R Z3120 u123 123) u128 128)⟩,⟨Z472,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2267,Z3704⟩,⟨(R (R Z667 u79 79) u109 109),(R u32 Z1512 32),(R Z2537 u97 97),Z3955⟩,⟨Z961,(R u98 Z1841 98),(R Z2802 u120 120),Z4081⟩⟩,⟨⟨Z275,Z1236,(R u98 Z2158 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z529 15),(R u32 Z1401 32),Z2330,Z3842⟩,⟨Z722,(R (R u32 (R (R Z1627 u16 16) u31 31) 32) u160 160),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4000⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z2922,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1069,(R u39 Z2013 39),Z2978⟩,⟨Z388,Z1285,Z2224,Z3496⟩,⟨(R (R Z590 u16 16) u140 140),(R Z1446 u96 96),Z2371,Z3917⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1752 39),Z2681,Z4028⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),Z2065,Z3085⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),Z2252,Z3633⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3938⟩,⟨Z934,(R u34 Z1810 34),(R Z2751 u125 125),Z4049⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1184 32),Z2117,Z3194⟩,⟨(R Z509 u66 66),Z1381,Z2271,Z3749⟩,⟨(R (R Z695 u16 16) u142 142),(R u32 Z1516 32),(R u34 (R u18 Z2551 18) 34),Z3960⟩,⟨Z967,(R u39 Z1855 39),(R u127 (R u119 Z2850 119) 127),Z4091⟩⟩,⟨⟨Z300,Z1248,Z2174,Z3317⟩,⟨Z536,(R u32 Z1407 32),Z2335,Z3854⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R u119 Z2621 119),Z4006⟩,⟨Z1021,(R u98 Z1936 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4150,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u56 (R u39 Z2019 39) 56),Z2991⟩,⟨Z403,(R u18 Z1296 18),Z2229,Z3506⟩,⟨Z607,Z1455,(R Z2377 u109 109),Z3922⟩,⟨(R u82 Z903 82),(R u39 Z1765 39),(R Z2696 u120 120),Z4033⟩⟩,⟨⟨Z139,Z1126,Z2077,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z446 65),Z1341,Z2256,Z3641⟩,⟨(R u15 Z633 15),Z1500,(R (R Z2486 u111 111) u128 128),Z3944⟩,⟨Z938,(R u98 Z1826 98),(R u56 Z2757 56),Z4056⟩⟩,⟨⟨(R u65 Z225 65),(R u56 Z1192 56),(R u34 Z2128 34),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z517 15),(R Z1391 u123 123),Z2283,Z3773⟩,⟨Z704,Z1534,(R u98 (R u82 Z2577 82) 98),Z3984⟩,⟨(R u18 Z981 18),Z1872,(R u56 Z2875 56),Z4101⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1259,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3324⟩,⟨Z547,Z1414,Z2341,Z3896⟩,⟨Z816,(R u34 (R u1 Z1669 1) 34),(R u119 Z2633 119),Z4013⟩,⟨Z1037,(R u98 Z1948 98),Z2958,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),(R u56 Z2031 56),Z2997⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),Z2235,Z3525⟩,⟨Z615,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2435,Z3929⟩,⟨(R u82 Z910 82),Z1782,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4040 u109 109)⟩⟩,⟨⟨Z184,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2088,Z3112⟩,⟨(R u65 Z452 65),Z1355,Z2261,Z3668⟩,⟨Z643,(R u32 Z1504 32),Z2511,(R Z3951 u109 109)⟩,⟨Z949,(R u98 Z1836 98),Z2778,Z4060⟩⟩,⟨⟨(R u65 Z233 65),Z1211,(R u98 Z2148 98),Z3221⟩,⟨Z522,(R u32 Z1395 32),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3810⟩,⟨Z716,Z1546,Z2594,Z3996⟩,⟨(R u82 Z998 82),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4117⟩⟩,⟨⟨(R u15 Z317 15),Z1265,Z2200,Z3422⟩,⟨(R Z559 u79 79),Z1429,Z2345,Z3907⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1736 98),(R u56 Z2652 56),Z4017⟩,⟨Z1044,(R u39 Z1962 39),(R (R Z2964 u123 123) u125 125),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2971⟩,⟨(R (R Z350 u79 79) u103 103),Z1277,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z565,(R Z1442 u96 96),Z2368,Z3913⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2664 56),Z4025⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4161,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),(R (R Z2061 u103 103) u120 120),Z3016⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),Z2242,Z3602⟩,⟨(R u15 Z620 15),Z1490,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3934⟩,⟨Z922,(R u34 Z1800 34),Z2732,Z4045⟩⟩,⟨⟨(R u1 Z205 1),(R u119 Z1171 119),(R (R Z2111 u97 97) u109 109),(R Z3121 u123 123)⟩,⟨Z486,Z1369,Z2268,Z3706⟩,⟨(R (R Z668 u79 79) u109 109),(R u32 Z1513 32),(R Z2538 u97 97),Z3956⟩,⟨Z963,Z1850,(R Z2805 u120 120),(R Z4083 u109 109)⟩⟩,⟨⟨Z287,Z1241,(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z530 15),Z1403,Z2331,Z3847⟩,⟨Z723,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4002⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,(R u56 (R u39 Z2014 39) 56),Z2981⟩,⟨Z400,Z1286,Z2226,Z3498⟩,⟨Z594,Z1447,Z2374,Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),Z1754,Z2682,Z4029⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),Z2067,Z3087⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),Z2253,Z3635⟩,⟨(R u15 Z630 15),(R (R Z1497 u95 95) u125 125),(R Z2483 u111 111),Z3939⟩,⟨Z935,(R u34 Z1811 34),Z2753,Z4051⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1187 32),(R u34 Z2119 34),Z3195⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),Z2273,Z3756⟩,⟨Z701,Z1525,(R u34 (R u18 Z2557 18) 34),Z3981⟩,⟨Z970,(R u39 Z1866 39),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4093⟩⟩,⟨⟨(R u15 Z302 15),Z1251,Z2179,Z3318⟩,⟨Z541,(R u32 Z1411 32),Z2336,Z3866⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1663 1) 34),Z2623,Z4007⟩,⟨Z1023,(R u98 Z1938 98),Z2946,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4151,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u56 (R u39 Z2021 39) 56),Z2992⟩,⟨Z404,(R u18 Z1297 18),Z2230,Z3517⟩,⟨Z612,Z1464,(R Z2378 u109 109),Z3923⟩,⟨(R u82 Z906 82),Z1770,Z2700,Z4034⟩⟩,⟨⟨Z172,Z1129,Z2080,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z447 65),Z1343,Z2257,Z3642⟩,⟨(R u15 Z634 15),(R u32 Z1501 32),(R Z2487 u128 128),Z3945⟩,⟨Z940,(R u98 Z1827 98),Z2762,Z4057⟩⟩,⟨⟨(R u65 Z227 65),(R u56 (R u32 Z1197 32) 56),(R u34 Z2131 34),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z518 15),(R (R Z1392 u95 95) u123 123),Z2285,Z3774⟩,⟨Z707,Z1535,(R u98 (R u82 Z2583 82) 98),Z3985⟩,⟨(R u18 Z982 18),Z1877,(R u56 Z2878 56),(R Z4114 u109 109)⟩⟩,⟨⟨(R u39 Z310 39),Z1260,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3325⟩,⟨Z548,Z1423,Z2342,Z3900⟩,⟨Z818,(R u34 Z1719 34),Z2636,Z4014⟩,⟨Z1038,(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125),(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),Z2052,Z2998⟩,⟨(R u1 Z414 1),(R u18 Z1306 18),Z2236,Z3553⟩,⟨Z616,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2446,(R Z3930 u109 109)⟩,⟨(R u82 Z912 82),Z1792,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4041⟩⟩,⟨⟨Z185,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2089,Z3113⟩,⟨Z455,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2262,Z3670⟩,⟨Z650,Z1507,Z2512,Z3952⟩,⟨Z951,(R u98 Z1837 98),Z2787,Z4062⟩⟩,⟨⟨(R u65 Z237 65),Z1214,(R u98 Z2151 98),Z3222⟩,⟨(R u15 Z524 15),Z1397,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3813⟩,⟨Z718,(R Z1547 u96 96),Z2597,(R Z3997 u109 109)⟩,⟨(R u82 Z1000 82),Z1905,(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4118⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1267,(R (R Z2217 u111 111) u123 123),Z3424⟩,⟨(R Z560 u79 79),Z1430,Z2349,(R Z3908 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R u56 Z2653 56),Z4018⟩,⟨Z1046,(R u39 Z1965 39),Z2965,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2972⟩,⟨(R (R Z351 u79 79) u103 103),Z1280,(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z579,(R Z1443 u96 96),Z2369,Z3915⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R u56 Z2665 56),Z4026⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4165,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1108 82),(R (R Z2062 u103 103) u120 120),Z3017⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),Z2247,Z3613⟩,⟨(R u15 Z621 15),(R Z1494 u95 95),Z2474,Z3935⟩,⟨Z924,(R u34 Z1801 34),Z2733,Z4047⟩⟩,⟨⟨(R u1 Z206 1),(R Z1176 u95 95),(R (R Z2112 u97 97) u109 109),(R (R Z3122 u123 123) u128 128)⟩,⟨Z497,Z1370,Z2269,Z3726⟩,⟨Z671,(R u32 Z1514 32),(R Z2539 u97 97),Z3958⟩,⟨Z964,Z1852,(R u127 (R u119 Z2843 119) 127),Z4085⟩⟩,⟨⟨Z288,Z1242,(R u98 Z2163 98),(R Z3228 u125 125)⟩,⟨(R u15 Z531 15),Z1404,Z2332,Z3848⟩,⟨(R u15 Z735 15),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4004⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4124 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4148,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1072,(R u39 Z2016 39),Z2989⟩,⟨Z401,(R u18 Z1290 18),Z2227,Z3500⟩,⟨Z597,Z1452,Z2375,Z3920⟩,⟨(R u82 Z901 82),(R u39 Z1763 39),Z2693,Z4031⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1120 82),Z2070,Z3091⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2254,Z3637⟩,⟨(R u15 Z631 15),(R Z1498 u125 125),(R (R Z2484 u111 111) u128 128),Z3941⟩,⟨Z936,(R u34 Z1813 34),(R u56 Z2755 56),Z4054⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1190 32),(R u34 Z2122 34),Z3197⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),Z2275,Z3765⟩,⟨Z702,Z1532,(R u34 (R u18 Z2560 18) 34),Z3982⟩,⟨(R u18 Z971 18),(R u39 Z1867 39),(R u56 Z2871 56),Z4097⟩⟩,⟨⟨(R u15 Z305 15),Z1254,Z2185,Z3319⟩,⟨Z542,(R u32 Z1412 32),Z2337,Z3868⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),(R u119 Z2626 119),Z4011⟩,⟨Z1027,(R u98 Z1942 98),Z2947,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4152,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R u56 Z2025 56),Z2994⟩,⟨Z405,(R u18 Z1299 18),Z2231,Z3521⟩,⟨Z613,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2379 u109 109),Z3924⟩,⟨(R u82 Z907 82),Z1780,Z2706,Z4036⟩⟩,⟨⟨Z173,Z1132,Z2083,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z449 65),Z1344,Z2258,Z3644⟩,⟨Z637,(R u32 Z1502 32),Z2488,Z3947⟩,⟨Z941,(R u98 Z1828 98),(R u56 Z2767 56),Z4058⟩⟩,⟨⟨(R u65 Z231 65),(R u56 (R u32 Z1200 32) 56),(R u34 Z2134 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z519 15),(R (R Z1393 u95 95) u123 123),Z2294,Z3799⟩,⟨Z710,Z1536,(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨(R u18 Z983 18),Z1888,(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4115⟩⟩,⟨⟨(R u15 Z314 15),Z1262,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3327⟩,⟨Z554,Z1424,Z2343,Z3901⟩,⟨Z821,(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z4015⟩,⟨Z1039,(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),Z2055,Z3003⟩,⟨(R u1 Z417 1),(R Z1311 u154 154),Z2239,Z3559⟩,⟨Z617,Z1478,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3931⟩,⟨(R u82 Z914 82),(R (R Z1793 u97 97) u103 103),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4042⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2093,(R (R Z3118 u123 123) u128 128)⟩,⟨Z469,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2265,Z3697⟩,⟨Z652,Z1509,Z2513,Z3953⟩,⟨Z952,(R u98 Z1838 98),Z2788,Z4063⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1230 u96 96) u120 120),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z525 15),(R u32 Z1399 32),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3817⟩,⟨Z720,(R Z1552 u96 96),Z2598,(R Z3998 u109 109)⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),Z2912,Z4119⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1268,(R Z2218 u111 111),Z3447⟩,⟨(R Z561 u79 79),Z1436,Z2351,Z3909⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u56 Z2654 56),Z4020⟩,⟨Z1048,(R u39 Z1971 39),Z2966,Z4138⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
