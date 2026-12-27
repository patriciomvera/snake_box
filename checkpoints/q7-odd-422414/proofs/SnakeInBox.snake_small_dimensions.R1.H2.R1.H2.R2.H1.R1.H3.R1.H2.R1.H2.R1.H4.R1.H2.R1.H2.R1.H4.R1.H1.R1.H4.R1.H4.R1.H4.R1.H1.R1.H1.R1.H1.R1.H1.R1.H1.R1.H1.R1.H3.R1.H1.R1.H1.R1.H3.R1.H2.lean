import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2575694 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 90068884532266470469812234) (lf 663569) (lf 68727329366077)) (node (lf 122891) (lf 797232803100295312) (lf 66526426865689) (lf 3309941)) (node (lf 118209782145159) (lf 1116998272919437480) (lf 1941733) (lf 1597603)) (node (lf 811043) (lf 6912925767) (lf 139104127393965) (lf 136352327729216))) (node (node (lf 2617434119) (lf 3288703019) (lf 133605092925651) (lf 3227907)) (node (lf 7674566190327676371080) (lf 133602945179827) (lf 6241804315) (lf 126453501706256)) (node (lf 1269787) (lf 12550815914) (lf 1071984270166999206) (lf 16912769148)) (node (lf 1876141) (lf 5973286921) (lf 1990771) (lf 16912449603))) (node (node (lf 110512261111943) (lf 26391433527310) (lf 14832836821) (lf 3309863)) (node (lf 12013723795) (lf 1482931) (lf 68725987057741) (lf 10201374744)) (node (lf 102265051635858) (lf 68723570810909) (lf 128108608430249) (lf 105565330604086)) (node (lf 127005338443943) (lf 112163810721930) (lf 68727597867123) (lf 16912449632))) (node (node (lf 13624270987) (lf 35737416622121) (lf 999917878962176198) (lf 3293509)) (node (lf 5838675991) (lf 12282405017) (lf 6510280784) (lf 10469769244)) (node (lf 213014) (lf 1728707) (lf 1071986469458690250) (lf 12483076154)) (node (lf 1384615) (lf 15906480269) (lf 139104933028021) (lf 136355146301546)))) (node (node (node (lf 1597575) (lf 102815948431499) (lf 14027423944) (lf 68727262117948)) (node (lf 3154239495) (lf 63225610018867) (lf 66526426767385) (lf 3219847)) (node (lf 963870386017198214) (lf 1116998272785121432) (lf 57731273482279) (lf 1335392)) (node (lf 1859747) (lf 127008023060679) (lf 16040943847) (lf 786499))) (node (node (lf 11208302727) (lf 7315267629) (lf 963886882651390098) (lf 3350935)) (node (lf 7674638256168252833928) (lf 102816619585683) (lf 6174687258) (lf 138548129792016)) (node (lf 237595) (lf 102816283967642) (lf 1071983720075411622) (lf 11677491246)) (node (lf 30239724216359) (lf 13490512009) (lf 63779392602162) (lf 15369683030))) (node (node (lf 1138699) (lf 131403519221931) (lf 16443416725) (lf 3309867)) (node (lf 14161436819) (lf 2007221) (lf 68725718491165) (lf 133051108442136)) (node (lf 51131384569883) (lf 4362567728) (lf 1117020815994978472) (lf 12214599734)) (node (lf 100617059360903) (lf 6241755211) (lf 68727597867093) (lf 15705350250))) (node (node (lf 86321394720907) (lf 3288719377) (lf 999917878962077846) (lf 3342663)) (node (lf 47832446984211) (lf 16711688375) (lf 106994141352965631956762658) (lf 133051376877596)) (node (lf 88521223381137) (lf 1679555) (lf 1071985919098699946) (lf 133053390143546)) (node (lf 15637815465) (lf 5033746447) (lf 2039929) (lf 138555109113976)))) (node (node (node (lf 1335443) (lf 129205167055019) (lf 5839167571) (lf 16980541676)) (node (lf 79174434898054) (lf 63225878470707) (lf 136903762043081) (lf 95667175669776)) (node (lf 119307280507029) (lf 33539064422427) (lf 57181517430822) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 963880284776317062) (lf 7315726417) (lf 15435874371))) (node (node (lf 13355835527) (lf 15906218155) (lf 7852433491) (lf 3178789)) (node (lf 5570224147) (lf 6863008549520194945170) (lf 6510321749) (lf 95667712540696)) (node (lf 3959644171) (lf 68723839311931) (lf 7047274537) (lf 11677769774)) (node (lf 56628540203047) (lf 1663051) (lf 134706483585203) (lf 136353804124246))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 48384350765126) (lf 3326259)) (node (lf 99516339658901) (lf 3691397142) (lf 121510263619740) (lf 10940022812)) (node (lf 121506572230797) (lf 12953460897) (lf 59380809351242) (lf 128655075131446)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 112434676543674628493180980) (lf 16644874360))) (node (node (lf 112711552966797) (lf 106114751783085) (lf 66526426882133) (lf 3318163)) (node (lf 47832446984199) (lf 12953493657) (lf 8929260084949279064226) (lf 11678277678)) (node (lf 88521156264080) (lf 1876169) (lf 7315742765) (lf 13087801408)) (node (lf 58827026571307) (lf 4966629390) (lf 8121122904) (lf 58827026571307)))) (node (node (node (lf 4764803079) (lf 8633859947400709554314) (lf 5839151123) (lf 1949918)) (node (lf 360314359609671688) (lf 92487031301390908245950482) (lf 136903761928345) (lf 13087408144)) (node (lf 14563877013) (lf 32989308600346) (lf 131407143526599) (lf 16241680498)) (node (lf 1417385) (lf 7047028807) (lf 7248609360) (lf 16241279043))) (node (node (lf 7305658333200028598407) (lf 1062946280693907596) (lf 14564368595) (lf 3309861)) (node (lf 10403094675) (lf 4094074931) (lf 8389369941) (lf 10201096216)) (node (lf 3959644171) (lf 35738221977629) (lf 8121032745) (lf 133052584837166)) (node (lf 88859811084653856798556166) (lf 614411) (lf 134156727763122) (lf 15435874400))) (node (node (lf 11476770955) (lf 1071952929991475342) (lf 122610110882003) (lf 3350935)) (node (lf 1237015) (lf 12282388631) (lf 53332555800657) (lf 105563585773596)) (node (lf 990878240020267148) (lf 680003) (lf 131407546245347) (lf 105565599039546)) (node (lf 1384489) (lf 14832771277) (lf 136905641320629) (lf 133056342933606))) (node (node (lf 3154255887) (lf 106114751783057) (lf 66526426882121) (lf 3309929)) (node (lf 100615582834823) (lf 16711688361) (lf 893029) (lf 12483584058)) (node (lf 1335331) (lf 1026937276964864194) (lf 110016824868412175078228012) (lf 15369502784)) (node (lf 58827026554891) (lf 6510223433) (lf 16712114393) (lf 58827026554891))))) (node (node (node (node (lf 1138823) (lf 102816082665643) (lf 6510223437) (lf 68726792364093)) (node (lf 3154239499) (lf 864788446778294416) (lf 66526963769417) (lf 3342709)) (node (lf 819738705199775878) (lf 1116998272919437464) (lf 2007269) (lf 14362001443)) (node (lf 1368227) (lf 5839052807) (lf 1135037413930598604) (lf 138551351017536))) (node (node (lf 4764917767) (lf 4094009387) (lf 118211795902611) (lf 3260675)) (node (lf 7674638247921714299016) (lf 102816485367955) (lf 6241738779) (lf 128652524994576)) (node (lf 1946378259) (lf 12550815898) (lf 8781695141208057757862) (lf 100067235512366)) (node (lf 1876149) (lf 14027399367) (lf 63228563054643) (lf 16913031292))) (node (node (lf 92919001391241) (lf 26391433494542) (lf 16443449557) (lf 3326247)) (node (lf 14161207443) (lf 12148170901) (lf 53332555702301) (lf 15369175064)) (node (lf 102265051635850) (lf 95509714816837451367415836) (lf 136904835670185) (lf 12214362166)) (node (lf 100616656707719) (lf 128656485138570) (lf 66528306159701) (lf 15435874405))) (node (node (lf 11476885643) (lf 3288719401) (lf 8191327264458147414166) (lf 3342661)) (node (lf 47832447000599) (lf 16711606453) (lf 1859683) (lf 10469810204)) (node (lf 213006) (lf 1859779) (lf 1071986469458690218) (lf 15369453626)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 9298276040563618513076) (lf 138554169589866)))) (node (node (node (lf 1204363) (lf 129205167038635) (lf 14027423888) (lf 68726725247036)) (node (lf 385039) (lf 32439150206995) (lf 103972048106303450790821912) (lf 83572547584016)) (node (lf 1253401) (lf 1531963) (lf 57731273252903) (lf 1335397)) (node (lf 434211) (lf 118210990497927) (lf 16040943791) (lf 1597536))) (node (node (lf 13355786375) (lf 7315365933) (lf 1089987672217763986) (lf 3326217)) (node (lf 1204243) (lf 133603213631667) (lf 6174621722) (lf 85772107743256)) (node (lf 3959660571) (lf 35738222026805) (lf 1908841) (lf 13087653934)) (node (lf 56628003282983) (lf 14564335817) (lf 63228495937586) (lf 126458199326806))) (node (node (lf 1812062219) (lf 97318524477583) (lf 1761367) (lf 3326251)) (node (lf 7748434236364146507923) (lf 1499191) (lf 139103053717661) (lf 136349643374616)) (node (lf 88521223397517) (lf 532540) (lf 1925227) (lf 12214640694)) (node (lf 127005875364007) (lf 6241787981) (lf 68727597867061) (lf 16241279077))) (node (node (lf 95118293049483) (lf 4362477613) (lf 999917328870719638) (lf 3162451)) (node (lf 3691175943) (lf 12282306713) (lf 106994141370980030466244642) (lf 136349911810076)) (node (lf 106113677893785) (lf 1745091) (lf 1941613) (lf 136351925076026)) (node (lf 1384585) (lf 5369315398) (lf 66528306077785) (lf 1384585)))) (node (node (node (lf 1597587) (lf 129204361715851) (lf 63227757764691) (lf 16980541660)) (node (lf 95667176464522) (lf 63225610002451) (lf 119311441666201) (lf 100065222246416)) (node (lf 10805780631) (lf 32439015923739) (lf 56631426072614) (lf 15704342563)) (node (lf 1384611) (lf 1035937878814244998) (lf 7315726385) (lf 15436636262))) (node (node (lf 11208417415) (lf 11879686285) (lf 6241853525) (lf 3195173)) (node (lf 3422773267) (lf 8929043885775664726162) (lf 6510321741) (lf 100065759117336)) (node (lf 221195) (lf 68723570860085) (lf 66527500755017) (lf 15369355310)) (node (lf 56628003266567) (lf 630859) (lf 133605898215603) (lf 138552827412566))) (node (node (lf 5033385995) (lf 1071953480082866342) (lf 48384350765078) (lf 3178813)) (node (lf 117108525703317) (lf 3691298838) (lf 138553297895580) (lf 95667980976156)) (node (lf 720662262378037388) (lf 12953452704) (lf 59380809351210) (lf 133053121708086)) (node (lf 8486322024707362447522) (lf 14832738507) (lf 112434676557187076642734132) (lf 16912449637))) (node (node (lf 918828892453707914) (lf 97318524526737) (lf 53332287348809) (lf 3162467)) (node (lf 84023517546404981246148614) (lf 16711688373) (lf 8929278099347788546210) (lf 12214255651)) (node (lf 105563922071704) (lf 1745101) (lf 68726792478765) (lf 117660629778496)) (node (lf 58827831877675) (lf 1712209) (lf 8121024600) (lf 58827831877675)))) (node (node (node (lf 1543626759) (lf 8633913990596238000266) (lf 63227757748243) (lf 3162371)) (node (lf 88520417992845) (lf 92487031319405306755432466) (lf 1117012018962530504) (lf 117657408552976)) (node (lf 10805780617) (lf 32438948806682) (lf 131407143526567) (lf 16643981347)) (node (lf 1482921) (lf 5973352521) (lf 7248609328) (lf 16241942642))) (node (node (lf 9740205152083657170950) (lf 1433647) (lf 14832804051) (lf 3326245)) (node (lf 12013707411) (lf 7852171315) (lf 8389369885) (lf 13087473688)) (node (lf 102814874558611) (lf 68723839311925) (lf 108807751456828358694338600) (lf 136351119769646)) (node (lf 88859811120682653817520134) (lf 7181262859) (lf 1099011914909499570) (lf 15704342624))) (node (node (lf 13624254603) (lf 1450033) (lf 122609976631495) (lf 3178821)) (node (lf 1677910035) (lf 100617327796375) (lf 53332488683600) (lf 10469531676)) (node (lf 990879889489035404) (lf 811075) (lf 131407546245291) (lf 13087752250)) (node (lf 3288670247) (lf 15906513101) (lf 139104664576213) (lf 136354877866086))) (node (node (lf 139279) (lf 106114751766673) (lf 66526426882073) (lf 3244397)) (node (lf 118207768879239) (lf 16711688345) (lf 958565) (lf 12885426211)) (node (lf 319523) (lf 1630279) (lf 139104127639757) (lf 126456722931776)) (node (lf 58827831861259) (lf 663625) (lf 16712016089) (lf 58827831861259))))) (node (node (node (node (lf 1204359) (lf 96218878664843) (lf 6510223433) (lf 68727262249052)) (node (lf 3154239495) (lf 1466419) (lf 53332287234073) (lf 3252619)) (node (lf 963853893275631750) (lf 1116992775226982552) (lf 1892455) (lf 14362632278)) (node (lf 1400995) (lf 6912794631) (lf 1067481769849749676) (lf 14362001475))) (node (node (lf 4765048839) (lf 7315234859) (lf 133605092909203) (lf 3293443)) (node (lf 7674638256168252850316) (lf 133603213615283) (lf 5570650139) (lf 133050571571216)) (node (lf 1946378251) (lf 12550750362) (lf 1044962122311188646) (lf 102266258800686)) (node (lf 1026919682631073954) (lf 14564270279) (lf 63779392733266) (lf 14362083414))) (node (node (lf 900812294115631238) (lf 25841342136334) (lf 16443482325) (lf 3162411)) (node (lf 12013756563) (lf 16443154611) (lf 68725987057693) (lf 126454038577176)) (node (lf 102264984453258) (lf 95509714830349899516968988) (lf 1117020816129425576) (lf 13087719478)) (node (lf 127005875314855) (lf 1679437) (lf 66528306159669) (lf 15436914790))) (node (node (lf 13624369291) (lf 35737416622097) (lf 999917878962176150) (lf 3162439)) (node (lf 3691175955) (lf 12953510057) (lf 63229100089443) (lf 126454307012636)) (node (lf 180238) (lf 11953940565911115726914) (lf 1071986469458493610) (lf 126456320278586)) (node (lf 1450153) (lf 5436432455) (lf 9150688575524852891828) (lf 136355683172466)))) (node (node (node (lf 1335435) (lf 129204227498123) (lf 14027391120) (lf 139104664527069)) (node (lf 96216999387275) (lf 63225878454323) (lf 136903762043093) (lf 85771570872336)) (node (lf 84122774184073) (lf 33539064487979) (lf 57181517660230) (lf 1876131)) (node (lf 368681) (lf 127008023044231) (lf 16040911023) (lf 1597541))) (node (node (lf 10134610055) (lf 11879686315) (lf 5973385299) (lf 3162391)) (node (lf 1812127763) (lf 133602945163411) (lf 5503533082) (lf 10200834072)) (node (lf 3959644179) (lf 35738222026797) (lf 8121032807) (lf 117659421818926)) (node (lf 56628540153895) (lf 15638143177) (lf 134706483716307) (lf 128657222615126))) (node (node (lf 2885804043) (lf 96218744414351) (lf 48934106587159) (lf 3277107)) (node (lf 46732801122323) (lf 30239992635415) (lf 139103053652125) (lf 138548666662936)) (node (lf 121506840682651) (lf 4362567728) (lf 59930565173323) (lf 15369420854)) (node (lf 127005338427527) (lf 7315529805) (lf 66528305913909) (lf 16242221170))) (node (node (lf 95118293082253) (lf 4362477609) (lf 1777753) (lf 3342675)) (node (lf 5838659591) (lf 16711606441) (lf 133606435250403) (lf 138548935098396)) (node (lf 106113677893777) (lf 1679561) (lf 8389501035) (lf 138550948364346)) (node (lf 1908905) (lf 5369315342) (lf 66528238960728) (lf 1908905)))) (node (node (node (lf 873787397950750854) (lf 129205167022219) (lf 7718215763) (lf 16980476124)) (node (lf 95667176464518) (lf 63225878437907) (lf 136903762043033) (lf 102264245534736)) (node (lf 10805780629) (lf 32989308665898) (lf 128108608643271) (lf 15704809578)) (node (lf 1417379) (lf 1646665) (lf 7315529777) (lf 15704342595))) (node (node (lf 13355901063) (lf 15906250925) (lf 7852466261) (lf 3227941)) (node (lf 5570256915) (lf 8929061900174174208146) (lf 8389402717) (lf 102264782405656)) (node (lf 483355) (lf 68723570860077) (lf 66527500754985) (lf 126455514972206)) (node (lf 56628540137479) (lf 7181279307) (lf 134156727894226) (lf 827488))) (node (node (lf 5033517067) (lf 1071953480082866318) (lf 48384350666774) (lf 3277117)) (node (lf 954862087250813074) (lf 30239925518358) (lf 138553297830044) (lf 100066027552796)) (node (lf 990879889489084564) (lf 581699) (lf 59380809154602) (lf 136351656640566)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 139104933028083) (lf 16913309820))) (node (node (lf 1171471) (lf 106114751783081) (lf 66526963769431) (lf 3309923)) (node (lf 100615582834835) (lf 16711590041) (lf 827491) (lf 12215148598)) (node (lf 105563922071696) (lf 1876173) (lf 8389501005) (lf 12885688384)) (node (lf 32438747488267) (lf 6510223437) (lf 136905641238745) (lf 32438747488267)))) (node (node (node (lf 2617368583) (lf 8633913991695749628042) (lf 7718199315) (lf 3187075)) (node (lf 114910844559501) (lf 102816619602099) (lf 1117012018828214424) (lf 9664462864)) (node (lf 14563942553) (lf 102816351084699) (lf 127008828350631) (lf 16644333688)) (node (lf 1876137) (lf 7047094345) (lf 7248412720) (lf 16643981379))) (node (node (lf 84122371432583) (lf 26941189316623) (lf 16443416787) (lf 3162407)) (node (lf 14161191059) (lf 7852236853) (lf 68725987057749) (lf 117657945423896)) (node (lf 102814874558603) (lf 68723839311917) (lf 136904835915977) (lf 138550143057966)) (node (lf 100617059377319) (lf 7181262859) (lf 133605831098546) (lf 16241279072))) (node (node (lf 10403045515) (lf 35737416622125) (lf 122609976631447) (lf 3195205)) (node (lf 1677910023) (lf 100617260679318) (lf 6510313560) (lf 13087506460)) (node (lf 1812127759) (lf 1630403) (lf 130307900334251) (lf 117660227125306)) (node (lf 7046832169) (lf 15906611405) (lf 139104664576181) (lf 138553901154406))) (node (node (lf 3154255887) (lf 106114751733905) (lf 66526963769429) (lf 3285391)) (node (lf 118209782161559) (lf 16711491737) (lf 1876195) (lf 12886237248)) (node (lf 352291) (lf 5839069255) (lf 139104127639725) (lf 128655746220096)) (node (lf 90067113590792198824411146) (lf 794705) (lf 136905574121688) (lf 90067113590792198824411146))))) (node (node (node (node (lf 1335431) (lf 129204361732267) (lf 6510223377) (lf 68727262249020)) (node (lf 122887) (lf 32439284441139) (lf 66526963769369) (lf 3187075)) (node (lf 963870386017198226) (lf 1116998272919339160) (lf 57731273482311) (lf 786467)) (node (lf 1466531) (lf 98531217821732469624815622) (lf 1135037413527748780) (lf 14362894422))) (node (node (lf 9597689991) (lf 4094042157) (lf 1089988771796639938) (lf 3326211)) (node (lf 7674638256168252850312) (lf 133602810945683) (lf 6174687306) (lf 136349106503696)) (node (lf 3959660571) (lf 102816283967642) (lf 1071984270166769830) (lf 105564793733166)) (node (lf 1368103) (lf 15638012103) (lf 63779392733234) (lf 14362124374))) (node (node (lf 900812294652502150) (lf 97318524510351) (lf 14832803989) (lf 3244331)) (node (lf 14161240211) (lf 1482901) (lf 68725718556701) (lf 128653061865496)) (node (lf 1286173) (lf 1581121) (lf 1049465172316979368) (lf 117659958689846)) (node (lf 127004935774343) (lf 5436448843) (lf 68727329415221) (lf 15704342629))) (node (node (lf 13624500363) (lf 4362477615) (lf 972895731106496662) (lf 3211591)) (node (lf 5838659603) (lf 12953510041) (lf 106993846205060452603936802) (lf 128653330300956)) (node (lf 1745010702) (lf 1646787) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 11879653513) (lf 5436432399) (lf 9298276040562678857908) (lf 138554706460786)))) (node (node (node (lf 1597579) (lf 102816082649227) (lf 1728595) (lf 139104597410012)) (node (lf 96216999387271) (lf 32439284424723) (lf 119311441764505) (lf 10939924496)) (node (lf 10268893333) (lf 33539064487963) (lf 57181517660198) (lf 15435874339)) (node (lf 434221) (lf 1035945575462789314) (lf 131407344877742) (lf 1876163))) (node (node (lf 11208351879) (lf 11611234445) (lf 6241820755) (lf 3211543)) (node (lf 3422740499) (lf 133603213598867) (lf 1810525) (lf 10939990040)) (node (lf 221203) (lf 35738222026781) (lf 7047274569) (lf 11677728814)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 134706483716275) (lf 133055269191766))) (node (node (lf 5033287691) (lf 131403384971407) (lf 48934106488855) (lf 3309875)) (node (lf 86321931657363) (lf 3691397158) (lf 138553297895628) (lf 10469269532)) (node (lf 86322065875085) (lf 532528) (lf 59930564976683) (lf 126456051843126)) (node (lf 127005875298439) (lf 7315628109) (lf 112434528969722038816768052) (lf 16643981413))) (node (node (lf 112710479126669) (lf 4362477585) (lf 53332287348821) (lf 3211609)) (node (lf 5838921751) (lf 16711606425) (lf 8634112179769926238370) (lf 11677319203)) (node (lf 106113677861009) (lf 1745097) (lf 7315742797) (lf 12885450816)) (node (lf 1400875) (lf 5369282574) (lf 8121122920) (lf 1400875)))) (node (node (node (lf 1105927) (lf 6862972516324592599178) (lf 7718232147) (lf 1958111)) (node (lf 44533509398543) (lf 92484965266054652776169490) (lf 136903762026649) (lf 105562780467216)) (node (lf 10268876937) (lf 32989308665882) (lf 128108608643239) (lf 16241279011)) (node (lf 1482915) (lf 5973286983) (lf 7047094321) (lf 15705071722))) (node (node (lf 13356032135) (lf 15906218125) (lf 7852499029) (lf 3260709)) (node (lf 5570453523) (lf 1482805) (lf 6510321693) (lf 105563317338136)) (node (lf 3959644179) (lf 68723570860061) (lf 8121032777) (lf 128654538260526)) (node (lf 88858040197222780681601030) (lf 876619) (lf 134156727894194) (lf 1876064))) (node (node (lf 10403029131) (lf 1071953480082833550) (lf 47834259308566) (lf 3309885)) (node (lf 954862087519248530) (lf 12282388647) (lf 1827030) (lf 102265050841116)) (node (lf 990879889489084556) (lf 614467) (lf 58830449360938) (lf 138550679928886)) (node (lf 8486322021408760414342) (lf 13758980237) (lf 136905641320661) (lf 128658296356966))) (node (node (lf 1140973579) (lf 97318524493969) (lf 53332287348761) (lf 3342691)) (node (lf 118207768879251) (lf 12953395353) (lf 860261) (lf 12482723875)) (node (lf 105563922038928) (lf 1876181) (lf 8389500973) (lf 12885729344)) (node (lf 58827831894059) (lf 663629) (lf 16712114409) (lf 58827831894059)))) (node (node (node (lf 4764852231) (lf 1417261) (lf 102158438002440724053245970) (lf 3195139)) (node (lf 6493974569610265067656) (lf 100617462112403) (lf 6241804363) (lf 15369109520)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 1071984270166999238) (lf 16912449571)) (node (lf 1482925) (lf 7047159881) (lf 6979977264) (lf 16644595832))) (node (node (lf 92919001325703) (lf 26391433527334) (lf 14295916693) (lf 3211559)) (node (lf 10403111059) (lf 522450545680990228) (lf 53332555767837) (lf 10201333784)) (node (lf 85772310036618) (lf 68723839311901) (lf 136904835915945) (lf 102266795671606)) (node (lf 96218610196615) (lf 129206375243915) (lf 2007157) (lf 16643981408))) (node (node (lf 11476787339) (lf 3288719405) (lf 122609976533143) (lf 3227973)) (node (lf 3691192343) (lf 12953510069) (lf 6510313552) (lf 117658213859356)) (node (lf 1745010702) (lf 1663171) (lf 131407411962027) (lf 12483035194)) (node (lf 11879653543) (lf 14832738445) (lf 139104933028053) (lf 133056611369066))) (node (node (lf 3154239499) (lf 864788446912544936) (lf 53332287332377) (lf 3178869)) (node (lf 118209782145171) (lf 864791196094234776) (lf 1908965) (lf 1597475)) (node (lf 417827) (lf 6912811079) (lf 130307900154029) (lf 133053792796736)) (node (lf 90068884478223274941366282) (lf 6510223377) (lf 2072701) (lf 90068884478223274941366282))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fae34e82690e5d 0x1fb6134826f0e4d 0x1fb434882670d2d 0x1fb61fe83ea8d23) (w 0xd6c28647ef8f7e 0x60428747f186aa 0xeac1bc47f382f6 0x1fde03c82408feb)) (q (w 0x1fe63dc852d0f7d 0x14b43fdc4870d89 0x1ffe09a81608ffb 0x1fec3dc48018ed6) (w 0x48419147fb8fb6 0x2016137834e9007 0x147a403c1350ebd 0x124c1bc480989da))) (q (q (w 0x202e29685ec8927 0x1522406c4070d41 0xf8c1bc480f83c6 0x197c342867a9023) (w 0x9622bcc3650af2 0x6c411f467b8422 0x4840f783249027 0xc8240ac1630482)) (q (w 0x99c1a748178556 0x206e07d84689033 0x90240ec13502c5 0x11d4270481f83ee) (w 0x61c15780149043 0xd2619883489047 0x181a412c2c90bcd 0x166a413c5cb0666)))) (q (q (q (w 0x11a2414c2630a72 0x17ca1d5c3a30756 0x200c0b1482b8a5a 0x20be06f8164905b) (w 0x1842418c2c10561 0xcc41a548338462 0x20de0e58520906b 0x69241cc5d50b71)) (q (w 0x1c1400a483b85e2 0x1e8c00a483d8f0e 0x1bf400a47a38e42 0x1e2c00a46fd8ee2) (w 0x1be400a483f8e12 0x18a433146f98eb6 0x210e31d83651083 0x211630a823506a5))) (q (q (w 0x124a41dc2f71075 0x72c1294493891e 0x14042818610908f 0x50c00581409093) (w 0x50e38680148283 0x183a386c285062d 0x52425c5010a06 0x95237ac7450dea)) (q (w 0x9c41a9484d840a 0x21460e582dc909f 0x1d243a384750ea9 0x215613881a490a7) (w 0x215e3ea87210e7a 0x215e42b82750e79 0x1c163d487050349 0xc8242cc65b06c9))))) (q (q (q (q (w 0x20ea42dc185030e 0x69241dc85b1092 0x20ec390c7d50e42 0x18ea42dc2f105ee) (w 0x962314c1910c52 0xb5c00a863b80ba 0x80c1928321018a 0x215613a885490bb)) (q (w 0x217e27e85030b6d 0x218619180630641 0x218e397820f107d 0x21960c1818705b9) (w 0x11aa433c21104a5 0x1592434c35d06c2 0x17542db486b8422 0x21be276856290db))) (q (q (w 0x16f2438c1cb04ad 0x17542fe487389da 0x1cbc42a835290eb 0x149a384c7090f6e) (w 0x96242ac1cb0b1a 0xcbc37648778396 0x14b43c048798662 0xd741b1852890f7)) (q (w 0x21fe296851090fb 0x185c107863b0649 0x1bc439580148c77 0x21a443280149103) (w 0x220e27287ba90cb 0x1b82161c2c301ad 0x140c2da48858252 0x60c0ea488789fa)))) (q (q (q (w 0x222614e832083ab 0x222e39684750e75 0x223637084bb0f81 0x223e28083db0b0d) (w 0xcdc448c1f70631 0xc1c0cd83029127 0x6640cf83048607 0x2256132834e860f)) (q (w 0x118e1ae836108c5 0x1c1244bc2c10645 0x1a1c30d489983ca 0x64400086311137) (w 0x7c60f881f9113b 0x244fc4870be1 0x16a230dc61d0c36 0x8b410d461d8b82))) (q (q (w 0x74e0c181d29143 0x144a451c1b10489 0x13f427848a58362 0x1942b444f18312) (w 0x142416748a780c6 0x17c03085689153 0x22b62df860e9157 0x184a457c2910ebd)) (q (w 0x101c2cf48b18b7e 0x22d622185e49167 0x22c245bc0df05a1 0x77c12a48b9895e) (w 0x22f614883169177 0x185245fc1f70aa9 0x6c416748c18ad6 0x231622286149187)))))) (q (q (q (q (q (w 0x19ae32d86870cd5 0x184a463c5bf0be1 0x15b430548c98bbe 0x23362b6859c9197) (w 0x17ba467c3370db1 0xdc23548d18a5a 0x11041bc48d38066 0x17042fe878091ab)) (q (w 0xa1416e48d78b7e 0x236e0cc830891b3 0x23763bd84e50ef9 0x151a46fc2c105fd) (w 0x7522a3c5fd03da 0x238e16e88e183c2 0x1abe35d86af0029 0xd94000889b0cb5))) (q (q (w 0x16342c584ee8cb7 0xa1c147889c9137 0x64e0c9801491cb 0x239e1a981e50609) (w 0xb72474c4e30b6d 0xaac19448eb8556 0x210e421819091db 0x1352277c4fd09dd)) (q (w 0x1382269c4d306e6 0xaac19144d5880e 0x206e249881a91df 0x17f2478c4450b69) (w 0x17f22a1c5430922 0x184c39e48f383da 0xf641ef80a291eb 0x21be2c4886e91ef)))) (q (q (q (w 0x16f247cc12102c1 0xcc418b48fb8556 0x23fe2e085f091fb 0x196a480c4b5094d) (w 0x16d2481c3b30772 0xcfc1a5490589da 0xb142d885e4920f 0x242e2df85ec9213)) (q (w 0x11a486c56d0aa1 0x12aa015c02b0752 0x104432d490f826a 0x4a425549118832) (w 0xedc2ab4913876e 0x245e1628320922b 0x58248cc07b02c5 0x121c2f9491b824e))) (q (q (w 0x9c023491d8a5a 0x12aa48fc0a9014a 0x22ec12c4921896a 0x248e04581629177) (w 0x1662492c2ab0b6d 0x1672493c52f080a 0xff426f492987fa 0x24b61fe85989257)) (q (w 0x1cf4497c4b50c09 0xb42498c5bf0bb6 0xb042dc4933850a 0x1ec0b249358592) (w 0x24e60778454926f 0x582392c3290e49 0x24f6090893b81de 0x1382476c21511d9))))) (q (q (q (q (w 0x121c26e493f87f2 0x250e1fe84e09283 0x13724a2c38108a9 0x12d447a4947898a) (w 0x1cbc498892b095e 0x157419048f58ad6 0x198e33183649263 0x14324a4c5bf1015)) (q (w 0x138c2b4494b8a5a 0x253e03a8164929b 0x208a4a8c52d1259 0x2c10b4953842a) (w 0x3bc0b249558562 0x25661c9846092af 0x182a4adc337062d 0xd4232495d866e))) (q (q (w 0x25664ac895f88c2 0x16d44b0c5bf0c09 0x11b426d49638e7a 0x16624b2c7330a8e) (w 0x25944b3c73b0a5a 0x1cd44b185af07fa 0x15ec2b5873d096a 0x1ccc39588f506f2)) (q (w 0x258c4b085b892c7 0x15ec39e856b096a 0x1ccc39588f506f2 0x25a609a831a92c7) (w 0x25524b1c9630e5d 0x148401b81c512a6 0x6942f3853f0a3e 0x16d42de8569058a)))) (q (q (q (w 0x15fc4b184ed0b12 0x23d41bc83d50af6 0x23d639587330de2 0x15642db85b112c9) (w 0x15ac1fe89610c32 0x4d4254495591ea 0x1cf425a895492c3 0x10f42a349558af6)) (q (w 0x1ccc4aa83790872 0x24b24aac8f50e56 0x1cec29689638ad6 0x255639a872f12aa) (w 0x11424b2c9510e75 0xbf40d2496b8702 0x11dc2a386b10bb2 0x16fc2a3896692db))) (q (q (w 0x15ec39e84b50c0a 0x108422c837907fa 0x23d42b5872b0e66 0x222a4aac9550e6a) (w 0xe04228846d12da 0x103c39986f10afe 0x2554396873511ea 0x10f42a3896492ab)) (q (w 0x1ccc4aa83790872 0x1cd447a856b0e56 0xd416e49558e5e 0x78429049658a52) (w 0x24b24b6c53f12cf 0x25be22d851f0a56 0x184a4b8c1c50a41 0x15ec2ea83790876))))))) (q (q (q (q (q (q (w 0x15a41d884a692e7 0x25d61b985870462 0x25544bbc5890c31 0x197e32f836492f3) (w 0x1cf42b585bf125d 0x1ccc39588f512e6 0x25bc4ba8428925f 0x15ac49785b70192)) (q (w 0x25542c484ed081e 0x25cc39e84b512f2 0x24be399872b11ea 0x1cba4b7c0ef05a1) (w 0xdc1c8492f925e 0x14a24b9c51f0a42 0x1142407c51f101e 0x25e422d872d1116))) (q (q (w 0x203c1bd88f5081e 0x25542768589125e 0x183a47ac72f0e66 0xdec233492f8baa) (w 0x25d625a84de92ab 0x25e6257846d09b9 0x1cf42ea892f0a8e 0x23d439783fd12ea)) (q (w 0x12bc495497b8e66 0x25fe1fe84da92fb 0x118423580fd0939 0x198633083649303) (w 0x16d24c1c4b512fd 0xb142f3498589c6 0x190a4c3c5b50b7a 0x183a321c3651082)))) (q (q (q (w 0x12bc4564841895e 0x262626d880b115b 0x15e24c5c3fd12e9 0x120c23e898d8452) (w 0x1ca44c485990b3e 0xff439e852d0e62 0x262c2a58735078a 0xde44bd873b0e5e)) (q (w 0x25ee47a87330e56 0xfb24c4c5d50c21 0x19ac1b2498f80f6 0x2646308873c8cd7) (w 0x16624c9c80b0e69 0x19c1e049958aea 0x26524cbc5630ac2 0x364233499987fa))) (q (q (w 0x26424cec37b1337 0x12bc26f49919316 0x26864c5873c933f 0x25ec39789910bb6) (w 0x4ac254497b91ea 0x268e1c083ea9323 0x17b24d2c3810fd9 0x1cac4b9888b0a56)) (q (w 0xec43f649738e76 0x175c399880f06f6 0x13b42b085b50e5e 0x269e4bd858911ea) (w 0x544b682ad03a1 0x17dc28f8521006e 0x19c2da8615130e 0xf4c378886f0b7a))))) (q (q (q (q (w 0x1ccc39589a706f2 0x162447a84ed0ac2 0x3643ff46f192f6 0x269e1bd83ee92f7) (w 0x13c24d4c0d908d2 0x2ec16144f186c6 0x13be0c484ee8587 0x74215ac1870569)) (q (w 0xd8421441d18306 0x179628185e48853 0xe3a279c18909e5 0xd741c8438f86ba) (w 0xace0c382b28723 0x85a215c3610855 0x61410d4217830a 0x8660c282188437))) (q (q (w 0x109a1e0c35f0781 0x60c0eb442786c2 0xe4e1ae839283af 0xac22f1c5030bc5) (w 0x140c41242b1830e 0x179e28185e6904b 0x161210ec1850439 0xd7c1e145858a02)) (q (w 0x151627f85448787 0x161a2a4c4ff0a91 0x14042c145878a02 0x20c60c388308b07) (w 0x22d24d5c3470d21 0x61445048b58a06 0x226e0c4889a9143 0x7fa484c5031211)))) (q (q (q (w 0x13ec2e841ff82fa 0xe1e1aa83868ba3 0x14ea100c17d0401 0x13ec2e9453b89ee) (w 0x173e27d85ce8ba7 0xa6214dc17f0535 0x5fc14b429982fe 0x6de0bd81b6852f)) (q (w 0x7f220fc359083d 0x5ec0dd41fd82fa 0x6e60bd81b88377 0x139a274c18109d1) (w 0x60427544e78302 0x7c60be81f089d7 0x2442481c3571205 0x65442e491186b2))) (q (q (w 0x1896312800090bb 0x2313c6270001 0x1884000461f8c3e 0x631180008c43) (w 0x642311c6310321 0x18d40c846318c66 0x18d631b81908c67 0xd920c8c6390321)) (q (w 0x1a1c33943658cba 0x18e634386648c6f 0x18f2316c6870c59 0x1a1c322463d8d0e) (w 0x187e344861e8c8b 0xd92318c6890c61 0x1a1431043658d12 0x18ce34286328c43)))))) (q (q (q (q (q (w 0x232ec6850cbd 0x19f431a40018cfa 0x189633886248c6b 0x18aa32fc6710cc1) (w 0x1964325462b8cb2 0x194632c86508c97 0x52313c6590c4d 0x65c00a41838306)) (q (w 0x6260c48014832f 0x520bcc1790029 0x61c00a4185830a 0x6560ca8014830f) (w 0x5232cc70b0029 0x1c6400a46618e22 0x19c636880148ccb 0x52339c71d0029))) (q (q (w 0x1a3c00a467d8e2a 0x1e00381a4802b 0x692006c00d0349 0x1c040d240118022) (w 0x13a61ad84e8834b 0x13aa273c35b09cd 0x13d427444eb86b6 0x139e27a84e689d3)) (q (w 0x50a275c4f509d5 0xd8c27741438f1e 0x13ce27e84f289df 0x2422342c4fd1135) (w 0xd8c0c44687887a 0x5e637f81788313 0x69232cc78d0cb1 0x1e4c33041a58f1e)))) (q (q (q (w 0x19963cd86648cc3 0x19ca338c6dd0ce1 0x1e5c33e46738f3e 0x5634c80148cfb) (w 0x12b422b815d07e1 0x1a3e1db89a28d13 0x20c2368c12b12b5 0x1c0c346dd85b2)) (q (w 0xedc2564701801a 0xd2a388c1350e17 0xedc2534715865e 0x1c761db890e8e33) (w 0x1e3e21480c90b6d 0x226e29985351085 0x862484c56d0c09 0x163c30c495b80c6))) (q (q (w 0x26b640184a89347 0x23c24d7c6250c9d 0x10f42de48f18876 0xedc48649b18b6e) (w 0x186c09b81fc9367 0xf3c32f88590c92 0x1341c1837d044a 0x15442ab84a7095a)) (q (w 0x1ca439883ed07d6 0x18a24dac3b70dde 0xdec40749b7867a 0xe0c1be865a9373) (w 0x26f625d89129377 0x16e24c2c40f1309 0x1c44049bf8bce 0x16e24e0c00d0022))))) (q (q (q (q (w 0x175430949c3881e 0x23ac0e28308938b 0xf6e1ed8614938f 0x1ec4e4c40107d9) (w 0x23a614288e89397 0x22024e6c3b70e6d 0x10942354881871a 0x274612d8352939f)) (q (w 0x5824e9c41d1205 0x15b42cc49d581be 0x55c04e835293af 0x27662b58560813b) (w 0x15a44edc2310b0d 0x277e06c846893bb 0x12b24f0c02f0305 0x240a4f1c3ed0096))) (q (q (w 0x19e24f2c38306fa 0x39c48146798cbe 0x27a6094816293cf 0x181a4f5c07b02bd) (w 0x49c48c49ed8ada 0x15dc2ba884293df 0x27ce1c083ee93e3 0x11924fac0e102c9)) (q (w 0xc423549f7881e 0x27ee257861293f3 0x1cac39983790bb6 0x27f61fe873909b6) (w 0xfb41c1804d1221 0xedc4da85570fda 0x26d61fe86ef0e62 0x1cdc276858912e5)))) (q (q (q (w 0x197c33a84e9136a 0x17b426d85370962 0x1cec39487310e5a 0x25ce28283fd0e72) (w 0x7c1b28667070d 0x17b43f683ed0a6e 0x1ca439884b107fa 0x1cec4c98505078a)) (q (w 0xff426d83b70896 0xefc44049ff93fa 0x16242128561101e 0x1cdc47a86f109da) (w 0x1ccc4c9897313fe 0x27f41e287390e76 0xff44fd84da877f 0xefe1df85bf0de3))) (q (q (w 0x2702440c4af0c29 0x19ac20f49738e66 0xefe1df873c8cd7 0x1444c9c0ad0c4d) (w 0x27061db8555095a 0x2bc48189e30c4d 0x15ac4e084e70b56 0x197c33186750c2a)) (q (w 0xe0c25784b30962 0x114c26d838106fa 0x1ca439883fd08a2 0x270639684170dde) (w 0x114425383e509b5 0x27064e0872e93c7 0x1fb44fec01f070d 0x16924ffc3fd07da)))))))) (q (q (q (q (q (q (q (w 0xedc27388b9093e 0x197c333867513fe 0x1664296853706ca 0x12c425987290e62) (w 0x1cec46088b987fa 0x270439784af0896 0x270639e872f09ba 0xefa4f1c41713c5)) (q (w 0x22e21dfc72f1382 0x11d439d88810ad6 0x189c33448b98e76 0x27fc20e804b003e) (w 0x129c25587ed07da 0x13341bc49c187fa 0x280630a84cb8996 0x1b4a501c40f0e31))) (q (q (w 0x1ccc39581291402 0x22e44954a018956 0x1fb42838598940b 0xedc283c55113fe) (w 0x120c2b588f50e6e 0x1ce430a8a0788ea 0xd9433384d9095e 0x11f439487310966)) (q (w 0xefc502892b0906 0xefe39e873b0e5e 0xfb41f5866713f9 0x281624184d906ca) (w 0x17ba504c5c10c09 0x14b42734a0b8a72 0x64415c85a70bde 0x15d432f86751416)))) (q (q (q (w 0x11f430286090aee 0x24242e0897f0906 0x2812506c4b50b82 0x16942f88417093e) (w 0x19d40c884e70b8a 0x14e429b826b0cbe 0xff42cc859d0a5a 0xefa507c4b10966)) (q (w 0x1ca4377873b141a 0x1a441a74a118e62 0x1ac40b581690e4e 0x138425b84870da6) (w 0x22e439e46d389be 0x1cc439486ef141a 0x1c9a45cc92b0e76 0x1674507825b06a6))) (q (q (w 0xff436986150ad6 0x283439e892b095e 0x1cc439486ef0e76 0x17140ed81908da7) (w 0x1394405850f0b3e 0x141c4ff85710a5a 0x12c4c9450787fa 0x141c20b8453095a)) (q (w 0xedc3f683ed003e 0x198c33388b90da6 0x12cc25883650cbe 0xff450883951256) (w 0x1cec37787290e62 0x1184061842a8a0f 0x103c25446d388d2 0x264e1c4851e9173))))) (q (q (q (q (w 0xfaa4ffc4ed0b12 0x14324fec3ed13fa 0x16244044a0d87ca 0xedc507c7371013) (w 0x14b439a8a050712 0x11d450385990a56 0x120c1b2866709b2 0x12c425987290e62)) (q (w 0x13b42b04a058ad6 0xd32508c589140f 0x281430a4a1384b6 0x222c25a873d095e) (w 0x24ac39d85070e72 0x1cdc4ff88f49117 0xd9433389fd076e 0x15ac2cc852b0a6e))) (q (q (w 0x1cd422587290e62 0xdb44dc87ec91eb 0x13b42b089970762 0x23d44fe89cd0b12) (w 0x1cec399872b0e6a 0xd9433383fd0896 0xe5441587290e62 0x12c4259873b077e)) (q (w 0x141c39c892b096a 0x10842da43bf9116 0x22c42f846678bb6 0x114424f87ec91eb) (w 0x13a44da8a0e9373 0x197c33a87390e6a 0x14ac1c087290e62 0x26e41bd837d0be6)))) (q (q (q (w 0xefc39684b10966 0x222c283892b0e76 0x141e07e8468877f 0xfaa445c5dd0b6d) (w 0x189a1e5c3cb0792 0xfbc1f5804f0036 0x26e60b68352936b 0x5824e6c3e702c5)) (q (w 0xf3c4c649ff81b2 0x14b44c6c5990b3e 0x283e1bd8468940b 0x28561e783c90aa1) (w 0x148250bc5c11211 0xc8a50cc529074e 0x265a50dc6130b62 0x265e2768a0707a6))) (q (q (w 0xc9250ec5af0c21 0x288610a8a1f827a 0x288e191822d12b5 0x15a42b0820b0b0d) (w 0x289e1058324944b 0x1b4a4cac3f71329 0x27da514c36f0712 0x103c2d44a2b81b2)) (q (w 0x3640b24a2d850a 0xefe1df872e945f 0x28ae0b08a2b0951 0x15842b483dd13b5) (w 0x18cc32381fe93b7 0x28c614a85a88c67 0x74229dc6790a75 0x19e6290851f006e)))))) (q (q (q (q (q (w 0x28ce16e82c10569 0x28d6248848d06f1 0x264a51bc46d09c1 0x125c1bc49938a7a) (w 0x130426f44978932 0x11041ec87f48933 0x28e6495872e8feb 0x25ca51dc57d0c29)) (q (w 0x14ac2fe85e105fa 0x11dc23986b1131a 0x1cc426f84e10866 0x1ac651d85ff0e52) (w 0x250a4c6c57b06f1 0x77429d4a3d88da 0x28fe2c086148a77 0x1852520c5e10c25))) (q (q (w 0x3141594a438af6 0x291e1908a45864a 0x7f2524c58909e1 0x2762322c6230c8a) (w 0x268439749d98762 0x292e15482dc9343 0xe0c1fe89b508ad 0x139c2d580b31206)) (q (w 0x198c20b86ef0a0a 0x1cc41d9865f0cea 0x103c2334a4d8e52 0x294614e8322949f) (w 0xff42a584af0d61 0x11cc2378a4c8d63 0x1ac44f184a9094e 0x152c39c83bf082e)))) (q (q (q (w 0xde2358c9a10e5e 0x78429383891486 0x184c2f089730a7e 0x1cac25788c91476) (w 0x1cb449585890e66 0xefc39789a10d62 0xb8c17689728d63 0x22a42d349e38afa)) (q (w 0x9ac1a581910572 0x1c8c32f82f90e4e 0x278c493859d0b32 0x1bbc39487310ad6) (w 0x25cc1fe861503b2 0x28ec30985bf0bc2 0x1cbc25784b30962 0x1cd439c89a1077e))) (q (q (w 0x1ac6397892b0d62 0x1cdc391c3fd13ad 0x16fc48448a98a56 0x12d439b83bf0bfa) (w 0x1ac4397873d1152 0x105c1cb89c08e7b 0x15ac440871912fe 0x14141fe87ed0b32)) (q (w 0x1cbc1db86ef0e52 0x1ac439b852b0e7a 0x15ac44048a98e72 0x7f24f1c5511383) (w 0x1443128649026a 0x278c38c84ab083a 0x155c2a88385044a 0x22a439a84e50a1a))))) (q (q (q (q (w 0xedc39c86ef0e52 0x14ac39e86b10e6e 0x16641cc853a8ddf 0x15ac1fe87ed0b3a) (w 0x14142f487290e62 0x12c425988810a77 0x1cd427289e28e53 0x1cdc1db87390e52)) (q (w 0xefc39e872f0d62 0x28a430b89928e53 0xf1429d8a008e63 0x1054396873106f2) (w 0x1ce43998719082e 0x1cdc1db872b09e6 0x177c394872f0d62 0x1cf41df86ef0bfa))) (q (q (w 0xa1418987248a77 0x7bc2fe85bf0b4e 0x139425585570242 0x1bbc394853b0e6a) (w 0x1cdc1db8739077e 0x10544e943138d62 0x1cbc51e83128a77 0x1ac620b896a8627)) (q (w 0xc82377c5f90b6d 0x19e2392c2ab0416 0xa942dc472992da 0xcec1a5472b8bb2) (w 0x17544fd8a388e63 0xc4e1df83131342 0x159a1dfc78f0b69 0x8c410b473389c6)))) (q (q (q (w 0xdbc2ef85468e6f 0x16ac15d85d28bbf 0x15f4308473d8b4a 0x5a403681528f1f) (w 0x1ca617787289153 0x1822464c8c906f1 0xdbc26849a18b82 0x9ac136862893a7)) (q (w 0x14d40d6850e93c7 0x28060908162835b 0x28a632f86810b9d 0x28e61a9827b10b5) (w 0x293615e84351451 0x294e21280ff08c9 0x295621085d70b69 0x29363058a4d0c09))) (q (q (w 0xca252bc0ef0ffd 0xa9c2dc4a59855e 0xe761ce850c854f 0x203a52dc4390855) (w 0x186a52ec51f075a 0xdcc2c2407780ee 0x17cc2cb834e94bf 0x105c229459789c2)) (q (w 0x114620b845094c3 0x2982531c8230645 0x17743094a6581c2 0x272e1db89ca94cf) (w 0x1842534c2350c21 0xff42cf4a6b8592 0x29be107832494db 0x15a2538c1ef0481))))))) (q (q (q (q (q (q (w 0x9e412b4a7389da 0x29de0f7825494eb 0x1d5253cc3b70955 0xffc26f4a7b890e) (w 0x14dc29c89f094fb 0x4b4098862694ff 0x97413086229503 0x4bc09986249507)) (q (w 0x2a1e195834a950b 0x97612e82610321 0x1d34008800d0de9 0x10e42da4a89800e) (w 0x23c12b4a8b8886 0x2a3e09a8918951b 0x962548c2110649 0x1482549c2571142))) (q (q (w 0xa941904a958382 0x158c1ea83c0952f 0x2a2254dc5691533 0x9ec1a9474d8e9a) (w 0x2a7615783229513 0x2e60ab80b902b5 0x277254fc2350c29 0x16da4eeca0709da)) (q (w 0x1812503c2a50bb2 0x26144864aa18bd6 0x2a8e0e08252930b 0x2a9619280c50641) (w 0xaca553c2910b4d 0x296c2344aa9858a 0x16d416282b094b7 0xe941c94aab8b7a)))) (q (q (q (w 0x2abe2358465155b 0x2ac60c2818304b1 0x147c29481e303a1 0x158255ac3891567) (w 0x134239bc5690e6e 0x184c3088ab787ba 0x2aee14882ce9573 0x2af61ad84f51139)) (q (w 0x2afe1d683a708d1 0x2ab2560c07d0485 0x2ab623584650062 0x1842507c46d141d) (w 0xc94191855b0d0e 0xbc01885289587 0x2b1e24e8464958b 0x2b2614383330629))) (q (q (w 0x6ea46cc1a711b1 0x2492565c61f0c7e 0x15ec3084acd8baa 0xd8451a83be959f) (w 0x2a2c2ea85b5159e 0x2b3c2808610959f 0x1e3c3804acf8baa 0x23cc2fe82c109fe)) (q (w 0x16d41b080c9159e 0x15a2567c5d50b6e 0xefa1eac56307aa 0x20bc35f4ad188b2) (w 0x10042cf4ad38e92 0x2b5e045816495ab 0x1d2435f8ad981be 0x2b760d8824295b7))))) (q (q (q (q (w 0xd3256fc4010d39 0x3bc2294ae184ce 0x2b9603a816295c7 0xfb2573c08b12ad) (w 0x230c1894ae98116 0x2bae4a187489187 0x2bac46189430f71 0xefc22c86190b16)) (q (w 0x11b42db85b5050a 0x2b444bb43bf9516 0xefe1df8a8b0b6a 0x15a419280650781) (w 0xb04380820b07aa 0x16dc064883111e6 0xefc2fe84ff06c2 0x248c18948c38b6a))) (q (q (w 0x20c4192812115a3 0x1c04418820b0b16 0xd8406488f30582 0x17f427f85b70b6a) (w 0xfb21dfc8c3077e 0xe041f848c387fa 0x2bbe198831495db 0x2bc60fe86250c91)) (q (w 0x2bce35282790efd 0x1f3400680070cc9 0x9d4138800695eb 0x3400386f895ef) (w 0x60c1294af98ec6 0x6940068007030a 0x94c02e89e095f7 0x4457c49e184aa)))) (q (q (q (w 0x2bf655289e095f3 0xc9257dc01115f5 0x2bfe1018afd95fa 0x2332580c43b0855) (w 0x11142f24b038802 0x2c1e30a8b058c22 0x1c00680110df9 0x3e416e4b098ef2)) (q (w 0x26c44124b0b8392 0xb5c1804b0d8b6e 0xe42587c1e10582 0x13b42944b119432) (w 0x1dec1c087729627 0x2c5e2768520962b 0x94a58cc0c70b71 0x28ea58dc1e503c2))) (q (q (w 0x10a2582c57d160a 0x23142f24b1d8876 0x2c7e1ee8584918b 0x20cc590c6130c22) (w 0x2c9611885849647 0x2c9e12c82071525 0x81c594c57d0ac5 0x80c1924b2b8b16)) (q (w 0x2cbe2c58618965b 0x178a598c2c10641 0x12dc37645e3918a 0x60c16e48c5896a) (w 0x2cd634285b69667 0x2cde37584870d55 0x2ce63af84b70dad 0x2cee314867709d1)))))) (q (q (q (q (q (w 0xfb259ec3b707d5 0x10945574b3f876e 0x2d0e1bd83f09683 0x2a6a5a2c1c905b9) (w 0x16242934b478b16 0xdcc2158ac69693 0x17043ef4ac786da 0x2d36272874e9697)) (q (w 0x184c3088211163d 0x2d3e1648b31163f 0x19ea5a3c211168d 0x8442b4467b8b16) (w 0x270e2df89c296a3 0x2a72446c8c51119 0x121c26a4b199632 0x11944af810296a7))) (q (q (w 0x2b140e6825696ab 0x2d660df8a8c96af 0xce016803304ad 0x102e205836d0819) (w 0x94a206c4750be1 0x2d6e30b8231046a 0x2d7612b805f0435 0x7940f081991636)) (q (w 0x2d86296859a96bf 0xfbc1d080190075 0x661ff809909c2 0xe4a01dc1f70aa5) (w 0x26621586d3000a 0x17ec0f683ad0a91 0xeb41d288088743 0x14fe29f85208bf7)))) (q (q (q (w 0x1ca5b1c6830ba1 0x29c051816d00b2 0x144a02cc36d0752 0x11ec359407389ca) (w 0x11ec3394b658eaa 0x11ec35f4b678d5e 0x11dc3df4b6988ea 0x1af223bcb690d96)) (q (w 0x16f25b5c7a5090e 0x2dac3d84b6d881e 0xedc3f1447788ee 0x2196432883c96df) (w 0x256243bc58d10ed 0x94a5b8c461074e 0x1d4128405f80be 0xe4c2344b7383de))) (q (q (w 0x2dde1c9846696eb 0x95a02fc05f04ad 0x16725bcc1e903c6 0x70457d4b7b84de) (w 0x18625bec4fd09de 0x23042ce4b7f8b1a 0x1fc31348c1895e 0xd8c2794b818cc6)) (q (w 0x1a161b1868489e7 0x21aa580c0c71601 0x2da45b5486b8b16 0x1c06008870096d3) (w 0x2d12551c58d1545 0x60455e4b458202 0x2c160cf8b04957b 0x261a40dc0091035))))) (q (q (q (q (w 0xd643354987910e 0x177e1bb85de8cd7 0x2bc2514c4fb1451 0x67c5a74af182fa) (w 0x27c627c89f0969f 0x226a53fc4f714fd 0xc04a489b89ee 0x1408440938126)) (q (w 0x19c1e04095820e 0x1c02083c5610ac6 0xabc58c4109834a 0x27762c489dc8e03) (w 0x265a04ec16d0139 0x1d8c57c49978b12 0x26c42f385b695f3 0x27e601689f89633))) (q (q (w 0x143a5b5c1c91465 0x940db4b8389ca 0x2e1e1ff86a8970b 0x86a5c4c3ff0d19) (w 0x2e2e129805f0462 0x2e3600780130df9 0xdd45c7c501020d 0x25ca5c9c4fd1723)) (q (w 0x2aba4b9c2e505be 0xe043ee4b95881e 0x2e6606385bc972f 0xab458482050329) (w 0x27825c6cb8d0542 0x28642a44b9b80c6 0xdec42a4b9d8a42 0xec44614b9f8a56)))) (q (q (q (w 0x2e8e1fe83ee9743 0x2e963ee852d0fd1 0x158c2b08067042d 0x158c1ea858680cf) (w 0x1f6429687e4974f 0x2eae0088ab09753 0x9d40d28af7001a 0x443304bad84e2)) (q (w 0x9d41388af7001a 0x340088672975f 0xba45d8c7d1000e 0x2ece0f2827105be) (w 0x1c2a588cb110a51 0x10f42324bb5881e 0x2ede05f813e887b 0xc8a5dcc0bf0645))) (q (q (w 0x67c444895b92b6 0x2ef61558b0c9777 0xc825dfc4170b49 0x17043ea4bc18462) (w 0x2bd23eac7d10f9a 0x4433987a30b82 0x1f563ea8007001a 0x2f0e12882d70641)) (q (w 0x2f1613c80911759 0x1c00680110311 0xa740844bc789fa 0x2f2e00881829793) (w 0x1baa5e6c4010d49 0x88c3224bcf8976 0x18d631a865497a3 0x2a941928065027d))))))))) (q (q (q (q (q (q (q (q (w 0x8442c58afc8cab 0xd7c1b48a2497a7 0x48c3134a2586c6 0x3743134123824a) (w 0x159a5eac663024b 0xc7a524c5651492 0x278c331431f8276 0x1a1c580861297af)) (q (w 0x21a41d288d49603 0x179246ac46508d6 0x297e5908b0714be 0x13bc342838d0a4d) (w 0x2f6e1648a5e97b3 0x2c1a5eec58b0ad1 0x2f8652f8bdf846a 0x2f8e5d382350ac5))) (q (q (w 0x270e25489c30c11 0x2f9617182ed178d 0x1b0c00680110d5d 0x19f25f3c6c3000e) (w 0x1f24008800d000e 0x2fa61018aa48f93 0x2fae00880070309 0xb945f6cbc71631)) (q (w 0x75c02f4bef85d2 0x37c35e4bf1832a 0x7dc3a84bf381de 0x25043644bf58e7e) (w 0x1c41f4bf78f7a 0x1b5a5fcc00d0022 0x3843a34bfb8252 0x1b125f9cbf30d66)))) (q (q (q (w 0x525fec1b101be 0x1edc5fc4015801a 0x44003866097f3 0x2aea5ffc7c5001a) (w 0x4457a4c018362 0x300e03c8adc95eb 0x207a602c6950eca 0x22c1f84c078116)) (q (w 0x962605c3811813 0x16fc4744c0d83be 0x23a62f782cf0a1e 0x2ca2607c2a51115) (w 0x22c1214b298416 0x304e14782d49823 0x2b5a60ac3e10b0d 0x1fc3124c1781b2))) (q (q (w 0x306e48386e09833 0x17f260ec127062d 0x1f5a60fc50309fe 0x90c40f87510362) (w 0x308e0f2827e9843 0xac201dc56d0075 0x79c13f4c258016 0xd4a050c0a50142)) (q (w 0xb5c12940a584f2 0x261a13fc32103cf 0x309e1b1836106d6 0x16e2614c209102d) (w 0x3042324c2b8556 0x236e0cf88da985b 0x55a617c1cb16b5 0x1e40b14c31895e))))) (q (q (q (q (w 0x30d625e865e9867 0x137a4dbc33b136d 0x198c2018c37940a 0x1a0a61cc47d0906) (w 0xaf42e88c3b93c6 0xd2c2f985ef08fa 0x30fe1fe88cc987b 0x310626084bd0cc5)) (q (w 0x30d2621c483127d 0x740dd44c18982 0xc8a00ec23f0482 0x2de45ce4c358546) (w 0x2a8426d4c458a42 0x311e10783209543 0x54a624c13b1079 0xff43d24c4b80d2))) (q (q (w 0x167430184de989b 0x252c5c2850e8c07 0x18f40dc4b858a5a 0xf3c2bc41b98c46) (w 0x313e10982548af3 0x2b141c84c519156 0x186a1c8ca190a52 0x20d43b94c538262)) (q (w 0x14fe0e0853e98ab 0x154a62bc58b09da 0x250c3d24c598ada 0x103c3884c5b88da) (w 0x317e2df89ec98bb 0xcc4630c135062d 0x315662a875c98c7 0x31962de89b10851)))) (q (q (q (w 0x75a633c4c514f9 0x153c25541df83be 0x12d44e14c698c16 0x317c3d64c6b826a) (w 0x317e3c3858b166a 0x58c18c807514ed 0x31b617b870494ef 0x95a637c16b06a5)) (q (w 0x317c30c4c7180ea 0x31ce5f9816498bf 0x1a6c382807b05e2 0x31d613a827904e2) (w 0x31de03d89b90d35 0x59263ccb5d1545 0x31d46378bf318ee 0x31543ae81270dbe))) (q (q (w 0x31f648c869a98f7 0x185c63d8a7704f2 0x317e3ae8c5518be 0x31d663a8c7702c5) (w 0xcdc36f8c5518f6 0x1c1262fcc5f0eba 0x31bc178827504e2 0xcdc63a86de98ef)) (q (w 0xa4463ac13518c2 0x69c1284c7b8e8e 0x1d7463d87ae98ff 0x1e9262fcc5518be) (w 0x11dc2f84c6798ce 0x3206203897498f7 0x31d2641c0eb0c35 0x31543ae8c5f050a)))))) (q (q (q (q (q (w 0x317e12d834e98ab 0x201434d4c758ee6 0x16e2642c77302d2 0x23443d548b99172) (w 0x2784644c58d190f 0x8c411b81570172 0x13b450c4c8b8f0e 0x2344646c7ab0382)) (q (w 0x1e1c3d4857b06f2 0x322c38285db16be 0x18542df85d50f62 0x31543d986130bba) (w 0x16fc2ea87b11912 0x322662a87b30c26 0xcac645c40317ad 0xd3c1a584df08fa))) (q (q (w 0x18443d885bf0be2 0x1c0c3d387851312 0x11f43314c8f8ee6 0x137c26e89e30806) (w 0xadc17a87b1069e 0x324638187a70f0a 0x954649c0751039 0x1e1c59a87051066)) (q (w 0xd3c2968c3c992b 0xbf42c287b1191a 0x2cd46488c950332 0xe543d28c8f0c1a) (w 0x322425784cb099a 0x1ea43d38c8518ea 0x1ecc3ae87870e06 0x31d62d0877318aa)))) (q (q (q (w 0x284a642c07b0d35 0x31d436f8773065e 0x49c53b4a138eba 0x16fc46887b094ef) (w 0x163459a886d0f56 0xcbc5098a770d0a 0x1d743c38c750dbe 0x284e3b98c550f66)) (q (w 0xd2c0b0830f05a1 0x284c5f98747061f 0x2642509c75d0ee6 0x10c42e94a77896e) (w 0x18f631e86228ba7 0x394075804d0c35 0x4d43ff881d0636 0x18642c687aa98eb))) (q (q (w 0x284c3d74c8989ca 0x1d1c3ae82850522 0x323613686229427 0x1c0c3d3878518ea) (w 0x3184196832b069e 0x1d7450987730e8e 0x9540f783189427 0x31d6221861298c3)) (q (w 0x1a6c63b847709a9 0x137a647c7a504f2 0x1e942038c91896e 0x9e434d8c8f0dbe) (w 0xb243094c8f9426 0x31dc4588c7a992b 0x284c3d88c550f66 0x326625b892a992f))))) (q (q (q (q (w 0x130c0b1807710b1 0x120c23e80e501d6 0x101c270816109be 0x1e14182816f0d36) (w 0x1e943a387030f4e 0x1af203bc1270f62 0x1d1c03b82f713aa 0x325c36f8127192a)) (q (w 0xd4c3ae8c550f66 0x1d1a62acc8f1426 0x137264ac6bd13aa 0x1e9464bc4af08ee) (w 0xbdc03b86de9937 0xd4c64d8c7705e2 0x31546478a130eba 0xbec5f987fe80ef))) (q (q (w 0x1de50980770eba 0xb52509c0eb02c9 0x314a62ac24502ba 0x6a43118c53825a) (w 0x2b2462a8335035e 0x248a18ac31b062a 0x3946414c8f826a 0x1dc647872c9907)) (q (w 0x13ac28740778eba 0x327624184da9937 0x174e2d385d30b55 0x169a64fc4370ba1) (w 0x19d40c884e70b8a 0x328e12d82429943 0xac260cc0851831 0x306433a4ca58192)))) (q (q (q (w 0x10d45b14ca789d2 0x22c1224b638c52 0x32ae5f982d09953 0x2d265a484f30a49) (w 0x32b63d988350eb9 0x31ae09a870d18d5 0x32be17182ed0e09 0x122e1b2866f0915)) (q (w 0x19be11682350ac9 0x1dca658c4e518b1 0x325c3094cad995a 0x1e9403b82c905c2) (w 0x30f661e834e9967 0x9ac19586291871 0xd3c1a585f304da 0x1e9c3c287ab0a5a))) (q (q (w 0x17fc3d2875d0e06 0x250a61cc7b10a96 0x1c141758cb588ee 0x72c12982071966) (w 0x1dc62f87a51872 0x32ce07a883c9873 0x18442d782dd1616 0x2e7410d84f311b6)) (q (w 0x72c02f82531716 0x2e12585c07716be 0x9b4135832b0c7a 0x30f41a7834b09ca) (w 0x1c0c3d387ab0a5a 0x1d743d880770596 0x18f462f8b0a8c7b 0x1e943b98c390f5a))))))) (q (q (q (q (q (q (w 0x2c2e3968cad0bfe 0x94a5c2c57d1311 0x13c40e58c3998be 0x15f41038563170a) (w 0x137a61ec077195e 0x79a65bc3fd1182 0x79e2ea886d1066 0x15ac2ca899f0c29)) (q (w 0x1a0c2e9830d0aa6 0xd3c1a58a8713c6 0x1e9c0f387af09ca 0x317c2f485ff0e06) (w 0x13bc3ae8077195e 0xe420f3c7ad0f56 0x95c5c5898909e6 0x1dc0f381cb18be))) (q (q (w 0x1e943968b0b187a 0x25c20f3ccad0ee6 0xa84445497183da 0x1dca61ec4ed1617) (w 0x79e0f38caf9032 0x17bc2f984350ba1 0x32e603e869a8ba3 0x32da65dc4e50aad)) (q (w 0x32de2c5872d04ce 0x18f6396858d0c79 0x301c3ae4ae195c2 0x5940108c52980f) (w 0x2a0c045824502c6 0x1c0c3d38785180e 0x18f43ae81f70656 0x32dc3d685ff15c2)))) (q (q (q (w 0x249c331463d8f4a 0x285430a89e30ad6 0xd2c25784330656 0x1ebc64484df09c2) (w 0x1d7438187a70f0a 0x25f44e2475d8f56 0x16341fe834f0eba 0x1e9465b87ad0c2e)) (q (w 0x1dcc65681e70c7a 0x18f640c872c83cf 0x14320f3c77303ce 0x22c120475d86fe) (w 0x22fe1db88be8f5f 0x1fda541c2670e59 0x26bc14d426584ca 0x1fde25a87e88537))) (q (q (w 0x255a4d7c44b09ad 0x83c50f4ae180f2 0x9fe101827e943f 0x44003800d1665) (w 0x562599cbc9034a 0x301e0908325045e 0x253c12b4c8982c6 0x32de0908922995b)) (q (w 0xc4a65ec2310649 0x1d40d3823d04ae 0x2cc14d4cbf84b6 0x2dea059c08702fe) (w 0xc4a5bdc4070ada 0x18d41a14cc195ae 0x159231ac2b90687 0xe044524cc38afe))))) (q (q (q (q (w 0xc841018ad0914b 0x331e44684de998b 0x330a49fc473127d 0x36447c4cc38416) (w 0x1372665c3231993 0x101c4664ccd88ea 0x59422783ee999f 0x7bc4a64cd189c2)) (q (w 0x302c12285130762 0xc4a4a6c1b10702 0x5341914c0b8116 0x335649b869c99a7) (w 0x335e101827304a9 0xc4c66ccbf315ad 0x33764b786b299b7 0x38456b4cdf93ea))) (q (q (w 0x9dc0de825699c3 0x6f40f2825699c7 0x6940068bea99cb 0x271455b898897d7) (w 0x339e22684a8956f 0x33a6008800d027d 0xf1c03f8c8310b1 0x12a425589e9085a)) (q (w 0x58426f84dd0736 0x2e02675c129096e 0x107421683c7010a 0xe6c25484ab13d2) (w 0x4a425b84df09ba 0x16a645885a89703 0x1f1c3ca87131701 0x2cca373c7df0dce)))) (q (q (q (w 0x582458c2eb05c2 0x114a673c4dd19ce 0x114e26e81610942 0x12860cf82311489) (w 0x2bd24adc95b0641 0x2fac2b14a458f9a 0x24aa57ac617178e 0x32dc65e48819102)) (q (w 0x33be133892899db 0x2c1a668c3fd19a1 0xc8c08482ab197a 0x13444254cf19092) (w 0x33c2425c37506ee 0x12d438c4cf38332 0x33de04583ee99eb 0x195415985af0ad1))) (q (q (w 0x33e630b8321154a 0x27a267dc4b50d51 0x11241614cfd8116 0x340667e86e099ff) (w 0x1b7c681c4c51255 0x17409f4d058f66 0x1b6467587409a0f 0x33ae3bb86fb0ede)) (q (w 0xca260dcc1b0ee9 0xc92684c10917d6 0x2fac1904d0b9402 0x3422687c1091a1b) (w 0x128c1f64ce999d2 0x206434b83ff02c6 0x3426189808b1256 0x1dd418988950d39)))))) (q (q (q (q (q (w 0x5240b14d099a12 0x82c67c86109a23 0x12dc4894cf98afa 0x345644281629a27) (w 0x12fe26184bf0cc5 0x1e52261c9e90da9 0x91268bc3590e32 0xc4a68cc17d02f6)) (q (w 0xc4c6758d1b9032 0xc4c68481691a02 0x1dcc44a869a99d7 0x34761778cea9a13) (w 0x34264d78d090625 0x11f424183f50cbd 0xce412e84dd09be 0xc4c38187a70f0a))) (q (q (w 0x5a436f834f0696 0xd340458d109a3f 0x5a436f8d1f04ce 0x1e943b987b11a12) (w 0x26be68e89af0626 0x342615584ed1619 0xd3a688c1a70489 0x2f0445849ab9356)) (q (w 0x1a1c4d384669a3f 0x11b430a86131a3e 0x1e0c26f84e1095e 0x1dd434b83ff12ea) (w 0xc4c04589ab0ef2 0x33ac4d780fd1a3a 0x22c4f486ea8d0f 0x8412249a78626)))) (q (q (q (w 0x4cc192862703de 0x58c3318121015a 0x59423e848307ea 0x1b8c36784dd09be) (w 0x22c4f4808b0db6 0x189c01183f09357 0x2b409984a30cc6 0x1b3c0b281631886)) (q (w 0x12cc25886db0dc6 0x345404589ab096e 0x3474189808b134e 0x339a343c68702d2) (w 0x49c0b149a7826a 0x1baa4d7c08b1357 0x13dc2f64ceb9356 0x246434e4d1589f6))) (q (q (w 0x225644a86949a3b 0x225268fcc8f0625 0x22563438313191e 0x1b5a690cc8f0ebd) (w 0x348e1898c8f19fa 0x225644a81690d0e 0x2254692cc8f0eb1 0x2faa343c6870626)) (q (w 0x42244ac3211782 0x128642488950942 0x22561b1835d0a3d 0x12aa693c20b148d) (w 0x34a625984df078e 0x3122104c2090649 0x1409f4c49827a 0x26dc6204d2b8006))))) (q (q (q (q (w 0x1c00880149a5b 0xc0028144802b 0x34c609a873e9a5f 0x28fa332c2910cc9) (w 0x228c1c34d33899a 0x189c32486690402 0xd540978133150a 0x34de31780f29a6b)) (q (w 0x34e609e813b107d 0x159269dc12102cd 0x34cc105857d0782 0x7b44b34d3d8c2e) (w 0x185c1c849678c2e 0x2a6e30b8a9a8723 0x327269fc7251161 0x14ec2544c9d87f2))) (q (q (w 0xa94191453b8956 0x350e0fb89149a83 0x20c26a2c4b50fc5 0x351e2da85b70192) (w 0x35262da8ca50b6d 0x18926a5c235013d 0xf4c30a41398272 0xc826a6c1070ac2)) (q (w 0x4dc09c4a1d943a 0x353630b8d4c8273 0x353e0d881f71951 0x22c6a8c3b71185) (w 0x35563be87271aa7 0x253630b808b1299 0x1d026abc6171651 0x15a24a6c77b129a)))) (q (q (q (w 0x21d25d0c6171742 0x143c295887b092a 0x1dec5d084e309e2 0xfe41c28d3490eb) (w 0x24841f683f1121e 0x2a84526487b896a 0x16841cc83e509b6 0x13c42b5850f0a26)) (q (w 0xecc2b4856509c6 0x1e0c25a887b0762 0x9140f7822110ea 0x25343b9808b15ba) (w 0x1dbc37d87770c2e 0x1d043bd81b10eea 0x1c9c3ba8d550a96 0x328c05343e59a36))) (q (q (w 0x14a45628029034e 0x1a5c43ac6171566 0xfb41bd83f307fe 0x1dd243dc72707e2) (w 0x1c9c3be808b1aa2 0x2764496494d9a36 0x2766295861710f6 0x1dd434386170e52)) (q (w 0x1c9c045894d07ca 0x2a9c3ac47299a36 0x1594419820b0b7e 0x2c242be88c30762) (w 0x1d043ba861705ea 0x349c3ac4a4d85fa 0x169c17a82911612 0x12543a0877f11ae)))))))) (q (q (q (q (q (q (q (w 0x14ec09a8d3491af 0x15940f78245035e 0xec41cb856b0aee 0x230c4bf892d07de) (w 0x12d446b852b07fa 0x112c17e8a4d0f06 0x1bec3bb861709ae 0x1c9c045854b0eea)) (q (w 0x1ca4276877f09c6 0x346c3a0894d07ca 0x69c4ec8520835f 0xec42b481ef048a) (w 0x1ca6393861710f6 0x32741cc890b13f5 0x189c33483870906 0x112c66080e501d6))) (q (q (w 0x1dbc37d83b909ae 0xff446183ef0eea 0x1c9c04585050eea 0x3ac29d43878f02) (w 0x3274191812102ce 0xa141488759096a 0xe1c3c185c10b4e 0x1ca427184ed0efe)) (q (w 0x1d043ba86fb0eee 0xe1e3c087270116 0xe1a1ccc95307a9 0xf9468d8687035e) (w 0xff44f941af929a 0xf56209865a870f 0x1dec393808b070d 0x82c4b48758870f)))) (q (q (q (w 0xa1417582e10212 0x7bc12281a705ba 0x1dcc07e808b1742 0x1dd43bc84f1070e) (w 0x346c4a68727035e 0xf9617781ae870f 0x1d62209cc8f0e4d 0xbac58484130e4a)) (q (w 0x346c0d7838705c2 0x7dc4b44387929a 0x19a666887728827 0x1dd4343c3fd1041) (w 0x21ee06c8cc08e53 0xf943c087290ee5 0x11b452747299a36 0x23fc480837b11af))) (q (q (w 0x242e3c0877f07e2 0xef609983bd0959 0x15ac524859314e1 0x242c2f786050762) (w 0x2c143c184b50b82 0x22c17582e11612 0x1dd43bf872901fa 0xf943c081af0e4e)) (q (w 0x3532394cd1b129a 0x13b461e8b090afa 0x29cc1d889209217 0x7bc18d49538c2e) (w 0x1d64142813512a6 0x242c3c18d09161a 0x1dd439484ed05d6 0x25341f28387035e))))) (q (q (q (q (w 0x199420941af9a36 0x1c00687c90022 0x2faa1c3c74d15f2 0xa4420943e5845a) (w 0x1f646a787de8ccb 0x1b5a394c7690ea6 0x323c485c7671a26 0x30824a9c16b129b)) (q (w 0x30043eb49d98116 0x155a4fdc7670ea2 0x8c29a83b703e2 0xa4c14487610ed6) (w 0x2aec169850f06aa 0x13940d88073059e 0x8c6a1873e8047 0x19943a7402389ca))) (q (q (w 0x1ca44fd80230eca 0x8c2508b068047 0x6bc17d82f705e2 0x22c56e42938626) (w 0x14d627289148943 0x155c252c4a50b55 0x1ca60fb82910636 0x1f8c4fdc5c111a1)) (q (w 0x291a524c7e10fae 0x288e0b583531446 0xbec1498d531491 0x29e2526c1af0626) (w 0x1ba426283230242 0x6c416782851446 0x1d4c3ec87df0fce 0xbec1788023149a)))) (q (q (q (w 0x8e1498313035e 0x1d7c0f782f1148d 0x13941db87290aae 0x1eec3a487bd0f72) (w 0x8e18981af0046 0xe1a149cc8f0ecd 0xbdc33c84ff17be 0xbc40b5835305f6)) (q (w 0x1b5a1c3c4f30c2e 0x6bc1c38d130cca 0xc4c14980230626 0xe1c68986d48e53) (w 0xc4c14980230e52 0x19941894729835e 0x5ac43a86949447 0x1b5c1bd83f307fe))) (q (q (w 0x22c4de83f107da 0x288c3b68313076e 0x12d44874875835e 0x21d439f8757076e) (w 0x8c27983130526 0x344c5c442938e52 0x22c37383b707da 0x291c27f83e48dcf)) (q (w 0xd4c17b82f10cf2 0x21d60d787298c2e 0x21d40b5816f0dcd 0xc4c27980230526) (w 0x5ac3944293835e 0xe1c68986e88dcf 0xe1e3ef8313035e 0x4e40d480890489)))))) (q (q (q (q (q (w 0x2b2449085730c52 0x19d433b83870fce 0xedc45f855709d2 0x1e643e587530a0a) (w 0x1f7c3b481f70e2e 0x22614980230626 0x1b9c3748d130fbd 0x6bc149808909e6)) (q (w 0x19943de40898046 0x1d2418987bb0ebe 0x1b9c68041398112 0xc4c0d780890272) (w 0x1f82011c02309e6 0x1daa044c7d711a2 0x276409cc76511a2 0x35241a985bf04b6))) (q (q (w 0xbec18982f102d6 0xc4c011894d09de 0x10942334023835e 0x2e740d38c108353) (w 0xd4c17d82f704b6 0x8c18981af0c2e 0x2f1c4be88448047 0x254c01182f705e2)) (q (w 0x2c82011c1af0626 0x280465e4293833e 0x22c26f84af0c2a 0x17fc189885b07fa) (w 0xd4a011c1af0046 0x149c3eb438782de 0x167c2a7852b0a16 0xfb41f7837b0b3a)))) (q (q (q (w 0x185c1218241034e 0x96c1fe808b0a17 0x153e18981af06a6 0x153a2b9c81d0ed9) (w 0x153e18981af12a6 0x1c82373c10917d9 0x1ca617b87c9187e 0x1ca243ac88d1255)) (q (w 0x8c1a9825b05e2 0x11b42334729835e 0x8b40458d0a917f 0xc4c0d783530e52) (w 0x5ac43a454f8a9e 0x8e0d780230a9e 0x153e0b589af0dc1 0x1a7456f807d0a15))) (q (q (w 0xd4c12d827d0a17 0x142a394c75f0a9e 0xbc43948bf904f6 0x1d7c2a7835304b6) (w 0x153e56f88cc8a17 0x8c189850b035d 0x2b7c03e8b3e8a17 0xd4c42d827b0d3a)) (q (w 0x1fac581407d8bfe 0xbdc0d747298d3a 0x96c13d854e929b 0x1f044a68bf906a6) (w 0xc4c0d782f100fa 0x1f628580230f76 0x142e34e89cb0f75 0x6bc03e816f0046))))) (q (q (q (q (w 0x8c17381ae8047 0x1f607e8d048047 0x7bc2b2856b0b39 0x185c1f682410762) (w 0x254e1fe808b129b 0x26be26f881d1671 0x2ba21c3c387035d 0x27bc34e49d987fa)) (q (w 0x26ba4f7c75f0dc2 0x27bc4d7c3fd0116 0xc4c1c3835302d6 0x3454d4387835e) (w 0x2f1c033850117d6 0xc4a033c61704f6 0x2b7c1f649ef93b2 0x19bc1d8808b13de))) (q (q (w 0xc4c17880670502 0x185c1c381af05ee 0x2e4467440678046 0x2faa1c3cbc70c2e) (w 0x2f1c30b8a9b1722 0x2532526c2f11447 0x9ec045895315be 0x2884637825b149a)) (q (w 0x6bc011831300ce 0xe1e1788386929b 0xd4c0b7892b1a39 0x33e432a888d0cde) (w 0xbc451381210c2e 0x8c4a683870416 0x1a6a011c067035e 0xbdc011406798ce)))) (q (q (q (w 0x8e0d782e7035e 0x2c820d7ca8f0d39 0x4fa1c3c19f0bba 0x1ad24a6c32310c2) (w 0x185c4b64953991e 0x293616f8bb092db 0x5b41a9827b04fa 0xb7c65b8cf094e3)) (q (w 0x2a22550c2e505d2 0x5ec5654aa782da 0x9a42cf82430a72 0x2b2609a876a9577) (w 0x323c565c4870ed5 0x2a844a1895392a6 0x2a8611d802305d2 0xffc35384870d15))) (q (q (w 0x1df2574c4dd09be 0x137c2578a3b167e 0x250a586cb0907fa 0xbb43c08b39890e) (w 0x2e2611d80230d6e 0x184c3c084af1281 0x2e2458682c905c6 0x8c550808b0d6e)) (q (w 0x2f2468649418476 0x1a7c00a4aa19092 0x29cc1188a10802b 0x12d455387208d3f) (w 0x138426e83ff19f6 0x1b3424387e89423 0x29c42438be694e7 0x2ba417482df154e))))))) (q (q (q (q (q (q (w 0x8c5088a73096a 0x284617482df0476 0x1ad2538c88d09b9 0x284443a4acb9596) (w 0x2c3626286ea9423 0x138426e84b5170d 0x29cc25a8ae89713 0xb945084b899712)) (q (w 0x2c3658687e89423 0x1aaa5c8cc330d35 0x2a3c3b64ba19a06 0x2fb6134824297bf) (w 0x54c0ab844701a9 0x30464c58782888f 0x23aa4a0c9411422 0x2a2c4c34a11805a))) (q (q (w 0x30f64c587209843 0x2e2261fc7ff1595 0x4245f74ca382da 0x4d43b64cbd85be) (w 0x1c9416f8bee99e3 0x332a67cc2ab17df 0x146c2774ccb8556 0x146e47582e9177a)) (q (w 0x332e67c86191996 0x340607f81010311 0x1a92449c1271125 0x1b443754d0587fe) (w 0x198a684c76b0fd2 0x342e201840508fe 0x147a5ddc29d1775 0x2b1c2c14d2789fe)))) (q (q (q (w 0xff44d48ad68b07 0x250417484770116 0x250c236810b068e 0x42400388e29353) (w 0x34d60a68d2a958f 0x340d280071795 0x1464333849c9797 0x350e232846b074a)) (q (w 0x1272534ca691641 0x3536232846b074a 0x353e3b5891d0ec9 0x10f645a843d0bc9) (w 0x157c58582e517d5 0x205c424858f0e4a 0xd4c69a81849617 0x23543094d358c2a))) (q (q (w 0xb94563443d887a 0x1c942778bbc9aab 0x8c40638d349ab3 0x205c47d8323045a) (w 0x2aea69ac2ab1852 0x9a456a4abb8042 0x101c134859e9ab7 0x15b45b04d5d8a5a)) (q (w 0x358635486a31abf 0x27b25a5c56d1695 0x4b455d4d638b82 0x5940b182430262) (w 0x357403c8269080e 0x1b2c5f38aa70d16 0x1ad416f82e905ca 0x26a416582e70d72))))) (q (q (q (q (w 0xba4365412d935e 0x1b22098c2e71352 0x25046654243942e 0xfba4d7c12d068e) (w 0x364234837b07fe 0x23fc63d816508da 0x1e466586c90b82 0x4b409885e90d16)) (q (w 0x26a436683471282 0x13144d7824287ff 0x1b1c1ff8aa70d56 0x4c41a3894112ee) (w 0xb7c1728be70d9a 0x33e427742439352 0x139436343ff977a 0x4842078a270b4a))) (q (q (w 0x59406c816308ca 0x23fc63d846d0116 0x1b141ff86c90b82 0x4b41a389410486) (w 0x2f9c36681310bd2 0xb9c4d482df05ca 0x90e0f485208263 0xffe40b82311101)) (q (w 0x2f9c1ff8ced160d 0xb7c17382e905ca 0x4b609689a90262 0x32f2098cd4f0d69) (w 0xb941748c27032a 0x20ac33941438286 0x8dc60a43ff8cc2 0x1a4611d86909353)))) (q (q (q (w 0x1a7a4d7c13d0411 0x1f145d7469f8b12 0x20de2c688369577 0x2ee25d7c61719c9) (w 0x67c6794bb98182 0x32f64d78d3c982b 0x191202cc3a300b1 0x5f45e8464582fa)) (q (w 0x2df63428b7c97a3 0x23922bcc4f90af1 0x6645f848e582fe 0xc84280810897e3) (w 0x296a665c8890ac6 0x1a324fcc9f90062 0x8c45f5468d896e 0x33964248d5494b7))) (q (q (w 0x1eea676c56d0f75 0x338435f454f8a9e 0x4b43d2812d05ce 0xc941188a5e99e7) (w 0x38448d4cf9960e 0x34f61b085b481c3 0x61a1ffcb6707fd 0xc941908aa5027a)) (q (w 0xc7e154831e9a9f 0x35562f988ff1749 0x741e3835b0c85 0x7dc466803b0aaa) (w 0x14dc2e4801d8ada 0x34545d285390a5a 0x2cea2e4c5f30be2 0xec414882709ea)))))) (q (q (q (q (q (w 0x1fe42f946438ada 0x17ca59dcb69104f 0x8b45504b6988f6 0x359616f881706a6) (w 0x1c006801107fd 0x163418943ff8e0a 0x1ac43dc4d678c32 0x219a6b4c7a50f7a)) (q (w 0x2e726b5c1bd0b16 0x35be0e58d6d8b1a 0x332e2c582111995 0x162c1088a2515f9) (w 0x17cc6aa8ba8944b 0x1dac07086ea9aab 0xc4a6b8c7b10d96 0x250c5fc4d73965e))) (q (q (w 0x35bc16f8bc69aeb 0x158a6bbc27104ea 0x33cc1894d798b16 0x35f63428bbc9af7) (w 0x35fe3df84d50d4d 0x1b92098c1310ebd 0x13844a3880d02da 0x14b459d8ba51b03)) (q (w 0x1a9a6c1c4770be6 0x137426a8b0d02da 0x2c3623b8d830f7e 0x1d9436280e10dc9) (w 0xb9c58640e18f56 0x251e4a386de961b 0x36063ee8d810f71 0x1eca033c0670dbd)))) (q (q (q (w 0x2c326c1c7c108ea 0x2c36679831316fe 0x13041ff821f0321 0x1c3c3c887c509ba) (w 0x2cec2e585390a6e 0xb9463d85f31056 0xffe23b8d1505be 0xffc260c9430f7d)) (q (w 0x20ac3ee43ff88ee 0xffe23b83ff0fd2 0xffa29bcd7706a5 0xc4c586853705ce) (w 0x357c3dd43ff99e6 0x358c3dd45378f82 0x17ba586c7bd0f82 0x1f042e08c7b8ff2))) (q (q (w 0x34563de8cf38f7e 0x2b1c2f7852d0f89 0x3645138bb10faa 0x22c0b181650242) (w 0xc4c4d182df05ca 0x13bc5dd8b18958f 0x2b1c1558bef0556 0xd741b58980958f)) (q (w 0x361603d86a49aef 0x52c16c85830471 0x5c418f83250642 0x1f220a5c20306a6) (w 0x9d412d8abb1abe 0x14b45ff458384e2 0x2e8255dc7d50bde 0x34540a5848702da))))) (q (q (q (q (w 0x2aec1a98d5507fe 0x2b1c16f858305ca 0x5941bd89de8297 0x2e9403a84e50a1a) (w 0x2f0c3f387e30fba 0x2aec101814b04e2 0x2b1c1ff8d5508da 0x18820a5c2e505be)) (q (w 0x58c0b280ad01ba 0x1540fe80750c8e 0x80c48685531786 0x2ec4272856d043e) (w 0x1f6c36587e11766 0x1f9438d879d0fd2 0xc2c16f82e50296 0x13bc5de8ac70476))) (q (q (w 0x2e0a0a5cac7165e 0xb9c0a549df8a5a 0x8ec2c188568297 0x215e3fd8d808b07) (w 0x2aee298852f1085 0x345202ac0550c89 0x35542e086c9090e 0x29cc68a4ac78bde)) (q (w 0x3554173852d158e 0x2b1e1738d550ff6 0x285421b85c71085 0x10de19b895d0c0e) (w 0x1a9c2e3cc810f7d 0x14bc21b86eb154e 0x1f3c3ce871b0a62 0x10de10f84e50ada)))) (q (q (q (w 0x154421b8a0d13ad 0x1f845d8856d09ca 0x1f943f487db0ed6 0x52c16f82e5158e) (w 0x14be67687c0886f 0x1224240818d0039 0x1f5c36285c90c86 0x1c3c3e187dd0eca)) (q (w 0x160c189812d0a6e 0x10dc2d0814b0596 0x7612d82e705be 0x4c60a582e70261) (w 0x1a2a0c6cb370dc1 0x207221bc487080e 0x5b421b869d012e 0x22344ae818c812f))) (q (q (w 0xd4c4eb856d012e 0x15b4098882b0b36 0x25e296801d05ce 0x1b1c41584870f75) (w 0x1f0204bc2e7012e 0x25c415813194e6 0x215c1a9409785ce 0x7600e82e7012e)) (q (w 0x12ec0958c690631 0x2f3c4ae4097866e 0x171c3f444378dd6 0xb945d88aa70d4e) (w 0x15b43b5843705be 0x52c00e87e90fc2 0x35cc0968d14803b 0x81c12a414b803a)))))))))) (q (q (q (q (q (w 0x19d40d58c9a886f 0x172c331865f0c52 0x17bc4ca84890902 0x1e24383882b043e) (w 0x1ed45fc86bf0ff2 0xb9c16f854b0f72 0xc4c09685a105ca 0x52e00e814b165e)) (q (w 0x4ac4e182850da1 0x1f02095c3370976 0x2cbc189812d0296 0x2cbc39d414b803a) (w 0x52c00e87bf025a 0x2c341a08628803b 0x120426486631052 0x23fc10f89090912))) (q (q (w 0x1afc5fc856d0b82 0x1ef43da87890e0e 0xb7c09687bb0dc2 0x4b43e082e505ce) (w 0x52e00e89770626 0x13cc0a582e51add 0x50a0a5c01d12ee 0x3fc58c8bc71852)) (q (w 0x146c1728bbb0202 0x25dc30c82ab0b1a 0x1d7c44987ba8287 0xc4c09689770dc2) (w 0xffc00e814b0286 0x2dfc189812d0f82 0x1ca43dd4143803a 0x5b4189812d0f82)))) (q (q (q (w 0x153c48c86a88297 0x8b418f84470242 0xb7c17382810466 0x4b41a9825b05ca) (w 0x52e4bb814b0626 0x4b40a58aa717f1 0x7416f82e50626 0x25dc2a7414b8286)) (q (w 0x740b687c10fd6 0x6ae189812d0286 0x1db43548269103d 0x4b42a742818fc6) (w 0x2744189801d12ee 0x744bb808b0502 0x274440f42818626 0xb7c57c87c90116))) (q (q (w 0x25dc14082e5154e 0x740a583130356 0x50e00e8b7f0286 0x1cec0a5c12d0f7d) (w 0x7600e8b7f0286 0x10f20a1c46d13ed 0x296c19082d91602 0x297c58381990b02)) (q (w 0x6ae4248bbb19f2 0xb7c140c2e51541 0x746bd81ab160a 0x6ac58586188357) (w 0x924444431f803a 0x250c6b4424997c2 0x35aa1a0c2e708ee 0xffe5828ccb04ea))))) (q (w 0x2f0c16c8b011559 0x2c1c67c8a5b0642 0x186412482df05ca 0xd0427883ff1092) (w 0x124c01d063e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,810742502202146832),(12,79792682979110599140712462),(14,1135043460438958263),(17,14966702233),(21,109412682498185),(25,1071953480082710663),(29,563008783870550063),(42,247610677356250354299502420008),(44,497712046973484638866670493838),(47,1071953480082833547),(51,963856091828953174),(57,517972787932479526),(59,117660227911766),(62,76169078846698280345935958),(68,1117021365884321898),(73,11678122127),(74,117659959230615),(75,68726657867805),(76,599232500440079158687003467976),(78,8117508750867732578449),(80,515041091202301341315915432076),(82,106114617442449),(89,282270278373146871828672798730),(92,990879889489027212),(112,8486466146491702640742),(131,1071986469458690252),(132,1026919683100868776),(145,15089733908563463725062),(146,123615100178949695544115210),(149,133599051866141),(150,106115153797167),(152,1135043455740772441),(156,1117019163908276282),(160,12483526811),(161,999917324843294803),(165,1116998822741868591),(188,80273610948643),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(198,1116978479696125980),(200,14905419600110310195234),(201,873791246241448070),(202,873793445264703622),(203,873797843311214726),(210,107214464712872),(212,8966090515553142882451),(213,74962330040143916953952430),(214,544992186337779753),(215,9664462907),(219,10846928735012546469894),(220,2069053383298060412922936460328966),(221,10847144912192706764806),(232,819750800968704134),(233,1035927981531660455),(234,1035923583082487942),(235,1035927981128999046),(239,1035927981732978822),(243,117660630597718),(248,2170465435547780508135207559380998),(254,10994520702001000833034),(255,10994736874783114616842),(256,10994736881380184383498),(260,102815948292235),(267,837765199746654346),(268,1053937981860438154),(269,1053944578930204810),(270,1053944579064422538),(289,8781690634856362746022),(292,74962330076188657294205111),(302,122105197422654854925770786),(306,35737282363409),(319,8781492452833191387309),(320,9334921798841735217324),(329,139104597393589),(331,11289668611578937106450),(332,11289920813158069854226),(333,2312358120432819174024336059219974),(339,1099011913835520147),(344,837769598330101906),(345,1089971177462849682),(346,1089973376486105234),(353,116560246309013),(385,136352328237208),(387,136351657074840),(391,35738087776278),(393,1425454),(394,2535548808413768866215935795871778),(399,74961887318286147924713646),(417,2515266397298923014271456770277404),(420,68723839295536),(434,14499591248083033849922),(451,139104530284725),(455,126458200129735),(456,8523413698179507732623),(457,126457260597382),(460,4929214864178786508055403566620806),(462,463924643125338182),(464,1908953),(469,999917328803635350),(478,7181320203),(479,9187577560622870315190),(480,13691871370),(481,15705137290),(485,6241755206),(490,156546505898354161178027518096747805097990),(493,139102986576077),(498,1026919682966642856),(517,1712272),(518,66528238903383),(521,58827831918639),(527,12470512451469814947858),(531,133055269994707),(532,117661972979858),(533,133055135768722),(539,8781708621766947348622),(552,63227824889926),(553,53332220239894),(561,999917878962053270),(571,136353804386393),(581,2434136767347830231678982132613144),(585,8412692696941886718105),(587,9187505488733100589209),(588,68725986951245),(592,56628540211247),(594,517967838250942491),(607,123314123386407213708361757),(608,16643981400),(609,100066027552782),(613,9335079443521531822237),(617,16913244316),(618,6510280721),(627,194620672491619),(628,194621209362531),(629,194621209395299),(631,15705358563),(632,16242229475),(633,16242262243),(643,8191327264457341984921),(645,15704653920),(663,138554169466976),(666,63229100089386),(669,34760307077106081101725702),(671,9187550532427431927977),(673,1121530462063894697),(674,136355080093864),(675,9187577553475574890696),(676,136355079848104),(697,138550948364302),(700,307042076882487431396084695084),(706,130307833036972),(707,138554371571884),(715,66526963761217),(724,1139531659721982002),(743,13724918087124272185396),(744,13724936103721805086772),(745,112434676557185976996626482),(751,1139547610359202005),(753,1117027414004564148),(754,1117027414004367540),(755,1135043461982617780),(765,1094503917571219657),(769,563003285104468016),(781,14351864145614343323654),(782,563016481592983602),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(789,3350793),(790,3186967),(792,14499591230488700059682),(793,2150183021712667094620374800023562),(794,2515266397298923009767857142906908),(795,3187043),(796,3187015),(797,1004405532986228875),(798,117659421818945),(802,247605539200129040543652315146),(805,3350827),(808,3350835),(810,111612980969628),(812,80273610948709),(813,2028448957264014187361744988487686),(814,14647165200672710262850),(815,14942313105852063088706),(816,1035908187906162790),(817,15052993570294320398402),(818,517972784979566639),(819,1139544311555875029),(820,963875879883636750),(821,282280555275775397087943393298),(823,1071985917487882413),(824,702641815480746012),(825,1116972981198831736),(828,71939646596776408078729384),(829,1058448728514674830),(830,1053922586415644778),(834,16040878255),(835,8120967255),(836,47834259341382),(838,702640713217318928),(839,58830785011792),(840,105562780344367),(847,1094503917571096749),(855,684627416971264024),(856,63228831531095),(873,8929224049554385174726),(878,102266595106962),(883,76171477315282263801692328),(887,1121529913046409394),(888,139104596271192),(890,819735405792378934),(892,837749804301860922),(894,864771402066083904),(896,134156727574675),(898,963869287847886934),(900,869293694867210286),(901,7181320218),(902,98410317701146),(904,7181320251),(906,4362559517),(908,7181402194),(910,7181402171),(912,1135006073687965820),(913,68726658236513),(914,1094503914618151085),(917,1121529911972421813),(920,8389140533),(921,1062978718233084003),(923,71939757254709658328088714),(926,112434676557185976996888658),(934,819754099772031030),(942,57181517660233),(967,139104597401773),(977,1134987379708313724),(983,3221610538),(996,1053941280395296874),(1002,76171477310752275358351477),(1013,95667176079409),(1014,6510166086),(1015,136347495514182),(1016,6980165699),(1017,6980165667),(1018,1026942225639678146),(1019,1135043453593067613),(1020,136354877743200),(1021,1117019161626460249),(1022,8486186887577254764633),(1023,483350),(1024,136351925075990),(1025,12550815771),(1026,532497),(1027,12483035163),(1028,1094503917638443206),(1029,66528238952536),(1030,1035907085978312785),(1031,74962182506742967994745030),(1032,4787213233618450788608549353701516),(1033,463901001410535466),(1034,102807558807566),(1035,133603213631658),(1036,532527),(1037,68916963040788673358667911),(1038,483342),(1039,481917598943272974),(1040,66526963753040),(1041,8965991420966902775942),(1042,138555110105300),(1043,1117019159546036312),(1044,66527701622825),(1045,8121016408),(1046,12550815758),(1047,3691192334),(1048,102266796662930),(1049,139104596893867),(1050,8389140539),(1051,1044962122311065775),(1052,1139547611231568050),(1053,1139516821147582617),(1054,963850593868234838),(1055,80273610948704),(1056,139104597409885),(1058,1139531664957218976),(1059,8781690611216795689130),(1060,2072805),(1061,16980418716),(1062,8781442908839042203787),(1063,106114617548960),(1064,1040432131183337622),(1065,1117010367546597430),(1066,1044962120432017583),(1068,14315123807345938333762),(1069,869297543963680892),(1070,71938244446044782578737286),(1071,16309330098),(1072,12550815883),(1073,6899852479376994861102),(1074,67102135172563114608607318),(1075,8781708627814328426662),(1076,122060220686486),(1077,1062978718233223343),(1078,1139547611231699122),(1079,1094504467595583658),(1080,8781690611216795689102),(1081,1094503917571162290),(1082,16912711777),(1083,1040432130981970062),(1084,1134992872366907451),(1085,1425559),(1086,130857387450534),(1087,66527366266918),(1088,16980476001),(1089,1053905541636317280),(1090,10469769243),(1091,16309330130),(1093,1139544311555596466),(1094,16912711773),(1095,138554371612844),(1096,481918149437284378),(1098,130857454854339),(1099,12550840474),(1100,963869288183464022),(1101,2454431560583041301546289728946210),(1102,2028404384168011861222355525255174),(1103,66528238903321),(1104,1053944579265749130),(1105,463901001343385614),(1106,463924643527843887),(1107,1071985919098314891),(1108,6383280599317666234513),(1109,1071985919098216587),(1110,139104059564125),(1111,837732759052410931),(1112,8412557571358731739286),(1113,57181114597393),(1114,1117027414004408500),(1115,3691397145),(1116,1099011911687307290),(1117,1071952929991499918),(1118,517946946456313882),(1119,968389381894357081),(1120,139094462693424),(1121,6510166030),(1122,138548934877277),(1123,16442663000),(1124,76473745596115677668245698),(1125,68726658138172),(1126,68726658039856),(1127,7084252354570109820987),(1128,8121122919),(1129,999917328870465671),(1130,68916963067816319242567830),(1131,968382781602865235),(1132,100615380688935),(1133,136352328163480),(1134,8634112159971199967296),(1135,864791196027125912),(1136,126455515504774),(1137,8486326530506415587462),(1138,2028404386284037923462673126735878),(1139,9150454355355659141272),(1140,8965662612559271223334),(1141,1094477526070509718),(1142,8966176068551893532811),(1143,133603213631642),(1144,133605831188693),(1145,136905573990569),(1146,139102985855064),(1147,8154384215269987958920),(1148,1269782),(1149,1094498968359362743),(1150,562985691509047322),(1151,68727597850712),(1152,68725986967626),(1153,30226244881179669325561862),(1154,1099011915513651410),(1155,8389140509),(1156,68727262240860),(1157,1053944577855856698),(1158,68726658187338),(1159,6174621755),(1160,247614305056154502556540813318),(1161,7181402141),(1162,7181451306),(1163,134702725243050),(1164,213009),(1165,3959660566),(1166,66527366488089),(1167,515043509127709532471063355532),(1168,68725986902042),(1169,385050),(1170,1099011914909311159),(1171,59380540907593),(1172,7248551984),(1173,794716),(1174,7248609377),(1175,1139547611231781084),(1176,1067482319538315442),(1177,12012937238),(1178,16309174453),(1179,180241),(1180,48384350666807),(1181,5838921754),(1182,10402586679),(1183,6510272585),(1184,1004403328727646255),(1185,794712),(1186,56630755123222),(1187,7895909093815544905814),(1188,134698295418968),(1189,66527366496326),(1190,102816283852946),(1191,1171478),(1192,66527702081633),(1193,9150422813660022513711),(1194,972895731106103367),(1195,5838921742),(1196,69521425955105635693035714),(1197,1053945129088696492),(1199,999917878962176135),(1200,6174687291),(1201,15905652833),(1202,71939609680746622754275463),(1203,127008761438377),(1204,3959832618),(1205,56630755123282),(1206,1121523315976691881),(1207,5838921778),(1208,1071983720075288745),(1209,869295345074798638),(1210,8389402704),(1211,15772475614),(1212,14832836705),(1213,1237051),(1214,1810529),(1215,6510313560),(1216,614085362801592058547415859383),(1217,8389402712),(1218,9003105551406370283594),(1219,9298276039463033012434),(1220,139104933011692),(1221,1024097),(1222,76473302905787504613982402),(1223,5369315345),(1224,50583038287901),(1225,9187550532427432255689),(1227,8966180598543021744322),(1228,68726456852557),(1229,972895731106496535),(1230,972895731105456151),(1231,14831853648),(1232,563016481593065532),(1233,128658297307310),(1234,56631359103050),(1235,53332488675387),(1236,16913375373),(1237,3959660558),(1238,102816283328594),(1239,102815948316811),(1240,133605831123122),(1241,8389484642),(1242,123615616849935886723506194),(1243,123617277192009961460531234),(1244,106114684526737),(1245,2028456387322249135360833805762570),(1246,8389484573),(1247,76171477315273469722001586),(1248,16979435613),(1249,8965919329282165276698),(1250,139104933011676),(1251,5030639290387257434695406313472150),(1252,4966195214),(1253,876561),(1254,5436432410),(1255,8966117537150907105427),(1257,121509726724252),(1258,3691200537),(1259,68726658236496),(1260,6510166063),(1261,9298230999068712870090),(1262,9298253517067185127626),(1263,544998784011919398),(1264,71938244396500788295458962),(1265,15089887047994768236578),(1266,30226355602178159979806738),(1267,247614305093043487104332652550),(1268,237582),(1269,1745010705),(1270,68727262240828),(1271,11677737034),(1272,309517956149306867213540851746),(1273,56630687957006),(1274,5838675982),(1276,73148203409410185166446727),(1277,68727597850727),(1278,12027736550504988753992),(1279,1237018),(1280,1269774),(1281,14160846940),(1282,20605488368702659740253697723727413314),(1283,1121529913046163637),(1284,563016481593196636),(1285,8121122857),(1287,999917324843294791),(1288,8965959893569615552647),(1289,3691102215),(1290,58830449516621),(1291,563016481593188444),(1292,1071983720075436198),(1293,9335146996966924705946),(1294,9335147005764091469994),(1295,102816082534539),(1296,129205166907531),(1297,8670974116327983480970),(1298,1135036311264428207),(1299,129205167038618),(1300,297140974714950986839901093940),(1301,999917878961209370),(1302,116010490167411),(1303,1237006),(1304,522480784196984851),(1305,8929061901822569136274),(1306,9187505488733838868674),(1307,14563418192),(1308,7121285473553404272764),(1309,139103993299117),(1310,1777761),(1311,139102986543277),(1312,139104932823221),(1313,139103993299149),(1314,1089970077414260850),(1315,1089973926376145066),(1316,9298276034515498328170),(1317,842273746773524627),(1318,9150454355904878149752),(1319,972895730300797011),(1320,102816619602074),(1321,8966117537701804040339),(1322,1121529913046393045),(1323,5838954551),(1324,1094477525197996179),(1325,1067478468093370536),(1326,74962182506742967994884294),(1327,9335169527061232910508),(1328,63227824889878),(1329,8965991420965225054342),(1330,63227824889881),(1331,139104530170037),(1332,139104597393585),(1333,16980476085),(1334,6980116528),(1335,102816082509963),(1336,138548934877272),(1337,9298275989428407902297),(1338,8781519470032237764750),(1339,53331817357341),(1340,7181402138),(1341,9150404769024406110233),(1342,6510313489),(1343,309521583849251543470790049826),(1344,15089733922307694616582),(1345,963865983540797489),(1346,1823994135250690054),(1347,4362559541),(1348,106114483224721),(1349,133605831155925),(1350,8781442908838572466311),(1351,483345),(1352,129205167055002),(1353,71939720181062681064751242),(1354,8781695141208057569449),(1355,133603213615274),(1356,8781708649256617066634),(1357,1058470172212674698),(1358,133603213394067),(1359,139102986313901),(1361,1040428282691272873),(1362,12550750355),(1363,106114483200145),(1364,1103514961828012178),(1365,8966135548799832473746),(1367,8486502191235264069766),(1368,71938244391981243870298246),(1369,71939609680754869359984774),(1370,589329282504820461436558229638),(1371,1139547611231584412),(1372,139104597213340),(1373,2129908054257763068531062230843426),(1374,29922832695026112912244742),(1375,1049460773398061206),(1376,26391433494545),(1377,76473708752175372957081754),(1378,1071983720074961031),(1380,136351925075995),(1381,9150422813660022513722),(1382,9335174031210079281335),(1383,1139547611231772898),(1384,1425434),(1385,100065759461390),(1386,6979715089),(1387,385046),(1388,3691372569),(1389,100065759461423),(1390,463901001410535438),(1391,9664462929),(1392,47832447180817),(1393,48384350765111),(1394,1171482),(1395,5838921775),(1396,1116976280136065116),(1397,12214534198),(1398,56630687907854),(1399,562985691509047338),(1400,163425616307353245215308726278),(1401,8929021365024385925136),(1402,71335294353921087464898728),(1403,8412584591307564245127),(1404,837768498281513018),(1405,71939498793112749145948328),(1406,8781523980229606236330),(1407,8781523980229606236333),(1409,68726657777681),(1410,1139547061408850093),(1411,1139547061408858292),(1412,864790096045736000),(1413,626471110940523609084204081326),(1415,136352328212647),(1416,8781690634858845749382),(1417,8966189605742276296870),(1418,1035945574924869696),(1419,8966189605742343676070),(1420,9298276039463032750258),(1421,130853629149353),(1422,121510397894802),(1423,9335151482422194176171),(1424,139104597393580),(1425,139104597393579),(1426,130307833036971),(1427,71937949244090909535092874),(1428,9335124487216131694765),(1429,1139539913509036205),(1430,102816082665626),(1431,15772401839),(1432,12550840490),(1433,68915671624575129729958038),(1434,9003105614084372316335),(1436,8120967193),(1437,9150621006132178526304),(1438,7181303878),(1439,7181303822),(1440,73450730043779953600913542),(1441,13355270158),(1442,968374537145409671),(1443,1058470169796796554),(1444,1089998668676251814),(1445,8929278042715825545325),(1446,8486321992267675230262),(1447,139100771754159),(1448,8781708649256550097071),(1449,66526963245073),(1450,67103352950441142543122578),(1451,8781690634856295686279),(1452,8781442908838773792903),(1453,1067475718978773158),(1454,589330187723269991831885406374),(1455,1071985366658310313),(1456,66527702081584),(1457,2515308503280075520234416035397666),(1458,9150404799260976144438),(1459,74959009283906837427200087),(1460,66527433515033),(1461,73146875099735434166681735),(1462,133605830836307),(1463,138554169589835),(1464,70428415494743934782554306),(1465,792729752825061391),(1466,69521425955105635021537414),(1467,69521204589670402100478086),(1468,1071984816164249742),(1469,563008783803490321),(1470,70730536080009972552138919),(1471,15503966383),(1472,34760307099620781576175645),(1474,1139547611231772845),(1475,1134986279256858705),(1476,1135043455740936289),(1477,71939831077705953421156518),(1478,4929100957977402469016370397888576),(1479,1071985919300223180),(1480,963849490866233370),(1481,15973834981),(1482,8486502191231237406803),(1483,1135033558256771143),(1484,1094498966211616915),(1485,71938244396500787288752267),(1486,9150657044280012767398),(1487,1040432130981437511),(1489,6510133262),(1490,1135043460975263849),(1491,9298230999068712468650),(1492,1117025763930816617),(1493,39549157744366023161490262293113553030),(1494,71939498851661743459262606),(1495,1004403333962997902),(1496,1116991675178483832),(1498,14160846874),(1499,85772310077578),(1500,12550594707),(1502,9298276039463032807607),(1503,63779392733271),(1504,130304678707373),(1506,589328374592813002418279235718),(1507,124806650757288),(1508,8412557571359201657000),(1509,1026919682631073959),(1510,133050571571281),(1512,247606446115881703097323814922),(1513,1058452577610760367),(1514,16617053857906804222867418794854334474),(1515,2028448957264014187378789700739106),(1516,70730720759141332610760839),(1517,9335169528711037665452),(1518,1058470170803429546),(1519,138550948364305),(1520,9335169527061232910513),(1521,9298230999068712509610),(1522,136904432869548),(1523,810742502202212376),(1524,102816082665619),(1525,1026919682631098536),(1526,25841073528846),(1527,76171292811793488703578290),(1528,4827782996726786494707997948919942),(1529,117659959230487),(1530,8633913996085943459883),(1531,1089954680828477532),(1532,98967590600800),(1533,102265050841115),(1534,8486186851289478258711),(1535,1035926881885814886),(1536,517970585956311087),(1537,463901001410535441),(1538,69520097465186833368743983),(1539,8117409660680814100507),(1540,4966629423),(1541,1425423),(1542,8781447412438468468878),(1543,1139544311555645621),(1544,138551350796352),(1545,265742617134940179),(1546,9335169496821240537242),(1547,1237039),(1548,14942159963120948363279),(1549,105563586273376),(1550,32989308665885),(1551,16711983320),(1552,9298276039463033053394),(1553,105564995961004),(1554,837769598330101899),(1555,138555110088899),(1557,1099011913835569335),(1558,8191327264458147258515),(1559,8744797145060078903469),(1560,720662262377971805),(1561,3154329617),(1562,102816485163155),(1563,20605488368702659740271712122236895298),(1564,1071952929991475265),(1565,13761721474687680520226),(1566,1135006073687965793),(1567,9150422813660022513686),(1568,123315045737123898500644930),(1569,8120967241),(1570,74962182506741865060286606),(1571,102816284008587),(1572,7896048723000072126550),(1573,5903665253400882323595),(1574,14362001489),(1575,8781708621766947094667),(1576,8781708649254805168267),(1577,14351864159359312551942),(1578,2029367053930761338907),(1579,9187573052624927580329),(1580,68726658187306),(1581,14564376662),(1582,14160846907),(1583,1450049),(1584,71937580309192385799610394),(1585,68723839295538),(1586,1094498968627724434),(1587,963839045505622033),(1589,1094443435437817915),(1590,7896075757243361075286),(1591,106114684526745),(1592,1071953480082833423),(1593,117659959230478),(1594,139102986641621),(1595,7896075754493575372886),(1596,4827792911429812183138106617438374),(1597,1117019159546200160),(1598,117657408552986),(1599,792729753094307879),(1600,8389402641),(1601,14351864157160289263626),(1602,117657408552975),(1603,1035945570160509014),(1604,8117409660680814100494),(1605,16617317549041412627748213487919570978),(1606,117269494144196338226921506),(1607,483375),(1608,6510215197),(1609,1171515),(1610,963870386016665626),(1611,1117014217985294433),(1612,794653),(1614,66526963793993),(1615,13724936101522781741108),(1616,67128468243458542767206983551720685602),(1617,76171477090065447249969249),(1618,950361788171845811),(1619,282281160218219465731658104847),(1620,3154460710),(1621,963870386016411698),(1622,1071953480082833430),(1623,117660629778479),(1624,563013182521401386),(1625,64684283546847403920375894),(1626,136353804386401),(1627,1269807),(1628,963849490866233359),(1629,517972787932512298),(1630,9335110969817562456221),(1631,130845172359183),(1632,1425430),(1633,8781708637711678005421),(1634,102816283992090),(1635,138548934877264),(1636,1269911),(1638,66526963794007),(1639,563008783803351057),(1640,6510272526),(1641,995398333932773533),(1642,9664462870),(1643,8781492448434943303822),(1644,117659959230511),(1645,117659959410840),(1646,819738700904022040),(1647,819738700904022030),(1648,5838856217),(1649,8781474434036165386382),(1650,626467180234297730427923038358),(1651,53332488675354),(1652,8412557569709464420508),(1653,1116978477548396558),(1654,128651249950816),(1655,59380137992239),(1656,138550948364315),(1657,1135043460975190112),(1658,68726658179154),(1659,5369282607),(1661,1134986277444886544),(1662,385053),(1663,134702188167317),(1664,1022435325195247754),(1665,8389402653),(1666,1089950282312065105),(1667,85772310036623),(1668,9298276008122253246514),(1669,123314123386405015289085977),(1670,8412557569709867106472),(1671,1026923531458674856),(1672,91812375379982),(1673,7181443101),(1675,15704227907),(1676,3154403342),(1677,1425473),(1678,9664462874),(1679,1425467),(1680,12483035183),(1681,12483674268),(1682,105565599039535),(1683,1071983720276967622),(1684,6510190618),(1685,10470252679),(1686,20771215915288153484462613428554760226),(1687,12483518599),(1688,102266795638811),(1689,139101979648157),(1690,626471110460746133581170401453),(1691,118477903405421912725274630),(1692,842259452384034912),(1693,10402054158),(1694,134156727894211),(1695,73450914538226897512505494),(1696,133603213615258),(1697,42041866005990771028660504276531085462),(1698,1135035756072149085),(1699,1099011914909302966),(1700,9003105606937009897652),(1701,71635238106271946609098888),(1702,74961592138866218084008086),(1703,873801143456866438),(1704,7181443086),(1705,7181443119),(1706,9298276038913544888408),(1707,9335110971469245931693),(1708,76171477315283363783172269),(1709,6979706897),(1710,544992186270605329),(1712,76170960360533007784083472),(1713,563016481593188412),(1714,76473524077542662844252320),(1715,15503966254),(1717,8670811988390934077609),(1718,9150625516330419552422),(1719,9150625516330956480680),(1720,9150548933145246498936),(1721,15772401710),(1722,98967590600792),(1723,74961592138865117901643959),(1724,1062978719843737770),(1725,117660697682094),(1726,76171477315288311585497263),(1727,136349106503768),(1729,1135024762164027481),(1730,133050571571215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575694,get4 s2575694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc44582030501 0x92459782ab102e 0x17ba124c01d063e 0x1fe43c782818b7e) (w 0x16da18fc7bf17f2 0x18445e385010212 0xb9418f43418f1e 0xc4c09689a305be)) (q (w 0x2d74129431f803a 0x2ec423a8bf887ff 0x20ac070443d8e0a 0x135435040e19ae2) (w 0x35fc23b8b3b1056 0xb9c23b80e102da 0xb946ba40e18492 0x38416f831f109e))) (q (q (w 0xb9442782df087a 0x1ee2070c31f01c2 0x13044a1843d9056 0xdec0d3887e888f) (w 0x146e17387fa8993 0xdec2d588d90a25 0x144e2328469081e 0x7449589c11259)) (q (w 0xfdc1f545378a5a 0x186c1bd8859076e 0x36c06e808108d2 0x49c48d816301b2) (w 0x153e38387890f6a 0x153c370816d035d 0xb9c35f84810912 0x2cbc29b875f0f76)))) (q (q (q (w 0x1ec353453788da 0x324437583ed02da 0x1f843df83fd076e 0x92428d8b2f0a6e) (w 0x386223831f01c2 0x2ec424382e717cd 0xb7c42782e50e12 0xc7c11d844701c2)) (q (w 0x9264e586a681c3 0x146468085ad08d5 0xc4c096878b1a6a 0x18c10c8b231af6) (w 0x6ac15588170646 0x7407089770c32 0xc4c0968d20803b 0xb946b2401d803a))) (q (q (w 0x6ae16f835317c2 0x760708b7f0039 0x2faa070c37b1295 0xd846bb431f8406) (w 0x22cc6b0444786ce 0x1394289446b8a5a 0x146e0468c4e8a27 0x1fec53989fb0d91)) (q (w 0x353229bcd55090e 0xab407f85b90886 0x1bf2221c42514a6 0x294458c454f9032) (w 0x160e15588ed09de 0x238a2cdc8e111d5 0x160a2e3c2a901fe 0x364189854f11f2))))) (q (q (q (q (w 0xaac6be844311c6 0x32d400e85370c32 0xd2439889e28a6f 0x1ae435b89990cc6) (w 0x29cc3fe86c10d5a 0x121c23e84831596 0x14de00e85371286 0x153e07a88e11495)) (q (w 0x3f42328a2d11c5 0x1e0c3bf87730b82 0xc4c23a846d1032 0x172e07e88648b93) (w 0x250c29b801d0b91 0x1e0c4fd877e8b93 0x2f5c5b046078ef6 0x266438b87990fb2))) (q (q (w 0x13ec2f585c11696 0x17ba321c48308fa 0x310450b46759752 0x13d41a7808913c6) (w 0x19d42d2818106b6 0x321c07e8465081e 0x11d423687310c86 0x3f4289435b8906)) (q (w 0x1f743f38d830fc6 0x74597860706b6 0x14dc4a185c908da 0x144e0c48bbc86b7) (w 0x144c2c1813d14e1 0x160c09e807d08ea 0x35f42cd854f0a26 0x1f629b835b0c32)))) (q (q (q (w 0x144e16e80c91465 0x21640d981370c35 0x12d44cc887f0952 0x1d6437e852d0092) (w 0x1ddc37d877b0f06 0x11f418988190ede 0xdec2078a530906 0x79c07e846508d2)) (q (w 0xd6c4a1846d08ea 0x4de00e853700fa 0x6ce3c18cf50ef9 0x13d433189e3069d) (w 0x1fc43f9850d1332 0x232a1adc7310a5a 0x1d943eb8331096a 0xdec241847d06b6))) (q (q (w 0x79c07e846d08d2 0x2cf21adc01d08ea 0xd6c3f1858387fa 0x103c09b8b2f0366) (w 0x3f4232846906f6 0x250c236847503ce 0x1f600e853700fa 0x1b6209bcb390d6d)) (q (w 0x1ddc3b7813d1702 0x357434b41b38df6 0x5a4625435b8626 0x10ac5c0843f0db2) (w 0x6cc37d87770ede 0x1bf42cd835b0efe 0x1dcc2a780fd08ca 0xc4c4a1846d08ea)))))) (q (q (q (q (q (w 0x6ce00e81370ef6 0x11a41bd83fd19ed 0x6ce68d81b286b7 0xc9419182a90309) (w 0x14de07e8cb2887f 0x1d922a7c013087d 0x206409b45c98ffe 0x79a09bc313003a)) (q (w 0x7409b80fd0d0e 0xd6c0f341378366 0x4dc4a1846d08ea 0x4de0d98313003a) (w 0x13642cc854d1409 0x11f429684ad0952 0x11940f341b38906 0x250c1adc46d08ea))) (q (q (w 0x1aba2a6c0bf018e 0x1b7a303c0bf0a6e 0x6cc07046439932 0xd6c0f3840f08d2) (w 0x3644a1846d08ea 0x1ddc3b787ff026a 0x17fc070c77b0eb2 0x36407e8c3e8ceb)) (q (w 0x1b4661d85d08d17 0x17bc1a5834f057a 0x69c27a8a330b42 0x14b43f9887f1296) (w 0x278c19583168e13 0x198c30d834f015e 0x4d400d8d2910b2 0x1f0c3b285c9103a)))) (q (q (q (w 0xdec384870f0f22 0x120c0f3868b08d2 0x250c236847508fa 0x1726024800b003a) (w 0x19d600e86750bfe 0x19d2345c10b1a99 0x19d609b807d14de 0xdec4a584f50365)) (q (w 0x190c2328469081e 0x20ac236847513fe 0x1b920d9c52d0fe2 0x17fc09e81b31932) (w 0x172407041b38242 0x1f42ff81b3003a 0x10842dc407d8cea 0x6ce3c3843e81c3))) (q (q (w 0x11d40d98447087d 0x153c33041b39056 0x132428941b38366 0x3fc529835b08d2) (w 0x153e2e586ae8993 0x11d424381e70992 0x54a264c82b08da 0x22a435045c982d2)) (q (w 0xd3c5ff86e504de 0x2f40de82e114ee 0x294c1ad8513081e 0x11d43fd81e701fa) (w 0x19843b2894308da 0x740d984c90ef6 0xc2209bc07d026e 0x153c0c981970216))))) (q (q (q (q (w 0x21920d9c44b088e 0x20ac23a84870c0e 0x18b4079435b8cc2 0x27a40b088590036) (w 0x11943d386df1a52 0x11d4243847d0906 0x14b43f8882b08da 0x33343d544478596)) (q (w 0x111c37284b7155e 0x2fc05581210276 0x4dc03e835b018e 0x4dc2a6835a888f) (w 0x1f600e807d088e 0x1cea09bc70b0ef9 0x1f400e87811032 0x10fa223ca6f06b7))) (q (q (w 0x111e03e84470f3e 0x167c25984b11575 0xcb419583fd1256 0x1f3c3ce871b069a) (w 0x1dac3ed801d0f02 0x2692264c07d088e 0x24ac258893f13ce 0xeac1d480a28a9b)) (q (w 0x15340f384690726 0x36400d894308da 0x2340348801103a 0x132412d826f0d4e) (w 0x1f3c38d87150dd6 0x1dac1ad801d0f02 0xeae03e87db088e 0x115a223c0b10cd5)))) (q (q (q (w 0x11bc24f89030036 0xe044f989a51256 0x1c6c1fe8943127e 0xeac33980ab0f9e) (w 0x132603e87db0f62 0x50e26e81430951 0x6f416381190611 0x109452982dd0196)) (q (w 0x240a065c0ff055a 0xfbc3f78395010e 0x10cc369837b0726 0x250c495842308da) (w 0x3fc0658aaf07fa 0xeac33980ab0992 0x1f3c38d801d06b6 0x162c28d40cb80fa))) (q (q (w 0x58406c814286b7 0x4f464c86ea8757 0x196a211c0cb00fa 0x269c07680e70962) (w 0x1e7438d8d291002 0x24fc02481210f9e 0xeaa264c7b10ed6 0x32c21184c90242)) (q (w 0x2ed4557451b80fa 0x1dac09087ff01b2 0x1f8406584230992 0x323c3b544c980fa) (w 0x121406d8bd48a9b 0xb841fe86cb09c2 0x19bc0de8bc71002 0x162c5ee825504b2))))))) (q (q (q (q (q (q (w 0x12cc264854d0e76 0x1e7438d851b0962 0x17403280490f9e 0x1f4065842300c6) (w 0x108e67387b08093 0x4ec37584b70756 0x1f402486730242 0xcac14c43ab8196)) (q (w 0x12b418c831b082e 0x193c313804f009a 0x3b4258865f0cc6 0x24fc4008423103a) (w 0x1e7438d87b11a52 0x1dac05581210f9e 0x743c082cb155e 0x12433980c7017e))) (q (q (w 0x12603e83ab0196 0x10ac1b7843916e9 0x5fc0c085aa80fb 0xeae0ba811e8197) (w 0x1df2211c5c70365 0x1ce3bd877f00e6 0x302203ec07d155d 0x29bc21f4439876e)) (q (w 0x13260d9883c887f 0x50a28dc063102d 0x3145cc4143896a 0x153e22089588a9b) (w 0xf522e3c8f1099d 0xa145b643d58836 0x172e1988c6a8837 0xc7a303c1e50505)))) (q (q (q (w 0x18b612b825903ca 0x27e2321c03708d1 0x176c0704675800a 0x2eb4426800c81c3) (w 0x1c2621285bc8da7 0xd742304729855a 0x349c52e478f86c2 0xd9c1ae880e8fe3)) (q (w 0x62468089ce8fe7 0xcfc465484389e6 0x23cc46f85b6909b 0x21962b6855490af) (w 0x1b7c3d6884d0f65 0x10ec22285ba909b 0xd840098aaa8b77 0x8540c2488986c6))) (q (q (w 0x224e53c87e29117 0x1b643be80970f05 0x22c53a8312812f 0x37c49b46d980ea) (w 0x22ce38e87ba9153 0x232a46cc40f12c1 0x15b42aa8a790622 0x237e06f87fe8623)) (q (w 0x270a188c3b70621 0x13f45c7470d8e1a 0xdb41b784ce91c3 0x4d4198870c91c7) (w 0x23e609a870c91db 0x24fe04782ad0309 0x265c27683dd0b8d 0x20741f3890e8b8f))))) (q (q (q (q (w 0x29e43dd495d92ea 0x266614288b6932b 0x268e00280c116ed 0x11142dc82e91062) (w 0xcc43be49a58876 0x1df2386c70d14f2 0x4d438643118622 0x22c0ff470d895e)) (q (w 0x2c4325831b02ce 0xcd43358663016e 0x31ac23e83b90766 0x327409a890f12c2) (w 0x1eec3e387e112fe 0x16842258d170e3a 0x270653e86a28c97 0x282a325c4af0c95))) (q (q (w 0x24b423e89f10c02 0x1dd4296897f193a 0xccc37d876f0ef6 0x1e02300c8f90662) (w 0x171c30087bf0b96 0x25622e5c64b095e 0x238c257860191b2 0x34723b7c64b0b8e)) (q (w 0x270e0b6816b1712 0x19bc0f28935178d 0xec44ed89c306a6 0x12bc25484ab081e) (w 0x1dbc30b813509a6 0x1c322e5c64b0b96 0xe7c3ae464b8b8e 0x1dbe25788d88ebb)))) (q (q (q (w 0x10b405b875d0cd5 0x4d44b0897f0636 0x1dec3ba84e303de 0xf141e985610aca) (w 0x133c2b584f90662 0x16fc22286050c12 0x221c4ac86170a8e 0x192c38688e30ede)) (q (w 0x172c2d084af0896 0x192e6478d668c0b 0x151a386c0c10db9 0x14542da4547983e) (w 0x24ac45945158bfa 0x1dbe25785c70ebb 0x347249ac66f06a5 0x12bc0b6813512ba))) (q (q (w 0xbe449a8af492bb 0x180430b875d12ba 0xde42ec83dd07a6 0x134c4718547134a) (w 0x307c18584af0ede 0x11822e5c5cb0c0a 0x162c18944618a2a 0x181654786a88c03)) (q (w 0x12bc3b7c92b0f81 0x137445945cb8b96 0x33b249ac46d095e 0x1dd24aec60b09ba) (w 0x2572476c98311da 0xc4423684af0662 0x35ca188c4af0b96 0x13743ba834904ce)))))) (q (q (q (q (q (w 0x172c23684af0622 0x24d649a85ca8623 0x6b43118c830ffd 0xee4207898709c6) (w 0x243c4b08333066a 0x1ee43df874911f2 0x743da87890e0e 0xc4a199c46d12fe)) (q (w 0x237c3a4433584f2 0x125435f82e911f3 0x110449a85c70666 0x25e418884af0b96) (w 0xbdc5e343118b96 0x23b40b582f1109e 0x12bc24e89870046 0x238c22c84d308da))) (q (q (w 0xc462e584410622 0x1374199c8350ee9 0x23b62e5846d095e 0xba426e88f90d7d) (w 0x12bc188849511da 0x1f02188c5cb08da 0xc462e5831112f2 0x1d722e5c38b1035)) (q (w 0xf9c40e475d895e 0x184240dc4ab09be 0x2f1c16e85af185e 0x3f417581cb1ade) (w 0x147a476c02305c2 0x13f427f888708b6 0x3dc08f48f98c2e 0x1fe43684935819e)))) (q (q (q (w 0x17fc1a5834f0656 0x1b463df87070f6a 0x13b41ee866709a1 0x2364482495d932e) (w 0xc4425789970c1a 0xc442d087750da2 0xdb44e946d18eba 0x12bc09a881a91b3)) (q (w 0x3645278960932f 0x265c36849a58ffe 0x270e21d8ab88da3 0x1b442ea846188c2) (w 0x199c55c49cb8622 0x17544e589cf89de 0x1b724e5c3110da2 0x13bc5b885b7084a))) (q (q (w 0x272c265853d157e 0x17542fe8c1f0616 0x2afa36ec3110da2 0x10ec55b497b92f6) (w 0x27461a787749397 0x2dc44e5897b0995 0x17f460f86dd12ee 0x1b7618886d10baa)) (q (w 0x1c3622e870d1071 0x270c28ac51508cd 0x273c185870d0baa 0x20644a048398baa) (w 0x29a412983131166 0xb5c16081091066 0x14f427785b71a8e 0xc2c25788390996))))) (q (q (q (q (w 0x17542fe88f3183e 0x1b7430b83110da2 0x23644ae85468dbb 0xe9c4d248398baa) (w 0x17f436e88390996 0x12bc36885d5183e 0x2cbc68f46d18622 0x268c2de46dd8eba)) (q (w 0x25ee4ea86be9073 0xdc36c49c38e92 0x24641c9869d13d2 0x265c09a86e1134a) (w 0x257446c8617095e 0x1b7418886d10eba 0x1b760b680a48db3 0x347c257892b035e))) (q (q (w 0x22ca368c6d10db2 0x257441346d9895e 0x1b4436c87bf08da 0x17ec21e475d8622) (w 0x1edc3df875d0996 0xc44368846d0db2 0x10f44bc86d0887b 0x17ee2208ab8887b)) (q (w 0x1b4421e83110baa 0x1b6442484ca8db3 0x1b4421e84910622 0xda41b584ce8623) (w 0x158453c8796887b 0x18342ea89810c2e 0x22242da8135087a 0xd841ae836b06be)))) (q (q (q (w 0xc2c188836306ce 0x20944924311895e 0x1c642df89848923 0x166a368c3b71212) (w 0x2752321c8eb0c86 0x146c09f46d98252 0x209e04588a28ebb 0x260635081b10d25)) (q (w 0x22c3bd88a30e81 0xa941018108930b 0x26966168b54932f 0xc8a4e5ca1f14c5) (w 0x2a324cbc325132e 0x6144f049cf839a 0x273c4e5813d0276 0x2556207895493a7))) (q (q (w 0x11f433549d587e2 0x1a4036821893b7 0x73c08088ea93cf 0x18c09d818493e3) (w 0x27c44f9c81711de 0x1ee4250874893ef 0x1afc454869c8943 0x4ec0c449f98e92)) (q (w 0x1f0436887ba9417 0x117447546d19256 0xe340e68528941b 0x6141904a2d8b1a) (w 0x272c09dc8230276 0x163429f49cb943e 0xc9409e88228a7f 0x26cc3dd4a4f8642)))))))) (q (q (q (q (q (q (q (w 0x4f45054a5d8f82 0x29c634887ae9417 0x4ea53ac56d19dd 0x26bc006413b827a) (w 0x2a3626e8ada935f 0x612377c2ab0ddd 0x16c42a34aa1841e 0x12bc3684aad92b2)) (q (w 0x2ade0a683528da3 0x12bc55dc92b0ebd 0x20bc35a4ac78622 0xd3c12d8afc95eb) (w 0xf741e9886a9603 0x252c4ce82d090d7 0x267649587b90e92 0x2674586c92b0f7d))) (q (q (w 0x30ac2dc84e3050a 0x10ec22288f10882 0x12bc2e3886b099e 0x153a478cac70da2) (w 0x2ff4167454f8876 0x29ec26e499d85a2 0x267453dc7490d66 0x2cde4958748933b)) (q (w 0x6c40f787330a1d 0x1e043a089850a5a 0xf4c1898d1b0ef6 0x238c2a784cf07ba) (w 0x1cce47886d10b8e 0xd6405b83b90535 0x4ec25484ab002e 0x168419d83230242)))) (q (q (q (w 0x4ee1a5828502fe 0x4ec14dc92b0ee9 0x1ccc011899d0ede 0x134c18884af0626) (w 0x1b442e388f1158e 0x103c41285b88277 0x12bc19181210952 0x1fac25043b98a9e)) (q (w 0x1cce473816d1256 0x50c3ee476f8626 0x50e16781b10942 0x1d543a48d5d0e9d) (w 0x9ec09081430d26 0xbdc12d8007144e 0x1dbc0b580fb06a6 0xee414282a51046))) (q (q (w 0x238c1898a21095e 0x2b1c09d86d10b8e 0x22e20a1c8f109a6 0xc8c47381210592) (w 0x1cca1dcc4af19a6 0xc4c25783b9054a 0x134c09d81430046 0x1b442e388f1158e)) (q (w 0xdd41bb84ce8277 0x70c1708bc68287 0x340432188eb093a 0x330c2b282150846) (w 0x108e2af88168773 0x12441ee83d30772 0x171c471854f099e 0x111461543b98da2))))) (q (q (q (q (w 0x28453844918876 0x166c475802f0143 0x330c2b2845d03de 0xee430b8cd30626) (w 0xf7c1ee83d909a6 0x209461584cf07a6 0xaac36885c70922 0x50c09d82ab17de)) (q (w 0x4ee3688ac711e2 0x2564556840f1359 0x11b424a8a8c8773 0xee618984af0772) (w 0xf664ac85ad0a8d 0x2b1c43583b90275 0x238c2e3854f099e 0x24ac56d43b98da2))) (q (q (w 0x1cac47982fe87bf 0x200a250c43b088a 0x11142a344d3854a 0x50c47184cf146a) (w 0x8c1ef83128287 0x12bc55d814310d6 0x1b442e3813b0622 0x99c3d741438772)) (q (w 0x40444585668773 0xf6632183d914a6 0x18641ec84230ddd 0x21ac1e983dd11c6) (w 0x171c0a18491099e 0x2f921ecc6d10276 0xf6430b85611986 0x124426783dd07a6)))) (q (q (q (w 0x50c368813b158e 0x6c429688e88277 0x13741fa89da8287 0xf6653c80b509be) (w 0x151a1efc90b0ebd 0x2dfc66044238bf6 0x16f406c8932888b 0x12bc38c840f11aa)) (q (w 0x189a2e3c7e1099f 0x198c040808701ca 0x1b4602f88228bf7 0x2c04377c1ef1229) (w 0x1c6420785b509c6 0x1b8448987ba8e67 0x4ea3b7c4af1256 0x2cbc68d47af92ba))) (q (q (w 0x2c02445c76f1007 0x346c30b88b98422 0x222e3b78ac71116 0x222c471c97d0ee9) (w 0x23a65bf8d1a9117 0x12bc49584cf0f75 0x222c42484cd09de 0x1c62267c8e90276)) (q (w 0x1d2c3a4875107b2 0x12bc22584cf0eaa 0x212426583950b42 0xf66401813b1116) (w 0x238a0a1c1430f71 0x2d6c50e43d987b2 0x15041c380070406 0x272c0e68a2d17b2)))))) (q (q (q (q (q (w 0x1cca267cd1b1092 0x1eec3df87f90502 0x212426584cf1256 0x222c09d83d90c2e) (w 0x1b1a140c4af158e 0x106c4ce473395b2 0x13bc399841b8e32 0x1ccc20d87508e67)) (q (w 0x13bc14083130046 0x212426584af099e 0x4ec4458ac707b2 0x303c2a08a228503) (w 0x106e1c484ed1012 0x2cdc586892b0285 0x32f445c83130836 0x185c25782811442))) (q (q (w 0x2b1c1ec88490996 0x12bc14d813b1116 0xa061838b208287 0xa6e2af85591439) (w 0xf6621285b11299 0xf644ac885b0939 0xf741e985670416 0x199c46c84d11572)) (q (w 0x17fc3b787af0536 0x4ec0a18ac70c32 0xeb446985248837 0x16c46a189a50206) (w 0x53454e83230b5e 0x186414085dd11ce 0x8b452743ad8712 0x5ac2e583531076)))) (q (q (q (w 0x212426584cd075a 0x29ec2f885c6875b 0x16fc2d889a508da 0x239c0a683230502) (w 0x303c2668849095e 0x50c20d83ad09de 0x353a140cac70276 0x172c1a9883b045a)) (q (w 0x305c46a43ad82d6 0x303c473814d1586 0xa04597829b0626 0x106c26684cb075a) (w 0x2b1c0a188490c32 0x9d467442818276 0x2ba44fc429b84e2 0x12bc1c388e702da))) (q (q (w 0xeb609d81430ede 0x5ac011884f1075 0x50c563876f075a 0xa6a1d6c2810276) (w 0x8441908afd054a 0x2dda14dc6171092 0x127469584251772 0x3860708323129a)) (q (w 0x106e13e827b19d1 0xf74267c4090145 0x4fc02b856500ba 0x150646c83250caa) (w 0x15662d7855d0c21 0x13441e983dd0ac1 0x7ac2a0455f8cce 0x15640b883410836))))) (q (q (q (q (w 0xa9415788e70b5e 0x157c46c884901c2 0x1ebc14d80230c2e 0xa0409d8ac70286) (w 0x9d408440e1875a 0x8441908afd054a 0x1574535429b9092 0x334c473841b981e)) (q (w 0x78c01c45418642 0x16d422c845d075e 0x24c2ac81070c1a 0x5340b683250816) (w 0x424473838b0082 0x13342a082a51046 0xa6c51088490996 0x185c1d680e1197a))) (q (q (w 0x4ec56381430502 0x38465e829b0046 0x4ec1408617075a 0x1282020c143158e) (w 0x2b1c049cab90882 0x38609d80410baa 0x1042ea854f1571 0x125423088d90276)) (q (w 0x4ec02085d501c2 0x24e2ea809281c3 0x80c4c4823515f9 0xbd401188f319d2) (w 0x185c4258093092a 0x1042ea8ac701c2 0x34ac08140938276 0x2ae42a3843b0a2a)))) (q (q (q (w 0x296c1928aa511b2 0x28d447982f305f6 0x24c308884907ba 0x4ec02085d5158e) (w 0x61c09e81528127 0x2afc2e5810f0226 0x185c57e802281c3 0x21b442b82af01c2)) (q (w 0x29a459284ef046e 0x28d42fe853d1642 0x2f1a070c5d51092 0x2b3c2be855d1662) (w 0x1754266854301c2 0xc92070c8490996 0xd0452d8a69156e 0x132c2a180e105e6))) (q (q (w 0x175404989891092 0x10609d8ac70082 0x24e36b89130ecd 0x23ba070c311095e) (w 0x23ba09ec7290eba 0xa0626481438a36 0x104563844b13e2 0x163c5a282808537)) (q (w 0x1864155844b0536 0x2aba140c041158e 0x3d439488430a32 0x140058443084a) (w 0xa0602086190502 0x298c4e380ff027d 0x27c44768a6b0286 0xa6e24884d107ba))))))) (q (q (q (q (q (q (w 0xa0414d84ef0279 0x4f60208ac70276 0x86446d80230b95 0x21240a18b4506f2) (w 0x4f426689f3102e 0x4ec56382ab0922 0x50c0d9413d8082 0x110c24e86430202)) (q (w 0xbac003859a8367 0x21ac0d980fd05c2 0x23644ae84d106ea 0x4f409d87250922) (w 0x29c20d9c041158e 0x308c014802f013e 0x4040f7831311d6 0x27cc40b814d02a2))) (q (q (w 0x1c940d98b2f11de 0x546020813d158e 0x340447581c30b35 0x1594535821519d2) (w 0x13441ee83d310d6 0x1244425855f12ba 0x185c09d80410e4a 0x70c20d83088367)) (q (w 0x205c08088eb1a7e 0x6cc26688e113e6 0x4f456381510c2e 0x137209ec0410276) (w 0x4f43af82e71596 0x54625783110082 0x14740e1c49d08cd 0x1ca452582e709de)))) (q (q (q (w 0x23644a683d901fe 0xa0624882ab1572 0x4f41408cd30355 0x1040a882ab0276) (w 0x18644bb8b0a8357 0xa0615583210422 0x27cc16f810119c9 0x84414081b313ee)) (q (w 0xaac19081ab0e4a 0x10409d813d02a2 0x13bc16c886c827b 0x28d42fe853d157e) (w 0x10407084cd0996 0x1d8c09d813d0baa 0x280c23340e18622 0x28d42fe870d074e))) (q (q (w 0x244c36b84cd0996 0x1754257876701c2 0xc443b1813b027a 0x150c1718af881c3) (w 0x1d8c2ea8b850996 0x23644ae842282a3 0x10418880e102a2 0x38609d813d0baa)) (q (w 0x2b344f881430311 0x5462ea8c2b084a 0x544277872517c9 0x10409e80e1159a) (w 0x36445f40418276 0x1bd41ae82d10be2 0x24007801311f6 0x16d42df85bd050a))))) (q (q (q (q (w 0x17543cf836306c2 0xd843ad843d0b6a 0x106188804106c6 0xb745a280ff0309) (w 0x2c6c5988b3281c3 0x18b4189413b8c2e 0x54612a8312827b 0x1cfa0d5c3631a79)) (q (w 0x175c47941b3980a 0xc401383ae8503 0xc4601781d68537 0xd0617c82f315f5) (w 0xdd60b087ff17f5 0x291a1d3c2f3148d 0x80c38243ad833e 0xbcc424831e87a7))) (q (q (w 0x19d218fc2f9074e 0x80c11c43a7805a 0x11fc242866287b3 0x106e16482fe87bb) (w 0x5ca211c4b10af1 0x167221ec0a300da 0xf3e20184df079e 0x11061fa84b309bd)) (q (w 0x412221c0db0c4d 0x196a082c0030016 0xd2a05ac42f016a 0x29a230cc41136e) (w 0x18543f3443d887a 0xbdc1788a448923 0x12860058b9a893b 0x13262c582111175)))) (q (q (q (w 0x26da266c1f70635 0x14561a7834b03b6 0x1bf228cc08d19ad 0x72c294451b8202) (w 0x15064a087748a7b 0x73e30b81cf12c9 0x185c03a808b0279 0x153e20b84ac827b)) (q (w 0x2eaa2acc4e50fc1 0x291a2afc00d000e 0x89418c45679662 0x22c6b9422b8456) (w 0x166e3c787868b1f 0x115a04cc099084d 0x1c543704427882e 0x41a2e3c7750ebe))) (q (q (w 0x2faa1e8c56107a2 0x2eb412b45d7840e 0x1534632460d8c2e 0x19561db854e8c87) (w 0x12b40b383e908ad 0x1c361bd8b488ceb 0x23fc06e84890a75 0x12ee25d812902c2)) (q (w 0x14ee41e8c491869 0x1c960f382e700ed 0x1cce23689830f49 0x188c3adc0811905) (w 0x1e9c1a58731067a 0x7643a387850e06 0x1dcc090816302c2 0x132c63a849a8ebb)))))) (q (q (q (q (q (w 0x53c08f43a5874a 0xe463e809f074a 0x1ea43c3816300ea 0x1c94624803f0242) (w 0x332417e81e103ca 0xe9617b875d0f66 0x3440a78d4b0e09 0x17e416483008937)) (q (w 0x11b43d286f10997 0x1cce39987b28de3 0x47a378c3a50de2 0x58403a80d90936) (w 0xe94378812102c6 0x126e3928c49007a 0x2a0a378c34f0ee5 0x3440a7870507b2))) (q (q (w 0x1844399414f84b6 0xf661d2849b0996 0x53c1ec89ff023d 0x4843b9849b0de2) (w 0x1c94624803d074a 0x2a9c1788704829f 0x5a40a7c3a5029e 0x1d4517811e874b)) (q (w 0x64c046863c87b3 0x33c17b87730f0e 0xf660b4804307b2 0x1dcc1ec808f0c79) (w 0xbdc37843d985ee 0x125c2cb87b08937 0x1e943d4878700de 0xf6423682f70ee6)))) (q (q (q (w 0x2a43fa8156892f 0x5a43d48787092e 0x2a61ec83a50086 0x2a6054825b0935) (w 0x29c1f9899f02a9 0x10c3d2816903ca 0xe21d2c0a9074a 0x1bc0c983790746)) (q (w 0x7940f0809f00d2 0x34c0218169021e 0x2a43d48787019e 0x79405340d3874a) (w 0x10c0b480a901a6 0xacc44b8076814f 0x29c3d48323132e 0x5a40a7800500ee))) (q (q (w 0xc9429d83d28153 0x5a40a780a9143e 0x20f2054c077014e 0x1b40a980cf0412) (w 0x34e0b4814f00ee 0x3440a980690a75 0x29c0b4814f0e0a 0x1cb2034c0d300ee)) (q (w 0x2a406c80d395ae 0x1b44be81568153 0x43e0b480d10e0a 0x43c0aa8979023d) (w 0x1e94034803d0152 0x1a60b4814f014e 0x15ac2b689890f65 0x80c1388afc814f))))) (q (q (q (q (w 0x43e20d85fc8153 0xa9419081ef0aa5 0x13b43d680a709c6 0x2a8a053c077140e) (w 0xd3412d855303de 0x1754590414f8ada 0x1542a941538f66 0x53c19d833d121a)) (q (w 0x54c18981d90ada 0x315c29f87ad09c6 0xc2c3d388190626 0xbe403b87730332) (w 0x53e62688cc80ab 0x2fcc417823d05a5 0x1d1c0a782fb0d7a 0x48464a41538e5a))) (q (q (w 0x1754419832505f6 0x1dc3d681530f66 0x54e05380550e0a 0x16241df85f70cf1) (w 0x32bc02a815309da 0x2c0c3d941538e5a 0x1a6c43789890f5a 0x278412d8273046a)) (q (w 0x16344cb8be90406 0x29c02a870502a6 0x15603b87a90f0e 0x274a053c14f0f59) (w 0xc4c34d86df0b1a 0x1dcc133826f120e 0x53e12d80770f0e 0xc4c36f8c7708ed)))) (q (q (q (w 0x1e941348c6709aa 0x5b423b894682a7 0xd4c0a9869b02de 0x1e9412d8055029e) (w 0x31ca053c7b3014e 0x70430680751076 0x2dfc05483870e0a 0x1dc3d487870b1a)) (q (w 0x1a6c1348814829f 0x1dc0458c7302de 0x53e053814f0e5a 0xc9439681211721) (w 0x1c141f28a89109e 0xd4c53481e50592 0x29c03b87a9029e 0x53e65f82d2814f))) (q (q (w 0x206418984d716fd 0x1c12053c0a70ee6 0x13b46ab8c0f12ce 0x22dc01186bc82a7) (w 0x54c2768b19050a 0x826063842882a7 0x8f615286430645 0x1d1c276897702a6)) (q (w 0x15603b80a700aa 0x54e6ab82351449 0x1c140e082431545 0x154108886f02a6) (w 0x13b44bb8589047a 0x94a02ac077014e 0x137a053c2550622 0x324159423d9a16))))))))) (q (q (q (q (q (q (q (q (w 0x216c0b78a888487 0x159c1188b068623 0x1a6c2968d5a874b 0x17fc17d83110f62) (w 0x1cb402a87ab19b2 0xf4e03b863d0ee6 0x216a069cbf301a5 0x34c17d82f1074a)) (q (w 0x18f43b985ff07a6 0x26242b340d380ee 0x2fca1d2c22d046a 0xb4c1a9869b02de) (w 0x1d1c11f825b04d2 0xbc463643d38e5a 0x1a6c65c8bec87b3 0x300c34d441b82de))) (q (q (w 0x106c1a98a8904b6 0x1542b3441b8e5a 0x1dc3a3841b0f56 0x7bc1e9441b87b2) (w 0x5bc03343d38836 0x159c1f2835318de 0xf4c0d887ab00aa 0x1ea43a382f105ee)) (q (w 0x1dc06987b30e5a 0x1cb4657872d19b2 0xd0c15c82ce80cf 0xd2c1a7822704da) (w 0xc2c38187a7028e 0x1d6c0b140d38bfe 0xc8c09087850e06 0x188c16782d3050a)))) (q (q (q (w 0xd3c113833904da 0x1b7c38187a70696 0x1dc3a3877301a6 0xb4c0348bf281a7) (w 0x241c13786df0d36 0x1dcc06987b3069e 0x31dc5f940d38e8e 0x1a6c0b780a487a7)) (q (w 0x230453e40a598ce 0x80c41d4407880e 0x2fcc05287b30642 0xb4c14283d30dbe) (w 0x19c3a38077059e 0x2d3c44c40d381a6 0x32121e9c353109e 0x2943d983d302de))) (q (q (w 0x2fcc0b18c770dbe 0x48403b806702c2 0x1d1c1ec8caa814b 0xc941018323050a) (w 0x29603b8067014a 0x1b7c3d984c51099 0x80c17e870487a7 0xf6603b8067148e)) (q (w 0x106e0cf85e11641 0x10a21ecc54b07b2 0x13bc2da85df0e02 0x316c1ec80550baa) (w 0x137a02ac0770a96 0x18a432f84bf0806 0x11f424183390322 0x165c1a5826d04d6))))) (q (q (q (q (w 0x1c0c3d387b1069e 0xf6605287730f0a 0x138211ec23d09b9 0x12fc201c405090a) (w 0x9ac19c8629047a 0x1af41a7834b04da 0x1c0c3d383d900aa 0x15605287730f0a)) (q (w 0x9ac1a182b91955 0x1a41a7834b04da 0x1c0c3d380550dbe 0x1dcc03b830b0e8e) (w 0x101a02ac5ff014a 0x15434d826f84de 0x118202ac0a50ee6 0x1454136823d0806))) (q (q (w 0x1a6c03486bd069e 0x1543d983d316f6 0x34c3c287030f4e 0x1e942a580a50ee6) (w 0x1a62df88d080ab 0x69c2c582111871 0x2943b980550f5a 0x15603b806701a6)) (q (w 0x27f2033ca6b160d 0x1c0458e40778c72 0x2962ee86130b72 0x48a069c3b70aa9) (w 0x48e0b1816501d6 0xc8c2de854d0851 0x82621d8208847b 0x196a19cc6550ea1)))) (q (q (q (w 0x243c058842d009e 0x58c00d8d291322 0x13741cd812702c2 0x252c3bd43d389be) (w 0x6c0f9889c87b3 0x5840b18319009a 0x11bc239866283e7 0xfec1fb86628807)) (q (w 0x10a60f283e4880f 0xcc4305442d86a6 0x11862768a9a8877 0x125e30b858d0091) (w 0x126e2c68ac510ed 0x17c12c808d0505 0x132e18585c6898b 0x9fa26ac2910635))) (q (q (w 0x64213fc61704e2 0x239431283170656 0x58c07280eb0102 0xcac311451582c2) (w 0xb440ae8c83062e 0x89c0f9453b91ca 0x3941a78515031e 0xc341a5418f82c2)) (q (w 0x14da186c1db059e 0x314683451581f2 0x14fe46187c08a6f 0xf422f0c58b16a1) (w 0x1ee22fec617111e 0xe0421346299106 0x1dfc5308772884f 0x190e1fe8ade8c7b)))))) (q (q (q (q (q (w 0x185c10a88a70649 0x19e640c8540842b 0x1ef435f8a650f49 0x8c23b8313025a) (w 0x11de17482ab04fe 0x1cec39789510e69 0x154c2e281f08d37 0x37406d88290bde)) (q (w 0x1eec31487f902c2 0x1efc3da87bd0d7e 0x2e7434d812d0f12 0x30542b584f30242) (w 0xb5c1748067160a 0x9fc01181990c2e 0x275430e40678556 0x11b424484811206))) (q (q (w 0x2b5c00b85f101b6 0x1f0435f883f0b82 0x1efc3da87070f7a 0x6344d7812d0116) (w 0x1afc2e084bb0be2 0x1ed438387bd0f82 0x11dc189812d0f7e 0xa7415482ab050a)) (q (w 0x9fc01181a10332 0x19e03382e905b2 0xa7442482e50211 0x8446bc418d80ce) (w 0xaa644f8be683e3 0xb945fc8bb10faa 0x19c14e82ab05ce 0x1f12033c2e9031a)))) (q (q (q (w 0x121c4b988371056 0x1f443db86c3025a 0xba427e81a109fe 0x9fc686418d85ce) (w 0x25ca13fc2e505be 0xb9416f8bf9025a 0x11de2728552853b 0x12ee6ac87b90f7a)) (q (w 0x13cc0e78d391119 0x12ec3e085a11412 0xc8c096820b0f76 0x9fc14e832103de) (w 0x73e1748067031a 0x1ef458c84e30aa5 0x1eec0f7852f039e 0xc8410582df025a))) (q (q (w 0x19c0c6827f053a 0x1d412241cf85d2 0x11c47588f7034e 0x13445db81711a56) (w 0x18542ed8cd311b2 0x7bc4308611160e 0x10b4173822d0462 0xc8417282df0646)) (q (w 0x19c0c6827f053a 0xba40a581cf05d2 0x19c0c6827f0626 0x545a98be680cf) (w 0x185c57d827905ce 0x220428082e505be 0x20744a88764802b 0x30bc118825500ea))))) (q (q (q (q (w 0x22042b5801504e2 0x33aa00ac0670c2e 0x9541248075154e 0x185c2be82310fc2) (w 0x5413880670ed6 0x178c0208c968297 0x52c30a819f0c22 0xb94526414b85ce)) (q (w 0x30f200ac0150296 0xc4c17282df109e 0x52c0b686048297 0x5449584b5111a) (w 0x3641ba414b8626 0x73e4c5876c831b 0x19c18980150296 0x26aa00ac2e90476))) (q (q (w 0x122442c414b80ea 0x15bc2f9861b0902 0x81c3dd808101a6 0x36c00d825503de) (w 0x185c4d5891b00ea 0x1d7c38387b50f12 0x1b8455381ae84ff 0x1efc3af87f904fe)) (q (w 0x18320d7c2710d7e 0xb9c0d781cb1926 0x543af81a1033e 0x2fe20d7c2e900ce) (w 0x540d782e505be 0x546908312802b 0x54189812d00ce 0x19e25a89a6802b)))) (q (q (q (w 0x335a096c40107dd 0x1ec18986930b1a 0x1a4a0d7c0750116 0x225c5f5427f80f6) (w 0x6f41ff429d83c2 0xbc50842df95f6 0x6241b088fa85cb 0xff461b42e7830a)) (q (w 0x12062808a5a87ff 0x2c5a244c5d50b69 0x16344e744bb8b12 0x128600784a089a3) (w 0x172a27fc58d1529 0x54c0f845cb86da 0x6960d2855e82a7 0x268a0f8c17d0c65))) (q (q (w 0xd6405a40c98192 0xd661ac83d4816b 0x95211ec5bb0479 0x1221eac2110b16) (w 0xdc42e5455f8bd2 0xbdc178800686e3 0x172e12d8c708b77 0x56c13b80d107c9)) (q (w 0x47a04fc169013e 0x10b2302c06f0926 0x7230ec2f102d6 0x10dc1894015802a) (w 0x183a00ec0750116 0x140c28087cd0082 0x14064248d0e886f 0x18ce5118b930019))))))) (q (q (q (q (q (q (w 0x12b425381211861 0x18ce30b86328d37 0x2b5200ac2e90029 0x5dc0aa42e98a56) (w 0x1b0e40e83de8d7b 0x132236fc81d0125 0x2c62264cb471156 0x54c5958461184a)) (q (w 0x13b43198d6f040e 0x1c0610a8b468de3 0x952381c587020d 0x1c96455870597c6) (w 0xac21e8691069d 0x8c18980150a82 0x22ac10a86f10562 0xf040cc82350016))) (q (q (w 0x203c4ee85870812 0x29544d8837706de 0x185c1b981070cce 0x95443d84668813) (w 0x2a6c00188ab0726 0x199c2c382350462 0x185c1b981070842 0x1026545836f0812)) (q (w 0x10f636680df0ead 0x1f043f4889f0d99 0x1bc645b86be8b0f 0x1cbe25a872d8e92) (w 0x119c01880370c59 0x77c57e473381f6 0x77e10786170c76 0x185c0118733030e)))) (q (q (q (w 0x1cbc2c347358192 0x161c495872c8b0f 0xdac1bb8aab0e6a 0x16d42df8a55050a) (w 0x26c406486670842 0x1dd2064ca8b06de 0x1cbe3e0875f18c6 0x1fdc25a8a730be1)) (q (w 0xc54947359256 0x119c1c98031006e 0x1cbc39a802301fa 0x185c06480150556) (w 0xa1452a8a8b06de 0x10842da85bf1362 0x2e72064c6670812 0x295430b81cb05d6))) (q (q (w 0xc0239ac0c90046 0x1bb239dc52103da 0x1c7c3e9876d07a6 0x2c3c39d47478f42) (w 0x29544d886170e6a 0x161c49547358192 0x26c439dc2850b0f 0x10842da85bf14aa)) (q (w 0x224a3adc7350cce 0x15c0ad475d99e2 0x2e2202bc1450282 0x50639a866714aa) (w 0x1d8e189808b0d85 0x20dc0468b790611 0x1dbe51681870c2e 0x13723c2cc8f0ed9))))) (q (q (q (q (w 0x5043b7831312a6 0x32452a89b106d6 0x5063ad87290e6a 0xc223b7c4b50f09) (w 0x72c0c3805f03d2 0x1dbc1898a2d106e 0x1cd43ad87290282 0x2954333836b0c2e)) (q (w 0x1cea0a0c0c91362 0x199c2da85bf14aa 0x10844d88141002a 0x1cee0b5884e8e6b) (w 0x2a8a3adc02310ea 0x2f143ad86e70436 0x1400587350046 0x185c0a080151556))) (q (q (w 0x108452a866706ee 0x5520a0c0c90812 0x1bc409586e102d6 0x5455587490a9a) (w 0x23f43ba412b8ebe 0x1f043af81350256 0x26c414280410282 0x199c21085b50892)) (q (w 0x26f44e586e08257 0x1d243788023145a 0xa141b587c10f76 0x4ac15580c90812) (w 0x1bb20a0c6671362 0x262c3f18d131396 0x324204836b145a 0x3260a086670256)))) (q (q (q (w 0x50406480230b0d 0xa142df812b0556 0x199c4d88a550b6a 0x26bc43a40c98842) (w 0x116c2948ab30382 0x185c61389871046 0x4ae15588f90192 0x13fc0f4887d0da1)) (q (w 0x185c1cc41418382 0xde42648ab486d7 0x185c594836b0c66 0xdae15588f90192) (w 0x16c41c487f108cd 0x10430b861306f2 0x2b643aa437791f2 0x160c36343999672))) (q (q (w 0x12dc4e586ea8813 0x10241cc83131672 0xddc1b6880f06f6 0xaac08188f90c2e) (w 0x4ac064836b055e 0xd740e1412b9256 0x324095836706c2 0x4ae15782ab0206)) (q (w 0x22540d585f508cd 0x70e30b836106ba 0x185c55980a905fd 0x70c47c896d0212) (w 0xdae15782ab0206 0xdac22d848910e9 0x25b40e18823135e 0xaac47c81030256)))))) (q (q (q (q (q (w 0x1141d5412b855e 0x26bc67f8519008b 0x147c17d882308be 0x185c4c98023112a) (w 0x23e44b68109092a 0x70e09585b50bee 0x26bc28c82c30089 0xd8422e88230152)) (q (w 0x264c24a81090386 0x23e4064861712da 0x2c3a022c12b0046 0x185c007863b0152) (w 0x208a0e1c1090046 0x23e430b81c30fe6 0x8c0a080450256 0x2a8a022c6170256))) (q (q (w 0x142a095c4ff03d2 0x4ac08481530a32 0x23e430b8023041e 0x1bc41578045107e) (w 0xaac14280450e92 0x58c60386d4808b 0x10456c81af13d2 0x27a435541418556)) (q (w 0x1040a0808b1912 0x42415780c901aa 0xe3429488f9038e 0x28b401183130c2e) (w 0x4843854045808a 0x351425441418646 0x50619181210282 0x5020d7cbc10c29)))) (q (q (q (w 0x1040d785bd081e 0x229c10584608283 0x1c2c3dd41c38c2e 0xc8c09081c30282) (w 0x147c29481e31796 0x1142de840f08b6 0x1aa2022c8f90c2e 0x50634a86970692)) (q (w 0x70e13983fd131e 0x116c28f85f70b6d 0x1eea0e3c6170b7a 0x24b2161c75f0e22) (w 0x1c443ca89610846 0xdac2f7876a86d7 0xde21b5c52b072a 0x17fc10f836b147e))) (q (q (w 0x147c0f18bcb0586 0x103c22d86170a52 0x71c58c8a3b06c2 0x147c29481e31796) (w 0x16f42db845b0b7e 0x23e406480410c2e 0x28c0bb41c7808a 0xb0e0ac815b00ba)) (q (w 0x109415882d70a51 0x185c02281c708b6 0xb6c3f9837686d7 0x23e430b8581173a) (w 0x1042ea86150332 0xeae2fb852085b7 0x108e2da82d70c2e 0x179c16d89670211))))) (q (q (q (q (w 0x71c47c80c90846 0x102216dc36b0b6a 0x4ac189872d0732 0x28fc08443998436) (w 0x2864290837903da 0x23e406480410c2e 0x71c02282db1112 0xdec23083988813)) (q (w 0x70428f8023042e 0xe6630b819903c6 0xe640848a3f06ed 0x32402085d50812) (w 0x22242da828511f2 0xb6c55580c10016 0xdde0e3804506d6 0xe6603a888d0dbd))) (q (q (w 0x244126809b0471 0x22344b480928137 0x9540f7822f02b2 0x26e02086170136) (w 0x8dc12a81590731 0x9c41a9809b0902 0x744020861705fe 0x25c43c834a8137)) (q (w 0x562126c88d0126 0xbec12682ff80e2 0x118204dc0410136 0xeac0e8809b040e) (w 0x25b44c9810906f2 0x153405d8377130e 0x222455580050016 0xa141b585b505b6)))) (q (q (q (w 0x185c47c8045038e 0x20740d940458192 0x1ee441387488137 0x41a0e3c92b0367) (w 0x1d7a16dc06f1352 0xdae3a486bf11be 0x81c05343779256 0x35a1d5c6170c66)) (q (w 0x2f7a06bccff0e12 0xf5c2b04409896a 0x2f8a1ebc61707c2 0x185c5c986170852) (w 0x10a621288388847 0x3540a28159198d 0x1c0c1b683d70852 0x17e417e836b07fa))) (q (q (w 0xeac0cc8ba70426 0x10430b87010846 0xbf61df80450192 0xbe41dfc8191309) (w 0x185c0cc8ba703de 0x108e17e8313008a 0x6cc39b83b113dd 0x185c0f7820b041a)) (q (w 0x11263198313008a 0x8541d889d906d5 0x108c2248a9b0ad2 0x185c17e80230626) (w 0xf5c0ac887485fb 0xc7406a81b30e06 0x8c18981ef0416 0x109410a87011536)))))))) (q (q (q (q (q (q (w 0x2c642f389871a92 0x324020861705fa 0xbb45f541b3808a 0x249454d88250416) (w 0xbf630b8b93042a 0x22ac0ac81730141 0x1c0c10b83d7114e 0xc4c02086170bfa)) (q (w 0xbf401180d5002a 0x7bc06481b30e52 0xdb448f8a708143 0x5641e8810702e6) (w 0x8341178231028a 0x7bc0508199045a 0x5418980410c2e 0x1ca417e802301aa))) (q (q (w 0x2212050c0c90366 0x564045816319de 0x158c453805b0ad6 0x15040508a9b0ad2) (w 0x185c011831301aa 0x5439480c90082 0x2fec0b1405b8366 0x81c38240a1903a)) (q (w 0x28403a8baf0c66 0x16c38081b30c2e 0x836453814482e7 0x5540bb82db02b1) (w 0x32402080d502e6 0x1c0430b8729041a 0x5ce0d9801500b6 0x18cc10387251535)))) (q (q (q (w 0x6cc02d817305d6 0x1d4050405b8c2e 0x109415785bc82e7 0x83633c83128367) (w 0x185c1768bbd05be 0xb6e0ce8199002a 0xb6a17eca0d11f5 0xb0a16dc05b03ca)) (q (w 0x6541c9806b0746 0xbfc1bc42c386ba 0x1041618d2f0716 0x32406a8015008a) (w 0xb6c015835d0e52 0x17e4177824d08ce 0x221c2da89870212 0xb6c00a805b0192))) (q (q (w 0x1b0a015c2dd05fa 0x51403a808f0d7a 0x185c02f8257032a 0x42410680150082) (w 0x3241778c1f01aa 0xb6c00a872900b6 0xbf4015845906c2 0xebc408420d85ba)) (q (w 0x9c20581a10587 0x61c047821b045e 0x95c1298b8b0786 0xc242a2802300be) (w 0xd8422c845b041a 0x32402086170056 0x1ca400a805b008a 0x9e16e82fd05b6))))) (q (q (q (q (w 0x2c22015c05702a9 0x15e3908af90692 0x54189834f0a81 0x5dc0ad86c2841b) (w 0x83412c827300ea 0x54020861701aa 0x836116823304b6 0x56217fc05d0289)) (q (w 0xbfc0508157022a 0x834011825900ea 0x96c02b8233045a 0x3240208617004e) (w 0xb6c394801500b6 0x964660402785fa 0x5640a2806305fe 0x5140aa40638c2e))) (q (q (w 0x1ae036806b02ee 0xbf400a804100c6 0x42439480d501b2 0x11742de82db110e) (w 0x18e01380fd0192 0x456549820504b1 0x18c3b186c300ea 0x117444385bd0212)) (q (w 0x16c30b82fd004e 0xd3c04b402785b6 0x81412a809304b6 0x1d8c00a81c90306) (w 0x217c2de8bcb06c2 0x9c16d87290c2e 0x16c3618075111a 0x179a031c02705ae)))) (q (q (q (w 0x24ac397409785de 0x2bbc57c420d850a 0x7bc1028b8d0e42 0x83216bc285002a) (w 0x15c13981410812 0x1cbc30b825504b6 0x20743b34057850a 0x1d42b98cf5041b)) (q (w 0x103c39782d700ae 0x16dc2da8183050a 0x54394805b0356 0x9c01181c905b6) (w 0x51202bc0c9012e 0x25e12a8159040a 0x1d4046881d0df1 0x1ac1398096828b))) (q (q (w 0x7240ad8177028a 0x56204bc01500d6 0x1ac04b81d51a5e 0x2c22035c0150c2e) (w 0x1ac3908af9106a 0x104031805701aa 0x5439480450192 0xc4a02bc02705b6)) (q (w 0x205c0e481ef1952 0x18e0d389af0306 0x4fc6958c4703a9 0x23bc281836100c6) (w 0x15c49282ab11f6 0x11439482db004e 0x27441a78c10804f 0x2a457f825b00af)))))) (q (q (q (q (w 0x102c16140638c2e 0x684119823504e6 0x24c26f84ca80d7 0xfcc205809f111a) (w 0x29c118822f0586 0x43c0d0819900d6 0x331c1b540938332 0x102c04982fb154e)) (q (w 0x8c411782c307e6 0x10430b806b014e 0x11642fb81a10332 0x35242f380051556) (w 0xdc00183c300c6 0x32402d80090052 0x9c0e981d7005e 0x452014c199008a))) (q (q (w 0x275c106402f8c2e 0xbc03a85730a56 0xde02d80290046 0xdc36689d70d8d) (w 0xc4a01bc52b00b6 0x18e03a808b005e 0x137c049c4b50ae5 0xdc085836b00c6)) (q (w 0xde013802900b6 0x11b424a84e106d5 0x9c0648d490bce 0x2440058aaa812f) (w 0x102c1d7829b08b6 0xbfa08ac11b02d2 0x1841e1411b8a9a 0x102c047814480c3)))) (q (q (w 0xdb4038842907c6 0x23c20541d38082 0x116c03583af17e2 0x55408b80cf1556) (w 0x185c0e98379022a 0x22240d080450082 0x18408d8b5b092a 0x16c0148023005e)) (q (w 0x9c6a485e70bee 0x179c17d824d0192 0x16c06480271a92 0x16c03180a080c3) (w 0xbec1bb406b8052 0x3240138d490bce 0x22b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1581239),(12,79792682979110599140712462),(14,1071985915743019023),(17,14966702233),(19,76171292771277586610708660),(20,623995230382305989514723958951),(21,8117405149934361149586),(23,70730388533078430749868174),(25,1071953480082710663),(27,41875611069706908196394609293263216720),(29,563008783870550063),(32,16309264599),(34,8966158075596545646772),(36,9150621010532305518689),(42,14362787926),(43,16913006640),(44,497712046973484638866670493838),(45,76171292811811633061617844),(47,1071953480082833547),(48,5111768927291850666107917676421273),(49,8634080631479166353423),(51,68725987008571),(52,16442663015),(53,5111768927291850666107917676421276),(57,73148646198845033249505318),(59,14352026303792392257608),(62,73148498588876296307228806),(68,1117021365884321898),(73,1135009367189069838),(74,117659959230615),(75,5111768927291850675131060252475472),(76,73148498588876850224324808),(77,69520097636370897739046926),(78,8117508750867732578449),(79,37887460443313606866890160837095424136),(80,12483526670),(82,9335146993666779160754),(83,71939572589096243238879400),(84,8781523983528879317165),(89,282270278373146871828672798730),(90,2028471242300489109506482273075206),(92,990879889489027212),(100,8966135555948604465332),(101,7718191139),(105,7248633898),(107,606664069832274635219849674901),(112,532372856547274895651708911754),(130,117657945956491),(131,1071986469458690252),(132,1026919683100868776),(135,75264192533143952200892568),(138,5111768927291850666111766369828956),(141,1094498966748487823),(145,15089733920108671377422),(146,123615100178949695544115210),(149,1040455770481967273),(150,4697759758),(152,1135043455740772441),(155,1053947871424413722),(156,1117019163908276282),(157,564568062428483459448483168406),(158,8412719703144877309967),(160,9298023806542314602512),(161,133603213631627),(162,6862977005628823822470),(165,9597050909),(167,1071886951172456463),(168,1071953479747092526),(169,8670987650767372279981),(185,12483526799),(188,80273610948643),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(198,12483526807),(199,2170465435548260177530916606066714),(200,14905419600110310195234),(201,873791246241448070),(202,873793445264703622),(203,873797843311214726),(210,71939498793112199188775054),(212,8966090515553142882451),(213,16376553667),(214,544992186337779753),(215,1139531664554606765),(217,1094498968694907027),(219,10846928735012546469894),(220,2069053383298060412922936460328966),(221,10847144912192706764806),(225,5111642645316888080567667448692784),(227,1035927976027742250),(231,138550948143162),(232,819750800968704134),(239,569519822843897415827014639750),(243,117660630597718),(248,262473513392659557448776220682),(249,17780452848009836217045239751548026898),(254,10994520702001000833034),(255,10994736874783114616842),(256,10994736881380184383498),(260,121510397894811),(262,128655343566862),(266,1058470172212813963),(267,837765199746654346),(268,1053937981860438154),(269,1053944578930204810),(270,1053944579064422538),(277,59927343505434),(286,8966135554849025515698),(289,1089987120515678387),(292,136349106503787),(302,122105197422654854925770786),(306,35737282363409),(311,139094731005969),(319,100065222246415),(320,1121529912375287977),(329,139104597393589),(331,11289668611578937106450),(332,11289920813158069854226),(334,8412557565311350792346),(339,1099011913835520147),(340,54408008319307977350611041),(344,837769598330101906),(345,1089971177462849682),(346,1089973376486105234),(367,4827792910523117849955081175556268),(370,1094477526070321287),(371,73449143448125039587704966),(372,15636758545),(383,102264984453263),(385,136352328237208),(387,136351657074840),(390,2398342472200115019817),(391,35738087776278),(392,869297542688546940),(393,1425454),(394,2535548808413768866215935795871778),(399,76473745659151227903459503),(409,105561505660987),(410,106114751537198),(412,8633895944856009097242),(416,75264413948116581597175980),(417,2515266397298923014271456770277404),(420,68723839295536),(428,2332724718724998253256490438705158),(429,1058442681200550027),(434,14499591248083033849922),(437,102266796441696),(440,999917328266371207),(442,12483526678),(451,139104530284725),(455,126458200129735),(456,8523413698179507732623),(457,126457260597382),(460,1135035761441341583),(462,463924643125338182),(464,1908953),(466,9335174000420800831661),(467,1089993170043920519),(469,581901339926824181354634535080),(470,1089973926376087722),(476,4362461226),(478,7181320203),(479,1035933479625678890),(480,13691871370),(485,6241755206),(487,6510190640),(489,30226724573083482582171677),(490,1058448728581857422),(492,8486367031561879601216),(493,139102986576077),(494,123314123386405014953541657),(495,128655343976506),(498,1026919682966642856),(511,2515318404382648894076136733605954),(513,123314123386405015691821122),(515,1837523629186359362),(517,1712272),(518,66528238903383),(521,58827831918639),(525,139104932937909),(527,12470512451469814947858),(531,63228831522838),(533,133055135768722),(534,1026926829993549984),(539,139103590604914),(540,7181221935),(541,563009333223759931),(542,1135007171857055767),(543,7158178974346683564166),(544,794701),(545,123615100178949695544049670),(546,15503966230),(547,282280555275775397087943393303),(552,63227824889926),(553,53332220239894),(560,8966176092743833829514),(561,999917878962053270),(565,76170960360533007784484912),(571,517973337956999210),(576,130304208887976),(580,1139547611231699154),(581,2434136767347830231678982132613144),(584,1090000866960703602),(585,8412692696941886718105),(587,9150661521487938240609),(588,68725986951245),(589,8523413676186657964167),(590,1089977224239718514),(592,1071953480082743435),(594,517967838250942491),(605,1094503917638443174),(607,123314123386407213708361757),(608,16643981400),(609,100066027552782),(610,589317493596317651456383828107),(612,8781708649255543365801),(614,481917599077490714),(615,61662596290688830271488136),(616,1040428282691068039),(617,133603213615131),(618,517946396431958042),(627,194620672491619),(628,194621209362531),(629,194621209395299),(631,15705358563),(632,16242229475),(633,16242262243),(640,1139513522142937256),(643,8191327264457341984921),(645,15704653920),(649,8929174493463661822102),(650,824242854582894678),(653,64986847178252377344000064),(663,138554169466976),(666,63229100089386),(667,98416760938639),(669,136123914217843328727649065152279419633670),(670,8781690634857772146863),(671,138546787205134),(672,1004408282301333551),(673,1121530462063894697),(675,1121530463070650568),(676,136355079848104),(678,133605830647955),(679,63227757674522),(684,9150638968851158327395),(687,8486502173637977514081),(691,133053457809578),(697,138550948364302),(700,307042076882487431396084695084),(706,130307833036972),(711,15772401679),(715,66526963761217),(717,122060287795286),(724,1139531659721982002),(733,1026926829456531591),(739,105565599793248),(740,5792971277609987088524),(741,1071952929722081295),(743,13724918087124272185396),(744,13724936103721805086772),(745,112434676557185976996626482),(747,8670996634326321684648),(751,1139547610359202005),(752,1058470170803527855),(753,1117027414004564148),(754,1117027414004367540),(755,1135043461982617780),(765,2028448957264014187373290934427663),(768,16040943662),(769,563003285104468016),(770,310373245569466249669661114908320040329352),(771,105564995944592),(774,68916999835184433292689550),(781,14351864145614343323654),(782,1026926829389455513),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,1053968764360220768),(789,3350793),(790,71939498824640145560748174),(792,14499591230488700059682),(793,1058468520059568296),(794,2515266397298923009767857142906908),(795,3187043),(796,3187015),(797,1004405532986228875),(798,8929188007554702639126),(801,1179729),(802,247605539200129040543652315146),(805,15503966267),(808,3350835),(810,63229099958298),(812,80273610948709),(813,2028448957264014187361744988487686),(814,14647165200672710262850),(815,14942313105852063088706),(816,1035908187906162790),(817,15052993570294320398402),(818,517972784979566639),(819,1139544311555875029),(820,963875879883636750),(821,282280555275775397087943393298),(823,1071985917487882413),(824,702641815480746012),(825,1116972981198831736),(826,47834258948118),(828,122608432898095),(829,1058448728514674830),(830,1053922586415644778),(834,16040878255),(835,8120967255),(836,47834259341382),(837,74961592138866218083991577),(838,702640713217318928),(839,58830785011792),(840,105562780344367),(845,720662261437972554),(847,1094503917571096749),(855,684627416971264024),(856,63228831531095),(865,128655343976462),(872,4929214851785857893864218459160710),(873,589328374592813001318297878667),(876,3691225113),(878,106114617417873),(879,1053944577855815694),(887,11476492386),(890,819735405792378934),(892,837749804301860922),(894,864771402066083904),(896,1058470172212813999),(900,1094498968694833299),(901,7181320218),(902,1089998668675989575),(904,7181320251),(906,4362559517),(908,7181402194),(910,7181402171),(912,1135006073687965820),(913,68726658236513),(916,1094498968694874259),(917,1121529911972421813),(918,100065759461426),(920,8389140533),(921,39549157798845964282308268147317350535),(923,71939757254709658328088714),(925,869290946961055897),(926,112434676557185976996888658),(931,9297996768450534187100),(934,819754099772031030),(942,1135035761441079388),(962,138550948364335),(967,122060287959235),(977,1134987379708313724),(996,1053941280395296874),(1013,95667176079409),(1014,6510166086),(1015,136347495514182),(1019,1135043453593067613),(1020,136354877743200),(1021,1117019161626460249),(1022,8486186887577254764633),(1023,483350),(1024,136351925075990),(1025,15772401729),(1026,532497),(1027,12483035163),(1029,66528238952536),(1030,1035907085978312785),(1031,74962182506742967994745030),(1033,463901001410535466),(1035,133603213631658),(1036,532527),(1037,53332488445978),(1038,483342),(1039,481917598943272974),(1040,66526963753040),(1041,8965991420966902775942),(1043,56628540203050),(1045,8121016408),(1046,12550815758),(1047,3691192334),(1048,102266796662930),(1049,139104596893867),(1050,8389140539),(1053,1139516821147582617),(1054,963850593868234838),(1055,80273610948704),(1056,139104597409885),(1058,1139531664957218976),(1059,8781690611216795689130),(1060,2072805),(1063,106114617548960),(1064,1040432131183337622),(1065,1117010367546597430),(1066,1044962120432017583),(1068,14315123807345938333762),(1069,869297543963680892),(1070,71938244446044782578737286),(1073,6899852479376994861102),(1074,68726657990698),(1075,8781708627814328426662),(1076,122060220686486),(1078,1139547611231699122),(1079,1094504467595583658),(1080,8781690611216795689102),(1081,1094503917571162290),(1082,16912711777),(1083,1040432130981970062),(1084,1134992872366907451),(1086,130857387450534),(1087,66527366266918),(1090,10469769243),(1091,16309330130),(1092,133603750527158),(1094,16912711773),(1096,481918149437284378),(1097,1135035757280067610),(1098,130857454854339),(1099,12550840474),(1101,2454431560583041301546289728946210),(1104,1053944579265749130),(1105,463901001343385614),(1106,463924643527843887),(1107,1071985919098314891),(1108,3691192337),(1110,139104059564125),(1111,837732759052410931),(1112,8412557571358731739286),(1113,128649303654459),(1114,1117027414004408500),(1115,3691397145),(1118,517946946456313882),(1121,6510166030),(1122,138548934877277),(1123,16442663000),(1124,76473745596115677668245698),(1125,68726658138172),(1126,68726658039856),(1127,7084252354570109820987),(1128,8121122919),(1131,968382781602865235),(1132,14832705692),(1133,136352328163480),(1134,8634112159971199967296),(1135,3959873561),(1138,2028404386284037923462673126735878),(1139,9150454355355659141272),(1140,15503966273),(1141,1094477526070509718),(1143,133603213631642),(1146,139102985855064),(1147,8154384215269987958920),(1149,1094498968359362743),(1151,68727597850712),(1152,68725986967626),(1153,30226244881179669325561862),(1154,1099011915513651410),(1156,68727262240860),(1158,68726658187338),(1159,6174621755),(1160,247614305056154502556540813318),(1162,7181451306),(1163,134702725243050),(1164,213009),(1166,66527366488089),(1168,68725986902042),(1169,385050),(1171,59380540907593),(1172,7248551984),(1173,794716),(1174,7248609377),(1175,1139547611231781084),(1176,1067482319538315442),(1178,65289927079803932852248712),(1179,180241),(1180,48384350666807),(1181,5838921754),(1182,10402586679),(1183,4929105909737559610537468450955402),(1185,794712),(1186,56630755123222),(1188,134698295418968),(1189,66527366496326),(1190,102816283852946),(1191,1171478),(1194,972895727079022663),(1195,5838921742),(1197,1053945129088696492),(1199,999917878962176135),(1201,15905652833),(1203,127008761438377),(1205,56630755123282),(1207,5838921778),(1208,1071983720075288745),(1210,8389402704),(1211,15772475614),(1213,83569326612506),(1214,1810529),(1215,6510313560),(1216,8486322008206566809616),(1217,8389402712),(1220,139104933011692),(1221,1024097),(1222,76473302905787504613982402),(1223,5369315345),(1225,9187550532427432255689),(1226,128649303654426),(1227,8966144543353965183130),(1228,12012937241),(1229,972895731106496535),(1232,563016481593065532),(1234,67103352950441142543343768),(1235,53332488675387),(1237,3959660558),(1241,8389484642),(1242,123615616849935886723506194),(1243,123617277192009961460531234),(1244,106114684526737),(1245,2028456387322249135360833805762570),(1247,76171477315273469722001586),(1248,1053921484756230236),(1249,100065759461402),(1250,139104933011676),(1252,4966195214),(1253,8965991420966634496134),(1254,5436432410),(1256,12885688368),(1259,68726658236496),(1263,544998784011919398),(1264,71938244396500788295458962),(1265,15089887047994768236578),(1266,30226355602178159979806738),(1267,8633859946850014077069),(1269,1745010705),(1270,68727262240828),(1273,8965991420967171367046),(1274,5838675982),(1277,68727597850727),(1278,12027736550504988753992),(1280,1269774),(1282,20605488368702659740253697723727413314),(1284,563016481593196636),(1285,1022419930287661190),(1287,999917324843294791),(1289,3691102215),(1290,58830449516621),(1291,563016481593188444),(1293,9335146996966924705946),(1296,129205166907531),(1298,1135036311264428207),(1299,129205167038618),(1300,297140974714950986839901093940),(1301,999917878961209370),(1304,522480784196984851),(1305,8929061901822569136274),(1307,14563418192),(1308,7121285473553404272764),(1309,139103993299117),(1310,1777761),(1312,139104932823221),(1313,139103993299149),(1314,1089970077414260850),(1315,1089973926376145066),(1316,9298276034515498328170),(1317,842273746773524627),(1320,102816619602074),(1323,5838954551),(1324,1094477525197996179),(1326,138554169376864),(1327,9335169527061232910508),(1331,139104530170037),(1332,139104597393585),(1334,6980116528),(1335,102816082509963),(1337,9298275989428407902297),(1338,563008783803490351),(1339,53331817357341),(1340,7181402138),(1342,6510313489),(1343,309521583849251543470790049826),(1344,15089733922307694616582),(1346,1823994135250690054),(1347,4362559541),(1348,106114483224721),(1351,483345),(1352,129205167055002),(1355,133603213615274),(1356,8781708649256617066634),(1358,133603213394067),(1359,139102986313901),(1360,7158178969948368552070),(1362,12550750355),(1363,106114483200145),(1364,1103514961828012178),(1365,8966135548799832473746),(1367,8486502191235264069766),(1368,71938244391981243870298246),(1369,71939609680754869359984774),(1373,12483002426),(1374,29922832695026112912244742),(1376,26391433494545),(1380,136351925075995),(1381,9150422813660022513722),(1384,1425434),(1385,100065759461390),(1387,385046),(1388,3691372569),(1389,100065759461423),(1390,463901001410535438),(1391,9664462929),(1392,47832447180817),(1393,48384350765111),(1394,1171482),(1395,5838921775),(1397,12214534198),(1398,56630687907854),(1400,163425616307353245215308726278),(1401,8929021365024385925136),(1402,837753097467387918),(1403,8412584591307564245127),(1406,8781523980229606236330),(1407,8781523980229606236333),(1408,8781523980229539086401),(1409,68726657777681),(1411,1139547061408858292),(1412,864790096045736000),(1416,8781690634858845749382),(1417,8966189605742276296870),(1418,1035945574924869696),(1420,9298276039463032750258),(1421,130853629149353),(1422,121510397894802),(1423,9335151482422194176171),(1424,139104597393580),(1425,139104597393579),(1426,130307833036971),(1427,71937949244090909535092874),(1429,1139539913509036205),(1430,102816082665626),(1431,15772401839),(1434,9003105614084372316335),(1436,8120967193),(1438,7181303878),(1439,7181303822),(1440,73450730043779953600913542),(1441,13355270158),(1442,968374537145409671),(1443,1058470169796796554),(1444,1089998668676251814),(1446,8486321992267675230262),(1447,139100771754159),(1451,8781690634856295686279),(1452,8781442908838773792903),(1453,1067475718978773158),(1455,1071985366658310313),(1456,66527702081584),(1457,2515308503280075520234416035397666),(1458,9150404799260976144438),(1459,74959009283906837427200087),(1460,66527433515033),(1461,73146875099735434166681735),(1463,138554169589835),(1465,792729752825061391),(1470,70730536080009972552138919),(1471,15503966383),(1475,1134986279256858705),(1477,71939831077705953421156518),(1478,4929100957977402469016370397888576),(1482,8486502191231237406803),(1483,1135033558256771143),(1486,9150657044280012767398),(1487,1040432130981437511),(1489,6510133262),(1490,1135043460975263849),(1494,71939498851661743459262606),(1495,1004403333962997902),(1496,1116991675178483832),(1499,85772310077578),(1503,63779392733271),(1507,124806650757288),(1508,8412557571359201657000),(1509,1026919682631073959),(1510,133050571571281),(1512,247606446115881703097323814922),(1513,1058452577610760367),(1516,70730720759141332610760839),(1517,9335169528711037665452),(1521,9298230999068712509610),(1522,136904432869548),(1523,810742502202212376),(1524,102816082665619),(1525,1026919682631098536),(1529,117659959230487),(1530,8633913996085943459883),(1531,1089954680828477532),(1532,98967590600800),(1535,1035926881885814886),(1536,517970585956311087),(1541,1425423),(1542,8781447412438468468878),(1543,1139544311555645621),(1544,138551350796352),(1545,265742617134940179),(1548,14942159963120948363279),(1549,105563586273376),(1550,32989308665885),(1552,9298276039463033053394),(1555,138555110088899),(1557,1099011913835569335),(1559,8744797145060078903469),(1561,3154329617),(1562,102816485163155),(1566,1135006073687965793),(1568,123315045737123898500644930),(1569,8120967241),(1570,74962182506741865060286606),(1576,8781708649254805168267),(1577,14351864159359312551942),(1578,2029367053930761338907),(1580,68726658187306),(1582,14160846907),(1583,1450049),(1584,71937580309192385799610394),(1586,1094498968627724434),(1592,1071953480082833423),(1596,4827792911429812183138106617438374),(1597,1117019159546200160),(1599,792729753094307879),(1600,8389402641),(1601,14351864157160289263626),(1605,16617317549041412627748213487919570978),(1606,117269494144196338226921506),(1607,483375),(1608,6510215197),(1612,794653),(1615,13724936101522781741108),(1616,67128468243458542767206983551720685602),(1617,76171477090065447249969249),(1618,950361788171845811),(1619,282281160218219465731658104847),(1622,1071953480082833430),(1624,563013182521401386),(1627,1269807),(1629,517972787932512298),(1631,130845172359183),(1634,102816283992090),(1638,66526963794007),(1639,563008783803351057),(1640,6510272526),(1642,9664462870),(1643,8781492448434943303822),(1645,117659959410840),(1646,819738700904022040),(1647,819738700904022030),(1648,5838856217),(1649,8781474434036165386382),(1652,8412557569709464420508),(1656,138550948364315),(1657,1135043460975190112),(1659,5369282607),(1661,1134986277444886544),(1662,385053),(1664,1022435325195247754),(1665,8389402653),(1666,1089950282312065105),(1668,9298276008122253246514),(1671,1026923531458674856),(1672,91812375379982),(1673,7181443101),(1676,3154403342),(1677,1425473),(1679,1425467),(1680,12483035183),(1681,12483674268),(1682,105565599039535),(1684,6510190618),(1685,10470252679),(1686,20771215915288153484462613428554760226),(1688,102266795638811),(1689,139101979648157),(1691,118477903405421912725274630),(1693,10402054158),(1696,133603213615258),(1698,1135035756072149085),(1700,9003105606937009897652),(1704,7181443086),(1705,7181443119),(1713,563016481593188412),(1717,8670811988390934077609),(1718,9150625516330419552422),(1721,15772401710),(1729,1135024762164027481),(1730,133050571571215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c08a809306d5 0x35242f382fb00b6 0x18e01480c9004e 0x24e002800b0121) (w 0x4560bb815501aa 0x10940ac80bb0b79 0x104036808f028a 0x18408a41178236)) (q (w 0xa4017811b022e 0x324035806300b6 0x2ec38440618082 0x25c087406b81aa) (w 0x8c1b583fd006e 0x35242f3806300c2 0xde0cc80270192 0xc4c0ac888d038d))) (q (q (w 0xc940f78203045e 0xdc01380450082 0x962030c0c900d6 0x1d404583130406) (w 0x184090861702c6 0x15a014c0370052 0x80c053825b04e2 0x66401b80290046)) (q (w 0xa601380450c2e 0x2ffc5fc846b1761 0xa402d804503ca 0xbec303403784b6) (w 0x34a01bc029006e 0x14fa02bc7bb0a5e 0x35144e0406196de 0x7bc02b83fd167e)))) (q (q (q (w 0xdc12b825300ea 0xde011805b0c2e 0x218a031ccfb09bd 0x9dc12b8253011e) (w 0x266a035c23b17f2 0xd746138165092a 0x1d4047819306c2 0x185c13b825700be)) (q (w 0x4242de40978046 0xedc480840f110e 0x1ac04b87c90e42 0x16c30b8023006e) (w 0x69201bc1b30052 0xc4c2078075110e 0xedc56b890102ca 0x1f243908be701be))) (q (q (w 0x20bc37a40978e9a 0x17c03a808f0d5e 0x1b1a087c27704ae 0x456045882f1aa2) (w 0x45608a8d530ea1 0x25c0d9810f0626 0x16c0138029006e 0x320434940978c2e)) (q (w 0x22a4366410f8eae 0x137c67d810f12ea 0xdc013809707fa 0x1a740358312812f) (w 0x1afc06f893715ae 0x185c01b80970e92 0xde0d98029004e 0x30f2035c1e117f1))))) (q (q (q (q (w 0xa401b806b03c2 0x1c8425a8908806f 0xbdc3c1406b8f92 0x33c446f818f0d9a) (w 0x1f4c3b687570fc6 0x7644c587a10e3e 0xbe43ba406b80d6 0x1eec3af89ed0662)) (q (w 0x179c0358bf90f82 0xa401b8d490b7e 0x9e064805b004e 0xb72014c0150611) (w 0x42400680290a2a 0x104309400d9796 0x323c09c4029804e 0x185c0f282df0626))) (q (q (w 0x11401485bf0332 0xbb42d08027086e 0x1d7c6a88766806f 0x236a02dc075103a) (w 0x185c02d82550046 0x185411a8481002a 0xdc02089c5001a 0x112c2d08027086e)) (q (w 0x17c43fe85ee801b 0x1d5446f86ca806f 0x16e09c836b006e 0x2aaa035cc7b0f7d) (w 0x1ffa04bc66b0156 0x1d3c220881d0bf6 0x13dc087c7910e1e 0x17bc468848308fa)))) (q (q (q (w 0x12cc04b41178be2 0x29e4207842f06fe 0x1f3c09a8711167a 0x1ac1fe81170fb6) (w 0x112c04481390b42 0x35242df85d5008a 0xf4a006c027001a 0x2cac3194089896e)) (q (w 0x16fc02d802305ee 0x114013800d1a92 0x310c3e1810e812f 0x9ac29d410f91a2) (w 0x1e743e78781069e 0x20408787550e36 0x18cc0ec881d010e 0x137c01184331656))) (q (q (w 0xff409c805b1286 0x120c23e83fe80b7 0x1d3c3a1874b1286 0x35242df805a821f) (w 0x1140068027012e 0x35242df804500d6 0xc4c03a8bae80b7 0x1d7c04bcc8f103a)) (q (w 0x25c565882a822f 0x46c3fd89428237 0x25c3b54117822e 0x15f431982eb022e) (w 0x16c5218617020e 0x9c00680450082 0x360138041138a 0x16e01380411389)))))) (q (q (q (q (q (w 0x4fc02e8c0d13c1 0x23c0ba40978652 0x6fc01f8039023e 0x35c04b820f0326) (w 0x340d980c90c2e 0x16c422d845d06c2 0xe204bc0230052 0x6fc01f812115ca)) (q (w 0xd8404b89cb0646 0x34011845b08ba 0xfe17b80290b62 0x25e00681b31299) (w 0x1dec3c0891d0d6d 0x1f8206bc8190eea 0x13244e180370e16 0xc8c09080d70626))) (q (q (w 0x17c446887fa806f 0x41c48c86a6820f 0x239c08dc16d022f 0x25c1918121006e) (w 0x340228617007e 0x16c42df840f00b6 0x78447540298052 0xa6006845d0052)) (q (w 0xd741d183db06f1 0x8c39986d0806f 0x168401384370c2e 0x161201fc5bd001a) (w 0xc1c9836d042a 0xc940908116812f 0x10401b803f0146 0x16fc02d80450192)))) (q (q (q (w 0x9c21b835d0b6a 0x15ec10c800d0b42 0xc41bc862d07c2 0xd7404b88230716) (w 0x10dc02280c90c2e 0x9c00685bd0b42 0x48408d8bb6806f 0x4f416884c2807f)) (q (w 0xde41d7840b013a 0xfc19282190af6 0x9c21b80c90082 0x364022800d0b42) (w 0xcc02d830311ce 0xa1430b800901f6 0x3447d85bf0b7a 0xfe01b84670b6a))) (q (q (w 0x6cc01f82d10de9 0x3447d85bd050a 0xfe01b846701b2 0xc31d80230205) (w 0x185401b8467007e 0x7940f081ed03d6 0x6640d980270082 0xa6006802911f6)) (q (w 0x4fc695800f03bd 0x11b42f884c0806f 0x11642da805b0b7e 0xaac18240298052) (w 0x2fe41548bb0807f 0xfc2db81af0b7e 0x8d4053403f8046 0x6bc10182ab0c2a))))) (q (q (q (q (w 0x16c014803f1a1e 0x1140138437001a 0x3602086170b42 0x9e06a817702b5) (w 0xa634e8adf131d 0xd8c30b80a90601 0xfe155800d178e 0xaac01f80230609)) (q (w 0x137c48c8cfa807f 0x137c4c78cfa808b 0xff4022405b876e 0x1165e382730a16) (w 0xdcc2a38495004d 0xdc03283c106da 0x8cc02284ed0cde 0x185c57f80a904e6))) (q (q (w 0xaac1578bc706c6 0x10400685af0c26 0x2b4401f83250242 0x2b6a013c3250242) (w 0x80c0118313022a 0xaac5e380270416 0x11642dc4027801a 0x48466240378bf2)) (q (w 0x345e380270646 0x10940c68466804f 0x1b4c268851d0306 0xc1401b81710c1a) (w 0x185c36f835300ea 0x9c00a84fd06c6 0x342778bc704e2 0x44c0d44037911a)))) (q (q (q (w 0x185c42786d31562 0x345e384fd06c6 0x9c28e81cd02e6 0x95a01fc00d09de) (w 0x123c4df404582e6 0xfc022406588b2 0x2f1c13880270c2e 0xdc17d8065001a)) (q (w 0x1a8c38e8694806f 0x2e1c4c7403f94fa 0x351425a8cfb076e 0xdc36e803f807e) (w 0x13b41d54037804e 0xedc36e8028808b 0x223445940298f76 0x11401b875f0052))) (q (q (w 0x540068bc704e2 0x2a9c01f4029804e 0xde6908c8f07be 0x19640e8af50e7d) (w 0x8c189808b002a 0x1d7a014c0270052 0x119c23684dd1166 0x13bc1cc860d0a3a)) (q (w 0x2f1c27e8271008a 0xac4060800d0b66 0x22340148015004e 0xda04bc0271a46) (w 0x9541e083130aca 0xd44117823700e2 0x2a9c0aa81590126 0x2c06280bb012e))))))) (q (q (q (q (q (q (w 0x10430b80290562 0x54013800d178e 0xe2408984668053 0x13bc1bc8305023a) (w 0x15f42c085ad0bb6 0x211430a8613138a 0xd8c02080150052 0xa60068bc709fa)) (q (w 0xebc08681590141 0x6244f0808d0816 0x734233807501ee 0xde412a85170a3a) (w 0x2d6c2d685db0926 0x184c2c08481046e 0x13f41b186170c2a 0x2f1c27780270046))) (q (q (w 0x10454f8041001a 0x83201bc00d178e 0xff40a0807b119a 0x16e02d87e280e3) (w 0x9cc28583fd00e2 0x25d402d407184b6 0x62202dc50b07fa 0x1b405c81570942)) (q (w 0x24ac52e406d82d2 0x16c268806d111a 0x185c03884ef09c6 0xa401180370082) (w 0xde0068bc7004e 0x1b61f688c315bd 0xec4036807b0281 0x9cc11a866f0c2a)))) (q (q (q (w 0x8c01b804504b6 0x345e380410c2e 0x1b201bc029004e 0x5042b283b100f6) (w 0x13f41f2823500e2 0x11402d406d978e 0x1b630b806d00b7 0x26c276803f1a41)) (q (w 0x3403683130116 0x19201fc029004e 0xdc013806d8116 0x25c02d8312812f) (w 0xfe006803f04b6 0x83202dcb6f1185 0x138c52e805b1366 0x2f1c1398045004e))) (q (q (w 0x1d9a04bc00d007e 0x237c35b409b9366 0x27604d88350e82 0x7bc04e89150fc5) (w 0x185c04b807504aa 0x9c01b802909c6 0xfc5e38273008a 0x1b4189403f801a)) (q (w 0xdc013803f008b 0x10451d84ee807f 0x25e24388f480db 0x25c3b588df0ea9) (w 0x63c1868556813b 0x1ad41db834f026a 0x1adc35986ad0d72 0x13b404e86c70d82))))) (q (q (q (q (w 0x2f1c4e284e300da 0xa401b803f001a 0xdc1b58041004e 0x271446d4037804e) (w 0x9cc354403f8082 0x230c045807b0626 0x1f02036c25b0692 0x1b612d806d0692)) (q (w 0x15043ba81c30625 0x96c33783b100da 0x185c40e801d0c2e 0x740e7875e803b) (w 0x1b6277803f003b 0x1d404588710625 0x185c1a4881d04b6 0x1c46388162813b))) (q (q (w 0x150418981350396 0x138c04d8617013a 0x1d402d409b89da 0xc4c0e5807104ae) (w 0x13b430b809b0f0a 0x22c53a820c80b7 0x1f04199875e8137 0xfe01f806d00b6)) (q (w 0x119c08c81590d85 0x94c0c3822f071a 0xbfc307807100be 0x16bc2d982ad00ea) (w 0x30bc0e58851005e 0xd8c020861709da 0x13ba017c0fd0046 0xa401f802f003a)))) (q (q (q (w 0x3401b8bc7004e 0xfc01784ef1476 0x2f1c0138029006e 0x94a00ec00d0082) (w 0x338c68082dd127e 0x341b18617037a 0x2d62013c01d04ee 0x1852014c2770c2e)) (q (w 0x185c129802f8aba 0x7413b800d0082 0x28201bc01d03c2 0x282c52c403f944a) (w 0x1bc249405b8422 0x10c0b480b9126a 0x10401f805b00ca 0xa40c9802709fa))) (q (q (w 0x9dc1ad800d06c6 0x95a013c037003a 0x185c013807503c2 0xa02013c01d04ee) (w 0x150c4c64037891a 0x1042ea892f006e 0x7400684fd06c6 0x1a5c5478758806f)) (q (w 0x1a82021c805007f 0xc8402186a711a2 0x16bc2df84ed0aba 0x10401b86130c2a) (w 0x2a42021c027001a 0x207448c875f0242 0x2a4202dc69d00f6 0x1ec40e876d1402)))))) (q (q (q (q (q (w 0x9c02d89750d52 0x9e01386430086 0x10e270897514e5 0x1b3202dc9750879) (w 0x2b4a032c757105e 0x2b4a032c06512ea 0x196045806507fa 0x13b4032803701ad)) (q (w 0x9c0118313001a 0x9e01383130cf2 0x1e12021c3fd0085 0x15043098d210136) (w 0x23ac2d782df0626 0x10430b81e505ba 0x13bc0e2819909fa 0x19600e800d004e))) (q (q (w 0x19422f81ed0a4d 0x13bc00e8617038a 0x114032c00d004e 0x20bc35b406d8476) (w 0x1d2459c86b280e3 0x2d7c189409b8eaa 0x9c00e861700da 0x1b45af802280db)) (q (w 0x1b6013801d0c2e 0x27612b80751059 0x2f6403a88231059 0x7940f6862d00be) (w 0x1b427e83630c2e 0x9c277801d0382 0x1c43a04027801a 0x9c01183131032)))) (q (q (q (w 0x9c189808b00ca 0x184c2d7895a804f 0x13bc5be8c7880cb 0x72036c1990c2e) (w 0x2c6a038c02705ee 0x740208617005e 0x41c564402f801a 0x184c2df808b02c6)) (q (w 0x13b401b80710082 0xbe0178313001a 0x184c30a85af1261 0xbe0068041005e) (w 0x16bc13a8b7d0139 0x10430b861300ca 0xbc013801d0332 0x9d40364037801a))) (q (q (w 0x340178037008a 0x1c40138015003a 0xde2718a5c805f 0x11600e82f9004d) (w 0x11443a8ca311cd 0x9c00a8071006e 0x1fa201bc02f001a 0x1b343ee891d05f2)) (q (w 0xbc01380711316 0x3401b84ed003a 0x335413e89b8801b 0x1afc06f86d90dc2) (w 0x54038800d0e92 0x552006c01d004e 0xc4c163808b1a76 0x59200ec16d0dba))))) (q (q (q (q (w 0x743ba834f197e 0x1b641698cd50dc2 0x15a00ec6bf01be 0xd240f7875f0422) (w 0x1f0403a8cbf04b2 0x1dd41698165034e 0x58c269875e804f 0xf4302402f906a)) (q (w 0x68c02089cb02b6 0x5a400680d10046 0xedc271890c806f 0x118421287bb0b7a) (w 0x954268808d028a 0xc5c0f78285014e 0xcc409a831904b6 0x66c01b875f0692))) (q (q (w 0x9c06c87750f16 0x343a4801d0046 0x1f0460d86170082 0x1a7403d802e804f) (w 0x1f040068775004e 0x185c3a4801d05e2 0x38200ec00d0082 0x50c4f983130392)) (q (w 0xbc3af808b102e 0xa843c58c1b106a 0x7400680150eea 0x340208a670f82) (w 0x59409980b2803b 0x37c46f816105a2 0x17642ee87e8804f 0x1163fb892a805f)))) (q (q (q (w 0x2840ae83e71241 0x17fc44684df06ea 0x10944a64065803a 0x1b600682a50b72) (w 0x184c44680650e8d 0x196036801d0082 0x3403285dd10e9 0x10941534065803a)) (q (w 0xcfc3b6406d801a 0x32038c8790dae 0xf9c255409d8582 0x29e0b180a189be) (w 0x246467d80370085 0x309c053816101b2 0x299c04e83230242 0x74020800d00ca))) (q (q (w 0x16c4e684ac806f 0x1cac20782f502c2 0x2741918121006e 0x3400e804114ce) (w 0xbc036802a806f 0x3440b488591886 0x2043668cfb1906 0x15cc46f81611232)) (q (w 0x1c7c3e98cf10eda 0x12c425987570f42 0x1945338037096a 0x24ac00e8041001a) (w 0xb84021402b803a 0xb8c02082c90c26 0x3600e802b001a 0x762b084810ad1)))))))) (q (q (q (q (q (q (q (w 0x13c42d5828510a1 0x1f9a015c5a109c6 0xc6418d83310522 0x79c00a8054805f) (w 0x10e10984c4806f 0x137427083f91881 0x196127832480b7 0x1b5a036c34f0efd)) (q (w 0x1b2204ec129026a 0x9e3a98799004e 0x185c03a808b02a1 0x2ce0438910814f) (w 0x2e60b2814f069d 0x2ee34b86911605 0x326002800d1681 0x10b2068c3970cc5))) (q (q (w 0x3561918325054a 0x20e0fa80831145 0x154206bc0e91825 0x2142074c3c7079a) (w 0x119205fc2ad017e 0x40e0068421091e 0x1d92083c00d0c31 0x1d42086c76709ca)) (q (w 0x214c2704113969a 0x202a08ac0551276 0x203449d875510a6 0x1d2208ac055022a) (w 0x48408a81179276 0x45602a8831064a 0x80208cc5891625 0xb84584411b8c92)))) (q (q (q (w 0x105c09a84ac823b 0x32ec2b687dc823f 0x2efc3d341298aaa 0x4f627d84f50f96) (w 0x23ba0a0c00516d5 0xaac47d8c65018e 0x137c2ca843a828b 0x30844af414f8692)) (q (w 0x14840f68b9c82a3 0x56e07c814082b3 0x5ce26d85911411 0x5d637085ff1189) (w 0x14e453f82b91941 0x15dc2e085ef11a2 0x268450485750cbe 0x242436d86cf0dc6))) (q (q (w 0x1bac23e84830b82 0x17b20bbc1750dc2 0x1b840ba817702e6 0x329a0b9c6eb0b82) (w 0x5d60fb881f1026 0x18dc60c88a309d1 0x97c13186230322 0xee0fb803b02ea)) (q (w 0xfba0bac58d0a79 0x5de03a824b0e1a 0x5f40c089150e25 0x63e20389d6831b) (w 0x1ca4339808d0491 0x6463f284ef0fc2 0x644172881d0ed5 0x9420c8c7e500ea))))) (q (q (q (q (w 0x1e020d2c78118be 0x27c68441a9900a 0x1a9c01e88f70c2a 0xdc408183790352) (w 0x86c118822f11b6 0x23ac14281a51142 0xc0e48101168a 0x5400687d10f3e)) (q (w 0x41c24b87be807b 0x27c0c8803c813f 0x6042a9403d8b42 0x104438c409f82fa) (w 0x2f8c51241918972 0x1d4a0d2c2110b16 0x6be00a81a9916e 0x289c3ef8bcd167d))) (q (q (w 0x1e40d786c9093a 0x31414287390d4a 0x5bc544849c80f3 0x37c56b8738835f) (w 0x6bc00a87530d92 0xb04159407980f2 0x1e6191801500f2 0x1ce461981af0d49)) (q (w 0x6bc0908078835f 0x54417875280f3 0x1ce404580790d92 0x1ce4647876880f3) (w 0xfe4331407980f2 0xf7426e84e10962 0x2c425641af8882 0x206439c41bd82c2)))) (q (q (q (w 0x6f203cc0790efe 0x2cbc03c41bd825e 0x70e13787bc837f 0x31820e3c56d01a5) (w 0x49c19b80790b1a 0xcdc630807883a7 0x1da43f386e9024e 0x189c298818e83ab)) (q (w 0xaec263808703e6 0x7ec4f688cb1356 0xc640b087df015e 0x1f640ea858b062e) (w 0x1f2c3cc871703a6 0x49c3f3833700f2 0x2bca0c7c7690dd2 0x96c03c83491232))) (q (q (w 0x1ba43f3818f024e 0x1da4374814b0ed2 0x52e6c28162824f 0x52a0c7c3310631) (w 0xc2c1a9812702da 0x96c30141278bfe 0x1ba436e8d05024e 0x63c3bf8319066e)) (q (w 0x258a093c7bd00f2 0x39c33a414b873e 0x52c331418f8832 0x20425786270c2a) (w 0x207426f84330036 0xff44a180af1a52 0x49c3f381610636 0x1f2c3cc87170ed2)))))) (q (q (q (q (q (w 0x15ac24841278f7a 0x29e406984af096a 0x7bc09382110fbe 0x1f9a093c7bd00f2) (w 0x245c4ba84af0c26 0x335c52283fd1256 0x1d405386a504ee 0x185c03c81631232)) (q (w 0x2bca0a5c1270f7a 0x2464053825b069e 0x1da40938079103a 0x4d43b441278296) (w 0x2f4c6a887de8297 0x1e43cd881d0ed2 0x74e3de812702ba 0x75609088970295))) (q (q (w 0x75452281e11959 0x49c30b807903a6 0x1b617d806c83a7 0x14e4579807b0031) (w 0x18ac03687e5069e 0xf3c2cf839f0cc6 0x42c03c87cb0f32 0x137c270843304b6)) (q (w 0x1ef200cc1d30f7a 0x137a00cc01907fa 0x1f92036c7bd179a 0x1f920e9cbf705c6) (w 0x9a04bca41012e 0x1b2404b84af03a6 0x9e3de82b70032 0x1b63de84b500d9)))) (q (q (q (w 0x1f9c49584b50f79 0x28a2013c7bd004e 0x182c1cd847f079a 0x137c26e8bf70c12) (w 0x12d43de86c90f32 0x1d430640978f7a 0x543a981e1105e 0x23d20e9c0790f9a)) (q (w 0x2fdc24381d5895e 0x2e20ebc6c90f7a 0x1f94176875301be 0x185c0e9877f03ae) (w 0x9c52280190d92 0x640e986c88173 0x6a20e9c027148a 0x1e6c191843f050a))) (q (q (w 0x2a1c04b41a980f2 0xa40d487690662 0x49c090807900da 0x9c52280190d92) (w 0x74c3bf80b90fce 0x6457f814a8033 0x49c3cd80790c2e 0xd240e187e6804f)) (q (w 0x1dfc19286a50ed2 0x96c138822d04e6 0x49c0908019004e 0xb04428401980f2) (w 0x21c0de8626804f 0x3441db8b3f0102 0x640df4029967a 0x1e6438b80288033))))) (q (q (q (q (w 0x12cc27084330f96 0x6600c87df09be 0xf72014c1ef04a1 0xff400c406d8886) (w 0x7240e5855e8033 0x6600c87bc80f3 0x9cc1d889c90d2d 0x1de40f28bc90cde)) (q (w 0x1634129867b00ea 0xc8400a82110396 0x14ac0bb40978422 0x3644a788768173) (w 0x2f941c840d190a2 0x72c23d878112ee 0x18f2093c0150ee6 0x81c06c812710e6))) (q (q (w 0x1dc406181cb01c2 0x84c37e80f50d6e 0x49e00a885101a2 0x1dcc35b847b0c79) (w 0xb8c1648781120a 0x49c12b81e517d6 0x38437e80c301ea 0x1dc406882070426)) (q (w 0x542c681cb0ef2 0x1e02068c85101b2 0x1dcc2958be516d2 0x4645a485290d6e) (w 0xb407c8b45164e 0x21440688003006a 0x25c2c681cb002a 0x2d2429585f28007)))) (q (q (q (w 0x72c51986fd006a 0x27d2016c015012e 0xc240f2825700ea 0x16340e58015053e) (w 0xb201ac10b0006 0x72c01a8a33020a 0x42c00a8773012e 0x2e42cf402d8bd2)) (q (w 0x9cc34b825b0802 0x81c5938253006b 0xa7c1768b090173 0xc2c681cb0016) (w 0x540168781012e 0x34417182b481a3 0x25c001802d0f02 0x2c05c402d802a))) (q (q (w 0xb8c17682b51612 0x72c016847b0f02 0x25c3b980030b1a 0xd443b402d802a) (w 0x1de414f83e51612 0x5439381e50006 0x61c0cf80428173 0x1dc40f280b9056a)) (q (w 0x56c001858d0396 0x1c9c04b802d0d6e 0xbac2eb4043802a 0x1adc02182530582) (w 0x16340e58779005a 0xb600a87270006 0x94c5ab81ed1719 0x10e2c681cb002a))))))) (q (q (q (q (q (q (w 0xf94584823510dd 0x13b4150804303d2 0x72c00a87790976 0xb0408440438006) (w 0xd400a80030ef2 0x10c0f2801510ee 0xa7c28d8a32806b 0x79401a821307ca)) (q (w 0x25c0e580150ef2 0xfc201ac0430006 0x21541bd831b094a 0x4244b881ed09c6) (w 0xb040f7820700ea 0xb401a825304ae 0xc14280430032 0x72c3bc80970eb2))) (q (q (w 0xe00a87270b1a 0xc3be83b707e1 0x54393817506f6 0xb600184f300ea) (w 0x95c1f282e31739 0x72c3bc8971005a 0x1c9c00184f30b1a 0x3d446d402d802a)) (q (w 0xd600a821b032a 0x16340e580ff1621 0x25e09686968087 0xdec02186fd011a) (w 0xc279849b02ea 0x1c9c016887700ea 0x9cc04b4043802a 0x10c42882c11612)))) (q (q (q (w 0x21dc129812b00ea 0x13cc0ba837b005a 0xc393858d0396 0x2e7c22a402d802a) (w 0x316430887828087 0x21442718b8b0b5e 0x1bf40198b5705ca 0x72c129805f03de)) (q (w 0xc3be87270b1a 0x1a5a019c015005a 0xdec096409785d2 0x96c04b80b990aa) (w 0xcc00a86970e4e 0x7a405c40338126 0x21dc11686970506 0x16340e5803304ae))) (q (q (w 0x472019c0150e4e 0x1a5a049c01503ca 0xce00a803300f6 0x340404686ef10ed) (w 0x138c42880030efa 0xa8417181cb02b2 0x9cc13b8b09005a 0xcc00a87270b1a)) (q (w 0x11ec02185f2811b 0x1adc3c0808d0ee6 0x214406c809305c6 0x9cc13b8b090542) (w 0xcc01680150e4e 0xd444b83088087 0x31643c14035802a 0xd417184811312))))) (q (q (q (q (w 0xc05f81ef0efa 0x2c44271885101ea 0xb437e82ad01c2 0x72c3b8825300be) (w 0xcc02184d10b1a 0x231a01ac0150e4e 0x2d7c3c08c2b08f6 0x1dcc35b803505da)) (q (w 0x214407080c301ea 0x17c26886fd055a 0xb4019804304a6 0x1c9c0e5858d0006) (w 0x2b02001c0150ee2 0x26ca016c1b104d2 0x12cc42c403389ca 0x7dc18a40358962))) (q (q (w 0xa1c147803a8087 0x2c8201dc0430522 0x2fcc69d408d97b6 0x24e03a8107002a) (w 0x2d943aa88c71641 0x33744248341116e 0x540838055050a 0x2a45e980930646)) (q (w 0xc7405285008127 0x25e424829d03c2 0x41c04b809304ad 0x1a4a049c0a915fa) (w 0x337404788b713d6 0x174142882317e6 0x93c03283210242 0xdb41c7405d80aa)))) (q (q (q (w 0x64c30a80390b0a 0x140418e854d047a 0x337c02a4065981e 0x23c4b7827e811f) (w 0xe3c02c801500aa 0xc8c14288230072 0x216c00a809500ca 0x14040f581e10bfe)) (q (w 0x174128820f181e 0x17fc42d850103c2 0x16343428c0f17a6 0x8242444039802a) (w 0x16c43094059938a 0x16fc08a405d8412 0xc1c188805d0b6a 0x2fa4192832100b2))) (q (q (w 0x163434280390406 0x24a01cc5ff002a 0x17fc01c80a910b6 0x95c03a815e8073) (w 0x216c35d80e3012e 0xe43a280550bfe 0x42202cc121002a 0x1761908b1b152e)) (q (w 0x17402c89990645 0x21242ff885b0d76 0x16601c80150e8a 0x1d140cc893d132d) (w 0x25243c9405d802a 0x1645b3858d0356 0x12243cf805d10b6 0x241b0800f0026)))))) (q (q (q (q (q (w 0x5402a803906c6 0x2c7a004c8490bfe 0x9c42808a970bba 0x1782004c00904ea) (w 0x232007c36306be 0x5418f85670422 0x80c1d640398012 0x2600a80090072)) (q (w 0xe6004801519b5 0x67c1188b0705f6 0xc1a02cc015075a 0x17600a88330baa) (w 0x541a983a511cd 0x24ec3aa4065833e 0x18442df8117081a 0x35417d82350242))) (q (q (w 0x164424805506a6 0x103408b408f802a 0x1d22049c01500aa 0xc8c142840d12de) (w 0x5402a80930242 0x48466681168127 0x184c41984af064a 0x5402a80930b7e)) (q (w 0x1d5457086a68127 0xc4c02a82fb0126 0x23c0b78009002a 0x14dc02384ce8013) (w 0x8dc1a888d91a56 0x5340b889890b02 0x6640cf8305138a 0x1741908065064a)))) (q (q (q (w 0x2600a80590012 0x26004883b0071 0x6201cc23b12b5 0x138c2d180478b7a) (w 0x9a44c04059881e 0x155a02ec2450482 0x62032c1fb0776 0xfdc059408f9632)) (q (w 0xe7459e409387f6 0x2bc432383850cba 0x2561db855703fa 0x1df204bc0c90031) (w 0x1cfa052c7831ac6 0x185c42340a9903a 0xdc0a280548167 0x2fe1db81288173))) (q (q (w 0x63a061ccbf0b3d 0x27941f640c9825e 0x62068c08b19ee 0x16842f240d58b6a) (w 0x3d62d084f281c7 0x10aa07cc5a10565 0x108400c41058b42 0x4562d880188217)) (q (w 0x6208cc2ab0031 0x1684278411d855e 0x4a62d088b4824f 0x62095c6670031) (w 0x1684519412d9436 0x5362d085e28297 0x620afca9d0031 0x2cd400c417190da))))) (q (q (q (q (w 0x63e40b801882ef 0x297a0c9c5a1160d 0x2aac00c41958b42 0x6ae4e280188353) (w 0x620dfc69f0031 0x168403941c3870e 0x74e2d083a680e7 0x1f20ebc5a10a25)) (q (w 0x10400c407d8b42 0x50e0a180188083 0x159a0ecc8890031 0x168452341df8b42) (w 0x2662d0809883c3 0x2aa20f3c4890031 0x23bc00c41e98b42 0x7b6173801883d7))) (q (q (w 0xba0f9c5a10759 0x3400c402f8b42 0x6ce0d98018801b 0x62083c1070031) (w 0xf400c41f59a82 0x4f62d0813c807b 0x56a0a0c5a10281 0x40c00c415b8b42)) (q (w 0x7f62d082428207 0x620a8c1510031 0x16840464145828a 0x6605c8018811b) (w 0x2e63ac84130ef9 0xc92100c5350ef5 0x31120afc15f1542 0x29dc37542098b1a)))) (q (q (q (w 0x1014645420d8f7e 0x8564a1875e8427 0x1d2210dc2910999 0x103c06a4233947a) (w 0x8d61a5877481ab 0x28e211bc34b0eb1 0x17e4094423d8bfe 0x90623989028253)) (q (w 0x1efa121c5410005 0x2943c042498fee 0x1c44678782814b 0x40608081408497) (w 0x53a109c21309bd 0x212461e414f896a 0x6760d181a1033a 0x1eda0d0c37b0871))) (q (q (w 0x360c3f4419d833a 0x92c03887588347 0x18e031869c80e3 0x92e446809d0951) (w 0x68a106c20d0ed5 0x9362f785f30b82 0x203a127c19d06f1 0x6740084253833a)) (q (w 0x1e0ce80068023 0x422137c19d1191 0x67457b4109833a 0x9d60ce8bac84e3) (w 0x22c213bc19d1791 0x6745f5427d833a 0xa0e0ce862c8503 0x33a209dc19d0275))))))))) (q (q (q (q (q (q (q (q (w 0x674216428f833a 0xa760ce83e48537 0x187214fc19d1795 0x6742dd42a1833a) (w 0xa964278bf8833b 0x22ba153c2f305f2 0x543a481c3169e 0x23446b687fa8553)) (q (w 0xaae07a85c111fe 0x1ee2156c94f04b1 0x96c1238b610412 0x154c27183530f7e) (w 0xaac0bb82ad03de 0x69c15487c10a5e 0x1afc06f872d05a6 0x1e2c17882c90582))) (q (q (w 0x1efc00a87bb0e92 0xd4a0bbc2a5054e 0x270a0bbc17703ca 0x5bc0b68015110a) (w 0x6aa0bbc1770a16 0x1fb43c44209895e 0x6aa123c35706aa 0xcbc60e42a58082)) (q (w 0xd3c2e58164854f 0xb8c17682808553 0xab62c48ab28557 0xabe040813302c5) (w 0x36e12380db0249 0x16aa092c00d09ad 0x302a158c50d12aa 0x219a159c0751562)))) (q (q (q (w 0x255c3a242b58c2e 0x12dc12382128577 0x84e135826d0686 0x422083c589020d) (w 0xc945968aa1186a 0xe5c2f642c18646 0x196a161c5330a1a 0x129c256804b0796)) (q (w 0x11e4238890307e2 0xd2163c247082e 0xfe4169c2af1906 0xb5e12384e109ba) (w 0x136401a83971679 0x91c4dd42db848e 0x3415081de85bb 0x91c169400d802a))) (q (q (w 0x1882150cc4303bf 0x91c00042d3848e 0xb7e12386248003 0x2812172c2470c4d) (w 0x91c32f42e7848e 0xbce123885885d3 0xd9217ac2470cc5 0x91c30d42fd848e)) (q (w 0xc06123861e85ff 0x2a12181c2471369 0x91c5404305848e 0xc261238af0860f) (w 0x3062188c2471135 0x91c6414315848e 0xca612388e4863f 0x15e2197c24718a5))))) (q (q (q (q (w 0x91c25f4333848e 0xcfe123853a866f 0x122a091c2470245 0x91c2014341848e) (w 0xd2612384068687 0x16a044c2470111 0x91c0d7405b848e 0xee123803a835f)) (q (w 0x34b204ac2470129 0x91c01a4351848e 0x1b6123806c806b 0xc4a021c2470085) (w 0xb24094415f82be 0x91e00a85408253 0xbca121c0150485 0x283c43f42c985fe))) (q (q (w 0x89418443559056 0x8961db89150aa2 0x202c4b585bf01a9 0x33414582be81ab) (w 0xbf4318832b0b9a 0x3360db863f0602 0x188a0dbc31f0c45 0x844156428b85fe)) (q (w 0x7660ec8184855b 0x1be40f7813509a9 0x8742c48736857f 0x62415f874502ea) (w 0xafe0c2835f06ba 0x5d410e81bf042d 0xd740c482bf03b2 0x1a620dfc18506be)))) (q (q (q (w 0x99434d86bb02d2 0x1bf420b83b719c2 0xd740ba8313002a 0xe842cd41d98312) (w 0xd7443e85250c2e 0xc4c0ec808b1a22 0x6241ae81750cfa 0x5d467e831283b3)) (q (w 0x764338818906ba 0x7b40f7820b045e 0x2b420ecc185037e 0x4840c4835d02ea) (w 0x14a40e282770646 0x5d40ec82190b12 0x6fc0c2835d0312 0xd74156841a82eb))) (q (q (w 0x7442a48522838b 0x94a0ecc2110b12 0x76410c858d0312 0xd740ba819b038a) (w 0x67c0c4818506ce 0x1524292419b837e 0x163410c819903a2 0x80c0f1829e838b)) (q (w 0xd7455988950a52 0x5d40c281bf0312 0x16240e241d18336 0xd741b3818903a2) (w 0x12aa0e2c175030a 0xedc0908615095e 0xab433e8b250646 0x6240e281e701f2)))))) (q (q (q (q (q (w 0x6141b4835d06c2 0x66e0cd81bf02ea 0x7bc15681c70cf9 0x6fc0c2835d0312) (w 0x5d60cd87a302ea 0x5d433081ef104d 0xee437e419b8626 0xc4c0cd8745002a)) (q (w 0x20f20cdc1ef030a 0x59415d80d910d2 0x11cc2378902837f 0x1ac420b80c90d12) (w 0x6bc07941c58702 0xb94317878b038a 0x135418d82950602 0x84437c81350ffe))) (q (q (w 0x5e40f785350f2e 0x19840cd81850cb2 0x4440aa40f382ea 0x11c3c78aaf063a) (w 0x2512088c3610082 0x44441e80ef0686 0xb940d786bb02d2 0xedc68981bd0ce2)) (q (w 0x7b400786f50cfa 0x11040c4865902f2 0x5d433081850336 0x20f423684628223) (w 0x193414c8a5705ae 0x36405782b90002 0x4d43ff831b0632 0x5e40f781110df2)))) (q (q (q (w 0x20fc09281850cb2 0x21c040869901e6 0x6fa000c18500f6 0x155c272812503da) (w 0x5d433083b703de 0x614007867d0002 0x440e40f38336 0x2d1400980f30df2)) (q (w 0x264c137400181c2 0x185c628401381ea 0x1c7c3e982a081c3 0x120c16440f3896a) (w 0x137c1e3804f082a 0x58c4878a7709ba 0x9dc0004111896e 0x2cc0e58203041e))) (q (q (w 0x21c09782e48003 0x6bc06d816502c2 0x55615786f30e96 0xfd41f683c909bd) (w 0x21c09782fe82eb 0xabc06d816502c2 0x62c4c585d281b7 0x1a0406d817f0302)) (q (w 0x11040d782e905e6 0x5e6242847f090e 0x61627b84f91259 0x5e6092894302f2) (w 0x185c51d8d330025 0xae41a54013824a 0x25f4009418b852e 0xbb41718be70d76))))) (q (q (q (q (w 0x1aaa009c2ef02f2 0xbbc0bc80131932 0x4c4c586cc8027 0xfc2009c17905de) (w 0x2f9a0cdc087070a 0xbb41ca824f1a66 0x11b435583410bbe 0x250c1718c910962)) (q (w 0x262c36683fd1256 0x17a436086bb0882 0x5e4225801305de 0x9cc1a7803e8027) (w 0x29c5d1403f84b6 0x60c10281bf807e 0xdec00a814b053e 0x217413e418386ba))) (q (q (w 0xb8430b8183038b 0x69c039418386ba 0xdec00a8a4b1602 0x5430b81bf06ba) (w 0xff4031407386f6 0x2e8c03a807b0146 0x1cc116822f1066 0x2c00883c1003a)) (q (w 0xe8c1d480e30306 0x185c1c9836d06de 0xdec17081270046 0x72401882828017) (w 0x8c30b800b0282 0x23742d5400b85c2 0xa140a982031602 0x185c5a28141000e)))) (q (q (q (w 0xbac07e8023002a 0x712003c125024e 0x4d43ac40318c2e 0x16942e1809480c7) (w 0x1d9408687670ed6 0x1ce15781350ec2 0x5940ba8163015a 0x172467d84a88147)) (q (w 0x2f4220824b00e6 0x184415980ab018e 0x12041178205029a 0x185c051807b014e) (w 0x87c20783610476 0x4940eb829f007e 0x2a62039c0150046 0x1cc00e820701c2))) (q (q (w 0xc40eb829f007e 0x119c1b0840f000e 0x185c09382e10016 0x8c0098015024a) (w 0x1722003c2eb01fa 0x24403880cf018a 0x1844117815b0296 0x412b805f029a)) (q (w 0xd3c1a5825b0166 0x90c00a81250c2e 0x21440848c2f0396 0x8c07e802705d6) (w 0x651e8013000e 0xd3c4f185c511a1 0x1b144a1847d05ea 0x310c22086ad0d82))))))) (q (q (q (q (q (q (w 0x127c01540078d96 0xaa44fe80d902b2 0xff449580350c72 0x1c0e585051886) (w 0x1adc09286170896 0x436586c1002a 0x1adc68d81790026 0x60bc80150002)) (q (w 0xe5c003c2ff0069 0x128c1f583ed003e 0x137c005c2af025e 0x144200ec4e10027) (w 0x127c39e84e70186 0x310c1cb839f07d6 0x1a0c4ba803505b6 0x20417282ff0cee))) (q (q (w 0x5840b180eb01ca 0x10cc0928617003a 0x34da015c4e109be 0x10742d440318602) (w 0x58c0438031015e 0xabc005875702c2 0x5e4000802b12ea 0x12bc270844b024a)) (q (w 0xb3c379402b89be 0xaa01fc17f02f6 0x6000803f030a 0x20743ff80870061) (w 0xff4000402b855e 0xfe0908c348003 0x17e179847d09b9 0xc7c16b847d05e5)))) (q (q (q (w 0x7bc0534071855e 0x1dd2039c16309aa 0x2461a7869d04f2 0x207412d802300f6) (w 0x1ce09a807312f6 0x1d24051c01513a1 0x96c000812500e6 0xd3a059c0010ebe)) (q (w 0xbfc31180bd84da 0xcac0f7831b052a 0x20404380a7065a 0x1ed4383881d0696) (w 0x1d2400a8775026a 0x2cc000812500e6 0x1dd2039c0010ebe 0x2ce000801504ce))) (q (q (w 0xc4c1768aff17f1 0x29443c586170166 0x1cc0b181210002 0x30e5968bf88167) (w 0x7bc4b385350f71 0x35ac09d80f50f76 0x30e52880c30332 0x169c12285090375)) (q (w 0x62c2e281ef0bde 0x1904327825d064a 0x98435f80dd060a 0x36406183130046) (w 0x4bc05987bf02ca 0x1c1c09281630242 0xb2c039830b0f6a 0x2ce00080150eea))))) (q (q (q (q (w 0x28e05980010145 0x72c1db86290aad 0x7bc10882570f76 0x1d404580a70626) (w 0x409286170146 0x185402b40a380e6 0x34c2b58995095e 0x2fe401f81ef0f76)) (q (w 0x18a426881c1107e 0x83c3dd83b70aae 0xf5434e81ef0406 0x1d403d80a704ae) (w 0x734160403f8c2e 0xedc5a1407b8382 0xad407a87bb0a52 0x1ee3c5861700f6))) (q (q (w 0x1c043dd86290449 0x394090807b024e 0xfc0b2816301d6 0x1d24157830b0626) (w 0x2b6401186be807f 0x28c3a4803f0476 0xfe0398001024a 0x2b643a4834f048d)) (q (w 0x418980230d7e 0xfa011c03f04b6 0x400a877518be 0x28e13c89d080f7) (w 0xfc12d89190121 0x2742048c0010046 0x1cc0488885001a 0x36000803f04b6)))) (q (q (q (w 0x1afc06f80a319a9 0x8c03d8749001a 0x6000803f04b6 0x5cc376400d8f1e) (w 0xfe59781768047 0x1ce0c48187011d 0xa7203dc00103a5 0x23e12b825903ca)) (q (w 0x141a048c0c70209 0x94418940a38002 0x2ce07b8096814f 0x28aa039c19700e5) (w 0x110403840c38002 0x1c40b040c58ffe 0x137c259800b018f 0x1c4c4a183fd0906))) (q (q (w 0xbec3f080cf8f8e 0x24aa06ec0150ea2 0xb941a140e19a8a 0x3d6043830681c7) (w 0x6bc26f80db0069 0x12143e3871307fa 0x36e4a180dd0d8e 0x155a06ec12f02c1)) (q (w 0xc0a07bc05100a6 0x135a07ec0e7089e 0x80c18940018002 0xb5414280588213) (w 0x1b3202cc1b1114a 0x36c3dd41259306 0x58c0298aec81b7 0xfe44b583590102)))))) (q (q (q (q (q (w 0x137427080ed0796 0x1db209dc381128a 0x2baa0a5c75714ae 0x24ec19c414d90a6) (w 0x56623a882a82a7 0x19da07ec0fd0685 0xd220adc4eb05ca 0x9c047417585ca)) (q (w 0x22436a40278396 0x1d243a586f30e7e 0x36403a8026811f 0x1c2013c16102c6) (w 0x1d843b5873f1886 0xc7c16d41798882 0x1d543f082d70307 0x11920c3c2af0f9e))) (q (q (w 0x3cc3ab418998ba 0x5840508249096a 0x4597418b82c6 0x5e60bc875e832f) (w 0xbcc1db81bd05fd 0x666157874b0ea2 0x6ee0778107006d 0x6fe3b588ff0ed9)) (q (w 0x70614c83150c9d 0x7020e2c68d0d39 0x9a0e0c2b9015e 0xc4c00581cb8b1a) (w 0xff44a1881909be 0x7363b086f70ebe 0x72e49181cb0625 0xc4c2c68135004d)))) (q (q (q (w 0x7360e68027991e 0xb444ba82890425 0xff41a781790696 0x1dac39f875f08fa) (w 0x7463b086f7042a 0xcac026826d036d 0xd3c40e87ff065a 0x6de14883170636)) (q (w 0x4d43e7871b0eaa 0x31424182d683a7 0x17ac5188902818b 0x32c199892d09ee) (w 0xdec2078b3d0fda 0xdc135846908ca 0x11f41a7808701b2 0x137c410846d0906))) (q (q (w 0xff44a1881d0ffe 0x62c00081d30bfe 0x7660e681d1026a 0x1d2438387b5036d) (w 0x7340e8813503b2 0x1d040628774836f 0x1ddc37d87ff0396 0x7363c0875900c6)) (q (w 0x3143ff41b7836e 0x7460008976818b 0x1d7c1fe801d0395 0x7601387610dee) (w 0xb4423e82b90425 0x250c0bc834f0696 0x1cfc3b586f70ec2 0x9e3af83fd12ea))))) (q (q (q (q (w 0x1c6c3aa81bb030d 0x66438880ce830f 0x41c232818d081e 0x61c6218821006e) (w 0x34a4495846d0866 0x21c09a83fd1286 0x43ff80d9103a 0xcb41958c8c820f)) (q (w 0x1d241a5834f063e 0x20408387070f6a 0x74013881d0ffe 0x126200ec1cd036e) (w 0x65c189402787ea 0x61e0008618820f 0x9b40408087067d 0x6661a7816504d6))) (q (q (w 0x1d543758291054d 0x11f402d41b78ed6 0x16e0138c4305ea 0xc4c0e5c00116fd) (w 0x59407a8160839b 0x3ac07282e481eb 0x4042af41d981ea 0x5f437180c483c7)) (q (w 0x171c0db84d50e2a 0x276165809d07be 0x6b416882210c69 0x5e41a7834b0a6a) (w 0x1dac3b38765021a 0x7416587610dee 0xcca04ec09d028e 0x310c258834f0452)))) (q (q (q (w 0x1d7c3b58abb125a 0x743b587650a5a 0x1220dbc54b0bfe 0x1d5418980d90282) (w 0x79600088191002 0x78a0f6c687006d 0x7b408781e38002 0x17fc0f288190626)) (q (w 0x614311410f803a 0x2dcc26a4203865e 0x840ed820302c6 0xcac19681a702f6) (w 0xd2c167825b061e 0xa4440c8313069e 0x69c1aa4021821e 0x40808aaf03ae))) (q (q (w 0x25ac1c082c6821f 0x7c20ebc0e7082e 0xd3c2e28221061a 0x43c3a4806b09aa) (w 0x21c06c81d7006e 0x20743ff82af0626 0x1ed43df87b9191e 0x7401088070e0e)) (q (w 0x43e0db854b0043 0x6de23e848305cd 0xff43b08abb1286 0x3ac19581b883af) (w 0xd2c167826b04da 0x1d3c148834f0332 0x24aa0dcc7c30e1e 0x6141fe8943036e)))))))) (q (q (q (q (q (q (w 0x7b40f18d1a836f 0x76e00e82cb03ca 0x1cfa0e9c1d30ed5 0x27608785ff013a) (w 0xbd4066831f01e9 0x143450a838505e6 0x5ec135826d00ca 0xd3c23e852d09ca)) (q (w 0x250c49581b913be 0x310c04e8021030a 0x740ed881903a6 0xbfc20a82f28043) (w 0x1c441bf8a15037a 0x1eec4ca83b700ca 0x277c01287b50e0e 0x1d7c3df87b91296))) (q (q (w 0x8431488070f76 0xa2010c01d021e 0x4d40c5402984b6 0x1db44fd876480cb) (w 0x6dc3f4409d8ed6 0x2740a7854b0fba 0x746798021003a 0x194402d409d8042)) (q (w 0xc4407484de819b 0x17bc19e835108fa 0xa5c1a581ad037e 0xb0c2d380b7019a) (w 0x4342e085a50e62 0x1dac3b3876d0eca 0x4c205bc7610dee 0x250c23681a30146)))) (q (q (q (w 0x93406c88d68147 0xa4416885ab0b2e 0x252c1bd80a30eae 0x1fa43f184e5174a) (w 0x7405b88350fba 0x1f0204ec09d0042 0x8404e875f106a 0x1a603486128043)) (q (w 0x276074856f0b31 0x1dec3c081b70ee9 0x28e010854b003a 0x1c418981e30e81) (w 0x1bec0458b151886 0x23743be809d0eee 0x5841ec877b0a5a 0x1dd446e806302c6))) (q (q (w 0x7401087810146 0x74468877a80e3 0x843c080710b82 0x4e1fe80128043) (w 0x1dac37b87611056 0x4d43af801d0eca 0x27625b80a080e3 0x9b413582bd16c5)) (q (w 0xd3c11b882b0272 0x1dac37b87610042 0xf2051c01d0eca 0x440c8313165e) (w 0x13041d98342807b 0x2043f782e50f7e 0x39c38d87cf0702 0xdc0b0881d0036))))) (q (q (q (q (w 0xcfa01ec7db007a 0xd3c040826d04d6 0x33640e80eb016f 0x1c6c01e875502c2) (w 0x1c4010801d0f9e 0x1c2c3a8403d8146 0x3d6491810681d3 0x6f4207868b0061)) (q (w 0xd3c014831a821b 0x157c03c8b45050a 0x43438840298002 0x112c3dd8707076e) (w 0x6c040800101b2 0x1d401484ef0256 0x248c189816102c6 0x3d400e80210596))) (q (q (w 0xa603880a3007a 0x24aa03cc9231ae5 0x352086c47503aa 0x1eec3dc8711089a) (w 0x58407a810d09de 0x8400e8029006e 0xa603880a3007a 0x61438780c50e9d)) (q (w 0x1a43dc40c5836e 0x45c01b40698082 0x31740d4406980d2 0x58406c80d5812e) (w 0x532086c54b09de 0x31408680371276 0x8400e802900d2 0xa603880a3007a)))) (q (q (q (w 0x1a620f82e50cd9 0x2dbc38881bd085e 0x2040cb87e30eba 0x6c38f89230626) (w 0x28c2258161103a 0x316014802100e2 0x23441958c9f14f1 0x19dc341834b09d6)) (q (w 0x2e5c040894b05ca 0xdc07387dd0e3e 0x207400d8021018a 0x7401481610146) (w 0x2da014c071007a 0x200a01ec71f0fa6 0x9b432240718002 0x15b45b080d304d6))) (q (q (w 0x1d9c3b287611032 0x28e099876b0e62 0x6f425684b900d1 0x6c04083b714f2) (w 0x1d9c051816102c6 0x1c4014801d0dee 0xa441a844b0042 0x2bb404381748043)) (q (w 0x1d8434783b70322 0x28e09781330dee 0x1a3c157819102e9 0x39c07686f70ec2) (w 0x1d943b380a302c2 0x740108835006e 0x30a00ec0710052 0x8625a898308da)))))) (q (q (q (q (w 0xa600e806301e9 0x1a051c4b51035 0x206c0408c430162 0x6c3bb86fb026e) (w 0xc7a003c7ff103a 0x1c3c040b7877a 0x74014875900c6 0x662003c01d0eea)) (q (w 0x1c1c3da8749019a 0x4474401d8ebe 0x30e4ba876c8053 0x284a062c1cb1a3d) (w 0x2e5401b40cd810e 0x3fc04b40ed8282 0x6f415782fe812f 0x137c1db82db070a))) (q (q (w 0xff43b384e1167a 0x3d63b086f70eca 0xb9438887c7035d 0x2abc055840f0056) (w 0x6c040818d00fa 0x112c3ff881d01b2 0x40407a82cb0002 0xa403880f51a3e)) (q (w 0xb941a1845081ff 0x13c00d80e705ba 0x1ffc40e8d290962 0x3d409a89a7023e) (w 0x105c09e80cb00e2 0x3fe01480ff006e 0xff43ff80fd1285 0x12cc03387d30e3e)))) (q (q (q (w 0x6ac06140fd934e 0x1d9c34780370082 0xaa080c76507fa 0x1ffc4a181bd00da) (w 0xfb42598081010e 0x1f4c38f83fd121e 0x6ac4c5844b16de 0xae02081010596)) (q (w 0x269c25781ab01f9 0x1c4080802b006e 0xae07f80070052 0x4015880700f1) (w 0x1954076871080e3 0x58449180d90626 0x43dd88070ebe 0x1c44058806880f3))) (w 0x1ffc40e82af010e 0x1f0419888cb0972 0x10422587070356 0xd3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(1,127005874454574),(3,16644571322),(4,139102583791803),(5,30226724577599728002547739),(6,14497276099),(7,129205704024239),(8,98967590600851),(9,450413295023964187),(10,1581239),(12,124259176169558),(14,102266795982913),(16,118205889388570),(17,1135043456009134108),(19,8389402701),(20,1892417),(21,864793395318235201),(22,56628540203025),(23,76166569679625006266794010),(24,212942008510136900825406062598),(25,68727195132007),(26,1747451637511462984),(27,14362820694),(28,1053945129088679983),(29,37782879916581337575055394),(30,76166901721018333038501894),(31,122058744127584),(32,14832820338),(33,309517352276634317415055220770),(34,138555109081185),(35,124258908258418),(36,9150621010532305518689),(42,14362787926),(43,138554169360426),(44,3800421137985172791318),(45,1837537375564890209),(46,8486322008206566834190),(47,117270269065098162883625032),(48,138554169589774),(49,105565599039515),(50,1135043457753817147),(51,68725987008571),(52,75263564884431549067960379),(53,136354877833312),(54,2028481147634191950828891317288966),(56,1058451478032080961),(57,76171477094560799264915570),(59,14352026303792392257608),(60,8634112156677228617824),(61,118207097659507),(62,69521425950566297642254451),(65,463903200903553035),(68,450413293010698269),(70,1139547060871463027),(71,102266796474422),(72,116562393784435),(73,30226355597677856404135946),(74,145657968881091015157301323665789889429514),(75,1035946124077326450),(76,69521425955103986492702835),(77,136351656902710),(78,53328260317199),(79,7248633891),(80,53332488175631),(81,68725986779162),(82,76171477274730071583096892),(83,792727004046802990),(84,102266795638798),(89,1035946122064060530),(90,2028471242300489109506482273075206),(91,14352048819589827805207),(92,8633941019883402051631),(93,7084198311377467080751),(94,532521),(95,1135033557652955178),(97,1135009367188963386),(98,1892411),(99,299611716231563055712398753818),(100,712723),(101,7718191139),(102,450567),(103,1053908840372510775),(104,30226355602180907148263442),(105,7248633898),(106,4665513822724267002211463498391611),(107,391845606865551379),(109,15705055338),(110,180243),(112,138554169442401),(113,2028481147634597968354644743766022),(116,1053942373866192922),(121,9297704002037081366551),(122,1053968769124933690),(123,58830448975883),(124,819754100241612915),(129,968391028141899890),(130,116562393710707),(131,1925166),(132,102815948431406),(133,118211795902578),(136,20106906160968599004839484487670841350),(137,8634112154473641828406),(138,134704335839346),(140,102816619585650),(141,14905446625006609326090),(142,102816350888050),(145,1842002486446235662),(146,1134990675491356696),(147,15436898419),(148,16443449459),(150,9335043409226081976434),(157,34760417793613067897724962),(158,14362239077),(161,102816619257970),(162,1017931176080760946),(165,1135009372893577303),(168,623996741539576004203577925746),(169,1053942376081055770),(170,100062068129817),(172,66527366488151),(173,34458297014635613919461382),(175,7158178958401013170222),(184,1139547610090455154),(185,1116978477884399644),(186,30226244908180375295049734),(187,128655813894240),(188,9150422830150079234071),(193,2170465444918468432320408863301642),(194,827489),(195,238),(196,8191327264454120136763),(198,1916963),(199,102816619511922),(201,1139547061005746291),(202,9335169522659562455155),(203,1925295),(205,6912819207),(206,106114416058503),(208,13355540527),(210,1135036313881764015),(213,139104932823154),(214,544992186337779753),(215,224307083747353),(217,1017931725836279922),(219,558512881361805409),(221,8671010148419644088343),(222,606227),(224,282268767068293895154347204623),(225,139103925870706),(226,85771571404816),(227,8389484586),(230,1892398),(231,138550948143162),(232,1925351),(235,56219625949604372533747770),(236,1842004686878818314),(239,30226724577590380475990039),(240,842273197957398643),(243,1139547610090717298),(244,1103481976277581939),(245,102816619380850),(249,842273197487636595),(250,102816485163122),(254,950359589014364275),(255,10994736874783114616842),(256,8486367028263948648490),(260,139104931954781),(262,1116994972639232082),(266,12482969658),(269,4243233054552609906714),(274,32342381497763845858476038),(277,59927343505434),(281,14564114486),(282,12885688380),(286,9334921798840191492241),(288,2028481147634598004405982824906758),(292,138555109081181),(295,116561924391106),(312,869293696008708231),(314,8781519472781755277454),(319,100065222246415),(320,98967590625448),(325,247603725516224686323537100806),(327,842272097908883612),(329,139104597393589),(333,106114953076896),(338,139104932782194),(341,136901479989419),(343,11),(344,534855082268629758326092873778),(356,247613398103517339262421909510),(361,1787947744971800582),(363,3689785712287968149527),(365,14315155341340832407641),(367,1823976541990764550),(370,1841990940500246534),(377,1747451636638908488),(378,1837523629186318408),(383,1751918947952836614),(385,15089796978749791723538),(388,17531121683048928624328710),(393,1425454),(394,1823983689890152463),(399,1751930493898776586),(404,247605841542286926641138581510),(410,106114751537198),(411,15052993577442286829597),(416,297135835857889432578000748568),(417,15052993577442018517068),(424,2535548817784198423395765091368994),(440,999917328266371207),(478,7181320203),(479,1035933479625678890),(521,58827831918639),(525,139104932937909),(531,63228831522838),(544,794701),(546,15503966230),(547,282280555275775397087943393303),(553,53332220239894),(565,76170960360533007784484912),(571,517973337956999210),(608,16643981400),(614,481917599077490714),(618,517946396431958042),(631,15705358563),(666,63229100089386),(679,63227757674522),(684,9150638968851158327395),(687,8486502173637977514081),(711,15772401679),(715,66526963761217),(743,13724918087124272185396),(744,13724936103721805086772),(745,112434676557185976996626482),(751,1139547610359202005),(768,16040943662),(785,14315123789751604543522),(788,1053968764360220768),(801,1179729),(805,15503966267),(810,63229099958298),(818,517972784979566639),(820,963875879883636750),(821,282280555275775397087943393298),(825,1116972981198831736),(829,1058448728514674830),(835,8120967255),(836,47834259341382),(839,58830785011792),(878,106114617417873),(908,7181402194),(913,68726658236513),(918,100065759461426),(925,869290946961055897),(1013,95667176079409),(1020,136354877743200),(1023,483350),(1027,12483035163),(1036,532527),(1038,483342),(1045,8121016408),(1050,8389140539),(1053,1139516821147582617),(1055,80273610948704),(1056,139104597409885),(1058,1139531664957218976),(1074,68726657990698),(1082,16912711777),(1087,66527366266918),(1096,481918149437284378),(1097,1135035757280067610),(1099,12550840474),(1105,463901001343385614),(1106,463924643527843887),(1107,1071985919098314891),(1110,139104059564125),(1118,517946946456313882),(1121,6510166030),(1126,68726658039856),(1134,8634112159971199967296),(1153,30226244881179669325561862),(1156,68727262240860),(1169,385050),(1171,59380540907593),(1172,7248551984),(1173,794716),(1180,48384350666807),(1181,5838921754),(1185,794712),(1189,66527366496326),(1195,5838921742),(1199,999917878962176135),(1210,8389402704),(1215,6510313560),(1221,1024097),(1234,67103352950441142543343768),(1235,53332488675387),(1241,8389484642),(1243,123617277192009961460531234),(1259,68726658236496),(1263,544998784011919398),(1267,8633859946850014077069),(1290,58830449516621),(1291,563016481593188444),(1296,129205166907531),(1307,14563418192),(1310,1777761),(1316,9298276034515498328170),(1332,139104597393585),(1334,6980116528),(1335,102816082509963),(1340,7181402138),(1348,106114483224721),(1360,7158178969948368552070),(1362,12550750355),(1367,8486502191235264069766),(1374,29922832695026112912244742),(1387,385046),(1388,3691372569),(1390,463901001410535438),(1393,48384350765111),(1395,5838921775),(1397,12214534198),(1398,56630687907854),(1422,121510397894802),(1424,139104597393580),(1425,139104597393579),(1438,7181303878),(1439,7181303822),(1442,968374537145409671),(1443,1058470169796796554),(1463,138554169589835),(1512,247606446115881703097323814922),(1524,102816082665619),(1530,8633913996085943459883),(1535,1035926881885814886),(1536,517970585956311087),(1544,138551350796352),(1569,8120967241),(1578,2029367053930761338907),(1580,68726658187306),(1599,792729753094307879),(1607,483375),(1617,76171477090065447249969249),(1618,950361788171845811),(1624,563013182521401386),(1627,1269807),(1639,563008783803351057),(1640,6510272526),(1659,5369282607),(1661,1134986277444886544),(1662,385053),(1665,8389402653),(1676,3154403342),(1679,1425467),(1682,105565599039535),(1684,6510190618),(1688,102266795638811),(1704,7181443086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a3c34480810125 0x1a401b838115da 0x1c43dd83b700f2 0x1d7c3dc87070f6a) (w 0xae01480070056 0xb3c12d81ef18fd 0xc4c148834f005e 0x1d401089230eae)) (q (w 0x262017c81d026a 0x11941a085df072a 0x58401b80d901be 0x24ec23684330186) (w 0xff400984411256 0x1d8437b873f042a 0x240a034c0010bd2 0xfac06580ab072a))) (q (q (w 0xdec20781050132 0x11b42ef846908ca 0x12c41fe81851286 0x1c01781350142) (w 0x1ffc40e801b01b2 0x32c120402f8002 0x153c4a1846f01ce 0x6c01b813d082e)) (q (w 0x1ffc40e8135005e 0xac014800700d2 0x137c104876c8053 0x1d5a017c3fd12ea) (w 0x207441a801b007a 0xf602081ab0ffe 0x269c25781ab0295 0xbc01e803700ce)))) (q (q (q (w 0x7401580070052 0xd0c09d401d8056 0x1c4c62c871e8053 0x1cfa015c17d0302) (w 0x4222402f8c96 0x1040d581ce807b 0x3640c440678ebe 0x49435f40698002)) (q (w 0x1a4038c46d092a 0x1ffc0dd80df01b6 0x19e02081ab00ce 0x33406e844101c5) (w 0x12c3b086f708a6 0x5940b087ff100e 0x12e033803701de 0x5e2033c1770625))) (q (q (w 0x5401e80c50dee 0x400a802f0096 0x1b3409a8020805f 0xd1201ec2fb0d7e) (w 0x2743298275056e 0x163401f831f04aa 0xc4c0be81ef0446 0x323c26a88bd00ea)) (q (w 0xd1c09a881d055e 0xf401fc0010bfe 0x1ffc077803701be 0xbec35a403d805e) (w 0x37417281af0097 0x1a615786f70ec2 0x33403480df0095 0x5da01ec03d0ebe))))) (q (q (q (q (w 0xc4c0ff80650a96 0x88c00a8c8f007e 0x1341698647117a 0x5f407280eb103a) (w 0xbc3ff813509aa 0xd402f402f807a 0xabc0bc80dd05fe 0x1d7c6218441019a)) (q (w 0xbc3b086f70ed6 0xc4a017c015007a 0x2074491827f0dba 0x5439f8d31011e) (w 0xf2405a402f805e 0x25fc1be838315c6 0x34423780531272 0x3bc0b3812f1186))) (q (q (w 0x2fd462c8756806b 0x1f7201ec1130ea2 0x5ec0d887c30086 0xf4148821b18aa) (w 0xb7c32b403d83ee 0x1fc057828d068a 0x104c448822b010a 0x2a423b81470ffe)) (q (w 0x1d3c379808f1a62 0xbc00a81f7068e 0x5401e85ff0cca 0x1f7201ec0db005e) (w 0xca201dc7c30076 0x224201fc26304be 0x2a43ff84cd0382 0x36c00a8d310de6)))) (q (q (q (w 0x143a021c313007a 0xec01f84f709ea 0x1fc0fb823f02fe 0x13340b180eb059a) (w 0xca201dc13502c2 0x8342e884f703ba 0x103c1138345028e 0x11c11f86570d02)) (q (w 0xb3403f831502e2 0x3ac0bf8285050e 0x1334448816301ca 0xec2ff813502c2) (w 0xbc27783470086 0xc4c01e80db03ee 0xaf4298828a8077 0x16ac2d382b10162))) (q (q (w 0x9fa01ec0d9062e 0xec04780a90dba 0x843ee403f802a 0x6b412484dc8087) (w 0xf4311846d00e2 0x169c18f84fb057a 0x1354272822303f6 0x37c07588bd0522)) (q (w 0x2dc179403d82c2 0x20ac241847d0cd6 0x1b3469482fb0fd2 0xac01e80210fa6) (w 0x39449d817701b6 0xdc021816101be 0xec0bb81351276 0x2ffa015c02f007e)))))) (q (q (q (q (q (w 0x1b94178873b05ee 0x1f0c38786c50112 0x174c0888344807b 0x13ec15e86530cfe) (w 0x5f40fd85a7063e 0xa4426a84e50446 0x58407580e5117a 0x37c01e80d5008f)) (q (w 0x24ec0b0803701b2 0xfc01585ff026a 0xbc2778015068e 0x65c01d817701b6) (w 0x59400f887e8057 0x347a01dc0eb036a 0x6040ad402b8056 0xc60368030807b))) (q (q (w 0xbc01580f50ebd 0x88416f811a807f 0x5744518add00a2 0x852025c0e501d6) (w 0x1d7c37b87610026 0x16c0eb40518056 0x20417282fb0ed6 0x1bdc3b0805102c6)) (q (w 0xfc2a5875f0eca 0x1ad407280eb005e 0xac00a873f01be 0x58c02988c28057) (w 0x163c0b2402f8102 0xae000803f0056 0xfe49586870491 0x115a028c07705b5)))) (q (q (q (w 0x35c01e80f100b2 0x6c41c088a50106 0x82426f403d8a96 0x5c465281e680a7) (w 0x16e000846880b3 0x257a02fc00108c9 0x455740658002 0x1c6000855e80d3)) (q (w 0x1f2024c0010091 0x44d240778002 0x1f6000837080f3 0x54203fc0010131) (w 0x84418940018002 0x2160e483128107 0x1faa044c20f0625 0x29bc189408f8476))) (q (q (w 0x26613883128127 0xc4a04ecb470625 0x2d1418940a98cf6 0x2d65f483128157) (w 0xc4a05bc23b13cd 0x3c18940c3834a 0x3165508312801f 0x1dea068c02b000d)) (q (w 0x35601587591802 0x35e27d84f50b4d 0x1dea06ac81901a9 0x20640158759007a) (w 0xb2c06a82a500aa 0x1d6201ec0d1020e 0x1dd206ac02b003a 0x38e01580dd9822))))) (q (q (q (q (w 0xf6015801d007a 0x1e0a073c02b0039 0xac3ba80630146 0xf60e8803c8147) (w 0x11a076c02f03b1 0x1dec3ba877d00c6 0x742ff803d0056 0x28a023c0d50056)) (q (w 0xac06a8047003a 0x1f840db87d6808f 0xcec5e840a38f76 0x3dc4208a7881ab) (w 0x10c420e85bf012a 0x15c42b585ab0b4e 0x2561db85510ade 0x1dec3c180330ef9))) (q (q (w 0x11b41bd805a8067 0x11e0e6804681e3 0xac3ac82910171 0x11e073803d008e) (w 0xf4165841b00b1 0x7342774059808e 0x16601e80d100b2 0x242426e84350b9d)) (q (w 0x13841cf89d68173 0x1a0c05c8351080a 0x17a41a5833b136e 0x1d8437b875f01a2) (w 0x1d9c023802b0eb2 0xac3ac803d017a 0x1d6440c80590eda 0xff402940b98056)))) (q (q (q (w 0x11e02380d100a7 0xac02388190ee9 0xe7c17a404780b2 0x1c8c01380ed097a) (w 0x1bec05c89431256 0x1dd43c1877d0eee 0x39c015803d008e 0xf658e81aa804f)) (q (w 0x9c015801d0e81 0xdec02d8036804f 0x33dc66880d908da 0xde0458ad71286) (w 0x74083802b1a49 0xbbc35b40478056 0x5840b1801b00da 0x1c3bb86fb00c6))) (q (q (w 0x137c50a802f0056 0x1df400188dd09c2 0xff401b802b07fa 0x11c013802b0eea) (w 0x38a001c02b003a 0x1dd4029802b003a 0xc0158007003a 0x1e4ba87568007)) (q (w 0xa00ec071107d 0x42404640278616 0x7a4590402b8006 0x7cc1908aa5006f) (w 0xcda023c0030056 0x1c7c49583e90246 0x155c4a584f90eae 0x310c27284771962))))))) (q (q (q (q (q (q (w 0x16668187dc80a7 0x3dc184405380a6 0x1d40b18165015a 0x9412d8221014e) (w 0x277c4a58a6d034e 0x16401384e50a5a 0xc94001402580a6 0x166151800280a7)) (q (w 0xa031c20b0005 0xc84001406d8106 0x20e193800280e3 0xa046c3230005) (w 0x42400140ad8232 0x22604480028173 0xa068c11d0005 0x288400140e39076))) (q (q (w 0x3b6096800281cf 0xa07acaa50005 0x9c18440938126 0x27604e800281ef) (w 0xa054c0a90005 0x63c00140fd912e 0x2d605a800281ff 0xa080c1430005)) (q (w 0x7840014105851e 0xe601c80028213 0xa086c1eb0005 0x6cc001410f83e6) (w 0x45e0fa80028223 0xa061c0c30005 0x240014119828a 0x3e00780028013)))) (q (q (q (w 0xa062c0c50005 0x8f4001411b82be 0x47601382248007 0x352025c0270095) (w 0x9c04a40d5804e 0x15c41108928804f 0x2c408985aa812b 0x3da057c0e5015e)) (q (w 0x13407b4095812a 0x1f8443287e88163 0x47e03382348227 0x19ca091c5590fb5) (w 0x1640ca401d803a 0x27404680b9018a 0xda02cc093024e 0x23405c8059000a))) (q (q (w 0x14c0498127013a 0x33ec50b86a880b3 0x24c66787dc8127 0x32c43ab409388d6) (w 0x5ac65141258e9e 0x4b605f80da8257 0x7bc05fc0bf1491 0x14c09380590186)) (q (w 0x4c22080c680b3 0x1ddc37d877b1056 0x62061cc430e82 0x250c236847500ca) (w 0x46c0468b23022a 0x6602c806d09de 0x4c495818302c1 0x1c6c3aa84c1005e))))) (q (q (q (q (w 0x17fc05180190f9e 0xaf455e401980da 0xec15781bd017a 0x1ee43df8749023e) (w 0x1ac032c0670eea 0xedc06985570ae2 0x7bc03680190f76 0x4ac43a401980a6)) (q (w 0x26608b809906a6 0x33c1de83c50591 0x39402d838b049e 0x5ec236847d01b2) (w 0x5c167859705a2 0x1a063cc43030a 0xedc3f0400787fa 0xa1400380c70226))) (q (q (w 0x42c04c80dd011a 0x4440628001081e 0x7bc02c803f00aa 0x14c00c806d09de) (w 0x7bc03680568003 0x600c800100a6 0x1b40f7802b0259 0x17bc45684de8033)) (q (w 0xd3c2b585930b2a 0xac29a87da8057 0x17fc05180d30402 0x7bc0368019017e) (w 0x1804453809c8033 0x96c19a809280b3 0x94011812b06a6 0x6406d8047008a)))) (q (q (q (w 0x96000812700b2 0x43c07a803700e1 0x409380590032 0x884111834c8033) (w 0x3ac02680af01ee 0x2fc019816102c6 0x1640128019000e 0x660008121024e)) (q (w 0xc7c49582db0be1 0x4fc0b6804f04fe 0x7bc044829b0aaa 0x4840b18161013e) (w 0x250c236805e804b 0x3640128071022a 0x70c000812102c2 0x614277811101b6))) (q (q (w 0x15ac30985bf020e 0x6400480410c2a 0x249c0ef892a804b 0x943ed875502c2) (w 0x18540c2856b013e 0x48406d80090082 0x9608380190002 0x11f418f83b505e5)) (q (w 0x27c2aa8597009e 0x2c2015cc430056 0xd3c072802b04d6 0x34a4223401b8036) (w 0x2bac074815908fa 0x5840b1801b0e9e 0x28c0618c43030a 0xbc0c1401b8bfe)))))) (q (q (q (q (q (w 0x1d5426081611256 0x28c0c2801b0e36 0x41c00c80250bfe 0x224a00cc0010242) (w 0x6e0b0802101e6 0x15400d80210fd1 0x41c00c8007007e 0x47200cc0010242)) (q (w 0xabc035826b00ca 0xec3ba81bd069e 0x1d243dd8067076e 0x2a200dc7b90f7e) (w 0x58c2878075034e 0x48400d805909c6 0x400c87f90f72 0x24ac0c6800a8003))) (q (q (w 0x2e0c283fd1286 0xe5403f4019820e 0x11b41a085df00be 0x17a405089430962) (w 0x58406c81630896 0x55200dc1851a52 0x640b0801b01be 0x105c06580128033)) (q (w 0x15409e894302a6 0xf2009c1070032 0x5c40f380d1054a 0x408384ef0026) (w 0x17c2ef80908027 0x6e0de811c8033 0x24ac0de82ff05b5 0x2dbc4a182af019a)))) (q (q (q (w 0x262c0c2871f0fc6 0x1e0098107000e 0x1c6409084af01d9 0x4e0f3840f095a) (w 0x1f0402b80d50695 0x6f408e86290026 0x2f41db82af019a 0x13bc3dd80670eea)) (q (w 0x1ed43a48001020e 0x139400d4001800e 0xabc3ee87e316de 0xbc0de8094800f) (w 0x12400b83b70a6a 0xff423a80508027 0x4c4a183b71256 0x6a009c1851886))) (q (q (w 0x4c09183b7005e 0x28c009c049002e 0x4c07040178bfe 0x4e0838001002e) (w 0x6f4157819b0239 0x1ee43dd8629076e 0x4e0838013002f 0x2ac04b81010039)) (q (w 0x13bc00980ad0232 0xaaa009c001020e 0x484041401b8172 0x7606c82d902c2) (w 0x29c00c812914d1 0x1dc042807b00a6 0x66083801b003a 0xb8c00c80b50021))))) (q (q (q (q (w 0x324181401185da 0x11041c084270052 0x1c4c3eb87ad07fa 0xa140134019830a) (w 0x6c0c284e500e2 0x195200ec1070032 0x6400e87ab0016 0x1a008c1070022)) (q (w 0xff44d98b3d070a 0x10a003c0e109ca 0xbfa003c0070016 0xb6c0de818d003e) (w 0x2cf4157892b167e 0x6141fe8943076e 0x41c00880070032 0x41c00b80010026))) (q (q (w 0x1c00d80fe800f 0x1d42000c0010026 0x7340004007824a 0x46045805c8003) (w 0x7f4060800500d1 0x16046800901f2 0x7bc008816d0535 0x4467e80228023)) (q (w 0xa02008c0050002 0x46008806305f2 0x228c3eb81c70fb9 0x1400880070116) (w 0x16084800103de 0x1d5c3ee802d0d51 0x64c1188194800f 0x141df80008023)))) (q (q (q (w 0x12c0b1400583de 0x14029401382ca 0x5e0458000800b 0x12009cd190025) (w 0xb14149400581fa 0x200cc19f0072 0x1600281211246 0x1afa001c16f0005)) (q (w 0x17c236849505ae 0x4414281fd01ae 0x48400c8053011a 0x3bc68c816300aa) (w 0x40b280d901be 0x68402d4011802e 0x1d040048001002f 0x40b2881901b2))) (q (q (w 0x22c00887510466 0x4600281d10002 0x1200ccad70001 0x125400b400583a2) (w 0x5e000877d0d6e 0xbec00dc00b0d7d 0x1540b18819002e 0x59406c80df12ae)) (q (w 0x40458001000a 0x55c05b8052802f 0x5240b98169003b 0x2ec0528a17095e) (w 0x4843c0877d0d6e 0xfb425c8174803f 0xedc3da8a1703f2 0x2c06d87bf00ae)))))))) (q (q (q (q (q (w 0x59407580e51a32 0x18400f800102c6 0x58c0b280df1032 0x4400b808b0002) (w 0x1d22002c0050002 0x1400bc7571316 0x36407840058022 0xff456b894319ee)) (q (w 0x5440c80118eea 0x1dd200fc0050002 0x2064010c08b0cd2 0x7c0028001002a) (w 0x7e40c8000800b 0x140b181210219 0x62011c0010116 0x1adc3a0801981be))) (q (q (w 0x1cb2011c023003e 0xa1408a8079147a 0x1854309855b00e2 0x61c00480150082) (w 0xa92012c023000a 0x6c4914027800a 0x4013809b15b2 0x940118009002a)) (q (w 0x1b344c586be8037 0x5400b801b0032 0x200cc0230036 0x200dc05515ce) (w 0x7c00080210022 0x6442280e28023 0x71426f401f8022 0x5ac2ce808f04d2)))) (q (q (q (w 0x10430a856b003e 0x6400180010c86 0xe0088009000a 0x2600c819d0021) (w 0x7e00c82fb0021 0xbdc54482f10209 0x8600c801102de 0x9ec031857f0471)) (q (w 0x40c127806f0012 0x39c03980fb00fa 0x6400280b30042 0x4400181d1003e) (w 0x5400180170036 0x25d43dc40098022 0x22c2a580070026 0x74400480170c86))) (q (q (w 0x4400a80030002 0x5bc00e8000800f 0x10465b80110032 0x152002c0050002) (w 0x1c00f8005007e 0x8400880150006 0x7bc0908052800b 0x400280571246)) (q (w 0x23a002c003000e 0x190c03088cd12ea 0x4400380db0006 0x600280010116) (w 0x1e3400040038dfe 0x1e1c51b800c800b 0xc00083fd006a 0x20643b84007800a))))) (q (q (w 0x1e2c0038745002a 0x734003c0010116 0x46a8878a8013 0xb6c18f8030801b) (w 0x11040058161037a 0xedc347894309be 0xff40068081010e 0x1e5c00487930f16)) (w 0x140018007001e 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h45 h55 h56 h59 h61 h64 h79 h92 h94 h95 h109 h112 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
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
  have u154 := (R Z3563 u206 206)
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
  have good : Claims4 f s2575694 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1048,(R u56 (R u39 Z2021 39) 56),Z3195⟩,⟨(R u39 (R u15 Z315 15) 39),(R Z1231 u120 120),Z2239,Z3848⟩,⟨Z558,(R u92 Z1442 92),(R u98 (R u82 Z2586 82) 98),Z3992⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1763 39),Z2799,Z4077⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1077 18),Z2093,Z3321⟩,⟨Z401,Z1265,(R u45 Z2283 45),Z3912⟩,⟨Z618,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2642 u123 123),Z4016⟩,⟨(R u82 Z912 82),(R u34 Z1814 34),Z2912,Z4101⟩⟩,⟨⟨Z177,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2154 98),Z3505⟩,⟨(R u65 Z446 65),(R u92 (R u82 Z1316 82) 92),Z2343,Z3932⟩,⟨(R (R Z667 u79 79) u109 109),Z1519,Z2683,Z4035⟩,⟨Z950,(R (R Z1900 u103 103) u109 109),Z2966,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1187,(R Z2217 u123 123),Z3639⟩,⟨(R u15 Z519 15),(R u92 Z1423 92),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z3952 u112 112)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R u65 Z1694 65) 98),(R Z2747 u125 125),Z4057⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1950 98),Z3004,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1057,(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u39 Z319 39),Z1239,Z2243,Z3868⟩,⟨(R Z563 u79 79),(R u92 Z1446 92),Z2598,(R Z4000 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,(R u127 Z2843 127),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1089 18),(R Z2112 u109 109),Z3328⟩,⟨Z405,Z1273,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3917⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1499 u95 95) u125 125),(R Z2646 u123 123),Z4020⟩,⟨Z922,(R u98 Z1829 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4117⟩⟩,⟨⟨Z194,Z1159,(R u98 Z2163 98),Z3524⟩,⟨(R u65 Z452 65),(R u92 (R u82 Z1329 82) 92),Z2349,Z3937⟩,⟨Z681,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2699 u120 120),(R Z4041 u112 112)⟩,⟨Z960,(R u34 Z1910 34),Z2977,Z4144⟩⟩,⟨⟨Z275,(R u56 Z1192 56),(R Z2221 u123 123),Z3651⟩,⟨Z528,(R u92 Z1427 92),Z2512,Z3958⟩,⟨Z814,(R u98 Z1731 98),(R Z2752 u125 125),Z4062⟩,⟨(R u82 Z1009 82),(R u39 Z1971 39),Z3071,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1064,(R u45 Z2065 45),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R (R Z348 u79 79) u103 103),Z1248,Z2257,Z3900⟩,⟨Z595,Z1455,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1794 u103 103),(R u56 Z2871 56),Z4091⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1109 82),(R u34 Z2125 34),Z3488⟩,⟨(R u1 Z421 1),Z1282,(R u45 Z2330 45),Z3922⟩,⟨(R u15 Z632 15),Z1504,(R u56 Z2654 56),Z4026⟩,⟨Z935,Z1852,Z2948,Z4122⟩⟩,⟨⟨(R u1 Z211 1),(R Z1176 u95 95),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3561⟩,⟨Z497,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R Z2377 u109 109) u112 112),Z3942⟩,⟨Z706,(R u92 Z1649 92),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4045⟩,⟨Z964,(R u98 Z1932 98),Z2990,Z4150⟩⟩,⟨⟨Z293,Z1210,Z2226,Z3756⟩,⟨Z532,(R u92 Z1432 92),Z2538,Z3982⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1737 98),(R u56 Z2757 56),Z4066⟩,⟨Z1027,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1072,(R u45 Z2077 45),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R (R Z378 u16 16) u136 136),Z1259,Z2269,Z3905⟩,⟨(R u92 Z607 92),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2632,Z4012⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4097⟩⟩,⟨⟨Z139,(R Z1126 u94 94),(R u98 Z2145 98),Z3495⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),(R u45 Z2335 45),Z3926⟩,⟨(R u45 Z638 45),Z1512,(R u56 Z2665 56),Z4031⟩,⟨Z940,(R u45 (R u39 Z1867 39) 45),(R (R Z2961 u123 123) u125 125),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1181 u95 95),Z2197,Z3613⟩,⟨Z512,(R u92 Z1370 92),Z2446,Z3946⟩,⟨(R Z722 u94 94),(R u34 (R u1 Z1668 1) 34),Z2727,Z4050⟩,⟨Z970,(R u98 Z1942 98),Z2995,Z4155⟩⟩,⟨⟨(R u15 Z308 15),Z1216,Z2231,Z3799⟩,⟨Z546,(R u92 Z1438 92),(R u34 (R u18 Z2560 18) 34),Z3986⟩,⟨Z830,(R u98 (R Z1745 u66 66) 98),Z2778,Z4072⟩,⟨Z1039,(R u39 Z2016 39),(R u92 Z3113 92),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1051,(R u56 Z2025 56),Z3197⟩,⟨(R u39 Z316 39),(R Z1234 u120 120),Z2240,Z3849⟩,⟨(R Z559 u79 79),(R u92 Z1443 92),(R u98 (R u82 Z2587 82) 98),Z3995⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1764 39),(R Z2800 u120 120),Z4078⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1081 18),Z2094,Z3323⟩,⟨Z402,Z1267,(R u45 Z2285 45),Z3913⟩,⟨(R u15 Z619 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2643,Z4017⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2932,Z4102⟩⟩,⟨⟨Z184,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2157 98),Z3506⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),Z2344,Z3933⟩,⟨(R (R Z668 u79 79) u109 109),Z1525,Z2693,Z4036⟩,⟨Z951,(R (R Z1904 u103 103) u109 109),Z2968,Z4141⟩⟩,⟨⟨(R u65 Z237 65),(R u56 Z1189 56),Z2218,Z3641⟩,⟨Z522,(R u92 Z1424 92),Z2488,Z3953⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R u65 Z1695 65) 98),(R Z2748 u125 125),Z4058⟩,⟨(R u82 Z1000 82),Z1955,Z3013,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1058,(R (R (R Z2061 u103 103) u112 112) u120 120),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1241,Z2247,Z3895⟩,⟨Z565,Z1447,Z2604,Z4003⟩,⟨(R u18 Z887 18),Z1781,(R u127 Z2847 127),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1094 18),(R Z2115 u109 109),Z3359⟩,⟨Z406,Z1274,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3918⟩,⟨(R u45 Z628 45),Z1501,Z2647,Z4021⟩,⟨Z924,(R u98 Z1836 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4118⟩⟩,⟨⟨(R u1 Z205 1),Z1161,Z2170,Z3525⟩,⟨Z455,Z1341,Z2374,Z3938⟩,⟨Z699,(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),Z2700,Z4042⟩,⟨Z961,(R u34 Z1916 34),Z2978,Z4147⟩⟩,⟨⟨Z281,(R u56 Z1197 56),(R Z2222 u123 123),Z3697⟩,⟨(R u15 Z529 15),(R u92 Z1428 92),Z2513,Z3959⟩,⟨Z815,(R u98 Z1732 98),Z2753,Z4063⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3085,(R u92 (R u82 Z1010 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1065,Z2067,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),Z1251,Z2258,Z3901⟩,⟨(R u92 Z597 92),Z1464,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4007⟩,⟨(R u82 Z901 82),(R Z1795 u103 103),(R u56 Z2872 56),Z4092⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1114 82),(R u34 Z2128 34),Z3489⟩,⟨(R u1 Z423 1),Z1285,(R u45 Z2331 45),Z3923⟩,⟨(R u45 (R u15 Z633 15) 45),Z1507,Z2655,Z4027⟩,⟨Z936,(R u45 (R u39 Z1854 39) 45),Z2958,Z4123⟩⟩,⟨⟨(R u1 Z212 1),(R Z1177 u95 95),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3598⟩,⟨Z498,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R Z2378 u109 109) u112 112),Z3943⟩,⟨(R Z718 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4047⟩,⟨Z965,(R u98 Z1936 98),Z2991,Z4151⟩⟩,⟨⟨(R Z298 u66 66),Z1211,Z2228,Z3765⟩,⟨Z536,(R u92 Z1433 92),Z2539,Z3983⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1739 98),Z2762,Z4068⟩,⟨Z1032,Z2011,(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1074,Z2080,Z3317⟩,⟨Z381,Z1260,(R Z2270 u112 112),Z3907⟩,⟨(R u92 Z608 92),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2633,Z4013⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4098⟩⟩,⟨⟨(R Z165 u2 2),Z1129,(R u98 Z2148 98),Z3496⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),(R u45 Z2339 45),Z3927⟩,⟨Z650,Z1513,Z2671,Z4032⟩,⟨Z941,(R u39 Z1868 39),(R Z2962 u123 123),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1182,Z2207,Z3632⟩,⟨(R u15 Z513 15),Z1381,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3947⟩,⟨(R Z723 u94 94),(R u34 (R u1 Z1669 1) 34),Z2730,Z4052⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z2997,Z4156⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1222,Z2233,Z3813⟩,⟨Z547,(R u92 Z1439 92),(R u34 (R u18 Z2561 18) 34),Z3987⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z2787,Z4073⟩,⟨Z1043,(R u56 (R u39 Z2017 39) 56),(R u92 Z3117 92),Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1052,(R u56 Z2028 56),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z317 15),Z1235,Z2241,Z3854⟩,⟨(R Z560 u79 79),(R u92 Z1444 92),Z2594,Z3996⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1765 39),(R Z2802 u120 120),Z4081⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1083 18),Z2106,Z3325⟩,⟨Z403,Z1268,(R u45 Z2294 45),Z3915⟩,⟨(R u15 Z620 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2644 u123 123),Z4018⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4115 u112 112)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3517⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2345,Z3934⟩,⟨(R (R Z670 u79 79) u109 109),Z1526,(R Z2695 u120 120),Z4037⟩,⟨Z952,Z1905,Z2969,Z4142⟩⟩,⟨⟨(R u65 Z238 65),Z1190,(R Z2219 u123 123),Z3642⟩,⟨(R u15 Z524 15),(R u92 Z1425 92),Z2499,Z3955⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R Z1729 u2 2) 34),(R Z2750 u125 125),Z4059⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u39 Z1959 39),Z3015,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1059,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3220⟩,⟨Z329,Z1242,Z2252,Z3896⟩,⟨Z593,Z1452,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4004⟩,⟨(R u18 Z890 18),Z1792,(R u127 Z2850 127),Z4089⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1103 82),(R u34 Z2119 34),Z3422⟩,⟨(R u1 Z417 1),Z1277,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3920⟩,⟨(R u15 Z630 15),Z1502,(R u56 Z2652 56),Z4023⟩,⟨Z926,(R u98 Z1839 98),Z2946,Z4119⟩⟩,⟨⟨(R u1 Z206 1),Z1167,Z2174,Z3559⟩,⟨Z469,Z1355,Z2375,Z3939⟩,⟨Z701,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2706,Z4043⟩,⟨Z962,(R u34 Z1917 34),Z2981,Z4148⟩⟩,⟨⟨Z287,(R u56 Z1200 56),Z2223,Z3706⟩,⟨(R u15 Z530 15),(R u92 Z1429 92),Z2525,Z3960⟩,⟨Z817,(R u98 Z1735 98),(R u56 Z2755 56),Z4064⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u92 (R u82 Z1011 82) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1069,(R u45 Z2070 45),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R (R Z351 u79 79) u103 103),Z1254,Z2259,Z3902⟩,⟨(R u92 Z603 92),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2623,Z4008⟩,⟨(R u82 Z902 82),Z1799,(R u56 Z2875 56),Z4093⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),(R u34 Z2131 34),Z3491⟩,⟨(R u1 Z424 1),Z1286,(R u45 Z2332 45),Z3924⟩,⟨(R u45 (R u15 Z634 15) 45),Z1509,Z2656,Z4028⟩,⟨Z937,(R u39 Z1855 39),(R (R Z2959 u123 123) u125 125),(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1179 u95 95),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3602⟩,⟨(R Z509 u66 66),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2379 u109 109) u112 112),Z3944⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4048⟩,⟨Z966,(R u98 Z1937 98),Z2992,Z4152⟩⟩,⟨⟨Z300,Z1213,Z2229,Z3773⟩,⟨Z541,(R u92 Z1436 92),(R u34 (R u18 Z2551 18) 34),Z3984⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1740 98),(R u56 Z2767 56),(R Z4070 u112 112)⟩,⟨Z1037,(R u39 Z2013 39),Z3111,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1075,(R u45 Z2083 45),Z3318⟩,⟨Z395,Z1262,(R Z2275 u112 112),(R Z3909 u112 112)⟩,⟨(R u92 Z610 92),Z1490,Z2636,Z4014⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4099⟩⟩,⟨⟨Z172,Z1135,(R u98 Z2151 98),Z3498⟩,⟨(R u65 Z441 65),(R u18 Z1306 18),Z2341,Z3929⟩,⟨Z652,Z1515,Z2681,Z4033⟩,⟨Z948,(R u45 Z1872 45),(R (R Z2964 u123 123) u125 125),(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1184,Z2209,Z3633⟩,⟨(R u15 Z517 15),(R (R Z1393 u95 95) u123 123),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3948⟩,⟨(R u15 Z735 15),(R u98 (R u65 Z1689 65) 98),Z2733,Z4054⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z2998,Z4157⟩⟩,⟨⟨(R u39 Z310 39),Z1225,Z2235,Z3823⟩,⟨Z548,(R u92 Z1440 92),(R u98 (R u82 Z2577 82) 98),Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1751 39),Z2788,Z4074⟩,⟨Z1044,(R u56 (R u39 Z2019 39) 56),(R (R Z3118 u123 123) u128 128),Z1044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1053,(R u56 Z2031 56),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u39 (R u15 Z318 15) 39),Z1236,Z2242,Z3866⟩,⟨(R Z561 u79 79),(R u92 Z1445 92),Z2597,(R Z3999 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1770,(R Z2805 u120 120),Z4082⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1087 18),(R Z2111 u109 109),Z3327⟩,⟨Z404,Z1271,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3916⟩,⟨(R u15 Z621 15),(R (R Z1498 u94 94) u125 125),(R Z2645 u123 123),Z4019⟩,⟨Z917,(R u98 Z1828 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4116⟩⟩,⟨⟨(R Z191 u66 66),Z1158,(R u98 Z2161 98),Z3521⟩,⟨(R u65 Z450 65),(R u92 (R u82 Z1328 82) 92),Z2348,Z3935⟩,⟨Z671,Z1606,(R Z2696 u120 120),Z4039⟩,⟨Z953,(R u34 Z1906 34),Z2972,Z4143⟩⟩,⟨⟨(R u65 Z239 65),(R u56 Z1191 56),(R Z2220 u123 123),Z3644⟩,⟨(R u15 Z525 15),(R u92 Z1426 92),Z2511,Z3956⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1730 98),(R Z2751 u125 125),Z4060⟩,⟨(R u82 Z1008 82),(R u39 Z1962 39),Z3017,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1063,Z2064,(R (R Z3224 u125 125) u128 128)⟩,⟨Z332,Z1247,Z2253,Z3899⟩,⟨(R u92 Z594 92),Z1453,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4005⟩,⟨(R u18 Z894 18),(R Z1793 u103 103),(R (R Z2855 u103 103) u120 120),Z4090⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1108 82),(R u34 Z2122 34),Z3424⟩,⟨(R u1 Z420 1),Z1280,Z2329,Z3921⟩,⟨(R u45 (R u15 Z631 15) 45),Z1503,(R u56 Z2653 56),(R Z4025 u112 112)⟩,⟨Z934,Z1850,Z2947,Z4121⟩⟩,⟨⟨(R u1 Z207 1),Z1171,Z2179,Z3560⟩,⟨Z486,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R Z2376 u109 109) u112 112),Z3941⟩,⟨Z702,(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),Z2710,Z4044⟩,⟨Z963,(R u34 Z1922 34),Z2989,Z4149⟩⟩,⟨⟨Z288,(R u56 Z1202 56),Z2224,Z3726⟩,⟨(R u15 Z531 15),(R u92 Z1430 92),Z2537,Z3981⟩,⟨Z820,(R u98 Z1736 98),(R u56 Z2756 56),Z4065⟩,⟨Z1023,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),Z1023⟩⟩⟩,⟨⟨⟨Z88,Z1070,(R u45 Z2076 45),(R u127 Z3260 127)⟩,⟨Z363,Z1256,Z2265,Z3903⟩,⟨(R u92 Z605 92),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2624,Z4011⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R u56 Z2878 56),Z4094⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),(R u34 Z2134 34),Z3493⟩,⟨(R u1 Z426 1),Z1288,(R u45 Z2333 45),Z3925⟩,⟨(R u45 Z637 45),Z1510,(R u56 Z2664 56),Z4029⟩,⟨Z938,(R u45 (R u39 Z1866 39) 45),(R (R Z2960 u123 123) u125 125),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1180 u95 95),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3603⟩,⟨(R Z510 u66 66),(R u92 Z1369 92),(R (R (R (R Z2430 u79 79) u103 103) u109 109) u112 112),Z3945⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4049⟩,⟨Z967,(R u98 Z1938 98),Z2994,Z4153⟩⟩,⟨⟨(R u15 Z302 15),Z1214,Z2230,Z3774⟩,⟨Z542,(R u92 Z1437 92),(R u34 (R u18 Z2557 18) 34),Z3985⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1742 98),(R u56 Z2768 56),Z4071⟩,⟨Z1038,(R u56 (R u39 Z2014 39) 56),(R u92 Z3112 92),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1076,Z2088,Z3319⟩,⟨Z400,Z1264,(R u45 Z2281 45),Z3911⟩,⟨Z613,(R (R Z1494 u94 94) u95 95),(R Z2641 u123 123),Z4015⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4100⟩⟩,⟨⟨Z175,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2152 98),Z3500⟩,⟨(R u65 Z443 65),(R (R Z1311 u28 28) u154 154),Z2342,(R Z3931 u112 112)⟩,⟨(R (R Z666 u79 79) u109 109),Z1516,Z2682,Z4034⟩,⟨Z949,Z1888,Z2965,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R u56 Z1186 56),Z2214,Z3635⟩,⟨(R u15 Z518 15),(R u92 Z1421 92),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3950⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u98 (R u65 Z1692 65) 98),Z2739,(R Z4056 u112 112)⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z3003,Z4159⟩⟩,⟨⟨(R u15 Z314 15),(R Z1230 u120 120),Z2236,Z3842⟩,⟨Z554,(R u92 Z1441 92),(R u98 (R u82 Z2583 82) 98),Z3990⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1752 39),Z2789,Z4076⟩,⟨Z1046,(R u39 Z2020 39),Z3177,Z1046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
