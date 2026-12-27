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
private def s2575824 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087719478) (lf 155655) (lf 155655)) (lf 56628003266567) (lf 12953452704) (lf 1071986469458690218)) (node (node (lf 9887652997286160605194) (lf 136354877866086) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 4094042157) (lf 6241787981) (lf 136905641320661)) (node (lf 14161436819) (lf 92487031301390908245950482) (lf 48384350765126) (lf 3309863)) (node (lf 3959644179) (lf 66524279021593) (lf 8634112179769926238370) (lf 15369175064))) (node (node (node (lf 2617368583) (lf 128655343566906) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 1679561) (lf 130307900154029)) (node (lf 139279) (lf 26391433527310) (lf 5436432399) (lf 66528238960728)) (node (lf 1677910023) (lf 4094074931) (lf 14564270233) (lf 3293509)) (node (lf 8117288054694580748428) (lf 136902151184553) (lf 56631493189671) (lf 15369207836))) (node (node (node (lf 1122313) (lf 1876035) (lf 1122313) (lf 1122313)) (lf 15637881001) (lf 126457193447558) (lf 7248412720)) (node (lf 216182128902242312) (lf 35737416622125) (lf 114912656949392) (lf 68727262249052)) (node (lf 100065759912070) (lf 31339772796951) (lf 8389369885) (lf 3252619)) (node (lf 12953329821) (lf 102816283967642) (lf 1071983720075411622) (lf 1597603))) (node (node (node (lf 2885902347) (lf 15704342614) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 14564270217) (lf 134156727894194)) (node (lf 3422724115) (lf 106114751766673) (lf 7852499029) (lf 3260675)) (node (lf 6789122479188201341064) (lf 1515577) (lf 14967054497) (lf 126453501706256)) (node (lf 827445) (lf 68723839311917) (lf 1117020815994978472) (lf 100067235512366)))) (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 88859811120682653817520134) (lf 614467) (lf 1941613)) (node (node (lf 95118293049483) (lf 138554169589866) (lf 95118293049483) (lf 95118293049483)) (lf 11879686315) (lf 3984911095072614334476) (lf 134706483601589)) (node (lf 86321931657363) (lf 133602945179827) (lf 1777753) (lf 3244331)) (node (lf 102265051635858) (lf 101717107974297) (lf 827491) (lf 136349643374616))) (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 1876173) (lf 1067481769849749676)) (node (lf 3154239495) (lf 131403519221931) (lf 5369315342) (lf 136905641238745)) (node (lf 47832447000599) (lf 7852204085) (lf 6241804363) (lf 3178845)) (node (lf 990879889489035404) (lf 9150449853405433594024) (lf 56631426072614) (lf 136349911810076))) (node (node (node (lf 110511187370119) (lf 15436636262) (lf 110511187370119) (lf 110511187370119)) (lf 58827026571307) (lf 7047028807) (lf 64329148555315)) (node (lf 114910844559503) (lf 35737416622097) (lf 7718232147) (lf 139104664527069)) (node (lf 48929945346057) (lf 30790016974870) (lf 16980353237) (lf 85771570872336)) (node (lf 12953329809) (lf 102816283967642) (lf 7047274537) (lf 1335397))) (node (node (node (lf 10403029131) (lf 15435874405) (lf 10403029131) (lf 10403029131)) (lf 129205167055019) (lf 630859) (lf 2007157)) (node (lf 3422773267) (lf 864788446912544912) (lf 16443416787) (lf 3350935)) (node (lf 7969822190145161560200) (lf 35737953558569) (lf 14564335777) (lf 138548129792016)) (node (lf 1482915) (lf 95507501207548606221221916) (lf 58830516477995) (lf 13087653934)))) (node (node (node (node (lf 1597579) (lf 138550679928886) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 1663171) (lf 68726792478797)) (node (lf 112711552966797) (lf 15906250925) (lf 13758980237) (lf 139104664330421)) (node (lf 99516339658901) (lf 133603213631667) (lf 48934106505241) (lf 3277107)) (node (lf 51131384569883) (lf 136902151184567) (lf 1876195) (lf 95667980976156))) (node (node (node (lf 13355786375) (lf 15369502784) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 5839069255) (lf 16040911023)) (node (lf 96216999387271) (lf 131403384971431) (lf 663629) (lf 136905574121688)) (node (lf 3691175943) (lf 12416622771) (lf 6174687306) (lf 3309923)) (node (lf 213006) (lf 33539064487979) (lf 128108608413863) (lf 12214255651))) (node (node (node (lf 110512261243017) (lf 16241942642) (lf 110512261243017) (lf 110512261243017)) (lf 58827026554891) (lf 14027399367) (lf 63779392733234)) (node (lf 6493974569610265067656) (lf 35737416572945) (lf 102158438002440724053245970) (lf 16980476124)) (node (lf 84122774184073) (lf 101717107957911) (lf 16980353181) (lf 100065222246416)) (node (lf 417827) (lf 35738222026781) (lf 108807751456828358694338600) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 16241279077) (lf 11476787339) (lf 11476787339)) (lf 8633859947400709554314) (lf 7181262859) (lf 68727329415253)) (node (lf 10403094675) (lf 32439284441139) (lf 14564368533) (lf 3178789)) (node (lf 3959660571) (lf 66524279136297) (lf 122060287901856) (lf 95667712540696)) (node (lf 1482925) (lf 35738154893360) (lf 58830449360938) (lf 126455514972206)))) (node (node (node (node (lf 1105927) (lf 12482953274) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 11953940565911115726914) (lf 68726792233005)) (node (lf 1171471) (lf 26941189349391) (lf 15906611405) (lf 9298276040562678857908)) (node (lf 954862087519248530) (lf 8929043885775664726162) (lf 16711885013) (lf 3277117)) (node (lf 121506572230805) (lf 106115288703129) (lf 1892455) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 6912794631) (lf 7315529777)) (node (lf 95667109314694) (lf 1071953480082866318) (lf 5436448785) (lf 2072701)) (node (lf 100615582834835) (lf 16443187381) (lf 1810525) (lf 3285391)) (node (lf 106113677893785) (lf 32989308665882) (lf 1071984270166999206) (lf 12885426211))) (node (node (node (lf 1006739467) (lf 16913031292) (lf 1006739467) (lf 1006739467)) (lf 90068884532266470469812234) (lf 14564335817) (lf 134706483716275)) (node (lf 7674638256168252850312) (lf 97318524526737) (lf 6241820755) (lf 3162371)) (node (lf 101715094446217) (lf 101167352135830) (lf 14967087321) (lf 13087408144)) (node (lf 1466531) (lf 68723570860061) (lf 136904835670185) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 16912449637) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 128656485138570) (lf 112434528969722038816768052)) (node (lf 12013723795) (lf 63225878470707) (lf 9003002018649834406036) (lf 3309861)) (node (lf 221203) (lf 66524279119897) (lf 106993846205060452603936802) (lf 10201096216)) (node (lf 1368103) (lf 106115288670369) (lf 130307900334251) (lf 138550143057966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214517814) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540137479) (lf 106115221553312) (lf 1071986469458493610)) (node (node (lf 9887797121270329483274) (lf 138553901154406) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315267629) (lf 7315529805) (lf 136905641320629)) (node (lf 7748434236364146507923) (lf 92487031319405306755432466) (lf 48384350765078) (lf 3326247)) (node (lf 102814874558611) (lf 94298575369917379513745432) (lf 8929260084949279064226) (lf 126454038577176))) (node (node (node (lf 4764852231) (lf 133053390143546) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 1745097) (lf 139104127393965)) (node (lf 3154255887) (lf 26391433494542) (lf 5436399631) (lf 66528238960696)) (node (lf 3691192343) (lf 3557187605) (lf 16711884953) (lf 3342661)) (node (lf 990879889489084564) (lf 136902151184537) (lf 57181517660230) (lf 126454307012636))) (node (node (node (lf 84122371432583) (lf 1597541) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 1646665) (lf 6979977264)) (node (lf 360314359609671688) (lf 26941189365777) (lf 1728595) (lf 68727262249020)) (node (lf 100065692762246) (lf 31339772698647) (lf 68725718556701) (lf 3187075)) (node (lf 106113677861009) (lf 12550815914) (lf 1908841) (lf 704547))) (node (node (node (lf 5033385995) (lf 16241279062) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 15638012041) (lf 134156727763122)) (node (lf 1812127763) (lf 106114751733905) (lf 7852433429) (lf 3285391)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 14966988961) (lf 128652524994576)) (node (lf 10773348927599370633250) (lf 68723839311901) (lf 1925227) (lf 102266258800686)))) (node (node (node (node (lf 1597575) (lf 128655075131446) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 680003) (lf 8389501035)) (node (node (lf 95118293082253) (lf 136355683172466) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 14027432139) (lf 139104933028053)) (node (lf 99516071190675) (lf 102816485367955) (lf 66526426882133) (lf 3309867)) (node (lf 102265051635850) (lf 136901614297269) (lf 860261) (lf 138548666662936))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (lf 3288670217) (lf 1876181) (lf 1135037413527748780)) (node (lf 122887) (lf 97318524477583) (lf 5369282574) (lf 136905641238713)) (node (lf 3691175955) (lf 4094074901) (lf 6241804315) (lf 3318163)) (node (lf 1812127759) (lf 9150418326558640242840) (lf 128108608643271) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 15704342595) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 5973352521) (lf 64329148424243)) (node (lf 114908697043081) (lf 4362477615) (lf 5839151123) (lf 139104597410012)) (node (lf 48932092846103) (lf 30790016876566) (lf 14832803997) (lf 9663963152)) (node (lf 1335331) (lf 102816283967642) (lf 66527500754985) (lf 1876131))) (node (node (node (lf 11476770955) (lf 15436914790) (lf 11476770955) (lf 11476770955)) (lf 129204361715851) (lf 876619) (lf 68727597867123)) (node (lf 5570256915) (lf 864788446912512144) (lf 14295916693) (lf 3244301)) (node (lf 1269787) (lf 35737953558553) (lf 122060556402896) (lf 85772107743256)) (node (lf 1417385) (lf 95509714816837451367415836) (lf 59380809351242) (lf 11677646894)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1728707) (lf 68726792478765)) (node (lf 774704907479523466) (lf 15906218125) (lf 14832771277) (lf 9298276040563618513076)) (node (lf 117108525703317) (lf 133602945163411) (lf 66526426882073) (lf 3309875)) (node (lf 414364153013288980) (lf 101717107875993) (lf 1908965) (lf 100066027552796))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 6912811079) (lf 131407344877742)) (node (lf 79174434898054) (lf 131403384971407) (lf 663625) (lf 136905574121656)) (node (lf 5838659591) (lf 12148170901) (lf 6174687258) (lf 3342691)) (node (lf 180238) (lf 33539064487963) (lf 131407143526567) (lf 12215148598))) (node (node (node (lf 900812294115631238) (lf 16643981379) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831861259) (lf 14564270279) (lf 63779392602162)) (node (lf 7674566190327676371080) (lf 4362477609) (lf 116562394103954) (lf 139104597410012)) (node (lf 101715094462613) (lf 100617327796375) (lf 139103053717661) (lf 102264245534736)) (node (lf 811043) (lf 68723839311931) (lf 136904835915977) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 16242221170) (lf 13624270987) (lf 13624270987)) (lf 8633913990596238000266) (lf 129206375243915) (lf 68727329415221)) (node (lf 12013707411) (lf 63225610018867) (lf 16443482325) (lf 3195173)) (node (lf 237595) (lf 66524279136281) (lf 120960776274080) (lf 100065759117336)) (node (lf 1876141) (lf 4362567736) (lf 131407546245347) (lf 128654538260526)))) (node (node (node (node (lf 1006706695) (lf 12483076154) (lf 1006706695) (lf 1006706695)) (lf 127005875298439) (lf 1646787) (lf 110016824868412175078228012)) (node (lf 1140973579) (lf 26941189316623) (lf 15906480269) (lf 2039929)) (node (lf 1237015) (lf 8929061900174174208146) (lf 14564368537) (lf 3326269)) (node (lf 121506572230797) (lf 136902151184565) (lf 57731273482311) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 98531217821732469624815622) (lf 7047094321)) (node (lf 1187857) (lf 1071953480082833550) (lf 5436416017) (lf 68727329366109)) (node (lf 100615582834823) (lf 16443154581) (lf 8389369941) (lf 3178869)) (node (lf 10805813401) (lf 32989308600346) (lf 8781695141208057757862) (lf 12886237248))) (node (node (node (lf 1812062219) (lf 827478) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 15638077641) (lf 134706483585203)) (node (lf 7674638256168252833928) (lf 106114751783081) (lf 7852433491) (lf 3187075)) (node (lf 119307280490633) (lf 828762948696850582) (lf 14967087313) (lf 9664380944)) (node (lf 1859747) (lf 35738221977629) (lf 1117020816129425608) (lf 16644333688))) (node (node (node (lf 7453250302387237781643) (lf 16913309820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094009387) (lf 1679437) (lf 112434676543674628493180980)) (node (lf 14161207443) (lf 63225610002451) (lf 48934106587207) (lf 3326245)) (node (lf 3959644171) (lf 35737953443865) (lf 106994141352965631956762658) (lf 13087473688)) (node (lf 30239724216359) (lf 106115221553312) (lf 130307900137643) (lf 102266795671606))))) (node (node (node (node (node (lf 1138823) (lf 12214640694) (lf 1138823) (lf 1138823)) (lf 88858040197222780681601030) (lf 1597507) (lf 1062978719843958954)) (node (node (lf 86321394720907) (lf 133056611369066) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 7315628109) (lf 139104664576213)) (node (lf 10182981059645284720658) (lf 102816619602099) (lf 48384350666774) (lf 3162411)) (node (lf 102814874558603) (lf 94300641405253634983526424) (lf 8929278099347788546210) (lf 128653061865496))) (node (node (node (lf 2617434119) (lf 136351925076026) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 1876169) (lf 1135037413930598604)) (node (lf 3154239499) (lf 25841342136334) (lf 5033746447) (lf 66528238829624)) (node (lf 5838675991) (lf 7852171315) (lf 136903761928345) (lf 3342663)) (node (lf 990879889489084556) (lf 136901614182553) (lf 57181517660198) (lf 128653330300956))) (node (node (node (lf 92918464454791) (lf 1876163) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123400) (lf 5436416071) (lf 1990771)) (node (lf 114908697059469) (lf 35737416622121) (lf 5839167571) (lf 68727262117948)) (node (lf 1253401) (lf 30239992635415) (lf 68725718491165) (lf 3219847)) (node (lf 10805780625) (lf 12550815898) (lf 8121032807) (lf 1335382))) (node (node (node (lf 5033517067) (lf 16643981398) (lf 5033517067) (lf 5033517067)) (lf 129204227498123) (lf 8560262142083443769480) (lf 1099011914909499570)) (node (lf 3422740499) (lf 864788446912544936) (lf 14564368595) (lf 3293443)) (node (lf 7969822190145161576596) (lf 31339772813337) (lf 14832836769) (lf 133050571571216)) (node (lf 1384611) (lf 68723570810909) (lf 59930565173291) (lf 105564793733166)))) (node (node (node (node (lf 1204363) (lf 133053121708086) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 811075) (lf 7315742797)) (node (node (lf 112710479126669) (lf 138554706460786) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 14832738507) (lf 139104933028021)) (node (lf 117108257235091) (lf 133603213615283) (lf 48934106603545) (lf 3326251)) (node (lf 102264984453258) (lf 106115288719529) (lf 893029) (lf 10469269532))) (node (node (node (lf 10134560903) (lf 12885606464) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 1026937276964864194) (lf 16040943847)) (node (lf 385039) (lf 131403519221927) (lf 4966629390) (lf 136905641107641)) (node (lf 5838659603) (lf 7852236853) (lf 6241738779) (lf 3162467)) (node (lf 1745010702) (lf 9150449853405299277976) (lf 128108608643239) (lf 11677319203))) (node (node (node (lf 110511187435657) (lf 15705071722) (lf 110511187435657) (lf 110511187435657)) (lf 32438747488267) (lf 7047094345) (lf 63228563054643)) (node (lf 114910844559501) (lf 3288719377) (lf 63227757748243) (lf 16980541676)) (node (lf 396347555212083220) (lf 30239925518358) (lf 16980353229) (lf 10939924496)) (node (lf 319523) (lf 35738222026805) (lf 8121032777) (lf 15435874339))) (node (node (node (lf 13624254603) (lf 15704342629) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 614411) (lf 66528306159701)) (node (lf 5570453523) (lf 864788446778294416) (lf 14832836821) (lf 3227925)) (node (lf 1946378259) (lf 66524816023607) (lf 122060556402848) (lf 10200834072)) (node (lf 1482921) (lf 1581121) (lf 59380809351210) (lf 11677769774)))) (node (node (node (node (lf 1597587) (lf 12482797626) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 1859779) (lf 8389501005)) (node (lf 918828891648401546) (lf 1062946280693907596) (lf 15906513101) (lf 9150688575524852891828)) (node (lf 117110136316053) (lf 133603213598867) (lf 66526426865689) (lf 3211577)) (node (lf 414364153013288972) (lf 136901614297257) (lf 1941733) (lf 102265050841116))) (node (node (node (lf 11208351879) (lf 128655746220096) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 6912925767) (lf 7315726417)) (node (lf 95667176464522) (lf 792729753094504590) (lf 5436416017) (lf 136905573990584)) (node (lf 5838921751) (lf 16443154611) (lf 6174621722) (lf 3342697)) (node (lf 1745010702) (lf 33539064422427) (lf 127008828350631) (lf 12482723875))) (node (node (node (lf 900812294652502150) (lf 16644595832) (lf 900812294652502150) (lf 900812294652502150)) (lf 90067113590792198824411146) (lf 15638012103) (lf 63228495937586)) (node (lf 7674638247921714299016) (lf 4362477585) (lf 133055068520594) (lf 1958111)) (node (lf 119307280507029) (lf 828762948696850582) (lf 139103053652125) (lf 105562780467216)) (node (lf 1368227) (lf 68723570860085) (lf 136904835915945) (lf 16241279011))) (node (node (node (lf 11476885643) (lf 16643981413) (lf 11476885643) (lf 11476885643)) (lf 8633913991695749628042) (lf 128656552321218) (lf 68727597867093)) (node (lf 14161191059) (lf 63225878454323) (lf 14832803989) (lf 3227941)) (node (lf 3959660571) (lf 35737953542169) (lf 1859683) (lf 102264782405656)) (node (lf 1876149) (lf 4362567728) (lf 131407546245291) (lf 133052584837166)))) (node (node (node (node (lf 4764803079) (lf 15369453626) (lf 4764803079) (lf 4764803079)) (lf 6715398561535624495238) (lf 1679555) (lf 139104127639757)) (node (lf 1140973575) (lf 216198623455920142) (lf 8707854109071898132620) (lf 66528306077753)) (node (lf 1677910035) (lf 1482805) (lf 136903762026649) (lf 3350935)) (node (lf 121506572181645) (lf 136901614280857) (lf 57731273482279) (lf 10469687324))) (node (node (node (lf 13356032135) (lf 704579) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 126457260597442) (lf 7248609360)) (node (lf 26939175854093) (lf 1071952929991475342) (lf 14027432081) (lf 68727329366077)) (node (lf 83573018345606) (lf 1499191) (lf 6241820701) (lf 3309941)) (node (lf 106113677893777) (lf 32438948806682) (lf 1044962122311188646) (lf 1597475))) (node (node (node (lf 2885804043) (lf 1876054) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 14027399305) (lf 133605898215603)) (node (lf 1204243) (lf 97318524493969) (lf 6241853525) (lf 3195139)) (node (lf 119309428007061) (lf 101167352037526) (lf 14967087265) (lf 9664503824)) (node (lf 434211) (lf 68723839311925) (lf 1049465172316979368) (lf 16912449571))) (node (node (node (lf 15944059559947) (lf 128658296356966) (lf 15944059559947) (lf 15944059559947)) (lf 3020251149) (lf 5436448843) (lf 112434676557187076642734132)) (node (lf 12013756563) (lf 63225878437907) (lf 48934106587159) (lf 3162407)) (node (lf 221195) (lf 66524816023593) (lf 106994141370980030466244642) (lf 10201251864)) (node (lf 56628003282983) (lf 12953518256) (lf 131407411962027) (lf 105565330604086))))) (node (node (node (node (node (lf 1204359) (lf 15369420854) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 581699) (lf 1071985919098699946)) (node (node (lf 95117487743115) (lf 136355146301546) (lf 95117487743115) (lf 95117487743115)) (lf 7315234829) (lf 7315496973) (lf 139104664576181)) (node (lf 10182981059645553156114) (lf 100617462112403) (lf 47834259308566) (lf 3195179)) (node (lf 85772310036618) (lf 106115288719541) (lf 1876069) (lf 133051108442136))) (node (node (node (lf 4764917767) (lf 138550948364346) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 1745101) (lf 1135037413930598572)) (node (lf 122891) (lf 97318524510375) (lf 5369315398) (lf 66527433523256)) (node (lf 47830433718279) (lf 4094107701) (lf 1117012018828214424) (lf 3342675)) (node (lf 990878240020267148) (lf 7084382990303170461848) (lf 57181517430822) (lf 133051376877596))) (node (node (node (lf 110510650499207) (lf 15435874371) (lf 110510650499207) (lf 110510650499207)) (lf 1400875) (lf 5973286983) (lf 64329148555347)) (node (lf 114908697059465) (lf 3288719401) (lf 7718215763) (lf 68726725247036)) (node (lf 31337759301641) (lf 30790016974886) (lf 12839492372788570325020) (lf 83572547584016)) (node (lf 12953329817) (lf 12550750362) (lf 7047274569) (lf 1876003))) (node (node (node (lf 9597722763) (lf 16912449622) (lf 9597722763) (lf 9597722763)) (lf 102816082649227) (lf 1663051) (lf 133605831098546)) (node (lf 5570224147) (lf 797232803100295312) (lf 14832804051) (lf 3326211)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 14832771233) (lf 136349106503696)) (node (lf 1417379) (lf 68723570745373) (lf 59930564976683) (lf 11677491246)))) (node (node (node (node (lf 1335435) (lf 136351656640566) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 1630403) (lf 7315742765)) (node (node (lf 112711552868493) (lf 138555109113976) (lf 112711552868493) (lf 112711552868493)) (lf 11879686285) (lf 15906480331) (lf 136905641074869)) (node (lf 99516339626131) (lf 102816619585683) (lf 66526426882121) (lf 3162419)) (node (lf 1286173) (lf 106115288719513) (lf 958565) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 12885729344) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 1630279) (lf 16040943791)) (node (lf 96216999387275) (lf 96218744414351) (lf 1712209) (lf 136904835801273)) (node (lf 47832446984211) (lf 7852171285) (lf 5570650139) (lf 3260771)) (node (lf 213014) (lf 1531963) (lf 131407277777063) (lf 11678277678))) (node (node (node (lf 110512261177481) (lf 16241279043) (lf 110512261177481) (lf 110512261177481)) (lf 58827831894059) (lf 7047159881) (lf 63779392733266)) (node (lf 114910844559497) (lf 4362477613) (lf 7718199315) (lf 16980541660)) (node (lf 396347555212083208) (lf 101717107957927) (lf 14832738461) (lf 95667175669776)) (node (lf 352291) (lf 35738222026797) (lf 8121032745) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 15705350250) (lf 10403045515) (lf 10403045515)) (lf 6862972516324592599178) (lf 7181262859) (lf 66528306159669)) (node (lf 10134659219) (lf 1466419) (lf 16443449557) (lf 3277077)) (node (lf 1946378251) (lf 31339772715033) (lf 122060556337312) (lf 10939990040)) (node (lf 1876137) (lf 35738222010417) (lf 59380809154602) (lf 15369355310)))) (node (node (node (node (lf 873787397950750854) (lf 13087752250) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875364007) (lf 630857) (lf 8389500973)) (node (lf 918828892453707914) (lf 1433647) (lf 14027432077) (lf 9298262528114529304756)) (node (lf 954862087250813074) (lf 6863008549520194945170) (lf 66526426767385) (lf 3178813)) (node (lf 121506840682651) (lf 136901614297241) (lf 2007269) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 5839052807) (lf 7315726385)) (node (lf 95667176464518) (lf 1071953480082866342) (lf 663569) (lf 136904768684216)) (node (lf 47832446984199) (lf 12416622741) (lf 5503533082) (lf 3244397)) (node (lf 88521223381137) (lf 32989308665898) (lf 1071984270166999238) (lf 12483584058))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 90068884478223274941366282) (lf 13490512009) (lf 134706483716307)) (node (lf 7674638256168252850316) (lf 106114751783085) (lf 1744981) (lf 1949918)) (node (lf 119307817394325) (lf 101167352135846) (lf 1135028616360984732) (lf 9664225296)) (node (lf 1400995) (lf 68723570860077) (lf 128108608430249) (lf 16241680498))) (node (node (node (lf 13624369291) (lf 16644874360) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 112163810721930) (lf 68727597867061)) (node (lf 10403111059) (lf 32439284424723) (lf 16443416725) (lf 3260709)) (node (lf 3959644179) (lf 66524816023605) (lf 63229100089443) (lf 105563317338136)) (node (lf 1026919682631073954) (lf 4362534960) (lf 130307900334283) (lf 136351119769646)))) (node (node (node (node (lf 1543626759) (lf 126456320278586) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 1745091) (lf 139104127639725)) (node (lf 3154255887) (lf 26391433527334) (lf 5436432455) (lf 66527500640313)) (node (lf 47830433718291) (lf 3825639475) (lf 16711885001) (lf 3178821)) (node (lf 720662262378037388) (lf 106115288604825) (lf 57731273252903) (lf 10469810204))) (node (node (node (lf 7305658333200028598407) (lf 1597526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 109964519030918) (lf 7248609328)) (node (lf 44533509398543) (lf 1450033) (lf 14027399313) (lf 68726792364093)) (node (lf 100065759912082) (lf 31339772796967) (lf 8389369933) (lf 3342709)) (node (lf 10805813393) (lf 102816351084699) (lf 1071984270166769830) (lf 1335363))) (node (node (node (lf 5033287691) (lf 15435874390) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 15638143177) (lf 134156727894226)) (node (lf 1812111379) (lf 106114751783057) (lf 7852466261) (lf 3227907)) (node (lf 119309428007049) (lf 100617260679318) (lf 14967054545) (lf 15369109520)) (node (lf 434221) (lf 35738221912093) (lf 9150634525732254580904) (lf 16912769148))) (node (node (node (lf 24740957921293) (lf 133056342933606) (lf 24740957921293) (lf 24740957921293)) (lf 7315234859) (lf 6241755211) (lf 139104933028083)) (node (lf 14161240211) (lf 92484965266054652776169490) (lf 47834326425623) (lf 3211559)) (node (lf 483355) (lf 66524816023577) (lf 133606435250403) (lf 10201374744)) (node (lf 56628540203047) (lf 12953518240) (lf 1071986469458690250) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224616682d50fc9 0x22443a782cb0ea9 0x7340e985a49123 0x225622c842c9127) (w 0xa8244bc8910c85 0x5fc0d74899813e 0x22760b583c49137 0x16da44fc2d507ed)) (q (w 0x17143f848a18afe 0x22962e286a09147 0xd62453c17f103d 0xf0a454c35f0466) (w 0xd841ac48ab84d2 0x22be11b85e0915b 0x1cda44ac48b1129 0x186e30d86f50e82))) (q (q (w 0xa7a39bc2690579 0x91c1e348b183fe 0xa8445ac16b1167 0x8541ae48b78362) (w 0x5ac1e348b98276 0x22f618883c29177 0xd6245fc2cb07ed 0x10542ff48c18236)) (q (w 0x5fc0d848c38822 0x231e2e28896918b 0x190a464c24f0541 0xc5400b48cb8d3e) (w 0x1d0c38748cd83b2 0x1c3e0f183010de2 0x177a467c36d068d 0xfc22efc4550b62)))) (q (q (q (w 0xce434c48d187a6 0x19dc1ea86c291a7 0xb1c2e7863e91ab 0x235e0178054858f) (w 0x6ca46cc5c50d4d 0xcc418b48db8246 0x237e14686cc91bb 0x1bb2470c3d307e5)) (q (w 0x16e2376c6eb0e82 0x148c35b48e3842e 0x239e33f866291cb 0x5a474c39903ed) (w 0x5a475c83f0f8a 0x5a476c7df10b2 0x5a3ddc82b0f76 0xffa3dbc8170f6e))) (q (q (w 0x1ba439148ef871e 0x23ce37d841911e3 0x23d62a685490859 0x1b4447bc2910801) (w 0x23a61cf88e891f3 0x1b3247dc217056d 0x62247ec5950b2e 0x5a0c4c18b001a)) (q (w 0xbbc1dc418b8f96 0x16542cb86ca8f97 0x20043d9801691ff 0x240612e82b88f67) (w 0x2192481c2d70801 0x2416416880306da 0x7da483c21706bd 0x1d143794909846e))))) (q (q (q (q (w 0x1c42485c1e30e2a 0x1b8e37b83030dc6 0x1f1642e87c503ed 0xf0a486c71f0831) (w 0x23a2487c1d703b2 0x7da487c90f11fa 0x243c3efc87b0fbe 0x1bea488c399073e)) (q (w 0xaf2374c1e30dd2 0xd3c00b86fb80de 0x96c1e383c301fa 0x245633f86b49227) (w 0x1adc2cb86831211 0xf0a484c1d50d6a 0xada48bc3c500ea 0x9a4301491984d2))) (q (q (w 0x186e30d81e29237 0x180248ec67f0cc1 0x15fc333491f8afe 0x248e33f86b09243) (w 0xe3c492c1c707fd 0x85c31885be924f 0x24ae10b82bc9253 0x1eaa496c4c910fd)) (q (w 0xfd2497c3d307a2 0xf443d1493187c6 0xf444114933903e 0x132441b49358f4e) (w 0x1e441f187f8926f 0x103c20a85c09273 0x24f62e285a69277 0xe1643a890b0709)))) (q (q (q (w 0x1b5413386fb078d 0x1ebc3f480168df7 0x13d40cc81189217 0xccc08c493f81e2) (w 0x16442cb865e9283 0x25160ea821e9287 0x251e10582db0575 0x252640f81710f45)) (q (w 0x1aca4a5c3050785 0x16124a6c5930b2e 0x253e00880770c06 0x25462ca84950c55) (w 0xeaa4a9c24f0775 0xfda4aac1eb03e2 0x1c406849578592 0xcc41e2495980d6))) (q (q (w 0x25763a186d892b7 0x257e0f180030de2 0xa92128c24904a2 0xdb441a4961849e) (w 0xbbc1aa4963910e 0x1b6c36c800292cb 0x1b6e33486c28db3 0x9ca4b3c66b0ca5)) (q (w 0xdb43c449698512 0x93c3fb496b86d6 0x7fc152496d904a 0x25c62ba85fe92df) (w 0x160e0ed85910b05 0x25ce03a80770c0d 0x25d612386090c01 0x25de03880730c0d)))))) (q (q (q (q (q (w 0x1b3a4bcc36d07ed 0xdb442a497b8cd2 0xf14137497d9056 0x2606277869492ff) (w 0x1b3a4c1c1230691 0x8c415c4985866a 0x262617c83b8930f 0x1b424c5c24f0bdd)) (q (w 0x19a4352498d89e6 0x26462e185a2931f 0x19024c9c68b0d9d 0x182c3634995857e) (w 0x26661b98838932f 0x1e5a4cdc60b0c81 0x1714351499d87b2 0x2686276842c933f))) (q (q (w 0x10b24d1c1f105d9 0x147c21649a589de 0x26a60f583ac934f 0x1a5a4d5c6031069) (w 0x26b635886b70672 0xba24d7c5130d49 0x20d2174c2eb03d6 0x1ada175c8330aee)) (q (w 0x9042ee49b18b86 0x1ada4d9c6b10d6a 0x167431f49b5847a 0x26de47b89508b3b) (w 0x26e61ac82331289 0x1dbc00b49bb86be 0x257438f476f8ef6 0x160238fc4190006)))) (q (q (q (w 0x257a4aec6310c5e 0x5a4dec2f105ee 0x8e41d541e583ca 0x26b21d5c40107fe) (w 0xd7a4dfc6b10b2e 0x124c2b649c18622 0x109c29389c38ae2 0x22542b649c58842)) (q (w 0xc441e548958ade 0x27261c683fe938f 0x15b2479c8f303c5 0x1e724e5c56f08b2) (w 0x16442c049cd82ea 0x273e229843e8b03 0x197a4e8c3110789 0x90435a49d389e6))) (q (q (w 0x1b8c0f149d58d62 0x247e316891e8dc7 0x138c243828711e5 0x1b14363837706fa) (w 0xa1e1f98193032a 0x6ba243c16b035d 0xc4433349d7824a 0x276e183835893b3)) (q (w 0x14ca4eec66b0d49 0x11b438f49df8992 0x5cc14349e188d2 0x11442df428787c6) (w 0x15fc32f49e388b6 0x279e1f183f293cb 0x15ac2b681bf0981 0x17aa4f4c4270846))))) (q (q (q (q (w 0x6e41ff49eb8c16 0x27be0bf853493db 0x1c7a44ac6d51129 0x140409689f1898a) (w 0x132c4f849f38a0a 0x168c2e4820493e3 0x1b9439587010b52 0x10d409989f58006)) (q (w 0x27c4283812d08da 0x168c25580210b8e 0x11a423684350b52 0x148428d842c93ef) (w 0x269e28c89a693f3 0x27ee23581730a69 0x7da4fec46b0be1 0x864107801704ba))) (q (q (w 0x280619a83c293ff 0x6ba501c0a10361 0xac02a4a0582e2 0xaf2503c0db01ae) (w 0x2b40d84987930e 0x282e18886609413 0x283619a83c7062d 0x1adc507c61f0d31)) (q (w 0x2834109834f03ee 0x16e432f8667066a 0x273c211845509a6 0x15fc36a8601087e) (w 0x284634085e0941b 0x13941a786b50bc1 0x10b4508865f0cc2 0x1fa42694a13846e)))) (q (q (q (w 0xcd450781f6942b 0x174c50a865f0cce 0x8dc10e8a130846 0x1fbc3d785b70b82) (w 0x28342bf86d50fd2 0x181c300847300ee 0x1b543f487ef0f5e 0xc5a239c00d0afe)) (q (w 0x197c333826d0d12 0x343d7857f08e6 0x283e1778348941b 0x31c065826500f5) (w 0x13d408a857303ee 0x146c02581c502ca 0x45647b88e880f7 0xea419c83310cc5))) (q (q (w 0x144c2824115822a 0x48c3f5843511d3 0x1f843b88a0d0fe2 0x284e1e287e291ef) (w 0x1e4450ac173035d 0x286605081b2942f 0x45403d4a1b8e9e 0x1ebc50d804b038a)) (q (w 0x44c50b407b8fde 0x71450d411582c6 0x4d428d807b022a 0x1f8434d800d0286) (w 0xd2203dc7eb11ee 0x4a43b8411586c2 0x23de21a85050a3a 0x1a044d985090fd6))))))) (q (q (q (q (q (q (w 0x285e3f887e10fde 0x1fda50dc1350a09 0x1ee5068a1700f6 0x5ac506c135035d) (w 0x14d250ec7eb142f 0x27c44f084a70902 0x1ec50e87e0943f 0x271e13689c680f7)) (q (w 0x197c13286850c55 0x109c3f7857f08e6 0x1a044d389b284cb 0x28763f484270fde) (w 0x172c1024a2184ca 0x1c042be85a30b52 0xc372872b0e62 0x5fc0d78133025a))) (q (q (w 0x19143f687ad0fce 0x10d43f180570bc6 0x2512511c7f70fd6 0x28845114a258462) (w 0x9943f8833d138e 0x4b44fa49c780f6 0x22f43f1889b0266 0xcf402b87ad0fce)) (q (w 0x1b5403a86070aea 0x9943f887eb086a 0x1e4203dc07b138e 0x1b042a08265834e) (w 0x13dc27987f9138f 0x17dc32f86690d0a 0x182403d806d00ee 0x17de21a850480f7)))) (q (q (q (w 0x26cc3f8850911ed 0x1a0432f87eb0afe 0x17e41e548f78fde 0x287a4fac8cd0cce) (w 0x141c05380ab0a1e 0x4d40bf81b50a0a 0x1f9c4fa87e3086a 0x37426b87ed0f5a)) (q (w 0x1fdc3d787e9002e 0x27c24fac7eb0fe2 0x2ac28786c10a7e 0x6d42828507014e) (w 0x1a143fc8435026a 0x5ac07e86630cd2 0x1f9c3f887eb13ea 0x5c30487ed0f5a))) (q (q (w 0x1fdc3d787e900f6 0xa3413748f791ee 0x1b543338607119a 0x4e4474877093eb) (w 0x5c18981030236 0x26ea081c7af0fd2 0x1fac21a810301ee 0x198c34084f70fee)) (q (w 0x1fc447b87e10626 0x1ec00b89f50afe 0x1ec23b87af0fd2 0xd7203dc4270fd2) (w 0x23a610881038726 0x276418885f90785 0x1c8e391841891ef 0x168a4fac6691149))))) (q (q (q (q (w 0x28862ba8a1f8b8a 0x289e4fa8a238cbe 0xa4c36183d904c9 0x13dc27981f70ff2) (w 0x1ebc33486890d0a 0x63451186090fde 0x4ec47488f70fc6 0x1451385130ee2)) (q (w 0x152c04b4265800e 0x10c06985730526 0x264050874f038a 0x278425384ad095e) (w 0x143c28984cb0ee2 0x4d428285070a12 0x1fac21a82650fc2 0x1eb43f38a1d0fee))) (q (q (w 0x1426b84270fda 0x9963f8807b0032 0x1fda344c7e908ed 0x288e32f868113ea) (w 0x16dc514c03d0b71 0x1a1431581eb1422 0x994213857f0cbe 0x1ee3f786d500f6)) (q (w 0x181a132c0990365 0x17cc36b4a11851a 0x6d2515c65f0be7 0x2332516c1330156) (w 0x7142604a2f84da 0x13cc518c56b0ada 0x7142b84a33884e 0xc5c006826e946b)))) (q (q (q (w 0x28e625784a6946f 0xee251dc1350365 0xdcc1a44a3d87b2 0x19645114a3f8252) (w 0x17cc3334a238fe2 0x28ac03d8a230be7 0x28cc3b84a2380f6 0x142434087f70a26)) (q (w 0x288c03d87eb1456 0x28ce1e187e29447 0x288c316807b0dad 0xf401d835c80f7) (w 0x29061ca86b69447 0x290e3b881250a09 0x1fac2848523086a 0x1fbc19a86990ad6))) (q (q (w 0x126424a87f11456 0x1fbc3f4842d0c3a 0xe44a24a2b80f6 0x291e1ab8359148b) (w 0x141a2f9ca2b0be5 0x4d436081af0a56 0x29260bf83bc9457 0x1f841888a4b8fc6)) (q (w 0x181c33482471456 0x290a526c2ef0cbe 0x26cc527c5090a46 0x287c3fb4a518fde) (w 0x29342ba865914a2 0x7e42d44a4d8fe2 0x1a0c0fb839506ae 0xd640f68a4494a3)))))) (q (q (q (q (q (w 0x2944469869906ae 0x19a42ba8a2b0fc2 0x10d452686630cce 0x1ebc2f986d50fd6) (w 0x1fe4310848f0c12 0x1ec21687f10c3a 0x18f22f9c7ef0fd2 0xe9435b8a458b86)) (q (w 0x84c5178a36949b 0x17542db85b9007a 0x181c19a81f70d32 0x15fc316865f0cce) (w 0x123c30e86210be6 0x1fbc3d7807b085a 0x5fc299407b8fd2 0x28be1e98a328be7))) (q (q (w 0x1402519c4e91365 0x12542b54a37886a 0x14043f54a518932 0x269c5194a538986) (w 0x28dc3f54a33885a 0x7143b84a558a12 0x1a9c448837f14af 0x140252cc7e50c7e)) (q (w 0x28c43b884350a26 0x2976257863c94b7 0x26cc3308a210fed 0x271c28086690a12) (w 0x1fe407f810101ea 0x187424c849b09a6 0x18243f487ef084e 0x1fac21a807b0986)))) (q (q (q (w 0x7143a749c78fe2 0x12bc25b85731443 0x28dc28987710c7a 0x297e2e287eb0c12) (w 0x1fda530c23906b9 0x28cc27284e714be 0x1fa43f789c7085a 0x271e3f8807b0986)) (q (w 0xd5a52fc5750b45 0x6ac29b4a63871a 0x4cc09689e1095a 0x3ec1ac4a658a0e) (w 0x29a6233860694cf 0x29ae2e0803b06bd 0x17542dc82330d6d 0x10b431081f694db))) (q (q (w 0x16e2537c4e90d06 0xc243304a718426 0x139c3674a738d06 0x29d630e867f085a) (w 0x1b5a53bc4670a61 0x29ee4e38a798c5a 0x29ba53ec1350691 0x10fc33085b70baa)) (q (w 0x18b42bf80070202 0x11dc002847294df 0x109c315828d0c0e 0x18b42bf8a6f09a6) (w 0x1fa403d8a75138e 0x11ce53d87af0fde 0x16dc2dc803d087d 0x170253ac5c314df))))) (q (q (q (q (w 0xeea457c5b7115e 0x1b3c3154a7b82fe 0x134c21384e909ce 0x10fc2f0800703d6) (w 0x22bc03d87e914de 0x271c2bf862d08e6 0x19fc365407b8fde 0x271e1cb835c88e7)) (q (w 0x72436289390fc9 0x26cc2b8854f0cd2 0x286c53fc5090ad6 0x1fc421a86b90fde) (w 0x2a0625b874f095e 0x150424e808d0f21 0x12dc3a78a810a72 0x14bc0d74a83895e))) (q (q (w 0x10d425381350a0e 0x6fc3c84a858fe2 0x1d3c29c8541112a 0x2a1425b8a811506) (w 0x22563f787e9085a 0x1ec3f087eb0dae 0x1fe42a684729503 0x1fa42168a8108e7)) (q (w 0x1772540c07b0fde 0x2a1635b8a83846e 0x27cc4f0817d0a69 0x141426584c50266) (w 0x12cc3a78a7f0a02 0x1eb43f384af096e 0x1ae423d87ef0fda 0x29224f9c7f1086a)))) (q (q (q (w 0x181417787e3048e 0x27dc2ba866713b2 0x1f9c4f984a708ce 0x10d419e87ed0f5a) (w 0x1d3a4f9c07b0fe2 0x12dc2b78a7f837e 0x2843a74a87895e 0x14242b584bd1513)) (q (w 0x12ac25385290a02 0x14e42a08791150e 0x27ce3f8843513e6 0x2a2e34183090cc5) (w 0x1fa454089f30859 0x10b423987eb0fde 0x27ce03d87ef0fd2 0x27842ff844f14bd))) (q (q (w 0x12ac25380ab08ce 0x168c31a8a2a94bf 0x1c8439587310afa 0x131452f84b30832) (w 0x26cc33485070996 0x178c09a8a1b0a12 0x4943b84a2b886a 0x119c4f787e294bf)) (q (w 0x2a0636a85ff13b2 0x168c31a89f7094d 0x1f9c3608a810aea 0x1f8421a87ed0f5a) (w 0x12dc53f85729503 0x25c44fb4a7f895e 0x1e4453f84a708ce 0x19a454085390a82)))))))) (q (q (q (q (q (q (q (w 0x10d45158a4f1366 0x19143f687ad0fce 0x1fbc3f4842d08f6 0x1b543f8807b0fd6) (w 0x10b403d847313e6 0x1062239c7ef0fd2 0xdfc3b849718e42 0x199c19a869893e7)) (q (w 0x23c438149f78cbe 0x10d42d148f18832 0x287c3f84a2b8b8a 0x1cc42be85a2949f) (w 0x142c20c87210e56 0x1f9c21a8a270a1e 0x178c32287ed0f5a 0x1fc43fb85c508f6))) (q (q (w 0x1fa421684730fd6 0x19fc36644198fde 0x1c8605084a888e7 0x12aa513c56107fd) (w 0x287420c4a818142 0x2a3645287f0943b 0x1dc42e285130d41 0x24e41f94a319462)) (q (w 0x1dc43f28a8f86fe 0x27a426081c50392 0x2a462b6856b084e 0x1fdc2138a310fd5) (w 0x13bc33487f1143a 0x18f2518c41909e6 0x28ac3f54a938c2a 0x15d43fb8a958fe2)))) (q (q (q (w 0x28c65188a1d0cbe 0x18042ff807908ed 0x2a662a486ca952f 0x1fe254dca4f0fed) (w 0x10d45274a9d8d96 0x2a5c2ba8a4f8fe2 0x1fac36a87f70fd2 0x1ec20c84271462)) (q (w 0x5d42994419943a 0x15bc2768570943b 0x28c621a84a689db 0x1a2621380790d11) (w 0x17540fb82631495 0x123436889f714de 0x1fa43f78689085a 0x197c19a82ef048e))) (q (q (w 0x15fc333862d0bfe 0x1ebc03d8419123e 0x1a262e186a08833 0x14ca525c5751529) (w 0x46c44d4a9582e6 0x2a861ac87e0953f 0x292c3fb8a551365 0x106426187ef0cae)) (q (w 0x28e42b54a4b8fe2 0x1b5420c84e509ce 0x15ac2848a529473 0x28e4216848d0916) (w 0x1b5420c87e90fde 0x181423387eb086a 0x28e652587f100f6 0x139c5198a5b0fed))))) (q (q (q (q (w 0x1fa43f7842709ca 0x1fc436a84190986 0x1a640f8897e9467 0xd7c119821e92ff) (w 0x22544bf421f86b2 0x1ae436a807b0f5e 0x292c33087ef1466 0x3fc080821f0fc2)) (q (w 0x134c003800d01f6 0x10643f487af1466 0x1b4210fca390fd6 0x87c3fc87af91ea) (w 0x87e03d87e90fde 0x280a44aca950f21 0xdac1fb497f82e6 0xd6401c83569467))) (q (q (w 0x292e32e8a969473 0x180c1e5807708ed 0x29561c886b494a7 0x1fa410f807b1495) (w 0x113c2d14a4b8832 0x15d421a8a650a02 0x135c2748a4b0cc2 0x1fb43d687e7085a)) (q (w 0x106426187e90fde 0x160a227c7f10fd6 0x8d446b4583882a 0x2506079894091af) (w 0xc6a2c0c1db0b01 0x75410e431b83b2 0x134e20984d2843b 0x1a5a34ac5970d29)))) (q (q (q (w 0x76c2c246978b2e 0x110620784408b0b 0x10fa21ec40f0879 0x76418c443f881e) (w 0x9be0eb826e8633 0x9c2139c1d704e5 0x104423b427183ae 0x135620984d488ef)) (q (w 0x177a110c1d50441 0x165c34945df8b26 0xc5e0ec83168d27 0x1a62469c59711a5) (w 0x75c13a46998b2e 0x18a62ca862884eb 0x11e223ac41108e9 0x164c2ed44798822))) (q (q (w 0x17762c985dc8bb7 0x18aa2f0c5930bc1 0x1654312462b8b2a 0x189e2ca86268c4b) (w 0x224246ec1d911b9 0x165c4c04a4b87da 0x25a60eb89689303 0x273a4aec1db12b9)) (q (w 0x73c12b49cf881e 0x19ee2c7867a84af 0x96221dc4070875 0x162c2e84259839e) (w 0x19f62c7867c8ba3 0xc0a33cc58f0cf1 0x744180430383a2 0xbfe0e882fe8603)))))) (q (q (q (q (q (w 0x1342102c1cd0409 0x73c12a44d18816 0x8260e6820884ab 0x15ea103c1cd040d) (w 0x74c2bc457b83a6 0x15f60e9857c8af3 0x1c3a474c13b11d1 0x1f641c2470f83a2)) (q (w 0x27a62a589e8870b 0x253a4ffc1d713fd 0x73c128494f83b6 0x278620489e084a3) (w 0x244a4f8c40b13e1 0x1b94001491383ce 0x1b9e37380028dcb 0xa36ec6dd0005))) (q (q (w 0x1b8400146df8dbe 0x1b8637881e28007 0x78a378c6f303c5 0x1bdc0f146f38dea) (w 0x78e37c81e28deb 0x1bf237bc7430e59 0x1d0c38246f98e86 0x1c163a287068dfb)) (q (w 0x1bc236ec7450db9 0x1d0436f46f18e8a 0x1bce3a086f28dbf 0xa383c7390e5d) (w 0x1ce437a40038e72 0x1b9639586e48deb 0x1c0a395c72b12e1 0x1c7438647038e3a)))) (q (q (q (w 0x1c6e38e871a8e1b 0x5a373c71d0dcd 0x7a400b41d583aa 0x76e0ed801683d3) (w 0x5a0e5c1cb002d 0x76400b41d783ae 0x79e0f3801683b3 0x5a38ec7bf002d)) (q (w 0x1f3c00b472d8f92 0x1ce63eb80168e5f 0x5a3a0c78f002d 0x1f4c00b47438fb6) (w 0x5e3a680168e8b 0x7da004c00903ed 0x4c0fb400f801e 0x7de3e081f68027))) (q (q (w 0x15e22bdc40d0af5 0x10342be4579881a 0x15ee2c4857a8afb 0x15f22bcc5890af1) (w 0x21140c5457d8b12 0x1d3620a85808317 0x177a2c2c5910b09 0x16444ae45df846e)) (q (w 0x76e20a81da8f1f 0x1c720e5c7bd0395 0x210c3964405880a 0x7de42281f68e3b) (w 0x1cba396c4950c51 0x214439c472f9092 0x1d063cd87408e73 0x1d123a1c8550e85))))) (q (q (q (q (w 0x1d6400b4745909a 0x1efe03a894e802f 0x14242e186b11535 0x19842ba85010b46) (w 0x1f063f884190986 0x1f26287850b0e55 0xd6c3f047cf8a02 0x141c0d584ac86b7)) (q (w 0x17fc23387d38a6e 0x130c03d87c10cae 0x109c2698101043e 0x1fac21a8419089e) (w 0x1b44469421f8fe2 0x8dc10e83590d56 0x40421f86610b82 0x1234269800701f6))) (q (q (w 0x1e45378477084e 0x15fc48f862d0bfe 0x1fa403d8419043e 0x113e2358a30843f) (w 0x237232bc1751479 0xfbc35147c186a2 0x1f6e31f86c30faf 0x7624a7c02f1289)) (q (w 0x275a4aec00f0012 0x11ac29b497182fe 0xfca51ec17f1463 0xdfc4f34a5b87a2) (w 0x11ac2984a658f22 0x2a8e23589ee9537 0x2a9626981010cc1 0xfda553c44b11e5)))) (q (q (q (w 0x1aac1fe4aa986fe 0x2ab630586c09557 0x9c2557c3d90d89 0x3ec4dd4ab180ea) (w 0x5cc3c84ab3800e 0x2ade0c383c4956b 0x17ba55cc89d0a65 0x1b9438943b5876a)) (q (w 0x2af60928a189577 0x5cc5064abf8e9e 0x274e27389d29583 0x13a633084e90ccd) (w 0x6fc3f28a650ee1 0x1fdc3a781c9038a 0x12bc05085730ff2 0x12b427786850d02))) (q (q (w 0x1f4c261865f089e 0x299621a846b13a6 0x153c561c9fb0f21 0x271c3b84ac58a72) (w 0x46c09281f90fee 0x14142d386a10fc2 0x27c4225844d1436 0x12b433480a70156)) (q (w 0x1f4c261865f089e 0x1fbc532842d08f6 0x1fa42c087ad0fda 0x1fc43f5843508d6) (w 0x27aa2c0c21f0fe6 0x15d43fc89c788d6 0x29962a489d30fe6 0x1fe20c0c18104a9))))))) (q (q (q (q (q (q (w 0x17ac3048a9913d6 0x1fda563c46b0aea 0x1a14548c6811522 0x29943f98ac709de) (w 0x87c3f487ef085a 0x2b264f587f2958f 0x1a1453284ef1521 0x1fbc2168ac70cbe)) (q (w 0x1b62548c21f0fd2 0x1cac486870b0302 0x10dc218827f090a 0x17c4298853700ba) (w 0x1fb425484a70bd6 0x60623587ad0fce 0x16c563c1790dc9 0x129c29b8731086e))) (q (q (w 0x1f9c0c0857b0952 0x1fcc322846b0f5a 0x12bc3f584d70b32 0x130c2728a650ad6) (w 0x1fa43f7842d1522 0x1902532c21f0b02 0xf843744a919122 0x224449c83f49597)) (q (w 0x2b360ba85349273 0x2b3e1ec85410d8d 0x15d4253842f115d 0x1c7a568c7ef1592) (w 0x12a2569c4370862 0x152c5614a899512 0x29143584ac38a72 0x1fcc3058ad10d02)))) (q (q (q (w 0x2b462a089fa948b 0x291453f8ad58f22 0x1fbc21685811586 0x299423586d50fd2) (w 0x1b3a522c21f0fe6 0x29143fc88f50d0a 0x29163f487ef085a 0xee43fc86bf0a69)) (q (w 0x18243f18a9902fe 0x28fc3f085eb0622 0x1dc43fb857505de 0x269c277865f0cc6) (w 0x11ac52284e50a36 0x1fbc3f4842d0fd6 0x2a2251fc21f0fe6 0x1902522c4af097a))) (q (q (w 0x1d3c4488a65896e 0x29fc3c84a99837e 0x29d62ba8a749587 0x1d3c25e81bf0ae5) (w 0x1e4453f84a90142 0x11ac51f8ac515a2 0x1dc2562c21f0fe6 0x2b5e0dd81bf157e)) (q (w 0x1cca56cc21b06b9 0x6fc2b74adb8dce 0x2a2456ec54f097a 0x2b443c8854f150e) (w 0xffa543c7f308d6 0x4a41a48a8986c2 0x2b7e17783110fc2 0x28fa570c07104e1))))) (q (q (q (q (w 0x1f4a543c21f150e 0x27dc45784c3085e 0x1ae43f78ac90aea 0x2b8e3f9846b0fd6) (w 0x29c05584b313e1 0x275c563873095cb 0x6cc2bd80a70156 0x11ac3d687e71592)) (q (w 0x1c3a563c1250fe6 0x2b1c3b84ae78452 0x1b543f58ae30a46 0x16042cc8645150e) (w 0x2b1410f8a3f084e 0x4c004890a950f 0x130c3314ac5801e 0x29c21889f0958f))) (q (q (w 0x6cc28185050156 0x1d3c235872095c7 0x15ac390c4af097a 0x1fca574c54d0fe6) (w 0xdf44af47218e42 0x26c09683db07be 0x6bc1fa83f7003e 0x1d3c0b98a4b0362)) (q (w 0x71c0e287910fca 0x149c390856f0376 0x1f9c3f687f715d2 0x153410f84270f5a) (w 0x2a1c3fc87eb147e 0xf7e33f86ce8137 0x2a1c3fc854d0136 0xdcc352409b947e)))) (q (q (q (w 0x2bae24a86d095d3 0x284576c4b70951 0x1fe42a686d095df 0x23ca578ca3f150e) (w 0x23a43f04af38496 0x10bc4e785e11436 0x17ac2ba88af14de 0x14242938af10c12)) (q (w 0x109c2c087ef0fd2 0x28fc23587eb0daa 0x2bd610f87f30136 0x1e4457bc17313ad) (w 0x2be60e381c10ee2 0x153457c8af50ae5 0x2a1c3fc8a450fd6 0x28fc10f87f308d6))) (q (q (w 0x170c3e48a5895f7 0x15d42bd8a6f0e62 0x15cc57886090bd6 0x1f9c3f687e915ea) (w 0x11ec2c085990c8a 0x1fdc3f586d50a9a 0x11ac54387f9148a 0x28fc04d821f0fe6)) (q (w 0x1fe42a683df15f6 0x1fca04dca3f150e 0x16b41ab421f932e 0x22b617788ac8b03) (w 0x1dc251fc11b0359 0x2b8a522c1c7157a 0xafc2004a59824a 0x2bc63048a96950f)))))) (q (q (q (q (q (w 0x1faa57ac4cf13c1 0x14e457dc17313be 0x26c3fa854b0f22 0x2bf63f487ef085a) (w 0x6ba54ac4c91529 0x113c3f94aff8246 0x18f2580c7e9152e 0x2bdc3b84b038c16)) (q (w 0xe6c1d08ac4960b 0x192c2994b078fde 0x194a584c6c50cae 0x2c3655c8b0b85de) (w 0x14cc0bf8b0f8fc6 0x26c3fa866b0992 0x2c4e09285029623 0x6ec3b88b158a26))) (q (q (w 0x2c66304863c962f 0x1fc42c185c5152e 0x10bc3e74b1b8fd2 0x15d42bc88af0e62) (w 0x12bc58d85990c9e 0x2c5c2b685730daa 0x2c442a0853f0f22 0x1fb43f787f90cd6)) (q (w 0x178c3fb8afd0fce 0x1f3e04d87f50992 0x2c1626081c51609 0x1b3c3c884f70345) (w 0x1402588c16b02e6 0x4cc25289e10a1e 0x14dc0d781b1025a 0x1eb43f68b111637)))) (q (q (q (w 0x2c6a58ec4c909ae 0x2c7e58b879102e6 0x1eb43f687cf163a 0x1fa43f7842d09ae) (w 0x1fd426487f715fa 0x1b0a3e7c7eb0136 0x1824315828d145e 0x193c1778575152e)) (q (w 0x28be3fc87e90ca6 0x181c58ec28d0c55 0x2c8e45787f09643 0x6043e98577085e) (w 0x12bc3f584c908d6 0x135c2b685730daa 0x1fd457e87ef085a 0x1fa404d85850fe6))) (q (q (w 0x132458f47cf8f9e 0x1eb43f687cf0fd6 0x1fa43f7842d09ae 0x1f3e04d87f50fee) (w 0x2c4a58fc03503a9 0x146c589c7710a12 0x1fbc21687eb0992 0x1f3c04d87f50fd2)) (q (w 0x2c0658087f08f9f 0x10dc592c43113c1 0x193c53a86a0964f 0x2ca60b981b094eb) (w 0x15aa56dcadb0af1 0x2840d64b2b8982 0x2cbe2618502965b 0x2c8a598c13b02c5))))) (q (q (q (q (w 0x2c8e3f7842f086a 0x280a599c60b0d85 0x12bc2b74b3582d6 0x2ce60b88a02966f) (w 0x2c8a557c541155d 0x47c4f04b3b8aea 0x1854479411f8862 0xafc3214b3d8c2e)) (q (w 0x2c1a5a0c403167f 0xbbc35a8a5304c6 0x15d432786550cd2 0x294e3f489b7152e) (w 0xbe43348a550fc1 0x2a5c2ba86550c9e 0x294c3f187e9136e 0x2d0e21a84aa94a7))) (q (q (w 0x13242b986d514a5 0x15b404d87f50fd6 0x10b43e7851915fa 0xfca529c7e90fde) (w 0xd842e1863d0d7a 0x28bc33486b50d62 0x2c925a2c6b90992 0x1f925a3c027025a)) (q (w 0x1b5435c8a53168a 0x1fd43f58573095e 0x146457e856d0136 0x1fa43f7842d0f9e) (w 0x1b2c2e18b1894a7 0x294c3fc868b0d62 0x146457e8573095e 0x1fa43f7842d0f9e)))) (q (q (q (w 0x170c58187f894a7 0x1fc429b85b71622 0x6043e98577085e 0x294c3f9858508d6) (w 0x1b5425787eb0992 0x26c3fa856d0ae6 0x1f3c28c8afd09ae 0x6063f487ef085a)) (q (w 0x1fbc21685191655 0x2c143f54a538fd2 0x60459581bf0f22 0x10b428c8afd0ad6) (w 0x2c163e787e90fde 0x1e4435a836113cd 0x2d145178a7f0cd2 0x13243fc8af90fca))) (q (q (w 0x2cae09281b29623 0x2c1436a8b110fd5 0x1f3c28c8afd1326 0x6043f487ef085a) (w 0x2b52582c09b0fea 0x1f3c57e8a53037e 0x264c3fc4a538302 0x10b43e78afd14a6)) (q (w 0x1f3e3f987e90fde 0x24340df84b1112d 0x29bc36c87910b86 0x1fc40be817902e6) (w 0x10d42188af90a6e 0x1fac26487d3086e 0x161423587cf0daa 0x1f9c3f68b050fe6))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc21684d70f5a 0x26c3fa81810fd2 0xd8433486b48303 0x5d458447cf8d8a) (w 0x153c44a4a538a82 0x1fd426481810a72 0x15042994ad58136 0x19ac54e4afd82e6)) (q (w 0x2cec2554a9d8cd2 0x1d3c0508a9d0c9e 0x15cc25784bd092a 0x1b543f584c915aa) (w 0x1fd43fb81811386 0x4045594a9d8136 0x2b564fd87f29567 0x1f944488aa90ee1))) (q (q (w 0x2252554c1c10376 0x14ca582c7910a82 0x1e440b98b1b0a7a 0x1fac2648b09962e) (w 0x1fd43fb87ad0fda 0x2a7654e809b1623 0xf1258dc1bf1551 0x2d160b58b3b85de)) (q (w 0x6a40d280f1022d 0x19ac5578b0e9693 0x2c3e2a787910a72 0x2c3e58784c90fd5) (w 0x1324390862d14e9 0x142454687e90fd6 0x15bc04d87f50302 0x1fd40c08b0f0cd6)))) (q (q (q (w 0x29d454647218136 0x1b543f584c90fd2 0x1fd433585090e42 0x1402390c7f70136) (w 0x16142b786d51646 0x26c3f4861d092a 0x1fac26481810a9a 0x1534368809b0fea)) (q (w 0x142439087f90302 0x1fbc5624721953a 0x10ee011843a94eb 0x10b2546c0ab0e3d) (w 0x1e4436885530aaa 0x154e3f787e902e6 0x17fa562c4c30a61 0x15fc31684c314ee))) (q (q (w 0x84c0814a778832 0x5ac0ba8a128207 0x2c8e33586c0961f 0x173c32182290d45) (w 0x2d3619a83c49697 0x2a5a5a7c5750ca1 0xf840f14b518842 0x2d561fb87e496a7)) (q (w 0x10ee254843b094d 0x29da450c62d1141 0x1fa4316857f16a2 0x2d462bf89f694ef) (w 0x10dc282801f0959 0x2d662bf85fe96af 0xca433d4b5b8c5a 0x1a925aec6a10d4e))))) (q (q (q (q (w 0x1a1c3304b5f92f6 0x120423f84a696c3 0x17c00f86e696c7 0x2d725b2c4ab094e) (w 0x1bdc2db873b0b86 0x1cee2ba87f10af6 0x2d3a5aec1bd0801 0xd045504b4f85de)) (q (w 0xd8408d865305de 0x2d9e39885789543 0x17aa5b4c11b035d 0x140a23fc48508fe) (w 0x1ba439a4aa19542 0x2d44211841896d7 0x19ac55644198fde 0x2dbe23384a896db))) (q (q (w 0x1ec14684210c55 0x18b42bf8b590c0e 0x170422a85b880f7 0x2dce0f5821c96e3) (w 0x15fc5ac848d152d 0x2dde0c283c696eb 0x4cc2834b7984da 0x15e417e89e1086a)) (q (w 0x1cc432786530a6e 0x14cc29f853b0e56 0x1fb4390844302fe 0x2c5c2f187ad0fce) (w 0x1fe43358aaf0f22 0x1fd43fb87eb0992 0x2dee2648a3c955f 0x1fd43f58aaf0fe6)))) (q (q (q (w 0x2df64ca8400955f 0x2342557caaf0fc5 0xfd25bfc2d306fa 0x14845214b8187a6) (w 0x28b44f84a438a12 0x14d4299846908da 0x2e0e26189f6945b 0x1ec20c84671589)) (q (w 0x14c423487c8958b 0x1cc44fb84c30a02 0x293c21a85750afa 0x1fbc2f18ac50fe2) (w 0x1fac3fb87e70fda 0x2abc04d84230c8a 0x182c1da8534970b 0x2e143f9821f08d6))) (q (q (w 0x134a10fc7e30ff2 0x1ec20c8477001a 0x1fdc2f1857d149e 0x108c21086450fd6) (w 0x1fb429d872b0e62 0x1fe410f853f0fce 0x1ee557809b0886 0x14dc10fc5751705)) (q (w 0x1fcc0bf846b13d6 0x2abc04d842300f6 0x1ee3fc87ef0fc6 0x2a721dac4c91535) (w 0x2c1220cc7210ac2 0x1fac26487f7162e 0x2abe09989e0953b 0x2aba143c541050d)))))) (q (q (q (q (q (w 0x14cc283853102f2 0x1fe454e8720955f 0x2a844ee47218fea 0x2ae2550c66b0a12) (w 0xbbc54e89cb0a72 0x1fac39084c90ca6 0x1fe43fa866b00f6 0x27cc4ee47218fee)) (q (w 0x24c24f9c5090a42 0x6ec0e287911122 0x12fc5484a9d8fca 0x1af454c4a918c16) (w 0x1a944f383f30f22 0x2a663fb87e506fe 0x1dc454c81c9157d 0x2a663f585090a42))) (q (q (w 0x291449cc9390fc9 0x15ac25f874f1552 0x1fe43fb89cb1532 0x2916390809b0fd6) (w 0x10041e282891561 0x2df254ccadf0786 0x2ae63f98aa98c16 0x1f9449c8a8f14ad)) (q (w 0x2b2437b857a9273 0x1fcc1f0846b0dc2 0x1fc459e8ac50d8e 0x17142e786770cea) (w 0x1dc41bf86a70d4a 0x1f9c3f685090a42 0x19143fc87f70f5a 0x1fca52bc09b0886)))) (q (q (q (w 0x19045628a8f8c16 0x12fc46388910fe2 0x1f9452b8571095e 0x2afe04d87f90fee) (w 0x2a6456fc8a10fe1 0x117c35387710b8a 0x26c284852108a6 0x190c53b88a29533)) (q (w 0x15c425789b71572 0xffc15f83611532 0x1fe43fb8abf0802 0x291429c807b0fd6) (w 0x29142ab8b1b0e42 0x26c21184210fee 0x228454747218e42 0x231c44887f10c82))) (q (q (w 0x12bc25f845b08a2 0xb4c1f848a38136 0x19dc33a8b3d06fa 0x27aa522c6c70d8a) (w 0x87e2358a9b043e 0x2a5c547c2630c55 0x293c23b85750c0e 0x87c3f98ac516f2)) (q (w 0x24e658d89389533 0x15cc3f984af1521 0x19ac26489f3145e 0x27ce3f284210ff2) (w 0x295c3b8853f14b1 0x228c2b985090a42 0x1eb43f689f30fea 0x1b543f587f90fee))))) (q (q (q (q (w 0x228e3f287210832 0x19ac4f9c4c91619 0x28bc54c87f4945f 0x1fa445185390aae) (w 0x1fac3fc87f70fde 0x108c21086d500f6 0x2c02451c7210832 0x116c22889b70b6e)) (q (w 0x2a842ba8573095e 0x1fe433584c90c9e 0x27844f54a578842 0x131426587f30aea) (w 0x1fc428188a10b6e 0x1dc421a8437024a 0x1484229845f1486 0x110c3d687ed0a12))) (q (q (w 0x10d456f87f29523 0x28425484ab08d6 0x12fc22d84510e9e 0x2a442b98a99895e) (w 0x1fe43fb8a570fea 0x1c8420c86d50fd6 0x2bc431f4a579146 0x1fc452785c50aea)) (q (w 0xafc10f87f3158a 0x14e451784010fea 0x1fbc3f488a314ae 0x1ec3f587f90fee) (w 0x106421184210daa 0x2be449c407b8e42 0x1ee3f587f700f6 0x87e3038a8f0bfd)))) (q (q (q (w 0x2a4a390c263078d 0x15e432748a38962 0x171454386429273 0x295e08d81b2945f) (w 0x272c2b78aeb0301 0x154457d8790950f 0x1fd403d8a870a72 0x10044484a879622)) (q (w 0x12bc25f8641057e 0x148452f8502951f 0x18245474a5f8a12 0x2252547c6d10ae6) (w 0x297c54785390aa2 0x1fac264807b0832 0x132458487f5150e 0x1eb43f687f50fd6))) (q (q (w 0x28bc46344198fee 0x27ec3f988a10fe2 0x12bc22d84bf08a2 0x1e4429c87f70ae2) (w 0x106404d89cb0aa2 0x1c0c102489580f6 0x1ccc1c08373024e 0x15f435385a70a0a)) (q (w 0x1fc452785c5086a 0x19143fb85e31142 0x1dc456a81278832 0x1484229845f0fd6) (w 0x1e4429c88950a12 0x106404d89cb0aa2 0xc441ab470380f6 0x231e54c809a912b))))))) (q (q (q (q (q (q (w 0x27c40be80a70369 0x27843f985eb0c1a 0x10d421b81270e76 0x1dc426284cb09fe) (w 0x114c22f8a5f1486 0x1eb43f685090a42 0x191403d86b90fee 0x1b5420c809b0886)) (q (w 0x28b2093c7030fd6 0x14e42a8879102e6 0x1fb446381270ae6 0x26c221807b0f5a) (w 0x46203dc7eb0832 0x3be0b3816901de 0x275c5018a210ee1 0x1ec58d879102e6))) (q (q (w 0x1cfa03dc7eb0fee 0x126458e41278dd2 0x1aca20cc5ff0c0e 0x1c2412b47038cd2) (w 0xe441fe473b8de6 0x16dc01e821c8fef 0xcc418d4a218b72 0xfda516c35f06ba)) (q (w 0x4b42834a2f86c2 0xbe43f144cd899a 0xe4458387e10e42 0x16dc2298a6e8fc7) (w 0x149428e842c9487 0x293e1d184028a3b 0x26b252fc0a71519 0x174c4d64a8789e6)))) (q (q (q (w 0x2a3e30f86d0951b 0x6ca548c3a30d6d 0x1b420a4c0c30292 0xd844b24a938c46) (w 0x1a341c586b292cb 0x81437287009533 0x2ae634686ce9543 0xc6255fc61d0da1)) (q (w 0x2b161e183c701fa 0x26b256ac62d0b05 0x1b1a578c42308b6 0x1f941f189310c72) (w 0x2bee25b874f0392 0x2c0637086fd04a9 0x1ad2582c30f06bd 0xc141e24b078716))) (q (q (w 0x29d42ba8a6c9613 0x2c36334868d0c9e 0x2902588cabf0859 0x109c0c04b178baa) (w 0x3945b24b1b8846 0x1ccc39584310a0e 0x11b45504b1d8e62 0x3941128025068a)) (q (w 0x10d428385a7094e 0x193c3298b1d0af2 0x29fc321863d0d76 0x14e429d85410f22) (w 0x13243d687e70fda 0x2bec3c846bb9146 0x125431e857314fe 0x2aba550c6090932))))) (q (q (q (q (w 0x1eb43f684b3093e 0x12aa24fc4c90a62 0x1b642188507003e 0xb4c16786e1167a) (w 0x1f9424f86430c7a 0x19cc07486b50fc6 0x193c32a86690ce2 0x1f9c3f685ff0aea)) (q (w 0x14cc031816b0f5a 0x18b4264853108ce 0x1aec54681811542 0x2c6c3f789ad0b86) (w 0x1fd42f1807b0ff2 0x1f8e25989e0893f 0x2a36360863d0ce2 0x2be454e850d0ee1))) (q (q (w 0x12bc25985710e46 0x12aa54ec7e70fda 0x17fc36a8a9d0356 0x943738a8d0c12) (w 0x140428385a701c6 0x127c3f88583086a 0x14cc298806308ce 0x26b42e188a30d76)) (q (w 0x1eb43f387ed0fde 0x1fe458d807b0bc6 0x1a5a031c7f50992 0x1faa24fc5dd03da) (w 0x23d455f406380c6 0x1fbc3f481810d77 0x2a762ba8a96951b 0x19a4586864f0c3e)))) (q (q (q (w 0x2a3421085d30d62 0x18c03d87e90c5a 0x1f82546c7f50992 0xe2c3b8c7710252) (w 0x2a8634686b5073a 0x187c0c085d914e9 0xd141ad4aaf8c3a 0x19a4355865305de)) (q (w 0x18121adc1f90236 0x29d429888df08ce 0xd6c36589d50a72 0x169c2648aa1155e) (w 0xe943b8435b8b86 0x2c3c3c84771872a 0x2a3c29c85510a66 0x194c177877114ea))) (q (q (w 0x2a8435886b70cd2 0x10d4283835b0992 0x132454687f10b06 0x1fac031807b0fea) (w 0xd6e3348aac80c7 0x1dc629c85411585 0x1dc454d86470d81 0x11ac3fa8ac90c7a)) (q (w 0x170c03187f30c16 0x2c6c03d87ef135a 0x10d43f546478ff2 0x188c55c8a748ee3) (w 0x29fe53f8ab4951b 0x1fd426485530a6d 0x191c03187f308d6 0x60403d8a8d0fd6)))))) (q (q (q (q (q (w 0x1fa43f7864711ea 0x154e03d85d50ba6 0x1f941f983b31425 0x16dc36a856d15f2) (w 0xbbc53f84a7085e 0x14dc329853902d6 0x1ac433484c91536 0x154c3fa86b706c2)) (q (w 0x18c2c287f308d6 0x154e3f5807b0fd2 0x129c2d186350bd5 0x154c3f885770ee2) (w 0x1fd403187f308d6 0x154e2638af480c7 0x28da323c03b139d 0x148c58947718992))) (q (q (w 0x18c03d87eb0992 0x1a0c58340638fea 0xc4413183c28fdf 0x29fe30486cc9427) (w 0x198a546c13b15b1 0xfca550c683061a 0x10d456f4aaf87ba 0x22c0684ab5885e)) (q (w 0x2a96552865e957f 0x1fac21a85a30aea 0x174c3f885c31636 0x1ec031809b1587) (w 0x2b660df85569593 0x141c29980e30dc9 0x842be89f10e62 0x12ac2d385a308da)))) (q (q (q (w 0x182c3f58435094e 0x1f9c3f6863d0c2a 0x1fe422186450f5a 0x26c2e987f10b86) (w 0x15aa3f3c07b00c6 0x2a5c36a857115b2 0x182430585750fe6 0x1fac21a86c10b46)) (q (w 0x1fa43f384b70e9e 0x1fe428f84211636 0x174c3f8845b0b86 0x19a403d80630136) (w 0xc44523474f9592 0x2a5e57c8b548fcf 0x27c428381ab0a65 0x129c255846d0156))) (q (q (w 0x182c3f987eb156a 0x1eb43f686c10c2a 0x1ac433487f90886 0x18c04d851f0e9e) (w 0x2a742d147ad80f6 0x29dc2b887f10daa 0x18d43f98a97156a 0x1b04304860b0c72)) (q (w 0x1fe421087e90fd6 0x1adc1b086b10cd2 0x18c04d851f0e9e 0x18d63d684af00f6) (w 0x1fac56b88c70ae5 0x1e4429c807b0a3e 0x1fe4031809b0a82 0x2b0c35846358c6a))))) (q (q (q (q (w 0x26c28f86350cfe 0x294a031c07b00c6 0x8f42ee407b87b2 0x18d6146826e8137) (w 0x1d3e211868b1365 0x1b323c8c68b0859 0x264c21647ad8c3e 0x1fb60bf81b48fd3)) (q (w 0x1ba23fcc66b0d89 0x18fa463c2cf05a6 0x264e1fe85c3057e 0x19e2529c39107fd) (w 0x19e239ec72b0e7a 0x4d444d4127824e 0x2a5e017805294ef 0xf2a54ec8d307fd))) (q (q (w 0x1c4417f4ab5862a 0x17541d286b69587 0x2b5e21386289593 0x140256cc4c90a05) (w 0x17143214adf8992 0x2be646683c495eb 0x2c4257dc12515b1 0x1a3435a4b0791ea)) (q (w 0x1b2e30e86ca961b 0x2bba587c6870d9d 0xa443664b1188d6 0x2c7615f83fc9627) (w 0x1acc5aac4ef0d2d 0x19dc33a8b3c96cb 0x2e0e248809496fb 0x9625c2c57f115d)))) (q (q (q (w 0xf1a5c3c6e10dfa 0x91c1504b8984ce 0x2e361bf880e9717 0xae25c7c57f0c0d) (w 0x11ac29a4b91848e 0x17342e78b3c9727 0x5dc0bd86e6972b 0x2abe1bb8aae972f)) (q (w 0xf741f983290d89 0xb0416286e09733 0x5e40be86e49737 0x153c2a5842c973b) (w 0xfca5d0c56b173f 0x78a5d1c3cd06ea 0x1eca5d2c2c1058a 0x244038013001e))) (q (q (w 0x13bc272865e974f 0x2eae05882ba9753 0x16da5d6c17f1405 0x9a41e34baf8aea) (w 0x2ece2bf8ba89763 0x1c3a272c4e509a5 0x25a415e40ed81da 0xc341e149698576)) (q (w 0x18042478476976b 0x201c5d34bb78c0e 0xb8c1cf8402974f 0x2eee1cc83fe9773) (w 0xf125dec2e10801 0x60c0d14bbf862a 0x3c40d4410f821e 0xa443684bc1834a)))))))) (q (q (q (q (q (q (q (w 0x2f1611b82209787 0x2c865ac857f1641 0x2d6618686830cc1 0xf0a5e3c20f056d) (w 0xa825e4c3c701fa 0x7e41514bcb859a 0x2a1e54386b0979b 0x127e4d6849f1365)) (q (w 0x7624d6c3350631 0xcd418b4bcf81f2 0x257a5e8c6670cbe 0xb545c04bd384f6) (w 0x2f5e10b835c97ab 0x2f660eb81d50579 0x16dc2e082370439 0x2f761e883f497b7))) (q (q (w 0x18d630386350bfd 0x7f610081fd12bd 0x194a5efc2cd0ea5 0x170c31f4be185f2) (w 0x253443b4be38d6e 0x2f9e17c834697cb 0x28ca5f4c3350d99 0x28c1514beb8596)) (q (w 0xd401b85c097db 0x2fc633586a297df 0xbc617883d5076d 0x257a5f9c295001d) (w 0x194203ec07d00fe 0x1874366407f8aee 0x2fde33f8aa497eb 0x1eb44ae4bf99752)))) (q (q (q (w 0x275435883310b26 0x104c0808bf90d6a 0x2fe633f86610cbe 0x123e300848f0c0d) (w 0x2a925fdc0a30365 0x12dc3214bfd9752 0x300605681b297ff 0x7fc1514c038246)) (q (w 0x301e16583f4980b 0x6c2604c1350a05 0x2b451d4c0b8132 0x303e05684a8981b) (w 0x181c1e3807708ed 0xcc44ae8263091e 0x40435a88dd13aa 0x1ac42c984130cc2))) (q (q (w 0x2f6a608c65f17fa 0x304e23b8005087e 0x5ac60aca0900c5 0x18bc46e83c7182f) (w 0xcc44ae88dd04c6 0x104c08089d50d6a 0x1ac42c986610cbe 0x12b25fecc1117fa)) (q (w 0xf4c1db4c11886a 0x954372870a9833 0x1d9416f88369837 0x3c0048738983b) (w 0xb5c0044c1f90e6 0xb5c4ae4c2185b6 0x243db4c2385b6 0x882612c81d001e))))) (q (q (q (q (w 0x309e15c82b50c62 0x240eb81d5056d 0x2c7a614c1f7001e 0x2c7e15c82b700de) (w 0x2c7a612c0131849 0x4c6144c2b9792 0x30ae61583c69853 0x12dc4cd4c2d84b6)) (q (w 0x1b342798694985f 0x1eea619c6d11863 0x20c4004800f0026 0x85409d835e986b) (w 0x198427488d2986f 0x30ee28481629873 0x170261ecb71087d 0x10d44164c3f8afe))) (q (q (w 0x15fc2dc4c419066 0x311607f86629887 0x311e11c8233056d 0x30c630f8c31151d) (w 0x1a52624c4e709a5 0x1264314498d931a 0x313636786cd1897 0xa343144c4f91be)) (q (w 0xaf412f896898a3 0x315630f860098a7 0xf1a62bc62f04be 0x18bc36b4c5984b6) (w 0x317619883c298b7 0x317e11c82330569 0xd7a349c98d0d25 0x1e3c330498d83aa)))) (q (q (q (w 0x1ba4399857a98c3 0x319623584a698c7 0x309a633c46b0951 0x18bc5db4c2798be) (w 0x31a631685be98bf 0x1d92635c66b1109 0x2022636c7690cd6 0x125c04b4c6f8aee)) (q (w 0xf1a638c0d101b2 0xc344554c738512 0x11b423489f098eb 0x1b341348c4a98ef) (w 0xce462e8c4b8d9e 0x317e1348c5e98f3 0xffa39bc62f0e6d 0x9a43034c7b98ba))) (q (q (w 0x2b1e3348ac698fb 0x31fe21084230aad 0xe842014c819396 0x31166228bbe9907) (w 0x321629c85090ad9 0xaea63ccc7907fd 0x2eaa643cbef0432 0x12fc216420d841a)) (q (w 0xe415d4c89897a 0x323636a8c8b8066 0x323e1ae8357179e 0x1acc35a845f1505) (w 0x13bc2118a849923 0x2a9a542cc910d2e 0xa0411483270902 0x18fc36186c10c7a)))))) (q (q (q (q (q (w 0x324e1538356954f 0xf125d7c42f175d 0x325619a8a0100ea 0x1b541468291056d) (w 0xaec0388272992f 0x8cc0f58c471933 0x171431f4c9b8472 0x327e32c8582993b)) (q (w 0x256a650c04d02c5 0xff2651cc5d1562 0x93c2f64ca58742 0x90422f85e0994f) (w 0x114c4504ca98d5e 0x17542dc445388be 0x10fc00384d29957 0x32be61c8358995b))) (q (q (w 0xc5a574c51315d1 0xd3c35b4cb186ba 0x10b2659c5d316e2 0x1ac04b4cb58ba6) (w 0x115c06c80d5037a 0xe441ab4cb78842 0x209428987749973 0x203c28987729977)) (q (w 0x28762648a1c997b 0x1d0a65fc45b0bc1 0x1ada660c76f0a26 0xe342014cc38722) (w 0x169a663c2db198b 0x109c2604cc9886a 0x11ac4444ccb8846 0x333e19a8356999b)))) (q (q (q (w 0x4f2495c6311255 0x1d343334cd1842a 0x335616b83fc99a7 0xc6a66bc071056d) (w 0x33661ae835701f2 0x1b4a66dc4af0ad5 0x337621385490c52 0x25266bccd70575)) (q (w 0x6a436880690936 0x8dc15d4cdf8346 0xb543204ce1847a 0x33961d1892499c7) (w 0x16443a6820f1851 0xf1c1338bce99cf 0x18c436b4ce9878a 0x33b61d183fe99d7))) (q (q (w 0x6d2677c06d012d 0xb40294cf1815a 0x33d6088816899e7 0x1e3a2c2c4150b09) (w 0xa44396478f882a 0x2e0e0368b828e5b 0x246a541c5931505 0x6e45dd491b8c5e)) (q (w 0x2ee60e18bb899ef 0x2572676c1b919d9 0x18c45e3495d8026 0x1efe2c887be978f) (w 0x27da618c1f11861 0x10ac3a749439286 0x1cf62c7873c8e9f 0x31e24fbc1cf1835))))) (q (q (q (q (w 0x25346484c1b83e2 0x2cf62c68b3c98f3 0x2df25cac58b1729 0x7340fe4b7d8b1a) (w 0x2d400280b683fb 0x4fc0038140816b 0x180403c8476816f 0x7dc4ae413f8bfe)) (q (w 0x257618a8c448283 0x2dd2590c62d1641 0x18b45c24b758c5a 0x31164aa83fc970b) (w 0x1982612c81d1849 0x28b2648c4e90d32 0xe6c1ff4cf9842a 0x15fc514843e99f7))) (q (q (w 0x15dc2d24a299142 0xf42d88bc499fb 0x2f1601482048b63 0x9ca67fc38707f9) (w 0x340615b8cd7051a 0x1eea681ccff1851 0x11da682c011002a 0x165409f4d078916)) (q (w 0x1644685c4291a13 0xc6c00389449a1b 0x344621a88829a1f 0x344e66b80b30575) (w 0x199a68ac03306b9 0x9740f34d1781fe 0x34141848313186a 0x16e45b885e09a0b)))) (q (q (q (w 0x170c21789289a33 0x1bc438a83829a37 0x1c5629c8b368707 0x2cde44185c5111d) (w 0x174268ec6ff0409 0x13dc08b4b6b96d6 0x34862a886ce9a3f 0x348e359833506b1)) (q (w 0x18aa692c30906ad 0x222a693c601091e 0x221a694c87f0b8a 0x2872695c87d0b8a) (w 0x4c5ec4d2d8a72 0x7dc610800f1a5f 0x1cba698c2d705b6 0xb5c610800f0026))) (q (q (w 0x21ac419838705b6 0x3c00987429843 0xe44699c8770012 0x34d611c82d7070e) (w 0x26aa61ecc3d0b81 0x219a4d5c46708d6 0x34e64318d378cd6 0xf1269dc0f7030d)) (q (w 0x2ac41e24d3d81ee 0x34fe0f8894b1563 0x193a6a0c3111871 0xa341e14d438992) (w 0x351e2e28bfe9a8b 0x225225dc4bb1679 0x21ea3f3c7e70462 0x352643b88730cd6))))))) (q (q (q (q (q (q (w 0x1d0c476866b183d 0x3524004800f0026 0xad41a783c29a93 0x3c00981da9a97) (w 0x5026a6c5910012 0x4c0ea4d4f860a 0x354e0fb800f1aa3 0x1c7a6aac4b70ec9)) (q (w 0xa9c1fe4d578c1a 0x9ec5804d599296 0x1c6637a87189ab7 0x20346aec66b101d) (w 0x358616d83fc9abf 0x1dc0c34d638742 0x200a6b2cbc9078e 0x246c4054d67997a))) (q (q (w 0x30aa6b4c6090c16 0x87a6b5c2690c5e 0x35b620a8411083a 0x5b60b7816d0dcd) (w 0x18163018ad50c09 0xd6256ac1830781 0x35be18888950072 0xe41088d4f06b1)) (q (w 0x35ce19c86609ae3 0x61a6bac51315b1 0x2b5c34a4d778aa2 0xce456bcc4d1866) (w 0x35ee30386289af3 0x1ada68ac0351a29 0x1a5a6bec45b08b2 0xaf26bfc311060a)))) (q (q (q (w 0x3dc1ac4d81842a 0x361618783cb1b07 0x30ca6c3c62f0c0d 0x18026c4cad70522) (w 0x34726c5cd270522 0x1c0c3284d8d8de2 0x364610b83569b1f 0xd641ae82131a9d)) (q (w 0x36561098c3c9b27 0x2b1e2998ac70d89 0x16a25b2cb651985 0x2d5435b4cc3886a) (w 0x143c3504d978d66 0x100a6cccb3d172a 0x36761cf8d9b838e 0xd226cfc2171879))) (q (q (w 0xe546a64da185f2 0x4c3b74da38716 0x1e040048781001e 0x369e36a8c869b4b) (w 0x4c00780090e89 0x82c1ae4da990de 0x96c5e44dab8726 0x4c00481d69b5b)) (q (w 0xe346a68c909b5f 0x19fc3594db18722 0x4d4091877c9b67 0x68c03480949b6b) (w 0x5cc3ca4db78352 0x1dd409288189b73 0x1dcc09288029b77 0x319c4054dbd9b6a))))) (q (q (q (q (w 0x370600780169b7f 0x3c00980090e5d 0x4c60f4dc390d6 0x371604f8c04983f) (w 0x6326e3c0ad1191 0x12b26e4c011002a 0x373621a8dcb815a 0x2f4a6e7c1350695)) (q (w 0x3746151829f00ba 0x2d826e9c17115fd 0x98c62a4dd5861a 0x375e05682a298ab) (w 0xd326ecc36b07e5 0x18412b42f785ee 0x18aa6edc3b70772 0x34f40ea4ddd8936))) (q (q (w 0xd5c1ac8039192a 0x375a64ac3350672 0x46c6004ddf857e 0x378e05687ec9bc3) (w 0xee25f0c4c917c1 0x164c3584de582e2 0x19c5f94de78b2e 0x11ac43e407180e2)) (q (w 0x2fce25584a9086a 0x329a6f4c23905c9 0x3418b4deb8c16 0x34c11d82e49bdb) (w 0xb7c2004def81ae 0xada6f9c1c91be3 0x250a6fac3c3069e 0x37de20a8413083e)))) (q (q (q (w 0x198a6fcc2611179 0x13bc2934dfb8622 0x149e0f889a889df 0xf444338d210f39) (w 0x36f40d749a987a6 0x325e10b8c969a43 0x6c26fec5390349 0x38060bf8dff813e)) (q (w 0x1cfa565c3dd1595 0x2acc2694e03918e 0xb6416e87c49c0b 0xca470186789c0f) (w 0x16dc2288a6e9c07 0xa8401082089c13 0x941034e0b853e 0x16e46708d189c1b))) (q (q (w 0xdc41b386e89c1f 0xdc610587c486cf 0x23aa708c2670785 0x1af431f4e138306) (w 0x2dc42164e158d46 0x1b8437c8e0a9c2f 0x386e0ff85a49c33 0x171450f8bc50b49)) (q (w 0x387613582b8978b 0x2dc42e08bef087d 0x388610a82ba9c3f 0xfca711c17b0db1) (w 0x148c35a4e25920a 0x20b41e98e249c4f 0x32ae1078caa9c4b 0x29ea714c62f0afe)))))) (q (q (q (q (q (w 0x38ae123882d07a6 0x2062716c60b0bd9 0xcfc6ed4e2b9c56 0x1bcc2ba87090b4a) (w 0x1b0c30486170c02 0x170c1b1836907a6 0x148c35a86b70cd2 0x23841b0836b0efa)) (q (w 0xa5c3e1885b10be 0x2ff219fc8610c5e 0x247c2bf86090db6 0xf4c4018e25067e) (w 0x20b219fc861105a 0x1c246ed46db91c2 0x30645c082790de6 0xd8c1e987c310b6))) (q (q (w 0xbe441686db06d2 0xa5c19f880310c6 0x1b6e16a875a867f 0x15c42b6854b1911) (w 0x1c2656e89f90de7 0x1ad46edc6691665 0x24141b5877d0a46 0xf4c40188e106c2)) (q (w 0xee219fc33f105a 0x38be1e98e2582fe 0xcfe40c8e2b067d 0xd061dc8341035d) (w 0x134a715c2d517fd 0xd32718c66709d2 0x179c29a4e3383f2 0x37cc3ad4e358d8e)))) (q (q (q (w 0x376c4304e379406 0x376e41f862f18c2 0x6c41dd80991721 0x38e61cf87c49723) (w 0xaea71dc1b90801 0x376c36b4e3d8132 0x38fe6de81b29bb7 0x1d6c3e280a119ee)) (q (w 0x390616d82df05ae 0x2d760508b5d0eb5 0x6ca721cc99178d 0x390471d8dbd16ba) (w 0xcfc40c81710f3a 0xb7c501875a9c8b 0x376c36a8e451722 0x6c26edc819067e))) (q (q (w 0x39145aece4116ba 0x20641ec879d067e 0x7042004ddb9bb6 0xb6c16b87c49c8b) (w 0x1e7271dce3b19ee 0x5fc71283d916ba 0xad25aec80305f2 0xff2723c09903f2)) (q (w 0x2d744314e49822a 0x7041ff4b5d9032 0xcfc6ed8b5c9c97 0x1a0c1cd86b496bb) (w 0x200c6ec877c9bb7 0x393e64485709c9b 0xad2728c1310db1 0xd3412381f91c82))))) (q (q (q (q (w 0x200c0d98099076e 0x195c3ce8e3b1b7a 0x20645ae82ef067e 0x6f408a84029c83) (w 0x257a729c80305be 0xdbc02d809d02ee 0xf541a481b3035e 0x394c3ad8e4107ae)) (q (w 0x38ec6de877d1006 0x2d7417786570f3a 0x20f442d87c31032 0xcc43e2433f867e) (w 0x10041ff82db05ae 0x1b3c24c851c86df 0x241433f86b508e6 0xafc28ec3f706c2))) (q (q (w 0xcfc433883f10ba 0xb5428e4b5d905a 0x20fc42e81b70eb6 0x147619f8867105a) (w 0x50a720c90507ed 0x394e0b381690212 0x18c472ac99f10bd 0x6945e08b1f1caf)) (q (w 0x396641f828d0526 0x217c107857f16e1 0x217430e842d133e 0x14242b94e5b907e) (w 0x396c31484950d4a 0x219472c87c50d0a 0x1a1c36886690cfe 0x395c19f88670d9e)))) (q (q (q (w 0x19a433f8865120a 0x154419f88670d9e 0xcfc433851d16ba 0x395e16a83f48a3b) (w 0x267a72cc1711721 0x217c3348865120a 0x1e3c3188c61123a 0x1e741e88b5d1cb2)) (q (w 0x219c40c883f0a3a 0xd2219fc82d067e 0x393428ec1af0766 0x1df46de880306d6) (w 0xcfe40c882d067e 0x19f25aecb0f0f89 0x17436c44db89b6 0x23141de812b0262))) (q (q (w 0x217a630c17f1136 0x39362bb86d70c62 0xbbc17c833f10c5 0x1b8219fc8031032) (w 0x216c41e836918c2 0x396641688030f86 0x20f463082d30dc1 0x39641fb87c310b6)) (w 0x200c71283cf079a 0xcfe40c833f105a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(49,1425454),(56,71335035883305434088595595),(61,68727194738717),(62,16616688715103144019930474951534026758),(63,522480785875066930),(77,128108541313201),(90,11678122127),(91,12215058583),(118,282280555164959807612756787240),(119,534854176828936409132123234440),(129,1040432130579177622),(135,8117409665079062012051),(138,101708516966422),(143,2028456387322212241855093596676102),(147,2434178864865468816020628893401122),(159,1071986469458690252),(160,1026919683100868776),(164,3283880759480446754830),(182,15089733908563463725062),(192,112163609231406),(196,12483526811),(197,125903880405126),(229,80273610948643),(234,873790146729820294),(235,873792345753075846),(236,873796743799586950),(237,124804368777350),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(254,2089335797133173826439968242941962),(258,10846928735012546469894),(259,10847144907794660253702),(260,10847144912192706764806),(262,8781442908838773792903),(270,819750800968704134),(271,76171108344370894690926779),(272,1035927981128999046),(296,2170465435547780508135207559380998),(298,10994520702001000833034),(299,10994736874783114616842),(300,10994736881380184383498),(306,1171478),(311,837765199746654346),(312,1053937981860438154),(313,1053944578930204810),(314,1053944579064422538),(323,309521583517061521460642988061),(355,66527701622825),(372,105564995960976),(373,8634112159971199967296),(376,562982392705753130),(379,265742617134940179),(383,11289668611578937106450),(384,11289920813158069854226),(385,11289920815357093109778),(395,837769598330101906),(396,1089971177462849682),(397,1089973376486105234),(415,864793395251765334),(416,270248417060904986),(429,134698563887196),(435,123617129618052973334986786),(439,869293146118553686),(440,6752319075129434103894),(449,2028399433919380983149711151349784),(450,614054529363309102598229131288),(469,9150454355355659141272),(474,63229099999319),(495,139104933011676),(514,80273610948675),(524,9298230999068712870090),(541,12027736550504988753992),(542,15436677319),(543,13423403142),(544,15436669062),(551,58830785011792),(553,1094503917571219657),(569,139104933011692),(570,15705145547),(571,13691871370),(572,15705137290),(575,58830449516621),(579,1269782),(583,1071985919098724522),(591,623997044361362754163825082568),(605,2535571096775453897606653429432337),(614,63227757641747),(616,12470512451469814947858),(617,14228807826),(618,16242073746),(621,13724936103172250427444),(626,14564352146),(628,133605831123122),(630,122060086575264),(631,1117027412326547608),(654,274752016621166614),(659,1116998273120706712),(681,34760307036575336273035270),(700,194620672491619),(701,194621209362531),(702,194621209395299),(704,8597223194669492920498),(705,16242229475),(706,16242262243),(718,486445391249014823),(728,128106460790951),(744,13282196222757367775272),(749,136355080093896),(750,128108541313192),(751,136355079839911),(752,136355079848104),(761,6174687291),(763,56630755123222),(770,1090000867967975594),(781,2515288693821595256373964144181282),(786,138554371817676),(787,138554371817644),(788,130307833036972),(789,138554371571884),(794,71939757254709658328088714),(803,14564253847),(811,68723436568605),(828,13724918087124272185396),(829,13724936101522781667380),(830,13724936103172250435636),(836,128101225758808),(841,1117027414004564148),(842,1117027414004367540),(843,1135041812513849524),(844,1135043461982617780),(861,9335110972567549706434),(869,1139544861915709645),(876,14351864145614343323654),(877,79170609094705),(878,14499438098204019736582),(879,14647012050793696149510),(880,14315123789751604543522),(881,2312442300355490579888528234397714),(882,14942159955973048975366),(883,15089733908562725388294),(884,15089887040847405711394),(886,2269453),(888,14499591230488700059682),(889,68916963045286772877795473),(890,14794739135668052885538),(891,3187043),(892,3186983),(893,1004405532986228875),(894,3186987),(897,136904768422005),(898,3219755),(899,3285347),(900,68916962946188889176613009),(902,3350827),(903,282280554095039643588122443794),(906,122056528863313),(908,11695686131284848214050),(909,3350845),(910,80273610948709),(911,2028448957264014187361744988487686),(912,129205167038618),(913,15052993570294320398402),(917,14942313105852063088706),(918,130307833077937),(919,1035908187906162790),(923,1058448728514674830),(924,1089951383434608754),(925,2150183021712667094620374800023562),(926,297140974714950986839901093940),(928,702641815480746012),(929,1116972981198831736),(930,1053922586415644778),(934,15705358563),(935,1139547610359202005),(951,684627416971264024),(952,63228831531095),(967,16040878255),(968,76473745672681269380055234),(982,139104597401773),(983,1139540463399272642),(985,819735405792378934),(987,837749804301860922),(989,864771402066083904),(991,8929296118144344219787),(992,837771247530205330),(994,98967590600790),(996,122408203798455938494070850),(997,98410317701146),(999,9187451394952519974969),(1001,47834259341382),(1003,4464634540573453688881),(1005,4612231017761222754369),(1007,1135006073687965820),(1009,30226244908202916357226502),(1011,73450729886136926427553966),(1012,76473745596115677668245698),(1014,3959603214),(1015,1121529912375042229),(1019,136902151168176),(1020,563016481593065532),(1096,105564794388529),(1097,6980165667),(1098,1094477526137757862),(1099,864786795631280208),(1100,26391433527313),(1101,483350),(1102,12550815771),(1103,4362534929),(1104,1094503917638443206),(1105,8389460045),(1106,66528238952536),(1107,126456320278555),(1108,100617260703894),(1109,129205167079599),(1110,100615380738099),(1111,74962182506742967994745030),(1112,463901001410535466),(1113,12550619179),(1114,12549709851),(1115,102807558807566),(1116,828762948495417479),(1117,12550750235),(1118,133603213631658),(1119,4362534959),(1120,101167352135703),(1121,130857723322563),(1122,483342),(1123,15089887047994768236578),(1124,481917598943272974),(1125,544984488548442160),(1126,8965991420966902775942),(1127,544971292731129894),(1128,562985691509096496),(1129,1135043461982617785),(1130,563016481123033141),(1131,109962371203209),(1132,66527366414392),(1133,3691192334),(1134,837771247731761298),(1135,139104596893867),(1136,68723839295544),(1137,8781695141208057634991),(1138,136904768422041),(1139,1139547611231568050),(1140,100616656593031),(1141,80273610948694),(1142,1134987379708313724),(1143,106115154313369),(1144,10884029409635961733186),(1145,2028448957264014187371642338213922),(1146,1139536064882999490),(1147,8966185102141239550135),(1148,1139531664957218976),(1149,8781690611216795689130),(1150,2072805),(1151,16980418780),(1152,8781442908839042203787),(1153,106114617548960),(1154,1116998272918667321),(1155,1040432131183337622),(1156,9187573042176412975271),(1157,783706608773414958),(1158,14315123807345938333762),(1159,9334921798841869369497),(1160,7121285487298574753916),(1161,589318098502007870482451636358),(1162,1139547611231617208),(1163,12550815883),(1164,8781708627814328426662),(1165,1062978718233223343),(1166,1139547611231699122),(1167,1094504467595583658),(1168,1094503917571162290),(1169,1139547611231748312),(1170,12953518233),(1171,12953510041),(1172,1044962120432017583),(1173,1040432130981970062),(1174,1089997560506671187),(1175,1134992872366907451),(1176,68723839205405),(1177,8486340029205837258813),(1178,8929061886975671803965),(1179,1089976668779077696),(1180,13060817284972170494034),(1181,130857387450534),(1182,66527366266918),(1183,121508115734677),(1184,116560246309013),(1185,9298276039463033012434),(1186,1035923583082487942),(1187,8781519474430888452238),(1188,1035930179346415643),(1189,102816619602090),(1190,16711983288),(1191,1035923583082487945),(1192,138554371612844),(1193,481918149437284378),(1194,1116994424628682904),(1195,35737886384145),(1196,6494024117452704669832),(1197,102816753819802),(1198,134156727574675),(1199,2028404384168011861222355525255174),(1200,481917598876090382),(1201,9150639008432972570679),(1202,824250001340702771),(1203,563016481592983602),(1204,71939720181062681064751242),(1205,1116976274834137143),(1206,9150422825756194070571),(1207,463901001343385614),(1208,5838954521),(1209,1071985919098314891),(1210,1071985919097937963),(1211,1071985919098216587),(1212,66524816007216),(1213,16980344949),(1214,1116999922856960055),(1215,237585),(1216,1117027414004408500),(1217,30790016974873),(1218,139102986346675),(1219,1071952929991499918),(1220,517946946456313882),(1221,486447588594638895),(1222,58639654561363699512197254),(1223,134698295296056),(1224,128100017651782),(1225,128106058154092),(1226,11879153744),(1227,68726658138172),(1228,9150449786876590481433),(1229,68726658039856),(1230,7084252354570109820987),(1231,66528238952504),(1232,8412710712439907877058),(1233,864790646137094288),(1234,9039931536143424225474),(1235,1121521666105114818),(1236,1098925592440971323),(1237,8781713134162331394112),(1238,1103514961828012178),(1239,544999332425170969),(1240,136903694680169),(1241,9187577553475574890696),(1242,1121515066820534441),(1243,1135037412252590240),(1244,69519986937908557633470598),(1245,8486326530506415587462),(1246,16616688732438838669006218255830958086),(1247,9298280542513307254996),(1248,1094477526070509718),(1249,122060287877280),(1250,1117014767137194136),(1251,8389484642),(1252,106115154387104),(1253,122060556279968),(1254,85767678812187),(1255,14564253830),(1256,133603213631642),(1257,133605831188693),(1258,136905573990569),(1259,5838684185),(1260,1094498968359362743),(1261,828762948898046099),(1262,563016481593032760),(1263,63228093325338),(1264,30226244881179669325561862),(1265,1071983718934585510),(1266,1099011915513651410),(1267,68723839270941),(1268,122060287942813),(1269,68726658187338),(1270,106115221397657),(1271,6174621755),(1272,247614305056154502556540813318),(1273,842236909710966871),(1274,134698295418968),(1275,163425616307353245215308726278),(1276,1026940025743884441),(1277,7181402141),(1278,7181451306),(1279,571997214079711165617330774162),(1280,134702725243050),(1281,213009),(1282,3959660566),(1283,515043509127709532471063355532),(1284,385050),(1285,1099011914909311159),(1286,5838921754),(1287,98410049232918),(1288,8781717661405217898669),(1289,1094503914618151085),(1290,237590),(1291,10402586679),(1292,180241),(1293,48384350666807),(1294,517964540521439261),(1295,66527366496326),(1296,71939646596776408078729384),(1297,109413756493959),(1298,1035925232752582790),(1299,122610110701752),(1300,8966189605742343676104),(1301,66527366496343),(1302,8929061901822569136274),(1303,12415672368),(1304,7181320218),(1305,35737819283481),(1306,999917878491947153),(1307,56630755123282),(1308,101167352135815),(1309,5838921742),(1310,7181320251),(1311,10133651470),(1312,1121523865061089449),(1313,8781695141208057913538),(1314,2535600812172505880590685340925986),(1315,8486331036855090659496),(1316,3959832618),(1317,95667175825457),(1318,9187451419145869819984),(1319,1121502421899804825),(1320,130307027828941),(1321,136902151168160),(1322,1121530462130938039),(1323,1237006),(1324,3689745179342975287321),(1325,35738087784477),(1326,14026637416),(1327,247613398103517356855681761295),(1328,824256049930616982),(1329,869295345343209638),(1330,7248150545),(1331,950360688727310483),(1332,1071985919098437707),(1333,71939609680746622754275463),(1334,9187550532427432263849),(1335,8781695141208057774274),(1336,8781695141208057634985),(1337,1121529913046130869),(1338,810743601982406702),(1339,5838954551),(1340,15772475614),(1341,4027015210),(1342,47832514355250),(1343,16980541549),(1344,5369282577),(1345,128108541313191),(1346,623997044361362754161677336743),(1347,76171514204269013838307544),(1348,12953321529),(1349,1121529911972389045),(1350,1040432681274515591),(1351,139103993299117),(1352,1121523865061171353),(1353,139102986543277),(1354,63228093325341),(1355,900812295659192457),(1356,1139547610493149365),(1357,7181402194),(1358,9298276040561604960416),(1359,1237051),(1360,1121529911972421813),(1361,7181402171),(1362,134156727894228),(1363,20771540461079818354592964227447070754),(1364,869282697402212432),(1365,1121531013027602608),(1366,68727262240860),(1367,68727597441077),(1368,8633918497494601662635),(1369,1035943925054292115),(1370,1094477525197996179),(1371,842270997323333770),(1372,139104932823221),(1373,11326598117525976858630),(1374,5838675985),(1375,53199119357155448965939336),(1376,5838921757),(1377,14757656497436332810258),(1378,1089973926376145066),(1379,8965919329282165276698),(1380,1121523315305160857),(1381,123617277192009961460531234),(1382,50582501416989),(1383,68726724976669),(1384,8389484573),(1385,2028456387322249135360833805762570),(1386,842270998262947987),(1387,9335169527061232910508),(1388,63227824889878),(1389,262474119589653374185372729350),(1390,122059549286545),(1391,63227824889926),(1392,1053937981860438159),(1393,3689745179342975287318),(1394,30226355597677859222863887),(1395,2312442300053332916468614301057042),(1396,544999332425162777),(1397,139102986576077),(1398,4966195214),(1399,606225),(1400,76171514204266814009647305),(1401,145657470096019569166547312004427082432546),(1402,66527366348848),(1403,5838708761),(1404,8965991420965225054342),(1405,63227824889881),(1406,8389279773),(1407,3691200537),(1408,2028384577127457100133599765872650),(1409,68726658236496),(1410,842273746773524627),(1411,9335110972568019468482),(1412,102816619602074),(1413,98414076256338),(1414,1139547609419415733),(1415,139104530170037),(1416,876561),(1417,139104596926637),(1418,66526292623385),(1419,1121523315305275561),(1420,15905652816),(1421,14295613486),(1422,12953518129),(1423,71938244396500788295458962),(1424,9298253517067185127626),(1425,563016481593196636),(1426,247614305093043486554576797702),(1427,30226355602178159979806738),(1428,237582),(1429,5838675982),(1430,1745010705),(1431,116004383023126),(1432,65288746488181016082055303),(1433,68727262240828),(1434,1269777),(1435,1135043460975263849),(1436,3959660561),(1437,12550619187),(1438,309517956149306867213540851746),(1439,11879120976),(1440,869295893890531408),(1441,56630687957006),(1442,12549775387),(1443,30226355602178159979806743),(1444,66498742309027761852973196),(1445,66528238764073),(1446,134702725243034),(1447,124806583189619),(1448,623996742166823858302160109778),(1449,1000293334364091801536485982242),(1450,1135041812513890484),(1451,48384350699527),(1452,1121529913046163637),(1453,1094504467595583690),(1454,9335146996964307304534),(1455,1139531660124684344),(1456,1139544311555596466),(1457,6241755206),(1458,623997044361371742119478616244),(1459,222108463186019),(1460,1237018),(1461,2434149150677748454006948261855266),(1462,563016481593188444),(1463,13623754766),(1464,1071983720075436198),(1465,819750801304248454),(1466,8966180598543021744322),(1467,102815746990219),(1468,129205166907531),(1469,63229099958331),(1470,309521584144417456451582492706),(1471,563016478237351977),(1472,68723839295536),(1473,111611974123661),(1474,74962366992199753001402566),(1475,2150183023526277184971203076702218),(1476,102816082509963),(1477,94011465785358),(1478,9150404751430072582169),(1479,8966189605742276329642),(1480,8781442908831458222106),(1481,7181402138),(1482,309521583849251543470790049826),(1483,15089733922307694616582),(1484,68725651284021),(1485,117269494144196338226946082),(1486,1823994135250690054),(1487,1026942224498704541),(1488,68916963045294472143847581),(1489,35738087759897),(1490,122105197422654854925770786),(1491,819754099772031030),(1492,133605831155925),(1493,8781442908838572466311),(1494,483345),(1495,1071984270165958727),(1496,129205167055002),(1497,1094503917571219669),(1498,133603213615274),(1499,1071985919098437770),(1500,106114214731921),(1501,106115020095641),(1502,106114483224721),(1503,133603213394067),(1504,990879889489027212),(1505,139102986313901),(1506,88860512317665723365572648),(1507,1040428282691272873),(1508,12550750355),(1509,25841341964302),(1510,91812442529806),(1511,873796744135131270),(1512,8966135548799832473746),(1513,16616688737389691836617105506075492358),(1514,68723839295505),(1515,1040432681274695830),(1516,71938244391981243870298246),(1517,71939609680754869359984774),(1518,35738087718941),(1519,837748699420827695),(1520,522480784532529207),(1521,1121515066819969072),(1522,15369437304),(1523,517946396499173414),(1524,139104060088499),(1525,35737819275289),(1526,26391433494545),(1527,1071983720074961031),(1528,563016481593163832),(1529,1053968762481016846),(1530,139104597401805),(1531,1139547611231699156),(1532,1139547611231772898),(1533,3154296849),(1534,9187577560622870315190),(1535,6979715089),(1536,385046),(1537,3691372569),(1538,463901001410535438),(1539,4362567727),(1540,48384350765111),(1541,1171482),(1542,5838921775),(1543,5369315375),(1544,56630687907854),(1545,589329282504770922941376807086),(1546,1425434),(1547,1425563),(1548,562985691509047338),(1549,9334921798841600958624),(1550,8929021365024385925136),(1551,8929251051358054056050),(1552,69520060747404500412448832),(1553,564559297937638673671957897362),(1554,837768498281513018),(1555,55919534564749182701256838),(1556,71939498793112749145948328),(1557,8781523980229606236330),(1558,8781523980229606236333),(1559,68726657777681),(1560,1139547061408850093),(1561,1139547061408858292),(1562,864790096045736000),(1563,824256600088977543),(1564,9298276039463032791218),(1565,5903647236803349512281),(1566,1071983720075149446),(1567,8966189605742276296870),(1568,126456722677824),(1569,8966189605742343676070),(1570,9150454355355390812312),(1571,1071958427885191337),(1572,14832787602),(1573,9335151482422194176171),(1574,139104597393580),(1575,139104597393579),(1576,130307833036971),(1577,71937949244090909535092874),(1578,9335124487216131694765),(1579,1139539913509036205),(1580,102816082665626),(1581,15772401839),(1582,102816753819818),(1583,1058470169796796554),(1585,282281160255261575416230772770),(1586,7181303878),(1587,7181303822),(1588,1058473471284658342),(1589,8929278042715825545322),(1590,9298248963432396005392),(1591,8486321992267675230262),(1592,435806883542358030672054009992),(1593,102816216883354),(1594,1094503914618134703),(1595,30226355597674560419545094),(1596,1121530463070388391),(1597,869297544567799968),(1598,8781708649256550097071),(1599,138553297805468),(1600,1135029165378240668),(1601,1121502421899878560),(1602,122056528863321),(1603,8781690634856295686279),(1604,1026937277300359313),(1605,1071953480082710663),(1606,1004399485672153223),(1607,552179897212756986745675104394),(1608,9298276039463032750258),(1609,6789226075725338370219),(1610,1103488573884522677),(1611,8744797145060078903469),(1612,589330187723269991831885406374),(1613,8781704123665549222057),(1614,66527702081584),(1615,134705611301043),(1616,65289410570967669760229521),(1617,8633918501343362138284),(1618,136902151110825),(1619,486447590205251631),(1620,15638143161),(1621,9187550532427431927977),(1622,116562394153159),(1623,76171477315281164491440278),(1624,56221839824645732097507474),(1625,616566079173800141666003640499),(1626,75264229494205887253414082),(1627,4219238909606520932819894937985166),(1628,1121502422369714342),(1629,9150422813659485626426),(1630,9150404799260976144438),(1631,136355079921832),(1632,74959009283906837427200087),(1633,56631426211878),(1634,869295345208991904),(1635,869295345141883040),(1636,57181517570086),(1637,14295900304),(1638,138554169589835),(1639,1103483076057931942),(1640,6752296552731908432018),(1641,1094503367748239538),(1642,106115221545133),(1643,1071953480082833547),(1644,8929061902373466046630),(1645,122060556402769),(1646,1139544861848543404),(1647,76472675432724834878128272),(1648,1071984816164249742),(1649,59378997141521),(1650,16711688345),(1651,589330189235921020824535269543),(1652,7158178969947227742342),(1653,15503966383),(1654,136902150955161),(1655,918845935957803149),(1656,3154329622),(1657,900812294585450633),(1658,65288783476248604570755208),(1659,106115020071065),(1660,73146875099735434166681735),(1661,136902151151776),(1662,517972787999858726),(1663,106115154485424),(1664,71939831077705953421156518),(1665,589328374592826512667405811880),(1666,4929100957977402469016370397888576),(1667,14027415690),(1668,1071985919300223180),(1669,130857656164578),(1670,15973834981),(1671,599232499111751435999570624679),(1672,1135033558256771143),(1673,8781442908838572458118),(1674,101167351849095),(1675,1094498966211616915),(1676,9150657044280012767398),(1677,1040432130981437511),(1678,14462490573459618586630),(1679,1103480874954039442),(1680,12215058458),(1681,9187523484988258820246),(1682,1094475876803190950),(1683,9298230999068712468650),(1684,1117025763930816617),(1685,1117021365884239977),(1686,995358745406431261),(1687,39549157744366023161490262293113553030),(1688,71939498851661743459262606),(1689,1116991675178483832),(1690,7121276479000144109688),(1691,1134973634403524694),(1692,1135040155125456982),(1693,85772310077578),(1694,102816283811987),(1695,8633918500243850543278),(1696,76171477315281164759933111),(1697,63779392733271),(1698,130304678707373),(1699,66527366086673),(1700,76171477310752275358351477),(1701,56524108186546687029100686),(1702,124806650757288),(1703,8412557571359201657000),(1704,564559297457987292910505246854),(1705,8412526040113757872262),(1706,133050571571281),(1707,18112901908010467452966098627188572166),(1708,58337570707452373950128295),(1709,2028392006581302911773276692037642),(1710,9150404784419448447030),(1711,9150675031733708955702),(1712,106115221545129),(1713,136902151102633),(1714,111612980969628),(1715,1116992773347287094),(1716,61057653792573688533327926),(1717,1058452577610760367),(1718,1135037963753251003),(1719,1094477526137757831),(1720,68915671629080378624761991),(1721,1094498966681591986),(1722,544998782669103126),(1723,1139532212162674826),(1724,76473708779200820555489452),(1725,71939831041687053751648426),(1726,136903225057464),(1727,9298262511619103187123),(1728,8781474434036232470663),(1729,828762948696760467),(1730,842274297670353043),(1731,1058470170803429546),(1732,9335169527061232910513),(1733,9298230999068712509610),(1734,2028374673607142817089751238328326),(1735,9187523484983694737458),(1736,1040432681274720431),(1737,69823878640316744065187990),(1738,8781690634856765399174),(1739,9298280542513306992820),(1740,20771641892936387919147812837428363298),(1741,106115221553305),(1742,106114684625049),(1743,8781690634856765448326),(1744,517946396499173398),(1745,1121521114201645228),(1746,810742502202212376),(1747,8523413698176957669511),(1748,1053941280395296874),(1749,824254950418882710),(1750,102816082665619),(1751,68915929865476964667949194),(1752,623995229164649726271867469996),(1753,1139547611231748280),(1754,10200997911),(1755,66498447125093785481150608),(1756,102265050841115),(1757,102264782405655),(1758,12215058455),(1759,1053942373731975182),(1760,564555065922452710034360025104),(1761,1035926881885814886),(1762,463901001410535441),(1763,58827831902255),(1764,13087752347),(1765,4966629423),(1766,56630687907887),(1767,47832514355238),(1768,136123914136696357036982884273683326713862),(1769,32439284244505),(1770,1139544311555645621),(1771,3221610534),(1772,35738154885145),(1773,1121529912375124149),(1774,138554371309709),(1775,11878653990),(1776,1237039),(1777,3959808022),(1778,32989308665885),(1779,16711983320),(1780,864792845160399020),(1781,563008783870550063),(1782,837769598330101899),(1783,515041091202301341315915432076),(1784,106114617442449),(1785,12953444497),(1786,71937986182620551457398954),(1787,138555110088899),(1788,1094477526070567051),(1789,1099011913835569335),(1790,720662262377971805),(1791,3154329617),(1792,3959808017),(1793,2434178864865468816027776591470626),(1794,1035944476689227950),(1795,810745251450986582),(1796,8781695141208057848002),(1797,88859811120687052400967720),(1798,10847144907794660253719),(1799,74962182506741865060286606),(1800,102816284008587),(1801,6899789433930282745942),(1802,4612231011160998477872),(1803,589329282578656983376088023206),(1804,16949685320931284596141119062757670946),(1805,468430992672481327),(1806,8781708621766947094667),(1807,1071983720075149455),(1808,8781474434586323828871),(1809,117570471193471488425607174),(1811,136905573728409),(1812,9187573052624927580329),(1813,6979854353),(1814,68726658187306),(1815,68723839295538),(1816,133605830836370),(1817,91812912316438),(1818,4612167954169078308890),(1819,106114616836122),(1820,7121276477350540943446),(1821,869290945887281238),(1822,1071953480082833423),(1823,12215058446),(1824,9150449851749722759216),(1825,4827792911429812183138106617438374),(1826,12953452701),(1827,792729753093464079),(1828,869291488797147158),(1829,12953518237),(1830,8191142561890930810966),(1831,68916963045296670764171409),(1832,117570471175457089647689738),(1833,534845714274322056791045767302),(1834,1035894442534027320),(1835,4362567697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575824,get4 s2575824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae4630c2470775 0x396664485729c4b 0x6a272dc5230d16 0x146c6444e5d89e2) (w 0xfda72fc56d0ade 0xe644924e61857e 0x39965c888189cc7 0x200a577caef0eb5)) (q (w 0x38da733c77d15fe 0xcfe19f881902fe 0x226a71bcdbd1b41 0x4c40d94e699b7a) (w 0x39b61658b809cd7 0x388a737c3430365 0x388e370817782ee 0x3942738c17f1411))) (q (q (w 0x39c43f54e518256 0xcfe40c833f1ce7 0x269a73ac1c90801 0x39de2b785710a9e) (w 0x39e632886bd0c81 0x136e32884db0ca9 0x1bdc73dc73f0af2 0x2fe273ec6e10dd2)) (q (w 0x138433d4e7f8afe 0x15e433786508cf7 0x1faa740c73103c6 0x274c3f44e83815a) (w 0xc5a742c423084e 0x1ccc73d4e878202 0x174622685d09cf7 0x18b42bf86851c2d)))) (q (q (q (w 0x3a262a886d09c2f 0xa92745c1c71b79 0x19bc0f14e8d815a 0xf7c2a8879c9d1f) (w 0x36f41a44e9187a2 0x31a42c285bc9d27 0x3a5e2bf8c3c9d2b 0x3a661c583950f89)) (q (w 0x3a6e14482910c05 0x1faa74ecc070fd5 0x2e044334e9f9cda 0x5fc5c84ea19032) (w 0x3a8415f87eb07a6 0x2f3a750c81910ce 0x2f5c1ab8cd71916 0x15dc7164ea3842e))) (q (q (w 0x206473688669d4b 0x2a12750c82d1d42 0x323a753cc79066a 0x15dc32a4c8f99ae) (w 0xdc61b88cd89d53 0xada755c3611cc1 0x117c04d4ead9cc2 0x1ad204dc9151b66)) (q (w 0x2a6434685dd08be 0x3abe01d843e9533 0x2d82538c24114e1 0x187470b4eb18612) (w 0x7e4123829e9c2f 0x3ad6051875a9d67 0x68a75bc9cd1031 0x6dc0d24eb98222))))) (q (q (q (q (w 0x3af627b86949d77 0x2a9275fc2cb145d 0x149435b4e859d0a 0x17c2292c3970ba6) (w 0x39c440c4ec18aee 0xc7c0764ec38fd6 0x3b61dd83b90496 0x13025c8c2bf1721)) (q (w 0x15bc4e587090c3a 0x1df42a881bb0da2 0xfdc1e8837f0f3a 0xb2c41f885d07ea) (w 0x3b1e05682a09d8b 0x46c4b4800d1459 0x3b26462889b0132 0x3b025c8cb9107e9))) (q (q (w 0x1cfc26d846b0762 0x15dc2d285c90dd2 0x3b240fc821710be 0x1a6c35c87c310b6) (w 0x206419f886110c6 0xafc7328e729d93 0x20640bf882d07ea 0x17143eb8c9c9ccb)) (q (w 0x11ac16e8aee8faf 0x2d7470b88611a02 0xcfc10b883f10ba 0x3cc07e81a295df) (w 0x1d6c1af8a2d037e 0x2bbc0d78a030236 0x1f5c42f8217192e 0x19a40bf8865067e)))) (q (q (q (w 0x154436886091352 0x20b440c83d10f3a 0x2bbe36b8e651d42 0x39ca4c5c46b1315) (w 0x20b2577c81915de 0x2d7640c817f1722 0x19fc41f885d1d09 0x385e1058cd8992f)) (q (w 0xdc619f8e9906e1 0x1b441b8861f1d91 0x26a43ce868d0aa2 0xf3c1e883cd1d22) (w 0x3a84416881916ba 0x3a721b8cec315de 0x26a640c83d30c62 0x265c58181c50e29))) (q (q (w 0x18bc1bf88610efa 0xb543f5875b07e6 0x217c2e28b811cda 0xf4c1b886d51352) (w 0x219c432882d1032 0x269c4f48c888e2b 0x6fc4d4cadd1cee 0x1e745c082d50eb6)) (q (w 0x18bc430860b159e 0x3a7c36a883f10ba 0x20b440c886706e2 0x46c1ae47158e2a) (w 0x2bbe25e89a6959f 0x1e745aec6091d11 0x217c2e28bdd0c7e 0x3b12732c8650c62)))))) (q (q (q (q (q (w 0x262a742c8650daa 0x1e742a886d10c12 0x3a144308c0707a2 0xdc44168e650fd6) (w 0x17aa4c5c8190e2a 0x39345ee879d16ba 0x325c430886308d6 0x39cc36a878f0c5e)) (q (w 0xdc441688191316 0x3b429b498b8e2a 0x1c245e289cd0aee 0x1df437081c50df2) (w 0x216c1f9837f06ee 0xcf441f87c310ba 0xb3c16986d5067e 0xdc44c582d50eb6))) (q (q (w 0x25ea076c82d1032 0xfbc3ce86a30aa2 0x171423580ed07a2 0x18c4317885f10c2) (w 0x206438a8371052e 0x39cc41688651316 0x391c2d240ed9032 0x17ac31c86370952)) (q (w 0x11ac7268ec1048e 0x325c42f886110c6 0x1b543c786310c5e 0xb2c3f54639857e) (w 0x20b44c580ed0c72 0x397a076c71506e2 0x2ef43e24371838a 0xcfc0768387071a)))) (q (q (q (w 0x1eaa31cc0ed07fe 0x226237cc7a70cd6 0xdb43c947158592 0x25ee26489669133) (w 0xf12181cabb0605 0x7e414e498b890e 0x2c10a8c8e853b 0x2aee1338b76939b)) (q (w 0xf125aecb450691 0x96c6fa4bc59a9e 0x24007898c97bb 0x26366a781f70026) (w 0xaea59dcb3b0691 0x5ac5044c9784ca 0x391e14683c69beb 0x1bba726c4c90ca5))) (q (q (w 0x102c28346ef8006 0xaec0314e5f880e 0x2640fc829b1ccb 0x3a41814e73857e) (w 0x182c67140e983a2 0x338e60080628607 0xfaa168c2d107ed 0x15fc24747198e32)) (q (w 0x188631086029d0b 0x1b82744c04d01a9 0x31640314e9186c6 0x196c32e8bfc9d33) (w 0x3a7613186208cbb 0x1d2274fc11b090d 0x31cc1fe4ea182e6 0x3b0e2648afc98e7))))) (q (q (q (q (w 0x16fa762c23107f9 0x2b40314ec98baa 0x4d41b683489d97 0x3b3e16c82b89d9b) (w 0x36f46004ed184b6 0x3b1a76ac0631da7 0x29f43b94ed7857e 0x1dca76dcb2b1db3)) (q (w 0x1dda5c6c96b171a 0x30024b5c96b1332 0x82c15d4999824a 0x298415d4edd85ba) (w 0x3c6d74edf8416 0xe7435a4daf83ee 0x5b43914ee18d1a 0x4c007818682db))) (q (q (w 0x3b9604f87669dc7 0xd641c983891319 0x2ac655883c29dcf 0x180260fc873183d) (w 0x3ba636a8d4d1b5e 0x3bae3b3836d0ea1 0xd5a776c36d07e5 0x240078eef83aa)) (q (w 0xc447238c329de3 0x7ac47e83c50282 0x3bd605684aa9de7 0x1e5a77bc0ad1651) (w 0x3bee0568ef99652 0xf2a77ec06f030d 0xf0a77fc1411b5e 0x3c0e0a08f019b5e)))) (q (q (q (w 0xb244ab8e6f0545 0x3b8e7718efe9e0b 0x22fa77fc0ad1e09 0x2ca43c94f0586da) (w 0x3c261ed83f29e0f 0x3c2e0e781cd0549 0x3b9a786cbcd06b9 0xd8435b4f0f9a9e)) (q (w 0x3c4e51d87fa9e23 0x3c3278ac1710361 0x2812786c1b30236 0x3c32460c2ef1182) (w 0x84c66c4f17815a 0x3c6e1b08f0c9e33 0x3c762c7858b0d41 0xd7278fce7100c5))) (q (q (w 0xa8c1fb81f906c2 0x39c477b87949e43 0x204a792c0631e47 0x5e438f4f279ce2) (w 0x105420785b69e53 0x2d365a686b49e57 0xc446b781db1c61 0x3cbe13083c69e5b)) (q (w 0x692709c1851c25 0x1c0c34f318116 0x98c3004f33800a 0x59279ac6d51c8e) (w 0x2de44664f378286 0x4c6e04f39878a 0xcd40a04dc18012 0x14003818c9e77))))))) (q (q (q (q (q (q (w 0x3cfe0bf87fa9e7b 0x6827a0c05302d1 0x15545494f438226 0x3bc60a08ef08aab) (w 0xd72777c1d91ddd 0x3cec3674f45846a 0x25b64b688869e8f 0x3c6e0568f1b07ed)) (q (w 0x3d2678783931b25 0x1d22773c3111dcd 0x113439e4f4b87a2 0x3d3614287188e7b) (w 0x38c27a7cb950c85 0x6d27a8c3590272 0x15fc6ca4f5382d6 0x35fc35a4d958daa))) (q (q (w 0x90411985b89aff 0x12c0b04f558daa 0x387e36a8e1e9eaf 0x30ca5dbc6d5176d) (w 0x284c7734be997d2 0x14d42a985329dcf 0xe7434186b49eb3 0x3d760ff8cc89eb7)) (q (w 0x1ada7afc30d0789 0x22643d449919322 0x2e9c1b68d329133 0x2400987409ec3) (w 0x10d440f4f63801e 0x3d9e26486549ecb 0x8d44a74f6985f2 0x253e4748d94846b)))) (q (q (q (w 0xe4c6cacf4502cd 0x315636a8c549e8b 0x2e127b5c6830d65 0x93c5244f6d8842) (w 0x1acc6918b549493 0x46c6714b558d6e 0x5f423885369a47 0x3dbe462881288e3)) (q (w 0x33f27b8c2891b5d 0x15dc4fe4f7383fe 0x204456887929eeb 0x4c7184f779016) (w 0x267c4124f798282 0x7e46eb4f7b903e 0x8f411885b89efb 0x1b541cf84031eff))) (q (q (w 0x3e0e0f88c4c9f03 0x38c27c2c03902c5 0xc5c3314f878282 0x3e2e46288269f13) (w 0x3bc60fb80131de1 0x3e360f681f105cd 0x1b545db8d0b1b5d 0x4e40ea4d0b9a9a)) (q (w 0x3e3e1ac83571472 0x3e460f886871899 0x3e4e1e28917030d 0x3e1e0098d4d1f0d) (w 0x3c5a7cac1bd1779 0x2c3278bc3fd057e 0x353c7804f978716 0x1d7c6e04f9991fa))))) (q (q (q (q (w 0x3e6e07981169b83 0x2d6e5c7828d16b5 0x1daa7cec9990f15 0x4945fd4f9f9332) (w 0x275c04f87469f43 0x37fc3ad4fa38362 0x3e9e7ce88669f4b 0xa8a7d4cef70f55)) (q (w 0x2d6c41a4fab859a 0x45a7d6c46708d6 0x3ebe0cf81a509ea 0xfea7d8cbe50281) (w 0x50448e43fb85c2 0x4f407b89d09f67 0x3ed61888d6f06b2 0x18e27dbc0331381))) (q (q (w 0x5046d84639837a 0x5fc4134fb9870e 0x1ed440a86ee9f77 0x36c61c38db08ddf) (w 0x35047dec5b30e99 0xc441ac89c10722 0x3f065fd875a9f7f 0x1be637c88a50f45)) (q (w 0x3f0e413824f1111 0x3c627e2c36113b9 0xc1469f4f1983da 0x3524452886a9a7f) (w 0x3f1e1828d331a9e 0x35420cbc1971e65 0x354600781f70012 0x291a589cb131899)))) (q (q (q (w 0xc6a762c3571d8a 0x35bc0eb4fc9866a 0x36bc2098ab3071a 0x284c2fe8eb113b2) (w 0xf1403a88fd0c66 0x75a2fec8bd0622 0x3fc3688401032e 0x27641e28289051a)) (q (w 0x65e1888df9117a 0x3e926fcc29105cd 0x4e44ed4fcb9d6e 0x3d3e7a7864093b7) (w 0x1fda7e6c2cd17fd 0x2a1466c4fcf847a 0x230432b4fd1929a 0x291c6878cd89183))) (q (q (w 0x3f4e3058c9c9a1f 0x2cca635c60b18d5 0x21fc43e8fd58cd6 0x27c7864fd79106) (w 0x1dbe0c1876e9e1b 0x84c7ecc23d0b71 0x3d8e3d08f629fb7 0x2f2a7eec487078d)) (q (w 0x36540294bcb8146 0x117402a4d9582ce 0x377202ac0d101ae 0xa5c4484ddd8526) (w 0x2e3e3168b8e9fbf 0x2d6a797c1851e5d 0x18e40764b5b8c5a 0x238e31888e28c73)))))) (q (q (q (q (q (w 0x273276fc6d51dbd 0x18b451449cd8daa 0x34f607c8d3c9453 0x323a751c6311d45) (w 0x7c47794c8f8daa 0x3f862a486ce9de7 0x32da578c42515e1 0x162c5b54cb788a2)) (q (w 0x2c060e78b0096d7 0x339a6adc1cf1ab5 0x6dc3844ce78f1e 0x26f60e889bc8e13) (w 0x2a125b2c39116c9 0x25347534a85929a 0x3f863428fe09d4f 0x356222cc45915e1))) (q (q (w 0x16540a04af1870e 0x252e4a586010786 0x33fa6acc28d1b5d 0xa5c3194fe39f1a) (w 0x3f9e21784649fcb 0x33127f4c28904e1 0xe1c1ff4cc585c6 0x19d41c084ba9fd7)) (q (w 0x1a9c31f86430cee 0x2cac3c544bb8d42 0x31b6636866b013e 0x3fb63a48fa10ed5) (w 0x182c5b681910d85 0x1d8c7d087849fdf 0x3fc47f78fa69fe3 0x3e9e6368fa31fda)))) (q (q (q (w 0x3fbe3b08fa10f05 0x3e9c63688a514f2 0x1d947d0878698db 0x1f40604c6d98da) (w 0x48408e83790702 0xb347e089dd028e 0x1e74431875b013e 0x219c3e1885b107a)) (q (w 0x219203ecc6d0efa 0x3063b387891f42 0xf2c65d407d80fa 0x91c0b5817105de) (w 0x13f41508fa30ca6 0x19ac04f82cd0366 0x1dac3c3878b0e8e 0x5b47d241478a26))) (q (q (w 0x3f040a481210972 0x145428b809f059a 0x216c41e879d0eb6 0x1f40a3877d0f86) (w 0x7040e481c70182 0x51e6d88fb480fb 0x6cc04f89d10ea5 0x5244e88dba8293)) (q (w 0x3fb47d1816b02e2 0x1f40e081c9038e 0xc4450981468293 0x5b6289878a828f) (w 0x3f2c36b81471f7d 0x1d6c04f81b30236 0x7240e0807d0292 0xa3456b407d838e))))) (q (q (q (q (w 0x3e920a3cc33078e 0x34fc0a3816b1f46 0x1f40e381c9052e 0x36ec5fd87528293) (w 0x3f2c7d18fed02e2 0x7240e3814906f3 0x327477241498382 0xe341fe82bf0542)) (q (w 0x5ac1e382471ab2 0x3f8c47e8fef1f46 0x3f8c6198609052e 0x27c59444fd852e) (w 0x13f43ce875b1427 0x70403e814914f2 0x71c1bc81c70392 0xd7a0a4c1c10392))) (q (q (w 0x5407b81971f7a 0xf1403a8271030e 0xa5c1bc8311117a 0x17f41bc41978dae) (w 0x7240e3819714f2 0xa5c0a486d70382 0x494502407d80fa 0x65e29c8cda8293)) (q (w 0x1f603e83911e2d 0x1d8a1bcc4130cbd 0x277227ec24f059a 0x18122fec7f9190a) (w 0x32ec40c4bfb88ee 0x34cc4d787c498db 0x2b52642cda51a92 0x277459b4ad5861e)))) (q (q (q (w 0x275c3c54cdb8d4e 0x1e1a6a4c9dd1a7f 0x34e46a48f1793ae 0x2b547d7816b0d4a) (w 0x15bc27685090aae 0xe1c1b089c50ae2 0x320426044ed87fe 0x3e8c7094c81938a)) (q (w 0x39742b64d4982d6 0x1c1412c4e5d8a96 0x82403285e70dfe 0x14e415082a30a6a) (w 0x397421689cb015a 0x5ac6a4800b0032 0x17146408ad51f5e 0x12bc32186410b9e))) (q (q (w 0xa3c14480c109da 0xa5c17381f304ee 0xe344e283af067a 0xffc20082bf070e) (w 0x4946ba44ed80fa 0x369469987c50e0b 0x100427682e1183e 0x1f41ff8387071a)) (q (w 0x3d3a276c07d11de 0x15c43bc876d095e 0x32ec289850b07aa 0x17f64ee85fd0a12) (w 0x27163c58971104d 0x380440c45fd8bfa 0x25c44114ad58eb6 0x30456a85fd0f0e)))))))) (q (q (q (q (q (q (q (w 0xe1c15f8c8505c2 0xffc2008361071a 0xffa060c4ed00fa 0x3041c784ed80fa) (w 0x17f64fc85708183 0x2b561b083871909 0x2d960f6823d16c9 0x30603e8a530181)) (q (w 0x2bdc36785511ec5 0x369428986a50cd2 0x1b3a640cd330f8a 0x2c4a642c56d1302) (w 0x30c42a48d498d2a 0xd841c78c851902 0x3fac276838d0802 0x1f452980c100fa))) (q (q (w 0x13b603e89c88183 0xc4445e82891b61 0x11f420688f09903 0x266c6f585ef1c16) (w 0x3ee2478c60b049e 0x23c46d48a7910d6 0x173c2e285cd0cea 0x144c35386a50b16)) (q (w 0x34cc3e28da5184a 0xd84060833d0fbe 0x23ca642c38f070e 0x19d42e785cd0972) (w 0x26bc25d899b0cee 0x1ed465d87531042 0x2094413881b102a 0x23c225dc8190eea)))) (q (q (q (w 0x173c2e285cd0cea 0x1a9c3528f1d166e 0x1e2c257899a902b 0x205428485130ae2) (w 0x182c2ce8dea902b 0xa7c40a888f1102 0x144c46c459d849e 0x221c3c2887d102b)) (q (w 0x3f4c430459d8b3a 0x1674433886510be 0x23542c48c628b3b 0xb1e3058deb058e) (w 0x166416380a30ed1 0x93c14f81cd1192 0x1caa163c8c91dca 0x17340f18f4f0972))) (q (q (w 0x1a9c33b86750b9e 0x1e144368513135e 0x21843b187d11096 0x167416388871112) (w 0x3d3a163c4bb067a 0x211c3b087cd096e 0x1a942e286770cea 0x351c3c144b98d4e)) (q (w 0x12e459b44bb8e8e 0x351c42f44b98d4e 0x12ec25c85130eb6 0x167625b8b428973) (w 0x19d63b388811dca 0xb1c53c84b910ca 0x1914642827705c2 0xd841c78c81057e))))) (q (q (q (q (w 0x13b403e840107fe 0x397c41e42c78182 0x19de28986a68973 0x3c00981d51879) (w 0x23566a681f70012 0x23c643085130f09 0x22f420082891f31 0x26bc3ba48f39fd6)) (q (w 0x19a41b08819104a 0x13b447984011626 0xb1c1ff838f0182 0x23c43524c6380fa) (w 0xd846318dc7110e 0x19a415f83ff071e 0xb1c03e84011626 0x19d44d784ba98c7))) (q (q (w 0x12ec72a88648977 0xa5c17387ad0cd2 0x152455244bb857e 0x165c7bc46758d9e) (w 0x12ec1708d4d0cea 0xffc2008361071e 0x318c53c807d1fd6 0x1f627682c70182)) (q (w 0x3062cb842b1549 0xff4163c2db00c5 0x18a25dc38d00fa 0x2462276c6d70c62) (w 0x76233ac20b0c5e 0x33441ac47ad861e 0x24666498d8506ae 0x18c468c49af9f8e)))) (q (q (q (w 0x9a44a54c63842e 0x35b4615494b8c5e 0x2b0a640c62f04d2 0x3f4c3c540038006) (w 0x3f4c42f4c858f06 0x3216642851310ce 0xfe44d788f1057e 0x336c69449af85ae)) (q (w 0x144c3c14c938d4e 0x19ac3c54cd190be 0x1a8c69c85130f0e 0xd846498cd10b8a) (w 0x12ec4d78cdb87fa 0x26be03e81c700c6 0xff466a8d4f1231 0x2646a5491990ee))) (q (q (w 0xfe456a81b304b6 0x21943c481251232 0x12ec03e8063135e 0x3f4c40f4919838e) (w 0x1e2a4d7c821104e 0x22943058d390292 0xf647eb4d47993a 0x31ac4444d859106)) (q (w 0x361464e88a51a8e 0x5b443346f98df2 0x1be464288f082db 0xafc66d46f9935e) (w 0x5243d446f98df2 0x26be4328789104a 0x71c0e089190df2 0x246650187608df3)))))) (q (q (q (q (q (w 0x316c03149499292 0x1be637c807d18d7 0x29e42c28c6300c5 0x12ee25d807d0df2) (w 0x144c3a38b390ed5 0x18c449d8ea28df3 0xf643b54b39842e 0x2062642ccbb0a26)) (q (w 0x3216642879d07b2 0x2b5616b82db15a9 0xb6c6318feb1a99 0x18bc3004cdb85ae) (w 0x2b5656a83fe9a8f 0x18a6c2c07d00c5 0x23bc25d807d15aa 0x12ee25d84010976))) (q (q (w 0x35046488af11129 0x1b5c18880630f1e 0xd5c15686d695ab 0x5247b142ad8612) (w 0xab461287c51b4a 0xb5c16d83f90382 0x1f425d8ad500c6 0x65c4cb42ad838e)) (q (w 0x5b42848c851606 0x5b646c85c511e2 0x207c3c181490f45 0x5b44d74c8590be) (w 0xd841c781c1190a 0x2b540318c5b07fa 0x33ac25d82ad00fa 0x10020b6c07d00c6)))) (q (q (q (w 0x2c0a156c3ed1842 0x14244788571095e 0xd8415685c511b2 0xab603e806307fe) (w 0xfb61ff8d350801 0x2cdc2898a890d4d 0xfb415688670f16 0x5b403e806318b6)) (q (w 0xfb666d8400855b 0x5b41f688ef0559 0x1d8203ec07d00c6 0x2843b2416d859a) (w 0xa9c24383c0855b 0xf061ac83570236 0x2c0225dc5c519f9 0x2843b448f180ca))) (q (q (w 0xeea610cf8b15ab 0xf642a081751c6a 0x34d612f82b899b7 0x5d456382ef0cad) (w 0x385a6d8c3d90a82 0x2cf45534dc783da 0x37ae1668c2e954f 0xbfa700c38d1e31)) (q (w 0x410446738ce6 0x744378870f0dfe 0x16242c68ca68003 0xa0419082250002) (w 0x232452483bb054a 0x3a7c1aa4001849e 0x36241e283f915e2 0x361416d82d71a9e))))) (q (q (q (q (w 0x61a0e8c07d11fa 0x36b46a5806f0382 0x30cc7cc81471ab2 0x7441fe8cff071a) (w 0x51e6c2807d11fa 0x30c44a582db0ce9 0x10047f58d8883a3 0x36142c181d1028e)) (q (w 0x298c7cc414780fa 0x1d345b082b104b6 0x316c36b8311117a 0x51e03e8d85028e) (w 0x74615f8a7f1939 0x3212104cc99056d 0x280a158c9af11b2 0xff21aac75b1d6e))) (q (q (w 0x30a20e8c66903a2 0xd840e843f9871a 0xac44d78c85114a 0x1f40a381c70382) (w 0x31b437c89ae80fb 0x71c0e4807d06aa 0x100a03ec1470382 0x2a2446c414785b6)) (q (w 0x12bc1c78b4083a3 0x142428985711b4a 0x34cc6e185c503a2 0x3fac4818cc70f8a) (w 0x358203ecd8500fa 0x46c50c41d1871a 0xd5605087668563 0x23ca37cca050f45)))) (q (q (q (w 0x10041ff8d89071a 0x33ac6c248c99fd6 0x3dc674407d80fa 0x252e09e801511e7) (w 0xf024d7c25b1b5d 0x2bc70e43c19a9e 0x29fe0eb8d2694c7 0x2d0615c828b00a9)) (q (w 0x2d8618889b91381 0x37dc0ed8d411ddd 0xc3c4dc8b04990b 0xf1c1308bc49373) (w 0xf1418781d6978b 0xdfc3c34c99878e 0x33fe44d881e994f 0x20d2699c1b7033d))) (q (q (w 0x26452b4a319462 0x298e3178a629a97 0xfcc1dc811b1159 0xf341804d85835e) (w 0x255c1b08f0c8603 0x132475449578592 0x382e44d88129b4b 0x372a168c37d05a1)) (q (w 0x123423b4e1788d6 0x38d612983ba9c3b 0x299a72acb891931 0x123409f4a678202) (w 0x3a7e03a88bc9cbf 0x35ba68bc0fd1a2d 0x25040b14d419a82 0xaf411c89ae9d53))))))) (q (q (q (q (q (q (w 0xb9406a4ee58576 0x3c665388f189e1b 0x29fe0ed81e714fd 0x299278ec28f012d) (w 0xf8c4cb4a6585aa 0x3e6671587509e9f 0x219a7d1c60b0bdd 0x3e9e3ce88611e9e)) (q (w 0x19925f3c1f917cd 0x2f42279c4e709e6 0x199620a8413002a 0x58c0b383370231) (w 0x2b6e2068ada9f6b 0x22227dcc96b0ff9 0x123423a4fbd9726 0x3efe501874888eb))) (q (q (w 0x1e5c41a8cdb1075 0x3f1e0918a189f83 0x6ec0df87750ea6 0x3f5e091889a9f97) (w 0x34227f1c2bf1ce9 0xbbc4c14d098b22 0x3fbe25f85709fdb 0x1f02276ce7109d9)) (q (w 0x379c4d947c181f2 0xe844da8c829367 0x3fc63178062936b 0x320a7f9c37f11b1) (w 0xe7c0a34ff585b6 0x33dc4818d4d028f 0x12fc51a4ff78372 0x3ee41a487fc946b)))) (q (q (q (w 0x3fee16583f09ff3 0x3fba7fec11b1bc5 0x6f46f84fef8392 0x40065c683f69fff) (w 0x400e3bb81231c15 0x2132802c2e31905 0x27ec3cb50079726 0x5cc57f5009906a)) (q (w 0x1e243d4880f2017 0x403e056896ea01b 0x40463b081ff0ea1 0x2b4419896f0ff9) (w 0xc3412d8140a027 0x405e55d8af8a02b 0x40561e390150789 0x2c7a5d5c2191755))) (q (q (w 0x40660c2818303ae 0x9c280dcbab202e 0x75a80ec0850116 0x22f44e880750306) (w 0x40861ee8b9aa03f 0x3b22811c18303b5 0xf0a764c631041e 0x4096466818303ae)) (q (w 0x32aa80bcabb202e 0x6148114cab8c62 0x409e7ef8ec6a047 0x5a2812c1852049) (w 0x3cbc0075029874a 0x40b613381d6a057 0x3b1a817c2bf1855 0x2843a950318596))))) (q (q (q (q (w 0x40d66758ce2a067 0xfda81bc24713f9 0x23f447a5039a05e 0x3b5e76b83fca077) (w 0x30ac18682db0281 0x40f647e82690786 0x3eca81fc2390135 0x3a7c4e84fb39a9a)) (q (w 0x410624c84729d3f 0x26346a78c5d06b1 0x76401982bc931b 0x3602821c30f06a6) (w 0x3b940314d818066 0x411e15c8062a08b 0x3de21bcc41506f1 0x141a7bccaa50d06))) (q (q (w 0x10d46e15049886a 0x413601a8220a097 0x1ad2689c2211a25 0xe6c614504f8ac2) (w 0x2fcc43050518742 0x195c40c4bf388d6 0x36e2829c8670f3a 0x1e8a82ac1af1136)) (q (w 0x1324688843515fa 0x200c602885ea0af 0xff41cd8ac4a0b3 0x41760f88ac4a0b7) (w 0x167282fca190ec9 0x23f44d750618142 0xff4652905b0736 0x9a46b28d86935f)))) (q (q (q (w 0x416e68885a29b0f 0xe9a831c25b0529 0x3a8c03150658672 0x301c1f98361057e) (w 0x333c35a4ea387ea 0x97c2c250678716 0xb645d582b7187a 0x3abc5eb50698c62)) (q (w 0x2c5c1ca8ec90a3e 0x41ae2c285c09d5f 0x8e453886750b09 0x2f5c1af85271a9e) (w 0x418a538c2170c62 0x97c15b50638116 0x22341f187a6a0db 0x41c616a8764a0df))) (q (q (w 0x4f2839c2391b8d 0xa7a83ac005001a 0x89c5e95077844e 0xa840718061004a) (w 0xc9c0d981b10546 0x2f4e1ca8c1e804b 0x223283cc22f16d5 0x41dc70c507b8da2)) (q (w 0xfdc01283f49c33 0x53406f81ae804b 0xe6460f40df823a 0x3d5c60f5077873e) (w 0x41f663b85349eaf 0x41fe2b6893f02c5 0x2912840c4950c09 0x37740d44a4587a6)))))) (q (q (q (q (q (w 0x6840ad80daa107 0x9a44c35085811a 0x421e03189878c5e 0x55c08b50898132) (w 0x69c0d284f10666 0x341e383c500d6 0x93c1de4157830a 0x422e4fc857289e3)) (q (w 0x124423b508d838a 0xd5c821835ca11f 0x410e31782690416 0x38426b2cd650c09) (w 0x752708c6fb069e 0xd741ac8215061e 0x424e335883aa123 0x170284ac39506b1))) (q (q (w 0xe241ac5097842e 0x317c55d8d86a133 0x3ce68128f389b0f 0x29ae36a821b14d5) (w 0x1b5404c80ad2089 0x2640568e64a04b 0x10bc2db8c409ccb 0x10bc77a50458daa)) (q (w 0x37366e68062a137 0x14ca84ec4c90a6d 0xa8c031507da0fa 0x3c0048d2ea13f) (w 0xe941ce8dae9a5f 0x317662e8ac4a143 0x333a851c2bd00c5 0x2e347dc4ccf8672)))) (q (q (q (w 0x15440df856c9f73 0x429e62084aaa14b 0x1e72537cf2b14dd 0x13242834f9f9f3e) (w 0x17fc245813ea153 0x42b63558a46a157 0x42be1ca820b191d 0x114421f80370e6d)) (q (w 0x97c6d745b58b6a 0x42ce09c8f48a163 0x1340af8b9f0ae5 0x2a920afc08b01b6) (w 0x15fc5ba85490d92 0x193c5d78adea16b 0x190c2e1869d0d3e 0x3ba5d7c6d50992))) (q (q (w 0x387285bc8f5009a 0x3a6c547872100ee 0x234c6fd50b98daa 0x232e46583f6a177) (w 0x16e285ec57f1b0d 0x1b5468c8e1f19c2 0x1acc28f85dca17f 0x97c76750c18d6a)) (q (w 0x1b5469882ba9d9f 0x3a1636a8e84a187 0x275a862ca270d6d 0x1b2c4d3489d913a) (w 0x14ca365c6b50ab2 0x360c79650c78a72 0x7e47464d838622 0x6d427f84ac9e5b))))) (q (q (q (q (w 0x222481b83c2a193 0xb2c14e50378aea 0x1fcc7d689c1015a 0x2e4c29a88c91a76) (w 0x15742a8824704b6 0x1b4423983c30a72 0x1b5481b89171a8a 0x1d3418883c502d6)) (q (w 0x1fce68b8e30853b 0xa7618883c5053a 0x18c464cfdf053d 0xa2c05c839101ae) (w 0x156c2ae82470512 0x1b445e48dad1866 0xd6400680071a8a 0xf1407b835f03f2))) (q (q (w 0x40de0e48bbc9f5b 0x2234865c46b2139 0x3eb4866c8671112 0x43327d6c3c502d6) (w 0x1b42866c3c502d6 0x245c6a28d779aee 0xf1414e8fad219a 0x15440e088f89f5b)) (q (w 0x32ce36a8cb2a19b 0x4442689fb0e81 0x11c06d50cf8016 0x18c05682a11fbe) (w 0x91c12d82890516 0x11e0ec8187078e 0x2e4c43089df1109 0x11c5e2816b21a3)))) (q (q (q (w 0x15742a890cf11ea 0xc3c0f985390ab6 0x7c435c829d1f5a 0x2fcc254404783d6) (w 0x106c6158c14853b 0x282458d4bc58daa 0x188c36a842d1856 0x7ac0f98d590522)) (q (w 0x1b44723816b03e2 0x20fc72688508c47 0x1b3c33486231637 0x14dc2388f288c47) (w 0x10dc218853f0a76 0x11c623587d31536 0x1054500903d1589 0x1b545478d8704d2))) (q (q (w 0xf041fe4bf38d9e 0x7460fa8cd503a2 0x2a9423884c910e5 0x1f1c4208d0910de) (w 0x165c214842b0b0e 0x101426484708783 0x10163a281cb0e3a 0x3c0048c1f1a4e)) (q (w 0x1ae47c38daf0026 0x35341e08d4d0f8a 0x162432743c18f8a 0x74c2f847c78b1e) (w 0x101c2384d09839e 0x342426487d30f8e 0x7047f5447188d6 0x342667880628f8f))))))))) (q (q (q (q (q (q (q (q (w 0x71c3a48abd0ed5 0x12942834d878392 0x3eb629b8f29836a 0x217a867c42f1d29) (w 0x7e42e1859f18d2 0x28416682a317fe 0x231440c50d3885e 0x18248178640a1ab)) (q (w 0x18bc86a82691236 0x11ac43090d300c6 0x12dc25584a908ce 0x1ada817c83f0142) (w 0x362869c35d0c8e 0x256a86ac0b10086 0x27e48468cf50336 0x435e0698cf5811a))) (q (q (w 0x43660b1803301a5 0x227a86dcf71078d 0x29c72850dd920a 0x43861cf89eca1bf) (w 0x59a871c16b1815 0x58a872cb69145e 0x322406c50e796d2 0x44c08481430066)) (q (w 0x1adc0b48167047a 0x43a602581b7074a 0x36a875c11b1675 0x8e46448573033a) (w 0x43ac0b181670226 0xcfc40190e9120a 0x12c42e883f036e 0x3c143f550e99772)))) (q (q (q (w 0x27e4432908505ba 0x43a42ac855f0a46 0x217441f8bb9105a 0x3aea5dcc1b71006) (w 0x27e404687090ab2 0x34a75dc83f10ba 0x384c02190859816 0x27e40468ebb02d6)) (q (w 0x1c2419f81b70abe 0x439a75dc85d107e 0x6dc2b98c890226 0x439e021885d107e) (w 0x66c0cc855b21b1 0x5ac709804321ce 0x217441f8709036e 0x67c1998f708333))) (q (q (w 0x66e06d83c7078a 0x66c0458cf50f89 0x6dc5cf855b009a 0x66e42e883f0e12) (w 0x68c2b981131911 0x6dc75d81990336 0x66e41f885d067e 0x157c4fc808d2109)) (q (w 0x12c5dc816b0332 0x217441f87090336 0x920ccc33f036e 0x66e41e87c310b6) (w 0x1faa5dcc0ad0049 0x13d408c4cf59802 0x182c23988669d77 0x28bc35a50858c12))))) (q (q (q (q (w 0x7b40f882e4a1b3 0x15344d390d885cb 0x217441f83df0cfe 0x1adc291877ca1cf) (w 0x30aa874c36106d6 0x3daa875c25b05ae 0x290c5364f6b8736 0x43b636a85d5107e)) (q (w 0x419635890650d6d 0x17b2877c39b07f9 0x15d418683c3048e 0x2d642bf8861210a) (w 0x91c5e34b59867e 0x182c1fa82bf0bda 0x43ce33f8c4ca1e3 0x43b453c50f590ce))) (q (q (w 0x43a41fb50ed8afe 0x17b2874c5d50596 0xf741f089eb11e2 0x18c111860b21e2) (w 0x32ac430857521ea 0x216c87480631c52 0xcfc41681eb075e 0x30bc3ad48f19006)) (q (w 0x219c15f82e310c2 0xe846d983fd21da 0x1d6a478c5d511e2 0xd2a81bcc2f206e) (w 0x1df46de88db0536 0xafc1fe83610746 0x43a63f58803206e 0xf1c1d1816b1ccd)))) (q (q (q (w 0x19fc58988df07fa 0xcfc43090e910ce 0x399e5ac88f10f8a 0x2ff45108d8b1555) (w 0x15fc3168e7f04c6 0x23c43e2833f1cce 0x1a0465a4aab96b2 0x98c5fe8a211d0a)) (q (w 0x32d62bf8a790c5a 0x1ba431f87350ba1 0x301c1fb83dd06d2 0x219a2e8c2cb1336) (w 0x218484285d121ce 0x2aac41682cb196a 0x1f0c42d833f0fd6 0x166442e8803107e))) (q (q (w 0x23c43e282770d36 0x30bc43345d196b2 0x2aae23988610e6b 0xb64148875b123e) (w 0x36b412d8b1f057e 0x1f142e88631202a 0x217441f8b5911e2 0x328c3e245d1867e)) (q (w 0x37c420083ff05c6 0x1d6c0e48861206e 0x21844bc882d185e 0x1e74318901a91e3) (w 0xb544f380630eb6 0x20fc41689050596 0x2d6615f85d1067e 0x1d6c651cdbd1431)))))) (q (q (q (q (q (w 0x2d6420081c70392 0x174443288f1057e 0x23c6433833f1006 0xff404c890f1c7d) (w 0x1f1410782db2186 0x18c467590eb1f22 0x2d6619f885d107e 0x70c3ad82cd116d)) (q (w 0x1fac19f80ad1c7e 0x3e9245bc8f116b2 0x240c1e387eb02d6 0xce43e28f71177a) (w 0x10041ff8b130472 0x23c419f885d116e 0x3dc0788c3a916f 0x12c0eb86a5177e))) (q (q (w 0x31343e28bab0cd2 0x96c133875b1f22 0x18c15f82d50c62 0x219441f8f0512f2) (w 0x20fc318903881e3 0x30ee45f87ea96b3 0xd2a078c0f116b2 0x3c44014b599ce6)) (q (w 0x241441688f1067e 0x2efa078c5d1116e 0x99c5d581d7090e 0x1d6c8009039057e) (w 0x2414416883f1432 0xcfc31885d1116e 0x25e2243cdbd19ea 0x121c07881c50db6)))) (q (q (q (w 0x22dc41688651006 0x3dfc1fe40f18ba2 0x31546ea87c51eaa 0x11da243c62d0afe) (w 0x98c79a80771d0a 0x71c7c087c516b6 0x324417789830efa 0x134a243c4870afe)) (q (w 0x1fcc1e246db81fe 0x29e424387f3861a 0x3c1441644878afe 0x17444328803090e) (w 0x121e3f5833f01e2 0x24141b989250ef9 0x2194401848706c2 0xa4464044878ba2))) (q (q (w 0x3f645e345d198aa 0x247c2e887c5041e 0x18b43f9848704d2 0xcfc078857f14f2) (w 0x121e482903881e3 0x349c5fc903d105a 0x1b5419f883f04d2 0x23c6720882c916f)) (q (w 0x1d6c478809b0e69 0xafc70382db0472 0x17bc1238c2a8e6b 0x1b5419f883f08d6) (w 0x218439a88670c16 0xcfc3f981eb116e 0x19a44cf48f181e2 0x32941b08c4d10ca))))) (q (q (q (q (w 0x43ca62ac1eb07fa 0x43744164ca583d6 0x1a8c3348c4c996b 0x329443289050b8a) (w 0x218439a88f118aa 0x3c442f81eb116e 0x121a39ac33f0fe6 0x1f14875882d04b6)) (q (w 0x20fc36a87f30e6a 0x413415b4487867e 0x180455548b78572 0xafc70382910eb6) (w 0x1f1412d8487116e 0x3c419f87f30e6a 0xd8486044878daa 0x1d6c64f8cb507ee))) (q (q (w 0x43ac16c882d0786 0x1d3413486d5107e 0xcfa300c2bf067e 0x18043e2473598ea) (w 0x1acc32c83c28c03 0x311c16d823d196a 0x1cd4703875b0c02 0x121c3a682690daa)) (q (w 0x30aa300c33f01e2 0x1d3441f82690daa 0x3c419f84870c02 0x20b41658c04890f) (w 0x4162300c7eb1006 0x1fac2cc8601163a 0x2e2c56246019d06 0x3ad416683fd1f1a)))) (q (q (q (w 0xcfc07887eb0eb6 0x3b4a300c60110be 0x1fac30083ff0386 0x40608083188c03) (w 0x180441682cb0335 0x66e3f580ad0fd6 0x23d4300c5211469 0x70c6de473586e2)) (q (w 0xb341a584010eb6 0x1fac401829f057e 0x38e2478c19b06c2 0x3ad47d54a358732) (w 0x1d6a555c1c30eb6 0x10045de82bf1b8a 0x3172555c7eb1556 0x200c555885f01e2))) (q (q (w 0x2aae0cd8a35067e 0x23c6555824711e1 0x31747b881c70801 0x23c40ff885f01e2) (w 0x21744018399073e 0x3b4c19f819b0fd6 0x22fc41648f18fd6 0x1fac0cd836111e2)) (q (w 0xc8407286e28337 0xb3c1f983470696 0x1b8a3f5c3f705a6 0xd843f548f18642) (w 0xebc40187c310b6 0x40e2555c33f105a 0x1faa58ec2690c5e 0x31561d787c310b6))))))) (q (q (q (q (q (q (w 0x170c58181971559 0x245435b866910ce 0x18bc43085230d6a 0x24141b5877d0dae) (w 0x218c2438aab18aa 0x20b419f819b1006 0x1ad450087c4832f 0x417469385831592)) (q (w 0xcfc0cd82690c5e 0xdac3be890506c2 0x2f8a243c82d1006 0x1ad433486c307de) (w 0xd8424388610c16 0x1914433882d120a 0x1df44828523032e 0x65e416880306d6))) (q (q (w 0x396a243c9b11c55 0x3b8435a868b216e 0x121c3ad49b1838a 0x217441f89b11557) (w 0x1df40cb852306c2 0x2414416880306d6 0x65c0cc8aaa832f 0x24141b5877d0a46)) (q (w 0x65e416880306c2 0xb4c38c8321068d 0x63c1f983f70502 0x1ae41d787c310b6) (w 0x1f0c86f81b08e33 0xbbc1e2816b107a 0xb4c37083470696 0xfcc1fb828107b6)))) (q (q (q (w 0x1c643ce87c310b6 0xcfc401882d032e 0xd2c0cc8dbc8e33 0x279c16a879d0eb6) (w 0x65c38c886707ee 0x36f20cbc803105a 0x339443247199c76 0x339456b4aab96da)) (q (w 0x306e0e389031836 0x306c43385411555 0x1e746de864510c2 0xcfc1a587198e32) (w 0x2aae0cb819b1006 0x2bfc60dcb450699 0x1f14731877d1b7a 0xcfc66a880305b6))) (q (q (w 0x66c555836107fa 0x306c0d74aab832e 0x200c0cb81c71b7a 0x35cc7b84c1b867e) (w 0xffc20083c30472 0x3c43a68c1b06de 0x66c42e8aab10c6 0x2ec2078c197067e)) (q (w 0xdbe16f875b166a 0x20fc31782691856 0x65c19f819b01e2 0x18bc1b782b681e3) (w 0x7e419f819b04d2 0x28d4492419781e2 0xf0c12d81af1b7a 0xad21b7c33f0336))))) (q (q (q (q (w 0xefc07e830d1846 0x66c42e883f06de 0x5ac07881f9067e 0x1c640d7436fa1c6) (w 0xcfc0cd836f10c6 0x3a4a1b7c16b032e 0xb6c1fe8361146a 0xbbc42e8803202a)) (q (w 0xdbc1e3825b078a 0x36ba38cc33f0336 0x313419a8ad71ac6 0x256c4c9492584b6) (w 0x96c6b187c50b72 0x259a4c9c631078e 0x264c4328b6d0a52 0x17b42f7857710be))) (q (q (w 0x161449288670c16 0xbbc123871910c6 0x21741b783c5078e 0x3c40fc833f0336) (w 0x3e9a0cbc19710c2 0x26c4433836f8a82 0x1e7442e883f0a46 0x7c43468c4c8e33)) (q (w 0x6bc0108b9c924b 0xf740f18dbd0366 0x216c3be836b07e6 0x3c4401883d0f86) (w 0x65c41682cf05a6 0x6641b7879c9327 0xdbe4338197105a 0xdbc3be89931465)))) (q (q (q (w 0x178c0cb882d1006 0xb54617436f90ce 0x20b4433836f0eb6 0x148c243436f832e) (w 0xd84482836b0efa 0x20b440182d507ee 0x66438c4487832e 0xd84482836b0efa)) (q (w 0x1c660cb882d1006 0x1e7436a8e731651 0x217441f81990e6a 0x2d7457f419981e2) (w 0x1df419f88031b7a 0x1d6c38c83f70332 0x65c416836f090e 0x18243eb41998bc6))) (q (q (w 0x39bc1fb436f8cd2 0x18bc13482b7057e 0x21840fc87370132 0x3c40cb882d0332) (w 0x3c6401833f0336 0x920cbca010d99 0x257462441998146 0x66e34386cf0cc6)) (q (w 0x25741868c490cc5 0x121e23585ee867f 0xf143338d1709a5 0x139e27386da8e33) (w 0x1f5e1e182690e99 0x28c2401cf990ff9 0x432c4054905926e 0x2f7a4aec80d126f)))))) (q (q (q (q (q (w 0x13f615182a509fa 0x257a4c9ca1f1065 0xeec02e801f0496 0x1c8a4d8c1af0362) (w 0x3dc2519c4b30962 0x28d620083ff0472 0x159c47a856508c9 0xa04195895e8acf)) (q (w 0x37c0a6822b0036 0x37e0d9814f07ee 0x2eda115c3d30d8d 0x1bc15a495f8afe) (w 0x2aae09d8353179e 0x1b5464790eb07f1 0x18c45f7892a87f3 0x37e06f83f2966b))) (q (q (w 0x2bc1764b5d80b6 0x26425efccd7057a 0x10d42bb85f70a12 0x306e1338fdc9323) (w 0x315644485410f49 0x31d6412836d1025 0x2032652ce631dc5 0xbe41de4cb59476)) (q (w 0x349e165829e99eb 0x1b5400882671855 0x340e36a8d029ae7 0x340c0f6820b07f1) (w 0x35cc00b801521d6 0x7421fcc6d50ebe 0xb5c5ee41d1870e 0xfe25eec6d519aa)))) (q (q (q (w 0xb6c1c689471a2a 0x1b540e88bdd1b82 0x335c4e6801683a3 0x82c37d43f98daa) (w 0x19443818766928f 0x1d842bb83f706fe 0x410c3a389290ec6 0x5c00588b90076)) (q (w 0xfe415f823d128e 0xd74177830f0eca 0x82c3aa8357112a 0x1b941428e8e87f3) (w 0x17b432883f308de 0x15dc0d985f1023a 0x29c417787650ec2 0x64645835f1382))) (q (q (w 0x1d7c3ab874b0eba 0x2643b387470eaa 0x252c582411d8ec6 0x99c134811d002e) (w 0xe5411c8ee5048e 0xfe41b08393188e 0x7b43af86d503a2 0x212a08ec20b0446)) (q (w 0x746204840d0bd6 0x1b0c1fcc4e10cf1 0x78a237c3d30456 0x26f437283b9079a) (w 0x6c40958131014e 0x388c0d84679835e 0x4c41b18369079e 0x1c0e0d983f707ea))))) (q (q (q (q (w 0x39441dc83cd0dc1 0x5dc74849478356 0x26f44a381af0692 0xda405380ab128f) (w 0xfd41fb8703079e 0x77c14089b08e07 0x6bc09587030cf2 0x3fa43fb831883bf)) (q (w 0x69a33cc3c7078a 0x6dc650494b89d6 0x29c60dd89ca937b 0x15ba582c187078d) (w 0x2b125eec5510376 0x317a650c6cf1402 0xb740578bc70b06 0x3bf2681c98704d2))) (q (q (w 0xcc451a4d7381fa 0x11844d04dc587fe 0x341a4d0c16102ca 0x1484583407380e6) (w 0x1bc1e34e078a36 0x108c22f8d7e9c73 0xc141888d970bba 0x31f63178c7c9aff)) (q (w 0xc3c08d8c011215 0x15dc11e8d8e9217 0xaf415d87451ee2 0x24ec397890b18fa) (w 0xd4418282ef0daa 0xc4439c81db06a6 0xc3c0ec84110316 0x2644475418b9a96)))) (q (q (q (w 0x1b5c318872f0236 0xd4448587370e8a 0xc3c188873906a6 0x4720c5c18b1a96) (w 0x36047b88edd1432 0x345408d8305139a 0xd444a686d50316 0x8f4862411d9a46)) (q (w 0x2544855490b87fa 0x5b461749cd8daa 0x5b643e88830ec2 0xff2691c2cb1335) (w 0x8f42b34c239846 0x19e42fa8f710da2 0xff22b3c6d7078e 0x31cc004467986a2))) (q (q (w 0x7040c3856716ca 0xc44611867914a6 0xb40058305061e 0x253408e818b0076) (w 0x3dc47ee456786a2 0x365c4a6811b047a 0x19e618283510622 0x78c32980eb0dc9)) (q (w 0xf7435e837b00b6 0xfd41fb81af0366 0x1f4442588350f0a 0x16343058617110a) (w 0x5cc3ce40eb8c7e 0x308e3ad80d9037e 0x17bc28384c91109 0xad412384a10946)))))))) (q (q (q (q (q (q (q (w 0x6cc05f8c2319c6 0x2fe31e84af035e 0x21f4250c4352151 0x20d416580630c62) (w 0x2fc305888510c2 0x124467740bf81d6 0x354145827081d7 0x1da425783c71847)) (q (w 0x18c165809f0c86 0x18c44c8888299df 0x6bc0d9816b19de 0x2234433883b1112) (w 0xd4c08d82ef017e 0xb409d8d150032 0x365c2e1818b0ace 0x19e418283510622))) (q (q (w 0x20b205fc11d0dae 0x19e641b856795b2 0x2447a8a930fd1 0x2c74a85d50ba6) (w 0x2a4e2a68a929323 0x9140d782a91175 0x31343688a510d52 0x2a4c0a08a930a9a)) (q (w 0x154412d8b048553 0x35f42ec856b0012 0x269c35b874f085a 0x1b5c4c886330552) (w 0xc141878311017e 0xb400583530236 0xd444a6811d0076 0x122c84040bf8316)))) (q (q (q (w 0xd4c39b8ce2823b 0x46c0c58d15017e 0x1fc3d240bf86a2 0x1e8a0c5c1730f4e) (w 0x62e0d7818b02e6 0xaa63b085f70eb5 0x22ee2fb892d0a05 0x264641b8c070fe9)) (q (w 0xc3c05f80050279 0x2c4c334818a99df 0x395436b8aab0c62 0x1408d831105de) (w 0x316c1338cef0022 0x18c05f83530df6 0xad411e8d7e8317 0xc446cb8d4b1256))) (q (q (w 0x99c1a98351060a 0x2aec0c54351817e 0x378405f806306a2 0xd461368d648317) (w 0x20ea555c2610529 0x25cc1e34abb8596 0x1b54677c26d1627 0x1404380549acb)) (q (w 0x384410b8a84810f 0x2a1618283110df6 0x50453a88bf1061 0xd741b083950722) (w 0x3a9a53ac18b060a 0x29d41a7894d1b26 0x3c8253ac18b0622 0x18c0568d8f8596))))) (q (q (q (q (w 0x20d4238882c9c23 0x384441b883b1c77 0x18a708c3110316 0xff471fc2bf1bae) (w 0x365c2d68d651c22 0xc440fc834f128a 0x29d40f58005060a 0x26644164945950a)) (q (w 0x18c1b088bf0eee 0x25141ae83970722 0x351a4a2c18b150a 0x15dc2f64a7584d2) (w 0x351e4e98aa4950b 0x1054208841d1af5 0xc2484c4d7b8daa 0x384608d90549b2f))) (q (q (w 0x3bc2720c0991e29 0x395634d839117ca 0x399e118903f19b1 0x39be08d87cb06b1) (w 0x20d2727cde71c9d 0x18f455d82cb0c16 0x2bdc4164e7f8c86 0x18c45f87770f2e)) (q (w 0x3a1625b84aa9d07 0x1d42747c44d20f1 0x6fc06c4e918142 0x8cc4ad8dae9d27) (w 0x23961cb88e49d6b 0x30f40028bef18a5 0x100a770c2170c62 0x18f2772c1c905be)))) (q (q (q (w 0x353a222c4450892 0xd741ac8cd50416 0x30a410582089dfb 0x1dac7d0879c9e6b) (w 0x7045294f558e92 0x2ef47f58fb09eff 0x6827c0c1c9198a 0xb843fb4f9182d6)) (q (w 0x32e422f8a8285c3 0x117e1848ddb1ed6 0x36ec7b5cf151ea9 0x39bc0d74f998366) (w 0x1f9c5b28d7e9cdf 0x1f9e1c887f71d8a 0x82c10a8af11aa5 0x335477e818b06ae))) (q (q (w 0xd72578c391129a 0xe4465c8b658316 0xf401d89c09aa7 0x3b1601a8fb69aff) (w 0x75c0ed841313b1 0x3e8645e8d3d1dfb 0x345c3c785b316c1 0x1c69e835f13a2)) (q (w 0x369441b45b38622 0x3e9e41a8833105a 0x20d4419807f106d 0x3eae2ec90ac80ff) (w 0x3ec6628905d0c51 0xe545b2cb6506ad 0x35627ecc2111f6f 0x19fc32f4d598b2a)))))) (q (q (q (q (q (w 0x310e3168c42a003 0x2eaa4edc38913b5 0x3a7c7d04bab8c62 0x3062c880c09f43) (w 0x29d24dcc0071371 0x7ac04345d18ba2 0x290e7958a42810f 0x1eba543cde7150d)) (q (w 0x3cac70447af91fa 0x34be0fb8d2e9c13 0x3eaa39dc1cf0e75 0x165c72d4fab8ba6) (w 0x13ce27987189cb7 0x2d0224fcde7093d 0x2de41a8471983d6 0x57e0f9815e86a3))) (q (q (w 0x2d06134862f0571 0x396a54cc38b1531 0xb6438c4e5b838a 0x57e0db815e8e33) (w 0x2649c69b1925 0xe64004400182fe 0x4104367501b873e 0x40de33f85d3085a)) (q (w 0x3a281cc1352091 0x38f281ec05b0042 0x6e451a4e3d857e 0x1a54367503f99ee) (w 0x16862d089fca083 0x361e0e08d870f39 0x1d1c3ad8af70e91 0x280c0b98d86a087)))) (q (q (q (w 0x361e5948d86a093 0x7040e390492085 0x1c1443350438392 0x18a382c88f0f16) (w 0x34d604c80ad1a6a 0x3702824cb150f09 0x331c7f5904d8142 0x240c82180ad00c6)) (q (w 0x37c482180ad00c6 0xd7a82ccecb2086 0x35440048141027a 0xafc5e650798026) (w 0x3c0e47e8f02a103 0x342e6858d0d001d 0x1f7c03e86d50781 0x181444350859e06))) (q (q (w 0x14dc4b3846708d6 0x3e9478b8d3f0992 0xf0c031816b05de 0xb5c1c78c33078e) (w 0x10041ff88bd0522 0x3fac0f98bbd146a 0x27248424d3fa086 0x27268218feb1a7e)) (q (w 0x3d5269fd02f0eb5 0x132457e904311de 0x410c1ff48ef9a7e 0x14c40b58dfc9eab) (w 0x41244434dfd8a6e 0xa3c6fe84670c0a 0x7cc2008a350522 0x11c447787c70782))))) (q (q (q (q (w 0x34fc36a90430992 0x23be7aa838d071e 0xe3c47789990f0d 0x25d2477cd3f1eaa) (w 0x1e0c3208bcb0afe 0xb346f58af50f0a 0x2cac3a38789096e 0x1d6c5d6881892eb)) (q (w 0x37ac49389749bd7 0x23bc4e486d520b2 0x1f1c48183c091df 0x25d68218cc70daa) (w 0x2ca43a4859d0f45 0x18c4ba83ed1a7e 0xfb682c904311de 0x3d541c38bbd0781))) (q (q (w 0x410c1f68cc50daa 0xf068218fea870f 0xe1c44689270e09 0x1c1636a8d0a87db) (w 0x1c121c6c38d1ea9 0x34b447c48ef9862 0x221441087a510c2 0xfb47f588ef1b52)) (q (w 0x23be1c689c92086 0x23e42a48d490801 0x30945bd87c492eb 0x410c1f68975183e) (w 0x23bc7f585e31392 0xa921c6d043071a 0x612780010b42 0x5cc0da84ff0a6d)))) (q (q (q (w 0x11ac00088190f2a 0x416419e846b095a 0x61c686451392 0xe3c6628bbd1de1) (w 0x52450187850ec6 0x20843d2886102fe 0x3041e090430002 0x3e1a000c38d1392)) (q (w 0x3048218cc5177a 0x93e82c8b288293 0x12a42bf824714d1 0xb3457a87a31796) (w 0x416412787a9096e 0x93e000838d0daa 0x416412788c50ea5 0xf047c3424f9392))) (q (q (w 0x331436a8d0d177a 0xe34000824f2086 0x240c4628c248003 0x18c66389c920b2) (w 0x410c7f590430002 0x8e47c38ebc8003 0xffc47e86cf19be 0x30842a890cd0802)) (q (w 0x1f1c1c389c92086 0x427460f424f8002 0x36a40bf814908d6 0x3e5431c8705184a) (w 0x43e3824f198a 0x603e89c92086 0x7b400083911ccd 0x526529800080fb))))))) (q (q (q (q (q (q (w 0x3802127c20b00c5 0x41c885d51b66 0xe3672a8000870f 0xe3403ec38700f9) (w 0x21c3c4031fd6 0xad4319438f8fee 0x41c883868783 0xff46fc8472870f)) (q (w 0x7ac66a82e119b2 0x46a9839103e2 0x191c318906a85c3 0x7b45868a990612) (w 0x41c8835d1972 0x168650c875a87db 0x7242d085f71291 0x16860a485090382))) (q (q (w 0x5fc0928a030e8d 0x46c1ac82ef20a6 0x449383910b42 0x16860a481c10392) (w 0x3daa31ccfcf0001 0xff416b8063015a 0x249c22f8639071a 0x70400083910d6e)) (q (w 0x117e2d081490392 0x7e408d8cc90df1 0x3f4419a906706b2 0xe4435b85c314aa) (w 0x5240e0845f0002 0x70475b445f8b42 0x23043b445a19406 0xe442d087490c73)))) (q (q (q (w 0x5240e481c108be 0x36ec50c445f8002 0x724493845f0ea6 0x170c5ff445f8292) (w 0x1be652b8bd68b43 0x7244938f9900c5 0x1be40a480a10382 0x117c00083910142)) (q (w 0x1d2431c875288bf 0x724000839108be 0x2eda0a4c1490382 0x18e66b2845f84c6) (w 0x2d9410b8f7d00c5 0xafc00083910292 0x2bc43f346f9871e 0x52637c81490002))) (q (q (w 0x2a641c68cd51a1d 0x41c8809b00fa 0xf1c7998a248137 0x1a341c68f7119aa) (w 0x26c5b28c790462 0xe4434d8be5071e 0x26e00081491efe 0x159436b85af0d6d)) (q (w 0x7246fc86d10aba 0x2d945298231042e 0x26c0a480010722 0x16be0fc8e3e871f) (w 0x32e41708f8105cd 0x41c8869b0b5e 0xb860a4838f00fa 0x1a341f6904f14f1))))) (q (q (q (q (w 0x335410b8387071a 0xe441c7807d05c2 0x1fdc04d81490002 0x1bc04340018002) (w 0x26e056829c80fb 0x52662f8977130d 0x315c4af8ded1921 0x1c14631825f0ba2)) (q (w 0x18ac09f42e18afe 0x25dc6c582b8870f 0xe3e5898bb6871b 0x39cc4bc43918daa) (w 0x16be7dd8fbc87db 0x6340c480690351 0x1dd41bf88248313 0x1a360dc89028ba3))) (q (q (w 0x257a37ccd450da1 0x97c45b47c784be 0x1fde36a87050fcf 0x1b5424d84910bfd) (w 0x23146dc81b08923 0x23064b9818c9033 0xe3636a838d176d 0x68a477c23114c1)) (q (w 0x1bc0c641898312 0x25a412e82bc924f 0x257e46287b69293 0x3b2a4a4c6d51291) (w 0x2ca4bac0992186 0xf1a4bbc007001a 0x1e4a4e4c1f3146a 0x96c15e4a2582e6)))) (q (q (q (w 0x294e04c80ad00c6 0xff252ac31f01d1 0xfd47054a618466 0x2bc663a87fa94d3) (w 0x2c4e04c811b1dbd 0x35825f2cedf00c5 0x180a5ffc1eb1222 0x31d61498069211e)) (q (w 0x17aa63cca350785 0xdb44704cb988d6 0x331e1e98dd8998b 0x28403182d90ed1) (w 0xb645314d0b815a 0xb7436a820c9a7f 0x1d545d688129a8b 0x354e0b58bb09a93))) (q (q (w 0x82c33a82391129 0x358684481b28ceb 0x1b543a68ce71c85 0x358c0314ce783d6) (w 0xbc01582ba9acb 0xf8c413402b8daa 0x181a017c92f0f2a 0x1d52497c5ff1ab2)) (q (w 0x6ec0e2879712fe 0x15cc72f85fe92ff 0x241a6dcc5710daa 0x15d42c1865505de) (w 0x22e47774deb8c8a 0x20224edc38913b6 0x1440774ded826a 0x3b400080f09bf3)))))) (q (q (q (q (w 0x38064d386b681db 0x382e2bf8a6d125d 0x29ce3418a7317f9 0x10d46f64e3f925e) (w 0x2f7a721c5030a02 0x32744194bdf84d6 0x17dc4194e559072 0x2e6414186e09cbf)) (q (w 0xfd41f982290d8e 0x18413c873a9ccf 0x22f275bc3b9076e 0x407a75ece9f04e2) (w 0x13dc7cd4d6f9ade 0xf1a765c1a3078a 0x272c4d24ef18566 0x389a4d2c551214a))) (q (q (w 0x2b45a14f55872e 0x147c6be85729ed7 0x3dfe58e80629efb 0x23d27c0cdbd20a9) (w 0x7bc1cf89f91bf2 0x15342a4855103da 0x35240508f4a9bf3 0x202a7a5c989118a)) (q (w 0x2312588c7511622 0xab60bf8f4b055a 0x2c4415690331031 0x116c3c88cbe855b) (w 0x221a3c8c1f303d6 0x3d2e41a880b12f2 0x20fa7ccc5391535 0xed6428884d076a)))) (q (q (w 0x14e40f985d3085a 0x11cc5e1854d0a92 0x3e645e14f9b8522 0xf1c4104fa58992) (w 0x1e944ef816b02ea 0x14e42a882891f4a 0xb646e64fa59786 0x2214235844f1aaa)) (q (w 0x3e94148847310fe 0x7e42d24dcd9f36 0x1b342bb86ab16ca 0x3b442f886101e2) (w 0x3e6c6e688630b86 0x6e6c29108e6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,30225580753343826241011726),(21,1004399485672038535),(23,1135009371148263485),(35,626468390267093132863453192365),(42,435805674616520401644369838214),(49,1425454),(56,71335035883305434088595595),(57,14027415695),(61,68727194738717),(62,53199119357154349924098187),(63,73148646198845036336513074),(67,53199119357152700186869899),(77,128658296143919),(90,11678122127),(91,12215058583),(95,9187320822455002652810),(96,1990885),(111,2028458857761755621914343507148810),(116,282270278373146871828672757766),(117,111611974221965),(118,1523798),(119,534854176828936409132123234440),(120,1491030),(128,1089987120515678387),(129,1040432130579177622),(135,8117409665079062012051),(138,101708516966422),(142,1090000316467355818),(143,2028456387322212241855093596676102),(147,2434178864865468816020628893401122),(159,1071986469458690252),(160,1026919683100868776),(163,869290946692645017),(164,8781708649255543365801),(171,990911227583766667),(175,515041696071057539798253379729),(182,9298212981915920416815),(187,14351864159359312551942),(192,112163609231406),(196,8117405149934361149586),(197,1121499123834839191),(203,1139540460647653546),(204,30225580753343826241011729),(205,1139544308938350770),(229,80273610948643),(232,15704358979),(234,873790146729820294),(235,873792345753075846),(236,873796743799586950),(237,124804368777350),(239,2170465435548260177530916606066714),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(254,2089335797133173826439968242941962),(258,10846928735012546469894),(259,10847144907794660253702),(260,71939720181063231424790694),(262,8781442908838773792903),(270,819750800968704134),(271,76171108344370894690926779),(272,1035927981128999046),(277,563009333223759931),(282,126455515504777),(295,100616656707630),(296,2170465435547780508135207559380998),(298,10994520702001000833034),(299,10994736874783114616842),(300,10994736881380184383498),(306,1171478),(311,837765199746654346),(312,1053937981860438154),(313,1053944578930204810),(314,1053944579064422538),(323,309521583517061521460642988061),(334,128658296143886),(340,1035907085038174224),(342,73148646027704956391489680),(344,1237009),(355,106114751733806),(360,66524815892497),(368,614091710400100373837368385704),(370,105565264421038),(372,105564995960976),(373,8634112159971199967296),(376,562982392705753130),(379,265742617134940179),(383,11289668611578937106450),(384,757653760826863226768471777298),(385,563008782662639633),(395,837769598330101906),(396,1089971177462849682),(397,1089973376486105234),(415,1099011914573766837),(416,270248417060904986),(424,1090000867967852683),(426,136349106503695),(429,134698563887196),(435,123617129618052973334986786),(439,9039972015756733325373),(440,8412715217688131215505),(444,16376553667),(449,2028399433919380983149711151349784),(450,614054529363309102598229131288),(451,9298230999068712730796),(454,9298217483321826730154),(455,8781708649257959383210),(456,1058470172212813994),(469,9150454355355659141272),(474,133056612032604),(480,72241951834125271987175566),(495,139104933011676),(502,8781195150378477608975),(508,13724918087124272259124),(509,869295894763405457),(514,70727547518295754155122775),(524,9298230999068712870090),(541,12027736550504988753992),(542,15436677319),(543,13423403142),(544,15436669062),(546,7248355399),(551,58830785011792),(553,1094503917571219657),(556,1135044011537080521),(559,8670987650767372263562),(567,921065172587917929112461074484),(568,68727195131991),(569,139104933011692),(570,15705284811),(571,13691871370),(572,15705137290),(575,58830449516621),(579,7248633898),(583,1071985919098724522),(584,1058470172212961421),(591,76171514204267913521299656),(592,63228831522838),(604,548886),(605,544998784011919398),(614,63227757641747),(616,12470512451469814947858),(617,14228807826),(618,16242073746),(621,112434676557185976996626482),(626,14564352146),(627,14832787611),(628,133605831123122),(630,15503966267),(631,1117027412326547608),(632,481917599077490714),(633,1094498969097560242),(638,8633913975194752696334),(654,274752016621166614),(658,1121523314298642585),(659,1116998273120706712),(681,34760307036575336273035270),(682,139101979648157),(691,864754356279836694),(700,194620672491619),(701,194621209362531),(702,194621209395299),(704,8597223194669492920498),(705,16242229475),(706,16242262243),(718,56630687440910),(720,15636758545),(727,1135035761441079388),(728,128106460790951),(729,1094506113641406611),(730,71032915320553545561235631),(744,9150422813657874776121),(749,136355080093896),(750,128108541313192),(751,136355079839911),(752,136355079848104),(761,6174687291),(763,56630755123222),(766,68916963009263475698696345),(768,122059280818321),(770,1090000867967975594),(781,2515288693821595256373964144181282),(784,8781708637711677890730),(785,626470808118727862920221663282),(786,138554371817676),(787,138554371817644),(788,130307833036972),(789,138554371571884),(794,71939757254709658328088714),(796,1058470172212813997),(803,14564253847),(811,68723436568605),(814,9187573052623585460403),(818,133603750527158),(825,757657087291571744494617780242),(826,8966176068551893704873),(827,544992735355404313),(828,1089976668846030870),(829,13724936101522781741108),(830,13724936103172250435636),(836,128101225758808),(838,869290946961055897),(841,1117027414004564148),(842,1117027414004367540),(843,1135041812513849524),(844,1135043461982617780),(861,9335110972567549706434),(869,626472924513743009007068004536),(876,14351864145614343323654),(877,14228807835),(878,14499438098204019736582),(879,14647012050793696149510),(880,14315123789751604543522),(881,2312442300355490579888528234397714),(882,14942159955973048975366),(883,15089733908562725388294),(884,15089887040847405711394),(886,2269453),(887,10220333918252827754502),(888,14499591230488700059682),(889,68916963045286772877795473),(890,14794739135668052885538),(891,3187043),(892,1139531664554606765),(893,1004405532986228875),(894,3186987),(897,30225580753349874091950114),(898,1058468520059568296),(899,3285347),(900,8412715203391997026449),(902,3350827),(903,282280554095039643588122443794),(906,35737282363409),(908,589312355587743259894876323974),(909,3350845),(910,80273610948709),(911,2028448957264014187361744988487686),(912,129205167038618),(913,15052993570294320398402),(917,14942313105852063088706),(918,130307833077937),(919,1035908187906162790),(922,9335079444070884647057),(923,1058448728514674830),(924,1089951383434608754),(925,262473513392659557448776220682),(926,2434178864865653283477311055216692),(928,702641815480746012),(929,1116972981198831736),(930,1053922586415644778),(934,15705358563),(935,1139547610359202005),(951,56523075042764573104979992),(952,63228831531095),(967,16040878255),(968,76473598044675038814683309),(982,7158178974346951868550),(983,139104060244162),(985,819735405792378934),(987,837749804301860922),(989,864771402066083904),(991,8929296118144344219787),(992,102266997989527),(994,98967590600790),(995,73450914551757487067209866),(996,122408203798455938494070850),(997,98410317701146),(999,9187451394952519974969),(1001,47834259341382),(1003,1035952721415782575),(1005,4612231017761222754369),(1007,1135006073687965820),(1009,30226244908202916357226502),(1011,589330491578065396123341004968),(1012,76473745596115677668245698),(1013,282280554500895037557014052898),(1014,3959603214),(1015,1121529912375042229),(1017,133605830910133),(1019,581901339926824181354634535080),(1020,563016481593065532),(1025,864791193677791286),(1034,544992185599590425),(1036,12483526670),(1096,105564794388529),(1097,6980165667),(1098,1094477526137757862),(1099,864786795631280208),(1100,9150404801458388541468),(1101,483350),(1102,102816283287577),(1103,4362534929),(1104,1094503917638443206),(1105,8389460045),(1106,66528238952536),(1107,126456320278555),(1108,100617260703894),(1109,129205167079599),(1110,100615380738099),(1111,74962182506742967994745030),(1112,463901001410535466),(1113,12550619179),(1114,12549709851),(1115,71939572589096243238879400),(1116,828762948495417479),(1117,1089997559567147030),(1118,133603213631658),(1119,4362534959),(1120,8781708649255476093074),(1121,130857723322563),(1122,483342),(1123,15089887047994768236578),(1124,864770296446795814),(1125,544984488548507696),(1126,8965991420966902775942),(1127,544971292731129894),(1128,562985691509096496),(1129,1135043461982617785),(1130,8781690635956075724968),(1131,109962371203209),(1132,66527366414392),(1133,3691192334),(1134,837771247731761298),(1135,139104596893867),(1136,68723839295544),(1137,1044962122311065775),(1138,136904768413849),(1139,1139547611231568050),(1140,100616656593031),(1141,80273610948694),(1142,1134987379708313724),(1143,100617193595030),(1144,2312442301262406305528384630046738),(1145,7158178969947026382982),(1146,1139536064882999490),(1147,8966185102141239550135),(1148,1139531664957218976),(1149,8781690611216795689130),(1150,2072805),(1151,16980418780),(1152,8781442908839042203787),(1153,106114617548960),(1154,8929278079547182940186),(1155,1040432131183337622),(1156,9187573042176412975271),(1157,1121518915715268777),(1158,14315123807345938333762),(1159,9334921798841869369497),(1160,7121285487298574753916),(1161,589318098502007870482451636358),(1162,1139547611231617208),(1163,12550815883),(1164,126453501706266),(1165,1062978718233223343),(1166,1139547611231699122),(1167,1094504467595583658),(1168,1094503917571162290),(1169,1139547611231748312),(1170,139104932937909),(1171,102264984453263),(1172,1044962120432017583),(1173,1040432130981970062),(1174,1089997560506671187),(1175,8781708649256550039720),(1176,68723839205405),(1177,8486340029205837258813),(1178,8929061886975671803965),(1179,8633895944856009097242),(1180,13060817284972170494034),(1181,130857387450534),(1182,66527366266918),(1183,121508115734677),(1184,116560246309013),(1185,9298276039463033012434),(1186,76171514118675878886400139),(1187,136123914217843328727649065152279419633670),(1188,70730388533078430749868174),(1189,8117526775161846710412),(1190,16711983288),(1191,73450914551757487604048025),(1192,138554371612844),(1193,481918149437284378),(1194,1116994424628682904),(1195,100609676402705),(1196,6494024117452704669832),(1197,102816753819802),(1198,8929278074049624719386),(1199,837749804301860878),(1200,481917598876090382),(1201,9150639008432972570679),(1202,824250001340702771),(1203,563016481592983602),(1204,71939720181062681064751242),(1205,1116998270905163831),(1206,9150639005139001606187),(1207,463901001343385614),(1208,5838954521),(1209,1071985919098314891),(1210,8412719706443412193295),(1211,9866182799),(1212,66524816007216),(1213,563016481593024562),(1214,1116999922856960055),(1215,105563922047040),(1216,1117027414004408500),(1217,30790016974873),(1218,139102986346675),(1219,1058448728514699406),(1220,517946946456313882),(1221,12550815766),(1222,68915671624570731549229206),(1223,134698295296056),(1224,1089976674617802812),(1225,8486367031561879601216),(1226,11879153744),(1227,68726658138172),(1228,5838856217),(1229,68726658039856),(1230,7084252354570109820987),(1231,66528238952504),(1232,4624936620792319960538468557439124),(1233,864790646137094288),(1234,5132056289260085444836932495581329),(1235,1121521666105114818),(1236,75264044986214058323845265),(1237,8781713134162331394112),(1238,1103514961828012178),(1239,626472924439766858985140256943),(1240,17780452848009836217045239751548026898),(1241,1121530463070650568),(1242,1121515067424448672),(1243,1135037412252590240),(1244,8486344547653704138899),(1245,8486326530506415587462),(1246,65289410557456870878118033),(1247,9298280542513307254996),(1248,1094477526070509718),(1249,122060287877280),(1250,1135009370880311383),(1251,8389484642),(1252,7121285484549862850714),(1253,122060556279968),(1254,9298217483321827008684),(1255,14564253830),(1256,133603213631642),(1257,133605831188693),(1258,136905573990569),(1259,5838684185),(1260,1094498968359362743),(1261,7158160958848662446218),(1262,563016481593032760),(1263,63228093325338),(1264,30226244881179669325561862),(1265,1071983718934585510),(1266,1099011915513651410),(1267,68723839270941),(1268,122060287942813),(1269,68726658187338),(1270,106115221397657),(1271,6174621755),(1272,247614305056154502556540813318),(1273,842236909710966871),(1274,134698295418968),(1275,163425616307353245215308726278),(1276,1026940025743884441),(1277,7181402141),(1278,7181451306),(1279,571997214079711165617330774162),(1280,134702725243050),(1281,213009),(1282,3959660566),(1283,515043509127709532471063355532),(1284,385050),(1285,1099011914909311159),(1286,5838921754),(1287,98410049232918),(1288,8781717661405217898669),(1289,3154354193),(1290,237590),(1291,10402586679),(1292,180241),(1293,48384350666807),(1294,517964540521439261),(1295,66527366496326),(1296,71939646596776408078729384),(1297,109413756493959),(1298,100066027552795),(1299,122610110701752),(1300,1094503917638443208),(1301,66527366496343),(1302,8929061901822569136274),(1303,12415672368),(1304,1053947871424413722),(1305,1837523629186359362),(1306,1026926829993549984),(1307,56630755123282),(1308,101167352135815),(1309,5838921742),(1310,7181320251),(1311,10133651470),(1312,1121523865061089449),(1313,1071984270166999257),(1314,2535600812172505880590685340917794),(1315,8486331036855090659496),(1316,58827831918639),(1317,95667175825457),(1318,9187451419145869819984),(1319,1121502421899804825),(1320,130307027828941),(1321,1071959527262568463),(1322,282270278373169389826809610246),(1323,1237006),(1324,3689745179342975287321),(1325,35738087784477),(1326,14026637416),(1327,247613398103517356855681761295),(1328,106114684625063),(1329,1058442681200550027),(1330,7248289809),(1331,116010826260627),(1332,864793387063443478),(1333,8523413698177427456135),(1334,9187550532427432263849),(1335,1071984270166999240),(1336,999920077045473433),(1337,1121529913650462901),(1338,1062978719843836079),(1339,5838954551),(1340,15772475614),(1341,4027015210),(1342,47832514355250),(1343,76171108344353298612043910),(1344,5369282577),(1345,128108541313191),(1346,517973337956999210),(1347,9298280542513307295960),(1348,12953321529),(1349,1121529911972389045),(1350,1040432681274515591),(1351,139103993299117),(1352,1121523865061171353),(1353,16980222125),(1354,63228093325341),(1355,900812295659192457),(1356,9335174024060367970472),(1357,7181402194),(1358,9298276040561604960416),(1359,1237051),(1360,1121529911972421813),(1361,7181402171),(1362,134156727894228),(1363,1393954483208407668336018004288269117213179938),(1364,869282697402212432),(1365,8707705472689860870283),(1366,68727262240860),(1367,68727597441077),(1368,1053945129088696492),(1369,1035943925054292115),(1370,1094477525197996179),(1371,842270997323333770),(1372,139104932823221),(1373,1135012667535532079),(1374,5838675985),(1375,53199119357155448965939336),(1376,5838921757),(1377,14757656497436332810258),(1378,1089973926376145066),(1379,8965919329282165276698),(1380,1121523315305160857),(1381,123617277192009961460531234),(1382,50582501416989),(1383,101167352037399),(1384,8389484573),(1385,2028456387322249135360833805762570),(1386,138548129792015),(1387,9335169527061232910508),(1388,63227824889878),(1389,32040297801453765893636102),(1390,122059549286545),(1391,63227824889926),(1392,1053937981860438159),(1393,3689745179342975287318),(1394,30226355597677859222863887),(1395,2312442300053332916468614301057042),(1396,544999332425162777),(1397,139102986576077),(1398,4966195214),(1399,9187505488733436133521),(1400,9150449853955188408377),(1401,145657470096019569166547312004427082432546),(1402,66527366348848),(1403,5838708761),(1404,8965991420965225054342),(1405,63227824889881),(1406,8389279773),(1407,3691200537),(1408,247605539200129040543652315146),(1409,68726658236496),(1410,842266599276822666),(1411,9335110972568019468482),(1412,102816619602074),(1413,98414076256338),(1414,1139547609419415733),(1415,139104530170037),(1416,128655075442742),(1417,8228072111824877838351),(1418,66526292623385),(1419,1121523315305275561),(1420,15905652816),(1421,133053994139698),(1422,8670843515787280916536),(1423,71938244396500788295458962),(1424,9298253517067185127626),(1425,563016481593196636),(1426,247614305093043486554576797702),(1427,30226355602178159979806738),(1428,237582),(1429,5838675982),(1430,1745010705),(1431,116004383023126),(1432,65288746488181016082055303),(1433,68727262240828),(1434,8523413676186657964167),(1435,1135043460975263849),(1436,1040432681274704047),(1437,842257796472168470),(1438,309517956149306867213540851746),(1439,11879120976),(1440,1058448728581857422),(1441,56630687957006),(1442,12549775387),(1443,30226355602178159979806743),(1444,66498742309027761852973196),(1445,66528238764073),(1446,9187451429043555442842),(1447,124806583189619),(1448,623996742166823858302160109778),(1449,1000293334364091801536485982242),(1450,76171514204269010885206166),(1451,48384350699527),(1452,8780902410904737595407),(1453,1094503917571096749),(1454,16617134962784302054722303110276104207),(1455,1139531660124684344),(1456,73450729886136376067539078),(1457,6241755206),(1458,1121499123901980838),(1459,222108463186019),(1460,1237018),(1461,297137347494716228791800496162),(1462,563016481593188444),(1463,13623754766),(1464,1071983720075436198),(1465,819750801304248454),(1466,8966180598543021744322),(1467,102815746990219),(1468,129205166907531),(1469,63229099958331),(1470,309521584144417456451582492706),(1471,563016478237351977),(1472,68723839295536),(1473,111611974123661),(1474,74962366992199753001402566),(1475,2150183023526277184971203076702218),(1476,102816082509963),(1477,94011465785358),(1478,1116992773347090489),(1479,1094503917571096746),(1480,8781438344758691323930),(1481,7181402138),(1482,309521583849251543470790049826),(1483,15089733922307694616582),(1484,68725651284021),(1485,117269494144196338226946082),(1486,1823994135250690054),(1487,1026942224498704541),(1488,68916963045294472143847581),(1489,35738087759897),(1490,122105197422654854925770786),(1491,819754099772031030),(1492,133605831155925),(1493,1040428282691068039),(1494,483345),(1495,571995700228919230208869343280),(1496,129205167055002),(1497,1094503917571219669),(1498,133603213615274),(1499,1058470172212674698),(1500,3689646088054666289186),(1501,106115020095641),(1502,106114483224721),(1503,133603213394067),(1504,990879889489027212),(1505,139102986313901),(1506,8228153183215711240218),(1507,1040428282691272873),(1508,12550750355),(1509,3154460689),(1510,91812442529806),(1511,873796744135131270),(1512,8966135548799832473746),(1513,75264561328408890006929522),(1514,68723839295505),(1515,1040432681274695830),(1516,71938244391981243870298246),(1517,71939609680754869359984774),(1518,1139532765475348633),(1519,589330490176081319124530413707),(1520,522480784532529207),(1521,1121515066819969072),(1522,8228072108525068861486),(1523,752164363649351735),(1524,1139547061408858291),(1525,35737819275289),(1526,26391433494545),(1527,1071983720074961031),(1528,563016481593163832),(1529,626468692498543533470875304111),(1530,139104597401805),(1531,1139547611231699156),(1532,1139547611231772898),(1533,8929287110393790283914),(1534,9187577560622870315190),(1535,7121285481800815288444),(1536,385046),(1537,3691372569),(1538,463901001410535438),(1539,4362567727),(1540,48384350765111),(1541,1171482),(1542,5838921775),(1543,5369315375),(1544,56630687907854),(1545,589329282504770922941376807086),(1546,1425434),(1547,1425563),(1548,562985691509047338),(1549,102816082386966),(1550,8929021365024385925136),(1551,1089970077414260850),(1552,138550948528252),(1553,4746598883509989897574609851596936),(1554,837768498281513018),(1555,55919534564749182701256838),(1556,71939498793112749145948328),(1557,8781523980229606236330),(1558,8781523980229606236333),(1559,68726657777681),(1560,1139547061408850093),(1561,1139547061408858292),(1562,864790096045736000),(1563,824256600088977543),(1564,9298276039463032791218),(1565,95663283511352),(1566,1071983720075149446),(1567,8966189605742276296870),(1568,126456722677824),(1569,1094503917638443174),(1570,9150454355355390812312),(1571,1071958427885191337),(1572,14832787602),(1573,9335151482422194176171),(1574,139104597393580),(1575,139104597393579),(1576,130307833036971),(1577,71937949244090909535092874),(1578,1135035759427666013),(1579,1139539913509036205),(1580,102816082665626),(1581,15772401839),(1582,1089973926577488042),(1583,1058470169796796554),(1584,94012271190042),(1585,9150625516330956480680),(1586,7181303878),(1587,7181303822),(1588,1058473471284658342),(1589,15772401710),(1590,1116994972370542650),(1591,8486321992267675230262),(1592,435806883542358030672054009992),(1593,869297544769151130),(1594,8781708620117344215181),(1595,30226355597674560419545094),(1596,8412584595156056293536),(1597,869297544567799968),(1598,1058470170803527855),(1599,138553297805468),(1600,1135036311264428207),(1601,1121502421899878560),(1602,623996742166607659126263726214),(1603,8781690634856295686279),(1604,1026937277300359313),(1605,1071953480082710663),(1606,1004399485672153223),(1607,67404772608979124358602918),(1608,9298276039463032750258),(1609,9298249010711395762232),(1610,1103488573884522677),(1611,1071953480082833430),(1612,7158178974345274146950),(1613,8781704123665549222057),(1614,66527702081584),(1615,134705611301043),(1616,9335142493365686681770),(1617,12215058449),(1618,68915893003514014439014553),(1619,8928908745346887721017),(1620,15638143161),(1621,1121523315976298665),(1622,116562394153159),(1623,76171477315281164491440278),(1624,56221839824645732097507474),(1625,616563963369134864528970277043),(1626,1089971173032910862),(1627,497712046973484638866670493838),(1628,7248633954),(1629,9150422813659485626426),(1630,9150404799260976144438),(1631,136355079921832),(1632,74959009283906837427200087),(1633,56631426211878),(1634,563016478237351991),(1635,562985691509088281),(1636,57181517570086),(1637,14295900304),(1638,138554169589835),(1639,134702456807590),(1640,1035911485299933273),(1641,1094503367748239538),(1642,106115221545133),(1643,1071953480082833547),(1644,8929061902373466046630),(1645,68726657867805),(1646,1139544861848543404),(1647,76472675432724834878128272),(1648,1071984816164249742),(1649,1425430),(1650,16711688345),(1651,579424553153906724231464738985),(1652,7158178969947227742342),(1653,15503966383),(1654,136902150955161),(1655,1071985919098577035),(1656,3154329622),(1657,900812294585450633),(1658,517946396431958042),(1659,106115020071065),(1660,73146875099735434166681735),(1661,136902151151776),(1662,517972787999858726),(1663,126456320278550),(1664,71939831077705953421156518),(1665,8929282580403937681553),(1666,4929100957977402469016370397888576),(1667,14027415690),(1668,11677155350),(1669,1135004424487272463),(1670,15973834981),(1671,599232499111769452597506064552),(1672,1135033558256771143),(1673,589328978649876424612765630598),(1674,101167351849095),(1675,133605830647955),(1676,9150657044280012767398),(1677,1040432130981437511),(1678,14462490573459618586630),(1679,1103480874954039442),(1680,12215058458),(1681,563008782662639663),(1682,1094475876803190950),(1683,35737282363430),(1684,1117025763930816617),(1685,1117021365884239977),(1686,995358745406431261),(1687,71939498793112199188775054),(1688,71939498851661743459262606),(1689,5792971277609987088524),(1690,1071985915743019023),(1691,1134973634403524694),(1692,1135040155125456982),(1693,85772310077578),(1694,12550594707),(1695,1058442131310518411),(1696,76171477315281164759916679),(1697,63779392733271),(1698,1004398935513636999),(1699,134156727894237),(1700,105565599694912),(1701,1237135),(1702,124806650757288),(1703,8412557571359201657000),(1704,1026919682631073959),(1705,129205167054875),(1706,133050571571281),(1707,18112901908010467452966098627188572166),(1708,130304208887976),(1709,247606446115881703097323814922),(1710,9150404784419448447030),(1711,9150675031733708955702),(1712,1058448728111038486),(1713,136902151102633),(1714,136902151053358),(1715,1116992773347287094),(1716,61057653792573688533327926),(1717,1058452577610760367),(1718,1135037963753251003),(1719,8965991420967238688925),(1720,68915671629080378624761991),(1721,98416760938639),(1722,544998782669103126),(1723,1139540458499883146),(1724,76473708779200820555489452),(1725,1067475720320942250),(1726,136903225057464),(1727,1094484123408851079),(1728,8781474434036232544391),(1729,8965959894120512315530),(1730,824194469963718682),(1731,12953329678),(1732,9335169527061232910513),(1733,9298230999068712509610),(1734,2028374673607142817089751238328326),(1735,824241199543345166),(1736,1040432681274720431),(1737,69823878640316744065187990),(1738,4381495706021814894946548746158214),(1739,1094475326912929942),(1740,20771641892936387919147812837428363298),(1741,106115221553305),(1742,106114684625049),(1743,8781690634856765448326),(1744,517946396499173398),(1745,1121521114201645228),(1746,517972787932618802),(1747,8523413698176957669511),(1748,1053941280395296874),(1749,824254950418882710),(1750,102816082665619),(1751,1026919682631098536),(1752,133599051866141),(1753,1139547611231748280),(1754,10200997911),(1755,66498447125093785481150608),(1756,8707921672962651586720),(1757,102264782405655),(1758,12215058455),(1759,1053942373731975182),(1760,810742502202146832),(1761,1035926881885814886),(1762,1026926829926441120),(1763,8929061902373466005673),(1764,13087752347),(1765,4966629423),(1766,9335174026262746636461),(1767,47832514355238),(1768,136123914136696357036982884273683326713862),(1769,32439284244505),(1770,1139544311555645621),(1771,3221610534),(1772,35738154885145),(1773,1121529912375124149),(1774,16913375373),(1775,11878653990),(1776,1237039),(1777,3959808022),(1778,32989308665885),(1779,16711983320),(1780,864792845160399020),(1781,8375646064413279936594),(1782,1035927976699158551),(1783,515041091202301341315915432076),(1784,106114617442449),(1785,12953444497),(1786,1269807),(1787,138555110088899),(1788,76472712425310316846645401),(1789,1099011913835569335),(1790,720662261437972554),(1791,3154329617),(1792,9187523509178924023992),(1793,2434178864865468816027776591470626),(1794,1035944476689227950),(1795,9335110972568354963609),(1796,1071984270166999249),(1797,616567590589369617628396077236),(1798,10847144907794660253719),(1799,74962182506741865060286606),(1800,12483526807),(1801,842259452384034902),(1802,4612231011160998477872),(1803,7181221935),(1804,16949685328359529442341665865445228578),(1805,468430992672481327),(1806,14832722058),(1807,1040455773703159951),(1808,8781474434586323828871),(1809,2028404386283927211470834052063238),(1810,71937580309192385799610394),(1811,136905573728409),(1812,9187573052624927580329),(1813,6979854353),(1814,68726658187306),(1815,68723839295538),(1816,133605830836370),(1817,91812912316438),(1818,481918149437112331),(1819,6715299453199515582519),(1820,102815746875531),(1821,1053947874310512704),(1822,1071952929722081295),(1823,75264598460616408066244776),(1824,9597050909),(1825,1035927975759634514),(1826,12953452701),(1827,130304678666394),(1828,869291488797147158),(1829,12953518237),(1830,63779392643122),(1831,75263823598273473931378833),(1832,14351864157160289263626),(1833,534845714274322056791045767302),(1834,9150620994034597363760),(1835,4362567697),(1836,68916889258320375925964945),(1837,76473745672676870662070417),(1838,999916226003312780),(1839,8486367013419199496214),(1840,11878801464),(1841,12953493657),(1842,130853696225295),(1843,117270416639048001968898082),(1844,12215058491),(1845,3691102215),(1846,68723839295535),(1847,828762940777127962),(1848,483375),(1849,130845172359183),(1850,12953452689),(1851,75264044986221757186965661),(1852,37783175055490862947909680),(1853,1010196553185014907750503055410),(1854,168799994745461830155495944966730982686754),(1855,9298212961022514954287),(1856,67128468243458542767206983551720685602),(1857,864786796436979768),(1858,4697759758),(1859,950361788171845811),(1860,62871559003796005113151628),(1861,106115087212567),(1862,3154460710),(1863,297137347494756763937762803746),(1864,100065222246415),(1865,7674638254518985408648),(1866,1089998668676251814),(1867,8966189605742276034694),(1868,102815948292142),(1869,1071985917487882413),(1870,8781708637711678005421),(1871,133603213631627),(1872,85771570864144),(1873,1040438178831933500),(1874,563013182521401386),(1875,76171514204267911373545639),(1876,534854176644378894203255701640),(1877,12416589889),(1878,8781438402490165370936),(1879,1121523313090617513),(1880,1139544311555612853),(1881,94019451748399),(1882,68915671633577930871070874),(1883,2150183024130998385228195511517224),(1884,8117382631936224346265),(1885,995394484165582994),(1886,8966171564952266326188),(1887,12415672367),(1888,517972787932512298),(1889,68727194968093),(1890,1094477526070321287),(1891,3221610538),(1892,1121523314097250473),(1893,606657117069808158776946278552),(1894,544983388030165042),(1895,8781708621217057087630),(1896,8781492448434943303822),(1897,12215058479),(1898,12215238808),(1899,106115220496426),(1900,6715299437806151417880),(1901,6715299437806151417870),(1902,8781474434036165386382),(1903,8228072111824878878862),(1904,8523413677836462317741),(1905,8412557569709464420508),(1906,106115221545105),(1907,73450914538226897512505494),(1908,71335294353921087464898728),(1909,9150404794861318774800),(1910,66524816048183),(1911,7158165463545855164550),(1912,1076463127024058511),(1913,9335169496821240537242),(1914,5369282607),(1915,385053),(1916,105563585773582),(1917,105563585773615),(1918,73449143448125039587704966),(1919,35737819275281),(1920,8412557569709867106472),(1921,1139513522142937256),(1922,66524816007215),(1923,100066027552782),(1924,35737886433309),(1925,3154403342),(1926,4219216619129252624088776238530696),(1927,68915671624570731414888598),(1928,136904768684089),(1929,837769592087986190),(1930,3959660558),(1931,1089954680358494234),(1932,73148793777319922036564137),(1933,100609676410927),(1934,918831641232777354),(1935,1425467),(1936,6752183906659150979086),(1937,12483526703),(1938,12483674268),(1939,105565599039535),(1940,391858252591349782),(1941,130857454854339),(1942,11207565354),(1943,102815948316811),(1944,8117346603139205382289),(1945,10470252679),(1946,4827792910523117849955081175556268),(1947,534845714274322054591687049350),(1948,8966176072400452690054),(1949,1103507265045233832),(1950,12483518599),(1951,102266795638811),(1952,4381495706021261492624337325392006),(1953,66498779112442267255906444),(1954,7969817691493806317718),(1955,9335079442970366541992),(1956,69823878640316193571020950),(1957,9150639008438073245744),(1958,2515288692006767599849477475942428),(1959,563008783467946013),(1960,8966135534505979953305),(1961,10402054158),(1962,136905573720217),(1963,40212879281571180919325734689263722610),(1964,34760307077106081101725702),(1965,1121529912375025817),(1966,468430991934283823),(1967,133603213615258),(1968,74960116241692341310070841),(1969,810742502202245148),(1970,1035930174715650106),(1971,63228495978546),(1972,517967839056322615),(1973,56630687957039),(1974,74962366992199753001443526),(1975,105565599039502),(1976,1026919682966642856),(1977,4243233079294842822703),(1978,63229100089386),(1979,1135035761172906038),(1980,75264598415575463050444968),(1981,9150620990736599302200),(1982,1121517266984698016),(1983,8670843515779898867758),(1984,102266796474520),(1985,139104597393589),(1986,65288156192370657376403591),(1987,1094500065857601704),(1988,73753441059970391043637394),(1989,138550948364302),(1990,99517682008208),(1991,7158165463548002771082),(1992,8117288054694178029595),(1993,102816283852946),(1994,106114483200145),(1995,1139547609419407541),(1996,14831935570),(1998,1134990677303287855),(1999,85772107898908),(2000,1094477526070386822),(2001,68726657990698),(2003,8929278100444950298674),(2004,138548935098415),(2005,75264672225056010184048814),(2006,47834258948118),(2007,54407565547911714012545164),(2008,8929291613443661979830),(2009,76473745663674068514472104),(2010,534854175943384603354314457224),(2011,1121499123834757286),(2012,1116998272919207993),(2013,138550948364315),(2015,85771570872346),(2016,9298212961026004484155),(2017,9298212957725321977899),(2018,833234658661392472),(2019,3691192337),(2020,1103514962096447634),(2021,837758051913515063),(2022,6979706897),(2025,563016481056284720),(2026,563016481593188412),(2027,3959873561),(2028,1121499123834757255),(2029,8781690634856765464745),(2030,12550750230),(2031,105562780344367),(2032,16980533461),(2033,12953198641),(2034,131407344877615),(2035,8560262142083443261511),(2036,1053939631262097546),(2038,98410049232921),(2039,999917878022512785),(2040,16040943662),(2041,544992185666773017),(2042,1121502421832769696),(2043,1022423230030520473),(2044,74960485185570012660121622),(2045,35738154893359),(2046,10133921839),(2047,106114617417873),(2048,1139547611231699154),(2049,864793393237590071),(2050,1121502421430042769),(2051,128655947431962),(2052,1053947876390699072),(2053,3691225113),(2054,1116992773616238712),(2055,56628540203050),(2056,8486322008206566809616),(2057,8486367065094702358570),(2058,8966144543353965183130),(2059,8965991420966634496134),(2060,589318098501967333686550683782),(2061,8412584594056007590023),(2062,8633859946850014077069),(2063,8965991420967171367046),(2064,960679253106959632739512737826),(2065,1022419930287661190),(2066,68916999808165584643080207),(2067,105562780327978),(2068,75263602025646816876462216),(2069,8412557569709195894923),(2070,7158178969948368552070),(2072,4362461226),(2073,102264245534735),(2074,15503966230),(2075,626472924476840515309997293762),(2076,56630687973431),(2077,139103053611202),(2078,282270278373146871829478203407),(2079,1026926829389455513),(2080,9335169527060293648564),(2082,8560307186325449662528),(2083,1071953479747092526),(2085,8486313016408595423303),(2086,810742502202146831),(2087,1121530462600626337),(2088,616566079062971041391935086764),(2090,12483526678),(2091,9298194926833534427207),(2093,76170812696499079711834199),(2094,1089973926376087722),(2095,133050571571222),(2096,6912925713),(2097,71333523232276441975726225),(2098,75264192533143952200892568),(2099,1121515066753458342),(2100,8929264559408224190609),(2102,8781708621766947348646),(2103,9298248970028995584061),(2104,1089950282311802929),(2105,8929061901823307538601),(2106,10201784459),(2107,8929093428119875035250),(2108,8412539555310954938520),(2109,1090000866960703602),(2110,30226540083128044206899206),(2111,549710666078516559728883187848),(2112,97317986623502),(2113,9298226487218318581908),(2115,1058448728111824942),(2117,68916889222287180860489881),(2118,68916889222287180860432529),(2120,58639802162356030840946826),(2121,9298023770806375309376),(2122,1121496924475957398),(2123,8781690634857772146863),(2124,824258249557745814),(2125,13355319343),(2126,63227757674522),(2127,95660733153294),(2128,9187505471138766872729),(2129,1071950180943773742),(2130,1139532766012219537),(2131,1035933472780713998),(2132,63227757641750),(2133,1071986469458690257),(2135,75263860392666485421891753),(2136,8670996634326321684648),(2137,69823878640316193571020947),(2138,9335147005214604370114),(2140,9335110969817562489005),(2141,623996742166720263963106812087),(2142,1094503917570973871),(2143,9150625516333640835238),(2145,68916999835184433292689550),(2147,14831730714),(2148,391858802280054798),(2149,63229099958298),(2150,139101174341789),(2151,1089998668675989575),(2152,133056611188762),(2153,9187523493234663153830),(2154,62870636662092568835793031),(2155,310372082495036793884206938244740000366728),(2156,1121530462129889328),(2157,8412557569709799964826),(2160,106114214764697),(2162,65287897906419076631494682),(2165,8781523983528879317165),(2167,136902151151792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575824 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e6e3c98acd0ff5 0x3e6c7ae892d0a61 0xd4468780ed00c6 0x174c2c18c5717f6) (w 0x119c20886ab11ea 0x170c6e686050d9a 0xa240f981eb03e2 0x11cc2a685510a72)) (q (w 0x2212496cbc30522 0x1816233846b0c0a 0x3736144800120b9 0xafc6e683f7106d) (w 0x37361b0829108e6 0x18146e68acd1045 0x14e414487a70d6e 0x11cc4968bc30aa2))) (q (q (w 0x2f843c946058522 0x14e43588669143a 0x2b364968bc30aa2 0x2f0c2a889710ed5) (w 0x34b44968acd11ca 0x2a52566cbc30c0a 0x2c2a696cbc30a72 0x1e541e18dcd8992)) (q (w 0x19a42a882891a5a 0x2b345e1892d0d62 0xfdc41646058c0a 0x1adc1b080f10002) (w 0x181649682bf0c0a 0x3f9a496c1c711f1 0x30c74285c30082 0x10616a84b71c56)))) (q (q (q (w 0x5a44a0810b1f25 0xcdc0b140c381de 0x34f47c94acd82ce 0x26ae4d585349787) (w 0x5cc0bf83c70f29 0x25c14581b102d6 0x2642a6855100ce 0x1e544ad90da9a5b)) (q (w 0x8e40b5817302fe 0xf1c6b983c29ebb 0x1f063e08ea89ae7 0x15642ae8a3f1599) (w 0xa444d54a3f8132 0x28fc7b883f7186a 0x36c15f82391eba 0x154429c86d51a5a))) (q (q (w 0xd84212855d0ab6 0x3ed41c481429357 0x3c74002800d001e 0x34c06c8239051e) (w 0x15342a485511356 0x10942ac855d0ab6 0xb946c885829357 0x50c31486d50c0e)) (q (w 0x25c075800500d6 0x3ae0f880d301b2 0xd5c06d908100c5 0x7a40a18067015e) (w 0x198c07580990066 0x250408586cd09a6 0x5a40b380ef0676 0x15242a8841b1356))))) (q (q (q (q (w 0x15642ae855b0a9a 0x2e415580da81d7 0x23d41ab8011012e 0xcc0f881f50286) (w 0x59c07789410216 0x15342a4855102d2 0x3be2ac855d0ab6 0xd8447a83f71055)) (q (w 0xb9615f80eb01de 0xafc17283f71061 0x3be07580ef06c2 0x156c0778d2d01b5) (w 0x2a5442e40ef8aba 0x23d43d080c110e6 0x34c06c8f1d0022 0x154429c80eb01de))) (q (q (w 0x3ae2ae855b0a9a 0x3be0f781f305d9 0x4400a8a03002d 0x1d4a00bc1730016) (w 0x157487242e58082 0x26ae0b982bf0ab2 0x2a0441b90b51881 0x1d5425b900913be)) (q (w 0x5c0b989ab105a 0x26ae29c80eb0aa2 0x1d2447a80a10081 0x15644d5879b0f2e) (w 0x156c07580ef0aa2 0x250449f83c48083 0x59a077c163159a 0x15442ac855d1c22)))) (q (q (q (w 0xab447383a89357 0x241c6698692947f 0x237c12f8a3f072e 0xae41198d51051a) (w 0x3d40a986d50576 0x152419b85510232 0x1544791411991fa 0x54c08c806282a7)) (q (w 0x46470881628233 0x15742a489ab0f82 0x1042a880eb0ab2 0x2b42a88ef88233) (w 0x3afc031415380c6 0x34ec75a415382a6 0x99c06188fd01de 0x54c15d82b904b6))) (q (q (w 0x1b5402081190186 0x15442ac855d0a92 0x25dc6a58fb48083 0x15742ac80eb0082) (w 0x3efa020c5510a92 0xd842a8817f14b6 0x3ae50187548187 0x3be0b9817f0f29)) (q (w 0x466415883111e9 0x15443d0879b11e9 0x23d23e0ca5b0d27 0x1f044d5c81d102e) (w 0x2eb43aa47c18232 0x280c3a940c38186 0x13407780c3147f 0x1042a883610f82)))))) (q (q (q (q (q (w 0x5cc0268a3e8187 0x1042a887951356 0x2314055907c8f83 0x14e4501875d0e96) (w 0x104026844302fe 0x1ce24d5c7c101da 0x39bc3324a3f93be 0x3044394acd90a2)) (q (w 0x277c56688f519a7 0xf440bf80ed0a72 0x1f0406189ab0d26 0x46402680ea8187) (w 0x1043e0817f0186 0x21744ef8c1e8187 0x3ae0fa81f30182 0x2fdc3f983a91e6d))) (q (q (w 0xf144a08a3f1dfa 0x5441f8187078e 0x3ac47a84150022 0x154429c804b0086) (w 0x30c2ac855d0a92 0x1f0634981730082 0x3aa00bc0170d25 0x1f0400b88f503de)) (q (w 0x5e29c869302e6 0x7a60f481e71dc5 0x1adc619893f15f1 0x2f240a98d591342) (w 0x15347718d3d1b5a 0x7a423185590aba 0x106c21280510092 0x154402080c3002e)))) (q (q (q (w 0x54c58e8c4e8f83 0x2f240b283610672 0x7a43e0810b1a7a 0x30c2ac855d0aa2) (w 0x12402884250836 0x2682085c041002e 0x25046a783310286 0x11a0f4c1f11f26)) (q (w 0x1adc0a188bd1862 0x3aec23185591342 0x340f48ee304c2 0x15342ae841b0092) (w 0x10942a880510a92 0x1f0602080c3002e 0x106c36a891302a5 0x15440288ee30092))) (q (q (w 0x1040618017084a 0x417449183a882a7 0x3b8c13087c102a6 0x1544085800d03d2) (w 0x15642ae854d0a92 0x144212841b0186 0x10400b804908c6 0x20dc4508c408093)) (q (w 0x402425b89df1502 0x1d543cb882d02e6 0x118c02684570092 0x154429c8041002e) (w 0x406c0a18fb4802f 0x31e2020c0010026 0x231453e875305de 0x2ef40318751015a))))) (q (q (q (q (w 0xffc1b080411206 0x338a020c00101e2 0x370409a80499206 0x280c020804d0ea2) (w 0x398c2ac85490aa2 0x5c6fc800101e2 0x3c0a020c8f50aba 0x30e0b580ef1392)) (q (w 0x37e406180eb0081 0x398c2ae85510a72 0x2b044004041802e 0x3c42a880410f36) (w 0xeaa00bc0170002 0x40f884010c0a 0x1324506880c8083 0x3d7400080f1218e))) (q (q (w 0x157420081f507fe 0x130c86340c38aa2 0x15447ae80c30cc6 0xce4198840103ea) (w 0xeaa061c55d07fe 0x5c0618001136a 0x3092075c55d0ab2 0x30c0758f031136)) (q (w 0x15740008dbd0082 0x4152020c0170ab2 0x28543d340c38aa2 0x2a6c39087a481d7) (w 0x14cc0b581731ec6 0x1e72075c0eb0992 0x14e406180eb142a 0x110c7ac40eb8aa2)))) (q (q (q (w 0x1df447a81730242 0x1e7442d87c310c6 0x5c29c883f10ba 0x1daa085c0eb0aa2) (w 0x42c0928787152a 0x5c2a8853901d6 0x5ac62c80ee81d7 0x261c3d2410b835e)) (q (w 0x266426480631536 0x5cc3ce876b0f4e 0x30c0d981af0132 0x4862a880170a72) (w 0x20641ca826915ad 0x82c04c835d056e 0x23bc0f586d51dbe 0x2b45948f9e82a7))) (q (q (w 0x36f40a9806303d3 0x154400b81210236 0x31d414a40eb81d6 0x187c39082632172) (w 0x3ee450741218daa 0x13cc5fb87b3024a 0x4400a877b13b2 0x54e20a800b0826)) (q (w 0x36f4600810b00c5 0x154427983110217 0x360a130c01701d6 0xeb40858ef31d3e) (w 0x42c2e989228217 0x15642a882610e9a 0x3e1c090815311ea 0x3042a480170082))))))) (q (q (q (q (q (q (w 0x11c078410b81d6 0x3e1c02081210216 0x1daa023c0eb0182 0x4946dd877714b6) (w 0x48607681af0217 0x482130c5d311e9 0x11c07780170082 0x387430143a98aa2)) (q (w 0xd64523907504be 0x11cc36683ad0cb2 0x187c6dc857f0c3e 0x3e1c2ae855b0daa) (w 0xd8448a8fb90182 0x10400b80eb0ab2 0x27ec3c243a98752 0x1f060d781250ed6))) (q (q (w 0x11c07680ef0752 0x11e2a880170a72 0x14e407787c101d9 0x27521d4c551002e) (w 0x3ec4e047c18cfe 0x244e6fd821309a6 0x99c0f28d451d41 0x3fe450c88bf00c6)) (q (w 0x2efc1e283c705de 0x3ee40a981af02d6 0xd7a0a9c0f11b7a 0xc4475e8bc30416) (w 0x15242a883a902a6 0x1f040f58041002e 0x54e2ac80eb008e 0x2f0c7c9857f1371)))) (q (q (q (w 0x156c2a886c91b72 0x3ac33a85590aba 0x38121d4c153008e 0x19d41d48dfb1226) (w 0x54c02380eb0a92 0x2acc6238a668753 0x1b3485a84d30bf2 0x1b541bc8aa50cc6)) (q (w 0x11c0a980eb0a92 0x244e22084648ceb 0x8fc11c8241191a 0x3c94105835706be) (w 0x36e4461857f11ea 0x1b541d486750d92 0x3ac06085510aba 0x156c02381530ab2))) (q (q (w 0x6bc58988188183 0xc440778f2300c6 0x11c07585510182 0x3066de80c2808f) (w 0x3582075c047002e 0x2ec403143a99332 0x6bc600816b0ceb 0x11c6de80eb127f)) (q (w 0x24fa023c01702a6 0x2322075c0171b7a 0x2e40fc80631bde 0xd7c1238269012e) (w 0x2f0c1e189171e66 0x15440758305078a 0x1042ae855b0a9a 0x202a075c04703e2))))) (q (q (q (q (w 0xd243048153890e 0x15361778fb917d2 0x91c2a6895b1619 0x6bc0b583c5078e) (w 0x277c78b454d9b7a 0x1e744fd88609193 0xc141e2816b1192 0x1042ac85390a9a)) (q (w 0x3ac0238551002e 0x3ac343833e81d7 0x3bc09040eb808e 0x134c5338361067f) (w 0x3e0434383090cc6 0x10400b85490aa2 0x3022a6c0eb008e 0x11c00b85591f2e))) (q (q (w 0x3ac061404781d6 0x154400b80410216 0x3b2060c0eb01da 0x154429c80ef13be) (w 0x329c41b40c381d6 0x11c06080c31116 0x5e00b80410a9a 0x10607789d701d9)) (q (w 0xee408d88ad1b79 0x1dd41e881af0242 0x3bc02087770ed6 0x3b7c84c8d508083) (w 0x2b408d835f00c6 0xbbc0d787fb0132 0x13243298ac11652 0x11e07788230f2a)))) (q (q (q (w 0x371a060c3d11721 0x2f843c980c38726 0x1ff2075c7a71ec6 0x20dc61a8be10186) (w 0x1b5479280eb0182 0x1b3c334804701de 0x5c47f80ed0082 0x3060608f1e8187)) (q (w 0x46c09a90990f26 0x3b407786d520aa 0x15cc22e816881d7 0x24144bf8e07160e) (w 0x1a4419c80eb1056 0x3bc06189850676 0x1043678669008e 0x11e00b88ff01da))) (q (q (w 0x3043d38b7b0f49 0x208c86588208183 0x11c30f89050182 0x3bc00b86d50da2) (w 0xd84737404781da 0x2784287880e8183 0x4b41ac88050f62 0x137408d81350266)) (q (w 0x411a061c5010a0e 0x3ae36a8099015a 0x35a085cc892119 0x2c4206bc1c505ba) (w 0x1d8c1e881df1cde 0x1d4c3ab875d0e96 0x326c06b87490eaa 0x1b5430e84950936)))))) (q (q (q (q (q (w 0x2b403180a101de 0x5c36888190132 0x1d4206bc2230082 0x6bc08d81351b56) (w 0x3b74332412181da 0x1b5406b81210216 0x18c05080ef11fe 0x1a1440c8099015a)) (q (w 0x10402380170d9e 0x356414880ea8083 0x206402080d79f0e 0x23fc36886cf0d0e) (w 0x1d42020c047002e 0x11e0d781351406 0x449682911889 0x3e02090c0170da2))) (q (q (w 0x4847c380011b3a 0x10458788ff0cfe 0x2b46c341df802e 0xb6c11c806307fe) (w 0x4847c381df0a03 0x19fc00b8b0f11fe 0x22943b041df8082 0x77c367454d8ece)) (q (w 0x367469041df802e 0x140407780410002 0xbe46d245018082 0x30946d48c3d0e5e) (w 0x3c0098009174e 0x307c6a88d4d0e0a 0x23fc36a8e63125a 0x10400080ed002e)))) (q (q (q (w 0x3e020efc50103be 0x77c02085018002 0x1d5476e80628083 0x77e04c87fd015a) (w 0x138426e87711271 0x1b9439487310a8e 0x17cc234846d0db2 0x5fc2648a3d0a6e)) (q (w 0x4b43b687790f0e 0x1ae444d8133024a 0x151e0768041031e 0x3b21d5c0010755) (w 0x35c864472992e2 0x1e143688a3d08d6 0x2c3c47f8f87151e 0x2645f2477982fe))) (q (q (w 0x46c3bc88c51ce2 0x3b439487731136 0xeaa2a3c0170a8e 0x5c58781c107be) (w 0x151c6da889a8e53 0x1de639685728a8f 0x8e4356839b0e0a 0x10041ff86d10d9e)) (q (w 0x1ab600b90cd0382 0xdac0d98b5907ed 0x2ae461248198daa 0x1d4c0df8f311dba) (w 0x18c0b580990142 0x1b5460081af0366 0x20643fd8041002e 0x151c3ba8dbb1026))))) (q (q (q (q (w 0x20942e88b5e9033 0x5c40988191976 0xeaa2a3c54701da 0xffc35686cf0672) (w 0x10400b85470382 0x1a5408981888a8f 0xe7c3678f870026 0x27b486686ad1cc6)) (q (w 0x151c0dd801711fe 0x12c00946ad8082 0x3dc149809502c6 0x6240d181a9001a) (w 0x1a544c084270226 0x337c046810a9033 0x6ec00b88ff0352 0x3952456c0410a8e))) (q (q (w 0x311c0318fdf07ee 0x10b431489e30bf2 0x15cc33384951912 0x4240ae88dd09a6) (w 0xe4c1198665115a 0x6ec47f86d503d6 0x182435680410a8e 0x5c36786850da2)) (q (w 0x2f342df48c986c2 0x3f7c257845b053a 0x18c2b98451015a 0x574068842d11bb) (w 0x249c6e48b1f02b2 0xa4c0d28bc10352 0x35642aa8a8f0522 0x1ab436a88c91f0e)))) (q (q (q (w 0x6ec36888190d0a 0x1b3c47f80410a8e 0x42c46e4159802e 0x372458f89f9085a) (w 0xa4c14681a51782 0x1b542aa8a8f0522 0x1042a381bb11fe 0x1b3c34286d10d5a)) (q (w 0x1a242df415d802e 0xa8c81381f912da 0x6942848f3d087e 0x108424a849b0ae6) (w 0x6ec36a86291fbe 0x1ab405682970cd2 0x5c2a386cf0da2 0x3cf40d245558082))) (q (q (w 0x18a4290843f0936 0x1cb411e85730b7e 0x1554031820f1a02 0x1042a381bb0daa) (w 0x2f422aac0170da2 0x134c2aa857f129e 0x151c0dd8cdf0212 0x5c36786850082)) (q (w 0x3cd40aa87788aab 0x13f2344c6d51b56 0x151c0aa835d03f2 0x12bc14e4155815a) (w 0x18c05681550ae6 0x134c3a68bd10d12 0x15543428cdf0212 0x20640ac815d1f0e)))))))) (q (q (q (q (q (q (q (w 0x151c0dd86d10d9e 0x55600b88ff0082 0x2e0c04a806b0c0d 0xa8a2aac8c1034a) (w 0x18c07586899fbe 0xd5c0fc820b0462 0x3cf404a81a48ef3 0x1de40b38143000a)) (q (w 0x17e44fc842d00a2 0x18742aa84150cb2 0x1a1435686d502aa 0x5747c38cdf0212) (w 0x1b44367881902b2 0x23fc02085470376 0xbbc1de4155802e 0x35ec333817f048e))) (q (q (w 0x42c20a8413102e 0x151c00b88ff0c3a 0x6945e089268217 0x18a424a849b01a6) (w 0x3e1c0aa804b0216 0x1b3c40c868502ba 0x6ec00b88ff0da2 0x207a085c0410a8e)) (q (w 0x556050859d118a 0x1b3c6e486911159 0x5c0f88eb90222 0x44602085470376) (w 0x1c120acca4d03ed 0x10b47be8629074a 0x182425788ff02b2 0x148c2b986d1092a)))) (q (q (q (w 0x1a2c02085470376 0x44408580170d9e 0x3ac704829c82b3 0x16140d28dc90f22) (w 0x2a3c3028293051a 0x1b3c1ef849502b2 0x15cc25786d50da2 0x5c088810b0a46)) (q (w 0x10602085470376 0x3eca085cce100c5 0x132481c41118f82 0x2144424880102b3) (w 0x3104715876082bb 0x38ac3b24547886a 0x169c6f64555906e 0x13243298507068a))) (q (q (w 0x396c40185470aaa 0x8dc5b280f102ba 0x242c35b86690b86 0x1041d28ac913aa) (w 0x3d1c780415d802e 0x182452e434591fe 0x300404c810a8a8f 0x36f4085c6d50366)) (q (w 0x104120823716ca 0x1a4681281b28d17 0x29046de86b70466 0x4441a2815d0d16) (w 0x5c47f80411572 0xdc15d8ce28223 0x8cc6de869082bb 0x5c55c88ff072a))))) (q (q (q (q (w 0x1d32345c5230082 0xde46d986cb206e 0x5c47f867f17ee 0x3c46de88ba8d5b) (w 0x1b2e2ea823716ca 0x3c45b28c01049d 0x55c0f447799176 0x1dc43c1415791d6)) (q (w 0x18c0ab81250f0e 0x3f645b2830f0416 0x1de408d8dbd212a 0x148c28c86ad002e) (w 0x55e34580410a12 0x29bc4d3861d0b09 0x23fc36a81571e56 0x1ab4365851f002e))) (q (q (w 0x1424291868b0a32 0x44400b86d10082 0x10400b8ab9068a 0xdc71c81da8223) (w 0x83c5e3823d1d2a 0x5244c3858312ee 0x52636a82691a06 0x345401b824118d1)) (q (w 0x160c1098e390172 0x1b5425684670c0e 0x55e02081490132 0x2edc1208e950b05) (w 0x1a2e0028d150422 0x10bc3458e390171 0x55e020814902ae 0x23fc1208de11b25)))) (q (q (q (w 0x4102345c041002e 0x5c21f86ad8846 0x84c3458c688d97 0x1a2c2c1838e8d17) (w 0x52403186d50d96 0x5c02083450222 0x170c84d8e94871f 0x6fc04b468b8c7a)) (q (w 0x1d6a04bc0d501b2 0xbbc04b8d551ece 0xc401d88a911de 0x3f7a365c4af000a) (w 0x8f4121863f012e 0x12dc3658c690b86 0x180c304868b095e 0x15d410886d508ee))) (q (q (w 0x1b2e0028bb70b06 0x2c36584210d75 0x18c47f8157071e 0x10400b83450292) (w 0x55e02080171942 0x5c0ab80011941 0x12bc04b41578082 0x30f43458031047a)) (q (w 0x1b544578a6f1c3e 0x25e81890128063 0x372c25582010fc5 0x2b48228833099a) (w 0x7344168837105e 0x7e401885db2062 0x108c26b90271d1a 0x182430e85f90d2a)))))) (q (q (q (q (q (w 0x9b447f86d10d9e 0x5c1a2814900c6 0x4440ab82470082 0x18c0e38ed28063) (w 0x55c0188001146a 0x5c47f83450292 0x72417340318082 0x25a0a4c3fd07fe)) (q (w 0x3a340fc8d1906ae 0x9a42fc814900c6 0x1b3c1e18339048e 0xc40f686d1130a) (w 0x44402080170daa 0x10d406185368063 0x221443e89df0992 0x5ac537848710c2))) (q (q (w 0x108412383c50bc2 0xce450081ed130a 0x1b3c56b86090c52 0x1042c286d50da2) (w 0xc600b81110062 0x2212061ca0d12b9 0x52624388611c9a 0x199c3d982ef1d99)) (q (w 0x20fc415885513b2 0x2c2098011002a 0x280c0ef4157882a 0x8060d781351652) (w 0x16fa173cd7f087d 0x84c44a838f8482 0x300409a8f06899b 0x421a2fcc0ad01e2)))) (q (q (q (w 0x202a345c099015a 0x1aee65c87a51582 0x1b2e5948a3b0f25 0x10bc62085d71141) (w 0x2ba484687768baf 0x12ac74284af0eaa 0x1c26988f70ffa 0x8023bcc82b105a)) (q (w 0x1de479c879702e6 0x1874345842d0bae 0x1a1433486d10daa 0x1043678687068a) (w 0x23fc41680311056 0x8060888839002e 0x7e404c80ad2145 0x5ac09a834d036a))) (q (q (w 0xf0c1e387fd05de 0x20d42438247117a 0x10436a882d0402 0x5c36886090062) (w 0xb6c53090c28403 0x175e04c80ad00c6 0x1bec1778977156d 0xd8411983492186)) (q (w 0x2ffc16d872907fa 0xd1447f86b91be6 0x10401886cf0d0e 0x40788135002e) (w 0x1a2e1718e748c3b 0x392411c8d8707fd 0x175c30e8ab105de 0x1b3c343834511fe))))) (q (q (q (q (w 0x4d400b80410062 0xeaa2ebc00101e2 0xd1408890e10382 0x10401886cf0d0e) (w 0x175c58843ab802e 0x1a1c1a2868b0002 0x5c02080310d9e 0x2b400086ca8baf)) (q (w 0xeac2eb8bf300c6 0x5c020800101e2 0xc445e188a88757 0x9a481880628baf) (w 0x1041d58201048e 0xf0c32c83908c3b 0x1b3c020861d0723 0x14da30ec031002e))) (q (q (w 0x1a2e056846b2192 0x3b34405472981e2 0x3c439488870ef3 0x1e4602380f08e53) (w 0x1ca40318c2b05ba 0x5ac1e182ef0daa 0xd140ab8201078e 0x187400b86cf0d0e)) (q (w 0x10408880310756 0x299424387628f83 0x80436886090fc7 0x5c30e87c1048e) (w 0x15d435d48198756 0x351480b81d71a2e 0xefc03a8ab11032 0xd140ab86d10c12)))) (q (q (q (w 0x187400b86cf0d0e 0x3c402080310756 0x76235dc7c10222 0x22fa40cc2671a8a) (w 0x126c6f781c51f72 0x206457080630c52 0x80434286d11912 0x1b3c343834502ae)) (q (w 0xeac30e801711fe 0xc45df87c10222 0x1f8c02086bb078a 0x1b4430487c1048e) (w 0xeac30e80170402 0x407c11c8c8a8403 0x22a475e85d71ade 0x18740ab82010622))) (q (q (w 0x1b3c34383450756 0x5c36a81110062 0xc4431140318082 0x10401886f905de) (w 0xf7c0ab4111802e 0x35cc86681111f62 0x1b5461682b90836 0xa341488a8f1526)) (q (w 0xc400b80410da2 0x1ca4345883482af 0x3ec41ef80630242 0xbbc5478a9301e2) (w 0x1b44723816b0df2 0x55c0208031002e 0x4845e281108243 0x391c148828d02d6))))))) (q (q (q (q (q (q (w 0x5c02080310da2 0x16f404c83c0802f 0x114422d81b1069e 0x1fa44d3856b1afa) (w 0x161458d80170dae 0x19a454981f305de 0x5ac1488a8f0d9e 0x1b4414683c3078e)) (q (w 0x5c4f48f328063 0x332c39a81e88083 0x44620f80170302 0x194c26789f70291) (w 0x18f40d88d290156 0x74408882971256 0x79c02b8b7700de 0xebc13b81f30082))) (q (q (w 0x2f2430486691526 0xf1c0b583c305de 0x1b4454786ad051a 0x15ac2578695083e) (w 0x7c436780311302 0xd445fd4031802e 0x106549861f04c6 0x1a44d386051555)) (q (w 0x61c54981f30022 0x18cc6d6825b078e 0x7c400b8c330dae 0x1a602080310aa2) (w 0xf1c0b5853921a1 0xc40208069051a 0x19a429c89f280d3 0x30ec41641118062)))) (q (q (q (w 0x174c35b83610222 0x2a4c0f88695134e 0x5c36b86310a92 0x7cc47a800100d2) (w 0x2e4c43041118062 0x237c1e3816b13be 0xc402085390222 0x386445a8b928223)) (q (w 0x264416583db07ee 0x20dc3d387f5110a 0x9dc08888710faa 0x16642a88539067a) (w 0x1a400b86d70c62 0xed400080310082 0xc601880410a72 0x27442d9828d1aed))) (q (q (w 0xc436b88bd1d3e 0x34c1744031802e 0x43cb4041851e 0x1a61b9837f0f26) (w 0x30ba088c3971519 0x22f2090c7551fbe 0xc8c57341498516 0xfcc1fa827d01c2)) (q (w 0xeea070c1950326 0x3c3a0abc17507a2 0x1a43b541819b56 0x1054208860680d3) (w 0x7463178b1d04d2 0x28d20f4c4470e45 0x8061e283c7061a 0x17aa097c12f05ed))))) (q (q (q (q (w 0x169213ec47d0906 0x241a17bc22f044e 0x207a191c31301ee 0x202a1a2c8210aee) (w 0x3f1c3b2435198de 0xed662084ac8757 0x16a21e0c62d187d 0x15d41ea812d03fa)) (q (w 0x31045db883b036a 0x5c13d8247049a 0x20a441783b9077a 0x7f60bf8833105a) (w 0x18c058859d0ea9 0xd7c40982ef03fa 0xcc00280991382 0xdc1e08833105a))) (q (q (w 0x31dc28341fd806a 0x310425584ad096a 0x20bc04c80b10eaa 0x93641680190f72) (w 0x5fc1eac70b04b1 0x6d413c817d173a 0x18c23ec96f180a 0x7f43fe8135049a)) (q (w 0x1ee441485e30132 0xf04419882d0032 0x204a0fec035006e 0x6d43fe817f1382) (w 0x9363dc882908fa 0x4d43fe89c11edd 0x178c04c8063049a 0x20cc41680330032)))) (q (q (q (w 0x316c01a80370782 0xe2461a41fd83fa 0x20d423583b4849b 0x170c7e68754876b) (w 0x20cc25b8f6a88fb 0x114c216449b8eaa 0x10c7c244539766 0x3b043058882896b)) (q (w 0xb240cc45498bde 0x21844eb87848333 0x16a67f48c228593 0x211c3e688690331) (w 0x350c42d45d78ec2 0x18162c7858910e2 0x18763b3897b0ed1 0x222c4468fd31109))) (q (q (w 0x9046a7462390fe 0x18ce2c9835d06be 0x1a16000835d0a4e 0x33e234aca4b07ed) (w 0x3fc4e846ad800e 0x1aee18889d91c62 0x366237cc8bf1df5 0x1cd2394c6c316fe)) (q (w 0x7b44d14735802e 0x2fbc10c8e0e8f83 0x16e41208d188fc7 0x118c12185e08fd3) (w 0x211e01783f29033 0xddc1be869f154d 0x22b609d86ac8d3f 0x1e5c00083670f25)))))) (q (q (q (q (q (w 0x1e7c3ca802f07ae 0x3a021b3c6b90f1a 0x267c2e78b950642 0xf5e30b866b0d46) (w 0xc9c1b383af07d1 0x1cac38d83d70d3e 0x2c8c30b86150e46 0x1e643c6879f0ff2)) (q (w 0x193a1b3c66b155a 0x1ba43998579098e 0x2c8c1938617172a 0x1e643c6879f0ff2) (w 0x1a84117866b155a 0x1ea433588a50d4a 0xfbc6cd879687af 0x1a8c3218361057e))) (q (q (w 0x145c2e6844b0ed6 0xd9c285879c87d3 0x19ac1eb87f907d2 0x1afc53243678f52) (w 0x1d243cb82d507ea 0x1c8a1ebc1c5038e 0x2b2c29d83e98a7e 0x1afc3ed85cd0b9e)) (q (w 0x131e3cc878d0f3e 0x1f4c21788af20ad 0x17fc09f84670842 0x1e74264864f0aea) (w 0x2e522e7c7a10daa 0x277435083770a76 0x18242e7856d0a12 0x131c59986c30f4a)))) (q (q (q (w 0x14e435c87990f1a 0x1ea4335836707ae 0x1f2421a8b6687af 0x132456c85070c9e) (w 0x1e7409a853f08e2 0xf5c3cb80010f26 0xd9c33587990f3e 0x144c3ce43678f52)) (q (w 0xd9c034876b13ba 0xb5441a43678f52 0x19c449c43d78ec6 0x11ac37289e10e62) (w 0x18c484b44c788da 0x17fe1848e308b9f 0x26415590cf0955 0x74c4fe87d08557))) (q (q (w 0x1cfc237469f839e 0x3064463864908df 0x2ccc30582f10bda 0x231c23746bf87a6) (w 0x1c6e1b188e088df 0x1afc324873d0c7d 0x138417885ed1832 0x8ac24083d31666)) (q (w 0x113457942f18c16 0x18fc1b4848105e2 0x2ccc27088d11336 0xbc6305822b07a6) (w 0x27aa226c5e9094d 0x112422686550a52 0x138443a88530e46 0x182c11583d31666))))) (q (q (q (q (w 0x15dc5b54449904a 0x18ec224841708fe 0x182c23788c70456 0xb4c3ec82cf104a) (w 0x28cc581441790ea 0x11bc17c84170893 0x1f6417886bf118e 0x2ccc270887510a6)) (q (w 0x221c305822b07a6 0x8ae412871b104a 0x6cc0d7809d02ed 0xef418083ba813b) (w 0x39740458cdc85e3 0x15bc56e8c89134a 0xc0a180c551002e 0x26a473b8765095e))) (q (q (w 0x3aa181c85110e6 0x105e4cd8c67057e 0x1cac5ce853b1725 0x10dc21a857b0e62) (w 0x1136438884f0faa 0x12b426284cb14bd 0x12c4259844d0fa6 0x121c4e38247082e)) (q (w 0x213c3ea886308d6 0x1136446860b10e2 0x11be29d84c51535 0x7040df9071106d) (w 0x14a65d18e228903 0x32022f4c1250bed 0x1926134862f1b16 0x1e1c0dc8b290f4d)))) (q (q (q (w 0x44068c010246 0x1afe3b287f5013e 0x44068a891305 0x14c11d84028e37) (w 0x5860b0816508c2 0x1c844428d5518cd 0x1c6c3c3816120ee 0x1fd43b2809f0d7e)) (q (w 0x3e407e800705de 0x2ef483b40fd81e6 0xfec7ab41618386 0x1fd20b0c1c302c2) (w 0x1e1c11dc1231802 0x3f40b08001101a 0x3f607c830b01e6 0x586000823b1019))) (q (q (w 0xa840fd82c30dc1 0xf1c7288247054a 0x1f5460081b102de 0x44068871109e) (w 0x6e43b2809f0f4e 0x5843c383ff0386 0xc64198831d0fea 0x1fd204fc00101fa)) (q (w 0x27e1e2809f1bea 0x70c5de907707fd 0x3f63fa8dff0eca 0x27e07e816b013d) (w 0x1e1c00088db1019 0x27e3fa80ad013e 0x27c3fa8e711045 0x3f60ce8168813f))))))))) (q (q (q (q (q (q (q (q (w 0x5860d780e70a6d 0x213c3ea82cb1771 0x27c41b87f510e2 0x5860bc8160813f) (w 0x3a20b7cc5b013d 0x16c195801b0766 0x28340a6814f0692 0x203409a884f196a)) (q (w 0x120c30d401b8a26 0x7ee091851c8373 0x8ee08d8c1b013d 0x27c42888f30e71) (w 0xcc39b423b8476 0x402c3c342c38072 0x6cc81e81ae8657 0x2fc56b43fb909e))) (q (q (w 0x96c62789ad066a 0x1404f83c5078e 0x46c0d7816b000e 0xc0a05fc16f0476) (w 0x182c243423b8376 0x22cc442888d08c3 0x5bc08d81af02d6 0x2e0441b40bf817e)) (q (w 0x27c3188e248a3b 0x27a30dc17107b2 0x1e9c0b883d91c4a 0x112235fc823111a) (w 0x2ac4d886e70b92 0x265c78a83250a86 0x221407282531666 0x18bc1dc83bb035e)))) (q (q (q (w 0x1f5430d887f0d7e 0xf6404f8871109e 0x208c3d38171111a 0x2e045018c1c84a7) (w 0x94c0b882bf013e 0x390441187a7111a 0x704129c8230f4e 0x11261e983ba87b3)) (q (w 0xc022a1c39706b1 0x186e42888730902 0x1afe12d803120b9 0x353c56b820b1f6d) (w 0x1c6e62683c31402 0x1c8604f88512121 0x1c8419c8bd315ad 0x27c439871b04ce))) (q (q (w 0xfec1a4471b989a 0x1c6c40687eb0246 0xf441ed80bf0d7e 0x186c3c387a7126a) (w 0xfdc16a87650e6a 0x21c43ea801702de 0xf6e04f885110e6 0x208c84c83d30f95)) (q (w 0x22344398181183e 0x20dc04f8dab002e 0x4b47d643fb8002 0x113444244cb8996) (w 0x208c00b809f04d2 0x5fc41183c702fe 0x91c224444d82d6 0xb6476880eb1046))))) (q (q (q (q (w 0x203400083fb106e 0x46c3b280990f0e 0x280c0d889d7141a 0x2234431844d035e) (w 0xfee36a809f002e 0x1b9a224c331120d 0x319c05380ab02c2 0x7a663281e908d6)) (q (w 0xfca0b7c3fb02dd 0x231c5658b330652 0x186e1fd86d6889b 0x1c6e1fd8ceb013d) (w 0x1adc58685d9183d 0xf64240851c8e43 0x2d644bc425384a6 0x2e7c83743d986da))) (q (q (w 0x1476428887311ea 0x6ec3d383e320f5 0x1e1c291851d0ada 0x222c1fa83f706d6) (w 0x2232395c3fb12f2 0xafc396899b0f5e 0x1cb6257888510a2 0x71c0e483ab0f0d)) (q (w 0x1cb639684010e73 0x184c1b68369024d 0x1b1436383f309ae 0x14e428e842d1732) (w 0x21c43ea856d1386 0x22141fd885110e6 0x2bbc3b24127906e 0x266c58182d51a52)))) (q (q (q (w 0x12bc38d885110e6 0x20dc44281270c27 0x3ee435341278e5a 0x146428d888b1a52) (w 0x1caa28dc5090e36 0x1254395c76505aa 0x15b428d842d1912 0x21cc093888d11ea)) (q (w 0x20dc19e83fb10a2 0x294439541278e5a 0x2144439842d1912 0x49c2b48ccb07f6) (w 0x208a28dc72d106e 0xdac6e98349168a 0x1e9c3c3812315fe 0x49c28d81bf038a))) (q (q (w 0x1e1a093c72d106e 0x25e41b5888b0a46 0x71c195451b87ee 0x1e9c4468f4f106e) (w 0x15ac5d0853911ea 0xfec42888730ae2 0x2aa2195c127110a 0x3d3c41b8df11aaa)) (q (w 0x15945cf888d0f4e 0x2144439853911ea 0x15961958885013e 0x49c2b287390add) (w 0xdac5ae456987f6 0x1e1c0918aff0366 0x146c16a8765038a 0x15942b78569106e)))))) (q (q (q (q (q (w 0x213c3ea832b0a12 0x49e09383fb10e2 0xc0c431801b1115 0x22344f387a7037e) (w 0x1e1c1b583f307b6 0x221419e83fb0c02 0x8ec3d3401b824e 0x29c211dc3fb07c6)) (q (w 0x1afc39043038aa2 0x8ec4468303126a 0xd841b5888b0f0e 0xfd41fb89790a36) (w 0x27c00d876505aa 0x6e093888507f6 0x142411dcfef0755 0x21fc1fd837311b2))) (q (q (w 0x6c41b81270e36 0xcae0e385fc8607 0x20dc195823b0f0d 0xfec09384210036) (w 0x222a11dc87310a2 0x20dc19587870606 0xfec09384210036 0x8ea181c87310a2)) (q (w 0x49c2108303134e 0x34a211dc87310a2 0x8ec2578b0308b2 0x49c442871b111a) (w 0x21fc22788628477 0x12bc181c8850e36 0x154480587a68757 0xfec210832b0f0e)))) (q (q (q (w 0x417a28dc87310a2 0xcf42b781c91b7a 0x6c41b83ab0656 0x21441fd81270842) (w 0x8ec1d5851b10e6 0x6e093801b106e 0x223432482531045 0x49e38d8583013e)) (q (w 0x236200dc16f0035 0x3fcc3c3416f86e6 0x21cc4d389f91116 0x20dc38d887f10a2) (w 0x142400d880d0002 0x55c07083b88477 0x21c4411893502ea 0x6c4068001106e))) (q (q (w 0x35f43d740e18f4e 0xfdc32083610c12 0x4257883710a2 0x1d3a129c01b101a) (w 0xb543b28c890a32 0x1c6c428887304a6 0x6c4068001106e 0xeae1ed83f284a7)) (q (w 0x155439a878706fe 0x21cc129888b1a52 0x2034000883710a2 0x20da129c71b0036) (w 0x6c40680010756 0x155439a87868757 0x214443985c506fe 0x441b871b10fe))))) (q (q (q (q (w 0xc0a1edc01b101a 0xc0e1fd809f18b6 0xd841ed87211115 0x154407080310756) (w 0x21cc2b5853911ea 0x203412983fb10a2 0x17a443142538036 0x21cc6aa87350f0e)) (q (w 0xc0c38d887f10a2 0x1e1a129c2530a12 0xb541bf876506e2 0x21cc44586231926) (w 0x94c41b83fb10a2 0x2034000871b0a12 0xfe459943038036 0x11341f7873f132e))) (q (q (w 0x223441b88710faa 0x6c406800104a6 0x170c05f8b548757 0xeac5c0863f1046) (w 0xfec1b0837506f6 0x6c4068001106e 0x1a6c129888d0c16 0x279c24087a6817f)) (q (w 0x148c3c380bf07ee 0x20dc09388850606 0x223400d880d0002 0x2fe1fd856f04a6) (w 0x265c0708a751109 0x10842a784990a3a 0x27c05f85390476 0x441b871b0b06)))) (q (q (q (w 0x94c446801b101a 0x2e043248822817f 0x1d9430982d5110a 0x160c04f823b097a) (w 0x203400088370e36 0x2fc129888d0036 0x188c3058be2817f 0x208c1b08649110a)) (q (w 0x160c04f8b8107ee 0x2fc129888d106e 0x6c40680010e36 0x6fc7a787a681c3) (w 0xfec2b585710a72 0x1d9405f8253111a 0x441b80e105aa 0x18bc442801b101a))) (q (q (w 0x3d3a093c09f0c36 0x171c3d387230a8a 0x322458184d713d2 0x22142268127095e) (w 0xb54169862f0eca 0x223405f80e10c36 0x2034000883704a6 0xfec38d887f0036)) (q (w 0x21c44398851013e 0x1d5200dc7d5109e 0x3a6c16c846715da 0x26441882391a9e) (w 0x85c31882b70e6e 0x1d5204fc00104d2 0x46c77780af1432 0xc3c04f8bd71a2a))))))) (q (q (q (q (q (q (w 0x410b87371056 0xaaa04fc2690786 0x99449540bf8b86 0x387a070c9070236) (w 0x144c41c8a791b46 0x49e000882d042e 0x364409389210cf1 0x1ddc07d825f0236)) (q (w 0x38413587bb0272 0x19e2093c001120e 0x279441687770a26 0x36bc1c583391072) (w 0x4e409382bb0472 0x97c13587bb01f6 0x18c410b883101c2 0x3644483811b0002))) (q (q (w 0x368c33b883881c3 0x17043bb882d0b86 0x4ec62983c11d2a 0x384002803b0066) (w 0x44838d9106c2 0x38604f8631042e 0x18fc1db82850dc1 0x1a9c1c083bd02ee)) (q (w 0xafc74a82470b86 0x64645803b1b02 0xc6c51687bb063a 0x85c41788290f72) (w 0x38417788130c62 0x2caa093c001013e 0xeb447782bb0132 0x418380f919b2)))) (q (q (q (w 0x38404f8631042e 0x41d4093423b828a 0x27c10b823b145a 0x1a6c0a28001105a) (w 0x12dc05f8642824f 0x2fe16c8755057e 0x8ee12f8c53056e 0xc1c66c8395186a)) (q (w 0x3843188217001a 0x40938839013e 0xedc35e865084a7 0xef45cb8e7b0c7e) (w 0x170412385c30aea 0x6401d8d811d2a 0x2ce45ef82bf0f76 0x7b40f8831d0716))) (q (q (w 0x20e4129831b145a 0x166441487b9024e 0x204c2f18631042e 0x27c00d80e105de) (w 0x3411d41278002 0x419c58b831b186a 0x49c28485131072 0x20b40708631042e)) (q (w 0x24aa093c001013e 0xc1c7b88c35017e 0x27c83980e11062 0x2f7a05fc0010fca) (w 0x2fc18d81d903e2 0x18c410b882b20e6 0x49c3bb88ad01c2 0x27e00087e5013e))))) (q (q (q (q (w 0xadc19883932161 0x49c3bb809f1672 0x38431882171062 0x341204fc0010fca) (w 0x2ce415b8c870482 0x2fe31882170002 0x3dc461a8291123d 0x15fc18480bf047a)) (q (w 0x85c00088311886 0x43f2809f01c2 0x20d423584ac813f 0x1f942e7842f013e) (w 0x27c2c280990002 0x85c3239066817f 0x1f9404f85850b9e 0x345168d190002))) (q (q (w 0x2fc15d89691ee2 0x18c410b88311e32 0x43f2809f0b0a 0x33a47ed8c8a817f) (w 0x96c1df8d4f0c66 0x85c418882b017e 0x27c2c288e30c62 0x149a05fc0010fca)) (q (w 0x413981e70272 0x241c01d8d9e81c3 0x27c2c280bf0b9e 0x2fe00087e50c62) (w 0x161459a86311b3d 0x43f280bf013e 0x49e68d8504817f 0x196471686cd1075)))) (q (q (q (w 0x3b1448385751a02 0x91c3dd8c8b190e 0x18c410b82b719ae 0x2fc04f88350fca) (w 0x16843aa423b8002 0xaae2178e8484a7 0xafc12983039252 0x8ec00087550fca)) (q (w 0x8f4181423b92ee 0x24ac144875505da 0x18c410b823b0576 0x93211dc0010fca) (w 0x1d52126c0010472 0x8ee000823b0142 0x20b428981270d4d 0x9341c587771072))) (q (q (w 0x241c6c8811b06c2 0xb6416e8c350612 0x8ec05f80010fca 0x3844ad83ac824f) (w 0x38b441d424d8002 0x9341c58d5908e6 0xc8c1238b39106a 0x15d44838139013e)) (q (w 0x2fc3dd8313187a 0x85c41582b719ae 0x8ec0938bab0c62 0x263a126c0010fca) (w 0x326c41c8dfb0a26 0x20b43bb824d072a 0xc4c48380fb0272 0x335c5d583610f76)))))) (q (q (q (q (q (w 0x2fc11d81271672 0x1f9410b8631013e 0x18b474b409f8002 0x33f431b829e824f) (w 0x7fc1668bec8477 0xf7c1308922849b 0x9862a8856c84a7 0xa7e1e987cf11c1)) (q (w 0x6a181c577138d 0x2fe400d43078782 0xc6e00b86d6861f 0x3d4a191cd791899) (w 0xe0604c80011b7a 0xff41b0898f1899 0x41444c18cbd101e 0x3c41778ed911fa))) (q (q (w 0xf1400083fd06c2 0xe068758d6b0702 0x8cc1df819b1e05 0xaea0cdc8fd1d6a) (w 0x43ac615819b0702 0x2cb43a8438187fa 0x36f476c80b11306 0x5ac03782ef119a)) (q (w 0x3c41598ef10786 0x18a4210843c8567 0x13cc0f286d1007e 0x375478183bf1a2e) (w 0xeae76d80f083cb 0x3c41d58a7d1d21 0xfc21e8cb70002 0x7941e282ef119a)))) (q (q (q (w 0x24440008361016e 0x3c0c11f82330d72 0xad413383fd1baa 0x244478182330566) (w 0x35ac1fe83610d72 0x4318878f1baa 0xf7c273900083cb 0xacc0e389548567)) (q (w 0x1e3c0f2825b078e 0x79620083fd0002 0x79487589110701 0x6b20f2c3fd0d72) (w 0x4a40cd82bb0132 0xff435c89110ef6 0x40f2880101e2 0x2ed40a0419b82d6))) (q (q (w 0xf120d6c3c3188e 0x1dec0d6819b1fda 0xd8447e86b91222 0x794000880107fa) (w 0x7ac50b90148337 0x21220d6c0011002 0x3304318837913ea 0x21540d689110336)) (q (w 0x104c00880152002 0xff40f284150016 0x23f435c800101e2 0x2ed43438c4a8337) (w 0x66c16d82d71e06 0x10542088c7c8337 0x313400b8c5a835b 0xb7c000879083cb))))) (q (q (q (q (w 0x79419a83c502d6 0xc8a0f2c2db1e06 0xff44d78c5d04d2 0x7960cd800103ca) (w 0x66c0f2825b20b9 0x476a419b8002 0x30cc1d181e58336 0xa241fe81f1051a)) (q (w 0x305a159c00120ba 0x19fc62242db8336 0xa2600088df0512 0xf1c0b580011a41) (w 0x41fa144c2b30512 0xcac47a89f908ba 0x61c79980110286 0x23e451a85511792))) (q (q (w 0x23f400081c70402 0x2a4c00b82b303e2 0x30343a841878512 0x91c03180011796) (w 0xffc0e182db078e 0x66c0c381e5121e 0x3cea0c3c00101e2 0x30e400d419b8b2e)) (q (w 0x79614b8ab08387 0x1934144c6670035 0x4042159c4c30aea 0xa8615282a1059a) (w 0x362a16dcf2b1091 0x15fc2ee43238afe 0xe065ba801a8657 0x29e21d5c13501e1)))) (q (q (q (w 0x239c00d43c1802e 0xfe671985c087b7 0x221a1fdcc910035 0x2ad400d447398ce) (w 0x20ec7ea88348903 0x14e41ad8d4689cf 0x91c20b84af0ae6 0x182c4e384870aea)) (q (w 0x1784120816886b7 0x3b9c3bb44179032 0x46c09a81250ffa 0x20c46d881af1026) (w 0x5c41d8173105a 0x13cc5c9883489e7 0x5c41d81730a82 0x1b547688f0e89e7))) (q (q (w 0x13ce27987968a37 0x14761d28ce10d6d 0x2f408286ed0105 0x2e64262828300b2) (w 0xfd40ca81930d8e 0x2ca41f1854115fa 0x5cc0d7812d15ee 0x342c123829480b3)) (q (w 0x35c41382f1011e 0x3b7c28d87131f0e 0x29c03187690dca 0x1e2c7d48d971406) (w 0x1643ee88571022 0x26400f811b025a 0x2b045948af7035e 0x10a400b864502e6)))))))) (q (q (q (q (w 0x304423408388f6 0x3b7428d802f0f2a 0x2643b580630e92 0x1a2c501811b0f26) (w 0x6bc50681b113ae 0x2744365408f8daa 0x7a42258722817b 0x2ac57186e70183)) (q (w 0x3bc0be80bd0356 0x11bc0b0808f02d6 0x1e7c3d587a508d6 0x13cc041878d0f32) (w 0x20e00b847b0852 0x1e744308ad110cd 0x14d2041c0170106 0x15040b9805908d2))) (q (q (w 0x1e94430888900b3 0x3194257908c81af 0x14e427f878b0ed2 0x14dc0d789d71406) (w 0x27ec43d885910ce 0x5c568846b02e6 0x3060608ae2820b 0x399c24383e104a9)) (q (w 0x1c2c060853f0c22 0x2ac5ce86e70db2 0x5f405e81ab015a 0x5ac0bf80ef02f2) (w 0x1e743d5808f08de 0x1e343cc879f0f42 0x13cc04180d7020a 0xe2c6924083802e)))) (q (q (q (w 0x85c49582bb1ee2 0x26405680631d5e 0xc44563408f8daa 0x150402c80ed01e2) (w 0x30627983e302e6 0x274405688991efd 0x13cc0b580ef017a 0x1e7400b8df70106)) (q (w 0x365c7678f86817b 0x1dac3a480631b56 0x46c04c80ad0f26 0x6c450689d71406) (w 0x3043ce80bd035e 0x2f636a80831a1a 0x18c7678edd0335 0x2b43a48f550a86))) (q (w 0x6c4501876b0132 0x1e740d7811b024a 0x2b1c18880ec8183 0x3042a083e300b2) (w 0x2f404184f30daa 0x17b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,2072799),(13,1982578),(18,30225580753343826241011726),(21,1004399485672038535),(23,1135009371148263485),(24,139100771770541),(32,515041091312990820105259696264),(35,100065222516762),(36,106114483224598),(42,435805674616520401644369838214),(44,68725315739677),(49,1425454),(52,702645112874147868),(56,71335035883305434088595595),(57,14027415695),(61,68727194738717),(62,53199119357154349924098187),(63,73148646198845036336513074),(65,1094503367278330012),(67,53199119357152700186869899),(71,75264598429087362182471695),(75,1035933479625678890),(77,128658296143919),(78,14351864159359312510993),(79,127005874454574),(90,11678122127),(91,12215058583),(94,73450471654237341062504474),(95,1089998115698114606),(97,1089999764898635802),(111,2028458857761755621914343507148810),(112,41210814433556603670356409465697288326),(116,282270278373146871828672757766),(117,122607359049743),(118,1523798),(119,12483526683),(120,1491030),(126,547234786147519752868272906376),(128,1089987120515678387),(129,1040432130579177622),(133,128108071297046),(135,8117409665079062012051),(136,1121523313090437255),(138,101708516966422),(140,1139532215182950464),(142,1090000316467355818),(143,2028456387322212241855093596676102),(144,7084198311377467080751),(147,1094503917570801798),(151,391845606865551379),(159,1071986469458690252),(160,1026919683100868776),(163,869290946692645017),(164,1094477526070567053),(169,1053942375611023402),(170,126456320155665),(171,35738087669789),(172,63228831522871),(174,8781546492179757719574),(175,515041696071057539798253379729),(176,606227),(182,9298212981915920416815),(183,544992185666691097),(187,14351864159359312551942),(192,68915671624572380950765718),(195,16980123835),(196,8117405149934361149586),(197,1121499123834839191),(203,1139540460647653546),(204,3689646088054599073809),(205,134702188298408),(214,129205704024239),(220,2515288693821595278891962281033762),(225,9298276030114432434290),(229,80273610948643),(232,1058448728513847352),(234,873790146729820294),(235,873792345753075846),(236,873796743799586950),(237,124804368777350),(239,71938170577938265384550415),(241,14905419600110310195234),(242,1053945129088679983),(243,873793445264703622),(251,107214464712872),(253,274752016621166617),(254,8966176071297988091968),(256,8966144546653305307290),(258,10846928735012546469894),(259,10847144907794660253702),(260,71939720181063231424790694),(262,8781442908838773792903),(270,819750800968704134),(271,76171108344370894690926779),(272,1035927981128999046),(277,74962034730071763123183671),(282,126455515504777),(285,34760639186070445586989094),(294,56628540203025),(295,100616656707630),(296,2170465435547780508135207559380998),(297,76473745663675721003499714),(299,10994736874783114616842),(300,10994736881380184383498),(304,1139532766012244125),(306,1171478),(311,837765199746654346),(312,1053937981860438154),(313,1053944578930204810),(314,1053944579064422538),(318,58830449418317),(323,309521583517061521460642988061),(324,124258908258418),(334,128658296143886),(335,9187451394952520015931),(336,8486322008206566834190),(340,1035907085038174224),(341,13354803214),(342,73148646027704956391489680),(344,1237009),(345,97863179329587),(353,1058448728514551943),(355,106114751733806),(356,128653061865498),(360,66524815892497),(365,130857454559334),(368,614091710400100373837368385704),(370,534852968530333105804636798990),(371,1094484673970004151),(372,105564995960976),(373,8634112159971199967296),(379,56631425966121),(383,11289668611578937106450),(384,76473192193779169777393809),(385,68727195132007),(387,1058472919313989746),(391,1139547610694828146),(395,837769598330101906),(396,1089971177462849682),(397,2072814),(401,76171292825327380282613930),(405,8966176093843614138536),(415,864793393506746424),(416,270248417060904986),(418,8634112156672665083962),(424,8634112154473641828406),(426,136349106503695),(429,8966122041297739948139),(435,1116978477884399644),(439,9039972015756733325373),(440,8412715217688131215505),(444,16376553667),(448,8707921675711766085746),(449,2028399433919380983149711151349784),(450,614054529363309102598229131288),(451,9298230999068712730796),(454,9298217483321826730154),(455,8781690619463736828070),(456,9039999100034714394794),(468,8670811980688378765334),(469,12214263831),(474,1053968769527316494),(480,16980467943),(490,14905446625006609326090),(491,1053947875585507377),(492,8781195150378477469711),(493,1139547609016713330),(495,139104933011676),(500,123315045737121698873409602),(502,8781195150378477608975),(508,71939609680754860836143126),(509,9298276030114096889970),(514,70727547518295754155122775),(523,74961997971732838896312468),(524,9298230999068712870090),(541,12027736550504988753992),(542,15436677319),(543,13423403142),(544,15436669062),(546,7248355399),(548,8523229028602338467990),(550,1012672735015357649503190843426),(551,58830785011792),(553,73450914551760238665105602),(556,1135044011537080521),(559,8670987650767372263562),(560,8389484586),(567,68726658097237),(568,68727195131991),(569,1117021358502051854),(570,15705284811),(571,13691871370),(572,15705137290),(574,1049444275957792815),(575,58830449516621),(576,842266599142613106),(579,7248633898),(583,1071985919098724522),(584,1058470172212961421),(589,8486367044205525073967),(591,76171514204267913521299656),(592,63228831522838),(602,65288156192370657376477319),(604,548886),(605,544998784011919398),(611,170160293181962032263434393246388942159878),(613,5838684179),(614,73451025232208186234560681),(616,12470512451469814947858),(617,14228807826),(618,16242073746),(621,112434676557185976996626482),(626,14564352146),(627,76170960576705790703304764),(628,133605831123122),(630,15503966267),(631,1117027412326547608),(632,481917599077490714),(633,1094497317883707456),(638,8633913975194752696334),(640,106115355607192),(654,75264413894063489994137742),(658,1121523314298642585),(660,16616688747295327807977961454347427846),(673,1121496924475826326),(675,15906513000),(676,9298194904293009080362),(678,9150620967646855364624),(681,34760307036575336273035270),(691,864754356279836694),(700,194620672491619),(701,194621209362531),(702,194621209395299),(704,8597223194669492920498),(705,16242229475),(706,16242262243),(718,56630687440910),(724,579418808948415062281202778248),(727,1135035761441079388),(728,128106460790951),(729,1094506113641406611),(730,71032915320553545561235631),(743,1040455772025577647),(744,9150422813657874776121),(747,1035907085978050607),(749,136355080093896),(750,128108541313192),(751,136355079839911),(752,136355079848104),(756,56630755123225),(761,6174687291),(763,56630755123222),(764,12215091247),(767,1094498966547374226),(768,122059280818321),(770,1982565),(782,76171476869363772042919952),(784,8781708637711677890730),(786,138554371817676),(787,138554371817644),(788,130307833036972),(789,138554371571884),(794,71939757254709658328088714),(796,1058470172212813997),(804,1135036313881764015),(811,68723436568605),(814,9187573052623585460403),(818,133603750527158),(825,757657087291571744494617780242),(826,129205166882862),(829,13724936101522781741108),(830,13724936103172250435636),(834,74961997841119104256376982),(836,864770296446763022),(837,58829710942234),(838,869290946961055897),(840,68916999808165584643080214),(841,139103053611036),(842,95667175825464),(843,1135041812513849524),(844,1135043461982617780),(847,1916963),(854,8929061901823173116039),(861,133605830910135),(863,1139543759182487725),(876,14351864145614343323654),(877,14228807835),(878,14499438098204019736582),(879,14647012050793696149510),(880,14315123789751604543522),(881,2312442300355490579888528234397714),(882,14942159955973048975366),(883,15089733908562725388294),(884,15089887040847405711394),(887,10220333918252827754502),(888,14499591230488700059682),(889,68916963045286772877795473),(890,14794739135668052885538),(891,3187043),(892,105563585708079),(893,1004405532986228875),(894,3186987),(897,30225580753349874091950114),(898,1058468520059568296),(899,3285347),(900,8412715203391997026449),(902,3350827),(903,282280554095039643588122443794),(906,35737282363409),(908,589312355587743259894876323974),(910,80273610948709),(911,2028448957264014187361744988487686),(913,15052993570294320398402),(916,170161290386880419564571874035291860140066),(919,1035908187906162790),(922,1139536063070675089),(923,1058448728514674830),(925,262473513392659557448776220682),(928,702641815480746012),(929,1116972981198831736),(930,1053922586415644778),(934,15705358563),(951,56523075042764573104979992),(952,63228831531095),(956,70728875607292471864205362),(967,16040878255),(968,12214992922),(982,7158178974346951868550),(985,819735405792378934),(987,837749804301860922),(989,864771402066083904),(991,8929296118144344219787),(992,105565264421008),(994,98967590600790),(995,73450914551757487067209866),(996,122408203798455938494070850),(1001,47834259341382),(1003,1035952721415782575),(1005,4612231017761222754369),(1007,1135006073687965820),(1009,9150657044280012824711),(1011,589330491578065396123341004968),(1012,9150657044280012906662),(1014,3959603214),(1015,1121529912375042229),(1017,133605830910133),(1019,581901339926824181354634535080),(1020,563016481593065532),(1025,864791193677791286),(1034,544992185599590425),(1036,16644907145),(1096,105564794388529),(1097,6980165667),(1098,1094477526137757862),(1099,864786795631280208),(1100,9150404801458388541468),(1101,483350),(1102,102816283287577),(1103,4362534929),(1104,1094503917638443206),(1105,8389460045),(1106,66528238952536),(1107,126456320278555),(1108,100617260703894),(1109,129205167079599),(1110,8929061901823173140615),(1111,74962182506742967994745030),(1112,463901001410535466),(1115,71939572589096243238879400),(1116,828762948495417479),(1118,133603213631658),(1119,4362534959),(1120,8781708649255476093074),(1121,130857723322563),(1122,483342),(1123,15089887047994768236578),(1125,544984488548507696),(1126,8965991420966902775942),(1127,544971292731129894),(1128,562985691509096496),(1129,1135043461982617785),(1130,8781690635956075724968),(1131,109962371203209),(1132,66527366414392),(1136,68723839295544),(1137,1044962122311065775),(1138,136904768413849),(1140,100616656593031),(1141,80273610948694),(1142,1134987379708313724),(1143,100617193595030),(1144,2312442301262406305528384630046738),(1146,1139536064882999490),(1149,8781690611216795689130),(1151,16980418780),(1152,8781442908839042203787),(1153,106114617548960),(1154,8929278079547182940186),(1155,1040432131183337622),(1156,9187573042176412975271),(1158,14315123807345938333762),(1161,70126184012814280738013318),(1162,1139547611231617208),(1164,126453501706266),(1165,1062978718233223343),(1166,1139547611231699122),(1167,1094504467595583658),(1169,1139547611231748312),(1170,139104932937909),(1171,102264984453263),(1172,1044962120432017583),(1173,1040432130981970062),(1175,8781708649256550039720),(1176,68723839205405),(1177,8486340029205837258813),(1179,8633895944856009097242),(1181,130857387450534),(1182,66527366266918),(1185,9298276039463033012434),(1186,76171514118675878886400139),(1187,136123914217843328727649065152279419633670),(1188,70730388533078430749868174),(1189,8117526775161846710412),(1190,16711983288),(1192,138554371612844),(1193,481918149437284378),(1195,100609676402705),(1196,6494024117452704669832),(1197,102816753819802),(1199,837749804301860878),(1200,481917598876090382),(1201,9150639008432972570679),(1202,824250001340702771),(1203,563016481592983602),(1204,71939720181062681064751242),(1205,1116998270905163831),(1207,463901001343385614),(1208,5838954521),(1209,1071985919098314891),(1210,8412719706443412193295),(1211,9866182799),(1212,66524816007216),(1214,1116999922856960055),(1219,1058448728514699406),(1220,517946946456313882),(1221,12550815766),(1222,68915671624570731549229206),(1225,8486367031561879601216),(1226,11879153744),(1227,68726658138172),(1228,5838856217),(1229,68726658039856),(1230,7084252354570109820987),(1231,66528238952504),(1235,1121521666105114818),(1236,75264044986214058323845265),(1238,1103514961828012178),(1240,17780452848009836217045239751548026898),(1241,1121530463070650568),(1242,1121515067424448672),(1243,1135037412252590240),(1245,8486326530506415587462),(1246,65289410557456870878118033),(1247,9298280542513307254996),(1248,1094477526070509718),(1250,1135009370880311383),(1251,8389484642),(1253,122060556279968),(1254,9298217483321827008684),(1255,14564253830),(1256,133603213631642),(1257,133605831188693),(1258,136905573990569),(1259,5838684185),(1260,1094498968359362743),(1261,7158160958848662446218),(1262,563016481593032760),(1263,63228093325338),(1264,30226244881179669325561862),(1265,1071983718934585510),(1267,68723839270941),(1269,68726658187338),(1270,106115221397657),(1271,6174621755),(1272,247614305056154502556540813318),(1273,842236909710966871),(1274,134698295418968),(1275,163425616307353245215308726278),(1276,1026940025743884441),(1278,7181451306),(1279,571997214079711165617330774162),(1281,213009),(1282,3959660566),(1283,515043509127709532471063355532),(1284,385050),(1285,1099011914909311159),(1286,5838921754),(1288,8781717661405217898669),(1289,3154354193),(1290,237590),(1292,180241),(1293,48384350666807),(1294,517964540521439261),(1295,66527366496326),(1296,71939646596776408078729384),(1297,109413756493959),(1298,100066027552795),(1299,122610110701752),(1300,1094503917638443208),(1301,66527366496343),(1302,8929061901822569136274),(1303,12415672368),(1304,1053947871424413722),(1305,1837523629186359362),(1306,1026926829993549984),(1307,56630755123282),(1308,101167352135815),(1309,5838921742),(1310,7181320251),(1312,1121523865061089449),(1313,1071984270166999257),(1314,2535600812172505880590685340917794),(1316,58827831918639),(1317,95667175825457),(1319,1121502421899804825),(1320,130307027828941),(1321,1071959527262568463),(1322,282270278373169389826809610246),(1323,1237006),(1324,3689745179342975287321),(1325,35738087784477),(1329,1058442681200550027),(1330,7248289809),(1331,116010826260627),(1332,864793387063443478),(1333,8523413698177427456135),(1334,9187550532427432263849),(1335,1071984270166999240),(1337,1121529913650462901),(1338,1062978719843836079),(1339,5838954551),(1340,15772475614),(1341,4027015210),(1342,47832514355250),(1343,76171108344353298612043910),(1345,128108541313191),(1346,517973337956999210),(1347,9298280542513307295960),(1348,12953321529),(1349,1121529911972389045),(1350,1040432681274515591),(1352,1121523865061171353),(1355,900812295659192457),(1356,9335174024060367970472),(1357,7181402194),(1358,9298276040561604960416),(1359,1237051),(1360,1121529911972421813),(1361,7181402171),(1362,134156727894228),(1366,68727262240860),(1367,68727597441077),(1373,1135012667535532079),(1374,5838675985),(1375,53199119357155448965939336),(1376,5838921757),(1377,14757656497436332810258),(1378,1089973926376145066),(1380,1121523315305160857),(1381,123617277192009961460531234),(1383,101167352037399),(1384,8389484573),(1385,2028456387322249135360833805762570),(1386,138548129792015),(1387,9335169527061232910508),(1388,63227824889878),(1389,32040297801453765893636102),(1391,63227824889926),(1394,30226355597677859222863887),(1397,139102986576077),(1400,9150449853955188408377),(1402,66527366348848),(1405,63227824889881),(1406,8389279773),(1408,247605539200129040543652315146),(1409,68726658236496),(1410,842266599276822666),(1412,102816619602074),(1413,98414076256338),(1416,128655075442742),(1418,66526292623385),(1420,15905652816),(1424,9298253517067185127626),(1425,563016481593196636),(1426,247614305093043486554576797702),(1427,30226355602178159979806738),(1428,237582),(1431,116004383023126),(1432,65288746488181016082055303),(1433,68727262240828),(1435,1135043460975263849),(1437,842257796472168470),(1438,309517956149306867213540851746),(1439,11879120976),(1440,1058448728581857422),(1441,56630687957006),(1443,30226355602178159979806743),(1444,66498742309027761852973196),(1445,66528238764073),(1446,9187451429043555442842),(1447,124806583189619),(1448,623996742166823858302160109778),(1449,1000293334364091801536485982242),(1451,48384350699527),(1453,1094503917571096749),(1456,73450729886136376067539078),(1457,6241755206),(1458,1121499123901980838),(1459,222108463186019),(1460,1237018),(1462,563016481593188444),(1463,13623754766),(1464,1071983720075436198),(1465,819750801304248454),(1468,129205166907531),(1469,63229099958331),(1470,309521584144417456451582492706),(1472,68723839295536),(1474,74962366992199753001402566),(1475,2150183023526277184971203076702218),(1476,102816082509963),(1477,94011465785358),(1478,1116992773347090489),(1479,1094503917571096746),(1481,7181402138),(1484,68725651284021),(1485,117269494144196338226946082),(1486,1823994135250690054),(1487,1026942224498704541),(1488,68916963045294472143847581),(1490,122105197422654854925770786),(1491,819754099772031030),(1492,133605831155925),(1493,1040428282691068039),(1494,483345),(1495,571995700228919230208869343280),(1496,129205167055002),(1499,1058470172212674698),(1501,106115020095641),(1502,106114483224721),(1503,133603213394067),(1504,990879889489027212),(1511,873796744135131270),(1512,8966135548799832473746),(1514,68723839295505),(1515,1040432681274695830),(1516,71938244391981243870298246),(1517,71939609680754869359984774),(1518,1139532765475348633),(1519,589330490176081319124530413707),(1523,752164363649351735),(1525,35737819275289),(1527,1071983720074961031),(1528,563016481593163832),(1530,139104597401805),(1531,1139547611231699156),(1533,8929287110393790283914),(1534,9187577560622870315190),(1536,385046),(1537,3691372569),(1538,463901001410535438),(1539,4362567727),(1540,48384350765111),(1541,1171482),(1542,5838921775),(1543,5369315375),(1544,56630687907854),(1545,589329282504770922941376807086),(1546,1425434),(1548,562985691509047338),(1552,138550948528252),(1554,837768498281513018),(1555,55919534564749182701256838),(1556,71939498793112749145948328),(1558,8781523980229606236333),(1562,864790096045736000),(1563,824256600088977543),(1566,1071983720075149446),(1568,126456722677824),(1572,14832787602),(1574,139104597393580),(1576,130307833036971),(1577,71937949244090909535092874),(1578,1135035759427666013),(1579,1139539913509036205),(1580,102816082665626),(1581,15772401839),(1582,1089973926577488042),(1583,1058470169796796554),(1584,94012271190042),(1585,9150625516330956480680),(1586,7181303878),(1587,7181303822),(1589,15772401710),(1590,1116994972370542650),(1592,435806883542358030672054009992),(1593,869297544769151130),(1595,30226355597674560419545094),(1596,8412584595156056293536),(1597,869297544567799968),(1599,138553297805468),(1601,1121502421899878560),(1602,623996742166607659126263726214),(1603,8781690634856295686279),(1604,1026937277300359313),(1605,1071953480082710663),(1606,1004399485672153223),(1607,67404772608979124358602918),(1609,9298249010711395762232),(1610,1103488573884522677),(1611,1071953480082833430),(1612,7158178974345274146950),(1613,8781704123665549222057),(1614,66527702081584),(1615,134705611301043),(1617,12215058449),(1618,68915893003514014439014553),(1620,15638143161),(1621,1121523315976298665),(1622,116562394153159),(1623,76171477315281164491440278),(1624,56221839824645732097507474),(1625,616563963369134864528970277043),(1628,7248633954),(1631,136355079921832),(1633,56631426211878),(1634,563016478237351991),(1635,562985691509088281),(1636,57181517570086),(1637,14295900304),(1638,138554169589835),(1639,134702456807590),(1640,1035911485299933273),(1641,1876082),(1642,106115221545133),(1643,1071953480082833547),(1645,68726657867805),(1648,1071984816164249742),(1649,1425430),(1650,16711688345),(1651,579424553153906724231464738985),(1653,15503966383),(1654,136902150955161),(1655,1071985919098577035),(1656,3154329622),(1657,900812294585450633),(1658,517946396431958042),(1659,106115020071065),(1661,136902151151776),(1662,517972787999858726),(1663,126456320278550),(1666,4929100957977402469016370397888576),(1667,14027415690),(1668,11677155350),(1670,15973834981),(1671,599232499111769452597506064552),(1672,1135033558256771143),(1673,589328978649876424612765630598),(1674,101167351849095),(1675,133605830647955),(1678,14462490573459618586630),(1679,1103480874954039442),(1681,563008782662639663),(1683,35737282363430),(1685,1117021365884239977),(1687,71939498793112199188775054),(1688,71939498851661743459262606),(1689,5792971277609987088524),(1690,1071985915743019023),(1691,1134973634403524694),(1692,1135040155125456982),(1695,1058442131310518411),(1696,76171477315281164759916679),(1697,63779392733271),(1698,1004398935513636999),(1699,134156727894237),(1700,105565599694912),(1702,124806650757288),(1703,8412557571359201657000),(1704,1026919682631073959),(1705,129205167054875),(1707,18112901908010467452966098627188572166),(1708,130304208887976),(1709,247606446115881703097323814922),(1710,9150404784419448447030),(1711,9150675031733708955702),(1713,136902151102633),(1714,136902151053358),(1715,1116992773347287094),(1716,61057653792573688533327926),(1718,1135037963753251003),(1720,68915671629080378624761991),(1722,544998782669103126),(1726,136903225057464),(1729,8965959894120512315530),(1730,824194469963718682),(1732,9335169527061232910513),(1734,2028374673607142817089751238328326),(1735,824241199543345166),(1736,1040432681274720431),(1737,69823878640316744065187990),(1738,4381495706021814894946548746158214),(1739,1094475326912929942),(1740,20771641892936387919147812837428363298),(1741,106115221553305),(1743,8781690634856765448326),(1744,517946396499173398),(1746,517972787932618802),(1747,8523413698176957669511),(1748,1053941280395296874),(1751,1026919682631098536),(1752,133599051866141),(1754,10200997911),(1755,66498447125093785481150608),(1757,102264782405655),(1758,12215058455),(1759,1053942373731975182),(1760,810742502202146832),(1761,1035926881885814886),(1762,1026926829926441120),(1763,8929061902373466005673),(1765,4966629423),(1766,98414076256343),(1767,47832514355238),(1768,136123914136696357036982884273683326713862),(1771,3221610534),(1772,35738154885145),(1773,1121529912375124149),(1774,16913375373),(1775,11878653990),(1776,1237039),(1777,3959808022),(1778,32989308665885),(1779,16711983320),(1780,864792845160399020),(1781,8375646064413279936594),(1782,1035927976699158551),(1785,12953444497),(1787,138555110088899),(1789,1099011913835569335),(1790,720662261437972554),(1792,9187523509178924023992),(1793,2434178864865468816027776591470626),(1795,9335110972568354963609),(1796,1071984270166999249),(1797,616567590589369617628396077236),(1798,10847144907794660253719),(1801,842259452384034902),(1802,4612231011160998477872),(1803,7181221935),(1805,468430992672481327),(1806,14832722058),(1807,1040455773703159951),(1808,8781474434586323828871),(1811,136905573728409),(1812,9187573052624927580329),(1813,6979854353),(1814,68726658187306),(1815,68723839295538),(1816,133605830836370),(1817,91812912316438),(1818,481918149437112331),(1819,6715299453199515582519),(1821,1053947874310512704),(1822,1071952929722081295),(1823,75264598460616408066244776),(1825,1035927975759634514),(1826,12953452701),(1827,130304678666394),(1829,12953518237),(1830,63779392643122),(1831,75263823598273473931378833),(1832,14351864157160289263626),(1833,534845714274322056791045767302),(1835,4362567697),(1836,68916889258320375925964945),(1839,8486367013419199496214),(1840,11878801464),(1841,12953493657),(1842,130853696225295),(1844,12215058491),(1845,3691102215),(1846,68723839295535),(1848,483375),(1849,130845172359183),(1850,12953452689),(1852,37783175055490862947909680),(1854,168799994745461830155495944966730982686754),(1855,9298212961022514954287),(1857,864786796436979768),(1858,4697759758),(1859,950361788171845811),(1860,62871559003796005113151628),(1861,106115087212567),(1862,3154460710),(1863,297137347494756763937762803746),(1864,100065222246415),(1865,7674638254518985408648),(1866,1089998668676251814),(1868,102815948292142),(1869,1071985917487882413),(1870,8781708637711678005421),(1873,1040438178831933500),(1874,563013182521401386),(1875,76171514204267911373545639),(1877,12416589889),(1878,8781438402490165370936),(1880,1139544311555612853),(1881,94019451748399),(1883,2150183024130998385228195511517224),(1889,68727194968093),(1890,1094477526070321287),(1891,3221610538),(1892,1121523314097250473),(1893,606657117069808158776946278552),(1895,8781708621217057087630),(1896,8781492448434943303822),(1897,12215058479),(1899,106115220496426),(1902,8781474434036165386382),(1903,8228072111824878878862),(1904,8523413677836462317741),(1906,106115221545105),(1908,71335294353921087464898728),(1909,9150404794861318774800),(1910,66524816048183),(1914,5369282607),(1915,385053),(1918,73449143448125039587704966),(1919,35737819275281),(1921,1139513522142937256),(1922,66524816007215),(1924,35737886433309),(1925,3154403342),(1926,4219216619129252624088776238530696),(1928,136904768684089),(1929,837769592087986190),(1930,3959660558),(1932,73148793777319922036564137),(1933,100609676410927),(1936,6752183906659150979086),(1937,12483526703),(1939,105565599039535),(1940,391858252591349782),(1941,130857454854339),(1942,11207565354),(1943,102815948316811),(1945,10470252679),(1946,4827792910523117849955081175556268),(1948,8966176072400452690054),(1950,12483518599),(1951,102266795638811),(1952,4381495706021261492624337325392006),(1953,66498779112442267255906444),(1954,7969817691493806317718),(1956,69823878640316193571020950),(1957,9150639008438073245744),(1958,2515288692006767599849477475942428),(1960,8966135534505979953305),(1962,136905573720217),(1965,1121529912375025817),(1967,133603213615258),(1968,74960116241692341310070841),(1970,1035930174715650106),(1972,517967839056322615),(1974,74962366992199753001443526),(1976,1026919682966642856),(1977,4243233079294842822703),(1978,63229100089386),(1979,1135035761172906038),(1980,75264598415575463050444968),(1981,9150620990736599302200),(1984,102266796474520),(1985,139104597393589),(1987,1094500065857601704),(1988,73753441059970391043637394),(1989,138550948364302),(1990,99517682008208),(1991,7158165463548002771082),(1992,8117288054694178029595),(1994,106114483200145),(1996,14831935570),(1998,1134990677303287855),(2000,1094477526070386822),(2001,68726657990698),(2003,8929278100444950298674),(2005,75264672225056010184048814),(2007,54407565547911714012545164),(2012,1116998272919207993),(2013,138550948364315),(2016,9298212961026004484155),(2017,9298212957725321977899),(2018,833234658661392472),(2020,1103514962096447634),(2021,837758051913515063),(2026,563016481593188412),(2027,3959873561),(2028,1121499123834757255),(2030,12550750230),(2031,105562780344367),(2032,16980533461),(2033,12953198641),(2034,131407344877615),(2040,16040943662),(2042,1121502421832769696),(2043,1022423230030520473),(2045,35738154893359),(2046,10133921839),(2047,106114617417873),(2048,1139547611231699154),(2049,864793393237590071),(2050,1121502421430042769),(2051,128655947431962),(2054,1116992773616238712),(2055,56628540203050),(2056,8486322008206566809616),(2058,8966144543353965183130),(2059,8965991420966634496134),(2060,589318098501967333686550683782),(2062,8633859946850014077069),(2063,8965991420967171367046),(2064,960679253106959632739512737826),(2065,1022419930287661190),(2067,105562780327978),(2068,75263602025646816876462216),(2069,8412557569709195894923),(2070,7158178969948368552070),(2072,4362461226),(2073,102264245534735),(2074,15503966230),(2077,139103053611202),(2079,1026926829389455513),(2082,8560307186325449662528),(2085,8486313016408595423303),(2086,810742502202146831),(2087,1121530462600626337),(2090,12483526678),(2091,9298194926833534427207),(2093,76170812696499079711834199),(2096,6912925713),(2097,71333523232276441975726225),(2098,75264192533143952200892568),(2099,1121515066753458342),(2100,8929264559408224190609),(2102,8781708621766947348646),(2105,8929061901823307538601),(2108,8412539555310954938520),(2113,9298226487218318581908),(2117,68916889222287180860489881),(2120,58639802162356030840946826),(2121,9298023770806375309376),(2122,1121496924475957398),(2126,63227757674522),(2127,95660733153294),(2128,9187505471138766872729),(2130,1139532766012219537),(2131,1035933472780713998),(2132,63227757641750),(2133,1071986469458690257),(2135,75263860392666485421891753),(2137,69823878640316193571020947),(2141,623996742166720263963106812087),(2142,1094503917570973871),(2143,9150625516333640835238),(2145,68916999835184433292689550),(2153,9187523493234663153830),(2154,62870636662092568835793031),(2155,310372082495036793884206938244740000366728),(2156,1121530462129889328),(2160,106114214764697),(2165,8781523983528879317165),(2167,136902151151792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575824 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306078805909e5 0x30040b5867501dd 0x3043c98135035e 0x2042060c0f10106) (w 0x5c06087ab1582 0x274407740c181e2 0x22f206bc0c102d6 0x416060808304d2)) (q (w 0x3ccc0828fa116c1 0x209a082c0c113a2 0x2f4082802f1b0a 0x35c060801709e6) (w 0x3e1c1848a6a817b 0x3b840938e1f19c2 0x2824031821711c6 0x1b5468686bb01de))) (q (q (w 0x30604180bd0afe 0x38c45e8865d0fc5 0x35e2bf86d5000e 0xcd45528423115d) (w 0x15fc36a8d0d05c2 0x41609385b1041e 0x66c0c9c25f0719 0x83c2bf810517fa)) (q (w 0x35641c64195824e 0x108c09f8aa5066a 0x1b540ca8a290842 0x656093820f0afe) (w 0x5c5148421070d 0xe1a0f4c57f0daa 0x15fc36a8d0d1eda 0x3de40f485b104ab)))) (q (q (q (w 0x13a4718800d0f8e 0x35c093820f032a 0x5c0778a0900c6 0x35e2bf86d51a1a) (w 0x35c85e85f900c5 0x2f604180bd0182 0x34c44818c831aa1 0x3ba2060c6d52186)) (q (w 0x22c0ce8ddd2052 0x10545cf804d01b6 0x379c00b86d50832 0x148c7ad85230ae6) (w 0x38fc0f589cc81af 0x26cc3408c89082a 0x379c00b86d51c16 0x1dc7a14127897e))) (q (q (w 0x104423b806d1912 0x44c0d44195897a 0x170c704809a83d3 0x5c25786d51cfe) (w 0x1a3c697409b8b0a 0x2564850804b1c4e 0x26c03182b904ba 0x32242b186d5149e)) (q (w 0x976008855f1bce 0xb861ce868f1c4d 0x1b5416e82d91a5d 0x18c672809a85e3) (w 0x157c6f380c905e2 0x2bc03140c985c2 0x324527825d0136 0x379c00885631912))))) (q (q (q (q (w 0xa2c0d4425d8abe 0x1b5461486d50572 0x2d0c2eb88328833 0xd1c74844c581e2) (w 0xbbc14e8a5303f2 0x1b54704866717a2 0x373c74844f3895e 0x149e0b587908a37)) (q (w 0xe947c3828f034a 0x2a4435b8f5b017a 0x156c00b88e5137e 0x332c2af8de70ac6) (w 0x20446b48cb88a8b 0xbbc18b8a7d1016 0x3c455286630aea 0xab22aac4d3002e))) (q (q (w 0x149c0d283c7017a 0xe741d18f710c06 0x379c2b1855b0daa 0x122c24a823d0abe) (w 0x151422d84c1092e 0x2f442d68948855b 0x2fbc15e4527924e 0xf0c80b86590432)) (q (w 0x2f040d284d30a4e 0x3dc434b8e9b017a 0x1b5417487c105da 0x17742b1855b002e) (w 0x125c245841d047a 0x389c672845b0982 0x1514665855f1bce 0x19642e742ad855a)))) (q (q (q (w 0x1f0421f8d910d2e 0x3d541cb8a8d05d2 0x116c2ee82ad0002 0x332c00b8545047a) (w 0xbb632c8580855b 0xbb433383530b81 0x10fc6ca813909a6 0x158c2af86d5151a)) (q (w 0x42ac14e42ed88b6 0xd5c0318659015a 0xbb42ee8a83215e 0x12bc00b86d50d2e) (w 0xe5c7aa82ad1996 0x116c2608495083a 0x28e47a042ed91ca 0xbb40f683350676))) (q (q (w 0x23947aa839708b6 0x1312176c55f0ac6 0x50c6458063015a 0x90c0b481670212) (w 0x1b5424f85dd017a 0xab452784af002e 0x157c35b8d7d0ac6 0x338a0a1cccb05da)) (q (w 0x131636a811b1916 0x18c0568a3b1005 0x293c26281670056 0x1adc2e18563055a) (w 0xae17680f10abe 0x2f401580531ca5 0xbb42b182ad149e 0x157c0a18ac91afa)))))) (q (q (q (q (q (w 0x59467981688057 0x2b2401586970676 0x5c7138d7d0286 0xae66585630abe) (w 0x18c7ef83f708f9 0x41b42c2405386c2 0x240298da70432 0xab45278de70daa)) (q (w 0xac1d2839d0ac6 0x332c00b855f137e 0x7e46e7880280a7 0x3c436a8cd70287) (w 0x2cc0a182ba8677 0x50e07886d50676 0x225a19dcfdf0c85 0x26fc2e180530286))) (q (q (w 0x332c2af84af002e 0xbb42b182ad149e 0xaea029c02b06c2 0xcec031855512ee) (w 0x2a94245857f0b5a 0x170c22d86ab0982 0x50e1b084af0daa 0x40ac6e788c50ff5)) (q (w 0x2f407880990166 0x11f65e089fe8677 0x16fc0fc833b0572 0x156c2108497087e) (w 0x1b5479580bd0ac6 0xae4145847c898b 0x10b44f181f90676 0x2f42b1855b098a)))) (q (q (q (w 0xcee36a8f2b1f0e 0x8742df89e3087d 0x18a19dc6d50676 0xdc15d847d9dea) (w 0x131636a85bf085e 0x86403180ad0d11 0x50c19d84c503f2 0x157c6f384af00a6)) (q (w 0x158c1568a4f1996 0xe941ce836105da 0x134c5e840538056 0x344c45b800704b6) (w 0x1d3414e80ad00c6 0x1a5424d41438daa 0x3c40a187f700c6 0x157c6f384af1f0e))) (q (q (w 0x116424f414386c2 0xe741d280530286 0xab452782ed0056 0x158c2af80171996) (w 0x30b420c802e8057 0xfdc1f982cb00c6 0x158c2ad80170daa 0x50e25a822080a7)) (q (w 0x1fdc15d80990539 0x24bc14e42198daa 0x12bc36a809900e6 0x119c82b84a68443) (w 0x1b54855892f2106 0x158c2ad84af002e 0x32410c8062855b 0x50c156829d015a))))) (q (q (q (q (w 0x6c2b184af074a 0x26cc27b82e10b06 0xac2af84bf093e 0x17720a1c0f1002e) (w 0x86635b81690096 0x13dc10c83970285 0x157c00b849f1366 0x50e01584bf0ac6)) (q (w 0x38242ba8d430035 0x50c36a86690d56 0x18a10cc39701e2 0x3f0440942ad8df2) (w 0x31c1568ecf00a6 0xf140b181a3019e 0x40407f80fb0026 0x107c10c84f909aa))) (q (q (w 0x158c2ad80170daa 0x50c564802b1bce 0xe8c1ce83610abe 0x24bc2024013872e) (w 0x4400a841110b2 0x5c36a84150016 0x30a46d381e680a7 0x974064809b00c6)) (q (w 0x4341d186d50b0a 0x3c4029842d0026 0x50c564839d072e 0x12f42af8de70036) (w 0x298a04dc02b097e 0x42ac6838c130522 0x12f425f86d5125e 0x41a415640c98e0a)))) (q (q (q (w 0x26c38280c90b5a 0x4c08984f70d62 0xe8c0788053085a 0x379c1b08397073a) (w 0x6c01584bd097e 0x4e2af81431592 0x1b543828ecf19c5 0x59408d81431592)) (q (w 0x1a5c27b8169018e 0x4c2af8e27002e 0x415204dc5630056 0x75407b83c50342) (w 0x161412e8c3d179e 0x46c02180cb0136 0x107c27b816502d2 0x156c00b86d50d2e))) (q (q (w 0x389c0a1802b0ac6 0x213204dc55f0026 0x230c41f885908e2 0x7c434789511912) (w 0x6c0098e270136 0x157c6f380170daa 0xd6c42640138056 0x104442c81270137)) (q (w 0x5c71386811912 0x3d6c0158de70ac6 0x2162063c55f0026 0x157c00b8c890136) (w 0x22c09381e90ac6 0xe8c7c380bd032a 0x4c7ad80c7074a 0x379c2b1855b0056))))))) (q (q (q (q (q (q (w 0x2ef41d340138abe 0x27547c380130ac6 0x23ea015c55f1bce 0x2cfc043409b8daa) (w 0x2f040d28927031a 0x4c2b1855b095e 0x22c2af86b10b86 0x6a2063c001017a)) (q (w 0x22c0638dfb09d6 0x3e1c0158001017a 0x158c2ad868113aa 0xb6a015c55f1bce) (w 0xde442686ab089e 0x1b540158c89107e 0xae2af8de7095e 0x27544d9832300a9))) (q (q (w 0x10b400280790d02 0x1044683807300da 0x12fc25e802b024e 0x379c2b180170daa) (w 0x332c015c0130abe 0x1e41958aa480f3 0x157c35889d508b6 0x119c607806280f3)) (q (w 0x2f42008e9b05ae 0x31e2b184af0daa 0xa3c68380770349 0x158c2ad86d51d36) (w 0x1dc04481a48193 0xa4c30140779a0e 0x31c03b8b490516 0x2262b1855b0daa)))) (q (q (q (w 0x222063c2630721 0x45a044c6810026 0x125c6db8095001a 0x26d405e80959692) (w 0x1e434080891f0e 0x157c6f385630ab6 0x25203cc02b0026 0x1a0405e855b0ac6)) (q (w 0x158c7c389b513aa 0xac009855f1bce 0x5246658b488113 0x158c2ad80bd074e) (w 0x2240f5802b0026 0x13cc32c86b0819f 0x170c32140f78abe 0xafc26980f70203))) (q (q (w 0x31e42008ccb062a 0x12bc04480cf0002 0xd842af8de70ac6 0x122044c0790056) (w 0x40098dbd0ac6 0x1e144b888208093 0x2af43b140cf889e 0x23c63340f78f0a)) (q (w 0x2f543bb410d8ec2 0x43455e87750f16 0x3dc06780ed002e 0x12bc0f58049074e) (w 0xac009855f1bce 0x12604480ed00f2 0x275405e86810129 0xac0248f87136a))))) (q (q (q (q (w 0x157c6f385630ab6 0x1b5446a402b8026 0x18c0568c668093 0x1b548558ee101ee) (w 0xab203cc0ed095e 0x188412f80899692 0x125c02480790b0a 0xe9c26084950916)) (q (w 0x26fc34b82411366 0x379c2b1855b0daa 0x11641b080130abe 0xe9a03cc02b002e) (w 0x332c03c40cfa0f2 0x90466589be80f3 0x43600b802b0abe 0x332c26084970111))) (q (q (w 0x116400985630ab6 0x161470f4089802e 0x122c74e82171256 0x96c66584c1093e) (w 0x5c22c855f0daa 0x4341d380cf0112 0x4c2af8de700f2 0x317203cc02b06c2)) (q (w 0x302044c001146a 0x379c600806304ca 0x4c6de855f0ac6 0x36a203cc0790002) (w 0x5c38287df08e2 0x341c03980868183 0x2247ca850080e7 0x44da80f10182)))) (q (q (q (w 0x4c2af8de70ac6 0x21e03c802b0036 0x22636a8e210e31 0x2afc14583c31e45) (w 0x18c46b834f01a2 0x3cf2086c5630112 0x154016835f077e 0x22c55f81a5052a)) (q (w 0x3a0c0f585630ab6 0xd842b18089021a 0x15625e80170c4a 0x226741825b067d) (w 0x13dc0f38a6b1365 0x6a420f8927077e 0x2245a48bc1034a 0x1540628071052a))) (q (q (w 0x157c6f385630ab6 0x16140f583a706c2 0x1e404384bd0c4a 0x4c015801708b2) (w 0x13dc08086b080ab 0x156c2578b490352 0x3a0c00985630abe 0x15415f80cd05b2)) (q (w 0x4c043807906c2 0xb6406482ac80ab 0x2261b08e8280e3 0x98c2e18b190529) (w 0x1f427b818d0d62 0x22c5e081a50352 0x32242ad84af0112 0x1c4039892f082a)))))) (q (q (q (q (q (w 0x158c0098361010e 0x379c0f586d500aa 0x26a03ec0790abe 0x24bc2c1807d04be) (w 0xe9c02a807100e6 0x4c2b186d503d6 0x21c03c802b06c2 0x10fc5d5847c80ab)) (q (w 0x1c62c18e95085e 0xe1c5368e650539 0x904119823900e2 0x12f40438055019e) (w 0x1b54015845900f2 0x157c6f384af002e 0x39fc031402b8026 0x11c44054055802e))) (q (q (w 0x7e41a5881100e3 0x190c15f8c87187a 0x1b5400d858500aa 0x15600b8dbd01e2) (w 0x32c07f803f03b5 0x16b42d58085018a 0x198433181a90346 0x1ce2b1855b017a)) (q (w 0x3fc0d183c520a9 0x230c64484f909aa 0x25444d9807300aa 0x156c25780170daa) (w 0x7c41b08de70ac6 0x2dc19b83310736 0x170c009838b1b7a 0xac19c86b108b6)))) (q (q (q (w 0x16b464b40738abe 0x15437c89cd00c6 0x26cc24b81a9017a 0x5c36a87c10982) (w 0xd842b1855b095e 0x36f419b839b03e2 0x116c2e180130716 0x157c01583390d62)) (q (w 0x45c0c4402b80e6 0x39fc30490aa80ab 0x85c2d680630c7a 0x5c36a8b651506) (w 0x1adc2e18d7d095e 0x2732039c55f0056 0x193c41a85750c72 0x5c41d84c908e2))) (q (q (w 0x157c01586b50cd2 0x1e603980f10036 0xafc6de80eb0365 0xf140b580c280fb) (w 0x21607882370336 0xaec04c8e1f0539 0x96c04240878daa 0x18c855808700fa)) (q (w 0x18f415f82cb0c12 0x4c25786d50c86 0xac35b85c30d6a 0x1e603c80730abe) (w 0x3c403c85751a85 0xac35a866900e6 0x378a039c01b0abe 0xb2c3bb8813024a))))) (q (q (q (q (w 0x1e62e180630c86 0x5fc2648f292139 0x6c3bb8813024a 0x1f44294882080fb) (w 0x2c0c15d85ad2156 0x27142ee80990156 0x275c25c810b0366 0x35f400986d5024a)) (q (w 0xa0c30482bf01da 0x170c32182d30c7a 0x12bc2af802b0d6e 0xbd439d4085802e) (w 0xeec1dc909d00ca 0x1e2c1e98b0302fe 0xa5c00d80850eea 0x18f4141860500f2))) (q (q (w 0x170c321807d05a6 0x12bc2af802b0d6e 0x4c03980ed002e 0x196015856307fe) (w 0x1ce015856307fd 0x1e6048808b0981 0x158c2ad8f871692 0x1a0c6be80131bce)) (q (w 0x157c01586b50d02 0x1f60328073017a 0x21644618b030e89 0x32240058011002a) (w 0x170c6f384af0daa 0x1ad403286810d6e 0x7ac4a8855f0056 0x7ac04a801700fa)))) (q (q (q (w 0x1a0403980bd00fa 0xac35a80650d06 0x158c2af855b0026 0x1d3449588968027) (w 0x198c03a83170c06 0x6942698927031a 0x10b424584971782 0x158c2ad84af0daa)) (q (w 0x2a942c880bd1bee 0xae00980170d32 0xc5c1a98b3f0489 0x59c08484d30cc6) (w 0x108422d80511b6e 0x2542af84af0056 0x35342ad8563017a 0x4c34c8aa512a2))) (q (q (w 0x5542a6402b802e 0x1a74282842f1252 0xfdc19383851196 0x29a432082851a92) (w 0xafc174833d0b86 0x5443318353048a 0x46c09c818909a6 0x157c2ad84af1e8a)) (q (w 0x51405e80ed0ac6 0x14600985c30446 0x68c08484d31f11 0xac028804702d6) (w 0x158c05e809501da 0x1a645528d4d0ab6 0x1d4a015c013002e 0xb547dd805191c2)))))))) (q (q (q (q (q (q (q (w 0x3b46a483f7008e 0xac1b08393002e 0x1a6455280951a9a 0x4c2b1855b002e) (w 0x226c3a9402b817a 0xd6408d80659432 0x3bac02840738612 0x2845ea8f1280a3)) (q (w 0x3b40238fbb00a2 0x6a424b8db680a3 0x1cc028407d866e 0x3822028cd49002e) (w 0xd6c0aa88350afe 0x5c36a883b0eaa 0x1ce07685630abe 0x156c015807d00a1))) (q (q (w 0xae05e80130ac6 0x3eec2bf899b1041 0x28450188c502aa 0x5c25780ed05aa) (w 0x15fc515876080a3 0x1d9c3b4835b0ec6 0x32fc2ba807300a2 0x7c40f58699154a)) (q (w 0x4c2b1855f0056 0x1ca2015c01701da 0x194c4ef82f50a76 0x1d5c33583d302fe) (w 0x1d543a587690ea6 0x2092028c4c90ece 0x55446283f7175e 0x3b400984af05aa)))) (q (q (q (w 0x4c07680510142 0x14600d8d49002e 0x7d40f781f30181 0xae015805080e7) (w 0x1462c885971549 0x2162b183ff0055 0x226c0318ff718d9 0x3b42818c0120aa)) (q (w 0xac2b18a9d154a 0x37b2043c0170026 0x3a446df90610afe 0x1fb2044c1350ea2) (w 0xbbc1a487fb1d22 0x22404384c30cc6 0x2a9400080ed095e 0x158c009802b153a))) (q (q (w 0xac1ff8361002e 0x1f47c040878ac6 0x1f600081f10732 0x2262df842f2151) (w 0xe7c12082331b7a 0x1fea048c0010daa 0x2561a5851b0fda 0x1b5404a81f90111)) (q (w 0x357c327408981da 0x22409a88110992 0x2141b08091197e 0x6c07685750b06) (w 0x4c0158001010e 0x3a446df4085802e 0x25d414e4089826a 0x1f404a81f90fd2))))) (q (q (q (q (w 0x6c039855b06c2 0x2148558089010e 0x4c36a8563136e 0x3b40158001002e) (w 0x11c4695407d895e 0x190c2e18e09166e 0x42ac03e8403057e 0x3b425786d5010a)) (q (w 0x158c01589b70026 0xae043801b002e 0x3d140b18a9706bd 0x1f409c818880fb) (w 0x158c2af855b0226 0xf4c1dc82ef0846 0x1d540bf89d70e8e 0x46108bad01da))) (q (q (w 0x1d2203ec0170056 0x2eb43aa807d00b2 0x5c0008c2101da 0x12a45a381b280b3) (w 0x1ed43a980a10956 0x3b425780591036 0x3cfa015c02b09ae 0x28402cc0471476)) (q (w 0x1d4203ec02b01da 0xac03e875314ee 0xfb428d402b81da 0x1d4407886d506da) (w 0x2161ad801a80fb 0x3c42b1855f08e2 0x2d0463d8d30810f 0x1d54043876304d2)))) (q (q (q (w 0x264056806300fa 0x1d9c01585630daa 0x5c3b4875f0026 0x2784285850280fb) (w 0x10dc297809182f2 0x12ac25481b50862 0x4c3b384af00fa 0x1d4409a874b0eba)) (q (w 0x2d6c12a407d81e2 0x286403e4095802e 0x131c04a801a8187 0x10bc21884ff08ce) (w 0x1ffc40884ab0952 0x4cc6f687b1100a 0x2d0c061812d026a 0x3c4009807d0142))) (q (q (w 0x24204ac017095e 0x11a40da886d13e2 0x1a7c218843708da 0x12ac254808918ce) (w 0x3c4257809508e6 0x1f603e80a10026 0x24600d83111139 0x2cc204ac1251aea)) (q (w 0x60c03c81e708ba 0x3aca03cc1a30352 0xf0c1af80631496 0x2c2c061c13b186e) (w 0x156c03c810903ce 0x3cbc03e85630abe 0x15d473c40c58056 0xb5449782ef07ea)))))) (q (q (q (q (q (w 0x79c3b388870186 0x1e406281090cd6 0x12bc36a8f2f00ee 0xac2b1855f0ab6) (w 0x7c40f5801b00fa 0x2bf41b340778026 0x7c40f5805300ee 0x6c23884c90026)) (q (w 0x2ec40cc806280a7 0x3d2203bca0302d6 0x2840d9829d0236 0x1f401584af0ec6) (w 0xf2c1a989e280f3 0x9b408e84c10f7e 0x42cc7a4813b03b6 0x254403c89cd0b06))) (q (q (w 0x5c36a847100a6 0x6c039807d0056 0x220c5d783f680a7 0x28400b859d05aa) (w 0x6c029888f0ed2 0x14e00984af002e 0x6146c184d32175 0x2f466589d10306)) (q (w 0x40158013002e 0x14e029807980fa 0x284633807710c1 0x216c41e87c30eb6) (w 0x14e01584af00a6 0x411424a845b0981 0x193c2ba84ab2156 0x20b426484af0daa)))) (q (q (q (w 0x20ec00988390cd6 0x20d400b807d0002 0x1d5441d80a108e2 0x1e400d8053105a) (w 0x14e03e8001002e 0x4948538c01013d 0x20b43aa87770142 0x16d42c240778002)) (q (w 0x270434288e30b7e 0x85c01580130daa 0x14c52b807980fa 0x2d0c3c140c38142) (w 0x12bc06181b3024a 0xa72061c0a100a6 0xac403c40c583a2 0x21943be837f018a))) (q (q (w 0x2844ab80630186 0x4c03e80770056 0x1d1a03bc053095e 0x1dc3ad8767012a) (w 0x14c009807d0056 0x1b945ce84ca8057 0x91c243857d0e62 0x74c05380ab01d6)) (q (w 0x28444e64053881a 0x12a414e84672156 0x1de25780170daa 0x1dc257899500a5) (w 0x113c1ad888280a7 0x158c2af84af002e 0x42ac304805280f3 0x382403c8d2b00a7))))) (q (q (q (q (w 0x191400986d50b86 0x191436a8052812b 0x10d473985a680a7 0x14c14e887d0c86) (w 0x25425786d500f2 0x10bc85f847c80a7 0x164c2f088af046e 0x12bc36a80531c12)) (q (w 0x14e01584bf0026 0x25607686bb01e1 0xa4449780eb16dd 0x27340f881eb051a) (w 0x12bc00b86d52156 0x24141e988888187 0x91c0bf8a3d0776 0x3b4448182b9068a))) (q (q (w 0x2b4264806305e2 0x32fc70480770442 0x158c36a81f103d6 0x6c06180730026) (w 0x31600b802b00a6 0x3266958cc910f9 0x190a066c46b0a91 0x33469580c91ce6)) (q (w 0x4c25786d500ee 0x32600b801b0186 0x256463890bf2039 0x10fc01b823d01a2) (w 0x22bc2f088190bbe 0x1b5412380c91c12 0xac25f80130ac6 0x33e061801b00e6)))) (q (q (q (w 0x10bc11e80eb0955 0x1b5470488af0bc2 0xac25f8013095e 0x190c2f28d2a81a3) (w 0x32407582bf0c82 0x31406780d100ee 0x14c00d80730186 0x17ba029c013095e)) (q (w 0x348c30580a71ab6 0x21842358c671faa 0x20b45578b4b0186 0xebc000801b1a72) (w 0x3c44338865012a 0x5c2c4805301da 0x2182029c013095e 0x5c43389c70186))) (q (q (w 0x19ac327407380a6 0x1aec3bc40778992 0x29f2062ce2f1042 0x20d4000880b1512) (w 0x6c27482ef018a 0x21344378c8900ee 0x4c2b188871112 0x5c03980530056)) (q (w 0x220c03b801a818b 0x32fc70480791102 0x91c03180eb05ba 0x113c63389fd015a) (w 0xac00984af0daa 0x31400b807300a6 0x185436040538186 0x29c25440738a7e))))))) (q (q (q (q (q (q (w 0x10dc2188c7713e2 0x5f4236853680f3 0x3160bc84ca8187 0x19040b982810101) (w 0x185429a86c70912 0x1b7c39186eb0a7e 0x278425480a70dce 0x15fc3e68869018a)) (q (w 0x101c2ba80770036 0x20621b8431086a 0x278437383e90a61 0x6c26480c50186) (w 0x21d43ec88810afe 0x10d421884370102 0x37cc41c4081880e 0x20940bf83bb07a6))) (q (q (w 0x207a064c0130056 0x37cc4c940cf943e 0x14c2ba802b07a6 0x6c2bf80cf14f6) (w 0x246c2ba80c900ee 0x3b3c4a88603048e 0x12ac04c8ef500c6 0x135c04084a708ce)) (q (w 0x14c2c884151912 0x12bc009802b0176 0x29fa040c6d5002e 0x4e41c9906917be) (w 0x37ac4568d91042e 0xac20a865505de 0x6c2ba86d5002e 0x32600080530afe)))) (q (q (q (w 0x3240318b271de9 0x3eec7b4909d1022 0x322426b8575104e 0x12bc0158591082a) (w 0x132400b87dd10f2 0x326029857f0036 0x2b477a8b270951 0xbbc45580c881a3)) (q (w 0x132458a86550f16 0x223c2ba857f0036 0x21e43ee80d100c6 0x135c00980c50102) (w 0x14c2c884151912 0x32600b84af0056 0x32459b905b1105 0x4c02985750102))) (q (q (w 0x89459e4081802e 0x1694321863d0866 0x2b0a064c5c5143e 0x193c32886f5099e) (w 0x6c69c83e11696 0x32442f857f1d46 0xcf4000882d155e 0x20f43e18865075e)) (q (w 0x3b4078886710b6 0x322426b85750102 0xac0298591082a 0x20600b84af0026) (w 0x2042ba89c710c1 0x86c80f40c980a6 0x2f42668cbf0b7e 0x4c36a800105ce))))) (q (q (q (q (w 0x161420a802b097e 0x20d2075c0530e9a 0x3fe1b0836d1dca 0x286c00c850f13c1) (w 0x406217843f094e 0x1a9c111850f16f9 0x170c2f0863d0d46 0x373c0fc81010b7e)) (q (w 0x314068806301fe 0x221c3e8886d1096 0x135c25f80871016 0xac2c884151912) (w 0x1d3436a84af0026 0x21e06480530102 0x18c4948c37087d 0x31408980d1082e))) (q (q (w 0x5fc1dc82ef0592 0x21b441a882107a6 0xd6c00084d70fa2 0x21c00080eb017a) (w 0x322425f85630abe 0x4c0158591082a 0x2043a68585095e 0x355a009c0c900a6)) (q (w 0x319c06285eb014e 0x33346328431086e 0x21e43ee88571112 0x15d4040801310ce) (w 0x164420a8c8909ae 0x5c257802b00a6 0xbe41b18eb68027 0x247c00d402b8452)))) (q (q (q (w 0x2062bf8a7280a7 0x6a043c3090035 0x1a0c00d40c9861a 0x3ae32f801a81a3) (w 0x6a07fc6630035 0x233400d41018afe 0x4763228584821b 0xc62093c6590035)) (q (w 0x19fc00d41438c8a 0x54632d801a8293 0x6a0aac3110035 0xc5400d41698d02) (w 0x656189801a831b 0x160a0d0c9090035 0x276400d41a98c8a 0x7564a1801a83a3))) (q (q (w 0x6a0f4c9c10035 0x3f8400d42199516 0x8965a8801a8443 0x6a12ec8a10035) (w 0x2a9400d425f93a6 0x9b63f7801a84cb 0x6a148cb850035 0x191451642939752)) (q (w 0xa765fe801a852b 0x2a1a156cb210035 0x2efc00d42b18c8a 0xb6e48e801a8573) (w 0x6a170cd050035 0x282c00d42e79452 0xbb645e801a85d3 0x6a184c8950035)))))) (q (q (q (q (q (w 0x191456b430d9bee 0xc4e3228d888623 0x6a18acdfb0035 0x2f4400d43199542) (w 0xcae1ef801a8647 0x6a19bc9150035 0x38c400d433b9d62 0xd4e3228ea6867f)) (q (w 0x6a1adcb8f0035 0x38a400d4379995e 0xe667a8801a8723 0x324a1cecb5b0035) (w 0x1914687439f8c8a 0xf2e3228bfa874f 0x6a1efc6451b8d 0x321400d43e99a82))) (q (q (w 0x10063228f1887db 0x6a202cd170035 0x407c00d440da02e 0x106680a801a882f) (w 0x6a20fc6650035 0x197400d44319b62 0x11663228e948867 0x6a22dc64520e5)) (q (w 0x191462e445d9f0e 0x11b63228ac488d3 0x6a239cf390035 0x3de400d447d97ee) (w 0x125e800801a8913 0x6a24dc9230035 0x19144d6449f9bb6 0x12d63f9801a8957)))) (q (q (q (w 0x6a25cd0bd0035 0x19147d344bd93a2 0x131e6a3801a898b 0x6a03fc64500fd) (w 0x3e8400d44cb9dfa 0x133e2d9801a899b 0x6a26acec50035 0x191448244d78f8e)) (q (w 0x13ae539801a89d3 0x6a100c2010035 0x3d7c00d44f39c7e 0x13e62ff801a89ef) (w 0x1812229c4530035 0x191435645018c8a 0x149e3228fc88a37 0x6a2a2c6bb0035))) (q (q (w 0x191435f41fd83fa 0x2fe32280be8a93 0x6a129c2530035 0x365c00d454d9eb6) (w 0x23e047801a8aab 0x6a041c0830035 0x95400d4105820a 0x2f605e801a84ab)) (q (w 0x6a06bc0d70035 0x14400d40c7818e 0x25604a801a80a3 0x427a00dc0810035) (w 0x3bac3aa40819122 0x15b403e85728ab7 0x13f605684fc80fb 0x157e4098a491069))))) (q (q (q (q (w 0x20ca2b1c46b18a9 0x40b41e345659eea 0x15045c945698572 0xb7416c800e8aff) (w 0x9ac08e8c3c801f 0x160e0e38db48b03 0x16163208e8f0c7d 0x1ff22d0c1ed1531)) (q (w 0x169641988351ee6 0x2992278c2f909e1 0x23d43a886d10c12 0x200440385210e6a) (w 0x3c42848ad91b7a 0x201408f87728b57 0x47e07880270f62 0x427408f8e07126d))) (q (q (w 0x1fec50e81750a7a 0x2b7c2d587fd030e 0x1424400880715b2 0x36f208fc0f10f26) (w 0x142456c41758a46 0x1b0a0bac17501e2 0x14f61f189310c6e 0xe0a2d5c5410ff1)) (q (w 0x14f42d583e507ce 0x1e4c3d88805024a 0x3c46ae86a1045e 0x20440ba880f13ba) (w 0x142456c8509023e 0xd844f6411f81e2 0x5d608f850913ba 0x1b640bb8e350af1)))) (q (q (q (w 0x185c37043838dee 0xe0e1e986c30706 0x1bd42bc83e11fa9 0xe0c17f87110e0e) (w 0x13fc4b3864f0b36 0x8bc3ff87b1100a 0x27741bb866b0d42 0x8be09681330a12)) (q (w 0x2b6217fcadf01e1 0x5d43fe82ff045e 0x3ee20bac50901e2 0x27741b081751c96) (w 0x5d608f85090d36 0x8be0788dbd15b1 0x14240ba880f0a46 0x8be284822e82eb))) (q (q (w 0x202c74884af18cd 0x8bc703873517ba 0x201c0ba8811002e 0x1fea08fc11f1002) (w 0x15ca0bac7930862 0x396207ec9f901fa 0x39620cec113033a 0x1345cf811302b6)) (q (w 0x234065908a8227 0x3f2026c04d173e 0x34c06c808d0472 0x6740b1404b8096) (w 0x1532065c08d13f2 0xbbc07f40d38a46 0x56e26180ea81fb 0x3ffc3fe8fb901bd))))))))) (q (q (q (q (q (q (q (q (w 0x26644eb806302fa 0x20140a281250a26 0x51640787ff0f62 0x1fec0b1d0d50819) (w 0x20041fb88e1057e 0x6fc4008162833b 0x2c486b41638026 0xb645d3840d0086)) (q (w 0x2004403816305ba 0xeea0b1c013037e 0x38bc0bf870f04f2 0x58c3fd8b8107a6) (w 0x2014557819d06fa 0x1dcc062880f0026 0x3c400b8811028a 0x3ffc3fe4163837e))) (q (q (w 0x201c100416382c6 0x2abc5d28024833b 0x4cc372819d0ffa 0x30043fd816b02fa) (w 0x1f840568e711412 0x1ec440280c502c6 0x204407881bf0ffe 0x2e9a0b1c80f002e)) (q (w 0x6764008ac902be 0x2e9c117c90320c9 0xe442068c9a85ff 0x1b545d5819d05fe) (w 0x1adc4008013037e 0xbfe0b186b101a2 0x1fdc027820d1225 0x34417f80851016)))) (q (q (q (w 0x2e7c00b88110d62 0x201c40081bf0ae6 0x13e36a801302c6 0x2c4462840d0ff5) (w 0x13c23180d90132 0x4c0df8573173e 0x4362027c8071002 0xb643fe8ba701a2)) (q (w 0x13c15f82df05ba 0x271c405404f82c6 0x2e9c244801b0aea 0x83640382dd05b2) (w 0x281c5d589cf1d91 0x2342fb8809041a 0x147c4d385191b7a 0x201c02785090a46))) (q (q (w 0x3c400981bf1002 0x13e0b180171022 0x1dca106c5231da5 0x1adc068819d1332) (w 0x2e7c07885d30d62 0x13c3f0820d0ae6 0x201c4008013037e 0x119c06b40d182c6)) (q (w 0x6cc6e5880b1b7a 0x3444048435010a 0x3c400981bf041a 0x2b40b180171022) (w 0x1ff2068c04f0fc2 0x6cc0128dbd19da 0xafc3ff87b1100a 0x13c3f080ad01a2))))) (q (q (q (q (w 0x6a410f404f82c6 0x27ca068c2b10ba6 0x119c3fd80d11aba 0x2e7c2a785310be6) (w 0x13242b9880b0a72 0x3c4027811f08e2 0x1b5400b80131022 0x13e0df8801100e)) (q (w 0x1dca068c1bf0de5 0x26a438480f1028a 0x201c400804f037e 0x13c6518750809f) (w 0x1d4483080f081af 0xa0a2c809009e 0x15e43278655064a 0x9c2978b9d0e62))) (q (q (w 0x319c25480e302fa 0x28645018e85118a 0x1ffc3d887511d22 0x16640278751096e) (w 0x3a444624027828a 0x1620a2c04f0ff6 0x2f7202cc04f1d22 0xa420b1c01715d6)) (q (w 0x3a140448809085e 0x1d4440384b70b3a 0x3a440d98e9101e2 0x13c03e85230a42) (w 0x119c1564089804e 0x2d0c4048dbf0952 0x153c74884b701e2 0x13c3a880890aa2)))) (q (q (q (w 0x2882044c0d7004e 0x6ec65140d78c92 0x13e02787510112 0x1b4a044c1bd0401) (w 0x386c419419d8d26 0xd247068346841b 0x167c22c8832843f 0x190c2e180811d0a)) (q (w 0x1d5425b87e51fbe 0xac607a82888103 0x34ba07ec66901f9 0x164c53742df99c2) (w 0x16045ec42ff884a 0x47470f43259276 0x1b5415b82bb04d2 0xe4627388388707))) (q (q (w 0xf96017899d1075 0x29d44378f9911fd 0x21ea1f3c5950b22 0x10941e983d1033a) (w 0x3fea0cec5950b2e 0xba21d3c3a706c2 0xfcc0ce881d15b2 0x14241b087c5024a)) (q (w 0x3d546f3894d0f02 0x7bc61a85970b22 0x1da206c1f503e6 0xf9c43787df0aee) (w 0x7cc0f781f514ea 0x165c17484c90b2a 0x1dc417443e78b22 0x370c3e285910b2e)))))) (q (q (q (q (q (w 0x10960fa81ef03e6 0x15c0528b8b0795 0x9621e5c5950852 0x1c341e58ec704fe) (w 0x327457a84830e46 0xebc420858710de 0xf2e2c8859705d2 0x15dc03b86cd10f5)) (q (w 0x1094285850f0796 0xba41f380630596 0x30d42ca85970b22 0x1f146e1840d10ee) (w 0xba60f781f503e6 0x20740ce8297074d 0x7cc0fa81ef186a 0xf2e3178602874f))) (q (q (w 0x18c1e58a3d10dd 0x91c84e8467074e 0x30d40ce85950776 0x1f14264881d02fe) (w 0x334c0f781f503e6 0x385c437419d85d2 0x16e42de862d085e 0x164405682a303f2)) (q (w 0x238c03182cb0b26 0x30d42c98591033a 0x6760f981f503de 0x7d41b0894d1ec1) (w 0x2172174c1f303de 0x7bc61a82e91b9e 0x67440381f303ea 0x10bc2de904a85d3)))) (q (q (q (w 0x16440fa84c90a0e 0x7e42c981f303de 0x10ac2cb859104ca 0x7d40f987c5026a) (w 0xba40ce880703de 0x16443168a20833b 0x21da174c59303de 0x10d442e43a7943e)) (q (w 0x67400082e91b86 0xf2e0fa81ef03e6 0x7fc2d3863b1de9 0x18c0568807180a) (w 0x370c1e5819d0002 0x7cc0f781f505d2 0x1e82174c19d0002 0x3c0c3ef8ad11c8a))) (q (q (w 0x30144b082bf103a 0x7bc056880703fe 0x403181f503e6 0xf2e174886f033a) (w 0xafc1668e751b81 0x7cc05681f90546 0x7bc0ce806303ea 0xf9e2178e16859b)) (q (w 0xf2c43582cd0b7a 0x164c2c882e910de 0x72482642cd80c6 0x164431882fe85d3) (w 0x142450d42ff859a 0x37040e485710797 0x12bc21a88070b3a 0x1f1417f8dc31686))))) (q (q (q (q (w 0x40f781f503e6 0x304028440d833a 0x7d40f987c50856 0x7d4174405183de) (w 0x10340ce81f303de 0x7cc82642e980a2 0x14420681f503de 0x193472783a6881b)) (q (w 0x286c53e85070a12 0x10347728361026a 0x10d402882e919a6 0xb343e282ff1b86) (w 0x21140ce8001100e 0x7d40f781f30856 0x2c00a813c80a3 0x7be45f8812833b))) (q (q (w 0xbe1f2802f1025 0x2e820f9c0510401 0x14421641f580a2 0xb3602889fe8403) (w 0x269a174c051115d 0x14411242ff80a2 0x260288008844b 0x502148c0510521)) (q (w 0x144644414180a2 0xf960288d4e874f 0x364a206c0511ae1 0x1441b8442580a2) (w 0x10a6028870886e3 0x3d22215c0511b5d 0x14420c442d80a2 0x10c6028902a8833)))) (q (q (q (w 0x2632231c051173d 0x144697446780a2 0x1176028845c89cf 0x3292244c0510911) (w 0x14451a44ff80a2 0x14f602887348a43 0x3cd22a6c0511ee1 0x1446a8458180a2)) (q (w 0x1646028903e8b0f 0x6022c9c0511c0d 0x144348418180a2 0x165e0288e008b2b) (w 0x114a2cec0511351 0x144180445380a2 0x167e0288dc48603 0x122129c05104a5))) (q (q (w 0x144178404980a2 0x23e028808e85e3 0x44a007c051001d 0x144026411380a2) (w 0x12e028804a809b 0x342065c0510195 0x14404440d180a2 0x14602882de8113)) (q (w 0x380a16fc2d920c5 0x265c1f983f509c2 0x130c1ed45a79666 0x4a41a482ef0a06) (w 0xe2c2068b6487b7 0xd0c1fb440d83e2 0x275c1d98a7c8687 0x20f22d5c36b1bb2))))))) (q (q (q (q (q (q (w 0xac5c045ad8fa6 0x2e1a015c3d311c2 0xf446f245b184f6 0x16d65bc8c988b67) (w 0x16e61fb8e3d0365 0x102c20484070b59 0x10347ec842a880f 0x58c260856e8813)) (q (w 0x154400b89cb0a7a 0x102e3168bda82c7 0xcd40cd80c7062d 0x9942118290862f) (w 0x18b436b833f062e 0x86c12e82370202 0xcfa148c007060e 0x122c246856b062e))) (q (q (w 0x13cc0b486a90402 0x18b4148829d0ba6 0x1c12e82370202 0xa46183821b0016) (w 0x18b40808ceb17b5 0x10cc082429d8522 0x4160808323067e 0x135c382801b04a9)) (q (w 0x5c25c8105001a 0x4043168bdb053a 0xa44183825d046e 0x101415881a68037) (w 0x38740eb8491032a 0x18d45db841108ee 0x31244a541058a8a 0x6ec68f425589a6)))) (q (q (q (w 0x1a6214ec1a5034e 0xa7412f84630ba6 0x24bc036825501d6 0x44006897309f2) (w 0x18b400b80bd020a 0xa4412e82370202 0xc1c00d82170002 0x187c112401b94f2)) (q (w 0x84c1a7819b0b2e 0x123c1008b7100a6 0x15aa036c1010c5a 0x35a082c0170d92) (w 0xc8c082822514da 0x3419f84d300da 0x114422a847704ca 0x114c1ad80530402))) (q (q (w 0x103c080862d091e 0x1421f40538036 0x18b4247835b08ee 0x40402984230036) (w 0x89435482e680a7 0x6c0808cad01d6 0x1aac658406d8782 0xa24003803d0076)) (q (w 0x32b421f82e7018e 0x29b42b5845d04ca 0x6c080862d09d6 0x32b4112403b80da) (w 0xe04210803b8076 0x40431690ab027e 0x1b61e0801b081e 0x18b40368427027d))))) (q (q (q (q (w 0x109c156406d8202 0x14c03685fb0782 0x126424a803a818f 0xf0400d840f0402) (w 0xab200dc0c700da 0x1b42fd83c10842 0x2dca00dc01b00a6 0xee13a82710a8a)) (q (w 0x2f6c10e89cf14d9 0x118c2928fae80a7 0x405e829d0aba 0x75416686d700a6) (w 0x1ac19f84d3066a 0x14008800d00ea 0x85c13a405384ca 0x118c05e406b8a8a))) (q (q (w 0x1aac1008c73093a 0xa2c0058a210ba6 0x9c401d81eb051a 0x6c035801304ca) (w 0x1b4107841880db 0x134c0ea8323077e 0x1ac36b8479067e 0xae2036c01b00a6)) (q (w 0xff405e4075880a 0x29bc24e86ab08c6 0x155a063c0130402 0x141a06bc55d033e) (w 0x1f40d380bd1d16 0x40626180f501ae 0x2f474583491621 0x3cc06b807d034e)))) (q (q (q (w 0x354080828905de 0x1adc217845706c2 0x108428f85d30b6e 0xa341458699018e) (w 0xabc03a827303e2 0x54202803b054e 0x4c035806d000e 0x6c02984790dae)) (q (w 0x1eda01dc265012a 0xc8c10d87451546 0xa3c4bb8c2680a7 0x42406b8165137a) (w 0x80400385590aba 0x174c117854f002a 0x3e40ca821d0402 0x66c0298007002a))) (q (q (w 0x6c14481d514da 0x153c2ac855d0a72 0x174c7dc406b878e 0xd842db83ff02ca) (w 0x4d42838dcf085e 0x29ba036c463028a 0x31fc1ff8a9d0d56 0x131c2ae86d5017a)) (q (w 0x10406c84fc80eb 0x3eac24485b708ae 0x84c1bc80630172 0x118c0368001042e) (w 0x7e401d848100ea 0x1c00680f5187a 0x134c0a880fb0db6 0x1b5412f84130986)))))) (q (q (q (q (q (w 0x2542ac855d0026 0x1aa036c01b098e 0x101461e80750076 0x1b42638007001a) (w 0x31a006c6d504be 0x1534145893b16e2 0x1b541e38e470076 0x118c799403b8092)) (q (w 0x2f2035cb71187a 0x29bc23186ab07fe 0x1d6263855d0daa 0x10c42db803d0219) (w 0x1ac03a8c7f0ba6 0x1b5453684c7066a 0xec0b590070ab2 0xcd423a85390646))) (q (q (w 0x1b5453684c70512 0x97c03681d50ab2 0x24ea01dc00d0036 0x2f4231801100a6) (w 0xec00085451966 0x1b414481d5001a 0x14e436a85590036 0x5f40d8400d84be)) (q (w 0x3f64004403b814e 0x14e274882c807b 0x1f9a035ca2f06b9 0x16c52a406d83d6) (w 0x283451d834d1b9e 0x17642314075880e 0x2f429186b70ae6 0x21442640b9874a)))) (q (q (q (w 0x153c20a8859070e 0x2f40dd85730172 0x148c35b823d1b36 0x1b541d280170026) (w 0xd746de40b983d6 0x1adc08580c78236 0x1fc206ac1eb0342 0x310421a88bf0b72)) (q (w 0xbbc14484c30a0e 0x8cc6de804f0692 0x1d3405e8361072a 0x1cc03c40d78daa) (w 0x141443488830946 0x1e62fb81b30a06 0x22a40ca854500a9 0x2f40f6811b1b7a))) (q (q (w 0x994334807900ab 0x142414985610ab2 0x25434f80d701aa 0x1e600b80b90e9a) (w 0x1e144368a5910c1 0x219c52c878a81af 0x35c23589eb10f2 0x434c2df40d78d3e)) (q (w 0x175436a83950426 0x11ec2ba80d681e7 0x3542cb85091486 0x175436a8f2b002e) (w 0x1654104806281ab 0x36f406a82331802 0x7ac0f6807901e6 0x1ada06ac6d50172))))) (q (q (q (q (w 0x100c6de85610216 0x2e406a80010742 0x17dc0b6806281ab 0x1e404a82e31fea) (w 0x8c406380170e9a 0x1adc2b085090172 0x1e606a8239047a 0x24c04aca1b009d)) (q (w 0x1adc28481eb05c6 0x2f2049c239047a 0x11e424e8093012a 0x3c421789cf000a) (w 0x3cac07985bf0b2e 0x5c0f5862700f2 0x142411886d50026 0x8e411e86b70ab2))) (q (q (w 0x3b2c3ba407981aa 0x2e040d7836b02d6 0x14146208d1107ee 0x68a049c017009e) (w 0x62c64f81171182 0x1b544778357032a 0x1e400d80b903da 0x15843598231017a)) (q (w 0x8f435b85190ab2 0x24c07840958472 0x14242b08559012a 0x8f406386b70d66) (w 0x7b415f82310472 0x2f403c801b0172 0x11940ae84408127 0x176435b8233047e)))) (q (q (q (w 0x153c31588c308c6 0x5c0f586d50ae6 0x261c40f40958026 0x6cc44d85f70132) (w 0x2542848c0100c6 0x14640938054812b 0x8dc0d086b30ab2 0x36f484a8395018e)) (q (w 0x2e40f580950236 0x1e400d8093017a 0xe540d080c680ab 0x1d4a03cc1eb1b7a) (w 0x8cc44d8a190b2a 0x6fc03c810b0d6e 0x2e40f680550ac2 0x13344544055817a))) (q (q (w 0x3b40788155007a 0xf60f581ed00aa 0x46de8d6319c5 0x9201ec0b9007a) (w 0xa8c0e68343100a 0xb2c2038c01015a 0x1e61f2835e80ab 0x14dc02d8b630e3d)) (q (w 0x142c4f084ad0a62 0x24e20384c90a1e 0x7340e98cc30f99 0x2e62388882812b) (w 0x21f442f80d5802e 0x290411b8b6481af 0x3b7421540f3872a 0x2b403183c71da2)))))))) (q (q (q (q (q (w 0x2b4a07ac6d50132 0x354c50640f9880e 0x13602680ca81f7 0x3762065c4cf0dad) (w 0x3e41e5410183f6 0x14e429d853f0ae6 0x42e2038250820b 0x1f22086c407050d)) (q (w 0x101c3724117880e 0x54620386e6828b 0x1c8a0aec4071219 0x101c36c416d880e) (w 0x67e20386dc8317 0x27da0d0c4071739 0x101c6cc41a3880e 0x7562038dd0834f))) (q (q (w 0x5da104c4071ca1 0x101c0744177880e 0x96203802481d3 0x26c2112c4071489) (w 0x101c4a3422f880e 0x37e20380de8463 0x28ca119c4070e05 0x101c0cc4251880e)) (q (w 0x95620385288333 0x272001c4070005 0x15a4031409d880e 0x1a9407e834884bb) (w 0xa1e70980ec81fb 0x2f72146c0172149 0x5c4e5428f802e 0xa4e3178ece8523)))) (q (q (q (w 0x1b214ec1ed19cd 0x4170406d8c5e 0xab609283a8854f 0x3baa157c21b0529) (w 0xac61fa83f305aa 0x20d44108cc5110d 0x68a15cc8891016 0x11ac4fe85eb04fe)) (q (w 0x9fe7dd868a8347 0x8641c58a6709c9 0x3854412421984da 0x1a2a166c3f107a6) (w 0xb86409883502fe 0xb84166827f1111 0x57c05882bf00c6 0x1d9a13fc3610016))) (q (q (w 0x1d2c3ae8753044a 0xa5c04f8e2b0b5e 0x110c29c827f016a 0x5c65485e10ae6) (w 0x16fc2e180ed0026 0xeb40dd80370daa 0x34540f5835f0662 0xcc01a8295017a)) (q (w 0x3ab2112c001000e 0xa5c04f89fd048e 0x15cc0df80b501ee 0x1abc1cb85d308c6) (w 0x15d43a685bf044a 0x3b400986d50016 0x2f468a8361006e 0x1c0198035052a))))) (q (q (q (q (w 0x23146dd42258002 0x2d604c80b50b72 0x22c13fc1bf1f5d 0xb3405a8d48859b) (w 0x227c3a940b58daa 0xb8e1f98f8b07a6 0x69427a88d3098d 0xed2173c08b1a66)) (q (w 0x6ec1cb82e705c6 0x1b5411285c1016a 0xdc04c8f3d002e 0x34541af833106c2) (w 0xcc01a8295017a 0x3a6a05ac001000e 0x22c0af81a51c3a 0x4c36a800b000a))) (q (q (w 0x5c1d682e30376 0xcc41b080991e7a 0x7ac05e8d1506be 0xd414a80b503fa) (w 0x57e00080070066 0x57c1cb82cd05c5 0x3cf400b80b503fa 0xd7c19883610132)) (q (w 0xd414a80bd1a2a 0x2d600080070066 0xed20afc2e31a91 0x377423b8603117e) (w 0x18c1378faf011a 0x16fc0af8d45037e 0x2d422e824111d2 0xa541b08331017a)))) (q (q (w 0xdc0198d1506be 0x140008099006a 0x3cf400b86d5000e 0x18c15f8e208067) (w 0x1b5401bc8bf07ee 0x2416c8040811b 0x23a41c481c501b2 0x10600980010086)) (q (w 0x20cc3bb88151071 0x1d5201bc001006e 0x292a021c83320c2 0x38bc46882ef186e) (w 0x10c44f8c210ea6 0x41b080370082 0x5c01980ed0daa 0x6f)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,143617366974359995321851920390),(4,98967590600839),(6,9298199468923317624946),(7,810745251450986635),(9,1827025),(11,2072799),(13,15772475506),(18,3689641575109122867214),(19,100066095161398),(21,309519770349819128640803627054),(23,1135012671697158205),(24,139100771770541),(25,1004404983767097479),(27,74961887322785899127169159),(29,11),(30,136904164319346),(33,1035933477075869760),(35,100065222516762),(36,1040454121550086312),(37,515041695480689663049148276878),(38,58638805916562366233976973),(39,12215099446),(40,8781699616766715854990),(41,1053947873639006234),(42,12214345775),(44,837769596785844278),(49,1425454),(50,12483428374),(52,702645112874147868),(53,824250001340768304),(54,8671005642625155195053),(56,8633895950355446554678),(57,8389558349),(58,34457595853724774448676870),(59,563016481593114711),(60,6899906536868456743062),(61,68727194738717),(62,990910677492433040),(63,70730646814484620961644594),(64,490282290416566705422061797390),(65,1053964921237373042),(66,8228220722363291811947),(67,100617462112370),(68,7121285471904203939954),(70,8228072093680654622776),(71,9187519002829107642383),(72,842273743283347481),(73,2454456318477317161423346642075654),(74,15435751459),(75,1035933479625678890),(77,8523400165387843002538),(78,1751932692922023953),(79,127005874454574),(91,12215058583),(92,9298194904293009309783),(94,122608432676978),(95,1040432126954569774),(96,8228058599376661930071),(97,671755),(98,712723),(99,101166211072023),(100,102816485367922),(101,999901933895573618),(102,1135033557652955178),(103,8486340009964115378234),(104,999917877552455825),(105,136901345615986),(106,8486506639852397445207),(107,1053968771608109158),(111,247614606623436526676418412554),(112,41210814433556603670356409465697288326),(116,34456525915544701768908806),(117,134155586912370),(118,1523798),(119,12483526683),(120,1491030),(121,1121515067021910185),(122,67404514350056842053427215),(123,1053925885352951895),(124,247614305093047990154204168202),(125,1058448728514027575),(126,63473070155292609173970966),(127,134154512908402),(128,292766415130648601),(129,1040432130579177622),(130,34563173385459633361088490698052878346),(133,264949393471234821048244518918),(134,37783396425422548939063325),(135,8117409665079062012051),(136,1121523313090437255),(137,58638805916562366166868105),(138,101708516966422),(139,14942407690241203429452),(140,1139532215182950464),(142,15705333875),(143,119309226369078),(144,7084198311377467080751),(147,134705409581170),(151,391845606865551379),(159,1071986469458690252),(160,98968060395688),(161,819754100241612915),(162,1823976541990764550),(163,869290946692645017),(164,139104933027954),(168,1841990940500246534),(169,1053942375611023402),(170,102816619585650),(171,35738087669789),(172,63228831522871),(173,134155586125907),(174,1747451636638908488),(176,606227),(177,1139517369091334297),(180,136905641074802),(182,1837523629186318408),(183,544992185666691097),(186,6863008536322431139894),(187,1751932692922064902),(192,6899906538517992513686),(195,16980123835),(196,8117405149934361149586),(197,1751918947952836614),(198,102816350888050),(201,9298217483321826730157),(202,100617327632498),(203,1139540460647653546),(204,450395700019347473),(205,134702188298408),(206,13087473815),(207,1769933346462318598),(208,222653386547206),(209,32342381497763845858476038),(211,2535600817008836415911597307133986),(212,15436898419),(214,129205704024239),(220,2515288693821595278891962281033762),(225,9298276030114432434290),(229,80273610948643),(232,1017928977057505394),(234,16616587303057544092882480982233595910),(235,873792345753075846),(236,873796743799586950),(237,124804368777350),(239,71938170577938265384550415),(241,14905419600110310195234),(242,1053945129088679983),(243,873793445264703622),(244,842273746773524594),(247,864793386929291311),(249,869297543158382706),(250,8191327260609185595549),(251,107214464712872),(253,274752016621166617),(256,116561924391106),(258,10846928735012546469894),(259,10847144907794660253702),(260,1751930493898776586),(262,69520318645993723625136175),(268,136901480063090),(270,819750800968704134),(271,88859811129698100147765288),(272,16980287602),(277,74962034730071763123183671),(279,2170465433734650055646644197867538),(280,16616668450029234759063359578326515718),(281,3689641581156973805602),(282,126455515504777),(285,34760639186070445586989094),(294,56628540203025),(295,100616656707630),(296,224307083640913),(297,9335174024612338483314),(298,2028401910403553474787407386845190),(299,10994736874783114616842),(300,10994736881380184383498),(302,7158178958401013170222),(303,124259646742642),(304,1139532766012244125),(306,134155586928754),(310,1121515066753458290),(311,837765199746654346),(312,1053937981860438154),(313,1053944578930204810),(314,1053944579064422538),(318,58830449418317),(319,54407454853935372958834828),(323,86322065752150),(324,124258908258418),(326,139102717714577),(327,139102180843673),(328,139102986510496),(329,1058442131310518414),(334,70730536273670254154342569),(335,9187451394952520015931),(336,8486322008206566834190),(339,453140160266007568971241242688),(340,1035907085038174224),(341,13354803214),(342,1058448728111374361),(343,69822329095781459772366963),(344,1116992772810219580),(345,97863179329587),(348,76171477274730076348792938),(353,1058448728514551943),(355,106114751733806),(356,128653061865498),(360,66524815892497),(365,1139547610090455154),(367,8707705472140105195665),(368,8633941019884945670191),(370,534852968530333105804636798990),(372,9150657044280013029574),(373,8634112159971199967296),(374,102816619511922),(376,8228058602125911007374),(379,56631425966121),(383,136903761952962),(384,9335106450273204412561),(385,68727195132007),(388,842274297670320242),(390,138555109695602),(391,1139547610694828146),(392,9335169522659562455155),(393,9335169522659562496115),(394,1098993770350174322),(396,1121511768487010418),(397,2072814),(402,4827785466864061548877496284397683),(405,139104932823154),(411,1139547609419415666),(413,1139534962821079154),(415,124256760512626),(416,270248417060904986),(418,8634112156672665083962),(424,8634112154473641828406),(425,76171514150199426742018163),(426,136349106503695),(435,1116978477884399644),(439,9039972015756733325373),(440,999920076575678609),(449,69823694172871608386240627),(450,614054529363309102598229131288),(454,9298217483321826730154),(455,8781690619463736828070),(456,76171477274730071583096892),(460,8338757084265414074482),(462,1058472919582482546),(463,9298194907592080949304),(467,116562259886225),(469,12214263831),(474,1053968769527316494),(490,14905446625006609326090),(491,1053947875585507377),(492,8781195150378477469711),(493,626472919716927443170583044121),(495,6863017558368448749683),(498,842273747646120104),(499,13355540527),(500,76171477238698530349047922),(502,623996740100554288130782445682),(508,71939609680754860836143126),(509,9298276030114096889970),(512,71939609680748272357286003),(514,124255217016946),(516,9187320822454533054599),(517,71032915316043897478955142),(523,7158178974345475440754),(524,842269348861263986),(527,107214867447922),(530,8523238036351483216022),(532,999905780441489553),(533,98967590625448),(534,8523238035800989048982),(536,842272097640358027),(541,12027736550504988753992),(542,15436677319),(546,7248355399),(548,8523229028602338467990),(550,1012672735015357649503190843426),(551,58830785011792),(556,1044962120431878259),(557,6863013051470286495859),(558,98967590600818),(559,8670987650767372263562),(560,8389484586),(561,121509458231453),(563,6899906536868590977174),(564,842274847359058035),(566,842273197957398643),(567,68726658097237),(568,68727195131991),(569,8670843515786073522290),(572,15705137290),(574,1139547610090733682),(575,58830449516621),(576,842266599142613106),(579,7248633898),(584,1058470172212961421),(587,1139547610090717298),(589,1139547610493419634),(591,1121515067424546930),(592,63228831522838),(597,1103481976277581939),(602,124257364779122),(605,544998784011919398),(606,102816619380850),(610,8634112159971199680562),(613,56524034345510701504708722),(616,12470512451469814947858),(618,842273745229897842),(621,112434676557185976996626482),(626,14564352146),(627,8781460923237484789902),(628,8633940980852282884122),(630,15503966267),(631,1117027412326547608),(632,4243233054552609906714),(635,102816485163122),(639,7121285480151480762521),(640,942181),(653,6863013050369096867955),(654,75264413894063489994137742),(656,106114953076896),(658,1121523314298642585),(659,1103484175300837491),(670,139101241286801),(673,1121496924475826326),(674,124257364795506),(675,15906513000),(676,1139513521807401075),(678,98967926169768),(681,34760307036575336273035270),(682,824258247879999602),(685,9150449851753615007760),(687,8633941019883402051631),(689,1135035759427559499),(690,8486367028263948648490),(691,864754356279836694),(700,194620672491619),(701,194621209362531),(702,194621209395299),(703,68726657622042),(704,589330187723301519778324537516),(705,106113677058071),(706,297138254189013385769539436578),(707,98967590600871),(712,106114348982425),(713,1139539912905212057),(715,1121523864255873208),(718,9187478454487999553681),(719,106114885968032),(720,1139547610358931637),(722,579425458704555252495883436079),(723,309521281802273096545872609314),(724,579418808948415062281202778248),(725,391848905669009433),(727,1135035761441079388),(728,2150183024433192946639856491315210),(729,35738087735325),(730,71031550081333809489592454),(732,8781438400284364046358),(743,1040455772025577647),(744,9150422813657874776121),(749,136355080093896),(750,128108541313192),(752,136355079848104),(756,56630755123225),(761,6174687291),(763,56630755123222),(764,12215091247),(768,122059280818321),(782,76171476869363772042919952),(788,130307833036972),(794,71939757254709658328088714),(804,1135036313881764015),(811,68723436568605),(825,757657087291571744494617780242),(829,13724936101522781741108),(830,13724936103172250435636),(838,869290946961055897),(841,139103053611036),(842,95667175825464),(847,1916963),(880,14315123789751604543522),(881,2312442300355490579888528234397714),(884,15089887040847405711394),(887,10220333918252827754502),(888,14499591230488700059682),(891,3187043),(893,1004405532986228875),(894,3186987),(898,1058468520059568296),(906,35737282363409),(908,589312355587743259894876323974),(910,80273610948709),(919,1035908187906162790),(923,1058448728514674830),(925,262473513392659557448776220682),(928,702641815480746012),(929,1116972981198831736),(930,1053922586415644778),(934,15705358563),(951,56523075042764573104979992),(952,63228831531095),(967,16040878255),(982,7158178974346951868550),(985,819735405792378934),(987,837749804301860922),(989,864771402066083904),(994,98967590600790),(1001,47834259341382),(1003,1035952721415782575),(1005,4612231017761222754369),(1020,563016481593065532),(1097,6980165667),(1100,9150404801458388541468),(1101,483350),(1102,102816283287577),(1103,4362534929),(1105,8389460045),(1106,66528238952536),(1107,126456320278555),(1108,100617260703894),(1112,463901001410535466),(1116,828762948495417479),(1119,4362534959),(1122,483342),(1123,15089887047994768236578),(1127,544971292731129894),(1132,66527366414392),(1136,68723839295544),(1138,136904768413849),(1140,100616656593031),(1141,80273610948694),(1142,1134987379708313724),(1144,2312442301262406305528384630046738),(1152,8781442908839042203787),(1155,1040432131183337622),(1164,126453501706266),(1170,139104932937909),(1173,1040432130981970062),(1176,68723839205405),(1177,8486340029205837258813),(1179,8633895944856009097242),(1181,130857387450534),(1182,66527366266918),(1186,76171514118675878886400139),(1188,70730388533078430749868174),(1193,481918149437284378),(1197,102816753819802),(1199,837749804301860878),(1201,9150639008432972570679),(1202,824250001340702771),(1204,71939720181062681064751242),(1205,1116998270905163831),(1207,463901001343385614),(1208,5838954521),(1209,1071985919098314891),(1212,66524816007216),(1214,1116999922856960055),(1220,517946946456313882),(1221,12550815766),(1225,8486367031561879601216),(1227,68726658138172),(1228,5838856217),(1231,66528238952504),(1241,1121530463070650568),(1245,8486326530506415587462),(1250,1135009370880311383),(1251,8389484642),(1259,5838684185),(1261,7158160958848662446218),(1262,563016481593032760),(1263,63228093325338),(1264,30226244881179669325561862),(1267,68723839270941),(1269,68726658187338),(1271,6174621755),(1272,247614305056154502556540813318),(1274,134698295418968),(1281,213009),(1282,3959660566),(1284,385050),(1286,5838921754),(1289,3154354193),(1290,237590),(1292,180241),(1293,48384350666807),(1295,66527366496326),(1297,109413756493959),(1298,100066027552795),(1299,122610110701752),(1303,12415672368),(1304,1053947871424413722),(1307,56630755123282),(1308,101167352135815),(1309,5838921742),(1310,7181320251),(1317,95667175825457),(1320,130307027828941),(1325,35738087784477),(1329,1058442681200550027),(1330,7248289809),(1332,864793387063443478),(1339,5838954551),(1340,15772475614),(1342,47832514355250),(1346,517973337956999210),(1350,1040432681274515591),(1357,7181402194),(1359,1237051),(1366,68727262240860),(1367,68727597441077),(1373,1135012667535532079),(1376,5838921757),(1381,123617277192009961460531234),(1383,101167352037399),(1384,8389484573),(1386,138548129792015),(1388,63227824889878),(1389,32040297801453765893636102),(1394,30226355597677859222863887),(1400,9150449853955188408377),(1402,66527366348848),(1405,63227824889881),(1406,8389279773),(1408,247605539200129040543652315146),(1409,68726658236496),(1410,842266599276822666),(1412,102816619602074),(1416,128655075442742),(1425,563016481593196636),(1426,247614305093043486554576797702),(1428,237582),(1431,116004383023126),(1433,68727262240828),(1435,1135043460975263849),(1437,842257796472168470),(1441,56630687957006),(1444,66498742309027761852973196),(1446,9187451429043555442842),(1447,124806583189619),(1449,1000293334364091801536485982242),(1451,48384350699527),(1458,1121499123901980838),(1459,222108463186019),(1460,1237018),(1462,563016481593188444),(1469,63229099958331),(1472,68723839295536),(1476,102816082509963),(1478,1116992773347090489),(1481,7181402138),(1484,68725651284021),(1485,117269494144196338226946082),(1493,1040428282691068039),(1496,129205167055002),(1499,1058470172212674698),(1501,106115020095641),(1514,68723839295505),(1515,1040432681274695830),(1517,71939609680754869359984774),(1523,752164363649351735),(1525,35737819275289),(1528,563016481593163832),(1530,139104597401805),(1536,385046),(1537,3691372569),(1538,463901001410535438),(1539,4362567727),(1540,48384350765111),(1541,1171482),(1542,5838921775),(1544,56630687907854),(1546,1425434),(1548,562985691509047338),(1552,138550948528252),(1554,837768498281513018),(1566,1071983720075149446),(1568,126456722677824),(1572,14832787602),(1574,139104597393580),(1576,130307833036971),(1577,71937949244090909535092874),(1579,1139539913509036205),(1580,102816082665626),(1581,15772401839),(1583,1058470169796796554),(1584,94012271190042),(1585,9150625516330956480680),(1586,7181303878),(1587,7181303822),(1589,15772401710),(1590,1116994972370542650),(1606,1004399485672153223),(1607,67404772608979124358602918),(1610,1103488573884522677),(1614,66527702081584),(1621,1121523315976298665),(1635,562985691509088281),(1638,138554169589835),(1639,134702456807590),(1640,1035911485299933273),(1642,106115221545133),(1643,1071953480082833547),(1645,68726657867805),(1649,1425430),(1653,15503966383),(1655,1071985919098577035),(1656,3154329622),(1658,517946396431958042),(1659,106115020071065),(1661,136902151151776),(1662,517972787999858726),(1663,126456320278550),(1668,11677155350),(1672,1135033558256771143),(1674,101167351849095),(1678,14462490573459618586630),(1683,35737282363430),(1685,1117021365884239977),(1690,1071985915743019023),(1691,1134973634403524694),(1695,1058442131310518411),(1700,105565599694912),(1702,124806650757288),(1710,9150404784419448447030),(1714,136902151053358),(1715,1116992773347287094),(1716,61057653792573688533327926),(1718,1135037963753251003),(1722,544998782669103126),(1726,136903225057464),(1730,824194469963718682),(1734,2028374673607142817089751238328326),(1735,824241199543345166),(1743,8781690634856765448326),(1744,517946396499173398),(1746,517972787932618802),(1754,10200997911),(1757,102264782405655),(1758,12215058455),(1766,98414076256343),(1767,47832514355238),(1771,3221610534),(1772,35738154885145),(1774,16913375373),(1775,11878653990),(1776,1237039),(1780,864792845160399020),(1781,8375646064413279936594),(1785,12953444497),(1790,720662261437972554),(1814,68726658187306),(1815,68723839295538),(1817,91812912316438),(1819,6715299453199515582519),(1821,1053947874310512704),(1825,1035927975759634514),(1827,130304678666394),(1829,12953518237),(1830,63779392643122),(1835,4362567697),(1839,8486367013419199496214),(1840,11878801464),(1841,12953493657),(1844,12215058491),(1845,3691102215),(1846,68723839295535),(1848,483375),(1854,168799994745461830155495944966730982686754),(1857,864786796436979768),(1859,950361788171845811),(1860,62871559003796005113151628),(1862,3154460710),(1864,100065222246415),(1865,7674638254518985408648),(1868,102815948292142),(1873,1040438178831933500),(1874,563013182521401386),(1877,12416589889),(1889,68727194968093),(1892,1121523314097250473),(1899,106115220496426),(1902,8781474434036165386382),(1903,8228072111824878878862),(1910,66524816048183),(1915,385053),(1919,35737819275281),(1922,66524816007215),(1924,35737886433309),(1925,3154403342),(1926,4219216619129252624088776238530696),(1928,136904768684089),(1930,3959660558),(1933,100609676410927),(1936,6752183906659150979086),(1939,105565599039535),(1941,130857454854339),(1942,11207565354),(1951,102266795638811),(1957,9150639008438073245744),(1958,2515288692006767599849477475942428),(1962,136905573720217),(1970,1035930174715650106),(1977,4243233079294842822703),(1978,63229100089386),(1979,1135035761172906038),(1981,9150620990736599302200),(1985,139104597393589),(1989,138550948364302),(1990,99517682008208),(1991,7158165463548002771082),(1992,8117288054694178029595),(1994,106114483200145),(1998,1134990677303287855),(2001,68726657990698),(2012,1116998272919207993),(2013,138550948364315),(2017,9298212957725321977899),(2018,833234658661392472),(2021,837758051913515063),(2026,563016481593188412),(2027,3959873561),(2030,12550750230),(2031,105562780344367),(2033,12953198641),(2034,131407344877615),(2040,16040943662),(2042,1121502421832769696),(2046,10133921839),(2049,864793393237590071),(2050,1121502421430042769),(2054,1116992773616238712),(2055,56628540203050),(2056,8486322008206566809616),(2060,589318098501967333686550683782),(2062,8633859946850014077069),(2064,960679253106959632739512737826),(2065,1022419930287661190),(2067,105562780327978),(2070,7158178969948368552070),(2072,4362461226),(2073,102264245534735),(2074,15503966230),(2077,139103053611202),(2087,1121530462600626337),(2090,12483526678),(2096,6912925713),(2099,1121515066753458342),(2120,58639802162356030840946826),(2121,9298023770806375309376),(2126,63227757674522),(2132,63227757641750),(2143,9150625516333640835238),(2160,106114214764697),(2165,8781523983528879317165),(2167,136902151151792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575824 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc52581c501b1 0x7e411a80ad0546 0x22e409d806306ba 0x38bc3c540418026) (w 0x10404685d112e2 0xbbc00b803301da 0x3422020c0371472 0xd74123811b057a)) (q (w 0x24f40bf81f9077a 0x310440988331072 0xdc51c82ef0082 0xde01986d50002) (w 0xb8400d8ffd055d 0x1c0008813013e 0x18a020c03701da 0x25a41de8e2f1f86))) (q (q (w 0xabc1af801b05de 0xcc36a8007000a 0x23600b817f0436 0x18c1e98c610579) (w 0x46c09d8cf10f16 0x5c36a89d7011a 0x5fc10d803301da 0x6a046c041006e)) (q (w 0x42fc4b4857500ee 0x9205ac0ed0daa 0x18c06cc2cb015a 0x1ed44138825016a) (w 0x5c002808d1036 0x10401b821b0066 0xf841be86e0806f 0x10655783f507ee)))) (q (q (q (w 0x8d405e81bb02cd 0x28e41ae88b90a4e 0x4447aa813b0a46 0xdc0038001072e) (w 0x2d673689c4811b 0x5c05a89990ee9 0x2d603180ed011a 0x146c1af808709cd)) (q (w 0x1410a8c531dbe 0x57e01980b50daa 0xccc0c4802f14d1 0x419c8278a390ab2) (w 0x1c0008ccf0716 0xf20c4c037002e 0xafc0c4800908b6 0x1b540028c53191a))) (q (q (w 0xe408d80370066 0x1dda004c15f016a 0x234004881312e2 0x14c2004c00101da) (w 0x2c94019c0f90a7e 0x13242b385070a1a 0x33c40b5817d097a 0x1ee40048019024a)) (q (w 0x20ec41680c5105e 0xde000809f002e 0xd7c0f4866b1b99 0x1ddc088813b1072) (w 0x441d882d006e 0xde10d8009002e 0x19543ec847115b5 0x393433580c50186))))) (q (q (q (q (w 0xfac1f840398992 0x30c0c587171736 0x3bdc726866f018a 0xe443c87dd111e) (w 0xd7c13b836105de 0x44409d842d151a 0x241d780170032 0x132401b821b0b32)) (q (w 0x193c3398654811b 0x51439987130af2 0x314061876d02a2 0x2d6264899908e2) (w 0x241d78019067a 0x5c0468f9d0b32 0xd8481083f2811b 0x5f41ae818b1e42))) (q (q (w 0x3004504811b01c6 0x219c3e1885b015a 0x86c00b8019011a 0x4742e0408d806e) (w 0x86c5eb8a230586 0x18c1c182bf145e 0x86c00486d5011a 0x3984646408d806e)) (q (w 0xc241b081e9006e 0x30e04680090436 0xd8406185a90d29 0x135400d82ed005a) (w 0xdc04681e90612 0x2400980050436 0x7e41238e8c805b 0x378400481e905da)))) (q (q (q (w 0x84401a8f0c806f 0x3a0a046c001046a 0x8fc47480db037e 0xd7c1b08de907ca) (w 0x1244813808d06ba 0x4c36a8001027e 0x91c6f082970012 0xb401b81a9176e)) (q (w 0x377413f408d800a 0xefc4748e83204e 0xd7c1b0830507ca 0x5c003800106ba) (w 0x91c6f082970012 0x2edc123808d1e5a 0xb401b81a9000a 0xd8445f84c4811b))) (q (q (w 0x844454835d05de 0x4046827108ce 0x378414b8009000a 0x1312046c037005a) (w 0x37841af82ef00d6 0xb2c01680370002 0xd7c1778001098a 0x1ae01680371bc2)) (q (w 0x1c0028e931609 0x91c7ef80090026 0x377c6eb80ad054a 0x1ac0fc8235006a) (w 0x117c01682970002 0x6a40048005011a 0xed201ac02d006e 0x26468a82bf145e)))))) (q (q (q (q (q (w 0x412d82bd056e 0xd403182150daa 0x3da01bc02d0012 0xd7c0c082ef1b4a) (w 0x1ae10a84a10236 0x236433830310c1 0x46c0588edd00f1 0x1b5404684a100d6)) (q (w 0x35c01a8063042a 0x5c016874d0a8a 0x135201bc009006e 0xdc62f87370352) (w 0xb401a8063042a 0x1b5c002c0050012 0x36ec25040098c5e 0x3b44e288e1103e))) (q (q (w 0xfcc4b283b8805b 0x28dc334815a806b 0x8243704037914a 0x1e6134840a80d7) (w 0x33d2058c41f03ad 0x30e3db824702fe 0x36e318840f0b81 0x173c13a862d0c69)) (q (w 0x103c0ed80c31002 0x9ba061c1d70822 0x2c42e78275073a 0x104420781db0186) (w 0x6dc3ac40b183ae 0x266438a8dfd0ef6 0x43dd84c908d6 0x76c20785cf00c6)))) (q (q (q (w 0x18a061c745107e 0x76c20785cf1dee 0x98c14580c30e82 0x75c05884cb048e) (w 0x103c2e78c148187 0xf941e2816b03b6 0x9c431685c10426 0x103c0ed85cf0186)) (q (w 0x2492061c0b103ae 0x16ea071c40f00f2 0x9a4316821d0bc2 0x18c40ed82e881ef) (w 0x7b407180f704e2 0x75c20d840f0186 0x38e05881f103b6 0x7ac10e85e10b79))) (q (q (w 0x161a07bc63104e2 0x3cac2e0825b046e 0x2c40ed840f17b6 0x44607180c303ae) (w 0x76c088862d01ed 0x30c0eb840f0836 0x1b4429c853481ef 0x31441e2846b02d6)) (q (w 0x125c0a180790e8a 0x103c20981db01ee 0x2c406181d7083a 0x11843a240e381c6) (w 0x76c123807901ef 0x30c05881d7081e 0x23aa03cc0e311da 0x7fc1a680b1826a))))) (q (q (q (q (w 0x18c0d680f68187 0x61c4be40e38186 0x3ac33485c50d46 0x38c42c849710aa) (w 0x132c3d9828905de 0x104c12380790e5e 0x2a12071c1d703b6 0x91c80740eb8476)) (q (w 0x3de03180790e5e 0x44600090310f75 0x75c03180f71002 0x3dd43a240f7848e) (w 0x91c07180f7035a 0x38e03c872f03ae 0x1e439782471ee9 0x1a4a09dc62f0e8a))) (q (q (w 0x21641db86d107a2 0xbbc20d813f9832 0xa2415384130512 0x31440f5813b083e) (w 0x76c123862f04e6 0x1edc0eb841d0826 0x4fc3dd413b81c6 0x107c144800105de)) (q (w 0x1edc209841b03b6 0x1ecc17c80c2827f 0x9d42fa813f0222 0x38c3db813b00c6) (w 0x1e439781d7048e 0xf4c18d88588187 0xeec40080010f76 0x9a43db817f19ea)))) (q (q (q (w 0x75c1238f75109a 0x1e439780f70186 0x112c4f885068187 0x113c21a85f70906) (w 0x6b43a288eb090e 0x91c0d5817f102e 0x3dc0eb871d0396 0x29c05580790e5e)) (q (w 0xef4177828880f3 0x2c440084cb0f6e 0x76c1238079035e 0x1e606181d70826) (w 0x1e603c80e312bd 0x64a058c44917ad 0x2ac00140c398ae 0x38e01d81b31136))) (q (q (w 0x5ac0bf8b091049 0x84c120845881ef 0xdd419683f28223 0xb2c012413b8cfa) (w 0x2ac21c84ac827f 0x56e0bf88128287 0xfda0afc9790ea9 0xcc407f418985a6)) (q (w 0x15041b340ff8672 0x1eaa0c9c69b0ff2 0x8e42a641b786ce 0x18a0e5c2bb057a) (w 0x27c7dc41d7856a 0x7ec0f741db86fe 0x6ba0fdc36b1bb2 0x25143d641fd82f2))))))) (q (q (q (q (q (q (w 0x10c43b783c48423 0x8764ad8b4c8437 0x8961c58c950d69 0x3c211ac25b00c5) (w 0x8de41f80ed044a 0x6bc600816b1d31 0x144c07b89d68473 0x361211dc0ed01ef)) (q (w 0x9060bf823f87a6 0x2714636823b0eee 0x38da11dc0ed002e 0x31b411d8d671f72) (w 0x453b8d668477 0x8ee63680ed0476 0x4343ce82871611 0x1f0c433882d0a2e))) (q (q (w 0x5c07b800110ca 0x3de002823b0a02 0x393407181330005 0x19ac062803b0007) (w 0x1db43c4877d0f16 0xc7400b833d01ee 0x2cea07bc23b075e 0x1872086cdbd1f72)) (q (w 0xf140e482ef0142 0x5ac4ad810d07fe 0x3c46de81b3035e 0x5c11d80f71ace) (w 0x411f877681ef 0x226c0bf8dbd021b 0x3b44e289710477 0x5b211fc01718da)))) (q (q (q (w 0xa0411686e900e6 0x2abc1fb83f30d46 0x145c28a8d3706fe 0x1df43e18867105a) (w 0x8b6280801710ca 0x6cc0b580f506a9 0x3d6289812513ae 0x31401d8aaf0005)) (q (w 0x1e243c587770cd6 0x411680f50eda 0xebc07b8017067a 0x4142984003847e) (w 0x31425281bf01ef 0x223c3ec900d06aa 0x12842388b66845b 0x1db43c581a100ee))) (q (q (w 0x13ec011822d0a26 0x6cc0d790a900b6 0xc6b380f11b7a 0xe00b80130a02) (w 0xf8c11c814b07e5 0x1f141e282870f3a 0x219c41680f30422 0x3b43be883f046e)) (q (w 0x400180170a12 0xf843614023800a 0x62c0ae86e10c32 0x85c016809506f6) (w 0x56c02d80ab00c6 0x44eb81b31802 0x89406e89c50a02 0xd6408d819d027a))))) (q (q (q (q (w 0x419c35a86690336 0x7b40f8831d0716 0x1400180170a12 0xb6011850d0a22) (w 0x3b741788d350e09 0x226c23887531042 0x6cc05080990daa 0x27140928c0100c6)) (q (w 0x1de0168023002e 0x49409ec2390181 0x1424016807701e6 0x432016c0230006) (w 0x84410d407782fe 0x1dc3ba80f3044a 0x1e2c2648afd0ed6 0x14011802d0ef6))) (q (q (w 0x8e00180170a12 0x141c3da89e10065 0x16c2648fd7018a 0x1640d980ab13ae) (w 0x2714078850120aa 0x14342888dbd002e 0x3c2016c02301e2 0x3b24031403393ae)) (q (w 0x20446888c03027a 0x3ce21780f1002e 0x18c1568ec910f9 0x266409e84a108e2) (w 0x3cc2648507085e 0x87407884c90a0e 0x1424016803302d6 0xe0118dbd0006)))) (q (q (q (w 0x5ac0318bb10f09 0x6bc60084710eea 0xc3c5877314ee 0x5c01180f11b7a) (w 0x8e0ad89de8007 0x14016c4170179 0x3c407680338002 0x3ce00b8003061a)) (q (w 0x2f48118b0901e9 0x3d600080050a8a 0x91c0ae8611090d 0x3ec1e3818b110e) (w 0x5ac0be80630156 0x6bc0fe8c010366 0x49411f80f51ace 0x143444788750fb2))) (q (q (w 0x5c07985130a22 0x20fc01940f38006 0x1d4a07ac0f101da 0x18c04c80a10e32) (w 0x157444d8c010366 0x9b422e80050daa 0x436001803d0a12 0x4342b981bf00c9)) (q (w 0x405e80130a12 0x3cc07a81250006 0x214410410d8006 0x157444d8017104e) (w 0x3f2c82a40858a12 0x2142b9889b0ff6 0x21600985090036 0x27840a88251094d)))))) (q (q (q (q (q (w 0x207c0be80ab086a 0x7f40d987b51036 0x3d4042889b035e 0x14342888125021a) (w 0xf12042c00301ea 0x5542a280bd2046 0x872086c001000a 0x8e40d7845d02d6)) (q (w 0xf407a8125027b 0x66e17782b282bb 0x1424079815d0109 0xc01940858006) (w 0xce042823f0ef6 0x7e47dc85b90eed 0x18c3a380750112 0x28643b580ab02d6))) (q (q (w 0x2b0451d8a0d1802 0xebc0198d671b7a 0x1df400186d5047e 0x8ec3ba4033810a) (w 0x21604280170f16 0x2140868dbd0279 0xc2848033007a 0xce02d80de8007)) (q (w 0xdcc042cb2f01f9 0x5c4ee88668113 0x20b41bf802d01bf 0x3b441f8001000a) (w 0x2b64016c0f110ca 0xc01681250006 0x3f62f4888081e7 0x3d92086c5f71011)))) (q (q (q (w 0xc4e2850511c2 0x14239837f002e 0x6c0008e5f017a 0x6c001810d0006) (w 0xc3400d80fd024a 0xc016801701e6 0x6c04480fc827b 0xb409e812901e6)) (q (w 0x105c041402d8006 0x14416837f01be 0x2194076883f0002 0x11c444740df81e2) (w 0x85c6474129910e 0x39c41fa8063057e 0x105c412413d87a6 0x203c447830d027a))) (q (q (w 0x23840488824827b 0x203c002813d06c2 0x20c41c8017111e 0xbbc44e88248123) (w 0x2444b58349198e 0x3f444780f31072 0xb406f8125002e 0x7e41c740918006)) (q (w 0xd8407f8dcf0092 0x1d9c2618f951c96 0x10bc8068a190a06 0x244000880f1436) (w 0x37c36a80fd024a 0x2460798003005a 0xdfc72f8c0103b5 0x41c18a86ee81fb))))) (q (q (q (q (w 0x7419784e30986 0x53c0a685050a06 0x226c0fe805b0cd2 0x63c0d781b30d4a) (w 0x214027401d8106 0x37c04880fd003a 0xb407980830006 0x238420b8dba803b)) (q (w 0x49400e40839b7a 0x76016800301be 0x2160278a25035d 0x37c04880f30112) (w 0x46de8003005a 0x75439d401d803a 0xef41f783cf00ba 0x1dd40bf83b9118a))) (q (q (w 0xd640fc82ef02aa 0xd841be8377018e 0x46c3c4876d0efe 0x1df4099812d1b7a) (w 0x2b6400d402d803a 0xe2044c5f70f06 0x1dc47e2835905de 0x1e2c3be87890006)) (q (w 0xb40414039803a 0xe405e801d0ef6 0x46c6de8133000a 0xc00b878b0112) (w 0x743bb85e30efa 0xc6de8088805b 0x7401680010efa 0x1e14238877c805b)))) (q (q (q (w 0x5c3c5801d005a 0x15ec0d14039803a 0xec0b085f71136 0x12f2041c46b16ae) (w 0x1403b87752032 0x2e6c03180831b7a 0x5440208733057e 0xec5ab8aaf0316)) (q (w 0x1b5405e846b02c2 0x1dec3b6877f0006 0x1ddc3c2877d0f12 0x7400b878b0072) (w 0x7040f9402d805a 0x1dd40b581730ed6 0xe400e889b035e 0x7601680011b7a))) (q (q (w 0x1e72016c98b01d9 0xd844f383c5050e 0x844016811b06b2 0x3b4078801d000a) (w 0x20b400b8867107e 0x3d4016c00315f6 0x22602780bc8073 0x18c15481bf0e31)) (q (w 0x26405680a1011e 0x1400186d50366 0x7401e821908ba 0xb401c8125017a) (w 0xdac0748348811f 0x56c02d80ab0b56 0x22409281af0366 0x158408784e48123)))))))) (q (q (q (q (q (q (q (w 0x2440ae83190ab2 0xb400e831d017a 0x56a063c08f0072 0x7840ee83650066) (w 0xc04881af0366 0x23c0448039024a 0xa2c7ee4033805a 0x15642b085191692)) (q (w 0x117405e803302ba 0xb400e803d018e 0xd2a016c039024a 0xf6a019c5b903f2) (w 0xc56c403986d6 0xb40008dbd01e2 0x127c1cd8a26811f 0x208439880828123))) (q (q (w 0x30040d782390342 0x1a7c28284371136 0x15d40cd83f88107 0x20c02440c78daa) (w 0x3c4001801b0122 0xf401680011b7a 0x33fa041c01d011e 0x24422e84350472)) (q (w 0x74047803d1436 0xc6de80f1021a 0xb601680010106 0x1b600082d700d9) (w 0x1dd40318211120d 0x4cc0028077016a 0x2b6408d8dbd026a 0x5c3c5877b003a)))) (q (q (q (w 0xc3be87710f06 0x15ec4e3401d805a 0xec5ab81510e66 0x1df43b6800302c2) (w 0x11ac2cc80170f16 0xb400e801b0f0a 0x105c03b87748107 0x1e0c2fb8dbd000a)) (q (w 0xc00e80bd0106 0x5c3c5877d0ef6 0x31c4e34077805a 0x286c3c2842f1812) (w 0x17dc3c1801d0036 0x1dc00087731b7a 0xb43be80170f16 0x1bec3d640038006))) (q (q (w 0xfdc1b08a8d06ae 0x20b410b8383057e 0xc07880ed107e 0x2f5c09c8324803b) (w 0x2641b0892b151a 0xc36a81b30b72 0x514380402d842e 0x87462c84e680ef)) (q (w 0x391c16f40838daa 0x2462008c62811f 0x5420880790c0d 0xf7a05ac6d50016) (w 0x20a063c0030726 0x6bc0d9816b0132 0x37e3348dcc8107 0x28ec04180990a39))))) (q (q (q (q (w 0x3ce00186d5026a 0x2fc6f5811b0059 0x1b5410b8c3d052e 0x7600e84c9000a) (w 0x943aa82ab0101 0x18c7ef82a303f2 0x2ca42da8796804b 0x46c6c7882b02b6)) (q (w 0x282460080ad02d6 0x7600e8063000a 0x31c05a89db0181 0x1924061826b01da) (w 0xb600b8003071a 0x1eb2040cd8f02b5 0x26ec0408d6d19de 0x28240568c010236))) (q (q (w 0x6a401680630daa 0x760028017003a 0xb666684c90fa5 0x2d623882411041) (w 0xb405a815b09d1 0x5c00e80d7086a 0xb2c71d8aba816b 0x85c03180ad0546)) (q (w 0x5c36a8c3d03f2 0x2fe00e811d000a 0x232063c11b0941 0x5c05f80d7016a) (w 0xb6480c40b5803a 0x21343b187a5011e 0x1b54264830315fa 0x23e00b808d000a)))) (q (q (q (w 0xc04780c70301 0x23421a802d20c2 0x5c00e80bf01ae 0x4fc1da402d816a) (w 0x2540168063015a 0x2fc06b8501011a 0x13a00ec017003a 0xb62fc80ad1476)) (q (w 0x2364088a77104d 0x20ec09a83d91475 0x23e07886d51022 0x3c205ac1591021) (w 0x3ec046402d805a 0x3b0c3c940bf9022 0x129429840c7809e 0x13240628507020a))) (q (q (w 0x3bc01581bb0f6a 0x283407d80a702b6 0x2fc06381351476 0x5c00980030bc6) (w 0x3c401680630a02 0x32ac04140bf803a 0x23c09a81290a46 0x5c0018811011a)) (q (w 0x74078802d00c6 0x3da041c0bf023a 0x141c3d284a50376 0x2b0434f8471018a) (w 0x140400980030992 0x1c451d80a7026a 0x1c600e80f1017e 0x222405a808301a9)))))) (q (q (q (q (q (w 0x3c400b80bf00e2 0x146cf401d803a 0x13c3c940718daa 0x335412d84688107) (w 0x24da047c01d0002 0x1a3427340b5941a 0x28ec82a809919ee 0x51c04680c7026a)) (q (w 0x5c00080f10daa 0x2fe00e8003038e 0x2fc063c02d00c5 0x30205fc01d0002) (w 0x40788147011e 0xc0e380bf1776 0x7400080c7003a 0xe240438356803b))) (q (q (w 0x23e00e8003042e 0xca05fc1cb17ad 0xf4c2d340338daa 0x33dc346845c8183) (w 0x106206ac01d0006 0x1f5a06bc01d03da 0x3d600e84b50192 0xc3207bc01d0831)) (q (w 0x1b5466a90eb0746 0x3f60c3801d0006 0x3fe00190e101a9 0x79c0708195120d) (w 0x335c647809b1756 0x24ec6318d4d05b2 0x26e00e86d5042e 0x34fc0f381951f1d)))) (q (q (q (w 0x38600188b9003a 0x3c76e890109cd 0x40ca007c6d5015e 0xafc08d81b31702) (w 0x1b5402485810206 0x27c00e801b0006 0xb92024c08f052e 0x6942ac84631702)) (q (w 0x19c0378cd7057e 0x1244a480990166 0x6ec00986d51842 0xc3400d8003017a) (w 0x85c002801d002e 0xa72024c297013e 0x23c024809b05ba 0x12600e801b00e2))) (q (q (w 0x56c019889b15e1 0x2240768135035e 0x1260248033803a 0x46c50481ab0101) (w 0x124033c0631802 0x1c617080ec80df 0x1bc040cc0d0111 0x74076804900c6)) (q (w 0xc841d980e88093 0x283453e80a70156 0x19a42d786c51476 0x2242cb86b106c2) (w 0x105410085250ba6 0x14e4006854b0a9e 0x6c02485230ae6 0x6ec00b80ed0026))))) (q (q (q (q (w 0x36001801d017a 0x3b440f90610ea5 0x352461082410093 0x1cc2037c017001a) (w 0x15d42be8037022e 0x10d42e28a1f1146 0x206c412881f104e 0x23e0768017003a)) (q (w 0x7c2be81510e65 0x226c01d80c5143e 0x344444788831f16 0x3b400b8095003a) (w 0x276c10585868137 0xd845318c8f01c2 0xc5c088e1057e 0x15541498704813f))) (q (q (w 0x231408d809903be 0x23c04d809f1136 0xc36a806f0176 0x7400b830d001a) (w 0x209a037c5e3067a 0x2e6a047c0170136 0x2b40c58f21155e 0x206c3da8813104a)) (q (w 0x15c0478e710137 0x4cc4dd819503b2 0x18c600811b025a 0xc3400680ed00de) (w 0x178c002801d002e 0x23e0a8825080df 0x31401b801f09ba 0x16bc44d803b18ca)))) (q (q (q (w 0x21e444188891f16 0x3444413888f0fba 0x5c3a680ed003a 0x65400781d8806f) (w 0x1d4c144800f810e 0x30443e980a10986 0x207c410843508d6 0x1d3400280ed003a)) (q (w 0x2be1208d48813f 0x3e002801d001d 0x7400181c30731 0x3c05740b3802e) (w 0x26a007c00d013e 0x46c09681331c5e 0x3c03180711802 0x15c17780ed006e))) (q (q (w 0x1400b830d03b2 0x1bc3a680b3032a 0x338a01bc01d001a 0x22407681350066) (w 0x122019c01d006e 0x49c0708359153e 0x117400680c3082a 0x3d5400e803d01a6)) (q (w 0xde0198003072e 0xe64007841b0bb9 0x19c01b874d0b5e 0x14e401e8017001a) (w 0x6ec00985230ae6 0xe5c472801d017a 0x3a22006c0330006 0x18c3a9808b05b2))))))) (q (q (q (q (q (q (w 0x2840ad8fbb053e 0x6cc0d78099015a 0xf4069845d002e 0x15cc20f84630a72) (w 0x6ec00980330a46 0x3b409a80bd0006 0x3600e800d0112 0x740778a0d02e9)) (q (w 0x3400080ed011a 0x51c06a400f802e 0x13c09a8c0100c6 0x71c00080ed001e) (w 0x105a006c00d0006 0x740028545082a 0x28640af8354800b 0x3cac15d804b057e))) (q (q (w 0x1174028803d041e 0x2640b58c5901ae 0x22409a81b3035e 0x4c36a800501e2) (w 0xc05e81bb001a 0x204078400f803a 0x3c0318033800a 0x3e00e80bd001a)) (q (w 0xbbc1a48a190ab5 0x3dc3a6804b07f6 0x6bc04c816b01f6 0xc0dd80130366) (w 0x140788089026a 0x3c00680bd01ea 0x3e00e8017061a 0xc007852301e5)))) (q (q (q (w 0x2f4002808901e2 0x2f2002c00d003a 0x18c006801d0066 0x3f427f4005800a) (w 0xc0e3814701fe 0x340028001018e 0x160be89f08007 0x2fa006d0610e91)) (q (w 0x46c04c82170162 0x316a007c1af0362 0x14f46da40138006 0x21544078355002f) (w 0x14f45c68a5a803b 0x3b2019ce910f26 0x14f43a94037826a 0x2bc44ee8826807b))) (q (q (w 0x18c40074049904a 0x3a025ca0900c6 0x39c4031863102fe 0x174169806a801f) (w 0x231444d83cf079a 0xbe41dc83bd0466 0x5fc43a87d9101e 0x15e169823080a3)) (q (w 0xb4453283771e99 0x29e41804067913e 0x5cc0338753037e 0x1ed440d881701de) (w 0x242033c0030d72 0x18c32886310aea 0x5e419e8c0101c6 0x2d3c483406b8096))))) (q (q (q (q (w 0x4fc03186310122 0x2abc035811b0356 0x12c03388270cd6 0x206c3da88251d46) (w 0x3b2035c00f102e 0x14f43ba8db51aea 0x14b40d7406f902e 0x45c104843b1646)) (q (w 0x1c942e6863b0c6e 0x1cc35181e30dc2 0x12433583dd1596 0x1d4c01d806f104e) (w 0xfcc44f82cf05a6 0x20943fd8af112f2 0x15a024c81b0f6a 0x1d2c3ae8979079e))) (q (q (w 0xca038ce910562 0x1ce29e8db5004e 0x20044be8be701b5 0x15c4bc4081882a) (w 0xf4c40887dd10f2 0x64c4084057879e 0x1cc02b8989004e 0x29c05580710102)) (q (w 0x18c50188c51136 0x1240bf80511412 0x2042013c59900d6 0xdc3fe40498a7a) (w 0x204c0ad889b0096 0x29e2013c02700a3 0x3c41240578006 0x1bdc4638040801f)))) (q (q (q (w 0x27ac557857b0e66 0x3a8c2358067104e 0x5fc40b881b1042 0x6c2cc804b0d3e) (w 0x1da007c027001e 0x23c41a4821f0262 0x11ac16782d302c2 0x20844bc8eed1e0a)) (q (w 0x206c41287fb15e2 0x223a020c69f0076 0x76407822b003a 0x202c15c884d002d) (w 0x204440080328097 0x13444e3813500b2 0x54439987270af6 0x28f45c9816109b2))) (q (q (w 0x74038804b08d6 0x231444d8a030156 0xec34f804102fe 0x9c2cc801b001e) (w 0x162c2c6863e801f 0x7601b889a8037 0x1c2a007c00f00a1 0x18a013c257028a)) (q (w 0xc36b40138026 0x29c05582308083 0x8cc0d982cf05a6 0x1cec0538f148097) (w 0xf441a08a5a80a3 0xc675405982e2 0x734693406780c6 0x206c3da80d880d7)))))) (q (q (q (q (q (w 0xc7c072822e80e3 0x16cc50288050f62 0x2264114817100b2 0x1ce01783f307ea) (w 0x1de30482510c79 0xbf417a817f045d 0x2063ec88750ca2 0x22612582830bd9)) (q (w 0x1d9c07681250139 0xa3c37081bf0f12 0x18fc25785c90ade 0x154436886090c82) (w 0xf341e783ef0f52 0x20943ec887507a2 0x301c635408b8006 0x13ba045c0030116))) (q (q (w 0xa340df86cf0522 0x1d9c3d4853d0aa2 0x2154045889f14b6 0x17c0a2408b904a) (w 0x6bc0d885f1003e 0x136c17e83b30762 0xf3c37481e30e7e 0x13842f9405f879a)) (q (w 0x1e2426d813b0c96 0x1d9c463853d0e7e 0xfd404082d50652 0x1f6443a82f700be) (w 0x2062bb888f10aa 0xfcc1fb82d300bd 0x22c44385770102 0x1f644408825111e)))) (q (q (q (w 0x34202fc00f10ea 0x3682040c7690a12 0x14f43a4408b9b6a 0x190c14281b88123) (w 0xddc1be83ef193a 0x1dc366409b8b8a 0x19a4337866d0dd2 0xfdc7bd82cf05a6)) (q (w 0x17143da881b0136 0x178c007881f00be 0x174416a803c80ef 0x27640b83f307ea) (w 0x1d4c30781991b19 0xdf41f7853d193a 0x205c2e8836d06ee 0x27e04e87b51036))) (q (q (w 0x1bc437f806f0409 0xb3c169866f0ea6 0x7bc1fb8f7b113e 0x12ec0678029013e) (w 0x27403b8821068a 0x17c40d87b5103e 0x26c3c1406f801e 0x1de1bf877f0eda)) (q (w 0x1e8c2c981bb04c1 0x26a04fc0031092 0x1b42050c78d0f3e 0x1544057c6cf06de) (w 0x178c03b809f0142 0xc45f8c6a80ef 0x1e6c44f80908143 0xf4403b80a08163))))) (q (q (q (q (w 0x146028815680ef 0x6fc36885470add 0x1d1c02880690aa2 0x171416a82cb059e) (w 0xdfc1bb877f0f06 0x242050c00306fa 0x9a048c79b05aa 0x9e402e801f05fa)) (q (w 0x3c542d981cf0532 0x3b2059c157140a 0x6ec2b685090ee2 0x2cc04f80910aa2) (w 0x1dc1f983f50142 0x1bc007805f0bc6 0x45c4fa40778006 0x1544304860d0da6))) (q (q (w 0x1a464e80ed03c6 0x1e143bf876d0f06 0x1bfc0cc820480d3 0x1bc450f80290e92) (w 0x1e7c2bb84bb0a7a 0x24cc3d2879b0f1a 0xdf41f7806906da 0x5fc48c409f86fe)) (q (w 0x2bd4050c8490a7a 0x1a404f828f095e 0xf441bf837d07de 0x3472034c3cf079a) (w 0x1bc42d1809f8052 0x22fc16984bb0aee 0x1e943c6879f0b8a 0x6fc18040bb9266)))) (q (q (q (w 0x1b4a05ec8490ec2 0x1424334856b0a8e 0x2f42e288d9133e 0x22c05d8551113e) (w 0xfdc1e783cd07a2 0x2362045c00300d2 0x6ec2b680a10a12 0x1a404580b10aa2)) (q (w 0x287a034c00307a2 0x22416586f1013e 0x1db43c185770976 0x21a2044c7850efe) (w 0xad411781f90976 0x91c04c82fd00c6 0x16cc0598953039e 0x2440b881571e2a))) (q (q (w 0xafc1f9837d06ee 0x151c368408b87ea 0x154414780a10b8a 0xdfc1be80890116) (w 0xfcc1fa8eed06ee 0x17c037807700d2 0x227c0404069801e 0x220c017809b073e)) (q (w 0x178c42c87dd10f2 0x10a40db406f8006 0xb54059878b0ed2 0x1bc1f983f506fe) (w 0x209c007805f0bc6 0x1be001806910b2 0x1bfc0bb8a090409 0xdb41be86f10dc2))))))))) (q (q (q (q (q (q (q (q (w 0xf3401487dd10f2 0x18f203bc827079e 0x5b2040c27d0c1a 0x267c46384df088e) (w 0xf3403b83f7073e 0x12ec3ee8879104e 0x220c4448577143e 0xdf41678d8c80ef)) (q (w 0xfd47768c0706ee 0xa4040807707e6 0x22242bb84bb143e 0x21e43ee8b3700de) (w 0x17c00780691106 0x95405581b28053 0x21d407689d7024a 0xfcc11488250fb2))) (q (q (w 0xee429c8f9080bf 0x42417a8b99009a 0x17c3c483850272 0x6fc0048a630e86) (w 0x2cc01581b7101e 0x215443a86b90bc6 0x2f543b38e6d00c6 0xf4c1f98229057e)) (q (w 0x264128b81059e 0x5b42e384450b45 0x2ccc226847f0ce2 0x221c3058577132e) (w 0x2e041f982290012 0x1f64440882507a6 0x45c076400990ea 0x185430b81e3009b)))) (q (q (q (w 0x1a8c3ed8aaf06fa 0x1ed440f88a50b8a 0x1a8202fc66b1036 0x1f3431b81e3009a) (w 0x3b2026c2830b1a 0x229444984dd034e 0xddc114804d0b8a 0x1b0c3fc848507e6)) (q (w 0x2e04004866b07a6 0xa4007800900be 0x39417a822e8013 0x3102014c1af0772) (w 0xaea026c009001e 0x26414d80630c5e 0x56c0fc82bf0362 0x20e464e804d127a))) (q (q (w 0x136004800f1066 0x14cc4f784430aa5 0x1ee436885390232 0x7c304883b105e) (w 0x1340ad81af0362 0x264a026c0091026 0x20e402682eb1882 0x3522026c00f0012)) (q (w 0x6ec0b281670226 0x204c415807b0f2e 0x52c3bb81af0236 0x14241b0815b035e) (w 0x19ac41988a5133e 0x3c0048839009a 0x1544057809c8013 0x3bc0078825103e))))) (q (q (q (q (w 0xf2026c17f1f76 0x36ec41388171406 0xd5201ec04d035e 0x4943c488550a7a) (w 0x17e07681af118a 0x29c16982cf0461 0x17c44740698466 0x1d8202fc03d009a)) (q (w 0x4a037c7830a7a 0x81449e40779412 0x1ee4cf843506fa 0x1bfc03d884900dd) (w 0x25450180a7033e 0x4cc092833d001e 0x19a40d881af025a 0x1d34504822104ca))) (q (q (w 0x2400780ed00ee 0xca037c04d00be 0x3b45068801009e 0x13401e806f0362) (w 0xf3433d8b928067 0x1bfc01a857d00f6 0x67c0fc87330e7e 0x29c49e8a1f02a2)) (q (w 0x220c3ee8a091a22 0x24076812d067a 0x46c01e88c5003e 0x17c0078033035e) (w 0x21e40344035809a 0xd440888c50fba 0xcc46281af003e 0x31aa019c03d009a)))) (q (q (q (w 0x1dc0bf800300e2 0x5f410180e8806b 0x2bc45068dcf14fa 0x24007881f0ff6) (w 0x3044055808e807b 0x206c227846b08de 0x1360bc817d0f6a 0x113c01d846f011d)) (q (w 0x4b409987b51036 0x207c410804d035e 0xcc007824101da 0x2abc01e404d806a) (w 0x2834027403d904a 0x3b401e807302fe 0x1ae401a804d0572 0x163436140338066))) (q (q (w 0x82c0a040358b1e 0xf61ac835d010e 0x136019815b00ed 0x134409283710eed) (w 0x136429c81510e4e 0x28c45c980a701ce 0x56c3dc882b1a92 0x226c462801f106a)) (q (w 0x13402fc0031026 0x24a004c0330012 0x10d406284a10266 0x128444040338ee2) (w 0x304457284a6809b 0x209a034c4350a6e 0x205c3a987750a7a 0x1ce738807080df)))))) (q (q (q (q (q (w 0x39aa03dc3690311 0x12c44f840818156 0xe541ef40878966 0x2a41e782308113) (w 0x13c409f8c0702f6 0x38b43ee408b80f6 0x23e0e781d30fa2 0xc07681352069)) (q (w 0x24427687fa8123 0x9a048c0030002 0x4ac0e7805d04f6 0x9e00f898919ea) (w 0x2a417d82f30215 0x3a2049c1b3069a 0x2a41a6834b063e 0xf5204dc05b03fe))) (q (q (w 0x30140308279028a 0x4ac09881ab12de 0x2760318a0900c3 0x26e0d7809b0365) (w 0x51c0368e631849 0x1fec6da85830122 0x1ed42f1809d0002 0x43fd8091103e)) (q (w 0x18c6f9875280db 0x1b60368c011432 0x401b8f3f00ed 0x207a036c06d1136) (w 0x5bc41240778942 0x142444d881f0eea 0x10a42ce80d11b7a 0x244000804f0382)))) (q (q (q (w 0xdc02740918006 0x19604880650002 0x1940778037035d 0x204429e8dbc8123) (w 0x1e4c04280010afe 0x1b400080911016 0x2c42032c06501de 0x1b400080650122)) (q (w 0x7600e881680cb 0x19600080651002 0x1b616d8e87092d 0x15aa048c0030ae1) (w 0xc2b6409d8006 0x2860018a50813f 0xdc2057c00303e9 0xc21440b18006))) (q (q (w 0x2ee00186008167 0x34205ec0030b39 0xc06540bf8006 0x1d4c25b8b028007) (w 0x12dc63240c3904e 0x129a063c7691a22 0x11ac4e3859b096e 0x209c41080c30ea6)) (q (w 0x32e13480628187 0x18a067c21500c5 0x1e3c03140d184ce 0x3565c4806281a7) (w 0x18a06bcc5f00c5 0xa5c7c640db9ad2 0x38e20c806281c3 0x18a074c2972039))))) (q (q (q (q (w 0x152403140f3a122 0x3de0d6806281eb 0x9207dd02d00c5 0x2240314025852e) (w 0xf601e80628113 0x22031cff500c5 0x4dc0ea40fd80ca 0x22c41a6812f039e)) (q (w 0x1742d840ff83fe 0x1ed440f8c051162 0x3fc3e68e7c80bb 0xc9c02e82f9079e) (w 0xb2c603807b117e 0x163c2c4865080bb 0x40e09a807681ff 0x204c0fd819900dd))) (q (q (w 0x41603287b51036 0x9341a680170ea9 0x5e415883303fe 0x178c19e805d01e1) (w 0x3f407f86b90d36 0x19408282f9002e 0x83200bc0130d72 0x126c1b085c3117e)) (q (w 0x2fd42ba82ff066e 0x5c0a4830f083e 0x3f419e80650026 0x1760df80bc802f) (w 0x195c3cb80f10086 0x204c17c882b067a 0x3f403280171076 0xb540e28752820b)))) (q (q (q (w 0xbc6ec83f50eea 0x3c2083c0651f96 0x6ba081c33d0206 0xac7c58fbb004e) (w 0x178c08182f901fe 0x1d4a013c105002e 0xdc600402b817a 0xcf41d54027804e)) (q (w 0x415450c802a806f 0x1944098107006e 0x9c19e841f002e 0x29dc078401781fa) (w 0x300200bc017067a 0xdac0804027806e 0x15c00b402b8f16 0xde17c84c4802f))) (q (q (w 0x3c409a80950095 0xdc17c80ff067a 0xde03280170206 0x20cc41d83031069) (w 0x2f603380368097 0x19440982f90abd 0x3a080c017017a 0x22c444400f80ca)) (q (w 0xbe407f808f1cda 0x6645f5806e8207 0x40405e87b51036 0x4160e7806a80df) (w 0xd8c1e7808b1cf9 0x1a6c03d88bf180e 0x1bc17c80ff0d72 0xdc00785990d72))))))) (q (q (q (q (q (q (w 0x3e05e8101020a 0x40c08080710179 0x5c05e8101001e 0xde1f08584801f) (w 0xb2c7a5406f8c16 0x22e291809080e3 0x5c19e892500d9 0x19c3a6406d801e)) (q (w 0x24600b80fd00da 0x148c07880390ee9 0x1b43a682530a12 0x16c58084868073) (w 0x182c0788a3b141a 0xf841ee833d00f6 0x1ed407e869b0b4e 0x5c410800f1036))) (q (q (w 0x1944098091104e 0x2a409581d480b7 0x7fc04d836306d2 0x207c45f8c07027e) (w 0x204c165881b0f6a 0xd8c01b406d80ca 0x3c1416588bf180e 0x3c1401c8824806f)) (q (w 0x5c40b800f067a 0xe602d80651026 0x182c0368599006d 0x3c02d8039104e) (w 0x204c00b88210f6a 0x179c254403780ca 0x1c5453280a3096e 0xdc66d87968073)))) (q (q (q (w 0x19400b883b106a 0x16c05f8d4880b7 0x3f4048882b0a46 0x194801405b80ca) (w 0x234078405b80b6 0x2cc03e8539053e 0x302036c5230376 0x1eac3d2879f0f1a)) (q (w 0xcf400e805900da 0x1a6c02d8037001e 0x7600b809101fa 0xd43c2876d0181) (w 0x7401583d3198e 0x16c04880fd0d36 0x9c00b800f006e 0x92416088b0801f))) (q (q (w 0x20e4849807e802f 0x9e17b8028803b 0xa644483d71701 0x9e4169831f00a1) (w 0x55c1fa83b907e6 0x1ba015c17107a2 0x334456c4035864e 0xde8548435009a)) (q (w 0x296c1e88577004d 0x20243c9802b02e2 0x1fec3d88805009e 0x9e00780650ffa) (w 0x14f42a1835306b9 0x46c6dd8753072e 0x3b440b807720c2 0x14e40588776809b))))) (q (q (q (q (w 0x20ac0ad802313ae 0x23943bd402380ca 0x106c0bf85dd13ae 0xf4429e876a80a3) (w 0x5fc0928d85005e 0x194028805d20aa 0x9c0448023005f 0x1d8a011c0fd01da)) (q (w 0x8c009906116f6 0x3f40768027009a 0x229c01789188047 0x3b40118833103e) (w 0x3f403280270112 0xac2bf80488047 0xf4472b87511cd2 0x20040278f3f0f26))) (q (q (w 0x1943fe87fb100a 0x19402f400f801e 0x3bc2588068804f 0x208402e846b089e) (w 0xae3da881b102e 0x7ac1ca811b0079 0x3c011802f20aa 0xbe110847c801f)) (q (w 0x210c42c80c11099 0xac04a800f00ba 0xbc07680270d36 0x8c07e80130e9a) (w 0x2f543ae80c0801f 0x30c014808f018e 0x3b4013802f001e 0x4c3a6869b00ca)))) (q (q (q (w 0x220a007c02301fa 0x1d3443e802f0182 0x21a4004869b0026 0x3c419881f0f9a) (w 0x362004c02300ca 0x414007c2cb0036 0x1cc0328f268047 0x9c0338009004f)) (q (w 0x9e0e2808a8013 0x3132014c3af0011 0x3a94447402b8956 0x258c5f8403d9102) (w 0x202c44388891a56 0x1360c380088093 0x22028c3c70011 0xc2c0044059860a))) (q (q (w 0x17e064800880b7 0x22032c2630011 0xefc00440698196 0x1be0c2800880db) (w 0x22039c1830011 0xf2400440778786 0x2261e2800880fb 0x22045c02904b1)) (q (w 0x8d4004408d82aa 0x2460688008811f 0x2204ac18d0011 0x7a4004409b83a2) (w 0x2a624080088147 0x22058c0d50011 0x256c00440b381ae 0x2fe1f28008817b)))))) (q (q (q (q (q (w 0x22060c0db0011 0x109400440c385da 0x3261f48008818f 0x22065c3ed0011) (w 0x3cc00440d181c6 0x35e236800881ab 0x2206dc1970011 0x12f400440e383ca)) (q (w 0x3be5b2800881db 0x22079c0290dc5 0x13dc00440318062 0x3fe2a2800881fb) (w 0x2207ac0f50011 0x3ec00440f781ee 0x40612e800881f7 0x22081c7ad0011))) (q (q (w 0xa403a41078812 0xe001800880eb 0x182004c0290345 0xd4432a40298052) (w 0x18609580e501ce 0x3964438fa3111d 0x10aa073c1491899 0xc4c0eb41099aca)) (q (w 0xafc1fb801c821b 0x7660581d7021a 0x4361ca824f01dd 0x193a087c35301dd) (w 0x44e1a888111aba 0x23c07d805b0621 0x2c40d480b30112 0x16c003802a80b7)))) (q (q (q (w 0x6a40598089011e 0x3a94408402b8162 0x334024405b9012 0x3fc44b980b28093) (w 0x33405880b2819b 0x2ce0b080088163 0x2ca058c1a90161 0x220c4448ccd0aee)) (q (w 0x50c00440b38076 0x23c08380fa8013 0x11ac2bb8008820f 0x23c07340098076) (w 0x39e2b288348077 0x6dc09a8591006d 0x2d426481730226 0x124058802b01e2))) (q (q (w 0x144058802b048e 0x1264bc883a8057 0x54a05ac5830691 0x2d4060c8110182) (w 0xbbc2cf83fd06c2 0xb1c026847907f6 0x91c01580fd0856 0x1a43a68091011e)) (q (w 0x3c451d8b10816b 0x29f41b680428227 0x3c40898e9106aa 0x36f453e80848087) (w 0xbbc021853d1f72 0x40400380f1067e 0xac034874d016a 0x39430580488227))))) (q (q (q (q (w 0x2834283852f0bde 0x24c44084049826a 0x3963fe804f0f26 0x1d2024c0491e95) (w 0x176a03ac1350102 0xd847dc82450176 0x10c53e842b008a 0x7e419f82ef00be)) (q (w 0x1a43a6808f00ea 0x40406080f1000e 0x44c05a82470056 0x1e048806908f2) (w 0xfd41fb836316a5 0x310468881a100f6 0x1d4024801b039a 0x40400c80f1141a))) (q (q (w 0x44c00382bf01ca 0x1a4123802b016a 0x28ec0b98082800f 0x3dda015c0f10362) (w 0x1c0284043809e 0x11602d880a800f 0x2b543b18ea50ec1 0x36f429e80428093)) (q (w 0x3c402381af141a 0x1c0b58013008f 0x33ec031842a800f 0x2864024404f811e) (w 0x13c0e485830366 0x1c123804d008a 0x422024c0510026 0x75a027c0fd011e)))) (q (q (q (w 0x6cc04c8e911c66 0x14202dc0431b6a 0x1260038049009e 0x334027c16b008d) (w 0x13c024405f8352 0x390c07840498026 0x37c62640638a12 0x3d405880f10112)) (q (w 0x128405c887c80d3 0x1ee123805080eb 0x3c4021813500e9 0x17e02f80b100d2) (w 0x125c19580a91891 0x1040698ff10076 0x12fc0b489b28077 0xfc07d4069874e))) (q (q (w 0x10f411e80b700b6 0x35f42ee82430376 0x1adc3808207001a 0x89c01083610342) (w 0xd341a481f9039a 0x1a404482ef012a 0x2b0404c809f013a 0xac02381ab010a)) (q (w 0x1047f8803b01e2 0x35f2006c00700be 0x22426082ef022a 0x1e92010c0690926) (w 0xd2201fc7ab155a 0x34417785d91e22 0x8401f80af0112 0x14e412f82650cd2)))))))) (q (q (q (q (q (w 0x6ac0428ac1001a 0x34c078802b008e 0x17c01d80411fe2 0xdac3c2400d800e) (w 0xbbc2958349155a 0x34441448047010a 0x397c03185050986 0xbc1328dbd0cd2)) (q (w 0x142428c852301e2 0x84027800c8043 0x17c0208ff101a6 0x4272003c0070092) (w 0x232006c9df0ac6 0x1c04480590622 0x2192010c08f0026 0x46c01b88611faa))) (q (q (w 0x3fc1f9836101aa 0xb2201bc0070e9a 0xf840f181a108c2 0x39c059803707ba) (w 0x3fc280869f0002 0x23a4009874d000e 0x2fc08182230032 0x23c04880210112)) (q (w 0x660288007048e 0x1d4430800910bd 0xe2c2d083590236 0x10ac05f80dd0006) (w 0x434009808f020e 0x640288003800e 0x110c3e185528013 0x40ec4ef85350a66)))) (q (q (q (w 0x142445240198a72 0x121c050888710fa 0x6ba010c6090c52 0x6400fc1b1003e) (w 0x5ac28080210da2 0x4c6268669048e 0x1c07f8009011e 0x221a00cc0130e9a)) (q (w 0xf8c0c94021807a 0x33c1af4037836e 0x2cc01b807301f6 0x39c0d7801f0236) (w 0x91c0b580010042 0x4c003800900da 0x101406540218032 0x1c00c80210192))) (q (q (w 0x2404880130e9a 0xc42010c0770033 0x4c00c807700b2 0x28a01bc0070062) (w 0x93c2c3403b96d2 0xc401b833b0076 0x1c004816b0e9a 0x2b3c0d740378026)) (q (w 0x33c00e83610077 0x3aac0eb401d8002 0xee0d880990076 0x2cc006857f10c1) (w 0x74081806f036e 0x16400c816b003e 0xdc01082ef0012 0x1c06180070026))))) (q (q (q (q (w 0xe001800d8032 0xec029401980ee 0x2fc018810f069e 0x40018019011a) (w 0x434004816b0026 0xe0338007001a 0x1482003c0ad0541 0x261238007037a)) (q (w 0xc0048ef7036d 0x7248024009809a 0xc032842b000e 0x220a003c009048e) (w 0x25bc004c87d08c2 0x1340038045015a 0x1e06b8003048e 0x220c4448b371ee5))) (q (q (w 0x25c001400d9022 0x6c2003c247000e 0x2b4009c1b30052 0x1e00380508033) (w 0x20cc3dc85e30031 0x7606c87fc8033 0x220a00fc6fd0115 0xd1a010c87d006a)) (q (w 0x1fa014c2f306c6 0x4c408582f30cde 0x172c075809300c2 0x20bc41a85a503fe) (w 0xd641988390ffa 0xb1467e858b0215 0x301400980610262 0xa60e780290366)))) (q (q (w 0x4a01bc0ad0005 0x3b5a009c0ad1e16 0xee02880bd048e 0x6201ec003000e) (w 0xc02882472062 0x7c3704019807a 0x201401d801c803f 0xc00380190f62)) (w 0x38c19a8f828033 0x3f8c3b1401d83e2 0x1dcea51162 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1581239),(1,1589294),(2,247614305056154502556540952582),(3,8486376072301742604403),(4,1135035764393689130),(6,623996741834759920032236331055),(7,4362461218),(9,58281028935727),(11,3948067138273282482221),(12,8671005649222627442803),(13,827440),(14,139103925870639),(15,262473513392650549699564290058),(16,41875428520560794096641049935927967778),(17,532527),(18,58033752521764364620152846),(19,136903157555345),(20,318542514434560523338942451160849043472398),(21,1490958),(22,1490991),(23,139104932872306),(24,16980041901),(25,4464630036426419527714),(26,614088990132363137254810976303),(27,1589263),(28,58828234547217),(29,4746561729892830113984884112703504),(32,238),(33,138554170064950),(34,76170960747876111647948842),(37,9298212981919141748800),(38,2072769),(40,1392794),(42,12214345775),(43,1925351),(46,136902218064017),(51,1892398),(53,35737282363427),(56,74962034757124696029274159),(60,94018043199622),(61,1261611),(62,11946770586),(67,30226355597677856404094982),(77,124258908299378),(95,100617327837352),(98,712723),(99,1040432681274671254),(108,54979943850018),(109,139104060088490),(112,99517681762351),(113,128654807236655),(116,8633846428353745231919),(118,12282183794),(119,136901547188390),(121,282280554021248159845097685010),(123,15772180526),(124,247614305093047990154204168202),(130,4362461219),(134,136901479964718),(136,8523287576497140080755),(143,119309226369078),(144,7084198311377467080751),(159,450395700019347470),(177,1139517369091334297),(204,450395700019347473),(251,107214464712872),(294,56628540203025),(297,9335174024612338483314),(385,68727195132007),(392,9335169522659562455155),(424,8634112154473641828406),(435,1116978477884399644),(456,76171477274730071583096892),(469,12214263831),(499,13355540527),(551,58830785011792),(670,139101241286801),(685,9150449851753615007760),(705,106113677058071),(934,15705358563),(1119,4362534959),(1127,544971292731129894),(1170,139104932937909),(1212,66524816007216),(1228,5838856217),(1284,385050),(1289,3154354193),(1290,237590),(1357,7181402194),(1384,8389484573),(1441,56630687957006),(1462,563016481593188444),(1536,385046),(1539,4362567727),(1587,7181303822),(1661,136902151151776),(1683,35737282363430),(1710,9150404784419448447030),(1758,12215058455),(1919,35737819275281),(1924,35737886433309),(1933,100609676410927),(1977,4243233079294842822703),(2031,105562780344367),(2034,131407344877615),(2056,8486322008206566809616),(2167,136902151151792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2575824 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xcc41ff85830699 0xec123807d05de 0x7fc00e800d049a 0x3403d8008801b) (w 0x7240704009803a 0x260048cfb21de 0x3649280550069 0x162c0e780d90095)) (q (w 0x29400f40359ee6 0xa400d827b006a 0x22fc08283691a4e 0x7fc02582cb180e) (w 0x2202006c31d001a 0x22fc1b68021124a 0x1f3441982cb180e 0x3572004c009001a))) (q (q (w 0xcd419886510d6a 0x114123807d05de 0xd4408f801d1022 0x1c00180190012) (w 0x5ac5048002800f 0x1ac3dc4007800e 0xeac0d94009839e 0x661f38002801b)) (q (w 0x1ff2006c0370019 0x20143d8813f009a 0xc056800d0006 0x7660080028037) (w 0x7e0d280e900a1 0x10a010c1990ea1 0x6c006800700ae 0xe5410980ee800f)))) (q (q (q (w 0xa61658f1a8037 0x9a01ac3771e11 0x26645a18777095e 0x2b4417882d004a) (w 0xa400080091066 0x9e02b8003000e 0x20bc41c80331059 0x9c004800f1066)) (q (w 0x15c00180070002 0xc405f80e28013 0x1745688796801f 0x3c41d8121106a) (w 0x441a80030036 0x1c01480070012 0x3f94020401b8006 0x24001801b004f))) (q (q (w 0x6408880c68037 0x46c41a8031001e 0xc00380011802 0x6fc00f400f8012) (w 0x2db429c819106ce 0x5ac007883b0722 0x20d441c8a09004a 0x405687b9105e)) (q (w 0x1c00d80090006 0x9c00180070052 0xa003c0090006 0xe42ad400980aa) (w 0x3e7ef807107ee 0x1c0d8816b01d9 0x7200cc003015a 0x48c00e401b9b7a))))) (q (q (q (q (w 0x6400487770ffa 0x24000801a8013 0x1ff400988328013 0x1ec440280208027) (w 0x178c00980028037 0x8c001401380ae 0x28543a440138026 0x4e00c8012803b)) (q (w 0x94a00fc007005d 0x8600480070a46 0x8e00481bb02c5 0x963aa8a130f2d) (w 0x8c004853d0006 0x4c0078002804f 0x9c01080090a7a 0x233c16280f2801f))) (q (q (w 0x25e401a80170256 0x1d2c3ae87630e92 0x1d9c3b0801d2022 0x3bfc0018025000e) (w 0x9400d8003004a 0xc007874d003e 0x8c004853d0026 0x4c0068042800f)) (q (w 0xa003c019000e 0xe0038001005a 0x2c0014007882a 0x2e20980028013) (w 0xa006c0110005 0x1ef4001400f802a 0x4e42180028023 0x34004800f00f1)))) (q (q (q (w 0x3619e802a8013 0x20ac0088013027d 0x2b400688010002 0x137428140018006) (w 0x10dc07c80051536 0x12b40be84b30962 0x4d423581b518ce 0x160098011018a)) (q (w 0x20fa006c00100cd 0xa002c003000a 0x21c283400f907e 0x3c09a8435089e) (w 0x213400280a70156 0xc008801301ee 0x7dc0868310800b 0x17ac018860901b6))) (q (w 0x26c181857710b2 0x213423580051002 0x34424800101ee 0x2c00380090006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h45 h55 h56 h59 h61 h64 h79 h94 h95 h107 h109 h112 h120 h123 h125 h128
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2575824 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4037,(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2748 u125 125)⟩,⟨⟨(R Z268 u2 2),Z4156,(R Z268 u2 2),(R Z268 u2 2)⟩,(R u18 Z1087 18),(R u34 Z1916 34),Z2994⟩,⟨(R u65 Z452 65),Z1259,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3505⟩,⟨(R u45 Z637 45),Z1414,Z2537,Z3933⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4060,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R u98 Z1735 98),Z2789⟩,⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u39 Z1962 39),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z517 15),(R u18 Z1293 18),(R u112 Z2267 112),Z3639⟩,⟨Z719,Z1438,Z2610,Z3954⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u82 Z1011 82),(R (R Z1798 u103 103) u107 107),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184)⟩,⟨(R (R Z374 u16 16) u136 136),Z1184,(R (R Z2060 u103 103) u120 120),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R (R Z563 u79 79) u107 107),Z1344,(R u45 Z2339 45),Z3854⟩,⟨(R u112 Z819 112),(R (R Z1494 u94 94) u95 95),(R Z2646 u123 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4119 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z414 1),Z1222,(R u34 Z2134 34),Z3323⟩,⟨Z612,Z1394,(R u112 Z2468 112),Z3912⟩,⟨(R u18 Z898 18),Z1515,(R Z2699 u120 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,(R u34 (R u1 Z1666 1) 34),Z2753⟩,⟨⟨Z281,Z4161,Z281,Z281⟩,(R u82 Z1103 82),(R Z1929 u166 166),Z3001⟩,⟨Z486,Z1265,Z2223,Z3521⟩,⟨(R (R Z667 u79 79) u109 109),Z1423,(R u34 (R u18 Z2551 18) 34),Z3938⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4065,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),(R u98 Z1740 98),(R Z2802 u120 120)⟩,⟨(R u15 Z317 15),Z1159,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3111⟩,⟨Z522,(R u18 Z1303 18),(R u45 Z2281 45),Z3742⟩,⟨(R Z723 u94 94),Z1442,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3959⟩⟩,⟨⟨⟨Z176,Z4092,Z176,Z176⟩,Z1027,(R u34 Z1802 34),Z2921⟩,⟨Z389,Z1190,(R u45 Z2076 45),Z3220⟩,⟨Z574,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u112 Z2367 112),Z3896⟩,⟨(R u112 Z823 112),(R (R Z1498 u94 94) u125 125),(R u56 Z2654 56),Z4003⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4141,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1064,(R u45 (R u39 Z1854 39) 45),Z2965⟩,⟨(R u1 Z423 1),(R Z1232 u120 120),(R u98 Z2151 98),Z3328⟩,⟨Z617,Z1399,(R u112 Z2479 112),Z3917⟩,⟨(R u82 Z903 82),Z1521,Z2719,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4049,(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,(R u98 (R u65 Z1692 65) 98),Z2761⟩,⟨Z293,(R u82 Z1115 82),(R u98 Z1938 98),Z3010⟩,⟨Z497,Z1274,Z2232,Z3559⟩,⟨Z681,Z1427,(R u98 (R u82 Z2577 82) 98),Z3943⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R u39 Z1751 39),(R u127 Z2850 127)⟩,⟨Z332,Z1168,(R u56 (R u39 Z2014 39) 56),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z529 15),(R u82 Z1316 82),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3773⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1452,Z2630,Z3983⟩⟩,⟨⟨⟨Z187,Z4098,Z187,Z187⟩,Z1039,(R u98 Z1826 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z400,Z1199,Z2088,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z593,Z1370,(R u112 Z2371 112),Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),Z1503,Z2671,Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1072,(R u45 Z1872 45),Z2971⟩,⟨(R u65 Z437 65),Z1236,(R u98 Z2158 98),Z3488⟩,⟨(R u15 Z621 15),Z1403,(R (R u112 Z2486 112) u128 128),Z3922⟩,⟨(R u82 Z910 82),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4028⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4054 u107 107),Z88,Z88⟩,Z962,(R u34 (R Z1729 u2 2) 34),Z2773⟩,⟨Z300,Z1132,(R u98 Z1948 98),Z3017⟩,⟨(R Z510 u66 66),Z1285,(R u112 Z2261 112),Z3602⟩,⟨Z704,Z1432,Z2594,Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u39 Z1765 39),(R u56 Z2875 56)⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1179 u95 95),(R u56 Z2027 56),Z3177⟩,⟨Z541,(R u82 Z1329 82),Z2329,Z3823⟩,⟨Z815,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2642 u123 123),Z3987⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4102,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1048,(R u98 Z1836 98),Z2947⟩,⟨Z404,Z1211,(R u34 Z2122 34),Z3317⟩,⟨Z605,(R (R Z1390 u95 95) u123 123),(R u112 Z2462 112),Z3905⟩,⟨(R u82 (R u65 Z864 65) 82),Z1510,Z2693,Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4151,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),(R (R Z1904 u103 103) u109 109),Z2989⟩,⟨(R u65 Z446 65),Z1248,Z2166,Z3495⟩,⟨(R u45 (R u15 Z631 15) 45),Z1410,Z2511,Z3926⟩,⟨Z917,Z1649,Z2733,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4039 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z937,(R (R Z1657 u95 95) u128 128),(R Z2750 u125 125)⟩,⟨⟨(R Z270 u2 2),Z4157,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1089 18),(R u34 Z1917 34),Z2995⟩,⟨Z455,Z1260,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3506⟩,⟨Z650,Z1415,Z2538,Z3934⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u98 Z1736 98),Z2799⟩,⟨(R u39 Z310 39),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u39 Z1965 39),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z518 15),(R u18 Z1296 18),(R u112 Z2268 112),Z3641⟩,⟨(R Z720 u94 94),Z1439,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3955⟩⟩,⟨⟨⟨Z172,Z4089,Z172,Z172⟩,(R u82 Z1012 82),Z1799,(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184)⟩,⟨(R (R Z378 u16 16) u136 136),Z1185,Z2064,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R (R Z564 u79 79) u107 107),Z1349,Z2348,Z3866⟩,⟨Z820,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2647,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4121 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1225,(R u34 Z2137 34),Z3324⟩,⟨Z613,Z1395,(R u112 Z2470 112),Z3913⟩,⟨(R u18 (R Z900 u2 2) 18),Z1516,Z2700,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,Z948,(R u34 (R u1 Z1668 1) 34),(R u56 Z2755 56)⟩,⟨⟨Z287,Z4165,Z287,Z287⟩,(R u82 Z1108 82),(R u98 Z1932 98),Z3003⟩,⟨Z488,Z1267,Z2226,Z3524⟩,⟨(R (R Z668 u79 79) u109 109),Z1424,(R u34 (R u18 Z2557 18) 34),Z3939⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4066,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z982 18),(R u98 Z1742 98),(R Z2805 u120 120)⟩,⟨(R u39 (R u15 Z318 15) 39),Z1161,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3112⟩,⟨(R u15 Z524 15),(R u18 Z1305 18),(R u45 Z2283 45),Z3756⟩,⟨(R u15 Z735 15),Z1444,Z2623,Z3960⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,Z1032,(R u34 Z1810 34),Z2922⟩,⟨Z392,(R u56 Z1191 56),(R u45 Z2077 45),(R (R Z3224 u125 125) u128 128)⟩,⟨Z575,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u112 Z2368 112),Z3898⟩,⟨Z830,(R (R Z1499 u95 95) u125 125),Z2656,Z4004⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1065,(R u45 (R u39 Z1866 39) 45),Z2966⟩,⟨(R u1 Z424 1),(R Z1233 u120 120),(R u98 Z2152 98),Z3375⟩,⟨Z618,Z1400,(R (R u112 Z2482 112) u128 128),Z3918⟩,⟨(R u82 Z906 82),Z1525,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u98 (R u65 Z1694 65) 98),Z2762⟩,⟨(R Z294 u66 66),(R u82 Z1121 82),(R u98 Z1942 98),Z3013⟩,⟨Z498,Z1277,Z2233,Z3560⟩,⟨(R (R Z694 u16 16) u142 142),Z1428,(R u98 (R u82 Z2583 82) 98),Z3944⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u39 Z1752 39),(R (R Z2855 u103 103) u120 120)⟩,⟨(R (R Z348 u79 79) u103 103),Z1171,(R u56 (R u39 Z2017 39) 56),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u15 Z530 15),(R u82 Z1322 82),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3774⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1453,Z2633,Z3984⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4099,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1043,(R u98 Z1827 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z401,(R u56 Z1200 56),(R (R Z2112 u107 107) u109 109),(R (R Z3229 u94 94) u128 128)⟩,⟨Z594,Z1381,Z2374,Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),Z1504,Z2681,Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4148,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1074,Z1888,Z2972⟩,⟨(R u65 Z440 65),Z1239,(R u98 Z2160 98),Z3489⟩,⟨(R u45 (R u15 Z622 15) 45),Z1404,(R (R u112 Z2487 112) u128 128),Z3923⟩,⟨(R u82 Z912 82),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2727,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4057,(R u1 Z89 1),(R u1 Z89 1)⟩,Z963,(R u98 Z1730 98),Z2778⟩,⟨(R u15 Z302 15),Z1135,(R u98 Z1950 98),Z3071⟩,⟨Z512,Z1286,(R u112 Z2262 112),Z3604⟩,⟨Z706,Z1433,Z2597,Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),Z1770,(R u56 Z2878 56)⟩,⟨Z353,(R Z1180 u95 95),(R u56 Z2030 56),Z3194⟩,⟨Z546,(R u82 Z1334 82),(R u45 Z2335 45),Z3842⟩,⟨(R u112 Z816 112),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2643,Z3988⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4116 u107 107),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u98 Z1837 98),Z2948⟩,⟨Z405,Z1213,(R u34 Z2125 34),Z3318⟩,⟨Z606,(R Z1391 u123 123),(R u112 Z2463 112),(R Z3907 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1512,(R Z2694 u120 120),Z4014⟩⟩,⟨⟨⟨Z244,Z4152,Z244,Z244⟩,(R u18 Z1081 18),Z1905,Z2990⟩,⟨(R u65 Z447 65),Z1251,Z2172,Z3496⟩,⟨(R u15 Z632 15),Z1411,Z2512,Z3927⟩,⟨Z922,(R (R Z1653 u94 94) u95 95),Z2736,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,Z938,Z1659,(R Z2751 u125 125)⟩,⟨⟨Z275,Z4159,Z275,Z275⟩,(R u18 Z1094 18),(R u34 Z1922 34),Z2997⟩,⟨(R Z483 u2 2),Z1262,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3517⟩,⟨Z652,Z1418,Z2539,Z3935⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4063,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u98 Z1737 98),(R Z2800 u120 120)⟩,⟨(R u15 Z314 15),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u39 Z1971 39),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z519 15),(R u18 Z1297 18),Z2269,Z3651⟩,⟨(R Z721 u94 94),Z1440,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3956⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,Z1021,(R u34 Z1800 34),Z2912⟩,⟨Z383,Z1187,(R u45 Z2065 45),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z565,Z1355,Z2349,Z3868⟩,⟨(R u112 Z821 112),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u56 Z2652 56),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4122 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1059,Z1850,(R Z2962 u123 123)⟩,⟨(R u1 Z420 1),(R Z1230 u120 120),(R u98 Z2145 98),Z3325⟩,⟨Z614,Z1397,(R u112 Z2474 112),Z3915⟩,⟨(R u82 Z901 82),Z1519,Z2707,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,(R u34 (R u1 Z1669 1) 34),(R u56 Z2756 56)⟩,⟨⟨Z288,Z4166,Z288,Z288⟩,(R u82 Z1109 82),(R u98 Z1936 98),Z3004⟩,⟨Z489,Z1268,Z2227,Z3525⟩,⟨(R (R Z670 u79 79) u109 109),Z1425,(R u34 (R u18 Z2560 18) 34),Z3941⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4068 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R u98 (R Z1745 u66 66) 98),(R u127 Z2843 127)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1162,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3113⟩,⟨(R u15 Z525 15),(R u18 Z1306 18),(R u45 Z2285 45),Z3765⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1446,Z2624,Z3981⟩⟩,⟨⟨⟨Z185,Z4094,Z185,Z185⟩,Z1037,(R u34 Z1811 34),Z2932⟩,⟨Z395,(R u56 Z1192 56),Z2080,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R (R Z588 u16 16) u140 140),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u112 Z2369 112),Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),Z1501,(R u56 Z2664 56),Z4005⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4143,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,(R u45 (R u39 Z1867 39) 45),Z2968⟩,⟨(R u1 Z426 1),(R Z1234 u120 120),(R u98 Z2154 98),Z3415⟩,⟨(R u15 Z619 15),Z1401,(R (R u112 Z2484 112) u128 128),Z3920⟩,⟨(R u82 Z907 82),Z1606,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,Z960,(R u98 (R u65 Z1695 65) 98),(R u56 Z2767 56)⟩,⟨(R Z296 u66 66),(R Z1126 u94 94),(R u98 Z1943 98),Z3015⟩,⟨Z501,Z1280,Z2239,Z3582⟩,⟨(R (R Z695 u16 16) u142 142),Z1429,(R u98 (R u82 Z2586 82) 98),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),(R u39 Z1763 39),(R u56 Z2871 56)⟩,⟨(R (R Z350 u79 79) u103 103),(R Z1176 u95 95),(R u39 Z2018 39),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z531 15),(R u82 Z1323 82),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3800⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1455,Z2636,Z3985⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4100,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1044,(R u98 Z1828 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z402,(R u56 Z1202 56),(R (R Z2116 u107 107) u109 109),(R u127 Z3260 127)⟩,⟨Z595,(R Z1388 u95 95),Z2375,Z3903⟩,⟨(R u82 (R u65 Z859 65) 82),Z1507,Z2682,Z4011⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4149,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1075,(R (R Z1899 u103 103) u109 109),Z2977⟩,⟨(R u65 Z441 65),Z1242,(R u98 Z2161 98),Z3491⟩,⟨(R u45 Z628 45),Z1406,Z2488,Z3924⟩,⟨(R u82 Z914 82),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2730,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,Z964,(R u98 Z1731 98),Z2787⟩,⟨(R u15 Z305 15),(R (R Z1150 u31 31) u151 151),Z1955,Z3086⟩,⟨(R u15 Z513 15),Z1288,Z2265,Z3613⟩,⟨Z715,Z1436,Z2598,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4081 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R (R Z1793 u103 103) u107 107),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184)⟩,⟨Z356,(R Z1181 u95 95),(R u112 Z2052 112),Z3195⟩,⟨(R (R Z560 u79 79) u107 107),Z1341,(R u45 Z2336 45),Z3848⟩,⟨Z817,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2644 u123 123),Z3990⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4117 u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,(R u98 Z1838 98),Z2958⟩,⟨Z406,Z1214,(R u34 Z2128 34),Z3319⟩,⟨Z607,(R (R Z1392 u95 95) u123 123),(R u112 Z2465 112),Z3910⟩,⟨(R u18 Z887 18),Z1513,(R Z2696 u120 120),Z4015⟩⟩,⟨⟨⟨Z249,Z4153,Z249,Z249⟩,(R u18 Z1082 18),(R u34 Z1906 34),Z2991⟩,⟨(R u65 Z449 65),Z1254,Z2174,Z3498⟩,⟨(R u45 (R u15 Z633 15) 45),Z1412,Z2513,(R Z3929 u107 107)⟩,⟨Z924,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2739,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,(R u34 (R u1 Z1663 1) 34),(R Z2752 u125 125)⟩,⟨⟨Z276,Z4160,Z276,Z276⟩,(R u18 Z1095 18),(R u34 Z1924 34),Z2998⟩,⟨(R Z484 u2 2),Z1264,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3519⟩,⟨(R (R Z666 u79 79) u109 109),Z1421,Z2541,Z3937⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R u98 Z1739 98),(R Z2801 u120 120)⟩,⟨(R u39 (R u15 Z315 15) 39),Z1156,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z521,(R u18 Z1299 18),(R Z2273 u107 107),Z3706⟩,⟨(R Z722 u94 94),Z1441,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3958⟩⟩,⟨⟨⟨Z174,Z4091,Z174,Z174⟩,Z1023,(R u34 Z1801 34),Z2920⟩,⟨Z386,(R u56 Z1189 56),(R u45 Z2070 45),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z573,(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2355 u48 48),Z3895⟩,⟨(R u112 Z822 112),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u56 Z2653 56),Z4002⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4123 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1063,Z1852,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z421 1),(R Z1231 u120 120),(R u98 Z2148 98),Z3327⟩,⟨Z616,Z1398,(R u112 Z2476 112),Z3916⟩,⟨(R u82 Z902 82),Z1520,Z2710,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u98 (R u65 Z1689 65) 98),(R u56 Z2757 56)⟩,⟨⟨Z289,Z4167,Z289,Z289⟩,(R u82 Z1114 82),(R u98 Z1937 98),Z3007⟩,⟨Z491,Z1273,Z2231,Z3553⟩,⟨Z671,Z1426,(R u34 (R u18 Z2561 18) 34),Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4071,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z1746,(R u127 Z2847 127)⟩,⟨Z329,Z1167,Z2011,Z3117⟩,⟨Z528,(R u18 Z1308 18),(R u45 Z2294 45),Z3771⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1447,Z2627,Z3982⟩⟩,⟨⟨⟨Z186,Z4097,Z186,Z186⟩,Z1038,(R u34 Z1813 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z398,(R u56 Z1197 56),(R u45 Z2083 45),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R (R Z590 u16 16) u140 140),Z1369,(R u112 Z2370 112),Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),Z1502,(R u56 Z2665 56),Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4144,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1070,(R u39 Z1868 39),Z2969⟩,⟨(R u65 Z434 65),Z1235,(R u98 Z2157 98),Z3417⟩,⟨(R u15 Z620 15),Z1402,(R (R u112 Z2485 112) u128 128),Z3921⟩,⟨(R u82 Z909 82),Z1617,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4052,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z961,(R u34 Z1719 34),(R u56 Z2768 56)⟩,⟨(R Z298 u66 66),Z1129,(R u98 Z1944 98),Z3016⟩,⟨(R Z509 u66 66),Z1282,Z2243,Z3598⟩,⟨Z701,Z1430,(R u98 (R u82 Z2587 82) 98),Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u39 Z1764 39),(R u56 Z2872 56)⟩,⟨(R (R Z351 u79 79) u103 103),(R Z1177 u95 95),(R u56 (R u39 Z2021 39) 56),(R (R Z3122 u123 123) u128 128)⟩,⟨Z532,(R u82 Z1328 82),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3813⟩,⟨Z814,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2641 u123 123),Z3986⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,Z1046,(R u98 Z1829 98),Z2946⟩,⟨Z403,Z1210,Z2117,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z604,(R (R Z1389 u95 95) u123 123),(R Z2380 u109 109),Z3904⟩,⟨(R u82 (R u65 Z862 65) 82),Z1509,Z2683,Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4150,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,(R (R Z1900 u103 103) u109 109),Z2978⟩,⟨(R u65 Z443 65),Z1247,(R u98 Z2163 98),Z3493⟩,⟨(R u15 Z630 15),Z1407,Z2499,Z3925⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2732,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4059,(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,(R u98 Z1732 98),Z2788⟩,⟨(R u15 Z308 15),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u39 Z1959 39),Z3091⟩,⟨Z516,(R u18 Z1290 18),(R u112 Z2266 112),Z3632⟩,⟨(R Z718 u94 94),Z1437,Z2604,Z3953⟩⟩,⟨⟨⟨Z139,(R Z4082 u107 107),Z139,Z139⟩,(R u82 Z1010 82),(R (R Z1794 u103 103) u107 107),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184)⟩,⟨Z363,Z1182,(R u112 Z2055 112),Z3197⟩,⟨(R (R Z561 u79 79) u107 107),Z1343,(R u45 Z2337 45),Z3849⟩,⟨(R u112 Z818 112),Z1490,(R Z2645 u123 123),Z3991⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4118 u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z411 1),Z1216,(R u34 Z2131 34),Z3321⟩,⟨Z611,(R (R Z1393 u95 95) u123 123),(R u112 Z2466 112),Z3911⟩,⟨(R u18 Z894 18),Z1514,Z2697,Z4016⟩⟩,⟨⟨⟨Z261,Z4155,Z261,Z261⟩,(R u18 Z1083 18),(R u34 Z1910 34),Z2992⟩,⟨(R u65 Z450 65),Z1256,Z2185,Z3500⟩,⟨(R u45 (R u15 Z634 15) 45),Z1413,Z2525,Z3932⟩,⟨Z935,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2747 u125 125),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
