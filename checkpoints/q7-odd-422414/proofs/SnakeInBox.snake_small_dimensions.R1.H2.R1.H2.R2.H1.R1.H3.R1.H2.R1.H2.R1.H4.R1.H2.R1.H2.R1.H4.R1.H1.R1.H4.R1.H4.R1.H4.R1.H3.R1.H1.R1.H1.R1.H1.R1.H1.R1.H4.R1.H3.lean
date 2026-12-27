import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1872345 : Store4 := (node (node (node (node (node (lf 548871) (lf 1630279) (lf 1693419988130136120) (lf 126458199326806)) (node (lf 14161240211) (lf 14027448525) (lf 3424599) (lf 14161240211)) (node (lf 100617059360903) (lf 120410617757850) (lf 15704342544) (lf 100617059360903)) (node (lf 6863008549520194945170) (lf 1941613) (lf 15704899690) (lf 6863008549520194945170))) (node (node (lf 2617368583) (lf 14027399367) (lf 139104127525053) (lf 15704342629)) (node (lf 118209782145159) (lf 8929206034056162730178) (lf 3506535) (lf 118209782145159)) (node (lf 12416524425) (lf 1777873) (lf 16107044888) (lf 12416524425)) (node (lf 101167352135830) (lf 1925327) (lf 16241836146) (lf 101167352135830))) (node (node (lf 1812062219) (lf 129207314800843) (lf 3522841) (lf 133057014022256)) (node (lf 51129237069837) (lf 1540279456911376406) (lf 3539313) (lf 51129237069837)) (node (lf 7315234859) (lf 1612345848116297798) (lf 16107044892) (lf 7315234859)) (node (lf 846779546229620890) (lf 1085497268139327664) (lf 13825065027) (lf 846779546229620890))) (node (node (lf 43431850270731) (lf 15906513101) (lf 3506497) (lf 43431850270731)) (node (lf 1859747) (lf 136903762043081) (lf 3416479) (lf 1859747)) (node (lf 1450033) (lf 136904835915945) (lf 15704342563) (lf 1450033)) (node (lf 680003) (lf 68727329415221) (lf 16643981379) (lf 680003)))) (node (node (node (lf 1138823) (lf 127008023060679) (lf 136905574121688) (lf 136353804124246)) (node (lf 29139004497941) (lf 16174948553) (lf 3359067) (lf 29139004497941)) (node (lf 8486322021408760414342) (lf 68725718605901) (lf 1335320) (lf 8486322021408760414342)) (node (lf 12416622771) (lf 139104396091627) (lf 16912859260) (lf 12416622771))) (node (node (lf 11208351879) (lf 15638077641) (lf 139104060407996) (lf 16242221170)) (node (lf 10330573028832560988180) (lf 6241853525) (lf 3391851) (lf 10330573028832560988180)) (node (lf 1342096881098178570) (lf 133606435250403) (lf 1425436) (lf 1342096881098178570)) (node (lf 3825639449) (lf 1695919) (lf 1597626) (lf 3825639449))) (node (node (lf 10403045515) (lf 8634004080183119200394) (lf 3211559) (lf 138554706460786)) (node (lf 1269903) (lf 119311441649815) (lf 3473779) (lf 1269903)) (node (lf 12685025453) (lf 15638257863) (lf 1491107) (lf 12685025453)) (node (lf 102816283967642) (lf 1666395641519685682) (lf 14630469699) (lf 102816283967642))) (node (node (lf 13892706443) (lf 1504246261309063238) (lf 3195205) (lf 13892706443)) (node (lf 1482921) (lf 1794139) (lf 3383707) (lf 1482921)) (node (lf 131953275027628) (lf 9150666052579048063176) (lf 16644333688) (lf 131953275027628)) (node (lf 1728707) (lf 136905641320629) (lf 117661569302606) (lf 1728707)))) (node (node (node (lf 1204363) (lf 127008023044231) (lf 2072701) (lf 126458467762266)) (node (lf 47830433718291) (lf 63228026183699) (lf 3490139) (lf 47830433718291)) (node (lf 7046832169) (lf 14832853197) (lf 548888) (lf 7046832169)) (node (lf 12416622741) (lf 139104396091565) (lf 13825917006) (lf 12416622741))) (node (node (lf 13356032135) (lf 8560262142083443769480) (lf 3293443) (lf 131956831289446)) (node (lf 12550627475) (lf 14832836821) (lf 3539307) (lf 12550627475)) (node (lf 129205167038635) (lf 827491) (lf 1597468) (lf 129205167038635)) (node (lf 136901614297257) (lf 1657386792527921232) (lf 1523813) (lf 136901614297257))) (node (node (lf 13624369291) (lf 6241755211) (lf 3309867) (lf 13624369291)) (node (lf 1335331) (lf 118211594469526) (lf 3375481) (lf 1335331)) (node (lf 8707709976289488486540) (lf 15503777959) (lf 1597603) (lf 8707709976289488486540)) (node (lf 139100906021045) (lf 133605898215603) (lf 1876163) (lf 139100906021045))) (node (node (lf 927837190347636870) (lf 14027448523) (lf 3359055) (lf 927837190347636870)) (node (lf 1876149) (lf 1558295504352788506) (lf 1490960) (lf 1876149)) (node (lf 102816619602099) (lf 1630361895557480490) (lf 1425475) (lf 102816619602099)) (node (lf 1646787) (lf 139104933028021) (lf 128656685744206) (lf 1646787)))) (node (node (node (lf 1597587) (lf 8486466154191170060422) (lf 1711436585126035516) (lf 136354072559706)) (node (lf 118209782145171) (lf 133605361377491) (lf 3359079) (lf 118209782145171)) (node (lf 15637749927) (lf 16980353229) (lf 14630469656) (lf 15637749927)) (node (lf 101717107957911) (lf 1974503) (lf 1876150) (lf 101717107957911))) (node (node (lf 11275411590) (lf 50033081278475) (lf 3547567) (lf 131957099724906)) (node (lf 14698373275) (lf 1761367) (lf 3441009) (lf 14698373275)) (node (lf 8633913991695816810658) (lf 1908965) (lf 827420) (lf 8633913991695816810658)) (node (lf 136351858458792) (lf 16175177937) (lf 16107651184) (lf 136351858458792))) (node (node (lf 24740957921293) (lf 100344827939109294114947084) (lf 3350935) (lf 24740957921293)) (node (lf 811043) (lf 14564384981) (lf 3187075) (lf 811043)) (node (lf 11745452199) (lf 62129454243881) (lf 14631067738) (lf 11745452199)) (node (lf 175925887434800) (lf 133605831098546) (lf 15705071722) (lf 175925887434800))) (node (node (lf 10403111059) (lf 936862535504150670) (lf 3490127) (lf 10403111059)) (node (lf 100617059377319) (lf 120960977617098) (lf 14362001424) (lf 100617059377319)) (node (lf 102816619585683) (lf 15772442827) (lf 14631157850) (lf 102816619585683)) (node (lf 1876169) (lf 9298276040562678857908) (lf 138552290541646) (lf 1876169))))) (node (node (node (node (lf 548875) (lf 56630687948871) (lf 1693419987324829752) (lf 128657222615126)) (node (lf 14161436819) (lf 14027448521) (lf 3473751) (lf 14161436819)) (node (lf 127005875364007) (lf 1810525) (lf 16107044880) (lf 127005875364007)) (node (lf 8929043885775664726162) (lf 68727060930667) (lf 16107552880) (lf 8929043885775664726162))) (node (node (lf 11208302727) (lf 14564270279) (lf 139104597410012) (lf 15705350250)) (node (lf 963870385950048390) (lf 8043744303020015894674) (lf 3309929) (lf 963870385950048390)) (node (lf 15637881001) (lf 14765719760) (lf 16241279000) (lf 15637881001)) (node (lf 101167352037526) (lf 1925295) (lf 16644489336) (lf 101167352037526))) (node (node (lf 2885804043) (lf 120410416439435) (lf 3522845) (lf 136355548954736)) (node (lf 10478164998020038606868) (lf 1540278906820018198) (lf 3359091) (lf 10478164998020038606868)) (node (lf 11879686315) (lf 1612345848116297766) (lf 16241279004) (lf 11879686315)) (node (lf 103366643826858) (lf 1990771) (lf 13826023502) (lf 103366643826858))) (node (node (lf 43431850270727) (lf 15906611405) (lf 3522881) (lf 43431850270727)) (node (lf 10773348927599370633250) (lf 16711885013) (lf 3441021) (lf 10773348927599370633250)) (node (lf 3288670225) (lf 136905372803273) (lf 15704809578) (lf 3288670225)) (node (lf 811075) (lf 112434676557187076642734132) (lf 16644595832) (lf 811075)))) (node (node (node (lf 1204359) (lf 118210990497927) (lf 136905574121656) (lf 138552827412566)) (node (lf 46731190542357) (lf 1080978823360118984) (lf 3391835) (lf 46731190542357)) (node (lf 1384489) (lf 51133398229021) (lf 1425432) (lf 1384489)) (node (lf 12685058227) (lf 132507057873101) (lf 1523894) (lf 12685058227))) (node (node (lf 13355835527) (lf 14027399305) (lf 3162371) (lf 16644874360)) (node (lf 10330573028832560988168) (lf 14564368595) (lf 3441003) (lf 10330573028832560988168)) (node (lf 102816082665643) (lf 8634112179769926238370) (lf 1490972) (lf 102816082665643)) (node (lf 3825541145) (lf 1080992568866095278) (lf 13825949774) (lf 3825541145))) (node (node (lf 11476787339) (lf 8634058123378647646346) (lf 3309863) (lf 11476787339)) (node (lf 1237135) (lf 118761685926086) (lf 3506547) (lf 1237135)) (node (lf 15906250925) (lf 15638257831) (lf 1523875) (lf 15906250925)) (node (lf 1548349) (lf 1666395090623021106) (lf 14631329882) (lf 1548349))) (node (node (lf 11745222791) (lf 1504246261309063182) (lf 3260741) (lf 11745222791)) (node (lf 1876137) (lf 1558296054712647754) (lf 196624) (lf 1876137)) (node (lf 131953275027624) (lf 8855486620552901755048) (lf 16912769148) (lf 131953275027624)) (node (lf 1859779) (lf 139104664576213) (lf 119860592590926) (lf 1859779)))) (node (node (node (lf 1335435) (lf 8486466157489772093634) (lf 1711436585663037532) (lf 128657491050586)) (node (lf 47830433718279) (lf 120410953392339) (lf 3539291) (lf 47830433718279)) (node (lf 7046897705) (lf 16980353243) (lf 1597464) (lf 7046897705)) (node (lf 16443187381) (lf 139104127393965) (lf 14362787926) (lf 16443187381))) (node (node (lf 7305658333200028598407) (lf 1663051) (lf 3416479) (lf 133056342933606)) (node (lf 14698111123) (lf 16443449557) (lf 3285391) (lf 14698111123)) (node (lf 102816082649227) (lf 860261) (lf 13825064988) (lf 102816082649227)) (node (lf 101717040857256) (lf 1657386792527921200) (lf 1876154) (lf 101717040857256))) (node (node (lf 13624500363) (lf 7315497035) (lf 3162419) (lf 13624500363)) (node (lf 319523) (lf 1777753) (lf 3424633) (lf 319523)) (node (lf 11879702695) (lf 1044962122311188646) (lf 13825761358) (lf 11879702695)) (node (lf 139100906021037) (lf 134156727894226) (lf 15435874371) (lf 139100906021037))) (node (node (lf 10035389090457605734408) (lf 14027448519) (lf 3408207) (lf 10035389090457605734408)) (node (lf 1026919682631073954) (lf 121510733439179) (lf 1523728) (lf 1026919682631073954)) (node (lf 100617462112403) (lf 15906726115) (lf 1597614) (lf 100617462112403)) (node (lf 1745091) (lf 9298276040563618513076) (lf 131955220676686) (lf 1745091)))) (node (node (node (lf 873787397950750854) (lf 8486466157489704943750) (lf 139104664527069) (lf 138553095848026)) (node (lf 12282159239) (lf 120410953375891) (lf 3408231) (lf 12282159239)) (node (lf 12416589993) (lf 1135028616763703500) (lf 1875992) (lf 12416589993)) (node (lf 101717107859607) (lf 1974479) (lf 15436529766) (lf 101717107859607))) (node (node (lf 13422895238) (lf 58829174300683) (lf 3383707) (lf 133056611369066)) (node (lf 120409073868947) (lf 48934106587159) (lf 3457393) (lf 120409073868947)) (node (lf 8633859947400709554314) (lf 1941733) (lf 1875996) (lf 8633859947400709554314)) (node (lf 103916399648939) (lf 16175145169) (lf 16241868914) (lf 103916399648939))) (node (node (lf 11543879818) (lf 14027432139) (lf 3375425) (lf 11543879818)) (node (lf 1368227) (lf 136903762043093) (lf 3219847) (lf 1368227)) (node (lf 11745452175) (lf 108807751488355205353373736) (lf 1335397) (lf 11745452175)) (node (lf 1597507) (lf 2007157) (lf 16107044931) (lf 1597507))) (node (node (lf 12013723795) (lf 1712209) (lf 3539279) (lf 12013723795)) (node (lf 96218610196615) (lf 990912328639266970) (lf 14630469648) (lf 96218610196615)) (node (lf 133603213631667) (lf 15772442795) (lf 1425509) (lf 133603213631667)) (node (lf 1745101) (lf 2039929) (lf 119861129461846) (lf 1745101))))) (node (node (node (node (lf 548883) (lf 118211393167559) (lf 136905641238713) (lf 131955757547606)) (node (lf 7748434236364146507923) (lf 16174948559) (lf 3490135) (lf 7748434236364146507923)) (node (lf 127005875298439) (lf 68725718605909) (lf 16241278992) (lf 127005875298439)) (node (lf 8929061900174174208146) (lf 62129722712109) (lf 16241770610) (lf 8929061900174174208146))) (node (node (lf 13355786375) (lf 15638012103) (lf 139104597409980) (lf 16108003440)) (node (lf 48929945346069) (lf 8929188018558074372242) (lf 3342697) (lf 48929945346069)) (node (lf 8560118009301034123400) (lf 1859683) (lf 286748) (lf 8560118009301034123400)) (node (lf 100617260679318) (lf 1892559) (lf 16912924796) (lf 100617260679318))) (node (node (lf 2885902347) (lf 129207314768011) (lf 3178789) (lf 138554572243056)) (node (lf 10478164998020038606860) (lf 119311441748167) (lf 3391859) (lf 10478164998020038606860)) (node (lf 12684992683) (lf 1612345848116068390) (lf 1425443) (lf 12684992683)) (node (lf 103366643826842) (lf 1666395641519816786) (lf 14362001475) (lf 103366643826842))) (node (node (lf 1215980696489771014) (lf 8707854109071898132620) (lf 3547567) (lf 1215980696489771014)) (node (lf 1417379) (lf 16711885001) (lf 3473789) (lf 1417379)) (node (lf 7583703057) (lf 136905372803241) (lf 16107462768) (lf 7583703057)) (node (lf 1630403) (lf 139104933028083) (lf 16912449603) (lf 1630403)))) (node (node (node (lf 1335431) (lf 127007083520135) (lf 136905573990584) (lf 14630559834)) (node (lf 14228553877) (lf 1728595) (lf 3440987) (lf 14228553877)) (node (lf 3825541159) (lf 68725718605853) (lf 1490968) (lf 3825541159)) (node (lf 16443154611) (lf 139104127639757) (lf 1491011) (lf 16443154611))) (node (node (lf 11208417415) (lf 15638143177) (lf 3195139) (lf 16913309820)) (node (lf 1269787) (lf 14832804051) (lf 3457387) (lf 1269787)) (node (lf 96218878664843) (lf 8929260084949279064226) (lf 1523740) (lf 96218878664843)) (node (lf 8120639513) (lf 1974385) (lf 14362820694) (lf 8120639513))) (node (node (lf 13624270987) (lf 8634058124478159274122) (lf 3326247) (lf 13624270987)) (node (lf 10403111055) (lf 118761685926038) (lf 3539315) (lf 10403111055)) (node (lf 12684992653) (lf 15504007367) (lf 1597475) (lf 12684992653)) (node (lf 4094074909) (lf 134706483716307) (lf 827459) (lf 4094074909))) (node (node (lf 13892706439) (lf 1504246261309030414) (lf 3293509) (lf 13892706439)) (node (lf 1482925) (lf 1558296054712647706) (lf 1335312) (lf 1482925)) (node (lf 1466419) (lf 1630362445917470794) (lf 1491118) (lf 1466419)) (node (lf 598083) (lf 139104664576181) (lf 15369617486) (lf 598083)))) (node (node (node (lf 1597579) (lf 7896134315035445444742) (lf 1711436585663037500) (lf 131956025983066)) (node (lf 12282159251) (lf 133605092925651) (lf 3318163) (lf 12282159251)) (node (lf 7046766601) (lf 139103053766861) (lf 13825064984) (lf 7046766601)) (node (lf 16443220149) (lf 8855504637150434525356) (lf 14631223386) (lf 16443220149))) (node (node (lf 13745036271623) (lf 50033081294923) (lf 3449251) (lf 136354877866086)) (node (lf 12550627467) (lf 14564368533) (lf 3375473) (lf 12550627467)) (node (lf 129205167055019) (lf 958565) (lf 14362001436) (lf 129205167055019)) (node (lf 136351858475188) (lf 1657386792527724592) (lf 15436562534) (lf 136351858475188))) (node (node (lf 15944059559947) (lf 6241787981) (lf 3195187) (lf 15944059559947)) (node (lf 352291) (lf 48934106505241) (lf 3449251) (lf 352291)) (node (lf 11879702671) (lf 1908841) (lf 14362632278) (lf 11879702671)) (node (lf 103916332548268) (lf 134156727894194) (lf 15436636262) (lf 103916332548268))) (node (node (lf 3422740499) (lf 13893198023) (lf 3440975) (lf 3422740499)) (node (lf 1368103) (lf 121510733439131) (lf 548880) (lf 1368103)) (node (lf 133602945179827) (lf 15906726091) (lf 13825851470) (lf 133602945179827)) (node (lf 1679561) (lf 9150688575524852891828) (lf 133054732320846) (lf 1679561)))) (node (node (node (lf 1105927) (lf 1646665) (lf 139104664527037) (lf 15435874405)) (node (lf 14429642887) (lf 133605092909203) (lf 3424615) (lf 14429642887)) (node (lf 11879653513) (lf 1810649) (lf 15435874328) (lf 11879653513)) (node (lf 100617327796375) (lf 1974447) (lf 15704965226) (lf 100617327796375))) (node (node (lf 13423149193) (lf 129207314784459) (lf 3293455) (lf 136355146301546)) (node (lf 120409073868939) (lf 1540279456911474758) (lf 3482023) (lf 120409073868939)) (node (lf 8633913990596238000266) (lf 2007269) (lf 15435874332) (lf 8633913990596238000266)) (node (lf 103916399648923) (lf 132507057856721) (lf 16644522104) (lf 103916399648923))) (node (node (lf 13691363466) (lf 14832738507) (lf 3408193) (lf 13691363466)) (node (lf 1400995) (lf 14564384969) (lf 3375485) (lf 1400995)) (node (lf 11745419407) (lf 136905372803303) (lf 15435874339) (lf 11745419407)) (node (lf 581699) (lf 68727597867123) (lf 16107724912) (lf 581699))) (node (node (lf 14161207443) (lf 62127843434569) (lf 3359063) (lf 14161207443)) (node (lf 100616656707719) (lf 120960977617050) (lf 1875984) (lf 100616656707719)) (node (lf 133602945163411) (lf 15772246187) (lf 1876142) (lf 133602945163411)) (node (lf 1876181) (lf 1693419988130267224) (lf 14362124374) (lf 1876181))))) (node (node (node (node (lf 9518817198302440800262) (lf 113812943986823) (lf 136905641107641) (lf 133055269191766)) (node (lf 15944596496403) (lf 16174948557) (lf 3539287) (lf 15944596496403)) (node (lf 8486285992611741450374) (lf 51133398294557) (lf 229400) (lf 8486285992611741450374)) (node (lf 7852171315) (lf 59930564993069) (lf 16644423800) (lf 7852171315))) (node (node (lf 10134610055) (lf 14564335817) (lf 139104597278908) (lf 16241279077)) (node (lf 48929945346057) (lf 8929206032956583854226) (lf 3359083) (lf 48929945346057)) (node (lf 1400875) (lf 63229100089443) (lf 1335324) (lf 1400875)) (node (lf 1515577) (lf 1892527) (lf 1523779) (lf 1515577))) (node (node (lf 10403029131) (lf 8043708269824413548682) (lf 3195173) (lf 136355683172466)) (node (lf 1269911) (lf 119311441748119) (lf 3424627) (lf 1269911)) (node (lf 15906218155) (lf 1612345298024710182) (lf 1425571) (lf 15906218155)) (node (lf 103366643761306) (lf 1666395641519816754) (lf 14362894422) (lf 103366643761306))) (node (node (lf 11745222795) (lf 1695823) (lf 3178821) (lf 11745222795)) (node (lf 1417385) (lf 1117012018962530504) (lf 3539325) (lf 1417385)) (node (lf 132503030849709) (lf 136904835670185) (lf 16241680498) (lf 132503030849709)) (node (lf 1663171) (lf 136905641320661) (lf 16913031292) (lf 1663171)))) (node (node (node (lf 1597575) (lf 118211393151111) (lf 136904768684216) (lf 15369715802)) (node (lf 1237015) (lf 63228026216531) (lf 3473755) (lf 1237015)) (node (lf 7046766631) (lf 14832853205) (lf 1523736) (lf 7046766631)) (node (lf 12685090997) (lf 139104127639725) (lf 1597622) (lf 12685090997))) (node (node (lf 13355901063) (lf 14564270217) (lf 3260675) (lf 128658296356966)) (node (lf 50029725442067) (lf 16443416787) (lf 3506539) (lf 50029725442067)) (node (lf 102815948431499) (lf 8929278099347788546210) (lf 548892) (lf 102815948431499)) (node (lf 136901614297269) (lf 62129722695761) (lf 14631256154) (lf 136901614297269))) (node (node (lf 11476885643) (lf 5436448843) (lf 3162411) (lf 11476885643)) (node (lf 10335993998) (lf 118761685827734) (lf 3277173) (lf 10335993998)) (node (lf 15906349229) (lf 15504007335) (lf 1335363) (lf 15906349229)) (node (lf 8389107741) (lf 134706483585203) (lf 1597541) (lf 8389107741))) (node (node (lf 13892968591) (lf 1504245711217672206) (lf 3440973) (lf 13892968591)) (node (lf 1876141) (lf 1558296054712582170) (lf 1425424) (lf 1876141)) (node (lf 1378130076700524562) (lf 1630362445917274154) (lf 1523886) (lf 1378130076700524562)) (node (lf 11953940565911115726914) (lf 139104933028053) (lf 126457662455886) (lf 11953940565911115726914)))) (node (node (node (lf 1335443) (lf 8486430125394151096454) (lf 1711436585662906428) (lf 133055537627226)) (node (lf 14429642899) (lf 133605361361107) (lf 3514795) (lf 14429642899)) (node (lf 12416524455) (lf 16980353237) (lf 14362001432) (lf 12416524455)) (node (lf 101717107957927) (lf 1974507) (lf 1491045) (lf 101717107957927))) (node (node (lf 40133852274697) (lf 58829979639883) (lf 3482023) (lf 138553901154406)) (node (lf 14698111115) (lf 16443482325) (lf 3408241) (lf 14698111115)) (node (lf 129205167022219) (lf 1876195) (lf 14630469660) (lf 129205167022219)) (node (lf 136351858475176) (lf 1657386792259289136) (lf 15704997994) (lf 136351858475176))) (node (node (lf 24740957888523) (lf 7315529805) (lf 3277107) (lf 24740957888523)) (node (lf 417827) (lf 66526426882073) (lf 3506553) (lf 417827)) (node (lf 96218744414351) (lf 66528037642343) (lf 14630469667) (lf 96218744414351)) (node (lf 138551150149804) (lf 134156727763122) (lf 15704342595) (lf 138551150149804))) (node (node (lf 3422773267) (lf 13893165199) (lf 3457359) (lf 3422773267)) (node (lf 1324080283297005574) (lf 121510733373595) (lf 1597456) (lf 1324080283297005574)) (node (lf 133603213615283) (lf 15906726059) (lf 14362722390) (lf 133603213615283)) (node (lf 1745097) (lf 9298262528114529304756) (lf 136353267253326) (lf 1745097)))) (node (node (node (lf 1543626759) (lf 7047028745) (lf 139104664395965) (lf 15436914790)) (node (lf 14429905047) (lf 133605361344659) (lf 3457383) (lf 14429905047)) (node (lf 15637815465) (lf 1810641) (lf 15704342552) (lf 15637815465)) (node (lf 101167352135846) (lf 1925351) (lf 16107618416) (lf 101167352135846))) (node (node (lf 1138699) (lf 120410282221707) (lf 3522833) (lf 138554169589866)) (node (lf 981886983751221386) (lf 1540279456911474710) (lf 3506545) (lf 981886983751221386)) (node (lf 1417261) (lf 1892455) (lf 15704342556) (lf 1417261)) (node (lf 102816351084699) (lf 132506789224625) (lf 16912957564) (lf 102816351084699))) (node (node (lf 1171471) (lf 15906480331) (lf 3440961) (lf 1171471)) (node (lf 1466531) (lf 16711885015) (lf 3391869) (lf 1466531)) (node (lf 792729753094504590) (lf 136904835915977) (lf 15436374118) (lf 792729753094504590)) (node (lf 614467) (lf 66528306159669) (lf 16241942642) (lf 614467))) (node (node (lf 12013756563) (lf 62127843434513) (lf 3408215) (lf 12013756563)) (node (lf 127005875314855) (lf 120960977551514) (lf 15435874320) (lf 127005875314855)) (node (lf 133603213598867) (lf 1062978719843958954) (lf 15436464230) (lf 133603213598867)) (node (lf 1026937276964864194) (lf 1693419988130267192) (lf 15369683030) (lf 1026937276964864194))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd02325c16509dd 0xeda326c1dd03c6 0x13a424c464f8c96 0x194e03c81c48ca3) (w 0x134a21cc43908c5 0x195622f846389aa 0x12e626984d50971 0x13421fec35707f9)) (q (w 0xff41a086578ca2 0x10dc24f465986ae 0x68232ec3470cb7 0x13a425a465f822e) (w 0x198e0bd81c28cc3 0x6a327c3570c9d 0x114a332c0df02fe 0x27c067445389b2))) (q (q (w 0x19a60c983f88ccf 0xec424cc6610931 0x19b60c481808cd7 0x19be0a281470849) (w 0x19c62e385550035 0x163c2a480670035 0x12f423b46738ada 0x11e624b847888ef)) (q (w 0x6a33ac4e90911 0x13722acc5cb0ab2 0x179c00d46778cea 0x152c00d456b8ad6) (w 0xc5c0ff454b8b52 0x75421245e78632 0x3bc078833b067a 0x19ee14081fe8cf3)))) (q (q (q (w 0x19f60f381e905f1 0x19fe19d833d0845 0x11f2240c4d50901 0x152400d468189d2) (w 0x120423a45498b1e 0x1a1627084de8d07 0x15562ff855501e5 0x17fe19d833d0849)) (q (w 0xf52343c3e50819 0x12c0e44689867a 0x1a3605c80ce8d17 0x1a3e03480670ae9) (w 0x1a4606d80df0349 0x2e405a80b10ab1 0x1a5603380ce8d27 0x7a41684697816a))) (q (q (w 0x1bc067469983ca 0x1a761f283d48d37 0x122a34fc4e908e1 0x1a8623f848b89c2) (w 0xf9420446a385da 0x1a9e32d84828d4b 0x11d210cc1e50431 0x90c17c46a989aa)) (q (w 0x18cc14786108d57 0x14a40e785888d5b 0x1ac61ab83448d5f 0x1ace2a385730035) (w 0x1a4634c86910035 0x154e2e185530035 0x1ad619b833d07a5 0x102a35bc0db020d))))) (q (q (q (q (w 0x68235cc339067a 0x10dc25d46bb82f2 0x129e27484a6886f 0x6d225dc4b90805) (w 0x131a0dac1b701d2 0x13a426141b789aa 0x1af60bc81c4898f 0x100a35fc4c70969)) (q (w 0x10d427146c189a2 0x6a21ac4d3082e 0x712361c09d012e 0x4ea362c189031e) (w 0x1b1e0e281c9028a 0x1114215c4d90855 0x1312364c0e3000e 0x126c1a346cb89c2))) (q (q (w 0x138424d44338866 0xf2c1a384c5898a 0x12de34284b68d9b 0xbf2367c3db0829) (w 0xf7420b46d18172 0x1b5604780ce8da7 0xcb607083370659 0x11c236bc3570805)) (q (w 0xacc1fa44718cc2 0x1b660c684268cc3 0x12b217ac2f5038d 0x6541fa46db897a) (w 0x12a236ec4290846 0xabc15244a989c2 0x1b7e05c81c889c3 0xc02370c2b70851)))) (q (q (q (w 0xc8a371c1e703d2 0x1bc35946e5850a 0x37436346e780da 0x192c2c146c78392) (w 0x1bae1c184188dd3 0x232376c6810969 0x2160428191056a 0xb3410282d903fd)) (q (w 0xe0c1da408d85a2 0xad626a849c8323 0xbfa32fc65f0d6d 0xc440ff46ef8622) (w 0x1bce18882f88de3 0x1bd6016803105a1 0x9e237bc2b103fd 0xbf237cc0290062))) (q (q (w 0x2cc06746fb84ba 0xb6416e81fe8dfb 0x1c0610782d08dff 0xb3c12d822103fd) (w 0xb940ff47038646 0x1c1e07381b88e0b 0x130e21d84c30789 0x1024207819307ed)) (q (w 0x1bc618786f08e13 0xf74385c2d70801 0x5ac07381688e1b 0x5ae0c481b282d3) (w 0x1024206812306d5 0xa0e141867a8e1f 0x6a33dc65f0349 0x1062284c5130a12)))))) (q (q (q (q (q (w 0x119a21dc43b09ba 0x10ae0f780070856 0x22c0438037006a 0xcaa01ac0a90156) (w 0xfe201bc3a70746 0x7fa233c41f032a 0xcf438442898512 0x5ec0d245138812)) (q (w 0x1c4e0bd81c88e23 0x1c5620f819503ad 0x852195c3370655 0xadc1e942158446) (w 0x1c6618984268e2f 0x1c6e1b382e10811 0x1c7620481230819 0xf6237dc6fb0601))) (q (q (w 0x5cc0d0471f82f6 0x8d411c842a8e43 0x1c8e16f82cc8857 0xbf417c80510491) (w 0x6341e783f48e4b 0x1ca605c81c48e4f 0x10ee175843b0911 0x1c12244c38306d9)) (q (w 0xa1c144470585c6 0x12b425e848e8513 0x1cae1b882eb095b 0x1cb60c681950385) (w 0x1c4a397c17b07a9 0x9ec1914731826e 0x1cd603480ce8e67 0x1022335c66b0681)))) (q (q (q (w 0x125c24243bd877a 0x1cde1458322890b 0xc342944739872e 0xacc15b87388e77) (w 0x12e41d8473d83f6 0x15fc2c1835707fa 0xb2c01782cc8763 0x1cf61d0873c8e7f)) (q (w 0x15d23a0c37307b1 0xb5c28547438406 0x72c0e1856e8e8b 0x1cfc10b82ca8e8f) (w 0x1d2e16f870e8e93 0x15ba3a6c2df0645 0x1ada3a7c56d02f6 0x67c0d08751805a))) (q (q (w 0x1d063a787408ea7 0x67c0d080e90ea1 0x1d56157870e8ea3 0xc8a3abc031042d) (w 0x7fc3acc26304c2 0x15ba3adc29505be 0xa8c2b680810e26 0x1b3a3aec57305d2)) (q (w 0x15bc0bd83d50e8e 0x11f427484dd0ada 0x162419182d3057a 0xe041c6826304c2) (w 0xddc1b98577051a 0x7fc382875488fb 0xe843a1847c89d3 0x1d043ad84e90aee))))) (q (q (q (q (w 0x11f62bf857d0ae6 0xabc15683bd0645 0x11f41c581ff0e0a 0xe2e3a085730afa) (w 0x15f41fc872d0add 0x11f63a783d4877b 0xddc1dec1fb077a 0xb3a367c38d06e6)) (q (w 0x5ec04f81a50eae 0x1d0e2b9856d0ade 0x1ce21c5c38b0d9d 0xaac15686cf8742) (w 0x15cc2be838b03fe 0xd5c1a0438b8e82 0x1d5e03e81a08e83 0x1d6e1f4817507a9))) (q (q (w 0xe2a3afc1950389 0xd74204438b873e 0x1d8e15784088ec3 0x1d223b2c3e50845) (w 0x1d9e2b982df0742 0x1bca3b4c4070341 0x1d92379c579047a 0xdaa3b5c5890632)) (q (w 0x1dbe207876d8232 0x1c4426f80f50865 0x7241ed80c7082e 0xc941bd83d70d5e) (w 0x10442b7871f02f6 0x80c2b6873b0afe 0x1d9c2bb83a10aea 0x15cc0ff86f30afe)))) (q (q (q (w 0x15cc0ff876b0afa 0x7ba219c38b0afa 0x6b4285446d88da 0xf640c683f889bf) (w 0x27c2b646f387a6 0x3a404d81068ecf 0x19a41fc81a1033e 0x15b42b7817b07ae)) (q (w 0x15f421984110a8e 0xc4388856e820f 0x15b404f82d1042e 0x15ba3b5c3a10ae6) (w 0x19642b683250e3e 0x15dc2c387450b0e 0x15d4211820307b6 0x1dac2bb83a10bce))) (q (q (w 0x15fc1c581070b12 0x160c219857d0ae6 0xd1c087835a820f 0xb7c3a444338682) (w 0x41e1cb81068cb3 0xc02248c4970921 0x7ec1454497817a 0x41e39e81068ed7)) (q (w 0x41c39ec74f07ad 0x1dc618b8422820f 0x1dce2bf87410b05 0x12723bac0b90add) (w 0x179c211449d8d52 0x1dde10182688d53 0x1ce2083c39f020d 0xe840fd82ab055a))))))) (q (q (q (q (q (q (w 0x7242b74779820e 0x1dee2b982a30102 0x1dec1d0831d0e85 0x15cc3bc81ff0622) (w 0x41c1e8837b0afa 0x15bc05a81c88efb 0x70c0a6805a8eff 0xf44190856f04ca)) (q (w 0x41c1c5837b06f2 0xe843be81ff0e86 0x15f42b987790ef6 0x1dfc08383d106f6) (w 0x536083837b07a2 0x12f424187450579 0x15dc1018773093e 0x15fc146814d0532))) (q (q (w 0x41c19283a10aea 0x1d742bc414d872e 0xc443ba82fe87a3 0x13a415583d1093f) (w 0x5342c3870f0e96 0x15f41e6837906f6 0x5361cb81070ae6 0x1f40408071019d)) (q (w 0x1de4151800b0022 0xde61d081070ae6 0x7221dec4110779 0x12342b782f1015a) (w 0xf3c1fe84d309aa 0xef42c486a907b6 0x1d34191858705a6 0xdfc119825d04b6)))) (q (q (q (w 0x160c2bf828d0716 0x7fc2bc814d072e 0x15cc0838379052a 0xe843a1414d8afa) (w 0x1abc20b425b86f2 0xc7412d43bd89ba 0x15b401881a484b7 0x4dc00d86c3059e)) (q (w 0xf362b985470ade 0x16a1e8c0fd0349 0x15bc1328131026e 0x1d3c1e6837d0642) (w 0xa740ff814d04b6 0x15cc2be8379052a 0x127a0a6c1070716 0x53414b81ff047a))) (q (q (w 0x41e08385730afa 0xcaa0a6c1eb0659 0x37c0c2425b81c2 0xa560f482a2830b) (w 0xfda14bc33d07e9 0x38419742a3867a 0x86e0f2821a8657 0x60a109c1e50425)) (q (w 0x7a4153418381be 0x4e606e8138854f 0x4ea09ec0dd0279 0x79c123413b81ba) (w 0xa860f482a0848f 0x422152c1e90549 0x79410b410981b6 0xcb619e83f2842f))))) (q (q (q (q (w 0x19a20c0c0df0301 0xcf41fc432f867a 0x92e0f3824a86f3 0x9221bec33b0729) (w 0x79c126424983ce 0xda619c8368849b 0x19b21b5c33906d5 0x1a4373438b81be)) (q (w 0xf360f484e0872b 0xda1f9c33d0cc1 0x79410a403781c2 0xfd619e8726842b) (w 0xd6a1fbc2b708cd 0xcd41f1435b8666 0x35e06b816e87c7 0x4a207bc0d301ed))) (q (q (w 0x1a64046412981aa 0x5be0ef842a811b 0x1a1fcc431000d 0x10bc003442b885a) (w 0x10b622280e2800f 0x7ba071c44701c5 0x11ac0f7442f88d2 0x966237825883df)) (q (w 0x1102218c465087d 0x1194221443f88ca 0x110e26c844e8883 0x10aa222c4db08a9) (w 0x136c071442b89b6 0x10be26d842e81c7 0x7ba003c4b3000d 0x125421e41ef8966)))) (q (q (q (w 0xfe624a83f8887b 0x1132223c49508d9 0x36c00d444d88b2 0x386070801a81b7) (w 0x6a068c0d10035 0x37c00d40dd81ba 0x396072801a81bf 0x6a227c54f0035)) (q (w 0x157c00d44558ab6 0x11962b3801a88b3 0x6a233c5650035 0x15a400d44698a4e) (w 0x11b62b1801a88d7 0x3ca00dc4ed0035 0x4c079400d801a 0x5e00b80f28027))) (q (q (w 0x96a079c55101e5 0xcdc195446f83d6 0xde19b80368657 0xfda1fac2af07e9) (w 0x7ac07043f7867a 0x3462a680d081c3 0x11520edc1db089d 0x1744079444f8b9e)) (q (w 0x11562ea845881e7 0x119a22cc5df08c9 0x14c423444658bba 0x11a62f1846a88cf) (w 0x6a235c5d908d9 0xe7c083401b89ee 0xe0c3a283b0820f 0xec613d85810b06)))))) (q (q (q (q (q (w 0x15d4236c2370eed 0x96c3a783d8892b 0x12ce083849f8ae6 0x96c25982af08f9) (w 0x15cc2be81ff020e 0x134e2458472897b 0x125613d82850929 0x11f226ac02b042d)) (q (w 0x11f6083857304b6 0x1366009800d01bd 0xf5226dc39b0ae9 0xeaa270c2950106) (w 0x4ea140c2870502 0x70c07684ed809e 0x179c1fb8379038a 0x2c03e867a89ef))) (q (q (w 0x151e0a281d68a4f 0x15360568713038a 0x153417686750779 0x179c27b858907d2) (w 0x15bc2b683230606 0xf6c2bc857d0ae6 0x7ec14083cf051a 0x41c25e847d0966)) (q (w 0x64c08b81b8877b 0xb9c16381a1034a 0x51409d44f78ada 0x4404086c68a9b) (w 0xb7c14a856f0a9f 0x7ec08383bd09ee 0x11f425983cf097a 0x11f611f82fe877b)))) (q (q (q (w 0xb435984b38172 0xb9c203819f0342 0xa04191856f0ada 0x15cc12d874f07aa) (w 0x12f418881fb020e 0x127c1de829f0532 0x8fc2a6425b820e 0x15bc17f81c9038a)) (q (w 0x9ba140c7750e9e 0xab438b43bd8d06 0xf5415783d8893f 0x13de2a78294897b) (w 0x160a2a6c6a105e1 0xe942ba45518732 0xab415b873c8ab7 0xf5c15987368abf))) (q (q (w 0x157c13383990e9e 0x15cc12d857d03fe 0x15960b283b48ac7 0x158c2ad4567896a) (w 0xe64145456384b6 0xaac191825b0ad3 0x15f40ff855f0ac6 0x53c1be455f8ae6)) (q (w 0x173e3b88563884e 0x157e12d83a50abd 0xf5c1ed86af0829 0x122436d874f09ca) (w 0x160c2c085890706 0x26c04a80e08cc3 0x9fc21b83b48cd3 0x1064277864b09ca))))) (q (q (q (q (w 0xc0c272c4110d5e 0x1cec272466d8706 0x1542272c5830706 0xa1c27245518cda) (w 0x157c12d85510646 0x96c2ad81070b02 0x139603e8294850f 0x1d1c1e980830529)) (q (w 0x104c192812707b6 0x1374244836f0832 0x154624786750db6 0xa34330832507b1) (w 0x8dc20882eb0e9e 0x7ec2a8830d0b02 0x8dc186855f05d2 0xe0c12d83a50aea))) (q (q (w 0x154608385810b06 0x27c1eb832f0341 0xbac2b6874f051a 0x1986186841103f6) (w 0x1064093874f0e8d 0x19d436d84dd06de 0x154416f8661091e 0x8dc1c18287061a)) (q (w 0x160c12d83a50aea 0x14a408385810abe 0x1546025813a850f 0x10561da84b70829) (w 0x96a2adc2370ab5 0x1aca143c2870732 0x19860098017001a 0x762336c28d07ad)))) (q (q (q (w 0x192c0d684010caa 0x10a416b83db0396 0xc8c130850b0d52 0x157c18c857d0ae6) (w 0xb9c12d83990b06 0x157c2bb81fb0b0e 0x1d3c27b83d68cab 0x41c32a83e50ade)) (q (w 0x1624174855f03f6 0xe4c27644f7850e 0xc6421481c50386 0x68407f81b88cab) (w 0x19540e8809f0e22 0x41c2b6856f0e9e 0x27c167425b84b6 0x162412d855e8cab))) (q (q (w 0x1d3212dc4f7050e 0x13dc12d876504c2 0x157c14385890632 0x5f404a81a084b7) (w 0xc44083828084c3 0x41e2af825b0af2 0xbaa12dc1b708e9 0x12542c0428189a6)) (q (w 0x15cc3a48577072e 0xffa142c2850afe 0x105c271846309be 0x16141ee83030d5e) (w 0x7fc18b8589020e 0x160c1ab85730afa 0xe5c2c042878afe 0x23226fc3c5064e)))))))) (q (q (q (q (q (q (q (w 0xa3c2bb87490ece 0x105c26e84c709be 0x16141ee82ad0d5e 0xc5c2c4857f020e) (w 0xa1c181830f0af2 0x15f40ff82b10b0e 0x19dc175408d8ae6 0x15d41c182370826)) (q (w 0xa1e1cf83a50b02 0xa3c2bb87670599 0xc0c2c483dd050e 0x160c08385850b0e) (w 0xc3c2bc82ad0562 0x15cc2be81ff062e 0x2360468399011a 0x7fc15b82b10e1d))) (q (q (w 0xa1e04685730afa 0x12fe1758491097d 0x137e1c182370875 0xe7c1d285810aea) (w 0x13de2c4828f0d5e 0x13dc2bb83490595 0xac418182870812 0x15e415b82ad062e)) (q (w 0x15cc2be81ff061e 0x160c04681070b0a 0xbac24884a0850f 0x13de11b82030682) (w 0xe6c2c08575064e 0x19622afc28f072e 0xd542af85770736 0xc0c08385850812)))) (q (q (q (w 0x15fc1878579055a 0xadc15882870ec2 0x2342b9857d03fe 0xa1e23b826e811b) (w 0x139c158c43903b1 0x26c04a86b2861f 0x157e046873689cf 0xd5c32781ad0975)) (q (w 0xb5c14583a50afe 0x12ee13d850b0b06 0x15dc2af82730ca9 0x15b404683230976) (w 0x10d420044bb8b0e 0x10061ee830d039e 0xe7c23186d70afd 0x53c0ec837d08be))) (q (q (w 0x162421384230396 0x14a40d6864b0802 0xb4c159850b0b06 0x15cc2be81ff0976) (w 0x41c2c28587011a 0x117e36583c4886b 0x6b425dc4010a51 0xaf22afc50b05ae)) (q (w 0x15fc10184950d06 0xc8c1cb83990b02 0x1b942ba850b05ae 0x80432a4495851e) (w 0xf14264847704d2 0xabc211858907ba 0x1d2411b8327051a 0xe641dc85810afe))))) (q (q (q (q (w 0x16142b9856d072e 0x9ec3728575020e 0xe643a443b98646 0x12541dc85768c9f) (w 0x2342b9857d03fe 0x120a1dcc1070b0a 0xc9c15e836d0db6 0x125614782370406)) (q (w 0x16041cc857f09b6 0x162421183810712 0x41c2c2808d0abe 0xb642bb82b305a6) (w 0x15cc2be81ff0772 0xb2a1dcc587086a 0x9d614982f904ea 0xec221ac27105f1))) (q (q (w 0xec61ee83a1074a 0x2e41be824105fd 0x162438c8423029e 0x15dc21a82af0762) (w 0x15bc191828b04ea 0x15f40ff81070b0a 0xbf2120c08d0ae6 0x90413ac2ab0eea)) (q (w 0x2342b9857d03fe 0x9061dc85790b0e 0xbfa1d8c2930e91 0x9a411983dd8172) (w 0xa3415e848308ee 0x15dc16b82030da2 0x15bc13d850b0762 0x15cc37283230aea)))) (q (q (q (w 0x90413a83990afe 0x2342b9857d03fe 0x9061dc85790b0e 0x7fc171808d0d9d) (w 0x9d612085730afa 0x15dc239828f08bd 0xf6c1578659050a 0xeec2bf8409064e)) (q (w 0x1614191828b0732 0x15f40ff82e3020e 0xa3c26142858ae6 0xc9c1ed85770ace) (w 0x15fc274870f0596 0x9ec1d282730706 0xa1437283230b06 0xb8c04681070b0a))) (q (q (w 0x9042b9857d03fe 0x9d42c0857909de 0xdf4372828484e7 0xfbc2118427029e) (w 0x9d42c082730b12 0x7fc171808d0af2 0x9ce12085730afa 0xa2c39283bb0ec5)) (q (w 0x9d617183230e72 0xe9413884e905f1 0x9cc19182750dca 0x7fc12082e3011a) (w 0x108a046c5730afa 0x9c61f782418ac6 0xa5a139c0830a4d 0x6dc2464275832a)))))) (q (q (q (q (q (w 0xec601582d0850b 0x9d621182750851 0x11ea1dcc57d0cc1 0x1f415344358872) (w 0x160222fc2cf0596 0xfb41ea44c3846e 0x954128826889b7 0x13412f824884a3)) (q (w 0x13a610482ca84ab 0x149e0e481d30275 0x157e1bc832f0ea1 0x71c2b1c18b0305) (w 0x5dc1ea45678392 0x204152417787da 0x80c15e43ed85fe 0x153e041854e8cc3))) (q (q (w 0x1aa60fb820908bd 0x1b0e0fa81f70635 0x204367c24905fd 0x1b9639282a50022) (w 0xee2373c17b033d 0xf6c205471783a6 0x1ce610582ce8e4f 0x6940d181890309)) (q (w 0xb8416d81fe8e77 0x1cf615b870885b7 0x102a1f6c3ed05f1 0x10a23a1c3f1035e) (w 0x60a3a2c38f03a6 0x60e0e181c700fe 0x1c223a3c39f0299 0x4a2384c1f70452)))) (q (q (q (w 0x692221c42d0886 0x654151474b82f2 0x1d760d8840e8ea3 0x7ec046476186c2) (w 0xbc10a477383ee 0x198614786608eeb 0x70a3b4c76907a9 0xf623bbc17b0262)) (q (w 0x53c213429f853e 0x98c12f82f88ef3 0xc5618a87648ef7 0x1dee14c877b05b5) (w 0xc523bec17b0389 0x71a18ac2db0ef6 0xe44212477b8172 0x1c5e0c787168eff))) (q (q (w 0x1d4a270c4e107a5 0x89432a475382f6 0xfbc38746558812 0x61c1f1478183ee) (w 0x7fa1f1c3c50796 0xe3413a427184e2 0x264166427583fe 0xf9c1e94783853a)) (q (w 0x115e22b80d687cf 0x132a3c2c2ab054d 0xf6c1e44787890a 0x1e2e0fd837c8f13) (w 0xaf23c6c28f057d 0x1a84161478f851e 0x179c13a479185d6 0x1e4e1f8840c84eb))))) (q (q (q (q (w 0x1e5611b828108d9 0x10923cbc479095d 0xacc15147998296 0x1e761d085808f37) (w 0x1e7e016807d01b5 0x168a3d0c133038d 0x4d40e447a3835a 0x1e9e158847a8f4b)) (q (w 0x16923d4c04f01b9 0x4dc0e447ab839e 0x1ebe05c83008f5b 0x1ec60e3818b0391) (w 0x166400b80130a91 0xc643d5852a8f67 0x1ece00687b28f57 0x1ed615982ab07a5))) (q (q (w 0x1a8a3dbc2ab0529 0x1392351c78f051e 0x1a0436044e58556 0x80c1de86608d83) (w 0xa3c2a68660877b 0x2d405885488a9b 0x1ece2cc87b28f73 0x195e20186570689)) (q (w 0x10a23ddc1ad06ae 0x70a3dec1490296 0xf23dfc1c700fe 0x1cf420447c18242) (w 0x1f0e26283c48e7b 0x1f16165879f059d 0x1bf2262c4c5078d 0x62c0eb46fd812e)))) (q (q (q (w 0x7223e4c1490f8f 0x1e1416747cb833a 0x1f3e03d80de8f9b 0xb343e8c223042d) (w 0x4cc2b347d385a2 0x1c0415582ce8acf 0x1ae431547d5841e 0x1f5e1c0837e8c57)) (q (w 0x1f661168225059d 0xd1c1b884a90935 0x1c740c781b28fb7 0x107c3a847dd881a) (w 0xb3401587d08ea3 0x1f641b447d185a2 0x1f7e1f283d286d3 0x1f8604d80950ce1))) (q (q (w 0xbfa293c5270389 0x1f8e24b82a5055a 0x28e00480110145 0x68c0cf809b0f9d) (w 0xe4e1c984288fcb 0x8623f3c2250431 0x16436442198446 0x21c061405580aa)) (q (w 0xc9c1e34059815e 0x1fa61f2872e8d93 0x62c1bf81bb0301 0xe34211842504ba) (w 0xbcc0dd837e8303 0xbd2179c423084a 0x6f417f42f58842 0xdd41bb82f5084e))))))) (q (q (q (q (q (q (w 0x1384205838b05e6 0x7a40ff82db045a 0xf541e980830302 0x18aa0c0c7b507ca) (w 0x60407880eb0366 0x74c212418187f6 0x62419c84d9071e 0x103438e84090716)) (q (w 0xf4c0f480830302 0x9b20c0c3e507aa 0x9fc1db42db8406 0x8f611e86ee85e7) (w 0xf5438e816b0819 0x18c4101826e82d7 0x1c7c2c242f58be6 0xfe422843758ada))) (q (q (w 0x3422c43778252 0x152a1c5c6290026 0xe362d98013001a 0x4260af83a70211) (w 0xe321fcc4d304d5 0x2d40e34421802e 0xc3418786ea89a7 0xadc14b430f839e)) (q (w 0xcba315c429084a 0x692197c3d5097a 0x63c0e146ef80fe 0x197632e848e8f6b) (w 0x9223f5c1d30305 0x1fb618086fb00de 0x108a370c6e1052d 0x4c42a747798ef2)))) (q (q (q (w 0x6243da454f8392 0x46c08b815e8f6b 0xcb6370832c8fdf 0x85a370c2df0371) (w 0x1fc0d281030752 0x20416882cd0446 0x19ea3f8c09f0d22 0x1fc0d287f106a2)) (q (w 0x27c348808105a2 0x1f44081807086a3 0x1fc601b83d480e3 0x1fd637087f38326) (w 0x1a963a686a50635 0xa9c35287f30371 0x7d40fb82210fb2 0x4434c82cf042e))) (q (q (w 0x15bc08187d3022e 0xd4405b809f032e 0xaac3fa82a68d4b 0x4434c87d30d4a) (w 0x45c04f8351016e 0xea40cb856f0206 0xc3c2df46a58ade 0x16e40a4814b084a)) (q (w 0x14b42d7838d0b6e 0xea40b087d3079e 0xe8c0af83a7073a 0x1cec0c4856f0fde) (w 0x13c05b86a5034a 0x69c1a880110092 0x5740d24049813e 0x27c1d387d10106))))) (q (q (q (q (w 0x19c348866700de 0x12604f80490cce 0xc3e247865b0689 0x692024c0490add) (w 0x15bc0dc81010312 0x57c1d1813c868b 0x46c08b856f00d6 0xd1209ec00901ce)) (q (w 0x4f6024813d013e 0xb3c01982e10f81 0xb3420383d285c3 0xd1414c80be868b) (w 0x1ac39d80cf006e 0x2c09e856f0202 0x27c34c80490012 0x2fe1d387d28093))) (q (q (w 0x162a09ec23704d1 0x19c00d40498092 0x63c0e0434580d6 0x7063f781b30312) (w 0x27c063801b0266 0x6e1a28049013a 0xd4637a80310f99 0xb341058755054d)) (q (w 0x6e427e86e105c2 0x6fc3f783a7073a 0x40438881a50312 0x2d405c84f10d22) (w 0x1241a2801b019e 0x6940ab81c88037 0x21416642e182f2 0xc0437d8248810b)))) (q (q (q (w 0x33c17084f08493 0x12400d80b1012e 0xb8603580ce8037 0x1fb437e4301813a) (w 0x1b8c18080dd0536 0xe3609a81330172 0x37404b815b019d 0x13f602481330602)) (q (w 0xbac1008287091d 0x1a9604f8690850f 0xc0427e80190b1e 0x1ee227ec0490266) (w 0x9a237ec0b10d22 0xbc413f848f08ee 0xa3410082370b3e 0xb341678591073a))) (q (q (w 0x16742ca82df0752 0xe3409a801b036a 0x4040d2401b8092 0x4cc37e801b071b) (w 0x13f40df80c7015a 0x8bc3e0401b8092 0x19ca117c2cf0066 0x199c0e044fd80d6)) (q (w 0x6ca0e0c0b500ce 0x6c27e87ef0f6a 0x1d8c15346738092 0xe7410582cd06d6) (w 0x8bc37081b9074e 0x1ed43f780b902f6 0x1ac180838d0202 0x704339809f0d22)))))) (q (q (q (q (q (w 0x71a339c0490036 0x1c43a547558192 0xb7c0da40718016 0x6c0e082cd00e2) (w 0x12405880cf00de 0x722038c673012e 0x2c403881c18106 0x6e024801b0ce6)) (q (w 0x1a4401882df059d 0x7240dc80b50162 0x12408b81970f6a 0x1c600d856d013e) (w 0x1a410b85690645 0xab4167802b0d22 0xa9c0fb81fb0556 0x6f4067874b0e22))) (q (q (w 0x15b404f81a50092 0x95436e45698036 0xc4c1d2839f05fe 0x6e407380eb03ae) (w 0x74c1a4851284ab 0x6c416f83b9059e 0x6f40c4871104aa 0x135212ac56d034a)) (q (w 0x74c2898277044a 0x6c416f83b9059e 0x15b40d281890e22 0x1c0c12f86fe84ef) (w 0x75c18982ff0dba 0x9dc0dc80e701d6 0x624388869904aa 0xa4c2b681a5037a)))) (q (q (q (w 0x6940de80cf0ad2 0x6c2b68049013e 0x116c34f826e84ab 0x15e42ba81d90ab6) (w 0xe641cf86e90b02 0x1340348497042e 0x804111802b0d22 0x17c12a82cd05a2)) (q (w 0x69c0e581bd019e 0x27c0d280490e96 0x1d5412ac01b0ada 0xa9a12fc04900e2) (w 0x1c443a580b90ee6 0x161213bc56d013e 0x161c2c485790976 0xb4c18e83f3084e))) (q (q (w 0x84413b82cd0cb2 0x1a44117820f0416 0x97c33380b50172 0x1d2c3888699034e) (w 0x27c0d281890092 0x1c412a801b0ada 0x12c015869080e3 0x1a4437a81a4841f)) (q (w 0x83c33380b5037e 0x212108c09f05a2 0x27c10880b102f2 0x153c36283b8810b) (w 0x1d2c08b856d02f2 0x1c4042809f0162 0x846024801b0ada 0x3ac09d823d0dfd))))) (q (q (q (q (w 0xa9c0c486e101ce 0xa41558711034a 0x12c1078691059e 0x21404f8699019e) (w 0x12400d856d00e2 0xdec1ea420f8422 0x6e407681930276 0xee4098846e845f)) (q (w 0xa9c11781af0ed2 0x45c01882cf0556 0x6fc34881a5020a 0x84410780b50172) (w 0x15b404f8071010a 0x9ba00dc01b0092 0xf9421240498502 0x216193859a80e3))) (q (q (w 0x19b2107c26306f9 0x83c213421187b6 0x8b43b6420f884a 0x1dba117c40b081a) (w 0x8bc15182b303ee 0x9561ab83b2847b 0xbba12fc3630781 0x1f0c1a04263846e)) (q (w 0xa06229842c84ef 0x1e42149c3030851 0xb5c28742b3851e 0xb5c28643498b7a) (w 0xb5c23443b38b46 0x404019442d8a12 0x612229c06b0136 0x6341e784978106)))) (q (q (q (w 0x13561c184148977 0x67a289c1f70ed5 0x1a44338454f831a 0xc4411f82fa8ab7) (w 0x67c03d818485f7 0x1e1c1e545698346 0x156a336c28f0f1a 0x27c33380b50162)) (q (w 0x1aee04a86ba8ce7 0x8dc193865d05e1 0x19741d185d88cbb 0x177c22a828f0406) (w 0x170c3dc871f0206 0x38433881e90752 0x1a4c05886fd01b6 0x1bf607a80ad016a))) (q (q (w 0xea42c84703819e 0x71c09987ce8eab 0x7ac1954763838a 0xde0f580368657) (w 0x13923b4c1e90f3d 0xadc3a842c7858e 0x1d4604f87e089cb 0x15b226cc01709b1)) (q (w 0x2841c644fd89fa 0x1c9633e8724871b 0x1e02379c6b50de5 0x3541bb41fd83fa) (w 0x8be35c822e86ef 0x1362372c67d0dc9 0xea405f44d981e6 0x159e0088566817f))))))))) (q (q (q (q (q (q (q (q (w 0x92e02882f70495 0xf5217bc5b30841 0xec21bcc4bd06f2 0x40439d43b1804e) (w 0x1b5602f86d48843 0x15ba3b5c39d0b3d 0x254390476d873a 0x1dbe11b83bc8e43)) (q (w 0x6123c0c18b0341 0x85c167418580fe 0x1f0e01381a28f3f 0x6923e8c103045d) (w 0x6123f0c09502fa 0x61606781a1031a 0x3723e8c7d10345 0x1ac23247ed812a))) (q (q (w 0xd5c36082c08fe7 0xab439b46c18406 0x3da39bc1f703f6 0xd3c1ea47f58892) (w 0x1f9408080da8fef 0x7560ea84268ff3 0x54c377c6ef019d 0x1a620aac09502aa)) (q (w 0x1fee00786710ea2 0x6823fec23706e1 0x65c0e147ff8036 0x200e27681c49003) (w 0xf12197c17b065d 0xcb43bf4805851e 0x20040af432d8722 0x4c00b80e09003)))) (q (q (q (w 0x1362403c337001a 0x5c06d480982e2 0x203615782a29017 0x203e282827f0be9) (w 0xffa1d9c3b30b25 0x2041ec43ff86ae 0x21c04480549023 0xf4a02ac0c50186)) (q (w 0x12dc0c840c58532 0x1d1c1bf44b78dd6 0x1e603c81c886ff 0x5ec373802d0341) (w 0x3f440481a08e8f 0x88c37b402d805a 0x88e16682d10d32 0x83c315878b052d))) (q (q (w 0xf1a3c5c1930def 0xa43e146bf8d7e 0x8a4113840e8f87 0x20563c383c89027) (w 0x205e0bd81710545 0x70a262c4c50685 0x52c315481982f2 0x38c3fa481b8dee)) (q (w 0x13de14784f68feb 0x67a40ec0990341 0x1a043c6481f8206 0x68c07f88089043) (w 0x84420b48238342 0x1e6c207421185da 0x6c440348258816 0xabc39f4827835e))))) (q (q (q (q (w 0x712151c79b0546 0x1d7c397482983a2 0x25404d85088ebf 0x5c00680dc9057) (w 0x63c08b80f3105b 0x154a417c1a50342 0x17b400b8013001a 0x13de19384f68bdb)) (q (w 0x102a393c3550e4d 0x1dbc2d6483187ca 0x16dc2dd85b50b5e 0x5c00684548edf) (w 0xe2a419c61f0026 0x2543fc438b802e 0xcf419c8408906b 0x7a40f986f28673))) (q (q (w 0x5ec1eb41f383d6 0xdc1bd813a87af 0x1c1e076870686f7 0x7ba41bc3c30ad1) (w 0xa0406b41ef84fa 0xa063a5867084fb 0x55c38148398ea2 0x20f61ae840a9077)) (q (w 0xbca41fc0ad019d 0x12f414a484182ca 0x122c10844bd87b2 0x62c36c42118d0a) (w 0x210e1f284268db3 0x21161cf832b06a5 0x211e0c9818f0849 0x1032424c3270795)))) (q (q (q (w 0x1d0c1f8836b045a 0x5d60ba84da87e3 0x136e0c5818f033d 0x15a214fc17d053d) (w 0x151c0e4474381f2 0xa341eb4547838a 0x7740f082c29097 0x14ce0e78532909b)) (q (w 0x103215bc2b7102d 0x1e8c286484f89ca 0x3cc009882c8f47 0x13861f284e0905b) (w 0xe2a401c8030385 0x36c0cf438b8c52 0x1614330857e90a3 0x1912429c5790aea))) (q (q (w 0x103a42ac541039e 0x2024414435d86ba 0xfbc20648578026 0x214606f885090b3) (w 0xd1a40bc8170819 0x5c232485b8406 0x10a200bc013001a 0xc9c366485d84ba)) (q (w 0x1e5c24446cd8406 0x104e33b841290bf 0x16d42dc83ff0b79 0x5e312801687ff) (w 0x1a723c9c1af0f25 0xc43e9486189b2 0x202a431c1a305a2 0x3ce00980f3001a)))))) (q (q (q (q (q (w 0xf9434382c707a5 0x21961f2822e9017 0xbe01782c90429 0x8f635c823d0ad1) (w 0x1f92164c6eb0c29 0x92a2b4c851020a 0x27c3ff424b84ba 0x1d563aa856c8fff)) (q (w 0x19ca3fdc0150ff5 0x1ec32946738572 0x194e0b8875e80f7 0x1c222e7c3170b9d) (w 0x63c3c0470983f2 0xcb6076832c8ebf 0x110a39bc2ab0e6d 0x514417444381aa))) (q (q (w 0x1fee00c87fa8f03 0x1c221f5c3eb0b9d 0x1343f14227844e 0x1c2604d87ec8b9f) (w 0xa9415681fb0d9d 0xd4433946cf8492 0xd4604f80c90172 0xec61d8802b0f99)) (q (w 0x218a3e6c32708a9 0x173a24bc1a1092e 0xc9c33647ed8022 0xdfc1d08246905f) (w 0xd261a485ac90a3 0x219e2d7830d0a59 0xb043c682030c21 0x21ae42685c490d3)))) (q (q (q (w 0x21b630182d70a3d 0x95612a84b907f9 0x115a1fec17901bd 0xb5c28e4007800e) (w 0x19c33944578c02 0x5e40d187f90202 0x1fec04f87ff0036 0x3a43a1486f8572)) (q (w 0x13a627481fe81d3 0x20723a1c31305f1 0x564396481d82f2 0x1fc419783790dce) (w 0x5660f9817b006e 0x7ce0bd865f0e21 0xcbe12282430755 0x2660bc80990cf5))) (q (q (w 0xde60d280830e75 0x197e0bc865f0e95 0x1cbc25e841f05fd 0x7140e4846f00a6) (w 0x74c42b48718e62 0x5ec4384873838e 0x21cc097885690e3 0x21c6008887090af)) (q (w 0x71c0e2817901b9 0x21d6058846690e7 0x21de05a80b108c9 0x21e605987510d21) (w 0x11a243dc0670ccd 0x17d243ec0b1016a 0xaac3cf487f8406 0x21223cfc2a703ee))))) (q (q (q (q (w 0x21fc3194849851e 0x1f4a43fc78d0582 0x443f1479f8f3e 0x1b8c3bd887300a6) (w 0x1e863d088728dc7 0x91600882450fc5 0x149a440c04b0ccd 0x20c3ab452781be)) (q (w 0xae405b88788eaf 0x204603f881090f3 0x220637188810ef5 0x8c20eac77903a9) (w 0xa9c3804883863a 0xec2380c00b0faa 0x4cc0e443b18016 0x5f414e83d88fab))) (q (q (w 0x22161d0846e82fb 0x1f8a443c3cd0481 0x8c23f1c011017a 0x8fc17c40398072) (w 0x7a40f282ca85f3 0xa6c026869083cb 0x21e43e980cf05fe 0x89c145429b813e)) (q (w 0x10060d68400844f 0x1c9223ec0b708f9 0x2d434542f985f2 0x1f8a345c67302f6) (w 0x59425b42438486 0x1c960e786ea8d23 0x13cc2d588410b71 0x13c4420859e8fa7)))) (q (q (q (w 0x56c0e448798b22 0x16e439285be9113 0x210a445c52d0b6e 0x1a423eec3e50fba) (w 0x98c30d4691839e 0x184a446c63f0bf2 0x122c44682ed0592 0xd943ae42c98d0a)) (q (w 0x13a635a84e8911b 0x104e1c1841304c5 0x98a35ac3390e1d 0x122233bc6eb0cee) (w 0x28439c46eb846e 0xf540cc816a8e1f 0x179c1af87d908de 0xf9420483390d0e))) (q (q (w 0x6cc1b9884682d7 0xdce3ec809f0302 0x7d41e984e908dd 0xb742f343d583ee) (w 0x157a33cc67909d3 0xe742b6872f02f6 0x157e3b6839908de 0x193a39cc39d020d)) (q (w 0xc74361855f055a 0x1bcc19286ea8abf 0x137c26e828d094e 0x14b42dc81cf1116) (w 0x193e2d585b70b7e 0x222e36183a7020d 0x16742d284df0b3d 0x56418187ab0eaa))))))) (q (q (q (q (q (q (w 0x11bc379828d0756 0x157c327831b1116 0x14cc2fc431b8606 0xb2c1a687488a67) (w 0xc6c156849f05b2 0xe8c2b742ad8d86 0x1b0c1d181068597 0x1652156c2ad05b3)) (q (w 0x16bc361810702b2 0x1b0c39c4107855a 0xab613f869082b3 0x14b418dc5b909e6) (w 0xd362d585b70b7e 0xae404f868b0ab5 0x104c42a8416893f 0xe343aa859d0b4a))) (q (q (w 0xb3c33a821709ba 0x151c05680c705da 0xb7c35a83db069a 0xfa41d58659051a) (w 0x196416f86b5079e 0x185415684fa818f 0x17ac30d85370c26 0x1b0c181888b018e)) (q (w 0x31e16c8159020e 0xa1a083c6650d8d 0x56616682cf051a 0x28608280a10e21) (w 0x85e1ec873f0cc9 0x5ec41380ff033d 0x72409980dc850f 0x1c6c1b98408859b)))) (q (q (q (w 0xe742b642d98d0e 0xdce1d3856c869b 0x85c1fb80b50ec5 0x85e11183d30e7e) (w 0x85c43c828d097d 0x168c2cc859f06ae 0x15b42cd8237063a 0xdcc237859d0b2a)) (q (w 0xc0c18c8591069a 0x15b210bc58b018e 0x5aa10bc2170746 0x201c430416b85be) (w 0x31c0b58216869b 0xb7c16c85e682d7 0x5ac0c0833707ca 0x1f4a0b5c0c7042e))) (q (q (w 0x15bc1d385b506ae 0x123c21b876d0b72 0x8dc1ea828d05d6 0x6062d585b70b7a) (w 0x21ea10bc3a70add 0x19d4131856f015a 0xf6c10b83ff09a2 0x16f428781ad0302)) (q (w 0x1e0c2a585ab0b6e 0x19e42f3876d0e1e 0x5ac06385b30606 0x1c3c3d441818b5e) (w 0x179c274877d0cc6 0x5f4397833d07ee 0x8dc1fc82ea82fb 0x2843c1849e85b3))))) (q (q (q (q (w 0x5f419b846f09d2 0x6060c0816b018e 0x13e3be804f0cc5 0x127a0c0c2cb0301) (w 0x179c27487830e1e 0x604063817d066e 0x74c3bb417d82d6 0x19e432a85e68303)) (q (w 0x5f40b585b307ca 0xa1c40342cb818e 0x38402781d103a6 0xf5c14e87e90142) (w 0xb1c0d040a187ca 0x11bc0c088270d0e 0x1fa40bd83d70142 0x5ac0be82cb07ca))) (q (q (w 0x1c7c2a440a1818e 0x7a400780150032 0x28605085a903d6 0xe2063c28d0585) (w 0xe604f809b0436 0xec20b5c84f0645 0x64c0d94027804e 0x6bc2a7840c82fb)) (q (w 0x1d8410a83528367 0x1f2c0af421586c2 0xdaa143c133017a 0x59428242cb8fb2) (w 0xec605a87ac86a7 0xd421e7c73304d1 0x5e403c43d58e8e 0xfa6189854680f3)))) (q (q (q (w 0x2ee05d807d0491 0xfde1e5828505e1 0x36a1fcc30d096d 0x68c0d0810102f2) (w 0x104e32d874087ff 0x1d6224fc7c902bd 0x21c40eb42e785ce 0x122c17544b78efa)) (q (w 0x221c17c44bf88fe 0x9aa274c1d70626 0x194c25b454f88e2 0x61c13e455b88de) (w 0xee213ec3cb078a 0x40c07f875f028a 0x157e38887130efa 0x7240bc85cf01bd))) (q (q (w 0x164605c86e3028a 0x1b422ccc1bb0349 0x17e61898719079a 0x92a327c2370091) (w 0x68a125c2790742 0xea42b683d587aa 0x194e04e80b10036 0x19560a081870885)) (q (w 0xf5604e80b107a9 0x9fc3a0849d0279 0x1f2407381088cb3 0xc5434341098f8e) (w 0xa3c17843159016 0x19d63c382c28ccb 0x5a2123c25d048d 0x20b20b4c3a90736)))))) (q (q (q (q (q (w 0x10340c7871d028a 0x19e60e981c684bb 0x1f8a148c29105e1 0x1b92345c13b00a6) (w 0x1dc1bb46c38626 0x19b41b881410042 0x80c24a83470082 0x176c31882f5064e)) (q (w 0x120c36d865b08ee 0xafc23f848b05e2 0x20fa010c237051e 0x1061de854d00be) (w 0x1dc203bc1e50b8d 0xa1417642bf87de 0xbd60b680ad0792 0x215a09cc68b0271))) (q (q (w 0xa3c16143bd816a 0x2c04d873a8d17 0xe6c1ce85748d8f 0x84618682108de7) (w 0x103a1c9c1d30725 0x103a38cc1a30eea 0xa0a0bec40902fa 0x1c6e191842707de)) (q (w 0xd7641e879b06b9 0x1ed4362838909d9 0x1b5c2cd4389908e 0x220c2f344ed8b46) (w 0x6ac02a4733863e 0x6ae18681cf03b2 0x4042ee88770f41 0x7440e980168e73)))) (q (q (q (w 0x68239cc0f90e72 0x18944048017031e 0x40443b462581f2 0xc34147864e8e93) (w 0x16442f986150406 0x33c34d860500be 0x19041d1863910de 0x5142a087490e26)) (q (w 0x18c408085dd0c4a 0x40e39c86450206 0x40c08085dd0f41 0x1fca081c10110ee) (w 0x5140af85418e96 0x1a5c08180170292 0x15043f74591831e 0x1022a0c6970206))) (q (q (w 0x16642a04041846e 0x17741ff81030b22 0xc9c1fb45418d2e 0x18c40568639046e) (w 0xe9c06783a30be6 0x5e4232806b0752 0x1854147869702da 0x21bc30285410ef6)) (q (w 0x69408187110c82 0xb8423243f78206 0x69434b8179037e 0x1f52081c10307ee) (w 0x25404d846510ee 0x40c0cc82e18206 0x1f8c11f84e887ef 0x840a4861508cb))))) (q (q (q (q (w 0x181403382d702be 0x18e404f87e50a42 0xea41d383a30be6 0x190c1fb808f0bba) (w 0x40c0ce817100f2 0x86170817b0c82 0x1e401084d30ff1 0x861fb81030bba)) (q (w 0x177401081330e11 0x177441a40218206 0xb82290c3f70206 0x1852170c103033a) (w 0xf34272866d05f2 0x47c207840b05a6 0xc9c0e38149002e 0x5b40b886390752))) (q (q (w 0xb840cf83a302be 0x1c4c1d386410c62 0x27c43b80670c0a 0x841fb8103011e) (w 0x148409980110012 0x1e3c14784be802f 0x78c1b685d68043 0x153c1da42e183be)) (q (w 0x60c02887e487ef 0x4dc2694051838e 0x7dc1168816897f 0x5c40bd882506d6) (w 0x8b60cc839d074e 0xe8c1d387cd08d5 0x13960bc86b289a7 0x156414786750795)))) (q (q (q (w 0x134c22a82030f5e 0x7a4047816d074e 0x154c3a880df03ce 0x5ec0bc84590752) (w 0x21242f441e789ca 0x17ac2fa85f10bde 0xa94155840c89a7 0x80c34542ab901a)) (q (w 0x179c1c9827089cb 0x21141b0835f001a 0xc641c94521801e 0x79e04d81e68727) (w 0x150630b86c90c25 0x16042bf882f0af1 0xbec2a7c5850aee 0xb8c169801503fe))) (q (q (w 0xaac05a808f02da 0x27c1ce836302f2 0x1ae441281e7072e 0x5ec0cc817106ba) (w 0xadc1dd832285f7 0x5ec41282fb081a 0x153a15bc19902e2 0xbc42283970da2)) (q (w 0x23c0e387150736 0x153a017c2d3013e 0x6ec09b83990dc6 0x102c16983cd005e) (w 0xef40738365111a 0xe7404f80b5056e 0x5e40bd816d0d72 0x240ce8199011e)))))))) (q (q (q (q (q (q (q (w 0x5ac028402f83ce 0x153a028c27900a6 0x5b40bd808f0752 0x54028416b813e) (w 0x103c14187e700d2 0x5ac169857d0ee6 0x240cc817102f6 0x79c1d4809f002a)) (q (w 0x2102028c3a5033a 0x13fc3c680698dda 0x5ae31986110bde 0x21041a083270a01) (w 0x80c24184370cb6 0x20bc2f842b790d2 0x21fa15bc2b70bd6 0x17d430b850500d2))) (q (q (w 0x2102034c16b056e 0x17a427c83270d7e 0x1a430386030c02 0x6a41c2844285f7) (w 0x1b6c0ec83b50ffa 0x13342648439086e 0x13e4193827f078e 0x180c30085e90bf6)) (q (w 0x15020d4c5170c0e 0x17aa1aec3c9051e 0x132c242887f10d2 0x1a0c236436586ba) (w 0x17d430b880f10fe 0x1e321b2c3650c76 0x18cc30886ad102a 0xbec19981a906ca)))) (q (q (q (w 0x58400b87a10396 0xec08581250756 0xb941ed83bd108a 0x102c412871905a6) (w 0xfc00a8009081e 0x1e2201dc6b9016a 0xb4c25a840d098e 0x13fc356816b1082)) (q (w 0x42e31886330bde 0x57c08f83bd0459 0x1ae40f3819d0266 0x21042ba411f8332) (w 0x132421b811f09de 0xd541ed835d0196 0xbc04f80510076 0x23c0cc819d03ce))) (q (q (w 0x5ae0bd816d02e2 0x5ac20682d300d1 0x27c01d83550216 0x1440f38171033a) (w 0x5ec0478199005e 0x5c2c1406982da 0x11b2034c02f00d2 0x1414407884108e2)) (q (w 0x18ec2fa86170c82 0xec1aa810b00d2 0x79c017809f00a2 0x5c40478199033a) (w 0xfe2034c16d02f6 0x15e42c4852904fe 0x15d432584ef0b02 0x4bc0e381cb0b06))))) (q (q (q (q (w 0x8541d383bd09b2 0x2d4195800900d2 0xbc04f80510d72 0x5c40cc819d03ce) (w 0x47c2bb406982f6 0x12d434f826b00be 0x13e411b884104fe 0x180c30285e90bf6)) (q (w 0x14401d835500d2 0x23c0b8817b02da 0x27c017819d0332 0x1c9c1e4403b83ce) (w 0x11fc21b86cb076e 0x15fc10182c30906 0x192c277827f073e 0x15e41d08575051e))) (q (q (w 0xe8c2c185850aee 0x23c0bd816d0076 0xee04f802f0332 0xaac1af86f10da1) (w 0xcbc10a83bd104a 0x6640b881790d72 0xbc00a8009033a 0x1f8c05a82450656)) (q (w 0xec0bd809f0486 0x524274405183ce 0x90c11f8051050e 0x91437185cf0fc6) (w 0x5ec04f80b50076 0x79c004817102f2 0xabc153402f805e 0x14609781508077)))) (q (q (q (w 0x9b2034c2e310b1 0x1b14416410b84fe 0xf441dc411f822e 0x15bc0e881d3037a) (w 0x234103824a82d7 0x200c0a383930852 0x1dcc141856f0386 0x68a0d4c57d0ae6)) (q (w 0xc8c14b84070df2 0xbc41818233084e 0xf2c265849105da 0xc9c0d4816d02e2) (w 0xa3c0b583a10b02 0xe5435986530aee 0x2d4058857909ce 0xa0c2c280ad0172))) (q (q (w 0x15fc2be85730ee6 0x153a0b5c56f074a 0x161c1d081a985ae 0x23c01785770bf2) (w 0x5e41ca80cf0cce 0xe9428581c502da 0x6a20f3c16b0ade 0x15dc1d085870486)) (q (w 0x199c047802f09ce 0x5b40bc8395019e 0x161a0d4c3a50ade 0xb0c3ae84830826) (w 0x864193828f0b06 0x15e41cd82010fce 0xe8412182790b02 0x23c04d84e700a6)))))) (q (q (q (q (q (w 0x15fc2c2856f019e 0x1542103c577074a 0x1ffc0e482070742 0x7440e983b90352) (w 0x142c141816b03ce 0x15cc2be85750ee6 0xe9425b416b8ade 0x1c4c0a280cf09ce)) (q (w 0x1df40bd87ff1052 0x157c32f41a98ade 0x1b4347839509ce 0x5ac2b785750352) (w 0x79e08288848353 0x12f427386b30e22 0x6a405c80b50162 0x15bc0b5817b0ffe))) (q (q (w 0x79c25e416b8aea 0x6a60bd87110ffe 0xc9c1a1811104f9 0x1640ec83a10b02) (w 0x6bc1dc86af027e 0x3d4285870d0b0e 0x6840d281a7022e 0xc342bd856d0a8a)) (q (w 0x44614785290b12 0x5b41e583270f39 0x196c23181b70222 0x123c24684390882) (w 0x15dc14782ed0926 0x16142c4830d0e02 0x1acc29481a90afe 0x2c42bc80b509ce)))) (q (q (q (w 0x15bc2b680ad0172 0x8bc0cf4111874a 0xbc1cd83a5034e 0x94c1ed8587006a) (w 0xbac20b86d30832 0x11fc21f848b0d0a 0x15bc2a2878d090e 0xa3c047857b0ae2)) (q (w 0x65412e41a9861a 0xbc0e281c90a8e 0x6a416982d70b0e 0x15e427785290d5e) (w 0x15f42b783c30486 0x27c2bb850b0b12 0xfe2b684e7007e 0x1cc40a283a50ab5))) (q (q (w 0xfc2c287130efa 0x15b42b7809f09ce 0x5e43af8546807f 0x33c036839510e6) (w 0x15cc2b7803f0e6a 0x15d40b581110ada 0x58c0d5403f8ada 0xea401f405580aa)) (q (w 0x5743a5855280db 0xa4c299411180d6 0x12440a581d905da 0x132c0b085ed0872) (w 0x134c40087ef099a 0x6fc0b881bd051e 0x1c440d285f502da 0x2c42f585530202))))) (q (q (q (q (w 0x44406780ad0172 0xe8c1d383ff034e 0x16ac43785e90b86 0x1a5c0368755007e) (w 0x5ae03685ab007e 0xb5c1ab8465056d 0x5240b6802f0bee 0x1e840e485f309b6)) (q (w 0x170c1d1815f073a 0x1454047886f0bd2 0x17bc05a87130bea 0x1a3c2d58133074e) (w 0x5ac04d80950aa6 0x1f2c036803f0eaa 0x2542a980b50266 0x1b42d5816b0136))) (q (q (w 0x68a036c03f0eaa 0x51403d416b805e 0x201c34441a980f2 0x1c4c0a2811f0357) (w 0x79e0c7811702f6 0x37407081e90e3d 0x1ee331807b040f 0x1f40d4837b0e3d)) (q (w 0x1df203cc01100f2 0x5ec0d081a503ce 0xdc1a781f28353 0x1e40d281a91022) (w 0x1b0a03cc17b0016 0x79e18987050e36 0x72210ac0ed0fd5 0x12cc029824107ea)))) (q (q (q (w 0x2f418982fd05fe 0x5ae0b5819e8433 0x1ac116c09b019d 0x5aa121c0b9047f) (w 0x3f607e824b8362 0x1ea129c71505fd 0x6ac416407b809e 0x97605a88748357)) (q (w 0x15ba135c1fb07d5 0xdd42b742798e2e 0x26600580988507 0x1f12143c31108f9) (w 0x12403641e583ca 0xa4e005865e8093 0x912155c6ab05f1 0x4405d42458172))) (q (q (w 0x2ee19c873c8023 0xe2215bc6c100d9 0x197403642e381da 0xbe605a888085cb) (w 0xfc2088c3a90221 0x2f43f642fb835e 0xcae05883508623 0x11ba088c0670221)) (q (w 0x3ec0af432f86c2 0x744403433380d6 0x2f43ea41d183a6 0xc2c183844686a3) (w 0x18a4050842286c3 0x13621b2c33d0676 0x6b42de43758db2 0x5fc1ec43858a1e))))))) (q (q (q (q (q (q (w 0x53c26c429d853a 0xe2634e88430eca 0xe56421814f0ec9 0xe6e3fe879704dd) (w 0xe8629681cf0b7d 0x9b6136849d0d61 0x103a1d2c70f01c9 0x104c24143b78e0a)) (q (w 0x7ce3a381f28777 0x8a611483bf06d5 0x5aa1dfc1490f31 0x10142d482150696) (w 0x5240388143077e 0xc640a580ef03fe 0xd2e1af87bd062e 0x17541b584f70de5))) (q (q (w 0x172c2ef85d900ee 0x13fa1b5c35503e2 0x10dc318816105e6 0x8dc27b82eb091e) (w 0x179c1b1835500da 0xc0c189834b06d6 0x1c407787bd01ce 0xd8e14781490296)) (q (w 0x101405a87f90b01 0x16dc2128819038e 0x71c2db43bf8b3a 0xd8c1df43cd815a) (w 0x1c41a5836b0286 0xc0c18981490296 0x15021b1c7bd01ce 0xf6c0b6849b0d96)))) (q (q (q (w 0x80c21281c30682 0x1844193806d0b5e 0xc4c0a183630c26 0x1c43de834b06aa) (w 0xc3a1b1c1490296 0x2b40b5826301ea 0x10940e38183080a 0xd5403685bb0406)) (q (w 0x185c31d863300e2 0xd2c0a180ed06c6 0xc4c0a4814b00e2 0x181a0c1c7bd0606) (w 0x3d4262430f88be 0x10140e1816b02da 0x164c212832707b6 0xd542d686010c06))) (q (q (w 0x8940c1830f08be 0x39c1a5836b0bce 0xc5c181814301de 0xc4c0a4814b00e2) (w 0x12fc2b741838f7a 0x50c0c183a310a2 0x5240a580710632 0x18ea0c1c7bd0626)) (q (w 0x896119823706fe 0x9a41ce880f0205 0xbbc24784770506 0x71c0e180ad0332) (w 0x894133840f0b42 0x18cc2dd806d0406 0x185c1818143029a 0x5240a580710626))))) (q (q (q (q (w 0x392112c7bd0306 0x65c422820d077a 0x39c2d088190386 0x1c42ef814301de) (w 0x103c2dd81490296 0x3bc2ef85e7044a 0x52c03881830f7a 0x43c3fa42258292)) (q (w 0x7644208347039a 0x132421c84370cb6 0xd741018327099a 0xe9c0b381030c22) (w 0x91c1bf85790c26 0x740b484fb0bd6 0x5b40cc83bd0d26 0x18342d781c70386))) (q (q (w 0x3bc07381610aae 0xf6c1898143027e 0x52c03887bd084a 0x60c20781a70292) (w 0x16d419385b68207 0xe9c0b4c3a302cf 0xf140b681c30ade 0xdfc1e641cd8792)) (q (w 0xbb41758233046e 0x12340db81cc848f 0x736038806d048e 0xc0c0a18103051e) (w 0x52c3de842507b6 0xa3c17a41038292 0x14b429b81c70386 0xc4c18181430206)))) (q (q (q (w 0x52c3de842507b6 0x50c10a41038292 0x162c0a4814b00e2 0xc5c15082250206) (w 0xc4c0a4814b00e2 0xa141e341038f7a 0x1804301832704c6 0x1b42bb83a70746)) (q (w 0x71c0e180ad02da 0x40c2d685fb0c0e 0xc4c03883030286 0x52c0a4842507b6) (w 0x55413941038f7a 0x5f401c82230f3e 0x88410482050416 0xae403b845f0bce))) (q (q (w 0x39c03881830206 0xc5c0a4814b01de 0xe63de83130632 0x1de10183270e81) (w 0x40e29d85310bcd 0x9020a1c3e50e39 0x5560fa81f7052e 0xca0bec27f0ac9)) (q (w 0x88411580e5032e 0x32414581f11026 0xe9c35940c98646 0x17642ef80410baa) (w 0x1c1400785cb0b8e 0x1b413380c905a6 0x39c01d8723077a 0x1d143bc839301de)))))) (q (q (q (q (w 0xbc0e387bf0722 0x74c21481470386 0x9c438283a48077 0xec33e80bd03ce) (w 0x1de41c980ef07de 0x71c3df83910e8a 0xee0e98429028e 0xe4c04683a90a25)) (q (w 0x10a41c8874502aa 0xfcc191829703a6 0xee07687790076 0x5aa05ec26700d9) (w 0x1c14203800f0d6e 0x2142064c0ef01ce 0xe4c1c78131097e 0x39601d831303a6))) (q (q (w 0x11c382803900a1 0x74c1c980ef002a 0x54c203816a808f 0x11c02e81510072) (w 0x10941d5812b038e 0x74c1c980ed0c56 0xfda023c0bd01ca 0x9fc2358559046e)) (q (w 0x4441a2806b02ca 0x5c3e8880100be 0x1efc0e1802f0756 0x4040ae870280a3) (w 0x446383805d8346 0x4440ce80cd02bd 0x71c0e180510756 0x106c0a58147077a)))) (w 0x3bc07380470702 0x39401d831303a6 0x47817a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(8,8634062628076712550547),(9,1026919682631073931),(11,1080966727188471920),(13,1761465),(16,34760011924706101771714630),(19,1089990971020664967),(22,68915671629080378624761991),(23,1121499123834839191),(26,3122240455364105195389349438561857214248787978),(27,1859759),(28,1139547609419358381),(29,9335142493365686689965),(31,1425486),(32,371416772350995155627658633295),(35,76473487395747337680117933),(36,3394610782213591580686),(39,1094478076094898315),(42,239478371308290460788189974356069433723513996220440582),(44,85837127803408787347546131),(46,842274297670394006),(52,139104932765880),(54,78),(56,1139547611231781052),(59,886401642377635721902182555727),(60,133603213631635),(61,8965964399369407094918),(66,1035927977571737699),(70,13691846830),(76,8486470650642897944723),(80,1094496220117393614),(81,117659959222411),(93,9298280542513307295960),(95,968389380350853254),(98,1099011914909573335),(99,1540347076876484630),(100,5050926651449757205503874235220141),(104,80273610948643),(107,168228769128466),(109,873790146729820294),(110,873792345753075846),(111,873796743799586950),(112,124804368777350),(113,14499591230488700059682),(114,9335142501612023898285),(116,8929061902373466005673),(121,1026919682631073959),(123,161630893957126),(126,1121499123834757255),(129,139103053611036),(131,601709588411321238805166506118),(132,623978908260229533159916683398),(133,12322933991431280402446),(143,68915671633577930871070874),(148,163830185680906),(156,73148646149317538956542123),(157,1053937981860438154),(158,12322906976431257542726),(161,1139547611231617193),(166,16242229475),(172,534855082268526168386226962446),(179,1053968769125081187),(180,1035930180621590627),(181,1121499123901980838),(183,2028466290842674116885172300431366),(186,1139544311555612853),(187,1139544311555645621),(190,1657386792527716369),(192,9335147005211651268781),(194,74055635513298410416554126),(200,13577366650333239574576),(212,1094477526070411414),(213,8965928365623847772328),(217,1121515066753458342),(218,16644513974),(219,3449203),(224,950362337122140307),(230,42041886271053798075155304316649824338),(232,1139535512979595432),(234,1139544860908798132),(237,80273610948675),(242,972895730300936330),(247,992862067351006255389415669826),(249,73450729886136926427529366),(254,9335174029561080512725),(259,73449143448125039587704966),(263,9335151511563211866284),(264,1032515441575152628214060523546),(265,1035945575865450695),(266,9335142475223409205418),(267,1892538),(268,76473708756678423365509259),(269,1035945575865442438),(275,76171514204273410609627340),(276,1049465171041722536),(278,100615649869959),(279,9187577558973266985127),(286,5111783787408652625982233968566452),(287,100617059254407),(289,986391135013691527),(290,8929282597998741119115),(292,8634062630277010899082),(293,1121499123834757286),(294,1053962173398212746),(296,1504253408134668358),(297,9039890995499433820314),(298,36574286196933771584536624),(300,126941195970631135958482956),(301,3039567),(302,102814740168732),(303,9187564045973885362352),(304,133603012305043),(309,1139544312495554773),(310,299615645461855750389538013198),(314,626472622208501129054197973186),(315,35063091988392191936053318),(316,1139514621990125736),(318,7504776309786915115847247598993426),(320,529894860848465752559216279638),(323,14698520715),(324,1085492868750647490),(328,12765664862996902658067),(329,8486344547653704138899),(330,981902380739747986),(331,1117027414004367540),(333,69521352181640139468365958),(334,1094498968694907027),(335,1094498968963309715),(337,9298262528113656627335),(338,1089988771796639890),(339,1089990970819895442),(341,1053963273782313099),(342,37783101309053563033591825),(344,238048294404144),(345,34760011924705551143452694),(346,3449191),(347,36574175471422336863240214),(351,139104932954325),(355,119861331779735),(356,69291121041790809157195973726378098714),(357,8855486620552029077654),(358,58639802135330033620893830),(364,32342160285473544417697806),(365,12322888959833724805134),(368,199027308986435),(369,9335137971623983227054),(370,284758551601751306392154980378),(371,9150652531333597339848),(377,13577312602188029493265),(379,102266662387880),(380,73148092607368896418242694),(381,76473745650164369345388712),(384,118209245298823),(392,8929210537654111821963),(394,5132066197314093011453614564507799),(397,72542411928681953903632413),(405,8929192508411927126171),(406,9335169527061702738093),(407,1121524965713928361),(409,792729753094529159),(412,16711983320),(420,136353804664921),(422,76473745663674068514472104),(424,986391134678147211),(425,133048558297137),(429,13282196226605859799080),(432,122407429003680743806222365),(434,9335083945472898482290),(436,9150666052579047956630),(441,1892534),(442,9335079442970366541992),(443,2435168399753973153798),(444,8929174493463661822102),(445,124806113878154),(446,1080994218401956012),(447,1090000867967975594),(450,16644522041),(452,626472924476817994562544238760),(453,1089970077414260850),(454,968374537145409671),(457,139101979762861),(458,1139547611231649965),(461,264948790447315183715521740814),(464,16912957501),(472,129205167079563),(473,136353804632153),(475,9187523509178924023992),(476,98967724851368),(477,12655011432248984223814),(478,9335079424828693086347),(487,12323415951908559994950),(490,7932942225992777425031),(491,1099011913835569335),(494,120960977551547),(497,921139219441970303187357958226),(499,1121529913046376658),(500,8154447271714434203802),(502,8929215044004330766538),(510,7158178974346951868550),(512,37783396492986990253547545),(522,37783212016548399215509552),(528,73146875099735434166681735),(533,14499438098204019736582),(534,9150242661980829327447),(535,14499591248083033849922),(536,3547409),(537,7302553858654636807934968194465862),(538,2744641),(540,3547457),(541,37782916774058281973399612),(542,3318031),(543,3547417),(544,3547421),(546,3219763),(547,14942313105852063088706),(550,3350823),(551,80273610948709),(553,891813343278465159),(554,1035908187906162790),(555,1035945570160394329),(556,1089951383434608754),(561,3449209),(563,80273610948636),(564,1116972981198831736),(565,1053922586415644778),(566,100949254004974105169363023),(567,15705358563),(568,3023183),(571,3481935),(572,3514703),(576,3449175),(578,3514711),(580,13356005721448725102666),(581,3416411),(584,3514715),(586,284758853980834210783664201807),(587,4908912641489139218137072927146134),(588,3023207),(591,76169300311222052193616014),(595,3383659),(596,3416427),(598,2974043),(604,3088753),(605,134704335896755),(606,8966135553199758000274),(607,129205234262155),(609,1053937976423866443),(618,37783212016547849459695664),(621,103916131229862),(623,309519165923766794971811274812),(624,76473745663672971553325268),(626,103367400792108542871592982),(627,100616992120970),(630,113648177664763679797346360),(638,12215009423),(644,80273610948632),(656,2821383229065592312338221703088757327256666247),(659,5132029044302060292531397067882630),(675,1135009922515615898),(676,100065357152390),(677,102264380407942),(678,284757342233196325944452268058),(681,927821796849270862),(682,963869287847886934),(684,981864992377716826),(689,1089975025887764626),(691,8929066404873044705419),(692,8523269561548874596490),(693,1134987379708313724),(755,1139536064882999490),(767,16980418748),(806,196819561537603),(808,3383655),(810,35365102064323975211974666),(811,36573843430029008950460454),(812,2454451368833296762613055762251793),(813,3481959),(816,103367400792108542938767439),(817,1094478076094898346),(818,12765664862997775466522),(819,118209782169742),(820,124806851911818),(821,34156139369264188121284678),(822,34760233285634986286137366),(823,139104596893867),(824,963850593868234838),(825,968376736503939206),(827,309519165923766794971609792538),(828,1139513521673158810),(829,8486326530506415587462),(831,16980418780),(832,3383639),(834,3416445),(835,1139547611231617208),(838,120409073827982),(840,37783101309053563100700689),(841,102814740168794),(842,96217603424395),(843,102816082477195),(844,14430003350),(846,1139547611231699122),(847,3383631),(848,2842967),(849,34760011924706101771681818),(850,968374534997622918),(851,2941271),(852,8929264583050610270409),(854,8929260079443331440723),(855,16912859197),(856,13208413754460270542886),(857,95667310641286),(858,9187577558973267247304),(859,1035923583082487942),(861,102816686727315),(862,846779546565034131),(866,102816753819802),(867,1089973376687325319),(869,3416435),(870,284758551601733291994249576486),(871,599233709255209296722970951818),(872,120960977617083),(874,10334953487),(875,13872496541113814548536),(877,3481963),(878,76473708765686722736128212),(879,120409074057386),(880,977399329055998120),(882,599233709292125307270466224332),(883,1094477526137757862),(884,16107552817),(885,109412398870107956041179215),(887,824250001341440142),(890,118211594215559),(891,626472622208523650349258932396),(893,120410617782426),(894,6899870505321786163334),(895,1026940026482163906),(897,6899870505321450553478),(898,1121521666105114818),(899,16644513965),(900,873798944500670602),(901,13872496542762007986201),(902,113643639274792352479641625),(904,1094477526070509718),(905,1094477526070542490),(910,136905573990569),(911,1094498968359362743),(912,101167352160403),(913,136903627784342),(914,14020088508102268911645),(916,120409141239986),(917,32342381650910976496189482),(918,134702725243050),(919,1099011914909311159),(920,8966176068551893532811),(921,76473118406817720896602248),(923,131955691249870),(925,8929061901822569136274),(927,118761685926023),(928,13208413754460270772294),(929,139102919475402),(931,1094477526137757831),(933,842273746773524627),(934,136903963369680),(935,16308920494),(936,100615448510550),(937,73450729886136926427529384),(939,116010826260627),(940,15906570445),(941,1121529913046130869),(945,58639839069350577686372486),(946,1139547611231781084),(947,14429831319),(948,116009685147786),(949,12215246960),(950,1974458),(951,4908922549543368172693783256358926),(953,1745070),(957,120409141239978),(958,1094478076094898330),(959,1139544862318100653),(960,68915745411550324989280394),(962,1089990971155439762),(963,3039575),(965,5132063722038993922395282962063532),(968,27808651550416138681237526),(969,1139547609419407541),(970,264950301641537240492568870991),(975,599232500292500697545736077446),(976,58639839069354977142194310),(977,16644489273),(978,1058448728716075162),(979,184172224643120),(983,120410617757883),(984,102816485294234),(985,100067639132328),(987,981904030141407378),(988,102816552280198),(989,36574175471422335722242073),(991,103366643761299),(992,13423288457),(993,101167351849095),(995,138551150141612),(996,138551150141617),(997,6899906535768877908119),(999,873796744135131270),(1002,842270998598467723),(1003,1058470170803388525),(1005,32342566145363964701524006),(1006,9335174031209676865718),(1007,1139547611231699154),(1008,133602945056915),(1010,873799495061913738),(1015,833262149740863630),(1016,1099011912761753775),(1019,1099011915244781735),(1020,7158165463547801387146),(1021,13087727702),(1022,13355924648408021327914),(1023,14429905074),(1025,8633923006042299809964),(1026,13651113095330339184727),(1027,124806650757288),(1028,8412557571359201657000),(1031,1089984367172657233),(1037,626472622208523650349258932401),(1038,968376736571383955),(1039,1040432681274720431),(1040,15237528568874922598422),(1041,69823878640316744065187990),(1043,1121521114201645228),(1044,1139513522210095258),(1045,100615448510488),(1046,1026919682631098536),(1048,1139547611231748280),(1049,1035926881885814886),(1051,6863017558368784269427),(1052,64684431255916228755112022),(1053,6899870507521614725254),(1056,1657386792259280913),(1057,1139547611231649980),(1058,1089998668676251814),(1060,111829881547431942942285874),(1061,1099011912292032595),(1062,188022327369750),(1064,73148720008353628869181578),(1065,846824135369770964982606528599),(1067,76472970648196653763477643),(1069,13208332681419566997542),(1070,1139540461855793340),(1071,12359881541468409315402),(1073,69521167673662056447795350),(1074,76473745663680668939780263),(1075,119859250700381),(1076,846820508149126327687409426454),(1077,188030850195478),(1078,1053959968669909081),(1079,118210050842799),(1084,1657456618093592680),(1085,968374536943911051),(1086,1116995522328051832),(1092,842270998598467727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872345,get4 s1872345 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872345 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c2028c6ff0d51 0x80435981a50046 0x9a418f80b1037e 0x123c02f8477019e) (w 0x8dc13f82eb05b2 0x160c2c084ef039a 0x39c14783bd09ce 0x1b41d3830303a6)) (q (w 0x1c1420d83db01ca 0x179c023835f0726 0xc5c076829701de 0x11c1d385770076) (w 0x83429087068047 0xef42b480df032e 0x8c33781c30f7e 0x11c0e980e701da))) (q (q (w 0xec07785e701ca 0x15e402383a70b0a 0xec02383a70626 0x5400c86b28047) (w 0xe9c0118019801e 0xae43fd4023808e 0x2f402885e6817b 0xe4c07780470046)) (q (w 0x97a011c03b0626 0x6418b85e70512 0xe641ce80c90072 0x8c19683910efe) (w 0x74c1c980ef0076 0x1c438387468033 0x13c03c8147040e 0x660e980190cc6)))) (q (q (q (w 0x141424483250e3d 0x1374146828f094e 0xe74281872509be 0x13cc277886f09f2) (w 0x73c186823709e2 0x93c12b836c8047 0x44c08683428077 0xce40c7834c808f)) (q (w 0x14642186870286 0xd6a038c0850b39 0xe540284079894a 0x72c0b281d880a3) (w 0x1c2c1ed820f09fe 0xeb426b8461035a 0x33c0bc8888810b 0x16d42cd857f0162))) (q (q (w 0x16d42bf869708aa 0x2141ce8630817b 0x2b417884910a3a 0x40438886ad019e) (w 0x184411b886f0c02 0xe8c317806d0486 0x642bf80bd00d6 0x692042c59b0b6a)) (q (w 0x18d40b581b11012 0x16d430f8019010a 0x166c2bf80bd0202 0xc340e78054810b) (w 0x154042863680ab 0xbc424984390882 0x1ab431780ad046e 0x1c441d180cf0c22))))) (q (q (q (q (w 0x74080806b0486 0x187427f853d017a 0x1804036855d0ba6 0x16d42bf851d10de) (w 0xebc1a040558b36 0x20142fe408586da 0xcd4198860d0c4e 0x1d603a8006817b)) (q (w 0x208422d40c9830e 0x37e0058420819b 0x12f4040807d0351 0x119a040c17b0e3e) (w 0x161a072c0950136 0x436294850b0802 0x1ec05a84db0a8d 0x5ec388809b09ce))) (q (q (w 0x212c39541118ade 0x1c4c2a38127032a 0x8dc0bd804f016a 0x2c4083411380da) (w 0x44408281130d66 0x161418683290b02 0xc941d385290ade 0x41e1b9841103d6)) (q (w 0x16140bd87ff0101 0x41c1d381118ade 0x160a083c2e906e6 0xe7c1cc858109be) (w 0x1abc0368577051e 0x41c1d38529061a 0xb7c08641138822 0x1b411b815905a6)))) (q (q (q (w 0x1602086c529061a 0x19cc02f810d073e 0x6c04f81a3020a 0x41c1d3856f0226) (w 0x20ec0e4410786e6 0x12436a8790821b 0x11c0b181d88093 0x6dc011805904fa)) (q (w 0x123421c84410cb6 0x10ec0a08493091e 0x73c186872b05d6 0x8e0368237064e) (w 0x12a415a86eb0865 0x111c23984750946 0x17c16a82d704de 0xc2419380cf0082))) (q (q (w 0x80c1478049060a 0x1bf2023c06d046e 0xaca02cc1a50202 0xa3c01141138406) (w 0xe8c040846b08b2 0x1d4441580d1089e 0x41c17484550cd2 0x8e04d809510de)) (q (w 0x1e840e4819d093d 0x540338133016a 0x8c07241438136 0xbaa011c4110286) (w 0xa3c11b84cb0922 0x19c422c846b1092 0x3960b6817908aa 0x151c0e280f10f01)))))) (q (q (q (q (q (w 0x6a41d180e50392 0x1620a1c86f00da 0x1bf438883a301ca 0x21bc083806d0286) (w 0x39618680230822 0x18ec22e828f0591 0x69c33b81d90c06 0x5841ce81a3002e)) (q (w 0x2b402c81bf02be 0x21bc036826705d2 0x40438881cf061a 0x8c072806b0746) (w 0x39403580cf0822 0x11c28340e58046 0xe8c29f852f0a72 0x21bc29a81a90a86))) (q (q (w 0xf8403a41438a7a 0xb0c1e283cb0086 0x12040db826f0ffa 0x123c24684770db6) (w 0xa3c11b832705e2 0x1c441d185430a7e 0x2b412e801d0202 0x14bc29a82030286)) (q (w 0x1a5c072853d0a4a 0x41c036886f0046 0x1b415684f08047 0xc341d1859d0ed6) (w 0xc6a011c0230a56 0x219c296806d073a 0x16da03ac02305d2 0x8e01180750746)))) (q (q (q (w 0x120406180a50585 0xbb4249848d0882 0x15da03ac28f0d46 0x99c146828f10c6) (w 0x12fc2c040a580da 0x39c2bb81d70d9a 0x3d435b86b30f3e 0xa4c3e1816d02e2)) (q (w 0x33c05281a10346 0x15b4036826705d2 0x2961e1856f0afe 0x1a1409b87d70831) (w 0x8cc11b847f0b02 0x80c14780490586 0x23c3b384e70aee 0x15bc2bf856d00da))) (q (q (w 0x14a418684110d5e 0x41c1e1814d0046 0x1ba43d3810a8187 0x160427783970b06) (w 0x6c2bb8203008e 0x33c052805f034e 0x41c2bf806d0186 0x104435785710af6)) (q (w 0x1c22023c0230a16 0x1c4c0d4846f026e 0x15cc2b685850222 0xba402380a58ade) (w 0x216a023c023020e 0x84407a85770936 0x1d3c38883250ffe 0x1b417485850222))))) (q (q (q (q (w 0x1abc29481070afe 0x11c05a84e7015a 0x8c2b684110ade 0x1b410180748187) (w 0x15dc00d83d481cb 0x2d435980c301ca 0x142c02380ad0162 0x104429486af061a)) (q (w 0x15bc083857f0ada 0x9c33340238046 0x15dc04f80990f3e 0x15bc2b6806d04ce) (w 0xbca013c0a50786 0x1ff42b0404788e2 0x1e8204cc0d501b2 0x11ec21c81d90396))) (q (q (w 0x18cc30381a705b6 0x16841d3886f0d76 0x17d422c880f0162 0x17c037806b00ce) (w 0x177c3d0406f8bbe 0x1162061c5a1045a 0x35634b87030e96 0x3660d682d7056d)) (q (w 0x1c24067835300dd 0x177c2c283510b42 0x8c30b85bb0392 0x1c240d2406f8c92) (w 0x16142d0813301f2 0x5140378829105a 0x177c31481c50392 0x1ac061406f8b76)))) (q (q (q (w 0x177c2c285a10f42 0x1bc2dd81bb0b76 0x1ac03384588187 0x191c06c852281cb) (w 0x3540b5808f020f 0x18cc072822d0fde 0x5e407c8607074e 0xe2c2c285a110de)) (q (w 0x30c0e3818b03a6 0x18ca061c06f0b76 0xe9c047802f020e 0x90c30380e501aa) (w 0x16142d0886f02f2 0x8c30b806f0b76 0x32037c0c30c92 0x57c40d80fd0032))) (q (q (w 0x8c08086490746 0x185c22c80e502e2 0x2e405a85850b42 0x18a403f81bf037a) (w 0x1fe03783ad0b76 0x168422c809b00b1 0x16ec05a80b10b0a 0x1612037c07f00de)) (q (w 0x1be0378641073a 0x1fe09580190429 0x202437b80f90495 0x30e10781c30e5a) (w 0x42a06ac2870ff1 0x3140504047808e 0x83a062c3a9006e 0x7d417340e58f16))))))) (q (q (q (q (q (q (w 0x634107410786fa 0x1862085c8030dee 0xb0c147851905ae 0xcbc3ef41118582) (w 0xc4c17e41439062 0x52e1ec806e828f 0x158a0a6c7130b45 0x71c005814d047e)) (q (w 0x11a40bc85a282a3 0x1e1c424415182a2 0x75c10c86190222 0x674101815f0292) (w 0x1a5c1ce8609011e 0x71c2b3887b00ce 0x18d41d485f70f62 0xe8c31e816d00de))) (q (q (w 0x4460e4814d02a2 0x20e12480830dbd 0x16fa0a4c3110d9d 0xa6403741518046) (w 0x5561e9806e82a7 0x1ba0acc3c3054d 0xf0c152416387ca 0x5ee0bd806e8307)) (q (w 0x1ba0bfc17f00dd 0x1d3c037418b8e3e 0x63e398806e831b 0x1ba0ddc76500dd) (w 0xf0c36e41c38e22 0x79e135806e839b 0x1b920f5c26100dd 0xf0c1f641f18786)))) (q (q (q (w 0x8163a9806e83eb 0x1cea104c3c304e9 0xf0c2b3420d8786 0x2ee1e180ba841f) (w 0x1ba108c69d00dd 0x1d1c03742158fe2 0x88e397806e8443 0x1ba112c66300dd)) (q (w 0xf0c0c2422b8dce 0x8b61e182a2830b 0x1dba118c3d700dd 0x5dc03742418786) (w 0x91e1e1837e82ef 0x1ba125c75b00dd 0xf0c429417582ea 0x8f61e1823c849f))) (q (q (w 0x1ba12bc3c3092d 0xf0c428425d8fee 0x986432806e84bf 0xc42074c3c301d1) (w 0xf0c19542638786 0x9c614f806e84d7 0xde2113c3c3044d 0xf0c3cf42738786)) (q (w 0x9f61e182f884eb 0x1ba050c0a100dd 0x604037404f809e 0xa0e3ee806e8303) (w 0x1b1a122c3c30489 0xf0c42242858786 0xa66389806e852f 0x1b3a09cc3c30271))))) (q (q (q (q (w 0x1384037429f8786 0xa8e3ef806e8543 0x1ba152c31500dd 0x6ac03742a78efa) (w 0x81e103806e8357 0x1ba0d4c1a900dd 0xf0c3c2407b80f6 0xb261f3806e8567)) (q (w 0x1ba16cc38900dd 0x7cc037429d853a 0x2f61e180bc83e7 0x1ba06fc3c301bd) (w 0x204037405180a2 0xb9e3f0806e8103 0x30a03fc3c300fd 0x31403740c38786))) (q (q (w 0x3961e180e4818b 0x1ba085c3c30215 0x53403741438286 0x5261e1814880df) (w 0x16920a6c0950ddd 0x1bfa175c5950046 0x5dc1b280f30726 0x79437a82b305d6)) (q (w 0x24080803101f6 0xea401b800f0016 0xdba018c3010172 0x165411b82f1095a) (w 0xe04093806d0b3a 0x16c08e826502be 0x1bfc0198393007a 0x3c19082dd058a)))) (q (q (q (w 0xe8c004824d015a 0xea41b280a1051a 0x16543d3813c8067 0x72c0b0806d0b3a) (w 0x1d640068429024a 0x1e8c13d828b0726 0x82c01281b506d2 0xb3c14183230402)) (q (w 0x2840bb83650066 0xdc005873702b2 0xe8c1d483a7073a 0x27401883010172) (w 0x9542cf400b80d6 0xccc0b0859b0b46 0x5540df837507b6 0x167a012c67f0296))) (q (q (w 0x165419385a30cb2 0x1b42ce859b09e2 0x16c1328381004a 0xc8433f86ff0726) (w 0x1c8c10082d3063a 0x3c00582d10e7e 0x9341d3839d006e 0xc0405c80090752)) (q (w 0x30a005c09d0746 0x640de81bf0bfe 0x2c0e1838d001f 0xe8c1ce809d0602) (w 0x10240dc400b8062 0x8b43f782cb0dc2 0x70c1c68189037e 0xe9c1ce83010346)))))) (q (q (q (q (q (w 0x2c035809d0062 0xc0405c800b05d6 0x184c011863e8017 0x2d435287b8804b) (w 0x1152018c00b0162 0x70405f4033874e 0xc404b80cf02b6 0x1a942a4403d8016)) (q (w 0xf6005803d00b7 0x1b44084841f0189 0x83c033800b02a6 0x4cc0e381c910f6) (w 0x42204bc031007a 0x4cc0e381c900ce 0x2c018803d10f6 0x27615884c08017))) (q (q (w 0xd5c278887902ca 0x1bc3d1859b0b3e 0xdc00987ef054a 0x541d483a706ca) (w 0x72c04b87b1041e 0x21ec34b8067073a 0x4cc0e3800b03a6 0x36a005c031007a)) (q (w 0xc618086990d2a 0xdbc03682370af1 0x8c2bc403d895e 0x5442d7406f8b12) (w 0x20e0ad8082812f 0xa42003c187000d 0x8dc01040af815e 0x73418183130af2)))) (q (q (q (w 0x1dcc1cf8581020e 0x161c14b82d70402 0x15f40d880ff0246 0x15b41cc8577007e) (w 0x41435940218a16 0x1b1427380b1034a 0x841dc8809077a 0x762010c56d0afa)) (q (w 0x8640e58579019a 0x6b41cf86e90216 0x3fc0b5858705ae 0x23c273850b077a) (w 0x15dc1cc80211046 0x861d3856d0afa 0x199423582370aa5 0xfe05680b10d26))) (q (q (w 0x4e43bd87c70dbd 0xe7c01083a700de 0x2cc05b854a8043 0x2fe189867e8167) (w 0x2e412181d70f41 0xee42d985d1017e 0x3bc07880eb0f66 0x1240568074817f)) (q (w 0x40c21283030396 0xa3c11b862d0cfe 0x146c05f860f0046 0x20cc2aa86230406) (w 0x88c1d3886f0746 0x1b43d983b90b66 0xcec19e81f9066e 0x1d607780f101d6))))) (q (q (q (q (w 0xa540fb82af0d69 0x7fa03ec07d058e 0x1d414440bf80ea 0x31603a87048187) (w 0x32009c0750025 0x1d4104400d80ea 0x36e03a8808819b 0x208a016c0750059)) (q (w 0x1d441640eb80ea 0x3c603a885681df 0x1cca07dc0750779 0x1d4079410380ea) (w 0x41e03a811e81e7 0xeda084c07505b1 0xb40b5407580ea 0x13d2076c0ed035e))) (q (q (w 0x42e2e0826904fe 0x42a08ec3a70ae1 0x1d0425084790752 0x176c0f181df03ba) (w 0xe04170410b873a 0x12242f283130376 0x47e2eb81e303be 0x3dc225843d00c9)) (q (w 0x7741a0834706b2 0x9fc001800103c6 0xad423c826904de 0x170408f84ab095e) (w 0x77408585e10752 0x174c1ce85db03be 0x1962b883a3023a 0x9a2085c39d0ae1)))) (q (q (q (w 0x14413d85e510be 0x77c0ee82df0e9a 0x28408585db03c6 0x175c036806504ce) (w 0x20401b857080a3 0x1462c6806500a2 0x14602883a30ae1 0x1942e480230bc9)) (q (w 0x49604f858c823f 0x7742e983bb1099 0x4742e285e103c6 0x42c2ed808f024a) (w 0xd3c0e1412580a2 0x3cc0e9804e8297 0x52c14e817503b6 0x68408b811f020a))) (q (q (w 0x163409281c302f6 0x11e416983ce8297 0x1d041ab84a10cae 0x774050814b0ba6) (w 0x178403281e303be 0x69c0e180f500a2 0x16340bd81250342 0x14608585db04ce)) (q (w 0x894027801906f5 0x194028808103a2 0x5ec0d08117023e 0x1b42c681250386) (w 0x111406b404f8b4e 0x43c07b83df0892 0xd1c32683c50796 0x120c23f865b0d96)))))))) (q (q (q (q (q (q (q (w 0x171428882d7057a 0x7742e985a710de 0x784002800103c6 0x13c2f085710b1a) (w 0x15c2002c571074e 0x43c07b40518752 0x78c0ee83470c9a 0xebc03c40018002)) (q (w 0x4170810f089a 0x196c36d8269068e 0x9dc1e284c908ee 0x7840f181df03ba) (w 0x1952000c04f03da 0xb841b883cb021e 0x1b6c36583470c9a 0x774241847f0cb6))) (q (q (w 0xc2e681e303be 0xe2eb804f03c2 0x5b402f8059019d 0x132423c83cb04de) (w 0xd541a0865b0942 0xaf404782d30812 0x41ed800310d6 0x21bc2e985c50746)) (q (w 0x78c0ef81dd023a 0xfec2b8804f03c2 0x170400285a70b1a 0x3f4006400180a2) (w 0x160c00b85b88007 0x13cc13f813c800b 0x162c00283a30b6e 0x1b42da82030ade)))) (q (q (q (w 0x2bc0a08376802f 0x18411b84950ffa 0x16dc0b3824100c6 0xae41cb852d09e6) (w 0x122c24186db05d2 0x16d4036866108fe 0x120c23b80170002 0x5e2da806d0cc2)) (q (w 0xd5c20184b91081 0x13e03685bd070a 0x12d432881690681 0x16d42b7806d1082) (w 0x8cc146874280a3 0x76413482bd0742 0x12d421c869f0d02 0x1862d7806d0982))) (q (q (w 0x8cc0ec843504d1 0xafc21481f50396 0xe042df806d0626 0xae403083b50322) (w 0x9fc0b285b50406 0xe8c2db800500da 0x1862b785af0b16 0x57406a80950309)) (q (w 0x1a40ea883703e2 0x1b4133831305f6 0x162c2b783a30b52 0x3541aa807480c7) (w 0x8f41c187210cd6 0x16d42d480630b7e 0x1403684f304fe 0x162c1d181670b6e))))) (q (q (q (q (w 0x13c03081a70ade 0x16d410182b909e6 0x1db400285af00da 0xc200bc58b002e) (w 0x68c02d8275016e 0x6c06f825702e6 0x1b4133809f0ffe 0x15ba018c56f0b16)) (q (w 0x9cc124405b82ba 0x1b413383a300b6 0x37c05980cf0d2a 0x16e202dc58b0ade) (w 0x12d44208061873a 0xd1c207865106aa 0x80c2b780f50336 0x13cc2c5806d0b5a))) (q (q (w 0x2ec113832280c7 0x14401c8355050e 0xe74096800502be 0x13cc03181b305ee) (w 0x32c2a583a302ce 0x99c02d80950136 0x1b42da82030ade 0x16b400b834905a6)) (q (w 0x57a028c58b0062 0x254065854b025a 0x9ba02dc56f0b16 0x5b402f884904b6) (w 0x16c10681a5029a 0x8dc2c58203050a 0xd84228406380da 0x2b402281290092)))) (q (q (q (w 0x18c07a82e50fb6 0xe4296850f05aa 0xa3c16982030b62 0x40368237027e) (w 0xbdc1d185b702ce 0x1442d780970f26 0x16b400b82d30692 0x16d42b7858b0062)) (q (w 0x25c05980ce802f 0x19c080839d04c2 0x5c2d481eb0ff2 0x852018c56f0b16) (w 0x15bc0dc81890326 0x18201cc0170b52 0x23c04f85ad01b2 0x16d42b780390346))) (q (q (w 0xe62de850f0b16 0x194416782010d61 0xb4c1a484b5013e 0x3d41ab804f1082) (w 0x16d403685bd0072 0x162c3b6800509e6 0x2cc34a854a8073 0x65c108809704e2)) (q (w 0xe41d1846f0062 0x162c2b78101002e 0xe841ed84d48063 0x66c130822f0b7e) (w 0x1413f81650062 0x16dc279806d0eda 0x162c00b80390746 0x8a420440318ade)))))) (q (q (q (q (q (w 0xbdc19183db00b6 0x92c0628303082a 0xe8414386910706 0x14b42d480970b7e) (w 0x1db4002827f02ca 0x11bc2db84f300da 0x152c2b780390746 0x5c01882e70136)) (q (w 0xc4c15040458b16 0x79c0ba80498212 0x11bc3b6809f008a 0x162c00b80390746) (w 0x79c02440458ade 0x14604e81908093 0x6bc02485bf0742 0x1140d181a70036))) (q (q (w 0xe8c2db846f0062 0x140b2827f0072 0x1b400b84f30eda 0x15bc1d3856f0b16) (w 0x2fc1b38074802f 0x25c05986fb0592 0x26c1d1846f0286 0x16a40d880e90346)) (q (w 0x15bc2c5801701f2 0xd2415b80048063 0x27c1ce83850b5a 0x5c07c81a3011e) (w 0xe62de856f0b16 0x13c27940458b6a 0xd243b680050093 0x16d401880450036)))) (q (q (q (w 0x16d2018c58b042e 0xd242b783a70092 0x6c00b858b0362 0xe4022c58b000a) (w 0x35406240398eda 0x12ec04f871d00fa 0xe40d1819f0eae 0x5c07c85a90b6a)) (q (w 0x1db4022858b0ade 0x5e2b783a70062 0x4bc0d5819504b9 0x5ec115829901fe) (w 0x1d5c2b480b5054e 0x232018c01703d2 0x60c0fb81fb074e 0x1c32018c7570062))) (q (q (w 0x142c2c38463035a 0x1a34392802f09c6 0x98c2c083030a52 0x1bc2c482450556) (w 0xc40bc856901f6 0x15cc00b802101ce 0x1b7c037402f8aee 0x684273812f01f6)) (q (w 0x5c01080e7005e 0x4bc079402f874e 0x1ec05a81950f96 0x68440f80ff0d66) (w 0x5ec11581eb0442 0x5c018802f0462 0xc61cc8004805f 0xab4018402f805e))))) (q (q (q (q (w 0x14a418182470b02 0x9f41ee84ef029e 0x199c0378589009a 0x4bc135810501f6) (w 0x68c0c6856901ce 0x2c40e87fb01d6 0xbc15c809f0ffe 0x1f1a017c01700da)) (q (w 0xa6c13e80e70626 0x9c01486b30d6e 0x68c0f9826b0cce 0x27c3ff800b103a) (w 0x5c03682670572 0x98c3464027805e 0x9b42c34029802e 0x91c13f841d0816))) (q (q (w 0x1b402f804d09de 0x33c00b84bf026e 0x1b342c08397000a 0x80c0148579051e) (w 0x1b42bf80270aee 0x19ec0b68017016a 0x1ba018c009005e 0xa601380310052)) (q (w 0x13942bc81390dbd 0xc9c1a384a1090a 0x23c0ce83b10b02 0x1adc07381190052) (w 0x15dc10180170012 0x1b4017857f004e 0x1a3400b400981ea 0x97c42e82468053)))) (q (q (q (w 0x1b342c08131071e 0x1bc2bc81d3051e 0x1f0c016816d0052 0x2427386b30342) (w 0x15dc00b806d01ea 0x26017857f004e 0xf2c2bc828d028d 0xe5c2c083271092)) (q (w 0x1b2c268870d0b12 0x14160847f0d02 0x142c06c81ad05ae 0x161c04780b502da) (w 0x5ac0d187e5033e 0x80c2b980170012 0xbc2bf80270aee 0x94c111400980da))) (q (q (w 0x29414c846f00a6 0x1ec07380b5031e 0x8840f982050d66 0x15e2016c02f002e) (w 0x52434640318082 0x5c03682670172 0x26004802c8073 0x5c00480950525)) (q (w 0x5c02e8009805e 0xd1c35384e4805b 0x92410183270b96 0x11543fc846b0316) (w 0x1b413387690ea2 0x3d404d808f0d76 0x5c00487a508de 0x1f54017802d033a))))))) (q (q (q (q (q (q (w 0xb40ce8009002e 0xa3c17285d8808b 0x1fe41d1818b0406 0x19a43b4875108aa) (w 0x11405680b50d26 0x1aec017806d01ea 0xb404d80170012 0xe7406c8004808b)) (q (w 0x21f43a8882b08aa 0x2435d802f016a 0x5ac016809b011e 0x172a024c045002e) (w 0x176412483270cda 0x11541d1842d03d2 0x1b413387cf0ea2 0x26c04780090d76))) (q (q (w 0x5c115816b005a 0x1140cf816d005e 0x126403b404d8092 0x364275851f1082) (w 0x21a2027c06d06ae 0x1f2422d82190d02 0x147422b81ad03b2 0x58400b806d009e)) (q (w 0x274420404f8396 0x145c27c8357035a 0x1d8c0e5804f0c02 0xe740888161000a) (w 0x4cc03383a302be 0x67c024804d002a 0x1b4022816b0456 0x24013802f002e)))) (q (q (q (w 0x26016809b011e 0x20427286a1007d 0x26c33486930746 0x6c0368267011e) (w 0x5c05c80b50012 0x10c0488006802b 0xb0c42483c5003e 0x12040db826f0ffa)) (q (w 0x123c24684770db6 0xfc1478237064e 0x1a4c068850908d6 0x5c05880b504ce) (w 0x1e000806d0406 0x9bc1e280430191 0x8dc19387fd1092 0x4147806d0406))) (q (q (w 0x18f43c98002803f 0x5c012886d0032 0x9616980090036 0x11dc36d81b7003d) (w 0x1994069848f091a 0x1b4101823705ca 0x1f04229401f851e 0xc1c0b7821d0426)) (q (w 0x9404886a30a9a 0x18842b0851f0a7e 0x80c056801b003e 0xcfc1d18007003a) (w 0x1b413380170172 0xd428040278012 0x8e428f853f004a 0xbc405e8235046e))))) (q (q (q (q (w 0x1b6c24586cb0132 0x121c241847f087e 0x69c147802709ca 0xe8c00380ad0036) (w 0x2403680170172 0xe1c12c40258002 0x15c11d82510076 0x1124215842f01c6)) (q (w 0x22c043821f01ee 0xd1c1a081150112 0x196c36d80ab0152 0x120c240843f08ee) (w 0x80c19f8869090e 0x9e000832700da 0x58413f81cf00a1 0x1fc0af80050c36))) (q (q (w 0x3427d81bf073a 0x186407e80ed00b2 0x1ac0d3806d05ae 0x2428c85370202) (w 0x12006c0170172 0x692016c165073a 0x392017c01701b6 0x6401780fd073a)) (q (w 0x7640e581cf0c36 0x240d384fb005a 0xdc2016c0170202 0x10ac11d826f0086) (w 0xd0408780f70892 0x1a7c32884a7068e 0x9c048802d08b6 0x14643098327001a)))) (q (q (q (w 0x942ab860d0a6e 0x69c1d18007003a 0x80c00b80b90012 0x1e000801500da) (w 0x54003817b00b1 0xb5c3dd4007802e 0x209c1718587000a 0x45c2378181100e)) (q (w 0x6c0e1808101ea 0x142c0368203067e 0x3600b806f0012 0x334001c0ed0005) (w 0xd4048816f043a 0x1dcc00c843f09de 0xc2c1838239090e 0x5c351854d0cc2))) (q (q (w 0x15cc0368203034e 0x142c00e85450af6 0x161a00ac0010012 0x5c16b80190006) (w 0x5426140038a16 0x14a400680030a9a 0x139c359806f0af2 0x2d4056806d000e)) (q (w 0x1e00b80b10172 0x15fc03780190041 0x5c05c80090036 0xe9c02a400d800e) (w 0x2d401940158136 0x3400a80170162 0x4142bf400d800e 0x38433481c300b2)))))) (q (q (q (q (q (w 0x1c006817b0102 0x2e405a80090036 0x162003c0170162 0x70c305839d001e) (w 0x17ec08080230746 0x1c2bb86710ea2 0x5c05a80b90162 0x8fc003c0090036)) (q (w 0x1a5c3818280801b 0x6c2bb800d002e 0x664166400f8012 0x1c00b800f012a) (w 0x6c2bb800d0b8e 0x19c41c400f8012 0x5c2bb800d001e 0x72200ac0090036))) (q (q (w 0x3c03383fd000e 0x15dc00680170b8e 0x5200cc0090036 0x15dc007801902ae) (w 0x81a007c0090036 0x5c099800d05ce 0x6611b839a802b 0xc9c10182490ab2)) (q (w 0x374235845503d2 0x3c003806d04ce 0x64036401d824e 0x5941ab80468033) (w 0x2543a5402580da 0x3402f83a7003a 0x5400b81350266 0x243628016803b)))) (q (q (q (w 0x3642344027800e 0x25441584550362 0xe740678005011e 0x74010802701de) (w 0x340958133002a 0x1c004801b002e 0xf7401e4015801e 0x151c1e081030702)) (q (w 0xb043b980c3090a 0x15fc10d83ab0406 0x15cc00d806d04ce 0x160404d808f0d8a) (w 0x33c0cc84e70762 0x142c16b8017000e 0x76200ec00f0012 0x12c4013c4390dd2))) (q (q (w 0x2042bc83250ffa 0x2400d81a700da 0x7140e583b10b02 0xbfa016c007002e) (w 0x841cc802d07d2 0x48c0908587003a 0x14c00981b10236 0x1b142738199025e)) (q (w 0x1c00d8017019e 0x1da009c009024e 0x100c0d484d10ca2 0x1b406c8357011e) (w 0x1c00481a7002e 0x4a00ec00f05ae 0x134436b4013802a 0x93c1cb8681000a))))) (q (q (q (q (w 0x240d3806d04ce 0x13ba016c57f001e 0xe5c0024025804a 0x6c42c38025804a) (w 0x5c00481310772 0x1b4007857f0406 0x1af40a48578805f 0x4ec19381450032)) (q (w 0x2400d82670b02 0x139c0d4805f024e 0x5c00a80130096 0x1b40078203000e) (w 0x4c02f857f005e 0x101414b4019802a 0x374037802b0cde 0x1d2c38381310292))) (q (q (w 0x6c03682670042 0x139c0d485730012 0x5c00a80130096 0x1b1400c4013800e) (w 0x1c00480170026 0x1a3402f80248027 0x6c42c382d7005a 0x80c28582990772)) (q (w 0x1b14036800f0afe 0x1c00981c90332 0x11ea00ac009002e 0x8cc02f826f004e) (w 0x53c1cb8247019e 0x71c0cc81cb002a 0xa6400481a70392 0x80c00380170026)))) (q (q (q (w 0x56036800f0afe 0x3c429380030081 0x99c0a4806f0af2 0x2400d801700da) (w 0x16042b9800f000e 0x5c14c80e7019e 0x5240184003800e 0x6c00b806d04ce)) (q (w 0x160400780070012 0x6c42c382d7019e 0x6940b880030772 0x4c14c800f0e96) (w 0x242858017000e 0x5a001c0150afe 0xe7c0a4400f8392 0x84067867900de))) (q (q (w 0x3c0bc81990006 0xa6400d806d04ce 0x5c00480070026 0x6641d180388007) (w 0x2400d86df02f2 0x1c00b80130532 0x6c406d40158006 0x15ac00e81d30bc6)) (q (w 0x17641d3802308aa 0xff428485590746 0x6641ce8697000a 0x240e481c702f2) (w 0x3400380170026 0x432001c0150006 0xc0cd8197001a 0x1600380170012))))))))) (q (q (q (q (q (w 0x1c00b82790389 0x240018197022e 0x514083400d800a 0x3c006806f0e52) (w 0x1c0018197000a 0x31a001c0170012 0x8cc01487af011e 0x1a0416d826900be)) (q (w 0x9fc0be84b50d3e 0x166c101839d0b3e 0x15b40058593074e 0x160368003002e) (w 0x1a5c346808309f9 0xe8c05c806d04ce 0x1e001856d002e 0xa7c2d183130375))) (q (q (w 0x23c00880a301b2 0xe0c2d2850d000e 0x166c27880050702 0xe742ce859f074e) (w 0x1b413380b90746 0x5c2b6800b0b26 0x21413440058006 0x120c23b865b0db6)) (q (w 0xe742cf807109ca 0x16541d1859d046e 0x141d3859b0406 0x5c2b6800b0b26) (w 0xa8a003c06d0006 0xdc1ce800b00fa 0x5c00282eb074e 0x1432004c0030ada)))) (q (q (q (w 0x242d1800d81b2 0x167c1d3859b000e 0x15b40058593073a 0x167a003c0170006) (w 0x2c2c985a3001a 0x2600180170ada 0xc2b6859b073a 0x36001856d074e)) (q (w 0x7f2007c00306e5 0xa8c150817f0f6e 0xe8c1ce846f042a 0x163c0068163001e) (w 0x14175856d0016 0x133a006c0170006 0xf8c134825103de 0x11fc15484770d96))) (q (q (w 0x80c27280410906 0x8dc2cd80710226 0xe742ce859f074e 0x10442cb806d0746) (w 0x34147800705d6 0x5c2b6800b0b26 0x400180050b2a 0xe9c2cd400187f6)) (q (w 0x15b4000839d0012 0x2c1d940018006 0x1e00b80030ada 0x1e8c27684b910f1) (w 0x167c1d3859b06ae 0x15b40368267073a 0x1e00380030b46 0x166c02081e70541))))) (q (q (q (w 0xe742ce8037074e 0x2c2c9806d0746 0x1417585950ada 0x404780170006) (w 0x10c40394009800e 0x11b43ca80c108f6 0x29c13f8165003e 0x143429584f10126)) (q (w 0x164c15d859500da 0x167c1d1859d0002 0xe9c0fe82a10b36 0xdc00482d3073a) (w 0x2c003800505d6 0xb80030ada 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h79 h80 h95 h112 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s1872345 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1746,(R (R Z3094 u59 59) u64 64),Z4118⟩,⟨(R u65 Z450 65),(R u112 Z2039 112),Z3719,(R u65 Z450 65)⟩,⟨Z960,(R (R Z2328 u111 111) u125 125),(R Z3913 u72 72),Z960⟩,⟨Z1282,Z2753,(R Z4029 u23 23),Z1282⟩⟩,⟨⟨(R u1 Z100 1),(R u98 Z1826 98),Z3223,Z4143⟩,⟨Z558,Z2111,Z3791,Z558⟩,⟨(R u82 Z1010 82),(R u112 (R u80 Z2479 80) 112),(R Z3936 u76 76),(R u82 Z1010 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2846 119) 127),(R Z4047 u27 27),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z205 1),Z1892,Z3439,Z4162⟩,⟨Z680,(R (R Z2195 u47 47) u59 59),Z3832,Z680⟩,⟨(R u18 Z1083 18),(R (R Z2615 u55 55) u59 59),(R Z3957 u78 78),(R u18 Z1083 18)⟩,⟨(R Z1494 u95 95),(R Z2911 u128 128),Z4079,(R Z1494 u95 95)⟩⟩,⟨⟨Z304,(R u98 Z1943 98),Z3618,Z304⟩,⟨(R u82 (R u65 Z866 65) 82),Z2257,Z3875,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,Z2682,Z4007,Z1182⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2972,Z4099,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1780,(R (R Z3118 u123 123) u128 128),Z4122⟩,⟨Z471,(R u112 Z2054 112),Z3733,Z471⟩,⟨Z967,Z2337,(R Z3921 u76 76),Z967⟩,⟨(R u82 Z1316 82),Z2781,(R Z4033 u23 23),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1837 98),(R (R Z3227 u125 125) u128 128),Z4148⟩,⟨(R Z588 u16 16),(R u34 Z2128 34),Z3803,(R Z588 u16 16)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2525,(R (R Z3943 u23 23) u78 78),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u32 Z1406 32),(R u127 (R u119 Z2852 119) 127),(R Z4052 u29 29),(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1901,Z3500,Z4166⟩,⟨(R u80 (R u79 Z752 79) 80),Z2205,Z3839,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1113 82),(R u119 Z2626 119),(R Z3984 u27 27),(R u82 Z1113 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z4083,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1979 u47 47) u55 55),Z3633,(R u79 Z341 79)⟩,⟨(R u82 Z907 82),Z2276,Z3881,(R u82 Z907 82)⟩,⟨(R (R Z1232 u72 72) u96 96),Z2694,Z4014,(R (R Z1232 u72 72) u96 96)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2995,Z4103,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1792,Z3177,Z4127⟩,⟨Z516,Z2083,Z3739,Z516⟩,⟨(R u18 Z983 18),(R u112 Z2357 112),(R Z3926 u76 76),(R u18 Z983 18)⟩,⟨(R u82 Z1328 82),Z2794,(R Z4038 u27 27),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1850,Z3325,Z4154⟩,⟨(R u79 Z656 79),(R u98 Z2154 98),Z3809,(R u79 Z656 79)⟩,⟨Z1058,(R u34 (R u18 Z2551 18) 34),(R Z3948 u78 78),Z1058⟩,⟨Z1429,(R (R Z2880 u55 55) u64 64),(R Z4057 u29 29),Z1429⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1910 34),Z3524,(R u65 Z238 65)⟩,⟨Z830,(R (R Z2222 u111 111) u123 123),Z3858,Z830⟩,⟨Z1126,(R u119 Z2639 119),Z3992,Z1126⟩,⟨Z1533,Z2958,Z4090,Z1533⟩⟩,⟨⟨(R Z349 u72 72),(R u119 Z1987 119),Z3680,(R Z349 u72 72)⟩,⟨(R u82 Z914 82),(R (R Z2302 u47 47) u61 61),(R (R Z3901 u27 27) u72 72),(R u82 Z914 82)⟩,⟨Z1262,(R (R Z2726 u55 55) u61 61),(R Z4020 u23 23),Z1262⟩,⟨(R u98 Z1730 98),Z3004,Z4109,(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1796,(R (R Z3201 u61 61) u64 64),Z4131⟩,⟨Z554,Z2102,Z3784,Z554⟩,⟨(R u82 Z1000 82),(R u112 Z2369 112),(R Z3930 u76 76),(R u82 Z1000 82)⟩,⟨Z1370,(R u127 (R u119 Z2837 119) 127),(R Z4043 u27 27),Z1370⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1867,Z3339,Z4158⟩,⟨(R u79 Z660 79),Z2170,Z3828,(R u79 Z660 79)⟩,⟨Z1071,(R u98 (R u82 Z2583 82) 98),(R Z3953 u78 78),Z1071⟩,⟨(R (R Z1446 u76 76) u96 96),(R u119 Z2888 119),(R Z4061 u29 29),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z261,Z1929,Z3613,Z261⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2250 112),Z3866,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1168 119),Z2654,Z3998,(R u119 Z1168 119)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z2964 u123 123) u125 125),Z4094,(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2006 u111 111),Z3686,(R u65 Z443 65)⟩,⟨Z948,(R (R Z2323 u111 111) u125 125),(R Z3907 u72 72),Z948⟩,⟨Z1273,(R u119 Z2738 119),(R Z4024 u23 23),Z1273⟩,⟨(R u98 Z1737 98),Z3017,Z4113,(R u98 Z1737 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1763,(R (R Z3096 u59 59) u64 64),Z4119⟩,⟨(R u65 Z452 65),(R u112 Z2042 112),Z3721,(R u65 Z452 65)⟩,⟨Z961,Z2329,(R Z3914 u72 72),Z961⟩,⟨Z1285,Z2755,(R Z4030 u23 23),Z1285⟩⟩,⟨⟨(R u65 Z117 65),(R u98 Z1827 98),(R (R Z3224 u125 125) u128 128),Z4144⟩,⟨(R Z562 u76 76),Z2112,Z3799,(R Z562 u76 76)⟩,⟨(R u82 Z1011 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3937 u76 76),(R u82 Z1011 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2847 119) 127),(R Z4048 u27 27),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z206 1),Z1893,Z3458,Z4163⟩,⟨(R Z694 u16 16),(R (R Z2196 u47 47) u59 59),Z3833,(R Z694 u16 16)⟩,⟨(R u82 Z1103 82),(R (R Z2616 u55 55) u59 59),(R Z3958 u78 78),(R u82 Z1103 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2912,Z4080,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z307,(R u98 Z1948 98),Z3619,Z307⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2261 112),Z3876,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1199 32),Z2690,Z4008,(R u32 Z1199 32)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2991,Z4100,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1781,(R (R Z3119 u123 123) u128 128),Z4123⟩,⟨Z472,(R Z2060 u72 72),Z3735,Z472⟩,⟨Z970,Z2338,(R (R Z3922 u23 23) u76 76),Z970⟩,⟨(R u82 Z1319 82),Z2782,(R (R Z4034 u27 27) u29 29),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1838 98),Z3317,Z4150⟩,⟨(R Z590 u16 16),(R u98 Z2145 98),Z3805,(R Z590 u16 16)⟩,⟨Z1051,Z2537,(R (R Z3944 u27 27) u78 78),Z1051⟩,⟨(R u32 Z1411 32),(R u119 Z2855 119),(R Z4053 u29 29),(R u32 Z1411 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1903,Z3505,(R u65 Z232 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2217 u111 111) u123 123),Z3840,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1115 82),(R u119 Z2627 119),(R Z3986 u29 29),(R u82 Z1115 82)⟩,⟨Z1500,(R (R Z2938 u59 59) u61 61),Z4084,Z1500⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1982 u47 47) u55 55),Z3637,(R u79 Z343 79)⟩,⟨(R u82 Z909 82),(R (R Z2297 u47 47) u61 61),(R (R Z3895 u72 72) u76 76),(R u82 Z909 82)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2696,Z4016,(R (R Z1233 u72 72) u96 96)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2997,Z4104,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1793,(R (R Z3198 u61 61) u64 64),Z4128⟩,⟨Z521,Z2091,Z3741,Z521⟩,⟨(R u18 Z985 18),(R u112 Z2358 112),(R Z3927 u76 76),(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),Z2799,(R Z4039 u27 27),(R u82 Z1329 82)⟩⟩,⟨⟨Z139,Z1852,Z3331,Z4155⟩,⟨(R u79 Z657 79),(R u98 Z2157 98),Z3823,(R u79 Z657 79)⟩,⟨Z1063,(R u34 (R u18 Z2557 18) 34),(R Z3949 u78 78),Z1063⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z2881 u55 55) u64 64),(R Z4058 u29 29),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1911 34),Z3553,(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2223,Z3860,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u119 Z1162 119),(R Z2644 u123 123),Z3994,(R u119 Z1162 119)⟩,⟨Z1535,(R (R Z2959 u123 123) u125 125),Z4091,Z1535⟩⟩,⟨⟨(R Z379 u16 16),(R u119 Z1990 119),Z3682,(R Z379 u16 16)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2307,(R (R Z3902 u29 29) u72 72),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1264,(R u119 Z2727 119),(R Z4021 u23 23),Z1264⟩,⟨(R u98 Z1732 98),Z3013,Z4110,(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1798,Z3220,Z4132⟩,⟨(R u79 Z555 79),Z2103,Z3786,(R u79 Z555 79)⟩,⟨(R u82 Z1007 82),(R Z2380 u78 78),(R Z3933 u76 76),(R u82 Z1007 82)⟩,⟨Z1375,(R u127 (R u119 Z2840 119) 127),(R Z4044 u27 27),Z1375⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z1868,Z3341,Z4159⟩,⟨Z663,Z2174,Z3829,Z663⟩,⟨Z1072,(R u98 (R u82 Z2586 82) 98),(R Z3954 u78 78),Z1072⟩,⟨Z1478,(R u119 Z2891 119),(R Z4062 u29 29),Z1478⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u98 Z1932 98),Z3614,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2252,Z3868,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1171 119),Z2673,Z4003,(R u119 Z1171 119)⟩,⟨Z1659,Z2965,Z4095,Z1659⟩⟩,⟨⟨(R u65 Z446 65),Z2011,Z3688,(R u65 Z446 65)⟩,⟨Z949,(R Z2324 u111 111),(R Z3908 u72 72),Z949⟩,⟨Z1274,(R u119 Z2739 119),(R Z4026 u23 23),Z1274⟩,⟨(R u98 Z1739 98),Z3071,Z4114,(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1777,Z3112,Z4120⟩,⟨Z455,(R u112 Z2045 112),Z3722,Z455⟩,⟨Z963,Z2335,(R Z3915 u72 72),Z963⟩,⟨Z1286,Z2757,(R Z4031 u23 23),Z1286⟩⟩,⟨⟨(R u65 Z118 65),(R u98 Z1828 98),(R (R Z3225 u125 125) u128 128),Z4146⟩,⟨Z569,Z2114,Z3800,Z569⟩,⟨Z1021,Z2488,(R Z3941 u78 78),Z1021⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2849 119) 127),(R Z4049 u27 27),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z211 1),Z1898,Z3488,Z4164⟩,⟨(R Z695 u16 16),Z2198,Z3835,(R Z695 u16 16)⟩,⟨(R u82 Z1107 82),(R (R Z2619 u55 55) u59 59),(R Z3981 u23 23),(R u82 Z1107 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z4081,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1955,Z3620,(R (R Z321 u15 15) u23 23)⟩,⟨(R u82 Z902 82),(R u112 Z2266 112),Z3877,(R u82 Z902 82)⟩,⟨(R u32 Z1202 32),Z2691,Z4010,(R u32 Z1202 32)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2992,Z4101,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1782,(R (R Z3120 u123 123) u128 128),Z4125⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z2064,Z3737,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z972 18),Z2339,(R (R Z3923 u27 27) u76 76),(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),Z2787,(R Z4036 u27 27),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1839 98),Z3319,Z4152⟩,⟨Z618,(R u98 Z2148 98),Z3806,Z618⟩,⟨Z1052,Z2538,(R (R Z3945 u29 29) u78 78),Z1052⟩,⟨(R u32 Z1413 32),Z2859,(R Z4054 u29 29),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z233 65),Z1904,Z3506,(R u65 Z233 65)⟩,⟨(R u79 Z761 79),(R (R Z2219 u111 111) u123 123),Z3841,(R u79 Z761 79)⟩,⟨(R u82 Z1119 82),(R u119 Z2632 119),Z3990,(R u82 Z1119 82)⟩,⟨(R u32 Z1512 32),Z2946,Z4087,(R u32 Z1512 32)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1983 u47 47) u55 55),Z3639,(R u79 Z344 79)⟩,⟨(R u82 Z910 82),(R (R Z2299 u47 47) u61 61),(R Z3899 u72 72),(R u82 Z910 82)⟩,⟨Z1235,(R (R Z2721 u55 55) u61 61),(R (R Z4017 u23 23) u27 27),Z1235⟩,⟨(R u34 Z1714 34),Z2998,Z4107,(R u34 Z1714 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1794,(R (R Z3199 u61 61) u64 64),Z4129⟩,⟨(R u79 Z550 79),Z2093,Z3756,(R u79 Z550 79)⟩,⟨(R u18 Z986 18),Z2363,(R Z3928 u76 76),(R u18 Z986 18)⟩,⟨(R u82 Z1332 82),Z2802,(R Z4040 u27 27),(R u82 Z1332 82)⟩⟩,⟨⟨Z146,Z1854,Z3333,Z4156⟩,⟨(R u79 Z658 79),(R u98 Z2158 98),Z3826,(R u79 Z658 79)⟩,⟨Z1064,(R u34 (R u18 Z2561 18) 34),(R Z3950 u78 78),Z1064⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z2883 u55 55) u64 64),(R Z4059 u29 29),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨Z249,(R u34 Z1916 34),Z3555,Z249⟩,⟨(R u18 (R u1 Z836 1) 18),Z2232,Z3861,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u119 Z1165 119),Z2647,Z3996,(R u119 Z1165 119)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z2960 u123 123) u125 125),Z4092,(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u119 Z1996 119),Z3683,(R u1 Z420 1)⟩,⟨Z917,Z2309,(R Z3904 u72 72),Z917⟩,⟨Z1265,(R u119 Z2729 119),(R Z4022 u23 23),Z1265⟩,⟨(R u98 Z1735 98),Z3015,Z4111,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨Z88,Z1799,Z3221,Z4141⟩,⟨(R u79 Z556 79),Z2106,Z3787,(R u79 Z556 79)⟩,⟨(R u82 Z1008 82),(R u112 (R u80 Z2474 80) 112),(R Z3934 u76 76),(R u82 Z1008 82)⟩,⟨Z1381,(R u127 (R u119 Z2841 119) 127),(R Z4045 u27 27),Z1381⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1886,Z3388,Z4160⟩,⟨Z664,(R (R Z2191 u47 47) u59 59),Z3830,Z664⟩,⟨Z1074,(R u98 (R u82 Z2587 82) 98),(R Z3955 u78 78),Z1074⟩,⟨Z1479,Z2897,(R Z4063 u29 29),Z1479⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u98 Z1936 98),Z3615,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2254 112),Z3873,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u119 Z1174 119),Z2678,Z4005,(R u119 Z1174 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2966,Z4096,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2017,Z3716,(R u65 Z447 65)⟩,⟨Z951,(R (R Z2325 u111 111) u125 125),(R Z3911 u72 72),Z951⟩,⟨Z1277,(R u119 Z2742 119),(R Z4027 u23 23),Z1277⟩,⟨(R u98 Z1742 98),(R (R Z3092 u59 59) u64 64),Z4116,(R u98 Z1742 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1779,Z3113,Z4121⟩,⟨Z460,(R u112 Z2051 112),Z3724,Z460⟩,⟨Z966,Z2336,(R (R Z3918 u76 76) u78 78),Z966⟩,⟨(R u18 Z1297 18),Z2763,(R Z4032 u23 23),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u98 Z1836 98),(R (R Z3226 u125 125) u128 128),Z4147⟩,⟨Z574,Z2115,Z3801,Z574⟩,⟨Z1023,Z2499,(R Z3942 u78 78),Z1023⟩,⟨Z1394,(R u127 (R u119 Z2850 119) 127),(R Z4051 u29 29),Z1394⟩⟩,⟨⟨(R u65 Z225 65),Z1900,Z3489,Z4165⟩,⟨(R u80 (R u79 Z751 79) 80),Z2200,Z3837,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1109 82),(R (R Z2620 u55 55) u59 59),(R Z3982 u23 23),(R u82 Z1109 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),Z4082,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z340 79),Z1958,Z3632,(R u79 Z340 79)⟩,⟨(R u82 Z906 82),(R Z2273 u76 76),Z3879,(R u82 Z906 82)⟩,⟨Z1212,Z2693,Z4012,Z1212⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2994,Z4102,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1790,(R (R Z3122 u123 123) u128 128),Z4126⟩,⟨Z512,Z2076,Z3738,Z512⟩,⟨(R u18 Z974 18),(R u112 Z2356 112),(R (R Z3924 u29 29) u76 76),(R u18 Z974 18)⟩,⟨(R u82 Z1325 82),Z2788,(R Z4037 u27 27),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1840 98),Z3323,Z4153⟩,⟨Z625,(R u98 Z2151 98),Z3808,Z625⟩,⟨Z1057,Z2539,(R Z3947 u78 78),Z1057⟩,⟨Z1424,Z2871,(R Z4055 u29 29),Z1424⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1906 34),Z3517,(R u65 Z237 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2221 u111 111) u123 123),Z3847,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R u119 Z2633 119),Z3991,(R u82 Z1120 82)⟩,⟨(R u32 Z1516 32),Z2948,Z4089,(R u32 Z1516 32)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1984 u47 47) u55 55),Z3674,(R u79 Z346 79)⟩,⟨(R u82 Z912 82),(R (R Z2300 u47 47) u61 61),(R (R Z3900 u23 23) u72 72),(R u82 Z912 82)⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z2724 u55 55) u61 61),(R (R Z4018 u23 23) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3003,Z4108,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1795,(R (R Z3200 u61 61) u64 64),Z4130⟩,⟨(R u79 Z551 79),Z2096,Z3763,(R u79 Z551 79)⟩,⟨(R u82 Z998 82),(R u112 Z2367 112),(R Z3929 u76 76),(R u82 Z998 82)⟩,⟨Z1369,(R u127 (R u119 Z2834 119) 127),(R Z4042 u27 27),Z1369⟩⟩,⟨⟨Z159,Z1866,Z3335,Z4157⟩,⟨(R u79 Z659 79),(R u98 Z2160 98),Z3827,(R u79 Z659 79)⟩,⟨Z1069,(R u98 (R u82 Z2577 82) 98),(R Z3951 u78 78),Z1069⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z2884 u55 55) u64 64),(R Z4060 u29 29),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨Z255,(R u34 Z1917 34),Z3559,Z255⟩,⟨(R u18 (R u1 Z838 1) 18),Z2233,Z3863,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1167,Z2652,Z3997,Z1167⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z2961 u123 123) u125 125),Z4093,(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u119 Z2003 119),Z3684,(R u1 Z423 1)⟩,⟨(R (R Z938 u23 23) u27 27),Z2311,(R Z3905 u72 72),(R (R Z938 u23 23) u27 27)⟩,⟨Z1268,(R u119 Z2730 119),(R Z4023 u23 23),Z1268⟩,⟨(R u98 Z1736 98),Z3016,Z4112,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1815 34),Z3222,Z4142⟩,⟨(R u79 Z557 79),Z2109,Z3789,(R u79 Z557 79)⟩,⟨(R u82 Z1009 82),(R u112 (R u80 Z2476 80) 112),(R Z3935 u76 76),(R u82 Z1009 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2843 119) 127),(R Z4046 u27 27),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z194,Z1887,Z3399,Z4161⟩,⟨(R Z669 u78 78),(R (R Z2193 u47 47) u59 59),Z3831,(R Z669 u78 78)⟩,⟨Z1076,Z2594,(R Z3956 u78 78),Z1076⟩,⟨Z1490,Z2904,(R Z4064 u29 29),Z1490⟩⟩,⟨⟨Z300,(R u98 Z1937 98),Z3616,Z300⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2255 112),Z3874,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1176 u95 95),Z2681,Z4006,(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2969,Z4098,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z449 65),Z2021,Z3718,(R u65 Z449 65)⟩,⟨Z952,(R (R Z2326 u111 111) u125 125),(R Z3912 u72 72),Z952⟩,⟨Z1280,(R Z2751 u125 125),(R Z4028 u23 23),Z1280⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R Z3093 u59 59) u64 64),Z4117,(R u98 (R Z1745 u66 66) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
