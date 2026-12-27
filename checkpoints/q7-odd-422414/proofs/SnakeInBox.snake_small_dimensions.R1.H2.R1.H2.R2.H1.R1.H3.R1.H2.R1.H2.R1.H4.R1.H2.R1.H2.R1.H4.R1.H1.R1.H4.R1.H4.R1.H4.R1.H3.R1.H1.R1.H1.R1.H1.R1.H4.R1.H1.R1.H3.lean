import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1302394 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 26941189365777) (lf 123709622493337) (lf 3440987)) (node (lf 7600770206283894702214) (lf 1414163272303001626) (lf 63229100089443) (lf 119856431841296)) (node (lf 102815008776331) (lf 109964519030918) (lf 132506990543024) (lf 13825761358)) (node (lf 10846892702916925472774) (lf 62128917192781) (lf 3244315) (lf 13825359950))) (node (node (lf 4765048839) (lf 16174686377) (lf 120410617757850) (lf 3359083)) (node (lf 12013707411) (lf 68723570810909) (lf 7584161895) (lf 113259898847256)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 134705476960436) (lf 11677491246)) (node (lf 11879653513) (lf 132506252353681) (lf 3359023) (lf 14630666330))) (node (node (lf 10403045515) (lf 12416622771) (lf 139103322218715) (lf 3424627)) (node (lf 47830433718279) (lf 1548473) (lf 129758144315562) (lf 113260167282716)) (node (lf 1302673) (lf 5436448843) (lf 139104664527037) (lf 12482953274)) (node (lf 6862972516324592599178) (lf 5973385299) (lf 3350935) (lf 16107044966))) (node (node (lf 25840603766799) (lf 1466535) (lf 6376087631) (lf 3359103)) (node (lf 17044376608779) (lf 1679561) (lf 139104396091565) (lf 113260301500446)) (node (lf 1466531) (lf 12322848423588720623630) (lf 3195139) (lf 1876163)) (node (lf 26941189349415) (lf 47834326425623) (lf 3440975) (lf 26941189349415)))) (node (node (node (lf 1597575) (lf 62125695672337) (lf 1794139) (lf 3318163)) (node (lf 10035244958226898321416) (lf 103916399648923) (lf 958565) (lf 128652524994576)) (node (lf 120409073868939) (lf 99135754527527676485877768) (lf 64329148424243) (lf 14631067738)) (node (lf 11745419399) (lf 53331750363153) (lf 3408159) (lf 827478))) (node (node (lf 13355835527) (lf 1466419) (lf 68725987057755) (lf 3539307)) (node (lf 14161207443) (lf 16980091067) (lf 7584161833) (lf 10201374744)) (node (lf 1288081172555055126) (lf 58829979607051) (lf 8657903705) (lf 119858445107246)) (node (lf 8560118009301034123400) (lf 1728595) (lf 3506479) (lf 15033221216))) (node (node (lf 13624369291) (lf 12685090997) (lf 139103053766813) (lf 3375481)) (node (lf 10268893319) (lf 581699) (lf 62129722712109) (lf 15369207836)) (node (lf 1286289) (lf 7315529805) (lf 139104597278908) (lf 12483084346)) (node (lf 8633913991695749628042) (lf 14564368595) (lf 3227973) (lf 15704408170))) (node (node (lf 25840603750407) (lf 1515577) (lf 6375989279) (lf 3473791)) (node (lf 32437539397643) (lf 1876181) (lf 9298240007367613317292) (lf 10604027934)) (node (lf 1384611) (lf 114912858300559) (lf 3326211) (lf 16107044931)) (node (lf 1360113478899417102) (lf 12617996332616565440534) (lf 3162451) (lf 1360113478899417102)))) (node (node (node (lf 1335443) (lf 11879702697) (lf 12765570287955624935450) (lf 3473761)) (node (lf 11879456911) (lf 103366643826858) (lf 2007269) (lf 85772107743256)) (node (lf 8043618172539944263818) (lf 13490512009) (lf 1666395641519685682) (lf 1335398)) (node (lf 2751782921) (lf 132505178595533) (lf 3522847) (lf 16107044950))) (node (node (lf 7305658333200028598407) (lf 12148170899) (lf 53332555767837) (lf 3408241)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 59930565173323) (lf 131951596797976)) (node (lf 10671579287) (lf 129207314784459) (lf 1693423835615526968) (lf 11677777966)) (node (lf 90068884532266470469812234) (lf 50033618214931) (lf 3211577) (lf 138553498501216))) (node (node (lf 24740957921293) (lf 9002857885867424759956) (lf 8265136760400524181660) (lf 3473785)) (node (lf 1253401) (lf 1630403) (lf 68727060930605) (lf 10469916700)) (node (lf 1843345) (lf 14832738507) (lf 1056893) (lf 138550948364346)) (node (lf 7315234829) (lf 16443449557) (lf 3162439) (lf 16912449650))) (node (node (lf 113810124972175) (lf 1515701) (lf 12987084341976450695256) (lf 85771570872336)) (node (lf 85232590957988797898440714) (lf 56630687899719) (lf 13577380161132188991568) (lf 131951999451166)) (node (lf 1876137) (lf 114363102478478) (lf 3514795) (lf 16913031292)) (node (lf 97318524510351) (lf 53332287348761) (lf 3359063) (lf 97318524510351)))) (node (node (node (lf 1006706695) (lf 11879686289) (lf 120960977617098) (lf 3359079)) (node (lf 3422740499) (lf 1548349) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 10478164998020038606860) (lf 15638143177) (lf 7852679253) (lf 1335410)) (node (lf 11879653543) (lf 132505178595473) (lf 3260711) (lf 15369715802))) (node (node (lf 2885787659) (lf 1482805) (lf 68725718556701) (lf 3506545)) (node (lf 17044108140563) (lf 16980091053) (lf 1630361895557480490) (lf 10940022812)) (node (lf 10671595673) (lf 129207314768011) (lf 14020102025498824900700) (lf 138550143057966)) (node (lf 102816082649227) (lf 102158438020455122562727954) (lf 3440955) (lf 16108003440))) (node (node (lf 1171471) (lf 12416508055) (lf 6510338135) (lf 3391869)) (node (lf 48932092846103) (lf 11953940565911115726914) (lf 132507057873069) (lf 95668115193886)) (node (lf 417827) (lf 15906611405) (lf 1056865) (lf 14630469699)) (node (lf 12685025453) (lf 48934106587159) (lf 3162443) (lf 12685025453))) (node (node (lf 113810124955783) (lf 12416524441) (lf 15101305049) (lf 102264245534736)) (node (lf 102814874558603) (lf 98530627489893313900199942) (lf 132507057856721) (lf 11678277678)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 3375377) (lf 15369617486)) (node (lf 96768768688270) (lf 5973385241) (lf 3490135) (lf 96768768688270))))) (node (node (node (node (lf 1138823) (lf 62125695688749) (lf 123709622395033) (lf 3473755)) (node (lf 7600842263877932630150) (lf 1414163272302936090) (lf 125359560868002) (lf 123154966773776)) (node (lf 120407194820747) (lf 1646665) (lf 132506722107568) (lf 704547)) (node (lf 11745435815) (lf 53331750395921) (lf 3375389) (lf 138552290541646))) (node (node (lf 9597689991) (lf 132503030800529) (lf 1810525) (lf 3391851)) (node (lf 14161191059) (lf 12685107381) (lf 7047274569) (lf 10201251864)) (node (lf 1302559) (lf 58829979639883) (lf 8658002025) (lf 13087653934)) (node (lf 15637815465) (lf 8265082710607389065360) (lf 3408175) (lf 138553095848026))) (node (node (lf 11476787339) (lf 12685058227) (lf 123709890977949) (lf 3473779)) (node (lf 47830836371475) (lf 1548465) (lf 129207784521898) (lf 10469687324)) (node (lf 1843359) (lf 6241755211) (lf 139104127525053) (lf 119859250413626)) (node (lf 8633913991695816810658) (lf 6241820755) (lf 3547567) (lf 933990))) (node (node (lf 43432789811215) (lf 1466519) (lf 6376087583) (lf 3383707)) (node (lf 32437673631771) (lf 1745097) (lf 139104127393965) (lf 10603905054)) (node (lf 1859747) (lf 12322848423588720590862) (lf 3227907) (lf 835651)) (node (lf 26941189316623) (lf 12617996333166656897094) (lf 3457359) (lf 26941189316623)))) (node (node (node (lf 1204363) (lf 62125695639569) (lf 51133398278171) (lf 3375457)) (node (lf 10035389073414974177288) (lf 103916399583387) (lf 1876195) (lf 131951059927056)) (node (lf 6862900449933387776138) (lf 14027399367) (lf 63228563054643) (lf 15033172003)) (node (lf 783718705347707014) (lf 62127843385361) (lf 3440927) (lf 1876054))) (node (node (lf 11208417415) (lf 63225878454323) (lf 53332555816989) (lf 3244397)) (node (lf 12013756563) (lf 103916399665309) (lf 132506789159081) (lf 15369175064)) (node (lf 1288081172555055118) (lf 99739700883462732043010058) (lf 1693423836420964440) (lf 123156980039726)) (node (lf 1400875) (lf 50033618231379) (lf 3522863) (lf 128657893703776))) (node (node (lf 13624500363) (lf 16443187381) (lf 139103322218709) (lf 3408249)) (node (lf 10671546515) (lf 614467) (lf 68726792478797) (lf 10469818396)) (node (lf 1843357) (lf 7315628109) (lf 139104060407996) (lf 128655343566906)) (node (lf 1417261) (lf 14832804051) (lf 3260741) (lf 138554169589866))) (node (node (lf 43433863667727) (lf 3825639449) (lf 1843297) (lf 3506559)) (node (lf 50031738724379) (lf 1026937276964864194) (lf 1974385) (lf 15369224222)) (node (lf 1482915) (lf 114912858267791) (lf 3416479) (lf 16107724912)) (node (lf 1360113478899384334) (lf 1777753) (lf 3277139) (lf 1360113478899384334)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 12765570287405265141786) (lf 3490145)) (node (lf 14026940559) (lf 103366643826842) (lf 57731273482311) (lf 86871619387416)) (node (lf 8043618171440365453450) (lf 14564335817) (lf 1666395090623021106) (lf 15704809578)) (node (lf 3825606697) (lf 123709085573321) (lf 3178789) (lf 933974))) (node (node (lf 756688309946753158) (lf 102816485367955) (lf 68725987057741) (lf 3441009)) (node (lf 15944596496403) (lf 12685058205) (lf 1630362445917470794) (lf 10201481240)) (node (lf 10671579279) (lf 129207314800843) (lf 2072701) (lf 128654538260526)) (node (lf 102816082665643) (lf 63227757748243) (lf 3326265) (lf 1876070))) (node (node (lf 9887797121270329483274) (lf 12416606375) (lf 9298154428528259072156) (lf 3187075)) (node (lf 31337759301653) (lf 1663171) (lf 110016824868412175078228012) (lf 138548935098396)) (node (lf 1008893188419813520) (lf 15906480331) (lf 8658067569) (lf 13826023502)) (node (lf 11879686315) (lf 16443482325) (lf 3211591) (lf 11879686315))) (node (node (lf 113811198713999) (lf 12416622745) (lf 12987084341976450695248) (lf 86871082516496)) (node (lf 120407194837147) (lf 56630687948871) (lf 13577380161132188991536) (lf 10604134430)) (node (lf 1482925) (lf 114363102445710) (lf 3547567) (lf 13825130574)) (node (lf 96218744414351) (lf 5973401673) (lf 3408215) (lf 96218744414351)))) (node (node (node (lf 1543626759) (lf 16174686381) (lf 120960977617050) (lf 3408231)) (node (lf 5570224147) (lf 33539064438813) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 12684861595) (lf 15638012041) (lf 7852679221) (lf 16912449571)) (node (lf 12416524455) (lf 132506252353741) (lf 3309863) (lf 14630568026))) (node (node (lf 1812062219) (lf 3825639475) (lf 68725718491165) (lf 3539313)) (node (lf 47830433718291) (lf 16980091037) (lf 130307900137643) (lf 95667980976156)) (node (lf 1302685) (lf 8043708269824413548682) (lf 14020102025498824900668) (lf 12482797626)) (node (lf 129205167055019) (lf 120410819158163) (lf 3473723) (lf 1876082))) (node (node (lf 17043571204107) (lf 1515687) (lf 6510338127) (lf 3416479)) (node (lf 7969822186296669536392) (lf 1646787) (lf 139104127639757) (lf 102265185058846)) (node (lf 811043) (lf 1695823) (lf 8657969249) (lf 14631329882)) (node (lf 15906250925) (lf 52232775721031) (lf 3342667) (lf 15906250925))) (node (node (lf 113811198697607) (lf 1531963) (lf 15101305041) (lf 13087408144)) (node (lf 120409073885339) (lf 98531217785703672605851654) (lf 132507057660081) (lf 12482723875)) (node (lf 1368103) (lf 62128917192783) (lf 3408145) (lf 13825261646)) (node (lf 96768768655502) (lf 6510288969) (lf 3539287) (lf 96768768655502))))) (node (node (node (node (lf 1204359) (lf 26941189333009) (lf 123159866671256) (lf 3490139)) (node (lf 1187857) (lf 1414162721943142426) (lf 860261) (lf 15369109520)) (node (lf 120409073901723) (lf 5973352521) (lf 1085497268139327664) (lf 1335382)) (node (lf 96218610196615) (lf 62127843418129) (lf 3522845) (lf 14630469718))) (node (node (lf 10134610055) (lf 16174686353) (lf 53332555817045) (lf 3441003)) (node (lf 10403111059) (lf 12685107373) (lf 7047274537) (lf 119856968712216)) (node (lf 17044242358287) (lf 50033081278475) (lf 8658002009) (lf 113261375242286)) (node (lf 15637881001) (lf 8855378520966094717072) (lf 3440943) (lf 15033213024))) (node (node (lf 13624270987) (lf 12148170901) (lf 139103053766869) (lf 3506547)) (node (lf 47830836371463) (lf 1515697) (lf 1941613) (lf 119857237147676)) (node (lf 10537345169) (lf 7315497035) (lf 139104597410012) (lf 123157785346106)) (node (lf 8633859947400709554314) (lf 6241853525) (lf 3178821) (lf 16912449638))) (node (node (lf 43433863553039) (lf 1368215) (lf 6376054863) (lf 3408255)) (node (lf 50029859676187) (lf 1745101) (lf 8855504637150434525356) (lf 119857371365406)) (node (lf 434221) (lf 12322848423038629232654) (lf 3260675) (lf 1597542)) (node (lf 1360113478899417126) (lf 12617996333166656897046) (lf 3490127) (lf 1360113478899417126)))) (node (node (node (lf 1335435) (lf 11879702701) (lf 12765570287955625001034) (lf 3408225)) (node (lf 10035389090457605750796) (lf 102816351084699) (lf 1908965) (lf 9664610320)) (node (lf 8043492070650799079562) (lf 14564270279) (lf 1666395641519816786) (lf 15033720928)) (node (lf 1384489) (lf 62128917192721) (lf 3473695) (lf 835670))) (node (node (lf 13355901063) (lf 11289668610479358230546) (lf 68725718605853) (lf 3285391)) (node (lf 14161240211) (lf 139100906021045) (lf 128108407095464) (lf 10201382936)) (node (lf 1288081172555022350) (lf 120410416455883) (lf 1693423836420964408) (lf 11677769774)) (node (lf 58827831894059) (lf 63227757764691) (lf 3277107) (lf 131956428636256))) (node (node (lf 7453250302387237781643) (lf 12685058197) (lf 123709890928797) (lf 3424633)) (node (lf 10671546503) (lf 680003) (lf 68726792478765) (lf 128653330300956)) (node (lf 1253521) (lf 7315496973) (lf 1056863) (lf 131953878499386)) (node (lf 4094042157) (lf 16443416787) (lf 3293509) (lf 16107061360))) (node (node (lf 113809185431691) (lf 3825541145) (lf 53332555800657) (lf 3539327)) (node (lf 32437673615371) (lf 1630279) (lf 62129722695761) (lf 10604036126)) (node (lf 1417385) (lf 113813078204559) (lf 3449251) (lf 1597554)) (node (lf 1360112928808026126) (lf 5973401685) (lf 3293523) (lf 1360112928808026126)))) (node (node (node (lf 873787397950750854) (lf 11879702673) (lf 121510733373595) (lf 3514795)) (node (lf 14027202705) (lf 103366643761306) (lf 57731273482279) (lf 10200834072)) (node (lf 1286173) (lf 15638077641) (lf 2007157) (lf 16107044899)) (node (lf 7046897705) (lf 132505178595529) (lf 3195173) (lf 16912449622))) (node (node (lf 900803498022609030) (lf 12550824083) (lf 53332555702301) (lf 3457393)) (node (lf 954862087519248530) (lf 16980091061) (lf 1630362445917470762) (lf 138548666662936)) (node (lf 10671546511) (lf 120410416439435) (lf 70926889361469) (lf 131953073193006)) (node (lf 129204361732267) (lf 63228026183699) (lf 3359035) (lf 15705350250))) (node (node (lf 918828891648401546) (lf 12416606359) (lf 9298167940976408625308) (lf 3219847)) (node (lf 31337759301641) (lf 1728707) (lf 139104396091627) (lf 10603487262)) (node (lf 319523) (lf 14832771277) (lf 8658067553) (lf 704579)) (node (lf 12684992683) (lf 52232775721043) (lf 3342663) (lf 12684992683))) (node (node (lf 113810124955787) (lf 1515689) (lf 12987084341976450662480) (lf 10939924496)) (node (lf 102814874558611) (lf 47834057990151) (lf 13577380161132188794928) (lf 138549069316126)) (node (lf 1876141) (lf 113813011087502) (lf 3383707) (lf 119860592590926)) (node (lf 792729753094504590) (lf 5973401625) (lf 3424599) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 132503030833297) (lf 120960977551514) (lf 3424615)) (node (lf 5570256915) (lf 68723570860077) (lf 1612345298024710182) (lf 10201096216)) (node (lf 14832345243) (lf 8560262142083443769480) (lf 139104664330421) (lf 16912769148)) (node (lf 15637749927) (lf 132506252353737) (lf 3244331) (lf 128657491050586))) (node (node (lf 2885804043) (lf 4094107701) (lf 123709890978005) (lf 3359091)) (node (lf 17044108140551) (lf 139100905906333) (lf 129758144512202) (lf 102265050841116)) (node (lf 10671562897) (lf 8634004080183119200394) (lf 14020102025498824769596) (lf 13087752250)) (node (lf 129204361715851) (lf 119860996235458) (lf 3506491) (lf 16913309820))) (node (node (lf 25839664226315) (lf 1515671) (lf 6510338079) (lf 3441021)) (node (lf 1269787) (lf 1679555) (lf 139104127639725) (lf 10603749406)) (node (lf 1368227) (lf 43435743043599) (lf 3162371) (lf 15033172035)) (node (lf 15906349229) (lf 48934106488855) (lf 3359055) (lf 15906349229))) (node (node (lf 113811198828687) (lf 32439015923739) (lf 15101272273) (lf 113259361976336)) (node (lf 102815008776339) (lf 98531217821732469624815622) (lf 132506990739664) (lf 12483584058)) (node (lf 56628003282983) (lf 53331750412305) (lf 3490065) (lf 128656685744206)) (node (lf 96218677297294) (lf 6510288921) (lf 3359067) (lf 96218677297294))))) (node (node (node (node (lf 1335431) (lf 62125695688721) (lf 119311240331416) (lf 3539291)) (node (lf 26939175854093) (lf 103916399648939) (lf 893029) (lf 9664512016)) (node (lf 120409073868947) (lf 7047094345) (lf 64329148555347) (lf 14630469667)) (node (lf 11342766215) (lf 62128917192777) (lf 3359007) (lf 15033172054))) (node (node (lf 11208351879) (lf 8855234388183685070992) (lf 53332555817037) (lf 3457387)) (node (lf 12013723795) (lf 12685107357) (lf 7584161865) (lf 123155503644696)) (node (lf 10551960965571011592206) (lf 58829174300683) (lf 7852597337) (lf 11677646894)) (node (lf 15637749897) (lf 8855446076609772716176) (lf 3457327) (lf 15369764960))) (node (node (lf 11476885643) (lf 16443154611) (lf 139103053766861) (lf 3252619)) (node (lf 10268893331) (lf 12617973936) (lf 68727060930667) (lf 123155772080156)) (node (lf 1286297) (lf 6241787981) (lf 139104597409980) (lf 15369453626)) (node (lf 8633913990596238000266) (lf 7852499029) (lf 3195205) (lf 131957099724906))) (node (node (lf 25840603750411) (lf 101167016493206) (lf 6376054815) (lf 3441023)) (node (lf 32437539397651) (lf 1876173) (lf 9298226494919463764140) (lf 123155906297886)) (node (lf 10773348927599370633250) (lf 114912858300615) (lf 3293443) (lf 15705071722)) (node (lf 11142049619144025096206) (lf 12617996333166656798742) (lf 3539279) (lf 11142049619144025096206)))) (node (node (node (lf 1597579) (lf 132503030849709) (lf 12765570287955625000986) (lf 3440993)) (node (lf 10035389090457605750792) (lf 846779546229620890) (lf 1941733) (lf 138548129792016)) (node (lf 8043618172539944263826) (lf 15638012103) (lf 1666395641519816754) (lf 835619)) (node (lf 3825541159) (lf 123709085573325) (lf 3490079) (lf 15704342614))) (node (node (lf 13356032135) (lf 12550840499) (lf 68725987057749) (lf 3375473)) (node (lf 14161436819) (lf 139100906021037) (lf 1925227) (lf 128653061865496)) (node (lf 10551960965571011592206) (lf 129206509478091) (lf 1693423836420833336) (lf 15369355310)) (node (lf 58827831861259) (lf 63228026216531) (lf 3309875) (lf 15033319520))) (node (node (lf 15944059559947) (lf 16443220149) (lf 139103322218701) (lf 3449251)) (node (lf 711652314142883974) (lf 811075) (lf 68727060930637) (lf 131951865233436)) (node (lf 1843353) (lf 14027432139) (lf 25636634718) (lf 12483182650)) (node (lf 7315267629) (lf 14832836821) (lf 3342661) (lf 138554572243056))) (node (node (lf 113809185431687) (lf 1405154423310975000) (lf 106390194929471084095537232) (lf 83572547584016)) (node (lf 50031738740763) (lf 47834058006599) (lf 70926083956785) (lf 128653464518686)) (node (lf 1482921) (lf 114363102478534) (lf 3482023) (lf 16912449603)) (node (lf 97318524510375) (lf 6510288983) (lf 3342675) (lf 97318524510375)))) (node (node (node (lf 1105927) (lf 16174686383) (lf 120410684874907) (lf 3539297)) (node (lf 1204243) (lf 102816283967642) (lf 1612345848116297798) (lf 10939990040)) (node (lf 10478020865789331144716) (lf 14027399305) (lf 8389566579) (lf 16107462768)) (node (lf 7046766601) (lf 132506252353743) (lf 3309861) (lf 123159932829786))) (node (node (lf 900812294115631238) (lf 837768498751226002) (lf 68725987057693) (lf 3482023)) (node (lf 1237015) (lf 12684992669) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 87421510402190) (lf 129206509461643) (lf 68727329366109) (lf 11677876270)) (node (lf 129205167038635) (lf 102157552558725185994768402) (lf 3391803) (lf 16107044965))) (node (node (lf 918828892453732493) (lf 1515699) (lf 6510338139) (lf 3375485)) (node (lf 48929945346057) (lf 1859779) (lf 132507057873101) (lf 10940039198)) (node (lf 352291) (lf 15906513101) (lf 1056881) (lf 1597526)) (node (lf 15906218155) (lf 48934106587207) (lf 3424585) (lf 15906218155))) (node (node (lf 113811198697611) (lf 1515673) (lf 12987084341976316444752) (lf 95667175669776)) (node (lf 120407060603027) (lf 56630687883271) (lf 13577380161131920359472) (lf 11677319203)) (node (lf 1876149) (lf 1712209) (lf 3244301) (lf 123159127523406)) (node (lf 96768768688294) (lf 6510288981) (lf 3473751) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 11879653521) (lf 990912328639266970) (lf 3457383)) (node (lf 5570453523) (lf 68723570860061) (lf 1908841) (lf 13087473688)) (node (lf 14832607389) (lf 1663051) (lf 138554908639412) (lf 102266258800686)) (node (lf 12416589993) (lf 132505178546321) (lf 3309867) (lf 131956025983066))) (node (node (lf 5033287691) (lf 7852204085) (lf 123709890977997) (lf 3391859)) (node (lf 47830836387863) (lf 9298010295745849426076) (lf 129758144512170) (lf 13087506460)) (node (lf 1302681) (lf 8634058123378647646346) (lf 14020102025498287898684) (lf 113262180548666)) (node (lf 129205167022219) (lf 116562394103954) (lf 3522875) (lf 15704342630))) (node (node (lf 43431850270727) (lf 12013854871) (lf 6376087639) (lf 3473789)) (node (lf 17044376608787) (lf 1745091) (lf 139104396091597) (lf 13087522846)) (node (lf 1400995) (lf 12322848423588720623686) (lf 3187075) (lf 15033983072)) (node (lf 1433647) (lf 52232641470535) (lf 3408207) (lf 1433647))) (node (node (lf 6420178585566483398790) (lf 1414163272303001642) (lf 123709823844560) (lf 9664380944)) (node (lf 120407194820755) (lf 113812943986823) (lf 132506990739632) (lf 1597603)) (node (lf 56628003266567) (lf 62127843434513) (lf 3522833) (lf 131955220676686)) (node (lf 1450033) (lf 5973286937) (lf 3391835) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4e34182070e55 0x1f5616482cf092d 0x1f5e0aa815b0931 0xdc23ecc31305d5) (w 0x7a23edc3750616 0x198c30c47dd80c2 0x1f8633185868fbf 0x1ab23f1c4a10f51)) (q (w 0xff435847e587fa 0x10c03f47e78f5a 0x1f963f287a88fd3 0x18ca3f5c64f0c99) (w 0x16823f6c64d0c9e 0x193c30747ef8cc6 0x1fce23a864d0fe3 0x14aa3fac45d08e9))) (q (q (w 0x1f8430547f78942 0x1fee335854e8ff3 0x4b43fec58f0ae2 0x15d4330854e8fff) (w 0x1922401c6491003 0x1fe43fa48058cc6 0x182c33186608feb 0x201e23a86618a9e)) (q (w 0x1fdc24b87df0c91 0x198c2da48098942 0x1f041c686869017 0x17343048596901b) (w 0x14ba407c2d902ce 0x15bc30f48119006 0x1fd63fa81288c3f 0x1062409c8030fed)))) (q (q (q (w 0xb5c25e48158666 0xd3c3ec481785a6 0x198c31747d986e6 0x16462b985909033) (w 0x134c2e486470c55 0x18542be44d385b2 0x17263f7862e8afb 0x18ae3cf842b0d9d)) (q (w 0x206e2d386370b19 0xdca40ec2ed06e9 0xe3423a481f85da 0x115c22c87849043) (w 0x1e1c22f87969047 0x3bc09548239046 0x1f663ec8374904b 0x1b6c413c1ad03d1))) (q (q (w 0xc3c25648298db2 0x14c43f684f29057 0x154426384a1105b 0x20c640d812a905f) (w 0x7aa419c4d509f9 0x4b42c6856f0b4e 0x1d5c3828014906b 0x20e62ba8656906f)) (q (w 0x184a41dc2bb0de9 0x18dc2f1483d8c2a 0x153c1b186690bc7 0x179630a85e4907f) (w 0x17f2420c45f0dc9 0x210e30585fd8cc6 0x16da2dec5710b79 0x211e2c488458cb6))))) (q (q (q (q (w 0x522dec5bd0c09 0x195a384c75b0e12 0x1dc400a475b8bfa 0x1d7c00a48498e3a) (w 0x1bf400a484b8e1a 0xe4c17546fd8e7a 0x199c2a7473d887e 0x113c22582ea8ccf)) (q (w 0x111c196841c909b 0x169e2b785a6909f 0x214642580750eed 0x1c143b980750029) (w 0x214e42884590eae 0x215622d84650f0d 0x1f4395485390a6 0x1f439348578eee))) (q (q (w 0x216642b84590ee6 0x43e088800b021d 0x1e52088c38f05d5 0x1dca42dc6f508ce) (w 0x42a42ec6e108ce 0x1b8a007c00f0026 0x217642e846908ca 0x217e16982d50831)) (q (w 0x218624784910a89 0x162c431c64f0be9 0x17c2433c3e710cb 0x20642c345f18cc6) (w 0x16ae2b985aa8b0f 0xbaa2f0c8630bc1 0x196c32c4869888e 0x15c62b8858e90d7)))) (q (q (q (w 0x5e2436c07d026d 0x1c7439c886f841a 0x219c09348718f7a 0x21c4108873890e7) (w 0x1e2c382817890e3 0x21de2e282d890eb 0x21e624784910a8d 0x1c763de871d02f1)) (q (w 0x1b9a43dc0a90835 0x21ba43ec46708b2 0x11c148486f8422 0x2206330847290ff) (w 0x1d02441c105026d 0x212a442c74508b2 0x7da443c72b0372 0x3f400a48898376))) (q (q (w 0x85c163488b8202 0x177633185dc911b 0x196c2ff488f8c16 0x103c449c5f31123) (w 0x225e2a886f4912b 0x22663c183970f9d 0x1b9a44dc5e30b19 0x187c2fb489d8ab2)) (q (w 0x1b642338726913f 0xdbc022807e9143 0xb4418048a386e6 0x1bac233878a914b) (w 0x22a6433812c914f 0x1e12420c8410dc5 0x2106420846708c6 0x1d5a455c3350831)))))) (q (q (q (q (q (w 0x7da456c6df08ce 0xe5c107850103ae 0x22c6250849a915f 0x1be637c87230029) (w 0x1c063a987010029 0x21f43c3845d0dc5 0x1bcc24086ee9167 0x22de24087aa916b)) (q (w 0x1e5a05ac2450169 0x62a122c6c701ca 0xc5425648b982ba 0x7ea45dc50109fe) (w 0x1b2a45ec1830422 0x22fe3a486ed01c6 0x163c335c6150cd5 0x155c2ac87ac8b1f))) (q (q (w 0xa8c11782909183 0xc4c18c85029187 0x231e2b78634918b 0xfbc39348c989ee) (w 0x1ec421687969197 0x77426048cd8d8e 0xd5c27448cf83aa 0xb941d348d1891e)) (q (w 0x20bc3d448d385c6 0x235612d81fa905f 0x9a41fa882f03fe 0x119422c877700fa) (w 0x198c310482f90fa 0x1a9a46cc64911af 0x21f422c813f105e 0x1eb410b88d4905f)))) (q (q (q (w 0x1f43d887ab105e 0x21f422c84650eee 0xa7c0d68282905f 0x3cc3a286c711ab) (w 0x4da46dc0dd020a 0x23762da88db04ba 0x192429785170f5d 0x1a9c1fa88dd0aea)) (q (w 0x21f4134854d027e 0x1cac3d587b11046 0x108246ec459105e 0x12e4286831f0752) (w 0x15d446fc6210c7a 0x1d1429781ad0c92 0xb04353829307ea 0x208c134854d04ee))) (q (q (w 0x1ebc3d4848104ae 0x3fc3d7851708b2 0x1cac46e807910a6 0x1ddc3d887ab105e) (w 0x119443e84591046 0x21f63278640905f 0x20bc3c348dd8b72 0x206640c862091c3)) (q (w 0x239625a88e389e6 0x131426384ff0f59 0x198e331863c91cf 0x195a474c8190969) (w 0x23b625988eb91ae 0x217c21080f308a9 0xb4c16a82dd05be 0x206640c84b681e7))))) (q (q (q (q (w 0x193429e856d0cb9 0x145c442852f053e 0x95c3c9829311df 0x4ec36184370582) (w 0x3fc09f86a307fa 0x1d403c8823106e 0x238441782690a9a 0x116c41787731166)) (q (w 0x123441548f191c2 0x23ce24784e69057 0x23d628184ff0722 0x1e4c082843711dd) (w 0x4ec12e81370d86 0x238447882690a9a 0x23841fe88b3105e 0x2386435864a84bb))) (q (q (w 0x4fc417825d0d45 0x20bc3ca88231166 0xa5c0ea81c484bb 0x1d403c888b0526) (w 0x222e329855c905f 0x23be0b380010b26 0x18fa478c5190a5d 0x198c32448f78cb6)) (q (w 0x1d0403e882e91f3 0x22cc38287570ee6 0x1a8a47dc45908b6 0x145c3ca48fd827e) (w 0x99c0bd849c91ff 0x143c286822907be 0x20ba30cc6190c7a 0xda427e463d846a)))) (q (q (q (w 0x14ec21184c5083a 0x18f43a2829f0a7a 0x1fdc29587ad093e 0x4ec35386c707ea) (w 0x15d43248657027e 0x153424080cb0c32 0x1e1c3d5870d0ebe 0x212c07f885903be)) (q (w 0x21543bb807500f2 0x20be3d788231166 0x240631f865b0c35 0x1ea43d78517105d) (w 0x1bd2417c25d0f62 0x8a413349038a2e 0x7b413f890582f6 0x195c2ba85a10b6a))) (q (q (w 0x1b0c21b829f0a7a 0x145c44281ad0276 0x1d441b80cb0c7a 0x1dcc42c807d00f2) (w 0x1e3c38287570f2a 0x116c22c87931166 0x9742a68059105e 0x157c2ae8000905f)) (q (w 0x1e342c9817f0abb 0x1e243c9822b02ce 0x8142afc7030eaa 0x9fc07380e90402) (w 0x6b414181e903da 0xdc418588a481cf 0xc19a890786ea 0x33406580149213))))))) (q (q (q (q (q (q (w 0xa940e982c69217 0x11da0e4c1c9038a 0x8340e3490d87fa 0x12d2487c1fb03fa) (w 0x12da488c5750c42 0x10842ba831f0c42 0x244e29f80a90cae 0x4dc48ac9091215)) (q (w 0x1c1442a8773122f 0x20bc41188b301e6 0xb1c0ea81c69233 0x85c281491b83f2) (w 0xddc3c8849f0e4e 0x11dc3fb852b035a 0x16d4306864b0506 0x195c32c85750ad6))) (q (q (w 0x1e3428b83fd0a7a 0x414442829f0f26 0x1b0c21b891901ba 0x1e3c3ca813f0d46) (w 0x22cc09d854d0f0e 0x239c48949199046 0x5e4015819d1096 0x71c08282a3026e)) (q (w 0xb1c0d581d51212 0x208c2a681fb03f2 0x1eac3d3870d1166 0x13ca473c8550eee) (w 0x19642b586310fc6 0x85c3d684c70a7e 0x1eac2a688e703fe 0x11541df841a8c63)))) (q (q (q (w 0xdd41b9832d11a6 0x2424119884b005a 0x21bc0828293026e 0xb1c3a28141042e) (w 0x1ec43d38299053e 0x3cc386813b0d8e 0x244e016837291cf 0x8cc1df884b11a6)) (q (w 0xa8c14981370836 0x1c3448481c7020a 0x3fc43d81368467 0x21bc106823290f7) (w 0x5040fd81fd042e 0x212c3d381370056 0x247643d870d1212 0x8cc48fc18903f9))) (q (q (w 0x1e9c10b886f041a 0x108c43d884b0282 0x21543bb89090c62 0x22cc22c870d1046) (w 0x108c48e81051236 0x1ec412e88e70c62 0x1ddc079870d1212 0x22cc42a891908b2)) (q (w 0x1572119c82f1046 0x59c08b85930166 0x804102808700ba 0x99a043c1e503da) (w 0x160c2d1808702f6 0x8e412185750ad6 0xafc2da85b7035a 0x41446d81310e8a))))) (q (q (q (q (w 0x1c2c459882301ba 0x1b1c3d887a50eba 0x4da043c29908b2 0x4ec3d580871216) (w 0x5c119872b0d4e 0x4fc484887b1096 0x21543bb80f30e1a 0x1a0c163882f1046)) (q (w 0x1164459825d0282 0x201430c40879232 0xfd43d684810fee 0x22ec3d787a90a2e) (w 0x21c0b681dd019a 0x1e9c12e854d058e 0x212c35387ab0f62 0x1ddc09f890910f6))) (q (q (w 0x20bc41188b310aa 0x143a043c91908b2 0x168c32081e5120a 0x16e40d6856b0ada) (w 0x41446d87450b6e 0x1ea409b85170902 0x22cc41180cd0f5e 0x212c04381ff0167)) (q (w 0x1cac3d587b110f6 0x21543bb89090466 0x116441788231166 0x212a043c25d1232) (w 0x2cc09b820581fe 0x1c3448481ff1216 0x22cc42a84590eee 0x20e430c40b39046)))) (q (q (q (w 0x1ea428b84810a7a 0x1c342a6890b0f5e 0x2cc163829908b2 0x8cc39580870846) (w 0x1ec43d587771212 0x20bc12e891908b2 0x22cc41180f310aa 0x2ce32d85a2810f)) (q (w 0x8dc13342338b6e 0x164e1e5845484bb 0x243c0ae815f03f9 0x88415f82c68c33) (w 0x20160b6816f0c63 0x16fa417c8eb0971 0x145c29e45738ae6 0xd6424184bc8b7f))) (q (q (w 0x2bc149811f08aa 0x108420e83cb077e 0x1dcc3a08333020a 0x21c411878b0eae) (w 0x20e6459845908b6 0x21be0fd821711a1 0x20dc03e818906e2 0x9ec02380ff0382)) (q (w 0x120c25e81d71072 0x1dcc199878b02be 0x116422d88b301e6 0x702468c0871046) (w 0xefc00580cb10da 0x2344210841d0796 0x9ec24184bd03ae 0x1e2c3b988390666)))))) (q (q (q (q (q (w 0x116c043882301e6 0x20e60af88b308b2 0xccc436c4830985 0x21c3c587050ee6) (w 0x3cc41c845908b6 0x122c241445b9166 0x195a468c1631073 0x10dc29c480b9016)) (q (w 0x116e22d882291b7 0x239e02380490985 0x702482c4c50a75 0x12f401781d710de) (w 0x1e41ba83710986 0x234442a87770666 0x116c386875f010e 0xccc1ba486f9046))) (q (q (w 0x40c437884a921f 0x208c22d810501fe 0xc541d1486f9166 0x130a48cc4ff0a02) (w 0x21b248dc043008a 0xccc3d3870d0ebe 0x208c42a8777010e 0x47c149486d88b6)) (q (w 0x75c1ac81c108aa 0xeec43688d1097a 0x214c210841d015e 0x1f403c833300ea) (w 0x21c42a88b30eee 0x208c22d870d0ebe 0x2a41df411f90de 0x1d7c210841d0796)))) (q (q (q (w 0x22cc09b882308b6 0x1dda08fc86f023e 0x208c08f833310aa 0x1dca043c08708b6) (w 0xccc08fc77708b2 0x13da22dc8551046 0x1534436c38d040e 0x247626a84be90df)) (q (w 0x7ea490c5150a89 0xaa41484923805e 0x12841c684f6924b 0x24a626a8544924f) (w 0x99c03e81990315 0x1405480af026e 0x11142a183bf058e 0x130a0c5c421083a))) (q (q (w 0x116c21082d51072 0xb5441c492b9046 0x20e6411845b0842 0x13742a182930381) (w 0x2bc4958839097a 0x108420e88530022 0x4cc03a807900fa 0x20e6411845b010e)) (q (w 0x41400a89230381 0x25420e887b1212 0x136c17583a7088a 0x57c24784dd09aa) (w 0xc2c16884c3097a 0x21a226dc37506e2 0x21a620c8853888a 0xdd416888d109b5))))) (q (q (q (q (w 0x208c22d80871072 0x47e42a811e88b7 0x212a22dc8b308b6 0x136e016883708b2) (w 0x152241cc3d10a41 0x13144904923848e 0x14542a4492b8a1a 0x24be083841a925b)) (q (w 0x16ec498c6370c4d 0x152c12785449267 0x75c0ed81f8926b 0x7540ec81f8926f) (w 0x24de49b854b1273 0x24ee30c804703f9 0x12da49ec24f0a41 0x24cc141493f835a))) (q (q (w 0x250e0d684b71283 0x188a4a2c4c50a89 0x24cc25a49478cb6 0x1c9c499c1ad0506) (w 0xa64262893b0902 0x15242a2802f0f1a 0x4141e68837110a 0x10741df80dd0206)) (q (w 0x1e4c429841910f6 0x116c043878f0f16 0xc2c16888231166 0x252608f837506e2) (w 0x1ea439584811265 0xbc14c84c51276 0x5444285490a8a 0x3740818105079a)))) (q (q (q (w 0x106443d841d077e 0x1e9c3d588530f5e 0xc2c4a484590e1a 0x21c1ba837105a2) (w 0x47c41188b308b6 0x99c16285029267 0x127c3f182290f5a 0x186c2dd8497050a)) (q (w 0x188c313856b0ade 0x24cc18f84810972 0x1cac0d680dd0f52 0x221422d87ab1276) (w 0x208c4598137020a 0xd9c26d802f0f5e 0x22cc43d801505da 0x208c08f83350e1a))) (q (q (w 0x15221b3c93305a6 0xefc1e684db8552 0x252643d81050836 0x16ec14180dd122d) (w 0x6b425b86270ade 0x139427d81f90e56 0xa6426281dd038e 0x22cc04385490a8a)) (q (w 0xcd4196831f05a6 0x1e9c38688231266 0xd9c1b9845b0f56 0xefa4a5c885023e) (w 0x9d4163494d879a 0x150427d8179129f 0x1e9c386808709c2 0x69c48a80308a83)))))))) (q (q (q (q (q (q (q (w 0x5e411084ff033a 0x1e9c2a0854b0572 0xdcc4a4894b0a3a 0x1c3443d801506ce) (w 0x47c49982d3066a 0x116404388b31046 0xe9c0a088b2834f 0xd9c1b982e3034e)) (q (w 0x24cc22c811f065a 0x5cc29041a79046 0x208c499832d09ca 0x150622d87a7023e) (w 0xe542a0893d0a95 0x25244a581a705d6 0x22cc043836706e6 0x47c499832d05a6))) (q (q (w 0x69e22c87a71046 0x245a1b3c39506e5 0x116438681a7082a 0xb4c08f88231166) (w 0x13ec27241a79266 0x1c1408289168a83 0x208c459893305a6 0x12e243dc1a7023e)) (q (w 0x1c1448a49178902 0x24cc1698823023e 0x152a48ac1a71166 0x12dc14c893d898a) (w 0x252631185b70506 0xdcc0bc85411269 0x24dc0fc802f030a 0x6ac0d687271276)))) (q (q (q (w 0x616382878b0f1e 0x21d4160818704b9 0xae409b80ff0e0a 0x12dc2628545049e) (w 0xa0c2dd856f0c4e 0x3fc00a81850532 0xcb416983350e0a 0x3744118415023e)) (q (w 0x22144598915026e 0x116c0d3878f10f6 0x9760438933063e 0xbc0ed854106e5) (w 0x14bc1348267058e 0x4fc351878b07fa 0x15bc2dd82850452 0x131428a84b70c4e))) (q (q (w 0x192c12e854b0a92 0x540c289490ad6 0x4dc06e80ff082a 0x1c1443d8885122a) (w 0xcd40d387870f1e 0x24cc169831f065a 0x21c2a68823023e 0x18920c2c8b308b6)) (q (w 0x12cc0d3c6410c9e 0xc7c1d484c50a1a 0x97620e841b0a96 0x69e28681a70971) (w 0x1e322a0c57304fd 0x6b40d3887b8902 0xea4057879311f6 0x216420e841b063e))))) (q (q (q (q (w 0x116c3c7878710aa 0x1c1403c801501fe 0x1d5c0c2811f00ea 0x21ba0d3c8b31046) (w 0x14ac3c88651118e 0x24562a6849f0956 0x81c43785c903d1 0x13fc3c885c98942)) (q (w 0xae415a8875122a 0x18f444281ad0586 0x1e3c3c38059010e 0x215442c81df08b6) (w 0x1e400a80710cfe 0x61408f80750e0a 0x150c3c688b30eae 0x1e2c04381a710a6))) (q (q (w 0x1e1c1fe88230eae 0xcc1b6831c834f 0xb1c27e82210316 0xddc134849f0f22) (w 0x11dc297852b0fee 0x237c2ba860b0c92 0x1e344428481035a 0x214c20287930c7a)) (q (w 0x21c2a68423088a 0x77c3c5845b0f1e 0x5407f885510b2 0x1d5c03a870500f2) (w 0x61408f80711046 0x1e1c06883fd1166 0x21ec12e4033834e 0x1e3c0d380330f26)))) (q (q (q (w 0x1e400a80ff08b6 0x1d5c0c280750e0a 0x47c41180871166 0x144027855e8067) (w 0x21bc289849d032e 0x18fc30e808f011a 0x15ac2b685790c5e 0x16842d185a50aea)) (q (w 0x2361c6820703d2 0xb14110825102f1 0x13f4281854309c2 0xdac187808d0f22) (w 0x19fc04b805905da 0x28c1d480330a2a 0x1204361878b10a6 0x1074224878d0f26))) (q (q (w 0x23ec0d68071010e 0x208c07f8421015e 0x1d43828079002a 0x1e3c3c38757023e) (w 0x21540c2885908b6 0x182c48640339166 0x81c0f485a10aea 0xdbc1bb83950f22)) (q (w 0x214c47d81ad0066 0x108420e80af0846 0x216402c80870a9a 0x1e2c22d878f10aa) (w 0x1c1403c801501fe 0x1e1c411875700ea 0x61408f80710cfe 0x2cc31140339166)))))) (q (q (q (q (q (w 0x2ce25c81e9011b 0x1d040c5c2a90529 0x216404381ab035a 0x3fc22d878f10aa) (w 0x1d43828079002a 0x208c3ab8185023e 0x12043c941979166 0x69e3c6845b0f1e)) (q (w 0xb1c361829901cd 0x14c444282690276 0x168c2dd83fd0c7a 0x15ac2b7849f0c92) (w 0x188c31385030aea 0x2cc25c81ff0c42 0x65c2e48791034e 0x1e34019831f06d2))) (q (q (w 0x1e3c3c380590a9a 0x215442c81df08b6 0x1e400a80710cfe 0x61408f80750e0a) (w 0x22cc47e88b30eae 0x39e1e9854a8067 0x65e16982d50841 0x14ba0d3c6530bd1)) (q (w 0x127c24b42518a2a 0x1eb42b585030c36 0x12e40ff82070c46 0x108418f83690166) (w 0x1a0c02c83a907be 0x120441180ff00e2 0x18f444281ad0f5e 0x1d403c801503be)))) (q (q (q (w 0x1eac3af870d023e 0x61442c845b08b2 0x976459803308ca 0x1eb416382751175) (w 0x7fc1038299098a 0x18940f4827f096a 0x15ac2b685a30b72 0x164289863f0c82)) (q (w 0x120403886830f4e 0x18f444281ad0f5e 0x1d403c801503be 0x1eac3af870d023e) (w 0x61442c845b08b2 0x974459803308ca 0x22ec2708178863b 0x99c3d6827504e2))) (q (q (w 0x7a40bd81ff040e 0x1e9c02c808703da 0x6b448580710d06 0x540ef863d110a) (w 0x1c3408f807500f2 0x116c22c87ab0ebe 0xcc232818510b2 0xc7618e82291166)) (q (w 0xcac2e286530bb1 0xc0c14180e905b2 0x112442982990d8e 0x145428c841d0a8e) (w 0x143418f84c5068a 0x188c31f84b9096a 0xc742d1856b0b6e 0x221424081ad04ba))))) (q (q (q (q (w 0x117c043863d0f5e 0x1eac3d387a50eba 0x119442c81df08b6 0x1e4386801501fe) (w 0x47c03a84590ebe 0x22cc0198823030a 0xce01984590f52 0xca043c5170f05)) (q (w 0x10f439e40e98286 0x6161cb847e823f 0x1f437c425d8882 0x127c298431d80f2) (w 0xc3c0d4436b8a06 0xfd429843118622 0x1166263853e880b 0x187222dc4c709e9))) (q (q (w 0x1041b844778c9e 0x157e21f82ea893b 0x106a2b6c07d06e1 0x68c25645a186a2) (w 0x12d22dcc4fd0a02 0x189c27981e5092a 0x15ac2b7862f0b46 0x16d42db85bb0aea)) (q (w 0x153414f84c70506 0x10f42af41e5835a 0x15ae1fa852e8abf 0x12da2b7c92b0965) (w 0x4422bac65f1262 0x1f41ba41118726 0x17261cb836e8b6b 0x176634f86970029)))) (q (q (q (w 0xb64000888b0b89 0x5a60b480148b8b 0x15121cec39d05d5 0xc4418045e987a2) (w 0x186e30a86388623 0x152230ec33306dd 0x1fe423846218882 0x168421046238252)) (q (w 0x119c05f81288b43 0x190632d85888c7f 0x11c234bc5171021 0x224433246618cc2) (w 0xc8419285c48d3f 0x1c3642382828e0b 0xcf239ec0e30c7e 0x1d5e20d84190092))) (q (q (w 0x139a3fcc2470a41 0x41414944e786b2 0x12e413e85129047 0x215611084fe84fb) (w 0x4a242cc4c70965 0x19042ff486f81de 0xec41d585c48bff 0x100c20082ea8757)) (q (w 0xe6e1cd839c8763 0xe7619180e50821 0x140c27e81db09cd 0x189c31b86028803) (w 0xa42201c4b9081a 0x4a2301c247049e 0x1fcc298462781c6 0x219a320c4a107fa))))))) (q (q (q (q (q (q (w 0x1fce31f80bf07e2 0x21ee1b980271145 0x11c224ec0490939 0x4aa421c40f1086) (w 0x19122c7c54f0b1e 0x1916302850d0c2a 0x1c7a309c61b0c25 0x1ff4094461b8526)) (q (w 0x17d43f88470910b 0xf94432812c8beb 0x4a643381288fe3 0x22e2433c4230cc1) (w 0x19ac2fc488b8332 0x1834238466b8a9e 0x153a459c6590cb6 0x10dc33048df8cca))) (q (q (w 0x23f615886ba91f7 0x242e214842b0e72 0x1992486c4290cc1 0x19662a786590cb6) (w 0x173c16c46658a72 0x19a6334854e922b 0x18542fc46378c6e 0xd601a81a88bf3)) (q (w 0x19b2495c1430db1 0x24ce2a782850ae6 0x24de1fa814f0d31 0x24ee1b8802906dd) (w 0x18d24a4c29f0501 0xe5c49d46358c6e 0x252e0a386988c6f 0x1936326864f0c01)))) (q (q (q (w 0xb1a32dc65b11bd 0x24ec18049518442 0xd5c23f430186de 0x128424b495386b2) (w 0x255e43183e492ab 0x16de141865b0b6d 0x243232dc02706e5 0x3bc208490d88ae)) (q (w 0x17362e682d892b3 0x1c7a0e7c1cf09a5 0x134e07780e511fa 0x1082302c6150c09) (w 0x204c39a46158212 0x12c19d48fd8e62 0xb624adc4bf097a 0x103a2e7c5cf099e))) (q (q (w 0x4aa34fc54f0d3e 0xb5c468495d80c6 0x28605080b491a3 0x148205ac161046d) (w 0x57c0e042378922 0x70e0af81c28383 0x7120e3c15f038d 0xb4c19d41c582be)) (q (w 0xef616a83bc8677 0x147a1dfc2d5077d 0xb4c19f451f8922 0x139624784e4867f) (w 0x13a219ec2d30679 0x123425644e9891e 0xc7603a831c895b 0x20e2290c2d51299))))) (q (q (q (q (w 0x58c24148398922 0x124624887f88907 0xbf23fbc5570fed 0xb2c19542fd8592) (w 0x55e0ab81b08657 0x6020d8c1590459 0xb341dc418182aa 0xede16683b6845b)) (q (w 0xbe217dc2c905f5 0x118c43742f98592 0x1fe62ad88208773 0x722404c5571011) (w 0x1d448441c982be 0x208622e882480eb 0x1c12188c2d10621 0x11743f942cb8596))) (q (q (w 0xeae16683aa8e0b 0x210a22ec45d0fe9 0x4431e47f388ae 0x19062ac86408c7b) (w 0x22b3c5670001 0x158400045698ad2 0x158e2b180008ac3 0x59a000c5650001)) (q (w 0x165c0b345658b2a 0x16562e382d882cf 0xc2216cc5cb05b1 0x19b42a743098bae) (w 0xc2632783088a9f 0x16122bfc5c30afd 0x194c2e845858b86 0x158632a85608b2f)))) (q (q (q (w 0x16522b2c6550ac9 0x191c2b145958caa 0x166631685988ac7 0xb62000c62d0001) (w 0x18242f642d98c5a 0x159e30485668b87 0x16ca2e3c6090b99 0x17042b445b38b82)) (q (w 0x5760ae80148ad3 0x520b5c16b0029 0x57c00a416382c6 0x5860b0801482bf) (w 0x522e0c6d70029 0x1c6400a45cb8e22 0x174638b80148b9b 0x522ebc6b90029))) (q (q (w 0x19d400a45ed8e26 0x1e0038178802b 0x5e2006c00d02f1 0x1bfc0bc40118022) (w 0x18260ce882a82f3 0x1242241c2d70905 0xb5c0b14491879a 0x5e63b0817882c7)) (q (w 0x172a2e0c6df0b81 0x1db42e645cb8eca 0x17463b585d08b9b 0x17b22ebc6bf0bad) (w 0x19ec00a45ed8ece 0x18b62aa890c802b 0x125a31ec07d0c79 0xbb41b74647913e)))))) (q (q (q (q (q (w 0x5b425685028c9f 0x16e4329c8f303b6 0x19b607589488cab 0x19d6006800702c1) (w 0x203a33dc305101d 0x16ba35cc4a3094a 0x11c0e245c38b86 0xa4c023810c8d7f)) (q (w 0x19ae33583e48daf 0x24aa37fc32d0601 0x17841b247118c7e 0x1c4e26f85b88bc3) (w 0x1b6238bc8930825 0x11419f47198256 0x23ca3b0c37306de 0x1d9627e850303b6))) (q (q (w 0x4b406280c30ad1 0x1db602181c48ecf 0x3400880070df1 0x44e00281128feb) (w 0x1aec421c0e50c7d 0x21be0a7814b0d32 0x227e2c583f512ad 0x106a484c2a90a95)) (q (w 0x24361f280dd0752 0xb2a4a4c7fd0c7d 0x11842078411076a 0x103c32687f68597) (w 0x39439383af07ea 0x50c0a786d90d32 0x193639c85170d76 0x19344a6c4631255)))) (q (q (q (w 0x1ca422684230e6a 0xbac2258737087a 0x113639887230e5e 0xf92326c75b081d) (w 0xfd405f840f1126 0x19924abc3af0eb7 0x145c21185b9098a 0xbac22587390e6e)) (q (w 0x11ec22687230e5e 0xbac21e8729129a 0x1d6a226c7230e5e 0x53c36c869901ca) (w 0x193429e475b8286 0x14e2326c29f01d6 0x21ac206850d0962 0xc45283728963))) (q (q (w 0x103a4a6c33f008a 0x142629e866d0a12 0x12f24afc865024d 0xf342a44961898a) (w 0x25960eb84e892c7 0x227a4b3c4bd0986 0x1b641d7886f017e 0x1c9c0a786990286)) (q (w 0x57244fc73710df 0x2fc3f84969804e 0x23dc286496b87ea 0x25be072858e92db) (w 0x4b22c7c0630b1d 0x24c42fb497180c6 0x1fdc46c885892e7 0x21ca46cc5170902))))) (q (q (q (q (w 0x207a439c2f300c6 0x1a6240fc3e700b2 0x153c2c8814f0e22 0x19aa388c41b01ba) (w 0xbb4487466b817e 0x1a64335892a921f 0x24dc38883a9029e 0x1be2226c44d0e4e)) (q (w 0x105e20b849d1276 0x113644f844d0e51 0x1a6436c806312d5 0xea4335c14f0286) (w 0x227e28b88fc8e23 0x113622681431141 0x203a326c42d0c99 0x1be2267c4d1099e))) (q (q (w 0x20fa268c10301fe 0x2fc3ff483f85e6 0x15a42ea82fa91fb 0x24ae199896685f7) (w 0x142621680eb0a11 0x24de072842d081d 0x8da4b3c24f0a95 0x19142064975849e)) (q (w 0x15144ba854a8c8b 0x25de41e847492eb 0x152a3fac72f0fe9 0xbf2485c4231216) (w 0x120425942fd803a 0x131426a87330646 0x17562b485d492f3 0x1fd22f4c3cf0bd1)))) (q (q (q (w 0x25d210ec223043a 0x9f420942238bd2 0xd7c2e982fc84fb 0xfec236859506c2) (w 0x11b6435853885fb 0x1aea4bdc4c70a71 0x11d421583fd1296 0xdec3fd883d08e6)) (q (w 0x4ac00d82ca9297 0x1aec36c80e5110a 0xdf433b8145027a 0x1a6437b872d08e6) (w 0x15c41fd83f707fa 0x19843fd883d0c0a 0x1ccc19182fc827b 0x1c8439684d512f2))) (q (q (w 0x10a439c8425084e 0x18c41042cb87de 0x4e438f86770db2 0x10a439c890b028a) (w 0xff434c842b0d76 0x15c42f289470596 0x1cd409e87fb11be 0x52433b41399296)) (q (w 0x1fec41e847506fa 0x4e409e842b0d76 0xc3c18584fc8273 0x140418a84fe827b) (w 0xb2e4658660828b 0x1d5a09cc1390e6d 0xd6c39184d509be 0x64400c818085fb))))))))) (q (q (q (q (q (q (q (q (w 0x128c18483630936 0x1cb42cc82d906f2 0x1b6200cc4770e42 0x51c09d8699017e) (w 0xbf439c84370d76 0xf9c1d484230e52 0xbcc333886307c6 0xd1c1a1835e8323)) (q (w 0x13fc10e83a285b3 0x25d417182e509fa 0x1454127852b093e 0x15a210ec54b0a8a) (w 0xd7c33b803f00be 0x13f41bb839f06c6 0x16e202fc6f70e42 0x15a2127c72f06ee))) (q (q (w 0xd8c1af803f0036 0xfc02f824e807f 0x232c1f383e30136 0x1c8437b872705e6) (w 0x14ac24f84a3122a 0x8b410e87390a2e 0x64416c80190bd6 0xf8c1f383c30136)) (q (w 0x1fec43187eb0bca 0x1c8439682f30cce 0x108c09c846b06b6 0xcf200cc8cb0e4e) (w 0xf344ba403f86a6 0x64398405f8a8a 0x26e1bd88068033 0x6646580190e6a)))) (q (q (q (w 0x143c286809f076d 0x135c19884bc8273 0x13dc1a581ce8323 0x12ca0e7c4a109e2) (w 0x198210ec34b0686 0x22cc29e40198032 0x664658018845b 0x1072127c51712f5)) (q (w 0xd8216cc1090672 0xc6441942fd863e 0x2b41df43098626 0xefc20c4315883a) (w 0xd0e18c87648673 0x1a6433b80bf12e1 0x50c0a781510db2 0x164400c872b0e4e))) (q (q (w 0xbcc1f140198a9e 0x1a641fa889e8697 0x13a21afc739029e 0xde626184bd036e) (w 0xe7e15281b70529 0x25d22ccc0b70ffd 0xcf420e45eb89be 0x1d5c1df800b015a)) (q (w 0x1354468895a9043 0x130c1ac8964913f 0xc7c2b748b3897a 0x15be20d841d0752) (w 0x106226bc4d70979 0x233c2a54315862a 0x35c09648cf89ba 0x159c2cd408f811e))))) (q (q (q (q (w 0xabc2a540d78302 0x21f4286418189ba 0xaf42a5459b8cce 0xb9422642bd89ba) (w 0xed42b4494b85c6 0x245438f827d035e 0x1cb421384251216 0x131425c86f70e42)) (q (w 0xaf435d41af8966 0x140a13ec4230856 0xebc1a542bd86ee 0x256e26285468697) (w 0x25961ac83530831 0xa524b8c35505d5 0x13842a34979820a 0x25f615282c692f7))) (q (q (w 0x193a4bfc13b0db1 0xa7c284464f863e 0xf8c327840c8a13 0xc52327c5f10bfa) (w 0x260649588b305ca 0x260e1b7830d0601 0xc7602c831d0e31 0x1c624c2c32d0629)) (q (w 0xea421080dd09a2 0x24ec176805907c6 0x702268c36f06e2 0x1b437c471983ae) (w 0x1314236406d80de 0x1be626e854688db 0x261e1e983cd1029 0x1d9a4c4c2e51309)))) (q (q (q (w 0x26024c5c12b01c2 0x184c27a49818666 0x130c0218370931b 0xcbc26b498f866e) (w 0x105e0568416865f 0x135e1998815083a 0x2b41f1831d1039 0x205420e83a901ba)) (q (w 0x16542e9481d8666 0x174e470852a8b2b 0x1caa327c3af0c9d 0x8417c42cb8596) (w 0xd4c27e40218932 0xc242f482ea9323 0xd4c32945e989aa 0x26464c887648ca7))) (q (q (w 0x6c2329c6530b71 0x3bc30d49938b5a 0x942269c0dd09a6 0xfbc23a425184d2) (w 0x16442f8881c8c37 0x1cac23a86170c16 0xb2c21184d706ee 0x232c40ec0190e4a)) (q (w 0xb2c21487290e4e 0xeec20d49958e56 0x15741838876932f 0x3141f0803d092e) (w 0x106c06e88850256 0x143c286809f0752 0xc7c25c84b30a6e 0x11dc23a837709a2)))))) (q (q (q (q (q (w 0x15c42fc894711ee 0x1fec46f86670c16 0x1cb439884811002 0x10bc21186f70e42) (w 0xb2c21487290866 0x1ccc00c87250e56 0x1cdc39c89950e4e 0x1aec4bf872b1196)) (q (w 0x1cac39c82cb086e 0x1c7c11a84d2807b 0x1c436c812b104a 0xcdc0e0407180b2) (w 0x9f448584bd097e 0x1c4036427d89aa 0xddc33b82ed06e6 0x17e423a87f907c6))) (q (q (w 0x20043fd860b0ae2 0x1c94468827d0e6a 0x1cac165803d0032 0x1ca439b8727075e) (w 0x1c617285ea80db 0x24540d783290ad1 0x144c00f82f10132 0x251c47b83e507c6)) (q (w 0x1fec46f85f90c0a 0x1b439987310902 0xf437b87210e5a 0x1cac1658425084e) (w 0x1ca439b8727075e 0x1b6200fc72b1196 0x37418e812b01fe 0x13f439a406d80b2)))) (q (q (q (w 0xbb424b849f09da 0x12cc1bb8373098a 0x251c23b847500da 0x237c333860b0ae2) (w 0x1ccc24088010ff6 0x106420d8815063e 0x1c9416584230e56 0x1cdc398801f0032)) (q (w 0x15bc1bb841680db 0x182c4a388f708ea 0x1ccc240880111be 0x7c40e8726835f) (w 0x108c395806d035e 0x1c9400f803d0596 0x1b639b87310032 0x70414585210a91))) (q (q (w 0x107426188e7015a 0x108c40a8333119e 0xf400f80190e4a 0x125a01ec2cb11a2) (w 0x69c09c85270042 0x1cb41fd88770b2e 0x11dc10e83ef0e42 0x237c333894711ee)) (q (w 0x1cac01e87330902 0x1cc400f80190812 0xb2c03683c50e6e 0x8638982ea803f) (w 0x106201ec2e509c9 0x1b6196884f082e 0xe343fc861309ed 0x6be1d783e4834f))))) (q (q (q (q (w 0x1b6210ec3af07c5 0x1fc213ec72711fa 0x7a165c0bf075e 0x224c1f443078296) (w 0xebc3ad431d881a 0x16f414143c58e4e 0x1ca421683c487c3 0x1ce418386bb003e)) (q (w 0x1c9c1af801e860f 0xc3430e876486bf 0x252c088844d0632 0x26121e2c7230e5e) (w 0xd7c1e283e9887e 0x64392801f1296 0x50c3f443c5860e 0x234428184c30122))) (q (q (w 0x24ec1b78371061e 0x1cbc4a581110666 0xf5c295440d8e46 0x21f43f584970a1a) (w 0x127c240866708ee 0x103439984010e62 0x11341af87270a2e 0xc1c1e2847f087e)) (q (w 0x1c9400f894b0222 0x1ce4391872f0032 0x1b6405f812c860f 0xc1c39b435f8286) (w 0xc341848760860f 0x21bc39443c585c2 0x103600f83d78e6e 0x1a6220bc8030a61)))) (q (q (q (w 0xdcc02c83b104fa 0x11fc036844d061a 0x444183840d0882 0x1c94391872f1296) (w 0x7c0a1801f0032 0x7e2ac872a8033 0x7a13ec5510e71 0x17ca00fc01907ae)) (q (w 0x156400c430792da 0xbac1e487568763 0xefa1ebc4df09aa 0xf5c111440d815e) (w 0xf5e220872f0e46 0xc243ab87110e4d 0x54433b83d705c2 0x110439185570e6a))) (q (q (w 0xec439585510e72 0xc2600f80190e4a 0x42c00288a51145 0x1884455841b0552) (w 0x50c17583d10792 0xe5c03681510296 0x1b639787230882 0x1484301810b0835)) (q (w 0x143fa86210392 0x88416182c5066a 0x13f42e488a303b6 0x1b418c830d118a) (w 0x135c0a1814b02a2 0x1ce439a8441072e 0x15642a885570e56 0x1b600f80190612))))))) (q (q (q (q (q (q (w 0x1cac23f844104f9 0x1b400f80190ab2 0x10642f182fc84fb 0x19ac1af83a90b1a) (w 0x18c0a7869906ee 0x1ce422081430db2 0x19dc392801f0aa2 0x9f42ab87350742)) (q (w 0x1c9c00c85590e56 0x1ce412e873484fb 0x15642a885570e56 0x6400f806d04fa) (w 0x7e0ed85468033 0x1b61c6898d0ff1 0xa52116c4370459 0x182c3fc427d8372))) (q (q (w 0x131c47242fd9002 0x129c25484ce8613 0xec60df829686bf 0x14aa1ebc3fd0cc1) (w 0xebc44a44258a2e 0x2b420c4427843a 0x71c0fb40ad883a 0x113605f88a8887f)) (q (w 0xf3e1e783c90835 0xd2a254c31f06c9 0xd2a268c2f30bc2 0xf8a269c3af0e2e) (w 0xd82209c4131126 0x1cc0fd44d7911e 0x7640ed854a80e7 0xa5405582908a4f)))) (q (q (q (w 0x394231812a8a6f 0x16f61e682368b2f 0x11622f0c07f06e1 0x17ae14f88d51016) (w 0x194a301c8530835 0x240428643438686 0x5b410788ba8c27 0x1fdc47c850c8cd7)) (q (w 0x12640f084b48d77 0x231c30f893109e6 0x16ac0f441e18a9a 0x1c460f0865e8def) (w 0x582389c34f0745 0xf2c4b840a7814e 0xc2c38bc421083a 0x57c0ae81fc8617))) (q (q (w 0x8ce11982828e3f 0x12f2102c1030409 0x12da38cc4c30e32 0xc2c1b8408d811a) (w 0x5f4477430b86ea 0xd64228417d82fe 0x1432390c5490a8e 0x81c33c47238902)) (q (w 0xb242ca82f88e5b 0xe9e1aa83a68593 0x25f22cac8f70a21 0x15dc029472f8436) (w 0xf2c20e40538ac6 0x13922bbc615077e 0x238429d461583b6 0xd9e17f83668eb7))))) (q (q (q (q (w 0xe543b2830f06e5 0x11144b186028fd3 0x2292222c19705c6 0x138c2a547f1872a) (w 0x6b424084b49007 0x101240ec79d1017 0xc3c45244058a9a 0x223e263853a90df)) (q (w 0x2102449c2430169 0xc34452489581d2 0x13c02888ee9153 0x146240850e809f) (w 0x22ae25f83530985 0x233e032806b0ce5 0x233c37080610cf9 0x2396179836291c3))) (q (q (w 0x1ffa473c37f09ed 0x135c23a48f980d6 0x1f3c47d86ce89af 0x1b8407186c09203) (w 0x38c367490b8e7e 0x153a4a5c74d0de2 0x1c2e645418a82 0x1a4b1c7bb001a)) (q (w 0x19d24b6c211041a 0x1bf24b8c211041a 0x25fe3a3800d000e 0x1c0af815d03ed) (w 0x25a24c2c179001a 0x25a60fc81f70082 0x25fa3f9c3af0fe5 0x14dc4b4497f8022)))) (q (q (q (w 0x2616008898492d3 0x17024b4c9690529 0x443758007001a 0xf4c11b498d8dd6) (w 0x26662a589958a8e 0x7da4cdc2570521 0xd5c479499d84b6 0x19321abc4ff0a06)) (q (w 0x10824cfc3af0a2e 0x77414849a1815e 0x6dc2418257097e 0x120e1d7864c836f) (w 0x66e0cf819b03ed 0xabc26e89950301 0x67e0eb899a8303 0x19aa073c0e7046d))) (q (q (w 0x39c28f464d89c2 0xdf41c6877e81cf 0x10a421586d28a3f 0x5d426c88ba932b) (w 0x268e1fe869089b3 0x19024d2c39b0a05 0x10ac35e4641871a 0x168419e49a78e8a)) (q (w 0x10dc3d145a18842 0x1e024cac9950d8a 0x145c3e44087810e 0x1a3c28b868c9353) (w 0x17d62fa81ae9357 0xc8619283210755 0x114a192c35909c9 0x23321d5c2e105c6)))))) (q (q (q (q (q (w 0xc942a448cd932a 0x92e12583258a8e 0x7ea4cac3fd00d9 0x2632015c0250056) (w 0x19ea107c213041e 0x7340c9823d068e 0x13cc29d853909e2 0xb941d141cd8aa6)) (q (w 0x13c625084f2847b 0x14e611d80990361 0x24a233dc2a9058d 0x42a4b3c4d512ce) (w 0xe6c23f49ad8092 0x26be26a85468737 0x106a4d8c8670a91 0x184c24b49b381f6))) (q (q (w 0x26d60d684b48c27 0x1ec24dbc33306e1 0xc724dcc5510ab2 0x232c395431d875e) (w 0x232e1fa869a8e57 0x26ee34c83f50e4d 0x26f60ba81dd1175 0x26fe1f783f50d4d)) (q (w 0x27063c383fd0d45 0x270e17182e50749 0x57607f810302b9 0xb1a4e0c9bf1381) (w 0x7da4e2c20d0572 0xfbc37140438086 0xadc159898c938f 0x10e02181fa9393)))) (q (q (q (w 0x272e110821b1319 0xe861cb83a111c1 0x1f6a3f4c2e10fd1 0x29a19fc2e1067e) (w 0x29e14982950372 0x2736211841b1199 0x15a22f0c93b0bc1 0xbaa4e7c91500ce)) (q (w 0x123c27349d18a3a 0x2566231895889cf 0x19d222dc55308b5 0x15442df46758022) (w 0x11662a984588b7f 0x19320d7c45f035d 0x11841ce464d82ea 0x24de2318936873b))) (q (q (w 0x20924aec46912b9 0x11841a5482588c6 0xc4e18983c48697 0x6da1e2c0330031) (w 0x5cc0c041b782ea 0x18f6009863c8303 0x255a3abc85f0ead 0x154c2f5495788be)) (q (w 0x1c5e0cb87168bd7 0x1362174c2e90889 0x155c409444582da 0x1a5e2a8869689b3) (w 0x25aa37fc2e10dfd 0x121c267481388ce 0x227e16d889e899f 0x104a230c46109a5))))) (q (q (q (q (w 0x156c036441388be 0xd7e242835e80db 0xb2a116c5550459 0x5540be42cb88c6) (w 0x5f624286b882ab 0x2652226c4670899 0x119c3b344638ab2 0x1556232887289a7)) (q (w 0xcea35cc85f1041 0xcee25e84bf0096 0x87233ac1790ce9 0x155c127421d88be) (w 0x5d60ba866a849f 0x109a335c2e1113d 0x1194268442788be 0xc7622f831c89a3))) (q (q (w 0x193a3b3c4651001 0x155c0e7464f88be 0x20860eb84e4839f 0x42a3a3c74712fd) (w 0x1fca085c003000a 0x12623f9c42b01d6 0xc08948738902 0xccc1854113826e)) (q (w 0x9c415a82c6913f 0x1a3a4bfc98512d7 0x1b024cac78306fa 0x71a4e9c67106fa) (w 0x27560fb804303ae 0x26144ebc271058d 0xe6e1d5839a93b3 0xb8447949db8c3a)))) (q (q (q (w 0x134619184d093bb 0x15b62b687f10b69 0x16d613a82710fe9 0x13fe246848f09fd) (w 0x1fc63c182f30f89 0x12f24eac25b13a9 0x224c13349df91a2 0x202449c005004a)) (q (w 0x277425649e19236 0x1834435845893bb 0x2796027808a93c7 0x279e37381510ce5) (w 0x1f124f4c37b06fe 0x10ac34049eb8942 0x8b628b822c93db 0xb941e583a508fd))) (q (q (w 0x146448a43a585c6 0x12f402581c093df 0x1e41b341c1897e 0x8c6118826693e3) (w 0x27ce06580cd0e3d 0x27d6341837f0eed 0x99a4fbc3af0825 0x1ec48949f9816a)) (q (w 0x27ee14f85be9227 0x13a625f88ab09d1 0x1c7a455c4a10f85 0x25b4006871f8022) (w 0x27f6106821102f2 0x25b400680110b95 0x99a4b6c211041a 0x241a4ffc189019a)))))))) (q (q (q (q (q (q (q (w 0x1e1a19bc003066e 0x28063d78797035e 0x12e247fc8ff0f25 0x105425e4a038646) (w 0xa1c1334a0589aa 0x282641585c8940f 0x282e1cc839702a5 0x2612506c2530521)) (q (w 0x12f2507c2a50546 0xa4a508c50106d2 0x5cc46186bf8d7e 0x22e41334a138546) (w 0x285e00280a5142b 0x286626a84411211 0x253a50dc4d51211 0x53c395494f8442))) (q (q (w 0x39c4bd472b9376 0x67c2804a1d89c2 0x161c0934a1f872e 0x255e21689568b0f) (w 0x1ef63dd85170f79 0x44424851712c5 0x1ef63de8007001a 0x58a0faca0d03e9)) (q (w 0x122c003800d0022 0x122e117867482c7 0x28363e785170f99 0x230c510c1ef058d) (w 0x240c3794a238546 0xa54024810c944b 0x2fc0d74a278a6e 0x260c168836e9453)))) (q (q (q (w 0xa4a23ec47d1307 0xde24d0c1071342 0xb5e16b82d305ba 0xde607080df0ad1) (w 0xa3a515c18704cd 0x122a147c2ab045e 0xa5a155c219043e 0x5cc1254a2d814a)) (q (w 0x28be1fa81ae8497 0xc944cc803d046d 0x28c620a8a26807b 0x2662519c97103ed) (w 0x19ec51ac03d03b6 0x28e61038672946f 0x16fa4eec9dd06ad 0xc0251dc5510cb2))) (q (q (w 0x28f6199861d05a2 0xcc14c8a3b0de5 0xaa437a86e7086e 0x14ea51fc2a70d6e) (w 0x154c28b84a10e22 0xab41494711898e 0x119c07486929483 0x20bc2df4a438d46)) (q (w 0x3400885d8948b 0x1aae35580070d56 0x4400680070bd9 0x1c0af45ed8f6a) (w 0x1c3804a478022 0x1c063bc8011001a 0x1b120aac29b02a9 0x4ac412829b81c6))))) (q (q (q (q (w 0x6b404688268ef3 0x1d0c2688740811b 0x13463a5874f0e92 0x29263bb83230f2d) (w 0x220214dc0ef0535 0x15641eb4a4b8ab2 0xf5e01987af0d66 0x3400880071095)) (q (w 0x293e2ac8806949b 0x294607580ef0d6d 0x1a6c36d80bf0e81 0x7a440d882494a7) (w 0x20963d38a4c9037 0x3400880070b95 0x444b14a4d8f66 0x6b4030881a92c7))) (q (q (w 0x1f2434686f31037 0xe661cc850294ab 0x24da52bc06b0259 0xc8c3df49378bfe) (w 0x29661b1836105e6 0x101a52dc4c71369 0xf8420843d187a2 0x101e030812a87c3)) (q (w 0x1843714a5d81de 0x298621785c694bf 0x298e219842f1229 0x26da530c43314c1) (w 0x24443244a6580b2 0x299e035812a9223 0x14ea534c0e30d85 0x2102475c4b511d6)))) (q (q (q (w 0x2202535c85d0666 0x29b6361843706fa 0x1b0a537c2b710e9 0x249c33f4a718296) (w 0x23261bb88c8924f 0x29ba1f4c2e507d1 0x211c0974a6f8566 0x10dc440412f8506)) (q (w 0x154c0198787071a 0x29d64e0866094e7 0x90612182411119 0xc5e18d83170a05) (w 0x14021cec5ff0739 0x51442945ff88f6 0x29e64e0881094ef 0x248a53dc11108fd))) (q (q (w 0x110442042438486 0xcc53c49238066 0x1f6c1d3837094f3 0x1f6e0a786a2874f) (w 0xe6253ec2b910e9 0xad453e4a7f844a 0x1a4033856694fb 0x2a0e26a85009503)) (q (w 0x10fa542c3970a05 0xaf221fc1830086 0x251c25c42bd83fe 0x24fa543c48111be) (w 0x8cc413493f8646 0x7440294233835a 0x2e405e834d0072 0x189c08c82830a7e)))))) (q (q (q (q (q (w 0x16442c2857310d6 0x38c14f86170c1a 0x1b4428b86d28073 0x4661f7847080a7) (w 0x3c62b1858101e1 0x5ec0f181fb0031 0x298a0e8c1ff00b2 0x78e23884750712)) (q (w 0x7f21a6c0610ffd 0x274c30d458180f6 0x10dc4ca861a8b0b 0x1a2a08cc1190b0a) (w 0x147e28f867d06f6 0x1ffc2f283dd06c5 0x188a2c2c7fb100e 0x16542c4460d81ca))) (q (q (w 0x17d22cac597075e 0x74078461b8852 0xf941f3809d0076 0x16442f8863f025a) (w 0x7605f86170c16 0x291a01dc0bf14ad 0x245204ec179001a 0xf6420740f186f2)) (q (w 0x3408646058c0a 0x1a44e746238022 0x165c1da83c10682 0xc142c8840f0822) (w 0x22042a786611122 0xd06072842b11be 0x135434443b58f26 0x1b43e643c18d16)))) (q (q (q (w 0x1814442467d8d1a 0x181621586610ff6 0xf92306c42b0c19 0x198444285f90816) (w 0x1afc148440b8ff6 0x1eee3dd89628d7f 0x2452440c51f100d 0x12ec01f49639316)) (q (w 0x122c35f403f8096 0x1a3c2148680939f 0x1b3c072879e948f 0xe761ce859694af) (w 0x188e04e8623052d 0x10d621a84311229 0x2212531c17b03d9 0x1812544c8f91216))) (q (q (w 0x6b42db40ef81de 0x1224242852a8c0b 0x1e141da86c2890b 0xed63aa87890e06) (w 0x107a244c6750c45 0xb7c16982dd08aa 0x13942a542d585aa 0x1e041f7842485bf)) (q (w 0x1c00885d6883f 0x442e84425801a 0x203a311c00d000e 0x203e38a87b70ed2) (w 0xa12545c3ad0b89 0x1bb246ec51311ba 0x242a546c6e111ca 0x147c546812b0b0a))))) (q (q (q (q (w 0x16440a3814d11c2 0x161633485e30a9e 0x21e401e82210ce9 0xae450e4a8d8552) (w 0x2a460a386c6951f 0x1e52549c0e30255 0x2042536c67f14da 0x29743444a9587de)) (q (w 0x2a4a52ec74b0dde 0x1df437786cd00d6 0x1ac3bc4a938e96 0x2a5e3a187750dca) (w 0x274a51cca390de1 0x2a66403899511f6 0x1df254bc597152d 0x1f1a54dc73f104e))) (q (q (w 0x1dca54ec74d035a 0x5cc1134a6d94da 0x29543a74a9f82de 0x1cb6396874c94ab) (w 0x1b1c37380e312b9 0x1af2550c147027e 0x239a54bc779152e 0x29cc33f4aa38fc6)) (q (w 0x29ce3c886c30f2a 0x81c33c80e30ce1 0x29a43a04aa59296 0x27d42a9883e94d3) (w 0x1eb43c387b10f52 0xfbc0d345538eee 0x28e437886730dc6 0x297652e879c907f)))) (q (q (q (w 0x1a0a405c80b0d95 0x25ba553c061029a 0x25be3c2867f00c2 0xb1a554c2210cf5) (w 0x2fc2054aab8436 0xd3433f440b87e2 0x340038708955b 0x3bc3cd47098022)) (q (w 0x54a077c7490d96 0x188a557c2c7044a 0x29a453346238f72 0xff43504a678ee6) (w 0x2ace04e82909563 0x19ba384c7990e11 0x11cc558837d07fa 0x15fc047447388e2))) (q (q (w 0x274492408f8b22 0x1ad22bfc8790916 0x242c31f479987fa 0x2fc3134ab18d42) (w 0x1b0421b8782956b 0x2ae6030812c956f 0x2aee3e784370d9d 0x19ba55cc0bf1571)) (q (w 0x2af6095863f00c2 0x101e33f84070dc5 0xb5255fc6970f41 0x282c280400f801e) (w 0x1e5442186d285ab 0x233453a4ac18d6a 0x1e5447f853c94eb 0x2214431890c8a7b))))))) (q (q (q (q (q (q (w 0x207a486c0bf0cce 0x207e33387ff10c6 0x263c561c3330e31 0x2b1e05f881e958b) (w 0x5f427e829d1209 0x1bca482c52b093e 0x13b42954ac98d2e 0x2b2e33387eb0cca)) (q (w 0x1e0c03587f10899 0x201c1bb881e959b 0xfc4433890c903f 0x2b4647c8774959f) (w 0x702547c173151d 0x2a3c4688ad389aa 0x6bc43283b895ab 0x23e439f87750f02))) (q (q (w 0xee605f83f1159e 0x1c643bac91b066d 0xfc440f48658666 0x2b421dcc3b9017e) (w 0x2fc1f88acd0c5a 0x1e7c30d87cc959b 0x207c566461b8f9e 0x2b3605f83f1159e)) (q (w 0x89c0488095136d 0x604261809d13ae 0xaa443c833311a2 0x122c509803c812b) (w 0x2aba568c2a910f2 0x9c45098967023a 0x122c1488293013a 0x2b5e1548879151e)))) (q (q (q (w 0x285c11381490219 0xa4c13889d7037e 0x60424587090522 0x208256cc2a910f2) (w 0xa4c484848b09c6 0x198406e84230316 0x2b5c2058ad9110a 0x2b341548879159e)) (q (w 0x34423581df0772 0x1872567c0bf07e2 0xba42064ad986ee 0x3ec22489b30526) (w 0x1e7c00e87f8881b 0x103434087070eb2 0x8840a981150816 0x2b34154867b043e))) (q (q (w 0x2b3c13a83b904f6 0x76068846b07e2 0x45621b80e30bd5 0xee63c0837d0d19) (w 0x1e443c688ff09b1 0x1f32205c9c107e3 0x2ada2f5c7cf0d2e 0x1c1e238847506f6)) (q (w 0x14c4029843713d5 0x14c633387eb1022 0x1d6602987f70d95 0x26ce3a881ad0f95) (w 0x14c623885310bd5 0x195c135842f1209 0x19841bb83470c92 0x145c40388011022))))) (q (q (q (q (w 0x1d044e0878d0816 0x1e4c3ca87030eaa 0x2b3600e80d108d6 0x284a567c5170a75) (w 0xaac4be4a13845e 0x26c380497d8916 0x26ac3fb4adb8c46 0x1eca406c80d0d16)) (q (w 0x188c24587bd09b2 0x278c2384add845e 0x1f443e486d1086e 0xa4c110848a93c7) (w 0x1b0c15380fb058e 0x1e4421b87850e5e 0x1364330862d04d2 0x1e2c3c688ff1022))) (q (q (w 0xff4566801d0f2a 0x2aae15c8aaa959b 0x21d256fc2430169 0x9d45544ae1951e) (w 0x25d256bcad71553 0x12d426285b905c6 0x1204211894706ee 0x198446f8807035a)) (q (w 0x2b5c56987410f1e 0x2344547878b0f1a 0x34423581df0f26 0x1e2e1fe8acd003a) (w 0x1be200fc01f0649 0x128420b46f98572 0x2b963c6879115c7 0x26e3c8809b0ee5)))) (q (q (q (w 0xae426e80e70df1 0x741fe809a81cf 0x10c416446f98f16 0x126424b86c302fe) (w 0x26d433f84ed0292 0x251c23b838d0702 0x201c3308481070e 0x1d043c788df0cce)) (q (w 0x1e243c9878d0f22 0xe064d3874282ff 0x1c640a483330769 0xddc1c6898f0cfe) (w 0x23443c8817f100e 0x1be41fe835b03be 0xed2276c78b003a 0x19fc0a4821f012a))) (q (q (w 0x77c33d81ff034e 0x9d443a47738f22 0x1dce0c0877304e2 0x2b9451a82690cf5) (w 0x1e4425087731426 0xff40ef82a90f1a 0x2b343c584ed0df2 0x240c482401d803a)) (q (w 0x195c56486f304d6 0xddc219842f0c92 0x1bb452786611002 0x1b6c37a86d50dba) (w 0x59a219c01d07fa 0x2984267853b053a 0x9ac1c3842f0cae 0x293c330880104da)))))) (q (q (q (q (q (w 0x1b5436e89030d2e 0x1bcc1fe86f50dd2 0x2b2c237429d8de2 0xa72217c7fb107a) (w 0xa7600e86db0866 0x10ce55589351319 0x131421982210a01 0x2b5437788b5136a)) (q (w 0x10ce37686db03be 0x59c101894509e1 0x146428d826d0b8e 0x13641c384170a2a) (w 0xd1c21986f10942 0x293c33083770846 0xa7437486d50dba 0x251c400862f07fa))) (q (q (w 0x7437686f311be 0xae44bd86f08407 0x20444c684a10a2a 0x9a41388275082e) (w 0xa741fe86ed0406 0xe343784203803a 0x52411786731396 0x28fc07d82c70526)) (q (w 0x11d437284370d6e 0x1fec41e862d0cc2 0x240c26c40fb88d6 0x3ee4e380fa853b) (w 0x11be00e86f50406 0x11bc13483fd1591 0x182a237c01d0dea 0x1b841bd84750ece)))) (q (q (q (w 0x285c08686e3012a 0x2b444928293037e 0x52410c821f12fa 0x1bac25081a70ce6) (w 0x1bc4154867b03fe 0x344101846f15ae 0x7437681df08d6 0x1bc2276c01d138e)) (q (w 0xff43768ad715c6 0x80c23784ed04d2 0x11ac0ef80d1003a 0x80e0ed8226803b) (w 0x101a237c81f1511 0x238454b44ed94d2 0x1d9e250886c8df3 0x1a8c4e084d303c5))) (q (q (w 0x182c2b8812b01da 0x19bc03088010ff6 0x1a5434e869b0d6a 0x3b600e846b0d52) (w 0x4620f1c02f1171 0xddc46684ed158a 0x201c330860b0ae2 0x11ac0ef88010ff6)) (q (w 0x1dce1f784ec89a7 0x23440a384d30ffa 0x10dc34840ed81da 0x524269c9c10cc2) (w 0x3b40a6846b0d6a 0x45436540ed803a 0x1f043a487c50f7e 0x1f1c5068050822b))))) (q (q (w 0x131c4d4478b8f9a 0x1efc28b888e8ffb 0x21b63e087c50f86 0x5f2283c5070fa1) (w 0x8ec1a284cd075a 0x26d42cd850f0a56 0x120428b8697150e 0x1a8c4e086b3035a)) (w 0x1a6c35a86af0d5a 0x200432486950d3a 0x241646f88f7128e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(7,76170591763462193147003036),(8,1026919682631073939),(10,657604719695413264),(12,11677712430),(14,5829747641377144299545),(15,9335151511563211866289),(16,76473450448206100537344194),(21,96768768532615),(25,1835103),(26,4706014259679983407852216439144582),(28,3936255772883612713417317975465829321886867472),(29,86441664482188444832096281),(30,9335133493863080427692),(31,130305953980587),(33,96768768655499),(39,16616688715103144019930474951534026758),(40,13651113095330943262770),(41,138548935041052),(47,139104060408019),(54,34156139337734042256015377),(56,139104395952333),(57,932341891634348177),(58,120410416078987),(67,138552290484302),(70,32644945066125572801159182),(71,8782516118010110126727959729545230),(74,626470204098535413623326884008),(77,72543149811950203743961174),(78,1026919682631098536),(80,116560246309013),(83,58639839069350577686372486),(86,120960977551507),(89,32342381569822541354450958),(90,102266662445202),(107,163421989308510949497330810886),(115,139103992971437),(116,1302623),(118,5111749108159565435285543680598047),(119,4422025854443508104756665328001055),(120,16617053857906804222867422093791944710),(121,1135030266098114719),(125,463045191110182152524817743902),(133,837756402579759239),(135,981886983952629915),(136,8412728724089973891266),(137,65893320073950822701056135),(138,5111761502068101268235509049974815),(140,7140032164530623563781103084617815),(143,68917073748282960456048834),(148,28413003779752411055472662),(151,232750863449850680044907839502),(156,916177787583101432530488442964),(158,132506990485703),(162,132506990485680),(170,140212951860164038754699212614269315203082),(171,10994736881380184383498),(174,8080547694432385982598),(175,873792345753075846),(176,873796743799586950),(177,124806650757288),(179,14905419600110310195234),(180,873791246241448070),(181,873797843311214726),(186,132506990272685),(188,107214464712872),(190,259998541189180248672323338274),(191,39881586417947114497474282910185537583),(192,139103993028781),(194,1085491220020134095),(197,139100771664026),(200,1085496717980950733),(203,14698438810),(205,101716571013289),(207,1067456478330691757),(211,316946806048821131826755403793),(215,12618090910408166268950),(216,1378133375302656018),(219,129205167136941),(224,8707921672960638042284),(225,1053944579064430763),(226,1053937981860438154),(227,1053944578930204810),(228,1053943479552794762),(230,34714767393885933500583382057903757640672481845282),(231,500916249433730844048614312445708524388418),(232,51680335159311),(240,8620303888645783627377463232553007),(241,109413085282471),(242,20771479611374824904953459660200058906),(250,56826413437433838415724686),(257,8855504605810728960144),(258,8265127720761850642528),(263,8892141388779454971934),(270,12618090910408166268998),(273,139104060408025),(278,37783175050994961713954845),(280,828761848379785363),(281,32340979549718945017839630),(283,16443408564),(286,8265100726655300206736),(288,132503299317935),(289,139102986346675),(290,8265123215508995563547),(293,9335133493863080468661),(295,14020088509202183315548),(296,1693488162481897560),(302,9335137992516986142927),(318,846779546028163211),(327,842272647530389658),(333,981870484633411611),(334,623969536612966536743807025182),(341,1026923531391606929),(350,132506721067057),(356,247614002861602096447494873094),(357,34759975017706601956188174),(362,72846488427326089177825432),(363,1135039063264878779),(364,1058466873409495179),(367,76473413581743948660441260),(372,1139531116543705242),(380,12027664488512367419398),(381,2068998919981883390543564107759622),(382,4722875442960160981009),(384,936862535504167106),(387,1544798451580813394),(388,316950433158366410535554383914),(389,68916852324294334302339214),(392,7342632900436203716742),(393,9335137988668561154249),(394,120960977633482),(395,132504641470601),(398,34760011924705551143452694),(400,2028466291749516073564784185065478),(402,9335151511563211866284),(405,12175256455500821782538),(407,1085496717980852429),(411,129206508961931),(412,990912328773484690),(413,8707921672962785788108),(414,1053955576194228362),(415,8634058125027780444298),(416,174243681544441050604823563028229368569885),(417,623994626214566606479017214155),(421,103367400792108542938767439),(422,4722789847075221848081),(427,9298244509318241452204),(431,309519165997612314212440637474),(435,1085481323139809415),(437,113647919311264158533222456),(444,123615100178952994481725446),(448,8265123232005697019962),(460,1085495067438088337),(461,41875570492507998084282132150068199580),(462,32342160285471891861512206),(463,129205167038618),(464,8892344068353730928655),(466,72543851184605551442641040),(467,72543814313632103021019278),(469,1135028616763613340),(472,1058448728715903115),(474,539789009958194154110150107167),(475,12470404365078758055954),(476,927820695726727249),(478,14631469267),(479,14228807826),(480,9335119933581074186256),(482,15033810990),(487,120411087610010),(488,134704738664600),(491,123155503792220),(496,232760536037143348928926007322),(500,123709756661965),(504,1135039053801652310),(512,76171219020335037466517712),(513,264948790558054204299589271594),(514,13872419970023470596121),(515,86444025922143307369406490),(517,9298240000215686561878),(518,1139531114865975453),(521,27506309415048039130251290),(523,576517933217022008),(527,930993173945245610130820227150),(530,8412526040113757782044),(531,34760011924706101771681818),(535,316950433269073892727017144408),(537,60152698855650764651829930597785395230),(538,123314123386407213708361757),(543,8633913992795529773225),(546,132506923172013),(550,3247018808625449869326),(556,14020088508102268911676),(557,13577366650333239574576),(558,38689205292379182997913622),(560,284757342233196325944452268058),(561,34156139337734039571472401),(566,15385651980962586591324),(567,253196336406467809044877711510035463659542),(569,871572052945076654060780372060),(571,3449191),(574,123709622444234),(577,2596457949340327102683570799861789),(578,206716776783960),(580,564566551271195428713596698780),(581,1026923531391565992),(584,16443400371),(590,114363102093451),(596,12323339323644685369358),(598,15638003880),(600,4650209049288385189583074884517069763633700946),(615,2535581007851665260734022372622370),(616,70730204065589858589425678),(617,554644291315202061578615373848),(619,316941969976567251742034051086),(620,522479686094930008),(621,139104597278907),(626,1080994218401956012),(627,1135037413930541228),(628,9298240006267967209642),(630,5801229708097317810210055282614303),(632,13577380161132188983344),(639,16175112368),(643,1134975283670835283),(644,63145348290971402350547985950191345693),(655,1080977169931051089),(656,16443400338),(659,139102986313901),(664,7140032174806492958430814400086072),(667,103366643761299),(668,1378133375638200343),(670,14020660473500275490876),(672,4722789854223926706218),(679,28992077918),(681,623994323614077702016038846478),(682,255042247670909128711262617617),(686,14351864145614343323654),(687,8412728729038447247554),(688,14499438098204019736582),(689,14647012050793696149510),(690,14499591230488700059682),(691,14942159955973048975366),(692,15089733908562725388294),(693,13872528067959399579673),(694,8892262999713289330822),(695,7505387898412236316570225952514146),(696,3514655),(697,3547451),(698,1715930838837313578),(699,8080583734224185606283),(702,3514641),(703,9334899280843396972712),(704,932341341542989959),(706,39881018510487281260537985697099472943),(707,13614120481806797160462),(711,4722789864667407925265),(712,3547423),(713,9298167940976341516444),(714,287236849089221406437960556558),(715,1288079523287638030),(716,680113918785609742),(717,4722888963654916227154),(720,8634062630277010899082),(723,3481903),(725,3547439),(729,3350841),(730,101716503920686),(731,4722789854223926640666),(732,1085497267870892232),(734,16443400372),(735,1711436585595797564),(736,711649014735487006),(737,2777395),(738,2028448957264014187361744988487686),(739,14942313105852063088706),(740,1085491219147604166),(741,80273610948710),(742,80273610948722),(743,1010196855158188369478356107330),(744,1080944184179867760),(745,1715941834557816920),(746,12064467880474358923270),(747,702641815480746012),(748,684627416971264024),(750,3383631),(752,62871780481830025683927178),(753,3481935),(754,3514703),(756,76473450479740094625972418),(757,9298239938639143043128),(758,1053941280395296874),(760,3383639),(762,2596433184796368979650289248952342),(764,3514711),(766,3383643),(767,1085497267669672112),(769,76472970792326687394119834),(770,38689574254271261716111386),(772,15637995687),(774,316941969976580766935741079574),(777,35063091988392191936053318),(778,1080994218401956017),(780,8633913992245169733770),(781,41875550185310273284532711086495555606),(782,1058466322915647686),(783,3481959),(784,1139544861244612796),(785,1080962878159519856),(787,10551960980964509982742),(789,8855419025868775497821),(790,68725987041368),(792,623994624443480996675914637468),(794,24764219486),(795,1085491219147604103),(798,8634008574433944559759),(799,1288077324264357913),(800,34155954870293303012827153),(802,287236849347507371761057022026),(803,1544791853705740358),(806,139104395583661),(807,1022601344229814078840305811543),(809,76171219020332837100937416),(810,76171219020332837100945608),(812,25569525854),(813,936862535235461255),(816,576514084926357592),(817,3383667),(818,4722929496601989464156),(819,28186771550),(820,28455207006),(821,9335137998014477091017),(822,11585118278274758623261),(826,1026919683100868776),(829,139100771778736),(830,594254744392832749500025733168),(843,563013181648863288),(847,4722789871818260496410),(853,810742502202212376),(860,8634067138824843673804),(861,35063092028924588582436946),(863,8633923006042299809964),(875,539798683541831705747122258066),(891,1950085030084952078),(892,47524322924691855586526044426099613727),(894,837749804301860922),(895,986402681496641730),(896,927840490828922958),(898,3579060201952221806617),(899,7140032164530623491715262709481560),(900,981883686357368922),(902,1292566082363932698),(904,2535585960821596911726325303574575),(905,8265082710607321956496),(907,8412701700842472407194),(908,8670987639222433071242),(910,1135006073687965820),(911,4624869764775942602002249773301894),(912,76473561110659443088392348),(913,13651113095330943262802),(917,11677671470),(918,8855274904080005603375),(919,132503702012077),(926,26296350451642499535708185),(931,837768498281513018),(939,8634067138824709456076),(940,13873086536305171169308),(941,13909421561056567590972),(944,8634058125577939419334),(946,9298244509318241714380),(947,111225898279992142969823249),(950,1053937981860438159),(953,47523673768733227501254288074923696159),(954,129207784562827),(956,86446239585475346231975950),(965,111834936554358909220741170),(972,1134990677303369817),(989,98967590600818),(990,1135006073687965813),(1001,8264925050529462878257),(1002,196819561537603),(1003,196819561537571),(1004,68916778559838786648817806),(1005,15100198936),(1006,11142049619144025038865),(1007,3383655),(1008,3383583),(1009,123152886472800),(1010,123155503693913),(1011,1080987066072694873),(1012,9298244509316563935374),(1013,3449209),(1014,3088753),(1015,3383599),(1016,1135020364117237831),(1017,316947410253449497213042909213),(1018,810743601982406702),(1019,1693417239149863000),(1020,12987016787982040104977),(1021,28723642462),(1022,1053911040134094957),(1023,576512431430483982),(1024,27717009502),(1025,1139531665762648237),(1026,9298244482926741102748),(1027,576514084926324816),(1028,4280153588489935061062),(1029,896315740792817874105564258332),(1030,931007080724327415421294223376),(1031,594245071879327059109264850984),(1032,576524530286788664),(1033,391858249638551566),(1034,1058466873409683663),(1035,15839617219),(1036,1661887643308867626),(1037,32342123247851515010080785),(1038,7342811698350990658017191619158063),(1039,512545865469466838990804213782),(1040,1080994218401956011),(1041,986391685037965471),(1042,1008905284121591904),(1043,11142315338119512449038),(1044,747772005199160331514836926478),(1045,15637995688),(1046,38689795678274732215959600),(1047,1715930288477519914),(1048,1364642366220353550),(1049,1139543212648366288),(1050,28411527860064937010446350),(1051,80273610948694),(1052,16443449524),(1053,851267201528725534),(1054,3514721),(1055,4868169537454867422951422235631646),(1056,14631026783),(1057,10551947485558790660121),(1058,3416379),(1059,2580767),(1060,1134987379708313724),(1061,1008886590141939808),(1062,9335079445721964413122),(1063,1139531116141191322),(1064,67705712620638843091812430),(1065,9335079443522806939842),(1066,132506990739625),(1067,8264857495984155508782),(1068,13356005721448725102666),(1069,138549069316191),(1070,13825720415),(1071,14765744323),(1072,16980418780),(1073,3449175),(1074,8670987648569691291822),(1075,995365892903387224),(1076,76472970792326687528386754),(1077,3416445),(1078,114857251103395483231240252),(1079,15637995654),(1080,1135006074023149614),(1081,13208386729564038815782),(1082,98967590600790),(1083,14315123807345938333762),(1084,16980418748),(1085,62871780463815627778539664),(1086,3449203),(1087,846779546229497995),(1088,72543149884024840413495384),(1089,986391133402873998),(1090,576512431430516758),(1091,67706745750898610778406958),(1092,1058448728581857446),(1093,97318457368710),(1094,132503769120943),(1095,114852675792886373922201660),(1096,3416411),(1097,6973707030559112421511),(1098,1785951),(1099,138549069357086),(1100,9298172437973059895374),(1101,2744607),(1102,123155906568222),(1103,71032804604059206437519502),(1104,95668115595310),(1105,62871780463815627174445190),(1106,13423403142),(1107,15369224287),(1108,14564253830),(1109,7651336297),(1110,13087522911),(1111,8892344067255361183910),(1112,1612350795918393382),(1113,9298240006267967611082),(1114,1053929181136314398),(1115,8634085096041432768608),(1116,95668787273862),(1117,1085497267870630056),(1118,11745435790),(1119,837756402579324955),(1120,16107962497),(1121,12550840490),(1122,132505715417264),(1123,3481969),(1124,15680673785351567638576),(1125,837753099548024890),(1126,1135030266030686301),(1127,711647911263723535),(1128,227),(1129,1080987070167130256),(1130,94905289007684416478355482),(1131,3383659),(1132,37783175123059703584325706),(1133,114852675792886373586575389),(1134,34760233245086644238106650),(1135,27918336094),(1136,927828394320977935),(1137,13392912720395093475376),(1138,100949106390486919353589774),(1139,111225898279992691517685777),(1140,1661887643309064234),(1141,316950433269051380226706604074),(1142,1715930838837510218),(1143,2028404384168011861222355525255174),(1144,13872528067409711112248),(1145,1135037413930401964),(1146,76171219020335036056862892),(1147,3416435),(1148,4722789864668481708054),(1149,4722929486155689426973),(1150,4722789869065454428174),(1151,16912392278),(1152,623994321104969209628485992536),(1153,1134993975368638494),(1154,5111746643765315276635532264071192),(1155,113813010628742),(1156,139104060407995),(1157,7600896314770914394139),(1158,544759810696981091521898209305),(1159,1058466322848006215),(1160,1697916440328028202),(1161,936862533691826311),(1162,15052993570294320398402),(1163,13355960682153647882282),(1164,72846488503903778604712080),(1165,129207784038539),(1166,1139543212648317098),(1167,96218677100679),(1168,139104060407925),(1169,139103053267039),(1170,139100771729578),(1171,911167394966421455234942025776),(1172,1139544862318485724),(1173,76171182131347190535807180),(1174,139102986403957),(1175,990912328639144083),(1176,3481963),(1177,4722789853673566847002),(1178,139104060407989),(1179,10588994098295986184221),(1180,103915594293390),(1181,114363102478471),(1182,139102986403949),(1183,109411771653779054783848495),(1184,1634839654044090394),(1185,32644945066126123295170586),(1186,139104597278829),(1187,3416427),(1188,4722789869065454436377),(1189,8855274911783164182555),(1190,70730204164734479723225288),(1191,16174776489),(1192,132503769120937),(1193,130307229155533),(1194,1612350795918622790),(1195,309519769796358240940650086425),(1196,12765561280205473407007),(1197,139104597016685),(1198,1288072926217846801),(1199,12654889789973900476430),(1200,129207784521837),(1201,3189142691956841212730171111923271792528171022),(1202,130306826453197),(1203,1139543212648267957),(1204,7158183480145401471146),(1205,16980025520),(1206,1026919682966675558),(1207,539785383180721795023079989277),(1208,68915929865480813361356946),(1209,2974039),(1210,139104060408020),(1211,15827882929327721611344),(1212,986391685037899935),(1215,9335079418780842295464),(1216,9298240006267967594703),(1217,119310971953354),(1218,8412526042313250930856),(1219,1103511116020621519),(1220,120960977592525),(1221,8296213658008971232580548327350286),(1222,810742502202261534),(1223,1058470171206344843),(1224,9298244509318241714379),(1225,1801471740275482642),(1226,9298086833846011830353),(1227,990912328840200339),(1228,139104060145844),(1229,103366643884202),(1230,101716638163114),(1231,316950433232094832887673085981),(1232,986399381686542483),(1233,702645111263797276),(1234,72846340947976033335263408),(1235,8264979100320718872634),(1237,138548129734672),(1238,7490215850328657715346),(1239,1139544862318485692),(1240,76473560948480370761515096),(1241,9298212957725321977899),(1242,13355929156955920621615),(1243,1058466322915647630),(1244,16913268865),(1245,95667712892974),(1246,1085471425857691816),(1247,123155503587415),(1248,15033630809),(1249,1080981022584717456),(1250,139100570378413),(1251,86867928883230),(1252,851272699154243614),(1253,1085466478122352670),(1254,9298167934925336166493),(1255,70730573009532964237050024),(1256,76473598022154291630325941),(1257,7600761199081552486428),(1258,8744810635518130127023),(1259,12617949360),(1260,8412562071110269894824),(1261,23021338347661456369435631926623548306756984127644),(1262,76171219033846932370194600),(1263,15839617226),(1264,71032730758509175053082758),(1265,41875428337348086576982048854042673212),(1266,24846642980786600741069597676290925960651509661702),(1267,86867861291024),(1268,711630868967972894),(1269,138546787524713),(1270,8043428987816261165072),(1271,123314750656774361684967490),(1272,1085481323139948679),(1273,7158124917955404873866),(1274,8265069165717538734161),(1275,34759975017706604842237978),(1276,6863017556718577172626),(1277,14020088509200773636125),(1278,1026919682966675598),(1279,828760199716397191),(1280,12618581872587074895894),(1281,13355924648408021327914),(1282,76473450479738995382902939),(1283,6973711534159075524758),(1284,8892380105950132519080),(1285,8892272009660182266008),(1286,138554572185712),(1287,8412566580757278351528),(1288,72846488553454369823391887),(1289,128655411290286),(1290,6789203555527574077574),(1291,6789203555527574118547),(1292,9335137998014946959547),(1293,1139543212648267963),(1294,1139543209493823661),(1295,596755108650705441454908899501),(1296,846777896760860839),(1297,842274297536176295),(1298,138549069258782),(1299,65893947393870761792094364),(1300,103367400738063698075312153),(1301,828760199313670279),(1302,842270998262898835),(1303,12618090910408098652182),(1304,547230857286301562250231775387),(1305,564559297458018821956389093522),(1306,9335133493863080427697),(1307,76473413581726355333513396),(1308,8855148803289835233310),(1309,563013181648896060),(1310,1058466322915647688),(1311,1008910232930467870),(1312,1139513522210095258),(1313,10201325592),(1314,309519770386703624433381638186),(1315,9298140877039728304144),(1316,8265123242997524987979),(1317,53332622934096),(1318,98967590600806),(1319,53332622901328),(1320,711654509138894875),(1321,837756402310529047),(1322,579412159265989757226243719215),(1323,8855419025868774957083),(1324,827014671871479240696946876430),(1325,109412398870107956040917039),(1326,5801348568476083368658189708673071),(1327,711616023278788623),(1329,1360178899841269774),(1330,1058466322915647503),(1331,708163969013839079289437675551),(1332,837755298369495067),(1333,129206240657503),(1334,623984045235574551670631940182),(1335,103915124400214),(1336,15100198940),(1337,9298240000215955406934),(1338,623989487689213139033650896990),(1339,626470506366924345523415040176),(1340,1008889888005587000),(1341,68917073743777711762563266),(1342,139100905865302),(1343,132506722099345),(1344,122406174417886809864421391),(1345,1139543212648169648),(1346,1085495068646301872),(1347,38689869460746878073782314),(1349,156546505898354161178027518096747805097990),(1350,76473192009123889749041324),(1351,16980517037),(1352,123155570753564),(1353,5801348564849305909820899254321199),(1354,4722888953759043084344),(1356,623984045235574551670631940184),(1357,747786513489713412628992614414),(1358,8855491099955487432747),(1359,1080963428250927248),(1360,86446460932894532718518289),(1361,911191573482813743968937181201),(1362,4868238866329340970683740094455835),(1363,8264830448544579313679),(1364,139104395681961),(1365,139104395657389),(1366,43526052295995167061827606),(1367,72846045619904325275058328),(1368,5801279234161443803774831741747231),(1369,68915708536077676061229224),(1370,86441664482177448642060313),(1371,9298086840441269624910),(1372,86441664482170851572260881),(1373,9298239962829606887517),(1374,708147646965468552576171761690),(1375,8043343417773872840760),(1376,86447493964104248681259039),(1377,71032730817082911062605962),(1378,71032730817083462227804334),(1379,515045622976673121036795109401),(1383,14020102025498757791804),(1385,76473450479738993033724076),(1386,1139543212647989422),(1387,76473450430177955850469528),(1388,1058466322848464977),(1389,4868288390580594797715380348108888),(1390,623994322248897058769587650648),(1391,1139531664487506066),(1392,1139543208956854358),(1393,4722875446258695864376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1302394,get4 s1302394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1302394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec06d80a104cd 0xb8c18783190636 0x2863b2848d0caa 0x1843b3894b0255) (w 0x1bfc0508115101a 0x2dc1bb88cd001e 0x11bc52786610232 0x182c0ef84ed0ee6)) (q (w 0x15c440086490c5e 0x7448281470ff6 0x1e52007c0ed08d6 0xfbc361853d086e) (w 0x24140a6800e8143 0x3e00e846b01da 0x3c00e81470d25 0x10dc14f8a3a81db))) (q (q (w 0x1bd437980ed0d6e 0x29e2007c00f0db6 0x1acc28b826908d6 0x7413b80ed8d6a) (w 0x1f74337400f801e 0xaec163814903fe 0x9d454786aa822b 0x16ac08a831b84e2)) (q (w 0x2b5435781ad0a9e 0x740ef86930d36 0x18bc3b34115801e 0x1dce40086ad08df) (w 0x45435881490cde 0x1aba08ac01d028e 0x2abc14c8ad50c0a 0x1a4c34880e303be)))) (q (q (q (w 0x3c235831b0d36 0x1c6218dc01d022a 0x55219bc333066e 0x16dc24c80990456) (w 0x1abc0d684811266 0x1ab446884a1066e 0x16403580670d42 0x1a942b884770256)) (q (w 0xd0444287fb0cce 0x1a5435481df0d66 0x45434880e30d3a 0xc6c358869b0d26) (w 0x16145334099803a 0x17120aac7fb0ae2 0x12841e387d70faa 0x3bc3fb838700ce))) (q (q (w 0x1c64199862b0ef2 0xd1c06280c3131e 0x201c242881f06ee 0x200432483ef0cc2) (w 0x199c23b87fb0ae2 0x53427640ef83be 0xddc56287428637 0x3bc3308807134e)) (q (w 0x15c40aa831b07de 0x77c468846b0ff6 0x45400781df15aa 0x12042b740ef8132) (w 0x4ac06e88bf02ab 0x2a4c47086f90772 0x1b440aa86cc8773 0xf1e06e88bf01c6))))) (q (q (q (q (w 0x1a3418f81ad122d 0x1841b886890d0e 0xf1c095458580b2 0x258a1e3c5850ef2) (w 0x19e421880610712 0xf1c37d873b0d7a 0xd1c1bb84230772 0x19844038485029a)) (q (w 0x251c47b831b07de 0x1fec46f86490ae2 0x45400780ef1002 0xddc21940ef8132) (w 0x271c33088070846 0x26446f894704ee 0x11ba007c0ef001e 0x3c37686f11002))) (q (q (w 0x264077814d0ce6 0x182c3838900801f 0xd043cf40999002 0x1c543db87cd0d9e) (w 0xa3c35540ef8ed2 0x3740d5872f0442 0x1d9c09581e90d62 0x153c31785710b56)) (q (w 0x19bc03088010ff6 0xa9c163814903fe 0x134c00e86ad001e 0x3b400e86b508d6) (w 0xfbc40f40ed803a 0x4563ff8aad11c2 0x2004305811914d9 0x24ec0af84c28233)))) (q (q (q (w 0x217c19982d9015a 0x201c21188cd06ee 0x236a147c46b0cc2 0x23fc3ca833312c2) (w 0xa3c1f783b50d86 0xa3e40086570232 0xa3a16cc83103d1 0x53400788d1028e)) (q (w 0x1b24212431b81da 0xfbc33084370683 0xc6c509871d10ea 0x9dc0a381df0e5e) (w 0x2aea18dc00f01da 0x1984403880d071a 0x29ca1a3c8010c92 0xe26235834707de))) (q (q (w 0xc6c0768147029a 0xddc329841c8637 0x19844038423119a 0x99c14480a108d6) (w 0x2dc47a819d0956 0x45408c828f0cae 0x234400781471002 0xa640a6817102da)) (q (w 0x9dc18d8221058e 0x164c21040a181da 0xccc261828b083a 0xcc44598314822b) (w 0x2841c4428985ca 0x2860768147029a 0x74c484811d0315 0x19ec56b82270406)))))) (q (q (q (q (q (w 0x1dcc35840ed82a6 0x77c33780ed0442 0x28433d801d08d6 0x281408640ed801e) (w 0x285c0238a1312ce 0x122c4928293013a 0xa3e15488790e5e 0xa3c54f82031331)) (q (w 0xaa433d81df11a2 0x3c05080ed028e 0xccc470812a8637 0x62c26180dd144e) (w 0xfbc3c843318552 0x182c1dac47509ea 0x16343f0851f118e 0x130c1988a270666))) (q (q (w 0xcc6154867b03fe 0x1fbc41e862f0769 0x147c47081e90b52 0x16a41bb8976876b) (w 0xfbc2e881e91276 0x1a2c3c889a100c2 0x24ec00a40ef81de 0x19fa1dcc377071a)) (q (w 0x7a423a806107de 0x18ec31c85ab107a 0xddc2f043c789ea 0x6fc1da80ef078e) (w 0x131419881ab0976 0x8844688999146a 0x3b40a3831b02de 0xaa433d81ff03be)))) (q (q (q (w 0x1a82076c00f0142 0x285c035810d012a 0x6ac0df80dd05b2 0x1aac49282931426) (w 0x89410c821f0556 0x7fc0768149029a 0x21e400e81df0cf6 0x256050800f0552)) (q (w 0x1aac076c19f1331 0x254138827704ea 0x3c00e80a10552 0x1a4c13b80fa812b) (w 0x1bd4007801d012a 0x234414740a1812a 0x20fa077c67b0442 0x3bc37886ed0942))) (q (q (w 0x9dc0a680a1028e 0x7400780950d26 0x11ac53a400f83be 0x25609d800e803b) (w 0x2b0a050c16d0c61 0x77c00e811900ea 0x13140e040fb91a2 0x3c09d80fa833f)) (q (w 0x265421b89d28433 0x1e6421b89a28557 0x20043058a9908e6 0x1f1454387d08637) (w 0x10dc18f89b30f96 0x14ac1718053062a 0x1bfc3b2849f095a 0x1924079842306ee))))) (q (q (q (q (w 0xc6c00e8661100e 0x7623589c11002 0x3c10c813b100a 0x19c41c686ce81e7) (w 0xddc1b9851e8433 0x1a3c17e87ce8637 0xff43b3866e85fb 0x19a43f287e7118e)) (q (w 0x3cc2358331868e 0x145c26c4095812a 0x3c0a0809481e7 0x1b0204ac00f027e) (w 0xed636286cd127e 0x201c324837706d5 0x3ec00e436b9002 0x9dc007813b04ea))) (q (q (w 0x11ac09d8331012a 0x50404a8277001e 0x1ecc4b6401d801e 0x3ee23288e4812b) (w 0x39a125c2490495 0xb7437f40e782e6 0xcc6013889285bb 0x22ea1e3c55709e1)) (q (w 0x5cc50e43fd89fe 0xe961e483a4884b 0xea218c0ab142d 0x2a9451c403b88ca) (w 0x69e2ad81a68867 0x183222fc45f14b1 0x11a447c446588ae 0x115e22b85f488df)))) (q (q (q (w 0xa52158c2b10819 0x1204388440d9462 0x11a6234858e88e7 0x288a269c4671315) (w 0x53c55044f184e2 0x6460c882888ab7 0x17342eb822d1091 0x12c1ba8a98845b)) (q (w 0x13fc04e8311045a 0xa4c14c82c30546 0x4ec1328263052e 0x4fc23589c10282) (w 0x32c0668131026a 0xa2600e872f001e 0xa2416082550525 0xa26007801d0262))) (q (q (w 0xccc15584d7156d 0xaae211841d063e 0x79c29584950f65 0x1eec3de809d0a1e) (w 0x884114822f0356 0xb1c149829503fe 0x198c30b85ab0e5e 0x79e30787eb0c16)) (q (w 0xd8220fc41f0f05 0x107c47f437d86fa 0xc7c29589ab06fa 0x6a4143849f0986) (w 0x8c013800704ce 0xa8c08a84ff0106 0x1cbc48d81e70586 0x182c2ee88d10322))))))) (q (q (q (q (q (q (w 0xaac238860f0fd6 0x414144813700b2 0x744e0813b0282 0x3c09f846b03be) (w 0x9e02285768047 0xefc17288f31231 0x9c0b080790b42 0xa5414b82c3046a)) (q (w 0x4dc0cb80230eda 0x5040ef846b020a 0x743978289001e 0x6a646686608047) (w 0x270409d802308d6 0x8e007813f08d6 0x12fc148848f0ce9 0xb8c11e41e79186))) (q (q (w 0x7412b8292847b 0x2aca011c0230582 0x6de27f8257036e 0x4ec01181050351) (w 0x4fc235801d1382 0x32c0af401d801e 0x21c3fb4023819a 0xd1a043c77f0ef6)) (q (w 0x4fc4e0801d0276 0x76007814108d6 0x15aa0d4c38d1019 0xa263588791141a) (w 0x176400a84630ba1 0x11d437b86168557 0x16415580790a3e 0x8842628263026e)))) (q (q (q (w 0x2a342458999037e 0x6ac0e9822f046a 0xaa443c818b0526 0x27040ff8141003a) (w 0x74e235800f027e 0x76c0e28a8d0521 0x7161548a131332 0x10443cd83c70f3d)) (q (w 0x182c30885fd118e 0x27dc34041db88e2 0x76c315806d0cfe 0xc426182ed063e) (w 0x99c33e82ab051a 0x26640cc81a1098a 0x27040ff8a9f044e 0xc646880dd08d6))) (q (q (w 0x151c1a8851d08a1 0x135450d809d097a 0x2344018891d0442 0x3f409981c50302) (w 0x74c09881050202 0xaa443c846b03be 0x3c09f81410276 0x272018c01d0cf6)) (q (w 0xe344f6406d83ae 0x1984403862b0432 0x25e424584e101fb 0x26644e0806d0522) (w 0x4fc018827504e2 0x3c235813b0282 0xc600e82a910f2 0x1d1a080ca9f1469))))) (q (q (q (q (w 0x21d43dd83410fe6 0xd542dc41a18e12 0x151c1e9845105c2 0x1b320e9c1770a96) (w 0x1e820edc6d11016 0x76c215879b103a 0xe0446f894703b7 0x6840e984c50cc2)) (q (w 0x8660ef810108d6 0x152a113c2371361 0x32c118428d90ce 0x27c40658a148557) (w 0x106c12186b9077e 0x137c17586610846 0x65c1138177051a 0x2aac110821905d2))) (q (q (w 0x50409d81df0202 0x11ac007813f1382 0x89e018801d058e 0xba421182370a91) (w 0xd1e07e828d8cc2 0xb1c1138ad5153e 0x4ec018801d03be 0x3c09f89c10282)) (q (w 0x12840d3422788d6 0x213c272805e834f 0x108c20d88070a3e 0x76a02fc0fd0cc2) (w 0x251c1bb8501098a 0x198446f88070702 0x1e320edc46b1382 0xf943c9878f02aa)))) (q (q (q (w 0xeec05a8267016e 0x140c0ce84ab05d6 0xddc038841b0752 0x108c431887d128e) (w 0x198433388df100e 0xb0c0b881db032e 0x89c15a82b900be 0x504235813f1382)) (q (w 0x74018800f0276 0x1c24085ca80bf 0x21842b78011001a 0x237c211887d128e) (w 0x1eec2f686610cce 0x4ec018805f0342 0x11ac007813f1382 0x7411382b9056a))) (q (q (w 0x1074199888080bf 0x2b5407e86610846 0x6820aac01d03be 0xb041a38425051a) (w 0x55402f827504e2 0x50409d8031003a 0x11ac007813f1382 0x2d4515816880bf)) (q (w 0x40c07f842310be 0x5560b780fd0cc2 0x99c45c802f0635 0x201c07f842315be) (w 0x77c0aa80fd0cc2 0x50409d8031003a 0x4c4235813f1382 0xbe007805f0266)))))) (q (q (q (q (q (w 0x2a520aac33715b5 0xd6c2a4817f0a2a 0x198440384230a3e 0x27040a08031003a) (w 0x9a4235800f027e 0x3f20b8c02f0582 0x5c4073816302aa 0x77c017827504e2)) (q (w 0x50409d8031003a 0x4cc235813f1382 0x217a017c00f00be 0x61c42a815d0a86) (w 0x3fc05a8267033a 0x5bc11081db058e 0x17c098813f0276 0x740178ad5001e))) (q (q (w 0x275a0aac1df0062 0x4ec0d082b50432 0x11ac09f89c10282 0xc40ef8ad5001e) (w 0x55400e802f1556 0x108c430800682c7 0x2d413386611172 0x152403889d0816b)) (q (w 0x1ae20b8c17710a6 0x5ac0b8851d13e2 0x108c42f854900e2 0x3fc05a82b50cc2) (w 0x4fc4e081630206 0x3c02f813108d6 0x2aac01881df15aa 0xc60aa801d005e)))) (q (q (q (w 0x109443a892d1529 0x9c416086610846 0xbc018826904ea 0x3c235813f1382) (w 0x2a7c4eb400f803a 0x81c413401d856a 0x14ea017c78f0f22 0x21ac21c852b06be)) (q (w 0x237c51d826b0fd6 0x145c14f86970cce 0x1e5c466864e8063 0x1ddc1bb87ab1302) (w 0xf1c47384f7098e 0x14ac3248651118e 0x145c46887e30f52 0x26fc341813b0f5e))) (q (q (w 0x1f4c3d88787027e 0x3c0ef81410f5a 0xc1c1f1405f8286 0x16840058026816b) (w 0x12c2013c0b50752 0x100a081c89111ee 0x1e5c4668a49075e 0x6ac0258577120e)) (q (w 0x32c131884b052e 0x1e1c09a8131019a 0x12e3d787a90902 0x2ec06a805913c9) (w 0xdd41bb826b04da 0xbdc1b7852f1402 0x192c2bd85f305da 0x40c05a831f1492))))) (q (q (q (q (w 0x1e5c46683af0c8a 0x1e94385875d0d8e 0x12043d885170f0e 0x1e442540b58f5e) (w 0x9a081c0750c7a 0x220c081877705e6 0x120402580b5020a 0x145c3c386a70f56)) (q (w 0x9e3d487b10f5e 0x32c13183b11095 0x1432025c131019a 0x21f405ac52b0926) (w 0x103c21386010fd6 0x2d410e4103875e 0x19742f886630fd6 0x122a05ac3af0cae))) (q (q (w 0xa64149825712a2 0x3741cf80b50b7e 0x1e9c3cb88cd0206 0x2d63d487b10a2e) (w 0x1e408a89a110a1 0x177a081c35b0666 0x8f41b285b908da 0x108422a831f05c6)) (q (w 0x12a208ac9cd0836 0xf2c2fb841d0bc6 0x4541d483bf07c6 0x1ddc04182f3000a) (w 0x64402c891b0206 0x12c05a81051106 0x504341813b004e 0x1e1c09f89bf0f4e)))) (q (q (q (w 0x23443d887af0a2e 0x1eaa013c1430f52 0x13140e584cd0382 0x10e4295853b02fa) (w 0x192432b826b0876 0xa7c40086971476 0x23443d480270e8a 0x1b1c0ef87af0a2e)) (q (w 0x1c2c353875d0276 0x1ec43c3813f137e 0x9e02f800f0286 0x209202fc2750cf5) (w 0xaa42128a131552 0xddc24f85048107 0x209c07d849703fe 0x1dda05ac06505e6))) (q (q (w 0x1c841a588d30c9e 0x152421185f10f2e 0xefc25d84208207 0x40c08282e912f2) (w 0x14540258267046a 0x1fdc08082030332 0x18cc13487eb0cf6 0x13141e3882d0c5e)) (q (w 0x26fc09d82a91332 0x1ea43d78787027e 0x1f8c0a087d3003a 0x1eaa025c1430f5a) (w 0xae40b381c10992 0xe141c585470b8e 0x9b41e384f7098a 0x18bc28a851b0a32)))))))) (q (q (q (q (q (q (q (w 0x12c40084d9082e 0x1a0c3d687d30fc6 0x1c2c353875d0282 0x1e1c09f89bf0f4a) (w 0x50c3d488d10f5e 0x8bc41181d28097 0xaa404184d51332 0xbc42b489ee8203)) (q (w 0xca405d80c10b36 0x1e5c50083af043a 0x1e1c3d2870b0eba 0x199c43187af0902) (w 0x4161618a768207 0x21a208ac5470a8a 0x127c1d484fd072a 0x45428a852b0b36))) (q (q (w 0xd1405a87770206 0x12d454384c5063e 0x16ac23b89470bca 0x1fec3248481035a) (w 0x1eac2a7866711be 0x4043a28ad51002 0x77c3d787a90096 0x1a9c0a086830276)) (q (w 0x4fc4df875f0f4e 0x9c00781430f0e 0x19c1d982fa804f 0x4b41f283e700d2) (w 0x14ac05f803b094e 0x1d744df86a709b2 0x164440086490e16 0xee33388630a9e)))) (q (q (q (w 0xf1c1f683f30b9d 0x1843d484d309b2 0x51c34187d30d8e 0x18bc2c8803b029a) (w 0x1d740ef88010a9e 0x3c28b87a50e16 0xeb4115817c8077 0x166c28784cb099a)) (q (w 0x24c428b8481136a 0x12e333887d0cd2 0x284c1ab82211049 0x1eac02587450e5e) (w 0x9a4385875d03be 0x145c295849f1022 0x3c3d888010c92 0x55c24a81ec80cf))) (q (q (w 0x9bc29c81650a1e 0x42d8859d0b5a 0x1b1c07085610ac6 0x31405f86a7028e) (w 0x1d743ff812b0186 0x164433485a70e16 0x654333887d0a9e 0x1ddc53f868280d3)) (q (w 0x1a9a080c06b00c2 0x40e05f80e31522 0x4043ff812b00d2 0x14ac24f8067095e) (w 0x200432485171022 0x3c3d8854f0b22 0x1a615081b080cf 0x42888a3b0b5a))))) (q (q (q (q (w 0xf6407080e30876 0x4ac48a80c3018a 0x1b1c03084d30ffe 0xfcc0a681470d06) (w 0x21f403389c107da 0x1ea42a786670b22 0x1ebc28b803b0f5a 0x1e943c386e70f62)) (q (w 0x9c007875d0e16 0x18447e86b48077 0x19e48189ab0a2e 0x1ac43458ab90de1) (w 0x45603088fc8203 0x1ab20aac6710d22 0x1aca0b1c687022a 0x456379868d022a))) (q (q (w 0x40425081630dd9 0x19c32485910a56 0xfc408a88010a9e 0x8a414b88ca82cb) (w 0x14440d580dd01c6 0x21f41ec81e9157a 0x199c3ff85a70b22 0x18410386690a9e)) (q (w 0x1ad4358866f0a2e 0xfd434886930d66 0xe14078840682ef 0x2ab40478591017a) (w 0xffc03082070a9e 0x1b8c33f879107f2 0x1c0c3c487550d86 0x23e0b281770d46)))) (q (q (q (w 0x1cbc50989cb06ad 0x77c377804b0db6 0x1bd436e86d5093e 0x1b841cb861c8097) (w 0x6bc17682f30dca 0xaf404540f187ce 0x10b4332408b8112 0x13f44db84c50dca)) (q (w 0x22c02c83a111c2 0x2ec06080d5009e 0x9ac376804b01e2 0x1a4c37a86b70ce6) (w 0x218c2bc86d50dba 0x127c13484850cce 0x2004324852b032a 0x3143ff404b9022))) (q (q (w 0x16b42d780011502 0xb340ac823b0362 0x199c43e859b0a1e 0x167c10081568117) (w 0x159c33781ed03d6 0xf9c06280bf024a 0xb3c2408493092a 0x38c0b1808b02b6)) (q (w 0x55455e80df01c2 0x218c408852b0096 0x19c32485a70b22 0x2004334854f0cce) (w 0x1b2c4ab86ac8097 0x19e45f879b0f8a 0x12e08a804b011d 0x10ec14982991475)))))) (q (q (q (q (q (w 0x37407189151196 0x144455e84d30452 0x199c1ec857110fa 0xfcc1f687ff0ff6) (w 0x145c34a86a90d3a 0x22e1fa866f00c2 0x1ad2047c4830d49 0x1a4434986b30116)) (q (w 0x23ba025c04b07ea 0x224203820101c2 0x3542be8571009e 0x9ac13680bd0172) (w 0x1c0c34b87ff0ff6 0x19fc03087550f12 0x1a429e40898dc6 0x16bc1db843b0a22))) (q (q (w 0xde42b385ef122a 0x101c2cb80e101c6 0x195c43e83f907fe 0x22405e80b90ae2) (w 0x1ffc3fd88010cce 0x1b8c3c9867f00c2 0x1e243aa88ff0d86 0x12c35187950e06)) (q (w 0xec0a58151029e 0xfd4337403b804e 0x1a61fa86b48097 0x71431082510cf5) (w 0x142c25c40898552 0x22436d81ad1266 0x106406e831f0092 0x1b941d484410836)))) (q (q (q (w 0x1b9c0ef81af07ca 0x17e44008649001e 0x1bbc33489310ff6 0x188437240898de6) (w 0x144c28783af0a2a 0x12d40d589250452 0x22d4376408b8552 0x284c4cc84c50116)) (q (w 0x1bbc37981df0552 0xb5405a86e08117 0x2d633981ff1472 0x8742cd82f113dd) (w 0x15a42ed832b075e 0x2d40f4806500ba 0x2a1c4da84c5068a 0x1ba436e86d5116a))) (q (q (w 0x1b8c34983f50ce6 0x16ac3fd85f90bca 0x19a4498861f0a9e 0x1bb437781ad0de6) (w 0x5440a5808b0db6 0x199c43e86691262 0xfd404480c10176 0x1b9c0a786930076)) (q (w 0x17601386e3001e 0xea422088150dc1 0xf9c1f286e505e6 0x13141e34089835e) (w 0x7451c86f11332 0x6da045c2a903be 0x3bc13a8271058a 0x18d404540b58552))))) (q (q (q (q (w 0x52c0ef86ed016a 0x22e00786e702a2 0x2344376819f078d 0x28e437888010c5e) (w 0x174073808b15aa 0x1b9c0a8803b03be 0x28da02ec027001e 0x1d1415480831426)) (q (w 0x9dc0a386c701c6 0x1ffc09580bf0d4e 0x2662045c7fb0ae2 0x20c509818b1042) (w 0x3743a2884f0552 0x2fc31f80e31402 0x5244e086a70d8e 0x1843bb8683029a))) (q (q (w 0x15c42fc808b00d6 0x3c0ef87870ff6 0x75c546805e8107 0x21e40c5829300da) (w 0x249202fc2a91332 0x1d5c505882104ae 0x7144a9847f0cf6 0x188408488390a42)) (q (w 0x53c0a58441020e 0x284c02f82a91332 0x15c455e84068117 0x284c02f80dd0ff6) (w 0x20c0a7815103be 0x2ee013803b00ba 0x38c529834d0cf1 0x15c42768abd02aa)))) (q (q (q (w 0x53c05d80c58ff6 0x9c041814b02a2 0x1e5a041c05d0076 0x1a9c0a982cb0562) (w 0x2ee3d787871382 0x4ac0d580dd0315 0x18ec2d5859103d2 0x26643f184c509e6)) (q (w 0x3bc0ff8a9f0f5a 0x2ec13b81470cf6 0x3c0ef868300c2 0x2ee01d82a9004e) (w 0x1ddc122890f07cd 0x11bc44285f900b2 0x1a9c05f87fb0ffe 0x3560a681491382))) (q (q (w 0x1e1c041805d0176 0x40c09540bb801e 0x37e3fd85710ffe 0x37c03080d50d05) (w 0x3c3c380bb0e8a 0xf1a05dc08300ba 0x1b413a867b03fe 0x40455e80dd0316)) (q (w 0x20040b185710c5e 0x7415488790ff6 0x270a06ac4c503be 0x20e411b847f130e) (w 0x2662077c4410c42 0xaa40ef801d01aa 0x3544b786c281ab 0xaa405a801d01de))))))) (q (q (q (q (q (q (w 0x20c02e802703be 0x53c0a8814b0076 0x5440a780c50176 0x17401380bb0296) (w 0xfa430a8908804f 0x232c3a0403b8882 0x232c047869080bb 0x1e7a041c51707ea)) (q (w 0xfd4408408f8a12 0x2d635587bd10ea 0x2ee20b869713d5 0x31637a8ac10f45) (w 0x1e4c37988430da1 0x233451d40d58d66 0x165a078c7af0f62 0x9d405a410180c2))) (q (q (w 0xbcc3cd40b584d2 0x4261f381af0207 0x105a08ac4c7078d 0x1aba092c9c10fc6) (w 0x1fda0aac78f07ea 0x1cac0abc3c70fda 0x1ccc3988517098e 0x84443887370e6a)) (q (w 0x28fa0acc16f03fe 0x99c05b81350ffe 0x7dc02c81c7050e 0xf140c188bd0086) (w 0x9c0ac82c702da 0x1d6c3fb415b84ea 0x26ec28b84c702c7 0x1cd439987390e62)))) (q (q (q (w 0x3944af41658e6e 0x131c24088ea81cb 0x1e4c3c8878f0f1a 0x1a4a0bbc8ff0f2a) (w 0x218c37286f3145e 0x35a0bec6670ffe 0xf9c24c80e105ee 0x16444318477024e)) (q (w 0x1b4c25c86290c4a 0x2364240871b0ede 0x131c2ba40d78942 0x35e06b87c510da) (w 0x1f043e784811489 0x174c2df40d781ae 0x1f1c3e584a10a2e 0x116206bc0d70f7e))) (q (q (w 0x1ab435a8481105e 0x35c1fa81550d62 0x15d422c40d782ee 0x1f443e687c9098e) (w 0x1bb454386ee81c3 0x108c18f80e101ae 0x5dc0be892f0842 0xac06780a9012e)) (q (w 0xa1c1458267016e 0x22f40fb80590356 0x50c15f81650306 0xa640ad814f0296) (w 0x5bc0138159058e 0x25e13a818d02da 0x1ca41768ad90e49 0x28bc1f388e709ee))))) (q (q (q (q (w 0x192432885f1118e 0xfd425080bf0fee 0x50c34c87310db2 0x1c9c33b8517029e) (w 0x87c39b8735078a 0x9c0ff821110e2 0x115a06bc09702de 0x1b9437386f50852)) (q (w 0x11d40d4861a81c3 0x1fac431860b1402 0x1bca0acc58b0fc2 0x3860ac812d01c2) (w 0x294c13382290a81 0xa6420580e1016e 0x4ec04089811382 0xafc19881470292))) (q (q (w 0x10c02c81ab0376 0xf140c181fb03ee 0x9d4163816d02de 0x60c44440e191a2) (w 0x52c15f801902b3 0x5b40b7802701c2 0x9d406b82c7012e 0x1eac32b824e812f)) (q (w 0x20043d887af0f5a 0x35e10a88cd0712 0x386263851702ad 0x1ebc3d687ab0f52) (w 0x1fe43cf415b8f62 0xbf4316860b148e 0x56c0b2c8010cc2 0x35c0a389c103fe)))) (q (q (q (w 0x2ec2f540d7842a 0x23344e0826907ae 0x120435d417784ee 0x1ea43cb8517075e) (w 0x1e1c3d787ad0f56 0x18b455f417d8f62 0x5dc0a4817d05fa 0xb1c13482771382)) (q (w 0x35e01383c501ae 0x5de0ff838902b5 0x1e44378890d0d61 0x201c32484230352) (w 0x5dc09d88010cc2 0x8540ff89c102b6 0x1ea4317811482b7 0x20043d887ad0f56))) (q (q (w 0x35c0ad81470712 0xf14163821503fe 0x19240d440d7804e 0x9a440088070bd6) (w 0x182c298415b9382 0x9a40ad81491002 0x1eba0adc2771382 0x56c0bbc7b10d2e)) (q (w 0x35c13b89c104d2 0x56e0dd81e681af 0x1ea20b2c9c102c9 0x1ec43d787ad01e6) (w 0x1b1a079c9c102ca 0x1ebc3cb8745133e 0x5f61c487b10f0e 0x2702079c0f3028e)))))) (q (q (q (q (q (w 0x147c08c8807028e 0x1a0c55187768233 0x200431781190f5a 0x7fc46880f31302) (w 0x83410a815b058e 0x25a2079c8d1058e 0x4620bfc1bb05ae 0x59646881651302)) (q (w 0x52453a89810131 0x9a4468817702ca 0x25c07982771382 0x26601383c501ae) (w 0x35e08680a504cd 0xa4414981ef0372 0x1fdc263850681e7 0x1fac1f284b70972))) (q (q (w 0x18bc31985f111ae 0x116a0c5c4a109ee 0x62c3e284c71032 0x244c1ba8377063e) (w 0x21a0c5c02d016e 0x49c1f384b706ba 0x16442f888d70fd6 0xf1c31d862f0c66)) (q (w 0x1e0c2aa868e831b 0x13d20c6c18d098e 0x131c031837f0b0e 0x6343e286870ef6) (w 0x24420c5c0b70316 0x1e343fb84c70902 0x62c47f87950f26 0xecc00089928317)))) (q (q (q (w 0x49c1f2878b00b6 0x18942c8886310fa 0xdd418f84b90c52 0x120411c85550efe) (w 0x1da43c886230d16 0x62c3e087cd0e2a 0x60168017016e 0x1df432888c91225)) (q (w 0x145c2aa84a10fee 0x1f2c3c786890f7e 0x2dc00087c90f8e 0x131c47483c68003) (w 0x1acc35a80178902 0x5c3c641278d5a 0x49c1fa87950f26 0x1e441fa86b0802f))) (q (q (w 0x1bcc14e86f0824f 0x99c06780010dda 0x7bc0f880dd020e 0x3cc14882930356) (w 0x60ff827b15ba 0x230c43881150129 0x49c0ff80170356 0x834162800102aa)) (q (w 0x6400862f004e 0x5e20b80bb1155 0x2563c683f50d59 0x31428b80d50f41) (w 0x1acc28b86b48177 0x128429688ff07ea 0x3161448017012a 0x192400082c704d2))))) (q (q (q (q (w 0x5440a580971002 0x2640a781430032 0xfd40704001804e 0x1d443a7874d0e92) (w 0x3563a5869b0e82 0x1ad4070c0e30c7d 0x136426388ff0dea 0xa7c4364115878e)) (q (w 0x1ff43e5418b8f8a 0x62c1e384d9022a 0x1a43ca41158eb2 0x55404a83c7098e) (w 0x18fc3784069822a 0x4563c886b11296 0x192432b857100d2 0x35440087fb0c5e))) (q (q (w 0x200432480c480d3 0x1a40ff82c704d2 0x50c0a7814b0002 0x8340bf40018132) (w 0x1cfa062c01902b6 0xf9c3a182f31302 0x1fdc32485f1035e 0x1d2452983f50a2e)) (q (w 0x1d043a8874f0e9a 0x21a06ac8d10d36 0x15c447380bb1302 0x1fec4d5862f0c92) (w 0x234425084d91002 0x1e344c08066810f 0x1bb434384690ef6 0x234404387c3117e)))) (q (q (q (w 0x21ac4c0808e80cf 0x16243bf88451122 0x1b3c05f863f0aaa 0x1a2c358894b0de2) (w 0x1f043e687cf0f22 0x1ad2033c8d100ce 0x21e34886b313f6 0x1e54361829f0a79)) (q (w 0x11fc211808707ea 0x18bc32b84f706ee 0x49c1f584a11002 0x19e06a8067012a) (w 0xb1c05a81b51339 0x6403381ff13ae 0x234400080c5004e 0x53c0a58097004e))) (q (q (w 0x604c81510286 0xa8c15283891049 0x1b1c0188744810f 0x1ec43d787ad0d4e) (w 0xe24047c75d0e16 0x4fc0a089c1010e 0xfbc21740878276 0x1ef438e8623086e)) (q (w 0xa94412834110ea 0x1eba04cc2a70546 0x3843a840b593c6 0x2d428b89030d6a) (w 0x1eb205ac75909b2 0x270420580b51202 0x21b43fd85710c92 0x14b205ac8010cae))))))))) (q (q (q (q (q (q (q (w 0x10e426c80c5839a 0x1f8c51d8517098e 0x1ebc3d686c70f56 0x1e943ae870b0f62) (w 0x21b405a814d0712 0x200431786490cae 0x2b6c05f881e816b 0x27040bfc8250d56)) (q (w 0x29bc4e482b3056e 0xa6404c80b5028e 0x6ec2744087810e 0x5940474099854a) (w 0xc4353408f9382 0x23ec3ae870b0f5e 0x1bd455a86b4816b 0x19242b88759016a))) (q (q (w 0x11c205ac8010ff6 0x1bc436784370072 0x1c543b487cf0d62 0x50406a80b50f5a) (w 0x2704205808f010a 0x1b9c03187768073 0x260408c85530d06 0xe40a6813f02fa)) (q (w 0x594412403991a2 0x51c0a482b3056e 0x234404380990072 0x404b8027078a) (w 0x1fac3fb8a4c8073 0x131c1fa853b0cba 0x1ef438e86230d56 0xa8c15285ed10ea)))) (q (q (q (w 0x145c0b140858532 0x1d343a484c71196 0x1d2c3a087510e9e 0x9bc55a8a24810f) (w 0x8fc10485650b62 0x1d640c988ff1356 0x192400b84d9090a 0x1f5c3fd85711002)) (q (w 0x5e33384770942 0x189c24083dd12a9 0xfd434886930d66 0x23fc4478794811f) (w 0x195c00b8155011e 0x15c433384771002 0x2ad436740b58ff6 0x1e4408cc6b10de2))) (q (q (w 0x195c2b8886d016a 0x1a404388010ff6 0x1fd2034c299010a 0x21615182a50132) (w 0x1f143e180310d59 0x1d6400b870f0ec6 0x2ac200bc8010c92 0x38c04184691302)) (q (w 0x1a4434986b30d6a 0x133a018c3f50cde 0x82c13583f907fe 0x19fc351853b0a5a) (w 0x1f5c3ea88ff0f2a 0x5c04a84a10062 0x192432b84770ae2 0x234440086670ff6))))) (q (q (q (q (w 0x2524378401781aa 0xc63c886b11296 0x1a40428067002e 0x50c0a8829911a2) (w 0x401c814b029e 0x62000c027012e 0x5da00bc277111a 0x223410b826906d6)) (q (w 0x400b89c10032 0x4d45034017804e 0x283c0c188bd03ee 0xe616182c109fe) (w 0x28fc143859904cd 0x60c45e81f700b2 0x6401c84ff141e 0xb0c1608001004e))) (q (q (w 0x27741fe4039802e 0x7ec09a826680cf 0x2a6410280f080d3 0x12ec2b68265026e) (w 0x20e013801903e6 0x195c3d88acf0f5d 0x1f4042c8011532 0x9c00c808303f2)) (q (w 0x5044ff8069098a 0x14ea034c0270032 0x200447d865700a6 0x1b1c39e874480a7) (w 0x14c3c386a70dce 0x20e26281f90356 0x1e1c37380df0e89 0x1314041805900a6)))) (q (q (q (w 0xbb430e87f080a7 0x117438287a306ee 0x1d4405f80e308ca 0x1e5436986f50d6a) (w 0x19c03480530f62 0xff40ee82bf0482 0x9c00c82c30532 0xb0401c88051382)) (q (w 0xd2029c001002e 0x12ec1b784f9072a 0x2040e383111422 0x22f40fb80430662) (w 0xacc15b89850306 0x13fc02981490276 0xe400c88d10586 0x400b82c1004e))) (q (q (w 0x14e116884a806b 0x10c1338331018e 0x241a034c29903f6 0xef2041c1f90976) (w 0x140c05884ad05c6 0x130c1998369021e 0x1dc02988d1018e 0x624042808303e6)) (q (w 0x19c262829900d2 0xff40ee82bf049a 0x175c071812e80a7 0x2dc06385c10dfa) (w 0x99c0d580590662 0xa640fb81fb0086 0xde18b803680d3 0x62401b826501b5)))))) (q (q (q (q (q (w 0x93402983eb00d2 0xff40ee82bf0482 0x53409f8147100a 0xb0c01c8019006a) (w 0x401380170582 0x26140d9899a802f 0x13fc4a7888d13ae 0x282c3294035842e)) (q (w 0xac18880810b92 0x10c255828704ce 0x60c45e835703ee 0xb041528a0f02b2) (w 0x50c0a7814b006a 0xae10b84ff02a2 0x96c0fb81d702e9 0x253c44689d7130a))) (q (q (w 0x9c00c821709fe 0x21bc28140358002 0xcc404085c91416 0x7dc0fd80430976) (w 0xb8c462839a806f 0x1824256861d05b6 0xe627f8a0b0a06 0x195c2b880bb0a75)) (q (w 0x1732029c8010ff6 0x14ec2118517015a 0x1132034c6590a7e 0x1ad43c187f100c6) (w 0x1de3ca86f50d1e 0x1da029c06900a5 0x1a63ca86b507ea 0x640de84bb00a6)))) (q (q (q (w 0x7e2029c4c5004e 0x62401c805313c2 0xff40ee8067006e 0xa64160880511a2) (w 0x6410b802b006a 0x52c0a7814302a2 0x60138001002e 0x1ab43658ab50dd9)) (q (w 0x1d3200bc78d0e92 0x171a01ac7910232 0x1fe433c40378716 0x26f403340398e8a) (w 0x14e10b888d100a 0xde0b38385006d 0x1de0b782750141 0x1d0c35e81010cf1))) (q (q (w 0x9e01380188107 0x10541a8814308a1 0x151c25e828f0a3a 0x9c450d84d5023a) (w 0x15fc2458a411426 0x253c43c88d1084a 0x4cc0fa40858552 0x9d44cc805f00da)) (q (w 0xaa443c867b13ae 0x13c4098826680bf 0x84451a848b1482 0x21e402f82c5041a) (w 0x1364376405f8552 0x14544e088850de2 0x2dc06e82a9003e 0x541f781a6810f))))) (q (q (q (q (w 0x20dc44385d10b96 0x17c0ef80870192 0x230c0dc821503fe 0xb142788267014a) (w 0x8342458a351482 0xaa443c80270422 0x25942a540158002 0x3cc01d84410d72)) (q (w 0x29429080150296 0x2904278851d04ce 0x84451a801f0916 0xaa443c82c5041a) (w 0x56000802700be 0x9d44cc806d1335 0x21e400a867b13ae 0x56200ac0010552))) (q (q (w 0xaa4073815b0422 0x401388d1002a 0x85c32689d8802b 0x9c00a803b929e) (w 0x5600082a910f2 0x21ca02fc8290ddd 0x1ebc3d487ab0fc6 0x6240ae40878f5a)) (q (w 0x1f430c89f3026e 0x108c42f851f00ea 0x25e33080fd100e 0xbcc161885703f5) (w 0x5ec28a8955064a 0x1eac04384d90902 0x1e1c3d687af0f52 0x27043338477012e)))) (q (q (q (w 0x77c0a18141027e 0x409d8027138a 0x234c18a4099802a 0x1f419989b7074e) (w 0x26409d80fd1102 0x50c0a0813f1382 0x256c1e34099804e 0x3ea050c1ff0586)) (q (w 0x16403e885713ea 0xb1c15a8825117a 0x18bc2f285150142 0x1ea440087fb09b2) (w 0x271404c87870f5a 0x50409f89c10002 0x1f601381df0286 0x9a404b81250f59))) (q (q (w 0x9dc0a089c10276 0x54013814300fa 0x20943208684812f 0x1aac3118985149a) (w 0x9c000809701ce 0x9d413b827104d2 0x1f416281410286 0x25e108843e80fb)) (q (w 0x21d201cc0390e99 0x19ba04cc98d02fe 0x147c33f8673158e 0x20f440387f906ee) (w 0x132401b40b18ff6 0x9b427b8519006f 0x1a0c3f184d9078e 0x1c2c3d586a7024a))))))) (q (q (q (q (q (q (w 0x1ebc3d487a50eba 0x270433488c70162 0x2fc40f851e816b 0x1eb437886b1100e) (w 0x7fc05a80bb8f22 0x8e40a982bb058e 0x271404b89c10132 0x54013807d0002)) (q (w 0xad410a82c6816b 0x1f44e08099016a 0x9c00089c5012e 0x16cc21a40b5802a) (w 0x12640c7826f070e 0x201c238851b0faa 0x12143fb84a115c6 0x188c52688250902))) (q (q (w 0x20f41a087bb0bda 0x199c23b87eb0ff6 0x108c16e82de81ab 0x11c407e83770a3e) (w 0x36e3fd883d100e 0x13dc28c818f006d 0x1f8c26c8ae3078e 0x1e943d48669118e)) (q (w 0x1a0c3d6870b0eba 0x36c3d787ab010e 0x8e415a82c703fe 0x25c333847701aa) (w 0x540138001138a 0x21d41f78824806f 0xfbc493878c810f 0x125a06ac3ef0f22)))) (q (q (q (w 0x1f8c240862707ba 0x1ea43d586c70dce 0x1d143c387ad0f5e 0xad416381ff01aa) (w 0x5340a38037010e 0x15c403e80b501a2 0x231c33384770ff6 0x44e280970cd2)) (q (w 0x7a01bc015004e 0x1aaa00fc5150586 0x26341a08747156a 0x1fda043c2b514fa) (w 0xb1c33387eb003e 0xd44e28097010e 0x15c40a7814b002e 0x2f4164401f8ff6))) (q (q (w 0x189c47383f912aa 0x1b0c33f86a30902 0xc1404787930dc6 0xd2400f805d02aa) (w 0x7fc1e384f7090e 0x5c2508087058e 0x52c0a78151006a 0x44e28097006e)) (q (w 0x1fec2b8807d004e 0x19a4463866708ee 0x2b8c00b401f802a 0x1fe43434037806a) (w 0x1fec41e812515c6 0xe0c40740b59382 0x1294478851b100e 0x1f343d6868b0946))))) (q (q (q (q (w 0x29e420b80b50f82 0x5244e086670fd6 0x270404c81cb006e 0xbe205ac7fb0ae2) (w 0x2f405c805b0baa 0x1de41ff895508d2 0x18842408a690c4e 0x1b8c361867f0d46)) (q (w 0x14b404785150f26 0x1740aa87d50fae 0xd400b80370942 0xb0405a814b02a2) (w 0x9a4138827704ea 0x15c43f58477003e 0x5400087fb0cce 0x2ac4370401f80fa))) (q (q (w 0x3ec22689e8811f 0x1e1a05ac08f05e6 0xdec353409b8136 0x26c04780b501f6) (w 0x17940398059002e 0x1fec0c188bd0ae2 0x54c10a89c10132 0x1cc2b8803480e7)) (q (w 0x85416382b50ff6 0x1f400f80e702a6 0xd60008015004e 0x1ea426c85150141) (w 0x19a446389c10162 0xaec16389c10176 0x403e80350292 0x188c5718a4c806b)))) (q (q (q (w 0xd4134827104ea 0x400f80e71382 0x1dd405683b8806b 0x3f428f84230666) (w 0x1ce46888070cc2 0x16415a88bd1309 0x2843c380df058e 0x1b9c3d484d90a2a)) (q (w 0x9c03e80730f4e 0x19a4463814704ee 0x39c3fd883d0072 0xd40a68001003e) (w 0x299428f4039802a 0x201c07e812b06ee 0xe43d6894b0de2 0x51c03e87fb0ae2))) (q (q (w 0x5400f8035029a 0xe340e78a4a8073 0x1d543c4878d0cfe 0x231c1fb83fb07de) (w 0xe1427b40738cd2 0x1574458887703a2 0x6c02d83dd0186 0xfcc1f686270037)) (q (w 0x1b9c34187e301be 0x1e943ae870b0d8e 0x1cc3a287870f52 0x199c23b87fb0ae2) (w 0x1eb202dc669118e 0xe402d879107de 0x14cc01a814d028e 0x4257807d002a)))))) (q (q (q (q (q (w 0x13140ab4035803e 0x28ba01cc5150a96 0x294c3ff405b81ca 0x22437940738db6) (w 0x8a413380b70ffe 0x1640d5807304fe 0x21c0c188bd03ee 0x145405082c70532)) (q (w 0xdc00b87f704d2 0x17e42b987eb118e 0x153c33386690ae2 0x53c0a580e70ff6) (w 0xb1c14c8116802f 0x2e406980a1009e 0x14542c1862f017a 0x2214134823f04da))) (q (q (w 0x29a457184d91002 0x1b8c361867f0d46 0x1c0c3aa87890f1a 0x5440a7814b002e) (w 0x540a7814b0062 0x400f807d004e 0x6c0954017806a 0x15c423b88c7110a)) (q (w 0x1fec333866901c6 0x1a7434886930cde 0xfd425086a90d2a 0x6e1f983ed012a) (w 0x28404389d710e9 0x14b402c8515117a 0x1fac46380d90256 0x199c33488850ae2)))) (q (q (q (w 0x1b8c3518a690ff6 0x17404a801b0942 0x53c0a88017024e 0x7c07380350296) (w 0x1f401380150002 0x6e04186da802f 0xd3c1d181430101 0x284425e81450126)) (q (w 0x10c19884d51506 0x9d40c188bd012e 0x25ac4c2803b11a2 0x9c10b864d09fe) (w 0x60008015002e 0x33c00980a5014d 0x560c180428027 0xa54149823502bd))) (q (q (w 0x7e1998906802f 0x15a013c2f30f01 0x9c3e140318722 0x52013c1af07ce) (w 0x75421240158426 0x16e201acad3123a 0xdbc17082e706a6 0x60c0fb40378ec2)) (q (w 0x9f400b404f8426 0x15e2a18a76802f 0x1ce49489670b79 0x99c0ce888b0a05) (w 0x1f605280ab0862 0x1260248041120d 0x245a041c3b31515 0x119c3c74087863e))))) (q (q (q (q (w 0x131c47140898dde 0x1522047c54d14b6 0x24f41e340398072 0xa643ca862f1246) (w 0xbc11981e50fde 0x1e440448061040e 0xf1a017c6e301c6 0x28e400e85bd128a)) (q (w 0x248c31781510836 0x236425c86f511ae 0x24019830b063e 0x1204450885d114e) (w 0x3a437886f30dda 0x2640a5810a8133 0x22445086db035a 0x1a4c1fa88d1066e))) (q (q (w 0x2174019814f08ce 0x42c1e7409981d2 0x84491814b030a 0x18dc1cb83670ca6) (w 0x217445380090066 0xbe0178a708137 0x1e343a081510cfe 0xcdc450809b0132)) (q (w 0x3a442e803311a2 0x107441d810a8133 0x1bd418f89230072 0x28e4250808f0166) (w 0x23e36d81ad0de2 0x10141348331058d 0x7fc3f58503093e 0xc7c25c80b30c4a)))) (q (q (q (w 0xfd40478637072e 0x1bb434981ad0902 0x228423386db0de6 0x53c04c806f00b2) (w 0x23e074885d0066 0x2b82017c02f0065 0xa643ca894f13ae 0x1b0c534894311aa)) (q (w 0x12e431485730dc6 0x6b43c9878d0902 0x140426288a10e82 0x52c42e8033072e) (w 0x18dc18f80b303fe 0x19fc24081ad005e 0x23c3c9878d0e82 0x16445080330112))) (q (q (w 0x264074885d00de 0x3a442e80031586 0x46c310406f91a2 0x4440858981130e) (w 0xccc4db889f0c6e 0x1bc0c4807b0c32 0x24001803311a2 0x1be074885d114e)) (q (w 0x184a045c08b0065 0x14ac047c3d507b6 0x240c26381e10ca2 0x1bcc45a808b10b6) (w 0x128445080890a9a 0x26623386f10dda 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1048670),(3,1026919682631073927),(6,1026919682631073931),(7,70375254507567),(8,1026919682631073939),(9,56826413392387944993710214),(10,132502896582795),(11,7158183480145334190214),(12,11677712430),(13,708167595791306964464969400367),(14,1139542659268198544),(15,1058466322848006278),(16,76473450448206100537344194),(17,873792346625597578),(19,103370758058997561430827030),(21,1135039612349538479),(23,4868357708571156791662277227307025),(24,72845492303143909704466573),(25,1835103),(26,9335137998015013798062),(27,8892384605701536342214),(28,76472675504756586768433200),(29,1139543212178243759),(30,9335133493863080427692),(31,130305953980587),(33,96768768655499),(36,113809856487558),(37,684626314170916880),(39,132502896591017),(40,13651113095330943262770),(41,76171219020309745745911964),(43,626470506071744914045481230512),(45,2332709864653600019574787164782606),(46,102264782659642),(47,747786512751789650465547075598),(51,9298244509314483323048),(52,9298086841544472658044),(54,1067478468093370536),(55,120409006596191),(56,139104395952333),(57,1139543212648267987),(58,120410416078987),(59,1135039609732145308),(62,72845455306074070300385414),(65,19109680895795185690677187267669344262),(66,139104395681966),(67,13356357003319171670058),(68,128653464518751),(69,76473192153242925779894367),(70,32644945066125572801159182),(71,287236849568908836341021352023),(74,10201383001),(75,1053944579131539625),(76,594281949097946160841517424727),(78,1026919682631098536),(86,120960977551507),(98,284384107951089109857325359643142087811400273578442786),(107,539797474283916647448687370378),(112,10551929455767118389273),(115,16980467885),(116,1302623),(118,9334899280843732582573),(119,626470204098562441818228031632),(125,12322888959833724805134),(129,981834202629136455),(130,626470506366924345523415040189),(132,846816877571543629023542894614),(133,837756402579759239),(136,8412728724089973891266),(137,65893320073950822701056135),(138,86447051377357769156001904),(143,68917073748282960456048834),(148,28413003779752411055472662),(151,232750863449850680044907839502),(156,916177787583101432530488442964),(158,132506990485703),(162,132506990485680),(170,128653061865561),(171,4280153591239049674800),(172,1058448728581857449),(176,873796743799586950),(180,873791246241448070),(181,873797843311214726),(184,76473450407667105881620661),(188,107214464712872),(192,139103993028781),(194,1085491220020134095),(205,101716571013289),(216,1378133375302656018),(225,1053944579064430763),(227,1053944578930204810),(228,1053943479552794762),(240,8620303888645783627377463232553007),(241,109413085282471),(257,8855504605810728960144),(263,8892141388779454971934),(273,139104060408025),(280,828761848379785363),(283,16443408564),(286,1008923428546789520),(289,139102986346675),(293,1139542662825058485),(295,14020088509202183315548),(302,9335137992516986142927),(333,981870484633411611),(341,828761848379859091),(357,34759975017706601956188174),(362,72846488427326089177825432),(364,28411527860067136033734670),(366,120410483581133),(367,76473413581743948660441260),(384,936862535504167106),(387,1544798451580813394),(388,316950433158366410535554383914),(392,7342632900436203716742),(393,9335137988668561154249),(394,120960977633482),(398,34760011924705551143452694),(400,2028466291749516073564784185065478),(402,9335151511563211866284),(407,1085496717980852429),(408,851282596503609479),(412,990912328773484690),(413,8707921672962785788108),(414,1053955576194228362),(415,8634058125027780444298),(416,810742502202245148),(417,623994626214566606479017214155),(421,103367400792108542938767439),(435,1085481323139809415),(460,1085495067438088337),(462,32342160285471891861512206),(464,8892344068353730928655),(466,8855450582408893153424),(469,1135028616763613340),(474,7342811698354348181614135569932316),(479,14228807826),(480,9335119933581074186256),(487,120411087610010),(488,134704738664600),(496,232760536037143348928926007322),(500,123709756661965),(510,132506990280872),(512,76171219020335037466517712),(518,66800641758581733673123996),(521,27506309415048039130251290),(530,139104395690157),(531,34760011924706101771681818),(536,828758000223346835),(537,594267439737468380210417491995),(546,132506923172013),(550,3247018808625449869326),(559,100953939423923432374001678),(560,284757342233196325944452268058),(569,309519770608105091763265830959),(574,123709622444234),(580,564566551271195428713596698780),(581,1026923531391565992),(584,16443400371),(590,114363102093451),(598,15638003880),(616,70730204065589858589425678),(621,139104597278907),(626,1080994218401956012),(627,1135037413930541228),(639,16175112368),(656,16443400338),(659,139102986313901),(667,103366643761299),(685,10552226713686711427089),(687,8412728729038447247554),(696,3514655),(697,3547451),(704,932341341542989959),(712,3547423),(714,287236849089221406437960556558),(715,1288079523287638030),(723,3481903),(725,3547439),(730,101716503920686),(732,1085497267870892232),(734,16443400372),(736,711649014735487006),(737,2777395),(740,1085491219147604166),(744,1080944184179867760),(753,3481935),(754,3514703),(756,76473450479740094625972418),(757,9298239938639143043128),(767,1085497267669672112),(769,76472970792326687394119834),(777,35063091988392191936053318),(782,1058466322915647686),(783,3481959),(784,1139544861244612796),(785,1080962878159519856),(795,1085491219147604103),(803,1544791853705740358),(806,139104395583661),(809,76171219020332837100937416),(810,76171219020332837100945608),(813,936862535235461255),(817,3383667),(821,9335137998014477091017),(822,11585118278274758623261),(829,139100771778736),(847,4722789871818260496410),(853,810742502202212376),(860,8634067138824843673804),(863,8633923006042299809964),(875,539798683541831705747122258066),(896,927840490828922958),(900,981883686357368922),(902,1292566082363932698),(905,8265082710607321956496),(907,8412701700842472407194),(910,1135006073687965820),(911,4624869764775942602002249773301894),(913,13651113095330943262802),(918,8855274904080005603375),(919,132503702012077),(926,26296350451642499535708185),(939,8634067138824709456076),(944,8634058125577939419334),(954,129207784562827),(956,86446239585475346231975950),(1004,68916778559838786648817806),(1005,15100198936),(1007,3383655),(1012,9298244509316563935374),(1013,3449209),(1019,1693417239149863000),(1025,1139531665762648237),(1028,4280153588489935061062),(1033,391858249638551566),(1034,1058466873409683663),(1035,15839617219),(1037,32342123247851515010080785),(1040,1080994218401956011),(1042,1008905284121591904),(1043,11142315338119512449038),(1045,15637995688),(1049,1139543212648366288),(1050,28411527860064937010446350),(1051,80273610948694),(1052,16443449524),(1056,14631026783),(1058,3416379),(1059,2580767),(1062,9335079445721964413122),(1064,67705712620638843091812430),(1065,9335079443522806939842),(1068,13356005721448725102666),(1069,138549069316191),(1070,13825720415),(1072,16980418780),(1073,3449175),(1074,8670987648569691291822),(1079,15637995654),(1082,98967590600790),(1084,16980418748),(1087,846779546229497995),(1093,97318457368710),(1094,132503769120943),(1096,3416411),(1098,1785951),(1099,138549069357086),(1100,9298172437973059895374),(1101,2744607),(1102,123155906568222),(1104,95668115595310),(1105,62871780463815627174445190),(1106,13423403142),(1107,15369224287),(1108,14564253830),(1110,13087522911),(1111,8892344067255361183910),(1114,1053929181136314398),(1115,8634085096041432768608),(1116,95668787273862),(1118,11745435790),(1119,837756402579324955),(1120,16107962497),(1121,12550840490),(1122,132505715417264),(1127,711647911263723535),(1128,227),(1131,3383659),(1132,37783175123059703584325706),(1134,34760233245086644238106650),(1136,927828394320977935),(1142,1715930838837510218),(1145,1135037413930401964),(1151,16912392278),(1153,1134993975368638494),(1155,113813010628742),(1156,139104060407995),(1157,7600896314770914394139),(1163,13355960682153647882282),(1167,96218677100679),(1168,139104060407925),(1169,139103053267039),(1170,139100771729578),(1172,1139544862318485724),(1173,76171182131347190535807180),(1178,139104060407989),(1179,10588994098295986184221),(1180,103915594293390),(1181,114363102478471),(1184,1634839654044090394),(1187,3416427),(1189,8855274911783164182555),(1190,70730204164734479723225288),(1191,16174776489),(1194,1612350795918622790),(1196,12765561280205473407007),(1198,1288072926217846801),(1203,1139543212648267957),(1205,16980025520),(1208,68915929865480813361356946),(1209,2974039),(1210,139104060408020),(1215,9335079418780842295464),(1216,9298240006267967594703),(1217,119310971953354),(1218,8412526042313250930856),(1219,1103511116020621519),(1220,120960977592525),(1222,810742502202261534),(1224,9298244509318241714379),(1227,990912328840200339),(1228,139104060145844),(1229,103366643884202),(1234,72846340947976033335263408),(1238,7490215850328657715346),(1239,1139544862318485692),(1241,9298212957725321977899),(1242,13355929156955920621615),(1243,1058466322915647630),(1244,16913268865),(1248,15033630809),(1250,139100570378413),(1253,1085466478122352670),(1255,70730573009532964237050024),(1258,8744810635518130127023),(1259,12617949360),(1261,23021338347661456369435631926623548306756984127644),(1263,15839617226),(1267,86867861291024),(1272,1085481323139948679),(1276,6863017556718577172626),(1278,1026919682966675598),(1280,12618581872587074895894),(1281,13355924648408021327914),(1284,8892380105950132519080),(1288,72846488553454369823391887),(1289,128655411290286),(1292,9335137998014946959547),(1293,1139543212648267963),(1295,596755108650705441454908899501),(1296,846777896760860839),(1298,138549069258782),(1299,65893947393870761792094364),(1300,103367400738063698075312153),(1302,842270998262898835),(1303,12618090910408098652182),(1305,564559297458018821956389093522),(1306,9335133493863080427697),(1308,8855148803289835233310),(1310,1058466322915647688),(1312,1139513522210095258),(1313,10201325592),(1316,8265123242997524987979),(1320,711654509138894875),(1321,837756402310529047),(1322,579412159265989757226243719215),(1323,8855419025868774957083),(1326,5801348568476083368658189708673071),(1327,711616023278788623),(1329,1360178899841269774),(1332,837755298369495067),(1333,129206240657503),(1341,68917073743777711762563266),(1343,132506722099345),(1345,1139543212648169648),(1346,1085495068646301872),(1351,16980517037),(1357,747786513489713412628992614414),(1358,8855491099955487432747),(1363,8264830448544579313679),(1386,1139543212647989422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1302394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ba04dc08f02ad 0x1ba04cc0e90132 0x6c2050c0e90116 0xf0c04f81390b86) (w 0x1434028824f0476 0x1944321865f0a5a 0x216c47f84c703c2 0x1e4424084a10142)) (q (w 0x153404c87930f1a 0x224037827b0812 0x287a04cc0e91142 0x1cbc04fc2a50436) (w 0x26442558a13000e 0x18dc1cb80850caa 0xfa403788a70132 0x21601980e910ba))) (q (q (w 0xab42de82e30c05 0x152c2a289750516 0x26a04cc8a71246 0x289426384a1116a) (w 0x119c37886ed0de6 0x120425083088137 0x26c3c9878d0f22 0x1534410809910b6)) (q (w 0xcc1f480890012 0x7ec0ff85810356 0x21403d806f0312 0x5c204dc0e910ba) (w 0x84c32a8007055a 0x6cc04d839706ce 0x62403d858103f6 0x2401983e9010a)))) (q (q (q (w 0x1bc074885d114e 0x24ac145862080f7 0x261c46883330986 0xe4c1c781110e2e) (w 0x1ec19986371276 0x3a4453885d00de 0x2644a80090066 0x1bb437988d90de1)) (q (w 0x20dc23385c080df 0x1e3423386ec80f7 0x1e4423386f0810b 0x1b8c1fa806e8137) (w 0x1204476824e80df 0x131c03784670f26 0x108c2208a4310b6 0x31c210841b063e))) (q (q (w 0x210401980a50152 0x2403d809b010a 0x198c391406f8112 0x1fdc404864907be) (w 0x1bcc45a8903011e 0x14aa050c4670942 0xae43f584e51242 0xfd425c80390c4a)) (q (w 0x1b6c3498a39035a 0x12842a68467116a 0x1d04017867e8073 0x22c0a781510072) (w 0x2104019885d07d2 0x248c45080890136 0x210449180ad063e 0x1fda017c00900f6))))) (q (q (q (q (w 0x28940f0808f0ca2 0x128423386f3116a 0x99c44582c68073 0x14b402882690452) (w 0x78414c86510c86 0x1e4c47f848108e6 0xbc42d84c70072 0x1284044854d1142)) (q (w 0x21404d800900de 0x271410689d4805f 0x25c008403989ca 0x152c4ba851d0572) (w 0x26201cc0390a8a 0x41c11a82971042 0xcc42e83e9115a 0x229c49180391082))) (q (q (w 0x2104019885d07d2 0xbe017800900f6 0x1fac31786570189 0x21641fc862511ae) (w 0x131c250854d11b2 0x1f7c4aa40398902 0x93c1b7865705da 0xcc0568423023e)) (q (w 0xe43ed40518902 0x1e4c47f8051063e 0x28438187550f12 0x22b4044802f10b6) (w 0x2104019885d114e 0x2403d809b010a 0x260449180ac805f 0x2403d802f0666)))) (q (q (q (w 0xbe42e884111a2 0x108420e843d077d 0xcd402480398066 0x2401788410016) (w 0xb4c1b7402f90ba 0x20e4310405185a2 0x1104111817303ba 0xcc0a1802e80df)) (q (w 0x21607f8996805f 0x22617283530629 0x1ec19a849d0071 0xbc01983970012) (w 0x69403e40399082 0x231401084ad079e 0xdcc45180910732 0x1ee04b89848043))) (q (q (w 0xec10b82a9056a 0x17a403788a90042 0x22b40048441030a 0xcc1cb82dd114e) (w 0x8601c8841005e 0x229c23e8a6b0685 0x2104019839705ba 0x1fa40a8807e8077)) (q (w 0xec0c2843d05d6 0xcc1cb82dd115a 0x269203ec8a71082 0x187403f886f0122) (w 0xe5c004807d003e 0xe400588a7115a 0x8401d8185087a 0xe60198841005e)))))) (q (q (q (q (q (w 0x85c02989d505a9 0x614221814f0056 0xbc42080210076 0x2692015c0390066) (w 0x1874261886f03e2 0x23440158a6b003e 0xec0c2843d0072 0xcc1cb80090042)) (q (w 0x229c4568841005e 0x194c24689908013 0xcc0a18008803f 0x7c18c89908013) (w 0x13f2010c9830666 0x2172015c48d091e 0x2601980090286 0xbe19a849d0839))) (q (q (w 0xcea019ca270985 0x15443e7403989aa 0x24c11e403b8aae 0xd541ac85b880a7) (w 0x22e26a814480fb 0x1dfa047c1ad0509 0x155c3e340918aae 0x26e2ab879e8133)) (q (w 0x1bc2050c5590eed 0x15643d540a78aae 0x2c60048019035a 0x6a059c5570f81) (w 0x1d4435e86db126e 0x1b5c492401b8e86 0x2434f40b58552 0x2ee004812c8173)))) (q (q (q (w 0x4aa05ec00907c5 0x2420840c38012 0x346004840e818b 0xf92069c00907cd) (w 0x241b040d58012 0x36e004836281b3 0x6206fc0091069 0x243bc40198012)) (q (w 0x3a600483e081cb 0x2972078c009025d 0x2416c40f38012 0x3e004800e81fb) (w 0x42207fc0090bd5 0x2400041018012 0x9e00480268003 0x4a202dc00900b5))) (q (q (w 0x9448f40098012 0xc041a9894c8213 0x22087c3970a02 0x191c05e4009817e) (w 0x5ec0fd8018822f 0x3ec24d80590742 0xbcc1bb85e30c3e 0x3a607580e88233)) (q (w 0x1cfc3a5839d0d79 0x117c3c7411b8e86 0x211c2cb411f8646 0x1b0c37187410cda) (w 0x6a092c7950f0a 0x19fa00dc743075e 0x184372412794be 0x18c05d41298d02))))) (q (q (q (q (w 0x4b644d80da8257 0x30a051c0a30241 0x1034260412181c6 0x4ce11a8a2c825f) (w 0xc61b880310099 0x1132026c3af0171 0x17241b882ed00b2 0x179c2c880c28173)) (q (w 0x34003871e8273 0x18c096812a801b 0x1eac40d86e6825b 0x28c20d41418d06) (w 0x3ac20940a381ee 0x110435c40f7875e 0x51e2278070828b 0x3620a6c3070179))) (q (q (w 0x218c2f180d50642 0x162c2c682f505de 0x54e03180bb025a 0x1d5a096c0bf0259) (w 0x5320abc4df09aa 0x120417986130a52 0x1104335884c82b7 0x36444d895c82bb)) (q (w 0x4e609c80d882bf 0x1ed2096c2f30259 0x1d0a0b1c48d1066 0x2120b2c74f063a) (w 0xcea042c2eb10a6 0x3520b3c4bd069e 0x36206ac3f5017e 0x10c040411f823e)))) (q (q (q (w 0x4aa021c8bd0306 0x53c3388691017e 0x139c044412b82a2 0x52c460408991e6) (w 0x57e031815e82e7 0xb1c14c870d0185 0x110452b80088187 0x52c3c8803b07ea)) (q (w 0x1bc4176814f0d62 0xcb41e782ea82eb 0x1ee43b580dd14ae 0x243c841778de2) (w 0x11fc1f5830d02ee 0xdc41b982ed02ea 0x1a2c35880630efe 0x1bc40a8814b029e))) (q (q (w 0x5d602c83770286 0x1bc1a9833309c9 0x106423f82230efe 0xea4226844105e6) (w 0x16c40983f50f3e 0xec1bb87cd0f22 0x1be0ba86f10d9e 0x1bc403780bf0f21)) (q (w 0x50c0a5814f0d62 0x3c2037c7ad0f82 0x124414940f18532 0x110415484db0836) (w 0x37452b894b02eb 0x26b420d41778de2 0x2714245417d8832 0x60c3dc829104a6))))))) (q (q (q (q (q (q (w 0x7bc4b5809c82ff 0x60c3dc817f0366 0xab4157862282ff 0x188a0bfc18302fe) (w 0x62e15281830546 0x62c0c4876b002d 0x3d407c85d0802f 0x6cc130829081eb)) (q (w 0x1343e640f98316 0x1e7c21687910076 0x122c43f85d1020e 0x1f3c0c187b901f2) (w 0x1b3c06e818b02fe 0x5e0c4801701ea 0x188a026ca210a6d 0x9240fb819b03b2))) (q (q (w 0x9d4152862281eb 0x266c13340f98492 0xec12b867a82ff 0x8bc11a89710002) (w 0x5fa0c5c76b0f72 0x5c0c5826701ea 0x5c07c826682ff 0x9e431140f98316)) (q (w 0x92c01e418d84e6 0x63435883f501fe 0x5fc0dd81b301f2 0x62c13382690f22) (w 0x9d43114017802e 0x3d4148403d84e2 0x96412a803d0366 0x1042e8403d802e)))) (q (q (q (w 0x3d600b81fd0212 0x1dac49c82a30019 0x6242e880410f72 0x4cc14b80f50306) (w 0xaa401d4041802e 0x97c51940f58002 0x1ee43b58041045e 0xa42020c0170266)) (q (w 0x10600b804104c6 0x942e880c70025 0x5c3b581b90046 0x1dfc3ec8a7a8027) (w 0x2d4096851d0882 0x1bc0b9868b064a 0x854460803b0ab2 0xb435889fd0002))) (q (q (w 0x1f0405285d10192 0x1ee413182930f22 0x6e401186f10366 0x4c0dd80170ed6) (w 0x4c0fd804101ea 0x1742009c04101ea 0x3d40098189009a 0x4e020803d0372)) (q (w 0x1adc36289590d79 0x26e454788c0802f 0x13841fe40238002 0x204c379403d82da) (w 0x544359868d00c6 0x1e4c3798781029e 0x20ca020c7570752 0x3f2026ca830346))))) (q (q (q (q (w 0x18406f40b580c2 0x32645b87a8818f 0x200a06fc0610b29 0x4ba07ac44f055e) (w 0x156400740f9837e 0x9c441285b501ff 0x2fc05d410984ea 0x4be1918138825b)) (q (w 0x4ce373889d001d 0x1e5a07fc0ff0031 0x89407f87450282 0x50600c896b03fe) (w 0x5ce05885590e89 0x122028c0510ea5 0x294c06340038006 0x4b2024c6790db6))) (q (q (w 0x19c434886c300c2 0x1cb402440c78d6e 0x4b62ab86228093 0x40bfc1511181) (w 0x6ac0bb80f08313 0x7dc0a582c700b2 0x9d40c18211117a 0x2a7448b40f18246)) (q (w 0x106440a831f0132 0xea404d89470882 0x2ec40982cb0b12 0x2fc078801900c2) (w 0xfd405987cd0e9a 0x23040a786b10f22 0x50c05340f18076 0x23042ab868b01e2)))) (q (q (q (w 0x3c60c480010122 0x110440a83e905bd 0x28bc06a809b0752 0x45405f858b10c6) (w 0x188c15a8143014e 0x23040a786b10f22 0x26d400c41778076 0x96c2c481f7128e)) (q (w 0x75c0a182c7022a 0x1d342a58527098a 0xbb421341158572 0x44404d876101d6) (w 0x108c225844f0882 0x39c04c8481022a 0x53c35883f502ee 0x1dac3c887cd0d9e))) (q (q (w 0x2cc2ab87b90e9a 0x244460803b0296 0x1c7204cc0f10002 0x48406340b38aa2) (w 0x7ac2d48571018f 0x22e40f1865a81cf 0x1a9407b86b281e3 0x494226869b0d22)) (q (w 0x19bc14d800881ef 0x3dc03081270cf2 0x18402581268013 0x5c14f87a28097) (w 0x21144488281018a 0x12c00bc0e50b12 0x1740c2829b0846 0x99c114800907d6)))))) (q (q (q (q (q (w 0xccc0a7814b058a 0x7c44b8a7f0a06 0xb417f8143095a 0xdc418f837305da) (w 0x114a004c9b9072e 0xb8c3f4814b0666 0x22a4452818505c2 0xe5c1b983710012)) (q (w 0xeac0c240099372 0x7e01488a9114a 0x1d3a00bc29b002d 0x49400b801b8036) (w 0x140c16282670452 0xa621183ab095a 0x1ad43d18a290fa1 0x211443182810a6a))) (q (q (w 0x39400b85890b16 0x5e092801b0536 0x9c41628445000d 0xfac00b822904ce) (w 0xc7c0128029030a 0x7c1b780371146 0xe5c078802b0032 0x52c0a7815100b2)) (q (w 0x5e4dc8143112e 0x294a00dc5510fa1 0x21a00fc0bb018e 0xdbc3e287cb1366) (w 0xac200830f0aa2 0x251c43289b9072e 0x6142af801f0b12 0x50c44b80170042)))) (q (q (q (w 0x640a8814f0296 0x6c02c83970056 0x14407880091372 0x234400089b9072e) (w 0x2004c0990032 0x1dc0a580179372 0x2092004c0990012 0x1a0a010c14101fe)) (q (w 0x37407e80610ab2 0x15405185210836 0x15242a584fb005e 0x7fc01084491312) (w 0xd40848173058e 0x4ec09988d1151e 0x253c00080190292 0x38c05a40218576))) (q (q (w 0xa62ac8000804b 0x1cf40618aa70d4d 0x3344fc402d81c6 0xbe0b78005030e) (w 0x1e5c065807502d1 0xa0c06e80eb026e 0xc7c25c86290ae6 0x21201ac75f120e)) (q (w 0x140c01b84df0956 0xde1b4836d0a02 0x99a025c0570159 0x16ec11485a714c6) (w 0x3ac1d7828311ba 0x4d401b804b0f2e 0xbc01a885100b2 0x3243c3802d113a))))) (q (q (q (q (w 0x44a782210532 0x2643d787450f4e 0x2142016c7ab0ebe 0x4da017c1350462) (w 0x25cc50040038006 0x270418f83350972 0xc05b81310062 0x222c01782ab02d6)) (q (w 0x5c408940038ebe 0xad403c89f1019a 0x1ebc0648002805f 0x227409f802f0f56) (w 0x7fc1128683004a 0x1b1c016882512d6 0x70c01487450ebe 0x5cc01080190212))) (q (q (w 0x264004800115aa 0xe04c8009151e 0x228a010c82b06e5 0x28241b681510286) (w 0x140427080070042 0x9c41cb802b150a 0x1522003c2c504ea 0x228a010c2c307a2)) (q (w 0xf3c0ce810b0622 0x137c17584ad021e 0x6140108a850a02 0xac0a7814b109a) (w 0x54456a8007072e 0x14840be40218286 0xb0c4518549000a 0x11e418988c5061a)))) (q (q (q (w 0xa60a18151072e 0x1a9437283f50171 0x1e3a016c3970f0a 0xbe371867f1036) (w 0x16ac2c880e500bd 0x294430380d08063 0xd601783af0062 0x1b6c3a0805d0595)) (q (w 0xd600c80350d36 0x164022802d14aa 0x25643ce402d8032 0xc404686070dde) (w 0x15cc04780f28063 0x294406286070b22 0x1d0201bc0310252 0xc7c01b8a5302ca))) (q (q (w 0x8a40b0802d06e2 0xe5c00c80cf04ce 0x2c03f833e805b 0x131444581ff005a) (w 0xc3c09e82ff0a06 0x974211876105da 0x841708029030a 0x53c00381510286)) (q (w 0xc1cb814b00a2 0xe04c800915aa 0xa644a784250e01 0x6b40ff828312d6) (w 0x242c04c877d1536 0x16342d38589108a 0x52c36086e10242 0x5440a188e10e7e)))))))) (q (q (q (q (q (q (q (w 0x26456a80030032 0x862a880008013 0xc00480298f06 0x1ddc050800e8013) (w 0xe00c80030012 0x10a004c0a10001 0x25ac4c288bd0662 0x50c0108783138a)) (q (w 0x85c27f888d02a2 0x2600480990006 0x844c2803d0f05 0x13fc004827104ea) (w 0x2604c8003042e 0x9d44c2825b115d 0x3e10b84ff04e2 0x26140078a8f1371))) (q (q (w 0x13fc13882750002 0x27144bf400f842e 0x3c27f8017005b 0x13545084037842e) (w 0x1ec46880011372 0xdc0b7816d117a 0x1ea01bc21709fe 0x13fc0b7807709aa)) (q (w 0xc3c4ed4045842e 0x13fc25682e3118a 0xb40338397150a 0x14428081dd008a) (w 0x223401b83970296 0x85c27f8009001e 0x2001c0990006 0x155c00040099182)))) (q (q (q (w 0x3b2009c0030026 0x9d4096802d8552 0x401d817f003a 0x1f3406f8790806f) (w 0x12e2ab868b0d9e 0x11ec028893b02c1 0x8d4025851509b6 0x1dd405380190452)) (q (w 0x3bc01984bb0136 0x28d40a5814311a2 0x24401b867b1332 0xaa4009817f003a) (w 0xc00480010076 0xcc06b82928067 0x3bc3ba82030332 0x50c51a899911a2))) (q (q (w 0x7401b867b0296 0x24401d817f0552 0x4c00480030002 0xf4c20a84508027) (w 0x26bc26a84bd023a 0x22340e48a1b065e 0xa4c04e804704e2 0x21e4468848b124a)) (q (w 0x5c1548a8f129e 0x400980030142 0x2904218810c803b 0x21e424480f90916) (w 0x286450d84d5129e 0x2382019c72f0552 0x43402c83a1136e 0x11c21881ab01fa))))) (q (q (q (q (w 0xa4c14881ff01ba 0xde00c894f058e 0x1e8a01dc2a30165 0xfd425582cb147a) (w 0x1ad43ca8a8500c2 0x843c188990d1e 0x54427582c30076 0x225c0018013029e)) (q (w 0xaa023c1430002 0x8bc2458701072e 0x6c023894f006e 0x5440008033112e) (w 0x1cbc00e81430296 0x6e00980190006 0xb542558089021d 0x843b88783150a))) (q (q (w 0x53c00080b30442 0x4c00e81430296 0x253c43c89ce8057 0x6c509802b0552) (w 0x6e00980030e5e 0xa8c01d81590055 0x6c10b888d0cf6 0x400980030e5e)) (q (w 0x1c0401687828037 0x4c001800f0042 0x1c02007c27504e2 0x740098a8f000e) (w 0x6c007827504e2 0x9c404f80b2800f 0x1c014800104ea 0x4c001801d0036)))) (q (q (q (w 0x1e1e686b88007 0x1c2007c0710eae 0x123c0364013888e 0x761d487568037) (w 0x1f2010c16d012d 0x5e4006402985c2 0xae0b68044801b 0x20a016c0bf00b5)) (q (w 0xb9c0144033859a 0xde10880428053 0x110420d83a90299 0x1b44363848105e6) (w 0x48c36688bf14d2 0x3c2a4403b81ba 0x532021c2bb0892 0x120422082f3003a))) (q (q (w 0x1d2c3a287410e92 0x10200ec35b0e9e 0xea020c7af0882 0x1bb201dc0c301c6) (w 0x233c01d86e302b6 0xb0c03d8019035a 0xc160814302a2 0xee15a8861151e)) (q (w 0xec3c3815b0f51 0x1d5c00783a90a92 0x4c00e835b0086 0x41201dc0030002) (w 0x11042a187a70ebe 0x50c02040458076 0xd6c02280478f5e 0x11a022c0130006)))))) (q (q (q (q (q (w 0xca023c00306b6 0x3ec1a483270182 0x1a9c4da84b901a6 0x4fc4a388630bca) (w 0x1b9c2d185a50b52 0x1a0c032802503d2 0x7fc112801902e6 0x275c181814d111a)) (q (w 0x209442982f304e2 0x1e1c3af87a90192 0x110436387a50e16 0x21e44a780470076) (w 0xd6c0218a8f008a 0xc0008013003a 0x1abc07086ee804b 0x17ec0a781430b22))) (q (q (w 0xbcc3ab83a9017a 0x1e3c3df86cd0882 0x4c00e80250f56 0x76001835b0086) (w 0x1b0c37180e30185 0x2540ad8025835a 0x52c00e815500ba 0x1564020814f0752)) (q (w 0x641d082c10002 0xad44308a8f00f6 0x50c00785490586 0x1d5c0a283c908fe) (w 0x1104001835b0026 0x9601287408067 0xbcc08c85f70179 0x1bb440986ac8077)))) (q (q (q (w 0x943c7403b8076 0xcc29185250076 0xb0c03d80190742 0x152423f82b50582) (w 0x40a2800f0792 0xea4430814b151e 0xd6c00984410eae 0x136c0a1814f0006)) (q (w 0xc1ad8441001e 0x148c2928116801f 0xbcc3d580c902b6 0x15643d787870f52) (w 0xce4a78824804b 0x1cc00183a90049 0x280a012c0011372 0x8405880eb1282))) (q (q (w 0xaec41287450d8e 0xc14c82b50552 0x27041a5403b8f56 0x5043c38863027e) (w 0x12cc44686250d7e 0x209426282710486 0x292401d894f0a96 0x1ebc01c80c90f56)) (q (w 0x1e5c4688071151e 0x5c000800306b6 0x137c003403b8f52 0x152c2a484d502ae) (w 0x1d5a003c00306b6 0xc1ad8013004a 0x14c45e40139182 0x24a456a8a83046e))))) (q (q (q (q (w 0xae416188250026 0x156400382b50552 0x4001835b1182 0x156401d4007802e) (w 0x1e00380011182 0x22c25e80930e25 0xaec0e3802b009a 0x22f400a804f0cf6)) (q (w 0x25ac4c28275129e 0xd6c10b864d11a2 0x1092009c0170006 0x270400e40158552) (w 0x1e5c26285470a2a 0x15c450189b50ab6 0x168c2d48481128e 0x5cc3d581e90f5e))) (q (q (w 0xad43d4827b15aa 0x894341806503fe 0x64001801712d6 0x42ac87a70026) (w 0x105401c401d8012 0x135401488d1097a 0x1d141178a131482 0x1c001835b003a)) (q (w 0x15643d38013002e 0xca00ec0090002 0x156400b82a9002a 0x9600e80090002) (w 0x156400e80231049 0x2924074401d8002 0xaec36380570f2e 0x744a782210532)))) (q (q (q (w 0x2b543a281730f56 0x1e9c3af8013004a 0x2400080170ab2 0xc1ad80070846) (w 0x53c2a88068800f 0xc1ad81510286 0x1c00084410013 0x1c00480008027)) (q (w 0xd6c29081568013 0x4c48484db0006 0x240038175020e 0x24942488756802f) (w 0x4b400d818101ea 0x1c000800306b6 0x24009890909b6 0xfc19c401b802e))) (q (q (w 0xc1ad851d1186 0x28d200ec90909b6 0x6c13a867b01de 0x5d40838017003a) (w 0x4c00380090552 0x5f41d283be802f 0x4c00b814b0246 0x1c0a8800306b6)) (q (w 0x4e4277806e8037 0x1240738433003b 0xdc0bd801900d6 0xd6c05480af04ce) (w 0x48c000846b0006 0x54400b814b029e 0x2b418f800504ea 0x8e00380130036))))))) (q (q (q (q (q (w 0x1ac024801d01cd 0x99c0bd81830032 0x106c06e80a50156 0x6c056831f0046) (w 0x4235800304ea 0x52c0a781230026 0x6e0038151002e 0xf0200ec55700dd)) (q (w 0x12bc0af80238aae 0x3449a83530eae 0x106c06e8431138a 0x400e801b10c2) (w 0x48c002808108d6 0x544001835b0016 0x1c00980ad063e 0x155c4a5400d8012))) (q (q (w 0x12bc011815f004b 0xeec4ba8353067a 0x52c091835b001a 0x40a8801d002e) (w 0xc7c005800308d6 0x240038013015a 0x1374271833c801b 0x9c416080110a96)) (q (w 0xd6c00580ad001a 0x2400988610006 0x48c012400b8036 0x462ab868a801b) (w 0xea435880d50f21 0x25742c588630aae 0x2c0be800d0022 0x48c00980010006)))) (q (q (q (w 0x54400b814b029e 0x1401b400b800e 0x1cc10b817d07fa 0xc1ad84d515aa) (w 0x3c00480170026 0x52c0a8800b000b 0x2e00380090246 0x5440058005014d)) (q (w 0x400481430296 0xfd42304005800e 0x3ac00186f30dc6 0x1437283230dda) (w 0x85c4b5400b8006 0x253c245898d0d7e 0x2c36d82a9002a 0x444b86eb095e))) (q (q (w 0x140446881668017 0x135450d8ad5041e 0x225c00586ef12ce 0x14001835b0002) (w 0x53c349814b0d6e 0x1b6a005c0070286 0x1bbc50983230062 0x1b9400184c509aa)) (q (w 0x1afc01a400d8032 0x151c123815d0de6 0x52c0a7835b001a 0x1b9436f86eb02a2) (w 0x444b8423000a 0x86c16181ff0016 0x85c00c80651396 0x50c23589e70006))))) (q (q (q (q (w 0x2c2ff800d800e 0x253c4c6400f800e 0x25ac007854309c2 0x2c0008897001a) (w 0x2005c0070286 0x1c0a1800b014e 0xfd405f80268017 0xc1ad87930d66)) (q (w 0x1e842cb858b10c6 0x52c0a780050da2 0x54a006c00b000e 0x1edc38a83f5017e) (w 0x3e2ab80110d62 0xc7c00784d513bd 0x5440a7800301b2 0x3e004800b000e))) (q (q (w 0xb0c40b815d0a95 0x740b18a8309aa 0x11ac001835b06ee 0x4e00484af000e) (w 0x179c2c885970255 0x1c0a58003001e 0x1f1a007c0130016 0x4e52b806f025e)) (q (w 0x1404d800f0f21 0x234401c400f8aae 0xc1ad800f028e 0x3e0048005000e) (w 0x1c241a0802d0d55 0x40c3c2401590ea 0x1e7200bc11f01b6 0x6b43c786af005a)))) (q (q (q (w 0x131414d83b50506 0x11fc1f5822309a2 0x150c280401b86b6 0x178c00b83770036) (w 0x16242c68845128e 0x53c0028003003e 0x1c0a8814b0286 0x6414c82210016)) (q (w 0x244a782a90042 0x1e7200dc00f001a 0x169c08d8035104e 0x7600c801f0b1a) (w 0x1344080802f0f09 0x11fc13383eb016e 0xddc00e84230486 0x178c0f5801702f6))) (q (q (w 0x162c2c688630b4e 0x7fc00c8a13003e 0x9c415a896b111a 0xd6c547801b002a) (w 0x50c0a780050006 0x2c00381510296 0x36007800d0012 0x3c00680130135)) (q (w 0x1423580030aae 0x400580070296 0x25ac01e8984800b 0x40088217117a) (w 0x1ac03186770d0a 0x2c004800500b2 0x3800302a2 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h55 h59 h60 h61 h80 h91 h95 h96 h123 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1302394 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1185,Z2262,Z3737⟩,⟨Z348,(R (R Z1470 u31 31) u61 61),Z2499,Z3908⟩,⟨Z658,(R (R Z1796 u107 107) u115 115),(R (R Z2909 u119 119) u128 128),Z3994⟩,⟨(R Z938 u27 27),Z2025,Z3445,(R Z4111 u121 121)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1226 96),(R (R Z2328 u111 111) u125 125),Z3801⟩,⟨(R u65 Z440 65),Z1519,(R u60 Z2652 60),Z3928⟩,⟨Z722,Z1854,(R (R Z3015 u121 121) u124 124),Z4020⟩,⟨(R u82 Z1008 82),Z2057,Z3536,(R Z4130 u121 121)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),Z2358,Z3837⟩,⟨Z521,(R u96 (R u80 Z1644 80) 96),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R u96 (R u80 Z811 80) 96),(R u34 Z1906 34),Z3221,(R Z4054 u107 107)⟩,⟨Z1070,(R u34 Z2119 34),Z3613,(R Z4154 u115 115)⟩⟩,⟨⟨Z308,(R u123 (R u91 Z1382 91) 123),(R u63 Z2396 63),Z3880⟩,⟨Z620,(R u98 Z1735 98),Z2794,Z3969⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1982 u55 55),Z3319,Z4090⟩,⟨Z1130,Z2185,Z3683,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1198,Z2276,Z3756⟩,⟨(R Z374 u16 16),Z1479,(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨Z664,Z1824,Z2922,Z3998⟩,⟨(R u91 Z960 91),Z2029,Z3462,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2332,Z3809⟩,⟨(R u65 Z447 65),(R u96 Z1530 96),(R u60 Z2665 60),Z3932⟩,⟨(R (R Z747 u16 16) u31 31),Z1872,(R u60 Z3088 60),Z4024⟩,⟨Z1021,Z2064,Z3542,(R Z4135 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2365,Z3858⟩,⟨(R u91 Z546 91),(R u34 (R u1 Z1663 1) 34),Z2757,Z3954⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1917 34),(R (R Z3226 u125 125) u128 128),(R Z4059 u115 115)⟩,⟨Z1075,(R u98 Z2145 98),Z3635,(R Z4159 u121 121)⟩⟩,⟨⟨Z317,Z1394,(R u63 Z2402 63),Z3884⟩,⟨Z626,(R u98 Z1742 98),Z2805,Z3973⟩,⟨(R u82 Z901 82),Z1988,Z3327,Z4095⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2196 u59 59),Z3697,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1213 96),(R Z2300 u61 61),Z3761⟩,⟨(R u80 Z387 80),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨Z668,(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),(R Z4006 u115 115)⟩,⟨(R u18 Z973 18),Z2040,Z3467,(R Z4120 u107 107)⟩⟩,⟨⟨Z139,(R u91 Z1264 91),Z2342,Z3827⟩,⟨Z455,Z1536,Z2706,Z3936⟩,⟨(R u80 Z751 80),Z1886,(R u60 (R Z3096 u59 59) 60),(R Z4028 u115 115)⟩,⟨Z1048,Z2077,Z3582,Z4140⟩⟩,⟨⟨Z261,Z1337,Z2377,Z3862⟩,⟨Z565,(R u98 (R u65 Z1689 65) 98),Z2768,(R Z3958 u121 121)⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z1936 98),(R u63 (R u60 Z3265 60) 63),Z4064⟩,⟨(R u18 Z1095 18),(R u98 Z2157 98),Z3642,(R Z4166 u121 121)⟩⟩,⟨⟨Z335,(R u96 (R u91 Z1421 91) 96),(R Z2458 u16 16),Z3896⟩,⟨Z643,Z1754,(R Z2880 u55 55),Z3977⟩,⟨(R u82 Z909 82),(R (R Z2008 u111 111) u119 119),Z3337,Z4102⟩,⟨Z1158,Z2230,Z3716,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1222 96),(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨(R u1 Z420 1),Z1500,(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨(R Z695 u16 16),(R u98 Z1839 98),(R u60 Z2968 60),(R Z4012 u121 121)⟩,⟨(R u82 Z997 82),Z2047,Z3503,Z4126⟩⟩,⟨⟨(R u1 Z200 1),Z1288,Z2348,Z3831⟩,⟨Z513,(R u96 Z1541 96),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨(R u80 Z804 80),Z1898,(R Z3198 u61 61),Z4033⟩,⟨Z1063,Z2089,Z3593,Z4146⟩⟩,⟨⟨Z300,(R u91 Z1375 91),(R u63 Z2388 63),Z3874⟩,⟨Z575,(R u34 (R Z1729 u2 2) 34),Z2783,Z3963⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R u63 (R u60 Z3270 60) 63),Z4083⟩,⟨(R u82 Z1113 82),Z2174,Z3661,(R u82 Z1113 82)⟩⟩,⟨⟨Z344,(R u91 Z1428 91),(R u80 Z2474 80),Z3902⟩,⟨Z652,Z1768,Z2897,Z3982⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,Z3392,Z4107⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 Z2239 60),Z3722,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1186,Z2267,Z3738⟩,⟨Z349,(R (R Z1471 u31 31) u61 61),(R (R Z2538 u115 115) u121 121),Z3909⟩,⟨Z659,Z1799,(R (R Z2910 u119 119) u128 128),(R Z3995 u107 107)⟩,⟨(R u91 Z948 91),Z2026,Z3451,Z4113⟩⟩,⟨⟨(R u65 Z115 65),Z1227,Z2329,Z3803⟩,⟨(R u65 Z441 65),(R u96 Z1527 96),(R u60 Z2655 60),(R Z3929 u107 107)⟩,⟨Z724,Z1866,(R u60 Z3082 60),Z4021⟩,⟨(R u82 Z1009 82),Z2059,Z3538,Z4132⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),Z2359,Z3839⟩,⟨Z525,(R u96 (R u80 Z1646 80) 96),(R (R Z2752 u119 119) u125 125),(R Z3950 u107 107)⟩,⟨(R u96 (R u80 Z813 80) 96),(R u34 Z1910 34),Z3223,Z4055⟩,⟨Z1071,(R u34 Z2122 34),Z3620,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨Z309,(R u123 (R u91 Z1383 91) 123),(R u63 Z2398 63),Z3881⟩,⟨Z621,(R u98 Z1736 98),Z2799,(R Z3970 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1983 u55 55),Z3321,(R Z4091 u115 115)⟩,⟨Z1135,(R Z2191 u59 59),Z3684,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1201,Z2283,Z3758⟩,⟨(R Z375 u16 16),Z1481,(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z665,(R u98 Z1826 98),Z2932,Z3999⟩,⟨(R Z966 u115 115),Z2030,Z3463,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),Z1242,Z2333,Z3813⟩,⟨(R u65 Z449 65),Z1532,Z2692,Z3933⟩,⟨(R (R Z748 u16 16) u31 31),Z1874,(R u60 (R Z3092 u59 59) 60),Z4025⟩,⟨Z1023,Z2065,Z3543,Z4136⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),Z2367,Z3859⟩,⟨(R u91 Z550 91),(R u34 (R u1 Z1666 1) 34),Z2761,(R Z3955 u115 115)⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),Z4060⟩,⟨Z1076,(R u98 Z2148 98),Z3637,Z4161⟩⟩,⟨⟨Z320,(R u60 Z1410 60),Z2435,Z3885⟩,⟨Z628,(R u98 (R Z1745 u66 66) 98),Z2859,Z3974⟩,⟨(R u82 Z903 82),Z1991,Z3331,Z4096⟩,⟨(R (R Z1154 u31 31) u55 55),Z2223,Z3703,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1215,(R Z2302 u61 61),Z3762⟩,⟨(R u80 Z388 80),(R (R Z1496 u95 95) u125 125),Z2597,Z3919⟩,⟨Z669,(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61),Z4008⟩,⟨(R u18 Z981 18),Z2042,Z3488,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨(R Z188 u66 66),Z1267,Z2343,Z3828⟩,⟨Z460,(R u96 Z1538 96),(R (R Z2721 u55 55) u61 61),(R Z3937 u121 121)⟩,⟨(R u80 Z752 80),Z1892,Z3177,Z4029⟩,⟨Z1051,Z2080,Z3587,(R Z4142 u115 115)⟩⟩,⟨⟨(R Z270 u2 2),(R u91 Z1369 91),Z2380,Z3866⟩,⟨Z568,(R u98 (R u65 Z1692 65) 98),Z2778,Z3960⟩,⟨(R u80 Z825 80),(R u98 Z1937 98),(R u63 Z3266 63),Z4080⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3644,(R u82 Z1103 82)⟩⟩,⟨⟨Z336,(R u91 Z1423 91),(R Z2459 u16 16),Z3897⟩,⟨Z648,Z1763,(R Z2881 u55 55),(R Z3978 u121 121)⟩,⟨(R u82 Z910 82),(R (R Z2009 u111 111) u119 119),Z3339,(R Z4103 u107 107)⟩,⟨Z1167,(R u60 Z2231 60),Z3718,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1223 96),(R (R Z2325 u111 111) u125 125),Z3786⟩,⟨(R u1 Z421 1),Z1508,(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨(R u80 Z700 80),(R u98 Z1841 98),(R u60 Z2969 60),Z4015⟩,⟨(R u82 Z998 82),Z2051,Z3505,(R Z4127 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),Z2349,Z3832⟩,⟨Z516,(R u96 Z1542 96),Z2736,Z3943⟩,⟨(R u96 (R u80 Z806 80) 96),Z1900,(R Z3199 u61 61),Z4051⟩,⟨Z1064,Z2097,Z3594,(R Z4148 u121 121)⟩⟩,⟨⟨Z302,(R u123 (R u91 Z1376 91) 123),(R u63 Z2390 63),Z3875⟩,⟨Z615,(R u98 Z1730 98),Z2787,Z3965⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R u63 Z3272 63),Z4084⟩,⟨(R u82 Z1115 82),Z2175,Z3670,(R u82 Z1115 82)⟩⟩,⟨⟨Z345,Z1447,(R u80 Z2476 80),Z3905⟩,⟨Z654,Z1769,Z2901,Z3985⟩,⟨Z917,Z2019,Z3393,(R Z4108 u115 115)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u60 Z2240 60),Z3724,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1188,(R (R Z2272 u107 107) u124 124),Z3739⟩,⟨Z353,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨Z660,(R u34 Z1810 34),(R Z2911 u128 128),(R Z3996 u107 107)⟩,⟨Z949,Z2027,Z3458,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1228 96),Z2330,Z3805⟩,⟨(R u65 Z443 65),(R u96 Z1528 96),(R u60 Z2656 60),Z3930⟩,⟨Z735,Z1867,(R u60 Z3083 60),Z4022⟩,⟨(R u82 Z1011 82),Z2060,Z3539,Z4133⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),Z2361,Z3840⟩,⟨Z530,(R u96 (R u80 Z1649 80) 96),Z2753,Z3951⟩,⟨(R u80 Z814 80),(R u34 Z1911 34),(R (R Z3224 u125 125) u128 128),Z4056⟩,⟨Z1072,(R u34 Z2128 34),Z3632,(R Z4157 u115 115)⟩⟩,⟨⟨Z310,(R u123 (R u91 Z1387 91) 123),(R u63 Z2399 63),Z3882⟩,⟨Z622,(R u98 Z1739 98),Z2802,Z3971⟩,⟨(R u18 Z894 18),(R Z1984 u55 55),Z3323,(R Z4092 u115 115)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2193 u59 59),Z3686,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1210 96),(R Z2297 u61 61),Z3759⟩,⟨(R Z377 u16 16),Z1490,(R u98 (R u82 Z2583 82) 98),(R Z3915 u121 121)⟩,⟨Z666,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z4000⟩,⟨Z970,Z2031,Z3464,(R (R Z4118 u107 107) u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1256 u27 27),Z2339,Z3823⟩,⟨(R u65 Z450 65),Z1533,(R (R Z2697 u115 115) u124 124),(R Z3934 u115 115)⟩,⟨(R (R Z749 u16 16) u31 31),Z1880,(R u60 (R Z3093 u59 59) 60),Z4026⟩,⟨Z1038,Z2067,Z3559,Z4137⟩⟩,⟨⟨Z244,(R u82 Z1331 82),Z2368,Z3860⟩,⟨(R u91 Z555 91),(R u34 (R u1 Z1668 1) 34),Z2762,Z3956⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1924 34),(R u63 Z3235 63),Z4061⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3639,(R Z4162 u121 121)⟩⟩,⟨⟨Z330,(R u60 Z1414 60),Z2446,Z3886⟩,⟨Z632,Z1746,Z2871,(R Z3975 u115 115)⟩,⟨(R u82 Z906 82),Z1997,Z3333,(R Z4098 u121 121)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u60 Z2226 60),Z3704,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1216 96),Z2311,Z3763⟩,⟨(R u80 Z399 80),(R (R Z1497 u95 95) u125 125),Z2598,Z3920⟩,⟨Z671,(R u98 Z1837 98),Z2965,Z4009⟩,⟨(R u18 Z985 18),Z2043,Z3489,(R Z4123 u107 107)⟩⟩,⟨⟨(R Z189 u66 66),(R u91 Z1273 91),Z2344,Z3829⟩,⟨(R Z510 u66 66),(R u96 Z1539 96),(R (R Z2722 u55 55) u61 61),Z3939⟩,⟨(R u80 Z755 80),Z1893,Z3193,Z4030⟩,⟨Z1053,Z2083,Z3589,Z4144⟩⟩,⟨⟨(R Z296 u66 66),(R u91 Z1370 91),Z2381,Z3868⟩,⟨Z573,(R u98 (R u65 Z1694 65) 98),Z2781,Z3961⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R u63 Z3267 63),(R Z4081 u107 107)⟩,⟨(R u82 Z1107 82),Z2171,Z3651,(R u82 Z1107 82)⟩⟩,⟨⟨Z341,(R u96 (R u91 Z1425 91) 96),(R Z2460 u16 16),Z3899⟩,⟨Z650,Z1764,(R Z2883 u55 55),Z3980⟩,⟨(R u82 Z912 82),(R (R Z2010 u111 111) u119 119),Z3341,Z4104⟩,⟨(R Z1176 u95 95),(R u60 Z2233 60),Z3719,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1224,(R (R Z2326 u111 111) u125 125),Z3787⟩,⟨(R u1 Z424 1),Z1509,(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨(R u80 Z701 80),Z1850,Z3010,Z4016⟩,⟨(R u82 Z1000 82),Z2054,Z3521,Z4128⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),Z2356,Z3833⟩,⟨Z517,Z1546,(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨(R u80 Z808 80),Z1901,(R Z3200 u61 61),Z4052⟩,⟨Z1065,(R (R Z2111 u107 107) u121 121),Z3595,Z4152⟩⟩,⟨⟨Z303,(R u123 (R u91 Z1377 91) 123),(R u63 Z2392 63),Z3876⟩,⟨Z618,(R u98 Z1731 98),Z2788,Z3967⟩,⟨(R u82 (R u65 Z859 65) 82),Z1971,Z3317,Z4085⟩,⟨(R u82 Z1120 82),Z2179,Z3680,(R u82 Z1120 82)⟩⟩,⟨⟨Z346,Z1464,(R u80 Z2479 80),Z3906⟩,⟨Z656,Z1770,(R (R Z2906 u119 119) u128 128),Z3986⟩,⟨Z924,Z2020,Z3397,Z4109⟩,⟨(R (R Z1181 u95 95) u119 119),(R u60 Z2242 60),Z3733,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1192,(R (R Z2273 u107 107) u124 124),Z3741⟩,⟨Z356,Z1478,(R u34 (R u18 Z2560 18) 34),(R Z3912 u115 115)⟩,⟨Z663,(R u34 Z1811 34),Z2920,Z3997⟩,⟨(R u91 Z951 91),Z2028,Z3460,(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),Z1231,Z2331,Z3806⟩,⟨(R u65 Z446 65),(R u96 Z1529 96),(R u60 Z2664 60),Z3931⟩,⟨(R Z746 u16 16),Z1868,(R u60 Z3085 60),(R Z4023 u107 107)⟩,⟨(R u82 Z1012 82),Z2063,Z3540,Z4134⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2363,Z3854⟩,⟨(R u91 Z541 91),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2755,Z3952⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1916 34),(R (R Z3225 u125 125) u128 128),Z4058⟩,⟨Z1074,(R u34 Z2134 34),Z3633,Z4158⟩⟩,⟨⟨Z314,(R (R u91 Z1388 91) u95 95),(R u63 Z2401 63),Z3883⟩,⟨Z624,(R u98 Z1740 98),Z2804,Z3972⟩,⟨(R u18 (R Z900 u2 2) 18),Z1985,Z3325,Z4094⟩,⟨(R Z1152 u55 55),(R Z2195 u59 59),Z3688,(R Z1152 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1212,(R Z2299 u61 61),Z3760⟩,⟨(R Z378 u16 16),(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),Z3917⟩,⟨Z667,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),(R Z4005 u115 115)⟩,⟨(R u18 Z972 18),Z2039,Z3465,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1262 91),Z2341,Z3826⟩,⟨(R u65 Z452 65),Z1535,Z2700,Z3935⟩,⟨(R Z750 u31 31),Z1881,(R u60 (R Z3094 u59 59) 60),Z4027⟩,⟨Z1043,Z2076,Z3560,(R Z4138 u121 121)⟩⟩,⟨⟨Z249,(R u82 Z1332 82),Z2369,Z3861⟩,⟨(R Z560 u107 107),(R u34 (R u1 Z1669 1) 34),Z2767,Z3957⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z1932 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4062 u121 121)⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3641,Z4164⟩⟩,⟨⟨Z333,(R (R Z1415 u27 27) u32 32),Z2456,Z3895⟩,⟨Z634,Z1751,Z2879,Z3976⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z3335,Z4101⟩,⟨Z1156,(R u60 Z2229 60),Z3706,Z1156⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1217 96),Z2320,Z3764⟩,⟨Z406,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3921⟩,⟨(R Z692 u16 16),(R u98 Z1838 98),(R u60 Z2966 60),Z4010⟩,⟨(R u18 Z986 18),Z2045,Z3495,Z4124⟩⟩,⟨⟨(R Z190 u66 66),(R Z1286 u121 121),Z2345,Z3830⟩,⟨Z512,(R u96 Z1540 96),(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨(R (R Z776 u95 95) u111 111),Z1894,Z3194,(R Z4031 u121 121)⟩,⟨Z1058,Z2086,Z3591,Z4145⟩⟩,⟨⟨(R Z299 u66 66),(R u123 (R u91 Z1371 91) 123),(R u63 Z2385 63),Z3873⟩,⟨Z574,(R u98 (R u65 Z1695 65) 98),Z2782,Z3962⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R u63 (R u60 Z3269 60) 63),(R Z4082 u107 107)⟩,⟨(R u82 Z1109 82),Z2172,Z3654,(R u82 Z1109 82)⟩⟩,⟨⟨Z342,(R u96 (R u91 Z1426 91) 96),(R Z2461 u16 16),Z3900⟩,⟨Z651,Z1766,(R Z2884 u55 55),Z3981⟩,⟨(R u82 Z914 82),Z2011,Z3375,Z4105⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2235 60),Z3721,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1225 96),(R Z2327 u125 125),Z3789⟩,⟨(R u1 Z426 1),Z1510,Z2647,Z3927⟩,⟨(R u80 Z713 80),Z1852,(R (R Z3013 u121 121) u124 124),Z4018⟩,⟨(R u82 Z1007 82),Z2056,Z3524,Z4129⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),Z2357,Z3835⟩,⟨Z519,Z1551,(R (R Z2748 u119 119) u125 125),Z3948⟩,⟨(R u96 (R u80 Z809 80) 96),Z1903,(R Z3201 u61 61),Z4053⟩,⟨Z1069,(R (R Z2114 u107 107) u121 121),Z3596,(R Z4153 u115 115)⟩⟩,⟨⟨Z307,(R u91 Z1381 91),(R u63 Z2394 63),Z3877⟩,⟨Z619,(R u98 Z1732 98),Z2793,Z3968⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1979 u55 55),Z3318,Z4086⟩,⟨Z1129,Z2181,Z3682,Z1129⟩⟩,⟨⟨Z347,(R (R Z1469 u31 31) u61 61),(R (R Z2482 u111 111) u128 128),(R Z3907 u107 107)⟩,⟨Z657,Z1779,(R (R Z2907 u119 119) u128 128),Z3992⟩,⟨Z936,Z2021,Z3399,Z4110⟩,⟨Z1182,(R u60 Z2243 60),Z3735,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
