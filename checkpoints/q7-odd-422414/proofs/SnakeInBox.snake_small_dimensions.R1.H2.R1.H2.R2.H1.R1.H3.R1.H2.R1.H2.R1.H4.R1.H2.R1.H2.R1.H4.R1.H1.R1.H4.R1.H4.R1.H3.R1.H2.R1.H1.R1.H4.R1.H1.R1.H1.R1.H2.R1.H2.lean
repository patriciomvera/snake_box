import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 133056611369066) (lf 155659) (lf 155659)) (lf 106114751783085) (lf 1008921229322190992) (lf 16711884985)) (node (lf 47830836387863) (lf 35737953542169) (lf 136904298930391) (lf 3342661)) (node (lf 53328528793625) (lf 4362592303) (lf 53332287299617) (lf 10469810204)) (node (lf 11879653513) (lf 14027399305) (lf 130307900137643) (lf 12483076154))) (node (node (lf 13490069641) (lf 102816619602099) (lf 6241853525) (lf 8255283261)) (node (lf 101715094446217) (lf 136901614297257) (lf 1794139) (lf 3252619)) (node (lf 106113677893785) (lf 292768064398032928) (lf 106994141352965631956762658) (lf 827422)) (node (lf 129205167055019) (lf 1679437) (lf 130307430383788) (lf 136352327729216))) (node (node (lf 25840603766799) (lf 16443154611) (lf 52232775721031) (lf 2040001)) (node (lf 120409073885339) (lf 4501284810151336165402) (lf 6241869853) (lf 128652524994576)) (node (lf 1417385) (lf 1745097) (lf 57181517660198) (lf 102266258800686)) (node (lf 11879686285) (lf 1695823) (lf 134706483716307) (lf 133054732320846))) (node (node (lf 114910844559501) (lf 100617327796375) (lf 66526963769431) (lf 3162407)) (node (lf 121508719730837) (lf 4362575917) (lf 995415378645057692) (lf 15369175064)) (node (lf 127005338443943) (lf 127008023109831) (lf 136904835915977) (lf 113261912113206)) (node (lf 96768768688294) (lf 5436465225) (lf 1117027414004498644) (lf 136354072559706)))) (node (node (node (lf 1237129) (lf 106114751783057) (lf 63228026216531) (lf 1007723)) (node (lf 12282175639) (lf 66524816023593) (lf 136903762043033) (lf 3244363)) (node (lf 18143888220177) (lf 4228341791) (lf 436900846807679008) (lf 133051376877596)) (node (lf 15637749897) (lf 8560262142083443769480) (lf 129758144315562) (lf 133053390143546))) (node (node (lf 110511187435657) (lf 102266796671155) (lf 14564368595) (lf 7852499005)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 4501428942933745877018) (lf 85771570872336)) (node (lf 123708011454621) (lf 12953559217) (lf 133056343867619) (lf 16241279006)) (node (lf 1417261) (lf 7315628109) (lf 7047094321) (lf 15033172035))) (node (node (lf 43433863667727) (lf 12685058197) (lf 423386749323493398) (lf 3195139)) (node (lf 1286173) (lf 102816351084699) (lf 6241820701) (lf 10200793112)) (node (lf 1876141) (lf 125358554317000) (lf 127558852821158) (lf 117659421818926)) (node (lf 15906218125) (lf 423381800648753166) (lf 134156727894194) (lf 14362124374))) (node (node (lf 7674566190327676371080) (lf 101167352037526) (lf 66526963769429) (lf 3326251)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 6510338127) (lf 136349643374616)) (node (lf 12282355879) (lf 1646665) (lf 1049465172316979368) (lf 12214640694)) (node (lf 1450033) (lf 6510223437) (lf 66528306077753) (lf 128657893703776)))) (node (node (node (lf 1368207) (lf 797232803100295312) (lf 133605361361107) (lf 8255332411)) (node (lf 117659959230615) (lf 94300641436780481642561560) (lf 136904298930377) (lf 3342681)) (node (lf 53328528777233) (lf 1581121) (lf 15101304993) (lf 12214255646)) (node (lf 32438747488267) (lf 120410416455883) (lf 893035) (lf 117660629778496))) (node (node (lf 5033517067) (lf 1482805) (lf 14832836821) (lf 67077994676284)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 121510733439131) (lf 102264245534736)) (node (lf 123708011454609) (lf 12953460897) (lf 893029) (lf 12885426211)) (node (lf 4094042157) (lf 13758980237) (lf 6979977264) (lf 16643981379))) (node (node (lf 113811198713999) (lf 1499191) (lf 118211661586583) (lf 3211535)) (node (lf 86322065875085) (lf 102816283967642) (lf 123709890977949) (lf 102264782405656)) (node (lf 30239724216359) (lf 56630687948871) (lf 127008761233574) (lf 15369355310)) (node (lf 279249568330498062) (lf 936862535504150670) (lf 8121131123) (lf 133055269191766))) (node (node (lf 7674638256168252833928) (lf 31339772813337) (lf 53332287234073) (lf 3277113)) (node (lf 34636696870935) (lf 103916399599773) (lf 6376087583) (lf 100066027552796)) (node (lf 1384489) (lf 7047094345) (lf 67627280851019) (lf 133053121708086)) (node (lf 3288719401) (lf 123709085573325) (lf 66528238829624) (lf 15436914790)))) (node (node (node (lf 1630375) (lf 63225610018867) (lf 133055538430163) (lf 8255348845)) (node (lf 3246879176145877778440) (lf 106115288719529) (lf 9150593986187843240136) (lf 3342691)) (node (lf 53330676293657) (lf 35737953509409) (lf 1013430876934635680) (lf 13825064990)) (node (lf 90068884532266470469812234) (lf 119860593524939) (lf 7315497005) (lf 15369502784))) (node (node (lf 112711552966797) (lf 7852236853) (lf 14832803989) (lf 1007679)) (node (lf 50029859676187) (lf 1531963) (lf 120960977551514) (lf 119856431841296)) (node (lf 352291) (lf 680003) (lf 1941733) (lf 15033172003)) (node (lf 12684992683) (lf 15906611405) (lf 549502933931933778) (lf 13825253454))) (node (node (lf 97316511015049) (lf 279253416822489110) (lf 118211594469526) (lf 3227941)) (node (lf 121506572230797) (lf 4094124085) (lf 123709890863261) (lf 117657945423896)) (node (lf 10846928735012546469922) (lf 13893181639) (lf 7047274537) (lf 136351119769646)) (node (lf 97318524510351) (lf 1712209) (lf 112434528969722038816768052) (lf 15369715802))) (node (node (lf 116560313385109) (lf 66524816023607) (lf 123709622509781) (lf 3195205)) (node (lf 35736342749213) (lf 851282596235411612) (lf 1843297) (lf 113260167282716)) (node (lf 11879653543) (lf 14564270279) (lf 549498535348355114) (lf 113262180548666)) (node (lf 4362477613) (lf 123709085573265) (lf 136905641238745) (lf 16644874360))))) (node (node (node (node (node (lf 548875) (lf 136355146301546) (lf 548875) (lf 548875)) (lf 97318524526737) (lf 1008921229322158224) (lf 136904835801273)) (node (lf 47832447000599) (lf 66524816023605) (lf 123709622509721) (lf 3211591)) (node (lf 35736342749201) (lf 4362592287) (lf 436900847076180048) (lf 15369207836)) (node (lf 15637815465) (lf 15638143177) (lf 129207851638955) (lf 15369453626))) (node (node (lf 11342651529) (lf 133602945179827) (lf 7852466261) (lf 8255152189)) (node (lf 119307280490633) (lf 136901614297241) (lf 67626206978131) (lf 3187075)) (node (lf 123705863938201) (lf 292766964886405152) (lf 106994141370980030466244642) (lf 1875998)) (node (lf 102266259734699) (lf 5436448843) (lf 7315726417) (lf 13825065027))) (node (node (lf 43432789811215) (lf 12685090997) (lf 52232641470487) (lf 1843393)) (node (lf 12483526811) (lf 103916399648939) (lf 6510321749) (lf 133050571571216)) (node (lf 1482921) (lf 1876169) (lf 57181517430822) (lf 105564793733166)) (node (lf 15906250925) (lf 423382350740144198) (lf 134706483585203) (lf 136353267253326))) (node (node (lf 114910844559497) (lf 101167352135846) (lf 53332287348761) (lf 3211559)) (node (lf 121508719730829) (lf 4362575901) (lf 1008927826794610844) (lf 126454038577176)) (node (lf 12282306727) (lf 14430101703) (lf 136904835915945) (lf 117659958689846)) (node (lf 96768768688270) (lf 6510223439) (lf 1117027414004498612) (lf 15033213024)))) (node (node (node (lf 1368201) (lf 106114751766673) (lf 102158438020455122562727954) (lf 1007707)) (node (lf 14429659287) (lf 66524816023577) (lf 136904298930389) (lf 3342667)) (node (lf 35736342732825) (lf 4228309039) (lf 123709890961617) (lf 136349911810076)) (node (lf 8560118009301034123400) (lf 1663051) (lf 1062978719843958954) (lf 136351925076026))) (node (node (lf 2885804043) (lf 133053122248883) (lf 14832804051) (lf 7315628093)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 4501428942933745811482) (lf 9663922192)) (node (lf 106113677861009) (lf 12953559201) (lf 133056612303075) (lf 16643981342)) (node (lf 3288703019) (lf 14027432139) (lf 7248609360) (lf 827459))) (node (node (lf 9961593097067841052682) (lf 16443220149) (lf 423386199232135190) (lf 3285391)) (node (lf 88521223397525) (lf 103366643826858) (lf 6241755165) (lf 10200834072)) (node (lf 1876149) (lf 1630279) (lf 1044962122311188646) (lf 119858445107246)) (node (lf 8707709976289488486540) (lf 114912858300615) (lf 134156727763122) (lf 15369683030))) (node (node (lf 7674638247921714299016) (lf 100617260679318) (lf 53332287332377) (lf 3326257)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 6510338079) (lf 10469228572)) (node (lf 127005875364007) (lf 5436416071) (lf 1117020815994978472) (lf 15369420854)) (node (lf 35737416622125) (lf 6510223433) (lf 66527500640313) (lf 133055940280416)))) (node (node (node (lf 1630351) (lf 864788446778294416) (lf 133605361377491) (lf 8255266907)) (node (lf 1253401) (lf 106115288719541) (lf 123709622395033) (lf 3318163)) (node (lf 53330676293661) (lf 35738356162593) (lf 15101272273) (lf 12482723870)) (node (lf 58827831894059) (lf 129206509478091) (lf 7315742765) (lf 119859653066816))) (node (node (lf 95118293082253) (lf 3825639475) (lf 16443449557) (lf 67077457805372)) (node (lf 7969822190145161560200) (lf 9150449853405433594024) (lf 120410684874907) (lf 105562780467216)) (node (lf 1008894837687255184) (lf 869298094524989600) (lf 958565) (lf 13825064995)) (node (lf 7315267629) (lf 14832771277) (lf 59380607877168) (lf 117661569302606))) (node (node (lf 13892968591) (lf 279253966913945638) (lf 118761685926086) (lf 3178785)) (node (lf 103914386186389) (lf 1548349) (lf 121510733455517) (lf 105563317338136)) (node (lf 56628003282983) (lf 12027664488512367419458) (lf 1908841) (lf 126455514972206)) (node (lf 279249568330465294) (lf 114363102478478) (lf 7852679253) (lf 136353804124246))) (node (node (lf 1812111379) (lf 66524279136309) (lf 66526963769369) (lf 3309885)) (node (lf 1318945) (lf 106115557138589) (lf 6376054863) (lf 102265050841116)) (node (lf 3825541159) (lf 5436416009) (lf 67627280850987) (lf 136351656640566)) (node (lf 35737416622097) (lf 114912858316945) (lf 66527433523256) (lf 15704342629)))) (node (node (node (lf 891803995751956616) (lf 32439284424723) (lf 133055538446547) (lf 8255348829)) (node (lf 84122774184073) (lf 106115288719513) (lf 8265118743802991411352) (lf 3342697)) (node (lf 53330676293649) (lf 292768064666533936) (lf 1859683) (lf 14362001438)) (node (lf 102816082665643) (lf 128656686547147) (lf 130307900154029) (lf 126456722931776))) (node (node (lf 112161729937549) (lf 12416622771) (lf 16443416725) (lf 778303)) (node (lf 32437673615379) (lf 67623924949035) (lf 120410617757850) (lf 123154966773776)) (node (lf 417827) (lf 811075) (lf 2007269) (lf 15704342563)) (node (lf 11611234445) (lf 14832738445) (lf 549502933931933746) (lf 15369617486))) (node (node (lf 114910844559503) (lf 101717107957927) (lf 1777753) (lf 3260709)) (node (lf 121508719730843) (lf 4094124077) (lf 1008927827197329612) (lf 119856968712216)) (node (lf 10847144907794660253730) (lf 127008023060679) (lf 8121032777) (lf 102266795671606)) (node (lf 97318524477583) (lf 53331750412365) (lf 136905641320661) (lf 126458467762266))) (node (node (lf 116560313417877) (lf 31339772715033) (lf 136903762043093) (lf 3227973)) (node (lf 53328528793629) (lf 864795044384964764) (lf 53332555800657) (lf 117658213859356)) (node (lf 12416524455) (lf 15638012103) (lf 549497984988561450) (lf 117660227125306)) (node (lf 4362477609) (lf 123709085556881) (lf 136905641107641) (lf 128658296356966))))) (node (node (node (node (node (lf 1161964990027153418) (lf 136355683172466) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 106114751783081) (lf 1008921229187940496) (lf 1121530463204868280)) (node (lf 47832446984211) (lf 66524279119897) (lf 136903762043081) (lf 3342663)) (node (lf 53328528793617) (lf 4228341815) (lf 436900847076180000) (lf 126454307012636)) (node (lf 12416524425) (lf 14564270217) (lf 129758144512202) (lf 126456320278586))) (node (node (lf 13490135177) (lf 133603213615283) (lf 7852499029) (lf 7852630109)) (node (lf 119309428007061) (lf 106115288703129) (lf 67626206978123) (lf 3219847)) (node (lf 106113677893777) (lf 12953559225) (lf 133606435250403) (lf 15435874334)) (node (lf 128654538801323) (lf 6241755211) (lf 7315726385) (lf 14362001475))) (node (node (lf 43433863553039) (lf 12416622741) (lf 423386749323591750) (lf 16644833472)) (node (lf 14631010459) (lf 103916399648923) (lf 6510321741) (lf 136349106503696)) (node (lf 1876137) (lf 1745101) (lf 56631426072614) (lf 11677491246)) (node (lf 12684992653) (lf 423382350740144142) (lf 133605898215603) (lf 119861129461846))) (node (node (lf 114910844690577) (lf 101167352135830) (lf 66526426882121) (lf 3162411)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 6510338139) (lf 128653061865496)) (node (lf 127005875314855) (lf 15503843527) (lf 1117020816129425608) (lf 119858981978166)) (node (lf 96768768655502) (lf 53331750412305) (lf 1117027413064843444) (lf 15369764960)))) (node (node (node (lf 1630345) (lf 106114751733905) (lf 120410953392339) (lf 1007675)) (node (lf 118209782161559) (lf 66524279021593) (lf 123709622493337) (lf 3244369)) (node (lf 53328528777241) (lf 4228309023) (lf 15101305049) (lf 286750)) (node (lf 1400875) (lf 58829979639883) (lf 129207784521898) (lf 12885450816))) (node (node (lf 5033287691) (lf 133053390684339) (lf 16443416787) (lf 67077994807388)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 4501428942383386017818) (lf 95667175669776)) (node (lf 123705863905425) (lf 12953526449) (lf 827491) (lf 11677319203)) (node (lf 4094009387) (lf 14832738507) (lf 7248609328) (lf 15435874371))) (node (node (lf 11745239183) (lf 16443154581) (lf 119311441748167) (lf 3326211)) (node (lf 103914654638235) (lf 103366643826842) (lf 123709890978005) (lf 95667712540696)) (node (lf 125356406571176) (lf 47834058006599) (lf 1044962122311188646) (lf 123156980039726)) (node (lf 1433647) (lf 113813078204559) (lf 133605831098546) (lf 126458199326806))) (node (node (lf 7674638256168252850316) (lf 1515577) (lf 66526426865689) (lf 3277107)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 6376087639) (lf 10469269532)) (node (lf 15503581351) (lf 5973286983) (lf 1925227) (lf 126456051843126)) (node (lf 3288719405) (lf 6510223377) (lf 66528238960728) (lf 136354475212896)))) (node (node (node (lf 1368215) (lf 1466419) (lf 119861130461395) (lf 8255266875)) (node (lf 48930482233367) (lf 101717107974297) (lf 136904298930329) (lf 3162467)) (node (lf 35736342700049) (lf 35738222010417) (lf 15101272225) (lf 12885426206)) (node (lf 90067113590792198824411146) (lf 129207314784459) (lf 893005) (lf 123158187999296))) (node (node (lf 112710479126669) (lf 4094107701) (lf 14564368533) (lf 63778922922044)) (node (lf 1269787) (lf 9150418326558640242840) (lf 120960977617098) (lf 113259361976336)) (node (lf 1008911880453062800) (lf 581699) (lf 1876195) (lf 14362001443)) (node (lf 7315365933) (lf 15906513101) (lf 1990771) (lf 119860592590926))) (node (node (lf 1187857) (lf 279253966913945622) (lf 118761685926038) (lf 3178789)) (node (lf 121506572230805) (lf 35738222026781) (lf 121510733389981) (lf 10201096216)) (node (lf 56628540153895) (lf 118211393167559) (lf 8121032807) (lf 128654538260526)) (node (lf 279249018239107086) (lf 114363102445710) (lf 8121131093) (lf 123159932829786))) (node (node (lf 99516339658901) (lf 35737953558569) (lf 66526426767385) (lf 3350935)) (node (lf 18144022470681) (lf 106115557073053) (lf 6376054815) (lf 105563585773596)) (node (lf 3825606697) (lf 7047159881) (lf 549498535348551754) (lf 105565599039546)) (node (lf 4362477615) (lf 123709085573321) (lf 16712114409) (lf 15705350250)))) (node (node (node (lf 10268844169) (lf 63225878470707) (lf 5973385299) (lf 8255348797)) (node (lf 101715094462613) (lf 136902151184567) (lf 9150593986187843141784) (lf 3285391)) (node (lf 87046201075363972785569808) (lf 292768064666533920) (lf 63229100089443) (lf 14630469662)) (node (lf 129204361732267) (lf 128657491853515) (lf 130307833233612) (lf 128655746220096))) (node (node (lf 112161730035853) (lf 12685058227) (lf 9003002018649834406036) (lf 8188051518)) (node (lf 32437673615371) (lf 4501284810151336230954) (lf 1810525) (lf 15369109520)) (node (lf 811043) (lf 11953940565911115726914) (lf 1892455) (lf 16643981347)) (node (lf 15906218155) (lf 15906480269) (lf 549502933931802674) (lf 126457662455886))) (node (node (lf 97316510998665) (lf 101717107957911) (lf 53332287348821) (lf 3309861)) (node (lf 103914386137229) (lf 4094124061) (lf 1008927827197329564) (lf 123155503644696)) (node (lf 100617059377319) (lf 14430052551) (lf 8121032745) (lf 105565330604086)) (node (lf 96218744414351) (lf 5436465229) (lf 136905641320629) (lf 128657491050586))) (node (node (lf 1237015) (lf 66524279136297) (lf 119311441764505) (lf 3260741)) (node (lf 18144022437905) (lf 4362592315) (lf 53332555800609) (lf 119857237147676)) (node (lf 15637749927) (lf 14564335817) (lf 130307900334283) (lf 119859250413626)) (node (lf 4362477585) (lf 123709085524113) (lf 16712016089) (lf 133056342933606))))) (node (node (node (node (lf 1171593) (lf 97318524493969) (lf 1728595) (lf 1007731)) (node (lf 47832447049751) (lf 35737953443865) (lf 119311441666201) (lf 3162443)) (node (lf 53330676293663) (lf 4228341807) (lf 436900847076114464) (lf 128653330300956)) (node (lf 15637881001) (lf 15638012041) (lf 129758144512170) (lf 128655343566906))) (node (node (lf 92919001391241) (lf 133603213631667) (lf 6241820693) (lf 7852630077)) (node (lf 119309428007049) (lf 136902151184565) (lf 4501428942933745877066) (lf 83572547584016)) (node (lf 123705863938193) (lf 106115557105825) (lf 128658297356515) (lf 15704342558)) (node (lf 128655344107691) (lf 6241787981) (lf 7315529777) (lf 14630469699))) (node (node (lf 43433863536651) (lf 16443187381) (lf 423386749323591702) (lf 3162371)) (node (lf 14631256219) (lf 103916399583387) (lf 6510321693) (lf 85772107743256)) (node (lf 1482925) (lf 1876173) (lf 127558852821190) (lf 113261375242286)) (node (lf 15906349229) (lf 423382350740111374) (lf 134156727894226) (lf 123159664394326))) (node (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 66526426882073) (lf 3244331)) (node (lf 8117288054694580748428) (lf 95507501207548606221221916) (lf 6510338135) (lf 133051108442136)) (node (lf 15503532199) (lf 15503909063) (lf 1117020816129425576) (lf 123157516910646)) (node (lf 96218677297294) (lf 5436465169) (lf 2039929) (lf 126458870415456)))) (node (node (node (lf 1237135) (lf 864788446912544936) (lf 133605092925651) (lf 8255332459)) (node (lf 14429905047) (lf 94300641405253634983526424) (lf 136903762026649) (lf 3162451)) (node (lf 35736342732817) (lf 4228243487) (lf 15101305041) (lf 11677319198)) (node (lf 32438747504683) (lf 99740291233316286277107722) (lf 1941613) (lf 113262583201856))) (node (node (lf 2885902347) (lf 133053390700723) (lf 14295916693) (lf 67077994807356)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 121510733439179) (lf 100065222246416)) (node (lf 123708011454617) (lf 12953526433) (lf 860261) (lf 12482723875)) (node (lf 7315234859) (lf 15906480331) (lf 7248412720) (lf 15704342595))) (node (node (lf 13892722831) (lf 9002857885867424759956) (lf 119311441748119) (lf 3350935)) (node (lf 121506840682651) (lf 103366643761306) (lf 123709890977997) (lf 100065759117336)) (node (lf 1368103) (lf 56630151028807) (lf 127558852591782) (lf 11677769774)) (node (lf 279249568330498086) (lf 114363102478534) (lf 2007157) (lf 128657222615126))) (node (node (lf 7674638256168252850312) (lf 35737953558581) (lf 66526963769417) (lf 3211577)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 6376087631) (lf 95667980976156)) (node (lf 15503646887) (lf 5973352521) (lf 59930565173323) (lf 128655075131446)) (node (lf 35737416622121) (lf 101553310987325458780586000) (lf 66528238960696) (lf 15435874405)))) (node (node (node (lf 1630359) (lf 32439284441139) (lf 133055269994707) (lf 8255135803)) (node (lf 3246879176145877778452) (lf 136901614297269) (lf 136903761928345) (lf 3309923)) (node (lf 53328528744465) (lf 35738222010401) (lf 15101206689) (lf 548894)) (node (lf 90068884478223274941366282) (lf 129207314800843) (lf 892973) (lf 12885729344))) (node (node (lf 112711552868493) (lf 7852204085) (lf 16443482325) (lf 1007711)) (node (lf 32437673631771) (lf 9150449853405299277976) (lf 120960977617050) (lf 117657408552976)) (node (lf 319523) (lf 614467) (lf 1908965) (lf 14630469667)) (node (lf 11879686315) (lf 14027432077) (lf 63228563054643) (lf 123159127523406))) (node (node (lf 114908697059469) (lf 279253966913847318) (lf 118761685827734) (lf 3195173)) (node (lf 103914386186381) (lf 4362575931) (lf 123709890928797) (lf 113259898847256)) (node (lf 56628540203047) (lf 127007486189767) (lf 7047274569) (lf 133052584837166)) (node (lf 97318524510375) (lf 113813011087502) (lf 8121131061) (lf 14630559834))) (node (node (lf 117108525703317) (lf 35737953558553) (lf 103971162662587912732344344) (lf 3178821)) (node (lf 18144022470673) (lf 864795044787683500) (lf 6375989279) (lf 10469531676)) (node (lf 7046897705) (lf 14027399367) (lf 549498535348551722) (lf 12482797626)) (node (lf 3288719377) (lf 114912858284177) (lf 16712114361) (lf 16242221170)))) (node (node (node (lf 11342585993) (lf 92487031319405306755432466) (lf 6241820755) (lf 8255283293)) (node (lf 119309428007063) (lf 101717107875993) (lf 9150593986187708924056) (lf 3309941)) (node (lf 88521223381137) (lf 292768064666468384) (lf 106993846205060452603936802) (lf 15033171998)) (node (lf 129205167038635) (lf 128657491869899) (lf 130307833233580) (lf 133053792796736))) (node (node (lf 1171471) (lf 12148170901) (lf 1761367) (lf 2040033)) (node (lf 50031738740763) (lf 4501284810151336230938) (lf 6510321755) (lf 126453501706256)) (node (lf 10773348927599370633250) (lf 1679561) (lf 57181517660230) (lf 100067235512366)) (node (lf 12685025453) (lf 8707854109071898132620) (lf 549502383035138098) (lf 128656685744206))) (node (node (lf 114908697043081) (lf 101717107859607) (lf 53332287348809) (lf 3326245)) (node (lf 121506572181645) (lf 4362575925) (lf 1008927827197264028) (lf 10201374744)) (node (lf 11745435815) (lf 15503794375) (lf 108807751456828358694338600) (lf 12214362166)) (node (lf 792729753094504590) (lf 53331750412361) (lf 134706483601589) (lf 133055537627226))) (node (node (lf 30238650343447) (lf 66524279136281) (lf 123709622509769) (lf 3293509)) (node (lf 35736342749209) (lf 4362592311) (lf 53332555735073) (lf 123155772080156)) (node (lf 12416589993) (lf 15638077641) (lf 130307900334251) (lf 123157785346106)) (node (lf 91880723694654925561987088) (lf 1008921229322191048) (lf 16712016057) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d32403c41308a5 0x1d0a404c6bb03ee 0x1aca405c1f703fa 0x202e40586ad03ea) (w 0x20361f184e90785 0xf4a407c37d0691 0x115a408c3d706ee 0x202c2d848138116)) (q (w 0x205e02081d0902b 0x1fb240cc1570a89 0x1b8a40dc7e70aaa 0xfcc1e9481d88e6) (w 0x1f9a410c051103f 0xc8240ec7ff103a 0x2d4166482383fa 0x209e13c85ee904b))) (q (q (w 0x151a414c37d093d 0x3c22b482b8a4a 0xd22417c3d5105b 0x15542f64831890e) (w 0xc0417f873e9067 0x20de1458320906b 0x18f241cc4eb0a11 0xfb435f483b8c2e)) (q (w 0x20fe1f686aa907b 0x94a420c01107a9 0x1502421c2ff04f2 0x3c1eb4845829e) (w 0x21261cb84b4908f 0xf52425c17d0ad5 0xeac407484d801e 0xd22428c3d5109f)))) (q (q (q (w 0xf4a429c3f307ee 0x6840f348558026 0x73a42cc16910af 0x89c132485b82ae) (w 0x217e0b4826890bb 0x7d419048618112 0x1c3c0d0871290c7 0x219e230883290cb)) (q (w 0x17b2434c26d0be1 0x45c284486b8aa6 0xc3438a486d87da 0x18543be486f8eba) (w 0xbfc3ad48718c26 0x21441eb487385fa 0x153c0c3826290a3 0x155440a487582ca))) (q (q (w 0x1394275871c902b 0x1f54278871e90ef 0x64c0e8487790ee 0x21ee387871310f3) (w 0x21f608381030d75 0x21fe18082fd0e81 0x16c2440c4610a11 0x5b42a745eb8bd6)) (q (w 0x22161fc83d49107 0x1792443c2d70635 0x7d40e74889848e 0x175c16c862e9117) (w 0xddc1be8456911b 0x22462aa8542911f 0x2092449c5550be5 0x8ec114482585a6))))) (q (q (q (q (w 0x1be41cb8706912b 0x5ac2a448978dfa 0x226e181831e9133 0xc7a44ec2a50299) (w 0x13ac283489f85fa 0x228e276871c9143 0x1df2452c3050e25 0x193c34048a78c16)) (q (w 0xd22454c65f067a 0xd841e748ab87ea 0x22ae26788aa915b 0x20c244ec2ab1139) (w 0x139c3c8483188fa 0xfc41a448af8f2a 0x22ce3cc878f1163 0x22d638c84f50f65))) (q (q (w 0x22de38a84f50f21 0x22e627b84f30e35 0xc2438a48b5916a 0x9e43e948bb85fa) (w 0x9aa45ec7910ec6 0x11843b948bf82d6 0x1fb2460c7670ec6 0x230e3b3879504f2)) (q (w 0x4fc33786a50cad 0x231e100814c918b 0x19b2464c6070c61 0x87e32d821f0c96) (w 0xcf2325c7cb0299 0x193c32f465b8cee 0xbfc388464f827e 0x13d4273871e8cbf)))) (q (q (q (w 0x232e29d85c88cdb 0x6840f048cd8a6a 0x23461858742919f 0x161a469c1a10b11) (w 0x139c28348d58a4a 0x10e4070807a91af 0xf1c3a348d98492 0x1c3c27a874891b7)) (q (w 0x1c8c27a87ca91bb 0x1e1c30b87dc91bf 0xc243a0487190e2 0xc1c38948e18e1e) (w 0x1c3a183c8e1061e 0x1c6a471c74709ee 0x13c43e248a39146 0x153a451c8a309ea))) (q (q (w 0x5ac0f348e582d6 0x1ca4113871291cf 0x18f2474c6070c1a 0xb8c37748eb8c0e) (w 0x1c54180870e91db 0xc0c187874291df 0x13c43f048ef91de 0x13dc3e148f18e56)) (q (w 0x13d43e948f38e56 0xc0c19048f58e56 0x10e406a807a91ef 0x1f1c275871a91f3) (w 0x13ac392466d8cda 0x147439348fb8fce 0x14743f448fd8e52 0x23fe47e84eb0fd6)))))) (q (q (q (q (q (w 0x1f92480c23f00f5 0x1f52481c72309d6 0x171a05cc6ff0172 0x74a482c5350a76) (w 0x8841654907861e 0xeac202490985d2 0x242e1ea83d706fa 0x24363a484610eb1)) (q (w 0x243e37f84c10fa9 0x24460dc81c70b11 0x244e29c83b50b41 0x24561a083450809) (w 0x95a48bc5d10be1 0xd941ea49198106 0x2476171831c9237 0x247e0a081470569))) (q (q (w 0xafa490c4670be1 0x16442bb4923843a 0x249e2aa85aa924b 0x24a60a081470565) (w 0x1f6a495c3630035 0x17c2496c76502ae 0x1644316492f88e6 0x24ce10e85ba9263)) (q (w 0xe2249ac2150595 0x7dc2d74937830e 0xf641ea493987da 0x8ec12182cc9277) (w 0x191e3518646927b 0x24fe09f80050caa 0x1caa4a0c5530bdd 0x1fc12b49438ba2)))) (q (q (q (w 0x16f42218254928b 0x1ea221c63b0c6e 0x9e43ce4947886a 0x85412c49499006) (w 0x25361f685ae9297 0x18ca497c27f125d 0x5c1ea494f8b22 0x254e2e885bc92a3)) (q (w 0x138a0d3c1b7034d 0x7a418f49558856 0x256610a825492af 0x1ba24adc14f04ad) (w 0x15ea4aec27704f2 0x9e43a1495f8a3a 0x9fc2f849618e7e 0x259625e862c92c7))) (q (q (w 0xf5a294c5350a51 0x17442214967872e 0xfb40fb85b08887 0x25ae0ab825292d3) (w 0x25b627484eb0e31 0x25b43db84f70e3d 0x25be43b839712db 0x78a4b8c01903c9)) (q (w 0xfb42d849738342 0x1b2427586dc92eb 0x25e613c871492ef 0x25ee3b384eb0e21) (w 0x16ba4bec21d0b7d 0x7dc0e8497f8b1e 0x260e0ab81d29303 0x9fc4c2c07f04a9))))) (q (q (q (q (w 0x2626275870e930f 0x13ac393498b8e9a 0x6fc0f1498d8fd2 0x5e40f1498f8372) (w 0x264e20884b49323 0x94a4cac20d00cd 0x1a8c3474997842a 0x1a1e35186868d1f)) (q (w 0x12ea455c4cd1155 0x154c2f94999872e 0x208e31d88229337 0x17ba4cec4670be5) (w 0x145c1ea499f8b9e 0x268613f87a08a2f 0x11541aa84790691 0x213c42049a388b2))) (q (q (w 0x6422b84590852 0x21063cc8015116e 0x1e3a427c4f70e29 0x441eb884f1082) (w 0x213c3c748418032 0x12ea420c841134b 0x16442d749a78826 0x1e3c1fa88b29353)) (q (w 0x26b626784b89357 0x12d24d7c4cf0691 0xb7437a49b1899e 0x26d62aa85ee9367) (w 0x544dbc01908b1 0x26ee21883489373 0x26f61d9888f08aa 0x26fe008801907a1)))) (q (q (q (w 0x11524e0c01908ad 0x26ac1ea49c386f2 0x51c10949c58f1e 0x272623c8456938f) (w 0x272e23c847f0691 0x9b413f82690eb9 0x273e1b18458939b 0x27463c984f10e29)) (q (w 0x24aa4e9c5510f35 0xd8c1a48457070a 0x24ae1c88799081a 0x27563ca84eb0e29) (w 0x21043cc892b1346 0x213e427878f0722 0x22da248c4910691 0x16e2427c9d1109e))) (q (q (w 0x257c3cd492b8ba2 0x272c1c889d092bf 0xf343cc88b708ae 0xada1e6c9d5109e) (w 0xf344d2484f8282 0x275e1d684b6879b 0x1b4c3d089cd122d 0x115c22d84830902)) (q (w 0x116442084130f3e 0x21064e889d5116e 0x21524e6c42b0691 0xf364d28841079a) (w 0x17ba4d2c4cd135d 0x84c0f249d98ba2 0xfc420689a293b7 0x13dc3c9878f1356))))))) (q (q (q (q (q (q (w 0x1e6438a88b709e2 0xd8c3c743cd879a 0x22bc420879509d2 0x55c2a043cd879a) (w 0x22cc1c883d09083 0x114c23f84791396 0x1e3c3cc800f002e 0x22ce1e58452915f)) (q (w 0xf3438a84f7115d 0x13dc4e248af93aa 0x11442068715001e 0xf361e689d5115e) (w 0x2742457c5550b59 0x146c2ba43cd879a 0x26ae31b86329347 0x16aa1e6c3cd116d))) (q (q (w 0xfd445848b78b22 0x21e631d88789163 0xcf400286470ced 0x85c10d893e8c8f) (w 0x86e12585e4842f 0x9aa49fc51b0b91 0x15542d849c5844e 0x275611382d093a3)) (q (w 0x4fa4eec2eb059d 0x13cc3a449df9152 0x13b43a549e18e8e 0x13b436d49e38e92) (w 0x55c37149e58db2 0x149e29a852693cf 0x27a63a384e90e99 0x137626e834509bd)))) (q (q (q (w 0x115226fc3ed0a11 0x20c440949eb8826 0x27b621b85c69027 0xc724f7c411096e) (w 0xe5c1e749f18c72 0x1d1c4fac8b113e7 0x1d44292875306a2 0x118c28249f78696)) (q (w 0x270c22c49f98c6e 0x87e10f813e9387 0x12ea4fdc637088d 0x89c2e649d793ae) (w 0xc2416b82be93fb 0xdfc1bb854e93ff 0x280e1cd84b49403 0x17b2502c8350c79))) (q (q (w 0x151c2e385530b9e 0x28261f183c4940f 0x282e30485910ae9 0x1236249848d0691) (w 0xb2a245c48b0921 0x17ca248c2410496 0x1122506c55508e6 0x1b1a507c08108c6)) (q (w 0x1b2508c6a701ee 0x1162509c071000e 0x12fc2554a1586c2 0x26440f34a178c16) (w 0x215642a83ce9323 0x172250cc391103d 0xfac2d54a1b844e 0x23bc19045578aae))))) (q (q (q (q (w 0x1d0c0fd85ad02ee 0x4fc21188a8943b 0x1cb43a28a1d0a0a 0x22a61f583e90e9e) (w 0xcf44d3845d0e91 0x1d2c33f83970182 0x1a4c3aa87570e82 0x181c306860b11da)) (q (w 0x18b431a865d0c12 0x1d1450e88a9027e 0xfa43a1874f0e5a 0x1d1c4c4850507d6) (w 0x8dc18e48a987c6 0x18ca31ac2df0c6a 0x22a416f86350c72 0x18d63a189890a0e))) (q (q (w 0x182c3ab84130e95 0x176c2b548a98c0e 0x269e1f185aa9313 0x172a50ec0830891) (w 0xb4c167495992b2 0x28860438448943f 0x269a511c1010a11 0x28843874a258aaa)) (q (w 0x28a6305863c944f 0x1412515c4730a09 0xd442244a2d897e 0x28c625f862c945f) (w 0x3ec519c4c70a09 0x28de377870f146b 0x28e60b1829f04d1 0x18f2340c6810679)))) (q (q (q (w 0x740544a3b8c1a 0x28fe186873e947b 0x1522520ca210e7d 0x29162a38a438032) (w 0x171c2d081411312 0x15a24c4c3450a4a 0x14fa523c5a10282 0x2343664a498aaa)) (q (w 0x293628d853e9497 0x2612527ca490ea5 0x12fc2814985861a 0x294e13f85f294a3) (w 0x19043a1887f0c79 0x1d0430b84ef14ab 0x296631f874c94af 0x296e3a188351451))) (q (q (w 0x296a52ec58f1449 0x296e3a384ef0c86 0x293a52fc6430e85 0x298e2e38a618a36) (w 0x15540de8a4d0b19 0x29961a287510b42 0x297a533c8330ea5 0x297e113863d10fe)) (q (w 0x16aa534ca250e8d 0x3e44f84a6b87b2 0x29b6080870e93e3 0x29be36684bf0a0a) (w 0x272c23e8a718e9a 0xd143a8808f08aa 0x114c00b845494e7 0x9fc4c2870e94eb)))))) (q (q (q (q (q (w 0x11f43668a730e7e 0x172c10a847b0eb2 0x116c2728a750866 0x1d4453a89cb0e9a) (w 0x173c5334a73868a 0x141253bc5db0eb2 0x19043a14a798232 0x123c3668a7914f7)) (q (w 0x26fc095840494fb 0x191414d82690666 0x28e40a681c3038e 0x29f424e8a7f8112) (w 0x12763a683450ea2 0x1b3453ec2a30c09 0x1d0c0a08a790ad2 0x29e63a886410b42))) (q (q (w 0x127453c8a7f14dd 0x1d3425f83450ea2 0x1d6224ec74b13c6 0x12743a38a5d14ae) (w 0x89c11187530e9a 0x1d2c5398a770b96 0x1c3c05f89fe893b 0x127430586430e86)) (q (w 0x172c10a82270e82 0x140a24ec74b14ee 0x1d0a4ffc85507b2 0x29be3208a57940a) (w 0x27fc3a38a5d0eb2 0x1d6252ec60b097e 0xfe431f8643102a 0x296c53cc85507b2)))) (q (q (q (w 0x278c24e8a5d0e9a 0x12763a9874b14e6 0x181252dc60b14dd 0x1b3452d82a3148e) (w 0x1d4448684630bb6 0x116c5398749068a 0x1d1c1a88a64948f 0x296e2ed875914f2)) (q (w 0x18fc52eca490eb1 0x146c53c874706a2 0x29cc3a48a5b0b8e 0x1274523874d0ea6) (w 0x12763a58a7313c6 0x291e4e78363108d 0x14fa52dca250eb1 0x13c1eb8a658696))) (q (q (w 0x29ce2aa8855080a 0x28c630585cf1461 0x295e52f864314ad 0x182c53b890d0e9a) (w 0x10cc2ed8a7513c6 0x12742be85c70b9a 0x44c282449d8e96 0x297e37786410e86)) (q (w 0x163c3a68a7314d1 0x139c3a98a5f0eb2 0x44c31a4a5f8e9a 0x19042d087430352) (w 0x2434377858f0ea2 0x171c3a4851b14be 0x10c421b874d14ea 0x12d425e84d3099a))))) (q (q (q (q (w 0x1d0231ac49d068a 0x24345334a5f9476 0x299e2e785db0eb2 0x28ea534c9610bdd) (w 0x29a4113874110fe 0x1d3432187430aaa 0x29d43ac89e114ce 0x17342e784330bb6)) (q (w 0x18d42be83970b8e 0x68a24ec753093a 0xb2c3a046358592 0x1d444c4849c94cf) (w 0x26262e7862c893b 0x20d453d4a698b8e 0xd2c5378a5c94e7 0x296a52ec753079e))) (q (q (w 0x1d4c52e874714de 0x288e511870e94b7 0x6452ec01704d1 0x289452a875894ef) (w 0x296c11388550e8e 0x146c272860b0ea6 0x1d0424885e494ab 0x1cfc31e830514e6)) (q (w 0x26242e543058ea2 0xebc2c78a6914aa 0xd2425f860b076a 0x16ba4c4c751093a) (w 0x116c2814a5587c6 0x13bc3058a5694b7 0x26243a688550e8e 0x1d441a483af076a)))) (q (q (q (w 0x541324a57893a 0xc1453cc26314d3 0x17342bf863f1112 0x1d1c2778a570b96) (w 0x182c1da83af10aa 0x1d343a8849d0692 0x20422443059312 0xc34113873e9313)) (q (w 0x12d43a54a57860e 0xd241dc83af060a 0x2912182c751093a 0x5342f28a7f8ac6) (w 0x14942e385cd0482 0x12741a4859b060a 0xb5c15e43058ea2 0x19040c6874305fa))) (q (q (w 0x1714113858d0e82 0x299a24ec305042a 0x15fc31982d305ae 0x19043a18a310b92) (w 0x182c25f8a6f093a 0x1d1a24ec4e50b1e 0x21522bfc855134e 0x15544d3874714d6)) (q (w 0x1d4c2c7849d0eb2 0xd44222449d8e9a 0x21fe113887e9463 0x1ab4533c1050e1d) (w 0x182c25f84a69503 0x101c272849d0716 0x111224ec74d060a 0x2245374a8389ce)))))))) (q (q (q (q (q (q (q (w 0x8c060807b015e 0x16340a682af0346 0x12e427385c10bba 0x118c366845b0772) (w 0x21543a383511506 0xd241da83af0b36 0x101c3a987510822 0x12743a584130e92)) (q (w 0x2812537c74d060a 0x1d24320874309ce 0x1d2c3a68413140b 0x29bc53e8305093a) (w 0x154c23186cd08b6 0xd442038a830b56 0xed442a874707c6 0x10441a4874d075e))) (q (q (w 0x1d2c20987490ea2 0x163c3a98305093a 0x131c07d850694df 0x1d04060870f0dde) (w 0x1d1c1f18a6f0c1a 0x104c3a484e710aa 0xee41d784b9076a 0x12743a584110692)) (q (w 0x29be3a68751060a 0x29bc3ac85550afd 0x10441a483af076a 0x1d443a6849d0e96) (w 0x12763a983050b1e 0x294c39f457f8c7e 0x29be09686cc94a7 0x16b42f9880b0516)))) (q (q (q (w 0x23bc31e4a7d8e86 0x1d1c2778a838c86 0x104c454874b10aa 0x1a5435186769153) (w 0xf9c2d54677867a 0x1b3409686ad150b 0x28c422d84670a32 0x1d2442a874713c2)) (q (w 0xebc1dc83b51152 0x127418284070b1e 0x1d4c2bf87590aaa 0x119c1138a529153) (w 0x48c07686cd018e 0x129c2e484c10dde 0x155442a838b0afa 0x278c3a4842d085e))) (q (q (w 0x1d4c2bf8759081e 0x1d2c3058519080e 0x16840e481c70822 0xc141a484290856) (w 0x15f63a888a9093a 0x1634260838b094d 0x2924091851b0dde 0xd4422284670d9a)) (q (w 0x182c0de857d0e8e 0x278c3a485190b42 0x10ac208874b081e 0x22a43a883490852) (w 0x1d4c24e857f0eb2 0x15545358305080e 0x1d4c2bf87590b1e 0x15f609686ac893b))))) (q (q (q (q (w 0x98a2bfc17f04d1 0xf8c28148a98532 0x6f41c5858c94a7 0x2a1e1a285a1094e) (w 0x17741a4859b0299 0x5942a44a89885a 0x1d4453f8a889517 0x29fe24e8525060a)) (q (w 0x16ac2a983670a8d 0xed4456874707c6 0x1d441a48415075e 0xc1424e85250b1e) (w 0x139430584bf150e 0xc1420387510942 0x12e2543c49d0a4a 0xee42cd858d0c6a))) (q (q (w 0x14942088349075e 0x2a1c2e4874b0c6b 0xc1424e852514fe 0xcf253fca590ea2) (w 0x15ac522467b8cf6 0x154c5224a878282 0x2a361b285509513 0x212e2a3884b0aa1)) (q (w 0xd9c25084150609 0x12743a885251096 0x2a1c2d04a8f94fe 0x1d442928a8f068a) (w 0x290a547ca7f093a 0x17242f281430ad6 0x2a3c3a584110c6a 0xc143a88a7f1096)))) (q (q (q (w 0x12a2182c49d0a4a 0x296c53a449d816a 0x1394528463587c6 0x28a252dc3e314a3) (w 0xe4c5234a7f89ca 0x2a4625f8506951f 0x1d1a53dc11b14f5 0x2a3c53a845b14b6)) (q (w 0x18d252dc7510692 0x12f4523874713d2 0x296c3a58395096a 0x1d441a484f90c6b) (w 0x17ec1324a5b94b2 0x28163058a048bf7 0x235a547c01d00d1 0x1d1c1f1870f01f6))) (q (q (w 0x13541d986ef10aa 0x1d2c1ca84b5097a 0x1d243a88349140a 0x2a4e1c98854940b) (w 0x296254ac3491162 0x26c2502ca5b140a 0x2a5e3a589b1872a 0x18f454cc64111dd)) (q (w 0x2a6e305874909ce 0xa8c54ec08904c9 0x1c3c50786cd153f 0x18f43068741044e) (w 0xd443a484e71532 0x12d41d988550e8e 0xd2454d874b072a 0x1d4c52d87490ea2)))))) (q (q (q (q (q (w 0x992502ca59140a 0x89c2e5808f1112 0x19fc19e4a59860e 0x296e1ca84b48cff) (w 0x1d441a486350e99 0x2a6614586cc8c6b 0x2a6e30584f10c79 0x296439f4aa1861a)) (q (w 0x29663a8870f1542 0x171c2e682410bc9 0x2a9652787589547 0x2a5c3878a591535) (w 0x28143a883490c6a 0x1d1c1c989fe8c6b 0x13b448684bf14a6 0xd4429f44ed8e92))) (q (q (w 0x1d3454a874713ff 0x1d642aa834909da 0x2814551851b0ea6 0x13b631a87490ea2) (w 0x1d1c4f0890d14a5 0xecc26788550e9a 0x1d2c1ca84b5097a 0x1d441a4863509da)) (q (w 0x42c18e44ed940a 0x41c38746358516 0x296602183c4940b 0x141a54bc47b14e9) (w 0x21fc5394aa794f6 0x1d0c305863d10ff 0x29ce25089e30c82 0x29ca554c08704a9)))) (q (q (q (w 0x13b42ed85cb152e 0x12ec1648a5e94e7 0xd444064aab8b12 0xe2c1cb8747155b) (w 0x176c2e5887f1556 0x1d0c54b874909ce 0x1d2c31f86410e9a 0x13b43a9830514e6)) (q (w 0x29ce23385ec90ff 0x23ba54bc5950b55 0x295c3874aaf825e 0x27fe2aa89fe94af) (w 0x29d221ec0770879 0x27a44f08ab188f2 0x172c52b8a2893d3 0x2ad61cc85849567))) (q (q (w 0x20ca541c60b1505 0x173c541874d121a 0x1d4c43f87591566 0x2ade55884ec9567) (w 0x29d422d883114e1 0x2adc27683450ea2 0x28fc3874a719566 0x25841458a4a947f)) (q (w 0x10cc53a4a4b8e86 0x1d1c1a88a629567 0x1d4c2668a639092 0x28943128832956f) (w 0x295c555462594a6 0xc143128747072e 0x1d3448685cb0ea6 0x29c43a58749156e))))) (q (q (q (q (w 0x189643f84ed0eb2 0xf641f3857d0a31 0x23b4477831c8afb 0x1b3407981270516) (w 0xf9c2be85190d5a 0x190c3a183c307b2 0x1d322bec75306a2 0x1d1c1a8857d101a)) (q (w 0x10dc25a88490716 0x21fc3ac84ed0c4a 0x1d24538874b0ea6 0x10cc2188a628afb) (w 0x13b43a987490afa 0x29c43a5887f0eb2 0x20c451186cc8afb 0x1d1c53a83e308b6))) (q (q (w 0x2ac43a683450ea2 0x291a312c4ed0afa 0x1d2c312887f872e 0x29d22bec57d14e2) (w 0x13343a646258862 0x1d244f184e71092 0x28964f48ab11447 0x1d34272887f0e95)) (q (w 0x15f44f48a23144a 0x133442444ed89da 0x27a617682cc8afb 0x12dc1648a870345) (w 0x176c42583650732 0x17342e38345086e 0x18fc5514a238ea2 0x14942c287511446)))) (q (q (q (w 0x288e18284ed11aa 0x1d64522890d10d5 0x176c21985cf14ea 0x114a435c74d0b8e) (w 0x14944354a2586c2 0x2032435ca2309da 0x1d1c3a8884b0696 0x295c2fa8a4494af)) (q (w 0x21ac1a483930b8e 0xe2c3a88a230e9a 0xc1427685250b0a 0x21ae09888ee89db) (w 0x23ba511c2770641 0x278c31e4a578c86 0x298e52b874b0c16 0x178a2f0c53b0bc1))) (q (q (w 0x14ec44445e38a76 0x179629d85e49113 0x15922b3c5370acd 0x14dc2b445658a6e) (w 0x15ae29b856a8ad3 0x16722d0c5390b41 0x14e42cf459d8a72 0x29c6188880a8b3f)) (q (w 0x23ba10dc4370435 0x4e40cb4a878622 0x2236306888c832f 0x6621c7c337071d) (w 0x14bc2af41998272 0x14ce29985d88abf 0x102a0acc13702b1 0x4e40ca440b8672))))))) (q (q (q (q (q (q (w 0x56e09b815a832b 0x14821a9c33506a5 0x4f428f4521827a 0x148e09e85228a3f) (w 0x285a2ecc0891471 0xbf44434a1789ca 0x21ee183887a910f 0x112251cc30d04a9)) (q (w 0x182c2534aab89ce 0x2ae62748508956f 0x283a516c4e51459 0x13942544a0f89d6) (w 0x28762318a1c89cb 0x1246dc8e311b5 0x1924002464d8c9a 0x192632a813e800b))) (q (q (w 0x4fa32ac657027d 0x197409f46578cb2 0x196633c833c827f 0x1a5219ec67d0679) (w 0x1a8c330465d8d46 0x199635186648cc3 0x1952002c6a50009 0x1a9432c46558d4a)) (q (w 0x195e35086568cb3 0xcf233cc6a10cf5 0x1a4c33f433d8d3a 0x19a633a86688cf7) (w 0x1932335c6750cd5 0xcec290464d8cea 0x147e19d851e8a43 0x1482291c33b0a45)))) (q (q (q (w 0x14b428f45218a5a 0x148e29685228a3f 0x86a295c5350a55 0x13a4504421b8a76) (w 0x19d627a8a208a5b 0xd24207841114c5 0x1c3a33ec75109da 0xfec40a467f89e2)) (q (w 0x19fc541469387b2 0x1a761a583ce8d2b 0x2a9234ac6950e95 0xe542c2851b0c7e) (w 0xe543a4858513ee 0x13b418286950826 0x212a33ec67d068a 0x10441cc83650c7e))) (q (q (w 0x5bc11446958692 0x1a8e1b384148d43 0xd141ca863f1096 0x161427687510d2a) (w 0x19f633e83050a4a 0x19f43aa8555116d 0x17ba34ac63f0eb2 0x1a962d6862f062a)) (q (w 0x1d642e785550b22 0x190c31f85c70e86 0x1d2c30987530a4e 0x1d4a4fbc67d0eaa) (w 0x202a34ac3d90d2a 0x29f42d6846714de 0x16442aa86950a32 0x1d24321863f0eb2))))) (q (q (q (q (w 0x27dc215840f0852 0xd2433e87550ea6 0x1a943a146958ea2 0x18242c885550c86) (w 0x171c2e785db0eb2 0x1d441a486950822 0x19f43aa87530a4e 0x27de309863c8d2b)) (q (w 0x277a253c38d094d 0x6e40d24a0986de 0x12a2510c2d1059a 0xb5c44f4a63904a) (w 0x29f61c684ac913f 0x2584525814f04d1 0xdac2f9854304da 0x193c20a868106de))) (q (q (w 0x16ac2d681f903f6 0x1d3c35285d70baa 0x15543a1872d0e8a 0x18fc3ac8aa30b22) (w 0x1d443a586130c86 0x19f43aa87530a4e 0x1cb634a83a1068a 0x1c3c525c087088d)) (q (w 0x2a961c888549507 0x2a1c55289e10c79 0x1d6430484130d26 0x190c31f87431546) (w 0x1d4434a83450e5a 0x19f43aa87530a4e 0x1a5621589ec8d27 0x1cb62e4842d0b99)))) (q (q (q (w 0x282a4f6c0871471 0xe741e74a87871a 0x103c501874a9577 0x27863a389e109de) (w 0x278e208840f13c5 0x12f426b88ed0c65 0x282a55ec5910c12 0x2b063aa8abf8a36)) (q (w 0x193a561c6090c79 0x23bc5614ac585c2 0xc7a563c6430eaa 0x2b1a564c80b11da) (w 0x2af44f04ac78cfa 0x11e451249e18eaa 0x2b1c4f189e111ba 0x1a4c33e86430e86))) (q (q (w 0x20da33ec7510692 0x2962349c6cd1016 0x5bc13449e187ce 0x29660c3856a93c7) (w 0x172a55ec51b150d 0x85449f4acb880e 0x2044fd863c927f 0x19fe33f874a959b)) (q (w 0x238a567c36708b1 0x237420984b50722 0x19f4563867f099e 0x2b1e28e85b88cfb) (w 0x16e2568c27f0bdd 0xe3455b4ad38a36 0x2b562c785aa956f 0x1c3c2338081088d)))))) (q (q (q (q (q (w 0x1a4c3a14ad78d9a 0x1682349c1290246 0x2b6e2c68ad9837a 0x28c43a94add8b0a) (w 0x28c62048a3095bf 0x20ca570c3970971 0x101c2224ae38ba2 0x2b9e04480ac95cb)) (q (w 0xf5a574c26d0641 0x295c4754aeb802e 0x29d252bc67d0eae 0x12cc42a4aed881a) (w 0x2b5e0978ad695df 0x2372578c5910c5d 0x237233fc67f15da 0x19fe52b867f08f2))) (q (q (w 0x277a52bc38d0785 0x12d2576c5970b2a 0x2b72579c4070716 0x3cc3494add872e) (w 0x1e40774693824e 0x2bde009845895eb 0x212a57cc7510299 0x156c2d54afb86ce)) (q (w 0x2bfe28d85ba95fb 0x2a8a580c29504c9 0x14942c24b038a4a 0xd2420884ec960b) (w 0xd7c4154b078ea2 0xf0c016838e9613 0xec4034402d878e 0x2c360478ace9617)))) (q (q (q (w 0x104c53a4b0f8826 0x1a6e327869a9623 0x114a589c395160d 0xd042764b1586b6) (w 0x114a58bc7511606 0x13b41ad882b0706 0x2c6e2e889309633 0x2c7631e86070ead)) (q (w 0xc140de833f0b41 0x2c7e2928b050b1a 0x15440b78a830e7d 0x2c7c1ca8b0706be) (w 0x24343a48b17080e 0x1542541cb1d0a4a 0xd7c52c4b2186be 0x2c8e2a8854904d2))) (q (q (w 0x153a592c3e30a11 0x9b418e4b279336 0x2a0c30487549653 0x18343a04a838c7a) (w 0x13b41a085e49657 0x172c29385830922 0x1c3c520822713fa 0x2cac3a98351096a)) (q (w 0x1d244868b1d1506 0x222453c44918c7a 0x86c06082cc9483 0xcfc1a085cb09c6) (w 0x1d543a084ed044e 0x13e410dc6090c1a 0x1cfc1a88a269657 0x243454187531656))))) (q (q (q (q (w 0x18f42488b1d0e92 0x289e0608a368923 0x1d4c1a88ae50921 0x124648687491506) (w 0x124451bc60b0e95 0xeb455a44918c7a 0x115a541c525160a 0x8f41154b2b86ce)) (q (w 0x2cbe16882cf165b 0x289a598c35d0691 0x104c25b8b1108b6 0x18f458e860d0e82) (w 0xe2c40647418922 0x2cce13f8a0c944f 0xd2c22984870d9a 0x1d4c551851b149e))) (q (q (w 0x1d542768b190682 0x1d4410d86090e7e 0x2c7420984f90eb2 0x86e248863d0e82) (w 0x28da248c2250b91 0x26c210dc63d0436 0x221a3a0c345082e 0x17ba51bc1fb0512)) (q (w 0x2b243a14a4f8b4a 0x1bbc47686349593 0x1d0c0878ac88c6b 0x29ba476c6ad0dde) (w 0x29be3a188ed0c6a 0x1d4a564c5910ea9 0x20ac5644b199056 0x205440587530b5e)))) (q (q (q (w 0xf641fe837f06ee 0x7ec18d48158cfa 0x175c2ea8aed0512 0x1682564c6330c62) (w 0x1a4c5374b35833e 0x29be22d85f28d27 0x146254cc4931532 0x146259bc38306fe)) (q (w 0x1d4c2aa8a99102a 0x19f43ac8b371612 0x1d5c30487550e86 0x86c3a6863d0c0e) (w 0x258404480b0902b 0x3e4387496184da 0x1b340148961123a 0x143433e863511da))) (q (q (w 0x18d63a184d10dde 0x23b62c68b350b09 0x1d2c3ac86351029 0x18f430387570c16) (w 0xb3a40ac21b0e9a 0x20524b0c2eb033e 0x205610d874d0c86 0x1d6254cc3dd152d)) (q (w 0x205410d874d0d26 0xd4458b87528d27 0xf9c56b88db080e 0x4c438786ad0086) (w 0x1d5c3aa88150d26 0x1d2431e86070c12 0x86c3a687590782 0xd2c1ad8a608d27))))))))) (q (q (q (q (q (q (q (q (w 0x1d4420988071546 0x19f423f83410eb2 0x236e514874a902b 0x1d343498b1d102a) (w 0x101c2de421b8436 0x20561cd84b88d27 0x141a530c22704c5 0x13143404ad7898e)) (q (w 0x135426983489613 0x16341dc8ad8962f 0xf8c2834b358b0a 0xb4343865a966f) (w 0x2cee1ae84569673 0x9ac134823b0459 0x2cfe22d8508967b 0x2d06242847b0691))) (q (q (w 0x16142c6859b0345 0x2d162b085469687 0x140a5a3c08f1655 0xd225a4c4c308ba) (w 0x203a5a5c497091e 0x12d2407c4310766 0x8ac1654b4d882e 0x2d462a985aa969f)) (q (w 0x6525a9c0811555 0x19fa0cac6490cca 0x1494522467f8682 0x17ee2fd85c896ab) (w 0x104c276837b08a5 0x15845898b1e96af 0x2d661f188b69627 0x2d6e1dc83af0969)))) (q (q (q (w 0x14825aec45b1071 0x2244f14b5f8cee 0x2d8e1d9834896c3 0x1d525b2c2270599) (w 0x12142768b679586 0x28a43a5821b0826 0x2c1456f4b69963a 0xc145838407072a)) (q (w 0xe0c5b3874b09da 0x1d2458e8a2908b6 0x2d4c387430596d2 0x116c27684970d9a) (w 0xd4422d874d15ca 0x86c1828b550ea6 0xc165b48749163a 0x125e2ee82250b95))) (q (q (w 0x2c62182c30516cd 0x2ce2276c34b06a2 0x19dc2914a999532 0x117c22e8a988cef) (w 0x2c4c3a9835114a6 0x154c3a2874f07c6 0x1d543a58b570e92 0x2b7e30f85aa9533)) (q (w 0x18242a983e31532 0x2b9601980669533 0x1d0c1f18a050a0d 0x281610d874d0c82) (w 0xe2c2ab8b1f0ea5 0x1d143a7880d1672 0x130c30f83e30eaa 0x2c443a484ed098a))))) (q (q (q (q (w 0x18243aa874b140a 0xc14514863d1532 0xc1658e821b0e9a 0x1922276c22714f1) (w 0xc1230fc5230cba 0x2d3210dc21b0c7e 0xc1656e8b35068a 0x281642484291699)) (q (w 0x212254cc3610a8d 0xe445a64b138852 0x2d4e0de81a29633 0x1542417c363105d) (w 0xf4a5abc457002a 0x4442834b69809e 0xe5c1824b6b87da 0xfb45b486ac860b))) (q (q (w 0x5c00680ae96d3 0x2c4e2188b1296db 0x12e25b7c39710a9 0x2bbe1cb884915de) (w 0x12d2464c5d11191 0xe0c4254b718796 0x2dd6203845896e7 0x193a32cc6590d05)) (q (w 0xf52341c1f903f6 0x2de61b28b77809e 0x14ce33d869f0a65 0x23434fc36308ad) (w 0xeb44dd4b7b8912 0x2c7e1cb8b1e96fb 0x2da25bfc41310fd 0x1d1c1cb850307b2)))) (q (q (q (w 0x28a45b3874b0436 0x2c7c3a54a298e9a 0x2da6304860b0eaa 0x18f25c0ca7f0e95) (w 0x2da610d874716d2 0x8e611c84230a65 0x18b2299c5db0b8d 0x236a11cc6330472)) (q (w 0x86c3a3874916fe 0xe5c5c048db963a 0x148c29f834b079e 0x8e433d85a30d2e) (w 0x1d143a783d907d2 0x2e0622e845f0ada 0xfdc5c1c35907a9 0x2c1a5c3c04f170b))) (q (q (w 0x13c5c383d307e6 0x29fc3a58b07872e 0x2e042838a7b0d5a 0x1d1c3a987590b6a) (w 0xfb45534a7b8436 0x182c3a58b070d5a 0x2da43ac88db14f6 0x1d1c3a68b1d1452)) (q (w 0x236a53dcb670436 0x1d345148a7b08c2 0xe4c40f48db96ce 0x28a622683ce903f) (w 0x126253dc393079d 0x1262553c33f068a 0xd5455d4b698706 0x8f41144abb867e)))))) (q (q (q (q (q (w 0x27361d689cc9703 0x1d325c4c34b1275 0x12f457783d90a12 0x2e2e10d874711b6) (w 0x273c007893b1071 0x104c22d870f06c6 0x2c7410d87471622 0x1d3446d84bf0e96)) (q (w 0x2a360b78a8c9277 0x2e360b783650a9d 0x12fc3a58b8b16cd 0x297a5b3c8db0e9a) (w 0xfdc4054a5f8182 0x2d442d786410712 0xd241ac80250b22 0xe5c1c884110eaa))) (q (q (w 0x1d1c3a884b9096e 0x118c3668a5f0436 0x2d9c22d84fb121a 0x1bbc58e893b0e92) (w 0x1d3425f84c70e96 0x106249dc8db097a 0x2dcc2a34a5f8852 0x2d9e00a845696a3)) (q (w 0xd225a2c3571689 0x21c4fd4b73876a 0x2e3e26f86ac9717 0x13c50c8b850691) (w 0x2a0250cc7510822 0x2b045034a81809e 0x12d43ac838b0796 0x1ab43a18a190c82)))) (q (q (q (w 0x2c7c3878105020e 0x24ec540891b09fa 0x12fc3a584bd163a 0x86c3a3874d11b6) (w 0x9b44498758940f 0x1dc05580a9091e 0xd6400680170692 0x1d441e983d50722)) (q (w 0x29b436684fd01e6 0x1d2c26386ef1502 0x1d3449d88db097e 0x281c3a9821b0e8e) (w 0x6ac33581fe891f 0x155c2bc85590d02 0x1c3c08385ab0b5e 0x164420884b50716))) (q (q (w 0xfdc3aa83490c12 0x1d443568b0707e6 0x130c27f87450e9e 0x1d1c58e893b098a) (w 0x1d3425f874b0436 0x299c24788db097a 0x281c3a9874d1276 0x16c418c85f283ff)) (q (w 0x13f61aa8806891f 0x1d2c57785110c69 0x18f4304860b0eaa 0x1d5c321863f0eb2) (w 0x7fc33f88b111d6 0x7fe3a8821b0e8e 0x1bba10dc3ed15ad 0x4945c745579466))))) (q (q (q (q (w 0x15022abc55701e6 0x6342bb46358a36 0xe0c0c1856a8cd7 0x175c2ea8aec8cff) (w 0x236e1d8803a8e9f 0x24ee2ae828d0be5 0x16c2503c3ed0a0d 0x45c2834a198aa6)) (q (w 0x14944254a6787da 0x7940b6852694db 0xe5c3b74a818342 0x2b0630586090eca) (w 0x742577c6130edd 0x120c22b4b07831a 0x2c7e1458772963b 0x11525c2c235027d))) (q (q (w 0xb4259fc4e9167e 0x540f24b8f8342 0x2e4e292858c9723 0x21425cac6410eb9) (w 0x273c1b184570852 0x2e6623984de972f 0x2e6e2ad855d15d9 0x14225cec1fd063d)) (q (w 0x1d6a5cfc46309ce 0x18244a74ba18c1a 0x2e8e0fa831e929f 0x2ee05d80bd0c99) (w 0xd225d2c2370c61 0x4fa5d3c4d909ae 0x20825d4c1eb03de 0x3e418f4bab8726)))) (q (q (q (w 0xb3c11e82d0975b 0x2ec606082ce975f 0x171a5d9c10509bd 0x7925dac4330852) (w 0x6841674bb7809a 0x2eee2928bb49773 0x79a5dec4290829 0x10c44d74bbf8032)) (q (w 0x7940d381e6935f 0x2f061d5839c834f 0xe625e1c2250595 0x16345e2c587075e) (w 0x2f263b5814c978f 0x7925e5c00d00d1 0xbcc5e44bcd80a2 0x18dc2814bcf85ea))) (q (q (w 0x2c142928ada97a3 0x29141c1834895b7 0x17225ddc5251776 0x115a5e9c2250bba) (w 0x5840f04bd58026 0xbac1748bc897af 0x78c00881e097b3 0x3a40e2803a97b7)) (q (w 0xf9c3574bdd81ce 0x12ae1c684aa97bf 0x2f8615282ab1791 0x181c3bf82270fd5) (w 0x180422b4be38c1a 0xd8c3364be584d2 0x18ec18e4be792da 0x230c24486dc97d3))))))) (q (q (q (q (q (q (w 0x250c4974beb84ee 0x20c44bb8b410e56 0x19b443b896d0722 0x24ba5f6c4eb1206) (w 0x2fb439485c70b9e 0x12cc4b7853d0a4e 0x20c44bb8b410e56 0x19b443b896d0722)) (q (w 0x2c9a5f6c4eb1206 0x2fb439283611372 0x20c4395897704fe 0x240c1c884b31682) (w 0x13ac43b896d0cda 0x154c4b44b2788b6 0x14c2a786ab1316 0xd841eb8011009e))) (q (q (w 0x2fb6275896d0cda 0x27cc2c2888f16e5 0x218c14d83cc911f 0x9a45f2826d1052) (w 0x55c375897b0222 0x7dc43d81d30182 0x13c02986ab1316 0x21541eb803f0022)) (q (w 0x263422b88fb0c76 0x2fb42098529111e 0x13ac1b189cf081a 0x240c336896d10ee) (w 0x2fb608886ea90f7 0x2154407887b0971 0x19b4481836308ae 0x21ee38f887712da)))) (q (q (q (w 0x26f622c89bd16e1 0xd2420686250969 0x2dc6481866d10ee 0x12dc593808f12f5) (w 0x2dc41e58453101e 0x103438f896d137a 0x21dc33689030692 0xf2e4b683f307ee)) (q (w 0x2dda4dec1930aed 0x19b41e58b7186c6 0x53c0e943cb92da 0x2fbe047866c96ef) (w 0x114c22c8b2712f6 0x213422c4b278cda 0x19b2426c96d0cda 0x12da5f8c96d148e))) (q (q (w 0x21344078bf1164e 0x19b4229871f10ee 0x25b433683631206 0x18dc4a185b8909b) (w 0x2fd60fe89a897e7 0x2fde1f68641079a 0x1c7a43dc00f10f5 0x2fcc1e586ab17ee)) (q (w 0x104c39488ff131a 0x2134203866d10ee 0x2f9c48989f28797 0x14a42c2858d037a) (w 0x21dc4b6866d0826 0x203c229484d92de 0x291a489c84913e6 0x19b41e5896f109a))))) (q (q (q (q (w 0x15ea1e5c53d12da 0x3c4284bf3831a 0x2fe64bf858897ef 0x1c941b0887b07ad) (w 0x17b243dc96d0796 0x116c5a0872b1286 0x151c2a8855316ce 0xd8448187290a56)) (q (w 0x25bc33683cb0e4a 0x2fee4b688770722 0x9fc1c1895b0a9d 0x25dc218897b0692) (w 0x12dc03e8bef0e56 0x28545938b411062 0xe445fd8413100e 0x1c7c43b89030c76))) (q (q (w 0x25b41e5872506c2 0xf2e336887b0cda 0x14aa43dc95b0aa1 0x1fb413f887b12b2) (w 0x11f4219847b12ee 0x25ec03e89130c76 0x13ac1b08a2517de 0x285448188770796)) (q (w 0x28945fb896d0cda 0x19b450a890306c2 0x2b8c47d447b92da 0x2d043f6845b08f6) (w 0x21dc4b68bf10722 0x114c1e584eb1206 0xf2c27587eb0cda 0x25645da8bf692b3)))) (q (q (q (w 0x244c22984590a4e 0x21dc4b6866d1206 0x19b44b6836308f6 0x244e4d4898c88f7) (w 0x104c29e8529111e 0x12cc1e783d9089e 0x2144029804f1012 0x11344818877081a)) (q (w 0x13ac4b6847b0cda 0x28642a7488f8796 0x13c404888f0fce 0xf3c1ec80530022) (w 0x25b448184b310a2 0x21dc20683cb09d6 0x223e23d866d089a 0x256643b896f0971))) (q (q (w 0x240c42880110aa1 0x113443b840d12da 0x21424bbc47b0cda 0x10344b6890300a6) (w 0x11ec336844d10ee 0x223c4ac8912964f 0xf2c2758b271012 0x2d0457187ec9227)) (q (w 0x244c1ec83cf0722 0x1fac4b68903009e 0x25dc47d844d08b6 0x104c1e584eb0a56) (w 0x2564336887708f6 0x25b44818851111e 0x19b42268877081a 0x9fc4a2488f88f6)))))) (q (q (q (q (q (w 0x19b442384569227 0x25b41b1896d111e 0x18dc2df48478cda 0x23ec47f87eb080e) (w 0xd241aa8b671402 0x25b4481840d0722 0x104c1e584eb111e 0x25bc336887708f6)) (q (w 0x2fcc1684945908e 0x251410a821d0efe 0x18dc50088fb11fe 0x12cc1c584130fd6) (w 0x25ec5b3896f131a 0xd241aa845717de 0x240c23d840d0722 0x223c33683cb09d6))) (q (q (w 0x20bc4b68877108e 0x211e336896d111e 0x12bc4b68be7079d 0x223e43b847b108e) (w 0xfdc40483d91351 0x211c1d9834912da 0x21dc4478903081a 0x11ec426898d0cda)) (q (w 0x2802426c3cb09d6 0x202431d884d16ee 0xfdc35d898b0082 0x103442383b30692) (w 0x240c43b866d08f6 0xf2c275896d111e 0x13ae02983d68797 0xecc1a483550796)))) (q (q (q (w 0x103442384af111e 0x19b44b6887708f6 0x8f417d43cb9206 0x115a336c1bf08f7) (w 0x10ac5b1484794be 0xddc426c4bb0972 0x171c120822890ef 0x2f041ea488f8b9a)) (q (w 0x23fe20985cc91f7 0x104c2e382410b99 0x240c11485cc9207 0x5ac13449458826) (w 0x25b608c8a2292b3 0x1d9a4b7c1190db5 0x10a422b497797d6 0xc7a4bdc363139e))) (q (q (w 0xba4115498b8c76 0x16124c6c2cf05a2 0x153a52fc58d16a6 0xd842a84b278706) (w 0x2d8e45e832096a7 0x15125bbc2b50665 0x21dc1e945458696 0xd6c1a4487787ae)) (q (w 0x2f9e40d89d89783 0x19225f5c5530b59 0x19641a946658cca 0x7d45114659866a) (w 0x14dc54c87f097df 0x11344284bf18a6a 0x55c2a14bf38852 0xe0c1bd84568a87))))) (q (q (q (q (w 0x2fee0f4889e97ef 0x16825fec5690c09 0x4459e4bff838e 0x4400985509803) (w 0x30160fa81d09807 0x1512583cb070b11 0x5c2a84c0782ae 0x302e4d487ce9813)) (q (w 0x110a606c38b0af1 0x10ac20b4c0f843a 0x304e0ab87e69823 0x2b1a593c357164d) (w 0x18fc1e54ac78c6e 0x305e164826a982b 0x163241bc63b106d 0x1aaa1d7c587075e))) (q (q (w 0x1ad260cc0450092 0x306e60c87190082 0x1d7260ec3e70b61 0x1c4241ac83511a2) (w 0x1d9a468c30f0616 0x7d447b4c139826 0x308601a8070983f 0x1e5438a81050d65)) (q (w 0x26b61ca89ac9847 0xe624b5c96b03fd 0xb241d7858d0966 0x161c5ff82ce984b) (w 0xdfc3024bff875e 0x12438a4c2786fa 0x30945ff4c298f1e 0x1e7a612c5c90b8e)))) (q (q (q (w 0x532615c6c30412 0x8144634c2d8fee 0x8141008c2c918f 0x30c63c1814c985f) (w 0x141a452c8a50e21 0xc243ad4c338c76 0x234451f4c35861a 0x28fe61a88a491a3)) (q (w 0x53461bc19b17b5 0x30dc5f04c398e46 0x234451f8c39061a 0xa6c15282ab065a) (w 0x21bc181865e9877 0xa5461c88ee8cbf 0x197c45d8713053e 0x43c191486f9876))) (q (q (w 0x10242de432385c6 0xc8c37580c10e3a 0x1c6a191c6390ba2 0x4c3228323163a) (w 0x85411381e70e52 0xb2c0b480890d56 0x1cac13681b70406 0x21bc0f487150546)) (q (w 0x23bc32f88bb0e26 0x1c8c0a643239876 0x6fc19182ce8b7b 0xa5443785bd036e) (w 0x22ec389865f053e 0xf9c4d443239876 0x30f6260894e90df 0x250c2f74c3f85c6)))))))) (q (q (q (q (q (q (q (w 0x310639582270e52 0x1e64621c19b0299 0x79c57f8c02988b 0x532623c9b50f36) (w 0x17446234c498f32 0x854113825b0f3e 0x1e8413686390596 0x22ec3ba8c450546)) (q (w 0x197c14a829f11de 0x311e19183031876 0x312e2e4872d1111 0x311c626c1bf17b5) (w 0xc0c3ba8c451892 0x197c14a829f0646 0xc8e61d88bb11de 0x141a61dc4bf129d))) (q (q (w 0x96c1594c4587ca 0x1542623c17b0476 0xd443c84c4f8a4a 0x14942a44c518f36) (w 0x315612182ca98a7 0x315e0bf817b03c1 0x2aa62cc42b0829 0x6740d34c5b804a)) (q (w 0x263c1674c5d83ce 0x8ec62a4c5f8336 0x5fc0bd81de98ab 0x318e0b481e698c3) (w 0x31963f084730db5 0x21b2633c23b04d5 0x1a642904c6988e6 0x275c1cd4c6b8c9e)))) (q (q (q (w 0x5a41354c6d8976 0x4c4238af698df 0x1d2c1858764908f 0x28ae2638a2a98e3) (w 0x31ce25f84c70df9 0x17c263ac5d10d85 0xc2c3a44c7788b6 0xedc01e4c798ec6)) (q (w 0x2a263dc06700de 0xb2a4a3c0b1128e 0x2c0eb80a9047e 0x794007894698fb) (w 0x2f644a3c02302be 0x2f66468833305d2 0x2f641048a070d5d 0x190c3b380fb098e))) (q (q (w 0x1bc436787110646 0x281e32f88d10c76 0x190c38f84c716d5 0x16f25ecc2090d56) (w 0xccc17582e9128e 0x1bac364832317b2 0x18ec32f8a07061a 0x5ec0f2494791a2)) (q (w 0x1b3c18686c8940f 0x16f41868bc897b3 0x1c054823f18ff 0x80410282cb001e) (w 0x197c176833303b2 0x2f64191894711a2 0x31f600a8c7c9903 0x79c43289a90e4d))))) (q (q (q (q (w 0x1aac2de83ed18fa 0x7a40e682b90e3e 0x4141f68a9098fb 0xc3435787670eca) (w 0x320431d80c118fa 0x81410082090c86 0xc8c4a382ed0666 0x2a4632f88d117b2)) (q (w 0x39407483bb0075 0x31fc03a82091522 0xbb41998201040a 0x2f6432f88d10646) (w 0x6845e34947928e 0x2f1e0d0858c9523 0x1e4a565c5cf1595 0x13825ecc76505fe))) (q (q (w 0x234a63ec33f0682 0x31cc4874c818b1e 0x1c7c1868766921f 0x320e43686aa98e7) (w 0x11cc642c9430be1 0x15da643c72b0e52 0x16443934c898a36 0x1cac6348c729917)) (q (w 0x2e62634c6410c86 0x1dcc63986af0202 0xccc32086430412 0x197c4a388d10c76) (w 0xba41968b99861a 0x18e46444c8d8cbe 0x245c3b84c89831a 0x1dbc2c88c890b92)))) (q (q (q (w 0x2f6c63981a108e6 0x91c3b98c8d0c86 0x2e6413682a70476 0x197c4a388d105d2) (w 0x28343b642a7861a 0x61c0f280130a9e 0xad43b98c7302f6 0x197c04986410c86)) (q (w 0x28aa15ac26d061a 0xad44684b998c76 0x28aa15ac2a7128e 0x1dcc63986f10202) (w 0xccc320864305da 0x197c4a3863b056a 0x81463f42b5861a 0x234415382b50402))) (q (q (w 0x31a435542a78cbe 0x251c468863b0412 0x79215ac2a70cbe 0x31a66018a2b82da) (w 0x1c9c5068c890e4a 0x15542a04c898342 0x1c9c2c88c88991b 0xba41998c550342)) (q (w 0x2eda644c6410e56 0x66c2de8c8f82be 0x324402681e29923 0x11cc6448c831923) (w 0x190c3958c7304fe 0x251c468863b0c82 0xad415387110cbe 0x57c02681de856b)))))) (q (q (q (q (q (w 0xff41a44947840e 0x3c5c84c8387f6 0x5040a38c389723 0x31341654c898386) (w 0xe9c5044c93844e 0x16ac0d88175046a 0x28262d6862f0c5a 0x1006200833f0805)) (q (w 0x1422201c1f5115d 0xe9c4ef4c958c6e 0x326647e85ba992f 0x15aa64dc0c1096d) (w 0x180e30181870706 0x20aa64ec4bf0e39 0x152264fc38306f2 0x61c1344ca18ac6))) (q (q (w 0xd143518aa29947 0xd943918ca58732 0xc1c31e4ca78a4a 0x23a465185bd033a) (w 0x10442e385df0452 0x22d465383950692 0xd7c00c8017148a 0xd94292872306ce)) (q (w 0xe544f783489947 0x32942928723194f 0x1c8c65182c906be 0x1052651c3650a4a) (w 0xd9c1af8349072a 0x1c8c65185cd0e5a 0x5042b54ca38a4a 0xd7c2c385a1148a)))) (q (q (q (w 0x328e2928ca3075e 0x1682652cc4b04c9 0x2a143554ca9868a 0xed42b5818300d6) (w 0x346548349077a 0x1c8c52285531806 0x6f42c783650e32 0x1494651858d160a)) (q (w 0x158c5214a8586be 0x149458281bd0b7a 0x203438f4a43950a 0xe2c38c834b0c7e) (w 0x1c8c1a483af1486 0x2a142ee85db06ca 0x28ea521c35f0a4a 0x2f4c1118713114a))) (q (q (w 0x9a2651c5250b92 0x17241148ca98bfe 0x3092655c525148a 0x328c2de8cab033e) (w 0x6400b8a450ac6 0x14945218367116a 0x2b6a521ca8506ca 0x68a542c56b067e)) (q (w 0x328e5e98c2582da 0x30962e482251849 0x16042de8ca31509 0x14942a8817d037a) (w 0x1c42542ca431056 0x2b46395816f15a2 0x2d4456880af0d91 0x173c41585530016))))) (q (q (q (q (w 0x91c3918015049a 0x15440a38ca3184a 0x1052568c5251486 0xd241ca8b67085a) (w 0x1cb42f285610bf2 0x2c1439186a10b92 0x2b442de819f150a 0x20ac292855102fa)) (q (w 0x1a842a845f99486 0x1a842fc85cc8d43 0x5f456885bd033e 0x290c41585250aa2) (w 0x5ac64482288bf3 0x7dc2d64a85828e 0x300c0358ad18d56 0x17942e48a850e1e))) (q (q (w 0x15ac1a0837f070e 0x20ac2a8817d0aa6 0x70c0a3858f1486 0x161c1d785a10392) (w 0x1c7a035c5250bf2 0x1c74468863f14fe 0xd242ed85c70822 0xebc521882b0ac2)) (q (w 0x309639185250bf2 0x2a1461282270d41 0x1ac2b083490e5a 0x20ac39185a1028e) (w 0xebc2c38a430aa2 0xf4a035c5250bf2 0x22d431e45f9872e 0xfe402883d28d43)))) (q (q (q (w 0x2a1630687129487 0x15aa486c90d0e99 0xae451f4c2586fe 0x118423386dc9947) (w 0x1ba423187ec9957 0x11cc36c4cad9956 0x11cc3644caf8f8e 0x32b465787d29963)) (q (w 0x1b5c23187b29967 0x1fa423186e4996b 0x1cac239871e996f 0x1c5436486410c86) (w 0x32ee18482fd1973 0x484355821b0dd5 0x1c9210dc0f30256 0xd2c0a7816b1122))) (q (q (w 0x1c6c046845704d2 0x190438f872b08c2 0x229438a83070c86 0xbf41848cbb0646) (w 0x16f2452c2b908b6 0x2c265dc2f505e6 0x32fe0118cbd8116 0x792660c06b0e51)) (q (w 0x16ba661c18302fa 0xd445554cc583fa 0x149c0b0814c998f 0xc40e84cc98a6a) (w 0x196c25f8687071e 0x165419b8b490a06 0xd342d885af0a5e 0xf8c27483c5078e))))))) (q (q (q (q (q (q (w 0x1aac08d871e9693 0x9f42f9487d90fa 0x18cc1f585a30e9e 0x2d22665c5030c62) (w 0x1d82666c3e31352 0x8345e44ccf87c6 0x2dc15f4cd18416 0x1d40594cd385ba)) (q (w 0x335e024876099ab 0x33665a582a919a9 0x2ef24d7c47f135d 0xa9c61a444f889e) (w 0x2f8614d8be0854f 0x32ba611c87d1845 0x13d45254c359956 0x32ae0478c6e9497))) (q (q (w 0x25da518c4ef1461 0x18544de49778622 0x2a8e4828aa2937b 0x2c6a273c4e71439) (w 0xbfc5f7460f8c1e 0x2c6e1808c04943b 0x2bda5f7c1131465 0x52c66c4c05801e)) (q (w 0x278627b89e0995f 0x2e6a576c53115d9 0x14c43a74b9b8a5e 0x288e17f8a228e9f) (w 0x262217ec2fd1475 0x13cc222498989ea 0x28be2798a2e99b3 0x2b3266dc30110c5)))) (q (q (q (w 0x13a459b4acd89ea 0x33762748b24966f 0x27da274c4e90c79 0x17942e449f789de) (w 0x5a459e4cdf8e5a 0x338e1cb8a4299c3 0x21da672c4bd096d 0x8245ef4ce7872e)) (q (w 0x1aa41f286f897bf 0xa64149814c99d3 0x33b60b481e499d7 0x3362677c5391569) (w 0x190445d4cd986a2 0x1524590856a99e3 0x23944cd872a99e7 0xc24134826d0026))) (q (q (w 0x7946518cf1114a 0x9a267ac1e5001e 0x33e60f28cf7801e 0xc2439588930e49) (w 0x33e41368cf1114a 0x1aaa678cca319ea 0xf8c1f3871f0262 0x328c0b48cf08263)) (q (w 0x33d6321871e99e3 0x33c4183c2b9060d 0x33e60d1858699e3 0x1aaa2afc69b0abd) (w 0x33c418488bb0412 0x1eda34dc3ed060e 0x254267dc6bb07ce 0x33d445d4cfd80a6))))) (q (q (q (q (w 0x1c9234dc3090d36 0x33d61a5835111ca 0x33fe2aa86410e55 0x22ea680c22304c5) (w 0x27443924d038c86 0x21b404486c89a0b 0x328c35588a50c76 0x22ec10483090e3e)) (q (w 0x2296681830719e2 0x7a445289591a09 0x8042de82930d36 0xc243958ca3040a) (w 0x19041838cf11176 0xebc2d043079176 0x155440243098b0e 0x1554401469b8ffa))) (q (q (w 0x27443d048a58ff6 0x532651c79b1177 0x17443e84cf18ff2 0x34164cd88e49a07) (w 0x2422683c4c71141 0x992684c147034a 0x89c6254d0b811a 0x337c0b285269a1b)) (q (w 0x344640784b69a1f 0x11843648aaf0e3d 0x13644e54aaf88ce 0x34562c885ac9a27) (w 0x1fda68bc53519d5 0x53468cc7f90ba2 0x347629a814c9a37 0x1f0268fc2210299)))) (q (q (q (w 0x16fa690c6c307ce 0x6b40ca4d238a3a 0xc343784d258062 0x25343554d278dd6) (w 0x197c0948c73024a 0x1aba694ca3f056a 0x31cc694830d129a 0xb9469381250252)) (q (w 0x28fc15a81b10b2e 0x8c411542e58cbe 0x19cc166841305ce 0x1d9433d80c11936) (w 0x12f425f84c50ec6 0x141c231847108d6 0x3cc183863b10da 0x1da43af82d3056a))) (q (q (w 0xc4435786cf07da 0x31cc090812505ca 0xad432f8d270252 0x3cc61942e5947e) (w 0xb9418686ab07da 0x349c0948c73024a 0xb9e32f8a3f056a 0xe6c339c05303c9)) (q (w 0x1e42de834502be 0x12e446d80ed047e 0x6840cd8d2903d2 0x1c7406082cf059a) (w 0xb9c25e84bf0c56 0x4a463982e5061a 0x197c69381250242 0xb4c51f82b511a2)))))) (q (q (q (q (q (w 0x1c74186876481db 0xb9e0c68c0c85cb 0x131c1cdc64318e5 0x3036076865f10db) (w 0x30ce3b885d10ee5 0x30cc18689430e51 0x2f7e5ef87609867 0x2f7c18681310e31)) (q (w 0x197c51f82b511a2 0x2f7e06282ce8263 0x1c62694c6430cbd 0x2f6a695c761061a) (w 0x3cc59b4d2d8342 0x31cc6068a3f056a 0x124463f4d2f9a52 0x794540819b02be))) (q (q (w 0x234451f805303c6 0x2a06320865e8923 0x2a042e784911865 0x18e43168d2f1a56) (w 0x86c0994491981a 0x234431d84910412 0x32432f8a3f056a 0x4ce6948c7301da)) (q (w 0x124623986410ee5 0xfb4357812b0d9e 0x4cc18685050a0e 0x28fc15a80f30c76) (w 0x34a46398c0d0cbe 0x1c9c186876e8267 0x234c1cb8bde9503 0x163c2c88a810342)))) (q (q (q (w 0x3246978d2b0266 0x234451f82d301da 0x4ce0b6852881db 0x231c029822503ce) (w 0x197c51f82cb17b6 0x7825efc53511a2 0xcc45ed4c0d82be 0x164454081a11867)) (q (w 0x197c51f82b511a2 0x7a409885ae98ff 0x2f6c468413198fe 0x2f7c18441318262) (w 0x234415a8201064e 0x4c45ed8a3f0cbe 0x3b44a7413191a2 0x2f7e09883279502))) (q (q (w 0x31cc0608c3b05c9 0xad41768129059e 0x2a04076865f147e 0x104c2e341318262) (w 0x349c4368bde85cb 0xc9a098c65f0262 0x234451f81310342 0x1424248865e864f)) (q (w 0x48435786cf07da 0xc9c2638d27024a 0x197c15a80f30c76 0xc9e32f839b147e) (w 0x31ca1cdc0c10971 0xad431d812f0436 0xc9c186865f147e 0x31cc65c84de8923))))) (q (q (q (w 0x18ec09281290d56 0x197c15a80f30622 0x24c193830d147e 0x349c436894e97bf) (w 0x2a04076865f17be 0x234451f81310342 0x3b424886c881db 0x16f2076c327061a)) (q (w 0x824106820b1a12 0xc9e31d8b6a8263 0x9c38d808d0161 0xba439585bd08c2) (w 0x116c199864105d6 0x44c38a84918262 0x18ec283850301e6 0x21b619183070e26))) (q (q (w 0xba403780270b79 0x4c4199804f05d6 0x4c607981130e2a 0x3b431d821b0921) (w 0x86e19183070e26 0x1c54248c2e3129d 0x1c6409885050436 0x1aac43683d907c6)) (q (w 0x3b431d856d064e 0x4c619183070e26 0x258210dc08901d9 0x23bc68f8967018a) (w 0x5a42ec80190022 0xc9e18387130e46 0x3b410d826504d2 0x21b8646)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950939722170378),(22,817072465930964022916178083910),(53,133606435250206),(92,8265123215508995563547),(93,15089733922307694649371),(118,1491007),(152,46245360640391085394477085),(153,133056142106791),(159,14905419600110310195234),(172,1324087980348211239),(173,1324114368627277863),(202,2028384577127457100133599765872650),(203,10994736874783114616842),(204,10994736881380184383498),(211,1053944579131490446),(255,95663820357678),(267,2028404386284037923462673126932490),(269,8670902045538530091038),(271,2312442300355490579888528234397714),(284,20273161107155378906193423845143674946),(339,100066296061983),(346,102816552321087),(370,1099011914909573335),(371,914324740788551787),(382,6308765755),(386,8929282601847367581903),(387,516155),(388,129207784276138),(401,12416393279),(403,4766878819349367630995994997940254),(414,14794739153262386675778),(425,1468220762757857351),(455,12175328519691929477130),(461,990912328102273181),(471,129207784546474),(485,1835103),(486,12885680192),(512,123159329751184),(513,544994935452475439),(517,12470512453668838203410),(542,73752592536779443454320793),(545,36574249222369282846285874),(551,119861331779735),(573,864795044317855900),(581,1121521666642092236),(582,1026944424662892697),(583,4464580488582838886433),(584,58830046634013),(587,1121529911972421813),(590,5719040153687721467986),(595,36876185524866912287866959),(597,36876185524866912287842330),(622,123160135155868),(623,436900846807285777),(626,4501442453732627988506),(627,436896997308817433),(628,67076719501374),(629,113813011087535),(630,133603213639863),(638,8966104026902922125513),(651,1013423728900710542),(655,194620672491619),(656,194621209362531),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(662,53331616153614),(665,1121529913046376658),(673,468430990793433135),(674,109408319979558),(683,477897449377598515061444689952),(687,2434149150677748454006948261855266),(690,136355080093896),(691,136355080093864),(692,128108541313192),(693,136355079848104),(702,8670983144970466771151),(703,824256049930616982),(718,15906717900),(719,15906717868),(720,15906472108),(734,98967590600734),(748,12282306713),(752,136355885498580),(753,136355885498548),(754,136355885252788),(757,544984488548442160),(764,1058466322915647630),(765,75264598406563314047271062),(769,15638143161),(775,66528171876444),(783,282282369181081190045405478946),(786,121510465020114),(794,124801549918246),(803,247613398103517356855681761290),(804,14315123789751604543522),(805,963869287847886934),(806,1842008533760098314),(807,15089887040847405711394),(810,14499591230488700059682),(811,14647165183078376472610),(812,30226318708691662164000839),(813,14315123807345938333762),(814,3187043),(815,12886392895),(816,3186983),(818,11031603344631304355874),(820,3350827),(821,770182613738283106),(822,864795044317896860),(825,113811266068646),(826,396364600662482975),(827,282282369181081207639739269186),(828,14647165200672710262850),(829,14942313105852063088706),(830,1094498417932353582),(831,136355079987377),(832,15052993570294320398402),(833,15089887047994768236578),(835,3187019),(839,3187027),(841,950326599370039346),(842,133605831188693),(845,1117025763930816617),(846,114363102478407),(847,118761685901462),(848,117661569597502),(849,1040451374918820039),(850,4501550553318965444673),(918,133605831123122),(928,8929282601297611768013),(935,36574323072387726801436706),(1027,1094495120471548102),(1028,1008901983707070513),(1029,105564794388529),(1030,53331616153670),(1031,125359158403281),(1032,113813011112078),(1033,1026938926232289433),(1034,8634067138824441004186),(1035,2287612463763440263185),(1036,463924642386993199),(1037,1117019166458323040),(1038,9150621011629736509529),(1039,1058459725644046478),(1040,932357836364963985),(1041,427877702486458385),(1042,102816283074587),(1043,544999333566095415),(1044,9150593986187708997784),(1045,1094503917638443206),(1046,118761685827727),(1047,118761685909711),(1048,1026940026482163865),(1049,66528238952536),(1050,105565331505215),(1051,4464539943539661078553),(1052,436897547735531551),(1053,51683153920059),(1054,1035907085978312785),(1055,79171347423262),(1056,468430992672481327),(1057,544971292731129894),(1058,91816201085026),(1059,1089990971020722319),(1060,1058466873409683663),(1061,9150625517433353994438),(1062,8412701700842472407194),(1063,9150449853405299318936),(1064,8412692695292820635790),(1065,1026937277300465809),(1066,13960339658),(1067,1058448728514674830),(1068,1058448729051619470),(1069,3800308532600855978026),(1070,1094477526137757846),(1071,101167352111254),(1072,101167352111257),(1073,292768064398024736),(1074,1058439924568932382),(1075,544999333499248727),(1076,101712946692184),(1077,1013405584475693119),(1079,58829174079505),(1080,128657491705979),(1081,102266795728959),(1082,1040440377856114857),(1083,8412701699742960402574),(1084,3948031106177258872846),(1085,69823804902812966394978326),(1086,123154966519841),(1087,1058466323385434319),(1088,4464548966684452061216),(1089,127558852591791),(1090,1013423728900579470),(1091,35738087784496),(1092,136355885252793),(1093,292768063794004006),(1094,66527701721141),(1095,1094498968359354550),(1096,66527366266918),(1097,66527366414392),(1098,102266998014131),(1099,7490080713748104462364),(1100,1044962122311065775),(1101,292766964349403167),(1102,1026926830329102489),(1103,35738087718944),(1104,436899746758787103),(1105,14631485535),(1106,1117021365884239977),(1107,119859250683962),(1108,869295345343209638),(1109,8412728729038447321295),(1110,1040449725382910154),(1111,66527702081584),(1112,1026944424327389391),(1113,7969961829225159319755),(1114,14362984543),(1115,7181500496),(1116,14362075215),(1117,9150449808318610800688),(1118,9150548936445525671993),(1119,1040432131183337622),(1120,9150593984536427307062),(1121,9150593972441799458873),(1122,11548112178695171801122),(1123,1026926829993599151),(1124,66528171753532),(1125,133606032556210),(1126,16309330098),(1127,1058448728581857446),(1128,12215238719),(1129,1062978718233223343),(1130,1094504467595583658),(1131,436899747228942368),(1132,14832607381),(1133,111611974123661),(1134,117659421892654),(1135,15369683039),(1136,102266258841646),(1137,113261375381550),(1138,1044962120432017583),(1139,1040432130981970062),(1140,100617327435806),(1141,7718289470),(1142,1058470170937868475),(1143,12886327359),(1144,136354072559711),(1145,136353267253343),(1146,136353804124255),(1147,292764765326147615),(1148,121508115734677),(1149,8634058125027915120782),(1150,1089999759597133854),(1151,1094498968963571890),(1152,116560246309013),(1153,1094498968963571893),(1154,16309330130),(1155,216198623187427342),(1156,869297544702107818),(1157,8265118739953760731278),(1158,9150593984535890436142),(1159,123159933321309),(1160,129206173802669),(1161,4464391319253728616473),(1162,123159598211216),(1163,66528171720760),(1164,3210012722792375828505),(1165,127007553347726),(1166,292768064397901853),(1167,1116994424628682904),(1168,544999332425170969),(1169,36876480528639309231087642),(1170,67077390745642),(1171,66527702081616),(1172,1116998273120780461),(1173,549505682711003218),(1174,8486484158686758821927),(1175,544999333096251417),(1176,67077994799196),(1177,4501528034770401321015),(1178,103366643761203),(1179,65289669010057027776749704),(1180,59380137844753),(1181,66526359396377),(1182,102816753819802),(1183,134156726853683),(1184,128101225758776),(1185,136347294523422),(1186,8966135553749580988598),(1187,96218677321873),(1188,9150639008432972570679),(1189,806178421851078678),(1190,59380137852945),(1191,7181402172),(1192,114363102060686),(1193,549505682710872114),(1194,1008927826727501980),(1195,797172872333721632),(1196,1040432681274695830),(1197,752135226389880854),(1198,1116976274834137143),(1199,569510451012139955425099907114),(1200,1058452027854921882),(1201,544999332492271641),(1202,121504223101036),(1203,1058466322848465038),(1204,57181114589201),(1205,52592073605888006859186226),(1206,3578961118363983937561),(1207,8043465016613079097377),(1208,109413219557518),(1209,1058448728581857422),(1210,57181114597393),(1211,67707852753721205614714937),(1212,864757652734271518),(1213,118211795869846),(1214,4501523521823851372599),(1215,15905456176),(1216,279249018238935054),(1217,3800308532600855977998),(1218,252231819058208793),(1219,4464391319254533922841),(1220,396364600662286361),(1221,427877702755024928),(1222,8929093429220057890970),(1223,103915594293390),(1224,96218677321870),(1225,1094495670428672202),(1226,58336906516558436010918024),(1227,806178421918326822),(1228,1058466323049865370),(1229,128101225529400),(1230,544992735355404313),(1231,134698295427128),(1232,9150449786876590481433),(1233,1022384192871030858),(1234,1026944424931451080),(1235,59380608016463),(1236,7181303856),(1237,59380003995708),(1238,1058469622188712090),(1239,8412728729038447386839),(1240,1058469622188753101),(1241,864776894657568827),(1242,66528238952504),(1243,118211594215574),(1244,14430126247),(1245,1026942225639637192),(1246,486447590205251631),(1247,114363102478503),(1248,118761685573782),(1249,118211594494102),(1250,1094477526070509718),(1251,864790646137094288),(1252,1013428127954157718),(1253,1026944424662982860),(1254,1026942225236975816),(1255,118211594543254),(1256,66527366348848),(1257,8338820139607193862208),(1258,1094477526070542490),(1259,120410617782426),(1260,66528171851832),(1261,58034896476639504754671758),(1262,869297544030929050),(1263,2028448957264014187371642338213922),(1264,43435675607057),(1265,127005942538390),(1266,981902376712265752),(1267,8486186851289478258712),(1268,869297544366366874),(1269,1094495120471548054),(1270,391843957598208031),(1271,1094498968963555482),(1272,4538191809097435963421),(1273,1058466322915647686),(1274,71032804631087402479902918),(1275,58829979639870),(1276,4538335941879778246681),(1277,553991138517336086),(1278,1094498968359362743),(1279,544992186338041935),(1280,127007620407462),(1281,8634067138824709456076),(1282,599234011523580212577161568458),(1283,833262699832221838),(1284,20273079962660474902254036579841941538),(1285,7181451338),(1286,544992186270679065),(1287,436896997308620825),(1288,5756068777307792465944),(1289,936845490254913676),(1290,1040449725517127830),(1291,53332421459994),(1292,15637020720),(1293,1099011914909311159),(1294,292764215503224857),(1295,102815746965565),(1296,1053945129088696474),(1297,292764215570333721),(1298,1040450275608510671),(1299,111606940426310),(1300,8006855317922267128010),(1301,127005405601934),(1302,53332421574688),(1303,463919145969901590),(1304,4243215057748501389391),(1305,436900846807285789),(1306,436900846807277597),(1307,66524816039977),(1308,252231819058208790),(1309,6308741179),(1310,6789122479188201341073),(1312,1117027411990864050),(1313,1013423729169260689),(1314,15571149026),(1315,118211594543306),(1316,66527366496326),(1317,396364601467789343),(1318,124801549918278),(1319,544999333901566001),(1320,53332421574736),(1321,436900847076180047),(1322,59380138106928),(1323,3948026620171965292614),(1324,136355079848121),(1325,1058466873409683661),(1326,109413756493990),(1327,1058470170803519662),(1328,1094477526137757862),(1329,463043376393134016744292761661),(1330,109408387129442),(1331,436900847075663889),(1332,101167352135847),(1333,14026637416),(1334,74962366992199753001402566),(1335,119305132638264),(1336,95667175825457),(1337,544999333566275609),(1338,14497276114),(1339,13356171447),(1340,12349530290),(1341,1058460275534569670),(1342,36876185524866361928048666),(1343,6510305342),(1345,73450951463264434129682638),(1346,12483256350),(1347,58830449500239),(1348,15503999081),(1349,1044962122311065769),(1350,127008761307319),(1351,7674566194725924225164),(1352,8670987648019868377263),(1353,129206576603341),(1354,8670996659067816632520),(1355,6979977293),(1356,1044962122311327951),(1357,6107414559),(1358,101167352135833),(1359,136901480038553),(1360,6107357215),(1361,1117026313418997970),(1362,120410483581133),(1363,1117015867454570701),(1364,3210012722792375926815),(1365,436897548205604886),(1366,463924093772226634),(1367,52594213549812592593592350),(1368,123709488275666),(1369,134704604553426),(1370,8707921672962785788108),(1371,3948026620722459328591),(1372,436897547735916576),(1373,8634058129426297249993),(1374,124801751146575),(1375,15234588746),(1376,932356735510732854),(1377,7181418558),(1378,123616354697178089397747746),(1379,4280162597888548659282),(1380,20273181354897824721459966665394978850),(1381,133602609111123),(1382,3247018815224600059929),(1383,127008023134358),(1384,648577726948958238),(1385,1022384193407967314),(1386,15905652816),(1387,436900846270414877),(1388,15906472107),(1389,1094503917571113162),(1390,1058470171944542412),(1391,67626945192016),(1392,1058466873409659034),(1393,66528171843672),(1394,53199119357155448965939336),(1395,7969822202790015082644),(1396,833201669352587296),(1397,113813010702478),(1398,32946327961798488759795746),(1399,1053942376617959478),(1400,67077994799164),(1401,120960976576587),(1402,544757697290793403921059741836),(1403,118211594076303),(1404,810743601982406702),(1405,9150625517433354117320),(1406,66527701893193),(1407,1022384193407967282),(1408,824258249557745814),(1409,74962366992199753001500882),(1410,1094504467595583690),(1411,71335294236738977607835662),(1412,123314123386407214513717314),(1413,62871706699349633019265160),(1414,127008023134391),(1415,1094501717742641335),(1416,133605361385687),(1417,1058466323519676623),(1418,1040450275608510665),(1419,1026942225773822109),(1420,73148129640483477639520461),(1421,35737282363406),(1422,1013428126947156118),(1423,9150404751430072582169),(1424,127008761258150),(1425,9150625516330956406934),(1426,436900846807670816),(1427,1040450824827379878),(1428,833201669352685600),(1429,127008090284182),(1430,133053592027315),(1431,1089973926376063130),(1432,1026938926769209543),(1433,544992186270670873),(1434,129207784677578),(1435,53332488609824),(1436,144296340831194577297604566225009722835010),(1437,118761685852310),(1438,1089973376687325334),(1439,64987511112390551941013536),(1440,1121521666105204940),(1441,8670987640872774353070),(1442,1121523315976560841),(1443,127008090284215),(1444,2150175604954276549520865016274958),(1445,1121521666105114777),(1446,8929215044004330766538),(1447,8929070911221921120426),(1448,9150625517433354133702),(1449,1040455773166624934),(1450,133606435258599),(1451,1040455773233799366),(1452,58830852202575),(1453,130306826453197),(1454,977334450822316063),(1455,282281160255261593010564563010),(1456,127005942538393),(1457,5030567478077582751586912049692704),(1458,1094478076094898330),(1459,118761685827751),(1460,9150634522432981614804),(1462,972886933268275348),(1463,129207314809039),(1464,118211460325521),(1465,1067478470241165512),(1466,118210788769875),(1467,5030515483387007369400132094394520),(1468,127007553347729),(1469,1121514518608273561),(1470,1026942225639629000),(1471,1094503916765896911),(1472,103916332564659),(1473,114363102470286),(1474,122105197404643204859756578),(1475,13893181585),(1476,113808983597127),(1477,4538295406734017486879),(1478,127558852665527),(1479,1058448728716075162),(1480,11812593815),(1481,1094503917571096746),(1482,136901411995702),(1483,1026938926433222798),(1484,4464548949638330425369),(1485,36574027906474746008993826),(1486,292768064666337297),(1487,436896997979717657),(1488,102266796204086),(1489,292768064666460192),(1490,549489736101077045),(1491,1026944424931295389),(1492,122105197422654854925770786),(1493,1058459725644292241),(1494,2398355985747708993565),(1495,102816485294234),(1496,986391685037899933),(1497,436900846807277585),(1498,133605831155925),(1499,96768768655505),(1500,1058449279075868826),(1501,8966176092744169758924),(1502,119861331804371),(1503,109413152407694),(1504,8523422700980582056135),(1505,1094478076094881962),(1506,8670987648019868508330),(1507,1058470170803527855),(1508,819754099772031030),(1509,7674741838959682371724),(1510,932341891634348177),(1511,7121294492848293650486),(1512,553996086655254608),(1513,1121529913046163637),(1514,118761685434511),(1515,1040428282691272873),(1516,981890284097585215),(1517,11812593834),(1518,66498447071048940483936400),(1520,869296444452053046),(1521,1008906933858426976),(1522,9187446931491174793366),(1523,74961887327253759928303672),(1524,427877702755090464),(1525,15637250096),(1526,702614870398582801),(1527,436900846807556125),(1528,125908511481958),(1529,8412692696942356586638),(1530,58829241327633),(1531,128107534688406),(1532,1058456974515634224),(1533,97311141617696),(1534,75264635318065311360942248),(1535,1058470169796755610),(1536,1089973376687194255),(1537,15503999119),(1538,14430126223),(1539,896272957272678447),(1540,127008760971415),(1541,1053959966320885808),(1542,96768768688297),(1543,36574249222369283047620663),(1544,133055739773139),(1545,8486511180284925698087),(1546,2039903),(1547,6899906536318566621334),(1548,79170139185167),(1549,113259361722383),(1550,57179906637841),(1551,292764765259038751),(1552,62871706577752443885592712),(1553,123158188392481),(1554,136355079921832),(1555,1121530461661241528),(1556,927847080649941007),(1557,8929021365024385925136),(1558,1089970077414260850),(1559,8929093425371431690354),(1560,837768498281513018),(1561,106114617524385),(1562,1008923974476701785),(1563,102816149790893),(1564,6899893028269067665438),(1566,58829979484189),(1567,58829979525149),(1568,74960300722647721283354654),(1569,8412557569709665771688),(1570,3579091739247462580241),(1571,1116998273120755879),(1572,864790096045736000),(1573,1117026313418776754),(1574,103915594293418),(1575,1094503917571063974),(1576,8486466149785069477952),(1577,1094503917638443174),(1578,102816753819818),(1579,101716571013289),(1580,121510666354899),(1581,7969898751338826875028),(1582,837765749569536142),(1583,842269349196808334),(1584,833262149740863630),(1585,100617059385486),(1586,9150566928848098377817),(1587,833266548525547670),(1588,127008761053359),(1589,282281160255261575416230772770),(1590,1053962723422486682),(1591,100617260753046),(1592,981884786002575423),(1594,1089950282781990928),(1595,119305132736568),(1596,963870387493060671),(1597,53199082463666751791022216),(1598,121510666248348),(1600,1058456975657263213),(1601,1026944424327389329),(1602,9150130059342674067486),(1603,9150674984999833550873),(1604,1067455927769473054),(1605,15704367134),(1606,66527366496294),(1607,96768768680081),(1608,6899893028269067477022),(1609,8965959893570219778218),(1610,553996086386753568),(1611,16617236419402998021066510551551901730),(1612,599233705676099543628633227294),(1613,990912328639144093),(1614,119853277749278),(1615,1094503917571219657),(1616,1121523315976249510),(1617,9150620994032718315568),(1618,9150679559526484951190),(1619,601709891897330404602477609114),(1620,1121524412602171542),(1621,118209782366383),(1622,1117015863091470423),(1623,75263159357832243644145800),(1624,684613670324084766),(1625,1117015867252736089),(1626,7896134288640320413774),(1627,8634085116382599127127),(1628,83568856924190),(1629,869298643206905886),(1630,7969961814928219381896),(1631,7969961814928823419033),(1632,129208119345182),(1633,128104850071694),(1634,59378997141521),(1635,3800466176732373311510),(1636,8634098642579275219111),(1637,166077901659335366168644242882948468498466),(1638,240186967199484582456379957262),(1639,927841585306673206),(1640,7121262966551994310710),(1641,4501284809600976281629),(1642,65288783476248604570755208),(1643,7600878243190485016591),(1644,463919145969926223),(1645,35737886384160),(1646,53332220174368),(1647,1117026313418735794),(1648,1089973376687399062),(1649,8670983144970063831185),(1650,120410617364573),(1651,8670996655768945770638),(1652,7600761199081552486428),(1653,1026926830329192620),(1654,100617126535310),(1655,8671001163217602461900),(1656,1116991675178483832),(1657,1117019716348870822),(1658,70124449834157238676676638),(1659,101167352037519),(1660,8707921672960638042284),(1661,1008919575893114961),(1662,114363102257303),(1663,106109919354910),(1664,1094475876803190950),(1665,1089988765688963158),(1666,69822771817652971018846264),(1667,436893146467786781),(1668,8633945524040772264110),(1669,968375087236792473),(1670,9150679559526753444023),(1671,614091710362990689268201234599),(1672,8412701705241055862938),(1673,8412728729038313152669),(1674,7181500464),(1675,1022423230701822124),(1676,136355684065397),(1677,9150675030637351862389),(1678,124806650757288),(1679,8412557571359201657000),(1680,1089984369185931345),(1681,4501523526773063172146),(1682,2028426669809318655084077496205346),(1683,100066027626524),(1686,129205167063215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190438d8aaf0e55 0x2c47784570162 0x116c19181690032 0x21b636480ed04c2) (w 0x190438a81130a0d 0x23438d84610e56 0x3b431d886d04d2 0x86c38c83e30646)) (q (w 0x1b2406481310e4e 0xc8c0768a9d0e3e 0x2a74076421b8d92 0x1c62436c6c90646) (w 0x224134832714a6 0x1c9c06483230c76 0x3b443686c90262 0x9a2098c71f0436))) (q (q (w 0xc9e046821b9382 0xb4416782f11a3d 0x28fe02681e690db 0x1b24191886101d9) (w 0x1c9c5ac871894a7 0x2c42c38cff1216 0x70c0db85290e4a 0x440b7800b0416)) (q (w 0x9a468f82270032 0xccc04485d904ca 0x294c47782ed0242 0x1b2419181310dd6) (w 0x1c8c183871301da 0x18ec53341318e3e 0x82c1068d1e94a7 0x1aac092833314cf)))) (q (q (q (w 0x23bc39182ed14a6 0x294e183871301da 0xc4431d8cb90a09 0x1bac0868a818126) (w 0x1c7c52981310e3e 0x321a529c8ef0262 0x89c529826d053a 0x1c7c183871301da)) (q (w 0x98a529c8ef0262 0xbac0a6829902c6 0x1c4c07682cb05d2 0x23bc5298723060e) (w 0x2a7611382ca94a7 0x6ec28183d91425 0x1cac2de8473036e 0x18ec149829d0532))) (q (q (w 0x45c35580f301da 0x2dae5338a78955f 0xbb45578bdf8666 0x45c08686ab0dd6) (w 0xc1c38980ed01e6 0x29e2557c8ef0e46 0x2a044774c3b9a3e 0x1c7c0988a53155e)) (q (w 0x5bc52e854e8263 0x20cc2f687250aa6 0x2a065348a6094a7 0x540b18d1f04c9) (w 0x256400788e6955f 0x32242c38c930a52 0x31ce18387130342 0x16f468f829704c5))))) (q (q (q (q (w 0x4c2a74c7f8e46 0x321e0b5819b11ce 0x80c35581e91839 0x1c4c0cd816b03c2) (w 0x14c38c4c89860e 0x239c64385531912 0xa8414b85bd0336 0x79a643c3070e26)) (q (w 0x324e0cd8c8980a6 0x1aac2c3886f0e4d 0x21be0cd8c930e32 0x164431c88fd0aed) (w 0x2e444e24c938e4e 0xc1c38988ef0cbe 0x347c5c8826a99ff 0x1c4c32f819b0e46))) (q (q (w 0x31b2694c8ef060e 0x28c4222871d080e 0x68432f863b19ea 0x1c64183871311de) (w 0x4c5ba85be9463 0x5a465581e5042a 0x197c47786391722 0x1cac1368c8496eb)) (q (w 0x149c12385c8990b 0x33fc0ae816b0b7a 0x66c0d0865f044e 0x33d6183871311de) (w 0x5742de82971909 0xc1c389865f0336 0x151422b4cff91de 0x1c9447e8cff08b6)))) (q (q (q (w 0x6840a7816b04be 0x16d447783070e26 0x23f45ba45458cbe 0x14ac0f28c030e4a) (w 0xc1c38981a10a8a 0x31fa2a2c5b511de 0x2dd618387130542 0x2e4413582c91461)) (q (w 0x34a4233818700a6 0x300c3928b750e56 0x1b240cd865f03ca 0x6842da852b0646) (w 0x1c6c47783070e26 0x119c6424a318a8a 0x5742de82970e56 0x1c4c0cd865f1462))) (q (q (w 0xc8c36488ef060e 0x17c22a2c5450e36 0xc8c13689431972 0x1ca414e872b0622) (w 0xa4c2de82eb153a 0x2c22518c3070e26 0x17542eb81310c9e 0x24ec2ad86430e3e)) (q (w 0x1c3438b85f10be6 0x6a4364826d0e42 0xc1c389819b1972 0xc8c188829d0e56) (w 0x24ee14985bd1462 0x115422c83791375 0x2486490871a9463 0x1c7a584c0c10dd5)))))) (q (q (q (q (q (w 0x49443586eb098e 0x2dd616982ca90d7 0x90c2de819b1899 0x24ec47783070e26) (w 0x80c12d886e989b 0x30e416581e90386 0xadc54e8c870a52 0xc1c38981470336)) (q (w 0x313449d88ef0646 0x250c6558920856f 0x9b42938d0d0e52 0x68439583230d92) (w 0x21be47783070e26 0x1c6c47284671335 0x5ac1358cab002e 0xc1c38982cb10de))) (q (q (w 0x23bc19186c904da 0x347c2de82970e56 0x1c4c3918c4d056e 0x1ca215bc93b060e) (w 0x5ec0f08cf50a8a 0xadc14c88ef02fe 0x149c1b3854e856f 0x197c19782b48a8b)) (q (w 0xade1838713056e 0x23ba437c01119ed 0xadc437864118c6 0x29e4076492181da) (w 0x21bc4c8493b856e 0x31360df81e09337 0x1c4c31c8aff17fd 0x24843948943060e)))) (q (q (q (w 0x31fc578872698ff 0x89c16287291286 0x1c4c31c893b042a 0xb4c49080ed060e) (w 0x24842aa872a95e3 0x1c4c57882ca98ff 0x18e464c4c85860e 0x3b45788a9d0e52)) (q (w 0x321410a83070e26 0xc240e18586990f 0x33de0fb86aa99eb 0x163c387886b15a1) (w 0x190c2c38bdb0262 0x33d457882b70666 0x14f42948715190e 0x1c4c0768af1153a))) (q (q (w 0x347a098cc7f060e 0xadc3918c731336 0x23bc183871301da 0x85409883111932) (w 0x2a743948639190a 0xc1c38980ed15e2 0x1b242a98a728263 0x5c044871b0a9a)) (q (w 0xadc0b78269011e 0x4c439289210e56 0x32e4529413181da 0x153607682b70112) (w 0xb2c10a8aff0261 0x2bc454e87290c72 0x250c183871301da 0x2bc44908a9d0e52))))) (q (q (q (q (w 0x4c6183871301da 0xc1c38982c914f1 0x21ae09880ed056e 0x21bc1318cc31a3d) (w 0x3b415b872302d2 0xc1c38988ef0336 0x242c63649218262 0x1024302871d0c7e)) (q (w 0x16ec2df85cf080e 0x1c4c0d082b70c72 0x21ae4358131060e 0x1cac2aa828b1881) (w 0x5c103871b10d6 0x79410a8d1f011e 0x5a4437826304d2 0x248444c872511fa))) (q (q (w 0xadc39188610d92 0x1ca40cd871501da 0x1c4c47781a10a56 0x98a435c131060e) (w 0x5ac131492182d2 0x1c4c276886a9337 0x21ae07682b7060e 0x294e17481630b79)) (q (w 0x33ca539c40719c9 0x1904649872502de 0x1c8c68f89610a56 0x4c4164886b031a) (w 0x1c4c076893b044e 0x15341344131860e 0xadc32089430e56 0x89c394886b0622)))) (q (q (q (w 0x1c4c076893b02c6 0x347a098c131060e 0xade132826902ca 0x18c22a6c2eb14a5) (w 0xf2a435c4a91596 0x1534131493b8c86 0xbac17485bd0532 0x294e04782688a9b)) (q (w 0x2b2e32088c90e55 0x1ca4321871f098e 0x1bac169854d044e 0x8145eb454d85da) (w 0x2bc61a8871895a3 0x1c7457fc3d916dd 0x18243058bd10e4e 0x118466584611883))) (q (q (w 0xb4c390870d0e2e 0x31046654c738e22 0x3106390870d0e2e 0x310422d8cbf1971) (w 0x16f41888c730e36 0xc9438882eb05d2 0x131c320872b0656 0x310616982ed0dd6)) (q (w 0x32e42308cbf0e35 0xf8c2748bd108b6 0xcac3958c410e32 0xc4409883250c82) (w 0x153417582e90b7a 0x1bac38f84c70796 0x1ac393432b85da 0x153630386090e52))))))) (q (q (q (q (q (q (w 0x18ba620c1a115a1 0x2462639c5910ba2 0x181c2dd491984fe 0x315462b8d1c98ff) (w 0xa5c1508d1c990b 0x61c00b82b6990f 0x324e0b285490aa2 0x326618382b50da1)) (q (w 0x1b2265fc6430da5 0xf3a665c6d909ea 0xd544e58453095e 0xf2c26784cd0692) (w 0x27921aac6e11996 0xf2c1aa850d105e 0x1b6c27886c886ab 0x1b841aa88ab079f))) (q (q (w 0x13dc36443558796 0xd561aa89e58dae 0x532665c6e10299 0x347466f4ce58fea) (w 0x53267fc29d0532 0x55c3b04d298f76 0xc1c1604d2b8f7a 0x238647081fe8583)) (q (w 0x15e2697c041120d 0x1d6a0c9c6150326 0x248a698c3070616 0xd4450749238c22) (w 0x21c03f86d89a67 0x34de10e82549a6b 0x1c6269cc03b01dd 0x1d8a69dc4ef09e2)))) (q (q (q (w 0x34f669a86cf0102 0x34fe07e81010d75 0x5326a0c7e50299 0x55c3ff4d438fe2) (w 0xf2c31e4d458ee6 0x275c51884b69a8f 0xe0c4034a318826 0xdf4403437b86f6)) (q (w 0x13dc1e44d4986ee 0x353604382569a97 0x35026a7c307057d 0x78c0f38c5f02f2) (w 0x354616882cf047a 0x24fa6a9c1f50635 0x17bc42185410b9e 0x34342fb8a1a927f))) (q (q (w 0x355e0cf8a9c9aab 0x3566192829319fe 0x356e5f184ed0c8a 0x181c3f586090fd2) (w 0x24426aec60d0efe 0x67c16582d10966 0x35742fb8c870b96 0x1dfc5f184ed1aaa)) (q (w 0x1fac30587d50c1a 0x2f8e30487e90c0e 0x1bfc38f80f91239 0xb4c6a94d5d8182) (w 0x35745c782cd0e9a 0x1dfc31c86410f2a 0x1fa430587d50c1a 0x19126a9c26d0c12))))) (q (q (q (q (w 0x18343bf82cd064a 0x172c21988889abf 0x35326b0c4131622 0xb2c0d0874d02ae) (w 0x1f1c6ae8795064a 0x354c6af871f1ac2 0x1f54306877f0c72 0x1fa430387eb0c16)) (q (w 0x9b45f187670c12 0x18e4554871e9aa7 0x8541368be30ece 0x35760ab89189553) (w 0x357e0248ce70f6d 0x25aa554caa91aa5 0x104c60289b910ae 0x18e41e58aa90f8e))) (q (q (w 0x182c3ea860d0efe 0x18243f486070fd6 0x8541368be30ece 0x3134642496b9aa6) (w 0x31360f4889a9553 0xb4c0f0871f10fa 0x35441678011009a 0x2eb61718bac90fb)) (q (w 0x2f6c37f871f03d2 0x215a43ec87d0182 0x35462098c051372 0x2e8a43ec1a110f9) (w 0x1bfc38f82e301f2 0x357a6a9c7950182 0x241a6afc7e5007e 0x357c0ab8d6183ea)))) (q (q (q (w 0x1e5443e874d1aa6 0x18343bf8be30ece 0x1f5430487e90c72 0x29aa43ec71f0c16) (w 0xe5c2c483d30b1e 0x63401f80490f6e 0x1f5431c81cf03a6 0x155430487e90c16)) (q (w 0x1c7c43e86410fda 0x29ae5f1876702ae 0xf41de83950b11 0x62c1bf85649aa7) (w 0x354c03380710022 0xba416382eb1a82 0x304095801d0666 0x354c48986dc9aa7))) (q (q (w 0x146c5ff49138fda 0x357c0ea8541031a 0x29ac0f488091226 0x18e429e81cd02ae) (w 0x182c3ea860d0efe 0x2f8c3b386090fd2 0x19043f6855512d6 0x2f6a489c71f10fa)) (q (w 0x25ae0d082cb0652 0x25ac11288c717b5 0x21f4489874d0342 0x1fac306877f0fca) (w 0x21f630487e90c0e 0x9dc489c0ff0639 0x2f8e557826894d7 0xaf415f802f032d)))))) (q (q (q (q (q (w 0xef42d0402f860e 0xafe02487b6832f 0x136a6a9c049120d 0x357e07480e5006a) (w 0x4c26b1c1f311ed 0xc3c09843038606 0x359e0bf820e9acb 0x83a4dec5911379)) (q (w 0x35a603680690302 0x35ae37180ff0e49 0x35b6165825b03c1 0xf1a6b7c2270b95) (w 0x51c4274d7186a2 0x7240e1806c909f 0x35d665985089ae7 0x7922a5c16d0a95))) (q (q (w 0x100c3c84d7782be 0x35542764d798c86 0xc1c63c877b1af7 0x312c53c4d7d839a) (w 0x35f46bc8d469aff 0x14743e8851b0c12 0x15bc2c287ce9afb 0x15be1c5851b0b1e)) (q (w 0xf8c3d98aa515b9 0x222c3c84d8187b2 0x55c0e68c790c82 0x31e40e74d838ec6) (w 0x36163b18157039a 0x8c4139899719bd 0x36140f881ed0c9e 0x73463c87350f92)))) (q (q (q (w 0x8c63e9876302ae 0x1a6432785d70bdd 0x17ba4cbc5b50a46 0x1cd43e489971a06) (w 0x89c6bf49978fa6 0x18343e8877b18f3 0x175c30f4d7f8c0e 0x34b43bd461f8ba2)) (q (w 0x18cc0d9861e9b0b 0x18346c241b38c62 0x3626261867a9b0f 0x17ba6c5c3970f89) (w 0xb7c5624d8d8c3a 0x1adc1fd8aa4958b 0x228c45a810315ba 0x18f418f8d8f8e36))) (q (q (w 0xc4432287cf0a36 0x68467a8bda9b23 0x365616b877b1b27 0x361c3bd81a119e9) (w 0x36546c88d978c1a 0x1c6a6ccc7cf0a36 0x363c31e4d9b820e 0x100c31385ee9b3b)) (q (w 0x12326cfc7d30aaa 0x2c0cf80b1075e 0x48c044826917c6 0x9b445e828b0db2) (w 0x19143bd86fb1b3e 0x1f2c6c882d705c6 0xc443e987cf0a36 0xc6a6c8cd990e92))))) (q (q (q (q (w 0xc4428d8d7f117a 0x15546c64d999b22 0x36366cc8d910fa6 0x161c0cf85d91875) (w 0x35fc45e4c3b8f96 0xc4428d8d911b1a 0x228c18288b49b1b 0xdb41e187b29b23)) (q (w 0x169c28c8aed07f2 0x12f422d84210ade 0x364446488330d4a 0x1e9430f8645025a) (w 0x1b6418887cf0a36 0x1a6429185b50516 0x1adc4cb82830d06 0x15540fc81fb03fa))) (q (q (w 0x36343e487350fa6 0x1d243e7851b1b2a 0x1d246c38d8d03ea 0x1f3c6c681e903ea) (w 0x169e3218d468adf 0x2a5a4cbc56f0f22 0x174433b4a9787d2 0x17cc2f7846908de)) (q (w 0x63456a85868cef 0x365c3a48d7f0462 0x148c3e286991b02 0x265c303860b0fa2) (w 0x15bc3c886430f8e 0x1f4c2aa87cf0a36 0x173c50d8d028463 0x265e6b287488adf)))) (q (q (q (w 0x8c4183877b1b26 0xf52118c51b0f9e 0x18f445a804f12e2 0x155445b860907b2) (w 0x16b40f481fd0d6e 0x25c62c887d30aaa 0x1f4c4b884030e91 0xf4a4b8c2310b22)) (q (w 0xb9e02881e305ce 0x7a41738d7d0e91 0xfb43d986b70b5a 0x1f1c45b83d907c6) (w 0x16444b887910c86 0x1f4c2aa82310c12 0x35f66cd832092e3 0x3b26c3c56f01d9))) (q (q (w 0xc1c3bd826d09da 0x1f4c6c385ee9b1b 0x1ada6c3c3070ef6 0x361a6c8c7b305ce) (w 0x1f444b885551b1a 0x146c3e982310a3a 0x25c601581988463 0x362a6c3cd9b113d)) (q (w 0x23ac3e84a17942e 0x8c431f83cb1b17 0x193c0d483089b1b 0x360c1378275031a) (w 0x148c34c84ed0ec6 0x1cd43e48d8d0b6a 0x364c3a48d7d04da 0x19043c88d870ef6)))))))) (q (q (q (q (q (q (q (w 0x1f3c118863f0f8e 0x18346a34d838a36 0x18fc6c9877b1b0f 0x1e446c181f50e92) (w 0x146c3e782310c82 0x8ce119802e9b07 0xb5c44f84ff129d 0x18fc6a344ff9352)) (q (w 0x360c11886091b1b 0x131426186809b07 0x1ecc1ec82e68987 0x368600a8a609b33) (w 0x19043c883031b05 0x63418442318462 0x22436c4d838352 0x9b445e828b12b2))) (q (q (w 0x8c418887cd110e 0x368e3bd863f0fa6 0x193c0d481a30611 0x368c4438a370506) (w 0x146c39a87c90ef6 0x8c428f86990f9e 0xada6d1c63f0fa6 0x1b6432781a90112)) (q (w 0xa2445e828b0506 0x1cd43e587c904da 0x147c34c83110f9a 0x369631f87d30462) (w 0x25c60e7897103a5 0x193c0b88cf3029e 0x369418d82df05c2 0x368c15c8d930e92)))) (q (q (q (w 0x1f3428d87350f92 0x147c34c86690f9e 0x36220b8c63f0462 0x51c1844d89898a) (w 0x85415e8229031a 0x2d8436c42bd8b92 0x193c13a82870ec6 0x9b418f82df05c2)) (q (w 0x366c39a87c91afa 0x1f340b887c7050f 0x5c6118851f0d32 0x368e6c981f50e91) (w 0x1a0c6cd82330639 0x18fc3e381f503f2 0x183433487350f92 0x293c446423385ae))) (q (q (w 0x7e4341861f0506 0x1f4c39a87c9146e 0x147c34c81710466 0x368c3bd42338462) (w 0x5c43e7851b0466 0x10942e88b5e82e3 0x18bc2d68371074e 0x18242c889a9129e)) (q (w 0x17442eb8c6a8467 0x7e40fd862f084b 0x16b230fc6090b22 0x293e28d85911512) (w 0x13fe31f84ff0f8d 0x8c43e487a50465 0x5c427f87d305ae 0x22dc1ba85088467))))) (q (q (q (q (w 0x8dc34184c307d6 0x366c4a7862f063a 0x1e9431f83cb0f8e 0x164430487350f92) (w 0xdd430f87d286eb 0x8c439a87c90466 0x8ce3bd82d702e2 0x1f1c6cd8375063d)) (q (w 0x15bc3174b5f8c7e 0xc4428d831b117a 0x8cc5af87d30c12 0x324a635c1710b22) (w 0x324e0b58cf30282 0x1cd43e4861f18d5 0x5c45af87d30462 0x31ae5c889588c3f))) (q (q (w 0x16b41f581770abd 0x1cd43e48d7d1352 0x36642834da38b22 0xe6c3e24d99966e) (w 0xe2c6cc84bd097e 0x1adc5ed818d0af2 0x7a40fa81fd0e92 0x1f1c6cd85911b46)) (q (w 0x18242f3863f0796 0x5c452787cc8af3 0x5b42a44a4f8462 0x1d2421285ef0aa6) (w 0x1cd43e481f503f6 0x15e43e987cd0a36 0xb7c17082e30df6 0xc5411881710466)))) (q (q (q (w 0x31aa0b8c61f149e 0x5ac6798183030e 0x19840ad42339132 0xfa42d9415b9086) (w 0x330c67943158cee 0x165433b45798a92 0x190c6c34315862a 0x16ce0b887910b2b)) (q (w 0x1ecc35b820905cd 0x9cc32742e787da 0x29742a8427384fa 0x1e9454483148c3f) (w 0x8c43e6851b0f92 0x19043e986430f8e 0x2b0a18ac1710f22 0x1e44527c6430796))) (q (q (w 0x165c1394a5d82e2 0x187c2a987630b5a 0x146c39a87c90a92 0x19043e982310f9a) (w 0x360c4b84d9984da 0x19a46cc814f039e 0xc546c986990e92 0x1dec52e87cf0a3e)) (q (w 0x1e44118851b0b66 0x61c30f431582e2 0x19da2d9c54919e6 0x1f243d28a89152e) (w 0x1f1c11887cd0a36 0x1e4432087d30c86 0x190c1e58ac302e2 0x18f230fc1710f22)))))) (q (q (q (q (q (w 0x190c1e5851b1b2e 0x19a63e781710f22 0x16946c4846f0bd9 0x6ce306888d0366) (w 0x1f442c786070c5d 0x6cc3bd8c791876 0x1d8c11a82850db2 0x7b413984250c9e)) (q (w 0x1a5c34c86690e92 0x1f243d287cf0a3e 0x1f1c118851b0e6a 0x1e4432087d30c86) (w 0x187c0ba826d02e2 0xf6417341b3862a 0x16443e388b716b2 0x2e12173c6430c12))) (q (q (w 0x18b43178d890362 0x6c60ba855b0bd2 0x109431684fb0bd9 0x22dc173874903da) (w 0x6cc30485910362 0x8c439a87c90f4a 0x19043e986430f8e 0x187c0ba81710f22)) (q (w 0xc0c3c84171862a 0x265a0bac1710c82 0x146c3e580ed1926 0xc1c3bd82310f9a) (w 0xc7a0b8c17502e2 0x18fc3e38d9b1b2a 0x6c65f5889882eb 0x15640d9c0310329)))) (q (q (q (w 0x282c2bb82df05c2 0x1644304831f0b5a 0x16440d887cd113e 0x1f1c6cd81750f9e) (w 0x5c439a87c90c7e 0x363c17e41b1839a 0x8c66c9877b113e 0x19141188d150f9d)) (q (w 0x1f4c11987cd0aaa 0x34920d8c7910362 0x282c2bb827504de 0x1cd43e48d7d063e) (w 0x13fc2c8860902e2 0x1f1c6cd81750f9e 0x5d63b181cd0c7e 0x1dec2e782bd1a05))) (q (q (w 0xaf66ca831a8463 0x182450581b30aed 0xb842d6855d0b22 0x1644443831b05be) (w 0x1cd43e482bd0f9e 0x5d43e981cd02e2 0x1e440d88175117a 0x8542dd87d082eb)) (q (w 0x9b4313826314c2 0x73c6be831f029e 0x366c44f877b02e2 0x35ec3e841b18f8e) (w 0x161c0c681b10c0e 0x227c3bd87490b1e 0x6c631f87c71b36 0x19ec147846b0a09))))) (q (q (q (q (w 0x195409f866f1b12 0xfa40bb82df05c2 0x16bc6be831f06e2 0x1cd43e487a50b5a) (w 0x1f1c6cd83cb0bce 0x9440d881b38c7e 0x18b421185048363 0x4fe09f8d890cf6)) (q (w 0x30ec3bd860d1b39 0xaf62f4862e851f 0xa3c2c782e78b5a 0xc6c136828b0db2) (w 0x6c46bf87d3063e 0xc560b785b2851f 0x9b41458c3b0db1 0x1d2418a87cd1b3e))) (q (q (w 0xa3c16b877b0fa6 0x325c2d743158362 0x16e420f855b0aba 0xc542c7862d0d4a) (w 0x1dec2b78c790fa2 0xa3c16f82d705c2 0x5c439a87c90f4a 0x19140d88d7f0fa6)) (q (w 0x6c60ba87910362 0x18fc3e38d9b063d 0x1f146c085ae851f 0x1f1c6c6860b0c42) (w 0xa3e3e7828f0c7e 0x16b218ac0c115c1 0x1f32211c5ef0c4e 0x154c2aa8425948a)))) (q (q (q (w 0x1f4c45e831b0846 0x1e443e781b1051e 0x182415e831a8363 0x5bc2a4428f8b22) (w 0x16b46bc85530f9a 0x1e440d987d30c8a 0x6c42c881750e92 0xfac09f42bd84a2)) (q (w 0x9d413782e107d2 0x366c6be8b5f1352 0x1e9431f83cb0f8e 0x164430487350f92) (w 0x35e42a98424827f 0x4fc3e986450b5a 0x16440ba87490f22 0x5d615e87630362))) (q (q (w 0x131c3e283150df5 0x1ada0d8c4bd097e 0xf641f683d500a2 0x1f446818932857b) (w 0xb4c18d44258c1a 0x1adc02785f889f7 0xf641f183ed0f66 0x1ecc1b6802c89ff)) (q (w 0x12fc26281b10986 0x1f243d285090a0e 0x285a016c68b0f9e 0xe2c2c182cf016a) (w 0xc8413684ec8a3f 0x5c420f85b88adf 0xdbc2f645b38fa2 0x16cc5cd86810b62))))))) (q (q (q (q (q (q (w 0x18bc1d485970c9e 0x14943e88d031192 0x16ce39a87c90f4a 0xda454a843915cd) (w 0x123428c84bd1592 0x1f2c3e487a51526 0x17a631f87d30e6a 0x1d3c57684211065)) (q (w 0x17a43d983e11592 0x15542d885ad07b2 0xa0c36c85b30f9a 0x1f4c45e8a370516) (w 0x1cd43e487a50c7e 0x3cc16b860d02ea 0x1e44443826d113e 0x16cc6cd87c68b67))) (q (q (w 0x16e22d9c791113e 0x174c28285e9883a 0xfa41f586810986 0x1f1c6cd8287005a) (w 0x5c43e487a50796 0x17a45cd402d8c0e 0x1e9418d85f105be 0xa1e30381710e6a)) (q (w 0xa2c36c8b611179 0x16c414385d384da 0x340c3e887910b5e 0xa1e0ba85250fa6) (w 0x168c22d89650a31 0xc842f785f101e6 0x174c1ec863f0fa6 0x18fc3e98d03050e)))) (q (q (q (w 0x14943e88607005a 0x16cc3bd81750f22 0x18ac283402d8f9e 0x1a7429f42878b5e) (w 0x1e9411c85a30a3e 0xfa41ec81710f92 0xf8c3d981b107d6 0x182c27f87c48473)) (q (w 0x1ecc0d885050472 0xc7c169828707c6 0x18fc1e587c71b36 0x211453041b18bce) (w 0x5c418d826d117a 0x16d40d887d30aaa 0x1f343c881750a52 0x8e418b84228473))) (q (q (w 0x16d40d887d30aaa 0x1f343c881750a52 0xc842b788bc8473 0x16d40d882390f22) (w 0x1dec01687cd0a52 0x1f3c0ba87910b66 0x164409f81b2805b 0x5c43358a9c827f)) (q (w 0xb5c3bd82d30c12 0x3041c687c48363 0x6341d182cf07de 0x18240b885771416) (w 0x1dec16981030b22 0x1c6c17186fb05ae 0x195c34681b116c6 0xa3c2ad82df05c2))))) (q (q (q (q (w 0x26a427c85ad0aba 0x1cd43e486450b22 0x1f4c0ba856d0a56 0xb63c8802d027e) (w 0x7a46c2863f1b0d 0x1e4401681f50e92 0x10943b1413f8f9e 0x1f4a0bac7d302e2)) (q (w 0xdb452441b18bde 0x16e4419841f08ee 0xa0c34186911192 0x1f342aa81b10516) (w 0x1f4468181750466 0x1d240b887350f92 0x13e43e9802d03ea 0x1e4416b860d0c8a))) (q (q (w 0x192410a815a8367 0x17bc2e785d70b92 0x1d8c29e87350f92 0xb5c306823082b7) (w 0x169431782318ef6 0x7e411988bd02b6 0xb40fa874903f6 0x1e4416b860d0fa6)) (q (w 0x15020adc77b0366 0x199c017415982b2 0x175c2e48657042a 0x562017c60d0b9e) (w 0x192433081598aaa 0xbc0d882398506 0x5c439a87c904a2 0xb40fa81fb03f2)))) (q (q (q (w 0x15540d9879105ae 0x17ba017c13f0fa6 0x155401788bd0462 0x1f4c3e7815b0f9a) (w 0xbe3c8877b027e 0x5ac0f280510d41 0x175c32a415b8c1a 0x15540ac85ef0cc6)) (q (w 0x7d40fd813f0fa6 0x5c43c8802d03f2 0x1f3411c87c90e6a 0x1cd43e4825102b6) (w 0x7ec0fc81e902e2 0x7f435b81f50e92 0x1dec09f87d3005a 0x2f343d941598f22))) (q (q (w 0x29242a0834f029e 0xd4a0adc55502e2 0x5c4524815b1172 0x7a42eb86830d0a) (w 0x7f435b81f50e92 0x5d429287cd1476 0x1dec0ac802f0f9e 0x1e44016813f0fa6)) (q (w 0x15542f787c90e6a 0x22f40ba85250f9a 0x1f3c3bd802f02b2 0x7a4696813f0fa6) (w 0x1e4401681f50e92 0x31a43a4402f8f9e 0xb40f4879103ea 0xb7c16b8d24827f)))))) (q (q (q (q (q (w 0x16441ba8a0b0aee 0x5c439a87c90c12 0x1e4401681fb03ea 0x18243174159805e) (w 0x21145db415b8b22 0x5c409f87cd0aaa 0x1adc0fa874903d2 0x1f4c3c8802d03fa)) (q (w 0x5b45db413f82b2 0x7a409f852702b3 0x7f435b81f50e92 0xbc2b68791005a) (w 0xbe2c8866a805b 0xf8c1a582bd0f65 0x15540b885b11492 0x18246cb87ce827f))) (q (q (w 0x5d601686431a8e 0x190c1e585251b15 0x36420bac175005a 0x26a41ec83e307da) (w 0x5d43e786090b22 0x6c601686430f8e 0x1adc1f681751815 0x190c3e381b10412)) (q (w 0x4fc3e64175805a 0x1f4c32187c702ea 0x1dea09fc02d0c82 0x4fc0f48d2d0b2a) (w 0x2b0c3e7413f805a 0xb432183cb027e 0x5d62d3802c827f 0x1f1c29680490e35)))) (q (q (q (w 0xed442a41b18c86 0x6ce1cb8add0b0a 0x163c2c2838b0361 0x1f4429281b30f66) (w 0x6c630587c50c0e 0x6c45aa8553134d 0x1f1429281b30f66 0x5d4303860b0fa2)) (q (w 0x1d2401686430f8e 0x21043b141b1827e 0x1d240b881751afe 0x1f4c3e68555027e) (w 0x16c20fcc02d0c82 0x3564530423187c6 0x53c0ab8763044e 0x5d4306877b0a82))) (q (q (w 0x1f342aa81f90a52 0x19043e981710362 0x4fe09f8749005a 0x1f3a016ca4f0059) (w 0x2152016c02d027e 0x14c0d3413f87b2 0x6c64378cec82eb 0x364a0fcc3030059)) (q (w 0x89c4b542398a52 0x31041008d1c850f 0x242414385291a5a 0x6846c98c33056a) (w 0xb4183877b132e 0x782143c1f90f22 0x337c19482eb1992 0x89c3208909153a))))) (q (q (q (q (w 0x1dec31c81710cd6 0x1f3c0768591060e 0xb40fc8791050e 0xa3c681862e851f) (w 0xa1c3e785910c72 0x7e43c886410fa6 0xa1e0168997005a 0x2482147c0ed0059)) (q (w 0x1f2c165819b19d6 0xb4c01683070ef6 0x7e43c8828f050e 0x1f4468185ba850f) (w 0x1f4c1438215044e 0x5c40fc87910c82 0xb4183877b0c72 0x5c60168997051e))) (q (q (w 0x32820fcc3071475 0xa3e292828782c2 0xaf616b83070639 0x18f21a9c60d1249) (w 0xe5c451436d860e 0x1cb420a4375916a 0xfc455243eb8b9a 0x107e3068d4e87df)) (q (w 0x108e1a284cf1631 0x107a212c14f1085 0xc1c669441f85ae 0xc1c41d44778c1a) (w 0x147e183892289ff 0x147a2aec1f5113d 0x148c2a040b7816e 0x6440a882168adf)))) (q (q (q (w 0x240334151831e 0x64602481d4831f 0x1c6a10bc4251641 0x1044c044259a7a) (w 0x6dc0e185888b2b 0x16960c38a8a8b47 0x169e11e824304c5 0x16ce45884111091)) (q (w 0x1f722e9c2790639 0x1bc22f4c6090c16 0xf9446b45ed84f2 0x187e28284610f86) (w 0x1f8232ac6070fbd 0x28b43b24661897e 0x19a648785048cc7 0x21aa337c6070e11))) (q (q (w 0xce422546778c16 0x7cc44d467b866a 0x1a2e0298a2a8d0b 0x128e28284a313f5) (w 0x1622346c45b1495 0x9bc5d446918b36 0x195630586548d2f 0x1a7630486071001)) (q (w 0x1c1a350c2e30df1 0xd4440c46a58a4a 0x1cb60d08a3e8db3 0xd361a6845f1555) (w 0x1b1239ac19f0d21 0x187e30f850508c2 0x131c3858ce91101 0xf8c35a461f8c3e))))))))) (q (q (q (q (q (q (q (q (w 0x18243f4474987da 0x1f1e2b1854e8e9f 0x142425f83e50f69 0x80c0f147c98a0a) (w 0x287438847cb8336 0x21ae66b87109077 0x22064ae8b1f0d9d 0x221e4ae89a10da5)) (q (w 0x10fc69e80830d91 0x227e51686da911b 0x22e6103815d03c9 0x218a45ec1671641) (w 0x184c3f448d784f2 0x248e0fa8a549213 0x1aba492c7490a11 0x1c9a499c6c504f2))) (q (q (w 0x12fc35c495d93ee 0x25ae13c891c92cb 0x260638885d30e55 0x1d922a1c3510a85) (w 0x2dd24cbc7c5010e 0x41c47b49a1831a 0x285e01980ea93f7 0x130a515c02700cd)) (q (w 0xb4c0e54a37958a 0x293e01a80e6947f 0x134e269807701cd 0x15ba52ac26d0635) (w 0x1a5c18e456f8cba 0xa541118d0a8d2f 0x2a261dd806894bb 0x46e089811b0d51)))) (q (q (q (w 0x2a2e21884390155 0x16f2552c2250599 0x1efa561c2f105de 0x17b43854ae18b22) (w 0x1d8413c87c28bdb 0x2c6603b80b295cf 0x146c4a1821518fd 0x2d7e180831e963f)) (q (w 0x1f5c39b87a713bd 0x27461f189d093bf 0xa425b1c4bf0fb9 0x252c16548c5918a) (w 0x2e1607d86f496eb 0x1bca5cdc1b70299 0xbb43834ba981f6 0x1e144da878a976f))) (q (q (w 0xd442308aaa979b 0x1e2c30a88029817 0x3ec08286a89867 0x200c30987e09877) (w 0x31fe00a80aa9883 0x1c9a649c60d0f0d 0x51c1084c978c12 0x2fb43554ca18286)) (q (w 0xf8c4d44bed9876 0x1de402487129877 0x229e30688a69993 0x30c2669c5390299) (w 0x181c3c44cd78c1a 0xa41ff4ce98c1a 0x33ae03680670756 0x33b638c81050d69))))) (q (q (q (q (w 0x1f6a68ac60b0d71 0x3dc37f4d258c16 0x41c08086d29a8f 0x41c08c86c89a9f) (w 0x18f423184a29af3 0x82c66544a38102 0x35ee08281010d4e 0x35f608080fb0d8d)) (q (w 0x35f4364810d0dd5 0x1b5c23987c29aff 0x12ae30984aa9b03 0x1a9a309c7d90299) (w 0x36041f286c508e6 0x2c126c1c5050a0e 0x1c2a6c2cb93037a 0x12fc6c14d87898e))) (q (q (w 0x141c1f18d809b17 0x45c3644d818a0a 0x4043534117820a 0x1ef26c6c1170d56) (w 0x363e36b87c3141a 0x1e2570cae10c65 0x364607280eb0872 0xf8c6b28a3b0ef1)) (q (w 0x82c1994d958a12 0x30b26ccc1251b2f 0x18246494d9b85e6 0x359431e8b6f1927) (w 0x297a6cacd9507b2 0x359431e4d9d872e 0x36566ca85089b3f 0x36540808a3b0e25)))) (q (q (q (w 0x82c5724d959aca 0xbd417986129b47 0x369e453863c9b4b 0x36566ca8da99aca) (w 0x118c0808b250f81 0x36b659287789b57 0x26226cac4631b29 0x4045924daf86a2)) (q (w 0x149463c4db188c6 0x34a41758d569b67 0x36c62768db10526 0x18246d88b250f7d) (w 0x36c623181010c7a 0x36d61138d5909d9 0x246c6dbc00f1389 0x149c41c83d902de))) (q (q (w 0x36c46da8d0919be 0x89c23181011aca 0x36560e68d950c82 0x18f26d5c8eb1b55) (w 0xf645bc4db18d3a 0xe5c09f88389b73 0x4046b28dab1b62 0x18f209fcd9508c6)) (q (w 0x365409f8dbb8caa 0x18346d6413f9aca 0x365623181010c7a 0x12e425d85c51669) (w 0xd2c1ec89f29b5b 0x118c0808a0f1072 0x36fe649863c9b7b 0x369c6b28d951b7a)))))) (q (q (q (q (q (w 0xa642764d959aca 0x259a6cacd95027e 0xc14294836510de 0x36ec14c843f1b62) (w 0x4fc6b28d951b56 0x26de4db8268827f 0xb42098d95811e 0x2a8a6d5c13f1aca)) (q (w 0x2acc5514db1976a 0x2c3e587852705ca 0x363a444cab31111 0x3bc0198749167e) (w 0xd7424f8b17086a 0x27ac51884590186 0x171c2e58d1d04ba 0x241413684f91112))) (q (q (w 0xc942098b0d0826 0xa4c14e802d065e 0x4040498d651b56 0x4fc0b84435827e) (w 0x104c14c8d94967f 0x2c3e3208b0e9b1f 0x10d621a8d8f167d 0x26a259fc3ed1351)) (q (w 0x2c3a6c7c3ed03ee 0x10d40b8841316fe 0x12fc59b4435827e 0x3602587c7c50f66) (w 0x1f225bfc4f9121e 0x360c6c5896518ca 0x12fc05f84e48f93 0x139645386131862)))) (q (q (q (w 0x1f24632c2f51b31 0x5346c0c64116fe 0x24c6c084e49b07 0x24146c14d818202) (w 0x29e41118d81080e 0x360608084350126 0x1f2608080930f91 0x1f246afc0c71abd)) (q (w 0x13e42078b7f00f2 0x4fc21a8b0f0126 0xcbc14986410202 0x1ba3e4cd81064a) (w 0x127c492834507fe 0x1154006835d08b6 0x172c12e8af708b2 0xcbc19687c91112))) (q (q (w 0x24c27c86411b02 0x40409f8435161e 0x22260b182688f93 0x2c3c3e48299011e) (w 0x1f2621a813f0202 0x142428283ed12c9 0x200c6c786c492cb 0x2596080896508e6)) (q (w 0x2bde09f808f02e1 0xf52587cb5108ad 0x21bc4bd8b671052 0x2bdc134864106c6) (w 0x4fc04984f902e2 0x10d44b24b7f8f92 0x1394203890492cb 0x445cb44e5829a))))) (q (q (q (q (w 0x32961358ca50a6a 0xe4c26d8bdd0cd1 0x115c03c8a5f08b6 0xd8c063897b0b8a) (w 0x24c27c8ca5139e 0xa7414989650202 0x4fc016808f065e 0x359421a87c916fe)) (q (w 0x13c5cb4669839a 0x19a4272814912cb 0x2dfc149802d011e 0x1f2421a813f1aca) (w 0x1396047802c886b 0x10d414c8af71111 0x50c68788a8886b 0x1f261498cfe8cd3))) (q (q (w 0x2226047816f1389 0xb43208cdf0a4e 0x22a61138db51a12 0x4fc6b281cd086a) (w 0x1f041f286c2886b 0x1e2c23b870a87cb 0x2bde47587c088ef 0x2c3e1b08bf1161d)) (q (w 0x33ca5bfcc2507a9 0x27cc20c4bf1802a 0x2c3a414c4291052 0x14dc2a34b0f8a7a) (w 0x35945928af6994b 0x14aa57bc101086a 0x2c3c50a84571052 0x2bdc272802d06c2)))) (q (q (q (w 0x24c6b284f90c82 0x23b2272c435027e 0x1fc2414c9610966 0x33c468f8d1b1066) (w 0x31d441948ed8442 0xfb45b886c5107a 0xb4320850907b2 0x4046b284e515ee)) (q (w 0xcca09fc435027e 0x1f02272c2ed024a 0xd8422b4af78c0e 0x31d64758804964b) (w 0x11cc21a8d650c82 0x28343c2413f827e 0x7a42d844358f16 0x343e09280e899ff))) (q (q (w 0x1c4c6c0c60d1b3d 0x23aa6c5c13f1b07 0x362c27687291aca 0xbc3934d8f827e) (w 0x35546d98a9d0a36 0xbac6b288eb0e52 0x362c14c82930b7a 0x4fc2a68d8f053a)) (q (w 0x355c2938d0c805f 0xbc47587291b2b 0xa7414c85bd05d6 0x4fc6b28d8f0526) (w 0x7e4368402f9b16 0xbe4199413f805e 0x362e5b0813e853b 0x33e26c7c8eb0dcd))))))) (q (q (q (q (q (q (w 0xbd4669cd1d19a6 0x15544b44d9985e6 0x359451d86d092d3 0x26de04689b69477) (w 0x1e2c3bc89d10f09 0x18f445383970c1a 0xccc0f482110b46 0x176409081cd1b32)) (q (w 0x362c320813f1aca 0x24965f6892493a3 0x229c1cb80c31b59 0x24946b28a790c7a) (w 0xc9c016492593a2 0x29e410a847708c2 0x35944e8892508b6 0x18f2193c641027e))) (q (q (w 0x3594193847799d2 0x29e41118cd2864f 0x73463285d9124b 0x504106829c93a3) (w 0x21bc675429d8286 0x36a40e28911072e 0xa74492820b0666 0x4ac27c81cd13a2)) (q (w 0x359423b8327027e 0xa762c888ae827f 0x35946df43278d82 0x28ea09fcd83027e) (w 0x4fe017813f0536 0x11de01786410dd1 0x13b2488c29b16c1 0x190463a89258536)))) (q (q (q (w 0x11de09f8d6508ee 0x363a4e8cb6b09c9 0xbc6b2813f09da 0x22a465685049477) (w 0x4fc6b284f9039a 0x1a9a454c4770bce 0x1b8409f896913a2 0x1b1a4e8c02f0dc6)) (q (w 0x12fc26386db0182 0xbac11388a9059a 0x28ec14982991996 0x35946c7813f005e) (w 0x276437348a9805e 0x3c0c749d99b2a 0x332c019816f138a 0x36cc68486691af6))) (q (q (w 0x41435380f3044e 0x54131418f9afa 0xccc6328a67056e 0x63c6c74a3b85da) (w 0x2764665418f8bce 0x274413682930532 0xbb40c786e30aaa 0x35940e688a91afa)) (q (w 0x11dc2f3813f005e 0x22a634e8d9e831f 0x5960b281830a91 0x30b24e8c911031d) (w 0x1c0c0a649d98c0e 0x187e2f3861e94cf 0x2dae67a819f0421 0x31d617681210665))))) (q (q (q (q (w 0xb241ec83d1351 0x2b74414861f136e 0x31d44ec819f075e 0xa6c53c8b6b0442) (w 0x367c34e86550a52 0x11dc0c789d1124a 0xb60e68d65027e 0x276430fc2eb1b2d)) (q (w 0x29e401682210256 0x4fc4928d9f0bb2 0x2daa016c18f0536 0x14a435f83270bb2) (w 0x2fb463a81e91222 0xb449281050536 0x73409f8477031e 0x155467f84e49053))) (q (q (w 0x23b43f887030a02 0x3cc30f8a791a3e 0x27442ec85e7027e 0xb407d89251052) (w 0x4fc23b818f0536 0x63e4a686c4805b 0x1cac4b48b610e49 0x1b2414d86ab0c82)) (q (w 0x2f7a23bc02d005e 0xa6c391812b0656 0x4fc01686c908ee 0x1aa2016c4f9005e) (w 0xf543a4402f87da 0xed46b9413f87b2 0x1b4223bc59f0b3a 0x104c6024435886a)))) (q (q (q (w 0x65e0e481968b3b 0x22320e4c1cd1015 0x1fc4463425184a2 0x13ce2798d708b3f) (w 0x29aa414c4ef14ad 0x35ec6a742ff85fe 0x157e297855e911b 0x35620cac1390329)) (q (w 0x18541b648ed844e 0x54609d81509223 0x1a12492c30b1305 0x40c6b146858206) (w 0x235e18588d6929b 0x18f24c1c3010635 0xc2c12c49b789ee 0x2606098898093a3))) (q (q (w 0x35324ecc5250b8d 0xc1c69b4a57861a 0x12ae27784aa94d7 0x31ca277c30f136d) (w 0xd1440a4a798c12 0x205663684170856 0x5325b5c1b70349 0x25a43f04bdf837a)) (q (w 0x1fa24b4c7db0d72 0x23ac3f54c738b22 0x32b6321802d1aca 0x1f9a665c0c113d1) (w 0x356c3bf4cd390fa 0x18f4304860d0fd2 0x33ae0168cad1aca 0x1de2578caf10e49)))))) (q (q (q (q (q (w 0x1b0267fc78506a2 0x190c6754d378c12 0x35361a5896699d7 0x2b326acc04509e5) (w 0x7dc4834d5b880e 0x19046754d638082 0x35c607e86a899d7 0x33c2508ca110d91)) (q (w 0x2ec26b9c2eb05d2 0xbcc6a04bb185da 0x35f617983329af7 0x35c650880f51ae1) (w 0x13ca6c1c3d909e5 0x19ec3d24d8b87ce 0x363e17587c88cf7 0x30d661a881b0be5))) (q (q (w 0x365e3e784670dc9 0x1422467c15d119d 0x2b8c3f34d99827e 0x5ac6794da98fd6) (w 0x1dec230877e9b57 0x1e1c14e87849b6b 0xbac0d083089b77 0xba41758af89b7b)) (q (w 0x351c38f4af991c2 0x20126a3cbed0d76 0x3d437f4dbf8c0e 0x1fac5f387ec9b83) (w 0x149c6848cde97cf 0x15546a14dc3844e 0x36ea68dcd1b0bde 0x272c53a4dbb860e)))) (q (q (q (w 0x28226e2c4131362 0xa1423a846d15da 0x5f45f84285851a 0x5f654c8b53161e) (w 0x12d2146c5d10b75 0x2c541a4446d8826 0x282634a8aa288eb 0x2a6639588330e49)) (q (w 0x284437581090d55 0x36d43c541099ae2 0x1dfc30a87e89423 0xd2c0a78890961f) (w 0x23414d845704d2 0x1d4c5718756962b 0x33ac4868bf18eb2 0x2e643664d718c86))) (q (q (w 0x1ab4092812b0dde 0x15542c885ab07da 0x7fc3a9874d0eaa 0x49607988a90eb2) (w 0x367a142c2850db9 0x190c01687e710fa 0x2340cf8be29153 0x11cc2c786cd0b0e)) (q (w 0xcbc07985090b56 0x2e66321874d0ea2 0xfb43a38b710d59 0x15545cc83d907c6) (w 0x22a43ac87530e9a 0x190c2948d71024a 0x24342ab874c824b 0x155e079864319d6))))) (q (q (q (q (w 0x155c197808f13c5 0x49619784ed024a 0x2ecc35688691475 0x28d437785d10ea2) (w 0x35c438787590eae 0x190c675890d0e9a 0x2c541424557824a 0x17445f38da908b6)) (q (w 0x1ce440d887d050b 0x1fac3f687e30f52 0x1d1e321802d0fce 0x1b34046829b0435) (w 0x1d345f8845b08e6 0x155c32187470eb2 0x28ec5d986ac8437 0x1c3c321874d0ea2))) (q (q (w 0x1d3451a86ef10d2 0x1c3c32187570ba2 0x1ab422d8b468d5b 0x155c10d8cad0eb2) (w 0x146c4224125824a 0x23b463c855514c2 0x86e3ac8dc30ea6 0x2a742abc51b0cd5)) (q (w 0x1d5457c8cdf0b22 0x86c6d986691a12 0x89c67581ff0c72 0x36043bf4125824a) (w 0x190c09288e1005a 0x86e1068332824b 0x2a62334c34b1491 0x1cac394894308c2)))) (q (q (q (w 0xcc419781b08cd7 0x68467a83328d5b 0x75c16546cd9b7a 0x346c678470f84c6) (w 0xa641928d6d0336 0x1d1e1368293065a 0x13b41928d950f91 0x2cfc3fa4751844e)) (q (w 0x1c3c3668d1f0d7a 0xcc41008209040a 0xccc3a8852903d2 0xca619481b08d9b) (w 0x1ab609286ad0d9a 0x1c3a366c7510e8d 0x6c410082051a3e 0x1b3435687e50652))) (q (q (w 0x231a194c1250c86 0x5ac1318c6b0442 0x345c0cd8d6c8d5b 0x14d4356832d064a) (w 0xc9609283290466 0xca61838dbb0f15 0x63e4018591031d 0x7a4194c3290c79)) (q (w 0x1a9a356c32519d2 0x4fc2848101022e 0x19ac04480171966 0x190c3568cf503b2) (w 0x5c429481250412 0x75c1848328822f 0x49410081e904d2 0x45c294832519d2)))))))) (q (q (q (q (q (q (w 0x15544ba8326822f 0x76441e87fa83b3 0x75c529418f831e 0x14a40f4818f19ea) (w 0x45e0928209022e 0x5342aa89750d79 0x7a4111859f19e2 0x248410282090402)) (q (w 0x4940d88125022e 0x36a44308cb2822f 0x231a0c7c6430fda 0x63c0d881691a02) (w 0x190c08b87e5024a 0x1f8c14287ea831f 0x1f9c40d87390f52 0xc943bf860d0fda))) (q (q (w 0x88c46341d98c86 0x63c0ec8cab0362 0x49432181170fca 0x36346598d98822f) (w 0x2d84437808f002e 0x31ac4ac82090c86 0x1faa0c7c117024a 0x33a40c787ed051a)) (q (w 0x146c29a88c70446 0x98c1198c6b042a 0x494321811702d6 0xf8c2794117864a) (w 0x7666c68d74831f 0x76460284131b4d 0x1d245c88b3d0c86 0x13421a830700a6)))) (q (q (q (w 0x494196816903ca 0x45c14d826d064a 0x2c3465985f283b3 0x9ac47285c50aa6) (w 0x9b43218b910026 0x67429581e50536 0xcb40b581e11a2e 0xa6409281d91b56)) (q (w 0xd4c4014285822e 0x6340ce82850f16 0x36ac0f0851b1a2e 0xc9409281d902d6) (w 0x76608b8299065a 0x5a45c88bd503c9 0x1f9c4498c3508b6 0xa6c196826d024a))) (q (q (w 0x190c0ec87ed022e 0x6741a987e8850b 0x36ac0f0851b031a 0x1dfc6a0828502d6) (w 0xa4c196829903b2 0x190c0928325022e 0x7661458cda822f 0xa166a78d790e29)) (q (w 0xa363ba81190da1 0x1e4a149cb850e29 0x1baa192c7750c2e 0xa4e1498113020e) (w 0xc9e3c781070e31 0xca63cd81070e49 0x1e743c98a7d0f1d 0x10d602481d086a7))))) (q (q (q (q (w 0x33fa2cfcc510f1d 0xc0c3ba466b8c1a 0x131c37a46ad860e 0x1ab6356863c8d9b) (w 0x1c3e20384bd0969 0x136a39cc60d1991 0x44435947478d2a 0xdb2088c11b0dea)) (q (w 0xe2c6a5411b914e 0x1d4e20888b08ea3 0x1d5639384f50f9d 0x34ec38e84f70f69) (w 0x16ce2d985f88eb3 0x262a3e4c1f50539 0x70410747e383ea 0x742ec806f00d2))) (q (q (w 0x43c08586ab0d92 0x27bc45887e301e6 0x1bac16a8ce70a4e 0x237446f83cb0186) (w 0x13d445a8713079a 0x1f243aa42d582e2 0x1c9416a84d10b66 0x305447a88df0796)) (q (w 0x23740b884f5116a 0x26f43aa42d5879a 0xd942a8806b0a36 0x237445a82d502de) (w 0xb560b884f50e26 0x259c52f83650a51 0x14744de45b3872e 0x1d5427a87290e4a)))) (q (q (q (w 0xb542d9852b151a 0x22d40b884f50e26 0xb561e5864311ba 0x297c28785c51091) (w 0x16ce1e5839713e6 0x1c4c2d988790ea9 0x24ec0b881c909ea 0x3c0098b3d04d6)) (q (w 0xb5401f8011009e 0x15fa16ac8b511ba 0x338c4b38213002e 0x79462e81a70c86) (w 0xf2c16a816900a6 0x110429f42d5916a 0x13d43e487248883 0x1d5460a88f502e2))) (q (q (w 0x16ce46e893b079a 0x30943f1c22710e9 0x15442a7891b0a56 0x1c9241ec16f06ca) (w 0x5c40f484f5053a 0x20f42d9816903ca 0xb543aa8c1511ea 0x110444945b3916a)) (q (w 0x13d4392855511fa 0x9b460a88f502e2 0x4400789c510de 0x14ac60182d50b66) (w 0x16cc008800f138a 0x61c43742d585aa 0xd942a78967184a 0x104456e852902de)))))) (q (q (q (q (q (w 0xfc445588b11092 0x22d416a839710aa 0xb5660a83cb11be 0x240c17284790bc9) (w 0xb5460a83cb1622 0xe4460083d08b67 0x1fc468c8832907b 0xf2c4e587f9108b)) (q (w 0xfc441e486188b6 0x149c2d98c1510c2 0x23c1b184570796 0x5a40ba483d85aa) (w 0x1c8c27b87ba82eb 0x115c2068b3090d3 0x21e61e589cb14ea 0x1efa0ecc1d90d91))) (q (q (w 0x7660ec84f70f92 0x21f639284f70f79 0x1b5a3e4c7c90e4d 0x7643e484f701fe) (w 0xf3400c8b1d03b3 0xf2c4718643167a 0x21f460a88f3011e 0xb54047883d19c2)) (q (w 0x1ff23e4c5270b66 0x201241ec893122e 0x20f43ff88031a46 0x21bc135826d042a) (w 0xfc41c883d1137e 0x16cc60a863710c2 0x273c20383cb0a4e 0x23c1b1845708b6)))) (q (q (q (w 0x7641e643d185aa 0x23cc1e588e30c86 0x9b444941d990fa 0x5a441ec2690b67) (w 0xf2c22d848303b2 0x21f460a88f3011e 0x42448080aa83b3 0xeac641884d0182)) (q (w 0xd1419f80f30a32 0xf32084c3cb099e 0x238c66d88a98c86 0x5fc62148ed8796) (w 0x23b4481c1e503ce 0x9a4110826d0212 0x64009800d04d6 0x21a443c81d908ae))) (q (q (w 0xb5404787c907a2 0x104c29585508213 0x4240b78b0d06ce 0x241443c410985aa) (w 0x7661e584131362 0x21a40d183970b15 0x2d0a1e8c1490a72 0xf4443c858b872a)) (q (w 0x23c08481d90a52 0x2b7443443d185aa 0x22c442a47c990f2 0xb2434848ed8796) (w 0xd1c0478265155e 0x9ac1648308921b 0x9b453749218e6a 0x248400c890d08ae))))) (q (q (q (q (w 0x23b443e88f30aaa 0xd1c1a289ad072a 0x30541e583d10f92 0x23c08481d90a52) (w 0x6841d743d185aa 0xf440b487c9167a 0x23c08481d90a52 0xadc11643d185aa)) (q (w 0x180c0a1814104ce 0x153c23f85370ad6 0xf440b78b4706ce 0xb54047810903b2) (w 0x228c084cc150796 0x1f6c278872483b3 0x42441e88f0845b 0xd8c22b845b182a))) (q (q (w 0x2fca15bc1d9011e 0x42411682b70022 0x23c1b18457139e 0xade084875903b2) (w 0xb5639184f10fb1 0x273a15bc109056e 0x99a1e8c97b0832 0x2d4c2e2854f0c06)) (q (w 0xd9c0b7808f0eb2 0xf2c5a384790832 0x76415b8b0d0212 0x1f3427a87248213) (w 0x250c220883283b3 0x13d42aa872911fa 0x22cc25a426791ea 0x1f742788726856f)))) (w 0x883 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1769950939722170378),(22,869295339906777135),(23,702640713217220636),(53,133606435250206),(91,4243021385370123362333),(92,8265123215508995563547),(93,15089733922307694649371),(118,1491007),(132,1499231),(136,864776900026572833),(139,136352395354206),(141,119859250446395),(146,1116998822742311006),(152,516126),(153,133056142106791),(159,891791900586811473),(168,247607957310063223079140941863),(172,127005405601937),(173,7785504828),(178,1040455771018895529),(184,1753174),(186,1053956124741918895),(190,1117019716349255887),(199,463924093772226574),(200,2914864812664348262431),(201,486447588594638895),(202,247605539200129040543652315146),(203,1941645),(204,10994736881380184383498),(211,1053944579131490446),(216,101167352119471),(217,129207784661199),(228,105562780344367),(236,126458199326815),(252,770107),(255,95663820357678),(267,69823804916356201474089010),(269,7121289990348245041297),(271,2312442300355490579888528234397714),(278,126458467762271),(280,57181114851376),(281,1117019716348993711),(284,1090000317876494511),(296,83568722632727),(307,74962330094198651716624471),(313,123617129618052973334986786),(322,105563317608481),(323,1121523315976298665),(326,7084387477404552478753),(327,9187573052624927580329),(329,105563586043937),(334,66527634972720),(339,100066296061983),(346,102816552321087),(347,66499000725604620499034319),(350,35738087784480),(351,8265069139324829949967),(352,549472143847800858),(362,15369715807),(370,1099011914909573335),(371,4501550548917697323056),(382,6308765755),(383,292766964819157017),(385,532543),(386,8929282601847367581903),(387,516155),(388,129207784276138),(394,8670960626971927077021),(401,12416393279),(402,981890284366291008),(403,927847082864787489),(404,1035933474257379361),(405,1008912432088178718),(414,14794739153262386675778),(422,436896997912944662),(425,4746623651378383114372056873435162),(426,121506236194840),(438,8188051515),(442,129206979223647),(445,1094502817254269129),(455,12175328519691929477130),(461,990912328102273181),(471,129207784546474),(485,1835103),(486,12885680192),(487,119856968753176),(488,1089990971021189270),(498,8929151952371149709393),(501,1094498968896454834),(503,123709756661965),(512,123159329751184),(513,544994935452475439),(517,12470512453668838203410),(527,35738087735322),(529,8929237562002467578061),(530,963870386016665623),(538,2914864813214439653407),(542,73752592536779443454320793),(544,128657491050591),(545,36574249222369282846285874),(551,119861331779735),(566,1094495670428688586),(570,69823878770938177635631308),(571,1067481765285863566),(573,864795044317855900),(581,1121521666642092236),(582,1026944424662892697),(583,4464580488582838886433),(584,58830046634013),(587,1121529911972421813),(590,5719040153687721467986),(593,240188780735823985785763520537),(595,36876185524866912287866959),(597,481935743771074586),(609,15052993577442286829634),(617,66196547657538609962229900),(622,123160135155868),(623,436900846807285777),(626,7121285486749087408273),(627,436896997308817433),(628,67076719501374),(629,113813011087535),(630,133603213639863),(631,67075511279647),(633,463918595744325646),(637,851216067862134832),(638,8966104026902922125513),(639,6308978747),(651,1013423728900710542),(655,517946946456313882),(656,194621209362531),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(662,53331616153614),(665,1121529913046376658),(673,3837386685927263756335),(674,1053969871388991654),(677,1044962122311188655),(678,15503155230),(683,1022411131845443691),(686,35738087710752),(687,297137347494716228791800496162),(690,136355080093896),(691,136355080093864),(692,128108541313192),(693,136355079848104),(695,14352080357984647831590),(700,9150625516330419536014),(702,8670983144970466771151),(703,824256049930616982),(709,8670987648569557074094),(714,279249018239049745),(718,133605361377423),(719,8486466157489234174016),(720,15906472108),(721,129206173704365),(722,1040455771153162409),(723,103916131229862),(729,101712946585688),(734,98967590600734),(745,4464404833902378016800),(748,12282306713),(752,136355885498580),(753,136355885498548),(754,136355885252788),(756,15705260155),(757,544984488548442160),(758,9150404801458388541468),(764,1058466322915647630),(765,75264598406563314047271062),(775,66528171876444),(777,981883686357368922),(783,7121285486748886106257),(786,121510465020114),(794,124801549918246),(803,247613398103517356855681761290),(804,14315123789751604543522),(805,963869287847886934),(806,1842008533760098314),(807,15089887040847405711394),(810,16242131067),(811,14647165183078376472610),(812,30226318708691662164000839),(813,14315123807345938333762),(814,3187043),(815,12886392895),(816,1117012562409168989),(817,8043600124601765904416),(818,11031603344631304355874),(820,109409527980130),(821,8486430117692468551751),(822,864795044317896860),(823,133051376951324),(825,113811266068646),(826,396364600662482975),(827,73448811005867911578877978),(828,14647165200672710262850),(829,117654052954134),(830,1094498417932353582),(831,136355079987377),(832,15052993570294320398402),(833,15089887047994768236578),(834,292766964282286097),(835,3187019),(837,127007485984943),(838,977328953398583327),(839,3187027),(840,1058458625931321514),(841,950326599370039346),(842,133605831188693),(843,67128042189049562419845127524220944416),(845,1117025763930816617),(846,16242262139),(847,118761685901462),(848,927827290380312637),(849,1040451374918820039),(850,8966158076141804273692),(854,105565599514718),(870,864776896872423488),(876,3800470679781707800623),(903,120410079993939),(918,1058448728514674833),(922,1058458625931436205),(924,927843786074480655),(928,8929282601297611768013),(931,8966135556498762973388),(932,113259362132049),(935,128657893843040),(936,914274159763382286),(937,73450656270316660762222799),(938,128657222615135),(940,14631419999),(995,1121523314097201318),(997,842269349196734606),(1009,8966158060200966676649),(1027,1094495120471548102),(1028,1008901983707070513),(1029,105564794388529),(1030,53331616153670),(1031,125359158403281),(1032,113813011112078),(1033,1026938926232289433),(1034,8929278094399113904282),(1035,2287612463763440263185),(1036,463924642386993199),(1037,1117019166458323040),(1038,9150621011629736509529),(1039,1058459725644046478),(1040,932357836364963985),(1041,427877702486458385),(1042,102816283074587),(1043,544999333566095415),(1044,481935193277063238),(1045,1094503917638443206),(1046,118761685827727),(1047,118761685909711),(1048,1026940026482163865),(1049,66528238952536),(1050,105565331505215),(1051,4464539943539661078553),(1052,436897547735531551),(1053,6714907602646726852633),(1055,79171347423262),(1056,468430992672481327),(1057,544971292731129894),(1058,9150675058128967376984),(1059,1089990971020722319),(1060,1058466873409683663),(1061,9150625517433353994438),(1062,8412701700842472407194),(1063,1116998273120706712),(1064,8412692695292820635790),(1065,1026937277300465809),(1066,13960339658),(1067,1058448728514674830),(1068,1058448729051619470),(1069,3800308532600855978026),(1070,1094477526137757846),(1071,101167352111254),(1072,74962330076185909991669855),(1073,292768064398024736),(1074,1058439924568932382),(1075,544999333499248727),(1076,15369617503),(1077,927841582420713487),(1078,68915671624569631903293594),(1079,12349530255),(1080,128657491705979),(1081,102266795728959),(1082,1040440377856114857),(1083,8412701699742960402574),(1084,8412701704141141098591),(1085,69823804902812966394978326),(1086,126457662455903),(1087,1058466323385434319),(1088,1116992773347090489),(1089,127558852591791),(1090,1013423728900579470),(1091,1116998270905163831),(1092,1094501717473976503),(1093,292768063794004006),(1094,54408192786748712834834463),(1095,1094498968359354550),(1096,66527366266918),(1097,66527366414392),(1098,102266998014131),(1099,7490080713748104462364),(1100,1044962122311065775),(1101,292766964349403167),(1102,1026926830329102489),(1103,8043465016612944609304),(1104,436899746758787103),(1105,14631485535),(1106,1117021365884239977),(1107,14631256187),(1108,15100272704),(1109,8412728729038447321295),(1110,1040449725382910154),(1111,66527702081584),(1112,1026944424327389391),(1114,14362984543),(1115,7181500496),(1116,824254950418817166),(1117,9150449808318610800688),(1118,127008761258153),(1119,1040432131183337622),(1120,9150593984536427307062),(1121,9150593972441799458873),(1122,2434136759790973803798492227059736),(1123,1026926829993599151),(1124,66528171753532),(1125,133606032556210),(1126,16309330098),(1127,8670811988390934077609),(1128,12215238719),(1129,1062978718233223343),(1130,1094504467595583658),(1131,544971292731105312),(1132,14832607381),(1133,111611974123661),(1134,117659421892654),(1135,15369683039),(1136,102266259095598),(1137,113261375381550),(1138,1044962120432017583),(1139,1040432130981970062),(1140,100617327435806),(1141,7718289470),(1143,12886327359),(1144,136354072559711),(1145,136353267253343),(1146,136353804124255),(1147,292764765326147615),(1148,121508115734677),(1149,8634058125027915120782),(1151,1094498968963571890),(1152,116560246309013),(1153,68915671633582329186009230),(1154,16309330130),(1155,216198623187427342),(1156,1053965466362183771),(1157,8265118739953760731278),(1159,123159933321309),(1160,7181418555),(1161,2398355985748245864473),(1162,123159598211216),(1163,66528171720760),(1164,4464503913093844484121),(1165,127007553347726),(1166,292768064397901853),(1167,1116994424628682904),(1169,486442091372093487),(1170,463901001410535438),(1171,66527702081616),(1172,1116998273120780461),(1173,549505682711003218),(1174,8486484158686758821927),(1175,544999333096251417),(1176,67077994799196),(1177,9150404794861318774800),(1178,103366643761203),(1179,65289669010057027776749704),(1180,59380137844753),(1182,102816753819802),(1183,601675432936124829964601581606),(1184,128101225758776),(1185,136347294523422),(1186,8966135553749580988598),(1187,96218677321873),(1188,9150639008432972570679),(1189,806178421851078678),(1190,292764765259030545),(1191,7181402172),(1192,114363102060686),(1193,549505682710872114),(1194,1008927826727501980),(1195,797172872333721632),(1196,1040432681274695830),(1197,752135226389880854),(1198,1053892345885868062),(1199,569510451012139955425099907114),(1200,1058452027854921882),(1201,544999332492271641),(1202,1026938926433222801),(1203,1058466322848465038),(1204,74961887300244805339791407),(1205,4464404833902042284061),(1206,3578961118363983937561),(1207,8043465016613079097377),(1208,737844302235963931822813184038),(1209,1058448728581857422),(1211,67707852753721205614714937),(1212,864757652734271518),(1213,118211795869846),(1214,4501523521823851372599),(1215,15905456176),(1216,9150404751430273728542),(1217,292766964886405167),(1218,252231819058208793),(1219,4464391319254533922841),(1220,396364600662286361),(1222,8929093429220057890970),(1223,103915594293390),(1224,96218677321870),(1225,1094495670428672202),(1226,58336906516558436010918024),(1227,8043744286519219970071),(1228,1058466323049865370),(1229,1040432681274720431),(1230,544992735355404313),(1231,134698295427128),(1232,102816283074603),(1233,1022384192871030858),(1234,1026944424931451080),(1235,59380608016463),(1236,7181303856),(1237,59380003995708),(1238,1058469622188712090),(1239,8412728729038447386839),(1240,1058469622188753101),(1241,864776894657568827),(1242,66528238952504),(1243,67075511402527),(1244,14430126247),(1245,1026942225639637192),(1248,118761685573782),(1249,118211594494102),(1250,1094477526070509718),(1251,864790646137094288),(1252,1013428127954157718),(1253,1026944424662982860),(1254,1026942225236975816),(1255,118211594543254),(1256,247725470450499606),(1257,8338820139607193862208),(1258,1094477526070542490),(1259,120410617782426),(1260,1099011915513651410),(1261,58034896476639504754671758),(1262,869297544030929050),(1263,539769061058762446553242501160),(1264,43435675607057),(1266,113259898986520),(1267,8486186851289478258712),(1268,869297544366366874),(1269,1094495120471548054),(1270,391843957598208031),(1271,1094498968963555482),(1272,4538191809097435963421),(1273,1058466322915647686),(1274,71032804631087402479902918),(1275,58829979639870),(1276,4538335941879778246681),(1277,436884901741330463),(1278,1094498968359362743),(1279,544992186338041935),(1280,127007620407462),(1281,8634067138824709456076),(1282,599234011523580212577161568458),(1283,833262699832221838),(1284,1117026313419071698),(1285,7181451338),(1286,544992186270679065),(1287,436896997308620825),(1288,9150593984536695742522),(1289,936845490254913676),(1290,1040449725517127830),(1291,66497856833787026402918545),(1292,15637020720),(1293,1099011914909311159),(1294,292764215503224857),(1295,102815746965565),(1296,1053945129088696474),(1297,292764215570333721),(1298,1040450275608510671),(1299,111606940426310),(1300,8006855317922267128010),(1301,53198971783200660266270860),(1302,53332421574688),(1303,463919145969901590),(1304,8966144560948835467414),(1305,436900846807285789),(1307,2028481148842970340628111674376226),(1308,252231819058208790),(1310,6789122479188201341073),(1311,8707655931444491026493),(1312,1117027411990864050),(1313,1013423729169260689),(1314,15571149026),(1315,118211594543306),(1316,66527366496326),(1317,396364601467789343),(1318,124801549918278),(1319,66498483964537087903039633),(1320,53332421574736),(1322,833201669352685616),(1323,391843957598109727),(1324,136355079848121),(1325,1058466873409683661),(1326,1094492919233421465),(1327,1058470170803519662),(1328,1094477526137757862),(1329,463043376393134016744292761661),(1330,109408387129442),(1331,810742502202245148),(1332,101167352135847),(1333,517946396499173398),(1334,74962366992199753001402566),(1336,95667175825457),(1337,120406858768467),(1338,14497276114),(1339,13356171447),(1340,66528171876412),(1341,1058460275534569670),(1343,6510305342),(1344,1094477526137757874),(1345,73450951463264434129682638),(1346,12483256350),(1347,58830449500239),(1348,66800826302568819349110920),(1349,8154420235271450837128),(1351,7674566194725924225164),(1352,8670987648019868377263),(1353,129206576603341),(1354,8670996659067816632520),(1355,6980116557),(1357,6107414559),(1358,1094478076094898346),(1359,136901480038553),(1360,6107357215),(1361,1117026313418997970),(1362,1094478076094881946),(1363,1117015867454570701),(1364,68613513974664914764382374),(1365,436897548205604886),(1366,463924093772226634),(1367,8412557571909225906343),(1368,123709488275666),(1369,134704604553426),(1370,8707921672962785788108),(1371,3948026620722459328591),(1372,436897547735916576),(1373,8634058129426297249993),(1374,124801751146575),(1375,15234588746),(1376,932356735510732854),(1377,851283145185796126),(1378,15089887047995372142626),(1379,4280162597888548659282),(1380,20273181354897824721459966665394978850),(1381,869257956175609886),(1382,3247018815224600059929),(1383,127008023134358),(1384,1040437628540108969),(1385,1022384193407967314),(1386,15905652816),(1387,436900846270414877),(1388,15906472107),(1389,1094503917571113162),(1390,1058470171944542412),(1391,67626945192016),(1392,8634004035095692427324),(1393,66528171843672),(1394,53199119357155448965939336),(1395,9150512902143969075257),(1396,833201669352587296),(1397,113813010702478),(1398,32946327961798488759795746),(1399,1053942376617959478),(1400,1035941169831927838),(1401,120960976576587),(1402,544757697290793403921059741836),(1403,133054732394574),(1405,9150625517433354117320),(1406,66527701893193),(1407,129207314800721),(1408,824258249557745814),(1409,74962366992199753001500882),(1410,1094504467595583690),(1411,71335294236738977607835662),(1412,986391133133455388),(1413,62871706699349633019265160),(1415,1053965470590263392),(1416,133605361385687),(1417,1058466323519676623),(1419,1026942225773822109),(1420,65289853400915678606860424),(1421,35737282363406),(1422,1013428126947156118),(1423,1117017514171064350),(1424,127008761258150),(1425,9150625516330956406934),(1426,1040450275608486038),(1427,1040450824827379878),(1428,833201669352685600),(1429,127008090284182),(1430,133053592027315),(1431,1089973926376063130),(1433,544992186270670873),(1434,129207784677578),(1435,53332488609824),(1436,144296340831194577297604566225009722835010),(1437,118761685852310),(1438,1089973376687325334),(1440,1121521666105204940),(1441,8670987640872774353070),(1442,1121523315976560841),(1443,127008090284215),(1444,2150175604954276549520865016274958),(1445,1121521666105114777),(1446,8929215044004330766538),(1447,8929070911221921120426),(1448,9150625517433354133702),(1450,133606435258599),(1451,1040455773233799366),(1452,58830852202575),(1453,130306826453197),(1454,977334450822316063),(1455,292766964349526048),(1456,127005942538393),(1457,1053962166686457949),(1458,1094478076094898330),(1459,118761685827751),(1460,9150634522432981614804),(1461,128654740144299),(1462,972886933268275348),(1463,129207314809039),(1464,118211460325521),(1465,1067478470241165512),(1466,56826413369817163788238870),(1467,5030515483387007369400132094394520),(1468,127007553347729),(1469,1121514518608273561),(1470,1026942225639629000),(1471,9150634513085857333390),(1472,103916332564659),(1473,114363102470286),(1475,13893181585),(1476,113808983597127),(1477,4538295406734017486879),(1478,127558852665527),(1479,1058448728716075162),(1480,11812593815),(1481,1094503917571096746),(1482,136901411995702),(1483,1026938926433222798),(1485,1026919682966642856),(1486,292768064666337297),(1487,436896997979717657),(1488,102266796204086),(1489,292768064666460192),(1490,549489736101077045),(1491,1026944424931295389),(1492,6862891410292029530143),(1493,1058459725644292241),(1494,292768063861022749),(1495,102816485294234),(1496,986394433816969373),(1498,133605831155925),(1499,8633945525140551712796),(1500,1058449279075868826),(1501,8966176092744169758924),(1502,119861331804371),(1503,109413152407694),(1504,8523422700980582056135),(1505,1094478076094881962),(1506,8670987648019868508330),(1507,1058470170803527855),(1508,819754099772031030),(1509,7674741838959682371724),(1510,9150620990736599302200),(1511,7121294492848293650486),(1512,553996086655254608),(1513,1121529913046163637),(1515,1040428282691272873),(1516,981890284097585215),(1517,11812593834),(1518,66498447071048940483936400),(1519,1067478468093370536),(1520,869296444452053046),(1522,9187446931491174793366),(1524,427877702755090464),(1525,15637250096),(1526,85771571437601),(1527,436900846807556125),(1530,58829241327633),(1531,128107534688406),(1532,1058456974515634224),(1533,97311141617696),(1534,75264635318065311360942248),(1535,1058470169796755610),(1537,15503999119),(1538,14430126223),(1539,896272957272678447),(1540,127008760971415),(1541,4464575989931483717654),(1542,96768768688297),(1543,36574249222369283047620663),(1544,133055739773139),(1545,8486511180284925698087),(1547,6899906536318566621334),(1548,79170139185167),(1549,113259361722383),(1550,57179906637841),(1551,292764765259038751),(1552,62871706577752443885592712),(1553,123158188392481),(1554,136355079921832),(1555,1121530461661241528),(1556,927847080649941007),(1557,8929021365024385925136),(1558,1089970077414260850),(1559,8929093425371431690354),(1560,837768498281513018),(1561,1117021362931589240),(1563,102816149790893),(1564,6899893028269067665438),(1565,58830382293040),(1566,58829979484189),(1567,58829979525149),(1568,1117021365079072888),(1569,8412557569709665771688),(1570,3579091739247462580241),(1571,1116998273120755879),(1572,864790096045736000),(1573,1117026313418776754),(1574,797172872199274527),(1575,1094503917571063974),(1576,8486466149785069477952),(1577,1094503917638443174),(1578,102816753819818),(1579,101716571013289),(1580,121510666354899),(1581,7969898751338826875028),(1582,837765749569536142),(1583,842269349196808334),(1584,833262149740863630),(1585,100617059385486),(1586,869295894763380881),(1587,833266548525547670),(1588,127008761053359),(1589,1040432681274704047),(1590,1053962723422486682),(1591,100617260753046),(1592,981884786002575423),(1593,128657893728352),(1594,7121285486749087408281),(1595,119305132736568),(1596,1117026313418793143),(1597,53199082463666751791022216),(1598,121510666248348),(1599,7969745628951496261768),(1600,1058456975657263213),(1601,1026944424327389329),(1602,8375664084311025746090),(1603,1121521114201645228),(1604,113811198918822),(1605,15704367134),(1606,66527366496294),(1607,96768768680081),(1608,6899893028269067477022),(1609,15704998011),(1610,553996086386753568),(1611,15704481822),(1612,819743103312715800),(1613,990912328639144093),(1614,119853277749278),(1615,1094503917571219657),(1616,99517682008208),(1617,9150620994032718315568),(1618,127008962789574),(1619,601709891897330404602477609114),(1620,1121524412602171542),(1621,118209782366383),(1623,75263159357832243644145800),(1624,684613670324084766),(1625,1117015867252736089),(1626,7896134288640320413774),(1627,8634085116382599127127),(1628,83568856924190),(1629,869298643206905886),(1630,7969961814928219381896),(1631,123705259196440),(1632,129208119345182),(1633,128104850071694),(1634,59378997141521),(1635,3800466176732373311510),(1636,927843781712404495),(1637,986394433817034909),(1638,240186967199484582456379957262),(1639,927841585306673206),(1640,7121262966551994310710),(1641,126458870587488),(1642,65288783476248604570755208),(1643,837768498281513083),(1644,463919145969926223),(1645,35737886384160),(1646,53332220174368),(1647,1117026313418735794),(1650,1053941280395296874),(1651,8670996655768945770638),(1652,16241868923),(1654,927820694585720865),(1655,8671001163217602461900),(1656,1116991675178483832),(1657,1117019716348870822),(1658,129207784317098),(1659,79168125919262),(1660,8707921672960638042284),(1661,1008919575893114961),(1662,114363102257303),(1665,1089988765688963158),(1666,69822771817652971018846264),(1667,436893146467786781),(1669,968375087236792473),(1670,9150679559526753444023),(1671,66498041368780108440174737),(1672,8412701705241055862938),(1673,8412728729038313152669),(1674,119856432111632),(1676,136355684065397),(1678,124806650757288),(1679,8412557571359201657000),(1680,1089984369185931345),(1682,126458467934310),(1683,100066027626524),(1684,927840490828922958),(1685,8486430115490425069607),(1686,129205167063215),(1687,216198623187427345),(1688,102266795712559),(1689,3800466176182080233497),(1690,963853886832238615),(1691,128652525133840),(1692,544755279439118145865691332752),(1694,963870386016215063),(1695,1008885483583037465),(1696,1008905284121591904),(1697,1035926881885814886),(1698,9150620988537844391975),(1699,123155772473377),(1700,1094495120404390089),(1701,355825057190371342),(1702,1058466322848006215),(1703,864774697848676383),(1704,8966176086146227331247),(1705,355810761995763743),(1706,1094498966815842487),(1707,8966176069101918019757),(1708,3800421136337515962385),(1709,7784922363705556197401),(1710,36573806464468972835561497),(1711,4543799557155107853868603515502737),(1712,292759816852725774),(1713,25841073643537),(1714,516143),(1715,864792845160399020),(1716,515041091202301341315915432076),(1717,1035911484024561697),(1719,1099011913835569335),(1721,9150454359204419666040),(1723,96768768680078),(1724,83569393803297),(1725,67706967192906584519057504),(1726,7121271974300937879709),(1727,85772108308513),(1729,941308952808382478),(1730,1094503917571096749),(1731,1116978477548707933),(1732,14942313113000029519938),(1733,463918595676708878),(1734,83572548182049),(1735,73449364836084320577183922),(1736,56826155070416369027842188),(1737,129207784399023),(1738,614091710215439258525422248109),(1739,8634040080387332194393),(1741,73147133381172415805235314),(1742,8670987648569691291822),(1744,1094477526137757847),(1745,58337054090517622958440584),(1746,8043649714780571410522),(1750,8966176086145354850458),(1751,3800425643785433899033),(1752,1117026313419038930),(1755,1094477526070509711),(1756,127007485730897),(1759,136355683197048),(1760,8264843959342521901081),(1762,8966176091094701007063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efa301c4f70f81 0x1ca23e4c72709ee 0x10bc05546038c06 0x1f7c27887288f9b) (w 0x22ce31b8574907b 0x212a476cca516a1 0x1c4a47ec44d0a56 0x16b2486c77909ee)) (q (w 0x2b4c59a492183ea 0x1ad427b86aa9277 0x262e20688b092eb 0x7dc67b84f50d6d) (w 0x1dec27a8712937b 0x26fe2038ad28ef7 0x42438884f70ec1 0x120c4b189e489ef))) (q (q (w 0x116c27b88b50796 0x22d24b1c8f30ba2 0xcfc57d49e394ea 0x2c8251ac869116a) (w 0x294e1ad8a3b96ce 0x278c2068a350692 0xf2c31f886912c6 0x26d443e4963916a)) (q (w 0x17442958963146b 0x190c1e682790c06 0x13dc1e5863f11e6 0x14640798be892c7) (w 0x17441e582d718ee 0x31dc4794a6f84f2 0x215c50e88e294fb 0x22c00a800f13ca)))) (q (q (q (w 0x29f428c80f31656 0xf2c31f88f304f2 0x243451a84f7116a 0x174413c896314de) (w 0x18fc4798643079a 0x238e27b86030796 0x1612097c12f0799 0x18dc1d583b515a6)) (q (w 0x45441b490d8c06 0x243443c808b13ca 0x1034641897503fa 0xf344f185d1080e) (w 0x18fc321851311e6 0x180c43488b50796 0x272a41bc96311c6 0x4bc36448798722))) (q (q (w 0xf2c607827f04f2 0x4be08484f50e22 0x14ac0be839110c1 0x218451484b490c3) (w 0x218641b83cb0c7e 0x21844f9844d1091 0x218641b882f106e 0x42438884f50ec5)) (q (w 0x238e27a87288ec7 0x1dec27a812f0e51 0xd94476412f82e2 0x5c427a82670e4a) (w 0x20dc211848b0a56 0x108e43088df0796 0x108c41b83751409 0x2c24166442390c2))))) (q (q (q (q (w 0x85418e82d305c6 0x4bc13c87290886 0x3cc47a83cd09ea 0x146431f864302e2) (w 0x18ec43087630846 0x5f4422412f8796 0x12044e585350ff2 0x22ca211c3cb08b6)) (q (w 0x1fc2221c5910a3a 0x1fdc68c87f5158e 0x122e203840d1162 0x2b7420685351161) (w 0xada3bdc3f11092 0x14ac31f817d0916 0x4bc1f884230ef6 0x237215bc3cb106e))) (q (q (w 0x16ac4de85530a96 0x238a211c5911352 0x108a245cd030ba2 0x14ac1fc83d906ca) (w 0xadc1e5812f0eaa 0x2bcc563412f906e 0x122c13387d10886 0x99e15b875511ea)) (q (w 0x762211c2790799 0x4be15b8267025e 0x5c427a85b90e51 0x212418284070a36) (w 0x18dc47a848b025e 0x1aaa097c2b7106e 0x4ba133c6b709ea 0x1d92097c3cb0c7e)))) (q (q (q (w 0x426084871109e2 0x155432188270799 0xf2c0be82b7845a 0x174408487591146) (w 0x14ac097883d11e2 0x1644493822c860b 0x13c61c989ca8887 0xadc1e588ad105e)) (q (w 0x1d6445183cb0a97 0x23c42e8810905aa 0xc160978305107a 0xb5445189cb0795) (w 0x5f44df8a248b73 0x1d6441e88a30c6e 0xfc415b812f0b72 0xf2c47885d1060a))) (q (q (w 0x4bc084883d0eb2 0x282a097c3cb0c7e 0x4bc20984b50716 0x280c1a28aa30a36) (w 0xade09784130f92 0xf2c15b88791621 0x4bc20984b5120a 0xc164d18bb4856f)) (q (w 0x2c9a35bc8551169 0xc123bdc63b12b6 0x224c0ec43058c6e 0x94418283490ef6) (w 0x1adc1c58391091a 0x5c41e6859104f2 0x22d409783cb0c86 0x23d43aa876311be)))))) (q (q (q (q (q (w 0xf2c289845b056e 0x99c09386ea860b 0xf2c31d8823123a 0x5c427a851901e6) (w 0xf2c32183cd04f2 0x99a31dc76311ea 0x18ec1ec83f917ea 0x1d541828643079a)) (q (w 0x99e1e582b7116a 0x99a128c2510849 0x278a133c3cb0c7e 0x241442489b11396) (w 0x99c09783cb0826 0x21243a986b6856f 0xadc45a88df06ea 0x99e09783cb04ce))) (q (q (w 0xd84476838b157d 0x224c11642b7915a 0xf3c13f82b7060b 0x4243ac845b0906) (w 0xf2c31f88f10882 0x1d6441782671146 0x22a215bc2671146 0x249c478437584f2)) (q (w 0x2894116863f0b22 0xfc445889cb081e 0xf2c22082b707b2 0x99c45182d50eb2) (w 0x9fc18242b7825e 0x13c41e78305915a 0x23c4084845b0906 0x1d6416a863f056e)))) (q (q (q (w 0x20bc13383cb1146 0xade13387591146 0x22c42dc840f14e9 0x1d6416a82b707e2) (w 0xf2c09782671146 0x190c21188f2825f 0x99e27b83cb0c7e 0x114c20384af1275)) (q (w 0x133c43489cb0c6e 0xade09783cb0ba2 0x174415b835b1469 0x258c133863f11e6) (w 0x133c43486030692 0x99e1e5812f099a 0x99c1e5850d105d 0x15545264267825e))) (q (q (w 0x21f431f88f31546 0xd24403834b06b6 0xf2c26784cd1396 0x99c2098905025e) (w 0x272c27e8348856f 0x99c15b8413120a 0xf2c09784cd099e 0xf2c287812e84cf)) (q (w 0x13d4375426784ce 0x4bc1e584d10df6 0xdd43b142b784ce 0x7621bac3cb04ce) (w 0xf36133848b136a 0x27cc29589410a8d 0x122c1ba83cd06ae 0x237c1a488b51156))))) (q (q (q (q (w 0xf2c09784cd099e 0x18fc47a435784ce 0xd5e13383cb06ae 0xdd61e5850d025d) (w 0x12f44d582e31151 0x4bc1e58591056e 0x76215bc2670eaa 0x2b6c28d834b1492)) (q (w 0xadc1cb8add13e6 0x4bc46f88ab099e 0x23d41ab83cb116a 0x7661e5863f04ce) (w 0x23c425e860f0881 0x99e0ec812f107a 0xb542e8854b0211 0x228c3ac826711e2))) (q (q (w 0x143c0ec883d0796 0xd52133c12f0796 0x116c2418b7d060a 0x228c47881090eb2) (w 0x7641e5812f05aa 0x7644518759105e 0x7643ac88a31576 0x103c51284428213)) (q (w 0x4241ec850b1162 0x1d6409783cb0882 0x228c13388f105aa 0x273459a410983b2) (w 0x20ba15bc6951546 0x7643ac88a306ea 0x114c334822c860b 0xadc207851b0a4a)))) (q (q (q (w 0xc1428583f51162 0xf2c47882670212 0xb543ac88a3025e 0x4261e5863f03b2) (w 0x4be1a284111405 0xf20ecc0f319b5 0x8b6034806f0382 0x201a133c8810641)) (q (w 0x12443c342d59782 0x14e42c243058de6 0x91403d43558a6a 0x18f21abc0ab0162) (w 0x221c3ae43758212 0xf364a787dc8797 0x1aa21e7c0131059 0x1c621f8c10301f2))) (q (q (w 0x23da1fac71d12ba 0x1b4435881fd04ee 0x4a409181270eea 0x424253442381e6) (w 0x1b7469f871e884b 0xc9c3db44419b1a 0x1fa4083879c864f 0x114e08387928887)) (q (w 0x1c72245c1090a0d 0x110c393445388a6 0x1c7407c86fc8923 0x1b4c07a8714894f) (w 0x3fc36340f58dea 0xdb6084836c89e3 0x141227ac96f0f25 0x41c59b44f78212))))))) (q (q (q (q (q (q (w 0x141e13f887a89fb 0x33ba27fc10909fd 0xd0426d450b8a6a 0x424622454b867e) (w 0x180e22987d48b73 0x2a0c29283b90e8d 0x18de28d8a088c1f 0x18ee3db84ab0fd1)) (q (w 0x46a334c2151309 0x1b0208dc1090572 0x241423a44ab8956 0x1ade0848ab688eb) (w 0x1d1e0a5853519bd 0x95a3a9c1f71249 0x342a0aac27d02aa 0x40459b427d8546))) (q (q (w 0x1d661e78a8e8eab 0x13c23b1c6b70fe9 0xa1428244f181f2 0x1f261f187b48ef7) (w 0x1e3c38c81030d69 0x204e1ae88128fe3 0x1e5437f80f90e3d 0xf8c38c42938526)) (q (w 0x209e0478b3a9047 0x1c92416c52514a5 0x89c52048379492 0xc143ba483d9436) (w 0x1b2408586ea860b 0xdd207ac0f509e2 0x17a45a3810b856a 0x144425e811b060a)))) (q (q (q (w 0x42a278c4dd0a1a 0x17a4278852718f2 0x144425e811b060a 0x144426e410b89ba) (w 0x1de45438786860b 0x21162158ab089e3 0x1ab645381090d59 0x742430c9c11389)) (q (w 0xf3c6b48c1b0392 0xecc2c48735031a 0x23bc182867d0776 0xee41d686ad11a6) (w 0x31f426e884509c2 0x42e26e850d0216 0x18f2182c3011745 0x190c08544e191a2))) (q (q (w 0x42e26e863f09ba 0xb3c16682251885 0x19f61138caa89bb 0x692255c5b90955) (w 0xc0431e48458066 0x1c4a43dc10910d3 0x21f63ba877f020e 0x30a43cd89250eb9)) (q (w 0x113e22785fa9147 0x17ee08488690f25 0x135c26c8d1308e9 0x101c31b8a8690d3) (w 0x12f43bc87870d6e 0x4245318ae08c6f 0x12a44128ac89153 0x1cec3f988030f3a))))) (q (q (q (q (w 0xda445484250f5e 0x12f429a85c5174e 0x85a212c109080e 0x1d844548ba7042a) (w 0x12f43dd878f0f86 0x14345298ba6842f 0x85e10b87630953 0xad423a8407084a)) (q (w 0x12f433e85110a1a 0x109223ac4d909ae 0x14d44348889106a 0x12f410b442588ea) (w 0x135c2128aa3080e 0x17a431b86451112 0x26a210bc11b0216 0x282c29086990d06))) (q (q (w 0xe344a783e305be 0x1e1c3c087750efe 0xb7e29e872f0ef2 0x3472212ca870fd1) (w 0x66c2ff8563049e 0xb2c1b3888301aa 0x3562e085c5059a 0x5340b685630a89)) (q (w 0x14d406a82ef05e2 0x16d431f82df14ea 0xd9c44140d5897a 0x35606a85fd05bf) (w 0x15420b0c1610f8d 0x14461b3847582da 0x42c10b811b01aa 0x14861368cda81ab)))) (q (q (q (w 0x1d8436b81191439 0x109231bc7b70f1e 0x14166c880f30a0a 0x1a461184ab0849) (w 0x141425e80b5019e 0x20d400481ff0c6e 0xd9c4448c0508b2 0x12245a0880f0776)) (q (w 0x14d424b8a7508b6 0x18fc06a851b09e2 0x12f408d810b042e 0x12f424e43bb8212) (w 0x101c2e282cd0212 0x146c27885e90776 0x59c2a743bb8236 0xbc468e856306ce))) (q (q (w 0x146c27883bb05de 0xeee08582170236 0x1dfc47081f51875 0x4243bc87870eea) (w 0x12ae1b38b56884b 0x1e544bb8c1f0e3d 0x1e5438f86dd01fe 0x7fc084845b0ef6)) (q (w 0x18fc25e8889106a 0x27f2278c1090912 0x12aa227c227089e 0x3541dd842509e2) (w 0x35608d82170c7e 0x17142bb89a10799 0x17a425e84a90a36 0x1f6443487dd0b22)))))) (q (q (q (q (q (w 0xeee5ec84e8842f 0x17a410b87d51112 0x46c06a87b50efa 0x34c44fb40d58216) (w 0x4243bc878711c2 0x282c28d8510842f 0x10963bc8787071a 0x33c16685c51809)) (q (w 0x81466181870666 0x5b4288854f0ad6 0x33e21282ed06ce 0x1dfc470802d042d) (w 0x22c24f42178212 0x109653a84590862 0x101c25e85e90939 0x4242a58367084a))) (q (q (w 0xb342e2884a893b 0x46c10b82ed093a 0xd1c2a58367084a 0x33c212842b09b6) (w 0x35408586430a96 0x2f6a067c3670236 0x15ac2bb8205031a 0x5b428885450a36)) (q (w 0xb463884e8842f 0x152c3ea82170e96 0x1ed43ee85910c86 0x42406a85e9019e) (w 0x1e1a067c0d50c82 0x35625e87790d6e 0xdd210bc2ab18e9 0x149c63c842581da)))) (q (q (q (w 0x101c2f4811b01aa 0x33c29386951546 0x1a040aa8ac481ab 0x17541ee807d079a) (w 0x18b445b876508ae 0x17a41818c7906ba 0x164439b87d70f4e 0xda43f085550fba)) (q (w 0x344c5d386430f26 0x1f6c3ec8527097a 0x5545ac87d482ab 0x1f743f087db0aaa) (w 0x46c06a87b50efa 0x1c4a06ac0cf0216 0x1de425e877509fa 0x18fc32081558efe))) (q (q (w 0xf7631f80d4879b 0xfd632f8a9b07e9 0xfd4227808f10c1 0x149c08d80d5079a) (w 0x33e06a8641019e 0xf743ea867d0775 0x1df43da85e90c82 0xeee06a811b019e)) (q (w 0x1e4c31f89230fa9 0x1d2c32085910f6a 0x35406787dd0776 0x229c439863c819f) (w 0x2a6a06ac11b0eea 0x1ab408b871301da 0x2f6a1ddc1090236 0x171454843cd83d2))))) (q (q (q (q (w 0xf760d082cb14ea 0x2ffc16885c514e9 0x142c4e583dd01b6 0x33c0d0810b09b2) (w 0xee41d688d281b7 0xfd6215862487bb 0x36c1ee844f89b6 0xdd224ec3bb019e)) (q (w 0x24fa254c49d106a 0x13c60ab84ab84f2 0x12a6321860b0951 0x14166898827174d) (w 0x42c25482270e8e 0x182c1ba44a98776 0x1382288c8350a17 0x127624e860b0212))) (q (q (w 0x127c0b18a5d1a39 0x1cd40478861138a 0xfd426d883d075a 0x35ba24fc0cf0a96) (w 0x1272270c42b086e 0xeee1dd84a9093e 0x42406a449d8c7e 0x3541ee851081ab)) (q (w 0x127406783f509b6 0x55206ac3bb0c82 0x21720aac49d0236 0x55439a8c87011e) (w 0x136c1dc83ad0b0a 0x33c24e83bb07ea 0x3561dd864101aa 0x1f6c0ab85550955)))) (q (q (q (w 0x2e9c06d882d0e96 0x1f64067810b1a26 0x1d943c9811b0efa 0x1c7206dc0d50fc2) (w 0x1d2c0c681570322 0xee41d683dd0b12 0x183c3ed83f509b6 0x1ed40678bd901b6)) (q (w 0x3543b2811b0efa 0xf74420874a81b7 0xfd42aa851b09b6 0x152c30782b70fb6) (w 0x33c3f080db0c86 0x1d9408d877d0fb2 0x55631f80db81aa 0x114c491862116bd))) (q (q (w 0x1d2c2fd879303ea 0x1f54227877d07ba 0x46c3da80cf02aa 0x190406d415581aa) (w 0x1f6428240db82aa 0x9f427a8b3682ab 0x1f5411384bd093e 0x36c08581550f6a)) (q (w 0xb406a811b0efa 0x1f5426d83dd0e96 0x1df406d84e102aa 0x46c08580cf01aa) (w 0x4142dc40cf8212 0x36e0fe88f681ab 0x42e375810f0d55 0x1caa08dc3cd0641)))))))) (q (q (q (q (q (q (q (w 0x1c420aac7ed020e 0x1d9213ec767020e 0x42408b42b795de 0x42e1f8810a822f) (w 0x14221dcc1090889 0x42428143bb8212 0xfc60848448879b 0x111a1fac1090895)) (q (w 0x42425644458212 0xf1608483c4888f 0xf0a1e3c109078d 0x4241e443c38212) (w 0x112608488ea8793 0x2b5a225c10909bd 0x42459c444f8212 0x7fe08481fe893b))) (q (q (w 0x2fba17ec10905f9 0x424488449f8212 0x12b608486768953 0x128a0fcc10903f1) (w 0x42401644a38212 0x136e0848a32805b 0xd4a26fc1090cf5 0x42409243538212)) (q (w 0x98400781e68213 0x13860078c62824b 0x1c4227ac1e303fd 0xee2128cd3d04a2) (w 0x20c1f84503880e 0x14260f281fe8a0b 0x1ecc3b089ed0e31 0x15161c583c48a23)))) (q (q (q (w 0x16c42d781b50abd 0x152e1ec88a0836b 0x211a2bbc3911159 0x12f424545b9801e) (w 0x183e0fe889a8bf7 0x20a2312c63f0fd5 0x11c4340462d8696 0xaf43c4446b88d6)) (q (w 0x7a463581fe857b 0xc7c182831d04da 0x18de0fa875688e3 0x5fc2d288cf0a55) (w 0x2564135884f1a3e 0xea42d745a582d6 0x1a7a1d4c3e90916 0xf6424543e9811e))) (q (q (w 0xffe1d583fe8c7b 0xeea33bc0c110d9 0x1cc323467b87b2 0x5dc2af4073884e) (w 0x109e22d83ba82ef 0x20122afc1070e51 0x265461646478c82 0x19f617a82f301ae)) (q (w 0x19c632820d1859 0x26e04d809d00ea 0x2cc34ac2a51859 0x3bc407820b041a) (w 0x1fdc04d806900ce 0x1cbe27487c08d5b 0x1d1e25083d50caa 0x8bc12784330bc1))))) (q (q (q (q (w 0x2cc3a387df0182 0x18461682a5195e 0x19f439482a7041a 0x1c2406880350066) (w 0x1a5615586948867 0x1ab401984330666 0x22400480170cfa 0x1b0c373879f001e)) (q (w 0x29443ef44338e12 0xdf424c8429096e 0xf64059845b1696 0x1fdc004808b00de) (w 0xccc06e80e309f2 0x38e0198695006a 0x15b43e080491691 0x8bc4c6884510a2))) (q (q (w 0x1f441bc85e1049e 0x116c21888310692 0x32bc66a802d1a1e 0x30b4187807505e6) (w 0x824106805d0eae 0xd434a80e303d2 0x1c2439487f70066 0x30b41068a2a805b)) (q (w 0x26c07282f505e6 0x10cc0078709005a 0x41407d86e70d86 0x1e7c07987290202) (w 0x33a41ba402d8abe 0xa6c11582cd0137 0x51c17a8c650646 0xd241f9872e81c7)))) (q (q (q (w 0x1c4183837d19d2 0x85c01387890162 0x1dc03a8c2d041a 0x8be07186950fee) (w 0x2a407280271b35 0x3960718695045e 0x37410dc21b1859 0x30b2117c69500ea)) (q (w 0x2a4013805d1afa 0x38c34a80e5045e 0x41407d86c30e12 0x157c3cf80f30e52) (w 0x17405440e3805a 0x17606b80d10666 0x19543e082a709d1 0x2c5c5be83d30212))) (q (q (w 0x1904104805900c6 0x30b4179833301de 0x2a405680270052 0x86a02cc6950fee) (w 0x17402c80d300ea 0x1a6c2f940598d2a 0x443e8854f08c2 0x1c461283cf0026)) (q (w 0x9b405080a500ce 0x203c038405d900a 0x19541ba40638156 0x18c0148b1701a3) (w 0x1904191805d01de 0x82c01982f518ca 0x1c243fb80590282 0x3cc08280fb0d86)))))) (q (q (q (q (q (w 0x38c016855f0f3e 0x404394402d8e52 0x3ba016c02d0dce 0x190c3f5405980c2) (w 0x1ca2071c02d00bb 0xdd2072c6c30206 0x134432a81098606 0x1e7c39480f90e12)) (q (w 0x86e01687eb01c6 0x8be34e87410ca9 0x8bc07181090f3d 0x86c28c848d0906) (w 0xb43f587f701e6 0x1e24674836c849f 0x309214dcab50182 0xa6c294854f030e))) (q (q (w 0x2cc0558015002e 0x2ca14dc077003a 0x39c169805f14aa 0xa9e03b879f01d2) (w 0x16840cb81c701dd 0x1dc153829b07e7 0x3e44d487091002 0x320c1fc87290606)) (q (w 0x93c1ec851307f6 0x18fc071879f01e6 0xb43f587f70436 0x22dc0ac869a849f) (w 0x1dc1f9829b1002 0xfe439480f90e12 0xf6428983fb1906 0x7d40ff863f01e6)))) (q (q (q (w 0x7a4071879f0626 0x86c01687eb049e 0x5643fe429b8fee 0xa6c28c845b1126) (w 0x7a431f880501e6 0x86c0fa81ff0632 0x93c189802d0fd6 0x1c214dc0e30f3e)) (q (w 0xd4051c0e70146 0x281a153c519091a 0x2cc1218c2d00ae 0x39c074805f0066) (w 0xa9c2898c8300ee 0xa6c39480f90e12 0x7a418981f503fe 0x1fac07987f7049e))) (q (q (w 0x86c071879f005a 0xb6071879f01ca 0xb437380ff0e51 0x2242016c0e30f3e) (w 0x2c1c400405782ae 0x163c187838b0ae2 0x38e1e285af09de 0x27ca072c2e30609)) (q (w 0x128a073c37d06f2 0x116c33d421b9aca 0xa6e6b28594849f 0xf0431c80f106a5) (w 0xfc1e440f187ea 0x12840788714854f 0x240a078c3510ada 0x1e6a189cd6f048e))))) (q (q (q (q (w 0x9ac00b88931a0a 0x32ac3d0879108ce 0x22e44818d1f052e 0x23bc32f87990f96) (w 0x1dd419186d304da 0x16cc3d04353860e 0x240c3cd865f052e 0x23bc18387750f32)) (q (w 0xfce0218d8a86f3 0xa5c48143fb8d66 0x1e641bc84670f42 0x197c47783070eea) (w 0xfc21bcc3230da6 0x23ec1eb443188ce 0x126616488148867 0x23ba078c40901e1))) (q (q (w 0x274a204c65f02d2 0x215c3ce852b01e2 0xc1c3ba800f002e 0x23c3c8879f11de) (w 0xc1c3ba84ed0812 0x102413440f18cbe 0x3c632f80f10813 0x1382204c4090cbd)) (q (w 0x5a400788570932 0x1dd4477865f0782 0x10c43d044a1860e 0x5a425082628863) (w 0x1e4c20484ed011e 0x23bc183877501e2 0xe2c4af40f18cbe 0x5c0c683d70aa2)))) (q (q (q (w 0x18e40b48c8900a6 0x1e743cf80f10f1e 0x23bc32f84ed0a56 0x1382078c3070eea) (w 0xc1c3ba80f10342 0x23bc42f865f11de 0x31bc47740f18cbe 0x4c47244098cbe)) (q (w 0x12862d289031952 0x1c5431f8a0f0f29 0x10c407883230da6 0x3c419186d30102) (w 0xde4029859f0e2a 0x197c078825b11de 0x88412d84a1087e 0x3c41918409044e))) (q (q (w 0xc1c3ba88ef0cbe 0x9b448b43238f32 0x240a1bcc7a101e2 0x3c4204822104b6) (w 0xc1c3ba88ef0cbe 0x1804078425b8f32 0x96c1e7845b06f2 0x89c3cf83230f22)) (q (w 0x197c18387750812 0x96c27088ee84b7 0x3c12d43238cbe 0x5fc1a9821286f3) (w 0xc8c0cd837903ca 0x97c47783070eea 0x3c6078865f04b6 0xf1212dc34b07e9))))))) (q (q (q (q (q (q (w 0x5ac2a8425f87ce 0xd4e10e89ec8647 0x7fa1bcc34b1311 0xaa40a6440983a6) (w 0x4d40564431855e 0xf2e44083ca8943 0xf1212fc25f0d65 0x1ec05540438086)) (q (w 0x157e1ec83c48947 0x3c2223c0bf088d 0x3fc51145718606 0x46e0d0811a8b2b) (w 0x1e3a2b3c1830acd 0x17ac19045a595ce 0x178607c86f88b67 0x4ca2f5c57106e9))) (q (q (w 0x1ba099c72d044a 0x293a32fc04d003a 0x16a41dd467d89b2 0x226a2d4c5f30642) (w 0xdf425146958d2e 0xbb416744a38682 0x50c0a3820e8d2f 0x1ab61f6848a8d37)) (q (w 0x1cbe0cd820117b5 0xa6a3a0c60906e9 0x7dc1ba85af0ae6 0x1d2e0fa85948e8f) (w 0xc523b1c16d1911 0x6941654315962e 0xc1c15a875a8ef7 0x1df6524879a856b)))) (q (q (q (w 0x1f1e22e845f0d01 0x45a3efc5230a7d 0x1ff62b881178c82 0x239a40ac103063d) (w 0x129c3c948259806 0x1c1c07c879c894f 0x20a62468518904f 0x20b63c582790ee9)) (q (w 0x20d62b883210e29 0x13c1fc8bcb07a9 0xf241ec48d0762 0x1a41ac81c1174e) (w 0xfe4027801d07aa 0xfe441e8519075a 0x20f41fc8854907b 0x1e8407c870a907b))) (q (q (w 0x211e6a787949083 0x1412427c03f1249 0x15d43d7450588ce 0x1d4a42ec3370676) (w 0x107420548618082 0x13da205c3f107ea 0x101c12d486988c2 0xfd212dc4b507ae)) (q (w 0xc34098486d810e 0x1241f180e290e7 0x22a64bf858481c7 0x2ba459c3ab1615) (w 0x7d42d748b5804a 0x23460798cdc919f 0xf1246ec3971021 0xe2c64048df894a))))) (q (q (q (q (w 0x78c0bc885691c3 0x9dc12948e38342 0x23be13b898491d7 0x2a405683851375) (w 0xe161ec891a815b 0x337202cc06500b1 0x7d4284406588b6 0x4ac038450983d2)) (q (w 0x12e44aa84ba91e3 0xc0e181831e91e7 0x40437148f583fa 0x211a47dc7250fce) (w 0xa1436e871f01fe 0x13dc5398444908f 0x24360fa89a8920b 0x2bda488c6070dcd))) (q (q (w 0x259c488846319ba 0x5c414283750d3a 0x97443782270c82 0x359400b808f0112) (w 0x1fac6b28448922f 0x32da48bc917044e 0x31cc14289051352 0x126467e83d90b5e)) (q (w 0x5c427081e90592 0x15c40ff88570362 0x1f41138917022e 0x22412e886f04c2) (w 0x19542f5425d811e 0xa161ec8b9e84c3 0x45c113825d04c1 0x322c2d6425d8c7e)))) (q (q (q (w 0xf61d8803c84c3 0xdd41d8c30101e1 0x6562c981948933 0x1c922c9cc9d0e3d) (w 0x1d2467d49178092 0xffe1bf83fe8e93 0x1e6c39286850d7d 0x161e0d085868d0b)) (q (w 0x5da493c60d0f09 0x1d9a1b8c5ad06e2 0x89c1f545ad8c7e 0x5ec49e814c9277) (w 0x250633d83d4927f 0x2a524aac87306e9 0x3b24adc8b11706 0x25761ba80ed8ffa))) (q (q (w 0x257e1eb83ab07a9 0x202640489070e3d 0x271212ec25d04d1 0xeea4b1c019002e) (w 0x25d60b8896f88c2 0x153c50085ff0ad5 0x149c6aa487590ea 0x321c322497789da)) (q (w 0x2a7416880c505e2 0x25dc4b383eb0b06 0x3c1ea83d710ea 0x13b41138015011e) (w 0xbc4062497f92c6 0xb4462a89899a3a 0x58c2768583153a 0x89c135801112ce)))))) (q (q (q (q (q (w 0xf5c4bb8d5512c6 0x25fc135801102de 0x25fe4b184ed044e 0x89c13581631311) (w 0x7fc0e4831a9313 0x7fc0e486851176 0x3154169898909c2 0x14942c18a9d05a2)) (q (w 0x9b44b1822712ce 0x5bc43a468589da 0x22141ec868512ee 0x258c11383d507ae) (w 0x13b44bf8d550c7e 0x21d60088db68d0b 0x154c2ff899d0f85 0x9b46aa85270a9e))) (q (q (w 0x7fa3d9c6d70f66 0x3fc3d9885719b6 0x22404786d70e32 0x9b44b180ed138a) (w 0x45c3c7887509da 0x31540c6888a8f67 0x34a427d8d949177 0x7d413680ed1176)) (q (w 0x1be227dc1170f1e 0x32d424f8d5705e2 0xa8c3db8d2916ce 0x13ec31f82970c02) (w 0x53c3c784ed12c6 0x5bc0b481ff02c6 0x45c43a86850f66 0x26d43e1449f81da)))) (q (q (q (w 0x149c2e485cf0bee 0x1ecc0b787bd093e 0x13b413688750d0a 0x127e113811701da) (w 0x6e449f8d1d1195 0x90c0bd822713aa 0x89c132826b16ca 0xa8c5a588b489f7)) (q (w 0x1a1625e88688bef 0x140a12ec25d04c5 0xa8412e47b386a2 0x2b34393416382c6) (w 0x101c44481711b2e 0x1b9450d8d6f0a4e 0xa5c14a82471006 0x222634e86391502))) (q (q (w 0x1e7245ac2c71441 0x13b413689f11b1e 0xb4c06087070e4e 0x17a434e88b513aa) (w 0x22ee276869c916b 0x31840ef81bf19c9 0xb1c45d887502d2 0x77e45a88890d3a)) (q (w 0x1c9c3ce89130dc9 0x33941368299053e 0x13ec4ea819b1b42 0x18e416988b503be) (w 0xc4a0efc8890d3a 0x365c39388751ab6 0x32ac40186e50f9e 0x33940ae82a1053e))))) (q (q (q (q (w 0x1fd431c819b1502 0x1a740ef8a9d1112 0x30448e87068533 0x18e43ce80ff0bd2) (w 0x22408b86e504da 0xb1e34e8b650e4e 0x53c0c68191093d 0x7fc54e82c7138a)) (q (w 0x1a740ef86390532 0x182434e84ed0e4e 0x77e29c8bde8323 0x1e720c8c1911925) (w 0x111214cc7750c2a 0xaac19942c788b6 0x3dc3594313841a 0x3de08586f50e2a))) (q (q (w 0x3392085c9090fa9 0x1fa227dc2050c12 0x325c304870701f6 0x17a416680c11113) (w 0x222245ac6431926 0x324c32188b505da 0x149c10381589113 0x1b0431f8cdf1442)) (q (w 0x339464b84430206 0x1a7406082ef05e2 0x18243ce85e91926 0x3e464b48b59112) (w 0x18243ce88b50e0e 0x182422148b59112 0xc4e09583128887 0x19f242dc30b10b5)))) (q (q (q (w 0xcfc409467d824e 0x20f6096883c9027 0x742180c3011115 0xc3c0ea488b861e) (w 0x232e18682569177 0x128a187c30f102d 0xb2409243818702 0x128e1f38cc4824b)) (q (w 0x204a40bc60712a5 0x40c06d43438686 0x86e080821a81b7 0xdd22fbc0890bed) (w 0x22d4166481381e2 0x182441348b59926 0x17a464b88b50182 0x2c42413cc931112))) (q (q (w 0x122458848898906 0x7fc0ac86c0916b 0x7a431c81f503fa 0x7fc029825a9213) (w 0xfd41a887bf03ea 0x173420384b30962 0x21c48485270ff6 0x9e440188b502e2)) (q (w 0xbfc372831f063a 0x1e74383876f05c6 0x209c0c8869d0c72 0x18242f48c930182) (w 0x1fa217fc64104b7 0x200c23084b18c86 0x12c626d84b09213 0x182438382ff1212))))))))) (q (q (q (q (q (q (q (q (w 0x96c2f480c1104e 0x18243b742ff9926 0x324c0ac8a209213 0x247602481fe9227) (w 0x24fe64982ff1441 0xc3a4a9ca211925 0x73449f430f83e6 0x200c4b58706927f)) (q (w 0x1a7431c8bd305de 0x183c3ce496b8c12 0x324c17f82cd05a6 0x244a307c609104e) (w 0xb341698827189a 0x1b043ce8c9305fe 0x35da489c6090c1e 0x33924bbc04d040e))) (q (q (w 0x244c293897712d6 0x209c3ce860f0d82 0xb4416681b90c12 0x324c0c8890905fe) (w 0x6e631c893f03fe 0x35da307c35110d9 0x1904401491380a6 0x136c4b5c461127f)) (q (w 0x1c1c32187e912ef 0xbfc30481b913d2 0x7920dccc93104e 0x301458882df0cfe) (w 0x149c209864102da 0x254c34e85e911fe 0x2c4422d84b085ff 0x209c17f80c10e0e)))) (q (q (q (w 0x6e40b885e91926 0x221c2f842ff8d3a 0x116c4188b411006 0x275c25b843705aa) (w 0x233448482ff04b6 0x172c2e788ff0a4e 0x6e40b885e90826 0x6e6304869d0322)) (q (w 0x325a12dc6091005 0x183c3e141b98372 0x60c0298b7e85ff 0x10de1b288830d16) (w 0x1c42258c0cb00f5 0x33743b345f192f2 0x1a2e203886c8c1f 0x5c2413cb790d5d))) (q (q (w 0x4d405848879622 0x254e2098ace919b 0x2dc2065c0cb015d 0x2dcc1e9497990a6) (w 0x18341ba48119022 0x262657883b892ff 0x6460c8822710e1 0x1cac3928af11121)) (q (w 0x229c1ba471b8e36 0x1dfc27f87d4931b 0x2686306877e932b 0x26ae3c98a2d0f29) (w 0x1dfa4ddc4631571 0x370436e428d851a 0x168455a49bd9afe 0x78e67a81e2937f))))) (q (q (q (q (w 0x222a4e0c60b0ec9 0x2f6a4e6c1c91836 0x182c3c949d3833a 0x15fe0bc857e93c7) (w 0x232a4f2cb370f1d 0x27c60ab89e980fe 0x1caa0aac1550f41 0x20b43ad45f18be2)) (q (w 0x1f0c66e87ec905b 0x280e0fe86aa93ef 0x109638e860b0849 0x1c542b885f10641) (w 0x16240c6888a940b 0xafe15f871e940f 0x1bca504c60b0fa9 0x24b2507c2d705c6))) (q (q (w 0x182c38e4a218c16 0x28ae06380e89453 0x28ce25c8c110975 0xe5c45888ab1325) (w 0x77c2c6499393e6 0x182440941df8b0a 0x6442b48138f3a 0x290648a8414946b)) (q (w 0x293e3b680870e49 0x29463ba86110f3d 0x1e0a529c66b0771 0x1b8a52ac7d90c2e) (w 0x3364222876d0106 0x1e5408786ba8107 0x1b42087c1110dfe 0x14fc49341118c1a)))) (q (q (q (w 0x2976649851b0a4a 0x1e3a146c60d0519 0x12144034a6387c6 0xd2c415866b02e2) (w 0x29be64988a719d2 0x2a12539c60d0ef1 0x12f43ba8b37020e 0x190431f89a10c1a)) (q (w 0x308c4504a7d94e6 0x2a1442a8b8707b2 0x268453e83970c82 0x324c45384bd0c7e) (w 0x2c5c06188f294fb 0x23ce1cb8b350a6a 0x229c47983b31525 0x2682479ca7d1926))) (q (q (w 0x1dd2540ca73166e 0x1bcc54081130c82 0x23cc3068783162e 0x29f445384bd1342) (w 0x19ac40381708227 0x44a3c1c8a70696 0x52466b41138c7e 0x2e82479c14b028a)) (q (w 0x1ac253ec2a31716 0x18343ba86f318ca 0x268407d8107020a 0xefc01c80c29503) (w 0x29f45408c9507b2 0x12d4203859b1342 0x324c1ca81130972 0x5c422d8a85114e)))))) (q (q (q (q (q (w 0x23cc5a584950912 0x29f666c8a72892b 0xf5c540c34b0771 0x12d42038a5300a6) (w 0xa3c4538113072a 0x335c0b88c9319d2 0x249c5498a7c851f 0xe540b881a31726)) (q (w 0x101c67488a71926 0x44c6498395096a 0x16246494a7d914e 0x29f41da81a38346) (w 0x122422d8495051e 0x324c4798b4b072a 0x19044ed428f914e 0x14c41083d70032))) (q (q (w 0x44c25a840714a6 0x68c6748b050286 0x229c1ca8147076a 0x154c52e41a39926) (w 0x101c66c8926876b 0x44c6498395096a 0x2d5224aca73114e 0x5c467484950bfa)) (q (w 0x23cc5a5845b0912 0xa3c0d188551926 0x12245a58171072a 0x116c4798c93114e) (w 0xa3e2038a528347 0xa3422d8cdd14e5 0x68c31f86411342 0x39c589849a892b)))) (q (q (q (w 0x324c453863f092a 0x1ac20d1c43f0346 0xe545a044958c1a 0x33a40d1817108da) (w 0x23cc64988a70226 0x126e55689a08347 0x9601284b10161 0x2c440b8863f0935)) (q (w 0x14944938a730716 0x324c67481a3072e 0xa344dd449b914e 0x20344d0428d8222) (w 0xe5c539838b0c7e 0x29ca258c8a71926 0x229c6498397051a 0xa8c012428d9342))) (q (q (w 0x29ba012c5f70112 0x2c440b8866b0ac2 0x158667488a70346 0x18fc4d083e30519) (w 0xd242ee8117004a 0x126c29985c7111e 0x68c588817111e6 0xe5c539839519d2)) (q (w 0x229c08984b71926 0xd242b084b0804b 0xe5467480250822 0x229c649839711e6) (w 0x9428184b4804b 0x2c440b889a108c6 0x33a408988a70346 0x1834379428d8222))))) (q (q (q (q (w 0xa3631f828c8937 0x149456d84751685 0x214c22083ba88eb 0x11d43c189f307b2) (w 0x9447984b50822 0x18fc4d084630696 0x68c5888171051a 0x33a408988a71926)) (q (w 0x163c503428d8222 0x7fc542893903ee 0xfc258c053092a 0x1e0c4f983d710a6) (w 0x268425a841108ea 0x23cc31c834b0c7e 0x44c4538c930346 0x2682281c02519d2))) (q (q (w 0x264c429803f0962 0x229c31c89f307ae 0x2a12258cc9311e6 0x17141358ba110da) (w 0x6400b88110b0a 0x140c0b888f30026 0x68c58884b1080e 0x229c25a84111926)) (q (w 0x158667480250226 0x335c2ee823f0b91 0xa1c0068017015e 0x361423a8a5f0862) (w 0x23cc6498ce90a4a 0x11d6012828d0346 0x335c2b485dd0c09 0x2c22b4c1a319d2)))) (q (q (q (w 0x30c1fa807d0196 0x10c419f85690046 0x23cc2c281bd15b2 0x324c0d18b1102e2) (w 0x12e4281828d19d2 0x44c01284b5080e 0x1812065c475114e 0x170428181a3076a)) (q (w 0x229c0898025096a 0x1b640ff41bd99d2 0xa8c2188ba1033a 0x18e4065851b037a) (w 0x68c588817111e6 0x229c1468ce91926 0x11d4493856114e6 0xe9419b849c8197))) (q (q (w 0x168c5ed43b58786 0x335c5d086d903fe 0x18e40de82a90546 0x324c0d18b1102e2) (w 0x249c2b08a73051a 0x229c012851b08ea 0xf8c56a41bd99d2 0x18144d085530b12)) (q (w 0x17040de82af0c7e 0xa340d18c9319d2 0x229c0898025096a 0x32c2c6856114e6) (w 0x130a012c0251926 0x32e27b83bb07be 0x44e364828b0e55 0x68e22d8461110d))))))) (q (q (q (q (q (q (w 0x6f610182070b79 0xcac189428d9922 0xbb46bf42a98c86 0xdd21efc71f108e) (w 0xbbc14644318262 0xf7e1ef864301ea 0x9fc12b80951125 0x4c40a781690e22)) (q (w 0x13431f872b03ca 0x1caa23ac7250d92 0x32e4320826d1126 0x1c7c4238d790666) (w 0x1c941ef80f308ea 0x1a741ba447582b2 0x6f40988225093b 0x6e4218447588ea))) (q (q (w 0x53c475447588ea 0x854110872d0e22 0x8240de82cb0e2a 0x73423a88651a5a) (w 0xf7c36482b90262 0xccc1528c3887bf 0xba417585bc88eb 0xaa610482a908ea)) (q (w 0x1443e5803d00d9 0x56a01ec3f91486 0x4bc394863f1286 0x320c1fe8727134a) (w 0x30f438e44758e46 0xaa438a82e308ea 0x1bac32f8d2d0e4e 0xf7c1548293007a)))) (q (q (q (w 0x50c146403d81e6 0x17242ab82ca851b 0x173c4a18729044a 0x325c645863f0c5e) (w 0xaa438a82e30e4e 0x16ec31f894288eb 0x85411287290c0e 0x219418482cb0a36)) (q (w 0x80c15c81cd08ea 0x17c418d4475837a 0x4c40eb863f0b4e 0x4c616981e90e2a) (w 0x134293816d03cd 0x18bc4a187290b92 0xaa40988c970c7e 0x322c125823d05a6))) (q (q (w 0x540544131837a 0x90c098872d003a 0xf40de84750492 0xf7c15486eb0526) (w 0x4cc67a403d81e6 0x219469681bd0596 0x10c2098c2b9039a 0x2b0c0988133992e)) (q (w 0x2b92098c03d051a 0x306c1e341bd803a 0x8f62aa854283af 0x92e05882450155) (w 0x1f82146c27f13d9 0xdd2154c7db13fe 0x40c35743df804a 0x40c35c44318eba))))) (q (q (q (q (w 0x29b42cf44758f26 0x2bc441b45038696 0x3e42f845578e56 0x119c36445618bda) (w 0x196429f45698e56 0x1bc408b86f48b13 0x2a722e0c27f0516 0x1b1a0e2c1c50376)) (q (w 0x8940dc45c18b82 0x188c34a45dd8d3a 0x11f422a45f79b12 0x327c51d462f881e) (w 0x10ca1adc52506b6 0x39c1a446598032 0xdcc039465f9626 0xdce2da85b880e7))) (q (q (w 0xf222dcc4610889 0x142c3c9469598a2 0x93c4f9478381e2 0x4d42088356849f) (w 0x9425e839b1092 0x12643d086d30916 0x1e441dd846108c6 0x7fc1ec824f100e)) (q (w 0x14c02789f30f2a 0x1e6407883971326 0x1e0c0098007001e 0x116c4038790849f) (w 0xfc53183bb09e6 0x313c3c1878f0f36 0x1f6e12780110026 0xfc25d838b0d29)))) (q (q (q (w 0x134406146958b3a 0xe2c3ae84b5138a 0x101c34a8d4b0cea 0x44007803f19b2) (w 0x16743c887150f36 0x19743ef46958f2a 0x26941c4865b0aa6 0x12d41ec83a306de)) (q (w 0x10746a5838b09e6 0x15b42da803f080e 0x1c3c687970f32 0x1e543cd87910e2a) (w 0x167c3ed869508b6 0x1e0c127878f0b3a 0xdbe0088013189e 0x1dd434ac0f112fd))) (q (q (w 0x1d743efc9c50fb7 0x93c2cf836f10da 0x16743c88715001e 0x440098c4f0f06) (w 0x3d42498356849f 0x1e6426684d1134a 0x360c28c436f81e6 0x12343d989b09023)) (q (w 0x116c1f880810da6 0x1e3c2cf836f1022 0x1e4438a87991326 0xdbe0798c4f0f36) (w 0x21c1f8850109e5 0x1e3c2cf87df0eba 0xdbc3ca8c23009e 0x1e0c2ce8791049e)))))) (q (q (q (q (q (w 0x4c627879b0e2a 0xfc0078011000e 0xdbe1748aa4849f 0x1c42280c2e91785) (w 0x17f447644318862 0x7463f45478a8e 0x1ade25f86b68fbf 0x211a408c24901d5)) (q (w 0xa641b64821822e 0x20de58b88488533 0x30a14cc2990ee9 0xd046738411106e) (w 0x221e08b87da906f 0x342192c32512b9 0x23ae1e080ed093e 0x1e7a42cc05310b1))) (q (q (w 0xf04076849f0892 0x127a443c117110e 0x127c24e49398782 0x25fe34e895c9287) (w 0x21661e0849f10b2 0x250e1e080ed1285 0x26ee076849903fd 0x63418786070d85)) (q (w 0xc3e0ff85290b1a 0x3c4378ca914b1 0xd945c68a0112ce 0x276e1cb885502de) (w 0xe5c076830f1375 0xc3c2248728861f 0x3b442c894313b6 0xf0424f8887022e)))) (q (q (q (w 0x5c60b858c861f 0x259c51985290032 0xf0424f839713b6 0xc3e1878943009e) (w 0x25722c6c4610771 0xc3c47548598caa 0x11d623a871c861f 0x347a0c8c1910ca9)) (q (w 0x14dc134826b030e 0x1ba407f872a910f 0x236c0cb858491d7 0xecc1d68854832f) (w 0x161607683de875b 0x3c4a84943861e 0x3b449c83de92a3 0xd241f686bc87bf))) (q (q (w 0x21541ef83d10722 0x1214047897b07b2 0x116c1dd894307d2 0x28fa1e8c94307d2) (w 0xf7e190831d03d2 0x12164a1860107d1 0x2502300c08f12c9 0x14dc302845b14ee)) (q (w 0xf44242804f0a76 0x12143008942890b 0x1f9430043d187a2 0x242a1e8c63f07a2) (w 0xf4431f83e906c6 0xf440088be487a3 0xf464a1808f06c6 0xf444108b7b1285))))) (q (q (q (q (w 0x89c64943d18c7e 0x21421f4c69d0372 0x23c4e74485809e 0x10644fa86448c03) (w 0xd8c4e7897b093e 0x45c1e0830f011e 0x245425846bd87a2 0x33a402780131326)) (q (w 0x12c64538b6f072e 0xf44258895b0c89 0x12c61f486bd022e 0x12c4208857d0c89) (w 0x45c35e8ce9114e 0x29521e8c3e907a2 0xd541cb86551436 0xfa41e885350a76))) (q (q (w 0xf4630586da86ab 0x1e6439180f90e05 0x7441e806e8963 0x158235ec3f9009e) (w 0xa4c31f826d09da 0x7fc0f48c369043 0xc7466d8321141e 0x24e632085709217)) (q (w 0x181c43d816903fd 0x190437a82270e12 0x974534893904ba 0x7fc5fd81b09283) (w 0x250437982930aba 0x24e432086f50c7e 0x15761ea86f88363 0x11ee5c7847b1771)))) (q (q (q (w 0x104c4a0c4490e11 0x1b1c08c8a2d0dfa 0x18fc37f845b0912 0x250e49c86410dea) (w 0x7a40fa8b9103fd 0x22c36382770642 0x190437a84570526 0x18fc0d886f11272)) (q (w 0x50c1268bfc92b7 0x1b1a4bdc42f00f6 0x14244bd80af12da 0x6400b835d001a) (w 0x24e432086f512b6 0x250c1e781b10de2 0x256a4b6c63f0dfe 0x250e4a1896d06ce))) (q (q (w 0x25060b68c4f1281 0xf8c0178b790df1 0x22dc44b495b87b2 0x10b43028a7f0aa6) (w 0x13c42983d7085b 0x256c49c870316f2 0x25b637c863f0dfe 0x105c4b38011189d)) (q (w 0x25442504417882a 0x1b1c20b8915085e 0x26a4190870704ee 0x25b408786a903fa) (w 0x1bc432086f50df2 0x256c49c89430362 0x248a20bc63f0dfe 0x25040ff83750c42)))))))) (q (q (q (q (q (q (w 0x7f45ce89a90e0e 0x1bd437f810f0d52 0x2cdc1a685f68943 0x1c04375808706ea) (w 0x18fc37f86f70dda 0x1bd40d886f11272 0x26a438345f78c82 0x5b44a0804d0a12)) (q (w 0x128414985f703fe 0x18fc37f895b082e 0x1bec49c86410dea 0x21b437544179286) (w 0x6c43788351080e 0x2902250c9430df6 0x248e31f83d512ce 0x248c00780071199))) (q (q (w 0xc8438382770d8e 0x1aa401781fd1352 0x1bd431f86ff021e 0x6c437889390c82) (w 0x1c1425086f91286 0x10b4429410f882e 0x13c1ea83d707b2 0x1c1425086f9021e)) (q (w 0x18fc37f8703082e 0xd644bd410f9272 0x1b1c37c80af06ca 0x1cb40ff84e70bee) (w 0x1bfc14987410e0e 0x7e437986f10c7e 0xd2c4a186fb0362 0x43c00c800d002e)))) (q (q (q (w 0x1b1a20bc6411272 0x3420b84e7119a 0x1bfc087834b002e 0x6c437886410c7e) (w 0x2a02087c9430df6 0x43c22d86fb080e 0x121437c44179286 0x1bfc38183e3005e)) (q (w 0x10a420b83bb0c7e 0x1bfc149810f08b6 0x109a087c63f0c82 0x18fc32086ff0526) (w 0xf7448e86ea882f 0x2ab41c584b509c6 0x1bf431f86ff09e6 0xf7630487070c16))) (q (q (w 0x1c1441585f513b1 0x1824384870707ba 0x24e41ba43dd8c0e 0x154c56f8b36884f) (w 0x1bfc14985db0c0a 0x181c384863f0c82 0x109c1ee842d884e 0x1bec0fc86f31272)) (q (w 0xf76087841714ea 0x24e425f8741112d 0xf5c245863f0dfe 0x1bfc14983dd0df2) (w 0x1b1a1eec63f0c82 0x4d453885950162 0x1bd402780530dd6 0x1c22242c007001e))))) (q (q (q (q (w 0x181c3048c030d4a 0x1be427984270e0a 0x1bec1ee803f090a 0x6c4378841714ea) (w 0xf76087863f0c82 0x1ec21384970cdd 0x5c08780af085a 0xc8413b86c7001a)) (q (w 0xf7400980190a12 0x18fc0fc86f30526 0x1bd40d886f11272 0x1bfc14980650c82) (w 0x2ba032c6410c7e 0x12d42fc88f9101e 0x1bf444b84971332 0x109c303860b0e12))) (q (q (w 0x9dc36380650df2 0x14244d487070642 0x6400b8013001a 0x1bc449c870307ba) (w 0xa4c0d881f90de6 0x43c31f86410dea 0x182c304889680cb 0x13c1e98375021f)) (q (w 0xf641f1802f0df2 0x24e431f86ff00ca 0x7a40fa84f480cb 0xf760dc83748363) (w 0x19462a823b0342 0x36c35444179272 0x1bd4158817f191e 0xac6032826d0c82)))) (q (q (q (w 0xa84213c90b14cd 0x19413686410dea 0xac41578426885b 0x19413686f5085a) (w 0x18fc14984171272 0xc82157c6eb0c82 0x194136863f0526 0x7fc32086f503ea)) (q (w 0x192157c939055e 0x1bd450789391652 0x260a032c2af0c82 0x192157c1ff03ea) (w 0x196320863f0526 0x21b2158c143138d 0x36c453a44178696 0x6a42b78648884f))) (q (q (w 0x15541118a670952 0x1bcc3828265029e 0x2d8404485d904d2 0xa0c14485ed09da) (w 0x1bb4380826d0b82 0x6a62da80650e16 0x31ea216c0151811 0x6c435480670376)) (q (w 0xc6c07981e903fa 0x6a4008800b063a 0x1aa402686ee890b 0xc6c28481fd03ea) (w 0x1b1a0d4c1a9090a 0x283a242c5c1141a 0x15c40d4806518f2 0x5b42bc44978622)))))) (q (q (q (q (q (w 0xa7438344a19806 0x194385850910ae 0x1bec4f686ea853b 0xa742e483cf042a) (w 0x17cc0a785cf08b6 0x1c142aa84ab136a 0x1bc42f68a0f0942 0x6a4032870b092e)) (q (w 0x1bc214ec3110ae2 0x6a45078c7909e2 0xc442b8829d03fe 0x6a6032870b0aaa) (w 0x33ca24bc16f1645 0x312a254c549030e 0x1722271c4a9188e 0x2bc03d8901049a))) (q (q (w 0x2cac37d89190d8e 0x6442588ed0682 0x1c2c381814f0016 0x125c27186f10ae2) (w 0xc440d48705085a 0x76405844f180ca 0x17cc22d84670d8e 0x341b385530df6)) (q (w 0x138c27885510a92 0x1c1421684970bda 0x15c414e81ff0352 0x6a6032870b0622) (w 0x8a41648ca71b59 0x142c66f83090dfa 0xd7c67981430282 0x1bc418587030032)))) (q (q (q (w 0x1bbc0d486f5022e 0xd5a0ecc0650942 0x1be423086c711a2 0x53c48d86fb1232) (w 0x15441a0837f17ee 0x1c1c0ec884b11da 0x1c2c3818553116e 0x1bfc4ad842d1806)) (q (w 0x1284377830b0c86 0x1bd408b86f100ca 0x1baa0ecca450352 0x1c2c23083f1010e) (w 0x1bfc03281170de2 0x142c37e429d8c86 0x5c421384130613 0x1940d486f5053a))) (q (q (w 0x121214ec0ed0696 0xd7e032870b0116 0x119e1ec83e30ab9 0x1bf44b38a2f0df1) (w 0x22dc38384610a16 0x194385855508ce 0x12141af8170890b 0xc221afc01b00fa)) (q (w 0xa74076835f0b3a 0x190c37f81d90e0a 0x219a184c1a90dea 0x1c141ba8bd10c36) (w 0x1216032870b08c2 0xf8c017804f0df1 0xd7c18486fb090a 0x1bd432186ff01da))))) (q (q (q (q (w 0xa740ec87050352 0x1bfc0768484805f 0x243c1e643098c86 0x109c22b841308b6) (w 0x54233830902e2 0x76414e802f0022 0x1bd432186ff00ca 0x182c274402f8352)) (q (w 0x2e5c20986f90dfa 0x3b42428171084e 0x2c00484670aa2 0x1bfc017800d000e) (w 0x1c0c0d486f50c86 0x6242b5402f80ca 0x104c5234189870e 0x21541ec848502e2))) (q (q (w 0xdd4305810f0dfa 0x1be43a087070a4a 0x116c5e8410f805e 0x1bf423684bd1622) (w 0x17042f941a98c16 0x1c0c588845b1062 0x6a41ca80650e16 0x1c142aa860b0dfa)) (q (w 0x12140b880650e16 0x43c1f1802f0a4a 0x13a20d4c10f09d2 0x43c0d487070c12) (w 0x201c4d889ca821f 0x1be41a881710826 0x1c14381834b1326 0x1c14524802f0a4a)))) (w 0x182c38386fd0a4a 0x43c37f83750c12 0xbc28d80650e16 0x5f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1769950939722170378),(18,16711630971),(22,16241279009),(23,133601132265500),(30,6899870499273800163358),(33,360331405865246737),(43,544992184458731567),(44,66498631664601462463430801),(46,133053859905632),(49,37887480728195765903539943364824760456),(53,133606435250206),(57,16617236411973846406574652797659201545),(65,69519949927279535533473871),(77,16241868862),(81,36558171682005433899783182154179158156),(86,564567458592767445992035500180),(91,4243021385370123362333),(92,8265123215508995563547),(93,15089733922307694649371),(101,123314123386404465399054368),(103,1094496220117393614),(104,16242131006),(106,436899746691670033),(109,35737886253073),(113,73144218381226468633337887),(114,35737282281501),(115,1058466323519627465),(118,63),(120,12885426239),(122,105563586494497),(123,105563586428961),(132,999489),(133,1053965472737747040),(136,102264782938136),(137,1116976274834137118),(139,1581239),(141,71031291772808704465240096),(146,6899906540717217112215),(151,8966171583096624423118),(152,842269347316768798),(153,1916958),(159,891791900586811473),(168,247607957310063223079140941863),(170,1117015865776078881),(172,127005405601937),(173,7785504828),(176,1121523314097250473),(177,136901748514985),(178,1040455771018895529),(184,1753174),(186,1053956124741918895),(187,297137347494716231541116469282),(190,1117019716349255887),(196,16644907145),(199,463924093772226574),(200,128657491681403),(201,486447588594638895),(202,2211047596191724694479830755115018),(203,1058470168789909645),(204,10994736881380184383498),(209,1094495114095239257),(211,1053944579131490446),(216,765690006341140529),(217,129207784661199),(218,2434141716387387666637115038695458),(220,15704932475),(222,53199119357155449502834830),(226,1094477526070567053),(228,105562780344367),(235,7600707120700443901999),(239,1058470170803470504),(241,1058470168991449230),(252,59),(255,11677450286),(267,7121285482350571135129),(269,3579078225697653907481),(271,2312442300355490579888528234397714),(278,62871669612204502599975048),(279,1089994819244761211),(280,57181114851376),(281,1117019716348993711),(284,1090000317876494511),(286,4464575984433388511279),(293,7969808679346279465096),(295,1094503914953367616),(296,117659959230487),(301,136355146326136),(302,1121499123901980838),(303,7084198286086485049358),(304,128649840164894),(307,74960116115532720757932064),(313,123617129618052973334986786),(318,1008906376451637281),(322,941305654273114137),(323,1121523315976298665),(326,4464503909245218185241),(327,69521020081684069051203671),(329,123158188490785),(332,128655746875456),(333,25841342078993),(339,78620383592518),(340,74961887300219516102565967),(343,783662073451610168),(344,105565264421008),(346,100066296062006),(347,1053962171786944566),(350,8929061863882639212576),(351,1008919572671488015),(352,549472143847800858),(355,119302850756630),(362,601708682971479263127449272524),(367,127558852731055),(370,1099011914909573335),(371,4501550548917697323056),(382,532539),(383,614080523592941266038633717791),(384,35737282363430),(385,35738154827808),(386,35738154819616),(387,516155),(391,117661637238967),(393,869298093518168209),(394,71032804604059206840443037),(401,1040455772025577647),(402,119859653853248),(403,1008919579114192929),(404,1035933474257379361),(405,1008912432088178718),(414,14794739153262386675778),(417,14430052505),(422,436896997912944662),(425,4243142982560129671199),(426,13893034107),(427,65289816399338940839149704),(429,1094503917571203273),(438,999483),(439,1094480824873951386),(440,2434156578317283122459802551549986),(441,119861197004915),(442,999486),(444,896264710197075993),(445,1094502817254269129),(448,63173790476717909945294998),(450,127007485706321),(455,12175328519691929477130),(461,990912328102273181),(468,53331481722912),(470,14832754893),(471,129207784546474),(472,12885418031),(474,2150183034105780239313138958794822),(476,48384350765126),(477,53332220182560),(481,43985767317574),(482,43985767317518),(483,43985767284750),(484,43435675926542),(485,1116998272919207993),(487,14497276047),(488,119856968982552),(494,15704932414),(495,584359990856921347211561205792),(498,8929151952371149709393),(500,15704973435),(501,1094498968896454834),(503,123709756661965),(504,48384350666774),(505,463918595676823569),(506,47834259308566),(509,58033752467714024413855775),(511,1049461872507076811),(512,123159329751184),(513,544994935452475439),(516,783660423244464142),(517,102158438020456770957393938),(523,896264160105914399),(527,35738087735322),(529,68008940267284166592618527),(530,14631223326),(531,1117026313419022546),(534,15503999127),(536,864791193677381665),(537,1053962173465280654),(538,2914864813214439653407),(539,136354945687727),(542,73752592536779443454320793),(544,123155504037921),(545,8634085138373972074527),(546,48384350765078),(547,4501415426636164587551),(548,942142),(549,53332219789329),(551,53331682918429),(553,981890278393331745),(565,123314123386405014953541657),(566,1094495670428688586),(568,8523219956523910791200),(570,981890281547448353),(571,1067481765285863566),(573,71031476294353117611524250),(581,53332488618016),(582,1026944424662892697),(583,4464580488582838886433),(584,1053965470992777249),(586,102264246067216),(588,12885901359),(589,102265051373596),(590,16242262078),(591,133603213631566),(592,136354945843375),(593,59378930032657),(595,981890282352754721),(596,1117019716349010086),(597,73446708122085550532780070),(598,8965919311140156309530),(600,125906967560225),(609,15052993577442286829634),(617,66196547657538609962229900),(621,53332219789341),(622,73450656103665879947215002),(623,14361845782),(624,100617059385495),(626,7121285486749087408273),(627,436896997308817433),(628,67076719501374),(629,113813011087535),(630,133603213639863),(631,67075511279647),(633,463918595744325646),(635,53332488683552),(637,70729281701413510058442875),(638,436899746691948575),(639,745531),(640,1094480824873951402),(641,41210997076766814547912116151274496064),(642,544983388365709337),(643,571996609764109536384212213782),(644,747675607831658545),(645,745534),(648,7896134305131719491634),(651,1013423728900710542),(655,517946946456313882),(656,101709188030496),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(662,53331616153614),(665,1121529913046376658),(673,3837386685927263756335),(674,111605799575566),(675,127008761389254),(677,941305654608658463),(678,15503155230),(683,9150621001730507857950),(687,114904267309070),(688,74960485185572211750543393),(690,136355080093896),(691,136355080093873),(692,1116976276444995614),(693,136355079848104),(695,14352080357984647831590),(696,1572927),(699,8523382168583667310797),(702,8670983144970466771151),(703,100617193595030),(706,2039994),(707,1062978719843836079),(708,2109625644654627951987072470450248),(709,8670987648569557074094),(710,544988887064920134),(713,123159932805150),(714,292764215570325529),(718,133605361377423),(719,8486466157489234174016),(720,15906472108),(721,129206173704365),(722,9150512907648506642489),(723,103916131229862),(724,36573585108045337685590048),(726,136901412257846),(729,36573289924111361313734688),(732,544988887064920086),(734,98967590600734),(745,4464404833902378016800),(748,12282306713),(750,128655411290235),(752,7600761162795520892959),(753,136355885498548),(754,136355885252788),(756,15705260155),(757,1572986),(760,1116998272918429726),(764,1058466322915647630),(765,121502545084448),(768,118211594543287),(769,1008926176184057889),(775,8264961048537874219040),(777,981883686357368922),(783,7121285486748886106257),(786,136905438937184),(790,896275155826376783),(791,1094492921246458006),(794,124801549918246),(795,1089966774986219569),(797,70730425516595134570651674),(798,114905475416096),(803,133053859954802),(805,963869287847886934),(806,1842008533760098314),(807,15089887040847405711394),(810,16242131067),(811,14647165183078376472610),(812,1053962173465026702),(813,14315123807345938333762),(814,3187043),(815,8670996655769617293516),(816,1117012562409168989),(817,8043600124601765904416),(818,11031603344631304355874),(820,806175123316138009),(821,8486430117692468551751),(822,864795044317896860),(825,113811266068646),(826,396364600662482975),(827,68916852234211894783967389),(828,14647165200672710262850),(829,114905475383328),(830,8301958157414907936913),(831,136355079987377),(832,15052993570294320398402),(833,15089887047994768236578),(834,995362044612632608),(835,3187019),(837,950307354829053983),(838,977328953398583327),(839,3187027),(840,1058458625931321514),(841,950326599370039346),(842,12885426235),(843,869297543829495962),(845,105565264421038),(846,16242262139),(847,118761685901462),(848,927827290380312637),(849,1040451374918820039),(854,53332488224785),(859,481938492550168655),(862,8412728721337906045073),(870,864776896872423488),(876,3800470679781707800623),(903,120410079993939),(909,9150621006135801724958),(918,1058448728514674833),(919,106115422871725),(922,1058458625931436205),(924,927843786074480655),(928,876606),(931,3947963553832048517137),(932,123159127916625),(933,292764215503216665),(935,128657893843040),(936,914274159763382286),(937,463901001343180814),(938,436899746691670041),(940,65289927295978364233457804),(945,127007485976746),(957,8633923006042299809964),(958,8486367031561879601216),(961,14631305280),(985,950316152130297935),(995,123314123386405015691821122),(996,981897974974726225),(997,842269349196734606),(998,65289853522512868277403784),(1005,12886425664),(1007,7969745628951496261777),(1009,8966158060200966676649),(1016,927847086018904097),(1022,1499199),(1027,1094495120471548102),(1028,67706266013928010761420814),(1029,105564794388529),(1030,53331616153670),(1031,125359158403281),(1032,66497598520821549844570252),(1033,15705047104),(1034,2398355985747708993553),(1035,66528171671602),(1036,463924642386993199),(1037,1117019166458323040),(1038,9150621011629736509529),(1039,1058459725644046478),(1040,73449327933571923419013153),(1041,113256207884318),(1042,1040455771018879146),(1043,8523332624587973640208),(1044,68917073743773313178796185),(1045,1094503917638443206),(1046,9150449853955188408377),(1047,118761685909711),(1048,1026940026482163865),(1049,66528238952536),(1050,864721918002200606),(1051,601709891897298876106819453070),(1052,436897547735531551),(1053,6714907602646726852633),(1054,8412728721339046895761),(1055,79171347423262),(1056,9150449837458353037343),(1057,544971292731129894),(1058,8633859946850014077069),(1059,123158188458017),(1060,1058466873409683663),(1061,9150625517433353994438),(1062,8412701700842472407194),(1063,644071375254192175),(1064,8412692695292820635790),(1065,1026937277300465809),(1066,13960339658),(1067,1058448728514674830),(1068,1982682),(1069,463901001410535466),(1070,128651048616003),(1071,101167352111254),(1072,463901001343295505),(1073,292768064398024736),(1074,1058439924568932382),(1076,544988887400505376),(1077,927841582420713487),(1078,391858252256043039),(1079,12349530255),(1080,128657491705979),(1081,516151),(1082,133603213631631),(1083,8412701699742960402574),(1084,68917073739274662092333259),(1085,8187813935),(1086,1008911882129981473),(1087,1058466323385434319),(1088,1116992773347090489),(1089,127558852591791),(1090,1013423728900579470),(1091,8597025012095827361942),(1092,1094498419207757977),(1093,216198623455862798),(1094,54408192786748712834834463),(1095,1094498968359354550),(1096,66527366266918),(1097,66527366414392),(1098,102266998014131),(1100,1044962122311065775),(1101,292766964349403167),(1102,1026926830329102489),(1103,8043465016612944609304),(1104,436899746758787103),(1105,69520835551190734189494319),(1106,1117021365884239977),(1107,14631256187),(1108,1058470170802651184),(1109,8412728729038447321295),(1110,1040449725382910154),(1111,66527702081584),(1112,1026944424327389391),(1113,7564079388915934544008),(1114,1121529912576630937),(1115,7181500496),(1116,824254950418817166),(1117,211692274780987406),(1118,127008761258153),(1119,1040432131183337622),(1120,9150593984536427307062),(1121,9150593972441799458873),(1122,2434136759790973803798492227059736),(1123,1026926829993599151),(1124,66528171753532),(1125,252231818252902422),(1127,59378997141551),(1129,1062978718233223343),(1130,1094504467595583658),(1131,544971292731105312),(1132,14832607381),(1133,111611974123661),(1134,1058466322848489614),(1135,4538317926931043573774),(1136,1058448728514207819),(1137,1058448728514699406),(1138,1044962120432017583),(1139,1040432130981970062),(1140,100617327435806),(1141,1116976278525190177),(1143,292764215704543257),(1144,62871263855890825760309384),(1145,15369453691),(1146,35738154696721),(1147,292764765326147615),(1149,1035951069798907937),(1150,5030636815415312259349856510435528),(1151,1094498968963571890),(1152,116560246309013),(1153,68915671633582329186009230),(1154,66194370657973198062354454),(1155,216198623187427342),(1156,128655075270710),(1158,58829241327663),(1159,123159933321309),(1160,133051108515864),(1161,113811266068649),(1162,123159598211216),(1163,1035883994690215951),(1164,4464503913093844484121),(1165,127007553347726),(1167,1116994424628682904),(1168,59380607754287),(1170,463901001410535438),(1171,126456320450662),(1172,1116998273120780461),(1173,549505682711003218),(1174,8486484158686758821927),(1175,544999333096251417),(1176,67077994799196),(1177,9150404794861318774800),(1178,103366643761203),(1179,65289669010057027776749704),(1181,8966135553199758074039),(1182,102816753819802),(1183,128655813443690),(1186,8966135553749580988598),(1187,96218677321873),(1188,9150639008432972570679),(1189,806178421851078678),(1190,292764765259030545),(1191,7181402172),(1192,13960339607),(1193,1094501717742641302),(1194,999479),(1195,797172872333721632),(1196,1040432681274695830),(1198,122),(1199,113813212414094),(1200,1058452027854921882),(1201,133604018970807),(1202,1026938926433222801),(1203,1058466322848465038),(1204,74961887300244805339791407),(1205,8633945479504779223127),(1207,544988887064903712),(1208,737844302235963931822813184038),(1209,1058448728581857422),(1210,963836847220981792),(1211,70729281368103151261188125),(1212,1026938926769234065),(1214,4501523521823851372599),(1215,1982698),(1216,9150404751430273728542),(1218,252231819058208793),(1219,4464391319254533922841),(1220,8486430063813982830622),(1221,68917073739273562312286415),(1222,14631256126),(1223,103915594293390),(1224,96218677321870),(1226,123159933567072),(1227,8043744286519219970071),(1228,1058466323049865370),(1229,1040432681274720431),(1230,544992735355404313),(1231,134698295427128),(1232,123157785567328),(1233,1022384192871030858),(1234,1026944424931451080),(1235,59380608016463),(1236,7181303856),(1237,8265123235299668262944),(1238,1058469622188712090),(1239,8412728729038447386839),(1240,1058469622188753101),(1241,864776894657568827),(1243,67075511402527),(1244,14430126247),(1246,1008892088638775327),(1247,8670987648019868516524),(1248,119858982248502),(1249,118211594494102),(1250,1094477526070509718),(1252,1013428127954157718),(1253,1026944424662982860),(1254,7600923328664782061599),(1256,247725470450499606),(1257,129204428857517),(1258,1094477526070542490),(1259,120410617782426),(1260,1099011915513651410),(1262,869297544030929050),(1263,539769061058762446553242501160),(1264,43435675607057),(1265,119859653337152),(1266,7600923302829278887968),(1267,8486186851289478258712),(1268,252231818252902425),(1269,1094495120471548054),(1270,391843957598208031),(1271,1094498968963555482),(1272,3800281511003024515097),(1273,1058466322915647686),(1275,9150593980134220038176),(1276,4538335941879778246681),(1277,436884901741330463),(1278,1094498968359362743),(1280,127007620407462),(1281,79169199677470),(1282,9150449851747172352030),(1284,123159933050976),(1285,7181451338),(1287,102265050898493),(1288,9150593984536695742522),(1289,936845490254913676),(1290,1040449725517127830),(1291,66497856833787026402918545),(1292,15637020720),(1293,1099011914909311159),(1294,292764215503224857),(1295,102815746965565),(1296,8486484158688973414439),(1297,292764215570333721),(1298,1040450275608510671),(1299,111606940426310),(1300,14630739998),(1301,66498963705999737239085204),(1302,53332421574688),(1304,8966144560948835467414),(1306,1058455326389821582),(1307,2028481148842970340628111674376226),(1308,252231819058208790),(1310,6789122479188201341073),(1314,15571149026),(1315,118211594543306),(1316,66527366496326),(1317,396364601467789343),(1318,124801549918278),(1319,1035927976699158551),(1320,1089976675423182912),(1323,391843957598109727),(1325,1058466873409683661),(1327,1058470170803519662),(1328,1094477526137757862),(1329,927847082864812096),(1330,109408387129442),(1331,810742502202245148),(1333,517946396499173398),(1334,74962366992199753001402566),(1337,113262180917326),(1338,14497276114),(1339,13356171447),(1340,66528171876412),(1341,1058460275534569670),(1343,6510305342),(1346,12483256350),(1347,58830449500239),(1348,66800826302568819349110920),(1349,8154420235271450837128),(1352,8670987648019868377263),(1355,6980116557),(1358,1094478076094898346),(1359,136901480038553),(1360,6107357215),(1361,1117026313418997970),(1363,1117015867454570701),(1364,68613513974664914764382374),(1365,436897548205604886),(1366,463924093772226634),(1367,8412557571909225906343),(1369,134704604553426),(1370,8707921672962785788108),(1374,124801751146575),(1375,15234588746),(1376,932356735510732854),(1378,15089887047995372142626),(1380,20273181354897824721459966665394978850),(1381,869257956175609886),(1384,1040437628540108969),(1389,1094503917571113162),(1390,1058470171944542412),(1393,66528171843672),(1394,53199119357155448965939336),(1396,833201669352587296),(1397,113813010702478),(1398,32946327961798488759795746),(1400,1035941169831927838),(1402,544757697290793403921059741836),(1406,66527701893193),(1407,129207314800721),(1408,824258249557745814),(1409,74962366992199753001500882),(1415,1053965470590263392),(1416,133605361385687),(1419,1026942225773822109),(1420,65289853400915678606860424),(1421,35737282363406),(1422,1013428126947156118),(1423,1117017514171064350),(1424,127008761258150),(1426,1040450275608486038),(1429,127008090284182),(1430,133053592027315),(1431,1089973926376063130),(1433,544992186270670873),(1434,129207784677578),(1435,53332488609824),(1438,1089973376687325334),(1440,1121521666105204940),(1442,1121523315976560841),(1443,127008090284215),(1444,2150175604954276549520865016274958),(1445,1121521666105114777),(1446,8929215044004330766538),(1447,8929070911221921120426),(1450,133606435258599),(1453,130306826453197),(1454,977334450822316063),(1455,292766964349526048),(1457,1053962166686457949),(1459,118761685827751),(1460,9150634522432981614804),(1461,128654740144299),(1462,972886933268275348),(1463,129207314809039),(1464,118211460325521),(1466,56826413369817163788238870),(1467,5030515483387007369400132094394520),(1468,127007553347729),(1472,103916332564659),(1473,114363102470286),(1476,113808983597127),(1479,1058448728716075162),(1480,11812593815),(1481,1094503917571096746),(1482,136901411995702),(1483,1026938926433222798),(1485,1026919682966642856),(1487,436896997979717657),(1488,102266796204086),(1490,549489736101077045),(1491,1026944424931295389),(1492,6862891410292029530143),(1493,1058459725644292241),(1494,292768063861022749),(1495,102816485294234),(1496,986394433816969373),(1498,133605831155925),(1499,8633945525140551712796),(1500,1058449279075868826),(1501,8966176092744169758924),(1502,119861331804371),(1503,109413152407694),(1506,8670987648019868508330),(1507,1058470170803527855),(1508,819754099772031030),(1509,7674741838959682371724),(1510,9150620990736599302200),(1511,7121294492848293650486),(1512,553996086655254608),(1513,1121529913046163637),(1515,1040428282691272873),(1517,11812593834),(1518,66498447071048940483936400),(1520,869296444452053046),(1525,15637250096),(1526,85771571437601),(1532,1058456974515634224),(1535,1058470169796755610),(1537,15503999119),(1538,14430126223),(1539,896272957272678447),(1541,4464575989931483717654),(1542,96768768688297),(1545,8486511180284925698087),(1548,79170139185167),(1549,113259361722383),(1550,57179906637841),(1551,292764765259038751),(1552,62871706577752443885592712),(1553,123158188392481),(1554,136355079921832),(1555,1121530461661241528),(1556,927847080649941007),(1557,8929021365024385925136),(1558,1089970077414260850),(1559,8929093425371431690354),(1560,837768498281513018),(1561,1117021362931589240),(1564,6899893028269067665438),(1565,58830382293040),(1567,58829979525149),(1568,1117021365079072888),(1572,864790096045736000),(1573,1117026313418776754),(1575,1094503917571063974),(1576,8486466149785069477952),(1577,1094503917638443174),(1578,102816753819818),(1579,101716571013289),(1580,121510666354899),(1581,7969898751338826875028),(1582,837765749569536142),(1583,842269349196808334),(1586,869295894763380881),(1587,833266548525547670),(1588,127008761053359),(1590,1053962723422486682),(1594,7121285486749087408281),(1597,53199082463666751791022216),(1601,1026944424327389329),(1602,8375664084311025746090),(1603,1121521114201645228),(1604,113811198918822),(1605,15704367134),(1606,66527366496294),(1607,96768768680081),(1609,15704998011),(1611,15704481822),(1612,819743103312715800),(1613,990912328639144093),(1616,99517682008208),(1617,9150620994032718315568),(1621,118209782366383),(1624,684613670324084766),(1625,1117015867252736089),(1629,869298643206905886),(1630,7969961814928219381896),(1631,123705259196440),(1632,129208119345182),(1635,3800466176732373311510),(1636,927843781712404495),(1637,986394433817034909),(1638,240186967199484582456379957262),(1639,927841585306673206),(1640,7121262966551994310710),(1641,126458870587488),(1644,463919145969926223),(1645,35737886384160),(1646,53332220174368),(1647,1117026313418735794),(1650,1053941280395296874),(1651,8670996655768945770638),(1652,16241868923),(1654,927820694585720865),(1656,1116991675178483832),(1657,1117019716348870822),(1658,129207784317098),(1660,8707921672960638042284),(1667,436893146467786781),(1670,9150679559526753444023),(1671,66498041368780108440174737),(1672,8412701705241055862938),(1673,8412728729038313152669),(1674,119856432111632),(1678,124806650757288),(1679,8412557571359201657000),(1680,1089984369185931345),(1682,126458467934310),(1683,100066027626524),(1685,8486430115490425069607),(1686,129205167063215),(1687,216198623187427345),(1689,3800466176182080233497),(1690,963853886832238615),(1691,128652525133840),(1692,544755279439118145865691332752),(1696,1008905284121591904),(1697,1035926881885814886),(1698,9150620988537844391975),(1699,123155772473377),(1700,1094495120404390089),(1701,355825057190371342),(1702,1058466322848006215),(1704,8966176086146227331247),(1705,355810761995763743),(1706,1094498966815842487),(1707,8966176069101918019757),(1708,3800421136337515962385),(1710,36573806464468972835561497),(1711,4543799557155107853868603515502737),(1712,292759816852725774),(1713,25841073643537),(1715,864792845160399020),(1716,515041091202301341315915432076),(1717,1035911484024561697),(1721,9150454359204419666040),(1723,96768768680078),(1724,83569393803297),(1725,67706967192906584519057504),(1727,85772108308513),(1731,1116978477548707933),(1733,463918595676708878),(1734,83572548182049),(1736,56826155070416369027842188),(1737,129207784399023),(1742,8670987648569691291822),(1745,58337054090517622958440584),(1746,8043649714780571410522),(1750,8966176086145354850458),(1751,3800425643785433899033),(1756,127007485730897),(1759,136355683197048),(1762,8966176091094701007063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba032c1171a4d 0x1942b8402f81da 0xbe01787090892 0x14a2032c015172d) (w 0x25cc46381e30a02 0x24643f6410f8342 0x19a20d4c7670dba 0x3b44db41d984fe)) (q (w 0x6843b187c10e52 0x2eb438441e38a52 0x18e432a80c10e52 0x78e0d082cf03c6) (w 0x3484021838b17f1 0x68439487630f82 0x34b40f482091856 0x10e6c985290622))) (q (q (w 0x191a14ec31f0f3d 0xc263b8898504fe 0xfc0248ce70f81 0x1954597818d1116) (w 0xd7e08b87f70d3a 0x45c39482150611 0x2cbc0c6829a8613 0x1ca408b812b0d86)) (q (w 0x7a41af83748537 0xc24373829b0666 0x2cb4394875701da 0xa6e08b822b0476) (w 0x5c00a867f0a9d 0xc2600e80a90166 0x14a418489870dcd 0xcc41088cf5100a)))) (q (q (q (w 0x8543b880ed0c82 0x8ec0a381430e52 0xb2408b822b047e 0x84614d895d0d3a) (w 0x1b9c09586ad0d85 0x1fac40284c7130e 0x84419986430c82 0x19540608709005a)) (q (w 0x8ac11d829b12ba 0x3b410a8729165a 0x1f02108c1170ee2 0x2cdc245865515fe) (w 0x1d0426383751002 0x3b4321802d0fd6 0xb3406080d08537 0x84610882ed01da))) (q (q (w 0x846108829b0e11 0x26a14dc08b1649 0x232a04dc0ed0422 0x2dbc3e0421182ae) (w 0x1a7424583d9166e 0x26c3cf86e70232 0x188c5af430992ba 0x1e7c0fa81190663)) (q (w 0xc244ae87570136 0x1d5a08cc8590dce 0x26c3cf802d19b6 0x201408c86248613) (w 0x1e7c37383090516 0x18dc3cf41198136 0x120c117428b8136 0x394384422f891a))))) (q (q (q (q (w 0x188444d430989a2 0x2dbc690435f919e 0x1e7c3ab835f07b2 0x1a74145802d0136) (w 0xc7a1afc95d0caa 0xf6446783878c42 0x3b41af812d0a32 0xb404d879f0eae)) (q (w 0xa2c3fb8119045e 0xb4184872912ba 0x1e7c3ab895d0caa 0x38c3f5422f8136) (w 0x26c3cf81f5045e 0x18f43f540e38eae 0xa2e25e822f005a 0x10bc5b6826d13f5))) (q (q (w 0x197c1a4828b1092 0x237440f896707a6 0x46411787eb0fee 0x1d5c04d879f03ea) (w 0x1f0434e8655072e 0x38c3e0804f01c6 0xa2e06f80b281c7 0x38e07680e306e9)) (q (w 0x12ea051c11f0145 0x17ec25a411f8a8a 0x122a184c3c50716 0x2d32198c1f30662) (w 0x1ab422d84bd0536 0xe5c45485290896 0x1fac1ec8401122a 0x7cc08c822f005a)))) (q (q (q (w 0x38c361809b0f3e 0xdd208cc97f0eae 0x38c36180ed0662 0x1e7c11787eb005a) (w 0xf9204dc7570136 0x8bc3f5809b16de 0x34408c897f01c6 0x16ba04dc72901da)) (q (w 0x3c42b40e38c56 0x26c4bf8119802a 0xc7c071848a83e7 0x81c61640e381da) (w 0xaf2117c09b0406 0xb404d80ed0236 0x34b404d429b84f2 0xaf64ae869d19d2))) (q (q (w 0x3b402a831f1855 0xaf40f4802d0136 0xba4109433185a6 0xa721afc1bf0286) (w 0x3b41af8c2d040a 0xb4c0f4802d0136 0xa7615e8331037e 0x1b0c3cf83ed01c5)) (q (w 0x7a4016822f185e 0x352071c09b057a 0x1b0c3e08331898e 0x9640a7872d1912) (w 0x38c1108771010e 0x1ca4165821501da 0x2ee406087090342 0x195404d869d053a)))))) (q (q (q (q (q (w 0xcc439440e392ba 0xa745dc80c10e12 0x257432a809b0d3a 0x201424480ae8663) (w 0x2c2ca88430dce 0x1b0c615872d029e 0x7cc0f4869d0136 0xe5c1b184ea879b)) (q (w 0x8fc1e6877087a7 0x1b0c117822118aa 0x1f441e987c10662 0xb2c10a872901c6) (w 0x1a7404d81a1053a 0x33a415e895d0caa 0x2e241dd40e392ba 0x5e42a7422187e2))) (q (q (w 0x38c02e41798306 0x326c4d688fc80bb 0x8be240847f0182 0x11c214ec0e30c49) (w 0x1dc2016c02d01da 0x1e7c16b802d0536 0xa74402878900ba 0x18fc14d8804805b)) (q (w 0x1e7c07187eb0ee2 0x176016809b0086 0x2562071c1bf1909 0x7cc02e816b1552) (w 0x26c0168d930342 0x34b40f481e280bb 0x10c6c9879f00ba 0xb64bf809b005a)))) (q (q (q (w 0x26c34e8d9319d1 0xb64ae802d0a52 0x7844cd80e30595 0xe2c12f404382d6) (w 0x5fc68f85a30406 0x78442b803f0f32 0x6840b58c890f1e 0x5ac42b886f022e)) (q (w 0x17427088be80bb 0x26743d0405d8342 0x1b4c3c88553190e 0x32ac62e854f0aa2) (w 0x9b400b800f0112 0x5ac08b88bf1336 0xdb43ba409b80ba 0x1d0c08b805d14a2))) (q (q (w 0x70c46a405d822e 0x31a40c18b9b1892 0x1e6462985250446 0x17404d816b022e) (w 0x300a02ec1170e86 0x5ac0d3805d0a56 0x26e08b874300ba 0x347c44381651721)) (q (w 0x5ac3cc809b0336 0x1d0c02e852b1132 0x5c45f409b822e 0x17429583230136) (w 0x209204dc1170e86 0x1d0c04d805d0a56 0x271414c409b822e 0x5ac04d805d001e))))) (q (q (q (q (w 0x2392071c1170e86 0x84c0c1817f14ee 0x38c0f288e7036e 0x38e08b874302d6) (w 0x81c624822307b9 0x1743a180f10406 0x564071809b022e 0x17608b874301c6)) (q (w 0x2a8a04dcae30dd1 0x26c071c02d149a 0xd2c22686e30aaa 0x116c1c98a7b115a) (w 0x1ba423c86e11396 0x1d0204dc6d70902 0x59637280f181da 0x5920c1c5e912b9))) (q (q (w 0x1b8436b88b10136 0xf441ba409b88f2 0x1ba4571802c836f 0x6de07681b68387) (w 0x1b8422d81c31b8a 0xb20e1c4810dc6 0x113458141e38892 0x120437081e314da)) (q (w 0x70e0e1847908fe 0x70c0f9c6430ae1 0xf9c316884a8387 0xa9c5e5425f957a) (w 0x2a1c28d85470696 0x1a9a14cc035071a 0x30fc363829904be 0x120437089cb08fe)))) (q (q (q (w 0x1b4c28a85130136 0x97e0e186e50c86 0x8be64d8413045d 0x16740c981a703fd) (w 0x11b4209838b1372 0xb20c9c6d10dca 0x1b4416b819314f2 0x1ba437089cb045e)) (q (w 0x1b4c28681f30902 0x70c37285910c86 0x2a8a0c9c25f0db6 0x11b4209838b1346) (w 0xbc1718a79005a 0x164412f86db0326 0x190c28686d30c12 0x1b9424086e908f2))) (q (q (w 0x1a0c65f41938386 0x8dc2ea8681115e 0x22dc2f9883307c2 0x1b7c36a86cb0b22) (w 0x1b844e583a108b6 0x15540e1809b0dca 0x64c37184810dd2 0x21cc3fe86ce8137)) (q (w 0x17bc18c85b08327 0x7ce08883748387 0xf42117c41914e9 0xdd211bc9111622) (w 0x64e04d82370326 0x1b7211bcc4f0059 0x23fc016425f9af2 0x3cc4468b768533))))))) (q (q (q (q (q (q (w 0x332c0f9429b822e 0x90608b8c990482 0x178c2f284131565 0x1b4c07986410482) (w 0x2dc436b424184be 0x172c112811109d2 0x45c64c84131a92 0x39c27486d6853b)) (q (w 0xa9e3498a7481cf 0x39c01686d1043a 0x1b7436786e1162e 0xb3410a82a6857b) (w 0x1b9407382bd0182 0xb448885d11262 0x1ba436e8c99053a 0x1b8458b84bd022e))) (q (q (w 0x3cc64c844881cf 0x97c369802d022e 0x104c64d81f2853b 0x45c64c80e7053a) (w 0x97c36980f30482 0x39e12f86d30c82 0x1ba14ecc9b1129 0x29d414e880f0b3a)) (q (w 0x78c37084130b96 0xa6c1068333030a 0x45c64c80e70c82 0x97c36980f30d92) (w 0x7ca073c2410dba 0x45c64c80e705da 0x110412f86d301e6 0x1fb2073c6dd1afe)))) (q (q (q (w 0x78e39586c5020a 0x1f9c35d8d590f6d 0x2dd20f9c7490e9a 0x9060ab88bb031a) (w 0x20220d4cc130351 0x97e60986bb0082 0x94414dc07f0325 0xa9e2e6802c853b)) (q (w 0xa9a15ec51d0059 0xb5e203851b0b6e 0x2692191c85b0fcd 0x34d2198c0cf06f6) (w 0xaf42bd429b8536 0x149c21981b911fe 0x6340d082c91006 0x14c1eb838b0ffe))) (q (q (w 0x19464442bd86c6 0x19602987f9057a 0xd8c0298967018d 0x15d431385ba857b) (w 0xb410e851d0a3e 0x30cc0ba89450ee6 0x1ffc40185270866 0x14c1eb838b016a)) (q (w 0x19415e878b06c6 0xdd44a581b880cb 0xaf6076872b010e 0x1f841b6c60b12b9) (w 0xc3c3b982bd12ce 0x14c03287d3029e 0x1963b18c890032 0x263a15ec0531321))))) (q (q (q (q (w 0x2ebc1678cf100a6 0x35ca032c065057a 0x78215ec8c7181a 0x25cc12d437b83d2) (w 0xdec44d438d8022 0x255c16782d3071a 0x21cc39582d306ea 0xe364ea82cf0ee6)) (q (w 0xbc4362894719e1 0x1e841c688410206 0xaf439582cf175e 0xaf61678baf0ff2) (w 0x15c40b488570939 0x2054362438d822e 0x1cac2b8838d009a 0x45c0b487a106f6))) (q (q (w 0xb3c15e82d3165a 0x40c57442bd85a2 0x45c02e89590ae2 0xdd21bdc72b039a) (w 0x313c3b9830d1b7e 0x46469681e906f6 0x128a186c6c50e56 0x231c3d089e111c2)) (q (w 0x1f0c3fc8239044a 0x194362872b1a5a 0x134009830d0342 0x1e8211ccd2d03b6) (w 0x7a41af88c7102a 0xb4c3fc872b17b6 0x1b140d082390596 0x1dca11cc0ed009a)))) (q (q (q (w 0xc364398571022e 0xc3411c825b06e9 0x1c5450188348473 0xa4a1afc5f1061b) (w 0x61c059437b8c7e 0x1e3a1c6c1890ad6 0xf8424743938bc2 0x2bb417343cd8ab6)) (q (w 0xa0e18d82830512 0x3142144c3f90bf1 0x1f424f89c502de 0x292c1dc84450eba) (w 0x320c0b8851908b6 0x3cc20384110826 0xf0c281812e85cf 0xe2c1ec8c8307fa))) (q (q (w 0x14646418411096a 0x8b2097c24f0512 0x143c26789a50052 0x123417389b0845b) (w 0xe4c1168889025e 0x1e74253824f0512 0x1dd42f586090c16 0x12c407980f90d2a)) (q (w 0xa4c01780f501ee 0x101c4c4412f86f6 0x1ac4d8839510aa 0x1234289845b025e) (w 0xa4c24181710962 0x1a0c141422d81ea 0xc6413042838d02 0x175c141855b0be6)))))) (q (q (q (q (q (w 0x1c9c64b815b0baa 0x116c24683a1045a 0x1c8407a84b10ae2 0xdec395870d0e2e) (w 0xa4c097871505c6 0xf6457e422d805e 0x12f426585190506 0x56c2ea85d7129e)) (q (w 0x1c843938c8b192e 0x56e171870d0e2e 0x5c438c84650799 0x269428c8b1107f2) (w 0x70a130c0f306d2 0x146414183d90bae 0x2b2425e84cb0992 0x1c5c39080f304c2))) (q (q (w 0x1c942aa82e30e1a 0x2084157406b80d6 0x56c0358a85007a 0x12c40798571045a) (w 0xb8c1bd872b01ee 0xbc149812f0e2a 0xf8424f856080d7 0x156c0fa85b10636)) (q (w 0x1c4c01e8ac903fe 0x129c51484c109fe 0x1c5439582e300d6 0x4bc39087170e1a) (w 0x3dc2b8837b005e 0x1ae30486e4807b 0x1fea097c6090f7d 0x4bc1a8815b8c12)))) (q (q (q (w 0x8b62798d248387 0x98635f81030f35 0x7060e081bf15e9 0xa0e35580ff0d4d) (w 0xa0c08a81030d91 0x4ec09b89d0822b 0x182c15487c48277 0xa261778d1c8507)) (q (w 0x1caa154c8d50059 0x104c01642af9962 0x88e111802c85cf 0xb2112c2250059) (w 0x172401643698bbe 0xe4e2e3802c86f7 0xb21d0c5cb0059 0x16d429543b98a4a))) (q (q (w 0xf362e2802c8787 0x1062115c5b50455 0x103c01643dd8b6a 0x1006208802c87cb) (w 0xb2207c5b50835 0x89c01644118b86 0x104e2da8528844f 0xb220cc9fd0059)) (q (w 0x2a8c016441b93de 0x11964e2802c889b 0xb2233cb030059 0x201c01644719056) (w 0x1216276802c88ff 0xb2247ca6d0059 0x25140164497976a 0x129e2da8b3c8947))))) (q (q (q (q (w 0xb2258cadb0059 0x2eec01644bb97a6 0x1326625802c8983 0xb2265cd0d0059) (w 0x2d5401644e199be 0x13ae588802c89c7 0xb2172c2e50059 0x2a7401644ed9436)) (q (w 0x13d6530802c89e3 0xb228ec88f0059 0x355c01645259aa2 0x14ae4f5802c8a53) (w 0xb22a2cd490059 0x355401645499462 0xfae1f5802c8ab7 0xb2256c4ad0059))) (q (q (w 0x2764016455d9726 0x15d62da8ce88ac3 0xb22bccdc50059 0x33c01645919b5a) (w 0x11b6236802c819f 0xb226ec4dd0059 0x12ac01642d585aa 0x16c64ea802c8957)) (q (w 0xb22dbc5b5169d 0x127c01645bb98a6 0x17062da8b2e893f 0x1a722e1c5b50ca9) (w 0x22d401645c58b6a 0x172643a802c8b8f 0xb22e5c9630059 0x1f8c01645338a66)))) (q (q (q (w 0x68e0d1802c8b9b 0xb2068c5b501a1 0x140c01641c5838a 0xd6e1ad802c8a07) (w 0xb21b7c36f0059 0x254c01645018a02 0x93e127802c8ba3 0xb22eac8890059)) (q (w 0x109c01645d78c5e 0x176e49d802c884f 0xb22efc8370059 0x16d424e459d8b3a) (w 0x8be2da822e893b 0xb2198c3310059 0x202c204402d807a 0x102649986b2807b))) (q (q (w 0x31b22dac3cd0595 0x11843f045e185ce 0x31c07545e38faa 0xdc61b885ae8bcb) (w 0x17b638380fb0e4d 0x1d9a2fac10d09b5 0x3b422445f789ee 0x1896321875c8c0b)) (q (w 0x189e30382b506e9 0x2302315c1010e21 0x13e41ec8bd109d6 0x181c3b5880f097a) (w 0x9f4245462d9382 0x18b4320875d0c5f 0xf643b588ab0ece 0x18ba31bc9c1097a)))))))) (q (q (q (q (q (q (q (w 0x2e5427c84bd07b2 0x362c3b6462d8c5a 0x181c2a2847102e2 0xdfc1bb89090d5e) (w 0x18b43b389a507fa 0x270431b876110d6 0x41438843fd8ed6 0x3ec388462d8ece)) (q (w 0x18be37886430ece 0x2b61a284390159 0x18bc3ae80f90e21 0xa2c28c44398de2) (w 0x21ac666428b891a 0x82439f89510ec2 0x20c40b8827d0eba 0x1dac05980a908b6))) (q (q (w 0x1d9c0f480f3056a 0x18de13e875c8c5f 0x18bc31cc07519a2 0x1a403780350516) (w 0x18be21c80f30ed6 0x3cc06e83330c6d 0x35c68846478872 0x10a43ae87650666)) (q (w 0xdf41a4827d0a16 0xad43b586470166 0x18421c83b701e6 0x123458c8c8286fb) (w 0x3cc3b583b706fa 0x144c58c437d8872 0xbcc66844299906 0x2cc40780590c6e)))) (q (q (q (w 0x18e421c80f30ed6 0x18bc1be80670852 0xdf621c80f30ed6 0x1d9420386b70edd) (w 0x15942368459091e 0xdfc1ff8b690c4e 0x4c007818b0162 0x1d843b3876b0022)) (q (w 0x1d741998439179e 0x190407080f304fa 0x214c13e875d0666 0x10a41be805b00ee) (w 0x16e3b580f30872 0x16c070c00f0151 0x38202dc37d01e6 0xdf2070c37d01e6))) (q (q (w 0x105407143ff801e 0x38c3d989d681c7 0x153c3b683510aaa 0x181424687730cfe) (w 0x33443ae827d0c7e 0x10a60b8845b0ed6 0x1c401a828b0c8d 0x16c21c80f30ed6)) (q (w 0xbf43ad405b81c2 0x155407180c10517 0x10a42a7876d06a2 0x1dcc302807702e2) (w 0x1d7413e863f0cfe 0x120c21c807519a2 0x16c668875d04fa 0xffc05880110026))))) (q (q (q (q (w 0x38403a804f0ec2 0x16e21c80f306fa 0x33445e7806301dd 0x3cc3b582a50556) (w 0x18e052809f0872 0x3bc0bf82431791 0x320c26c892900e2 0x10e4079876b0c7e)) (q (w 0x16c052827d068a 0x2e841ba409f8eba 0x38e246827c81c3 0x27e3ae876b013e) (w 0x1d7404f803501c5 0x18a04fc4390ed6 0x10e404f8be10066 0x320c28c406380b6))) (q (q (w 0x1d6a04fc07701be 0x5fc17e8bc9127a 0x1d74079800f00de 0x320c28c80d917c2) (w 0x10e404f80ab0066 0x13ca06cc0f30ed6 0x5c439f876d10d6 0x540458b910a9e)) (q (w 0x1841fc8761002e 0x135c1c6851907b2 0x27c05580d90682 0x2f843ae827d0c7e) (w 0x10e4079876b0066 0x19a030c06300b6 0x2f240bf809f801e 0x135c49480ef0486)))) (q (q (q (w 0x9f421c80f30c7e 0x16c04e80610622 0xa94668809e81b3 0x320c13e409f81e6) (w 0x1d7406c800f00d2 0x16c079876b013e 0x5fc038409f80c2 0x9f431f8c830566)) (q (w 0x18402d876b0622 0x27c05580770496 0x36621c806301e6 0x38e07982b501c1) (w 0x3044b0890909d1 0xad4285876501c6 0x320c3b3805b17c2 0x334403888530ec2))) (q (q (w 0x18412580d90eba 0x27c05580770ed6 0x7421c806301e6 0xd402f882880b7) (w 0x18b202fc029174e 0x10c402d86af0c86 0x3fc312405b80b6 0x18602d86cf0e22)) (q (w 0x1b3c030862b0ecd 0xe54236405b80b6 0xad4094857080c3 0xdd204fc44900c7) (w 0xa2c3ae40d980c6 0x13444e040e38c86 0x2b041cd87648253 0xe1c2d742438c16)))))) (q (q (q (q (q (w 0x7f41f3805b06ea 0x7f603186430eba 0x36213ec3950735 0xee46c9428b8252) (w 0x7f41218760856b 0x18c1ba80e30516 0x124c260808280c7 0x320c1a4851908b6)) (q (w 0xb9c200876102e2 0x326c1ca8ac1080e 0x182c48487650736 0x1abc09380d90252) (w 0x1dac04f80e300c6 0x7c40a981d280c7 0x27e30c83748107 0x5c206cc0b50a3d))) (q (q (w 0x166431940e38a86 0x54e6bf871e8253 0x7c637e80fb0fa9 0x1ea0fec61106e9) (w 0x1132121c43b049a 0xa2e24b82e70902 0x16c64d84db0de1 0xdf63b3845b05ce)) (q (w 0xe1e251847f0516 0x13ac22d828b0bed 0x1d821c6c4bd00b6 0x116c14583e78c1e) (w 0xe341c384eb06c6 0x282c3b7428b80b6 0xe2c145851b072a 0x272c1be428b88da)))) (q (q (q (w 0xa2e275876b0516 0x3863ad830701c1 0x26bc2fb428b8516 0x12f422d805b0ed6) (w 0x8aa145c4eb0516 0x8ae16680e9047e 0x2a211fca2d0ecd 0x283c4d940238046)) (q (w 0xdf60d78198859b 0x1f621c3c35506e9 0x3b41ba838d8c16 0x10a605f851e87ff) (w 0x350a218c4d11935 0x2b743dd84e3047a 0x18fc2c387f903fe 0x13b43fa864b0ed6))) (q (q (w 0x181c479860905ca 0x14ec29a83ff12ba 0x51429c8537068e 0x8f607681490296) (w 0x350c27980490e45 0x138c32581ff07c6 0x2b7417285870f76 0x14ec29a860711e6)) (q (w 0x51429c8537068e 0x1f9407681490296 0x1fd20a2c38d047a 0x5164ae81450c12) (w 0xd220a4c35512b9 0x257c1e18a010802 0x3c2a8896712a2 0x4b428c414b828a))))) (q (q (q (q (w 0x1274200423d87f2 0x3b44a888b105cb 0x514007801712ce 0xe36076849c868f) (w 0xffe00b800f12ce 0xdd221ccc9306e9 0x21843fd443b992e 0x10ec3a0876f0d82)) (q (w 0x240c613443b83fe 0x6e464985dd0822 0xd24429843b06ea 0x5407683ff0802) (w 0x5c4a8895f12ce 0xffe0a28149001e 0x1dd2208c3470c8a 0xdd2166c2cd141e))) (q (q (w 0xea21dc0ed1866 0xbb409080eb0376 0x122c21d8d870d2e 0x1d3c1ba443b8fda) (w 0x127658783748893 0x111407684610891 0x5c4203807d0876 0x257c1a389670122)) (q (w 0x12bc259895107b2 0x524007801707ae 0x2daa1ffc41107fe 0x51434b8c75118e) (w 0x2f7403a809d0872 0x10441ff80f31a8e 0x257c1a3809101da 0x259c1eb84af0966)))) (q (q (q (w 0x2760a4800f002e 0x3b404e82e510a5 0x3c00b895112ce 0x5c00a814b028a) (w 0x52e5148374813b 0x34ba172c15714ad 0x345408c81ff1442 0x5c00a8237114e)) (q (w 0x72433981fe868f 0x54076834703d2 0xe740a583750c86 0x5c00783d7068a) (w 0x52404e840f082a 0x10144a8434781da 0x10541a28341068e 0x18f44a84347813a))) (q (q (w 0x1f842dc87d487ff 0x10e666983748823 0x104221dc50b0fa9 0x10ec0b8807d14fe) (w 0xc7c51b848a8823 0x142422f832104ea 0x1d942298793088a 0x29fc3d387370fae)) (q (w 0xf6400a807d01da 0x10e4320800f12a2 0xf5c1ce82370822 0x540b8840701da) (w 0xd14207800f002e 0x2ef462c823d082a 0x524048809d068e 0x2441f289788123))))))) (q (q (q (q (q (q (w 0x24b46b1409d828a 0x24211ec71d0d72 0x12fc1ff43478116 0x1104212825f047a) (w 0x8dc04e80ed03fe 0x5241a38451002a 0x3b44c6409d8122 0x27604e8119047b)) (q (w 0x2741a3c5c312b9 0x1c4c08086d0813b 0x2740078966873b 0xb9a04ec09108a2) (w 0xffe048809d071a 0xffc228800f0865 0xf5204ec091013a 0x114400784331316))) (q (q (w 0xffe0a2809d0122 0xf5445880d107c9 0x3b41ff800f12ce 0x51404e809108a2) (w 0x1c542f888628123 0x3462578c58813b 0xd2c22883f502e1 0x1c521ffc40700fa)) (q (w 0xf74067440f9302 0xdd62ba83748823 0x10e61a284d50821 0x324a21dc6630ecd) (w 0x5141a444458bba 0x11460a288308693 0x272a229c1451161 0x51442544d9828a)))) (q (q (q (w 0x142e0a2885089db 0x119a246c1450919 0x5140a64467828a 0x14d60a28b40829b) (w 0x2c5a29bc145101d 0x5145a54539828a 0x123e0a2848e8a77 0x21322a8c145172d)) (q (w 0x51443b4587828a 0x16be0a288c68b33 0x320a260c1450981 0x51468f45b9828a) (w 0x183e0a28aae8bef 0x15e22a4c1450a91 0x51443c4579828a 0x13760a284dc8c33))) (q (q (w 0x269216ac14505a9 0x5146894625828a 0x18ae0a28ba68c4f 0xc52316c1450ced) (w 0x51441e4315828a 0x18de0a28b9a8c5f 0x259231cc14510a5 0x51444e4647828a)) (q (w 0x192e0a28ce68c93 0x1af2281c1450a05 0x5140874655828a 0x177e0a285de821f) (w 0x2b2198c1450661 0x51402f40ad828a 0x5160a289ae80bf 0x12763bf83070939))))) (q (q (q (q (w 0x112205bc0b70efd 0x112608b876710e6 0xe9c04b80730131 0x140458f82ca80e7) (w 0x26a439388651b26 0x16f438982e9039a 0x8141048201107e 0x25e320871f03d2)) (q (w 0x51c14b860f04b9 0xcec19b8a0a8133 0x1e9404384de874f 0xce419d892a89bf) (w 0x28940488b248c1f 0x1c5a29ac5350cbf 0x181c30744df89be 0xcec308897c8c1f))) (q (q (w 0xcdc22346638672 0x2c841a444478672 0x19be30787b08cd3 0x1632339c2e7084d) (w 0x111a2c6c339066a 0x198c3bb44478c2e 0x19de2a9899e8cc7 0x1a0619d83351031)) (q (w 0x29243d846838f5a 0x1a5649a88428d27 0x41c34bc63f0f51 0x255234ec78d0e2e) (w 0x10d43d146a58c0e 0x10d65ff864b031a 0x10d406080e50ded 0x300c1dc81f50616)))) (q (q (q (w 0xee438b878d0d3a 0x1a943a283a70f5e 0x1d14341860b0f4e 0xcec19a8a48886b) (w 0x53c5f585ba8d07 0x634154858f0d2a 0x1ebc34187ad03ea 0x1b5234ac2d30e8a)) (q (w 0x8540588255012a 0x116c2b0837b07fe 0xee42f785f30b9e 0x12a42a9818901e6) (w 0x73c0a782370b76 0x9e40fa830b0d2a 0x1ec434187ad0772 0xc2c18d87af0e8a))) (q (q (w 0x1d143d8827903ea 0x10d43d882790642 0xe9c3c681f50616 0x2564aa86a50e8a) (w 0xee20e7ca0b0f5d 0x19042a387b10c1e 0x1eb43d7865f06c2 0xcec19b86811416)) (q (w 0xc6e32187a88617 0x1e9432087b10b1a 0xc2e04a87450616 0xd8619b83351019) (w 0x25418587a30636 0x1ddc3068954812b 0xee46ce4095812a 0xc6e240865e8617)))))) (q (q (q (q (q (w 0x1a7a1ffc1f90eed 0xffe04a83ff0232 0xf3c1b184eb0865 0xd8c28543ff87fe) (w 0x254293849700a6 0x14c2a843ff87fe 0x10d604a81190867 0x1ddc22383d30f4d)) (q (w 0x1c5c04a83ff086a 0xe5c5e343ff89be 0x15ea21ac5c50b86 0x364c3d7885d032a) (w 0x14fc2df85590432 0xcdc19a82b9086a 0xce400187ab0676 0x104c3318095039a))) (q (q (w 0x1ec2001c7ad07fe 0xcd4524880d0d2e 0xc3d1833b066e 0x18fc34940038f5a) (w 0xad43068776832b 0x18243d74095812a 0x25540018607012a 0x85405a841e8007)) (q (w 0x106415384b70eee 0x1d7c1dc81170f1a 0x162c1a440958006 0x8dc59085cb016b) (w 0xc3af83b902de 0x25604a84010433 0x25604a84cd0431 0x25604a83a70f5d)))) (q (q (q (w 0x18fc11983b9039d 0x1d7c19d8337012a 0xcd40ca40958006 0x25604a87ad0676) (w 0xc3af8361093d 0x1e8a0cac0950f52 0x1ddc1838361070e 0x1ea4001875f032a)) (q (w 0x12f42a54095812a 0x73e173887e832b 0x1e9a10cc60b0931 0x17aa04ac09506da) (w 0xc3af82a7822e 0x1e8c1b087a8860f 0xc3af830706aa 0xe04a866f0c7e))) (q (q (w 0x25604c81630299 0xd0404cc41508cd 0x18fc2a3848f16ce 0x33ca0b1c2370772) (w 0xee42d081410032 0x58c1d782a9060f 0x119a19ac63f0772 0xcde0b1863f0d46)) (q (w 0xcdc1a283651569 0x12c20b1c1630772 0xcd40b18581068a 0xa2426e4163866e) (w 0x284c0df820e8513 0x93c2ca814a866b 0x7a433f854f0a4e 0x13842e4807100c6))))) (q (q (q (q (w 0xdcc00880070026 0xbdc6b480c1058a 0x73419a81430282 0x26c24080350762) (w 0x1a6c509409b824e 0x734093809b15ea 0x191204dc035068a 0x45c0c8819f012a)) (q (w 0x28a403789cc8297 0x359c00585150a26 0xd54047826b08ae 0x12142e4818d044e) (w 0x7fc0cf85c30b96 0x45c2b881910342 0x58c141849e866b 0x170c2ed851b0322))) (q (q (w 0x67c04a814b066a 0x25344f140958322 0x19c13681ff1a2a 0x1214471817f030a) (w 0xbc4514814d0b92 0x13c406680d705de 0x3042e18191012a 0x25615381170ae2)) (q (w 0x9a418f8125143d 0x7a4190826d04c6 0x73402e81a103c2 0x134428c40cd82d6) (w 0x52e2dc851881af 0x34aa0c2c0c30971 0x2ebc0a64283922e 0xa9e0d088e318be)))) (q (q (q (w 0x1b4c35980fd0e29 0x362c35540fd822a 0xc7e0b185e8822b 0xee42dd867706f5) (w 0x95c10a814f0372 0x17442f4433584aa 0x11c42fe848e866f 0xce6595836706b6)) (q (w 0xd9c2a383cd08b1 0xee4250433b9656 0xd86230883886b7 0x8da12ac0ed04a9) (w 0xe1e19c801506ce 0x35721d3c41713e5 0x3b42e943af81da 0x1bc02f806c8763))) (q (q (w 0x74a02fc3f90c5e 0x3b40e8406d81da 0x74e07681d483a3 0x95a0eac0ed0641) (w 0x3b418e425781da 0x94e0768252863b 0x13a212cc0ed04b1 0xc326432181da)) (q (w 0xffe001867887f3 0x196a19ec0030679 0xc00244178006 0x7fe07681fe800b) (w 0x2d2205dc0030175 0x3b448c441981da 0x10d60768970883f 0x542223c0030985))))))))) (q (q (q (q (q (q (q (q (w 0x3b413341518006 0x1206076850684cf 0x1d1a235c00308d5 0x3b42d9449781da) (w 0x12c600187c68953 0x16a208dc0ed0235 0xc06544c381da 0x6c607681b08197)) (q (w 0x14221efc0ed07bd 0x3b40d444df81da 0x90607682408353 0x27201ec0ed0079) (w 0x3b4041409d81da 0xdd607683748107 0x27a0fec0ed03f9 0xc039409f81da))) (q (q (w 0x1ce07680cc8007 0x16c2066c0ed0669 0xecc5444095812a 0xcd610a825481db) (w 0x13a625b814509d5 0x54a278c0cd12b9 0x104462c4153937a 0x7060a381c08823)) (q (w 0x1062283c101173d 0x21b448444199876 0x7fc12f871e8a13 0x1c7c43087e684bf) (w 0x1ab4355450b8d76 0xe9e31e83a68a2b 0x22ca29fc2e7096d 0xd2c4484547803a)))) (q (q (q (w 0x6e44ae447f88fe 0x1e6c1fd87148a97 0x15ac19f839887f7 0x15fc443863f0b46) (w 0x17240f084130a9e 0x4c0b48a910342 0xcfe11e8053001e 0x9b417e80db0d61)) (q (w 0xc361368117061a 0xe54246855f0a31 0x6740f085a30716 0x3dc2ec84d1029a) (w 0xc3407980fd0fe2 0x93c437826b0446 0x3c01f8169022e 0x129c19f8053009a))) (q (q (w 0x104a0cec00f02d2 0x18b407b8d9300e6 0x45c19f85c918ae 0x21bc0ce81a1009a) (w 0x9a40bf814c80e7 0x5a462e8c6703ca 0x5a4039885704d2 0x1cc42b8374833b)) (q (w 0xbdc6c8430d82d2 0x145c06382b10076 0xee4b3888512be 0x23a449383f30929) (w 0x138445c895d14e6 0x5c40b48c5d029a 0x132413142f78c7e 0x18fc0b482f70446))))) (q (q (q (q (w 0x164163851885ef 0x8f41d084d1080e 0x49c1318247048a 0x16608b82b10446) (w 0xf3445384d10969 0x7940bf826312ba 0x169c02c412782d2 0xbdc2c18127029a)) (q (w 0x7940f381170076 0x5c4044807d18ba 0xc3411b807310ae 0x6740478169002e) (w 0x14341c486248077 0x160c45381850a1e 0x79c42b82f712ba 0x7942b3808f0012))) (q (q (w 0x5c11b863f00e6 0xc340ce803b02d2 0x23c2a8403b8292 0x1ce1e8832080b3) (w 0x1472093cc8f1b19 0x21c12c41498772 0x1241f18308830b 0x5661048158833b)) (q (w 0x92a131c5fd0cfd 0x1c4a163c08b003a 0x160c21342f79752 0x30416782e70b22) (w 0x2a145148c971996 0x4043028d7f12ba 0xc36542895c8613 0x4046bf830905da)))) (q (q (q (w 0xc860ab82568613 0x3192184c6410611 0x6da19fc117123e 0x39e27c830901ce) (w 0x91e123823b0741 0x1b72184c43703fd 0x82464741938326 0xf941738d5e8733)) (q (w 0xbcc1998245048e 0x34b4320833f1a82 0xe640fe84490412 0x11241048d2d0efe) (w 0x3cc321844102a6 0x26844ae424581ce 0x332c55087d48733 0x45c02d871f0732))) (q (q (w 0x39c19f8d410476 0xcfc6a082f30666 0x8ee07380f30c82 0x109e1998c651af5) (w 0x39c253c74f12b9 0x39c27283988a1b 0x145e60982568a1f 0x257430385bb19a5)) (q (w 0x1434287818702f6 0x61e32180e70476 0x6340d283870645 0x35040f486050a02) (w 0x82c10681ff0c86 0x7fc08b85168477 0xc8c1c3849c8647 0x1fb20fec77f03fa)))))) (q (q (q (q (q (w 0x1fc0fe827f0c82 0x61c321823b0e3e 0x16c0738193048a 0x190c0a940e7822e) (w 0x190c22040e781ce 0x161c11e40e781ce 0x28c24384510756 0x34c05888d901ba)) (q (w 0xaac10b808b0152 0x39c1068313004e 0xcc2f240a381e6 0xccc152861301bb) (w 0xbd406e41879b4a 0x12fc21382a51a82 0x3cc0738643030e 0xf3a06ec4bd0146))) (q (q (w 0x61e01980ef014a 0x39a0fec3330c92 0x12f40fe81bd0c92 0x6f607380f30666) (w 0x190410e881719e1 0x36425b41fd880e 0x347461884a303fa 0x6f416982f305ea)) (q (w 0x45c02d84bd01ba 0x232467840d98146 0xbd468e84a30c82 0x28c08b82d305e6) (w 0x28c0a640dd81b2 0x3cc06e8333054a 0x14e40c341bd81ce 0x7f600e834315ca)))) (q (q (q (w 0x37419980e7037a 0x10ac6af40dd81e6 0x30820deca2b08aa 0x6f422880a70a6e) (w 0x18e403840a79456 0x34720dec0df0822 0x6f427080c7142e 0x294050845507ba)) (q (w 0x225415680a700ee 0x22c08b8333054a 0x28c07980e70c86 0x10a425640a181ba) (w 0x36945c08c31017e 0xb4c17982f51976 0x16c06c80dd0142 0x2b92050c0a3022e))) (q (q (w 0x61a052c01d06e6 0x743238ae5019e 0xbb463a80a50116 0xbb4152814d03fa) (w 0x3cc07380a118ea 0x22c51e40a18146 0x5341528075014b 0x28410580a301e6)) (q (w 0x3ec6a040a181ce 0x1152051ca670b7a 0x18ea053c3570f9a 0x265405c890f0e6a) (w 0x1c42ce83ab03e2 0x1144302803700ce 0x22c00e8647014e 0x3ec10580e701e6))))) (q (q (q (q (w 0x39c05083130146 0x28401740378c86 0x274c3934037806e 0x30e417b82dd129e) (w 0x11fa05cc6eb098e 0x13fc449871d08b6 0xb2c10a8252817f 0x55c05f8713033e)) (q (w 0x4cc3958cc10e4a 0x9b405c81ff0c0a 0xab408b805b0e3e 0x3cc01b820b0666) (w 0x28407383130146 0x2e041d040378c86 0x1c7431882e70b9e 0x131c56582d309fe))) (q (q (w 0x45c1758a8505ee 0x190c38f803705a6 0xbe205cc0a10dd6 0xdc05086430656) (w 0x1ec05240b98172 0x3cc0138cbd08fa 0x28405180e70556 0x17b43f440bf8c86)) (q (w 0x2de05b86fe81b3 0x28406ec0fb005d 0x2fc17580b70172 0x284321811700b6) (w 0x2de05c803705a6 0x28406e86430731 0x1ec05440b98172 0xaac013808b0bae)))) (q (q (q (w 0xbac05180f301ce 0xdc32180a10172 0x9340524027816e 0x268407d8a84806f) (w 0x190c050895d0936 0xb9c01b83a080f7 0xa943038a29044a 0x9c03d80f312ba)) (q (w 0x334c4ae403781ce 0x1dec04583390147 0xdc07d8605044a 0xba41998209005e) (w 0x9c0a382a500f6 0x190c07380f30142 0xbcc6508332804f 0x9c6a380f3054a))) (q (q (w 0x116201bc0e70c86 0x2b429c8411001a 0x22c1a184330152 0x112408286c080f7) (w 0xae446980971352 0x10cc3a4833303d2 0x3bc1de88db0116 0xa9401b807b1a72)) (q (w 0x3cc0a380e700ea 0x190c0138d4705e6 0x11b42098196812f 0x236c04b80c7034e) (w 0x3bc005800705be 0x1ec054856b01d2 0xdc320808b0686 0x51c152807505e6))))))) (q (q (q (q (q (q (w 0x351c07380f30286 0x53201bc643004e 0x8e04586490046 0x1144055800d08ad) (w 0x3bc04580230072 0x9c6a380e701e6 0x8a01cc0370c86 0x39c079803905ea)) (q (w 0xdc32180271a8e 0x121c0458c5a8047 0x39c0798539006f 0x8c32180271a8e) (w 0x1ee30280ce8073 0xd8c1d6845108ad 0x8c01c807b0116 0x22c073402381ce))) (q (q (w 0x18629c80608073 0x1ee3038c971452 0x41468a80610d81 0x2574303860900f6) (w 0x351c03b83430692 0x39c01180270c86 0x181c19c8cd28047 0x190c011803912ba)) (q (w 0x8e32180230892 0x9e03783b700cd 0x7fa01cc339066d 0x15e407e809b034e) (w 0x1674275848309b2 0xb464d853f1372 0x1142030c2e70046 0x1844238c230a8e)))) (q (q (q (w 0x13ac01180f308da 0x121c42340618b3a 0x13ac03086270a72 0x19f2030c023005a) (w 0x18203dc0351022 0x6fc0a640618c0a 0x25e03880eb02fe 0xd240a6835d126d)) (q (w 0x1a2019c0350066 0x3cc3ac40a1879e 0x14641a1862a814b 0x8c07980a51846) (w 0x18ac01080a0814b 0x29442380fd0a32 0xcc2050c02301e6 0x841c4882f045e))) (q (q (w 0x146426b862b06ba 0x8c079884701fa 0x37c01b402180c2 0xca01bc5190c56) (w 0xb1c05880ab00ee 0x22c01b8c23003a 0x8c07980a10042 0x22c00e80a68043)) (q (w 0x3cc01080f501ee 0xca43f340218046 0x31c04b886e8067 0x134038869b0b92) (w 0xa4c01a80f300d2 0xe44ae40379846 0xdc02d884f0066 0x18460283730872))))) (q (q (q (q (w 0x7fc03881e90116 0x74034804f009a 0xa4c228803501e6 0x8424180231846) (w 0x26c03c867c806f 0x1c402681ff0d36 0xd4313847900d2 0x211c01084d901fa)) (q (w 0x8c01b80f501e6 0xe7c23b83be80d3 0x53403d80c710ae 0x1c50981c1041e) (w 0x2dc4034801f0016 0x11e426c8627006a 0xdc42380f501fa 0x8c07980610042))) (q (q (w 0x3f458e8c22803f 0x86004800d0046 0x7442389c90b71 0x8c00680090042) (w 0xd1c1f24009803e 0x16e423c8a75081a 0x3600f802301fa 0x7940f3817f0c6d)) (q (w 0x840eb81fe8043 0x2c741e7834b0032 0x1fc412580b107b2 0x2ac03b85b908a6) (w 0x2407984830116 0x29c011800d003e 0x3cc006808b0906 0x26a4248400d8012)))) (q (q (q (w 0x5fc6b386370d22 0x64013802103d2 0xf3c22b83491166 0x2c405580770686) (w 0x7c1ec80f3058e 0x22c61182930012 0x26011800d108e 0x191200fc87112b9)) (q (w 0x3442380090912 0x23ac3d040098046 0x102408185f0801b 0x16bc10b85ec8047) (w 0x324c2ee872f19ca 0xccc0868bb6804f 0x177401385af0dca 0x9e079895d1926))) (q (q (w 0x1cbc67282ab024d 0x9c6498445065a 0x1242013c4f90922 0x28040e1403789f2) (w 0x18e429c80111556 0x134c47880eb00ce 0xb3c422801d16d6 0x41417680c10d82)) (q (w 0x13e439380d9010e 0x45c3b7802701e6 0x5c4320880308c2 0xdc64985e90012) (w 0x1b940808726804f 0x17ba013c95d004e 0x27c223859704e6 0x200c452846f0b56)))))) (q (q (q (q (q (w 0x1efa01bc7f30e76 0x30429f406199ba 0x12f45b187070946 0x1a601384f709b6) (w 0x16241f18037166d 0x11a420b865d0a46 0x1fcc0348a9708de 0x200c21f876f004e)) (q (w 0x45c3fd88a50a4e 0xe201bc641071a 0x116c03040398116 0xb9c045852b142a) (w 0x60c01b838d004e 0x1860138a2c806f 0xdc3e7896b0fba 0xb6c094833c80d3))) (q (q (w 0x1c614888c50ce2 0x117c03882351749 0x21a427b817308ba 0x1cec10e8a6b04b2) (w 0x24c18880270fe6 0x1dbc04385c50f0e 0xdc3e78727022e 0x1dbc1a9878680e3)) (q (w 0xdc3e78727022e 0xfc41b583ba80f7 0x25e26284470962 0x147c16d82d90c9d) (w 0x9640b980970176 0x1e1c10e807100f6 0x21c01387f30e76 0x45c3b780370f9e)))) (q (q (q (w 0x1a1411540718e4e 0x190417680c11006 0x1f3c08b80270242 0x1c60348071006e) (w 0x9c03889770e0d 0x13da038c0370f9e 0x81410b407b804e 0x3ac0dd8ce5034a)) (q (w 0xbb40608225059e 0x257204bc1211996 0x1c1c04b809b9926 0x12f40388069098e) (w 0xdc3e7896b00f6 0x1b94239893e806f 0xcd40dc4069806e 0x1efc21b87fa80e3))) (q (q (w 0x1a40138cdd1126 0x1b94320880304fe 0x1a608b876f006e 0x1904401847300c1) (w 0x13da030c0370dca 0x6e4160892f0c52 0x954465821502a2 0x1ee03f847304fe)) (q (w 0x9fc1dd800309ed 0x1cec03d80bd08e6 0x1a40ff80270fe6 0x1c9c03f86411006) (w 0xdc37281170ede 0x1e1c0ec8cca8007 0x45c3b787270006 0xdc37286411006))))) (q (q (q (q (w 0x131c03087dd0e0e 0x1904401847309ee 0xe01380370dca 0x7fa01bc12f12b9) (w 0x66c0ff40618e5e 0x1ee62f81fe80d3 0x7fa04bc8e303fd 0x85416b409f82c2)) (q (w 0x2860ab86d904b2 0x7fa052ca2912b9 0x46c0ff40a78942 0x2de15381fe815b) (w 0x137205ccaf109cd 0x7fa05dc28905e2 0x100429940bd856a 0x31e1b687d4817f))) (q (q (w 0x274a05cc0b90e3d 0xc7c4ae40d98402 0x4e409b81d281bb 0x39e10189d281bf) (w 0x1a62074c4610ce9 0x1ed2075c52307f2 0xc6452b40f58c16 0x21c19c817081ef)) (q (w 0x13fc3bc410d80fa 0x49e460823e8237 0x5c2094c03b03fd 0xee411941438cbe) (w 0x332446f84fc828f 0x2574438814703fe 0x46c27f877f07c6 0x116c5a381708237)))) (q (q (q (w 0x1f843da8cdd12de 0x46e08d87d50f92 0x21c4086c10d0199 0x1d6c416815192ba) (w 0x46c27f83470f16 0x9e40a84161868e 0x46c0b087e10eca 0x58c00f411b868e)) (q (w 0x46e1a3811b02a3 0x51c0b0c87b03fd 0x5d40b0417386aa 0x46c1aa834702e6) (w 0x20b4086895c82c3 0xd1c0b0878b0eb6 0x130a086c01f09fe 0x1f540be81710bc6))) (q (q (w 0x1f8413c81630772 0x5840868765003e 0x7e19283470236 0x7c1a3815110f9) (w 0x544301410d89fe 0x7e00f8347021a 0x1b4a086c95500b5 0x1314245411b8a0a)) (q (w 0x11ac065415187b6 0x544140864f0197 0x5ce33d8b6e82c3 0x5f60b8817588c2) (w 0x133459a80d108cd 0x50467c40d18772 0x5bc11b8cf3060e 0x51c1dc8a5f072a)))))))) (q (q (q (q (q (q (q (w 0x51e1ba801f0283 0x14620b7c4010291 0xec416684230d1a 0x20b406d86b10b72) (w 0x34417e878b0eb6 0x5c40b78467080e 0xdd40a383b90946 0x3463ed8645003e)) (q (w 0x36e06881070731 0x344081849512b9 0x1304250858a828f 0x5bc0a385b90a32) (w 0xbc26880f30282 0x7c06880f901b6 0x7e3ed83750772 0x3462978531134d))) (q (q (w 0x116c41c859d0709 0x7c04d40db8cbe 0x26e09b8300803f 0x1334267814505a9) (w 0x3e430c846c81f3 0x23c2a440f98cbe 0x516667896e8283 0x32ac13482230041)) (q (w 0x51e0ff808f02d2 0x5fe42f81690041 0x5a40bf822304d5 0x5fe1118b0082d3) (w 0x18020c3c43303fd 0x1d44236419785ce 0x270c22c85390696 0xb9c0a0808f0186)))) (q (q (q (w 0x21a43878cd88187 0x116c27541418346 0x1d9a0d1ccdd0337 0x1340ff41a582ea) (w 0x65c6648146809b 0xe2c0a04147807e 0x51c06141418792 0x8f44ae83550ef2)) (q (w 0x5a40ff40c386ea 0x1f40a0803f0e72 0x1e2c4d08a1107e2 0x5c433587790f0a) (w 0x4205414186aa 0x105c343868f071e 0x51e6a584f30746 0x7fc18286210805))) (q (q (w 0x50464987850076 0x7c3c5895d0186 0xee0fc823d06ea 0x257418e861d1799) (w 0x7e400f803b105a 0x30e1e9817c8077 0x1f6a02cc05300b1 0x41c051403b8076)) (q (w 0x1e2a0a0c01f0076 0xa3c4d841698c1a 0x324c06b845b091a 0x18c2a181fe82fb) (w 0xda4044800f0042 0x10f43ef80ab0166 0x144c2dc840100ee 0x740b4855502fa))))) (q (q (q (q (w 0x3cc24a811114e6 0xb4268800902e2 0x8f40a089270aea 0xec08180ff12ba) (w 0x195424a401f803e 0x25740a0801f0222 0xec07f810301e6 0x7ec0ea401f8fb6)) (q (w 0x1de1f187788077 0xffa01dc2750075 0xe3c34483c7069e 0x2cd425c40ab8a5a) (w 0xf8c0cd88388167 0x8f403e85d08207 0x446043817106ea 0x324a0a0c35b0891))) (q (q (w 0xc587417d86b6 0x74c15d8258832f 0x53c59080b48337 0x65c1dc816f0336) (w 0x2d60ff81170c2a 0x45c25183b91925 0x5c403b896e8337 0x2d43c5877f0336)) (q (w 0x25740be81ff0092 0x44411e83750c86 0x2d4539895c816b 0x2d608b80e10c82) (w 0x257430a830b032d 0x38627c8375016a 0x4461ba817d12b9 0x1e2c0b881751925)))) (q (q (q (w 0x2d408880e112ba 0x25741858b0e81c3 0x4461ba80b50282 0xa070c64301c2) (w 0x50624e895d0c2a 0x38407c80db0221 0x190411e8375016a 0x36e55384c0816b)) (q (w 0x1fa2070c08b1429 0x540584027804e 0xa40a7825704da 0xe5426083491642) (w 0x8a40dc40298772 0x16c4aa80f9888a 0x2ca088c0b5022e 0xa61dc80870052))) (q (q (w 0xa452f84b30291 0x240b880f302de 0x414358811700b6 0xee405a877f073a) (w 0x8f40fc83750222 0x1dfc08286b102b2 0xa632180b503f2 0xf5a001c0030fd1)) (q (w 0x299422c40b5977e 0x212203ec2e700fa 0xd2c53989f3032a 0x249c0b48a490346) (w 0x45c25182e70a36 0x29ca088c0250052 0x249c0b48c0b02ea 0x21c0148171004a)))))) (q (q (q (q (q (w 0x334c453811102e2 0x333c1b041118052 0xa2c3b9817102ea 0x185c08887670eca) (w 0x45c4ae8611004a 0x4f407541118282 0x44408b810c81d7 0x23742ef8348821b)) (q (w 0x18340864111914e 0x101c25e83a6821b 0x128c28d807c827b 0x30c453407d914e) (w 0x2574012878b0efe 0xdd403e40c3821a 0x45c3ad808702e2 0x1e2c01487850aaa))) (q (q (w 0x1f6086895d004a 0x1de43bf81a3114d 0x506086895d0186 0x5040b88a11198d) (w 0x30c3bc807d06ea 0x9401487850efe 0x2574649810d12ba 0x229c31a8d9c80fb)) (q (w 0x1e14061c1ff02ae 0xc425280aa8283 0x22ec2968421074a 0x1dc6648b3719ba) (w 0x1e042b681410ef2 0x943c585550efe 0x1f40ff815712ba 0x4343c281170eb6)))) (q (q (q (w 0xc64ae8c930052 0x1ac40288bab0221 0x4343bf8575020a 0x1e142aa80c312ba) (w 0x1d6c012878b0052 0x25740868031022e 0x144605877880a3 0x943c580290f0a)) (q (w 0x1d6c0048171010e 0x4343bf8031022e 0x257408b80f912ba 0x1432840258c86) (w 0x9454240058096 0xe441d9846c804b 0x944ae40298aee 0xd4406883b4804b))) (q (q (w 0x117c22e83e3166e 0x116c32f881c8063 0x1c1402287528097 0x193a022c6f90d52) (w 0x12c659405184e2 0x1de0ae81fe8097 0x7fa03ec1a103fd 0x5b40ff405380a6)) (q (w 0x30e0af81fe8157 0x7fa068c88303fd 0x79c0ff40f983c2 0x4360b581fe820b) (w 0x7fa088c20503fd 0x76c0ff414183ba 0x56610381fe8293 0x7fa0aec20303fd))))) (q (q (q (q (w 0x234c0ff415f9322 0x5ae2d781fe82d3 0x7fa0b6cbd703fd 0x2a440ff416f97b6) (w 0x65642b81fe82fb 0x7fa0cbccab03fd 0x35dc0ff419b9722 0x69e29281fe8343)) (q (w 0x7fa0decc8503fd 0x32240ff41c18466 0x75e39681fe83a7 0x7fa0edc7cb03fd) (w 0xa1c0ff41dd89ba 0x7965dc81fe83c3 0x1dea0f3cb8f03fd 0x34b40ff41f1839a))) (q (q (w 0x49609281fe83f7 0x7fa0fec76303fd 0x244c0ff420189f6 0x4c609881fe8407) (w 0x7fa102cc8f03fd 0x364c0ff4207946a 0x43e08781fe8413 0x7fa107c47b03fd)) (q (w 0x7340f941198232 0x10e02181fe83e7 0x7fa10ec2bd03fd 0x1940ff42238472) (w 0xf60e6803c80cb 0x97a05dc0bb03fd 0x840ff41cd839a 0x8a656881fe8043)))) (q (q (q (w 0x7fa06cc0d903fd 0x39c0ff40b5816a 0x16602c81fe81cf 0x194a0ffc00902e1) (w 0x1cc36b422b8ade 0x116c231814280e7 0x9400f830c8287 0x961738a46803f)) (q (w 0x7a08dc59f0235 0x4f425c401f8b0a 0x206209ec3971332 0x8be3cd824f1a9a) (w 0x16ea119cbc50ab9 0x291211cc14f0aa6 0x5320c4c3b90312 0x92c494817b82f6))) (q (q (w 0x163c1b8423b8162 0x91629d80ae847b 0x3372126c6cd166d 0x224a129c7611182) (w 0x44e39581130ad2 0x1d92065c1510195 0x104c104415186da 0x30c07c4255803e)) (q (w 0x140412fcd1d0222 0x7c104807d00c2 0x1b344b389e484d7 0x41406080190526) (w 0x9ac3ca824f016e 0x9ce00f807d04aa 0x1f41cb80530169 0xc4432240b5803e))))))) (q (q (q (w 0x1b34450427384e6 0x2dc1f180c10526 0x93c3c787150f2a 0x1ad2140c01f016a) (w 0x79402682d311ea 0xc0a143c01f016e 0x5bc06081e90d42 0x1904140807d050e)) (q (w 0x7c12a80b504e6 0xf343a4811e850f 0x2dc0f3803f009a 0x16d2144c01f016a) (w 0x16841818b5b05a6 0x82403e81690b46 0x1c92147c01f03d2 0xa3c1c58aad1a0e))) (q (w 0x5c44ae8cd307c6 0x5bc060802f034e 0x82403e82870512 0x95413986410502) (w 0x281803e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,128657894416490),(2,23575307996200166655909898),(4,1761313),(6,1116998270905679905),(15,186),(16,833264898251276334),(17,74960485185565614680776737),(18,986406529787314290),(19,128657893703713),(20,8523382168583600185458),(22,105563586183201),(23,1277980),(24,262474421747429418180085932064),(25,1035951072483262497),(27,15705161806),(28,1040449721691234418),(29,35737819226144),(30,864770296446763022),(33,69823841746828046554710062),(34,69520835389040256279240732),(37,9150593980686123450457),(38,9731956782),(40,1012665177384107977171185975321),(41,13892706350),(43,544992184458731567),(44,118211393019950),(45,12214255649),(46,127005874454574),(47,68009715026031669142495374),(48,106115422855214),(49,123707273224246),(50,9150517408498549981230),(52,102815948431406),(53,128653062004760),(54,26391433494542),(56,1053909936528351254),(57,981897978665771032),(59,100616656707630),(61,842268248410013742),(62,129205167022126),(65,56628003282958),(72,14161666199),(74,842273747042017394),(75,1058448728111824942),(76,74962071826273027374088306),(77,35737282363427),(78,9150449851747105243166),(79,1121523314097201198),(80,31133049962387730183086102),(81,15436873824),(82,1785886),(83,136354945843246),(85,15503515694),(86,8670811923511693918240),(89,1058470171944501402),(90,129207314800686),(91,1058448727105191982),(92,69521499696975555110092825),(93,68613440102104832433602606),(94,1058472918575366190),(95,1121520566727778418),(97,11342766126),(99,15034171488),(101,15052993577441346977817),(102,69820004526785198222139414),(103,995415378846400626),(104,127558852591662),(106,436899746691670033),(107,8302021240248908120221),(108,129205569691694),(109,74962071826276326110314610),(110,127008694288498),(111,3154403342),(112,1040449725517127833),(113,7895674894539085504559),(114,35737282281501),(115,129204227285038),(116,4464548962835020308511),(117,513468638280433674),(118,8154384206473894936712),(120,107),(122,119860592861262),(123,26296534901072686882234399),(124,96768433111086),(126,105563317993505),(129,66196621237316331558404127),(130,93469629595694),(132,999489),(133,1053965472737747040),(134,127005875298350),(135,8671005648673207074862),(136,106114751733806),(137,9150269664333985751070),(138,5313126211824027680782),(139,1581239),(140,129205166858286),(141,4665484109443462284756901238931511),(143,8080619744874296107022),(146,6899906540715874902062),(147,74961665921322412633669664),(148,129207717257262),(151,128656685883470),(152,842252847998574622),(153,1916958),(157,30239724167190),(158,4766908537162942745316768503562271),(159,891791900586811473),(160,94019452526638),(161,1040445319886348313),(162,62266394869985119838847008),(163,10414381245691157762234005507336718819952343302158),(164,97317987409966),(165,8302025743848803926161),(166,12081004712),(168,14631223350),(169,123155772538913),(170,1117015865776078881),(172,97318121644078),(173,128658296496230),(174,97318390079534),(175,93469830922286),(176,16617317536657175978114537074037358617),(177,1058472921126355058),(178,15704719384),(180,1062978718233223214),(181,106114953125934),(182,1040428282355720238),(183,11812552750),(184,1753174),(185,8670956116767847153696),(186,71032472508575398627041312),(187,297137347494716231541116469282),(188,127006882013353),(189,101716906573991),(190,8670987648019868377134),(191,824258247879999602),(193,1917146),(194,391843407506751519),(195,118211392749614),(196,1117021915707416690),(199,463924093772226574),(200,128657491681403),(201,118207701319704),(202,1058448727910498350),(203,118209782366254),(204,10994736881380184383498),(205,11812397102),(206,66196436693304503045455903),(208,96768365805614),(209,8080642240883341254688),(210,4766920920192068795659880403222560),(211,8670956121171933675566),(212,614087780985137541250898649135),(216,93468018352177),(217,129207784661199),(218,2434141716387387666637115038695458),(219,14630977560),(220,15704932475),(222,8375664084310824402990),(224,1117019716348993582),(225,8634112167668318134343),(226,842273747243212914),(228,105562780344367),(230,8486511180288147324975),(231,1058466323385409650),(232,26391433527310),(233,113810863341614),(234,35737886392352),(235,1058448727910522926),(236,806210857444040729),(237,842268247806033966),(238,6936818037214422122542),(239,1058470170803470504),(240,1121523315976249390),(241,1117015862554853409),(242,1058449279075696686),(243,1058448728715903022),(248,8633923006042299793455),(249,69521499697006893943414831),(252,59),(253,129205167063086),(254,127007485935662),(255,704545),(256,70729281701413509856714798),(257,113811266019374),(258,96768365830190),(259,1058455326389551150),(260,129207784398894),(263,71031476294351467270324270),(264,3800281511003024515094),(267,7121285482350571135129),(268,12885647407),(269,3579078225697653907481),(270,9150427327159079993390),(271,2312442300355490579888528234397714),(272,62567150477271541508997142),(273,1116995521522630702),(274,102816485367922),(275,102816619585650),(276,1040437628204556334),(277,10662731543242737508390),(278,69521277962247903201845262),(279,39050737872671049852971646271491596335),(280,57181114851376),(281,71032915316054894205812850),(283,1058472919313989746),(284,1058472913676345383),(285,5030572429837740257951814373261448),(286,586819850159251213983458623522),(287,8264961050187745640480),(288,465521975853646970280265039886),(289,16442949781),(290,75263159371339193765757064),(291,115461137539186),(293,7969808679346279465096),(294,7084252339177953689632),(295,1058451475145834560),(296,117659959230487),(297,614085967227581340716743704608),(298,129208052244526),(299,30790016876566),(300,30239925518358),(301,136355146326136),(302,1121499123901980838),(303,8375691103159809556526),(304,8486367044206531452959),(305,15638143153),(307,9150404799259365212192),(309,129205569208366),(313,9150643532931241041966),(318,8670960626971792859293),(320,8671005665717784002592),(321,69520835506110756309753871),(322,941305654273114137),(325,986406528108871734),(326,4464503909245218185241),(332,1017933926738837618),(333,1013393482733314071),(334,8301854571868054609943),(340,1062978720179241074),(343,1116976276981882910),(344,105565264421008),(347,1053962171786944566),(351,1008919572671488015),(370,3800421123141765816351),(371,120410953375858),(383,614080523592941266038633717791),(384,35737282363430),(385,35738154827808),(386,35738154819616),(388,136354945687598),(391,117661637238967),(394,8670956116774760177821),(397,1121523315909517519),(398,35738154893344),(400,463901551636111382),(403,1008919579114192929),(410,98410049232918),(413,1040449723436286066),(415,9150454350406313246865),(417,14430052505),(419,1785971),(420,14228750536),(422,436896997912944662),(431,9150449851753614802974),(438,91),(439,869297544567668850),(440,297138254189013385769539436578),(444,896264710197075993),(445,134155586650226),(446,10994750418568285085706),(448,63173790476717909945294998),(451,129208120172658),(454,1917043),(457,134155586912370),(461,990912328102273181),(468,53331481722912),(471,4464575984431777832985),(472,544971293066715168),(476,129208120270962),(477,53332220182560),(481,15705333875),(482,43985767317518),(485,1116998272919207993),(486,124808731189362),(487,14497276047),(488,119856968982552),(495,71333006696401531641987104),(499,8265069186606581596192),(500,15704973435),(501,1017933376915914866),(503,123709756661965),(504,48384350666774),(505,463918595676823569),(506,47834259308566),(509,8486367044205525196864),(510,8154402232965555208239),(512,120410819158130),(516,9150449851753615007760),(519,9150449851747977658398),(521,15436898419),(524,29319698144468331879849998),(525,1017933926604423282),(527,544983387358937113),(530,14631223326),(534,15503999127),(536,1013430326775996573),(538,90068884532268669761585190),(541,8265123229802110042144),(544,123155504037921),(545,8634085138373972074527),(546,15704957051),(548,128657894416480),(549,53332219789329),(550,1117016966630621298),(551,53331682918429),(552,119311441690777),(553,123709286916303),(562,842273746773524594),(565,15052993577442018426905),(568,1058473471284658290),(570,981890281547448353),(576,69823804902845401920643094),(578,102816686727282),(581,53332488618016),(582,123709622419609),(583,9150643533479386071154),(587,481929143748124689),(588,12885901359),(591,102816619053134),(595,15705309280),(596,4464512930189375045664),(597,36574212369422328770519078),(600,15052993577442018517068),(605,1121520564580032626),(608,1058472920589369458),(612,1117016964818419826),(613,9150602976892477169778),(623,91268995096625),(625,129208187412594),(626,7121285486749087408273),(628,8302021239699286474866),(629,120411020517490),(630,1117019716349132998),(631,67075511279647),(632,8522940760284646006806),(633,463918595744325646),(634,842274297670320242),(635,53332488683552),(640,869297544567799922),(641,5030619478209210702634636330721344),(643,436896997979709465),(644,70728875616289225422979103),(645,8486511159394204835887),(648,7896134305131719491634),(650,648571678829576222),(656,101709188030496),(657,194621209395299),(659,15705358563),(660,8670816494190054449266),(661,986407080079573106),(662,53331616153614),(665,1121520566325100658),(666,1121523315238363340),(671,990912328974418034),(673,3837386685927263756335),(674,986406529921523826),(677,1917106),(678,15503155230),(683,9150621001730507857950),(685,1017916332539568242),(690,136355080093896),(693,136355079848104),(700,1058469622188793970),(702,8670983144970466771151),(712,8670956114024571551858),(713,123159932805150),(714,292764215570325529),(716,986402131404865678),(718,120410952818802),(719,8486466157489234174016),(720,15906472108),(721,129206173704365),(722,9150512907648506642489),(726,136901412257846),(728,842273747041992818),(731,6936818044912748806259),(732,123709286916241),(736,842273197286178931),(737,14630740083),(739,1121516718168154226),(740,102816619290738),(741,109413957820530),(742,8523287577596651708530),(746,1013430327111262322),(747,968391028141899890),(752,8634062633025789968498),(756,15705260155),(762,53332219764761),(763,842273747646120104),(764,1058466322915647630),(765,121502545084448),(769,1008926176184057889),(770,115),(783,7121285486748886106257),(796,116562259992721),(803,118211392749713),(804,106115288629401),(805,1058466322848104590),(807,15089887040847405711394),(811,14647165183078376472610),(812,1053962173465026702),(815,127008090284239),(816,1117012562409168989),(818,11031603344631304355874),(820,1040455772965273766),(822,864795044317896860),(825,1117016967100424306),(826,396364600662482975),(837,950307354829053983),(854,53332488224785),(870,864776896872423488),(876,3800470679781707800623),(909,9150621006135801724958),(932,123159127916625),(933,292764215503216665),(935,128657893843040),(938,436899746691670041),(958,8486367031561879601216),(961,14631305280),(996,981897974974726225),(1016,927847086018904097),(1033,15705047104),(1037,1117019166458323040),(1039,1058459725644046478),(1041,113256207884318),(1043,8523332624587973640208),(1052,436897547735531551),(1053,6714907602646726852633),(1059,123158188458017),(1060,1058466873409683663),(1063,644071375254192175),(1066,13960339658),(1069,463901001410535466),(1072,463901001343295505),(1076,544988887400505376),(1077,927841582420713487),(1078,391858252256043039),(1079,12349530255),(1085,8187813935),(1088,1116992773347090489),(1090,1013423728900579470),(1093,216198623455862798),(1097,66527366414392),(1101,292766964349403167),(1103,8043465016612944609304),(1104,436899746758787103),(1105,69520835551190734189494319),(1117,211692274780987406),(1118,127008761258153),(1120,9150593984536427307062),(1121,9150593972441799458873),(1125,252231818252902422),(1131,544971292731105312),(1134,1058466322848489614),(1143,292764215704543257),(1147,292764765326147615),(1149,1035951069798907937),(1152,116560246309013),(1154,66194370657973198062354454),(1155,216198623187427342),(1156,128655075270710),(1158,58829241327663),(1159,123159933321309),(1165,127007553347726),(1168,59380607754287),(1170,463901001410535438),(1175,544999333096251417),(1182,102816753819802),(1188,9150639008432972570679),(1194,999479),(1198,122),(1199,113813212414094),(1203,1058466322848465038),(1204,74961887300244805339791407),(1207,544988887064903712),(1210,963836847220981792),(1227,8043744286519219970071),(1237,8265123235299668262944),(1240,1058469622188753101),(1247,8670987648019868516524),(1262,869297544030929050),(1263,539769061058762446553242501160),(1264,43435675607057),(1265,119859653337152),(1267,8486186851289478258712),(1268,252231818252902425),(1270,391843957598208031),(1272,3800281511003024515097),(1275,9150593980134220038176),(1276,4538335941879778246681),(1277,436884901741330463),(1282,9150449851747172352030),(1284,123159933050976),(1292,15637020720),(1294,292764215503224857),(1296,8486484158688973414439),(1297,292764215570333721),(1299,111606940426310),(1300,14630739998),(1308,252231819058208790),(1319,1035927976699158551),(1323,391843957598109727),(1325,1058466873409683661),(1329,927847082864812096),(1349,8154420235271450837128),(1359,136901480038553),(1375,15234588746),(1378,15089887047995372142626),(1397,113813010702478),(1400,1035941169831927838),(1407,129207314800721),(1421,35737282363406),(1433,544992186270670873),(1435,53332488609824),(1442,1121523315976560841),(1454,977334450822316063),(1455,292766964349526048),(1463,129207314809039),(1468,127007553347729),(1473,114363102470286),(1495,102816485294234),(1496,986394433816969373),(1526,85771571437601),(1535,1058470169796755610),(1537,15503999119),(1538,14430126223),(1539,896272957272678447),(1541,4464575989931483717654),(1545,8486511180284925698087),(1548,79170139185167),(1549,113259361722383),(1550,57179906637841),(1551,292764765259038751),(1553,123158188392481),(1554,136355079921832),(1556,927847080649941007),(1568,1117021365079072888),(1578,102816753819818),(1590,1053962723422486682),(1597,53199082463666751791022216),(1606,66527366496294),(1611,15704481822),(1617,9150620994032718315568),(1625,1117015867252736089),(1632,129208119345182),(1637,986394433817034909),(1641,126458870587488),(1645,35737886384160),(1646,53332220174368),(1654,927820694585720865),(1671,66498041368780108440174737),(1674,119856432111632),(1678,124806650757288),(1682,126458467934310),(1685,8486430115490425069607),(1689,3800466176182080233497),(1691,128652525133840),(1698,9150620988537844391975),(1699,123155772473377),(1705,355810761995763743),(1712,292759816852725774),(1717,1035911484024561697),(1731,1116978477548707933),(1733,463918595676708878),(1745,58337054090517622958440584),(1751,3800425643785433899033),(1756,127007485730897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x308c060804d016d 0x9543208281005a 0xe34139c01f04e6 0x2fb407d81308503) (w 0xa1e5d8801e81f7 0x7a07dc0fb003d 0x89400f42898b82 0xa3e174801e844b)) (q (w 0x7a148c2ef003d 0x1f400f419f833e 0x306060801e80fb 0x7a149c2c9003d) (w 0xbb400f42a5858a 0xab6165801e854f 0x7a15ac2cf003d 0x7e40cc42b985a2))) (q (q (w 0x89e113801e8333 0x7a034c069003d 0xb0c00f42bb85d6 0xb06178801e857b) (w 0x7a161c465003d 0x5a400f42c5890a 0xb1e5ff801e82d3 0x7a164c4bb003d)) (q (w 0x5f400f42cb93ba 0x6560ca801e82fb 0x7a03dc07b003d 0x315400f42cd927a) (w 0xb46265801e859f 0x7a16ac5f7003d 0x7e421a42d789ea 0x69e0d3801e85b3)))) (q (q (q (w 0x7a16dc529003d 0x6f400f42dd8ab6 0x75e0eb801e837b 0x7a0edc1db003d) (w 0x187c00f42df89ca 0x7760ee801e85d3 0x7a10bc217003d 0x16c400f42eb8736)) (q (w 0xbbe2db801e85db 0x7a0f2c1e5003d 0xc5400f41e783ce 0x7c60f8801e85e3) (w 0x7a0fdc1fb003d 0x2b400f4097812e 0x186030801e815b 0x7a092c125003d))) (q (q (w 0x97400f42f3893e 0x87e0fc821e84bb 0x7a17ac5c9003d 0x4c400f42f78b96) (w 0xbe62e6801e8263 0x7a0e2c1c5003d 0xdbc00f4207840e 0xc1e280801e85fb)) (q (w 0x7a104c209003d 0x332c00f410f821e 0x83e107801e8617 0x7a186c30f003d) (w 0x10c00f41198232 0x87610e801e8087 0x7a187cbaf003d 0x19400f42238446))))) (q (q (q (q (w 0x906120801e80cb 0x7a0fcc1f906f9 0x9f400f43118862 0x2f605e801e84fb) (w 0x7a05dc0bb003d 0x2dc00f4095812a 0x2de0af814c803f 0x444101415f80f6)) (q (w 0x191403482fd029a 0x9cc4ae81b90526 0x17ec25b43138502 0xd6400d813f0122) (w 0xa4c2cc83910692 0x5644ae874f0372 0x14c10180c30302 0xc4c16480bf029a))) (q (q (w 0x1a414082730a4e 0xa6414985e08037 0x25bc17f87fe817f 0x56410240c38e92) (w 0x96c0e180e8827f 0x3a6484874f192e 0x70c149868b18d9 0x25744848c970372)) (q (w 0x149c00d80bf02e2 0x88200dc28104e6 0xe04043806b08c6 0x3042a2813502e2) (w 0x1ec0ed8061080a 0x5405b895f07aa 0x325c0e980530032 0x257422289090e9e)))) (q (q (q (w 0x5600d828104e6 0x1d3c0978103192d 0x54140827312ba 0x12f451384b48037) (w 0xf8c43688a1080e 0x1d3c0978c970386 0x6c0b8895d1212 0x3ea00ac273002a)) (q (w 0x3c4013401b8192 0xc3200ac01504e6 0xfa44ae402780b2 0x56139801500b3) (w 0x1de150807704b9 0x60a03dc2e30605 0x57a05bc01500fa 0xba05fc30f00a6))) (q (q (w 0x534081c111042e 0xe32088c06905fa 0x12a4651413584aa 0x14c32c41818776) (w 0x14c08741db83a6 0xf640c042038bd2 0x14c00c81e907aa 0x2dc03281d302de)) (q (w 0x60600a895d0406 0x654019814f1919 0x82428d8053021e 0x43c00a81da821f) (w 0x2de05b80650302 0xd1a087c661166d 0x36412f4181802a 0x76e0be807d060e)))))) (q (q (q (q (q (w 0x2b42d28279021d 0x540a881db0f06 0x540c18181016e 0xd4433a8130821f) (w 0xcc1938c2308c2 0x34720aac1ff02aa 0x40418383d10206 0x28a403e817d01b2)) (q (w 0x5544ae85c30bd2 0x2dc087805b0036 0x2de00a80c7002a 0x1f408c82cf0151) (w 0xc0c17089de81b3 0x6c422f845d0752 0x9d413780530442 0x1d944cb8793015a))) (q (q (w 0x61c305817100fa 0x5408c895d1452 0x540c180b70c82 0xf3c1038456815b) (w 0x1f245ae81190207 0x54056895d0c16 0x1ed40188cdc821f 0x5c44ae8d250c16)) (q (w 0x15b40568015021e 0xc600a84250306 0x54320836d0c05 0x540638031016e) (w 0x104c0be80270063 0x2540624027802a 0x5403e802705da 0x6444ae40278062)))) (q (q (q (w 0x560188015004e 0x5040a6829704b9 0x1f82013c07700d2 0x1f41c640318c16) (w 0x682056c28900ef 0xd2205bc14d02d6 0x12da087c4531706 0x43a0a0c4cd0802)) (q (w 0x540a083ef00a6 0x5417384e8821f 0x8241e6831082ab 0x3e40b581bf041e) (w 0x79c0f2830f0022 0x60600a807d003e 0x14220afc30f02bd 0x2da0c3cc970386))) (q (q (w 0x61c4ae40b785fa 0x5c40c08c6d080e 0x2b6056810f02aa 0x2b40c1410f868e) (w 0x1bc20c3c07d02ab 0x1ee3ae806300f6 0x48e05781231201 0x61c00f801101f1)) (q (w 0xec41fd85a48323 0x30140b8840f13da 0x5340e9806302b2 0x6440df81490cda) (w 0x7c10483cd0c86 0x854187821d002a 0x61c15a82d30572 0x2b60568183021e))))) (q (q (q (q (w 0x15542a0814f03a5 0x19405a895d1a4a 0x196104851b00fa 0x2b405ac2930a95) (w 0x8044ae410f80ca 0x152a0a4c30700c2 0x6144844187854a 0x64442835f12ba)) (q (w 0x8540e98053029e 0x5c40a48187055a 0x2b400a867302de 0x1940878527026a) (w 0x1d72032c0650306 0x9441e5831d1196 0x43c09680d8821f 0x9240eb814f0016))) (q (q (w 0xb4c0df82fb0562 0x39c0ac814c81b3 0x16944f0840881cf 0x93c1c581d5021f) (w 0x5342d0809702d2 0x167c3be4097844a 0x27b20a4c3030f42 0x168c1c5807b021e)) (q (w 0xf344d880e7012e 0x3641568215044a 0x5c410481e900fa 0x69c0b88557034e) (w 0x5bc104826b0a36 0x4d405680150182 0x93a04bc06500fa 0x232c0a7819504ce)))) (q (q (q (w 0x120c50283cb0536 0x31408c810300c6 0x5432181fb03d2 0x36604b8135015a) (w 0x1692081c6430029 0x39c4f68d1507e6 0xb4c1568215044a 0x1f44ae8d250292)) (q (w 0x1ec50281e902e2 0x36408181fb03d2 0x5404b817d0a36 0x652032c065026a) (w 0x2d2005c0070016 0x252203dc0ad00ca 0x24244f680978c12 0x61c156821512ba))) (q (q (w 0x19cc03d810302e2 0x2b409a80650a4e 0x1940c180650266 0xb4183816a80cb) (w 0x9540c080c102de 0x345203dc07d00ca 0x3e407387f11b16 0x25746928259029e)) (q (w 0x85403e805b03fe 0x1c640988114815b 0x190c0568087149e 0x79c18780bf007e) (w 0x16c0ff8015003e 0x7e03d807d00ca 0x2214289823b01f9 0x74c005801907aa))))))) (q (q (q (q (q (q (w 0x5408c864300a6 0x6603e806501e6 0x3474054815901f9 0xa4406982c1037a) (w 0xdb423a405381e6 0x14c156822501ce 0xb408c800b02de 0x7c00c817d0c86)) (q (w 0x5403e807b04aa 0x661c6800b80ca 0x7e034813f0299 0x60a029c00b02a9) (w 0x14c081802d0182 0x18fc032800b0032 0x46c3d0400b802a 0x2c09480148033))) (q (q (w 0x5640ae82d4802b 0x5402c800a80a7 0x560f3854a8017 0xf341118c0512e9) (w 0x2dc00f84490e92 0x8943218309014e 0x1a403e800b00ee 0x29c0054065802a)) (q (w 0x44409f844080f7 0xbc03d83c30176 0x19432184490036 0x5e40cd401b80fa) (w 0x3102032c33b06ce 0x1d244ae810b12de 0x1ee00580dd02e2 0x19403d80dd1845)))) (q (q (q (w 0x29c00f83cd18da 0x1dc11281dd0612 0x2c03e82bd0036 0x7e144801b802a) (w 0xad40df80ab01f1 0x5e2032c00b0036 0x5340af816d0026 0x7c00a822500ca)) (q (w 0x1d9200ac01b0016 0x2d400a401b824e 0x3ec224401580fa 0x304016802f0c86) (w 0x7f4005401f80fa 0x1ee2a6895c80cb 0x8a418380610299 0x28e448440618016))) (q (q (w 0xf2c128895d192e 0x2b409180b0815b 0xd0415682150c8a 0x98c2b581bf079e) (w 0x5e42a78d1d0566 0x3c00980070562 0x29c0b78105009a 0x2f400a80610156)) (q (w 0x21ba003c00b0c0a 0x3e415a81bf037a 0x7041e1819500fa 0x560058007021a) (w 0x4a41368c2303a9 0x14c00a812504d2 0x1f407c804303d2 0x43402e81170786))))) (q (q (q (q (w 0x5600580070382 0xb5c16682f50041 0x7c0ea4053821a 0x91c2b58341082a) (w 0x8426f82f90a9e 0x65c02982f505ee 0x89c16b804304da 0x43402e81c1002a)) (q (w 0xbba003c00b000e 0x190410982b1037e 0x3e40268013013e 0x1c03b80ab020a) (w 0xf342a540158016 0x27c1b2818318da 0x1c034814d03c2 0x7e0058015017a))) (q (q (w 0x3e404f81bf1a39 0x57c05580131806 0x2c003801f056a 0x5405e80b4803f) (w 0x19400fc01f0016 0x3443a48a188087 0x4140f48013009a 0x7c02180ab02de)) (q (w 0x4e00580070c7e 0x2c05e844512b9 0x211a009c0150026 0x17408b81d50c7e) (w 0x3e40f482a304da 0x97414b8021004e 0x2c009810d000e 0x74442d8282800f)))) (q (q (q (w 0x1a005c1f50602 0x354c3e1401391ae 0xb62009c0131a8a 0x7e200ac1ad0cca) (w 0xfd200fc1af0cca 0x5418240218142 0x560fa803b0602 0x26c398402784de)) (q (w 0xe94235403b8272 0x10e3aa8cdd0a5a 0x5d46c38aff0915 0x12f417586f0809b) (w 0x14b459b84c70716 0x2b1418e40538ec2 0x32c0f581ef02c2 0x14bc298892080bb))) (q (q (w 0x9dc07286c680c3 0x230c66d406599b6 0x1de1a8802080d3 0x1c543ae89f10f35) (w 0x9b4162407d8da6 0x27e66d80068137 0x1e543698a630a0d 0x8d411e82a88143)) (q (w 0x226c09b818d035a 0x18140248d531116 0x29e00381f50a7a 0x2ae36b82770ec1) (w 0x1c0508cdb014e 0x18141c381711982 0x282056c5e7108e 0x286423817119b6)))))) (q (q (q (q (q (w 0x18143ae84f10f41 0x2b41e580a0816b 0x18141c38cc1000e 0x2d460f80068143) (w 0x52a056c6051982 0x134413e841b0982 0x3cc01680fd0182 0x2d630281630772)) (q (w 0x28431f83cb015a 0x286302838704a2 0x1c0508cdb00f9 0x14fa05dc847016f) (w 0x12f436687830182 0x1e543c786d30eaa 0x304a05ec6050e2a 0x1c6a98a210346))) (q (q (w 0x1c0fa80bf8c0a 0x1c42068c0ab12ba 0x344069c6c904ee 0x211c05080bb017a) (w 0x6ac32780ca8177 0x9c40ab88a31176 0x30a43cd807d04f6 0x1e543ae878f0da6)) (q (w 0x211c38a87310f2e 0x1b8c3f7805c817b 0x23dc4658c1302ae 0x1d9c02e86ce8197) (w 0x23dc06f80cb0ed2 0x188c4fc405d8092 0x1edc36b887b063a 0x1c9202ec00700ba)))) (q (q (q (w 0x1c02e87110642 0x9dc03b86e280bb 0x34cc3b640cb800e 0x32c068c7670d9e) (w 0x94402e80ab01a6 0x211c05e80bb02e2 0x66202ec0a1000e 0x964333821f0002)) (q (w 0x228c45d81ab0cae 0x9ec14e827102ae 0x1b4c614879b00fa 0x1c5439887970eba) (w 0x2202000c0070c0a 0x28400080b70c7e 0x35aa000c05d0ada 0x18fc1e580190642))) (q (q (w 0x240ff805b04a2 0x1c050805d0002 0xee416e82c48003 0xbdc22c40198c0a) (w 0x182c3c982e7011e 0xbcc69984990f22 0x1b4c3cd80070c0a 0x400c87150f2a)) (q (w 0x1f630282c480bb 0x211c02e809b013d 0x15e202ec0010c0a 0x10740a3408f8c0a) (w 0x13cc1fa8daf07c2 0x23c3c8859f0102 0x15b44ae860b0f26 0x1e6c369879705e6))))) (q (q (q (q (w 0x30a438a860500ba 0x2060008019000e 0x204003852100f9 0x12458d408f8002) (w 0x2540c6800705e6 0x2046b581130c0a 0x23c0ff802d0c7e 0x1814000801900ba)) (q (w 0x23ba02ec8130003 0x24240dc806b042a 0x4bc43d408189de 0x17400080070102) (w 0x402c80010266 0x16630283868003 0x67c1a488bd0299 0xb1c164841b072a))) (q (q (w 0x17630283b90166 0x67c0a6856309c5 0xee411983b90592 0x118c12782208103) (w 0x9440b886d30f2a 0x181400083c105e6 0x1e6c1d787a0811f 0x21ea04dc6d30eba)) (q (w 0x1b72038c00700e2 0xa418d8595113e 0x197c22d86050a6a 0xc6c1e082f30876) (w 0x116c30285350052 0x20ec36440a18cbe 0x26ac0fa80a10157 0x14d432f802908b6)))) (q (q (q (w 0xf0417980070636 0x6ca014c6050002 0x287400340a18772 0x28405bc1650167) (w 0x36e448640bb8c0a 0x1dbc0a1844b0d5e 0xbcc05d86cf0ece 0x1c30280a10782)) (q (w 0x181400080a11026 0x2f61ec88268177 0x18e03180e50de1 0x18141e082f3016e) (w 0x28405d8813000e 0x21ea05dc6050002 0x2ce00380b307a2 0x1b3c3b2821b0ecd))) (q (q (w 0x33040b1808f0166 0xa405d8171000e 0x181400083c105e6 0x1d72014c0bb0306) (w 0xf041798007045e 0xbc4032408f8c0a 0x16544f34065800e 0xfdc01f81c9120e)) (q (w 0x2dbc003806511ba 0xa142d640658002 0x5c45b780650d9e 0xbcc1cb8025011e) (w 0x6cc28d86050782 0x23c05580010052 0xf0417981b30a36 0xa400380010c0a)))))))) (q (q (q (q (q (q (q (w 0x2dc484887a804b 0xbcc00380251026 0x9630280010782 0x1d2c0db40298f06) (w 0x1c42032c151000e 0x7d403286c91446 0xf041798029000e 0x9601286050002)) (q (w 0xf0417980cd0eb9 0x1e841e5895d0c0a 0xbcc3ae807f004a 0x1b4c30280010782) (w 0x8443cd40298e2a 0x1b4c3ae807f0052 0x941e580070e2a 0x181400083c105e6))) (q (q (w 0x196066825a8053 0xf0417983cb013d 0xa401286050002 0xa630281ce804b) (w 0x9442380b51025 0xbcc0ff80070136 0x18fc30280010782 0x592047c025108e)) (q (w 0x23c07f8847016a 0xb946b5409b804a 0x16c0ff80070136 0x94423863f0796) (w 0x181400083c105e6 0xebc6b5409b811e 0x23c04d86c900f6 0x211c02d863f001a)))) (q (q (q (w 0xbcc003802503fe 0x630280010782 0xc41e88a21083d 0x1ef40ce87e6801b) (w 0x1b72012c0070e4a 0x1202047c6d719ba 0x18141dc8cc106f2 0x32cc4fb808f07ce)) (q (w 0xe1c321817104a2 0x408b86050c82 0x64c0ce86d6811f 0x20c0f680508137) (w 0x2fc4f480430276 0x10e03f80070092 0x1f0a028c6410001 0x14bc2aa881b0086))) (q (q (w 0x1c0ab895d0a82 0x94339851b0136 0x1c047811705ce 0x10e02886050002) (w 0x2884018827f1195 0x6dc003807f12ba 0x45c04780510086 0x2ccc38f40438002)) (q (w 0x10c36487250e56 0x542021c051011e 0x45c30280430516 0x3443b040438002) (w 0x21a430d892e8107 0x26e6d787e70ffe 0x26c695841f0f85 0x1b7204dc00712ba))))) (q (q (q (q (w 0x1b5c37486e31816 0x26e00081170136 0x26e04d80b90d91 0x32cc04d80830e21) (w 0x10c0b8825100a2 0x190c0478001022e 0x1dc00340438002 0x20e48484ee80ef)) (q (w 0x96c0dc81d900d5 0x1c021808312ba 0xdc000811700a2 0xde02181330086) (w 0x11c4247837f07a9 0x19041dc83651806 0x1fc06640438c0a 0x257412d806b04fe))) (q (q (w 0xdc00086410086 0x241203dc07b0c0a 0xa2c060817104a2 0x8fc2fa87650de2) (w 0x12c03d87670d9e 0x181429e86410c86 0x12e01b8001022e 0x34940188b3307a1)) (q (w 0x12c0288cd30052 0x19cc2f4407b806e 0x12c302807b0a4e 0x304026407b80a2) (w 0xdc00381a9027a 0x408b81710096 0x12c003800d00a2 0x1ec000811702e2)))) (q (q (q (w 0x854146400d80a2 0x3412d81b900d6 0x190c028807b02e2 0xabc0b9400d8002) (w 0x325c51486430e3e 0x14401b8001001a 0x6940b8400d92ba 0x182c3b2828b0c86)) (q (w 0x1dcc01b86051212 0x408b800d00a2 0x59c334400d92ba 0x16440a6841b072a) (w 0x418580c1044a 0x26201bc6050772 0xee401b89bf068a 0xde00680090c0a))) (q (q (w 0x1e422684af1a1d 0x8942c885830836 0xa9c18582870182 0x1cc69980f48097) (w 0x6a44ae804b1452 0x1814003803711f6 0x190419f811703fe 0x400681530882)) (q (w 0x1d3c080806a806f 0xdc026c95d192e 0x4041e84037801a 0x12c0d4895d1452) (w 0x7fc30280070086 0x19040a98441022e 0x13401b800d0002 0x60008643001a)))))) (q (q (q (q (q (w 0x1e5460982bf1ac1 0x9343c7400d8e3e 0x12e26a827c806f 0x1363b3886b00a5) (w 0x14630285c70001 0x1e3c3cd859f0041 0x13aa010c087000e 0x301c22c40538c0a)) (q (w 0x1ae339851b0116 0xde00380e5006d 0x1c01b80e50f29 0xde02e80c1005e) (w 0x222c27981ad02ed 0xd34118813b1136 0x7d4043804907c6 0x12c427b407384de))) (q (q (w 0xea41828623158a 0x9d403987b90e66 0x344ae81f513f6 0x5c42f380070042) (w 0xdc0288007009a 0x1a645628b5e801b 0x7d42a185230ab2 0x1c4439287190db2)) (q (w 0x3438687210e2a 0x18140288171006e 0x3632280070ada 0x30445084c7005d) (w 0x2572010c0a3027a 0x39437882eb07fa 0x1c0b880210eba 0x21541ec80290142)))) (q (q (q (w 0x8600683970c0a 0xbac1fb84bd0a29 0x1c7c07286eb05e2 0x1c42a80210e2a) (w 0x2006c00d072e 0x863028227153e 0x36006802f8c8a 0x1c9466d8157004d)) (q (w 0x1c3439087150e22 0x53c1b28236804f 0x1c0fa8605120e 0x11c42ff8244806f) (w 0x2442178365003a 0x345440f83490a66 0x1c01b803f0082 0xee40408b450002))) (q (q (w 0x3304003887b0c0a 0xde00687830c0a 0x52026c00d0f05 0x27ec030826f0076) (w 0x1c5048a2103ea 0x54400ac0070932 0xdc006856d009a 0x15b40038037004e)) (q (w 0x1c46b8030804f 0x13401bc00710f6 0x16400d800d004e 0x4a00dc00d004e) (w 0x543c1401383ea 0x9c00d809d02a2 0xbc006856d000e 0x349460580f4801b))))) (q (q (q (q (w 0x21c4ae8a090062 0x18fc006401582e2 0x4e00980068037 0x72401e82391839) (w 0x9e30280070d66 0x116c249850307e1 0x9c096842d0162 0x18141dc80010312)) (q (w 0x9b43c7805902e2 0x1d7404380ad1852 0x6c02c8171000e 0x9e302800d0142) (w 0x2b413c80a70b49 0x9c031801b010e 0x1c02c81710142 0x1752013c00d0c0a))) (q (q (w 0x38c017c0010c0a 0x1c3ae879b0aaa 0x6c3d0800d0f1e 0x10042be403b804e) (w 0xec2fc8453007b 0xee0068605049e 0x4e003801300c5 0xf601e845316dd)) (q (w 0x1814013803b0026 0x1e0c009c01b001a 0x6c0098036804f 0x8643b2401b804e) (w 0x4e00380130036 0x1c6a00dc6050079 0x3400d863f005e 0x1814660872502ae)))) (q (q (q (w 0x29400380130e22 0x23429540138026 0x12642cf89e30906 0x71c1ef87a10efa) (w 0x146c0e2819f05b6 0xa7c14a82d11a3a 0xf04000807d04da 0x64003860505e6)) (q (w 0x3600680130042 0x1e0c009c0c100b9 0x19140068605005a 0xc9c614818e8033) (w 0xcc3ca81ff000e 0x93c060864a8037 0xb400d87830c0a 0x66302800d0032))) (q (q (w 0xb40098a0912a9 0x3400c810700b6 0x1b2009c6450c0a 0x192a00dc007057e) (w 0x181401680c1009e 0x31c010c00d1846 0x41c60981f50036 0x1c00680130032)) (q (w 0xae40c6800a8027 0x181466080c1000e 0x1c940ab8259042a 0x2e3028cc1000e) (w 0x6604280eb0db1 0x208c27980470016 0x1c9438a81ff0ada 0xb4003805b1982))))))) (q (q (q (q (q (q (w 0x841938605001a 0x2e009871f001a 0x1814003801900ed 0xc5c00f86328033) (w 0x1200dc27504de 0x6400d8257010a 0x7d418089250056 0x164c003815703fe)) (q (w 0x1542b6800b1452 0x1c34006805b1846 0x330439287150e42 0x2002c6050026) (w 0x5fc0bd400b8112 0x67c00582c304ca 0x43028227012a 0x2c31f80048017))) (q (q (w 0x4e302800d005a 0x1fc460c84f304c1 0xddc1ec85b908e2 0xe5c1a480d706fe) (w 0x12c1758141091a 0x3cc00384d10182 0x4005800503fe 0x66302800d005a)) (q (w 0x55c2aa822b0239 0x1c3cd87a110c2 0x6e00080930c0a 0x640b18d2512a9) (w 0xb4005805b000a 0x249200fc00d0c0a 0x55c0ff804901ee 0x9e2aa84aa8043)))) (q (q (q (w 0x7c0ab80210f86 0x640b180070036 0x16c00284f90026 0x181401680c90016) (w 0x257200fc56d001a 0x8630281631a4a 0x8c18c884f00bd 0x7c010815714ae)) (q (w 0x1c00c81630036 0x7fc02d80c90ada 0x3cc005800509f2 0x4302800d005a) (w 0x55c01340058026 0x1c5466087250e56 0x2c02d8013000a 0x1814003800d005a))) (q (q (w 0xdc2005c813000b 0x222c13781ad0ae6 0x360fa89ed1136 0x226c170862106e1) (w 0x9bc304873b03ea 0x14f42f381f503aa 0x4e003887b000e 0x55c028818502e1)) (q (w 0x1c0dc815b042a 0x14005895d0026 0x4e484895c8017 0x1e0c005c00b000a) (w 0x142f481088033 0x21ea005c00b0032 0x2c38a8007192e 0x181401c400b800a))))) (q (q (q (q (w 0x13c35940198002 0x21c41c822107da 0x5c42308cdd0f1e 0x1e544ae87a10032) (w 0x1cf4024800c8037 0x7544a482790b4a 0x14f40dc821503ea 0x117c0da401f800e)) (q (w 0x246c1ec88390606 0x1cf400681f5007e 0x252413a826f04f2 0x5c4043801f00e2) (w 0x854003853d0032 0x6c00380690372 0x14005801b0212 0x25bc22580bc801b))) (q (q (w 0x18141458171028a 0x181414588c10ee6 0x66006800b0ece 0x3400c82b712b9) (w 0x235c12d400d800a 0x6e404b83348033 0x1c409887b010e 0x181433981710026)) (q (w 0x2c00680050a4e 0x2c00281828017 0x2c00281328017 0x141f484988017) (w 0x2e003800b001b 0x126400580050885 0x2e0028133000e 0x62009c6090f39)))) (q (q (q (w 0x242400580070c7e 0x2a009c0050026 0x4c4ae400b8c7e 0x181404b80648027) (w 0x14009805b12ba 0x16c0ff80870016 0x55c12c400b8026 0x1c0dc815b042a)) (q (w 0x7fc02d8087000a 0x4cc4ae800b0026 0x16003800d000a 0xcb42718c2500dd) (w 0x409580b10556 0x2e00286050312 0x8541c583c50a21 0x9b415584c903be))) (q (q (w 0x62400080b10496 0x300c0058c1b022e 0x1430283b9085a 0x1004480400d800e) (w 0x2bc121837b0726 0x43028121065e 0x2c3a4800d000a 0x36c0c4842d1806)) (q (w 0x141dc80590c82 0x190400240138c0a 0x4c07880028033 0x3b452d4013800a) (w 0x14c2ce801d08a2 0x14095860505ce 0xe0c2b2401b8002 0x44007818b0162)))))) (q (q (q (q (q (w 0xb7c63d400f8002 0x19240a6820d001e 0x4002812b003a 0x1db44608892801f) (w 0x9b410a89ed0ee6 0xaec174819f055a 0x45c0b880010256 0x216c3de4011800a)) (q (w 0x7a4445804910d6 0xa3c1838333031a 0x1c3028649001e 0x1408b80010256) (w 0x4c00c801b0022 0x1cac57880568023 0x4c00387110e4a 0x4400fc005022e))) (q (q (w 0x4600d81710032 0x2574002811701d1 0x149c00c867302e2 0x4400dc6050026) (w 0x8622780448023 0xa2c173806b0049 0x1c00086050012 0x1408b80130032)) (q (w 0x90408f87bc8013 0x30c15380c1080e 0x1d2460d8021010e 0x14003801103e6) (w 0x6400f82530026 0x44004817103e6 0x4c0028117000e 0x5340f48216803f)))) (q (q (q (w 0xa1c20c8225033e 0x351c67684610616 0x5c40f9801f03c6 0x306c00086050012) (w 0x4c00c80070022 0x2a004c01b000a 0x16406d842d1806 0x1430283b90c82)) (q (w 0x257459b80f48017 0x46004890f018e 0x82c0cf859b0395 0xd40778075001e) (w 0x22c1a185d70692 0x18140678011054e 0x2c00c80010256 0x54400a80050012))) (q (q (w 0x2c0048019084a 0x2572008c005022e 0x2572009c3e3045a 0x4c063401581ea) (w 0x2940ff80070092 0x2c0048011002a 0x3d406a8d148017 0x4844ae890f1412)) (q (w 0x1d240048001001a 0x16406d8cc10016 0x3600286410c0a 0x4650486ad1a29) (w 0x345451081f700d9 0x4e0028117000e 0x340058c1b12ba 0x240c18009000e))))) (q (q (q (q (w 0x19cc07085268013 0x181417380290032 0x36004800b8002 0xfdc1c58abf09d9) (w 0xd945bc804f07ae 0x6400480430006 0x2a2c4244015800a 0x18e44b38401002e)) (q (w 0x18145b7801d009e 0x2400080050256 0x17cc13682e8802f 0x11142aa8461001e) (w 0x14095815b04b6 0x640b8895d0002 0x129c00a8017001a 0x22c323400d802e))) (q (q (w 0xc200bc0010012 0x1c6928a21191a 0x544ae8005022e 0x19a00dc00d0032) (w 0x3c10582cb0376 0x89400e804f018a 0x181400d851b07d6 0x5c000812b0012)) (q (w 0x3400a80050032 0x160c57580a88037 0xc1c03a83eb03e2 0x368c0078649044a) (w 0x6c153801d009e 0x18140038015002e 0x4002812b0012 0x125a000c00d0032)))) (q (q (q (w 0x1d3c69b8c9707da 0x140018001000e 0x14021800392ba 0x5d46c3400d8012) (w 0x1c00681cd0032 0x45c004800b02e2 0xf642458001000a 0x1c00681cd16de)) (q (w 0x400281170012 0x10c0c1400b8006 0x42007c009000a 0x2574005890f0002) (w 0xc1cb85908017 0xe302830b0182 0x2e002800b0012 0x104009400f801e))) (q (q (w 0x40038a291a2a 0x2e4ae800f0016 0x351c00480030009 0x25a2001c0010016) (w 0xc006850b06da 0x4005805b0c82 0x190c0028117000e 0xa)) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h56 h59 h62 h67 h79 h95 h120 h126 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4159,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1210,(R Z2061 u120 120),(R u128 Z3116 128)⟩,⟨Z519,Z1406,Z2255,Z3641⟩,⟨Z784,(R u63 Z1562 63),Z2453,Z3953⟩,⟨(R u82 Z1008 82),(R u98 Z1838 98),Z2736,Z4057⟩⟩,⟨⟨(R u67 Z174 67),Z1262,(R u34 Z2128 34),(R u62 Z3186 62)⟩,⟨Z605,Z1429,Z2276,Z3854⟩,⟨Z815,(R (R Z1631 u64 64) u160 160),Z2512,(R Z3973 u79 79)⟩,⟨Z1064,Z1905,(R (R Z2805 u120 120) u126 126),Z4077⟩⟩,⟨⟨Z308,(R u82 Z1323 82),Z2175,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z654,(R Z1471 u157 157),(R u62 Z2339 62),Z3913⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4018⟩,⟨(R u82 Z1114 82),Z1958,Z2946,Z4111⟩⟩,⟨⟨Z395,Z1381,Z2229,Z3498⟩,⟨Z716,(R u62 Z1515 62),(R Z2380 u126 126),Z3933⟩,⟨Z950,Z1789,Z2681,Z4038⟩,⟨(R (R Z1177 u95 95) u119 119),(R u56 Z2017 56),(R Z3012 u126 126),Z4131⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1216,Z2076,(R u63 (R u62 Z3126 62) 63)⟩,⟨(R u67 Z546 67),Z1412,Z2259,Z3665⟩,⟨Z788,(R u63 Z1569 63),(R (R Z2460 u64 64) u176 176),Z3958⟩,⟨(R u82 Z1012 82),Z1850,(R (R Z2750 u119 119) u125 125),Z4062⟩⟩,⟨⟨Z185,(R (R Z1282 u73 73) u81 81),(R u98 Z2145 98),(R u62 Z3196 62)⟩,⟨Z612,Z1436,(R Z2299 u173 173),Z3896⟩,⟨Z819,(R u128 Z1647 128),(R (R Z2538 u81 81) u97 97),(R Z3978 u79 79)⟩,⟨Z1076,(R u34 Z1922 34),(R u56 Z2878 56),Z4085⟩⟩,⟨⟨Z320,(R u82 Z1331 82),(R (R Z2195 u59 59) u171 171),Z3319⟩,⟨Z671,Z1490,(R u62 Z2348 62),(R Z3919 u79 79)⟩,⟨(R u82 Z912 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z4023⟩,⟨(R u82 Z1121 82),(R (R Z1984 u55 55) u167 167),(R (R Z2960 u123 123) u125 125),Z4116⟩⟩,⟨⟨Z401,(R (R Z1392 u95 95) u123 123),Z2235,Z3525⟩,⟨Z720,Z1527,(R u63 Z2390 63),Z3938⟩,⟨(R u67 Z960 67),Z1799,(R Z2696 u120 120),Z4042⟩,⟨Z1182,(R u56 Z2025 56),Z3086,Z4136⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z1231 u120 120),Z2096,(R u63 Z3137 63)⟩,⟨(R (R Z561 u73 73) u79 79),Z1420,Z2266,Z3732⟩,⟨Z792,Z1606,(R u128 Z2477 128),(R Z3964 u79 79)⟩,⟨Z1037,Z1880,(R u62 (R u56 Z2755 56) 62),Z4068⟩⟩,⟨⟨(R u1 Z213 1),Z1288,(R u98 Z2154 98),(R (R (R u62 Z3200 62) u64 64) u190 190)⟩,⟨Z616,Z1441,Z2309,Z3902⟩,⟨Z823,(R u128 Z1652 128),(R u34 (R u18 Z2560 18) 34),Z3987⟩,⟨(R u18 Z1087 18),(R u98 Z1938 98),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4099⟩⟩,⟨⟨Z336,Z1341,Z2211,Z3384⟩,⟨Z702,(R (R Z1499 u95 95) u125 125),Z2359,Z3924⟩,⟨Z922,Z1763,(R (R Z2646 u119 119) u123 123),Z4027⟩,⟨(R (R Z1153 u55 55) u151 151),(R Z2006 u111 111),(R u62 Z2966 62),Z4121⟩⟩,⟨⟨Z405,Z1397,Z2241,Z3585⟩,⟨Z736,Z1534,(R u63 Z2398 63),Z3944⟩,⟨Z970,(R u34 Z1811 34),Z2708,Z4047⟩,⟨(R u56 Z1189 56),Z2039,(R (R (R Z3094 u59 59) u64 64) u188 188),Z4142⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1239,(R (R Z2115 u73 73) u97 97),(R u62 Z3182 62)⟩,⟨(R Z590 u140 140),Z1425,Z2270,Z3774⟩,⟨Z796,Z1623,(R Z2483 u111 111),(R Z3969 u79 79)⟩,⟨Z1048,(R (R Z1900 u69 69) u97 97),(R u62 Z2773 62),Z4072⟩⟩,⟨⟨Z293,(R u18 Z1306 18),(R u98 Z2161 98),(R u63 Z3240 63)⟩,⟨Z622,Z1447,(R (R Z2326 u111 111) u125 125),Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3999⟩,⟨(R u82 Z1107 82),(R u98 Z1948 98),(R (R Z2933 u59 59) u185 185),Z4106⟩⟩,⟨⟨Z385,(R (R Z1367 u59 59) u155 155),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z706,(R u62 Z1507 62),Z2370,Z3929⟩,⟨(R Z938 u3 3),(R u67 Z1779 67),(R u56 Z2654 56),Z4032⟩,⟨Z1158,Z2011,Z2989,Z4126⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1401,Z2250,Z3633⟩,⟨Z780,(R Z1551 u126 126),Z2435,Z3949⟩,⟨(R u82 Z997 82),(R u98 Z1827 98),(R (R Z2724 u55 55) u181 181),Z4053⟩,⟨(R u56 Z1197 56),Z2046,Z3111,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4160,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1211,(R Z2062 u120 120),Z3117⟩,⟨Z522,Z1407,Z2256,Z3644⟩,⟨Z785,(R u63 Z1563 63),(R (R Z2456 u64 64) u176 176),Z3954⟩,⟨(R u82 Z1009 82),(R u98 Z1839 98),Z2745,Z4058⟩⟩,⟨⟨(R u67 Z175 67),Z1265,(R u34 Z2131 34),(R u62 Z3187 62)⟩,⟨Z606,Z1430,Z2282,Z3866⟩,⟨Z816,(R (R Z1632 u64 64) u160 160),Z2513,(R Z3974 u79 79)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z1906 34),(R u56 Z2871 56),Z4079⟩⟩,⟨⟨Z309,(R u82 Z1325 82),Z2183,(R u128 (R u127 Z3300 127) 128)⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1478,(R u62 Z2341 62),Z3915⟩,⟨(R u82 Z907 82),(R u98 Z1737 98),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4019⟩,⟨(R u82 Z1115 82),(R (R Z1979 u55 55) u167 167),Z2948,Z4112⟩⟩,⟨⟨Z398,(R (R Z1389 u95 95) u123 123),Z2230,Z3500⟩,⟨Z717,(R u62 Z1516 62),(R Z2381 u126 126),Z3934⟩,⟨(R u67 Z951 67),(R u67 Z1790 67),Z2682,Z4039⟩,⟨(R (R Z1179 u95 95) u119 119),(R u56 Z2019 56),(R Z3013 u126 126),Z4133⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1222,Z2089,(R u63 (R u62 Z3127 62) 63)⟩,⟨(R u67 Z547 67),Z1413,Z2261,Z3670⟩,⟨Z789,(R u63 Z1571 63),Z2472,Z3959⟩,⟨Z1021,Z1852,(R Z2751 u125 125),Z4063⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1285 u73 73) u81 81),(R u98 Z2148 98),(R u62 Z3197 62)⟩,⟨Z613,Z1437,(R Z2300 u173 173),(R Z3897 u79 79)⟩,⟨Z820,(R u128 Z1648 128),(R (R Z2539 u81 81) u97 97),(R Z3979 u79 79)⟩,⟨(R u18 Z1077 18),(R u98 Z1932 98),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4087⟩⟩,⟨⟨(R Z322 u3 3),(R u82 Z1332 82),(R (R Z2196 u59 59) u171 171),Z3324⟩,⟨Z698,(R (R Z1495 u95 95) u125 125),(R u62 Z2349 62),Z3920⟩,⟨(R u82 Z914 82),Z1746,(R Z2643 u119 119),Z4024⟩,⟨Z1126,Z1985,(R (R Z2961 u123 123) u125 125),Z4117⟩⟩,⟨⟨Z402,(R (R Z1393 u95 95) u123 123),Z2236,Z3551⟩,⟨Z721,Z1528,(R u63 Z2392 63),(R Z3940 u79 79)⟩,⟨Z961,(R u34 Z1800 34),(R Z2699 u120 120),Z4043⟩,⟨Z1184,(R u56 Z2028 56),Z3091,Z4138⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1234 u120 120),Z2102,(R u63 Z3138 63)⟩,⟨Z565,Z1421,Z2267,Z3756⟩,⟨Z793,Z1614,(R u128 Z2478 128),(R Z3965 u79 79)⟩,⟨Z1038,Z1881,(R u56 Z2757 56),Z4069⟩⟩,⟨⟨Z287,(R u18 Z1290 18),(R u98 Z2157 98),(R (R (R u62 Z3201 62) u64 64) u190 190)⟩,⟨Z617,Z1442,Z2320,Z3903⟩,⟨(R Z825 u79 79),(R Z1653 u95 95),(R u34 (R u18 Z2561 18) 34),Z3993⟩,⟨(R u18 Z1089 18),(R u98 Z1942 98),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4103⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1363 u59 59) u155 155),(R (R Z2217 u111 111) u123 123),Z3469⟩,⟨Z703,Z1500,Z2362,Z3925⟩,⟨Z924,(R Z1768 u3 3),Z2647,Z4028⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R Z2008 u111 111) u119 119),(R u62 Z2971 62),Z4122⟩⟩,⟨⟨(R u1 Z411 1),Z1398,Z2242,Z3603⟩,⟨Z777,Z1538,(R u63 Z2399 63),Z3945⟩,⟨(R u18 Z972 18),(R u34 Z1812 34),Z2709,Z4048⟩,⟨Z1190,Z2041,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4143⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1247,(R (R Z2116 u73 73) u97 97),(R u62 Z3183 62)⟩,⟨Z593,Z1426,Z2271,Z3800⟩,⟨Z797,(R (R Z1628 u64 64) u160 160),Z2488,(R Z3970 u79 79)⟩,⟨Z1051,(R (R Z1901 u69 69) u97 97),Z2789,Z4073⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1316 82),(R u98 Z2163 98),(R u63 Z3246 63)⟩,⟨Z630,Z1465,(R (R Z2328 u111 111) u125 125),Z3909⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z4007⟩,⟨(R u82 Z1108 82),(R u98 Z1949 98),(R (R Z2934 u59 59) u185 185),Z4107⟩⟩,⟨⟨Z389,Z1369,Z2223,Z3493⟩,⟨Z707,(R u62 Z1509 62),(R Z2376 u126 126),Z3930⟩,⟨(R Z940 u3 3),Z1780,(R u56 Z2664 56),Z4034⟩,⟨Z1161,Z2013,Z2994,Z4127⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1402,Z2252,Z3635⟩,⟨Z781,(R Z1552 u126 126),Z2446,Z3950⟩,⟨(R u82 Z998 82),(R u98 Z1828 98),(R (R Z2726 u55 55) u181 181),Z4054⟩,⟨(R u56 Z1200 56),Z2052,Z3113,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4165,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1213,(R Z2063 u120 120),(R Z3121 u123 123)⟩,⟨Z528,Z1410,Z2257,Z3651⟩,⟨Z786,(R u63 Z1566 63),(R (R Z2458 u64 64) u176 176),Z3955⟩,⟨(R u82 Z1010 82),(R u98 Z1840 98),(R (R Z2747 u119 119) u125 125),Z4059⟩⟩,⟨⟨(R u67 Z176 67),Z1268,(R u34 Z2134 34),(R u62 Z3194 62)⟩,⟨Z607,Z1432,Z2284,Z3868⟩,⟨Z817,(R u128 Z1645 128),Z2525,(R Z3975 u79 79)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z1910 34),(R u56 Z2872 56),Z4081⟩⟩,⟨⟨Z310,(R u82 Z1328 82),(R (R Z2191 u59 59) u171 171),(R u128 (R (R Z3316 u120 120) u126 126) 128)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1479,(R u62 Z2343 62),Z3916⟩,⟨(R u82 Z909 82),(R u98 Z1739 98),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4020⟩,⟨(R u82 Z1119 82),(R (R Z1982 u55 55) u167 167),Z2958,Z4114⟩⟩,⟨⟨Z399,(R (R Z1390 u95 95) u123 123),Z2231,Z3517⟩,⟨Z718,(R u62 Z1520 62),(R u63 Z2385 63),Z3935⟩,⟨Z952,(R u67 Z1791 67),(R Z2694 u120 120),Z4040⟩,⟨(R (R Z1180 u95 95) u119 119),Z2020,(R Z3017 u126 126),Z4134⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1225,Z2091,(R u63 (R u62 Z3128 62) 63)⟩,⟨Z548,Z1414,Z2262,Z3691⟩,⟨Z790,(R u63 Z1572 63),(R u128 Z2473 128),(R Z3961 u79 79)⟩,⟨Z1023,Z1866,(R (R Z2752 u119 119) u125 125),Z4065⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1286 u73 73) u81 81),(R u98 Z2151 98),(R (R (R u62 Z3198 62) u64 64) u190 190)⟩,⟨Z614,Z1439,(R Z2302 u173 173),Z3900⟩,⟨Z821,(R u128 Z1650 128),(R u34 (R u18 Z2551 18) 34),Z3981⟩,⟨(R u18 Z1081 18),(R u98 Z1936 98),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1334 82),Z2198,Z3327⟩,⟨Z700,(R (R Z1496 u95 95) u125 125),Z2356,Z3922⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1751,(R Z2644 u123 123),Z4025⟩,⟨Z1129,Z1997,(R (R Z2964 u123 123) u125 125),Z4118⟩⟩,⟨⟨Z403,Z1394,Z2239,Z3559⟩,⟨Z722,Z1529,(R u63 Z2394 63),Z3941⟩,⟨(R u67 Z962 67),(R u34 Z1801 34),Z2700,Z4044⟩,⟨(R u56 Z1186 56),(R u56 Z2031 56),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4139⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1235,(R (R Z2112 u73 73) u97 97),(R u63 Z3139 63)⟩,⟨Z572,Z1423,Z2268,Z3765⟩,⟨Z794,Z1617,(R u128 Z2480 128),(R Z3966 u79 79)⟩,⟨Z1044,Z1886,(R u62 (R u56 Z2767 56) 62),Z4070⟩⟩,⟨⟨Z288,(R u18 Z1299 18),(R u98 Z2158 98),(R (R (R u62 Z3203 62) u64 64) u190 190)⟩,⟨Z618,Z1444,(R (R Z2323 u111 111) u125 125),Z3906⟩,⟨(R Z827 u79 79),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3995⟩,⟨(R u18 Z1094 18),(R u98 Z1943 98),Z2912,Z4104⟩⟩,⟨⟨Z353,(R (R Z1364 u59 59) u155 155),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z704,Z1503,Z2364,Z3926⟩,⟨Z926,Z1777,(R u56 Z2652 56),Z4029⟩,⟨(R (R Z1155 u55 55) u151 151),(R (R Z2009 u111 111) u119 119),(R u62 Z2977 62),Z4124⟩⟩,⟨⟨Z497,Z1399,Z2243,Z3613⟩,⟨Z778,Z1540,(R u63 Z2401 63),Z3946⟩,⟨(R u18 Z981 18),(R u34 Z1813 34),(R (R Z2721 u55 55) u181 181),Z4050⟩,⟨(R u56 Z1191 56),Z2042,(R u128 Z3108 128),Z4144⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1248,(R u34 Z2119 34),(R u62 Z3184 62)⟩,⟨Z594,Z1427,Z2274,Z3823⟩,⟨Z803,(R (R Z1629 u64 64) u160 160),Z2499,(R Z3971 u79 79)⟩,⟨Z1053,(R (R Z1903 u69 69) u97 97),(R (R Z2800 u120 120) u126 126),Z4074⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1319 82),Z2166,(R (R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64) u191 191)⟩,⟨Z632,(R Z1469 u157 157),Z2329,Z3911⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),Z2594,Z4013⟩,⟨(R u82 Z1109 82),(R u98 Z1950 98),(R (R Z2935 u59 59) u185 185),Z4108⟩⟩,⟨⟨Z391,Z1370,Z2224,Z3495⟩,⟨Z714,(R u62 Z1510 62),(R Z2378 u126 126),Z3931⟩,⟨Z948,(R u67 Z1781 67),(R u56 Z2665 56),Z4035⟩,⟨Z1167,(R u56 Z2014 56),Z2995,Z4128⟩⟩,⟨⟨Z512,Z1403,Z2253,Z3637⟩,⟨Z782,(R u63 Z1557 63),Z2448,Z3951⟩,⟨(R u82 Z1000 82),(R u98 Z1836 98),Z2732,Z4055⟩,⟨(R u56 Z1202 56),Z2055,(R u128 Z3114 128),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1214,Z2064,(R u63 (R u62 Z3125 62) 63)⟩,⟨Z531,Z1411,Z2258,Z3661⟩,⟨Z787,(R u63 Z1568 63),(R (R Z2459 u64 64) u176 176),Z3956⟩,⟨(R u82 Z1011 82),(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z4060⟩⟩,⟨⟨Z184,Z1274,(R u34 Z2135 34),(R u62 Z3195 62)⟩,⟨Z611,Z1433,(R Z2297 u173 173),Z3895⟩,⟨Z818,Z1646,(R (R Z2537 u81 81) u97 97),(R Z3976 u79 79)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z1916 34),(R u56 Z2875 56),Z4083⟩⟩,⟨⟨Z316,(R u82 Z1329 82),(R (R Z2193 u59 59) u171 171),Z3317⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1481,(R u62 Z2345 62),Z3918⟩,⟨(R u82 Z910 82),(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),Z4022⟩,⟨(R u82 Z1120 82),(R (R Z1983 u55 55) u167 167),(R (R Z2959 u123 123) u125 125),Z4115⟩⟩,⟨⟨Z400,(R Z1391 u123 123),Z2233,Z3521⟩,⟨Z719,Z1521,(R u63 Z2388 63),Z3937⟩,⟨(R u67 Z953 67),(R u67 Z1792 67),(R Z2695 u120 120),Z4041⟩,⟨(R (R Z1181 u95 95) u119 119),(R u56 Z2021 56),Z3071,Z4135⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1230 u120 120),Z2093,(R u63 Z3135 63)⟩,⟨(R u67 Z558 67),Z1418,Z2265,Z3697⟩,⟨Z791,(R u63 Z1573 63),(R u128 Z2475 128),(R Z3963 u79 79)⟩,⟨Z1025,Z1877,Z2753,Z4067⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1287 u73 73) u81 81),(R u98 Z2152 98),(R (R (R u62 Z3199 62) u64 64) u190 190)⟩,⟨Z615,Z1440,Z2307,Z3901⟩,⟨Z822,(R u128 Z1651 128),(R u34 (R u18 Z2557 18) 34),Z3985⟩,⟨(R u18 Z1083 18),(R u98 Z1937 98),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4093⟩⟩,⟨⟨(R u67 Z333 67),Z1337,Z2200,Z3328⟩,⟨Z701,(R (R Z1497 u95 95) u125 125),Z2357,Z3923⟩,⟨Z917,Z1752,(R (R Z2645 u119 119) u123 123),Z4026⟩,⟨(R (R Z1151 u55 55) u151 151),(R (R Z2005 u111 111) u119 119),Z2965,Z4119⟩⟩,⟨⟨Z404,Z1395,Z2240,Z3582⟩,⟨Z723,Z1532,(R u63 Z2396 63),Z3943⟩,⟨(R u67 Z963 67),(R u34 Z1810 34),Z2706,Z4045⟩,⟨Z1187,Z2033,(R (R (R Z3093 u59 59) u64 64) u188 188),Z4141⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1236,(R (R Z2114 u73 73) u97 97),(R u63 Z3140 63)⟩,⟨(R Z588 u140 140),Z1424,Z2269,Z3773⟩,⟨Z795,Z1618,(R u128 Z2481 128),(R Z3967 u79 79)⟩,⟨Z1046,Z1892,(R u62 (R u56 Z2768 56) 62),Z4071⟩⟩,⟨⟨Z289,(R u18 Z1303 18),(R u98 Z2160 98),(R u63 Z3239 63)⟩,⟨Z621,Z1446,(R (R Z2325 u111 111) u125 125),Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3997⟩,⟨(R u82 Z1103 82),(R u98 Z1944 98),Z2932,Z4105⟩⟩,⟨⟨Z383,(R (R Z1366 u59 59) u155 155),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z705,(R u62 Z1504 62),Z2368,Z3928⟩,⟨Z935,Z1778,(R u56 Z2653 56),Z4031⟩,⟨Z1156,(R (R Z2010 u111 111) u119 119),(R u62 Z2978 62),Z4125⟩⟩,⟨⟨Z498,Z1400,Z2245,Z3632⟩,⟨Z779,(R Z1548 u126 126),(R u63 Z2402 63),Z3947⟩,⟨(R u18 Z985 18),(R u98 Z1826 98),(R (R Z2722 u55 55) u181 181),Z4051⟩,⟨(R u56 Z1192 56),Z2044,(R u128 Z3110 128),Z4148⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1260,(R u34 Z2122 34),(R u62 Z3185 62)⟩,⟨Z601,Z1428,Z2275,Z3848⟩,⟨Z814,(R (R Z1630 u64 64) u160 160),Z2511,(R Z3972 u79 79)⟩,⟨Z1058,(R (R Z1904 u69 69) u97 97),(R (R Z2801 u120 120) u126 126),Z4076⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2170,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z634,(R Z1470 u157 157),(R u62 Z2332 62),Z3912⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4017⟩,⟨(R u82 Z1113 82),Z1955,(R (R Z2938 u59 59) u185 185),Z4109⟩⟩,⟨⟨Z392,Z1375,Z2228,Z3496⟩,⟨Z715,(R u62 Z1513 62),(R Z2379 u126 126),Z3932⟩,⟨(R u67 Z949 67),(R u67 Z1782 67),Z2671,Z4036⟩,⟨(R Z1176 u95 95),Z2016,Z3001,Z4130⟩⟩,⟨⟨Z518,Z1404,Z2254,Z3639⟩,⟨Z783,(R u63 Z1560 63),Z2450,Z3952⟩,⟨(R u82 Z1007 82),(R u98 Z1837 98),Z2733,Z4056⟩,⟨Z1203,(R Z2058 u120 120),(R u128 Z3115 128),Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
