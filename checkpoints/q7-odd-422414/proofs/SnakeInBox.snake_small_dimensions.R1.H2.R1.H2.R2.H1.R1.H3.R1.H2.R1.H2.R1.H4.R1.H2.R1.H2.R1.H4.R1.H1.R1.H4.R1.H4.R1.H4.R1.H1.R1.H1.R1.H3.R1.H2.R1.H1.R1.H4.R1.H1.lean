import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2576335 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 10469531676) (lf 548871) (lf 548871)) (lf 6715398561535624495238) (lf 6107521035) (lf 132507057856689)) (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 1071953480082866318) (lf 133605361344659) (lf 3187075)) (node (node (lf 100615582834823) (lf 1876064) (lf 100615582834823) (lf 100615582834823)) (lf 2007221) (lf 121510733439179) (lf 3506491)) (node (lf 157232310468630) (lf 16980123805) (lf 16040878279) (lf 3482023))) (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 7315628109) (lf 134706483716275)) (node (node (lf 82209907429036952849072136) (lf 12885450816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524526737) (lf 16443449557) (lf 3326221)) (node (node (lf 101715631349911) (lf 133056611369066) (lf 101715631349911) (lf 101715631349911)) (lf 828762948696850582) (lf 68725718605909) (lf 3162439)) (node (lf 53328528777233) (lf 1597507) (lf 15638012073) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 16107462768) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 183623811153990) (lf 134706483601589)) (node (node (lf 5570256915) (lf 786499) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497320616) (lf 122609976631447) (lf 3408159)) (node (lf 6107144219) (lf 101717107974297) (lf 995415378645057692) (lf 3391835)) (node (lf 1368227) (lf 1876169) (lf 62129722712109) (lf 119856431841296))) (node (node (node (lf 13624254603) (lf 128654538260526) (lf 13624254603) (lf 13624254603)) (lf 1450157) (lf 132505178579089) (lf 8120901689)) (node (node (lf 117108525703317) (lf 14362124374) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 66526963769417) (lf 3359023)) (node (lf 120409073868947) (lf 12550824107) (lf 13060808269526108487714) (lf 3342691)) (node (lf 1876149) (lf 5973286921) (lf 8855504637150434525356) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 10469769244) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 120410282221707) (lf 8892402629997261095088)) (node (node (lf 122891) (lf 12482797626) (lf 122891) (lf 122891)) (lf 35737416622125) (lf 1744981) (lf 3293443)) (node (node (lf 118209782145159) (lf 983136) (lf 118209782145159) (lf 118209782145159)) (lf 31339772698647) (lf 122610245001371) (lf 3408193)) (node (lf 1318945) (lf 1135012671697354924) (lf 130857454813382) (lf 3277173))) (node (node (node (lf 4765048839) (lf 1597603) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 14832738507) (lf 134156727894194)) (node (node (lf 97317584773257) (lf 12885688384) (lf 97317584773257) (lf 97317584773257)) (lf 132503030849705) (lf 9003002018649834406036) (lf 3424531)) (node (node (lf 119309428072601) (lf 16107110512) (lf 119309428072601) (lf 119309428072601)) (lf 35737953558581) (lf 68725987057741) (lf 3162443)) (node (lf 53330676293649) (lf 811075) (lf 1630362445917470794) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 1335416) (lf 110511187435657) (lf 110511187435657)) (lf 8633859947400709554314) (lf 1712209) (lf 991347)) (node (node (lf 12013707411) (lf 15704342595) (lf 12013707411) (lf 12013707411)) (lf 32439284441139) (lf 999917878962176150) (lf 3522847)) (node (lf 6107127827) (lf 106115288703129) (lf 14967070935) (lf 3244381)) (node (lf 368675) (lf 1026937276964864194) (lf 110016824881924623227781164) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 1728595) (lf 2072701)) (node (node (lf 1677910035) (lf 133055269191766) (lf 1677910035) (lf 1677910035)) (lf 7852171315) (lf 119311441764505) (lf 3522863)) (node (lf 981886983818403986) (lf 12953542829) (lf 827491) (lf 3359083)) (node (lf 30239724199943) (lf 13490512009) (lf 1974511) (lf 10201374744)))) (node (node (node (node (lf 1597579) (lf 133051376877596) (lf 1597579) (lf 1597579)) (lf 11342766217) (lf 981896882577490058) (lf 7852679267)) (node (node (lf 96216999387271) (lf 12483035194) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446959) (lf 5973385237) (lf 3482023)) (node (node (lf 1253401) (lf 16107044965) (lf 1253401) (lf 1253401)) (lf 11437233557518980268054) (lf 999920078253801626) (lf 3522881)) (node (lf 6509830173) (lf 175926222979120) (lf 130857051930790) (lf 3252619))) (node (node (node (lf 10134610055) (lf 14631067738) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 15906513101) (lf 68727597867123)) (node (node (lf 7674638256168252850316) (lf 131954281152576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 48934106488855) (lf 3424537)) (node (node (lf 7969822190145161576596) (lf 16912449656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 139103053766869) (lf 3490127)) (node (lf 106113677861009) (lf 1859779) (lf 130307900334283) (lf 10939924496))) (node (node (node (lf 1006739467) (lf 105564793733166) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 7583965257) (lf 942135)) (node (node (lf 14161207443) (lf 16241279043) (lf 14161207443) (lf 14161207443)) (lf 102816619602099) (lf 1777753) (lf 3260709)) (node (lf 50031738707987) (lf 864792845495894168) (lf 53332555735073) (lf 3440993)) (node (lf 1384611) (lf 118210990497927) (lf 139104127639757) (lf 85772107743256))) (node (node (node (lf 9887797121270329483274) (lf 13087719478) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360113478899384334) (lf 102158438002440724053245970) (lf 208915598770268)) (node (node (lf 3691175955) (lf 14630559834) (lf 3691175955) (lf 3691175955)) (lf 12416622771) (lf 1794139) (lf 3309875)) (node (lf 10478164982626875818004) (lf 16980074677) (lf 1876195) (lf 3539307)) (node (lf 11745435815) (lf 15638143177) (lf 1958063) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 5436448843) (lf 7718330451)) (node (node (lf 95667109314694) (lf 131953878499386) (lf 95667109314694) (lf 95667109314694)) (lf 62126769446953) (lf 14832804051) (lf 3227913)) (node (node (lf 48932092846103) (lf 983141) (lf 48932092846103) (lf 48932092846103)) (lf 100617327796375) (lf 53332555817045) (lf 3227973)) (node (lf 4362346513) (lf 12953526449) (lf 13282160193960214593576) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1876131) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 15906480269) (lf 112434528969722038816768052)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 122610110881991) (lf 3391773)) (node (lf 1269787) (lf 66524816023593) (lf 139103053766813) (lf 3293523)) (node (lf 319523) (lf 1679555) (lf 1071986469458493610) (lf 105562780467216))) (node (node (node (lf 5033385995) (lf 119858445107246) (lf 5033385995) (lf 5033385995)) (lf 7315234829) (lf 53331750395921) (lf 8121131097)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619585683) (lf 53332287348761) (lf 3211559)) (node (lf 120407060603027) (lf 172627285393450) (lf 1585320401323032608) (lf 3539297)) (node (lf 1482921) (lf 5973286983) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 96218744414351) (lf 133605361361107) (lf 139104597410012)) (node (node (lf 5838921751) (lf 133055537627226) (lf 5838921751) (lf 5838921751)) (lf 1515701) (lf 12765561280206010400794) (lf 3211577)) (node (lf 14832378013) (lf 12953493661) (lf 16040927459) (lf 3285391)) (node (lf 100617059360903) (lf 1663051) (lf 1657386792527921200) (lf 95667980976156))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087506460) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 7181262859) (lf 132506789224625)) (node (node (lf 3154255887) (lf 12214796342) (lf 3154255887) (lf 3154255887)) (lf 1071953480082833550) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 118207768879239) (lf 15704342624) (lf 118207768879239) (lf 118207768879239)) (lf 16443154581) (lf 121510733373595) (lf 3522875)) (node (lf 157232310468622) (lf 16980025501) (lf 16040878247) (lf 3506545))) (node (node (node (lf 4764852231) (lf 12885426211) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 6241755149) (lf 134706483585203)) (node (node (lf 88520417992841) (lf 13087801408) (lf 88520417992841) (lf 88520417992841)) (lf 132503030849709) (lf 14564368533) (lf 3457297)) (node (node (lf 101715094446217) (lf 15704457322) (lf 101715094446217) (lf 101715094446217)) (lf 101167352037526) (lf 68725718605853) (lf 3211591)) (node (lf 53330676293661) (lf 581699) (lf 1080992018976014504) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 16241279011) (lf 92918464454791) (lf 92918464454791)) (lf 129205167022219) (lf 183623811153934) (lf 1135041812513980596)) (node (node (lf 5570453523) (lf 1597536) (lf 5570453523) (lf 5570453523)) (lf 8855234388183685070992) (lf 118211661586583) (lf 3440927)) (node (lf 32437539397651) (lf 106115288719529) (lf 1135028616763703452) (lf 3473755)) (node (lf 1400995) (lf 1745101) (lf 68726792478797) (lf 9664462864))) (node (node (node (lf 10403045515) (lf 131953073193006) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 132505178546321) (lf 66528306077785)) (node (node (lf 954862087250813074) (lf 15369683030) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3408175)) (node (lf 120409073868939) (lf 12550824091) (lf 16309379299) (lf 3178857)) (node (lf 1026919682631073954) (lf 14027399367) (lf 9298226494919463764140) (lf 117657945423896)))) (node (node (node (node (lf 1597575) (lf 15369207836) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 129206375243915) (lf 1085498367919390896)) (node (node (lf 122887) (lf 13087752250) (lf 122887) (lf 122887)) (lf 35737416622121) (lf 5973385299) (lf 3326211)) (node (node (lf 819738705199775878) (lf 16912449632) (lf 819738705199775878) (lf 819738705199775878)) (lf 3825655847) (lf 999920078253867210) (lf 3440961)) (node (lf 2214830105) (lf 1135009372759752860) (lf 130857454813350) (lf 3309941))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 15906480331) (lf 134156727763122)) (node (node (lf 6493974569610265067656) (lf 12885729344) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 1761367) (lf 3162391)) (node (node (lf 119309428007049) (lf 138554572243056) (lf 119309428007049) (lf 119309428007049)) (lf 31339772813337) (lf 53332555702301) (lf 3359055)) (node (lf 88521223381137) (lf 1630403) (lf 1630362445917470762) (lf 3383707))) (node (node (node (lf 900812294115631238) (lf 16912769148) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 6510223437) (lf 991319)) (node (node (lf 14161191059) (lf 15705071722) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 972895731106496662) (lf 3178789)) (node (lf 3959644171) (lf 106115288604825) (lf 14967062742) (lf 3318163)) (node (lf 368681) (lf 1630279) (lf 139104396091627) (lf 133050571571216))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 1433647) (lf 63228026200147) (lf 1711436585663037532)) (node (node (lf 1677910023) (lf 14362280022) (lf 1677910023) (lf 1677910023)) (lf 3825639445) (lf 119311441666201) (lf 3178801)) (node (lf 981886983818403978) (lf 12953542813) (lf 860261) (lf 3391851)) (node (lf 10846928731713944436742) (lf 14564335817) (lf 16175194287) (lf 15369175064)))) (node (node (node (node (lf 1335443) (lf 10469965852) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 1053954476615417994) (lf 7852679251)) (node (node (lf 79174434898054) (lf 12483076154) (lf 79174434898054) (lf 79174434898054)) (lf 62125695688721) (lf 6241820693) (lf 3514795)) (node (node (lf 48929945346069) (lf 16108003440) (lf 48929945346069) (lf 48929945346069)) (lf 101717107957927) (lf 990912328639266970) (lf 3547567)) (node (lf 2214797329) (lf 175926222979104) (lf 1908841) (lf 3277175))) (node (node (node (lf 11208351879) (lf 786467) (lf 11208351879) (lf 11208351879)) (lf 96218878664843) (lf 14027432077) (lf 68727329415253)) (node (node (lf 7674638256168252850312) (lf 133053792796736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 5973401623) (lf 3244315)) (node (lf 7969822186296669536392) (lf 66524279136281) (lf 121510733455517) (lf 3539279)) (node (lf 88521156264080) (lf 696393) (lf 130307900334251) (lf 95667175669776))) (node (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (lf 7315234859) (lf 7584096337) (lf 712759)) (node (node (lf 12013756563) (lf 16241942642) (lf 12013756563) (lf 12013756563)) (lf 133602945179827) (lf 53332287348821) (lf 3309861)) (node (lf 50031738707979) (lf 864792845361676440) (lf 53332287299617) (lf 3473761)) (node (lf 1417379) (lf 14430036103) (lf 139104127639725) (lf 10200834072))) (node (node (node (lf 9887797121271134789642) (lf 117659958689846) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360112928808026126) (lf 120410953392339) (lf 139104664527069)) (node (node (lf 5838659603) (lf 15369715802) (lf 5838659603) (lf 5838659603)) (lf 1482931) (lf 51133398278219) (lf 3326259)) (node (lf 10478164982626875817996) (lf 12550774941) (lf 1908965) (lf 3244397)) (node (lf 100616656707719) (lf 14564270217) (lf 1974385) (lf 10201530392)))) (node (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (lf 12416524425) (lf 6241755211) (lf 7718199347)) (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 16443416787) (lf 3326217)) (node (node (lf 48932092846101) (lf 1876088) (lf 48932092846101) (lf 48932092846101)) (lf 828762948696850582) (lf 53332555817037) (lf 3260741)) (node (lf 6509830161) (lf 12953460897) (lf 13282196222757233557544) (lf 3187075))) (node (node (node (lf 13356032135) (lf 15704342563) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 8707854109071898132620) (lf 112434676557187076642734132)) (node (node (lf 3422740499) (lf 14362894422) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 122610110881943) (lf 3490077)) (node (lf 1946378259) (lf 66524816023577) (lf 139103053717661) (lf 3342675)) (node (lf 352291) (lf 1745091) (lf 1071985919098699946) (lf 9664225296))) (node (node (node (lf 5033517067) (lf 11677728814) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 62128917192777) (lf 8121131065)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 133603213631667) (lf 66526426882073) (lf 3309863)) (node (lf 102814874558603) (lf 172627285393434) (lf 1585320401054597152) (lf 3162467)) (node (lf 1876137) (lf 7047028807) (lf 139104127393965) (lf 102264782405656))) (node (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 131403384971407) (lf 133605361377491) (lf 1958111)) (node (node (lf 84023517546404981246148614) (lf 14630715482) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12416622741) (lf 1558296054712647706) (lf 3359035)) (node (lf 10537312397) (lf 16980123829) (lf 15638225095) (lf 3375473)) (node (lf 12282355879) (lf 6107537483) (lf 13577312604388730732592) (lf 100066027552796))))) (node (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 99740291233316286277107722) (lf 1085498367919587536)) (node (node (lf 139279) (lf 138550679928886) (lf 139279) (lf 139279)) (lf 1071952929991475342) (lf 8929188018558074372242) (lf 3227907)) (node (node (lf 118209782161559) (lf 16107044960) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 122610245066955) (lf 3350935)) (node (lf 157232310435854) (lf 16979959965) (lf 15235342503) (lf 3539313))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 7315496973) (lf 133605898215603)) (node (node (lf 114908697059465) (lf 117660629778496) (lf 114908697059465) (lf 114908697059465)) (lf 106114751783081) (lf 16443482325) (lf 3490065)) (node (node (lf 119307280490633) (lf 138554169589866) (lf 119307280490633) (lf 119307280490633)) (lf 100617260679318) (lf 68725987057749) (lf 3293511)) (node (lf 53328528744465) (lf 614467) (lf 1925227) (lf 3473789))) (node (node (node (lf 92919001325703) (lf 16241680498) (lf 92919001325703) (lf 92919001325703)) (lf 6862972516324592599178) (lf 183623811121166) (lf 1103514964915290292)) (node (node (lf 82814444134824463330082835) (lf 1876035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827363070096) (lf 122609976533143) (lf 3473695)) (node (lf 50031738724379) (lf 106115288719513) (lf 1135028616763637916) (lf 3490139)) (node (lf 1466531) (lf 1876173) (lf 110016382146554406048989228) (lf 15369109520))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 1417357) (lf 131955422757064) (lf 66527500640313)) (node (node (lf 954862087519248530) (lf 128657222615126) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 66526963769369) (lf 3457327)) (node (lf 837755303000948874) (lf 102816283967642) (lf 8929278099347788546210) (lf 3211625)) (node (lf 1368103) (lf 14564270279) (lf 9298240007367613317292) (lf 119856968712216)))) (node (node (node (node (lf 1204363) (lf 128653330300956) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 129207314768011) (lf 1085498367650955440)) (node (node (lf 385039) (lf 117660227125306) (lf 385039) (lf 385039)) (lf 62125695688745) (lf 7852433491) (lf 3350935)) (node (node (lf 963853893275631750) (lf 15704342629) (lf 963853893275631750) (lf 963853893275631750)) (lf 3825655831) (lf 8191345281055680184474) (lf 3473729)) (node (lf 2214830097) (lf 1135012671294636188) (lf 127558517047462) (lf 3342709))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 13758980237) (lf 133605831098546)) (node (node (lf 7674566190327676371080) (lf 15369502784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607919) (lf 5973401683) (lf 3211543)) (node (node (lf 6789122479188201341064) (lf 16241328242) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558553) (lf 68725987057693) (lf 3408207)) (node (lf 106113677893785) (lf 1663171) (lf 1630362445917274154) (lf 83572547584016))) (node (node (node (lf 900812294652502150) (lf 100067235512366) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913991695749628042) (lf 7583965261) (lf 991287)) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 999917878962077846) (lf 3195173)) (node (lf 6107127819) (lf 864792845495992488) (lf 53332555800657) (lf 3375457)) (node (lf 434217) (lf 12027664485213765386246) (lf 132507057873101) (lf 9664659472))) (node (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417126) (lf 63228026216531) (lf 208915598835820)) (node (node (lf 3691192343) (lf 138552827412566) (lf 3691192343) (lf 3691192343)) (lf 7852204085) (lf 119311374647496) (lf 3244337)) (node (lf 981886983751221386) (lf 16980123835) (lf 893029) (lf 3457387)) (node (lf 100617059377319) (lf 15638077641) (lf 1958123) (lf 128653061865496)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 12416589993) (lf 1053962173196812426) (lf 7852679219)) (node (node (lf 95667176464522) (lf 15369453626) (lf 95667176464522) (lf 95667176464522)) (lf 35737416605713) (lf 7852433429) (lf 3547567)) (node (node (lf 31337759301641) (lf 16241279077) (lf 31337759301641) (lf 31337759301641)) (lf 101717107957911) (lf 999919527894007962) (lf 3178821)) (node (lf 4362346521) (lf 175926222913568) (lf 66528037642313) (lf 3309943))) (node (node (node (lf 13355835527) (lf 1335392) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 15906611405) (lf 68727597867093)) (node (node (lf 7674638256168252833928) (lf 12885884992) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 5839052823) (lf 3277083)) (node (lf 7969822190145161576584) (lf 35737953542169) (lf 139103053766861) (lf 3162451)) (node (lf 105563922071704) (lf 11953940565911115726914) (lf 1071986469458690250) (lf 100065222246416))) (node (node (node (lf 1812062219) (lf 13087653934) (lf 1812062219) (lf 1812062219)) (lf 3288702989) (lf 6510223377) (lf 1684412238985347126)) (node (node (lf 14161240211) (lf 983107) (lf 14161240211) (lf 14161240211)) (lf 133603213615283) (lf 53332287348809) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 1585320401323098192) (lf 3490145)) (node (lf 1482915) (lf 963880284776317062) (lf 139104396091597) (lf 10939990040))) (node (node (node (lf 86321394720907) (lf 119858981978166) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510351) (lf 133605092925651) (lf 16980549869)) (node (node (lf 3691175943) (lf 128657491050586) (lf 3691175943) (lf 3691175943)) (lf 12148170901) (lf 51133398212635) (lf 3473717)) (node (lf 14832345243) (lf 16980074669) (lf 1941733) (lf 3309933)) (node (lf 12282306727) (lf 15638012041) (lf 62129722499121) (lf 138548666662936)))) (node (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (lf 15637881001) (lf 7315497035) (lf 13651113095330339110962)) (node (node (lf 82209907356971112272592904) (lf 12483231802) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 91882494649641645356941328) (lf 14295916693) (lf 3244301)) (node (node (lf 84628054252200188107210772) (lf 16913309820) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352135846) (lf 68725987057755) (lf 3293509)) (node (lf 6510092321) (lf 106115288670369) (lf 16175145161) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 15704809578) (lf 13745036271623) (lf 13745036271623)) (lf 102816082649227) (lf 5436432399) (lf 139104664576213)) (node (node (lf 5570224147) (lf 14630469699) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 119311441649815) (lf 3522845)) (node (lf 1946378251) (lf 94300641405253634983526424) (lf 139103053652125) (lf 3277145)) (node (lf 417827) (lf 1679561) (lf 1941613) (lf 13087408144))) (node (node (node (lf 9597722763) (lf 11677769774) (lf 9597722763) (lf 9597722763)) (lf 1417387) (lf 53331750363153) (lf 8121032793)) (node (node (lf 86321931657363) (lf 119861129461846) (lf 86321931657363) (lf 86321931657363)) (lf 133602945163411) (lf 66526963769429) (lf 3326247)) (node (lf 120407060603019) (lf 172627285327898) (lf 1859683) (lf 3195235)) (node (lf 1482925) (lf 5973352521) (lf 9298240007368016167116) (lf 105563317338136))) (node (node (node (lf 918828892453707914) (lf 128655075131446) (lf 918828892453707914) (lf 918828892453707914)) (lf 792729753094504590) (lf 120410953375891) (lf 1949918)) (node (node (lf 100615582834835) (lf 138553095848026) (lf 100615582834835) (lf 100615582834835)) (lf 16443187381) (lf 1558296054712582170) (lf 3391803)) (node (lf 14832345229) (lf 12953428125) (lf 15638225063) (lf 3408241)) (node (lf 11745419399) (lf 7181279307) (lf 1657386792527724592) (lf 102265050841116))))) (node (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 2751782921) (lf 129207314784459) (lf 1085498367919587504)) (node (node (lf 3154255887) (lf 105565599039546) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 8929206032956583854226) (lf 3260675)) (node (node (lf 118209782145171) (lf 16241279072) (lf 118209782145171) (lf 118209782145171)) (lf 3825655859) (lf 122610245066907) (lf 3375425)) (node (lf 157231907782670) (lf 864793395117523100) (lf 16040648871) (lf 3391859))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 14027432139) (lf 134156727894226)) (node (node (lf 114910844559503) (lf 119859653066816) (lf 114910844559503) (lf 114910844559503)) (lf 97318524493969) (lf 16443416725) (lf 3522833)) (node (node (lf 119309428007061) (lf 133057014022256) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 53332555767837) (lf 3342663)) (node (lf 53330676293657) (lf 680003) (lf 59930564976683) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 983075) (lf 92919001391241) (lf 92919001391241)) (lf 8633913991695816810658) (lf 183623408467982) (lf 1135041811574325428)) (node (node (lf 10134659219) (lf 1876163) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 999917878962176198) (lf 3490079)) (node (lf 3959644179) (lf 101717107875993) (lf 1135028616360984732) (lf 3539291)) (node (lf 1859747) (lf 1876181) (lf 110016824868412175078228012) (lf 128652524994576))) (node (node (node (lf 13624270987) (lf 11677925422) (lf 13624270987) (lf 13624270987)) (lf 1941677) (lf 114912656949392) (lf 13872496542763149099064)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 3825639475) (lf 103972048106303450790821912) (lf 3506479)) (node (lf 981870491076804746) (lf 12953542837) (lf 1876069) (lf 3309929)) (node (lf 30239724216359) (lf 15638012103) (lf 16175194347) (lf 10201333784)))) (node (node (node (node (lf 1335435) (lf 131951865233436) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 1053962173263995074) (lf 1990771)) (node (node (lf 96216999387275) (lf 119859250413626) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 7852466261) (lf 3449251)) (node (node (lf 963870385950048390) (lf 15705350250) (lf 963870385950048390) (lf 963870385950048390)) (lf 3691307031) (lf 999920078253867162) (lf 3506497)) (node (lf 4362346525) (lf 1581121) (lf 130857454583974) (lf 3162487))) (node (node (node (lf 13355786375) (lf 14630469667) (lf 13355786375) (lf 13355786375)) (lf 90068884532266470469812234) (lf 14832771277) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 128655746220096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 5973401671) (lf 3277079)) (node (node (lf 7969714099905612644488) (lf 138554706460786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023607) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 106113677893777) (lf 1728707) (lf 1630361895557480490) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 102266258800686) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 6510223433) (lf 942167)) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 999917328870719638) (lf 3227941)) (node (lf 6107389979) (lf 864792845495992472) (lf 53332555800609) (lf 3408225)) (node (lf 10773348927599370633250) (lf 14430052551) (lf 132507057873069) (lf 138548129792016))) (node (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417102) (lf 63228026183699) (lf 208915598835804)) (node (node (lf 5838675991) (lf 14630518874) (lf 5838675991) (lf 5838675991)) (lf 11363716797751741530132) (lf 119311240331416) (lf 3162419)) (node (lf 1286173) (lf 12550840477) (lf 958565) (lf 3506539)) (node (lf 96218610196615) (lf 14027399305) (lf 16040943791) (lf 131951596797976)))) (node (node (node (node (lf 873787397950750854) (lf 11677319203) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653513) (lf 1679437) (lf 64329148424243)) (node (node (lf 95667176464518) (lf 128655343566906) (lf 95667176464518) (lf 95667176464518)) (lf 62126769446957) (lf 14564368595) (lf 3383707)) (node (node (lf 48929945346057) (lf 16242221170) (lf 48929945346057) (lf 48929945346057)) (lf 101717107859607) (lf 1810525) (lf 3195205)) (node (lf 6509830169) (lf 1441187618644951072) (lf 66528037642281) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1876003) (lf 11208417415) (lf 11208417415)) (lf 102815948431499) (lf 14832738445) (lf 68727597867061)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 122610110882003) (lf 3375389)) (node (lf 7969822190145161560200) (lf 66524816023605) (lf 121510733389981) (lf 3277139)) (node (lf 105563922071696) (lf 1646787) (lf 1071986469458690218) (lf 102264245534736))) (node (node (node (lf 2885902347) (lf 117659421818926) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 7583965201) (lf 8121131113)) (node (node (lf 14161436819) (lf 1597560) (lf 14161436819) (lf 14161436819)) (lf 133602810945683) (lf 66526963769431) (lf 3162407)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 1585320401323098144) (lf 3514795)) (node (lf 1417385) (lf 1646665) (lf 139104396091565) (lf 95667712540696))) (node (node (node (lf 95117487743115) (lf 12214599734) (lf 95117487743115) (lf 95117487743115)) (lf 97318524477583) (lf 118211795902611) (lf 16980549853)) (node (node (lf 5838659591) (lf 131956025983066) (lf 5838659591) (lf 5838659591)) (lf 16443154611) (lf 1558296054712647754) (lf 3424567)) (node (lf 10805813397) (lf 16980074653) (lf 2007269) (lf 3342701)) (node (lf 11342766215) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 10940022812)))) (node (node (node (node (lf 1543626759) (lf 12482723875) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 5436448781) (lf 134706483716307)) (node (node (lf 82209907429036952849072140) (lf 138550948364346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783085) (lf 14832836821) (lf 3293453)) (node (node (lf 88520954929289) (lf 131957099724906) (lf 88520954929289) (lf 88520954929289)) (lf 101167352135830) (lf 53332555816989) (lf 3342661)) (node (lf 53328528777241) (lf 106115221553312) (lf 16175145129) (lf 3375485))) (node (node (node (lf 9740205152083657170950) (lf 16107044899) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167055019) (lf 5033746447) (lf 139104664576181)) (node (node (lf 3422773267) (lf 14631329882) (lf 3422773267) (lf 3422773267)) (lf 7084346957107568115856) (lf 122609976631495) (lf 3359007)) (node (lf 3959660571) (lf 106115288719541) (lf 1135028616763703500) (lf 3359067)) (node (lf 811043) (lf 1745097) (lf 68727060930667) (lf 117657408552976))) (node (node (node (lf 11476770955) (lf 15369355310) (lf 11476770955) (lf 11476770955)) (lf 15906218155) (lf 62128917192721) (lf 8121032761)) (node (node (lf 99516339658901) (lf 14362083414) (lf 99516339658901) (lf 99516339658901)) (lf 133603213598867) (lf 53332287332377) (lf 3162411)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 13060772240729089523746) (lf 3309923)) (node (lf 1876141) (lf 7047159881) (lf 9298240007368016167084) (lf 10201096216))) (node (node (node (lf 918828892453732493) (lf 131953610063926) (lf 918828892453732493) (lf 918828892453732493)) (lf 1071953480082866342) (lf 133605092909203) (lf 3162371)) (node (node (lf 118207768879251) (lf 827488) (lf 118207768879251) (lf 118207768879251)) (lf 1482901) (lf 1558295504352788506) (lf 3473723)) (node (lf 8117288054694580748428) (lf 16980123821) (lf 15637995687) (lf 3457393)) (node (lf 12282290311) (lf 7181393995) (lf 1657386792259289136) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216a499c47b098d 0x171a49ac7c30526 0xa6c42849378ada 0xa443dc49398526) (w 0x110249cc9390f66 0x188c264493b88a6 0xfac1e4493d863e 0x25063d586be927f)) (q (w 0x25160c089438e0e 0xe524a3c7ab0e0d 0x13943f749499286 0x6024a5c929120a) (w 0x1a54388494d829e 0x1c3a4a7c3970e23 0x254636383970d26 0x16223cbc7990f2d))) (q (q (w 0x13ac1e449538ac6 0x255e3d586e092ab 0x1d324acc19d0ab5 0x25760c2895b9282) (w 0x1d3437dc7ab0df5 0x25860d4855a92bf 0x258e192820f063d 0xc7a370c9470dc1)) (q (w 0x84c2d14965864e 0x25a623d850a92cf 0x1dea4b5c427127d 0x10ec1e4496d8f56) (w 0x25c63a6855a92df 0x1dca364c6950d91 0xed42e387190f22 0x1a963ab86a48b8f)))) (q (q (q (w 0xc8a4b9c23f0509 0x16d24bac10103f2 0x255c3bd49778c3e 0x25ee148839692f3) (w 0x25f647b851f101d 0x25fe37287810d89 0x16d24c0c1e50649 0x60a4c1c3ad0762)) (q (w 0x261e0ce8985829e 0x2626433864b10ad 0x262e32586531105 0x262c475864d10e5) (w 0x263e114826e931b 0x26460ce81990f85 0xe5c2ad86650bfd 0x1996383874d0ef6))) (q (q (w 0x264e0e282df002d 0x2656324856311f1 0xb3c365879b0ddd 0xbf432346ef839e) (w 0x266631b866c932f 0x23dc2f582a30c0d 0x13324cdc5bd0b7e 0x60a4cec67d0b0e)) (q (w 0x3b40c2499f92fe 0xbc417049a1832e 0x269637d87069347 0x269e0ce839306b2) (w 0x162a4d4c5cb0c09 0x250c0c249ab83f6 0xdac44f49ad872a 0xd240f149af916e))))) (q (q (q (q (w 0xe041bb88869363 0x1e8c3a749af935e 0x20b400b49b38f42 0x1a5c3cf49b59176) (w 0x26e63ab8754936f 0xe542ac89bb8e1e 0x26fe3c0872e937b 0x1cc24e0c2b9073d)) (q (w 0x270e37387318eae 0x1afa347c68f0ded 0x256c2ac46f7936e 0x1e843d18708936f) (w 0x5640ae8016938b 0x27263d5873e938f 0x1a4c38049cb8e9a 0x273e3d186fc939b))) (q (q (w 0x27343a249d18d82 0x20844e3888e939b 0x20c400b49c79116 0x55c0ad8831917e) (w 0x1e7a4e3c9c702be 0x209400b49d39392 0x230c00b48259146 0x208400b4835906a)) (q (w 0x9841c548219116 0x1a3438f49d5873e 0x26c24ebc6d5076a 0x13a44aa49b18696) (w 0x27660fd827e92ab 0x1b924edc9bb0729 0x1c3413886e58d22 0x5ac006816893bb)))) (q (q (q (w 0x4400a816482d3 0x20e641c801682d7 0x277e1d683af0a15 0x19e24f0c2c706b5) (w 0x24c24f1c5750aee 0x1afa4f2c8ed0c96 0x194c43646bf92da 0x207400b49e7914a)) (q (w 0x1a54374481d90e2 0x27a611982808dd3 0x2294439832f11d5 0x27b60fd832493d7) (w 0x1e824f7c5350791 0x1a4c36349f18f46 0x1be43ce86cc8d8f 0x192c48449f3839e))) (q (q (w 0xa7c0f149f591be 0x238c41681e293ef 0x27e638a83b4905b 0x212e48e884b03c5) (w 0x27ee446864b1139 0x1a360e7868d0da9 0x1b561da82eb0e3e 0x18a24fbc2a513ed)) (q (w 0x27fe2b889fd8aee 0x280642d823d1069 0x280e0e081c50649 0x28161d583af099d) (w 0x281e45a86491165 0x2826436864d1169 0x21dc505c64d1211 0x1a4c3aa8559141b)))))) (q (q (q (q (q (w 0x229432788b28d27 0x28463298876941f 0xe52509c5630b6d 0x7ec1414a1593ba) (w 0x1caa50cc2ad142f 0x28763a68a1b8f56 0x1e8c3a04a1f888a 0x288e2b1862c9443)) (q (w 0x1114512c9bf0d89 0x28a62ea860a944f 0x28ae0f8859f0b1d 0x28b60e081c50639) (w 0xc72517ca270309 0x28b40fd89f705e6 0x246c32588e293ef 0x7ec2f8858e945b))) (q (q (w 0x28ce0fd82849463 0x28d61d583b10b21 0x111251bc9510309 0xcf2397c6910e5e) (w 0x28e648c89f393e6 0x28ee40c8855002d 0x280e5028a03002d 0x23ba51ec2f501c9)) (q (w 0x189a51fc8090282 0x612520c5710aee 0x1322521c27112fe 0x183223bc4e908ee) (w 0xa941414a458426 0xb6418f4a4783da 0xfc43064a4981fa 0x1a443bf4a4b87d6)))) (q (q (q (w 0x215c26b8866949b 0x242c29188ee949f 0x99c2dc4a519012 0x1eac3b44a5384ba) (w 0x295e114835c94ab 0xd3e1a881d9069d 0x2aa1a8c28f072d 0x1da252cc05f00ca)) (q (w 0x29761c98a5b928e 0x297e0eb81dd0699 0xe4a530c215057d 0x8741fb4a63938a) (w 0x299e17c838a94cb 0xe4a2f1c5750bc5 0x26941ad4a698e0e 0x1e6c33f4a6b8726))) (q (q (w 0x73c00186cb14db 0x1e1e3d1878694df 0x392538c2870c15 0xfcc0254a738946) (w 0x9bc370839494eb 0xa53bc28f0dc3 0x16aa33fc6810cfe 0x1df2340c6970ed2)) (q (w 0x96c125476993e2 0x29e63d186e28efb 0xcbc3f946fd8dfa 0x26941ae4a7b865a) (w 0x22741148866934b 0x2134197885094fb 0x1a5634a870294ff 0x16ea381c6fb0f3d))))) (q (q (q (q (w 0x119a540c06900d6 0x2a0e303860b07da 0x2a1603280670b75 0x1caa543c5cb0b6d) (w 0x1a44386472b92da 0x172c33c46918efe 0x27be29889ee92db 0x1db2544c1610a1d)) (q (w 0x2a3637f8a8b8f02 0xa02547c3010cf1 0xa02548c25d04c2 0xb341ad4a93841a) (w 0x2a5611485ac859b 0x16b4546ca8d06b9 0x2a663d1876a952f 0xd6254dc2a70505))) (q (q (w 0x16743024a9d8d2a 0x25e64bc826e953f 0x18123b5ca790ed5 0xebc28a4a798b7a) (w 0x1e6c39a4aa1875a 0x1e6c39447358e2a 0x2a8e30688b08e53 0x2a96431828f0f91)) (q (w 0x2a92553c26b0522 0x16fc3384aa59272 0xcce19988b49553 0x17f2555c47b0a29) (w 0xec2674aad8b7e 0x127c1e44aaf806e 0x12841f983c89563 0x29c62de8a7087e7)))) (q (q (q (w 0x5a559c1d706a5 0xe7a3eac7e10faa 0x1e7c33847e185f2 0x29b438a46978d2e) (w 0x29ba38ac3b50006 0x191a165c2c90596 0x5a536c6770602 0xb6c19241d183a2)) (q (w 0x2ad616d836494df 0xe7a4ebc9d7039d 0x128433c4ab784c2 0x2aee34a835a9573) (w 0x2af646e81451009 0x151255fc9db0aad 0x156a2a1c5430786 0x1d5c3c1454588be))) (q (q (w 0x8e410781e29583 0xd9418f832505f2 0x11ec2644ac385b6 0x2b1e2528626958b) (w 0x1322564c4790a1e 0x284a565c4cf07ca 0x9644eb4a138bda 0xcdc19c8495084a)) (q (w 0x5c40b9866f0ce2 0x1c1c35b879f0726 0x2b364ad85568d6f 0x4e428b8acf8302) (w 0x15245558ad18a16 0x10a42874ad388f6 0xb6c3164ad58a2a 0x2b663d186c095af))))))) (q (q (q (q (q (q (w 0x6641ad89d10305 0xfec200871495b7 0x63c0a086b695bb 0xfb41f1858e8d6f) (w 0x2b862b1862695bf 0x19e2571c9d106b9 0x1ac2094ae584ce 0x1cfa573c50f0a16)) (q (w 0x12a234bc4f70d2e 0x181a25ec4c3097a 0x28742aa44c38572 0x16a2574c4530886) (w 0xfa40264aeb8b7e 0x2b643a04aed805e 0x53c27e894d0e83 0xffc0a084fc95b3))) (q (q (w 0x2bc63c0874295df 0x16bc27b876d8eda 0x8cc0f14af387fe 0x2bd60fe81f1002e) (w 0x156a57bc5d90791 0x2bee0c18af992b6 0x60257ec08508aa 0x147427e4aff827e)) (q (w 0x2a4e54982849603 0x13ec581c9cb0aad 0x1d565608754960b 0x17f2560c2db0c51) (w 0x114c2ac4b0788a6 0x183433a85e49613 0x19ec10081d7041a 0x78c2e986469617)))) (q (q (q (w 0xbdc58581f5161b 0x120c2c586270c5a 0xf541df83e707c6 0x2c2e2b1867b0b6e) (w 0x2c3e0f185cf0b45 0xb4c5874b118c82 0x84c1e48b110c52 0x1dfc57884fe961f)) (q (w 0x114c42785f7029e 0x120c260885b1586 0x215442f881908d2 0xbdc586477f90b2) (w 0x218c3bf86270c5a 0x80458783bf0b3a 0x16242c885930426 0x19ec42a885f1032))) (q (q (w 0xe4a3bfc5bd0ac6 0x5fc4288a7f0312 0x213c3fc8ac306d6 0x1cfc580814f0282) (w 0x1e7c3d187ab0e12 0x21a428e866b0f42 0x18f425384a510ce 0x189c42d83c90c5e)) (q (w 0x2c2c25f83cf098a 0x1ac2de88590efe 0xfe4206840b00c2 0x217c40c85bb0b6e) (w 0x342b1867b10aa 0x90c32082e08eff 0x158c3bf86270c5a 0x11023d5c00d1032))))) (q (q (q (q (w 0x602561c55b143a 0x114c2fb4af195f2 0x2c3603a806e9617 0x7d4587c59f0b15) (w 0x18f40f185e51627 0x1dfc313823b0c82 0xf0c42f88190ac6 0x113c2ad477f8cf6)) (q (w 0x2c5e2728556962b 0x1f5a3bfc77f0f55 0x97c12247ab832e 0x19ec31685bb1326) (w 0x206442a877f0ac6 0xb74326884c9633 0x18b44338819002e 0x1dfc58c88550b62))) (q (q (w 0x1dfe1bb87f88b63 0x2c6628e851f10d2 0x7cc58dc3470645 0x1c7e38f83b483e7) (w 0x2c3a58ec0410259 0x2c3e0f185e503ee 0x2c442c4803b0b15 0x190431e8b0f03ae)) (q (w 0x16c41e185630c4e 0x16c642f88190cf6 0x1562587c1050fad 0x90c4c94b118892) (w 0x26c64d8839e963f 0x1d64590c7110725 0x131c01c84c89647 0x2c9e5918556964b)))) (q (q (q (w 0x2ca62fb87550aa9 0x19f2595c72b0bed 0xc8a2d8c5ed0b62 0x191a596c03b0072) (w 0x2cbe313862d05ee 0xf242e88b318ac6 0x16c642a885f0b62 0x602599c9cb0ab1)) (q (w 0x179c33e4b3581f2 0x2ce610a8322966f 0x1ecc3eb82bd1361 0x6740cd819710a2) (w 0x26c642f88190312 0x19f259dc3430639 0x9142dd4b3d8bda 0x2d060fa858a967f))) (q (q (w 0xed25a1c4530aa9 0x1d3c5a147198e32 0x19aa3d0c7a10f46 0x1da43354b438cae) (w 0x2d1632e86590bee 0x16242c5803b07a9 0x16244b38590968f 0x2cf425f898892cf)) (q (w 0x158c2f689670b62 0x104459f4b4990be 0xf541008590967f 0xb4c16a8b3f000a) (w 0x158c5a3859f03c6 0x11d424d86290bda 0x173c2e683c908f2 0x215442f88191692)))))) (q (q (q (q (q (w 0xd7a2d8c5630b62 0x6a43d94b3f829e 0x2d2e02080ac9693 0x13ba5a6c14f09f9) (w 0x2d3e26384cf020a 0x156238ec71d0769 0x2d4e2218b51943a 0x11540cd8b55810a)) (q (w 0x5043bf884e96af 0x1cd41da477f829e 0x2d6650f855a8e6b 0x66c42882bd0f65) (w 0x1d5c3a24b5b833a 0x2d760b185148e8b 0x12a239fc9470e7d 0x14c433c494781c2))) (q (q (w 0x16d4036841096bf 0xcec5874b618b6e 0x21a2587c85114fe 0x2d8e28b851d0cf2) (w 0x2d961e580e70995 0x9125b3c13909f5 0x19ba5b4c36104ba 0x1b45b44b6b8e06)) (q (w 0x16d440c8a130c5a 0x20662f685b10ac6 0xc725b4c0850305 0x60a5b6c31f006e) (w 0x2dbe0428a27944e 0x28f24c0c0e71301 0x7141714a3d8192 0x8060e0820085c7)))) (q (q (q (w 0x1912241c3af0905 0x71c2b246458aee 0xf561d583d48acb 0x912243c3af090d) (w 0x70c12342458386 0x92e0e1824a848f 0x1042124c1c30491 0xebc2424411875a)) (q (w 0x190e2bb8642890b 0x265a170c1c505c1 0x15dc32349978aee 0x9360e1824c8c8f) (w 0x104a2f0c5750bc1 0xeb42074413875a 0x10561d68414881f 0x168a4b5c3ad12d5))) (q (q (w 0x15d42f245a38ae6 0x17762ba85dc8bcb 0x268a2efc5750bbd 0x152455549a3838a) (w 0x2a961c78aa49557 0x1df21f9c57707e5 0x1294536477d8386 0x16662b5859894db)) (q (w 0x10121e6c3a30799 0x6ec1174405874a 0x166e2b5859a845f 0x18e231dc56f0c75) (w 0x6f416746398ade 0x17262b685c8859f 0x11c22e2c56d0b89 0x6e40f54471874e))))) (q (q (q (q (w 0x15860df856083d7 0x11da0dfc1bf0abd 0x4040f9447781fe 0x6f60de86ee83e7) (w 0x28e22afc39913ed 0x70c57a46ef908e 0x28e61d28adc93ef 0xa344c6890005)) (q (w 0x1a0c001468b8d16 0x1a1634280028d07 0x312001c6870005 0x1b2c0e740c58d52) (w 0x1aa636681ce8d0f 0x73a365c6cf039d 0x1b4c0e746cd8da2 0xbbe37a82ee839f))) (q (q (w 0xed2367c7170769 0x1e4c32a43b58e36 0x1b4e3ca86548da3 0x1ae232ac78f0ca9) (w 0x1e6435846b98f46 0x3163cc80c48d63 0x1aea351c7810d45 0x1c4c35346bb8eae)) (q (w 0x1af638986bc8d4f 0x1c8237ac79b0eb5 0x1e6c35547138f36 0x1b5e3cd86d68d57) (w 0x195236fc79b0dbd 0x1e743ae46558f36 0x1a0e3ce86828e2f 0x1b3a354c79d0d51)))) (q (q (q (w 0x1e4434c46cf8f3a 0x1a163c886848d33 0x1c62365c7910d95 0x1de400147198f22) (w 0x1b363bc86cc8007 0x1a7a1dac7790769 0x1d2c392469f8e96 0x1c863a587388e37)) (q (w 0x1c72344c74b0d11 0x1c1434d471d8e96 0x1a8638286a08d37 0x1bca36ec7050db9) (w 0x1c1434546f38e0a 0x7060e080168d17 0x5a0eac1d5002d 0x70c00b41c7838e))) (q (q (w 0x7160e280168387 0x5a0e9c1d3002d 0x211400b4705904e 0x1ce642080168e4b) (w 0x5a3a5c7f7002d 0x20f400b47579092 0x5e3d880168eb7 0x78a004c00903c5)) (q (w 0x4c0f1400f801e 0x78e41481e28027 0x6fa2b0c3a90ac1 0x15a42b041bf8752) (w 0x6fe2b481be8ac3 0x15922b4c8c71071 0x15dc53645658ae2 0x71e1d881c68ebb)))))))) (q (q (q (q (q (q (q (w 0x78a382c3a10e09 0x234c39241e3918e 0x1ce646787388e4b 0x1d5a3a5c8030e95) (w 0x232c3ad475791ae 0x5e3de80168eb7 0x1cb23bcc19b15f9 0x273c1ad47819442)) (q (w 0x1e460a2835a8f1f 0x1e4e00780090389 0x182a3cac3ff09fd 0xffc56c4799886a) (w 0xd9412e82488f37 0x1e8e00680d50f3b 0x2143d8c7410305 0x1fde24c8ac68f7b))) (q (q (w 0x126e314849b0c59 0x111c413ca250305 0x15e62bc867c9053 0x178a41cc5e90cf9) (w 0x20f6302860d04c6 0x1782420c74109fd 0x3cc34545e184ce 0x259a422c18501ee)) (q (w 0xcec1c948498796 0x232e2918aee918f 0x2954536c55d0b51 0x35c2414ac7965e) (w 0x2b76323862a8907 0x1d8257ac1ff0645 0x9223b0c5610d16 0x1a2c39d424980ca)))) (q (q (q (w 0x4c0048a3a95fb 0x11a43154b71801e 0xd4a5bac2c716e7 0x2dde537831f03ea) (w 0x214413c8270885 0x21422b882696f3 0xffc3de84fc96f7 0x259616389648f7b)) (q (w 0x28ea5beca990b51 0x11fc2674b7f87a6 0x2e0e1e984ce9703 0x28e25c2c9f10cdd) (w 0xf2c2204b8788de 0x2e165c286c09713 0x1cb25c5c64910cd 0xffc34b4b7d96fa))) (q (q (w 0x16f430546978b7e 0x26fc2234b8d8ce2 0x2e461ff84f6971f 0x6045c9c9430725) (w 0x17dc3958440972b 0x2e662e7860a972f 0x7025cdc0e70999 0x1c743ba4b9d8066)) (q (w 0x33451d4b9f8b8a 0x28ea5d0c4c9164a 0x142c28780cd00d6 0x2da25d1c4c9164a) (w 0xa1c2ff4ba5827e 0xe7c13082c2974f 0x2eae2df85f69753 0x186c3098b6b0f21))))) (q (q (q (q (w 0x4e40c047918a46 0x2ebe2f08678975b 0x17fa5d8c14f16d1 0x13ea5d9c3970d22) (w 0x19125dac1410a46 0xf2c2674bb78602 0x2eee01a84ce9773 0x17825dbcbb70cf1)) (q (w 0xf2431e8b630b62 0x2bf22f0c85510be 0x8b406084710046 0x213c27b84fd0886) (w 0xb6c1ff85af0882 0x189c31588610aba 0x192c42684751032 0x272452a864d1312))) (q (q (w 0x17842aa874d1436 0x21541e484890c7a 0x219c40b885310be 0x8b6431845310ca) (w 0x114c5618b6515e1 0x2d961c0885095fb 0x1dfc57e4bbd833a 0x16a42de86790c3e)) (q (w 0x1d344b38a550aba 0x2ef4561855b0796 0x218c229885f0cf6 0x1eac5614afd87fe) (w 0x131c26483cb020a 0x1dfc27f47ab88a6 0x156c3a689c9177f 0x2bf43d58469177a)))) (q (q (q (w 0x147c3fc864d109a 0x219c43184530a2e 0x11c23d5c85907fe 0x1c9c39d83cd0766) (w 0x8c02a80c10d16 0x2bf649d84f709fa 0x2ba43a68a1b1392 0x214c1ff87ab0aaa)) (q (w 0x218c2298865102e 0x2dfa3d5c4ab10b2 0x11fc2da89670816 0x16c440c85630bda) (w 0x217c4c487ab10c2 0x8b642c822d10ca 0xe523bfc77f09f9 0x181414384611692))) (q (q (w 0x9142db47ab8c0e 0x1fe430f8b19070a 0x172258cc51f16c6 0x2d262d785a904a6) (w 0x29fc3d5867b1279 0x2d8c1c08851161e 0x147c3fc83270baa 0x29b62de8a6c927b)) (q (w 0x1c3c3d989b912c1 0x1eae30287ab08c2 0x1eaa4b0c85f16e1 0x25842cf86050892) (w 0x18fc1c0838510a2 0x1fe42f485d516c6 0xcec59047ab8a3e 0x21443eb8771034e)))))) (q (q (q (q (q (w 0xe042ae80e10b52 0x2d8c31384a90b7a 0x1eac1e4863d08ea 0x215428b851f0ff2) (w 0x68c55f4a7f90be 0x25841bd88511643 0x1fe42cf828704c2 0x10bc29e86050c16)) (q (w 0x2dc62ea85e90cf2 0x15543a689c90efd 0x167c130896096ff 0x2dfc22486050c16) (w 0x18fc5e0c5e916ff 0xffc2ea8b711787 0x1cd639a8470978b 0x1554060844f0896))) (q (q (w 0x1d144dc84f709fa 0x2f042de85a90ede 0x189c315855d05a6 0xf24244863d08ea) (w 0x19344268a7f178a 0x217442f885507fe 0x2f06255886510a6 0x2c6430f840b0b69)) (q (w 0x2f0c4b64b1996c6 0x158c2da83f90852 0x179c23a83c91632 0x2f0443085b11032) (w 0x2194433885f10aa 0x21a442c822d1312 0x2f0601183cc845b 0x2f0e22984431276)))) (q (q (q (w 0x11245adcb5b0c15 0x8b25e2c5550aae 0x8b6433885b0c92 0x2f1e29d853d0791) (w 0x6440ce8b650ff1 0xaf41ca885096cb 0x115430587b3050e 0x13da5e4c5590892)) (q (w 0xf2c4e484cb08d2 0x17dc5cb81050ef6 0xffc326865d109a 0x1f5c2de85b110c2) (w 0x13da5cbc45309ca 0x17b423485b507f2 0x1dfa5e5c8190ac6 0x2f365e5886107fe))) (q (q (w 0x1d3c5e7cb650ab1 0x114c5cb8bcd1442 0x1d143bf4b9790b2 0x189c2ae85a90ede) (w 0xf241ff863d08ea 0x16f42d885d510c2 0x2f223bfc85f10aa 0x2884388874f16ca)) (q (w 0x1dfc2f48bcd0e8e 0x293c42c8b9710c6 0x21a45c5886510ce 0x19745958bc28eff) (w 0x16f42d8886107fe 0x2c62595c4d709c2 0x21942f088190bda 0xe4c3888732972f))))) (q (q (q (q (w 0x21841ff86611786 0x2cac1c08851172e 0x153c43284d710c6 0x1c8c28f87f90a9a) (w 0x214c42e851b0d9e 0x251a5cbc4e109ba 0x2c624a3c63d08ea 0x2c662ea88190bce)) (q (w 0x24f4587821f0269 0x18fc4b08393064e 0xe04428838516c6 0x24f628f87f90baa) (w 0x2f262218bc10881 0xffc49e87071436 0x251c1e48b1910c2 0x1b3c3fc8723172e))) (q (q (w 0x146c2a7854d0a3e 0x2e2c432877f0a2e 0x135c26e84e50fae 0x21541168a4f09c2) (w 0x216c429885d10be 0x8b6434885910ce 0x1dfe39380c10d15 0x13f449ec0570046)) (q (w 0x2ba45e1893b09ee 0x21842ca83ff0b5a 0x214c2de85b11652 0x2f3458cc453102e) (w 0x29544e48a1b0c96 0x155432488650e9a 0x218c42d84d108a6 0x2df25e8c86910ce)))) (q (q (q (w 0x1c8c3af8bc30ac2 0x156a5bec6cf0e3a 0x17dc3c189b9177a 0x21841ff8b7d0b2a) (w 0x214c42e85bd0b62 0x218c229886910ce 0x2b0a5bec8650956 0x7d458d4bbd87fe)) (q (w 0x21345e9c1051787 0x18fc1c289610c9a 0x13bc2768b7d16c6 0x2e2c43285e10786) (w 0x146c28c851f0ff2 0x21a4433885b17a2 0x127c55c45e189a2 0x163c25c88389573))) (q (q (w 0x17a44b0859f03ea 0x2624315884d05e6 0xf2431e84970c9a 0x217c42a85d50bae) (w 0x12dc33e4b7d90ce 0x21841ff8b7e97a3 0x2dc431f8bd11032 0x2ae41e484d10bd2)) (q (w 0x13b442a885f16fa 0x2e2c4328b7d1572 0x8b42f0886910b6 0x29742d444ed90b2) (w 0x1f5c2ae81a70676 0x217c42a89550c4e 0xe04428898914bb 0xf241ff863d092e))))))) (q (q (q (q (q (q (w 0x16f42d885d510c2 0x2164433885f10aa 0xf225b8c86910ca 0x21945b88ab90f56) (w 0x13b428f87f91716 0x215411684d10bc2 0x21a442c885b10be 0x11043918bc0845b)) (q (w 0x13842a686cf0886 0x17860d3839289db 0x259a55cc64910c9 0x158c2f6867d097e) (w 0x192443288191312 0x2dc6433885f10c2 0x2df61e58469098d 0x17125bfc93b09ee))) (q (q (w 0x16742c445c58ee6 0x2f461e785e91783 0x17dc3c189b9179d 0x1e0e22985bd0cba) (w 0x8b45e681891665 0x2e2c432886909e2 0x21842b18b60979f 0x1d344e484f707fe)) (q (w 0x19ec2348b650ab2 0xef41e784cd0996 0x19344268105179e 0x13c442a88690f06) (w 0x2e2c4328a4f09a2 0x114c43384e50fae 0xef45b0478390c6 0x158c2f68b7116cb)))) (q (q (q (w 0x2d142de85bf10c2 0x13c443388550f06 0x218c2298b8b10ca 0x2dc62b18bd08f07) (w 0x18125eac0c108e1 0x181a5ebc3e707c6 0x16c25ecc60b07da 0x2c6c4b045b196e2)) (q (w 0x18ac26582d30b0a 0xf2431e84750c4e 0x217c42a85d50bae 0x1c843af4b1b820a) (w 0x16a4060856108e2 0x272452a8b0109ee 0xc7a390c66b0f3e 0x7d431289610682))) (q (q (w 0x2f441e7858f0996 0x21a42eb8b1b0b3a 0x16c443083ff0e42 0x4142f488650b7a) (w 0xf4c0ff85909637 0x102c23f8a3b17b7 0x2dc42da8b611032 0x2f762f488550ac6)) (q (w 0xa1c15e839710a1 0x182c3d9871117bf 0x11242a984550e8e 0x21944348bcf179a) (w 0x213458d85e90cc2 0x1f5c3c186590c9a 0x219c26b84dd09ca 0x2f365c584d1149e))))) (q (q (q (q (w 0x2f3e5808bd509ed 0x11543058bdf0f65 0x26fc5e484490aa6 0x2f3c3a387430e22) (w 0x1b3c1da87230e6e 0x214c42e87210b86 0x15022a9c3ff0bd2 0x19e41a28a61070a)) (q (w 0x189430f8463063e 0x16745e884cb0c0a 0xef41df8bd717b2 0x21842a98869179a) (w 0x17a40828b1b17ba 0x19343308659109a 0x135c27084d109e2 0x2e2c4328a4f09ba))) (q (q (w 0x1e0c43384e50fae 0x170e14383968aa7 0x2f22390c5ed12a5 0x13dc27e893b127a) (w 0x21841ff85ad15d2 0xf5c1e785930e42 0x214c2de8b191652 0x2f2a3c1c453102e)) (q (w 0x21542f6856316ca 0x2bf4574493d89e2 0x1e0c49e886107fe 0x1d3450d89c914aa) (w 0x114c2aa89890c96 0x2194433881710a6 0x18323c1c5531716 0x1754434493d857a)))) (q (q (q (w 0x122424683c90cd6 0x254e2de885f10aa 0x1d82530c5b117b9 0x16a402a80230182) (w 0x110422184fd09ee 0x1d3450d89c914aa 0x2b1a3b0c3ff0aaa 0x254c1e4879f0baa)) (q (w 0x30423487350912 0x217c42a84fd09ee 0x16f4432885310ba 0x1c7431a866a92a7) (w 0x15840c4875f045a 0x1d3c3cf85a90aae 0x1d0c51089c91516 0x219c429885d12a6))) (q (q (w 0x13c44328a6110c2 0x175c4d846358b7a 0x1dbc4dc8557107a 0x2f442ce855d0b52) (w 0x113c2258635077a 0x214c2de87610892 0x17a43258553102e 0x2134530886107fe)) (q (w 0x218c4c488670c9a 0x13c45c588650f06 0x11c41d98bc88c6b 0xc34187370e46) (w 0x13dc02a80230182 0x2724220844309fa 0xece2aa874d1436 0xc9c58782d3063d)))))) (q (q (q (q (q (w 0xad415e866712c2 0x181430585930b3e 0x1d443cb85e910ce 0x30439a848d178a) (w 0x214c42e84fd09ee 0x298443083ff0bd2 0x27242788865109a 0x1ecc5ad85570e9a)) (q (w 0x1124227844b08aa 0x21841ff86350766 0x192c42685e914c2 0x1e0c431864d1312) (w 0x219c40b88530aa6 0x3065c5886509e2 0x17b41d9c5630b69 0xfe41ff88610aa7))) (q (q (w 0x146c429885d09da 0x4ba31ac4d70a32 0xfd40d5896101be 0x174c39087b30b42) (w 0xffc27a886116d2 0x1dec3648a1b09da 0x2cac2fb83cf0f0a 0x1fe428e88690b7a)) (q (w 0x153c26b84d10a3e 0x1c8c27287d70a9a 0x214c42e84e10d9e 0x21a22a7c5190a36) (w 0x2efa3a8c51d172e 0x1d441e784cb08d2 0x17fc12b893707fe 0x286c510877b0bee)))) (q (q (q (w 0x218c2a786350e5a 0x1534268851d10d2 0x138438c877310ca 0x146428d885310ba) (w 0x1cb454c8b488a9f 0x298443083ff09da 0x2134082854f0be6 0x1d7c326865d0ac2)) (q (w 0x1c6438e87d70ee6 0x293c27084d709ca 0x13c4433885310ba 0x147428d8b8b10ca) (w 0x189a276c0c10a32 0xf24250854f88ea 0x16a42ae8bd114fe 0x16f42d8886107fe))) (q (q (w 0x21a43d5885f10aa 0x7d42c745b18a3a 0x153a3a8c3cf0c6b 0x12409a454f8c7a) (w 0xcec3eb84eb0356 0xe5c1938851161e 0x183414382bd10a2 0x21423afc5e90b3a)) (q (w 0x18f423a81af14ba 0x1d7c53f83c9045a 0x112422a85510f66 0x147c3fc885f10aa) (w 0xffc28e88690f56 0x19344268a6110c2 0x1dc438885bd09e2 0x30427689890b62))))) (q (q (q (q (w 0x1d7e4338b8b10ca 0x156a3b0c1050999 0x1dbc4dc875f1362 0x21a427685d70b62) (w 0x219c4c480c10a3a 0x1d422d8cb8b10ca 0x18f44b083c90b3e 0x16c45b183850706)) (q (w 0x217c42a87ab0bd2 0x1474434851f0ff2 0x13b45c588650182 0x219c326884d1312) (w 0x1d4631f86288b63 0x28745e4475f85a6 0x21840ce83ff0ab6 0x21444b085a10e42))) (q (q (w 0xf5c1c283810706 0xf5c3678723079e 0x218c229885310ba 0xcec0d587d68b43) (w 0x1c441ca83931272 0xe042ad88510eb2 0x13c4433822d0312 0x147c3fc851d10d2)) (q (w 0x1dce0fa8322845b 0x218c22985a10459 0x13b44c4864b0b62 0x146428f88690ff2) (w 0x2194060851b0a3a 0x14ba060c8671716 0x16d2116c7190e92 0x3a276c5cd080e)))) (q (q (q (w 0xaf41cf452f86f2 0x26a22d8c1af0b43 0x4245c147198bce 0x4a409580ac8e93) (w 0x2b9c2778321085a 0xf942c287b312d6 0x133c3bc84a10ac6 0x41c04c862b0c5a)) (q (w 0x2e843a48a3b01a6 0x142c287813900d6 0x1924426886508f6 0x219c42f88550c9a) (w 0x21644c485490a2e 0x11ec5d141298182 0x4a42688ab90a92 0x216443385171312))) (q (q (w 0xf3c26341298182 0x19bc4d985568257 0x1eae2a488388f07 0x20623d9c9bb0aad) (w 0x205e42f8b31077e 0x21842df8b430bed 0x1d3c52689f1102e 0x218c22985550ea6)) (q (w 0x11ec09486690f56 0x2624433864910ca 0x131a40bc0c110b2 0x20641e7872107e2) (w 0xfe45c48b4e9033 0x2b9c28583bd0786 0x1b455a485d8a92 0x2bfc5698139109e))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c51d81970302 0x133c4aa80e7020e 0x14e41e787f9098e 0x206442e89ef0a6a) (w 0x1d643a686c91436 0x1eac43184530aaa 0x11ec3a4881710d2 0x1934324884d10ca)) (q (w 0x217c42a89890a92 0x4a4060885910ce 0x21940828ac48253 0x1f5c3268649109a) (w 0x134452784e50a92 0x219c06088590252 0x4a602382208183 0x1eae0b1840d0a25))) (q (q (w 0x110a3ebca3d0265 0x18bc31447f987f2 0x16441f3858a902f 0x39c36481809033) (w 0x21561808646909f 0x179c2e5897712d9 0xecc2148b6090b3 0xf4c26643b38ac6)) (q (w 0x217e4db818090bb 0x1e8a35bc5230d6d 0x8e42f247a381ae 0x20f2430c5bb0b6a) (w 0x218e1de85e90b3a 0x1442060c0c110b5 0x121400680d50826 0xb6c18e448595ce)))) (q (q (q (w 0x205e2ae881690b7 0x4d409b80c701c9 0x21a65128442818f 0xf224a9c3270725) (w 0x19c24bbc5370a66 0x14b42ac89899366 0x26c615e860a9353 0x19e251dc03b0401)) (q (w 0x28ec2c44a4f8baa 0xbc41714a3b8b16 0x217252ec3250646 0x10bc49f4a618212) (w 0x45c0c2493f893e 0x56428741178142 0x2ae62c9858894ff 0x2b1e08382d90649))) (q (q (w 0x2e1a569c0470269 0x272c27e446b88d6 0x2c3e224860a95fb 0x18b2531ca630cdd) (w 0xfc43904b198902 0x27245bf4b1b87ca 0x2cae3a68b299436 0x142a598c0ed0301)) (q (w 0x2bd25a1c4350856 0x26e43b74af58202 0x2d6e4dc855a9693 0x29e25b0c4531755) (w 0x120c3144a798892 0x97c12244838c4e 0x173c15a860a96c7 0x60c09e884496cb))))) (q (q (q (q (w 0x2e1e3aa85fc96ff 0x6125c4c9770a21 0x18c43374b8b81ce 0x2e861df8540972f) (w 0x2e8e14b82990d19 0x6f25dfc0f90309 0x1e2c31c4bc585ce 0x10a4558478b8e3a)) (q (w 0x2f36364894c9797 0x2f3e23f81070991 0x2f5624081610a29 0xb824a7c94f0eb1) (w 0x167c2614bdd85e6 0x2f8616f836497bf 0x16ba5f1c2d70c55 0xb1c3144be58446))) (q (q (w 0x17dc3aa855a97cf 0x2fae26b855a97d3 0x121a53fc48114fd 0xfc44b34bed892e) (w 0x17545db4bef8b12 0x1d542ff4bf18786 0x2fce22f85450eab 0xc725fac9cd06b9)) (q (w 0x3b456c4bf7858e 0x2fe6398876e95b3 0x15124c4c9890aad 0x156a5c3c45f170e) (w 0x51427d47558eaa 0x2ff62b1896697f7 0x2ffe01b80d10381 0x156a600c1fd0505)))) (q (q (q (w 0x1b52601c33b129e 0x82c12a841f0922 0x2c9a12ac17302e2 0x14b455f46d58a5a) (w 0x301e19d8882980b 0x1112604c7590ab1 0x14744de4c0b9436 0x303e2b185ba981b)) (q (w 0x13f2608c2ab0505 0x11542ac4c1387fe 0x305e3488aac982b 0x2c9a2ccc5990ccd) (w 0x1a2a333c4e50676 0xe4a60cc1470296 0xbb43374c1b866e 0xa2c3434c1d8726))) (q (q (w 0x26941ca46878512 0x5240a68688934b 0x15644e584f8983f 0x308628f8b2089f3) (w 0x28a2611c3350725 0xa2c0e74a2988c2 0xbcc1b24c258512 0x4c007881c984f)) (q (w 0x11543da4c2990f6 0x30b628f8b049857 0x2ae2614c0091851 0x125c3134ab98aba) (w 0x24414144978942 0x30c60a78778985f 0xa02619c2af08cd 0x2bf42aa4c35855e)))))) (q (q (q (q (q (w 0x158c24b4c37829e 0x30ee15182809873 0xa1261ec57b0c09 0xa0a3bec2830efa) (w 0x7c42c54c3f855e 0x310e1ff85ae9883 0x31162ab89cb09ed 0x16ec2db842b0821)) (q (w 0x287650e8442988f 0x21ec6144c498aae 0xadc1a5839e9853 0xdf41bc8c289897) (w 0x20744c98b18989b 0x198c3354c4f90e2 0x19ae0f8827e8cc7 0x31461b483671851))) (q (q (w 0x295a629c2610c15 0xd2c6144c55828a 0x5040c14c578692 0x295c3818aa898b3) (w 0x316e4f7850e8e07 0x133262ec1e504e1 0x16ba62fc4c717fe 0x8a44bc4a8d951a)) (q (w 0x109c2334979955a 0xf2424f850e98c3 0x984179838c98c7 0x319e06781c498cb) (w 0x18b431382f705c1 0x31ae23d862c98d3 0x11ec31382f70c59 0x31b4170862c98db)))) (q (q (q (w 0x2b546314c6f88f6 0xa6c60b839498c7 0x31c60fd8322982f 0x31ce0e181c10509) (w 0x80263ac25f0c0d 0x31de2c485910426 0x31da63cc1a70fc9 0x1bf41ac4c7b879e)) (q (w 0x16ec5b185b498fb 0x16b63b585ac96c7 0x1c0a63fc3cf0791 0xa4c3db4c818a5a) (w 0x1a1434e80709907 0x321e2f38b62990b 0x9ca644c2670bc9 0xd42c84c8b98fa))) (q (q (w 0xf3c6314c8d8066 0x318e50284cf0992 0xe52647c3cf0999 0x7945fb4c91851e) (w 0x1a54136835917ef 0x11e462d4c938dd2 0x16e447a4c5b8792 0x1a0c36c81ea992b)) (q (w 0x16dc21585ba992f 0x1edc22b8b6e8857 0x326e22b85fe9933 0x1f0a5f4c45317d1) (w 0x28742ad4c9d88ae 0x1ee264fc453143b 0x203a650c8a90336 0x155a651c899027e))))) (q (q (q (q (w 0x3b451b4ca58a5a 0x179c2e785b6994f 0x32ae22984429953 0x32b62158c890b6d) (w 0x32be3e582ab1165 0x245c00780090e49 0xa9414f80089963 0xa9414f87929967)) (q (w 0x32de12e824a996b 0x244104cb984fe 0xa0265dc895001e 0x1e042214cbd8be2) (w 0x70c0e0827e997f 0x33060f1800f0012 0xa0413f80631739 0x32ee0098cba973b))) (q (q (w 0x110a660c0131981 0x330e1ff8aad0e56 0x4c4124cc588ae 0x331e4568009001e) (w 0x33260fc81010649 0x332e314849b132d 0x178a666c5eb04fd 0x178e303860d0862)) (q (w 0xd32667c25d06c9 0x334610782f10626 0x1642669c81907a9 0x158c2c54cd58ac6) (w 0x854107827e99af 0x336e1e5859099b3 0x337628a8ad50825 0x337e14282350ef9)))) (q (q (q (w 0x8d4670c5d30b6d 0x83c13e4ce38bde 0x147c40a427d842a 0x114c2ad4ce58a3a) (w 0x33a61e1846699cf 0x33ae40984e50fa1 0x33b647d84e50fc9 0x33be448851f0ff9)) (q (w 0x181a678ca1b0885 0xffc2204cf38b96 0x33d61ff84428883 0x13dc1e58b8f0e85) (w 0x33de0fc8324971f 0x311a67cc4550ab5 0x17b42c74cfb8bde 0x201c29688fc99fb))) (q (q (w 0x19c5554cff99ca 0x4d4539812c9a03 0x33ee11f8cfa94e7 0x2dca4b9c5ef12e5) (w 0x33fc5284b738c5e 0x30066468c0094a3 0xa0a0f7c1ef185d 0x19ec67fc031006e)) (q (w 0x340e191831d18ce 0x1442682c2351951 0x34262068d0782ba 0x6e1f0801b007d) (w 0x9fa674c3bf19d1 0x342e33d825f04c6 0x343614180650495 0x85410781d719b2))))))) (q (q (q (q (q (q (w 0x3446024812e9a1f 0xfa689c7070729 0x156c22283e1003a 0x25b200ec4550142) (w 0x17a454f403f8602 0x25b62f4860a87c3 0x183254fc06b02c9 0x118c1e44d158bd2)) (q (w 0x8741f885a29a2f 0x7ac0e682ce9a33 0x2fc34486db0de2 0x9bc1ac835d0042) (w 0x1c1c4ab86fb04da 0xd720e6c2290722 0x255c37d826f00aa 0x8a41c881cd0e0e))) (q (q (w 0x73611485aa80ab 0x75c11a85a31475 0x152463145ab8bda 0x346e4e182708de3) (w 0x191a68ecccb063d 0x168a68fc6290936 0x135c48d43ed87da 0x136c3f34d219202)) (q (w 0x136448444db89ae 0x1f8a26dc4db0fe6 0xe7a691c8df09ca 0x349e1528d258686) (w 0xbdc31180d705c5 0x136c69188ea9a53 0x348e1ff892489b7 0x28ca501ca031369)))) (q (q (q (w 0x19413f4a338be2 0xc7406782e29a57 0x17bc33e4d2d8646 0x34c612e89d89a5f) (w 0x34ce02281030269 0x29da695cd2b0505 0x84c1414a778352 0x62c5984d358432)) (q (w 0x15c40f88cc09663 0x34e62f8867c9a6f 0x1b5c367800103d5 0x8242cd87630eca) (w 0xfa402540018ad6 0xee26681350076 0x82615c82b31851 0x30a21f4c45310fd))) (q (q (w 0x4da36bc2b1056e 0x2340c2476381be 0x34f604681829a77 0x34fe046845315f5) (w 0x2ffa2b2c3b10ac9 0x15244994bff875e 0x13b62f384ec9267 0x328262bc34518ad)) (q (w 0xeb45e549919322 0x6e103801a9797 0x2d7a103c5e917bd 0x17a45154b5f8c7a) (w 0x1e4e00987929457 0x33ca335c5f10cd5 0x42467b4bdf8bce 0x251e27489469943))))) (q (q (q (q (w 0x2cba573c9df15cd 0xe9c39a4b2f9482 0x1e2e2b7878a8e6b 0x1212602c1a31809) (w 0x1404b448593be 0x1b42084095812a 0x1e4a04bc5b50b6e 0x14ec4a3479383c6)) (q (w 0xece2f683b2928f 0x2ff2333c1a70ccd 0x64440a4bfd8bda 0x225465d4cf39216) (w 0x2eee0188bba9977 0x155a67bc1f914b9 0x350e2968d419372 0x1eba6a2c4550f9d))) (q (q (w 0x97c1254d4788aa 0x20926a4c27f1a56 0x10426a5c011002a 0xbcc18f4411884e) (w 0x353e2ba80969a9b 0x354e2b88d51878a 0x201446f89a911d9 0xd0c19f89609aab)) (q (w 0x15cc2ba860692c3 0x35662f58d309aaf 0x74a6adc0310645 0xb4c16e8cc70466) (w 0x78c0e04d4b9a96 0x2ef26afc00f1abb 0x1a45ce4bbd88a6 0x162c40c85a29ac3)))) (q (q (q (w 0x16d403682449ac7 0x96c1224d658b6e 0x359e509855300da 0x34b26b4c5830c51) (w 0x7ec18e4d6b841a 0x17926b7c2d31adb 0x31ca6b8c5b70856 0x32cc0078c738026)) (q (w 0x32ce14f82a503c6 0x2400780130ead 0x16426bac91b1ae7 0x3340b34cd399a6) (w 0x21a61ff88689aef 0x330203ec43900f9 0xc7a6bcc36906ce 0xb6c6654d7b820a))) (q (q (w 0x1db63b685ae9afb 0x216a6bfc3ff19e1 0x152433e4d8183ea 0xaac0498cb29b07) (w 0x3c00981c69b0b 0x1e4a6c3c5710012 0x4c0e04d8985a2 0x204c29188fa9b17)) (q (w 0xeb41dc88608a47 0x11ec31343b98762 0x363623d8b2490c3 0x14426c7c0eb0d15) (w 0x1af40b84d9182be 0x2aa43b48aac9b27 0x30d62f58c348ed3 0x36561b283731b11)))))) (q (q (q (q (q (w 0xb6c42d8037063d 0x28141f28ab09b2f 0x163a558c4c9099e 0x339a6ccc5f107a6) (w 0xcc6ad4d9b9372 0xd940318a909ab7 0x367e1308d2a9b3b 0xc7a6d0c2191ac5)) (q (w 0x7d46c44da3820e 0x2ab26d2c31f0646 0x7d46694da78ef6 0x13ec5b9866e9b53) (w 0x155c4d98b9696e7 0x73e31b81ce9367 0x36ae17c8cd91b0d 0x2aaa6d6c731088d))) (q (q (w 0xe426d7c06900da 0x4c3ea4db193ba 0x1fac00487eb001e 0x36ce25a81848fd7) (w 0x1d6a6dac67b1801 0x243c009800f0012 0xd1c0f683229b6f 0x4c00481c29b73)) (q (w 0x36f66c38d1e9b77 0x17542334dbf8686 0x31226e0c6070c1a 0x6ca624c08707fe) (w 0x201a6e1c3230202 0x60c4c28dc5827e 0x8a42d6898e9b8f 0x16a43b582708b5b)))) (q (q (q (w 0x8a409f880c8ed7 0x1b044e7835906b6 0x8a454b4dc99b8e 0x1edc28f8c48952f) (w 0x225c3fe8891111e 0x372e1ff88ee9893 0x30a26e2c14f1b89 0x17a451d4dcd8ca2)) (q (w 0x37462f38a869b9f 0x20826e9cd571981 0x147c4184dd59a56 0x4c004874b106a) (w 0x2441a4dd7801e 0x1eb26ecc00f0026 0x220a0cfc1a1033e 0x37764968ddb8ca2))) (q (q (w 0x3774324864d1101 0x377e32487f09bbb 0x241c6f0c6491211 0x379632488fa9bc7) (w 0x21f26f3c1410ff9 0x65c3e14de999ea 0x25fc4c24deb8326 0x3c00b4ded84de)) (q (w 0x37664808dd89bdf 0x32c26f8c649120d 0x270c2214df38026 0x192444e49c384de) (w 0x37de6a086e69beb 0x204c6fcc6491021 0x68422a8c489bf7 0x162a0d0c7fd0f6e))))) (q (q (q (q (w 0x11ec6314c498bd2 0xfc44994c638a92 0xfac49943e787ce 0x15ec4994dfd87c6) (w 0xf9c1e48bcb0fee 0x143c56a8aa11556 0x25726ffc47b0a92 0x380e5848e01811a)) (q (w 0x3382702c08d088d 0x88c13642398472 0x381e130827e99c3 0xe4a704c2910729) (w 0x1792705c32d032a 0x40c0e144398872 0x23452145e581fe 0xa3c0418a369c1b))) (q (q (w 0x18e4379878c9c1f 0x12a167c2e9059e 0x22c2052c3ef014a 0xb02174caa71272) (w 0x341704639842a 0x2b410b82c08de7 0xeec597478d8162 0x18aa49cc3b1075e)) (q (w 0x7745594aa785b6 0x38465fa84fc9567 0x2c2685c1fb1a15 0x300a134c26904c6) (w 0x1f8c46f88eb09b6 0x384e292871c9807 0x2aa270ac33b0bc1 0xa9c41645518aa2)))) (q (q (q (w 0x114c5564e178542 0x1494176878a9c33 0x14a4292871e85db 0x123e247878a9c37) (w 0x16ea5f3c62f17cd 0x138458a4e1d881a 0x384e2948e12962b 0x3682564cac90791)) (q (w 0x2d1a6d0c9ab03f6 0x7aa70fc58907c6 0x86136826f0042 0x116c2fb83df0ab5) (w 0x1c345268e1884db 0x116e129893687bf 0x17de2c58d351ac5 0x1c72331c6630aa9))) (q (q (w 0x8f46ce493789ba 0xf7e1ef83949b3b 0x2562710c8190791 0x88c1af4e2389a2) (w 0x1dd422d80209c4b 0x108438f871d0dba 0x15642cb859509ba 0x26e42ff85fd0ab6)) (q (w 0x86386870f149a 0x23ac324856311d1 0x16562408a8888b7 0x26e42ff865d0ab5) (w 0x1b76386870f149a 0xf52210c4210b8d 0x171e40c8591191a 0xf323bac51d0ab1)))))))) (q (q (q (q (q (q (q (w 0x1a32393c68b0e4e 0x14b440249999332 0x389e1b58aa91513 0x3502714c6590cdd) (w 0x19bc53187a70cc2 0x19b458a8b9e8f4f 0x1c2438789f11372 0x196c32c8b269a83)) (q (w 0x52c33f465b8f4e 0x171636585c48f4f 0xe52593c13f1009 0x20b2538c67114e2) (w 0x237a715c2a90546 0xa1c1404e2d833a 0x28845b94e2f8446 0xdf44164b7393e2))) (q (q (w 0x38ce04082829c63 0x19aa71ac5eb0cf9 0xde47184e379a1a 0xd744e881869c63) (w 0x38ee07a867e9c73 0x2dc00f83dd0e29 0x19bc20f8051092a 0x60c0c085570ab2)) (q (w 0x26e43cf817302e2 0x1c0437d86bb0d8e 0x7e09f852d06b6 0x12560a7851d10bd) (w 0x183235dc59f17bd 0x29d271ec3f507de 0xbfc098812d005a 0x1d045774a7585f2)))) (q (q (q (w 0x2da2720cb691c7f 0xa6c1ca87071282 0x39164a081829c87 0xd6a723c51f17f5) (w 0x2aec3ac4e49827e 0x27364e68b4c9577 0x2dea725c0671369 0x2f7c6874e4d87f2)) (q (w 0x182a727c21d0bd6 0x1b245b44b119622 0x20b2728c5590eb2 0xffc54b4e5386fe) (w 0x395e23080969cab 0x182c52584350791 0xc2618481849497 0x205e0e688170cd9))) (q (q (w 0x1e9a72cc1af0f7d 0x3c471d4147828e 0xc3c37282728f4f 0x38e61ae8e390dfe) (w 0x89c0f481e70595 0x147433741e7844a 0xb2e2ea83c883d3 0xf8271dc37b1ca5)) (q (w 0xb82729c5e915be 0x179c3054e5b81ae 0x18f471045e78b96 0x292a710c5ed0ac6) (w 0x20c6d84a4b893e 0x15942c64e5d851e 0x25fc1374e5f99fa 0x14740a78b729cc3))))) (q (q (q (q (w 0xa1c11189a49cc7 0x646da8a33028e 0x20ac45c8cd3191a 0x17c44c681fb111a) (w 0x6140458c189b6b 0x392c2894e658302 0x306451980190a2e 0x269c1ad82230272)) (q (w 0xc9416382dd0c4a 0x27e46da8e6501ce 0x237469c8b151c36 0x7ec28e85290a4a) (w 0x250437d89b90cb6 0x6741c987070e1e 0x237c41588e11172 0x664c688eb111a))) (q (q (w 0x9cc22382290809 0x30643948025004e 0x61470d89f90296 0x14940468b150306) (w 0x26e432d851d0a52 0x1c3c4a089571436 0x22e40ce83930e0e 0x223446f882b11c2)) (q (w 0x23b400c885711d6 0x10161ff8e108033 0x64394c64911d1 0x158c669401991d6) (w 0x1b40338a329b6b 0x334c0ae86250a26 0x31c46b6810118ce 0x14b446e880503f6)))) (q (q (q (w 0x19ec32d85170a3a 0x1f8c19388bb1a72 0x6744c688eb0676 0x384c6124e4b91be) (w 0x1d341ca8b151ccb 0x173c5094e678e0e 0x8a414888e511ce 0xd64138882d0446)) (q (w 0xb1c16981e503ea 0x614073831f0646 0x399c4a089570df6 0x392c42b865b011a) (w 0x20ac47088b9033a 0xc9c44688ed11be 0x26344758019066e 0x23a432488ea8033))) (q (q (w 0x23ac00c87289c97 0x53c4f08e628033 0x1c1c38486fb13c3 0x39ae1ff8b4c9cd3) (w 0x16e2736c3b50da1 0xf7a737c25b04c6 0x118468b43df8522 0x6144c082729a2f)) (q (w 0x1c1c163894112ae 0x26060ce8393134e 0x39c4ab8c5d0645 0x31761ca89ad0e0e) (w 0xd62588c5bd1621 0x2c443384e718452 0x1c2438789f11372 0xd6405f8bc49623)))))) (q (q (q (q (q (w 0x112c24740bf86ba 0x155c60e866f089e 0x39c4a6448f8ab2 0x34ac67f8c66978b) (w 0x39ce0fd8c71063a 0x2c2200cc0191149 0xaa47274e758a3a 0x8d40fd8ccc9c9f)) (q (w 0x34ac6814e778546 0x35bc7158e729a07 0x9c0a34e799176 0x1ca20a3c1850306) (w 0x11546014e799cf2 0xabc71587bf0682 0x300e4c688df050e 0x393c17c8d591059))) (q (q (w 0x2632601cc03131a 0x229460188eb1cf2 0x1b72601c8e70032 0x3566143839708a6) (w 0x20b2715c8df064e 0x26aa727c341068e 0xbe4416821d08b6 0x38ac0fd827f046a)) (q (w 0x237a715c98d11d6 0x356619388eb1ab2 0x7ec65ccd2b1971 0x22947158d59131a) (w 0x36826acc8571806 0x215c45d8e7308b6 0x2fca715c5f3131a 0x1b741cb865f0cc2)))) (q (q (q (w 0x35bc70b87bf08be 0x39cc1438da10aca 0x263447585f31176 0x237c4528d591c56) (w 0x20b236ec8571806 0xbe410a8bf384c2 0x97422d8a869807 0xbe460186bb105a)) (q (w 0x2d0610e8b4088b7 0x174c0f28ce11425 0x158c5a0882d1ac6 0x255c17c8729131a) (w 0x239c148897b0e0e 0x116e475832708b6 0x1ca4601c5630ebd 0x20b2670c019131a))) (q (q (w 0x359c50986bb04ba 0x116c6b54d598b96 0x2fcc1358d59131a 0x2a1c2be8d2c97e7) (w 0x2f7c35d882d04ba 0x26346708d5917e6 0x1b7422d88eb04d6 0x8222dc8a50032)) (q (w 0x22e4383895708a6 0x16944c6830511c2 0x2a1e2e88e208043 0xa4433480210729) (w 0x237c22d88e711d6 0x8636e8019114a 0x26e42ad843d0b5d 0x1c1c387866114aa))))) (q (q (q (q (w 0x22e41ca86e100aa 0x8a44c683051056 0x19842ab443d911a 0x1d7c2ae843c88b7) (w 0x73221ec60f131a 0x29544dc855b14f2 0x154383870f0cc2 0x10742e44a79872a)) (q (w 0x29e220ec1cd0b5e 0x167c0fa858b0aba 0x20ac45c843d105a 0x223447588df060a) (w 0x2fa21ec60f131a 0x15438383390df6 0x93c05fc229072a 0x238445c860f087a))) (q (q (w 0x23ac4c683051056 0xce64758729111a 0xd641ae81430379 0x1bfc545841c8287) (w 0x157440287770286 0xb943af83830d1a 0x2634182882b11c2 0x183c44682290cd2)) (q (w 0x88438889528287 0x15740e680430ee2 0x163c2de8adf07aa 0x7d4303860d0b16) (w 0x118c30640438b3e 0x50c41641bd8b3a 0x17cc4c6888d0086 0x2af428b84048087)))) (q (q (q (w 0x18f45af867911ba 0x182c23083850792 0x22ec47180430bae 0x1ca40de888d0452) (w 0xa3c14582890f7e 0x23944758339050e 0x170432f85f88087 0x192452680bf00aa)) (q (w 0x239c14883950e1a 0x22344c6830511d6 0x10c45c88e11056 0x64452802111ca) (w 0x229446f819d0dba 0x10e2f888568043 0x255c446808d131d 0x239c14884530cca))) (q (q (w 0x239447580430bd2 0x8445288df0bda 0x8645288df033a 0x10e17982f90639) (w 0x2a5202ac08d1309 0x7b469640bf87fe 0x79407383228287 0x9cc1eac1850673)) (q (w 0x1bfc38086e50d8e 0x263c37e835c883b 0x29d418d443d8452 0x321218dc2f303b2) (w 0x3ac212805304b2 0x5cc1ae867101d2 0x1af434a89f115fe 0x4fc3ac874f0d92))))))) (q (q (q (q (q (q (w 0x841a18e3080a7 0xadc7184259931a 0x9660108259073e 0x109640886311029) (w 0x22dc442832f0725 0x192c327892c8b83 0x23ea318c2db0b93 0x25c236ec9310a3a)) (q (w 0x12ac2a5477788aa 0x1dde4a0877690af 0x36224b8c95d0ab5 0x7e42b48d950462) (w 0x39c18f83231b72 0x29240c181850272 0x29d638883948ad3 0x1acc41b88c50d09))) (q (q (w 0x8f46dc81551b2a 0x39c07b80f3009e 0xd540c181850ad2 0x1ddc0af84f102de) (w 0x1dde1478a748ad3 0x156c2b487590182 0x22d42a58455010a 0x340a2b4c4ab0c96)) (q (w 0x26b253cc00b03f2 0x36e414280e70102 0x8f40ad8d95041a 0x2af632588fa952b) (w 0x96c6ca4adf8a3a 0x192c45a42bf857e 0x8f40ad8d9497e7 0x29e4681875703da)))) (q (q (q (w 0x12bc2224a7991ae 0x29d43998455190b 0x29e4060828f0106 0x1d5a53cc4d71a42) (w 0xa1c5248975152a 0xafc2368b66952b 0x2d9e6cb81f3125a 0x1c1c1cb8c1d0679)) (q (w 0x211415f89410406 0x2d9c3ab804f02b6 0x1164367871f0df2 0x44447d8adf0ab2) (w 0x246446a8a49060a 0x1ea43ac8747108e 0x304041828714ea 0x163a22cc8b5152a))) (q (q (w 0x115456fc4450796 0x57c15f8219041a 0x20c53a873308b2 0x29e41438a950182) (w 0x134c69088b51262 0x29242b484d709aa 0xafe0c481b71316 0xafc22cc64b0f99)) (q (w 0x3c0e08324857f 0x36240f180130012 0x192c1b98d748ad3 0xd041a381b714f3) (w 0xe3215fc2bf1316 0x24a21c6c36504ba 0x1acc0aa4a959612 0x39c5d646858d0a))))) (q (q (q (q (w 0x1c1c18f83651282 0xa1c15083951b12 0x23c142828103da 0x192c48d8757047a) (w 0x9ca359ca4912ea 0x88c4bac18512fe 0xc7c1b281e501ce 0x2eb60468b67863a)) (q (w 0x34862e48ce185b6 0x1ace0c486b30182 0x60447d8b730d81 0xc7c0e080e702c6) (w 0x235c16d885b1b2e 0x14b435985c90272 0x62432589311026 0x262c5f98a490356))) (q (q (w 0x14438a46b3857e 0x5cc07b80f3083e 0xe3409c81810306 0x262c1a085c905b6) (w 0x250435c89b90ab2 0x1c2438784d509a6 0xe4c29686d50e0e 0x211c45a89311026)) (q (w 0xc9c32588d51232 0x62415f81ab0d66 0xa3c0418a4280a3 0xc7450080e703ca) (w 0xd1c0f98a49063e 0xd941b783731bb2 0x2e5c5b9890681e7 0x58c4f88a5111de)))) (q (q (q (w 0x4040c088350d82 0x4e4485831f01ce 0x1444fa42bf9492 0x117470d40518956) (w 0x111220fc5570ab6 0x1d343648a1b1b66 0x12bc517445d8eb2 0x117622e855b0966)) (q (w 0x194c3da8c2b010a 0x193c57a8724895f 0x26b2269c1c715ae 0x158c21544d58106) (w 0x105e20b83c88d67 0x9ca517c64f1021 0x1352615c1e500ae 0x193c48344d5851e))) (q (q (w 0x6242574d5985b6 0x11b449644af8362 0x155c26b87cc88db 0x351c5f54c15982a) (w 0x35145f54d6b9026 0x30546b5852d1262 0x115422987c8982b 0x365e1fc8c0e9ad7)) (q (w 0xc8a6d0c2130b21 0x32cc6604e178426 0x20c0608369148e 0x8f46ae4e218102) (w 0x3041b28a4706ce 0x604040808d0272 0x30543ac86c9030a 0xc7c0738369063a)))))) (q (q (q (q (q (w 0x2b3e0a08ace948f 0x18c418f8101148d 0x29240d881ad0312 0x12be02884af068a) (w 0x2d9c5004a119422 0x240415f8e2106ca 0x292418f810106ce 0x28446ac8909068a)) (q (w 0x6b40d884af0f86 0x21da028c18900a2 0xa0215fc6531ab2 0x280611884af8542) (w 0x2846372808d04e5 0x291e53d8c070fb1 0xcce53d83330fb9 0x3092603c82f0d09))) (q (q (w 0xc9c2e14d59866a 0x35760778d3a8b87 0x388615381ed0505 0x246a715cddf0fe5) (w 0x3c6dd4e798c92 0x3c0b34dbb83c6 0x175c3054e7b8026 0x39fe1ba800e9cfb)) (q (w 0x3a061ba83711bb1 0x3a0e1a8830b04e1 0x3a1607d86830d59 0x3a1e15a82bb0f25) (w 0x3a2649485cb1245 0x3a2e3e485cb0f8d 0xc7c1a383410ad1 0x2b3e28f8ace9d1b)))) (q (q (q (w 0x37ca747ca41122d 0x21c3704e91922e 0x145c3d94e93851e 0xa4458347b38726) (w 0x19ec20685b8960f 0x3a5e0e0831c9d2b 0x22c274cc009001e 0x15044f14e9b88a6)) (q (w 0x1d5a74ec3c5078e 0x58c1b18b6d0c96 0x17240c48ce086c7 0x215c52480c106c6) (w 0x135c3d943639316 0x15a46ba8cc713c6 0xd1c1a083751d02 0x262c1b183270242))) (q (q (w 0xd8e33d80510312 0x1ece3e7851d0f81 0x9c242bc4a71479 0x3a063838957061e) (w 0x3a7e407814111ed 0x3a8658489bb12f5 0x3a8e3c98dbb06c9 0x1b241a8830904e1)) (q (w 0xc2614787110dd2 0x1154752c64d0f99 0x1d641848ea49d4f 0x365a753cea70ab2) (w 0x9bc2218de90446 0x1d3444086e91436 0xa3c2ac86490eb2 0x1ed443a888308aa))))) (q (q (q (q (w 0x21d26cbc08d1d4e 0x3aa647d8ea78c9a 0x19344424eab8a3a 0x3aae7558ead9262) (w 0x283433d8a091b2e 0x15244c64d978312 0x1c526cbcd971d5f 0x4ec09e80f50896)) (q (w 0x26e40c181850ab2 0x1c3c26e84e11282 0x14b436a813b8e0e 0x27ac402808d0726) (w 0x229443988ed11d6 0x4f645c88e11056 0xcbc36a813b0725 0x23c441788bd100e))) (q (q (w 0x1d34247413b91f6 0x1b044a089f10e0e 0x23544098c590ca2 0x23409d864d011a) (w 0x4ec32d88828277 0x250438385c08277 0x24c447e881518b2 0x2944504808d0276)) (q (w 0x283409dc13d0a92 0xd8c0c48d970356 0xc24604413d8182 0x23c411645c188aa) (w 0x1c561bb81b6845b 0x147c71f4873827a 0x23dc48f808d0306 0x31624f5c80f1d3e)))) (q (q (q (w 0x38fe28f8d979c7e 0x3ac643f8651124d 0x3ace6dd8e7b06c9 0x14ae29585270e3d) (w 0x325275ac64d1025 0xfe427a85bd0b4e 0x60c6558b071612 0x250450d8a4d1372)) (q (w 0x1c1c386870f0446 0x19ec14883950dc2 0xcbc5c945a7811a 0x21fc74f89290306) (w 0x275e22589d6992b 0xbac2488289089e 0xe4c1ca85590aae 0x1ae4383874d02e2))) (q (q (w 0x316410186c11282 0x23ec6ba851f0282 0x235448c88471026 0xa244eb4e9f811a) (w 0x15642ab82eb0922 0x5c41c98395162a 0x250435c87070e9a 0x31640a082030d82)) (q (w 0x21d43fd8c290a3e 0x193443c881b10de 0xdc4504808d1d3e 0xbae060854906ea) (w 0x21cc0d5898d141a 0x156209ec189027a 0x1a8c00e44918a2e 0xe54416870d0406)))))))))) (q (q (q (w 0x386c34d836f06e6 0x1ccc3ac8b150ab2 0x22e40c481110eee 0x21c46f845511c2) (w 0x1efc45281b7051e 0x7438a88ec803b 0x761b180c111d6 0x23ac476852d0cb5)) (q (w 0x1c3616d87288d37 0x29244da816316ce 0xdc4416834703e6 0x304046818906ea) (w 0x6ac402854b0d36 0x237c45288eb003a 0x761b1813d0312 0xb6c1b1c5631a39))) (q (q (w 0x1ddc28e8c088e2b 0x24c43e688fb08aa 0x29d43ac845a8e53 0x156432d8d4488b7) (w 0x116c1cb870f1372 0x21ce32487ca88b7 0x116c147865b0f9d 0x13d4603445b8182)) (q (w 0x250402d81830172 0x28dc38380270dc2 0x156c1d18661072e 0x1ccc3ac84450886) (w 0x1ecc22a828f0eee 0x2342a4835508b6 0x3042a487290182 0xb7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,1135024766727962710),(13,1188999232510689289),(14,67405510514773068648554649),(15,2535548817783202240660741470552093),(16,117660630597718),(29,36890458415875637913166207553096564880),(31,1139543212648267957),(33,12282405030),(40,76171108290306255799656535),(41,58654720843010786032086032583292559376),(42,1288079525166833696),(45,41875205376937204913870474084350165020),(62,1067447680156934282),(74,11678122127),(75,8781713157805590659276),(82,941344690694856838),(95,13355929156955450859567),(96,1425454),(98,127242468005662085500534803),(99,534854176828936409132123234440),(121,31074416523183986791115602666683891729),(139,5801442612927300169786127634538510),(148,70124486732194071539032209),(149,999917878962176201),(157,5111719399412896885397216951656480),(158,67404698835513078512361625),(161,73146875104243433854066857),(163,963203791379863228337547902990),(180,119859250954395),(181,107214867234971),(207,684626314707345437),(208,4746623645332425949806445384384559),(222,1085498365570318481),(223,23757406307),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(230,13355929156955920621615),(231,1000293335139089261252850286626),(232,873791246241448070),(233,873793445264703622),(234,873797843311214726),(241,107214464712872),(243,2028404386284037923464322595741730),(244,1711436585662947419),(245,1324087979945549830),(247,8781442908838773792903),(249,100616656593031),(256,819750800968704134),(259,132506990420137),(260,8892199938323725557814),(278,4421872330836653025046226767724572),(279,10994736881380184383498),(284,9335124487216131694765),(290,837765199746654346),(291,1053944579064430763),(292,1053937981860438159),(293,1053944578930204810),(294,1053944579064422538),(298,25942769225122153660684405521057138665577108447258),(300,7896044221049846505558),(308,8744693534779314937998),(310,111234162421339913628229664),(318,833262149740863630),(351,102816350470231),(357,76473450488747293545136322),(358,1414193508872806426),(359,36272091640008663909163026),(368,837769598330101906),(369,1089973376486105234),(372,8855301942176215605295),(373,42041358876411831035044493292947120160),(374,20771621613004175872298087096181604409),(375,15643361422852357505044),(388,130868618297737010579906574),(397,55617340025843423485542544),(409,105563317280823),(412,101167350997015),(423,105565532897432),(424,11806208971939372072977),(433,9298253517063963689110),(454,76169411027718040785748122),(473,8966180598542350631106),(474,14794739153262386675778),(476,9298240007917838819515),(486,1468220762355195910),(490,10552366373101231144974),(495,37783101309056310873284640),(496,132506990543049),(499,1094502817254269129),(500,1080963972637270070),(502,131957033410728),(505,1103501219409182857),(514,3948017612971300962330),(519,128657491853515),(520,119860794843274),(521,128656552321162),(522,128657491845258),(523,1026937276696379469),(526,95209697520655745773993998),(527,8276094665860160089353457924046865),(528,2515288693821595332952751874785324),(530,9298248970029465772060),(533,1071985919098724522),(540,1135039063398908045),(542,3947868970543292301326),(544,1504261105521393734),(556,9664389136),(558,436896997979717646),(565,284756435538809090376894529542),(566,1089937086628946003),(568,12470512451469814947858),(571,999917329071677587),(577,9003105606939157643476),(578,599233709365916789913845137612),(579,1089990970819895442),(583,517287690242321595213073934526212047642656),(584,1585388571379499040),(586,37782510941179011878092822),(587,133605831155925),(589,133605831123122),(599,8781438404139701903502),(606,73752592532275843088703636),(609,8892402629997260972201),(617,4259769061958883420986671373533271),(618,292759816449998865),(621,14362542169),(630,1085496717980950733),(636,240188176272891670371462545434),(657,981870489063325789),(661,123314123386407213708361757),(663,8412584586908913606795),(673,138553297944732),(674,12987016787981636993041),(679,1139544311555875029),(680,114852565058373787260166177),(681,133606502392010),(687,1026926830194925743),(688,23757471843),(690,16242262243),(692,68915671624575129729958038),(700,15638225118),(714,8966117539901095764115),(716,7627077364375599745621268613234728),(717,1621361843598065704),(720,1085473625417711761),(721,131957033337000),(723,67405657732891802423648288),(725,72544220164515873135370411),(726,32644945066125572801159182),(728,1085473625417687185),(736,240188175313539363203866304526),(737,1441253597462929440),(738,2271899778577775211286597128749090),(739,1071980970490773647),(740,1982551),(750,1135039063399416012),(751,1135039063399415980),(752,1441205211435040793),(753,76171219038350535755694252),(754,7932973744041330139274),(755,1139543212648169648),(763,8855509136348458303630),(792,102816619585623),(794,1071984267952054441),(796,8855301948225745174700),(797,13724936103172250435636),(801,138554908754100),(802,134706416484532),(803,138554908508340),(810,1751966233395904566),(813,4612231007314788229152),(817,7708187196958688130282974519984208),(818,1020099166546597742856454406176),(819,544988887400325145),(821,96768768688297),(831,14351864145614343323654),(832,1860046026913366058),(833,14499438098204019736582),(834,1825580289944514897476308764278790),(835,117269494144196338226946082),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,3023169),(841,1932144301874741280),(842,3547451),(843,4612194984015327617106),(844,3252489),(845,76170222279081632911851549),(847,3318029),(848,3350797),(849,3481873),(850,3514641),(851,3547409),(852,14499591230488700059682),(853,3186967),(856,3449113),(857,1094505567106998442),(859,68457777383735339923533166142359355421),(860,3416349),(861,1139543212647907497),(862,3547421),(863,3023135),(867,3514655),(868,3547423),(869,14647165183078376472610),(870,14794739135668052885538),(871,14499591248083033849922),(872,1801505829296980022),(873,1819520227806462006),(874,37782510927659966457446429),(875,7121262966551994310710),(878,1135026960918650973),(879,3186987),(880,2398292928205697581070),(882,3481903),(884,3547439),(887,36269877760486248263516184),(888,8412701704141543784598),(889,837769598330101899),(890,3187043),(891,3121439),(893,3383611),(894,2580783),(897,37783101309053561691562010),(898,80273610948675),(902,7896048737295333793878),(904,3547457),(905,3187015),(906,9298253517064232165526),(907,3219811),(908,1139543212648366288),(909,3318087),(910,14942313105852063088706),(911,15052993570294320398402),(912,133606435258566),(914,1089951383434608754),(915,212947450041573385342862573574),(917,3023183),(919,233651590184974),(920,3514703),(922,282280555275775397087943393298),(924,1080944184179867760),(927,2842945),(928,2842911),(930,3514715),(932,999917328870596743),(933,702641815480746012),(936,1139544311555596466),(938,34155991763778153507848224),(939,80273610948728),(941,1053922586415644778),(942,2007261),(943,1139544311555612853),(944,8191327264457341984921),(945,65288783476248604570755208),(948,4612194984015327526960),(949,267427390867211961919565250574),(950,1562807901146923050),(953,101167352062102),(954,12987070831177367158816),(955,1950094375933706257),(956,53332219740177),(958,71939720181062681064751242),(959,98832748210268439733944326),(960,2842959),(961,4612208489316651565088),(963,3416435),(965,297140974714950986839901093940),(966,4868293345967603203088656224075916),(967,229252134223898),(968,4612203982417885093917),(969,1026919683100868776),(970,1558304301049856026),(971,3449209),(972,8892402621749313249456),(973,3948017612971300880406),(974,8633918497494601515146),(976,1715933586945441880),(977,1053958323832209555),(979,14351864157160289263626),(981,8670960626972128403595),(984,190767415115790),(985,9298140877039728304144),(990,3948017612969488891921),(1002,684627416971264024),(1003,534854176828931903333271257224),(1008,106115020226720),(1013,810742502202212376),(1019,133605831188693),(1020,183632065593358),(1035,7708211991424888521907279648743471),(1036,130857051955366),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1043,360328654267564046),(1044,333304857480085518),(1046,963869287847886934),(1048,981864992377716826),(1050,80273610948704),(1052,1974494),(1054,76171219038350535755956428),(1056,1292583126337929242),(1058,1012721393541574235948188811274),(1060,8855509137451392761927),(1061,1135006073687965820),(1063,238054401114138),(1066,16913440980),(1067,134702188167317),(1068,76473524293741835720483018),(1069,1094477526137757862),(1070,999917878961684615),(1071,3579082725447983906838),(1072,1099011914909573335),(1073,1135039612953690313),(1076,1292591923034980366),(1081,133050571628560),(1123,1441218405574377497),(1125,1558314197728321565),(1177,1094495120471548102),(1178,783705507583754289),(1179,1002768005516987078039959044162),(1180,16913424579),(1181,1504264404458881094),(1182,8892402627796627103889),(1183,1026942225639678146),(1184,3383583),(1185,2629919),(1186,176473763954710),(1187,9335146994218279608473),(1188,157784281055264),(1189,131951596798041),(1190,1288079525166710806),(1191,1589806406348177440),(1192,1292568830941724704),(1193,175934276116512),(1194,8412692696941886718105),(1195,3383599),(1196,1585320401054597185),(1197,2892063),(1198,194065949966350),(1199,2892091),(1200,7121276478999942758446),(1201,100617260703894),(1202,100615380738099),(1203,8855509137451392762054),(1204,8966117539901095993546),(1205,1026940026280878283),(1206,132506990543024),(1207,4787213233618450788608549353701516),(1208,3579064711049474392078),(1209,1058448728514674830),(1210,1734183115005916004366),(1211,8412710713539151020189),(1212,309519165923712734181814820878),(1213,11806425149669892284448),(1214,8855419025868775497821),(1215,2482463),(1216,453115373227917308120302698510),(1217,130857723322563),(1218,1288079525166710798),(1219,10551974509357860085774),(1220,4612172460519632601120),(1221,1491031),(1222,1753270),(1223,11142315338119512449038),(1224,12886081569),(1225,8965991420966902775942),(1226,1058470721632542810),(1227,138554908508345),(1228,8296446400106786553870086821969954),(1229,574470071142725062103885766746),(1230,999917878961823894),(1231,166578159304718),(1232,1288082823433101326),(1233,837771247731761298),(1234,2398342468351354470426),(1235,3578961116714783621162),(1236,4612172460518826835997),(1237,1071984269831102639),(1238,292760366205812750),(1239,86319984803898),(1240,8892402629995650359441),(1241,37783396492990289057349664),(1242,963850593868234838),(1243,1292586425543950368),(1244,3514721),(1245,2892097),(1246,3579082725450198679584),(1247,3481935),(1248,1085473625417785504),(1249,2951812344557387202574),(1250,3121473),(1251,707150362641645626),(1252,3383643),(1253,2892123),(1254,1418684466264096827),(1255,3416379),(1256,2580767),(1257,3121499),(1258,76169447916704787734986908),(1260,1071957328440713386),(1261,194068164771872),(1262,1445681871819423758),(1263,122060556427459),(1264,126042102344546816499605563),(1265,16980418780),(1266,16913186940),(1267,117660630564928),(1268,8781442908839042203787),(1269,594281949060913027016695341088),(1270,100617260753046),(1271,9335079443522806939842),(1272,3416445),(1273,2434136757675242939008448914014232),(1274,1753184),(1275,68915929865478613935382674),(1276,14315123807345938333762),(1277,14362820666),(1278,133606032556210),(1279,16309330098),(1280,8781492448434943303822),(1281,67102135172563114608607318),(1282,122060220686486),(1283,16241918016),(1284,12886392896),(1285,786487),(1286,1491040),(1287,133055269830720),(1288,233649375363110),(1289,133606502391978),(1290,2398292928205429145614),(1291,1071957328440713358),(1292,8892402606354472493198),(1293,3383631),(1294,3579064711052293046286),(1295,194069171585038),(1296,3416411),(1297,133606435078322),(1298,2744607),(1299,360326455244308494),(1300,9335137999662871871633),(1301,132504440135849),(1302,1876182),(1303,133051376656412),(1304,127556637876399),(1305,100617059385486),(1306,15973507238),(1307,2398328957551801188366),(1308,247615514018863101733507317766),(1309,8781695138456325701800),(1310,116560246309013),(1311,119857237196827),(1312,16309330130),(1313,1771099121151471960078),(1314,8892402614600339890343),(1315,100065759207481),(1316,842274297670213779),(1317,596759038434531075377449156784),(1318,3481969),(1319,1139544862318362829),(1320,138553096110173),(1321,130857655943341),(1322,3383659),(1323,1414189110826229786),(1324,6494024117452704669832),(1325,2974017),(1326,8929061901822569136274),(1327,105565532897453),(1328,999917878961954951),(1329,4612208486566060294176),(1330,65289669010057027776749704),(1331,1135009373095297180),(1332,226503757856800),(1333,2398342472749937852442),(1334,1630433372470599754),(1335,1094477526070509718),(1336,7708108003859339623253832595152928),(1337,455616342022563348727372857480),(1338,238048629882912),(1339,3578961110116774060046),(1340,842272097640357975),(1341,83567246254135),(1342,837765196256469035),(1343,8966117539901095518355),(1344,1071985919098314891),(1345,8892402629995381784720),(1346,1071985919098216587),(1347,626471715551038917278355177638),(1348,7895909093815544946774),(1349,3481963),(1350,3948044625223216349210),(1351,139104060407989),(1352,130853629173902),(1353,1071952929991499918),(1354,12987588757779301236768),(1355,3984978645767281827866),(1356,3416427),(1357,8781438401940410212494),(1358,238048227246122),(1359,914332989407846546),(1360,122060489121946),(1361,71939646493174924548374592),(1362,1080959577744744497),(1363,1099011913835569335),(1364,1711436585461702748),(1365,1094495120404332698),(1366,13577366650333239574576),(1367,999917328870465671),(1368,68916963067816319242567830),(1369,105565532823704),(1370,1094477526070542490),(1371,106115221528736),(1372,130855172120675),(1373,194067762135066),(1374,14630469719),(1375,3579082729848245190688),(1376,1099011914909311159),(1377,3579064711052293357600),(1378,8966117539351138853014),(1379,968376736504135827),(1380,4929190102657770195420293478498458),(1381,999917328870744214),(1382,1292586425544015904),(1383,3579078226246403072022),(1384,4503237213223936543161780395048982),(1385,65288783422205408773849233),(1386,999919527894032538),(1387,1094498968359362743),(1388,27808651491856697866321945),(1389,2398342469449792233486),(1390,9298253504421391925426),(1391,12323497025503784206350),(1392,134156727967954),(1393,157783878352922),(1394,139104597278893),(1395,8634076146574324023500),(1396,4169401060405654667278),(1397,13356005721448725102666),(1398,109412682498185),(1399,1558304301117038621),(1400,3579064711049474424854),(1401,3948044635120968810538),(1402,101167351931015),(1403,72846525415409622799892653),(1404,1292586425275514912),(1405,3579064711049474424846),(1406,1589821252104175642),(1407,1288061931168702486),(1408,12765709902292852490266),(1409,1562802403186245664),(1410,29319845736440270149648410),(1411,13577312604388260847663),(1412,1585329197751697440),(1413,1657386792527921249),(1414,61057026490673648194666635),(1415,1085498367919128657),(1416,794830351783288799239164624928),(1417,1085498367248097449),(1418,1585333595798052896),(1419,12987052816778924392473),(1420,1094498968963268755),(1421,133606435135689),(1422,55616491349509745386070151),(1423,73450914385104509913620614),(1424,3579082729848245190685),(1425,194068164837408),(1426,999917878962176135),(1427,963856087936098331),(1428,8377184876975509462034030915182666),(1429,7160240300756409236597195838021706),(1430,109413756493959),(1431,1135040711928479954),(1432,1288059731944095769),(1433,1562802403186180128),(1434,1288077325875019802),(1435,16175161566),(1436,824256049930616982),(1437,869295345343209638),(1438,1925342),(1439,1414180314733232170),(1440,1071980968544755881),(1441,1067475172176052429),(1442,37783396483989137116569680),(1443,8781695138458473398466),(1444,2974049),(1445,62870046267194771252543623),(1446,1558296054712582203),(1447,67103316043442197450244279),(1448,1508759207657734176),(1449,3579082725450802528270),(1450,3579082725450802528273),(1451,53332488568849),(1452,3579064711052024610830),(1453,1932097572362125344),(1454,8191340772507713495179),(1455,1139544312226996437),(1456,13577366650333239771233),(1457,71939757254709658328088714),(1458,8892402629445894381713),(1460,157232310468625),(1461,173181470933084),(1462,101167352135815),(1463,360326455244308497),(1464,1094507216374522057),(1465,126039482614154373628649498),(1466,134156726722611),(1467,601696894431942857068534497430),(1468,360328654267564049),(1469,508947441970790417),(1470,999917878961135687),(1471,1012721393541574235948188934158),(1472,8966117537150907105427),(1473,999917328870326407),(1474,157788308144220),(1475,34156139337730741036646417),(1476,564567761377705758646892470426),(1477,157240296472590),(1478,114856845266004371936616540),(1479,7342218522535402225678),(1480,1558304301117038674),(1481,157784281120800),(1482,292764764252356630),(1483,1711436585998639196),(1484,8892402629445894406317),(1485,999917878962077719),(1486,71938244396500788295458962),(1487,2271899778577775247328590166507564),(1488,995415378108162204),(1489,123616834470152191827386402),(1490,1288061931168702481),(1491,1657421977235554384),(1492,72542670448848202592682128),(1493,13577366650333239771216),(1494,56524071293059637711331360),(1495,9335151511563212128460),(1496,1288079525166710801),(1497,34155991687204313848217632),(1498,1558314196654506013),(1499,1139543762471190740),(1500,999917328870326343),(1501,999917328870269063),(1502,34156102444244245569650720),(1503,1288077325875019790),(1504,1085498367248244934),(1505,100616656593046),(1506,1288112512663248928),(1507,9335079443521531822237),(1508,12323893262000872570952),(1509,1026942225639629000),(1510,1950108670390173718),(1511,8966117537701804040339),(1512,132506319511753),(1513,118209782292633),(1514,8966117539350199099539),(1515,1085498367919333575),(1516,1085498367919333552),(1517,1071980970558021767),(1518,102266796662930),(1519,1139543212648366256),(1520,1094477525197996179),(1521,1099011913835520147),(1522,1630397080533745738),(1523,133605830336563),(1524,4169450606599229603872),(1525,12987052816778589241376),(1526,1089990971155439762),(1527,8855509137451392901318),(1528,1139543762806735053),(1529,12885614656),(1530,190769227186202),(1531,101167351095335),(1532,2974031),(1533,12765561280206010277917),(1534,8966198612941329727686),(1535,116009685147786),(1536,1071980967940710535),(1537,1139544312159592629),(1538,4612122915974116933661),(1541,227054520418318),(1542,37782510941179012280877088),(1543,1094505567106973866),(1544,8781519470032237764750),(1545,1558304301117038618),(1546,106394769987741230205427744),(1547,37783101309046965024325649),(1548,15089733922307694616582),(1549,1441218405574549536),(1550,114859759342597481028821024),(1551,14942272563556993163270),(1552,3579078226248617820189),(1553,1441187618443493401),(1554,122105197422654854925770786),(1555,102816485294234),(1556,819754099772031030),(1557,11142585547498675355659),(1558,29319808829438021958082586),(1559,8781442908838572466311),(1560,436899197540065297),(1561,8892272008013733568687),(1562,1085463728873414798),(1563,29319845736440270015774779),(1564,133606435135701),(1565,8892402596458196713614),(1566,8892402629996925550791),(1567,8892402596457726746766),(1568,1071984269831037097),(1569,1630361895557619754),(1570,29319845736440270149992480),(1571,8781708649257623699594),(1572,132506722255014),(1573,869287647553724561),(1574,869294794916208694),(1575,601707171482019217629267410998),(1576,869297544634892342),(1577,1085498367919390893),(1578,11585037213481465929757),(1579,869296444452053046),(1580,1288079523354746894),(1581,5132051337499928370875327552438426),(1582,55617339503364286944903182),(1583,67103352950434546278785162),(1584,114912589840528),(1585,8966144560948835467414),(1586,1135012671227568284),(1587,873796744135131270),(1588,8966135548799832473746),(1589,1094498968963571890),(1590,1094498968963571893),(1591,73450582456316567458594962),(1592,101167352111254),(1593,39549157744366023161490262293113553030),(1594,8892402627794479456427),(1595,8781668101465398689926),(1596,8043465016613079097377),(1597,71939425163776185630834822),(1598,166579971440682),(1599,8412683688093364576450),(1600,309519165923789295375412863002),(1601,6862837375892594237487),(1602,1504251209648308238),(1603,72846451619420630209118346),(1604,138554573168844),(1605,2176941006520437751822),(1606,130857051480199),(1607,999917878962102422),(1608,1441187618040840209),(1609,130873009199293903900368938),(1610,594277112029468995190761193486),(1611,163424407160150178755680223238),(1612,56220363783318729667117082),(1613,1657386792259026961),(1614,79172421288017),(1615,4169401058205691543566),(1616,968374537145409671),(1617,1080966175620202523),(1618,12987070831177165439005),(1619,19647110851798349490888718),(1620,1085496717980573866),(1621,1504264404458881038),(1622,9298240007917839073450),(1623,8929021365024385925136),(1624,8929034874177625145458),(1625,71939498851661743459262606),(1626,564559297937638673671957897362),(1627,128655344099466),(1628,8781704123664945242278),(1629,837768498281513018),(1630,96768768688270),(1631,190770636734478),(1632,71939498793112749145948328),(1633,37783101309053013345042446),(1634,37783101309053011197304846),(1635,864790096045736000),(1636,824256600088977543),(1637,1135040711928258738),(1638,1085464278964977830),(1639,102816283992218),(1640,105565532872871),(1641,1071980970490773638),(1642,1094505567106941094),(1643,1094505567107219622),(1644,1071958427885191337),(1645,130857051668551),(1646,8634076146023963771018),(1647,71937949244090909535092874),(1648,73449143452635236820967456),(1649,1139539913509036205),(1650,1134992874514653275),(1651,1585329197751664672),(1652,14295900304),(1653,702645111263797276),(1654,981868288160776281),(1655,837755298839748666),(1656,227054520451086),(1657,138548935098401),(1658,1504261105521393678),(1659,73146875099735434166681735),(1660,1585320401054203921),(1661,8670987648018593210506),(1662,129208187142310),(1663,1071953480082710663),(1664,8966104026349072146571),(1665,589326863472449989976341733542),(1666,1085496717980590253),(1667,8191345281055142944907),(1668,8670969634721742692491),(1669,1067475719515660461),(1670,589330187723269991831885406374),(1671,8781704123665549222057),(1672,65289410570967669760229521),(1673,226503757791264),(1674,132506722107568),(1675,8892357580805304238225),(1676,131957033476281),(1677,1508732266602610702),(1678,9298253512116161364118),(1679,1135040711928217778),(1680,56524071293046439075504160),(1681,1135035757280059467),(1682,869295345208991904),(1683,869295345141883040),(1684,134704335896755),(1685,1071953480082833547),(1686,8929061902373466046630),(1687,15772401839),(1688,1071957328440713389),(1689,65289927187896921448718471),(1690,1071984816164249742),(1691,71939461899624601726845095),(1692,1818799),(1693,157233317150742),(1694,157233317150746),(1695,4169401058203879604250),(1696,29322770560242089627973219659233008964345499320352),(1697,15827869418528436387869),(1698,1134986279256858705),(1699,702640713217220636),(1700,71939831077705953421156518),(1701,4929100957977402469016370397888576),(1702,101167352160406),(1703,8781708650907428405452),(1704,1071985919300223194),(1705,130857656164570),(1706,76170222544806106964295712),(1707,132507124932784),(1708,1000285777286411089550051131417),(1709,101167351849095),(1710,1288077325338148889),(1711,68915413320611904489668742),(1712,71938244396500787288752267),(1713,1080994767620604070),(1714,71939794188743396533059756),(1715,8966180598540001484974),(1716,1099011915781652647),(1717,131951059804241),(1718,101167352135855),(1719,1094475876803190959),(1720,76171182144862937689718954),(1721,1026919682631073912),(1722,98967590600824),(1723,981870491076845706),(1724,71939498851665591682850984),(1725,968375087236792473),(1726,9298253512116429856951),(1727,1860045476083662862),(1728,1094477526137757865),(1729,15973703895),(1730,589328374592813002418279235718),(1731,124806650757288),(1732,8412557571359201657000),(1733,564559297457987292910505246854),(1734,8966117539351138852999),(1735,123615100178949695544115210),(1736,8191345281055143190685),(1737,15975294716592322199572),(1738,68915671624569631903293594),(1739,3948017612969488916494),(1740,1044953322795352199),(1741,1932106369059192864),(1742,8781492450084345192587),(1743,1071952930192801931),(1744,1071984819587039401),(1745,968375087236792467),(1746,8412557571909225906326),(1747,15200680128819680116784),(1748,8781668110261558780038),(1749,8781672597917730701482),(1750,235850210787342),(1751,1094495120404078731),(1752,2398328957552807952398),(1753,1288077326948761614),(1754,8966189605741135184006),(1755,1053941280395296874),(1756,824254950418882710),(1757,1026919682631098536),(1758,9298253486827058331816),(1759,623995229164649726271867469996),(1760,76473450493253091390259344),(1761,55617339958289979032076423),(1762,119857236893723),(1763,10552519480646496944142),(1764,579421830598376856809151660046),(1765,119853948862539),(1766,819754099772031091),(1767,8892375602898583011496),(1768,1139543212648317098),(1769,72846562092705195218010280),(1770,589315680244495226258423070778),(1771,68916815309192502525001821),(1772,98967590600800),(1773,12214796403),(1774,1982646),(1775,133051108499480),(1776,942176),(1777,1982560),(1778,14630674522),(1779,837755298705260571),(1780,100953939833753197487767566),(1781,9663946777),(1782,27505239328232134907527182),(1783,564555065922452710034360025104),(1784,16241336416),(1785,8929251051358054056050),(1786,12483190842),(1787,1364644019581943840),(1788,133051376934940),(1789,16241623068),(1790,1094495120404390089),(1791,8966167083895043580058),(1792,194066956681238),(1793,4169401060402902859798),(1794,183623408468015),(1795,1071952930192834726),(1796,1441214007527989280),(1797,175926222970905),(1798,216198623187435542),(1799,2398328957002045374481),(1800,3394610777814538207258),(1801,122408351372412926619615298),(1802,1441218407722131481),(1803,1049439880529387670),(1804,13577366650333239713840),(1805,123315045737123898500644930),(1806,8781708649257690808459),(1807,8781695138458473472194),(1808,8781474434036165386382),(1809,1585386372356243521),(1810,1414224295198343194),(1811,7707845546062019345559120375455830),(1812,1711436585998450777),(1813,16241590296),(1814,117653516066849),(1815,1071952928111468587),(1816,963876434404941910),(1817,1071953480082833423),(1818,16175055023),(1819,589330187723269991831885389990),(1820,2176963524518574505998),(1821,1139528366422294614),(1822,1085498365570318473),(1823,3948040130967625768974),(1824,32342160285446053204017169),(1825,508942494168465425),(1826,227051298832398),(1827,12765583798204147130397),(1828,172627285393437),(1829,16242098262),(1830,914292848910876689),(1831,7896039730095609552982),(1832,3579082725447983906833),(1833,132506990485670),(1834,3984978655113130663962),(1835,596759038729742035900058706065),(1836,7896075746796993429520),(1837,950361788171845811),(1838,292764765259087889),(1839,133056477839526),(1840,1292559484488859662),(1841,126039482614154373964193851),(1842,170157800778040553344717729201773397532706),(1843,4594123672187370753783784978114548620845137952),(1844,11843904138756970209339),(1845,1558304301117038651),(1846,2434171432993476226266909538533430),(1847,1071985917487882413),(1848,1414189110826254383),(1849,8781523978580808564911),(1850,12987070839973862924320),(1851,1085496715094909101),(1852,1876083),(1853,68916815309192502525001883),(1854,9335137999663073198253),(1855,9335079424828491759755),(1856,11843057419692470886414),(1857,6491118808599336832133614406869006),(1858,1744450650320982378149293051691014),(1859,8892357563211104788625),(1860,1139541005906608234),(1861,9335119933581074186256),(1862,68915671624574030218207382),(1863,15369650290),(1864,1089970077414260850),(1865,292759817121169425),(1866,8707921671313585160331),(1867,58639691477385238230941830),(1868,4624869765985163605556354891448466),(1869,1080969470195408960),(1870,139103590629532),(1872,34155733486830477442932768),(1873,8412557569709464420506),(1874,9664126992),(1875,119858982232154),(1876,14631223386),(1877,1135026965079400541),(1878,16912924796),(1879,14967070902),(1880,133057014579312),(1881,564566551271195432012400099484),(1882,10469433372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576335,get4 s2576335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fc0ad81570381 0x241c16d8a6f01e6 0x230c3e189090c92 0xddc0b7810500b6) (w 0x740db813d0312 0xb6c1b98e8c80b7 0x22b40828a0701e7 0x4f400e81b700b6)) (q (w 0x116e3648c5880b7 0x2ed43378613091d 0x28844f887070e9a 0x204c62c86c11282) (w 0x2354484893111f6 0x4e4722448f94a2 0xe4c1c687298e0e 0xb6c6bd83270682))) (q (q (w 0x196c324892e91c3 0x23424788e11be2 0x3a32470c54914a2 0x275e08282db06ea) (w 0x3a346c483471b49 0x41474e837516cf 0x29141914c078a92 0x291633d83470576)) (q (w 0x2382604cd891d19 0x740608189180e 0x391602d81ab027a 0x112445882871731) (w 0x15645848271115e 0x1d3474681e515de 0xb6c5378a210dca 0x22cc36086c51282)))) (q (q (q (w 0x229c3248c590a3e 0x22a445a87ff011a 0x16c0d58e45115a 0x30400e8549020a) (w 0x760c4867b027a 0x16e00e898b0041 0x25642ab844f0a55 0x4f636389b916fe)) (q (w 0xce25bfc1f51a59 0xd441388185064e 0x1d6438886e90d92 0x6ac3db845512b2) (w 0x2340c48c050ffa 0x25643bb87588673 0x2e660c487b708aa 0x26e40c18c19083d))) (q (q (w 0x1c1c38780f71282 0x24643e68c9109aa 0x192c4f284b311aa 0x23437089ad0376) (w 0xc941c2879281ef 0xd1c1a08db103ca 0x278c62e83270242 0x2340c480f70a72)) (q (w 0x3dc147845881ef 0x27ec2a58021036e 0x3de00e80c100b6 0x60c09f864b1025) (w 0x2341ca87071282 0x1bbc173835a8243 0x273c383841f8726 0x4fc0c186c11282))))) (q (q (q (q (w 0x23432584599026 0x6ac09082890516 0x62408889fb01ee 0xc1400e80210182) (w 0x181a02dc9f500b6 0x2fcc01040f7841a 0x318202dc01d00b6 0x172c2dc85e717b2)) (q (w 0x19844a74c058cf6 0x62428e83390ab2 0x21642ff88988673 0x145c26588970cba) (w 0x226c1e583f907fe 0x192422284430ab2 0x134439987590f0a 0xce444f8b990eee))) (q (q (w 0x2274326886b020a 0x223c3db828f08aa 0xce604685490312 0x39723bbc5a711ed) (w 0x21d426a830d061e 0x1b943838e8289ab 0x30343628941110a 0x115414784d500aa)) (q (w 0x8b626e822c89ab 0x110c58a89590836 0x170418487330eb2 0x115447d8875117a) (w 0x6c34c869c8613 0x9c42ac842300e6 0x1b943a680a1013e 0x250411382250d46)))) (q (q (q (w 0x1546f687790d8a 0x13543348309029e 0x1ed200dc28f08aa 0x152400d83099d4a) (w 0xc9c191401b811a 0x9c41a884d583ca 0x1b144a086e50e0e 0x350432c895886a3)) (q (w 0x8a429285291372 0x17cc32d870f044a 0x23f43bb8c9114ee 0x89645e88f108aa) (w 0x15644ac84230459 0x1a944dc809f162a 0xe5204fc8bd08aa 0x894334809f0e1e))) (q (q (w 0x15204fc28f11f6 0x27e147809f06a2 0x89613884d5072d 0x3a2a116c9cf13c1) (w 0x1f1a1a8c5bd017e 0x3184221855307fe 0xd445ec860b0892 0xa44552822d0f9e)) (q (w 0x19243e58225050e 0x2a6437289bf0e0e 0x15436086c51282 0x41404f87c10f9a) (w 0x44433d83390036 0x30404685490312 0x16c0db816f003a 0x21dc08282248037)))))) (q (q (q (q (q (w 0x1b9438389090c9a 0x15414786c51282 0x6c44888ef0f86 0x740608189011a) (w 0xe5200dc05b0a92 0x1adc44f85e7050e 0x11242278899113a 0x2bbc2ac8b09112e)) (q (w 0x250451087070e9a 0x2346778c590d82 0x2224449888f0ffa 0x112c038409f903e) (w 0xd5c2ac8173044e 0x1a34163869f0a56 0xc9c19b8d7b184a 0xe4c43a82890516))) (q (q (w 0x2c5409f864d072a 0x23c441788bd100e 0x1b044e786b911f6 0x371c4a0874d0e0e) (w 0x1fea038c549011a 0x179c43e41739d6a 0x325414383070892 0xe4c1ad855915de)) (q (w 0x5cc28f85a7072a 0x1b0451089cf0276 0x53c4a0874d0e0e 0xfec49b413b9b8e) (w 0x89e58a8b4d0aae 0x89c28d85190e39 0xb1c6bd4227962a 0xce61c9835b064e)))) (q (q (q (w 0x1c1c038814f0276 0x371c3608941139e 0x3040c4809f011a 0x16c2a484ab003a) (w 0xd4600d81ab0136 0xc9c1838d7b10ed 0x1c1c1ad82c70726 0x1543608941139e)) (q (w 0xd4444888ef147e 0x3040c4801b0356 0x6e02d8549003a 0x250437287070449) (w 0x368466343078d8a 0x281c60185630e42 0x147445b83851412 0x2dbc1e5867b0ab2))) (q (q (w 0x110c1ff88af08aa 0x6243dc81b708aa 0xd462a488a71152 0x1cd40618e25181d) (w 0x1cf42738649140e 0x155c227848b076a 0x53c45088ab0ab2 0x22bc1fc83fb0a3e)) (q (w 0x147c7238aef169a 0x1d341a881ab0ffe 0x25044e78a21137e 0x26140a786c10d8a) (w 0x22a4443808d114e 0x16c25585490036 0x19ec0c4801d0182 0x21e44f9401b8222))))) (q (q (q (q (w 0x16e0ce8c5c803b 0xd461d883ab0b11 0x4d409684a31479 0xfee3c98eb286af) (w 0x108e0c280e71b49 0x1f3202dc08d00b5 0xdbc53c44a38c92 0x139c1a38d2089cf)) (q (w 0x139e0af80c1033a 0x2eb22e0c19d1a41 0x20b234cc19d0e1a 0x23ac34c834706e6) (w 0x57c4c6836f09ce 0x37ba273c54b0182 0x204234ec0090026 0xdd4751469f8a5a))) (q (q (w 0xb41ab46a586e2 0xd5e0808b6d0646 0x1ade5ec8c610c15 0x2924283816309a5) (w 0x2504383895306ae 0x6c0ce81390306 0x3021abc0c1011a 0x26341ab84d38b82)) (q (w 0xe322e0c54b09ce 0xd5c2e083410c62 0xe362a584e7131a 0x202c26b813d0e1d) (w 0xe4c2b38837118a 0xd041ba86a51aea 0xe342698327068e 0x304046819d06ae)))) (q (q (q (w 0x4f64c684e70a96 0x4040f983751811 0x238c0b18161136a 0x393a080c8eb0d32) (w 0x201434d810106ea 0x152c273898d027a 0x612080c19d0182 0x26e422289590962)) (q (w 0x1c3c22489411436 0x48c1c980b50e0e 0x1e40ce817f04c2 0x3840bf4123864e) (w 0x37c096413d8a66 0xe363c98e9886af 0x248a258c1c51d2d 0x30ac34444d394fa))) (q (q (w 0x6744d644e78646 0x48c6ba4533811a 0x16c55f83410a2e 0xc1c52281830272) (w 0x24a429980e70966 0x112422a84530f9a 0x2340ce812108ba 0x1bdc33841218182)) (q (w 0x48e259854d030a 0x19c433682ed0725 0x1b044a089f10e0e 0x211470d898885db) (w 0x48c17681830296 0x35d2091c64f033a 0x48c49885d70706 0x18342de859f08b2))))))) (q (q (q (q (q (q (w 0x1124225844f0c16 0xa24145892908ba 0x23409082870522 0x19ec46a8919108e) (w 0x27ec182819d0222 0x844c6864b0182 0x3832080c01b0202 0x28da090c30b061a)) (q (w 0x4841cb81239d02 0x17120a5c08d033a 0x1c7c338848b1722 0x155c2ac844b089e) (w 0x250451089f10e9a 0xc340c2851d0d82 0x2c441c983290d1a 0x23540ce867b0a3a))) (q (q (w 0xa1c04688471232 0xa44494828b0512 0xbae1bb82ea85db 0x6740a582ed1262) (w 0x304080854911f6 0x94742430b9106 0xdcc1ba848e88b3 0x1524082891b16ce)) (q (w 0x404185819d011a 0xd1c569430b8182 0x14ce2a48ea6891f 0x3ea2b3c1010616) (w 0x52422c45c18d5a 0x255c0c18271029a 0xe544d687071282 0x171628e865a88b3)))) (q (q (q (w 0x6742e282eb1109 0x40418585670c9a 0x3a341b988e085d7 0x192447c82db13ae) (w 0x3041758105033a 0x4042a488f30616 0x2474079892e8acf 0x301a34cc10511c2)) (q (w 0x1714324869906ee 0xc2c06082eb033a 0x23ea175c5670202 0xb9c00e430b8a92) (w 0x273c383835b0726 0xa2414586c11282 0x21ac22c814f00aa 0x76046881b10de))) (q (q (w 0x29f41e486b31245 0x6f449889470446 0x1f3409d814f1c72 0x235c49482ed125a) (w 0xa1c147889d1236 0x169c00e814b0ca2 0x12ac0ce81110cf6 0xbac185808d0a92)) (q (w 0x35ea00ec0c10202 0x107a09dc34105a6 0x273c38382890516 0x2343608941060e) (w 0x41444e814f00aa 0x444185801d060a 0xbac080819d0182 0x52e326886a803b))))) (q (q (q (q (w 0xe4c11382e71849 0x2884383874d06b6 0x1543608941139e 0x21bc4358459029e) (w 0x23432688791036 0x444255819d0a66 0x1e4c19242278182 0x36c44ca81e51952)) (q (w 0x8a4193834711ea 0x23cc370805b0446 0x6742d388f7011a 0x286c0a3844480b7) (w 0x386c733844f1282 0x51e046819d0cb6 0xe340a3838511f9 0x1a1c34682dd03ea))) (q (q (w 0xc9c19b8d7b0646 0xa2c14488bf11e6 0x4ec02d828f00e2 0x20bc45e864911f2) (w 0x6742a4810511e2 0x386c5cf8998828f 0x196c11485290a4a 0xe4c38489f11302)) (q (w 0x28a41e442e7833a 0x2c5417388fd128e 0x51c1c9870f1372 0xa2c3e08071037a) (w 0x16c1438289051e 0x23dc32488f90276 0x22f445f808d0b4e 0x223c47988f1105e)))) (q (q (q (w 0x4142a4819d0cf6 0x1c633d8a2880b7 0x251c038888b0791 0x1edc324889b037a) (w 0x226444f8287051e 0x2342d385c508b2 0x225440f8889013e 0x12ac0ce81110cf6)) (q (w 0x89c02d83050a92 0x1c1c19c409f8182 0x1543608941139e 0x30402d809f029e) (w 0xbac00e8227033a 0x16e484801d8202 0x309204fc67b16c9 0x192c02d410185ca))) (q (q (w 0x2b202dc01d11be 0x2fdc139414780ea 0x158c6d4422786b2 0x7450642e78cf6) (w 0xbb6230895485d7 0x16bc223855d19b5 0x1162183c67b1b96 0x12ac46088330222)) (q (w 0x304046854911de 0x3cc483430b860a 0x63c40489090c92 0x41400e89010616) (w 0x74175889100b6 0x123c1768a4481e7 0x99c30542ed820a 0x1614265430b8cf6)))))) (q (q (q (q (q (w 0x11d416d8a6f0936 0x19244aa83c9120e 0x2424185846108c6 0x1f0c1768c09050e) (w 0x3cc1488905051e 0x41400d88c30182 0x2244175890100b6 0x83c2c540f3803a)) (q (w 0x2fba175c67b043a 0xe42185c67b0972 0x1b94383827109aa 0xd8a19cc6ff0df6) (w 0x19241ad8907058e 0x240c08289090672 0x23bc0a7808d087a 0x16c50680c10a92))) (q (q (w 0x395a19cc0f3003a 0x240c2e7809f0ac6 0x2a2c13981e5060e 0xd7437f86e5137e) (w 0x284c48143078cf6 0x99c12e83070452 0x241c09d8389060f 0x282c43b89090c92)) (q (w 0xa4414789050f86 0xd54060808d0672 0x152447780f3029e 0x376219cc01d00b6) (w 0x20241c283831786 0xc140828459031e 0x23044198111141a 0x23bc060808d0956)))) (q (q (q (w 0xce400e805b0a92 0x4ec1838dd88673 0xbb44848df10a92 0x230c4808a0b10ee) (w 0x1524477814f011a 0xa3c3e18291120a 0x372c48142ed8182 0x3cc1768338860f)) (q (w 0x6e00d801d00b6 0x311a00ec67b0b8d 0x1724725405b8cf6 0x13f423584fa81e7) (w 0xce61b7882c85db 0x3c00480130e95 0x2cc02e807c86c7 0x201202ec60b016a))) (q (q (w 0x4c39c407d945e 0x23d220fc00f0012 0x5fa22cc9250a3a 0x3592230c38904ca) (w 0x11ae33d85b704ba 0x189c31480d71345 0x189c72d8628891f 0x441d68c8689ab)) (q (w 0xf2c39745258762 0x14ce13385b68a53 0x1ee22b3c67b0471 0x112422a860b056a) (w 0x2c7c21545a78cf6 0x1a6600d8a088b8f 0x1a6e4528549114d 0x2cfa352c1910ffd))))) (q (q (q (q (w 0x147c3ff46ad8452 0x1aae35589f88d67 0x22d437bc64b1149 0x9ca397c01b0e1b) (w 0x221c11486ad0dfa 0x79432488b305b6 0x22d46bd8323058e 0x21440468699020a)) (q (w 0x1bf600d8549114e 0x114c45885d70b4d 0x1d2e28f8aee8e7b 0x28843a583850ffd) (w 0x331c39e84430e5a 0xffc37e83470682 0x1cbc2a4808d114e 0x214445786991152))) (q (q (w 0x273435646fd8036 0x281c16d88870eef 0x15244538d7b058e 0x221c1638776906f) (w 0x2d323bbcd7d1996 0x181a3b6c2290eda 0x19ec138828704ce 0x110c2de85a6908b)) (q (w 0x1b9c54c87310b52 0x2baa398c8450dc6 0x1cc44588cab17f2 0x221c53781e50afa) (w 0x281c3bb855d0eda 0x20dc1a38341198e 0x23445383ff0a3a 0x22a43978549020a)))) (q (q (q (w 0x1bf445b88510d32 0x281a37ec01b115e 0x174c23547318036 0x300c66385670eef) (w 0x1e0465545678ac6 0x32a41fc88b11602 0x1e062b1867b181e 0x1c041fc87451601)) (q (w 0x88c12f835f0aa6 0x221c163814f0f02 0x331c45b87151a3a 0x2344538bc30ace) (w 0x1cbc2a481050276 0x214445487310ac6 0x6e00d86fd0d32 0x1f2a2b3c15b1049))) (q (q (w 0x96c6dd4699859a 0x1c9238ac2190dfb 0xda46dd472f8ca2 0x19246ed473186ca) (w 0x20de09f81828f03 0xadc65d48458322 0x6b41bc839f04c2 0x64422d874690b3)) (q (w 0x224e046845b8e96 0x22fe1ff814116f5 0x225c406808d1089 0x2340c88dc6908b) (w 0x361a462c88f100e 0x35d2470c37f06f6 0xae410488e38c9a 0x8261cf837f06f6)))))))) (q (q (q (q (q (q (q (w 0xd241a588e318ad 0x6c104837f126f 0x8a409f8e388413 0x167c6db8cbb1852) (w 0xdfc1bd839b1b82 0x26340b98bd1128f 0xe0410481b1011a 0x82600d80c10cf6)) (q (w 0x253e1cf82b911c1 0x253e4a7834b11c1 0x260607f847f0995 0x163c03781f7038e) (w 0x13ac1e7807f081e 0x251c123859f077a 0x6c433d837f11c2 0x15244a781ad02e6))) (q (q (w 0x15240b4801b131a 0x6c40468095131a 0x6c104894f035a 0x168a03fcddd0182) (w 0x85c5d48a3b0092 0x24dc185839f018e 0x13542bb863d131a 0x19ec1c0837f06f6)) (q (w 0x31e03f8ddd0036 0x5a628f89b718b1 0x8260b985491d52 0x35ac123c08d131a) (w 0x6240d681b10617 0xe7c15b830a928f 0x23840b989370322 0x251c063838106fe)))) (q (q (q (w 0x1fe060801b00fe 0xe7c10c820d0b15 0x1eba063c67b0696 0x35d2185c1910336) (w 0x1fa4c4c37f06f6 0x18a203fc01b06da 0x266617989958602 0x248c4098c5511f5)) (q (w 0x1e4c68f49a3913a 0x19ec51d89990ae6 0x130425b8130939b 0xbfc315898d13af) (w 0x27346c382f30602 0x1fc1cf82610572 0x1e4a4f0c01b1bba 0x361c665848f0aee))) (q (q (w 0x2314577884493e7 0x1d643a686c91392 0x5cc0c885591417 0x4fc52b4a2994a2) (w 0x28ee44e8813145f 0x182c2248eaf1451 0x27cc159837d04ce 0x19ec4f0834b0692)) (q (w 0x1fc6ee80c10036 0x28a662c88c493c3 0x268c522ce290aad 0x25044e789f10e9a) (w 0x14b42a48a290d82 0x91c6a28d47131a 0x6240d681b1011a 0x1fc060801b13c2))))) (q (q (q (q (w 0xdf41a589f2848f 0x31324f0c379073e 0x4d2471c37d11c6 0x8342c784c50972) (w 0x238c4f9c2170432 0x238e4f083790cf6 0x29de44c8229123d 0x1f1c3e789790f91)) (q (w 0xe644714a798f6e 0x282c0b948e393c2 0x1964337888493c3 0x273c4f889a30c9a) (w 0x2c40408a290d82 0x155c3f0838b04ca 0x6444f085590892 0x275c3154a0b82e6))) (q (q (w 0xe2c179830105fe 0x35ac50582b1126e 0x5cc0c889e10ab2 0x26342a488e314a2) (w 0x91c6ee80c10036 0x261444f48e380fe 0x91c4a388e293c3 0x20f2123c0c10036)) (q (w 0xf041e2857308ce 0x238e3c98dbc907b 0x19ec6ab839f0696 0x347c41e87929417) (w 0x282c15c82bd1b0e 0x6c1b483670cf6 0xfec2a4882c9417 0x178c2cf88e294fb)))) (q (q (q (w 0xe6c1b4867b1aae 0x377400d8a0b06ce 0x24da505c24700fe 0x2732552c39f06d2) (w 0x2340b449cd9b0e 0x6444e682b71ad6 0x15241b581731d52 0x282c5528367131a)) (q (w 0x3046ee807f048e 0x91c00d83690036 0x91e3c28aac80ff 0x6c505894700fd) (w 0x21c4bc407f8182 0x28324a3c7c3193a 0x4fc405407f80fe 0xb1c18f80fd071a))) (q (q (w 0x27360f1835d06b2 0x1bfc372808d04dd 0x36dc65d8229139a 0xa1c1bf837b0702) (w 0x1de24e6c345073e 0x239440684d7027e 0x282e44b89230f8e 0x27ec1148c7d131d)) (q (w 0xb1c0468a0b154b 0x834191831d020a 0xe7c14389cd1896 0x23d2569c3450702) (w 0x11540b48a0b0a92 0xe32505c7c7101a 0x35ea580c1e30026 0x8823ebc1050fae)))))) (q (q (q (q (q (w 0x7d45e1859f023e 0x282e0468a0a823f 0x2c460c289d106b1 0x2f0c18e80e7058e) (w 0x8a45168b0103ea 0x6c1a280c113f6 0xdfc1bd81891416 0x30456981b1011a)) (q (w 0x2b4e03f801b0702 0x6843ac82291539 0x7d458041a18ab6 0x41474e8323153b) (w 0xd141c08ad30a92 0x6c1bd837f00fe 0x16860d885a095a7 0x1076114841d06b1))) (q (q (w 0x107458fc45d1119 0x15f44cc441d8182 0x355c2f18b010086 0x15f468f4b3f8cf6) (w 0xb1c20e4b65863a 0x182c303844916ca 0x47c59f81dd04ce 0x10760c4867b01e6)) (q (w 0x6841e184d10fad 0x2bd422484670096 0x75c133860b17b2 0x35ec16382f30716) (w 0x2b4c505841d0a92 0x2340d681890cf6 0x1fc1a285a1073e 0x20f20d0c0c10036)))) (q (q (q (w 0xc2c521441d8cf6 0xc6c0f280e7011a 0xa1c060839b0086 0x168420e8b0106f2) (w 0x68415c82b315a6 0x68600d807f068a 0x244c6498453048d 0x2c046db884b0452)) (q (w 0x984625837910b2 0xd140d8839f050e 0x20340c88e0c848f 0x61c70c8ca28637) (w 0x255c363877b19e6 0x383404682710dce 0x7946a680e70636 0xa1c123838b0086))) (q (q (w 0x3040d8839f04c2 0x2b4c00d807f068a 0x66c22e42478342 0x23453c8aa511ca) (w 0xc8c18e8105058e 0xe7c5d48287041a 0x35ac1a280c1035a 0x273c11482268637)) (q (w 0x89e36286e50d82 0x39c0828185163e 0x21661148c8a907b 0x216453ccc831131) (w 0xc7c19182c703ca 0x2a960468d6b107a 0x255c44f8da71131 0xb1c0f2827110b2))))) (q (q (q (q (w 0x2a9441e831f0646 0xc2c505808d1ad6 0x2b4c0d082470636 0x6c03f83450182) (w 0xc8c08280f28343 0xd9c5808d810426 0x107433d83690bc6 0x2c02123c3450b42)) (q (w 0x91c15982b906ce 0xd142d0836d083a 0x91e0d0801b00fe 0xc6e0d0836d0035) (w 0x244c29684530ed1 0x2c044258db71016 0xd9c1cf8369050e 0xd141b581b11896))) (q (q (w 0x20f62968e02883b 0x41447388ed100a 0x243c6d2485981ce 0x239c2a489ea9417) (w 0xa4c3e28da4954b 0x23b2552c30b154a 0x29442a488e71c4e 0x1b9c4f889b90ab2)) (q (w 0x282c55282710dc6 0x14442c832303ca 0x35ac33d839f06d2 0xdac20e830b011a) (w 0x18c442c4a0b868a 0xb0c1068323063a 0xdac20e830b06d2 0x91c18d8a0b068a)))) (q (q (q (w 0x6c060807f0342 0x6b45d288088343 0x4fc40442478312 0xae421e8dd906f2) (w 0x91c1cf8261050e 0x16843e18087044e 0x41470b42c3868a 0x178c1b388df1bb2)) (q (w 0x19ec1cf836900a2 0xd9c6ec431b868a 0xc6c15982b9083b 0x304161889106da) (w 0x91a161c9030036 0x6c43e1808d044e 0x241a18dc345073e 0x73440b866d0c22))) (q (q (w 0x324c2df87710f52 0x37644e682f31216 0xd140d88c4b0562 0x224418d82870452) (w 0x4fc1ae41cd9206 0x1b8c40489cf0c23 0x21c485898f0702 0xa1c0e687c3128e)) (q (w 0x6c44882290636 0x1fc16189051206 0x29420e6c1a10182 0x327449a87690a92) (w 0x242c02881b111be 0xdac33d836d073e 0xac420e431b8036 0xc7220ec1b11896))))))) (q (q (q (q (q (q (w 0x10745d4820d057e 0x14215fc01b068a 0x152446f82bf06da 0x1f0c0c688bf11de) (w 0xdac404831b083a 0x240c1618905039a 0x19ec03f83450342 0x15d4235407f8036)) (q (w 0x172c4a7846a8343 0xafe3008dce839b 0x9841bc8d8708d6 0x1a643da42c38572) (w 0x1b0422a89cf0f6e 0x3aa451481690282 0x15244eb862b02e6 0xbcc180830b131a))) (q (q (w 0x234161838b05fe 0xe7c13080c10b42 0xb0e00d807f039a 0xd741ad81e704e1) (w 0x1b0436289cf0dca 0x20240c6813f16d2 0x22446ec87c306f2 0x23fc41988c110ee)) (q (w 0x168415c808d0586 0xe7c14382610182 0x135439742c38036 0x19d40048013001e) (w 0x1b5c470846b0aea 0xdec1cf82611896 0xf2c67e431b8036 0x1b144df8445083b)))) (q (q (q (w 0x35ac0b9808d106e 0x83410c83810616 0x3abc4474631873e 0x35ac31887fd02d2) (w 0x2ea404683810616 0x304161807f0636 0x10745b7431b8036 0x32743e1813f031a)) (q (w 0x20246258219041a 0xc6c4488dd9120a 0x98403f838106f6 0xc6e00d82c3073e) (w 0x36ea20ec5631331 0x361c2358d710aea 0x64470146318cf6 0x5a234cc0f90a5a))) (q (q (w 0x23475886e388a6 0x18ac0b98ea90322 0xc0417982ff13ae 0x18c2397c54906f2) (w 0x19ec4c6872f13e6 0x3041cf826100fe 0x1cbe18d82c30036 0x18c23b4c19115fd)) (q (w 0x241c2b18999018e 0xc6c39788770ca2 0x1fc1cf82610586 0x167c47040c78036) (w 0x172c235839b17be 0x173c35b8a528587 0x1154184431b8cf6 0x25043a685590d6f))))) (q (q (q (q (w 0x11540b4472f9b8e 0x1cbc3db87fd111e 0x6244c6854914a2 0x6c416180c1011a) (w 0x6c03f80c7035a 0x4c26a8cb08587 0x238423585750cea 0x1ff2397c37b06fe)) (q (w 0x253e6e388179452 0x2340d681890411 0x31c0d88d6b0182 0x826161898d0036) (w 0xd72161c13f1c99 0xe6c60289cd8446 0x10741c5439b9122 0x241c13882870636))) (q (q (w 0xd741ad82cd03ce 0x230441988ff0736 0x17ea0f3c89110ee 0x16f467e839b8b26) (w 0x88c0f283cb0b72 0x9bc1388b6f07f2 0x241449a8c9d16f6 0x273c52686e503ce)) (q (w 0x91c09f86c10d8a 0x82444888090f86 0x6240d681b1011a 0x30403f867b018e) (w 0x97460240c78036 0x11ac0d8839d1b0e 0xd241a585cb039a 0x79e1be8936839b)))) (q (q (q (w 0x5cc2a481911451 0x110c39986c9131a 0x11241fc8209811a 0x79c533809f14a6) (w 0x79c1c5439d8cf6 0x22720f3c3490636 0x79a20ec86b0c9a 0x31c0e680c1073a)) (q (w 0x35920e6c01b00fe 0x7341598d87057e 0x31c1a4834b0cf6 0x736506801b00fe) (w 0x2ac213804908c9 0x373439741e78162 0xfb467e42bf86fe 0xcc0158035016a))) (q (q (w 0x294c0f380670132 0x6c415f863104ca 0xd241a5807f0cf6 0x79e00d80c7039a) (w 0x16ec39c82c3002d 0x24009800f06c6 0x361c6b285751b76 0x1fa00bc67b1976)) (q (w 0x31c1a4834b057e 0x35ac10442bf8036 0xdf452983f9141a 0x826060867b0c62) (w 0x822161c5491d51 0xd2c03f81e7057e 0x6c06381cd0692 0x31e00d80c70732)))))) (q (q (q (q (q (w 0xfec2dd85090e61 0x361c1b58dbb0f26 0x312c1b383691aae 0x73633d81b1057a) (w 0x167c0b484490c19 0x23433d81731d52 0xd9c53e81891d5e 0xda41cf805106d6)) (q (w 0x28341b6867b1aae 0x355c1b483fa80a3 0xd2c1a48eaf0cf6 0x31a028c36b00a2) (w 0xfea0f3c01b06da 0x8266c3867b1aa2 0x2efc15fc95b1829 0xc2c1048549105a))) (q (q (w 0xd261b38c511bb2 0x5cc75486b702d1 0xdac0f38348873b 0x14415c82b3011a) (w 0x30403f80c7039a 0x35446dd40518036 0x7366c3867b00b6 0x20b20f3c19b0f89)) (q (w 0x1a6440543498ca6 0x15246dd882d1226 0x376442582091ae2 0xd9c1b48c511b0e) (w 0x1fc1b5867b06da 0x144063801b0182 0xfb60d88c4a80a3 0x2341b5830b0739)))) (q (q (q (w 0x3040288a0d07da 0x14675780c70036 0x19ec6ab831b1601 0x361c0d08792818f) (w 0xbcc06382610343 0xe764cc80f28637 0xe761ce856301e5 0x31a15fc2bf0309)) (q (w 0x168418d8d7b073a 0x6c03f8051068a 0xde40f3838c818f 0x23452183450616) (w 0x19ec52983450b42 0xe360c6880883cf 0x37643e18e0d06f2 0x294c063828703ce))) (q (q (w 0x3f40f281c1081a 0xc745b6854b01ce 0x168418d8d7b063e 0x3041a2867b0a4a) (w 0x31e00d807f00a2 0x238423585751601 0x16f46b341e786f6 0x255c3bd85fd00fa)) (q (w 0x203c046845304e2 0x383414380c10322 0x39c14380c100fe 0x9c44bf818680fb) (w 0x2244404808d027e 0x79418f80e700fa 0x18c41bc804305e6 0x1fc028834503ce))))) (q (q (q (q (w 0xa1c06080c70036 0xbcc0d0407d84c2 0x1fc130807d1af6 0x1f600d8051068a) (w 0x21620c3c37f03cd 0xbcc18f80e7057e 0x2340d68189068a 0x7020d0c0c10362)) (q (w 0xc7c18e8b6d01fa 0xc8c6e18c6683cf 0x1edc09f87ae857f 0x209a18dcca30526) (w 0x346c221439d811a 0xafc0f2839d0636 0x3a541fc83ad03ce 0x18c4133825d14a6))) (q (q (w 0x31c33d8d6b0342 0x6c404681ad0312 0x61c060807d073e 0x1fc02883450a96) (w 0x79467e41a18036 0xf2c2ff82710b26 0x1b145b78a4d0dca 0x24d464e8247027e)) (q (w 0x224448287c31012 0x6b40c480c70342 0x1f41cf81b1011a 0x6c03f8051068a) (w 0x35ac5a941a18182 0x79e0d8808d0312 0x24143e18a3f16f5 0xdfc1fc8a5103ce)))) (q (q (q (w 0x35ec179801714a6 0x6b40d881a10a92 0x31c03e839f0312 0x14406083450cf6) (w 0x223200bc01b00fe 0x360c5a3407d964e 0x78c10483c10ae6 0xd9c1b48b011b0e)) (q (w 0x1fc00b836b0cf6 0x5e00d8051068a 0x14400b8bd30a95 0x6861738d2c818f) (w 0x79e1d6840d03a1 0x7d40f981d90341 0x14406383450a92 0x31e00b801b00fe))) (q (q (w 0xd1415c811f073d 0x3a5421c806e823f 0xee40e881630486 0x75c33d836d023e) (w 0x29245e9854b03ce 0x25406381f3068a 0x1fc028801707da 0xdec58040178036)) (q (w 0x39c3b4401b86fe 0x6740cb87dc80a3 0x1f9402a87da80ff 0x21fc3268928812b) (w 0x3c0048830818f 0x2b3c409411f8026 0x192c71d41a191f6 0x6443e841e79312))))))))) (q (q (q (q (q (q (q (q (w 0x244c20f4209832e 0x35742298af8848f 0xe7632587f2857f 0xafc1dcc64b1251) (w 0x114c09f8afa883f 0x1f443f787db011a 0x5c26d841f0873 0x1f469f441f84d6)) (q (w 0x5c26d841f11ce 0x89c4fd441f84d6 0x5c1ce808d1aba 0x167c306450984d6) (w 0x168615c867b0a4b 0x14242fdc07d1a79 0x1d6436486bb108a 0xae42d084490ab6))) (q (q (w 0x9ac00b84db083e 0x89c6ae441f86da 0x32ec3f5808d1b6e 0xdec20f8e3b030e) (w 0x9ac00b836d06fe 0x7940738e0c830f 0xd0c0f3441f863e 0xffc4224187830e)) (q (w 0x156c3ac86c9118a 0x14264f58453193e 0x20c2318c45312f9 0x2340e6875b1c7e) (w 0xd8c009800f0012 0x3a7419f834306fe 0x1b8a34cc1870a92 0xae429246b7811a)))) (q (q (q (w 0x156c224845312fa 0x253c4a0874d0aae 0x6c1b6867b011a 0x61c2a48e9d0d32) (w 0x3a2427287ec8a4b 0x252c15c860b0bce 0x38fc0b4844908a6 0x14946758ced011a)) (q (w 0x5c33d86990036 0x61c2a48e9d04d6 0x61e04685088037 0x9ac00b82090035) (w 0x23ac15f89288037 0x20b215fc4db0fe6 0x14966ba85098c96 0x1a663db80550f81))) (q (q (w 0x9c42cb81b9192d 0x23da2cbc2930bfe 0x227235dc89900aa 0x47a371c8fb029e) (w 0x139444e411f91e6 0x33b404a80550e5f 0x1fb427289228e63 0x1b241ea82708ed3)) (q (w 0x13943d643d58dd2 0x155c2ac84550f9a 0x6e1c0801a9063 0x45e36486a7022d) (w 0x229c4c28375110d 0x1b246ae88a50a92 0x5c1a948458eb2 0x39c5378886929f))))) (q (q (q (q (w 0x19240c289851166 0x2a8a4bfc7590d92 0x27ae33d844908a6 0x35744f9c5491149) (w 0x1d644bf86c9114e 0x22d427289eb0ab6 0x1f7410a820f043a 0x25fe135801700fe)) (q (w 0x22d2505c985110d 0x21142ad8a2989ca 0x1fc04687dd0e7a 0x292613580170036) (w 0x15241b78a0b114d 0x26ba505cd5d114a 0x22942a488a7130a 0x27aa4d7c6c91aba))) (q (q (w 0x22c43dc82bb0b3e 0x1fc2ad845308aa 0x26bc3ac8a29002e 0x19a45248383198e) (w 0x6c03f808d0fba 0x27ca4d7c26b002e 0x27ce2ad88a709b2 0x1f7439e8169108a)) (q (w 0x1cf6135801700fe 0x1a6e6ae8c590d35 0xfc4438a2f115d 0x114c28b83711162) (w 0x1b044e7855b0aae 0x1ffc34d89410e9a 0x1f74046807f135e 0x28a400d826b002e)))) (q (q (q (w 0x9ac00b801b0fba 0x27ac10f805c807f 0x115445887b90576 0x17633d844908a6) (w 0x331c02e816913e5 0x1a6c4a0874d007e 0x26bc3ff81b50e7a 0x6c3ee808d00fe)) (q (w 0x1efa00dc26b002e 0x2af446e403f8c96 0x1a6e6b5855a80bb 0x1eba39ec7c50d39) (w 0x67e0cf87d1034a 0x696607825f0aa5 0x21163fa84e51261 0x26be3ac86c900a9))) (q (q (w 0x26bc40bc08d102d 0x26be3ac86c909e2 0x19c43d486c90e61 0x1cbc3ed49eb89e2) (w 0x11244d8894a8e5f 0x20c42ac8b090b7a 0x5c33d89af13d6 0x9ac00b884504d6)) (q (w 0x1fca4d8c4f114a2 0x1d64364864b1aba 0x136c2a48cec93d7 0x23142a485fa93e7) (w 0x152454488ec8bf7 0x1b242fd4a2f94a2 0x17ee51785570eb2 0x9ac00b89f313d6)))))) (q (q (q (q (q (w 0x28be296881293d7 0x155c255864b13ca 0x1d6404683d49493 0x155c28e8d4487ab) (w 0x2a261ea8a678ab6 0x21141ea851d1061 0xf5613580171512 0x26c667289b10aad)) (q (w 0x299c418851d1089 0x28be517893094cf 0x1fac2a48d5d1059 0x29242fd4a89823e) (w 0x26c4135801713e6 0x17ec4d789ea8bf7 0x2a224d7c3790bf7 0x11ac6db8227130a))) (q (q (w 0x361c65d8575011a 0x17ea113c26b1602 0x5c4d7822706fa 0x26cc48b422784d6) (w 0x246c560852d09ca 0x1fac6c385771016 0xdac1b48b011096 0x9ac00b822706ce)) (q (w 0x47c2a48508844f 0x1426566805488d7 0x139423589af8a3a 0x212c3f58cbb1aea) (w 0x17ec135801706fa 0x17ee3248e9088d7 0xda46c38d751afa 0x89e113833f08d6)))) (q (q (q (w 0xde41be81970fd5 0x9ac00b82270412 0x27c40f489e0844f 0x11ae3ac874f0d92) (w 0x156c22485a1044d 0x1686135801713e6 0xadc4d8c1af073d 0x26cc2d0869a9367)) (q (w 0x5c4f982270686 0x39c3b945a184d6 0x16843ac86c9030a 0x16861138343011a) (w 0x222444e8c1f039d 0x60c4c280eb103e 0x19c412b856f030a 0x27c44f080950a3a))) (q (q (w 0x1d643a7846b0d92 0x168427883d514ce 0x80c1358017011a 0x89c1a189b306d6) (w 0x73e0468c58812b 0x36040794257902a 0x2541c583430a92 0xf5611381d703b2)) (q (w 0x156442284491719 0x25044f8874d0aae 0x23e2235c67b0d82 0x34f45cb813919c2) (w 0x10922d0c8fb11fa 0x216c07381a1159e 0x16f426182130646 0x27c41a1866f0ce2))))) (q (q (q (q (w 0x95c52885570e9e 0x155c3a789f10b42 0x7641c583430cf6 0x89c15c846b03ae) (w 0x5c04a83d514a2 0x73c67541a184d6 0xae423581a113e6 0x2944113826b002e)) (q (w 0x252a0d0c09507aa 0x73e2ab855908a6 0x204c18f82db0849 0x2340c28c5901ce) (w 0x27c42d082570cde 0x73c3ac874f0d92 0x5c1ea8a510342 0x2541c5834304d6))) (q (q (w 0x25611381d703b2 0x6860cd81970f59 0x25412bc2091366 0x9ac00b82270686) (w 0x89e1a189c0812b 0x23921eac64b1009 0x27ec02e880518aa 0x37ca02ec9a30c96)) (q (w 0xee4473442591c6 0x11ae2b188968773 0x662a48bf30031 0x1d342ab851d114e) (w 0x1f740468a0b1282 0x6c04a807f116e 0x1f74514826b002e 0x9ac00b801b012a)))) (q (q (q (w 0x1d3c73189ea8987 0x139432485571166 0x14b400f82c7116a 0x1f7445b84c30ffe) (w 0x221c45588a11046 0x5c00d809500fe 0x26bc45344c384d6 0x1fc44388b70032)) (q (w 0x1ee200cc26b002e 0x112422a88b1013e 0x304c2ac8b09115e 0x1b044a08a210e9a) (w 0x229c0a7851d00aa 0x6426c88a50a92 0x1fc45b88870fba 0x331a00cc26b002e))) (q (q (w 0x6c04a80190986 0xffc0d288ae8033 0xdbc3ff44c387f2 0x2b346ae45a18a5a) (w 0x1f742a488a509b2 0x1a6e135801700fe 0x1dce5058c590ffd 0x25043a68a290aad)) (q (w 0x229c0468773135f 0x1f7445b85a10d36 0x5c00d809500fe 0xdcc3ff45a184d6) (w 0x270645b852d0ee7 0x9bc139820503d5 0x1b2462c8772840b 0x270445385570eb2))))))) (q (q (q (q (q (q (w 0x254135801700fe 0x1d0460947738036 0x169a505c18313d7 0x156458488b104ce) (w 0x1c7c22584428b4f 0x3ac0a6868b1472 0x286c0c281830172 0x169c3ac874d0d92)) (q (w 0x2343b984df09c6 0x331c4e0869b114e 0x5c3ee807f0b42 0x22ac450882304d6) (w 0x6600c801b012a 0x168600d809517e5 0x229c28e89af00a9 0x1fc2d088a50a92))) (q (q (w 0x9ac00b87dd116e 0x169e00d8095110e 0x155c3ac86c90845 0x22dc453851d115a) (w 0x1524046897f1452 0x1f7403f85a1114a 0x9ac00b801b012a 0x662d3801903ae)) (q (w 0x12ac3258839057d 0x246c3c9401b8222 0x6e0cb801a812b 0xafe1be8379023d) (w 0x108e1c780191071 0x16860468d6b12e1 0x6e1c780190035 0x2dfa2d3c03114dd)))) (q (q (q (w 0xae42d0469b83b2 0x6459e4773856e 0x256c0e74823871e 0x142c09c85170302) (w 0x26be7188d5492ff 0x239447385bf08a6 0x160c31649c191da 0xc8c2c384ce9453)) (q (w 0x28a6514831c9493 0x151a4bfc97f0a29 0x13442d081af093e 0xf3c2c08ac89513) (w 0x1ac5738a891266 0x319c55b897f0812 0x24e451482d30f26 0x1d245208a4901ce))) (q (q (w 0x6433e89c108f6 0x38040e74a89871e 0x2cba552c5171547 0x208c5444abd892e) (w 0x4440cb801b1072 0x26ba564c38f0032 0x2cf422988e50b7e 0x24ca4d7c8ed11ce)) (q (w 0x18ac2c089970942 0x13ba566c47b1996 0x13241e78581092e 0x2b34567c315099e) (w 0x20e433e89af08f6 0xf0c2528ae6935f 0x26bc5644997932e 0x65c088838f0032))))) (q (q (q (q (w 0x39641cf49af8036 0x25e46aa82870526 0x114c41188e50b7e 0x23b444688e7011a) (w 0x26bc41c8343032e 0x2b261c780190036 0x319c0358aa50a1d 0x28a4073897f1272)) (q (w 0xd0c33e87491492 0x2b241c7801908f6 0xe3c00c89af1072 0x25e24d7c1970222) (w 0x2a96041845f0526 0xe2a12cc1af04b1 0x239a564c1d703b2 0x304c58488e5166e))) (q (q (w 0x1b044a08a210e9a 0x22340a7851d00aa 0x2312569c8dd11da 0x1d643648817129a) (w 0xac413280ae95eb 0x2c7e1be81b284cb 0x2bd65288af5039d 0x9c434c82930d75)) (q (w 0x1a663ac86e90d92 0x299c3d98ced19f1 0x2c5c4d146bb9062 0x1b044a089cf0e9a) (w 0x53c58249a394a2 0x268c3988817118a 0x23160cb811114a2 0xc742c189951a3d)))) (q (q (q (w 0x53c2728b04932b 0x32ec04a89a38a3a 0xdf40cb811f1096 0x11a4462899505a6) (w 0x6433e89af1046 0x268c6ba4a67871e 0x65c08f884b1976 0x27864f088fc9347)) (q (w 0x299c19f837d1345 0x26bc4118469118a 0x1e4c1be8af4918b 0x292451480e705a6) (w 0x65c00d8ad30222 0x17a44628a41135e 0x268e1c780190cfa 0x299e19f87931b7d))) (q (q (w 0x160432384a1098d 0xcfc5678ccb0c56 0x2b4c33e81111346 0x644d781970036) (w 0x1aea462c8c5071e 0x11124aec08d12ba 0x133a4d1c08d1ad6 0x2c7c5d44acf8b0a)) (q (w 0x25744d98af495a7 0x39c1c780191072 0x25761a181f50646 0x26c615b89b11591) (w 0x1a6604686990d75 0x65c088895d1189 0x53c47e48c5935e 0x2a943e6495d913e)))))) (q (q (q (q (q (w 0x2114272894b1246 0xde46af49af8e5e 0x10bc29f49b386fa 0x2bd60a787b69593) (w 0x2cea58bc3c309dd 0xda46c34b1f83ea 0x2c9e16d83671a3e 0x2cde0838109038d)) (q (w 0x2c7e16d8b1f164d 0xde40d948c5918a 0x2344ba4b3b9752 0x1d6e410875b0452) (w 0x249448f883d1019 0x14b409f87029043 0x2b542048ad0907b 0x2cfe2fd8d7495a3))) (q (q (w 0xdf42974b4786fa 0x355c1cf81b30a5f 0x6ce0468a43050e 0x24ba521ca3b1245) (w 0x139432485570d3e 0x25044e7874d1486 0x6cc2d88d3b0d82 0x44407981070eb6)) (q (w 0x17a446280e7032e 0x249a0d9c03703ca 0x290c2ad864908a6 0x1b044a089cf0e9a) (w 0x192448b45b19a76 0x273c51d469f9236 0x34ec2d886c109ca 0x41c34f89b31042)))) (q (q (q (w 0x39c00d81971382 0xc740d98037118a 0x2bdc30541b39046 0x36c1598449097a) (w 0x39c08e8b3f0ab6 0x1d342ab85170c86 0x34ec36189410d62 0x290a06dc0e7032e)) (q (w 0x2341be818513a2 0x15cc06d84e51ae6 0x17a451a88190b22 0x159407381971892) (w 0xc9c462882301e6 0x36e0d98317067e 0x16c2321c111135d 0xdf451745b1968e))) (q (q (w 0x252c48d8d731c06 0x65c08885b109ca 0x208c0d9833f01b6 0xb8a06dc0e7118a) (w 0x36c06783190086 0x11543e540db918a 0x35ac50f86ba8367 0x7c40945b1811a)) (q (w 0x235442389191262 0x1194132475b913a 0x13bc1e383c30f26 0x133c2648aed079e) (w 0xb8c00680d70132 0x19244934099863e 0x119619f8d4c84cb 0x155c6738265145d))))) (q (q (q (q (w 0x28bc02988129043 0x227446a88471262 0x23464f49af832e 0x268c06b8bb89367) (w 0x9ac18f8b3b05c6 0xc9406b86f093a3 0x165c4394a1f94ba 0x29dc02b84d30746)) (q (w 0x287c0f282731346 0x274419f8b3f03be 0x286c52681830272 0x1d343a986e90d92) (w 0x156c07480eb0eb2 0x190c0468d6b0b42 0x3cc1c78019060a 0x36c211826b1046))) (q (q (w 0x165e0888197118a 0xc8c0ff84650131 0x9ac079838f0032 0x44446280db0846) (w 0xc940698a1e88cb 0x14b4029464394ba 0x226c421892f1022 0x65c4d7864911a2)) (q (w 0x20842728a2e80a7 0x2cfc1be8053039e 0x65c04d8465067e 0x14e21188c50222) (w 0x297419280d7099d 0x1a642d881e50796 0x6407980530b2e 0x65c46280db071e)))) (q (q (q (w 0x24a2029c4230222 0x24c43e68923154a 0x8a449240db913a 0x7fc5014465913e) (w 0xd0c34d459794ba 0x14e46280530b63 0x1a66046845312e1 0xda46c4482191ce)) (q (w 0xc741b48d5e90e7 0x268e34f836710e6 0x26be19f8369167d 0x208408481071346) (w 0x108c0cb801b01ce 0x21ca4d1c8c500a6 0x268c4d7831f0d3e 0x162234fc8c500a6))) (q (q (w 0x99449449a38ae6 0x26be324892884cb 0x2746073869904c9 0xd0c0ed81d71b4a) (w 0x65c029869f0846 0x1154678469f918a 0x1fe428848c58e9a 0x1b1467689c7137e)) (q (w 0x61428b851d145e 0x23442283551c06 0x11f4501451188a6 0x14743428ced009e) (w 0x1d340c181cf0a5a 0x11143998a1b0d92 0x3ac26484cd0796 0x114c28880e701d2)))))))) (q (q (q (q (q (w 0x211c4948a61011a 0x6442284db11aa 0xd540cb8111071e 0x1a7c27284d100a6) (w 0x362a029c4230036 0x144600781e30012 0x25fc287806b18cd 0x39c4ef847b1452)) (q (w 0x156c28b86310212 0x34ec4a0874d0aae 0x19f407388210702 0x2922318c38f0032) (w 0x19f471d868588f6 0x26ca34fc32303ea 0x239446e87f987fe 0xdfc3c9484591ce))) (q (q (w 0x153c27783c111bb 0x160c34f8845099a 0xc8c16981f50b0e 0x2cf433e8631063e) (w 0x2ba318c38f0032 0x19c62d83f31bfa 0x18ac158807700d6 0x361c4bf8ad1098e)) (q (w 0xec42b88581166e 0x39c33e8c6b08f6 0xe041bf8dd687e7 0x1d342ab851713c6) (w 0x16841f98d3b1282 0x6407383151042 0x18c41a1833f071e 0x1ba436d820487e7)))) (q (q (q (w 0x156c20187590d12 0x8a404684531366 0x223447280e901d6 0x20ac45c88e71042) (w 0x153c2774205832e 0x132426783e50b02 0x16861bf800e8807 0x100c23d8381030d)) (q (w 0xc1459e83f3040a 0x108c00d81970222 0x14c1c780190cfa 0x23ec35b8812830f) (w 0xf9427743f39252 0x2f22318c4c9099e 0x27e438d89bf07fa 0x61432a86d30d8a))) (q (q (w 0x39c4ce832287fb 0x248c046845307fa 0x252c26d88d51232 0x2cf4268860f060a) (w 0x27e232ac38f0032 0x19fc23a83cf082e 0x3a40758403099a 0x74c1fe804f01ce)) (q (w 0x29845e7808d08a6 0x211c48c89231aea 0x136c48d88d711aa 0x195419f83431296) (w 0x65c0888305167a 0xe3c00c867d0c1e 0x139427184df09a2 0x108c029801b030e))))) (q (q (q (w 0x108c0cb89d0830f 0x26456943fd830e 0x18c41e3837b0f26 0xc8c0ff831f0d36) (w 0x35c1bd82e28133 0x444135831f0132 0x2cf410283fd030e 0x108c1c7801900a6)) (q (w 0x36da04cc3050036 0x105e08f82470ff2 0x19561c780190cf9 0x267427783c10b41) (w 0x11f42398a5d0b2e 0x190a2cbc38f0032 0x133c3188587078e 0x161e1c780190b2e))) (q (q (w 0x161c20bc37f082d 0x26419f83430caa 0x65c0888305040a 0x2cf40c384230036) (w 0xff41c7801900a6 0x26634d89888037 0x21a4398420589ca 0x2e6a1fec08d19da)) (q (w 0xd0c4c44587879e 0x14c00d84e5040a 0x33bc447401b830e 0x14c1b6801a830f) (w 0x14e6a187008037 0x178a102c6570cd9 0x75c15c85978b3e 0xb43)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,14966702233),(12,1004403328727646255),(13,869295339906392089),(14,1017936125694886031),(15,2535548817783202240660741470552093),(16,117660630597718),(29,36890458415875637913166207553096564880),(31,117657408839696),(33,12282405030),(40,1288112513065902109),(41,11622011769722658619421),(42,1288079525166833696),(45,8670987650769452613770),(46,94909310897877265279057967),(56,9335137991416534663313),(62,963872585308356635),(63,105563317608481),(74,810746350761476216),(75,8781713157805590659276),(76,76473487184053965736566904),(79,8892389112049942503569),(82,941344690694856838),(95,13355929156955450859567),(96,1425454),(98,127242468005662085500534803),(99,16107618416),(109,623994323982922511499293106223),(121,1982678),(123,8892402629997260775591),(128,122108185952827929656680482),(139,1072082975572320985731284738062),(143,981883686357368922),(144,256735418551492640),(145,794777152332065934835735330830),(148,70124486732194071539032209),(149,999917878962176201),(157,1094492919233421465),(158,66196547657538609962229900),(161,73146875104243433854066857),(163,62870046285209169762017416),(165,102266796187706),(180,3579078221848356560910),(181,107214867234971),(185,12215091228),(195,981886983817895994),(207,702645114417979425),(208,83572548182049),(210,1094505567106973869),(217,1089950282312065105),(222,1085498365570318481),(223,23757406307),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(230,71032620132100024831377546),(231,12987588775371487281184),(232,873791246241448070),(233,873793445264703622),(234,873797843311214726),(241,107214464712872),(243,139102583791784),(244,1711436585662947419),(245,1324087979945549830),(247,8781442908838773792903),(249,100616656593031),(256,819750800968704134),(258,1711436585998581865),(259,132506990420137),(260,85772108308513),(274,6491118844266153468700924303376398),(275,1085473625350676640),(278,15385679000909204119611),(279,10994736881380184383498),(284,9335124487216131694765),(290,837765199746654346),(291,1080962878159519856),(292,1053937981860438159),(293,1053944578930204810),(294,1053944579064422538),(298,25942769225122153660684405521057138665577108447258),(299,7121271967702256984097),(300,7896075760540889260118),(306,16242311280),(308,8744693534779314937998),(310,111234162421339913628229664),(318,833262149740863630),(351,981890832914423898),(353,122609976393818),(357,76473450488747293545136322),(358,1414193508872806426),(359,36272091640008663909163026),(368,837769598330101906),(369,1089973376486105234),(371,73450914515723742782759046),(372,8855301942176215605295),(373,124259780731049),(374,7017998479299053705291418459914246),(375,15643361422852357505044),(387,128657490968651),(388,12214992912),(389,85771571437601),(397,72542412068313880431288347),(409,105563317280823),(412,7896048731247281938518),(420,963869287847886903),(423,105565532897432),(424,15973810371),(427,55617266144289887205113992),(433,8412526040113757782044),(454,85768349687825),(461,13577853039093062697008),(462,10201260056),(473,8966180598542350631106),(474,14794739153262386675778),(476,16107880560),(486,1468220762355195910),(490,117658214146076),(495,37783101309056310873284640),(496,132506990543049),(499,1094502817254269129),(500,1080963972637270070),(502,106114214731921),(505,72543592659921406924283936),(509,68916815340722098231640220),(510,4422025853233807499368543228911648),(513,626471110940487592383356272790),(514,3948017612971300962330),(519,128657491853515),(520,119860794843274),(521,128656552321162),(522,128657491845258),(523,344405636910486919950053902866733395730464),(526,12483739706),(527,55617340012336465846853664),(528,2515288693821595332952751874785324),(529,1085473625350086703),(530,9298185932832245088370),(533,1071985919098724522),(540,4868238865724730275276093821026328),(542,3947868970543292301326),(544,1504261105521393734),(556,9298212975316300472413),(557,481938492549734414),(558,436896997979717646),(560,5111711971772808855189187672096916),(562,9298212957725321977899),(565,1094499516503900218),(566,1089937086628946003),(568,12470512451469814947858),(571,999917329071677587),(577,9003105606939157643476),(578,599233709365916789913845137612),(579,1089990970819895442),(583,9003105606937009922230),(584,1585388571379499040),(586,37782510941179011878092822),(587,133605831155925),(589,133605831123122),(593,9664618512),(599,8781438404139701903502),(600,7158165463545855164550),(606,73752592532275843088703636),(609,73451025056554050428428352),(617,1053944579064004651),(618,9003105606937009897652),(621,14362542169),(627,4516311994377647635237340834997019526157156358),(630,1085496717980950733),(636,240188176272891670371462545434),(644,29319845736440268606267424),(648,1026919682631073959),(657,981870489063325789),(658,117659825176744),(660,233659576221710),(661,123314123386407213708361757),(663,1026926829188128907),(665,1071985919098462378),(673,138553297944732),(674,12987016787981636993041),(679,1139544311555875029),(680,114852565058373787260166177),(681,133606502392010),(687,1026926830194925743),(688,23757471843),(690,16242262243),(691,58035339130936131205513280),(692,68915671624575129729958038),(700,15638225118),(707,999917878962102295),(714,8966117539901095764115),(715,76171219038350531997565097),(716,7627077364375599745621268613234728),(717,1621361843598065704),(720,9298244511517399064745),(721,131957033337000),(723,8965959893569615552647),(725,72544220164515873135370411),(726,32644945066125572801159182),(728,1089977225179488425),(736,118477903405421912725274630),(737,1441253597462929440),(738,4612231007314721120288),(739,4929214864178786508055403566620806),(740,1982551),(750,1135039063399416012),(751,1135039063399415980),(752,1441205211435040793),(753,76171219038350535755694252),(754,7932973744041330139274),(755,1139543212648169648),(763,8855509136348458303630),(765,1089970077414260857),(776,172627285327901),(792,8191322759209252225174),(794,1071984267952054441),(796,8855301948225745174700),(797,13724936103172250435636),(802,134706416484532),(803,138554908508340),(813,4612231007314788229152),(817,7708187196958688130282974519984208),(818,1020099166546597742856454406176),(819,544988887400325145),(821,96768768688297),(831,14351864145614343323654),(832,1860046026913366058),(833,14499438098204019736582),(834,601711100601757562949447639190),(835,117269494144196338226946082),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,3023169),(841,1932144301874741280),(842,3547451),(843,4612194984015327617106),(844,4169401058203879604246),(845,1089973376754573481),(846,8412526040113757683728),(848,3350797),(849,3481873),(850,864776896872185889),(851,3547409),(852,14499591230488700059682),(853,10293733599277256081474),(854,11585037213481465954351),(856,3449113),(857,7084252339178893434944),(860,3416349),(861,106394770266968808303108128),(862,3547421),(863,3023135),(867,3514655),(868,3547423),(869,14647165183078376472610),(870,14794739135668052885538),(871,14499591248083033849922),(872,1801505829296980022),(873,1819520227806462006),(874,37782510927659966457446429),(875,7121262966551994310710),(878,1135026960918650973),(879,3186987),(880,2398292928205697581070),(881,119859250659355),(882,3481903),(884,3547439),(887,36269877760486248263516184),(888,8412701704141543784598),(889,837769598330101899),(890,3187043),(891,117660630065216),(893,3383611),(894,1026919682966642856),(897,37783101309053561691562010),(898,80273610948675),(902,14362869824),(904,3547457),(905,3187015),(906,1049464069583937707),(907,3219811),(908,1139543212648366288),(910,14942313105852063088706),(911,15052993570294320398402),(912,133606435258566),(914,1089951383434608754),(915,212947450041573385342862573574),(916,176482018394126),(917,3023183),(919,837753100084912186),(922,282280555275775397087943393298),(924,1080944184179867760),(926,810742502202146832),(927,2842945),(928,2842911),(930,3514715),(932,999917328870596743),(933,1558304301452582941),(936,1139544311555596466),(938,34155991763778153507848224),(939,80273610948728),(941,76169189527144577037123616),(942,2007261),(943,1139544311555612853),(944,8191327264457341984921),(945,65288783476248604570755208),(948,1053925882802741337),(949,267427390867211961919565250574),(950,32342381650910975959195695),(953,477898356367111127911392083990),(954,12987070831177367158816),(955,76473229078276062605328557),(956,53332219740177),(958,71939720181062681064751242),(959,98832748210268439733944326),(960,1491059),(961,4612208489316651565088),(963,3416435),(965,297140974714950986839901093940),(966,4868293345967603203088656224075916),(967,229252134223898),(968,4612203982417885093917),(969,1026919683100868776),(970,1558304301049856026),(971,3449209),(972,8892402621749313249456),(973,3948017612971300880406),(974,8633918497494601515146),(976,1715933586945441880),(977,1053958323832209555),(979,14351864157160289263626),(981,8670960626972128403595),(984,190767415115790),(985,9298140877039728304144),(990,3948017612969488891921),(1002,684627416971264024),(1003,534855084556336815274632355976),(1008,106115020226720),(1013,810742502202212376),(1019,133605831188693),(1020,34156102444244245569462304),(1035,708167595791297924824350187552),(1036,130857051955366),(1038,819735405792378934),(1041,1058452027585863727),(1042,864771402066083904),(1043,360328654267564046),(1044,333304857480085518),(1046,963869287847886934),(1048,12987192454206232166432),(1050,80273610948704),(1051,1288061931168702478),(1052,1974494),(1054,37783101309056310470631453),(1056,1292583126337929242),(1060,8855509137451392761927),(1061,1135006073687965820),(1063,238054401114138),(1066,16913440980),(1067,134702188167317),(1068,41875550098662934528169604320973938720),(1069,1094477526137757862),(1070,999917878961684615),(1071,3579082725447983906838),(1072,1099011914909573335),(1073,1135039612953690313),(1081,8412584595156257628328),(1097,481938492549881885),(1119,4169446095848414093329),(1122,1589823999741927438),(1123,1441218405574377497),(1125,1558314197728321565),(1134,9335079428127026733224),(1136,139103456207016),(1137,9298253513215471616168),(1177,1094495120471548102),(1178,783705507583754289),(1179,106115288629401),(1180,16913424579),(1181,1504264404458881094),(1182,8892402627796627103889),(1183,1026942225639678146),(1184,3383583),(1185,2629919),(1186,176473763954710),(1187,356564514415498574931662602287),(1188,157784281055264),(1189,131951596798041),(1190,1288079525166710806),(1191,8228112649719821746344),(1192,1292568830941724704),(1193,175934276116512),(1194,8412692696941886718105),(1195,3383599),(1196,1585320401054597185),(1197,2892063),(1198,1135026965348057115),(1199,2892091),(1200,7121276478999942758446),(1201,100617260703894),(1202,100615380738099),(1203,8855509137451392762054),(1204,8966117539901095993546),(1205,1026940026280878283),(1206,132506990543024),(1207,4787213233618450788608549353701516),(1208,3579064711049474392078),(1209,1058448728514674830),(1210,1734183115005916004366),(1211,8412710713539151020189),(1212,309519165923712734181814820878),(1213,11806425149669892284448),(1214,8855419025868775497821),(1216,8966090515553142907027),(1217,130857723322563),(1218,1288079525166710798),(1219,10551974509357860085774),(1221,1491031),(1222,1753270),(1223,11142315338119512449038),(1224,12886081569),(1225,8965991420966902775942),(1226,9298253519263054094514),(1227,76171366594282128980721849),(1228,16309305525),(1229,574470071142725062103885766746),(1230,999917878961823894),(1231,166578159304718),(1232,1288082823433101326),(1233,130857253486790),(1234,2398342468351354470426),(1235,3578961116714783621162),(1236,4612172460518826835997),(1237,1071984269831102639),(1238,292760366205812750),(1239,16107069552),(1240,9298028310144627318929),(1241,4169401058205691666464),(1242,963850593868234838),(1243,1292586425543950368),(1244,3514721),(1245,2892097),(1246,3579082725450198679584),(1247,3481935),(1248,5111761502069134452573106881609760),(1249,2951812344557387202574),(1250,3121473),(1252,3383643),(1253,2892123),(1254,172634801659930),(1255,3416379),(1257,3121499),(1258,76169447916704787734986908),(1259,67405547493827958780666004),(1260,1071957328440713386),(1261,194068164771872),(1262,1445681871819423758),(1263,122060556427459),(1264,86447494243346117275418638),(1266,16913186940),(1267,117660630564928),(1268,8781442908839042203787),(1269,1292591923102179354),(1270,100617260753046),(1271,9335079443522806939842),(1272,3416445),(1273,1004386286297628761),(1274,1753184),(1275,68915929865478613935382674),(1276,14315123807345938333762),(1277,14362820666),(1278,133606032556210),(1279,16309330098),(1280,8781492448434943303822),(1281,67102135172563114608607318),(1282,122060220686486),(1283,16241918016),(1284,12886392896),(1285,3948017612969488891918),(1286,1491040),(1287,133055269830720),(1288,233649375363110),(1289,133606502391978),(1290,2398292928205429145614),(1291,1071957328440713358),(1292,8892402606354472493198),(1293,3383631),(1294,3579064711052293046286),(1296,3416411),(1297,133606435078322),(1298,2744607),(1299,360326455244308494),(1300,8966194095594854080690),(1301,132504440135849),(1302,1876182),(1303,1134992876058189917),(1304,127556637876399),(1305,100617059385486),(1306,15973507238),(1307,2398328957551801188366),(1308,247615514018863101733507317766),(1309,11585393033590250233903),(1310,116560246309013),(1311,119857237196827),(1312,16309330130),(1314,114860939934234143506530336),(1315,100065759207481),(1316,72241509044732201184714902),(1317,596759038434531075377449156784),(1318,3481969),(1319,1139544862318362829),(1320,138553096110173),(1321,130857655943341),(1322,3383659),(1323,1414189110826229786),(1324,6494024117452704669832),(1325,2974017),(1327,105565532897453),(1328,999917878961954951),(1329,4612208486566060294176),(1330,65289669010057027776749704),(1331,623995230455957841328267952296),(1332,226503757856800),(1333,2398342472749937852442),(1334,1630433372470599754),(1335,1094477526070509718),(1336,7708108003859339623253832595152928),(1337,455616342022563348727372857480),(1338,238048629882912),(1339,8855491099955487432747),(1340,8855274904080005603375),(1341,83567246254135),(1342,564568062428469947000065065046),(1343,8966117539901095518355),(1344,1071985919098314891),(1345,8892402629995381784720),(1346,1071985919098216587),(1347,626471715551038917278355177638),(1348,188590986487507345717026570988696295418267364812513312),(1349,3481963),(1350,3948044625223216349210),(1351,139104060407989),(1352,130853629173902),(1353,1071952929991499918),(1354,12987588757779301236768),(1355,3984978645767281827866),(1356,3416427),(1357,8781438401940410212494),(1358,8412544060560386654375),(1359,914332989407846546),(1360,122060489121946),(1361,72541157423975902730256406),(1362,37783101309056310470631441),(1363,1099011913835569335),(1364,1711436585461702748),(1365,1094495120404332698),(1366,13577366650333239574576),(1367,999917328870465671),(1368,68916963067816319242567830),(1369,105565532823704),(1370,1094477526070542490),(1371,106115221528736),(1372,130855172120675),(1373,194067762135066),(1374,1135040711928520914),(1375,3579082729848245190688),(1376,1099011914909311159),(1377,3579064711052293357600),(1378,8966117539351138853014),(1379,968376736504135827),(1380,1135028616763703505),(1381,999917328870744214),(1382,76171292829822182743285938),(1383,8375821726793006899350),(1386,999919527894032538),(1387,1094498968359362743),(1388,27808651491856697866321945),(1389,2398342469449792233486),(1390,9298253504421391925426),(1391,12323497025503784206350),(1392,134156727967954),(1393,157783878352922),(1394,139104597278893),(1395,8634076146574324023500),(1396,4169401060405654667278),(1397,13356005721448725102666),(1399,1558304301117038621),(1400,3579064711049474424854),(1401,3948044635120968810538),(1402,837748701635239952),(1404,1292586425275514912),(1405,3579064711049474424846),(1406,1589821252104175642),(1407,1288061931168702486),(1408,8412544060560386654376),(1409,1562802403186245664),(1410,29319845736440270149648410),(1411,13577312604388260847663),(1412,1585329197751697440),(1413,1657386792527921249),(1414,61057026490673648194666635),(1415,1085498367919128657),(1416,2176941003770987462670),(1417,1085498367248097449),(1418,1585333595798052896),(1419,119310770569368),(1420,1094498968963268755),(1421,133606435135689),(1422,55616491349509745386070151),(1423,1135040709713682615),(1424,3579082729848245190685),(1425,194068164837408),(1426,999917878962176135),(1427,9298253493974487982248),(1428,8377184876975509462034030915182666),(1429,7160240300756409236597195838021706),(1430,109413756493959),(1431,1135040711928479954),(1432,1288059731944095769),(1433,1562802403186180128),(1434,1288077325875019802),(1435,1022435325195247754),(1436,824256049930616982),(1438,1925342),(1440,1071980968544755881),(1441,1067475172176052429),(1442,37783396483989137116569680),(1443,1089977224776712349),(1444,2974049),(1445,62870046267194771252543623),(1446,1558296054712582203),(1447,67103316043442197450244279),(1448,1508759207657734176),(1449,3579082725450802528270),(1450,3579082725450802528273),(1451,53332488568849),(1452,3579064711052024610830),(1453,1932097572362125344),(1454,8191340772507713495179),(1455,1139544312226996437),(1456,13577366650333239771233),(1457,71939757254709658328088714),(1460,157232310468625),(1461,173181470933084),(1464,1094507216374522057),(1465,126039482614154373628649498),(1466,134156726722611),(1467,601696894431942857068534497430),(1468,360328654267564049),(1469,508947441970790417),(1470,999917878961135687),(1472,8966117537150907105427),(1473,999917328870326407),(1474,157788308144220),(1475,34156139337730741036646417),(1476,564567761377705758646892470426),(1477,157240296472590),(1478,114856845266004371936616540),(1479,7342218522535402225678),(1481,157784281120800),(1482,292764764252356630),(1485,999917878962077719),(1486,71938244396500788295458962),(1488,995415378108162204),(1489,123616834470152191827386402),(1491,1657421977235554384),(1493,13577366650333239771216),(1495,9335151511563212128460),(1496,1288079525166710801),(1497,34155991687204313848217632),(1498,1558314196654506013),(1499,1139543762471190740),(1501,999917328870269063),(1502,34156102444244245569650720),(1504,1085498367248244934),(1505,100616656593046),(1506,1288112512663248928),(1507,9335079443521531822237),(1508,12323893262000872570952),(1509,1026942225639629000),(1510,1950108670390173718),(1511,8966117537701804040339),(1512,132506319511753),(1514,8966117539350199099539),(1515,1085498367919333575),(1516,1085498367919333552),(1517,1071980970558021767),(1518,102266796662930),(1520,1094477525197996179),(1521,1099011913835520147),(1522,1630397080533745738),(1523,133605830336563),(1524,4169450606599229603872),(1525,12987052816778589241376),(1526,1089990971155439762),(1527,8855509137451392901318),(1528,1139543762806735053),(1529,12885614656),(1530,190769227186202),(1532,2974031),(1533,12765561280206010277917),(1534,8966198612941329727686),(1535,116009685147786),(1536,1071980967940710535),(1537,1139544312159592629),(1541,227054520418318),(1542,37782510941179012280877088),(1543,1094505567106973866),(1544,8781519470032237764750),(1545,1558304301117038618),(1547,37783101309046965024325649),(1549,1441218405574549536),(1550,114859759342597481028821024),(1552,3579078226248617820189),(1553,1441187618443493401),(1554,122105197422654854925770786),(1555,102816485294234),(1556,819754099772031030),(1558,29319808829438021958082586),(1559,8781442908838572466311),(1560,436899197540065297),(1561,8892272008013733568687),(1562,1085463728873414798),(1563,29319845736440270015774779),(1564,133606435135701),(1565,8892402596458196713614),(1566,8892402629996925550791),(1567,8892402596457726746766),(1568,1071984269831037097),(1569,1630361895557619754),(1570,29319845736440270149992480),(1573,869287647553724561),(1574,869294794916208694),(1575,601707171482019217629267410998),(1577,1085498367919390893),(1580,1288079523354746894),(1583,67103352950434546278785162),(1584,114912589840528),(1585,8966144560948835467414),(1586,1135012671227568284),(1587,873796744135131270),(1588,8966135548799832473746),(1589,1094498968963571890),(1590,1094498968963571893),(1591,73450582456316567458594962),(1592,101167352111254),(1593,39549157744366023161490262293113553030),(1594,8892402627794479456427),(1595,8781668101465398689926),(1596,8043465016613079097377),(1597,71939425163776185630834822),(1599,8412683688093364576450),(1600,309519165923789295375412863002),(1602,1504251209648308238),(1604,138554573168844),(1606,130857051480199),(1607,999917878962102422),(1609,130873009199293903900368938),(1612,56220363783318729667117082),(1613,1657386792259026961),(1614,79172421288017),(1615,4169401058205691543566),(1616,968374537145409671),(1617,1080966175620202523),(1618,12987070831177165439005),(1619,19647110851798349490888718),(1621,1504264404458881038),(1622,9298240007917839073450),(1623,8929021365024385925136),(1625,71939498851661743459262606),(1626,564559297937638673671957897362),(1627,128655344099466),(1628,8781704123664945242278),(1629,837768498281513018),(1630,96768768688270),(1631,190770636734478),(1632,71939498793112749145948328),(1633,37783101309053013345042446),(1634,37783101309053011197304846),(1635,864790096045736000),(1636,824256600088977543),(1637,1135040711928258738),(1638,1085464278964977830),(1639,102816283992218),(1640,105565532872871),(1641,1071980970490773638),(1642,1094505567106941094),(1643,1094505567107219622),(1644,1071958427885191337),(1646,8634076146023963771018),(1647,71937949244090909535092874),(1649,1139539913509036205),(1651,1585329197751664672),(1652,14295900304),(1653,702645111263797276),(1654,981868288160776281),(1657,138548935098401),(1658,1504261105521393678),(1659,73146875099735434166681735),(1661,8670987648018593210506),(1663,1071953480082710663),(1664,8966104026349072146571),(1665,589326863472449989976341733542),(1666,1085496717980590253),(1667,8191345281055142944907),(1668,8670969634721742692491),(1669,1067475719515660461),(1670,589330187723269991831885406374),(1671,8781704123665549222057),(1672,65289410570967669760229521),(1673,226503757791264),(1674,132506722107568),(1675,8892357580805304238225),(1676,131957033476281),(1678,9298253512116161364118),(1679,1135040711928217778),(1681,1135035757280059467),(1682,869295345208991904),(1683,869295345141883040),(1684,134704335896755),(1685,1071953480082833547),(1687,15772401839),(1688,1071957328440713389),(1689,65289927187896921448718471),(1690,1071984816164249742),(1691,71939461899624601726845095),(1692,1818799),(1693,157233317150742),(1698,1134986279256858705),(1700,71939831077705953421156518),(1701,4929100957977402469016370397888576),(1703,8781708650907428405452),(1705,130857656164570),(1707,132507124932784),(1708,1000285777286411089550051131417),(1709,101167351849095),(1710,1288077325338148889),(1712,71938244396500787288752267),(1713,1080994767620604070),(1714,71939794188743396533059756),(1716,1099011915781652647),(1717,131951059804241),(1718,101167352135855),(1719,1094475876803190959),(1722,98967590600824),(1723,981870491076845706),(1724,71939498851665591682850984),(1725,968375087236792473),(1726,9298253512116429856951),(1727,1860045476083662862),(1728,1094477526137757865),(1729,15973703895),(1730,589328374592813002418279235718),(1731,124806650757288),(1732,8412557571359201657000),(1734,8966117539351138852999),(1735,123615100178949695544115210),(1736,8191345281055143190685),(1737,15975294716592322199572),(1738,68915671624569631903293594),(1739,3948017612969488916494),(1740,1044953322795352199),(1741,1932106369059192864),(1742,8781492450084345192587),(1743,1071952930192801931),(1745,968375087236792467),(1746,8412557571909225906326),(1749,8781672597917730701482),(1750,235850210787342),(1751,1094495120404078731),(1753,1288077326948761614),(1754,8966189605741135184006),(1755,1053941280395296874),(1756,824254950418882710),(1757,1026919682631098536),(1762,119857236893723),(1763,10552519480646496944142),(1764,579421830598376856809151660046),(1765,119853948862539),(1767,8892375602898583011496),(1768,1139543212648317098),(1769,72846562092705195218010280),(1770,589315680244495226258423070778),(1772,98967590600800),(1774,1982646),(1775,133051108499480),(1776,942176),(1777,1982560),(1778,14630674522),(1779,837755298705260571),(1780,100953939833753197487767566),(1781,9663946777),(1782,27505239328232134907527182),(1784,16241336416),(1786,12483190842),(1787,1364644019581943840),(1788,133051376934940),(1789,16241623068),(1790,1094495120404390089),(1791,8966167083895043580058),(1793,4169401060402902859798),(1794,183623408468015),(1795,1071952930192834726),(1796,1441214007527989280),(1797,175926222970905),(1798,216198623187435542),(1799,2398328957002045374481),(1800,3394610777814538207258),(1801,122408351372412926619615298),(1802,1441218407722131481),(1805,123315045737123898500644930),(1806,8781708649257690808459),(1807,8781695138458473472194),(1808,8781474434036165386382),(1809,1585386372356243521),(1813,16241590296),(1814,117653516066849),(1815,1071952928111468587),(1817,1071953480082833423),(1818,16175055023),(1819,589330187723269991831885389990),(1822,1085498365570318473),(1824,32342160285446053204017169),(1825,508942494168465425),(1827,12765583798204147130397),(1828,172627285393437),(1832,3579082725447983906833),(1833,132506990485670),(1834,3984978655113130663962),(1837,950361788171845811),(1839,133056477839526),(1840,1292559484488859662),(1842,170157800778040553344717729201773397532706),(1844,11843904138756970209339),(1845,1558304301117038651),(1846,2434171432993476226266909538533430),(1847,1071985917487882413),(1848,1414189110826254383),(1849,8781523978580808564911),(1850,12987070839973862924320),(1851,1085496715094909101),(1852,1876083),(1853,68916815309192502525001883),(1854,9335137999663073198253),(1855,9335079424828491759755),(1859,8892357563211104788625),(1862,68915671624574030218207382),(1863,15369650290),(1864,1089970077414260850),(1865,292759817121169425),(1869,1080969470195408960),(1870,139103590629532),(1872,34155733486830477442932768),(1876,14631223386),(1877,1135026965079400541),(1878,16912924796),(1879,14967070902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576335 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x822321c14f06b5 0x20f43d746558702 0x195e2df8b870f6e 0xde434fc37d048d) (w 0x203c0298a568d6f 0x226448f86b71946 0xdf46db40539256 0x1b24028471b86f2)) (q (w 0x155c1638759063e 0x1c6c406852d003e 0x2494464883b121a 0x32043d74051912e) (w 0x195c149831b0f6e 0x20c149843c8637 0x227c40a87cf027e 0xde4104431b8636))) (q (q (w 0x257c1ae46578fd6 0x1cc628e814f0aae 0x2a24046845308b9 0x1cc43f288390fde) (w 0x1f6c3fa87ed0452 0xe3c00c8b3d0036 0x212c11487309043 0xde41be82bf1976)) (q (w 0xb1c73888168e63 0x1b2434a805d1af6 0x1cc452885570eb2 0x6459e882100a2) (w 0x2184516405d871e 0xdf46c387930aee 0x2702398c379132a 0x28ec32580e70d0a)))) (q (q (q (w 0x1d6436486951a76 0x20e4029873119ce 0x2cf4028805d0cfa 0x2c4202ec38f0032) (w 0x26c411487ad0106 0x39c59e87db0fda 0x7d418e82c70646 0x6b43b9839e8107)) (q (w 0xc8c07380830716 0x1740ec81d703ea 0x1761c780190036 0x9843d689b10cad) (w 0x1a72041c189073e 0x66c18587c506f2 0x1ea42a88aac8caf 0x212c1148c930f0a))) (q (q (w 0xde438d86b71976 0x6241cf8261050e 0x204c09d83d48aa3 0xaf42a843d58716) (w 0x6241cf82610cae 0x36c082803e8aa3 0x7d415c82b70646 0x98404183d50aa2)) (q (w 0x6240c8819b073e 0x6459e801b00ba 0x20f4409403f871e 0x34ea02ec9291246) (w 0x504447408381ce 0x19243f943d58ffa 0x195e1bc8b468aa3 0x1f441be83790fd5))))) (q (q (q (q (w 0x1fd43f787ed107a 0xbcc20f469d8fb6 0xa1c158838b0086 0xc6c029441f873e) (w 0x107a028c65700a2 0x1a7432b80510362 0x1a6c411801b0846 0x6446fd4051807e)) (q (w 0xfc34d865700a2 0x1460ac8756807f 0x295a01dc1050075 0x4ca029c6c1139e) (w 0xb8e171804b05ea 0x1324098849d1479 0x223218dc1051af6 0x1eb220fc8ed154a))) (q (q (w 0x1fd43f787ed154a 0x107c47346b78fb6 0x1f5a20fc8e50f7e 0xec1e781ad0096) (w 0xc8c266847503ea 0x107c0828a610992 0x134406d84d70d6e 0xec4d8869c8077)) (q (w 0x6c01f84231046 0x19b234ec38f0032 0x324c2df87a90cb2 0x212c1238d750452) (w 0xa1c15b8db71976 0xdf40d88379073e 0x24c402e889c8e37 0x23b441e888c80bb)))) (q (q (q (w 0x135c47288e7100a 0x1c6c02ec31b00ba 0x6401d869d0362 0xfc268801b071e) (w 0xb8a01dc8230846 0x133426483cf01ae 0x107c0828d7b14c2 0x134406d86b709ae)) (q (w 0x1a6c32b40d78d36 0x35c71581b100ba 0x134421188230076 0x6c1c78019007e) (w 0xc8c0fa87928077 0xfe0828d7b0276 0x1faa02ec14f0809 0xd141a1833f06fa))) (q (q (w 0x291206bc01b0076 0x1c0437d89b90f3e 0x347a06dc52d14ae 0x1fb432487f10ac6) (w 0x7c09f82c701b6 0x1fcc06b82090fa2 0x1f4c3ef87db0fea 0xec19f83450fd2)) (q (w 0x35e1c0803b8036 0xff436285291265 0x134404684530306 0x1f8c59e87ed0872) (w 0x8241c780190c96 0x1f6c06b87d1027e 0x6c3f984230fde 0x36e00d87f31bbe)))))) (q (q (q (q (q (w 0x117447581050d09 0x641f9808d08a6 0x20e44948345071e 0x6441c780190cfa) (w 0xb8e06d80d71026 0x2341148ae30305 0x105a03ec8e500fa 0x7d44ce847b09a2)) (q (w 0x41409d83231492 0x27ea18dc67d068a 0x35c411831b00fa 0xec1c7801901b6) (w 0x1f6171864b0846 0x2adc405803f1009 0x192c03e81890322 0xb8c06d834501ae))) (q (q (w 0x2661a2809880fb 0xb8e57f894d100d 0xec06d807d0131 0xd7c50886fe8077) (w 0x4fc19182c703ca 0x20440828d7b0452 0x1924079889b1242 0x35c1c78019167a)) (q (w 0xec03e80db068a 0xd141bf803e8077 0x1f600d87f2807f 0xd9c514800f17fd) (w 0xc7c48d867d06d2 0x26642d81f505b6 0x3cc08283691b49 0x26401d83451236)))) (q (q (q (w 0x6401d807d068a 0x3604593407d871e 0x1f401d86490fe2 0x2c9c6ef40998036) (w 0xec04c834300fa 0x160c68f401b8036 0xb6c42d867d06ce 0x36940eb88728133)) (q (w 0x3cc48b88591af6 0x2641b586490c96 0x1f400d8839068a 0x6e1c780190076) (w 0x2660fa82190b15 0xd8a06bc99f04dd 0xdac6fc40db9016 0x6c03e8b1f0322))) (q (q (w 0xdb401d401b8076 0x2aa447b401b8036 0x1f62df89a88077 0x177c2ee843104d1) (w 0xc6e23d8bba84d3 0x2ac05883ef0099 0x29601580a4809b 0xba21afc5491b19)) (q (w 0x15cc6ff42e984d6 0xfbe2f48b1286c7 0x6921f9c5ed181d 0x96401041a58bda) (w 0xff62f889aa84b3 0x36aa0dec5e90379 0x17c473944058be2 0x107e33d8d02882f))))) (q (q (q (q (w 0x1082211c5f11a6d 0x15dc54344218ada 0x11760cc8e0e8873 0x2e2226bc18d117d) (w 0x64400f45299542 0x45e0c98116803f 0x1b522eecd571495 0x6440b446578346)) (q (w 0x1a1622a844282d3 0x30b234ec25f1b75 0xadc69246b7828a 0x1b562df8902856f) (w 0x27d237fc9471205 0x2cf4481471b8036 0x1dce0778afe8e63 0x10f23e2c3af0c4d))) (q (q (w 0x17c4060443d829e 0x358a3f4c67d0faf 0x105a405c1fb0be2 0x205e0fd85f1146a) (w 0x38f402548218182 0x202c2b8855e9047 0xe343e1482b854a 0x17bc2db438d8616)) (q (w 0x17ac3f08dd28b6f 0x89e11380c1055a 0x155a41ec71b0fd1 0x17c465c48458a3a) (w 0x2022415c82b03f6 0xeec5a748598316 0xf2c5cd48698756 0x2236675880890e7)))) (q (q (q (w 0x242245fc37d1bb1 0x514609475b8eb6 0xd6c5ba8bfa91cb 0x50a476c6fb1392) (w 0x6c6f8414383b2 0x241437f8890928f 0xfe44b4495f9216 0x1c0c54b851714a2)) (q (w 0x2244481813f0b7e 0x160426747039012 0x2b344cb83150c4e 0x6c6f1497f88f6) (w 0x1c0c48249898182 0x25fc6c147039216 0x6c381497f967a 0x262459e8b1f0182))) (q (q (w 0xdac381cd39107a 0x24d459e86fe932b 0x6bc448890b120a 0x2654060801b0e06) (w 0x16b61ff85ac8dff 0x26542d883790bf5 0x37b22d8c70306fa 0x1fd43e788fd0326)) (q (w 0x257a4cbc89f08ca 0x30459e839f050e 0x1edc662888e92bf 0x10f46db499d912e) (w 0xf2221ec37d057e 0x10f44ce412b8256 0xd0c4bf808d067e 0x2cf441e801b12be))))))) (q (q (q (q (q (q (w 0x53c72a443d8182 0xa4c3e387c10b7e 0x257c4bf843d14f2 0x30459e883d0036) (w 0x1f3c1498996887b 0x25fc0468345087a 0x2cf441e801b12be 0xcfc1a1869f0182)) (q (w 0x10f6060801b12be 0x1a7e1be83791bb1 0x1bfc2d8843d056e 0x1c0c4ca80c10036) (w 0xd0c1528416887b 0x1bfe6958b368b63 0x242221ecd390879 0x34e421e88670036))) (q (q (w 0x1c0e3648bc4887b 0x2cba41ec345073d 0x53c029495f8fee 0x10f641c843c80a7) (w 0x9fa356c2c70d59 0xa941cf497f9a1a 0x265e28f88fa932b 0x147c58489cb1825)) (q (w 0xc5c6ea499d828a 0x10f24cfc109020e 0x14c02a49a986da 0x6bc30888089357) (w 0x273c372826f126a 0x39c0c286c10d8a 0x26ac477847b0806 0x262433e803f011a)))) (q (q (q (w 0x1cc448088910452 0x30400d871b120a 0x184621e81891352 0x24d415b837f1bb1) (w 0x11ec201493586f6 0x26ac0c288ef01ce 0x22fc4044403811a 0x100c6f5818b056e)) (q (w 0x24d44c786e70d8e 0x19f401f87e7011a 0x24044488909128e 0x6c38d89050e62) (w 0x18441bd836d0182 0x14c6e3403f887a 0xfa029c08d0316 0x151201fc8391a72))) (q (q (w 0x8c46dd44038336 0xedc1d78868887b 0xb641688cb48a8b 0x18460fd831d082e) (w 0x368a398c1ed1a55 0x2e74680486985ba 0x1f6a45fcdaf0502 0x1c3a49ac887034e)) (q (w 0x41450149479b36 0x71c6be84b09353 0x147455449b19272 0x271e22984409383) (w 0x39ec0f6827d10b5 0xdc41ba816300c6 0x9f616d823d06ca 0x6443ff81570acd))))) (q (q (q (q (w 0x27464a081848acf 0x278e1b282230dc1 0x1d6432f871112f5 0x1d56148855b0eaa) (w 0x1a444bd4a0388a6 0xa4432e86610bfe 0x3740d5812c9423 0x28a61208e1c943f)) (q (w 0x197e1cb865f0bfd 0x1f52516c4750c55 0x4441a947d59352 0x1f5425881d103aa) (w 0x229a2a2c4ab0a8a 0x67435246b38d66 0x1f5629c850e8d4b 0x20922b3c19d0acd))) (q (q (w 0xb7458c49a9833a 0x290e0478c349477 0x9fa398c2a90e61 0x17ac1548a4583da) (w 0x292e60d8e649493 0x18b22a2c5451369 0x14fa4dac0d301aa 0x6744564a578fee)) (q (w 0x29e60838c6294bb 0x1c041c9896506b5 0x85421e49658e1e 0xd9221ec283050a) (w 0x18f45164a87847a 0x2a261438d2a945b 0x27a665989e9001d 0x2a9616e847f0c59)))) (q (q (q (w 0x4ba55bc4090a15 0xeac263449d893a 0x15d43024acd875e 0xa444ee4ad18ae6) (w 0x268c5f749dd92f6 0xedc1d589669347 0x71c59b8b8095a7 0x2adc5734aed8aca)) (q (w 0x17e614885f8956f 0x2e0a34dcb410d35 0x11e45734af781ce 0x8a47494b118786) (w 0x24cc5668c7e9627 0x244c46783c89633 0xebc00a8c68963f 0xbec0724b278762))) (q (q (w 0x21b259dc12f026a 0x304c47e43338666 0xec47a4b3f924a 0xffc11489c28077) (w 0x2d3e6a4860a968f 0x15bc39b820b0d99 0x11c41ca8c1d04a2 0x15be1c9866f091a)) (q (w 0x1cde01a80310999 0x8a44a0805511e9 0x26961ca89a50e0e 0x29c25b2cc131019) (w 0x63c3d74a7193e2 0x304406047af8332 0x246a5b3c081011a 0x19344914b6d8c9a)))))) (q (q (q (q (q (w 0x2dd60a784fa96df 0x30325bfc94d0e82 0x240c45787c708aa 0x2b266748ac89703) (w 0x2b625b7cb6f10f9 0x21dc48187e71b96 0x39ac5d887c695b3 0x1d643a686c91392)) (q (w 0x20c67548ad91062 0x6860d08deb0fcd 0x28225c3c0ed0f35 0x6744574b89833a) (w 0x6744534b919206 0x2d344e98aa8972f 0x241447789031b96 0x39c3a289649733))) (q (q (w 0x24de49b839e8e8b 0x31a5cdc9c91825 0x2e764e4879f1552 0x2e7e3ff818b0fb9) (w 0x38425d2c1950fa1 0xfc7564ba9828a 0x2ec663c88a6975b 0x1e8647b87a10075)) (q (w 0x1d345dcc9c91cd5 0x2f42b74bbb8aae 0x53c4a68b7506ba 0x27c45dd883b115e) (w 0x1c4436486951392 0x155c3ac874d0e9e 0x22c42298c368adf 0x15bc5c883ff033a)))) (q (q (q (w 0xfc5b7456f8f42 0x2f16326881c977f 0x23d44538b130f81 0x26143a08b4c9627) (w 0xa3c4d2474187fe 0x1d0445787c7029e 0x25124d2cb13011a 0x353a4a2ce0b01da)) (q (w 0xefc29f4bd38ae2 0x23142ac4bdf877a 0x302043c455010e 0x2692462c5eb134a) (w 0x2da43e649a59322 0x2834116865b0d82 0x26445048ea9029e 0xc1e1838b4c97df))) (q (q (w 0x1c1c38489c9045a 0x145c5f74709872a 0x2e045dc870697df 0x7ec5a78287072a) (w 0x23144c883550a2e 0x26940608ac91322 0x1ef24d2cbef0a2e 0x269445787b9029e)) (q (w 0x29c24d2c9910a2e 0x15643ac874f0e22 0x23bc45387c108aa 0x2b244c888c5134a) (w 0x2e6c49148c58a2e 0x19c4506865b0f3e 0xa1c4b6814f0b7a 0x1c02384c5170e12))))) (q (q (q (q (w 0xb1c0a7835b0d26 0x14fc24c84a50c56 0x145c3848449085e 0x1c2611686c08d27) (w 0x26964d580551206 0x30415781fb169d 0x70a538c355134a 0x9fc69584cb006a)) (q (w 0x105c0fd83150506 0x269416e80c1055e 0x14fc24c84a50c56 0x23143498a71085e) (w 0x196c47d43158bd2 0xc544d2c8ef0d27 0xabc5c643158a2e 0x156406084490bd6))) (q (q (w 0x1b243a6879f00aa 0x53c60987471392 0xc5445388a9115e 0x70a18ac8c50a2e) (w 0x29c6192809105ba 0x18ac21784990a7d 0xb1c31785bd0c16 0xd6c3378671055e)) (q (w 0x8a434a879f0182 0x304c70887471392 0x145c5c8814f07fe 0x19c62f48315118a) (w 0x19c4462cb9711dd 0x10d452b4315862a 0x3942338c3b30ac6 0xad408f4a5788aa)))) (q (q (q (w 0x10bc3cc4ac98576 0xc5633883148f33 0x7ec5308d2b0a89 0x1d146094b818956) (w 0x53c4818a0d0f36 0x2e3604680c08e8b 0x2e6e0a78bf516e9 0x28625dcc55d12bd)) (q (w 0x261450680c10102 0x304c3a386c900aa 0x28662f4814f1206 0x299e20b837d14cd) (w 0xdf40d787e111c5 0x2fd648d87cd057a 0x3041568d5714cd 0x2fd43268c4d0036))) (q (q (w 0x150c28b8a1914ae 0x28662f485a1029e 0x1934626801b044d 0x1a7c0cd8bf506fa) (w 0x17a42d08a190312 0x19c418a869f8a86 0x17a42d082be9433 0xc5450c86710a86)) (q (w 0xabc50b8eac857f 0x15404080c10bd6 0x2cfc3a386c913c2 0x67452b87cf06aa) (w 0x242c47e814f116e 0xc5615f86710a2e 0xde44f0c37d11c5 0x24742a185e90b42)))))))) (q (q (q (q (q (q (q (w 0xafe18a82bf0ce2 0x19ba095ca410255 0x39aa18ac35b17ce 0x2a5248ecb6f173a) (w 0x8b40ce865b0e9e 0x15ba50cc5171732 0x22bc22985bf168a 0x286445488b1116a)) (q (w 0x286630785170956 0x1e94526865d16c1 0xec47d88f50f42 0x145c50c88ef11ee) (w 0x20ac06047a1857e 0xd544828a198036 0x30454580be94cf 0xd545a6882b0e86))) (q (q (w 0x247453385bf07fe 0x20ac50c89029057 0xafc1aa8517123a 0xfc754482b8f42) (w 0x23bc50c8ea894cf 0xafc1aa87a11056 0x7842b88d1e8f43 0x1e8633887a09057)) (q (w 0x122c225844f0e69 0x2d841e58ab89433 0x295452684410b52 0x114c3cf87a51436) (w 0x1e961ff8aa90b7e 0x2a5655489d31825 0x157434a86ad0c51 0xffc609876d0e8e)))) (q (q (q (w 0x3b470146ad829e 0x1cdc5a54aa9832e 0x6745998b4c8e6f 0x2494599c3ff1573) (w 0x145c485867108a6 0x1e8449588b711fa 0xde44254b45857e 0x1f3c3fa837d07da)) (q (w 0x110c5848085032e 0x1d0c4e489bf0e9a 0x23f44928b3f07fe 0x242c0a7867108a6) (w 0x23f44958b450a86 0xafe28b82bf0f42 0x2e623d0c18f1749 0x12ac41c856f8ade))) (q (q (w 0x19c4268860f0a2e 0x1b544824b45857e 0x2d2e01f8a0c8dab 0xfc48e869f1689) (w 0xfc7548517168a 0x114c47b469f968a 0x1a7e338869e923b 0xa8c6c3813b17dd)) (q (w 0x15bc2ee8a2b055e 0x134430785170956 0x290449f84b90cf6 0x2cbc5ef84ef002e) (w 0xafc24f869f096e 0x26561a589948adf 0x6b41bc837d1b0e 0x2d14338856e968b))))) (q (q (q (q (w 0x150c2778b2f002e 0x127c34f8bdf096e 0xffc575456f857e 0x2e6602a88ee8d3f) (w 0x2c0e0ce8b031699 0x242c47e892507fe 0x134428b8671116e 0x2cba5cec56f057e)) (q (w 0x2eb425b8017168a 0x15bc5ef854309de 0xafe5ce82bf093e 0x3aa40b988e516dd) (w 0x2674506456f9392 0x2396063817316de 0x20246e582291751 0x28443aa4b9d9206))) (q (q (w 0x1ffc4ce88b08eab 0x2cac5844a11915e 0x31c5b78a0d07fe 0x2e9632687f29657) (w 0x28242b78a4714d1 0x1d163a288a894d3 0x304c49186670fd9 0x2ea60e7874d1392)) (q (w 0x2c2449486610725 0x1d1c4e487110e9a 0x132423484fb160a 0x1d145088ba9020a) (w 0x20225d6c14f11ca 0x1a9635288a9031e 0x25947544bad975a 0x2c2442f89b901ce)))) (q (q (q (w 0x23bc47b8dc508a6 0x20e43528bad114e 0x33c31649658a2e 0x1e6a5d6c4c918d2) (w 0x24044818bc70b0e 0x323c58f45878a2e 0x1d340e78b09020a 0x161c5958b751392)) (q (w 0x14f429d812b08d2 0x1f9a2c3c517057e 0x2f1c0ca83cf0ec2 0x2c7e4808a0d1152) (w 0xf3c26681051711 0x2c7c52e807f178e 0x20e44b282bf0b0e 0x3042f88b808b0f))) (q (q (w 0x2f3c32f82870522 0x1d4c7548711149a 0x2e5c2298b090eb2 0x23ec45388ef11ee) (w 0x161e28b88390b0e 0x1740408e2f0729 0x29a422d8707002e 0x5cc5048b6f0ade)) (q (w 0x974660405d8cf6 0xabc6dc856f84fe 0x5c09d810503f6 0x248c3e386670fda) (w 0x170c5a7465f8cf6 0x1124638871103f6 0x2ae407387470182 0xffc3cd8c131356)))))) (q (q (q (q (q (w 0x295c33d83550cbe 0x7ec61f45c3829e 0x6422d80c10102 0x170c45787ff0f72) (w 0x145c3a28a5700ba 0x53c15f8e9d0cf6 0x361c12e8e0680bb 0x4146dc81fb1016)) (q (w 0x170e33d80170276 0x23942e18ba91421 0x53c28b805d0e8a 0x197e15781bc80bb) (w 0x11a43ac87030995 0x1c0e0a78b050aae 0x7ec19286250b21 0x39c06083cf0996))) (q (q (w 0x240c5e3879b1356 0x1d1628b8901141a 0x2f1c5e88a6d07c1 0x1d0c2248a8b15a2) (w 0x2dbc1ff8c131572 0x25960a785171412 0x30400b89ab0ed1 0xf3c2ce87031462)) (q (w 0x290425f85888ed3 0x284633d85710ae6 0x1d1428b876912c9 0x114c59947698cf6) (w 0x25960638a0916de 0x2f441d890d1471 0x304c5a6808b0916 0x272442f898516ea)))) (q (q (q (w 0x1d643a684530d92 0x25942e181cf1296 0xf3c3b4814f0e06 0x145c5088bc707ae) (w 0xafc02e867b0e8a 0xabc5ec47038b0e 0x3fc09747458cf6 0x197c00b476981ba)) (q (w 0x2f1c0ca87e70b86 0x26444808a0d1152 0x170c4b2483b8d4a 0x1fc5e380170cbe) (w 0x2644352883b14ba 0x161c15f85170e06 0x7ec564856e8cbf 0x4ec479867b0b86))) (q (q (w 0x3aa400b81051b72 0x295c33387c10fca 0x15be47788fb1b8a 0x2344f98df704e5) (w 0x30400b81e50452 0x1c0e33d8a310b1e 0x16742e186670fc9 0x2f1c75483cf0e06)) (q (w 0x23bc47a8b970ade 0x197c47988fb114e 0x161e15f85170b0e 0x153c2a0465f967a) (w 0x20ee1d98563086a 0x1d7c506490d857e 0x206439082131bb2 0xecc2b183cf0ba6))))) (q (q (q (q (w 0x24044868bc7057e 0x161c15f865f0cf6 0x28e61de8ba092cb 0x29345ba8b0b11ed) (w 0x73c3a687531392 0x13043c982f50266 0x33442c983f508d2 0x1c8457086290426)) (q (w 0x16f42e986731032 0xecc2b18b71079e 0x2f4c29d83c90a2e 0x197c486853d0cf6) (w 0xfd615f858712ca 0x13523a2c5cb0e89 0x170c339848f0ec6 0x1243a283b30ac6))) (q (q (w 0xf244b2807f002e 0x1a9429e853b17a6 0x62432f867b1322 0xafc1aa858707ea) (w 0x240c35688ee87eb 0x3aa43568bbe891f 0xfd43f4803f0a2e 0x36dc22d8dd88a77)) (q (w 0xacc04680db023e 0x36e2f482070f32 0x5ca159c8e51d51 0x3aa45068b2b0322) (w 0x20e41fa8517007e 0x9bc2fa84428b0f 0x30411480bf011a 0x2efc06383ff1a72)))) (q (q (q (w 0x1d0c37489bf1516 0x3aa40a784fb0e8e 0x4ac234861f17a2 0x14f431e83f50a2e) (w 0x15dc15f8587178e 0x2cf41fa803f0a76 0x16146a48606817f 0xb8406784cb0af6)) (q (w 0x15043fb8a2d05e6 0x4ae33d82ad0f32 0x28345b7889302e5 0x18fc06d85408a77) (w 0x3aa206dc63d0ce6 0xd5409580c10a76 0xe3400b88308257 0x15043cc82bd055a))) (q (q (w 0xfd428b812b0932 0x20ec05f82bf0cf6 0x644472412b857e 0xaf67548a0d02e6) (w 0xfd41c0812b121a 0x35fc3a6412b857e 0x1fdc2d888e08b0f 0x19ec15687990a82)) (q (w 0x36c00d848e8beb 0xafc28b85f50182 0x371a06dc2bf1076 0x123e36481fb16ce) (w 0xc1c26b87470f86 0x62c4818809120a 0x2d92183c8090fce 0x73c3a689c911da))))))) (q (q (q (q (q (q (w 0x19ec33b83070412 0xc7a183c517029e 0xd1409d8db911ba 0x123c3e0413b820a) (w 0x73c6e287790eb2 0xc1c47789f30412 0x3a7433d85170276 0x202402987e6860f)) (q (w 0x5c00c890311de 0x20ec1c783070182 0x2fc1fa82bf01b6 0xafc1fa83810256) (w 0x1c44143839080a7 0x1d1c111832704fe 0x384463885f103f6 0x51406081051826))) (q (q (w 0x2e7450684ef1b96 0x28e448188a91012 0x2fe029849f0a2e 0x203448f82911841) (w 0x1a945dd40db915e 0x2fc69c80c101b6 0x14c41c84d10a2e 0x31c205fc2bf1076)) (q (w 0xc9c1978875020a 0x1d6406087110726 0x68c59085570522 0x229c477880711ee) (w 0x28e427780bf11f6 0x14c24f84d10a2e 0x6544d540bf9072 0x240c5068a310182)))) (q (q (q (w 0xf9406dcb1b0fce 0x22a45e3895507e2 0x2fc29e80531202 0x6ec2d7412b857e) (w 0x54438b86830ac2 0xe8c011872302a6 0x295449d8bc91826 0x15543a68a1b1392)) (q (w 0x31c1ff845315d2 0x674284402396de 0x23457441518a2e 0x54445788b107fe) (w 0xf940118a310182 0x12ac27783d707e2 0x127c268860f0a2e 0xffc52e8c4482a3))) (q (q (w 0x2554520890f08d2 0x14c268851702a2 0xafc05f853d1072 0x2c6c277412b8256) (w 0x15d41d94151893e 0x14c095815112aa 0x4ae15f80bf0a7a 0x3a840608a311d51)) (q (w 0x2ec43f2833b02a3 0x2f1c4aa83f107ca 0x23ec45388ef11ee 0x2fc29e812b11e6) (w 0x14c15f85171072 0xafc41d805c817f 0x229a02ec0bf0d4a 0x145c352805d0ade))))) (q (q (q (q (w 0x28c4060405d817e 0xfc406d88a88257 0x54e523839681b7 0x8346c382d31412) (w 0x98c313862b0b1e 0x177430282870ce6 0x4aa183ca41127e 0x12ac183802300aa)) (q (w 0xfc41eb867b0c1e 0x155c3ac86c90e22 0x255406d84d100fe 0x290402e8bc70a7a) (w 0x14c05f84b9096e 0x2f1c58d8517057e 0x12dc52082bf00ba 0x23da011c053017e))) (q (q (w 0xe5c14385dd02a2 0x155c19d87590e22 0x229c4778b970fca 0x25541f8802311f6) (w 0x24fc02e853d178e 0x19ec25b84b91482 0x134415f8517017e 0x2c6c5e3402380a6)) (q (w 0x5c15685dc80bb 0x13bc01188390cf6 0x127c2a0842f1472 0x14ec06040bf80a6) (w 0xaf206dc03f1a72 0x2fc06d80170276 0x28e42a084ef078a 0x8c029849f057e)))) (q (q (q (w 0x243415f80230702 0x2fe01182bf0702 0x36e05f8a670045 0x36c00b813b1d51) (w 0x8c24f8a3909de 0x2fc15f805311e6 0x65c3818ea881b7 0xfc41f287e514ce)) (q (w 0x36c29e8bc712aa 0x23bc011851711ea 0x2fc15f805311e6 0x8c02e883a8047) (w 0x14c15f80bf11e6 0x14e20b80c08047 0xebc31386771271 0x3902011c0230762))) (q (q (w 0x1ff43db805d8282 0x1e845cf40bf912e 0x4ae0a0817281b7 0x1f920a8ca470725) (w 0x16044af42bd8676 0x2bbc49242bf898e 0x2ed44064307902a 0x21a197c4f707fe)) (q (w 0x1edc448808787fe 0x2d521c8c8970182 0x75c2cb43f188aa 0x40c42e43f58bd2) (w 0x142632d889c891f 0x1a1a29ec8871122 0x155c5064555983a 0x150a2b0c6e71372)))))) (q (q (q (q (q (w 0x267c538456f82f2 0x105c66682831a56 0x165e15785e903f6 0x145c1f887b7083a) (w 0x67444b83ff1122 0x17d601188871122 0xfc430fc3ff16dd 0x145c1f8ca0d0612)) (q (w 0x2acc11e84048cbf 0x41c0828d7d1362 0x7ec650832510b6 0x17d432f840585b6) (w 0x19ce0fe8c2e8cbf 0xd840e1847f0c55 0x1ab60f8866b1a56 0x35d4663865b1bb1))) (q (q (w 0x145c3ae86ad1096 0xabc339837306de 0x150c2fa85e90cbe 0x330452e8dd88cbf) (w 0xdbc1b9875d0d5a 0x197c4c882af0ce6 0x17d62a185e90bea 0x8c44784051d51)) (q (w 0x145c1c845f58bea 0x278c09c87bc8723 0x1f0c1f8828f05b6 0x197e04689031152) (w 0x295c0c189eb0f8d 0xa3c32d87cc8dcf 0x234373813913c6 0x21c3dc46e785b6)))) (q (q (q (w 0x21c3e74703915e 0xfc438186e7124a 0x145c1c880c10cbe 0x14f2043c5f50046) (w 0xe46011889f0a2e 0x196a29ec9930f39 0x28642ab46e78a2e 0x26fc3a684f70886)) (q (w 0x1b0436289411442 0x13342348b8e8e2f 0x27c42aa47238992 0x1d643a782710e22) (w 0x1c8c26885570ac2 0xc3c3d387f3002e 0x1c5c69d89a101ce 0x211c46a89191106))) (q (q (w 0x282c0a681490dce 0x12ac0468b6f07fe 0x17d40608a0d0c1e 0xc3e7568a090a2e) (w 0x15560ff810914dd 0x360415d821b0155 0xdcc1b28dbb0492 0x20ac0ba836f02fa)) (q (w 0x15bc2a1830f05b6 0x21e1c880870bea 0x21c47e89a5114d 0x67444840878a2e) (w 0x2e24506417d910e 0x29621c8c087061f 0x360410a89910436 0xdcc3ce83651b76))))) (q (q (q (q (w 0xb6c415817506de 0x21c2b7817d0722 0x21e01185430bea 0x18ac17985a113c1) (w 0x1e6429f8499094a 0xe4615685eb1aae 0x304448801b0295 0x8c2a180870722)) (q (w 0x21c1b58023113a 0xdac44740878a86 0x1e7c3318b608297 0x1dbc52a89b90ef6) (w 0x1a7a1c8c4530b7e 0x11a444883911772 0x227c44c889d0d2e 0x2b021c8c517112e))) (q (q (w 0x55c0e345618eba 0xfc64c883f08adf 0xfc415386730d59 0xdbc1b9875d11c6) (w 0x284420285f10a2e 0xfc2202c3911a72 0x5e41b282490f1a 0x10bc21b817506e6)) (q (w 0xafc24c86250a7e 0xe4420285170cfa 0x9260118543010e 0x2dbc06383ff193d) (w 0x28240ce808d057f 0x30412484d1141a 0x8c2a18087080a 0x197c37087028493)))) (q (q (q (w 0x3041748991011a 0x18e410d822314b2 0x2bb442d8ab51b0e 0x5d41b7837302f2) (w 0x155433e85810b06 0xe4420285170492 0x5d60118543010e 0x1fc5238ea1018d)) (q (w 0x30400b8a0d1412 0x7d42608a6e82f3 0x1d744718249954e 0x5d40bc836f06e6) (w 0xe4420285170ae2 0x5d60118543010e 0x2caa1f8c453123d 0x14fe5068a09033a))) (q (q (w 0x28240ce861f1889 0x5e429f84d1141a 0x1fdc59784690ac2 0x145c1c8840502ea) (w 0x5d604385430046 0x17c41e981fd0b21 0xe460ad856e82f3 0x111c22283ff07e1)) (q (w 0x101636a890a87e3 0x14fe2ac89db0e05 0x34ea2b0c373001d 0x15be43f87ef01da) (w 0x145c4778b970d25 0x5d60ba88a711fa 0x22422facb6d10f5 0x225c44f88990f4a))))))))) (q (q (q (q (q (q (q (q (w 0x187e1b585f10a2e 0x2244060801b0839 0x150c011861f06d6 0x8c0a58175010e) (w 0x70a043c1750a86 0x19c4043414b847a 0x12642528aa6810f 0x1266011841c82eb)) (q (w 0x22ba2a1c08d1415 0x150230fc7ff1b2e 0x8f43cc8993145a 0x18e661a82af0ce6) (w 0x116c5ab80810f9a 0x5cc32683ff10ce 0x145c5068b6f0a76 0x14ee24c80870bd2))) (q (q (w 0x3aa232fcd2b1325 0x193447d453b8a76 0x2c244e5874a8cc7 0x2dbc06381730ce3) (w 0x14ec3528663141a 0x18e4426453b8a2e 0x2d5c040808d0f6a 0x1fec28b85e908b6)) (q (w 0x18e643a83ff10ee 0x21fa331cd391099 0x21b40d186390ce2 0x21d43fd887710fa) (w 0x126404385170a76 0x18e641d80868a77 0x674484453b8a76 0x1a4e0ce88768ce3)))) (q (q (q (w 0x21c29d83770931 0x1266043849906da 0x1f0a29dc3ff0e45 0x2024481890509ae) (w 0x14fc45344d791de 0xba40cf8d6b157e 0x2c242cb8898833f 0x2bbc06089c90e9a)) (q (w 0x68c44b80bf1126 0x145c44888870ffa 0x2fe011888f0932 0x15641e787611269) (w 0x1a5e2298b290e9a 0x24d419d8ea10fd1 0x226434b84eb0fb6 0x2244443889d1072))) (q (q (w 0xa1c046876a8d2f 0x157406085bd03ca 0x165c1f0858f037a 0x118c1e78bd10b3a) (w 0x225c5ab87b70cf6 0x22c3bf43e19122 0x2f2460984f70112 0x1d3450d89c91956)) (q (w 0xf8444c84531612 0x207c2558697033a 0x225c1ff88871112 0x2fc5e383d71122) (w 0x8c28b8895111e 0x13da05fc499010e 0x33b21ebc3ff197e 0x35ac174819f0a7e))))) (q (q (q (q (w 0x1a940da80b509ae 0x216c10a821b068e 0xdc41ba8d69001e 0x15542a280c10cee) (w 0x21c28b84ab1a72 0x10bc1e2867d05b6 0x20e40ba8541086e 0x2bb20cfc499017e)) (q (w 0x1c0068aa50b02 0x67e24c867d033e 0xa8c6b682f914f9 0xd4c43481d2836b) (w 0x5c1b88a7d1cfe 0x18142aa859f036a 0x19ec16d84ab0f32 0x259a0dac435085e))) (q (q (w 0x9f453784c5166e 0x922174c67b03f6 0x2dda124ce7f0cee 0x41c0b343e185b6) (w 0xdc4124853d07c2 0x3a742aa85c305d2 0x3a742a081b51472 0x2fc0ba8087033e)) (q (w 0x21c05f83770932 0x2fa0bacb3d017f 0x164c5f4419f8c72 0x1c842de88990e5e) (w 0xf3c1d98b710b86 0x2f1c01188910932 0x5d4448819d033e 0x21c0118895110e)))) (q (q (q (w 0xddc31c4175817e 0x2fe04380bf02ea 0x27243a583810ff9 0x1cbc0cb85570e9a) (w 0x64060813b0fb6 0xe3c28b803f1122 0x20ec44b413b912a 0x2fc043888f0276)) (q (w 0x21c1c080230932 0x13bc265413b817e 0x2fc1b6813a82eb 0x2b5c5e24087810e) (w 0xebc0058011002a 0x21c44588d70762 0x194449640238046 0x41c0e140878c9a))) (q (q (w 0x29aa05fc3251942 0x31c41928327058e 0x19ec6cf413b83f6 0x6d610a8e90833f) (w 0x302124c43d0181 0xec43e242e98502 0x2541b482e08767 0x365c3fe43e185e6)) (q (w 0x2a8221ac88f112e 0x25346f3416b82d6 0x2140c244378302 0x12666c188f888c7) (w 0x484148812312f5 0x1262090c08d0522 0x21cc22241238a3e 0x14f603a817e8933)))))) (q (q (q (q (q (w 0x14fe042829b1359 0x150626f84e30e3d 0x14a091c1231021 0x14a2a2c327050e) (w 0xe4a029c2870526 0xa4e1ca8e090a8a 0x286c24cc4990309 0xa4445945459282)) (q (w 0x241c04388810036 0x122c25687348b2f 0x9405c80fa8917 0x12b60c282710306) (w 0x12b42a284190d55 0x286c1e5808d088e 0x1c1c266894112ae 0x1fc41cb8105002e))) (q (q (w 0x245449684e50cc2 0x172447484d111a2 0x6c459819d04d6 0x106648380871102) (w 0x1562256c08d0889 0x1f2a2e1c44b0a36 0x8d422f827f0542 0x22cc748819d1766)) (q (w 0xc8c192834505e2 0x19742b287f1020a 0x17c40fd84e50cc2 0x23a4483892d1016) (w 0x249c04388810b92 0xa1c657889b1862 0x17cc48b84170c22 0x241c00d80c10b62)))) (q (q (q (w 0xfc2a488f911a6 0x3cc04388811166 0xa7c11a827e8c23 0x1594308833f1d22) (w 0x17c40fd85b11ac6 0x6c06088d30be6 0x241c04388811166 0x226c28e87408c23)) (q (w 0x8d4118892f1242 0x1fc4748819706fe 0xd1419f88f90102 0x105c2a48ccd0506) (w 0x3cc01f81fb0b62 0x249c15685eb11a6 0x220400d80c10c22 0x16c64598907010e))) (q (q (w 0x32aa308c1070e49 0x4243084639944a 0x19de074868a8c23 0x50a34bc5eb1875) (w 0xcec51b46ab842a 0x39c082807f0fe2 0x16c41c7890718e2 0x28cc040892d01e6)) (q (w 0x7ec2f8827f050e 0x28da356c0871102 0x2204073810500fe 0x16c41c78907010e) (w 0x1c3c32e8b5a8dab 0x6a422f83971766 0xa8c15089270f96 0xc9410a82f11d22))))) (q (q (q (q (w 0xa1c35683270daa 0x241c519827f0102 0x17c449680f30b62 0x6a6043888103f6) (w 0x6a20dac25b0369 0x1824493445f84ba 0x16cc2ad844908a6 0x8743f8856509ca)) (q (w 0x117c74883471682 0x24b4483870f1372 0xc9417881b50be2 0x21c44081fb0646) (w 0xc9c2d883930352 0x21c44081fb0646 0x6d62d88907033a 0x202c04282af0f95))) (q (q (w 0x1594143833b146e 0x34ac3f8807f0d56 0x1844082823d0482 0x7ec0d481b501ce) (w 0x2204079892d0be2 0x16c41c78907010e 0x6d673081848353 0x436002800d0219)) (q (w 0x117e2d8819d120d 0x10622d9c5c911d1 0x219448384e309be 0x23443246098352) (w 0x137c73646118352 0x106c27284e30d57 0x106e221855b0ab2 0x1b4a355c4e50d55)))) (q (q (q (w 0x250438385b11c2a 0x117c30880e7030a 0x12ac44081050fe2 0x1ab604389070b66) (w 0x124c08e833b1259 0x1aac2ab86ad0e3a 0x245420d844f0896 0x12ac2d8890711a2)) (q (w 0x22042d981050fe2 0x26fc36186b1010e 0x6144a0874d0d8a 0x47622f80e70c22) (w 0x1c4420dc3950b61 0x117e483855b0eb2 0x1a1c3578c2301f5 0x9c02c867f0006))) (q (q (w 0x110c0c180b91b66 0x117c0468d3b095a 0x1d3438886c91436 0x234448a855b0eb2) (w 0x16c448380871086 0x16c207dc1a910ca 0x386c32d445f8726 0x182c0de82ca8927)) (q (w 0x245c2f48493125e 0x241c468891511a6 0x3ac27342cb8b62 0x1be424482cb067a) (w 0x309434686a90e3a 0x220442188d1122a 0xa2c143811d010e 0x2e40d488650512))))))) (q (q (q (q (q (q (w 0x24b2165c5b1064e 0x34ec22f82cb066e 0x11242d886e90d92 0x6a4432808d0366) (w 0x241c07d844b089e 0x3a4438e81008597 0x17541e4859f0912 0x182c0de860d0bae)) (q (w 0x17a4525892f0203 0xb2c3ac8557125a 0x234448a88d3122e 0x6a443285b11086) (w 0x112c22781b30892 0xb2e143890701f6 0x245446989170201 0x21942d8884311a2))) (q (q (w 0x4062f482870352 0x1d9c19b86370b31 0x24bc70d8e130d1a 0x234448a892d0202) (w 0xa2c2f989071086 0x16c40d488650512 0x1e5c4dc81018aae 0x1124165870b0e1e)) (q (w 0x3ec225844f0366 0x1d3408042cb920e 0x60c36189410f2e 0x2340d984490596) (w 0x112c22781a910ca 0x552080c90701f6 0x1ad438f852b0a32 0x9402b80030d16)))) (q (q (q (w 0x9c4137898f0172 0x25044ab8d3b0306 0x172c490841b0e0e 0x241c42188d1122a) (w 0xe0d48865011a 0x2e401280570d15 0x34ec0c1827104de 0x15e046894112ae)) (q (w 0xc4978e1b1a26 0x16c442188d1122a 0x112c22781a910ca 0xe080890701f6) (w 0x386c2448bb7125d 0x106c38380570e3e 0x234448a85170006 0x113c0d488651086))) (q (q (w 0x40448380fb0896 0x16c44838101157e 0x15e2eb8c528007 0x24b427084dd0831) (w 0x3ee0d48865120e 0x11cc47c851d0a75 0x17642e783c91242 0x132448388d3122e)) (q (w 0x1a342494101823a 0x234448a8e9105ca 0x5562d889071086 0x17a404681010c15) (w 0x5c26683cf10ca 0xa1c49684e50fe2 0x4740d4890701f6 0xc2e488e909a2))))) (q (q (q (q (w 0x167c1a381288203 0x26ac47c412983ea 0x24841e4889b08e6 0x179c30585d51b4a) (w 0x554748892f0682 0xa2c2f488d3122e 0xf3c26484e10512 0x134408e8017099a)) (q (w 0x1fc409485c911d2 0x1f2c483892d09ca 0x16c40d48865051e 0x220400180fb050e) (w 0x39f44974155810e 0x3ec14381550202 0x156207dc0030bd2 0x15143a683850246))) (q (q (w 0x24b427287f1002e 0x172447484d1120e 0x6a4432808d0006 0x4062f480fb0892) (w 0x1fc400b85451a25 0x23a426885b10c12 0x6a4432808d0b92 0x1d343ba88f88247)) (q (w 0x241c264854508e6 0x6a4432808d023a 0x1fc4272892c82ab 0x13444838155002e) (w 0x1f2c68b85c911d2 0xc2248123051e 0x3ec2d881a910ca 0x1c720aac91711a6)))) (q (q (q (w 0xb9447c8c250b86 0x151474884730e9a 0x1fc400b81290992 0x40449684e509c2) (w 0x234448a8155125e 0x241c04388811086 0x172447484d1023a 0x345c2448287011a)) (q (w 0x1124091828f0f96 0x16c40d488650006 0xe48b88d301f6 0x16c44838a031259) (w 0x6a44328003124e 0x241c2298122810f 0x219400189270b2e 0x892001c0870352))) (q (q (w 0xa043c7110dd2 0xe48385b1033a 0x2d207dc00d1ac1 0x40603d817f024a) (w 0x4762f7823f1525 0x2802091c45316b1 0x34466e4129811e 0x17c42c8415582c2)) (q (w 0x6ce0fd85908353 0x1a7a00cc0191151 0x152a112cb091692 0x234124426f82c2) (w 0x31ca124c67b0102 0x1a5a165c00f0012 0xd7219bc2a318ea 0x291c199425384a6)))))) (q (q (q (q (q (w 0xcf656688ba8667 0xb8e1718437111d 0x21dc3f38a3f1289 0x109c04b44199152) (w 0x9746e8441b8b6a 0x117e0ca8944886f 0x358c00e8d350b15 0x8d4257401d8cf6)) (q (w 0x19ec65982828913 0x12be38882928927 0x137618082f30c55 0x139e33d82350a65) (w 0x397a295c1411661 0x15f413f45338796 0x64446f453b8c06 0x20b212cc259100a))) (q (q (w 0x9641b482b706ce 0x229212cc98d0312 0x237a12cc2591c5a 0x96612c87bf0336) (w 0xce22a2c3ff16ad 0x167c68a433986e6 0x166606e817e8b2f 0xb022d9c1870869)) (q (w 0x2b7a160c1d903ba 0x19ac14282190102 0x33022e4c1f10be2 0x156a2ecc37306de) (w 0x158c02d45e789b2 0x142c54f850e80b7 0x35ac1ff8b788c07 0x1ce2304c7c9123e)))) (q (q (q (w 0x91a308c15702b6 0xbe413f8cd904c2 0x29bc13246378be2 0xd1c123468783f6) (w 0x2e4c0c243478682 0x244c2f8843d0102 0x1fbc0ca832701ce 0x1a1c18b83431162)) (q (w 0x91e17c8347048e 0xc5c12382310c6d 0x91e0fd831d0d0e 0x91e12382db04c9) (w 0x99608381090e71 0xc5e45a818f1025 0xd1e47b814f1131 0x35e231bc07f1151))) (q (q (w 0x1a4458346878cf6 0x5843d18cdc8d23 0x1a44704469f801a 0x1aa60d58d108d23) (w 0x4c2355c32d194d 0x1042051c1330146 0x24fc2ee441180ce 0x14fe0cc853e8bbb)) (q (w 0x3334356c2a30f25 0x18da357c2d11492 0x1fc3f38637832a 0xe544e281e88d63) (w 0x1b4e1488aac8d6b 0x164236ac23d0d5d 0x19ec66986e7898a 0x34ec5128e048df3))))) (q (q (q (q (w 0x26440ad853c8e07 0x2402385c1890d4a 0x3274482470f94ba 0x1dc02647179ad6) (w 0x192404a404d800a 0xa9452240779d22 0xb4416d867b00ee 0xda416d83611312)) (q (w 0x25611f85b680ef 0xc741b483671539 0x2b042fd407780ee 0x7842bb85710b6f) (w 0x1dc1b4891b03b6 0x77c2db891a80ef 0xd0c19f85710aee 0xe6434345b780ee))) (q (q (w 0x6c4b045fb8686 0x1a1e1a1833f1bb2 0x1dc2db85fb06d2 0x19ec6c1802280ef) (w 0x7b41a1841e8b6f 0x260c12545fb854a 0xd0c695827f083e 0x1c8e33d82a503da)) (q (w 0x19ec66083991601 0x3a742a481e68733 0xe041bd87230732 0x107a0f3c07706fe) (w 0x7b41a181430766 0x19d41bd8399054a 0x1dc0f3857506fe 0xe661798d6c83cf)))) (q (q (q (w 0x27cc3b9895b1949 0x6442a488eb0fe6 0x6c441e467591f6 0x295c3e682ab0cea) (w 0x14b6296813f0322 0xde4693837d1ae9 0x21407789708ceb 0x1f343f989f308aa)) (q (w 0x19d40c481af035a 0x1524475852d1026 0x53c52b452d91f6 0x6240d787cd0e4b) (w 0x2274296851d0cea 0x19d60f3893100ee 0x204c0a2851d14ad 0x79c498852d0cea))) (q (q (w 0x1f340c48077113a 0x123430b82ce8e6b 0x147435b87830186 0x2dcc3a785c2859f) (w 0x30c3c8892d0916 0xb1c0a2851d1232 0x1d1c0898d928187 0x138c0618e4716fe)) (q (w 0x6c43ad87f3059e 0x147418281890e6a 0x14b433a8813028a 0x1dc44e81e71262) (w 0xd1408987f2891b 0x39c35e831f02e2 0x5147238b7f0e8e 0x137423688ea8227)))))))) (q (q (q (q (q (q (w 0x11a41a289d51af6 0x1fcc27180c282e3 0x1d6c163811302e2 0x227440989310a3a) (w 0xb3c55d40c380ee 0x24c418280c3194a 0x1dc44e8813028a 0x19d4409848d0322)) (q (w 0x1dc44e89310a5a 0xaac18540c383ce 0x8240c48345073e 0x89c6c3880a8227) (w 0x349c089837906fa 0x1cf2089c0c10312 0x24e420f41718e4a 0xa940f683430286))) (q (q (w 0xaac0408a168287 0x1b2433d8171130a 0x1fac27285570eb2 0x2c042b983fc82e3) (w 0x361c28e8171068a 0x5c60a18cbb1096 0xe3c3248d6f0b61 0x105a113c33f0186)) (q (w 0x89c0b842cf8556 0x3040f380c30226 0xa7c69840c380ee 0x30e060867b0186) (w 0x34c2089c25d04fd 0x35aa0b8c29f0cf6 0x310a113c4490c16 0x27d2185c6c11532)))) (q (q (q (w 0xffc41343438a92 0xe62236c903068b 0x1dc3918dd9067e 0xab420b439982e2) (w 0x28c2246c33f1186 0x11141e580530736 0x2142468905193a 0x118c3628a4d137e)) (q (w 0xcfc1cc85bd0f86 0x5c446185fb1bb2 0xcfc167818901ce 0x5c446185fb1bb2) (w 0x24042af839e80a7 0x230c2fd8dd9067e 0x14c63842cf82e2 0x17ec6ec833f059e))) (q (q (w 0x105a029c1711186 0x19ec0fd8a350abe 0x47a167c33f03c2 0x15240f380c30286) (w 0x14c0b8826b00ee 0x50c2924053859e 0xb3c0b8807703ce 0x1c6c060405380a6)) (q (w 0xdfc52840c380a6 0x240c0d283f9169a 0x23bc32489071356 0x1b0451089f50a92) (w 0x2244404818b106e 0xdf404689090fce 0x6820a1c0c1002e 0x190a0b8c189056e))))) (q (q (q (q (w 0x1b0418e89cf058e 0x15244778b9903ea 0x5c4343889113ea 0x30400d81431bb2) (w 0x50e029801700ee 0x17c44f68d9d1aed 0x79e22b844482e3 0x3043da85f11401)) (q (w 0xade040808d010a 0xb3e10782f91b75 0x334c0028c8d19bd 0x25fa19fc1fb0be2) (w 0x182a0f6ccc103da 0xcc2d3439984be 0xb3c6c389fc8737 0x83c16d8ab504ba))) (q (q (w 0xebc56b42cf85f2 0xc9220bc1c3038e 0xb3e16d831f059e 0x1f32246c5750d39) (w 0x11ec567452d810a 0x11e4315455f98d6 0x1f5435244798c7a 0x1ffc0c687b88b4f)) (q (w 0x17ac398418d8f5e 0x17ee2f78a288b63 0x335a30bc54912d1 0x44431b463d8bda) (w 0x190e0c587728c6f 0x2fc22d0c5e90b41 0x17c433946758a6a 0x3ee00880fa8ce7)))) (q (q (q (w 0x317a343c5f11881 0x340aa469d959a 0x1aae0ca86aa82ab 0x177204ac2670129) (w 0x75c02645dd9aae 0x1ade0cd8a56809b 0xb2a1a8c3511c3d 0x17a429d41e383c6)) (q (w 0x14ee00888be8597 0x23ba080c1ab0201 0x3429d46bd95b2 0x1c6e2a48b188a77) (w 0x60a391c51d0f49 0x251c4bd47259292 0xdd41b88d868e63 0x1d060b18a868e6b))) (q (q (w 0x38ca31cc6390309 0xdec0a14745850e 0x15240614753807e 0x1b046e340c3807e) (w 0x2340c582d316e6 0x224447781451bc6 0x294440487e71216 0x3041bc80170036)) (q (w 0xfc03b814300a6 0x248a00dc0c30ea6 0x24c440988fb1196 0x148c02e8922807f) (w 0x24c440987cd11f6 0x245c011867880a7 0x10a02ec5770aea 0x354c007407783f6)))))) (q (q (q (q (q (w 0x2de2061c67b039a 0x50e4778dcb029e 0x1320a2c427081d 0x50c3e1404d80c6) (w 0x62e68b80928287 0x8a418a84591205 0x273c4f8835d08ca 0x2c4c0a781830d82)) (q (w 0x1a0a0e6c991011a 0x7ac36c8447074a 0x2e44ee81b9004a 0x286c69d8183068e) (w 0xcec3f641b99282 0xd741c982291246 0x273c383801b0032 0x37146e386c11282))) (q (q (w 0x6c35285490b66 0x1acc30f43158182 0x23ea207c8a71152 0xe4c1638b73057a) (w 0x2884383835b167e 0x371c3608941139e 0xaf63d084351b8a 0x7c164878b0cdd)) (q (w 0x21d422584e509be 0x22f447887e5100e 0x155c11683dd105e 0x27c43a68b3f0ab2) (w 0x1b044a086bd1442 0x183c2078dc70036 0x1f9a164cdc514a2 0x10d2291c20910b2)))) (q (q (q (w 0xaf435ec5230592 0x2a1408e42bd94a2 0x98c1798792823b 0x9045428a13197a) (w 0x5e40d481c503e2 0x158c23f84bf0c52 0x19ec2a48d5315c2 0x47467d41a98766)) (q (w 0x30c2cf8686823b 0x1bcc68f46d99a0a 0x8d404a8ce300b6 0x158c36c80c31016) (w 0x6441be880c812b 0x28b41e446f39722 0x352469585d51326 0x181c1fa83cf07a6))) (q (q (w 0x167c1548a2b03e2 0x1ec427d47538cf6 0x1dae73483948ec7 0x20422483990501) (w 0x1b043a789850ab2 0x261a1ccc2a30cf6 0x1c5430247738e12 0x10ac2e6841b0c16)) (q (w 0x1bac0a8829c8b9b 0x6241aa822f0dbe 0x3402780ab18d2 0xfcc02d841100c2) (w 0x9cc138822304a2 0x111439987110dd2 0x1124233809b011a 0x84410683cb0b2e))))) (q (w 0xfbc31e872103ca 0x30406182030b3e 0x17cc36c85cf002e 0x25c2d28475077e) (w 0x322433d83c30a92 0xf0c2a480970a9e 0x978cf6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,1982578),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,14966702233),(12,1004408282301333551),(13,1581239),(14,8855455091506279735462),(15,309515236545801054768156917789),(16,117660630597718),(17,133605495619799),(29,114856808354507320143347802),(31,12766281934770598543480),(33,12282405030),(38,53199119357154349924098187),(40,8080381054647694049400),(41,76170960693818624415039520),(42,1288079525166833696),(43,1139543212849496237),(45,8966176088345451774090),(46,1139536614437609586),(56,9335137991416534663313),(59,12282405039),(62,37783101309056311879794717),(63,105563317608481),(65,157240296595488),(67,1072111387911702669827462397966),(74,73450914515725941604737192),(75,73450914529239491615039668),(76,1071980968410489001),(79,8892389112049942503569),(81,65288783350142316842197135),(82,114910240563337),(95,532372856547274895651708911754),(96,1425454),(97,8670974137219241312424),(98,127242468005662085500534803),(99,16107618416),(107,1771099123350495248398),(109,105563586494497),(121,1982678),(123,8892402629997260775591),(125,1071953480082743435),(128,4462667441652123926058495919726737),(134,117657945956491),(137,1071953480082890918),(139,130869503854043088608698382),(142,71939757254718454488228009),(143,981883686357368922),(144,508942495712141344),(145,4169401058205423108110),(148,8781492448434943303819),(149,100066027855899),(157,55314813283370765279035418),(158,66196547657538609962229900),(161,65891770313228460428320800),(162,128657491894475),(163,62870046285209169762017416),(165,7158178969948368552070),(169,11806735945873540644896),(170,8634076146022420242579),(180,436899197002948622),(181,999919526887243932),(184,539798381162802851700182057115),(185,12215091228),(186,64987585169639457189724310),(188,124259243778183),(190,105565598990369),(195,981886983817895994),(197,596756015529632172601532039302),(198,105563586428961),(207,1004398935782244491),(208,10201727009),(210,133606435012781),(212,9003105611887295520943),(217,1071980969417171119),(218,1771099123350495215630),(220,37727687399784885176799559852467408210891295014922),(222,132504641470609),(223,23757406307),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(230,41875611072182788090394346312119574575),(231,12987588775371487281184),(232,873791246241448070),(233,873793445264703622),(234,873797843311214726),(241,71939498793112199188775054),(243,1504264402646474766),(244,1711436585662947419),(245,1324087979945549830),(246,4827792910523117849955081175556268),(247,8781442908838773792903),(249,100616656593031),(256,819750800968704134),(258,1711436585998581865),(259,132506990420137),(260,85772108308513),(274,309519165923793819868781568032),(275,8781713125364493721681),(278,15385679000909204119611),(284,9335124487216131694765),(290,837765199746654346),(291,1080966727188471920),(292,68916999808165584643080207),(293,1053944578930204810),(294,1053944579064422538),(297,1414190210337841178),(298,25942769225122153660684405521057138665577108447258),(299,7121271967702256984097),(300,14362001441),(306,8855405529915917942896),(308,76171182140358783877128334),(310,111234162421339913628229664),(311,1004420377198420115),(318,626471110534501579180253347979),(329,11806790006114720686112),(345,72544183234989031346888736),(347,842273197486686223),(350,623995230677431360751410544654),(351,594281947732481729786116571150),(352,1080969475833340078),(353,122609976393818),(356,41875611072180367951178640852777173006),(357,8892380107049778143402),(358,1414193508872806426),(359,1094477526070411414),(368,837769598330101906),(369,10552519497145680920598),(371,73450914515723742782759046),(372,1071953479747092526),(373,124259780731049),(374,7017998479299053705291418459914246),(375,15643361422852357505044),(387,104581381609606656260014171),(388,12214992912),(389,1292591923504832554),(391,12886392865),(394,4746636033498637976142399694635022),(395,105563586232353),(397,8966117539351071154311),(407,104580717175522187203534930),(409,105565331324985),(411,8892402627794412347534),(412,963873135870058582),(414,122060287795286),(415,8338892193903838355629),(417,14967070816),(418,3948013103322547568654),(419,1080983769819512859),(420,963869287847886903),(423,105565532897432),(424,1071984269831356625),(427,55617266144289887205113992),(431,1094495120471548039),(433,1094502817254269082),(454,10470162465),(456,1022419930287661190),(460,69124744393704259852468230304542711840),(461,1094477526070321287),(462,10201260056),(473,16376553667),(474,14794739153262386675778),(476,16107880560),(486,1468220762355195910),(490,981886983817609243),(491,3948017612972844777486),(495,37783101309056310873284640),(496,7121262966001634525304),(499,1094502817254269129),(500,1080963972637270070),(502,106114214731921),(503,132506319249577),(504,100954161428872561898864654),(505,133606435012778),(506,1135039612953428137),(509,68916815340722098231640220),(510,127558516924591),(513,1585329197751664657),(514,1135039063197065312),(519,70730204092648838742147086),(521,128656552321162),(522,128657491845258),(523,73449143448125039587704966),(524,65893541538462498779037728),(525,8781713157805590659281),(526,12483739706),(527,67404772608979124358602918),(528,307042076882487431396084695084),(529,8375632554165831827623),(530,9298185932832245088370),(533,1071985919098724522),(538,579421831705618373486062075918),(539,1139543212648317101),(540,76473598089726430331551910),(542,589328374371474593181169139854),(544,1504261105521393734),(556,9298212975316300472413),(557,481938492549734414),(558,292764765258956817),(559,35737819103257),(560,5111711971772808855189187672096916),(561,157232310435857),(562,9298212957725321977899),(565,1094499516503900218),(566,70725702632189507657744398),(568,12470512451469814947858),(571,999917329071677587),(572,1139544311086096562),(577,9003105606939157643476),(578,599233709365916789913845137612),(579,1089990970819895442),(580,8781708621217057087630),(581,34458075608697675058839570),(582,130304208887976),(583,999917878961709191),(584,1585388571379499040),(585,68916999835184433292689550),(586,37782510941179011878092822),(587,133605831155925),(588,827030392630063734068028375054),(589,133605831123122),(590,65289853522512868277403784),(593,9664618512),(598,183623811121199),(599,15975754166773079351328),(600,7158165463545855164550),(606,73752592532275843088703636),(609,73451025056554050428428352),(617,1053944579064004651),(618,9003105606937009897652),(619,8855491117550627061856),(621,14362542169),(622,16309174453),(627,1058470172212715693),(630,1085496717980950733),(636,240188176272891670371462545434),(644,56219662734998429764108320),(648,1026919682631073959),(657,10470228001),(658,117659825176744),(660,68916963058801972490772634),(661,1288079524898250777),(662,9664659471),(663,1026926829188128907),(665,133056477577287),(669,73451025178174335816687755),(670,66496823744058005491163275),(671,62126769225745),(672,123314123386405014953541657),(673,3948017612970495574042),(674,481938492617351185),(679,1139544311555875029),(680,10201489432),(681,133606502392010),(682,1094492919501873287),(687,73450434882363977245188246),(688,8412557569709195894923),(690,16242262243),(691,7084391982655930638369),(692,68915671624575129729958038),(695,86447051359340069157986336),(700,15638225118),(707,1589829498441433102),(714,8966117539901095764115),(715,132505111232681),(716,66496823744058005826723980),(717,1621361843598065704),(720,1135039612953567401),(721,131957033337000),(723,76472749431397802342301729),(725,72544220164515873135370411),(726,32644945142686766466457614),(728,1085468127255666827),(729,70730204065627240575270926),(731,133605629862103),(736,118477903405421912725274630),(737,1585320401255899168),(738,4612231007314721120288),(739,4929214864178786508055403566620806),(740,1504298494219067472),(742,596759038692817022555247976628),(748,71939498824637946537509021),(750,8892402621749917139120),(751,1135039063399415980),(752,1441205211435040793),(753,76171219038350535755694252),(754,7932973744041330139274),(755,12986944724889504055321),(762,1876150),(763,8855509136348458303630),(764,13577312604388730609711),(765,1058470171944280203),(769,67103500542408130997485714),(772,594281946330596737477337415706),(776,8855279414832968810608),(779,1094495670428688586),(783,579413972580698003048348516366),(792,8191322759209252225174),(794,1071984267952054441),(795,12885172249),(796,4169401050506291494926),(797,13724936103172250435636),(798,133606435258534),(801,1288077326143430681),(802,134706416484532),(803,138554908508340),(810,1139516818798157857),(811,4612122915974116999197),(813,4612231007314788229152),(815,4929214851785857893864218459160710),(817,122058004938798),(818,1020099166546597742856454406176),(819,544988887400325145),(821,96768768688297),(824,8053596193),(825,96768768483463),(826,1139543762806726861),(827,123615100178949695544049670),(831,14351864145614343323654),(832,1860046026913366058),(833,14499438098204019736582),(834,1504255606821888014),(835,127558516859049),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,4169450602748791087136),(841,100059920646177),(842,3547451),(843,1085463729074946190),(844,4169401058203879604246),(845,8929296112644034846889),(846,8191327264457341853834),(847,8634076146022420430995),(848,3350797),(849,3481873),(850,12886179873),(851,3547409),(852,65289410557456870878118033),(853,292764215570276366),(854,72846193157825370428661928),(855,596756014607177867081553363110),(856,12886147105),(857,8043645193034236928064),(858,37783211944481458322014240),(859,53332488175633),(860,3416349),(861,106394770266968808303108128),(862,41875611072180369058001348054586228750),(863,3023135),(867,3514655),(868,3547423),(869,14647165183078376472610),(870,14794739135668052885538),(871,14499591248083033849922),(872,1801505829296980022),(873,111225787599529898595065903),(874,596756014607177867081553330315),(875,7121262966551994310710),(878,1135026960918650973),(880,2398292928205697581070),(881,119859250659355),(882,3481903),(883,8781668115211508564119),(887,36269877760486248263516184),(888,8412701704141543784598),(889,1053937427674832929),(890,3187043),(891,117660630065216),(892,1017936122473537670),(893,3383611),(894,1026919682966642856),(895,589328073173028348253332357271),(897,333304858486767638),(898,80273610948675),(900,10589525541744720699451),(901,8117432186374928293921),(902,14362869824),(903,15369502753),(904,3547457),(905,3187015),(907,16107307089),(908,1139543212648366288),(909,73450656243293413999018188),(910,14942313105852063088706),(911,15052993570294320398402),(913,8781213191168756293723),(914,292760366205845518),(915,212947450041573385342862573574),(916,176482018394126),(917,3023183),(919,837753100084912186),(920,34155733468816078933450784),(922,139103456157864),(923,4503229787095079488876090271826055),(924,1080944184179867760),(926,810742502202146832),(927,2842945),(928,986391134678147211),(930,1071952929722081295),(932,999917328870596743),(933,1558304301452582941),(936,1139544311555596466),(937,4929222291516864633486029140385961),(938,36574175444396339576037408),(939,80273610948728),(941,9297996768450265366560),(942,2007261),(943,1139544311555612853),(944,8191327264457341984921),(945,3394610782210772647950),(948,65289927079803932852248712),(949,601676641603635984366515388448),(950,32342381650910975959195695),(953,73446855664506345747865614),(955,76473229078276062605328557),(956,53332219740177),(958,71939720181062681064751242),(960,1491059),(961,4612208489316651565088),(963,3416435),(967,229252134223898),(969,1026919683100868776),(970,1558304301049856026),(973,3948017612971300880406),(974,8633918497494601515146),(979,14351864157160289263626),(981,8670960626972128403595),(985,9298140877039728304144),(1003,1957934),(1008,106115020226720),(1012,1818670),(1019,133605831188693),(1020,34156102444244245569462304),(1029,1080988167665213608),(1035,101167352119471),(1036,130857051955366),(1038,819735405792378934),(1040,101167352119342),(1041,72846562074686396581355654),(1042,864771402066083904),(1043,360328654267564046),(1044,333304857480085518),(1050,80273610948704),(1051,1288061931168702478),(1052,1974494),(1056,1292583126337929242),(1058,12987070831177367224352),(1060,8855509137451392761927),(1061,1135006073687965820),(1063,238054401114138),(1066,16913440980),(1067,134702188167317),(1069,1094477526137757862),(1070,999917878961684615),(1071,3579082725447983906838),(1072,1099011914909573335),(1073,1135039612953690313),(1094,85772108242972),(1122,119859653066785),(1123,1441218405574377497),(1125,1558314197728321565),(1134,9335079428127026733224),(1137,9298253513215471616168),(1138,72544183072845146748313632),(1166,1080983763846643793),(1177,1094495120471548102),(1179,869291496649785497),(1180,16913424579),(1181,1504264404458881094),(1182,8892402627796627103889),(1183,1026942225639678146),(1184,3383583),(1185,2629919),(1189,131951596798041),(1190,1288079525166710806),(1191,8228112649719821746344),(1192,1292568830941724704),(1193,175934276116512),(1194,8412692696941886718105),(1196,1585320401054597185),(1198,1135026965348057115),(1201,100617260703894),(1203,8855509137451392762054),(1205,1026940026280878283),(1206,132506990543024),(1207,4787213233618450788608549353701516),(1209,1058448728514674830),(1210,1734183115005916004366),(1211,8412710713539151020189),(1212,309519165923712734181814820878),(1213,11806425149669892284448),(1214,8855419025868775497821),(1215,71939720181063231424790694),(1216,8966090515553142907027),(1218,1288079525166710798),(1221,1491031),(1222,1753270),(1224,12886081569),(1225,8965991420966902775942),(1226,869290946692645017),(1227,981850695974756381),(1228,16309305525),(1229,574470071142725062103885766746),(1230,34156102444244243623182365),(1232,1288082823433101326),(1233,1080994767621005510),(1235,3578961116714783621162),(1236,7084207325725359611937),(1237,481935191867514912),(1238,292760366205812750),(1239,16107069552),(1241,4169401058205691666464),(1242,133605830647955),(1243,1292586425543950368),(1245,2892097),(1246,3579082725450198679584),(1247,3481935),(1248,14020088508102268952667),(1249,2951812344557387202574),(1251,12322934006826255736902),(1252,3383643),(1254,172634801659930),(1256,227051298799630),(1257,3121499),(1259,67405547493827958780666004),(1260,1071957328440713386),(1263,122060556427459),(1266,16913186940),(1267,117660630564928),(1268,589328374592813001318297878667),(1270,100617260753046),(1271,9335079443522806939842),(1272,3416445),(1273,1004386286297628761),(1274,1753184),(1275,68915929865478613935382674),(1276,14315123807345938333762),(1277,14362820666),(1279,16309330098),(1280,8781492448434943303822),(1282,122060220686486),(1283,16241918016),(1284,12886392896),(1285,3948017612969488891918),(1286,1491040),(1287,133055269830720),(1288,133606032531671),(1289,133606502391978),(1290,2398292928205429145614),(1291,1071957328440713358),(1293,3383631),(1294,3579064711052293046286),(1295,55616380669045303061651592),(1296,3416411),(1297,133606435078322),(1299,360326455244308494),(1301,132504440135849),(1302,1139544310817661106),(1303,1134992876058189917),(1304,127556637876399),(1305,100617059385486),(1306,15973507238),(1307,2398328957551801188366),(1309,1094498968963309715),(1310,116560246309013),(1311,119857237196827),(1313,1085463728873414795),(1315,100065759207481),(1316,1085468127255675049),(1318,3481969),(1319,1139544862318362829),(1320,138553096110173),(1321,130857655943341),(1322,3383659),(1324,6494024117452704669832),(1325,2974017),(1327,105565532897453),(1328,999917878961954951),(1329,4612208486566060294176),(1330,65289669010057027776749704),(1335,1094477526070509718),(1337,455616342022563348727372857480),(1338,238048629882912),(1339,8855491099955487432747),(1340,73450656243292862095245459),(1341,83567246254135),(1343,8966117539901095518355),(1344,1071985919098314891),(1345,8892402629995381784720),(1346,1071985919098216587),(1348,1071952929722818609),(1349,3481963),(1350,3948044625223216349210),(1351,139104060407989),(1352,130853629173902),(1354,4612194984015327617050),(1355,3984978645767281827866),(1356,3416427),(1357,8781438401940410212494),(1361,72541157423975902730256406),(1362,1094498968694874259),(1364,4169401060403439853593),(1365,1094495120404332698),(1367,999917328870465671),(1368,68916963067816319242567830),(1369,105565532823704),(1370,1094477526070542490),(1371,8634076146574324023435),(1372,29319845736435871566536763),(1374,1135040711928520914),(1376,1099011914909311159),(1377,3579064711052293357600),(1378,8966117539351138853014),(1379,968376736504135827),(1381,999917328870744214),(1385,1080994767755296963),(1386,999919527894032538),(1387,1094498968359362743),(1389,2398342469449792233486),(1390,9298253504421391925426),(1392,134156727967954),(1393,157783878352922),(1394,139104597278893),(1395,8634076146574324023500),(1397,13356005721448725102666),(1400,3579064711049474424854),(1401,3948044635120968810538),(1402,837748701635239952),(1403,999917328870203415),(1404,1292586425275514912),(1405,3579064711049474424846),(1406,1589821252104175642),(1407,1288061931168702486),(1409,29319845736440269613047867),(1412,1585329197751697440),(1413,1657386792527921249),(1414,61057026490673648194666635),(1415,1085498367919128657),(1416,8966171584196203208917),(1418,1585333595798052896),(1419,119310770569368),(1421,133606435135689),(1422,55616491349509745386070151),(1424,3579082729848245190685),(1425,194068164837408),(1426,999917878962176135),(1427,133603750527158),(1430,109413756493959),(1431,1135040711928479954),(1434,1288077325875019802),(1435,1022435325195247754),(1436,824256049930616982),(1437,534854175943384603354314457224),(1438,1925342),(1439,104581381609640741120475162),(1441,1067475172176052429),(1442,1022423230030520473),(1443,32342123342433154566053902),(1445,14899748960),(1448,1508759207657734176),(1449,3579082725450802528270),(1451,53332488568849),(1452,3579064711052024610830),(1454,8191340772507713495179),(1455,1139544312226996437),(1456,13577366650333239771233),(1457,71939757254709658328088714),(1460,157232310468625),(1461,173181470933084),(1463,15704965226),(1464,1094507216374522057),(1466,1558296054712647739),(1468,360328654267564049),(1469,508947441970790417),(1470,999917878961135687),(1473,999917328870326407),(1474,157788308144220),(1475,32342160285460898355871769),(1477,157240296472590),(1478,1425423),(1480,128655746220065),(1481,157784281120800),(1482,292764764252356630),(1483,981890278393331745),(1484,10552519447661148233760),(1485,414381199000559658),(1489,123616834470152191827386402),(1490,10200997912),(1491,1657421977235554384),(1493,13577366650333239771216),(1494,601707171592830304607492587702),(1495,9335151511563212128460),(1497,34155991687204313848217632),(1502,34156102444244245569650720),(1504,1085498367248244934),(1505,100616656593046),(1509,1026942225639629000),(1510,1950108670390173718),(1511,8966117537701804040339),(1512,132506319511753),(1514,8966117539350199099539),(1515,1085498367919333575),(1517,1071980970558021767),(1518,102266796662930),(1520,1094477525197996179),(1521,1099011913835520147),(1522,1630397080533745738),(1524,4169450606599229603872),(1525,12987052816778589241376),(1526,1089990971155439762),(1529,12885614656),(1532,2974031),(1534,8966198612941329727686),(1536,1071980967940710535),(1537,1139544312159592629),(1541,227054520418318),(1542,37782510941179012280877088),(1545,1558304301117038618),(1547,37783101309046965024325649),(1553,1441187618443493401),(1554,122105197422654854925770786),(1555,102816485294234),(1556,819754099772031030),(1561,8892272008013733568687),(1562,1085463728873414798),(1564,133606435135701),(1566,8892402629996925550791),(1567,8892402596457726746766),(1569,1630361895557619754),(1570,29319845736440270149992480),(1573,869287647553724561),(1574,869294794916208694),(1575,601707171482019217629267410998),(1580,1288079523354746894),(1584,114912589840528),(1585,8966144560948835467414),(1586,1135012671227568284),(1587,873796744135131270),(1588,8966135548799832473746),(1589,1094498968963571890),(1590,1094498968963571893),(1591,73450582456316567458594962),(1592,101167352111254),(1595,8781668101465398689926),(1597,71939425163776185630834822),(1602,1504251209648308238),(1606,130857051480199),(1607,999917878962102422),(1612,56220363783318729667117082),(1613,1657386792259026961),(1614,79172421288017),(1615,4169401058205691543566),(1616,968374537145409671),(1617,1080966175620202523),(1621,1504264404458881038),(1622,9298240007917839073450),(1627,128655344099466),(1629,837768498281513018),(1632,71939498793112749145948328),(1633,37783101309053013345042446),(1635,864790096045736000),(1636,824256600088977543),(1637,1135040711928258738),(1638,1085464278964977830),(1639,102816283992218),(1640,105565532872871),(1641,1071980970490773638),(1642,1094505567106941094),(1644,1071958427885191337),(1646,8634076146023963771018),(1649,1139539913509036205),(1651,1585329197751664672),(1652,14295900304),(1657,138548935098401),(1658,1504261105521393678),(1659,73146875099735434166681735),(1663,1071953480082710663),(1666,1085496717980590253),(1667,8191345281055142944907),(1668,8670969634721742692491),(1669,1067475719515660461),(1671,8781704123665549222057),(1675,8892357580805304238225),(1676,131957033476281),(1678,9298253512116161364118),(1679,1135040711928217778),(1681,1135035757280059467),(1684,134704335896755),(1685,1071953480082833547),(1687,15772401839),(1689,65289927187896921448718471),(1690,1071984816164249742),(1692,1818799),(1693,157233317150742),(1698,1134986279256858705),(1701,4929100957977402469016370397888576),(1707,132507124932784),(1708,1000285777286411089550051131417),(1709,101167351849095),(1710,1288077325338148889),(1713,1080994767620604070),(1714,71939794188743396533059756),(1717,131951059804241),(1718,101167352135855),(1722,98967590600824),(1723,981870491076845706),(1728,1094477526137757865),(1730,589328374592813002418279235718),(1731,124806650757288),(1732,8412557571359201657000),(1735,123615100178949695544115210),(1736,8191345281055143190685),(1738,68915671624569631903293594),(1740,1044953322795352199),(1742,8781492450084345192587),(1746,8412557571909225906326),(1750,235850210787342),(1751,1094495120404078731),(1753,1288077326948761614),(1754,8966189605741135184006),(1756,824254950418882710),(1757,1026919682631098536),(1762,119857236893723),(1763,10552519480646496944142),(1764,579421830598376856809151660046),(1765,119853948862539),(1767,8892375602898583011496),(1772,98967590600800),(1774,1982646),(1776,942176),(1778,14630674522),(1780,100953939833753197487767566),(1786,12483190842),(1790,1094495120404390089),(1794,183623408468015),(1796,1441214007527989280),(1797,175926222970905),(1798,216198623187435542),(1801,122408351372412926619615298),(1802,1441218407722131481),(1805,123315045737123898500644930),(1808,8781474434036165386382),(1809,1585386372356243521),(1817,1071953480082833423),(1818,16175055023),(1819,589330187723269991831885389990),(1825,508942494168465425),(1828,172627285393437),(1833,132506990485670),(1837,950361788171845811),(1839,133056477839526),(1847,1071985917487882413),(1848,1414189110826254383),(1850,12987070839973862924320),(1851,1085496715094909101),(1852,1876083),(1859,8892357563211104788625),(1862,68915671624574030218207382),(1863,15369650290),(1869,1080969470195408960),(1876,14631223386),(1877,1135026965079400541),(1878,16912924796),(1879,14967070902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576335 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5463f280ed10e9 0x34ac6b182a311c5 0x4140fd81c51786 0xeec1e3867b154a) (w 0x5c0bc849b0a9e 0x28c10e834c845f 0x9462c5877d0126 0x1d6c504865b1d59)) (q (w 0x6240d58a5106ab 0x334409981310096 0x34067825103e2 0x5c0bc822f18d2) (w 0xb1c24b83bf0cf6 0x11d431384a70936 0x12e2a78549012e 0x286c5b789c7018d))) (q (q (w 0x94675481cf0e9a 0x3aac5048a631d59 0x11d4313862f0666 0x12c03f854f0a92) (w 0x19bc4ae8b3e8823 0x1d343a789c913e2 0x11d4313862f0d76 0x1fc2a78549012e)) (q (w 0x23418a45cf8096 0x34d41a943158182 0x19ec1fe8c71011e 0x5e40fd81c50df2) (w 0x23f44d5889e8be7 0x26ac49146d9924a 0x64284865b11f6 0x152403f80c10db2)))) (q (q (q (w 0x126c1dd85cf0be6 0x2a94025854f012e 0x8a44d345098822 0x14743f2888f0676) (w 0x116403f80190db2 0x31c410c83528b9f 0x7ec0e286f91a56 0x173c060817907fa)) (q (w 0x104455285090dba 0xeec2a4867b0096 0x25c24d82c70a9e 0x18342bf84928097) (w 0x684674809304a2 0xf1c6c283cb0036 0x32dc14044118cf6 0x152435e45098cf6))) (q (q (w 0x343c1cf45f3871e 0x17cc1be81af11c6 0x361420885090102 0x6be2a483c70cf6) (w 0x1684175825704a1 0x23415e42578036 0x30412b88e306fa 0x25c1e38eab035e)) (q (w 0x34003854f0a92 0x31a406784cb0796 0x11d424d804b0036 0x2e1475641af892e) (w 0x3aa215ec4351b8e 0x19bc3cf8a1b07e2 0x2044b682bd19e6 0x4bc5488267014a))))) (q (q (q (q (w 0x2960eb801b0362 0x3aa432688e510d5 0xa042bf848d0c0e 0xe34049875b0926) (w 0x36141e5801b014a 0x29440eb867b002e 0x92c33540a586fa 0x5c6c280a511c6)) (q (w 0x3406784cb035e 0x12c00d8c69000e 0x125c1e385490cf6 0x18bc24d82c70a9e) (w 0x25c23a8627094e 0x29600d8a0c8097 0x1c1c3f38637118d 0xd6c50686fb045e))) (q (q (w 0x24240a780a51152 0xb1c02588ef1122 0x2832025c5490936 0x6be24d804b05b6) (w 0x1d4c465856102e5 0x1c8c3cf80c71392 0x3ab45b7867b03d2 0x5e4754899305b6)) (q (w 0x189c31783bb078e 0xb6c2a4809708ea 0x6bc2a7849b0096 0x1fc1b582088363) (w 0x1fcc32d87dc845f 0x199c50442bd8fea 0x24c453188b48777 0xeee19982bd0776)))) (q (q (q (w 0x238c2d0884904ad 0x3aac33d83bb06d2 0x6c400b82db045e 0x18bc04b804b035e) (w 0x11d42a7849b0c4e 0x12e2a483bf078e 0x20415e86670c3d 0xda4521869700a6)) (q (w 0x2724197830680a7 0x3aa402981cf0e9a 0x6a4471856114a2 0x164463b81f113ee) (w 0x191c4c98469097e 0x152433d8939165e 0x8bc16f8a110096 0xdd43c9405385b6))) (q (q (w 0x86451a865e812f 0x25c0d7c1f10d0e 0x19ec2e340978cf6 0x167c07b858a8363) (w 0x19ec1ba85d50f26 0xf240d8825104af 0x31dc1e583ab079e 0x12c2a4867b012e)) (q (w 0x14c16d822f1422 0xf2408e8c7a812f 0x19ec11c81b10186 0xb6c508804b0a92) (w 0xf3c4d184ca8187 0x19ec5d783c90c46 0x21fa08eca110b6e 0x193443e88750ff2)))))) (q (q (q (q (q (w 0xffc38141b189ca 0x220c47d892301da 0x19343ec41b18362 0x21fa15ec7f30473) (w 0x193443e8875177a 0xddc409432f89ca 0xaf419788fb0a3e 0x4741de89670796)) (q (w 0x42c50885490cf6 0xf22197c2df05b6 0x30c1978bd104ae 0x14c1178a110096) (w 0xeac0ba4053812e 0x12c02983b7075e 0x14e16f82db0216 0x33444eb8375165d))) (q (q (w 0x4a41b48a3d036e 0x12c33d8561033e 0x24e204bc793002e 0x1e4c04b899306ea) (w 0x5c0d780531422 0x19aa029c67b00a6 0x283204bc6870432 0x18da029c2db00a6)) (q (w 0x14ac69d880906fa 0x22a2061c7e701da 0x1a3c188832d06d2 0x1f9c07680c30d86) (w 0xa72061c8ef10ee 0x130c3768cab0d0a 0xf8445388ab0d96 0x1934196832b0662)))) (q (q (q (w 0x6ec34789bf0622 0x38344ba86c30d8a 0x93c163808d1a76 0xb6c2a480ed032e) (w 0x19ec2c881e505be 0x67e03c80ae82eb 0x11543a587b50ff6 0x16c6f4887d0892)) (q (w 0x9c413982870446 0x1b1451086e5137e 0x1fea0d7c8750d82 0xadc0d78c5906e6) (w 0x15240cb817510ea 0x19ec2c881e505b6 0x82462c87d082eb 0x67c3d641af86e6))) (q (q (w 0x110c34287d10892 0x16c3f683ff0e96 0x9c413982870446 0x1b1451086e5137e) (w 0x1f9404681af0d82 0xb4646800502ea 0x28440fb87930186 0x19ec1e9859103ca)) (q (w 0x14c0bc80170182 0x14e2a482c705b6 0x84c28883750c8d 0x18a425f85890b22) (w 0x12c33d80530c5a 0x30343e040539422 0xc7a061c7b90f9e 0x5d600d89ed129e))))) (q (q (q (q (w 0x13e20cfc14f0f29 0x6440a080570892 0x6be1c281730a3e 0x29344fb8ba70501) (w 0x20404687430182 0x6ee1ff83d709ee 0x82628f838502e5 0x6bc06384530376)) (q (w 0x28347548b6f07fe 0x164c23483af0a92 0x164410981750a22 0x130433d84bf0b12) (w 0x6bc04a8776835f 0x164410985111a3e 0x18b423f84bf0b12 0x14c50885490cf6))) (q (q (w 0x8ec1338a12812b 0x6ee00b8314835f 0x23dc48f89ab1131 0x345c0e687b6849f) (w 0xa44147824f0c16 0x11820e6c08d142a 0x7340c481a1009a 0x7940dd826104ce)) (q (w 0x12c07181af0032 0xebc0ff83130962 0x30450881f50f26 0x6c2c881fb002e) (w 0x25425f847f05c2 0x19ec2a485b700a6 0x16440fa879315ca 0x11fc25f8d2905c2)))) (q (q (q (w 0x14c50885b70cf6 0x2b4c08e404d812a 0x176c2e98d630632 0x75c508867b0bae) (w 0x284c4ec81ba81c7 0x38c1c2825d04c2 0x1b9c19140e38cf6 0x38c3c982eb03ea)) (q (w 0x2844025867b0c8e 0x134313809500a6 0x6241cf807e81c7 0x30450682bd0362) (w 0x371a04bc24b012e 0x327a0d7cdc515c6 0x3aa20d8c8990e5e 0xd6438086c7130a))) (q (q (w 0x6ec0d888908377 0x20404980b50312 0x34d41fc842d0446 0x359420d85531426) (w 0x10e42cf821f0432 0x86410f8133012e 0x2c9c16387930b3e 0x6c62c883cb0b16)) (q (w 0x3040468dc90b65 0x97413086a504fe 0xe146b185cd06fe 0xf2416381b103ae) (w 0xd320d8cb271032 0x6c410e879306fe 0x19ec2c585910972 0x1c508804b0a92))))))) (q (q (q (q (q (q (w 0x31a406780c9001a 0x189c04a805301c6 0x237466841b1809a 0x62c54841bb85d6) (w 0x15e3c9820100ae 0x175402b859f01ed 0x25a02bcbd10792 0x5c12283cb00b6)) (q (w 0x84c10681f10b12 0x16e33d81d705d6 0x291c1c989431b8d 0x24c20785b30146) (w 0xdfc54886a50102 0xe144b384b90376 0x804671811d077a 0x6c402b805b0f26))) (q (q (w 0x284402585490cf6 0x3240068007164e 0x1340718c69019e 0x134597809500a6) (w 0x1dcc458404b8096 0x13649588f71132 0x14e6e383d50305 0x18b202bca8102d9)) (q (w 0x2ce202dc47f05be 0x1344824095841a 0x25e1fb896e809b 0xa12071c06302d9) (w 0x22ba07bc77d0466 0x47647a88970ee6 0x22420c5c67b066d 0x3da0a1c9030286)))) (q (q (q (w 0x3404940f78cf6 0x348c47e41b1800e 0x5c0828db88377 0x7fe33888b4839b) (w 0x23ba100c453104d 0xf8c233420d88da 0x181c30685d51a2e 0x32745bc42138756)) (q (w 0x150a119c9050f86 0x3aa47568b6f0a3a 0x3ab43918b6e84af 0x8ca139c0c71d52) (w 0x8ce477890307fe 0x156214ecb790f65 0xa761ff829d15fa 0x106215bc5630095))) (q (q (w 0x1524352867b04e6 0x9cc51f823285c3 0x9fc01981c70252 0x19ec17080171522) (w 0x31941b082db05be 0xdcc35287350a92 0x4a60258d8706d2 0x1064754812b04ad)) (q (w 0x181c16580170182 0xb6c33d81290c16 0x15241338c6506c2 0xda41b986a50e6a) (w 0x12c2b1804b1b0e 0x5c0488a008253 0xda42b3807f1322 0x191a03fcccf0cf6))))) (q (q (q (q (w 0x18ac265812b8942 0x35dc13f847f0b0a 0x36741b9826102ce 0x12c2a4867b0462) (w 0x3020b3cccf06ea 0x4e403f816704ae 0x4a41ba8549199e 0x283402582b71b0e)) (q (w 0x23bc2a1890280ff 0x2cfc32d803e82cf 0x2340c186c11442 0x30400c8a5102ce) (w 0x15541c886a502e2 0x333c09c807f0036 0x361c09483750a92 0x16ca01fc04b056e))) (q (q (w 0x181c040807f8566 0x6c33d82671522 0x152401f857d053e 0x16ca094c04b1b0e) (w 0x9fc0408223035e 0x13a456e41678506 0x4a40b34171896e 0x152414f803f0cf6)) (q (w 0x1eda094c04b1b0e 0x1ed43d687c7170e 0x15140a78896835f 0x2de20d7c1af0d6e) (w 0x1ecc1ff8d4512ba 0x6be0d784590a3a 0x12c6c3837d0251 0xc2a094c04b0ac6)))) (q (q (q (w 0x22444818b990452 0xdf42d9425791de 0xdf4164429f811a 0x158c1c7829f011a) (w 0x4a414fc0170182 0xfc0258d870a92 0x16144c081c08253 0x2a4413f8033011e)) (q (w 0xec433d801702e2 0xdf41c682b104ba 0x148c0258d870252 0x12c6c3812906fa) (w 0x201c391880e8253 0x181c50681910de6 0x5c2b1827f0afa 0xac412e82670a46))) (q (q (w 0x19ec1be838d19e6 0x6c0258d870a92 0x1b046e2878e8593 0x152404080530b66) (w 0x361c33d85631522 0x4a401f804b058e 0x361c2a4829f0592 0xdf4164803f0096)) (q (w 0x361c1bf804b1b0e 0x181c03f40538096 0x1a9413f80810afa 0xe1412e82671522) (w 0x152400b80530cf6 0x9840258d87007e 0x47203fc04b1b0e 0x30c042804d182e)))))) (q (q (q (q (q (w 0x8ca061c9911ad6 0x4a64778891029e 0x229c457814f0539 0x249214fc991110e) (w 0xb2647e895d053a 0x4a46b5829f0186 0xa1c15182a11322 0x151457a829c8187)) (q (w 0xa741168896853b 0x3aa428e85590e9e 0x89e113829d8592 0x89c0a18b0f0251) (w 0xe4c1948ba28253 0x1484388871f072a 0x11442268a950ee2 0x182c20289050b52))) (q (q (w 0x20cc46088ff0892 0x50e485890307fe 0x20414082231519 0xffc0a78143041a) (w 0x21dc44889031152 0xffc2d4414391de 0x2832106cea916de 0x15f4303822784e6)) (q (w 0x30c12e826704fe 0x361c2a4867b00fe 0x5c029803f0096 0x30a03fc04b0ac6) (w 0x4a214fcd870ac6 0xa7c2b1812984ce 0xa7e0d08d870cf6 0x21d43f286ab114d)))) (q (q (q (w 0x6842ae8257035e 0xa7c0608563011a 0x1fc01f804b0a92 0x19ec09441af80a6) (w 0xfc0258d870a92 0x6bc143807f0342 0x361a094c04b0ac6 0x1f9a0d0c04b04ce)) (q (w 0x21dc45481af8d56 0x182c12e82ca853f 0x80212ec2a10c0e 0x110a0ddc95d0376) (w 0x2e4a100c5a917f2 0x1f944538185065a 0x8920a8c87502a2 0x4740a882258a3a))) (q (q (w 0x97402681430376 0xfc2ae867b0342 0xa842b1807f00a6 0x152402581291b0e) (w 0x23d44cd86808343 0x3b42f084950e0e 0x1c8c3f241bb865a 0x1c8c43e425d8fda)) (q (w 0x114c12e81bb10ea 0x223c11288968377 0x1f740768494844b 0x8940dd886d114e) (w 0x2f343b841bb88a6 0x24943fa8c4301da 0x97647e8885113e 0x247c076851d0f35))))) (q (q (q (q (w 0x226443f87ef11ee 0x62c0a1825d0376 0xa042be822304be 0x19ec0d080810506) (w 0xfc03f80530aba 0x4a46c382a10ac6 0x95a094c04b0a92 0x9720a1c55d0ac6)) (q (w 0x1db420e418b88ca 0x54408e851d07fe 0x15742b1818b011a 0x4a406086b10286) (w 0x1ac401f804b0a92 0x310a094c05300fe 0x3aa45b7864d09a6 0x2344d086c11532))) (q (q (w 0x21f20a1cba50182 0x54643a886b1356 0x117a0c5c0c10286 0x3aa444e8883029e) (w 0x21ac1048b028343 0xffc0d084e50c9a 0xaf47548b6f1412 0x4a40258d870ac6)) (q (w 0x152401f805300fe 0x98440b407f941a 0x4a41c283148253 0x302094c5631566) (w 0x248c11689ab0732 0x285c06041bb91f6 0x1dcc1438081011a 0x12bc3d442098ed6)))) (q (q (q (w 0x6ec104803b11ee 0x38cc505403b8cf6 0x3040a781fb0186 0xec00c88a7115e) (w 0x22742a486dd0cf6 0xee49885630762 0x8920ddc0c3102d 0x134148845312f2)) (q (w 0x2e2a026c08d023a 0xb1c383831f1282 0x196c3f285cf1c2a 0x1ac436c80191356) (w 0x8262e2888e823b 0x196c22c808d0239 0x30400c86d90412 0x1ac401d8ab30376))) (q (q (w 0x1bfa01dc5490ac6 0x30409d81fb0186 0x22444548257029e 0x4a42b1803b11de) (w 0x15742a4867b0d62 0x19e406181128077 0x342c0fd89ed0c42 0x16dc2a4867b0ac6)) (q (w 0x1fc01d8105002e 0x12c6c3803f00a6 0xa9c33d81ee8077 0x14e07f8a1e807f) (w 0x1da203fc1ab0ed1 0x6bc43b40c392aa 0x44e45489050522 0x13612b804d0db1)))))))) (q (q (q (q (q (q (q (w 0xe4c383808d0371 0x1c1c0408c0a823b 0x1d40bb83930156 0x112467484a9070e) (w 0x4741fa860d0426 0x12e41e981d1009e 0x86c00c858f0796 0x7b40608327043a)) (q (w 0xc8c310862505ba 0x19ec04a832514de 0x15c41d885b70a92 0x7d4182820303ae) (w 0x734358804b056e 0x1a44127404f8076 0x6402686790b7a 0x216c060862104ae))) (q (q (w 0x86410e8d2b063a 0x131459b858f0b3e 0x7340fa86b1009e 0x15742db85490cf6) (w 0x13602582b70076 0xadc12b826b0316 0x1524025855d0d62 0x3b41ff8638809f)) (q (w 0x68208ec8b10fba 0x1ed2094cba50c9a 0x327c3bc80811536 0x21ac27283ff029e) (w 0x21d443e87d910fe 0x2824094888310ee 0x13c06081f10d62 0xadc01d85490cf6)))) (q (q (q (w 0xa9c184404f809a 0x4a604080850506 0x31c5b784530689 0x1074754814f141a) (w 0x14c0e141298252 0x19cc0238d2b0cd6 0x264435281a1854e 0x5c68781f10252)) (q (w 0xec42a4867b009e 0x13402582b70076 0x1a940d086b0809f 0x4a60f8867b1322) (w 0x68650682bf1d51 0x11fc2bd84cb09a2 0x19cc02381c30442 0x1794094804d0a92))) (q (q (w 0x2041d88d2b0cd6 0xadc01d81f10506 0x29ca0d7c67b0096 0x5dc09941b9836e) (w 0x6e40d084d11a66 0x6bc04981b1008a 0x19ac14185e50102 0x1342a4867b1a56)) (q (w 0xec15b812903e2 0x6da0d7c04b0762 0x12e409a813302ee 0x85c153858f098a) (w 0x7c433d81af0432 0x19ec11341778076 0x3aa450d8440835f 0x1acc0a9870716de))))) (q (q (q (q (w 0x6bc1bb84d704a2 0xa1c10c858f0796 0x13c02685490cf6 0xec15b812903e2) (w 0x1c5c0bb804b0762 0x10640b489f282a7 0x89a0d7c549111a 0x6840d781b986ee)) (q (w 0x1c5c0a982830102 0x13c02685490cf6 0xec15b812903e2 0x4a60bb804b0762) (w 0x2dbc0b9845b1d51 0x6e40bbca0d02a7 0x19ec15382830102 0xadc0f8804f0a92))) (q (q (w 0x4a6094804d0076 0x71c049807f02ed 0x163c6cc80810972 0x86c1a7843d1a56) (w 0x19ec0948215043a 0x13c02685710a92 0x12c15b803b03e2 0x229c08e88ae809f)) (q (w 0x29d4399407f90da 0xa4409088751bd2 0x1ac4089807f08a6 0x1c1c705411d8a92) (w 0x1fbc43f856f1282 0xadc2a4807f023a 0x5c06081130d62 0x304046804d009e)))) (q (q (q (w 0x1d4c5c6404f809e 0x12c1d88571009e 0x282203fc03b056e 0x44e3ac8711072e) (w 0xccc08986bb053d 0x15241fa82870576 0x54c20c41138d62 0x44c1bb86b10a92)) (q (w 0x13c3a9804d002e 0xec15b83b10ae2 0x95a03fc07f0096 0x5442ae81138286) (w 0x30400b86b100fe 0xec42b8804f0ea6 0xadc025804d0076 0x19540c5404d8a92))) (q (q (w 0x372c100404f8036 0x16f4046804f1206 0x5c224836d0182 0xfd410387530b2e) (w 0xae42b8855d0a92 0x13402583b10076 0x392027c04b0ac6 0x11409984cb08ea)) (q (w 0x24c0d8817107a6 0x34ac14185e506c2 0x19ec1c584230cd6 0x2d141f681d70762) (w 0x5c152834b0096 0x38da022c03b009a 0x1fe0eb867b0846 0xa94022836d0ac6)))))) (q (q (q (q (q (w 0x134025803b002e 0x4761b6804c808b 0x30203fc2a500fd 0x148c0a881138226) (w 0x47403f80c10702 0x12c2ae8549056e 0x114026801b0076 0x152400d8112823b)) (q (w 0x1142ae854902a2 0xec03f80c10036 0xaf201dc04d0096 0x11401d8a0d032e) (w 0x2dba01dc04d0036 0xc1c10680c70b7e 0x3aa43a689c914aa 0x8bc1b58a51039e))) (q (q (w 0x114027855d014a 0x1524025804d0036 0x12c2b1803b023a 0xc7a022c36f0077) (w 0x18ac025c4c105f2 0xec50682d30602 0x13e15587e0809b 0x1fe01d837b1d59)) (q (w 0x2272089c3010075 0xd9c1bc82e30e12 0x220c3f9819701da 0x4a6326811d91f6) (w 0x1d3c1b3822d10d5 0x1f640cb84e5108a 0x1fc08e812910ea 0x47601d8549009a)))) (q (q (q (w 0x18344cc857d02cd 0x2c2422480c7055a 0x232c4e4874d0ab2 0x3aa40b981a916de) (w 0x19a4528804d0cf6 0x5c1bc836700fe 0x152401d8113023a 0x624027838c80ff)) (q (w 0x47400b837900fe 0xbfc4eb404f8076 0xbcc03fc62b05f2 0x158c113411d8076) (w 0x18fc4eb8b2f0253 0x47432082fd0606 0xabc01d85490cf6 0x44c03f4143802e))) (q (q (w 0x1304099407f85aa 0x137401d4113896e 0x4cc17f81128267 0x2a401d82f90076) (w 0x12ec09b40a98286 0x130409a4143825a 0xc0c17a862b096e 0x4720a1c03b0286)) (q (w 0x2a602780a9036e 0x3ab475486b51411 0x1524054862f0c7e 0xa1c352804d0076) (w 0x1fc01d40a9809e 0x36607f80d880ff 0x9ca0a8c7831d59 0x4c467f88230ac6))))) (q (q (q (q (w 0x275c316815109a2 0x19ec31782f70606 0x1a94026803b03b2 0x152452880a9002e) (w 0x54602781b70286 0x19ec41181a904e5 0x13401d81d90a92 0xb4015828282a7)) (q (w 0x1c5c14e402b8cf6 0x54401588230352 0x7642a4867b0286 0x5c352804d0076) (w 0x13c0db807f0152 0x4bc0158152805b 0xbec31584b70982 0xec01682fd05e2))) (q (q (w 0x13c0db80a9002e 0xac31f811c8057 0xae027803b036e 0x15643a68a550419) (w 0x2e6c5798896805b 0x61a016c02d123a 0x904527802d0566 0xa041e481d50446)) (q (w 0x44c05180490082 0x11a425b84c108fe 0xdc417c82ff0aba 0x1d44516862b0b7a) (w 0x152433d82f3151e 0x13401d81e10b6e 0x2a400b804f0d4a 0x4a2016c3b30056)))) (q (q (q (w 0x754695857d0bc6 0x5a03fc1dd0ce6 0x11fc5f141138352 0x44c03f411d8076) (w 0x5c01d85490cf6 0xb41d9802b0152 0xb541aa402b823a 0xec0158629058e)) (q (w 0x294402786a5009a 0xec1808549005a 0x11a404687628057 0x6a457081410182) (w 0x3aa41dd862f02e6 0xac02786a5009a 0x232a016c54914a2 0x5cc5b783930e7e))) (q (q (w 0xb47548ead1412 0x13c19986a50a92 0x296c106402d8056 0x157450485630726) (w 0x2a3c3a885bd0666 0x16dc2a4802d05e6 0xac02786a50076 0xb6179803a8057)) (q (w 0x304c2348a2316dd 0x114015407f89f6 0x13dc1ff846a808b 0x46437740a996ea) (w 0x1dac32d820b061a 0x3ab450482530726 0xb942b1814f041a 0x155c20e894d0aba))))))) (q (q (q (q (q (q (w 0x1b2434a8a8b0e9a 0x2a43a387431392 0x18ac23480a90e7e 0xac1c1802d0c52) (w 0x152401d804d009e 0x274c0f440a9808a 0x3ab420e814f00fe 0xe0c01680a90c5e)) (q (w 0x11401d804d0056 0x3ab2016c5491d52 0x13401682c30a3a 0xb601d802b0706) (w 0x37c09982f913ad 0xac01681890d62 0x12a015c03b009e 0x137401d802b05a6))) (q (q (w 0xaa4356402b8076 0xee0158e34805b 0x1162da848d0b75 0x84025c01b1319) (w 0x3340e3862c8043 0x1034264850f18ce 0xac30b847b164a 0x156c2278e1a809b)) (q (w 0xf7412a404f8aae 0xdb41bb80da80ff 0x44e02d8cd28153 0x47609a82fb025d) (w 0x19ec040808d05d1 0x4ce033843a8253 0x203a0a1c1991c85 0x1fc2ab4151831e)))) (q (q (q (w 0x1d341ca83930ab2 0x1b044a086b90e0e 0x22d409f813a80ff 0x39c409889d0036) (w 0x204c44e813f0302 0x840158ddc82a7 0x4fc0a98883166a 0x20dc5c68813113a)) (q (w 0x8a0a9c813113a 0xac41c41679556 0xb7406689ec82e3 0x61e2b189b482ef) (w 0xf3c58d869d1031 0x62e2f685630056 0x19f20c7c9bb0525 0x2dac1ae41a18056))) (q (q (w 0x6be1e58dac8353 0x33520dbc6491169 0x152418d41b98bda 0x30e458d83c88377) (w 0x73e0a784fe839b 0xd5a0e8c00719ed 0xa8c66641d58682 0xa0ecc1f90462)) (q (w 0x2af459241dd8c92 0x32340fe85f683df 0x162c10e8d6283f3 0x143c3ae8860840f) (w 0x2632104c47b0056 0xc14328800302e2 0x6860d08002841b 0x34e20b8c1710005))))) (q (q (q (q (w 0xac2bc42138056 0xde41be8012842f 0x6ce2f881b28437 0x20413b85330889) (w 0x8963958c9a8443 0x2d4a113c2870bb9 0x145428783f90a2e 0x1d34248850a845b)) (q (w 0x60c413894107f2 0x30fa117c22d0272 0xbc44f642318bd6 0x94633b8540849f) (w 0x28c471a84c50219 0xb1466386010682 0x27b400d85b91cde 0x35b466c81fb04fe))) (q (q (w 0x28cc033808f0be2 0x326c2c98220821b 0x6c08688248443 0x434083870c821b) (w 0x283a086c9ed0036 0x3440fd80bf1446 0x43412088251146 0x283a068c01b13da)) (q (w 0x34401c8ca10372 0xe60fd801b13da 0x9fc600821d1a95 0x17c40fd801b102e) (w 0x331c1318a1281a3 0xb4c06882190dfa 0x6c456863d0ac6 0xe6503803903f6)))) (q (q (q (w 0x3462bd8d190995 0xe600d803910a1 0x2aca086c19308c5 0x6c12581d301fa) (w 0x6e600d8a068327 0x1bda112c22503cd 0x22d442881b90076 0xb4c016403b8036)) (q (w 0x1c32016cd6d102e 0x27b4518862501a2 0x209467f8c01006a 0x21442f881fb1a56) (w 0x36ca068c01b0372 0x229c49988a51322 0xf2c3648a1b19ea 0x326c11287850ef6))) (q (q (w 0x22c422b85931a32 0x100c454424b8f72 0x286c3a688b50cba 0x28c41e5822503ce) (w 0xe445782870496 0xec45888510372 0x6c4068801b0f72 0x264423140d18076)) (q (w 0x115c2e487330d92 0x31c4073803b1162 0x1ee4068881704ea 0x331a01dc01b10a2) (w 0x205c169803b04c2 0x6e442880d11ada 0x2aac452403b8036 0x22d4621864b114e)))))) (q (q (q (q (q (w 0xf2c0f3872d1532 0x2cb4633806900da 0x8542ae8a311ada 0xb1404c80950432) (w 0xe445788a31162 0x96c11187b90372 0x7ec01d82831466 0xe600d88510be2)) (q (w 0xe41548043198d 0xec1418a3304b6 0x6c42885f103f6 0xe404287b88073) (w 0x1dc66340398036 0x6c42882a1054e 0x2fc386403b8072 0x34ac339882505ba))) (q (q (w 0x6e401c803b04fe 0x228c42881fb0be2 0x17b46da40398036 0x1fcc00d82388077) (w 0x25043838e0880db 0x146428d89f880ef 0x3460ce87e68133 0x1320dccc6b0005)) (q (w 0x1b43ee404d839a 0x66c484406d81a2 0x18b400140d18f9a 0x8961b389e883cf) (w 0x204c47d874b1419 0x29d43a342399246 0x89445a8239062e 0x377414381f107e6)))) (q (q (q (w 0x17c451980fb050a 0x56c0b180631236 0xe6c3ab40fb80d6 0x6645d9422582ee) (w 0x1f342c989290e2e 0x24472f83270d5e 0x1d5c01a8d5b1942 0xa1c11280f3158e)) (q (w 0x28cc0fd803904fe 0x3ec2f8826b1236 0x3774109898c81f7 0x133a07dc0fb0427) (w 0xf4c14286250062 0xd943ab81fd02f2 0x37744c68be10056 0x36220fec5f101f6))) (q (q (w 0x424650809504c2 0x3cc13f8ac70eae 0x17c40fe8ab503f6 0x35d20fec0fb1236) (w 0x88204ac09504c2 0x6143628a4d137e 0x24a422b809501ce 0x7ec48d86d505a2)) (q (w 0x1f340cc82870102 0xd941358039011e 0x2ad451981fb04fe 0x84c2f881fd01f6) (w 0x263207dc23f012b 0x33720ccc01b08fa 0x3400d81991d5e 0x333c746419982c2))))) (q (q (q (q (w 0x3bc44187f305b2 0x7f648d80e701f2 0x9d440b870712a5 0x61404a898b1282) (w 0x152447581ff03fa 0x2040cc88b502c2 0x1204079419981f6 0x5840cc8cdd08fa)) (q (w 0x1d5a0ccc0fb001a 0x2d720fec091011e 0x6ec23d809300ce 0x70c13a8c008427) (w 0x235c04a823d04f6 0x84c110c0fb0aca 0x84e0cc81fd0a92 0xe6c0e1422581e6))) (q (q (w 0x235c04a898b047a 0x84c47582250473 0x85c2c741998332 0x8e401a88eb02f2) (w 0x8f413d81c304f2 0x6c446b80950442 0x2b1c6ee40358136 0x6bc51541b181e6)) (q (w 0x1c8c62189290ede 0xddc2ec855d1262 0x9d413c81b10226 0x246c04a822304f6) (w 0x116c409809107fe 0x248c040819911f6 0xd43e681fd01f6 0x6401c40359212)))) (q (q (q (w 0x78a04ac9e70033 0x3ee33d82a70542 0x118a089c67b13b1 0x2c320ccc455136e) (w 0x284c00141af811e 0x78e23d80028363 0xa0fec2d30005 0x18a4001421385ae)) (q (w 0x8863158002842f 0x1912112c5630005 0x264c00142398c1e 0x94e30785648497) (w 0x121a12ac6250005 0x11d400142578c1e 0x976240800284b7 0xa12fc47f0005))) (q (q (w 0xb6c00142638c46 0x9d616e800284e7 0xa13bcaab0005 0x2cbc001427995ae) (w 0xa76537800284f7 0xa14fc54f0005 0x1fdc00142a596e2 0xace5af8002855b)) (q (w 0xa15bc5530005 0x183c24242b99266 0xafe2418002857b 0xa161cbcf0005) (w 0x2ff400142c597aa 0xb2e24b80028593 0xa168ca7f0005 0x31b400142d398de))))))))) (q (q (q (q (q (q (q (q (w 0xb5e627800285ab 0xa16ccccb0005 0xd7c00142db9a3e 0xb7e430800285bb) (w 0xa170cac10005 0x360400142e390b6 0xba649c800285cb 0xa175cdaf0005)) (q (w 0x37f400142f586c6 0xbee631800285ef 0xa17ec3e70005 0x1d7c00142ff9806) (w 0xc261f98002860f 0xa185cd1d0005 0x183c079430d8b2a 0xc4626a800281e7))) (q (q (w 0xa173c2e70005 0x2a9400141a5834a 0xc5651d80028627 0x19d218bca2d0005) (w 0x9f400143198c1e 0xc6e29d800284fb 0x1a6a191ca790005 0x26d400143298c1e)) (q (w 0x8e01180028657 0xa196c5550005 0x2c44001432f975a 0xcde30b80028663) (w 0xa1a2c71b0005 0x183c72f434f964e 0xd5e55a800286ab 0xa1acc63d0005)))) (q (q (q (w 0xb3c001435f882e 0xd863078bec859f 0xa1b1c55f0005 0x27fc001436588f2) (w 0x59e0b3800286f7 0xa015c02b0005 0x62c001405b80b6 0x61e0c380028317)) (q (w 0x7420e6c1cd0005 0x2b1400141d18c1e 0x5de0bb800286ff 0xa0f7c1ef0005) (w 0x6ec00142098412 0xb601680028377 0x77201dc03b0005 0x13400141dd8c1e))) (q (q (w 0x1364cb89088007 0x3a1c5c1e319b9 0x67a1c7c2a70542 0x114c561439188d2) (w 0xe6e1de8b168733 0xebe6ae84d915f1 0x21da1d9c19110ed 0xecc3fd43bb8336)) (q (w 0x4dc4aa898c8767 0x624438887b026f 0xf5e349886c87ab 0xf541eec0df0dae) (w 0x62405680b300f6 0x5ec1d943d58766 0x21c443d813702f7 0x1b5a09bc4330312))))) (q (q (q (q (w 0x2ac1d983d706f2 0x4de0c483d5026e 0x29c349839f10d9 0x2632053c189026e) (w 0xc41d9881d00a6 0x14e09b8189025a 0x43c0bf878102cd 0x3403a806700c6)) (q (w 0x624096803100a6 0x2d2018c1370766 0xc4053818902f6 0x14c1ee83b280a7) (w 0xd2c62640318062 0xc601883d70766 0xf5a029c2610711 0xbe41a640a7989a))) (q (q (w 0x11c05383b2821f 0xeec3da40318062 0x265461440318062 0xecc0c4837906fa) (w 0x4de1638220814f 0x21dc01881970fb1 0x21b419983928063 0x131a199c03102f7)) (q (w 0x2f5c5e0434b8a92 0x444d488c2869b 0x54061439f8016 0xad403c80b48187) (w 0xece3258258856b 0x215c07280cb03cd 0xd12065c4a70606 0x14c429a81cd10f6)))) (q (q (q (w 0xbea072c87110f6 0xb4c0dc832b019e 0x1ed474380ae85a7 0x21ec229845510fe) (w 0x13bc17e858c815f 0x40c01b82b90596 0xb4c287816305ae 0x78c01584cf10f6)) (q (w 0xab40f1827a806f 0x1d644278ab085fb 0x21dc17e85570a6a 0x58c16b82dd09a2) (w 0xb4c0f1802b0062 0x82409c851710f6 0x10b40578ac28413 0xb2c4b583c910ee))) (q (q (w 0xb741e8802f09a2 0x58c1e582d70376 0xcdc287803707f2 0x6e416a82d30412) (w 0xac43d88710062 0x894573402f83c6 0x78c0158b82806f 0x40c1cd8036815f)) (q (w 0x78c01782dd015e 0x1df442640378056 0x20a42c08081011a 0x12841e4840706c6) (w 0xdfc11083cb07ca 0xc3406680d3099e 0x4e40358037103a 0xc419b850f07f2)))))) (q (q (q (q (q (w 0x78c015887b10e2 0x18bc09b4037805e 0xc4435878306b6 0x2bdc42f40af910a) (w 0x2bc1628163038e 0x27bc5e581670272 0x145c01781e30056 0x339c3ac869508a6)) (q (w 0x21c443d803710ee 0x213209bc03109a2 0xdb469c886d1c12 0x1c4424f816f0a8e) (w 0x134443b8ce70eb2 0xdc09b83bd0062 0x73443e416f8056 0x221413b83f915d6))) (q (q (w 0x5bc3fd853902be 0x1d3452a802f0aba 0x1344438887719ce 0x21ec01b83bd0062) (w 0x89443e416f826e 0x21fc2ae888515d6 0x16bc11486628413 0x157410480e510fa)) (q (w 0x339c3a68a55005e 0xdc01884d110ee 0x21fc0b7886b0056 0x59c09c885e81cb) (w 0x2ac407380e507f2 0x21fc2298137077a 0x145c0f1802b0062 0x39643d803710ee)))) (q (q (q (w 0x39c5588535015d 0x78c01581390302 0x155c3ac86950d92 0x1344018887b10ee) (w 0xcca057c0370a2e 0x145c5ab87b5127a 0x9dc56a83f912aa 0x78c01580af05ea)) (q (w 0x155c3ac8711127e 0xc4438887b10ee 0x17a401b851709a2 0x24f40bd40af81ca) (w 0xbd44aa8b570f6a 0x24fc1fc85030852 0x21dc2ab87590e22 0x1344018887110f6))) (q (q (w 0x3942f480370a2e 0x23461f884c826f 0x60c0dd8aaf0f6a 0x2d7409c81c70d6e) (w 0x2bc09b8167058a 0x78c01580e50bd2 0x155c3ac86c9005e 0x145c268803110ee)) (q (w 0x89401740af806e 0x1ea43648afe81cb 0x39c28b80310cde 0x25dc3fd802b06fe) (w 0xae41e789ef110a 0x21c401b887b015e 0x884163801e826f 0x21e443581370c5e))))) (q (q (q (q (w 0x1fec0f1886f1036 0x27bc442887712ee 0x21ec05782b9079e 0x213200fc871006e) (w 0xfe40338703050a 0x55440e8b5d05d6 0xc40728585003e 0xf2c16e802f03c6)) (q (w 0x2bc1bf80e70572 0x2bc15c85810056 0xd341e4401f805e 0x89427685cb0566) (w 0xde36e8908805f 0xb8416f834910f5 0x15dc0ed857103c2 0x21ea057ce7903be))) (q (q (w 0x15cc2b8865107fa 0x15c471a8dce81cb 0xafc01581db0ae6 0x15c40578e7905c2) (w 0x3a3a057c3c70aee 0x4de0f0837b1cb6 0x17ac3028c331aad 0x15d42b983c50782)) (q (w 0x1c1c387839482ab 0xdec1638e710df6 0x77c0f081db198e 0x35944878e790182) (w 0x15d42b88d57050e 0x5540ef80af112a 0x17415f40af8bd2 0x78433c83870a72)))) (q (q (q (w 0xf1c0ef85770ae2 0x359202ece790aea 0x77c2ba85710bda 0x3941fe813682ab) (w 0x3962b9857102aa 0x15cc2b883fd0be9 0x30438783de826f 0x212c072890f026e)) (q (w 0x7840ed8cc700ba 0x2bc489890103be 0x15c473c82e080bb 0x1762fa805d0aee) (w 0x17602e801b0be9 0x2102057c9a91069 0x5fa072c94d029e 0x14f2030c06100d6))) (q (q (w 0x184352406b8356 0x84429740618312 0x6b41558d2b0156 0x1e0202fc05d00be) (w 0x1741e441378036 0x5be02e896a82ab 0x27ba0bdc05d12a9 0x1744b341ab80ba)) (q (w 0x4e02e8012835b 0x22007c05d001d 0x17449f400980ba 0x76e02e89768377) (w 0x1bc20efc05d0591 0x17466041e180ba 0x84602e8d888413 0x2ac2110c05d1b29))))))) (q (q (q (q (q (q (w 0x1746d242b380ba 0xb1602e82fa857f 0x36ea164c05d0ad1 0x17421242cb80ba) (w 0xb8602e852885af 0x10f217ac05d0645 0x17412442fb80ba 0xbf602e8d168493)) (q (w 0x1bf2181c05d07f5 0x1740f6430d80ba 0xc8e02e851083db 0x73204bc05d012d) (w 0x17410d41cd80ba 0xe02e80028437 0x9f207dc05d01f5 0x174016427d80ba))) (q (q (w 0xcae02e838e805b 0xb4a061c05d0185 0x17401742d380ba 0x17632488d4805f) (w 0x73e1d383a5039d 0xb7c0aa84a50005 0xe11282a509da 0x2d42152c64d11a9)) (q (w 0x200449d84530346 0xe8c28b85391182 0x192c46a41a3874a 0xb0a1a2c8b90667) (w 0x68c55b87051c46 0x22844648aeb11b2 0x1cb454c84530036 0x24ec3a48a1b0e9a)))) (q (q (q (w 0x23341d183a51182 0xa94437802b0752 0xc220d1c34503c6 0xc5438282eb081a) (w 0x21bc3a481a3044a 0xd140f1802b054a 0xd1661a88528347 0x1adc3dd8829011a)) (q (w 0xe941d1813900c6 0x6c450819d0346 0x18e46082a510de 0x6643dd87030689) (w 0xb1413b80e700ce 0xe941d1819d00c6 0xa94437801b1142 0x18e17581a31182))) (q (q (w 0x2adc68487ab0c05 0xac00680630a2e 0xe84001406383c6 0x1d2443740038346) (w 0xd1601581e3054a 0x133c5a184271879 0x41c18a85e90826 0xcdc00183450e0a)) (q (w 0xac0d182a510de 0x2c82001c06303c6 0x17a42688801044e 0xe8416182f502b2) (w 0xa94437801b1142 0x145c01581a31182 0xacc29b81648347 0x2abc08482c5053a))))) (q (q (q (q (w 0xac152886f0e0a 0x68c001806303c6 0x192c45c40038006 0xe46a800300c7) (w 0x59646a817100c5 0x2a2c57582251191 0xc2c09c84ff0e86 0xe9c1d483a5059e)) (q (w 0x21bc1398165119a 0xc45e88d9054a 0x23c0a58a328347 0x14fc38187bb10a6) (w 0x41c3ef8705032a 0x68c07381050212 0xe941d183331172 0x21bc00d88a10742))) (q (q (w 0x52e0b288cd054a 0x2a413e870310a5 0x424083870506ee 0x21bc1d283a3020a) (w 0x18c073814b054a 0x160c0d040a991aa 0xdd41914165853a 0x83c0a58165060e)) (q (w 0x2a414e8273063e 0x235403182a510de 0x53c4e68a3280c7 0x381442987470d2a) (w 0x22f40e78743137e 0xe8c03188890006 0x2a6152886f074a 0x111c3968a21039d)))) (q (q (q (w 0x18c44480a90102 0xe941d18003117a 0x1d140c2400380ba 0x17638886c9072e) (w 0x18e328802b0129 0x18e031801910d9 0x256044814d0305 0x2a600180e91b1d)) (q (w 0x2040948c2701f5 0xf6c02c872681d3 0x48c57d80b9004e 0x114c04689b30d32) (w 0xac2a540278006 0x48e4a8818280b3 0x1c92094c2471131 0x25cc13f8081050e))) (q (q (w 0x7ec1358039047e 0x11cc0aa414b8bde 0x68612f81c282cb 0x323a0d1c015073d) (w 0xac5028155039a 0x132442e81a0839b 0x77a0d0c02b140a 0x141e9818b1072)) (q (w 0x7c4165418b8056 0x15fc38c85ab1aca 0x10dc2d541cf8bda 0xe6406341df877a) (w 0x8740968189141a 0x77c165859f043e 0x3241e581cf06b2 0xc4c0f384cf0426)))))) (q (q (q (q (q (w 0xe6c268825f00b6 0x109c20581a10386 0x10ac2e882b707f2 0x281414f81cd077a) (w 0x62c2f682250056 0x4b60158b3c8193 0x1b243a68beb02a5 0x820a9c7331436)) (q (w 0x54c64241a18c96 0x14b409f84550ef2 0x8444e88130f9a 0x192c1a1838d0a92) (w 0xe20a9c5490042 0x200c3fd83af0526 0x1d6438885490042 0xa4c00c41cd8ab6))) (q (q (w 0x190c445886b0036 0x843298711039a 0x156c3ac86c90a92 0x280471082ca839b) (w 0x20404680c101d2 0x19ec52940e98cf6 0x77e19680c6839f 0x90c2f682251959)) (q (w 0x5840b18738841f 0x1b1c04688368427 0x61c53b835d0e02 0x58440788990272) (w 0x3040ac88b102a2 0x6c0634151935e 0x5444f680c682c3 0x33606980cd02c2)))) (q (q (q (w 0x104a069c5490771 0x2b5428a8151844a 0x334006825d062a 0x11f413281e0843f) (w 0x87c32781e191ce 0x334006887f01a6 0x9dc56a815081a7 0x239c12e854905a6)) (q (w 0x34c18286530ca2 0x21fa069c0cd001a 0x34328864f03c2 0x91c3ce4151819a) (w 0x239c2a4838a83c3 0x8940f0887f0ca6 0x544125825d03ce 0x3340068015000e))) (q (q (w 0x67448240cd81a6 0x54607f82b281a7 0x2a20f0cd0f06a5 0x2e3210fc181012a) (w 0x1c1c4a0818313da 0x9d418f83270726 0x241400d88b1033a 0x1714495422781fa)) (q (w 0x41c4948631062e 0x33447b802b04be 0x6c458819d04ea 0x31c1dc8227120a) (w 0x8fe12f80d8844f 0x1a2a12ec0030d11 0xc1da42658006 0xa76001871c84fb))))) (q (q (q (q (w 0x1c7a14fc00313f1 0xc36742a58006 0xade001867e8567 0x384a161c0030d05) (w 0xc3d342cb8006 0xc1e001842085eb 0x13a185c0030a81 0xc03f404f8006)) (q (w 0x266001809880ff 0x34ea001c00304a1 0xb3a128c0e71726 0x94612883930e52) (w 0x2c8a189c2130589 0x145c43f855714f6 0xb1428781090206 0xb7426881e30056))) (q (q (w 0x42419242dd833a 0x40c5c1431784e6 0xb7409c845f0fde 0x21fc48281611162) (w 0xac0f18aaf062e 0xcac2f8831a85bb 0xf2c38180c1184e 0x2d5c0bd87c90696)) (q (w 0x145c1ab80d30216 0x2b5407382eb07f2 0xc4c39c85150a1e 0x233c48282dd0426) (w 0x78c0b088b10056 0x67445840d3819a 0x25f4505410b920a 0x4e4308891f011a)))) (q (q (q (w 0x91c167812d0182 0x34c47b81df018e 0x34e0b0810b120a 0xcd419d86cd0da1) (w 0x26b4128820b0512 0x3043f7808d032a 0x31c1828247020a 0x58445880d301ce)) (q (w 0x34e255883f1222 0x620b0c3390041 0x17bc24440198036 0x6660cd8198832b) (w 0xb9a0cdc197075d 0xac19741df8056 0x7e62f881f88417 0x25642ac851b0615))) (q (q (w 0x91e2a489e48427 0xb4a128c1e30a1d 0x6c756405b80b6 0xb76485819d116e) (w 0xae01582550e91 0x8c2173c0e71359 0x34c1dc43138122 0x2e5427883470c92)) (q (w 0xc5e00d88b1032e 0x22da16cc22505b1 0x19240ff431b833a 0xcce6c38044865f) (w 0x2d8a19cc34f0385 0x21c40d9824d0bda 0xeb41d581c70ca2 0x69412243438386)))))))) (q (q (q (q (q (q (w 0xd0c19c81b3049a 0x70c1d683ab038e 0x7760ee88d6834b 0x6960e181a506be) (w 0x70c122c64d11ad 0x8ba0d2c1a5103a 0x14e40b541c388a6 0x540d2424d93be)) (q (w 0x18a05fc0bf1942 0xbc405f4339946e 0x44c0fd88170482 0x93e1278c70817f) (w 0x165a178c149056d 0xe0c1a1cd750576 0x1643248813070a 0x16432489310a92))) (q (q (w 0x26bc02c43458a92 0xd1425143498a92 0x155c422851f0692 0xd121a5c54900b2) (w 0xbb21a6c51d0a3e 0x50462c82ed8116 0x18645f28220869f 0x2c0c6228139113a)) (q (w 0x248c1f783ff1826 0x2272110c64904a6 0x60a1acc14f06de 0xd641a142ed85da) (w 0x204c110809f05da 0x211c3e6834d069e 0x18c2a480590c92 0x272452a83490036)))) (q (q (q (w 0xd2c3ac874d0d92 0xa0a04fc449089e 0x3040fd824f01f6 0x604040808d01ce) (w 0x1d64364867b15f6 0x167c31a42218ab6 0xfe449181cf0666 0x11142218cf50796)) (q (w 0x19ec1ac889d01d2 0x1924251814f0272 0x128a074c54900b2 0x152402c80e90442) (w 0xd0e2ad874d1436 0x192411081411025 0xd0c251854900b2 0x152402c809f0692))) (q (q (w 0x52c7248c98813f 0x1f1c30d843f0182 0x88427d84fd011a 0x147c0a08c590e96) (w 0x1d6434a86c908a6 0x506673874d1392 0xafc0fa821d06a9 0x22741b781cf0592)) (q (w 0x39c1fc83cb1246 0x61464f844519ea 0x114c2a480590c92 0x1d64364874d1436) (w 0x3ea0a5c14f19ce 0x3040fd828306b2 0x8840a58081011a 0x152402c86490cf6))))) (q (q (q (q (w 0x50440984a308a6 0x27c2a480590c92 0xe5c08a80a0813f 0x31c41278352822b) (w 0xa6c06081291456 0x39c1e58115051e 0x1a9c50d8199088a 0x1d643a684f50e22)) (q (w 0x1de42ad8a1d029e 0x44404f8455010a 0x361a04fc01b00c6 0x5e40e881d91456) (w 0xa0c695809307a6 0x30409481fb049e 0x2614143828f01ce 0x19ec3648117021a))) (q (q (w 0x6c031854900b2 0x1ca04dc0850136 0x1a8c050809d052a 0x2da41e686c5007a) (w 0xa7c27a86a10e26 0x170c2ac82130802 0x1ccc3ac8685088a 0xf622a808502d2)) (q (w 0xf408b829b0135 0x18c2558455010a 0x27c27184df0036 0x61408c8392807b) (w 0x2c2a039c7110d92 0xa6414b859b060e 0x60c4a08707072a 0xacc28e84f50eca)))) (q (q (q (w 0x110c67a85c30ab2 0x1cc39987590f0a 0x1ce22984e309be 0x1e1422083070bf9) (w 0x602042ca750e66 0x166c0a485ff0d7e 0x7240e580a904ca 0x1c4c3b283cd010a)) (q (w 0x146c04c830b0566 0x114c27184df0a3a 0x26f4039808b0112 0xa1c50b408588a6) (w 0x20404680c1010a 0x1ce324867b00e6 0x46c6b682c70189 0xa0c1438397064e))) (q (q (w 0x1b0c4a0870703f6 0xc15b818108de 0x20404680890182 0x289c27180990a36) (w 0xc0a682f08007 0x138c04c8713079a 0x18ec163861c8007 0x30419383351ada)) (q (w 0xcca042c2710246 0x8741298235017e 0x28c40d988170226 0x26e2a480590cf6) (w 0x26c0608c231849 0x13d40df8085050e 0xf2c01483f909e6 0x1c1c222844319ea)))))) (q (q (q (w 0x25043c386e5137e 0x3ac0c286c10d8a 0x192433d80030116 0x152402c801b00c6) (w 0x1bd414e851d0956 0x146c13e87890132 0x211c04f84df09c6 0xe2a480590c92)) (q (w 0xd3c1a480e91025 0xf4271864905da 0x6c031809f00e6 0x1b24255854900b2) (w 0x1d344e48a1b0eb2 0x192442380030ab2 0xd12001c54900b2 0x16432487cd00fe))) (q (w 0x24a400d80630a92 0x27c427d86130cde 0x192410f86c11442 0x112c1858449007a) (w 0x18c03980030a9a 0x16404f84ab0036 0x298a92 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,4523509711143261251141667316301849),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,14966702233),(12,14966775872),(13,1581239),(14,8855455091506279735462),(15,986406528108871734),(16,14362820694),(17,121510666362994),(19,279806186760325540492054118432),(20,37056591553685596169352513366377316377),(21,8375790184001348624498),(22,1085468677548400754),(23,76473450493254741932916850),(24,12214255649),(26,102816082419832),(27,138553095815261),(28,12281446446),(29,1058463571317407858),(31,1004398935513636999),(33,12282405030),(34,8781708649256550039720),(37,1753281),(38,119854821253149),(39,123323420671525002857349152),(40,8080381054647694049400),(41,1135012671697354929),(42,1288079525166833696),(43,71939757254718454420955282),(44,14967062642),(45,8338914727844826472562),(46,1072128011564514447572909424662),(47,4827691383421075819448055796711563),(48,8117481728719608438817),(49,14966849600),(53,66496713050082214595928203),(54,10200817688),(56,9335137991416534663313),(59,1292595219824762912),(62,37783101309056311879794717),(63,5821299173575732107044830612529178),(65,157240296595488),(67,1072111387911702669827462397966),(74,157236269940747),(75,321265106447908639050821812313487859351688),(76,14315123814493904920648),(79,4523509711143261251141667853172761),(81,65288783350142316842197135),(82,1581152),(83,7121262963801603883041),(84,1841990940970115082),(87,864771402066083873),(96,1425454),(97,64987289796530653948436616),(99,16107618416),(100,1139539912770633842),(101,1103506163989913714),(102,131956093378672),(104,9664659489),(105,1080982120619196528),(107,1771099123350495248398),(108,64987511238522682488291475),(109,105563586494497),(113,981886983751221391),(114,3357676757270472687638),(121,1753203),(123,70730388533078430749868174),(125,8228058602125911007374),(128,4462667441652123926058495919726737),(133,131954281152545),(135,105565532897448),(137,1004403334030155946),(142,7969808679346279465096),(143,981883686357368922),(144,508942495712141344),(149,138554908549300),(150,15772344434),(153,71334740861516985543000203),(155,1581171),(157,55314813283370765279035418),(158,66196547657538609962229900),(161,62126769258513),(162,128657491894475),(163,62870046285209169762017416),(168,67103537417881881115041939),(169,1004423125910388880),(170,116561924391106),(176,117659019747414),(178,8080642294216836841666),(179,995413728706117746),(181,999919526887243932),(183,119311240405195),(184,16174997618),(185,12215091228),(186,8228072114574262075542),(187,824254949479309426),(189,977399330331181209),(190,105565598990369),(195,129203019341938),(197,129207045775474),(198,105563586428961),(199,13024275114979551092768),(201,4746564224211610338390597006606470),(202,1058442131310518414),(205,436896997979840537),(207,1558304301049856059),(208,14362820729),(209,13087801377),(210,94018043199622),(212,4612208486565657526298),(213,1139532216458084546),(214,1080994767620866246),(215,61057211016662830317445259),(216,129758144053362),(217,124258102993071),(218,1771099123350495215630),(219,12885844032),(220,1017933926738837618),(221,121510599205058),(222,132504641470609),(224,873790146729820294),(225,67103463608334254644396046),(226,873796743799586950),(227,124804368777350),(230,37056672690768576563543957259728191513),(233,873793445264703622),(234,55315034689386229911437448),(237,995415927595483293),(238,1597555),(239,8670974117977049317490),(240,589330187944675962210768773272),(241,120410953375858),(243,124258908258418),(244,1711436585662947419),(245,1324087979945549830),(246,589330187723301519778324537516),(247,76170665563960283594023026),(249,100616656593031),(252,131956563370119),(254,100617462112370),(255,12885884961),(256,3984978658962830868494),(258,1711436585998581865),(259,1080994767620743334),(260,8781460923787441963176),(261,68312278770055771986509938),(262,1974327),(263,9298240006265349693554),(264,842273747646120104),(267,134155586650226),(269,106114147655827),(274,15772442738),(275,1080944732324888602),(278,549711573879658861634835972110),(279,67103463608325457410523150),(280,1085463728604979342),(281,72544183234968136599207962),(284,134704402956403),(287,64986330538815023928729714),(290,1597495),(291,138553432170620),(292,8228090131721684828175),(293,7158178972145177116786),(294,1139532766213857466),(295,100617462079638),(296,8191345281056015335538),(297,15705333875),(298,124808731189362),(299,981901281160478835),(300,14362001441),(301,118211795902578),(302,1823976541990764550),(303,118211661160562),(305,134704335839346),(306,1841990940500246534),(308,76171182140358783877128334),(310,111234162421339913628229664),(311,1004420377198420115),(313,102816619585650),(314,100617327632498),(315,986406529451376754),(316,1017928977057505394),(317,1135031365140103282),(329,11806790006114720686112),(334,1824012830304206920),(338,1837523629186318408),(342,124259646742642),(346,72845455256526777952116872),(348,986407080079966322),(350,579423041886100378984556101747),(352,1080969475833340078),(353,1769933346462318598),(354,986406526230118514),(357,14942425704640249831496),(358,1414193508872806426),(359,842273745968218226),(360,8191345281052122964082),(361,8338914727845095194738),(362,1017933926738862194),(363,1135006073687965810),(364,1135036311130226802),(365,1135031362992357490),(366,16912449569),(367,1099002568590942322),(368,8191340768109532520602),(369,842274297670320242),(370,842274297670344818),(371,680079281082335246),(372,16913031282),(373,986406527370879090),(375,15643361422852357505044),(378,1751930493898776586),(379,986406529921523826),(381,71937986182618902122774670),(382,1085484072456175761),(383,1139539910623404146),(385,8043622688235273388188),(387,37480722275694266527842348),(388,129206173646962),(389,15052993577442018426905),(390,98967926169768),(391,12886392865),(392,9003029023752843591794),(393,1085463728604979335),(394,1017933924591100018),(395,4868231427504917901842192254836758),(396,1139543211574403187),(397,1135012667535925281),(401,98967590600871),(404,8781668094868395991155),(405,810745251450986635),(406,968376736503881842),(407,12885844001),(408,8634076146574324047986),(411,990912328974811250),(412,67404698245467850517168142),(414,122060287795286),(415,8338892193903838355629),(419,1080983769819512859),(424,1071984269831356625),(427,842273747041992818),(431,56524034345510701504708722),(432,981904029939548275),(434,1139531116543623282),(456,1558361476728315963),(460,4169401058205691854880),(462,10201260056),(463,107215269806113),(473,14362288161),(476,16107880560),(495,37783101309056310873284640),(500,1080963972637270070),(502,106114214731921),(503,132506319249577),(522,128657491845258),(526,12483739706),(527,67404772608979124358602918),(544,1504261105521393734),(558,292764765258956817),(560,5111711971772808855189187672096916),(561,157232310435857),(568,12470512451469814947858),(571,999917329071677587),(581,34458075608697675058839570),(583,999917878961709191),(586,37782510941179011878092822),(588,827030392630063734068028375054),(590,65289853522512868277403784),(598,183623811121199),(606,73752592532275843088703636),(617,1053944579064004651),(621,14362542169),(627,1058470172212715693),(658,117659825176744),(662,9664659471),(671,62126769225745),(680,10201489432),(707,1589829498441433102),(715,132505111232681),(716,66496823744058005826723980),(717,1621361843598065704),(721,131957033337000),(723,76472749431397802342301729),(726,32644945142686766466457614),(728,1085468127255666827),(736,118477903405421912725274630),(751,1135039063399415980),(752,1441205211435040793),(755,12986944724889504055321),(764,13577312604388730609711),(765,1058470171944280203),(769,67103500542408130997485714),(772,594281946330596737477337415706),(803,138554908508340),(811,4612122915974116999197),(813,4612231007314788229152),(818,1020099166546597742856454406176),(825,96768768483463),(838,15089887040847405711394),(842,3547451),(844,4169401058203879604246),(847,8634076146022420430995),(850,12886179873),(852,65289410557456870878118033),(856,12886147105),(868,3547423),(873,111225787599529898595065903),(880,2398292928205697581070),(881,119859250659355),(882,3481903),(901,8117432186374928293921),(907,16107307089),(920,34155733468816078933450784),(923,4503229787095079488876090271826055),(924,1080944184179867760),(926,810742502202146832),(928,986391134678147211),(932,999917328870596743),(938,36574175444396339576037408),(939,80273610948728),(941,9297996768450265366560),(944,8191327264457341984921),(958,71939720181062681064751242),(960,1491059),(1003,1957934),(1012,1818670),(1029,1080988167665213608),(1035,101167352119471),(1040,101167352119342),(1043,360328654267564046),(1051,1288061931168702478),(1052,1974494),(1058,12987070831177367224352),(1061,1135006073687965820),(1066,16913440980),(1071,3579082725447983906838),(1073,1135039612953690313),(1122,119859653066785),(1166,1080983763846643793),(1179,869291496649785497),(1181,1504264404458881094),(1184,3383583),(1189,131951596798041),(1190,1288079525166710806),(1201,100617260703894),(1210,1734183115005916004366),(1213,11806425149669892284448),(1215,71939720181063231424790694),(1218,1288079525166710798),(1221,1491031),(1222,1753270),(1224,12886081569),(1230,34156102444244243623182365),(1237,481935191867514912),(1238,292760366205812750),(1239,16107069552),(1247,3481935),(1248,14020088508102268952667),(1249,2951812344557387202574),(1252,3383643),(1256,227051298799630),(1270,100617260753046),(1272,3416445),(1274,1753184),(1277,14362820666),(1282,122060220686486),(1284,12886392896),(1286,1491040),(1290,2398292928205429145614),(1293,3383631),(1296,3416411),(1303,1134992876058189917),(1305,100617059385486),(1306,15973507238),(1316,1085468127255675049),(1318,3481969),(1324,6494024117452704669832),(1327,105565532897453),(1328,999917878961954951),(1330,65289669010057027776749704),(1345,8892402629995381784720),(1346,1071985919098216587),(1348,1071952929722818609),(1355,3984978645767281827866),(1361,72541157423975902730256406),(1364,4169401060403439853593),(1369,105565532823704),(1371,8634076146574324023435),(1372,29319845736435871566536763),(1381,999917328870744214),(1386,999919527894032538),(1389,2398342469449792233486),(1395,8634076146574324023500),(1400,3579064711049474424854),(1412,1585329197751697440),(1413,1657386792527921249),(1418,1585333595798052896),(1422,55616491349509745386070151),(1425,194068164837408),(1437,534854175943384603354314457224),(1438,1925342),(1443,32342123342433154566053902),(1445,14899748960),(1452,3579064711052024610830),(1456,13577366650333239771233),(1463,15704965226),(1466,1558296054712647739),(1469,508947441970790417),(1470,999917878961135687),(1473,999917328870326407),(1478,1425423),(1480,128655746220065),(1482,292764764252356630),(1483,981890278393331745),(1489,123616834470152191827386402),(1493,13577366650333239771216),(1497,34155991687204313848217632),(1505,100616656593046),(1512,132506319511753),(1517,1071980970558021767),(1518,102266796662930),(1524,4169450606599229603872),(1529,12885614656),(1547,37783101309046965024325649),(1553,1441187618443493401),(1554,122105197422654854925770786),(1573,869287647553724561),(1584,114912589840528),(1592,101167352111254),(1617,1080966175620202523),(1627,128655344099466),(1629,837768498281513018),(1633,37783101309053013345042446),(1635,864790096045736000),(1636,824256600088977543),(1641,1071980970490773638),(1649,1139539913509036205),(1651,1585329197751664672),(1658,1504261105521393678),(1666,1085496717980590253),(1667,8191345281055142944907),(1669,1067475719515660461),(1685,1071953480082833547),(1687,15772401839),(1692,1818799),(1693,157233317150742),(1708,1000285777286411089550051131417),(1709,101167351849095),(1710,1288077325338148889),(1718,101167352135855),(1731,124806650757288),(1736,8191345281055143190685),(1756,824254950418882710),(1765,119853948862539),(1772,98967590600800),(1776,942176),(1778,14630674522),(1786,12483190842),(1802,1441218407722131481),(1833,132506990485670),(1850,12987070839973862924320),(1851,1085496715094909101),(1869,1080969470195408960),(1876,14631223386),(1878,16912924796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576335 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x208201ec2af0f99 0xcd41ca8287184a 0x25043838393064e 0x2a4132808b030a) (w 0x18c014814d0292 0x138c26f829d0036 0x27c001844b0616 0x152402c8649108e)) (q (w 0x23ec2a480590f02 0x24642a480590c92 0xe2a480590c92 0x6444e814f0275) (w 0x192447d8017020a 0xbea014c54900b2 0x93c3248029006a 0x16433d81fb18e2))) (q (q (w 0x154408280170a92 0xe001854900b2 0x253404582c30b81 0x1e02014c095130a) (w 0xe2a480590006 0x18e33d85970411 0x18c15782a90e79 0x15246f0805880c7)) (q (w 0x194401840038006 0x472042c01b00e7 0x29a045c1030082 0x25600b801b0ca2) (w 0xcba04dc64d03fd 0xc2a48059012a 0x152409b8058812b 0xe04a80030d62)))) (q (q (q (w 0xb4a02cc19700d9 0x1934018406d8ca2 0x16602c80a4812b 0x16204ec0031695) (w 0x4a04fc1891896 0xdf44254013870a 0x361c03640a186f2 0x85a036c01b0062)) (q (w 0x1e7c16681e90c5e 0x2dd43a389c90d2a 0x29e65d814f1b0e 0x1640c4837d126d) (w 0x2a60818b1c80b3 0x214053846903cd 0x3764036811f0a3a 0x86c5ee80a11b0e))) (q (q (w 0xac41b5838106f2 0x6c018809f00b2 0x2cec24e84c880b3 0x6c0b9406d8006) (w 0x16602c809d0322 0xb82042c64d01a1 0x214018409d8812 0xb6a02cc0590036)) (q (w 0x2aa042c1c7038a 0x2204fc0b30866 0x28605a821504c2 0x55400483d114c9) (w 0x1e6005807b00f2 0x26440c480030e6d 0x29e02c86b100b2 0x1e2059c0590d61))))) (q (q (q (q (w 0x22c09a812f01c2 0x2cc08189910082 0x1e602c8189014e 0x634081804100d9) (w 0x1640c4807901b6 0x43c054406d800e 0xaec00480df03aa 0x10405a8103056a)) (q (w 0x2c0bd807b0312 0x16403689910d4a 0xb040508d5a80f3 0x6240568091016a) (w 0x2544c886a500f6 0x5ec02081ff00f2 0x1b402c89910016 0x2642036c0590d62))) (q (q (w 0x104358407980b2 0xc32020c05900f2 0x1e61418285042a 0x164001848f0d61) (w 0x1ac408184ce8117 0x2e5a048c00300b2 0x15741008dcb07fe 0x20401985a30b1a)) (q (w 0x14c1c4809f03ae 0x5fc5c880df0b7e 0x62412b816d025a 0xfac35280410892) (w 0x13a417e810b0866 0x19e400282dd1322 0x1c03681bb0862 0x22c0bd83d30122)))) (q (q (q (w 0xce02c86b10016 0x6ec0198649066d 0x22c274816f03fe 0x164036800b0d62) (w 0x7dc19080948067 0x16435881ff0206 0x49c1e984cf04c6 0xcdc004816d02fe)) (q (w 0xc0442a8239070a 0x1c00281890066 0x5bc0dd81030d4a 0x22c274817b0866) (w 0x164036800b0d62 0xcb404a40338006 0x10602c803303fe 0x364402083611705))) (q (q (w 0x40c35280070066 0x22c274816f0376 0x164036800b0d62 0x56428640078006) (w 0x2ba019c00308fa 0x1c00180331a0e 0x59a019c0590d4a 0x1c057815d065e)) (q (w 0x10601980590d4a 0x3740ed817b0d51 0x14dc020801501fe 0x264435286b10066) (w 0x169c16e403380b2 0x1a94001847d02b2 0xc6c485404180b2 0x4d4082807280db)))))) (q (q (q (q (q (w 0x3c02480ab042a 0x3841c2817b02aa 0x19c204825101be 0x14e403a806102ba) (w 0xc020806d015e 0x1a9435880070312 0xcc1d680591322 0x1ac06f80528083)) (q (w 0x1cc28084c680e7 0x12405680ab07c6 0x102409e817b02aa 0x624001807500ce) (w 0x1644c886a50d62 0x30a039c669075a 0x22e29b81db0092 0x36404582f308c1))) (q (q (w 0x1cc05780dd08fa 0x1a9435880070312 0x19a41d680591322 0x5740ac80ae80e7) (w 0x1a94019804100e6 0x67a019c00700b2 0x106220872d1442 0x10bc219859904ad)) (q (w 0xcbc09640738786 0x5f422480411722 0x1641e58033118a 0xe0c007404188d2) (w 0x2465e1808b870a 0x2bc35881050d4a 0x2eaa04fc059000e 0x1b408585bf040a)))) (q (q (q (w 0xe0c00940a183fe 0x1dec0508bc3013e 0x11043968a1b13e2 0xcc46286a50892) (w 0x264427482fd0796 0xc02084c90756 0x4e02c86b1020a 0x4c5c886490259)) (q (w 0x26a009c05903fe 0x35412b404180b2 0x4c187407380e6 0xc267401380b2) (w 0x7ec1958d2a8137 0x2a5c060824f0be2 0x2bc1ff85bf029e 0x1c096825f1722))) (q (q (w 0x16403688c51322 0x16408580410062 0x19340488030813f 0x1cc12f80af013e) (w 0x1a9400381890136 0x13a44c882fd03fe 0x1ce02c86b102f6 0xcc03981050129)) (q (w 0x1ac40ff801302fa 0x96c263407380b2 0xc3b040918006 0x68c03986b1061e) (w 0x8a009c01300b2 0x1ce0198059065e 0x25204fc4eb0d51 0x16f454b80c102ee))))) (q (q (q (q (w 0x2e4420a83ff0876 0x231409c800d030e 0x5fc0be81ff0c92 0x27c0aa807300f6) (w 0x4c01980590312 0xc23b80ff002a 0x1a9402c899101ba 0x164197400d80b2)) (q (w 0x24625e809080f7 0x25654b82af0181 0x55421d85bd04d2 0xc0417c81310122) (w 0x2e44045800f07fe 0xc24023804904c2 0x38c03480ad0162 0x6240bf80610272))) (q (q (w 0xc255833d0026 0x1d401988c502fa 0x1a94003800d015e 0x1ec03980591322) (w 0x414020803080d3 0x2d410a81348063 0x4cc0584041808e 0x22c007805304ce)) (q (w 0x13341e781550082 0xcf400981890062 0x2bc03a80030956 0x1cc4c88007001a) (w 0x1a9403480e101be 0xa1c2d6403180b2 0x10ec0808b910b7a 0x30432480230612)))) (q (q (q (w 0x19c032808f01c6 0x23140be80130102 0x13a427581550066 0x2bc03a81ff0346) (w 0x26443528007001a 0x177a020c0590062 0x10ec1ff85bd012a 0x1ac0308b910272)) (q (w 0x1d44628023025a 0x192402c89910d4a 0x11c09282610116 0x1d402080ad0162) (w 0x68c057815503fe 0x13ac352899102fa 0x624006803109d2 0x4c019800700b2))) (q (q (w 0x51a006c0590d62 0x2bc02482f700ce 0x9dc56a815103b6 0xc0af81e304a2) (w 0x1a9435880070312 0x3402c81a31322 0x55c06e823e8027 0x3400380af0496)) (q (w 0x1640d186a50d62 0x2b417e820e800f 0x3c023830900ce 0x6241bb837306de) (w 0x264403a81a30d62 0x16435280070486 0x8c3854031801a 0x4c358803101c2))))))) (q (q (q (q (q (q (w 0x1643528007001a 0x5541e780968063 0x2d421d821902f6 0x1c2c07081a30312) (w 0xdcc1b7800f008e 0x1c03a80130046 0x2644358800d0d4a 0x2704454403380b2)) (q (w 0x330c396829113e2 0x177c019844919ea 0xc45c888c50216 0xdcc04081af0182) (w 0x4c037837700da 0x2644003807502b6 0xce02c86a5001a 0xcc17e82bb0169))) (q (q (w 0xdbc070800f008e 0x624011870b06e6 0x3400981a30d62 0x2644352800700ea) (w 0x2344e1402380b2 0x2b4143844907fe 0x304007804714b2 0x88c11b823d00ca)) (q (w 0xc45c88013118a 0x1c4c8807506de 0x3402c86b10d4a 0x51405640338312) (w 0xdcc0074041808e 0xcc01180670082 0x1c03a803106de 0x1ac400681890026)))) (q (q (q (w 0x1ec02c89910d4a 0x3600d8b6e800f 0x136a007c0030a95 0xc07940138006) (w 0xc61ce87e28047 0x6c2019cb230bcd 0x77c19185d30476 0x1400182ff0076)) (q (w 0x1065918844800b 0x1d5c34c81f90181 0x1401783151252 0x3bc46b867b044a) (w 0xf2002c00311d6 0x2acc019897f08aa 0x19ec0fd802d064e 0xc475801b116a))) (q (q (w 0x175c0218524805f 0x794143860b0b2e 0x66c4ba81b50892 0xbc06084d3011a) (w 0x4c07780050cf6 0x3ea002c00311d6 0xe0c40b87cd0102 0x1b241938463030a)) (q (w 0x1d6406081cd0066 0x24a4673869908a6 0x22d40118013000a 0x23ac00780ef0036) (w 0x7f416c40058006 0xfbc73b802d05ae 0x1a340274033844a 0xa2c383874d1846))))) (q (q (q (q (w 0x35744d689410512 0x10e077803d811a 0xc11280330039 0x63c673403383f6) (w 0x304019802f1252 0x4c00282470086 0x211c48c88d70046 0x23ac007801b116a)) (q (w 0xbe417d40058006 0x19ec01a81fb1ada 0x35642f0402f84e6 0x155c293829d135a) (w 0x112c22787070e9a 0x2346ae819b1282 0xddc409802f0182 0x6c45a88471232))) (q (q (w 0xce00188eb01de 0x91c017803d0181 0x22d407780050066 0xc4758919108e) (w 0x3c00d80230026 0xee417c8062800b 0x156c673844908aa 0x39c559805d0eb2)) (q (w 0x19ec0fd89ed1ada 0xbe00d80130006 0xa1c03881bd02a9 0x22ec22e83390f7e) (w 0x5d2019c003114a 0x39c18f896305f2 0x23439883b90066 0x4c1b2802f0182)))) (q (q (q (w 0x84139801b114a 0x9244e8402f8006 0x38540fa82e50e0e 0xb3c1b780e702c2) (w 0x91c32b880502be 0xcec0078013005e 0x84002801b114a 0x1432580230006)) (q (w 0x4e00189f4800b 0x69c0094005800a 0xc4c680050032 0x2632002c0030062) (w 0x1b6a009c01b0006 0xca4405402f84ba 0x241918cd28063 0xc72019c0030cf6))) (q (q (w 0x140fd834103fa 0x3f40d240358046 0x36e40f985b11492 0x1e4638403d800a) (w 0xc4c580208087 0x5c01a898a808f 0xd60018021000a 0x7040f380cf0145)) (q (w 0x297c67180cb0256 0x7e41d68505032a 0x341418885fb003a 0x8940228033067e) (w 0x5c01180030cf6 0x76007800502a6 0x74c0c9827513d9 0x7b46958113008b)))))) (q (q (q (q (q (w 0x8c01682af0626 0xb633d81fb146a 0x107c08986730089 0x202c6c382a11a56) (w 0x19ec0fd8a35005a 0x361c019402d8046 0x7401680468067 0x3c0028153002e)) (q (w 0xec4bf401d806a 0x75c0f882a7007e 0x5c01180030cf6 0x54c00e803b800a) (w 0x894273401d801e 0xcc00280170046 0x227456d87cc807f 0x95428981390c96))) (q (q (w 0x31840498cc9058e 0x182c7298d2b0a6e 0x8401182a31506 0x3c001833f0032) (w 0x3dc040867b1a16 0x116002801703f6 0x24a44918c170f99 0x1c5c1c282470c96)) (q (w 0x640168991008a 0xc0108005002e 0xd401f800f0066 0xc010898b003a) (w 0x1f3429f8928803b 0x2f0c01e80e70c96 0x5c00180210032 0x844c5803b000a)))) (q (q (q (w 0xd5a00cc01d0006 0x71c1af82790a0e 0x9bc167401d8046 0x1d04664801d01fa) (w 0x5c011800304e6 0x644c6800f000a 0x12d45ac40038006 0x4c00140058966)) (q (w 0x7ec12780428007 0x204118852c801f 0x5e0018d2e8027 0x8200cc0031071) (w 0x2a243ab401d825a 0x39c0848107135a 0x17a40fd813b0026 0x8e00380f28027))) (q (q (w 0x94a016c0f90039 0x26ba00bc031002e 0x5c060805500ee 0x114c1488b46802f) (w 0x23432489af1246 0x5c2f685f10182 0x646fa8de51bc2 0x50c3e640178f02)) (q (w 0x8c00b4033829e 0x4b43044017836e 0x78201ac3b9120a 0x3042f88c71049e) (w 0x24ac064891f1356 0xcec18b804101ce 0x226400b894b0fde 0xee4063890511ee))))) (q (q (q (q (w 0x71a01dc0191252 0x3c103802b011e 0x17c40fd8c7113da 0x4b448f89ab0182) (w 0xee401a803b020a 0x89c47b8899018e 0xd600b8019068e 0x30401dc0031a71)) (q (w 0x22442298755007b 0x1c1c149403f913a 0x3a020c94d1282 0x209c06080810be2) (w 0x10e0a783ff1356 0x204046800f0181 0x17b40968021000a 0x10407380431246))) (q (q (w 0x1646b890908a6 0x34ac2d281930085 0x7ec40b830704fe 0xcf45308b0b0be2) (w 0x19740608287052e 0x1254332851909a2 0x2c246738b150eaa 0x2934325802108a6)) (q (w 0x25344a0874d0d8a 0x4b448140418006 0x10401d80c11356 0xfc002864b0042) (w 0x1d5409d80c08083 0x712021c14f08a6 0x81c13a802b011e 0x7ec63889ed001e)))) (q (q (q (w 0x8cc4d580c10be2 0x281409680431206 0x840a7804101ce 0xc01f80050c96) (w 0x904542806e800b 0x1d5c02b83f900ea 0x82c234825f01ca 0x3e2f882250316)) (q (w 0x248c0cf8b7d0881 0x28844df8173001e 0x1b04362851f09a2 0x28344a6885f15e2) (w 0xc20e814f131a 0x11041ec8ce6801f 0x1d0c4e489bf0e9a 0x26439d8471033e))) (q (q (w 0x146404482f504ca 0x248c1ff8ab9104e 0x3c01680f501e2 0x220c01981210182) (w 0x114c4c58919108e 0x3e20e814f141a 0x53c57886611729 0x2c5405e848a8057)) (q (w 0x28843a6819f19ce 0xbba019c6c11282 0x2dc5d1893b137e 0xa415283cb0176) (w 0x139427084cd1766 0x134432e86590cc2 0x146401580e70c9a 0xc2298ab90a36)))))))) (q (q (q (q (q (q (q (w 0x27241c884ce8053 0x339c1cc874d0796 0x2ae428d80330052 0x39c096887d07fe) (w 0x193443c881b0056 0x262c20e8453001e 0xc0028a0d131a 0x3e0018b3c800b)) (q (w 0x23bc48e87550fd1 0x64001800511f6 0x22ba002c035002e 0xe44d5864b003a) (w 0x5c5048887114e 0x27d2002c005116a 0x1400bc19d000e 0x14003825917e6))) (q (q (w 0x7623e8756800b 0xeca014c0071319 0x2f44079402b800e 0xd612981ab0067) (w 0x185400984d30351 0x24c4409875b027e 0xd4009c64901e6 0x145c00780051bea)) (q (w 0xfe001816a806b 0x1fc41b81b31719 0x242440983cf027e 0x19240798919108e) (w 0x6ac03e89308083 0x2424491881308a6 0x37d432489af0082 0x145c0078253006a)))) (q (q (q (w 0xd63c08005007e 0x236a019c2530065 0xfe46b88c30cb6 0x302019c00f0065) (w 0x24c41e783df0366 0x3cc4d789091246 0xcc3c082530c92 0xd429c803f03b6)) (q (w 0xcbc28b800f000a 0x1423980f28067 0xaf45e88154806b 0x93418c8ae7006a) (w 0xc0078253000a 0x4c5178908806b 0x3c6fa80350c92 0x11cc66940138066))) (q (q (w 0xe0c0aa83230012 0x2f4415e40098bd2 0xe145738009077e 0xc129824d0632) (w 0x143c04e81648013 0x143a01ac00302ba 0x74001874900a2 0x19240798bdb006a)) (q (w 0xcc00982530bd2 0x760ee8005001e 0x2f442ce835110c5 0xfbc0098009003a) (w 0xcc0078253000a 0xc2004c7810bd2 0xa4437040138be2 0x30449484d3011a))))) (q (q (q (q (w 0x94c0098649003b 0x2c2a004c009001e 0x1e02009c56b0ada 0x260db80230012) (w 0x7fc00c8d390039 0x1df200ec003001e 0x17c40fd8a3305d6 0x8bc040808d0182)) (q (w 0x114c4fd800303c6 0x3c44880191132 0x9ea018c0050012 0xcc41688ab7038e) (w 0x145c03f40338006 0x203c6518603106e 0x114c41f8911019a 0xd6001808d045e))) (q (q (w 0x2adc0e281c70371 0xc0f1853905a2 0x9340f18749006a 0xec06081a10006) (w 0x2a8a01fc00f000a 0x76c56580e7020a 0x1d2401a80330a2e 0x304325802103c6)) (q (w 0x3c01f82e90076 0xc400e8009000a 0xb12019c0030032 0x35c4fa80e70272) (w 0x2341148291036a 0xcc4818905007a 0x3c00280310032 0x7a00bc0170012)))) (q (q (q (w 0x5c4c640318c9a 0x7400480050062 0xc44c64017802e 0xc600f898c803b) (w 0x2fcc11781e30041 0x1400480191d36 0x5c01c808d1152 0x5c45a802b0006)) (q (w 0x70a002c0171412 0x24a448480098006 0x1d643648498802f 0x86001874d1436) (w 0xae43e89ab0fd1 0xdc026838102e5 0x2d2c229801b10be 0x17c65b40338006))) (q (q (w 0x3042f882ab0502 0x5cc3e68081011a 0xffc4ce8b7b104e 0xb407689230fe6) (w 0x31c37184530066 0x834326841d1d52 0xb6001801b1696 0x21d44c6812d0055)) (q (w 0xc00d802d10d6 0x78c00b402b826e 0x23400e820d131a 0x194400d803b0182) (w 0x4dc01840178056 0x5e00d802b002e 0xec41db83ab0359 0x6c0148016803b)))))) (q (q (q (q (q (w 0xae0018ab6802f 0x8b2016c0030d3d 0xc0f740318006 0xb6135802c8007) (w 0x22019c00704b1 0x9c5f4400983c6 0xfa43aa8882804f 0x1600b8004806b)) (q (w 0xdc4002401786ce 0xe60b18004806f 0x1201dc36b0009 0x844002403f86da) (w 0x10e17180048083 0x12022c3690009 0xb400240478606 0x1261678004805b))) (q (q (w 0x12026c3750009 0xc042400581a6 0xe0f1805b05aa 0xc32382ad0055) (w 0xe16a82df03c6 0x39d2015c0b9005d 0x6c0db402f8042 0x1b240418086809f)) (q (w 0x14e1488a1480a3 0xa4404682e70649 0x10401b8cc70646 0x19b201bc01b009a) (w 0x114422680010c66 0x16fc36980530bf2 0x10602787808003 0x25040f5802b0305)))) (q (q (q (w 0x26b4383822b004a 0x80c1ca86e1142a 0x248c0468305006e 0x961488649108e) (w 0x248c01280011261 0x14432487850f52 0x1041488305011a 0x26bc007803d0f02)) (q (w 0x122000c0230032 0x34ec0c180e70272 0xf40468001007a 0x1f7474d819a8047) (w 0xae445340259152 0x156c67a83cb09a2 0x64012402b895a 0x4015803c804b))) (q (q (w 0xde1f487548057 0xf409080351419 0x40b88001000a 0xd650486b1131a) (w 0x23401580191d35 0x1d3436289bf007a 0x2292015c0231282 0x22a4457802b004a)) (q (w 0x1ac401a800f007a 0xc9c0f28042804b 0xf4148897b04e2 0x6400240418002) (w 0x641dc40438002 0x9402080438086 0x1b144a086e50e0e 0xd401e8023011a))))) (q (q (q (q (w 0x1c1c02040258d62 0x23436289410dca 0x92011c03d0046 0xa342cd4035807e) (w 0x9b416585fd0ece 0x2aa4009845316c2 0x25043a686c5149a 0x4e2df80ed1a76)) (q (w 0x8473a80090fc9 0x4255802709a2 0x114c01e808d0fa6 0x134401788748013) (w 0x66c4c68027003e 0x206c000803d08a6 0x3ab43268012803f 0x22009c01b014a))) (q (q (w 0x4c3fa87e70b7e 0x340008019000a 0x6c4c6803d004a 0x26012800f006a) (w 0x21fc2df801f10ed 0x2343ec888510fa 0x3c01a801b0012 0xa40128019007a)) (q (w 0x31a004c0250036 0x4e01e8a090242 0x21dc441803710fd 0x6401e801310da) (w 0x192c01588a48027 0x7e45488b5115e 0x4c00f80230085 0x192c0ff4013801e)))) (q (q (q (w 0x26a009c0130066 0x4a00fc10307a6 0x5c6c34021807e 0x2400983ed008a) (w 0x4010801b0006 0x3c00d898d0026 0xc405240238026 0xc00f81c70072)) (q (w 0x6c004800703c6 0x234007802d0042 0x640118717007a 0x4a001c0010026) (w 0xc4c640078096 0x11a001c0130036 0x4c1f68045002e 0x4a004c0030012))) (q (q (w 0x39d2004c0090076 0x2947568ea90b0e 0x6c0008007000a 0x3c00680030042) (w 0x1c5c01e808d0026 0xa2000c0190012 0x600980010036 0x4400040038016)) (q (w 0x1e00a8000800b 0x2600087d70039 0x235a005c2450001 0x6c1cf88a30eaa) (w 0x230c229800b10e2 0x1400380010e72 0xc80090006 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h39 h59 h79 h94 h95 h112 h115 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576335 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3947,(R u1 Z11 1),(R u1 Z11 1)⟩,Z964,(R u39 Z1867 39),Z2898⟩,⟨⟨Z300,Z4047,Z300,Z300⟩,(R Z1179 u95 95),Z2109,Z3318⟩,⟨⟨Z546,(R Z4134 u112 112),Z546,Z546⟩,(R u94 (R u82 Z1332 82) 94),Z2307,Z3595⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u94 Z1542 94),(R u115 Z2632 115),Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u34 Z1922 34),Z2947⟩,⟨⟨Z378,Z4065,Z378,Z378⟩,Z1211,(R u98 Z2157 98),Z3380⟩,⟨⟨Z597,Z4159,Z597,Z597⟩,(R Z1391 u123 123),Z2335,Z3642⟩,⟨Z792,Z1659,(R u115 Z2683 115),Z3874⟩⟩,⟨⟨⟨Z172,Z4010,Z172,Z172⟩,Z1065,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3001⟩,⟨⟨(R u1 Z424 1),(R Z4085 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1230,Z2209,Z3462⟩,⟨(R u15 Z622 15),Z1423,(R Z2377 u112 112),Z3735⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2757,Z3908⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4029,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2053,(R u59 Z3081 59)⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,Z1282,Z2240,Z3536⟩,⟨Z663,(R u94 Z1478 94),(R Z2512 u51 51),Z3774⟩,⟨(R u82 Z914 82),(R u34 Z1814 34),Z2802,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3952 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),Z1887,Z2908⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4051,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1184,Z2117,Z3325⟩,⟨⟨Z558,(R (R Z4139 u112 112) u124 124),Z558,Z558⟩,Z1349,Z2317,Z3615⟩,⟨Z777,(R u94 Z1548 94),(R (R u115 Z2641 115) u123 123),Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z396,(R Z4070 u112 112),Z396,Z396⟩,Z1215,Z2166,Z3405⟩,⟨⟨Z610,(R Z4163 u124 124),Z610,Z610⟩,Z1395,Z2343,Z3661⟩,⟨Z797,(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨Z185,(R Z4014 u124 124),Z185,Z185⟩,Z1072,Z2011,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u65 Z440 65),Z4093,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1236,(R Z2219 u123 123),Z3467⟩,⟨(R u15 Z631 15),Z1432,(R u127 Z2420 127),Z3745⟩,⟨(R u18 Z886 18),(R u98 (R Z1745 u66 66) 98),Z2779,Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4033,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),Z2064,Z3177⟩,⟨⟨(R u15 Z513 15),Z4121,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1297 18),Z2253,Z3543⟩,⟨(R Z667 u79 79),(R u94 Z1528 94),(R u34 (R u18 Z2551 18) 34),Z3801⟩,⟨Z934,(R u98 Z1829 98),(R u127 (R u115 Z2837 115) 127),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3958,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z999 82),(R Z1900 u103 103),(R u59 Z2914 59)⟩,⟨⟨Z332,(R Z4056 u112 112),Z332,Z332⟩,Z1191,(R u34 Z2132 34),Z3335⟩,⟨⟨Z565,Z4145,Z565,Z565⟩,(R Z1362 u31 31),(R Z2326 u125 125),Z3619⟩,⟨(R u15 Z781 15),(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R u115 Z2646 115) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3998,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,(R u98 Z1943 98),Z2966⟩,⟨⟨Z403,Z4075,Z403,Z403⟩,Z1222,Z2179,Z3434⟩,⟨⟨Z614,(R Z4167 u124 124),Z614,Z614⟩,Z1402,Z2361,Z3686⟩,⟨Z820,(R u98 (R u65 Z1695 65) 98),Z2732,Z3899⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4019,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),(R u39 Z2017 39),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u65 Z447 65),Z4097,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1262,Z2223,Z3493⟩,⟨Z637,(R Z1445 u124 124),Z2450,Z3760⟩,⟨(R u82 Z901 82),Z1781,Z2787,Z3918⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4037,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2088,(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨⟨(R u15 Z524 15),Z4125,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u82 Z1316 82),Z2276,Z3560⟩,⟨(R Z694 u30 30),(R u94 Z1533 94),(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨(R u115 Z950 115),(R u98 Z1839 98),(R u127 (R u115 Z2850 115) 127),Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,(R u82 Z1009 82),(R u34 Z1906 34),(R u59 Z2926 59)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4061,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1200,(R u98 Z2148 98),Z3353⟩,⟨⟨Z575,(R Z4149 u124 124),Z575,Z575⟩,Z1381,Z2330,Z3635⟩,⟨(R u15 Z785 15),(R u94 Z1643 94),(R Z2670 u51 51),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,(R u98 Z1950 98),Z2989⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,Z2201,Z3452⟩,⟨Z618,Z1412,Z2365,Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),(R Z2750 u125 125),Z3903⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4024,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1095 18),Z2026,(R u59 Z3074 59)⟩,⟨⟨Z455,Z4101,Z455,Z455⟩,Z1273,Z2230,Z3500⟩,⟨Z651,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3764⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),Z2795,Z3923⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,Z1167,Z2096,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z531 15),Z4130,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u94 (R u82 Z1325 82) 94),(R Z2298 u47 47),Z3582⟩,⟨(R u94 Z713 94),(R u94 Z1538 94),(R u115 Z2621 115),Z3823⟩,⟨Z960,Z1852,(R (R Z2881 u55 55) u64 64),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3948,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u39 Z1868 39),Z2904⟩,⟨⟨(R u15 Z308 15),(R Z4048 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1180 u95 95),Z2112,Z3319⟩,⟨⟨Z547,(R Z4136 u112 112),Z547,Z547⟩,(R u82 Z1334 82),Z2311,Z3596⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u94 Z1545 94),(R u115 Z2633 115),Z3831⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3987,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u34 Z1923 34),Z2948⟩,⟨⟨Z384,Z4066,Z384,Z384⟩,Z1212,(R u98 Z2158 98),Z3395⟩,⟨⟨Z605,(R Z4160 u124 124),Z605,Z605⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3644⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),(R Z2699 u124 124),Z3875⟩⟩,⟨⟨⟨Z173,Z4011,Z173,Z173⟩,Z1069,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3013 u124 124)⟩,⟨⟨(R u1 Z426 1),(R Z4086 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1231,Z2211,Z3463⟩,⟨Z624,Z1425,(R Z2378 u112 112),Z3738⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2761,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4030,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2056,Z3085⟩,⟨⟨(R Z509 u66 66),Z4117,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1286,Z2241,Z3538⟩,⟨Z664,(R u94 Z1479 94),(R u115 Z2525 115),Z3793⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2804,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),Z1888,(R Z2909 u128 128)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4052,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1187,(R u34 Z2119 34),Z3327⟩,⟨⟨(R Z559 u79 79),(R Z4140 u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u59 Z1350 59),(R Z2323 u125 125),Z3616⟩,⟨(R u15 Z778 15),(R u94 Z1551 94),(R (R u115 Z2642 115) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3995,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,Z1216,Z2170,Z3422⟩,⟨⟨Z611,Z4164,Z611,Z611⟩,Z1397,Z2344,Z3680⟩,⟨Z814,(R u98 (R u65 Z1689 65) 98),(R (R Z2722 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4016,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,(R u39 Z2013 39),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u65 Z441 65),Z4094,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,(R Z2220 u123 123),Z3488⟩,⟨(R u15 Z632 15),Z1437,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3756⟩,⟨(R u18 Z890 18),Z1746,Z2781,Z3915⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1129,Z2070,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u15 Z517 15),(R Z4122 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1302 18),Z2258,Z3545⟩,⟨(R Z668 u79 79),(R u94 Z1529 94),(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨(R Z941 u51 51),(R u98 Z1836 98),(R u127 Z2841 127),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3959 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R Z1901 u103 103),(R u59 Z2915 59)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4057,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1192,(R u34 Z2135 34),Z3337⟩,⟨⟨Z569,Z4146,Z569,Z569⟩,Z1369,(R Z2327 u125 125),Z3620⟩,⟨(R u15 Z782 15),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2647,Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3999 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1052,(R u98 Z1944 98),Z2971⟩,⟨⟨Z404,Z4076,Z404,Z404⟩,Z1223,(R u59 Z2180 59),Z3445⟩,⟨Z615,Z1404,Z2362,Z3688⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1720 34),Z2733,Z3900⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1083 18),(R u39 Z2019 39),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u65 Z449 65),Z4098,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1265,Z2224,Z3495⟩,⟨Z638,(R Z1446 u124 124),Z2453,Z3761⟩,⟨(R u82 Z902 82),(R u115 Z1792 115),Z2788,Z3920⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4039,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1155 u31 31) u55 55),Z2091,Z3220⟩,⟨⟨(R u15 Z525 15),Z4126,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u94 (R u82 Z1319 82) 94),Z2281,Z3561⟩,⟨(R Z695 u30 30),(R u94 Z1534 94),(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨Z951,(R u98 Z1840 98),Z2859,(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1010 82),(R u34 Z1910 34),(R u59 Z2928 59)⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,Z1202,(R u98 Z2151 98),Z3359⟩,⟨⟨Z581,(R Z4150 u124 124),Z581,Z581⟩,(R Z1388 u95 95),Z2331,Z3637⟩,⟨(R u15 Z786 15),(R u94 Z1646 94),(R Z2671 u51 51),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,Z1955,Z2991⟩,⟨⟨(R u1 Z420 1),Z4082,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,Z2203,Z3456⟩,⟨(R u15 Z619 15),Z1413,Z2374,Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),(R Z2752 u125 125),Z3904⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4025 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),Z2028,(R u59 Z3075 59)⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,Z1274,Z2233,Z3505⟩,⟨Z652,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3765⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z2799,Z3924⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,Z1171,Z2102,(R u127 Z3260 127)⟩,⟨⟨Z536,(R Z4131 u124 124),Z536,Z536⟩,(R u82 Z1328 82),(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨(R u94 Z714 94),(R u94 Z1539 94),(R u115 Z2623 115),Z3826⟩,⟨(R u115 Z961 115),(R u39 Z1854 39),(R Z2882 u55 55),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),Z1877,(R Z2906 u128 128)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4049,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R Z1181 u95 95),Z2114,Z3321⟩,⟨⟨Z548,(R Z4137 u112 112),Z548,Z548⟩,Z1341,Z2313,Z3613⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u94 Z1546 94),(R u115 Z2636 115),Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3988,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u34 Z1924 34),Z2958⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,Z1213,(R u98 Z2160 98),Z3397⟩,⟨⟨Z606,Z4161,Z606,Z606⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3649⟩,⟨Z795,(R u34 (R u1 Z1666 1) 34),Z2700,Z3877⟩⟩,⟨⟨⟨Z175,Z4012,Z175,Z175⟩,Z1070,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3015 u124 124)⟩,⟨⟨Z429,Z4088,Z429,Z429⟩,Z1234,Z2214,Z3464⟩,⟨Z628,Z1426,(R Z2379 u112 112),Z3739⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2776,Z3911⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u94 (R u82 Z1119 82) 94),(R (R Z2058 u103 103) u112 112),Z3091⟩,⟨⟨(R Z510 u66 66),Z4119,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1288,Z2242,Z3540⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),Z2539,Z3794⟩,⟨Z917,(R u98 Z1827 98),Z2805,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3956,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),Z1898,(R Z2910 u128 128)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4054,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1189,(R u34 Z2125 34),Z3328⟩,⟨⟨(R Z560 u79 79),Z4143,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u59 Z1351 59),Z2324,Z3617⟩,⟨(R u15 Z779 15),(R u94 Z1552 94),(R (R u115 Z2644 115) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,Z1217,(R u59 Z2173 59),Z3424⟩,⟨⟨Z612,(R Z4165 u124 124),Z612,Z612⟩,Z1400,Z2345,Z3682⟩,⟨Z815,(R u98 (R u65 Z1692 65) 98),(R (R Z2724 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4017,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1075,(R u39 Z2014 39),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u65 Z443 65),Z4095,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,(R Z2221 u123 123),Z3489⟩,⟨(R u15 Z633 15),(R Z1442 u124 124),Z2446,Z3758⟩,⟨(R u18 Z891 18),(R Z1770 u51 51),Z2782,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4035,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1151 u31 31) u55 55),Z2076,(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨⟨(R u15 Z518 15),Z4123,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1303 18),(R (R Z2270 u112 112) u124 124),Z3547⟩,⟨(R Z670 u79 79),(R u94 Z1530 94),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z948,(R u98 Z1837 98),(R u127 (R u115 Z2843 115) 127),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3960,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1007 82),(R Z1904 u103 103),(R u59 Z2916 59)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4058,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1196,(R u34 Z2137 34),Z3339⟩,⟨⟨Z573,Z4147,Z573,Z573⟩,Z1370,(R Z2328 u125 125),Z3632⟩,⟨(R u15 Z783 15),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2664,Z3856⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4000 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,(R u98 Z1948 98),Z2977⟩,⟨⟨Z405,(R Z4077 u124 124),Z405,Z405⟩,Z1224,(R u59 Z2190 59),Z3446⟩,⟨Z616,Z1406,Z2363,Z3697⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),(R Z2747 u125 125),Z3901⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4021,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1088 18),(R u39 Z2020 39),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨(R u65 Z450 65),(R Z4099 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1268,Z2228,Z3496⟩,⟨Z643,Z1447,(R (R Z2456 u47 47) u64 64),Z3762⟩,⟨(R u82 Z903 82),(R Z1794 u103 103),Z2793,Z3921⟩⟩,⟨⟨⟨Z275,Z4040,Z275,Z275⟩,Z1158,Z2093,(R u94 Z3221 94)⟩,⟨⟨(R u15 Z529 15),Z4128,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1322 82),Z2285,Z3568⟩,⟨(R u94 Z707 94),(R u94 Z1535 94),(R u98 (R u82 Z2586 82) 98),Z3816⟩,⟨(R u115 Z952 115),(R u98 Z1841 98),Z2875,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1011 82),(R u34 Z1911 34),(R Z2937 u61 61)⟩,⟨⟨Z375,(R Z4063 u124 124),Z375,Z375⟩,Z1208,(R u98 Z2152 98),Z3375⟩,⟨⟨Z588,Z4152,Z588,Z588⟩,(R (R Z1389 u95 95) u123 123),Z2332,Z3639⟩,⟨(R u15 Z787 15),Z1649,(R u115 Z2679 115),Z3868⟩⟩,⟨⟨⟨Z146,Z4008,Z146,Z146⟩,Z1063,(R u39 Z1962 39),Z2997⟩,⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1228,Z2205,Z3458⟩,⟨(R u15 Z620 15),Z1418,Z2375,Z3729⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2753,Z3905⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4026,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2029,(R u59 Z3079 59)⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,Z1277,Z2235,Z3506⟩,⟨Z653,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2488,Z3767⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z2800,Z3925⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4045,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1176 u95 95),Z2103,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z541,Z4132,Z541,Z541⟩,(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨(R u94 Z717 94),(R u94 Z1540 94),(R u115 Z2624 115),Z3827⟩,⟨(R u115 Z962 115),(R u39 Z1855 39),(R (R Z2883 u55 55) u64 64),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z973 18),Z1886,(R Z2907 u128 128)⟩,⟨⟨(R u39 Z310 39),Z4050,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1182,Z2115,Z3323⟩,⟨⟨Z554,(R Z4138 u112 112),Z554,Z554⟩,(R u59 Z1345 59),Z2315,Z3614⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u94 Z1547 94),(R u115 Z2639 115),Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z389,Z4069,Z389,Z389⟩,Z1214,(R u98 Z2163 98),Z3399⟩,⟨⟨Z607,Z4162,Z607,Z607⟩,Z1394,Z2342,Z3651⟩,⟨Z796,(R u34 (R u1 Z1668 1) 34),Z2710,Z3878⟩⟩,⟨⟨⟨Z184,(R Z4013 u124 124),Z184,Z184⟩,Z1071,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3017 u124 124)⟩,⟨⟨(R u65 Z434 65),Z4090,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R Z2217 u123 123),Z3465⟩,⟨(R u15 Z630 15),Z1428,(R Z2381 u112 112),Z3741⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2778,Z3913⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4032 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u94 (R u82 Z1120 82) 94),(R (R Z2059 u103 103) u112 112),(R Z3097 u64 64)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,(R u18 Z1290 18),Z2247,Z3542⟩,⟨(R Z666 u79 79),(R u94 Z1527 94),Z2541,Z3799⟩,⟨Z922,(R u98 Z1828 98),(R u127 Z2834 127),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3957,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),(R Z1899 u103 103),Z2912⟩,⟨⟨Z329,Z4055,Z329,Z329⟩,Z1190,(R u34 Z2131 34),Z3333⟩,⟨⟨(R Z564 u79 79),Z4144,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u59 Z1361 59),(R Z2325 u125 125),Z3618⟩,⟨(R u15 Z780 15),Z1606,(R (R u115 Z2645 115) u123 123),Z3850⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3997,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1048,(R u98 Z1942 98),Z2965⟩,⟨⟨Z402,Z4074,Z402,Z402⟩,Z1218,(R u59 Z2178 59),Z3427⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,Z1401,Z2354,Z3684⟩,⟨Z817,(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨Z194,Z4018,Z194,Z194⟩,Z1076,(R u39 Z2016 39),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u65 Z446 65),Z4096,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,(R Z2222 u123 123),Z3491⟩,⟨(R u15 Z634 15),(R Z1443 u124 124),Z2448,Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 Z1780 115),Z2783,Z3917⟩⟩,⟨⟨⟨Z244,Z4036,Z244,Z244⟩,(R (R Z1153 u31 31) u55 55),Z2083,(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨⟨(R u15 Z519 15),(R Z4124 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1311 u30 30),(R (R Z2275 u112 112) u124 124),Z3553⟩,⟨Z671,(R u94 Z1532 94),(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨Z949,(R u98 Z1838 98),(R u127 Z2847 127),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3981,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1008 82),Z1905,Z2922⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4060,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1197,(R u98 Z2145 98),Z3341⟩,⟨⟨Z574,Z4148,Z574,Z574⟩,Z1375,Z2329,Z3633⟩,⟨(R u15 Z784 15),(R (R Z1631 u31 31) u64 64),Z2665,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1057,(R u98 Z1949 98),Z2978⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,Z2197,Z3451⟩,⟨Z617,Z1407,Z2364,Z3703⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1730 98),(R Z2748 u125 125),Z3902⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4023,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),(R u39 Z2021 39),(R u59 Z3073 59)⟩,⟨⟨(R u65 Z452 65),(R Z4100 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1271,Z2229,Z3498⟩,⟨Z650,(R (R Z1468 u30 30) u31 31),(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨(R u82 Z906 82),Z1799,Z2794,Z3922⟩⟩,⟨⟨⟨Z276,(R Z4041 u112 112),Z276,Z276⟩,Z1161,Z2094,(R u94 Z3222 94)⟩,⟨⟨(R u15 Z530 15),Z4129,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3575⟩,⟨(R u94 Z709 94),(R u94 Z1536 94),(R u98 (R u82 Z2587 82) 98),Z3817⟩,⟨(R u115 Z953 115),Z1850,(R (R Z2880 u55 55) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u34 Z1918 34),Z2946⟩,⟨⟨Z377,Z4064,Z377,Z377⟩,Z1210,(R u98 Z2154 98),Z3378⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,(R (R Z1390 u95 95) u123 123),Z2333,Z3641⟩,⟨Z790,(R (R Z1657 u95 95) u128 128),(R u115 Z2680 115),Z3873⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4009,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1064,(R u39 Z1971 39),Z2998⟩,⟨⟨(R u1 Z423 1),Z4084,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1229,Z2207,Z3460⟩,⟨(R u15 Z621 15),Z1421,(R Z2376 u112 112),Z3733⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2755,Z3907⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4027,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1109 82),Z2031,(R u59 Z3080 59)⟩,⟨⟨Z497,(R Z4115 u112 112),Z497,Z497⟩,Z1280,Z2236,Z3517⟩,⟨Z654,(R (R Z1473 u31 31) u61 61),(R Z2511 u51 51),Z3773⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2801,Z3926⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4046,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1177 u95 95),Z2106,Z3317⟩,⟨⟨Z542,(R Z4133 u112 112),Z542,Z542⟩,(R u94 (R u82 Z1331 82) 94),(R (R Z2302 u47 47) u61 61),Z3594⟩,⟨Z719,(R u94 Z1541 94),(R u115 Z2630 115),Z3829⟩,⟨(R u115 Z963 115),(R u39 Z1866 39),(R (R Z2884 u55 55) u64 64),Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
