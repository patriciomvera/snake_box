import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117660227125306) (lf 155655) (lf 155655)) (lf 2214830097) (lf 113813212455051) (lf 203417436708946)) (node (lf 43432789794823) (lf 1053937981860438154) (lf 133605361361107) (lf 8658034801)) (node (lf 954862087250813074) (lf 7852204085) (lf 1794139) (lf 3195205)) (node (lf 50031738707987) (lf 139100905971869) (lf 15638257863) (lf 3187075))) (node (node (node (lf 10134610055) (lf 119860592590926) (lf 10134610055) (lf 10134610055)) (lf 1368103) (lf 630797) (lf 13724918087124272185396)) (node (lf 96217938911367) (lf 8707709976289488486540) (lf 7852433429) (lf 3383707)) (node (lf 100615582834835) (lf 30239992635415) (lf 1810525) (lf 3408215)) (node (lf 120409073868947) (lf 1745101) (lf 132506789159081) (lf 1179664))) (node (node (lf 1006739467) (lf 3288670247) (lf 113813011087502) (lf 13872528070710125199448)) (node (lf 97316511015049) (lf 62125695688745) (lf 12617996333166656897046) (lf 3178789)) (node (lf 1253401) (lf 136901614297269) (lf 139103053766813) (lf 3514795)) (node (lf 121506840682637) (lf 118210990497927) (lf 68727060930667) (lf 86871887822876))) (node (node (lf 95117487743115) (lf 1400875) (lf 598033) (lf 14020102025498824769596)) (node (lf 5570256915) (lf 32439284424723) (lf 5973401625) (lf 3277107)) (node (lf 7969822190145161576596) (lf 12685107379) (lf 6376054815) (lf 3285391)) (node (lf 10551960966121102983190) (lf 13490512009) (lf 1135039063399415980) (lf 131951999451166)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 88521357631633) (lf 129207314800843) (lf 16443662547)) (node (lf 81605370723237347941498886) (lf 7315234859) (lf 133605361344659) (lf 3187075)) (node (lf 30238650343447) (lf 12148170901) (lf 12765570287955625000986) (lf 3342661)) (node (lf 102815008792731) (lf 1532087) (lf 1908841) (lf 3416479))) (node (node (node (lf 13355901063) (lf 138552290541646) (lf 13355901063) (lf 13355901063)) (lf 56628540203047) (lf 15906611405) (lf 136905641320629)) (node (lf 6420178585566483398790) (lf 1360113478899417102) (lf 14295916693) (lf 3522841)) (node (lf 118208171548823) (lf 1396146124410372118) (lf 6241869853) (lf 3359067)) (node (lf 8043618172539944263818) (lf 56630687899719) (lf 1117024664621220008) (lf 131951059927056))) (node (node (lf 2885902347) (lf 7046897705) (lf 113813011087502) (lf 136905641238745)) (node (lf 720655664502898824) (lf 132503030849709) (lf 119311441748119) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 136901614280857) (lf 995415378645057692) (lf 3424615)) (node (lf 121508719730829) (lf 127008023044231) (lf 68727060930605) (lf 119857237147676))) (node (node (lf 95118293082253) (lf 32438747488267) (lf 63227757764691) (lf 139104664395965)) (node (lf 12013723795) (lf 133602945179827) (lf 8120901705) (lf 3522871)) (node (lf 1269787) (lf 12550758555) (lf 761889) (lf 3424627)) (node (lf 10805829783) (lf 1044953874296258696) (lf 1974385) (lf 138550143057966)))) (node (node (node (node (lf 2617368583) (lf 1753174) (lf 2617368583) (lf 2617368583)) (lf 88521290514576) (lf 1053962173398221003) (lf 134156727763122)) (node (lf 87420906365063) (lf 12684992683) (lf 1089990970819895442) (lf 3285391)) (node (lf 47830836371475) (lf 16443187381) (lf 121510733439131) (lf 3342667)) (node (lf 102814874558603) (lf 1499295) (lf 13282160193960348811304) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 138553095848026) (lf 92918464454791) (lf 92918464454791)) (lf 100616656707719) (lf 1695823) (lf 139104933028021)) (node (lf 7600842271574514024582) (lf 97318524510351) (lf 16443482325) (lf 3408159)) (node (lf 118208171532435) (lf 828762948696850582) (lf 6241820701) (lf 3490139)) (node (lf 33537319477275) (lf 56630687883271) (lf 1630362445917274154) (lf 102264782405656))) (node (node (lf 10403045515) (lf 15637749927) (lf 7583948873) (lf 136905574121688)) (node (lf 792721505079361672) (lf 132503030833297) (lf 118761685926038) (lf 3309867)) (node (lf 101715631349911) (lf 1531963) (lf 778331) (lf 3178857)) (node (lf 8117414157133615939724) (lf 598087) (lf 132507057873069) (lf 100066161770526))) (node (node (lf 1171471) (lf 10994736874783114616842) (lf 63227757748243) (lf 139104597278908)) (node (lf 14161436819) (lf 133602945163411) (lf 136903762043081) (lf 3391803)) (node (lf 50029859676187) (lf 68723570860077) (lf 1917158) (lf 3277173)) (node (lf 720663361889681550) (lf 58829979639883) (lf 13577380161132188991536) (lf 117659958689846)))) (node (node (node (node (lf 9597689991) (lf 1966192) (lf 9597689991) (lf 9597689991)) (lf 1417385) (lf 1053962173398212746) (lf 66528306159669)) (node (lf 113810124972175) (lf 15906250925) (lf 7852433491) (lf 3449251)) (node (lf 47832447049751) (lf 1499191) (lf 990912328639266970) (lf 3490127)) (node (lf 120407194820755) (lf 696397) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 110512261177481) (lf 131957099724906) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981531660455) (lf 43435743043599) (lf 1135041812513849524)) (node (lf 3288473615) (lf 11745452175) (lf 1761367) (lf 3522847)) (node (lf 118209782145159) (lf 66524279136281) (lf 139103053766869) (lf 3375457)) (node (lf 86322065875085) (lf 118211393167559) (lf 130307900137643) (lf 119856968712216))) (node (node (lf 13624369291) (lf 12416524425) (lf 7583948817) (lf 1121530463204868280)) (node (lf 1812127763) (lf 1466419) (lf 5973401685) (lf 3506479)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 6376087639) (lf 3359083)) (node (lf 18144022454295) (lf 598025) (lf 139104396091597) (lf 117658348077086))) (node (node (lf 25840603750411) (lf 129205167038635) (lf 12470512453668838203410) (lf 25636634718)) (node (lf 99516339626131) (lf 1089971177462849682) (lf 136903761928345) (lf 3522875)) (node (lf 50029859659795) (lf 139100906021045) (lf 196819561537606) (lf 3375481)) (node (lf 2214846493) (lf 12175328513094859710474) (lf 16175169712) (lf 136351656640566))))) (node (node (node (node (node (lf 141838208024582) (lf 119859250413626) (lf 141838208024582) (lf 141838208024582)) (lf 2214797329) (lf 129207314784459) (lf 203417436708914)) (node (lf 43433863536647) (lf 1053944578930204810) (lf 133605361377491) (lf 1056889)) (node (lf 954862087519248530) (lf 7852236853) (lf 51133398278171) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 139100905906333) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 11208351879) (lf 126457662455886) (lf 11208351879) (lf 11208351879)) (lf 30239724216359) (lf 14832738507) (lf 13724936101522781667380)) (node (lf 113810124955783) (lf 1433647) (lf 14564368595) (lf 3211535)) (node (lf 118207768879251) (lf 1396146674501828646) (lf 6241869909) (lf 3424599)) (node (lf 120409073868939) (lf 14228750536) (lf 136904835670185) (lf 113259361976336))) (node (node (lf 1812062219) (lf 3825541159) (lf 113813011087502) (lf 13872528070710125199416)) (node (lf 97317584773263) (lf 62125695688721) (lf 12617996333166656798742) (lf 3195173)) (node (lf 31338296188951) (lf 101717107875993) (lf 139103053717661) (lf 3539297)) (node (lf 121508719763613) (lf 127008023109831) (lf 68726792478797) (lf 102265050841116))) (node (node (lf 112709673787531) (lf 32438747504683) (lf 925713) (lf 14020102025498287898684)) (node (lf 10403094675) (lf 63225878470707) (lf 66526426882121) (lf 3309875)) (node (lf 7969822186296669536392) (lf 12685107371) (lf 6375989279) (lf 3375473)) (node (lf 10551960966121102983182) (lf 15638143177) (lf 1080994218401956012) (lf 136350046027806)))) (node (node (node (node (lf 9799024774) (lf 136351925076026) (lf 9799024774) (lf 9799024774)) (lf 88521357598865) (lf 120410416439435) (lf 16443662515)) (node (lf 87420906365067) (lf 4094042157) (lf 1089990970954121427) (lf 3195139)) (node (lf 47830836387863) (lf 16443154611) (lf 12765570287955624935450) (lf 3162439)) (node (lf 120407194837147) (lf 1532079) (lf 66528037642343) (lf 3359103))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 56628003266567) (lf 14832738445) (lf 139104664576213)) (node (lf 7600842263877932630150) (lf 1360113478899384334) (lf 14832836821) (lf 3244315)) (node (lf 100615582834823) (lf 12416639155) (lf 68725718605901) (lf 3391835)) (node (lf 8043618171440365453450) (lf 56630687948871) (lf 1925227) (lf 138548129792016))) (node (node (lf 9597722763) (lf 11879653543) (lf 647245) (lf 136905641238713)) (node (lf 792713258540826760) (lf 97318524493969) (lf 119311441649815) (lf 3326245)) (node (lf 84122774184073) (lf 136901614182553) (lf 1135028616763703452) (lf 3457383)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 13429734148749316948012) (lf 128653330300956))) (node (node (lf 112710479126669) (lf 58827831894059) (lf 63228026200147) (lf 139104127525053)) (node (lf 14161207443) (lf 102816485367955) (lf 8120901657) (lf 3211577)) (node (lf 17044376608787) (lf 846779546229620890) (lf 729121) (lf 3473779)) (node (lf 10671579287) (lf 1663051) (lf 7584194665) (lf 102266795671606)))) (node (node (node (node (lf 4764852231) (lf 1785946) (lf 4764852231) (lf 4764852231)) (lf 88521290481808) (lf 981897982156300426) (lf 2007157)) (node (lf 96216999387271) (lf 15906218155) (lf 1744981) (lf 3293443)) (node (lf 47832446984211) (lf 12685058197) (lf 121510733373595) (lf 3359055)) (node (lf 120407060603019) (lf 1433759) (lf 136905372803303) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 128658296356966) (lf 92919001325703) (lf 92919001325703)) (lf 127005875314855) (lf 5302214727) (lf 136905641074869)) (node (lf 1187857) (lf 11879702695) (lf 14832803989) (lf 3440927)) (node (lf 118209782145171) (lf 1515577) (lf 8389369933) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 12027664488512367419398) (lf 199018785882154) (lf 1245208))) (node (node (lf 11476787339) (lf 12416589993) (lf 5302198289) (lf 136905574121656)) (node (lf 1204243) (lf 132503030800529) (lf 118761685827734) (lf 3408175)) (node (lf 119307817394327) (lf 33539064487979) (lf 778327) (lf 3211625)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 139104127639757) (lf 102265185058846))) (node (node (lf 25840603766799) (lf 10994736881380184383498) (lf 63228026183699) (lf 139104060407996)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 119311441666201) (lf 3440955)) (node (lf 32437539397643) (lf 68723570860061) (lf 1982694) (lf 3309941)) (node (lf 1318945) (lf 50033081278475) (lf 132507057856689) (lf 119858981978166)))) (node (node (node (node (lf 10134560903) (lf 1982578) (lf 10134560903) (lf 10134560903)) (lf 1482921) (lf 630859) (lf 68727329415253)) (node (lf 113811198713999) (lf 12684992653) (lf 7852466261) (lf 3482023)) (node (lf 47832446984199) (lf 31339772796967) (lf 120960977617050) (lf 3539279)) (node (lf 102815008776331) (lf 178126521466952) (lf 136904835915945) (lf 86871082516496))) (node (node (node (lf 900812294115631238) (lf 138554169589866) (lf 900812294115631238) (lf 900812294115631238)) (lf 1035923583082487942) (lf 12322848423038629232654) (lf 1135043461982617780)) (node (lf 3288604689) (lf 792729753094504590) (lf 48934106587159) (lf 3178785)) (node (lf 6715326495144419672198) (lf 11511025036863824265240) (lf 121510733455517) (lf 3408225)) (node (lf 121506572230805) (lf 127007486189767) (lf 15772246187) (lf 131951596797976))) (node (node (lf 13624500363) (lf 15637881001) (lf 925773) (lf 2072701)) (node (lf 3422740499) (lf 32439284441139) (lf 66526426882133) (lf 3522863)) (node (lf 119307817394313) (lf 1414163272303001626) (lf 6376087631) (lf 3391851)) (node (lf 18144022454287) (lf 7047159881) (lf 139104396091565) (lf 119857371365406))) (node (node (lf 43432789794827) (lf 129205167055019) (lf 120410953392339) (lf 8658067577)) (node (lf 117108525670547) (lf 1089973376486105234) (lf 1117012018962530504) (lf 3350935)) (node (lf 32437673615371) (lf 103916399599773) (lf 196819561537574) (lf 3424633)) (node (lf 2214846489) (lf 12175328519691929477130) (lf 16175136944) (lf 138550679928886))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 10625473221738958618640) (lf 120410282221707) (lf 1666395641519685682)) (node (lf 43433863667727) (lf 3288703019) (lf 120410953375891) (lf 1056881)) (node (lf 1237015) (lf 12416622771) (lf 51133398212635) (lf 3260741)) (node (lf 87421711769747) (lf 851282596235411612) (lf 15503777959) (lf 3375485))) (node (node (node (lf 13355835527) (lf 131955220676686) (lf 13355835527) (lf 13355835527)) (lf 56628003282983) (lf 15906480331) (lf 139104933028083)) (node (lf 113811198697607) (lf 25841409253391) (lf 14832804051) (lf 3244303)) (node (lf 87421443301511) (lf 1396146674501828630) (lf 6241869901) (lf 3473751)) (node (lf 8043492070650799079562) (lf 1630279) (lf 1080992019110232232) (lf 126453501706256))) (node (node (lf 2885804043) (lf 3825606697) (lf 13893189774) (lf 13872528070710125068344)) (node (lf 97316510998665) (lf 11216124826914660876304) (lf 12617996332616565440534) (lf 3227941)) (node (lf 48932092911641) (lf 136901614297257) (lf 139103053652125) (lf 3359079)) (node (lf 121506572181645) (lf 118211393151111) (lf 68726792478765) (lf 1277980))) (node (node (lf 95118293049483) (lf 58827026571307) (lf 1728595) (lf 139104664527069)) (node (lf 14161191059) (lf 11289920813158069854226) (lf 66526426882073) (lf 3359031)) (node (lf 7969822190145161576584) (lf 12685107355) (lf 761945) (lf 3482023)) (node (lf 10551960966121102950414) (lf 14564270217) (lf 1135037413930401964) (lf 138549069316126)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 88521223381137) (lf 129206509461643) (lf 134706483585203)) (node (lf 96216999387275) (lf 7315365933) (lf 981902380739747986) (lf 3227907)) (node (lf 47832447000599) (lf 12685090997) (lf 12765570287405265141786) (lf 3211591)) (node (lf 102814874558611) (lf 1532063) (lf 66527500755017) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10847144907794660253702) (lf 15906480269) (lf 139104664576181)) (node (lf 7600842271574581174410) (lf 1360112928808026126) (lf 16443449557) (lf 3490077)) (node (lf 118207768879239) (lf 101717107957911) (lf 68725718605853) (lf 3440987)) (node (lf 8043618172539877081226) (lf 47834057990151) (lf 199018853261386) (lf 86871619387416))) (node (node (lf 10403029131) (lf 12416524455) (lf 7583948877) (lf 136905641107641)) (node (lf 792721505079378060) (lf 132503030849705) (lf 118211661586583) (lf 3211559)) (node (lf 101715094462613) (lf 833265998702641304) (lf 1135028616763637916) (lf 3506535)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 139104396091627) (lf 131951865233436))) (node (node (lf 112711552966797) (lf 58827026554891) (lf 63228026216531) (lf 139104597410012)) (node (lf 12013756563) (lf 133603213615283) (lf 136903762043093) (lf 3277113)) (node (lf 17044376608779) (lf 1548349) (lf 12987084340327049003040) (lf 3506547)) (node (lf 10671579279) (lf 50033081294923) (lf 62129722695729) (lf 1490998)))) (node (node (node (node (lf 2617434119) (lf 1884262) (lf 2617434119) (lf 2617434119)) (lf 434217) (lf 1053955576194228362) (lf 68727597867123)) (node (lf 113809185431687) (lf 12685025453) (lf 5973385299) (lf 3326211)) (node (lf 30238650327047) (lf 16443220149) (lf 120410684874907) (lf 3440975)) (node (lf 120409073885339) (lf 102266796621982) (lf 132506789404873) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 5302214671) (lf 1135043461982863540)) (node (lf 26940249612303) (lf 97318524477583) (lf 16443416725) (lf 3473695)) (node (lf 118208171532423) (lf 66524279136309) (lf 8389369885) (lf 3244381)) (node (lf 85837127663781805736280076) (lf 12027736546106405347334) (lf 15906726091) (lf 113259898847256))) (node (node (lf 13624270987) (lf 11879653513) (lf 925775) (lf 136905573990584)) (node (lf 1543675923) (lf 797232803100295312) (lf 118211594469526) (lf 3440943)) (node (lf 101715094462601) (lf 33539064487963) (lf 778319) (lf 3309929)) (node (lf 8117414157133615890572) (lf 729161) (lf 139104127639725) (lf 1294366))) (node (node (lf 43432789811215) (lf 129204361732267) (lf 12470404365078758055954) (lf 1139544861982818492)) (node (lf 86321931657363) (lf 837769598330101906) (lf 136903762043033) (lf 3473723)) (node (lf 50031738724379) (lf 68723570810909) (lf 1982698) (lf 3342709)) (node (lf 18144022470681) (lf 58829174300683) (lf 16175169768) (lf 128655075131446)))) (node (node (node (node (lf 11208302727) (lf 2031736) (lf 11208302727) (lf 11208302727)) (lf 1482925) (lf 761933) (lf 68727597867093)) (node (lf 113810124955787) (lf 15906349229) (lf 7852499029) (lf 3514795)) (node (lf 84023517546404981246148614) (lf 31339772796951) (lf 120960977551514) (lf 3162451)) (node (lf 120407194820747) (lf 1679561) (lf 136905372803273) (lf 100065222246416))) (node (node (node (lf 900812294652502150) (lf 136355548954736) (lf 900812294652502150) (lf 900812294652502150)) (lf 1035927981128999046) (lf 113813078204559) (lf 2039929)) (node (lf 79724190736521) (lf 1450033) (lf 47834326425623) (lf 3211553)) (node (lf 7895918115861830975622) (lf 11511308765289616048152) (lf 139103053766861) (lf 3440993)) (node (lf 121506572230797) (lf 113812943986823) (lf 129758144315562) (lf 136349643374616))) (node (node (lf 7453250302387237781643) (lf 15637749897) (lf 630801) (lf 14020102025498824900700)) (node (lf 5570224147) (lf 63225610018867) (lf 5973401673) (lf 3244337)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 6376087583) (lf 3457387)) (node (lf 18144022421519) (lf 14564270279) (lf 132507057627309) (lf 126454441230366))) (node (node (lf 43433863536651) (lf 129205167022219) (lf 133605092925651) (lf 8658067569)) (node (lf 99516339658901) (lf 3825639475) (lf 977398781112287384) (lf 3547567)) (node (lf 50029859659787) (lf 139100906021037) (lf 1612345848116068390) (lf 3449251)) (node (lf 2214846481) (lf 120410416455883) (lf 132506990739632) (lf 1523770))))) (node (node (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 129206375243915) (lf 203417369329714)) (node (lf 81605370651179753903570950) (lf 4094009387) (lf 133605092909203) (lf 3162371)) (node (lf 17044108140563) (lf 12685058227) (lf 12765570287955625001034) (lf 3293509)) (node (lf 87421711769739) (lf 1135011022429913260) (lf 127558852591782) (lf 3391869))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 30239724199943) (lf 13758980237) (lf 136905641320661)) (node (lf 113811198828687) (lf 1360113478899417126) (lf 16443416787) (lf 3277079)) (node (lf 100615985504407) (lf 1396146674501730326) (lf 8389369947) (lf 3490135)) (node (lf 8043618172539944263826) (lf 47834058006599) (lf 1117020816129196200) (lf 128652524994576))) (node (node (lf 5033287691) (lf 7046832169) (lf 13893157006) (lf 13872528070709319761976)) (node (lf 6493974569610265067656) (lf 97318524526737) (lf 119311441748167) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 1135028616763703500) (lf 3408231)) (node (lf 121508719730837) (lf 127007486173319) (lf 68727060930637) (lf 113260167282716))) (node (node (lf 112710479093899) (lf 58827831877675) (lf 50033618231379) (lf 139104664527037)) (node (lf 10403111059) (lf 11289920815357093109778) (lf 8120901717) (lf 3424567)) (node (lf 7969822190145161560200) (lf 12550824091) (lf 6241853473) (lf 3391859)) (node (lf 10551960965571011592206) (lf 15638012041) (lf 1135039063399170220) (lf 1425454)))) (node (node (node (node (lf 1543626759) (lf 1687630) (lf 1543626759) (lf 1543626759)) (lf 88521290514584) (lf 129207314768011) (lf 16309182643)) (node (lf 113809185431691) (lf 11879686315) (lf 1089988771796639890) (lf 3260675)) (node (lf 30238650327059) (lf 12416622741) (lf 121510733439179) (lf 3342663)) (node (lf 120407060603027) (lf 1499311) (lf 66527500754985) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 136354072559706) (lf 84122371432583) (lf 84122371432583)) (lf 10847144912192706764806) (lf 1062970472097464460) (lf 139104933028053)) (node (lf 7600842271574581174406) (lf 11879702699) (lf 14564368533) (lf 3359007)) (node (lf 118209782161559) (lf 12282290327) (lf 8389369941) (lf 3473755)) (node (lf 1286173) (lf 56630151012359) (lf 199018853261354) (lf 100065759117336))) (node (node (lf 13624254603) (lf 11342766217) (lf 647241) (lf 136904835801273)) (node (lf 792721505079378056) (lf 132503030849681) (lf 118761685926086) (lf 3309863)) (node (lf 119307280507029) (lf 1116994424628740264) (lf 1135028616360984732) (lf 3539303)) (node (lf 8117414157133615939732) (lf 1646665) (lf 132507057873101) (lf 138548935098396))) (node (node (lf 918828892453707914) (lf 58827831861259) (lf 50033618214931) (lf 139104597409980)) (node (lf 14161240211) (lf 133602810945683) (lf 119311441764505) (lf 3359035)) (node (lf 32437673631771) (lf 68723570860085) (lf 16309379303) (lf 3539315)) (node (lf 10671546511) (lf 58829979623499) (lf 7584161841) (lf 113261912113206)))) (node (node (node (node (lf 4764917767) (lf 1917034) (lf 4764917767) (lf 4764917767)) (lf 160532187676712) (lf 1053962173263995018) (lf 66528306159701)) (node (lf 96217938927759) (lf 11879686285) (lf 6241820755) (lf 3350935)) (node (lf 47830836371463) (lf 16443154581) (lf 120960977617098) (lf 3457359)) (node (lf 102815008776339) (lf 630857) (lf 132506789404841) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 819750800968704134) (lf 5302181903) (lf 1117027414004367540)) (node (lf 2214731791) (lf 11879702671) (lf 9003002018649834406036) (lf 3490079)) (node (lf 118209782210711) (lf 66524279136297) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 121506840682651) (lf 12027736550504451858438) (lf 15906726059) (lf 117657945423896))) (node (node (lf 11476885643) (lf 15637815465) (lf 647185) (lf 136904768684216)) (node (lf 1812111379) (lf 1080961229026328744) (lf 1777753) (lf 3457327)) (node (lf 119307280507017) (lf 32439015923739) (lf 778271) (lf 3342697)) (node (lf 1302559) (lf 860233) (lf 130307900154029) (lf 113260301500446))) (node (node (lf 43433863553039) (lf 102815948431499) (lf 12470512451469814947858) (lf 1139544861982818492)) (node (lf 117108257235091) (lf 1089973376620331187) (lf 136903762026649) (lf 3506491)) (node (lf 32437673615379) (lf 103916399665309) (lf 1892455) (lf 3252619)) (node (lf 18144022470673) (lf 58829979607051) (lf 132506990739632) (lf 131953610063926)))) (node (node (node (node (lf 13355786375) (lf 2064508) (lf 13355786375) (lf 13355786375)) (lf 12081004712) (lf 893005) (lf 68727597867061)) (node (lf 113811198697611) (lf 15906218125) (lf 6241820693) (lf 3547567)) (node (lf 87421443301523) (lf 31339772698647) (lf 120410617757850) (lf 3359063)) (node (lf 120409073901723) (lf 1745097) (lf 136905372803241) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 1035927981531652230) (lf 13893189830) (lf 66528306077753)) (node (lf 97316511015053) (lf 62125695688749) (lf 12617996333166656897094) (lf 3244321)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 121510733389981) (lf 3490145)) (node (lf 121508719730843) (lf 127008023060679) (lf 1941613) (lf 138548666662936))) (node (node (lf 86321394720907) (lf 8560118009301034123400) (lf 925769) (lf 14020102025498824900668)) (node (lf 3422773267) (lf 63225878454323) (lf 8120901719) (lf 3162419)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 6376054863) (lf 3309933)) (node (lf 17044242358287) (lf 15638012103) (lf 139104127393965) (lf 128653464518686))) (node (node (lf 25840603750407) (lf 837765199746654346) (lf 118211795902611) (lf 1056893)) (node (lf 117108525703317) (lf 4094074931) (lf 1117012018828214424) (lf 3178821)) (node (lf 50031738740763) (lf 139100906021021) (lf 196819494158374) (lf 3539321)) (node (lf 2214830105) (lf 129206509478091) (lf 1990771) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9a420c483099d 0x1d12161c7a10586 0x1e3435747458f1a 0x210e02984448d5f) (w 0x20f641e84eb0f75 0x2a2422c17f03c1 0x26c222484780a6 0x1dee3be877a9093)) (q (w 0xe8a425c021088d 0x1df439e484d89e6 0x21462c58640909f 0x19e2429c6af0e71) (w 0x1de2350c6a10f16 0x1e343c548558f1a 0x215e33c87390f17 0x21442bc87450ef1))) (q (q (w 0x1e3437747458b16 0x1f84231879a8ddf 0x1c1c39b86c890b3 0x1d2a42dc39b042e) (w 0x21762bf874b8d36 0x19e43c5c78b0ef1 0x1b92430c85110bf 0x102428b46e590aa)) (q (w 0x218e1d2843e90ab 0x2a432c3c3087d 0xee41e283a30802 0x21a621783a290cf) (w 0x1112435c0510889 0x1a7c35c486d87fe 0x21c604a844690df 0x19e2439c229054d)))) (q (q (q (w 0x1a7c3cb48758f2a 0x1ad235cc6b90cf2 0x111a43bc6d70eca 0x2642234879874a) (w 0x21f623187a090f7 0x78a43fc12d09a5 0x9ac154488182fe 0x2216179800a9107)) (q (w 0x1b0436fc7810dbd 0x18ea443c21705ca 0x4240f248898622 0xc1417a488b83f6) (w 0xa44149866e911b 0x22462e685f4911f 0x195a449c5cd0b79 0x1894308489589ea))) (q (q (w 0x207c1bf87fc912f 0x1e1c3c4873a9133 0x22762ce86509137 0x1cfa44fc34302b9) (w 0x1d9438b473f8e82 0x1c663a087188e2f 0x1a6437346d98db2 0x63c0c9800a8d33)) (q (w 0x1ca63c687288dcf 0x1a7437b48a18e72 0x1bc63c486f09147 0x228c39848a58d62) (w 0x229e33f881e9147 0x634454c1910015 0x6140c3800a9157 0x1e463c88678915b))))) (q (q (q (q (w 0x1472457c40b101d 0x2132458c53d07fa 0x1a6c36b484d89de 0x22ce2a988108d37) (w 0x69e0d48009034d 0x6640d4c19d0015 0x1b963728326916b 0x1c8a45bc2d906b5)) (q (w 0x22ee35988b98efa 0x1e3438f48bd8986 0x22fe34c86b28e3f 0x19e436b87650f25) (w 0x1b6a460c2ab0daf 0x22e438a46db8d3e 0x230e29e83a28e2b 0x23163f884df0ff1))) (q (q (w 0x1e1a463c71f0e71 0x1a7435b48c98f12 0x1ade27a86548d3b 0x85c37587830d85) (w 0xb9c34886e09197 0x1bfc1cd46918d8e 0x85c34b86ca8d8f 0x1b2e205851c8d2f)) (q (w 0x1952370c0eb0a35 0x133422448cd8c4a 0x234624284d0919f 0x234e407809d0015) (w 0x1c4a13dc27b0b79 0x1e2439547138f1a 0x111a390c72111ab 0xee422348d78786)))) (q (q (q (w 0x236e312865091b3 0x1ad246ec6811039 0x17642fc48df8e2e 0x238e341881c91c3) (w 0x40a472c74b0e49 0x239e18984b3038e 0x111c21f80550151 0x23ae45e81e491d3)) (q (w 0x15f2476c40b0a2d 0x14fc0e648ef8b16 0xaac43b81e491e3 0x15141c181d290ef) (w 0x13bc23f84d091e7 0x92c12885fa91eb 0x1e563a0879491ef 0x17ea47cc6b903c9))) (q (q (w 0x16541f448fb87c6 0xa4414e85bc91fb 0x1d663c6875891ff 0x17ea3c6c3c7088d) (w 0x9ac1ae49018b12 0x119428f490386e6 0x1da63be8768920b 0x16fc2fc46f38de6)) (q (w 0x24261e28446920f 0xb2485c25305a9 0x96c1f4490d878a 0x24463bc8646921f) (w 0x244e09a81310015 0x1a1a48ac029088d 0xc36089178f02 0x9941368919842e)))))) (q (q (q (q (q (w 0x246e275864484db 0xab248ec7890ecd 0x1e243a3491f84d6 0x1a1c00147478ece) (w 0x102c22246878d12 0x1d9e30a86048d13 0x146a369c7890da5 0x1a7c37c419f833e)) (q (w 0x1be619c891a8d3f 0x1e1248dc2290afd 0x102422449218dde 0x249620484449247) (w 0x2442493c4631049 0x173433649118b16 0x230e29c88c29253 0xee421f492b8a2e))) (q (q (w 0x24be3098670925b 0x68428d49318a42 0x24d63b2875c9267 0xc5433646f58dea) (w 0x9ac2d849378ce6 0x16c437a835c9273 0x24ee3c4875a8deb 0xd6249ec3bb088d)) (q (w 0x16542fa493f8d3e 0x1b4e369875a9283 0x19ca3adc2290645 0x1e0438e49438962) (w 0x147a4a2c6ff0e3b 0x170433149478812 0x147407781a89293 0xce440e494b8a2e)))) (q (q (q (w 0x253e1c887d4929b 0xee426949518aae 0x255622c881892a7 0x1d224abc4830a3d) (w 0xf0c22447498efa 0x25662ab87d48efb 0x13524adc3730f89 0xe8a4aec0270056)) (q (w 0x22d428f495f8956 0x15442ab88130faa 0x234a4b0c8b312ba 0x1114469c80f0146) (w 0x204c40787d5090a 0x25842a885550aae 0xe4c4ac49619166 0x254445983c3047e))) (q (q (w 0x1554407423f8056 0x134211fc23f12a3 0x25961e5896387ba 0x121426a813112b1) (w 0x8fc45985511026 0x22bc40949598016 0x111a457c5510aaa 0x22bc4ac423f847e)) (q (w 0x8c11f495992c2 0x169a11fc95112b2 0x25662fa85f904ae 0xff44b0c5511025) (w 0x2544204896092cf 0x259e4b3895092d3 0xf142ab88b50fa9 0x105c28a88b309aa))))) (q (q (q (q (w 0x25a402c8967082a 0x25a61e284d492cf 0x2c26983e51219 0x11ec24288670746) (w 0x146a433c3fd0816 0xf74486c3a30956 0x8fc43384d509a2 0x155440783fd12ce)) (q (w 0x234a11fc9611166 0x155c40987d5090a 0x22cc26a88678aa2 0x8fe11f8431087a) (w 0x25424b3c4230a35 0x9ac3fe423f847e 0x1f54469844092a3 0x15542ab8485101e))) (q (q (w 0x25ae11f88b309aa 0x156c407823f087d 0xe8a4b5c96b1026 0xc4431c496d894a) (w 0x1fb24b7c6510cae 0x219c28f49718722 0x1f541e288b5088a 0x1544409823f0aae)) (q (w 0x22cc4b58555101e 0x22bc04e88ce847f 0x203c2ab87d51226 0x67428f823f0aaa) (w 0x155c3ea8913115e 0xc141a6423f847e 0x8fe11f89608aab 0x194432a825b0b49)))) (q (q (q (w 0x22be49a85b090cf 0x22ca4b0c1ef088d 0x245c37f423f847e 0x246237fc39b0006) (w 0x19ca459c2db05c2 0x12b4336491786da 0x25ce251851692d7 0x153201cc0390745)) (q (w 0x11222a5c54b0742 0x120c268454d80b2 0x14f4201851c92eb 0x21fe426887e92ef) (w 0x19424bcc409087d 0x19524bdc5a309e2 0x13524bec65104b6 0x1a4410b496392c6))) (q (q (w 0x25fe21580ca8d23 0x7824b3c9670a3d 0x1ac24c0c5610216 0x1e2c32249838f12) (w 0x261630a878b8cf2 0x1e3a4c3c8570ad9 0x19e4283898991aa 0x154433f85271317)) (q (w 0xfb41f986fe931b 0x2296452835c931f 0x146c28b80590829 0xc9445f81e49323) (w 0xc3414e821e9327 0x265632a897d0cda 0x12da4cbc4290bc9 0x19024ccc4cd0996))))))) (q (q (q (q (q (q (w 0x16b24cdc5890c26 0xf8401e499d8b82 0x268612c899f803e 0x1caa4d1c5930bf5) (w 0x142c422872b9306 0x119c37f498382fe 0x5c428549a588de 0xa644cb49a787e2)) (q (w 0x21d24cbc5fb0bea 0x1cba4d4c7310e82 0x16cc283875d0eca 0x5bc0f0475d87e2) (w 0x42c27088bc8ecb 0x11ec20949819302 0x6401e49ab8746 0x13524d6c0d1019a))) (q (q (w 0x149c28549af8786 0x21ae02c886a9363 0x228628488a10ad9 0x1c424d9c2590075) (w 0xc1fc86950df6 0x26d645f832487f3 0x1c8e391884f0ad9 0x782221c0710885)) (q (w 0x172427c119117a 0x17c06448bd80be 0x19e43ca8726936f 0x1ae442247958986) (w 0x26ee3c786789373 0x1e3a4dec527130d 0x1e1e33c87870f12 0x1c241cd47898cba)))) (q (q (q (w 0x1e3e017815c8e13 0x11124dfc7850cbd 0x1d0439349c1811e 0x1e5608c87948e4f) (w 0x1e5a3c9c7930cf1 0x19e41af89c38d3e 0x1ba637e86e8938b 0x271e33c83250f2e)) (q (w 0x2726267802909a1 0x272e2228025087d 0xca24e6c37306b5 0xf2c26749cf8dd2) (w 0x272c1e649d19392 0x4640f049d3887e 0x275e2c5857893ab 0x1cf639e88b90981))) (q (q (w 0xe6a4cac9950ce1 0x116c1cd47038e06 0x18843b887610e0a 0x276e2c9865093b3) (w 0x16f24eec6250cd9 0x5fc1af49df9086 0x278e1ff89d293c3 0x279631482e90c21)) (q (w 0x13fa4f3c17f0a15 0x27a626784d5025e 0x191a383c7070735 0x100c495485f90be) (w 0x27b62cf821e93d7 0xe6a4f7c28f0bf1 0x13dc32a4945928a 0x27ce2c485f493e3))))) (q (q (q (q (w 0x1d0439849f58af2 0x68e0d1851e8e63 0x16f24e1c9c30cf1 0x16242bc49ef93de) (w 0x27e608c832493ef 0x12da4fdc17d1349 0x270c1ad44b781fe 0x277e20689de9387)) (q (w 0x262633c89890a11 0x17d24fec3c3099d 0x1a0442849ff8b26 0x222e2ab888a90a3) (w 0x23ca47ac12311e9 0xeec47e406d80da 0x1be634186f891e7 0x26c2422c55d1089))) (q (q (w 0x1a043a248fd8aa2 0x26c62a889bc8e8b 0x22824c0c5571301 0x1a4c00148a18aa2) (w 0x1a5634a80028d27 0xa345c68b0005 0x1a3c001468d8d1a 0x1a3e36082168007)) (q (w 0x85a360c6c3042d 0x1b2410b46c38d8a 0x1b16380839a842f 0x19e21cdc7050735) (w 0x1d0435646798f2e 0x1aa637e86a88d5b 0x1a2a364c7810e15 0x1e0c360468b8f06)))) (q (q (q (w 0x1b163c186c48d83 0x1b0a346c7770d19 0x1ddc38146c38eee 0xe3b080028dfb) (w 0x1a4a1cdc7610735 0x1cdc38346938e6e 0x1a5637d86948e03 0x260a37dc56113a9)) (q (w 0x19fc4d847038aba 0x1c1e0fd89808e0b 0x2732385c5610f29 0xcb4446473782ea) (w 0x1d8621485f88e83 0x216a3bbc5d912b1 0x1b8a3c0c58d0b1e 0xff44e947838d26))) (q (q (w 0x10ec46f81e28f2b 0x237e02a84168f2f 0x17924c0c447087e 0x260e2fa85fb0532) (w 0x26c64ce89350f25 0x26f6338829d0bc5 0x273608b81110d29 0xfac22249d583ca)) (q (w 0x280e31389da9403 0xe9e1d683a70dfd 0xa02502c0eb0919 0x1ae40f04a0780a6) (w 0x282623286108d73 0x265a490c92106b9 0x24ec2d64a0b8b26 0x283e2128672941b)))))) (q (q (q (q (q (w 0x19cc2cb829505a9 0x28462ec85f50bf2 0x1342509c3c90015 0x119428d4a15825e) (w 0x135250bc4c102d2 0x11cc4c74a198792 0x263e3c3866088e7 0x10ea50dc5bf0cb9)) (q (w 0xf342234a1d8e2e 0x105c50fc055000a 0x1802511c9d31443 0x19c2512c9bb123a) (w 0x4342604a2786fe 0x28ae30986009453 0xa342e587010ebd 0x1d7e02a800a8b97))) (q (q (w 0x2a516c0590015 0x28be28a886b1396 0x216e2e485c710b5 0xed2518c30d043d) (w 0x19b2519c6950e1e 0x28d631789bd937a 0x145a51bc62f0cd9 0x134251cc46507d6)) (q (w 0xc543394a3b88ca 0x28fe18a8636947b 0x402396c7690e59 0x29060ea81d101c6) (w 0x19ca521c02509a9 0x16b251fc66d147e 0x251423b4a458b7e 0x262e1f8898a88ef)))) (q (q (q (w 0x1342523c2490b21 0x15141d14a498252 0x29363398a4b8a86 0x293e2fc82950ce5) (w 0x87a4b5c4ab12d5 0x11942674a5185a2 0x3ac2484a53874a 0xefc52ac4d3099e)) (q (w 0x296608284d094af 0x17d252dc5cd0ae9 0x4a42694a5d87be 0x130c007843a94bf) (w 0xc043114a61875a 0x161a531c6410c8e 0x17644c84a65877e 0x37423c4a678b9a))) (q (q (w 0x147223cc4bf0986 0x1912534c193081e 0x87a523c641148e 0x63c0054a6b8702) (w 0x1bf439a853694db 0x1bf621380c88a6f 0x2a39ac1391431 0x19942fa4a19890a)) (q (w 0x29c61df84ce94df 0x226e330889b0ad9 0x16544b1832f0b0d 0xa4413f4a73877e) (w 0x29de0c9895694eb 0x19ca53cc03504bd 0x1cf42b6436586ca 0x29ee30489288e7b))))) (q (q (q (q (w 0x133a53ec3c909a5 0xf8c4484a7f94ba 0x29fe2e68a7f1503 0x2a541c6090cdd) (w 0x2a1e0968a858246 0x123a544c0f501e5 0x22da545c51d01de 0x2a3628d861102d2)) (q (w 0x295a547c465097d 0x16544c14a57873e 0x41451d4a91873a 0x2a562ec8a3e9527) (w 0x2407784150a39 0x87a54bc991091e 0x14ec1d14a9986fa 0x4d453e4a9b8a7e))) (q (q (w 0x2a7e2e689fe953b 0x1952550c5d90cd9 0x25ba551c33309ae 0x2a962c989db094e) (w 0xe8a553c5cf0be9 0x13b41d14aa98b3a 0x4e453e4aab89e2 0x13e427b83a2955b)) (q (w 0x2ac6258896e955f 0x145a559c59313b6 0x23fc3394a8b9516 0x174c1d14ab58baa) (w 0x2ae60c7851a956f 0x2aee19982d90661 0x2af631883410ca5 0x2afe31883790ce1)))) (q (q (q (w 0x1952560c2530bf5 0xc5431c4ac38682 0x2b1e1c18672958b 0xd1432b4ac98baa) (w 0x17dc12986569597 0x592566c5cd0b3e 0x16244484acf806a 0x2b4e318821e95a3)) (q (w 0x18e256ac28f05a9 0x87a56bc5a50436 0x11ca56cc3810706 0x18a4561447388d6) (w 0x2b6e16885fc9587 0x15c256ec29d0ce1 0xd9c17a4adf8b26 0x184418280ed0656))) (q (q (w 0x109428b4ae18ca6 0x14f44ee4ae38852 0x120c5718aaa95cb 0x18a4176861095cf) (w 0x2aac5738ae495d3 0x31e03480c695cb 0x2774337837f0a91 0x176c3374ae78c4a)) (q (w 0xe8c2ec89dc95d7 0x2bbe24088c315db 0x218a578c3ff087d 0xfac21f4af387d6) (w 0x12fc579850695eb 0x274a579c71f0e52 0x215257bc43f07ba 0xff44324af98946)))))))) (q (q (q (q (q (q (q (w 0x2bf61ff83a295f7 0x134a57fc3a50af1 0x219a425c3c51096 0x1122580c39f0c5e) (w 0x23c0054b03811e 0xe8a583c095160b 0xb442fc4b098c5e 0x2c36205843e9617)) (q (w 0x2c3e25884a710a9 0xe8a514c4e11451 0x28dc1d14a35946a 0x1d7c2234a379186) (w 0x1d7e1e188651096 0xed2588ca9b0a39 0xed626084bf002e 0xf0c3af80eb09a5))) (q (q (w 0xee452a475f93fa 0x12ac57c4b13873e 0x2c561dd843e95f3 0x28ba58bc40910c9) (w 0x102442a851d01de 0x3de07b80f2945f 0x1c3258cc6150cc1 0xe7c2a4470d8d8a)) (q (w 0x2c7608c81e49637 0x1882579c46d15e5 0x111a310c7010ee6 0x108c4af4b1f80e2) (w 0x2c8e2c485869643 0x142a592c40910c5 0x1882593c8750e62 0x1112181c3030936)))) (q (q (q (w 0x4cc268449b881a 0xc0c32e4b29890e 0x10942fa43038cc6 0x2cb62c988651657) (w 0x2cbe1d1859d1305 0x278a598c48709a1 0x25ac1d149e3873a 0x19ba4b5c5cd1502)) (q (w 0x176c599c5f9052a 0x219446f8446966b 0x46442248df8786 0x2ce61f184fa966f) (w 0x260a59dc30705e9 0xfac22449839656 0x2cf630986109657 0x25b259fc5cd0bf1))) (q (q (w 0x1c043b9496d8846 0x2d0e2908a2e9683 0x16ca5a2c3c70891 0x122455c426f84de) (w 0x8d41e385869573 0x2d262518490968f 0xf0c26980eb13f9 0x3bc07389ae93fb)) (q (w 0x1db6393876c9697 0x195a54ac3a11529 0x8da5a6c59b0696 0xd143294b4f8496) (w 0xef42234b518b36 0x2d5623684c096a7 0x7c252fc84d14bd 0x11b425f4b57830a))))) (q (q (q (q (w 0x2446350891096b3 0x2602451c8a306b9 0x2d6e1ce83dd1502 0x17d45aec6650ca1) (w 0x4244c94b5f8b3a 0x2d8e316866e96c3 0x17d25b2c69f06b9 0x19b25b3c3a30852)) (q (w 0x2da62ec85f50c92 0x16a25b5c4ad0c71 0x216a5b6c3e304ae 0x142242dc61f0c3a) (w 0x3ac0054b6f82ea 0xf142694b71804e 0x2dd6231879c96e7 0x1c123f7c4550fdd))) (q (q (w 0xdcc3314b7789d6 0x1fbe3f787f696f3 0x1a525bacb750fed 0x1a4a5bdc17702f6) (w 0x195a5bec17902fa 0x26864cf89a104ba 0xad601182b5169d 0x17e2221c3eb0885)) (q (w 0x2b8428d4b4f856e 0x1122570c5930aea 0x128c2464b7f813e 0x16f415785f89703) (w 0x147407785169707 0x2e1e1c08670970b 0x2812475c10b11d5 0x1c8425f4a058946)))) (q (q (q (w 0x2d0453147218a1a 0x33412a899e9683 0x38c0ea499f8192 0xf9c4d64b8983a2) (w 0x19ca4d6c0d104ba 0x8f25c5c2950532 0xa542fc423d84a2 0x5c42ae81e284a3)) (q (w 0x2e3e1dd83a2971b 0x8043e04b919162 0x2e562d585709727 0x2e5e1e280950881) (w 0x146a438c3c510e1 0x4e40054b999186 0x2ac43284b9b8266 0x25bc56b88669563))) (q (q (w 0x179614985e495af 0x197a5cecb4909a5 0xf741e54b9f8b8a 0x25964b284d49743) (w 0x1112486c9671219 0x128c2694ba3884a 0x1e325d2c3c512d2 0x258c4864ba78146)) (q (w 0x1b4c2d8490d89a2 0x2eae1f185869753 0x147a5d6c3a50afd 0xefc1d148cf919e) (w 0x2ec62328606975f 0x19c433784290a91 0x1bce37986049767 0x233a1d9c70d0765)))))) (q (q (q (q (q (w 0x2474302470d8816 0x2ed636d82a6919f 0x16ca5dbc2e30645 0xf7c2694bb987d6) (w 0x19a45624bbb87c6 0x13440128ba0958b 0x150428e4ba189aa 0x12942474bbd8316)) (q (w 0xe8c2408b98977f 0xb6c1b783589783 0x2f161dd8baa9787 0xf324fbc9f70ca1) (w 0xf741e64bc787be 0x2f2e2ce85f49793 0x1e6a5e6c455101d 0x1e8a03bc077010a))) (q (q (w 0x1de03b87d700e6 0x20625e7c08511f1 0x4642604bd188aa 0x2f5603580d097a7) (w 0x1e825ebcbcd1031 0x1f5a5ecc7d503fa 0x1d6c3f34bdb88aa 0x1f5c0b787c68eb7)) (q (w 0x14d42b64bdd8ffe 0x2f6e5ed87e097bf 0x2f860f980d117b1 0x1f5249fc93f0cf1) (w 0x1f825f1c80f010a 0x115c3cf4be588aa 0x11543ff479f8ffe 0x1444252849097cf)))) (q (q (q (w 0x2fae22b880e97d3 0x66c0054bed8f42 0x115c3d04197832e 0x20541d5881097df) (w 0x2fce231881897e3 0x18da5fac4a50919 0x2b7433646379286 0x18d631b86349287)) (q (w 0x1f3a31bc457124d 0x20b23e7c5270a52 0x1ee2416c82108aa 0x17da417c82f09d6) (w 0x121c4b249278b9a 0x1ea622a87a895bb 0x141c1d28a1d0e5d 0x1e844aa88d28e5f))) (q (q (w 0x1f2429a883092ab 0x189433747cf8f9e 0x1c8e3918b54943b 0xfce1f983ed1349) (w 0x33a2f1c4290bc5 0x2fcc3d04bf7806a 0x28263098a0897e7 0x18de31b87a90f45)) (q (w 0x178e33785e30ce1 0x1e8e26889c90275 0x17c23d4c1930a39 0xdc0af4bf98b16) (w 0x173451e892897f7 0x2ff62c985f6947b 0x2ffe31883790cdd 0x2b02600c7690c0d))))) (q (q (q (q (w 0x115c3cd4c038b3e 0x2b065608656980b 0x142a603c5cd0cdd 0x65428d4c0987e2) (w 0x295400383ca9817 0x2aac5c04c0d8922 0x96c1f185a8981f 0x9ac2d7425b8c9e)) (q (w 0x193e29387da8b53 0xe8a36fc6df0d1d 0x1640d64c118b32 0xcbe19784d29827) (w 0x20fe33f8683107d 0x305652583830ced 0x2c9a42ec85d0f25 0x13843de4b2782ea))) (q (q (w 0x13ac3db47bd89be 0x183407882fa982f 0x1d1c30342fb8616 0x305c415460d8af2) (w 0xf7c4e847478f7a 0x11543dd482b899e 0x305e2cf85fa8f77 0x59a60cc04f00dd)) (q (w 0xeec4bc4c1b81fa 0x2abc1a48c1a983b 0xf8c1f38166983f 0xe8427e4c218b4e) (w 0x13245024c23873a 0x2b162588ac4940b 0x279a5f4c0ef17d1 0x19ec58c49e78aba)))) (q (q (q (w 0x252633e89489633 0x2d525e9c56117a5 0x156c4d34b558ab2 0x15762ae8880934f) (w 0x2f82440c5611639 0x1a044304b1d83ae 0x261633d898490c3 0x29823aec55b0eb9)) (q (w 0xe743ca4a618abe 0x1c862ac87208f2b 0x2752475c56111d5 0x1405749d58ac2) (w 0x154c51440ad815a 0x154e2ac8b58815f 0x262a514c4f11625 0x1564579498b8ab6))) (q (q (w 0x290e0108a4295e7 0x146a589c4091091 0x160c11e4b598a42 0xeac2be423d8056) (w 0x2f861e584d28b07 0x309640f85c10b5d 0x14320ffc1ff0f89 0x1bac19d4af595ea)) (q (w 0x28c5a946eb8d82 0x30a61d489a4984f 0x2a615c3150ca5 0x1432616c0a5013e) (w 0xfc42d94c2f87e2 0x30ce2ed85f89863 0xf20d2c0e70349 0x10b40374c3587ce))))))) (q (q (q (q (q (q (w 0x176c31a8aea80df 0x2b5e2588ad68c6b 0x2d12158c2b10889 0x120c4e44aeb814a) (w 0x30de0ca851c968b 0x68a50ac4651429 0xf744af41a3881e 0x1c2261cc4d109aa)) (q (w 0x1db4302444d889a 0x2d662328b588edb 0x1e1e33d87871631 0x28262848a090cc1) (w 0x21d435087310f0a 0x30f62cb85fa9877 0x2dae3298b6b0cad 0x87a61fc2e30649))) (q (q (w 0x1952620c341068a 0x1bcc1af4c43869a 0x147428b816908ca 0x31160b787c88de7) (w 0x1b4e15386d30b51 0x2ea61358ba91105 0x1bd2623c6250ca5 0x5fc62246f584d6)) (q (w 0x3126325866e988b 0x1eda625c5db043d 0x261a3dbc1190212 0x8fc3d8868309d6) (w 0x5d40bf87c0989b 0x1f4c08588008f83 0x42c3f847d38f62 0x269a3d7c7b70f5e)))) (q (q (q (w 0x2ed433c47b791aa 0x24325dac2290fe3 0xf8c4204c4f8906 0x158c3cb4c5187be) (w 0x314e33e87928f2f 0x31561d580850875 0xa9a62bc119064d 0xb841944c5984c2)) (q (w 0xd241a0813a98b7 0x238a62ec009000a 0x151a62fc8a70c62 0x31860e781cb00d6) (w 0x195c4ff85cf155d 0xb0e161881898c7 0x220c3fa82291065 0x94c16b48338556))) (q (q (w 0x319e2e085a898cb 0x334064825505ad 0x31ae451850a98d3 0x31b614f82990199) (w 0x78a637c52103a1 0x1c02638c17f00e6 0x14bc3844c738a5e 0x14cc6394c758a66)) (q (w 0x31de131869698e7 0x31e619b83350d2d 0x249263dc3eb13cd 0x8a42bd4c7d80e2) (w 0x1802640c58b18ff 0x102c4e04c8388ca 0x321e2448932990b 0x2802644c0950f19))))) (q (q (q (q (w 0x24d42d74c8b80e2 0x323e2048b84991b 0x194a648c17b0d0d 0x32346294c938b26) (w 0x2d9433c4c958b82 0x325e1ff85bc96cb 0x100c2de4c998b9e 0x16fc4ff4c9b8b9e)) (q (w 0x327e15b8444993b 0x282646488d51411 0x1a1a650c5950bf5 0xf5437f4ca3822a) (w 0x10425080d5001e 0x7842b686610842 0x1e140da81b303c6 0x1bbc356869d0e7e))) (q (q (w 0x5bc29a835b0dee 0x10633f855706e6 0x17ea06ac597124d 0x3d409f41b38b42) (w 0x108639589a6836b 0x2dba250c66b0bf1 0xc2c33845578a52 0x184c494430b860e)) (q (w 0x1bbe25781d48d5b 0x196237bc6250ce1 0x173c4ff49278b46 0x23ec21483a2934f) (w 0x11944a34ca58bf2 0xcdc1118322994f 0x2ee65dc84449953 0x328a648c1771921)))) (q (q (q (w 0x9ac49f4ca3821e 0x32ae2ec83a2927f 0x186610b86190c05 0x19c2656c2bd0555) (w 0x1e43494caf9186 0x18ac3384cb180fe 0x1f663d787d89967 0x15ea652c4ab1949)) (q (w 0x5fc5044ad195a2 0x22de0bf88b70a4e 0x16f265ac2cf0bf1 0x2aa265bc28f0532) (w 0x17762fc85fb0bba 0x19ba65cc0690199 0x292a65dc311061a 0x233462386f707c6))) (q (q (w 0x16941f18654997b 0x58a65fcabd0c62 0x95c4484cc1806e 0x33162ed89fe9987) (w 0x178a663c3dd0b0d 0x250452645e38c62 0x166427c8656949b 0x24ec2d94cc9868e)) (q (w 0x2142ae4ccb9376 0x24e61f88938999b 0x204a667c33f1835 0x334e40f8cd18e0a) (w 0x161a3c1c78305cd 0x1a7437d4cd5874a 0x1a34355818299af 0x1aae06f87828307)))))) (q (q (q (q (q (w 0x1e0e08c89b50df5 0x16f24dac5270cc1 0x115441c45d78bae 0x336e1d5891a99b3) (w 0x268a60bc2d3182d 0x168c32b4cdd859e 0xa545fe45a38746 0x2f8c47c4bfd853a)) (q (w 0xea66fc7d50fce 0xf8c27e403b87ce 0xf9e32a86530956 0x1ed24c7c527131d) (w 0x25343d947bb8f76 0x1ebc08687ac929b 0x2140f24ce18972 0x33961a4865499c7))) (q (q (w 0x174c64b4ce78c62 0x1cc425d8508992f 0x33ae1688c3299d3 0x87a460c2291181) (w 0x33be1688ced85a6 0x1ae2678c3a50aa5 0x33a64c3887519d2 0x1ae439385030981)) (q (w 0x2172679c875130e 0x17d267ac2290756 0x148448b4cf78b3e 0x33e616980d4922f) (w 0x23f2327c64f0fc9 0x10845c64cfb886a 0x33a60bf8ce88843 0x195a67ec2d91385)))) (q (q (q (w 0x1a745c64cff8b26 0x198420f85ca971b 0xd2410f45cb8cba 0x148c22f87089a03) (w 0x32e61688cb89a07 0x142a682c06b0191 0x26ec46a8d078836 0x17646344d098a4a)) (q (w 0x343603480c89a17 0x7420dcc1b90191 0x23c0644d0f80d2 0xd40644d1180be) (w 0x345602980c89a27 0x345e00280070359 0x343a68cc06b0399 0xaf40684d0f8706))) (q (q (w 0x10bc5c48c129a37 0x14ec07f81cc9a3b 0x348607e815c9a3f 0x2b3a125c24b019d) (w 0xe0c50e4acf8686 0x106c1fd4d238baa 0x31d62278c749a4b 0x1ae261ec2d31879)) (q (w 0x1fc6588b7d0222 0x6ce16981b29a4f 0x1a413c85d10541 0x347668e81d08543) (w 0x57a4e1c2e31385 0x11544044d298956 0x142c23985089a57 0xd24314865488e7))))) (q (q (q (q (w 0x160e11485829a5b 0x3392483c9070b61 0x11543e64ce58c26 0x34c669587fe9a5f) (w 0x34ce1a5859b0ca5 0x34d627b80ff02c1 0x34de171846d0c0d 0x34e61c3829b0399)) (q (w 0x33269dc2951865 0x186045806105a2 0x17da69ec5d913fd 0x22643e245f7948a) (w 0x168e58085a29133 0x1c2219ec8cb0679 0x1fc0ef86951a12 0x30a426148cb80f2))) (q (q (w 0x16345314a458982 0x1a5429187730e12 0x44438289871a4e 0x1fc03c8a4503ba) (w 0x22e4350877909be 0x76c68347738f22 0x23543b98525130e 0x1f123b9c4df1376)) (q (w 0x9ac4f04c2983f2 0x341e29487c493c3 0x318e1a3859318c5 0x7f60fc81fd0f31) (w 0x1f92062c0c5085d 0x1e6a3ccc80d0aba 0x1eca0fec1fd1726 0x42c6794b9383f6)))) (q (q (q (w 0x2f7435c4cf389c2 0x20d25eec10b08aa 0x21422a88eb0756 0x20965ee88249a4f) (w 0x11543da84eb104d 0x13ac4054827907a 0x14d4414483d8f62 0x31c43d547c78f8e)) (q (w 0x209c2b64bdd901a 0x7442598100904f 0x22e450b44b38396 0x148408587910d72) (w 0x285e27081fb130e 0x31c627081fb1a4d 0x2222693c49d1681 0x2c3c31d4889961e))) (q (q (w 0x2c3e211805c8c77 0x17e23ccc7991061 0x34fe46f8865084a 0x13fa6a0c08f088d) (w 0x11543e34d438742 0xf0c2694d458ada 0x13541ee84fe9a8f 0xe944f44d4989a2)) (q (w 0x116c22f8d2693d3 0x1a844c388610ef2 0x9243754d278b16 0xae015823a9a97) (w 0xcec376845f0735 0x214442f861d0c3e 0x1a842c5845b0ef2 0x1d9442287c88677))))))))) (q (q (q (q (q (q (q (q (w 0x1d9613585b28ddb 0x17043c447c987d6 0x353e17f88869a9b 0x20063d884e11001) (w 0x21826a8cc6d0bc1 0x31344054d538c2a 0x35560ce8c4e989b 0x1ba61ac25d1869)) (q (w 0xa8c161406f853e 0xb0e18c8ce0853f 0x31522abc5510aad 0x1a045fc4c558abe) (w 0xa8616882a097f3 0x213a31ac21d0c69 0x7e402045618ac2 0x213e33f898e8083))) (q (q (w 0x1c8a2b1c563179d 0x157c67a47238aa2 0x263e33f89868abf 0x22da2acc5591489) (w 0x19fc4da48b78aa2 0xa861bd82a0936b 0x1772522c55b1811 0x154442745dd85a2)) (q (w 0x11ce2ad84728aa3 0x2e722adc67f116d 0x248a427ca43004a 0x349c41b48b7874a) (w 0xac615885bc973b 0xe8a5e7c4830a2d 0x135c51d4a7194e2 0x302623289d09477)))) (q (q (q (w 0x221c3668001045d 0xbfc12080018d82 0x27841ae82ad0516 0x1a6c443c26b1106) (w 0x5fc35886b50de2 0x338603480d093c3 0x4cc30884ad1a91 0x33d62438b2905e2)) (q (w 0x1f52693c13311a1 0x93c11d4d579726 0x207c6a9881a849f 0x356610187a09aa7) (w 0x20626adc3911aad 0x1d1c6a9c8151aa6 0x2e766688b9c9abb 0x102c5ed8a170f69))) (q (q (w 0x261c22a85210a3a 0x2e7440883910e8e 0x35743a385ff1032 0x1eec6388824942f) (w 0x6740c9844517b6 0x204450b805100b2 0xe243f38819173a 0x6763a38d5d0bfe)) (q (w 0x122428d8521130d 0xcc410d823a8f77 0x351231dc8890c76 0x39c0c7863b10ae) (w 0x122430885710f76 0x2e740ce800b05e2 0x1d1c6ae85ff1032 0x1eca0cecd5b071e))))) (q (q (q (q (w 0x1eee6a9863b89d6 0x33d428d8a2d0a2d 0x261c5ce85210906 0x6743dd85ff1032) (w 0x67631d83911aae 0x181432182211575 0x206c2c588ef0c2a 0x1a843bc8815103e)) (q (w 0x1e443a489bb123a 0x13441d284651032 0x137c408812f09a6 0x18ee0ce8d5309ae) (w 0xcec3a582250af5 0x205440f858b18a6 0xcee3f383190282 0x6723ddc08f0935))) (q (q (w 0x2c4219dc38f0676 0xcec40c48258326 0x8ac0c086868677 0x116c47785090d8e) (w 0x149c43a874b0e62 0x2c4098c53007e 0x1f9c40a881f0ffa 0x119459484e909ce)) (q (w 0x134424184d3074a 0x135c26f8811025e 0x6741c4863b0676 0x1c320c0c819071e) (w 0x1f120cecbcd011e 0x65c3ea81f91156 0xee445883a2832f 0x203c29086ca8457)))) (q (q (q (w 0x204a19dc455130e 0x118c3d089b9033a 0x4f408287fd0faa 0x4f600483890722) (w 0x1f544dc833b1025 0x1cf20cec4df0ffa 0x147c28e84650a42 0x4bc0ce88108c77)) (q (w 0xe24082813d024e 0x15b434a8d02824f 0x31a209ec4eb020e 0x1f14106805f1a1e) (w 0x6762b685210a52 0x23bc06d82a51389 0x139c27483b31196 0x4f43d9819d09be))) (q (q (w 0x1574666807100fe 0x1ce434e87490f42 0x21d43c884631a12 0x204c0bf89b90d42) (w 0x1f9c40a87fd0faa 0x292c687419d807e 0xa960648c69006e 0x6041c483910339)) (q (w 0x11ec1158bcc833b 0x137c40884d109a6 0x49c0ce833b09ae 0x23c15241278302) (w 0x7e43e28bcd00be 0x1e841c88d570faa 0x1eca0cec1f308c6 0x674093422b9ab2)))))) (q (q (q (q (q (w 0x340c67441278302 0x1a5400186a7023a 0x157403f8079027a 0x21d468487390d3a) (w 0xe0bf89b90d42 0xfac2048765102d 0x1ce42b685210a3a 0x4764dd893b0d42)) (q (w 0x20443d9812f11a1 0x4f626b84df09d6 0x204c09e811d1799 0xc641c887d50006) (w 0x2c06987fd0fce 0x343c53581ce823b 0x4f601a80371496 0x87c03483830395))) (q (q (w 0x4f40ae833f0686 0x4840fc87c501ea 0xe446ab8bd90faa 0x604005811d03e6) (w 0x57208ec1270712 0x1102093c0f5041a 0x162c22a880f15fe 0x14440a87910e92)) (q (w 0x6143e2413d80b2 0x34c00185290faa 0x2e143e488168007 0x203c001881310aa) (w 0x3bc4c384550a42 0x2042001c9bb1276 0x34e26b84df09a2 0x2c07380ef0006)))) (q (q (q (w 0x1ff43f38319027a 0xdc52586748007 0x3340648c69052a 0x1a843b18bf90b7e) (w 0xb0415f86ea827b 0x21841808613027a 0x5042c5831910be 0x20543f384630f42)) (q (w 0x204450a8508827b 0x4f426b84df0ace 0x1f140f988750e62 0x1f140c9881303f2) (w 0xe446ab87d503f2 0xc0b4804d00a2 0x49c1278330827b 0x3b41c88d57034e))) (q (q (w 0x30a43ea419d81ce 0xcee0cc818f054b 0xccc231819d0f41 0x3bc069833b10be) (w 0xc09e800b01ce 0xe2408e88150b16 0x20ba001c8190302 0x4bc3d6883d108a)) (q (w 0x11f4308411d820a 0x60610681ca827b 0x11141f588790e41 0xcee6838812833b) (w 0x146a001c38f0005 0x30bc40743b38a82 0x3222b3c8171026 0x27c3444675806e))))) (q (q (q (q (w 0x74e18481d28d4f 0x1c0a184c0dd08ed 0x28ec28446cb9402 0x1bae43a8731130e) (w 0x2072381c6b9020a 0x128c5f040038006 0x210a386c491073e 0x322c407405b80b6)) (q (w 0x9ac666855d0b66 0xe443fe88170faa 0x26ec49d88750d3a 0x4dc08e45b38fce) (w 0x16ce1c485b2823b 0x1e62386c70d12c9 0xe8a390c7e50ee6 0x5fc4a7473d8eee))) (q (q (w 0x21d434e811d0dd6 0x137c40884eb0a4e 0x1bae1c487fd0e0a 0x1c863f383910e41) (w 0x33345ee87bb1051 0x21d434e83910fca 0xe242b887fd0fce 0x266c44846eb8dd6)) (q (w 0x261c3bd85211252 0x277c1e547658f22 0x204408e84d314ba 0x1a7426b84df09d6) (w 0x1bac2e688750eca 0xe3c1c485710006 0x1a743908836823b 0x1d9426f88750e0a)))) (q (q (q (w 0xc40885ff09be 0x1bae2b985b30712 0x13cc390c5cf12b1 0x1bac5948cf5109a) (w 0xc2d985730016 0x10944ac411d823a 0x16ce4c0843f073a 0x476409838f0239)) (q (w 0x349c28f840f0015 0x1bae26b84df1022 0x58a3b2c8f70475 0x2a0b1c3dd07c2) (w 0x12fc5f8880f0816 0x204426f88750e4e 0x1eb65f8880e8f33 0x119424484830f31))) (q (q (w 0x4742b9851b0a3a 0x120c37585708f33 0x15cc4c384df1022 0x1bae3cc8521023a) (w 0xfa23ccca5d087d 0x1f1201cc5a10072 0xcc22d0c81f0a6a 0x1f2619987658eca)) (q (w 0x337a0b1c1630799 0x16a43fe482f820a 0x1f243c54837902e 0x145c5f88a8e8f93) (w 0x261c45c85210f8e 0x126c40884df0f22 0x12ac49289d08f8f 0x120c28b854f073e))))))) (q (q (q (q (q (q (w 0x16f42e685cf0f8e 0x16402880570326 0x15c400186eb0016 0x1f2208ec11d0ae6) (w 0x3bc30880d30c26 0xc08e80ed01ce 0x4761c785730dd6 0x12fc62a858d07e5)) (q (w 0x1eec3d6880f0af2 0x5fc0f381170ae2 0x1ff440987d50ee6 0x1e443a488b90bfe) (w 0x1e4c38b867910de 0x20545ec881109be 0x11944e089648b1b 0x149c47e850907d6))) (q (q (w 0x14242908a7a8dd7 0x15c43dd896508ca 0x1f540bf86eb103e 0x26ec46a87fd1026) (w 0x1cf45dd88908ee7 0x163409787728f8f 0x2f646ab80030016 0x2bd23b9c11d0722)) (q (w 0x204c3ea87ad02fe 0x137c25f83a50ffa 0x3cc23284871022 0x1dcc178812101ea) (w 0x1e444dd88b911aa 0x1f9c6ab82a50712 0x1dce2b9811d0722 0x1bac40f88930ae1)))) (q (q (q (w 0x163409780031026 0x5a40058c1300ae 0x26ec46a8bd91aae 0x19122c6c11d032e) (w 0x572375c333167a 0x34c3758331049e 0x3b407380e301de 0x1f9c35087790b1a)) (q (w 0x15cc3b983911aae 0x2c42069c11d03e6 0x2c343d640e3880a 0xcfc528424f874a) (w 0x147c20785708b1b 0x22e412784be8dd7 0x204426f88110f22 0x93e37584650906))) (q (q (w 0x122417881211511 0x355c2b9824f0016 0x4740698391054a 0x34c1c882a50dce) (w 0x128c1d140d3823a 0x1f1410087a0823b 0x34e1c780d28403 0x15d2127c09b088d)) (q (w 0xf1c2b946eb92f2 0x12444b447739246 0x213a3e4c007174a 0x96c198483d800e) (w 0x4f212dc60f0b0e 0x101428b413d8c56 0x213e254815e9087 0x215e1d084251515))))) (q (q (q (q (w 0x126a430c3df0795 0x27f4005449b813a 0x210e42189909113 0x224e4c8840f0a2d) (w 0x2222161c2c30fb1 0x1f664258865081a 0x23dc159801d046d 0x16542fd858707d2)) (q (w 0x219421188de803b 0x22c656b88669113 0x2642465c84b0275 0x7c2468c3a10902) (w 0x4c4598491d813a 0x25a65d3800a929f 0x27424cdcbaf1081 0xf1c49149c18ade))) (q (q (w 0x59418781029247 0x25343f6410382be 0x20a4522883093fb 0x108c20848319076) (w 0x20ee4d48a448823 0x26a6012802109a5 0x1f6c3eb898b0fbd 0x8fc0bf85088fb7)) (q (w 0x285e422872b142b 0x1eca516c10508ca 0x217a51dc81d16ee 0x27f440e87b309d6) (w 0x30d40644a8f847e 0x1ecc0fa87d49577 0xdcc63541f58f8a 0x2b5e1f8823f02ea)))) (q (q (q (w 0x30ea57ac23f130d 0x2bfe0ba823f19fa 0x2c361ce839f0a8d 0x332a598c62913b5) (w 0xfc41358b3d847e 0xe4c3f38813102e 0x2ed25bbc80f114e 0x17e440a8261057a)) (q (w 0x151c214856f0b7a 0x1fb44e084a512da 0x2c341c987e70722 0x27065bb823f114e) (w 0xab25bbc72b1489 0x2e7611f82290dae 0x1f5440b817f1075 0x27042908813101e))) (q (q (w 0x285241dc23f114e 0x14844dd88d51812 0x1f5411f856f161a 0x204c41d88a71382) (w 0x5fc11f87029077 0x270621489588e07 0x2e962118cb70ec1 0x2b2a5eec9c10a8d)) (q (w 0x291440b4acb8b3e 0x203c11f89bb11aa 0x2bfe1b98afe97c3 0x2f5a3edca150fb5) (w 0x22c005483b9076 0x1d0607487409813 0x156a617c0ad00b9 0x10ac4d6455b8de2)))))) (q (q (q (q (q (w 0x30ee2c086508de3 0x220c40b4c6b899e 0x7c43f3807118e3 0x1f541c982070252) (w 0x2f8436d816902fe 0x148411f88a70cf2 0x2c3427f856f0a96 0x20ec2558ca5057a)) (q (w 0x2f86409880f17a2 0x15bc5f08a0b17ad 0x203c4ac8bd097c3 0x12ac2a38b0d0852) (w 0x15c2645cbe11076 0x2ed43f64ccb97c2 0x16f41c882bd04c2 0x2f4411f8815194a))) (q (q (w 0x229c40783930fce 0x10a42118be11996 0x2ed641d84ab0a8e 0x2ed45f0cd57130d) (w 0x14844538c8b09ea 0x20ee11f883b09ae 0x1f2a5dac3f11339 0x235411f898b16de)) (q (w 0x204c3e5c23f1376 0xcbc00e4c8b88ca 0xcbe2ca83bf0b0e 0x1f5e4108a170fad) (w 0x1f7c26881050dd9 0x1f043e58a4508ca 0x21d434e89bb11aa 0x237440c46ed847e)))) (q (q (q (w 0x2eec516882a91bb 0x332e1e0887e945b 0x2a3a350c23f0d41 0x322c5244a8f91c6) (w 0x10a42fa8589151e 0x1fb2547c52111c6 0x322e11f89fd138e 0x134452482d9020a)) (q (w 0x2a3c2a484a5027a 0x2a3e40788e30722 0x2a3c197c32f1495 0x34ba547c5711076) (w 0x26ec46a8a4502ea 0x203c4098817047e 0x3336547852111c6 0x238c290898b19b1))) (q (q (w 0x15142a18a7108ca 0x33345478813101e 0x1bb2547c5711076 0x148440788e3054a) (w 0x15c2376ca8f1026 0xcbe41d86ed065e 0x1f6c2328a710ae1 0x148411f89bb11aa)) (q (w 0x238c41d85430a8a 0xcbc41686ed151e 0x1bb61678ca0865f 0x1f6e07a812302bd) (w 0x2dbc22a873d0f99 0x12944dd88d5101e 0x238c29089d108ca 0xe7458d47cd847e))))) (q (q (q (q (w 0x29c43e6881294e3 0x1f3641d832f0ade 0x20643d981290f8d 0x203c40e845509d6) (w 0x150c4718521130e 0x1f34197823f0ade 0x28b43ea47c79076 0x1c0c5ed4a2d9122)) (q (w 0x14845258813145a 0x1f1c2b7883b11c6 0x2562381c32f0f9a 0x59c11547c78b9a) (w 0x87c129825505a6 0x2a0c1c081c70706 0x17341d18a7f167e 0x71e2a1854503e6))) (q (q (w 0x2f5a516c08d0015 0xcbc38187cd038e 0x4a41a6432f9076 0x16045d984d3061a) (w 0x23341c8888d027a 0x253c312897d0ca2 0x30bc005413d8ae2 0xd34556838f0de2)) (q (w 0x18da378c42b041e 0x134c0aa815101a2 0xa5444786f10b02 0x2ecc215830d070a) (w 0x31ac24384a50a92 0x2334208897d0b26 0x4f40d386250ca2 0x15c41a8883b065e)))) (q (q (q (w 0x1bc62cc8570827b 0x1894328813d1496 0xe1209ec83b065e 0x2ecc4b6830d11fe) (w 0x2334312835114e2 0x1a1440c4703894a 0x72c02f86368f9b 0x2c1c0830f030e)) (q (w 0x4dc09a81e9069a 0x1f5a09bc48714be 0x20b40828a1717ca 0xd24691821e83d3) (w 0x2eec09b81e91aae 0x1514525859d07be 0x15bc41584650e06 0x25f44668521027a))) (q (q (w 0x20ec19786250ca2 0x2a0c53f83a2826f 0x16042fa413d8b9a 0x119426a84ab0e7a) (w 0x10a4471880f0f96 0x13fc09485210a92 0x4dc41d84ab14e2 0x238c26b8987054a)) (q (w 0x7a611f8521026e 0xcbe538856f1381 0x152419781e91025 0x203a0f4c1370956) (w 0x24ec40b826b1862 0xe4c3f3823f1376 0x14844268be111c6 0x8fc471854509ae)))))))) (q (q (q (q (q (q (q (w 0x204c0f481371076 0x20ec0f4854512d6 0x15c20f4cbd7026e 0x1524214870393fe) (w 0x2f5c09b81e90956 0x7a4278883b1496 0x228c5b747cb826e 0x184423287c502ea)) (q (w 0x23fc10f8261060e 0x1894448859f0b7a 0x1f5e5eb823f06da 0x152421484231026) (w 0x1f2c31284ab1766 0x4dc0f485211076 0x4dc0f484f11496 0x1edc4dd41379076))) (q (q (w 0x203c40b87c50faa 0xfc44d841e9847e 0x1f2e09b87fc8f6f 0x1ff23dbc23f0f6d) (w 0x8a43ce482d8716 0x2e743f6479d8f4a 0x1e7a3d2cbe3102a 0x282c27f483b871a)) (q (w 0x20ea451cb0d0956 0x20ee2a581370412 0x31324a7c38b0f3d 0x14844a7820d0716) (w 0x282c2a5813703e6 0x1d842f285f8929f 0x4b453e45e595aa 0x17941b5805d110a)))) (q (q (q (w 0x2b43cf89970b2e 0x70c20881370426 0x20ec2a581c1036e 0x8340f98a3a8427) (w 0x253c2a58a0b0426 0x8fc36b42139026 0x22141e4802c8daf 0x1794110836b00ba)) (q (w 0x265c15e85970556 0x1e7c36b87e7194a 0x2b43f38077114e 0x8340ad8153129e) (w 0x104409b82131146 0x152c0e081b70386 0x4242b141539076 0x115c3d5820d0f7e))) (q (q (w 0xe243fd838b0fd2 0x54c414880d0fca 0x4dc0f988a71076 0xe2c3e541538a96) (w 0x78c5bb87a682b7 0x78a0e0c23f08ae 0x1cba109c23f16ee 0x8fc26884d308ca)) (q (w 0xfc44c3810509ae 0x203c40b8be319be 0xe343f388a70a42 0x204c11f815b0f96) (w 0x26d41b68c608823 0x1354249861d029e 0x112c1d28477099e 0x113c21d816901c2))))) (q (q (q (q (w 0x232438b8465148a 0x26ec3c9898b11aa 0x207440b8be307e2 0xe345ec8d57103e) (w 0x17fc29084b90fce 0x4dc3fe880f114e 0x152c0a9815b0822 0x15c45058813047e)) (q (w 0x205c3db8818829f 0x53c407883f103e 0x10461f88cd882a7 0x30122f2c75d19b1) (w 0xe2c69841c18382 0xdaa397c14f026e 0x240c6875d8502 0x1e7e10f8b4d0f46))) (q (q (w 0x53409188a90395 0x1e7c10c834d02a2 0x12c430585470856 0x16041c68c6b0cae) (w 0x13444e484cf0712 0x152c3978d3115d2 0x5360a98137029e 0x54611f84110875)) (q (w 0x1c4c0a8808517c9 0x7cc1d2856d0e72 0x203c09d84b309aa 0x4ee11f88a709ae) (w 0x1dc0a886d90551 0x161c4bf83a5053e 0xa3c10c8237007a 0xdac32482610502)))) (q (q (q (w 0x2417980b10c22 0x203c1c688ab0276 0x2ba429083890fce 0x4ee555842b09ea) (w 0x3245ec80770381 0x5462908169036e 0x1f943ef8bb50fc1 0x1ce4437875919c6)) (q (w 0x12cc0f9856d0e86 0x6c3f3880f02a2 0x290c26a8105026a 0x10ac09d80070792) (w 0x53426b84f51556 0x34c44538b0d15d2 0x53c2a581530e5e 0x4ee11f8521026e))) (q (q (w 0xdac13085e5101d 0x78c602414d9156 0x1ccc5ec807710de 0x5a40db85090192) (w 0xd3203bc23f0a42 0xa044be8655043a 0x6c407807706d6 0x2a7453e89a9025a)) (q (w 0x15b200dc7e7000a 0x142439487391aae 0x8fc45381690312 0xdac13085e480ef) (w 0x135c27a880f00ee 0x10ac0a683890036 0x129430786090a8e 0x1cbc698813b08ca)))))) (q (q (q (q (q (w 0x4dc0a7854b02a6 0x3445f6401b8a42 0x195c03bcc6504b2 0x9342c3413b8b36) (w 0x184c3088653098e 0xd846ab881f1136 0x135c2cd836d071a 0x229c09d823f09ea)) (q (w 0xddc10f81c30392 0x152c698801b06f6 0x54c2908137029e 0x6e2b888130e5e) (w 0xfc44c58a530875 0x12ac4e8413b847e 0x2564695414d894a 0x15bc0a685470852))) (q (q (w 0x6c09b87ff161a 0x10a4211827a829f 0x54e1c5814e82a3 0x15bc586814d17b9) (w 0x32043f641898036 0x20640e0c815103a 0x1f9c41f87910e92 0x62400d856f047e)) (q (w 0x53e0a7838902a6 0x16f415787611a55 0x31620a9c4230852 0x10a43b085bd057a) (w 0x1f9c1148d2b0846 0x1b6c40287ff02a6 0x151c09b87eb0cf2 0x2c3400d856f029a)))) (q (q (q (w 0x1e920a9c23f114e 0x16f41c68261114e 0x20d411487f68313 0x10a40c487e68387) (w 0x151c0a981510846 0x6c586856f029a 0x2ba44be8c4282a3 0x1d920a9c4a50962)) (q (w 0x27945618005140a 0x310410f827f05d2 0x17d42de8cb70b3e 0x151c21484230ec2) (w 0x2c340a7814d071e 0x34c400d81510ade 0x6e0a88389026e 0x4ea09bc23f0f21))) (q (q (w 0x205a09dc7930e2e 0x7a20a7c7c50842 0x1f2c1c6852111c6 0xe343e541519026) (w 0x15241978bd08313 0x15bc4078a71029a 0xe2c417415182a2 0x262c232838d1872)) (q (w 0x8fc4078521102e 0x151409e8bd08393 0x6c407837f0a86 0x238c3e585450392) (w 0x4f600d81511026 0x2f4209dc23f0275 0x2f8c09d8817038e 0x355c279838b0fce))))) (q (q (q (q (w 0x203c525813d071a 0x238c3e585211026 0x262209dc01b02a2 0x12ac0a9413d847e) (w 0x166c03b8c4682a3 0xde410f4077841e 0x1dc2b8415386fa 0x10ac0c4870302a6)) (q (w 0x2ecc2a4866b06fa 0x4ec31287cb02a2 0x2eca03bc15b0036 0x15c463584a51532) (w 0x13d4466897d0692 0x4ec31287cb00ee 0x33dc5eb40778036 0x19ac1bc837d043e))) (q (q (w 0x1f2c538814d1766 0x4ec03b856f0c4a 0x1bc432840778036 0x18da0a8c6251556) (w 0xdac0db81bd135a 0xe2c176834918ca 0x5442ea85b7043e 0x19442ce8cbd12f6)) (q (w 0x292c31285451556 0x15142a18ae706fe 0x6c3e5813b00ee 0x6c1c487ca8037) (w 0x27440a68c0c8037 0x8fc0f040778036 0x54611f81e48277 0x15b20adc23f097d)))) (q (q (q (w 0x8fc0f14189847e 0x72611f81e6838f 0x14220f0c23f0a15 0x8fc28341e3847e) (w 0x79e11f84c283cb 0x13020f4c23f0989 0x8fc286420f847e 0xabe11f843a84f7)) (q (w 0x21da174c23f11f1 0x8fc4c942ed847e 0x104611f8984865f 0x1e2a210c23f138d) (w 0x8fc33c442b847e 0x12ce11f89ba8877 0x1e4a25fc23f10e9 0x8fc4e244c1847e))) (q (q (w 0x11e611f84788987 0xed2262c23f0d71 0x8fc59343b5847e 0x142611f8b6e8a0f) (w 0x2892285c23f10b9 0x8fc3c4450d847e 0x152e11f87868a8f 0x32522b6c23f18a5)) (q (w 0x8fc49f45b7847e 0x182e11f8a088bcb 0x1fc231bc23f131d 0x8fc6744679847e) (w 0x1b6611f88c08d73 0x3422378c23f19bd 0x8fc5b24703847e 0x1cbe11f88268e53))))))) (q (q (q (q (q (q (w 0x2d823acc23f19e5 0x8fc4e14765847e 0x1e2611f89108f0f 0x2f7a3c5c23f1a99) (w 0x8fc42f4791847e 0x34e11f80d28f27 0x226a2b3c23f0acd 0x8fc001479f847e)) (q (w 0x1e9611f89b88007 0x18ea3d3c23f19c5 0x2e3425f423f847e 0x1eae1c787e68c77) (w 0x79a3dbc9cf0e9d 0xb0c3e847bf8e4e 0xcac44642c38f5e 0x1ebe1f88ba88657))) (q (q (w 0x1f2e312889d15d9 0x7a23efc5d113dd 0x243d147e19176 0x111c22283cd082e) (w 0x1fc6010883c8fd3 0x732413c3930fcd 0xc441a6482f80be 0x4e609c8b72906b)) (q (w 0x1954198838905f5 0x16965dd85a485f7 0x1bfa41dc16f038d 0xa9a41ec49701c2) (w 0x35c37f483f8486 0xa740e8449f893e 0x165c1a18a7890bb 0x18bc4ed42338466)))) (q (q (q (w 0x27fc14c89a290bf 0x51c06b813a90eb 0x23ec0af40d7820e 0x21de0de80c8820f) (w 0x12fa2c1c5890b05 0x226e0e4888d8d3a 0x1ac0e6815901a1 0x17c0c381cc913b)) (q (w 0x22a613584c29147 0xe1633982510709 0x1d62455c3dd12f1 0x113c1f946858d0a) (w 0x23e65aa88129183 0xaba488c87903cd 0x235413d47158e2a 0x253e069881c927f))) (q (q (w 0x7224b6c46d0279 0x5bc3c1497b8fc2 0x5c444c497f85c6 0x11b413d489982fe) (w 0x19541868670930b 0x32ec32a49878c62 0x263e1a387ec9313 0x9ea4c9c2cd0fcd)) (q (w 0x108c209472b8e56 0x32c027806e935b 0x33fc2b9406f888a 0x26c645388cd0197) (w 0x176c3288c5f043d 0x229c5e5859d136b 0x26ee65d821e9373 0x94c4dc83a30bb2))))) (q (q (q (q (w 0x2ccc47189b1114e 0xe8c2ec85f50c96 0x26c445382531372 0x1674655464b91c6) (w 0x238c32585fb0bf2 0x87a325c7cd114e 0x32ec33789b19a76 0x18bc32a897d0b9a)) (q (w 0x27063e688e3114e 0x15c24e1c30d1361 0x1f34471885f1382 0x327a325c8a70c96) (w 0x229c55083950846 0xb524e0c3510f9a 0x2704337838f1a76 0x17e42fa86490b3e))) (q (q (w 0x192c3e688a71556 0xe4c59a82d49383 0x17d44e086490b3e 0x229c55585d90bf2) (w 0x19ba4e0c64b0f9a 0x27164538bff1532 0x167c4e289c10ff9 0x2aac2ec85f50c92)) (q (w 0x238c32588a70f9a 0x25f451886548c97 0xe8c4ff89e29383 0x167451149c79796) (w 0x17e44d185fb0bb2 0x270c45349cf967e 0x273c2f98c489387 0x27944da85f493cb)))) (q (q (q (w 0x300c453864b1386 0x16745ae49b591c6 0x28162f9865693df 0x229c33989371361) (w 0x28144ff85729363 0x229c4e789b5119a 0x26d63e688e30c96 0x2652404c2e31011)) (q (w 0x14e6453862f0a72 0x26e24cacb5f1185 0xff41d1859d1582 0x229c4ca87cb1516) (w 0x196229cc7cd0a72 0x26d2502cc5f0692 0x14e632588e30a72 0x229c4dac6f70ae9))) (q (q (w 0x14e447183dd12f2 0xe3c48586529413 0x14e41ee86ea9217 0x184460185549447) (w 0x19944858a23188e 0x176c47d8a090a1e 0x229c3e683e30bea 0x143e29c88e309f2)) (q (w 0x15564718c031385 0x238c28786670ca6 0x229c3e683e30bea 0x1f3421f8b5b0a72) (w 0xf8e29c88a707ba 0x230c2048ae10ae1 0xff41d184a3095a 0x238c453853907c6)))))) (q (q (q (q (q (w 0x2bbc247450f8f9a 0x230c4958b850946 0x229c1f185390c96 0x143e47187cd0a1e) (w 0x12ac64985551369 0x27fc2ec83a3095a 0xf8c47189d3153e 0x242e453864b0a72)) (q (w 0x1f3245dc8bb041d 0x1ddc510490b9216 0x25ac3e6477791ba 0x242c29c88a707fe) (w 0x287c5b4841691bb 0x2c84287864b114e 0x23741f185391216 0x229c46e87770f9a))) (q (q (w 0x242c28783e30c96 0x324c2aa86708a1f 0x2c842ec83a3095a 0x229c47187cd13fe) (w 0x143c48583e30a72 0x324c2e6857087c7 0x87c62f86710aaa 0x305c45389b10bb6)) (q (w 0x143e47183e30f9a 0x1f344718995114d 0x317c2f986508a73 0x14e44e782d1043e) (w 0x1f341f18c17114e 0x23342b9455591c6 0x317c4ed85551976 0x14e44e782d1043e)))) (q (q (q (w 0x1f3460b850f114e 0x262229cc8e307c6 0x17e4168821f18be 0xf8c3e68c17114e) (w 0xdac1ca455591c6 0x23c04c8a07034a 0xc1403784d10136 0x268425285f30682)) (q (w 0xe8c328865519ce 0x19ac332821f1302 0x15542ed85d90b9a 0x14e44dc89951496) (w 0x1f3460b850f114e 0xdaa037c8e307c6 0x2c5d487fd05d6 0x144c0388095140e))) (q (q (w 0x10fc2238d4107d6 0xe8c40b83dd16b6 0x16fc2ec85cd0cd6 0x177410f82bd114e) (w 0x1f9c4718c170956 0x143c0378ca5059e 0xe52289c7cd07c6 0x132c01580990662)) (q (w 0xc1c57b843f088a 0x32ec5ff866f1642 0x317c2898bcb13fe 0x32942ee82cf043e) (w 0x1f3460b806f0956 0x143c1f188a711c6 0x15ca1f1c80f00df 0x230c33788130fae))))) (q (q (q (q (w 0x192429085450846 0x25ac2e6889116d2 0x1bc45385711502 0x2712265c7cd11c6) (w 0x17344488cf70c92 0x143e3e688e3114e 0x144e3128665152d 0x132c3fe850f0ae1)) (q (w 0x1ff413586d28997 0xa045c0851106d6 0x1f9c11b8005000e 0xf742c382210566) (w 0xc1425586110746 0x31044e1821f0ce2 0x15d43128c4704a6 0x16fc2ec88171556))) (q (q (w 0x27fc43a8891057a 0x229c26585931346 0x1fb2140c7cd11c6 0xd72265c7b3021a) (w 0x1ff2287c28d0512 0xca2288c38b108a 0xe2c3f3453985c6 0x7c41c980aa8aab)) (q (w 0x19262ff85748157 0x276c325c82b0ca1 0x1dde4ff89d08da7 0x1ddc3ebca7f0c91) (w 0x1dde140806f114e 0x1ddc65587d7114d 0x238c40886d30c5e 0xa0403788a708da)))) (q (q (q (w 0x104a369c4650f9a 0xcac5d285bd0012 0x1734494888f071a 0x18442b88305043e) (w 0x236c312859f0b26 0x1bc453881b119a 0x1b4c471832b8502 0x1b4e23287cd0a02)) (q (w 0x299c45389370709 0x1bc28d819f0316 0x2f2c461419f914e 0x238c4538813033e) (w 0x2d743e684650da6 0x204c0cf88c30b3a 0x229c23286d311c6 0x27ba1c2c7cd0502))) (q (q (w 0x2f2c45388e30502 0x238c3e6819f1186 0x236c2ba419f914e 0x173447182810da7) (w 0xa043284777914e 0xb8c30647d791c6 0x1fb440887fd0756 0xe4423d881b157e)) (q (w 0x230c577821f102a 0x16742cf85930746 0x176c2ec87770b12 0x229c47183850f9a) (w 0x2bbc2b94385833e 0x238c2ce85930c1b 0xa542fe4777914e 0x229c29e888f8ce6)))))))))) (q (q (q (q (q (w 0xe143bb85f491bb 0x1f320cfc7cd033e 0x303424543858bea 0x2774336862f0917) (w 0x67c140806f114e 0x1f341c285930b3a 0x270c50e477791c6 0x1ddc252848b119a)) (q (w 0xe142ce859f0b26 0x1f34140806f114e 0x1f321c2c19f11c6 0x173436988e315be) (w 0x1f3414088a7070a 0x296c4ff438591c6 0xe1419585ff114e 0x15cc3e6819f11c6))) (q (q (w 0x238c1c2832b0bfe 0x2f2a0cfc7cd033e 0x2cfc2b8432b8bb6 0xb3c47188a71346) (w 0x21403a87e70f42 0xe160cf87cd0faa 0x238c14089950f99 0x2e2c59f46d3914e)) (q (w 0x1f2c55e8a97043e 0x1bc1ce839f0b3a 0x238c56586d3114e 0xe8a3bbc7cd0502) (w 0x87c31785db11ba 0x2b2c4538abd0ca2 0x1f2e3e6828111c6 0x27fc44885d90a25)))) (q (q (q (w 0x144e4ed885f0b26 0x1c5c0f48a39055d 0x46435986b51172 0x5a43cb485f9102) (w 0x237628b8b9907d6 0x2372485c169038d 0x217c3f687770c1a 0x12e428988150756)) (q (w 0x238c3e6828100de 0x1f5445386d3070a 0x17644d84513833e 0x164c415847b0746) (w 0x2b2c369806f0f96 0x229c47187cd0502 0x87c2ed888e8c1b 0x2b2c306859d157a))) (q (q (w 0x229c47187cd0502 0x183628988110da6 0x14741d283eb055d 0x71c082816909a6) (w 0x1dac437871702a2 0x25f410f476b8ede 0xc3414088a71286 0xa0445386710caa)) (q (w 0xcbc54986048edf 0x119449987a2865f 0xdf410f86010696 0xccc19782e30ffa) (w 0x1f543b5860d0fda 0x184c1408385033e 0x1dbc312881b0c62 0x229c36985131022))))) (q (q (q (q (w 0x32c3e6432f91c6 0x1b4c3b786250502 0x299a065c8e3114e 0x32c19786731906) (w 0x1dbc30986251036 0x1bc28988110ed6 0xe1447187cd0502 0x67c3ea88a70da6)) (q (w 0x32e2ed8ac680df 0x59c0b280270369 0xd2c01a889504be 0x9e2cf8acb05a6) (w 0x9c10f8c5f170d 0x2f6415280cb1aae 0x1f34140806f03e6 0x1b4c45388e3033e))) (q (q (w 0x6d61f8881680df 0x167c46d8acd0ae9 0xa043e688e3065f 0x29442fd4513914e) (w 0x229c525859d140a 0x144c47187cd0502 0x67c6ab82a517b2 0x32c673821e8c0b)) (q (w 0x229c1528d570c0a 0x238c0cf87cd0502 0x283435846058a26 0x19dc1f8855d0b7e) (w 0x2afc1c088170ffa 0x183610f8c5f147a 0x18343e680cb114d 0xe1447187cd114e)))) (w 0x67c3ea86050a26 0x15c2306c06f1026 0x1f342c988a7147a 0x6d391c6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,9150666050926625734784),(13,1094496220117393614),(14,8892371093802672767158),(19,5050916743696431468205068545892497),(21,1035937327380496551),(28,596752388752150814567853006993),(29,1049431081818857606),(32,562982392370028573),(45,13892935819),(48,8892109854235140694155),(54,9334975834338937225364),(55,14697898063),(59,69521389070625237620080840),(85,510079659085119510680716787846),(86,927837191354318991),(87,1540278906819895321),(98,71334740848004539675189385),(99,53199119357155448965939336),(101,1139543211641249949),(105,9150620989088540393593),(106,9335137998015349260457),(107,708186330525489717430808944659),(113,8080597252170094690443),(123,64383048328715367900954771),(129,534854175943384603354314457224),(131,596747853951963501626255376520),(142,119311173255368),(147,55616380669045303061651592),(155,3440768),(156,972895730905047175),(157,1288047087694594070),(158,576511335945879578),(166,8486497687635838484680),(167,579403089887133719752108924942),(168,1288047087694561294),(169,139100906021032),(173,1540279456911474758),(177,569517102945257196904988704902),(192,56825306493165181198278796),(193,27202970889757340920266758),(196,1585337443753328672),(203,102814740168737),(206,62567150450249943745183770),(207,10671366223),(209,1058466323049701515),(210,8043492070650799120522),(211,981886983952629915),(212,986375739971616902),(217,132504641413265),(218,128648968003659),(220,48362825760364177378099336),(224,13208985775939678773295),(225,8855473083357954695207),(227,1288047087694594062),(228,1288046537603203086),(233,66497856869826268782346380),(240,1558296054712582170),(241,1558296054712647706),(242,1558296054712647754),(243,1540279456911376406),(244,1540278906820018198),(250,86871888822305),(254,86871888756769),(255,10469253145),(256,10470162465),(263,1540279456911474710),(265,264946977058585738679398121486),(267,222104838832168),(277,10201727009),(281,72846303851798961763590289),(286,128106460790951),(287,542278793643060783018334748694),(293,6235751686022261489800),(295,113812742463633),(296,132506990387373),(301,4929219814729685815592343735419030),(310,32340684347767820887670790),(311,1630361893946744843),(317,1558295504352788506),(320,1777793),(335,131951059410991),(336,8892389092256384262289),(338,10604478497),(343,1504245711217672206),(344,8707921662516351344815),(346,100067437764751),(353,963870386419859479),(372,576478346570022926),(374,14508844000472858901004302),(381,75263602214811197378969750),(385,63140926257734053179022696360545189960),(388,34457559077345613054541847),(389,139102986346675),(405,1139547611097276589),(407,1139547611097399465),(413,14631010397),(414,4427475311459307946008),(434,1139540462862295195),(450,8657690639),(461,220457719136328),(467,26297235985448724523532298),(473,1139531116342124698),(474,846849518089030855946956030024),(497,1056846),(499,9187577548526832779416),(505,27506272503543844001349638),(508,32039412254177976394006534),(520,563016481593032760),(528,576491542320398358),(533,576527280542253112),(541,3539072),(545,113812741644303),(550,1837530776011923528),(569,856689267197407851383156326406),(571,34457559077345613054541842),(572,846853145309220565352855535686),(581,599232500292505204447992463560),(589,129206509101195),(591,28110329535413350150782982),(592,1139543211708489904),(601,3408000),(603,73752592536779443454320793),(607,3506304),(608,3473536),(609,576493191252230170),(610,576478346570055702),(613,100065759387671),(643,4722780864068108902429),(644,12765561280206010277917),(645,70375656964134),(646,70376529748050),(647,1414190210337841178),(648,10552325790126580162582),(649,1384577),(667,37480131907821365445066780),(668,11437499272096353927190),(675,576529479565672540),(677,563016481593065532),(678,932353984919879819),(680,68727262109756),(681,12618090910408166268998),(682,1531950),(683,1558295504352665629),(684,6936839127603273488371326264623110),(685,126039482375444899532595231),(686,10551947470165694996494),(687,4722830401465322233903),(688,26599578080272879938953242),(689,4722722293080878473238),(691,12766200861180406939674),(694,28455182449),(705,108207457502166255464276015),(710,72844606751344730173546641),(720,16912711773),(721,626472924366146531820909822121),(722,8855486620552029077654),(724,1630362445917151279),(729,74962293200719308108980422),(731,68727060914218),(741,7707632599820903830494030546501704),(747,1058458625931321514),(750,1121528812594897041),(753,76473745650166568704188588),(754,4722848401019082522671),(763,13356528204431072518218),(770,8657690657),(773,8458366497383761163934009743867930),(774,120956816203855),(780,122115158916690871899750440),(784,36272091640008665385730100),(794,9335169527061702738093),(795,68725651472416),(797,4722776328030002585614),(804,1917043),(805,75264635318065312367788238),(807,1135026963468754974),(826,7416311777693990502540),(828,576487143736950822),(834,4169374036055352926233),(835,213856219643910),(836,120410415939723),(837,216055242899462),(838,218254266155014),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(845,3481903),(846,3514655),(847,3547451),(848,3383424),(851,120410416210059),(852,3547417),(853,34456525915544701768908806),(854,1139543212648267893),(855,3383583),(859,1121530462063755417),(860,38689020838453094954303519),(864,216057524879400),(865,218256548134952),(866,216059672625224),(867,213310893555784),(868,3187015),(869,512550096525354522710328467478),(873,128107870068865),(875,2482304),(876,4722830383871055749134),(877,3547439),(879,168778524885032),(880,990912324880752787),(882,1697887849535553558),(883,120407060603014),(884,3547447),(885,133055605498054),(886,1085494517279613073),(887,66498926925102680015872140),(888,7600842271573506523158),(889,544759813427198308464242081834),(890,32644945066126123295170586),(891,1139547611231649980),(892,1693419988129865753),(893,10551929453568162258970),(894,7564079388915934544008),(895,3099395317538511470598),(896,222656742391880),(897,70374851715098),(898,68725584363552),(899,391851652568793113),(900,224306009833544),(901,4722762847470307696671),(902,599232500292500697545736077446),(905,3383631),(906,1544778107864006670),(907,3481935),(908,3514703),(910,3187027),(911,3383639),(912,9150670557278186873032),(913,316947410068982056475947171862),(915,3514711),(916,576493741612023834),(917,1292583126337929242),(918,3039579),(919,871584749913088801013112733728),(920,3514715),(922,1040449725516931207),(923,11585118278274758623261),(926,9335169526511208923336),(927,3514721),(928,102266997989527),(930,4464634545523806371910),(931,136353804386393),(932,3449191),(933,3481959),(940,4722776358266639474713),(941,11437765008663691845682),(942,579412764798963876194101182602),(943,127008090284239),(944,132505983885488),(946,16926990841650492131713038),(947,13651153631026661179442),(948,3449203),(950,1544798451580682290),(953,8929282597998270988423),(957,3449209),(958,1040449725315760270),(960,36573880323514957748928556),(961,26296202859679909463449626),(963,4722884429816101527578),(964,4722911480553876947000),(965,4722929496602325114972),(966,127007485706375),(967,55616491349509745386070151),(968,12987084357369210339357),(969,576527279736946744),(970,1035948325181448397),(971,23879015370781403396653070),(972,1085497266461556937),(974,8486322008206566809616),(975,38690238436154701194428448),(977,65289927304997658451706002),(978,4722776342873476685846),(979,10551893420373096783894),(980,990912328102027403),(981,1499182),(982,126458200178759),(983,267427390608980068933149515790),(987,1616822506151526422),(989,129206508986507),(990,136349643120727),(991,1932092624492609558),(992,711654509138894875),(995,9335169526511544615112),(996,8929206034605582499975),(998,1966209),(999,138553096110173),(1001,7896044219949998620695),(1003,16376463489),(1004,1058472920522350799),(1005,65289927079803932852248712),(1007,132506923385005),(1008,1292580927314640918),(1012,21377026328424403571153285760419308375477190770822),(1015,131955221250102),(1016,1089990971020664967),(1024,963872585039945786),(1028,8855274888140710928435),(1042,986399382491603083),(1043,1302574),(1045,8597218685024632193230),(1046,1433658),(1047,66496823744058005491163275),(1048,856730678146176996341057290266),(1049,747786514375139103323181146126),(1050,1103483625746530456),(1051,1630431720451702831),(1053,10551803340134145040398),(1054,28110587807869520008265734),(1055,11142090152090762821673),(1056,1094495120471548102),(1057,8634067138824709456011),(1058,10551947470165694996502),(1059,6420237140058287759494),(1060,113813010899089),(1061,118761685901447),(1062,119311441690777),(1063,65289853522512868277403784),(1064,13872496542763753201752),(1065,2892063),(1066,1058466873409683663),(1067,8929291605748087439565),(1068,131951999713310),(1069,37783396502006285545832488),(1070,71636972158769917806723212),(1072,1049465170840576134),(1073,13893189703),(1074,127008023109834),(1075,9187577558973267247304),(1076,8707854111270720045196),(1077,13892804747),(1078,129206509478030),(1079,3547423),(1080,118211392708743),(1081,11142297321521979711530),(1082,136905372786861),(1083,66799055198962212339302536),(1084,13892698183),(1085,113812742332561),(1086,1179761),(1087,968386083359498375),(1088,10551929453568162258958),(1089,11142315338119512449038),(1090,1094477525801844870),(1091,3501628076212217737214886696519013108675723278),(1092,8634116679520659103951),(1093,1288059732078305294),(1094,2351232),(1096,139104396075240),(1097,8117553796213143863435),(1098,1121523864993988761),(1099,1139547611231568050),(1100,851248505401106459),(1101,576477796478664718),(1102,4462667440744359578133654846775441),(1103,55314591967526261657600136),(1104,38689020838453646253621274),(1105,66496823753066854013345931),(1106,1292566082363932698),(1107,2064513),(1108,4722848400468722704410),(1109,1058466323519627465),(1110,87421711769734),(1111,1914089222441615402),(1112,623997044361407791259945992392),(1113,17833685210871661313736710),(1114,120407194820742),(1115,1058466322848006215),(1116,3449175),(1117,1292581477406097430),(1118,61057026490673648194666635),(1119,2547999),(1120,3357699280217754394630),(1121,139103053766856),(1122,1117010367546597430),(1123,2892119),(1124,3416445),(1125,534855084371860353594118299794),(1126,1139547611231617208),(1127,1878064824006098994),(1128,8966171583096624423118),(1129,87420973473870),(1130,3416411),(1131,127008023109774),(1132,118211393167502),(1133,1139547611231748312),(1134,42041298039091981039655947453574930446),(1135,8634116677871190270156),(1136,139104395829424),(1137,2031745),(1138,2941271),(1139,121508719665298),(1140,7637843854910089724038),(1141,26599578080260235488075790),(1142,990912328639307915),(1143,13208413754460270542886),(1144,66196252509633430609363084),(1145,8892371093803075444872),(1146,118211795427475),(1147,16174620839),(1148,12618554794363924963350),(1149,132505715417264),(1150,1558314196654440474),(1151,129206173802669),(1152,16174678121),(1153,94905289007684416478355482),(1154,120410080493651),(1155,13356528173640116158506),(1156,118211392684167),(1157,1288114707726852110),(1158,986406529988247702),(1159,7969898772231695442056),(1160,12618505269611430862870),(1161,118208171532426),(1162,113809588076679),(1163,139104059367485),(1164,1918659564040838266886),(1165,1612345296145539119),(1166,7637672709877644050571),(1167,11142315338119445266446),(1168,1715904447336759322),(1169,8671010166567827783815),(1170,129207314800782),(1171,9187577545777181294761),(1172,1139544862318485724),(1173,1139531116342493384),(1174,118211393175753),(1175,139102986403957),(1176,139100838338653),(1178,3481963),(1179,139104060407989),(1180,109411771653779054783848495),(1181,3416427),(1182,127007486189710),(1183,1878051077896093722),(1184,132506990731465),(1186,186372858675272),(1187,1058466323049865370),(1188,14020088508102268911676),(1189,990912328102043782),(1190,136349642858551),(1191,1117019163707097216),(1192,102261762416683),(1193,972895730905194646),(1194,1080951331542401167),(1195,1094495120404332698),(1196,1117025214578606280),(1197,85770296074299),(1198,118211594215559),(1199,121510599164104),(1200,113812742332567),(1201,118211594494102),(1202,8486470663288824971398),(1203,120410617782426),(1204,1040445324047564938),(1205,1139543212648243404),(1206,4722884447410435317786),(1207,9298280542513307254996),(1208,1302582),(1209,990912329109119178),(1210,1094495120471548054),(1211,1139539913039519898),(1212,129207314800838),(1213,26297162157915291007500302),(1214,136905573990569),(1215,284752505349182113926925770781),(1216,1053962173465329862),(1217,1135039612953886923),(1218,12765664862997775466522),(1219,1139547609688113333),(1221,4722848418613416312911),(1222,68725584314442),(1223,136901614051382),(1224,8634067138824709456076),(1225,132503030800430),(1226,9335174030110232371416),(1227,1135039612953886941),(1228,73752592532275843088703636),(1229,73450766923757856256327884),(1230,1630371792169033802),(1231,7342524800849396482188),(1233,136905372786864),(1234,27506272503542194532073478),(1235,1121528814138876109),(1236,118761685377159),(1237,64987548258139110620332170),(1238,995415378242396298),(1239,1040449725517127830),(1241,900821639964467334),(1243,5903665248452677296264),(1245,1139540460513362088),(1246,9335151511563212128460),(1247,15200693646216236204092),(1248,1121530462130905260),(1251,75264524664632913168072911),(1252,118761685926023),(1253,13893189767),(1254,1842020078430904330),(1255,76473745654661373983580336),(1256,8486475169637500305608),(1257,1035945575932575944),(1258,123623216985036756824997898),(1259,1612355194636263494),(1260,36272091640024608841203764),(1261,1121530463808970968),(1262,1139547611231781084),(1263,129758144356491),(1264,47688366808428672603897123629693132814),(1265,1058472370632253645),(1266,5132066196709814533057691170341049),(1267,12765561280205473407007),(1268,74961333870937287085711431),(1269,9335110967620082966728),(1270,1121528814004240556),(1272,1121530461929537689),(1273,16175169641),(1274,1612421173588320326),(1275,13208990287238169157702),(1276,11437373169657520209951),(1277,225331384349017657608155389958),(1278,136351656902713),(1279,136905372827879),(1280,13892698187),(1281,9187573055923462799573),(1282,9187523502580310417537),(1285,9298280541963685781725),(1286,229255423025226),(1287,1139531665762771132),(1288,76473450461721297264427152),(1289,1040449724778430602),(1290,12765561280206010277919),(1291,27808651527885493341773846),(1292,986406530055225478),(1293,14020592919508079771740),(1294,1139547611231781052),(1299,1139544860908806301),(1300,9187568539678377894089),(1301,203426093752402),(1302,788210208870621318),(1303,129207382008015),(1304,103916265373864),(1305,30830486416546749686562822),(1306,76473745650166570851860680),(1307,9335174027361318961352),(1310,1139543212648267957),(1311,9335169527061367455956),(1312,544757697290793403921059741836),(1313,118211594018951),(1314,12765628834750780792858),(1315,7627077366491404415415201427030088),(1316,972895731106177177),(1317,139103053611165),(1318,9335137998565105172637),(1319,1139543212715376813),(1322,8929206035155875692742),(1323,8929264583050610270409),(1324,118761685925911),(1326,132506990485703),(1327,968386083359547545),(1328,103375480398456633684475911),(1329,7627107077052457967525339046019156),(1330,1044962121573015718),(1332,1058466873409249419),(1333,1139514621117661341),(1334,986374640459923590),(1335,1139545412074275037),(1336,121510666248348),(1337,8892371093253520957623),(1338,851282595832750218),(1339,8966104026352293486731),(1341,9335147008513407680723),(1342,1040450275608019079),(1343,9335137998014275797193),(1344,1139543212648243401),(1346,968358042658750598),(1347,118207768879242),(1348,63475173277808086433841299),(1349,8929215044004330766538),(1350,777500098112323837167787278395),(1352,1135039612953878729),(1353,118761684885527),(1354,9335169527061703000269),(1357,121510733349021),(1358,1040450275608092807),(1359,1139547611097555175),(1360,1139544862318362829),(1361,136905572950073),(1362,76171514204273961841918163),(1363,132506923630797),(1364,1121528814004502732),(1365,136903762043084),(1367,136903761952921),(1368,9298280542513307295960),(1369,76171514204273961841959128),(1370,1139539913106604205),(1371,1139541013624946888),(1372,1094495670428213395),(1373,70425832635282603967086726),(1374,1139547610493149365),(1375,1139547609687875765),(1376,1121528813937426601),(1377,1121529912375042229),(1378,134706416558269),(1380,1139539913106366621),(1381,1121528812863414441),(1383,65288746528717261354746001),(1384,13209008299988686266406),(1385,1139547611365474472),(1387,309517351981630540618521722909),(1388,139100905865373),(1389,1085497268139040913),(1390,73450730012249808406995078),(1393,130306826453197),(1394,9335174031209609765079),(1396,1121529911972421813),(1397,1040445326933483655),(1400,129206509478086),(1401,124829228345221518832894039),(1402,70374918914080),(1404,1058466323519676623),(1405,1040451924875927757),(1406,1058462474557808840),(1407,73446966471072129072193565),(1408,9335174029561080512725),(1409,932356186828841099),(1410,932325396946477190),(1411,113809252556943),(1412,1139547611365736648),(1413,132506990256273),(1414,138553297944777),(1415,66800715464475091397607563),(1416,986399382491603098),(1417,1058466322848276625),(1418,127007486197961),(1419,1058472920723677391),(1420,14020088512500852293692),(1422,792710509358227487),(1423,13893156879),(1424,121510599155912),(1425,127006881923177),(1426,129207314800711),(1428,1094493471136735379),(1429,113812742193227),(1430,9187564043225576104141),(1431,9298280541963685626060),(1432,9187573055923462799541),(1435,86441553801713007995387935),(1436,1117020815256895700),(1437,851282596369686674),(1438,70375925432362),(1439,139104396075184),(1440,62476312257366017395436919340032163912),(1441,129207314800733),(1442,1094495120471548039),(1443,1044962121035997319),(1444,1089990971155439762),(1445,1040449725315375251),(1446,1121523315305160857),(1447,132506990272655),(1448,1121530463137489065),(1449,113812943519879),(1450,12618090910408166268950),(1451,5903674262249538740366),(1452,120406858768467),(1453,9335137988668561154249),(1457,1139544312226742453),(1459,1085495068377907400),(1461,9298280542513306992820),(1462,1117024664621359281),(1464,116009685147786),(1466,131953610326070),(1468,114852675792881974466011165),(1469,1842004685268148230),(1470,1824007878944710662),(1471,932356186829086859),(1473,1085497268340605103),(1474,120960977551507),(1475,1139544860908757149),(1476,8117414157133615882380),(1479,1040448076048335047),(1480,76473081472792229632860314),(1481,10200817695),(1482,1884267),(1483,968387732895309959),(1484,1139531116342476954),(1485,118209782145162),(1486,4722830383870988599310),(1487,114852675792886373519163437),(1488,8486470663288824971407),(1489,130306021105806),(1490,1085496717645291693),(1491,127007485845639),(1493,1040450824424702118),(1494,196825936879654),(1495,1040449725651321031),(1496,203423812050994),(1497,9335151499467107565724),(1499,11437499272096421175334),(1500,1630416874091929642),(1501,128107534688406),(1502,1139531115805270173),(1503,1089992620221554834),(1504,9335146996416699236506),(1505,11585118260682304167978),(1506,1040450824827379878),(1507,1049465171377447046),(1508,1035947225669755014),(1509,136905372827849),(1510,1687665),(1511,1094495670428688586),(1512,1966159),(1513,12617969311018801094687),(1514,7563957791726800871560),(1515,1966286),(1516,10604380193),(1517,131955221053470),(1521,113260301246479),(1523,113262180835386),(1524,133055739748507),(1525,1687569),(1526,1687696),(1527,1179727),(1528,126458199138375),(1529,1966224),(1530,995415378779332754),(1531,6494015110253986848910),(1532,13577348635934797389872),(1533,65289410570967669760229521),(1534,1121528813870096557),(1535,1139547610761617589),(1536,231454915838002),(1537,136905372410025),(1539,1139544862318485692),(1540,716152614832693382),(1541,990912328639144093),(1543,9187460452737296728210),(1544,1121524415823773900),(1545,8043694749126906568850),(1546,9335151509361906786461),(1547,136905372278929),(1548,918845935957803149),(1549,65288783476248604570755208),(1550,1058472920723611849),(1551,75263159357832243644145800),(1552,614088687900872197106937569428),(1553,119311374590104),(1554,1630441611157397546),(1555,113812943659143),(1556,10469253151),(1557,1121523863249158325),(1558,113811198722191),(1560,1630361895087759402),(1561,139104395591853),(1562,128103306305670),(1563,990912328102273181),(1564,995413729243398294),(1565,1121530463137759431),(1566,132506654679185),(1567,11437499272096421175318),(1570,981870484633411611),(1571,1139547611231748280),(1573,1139543212782157992),(1574,9150422813659686715424),(1575,1094495120403939478),(1576,1094502817254269129),(1578,100949106358957323512569887),(1579,11437373169657520111647),(1581,11437247068317056942099),(1582,9187311814154826997899),(1583,16443154561),(1585,9187564045425672904857),(1587,13356005721448724783151),(1588,72541969418522507976229004),(1589,9187577554024525390034),(1590,1067448230181216398),(1591,6936696433977169379421),(1592,11142887295272188502030),(1593,222659493994568),(1594,224308761436239),(1595,15089702393262884872232),(1596,1842038771873669164),(1597,12766061180315008196639),(1598,129207314800655),(1599,1612345848115945519),(1602,120410415964299),(1603,1094495670428459155),(1604,127007485730951),(1605,9150404799263593086998),(1606,233653469536298),(1607,1058466873409659027),(1608,1751932692720738310),(1609,1121530463808970936),(1611,1139539912234213546),(1612,1085496716705767594),(1613,1085496717511073962),(1614,136905372786797),(1616,132506654941360),(1617,1751930493697449994),(1618,132505983983792),(1619,1058466322848104531),(1620,11437526291494759424041),(1622,1360184397399375886),(1623,1139544860841803964),(1624,1823983689688825871),(1625,1139544311153205436),(1626,132506990272657),(1628,8892109854235006476430),(1629,139104060121269),(1630,9335174031207529119901),(1631,626472924366146514227314466984),(1632,65289410679054060817121425),(1633,1139543212647915689),(1634,1139547611097522349),(1635,1044962121707233446),(1636,1121523314298642585),(1637,968386083560824967),(1639,65288746582760457151651976),(1641,138553095553056),(1642,127558852329543),(1643,15827698258649094021146),(1645,13208332675371715977263),(1646,1121528813869981841),(1648,6494033124652764766344),(1650,1121515066619011189),(1651,1139547609419391129),(1653,139104395567249),(1654,1085466478122467473),(1655,132503232192657),(1656,12618469225971206258775),(1660,9335137998015349203089),(1661,12765709898993511907343),(1663,1121528813870317752),(1664,1121498023584923801),(1666,7563885732482690171016),(1669,5132036475266362384403459457794188),(1670,6383294111765278867592),(1671,76472675437228434505547921),(1672,7637672708777528352904),(1673,6235720156976579199116),(1674,6309507128873035325576),(1675,981886983952621703),(1676,66498483964537087903039633),(1677,720655664368648241),(1678,39216688545571643131650155491791970444),(1679,66196547657538609962229900),(1680,55617266144289887205113992),(1681,9335174031210683146397),(1682,1486246157188947978),(1684,66801010567343725257851016),(1686,1121529912375025817),(1688,131955221282874),(1689,1121530463137374361),(1690,75263491412736369298186390),(1691,13651108578535833821239),(1692,5111711970866114490478215791067284),(1693,139104395698349),(1694,1139547611097522381),(1695,72846414748459278966317232),(1696,113812742217867),(1697,1117012018358452376),(1699,1040450275608486038),(1700,9150553451042148909206),(1701,3874072990348069928984),(1703,34456636605016344422055954),(1704,76171182140358783877128334),(1706,8966104026349407748235),(1707,10604445729),(1708,9663946777),(1709,12282167329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c2ed89dd0ae5 0x1f3445385930da6 0x1f12369c51311c6 0x20423b5c81302e2) (w 0xe9413d846d14aa 0x236c40d88130f2e 0x229c47182810da6 0x1dac0e386b111aa)) (q (w 0x18141c2806f0c1a 0x205a306c19f0faa 0x18341f583f1156a 0xa0445386510c5e) (w 0x1b4c037881311c6 0xccc17187648c1b 0x19643d987ed0ffa 0x317c5028abd157e))) (q (q (w 0x236c40d860d043e 0x238c14088a70da6 0x1f543028513070a 0x23fc4e0460d833e) (w 0x17340f0866f07d6 0x84c358881711aa 0x1674525876b038e 0x1f3414088a70fae)) (q (w 0x1f54302838511c6 0x14840378813033e 0x84c40b42818c1a 0x292c1d1876b174a) (w 0x1f5430283850f9a 0x14840378813033e 0x18c410f860d0c5e 0x144c45388e30502)))) (q (q (q (w 0x1bc2ce8a6e80df 0x238c45382810f9a 0x1cac2ae406f8c1a 0x1bc1f1419f82fe) (w 0xcbc43a821e80df 0x2b4a109c9db0c62 0x195c32885db1806 0x167c62542818bea)) (q (w 0x27b4140432f8502 0x34ec50e8572870b 0x1faa197c32f070a 0xe1641988050db2) (w 0x1d721f1c46d03c5 0x30e41c68c5d034a 0x2ecc252838b139e 0x292c2ec85cd0be6))) (q (q (w 0x167455f8bff132a 0xc34182821d0502 0x69619786310caa 0x7d43f4807105d1) (w 0x20da0fac06f0faa 0xe4c3f384b31276 0x273c61c810503ea 0x19c44ca8a4b094a)) (q (w 0x19541a0830d00de 0xe8c2f985bf0c62 0x6942e6859d0bb2 0x32ec140832f19ce) (w 0xc3465789e51096 0x167419786310caa 0x4da0d2c2130502 0x203a0fac6030ed2))))) (q (q (q (q (w 0xea42bc4213834a 0xc162968afe8503 0xaba197c72703d1 0x12f638c81c9097a) (w 0x722289c8cf0965 0xbc0674579810a 0x22bc26046058126 0xcc095889e8c1b)) (q (w 0x18c629381888067 0x34232cc06f097d 0x3d40e646b184a6 0x19d633a83a28da7) (w 0x30aa3aec73f097d 0x87416b4765861a 0x20d432b476b8436 0x1a844df476f8ca2))) (q (q (w 0x23323bbc5c10cfa 0x17fc2b947cb955e 0x1f5e04c89248f9b 0x111422383fd171d) (w 0x3c607882f88fd3 0x178a402c52903c1 0x12ac27e45e3843a 0x18361f8860c9067)) (q (w 0x10fa41ac3f104f5 0x11c37f48378846 0x14244f380dd092a 0x71c00787310e06) (w 0x5bc26284bf0d3a 0x2052284caf507aa 0x1374384484b93ae 0x1144226485f89b2)))) (q (q (q (w 0x11460ba8804889b 0xeac3dfc7bf097d 0x223e30a8546900b 0x1b1a44fc9a502b5) (w 0x2c82230c45d08c2 0x229e222844707ba 0x130a259c06f0965 0x19f425f44c385c6)) (q (w 0x233e4b58212915f 0x16c14985b90505 0x173c4e342838576 0x111c11e82828527) (w 0x26c2fd85f9088a 0x157211ec38f059e 0x22340e34283911a 0x16e607386e08577))) (q (q (w 0x2fea370c1090f49 0x330c59f48e3841a 0x24ce1ce8cca91ff 0x5740b083e512bd) (w 0x257e0c681ca9287 0xaba0dbc1b710ed 0x1f844404877810a 0x1db410747e18232)) (q (w 0x2bd45ac820e8edb 0x15624c4c1371172 0x109c60c499588b6 0x23e647c88109343) (w 0x1954253c4a70921 0x101c2de49b19692 0x2f640c8882e936b 0x15d24dcc1f3054a)))))) (q (q (q (q (q (w 0x1ff2206c77d081a 0x149c35c45758712 0x5fc4f081c68efb 0xd043148c92937f) (w 0x270e08681e69383 0x22e409b49c589c2 0x121c09984d4938f 0x7d440d49cf8786)) (q (w 0x14f454a41f580de 0x214626f885093c3 0x6224f2c4650fc1 0x11ec5cc49e789be) (w 0x2aac0d249ed873e 0x281604a8b5293df 0x281e31584810c21 0xa92504cd4111d1))) (q (q (w 0x176c5274a1f8766 0x288e0a08b929443 0x8ca3c8c67f0f21 0x824451423385a6) (w 0x18c633f86309147 0x215a069c68301a5 0x23b442146838852 0x215e47688929087)) (q (w 0x1e7a296c52d15ad 0xe7c0a6467f8cfe 0x1e7e037894e829b 0x1d62449c0051411) (w 0x19f43c5475983f6 0xe61cf80388cfb 0x19ca013c20d004d 0x83444e478b8bb2)))) (q (q (q (w 0x96e12d89ae913b 0x34a476c06f1915 0x1a043c440d38c7a 0x19ee33d888e8d03) (w 0x1a121a0c341197d 0x1bc37841fb83f6 0x96e1e1825a8d0b 0x2042378c17f110d)) (q (w 0x118c04447898df6 0xe940f4408988aa 0x166c2b84887888e 0x199c1b2851a8b37) (w 0x54c33843658cd2 0x13540cc8a128ccf 0x19a62418d55189e 0x2e7a447c07111ad))) (q (q (w 0x1b74162494f86e2 0x5bc45242c58d86 0x5a463746dd9076 0x18420f2c27b03ca) (w 0x189c61d47418e82 0x203c19d814e9413 0x4243f9414f9026 0x1340ea47b98f72)) (q (w 0x73a0d3c1ad034e 0xce421547f39a72 0x20d60bf88349427 0x6b2434c3e910d1) (w 0x7441524a2580a2 0x14a42844a3983e6 0x1bdc14e89dc8a53 0x294609181269477))))) (q (q (q (q (w 0x1f6a529c06b1099 0x1d41414a5b909a 0x204c40787a10ffa 0x1d7203ac7d500de) (w 0x48c079475d80de 0x29be3168b8694cf 0x56a0d3c1a7039d 0x189439e4a798756)) (q (w 0x14745df851e8e7b 0x232450d85bc9507 0x864293873b04fe 0x8ec309881f0c62) (w 0x184444b838f1aae 0xe4409984d70662 0x2ca41c489cf05e2 0x121c003880f00de))) (q (q (w 0x355c37041339026 0x8663d9806f0faa 0x8ee3f382290a15 0x4c426a83a50726) (w 0x8663fe806f0432 0x15f2285c40b1049 0x1c42f78441074a 0x17be5ce88730452)) (q (w 0x14842938929103d 0x273e1c88bd88e77 0x2d9a50dca750b79 0x15ac0f34a758956) (w 0x29de2078a76951f 0x57a463c8c702b5 0x15ea54ac02f0416 0x3b444b47b78f6e)))) (q (q (q (w 0x4743084a9781de 0x47610f862d0616 0xe8a185cc750311 0x257a3c5ca4b0f16) (w 0x2484331495f81ea 0x164c53a8ab29243 0x130438b82ae9533 0x594187815e955b)) (q (w 0x5c43e087c2861f 0x25023e0cc451006 0x18944be47c38bb6 0x12f634e84bc956b) (w 0x205255ec26b0e51 0x10ba340c8190d02 0x2ad410f4abf80aa 0x35616680d4958f))) (q (q (w 0x24fa566c7170981 0xfc42598659097a 0xee457e493f810a 0x1f6422384451602) (w 0x2b72109c4310426 0x1f45ce47d9800e 0x44c62d4ad384d2 0x106c20f85ac8227)) (q (w 0x924121857a8837 0x9261d082928487 0x28c2149c88d1075 0x16b637b88cd156a) (w 0x223623e84ef09a1 0x32ca466c3bf0039 0x219400d4a318a86 0x1764339853d0846))))))) (q (q (q (q (q (q (w 0x2b5e46f801a95ab 0x120c4ae8a73046d 0x87c316867115ae 0x1f0c2c388f70566) (w 0x25ac1df859511f6 0x21ca338cad50746 0x27844b547c384d6 0x2be445583a291f7)) (q (w 0x10ec437851092bb 0x1fb40848a2300de 0x10c0c145118f66 0x35c1938c3f0022) (w 0x1aa4374888b0276 0x1e44322877f10de 0x1bc448881f0c2a 0x35e0848a2309d6))) (q (q (w 0x4243748c3f1059 0x1e845c28b068307 0x2f5c2318409124a 0x14842c480d71032) (w 0x1d0c3bf81890c8e 0x1bc28888130306 0x27f43f6881d09d6 0x10ea06bc7b31446)) (q (w 0xf6424f418380de 0x51c193801100f2 0x1ba4445813b0292 0x10740c1886f0d52) (w 0x288c275806f0312 0x35c3f3875d0212 0x27f43f6881d0f66 0x51e578884c81af)))) (q (q (q (w 0x1c820a4cd470786 0x52442684f309ea 0x121c2b94149901e 0x16c0058a8709a2) (w 0xffc43289cb0b7a 0x22342b943d98b9e 0xf6640783d90746 0x1f543dd8bd905d1)) (q (w 0x48c094812d0016 0x203c03783d9020a 0x246c3f643d980e2 0x9fc36a83890e92) (w 0x17e415e828f0552 0xaba147c7e704c2 0x160c2fd449f8e32 0x1b6409b82bd0e92))) (q (q (w 0x116603784591032 0x234c2448199128d 0x244c6274511901e 0x1bc5f88aac8ae7) (w 0xfac2b9856f0b07 0x2c45a84890a3e 0x2fbc03880910116 0x11643d045118a22)) (q (w 0x204c1f5898c88b3 0x1ecc1018cd28ae7 0x15cc2de85cf10fe 0xaf414f8b3f103e) (w 0x1c45ce86d904c2 0x1f9c2b7881500de 0x144404887a10142 0x9401084d309ae))))) (q (q (q (q (w 0x80e4b88a4308ca 0x80c408845912e1 0x28404888d30fce 0x15bc40a800700e2) (w 0x80e36882728143 0xa140be8b7d02fe 0x11665ce86d91136 0x7243f6817f0ae9)) (q (w 0x1bc21d886f08b2 0x15ce2fd829e88b3 0xd7c112828b1a9d 0x8961ae82ad0552) (w 0xfb4227856b113d 0x25440787ad0b06 0xa0c112826917b2 0x1fb41c487fd02fe))) (q (q (w 0x1c9c22c81190222 0x10ec25f86db0d3e 0x16ac2ff80710fce 0x2843ea800d00de) (w 0x15bc40a88111026 0xfcc4e381e8844b 0x46456682af08a6 0x203c3d6838f0fda)) (q (w 0x89404980a50f42 0x3403780711022 0x204c05087d50ade 0x24c0528bec844b) (w 0x334c0ec845886bb 0x204c0b887c506fe 0x355c5298a3886bf 0x114e59f8bd687db)))) (q (q (q (w 0xd7405080ad017e 0x8426984d719a6 0x114a22cc025044a 0x334c22c81d10186) (w 0x5c43e2835f07da 0x342d5807102d2 0x134c26b88130faa 0x28405687e70042)) (q (w 0x2054112801b06ba 0x2cfa056c0250ade 0x1ad45eb869b195a 0x1f540388cd3038e) (w 0x8426984d70142 0xe243f68229044a 0x1f9c012856f102a 0x2f5a061c0ad06ba))) (q (q (w 0x149c09e435d8f8e 0x24cc27a835d103e 0x1bc05680c31aae 0x119401084d31026) (w 0x284012856f1486 0x15a409e40ad844a 0x30e3ea817f00de 0x2f5c2938a7b103d)) (q (w 0x1ff40bf80c31142 0x1f54037801b015a 0x134c26b88130142 0x89452184650042) (w 0x25ac40c40ad804a 0x2f64669846315e2 0x135c05680950f42 0x284010822509a6)))))) (q (q (q (q (q (w 0x944bc40ad804a 0x120c52140c3815a 0xd7634e8658844b 0x2843ea8071038e) (w 0xfec38a8a7886bf 0x5ec225871110be 0x1fb41c487fd16f6 0x12ec0c443ed8fc2)) (q (w 0x1c4c437873902a2 0xfac29082af0e36 0xfb4232851f0a36 0x16ac038835f02d2) (w 0x2843ea800d00de 0x203c40a88110a02 0x15bc05682250f5a 0xfac2c140c38186))) (q (q (w 0xfb603789c686bf 0x145c232856b14f1 0x2054408858307d6 0x8945ec8095101e) (w 0x284038856f015a 0xfee03789c70186 0x4640b2898f1039 0x29e40f484d709be)) (q (w 0x250c019858c88a7 0x6f40dd8bd7163a 0x7cc2c183eb0a3e 0x2a3a0ddc53f101e) (w 0x11940dd87ed0232 0x1eb41fd83ed08a6 0xa946ab8095101e 0x204406181f317b2)))) (q (q (q (w 0x2843ea80ad044a 0x8400c856f102a 0x144536401980e2 0x203c03885828143) (w 0x28428f83eb128e 0x275442f40ad8032 0x1c9c53c844b0ad6 0x203c21d84bf10de)) (q (w 0xfc3ea806f00e2 0x1e1422e83028187 0x1fb406986a115ea 0x16fc4bc83a50fc2) (w 0x23c3d08bd90b7a 0x15041e7881f0186 0x1545348b110a42 0x1194244800b00a6))) (q (q (w 0x17fc03880a1015a 0x14443ea801900de 0x1ff2056c5770972 0x1f843f683890526) (w 0x23c0fe8979074a 0x14443ea806f00e2 0x147c23280ad0f8a 0x34943cb40c380aa)) (q (w 0x1a5438882a502de 0x5bc4bd8111022e 0x6ee3e287d50a02 0xe243f682a50fc1) (w 0x203c3d681bb0ffa 0x15428f84650186 0x1f542d58071007e 0x2b42bb84b90a22))))) (q (q (q (q (w 0x147c1af880e8187 0x30c0058489128e 0x15dc25c801900e2 0x6ee03782928187) (w 0x1f5403882a50ffa 0x14400581a10f8a 0x144400c80ad0186 0x2b42b78814815b)) (q (w 0x30e6ab82e8815b 0x255c0828055150e 0x1f540378071189e 0x6f605688110a22) (w 0x148440f83730cfd 0x22ac42a82a51186 0x25d45d0861309ae 0x3b407387fd0c22))) (q (q (w 0x28400587c50342 0x144400c81bd00a2 0x15bc05688110906 0x1bc03880c28143) (w 0x2c0988a870faa 0x1cf2056c1050032 0x18c439d881f095a 0x30e26b806f0312)) (q (w 0x1c40d0c35d0391 0x1ff4050881302fe 0x13fc3268132837b 0x4ce24382f10c22) (w 0xbc40798611096a 0x1ecc0de81090fda 0x135421e83b909a2 0x121c0568ba10862)))) (q (q (q (w 0x6f605080190016 0x130418f874b11dd 0x1fb440c86811136 0x13d440e879f0292) (w 0x1bc038817f037a 0x134426b88151026 0x2e8421884d5074a 0x640058487015a)) (q (w 0x246a0a4c0a10ffa 0x1e7c26087ed0e96 0x1fb20dec81500de 0x13d427682190266) (w 0x121c40a8813037a 0x29c3f384310016 0x134405081490faa 0x135421e83b9074a))) (q (q (w 0x2c24380ad1742 0x8ec3f641338032 0xe9409983890716 0x2c24380ad09aa) (w 0x2b640a801900de 0x4ce04f808d17d9 0x118c39c80c31031 0x1f545ec81c70d5e)) (q (w 0x29c04d83dd0f42 0x5a43ec84d109aa 0x2c05680ef01ce 0x204c00c80710266) (w 0xcb43d140a78142 0xf6426886550c22 0xe8c23e8aab0c4e 0x1fb465184608187)))))))) (q (q (q (q (q (q (q (w 0x124c061879f05d2 0x2fcc64c892d0746 0x2401f805517b2 0x1c43d080a9108e) (w 0x1f54053801900de 0x173c147403f8862 0xe8c1d288151932 0x3b430884d1095a)) (q (w 0x3bc07384d50772 0x355c38240c38016 0x207454b84f5103e 0xe9406188190e8a) (w 0x134426a861309ae 0x3b407780e70c22 0xfc047800b015a 0x284409801900e2))) (q (q (w 0x16b200cc815014e 0xfc42c1403f9476 0x15ea053c813102e 0xea056c4c10e96) (w 0x2494409403b84ba 0x24409281f08187 0x40418981d081db 0x15c2080c00900be)) (q (w 0x1e344e583a307fe 0x15c2099c09516a6 0xa6c10f41499912 0xcc0e681a7067e) (w 0xbc10680ff02ba 0x1c1a0aecd170256 0x6f63ea87b310f2 0x83407f8d2902b9)))) (q (q (q (w 0x2540de812b005e 0x1f543fe881302fe 0xa9419d850882bb 0x1f1440987d500de) (w 0x4cc0a4892502ba 0x1ff41c880951022 0x241a099c00b0712 0xaf414f89cb07d6)) (q (w 0x130434d89351106 0x1ff4037881704d6 0xe3c3f380730712 0x5261c887d50f42) (w 0x102440989cf0505 0x1cc1c487fd00de 0x5241c887d50f42 0x4cc4e5838f0fce))) (q (q (w 0x128c0af41338016 0x57601089148293 0x6f600280070265 0x4ca0fec593168d) (w 0x1c002878d044a 0x1f2210cc3c70dd6 0x145cd8a7d04b6 0x7f410c81bd046a)) (q (w 0x2aac578857083fb 0x7f40de8139078a 0x21fc37e8b96837b 0x7cc0178095078a) (w 0x86619f8d2083fb 0xb407f83bd09f5 0x87c1188033159e 0xe4415282191a1a))))) (q (q (q (q (w 0x273c04a802f03fa 0x4ae09581bd03e6 0x356a0a4c4a90291 0xac269412b8256) (w 0x18c02d805c8057 0x16e047886b0802 0x18e1d280710fc1 0x7f60c3808b03e1)) (q (w 0x222211ac09911ad 0x195211dc01b0ade 0x11f431384d10e82 0x9fa12ec3a304b7) (w 0x173c3ef85f90562 0x2b02147cc9907fe 0x4c44d742938b3e 0x28c04e800b090e))) (q (q (w 0x4c40d4429b91ae 0x120c3348967026a 0xbd459d81d28563 0x7f610481fc83a7) (w 0x2aac1d18a09099d 0x160407484d485eb 0x150461b40e98c22 0x131406e827a865b)) (q (w 0x37625f873102f2 0xcfe1d584df03cd 0xc9a1aec3eb11f9 0x13944e1435f8672) (w 0x1acc45c8910877b 0xf1e0bf81c8878b 0x2a320bac1750f89 0x152a1ecc81b0906)))) (q (q (q (w 0x18543bb43fb86e6 0x10f663d84448877 0x206a229c5bf0b51 0x15a40f044598ade) (w 0x148c29286c688c3 0x12e608088a28927 0x61c45184af0201 0x976555825c8203)) (q (w 0x12ee1d183b910f5 0x266a25fc3a510f5 0x13ee29f853b1556 0x1e72284c55b1035) (w 0x15620e1c1c308c6 0x6a288c6d51172 0x20ea2adc8410b66 0x1cc0b781f7114a))) (q (q (w 0x15be14a821e83ef 0x15d62d383df0b65 0x206a2c1c8b306b1 0x2141e3458d912e) (w 0x168e55585a2878f 0xaba2d3c599198d 0x1f6440d45ad87e2 0x21d4598821e8b67)) (q (w 0x19fe21a81e08c9b 0xaee03780850575 0xb1e16382cb043d 0xa5e14b82951481) (w 0x1bc23686150a19 0x14ac2e385468597 0x212c40c452b80de 0x171e04688bc8a8f)))))) (q (q (q (q (q (w 0x2bd2340c06f1679 0x1bc2758a131262 0x120e241881a8d37 0x206a177c2ef1035) (w 0x18b440d46298c52 0x1846308881a8c5b 0x206a31cc5ff0c71 0x183c40d46a9910a)) (q (w 0x1826304881a8c1f 0x124217cc5ff05f1 0x1bc0c444918bfe 0x1896312881a8313) (w 0x1912315c62b1035 0x1bc323464580de 0x190603786408c8f 0x206a321c06f0c85))) (q (q (w 0x120440d447d88fa 0x123e2ff848e8903 0x206a244c4891035 0x1bc32e4487890e) (w 0x198e03786628cbb 0x197a2f8c06f0be1 0x1bc330465f80de 0xbde2ff82f68cc3)) (q (w 0x206a313c6271035 0xbc440d42f385e6 0xba603782e885e3 0x25ba357c9571035) (w 0x1bc57a46b38bfe 0x108603784208d6b 0x1c2a375c9dd1035 0x17fc51f470780de)))) (q (q (q (w 0x1c462ff8a548e17 0x1a82389ca031035 0x1bc21546a180de 0x1c560378a468857) (w 0x130209bc06f026d 0x1bc4c544c180de 0x1c860378a628e37 0x2aca262c06f0989)) (q (w 0x17fc52b473b8bfe 0xc0e03783028e7b 0x206a3a0c8411035 0x2a3440d474395ca) (w 0x1d762ff8a8a8e8b 0x28a23bbcac31035 0x2ae440d47918bfe 0x1e765e0881a8f2f))) (q (q (w 0x2ac23d1c06f1681 0x17fc56247c78bfe 0x1f662ff8be88f93 0x1432283c06f0a0d) (w 0x2d1440d450d80de 0x18d62ff8634905b 0x206a41dca1d1035 0x2ba440d4841988e)) (q (w 0x212e627881a908f 0x1792435cc511035 0x1bdc40d45e580de 0x21e665e881a8def) (w 0x182e037860b1035 0x19e243fcc871035 0x1bc35c467980de 0x1b6603786d88d73))))) (q (q (q (q (w 0x158a2e5c06f0b95 0x1bc381456380de 0x1ca603787288e07 0x157a391c06f0e45) (w 0x1bc397455f80de 0x1d6603787588e5f 0x1e4a3c3c06f0f0d 0x1bc5bc479380de)) (q (w 0xe0378002910b 0x8fa3d2c06f0f49 0x17fc341423f80de 0x22262ff89e08d07) (w 0x1c323f8c5ff0fe1 0x17fc3b9470d8bfe 0x6e00d881a8ee7 0x206a445c06f1739))) (q (q (w 0x2f3c40d489791a2 0x227e691881a9137 0x4f2450c99b1035 0x1bc182413d80de) (w 0x17fc45843059036 0x22ae2ff8aa4914b 0xe12458c06f12d9 0x17fc245438580de)) (q (w 0x22f646d881a8917 0x1b5a3e5c7cb1035 0x1bc26146d780de 0x1b8603786e08987) (w 0x18ea402c06f1009 0x1bc306463b80de 0x14a603785288c1b 0x2622468c06f13cd)))) (q (q (q (w 0x1bc3df48d380de 0x1df6037877c8f7f 0x2daa46dc9c11035 0x17fc4d849078bfe) (w 0x7d62ff81f49223 0x206a48ac5ff1691 0x1bc28946698cd2 0x24c6503881a8a27)) (q (w 0x129a206c5ff0819 0x1bc4a744a78bfe 0x253e2ff8a82926b 0x206a4abca3b1035) (w 0x1bc2f7496d958e 0x25be537881a8bdf 0x2482454c06f1151 0x1bc141492180de))) (q (q (w 0x25d655a881a8507 0x206a185c06f0615 0x47440d497b94ee 0x26260378ad2823b) (w 0x206a11dc23b1035 0x28c440d46718ce2 0x26362ff8a989317 0x206a4c7c06f1579)) (q (w 0xa6c40d40e981d2 0x286050881a8537 0x206a17ac2f51035 0x96c40d403f807e) (w 0x2236446881a84b7 0x206a078c5ff01e1 0x17fc47d42b18562 0x6600c881a8bff))))))) (q (q (q (q (q (q (w 0x372112c2251035 0x1bc05640dd80de 0x2b612e881a80df 0x206a12ec4fb1035) (w 0x2d8c40d44fb8ab6 0x1936326881a8ab7 0x330240dcd2d1035 0x83447844f989f2)) (q (w 0x131c1f2802c91e3 0x159a016cd4909fe 0x113c23944c788ca 0x13fe64684c088e7) (w 0x205c407852d0f89 0x2e240d681d08a5b 0x86e10d834091f7 0x7d21a0c5df1829))) (q (q (w 0x177e3f681f585c6 0x22a24cdc2e30841 0x184c21549b185c6 0x1cc423949c18c22) (w 0x148435a44738cb2 0x271e1ce8d429387 0x1d721fdc53507f5 0x14f43ae497392e6)) (q (w 0x2d524e5c3a10806 0x56406449cf87da 0x278666a81e693bb 0xd3a4f3c295070d) (w 0xb64308434f861a 0xa4c2ce876e9407 0x1ad426f881c940f 0x25045258a098402)))) (q (q (q (w 0x8ec2fc881105a2 0x1282509c6250a42 0x176c4ab883b052a 0x21ae43585f48943) (w 0x150429082d11411 0x21ac2ed88110bf2 0x176c52785db1186 0x28dc2ce85fc90d7)) (q (w 0x255c41d853d052a 0x230a2fec5db10d6 0x18d2435ca210656 0x17f44358a099a76) (w 0x21ae1c186348bfb 0x4dc3bd89f30c85 0x287603886d893e7 0x176c337861313e5))) (q (q (w 0x9462ed8251103a 0x17d45dd8a5d12c1 0x8ec168895917b2 0x18d433985f90036) (w 0x16f42b846358bb6 0x292c02980551282 0x61c03281d103e2 0x33ac10049618bb6)) (q (w 0x7cc005896113e7 0x1b44a181ce92c3 0x33ac10080f5030a 0x7cc128894d0666) (w 0x292c6138bea80db 0x250e3d082010196 0xbc063838d0355 0x250c16880ed0122))))) (q (q (q (q (w 0x17f40368961000a 0x1b612881f3129a 0x2dc05d89df0709 0x20140c1880f0db6) (w 0x137c5258941102a 0xe340c3806503a2 0x1843d08201103a 0x47c00583930fce)) (q (w 0x176c0368105024a 0x17f431a8811129a 0x18618c81f304a2 0x1842ed8b0b17b1) (w 0x167456d40619a76 0x19452580ca80cb 0x2f2c52540658bb6 0x1b603085db13e6))) (q (q (w 0x1b433b86130bbd 0x176c41d83190ffa 0x27cc0328bd9071a 0x292a030c0611a76) (w 0x21ac032c0cb0656 0x6c1dc84fa80db 0x1ad446884d71022 0x1a8439c898b0f16)) (q (w 0x176c03686730a42 0x1942fe80610706 0x1e2a030c065103a 0x1b44c580611282) (w 0x2052030c5db0706 0x162409b874918fe 0xb243f384590bea 0x176c0368061167e)))) (q (q (q (w 0x1960ba881280c3 0x1b63e68cc51411 0x29c441d8a1312b1 0x19cc2fe866f00da) (w 0x1842ed8c33052a 0x135c08289ce80c3 0x294460d81271022 0xdc0f98cbb0ab6)) (q (w 0x1c6c40b406d8702 0xbbc30840c7901e 0x1994063846508da 0x204c290806d0b9a) (w 0xdc52d88110a82 0x355c0f98bd91496 0x2fc2fd406d8a8a 0x39c0e584450aea))) (q (q (w 0x307c5ad830f11e6 0x176c3358417043e 0x3d42a080090b9a 0x292c0d98545006e) (w 0xb444dd8c2081cf 0x25042fc85f51796 0x292c0f981b301ce 0x1b46ab80f517b2)) (q (w 0x39e1688ce080db 0x1b407381b3043d 0x2f646ab8a4b006e 0x29a036c2a503e6) (w 0x8440788e309e6 0x17c038800b012a 0x2cfc58e80cf038a 0x150403681f31942)))))) (q (q (q (q (q (w 0x2f646ab8037054a 0x1c2453086948043 0x1c9c0bc817d08ce 0x24fc063844b0e32) (w 0x204440783f10cb2 0x2a042798b5b102e 0x29e1e78d5709ae 0xc9c1df82291029)) (q (w 0x60c01486e9027e 0x32ec08285f307d2 0x59c0af87ed0666 0x87c07e80a7199e) (w 0x8416782d30fce 0x1b42a088130a42 0x2f646ab803701ce 0x150c1d181f3054a))) (q (q (w 0x863ea82a50a8a 0x220a014c3dd1755 0x5144e7406d816e 0x60a053cc3f1026) (w 0xc6426580a70dd2 0x1ecc3fe89711022 0x355a053cd570a82 0x258a053c0a7071a)) (q (w 0x4dc3b489131762 0x267c1f284ce818f 0x17c24880ed8192 0xb8c06380090116) (w 0xe343fe83910fda 0x355c3d983a31ab2 0x15142a0854303e6 0x7fc3d940a7814e)))) (q (q (q (w 0xca2053c0a7018f 0x22ec0a84125844e 0x5d63098a02828b 0xa020d9c5cf13e9) (w 0x11b41da41c587ae 0x946578864883ff 0xbda06ec0dd0d0d 0x1da409b4281860e)) (q (w 0xbde46a84b285df 0x33fc4ed8311043d 0x1902166c2cd0592 0x207a188c71507ae) (w 0x2324259432b92b6 0x2f621c2c9490703 0x22e444343b5960a 0xfb410743dd826e))) (q (q (w 0x2a61c780a887d3 0xfb6422817f0e55 0x4e422380550151 0x1ff2054c43f0992) (w 0x2a21f6c81307da 0x2c7c17440a99a82 0x4e4054800a882f 0x4ca054c0eb0992)) (q (w 0x110209cc0a901d6 0x1106002840b076a 0x2f6402f854d0399 0xa940f98005076a) (w 0x13c02c81cc89f7 0x123425484fa8a87 0x204a220c44117ea 0xfac1f6448d84f6))))) (q (q (q (q (w 0x1f542208465020a 0x3ac05481390712 0xfb65bf88928153 0xfb2054c1390152) (w 0x2a609c80a90816 0x20ba09cc32f0cb1 0xe9409c432f841a 0x1334082881108ca)) (q (w 0x4fa054c0a907db 0x57605480eb02ba 0x2a195c32b0ff9 0x133407588711a82) (w 0x3ac616444182ba 0x1334096844111d2 0x574266844702ba 0x132405480eb1196))) (q (q (w 0x150c15240a982ba 0xb8c60040eb83e6 0x13c33a415d826e 0x13e0478b030802) (w 0x2a40f783ed088d 0x6a0f7c4cf0153 0x2c3c0e843ed8922 0x167c44a406780ce)) (q (w 0xe8429f83ec8883 0xe84201875c899b 0x150e4c1844489f7 0x16321afc10d06bd) (w 0x1c9c16c820f08ca 0x153608686590842 0xfcc219811b03cd 0x15a4227813d03c2)))) (q (q (q (w 0x156e32c87310e4e 0x1a022bacc1d1535 0x2aac3af459f84d6 0x27e22efcb2d0bb7) (w 0x1ddc10f45fd86aa 0x210231ac7df1596 0x268c43a821f04a6 0x2c42332c59311b6)) (q (w 0x5f40e3466b962a 0x184c551466f80f6 0x19de2898421139e 0x263a318c8530c61) (w 0x1f140328507122e 0x14b440f83f10a02 0x141e21885ab04d6 0x9ac28385bf0c19))) (q (q (w 0x26ac2ca85868a0f 0x27241e48a7d16e2 0x1836242890c8a5b 0x2f5a395c9330745) (w 0xee42d94777924a 0x1aba3c5c48709aa 0x11fc07b482f8812 0x21ae27586b481ef)) (q (w 0x20422cdc59b1081 0x21c61d283c30e0e 0x221e041807d0d0d 0x782449c20916ad) (w 0x4c51948bb9656 0x4e426e804302f2 0x11b44e782e9098a 0x23a62c586469197))))))))) (q (q (q (q (q (q (q (q (w 0x113c3378ca30925 0x23ce32c86b50d3a 0xc9619288bf0275 0x152245fcbbb14c9) (w 0x1e4a2a4c01b00b6 0x214c468490d9646 0x24fe21b87be922f 0x25e24a1c11905d1)) (q (w 0x220a031c92500c6 0x1b5e3f388390dae 0x7c241cc1231871 0xd7a4a4c20b0132) (w 0x121c533495b8452 0x10ac0ba842092c3 0x8f61c5823c82eb 0x2fd21c5c1d70f81))) (q (q (w 0x87414b43ed87da 0x7e60fc8528852f 0x2132294c07f0d29 0x144344425184a2) (w 0x1f1413581f680a3 0x1e8440b87d50ffa 0x2e441dd850b0656 0x32141c8838908b2)) (q (w 0x1f9c28f8481087e 0x27e2058445013e 0x6ee3fe81bb0f89 0x1f0615281f78faa) (w 0x1f042a080a1132d 0x1114038809f178e 0xe441c48005087e 0x27e205851d0d5e)))) (q (q (q (w 0x102c222808f10f9 0x27e028809f1032 0x142e205892d0a15 0x7da3e0c3910549) (w 0x1a243e08071013a 0x24285894e83ef 0x7dc0c9809f0816 0x1e1c3f6409f8712)) (q (w 0x26cc0b041f78ffa 0x142e25184a90292 0x231426f81190fc5 0x2f1c0ad81e90ca2) (w 0xed20f4c811074a 0x1a2404e80050012 0x1abc43287cc8f83 0x1ef411f492d8816))) (q (q (w 0xf8445e81030586 0x1f045c88bc71792 0x27c002813f1022 0x244a78689013a) (w 0x230c28f84a5125a 0x1ef6205851d0a82 0x1c408c81c305d9 0x10fa0e1cb75053e)) (q (w 0x23c2a082110f7a 0x102c28e8689013a 0x1f8446286b48423 0x10fc3ca83a5165e) (w 0x1a2404780710386 0x119449688110f82 0x84428e84a50a42 0x1f9c04f840b0a3e))))) (q (q (q (q (w 0x27fc5ba41c38d4e 0x1fec2148637118a 0xe941dd87e10746 0x23c03881c3087e) (w 0x27c40887c10d12 0x12942908465125a 0x844205851f0a3a 0x282c52e83cc8387)) (q (w 0xc0c3f1843f0b7e 0x137426f885908ba 0x1f9435086370f0a 0x1410881c30f36) (w 0x1f04344809d011e 0x24b4004894f1022 0x70e205851d0a42 0x15fc3a6872703d1))) (q (q (w 0x1f74114843f074a 0x23420f4c7e70fa2 0x19443fc88c5118e 0x10fc03183a5178e) (w 0x10a44ae81e91022 0x14c2de84590c12 0x119428e85210386 0x24b4004894f0a3e)) (q (w 0x1a9c344809d0f82 0x144002840b013e 0x2765c2800b00a3 0x1bf204fc4830a35) (w 0x277c14741c3805e 0x1c043aa41e98b9e 0xf4420e883c8423 0xbb649f82e8851f)))) (q (q (q (w 0x66e0cd81870655 0x9ba1e6c5790fcd 0x1241ad426f87ea 0x235c40843f586b2) (w 0xdc428786628817 0x22f44ba85a48a1f 0x16964a888168aff 0x7231bc2cf1031)) (q (w 0x47c449401d8776 0x1a260498a2c8777 0xe0e034838303a9 0x59e1a58aaf02cd) (w 0x334302805f0015 0x1a241528d5703e6 0x41c1d1460597b2 0x1c8a083c11f01ea))) (q (q (w 0x1384475411f8a4e 0x112c42f46898756 0x127e24f86588d4f 0x20243fb47238756) (w 0x1e5622f84928e9b 0x1e6e409817f0ff9 0x1b1a3dec5270cf5 0x19bc65188f309ce)) (q (w 0x158a3e0c6590d3a 0xbc18747d18212 0xb3c30247dd825a 0x96e276825a8c0b) (w 0xb8c5db81430651 0x98c13489188287 0x98c13488b289db 0x60c34f835b0e52)))))) (q (q (q (q (q (w 0x1ca665181a086b7 0xe0e07a8383043d 0x13423c7c12d0f1d 0xc9a081c103109e) (w 0x13d467347e1820a 0x1f9630986028fc7 0x89c3478c910e51 0xaac13482630446)) (q (w 0x9a60c186db0552 0x1d9a394cc73042d 0x1e4a396c1e30e5a 0x28c5f647679202) (w 0x245426a47f78122 0x24245f647fb89a6 0x6e408148098fee 0xbc0f88007152a))) (q (q (w 0x7cc09a87f71012 0x16f42e78bd68207 0x9843fe87c3102e 0x1fb40c186db10e6) (w 0xaf437e88150fce 0x40c42681f3019e 0xbc1c683910726 0x40e3fb89091012)) (q (w 0x143348d050355 0x202401781f1000e 0xe340818a9d109a 0x6e609a81f30fee) (w 0x144c1b6892f0655 0x62c3fe82e30f0e 0x11940dc87fb0fb2 0x5a408183c909aa)))) (q (q (q (w 0xe440f887ed071a 0x4d400381f30fee 0x7c40c580c68207 0x24411541b983e6) (w 0x1fec08181b90dfb 0x6e600381350792 0x7b448482f70acd 0x120c22c846502d2)) (q (w 0x6e409a83c909aa 0x6e437e81f08373 0x6e6081813503e6 0x119424642f78f9a) (w 0x104c035899f09aa 0x1cc40b4800507d6 0x40c063818b0cb2 0x4d4048890903e2))) (q (q (w 0x173c2b8448d83e6 0x10bc018829705ae 0xc603580c9019a 0xb41f2824b0471) (w 0x1c0188c0f0746 0x6c1c983910372 0x7c408180c70316 0x123404881f31212)) (q (w 0xbdc26984d50946 0x1d6c40a402d826a 0x27f4256861105b2 0x1ba423e825b1392) (w 0x34141d140318306 0xb400f83c10062 0xe4c1c687ed018e 0x40c0f980910722))))) (q (q (q (q (w 0x40c11582f70372 0x2f640e1884c805b 0xb40f9889b1aae 0x355a018c225105a) (w 0x20b40188a9b09e6 0x2a6a018c02d054a 0xb46ab82a51266 0x8c2c387cc8207)) (q (w 0x1ac0648031004a 0xbc0f982a5109a 0x960168bd91aae 0x10bc01285f316d9) (w 0x13d40818a430a2a 0x213403580c901a2 0x355c01781f3054a 0x2f42012c02d17b2))) (q (q (w 0x3f414a821f05a6 0x203c01288f103a2 0x1ac06480d1012a 0xa9408181f3109a) (w 0xb46ab8bd9005e 0x744129856e804b 0xf04487403181a2 0x1ac03483a3043e)) (q (w 0x6e64d480c88207 0x57c0b280ff0206 0x4b401780250fba 0x7cc6ab82a517b2) (w 0xbc0dc4025805a 0x355c0168bd903e6 0xb46ab41b9805a 0x57c07f81028387)))) (q (q (q (w 0x2f6401787dd02ca 0x7cc0dc81c3025a 0x40e01682a5005a 0x8643c7834f03a9) (w 0x39c169821f01fa 0xbc06884f5025a 0xa94426806b03e6 0x57e016810317b2)) (q (w 0x6b4018860f0661 0x8c00380050712 0x32404980d10ed6 0x2f64152806b03e6) (w 0x220c51387fc8047 0x10bc36d82990bc2 0x205c20c81830c12 0x1fb450e881508b2))) (q (q (w 0x1fc4266815f0046 0x9400380051486 0x34415e8071025a 0x32404a80930fce) (w 0x213403581f3005e 0xb40818bd9054a 0x10ea011c02d1aae 0x64c40b81d106da)) (q (w 0xa940f9805f14d2 0x63c28c402597b2 0x1ea4005402d890a 0xb61528023005a) (w 0x1b6440a859514c9 0x1f9c03882bd056a 0x7cc30280c901a2 0xa94011800b00be))))))) (q (q (q (q (q (q (w 0xc645ec8d57006e 0xa018c80f17a2 0x87c1df834701ce 0x86456784d302ca) (w 0x7cc01887ed025e 0x2a6c01b853f109a 0xb40288bd91aae 0xe15280230016)) (q (w 0x3d454d884d11c5 0xb429f80030246 0xe5ec82a51aae 0x12140c78a1f103d) (w 0x3fc33a402d854a 0x17c0758055080a 0xb440f800b0a82 0xa946ab802303e6))) (q (q (w 0x279a016c00317b2 0x17c19781d101fa 0x101468f86748063 0x355c0f9805f00aa) (w 0x296a049cbd9054a 0x25629f8a9b006e 0x2540e783070fe5 0x2c07a848514ce)) (q (w 0x355c01181f30126 0x1b9c32d8bd9054a 0x8c1528003005a 0x4c40cc860c8007) (w 0xb4011800a805b 0xefc3e640938006 0x1474588853f14be 0x4a442581f100aa)))) (q (q (q (w 0x2aec32b409583e6 0x40e4cd894d0666 0x40c0148a9b0201 0x50c1108229102a) (w 0x17c04581830dd2 0x1ecc11581fd020a 0x4060f983930fce 0x15c445083e50191)) (q (w 0x25ec29d853f1536 0x17c3f68101013e 0x8ac3fe83910116 0x7cc0118093012a) (w 0x30240f840938006 0x24c06382010252 0xc0f9802d0046 0x8c001802d0352))) (q (q (w 0x1b6c68d82aa8007 0x6d4157402d8306 0x141c40b40939026 0x2eca04ac81308b2) (w 0x1e1c1b6832b0fca 0x4dc3b4809505c6 0xc011880f12ca 0x23d43f681690ffa)) (q (w 0x15c204ac0ef018e 0xe8c04a823510da 0x7b41c8896311ea 0x4a410083930fce) (w 0xc0d580ef018e 0x11641d28092812b 0x24e24385b309aa 0x9842de8963156d))))) (q (q (q (q (w 0xcac1f58465102e 0x11442ab8a450986 0x1f1419d806503ee 0x196438c87310126) (w 0x1c4005881311ea 0x25240f887ed101e 0x8c0f980950722 0x4a410087fd0006)) (q (w 0x21345244093818e 0x155c2de84650ba6 0x66c39887c5102e 0x15c02c87870cb2) (w 0x20c202bc1691362 0x1f3c3c287310cc6 0x176435086590656 0x16fc6368c690b9e))) (q (q (w 0x32401b83a3085e 0x15c4468549088a 0x1f9c3fe80031026 0x5a41c887ed0726) (w 0x22c0f8804d00b2 0x31c09482010126 0x135c3af404d83e6 0x205c2d6880e80af)) (q (w 0x16626a83a51026 0x1c6402c847f0015 0x1c400180230cb2 0x8c45681f303e2) (w 0xa040e74059809a 0x3cc5d08c3908b2 0x224c0c2847f01f6 0x7cc48980590016)))) (q (q (q (w 0xe8402683910046 0x24444cf84ce80b3 0x30fc47683331556 0xe843f681f305c6) (w 0x74c25a86108127 0x24c00d847d1146 0x4a43fe81830dd2 0x7f4045805f020a)) (q (w 0xc02c8009030e 0x5d202cc04d0722 0x96c4fe881d09d6 0x8a420688148127) (w 0x60c37480930286 0x1ecc3fe83930fce 0x41409480a91226 0x16404c83910fda))) (q (q (w 0x7f4449800a8127 0x16404c8093012b 0x25202cc04d0046 0x12ea049c0990046) (w 0x24e049891300b6 0x32406682550079 0x2560c384b8807b 0x6c0538b0d0079)) (q (w 0x244c045805f012a 0x29e01181f30252 0x2ec46a489ff17a1 0x1da40a18229102a) (w 0xb8c0c181370dd2 0x203c3d9801b0852 0x1c41f5849e818f 0xe1c2ec8bd68203)))))) (q (q (q (q (q (w 0xe94080842f053a 0x73418980e509aa 0x25c3f380c703a2 0xf4005880f03da) (w 0x1fb401181f30ffa 0x24c05381fd0722 0x1ac1ce800300b2 0x6143694097809a)) (q (w 0x8c0f9800b018f 0x205a080c06b03fa 0x201a081c2e30bca 0x40c3ff88030e36) (w 0xa0453384651436 0x61407a818106da 0x26b400d84290016 0xe4c3f381010a42))) (q (q (w 0xe443f68023012e 0x16404980a703fa 0x25e026806b0006 0x258c232815d090d) (w 0x4061c887ed0746 0x2a081c9630745 0x1ff40fe80230202 0xc02c8093014e)) (q (w 0x247202cc097009a 0x9442434093830e 0x20544d7875f0786 0x25e3f3822b0db2) (w 0x17ec3b0803b020d 0x1c404b82bd053e 0x2c0c281f111ea 0x1f9c04983910fda)))) (q (q (q (w 0x4a401181f30726 0x614055403b8456 0x8c005802303e6 0x2fb204bc22b0252) (w 0x17644aa403b8076 0xc4c004829d070e 0x7c402581cd03a2 0x61c01d822b0252)) (q (w 0x1340f98059012e 0x7c40258055085e 0x61c01d822b0252 0x1340f98059012e) (w 0x1b6415e8572814f 0x297c5dd83bf102a 0x73407f80a70746 0x7c43f680710096))) (q (q (w 0xe4c0c387e70722 0x8ac09481f3012e 0x12e02680590076 0x13441dc850b0745) (w 0x4a401181f314be 0x17e414f4097909a 0x287422240a7857a 0x10b44328815014e)) (q (w 0x25c00580c7084e 0x24c3f383910fda 0x4a401d804b0726 0x7cc02680590456) (w 0x13d401f403b8046 0x13623e84ce8097 0x1f9a02cc6270c21 0x8f43f340938136))))) (q (q (q (q (w 0x29e0b484c2812f 0xe9411e89d71031 0x4dc3a4809b088e 0xec40a881d17b2) (w 0x8c06983948157 0x121c26840c78076 0x207405580c68203 0x31e01d8d568157)) (q (w 0x2f42083c1230b65 0x50e203842f0b9e 0x50c40b88350fa9 0x17c32c8731109a) (w 0x343c018414397b2 0xc3c1298a25043e 0xf840b280d10192 0x11940a184d30796))) (q (q (w 0x1ff400d81f312ca 0x17c40780031026 0x2ac06381070016 0x2f643e682a50046) (w 0x1b643f341438076 0x32415e82c700e2 0x17c07e814b01a2 0x193c21a81a082bb)) (q (w 0x204c232827b027a 0x27420afc6590e62 0xdc56c815f02ae 0x5a451280c9006a) (w 0x1fb40ae81cd03aa 0x17c0a18105025e 0x2f6440788150016 0xec152802303e6)))) (q (q (q (w 0x1f3408380030036 0x19f2055c0ab018e 0x207c43388190c26 0xdc10f8a4b1972) (w 0x1eec6888817006a 0xa946ab81f3011e 0x402063c52117b2 0x206c063800b0246)) (q (w 0x355c27a80230036 0x5842ee8d008203 0x13d409180f511ea 0x18cc1a486b68287) (w 0x1eec063805b165e 0x229460b81430016 0xa9401187911496 0x7cc6ab84f517b2))) (q (q (w 0x266c3f640c78202 0x195c082812f0666 0x1c4452d88610e1a 0x1dc0a6839d006e) (w 0xa940118101018e 0x7cc6ab84f517b2 0x2444415889480ef 0x4bc3f6899b0666)) (q (w 0x13d4011870d020a 0x2594471848a818f 0x31c09180f511ea 0x13d45ec82a50046) (w 0x3bc68c40c79aae 0x3d447a84d10746 0xe944fb41018246 0x50e26884d3094e)))))))) (q (q (q (q (q (q (w 0x69c18a8ad913cd 0x50c0aa814b0d6e 0x33401a81370e92 0x2c1da805f1a22) (w 0x8c06387910202 0x13d440a8bd9054a 0x7cc3fe80771aae 0x31e001803b0156)) (q (w 0xa6407f80c50745 0xc410f81d51826 0x33401a803713ce 0x2c1da805f1a22) (w 0x2f641528d5703e6 0x48c3c58100818b 0x279c51280cc8287 0x53602f81a7065e))) (q (q (w 0x7cc097815d0fd9 0x324512803082ab 0xf2c1f0815781a2 0x17c0a6815509a6) (w 0x206c0a1800b018a 0x8c03b80c7007e 0x1ff45ec82a50006 0x7cc6ab84f5102a)) (q (w 0x55a03bc0ab0076 0x16f440b40ab80be 0xc3410f82910e36 0xd423280ef0396) (w 0x7cc3ed84d102c2 0xc40980f50246 0xb3c65240c5901e 0x219440784551032)))) (q (q (q (w 0x19041348d4a818f 0xdbc3bc87d517c6 0x152c35082bd051a 0x2c406684110cf6) (w 0x207430a80c70fce 0x6c06284d709ea 0x1ac214842310ca 0x292c1d187fd103e)) (q (w 0xec001802303e6 0x1dc47a80090282 0x13cc47140c58a42 0x16fc50684b281df) (w 0x205c20c83f1085e 0x203c409800908b2 0x2c4685881e8287 0x1e1c3f6838f0f7a))) (q (q (w 0x8c0f985bf053a 0x1cc4230415586da 0x185432041578cb2 0x10bc1f5815682bf) (w 0x204c40e814302aa 0x13d40b48b4b0ffa 0x1ac08081cd03aa 0x7cc07783a3018a)) (q (w 0x48c004803b0006 0x2f6407a807711ea 0x31601d82a50076 0x722077c54b1039) (w 0x20434e846514b2 0x1f542398659027a 0x148400d87d50f36 0x1d7c40780031026))))) (q (q (q (q (w 0x2f5a080c03b00ee 0x5320a1c0770ebe 0x5840d3830d15b2 0x2b3c268849101fe) (w 0xa9400181f3025e 0xec062800b17b2 0x21720a6c1010046 0xb4465c85f9144a)) (q (w 0x5a41b6878682ab 0x87a0c0c1cd034e 0x60407e8187987a 0x1ff40f9814302aa) (w 0x8c062800b00be 0x40401d8bd9054a 0x5343f680770006 0x1364cc804c8287))) (q (q (w 0x1bd40a6c2cf0fcd 0x10bc2df8d5102ab 0xc340b0804d0746 0x2b6410f83f1062a) (w 0xd401b8295102e 0xdb406480cd08b2 0x3ac0d38169144a 0x204c3fe81f3039a)) (q (w 0x1dc3af880f0006 0x8c062800b00be 0x40401d8bd9054a 0x115436b404d8286) (w 0x1c456c845905a6 0x32405582bd058e 0x1ff40f9814b01a2 0x1dc3af880f0006)))) (q (q (q (w 0x8c062800b00be 0x3f40a1810117b2 0x2ae01d82a5009a 0xd4068825302c9) (w 0xa7455f80cc8287 0x50c56c821f13ce 0x2ac26983bf0746 0x2c02f807703e6)) (q (w 0x4045ec8023018a 0xa9402680ff01fa 0xa6468e40ab8076 0xd401b821f0746) (w 0x28e451280c9019a 0x13407e80ff0156 0x2f64005805f0202 0xc01181f3054a))) (q (q (w 0x2772026c0c50076 0x7cc51c81d5144a 0x172a055cbd9054a 0x23242358455089e) (w 0x55c259813d07e2 0x7cc0ac81cb02d2 0x2c84432880f0a42 0x13cc525881f0c2a)) (q (w 0x40627a881d054a 0x15e423980150059 0x196434e87d50f36 0x324038808d0fce) (w 0x2194407801b0202 0x7cc05585211642 0xc40984f300ee 0x8c062800b00be)))))) (q (q (q (q (q (w 0xec0268bd9054a 0x292c58c881e8157 0x205a080c2a50a42 0xc42df85d31272) (w 0x2324080842f113a 0x1ff40f984b31276 0xc65ec82a500be 0x205c2df82bd0f5d)) (q (w 0x6c22c842f113a 0x289440787e70062 0x1c41da8055011a 0xc40987fd00ee) (w 0x207427784f30746 0x314005805f09ea 0x1345ec82a50046 0x236055836d0076))) (q (q (w 0xfc42df81550bc1 0x3ac40b8169085e 0x204c00d8459065e 0x203c5ec82a500be) (w 0x52e2df87bc8203 0xa9402f80eb085d 0xc43f340eb97b2 0x3ac59081bf018e)) (q (w 0x2b6440f81010296 0x203c01a8159052a 0x23446b80c9019a 0x207402f80ab06da) (w 0x1ff4409800b0746 0x13cc27a82a517b2 0x7cc062804d09de 0x1dc01d80030046)))) (q (q (q (w 0x26da001c03b1aae 0x2a6c005803700aa 0x27c35789671072 0x8c0f981950906) (w 0xc5ec82a51aae 0x17c00d81d08063 0xc0f981910f76 0x63407a89608077)) (q (w 0xc011800b0d52 0x50a026c2a51aae 0xb203bc81502ba 0x1f9c03888150452) (w 0x7cc2e3805d08b2 0xb65ec82a500be 0xd401680550191 0xec1bd8377043e))) (q (q (w 0x17c0188d5703e6 0xe243f6827d17b2 0xc152804d0322 0x21a41df8814805b) (w 0x95c42683a30db2 0x7cc068842f057a 0x171c3f383890fda 0xd44dc80ff00e2)) (q (w 0x28e41bd8377043e 0x8c02e83b50036 0x17c0c880310012 0x355c00182a5009a) (w 0xdec01685e117b2 0xed400d8a3906fe 0xc4004802300ba 0x2f64026805f0322))))) (q (q (q (q (w 0x342016c2a50006 0x87c01a802d05a6 0x6c51c837b06ee 0x8c0f9805d076a) (w 0x64400480311aae 0xa94026805f0006 0xddc0e5402d97b2 0x344c10f403b81fa)) (q (w 0x17c01d827700a6 0xa94026819117b2 0x14e0f980031aae 0x3fc02783b90745) (w 0x7440e580670036 0x154689821f06f6 0x17c01d8053005a 0x7cc018804d0322))) (q (q (w 0x2f641528d570006 0xe2417c836a805b 0x2c0c882770063 0x874034837b12be) (w 0x355c001802303e6 0x1360168bd9054a 0x7cc001803b0061 0x13e1698bd48063)) (q (w 0x38c4da814b1025 0x13c40c843b102e 0x13cc27a884d103a 0xd40c8802d03e6) (w 0x2f646ab804d043e 0xc1bf881f06da 0xe0432f4053854a 0x10ec40b89b50b7e)))) (q (q (q (w 0x25f440e40558c2a 0x13c40c802d00aa 0x13410f8d57006a 0x13e0f982a517b2) (w 0x13a02ac12f159d 0xb440f83a10c72 0x18e407f89b8809f 0xa941bf8d570f92)) (q (w 0x59c29080ee80bb 0x355c01a81f31372 0xefc03b406797b2 0x19c07f83a30fda) (w 0x14c027881f00aa 0x87c018836d06fe 0x2f640168009009a 0x355c15281910076))) (q (q (w 0x204a02ac1f30006 0xb4012854b0a4e 0xd2c49340259032 0x15401c8025103a) (w 0x19c07f88e70746 0x207c029804f00ba 0x2f64018836d06fe 0xec10f8009005a)) (q (w 0xc6ab82a50322 0xd468a804d03e6 0x7cc0c8803b043e 0x2f641528d570006) (w 0x25809a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,14429929505),(12,71032878373021100350234738),(13,995415378846400626),(14,8892371093803075444918),(16,1139543211708235809),(17,14429511713),(18,968360790699630625),(19,616566985314505793359047762065),(20,127008157278374),(21,69521204589650608743833750),(25,6752269527285920596103),(29,56523960509000859153277068),(30,60452194623461913275760774),(31,1139547609688113266),(32,562982392370028573),(37,9335174018564957085810),(38,118209111113761),(40,14698537099),(43,127008023109721),(44,1121513419297931378),(45,113813211979915),(48,139104395567159),(49,581898014790096534916907139103),(50,119857236893723),(54,91277847249875045982674961),(55,6980165670),(58,8043708259925788590112),(68,9961750731850824892422),(73,113809185431598),(74,544757696257681158551547027595),(75,132505043869742),(78,990912328437940358),(79,990912328974418034),(80,129207314276466),(83,698121168120897578),(84,14161666199),(86,9187446934790850691186),(87,1540278906819895321),(97,129206508961882),(101,1139543211641249949),(105,126456119214201),(106,9335137998015349252265),(107,9150643506538129285151),(110,117571393598228069070487558),(115,8892109854235006476424),(116,73753072219680453824766066),(118,532377692914555063382530179212),(120,950359589014364275),(123,64987621918987124745617555),(129,968390482211733654),(131,8486470661086244921458),(137,11437373171306787553299),(142,626464158805286995980201558130),(143,37783175023970065347510294),(146,11437229051170372370439),(147,55616380669045303061651592),(149,113811735502881),(153,963884131992879242),(155,420),(156,47834259308566),(157,1288047087694594070),(158,50583642456090),(162,26599578134303431016497166),(163,8670947113974021800089),(164,7859263322892843270280),(166,132503030603822),(167,70730204155699231377842190),(168,1288047087694561294),(169,139100906021032),(173,1540279456911474758),(175,13872514559911175979096),(177,569517102945257196904988704902),(186,63473070155292609173970966),(193,432),(195,1085494515870302353),(196,193520221224992),(203,102814740168737),(206,62567150450249943745183770),(207,27506087995559712257204238),(208,17044175241230),(209,1058466323049701515),(210,1139547611097399503),(217,13208954253492609671238),(219,8154168030943002083464),(221,837755294745616398),(222,136903090692231),(224,13208985775939678773295),(226,196819494297673),(227,1288047087694594062),(228,1288046537603203086),(240,1558296054712582170),(241,1558296054712647706),(242,856711332602670283501880361034),(243,1540279456911376406),(244,1085496716705767610),(247,972895730905170071),(250,63779392413751),(251,837769593967050778),(252,50031738740765),(253,508956791510655001),(254,716158662482206859),(255,6937391256114866212516770131591240),(256,10470162465),(257,14905446625006609326090),(263,1540279456911474710),(264,198467486580808),(265,76473745627638676774838414),(267,222104838832168),(268,55315034689386229911437448),(269,9335174029561080242357),(277,10201727009),(281,8892371075658583056529),(285,1040453024588947570),(286,132505044115601),(287,66196141802109452939427862),(289,196819494051881),(292,9187564045424532250829),(295,113812742463633),(301,1121514519010951282),(302,75264155662188648540119154),(310,32340684347767820887670790),(311,1630361894282289163),(317,1558295504352788506),(320,851282596369686643),(321,409860003831472142),(327,3431468235513523159046),(329,136905372663977),(333,1040449725315407986),(335,131951059410991),(336,8892389092256384262289),(338,10604478497),(344,8523382168583465590898),(346,100067437764751),(349,355810211233259546),(353,963870386419859479),(354,4132304886632550826000),(357,563016481593057367),(358,9187564043225642967215),(372,17594266599438),(374,3247018813573319352342),(375,371),(376,100617327632498),(377,102816350888050),(378,75264155635162102235725938),(381,75263602214811197378969750),(385,7707625170669437038695704552898632),(386,563012631691485213),(388,34457559077345613054541847),(389,15054128499941211496480),(392,113652309244507547402813528),(402,16926990841650492131721238),(405,138550948626493),(406,1139531115805499549),(413,14631010397),(414,4427475311459307946008),(415,12618117938602933084182),(416,9335151492319476555933),(429,18136064257743956060880902),(430,1558357079889764378),(431,11437526309087280939033),(434,9335156003616356540603),(449,5131994377749018893908951772061841),(450,563012083009683516),(453,981886983817388059),(461,220457719136328),(467,26297235985448724523532298),(473,1139531116342124698),(474,7637663695530825400353),(477,5866771764703640297614),(478,12618117929805699014681),(482,10589363421503380185110),(483,86441553765684210439544854),(486,10552321279929815875606),(492,777500097263769103972054827067),(494,932323194030407702),(497,12765664863547799822362),(499,9187577548526832779416),(500,48384350765078),(502,8154442781860782784658),(505,27506272503543844001349638),(506,1414163272303001611),(508,32039412254177976394006534),(509,563016481592795165),(517,127007485706326),(520,563016481593032760),(523,932353976664580118),(525,24294285389),(528,30790016974870),(533,66528238829624),(542,104579720988273670095331359),(544,9187564034427402395801),(545,113812741644303),(550,224307956056143),(553,1630433364417142831),(556,15772475506),(571,34457559077345613054541842),(572,846853145309220565352855535686),(576,120410819158130),(577,120410953375858),(579,118211661160562),(580,120410684416114),(583,963886882650996851),(585,213311497658440),(589,129206509101195),(592,1139547611097047154),(601,416),(603,73752592536779443454320793),(606,1062178850905948235338357096462),(607,113810124972103),(608,424),(609,517946396431958042),(610,17594266632214),(611,12766200861180743499802),(613,100065759387671),(630,17833574512392270791196678),(636,75263048690874751508447377),(637,8670960626972396986483),(639,7248633898),(643,5755866086190589894703),(644,126035128894303908177338399),(646,7785570386),(647,114859537981668596111482906),(648,6145825153060858341837383464468486),(649,63779392602162),(660,15089648338520537948170),(661,563013732679770189),(662,4888632708068129704853648545235079),(667,37480131907821365445066780),(668,11437499272096353927190),(673,9298244509318241706126),(675,1612420623430000710),(678,626472919716927443170583044121),(680,68727262109756),(681,12618090910408166268998),(682,1531950),(684,6936839127603273488371326264623110),(685,27506309415046388587438106),(686,10551947470165694996494),(687,463918595677020207),(688,26599578080272879938953242),(689,355810211233259542),(694,28455182449),(698,8671010167668145250461),(700,10551893420373029634070),(703,626472924366146531821647741042),(705,6368825186185023938097789209231366),(710,1139547609016713330),(717,9335174026259458236530),(719,58828838625327),(720,16912711773),(721,626472924366146531271154008233),(722,128655343083563),(723,1121523315372531878),(724,1630362445917151279),(729,8486470661086043594866),(731,68727060914218),(732,120960977133715),(741,940872213068901052624216424520),(747,1058458625931321514),(749,1121523315238363340),(750,1121528812594897041),(751,1121528813870309583),(753,9335174029561348718773),(754,481918149437308975),(759,7261850416460390540085379914391594),(760,1657386792527921200),(763,13356528204431072518218),(766,767549120744280908782603853851),(767,76473708761182572748939379),(770,8892118860334011392033),(772,16443400306),(773,1032495794575179479632694444058),(776,134154512908402),(780,122115158916690871899750440),(784,36272091640008665385730100),(786,139104933027954),(787,136905641074802),(788,136905640812658),(789,139104664330354),(790,139104664068210),(792,1292601818639695904),(794,75264524660118867374694514),(795,97318524297328),(797,409845160357371918),(800,1693419988130267224),(801,1693419988130267192),(802,1693419988130136120),(803,1693419987324829752),(804,1917043),(805,75264635318065312367788238),(806,9187564043225642893426),(812,428),(814,1711436585663037532),(816,1711436585662906428),(817,1711436585126035516),(818,9335174030110903165042),(819,1139544860908806312),(820,8523382168580378509426),(821,8523382164185217736858),(823,10551947481160811274251),(824,626470506182407361891413753970),(827,616528899539132577154924429334),(828,26391433527334),(830,563013732679901276),(831,12765561280205808680975),(832,7181254698),(833,1067473522573025395),(834,927837191353401366),(835,213856219643910),(836,31133049944347491539558414),(837,216055242899462),(838,218254266155014),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(845,9334899244551123501081),(846,3514655),(847,3547451),(848,413),(851,224306345467983),(852,842271545871089778),(853,34456525915544701768908806),(854,1139543212648267893),(856,6826056503580221866120),(857,9298280537014675341427),(858,6174736416),(859,1121530462063755417),(860,3394610784961363705887),(864,216057524879400),(865,218256548134952),(866,216059672625224),(867,213310893555784),(868,3187015),(869,512550096525354522710328467478),(876,463901001410535438),(877,3547439),(878,18136064199188913963900942),(879,168778524885032),(880,3357573164031870754841),(882,1697887849535553558),(884,3547447),(885,1139547610761887858),(886,1085494517279613073),(887,66498926925102680015872140),(888,427444833521999235499864098696168592367630),(889,544759813427198308464242081834),(891,1139547609687883890),(892,1693419988129865753),(893,10551929453568162258970),(895,3099395317538511470598),(896,222656742391880),(897,6107537434),(898,68725584363552),(899,396364600662482975),(900,224306009833544),(901,9335169523761758765171),(904,8043753311868605218931),(905,9187564043225643262066),(906,931039717331005828323848421448),(907,3481935),(908,3514703),(909,481935743771099215),(910,3187027),(911,3383639),(912,931043344219167655751412547668),(913,463918595677175822),(915,3514711),(916,4612104892778641981480),(917,968390481808662663),(918,309521584070553929409513275418),(919,106394622792125097779626016),(920,3514715),(922,1040449725516931207),(923,11585118278274758623261),(925,76171514199764863985320051),(926,8523377665534265466995),(927,3514721),(928,986407080079966322),(929,9335174018015335997554),(930,777500097263769101223275757627),(931,136353804386393),(932,3449191),(933,3481959),(934,8855274924974552252467),(940,50033617788953),(942,8117553798412569755763),(943,127008090284239),(946,136904768463029),(947,1085464275340427320),(948,3449203),(950,35063091916325800731099158),(951,9187523502580377649304),(953,8670956116770867437683),(955,131957167710350),(957,3449209),(958,4612095893826194112543),(960,36573880323514957748928556),(961,26296202859679909463449626),(963,517946946456313882),(964,10552501410720838311962),(966,127007485706375),(969,66527433523256),(970,213312839852123),(971,990912325082046578),(972,1085497266461556937),(973,119859249930267),(974,9335038901779036323954),(975,136354878382214),(977,7626493056676983223126425174900808),(978,409860003831472150),(979,10551893420373096783894),(981,1499182),(982,126458200178759),(987,3837386668333131415574),(988,8043600154838469697559),(989,129206508986507),(991,48384350666774),(992,2454396891008091227285190986686487),(993,91277847448039477437923375),(995,9298280537015010918515),(997,9335174009766783688818),(998,1884275),(999,138553096110173),(1000,2914833287466285522969),(1001,7896044219949998620695),(1003,1058466322848145553),(1007,132506923385005),(1008,1396198901371297830),(1009,1139547609352282265),(1012,1040451924674601102),(1015,131955221250102),(1021,8043748798918967836787),(1024,963872585039945786),(1026,463919145969901590),(1037,1121515066619011186),(1042,986399382491603083),(1043,1302574),(1046,986407080079450226),(1047,8670956121173276180594),(1049,995414829023428760),(1050,104576031409769848825667615),(1051,121509928083654),(1053,1139547610761625714),(1055,11142090152090762821673),(1056,1139547610493157490),(1057,1053963273782313099),(1058,10551947470165694996502),(1059,1121511768487010418),(1060,113813010899089),(1061,986406526230118514),(1062,119311441690777),(1064,13872496542763753201751),(1065,2892063),(1066,1058466873409683663),(1067,990912328639283339),(1069,37783396502006285545832488),(1071,224306345467980),(1073,13893189703),(1074,127008023109834),(1075,9187577558973267247304),(1077,66526627758105),(1078,129206509478030),(1079,3547423),(1080,8523328116583991533599),(1081,11142297321521979711530),(1082,136905372786861),(1083,12322780866295170981919),(1084,9335174000970690699378),(1085,113812742332561),(1086,1179761),(1087,990912327095312498),(1088,10551929453568162258958),(1089,11142315338119512449038),(1090,14020088505352482938909),(1091,1751943688910684175),(1092,9335169526510470668403),(1093,463901001343385614),(1094,968391028141899890),(1095,127008023109647),(1096,139104396075240),(1097,5866771763054372855950),(1098,1121523864993988761),(1099,8634067138824910782578),(1100,851248505401106459),(1103,9335174026808475754610),(1104,69823546729544850863652978),(1105,8117283551094550700171),(1107,121510599188622),(1108,481917599077490714),(1109,76171514199764863649734771),(1111,28723617905),(1112,517964540790104090),(1113,17833685210871661313736710),(1114,120407194820742),(1115,1058466322848006215),(1116,3449175),(1117,104579721240502737086144538),(1118,1139547610493419634),(1119,1040449724912812182),(1120,3357699280217754394630),(1121,139103053766856),(1122,1117010367546597430),(1124,3416445),(1125,284757040001736913736574427158),(1126,8892371093803612315830),(1127,9335174030111171772494),(1128,1585333595462623264),(1129,8080367507011749019670),(1130,3416411),(1131,127008023109774),(1132,118211393167502),(1133,9187564043223428407410),(1134,42041298039091981039655947453574930446),(1135,8634116677871190270156),(1136,139104395829424),(1137,65289410557456870878118033),(1138,2941271),(1140,13872496541113814548536),(1143,13208413754460270542886),(1145,27506309379004395885420567),(1147,16174620839),(1148,12618554848791562485782),(1149,4462669911486872350414054800588938),(1150,1558314196654440474),(1151,139104396075177),(1153,94905289007684416478355482),(1154,120410080493651),(1155,9298280537012527595635),(1156,118211392684167),(1157,1288114707726852110),(1158,8523287566047618203704),(1161,118208171532426),(1163,1292599619683541024),(1165,1612345296145539119),(1167,11142315338119445266446),(1168,37782916774041237999403034),(1169,8671010166567827783815),(1170,129207314800782),(1172,1139544862318485724),(1173,1139531116342493384),(1176,1139531116543623282),(1178,14020088509751536082989),(1179,139104060407989),(1181,3416427),(1182,127007486189710),(1184,132506990731465),(1185,391843406298734606),(1186,186372858675272),(1187,1058466323049865370),(1188,7637668203529170501777),(1189,990912328102043782),(1191,8080637785666051260531),(1193,972895730905194646),(1195,1139547609687761010),(1196,1117025214578606280),(1197,93696215596118192817561625),(1198,1058466323519627468),(1201,118211594494102),(1203,120410617782426),(1204,1040445324047564938),(1205,1139543212648243404),(1206,9335174016363585175666),(1207,1139531664151781490),(1208,1302582),(1209,8117553800061971415155),(1210,1139547609419292786),(1211,1139539913039519898),(1212,129207314800838),(1214,136905573990569),(1215,284752505349182113926925770781),(1216,1053962173465329862),(1217,1135039612953886923),(1218,12765664862997775466522),(1219,1139547609688113333),(1220,3800385095994014294027),(1222,76171514199764863985188979),(1223,481918149437284378),(1224,8634067138824709456076),(1225,132503030800430),(1226,6936863890030947339794800969859078),(1229,517946396499173398),(1230,1630371792169033802),(1232,111611974221965),(1233,136905372786864),(1234,27506272503542194532073478),(1235,1121528814138876109),(1239,1040449725517127830),(1246,9335151511563212128460),(1247,18943669410329915171187442776304508942),(1248,7748434218219788238904),(1249,14831779872),(1250,1540278906014588953),(1251,136354006147224),(1252,118761685926023),(1253,9335110967620351402099),(1254,1842020078430904330),(1257,1035945575932575944),(1258,123623216985036756824997898),(1260,36272091640024608841203764),(1261,1121530463808970968),(1264,103371717906723774963310614),(1265,1058472370632253645),(1266,63774047033422727061168142),(1268,74961333870937287085711431),(1269,9335110967620082966728),(1270,1139531116678127770),(1271,9335174030109829619916),(1272,1121530461929537689),(1276,11437373169657520209951),(1277,225331384349017657608155389958),(1278,136351656902713),(1279,136905372827879),(1280,13892698187),(1282,113812943544455),(1283,9187564034978299166872),(1285,9298280541963685781725),(1287,1139531665762771132),(1288,76473450461721297264427152),(1290,12765561280206010277919),(1291,27808651527885493341773846),(1292,986406530055225478),(1295,9335038905074752634913),(1297,2214846489),(1301,203426093752402),(1303,129207382008015),(1306,76473745650166570851860680),(1307,9335174027361318961352),(1308,8117414156033902870561),(1310,1139543212648267957),(1314,12765628834750780792858),(1317,139103053611165),(1318,9335137998565105172637),(1320,64986551913254707258335368),(1325,64987289796530653948436616),(1332,1058466873409249419),(1333,1139514621117661341),(1337,8892371093253520957623),(1338,1085495068377948360),(1340,12618036865563303231567),(1343,9335137998014275797193),(1346,968358042658750598),(1347,118207768879242),(1348,63475173277808086433841299),(1352,1135039612953878729),(1353,118761684885527),(1357,121510733349021),(1359,1139547611097555175),(1360,1139544862318362829),(1363,132506923630797),(1364,1121528814004502732),(1365,136903762043084),(1367,136903761952921),(1380,1139539913106366621),(1383,65288746528717261354746001),(1384,13209008299988686266406),(1388,139100905865373),(1393,130306826453197),(1397,1040445326933483655),(1400,129206509478086),(1401,124829228345221518832894039),(1405,1040451924875927757),(1412,1139547611365736648),(1417,1058466322848276625),(1418,127007486197961),(1419,1058472920723677391),(1423,13893156879),(1426,129207314800711),(1431,9298280541963685626060),(1435,86441553801713007995387935),(1436,1117020815256895700),(1441,129207314800733),(1446,1121523315305160857),(1447,132506990272655),(1448,1121530463137489065),(1450,12618090910408166268950),(1453,9335137988668561154249),(1469,1842004685268148230),(1470,1824007878944710662),(1473,1085497268340605103),(1474,120960977551507),(1479,1040448076048335047),(1481,10200817695),(1482,1884267),(1484,1139531116342476954),(1485,118209782145162),(1489,130306021105806),(1491,127007485845639),(1494,196825936879654),(1495,1040449725651321031),(1496,203423812050994),(1499,11437499272096421175334),(1500,1630416874091929642),(1501,128107534688406),(1502,1139531115805270173),(1505,11585118260682304167978),(1506,1040450824827379878),(1507,1049465171377447046),(1509,136905372827849),(1510,1687665),(1512,1966159),(1513,12617969311018801094687),(1514,7563957791726800871560),(1515,1966286),(1516,10604380193),(1517,131955221053470),(1521,113260301246479),(1523,113262180835386),(1525,1687569),(1526,1687696),(1529,1966224),(1531,6494015110253986848910),(1532,13577348635934797389872),(1534,1121528813870096557),(1537,136905372410025),(1539,1139544862318485692),(1541,990912328639144093),(1544,1121524415823773900),(1547,136905372278929),(1553,119311374590104),(1554,1630441611157397546),(1556,10469253151),(1560,1630361895087759402),(1562,128103306305670),(1566,132506654679185),(1567,11437499272096421175318),(1574,9150422813659686715424),(1578,100949106358957323512569887),(1579,11437373169657520111647),(1585,9187564045425672904857),(1587,13356005721448724783151),(1589,9187577554024525390034),(1592,11142887295272188502030),(1595,15089702393262884872232),(1596,1842038771873669164),(1598,129207314800655),(1604,127007485730951),(1607,1058466873409659027),(1608,1751932692720738310),(1609,1121530463808970936),(1611,1139539912234213546),(1612,1085496716705767594),(1613,1085496717511073962),(1614,136905372786797),(1617,1751930493697449994),(1618,132505983983792),(1619,1058466322848104531),(1620,11437526291494759424041),(1624,1823983689688825871),(1626,132506990272657),(1636,1121523314298642585),(1641,138553095553056),(1643,15827698258649094021146),(1645,13208332675371715977263),(1646,1121528813869981841),(1650,1121515066619011189),(1651,1139547609419391129),(1654,1085466478122467473),(1655,132503232192657),(1656,12618469225971206258775),(1660,9335137998015349203089),(1661,12765709898993511907343),(1663,1121528813870317752),(1664,1121498023584923801),(1688,131955221282874),(1689,1121530463137374361),(1690,75263491412736369298186390),(1691,13651108578535833821239),(1694,1139547611097522381),(1695,72846414748459278966317232),(1700,9150553451042148909206),(1701,3874072990348069928984),(1707,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c01a86b114a1 0x94005818d0076 0x355c001802303e6 0x960268bd9054a) (w 0xe8c10f82eb01ed 0x48c07a88e3006a 0x2c4268a5b031a 0x134012805f00d6)) (q (w 0x7cc6ab82a517b2 0xc1c680030046 0x104c2c48aa68007 0x173413f85bd0af6) (w 0x8e3f3822900c2 0x1d2409a8bad09a5 0x8c5eb4025826e 0x205c01284d719a6))) (q (q (w 0x8a409b8b950e92 0xe4400185770fda 0x24241c987e7071a 0x82409a81f10316) (w 0x131a011c00b0122 0x1cc43fd84d508b2 0x4d440a86590792 0x7c40b4818b0046)) (q (w 0x4d404889090412 0x174c37540238016 0x1ac21481cc804b 0x17e42fd8bbb0746) (w 0x2643e685b2805b 0x2f5a018c1311126 0xd609888930132 0x294440e886b0f65)))) (q (q (q (w 0x1484525830d131a 0x22fc0e681cb043e 0xad405f82d305a2 0x39401a802d0182) (w 0xe44001848708fe 0x4c444981850412 0x72a01ac0230062 0xb40358cef060e)) (q (w 0x1774676402d8206 0x3e407d8d491346 0x3a42fd403981ea 0x73c0e68281017e) (w 0x3cc01684ab095a 0xe341c882090072 0x4c426881851126 0x264018803517ae))) (q (q (w 0x8e01181311126 0x1dba016c0ed0079 0x32461a865704b2 0x14844cd8c4c8063) (w 0x4a44fe81050006 0x25c401181fd0722 0x12a404a4035871a 0xfb201cc2091146)) (q (w 0xe425280350906 0x7f409480090152 0x14104802d0046 0x7f4094805f0116) (w 0x132401640098046 0x17c04580050412 0x22016c1fd0252 0x141c882090062))))) (q (q (q (q (w 0x7f4094805f0116 0x198a002c023005a 0x17c410b85690516 0x187422d885b0e02) (w 0xcdc19a864108be 0x1e4c46487630ef2 0x2626f84b30d42 0x8e2628a930279)) (q (w 0xb63d2844b0f81 0x11a430d84d90ed9 0xd61e881e68063 0x234a01cc0110651) (w 0x2045bd403b82d2 0x1360bc84c4807b 0x1f9a027c245107d 0x166446140538592))) (q (q (w 0x17601f88bd00ab 0x19e3cd88b11025 0x205203bc0d70fa9 0xfca045c80f100a) (w 0x214c0c4408d838a 0x4c14786b48123 0x83c26282e90086 0x4e3df86590e4e)) (q (w 0x256401811f1019 0x2ae2368527142d 0xf440ff86c90925 0x196435a87270aa6) (w 0x113c4a28478817f 0x1ad445c841d0a5e 0x12ac37740c1826e 0x1a42ee8bfd0e26)))) (q (q (q (w 0x206431b89a280d3 0x31e34986ce818b 0x1a2c03d817b0341 0xca419b822d0d9a) (w 0x60c37482e3187e 0x34645c88f88193 0x217a06bc1190a71 0x2fc4658703139a)) (q (w 0x149c48b8b3681c7 0x3a62c5800881cb 0xbc4090818f1511 0x4643f640eb8912) (w 0x204c19d867e81db 0x196446a869d038e 0xe2c0eb82a50966 0xe3c15d87e681df))) (q (q (w 0x3de2e68a4c81e7 0x3e60658937043d 0x22c44b5873d1021 0x3e429085451496) (w 0x1f0206ac5cd01aa 0x202c3f580fb889e 0x159447941018896 0x1f043f6411f8ff2)) (q (w 0x112c33f811f089e 0x131432c869d038e 0xe3c25988d50f36 0xb2c40f41239026) (w 0x5fc41a881701aa 0x204c3fe881d08da 0x3bc09180031022 0xaea06ac4b311aa)))))) (q (q (q (q (q (w 0x354091c7e70f36 0x1434356881e81ab 0x20d429088170596 0x1ff440e846d142a) (w 0x235406a80031022 0x37206ac8130966 0x19bc3fa86c707e2 0x113c01686590d3a)) (q (w 0x112c33f811f0a46 0x1a740e38081098a 0x1e6c26281010cb2 0x116425988d5071e) (w 0x17da06ec12301aa 0x87c1f8859705a6 0x11644b780cb102e 0x12cc49d8bd90042))) (q (q (w 0x33ec0d0410183ae 0x23540bf87ed0232 0xe3c00188110966 0x23f4460813c823f) (w 0x204425988d50a4e 0x1f9c1e381170006 0x1a74080881f023e 0x20443fe817f0cb2)) (q (w 0x35407780dd0006 0x37640780d59026 0x235c4088a011309 0x12cc14188d500e2) (w 0x4063fe80ef82fe 0x15c408411f81ba 0x48e678843e80af 0x4be065896f043d)))) (q (q (q (w 0xb94098ccb10dc5 0x50e33888cc826b 0x765258b5b0039 0x4d20a5c8371301) (w 0xa0c3d282ff01b6 0x116440b88a9131e 0x47c18c838f0fce 0x34fa0aac7fd02fe)) (q (w 0xf0c22c8447056e 0x111c2ec8b4e82af 0x137c2b041599302 0x1fb440e8159074a) (w 0xe540ab881108b2 0x3743fe817f02aa 0x1eca0abc11f03ae 0x2a144d7410b8216))) (q (q (w 0x1c4052819f08ca 0x111c4e3840107d6 0xf0c3af88df10ca 0x37408f84590ffa) (w 0x207c072881c814b 0x55440881570fda 0x75c1ca80a50ffa 0x3e2052c81302aa)) (q (w 0x2f447d40dd8b9a 0x4841c1836d0432 0x6741da808f131e 0x8406e84df102e) (w 0x32240f98c3d1aae 0x2044236838f0fce 0x2f640e87fd0006 0x1914320850f1a95))))) (q (q (q (q (w 0x1de43c282df0d3e 0xf8c579872d0e66 0x11b4511852709be 0x207c30a80031022) (w 0x1e6c3fe881d017a 0xc640eb8bd91026 0x29406a880f1852 0x30f4010812e817b)) (q (w 0x3e61ae844481cb 0x1a7c39886f100e2 0x205c0c186590db6 0x1ff40728459103e) (w 0xe3c3f380bd0f36 0x204c2bb83191852 0x29440781d717b2 0x2c7c0d040bd81aa))) (q (q (w 0x5fc26f80e590e2 0x1fb408c87fd103a 0x2044409880f017a 0x29606a80a50006) (w 0xb601684e911e5 0x1e446b80e31021 0xa0c1c787e700e2 0x2f60bf84310aee)) (q (w 0x137c06ac75f1021 0xb43f640e389ae 0x204c40787a501e6 0x102a016c7fd0f36) (w 0xa0c3d280710232 0x404016411f8fda 0x137c091402d9026 0xfac0018811103a)))) (q (q (q (w 0x19643938731130a 0xb400188110f36 0x29440c8bcd1026 0x2945eb402d903a) (w 0x205c44789be8203 0x1eac18c857708b2 0x1a1c3ca86b88247 0x1e9403f80790222)) (q (w 0x1eac09188110506 0x20643fe8813005a 0x40408f8101014a 0x2c7a052c8130ffa) (w 0x464072411190e2 0xb422c411f8fda 0x83c23781348247 0x22a44c781dd05fe))) (q (q (w 0x15dc18c87ab0de2 0x1a7c36d80031022 0x47c32c87270306 0x204440b881309be) (w 0x207408081230006 0xb4052879b0ffa 0x29634986d0805b 0x2dec353410184e2)) (q (w 0xba417684c50102 0x48e4618a2e823f 0x172a031c46500c5 0x1ad440f84e70c2a) (w 0x147422785210a82 0x6ec35081690f0a 0x16ac0eb8be30576 0x2e0a097c80f103a))))))) (q (q (q (q (q (q (w 0x119428941558b9a 0x2a6c27983bf099e 0x207c30a80410f8a 0x1ff43f682e302aa) (w 0x55e2e6870a82ab 0x29a464d872b0015 0x10437987c504c2 0x11ec0ab881f0c2a)) (q (w 0xb40aa8b850a2e 0x1ff43f682e3103a 0x137c08c801282ab 0x1dc0aa80139022) (w 0x4bc3f387ab0fda 0x17a440e802d03ae 0x185c234850c825f 0x2dec3878709076e))) (q (q (w 0x1c642278877002e 0xaec2b1844b0cb2 0x28642684017901e 0x4c4268a870a5a) (w 0x5c3d587ed00ee 0x4bc1f58403081e 0x1ff4016857703ae 0x14bc1d34013903a)) (q (w 0x1ad4060817b02ee 0x5e40782bb0896 0x4e5eb801308b1 0x4cc26f89c3191d) (w 0x14440e8b171022 0x1582097c02d0026 0x46411f816910c6 0x1fb458b881109be)))) (q (q (q (w 0x4c204881d025e 0x136c1d34013805a 0x146c2328139041e 0x15e40b4817b02ee) (w 0x4be32c87270d3a 0x1d74054802f0291 0x2c5454d8855013a 0x11a410741498812)) (q (w 0x1e1439385cb020a 0x87c35086590432 0x185426f84550466 0x1a843c285ca82ab) (w 0xb8c01881578c2a 0x39c0aa87ed0232 0xf3c01b881f1032 0x148454d854108aa))) (q (q (w 0x75c5ec8d5703e6 0xc640780031022 0xe5c1cc853302ad 0x25cc1f584bc82ab) (w 0xe8c07f81610a1a 0x39c10f40ff8cb2 0x76407f80370432 0xccc0aa812f020a)) (q (w 0x37440f86150822 0x7cc3d5823317c6 0x204426f8bd91aae 0xa9401884fb101e) (w 0x16ac3fe881d03ae 0x17a40098003005a 0x32c67c821e81bb 0x4bc06440ff947a))))) (q (q (q (q (w 0x144c0aa83ad08e2 0xb8c08c84df0e0e 0x1fb407f881f0c2a 0x20442bb85e901ba) (w 0xc44078bd90006 0x1ff440e81d7054a 0x2f5c01685ab0026 0xc0f9802d0292)) (q (w 0x4c5ec8d57054a 0x47a009c45903ae 0x31c11740318232 0x561208015018f) (w 0x3264ea885f0615 0x5dc4418015123d 0x3cc5f1856302f6 0x15dc0eb83190f56))) (q (q (w 0x560c186db101e 0x113c38484e70615 0x2bec42640dd8896 0xe9403889e481ff) (w 0x14fc21f84450a32 0x4c324411f87fa 0x225c4f488dc825f 0x29cc3f388c3010a)) (q (w 0x26ba0a4c483071e 0x55602884831736 0x13142908169013d 0x135c4d781050d6a) (w 0x1bfa0abc75f0906 0x5b408b844f0a62 0x158c35a844b02d6 0x210c00540f381e6)))) (q (q (q (w 0x2443d341598f2e 0x258c450810509ae 0x148454d853b0a7e 0x246241873502b2) (w 0x16ba0acc8c31321 0x13120aec2670b8a 0x3ac005403b8076 0x586240874481d7)) (q (w 0x4640b2c4df0075 0xcac36e87c482cf 0xb409781490122 0x4c40b87fd04d6) (w 0x1eac0eb8be3101e 0x1d4424e87148123 0x45c3bc8c910a6e 0xaec22780170d6a))) (q (q (w 0x3cc17686a10896 0x17a4048881109be 0x4bc01685010aee 0x1eac407881d0ffa) (w 0xeb4063401797ae 0x15e40f3817b02ee 0xa2c17f80008123 0x2440ec898f1152)) (q (w 0x1b6c15482ad0482 0x19640c1869d0e4e 0x5c001881109be 0x15dc0eb880f17c6) (w 0x9ac18c881d025e 0x4c40b87fd0f56 0x63c15288d08003 0xfac5c2851f0a42)))))) (q (q (q (q (q (w 0x122432c86810e7e 0x1440aa81331022 0x4bc3d5826b0002 0x20743fe81d7005a) (w 0x562000c013102e 0xe5416786ed11c2 0xba401e84c4802f 0x4540878694807b)) (q (w 0x5c5e8403d807a 0x9bc01e80dd103e 0x1ff424184570f42 0x12cc49d87ed102e) (w 0x1a8439c880f03ae 0x137c08c82ec802f 0x203c3f680171022 0x2461ab8328802f))) (q (q (w 0x161c25e86810442 0x2a6c2ca8433086e 0x2f4c08c81370d32 0x1c1c1d286590e4e) (w 0x18140b483cc818f 0x1ff406387970a36 0xa9434e880f102e 0x2f4c232811917b2)) (q (w 0x137c32c87270fda 0x400b80031022 0xb4009812f03ae 0x5e4078bd1103a) (w 0x55c063c1671021 0x4ce316861081e7 0x51400580710f19 0x51602884650912)))) (q (q (q (w 0x1fb440e812f01e5 0x3ce01680170002 0x10fc3f383eb0b3d 0x3920a4c817047a) (w 0x4640168a1f02d2 0x19643938bd308ca 0x2074001881109be 0x400b80f30fda)) (q (w 0x1ca432e402d83ae 0x241e8863f126a 0x2064016881f0b82 0x5d419b83350292) (w 0x1e143938bd308ca 0x1a8432c88710e0e 0x4c40b87fd025e 0x137c0eb8bd9002e))) (q (q (w 0xc4088119103a 0x600087ed01e6 0xba2004c09b0fd1 0x43e640178222) (w 0x139c27485ca805b 0x1a843c285270e0a 0x1c414188128137 0xe94072c44712f2)) (q (w 0x4dc3a4881d0a8e 0xf542e540f3901e 0x182449441118312 0x52646c83a2825f) (w 0x25620aaca7f12b1 0x5662e6889107be 0x120c0aac5cd02a9 0x5ae65a87e682cf))))) (q (q (q (q (w 0x20420b6c119067d 0x2342076c16701da 0x3434a41679686 0x8a006c0d301ba) (w 0x8e293870509ae 0x10242e687990245 0x48e2fe86fa81a7 0x60642689530745)) (q (w 0x31f44404185911a 0x1d45f1816a831b 0x1734141815901ca 0x43fe81d7103e) (w 0x13a418440e59026 0x1c14381813d0c3a 0x149c3d2877d0136 0x56629386ca8137))) (q (q (w 0x1e6c409809b0ff9 0x207407285e90b56 0x1154079409b805a 0x404d88190ffa) (w 0x4ba04dc0010ae2 0x1fb2072c3b30a82 0x207c06e800d007a 0x5ec0bb87c501ca)) (q (w 0x1ce43fe816902de 0x37440f400d8d42 0xe3c3f680ed007a 0xaec0e387e700f6) (w 0x1ce434e800d098a 0x20743fe86a10cb2 0x203c04d802d0002 0x284492400d97ae)))) (q (q (q (w 0x26c016800d007b 0x340008570801b 0x201427189a4801b 0x1c8c0ee808100f6) (w 0xb6001881104f6 0x1d2440281170119 0x1ee0018811026e 0xb2040cb130fcd)) (q (w 0x137c2258a7900f6 0x1cc439380031022 0x4ac3cf402d8cb2 0x1f9c31b85fa80f7) (w 0x16242c580791032 0x149c29287a30ab2 0xea41d884671176 0x1c1c5e98071074a))) (q (q (w 0x1fb408c80d10342 0x1cc4016880f00f6 0x196409b87790e4e 0x2054409879b0d42) (w 0x137c0eb8bd90002 0x340018811103a 0x12bc59c825e805b 0xb4c1a18231159e)) (q (w 0x39c10c821f0066 0x1fb43cf8bd7005e 0x7cc4028707020a 0x75c5ec8d57102a) (w 0x203c408881d09be 0x87a019c0030f5a 0x1504065896f11fe 0x401982a4811b)))))))) (q (q (q (q (q (q (q (w 0x1f9a019c00d03ae 0x8a448f409b849e 0x111c40b87e700e2 0x1b6c1d28979049e) (w 0x20543fe81830e0e 0x207426f81d717b2 0x1fb401680031022 0x4006803300f6)) (q (w 0x23dc15982d48003 0x472006c8751346 0x34129802914ea 0x22f443a89a31a7a) (w 0x1932014c5931082 0xd24329402d8526 0x6c02540338c52 0x173c2ce80ac8097))) (q (q (w 0x134203dc5f90bf6 0x2aac01f40cb85f6 0xb3c03d403f804a 0x12c011882880f7) (w 0x2634278873a8097 0x22ac2018aaa81cb 0x396072851b0a3a 0x27fa073c9830a2d)) (q (w 0x29cc05680ed95c6 0x13c445040f38906 0x324a08bc39d073e 0xb43048c23068e) (w 0x282c07388970746 0x2a4422c85930cca 0x192a073c4590cca 0x47624186250e86)))) (q (q (q (w 0x4ae2c988910c91 0x31ac27889eb1555 0x180c303861308ca 0x215c005412f8c92) (w 0x13444e484b10b72 0x1aca0b5c47b18d6 0xbd20b5c16b1822 0x45e08b848301da)) (q (w 0x2eba0c8c4d70059 0x64e26884d308f6 0x15743d84199909a 0x235c27a80710f72) (w 0x46408488110ebe 0x67631389f08337 0x24320cfc4df002d 0x2bc42ed41a78442))) (q (q (w 0x22ac42a41a98786 0x2c54124898d12ba 0x29a0d5c409162e 0x11c4180894709da) (w 0x180c113822308ca 0x1a643b480d70c0e 0x46417181370842 0x6b623289c081af)) (q (w 0x5d20dac3eb1339 0xafc45941b988ca 0x8c40841bb8582 0x2220e1c77d037f) (w 0x402044c68d0d4a 0x130c0878045050e 0x1ed2022c00f0f0e 0x522025c8210096))))) (q (q (q (q (w 0x244445410190da 0x204408c81db0452 0x3a440840918006 0x4d40e340e98006) (w 0x131434e80db05fe 0x4d632c88a9131e 0x251a0a4c4970d69 0xbf4355406380c6)) (q (w 0x8a403f8329064e 0xb0436f41c58086 0x222c36c82e7050a 0x80a06fc1db01be) (w 0x1b6402482850d26 0x43c08a81df1116 0x21340f781808397 0x5420c0c3a30772))) (q (q (w 0x21bc374813b038a 0x21c34586a28277 0x11c3404087801e 0x10c4190891f010e) (w 0x9ac05981830db6 0x2e4445404785c2 0x234402b40878f86 0x2e632c873f0d6a)) (q (w 0x2312043c26b010d 0xb635a84d7005a 0x1cba053c261014d 0xac409489910a42) (w 0x71624185710cd2 0x16fc1f589411255 0x120c2b885a90d02 0x736259893b04d6)))) (q (q (q (w 0x137c06084330d01 0x27458a88c28183 0x74e29a888483a3 0x28bc3e741d98b82) (w 0x196439f81890a42 0xb8c30a86028313 0x776151823683b7 0x9fa0f3c2750fcd)) (q (w 0xa8c16a41ed8546 0x7f6151839483df 0x2c20ffc2b90fcd 0x21243f340b18546) (w 0x8261518a108407 0x1f9a10cc2a30d09 0xa8c015421d8dda 0x89616687e68057))) (q (q (w 0x1f9a116ccdd0fcd 0x2bac3f340c5818a 0x2600487e6845f 0x204203dc07b0fcd) (w 0x8a403742318006 0x2ec05b82aa80df 0x8d6592891a816f 0x2f1a11bc0b70409)) (q (w 0x19da00fc0cf003e 0x2ec442a423988da 0x16645848654847b 0x22a40d885e4847f) (w 0x9061f586808363 0x1162036c0bb00d9 0x138406a40bb9a6e 0xe940d340d589ae)))))) (q (q (q (q (q (w 0x92e00087d4834f 0x21ec11483a511dd 0x1d2423187a1104e 0x92c40a8819026e) (w 0x92a127cbd7103a 0x1d245684251904e 0x94440a8229026e 0x12fc3d04253849e)) (q (w 0x8a423182558afa 0x15b42c5874b104e 0x92c40a8819103e 0x207a12bcbd704a6) (w 0x207212cc81901d2 0x62c417425784ae 0x1ecc2758cd30312 0xc9c0f48105030a))) (q (q (w 0x1da40c186e903b6 0x8a43fe881f026e 0x4a40f481848313 0x61618c818913fa) (w 0x204426f816719a5 0x1ce441387cd030a 0x205412b824b0d42 0x163c63b418584a6)) (q (w 0xebc007857d1116 0xc9c06d82db0d2a 0x1d240c186e90646 0x3e4c48229026e) (w 0xd6404182e10d29 0x31e413183711116 0x3741288989001e 0x1a840c187390d3e)))) (q (q (q (w 0x205440f8185101e 0x222a007c2530ffa 0x5a41ab81f100e2 0x1af422e82048107) (w 0xdc41b987810d82 0x41408d808306b6 0xc8c2c7861d0c3e 0x7cc3c9842b064e)) (q (w 0x1ba44ad822909be 0x95206dc2310306 0x204c2a880b70c7e 0x1b6c11487cd007a) (w 0x205409b87490306 0x1b0435e8236816f 0x60c36d837106e6 0x2dc66d880e830b))) (q (q (w 0x36c19b8335030a 0x4dc374874912b6 0x207c41382290306 0x92c00087fd102a) (w 0x2074007823104a6 0x1ecc27a857e801f 0x2cdc37081051022 0x1f3401e8813108a)) (q (w 0x3c0c1886f0ffa 0x31f43cd40b797ae 0x1f5206dc6fb1102 0x206c4b640b7816e) (w 0x2abc3e68185913e 0x2f34007809310da 0x2dc5ec8b93054a 0x6a05bc7d51032))))) (q (q (q (q (w 0x9200dc03f023a 0x960c28aaf0a8a 0x1f5205bc827016d 0xc640fe40db81b6) (w 0x21ec5f9411d816e 0x1d2440a891b074a 0x2de05b811d026e 0x47640a855f101d)) (q (w 0x1eca05bc0b717ad 0x135c55783330a9a 0x61611888bd1082 0x30a0c4c8270fa9) (w 0x30e17487a500e2 0x36c409879b037d 0x60c43787d5007a 0x2dc40f8bd701b7))) (q (q (w 0x2eb44bc418b8f9a 0x76e413818a837f 0x205405088b71235 0x7c609b87490f9a) (w 0x15f211bcbd703b6 0x21ec18183a50bd6 0x149c3d0845f08b6 0x334c409822908c6)) (q (w 0x1e1440a8819103e 0x2f5c09b87490d42 0x2dc31e81db046e 0x62e0c587cd001e) (w 0x206413808117b1 0x1cc43ea85270879 0x24c40987fd0cb2 0x20405b881f17b2)))) (q (q (q (w 0x2065eb88270316 0xdbc19e8353009d 0x142462b850f0652 0x1f5429380910232) (w 0x1a843c284b30462 0x60c34f86e90db6 0x204c6ab81410452 0x8a42af880f037e)) (q (w 0x18f440a87fd103e 0x62c11887cd016e 0x20400781370e92 0x4740f88080809f) (w 0x2460c582310102 0x182c30880a90105 0x90c19e41bf85b2 0xca4191810d0602))) (q (q (w 0x198c30985c9037e 0x1a843c284b30aa2 0x8a429381370e92 0x3e2086c1830dd2) (w 0x414265894902d2 0x3e604c82310632 0xd5447e83eb0bdd 0x1ba436d832906a6)) (q (w 0x1d2432c87310306 0x21f20dfc229026e 0x204c08681bf01f2 0x18f440a8819103e) (w 0x1964398823103e6 0x62c3e680b70ffa 0x2440278081001e 0x62c1188081023a))))))) (q (q (q (q (q (q (w 0x4dc3a48234809f 0x7a4467881e8103 0x246007804f0862 0x281a05bc7cd01b6) (w 0x96c55580ad0302 0x19442c4806e815b 0x135c26c81110c26 0x2044098cd30a4e)) (q (w 0x1ce42f485ab102a 0x10c446786a10f0a 0x204405b8091104e 0x13c3e681e9015a) (w 0x204a037c319001e 0x2063ea81190156 0x2abc0ce8aa90cad 0x25c4138bd88123))) (q (q (w 0x26440d822a812f 0x249414987df043e 0x162055c40912ba 0x2f2c09e83a308ca) (w 0x41416c85d10106 0xd241938323043e 0x8a404883330696 0x16640a81830dd2)) (q (w 0x1ecc11584bf1389 0x149c32c872700b2 0x8c40f9881f1026 0x2ac21888cf012e) (w 0x1f340f481fd0ffa 0x13c18c806f012e 0xc43ea4059801e 0x1ec3d04031901e)))) (q (q (q (w 0x203c018881108ae 0x1f3441380590ffa 0x1c1a027c00f009e 0x8c41d587d50ad6) (w 0x209c0278815101e 0x7ac4b3404f80b2 0xe943a084d51556 0x4dc3a484831236)) (q (w 0x1e82037c31903fa 0xc1422b87c5000a 0x6c40f806f1026 0x205408e880f1022) (w 0x1f340fe80590ffa 0x3e18c804f001e 0x207440984df017d 0x3c00981888037))) (q (q (w 0x1662ba8c8e809f 0x6a037c00517e5 0x20745eb845502ce 0x2e45eb407b9032) (w 0x8f45eb40838676 0x41411088bf1186 0x1ba41718421176e 0x207c09b87690306)) (q (w 0x1bc04187c507f6 0x29c2de4097801e 0x6642e989770806 0x20c04b89fd0252) (w 0x1bc3e283fb103e 0x1a8439c807b1022 0x1f542bb8319103a 0x1ee3fe800f0026))))) (q (q (q (q (w 0x25e5de84091799 0x8c4053cd371025 0x8043eb8bd68157 0x207c30a81f4815b) (w 0x2ac0568097016f 0x207409b87691032 0x3c00987d50ffa 0x1940fb401380f6)) (q (w 0x301c52588c306da 0x11943098a7f1252 0x1da43fe86070c06 0xb8c18c80b7026e) (w 0x28f410f40658ffa 0x148405b806111fe 0x1ce4032881111a2 0x20743fe80130d42))) (q (q (w 0x1ee051877280cb 0x186204bc11b0249 0x25c349881d1952 0xdb41ac83f504c6) (w 0x180c2388613180e 0x1ba434f87690c0e 0xb8c1188183026e 0x4c03287fd009e)) (q (w 0x4c05b881c8027 0x116400740138ffa 0x5a41d940138026 0x20444bf87830f8a) (w 0xbbc303812f08ca 0x1ff4171800f0026 0xc940228282809f 0x16ac02788130f36)))) (q (q (q (w 0x2f32022c7fd05c6 0x272c32a804f92ba 0xbbc301812f0c26 0x1ff4171800f0026) (w 0x18bc2c0871080cb 0x25e27a86b7112a 0x204c04b86e10f65 0x204408c8238812f)) (q (w 0xccc0328813012e 0x1f5440c82e3008a 0x4c00781fd0ffa 0x2abc67340458632) (w 0x261c02a876e80cb 0x25e2ea8a3680ab 0x28e557823f0cad 0x3c0098a9f0089))) (q (q (w 0x1544ae8bd6808b 0x166404b821f00ca 0x184c027865112fa 0x1da409789cb0c06) (w 0x1ff440c82e3026e 0x13e009800f0632 0x1ad45f980050675 0x11943098c6b09ae)) (q (w 0x2ec30386031022 0x204c17181370ed2 0x13c009800f0ffa 0x3c0098a9f008a) (w 0x1ff405d8812808b 0x13c1188055801e 0x2a7c02281370ed2 0x1ff2022c00f0026)))))) (q (q (q (q (q (w 0x5a4482404f8062 0x1da417184c30c0e 0x9843fe8065826e 0x19204bc4090b7a) (w 0x16f2032c2610b76 0x2ae028840903da 0x1952056caab02d5 0x2abc3098b4d1a02)) (q (w 0x13c1718d570c06 0x179c04b88270ffa 0x3c02280ad1022 0x13e00981370ed2) (w 0x179c02780ab17ad 0x16043e3404f808a 0x22ac39d8516812f 0x87400685a6816f))) (q (q (w 0x16d405b897314ea 0x36056859313fe 0x3c00989ff009d 0x6dc003894e8177) (w 0x7bc15a854f03ba 0x12ac2d383e511ee 0x2dc4b98a75194a 0x2b400680bb0b6a)) (q (w 0x4c18c804f0b26 0x1112003c00f008a 0x1c20185bd03fe 0x13e0328d30801b) (w 0x1c20185bd001a 0x181c17187fc801b 0x2b8c23281370ed2 0x13a006c007001a)))) (q (q (q (w 0x1c20185bd0156 0xb8c5f3400d801a 0x4dc3b486070e9a 0x1a0c5718afb08ca) (w 0x1c0078319001a 0x3c0098007134e 0x36040881e800f 0x19a027c865001d)) (q (w 0x30a032c7d50a4e 0x3c18c87d50336 0x1ff4009818310de 0x2641dd800a80cf) (w 0x1e843d9849b174e 0x1cdc23180d50f8a 0x207c40c881319a6 0x1ff417181830d3e))) (q (q (w 0x19e022800f00ce 0x8c409b8769014d 0x2f5c033c0670ffa 0x8b45ec4081800e) (w 0x2d3468040a7904e 0x1342055caaf19fe 0x11440f40ad9156 0x87c1a4876e816f)) (q (w 0x1c1426b829319fe 0xc6405b85931026 0x2040038013001e 0x8c417780548103) (w 0x1f12003c0070102 0xb8c0318041031e 0x1143fe881f0312 0x3c204822f0016))))) (q (q (q (q (w 0x175c2ed881100a2 0x79c009800f0812 0xffc0274041800e 0x13e009800f0bb6) (w 0x13c40888270019 0x3602080450ffa 0x181c03d88b5194d 0x4dc06b87690faa)) (q (w 0x2c5c408804185c6 0x3c00680670ffa 0x1c007801310ea 0x3c009887517ae) (w 0x164005400d800e 0x209c11782a5008b 0x3411887fd0082 0x2f5c007840900a2))) (q (q (w 0x1c007801310ea 0x4c43a8066801b 0x2f5c0068007001e 0x3c009800710ea) (w 0x118c04987a0800f 0x207c40c881302b2 0x3c0038458801b 0x235c0498bf2800f)) (q (w 0x4e0038648801f 0x73c25480f5091d 0x612020c5410766 0x1bdc52585450b32) (w 0x1894027cd3315b2 0x19a4028891280ab 0x4c0378083038a 0x196439f824b049e)))) (q (q (q (w 0x1e8a02cc81d000e 0x16c40ad85eb092e 0x111422383eb074a 0x23445f9845b0132) (w 0x16440884df17ae 0x205c40e826b08be 0x92c32d87fd0026 0x1de432c873f0e4e)) (q (w 0x944259893b0d42 0x80a02cc819000e 0x292c4de866d084a 0x19b2031c093127a) (w 0x24f452589bd1746 0x1b43d040678132 0x25a2033c06700df 0x24f41dd83a30802))) (q (q (w 0x278203dc099088a 0xa7c33c8221063e 0x19043d9858900f6 0x184c31586f90c8a) (w 0x1b6c350877900ce 0x9ac32c87270306 0x2f3411884df102e 0x11c10740678faa)) (q (w 0x1902023c6590e4e 0x184c33c85a90bda 0x1de44e086110636 0x9ac259893b0d42) (w 0x1f40dd407b85b2 0xc84407891f0cf2 0x119410780470236 0x8043e281b100f6))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c11884df00ce 0x9ac32c87270306 0x1ff4128881d102e 0x164009824f0002) (w 0x1e2202cc819000e 0x18c3e2816f001e 0x60c4378bf317ae 0x15c400987fd0c4a)) (q (w 0x1d7a007c059000e 0x3c0c4406389ea 0xa940278d56801f 0x4c3128827001e) (w 0x3e00380590ae2 0x2fcc13580991771 0x7f4259893b102e 0x1c00783190ffa))) (q (q (w 0x319c40f400f97ae 0x12cc49d8819102e 0x1c00787fd04a2 0x1660038570809f) (w 0x1ff418c819b0019 0x3602c804f001e 0x16dc04483570071 0x1bec44081770086)) (q (w 0x340ab88110232 0x205c40c87fd0026 0x1ba44378059103e 0x2f34003800f0306) (w 0x2f62006c1891032 0x1c1c1d287ad0136 0xc11881d70ad6 0x12da01cc189001a)))) (q (q (q (w 0x189c29d84f70902 0x21c2004c00900cf 0xdbc224862109ba 0x19f423383eb07de) (w 0x149c50a88fd070a 0x24c00488130f36 0x8c4027863d0026 0x7643e286590e62)) (q (w 0x205c3fe86a10f0a 0x2064007881f000e 0x75c5ec8b930072 0x260c48bd7001a) (w 0x3c006c5b7103d 0x1ff4004826b1032 0x1fa2004c007102e 0x69c1de400f80ce))) (q (q (w 0x15c414d8bea8073 0x43ea80050f42 0x2fda002c013000e 0x222c15e87a100e2) (w 0x13e13587c3010e 0x20542cb84530be9 0x14844b7821f009e 0x81c002881111a2)) (q (w 0x1f5440e87fd00c2 0x1b6c32c873f0002 0x944259893b0306 0x4c0038009102e) (w 0xa6c283880e800b 0x240e688130ae2 0x94400087d50ffa 0x13e0098007102e))))) (q (q (q (q (w 0x33401789a11295 0x1e84038820b019e 0x1f0c043888b057a 0x122428d406784d6) (w 0x2e9c02888b50016 0x1c5410a862280f7 0x1e8c3b887530b22 0x203c227839b0d8a)) (q (w 0x14c4033881500f6 0x234420e85210676 0x1f14027881109be 0x18432d85e9000a) (w 0x43ea881d0ffa 0x1a843bc86590e7e 0x205c12881830db6 0x1600980070012))) (q (q (w 0x7e2fd801f10f5 0x81435d8887101e 0xaf403880b50f42 0x8a43e1888b0226) (w 0x7cc13587d5102a 0x1ea027c2310006 0x30f403740678a82 0x19c00e896f043e)) (q (w 0x2ef200ec1830db6 0x30c440940678482 0x13c00e880f00ce 0x1f540308319035e) (w 0x60c37486db04d6 0x6b200ec4b31276 0x203c4028a79063a 0x222c15e8071003e)))) (q (q (q (w 0x9ac40e88150f86 0x4ca00fc2d9102e 0x30f4023821f08ca 0x247a023c2d900c2) (w 0x83c0ad83210872 0x18b430884650d02 0x11c4078c3d043e 0x1f140d882d9003e)) (q (w 0x8c426f801d0402 0x50400281f30006 0x43ea881d00c2 0x196439387fd04d6) (w 0x205c12881830db6 0x1600980070012 0x8c426581b9015d 0x1a5200ec4eb0632))) (q (q (w 0x1c2417080430022 0x17944c78883054e 0xaf420e83d7093a 0x1a6c3b386b506da) (w 0x13ac37c8793003a 0x4c00289fd0f66 0x1ff4135881d0632 0x1a843bc86590e4e)) (q (w 0x205c12881830db6 0x19b2002c0070012 0x314014401188a6 0x1c02c86490bd2) (w 0x4200ec0050012 0x12cc49d88171386 0x192431288bd09ae 0x1ff400e80590b26)))))) (q (q (q (q (q (w 0x460028009000e 0x761ce8a751541 0x4c31288bd030a 0x1400880590b26) (w 0x38c18840058012 0x1a5c3ab80dd101e 0xb8c30a8ca9126a 0x1642bb80090bd2)) (q (w 0x1a843c287790e72 0x1a7c1358bc30dd2 0x1440f87fd0306 0x334c290807a8023) (w 0x16400280e30172 0x19a411187e08027 0x574408869718f2 0x24ec37485010182))) (q (q (w 0x1a7c1358bc30966 0x1a8439c80dd0306 0x11dc0708a44803f 0x149c27384df0e36) (w 0x113c00f881319a6 0x44009880f0896 0x1ff432c873100b2 0x1f5440e8005103e)) (q (w 0x94400388170002 0x1e4c12386788023 0x1b0a009c3370446 0xd200fc6bf02ba) (w 0x187410b87010236 0x19842e285c30b06 0x14d448181d302e6 0x1c9c350878506e6)))) (q (q (q (w 0x60c34f8bc30cb2 0xa613584df0026 0x1ba419c803906bd 0xd632c87270306) (w 0xa401a806d0409 0x16426f8013003e 0x8c4259893b0db6 0x2f0c40e80010022)) (q (w 0x1a7c128881704d6 0x207c3fe80070306 0x139401a4001800a 0xf640b084fc8023) (w 0x18a40198cd314ea 0x89410f84d71522 0x164c4d180531326 0x1d2009c1830d3e))) (q (q (w 0x268c4138117029a 0x16400086490bbe 0x33fa00fc0070012 0x48c00b833309ae) (w 0x209c3ea80310232 0x1924009801f1022 0x1ba443780590002 0x1400487fd0306)) (q (w 0x16400480a7000e 0x32742d440058002 0x205c259893b000a 0x16400380090ffa) (w 0x163f680018002 0x207c409879b0385 0x1eac00240078ffa 0x4e34a87748013))))) (q (q (q (q (w 0x7e01f88a70425 0xa63ea810b0185 0xc600283910495 0x204201ac1fd0011) (w 0xd142d18aaf0052 0x21b444f821f12da 0x15740fc80710f8a 0x196401e869d1026)) (q (w 0xd410d87fd0f9a 0x1f52014c7d50062 0x1f3401e8039800e 0x10240e840298052) (w 0x1f5405e8812807f 0x28a021c0350ffa 0xfc0214047868e 0xa40188035037a))) (q (q (w 0x135c04b8978809f 0x102404e85210d6a 0xa40188035037a 0x10c014404f809e) (w 0xa60148459009e 0xdc0b18af10745 0x48409380f51a6a 0x7cc0de87bb0016)) (q (w 0xd1c5ec82a50006 0x14402240379aae 0xd401b82a5037a 0x2b240f640438062) (w 0x11c2a28c9700b6 0x207a022c0310012 0x355c118804500ca 0xd401b8bd9054a)))) (q (q (q (w 0xa402188130062 0xc401a803708b2 0x1e6c09a40298052 0x2400087fd102e) (w 0x11601486488087 0x2c24483b30019 0x5a40b780510f8a 0x402281350086)) (q (w 0x1ff40188035037a 0xa42d288171032 0x16c5c7400d8012 0x343ea4047888e) (w 0x2d441a08a6a801b 0x189443c87cb1992 0x144075404f868e 0x52c47d40539aae))) (q (q (w 0x13e41d1806b0b0a 0x48407a8d350662 0x7cc014800b05e2 0x14c6ab834717b2) (w 0xd401881bd001a 0x23c0ce804680b3 0x355c1a38bd900b2 0x16601a8031001a)) (q (w 0x9ac2e085271241 0x5fc02c836d1032 0x13c40f80531026 0x1ff440b80450ae2) (w 0xc40de80091aae 0xd40068c290052 0x924467400d8faa 0xa62ef86490862))))))) (q (q (q (q (q (q (w 0x1f3401481ab0c91 0x252022c031001a 0x13e40887d31002 0x318c02780ef1025) (w 0x177c01a8029008a 0x1924018800d0f9a 0x10c40f488ce8053 0x1162b88031001a)) (q (w 0xc44ae84090c69 0xe2027c00d006a 0x340f4804f008a 0x2cba01cc5710052) (w 0x1224308862701da 0x144005866505e2 0x116401a8043037a 0xa4018800d0072))) (q (q (w 0xe603885428053 0x274a014c0290fa9 0x1a042df83eb1796 0xdc40b826b09fe) (w 0x1d940ea40378006 0x2ac10f831700d6 0x332467f8c9314ea 0x305c01b859310ea)) (q (w 0xa945ec87fd068e 0x3400480351aae 0x3601481f30062 0x34002c3910009) (w 0x205a014cbd7001b 0x1f545f18813137e 0xc600680010ffa 0x13d4220802b0195)))) (q (q (q (w 0x52453c402b868e 0x2754227885f0e12 0x1c9c0bd802b1022 0xaec225810510de) (w 0xa42b181830cb2 0x203c3f68be3102a 0x2400680010ffa 0x1f34425402b8496)) (q (w 0xaec08281690f36 0x24006880f0432 0xd43448810806b 0x203c5f187b3102a) (w 0x1f5400680090056 0xac09580288057 0x32440840358496 0x1a7439f881701ca))) (q (q (w 0x112c003816902f6 0xa415d8659002a 0x3400087ed101e 0x1ff45f18035103e) (w 0x34125802b0012 0x15dc22c8030800f 0x5407980e6802b 0x400380090fda)) (q (w 0xac1258029001a 0x1ac0ea40078faa 0x2634557876501fa 0xd1c6648cff120e) (w 0x1fb40f98d57054a 0x4ac2c98001000e 0x2612580290f9a 0x334412802f0161))))) (q (q (q (q (w 0xfc415e881317aa 0xfac0d9881718e2 0x1d2c3d5808518aa 0x60c26086db0e2e) (w 0x203c11888150756 0x1ac1ce87fd001a 0xa946ab83470122 0x2400087ed03e6)) (q (w 0x92c0038bd90052 0x1a4119821e801b 0x343ea401591b6 0x241528d57002a) (w 0x1c0f987ed17b2 0x1401480010496 0x2002c3510003 0x9e4000400786f2))) (q (q (w 0x3635480008013 0x200ac1950001 0xdfc000402986d6 0xbe00282728057) (w 0x2018c00505cd 0x155400040358712 0x10e1c68000806f 0x2022c3670001)) (q (w 0xd84000404f86d2 0x14e1b1800080a3 0x202cc2f30001 0xdec000405b86fa) (w 0x19e605800080cb 0x2036c1a30001 0x21fc000406f908e 0x1ee150800080eb)))) (q (q (q (w 0x203ec1970001 0x54c000408186ca 0x21e00286908107 0x2044c6670001) (w 0x140e54001865a 0x246002813a811f 0x24aa002c00501bd 0x258c08188c3141e)) (q (w 0x203c0b688148127 0x219a04ac81d0fda 0x309440b40978c4e 0x196466b802c8133) (w 0x464068402d9022 0x204440e87ed09be 0xba404781c68137 0x13043a581c0813b))) (q (q (w 0x1060158040814f 0x27632c869d0139 0x1d5438e8b7d08e9 0x12541ed85910ea2) (w 0xc8420886430a26 0x1a843bc8223063e 0xb12057c1150c2a 0x1b644458245050a)) (q (w 0x17a45ec80b30163 0x124052802e816b 0x204446b880e805f 0x21bc04280710df6) (w 0x21440740498306 0x87c02d8028810b 0x13d42688b4d01e2 0xfe491803e814b)))))) (q (q (q (q (q (w 0x64a05bc563101d 0x3da05cc8890bfe 0x18ec15d87c51132 0x204405c8813101e) (w 0xdc05b81050232 0x19243ea87cd0cb6 0x17344ff803717c6 0x66205bc7cd0c92)) (q (w 0xb7434740b992ee 0x2ee16082bf0c32 0xc84303846b0899 0x328c34a80bb0556) (w 0x2e4409866f16fa 0x4543b481690f66 0x1b6c4378105021e 0xba409b82bb0fa2))) (q (q (w 0x203c3ea80370306 0x192440e80b71032 0x250c40840b78f9a 0x2143ea80b70173) (w 0x87a05bc0370faa 0x1f8c5a680a50012 0x4140b487b309ea 0xdc17482bb0fa2)) (q (w 0x1f34324880f0172 0xdc5f180b70faa 0x204c23683dc814b 0x4641748071007e) (w 0x1f3432481a91022 0x1da05bc0a50faa 0xf0c32480b7028e 0x1de05287cd0ebe)))) (q (q (q (w 0x250c038803f0035 0x1f3432484310aee 0x1dc40880b7014a 0x2b200dc7ed0faa) (w 0x41408c881109ea 0x203c3e882e90f66 0xa14017403f806e 0x1b6c017c2ab055a)) (q (w 0x36408c8115015e 0x203c15d82190306 0x84203bc81d103e 0x1dc01b40a58896) (w 0xfc2f485ab0aee 0x6e3e6801b17ae 0xfe03d8aa70155 0xdc042801b0fa9))) (q (q (w 0xba00dc6490faa 0x26bc23286070642 0x46408a81c71022 0x1b6c3b48105021e) (w 0x60c09b82e90d3a 0x19242d580370cb2 0x1f3446b801a805f 0x232c409407780e2)) (q (w 0x249403b88110862 0x15dc01b804903be 0x1f3400d802f00e2 0x135c51589da8037) (w 0x2072017c46d16aa 0x126408811902ca 0x1fb43ea801b0c91 0x1e00385e28037))))) (q (q (q (q (w 0x1de40e815f103d 0x10200dc0350035 0xc04d4041802a 0xa940208d56810b) (w 0x10600d800303e6 0xa945c9803f0c91 0xfe00d8bd90b26 0xcdc23480a50b21)) (q (w 0x10445e9807707a6 0xfc40e84df0e0e 0x196435087270ef2 0x8c44078041103e) (w 0xfe2f485770036 0x1da432c8727005d 0x4dc0428231026e 0xfc11881191026))) (q (q (w 0x1f3400d87ed17ae 0x54335402f806a 0xfc2048648807f 0x1f3400d82a5005e) (w 0x2403280288083 0x87c67286008013 0x2d3411c82d90012 0x11b43f681370ed2)) (q (w 0x110c13d40098462 0x19632c87310342 0x1940b480090c91 0x2f4c09c84d7074a) (w 0xa9401787ed0232 0x1c9c409846d1aae 0x10400d82310cb2 0x21409b4009806a)))) (q (q (q (w 0x10400d8009006a 0x2602187d50f9a 0x2440c1401b88b2 0x326a020c109005f) (w 0x120c4258103009e 0x1fb43e887d4809f 0x355c01b87b3101e 0x166c1f3808880cb)) (q (w 0xd403240778c4a 0x2400f40658086 0x207427588e8803f 0x2443bf801f13fa) (w 0x643f688150212 0xd422c87d50f66 0x206403280370012 0x2841e2818c803f))) (q (q (w 0x20640fd84e11026 0x20443ea87b30fda 0x2403280350586 0x14c64c401f803e) (w 0x242e689ef1076 0x5540548bba80a7 0x14c2e689591122 0x1d6440940538036)) (q (w 0x14c40887d50f66 0x7e032801f01a6 0x1ecc3f68109082d 0x1941e180350faa) (w 0x1fb40208814810b 0xd401b87d50f66 0x26e04280418012 0x2f1461188331469)))))))) (q (q (q (q (q (w 0x1dc1a6824d12ea 0x240038065006a 0x1fb203bc01f0136 0x29601a87d5002e) (w 0x26c03b82c30e8e 0x15c203bc065006a 0x87a00fc077003e 0x20440a2806f1806)) (q (w 0x19425086251926 0x1632037c4d70012 0x29d425186f700a2 0x1f540378b5b09fa) (w 0x26c16181a50b26 0x19400f8009006a 0xd416180a4803f 0x7c04d874700ca))) (q (q (w 0x54200fcd570082 0x204c40f81090c62 0x135c3ea87b30fda 0x235c3af8afb00e2) (w 0x7c03280350bb6 0x1ecc06a803a80df 0x1bc16188110faa 0x204a03bc065006a)) (q (w 0x1f543d9881903f6 0x1be037881100ee 0xb0c3ea803905d1 0x1bc22c85df0b26) (w 0x7c0048065006a 0x2401e401f8082 0x8e04780228073 0x207404280111021)))) (q (q (q (w 0x1ecc01a87ed003e 0x460218d570082 0x60c2b180911045 0x3ea00fc0370012) (w 0xbc01b40418896 0xe7c04b402f8012 0x2401e8bd680cb 0x4b4277804e807b)) (q (w 0x41c036800b105a 0x13e00880090906 0x1b64088119003d 0x1f5400d803d009e) (w 0xf601a80390fda 0x12a027c06d0fdd 0x1154411801f011e 0x440048141006e))) (q (q (w 0x13c5ed87ef1032 0x6c01e85ab17b6 0x2400c8100803f 0x7c00484f500ca) (w 0xba00cc01b0022 0x1fb440a801f8232 0x643ea88110097 0x5f429440198036)) (q (w 0x134174845b10be 0x204c08c8705098a 0x1363f68819103e 0x29c01b404f9022) (w 0xba00cc0190036 0x2062011c8110046 0x27200cc0350032 0x20543f685ab17c6))))) (q (q (q (q (w 0x2042017c0370036 0x20540178053003e 0x1f5400c801b0fda 0x207c02580228033) (w 0xdc3f688151026 0x6c00c803d0b56 0x9200cc0350faa 0x1dda00fc0110012)) (q (w 0x2415280a1011a 0x1b9432340238032 0x21bc0bc81c8804b 0x15ec3db874f010e) (w 0x2f4a017c335066e 0x22e442887a30932 0x117c22d86d50ef6 0x2401782bf0556))) (q (q (w 0xdc114858b004a 0x2f4a017c11909be 0x32c4237857b11ca 0x9419a8337042e) (w 0x9608c80370452 0x4643b1871f1329 0x107c2888872807b 0xafc01e8bf90512)) (q (w 0xbc03f8079004a 0xdc26f81190b16 0x17340108672804b 0x8c0128812805f) (w 0x196c118801b102a 0xbc40c801f103a 0x1fb400c82a50056 0xeb44fd401f8faa)))) (q (q (w 0x1c1c1f4844b089e 0x137c08c880f0ab6 0x184c29540238462 0x119423783f90c22) (w 0x78c0f0807f00f2 0xb6417e80050392 0x1cc434c8c570652 0x149c45781370d3a)) (q (w 0x2f3421880391026 0x46400f881f0b56 0x6c40a82290462 0x2401b80190fda) (w 0xb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102919409821),(1,1761313),(2,1058445978594320415),(3,1139547611030438069),(4,115),(6,98415552807026),(7,616563963110808357464184045682),(8,152),(9,205060126621702),(10,14698127515),(11,69823103431138356519755798),(12,15771877408),(13,1925351),(14,9335151512112833700045),(15,139103992987806),(16,1139543211708235809),(17,7600603543954717417503),(19,616566985314505793359047762065),(20,103366039781530),(21,16980091037),(22,4888632707462448895544719281741850),(24,1378164161628233746),(25,1121523862712033394),(26,183),(27,46),(29,8080070268882895757334),(31,1040451924339015837),(32,36573363706578556953026583),(33,159),(34,1466523),(35,8523350638984000815243),(36,9150571466529767161887),(38,623994323392608655401097101343),(39,623994323392752822815975276575),(40,1548467),(42,626472924033776341080682717217),(43,127007485272150),(44,12013690994),(45,16980091053),(46,9335174024612539990130),(48,139104395567159),(49,1121523315238363289),(51,120960977617053),(52,616566985867926131068355354738),(58,120960977100914),(61,1085496714423672977),(62,10402971681),(64,1139545410597699773),(65,16980091048),(67,4206091864026900660242),(68,139104597278888),(69,1035941169899167766),(73,76472638732920062295376022),(74,103372308198052530582380575),(76,1630441619277619242),(79,990912328974418034),(81,9335174024611533095065),(88,277329700742956809251503341582),(90,4888451934664409783965829782839310),(92,963800558974787598),(99,8080637741129185624095),(116,4612231016111619366945),(127,8523382169683648700569),(139,9187564043225844605042),(143,4442360272339221196769321334079519),(152,1382630926206517263),(155,420),(161,5132046386646207308121320438808690),(167,70730204155699231377842190),(171,69823546725036846611693599),(186,63473070155292609173970966),(195,1085494515870302353),(200,1121528813869482073),(207,571990864525514653307196661782),(218,1630414673927872619),(227,1288047087694594062),(242,856711332602670283501880361034),(260,76473450461721297264181295),(268,927828387811295254),(280,704545),(285,1040453024588947570),(300,9298239943587549077537),(302,75264155662188648540119154),(310,32340684347767820887670790),(338,10604478497),(372,17594266599438),(413,14631010397),(450,563012083009683516),(474,7637663695530825400353),(525,24294285389),(528,30790016974870),(577,120410953375858),(601,416),(710,1139547609016713330),(720,16912711773),(776,134154512908402),(786,139104933027954),(812,428),(824,626470506182407361891413753970),(828,26391433527334),(830,563013732679901276),(832,7181254698),(844,3449143),(846,3514655),(848,413),(858,6174736416),(899,396364600662482975),(900,224306009833544),(905,9187564043225643262066),(906,931039717331005828323848421448),(912,931043344219167655751412547668),(933,3481959),(943,127008090284239),(974,9335038901779036323954),(1037,1121515066619011186),(1053,1139547610761625714),(1061,986406526230118514),(1062,119311441690777),(1100,851248505401106459),(1116,3449175),(1118,1139547610493419634),(1130,3416411),(1131,127008023109774),(1157,1288114707726852110),(1176,1139531116543623282),(1181,3416427),(1195,1139547609687761010),(1207,1139531664151781490),(1230,1630371792169033802),(1233,136905372786864),(1260,36272091640024608841203764),(1265,1058472370632253645),(1270,1139531116678127770),(1276,11437373169657520209951),(1282,113812943544455),(1308,8117414156033902870561),(1352,1135039612953878729),(1357,121510733349021),(1367,136903761952921),(1484,1139531116342476954),(1510,1687665),(1513,12617969311018801094687),(1515,1966286),(1516,10604380193),(1521,113260301246479),(1526,1687696),(1529,1966224),(1566,132506654679185),(1579,11437373169657520111647),(1589,9187577554024525390034),(1596,1842038771873669164),(1604,127007485730951),(1641,138553095553056),(1645,13208332675371715977263),(1654,1085466478122467473),(1689,1121530463137374361),(1690,75263491412736369298186390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x24013881b043d 0x278c04540258022 0x1ec01284d7155e 0xc00880051032) (w 0x8c408c8bd9054a 0x1600d80190fda 0x643f6801f04b1 0x1c943a58cda803f)) (q (w 0x1fb4118880f012a 0x2c2012c0370032 0x315c223833500e2 0x4dc3838699074a) (w 0x137c00f85e9004a 0x20541148005103a 0x2f6405980370036 0x1f5400c82310fda))) (q (q (w 0x14f40444005806a 0x1743128aaf1a66 0x276200cc0110012 0xe1426e84d906ea) (w 0x204408c803b0cfa 0x207c2d08bd700c6 0x4400488190032 0x1f1400288170c7a)) (q (w 0x189400e8aae8033 0x164c008800900ba 0x7600481168037 0x204408c81910075) (w 0x660048019003a 0x54004825d013d 0xba4038800e803b 0x3e008800917ae)))) (q (q (q (w 0x2a4408f87130745 0x6c01d821909ae 0x744088119001e 0x140048019002a) (w 0x142b8400f806e 0x46442588108033 0x3c00c401b820a 0x8340348cec801f)) (q (w 0x242c980331346 0x3c3f6401d8022 0xb6408c8420801f 0x1294635858d1022) (w 0x22f419985990746 0x20ec2148aaf0146 0x34cc10f895700b6 0x2400880070c4a))) (q (q (w 0x440318bd6800f 0x1c0078037009e 0x34cc10f4007800a 0x164c019862500c2) (w 0x53a00fc0110012 0x18c016402597c6 0x243e28171004a 0x3c40985270022)) (q (w 0x3e01b8005103e 0x1e8403180730171 0xdc007801d17da 0x64003801f0022) (w 0x2f32003c7d50fda 0x2064063800902ae 0x8340f2400f903a 0x140c282806b1132))))) (q (q (q (q (w 0x1ad45f981c70676 0x235c26b884d00e2 0x4422a880f0ebe 0x196434e88191026) (w 0x2f5c08c819e803f 0x12cc46a801f1022 0x1c0078007103a 0x334a00fc7ed0cb6)) (q (w 0x3c5eb804d00ae 0x1c00f87ed006e 0x27b40a18b98801f 0x24241804500a2) (w 0x8640828092803f 0x24c430881570102 0xdc0048483003e 0x203c0208218803f))) (q (q (w 0x82461e8082804b 0x1d7c42684ef0ce2 0x7c409823b004a 0x7e01b80110012) (w 0x92013c81d018e 0x137c0138813002e 0x207400f88110232 0x1fb40078007006e)) (q (w 0x2f8c485801a801f 0x196434e80090432 0x3fc3af4017806e 0x1c0248011002e) (w 0x9440940178fda 0x5c0038037103a 0x1d7c26b8cd28037 0x6e00780170036)))) (q (q (q (w 0x204440e84df19a5 0x3c00b80070036 0xd43ea80190fda 0x2402a8570800f) (w 0x6d401f400f8022 0x205c00e881917ae 0x12cc49d881f17b2 0x1c3f682a5001e)) (q (w 0x5e0028571000a 0x6601482610131 0x4fc02383331a69 0x16400689f9076a) (w 0xdb403e801905b2 0x20645eb83851912 0xc0f98011003a 0x12cc49d8bd9102e))) (q (q (w 0x149c11881370d32 0x3c40f80171026 0x1400482a50fda 0x1f540028571000e) (w 0x1e7450284148007 0x28e402f806b0016 0xac2a0800100ea 0xa9400a8bd9000a)) (q (w 0x1c52000c009000e 0x31e43ab87090c3a 0x1a044ce841b04ca 0x2401b857702ea) (w 0x15c4005c6a10ef2 0x147c54d83eb079e 0x137c5e9846500ce 0x464001881d102e)))))) (q (q (q (q (w 0x4dc45c84b31276 0x5411887ed000a 0x1c000881f054a 0x1c841fb80128003) (w 0x161c13685890d02 0x1de401b8221044e 0x19e2006c0090d42 0xca404382bf04ca)) (q (w 0x1a6440b8819001a 0x119c2378707074a 0xcd419b80011026 0x22e45e9846502ea) (w 0xdc00484df026e 0x1fb41188119000a 0x360038003103a 0x184010896f030d))) (q (q (w 0x196c3f68bd9001a 0x15c40048007054a 0xfac005400d800a 0x46440b8023087e) (w 0x204c1e884b31276 0xe94006881f0002 0x137c5e984650e0e 0x4dc45c8003103a)) (q (w 0x1c3f68231000a 0xc409880b4800b 0x315c1948819066a 0x1440a822901d2) (w 0x2426f8bd308de 0x1a6408c8003103a 0x1fb401b81371172 0x207c00088130462)))) (w 0xd43ea8007001a 0x86 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h48 h55 h59 h61 h95 h96 h97 h112 h113
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u48 Z792 48),Z1882,(R (R (R Z2933 u49 49) u59 59) u61 61)⟩,⟨Z318,(R Z1072 u81 81),Z2096,(R u63 Z3269 63)⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),Z2276,Z3633⟩,⟨Z637,Z1545,(R u113 Z2623 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,Z917,(R u40 (R u34 Z1918 34) 40),(R Z2989 u50 50)⟩,⟨Z343,Z1126,(R u34 Z2137 34),Z3341⟩,⟨Z541,Z1355,Z2329,Z3718⟩,⟨Z663,(R u98 Z1739 98),Z2692,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z971 18),(R (R Z2006 u104 104) u111 111),(R Z3092 u59 59)⟩,⟨Z385,Z1189,(R Z2193 u59 59),Z3488⟩,⟨Z565,Z1424,Z2365,Z3763⟩,⟨Z712,Z1781,Z2755,Z3940⟩⟩,⟨⟨Z276,Z1023,(R u48 (R u40 Z2029 40) 48),(R Z3200 u61 61)⟩,⟨(R u1 Z424 1),Z1247,(R u48 Z2230 48),Z3559⟩,⟨Z614,(R u95 Z1474 95),(R u63 Z2401 63),Z3823⟩,⟨(R Z747 u31 31),(R u98 Z1829 98),(R Z2801 u114 114),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z805,Z1892,(R u113 Z2946 113)⟩,⟨Z323,(R u18 Z1083 18),Z2109,Z3318⟩,⟨Z518,(R u82 Z1322 82),(R Z2299 u61 61),Z3641⟩,⟨Z647,(R u127 (R u95 Z1592 95) 127),Z2647,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4113,(R u65 Z129 65),(R u65 Z129 65)⟩,Z935,(R u98 Z1948 98),Z2995⟩,⟨Z347,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3439⟩,⟨Z545,(R (R Z1367 u31 31) u59 59),(R u48 Z2333 48),Z3733⟩,⟨Z668,Z1754,(R Z2699 u114 114),Z3914⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3111⟩,⟨(R Z401 u104 104),Z1212,Z2200,Z3495⟩,⟨Z590,Z1436,(R Z2377 u112 112),Z3787⟩,⟨Z717,Z1792,Z2768,Z3951⟩⟩,⟨⟨Z287,Z1037,Z2067,Z3222⟩,⟨(R u65 Z446 65),Z1265,(R u48 Z2240 48),Z3579⟩,⟨Z618,(R u95 Z1487 95),(R u48 (R u40 Z2450 40) 48),Z3837⟩,⟨(R u95 Z756 95),(R Z1850 u104 104),Z2859,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4068 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z827 u96 96) u112 112),(R Z1899 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨Z331,(R u82 Z1107 82),(R Z2115 u97 97),Z3324⟩,⟨Z525,(R u82 Z1329 82),Z2309,Z3670⟩,⟨Z652,(R u127 (R u95 Z1598 95) 127),(R Z2670 u50 50),Z3883⟩⟩,⟨⟨⟨Z173,Z4132,Z173,Z173⟩,Z951,Z1958,Z3004⟩,⟨Z352,Z1158,(R u98 Z2160 98),Z3462⟩,⟨Z551,(R Z1391 u123 123),(R u48 Z2342 48),Z3739⟩,⟨Z674,Z1766,(R (R Z2724 u55 55) u61 61),Z3924⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1000 82),(R u40 Z2017 40),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z405 u104 104),Z1224,(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨Z597,Z1447,(R u63 (R u48 Z2385 48) 63),Z3793⟩,⟨Z721,(R u40 (R u34 Z1800 34) 40),Z2783,Z3964⟩⟩,⟨⟨Z300,(R Z1046 u17 17),Z2080,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1277,Z2257,Z3591⟩,⟨Z622,Z1509,(R (R u113 (R (R Z2537 u81 81) u97 97) 113) u114 114),Z3847⟩,⟨(R Z772 u111 111),Z1866,(R Z2881 u55 55),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4075 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z906 82),(R Z1904 u97 97),Z2969⟩,⟨Z335,(R u82 Z1115 82),(R u34 Z2125 34),Z3333⟩,⟨Z531,Z1341,(R Z2324 u111 111),Z3686⟩,⟨Z657,(R u34 Z1723 34),Z2681,Z3896⟩⟩,⟨⟨⟨Z186,Z4158,Z186,Z186⟩,(R Z965 u81 81),Z1971,(R Z3016 u114 114)⟩,⟨(R u40 Z363 40),(R u95 Z1169 95),Z2170,Z3467⟩,⟨Z558,Z1404,Z2361,Z3758⟩,⟨Z702,Z1777,Z2736,Z3930⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1010 82),(R u40 Z2021 40),(R Z3123 u128 128)⟩,⟨(R u1 Z417 1),Z1235,(R u48 Z2224 48),Z3542⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3801⟩,⟨Z725,(R u40 (R u34 Z1812 34) 40),Z2793,Z3970⟩⟩,⟨⟨Z314,Z1058,(R Z2089 u33 33),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z491,(R Z1285 u81 81),Z2269,Z3596⟩,⟨Z631,Z1533,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3858⟩,⟨(R u48 Z781 48),(R Z1875 u33 33),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4055,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u48 Z795 48),Z1886,(R (R (R Z2934 u49 49) u59 59) u61 61)⟩,⟨Z319,(R Z1074 u81 81),Z2102,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),Z2283,Z3635⟩,⟨Z643,Z1546,Z2630,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,Z922,(R u98 Z1936 98),(R Z2990 u50 50)⟩,⟨Z344,Z1129,(R u98 Z2145 98),Z3384⟩,⟨Z542,(R (R Z1363 u31 31) u59 59),(R u48 Z2330 48),Z3719⟩,⟨Z664,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3906⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z972 18),(R (R Z2007 u104 104) u119 119),(R Z3093 u59 59)⟩,⟨Z387,Z1192,(R Z2195 u59 59),Z3489⟩,⟨Z571,Z1428,Z2374,Z3764⟩,⟨Z713,Z1789,Z2761,Z3945⟩⟩,⟨⟨Z277,Z1025,(R u48 (R u40 Z2031 40) 48),(R Z3201 u61 61)⟩,⟨(R u65 Z437 65),Z1248,Z2231,Z3560⟩,⟨Z615,(R u95 Z1475 95),(R u63 Z2402 63),Z3826⟩,⟨(R Z748 u31 31),(R u98 Z1839 98),(R Z2802 u114 114),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4063,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z808,Z1893,(R u113 Z2947 113)⟩,⟨Z328,(R u18 Z1087 18),(R Z2111 u97 97),Z3319⟩,⟨Z519,(R u82 Z1323 82),(R Z2300 u61 61),Z3642⟩,⟨Z648,(R u127 (R u95 Z1594 95) 127),Z2652,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,(R u98 Z1949 98),Z2997⟩,⟨Z349,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3445⟩,⟨Z546,(R u95 Z1368 95),Z2337,Z3735⟩,⟨Z669,Z1763,Z2700,Z3917⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z997 82),(R u48 (R u40 Z2013 40) 48),Z3112⟩,⟨(R Z402 u104 104),Z1214,Z2205,Z3496⟩,⟨Z593,Z1440,(R Z2378 u112 112),Z3789⟩,⟨Z718,(R Z1795 u97 97),(R Z2776 u50 50),Z3956⟩⟩,⟨⟨Z288,Z1038,Z2070,Z3223⟩,⟨(R u65 Z447 65),Z1267,(R u48 Z2242 48),Z3582⟩,⟨Z619,(R Z1498 u125 125),(R u48 (R u40 Z2453 40) 48),Z3839⟩,⟨(R u95 Z762 95),Z1852,(R u40 Z2871 40),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4069 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z828 u96 96) u112 112),(R Z1900 u97 97),Z2965⟩,⟨Z332,(R u82 Z1109 82),Z2117,Z3325⟩,⟨Z528,(R u82 Z1331 82),Z2311,Z3680⟩,⟨Z653,(R u127 (R u95 Z1599 95) 127),Z2678,Z3884⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,Z952,(R u40 Z1959 40),Z3007⟩,⟨Z353,(R u95 Z1160 95),(R u98 Z2161 98),Z3463⟩,⟨Z554,Z1394,(R u48 Z2343 48),Z3741⟩,⟨Z694,(R Z1768 u33 33),(R (R (R Z2726 u49 49) u55 55) u61 61),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1007 82),(R u40 Z2018 40),(R (R Z3119 u123 123) u128 128)⟩,⟨Z406,Z1227,(R (R Z2221 u111 111) u123 123),Z3538⟩,⟨Z598,Z1452,(R u63 (R u48 Z2388 48) 63),Z3794⟩,⟨Z722,(R u34 Z1802 34),Z2787,Z3965⟩⟩,⟨⟨Z308,(R Z1048 u17 17),Z2083,(R (R Z3227 u125 125) u128 128)⟩,⟨Z455,Z1280,Z2258,Z3593⟩,⟨Z626,Z1510,(R (R u113 (R (R Z2538 u81 81) u97 97) 113) u114 114),Z3848⟩,⟨Z777,Z1867,Z2898,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4076 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z907 82),(R u40 (R u34 Z1906 34) 40),Z2971⟩,⟨Z336,(R u82 Z1119 82),(R u34 Z2131 34),Z3335⟩,⟨Z532,Z1343,(R (R Z2325 u111 111) u125 125),Z3688⟩,⟨Z658,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z3897⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4161,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z966 u81 81),(R Z1984 u55 55),(R Z3017 u114 114)⟩,⟨(R u40 Z373 40),(R Z1178 u119 119),Z2174,Z3469⟩,⟨Z559,(R Z1415 u32 32),Z2362,Z3759⟩,⟨Z704,Z1778,(R u113 Z2745 113),Z3936⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1011 82),(R u48 (R u40 Z2025 40) 48),Z3177⟩,⟨(R u1 Z420 1),Z1236,Z2226,Z3543⟩,⟨Z609,(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3803⟩,⟨Z726,(R u34 Z1813 34),Z2794,Z3971⟩⟩,⟨⟨Z315,Z1064,Z2091,(R u63 Z3265 63)⟩,⟨Z492,(R Z1286 u81 81),(R Z2270 u112 112),Z3613⟩,⟨Z632,Z1534,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3860⟩,⟨(R u48 Z784 48),(R Z1877 u33 33),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z798 u32 32),Z1887,(R (R Z2935 u59 59) u61 61)⟩,⟨Z320,(R u18 Z1077 18),Z2103,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z512,(R u82 Z1316 82),Z2285,Z3637⟩,⟨Z645,(R Z1547 u96 96),(R u113 Z2636 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,(R u98 Z1937 98),Z2992⟩,⟨Z345,Z1141,(R u98 Z2148 98),Z3385⟩,⟨Z543,(R (R Z1364 u31 31) u59 59),(R u48 Z2331 48),Z3721⟩,⟨Z666,Z1746,(R Z2696 u114 114),Z3912⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z981 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3094 u59 59)⟩,⟨Z391,(R Z1208 u32 32),(R Z2196 u59 59),Z3491⟩,⟨Z584,Z1429,Z2375,Z3784⟩,⟨Z715,Z1790,Z2762,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨Z281,Z1027,Z2064,Z3220⟩,⟨(R u65 Z441 65),(R Z1259 u17 17),Z2233,Z3572⟩,⟨Z616,(R u95 Z1476 95),(R u48 (R u40 Z2446 40) 48),Z3830⟩,⟨(R Z749 u31 31),(R u98 Z1840 98),(R Z2804 u114 114),Z3980⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,Z814,Z1894,Z2948⟩,⟨Z329,(R u18 Z1094 18),(R Z2112 u97 97),Z3321⟩,⟨Z522,(R u82 Z1325 82),(R Z2302 u61 61),Z3644⟩,⟨Z650,(R u127 (R u95 Z1595 95) 127),Z2655,Z3881⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,(R Z940 u17 17),(R u98 Z1950 98),Z2998⟩,⟨Z350,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3456⟩,⟨Z547,Z1370,Z2339,Z3737⟩,⟨Z670,Z1764,(R (R (R Z2721 u49 49) u55 55) u61 61),Z3919⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z998 82),(R u40 Z2014 40),Z3113⟩,⟨(R Z403 u104 104),Z1215,Z2211,Z3500⟩,⟨Z594,(R Z1441 u96 96),(R Z2379 u112 112),Z3791⟩,⟨Z719,(R Z1796 u97 97),Z2781,Z3957⟩⟩,⟨⟨Z293,Z1039,Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z449 65),Z1268,Z2252,Z3585⟩,⟨Z620,Z1500,(R u48 Z2458 48),Z3840⟩,⟨(R u95 Z764 95),Z1854,Z2872,(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4073 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z891 18),(R Z1901 u97 97),Z2966⟩,⟨Z333,(R u82 Z1113 82),(R u34 Z2119 34),Z3327⟩,⟨Z529,(R u82 Z1332 82),Z2320,Z3683⟩,⟨Z654,(R (R u95 Z1600 95) u96 96),Z2679,Z3885⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,Z963,(R u40 Z1962 40),(R Z3013 u114 114)⟩,⟨Z361,Z1161,(R u98 Z2163 98),Z3464⟩,⟨Z556,Z1398,(R u48 Z2345 48),Z3745⟩,⟨Z695,(R Z1769 u33 33),(R u113 Z2732 113),Z3928⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1008 82),(R u48 (R u40 Z2019 40) 48),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z408 1),(R Z1229 u96 96),(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨Z599,Z1453,(R u63 (R u48 Z2390 48) 63),Z3799⟩,⟨Z723,(R u40 (R u34 Z1810 34) 40),Z2788,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨Z309,Z1053,(R Z2086 u33 33),(R Z3228 u125 125)⟩,⟨Z486,(R Z1282 u81 81),Z2259,Z3594⟩,⟨Z628,Z1519,(R (R u113 (R (R Z2539 u81 81) u97 97) 113) u114 114),Z3849⟩,⟨Z778,Z1868,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4077 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z910 82),(R u40 (R u34 Z1916 34) 40),Z2977⟩,⟨Z341,(R u82 Z1120 82),(R u34 Z2134 34),Z3337⟩,⟨Z536,Z1344,(R (R Z2326 u111 111) u125 125),Z3697⟩,⟨Z659,(R u98 Z1735 98),Z2690,Z3901⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4163,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z967 u81 81),Z1997,Z3071⟩,⟨Z380,Z1182,Z2185,Z3470⟩,⟨Z560,(R Z1420 u32 32),Z2363,Z3760⟩,⟨Z706,Z1779,(R (R Z2750 u119 119) u125 125),Z3938⟩⟩,⟨⟨Z244,(R u82 Z1012 82),(R u48 (R u40 Z2026 40) 48),(R Z3198 u61 61)⟩,⟨(R u1 Z421 1),Z1239,(R u48 Z2228 48),Z3547⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3806⟩,⟨Z729,(R u98 Z1827 98),Z2795,Z3975⟩⟩,⟨⟨Z316,Z1069,Z2093,(R u63 Z3266 63)⟩,⟨Z497,(R u18 Z1290 18),(R Z2271 u112 112),Z3620⟩,⟨Z633,Z1535,(R (R Z2619 u55 55) u59 59),Z3861⟩,⟨(R u48 Z786 48),Z1880,(R (R Z2911 u104 104) u128 128),(R (R Z4050 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z804,Z1888,(R (R (R Z2938 u49 49) u59 59) u61 61)⟩,⟨Z322,(R u18 Z1081 18),Z2106,Z3317⟩,⟨Z513,(R u82 Z1319 82),(R Z2297 u61 61),Z3639⟩,⟨Z646,(R Z1548 u96 96),(R (R Z2645 u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,Z934,(R u98 Z1938 98),Z2994⟩,⟨Z346,(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3427⟩,⟨Z544,(R (R Z1366 u31 31) u59 59),(R u48 Z2332 48),Z3722⟩,⟨Z667,Z1751,(R Z2697 u114 114),Z3913⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z983 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3096 u59 59)⟩,⟨Z400,Z1211,Z2198,Z3493⟩,⟨Z588,Z1430,(R Z2376 u112 112),Z3786⟩,⟨Z716,Z1791,Z2767,Z3949⟩⟩,⟨⟨Z282,Z1032,Z2065,Z3221⟩,⟨(R u65 Z443 65),(R Z1260 u17 17),(R u48 Z2235 48),Z3575⟩,⟨Z617,(R u95 Z1485 95),(R u48 Z2448 48),Z3835⟩,⟨(R Z750 u31 31),(R u98 Z1841 98),(R Z2805 u114 114),(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4067 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z826 u96 96) u112 112),Z1898,(R u113 Z2958 113)⟩,⟨Z330,(R u82 Z1103 82),(R Z2114 u97 97),Z3323⟩,⟨Z524,(R u82 Z1328 82),Z2307,Z3651⟩,⟨Z651,(R u127 (R u95 Z1597 95) 127),Z2656,Z3882⟩⟩,⟨⟨⟨Z172,Z4131,Z172,Z172⟩,(R Z941 u17 17),(R Z1955 u104 104),Z3003⟩,⟨Z351,(R u95 Z1157 95),(R u98 Z2158 98),Z3460⟩,⟨Z548,(R u95 Z1384 95),(R u48 Z2341 48),Z3738⟩,⟨Z671,Z1765,(R (R (R Z2722 u49 49) u55 55) u61 61),Z3923⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z999 82),(R u48 (R u40 Z2016 40) 48),Z3117⟩,⟨(R Z404 u104 104),Z1218,(R (R Z2217 u111 111) u123 123),Z3505⟩,⟨Z595,(R Z1442 u96 96),(R Z2381 u112 112),Z3792⟩,⟨Z720,Z1799,Z2782,Z3960⟩⟩,⟨⟨(R Z298 u66 66),Z1043,Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1271,Z2253,Z3589⟩,⟨Z621,Z1507,(R u113 Z2525 113),Z3841⟩,⟨(R u95 Z767 95),Z1860,(R u40 Z2878 40),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4074 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1903 u97 97),Z2968⟩,⟨Z334,(R u82 Z1114 82),(R u34 Z2122 34),Z3328⟩,⟨Z530,(R u82 Z1334 82),(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z656,(R u34 Z1719 34),Z2680,Z3886⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,(R Z964 u81 81),(R u40 Z1965 40),(R Z3015 u114 114)⟩,⟨(R u40 Z362 40),(R u95 Z1163 95),Z2166,Z3465⟩,⟨Z557,Z1403,Z2354,Z3756⟩,⟨Z701,(R Z1770 u33 33),(R u113 Z2733 113),Z3929⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1009 82),(R u48 (R u40 Z2020 40) 48),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z411 1),(R Z1230 u96 96),Z2223,Z3540⟩,⟨Z600,Z1464,(R u63 (R u48 Z2392 48) 63),Z3800⟩,⟨Z724,(R u40 (R u34 Z1811 34) 40),Z2789,Z3969⟩⟩,⟨⟨Z310,Z1057,(R Z2088 u33 33),(R Z3229 u128 128)⟩,⟨Z489,(R Z1283 u81 81),Z2265,Z3595⟩,⟨Z630,Z1532,Z2594,Z3854⟩,⟨Z779,Z1872,(R (R Z2907 u119 119) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4078 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u40 (R u34 Z1917 34) 40),Z2978⟩,⟨Z342,(R u82 Z1121 82),(R u34 Z2135 34),Z3339⟩,⟨Z539,Z1349,(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z660,(R u98 Z1736 98),Z2691,Z3902⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,(R Z969 u81 81),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3086⟩,⟨Z382,Z1186,(R Z2191 u59 59),Z3471⟩,⟨Z564,Z1423,Z2364,Z3762⟩,⟨Z707,Z1780,Z2753,Z3939⟩⟩,⟨⟨Z275,Z1021,(R u48 (R u40 Z2028 40) 48),(R Z3199 u61 61)⟩,⟨(R u1 Z423 1),Z1242,(R u48 Z2229 48),Z3553⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3816⟩,⟨Z735,(R u98 Z1828 98),Z2799,Z3976⟩⟩,⟨⟨Z317,(R Z1070 u81 81),Z2094,(R u63 (R u48 Z3267 48) 63)⟩,⟨Z498,(R u18 Z1293 18),(R Z2275 u112 112),Z3632⟩,⟨Z634,Z1536,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3864⟩,⟨(R u48 Z790 48),Z1881,Z2912,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
