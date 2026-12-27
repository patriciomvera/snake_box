import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 548871) (lf 133053122240658) (lf 1859683) (lf 3342709)) (node (lf 96216999387271) (lf 35738222026781) (lf 15839592656) (lf 10469810204)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 3162371) (lf 12482953274)) (node (lf 1515697) (lf 7852433429) (lf 3375425) (lf 136354877866086))) (node (node (lf 2617434119) (lf 1396146674501730326) (lf 13208337187768711561254) (lf 83572547584016)) (node (lf 3422724115) (lf 138551351550108) (lf 133605831098546) (lf 827422)) (node (lf 1286173) (lf 7315628109) (lf 3244303) (lf 128655746220096)) (node (lf 4094009387) (lf 53332287348821) (lf 3162443) (lf 4094009387))) (node (node (lf 10268844169) (lf 66524816023577) (lf 2040041) (lf 133050571571216)) (node (lf 10182981059645284720658) (lf 1728707) (lf 138555110105330) (lf 16643981347)) (node (lf 10537345169) (lf 1663119) (lf 3473695) (lf 16643981379)) (node (lf 97318524510375) (lf 136354006204616) (lf 3539291) (lf 97318524510375))) (node (node (lf 13624369291) (lf 11584825526706189451290) (lf 129758144315562) (lf 126454038577176)) (node (lf 47830836371463) (lf 1035937878814244998) (lf 136905573990584) (lf 102266795671606)) (node (lf 10846928735012479320070) (lf 50033618214931) (lf 3162419) (lf 16241279066)) (node (lf 11879702673) (lf 68725718605853) (lf 3309929) (lf 11879702673)))) (node (node (node (lf 1597575) (lf 3557187605) (lf 133056343859394) (lf 3424633)) (node (lf 11745222791) (lf 68723570860061) (lf 1990771) (lf 136349911810076)) (node (lf 32437673631771) (lf 12175328511995280900106) (lf 3260675) (lf 126456320278586)) (node (lf 1044936280432230536) (lf 14832836821) (lf 3506497) (lf 138554169589866))) (node (node (lf 10134610055) (lf 101167352135846) (lf 127558852821190) (lf 95667175669776)) (node (lf 5570224147) (lf 175926223011896) (lf 68727329415253) (lf 16643981342)) (node (lf 10537361557) (lf 14832771277) (lf 3277077) (lf 704579)) (node (lf 7315267629) (lf 66526963769431) (lf 3277139) (lf 7315267629))) (node (node (lf 2885787659) (lf 136902151184567) (lf 7315742819) (lf 10200793112)) (node (lf 116558702747794) (lf 11953940565911115726914) (lf 2039929) (lf 105564793733166)) (node (lf 10470228112) (lf 53331750395921) (lf 3195173) (lf 737366)) (node (lf 96768768688294) (lf 51133398212635) (lf 3375457) (lf 96768768688294))) (node (node (lf 86321394720907) (lf 1414162721943142426) (lf 16980484331) (lf 138548666662936)) (node (lf 83573018345606) (lf 5973352521) (lf 68727329235005) (lf 12214517814)) (node (lf 15503581351) (lf 102158438020455122562727954) (lf 3408183) (lf 15435874400)) (node (lf 1466419) (lf 53332555702301) (lf 3342701) (lf 1466419)))) (node (node (node (lf 106662426919046) (lf 7852204085) (lf 893029) (lf 3187075)) (node (lf 10035244958226898321416) (lf 68723570810909) (lf 1666395641519685682) (lf 12214255646)) (node (lf 50029859659795) (lf 1053954476615417994) (lf 3350935) (lf 138550948364346)) (node (lf 102816082649227) (lf 16443416725) (lf 3195205) (lf 102816082649227))) (node (node (lf 13355901063) (lf 1515577) (lf 1908841) (lf 9664225296)) (node (lf 10403094675) (lf 106115490054320) (lf 112434528969722038816768052) (lf 12482723875)) (node (lf 14832607389) (lf 15906480269) (lf 3522841) (lf 786499)) (node (lf 3288719403) (lf 66526426882073) (lf 3424599) (lf 3288719403))) (node (node (lf 5033385995) (lf 12953526425) (lf 7181459531) (lf 102264782405656)) (node (lf 17044108140551) (lf 1745101) (lf 1693419988130136120) (lf 11677679662)) (node (lf 352291) (lf 14027432081) (lf 3326245) (lf 15704342614)) (node (lf 1450033) (lf 1558296054712582170) (lf 3514795) (lf 1450033))) (node (node (lf 17043571204107) (lf 102816351084699) (lf 138554371817676) (lf 100066027552796)) (node (lf 1253401) (lf 5973286921) (lf 1711436585126035516) (lf 126456051843126)) (node (lf 100617059360903) (lf 6241820755) (lf 3211577) (lf 16912449632)) (node (lf 92484965266054652776169490) (lf 139103053652125) (lf 3482023) (lf 92484965266054652776169490)))) (node (node (node (lf 4764803079) (lf 1499191) (lf 7047274567) (lf 3416479)) (node (lf 7674638247921714299016) (lf 139101174472891) (lf 133605898215603) (lf 1597470)) (node (lf 85232590957988797898440714) (lf 7315497035) (lf 3547567) (lf 12885639232)) (node (lf 102266259726474) (lf 1540279456911474710) (lf 3342661) (lf 102266259726474))) (node (node (lf 1188989885118226438) (lf 66524816023607) (lf 1908967) (lf 9664462864)) (node (lf 14161207443) (lf 680003) (lf 136905641320661) (lf 786467)) (node (lf 1288046537603203086) (lf 1712327) (lf 3490077) (lf 15704342595)) (node (lf 3154468903) (lf 53332287234073) (lf 3359067) (lf 3154468903))) (node (node (lf 10403045515) (lf 1116998273120780440) (lf 130307900334251) (lf 10201251864)) (node (lf 47832447000599) (lf 56630687883271) (lf 136905641107641) (lf 128654538260526)) (node (lf 1315106070263595042) (lf 1728595) (lf 3309867) (lf 786522)) (node (lf 12953460911) (lf 53332555817037) (lf 3342691) (lf 12953460911))) (node (node (lf 25840603750407) (lf 102816283967642) (lf 201217742258222) (lf 13087506460)) (node (lf 10268893321) (lf 15638012103) (lf 139104597410012) (lf 138550679928886)) (node (lf 1450151) (lf 7852466261) (lf 3506491) (lf 16643981413)) (node (lf 133603213631667) (lf 1585320401323098192) (lf 3506547) (lf 133603213631667))))) (node (node (node (node (lf 9518817198302440800262) (lf 133053390676114) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 9731956871) (lf 68723839311931) (lf 15839592624) (lf 126454307012636)) (node (lf 1269787) (lf 1663051) (lf 3187075) (lf 12482986042)) (node (lf 1908913) (lf 14564368595) (lf 3408193) (lf 138553901154406))) (node (node (lf 4764917767) (lf 1396146124410372118) (lf 128108608643271) (lf 85771570872336)) (node (lf 5570207763) (lf 1581121) (lf 2007157) (lf 15435874334)) (node (lf 51131384569883) (lf 6241755149) (lf 3375377) (lf 133053792796736)) (node (lf 3020251149) (lf 66526426882133) (lf 3342667) (lf 3020251149))) (node (node (lf 1138699) (lf 11511308765289750364184) (lf 1908937) (lf 136349106503696)) (node (lf 10182981059645553156114) (lf 1859779) (lf 136355885498580) (lf 16912449571)) (node (lf 12953297049) (lf 1630351) (lf 3490079) (lf 16644595832)) (node (lf 97318524510351) (lf 119311240331416) (lf 3244381) (lf 97318524510351))) (node (node (lf 13624500363) (lf 1414163272303001642) (lf 129207784521898) (lf 128653061865496)) (node (lf 47832447049751) (lf 1646665) (lf 136904768684216) (lf 105565330604086)) (node (lf 10847144907794593103878) (lf 63227757748243) (lf 3277107) (lf 16643981402)) (node (lf 1581233) (lf 68725987057749) (lf 3457387) (lf 1581233)))) (node (node (node (lf 1204363) (lf 7852171315) (lf 133056612294850) (lf 3449251)) (node (lf 783705509597364358) (lf 68723839311925) (lf 64329148424243) (lf 138548935098396)) (node (lf 50029859676187) (lf 15772262603) (lf 3285391) (lf 128655343566906)) (node (lf 1400875) (lf 16443449557) (lf 3522881) (lf 136355683172466))) (node (node (lf 11208351879) (lf 101167352135830) (lf 127558852821158) (lf 100065222246416)) (node (lf 3422773267) (lf 175926223011888) (lf 68727329415221) (lf 16912449566)) (node (lf 12684861595) (lf 15906513101) (lf 3375385) (lf 1597526)) (node (lf 4094009357) (lf 53332287348761) (lf 3342675) (lf 4094009357))) (node (node (lf 1812062219) (lf 12416639129) (lf 7315742795) (lf 10200834072)) (node (lf 1237015) (lf 1679555) (lf 66528305946681) (lf 11677491246)) (node (lf 12886179984) (lf 53331750363153) (lf 3227941) (lf 786518)) (node (lf 96768768688270) (lf 1558296054712647754) (lf 3408225) (lf 96768768688270))) (node (node (lf 112159850864778) (lf 103916399648939) (lf 15906726093) (lf 10469228572)) (node (lf 100065759912082) (lf 7047094345) (lf 1711436585663037532) (lf 12214550582)) (node (lf 12282290311) (lf 116562394103954) (lf 3424567) (lf 15704342624)) (node (lf 32439284424723) (lf 68725987057693) (lf 3211631) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 4094074901) (lf 958565) (lf 3219847)) (node (lf 10035389090457605750796) (lf 68723570745373) (lf 1666395090623021106) (lf 12482723870)) (node (lf 32437673615371) (lf 1679437) (lf 3449251) (lf 12885450816)) (node (lf 129205167055019) (lf 9003002018649834406036) (lf 3227973) (lf 129205167055019))) (node (node (lf 13356032135) (lf 35737953558581) (lf 1621353597059760200) (lf 13087408144)) (node (lf 12013707411) (lf 1597507) (lf 112434676543674628493180980) (lf 12885426211)) (node (lf 121508719730837) (lf 14027415751) (lf 3244315) (lf 1597536)) (node (lf 26941189316623) (lf 66526963769429) (lf 3473751) (lf 26941189316623))) (node (node (lf 5033517067) (lf 16711688377) (lf 7181459499) (lf 105563317338136)) (node (lf 30238650343447) (lf 116561924391106) (lf 1693419987324829752) (lf 11677728814)) (node (lf 417827) (lf 1712329) (lf 3162407) (lf 16241279062)) (node (lf 35737416622125) (lf 1558295504352788506) (lf 3539297) (lf 35737416622125))) (node (node (lf 17043571204103) (lf 103366643826858) (lf 876647) (lf 102265050841116)) (node (lf 10330573028832560988180) (lf 7047028745) (lf 139104664527069) (lf 128655075131446)) (node (lf 127005875364007) (lf 7852433491) (lf 3359035) (lf 15435874405)) (node (lf 92487031301390908245950482) (lf 121510263619740) (lf 3359091) (lf 92487031301390908245950482)))) (node (node (node (lf 1543626759) (lf 31339772796951) (lf 7047274535) (lf 3506557)) (node (lf 1204243) (lf 139100906021021) (lf 134156727894226) (lf 704542)) (node (lf 102814874558611) (lf 6241787981) (lf 3260681) (lf 12885688384)) (node (lf 128654538793098) (lf 1540279456911376406) (lf 3162439) (lf 128654538793098))) (node (node (lf 1188989885655097350) (lf 66524279136281) (lf 136904835915977) (lf 9664503824)) (node (lf 12013756563) (lf 811075) (lf 139104664576213) (lf 15435874339)) (node (lf 157232243359766) (lf 14027382927) (lf 3359007) (lf 15705071722)) (node (lf 3154468879) (lf 66526963769369) (lf 3391835) (lf 3154468879))) (node (node (lf 11476787339) (lf 1531963) (lf 129207851638955) (lf 10201284632)) (node (lf 30238650327059) (lf 12027736542807803314182) (lf 136904835801273) (lf 133052584837166)) (node (lf 1368103) (lf 50033618231379) (lf 3326251) (lf 827482)) (node (lf 11879702673) (lf 68725987057755) (lf 3457383) (lf 11879702673))) (node (node (lf 9961448974183116652550) (lf 1548349) (lf 15906709713) (lf 10469687324)) (node (lf 14563877015) (lf 14564335817) (lf 139104597409980) (lf 105565599039546)) (node (lf 1515687) (lf 5973385237) (lf 3522875) (lf 16912449637)) (node (lf 133602945163411) (lf 193520556802136) (lf 3539315) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 133606435250403) (lf 3375481)) (node (lf 11745239183) (lf 68723570860085) (lf 15839396016) (lf 128653330300956)) (node (lf 17044376608787) (lf 50032947060747) (lf 3195139) (lf 12483035194)) (node (lf 1908921) (lf 14832804051) (lf 3440961) (lf 133056611369066))) (node (node (lf 4765048839) (lf 101717107957911) (lf 128108608643239) (lf 9663922192)) (node (lf 1812127763) (lf 35738222010417) (lf 68727597867123) (lf 15704342558)) (node (lf 10478164998020038606868) (lf 14832738507) (lf 3457297) (lf 136352327729216)) (node (lf 4094042157) (lf 48934106603545) (lf 3211601) (lf 4094042157))) (node (node (lf 1006739467) (lf 12953526455) (lf 16712016073) (lf 138548129792016)) (node (lf 86321931657363) (lf 696387) (lf 138554908754132) (lf 100067235512366)) (node (lf 12953297041) (lf 114362766901390) (lf 3522847) (lf 16912449603)) (node (lf 97318524477583) (lf 51133398278219) (lf 3342685) (lf 97318524477583))) (node (node (lf 7453250302387237781643) (lf 1414163272303001626) (lf 1941613) (lf 133051108442136)) (node (lf 100615582834835) (lf 5436416071) (lf 1121530463204868280) (lf 12214362166)) (node (lf 12282355879) (lf 102157552558725185994768402) (lf 3309875) (lf 16912449626)) (node (lf 1450129) (lf 53332555767837) (lf 3244397) (lf 1450129)))) (node (node (node (lf 1597579) (lf 4094107701) (lf 827491) (lf 3506553)) (node (lf 1187857) (lf 68723839311917) (lf 1666395641519816786) (lf 286750)) (node (lf 50031738724379) (lf 129206375243915) (lf 3293443) (lf 133053390143546)) (node (lf 58827831894059) (lf 16443482325) (lf 3547567) (lf 138554706460786))) (node (node (lf 13355835527) (lf 101167352037526) (lf 127558852591782) (lf 102264245534736)) (node (lf 5570256915) (lf 175926222979120) (lf 68727597867093) (lf 11677319203)) (node (lf 14832345243) (lf 14027432077) (lf 3424537) (lf 737347)) (node (lf 7315365933) (lf 66526426882121) (lf 3359063) (lf 7315365933))) (node (node (lf 2885804043) (lf 16711622839) (lf 7315742763) (lf 95667712540696)) (node (lf 17044108140563) (lf 1745091) (lf 1693419988130267224) (lf 13087653934)) (node (lf 12886147216) (lf 1513254010118275088) (lf 3260709) (lf 827478)) (node (lf 96768768655502) (lf 12765561280206010400794) (lf 3440993) (lf 96768768655502))) (node (node (lf 112160656171146) (lf 103916399648923) (lf 139104127639757) (lf 10469269532)) (node (lf 100065759912070) (lf 5436416009) (lf 1711436585663037500) (lf 12214599734)) (node (lf 15503646887) (lf 133055068520594) (lf 3506487) (lf 16241279072)) (node (lf 63225878470707) (lf 105181121517887267174711324) (lf 3285391) (lf 63225878470707)))) (node (node (node (lf 1006706695) (lf 7852236853) (lf 1892455) (lf 3375485)) (node (lf 10035389090457605750792) (lf 95509714816837451367415836) (lf 134706483716307) (lf 12885426206)) (node (lf 50029859659787) (lf 5436448843) (lf 3482023) (lf 13087801408)) (node (lf 129204361715851) (lf 48934106587159) (lf 3260741) (lf 129204361715851))) (node (node (lf 7305658333200028598407) (lf 66524279136309) (lf 16712016103) (lf 9664380944)) (node (lf 10403111059) (lf 581699) (lf 112434676557187076642734132) (lf 704547)) (node (lf 8117414155484147122316) (lf 1712331) (lf 3326235) (lf 15435874371)) (node (lf 3288719399) (lf 53332287332377) (lf 3490135) (lf 3288719399))) (node (node (lf 11476770955) (lf 136902151184537) (lf 7181262891) (lf 10201096216)) (node (lf 47830836387863) (lf 1630279) (lf 13872496542763149099064) (lf 11677769774)) (node (lf 811043) (lf 14027399313) (lf 3309863) (lf 16643981398)) (node (lf 35737416622097) (lf 1810525) (lf 3162467) (lf 35737416622097))) (node (node (lf 25840603766799) (lf 103366643826842) (lf 876591) (lf 105563585773596)) (node (lf 10330573028832560988168) (lf 14027399367) (lf 139104664527037) (lf 133053121708086)) (node (lf 127005338427527) (lf 5704933397) (lf 3391803) (lf 15704342629)) (node (lf 92487031319405306755432466) (lf 138553297895580) (lf 3391859) (lf 92487031319405306755432466)))) (node (node (node (lf 2617368583) (lf 1396146674501828646) (lf 6913024071) (lf 3539325)) (node (lf 1543675923) (lf 139101174472861) (lf 134156727894194) (lf 737310)) (node (lf 102814874558603) (lf 7315529805) (lf 3293449) (lf 12885729344)) (node (lf 128655344099466) (lf 1540278906820018198) (lf 3211591) (lf 128655344099466))) (node (node (lf 84122371432583) (lf 35737953542169) (lf 16712016103) (lf 126453501706256)) (node (lf 14161240211) (lf 1630403) (lf 139104933028053) (lf 15704342563)) (node (lf 157232243359758) (lf 1712271) (lf 3408159) (lf 16241279043)) (node (lf 3154436111) (lf 136903762026649) (lf 3440987) (lf 3154436111))) (node (node (lf 13624270987) (lf 33539064487979) (lf 129758144512202) (lf 10201333784)) (node (lf 47830836371475) (lf 15503794375) (lf 136905574121688) (lf 136351119769646)) (node (lf 30239724199943) (lf 63228026200147) (lf 3457327) (lf 15435874394)) (node (lf 1450159) (lf 53332555816989) (lf 3178857) (lf 1450159))) (node (node (lf 96216999387275) (lf 35738222026805) (lf 15906513073) (lf 10469720092)) (node (lf 14563877013) (lf 15638077641) (lf 139104597278908) (lf 12482797626)) (node (lf 1368201) (lf 7852499029) (lf 3277117) (lf 128658296356966)) (node (lf 133603213598867) (lf 193520556802128) (lf 3178869) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 4094074931) (lf 128658297348290) (lf 3408249)) (node (lf 11745222795) (lf 68723570860077) (lf 15570960560) (lf 133051376877596)) (node (lf 17044376608779) (lf 58829979607051) (lf 3227907) (lf 12483076154)) (node (lf 1908873) (lf 16443416787) (lf 3473729) (lf 136355146301546))) (node (node (lf 9597689991) (lf 100617327796375) (lf 128108608413863) (lf 9663963152)) (node (lf 3422740499) (lf 1441187618913452080) (lf 66528306159701) (lf 16241279006)) (node (lf 10478164998020038606860) (lf 13758980237) (lf 3178773) (lf 138551351017536)) (node (lf 3288702989) (lf 53332287348809) (lf 3162451) (lf 3288702989))) (node (node (lf 1812045835) (lf 106115288719513) (lf 1925227) (lf 85772107743256)) (node (lf 117108525703317) (lf 630857) (lf 138555110105300) (lf 102266258800686)) (node (lf 12953264273) (lf 1712209) (lf 3178789) (lf 16913031292)) (node (lf 792729753094504590) (lf 51133398278171) (lf 3318163) (lf 792729753094504590))) (node (node (lf 42333143965709) (lf 1414163272302936090) (lf 13429720636300764741676) (lf 136349643374616)) (node (lf 100615582834823) (lf 7047028807) (lf 2072701) (lf 13087719478)) (node (lf 11745419399) (lf 102158438002440724053245970) (lf 3359031) (lf 827488)) (node (lf 12953460881) (lf 68725987057741) (lf 3309933) (lf 12953460881)))) (node (node (node (lf 1597587) (lf 3825639445) (lf 860261) (lf 3539321)) (node (lf 44533509398543) (lf 68723839311901) (lf 1666395641519816754) (lf 11677319198)) (node (lf 32437673615379) (lf 15772246155) (lf 3326211) (lf 136351925076026)) (node (lf 90068884478223274941366282) (lf 14832803989) (lf 3178821) (lf 138555109113976))) (node (node (lf 11208417415) (lf 100617260679318) (lf 127008761233574) (lf 105562780467216)) (node (lf 5570453523) (lf 12953559217) (lf 68727597867061) (lf 12214255651)) (node (lf 14832345237) (lf 15906611405) (lf 3490073) (lf 1597530)) (node (lf 1433647) (lf 48934106505241) (lf 3408215) (lf 1433647))) (node (node (lf 5033287691) (lf 136901614297241) (lf 59930565173323) (lf 100065759117336)) (node (lf 47830433718291) (lf 1679561) (lf 1693419988130267192) (lf 11677646894)) (node (lf 319523) (lf 1712333) (lf 3309861) (lf 15435874390)) (node (lf 96218677297294) (lf 1558296054712647706) (lf 3490145) (lf 96218677297294))) (node (node (lf 1171471) (lf 103916399583387) (lf 16980484301) (lf 95667980976156)) (node (lf 100065692762246) (lf 7047159881) (lf 1711436585662906428) (lf 12214640694)) (node (lf 15503515783) (lf 5973385299) (lf 3522871) (lf 16643981408)) (node (lf 63225610002451) (lf 139103053717661) (lf 3309935) (lf 63225610002451)))) (node (node (node (lf 2617319431) (lf 7852171285) (lf 7047274595) (lf 3391869)) (node (lf 10035389090457605734408) (lf 106115557187741) (lf 134706483716275) (lf 548894)) (node (lf 50031738740763) (lf 6241755211) (lf 3514795) (lf 12885606464)) (node (lf 129205167022219) (lf 1540279456911474758) (lf 3293509) (lf 129205167022219))) (node (node (lf 40133852274697) (lf 35737953558553) (lf 15638257865) (lf 9664413712)) (node (lf 12013723795) (lf 614467) (lf 139104933028083) (lf 737315)) (node (lf 1288046537603203086) (lf 14027415695) (lf 3391773) (lf 15436636262)) (node (lf 3288719375) (lf 66526963769417) (lf 3539287) (lf 3288719375))) (node (node (lf 13624254603) (lf 16711622809) (lf 13355929156955920744490) (lf 13087473688)) (node (lf 47830433718279) (lf 56630687899719) (lf 136905641238745) (lf 126455514972206)) (node (lf 434221) (lf 1712273) (lf 3244331) (lf 16912449622)) (node (lf 35737416605713) (lf 53332555817045) (lf 3195235) (lf 35737416605713))) (node (node (lf 25840603750411) (lf 103366643761306) (lf 843823) (lf 10469531676)) (node (lf 10330573028832560971784) (lf 14564270279) (lf 139104127525053) (lf 136351656640566)) (node (lf 127005875298439) (lf 6241853525) (lf 3473723) (lf 16241279077)) (node (lf 102816619585683) (lf 138553297830044) (lf 3424627) (lf 102816619585683)))) (node (node (node (lf 4764852231) (lf 1396146674501828630) (lf 6912794663) (lf 3383707)) (node (lf 1812111379) (lf 138551150198940) (lf 134156727763122) (lf 786462)) (node (lf 85772310036618) (lf 5436448781) (lf 3211535) (lf 126456722931776)) (node (lf 3288703019) (lf 1777753) (lf 3342663) (lf 3288703019))) (node (node (lf 10268778631) (lf 66524816023605) (lf 16712016073) (lf 128652524994576)) (node (lf 14161436819) (lf 1663171) (lf 1135043461982863572) (lf 16241279011)) (node (lf 157232243326990) (lf 1663175) (lf 3440927) (lf 16241942642)) (node (lf 11142049619144025096206) (lf 136903761928345) (lf 3490139) (lf 11142049619144025096206))) (node (node (lf 11476885643) (lf 33539064487963) (lf 129758144512170) (lf 10201374744)) (node (lf 30238650327047) (lf 15503777927) (lf 136905574121656) (lf 138550143057966)) (node (lf 56628540203047) (lf 63228026216531) (lf 3522863) (lf 15704342618)) (node (lf 12953460911) (lf 68725718605909) (lf 3211625) (lf 12953460911))) (node (node (lf 9731956875) (lf 35738222026797) (lf 15638077617) (lf 10469769244)) (node (lf 14564139161) (lf 15638143177) (lf 139104060407996) (lf 13087752250)) (node (lf 1908903) (lf 6241820693) (lf 3350935) (lf 133056342933606)) (node (lf 102266796662930) (lf 193520556769360) (lf 3309941) (lf 102266796662930))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ea3c8c2fb05a5 0x1e562c087938c3e 0x45c09d47978276 0x1d8c354870f0f33) (w 0x1e7605a82748f37 0x16222c5c5190b15 0x1e7e2a182ad0a2e 0x18223d0c10304e9)) (q (w 0x1e962c287a38c16 0x1c123d3c2ad099e 0x101421447a9822e 0x1eb630585cc8f57) (w 0x13441ff87af8c12 0x1ece3c985c88f63 0x17223dac61f0c09 0x1ecc1ff47b78c3e))) (q (q (w 0x15ce30f85728f73 0x5642cb85c70a9d 0x176a3dec2c90f77 0x5ec11545db8a2a) (w 0x1ee409d47bf845e 0x159a3e0c1170f73 0xb0c22e47b58f6a 0xb4a3e2c2bf0f87)) (q (w 0xffa1aac35106aa 0x14642a247c78b92 0x1f2e08b813d0f93 0x8aa3e6c193039d) (w 0x5c411647cf83f2 0x125422e47d181ce 0x1f560fc82728fa7 0x1a4a3ebc0e30f31)))) (q (q (q (w 0x8aa3ecc68f0326 0x45c09e47db8196 0x1f7e0fe80108fbb 0x151c2b0c6110ac1) (w 0x8723f0c15903e6 0xa0c15347e38472 0x12bc14284ec8fcb 0x1fa61a782d28fcf)) (q (w 0x1760e5805d08c1 0x4fa3d0c27b0f41 0x15cc2c047eb81a6 0x4fa3f7c2630fdb) (w 0x11a424047f18a7e 0x1fd60b9842a8fe7 0x1b24371871f086a 0x1fe6234845c8fef))) (q (q (w 0x1fee1558795027d 0x1ff630b86190b95 0xa6c13a47ff87fa 0x200e39580109003) (w 0x1624402c5d10b9d 0x15aa404c3fd100f 0x202e11085138a26 0x4e4406c7b307f9)) (q (w 0x185c30c85828273 0x16e2408c2ab101f 0x204e2e485b98c3e 0x15d240ac5170af1) (w 0x205e29e85758c32 0x1dc240ac8150b7d 0x4240cc7050536 0x46c08e881b8e5e))))) (q (q (q (q (w 0x16e430a481d8e06 0x20863a38010903f 0x42411c7150021 0x1bfc00848258e66) (w 0x209e40382aa8dff 0x159a28ac5150ab9 0x1e94268455d8c3e 0x20ae0f482649053)) (q (w 0x884416c5170ad9 0x182c2d8482f8a86 0xe6c419c53f1063 0x20de30f85ac906b) (w 0x144c29f48398c0a 0x20f637380109077 0x1d522afc5190abd 0x20fe38b86e90472))) (q (q (w 0x1bda420c173045d 0x210e37686e90752 0xe6c422c8370b91 0x212630c8616908f) (w 0x1dba28bc5170a85 0x212e376871b0472 0x15340fa850b0ac5 0x21360ec86de8a17)) (q (w 0x10ca427c58f0591 0x14442a8485188ee 0x83c3dd451182b2 0x21c0e7420f8592) (w 0x1640e745518322 0x214e2d6839a8f77 0x9ca42ac4b709c1 0x209242bc27500be)))) (q (q (q (w 0x72242cc6d30322 0x64c230485b8326 0x217e0ef82b090bb 0x117a2b4c5750ad1) (w 0x18642dd4861880a 0xf3c432c5af10c7 0x21a620284a090cf 0x4da435c4350f05)) (q (w 0xf3a09bc5b70f92 0x12dc26e486d86be 0x21c621a874e90df 0x21ce0b484390859) (w 0x15ae2b5860b0fe1 0x4ce1c781330191 0x1b3c1c7c835027d 0x5cc21647f18d1e))) (q (q (w 0x21de0b981ce90eb 0x21e614182810d15 0x21ee38482810d05 0x21f634382810e19) (w 0x1a6434985510021 0xaf4161842e8aa3 0x1e7e3cf813e90ff 0x1eee0c887bb04ed)) (q (w 0x220633f810b0eb1 0x220e04381910395 0x22160b281d90399 0x221e07281f70455) (w 0x222617d82ff090d 0x222e36783a90db9 0x223636984750ed5 0x19fc3b883e10eb1)))))) (q (q (q (q (q (w 0x22460c68266911f 0x17da449c1d50559 0x187c2f945f78c16 0x225623284828be7) (w 0x121c241832b08e1 0xaa244cc185112f 0x1604154489b901e 0x227e3f68264913b)) (q (w 0x151c450c6110a01 0x133a451c1590006 0x129c26848a58862 0x229e1dd84d0894f) (w 0x9d2454c4a50d51 0x18642fa48ab84f6 0x22b60e884848beb 0xa454c8a90d55))) (q (q (w 0x134a281c5030a02 0x73a457c2210f6a 0x9ec15448b1833a 0x199a459c2750b02) (w 0x99a45ac2370472 0xa7c15847ed8fda 0x8e436448b783c6 0xd4c16948b98d8a)) (q (w 0x22f60f682689177 0x13c228cc5190af5 0x8ec453457b88ca 0x22fe1f584ea914f) (w 0x117a460c2390559 0x64c0e548c388d2 0x128c13d84fc918b 0x232623484f8918f)))) (q (q (q (w 0x1d0a465c2390d29 0x13f2466c7150472 0x98a467c3d50946 0x17c42f145698ad2) (w 0x23460bc81ca8bc7 0x13ea469c1ed04c9 0x91415848d58946 0x236621b848091af)) (q (w 0x169a46dc4650901 0x13422d3c58f0c22 0x18442d048dd8946 0x237e21884d28b43) (w 0x56c11048e1890e 0x239611d872491c7 0x1212473c2dd0851 0xb4a474c4810306))) (q (q (w 0x119445648eb85ee 0x23b61c282d2915b 0x1342477c4c509b9 0x23ce25288f18762) (w 0x163a47ac6570021 0x228616480031142 0x9e247bc1f9045d 0xe2c27c48f983f2)) (q (w 0x23f641383fa91f7 0xfd61fa82d107ed 0x126a1fbc1f90f7d 0x61427048ff871a) (w 0x1d4315490189ba 0x13f436f49038d8a 0x142e2858158920b 0xfea483c8330731))))) (q (q (q (q (w 0x242e09d89098f66 0x99a486c0d50275 0x7e4250490f8512 0x244e30c853c9223) (w 0xa0c13288170279 0x245e40b8266922b 0xaa22b5c56b043d 0x20a41544919851e)) (q (w 0x246e19784709053 0x121a48ec1e30905 0x21141ff491f886a 0x16ea491c39b1243) (w 0xf443cc85bb9226 0x1cc1a64913822e 0x184c28085a50006 0xb242c785910c22))) (q (q (w 0x22821a6c315009e 0x121a280c36106b6 0xab426981d10862 0x4ea2d2c2410b1f) (w 0xeac41a49258212 0xf42493c90d01aa 0x23440e7492987b6 0x24ae40983fa91a3)) (q (w 0x15fc2d1492d879e 0x24be00183090a1e 0x1272498c1f90d8d 0xc3c231493383f2) (w 0x65c0ff4935880a 0x2c20289350942 0x20b641685b4926b 0x87a49bc2750d8d)))) (q (q (q (w 0x20ec10f493983d2 0x1b7a49dc13b1077 0x1eb41fd493d88d2 0x1bc1a245b18b62) (w 0x248c3f883470f5b 0x24323f8c6d30d9e 0xffc08585d30f92 0xd1403483470cde)) (q (w 0x1b44367807f00ca 0x88a032c68f0da6 0x17442b68069883e 0x250607185cf127f) (w 0x24f61fd83db1279 0x24041cf87f11282 0x1b5c25c849f03d2 0x1a3c07186d30da2))) (q (q (w 0xd5c1a249438d9e 0x20cc09f494580fe 0x140403789478732 0x25261a38349068a) (w 0x1e6422c82790d8d 0x16340f485450942 0x25241ff85d31282 0xb5c16c89450c52)) (q (w 0x1b5435686cb0fe2 0x1b4c36886d70086 0x222c367868f01c6 0x1b3417086d31286) (w 0xffa4a1c9350d8a 0xef432689271282 0x127c0f48901073e 0x1ee24a5c6d70972))))))) (q (q (q (q (q (q (w 0x38c369894b1116 0xd141a386cf0d1e 0x24d436286cd05c2 0x24d64a180590206) (w 0x38c41ac8350275 0x252e0cb88f89287 0x5b44a6c4390855 0x25224a8c405129f)) (q (w 0x18a416bc2d705b2 0x35403289270f72 0x24041cf83bd0c9a 0x1b2c25c849b08b2) (w 0x1b5c02186d50d5a 0x196369868f0da2 0x7cc143818f04d1 0x15e430d87e709e2))) (q (q (w 0xf6c1fd85cf0ba2 0x15642b284690dbe 0x374001850d0b8e 0x111c35686cb01c2) (w 0x1ee216cc11708ca 0x18a416c87f105ae 0x1b5435686cb128a 0x45c36986d70086)) (q (w 0x222c16bc6d10d1e 0x1b4c08b80650dba 0x86424486d10d1e 0xb844a586c70d9e) (w 0x19649a89510d9a 0xef432680d50f71 0x40c25c8901073e 0xb5c36342d98d1e)))) (q (q (q (w 0x13ac251849f03f2 0x174436f861b07b6 0x12241ff85cf08d2 0x1b4c368821908ca) (w 0xb6436e888b068e 0x1b3c1a286d3068e 0x1b34170806500b2 0x196187893512a2)) (q (w 0x2434493893f0a85 0x1b5c0f4868f022e 0xef432680d90da6 0x126c202849f1202) (w 0x1b1c36886cf0972 0x19425c849f0fbe 0x116413c42d78d9a 0x24f216cc7df0942))) (q (q (w 0x1e6429d861f0b92 0x1b4c071888b0a77 0x150e36786d10d1e 0xb6636682d90d8e) (w 0x185c30c85cb07f5 0x24d61ed84eb0fe3 0x119436886d31116 0x127c25184bb0dbe)) (q (w 0x19400882d90176 0x121a16bc2d70d9a 0xd1c11482d982f2 0x13341fc82310862) (w 0x186430385cb09a2 0x1b441ed84eb0c2e 0x1b7c36986dd1116 0x127c25184b90976))))) (q (q (q (q (w 0x119416b86c503f6 0x19636680650022 0xb5e347853b0d8d 0x1b7c29dc29b0cdd) (w 0x214a303c3db07ba 0x185e2e489410c3e 0x214e1ed86071209 0x7e4362861707f6)) (q (w 0x1b4434780d505ae 0x1b4c32686d703d2 0x24041cf83bd0712 0x241625c849f0d9e) (w 0x8a449ec2311051 0x47c14b816b0d92 0x9cc13c84a304f6 0x24440fc8459093e))) (q (q (w 0x1b7a49fc007000a 0x24d625184bb126a 0x25060b5824b0459 0xb5c06580d50c9a) (w 0xb5e368893f0d1e 0xfea429c3d510a5 0x214c30bc0e30c2e 0x1b1c49a849f03d2)) (q (w 0x222c16b86c50a86 0x1b3c368868f0da6 0xb5e36e86d708ca 0x4ea2a1c5990591) (w 0x241416b45998206 0x5bc4a642d780ca 0x19416b840510a7 0xb5e3cc86c680cb)))) (q (q (q (w 0x87c1fd87b70acd 0x13c23dbc0d30acf 0x22e42b3480f901e 0xd1c1fe49058d8a) (w 0x24fe0a183f4926b 0x248a4a2c47b09b9 0x17442da494981b2 0x25360cb87de8b6b)) (q (w 0x254e2e9858b1231 0xfea2b7c58d0add 0xa24132495392a6 0xb86170834492ab) (w 0x1944abc46b05a5 0x204c1fe40658d9a 0x1ffe3ff84f09027 0x1b124acc0e30275))) (q (q (w 0x171c2ff495b87ee 0x257616484b30b2e 0xe624afc1810459 0xe0c48049619062) (w 0x1b3423582d3070e 0x38c4ad496380ca 0x187c2d683990196 0xfec08b85c90d8e)) (q (w 0xf6c4b1888b125a 0x1b441ac868f0da6 0x19436784690dbe 0x10ac0bd84e280cb) (w 0x5b421545ad887a 0x164e2c982c88c3f 0xf2a4adc5c907f5 0xb7c217492b9256)))))) (q (q (q (q (q (w 0x1f1e1a387c692c7 0x13e24b2c43509b9 0x45c1344967896e 0x128c27749698d8e) (w 0x25b608b83d092d7 0x126a2cbc5970591 0x8b4362496f898e 0x25ce12082a892e3)) (q (w 0x25d624f826b09f5 0x12024bbc34f11d1 0x93c3e749798882 0x42c29d86c692f7) (w 0x1944bb453b822e 0xb224bbc6cd05a6 0xaac36445a78b4e 0x16fe2e885be92fb))) (q (q (w 0x16340fc854505ad 0xfec30b85d30d8a 0xe7c1de864d01aa 0xf6c347890103d2) (w 0x25dc25c849f0dae 0x24022a2c6d30d9e 0x151436f89670712 0x15164bb84b900ca)) (q (w 0x1b424bfc0e3043d 0x31c1c945458a8a 0xf6c2e683fa8727 0x182626886090c16) (w 0x185c36281f912d1 0x1b1a4b4c1e907b6 0x25d413d853b04c2 0x15e44b486df09f6)))) (q (q (q (w 0x62c1ff85cf0ba2 0x23a41a3833508c2 0x1b4434786d31116 0x151436b849f03d2) (w 0x22e2130c6cf00ca 0x120c48e81790452 0x134426682310862 0x173c24b85d10c1a)) (q (w 0xd1c19a83f908ba 0x222c36883db11d2 0x128c25d86df0da6 0x25dc2a286dd04c2) (w 0xa5c13a426180ca 0x173e21884828a8b 0x1b1a4b4c30b05a5 0x10c4266497584d2))) (q (q (w 0x26061a383fe92ef 0xcfc4c1c4390851 0x1944c2c40508ba 0x10d4240426184c2) (w 0x8ac0178228930f 0x102616184089313 0xdaa059c0b30191 0xb041b640c98582)) (q (w 0xc4615f831086d7 0x10ca0a8c151031d 0x104c259418f881e 0xc2615b830886db) (w 0x12c2219c4130969 0x54c0fa44b18826 0x7ce0a981f283eb 0x5820f8c15303e1))))) (q (q (q (q (w 0x10442334161829e 0xda615c836888cf 0xd9a1b2c2b906c9 0x53c0b143678572) (w 0xb6e15a82da82c7 0x21420aac1550805 0x39c4a04403881e 0x12d60a987e08967)) (q (w 0x14023f0c2b7125d 0xeac4a445018572 0x1436286800290a3 0xa287c50f0005) (w 0x141c00145058a0a 0xe28480028a0f 0x562284c54702b1 0x152c0ac45478a92))) (q (q (w 0x152e2a681588a93 0xb220acc54f02b1 0x1654164454d8b22 0x153e2f584788593) (w 0x14da23cc5ef08f1 0x182c29645378c32 0x14962f885248a5b 0x14e2297c5d10a5d)) (q (w 0x163429845398ba2 0x163630885d48a63 0x154a2c8c6110b35 0x184c2eb45538c22) (w 0x141630985048b2b 0x15322a3c6130a8d 0x180c283454d8c26 0x152630185488a0f)))) (q (q (q (w 0x146a2c9c6030b25 0x17b4001451b8bda 0x152e2f6854a8007 0x1472164c5ed0591) (w 0x171c286451d8b8e 0x165e2e385968a1b 0x156a29ac57f0a69 0x15fc287455b8afe)) (q (w 0x103415d81548a1f 0x1036161840682ab 0x422bfc2c30021 0x1cdc008459b8d32) (w 0x174639f80108b8f 0x422eac6790021 0x1cec00845d78e86 0x17b631980108bd7))) (q (q (w 0xe8e1d683a30b2d 0x1e622f7c10d12a9 0x2fc24e45f18f92 0x17c0cd46038192) (w 0x18462dd813c8c17 0xe62309c50d0ac9 0x1b5a30cc4d11072 0xe8c0ac463388e6)) (q (w 0x24be3d184d28cf3 0x1a3c4a0c10b12b1 0x11bc47449498cde 0x262e23986d892ab) (w 0x128247fc38511fd 0x12024c6c49d070e 0x16ec1e9498f88e2 0x264e06e850e9323)))))))) (q (q (q (q (q (q (q (w 0x14424cac13f01c2 0x12e44b24997851a 0x203e40782aa9333 0xaaa4cdc27b09e1) (w 0x1e94269499d83a2 0x12040e88431055a 0xd6424f47a5890a 0x11940e8880e933f)) (q (w 0x203e21a8481090e 0x258629f83b112c1 0x1e7a4d0c29909fd 0x162c15449a381c6) (w 0x269e40f83ce934b 0x3541e788650731 0x18624d4c35f0762 0x16ec1e7461981b2))) (q (q (w 0x26b623284849357 0x269c27749af89e2 0x123422784ea934f 0xf3a227c8490796) (w 0x26c627785ef0916 0x13ba4d9c7950551 0xa6c27e48119022 0x258606a8960936b)) (q (w 0x424dbc0d90731 0x7a43ed49b98056 0x186611d86189377 0x17824dec4a30919) (w 0x3544a349bf8b2e 0x3541cc49c18762 0xaa446384d09387 0x16dc41b858b0c0a)))) (q (q (q (w 0x119c2cb85e6938b 0x63a4e4c1ad138f 0x12324e5c5470bbe 0x273e1cb89cd883a) (w 0x274610f848b09a1 0x1e4c3d185810b49 0x128c27049d38a7e 0xf8408689b093ab)) (q (w 0x42c1f083ce9363 0x276626184f893af 0x120a192c32508b9 0x20141ff49db933a) (w 0xd1c4ed89dd8b12 0xa7436484390902 0xf5423784ff04f6 0x12024edc3dd0cde))) (q (q (w 0x13e419489df8872 0x169c1b349e188de 0x23a419488c88b4f 0x181c27f49e3892a) (w 0x56c215460787aa 0xfbc1f882d293cb 0x14ec33784ff07e3 0xf2a4f3c6cd0216)) (q (w 0x10141ac845d0606 0xe2447d49e984c2 0x27ae42484ea91f7 0x13ac27781ad08cd) (w 0x17962f2846693db 0x1334275843111b5 0x27c61ac83ce93df 0x120a4f9c155091d))))) (q (q (q (q (w 0x5624fac48505fa 0xab436449f7851a 0x27ee40283fa93f3 0xdb24fec40508b9) (w 0xdb626684d30422 0x1a3a4ffc16d0459 0x28060a1864d01aa 0xe5c1cd80a906d1)) (q (w 0x28160c784cc9407 0x281210dc21b03e1 0xfb2503c54d0bbe 0xaaa2c9c5930b86) (w 0x170e14684ed0352 0xfea3f8c7f109dd 0x282e1548a09900e 0x27b2506c9a50ba5))) (q (q (w 0x8aa2f3c5970bce 0x15540b149ed8496 0x10bc17c842a8aab 0x1556286855485f3) (w 0xfea507c28111f9 0x1f4c4644a1187d6 0x8c446f47d388d2 0x5862a981609427)) (q (w 0x4ea50ac20104f1 0xbfc3f94a17901a 0x8ec10f4a1985f6 0x286e0f481f90d8a) (w 0x9da50ec5810559 0x28860cb8a1f823a 0x13ba511c2d50851 0x10dc4c74a2584f6)))) (q (q (q (w 0x1e8c4f74a27859e 0x55424649ef9092 0x14f443189d69453 0x276623789d89457) (w 0x1f3a516c1f90451 0x74444a47cf8462 0x162c42482ab09e2 0xd1c1fe85d30b96)) (q (w 0x128c26f480f901e 0x155e2ab8150912b 0x13e2407c435101d 0x80c1174a2f88de) (w 0x28ce1cf84e09463 0x117251ac23109bd 0x10fc1694a3788d6 0x10ee21d84289473))) (q (q (w 0xb4a51dc9590d89 0xe6251ec3bf077a 0xe344774a3f9242 0x1e42477c43512ca) (w 0x138a3c8c3890652 0xa0c1544a4184aa 0x291614182aa9487 0x9cc13b80bb0401)) (q (w 0x292606a8922948f 0x26f2525c1f7045d 0x93427149bd82aa 0x120c0c084e2949b) (w 0x1fca527c4690882 0x102422e4a518862 0x295614188fc94a7 0x13ba52bc347090d)))))) (q (q (q (q (q (w 0xa0c4074a599136 0x289e17d8a2694b7 0x4ea4d2c27b1349 0x7e413a4a5d81a6) (w 0x13ac1a388da94bf 0xf6c2e4861507f2 0x236e14582a887f3 0x126a530c181090d)) (q (w 0xa244d846038c06 0x11cc21a86d69363 0xb1c16d4a638db2 0x29428787e10b3e) (w 0xf2c1e7802300a2 0x27aa052c399072e 0xc22163c5cb08ca 0xb4a2cfc84f0b42))) (q (q (w 0x9544fc45a1897a 0x16544de49eb8462 0x26f620a854f12ca 0x27e61af85c90be6) (w 0x95436489970551 0x128c25584e10462 0x1b2c36a85e70a86 0x128c48045e78d5a)) (q (w 0x179c18e8a6589d6 0x26da2f3c44707fa 0x50c4a449b78756 0xe5c01182da9293) (w 0xd7c0524a678732 0xfe64bb83f8814b 0x25de2e589ef0b99 0xc741fe49ef87f6)))) (q (q (q (w 0x286447d83c094d3 0x18141fc4a6b88d2 0x20dc2f989ce87f3 0x273e1af84a507f2) (w 0x153c2f985951451 0xd7c25289cf07f2 0xc0c20a8a528a9f 0x273e1858a368b2b)) (q (w 0x13ba514c7fd09dd 0x1ebc1fd4a37894a 0x29b62a6859c8f5f 0x4fa537c48b043d) (w 0xc0c5294a7181c6 0x2942ca83ca94a7 0x16e441b844706be 0x27a603289e88b2b))) (q (q (w 0x12c2539c2050969 0x127a53ac5970bfe 0x10b253bc7991262 0xde453a4a798862) (w 0x85627884eb042a 0xb5411888e30859 0x36425c839b09be 0x29ee367864d0786)) (q (w 0x22ea512c4a31449 0x10fc4c748bb869e 0x1f7253ec2d306a6 0x29842714a7f9212) (w 0xb4a541c4351503 0x2a162348a1911f6 0x2a1e464838504c1 0x259c543840711fd))))) (q (q (q (q (w 0x1b341a7894505a6 0x12dc26e843f12ca 0xb3c16883c0880f 0x9a43f381f2928b) (w 0xc22a844b0ac6 0x45c070807107a2 0x2a449647e78fba 0x1f5c08b87990fce)) (q (w 0x1f9e21c891c8153 0x239a498c9310d89 0xe6a473c405086e 0x1ebc2694a8785aa) (w 0x20dc2dc80a49513 0xf3a052c3fb0b92 0x158c0f846118c22 0x38c25580030926))) (q (q (w 0x11942758023083a 0x165442483970732 0x17242e588370be6 0x2940888115022e) (w 0x111c1af892d07f6 0x11742328a6483e3 0x16e442483cb0606 0x1f82255c5c90b96)) (q (w 0x37408a8a65862a 0x4fc09e83cb01c2 0x179a545c7930b72 0xd322f3c5810c2a) (w 0x2a2c1e583cf0222 0xff42f3834d8b72 0x1b5454184090956 0xe9c1d083ab0c9a)))) (q (q (q (w 0x1b2c35681f1073e 0x1b6c367835f088e 0x179e34786d10dbe 0xff44fc84090955) (w 0x7c41cf85e7068e 0x1b4c35686cb088e 0x1b6c1af86df0d1e 0xe5a2f3c6cf0da2)) (q (w 0x298c41b86d71446 0xd7c1fd85c908e6 0x16b431949f98db2 0x102c4fc839f1447) (w 0x1b4c36685e70db2 0x179e36786d10db6 0x17cc1e584510919 0x12941fc854f0b72))) (q (q (w 0x1b4c2f386dd1116 0x1b4436d835f0dbe 0x239c4f443f98d9e 0x179e53084de8a9f) (w 0x120423284eb0946 0x21241308353087e 0x25ec32648e78b96 0x38c06a86c70d8a)) (q (w 0x24b41cc81170196 0x172441b88e706b2 0x16b24bdc6df07f6 0xc644cd49e9880a) (w 0x12642cf86c704ea 0x12ac0818115022e 0x21241ac83cb079e 0x17242e588e70b72))))))) (q (q (q (q (q (q (w 0x126622386cb0daa 0x1254255c9cf05a5 0x16044f584e10972 0xd6424281d1069a) (w 0x2a0421f826100ca 0x193424c83fd068e 0xe7c1d383a10756 0x1b54366844712f6)) (q (w 0x19636f86ad0d96 0x35425c8a770d89 0x1b3c32683c314f6 0x27ac44a84ea869b) (w 0x247c24081d108ca 0x1b341de8a7d069e 0xe0c1a644998dbe 0x162c51384990786))) (q (q (w 0x20dc2e9856f0f92 0xfec2e588490b92 0x1b6423986d714c6 0x1a3c36883f900ca) (w 0x29f21a6c6d30d9e 0x266424cca83069e 0x1b3423986d7069a 0x1b441fc80650db2)) (q (w 0xd3636986cf0d1e 0x137436b84b90931 0x1b643668a6308e6 0x1b3c032834d073e) (w 0x1b4c1fc86d10d1e 0x684283855680cb 0x9a413280e1009e 0x1f7408b879907a2)))) (q (q (q (w 0x185c36281f90d8e 0x25dc251849f03d2 0xd641b0826106a6 0x14643e486ad0d96) (w 0x153c36b84470ba6 0xd361fd85c90b72 0x1b1c36287cf09a5 0x45c06580e30832)) (q (w 0xd344968399072e 0x16e441b854f0dae 0xfec2e687a30b92 0x38c4a48904869b) (w 0x45c36381f90d8a 0x289424f449983d2 0x35450d454f84ea 0x1b1c2a784990c9a))) (q (q (w 0x1b1a2a7c103022e 0x127c03d81f90152 0x13ac28384a30a42 0xc1c22586c501c2) (w 0xf444ac813d0276 0x1b2c1ac83610a9e 0x15bc3e484890d5a 0x17242dc85d30a32)) (q (w 0x2a61fd85cb1092 0x1b1427881f91155 0x45c071844b0d8e 0x24b41cc83cb0206) (w 0x21241a686d90152 0x17242e588370b72 0x19436e888b07f6 0x1b7c34786cf0da6))))) (q (q (q (q (w 0x1722032c3f90da2 0x294a054c3fb0b2a 0x16e42f983cb137a 0x13821a6c4470db6) (w 0x10244f589cf0b42 0x121421a843f03a2 0x17241fe83470fe6 0x11a4366834d0b02)) (q (w 0xe7c1d5864d1116 0x1ab436584690152 0x2a636786db06be 0x9d422881e90925) (w 0x16e42f986c70796 0x1724081853b022e 0x17fa1a6c3fb125a 0x288c44543f98b2e))) (q (q (w 0x1b64205834d073e 0x1b3436d835f0152 0x2a6368868f0d9e 0x23ec0fd80c904c1) (w 0x93c270822b1432 0x4ec362864d0196 0x13ec29d8959121a 0x11a436886cf096e)) (q (w 0xd4c22187f2869b 0x1f4c4f188ec8a9f 0xd641e6830308ba 0x16e42a7826113ce) (w 0x1a3c36683fb0b92 0x1b4c05484690da2 0x16044f543cd80ca 0x1214270879303a2)))) (q (q (q (w 0x101c25b834d0c9a 0xf341cf888b0756 0x2a434786cf08d2 0x24c21a6c6d300ca) (w 0x7a406a87b70f32 0xf344cf8398879b 0x8c451e864d01aa 0x1b5c26e84df13c2)) (q (w 0x11cc53187c9106e 0x1b341fd85d30b92 0x13721e6c4b70db2 0x12dc1e6839f14c6) (w 0x35450d82d6879b 0x11540fc897485af 0x12644ac83d10d8a 0xb5e0f482d70c9a))) (q (q (w 0x40c29d8117126d 0x127c11888dc880f 0x1b1406583590456 0x101c4ac813b079e) (w 0x14642dc87a305ae 0x17242e687c90ade 0x1b7444583fb0ba6 0x2a41a686d9079a)) (q (w 0x1b4434786cf0da6 0x664231406580ca 0x13341758a068153 0xb5e2e4860507fe) (w 0x10b21a6c17712c5 0x101e0bb83cd85be 0x1b4c36f83db0da1 0x9ec155449980ca)))))) (q (q (q (q (q (w 0x16560bc842c8aaf 0x117422f830f0331 0x17fe23486070b43 0x164453346078812) (w 0xa744be4617909e 0x128c24846ad84f6 0x162c0e886ac8d8f 0x123421c85fb0906)) (q (w 0x232420084ff0946 0x19bc1ea85ff08d2 0xd7c369806507ba 0x126436886db0d9e) (w 0x1b4c03284990c0e 0xd1c16c46078da2 0xe5c41885cd07fe 0x10d4214842b05aa))) (q (q (w 0x1f3e16889d88f6f 0x280445c816d085d 0x185c16a82e709a6 0x20dc3d18399072e) (w 0xd1c1ff85c90b9a 0x1b7420a86cb0daa 0x5e421542e78f6e 0x1ede21c84870c2f)) (q (w 0x19bc1eb83d905ce 0xd7c369806507ba 0x102c36886db0d9e 0x1b6431986cd0c0e) (w 0x95c27142e78c0e 0x17fc24c4607887a 0x10244c580650da6 0xeac32686070dae)))) (q (q (q (w 0x1b3c173839f1116 0x10ea173c6d30da2 0x153c130443b85ba 0xf542ff88c9092a) (w 0x19424c82e70da2 0x255416942618da6 0x25640658970892b 0x14ec0bc81810276)) (q (w 0x16522a7c3d509fa 0x153c25d82d305ba 0x153e21c86cd090e 0x13f429d816d1475) (w 0xce4169842d0976 0xf54366854f06a6 0x14ee21c868f0d9e 0x128c25b82d70db9))) (q (q (w 0x121c0e886ad09fa 0x16042e483ff068e 0x276c21c853b0f26 0xf5436586d5082a) (w 0xf5c1ec849905ce 0x1b4c03283dd0cde 0x1b4413086d90c66 0x98625b890080cb)) (q (w 0x1b4c17384991116 0x1ee2032c065073e 0xd7c1cc42d7868e 0x12661af839685cf) (w 0x9d229dc4a51051 0xd7c4a3454f8fbe 0x21941ce45ff81aa 0x205413346078796))))) (q (q (q (q (w 0x193606a813e8c67 0x1ab627c879109b9 0x13e236ac0d30ad5 0x1b5e237848109ae) (w 0x256236cc25309c5 0xe2c26247d39356 0x1aa455c4df112b 0x2e40084327864e)) (q (w 0x129440848b9805e 0x239e0cb82769023 0x23f2476c3db14a9 0xdec107490583a2) (w 0x49c09281a7063e 0x24c61f58952841f 0x23f249bc49f0de9 0x1bda4a4c28f07d6))) (q (q (w 0x64c13c49538482 0xf6c4048a4492ab 0x25d62bd846092e3 0x72a4bbc40508c5) (w 0x25f6133897b8316 0x30628185270181 0x24de25184a5126d 0x262e1dd82411415)) (q (w 0x143a4ccc4770de1 0x236a4cdc10f0226 0x84427748db847e 0x1422108c28b0552) (w 0x1fb452249bd83a6 0x45428647ed8506 0xf7450749d98222 0x9f411e82a893b7)))) (q (q (q (w 0x27860e98158847b 0x1b124f1c3db0dd5 0x1bcc444847503ba 0x1be417d82ff0fe6) (w 0xb6421649e393c6 0xbfc17d89e78de2 0xc0c3d649eb85ee 0x9dc0818929027a)) (q (w 0x1b843e485b90326 0x9ec14185d30b92 0x77c37188fd07f6 0x121c34886eb03a2) (w 0x1bcc36287f30df2 0x278c4f5847308ee 0xbec17b82ff073e 0x11cc4f347ad8dda))) (q (q (w 0x11cc37884390de6 0xf6c4f749e38de6 0xf7449649e7894a 0x1a440f886e893d7) (w 0x1abc37286ed07b6 0x1bac37a89e3073e 0x102419288c893df 0x29ac192c43509ae)) (q (w 0x1be43f98469150a 0x135e4f186e713de 0x1fcc23483251509 0xe2c1c1849a864b) (w 0x27e60bf81c893df 0xe0c24d845b11a1 0xd0418582d30716 0x11dc36287ad0dce))))))))) (q (q (q (q (q (q (q (q (w 0x29fc3704a018de2 0x127c37c87df07b6 0xb441c58383150a 0x1182503c39f0dce) (w 0xb4c23584850386 0x1bc0438089140e 0x1a443768a01068a 0x1b9c37884770d8a)) (q (w 0x135c37589e30f5a 0x10144f784aa9403 0x1b9c26b8a01140f 0x29226bc9e30f5a) (w 0x2040e649e387b6 0x283e0c982769403 0x232437489e30df1 0x105422386af0dca))) (q (q (w 0x2866204846293c7 0x64c42e847d0395 0x7a40a882689437 0x1564278849f050e) (w 0xd7c28683190dea 0x1c403980dd0fc2 0x1f743cc896d079e 0x212450d86e1022e)) (q (w 0x172c3e485190b72 0xf6c1ff85d30b92 0xd5c464862b0df2 0x1abc37284770d8a) (w 0x27ba2acc447068e 0x2a1437c4a1b880a 0x286c4f186f49447 0xcf437485590de2)))) (q (q (q (w 0xe7c1c58383066a 0x1a4437384d70f22 0x1b9c3f445598dda 0x135e2ac84d70f5a) (w 0x15661af89070f31 0x1b1226bc4d70dd5 0x11cc378847510e6 0x73226bc4d70de6)) (q (w 0x11fe216842508fe 0x1fa637a89210931 0x11bc37187ed0df1 0x247c24081d103be) (w 0x1b9c16983c1086a 0x27bc37a49078f5a 0x1be44c789e70846 0x248616884d7073e))) (q (q (w 0xf144f7840108ad 0xe5c24c83fb0dea 0x15e42f185b5100a 0x119413d82670aee) (w 0x1bdc49088fb09fa 0x241c1c4838b077a 0x1b8408b89270c9e 0x62c0ca81910de6)) (q (w 0x1bac16a839f11a2 0x143d6833905c2 0x135c37480870dce 0x135c19f86ed0d22) (w 0x2a1419287ce878b 0x2941ea83db0df2 0x1abc37286e70dea 0x1bb450386f3073e))))) (q (q (q (q (w 0x1bcc3d686e70dd6 0x11dc37886e908ea 0x1fa2192c3c50d8a 0x135c16a839f1436) (w 0x1bb416986eb0de2 0x1ba41928347069e 0x1b1423a84770de6 0xc963d686e7078a)) (q (w 0x45c3f684950df1 0x7440ef86e30dd6 0x121434886e10316 0xd3c235885d08c2) (w 0x1b9c37884770d8a 0x12021e2c30b05a2 0x273c1a7846b0846 0x12641af886688af))) (q (q (w 0x1eb422b83c4892b 0xf6c0f843c589ae 0xe7c35786e50dda 0x288c37486f50dd6) (w 0x262a0f8c6e7078a 0x7c434844578506 0x15de1ed83fa83e3 0x13c40d480af0969)) (q (w 0xa0c5228265125a 0x12d61ed8211022e 0x178e27888ad0555 0x8c426d84d30ded) (w 0x1194278827b0562 0x77c24384850862 0xcc0e744db873e 0x64c13987df005a)))) (q (q (q (w 0x12d42f186e104f6 0x1bbc37384db0dc6 0x162c1ed848909ae 0x172c42485d30a32) (w 0xe7c2bb85cd0f46 0x1be419284d70672 0x1bc423b86c5150a 0xb4c37581f11436)) (q (w 0x1a441e286e70f5a 0x1294514402d8dda 0xcbc4c383c083e3 0x1b9c1c4879105a6) (w 0x1bcc23986f10f5a 0x10e424343c1805a 0x1bc415581d1078b 0x12d601686f308e6))) (q (q (w 0x7a40fe82650dc1 0xfec37a83c7093e 0x20dc4028499072e 0x12d42c085890ae6) (w 0x1ba416a839f0dda 0x11cc37882df107a 0xc9426b802d0de6 0xb4c1c1838b0dd6)) (q (w 0x732192c6e70f5a 0x77c24384270686 0xf0427e8470884f 0x1b9c3d682d30716) (w 0xc9413d89df005a 0x11cc37884270dc6 0xb437984750d8a 0x135a192c94509ae)))))) (q (q (q (q (q (w 0x77424343c18672 0x11cc3788435084f 0x11d436283c1064a 0xe3a016c02d0de6) (w 0xe3e037832581aa 0x13aa1e0c1e10399 0x5a421544b587b6 0x136e141853a89af)) (q (w 0x178e1e98865072d 0x9d21fcc3f906d9 0x5a40e446c583fa 0x9dc05d82728f5b) (w 0x1fa621a842c8f9f 0x123a433c10b0279 0x56c45748ad83da 0x10a6214842f0862))) (q (q (w 0x128247dc0b70021 0x64450a490783fe 0x25160b9822c9243 0x18da4f1c17f085d) (w 0x18e24f3c1d506ae 0xfca503c1d506ae 0x9b427e84fb065e 0x7b4248432f893a)) (q (w 0x288e2fa8490942b 0x28962c0855d0439 0x137a513c4350855 0x16b40bd8a298716) (w 0xa343de4a3b8856 0x255e444895694a7 0x180a52ac43f0901 0x24044f78a63896e)))) (q (q (q (w 0x38c1cc4a77896e 0x24044f7860294f7 0x29fe071856a94fb 0xac02c87cf0b35) (w 0x26e2541c1cb0392 0x26e60e581c900b2 0x26e2545c35f1259 0x130a4dcc2770f9e)) (q (w 0x130e27f84fb071a 0x2a360b880e7045d 0x2a3e24e898d098d 0x10ba3d7c7af09a1) (w 0x10142154a91880a 0x6040bd81c89527 0xe161c280c8952b 0x2a5e1ed83dd0d15))) (q (q (w 0x1be254cc4690905 0xfac3b24a9b87b6 0xb9a54bca970cfa 0x21242bd45b18b62) (w 0x2a7e0c98462953b 0x223a4cfc4a3133d 0x64c54a488f952e 0x1b1405e849e9543)) (q (w 0x7240c988969547 0x2a9e0ba81cc954b 0x64400881671401 0x1f40084a018d32) (w 0x1a6450081cb0102 0x59c04081c69403 0x2894153408183b6 0xa401781cc838f))))) (q (q (q (q (w 0x8a4554c8fb144b 0xca41f94aab845a 0x1a8a194c38d07e2 0x11d4239806502e6) (w 0x2ab60c0848287e7 0x2abe0e6805b0339 0x2ac60c0817b152a 0x86e10280a70435)) (q (w 0xb4a559c2990561 0xca427f4ab5931a 0x10d4241432989f6 0x2ae623986a2956f) (w 0x240427184f31559 0x11045304aad8882 0x2af634c87911577 0x2af426f84f30901))) (q (q (w 0x110434c8aad0f22 0x2ab623986a489e7 0x78c5594abd9532 0x2b0645d8486957f) (w 0x5ec55cc42b1571 0x293c27186a50816 0x2b0e25b84410d32 0x139435181811579)) (q (w 0x13962208ac312ca 0x2ae255ec46909f5 0x179c25b840b05b2 0xb6634c87f30d4a) (w 0x9ec34f882707fd 0xd1c1cf86990652 0x78c23e869505f6 0xaa223ec2d903a2)))) (q (q (q (w 0xffc2e9858b146a 0x1a5412984de904f 0x12f427e827b104e 0x120c23782d30d3e) (w 0xd1c1cf869908fa 0x110427282d905f6 0xf6c34e42d989e6 0x1eaa272c3fb08fb)) (q (w 0x2a217bc2ff05ee 0x5b40b481ff0016 0x1a6450d84aa89e7 0x12aa413c2dd080a) (w 0x259420286990972 0x180a255c2dd104e 0xc2c4fe846d098e 0x10aa413c40505a2))) (q (q (w 0x118c4a6843909e6 0x1eda279c4050d32 0xb4c4c684f30666 0xb7c16e84ab104e) (w 0x1862255c4050d32 0xf5427f44f38762 0x1eac20289e28c33 0x138c35444ab8956)) (q (w 0x181a3dbc39f0752 0x222c369482786be 0x1bdc1d8864e9117 0x28d612484e293c7) (w 0x2ae61d483b10cb9 0x2ae433383ab0edd 0x1d2c1dd86589587 0x2b0e5618755158b))))))) (q (q (q (q (q (q (w 0x2b1e33283ab0ed9 0x80a02dc05b0391 0x80e1168229016e 0x73202ec19500b9) (w 0xcc4035405b80b6 0x2b2e25586a69593 0xe2c4ab4acd8d46 0x255e271889709be)) (q (w 0x2b3e0c1817f0399 0x2b0a568c441112d 0x1032569c39f09c6 0x64447d4ad582d2) (w 0x168a56bc27504ee 0xb441e145a38ab6 0xb0c20542cf859e 0x22e616088b88817))) (q (q (w 0x2b1202bc057064d 0xd4c52a43279572 0x169e15c85a69573 0x292253ac41314e9) (w 0xadc2cf4a498756 0x3ac00380ec8b3f 0x3b60fe8aa281d7 0x1ea490c00b1241)) (q (w 0x2962290c5070a42 0x2abc0e44aa3851e 0x340078822958b 0x2b6e0ad81cc95b3) (w 0xa41164add80de 0x10c416a887495bf 0x23fe47f860295c3 0x21844fe80630331)))) (q (q (q (w 0x218621a84de80c7 0x2b8e04480870b35 0x1db43ac82e70e95 0x2b9e252875695cb) (w 0xcc44c74ae98ea6 0x2a0c13b498f8902 0x2d408f4a838326 0x275c40f84ee95d7)) (q (w 0x1b6198806c903f 0x2682305c60b04e9 0x78c46b49a188d2 0x2bb622c848291af) (w 0x28b4547816d0819 0xf843b04aef83f2 0x15f62a5857c95e3 0x2bce37a84a50ded))) (q (q (w 0x47a57ac25310bd 0x1863e7827700c2 0x26e257bc0d505cd 0x4142874af98326) (w 0x1f442cd4107820e 0x25ac2704afb910e 0x7840e54afd9092 0x8ac05a827895ff)) (q (w 0x28b4017822a9603 0x9ec139402f83f2 0x2c161d882e69607 0x2b7a583c0e70201) (w 0xbec271402b8056 0x7e426242fd85fa 0x2c260ee81c895bf 0x2b3a580c1f71601))))) (q (q (q (q (w 0x5cc1144b0b8056 0x2c3e41b82e6961b 0x1a7a588c26b0561 0x267c2774b1387d6) (w 0x7c41fd499f879e 0x1a940c98b0883e3 0x1a8c23b84730d1e 0x1ffa58ac17f0872)) (q (w 0x120c2438465068e 0xfac13d81e3162a 0x19ac14c86ab0d3e 0x12ac35247ff852e) (w 0x22542714b158d4e 0x2c6621e8b1789be 0x3644574b1b84a6 0x87a457c23b0762))) (q (q (w 0x28ec4754b1d83da 0x1ef2475c4350b5a 0xc8c0d582f10742 0x25415583ff07fa) (w 0x14942c085c90126 0x8b204ac5410f26 0xbc612581ab82ca 0x121251dc1e30561)) (q (w 0x11d43be4b1f8652 0x42433e4b2188ee 0x2c9609e87dd1647 0x110426f84f51239) (w 0x12dc26f4b279476 0x2c8e08b8b229653 0x2c9a595c4730e11 0x1b543744b2d84a6)))) (q (q (q (w 0x34c32c4b2f8cb2 0x3543804b3181c6 0x1ba2599c6510d26 0x2cc6598864f01aa) (w 0x121a59ac0750fb9 0x7541554b3786ae 0x88259cc71b0c72 0x42452e4b3b81c6)) (q (w 0x2cfe11b82a8967b 0x19fc4408a2b0275 0x882515c7590286 0x15d428982670372) (w 0x1e7a5a0c53d0a7e 0x28525a1c1d500ea 0x217c3694a1586be 0x217c4464b4588ee))) (q (q (w 0x12fc45d87f2968f 0xfec2518a32897f 0xb344b74a3389de 0x207a4b7c2c30582) (w 0x127a1f0c28f07c2 0x18cc1e8481f83f2 0xe6c00c88a28c67 0x1724298883701ea)) (q (w 0x262c1fd827f0ba6 0xffc29685cc9693 0xfb4061831b01e6 0x266c28185c50a4e) (w 0x424089810f022e 0x4fc3c9852a87db 0xfb400c801f01ea 0x27141cc839b06e2)))))) (q (q (q (q (q (w 0x3545a483d50eca 0x45c3ad872d0d6e 0x16aa1f6c10f0226 0xe6c00f83691336) (w 0x1e4c41b813f0732 0xa0c29d82a90b02 0x43c5a483ed07c6 0x1adc396875b0226)) (q (w 0x3ca087c0d5022e 0x20a42c282170a5a 0x354087827d047a 0xc9c08b87490eb2) (w 0x20ac117410f81e2 0x1e4c2b9813b0196 0x9f411e858102f6 0x8be15180f104b2))) (q (q (w 0x149c17680c301ed 0x13428785030a86 0x201409e826707fe 0xf5c3c985730a5a) (w 0x16142c483dd07b2 0x334154898b0b02 0xbac3de425981a2 0xf5c27e84a309aa)) (q (w 0xfec1ff83d507b2 0x16142c487a3100a 0x237427e43ed8462 0x228a26ac23107aa) (w 0x25b406680d1009e 0x1f242dc813b027a 0x17161fd85d30b92 0x73428180770d9d)))) (q (q (q (w 0x334068806f0a12 0x1f2409d813d02f6 0x7442e284d50c1e 0x9fc3ab83ed055a) (w 0x1ca4118827b0506 0x1e5a068c6b50e9a 0x1d2406882a904b2 0x1ca43a686b50e96)) (q (w 0x43c11780f1064e 0x1ee2068c4c90462 0xb2401c86b90692 0x30c294851b0a96) (w 0x28c15c828104fe 0x103c1c082f30032 0x3cc1cc839b0552 0x160426984d101ea))) (q (q (w 0x1e4c3d1852d1062 0x34406a890d0a7e 0x8c4193810f045e 0x73201cc0f10992) (w 0x11d436740a382ce 0xff41ee874881a3 0x8be03a813c821f 0x165a12cc0750d35)) (q (w 0xa2c4cb43ed87c6 0x146e23b86ce89ab 0x17161f383e30a85 0x13aa1f6c3e707d9) (w 0x39c11648dd94d2 0x29a62448202932f 0xaa24b1c17512c5 0x10e426b4b49907e))))) (q (q (q (q (w 0x2d2e08d880289af 0x22b25a6c48f0ea5 0x13b2456c75315d2 0x154c0b1489b9136) (w 0x154e0a1867a82c7 0x1d3a5a7c4770e9d 0x2d4e3a88b5188e6 0x1d425aac0891161)) (q (w 0x5c40e64b5788e6 0x6a44e3402b8056 0x13c41b7831505d2 0x18541e783fd07f6) (w 0x15e42b985bf100a 0x45c3f682670c66 0x1d245acc28307b6 0x62c3a6872916b7))) (q (q (w 0x45c3a44b5d8e2e 0x2d862b9826716bf 0x227638b883f113a 0x37c110801d027d) (w 0x15742b982671336 0xedc2c085c50f26 0x20fc41482a914b2 0x1ad43a687290eaa)) (q (w 0x2d8e38b82830dd2 0x17925b2c169144d 0x2d743a545498a92 0xa0c44e45e58d36) (w 0x225a44ec7170316 0x7745aec41510e2 0x111c273889d16cf 0x1274223840d0d36)))) (q (q (q (w 0x2d4244ec7010bca 0x62c2738b6316ce 0x22743a584a3088e 0x2276380869b0bca) (w 0x2d2638b82831691 0x21c45ae81c10855 0x111c27384730e9e 0x98c2b985811692)) (q (w 0x22743a9840b03da 0x1ba40c585e5088e 0x70638087170506 0xc0c3a481171251) (w 0x22761ed87488bcb 0x11842328b4989e2 0x160c2dc88490bca 0x1d2c14182a90b02))) (q (q (w 0x1c5c41f869b16bb 0x11ac185846096c7 0x138c25c8a388617 0x19641858a3d09c2) (w 0x1cac5ae8231046e 0x1ba45b187510d36 0x1d2a51cc7510e2e 0x9942bc85bf0bca)) (q (w 0x10242318749022e 0x2d763a981ed0506 0x840aa899b0bb1 0x1f8c58e8265115a) (w 0x1ca42ae85730be6 0x7b414184e70d6a 0xc844e340218ea6 0x13b40d4837705de)))))))) (q (q (q (q (q (q (q (w 0x1f9426884cf146e 0x842c086050c2a 0x1ca43aa883f15d2 0x1c5c14184e70e9a) (w 0x203a010c6e90ea6 0xdde14182ef913a 0x2d7420a80210e96 0x1a6c37487510e2e)) (q (w 0x11345b047e59472 0x21241418b490506 0x1c5c14182a90b06 0xddc3a748ad8e96) (w 0xaa4456858086ef 0x109a456c7170506 0x218443884b91176 0x1d3c4568231107e))) (q (q (w 0x1f9434d872b08e6 0x16ac2548364915b 0x45c4cd848f0926 0x99406d80df08a6) (w 0x15cc2f98b1d04c6 0xa0c15485810aba 0xbbc3a5436583da 0x1ad43948365107e)) (q (w 0x1ba43a987170506 0x7043f288ad16a2 0xd9a0e0c69b0e02 0xf441e985ab07be) (w 0x37c02684550a1e 0x1e643ee826701b6 0x45c3c985730b72 0xd961ed880e85df)))) (q (q (q (w 0xd9e250898d0191 0x14f21efc15b0445 0xcf43ee8485153a 0x13c532445380de) (w 0x1f741fe80db01be 0x15e428b88050f32 0x72c0c582670c66 0x1d2c0ef83db08a6)) (q (w 0x45c35a874f08e6 0x12a617485a688a7 0xd241e784ef06f2 0x18d41ed83fb07fa) (w 0x7ac3a680850e96 0x218c42485c904ca 0x1f7429e87930aea 0x1d2408b848900de))) (q (q (w 0x128c4d341eb8d36 0x169e250849d06b2 0xd1c319c425090d 0x17240ef83fd039a) (w 0x169c202875105de 0x122435a872907b6 0x114c0f5874b022e 0x118a0f5c69b0e92)) (q (w 0x7ac38042ef832a 0x1e620f5c1c10dd2 0x852229c3db1212 0xed41a48849138e) (w 0x285c29e83270772 0x1964598879908a6 0xf6c0a281430c6a 0x1ca43a784730e96))))) (q (q (q (q (w 0x12a21dcc1170e9a 0xfec1fe831506de 0x218c2e48929079e 0x200c29e87930136) (w 0x1bc04380890fba 0x12a61ed81170e9a 0x169e3cc81431661 0xd641e785c10f92)) (q (w 0x225a3f2c1170942 0x10140ef81cd084a 0x1d2c1ed84a90fca 0x1d241dc848909ce) (w 0xa1c33d869b0912 0x70438081eb0512 0x2124431899e83d7 0x99c037897a8fcb))) (q (q (w 0x1bc0e648ad827a 0x267e55787ac92f7 0x269e3e485191159 0x13c18a844b0fc1) (w 0xff427880db01be 0x18543cc87dd1252 0x15cc28b85bf100a 0xf6c08b82650af2)) (q (w 0xd74174859e9473 0xff40298455062a 0x9a449483cf07f6 0x1e4c2ba88630b92) (w 0xa2433d85a70a7a 0x1ad43a683db1472 0x1d2c08b86e903da 0x1a6c3a987490e02)))) (q (q (q (w 0x7060e081eb06bb 0x7ae35a8a390e91 0x7040f484558dd2 0x1d2c38087170506) (w 0xba44504a398d36 0x1141c0809d0036 0xfec1fe84ef063e 0x49c092813d0276)) (q (w 0x14e428b88050c2a 0xfac13285790ae6 0x11e2532c2890212 0x212410a85970896) (w 0xba41da8327082a 0xee429e8a17062a 0x169c1ed891308a6 0x1d343948749022e))) (q (q (w 0x50c5988659035e 0x19ec22a82870d36 0x1ca43a686b514ca 0x7040f484890d36) (w 0x28e41ae8a390e02 0x15cc45641c18e96 0x1104594435d8f26 0xaa41dac231107e)) (q (w 0x10e454c43b98e2e 0x11e65af835c88ab 0xee60ee83b90b02 0x169e27f89f507e1) (w 0x2b1423981690e9d 0x169c456c4690ea2 0xd0c21745a78e56 0x7742d34913839a)))))) (q (q (q (q (q (w 0x1d5c38083b904f6 0x52a1dcc69b0382 0x141428f807b011a 0x99c06d80df009a) (w 0x1e4c2b98925027a 0x1ad439482ab0b02 0x1c5c14081af0dd2 0x74434d867b0212)) (q (w 0x1b5a03dc7010772 0xffc1fd834707aa 0x13841cf8a3d0e96 0xaa4118883f096e) (w 0x1cac1ae85810b92 0xa040e087570e2e 0xee433d81090e2e 0x1ee03d87010d36))) (q (q (w 0x2cf21aec7990e91 0x141614082371366 0x29743c98581167d 0xee4282867a8a3f) (w 0x1ba4380807b0cb2 0x2d5a03dc69b0e2e 0x5a40bf874f1532 0xdce1b984328773)) (q (w 0x120a219c8ad09f1 0x10cc2d384f50882 0x11e42c082a9107e 0x1c5c0e087570e02) (w 0x70445687568867 0x11e60e0875709fe 0x1a6c0ee843304f6 0x13e64ce87168867)))) (q (q (q (w 0x7043ab83b90399 0x160427c813d00de 0x9942bc85170ae6 0x424374875303da) (w 0x1c0438b867b0502 0xee603d869b0866 0x1c040f6807b0ea5 0xc54450407b8dd2)) (q (w 0x36c06f804f06de 0x25b41e783fb07fa 0x16fc40287990fba 0x45c13285790a2e) (w 0xfc43a482e30e96 0x1cac35a874d0e52 0x227a219c3d50d36 0x11428144f98212))) (q (q (w 0x249409e80db01be 0x69c28485058212 0x15e429c8517024e 0xaac154823304ca) (w 0x1ba435a874d0e52 0x13e408483d50e2e 0x1a6c37484330cf6 0x9a440a896c834f)) (q (w 0x37c281804d009e 0x45c09d813d01b6 0x1ad43a687290a12 0xdbc18a87bc809b) (w 0x25b41e783fb07fa 0x14f43c988630b92 0xb8c3a58117009a 0x9f433d83f10e92))))) (q (q (q (q (w 0x1ca40d3827f0502 0x1ba439586b50e9a 0xee41ea869b0e2e 0x7043ab870100f6) (w 0x13e25b84fc809b 0xac40c28a991561 0x1340e08757053a 0x69e49a848480f7)) (q (w 0xf744d388ad0ba6 0xd72171c7010212 0x2b0c1fd85d30f92 0xd763a583d51662) (w 0x1d4a1dcc9f5163d 0xb8c3a4443383da 0x19ec3ab82e384f6 0x1340ef807b08f2))) (q (q (w 0x1ee34d874b0382 0xb8e0a182e30cf5 0xd7417182510561 0x1d5c026807b03be) (w 0x1a6c3a587010382 0x1340e08757165a 0xc7c174884e809b 0xfec1fe837b0a0a)) (q (w 0x145c4028125024e 0x2d6a03dc1090a72 0x179420284630316 0x16e43a8874f0042) (w 0xaa42c0847508ee 0xa0c3a68729107e 0x11dc1bb40218e2e 0x11941a389868383)))) (q (q (q (w 0x128c1cf84ed07fe 0x1d3c438886109c6 0x128c1cf896485c7 0x11941a384ed07fe) (w 0x1d3c4388ab7090e 0x21c44ab8ab6863f 0x821aec74f0e56 0x1c5c367874b0382)) (q (w 0x134380869b0eae 0x1eac4e788ea8043 0x10c459b41c1880a 0x99c03d857886ef) (w 0x87203dc10907d6 0x114c3a4421d8ad2 0xdee0a18ac31662 0x1d34394807b0cf6))) (q (q (w 0x1d2c3ab86e90d6a 0x11e63d188a488a7 0x114e01084530e01 0x17942e087cb0e91) (w 0x29942a98b2e89f3 0x13e44bb875303da 0x1ba435a874d0e52 0x114c0c581bb0e96)) (q (w 0x1d443ab80210e02 0x1b3c23b874f08ea 0x1ec33d4453809a 0x1ad43a687290286) (w 0x8438087570e96 0x1a6c229823b0cb2 0x299203dc6e90eaa 0x13e433d89770866))))))) (q (q (q (q (q (q (w 0x1ad43a687290286 0x196403d818b0376 0x1c0437484530476 0x1d5c3a5869b0042) (w 0x11dc3a784750ea2 0x1ee3aa804d0d9e 0x19ec3a5837b0ead 0x1d5c380807b0512)) (q (w 0x2cda03dc69b0042 0x7ac3ab437b83ce 0x1d3c0e0875303da 0x1ba439584750ea2) (w 0x7ae367847710e2 0x17d42ec84a313e5 0x8c429e851110c2 0x50c32c8b2f0fd6))) (q (q (w 0x1b3c03a8287050a 0xdec31a8a650cf6 0x7043a981ed0e96 0x1ba439587510e9e) (w 0x1ca43a686b50eae 0x11dc03d887103d6 0x134367870108ea 0x863a5869b0042)) (q (w 0x55203dc871166d 0x146a0f5c5090b1a 0x11a40314285809a 0x1b3c23a8751050f) (w 0x872219c021009a 0x1d4c0f681c70362 0x1b3c37487010866 0x10cc3a741c7809a)))) (q (q (q (w 0x6e43f782a6843b 0x8743a981ed036a 0x1b3c3748701038e 0x1c5c41f874f009a) (w 0x12f445d41c7850a 0x11a44c386ad054f 0x10ce3a7872b10e2 0x55424783730925)) (q (w 0x1424288858d0c02 0x10cc3a843738466 0x134367843388ea 0x101453b44538042) (w 0xa1422981c68a0b 0x1b3c23b821c838f 0x10dc25f421d809a 0x13fc27d83ef07e2))) (q (q (w 0x1cac23a875108d2 0x11dc3a7821d050b 0x9ec010804d0d9e 0x1c040e382810cf6) (w 0x11d43a841c78e2e 0x10ce23b8432843b 0x8402686cf038e 0x10de23487e6838f)) (q (w 0x13436784750ea2 0x11dc3a781c70042 0x1432010c04d0d9e 0x7fa026c07900ee) (w 0x12ec27e40bf817e 0x7fe2348484838f 0x1f92229cb310d35 0x1fb225fc3db022e))))) (q (q (q (q (w 0x21dc0e681d10316 0x62c468451b82e6 0x1c043a6872916b2 0x122425484470e96) (w 0x1d3a29cc7010e96 0x14e43a884730a36 0x1c043a481170952 0x843a5869b0912)) (q (w 0x6ec27c89768953 0x1d3c23a87510316 0x1ca423a8b5b08ee 0x12a436787010e9a) (w 0x12a63ab874b0d36 0x204430e81d1134d 0xa0c1ed8117146e 0x1d4c380874b0e92))) (q (q (w 0x6c440844f98eaa 0x11d414183db16b2 0x9e01381008a37 0x13e4367851b0e91) (w 0x1c043a5874d0e52 0x12a434d87530eaa 0x20ac25f44a98eae 0x11940d344f9822e)) (q (w 0x271c0c68262834f 0xde453a81570416 0x212427884ef063a 0x16042c182e90ae6) (w 0xa0c155897111da 0x69c278415787b6 0x16244248805031b 0x2ac53941a78b06)))) (q (q (q (w 0x1f82131c26704c6 0xc740298073014e 0x1e644b684f104ca 0x45c4b88b590fba) (w 0x16e4424874907b6 0x16042c187930ae6 0x7440f082ab0c6a 0x1d2c35a874d0e52)) (q (w 0x111c38087570506 0x18742f28974814f 0x2d644d3818b0b82 0x1ca43a483db022e) (w 0x111c141874b0e9a 0x1b3c3808757014e 0x201423982e2814f 0x9342c185891092))) (q (q (w 0xa0c3a581d10556 0x8425487010eae 0x2014239831e86f3 0x1d2c2c185891092) (w 0x11cc1ae431f8506 0xde418f82a90462 0x1d5c14180a70ea2 0x29e34d84a90e02)) (q (w 0x2514114805b1551 0x934010431f82e6 0x1c5c28dc4a906f3 0x14e423b82e28a73) (w 0x160c2c48849100a 0xa0c3a581d10556 0x29c25487010eae 0x11dc1ae42e38e2e)))))) (q (w 0x29c25482e30a36 0x32c17840a78e2e 0x12a619e81cc85c7 0x1c0412580390cb1) (w 0xe634d87550042 0x15cc3cc89bb04c9 0x45c15585810f26 0xa37))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(16,12483739734),(19,65288783350142316842180743),(21,828762948562706567),(22,14564114486),(23,1094477526137757831),(28,1116994974585110593),(38,122406174417886809864421391),(39,1139547611231649980),(43,13624279181),(45,96768768655499),(46,1062978716488294539),(48,914334090999971996),(49,8966180598543021457582),(50,1425454),(52,11437445235497895346198),(54,130302598029450),(61,1121493073970118742),(64,96218677125255),(74,3200293065054567012813739536248985118822244366),(81,96768768458887),(82,19109802627395240610011181250073083938),(83,138551351525462),(84,8670987639222433071242),(89,116560246309013),(95,116010960470195),(96,1703885830509216127492984450138118),(100,14228807826),(104,11677818966),(117,12215058583),(118,1099011912359174291),(131,123615100178952994481725446),(135,1585320400920379421),(153,121508719665298),(155,1544751716363321358),(156,29319845686869334409003022),(168,10994736874783114616842),(170,194620672491619),(171,170161124192848317613737095556240901537839),(172,1819509228529090594),(176,1751929944948400134),(177,1751956333227466758),(198,114860940163919923525681212),(199,197919140266056),(211,11843602397581936394300),(213,101167352111254),(224,9187573052624995147970),(227,1139544311153205436),(245,32040297805993101930889250),(248,37783396492990289057349692),(249,11289920813158069854226),(250,11289920815357093109778),(255,139103993200816),(257,1089973376754573478),(263,25942769225122153660684405521167855167062856146970),(264,14020966716625669070901),(266,517249969341432039186687935647780430217282),(269,1378133375638200343),(270,15704178735),(279,1288055334031802385),(286,1441187618846318617),(300,47282154250255),(304,139104933011672),(305,6368958896100940945220406138470442),(322,626472622208483092661764014127),(323,9335147005214604083374),(339,1139547611365777602),(355,1589900968979234908),(356,14794739153262386675778),(359,14564303000),(363,7711175920355039723542),(364,16980582430),(365,1468229558448218118),(368,69520909383212929630978182),(369,100617059246103),(371,12618090910408166268950),(375,1058470170803429515),(376,100617059246230),(379,1094503917571219657),(380,127008761258150),(382,136903225057464),(388,1486246156249423882),(389,15772262570),(392,128656552321162),(399,8523269561548874842287),(402,3247018808625449869326),(403,10201538649),(404,9335115465721481019580),(407,626471413319534461378024931483),(422,127008761110663),(426,116562259886225),(430,9298280510623711019094),(434,75264155229776005781004348),(435,133605830836370),(436,12470512453668838203410),(437,16242073746),(438,931043344219167655751412547668),(441,33798608172834084806772845579824859166915435003938),(443,11812348009),(444,136901681422422),(445,15570837649),(450,14832787602),(455,5276165169681594048537),(457,73752592536779443454320793),(465,122408203798455938494070850),(474,9335146981571814932537),(476,1139540461117472944),(480,96218408689806),(482,15503851696),(486,127558852329607),(495,1396207697397170198),(496,37783211917454912755327005),(502,122408351372412926619615298),(504,1139532215182966941),(505,100616521998366),(506,16913244316),(507,133603213631638),(508,511805285337479959051515661745160391819330),(513,197919140020271),(515,127558852468871),(516,16242229475),(517,16242262243),(518,15705358563),(531,15570960559),(532,571996609764109550677930729494),(537,139104931725359),(539,139103993389249),(541,136904701657289),(551,69293514628534381390676508779802746962),(553,100065759379479),(554,139103993389232),(555,37783396411922745173434393),(563,1639370194860736556),(572,1896143544348737592),(574,68725987057694),(575,69823841845915484492710030),(586,34760011924706101771681818),(588,12618090910408166268998),(595,13872496542212319518776),(596,114910777696422),(597,133606435250206),(600,13724918087124272185396),(601,12282175623),(602,14020088509751603503195),(607,8458366497383650357368226083987487),(609,1139547061408858300),(618,15089999657227778498594),(619,15503999151),(621,37783396492985339442847800),(626,1585335794821431326),(633,4464634531228745654297),(636,8458542304514273450104985848602655),(640,2028466291749516060052333485178886),(641,14351864145614343323654),(642,1139547611231772903),(643,14647012050793696149510),(644,1747451634491162658),(645,282280554242613596177798807570),(646,14942159955973048975366),(647,15089733908562725388294),(648,1842027226665943074),(649,3449143),(650,3481903),(651,3514655),(652,3547451),(653,455617246170867498827846647839),(654,3318025),(655,2398346975798534291481),(656,163421989087055435124835434502),(658,3481873),(662,3449113),(663,3514649),(664,3547417),(666,3350811),(667,3416349),(669,37783396492985339442855992),(673,15052993570294320398402),(674,869297544366366874),(675,1769969632628015138),(676,32947139744644019104612386),(677,1805998429646979106),(678,14499591248083033849922),(679,73449401725068866288173190),(680,6457108103609828458526),(682,252559716987517331320455905286),(683,175934544551984),(684,34759975017706603835285526),(685,3350827),(686,3383607),(687,3547439),(688,3186995),(691,29319845722911877269700630),(693,2066283061724846407694),(695,3547447),(697,3383611),(698,3416379),(699,1585335794821455960),(701,1711498158918041660),(702,1427696060947857442),(703,124804368777350),(709,3547457),(710,3187043),(711,113650833896797565388070968),(712,3187015),(713,2515266406971510306941989988876316),(714,127558852591793),(715,14942313105852063088706),(716,157240564899862),(717,80273610948638),(719,32040223946946570214768650),(720,1062978719843827886),(721,2711851),(722,113650833896797565388070937),(726,136904701657304),(728,34760196396652087829258262),(730,3514711),(732,3383643),(733,2842911),(735,3514715),(737,14020966716627279683629),(738,123315045737123898500644930),(739,1035908187906162790),(743,15839133801),(744,1089951383434608754),(746,702641815480746012),(747,1116972981198831736),(749,3481959),(753,27506309415048039130251290),(755,136905574121680),(757,1053922586415644778),(758,657604719695413264),(759,11585118278274758623261),(760,1950108670390165526),(761,3383667),(762,3416435),(763,3449203),(767,34759975017706601956188174),(769,134156727894228),(771,27808651550416138681237526),(772,37783396497493888617611320),(773,8633923006042299809963),(776,3394610782210705539086),(777,11326598117525976858630),(779,127558852821169),(780,139104060145757),(783,127558852821175),(793,1040456322452422823),(806,1288077324264349710),(828,2454419176951518759556780883542050),(866,1094478076094660755),(867,1666466560019677234),(874,2066283061724846432270),(875,9335174018565091754189),(876,136904768684225),(895,837749804301860922),(968,121510599205058),(969,3383583),(970,2629919),(971,176473696845846),(972,1288079525166702614),(973,1288165845353037846),(974,846779546229465235),(975,2398328957551734079502),(976,102816283074587),(977,3449209),(978,8707800018039761018936),(979,4464634540573453647920),(980,837722313356206107),(981,1094503917638443206),(982,127005405601962),(983,4464634536726975152184),(984,4464634536726706651192),(985,2892063),(986,3088695),(987,8560117965864955469854),(988,3579064711049407315990),(989,846779546028261515),(990,247613398103517356856889933858),(991,12282380438),(992,29319808829436924258410518),(993,129758144315587),(994,15839617219),(995,226513421869144),(996,3547423),(998,1058448728514674830),(999,103366643761299),(1000,828762948495417479),(1001,27808651550416137405849626),(1002,1094478076094898346),(1003,10551947485560669921311),(1004,1058439924568932382),(1005,101167352135703),(1006,1288079525166702606),(1007,8965991420966902775942),(1009,11437526296992653131814),(1010,1032515441575152628765896966170),(1011,15839584449),(1012,136904701427878),(1013,1288059732078305294),(1014,4611978784841981575194),(1016,4612208489316651565116),(1017,139103993397456),(1018,1044962122311065775),(1019,75263971064079190686351406),(1020,139103993348298),(1021,2398346971950243561486),(1022,3121505),(1023,106115557187614),(1024,1139513522008596634),(1025,80273610948694),(1026,3514721),(1027,2892097),(1028,176478126571600),(1029,1896046233139855382),(1030,157786428899408),(1031,75264155229776005848113212),(1033,190771777732688),(1035,2580767),(1036,851266649558089786),(1037,80273610948698),(1038,707150362641645626),(1039,1099011913835569335),(1040,1134987379708313724),(1041,864771402066083904),(1042,80273610948704),(1043,34760011924705551143452694),(1044,4464634531777360658488),(1046,2810167),(1047,1292563883072208918),(1048,3449175),(1049,2810143),(1050,3247018808625449877526),(1051,3383639),(1052,3088727),(1053,1292563883072307222),(1054,819735405792378934),(1055,1116998272918667321),(1056,1040432131183337622),(1057,136351656386614),(1058,2892119),(1059,1589819052812451862),(1060,3416445),(1061,1116998272918749241),(1062,1135013220848730158),(1063,14315123807345938333762),(1064,3579060207452397428761),(1065,15503999111),(1066,1139547611231617208),(1067,103366643826827),(1068,6899852479376994861102),(1069,1058448728581857446),(1070,1062978718233223343),(1071,106115490054319),(1072,136905574113464),(1073,3416411),(1074,2842967),(1075,1288079523287638030),(1076,1094503917571162290),(1077,1135044010932404326),(1078,12765664863547799822362),(1079,1139547611231748312),(1080,136904834859094),(1081,15503769775),(1082,1044962120432017583),(1084,1134992872366907451),(1085,8486340029205837258813),(1086,8929061886975671803965),(1087,15503745190),(1088,85768349671451),(1089,102816149790859),(1090,106115154436238),(1091,842274297670213779),(1092,14564270256),(1093,136351119515694),(1094,15704899680),(1095,16912711773),(1096,11585037196439035699226),(1097,1441187618644942865),(1098,138554908754137),(1099,138554170474672),(1100,138554170089648),(1101,4612208495362153349176),(1102,68725987057750),(1104,2028448957264014187361744988487686),(1105,247607957051759257103510880262),(1107,13872496542762679066649),(1108,1135043453391888414),(1109,9298280542513307263160),(1111,4464580488031405129753),(1112,8633913992245169733770),(1113,15200959387733858983992),(1114,1116976274834137143),(1115,1135013221453201564),(1116,116009685147786),(1117,14228791490),(1118,11585073224686030372890),(1119,14020088509751603503133),(1120,1441218405574565936),(1121,139103993348266),(1122,1058448728581857422),(1123,139102985822269),(1124,139104597401820),(1125,864757652734271518),(1126,1116999922856960055),(1127,139100838338653),(1128,11745443982),(1129,11585073225236054728730),(1130,139104060145781),(1131,12953551031),(1132,129757875929289),(1133,1441220608355999797),(1134,114860939934231394727460941),(1135,1693481561116835896),(1136,13872888388917220016184),(1137,1396207697464320022),(1138,9150449786876590481433),(1139,1058449279075696779),(1140,1933520),(1143,9298280542513240187096),(1144,13872496542762007986201),(1145,113643639274792352479641625),(1146,684627416971264024),(1147,1094477526070509718),(1148,1094477526070542490),(1149,873796744135131270),(1150,3579082729848245289008),(1151,134156727894237),(1152,16712106200),(1153,6715398548333900587023),(1154,6530584301840477200444),(1155,8966135548799832473746),(1156,157786428899416),(1157,3579082729845963309078),(1158,1288077324264357913),(1159,11585118260681431556122),(1160,1094498968359362743),(1161,1040455770549117094),(1162,37781330205426611837419534),(1163,1292566082363932698),(1164,1441220604597829661),(1165,138554371817693),(1166,15839592641),(1167,136904701509808),(1168,8929066404873044705419),(1169,3579064714900986707990),(1170,1288061931101593622),(1171,3579060201952221806617),(1172,12765709902292852490266),(1173,3579082731499056414794),(1174,3579082731499056414746),(1175,1896081970556502072),(1176,4612122915974116999197),(1177,1099011914909311159),(1179,63475320946320323218677814),(1180,1396214294534086678),(1181,2066283061724846440470),(1182,6825840306605026451516),(1183,138553297739929),(1184,10551947485560401289245),(1185,3247018808627060531226),(1187,3247018815222519611406),(1188,4612122915974116933661),(1189,8966176068551893532811),(1190,73450914385104509913620614),(1191,15503999159),(1192,133606435250359),(1193,9150404751430072582169),(1194,1058448728716075162),(1195,76171514181751013419450544),(1196,1288077325875011610),(1197,226505905635416),(1198,2515308503280075497729613917339700),(1199,100617193570454),(1200,10588976081698453446681),(1201,127008761045127),(1202,136905574113496),(1203,1139547611231781084),(1204,1058462474289348802),(1205,1711502556964552764),(1207,138555110088899),(1209,1441218405574606873),(1211,1094503917571096746),(1212,16712040656),(1213,96768768655375),(1214,94907170881870340119027738),(1215,11437373169657520209951),(1216,193528073035864),(1217,15503999174),(1218,133606502392039),(1219,136905037242576),(1220,101167352135815),(1221,4464548965583463874585),(1222,133605831123122),(1223,1135035764528775309),(1224,1292583126337929242),(1225,1012661248707141040212998701062),(1226,1012721393541574235948121702410),(1227,828762947891437703),(1228,126456051449903),(1229,123615100291544634567647238),(1231,8634116660276386717862),(1232,1139539913106530491),(1233,26296534905579585715560462),(1234,238056951521336),(1236,299616249518986732073845473305),(1237,1292583676697788442),(1238,13960085613),(1239,14020462341507164897340),(1240,940939013525403965817992208413),(1241,157784281153592),(1242,1139544860908806301),(1243,12618009843415447429145),(1244,7158183480145401471146),(1246,117269494144196338226946082),(1247,13318999627365622546498),(1248,4464503924087350042638),(1249,12617969311018800898073),(1250,103674724075314193145274424),(1251,269902968788159846498022473772),(1252,269902968788159846498022473789),(1253,31738066351074601230237730),(1254,13651113095330674655303),(1255,15772434637),(1256,7626953570371634206016490371997718),(1257,10589367913558135283737),(1258,136903694680181),(1259,12765709898993713274909),(1260,122407096840658888262115334),(1261,29319808829428677921341469),(1262,176478126538832),(1263,15839584464),(1264,122105197422654854925770786),(1265,9150404799260976144438),(1266,127558852821031),(1267,941301804506161199),(1268,1121529913650503896),(1269,3579078226249758515226),(1270,100617260572822),(1271,133605831155925),(1272,1558361475721682970),(1274,15839338672),(1275,122106119917491674992246818),(1276,128104917229738),(1277,235851754471512),(1278,1094504467595583690),(1279,127005942538390),(1280,6899875013318856024094),(1281,846853145309220565352855535686),(1282,113652309244507546731610184),(1283,941305103041044527),(1284,176478126571608),(1285,3579082729848245289016),(1286,194068164870200),(1287,1058449279075868826),(1288,1585335794821431325),(1289,1693481565412073560),(1290,111829918476942290041921591),(1291,3579082725447916797974),(1292,1090000317876617386),(1293,1094503917571219669),(1294,226503757856816),(1295,846779545692643467),(1296,1058449279075721355),(1297,1878064824006098994),(1298,96768768532615),(1299,136904701657254),(1300,1121523865128444088),(1301,58336316063095148284993558),(1302,1094477526137757862),(1303,139104597278925),(1304,8929061901822569136274),(1305,940940824516322376055488479292),(1306,1121523865061171383),(1307,14020088512500852293692),(1309,12953551032),(1310,1121515617918664857),(1311,3579064714901121007638),(1312,1121523865061171353),(1313,1441220604597854264),(1314,1441220604597854256),(1315,1089974476467519658),(1316,3579060207452397232153),(1317,842273746773524627),(1318,136904768684215),(1319,139104932946136),(1320,139103993200745),(1321,20771215883096574528309364107185127458),(1322,136905037054153),(1323,15570698321),(1324,4612208486566060326968),(1325,75264155229776005848113211),(1326,1288059732078313497),(1327,1094478076094898330),(1328,15570960569),(1329,1139547611231699156),(1330,2535548817783202240660741470543901),(1331,103375185313602399407587400),(1332,837770698042949747),(1333,139104865837273),(1334,12064621030353373036610),(1335,93696068076206599713513494),(1336,1288077325875011598),(1338,297140974714950986839901093940),(1340,127006881923177),(1341,12617969311018801094687),(1342,136905574211810),(1343,3209985700644520189966),(1344,136904768684240),(1345,8670816494189584703518),(1346,1139539912905294018),(1347,1540340479873966102),(1348,4464580493531446706232),(1349,34760196396652087829258266),(1350,824256600088977543),(1351,1135043461848514738),(1352,1094503917571063974),(1353,1094503917638443174),(1354,12416573610),(1355,138548934877277),(1356,139103993397424),(1357,9297978721614351261750),(1359,1058470170803527855),(1360,129205167136943),(1361,4612208486566060294173),(1362,9298203951079313760422),(1363,1040428282691043463),(1365,58639691477384140665700490),(1366,15704317982),(1368,128655344214191),(1369,1139516821147680944),(1370,8966135545502237212850),(1371,136905037242544),(1372,16712040649),(1373,16711811257),(1374,139104597401788),(1375,139101174456504),(1376,127557577490608),(1377,16644243545),(1378,1053944579198673062),(1379,1089954680358510679),(1380,130301792723082),(1381,129208119345182),(1382,129200267509790),(1383,15637799054),(1384,138555177124016),(1385,127555698098265),(1386,128658095595687),(1387,58639839069350577686372486),(1388,107215269707840),(1389,96768768458791),(1390,96768767614991),(1391,9298262511619103187123),(1392,1040432130981437511),(1393,96217066496030),(1394,1540364119910842390),(1395,1134973634403524694),(1396,1135040155125456982),(1397,85772310077578),(1398,1058473471016042667),(1399,76171477315285562806436023),(1400,1089939836951568413),(1401,9150675031733708955702),(1402,136902151209135),(1403,103367400738063698075312153),(1404,8670843516337842946223),(1405,56524071293057988377526302),(1406,126039704146252481790967868),(1407,96218677125262),(1408,842274297670353043),(1409,102816283967549),(1410,103367622207080622914215958),(1411,65288783485251954930679943),(1412,11745444006),(1413,1049439880529436807),(1414,1040432681274720431),(1415,15237528568874922598422),(1416,7121285486749288890539),(1417,68725718106141),(1418,127001244287006),(1419,1135044011537268920),(1420,1135044011537260728),(1421,1135044011537260737),(1422,11437499272096421175318),(1424,15705358383),(1425,85765866643483),(1426,1288115259294605326),(1427,139104932602040),(1428,1139547611231748280),(1429,126456320319546),(1430,16980582593),(1432,100065758928919),(1433,102264782405655),(1434,10551947470166701629457),(1435,15570698385),(1436,11806780977473848311855),(1437,11437373169657520111647),(1439,1441187618913443865),(1440,710595718614070529746301829142),(1441,2398328957001978265617),(1442,869298094524391520),(1443,1053948428294750304),(1445,6899789433930282745942),(1446,13651680549433143640114),(1447,15435743279),(1448,15435915350),(1449,15705358422),(1450,8633913992245169700999),(1452,20771337617174625256993328191460687903),(1458,136904701657263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7740b2805d1555 0x176010872b08d2 0x11cc3a781dd063d 0x1cac01c805d0ea2) (w 0x16c55540398042 0x29c01c871680bb 0x7742208a988073 0x8418f8b508a73)) (q (w 0x14e40ee87510e56 0xe6053803906f2 0xfc21bcc0e51005 0x2154594804f05fe) (w 0xe601c86ce85ff 0xff425183d51191 0x16243d18805099e 0xca413d82a90b0a))) (q (q (w 0x2a644fa83470862 0x1cac234818103fe 0x187a267c2310eaa 0x133c3a54539830a) (w 0x154e5a78038899f 0x8426781790405 0x154c22a81af050e 0x87438b80a70072)) (q (w 0x29c01c84330072 0x1ee03d86348073 0x80a053c4330d9d 0x242459a44cf82ca) (w 0x255c241455387b6 0x1c8c3f186f48ad3 0x176611c82a88b4f 0x19c22f2c1d511f9)))) (q (q (q (w 0x2b3c44b461f8472 0x7d2356c1cb0326 0x44403986138c26 0x8d411182e70096) (w 0x2cec071895914e2 0x1c4c34a87190dc6 0x174c2b787c90d66 0x1d8a11ac5c9106e)) (q (w 0x1f863c787cb87b6 0x181415484e909a1 0x172c42489ae8fc7 0x38428689f707f6) (w 0x4f409f809b022a 0x1b943758691107a 0x236c3e486ef0d5e 0x26e1fd85d30b16))) (q (q (w 0x314541898f0269 0x134c571827b0862 0x26c11c8a710552 0x22419e888300de) (w 0x1e8c2e987c90b16 0x1b8a04dc3fb0b9a 0x1f2404d869514e2 0x26e03783fb0ba6)) (q (w 0x29fc3c981e91165 0x1a743f7c23914e2 0x26c1ed87190dd6 0x2a0c44b409b80de) (w 0xaa4269827b0862 0x1fbc35548118472 0x1bc04d87270df2 0x17243e583fa8137))))) (q (q (q (q (w 0x1bdc3548a710f26 0xf6c48447cb8f1e 0x20f440aca710fdf 0x2245718821103a) (w 0x1f2c04d811d0236 0x4d204dc06f04b6 0x1194278827b1592 0xf6c2eb80c5090a)) (q (w 0x1d8c441833d0112 0x8cc0eb8158903b 0x1354415c2a90556 0x16041fe85c507da) (w 0x21de53887930b92 0x22440e811b0bad 0x29c429e88491106 0xea4421878f0d52))) (q (q (w 0x52c356806f0136 0x201453884e48137 0x13962c085890f26 0x1c6240ec1d51181) (w 0x139440e8695102a 0x1014429894c902b 0x9dc13a86f512de 0x9ec37980a50de2)) (q (w 0xf6c2f2847508ee 0x1b8c37286af0dd6 0xf6c504881c913f 0x205403a869d0d2a) (w 0x4f43f786ea902b 0x1a4444f80750206 0x1d44d147ef902a 0x1aac44fc1d50472)))) (q (q (q (w 0x1fbe3f787270df2 0x1fbc35480750f95 0xd241198a528fdf 0x38c43b879f0ff6) (w 0x1aa40ea8075114b 0x1de436087250f1e 0xe9c1d088430e82 0x26c03287ef0752)) (q (w 0x22b61af84908137 0x29ec29a80ad0231 0x1a742a1807112b2 0xf9c1ed834b0e5a) (w 0xfec1ff840f06fa 0x1e8c40284d309a2 0x16242728793106e 0x8e415685810b0a))) (q (q (w 0x155620f855489cb 0xe6c03880730222 0x1f2441b8a7112b2 0xfec2e985c9046a) (w 0x1a5438c80e307b6 0x139627286b30e26 0x29ec1fd83c70ec9 0x1e4c41b880512b2)) (q (w 0x8e415685810b12 0x22ce39386f90d56 0x45408880e11145 0xa2c3e4813d027e) (w 0xfec2f285d3051a 0x1bac2f2c07507b6 0x1abc37286e30d22 0x77403288150dde)))))) (q (q (q (q (q (w 0x562459c1d11166 0x1f244ac88c193b2 0x23f42e9828d0516 0x1cc3b183db07f6) (w 0x1e3c37b86a90f96 0x1d043bc86c10e4a 0x2302459c1d11166 0xaac4ac8211051a)) (q (w 0x172c2c587c91092 0x4443e948eb8ba6 0xd242a185010a1e 0x1d8c1ed88eb07fa) (w 0x1aa4452807100e6 0x1de436087250f1e 0xe9c1d088430e82 0x26c0e888b30752))) (q (q (w 0xb8e171813e8137 0xd1c40d8b0b090d 0x17241fd83ff07b6 0x221c44182e30f26) (w 0x14060ad81be85c7 0x32c13b822d0316 0x4f409f827b0206 0x162c2af87c90556)) (q (w 0x8c23b82da8abf 0x12942748a030ff6 0x10c42d4859d099a 0x1cb424382c90a9a) (w 0xf6c1a3834b0eb6 0xfec1ff83e707c6 0x157c2db85d30c1e 0x8e171806503aa)))) (q (q (q (w 0x2b322d4c88315f5 0x11d423b86a5014a 0xf6c2d480650fa7 0x16a634686970d3a) (w 0x17ae2e384730bd5 0x72c0b881730326 0x1d40328883039a 0x221c2d4802300de)) (q (w 0x2940fc87228047 0x32c23a84770456 0x1acc171813f00ca 0xfec2e987c90e26) (w 0x208a2d4c71907b6 0x1b2444181cd02e2 0x221c2d4806f00ea 0x157a011c0230d2a))) (q (q (w 0xb8e171806503aa 0x220c0e681710bad 0xb8c03780750dba 0x1d8c1ed83fb0ba6) (w 0x8c39286a9110e 0xb8e0b2805a8047 0x124a2d4c02b1042 0x126410d8a67083a)) (q (w 0x16442b0835f05ce 0x134c1eb884f07f2 0xc6c24384310eca 0xfec1ff83470696) (w 0x16dc2e985fb0c1e 0x19403a81d50abe 0x1c9c3c786ab0b52 0x96c01187450ef6))))) (q (q (q (q (w 0x64450f4023910e 0x32c03787fa8437 0x9ec0bc82f1039e 0x27da2d4c1910436) (w 0x1e4c2c082ab11b6 0x12cc40d8043132a 0x1adc3b185c507da 0x744443875b0e5a)) (q (w 0xffc1a586dd87b6 0x1d42af85d307f6 0x2b2a476c06503a2 0xf6c3e94935814a) (w 0x1f4e34b868d0d3a 0x8c0ee806511da 0x1e3406582e691db 0x1d940bc8a2d045a))) (q (q (w 0x1aac03a855f0b6e 0x77403281d111da 0x7e43ed48ed8046 0x2943e48723027e) (w 0xfec23a84770ba6 0x1c4c359871907b6 0x1a5439380750d2a 0x8c0ee806511da)) (q (w 0x1f6e0b2805c8047 0x1442cf48ed8e86 0xd7c1e583cf08ea 0xd242428465042a) (w 0x1d8c1ed83fd068e 0x1de43a083a1074e 0x18742e985c10752 0x75403a855f0b3f)))) (q (q (q (w 0xea435488ed00ca 0x1f442d485d691db 0x90a4a2c1d1110e 0x1e4c2c082ad0422) (w 0x12cc2eb8043132a 0xd242a685430ae2 0x86407886dd07fa 0x1b043bc8741110e)) (q (w 0x7442af861d0ba6 0x1c944a2806500ea 0x1e3c354824391da 0xea41d383a10e4a) (w 0x15c60a5809b0046 0xaa436ec4e907f5 0x16042e488ed89a2 0x251629f87930f46))) (q (q (w 0x20142c0860511d9 0x2cea476c56d0aba 0x7d24abca7115ba 0x158c29d8829095e) (w 0x2ac13a800304f6 0x40c025801d03d2 0x29c44ac8b3b043e 0x2514476862501c6)) (q (w 0x18c412d862b0472 0xea431786450c4e 0xac17185ec8007 0x7e420283668ac7) (w 0x18fc31e80a50c82 0x18dc1ed847508ee 0x18a631486270c62 0x16a42f645638ac6))))))) (q (q (q (q (q (q (w 0x18a40e888870fa2 0x18bc312814b0ac6 0xea40018563910e 0x15c62b886450c86) (w 0x16042cb821102b1 0x1e4c1a481d71092 0x29c443b88a50a7a 0x1de43a0876307b6)) (q (w 0xc32145a98d82 0x73a04dc09b0007 0x92c04d46298112 0x10e459b409b8ae2) (w 0x1bcc23986f10ae3 0xa3c29d86a690ef 0x255c500866b0d8a 0x21dc11c894511da))) (q (q (w 0x76c1d482770326 0x20403e883c914b 0x21dc0c981cb0f9e 0x24c4335408183b6) (w 0x20411c894512b2 0x2061d488a50206 0x25641fd81230551 0x157428b88050b02)) (q (w 0x237c0c441238ada 0x2cec29f815b0f46 0x1aac11c812312ae 0xa8404086f90d16) (w 0x2061d481db0082 0x163a43bc2a104e9 0x1e4c1a387a30b02 0x163e09d87b90a7e)))) (q (q (q (w 0x163c452c10b0ec9 0x1a2c355823901c6 0x25043b1496d8df2 0x21242e4818c92e3) (w 0x1aa44b8853d0f26 0x1e3c0a0868907d6 0x1a2437b878f051e 0x78404d81410102)) (q (w 0x250438c40818136 0xfac1fd85d30f92 0x1c9433a86e30752 0x2620c6c6950e4e) (w 0xd5c041848500da 0x21241ab89ae80db 0x25241fd81d10b96 0xea433883eb051e))) (q (q (w 0x141c29981188133 0x2cec0de813e92eb 0x8e4071894511da 0x24c204cc3a90132) (w 0x264348866b0472 0xea44b680998752 0x2564082804c92db 0x174c4f087c914e2)) (q (w 0x252449883fb0466 0xc74278499587d6 0x246411989e10b2e 0x16042e482ab07fa) (w 0x25c429e87931092 0xa3c4ca83a70742 0x1a2437b86a907d6 0x1d043bc86c10f1e))))) (q (q (q (q (w 0x634040806512da 0x2bfa040c09b0282 0x17544b6c19100fa 0x28b402d85d0932b) (w 0x172c4248a3702ca 0xa3c4a483fb03a2 0x1f44443899507d6 0x1f40b281ce932b)) (q (w 0x2654410807d8322 0x26563e888870752 0x175a2ccc0cb0b31 0x221c3e8899500fa) (w 0x65c23a868480fb 0x12cc15085d504ee 0x26760fc8876932b 0x265603288871329))) (q (q (w 0x7e433e8a8b0d0d 0x1f2409d80cb0456 0x40c44783fb0ba6 0x1f433589950752) (w 0xa8447385d0932b 0x221c0fc87850966 0x14344f045d190ee 0x7e435f87770e7a)) (q (w 0x1e406580dd0456 0x1f4c09e813b00ee 0x28dc23a85d10206 0x174c2e587c91092) (w 0x252449883fb047e 0x1944ca83eb051e 0x207a03bc3a900fa 0xa8413b45d186b2)))) (q (q (q (w 0x20824cac19711cf 0x11d43c489950966 0x1dc03e8065110e 0x1d94545878c9347) (w 0x4ec065822b03f2 0x223c1fd85d30f92 0x1dc35589a30206 0x11d43c340778752)) (q (w 0x269e23b87809347 0x26be073822d02ee 0x26bc2eb89951345 0x1dc03e8065110e) (w 0x1f9429e49a38282 0x8ac065813b0ec6 0x1e1a4d7c10303f2 0x6dc09e49bb88e6))) (q (q (w 0x162c3e482ab13e7 0x1d8c1af89d70b82 0x268c08189af0f16 0x1a2435483eb051e) (w 0x1f403280770f1e 0x105c0f540778282 0x133414982910892 0x129451b88bf091e)) (q (w 0x1c740f481f90e46 0x21242e485f30d66 0xfec2e687a30b96 0x166443b407d87d6) (w 0x174c3e4807d0456 0x19d41f583a907f6 0x1a5403ec7250e4e 0x26c0a0808100ee)))))) (q (q (q (q (q (w 0x19bc0c089568103 0x251447680990ce2 0x8c41d489310cd6 0x275c38c40998496) (w 0x1294391881f06b2 0x16e43d184d10946 0xfac1fd85c90b9a 0x26434a8675031a)) (q (w 0x21da04cc3a90462 0x87c081818d83d2 0x38c091858f03d7 0x1a2c39383a90462) (w 0x163c12586f88b1f 0x1bda04cc0990d56 0x16043c9824b12e2 0x1e3c34486a91232))) (q (q (w 0x20411880990e4a 0x29ea040c09b0282 0x128c41b849f06b2 0xaa4414876d0b02) (w 0x1a7c13a827b0a76 0x2b414688a28133 0x256453d82a911b6 0x1cc28b85b50b02)) (q (w 0x29fc2b6855d00e2 0x1d9c04c81e9043e 0x1a7c07187310d72 0x26e0ee81cc8133) (w 0x1bc03a815b1116 0x1e4c2ae8a711676 0x9d413d82a90b02 0xa3446087588b1f)))) (q (q (q (w 0x16044ac82a911b6 0x15b42ae80730a2e 0x1ae43b3821f14fe 0x166634f80e30e62) (w 0x7a434f858f0131 0x2663b787710b32 0x1940e880890399 0x2cec40e82ad02b6)) (q (w 0x14fc3c985130b02 0x47408d8959104a 0x1bb442580990206 0x26638d869f0ede) (w 0x21640b681971641 0x12cc4438229104a 0x1d622c7c2790496 0x17cc2ccc49106be))) (q (q (w 0x24c176803a8cdf 0x37428680470122 0x147409e813f01c2 0x14363e888588123) (w 0x564048807500ca 0x9ec14682a504ee 0x148c30a8a371053 0x1ae43b380f10cde)) (q (w 0x12940fb81e90e62 0x8fc2c781f90eda 0x22fe33786049117 0xaac03281d10fb5) (w 0x160438d87331672 0x19bc29188291183 0x1cc435c876701e2 0x1db425281f703d2))))) (q (q (q (q (w 0x18e434f858f03f2 0x20a63b7871b047e 0x1fd40aa84471119 0x105c28487690b1a) (w 0x2304247828d0802 0x20a429e87930bea 0x1344266823f0862 0x7a435c8767117e)) (q (w 0x163c0fc876d094a 0x19e20aac76f0e36 0x13b415583210352 0xc862c088db0c2a) (w 0xc8c039803b012d 0x14741d180910636 0xc8414682a502b2 0x1ae43b380f11116))) (q (q (w 0x236c29183ad0e62 0x1db4252866f0b02 0xee2c781e903f2 0x9ec032850d04ed) (w 0x160401d82a91126 0x12940fb81e90cde 0xee2c781f90eda 0xec29e85f50b31)) (q (w 0x1db4252824b02aa 0x1dbc2c781e903f2 0x24638d869f0c72 0x47408d84b31049) (w 0x18e43b880990122 0x2562048c14b0102 0x16043c9855d03d6 0x1bb442580e31232)))) (q (q (q (w 0x1dc438d867f0d3e 0x7ae0cb888c812f 0x119419085cf0999 0xaac27784ed03a2) (w 0x19bc2c086050c2a 0x7a40fc876d094a 0x1ae43b388770643 0x1c6c33f828f0e62)) (q (w 0x1f943b643238ee2 0x223c3ac8a370747 0x32c09d853d1092 0xeb608187710456) (w 0x1cc435c87670642 0xc863b8867f051e 0x12bc25680450181 0xa3c52c8127024a))) (q (q (w 0x223c48c85830a6e 0x40c39886b901e2 0x38406e867f0ee2 0x16043c9813b027a) (w 0x40c19082311232 0x19fc34f80970646 0x1dbc3b880910282 0x192022c0810e36)) (q (w 0x2060db806f159e 0xe7c01688fd14e2 0x138a048c4e109be 0x4961cf80c18882) (w 0x186c402832187f6 0x24604884a309de 0xda408c85350b55 0x2ac0344323815a)))))))) (q (q (q (q (q (q (q (w 0x14d42c8811905b6 0x13b42088543109e 0x20415585831092 0xad400f84e314ea) (w 0x29ec1ce839f074e 0x29c44ac804b0646 0xf6c37580e30466 0x20dc04883e707c6)) (q (w 0x18da034c4c90aba 0xffc3758a71011e 0x2441ed8125011f 0x1a42c085c90556) (w 0x14f44248a3280d3 0x13b220bc7930b92 0xb9453a84af935a 0x29ec1cd83470572))) (q (q (w 0xf8c1f381d107fe 0xae41ce450d81c6 0x10d435d451d856a 0x271c1f6847302b2) (w 0x13b420881a90a3a 0xe9c27084e30946 0x38c119850d073e 0xf9c1f183db0dd6)) (q (w 0x16042e482ab082e 0x14fc3c988491062 0x1a626480690a7a 0x141c0a9814f0445) (w 0x7c1b181190a66 0x29ec28e839b0096 0x1bac0718a7112b2 0xaaa08cc55d106e)))) (q (q (q (w 0x4642c085c9011e 0x1a404883db024a 0x9420f82da811f 0x122c42782230b22) (w 0xd1c17284af0826 0xf9c1ff8a7b0736 0x38c28e81d107c6 0x11240a9848e8233)) (q (w 0x6a42e289c70a22 0x138425184ed0822 0x147408c839f074e 0xaac37580e30466) (w 0x17241f383e307b6 0x212428988310b02 0x14fc3c984170bea 0x1a6034808f0a7a))) (q (q (w 0x53c00e80ab12e9 0x2cec10f851d0096 0x1bac0718a7112b2 0x157441b809107b6) (w 0x1a415485810f26 0x6cc0e6806480d3 0x23e0e8806f02b6 0x2ae0a980ab0c25)) (q (w 0x1a208cc0750c6d 0x48412d827504f6 0xd8e22084868367 0x484034c25b00d1) (w 0x2a1c1a243ed8282 0x141e0448aa6895f 0xc8a1f6c3ed0089 0xfec24483c707c6))))) (q (q (q (q (w 0xe7c44a804b0732 0x201426f84e312b2 0x15b404085170b6a 0x38c152821f14fe) (w 0x16743ad85468103 0xb94012841f05b6 0x3041cf839b07fe 0x20c42e48223029e)) (q (w 0x29c429f87930a26 0xcb424042a581c6 0x3f409a806b0662 0x1940c88acf09c6) (w 0x504152806f0232 0x256a152c27703d2 0xc8e0608793073e 0xcb425743e394e2))) (q (q (w 0x15c02a806b106e 0x3f41fd81350b92 0xf8c03780c1073e 0x1140a082a507b6) (w 0xa2c14680e304ee 0x1140a081b304f6 0xb4060405787da 0x15e02280570367)) (q (w 0xe9c1d083490a85 0xd2c2e242a587fa 0xe7c1f6c3fb07fe 0x1d6c35b80c10a22) (w 0xf6c19044af8c6e 0x1a4146828b095e 0x14743c985c90242 0x40c4ac853f1062)))) (q (q (q (w 0x724032406981c6 0xc860ad81d1036a 0xe842e288dd0a85 0x14441f684af874e) (w 0x143631b875b0d6e 0x1044291c44b138d 0x13ac18a83a70742 0xf6c49483fb07fa)) (q (w 0x1a2286c5c30a1a 0xd6c29140698282 0x212449483cf09d6 0x14f41a4834b10c6) (w 0x14ce1ed813b142e 0x105a29ac47700c9 0xf6c09d8533051a 0x32c01f81008a67))) (q (q (w 0xb427084a30a66 0x1b94315883d0dd6 0x46c09480690dde 0x50402b8103023a) (w 0x11d4352403f808a 0x774051405780ca 0x194094c08900d3 0x14ce060839f0fa6)) (q (w 0x151e08e811b0b36 0x15a2c6c47500c9 0x14cc2cd894d0436 0x15a202bc69904ee) (w 0x9ec22087b7120a 0xf6c34c820100ae 0x110426f40578d3a 0x1ac16884c50a67)))))) (q (q (q (q (q (w 0x61c0804599826a 0x170e1cf87b70b3b 0x7440e4817f0ad1 0x170c3e988fd00ca) (w 0x7f42cc827b04d6 0x15c00580c5016e 0x15e34c869d07b6 0x1f6447e81d115a1)) (q (w 0xe7c34e87d307b6 0x9d413d85998182 0x151c12d805704f2 0xfe01f8141008a) (w 0x15e071883b12b1 0x8441af8a750a19 0x16042e483cf0a3a 0xd2443188491062))) (q (q (w 0x285c29e853f0f26 0xe841d380e312b2 0x95c01f450d87b6 0x15f414a403f808a) (w 0x151e53682da852b 0xc4c1a583d7083e 0x28f43dc83fb0736 0x15940fa457d873e)) (q (w 0xf5c1b082330b2e 0xc4c59d82230696 0xb9c3dc83fb14f6 0x3041cf8a3d0afa) (w 0x38c3bd874504b6 0x20c428980130012 0x25643c985c90a7e 0xa52189c6f90206)))) (q (q (q (w 0xab415481d7040e 0x1604189823100ae 0x256441087650f26 0x96c081811d0236) (w 0x1914361877b0242 0x75e37c86ab0282 0x160411183210555 0xc4e29f87930a26)) (q (w 0x1bc03a88d10dbd 0xc841898a708643 0x7a4071827704f6 0x941e3857c8643) (w 0x88c53d839b07f6 0x1e4c28988310b92 0x15961cf80e30a7e 0x1b7c0c98acf131d))) (q (q (w 0x1594538806f00ea 0x15403582cb065a 0x1d1406080fd026a 0x1aac0a086450ef6) (w 0x1914190826b03d2 0x165a07ec6ab0282 0xffc1ad82e50692 0x172453d839b1056)) (q (w 0x14fc3c988310b02 0xf1c1fd42cb81c6 0x162441b880514f6 0x1cc4ec882b0b02) (w 0x4941658a7112b2 0x1d9407e827504f6 0x1914361877b0e8a 0x75c37c86ab0282))))) (q (q (q (q (w 0x11412b8045007e 0x3f623b875c807f 0x1d406581ab00c9 0x6ae081813d0276) (w 0x7440ea888300c9 0xb2e04388d083af 0x137c07d817f0459 0x4d2190c24f09c2)) (q (w 0x30202ac27700aa 0x93c0fc8321112a 0x3ec0bf84e28acb 0x15942bec22b0452) (w 0xfc2b2c045049e 0x170e23b8782807f 0x2ca2e2c0750ff5 0x173e27081010972))) (q (q (w 0x173a309c0bb023d 0x1f244ac45cf8082 0xe7c1fd85d3005a 0x223c10085cf0cf3) (w 0x2ec309800501de 0x11401f814b0206 0x184e15082728b9f 0x2c402086790201)) (q (w 0x40c447811f016a 0x105c048467980be 0x1a6622085688123 0x52c2e786790c25) (w 0xe544eb45cf807e 0x16043c985b90276 0x19c437589311232 0x85422585488cf3)))) (q (q (q (w 0x24a418a851d0cda 0x19f4146828b074e 0x246415483fb0d02 0x212441885810b92) (w 0x14f429f879310c6 0x19e40718959142e 0x21b433e46df911e 0x1e4c43185811232)) (q (w 0x19e436f89590a7a 0x95c2e74679911e 0x1f6457f45cf808a 0x11cc03286a5010a) (w 0xa3c40786a308ee 0x1b7e335825b1626 0x52c2e788298d56 0x12ba2e7c03f008a))) (q (q (w 0x13ac14684110a22 0x128c29e8849082e 0x17241fd839f09c2 0x88c0a7882b8f26) (w 0x20c428e887703d2 0x19e429f82330a26 0x223c07184c912b2 0x20ee0c885d48cf3)) (q (w 0x140c026801300ca 0x1a0433b850902b2 0xf8c146828b0cda 0x4440fe88e70122) (w 0x13643b867d022a 0x134445c28f0121 0x1a0a026c679111e 0x12ba33cc477101e))))))) (q (q (q (q (q (q (w 0x201430a84ef09aa 0x12be24885f90be6 0xe7c27084a3031a 0x1a1c33e835f0b62) (w 0x222c33b86810cda 0x173c447804d01c6 0x27ea026c045007e 0x13bc1f0861b072a)) (q (w 0x4ec01684e10946 0xa3c20b86eb0216 0x114026867107d6 0x1360228257007e) (w 0x63623b880f0d45 0x96c042859911a1 0xa3c0a5818d00ca 0x13401f80450cd6))) (q (q (w 0x19aa1cac04504ae 0x1341ca83e187d6 0xc8c4a0404d807e 0x223c355868b0eca) (w 0x1aac45280568647 0xc8c118887703d2 0x242453843238d16 0x13419186f8872b)) (q (w 0x13601f80450b9e 0x16f427085f70d8d 0xd7c49683cf073e 0x19f40f486870647) (w 0x9ec14782730faa 0x19b433c85208b33 0x2bf42c145218cee 0x6dc4a482ab073e)))) (q (q (q (w 0x37457f80650a42 0x105c09d813d01c2 0x10c02c805f0b32 0x234081888f023e) (w 0x52c36f824f110e 0x221c3e8883a8a43 0x11d409280a48b33 0x1a1c336867708ee)) (q (w 0x93c2cc806503f2 0xa3c13b82750cfa 0x1664473412584f6 0x494127867900ca) (w 0xbc407d80c08b33 0x2c1a2e7c24f00ca 0xb341c88011007a 0x93c44384e115be))) (q (q (w 0x206c0bb875c807b 0x23f411681b710ce 0x221c01e839f01f6 0x1df201ec477049e) (w 0x11d401e8995101e 0x105c0a585cf08ee 0x173c0c6824f111e 0x4942cc888f10ee)) (q (w 0x21aa01ec521111e 0x1941cf84e308ee 0x47c1af896d125a 0x7e43c681030eca) (w 0x2082092c24f110e 0x8ac13980e700be 0x223c0924391910e 0xe441378612824b))))) (q (q (q (q (w 0x52c092803d049e 0x42c1914125807a 0x7a4345876504df 0x93c355888f0647) (w 0x4944ce878d10ee 0x11401f804d007a 0x85423288e8807f 0xc541a3834b06be)) (q (w 0xf4450b83cf07f6 0xf6c43188490b92 0x4ec38c853d0f26 0x1c4c38e84c90206) (w 0x19403a83e2809b 0x496371862f0252 0x253410d858d0e41 0x9dc092882315b2))) (q (q (w 0x1b8c071862f009a 0x2344364412583fa 0x105c538806f00ea 0x18bc092827b04d6) (w 0x2dc2ce41258dc6 0x138c2628201018e 0x1c8c2d8839f09c2 0x38c3938719024a)) (q (w 0x49612b86e30d2a 0x4941c8c3db0e31 0x1ff41f641258e4e 0x143c251839f09de) (w 0x2b3c08884df09c6 0x1c403986c90e32 0xf8c4ac806f00ea 0x1c4c359871d082e)))) (q (q (q (w 0x9ec1c882570dc6 0x38c026812504ea 0x1c9c34a862f0dc6 0x4960a5804d8282) (w 0xd6c18a83a70f79 0xf441fd82930522 0x218c2e4841713ae 0x15c29e87930462)) (q (w 0xfac0858941142e 0x1c740f4871901c6 0x1c9c33a87130d66 0x1f940d685228523) (w 0xe9c3918215842a 0xfec1ad835f062a 0x21242e489d707a2 0x285c29e879310c6))) (q (q (w 0x1c4c38e810b1282 0xa4438c80e307d6 0x1a5439386750992 0xfc02286e3009a) (w 0x40c4d581aa809b 0x13bc13d80548357 0x17cc25986151046 0x128c56f8491018e)) (q (w 0x1c8c1af81ab0642 0x221c39381e903f2 0x93c2be4055849e 0x1c9c1ed8054818f) (w 0x52c34a8719018e 0xfc317804d008a 0x1c8c137871880ab 0x1a5412781e903f2)))))) (q (q (q (q (q (w 0x1c9c0a0867507d6 0x17c58184168357 0x39c08188230276 0x6ac11588770196) (w 0xfac34a824f110e 0x6ae39381410cea 0x11401f804d00aa 0xc1c2a484ea807f)) (q (w 0xd7c28184b1060a 0xf3c1e8836106b6 0xb7c548404d8a12 0x1b4c44684770ed2) (w 0x154456876c80ab 0x56c02684e90c52 0x135414682230c02 0x218c2fa88490a26))) (q (q (w 0x14fc11983130026 0x15c41287590a7a 0x47408d82710276 0x1cc435c87670206) (w 0x1360f4869f01c6 0x154137c51307bd 0x1b4c03a8a710a7e 0x2884446405581c6)) (q (w 0x1b4c03a87fb04f6 0xa4e0c882ca8523 0x1520ebc1d70522 0x7f40eb88250252) (w 0x21820ebc1e901c6 0x17d43b484910946 0x15ac29e823108ee 0xa46071807514e2)))) (q (q (q (w 0xc4c538806f11a1 0xc1607187cf04f6 0x11cc19889870ed1 0x4d43b5806b065a) (w 0x314182826b0326 0x24840f486ed0402 0x1db41af829100ca 0x1a7c31c875903ae)) (q (w 0x132402681e90dda 0xb7c3f4404d8dda 0x11dc0df876902b6 0xf320ebc1d500ea) (w 0x11cc3b4843502ea 0x75c03281930ed6 0x9cc2a0818b0a2a 0x46c095813b104a))) (q (q (w 0x17120ebc103023a 0x77444b430583aa 0x1dac2398769086a 0xc1403283078326) (w 0x75c13c827504f6 0x52c071804d0d3e 0x1dc438d80450d3e 0x13601f86390dda)) (q (w 0x21243b4896b10c1 0x15c29e84770462 0x223c3ac88811282 0x1db20ebc67f0ee2) (w 0x218c3f289d706be 0x25040f4832d8a7a 0x223c3ac888103ae 0x1daa0ebc67f0ee2))))) (q (q (q (q (w 0x64c1e884f10896 0x14f418988631092 0x223c3ac88811282 0x38c3b8867f051e) (w 0x19fc14781d700ca 0xcb44a043138ee2 0x1dc444787591102 0xc4c0f4832d8cfe)) (q (w 0xc4e3b8867f051e 0x1bb402681410d3e 0xfe01f871b008a 0x11dc25188610ed1) (w 0x7e43b6835f0922 0x2092022c5fb03d2 0x163c115811d01ce 0x1143ac404d910e))) (q (q (w 0xcc60ea80750abe 0x1f2415581b710cd 0xa3c02283918b16 0x25b441243cd8eb2) (w 0x1dc41e680650fa2 0x13ba1e6c24f110e 0x14f42518849111e 0x3ec081813b09c2)) (q (w 0xf3411588770196 0x19fc147869f049e 0xf363b8871b0282 0x28ea01fc565007d) (w 0x188a1efc25504da 0x4ec03a81190216 0x30420b802d14e2 0x12c612a827704f6)))) (q (q (q (w 0x13a612a826b1475 0x13a425880e30365 0xf7e03283df04aa 0xd1c3c181e3123d) (w 0x38c03a813908ee 0x1be432287650216 0x19444783df0d16 0x1eec137853e8273)) (q (w 0x2ec136811f0276 0x72a137c1e90206 0x217a1efc277055e 0x1bc1efc3df04d6) (w 0xac40e182768963 0x1bc538841704f6 0x6cc071826f07be 0xd8a1efc2550286))) (q (q (w 0x13a650b8347109a 0x1be43b2810b01c6 0x6bc44783df0d16 0x4e60a181470272) (w 0x10aa1efc06f14e1 0x722287c861092e 0x217c032452184d6 0x15963ff8a3a8a47)) (q (w 0xe5209cc2550272 0x15ae3b181190752 0x15f61d489091281 0x250453880750c45) (w 0x1f240f1859e8b1f 0x1e3c3c985c907f6 0x17241fd83a90c86 0x223c2b5858f0f26))))))))) (q (q (q (q (q (q (q (q (w 0xfec3d988668b33 0x210c33889030dd6 0x223c03285990b3b 0xac40ad85208b33) (w 0x14fc28981d90446 0x29c22cfc0e303d2 0xea41fd44b18962 0x9bc2cf84b08b8b)) (q (w 0x9be0a1825101c6 0x220c0e681671079 0x1bd403781fd03b2 0x24b43e4835f10ce) (w 0x1bac1fd810b0ba6 0x166413788430ce2 0x4e40a38143111e 0x9be1d4864282cf))) (q (q (w 0x1a3a258c25110bd 0x1aa41d484b10fa6 0x4e40b386ab0ffe 0x10d41cf8a408273) (w 0x11dc2e4875d07f6 0x59e08c8a710f26 0x1c007808b05c1 0x47c21a843f0606)) (q (w 0x9cc081805f1252 0x95420b827b04ea 0xff41a3853d10c6 0x17241fd839f1482) (w 0x2904435808b8f26 0x17241fd8477073e 0x1940b3858f0f26 0x1bac045886682cf)))) (q (q (q (w 0x59c33886f91206 0x9ec42f408b911e 0x2b420b3c255082e 0x9e413a8193055e) (w 0x10fe0b389590206 0x1a2c3b2810b09d1 0x6bc0a180e3087e 0x219c0378ace887f)) (q (w 0xb437581671482 0x50c21f86710df2 0x51c09c808b111e 0x78c34c408b8286) (w 0x1f4c0c187b682cf 0x1aac3ff82b10a46 0x1e2a045c2550116 0x275c1ac835f10d2))) (q (q (w 0x1e1c3c0878f0d12 0xfec23a84770752 0x14f43c988630b92 0x223c2ce856b0b1e) (w 0x12b41b4425580ca 0x16ac13d8a3709de 0x40c082810704ea 0x29c44ac839900e6)) (q (w 0x172c3e488371092 0xea41fd85d30b92 0x19f431b86b70e5a 0x1e2a082c0e30ec6) (w 0xd24494835f042a 0x1a24321810b13ae 0xea41d383a10ef2 0x172428e83fd07f6))))) (q (q (q (q (w 0x1e4c43188491062 0x2a3a10ac53d0a7e 0xabc34381cd15aa 0x9e413a85b10326) (w 0x1a2403781030752 0x8544a08a7112b2 0x1522082c0e3020a 0x8340d6844b0632)) (q (w 0x24dc26884eb09de 0x21243d183591252 0x172c2e6892d0b72 0x1bac1fd810b0b92) (w 0x1abc42186710dee 0x41644781050dde 0x1a2c37c857d0ec9 0x95444781050f1e))) (q (q (w 0x77c5098896820b 0x1f4c03287d910be 0xea41fd85cd0f46 0x1ffc35483e104e6) (w 0x4e404581050d56 0x22e0a3814304b6 0x137a082c4411481 0x3ec44a822d02fe)) (q (w 0x41612381f9020a 0x3ec09cc17f1481 0x414123822b0452 0x264a082c03f0116) (w 0x4f409d801b00e2 0xd7c4eb85c10f92 0x1e2c3b185430216 0x1d043bc86c10d12)))) (q (q (q (w 0xd241a583a90742 0x19200dc3fd07f6 0x6b60378075110a 0xac413d857b1239) (w 0x32c116817902fe 0x1f2442481ad027e 0x7e400d85d30b96 0x8360858a8a8037)) (q (w 0x188c31b86410752 0x223c00d82558c86 0x8343b2401b83f2 0xea43c6868b111e) (w 0x6e0fc801b0f1e 0x1d8c08582150275 0x2bba106c3a90d12 0x8564b780111296))) (q (q (w 0x40c10a81ad04a9 0x174c3e4813f0276 0x8ac065820d07f6 0x242a106c01b111e) (w 0x1d941d482158216 0x223c106868b0f1e 0x6c11580cb01ce 0x221c0a38143020a)) (q (w 0x159401f808b048e 0x22e01f808b048e 0x59457a81d90a41 0x76458881c8820b) (w 0x65c4bb8768841b 0x154446815f104a 0x10d428740558da6 0x7f41068054855f)))))) (q (q (q (q (q (w 0xd7c181815b0eda 0x144c4eb83d10446 0x250429e853f10c6 0x1dc444787591102) (w 0x1a7c37680e30cfe 0x156128863903d2 0xd7c3b488690ed9 0x2d1c5158b4506b2)) (q (w 0x1dc43ac832d04f6 0x1014513420d81c6 0x1a7c10686ec8633 0x50c0a3808b00aa) (w 0x15601f8251007e 0x1d6443387c90089 0x11608286d3035a 0x219c1af8a230a79))) (q (q (w 0x1143b784a50eb2 0x1dc40f48247035a 0x11634f81f90eda 0x9ec1d681eb04f1) (w 0x39c412885702ca 0x91c11488870456 0x8a407d81390ede 0x15412380450456)) (q (w 0x22c33f86390d3e 0xfe01f8143028e 0x1d4022c3e30365 0x53c475897480ab) (w 0x204111851d015a 0xb4071895914f6 0x20dc2e9856f0f92 0x2061cf83fb0b92)))) (q (q (q (w 0x212427784eb0822 0xe7c25183fb0b96 0x1c456784e309be 0x194022806f00e6) (w 0x1160f4825b00aa 0x22e1cf83950059 0x1c4056814f0aa9 0x29ec28e839b00e6)) (q (w 0x20dc53889590446 0x174c2e487c90ade 0xe7c01683fb01c6 0x13841c684c4820b) (w 0x4841ea80448273 0x138c0098080808b 0x96c0c88acf0bda 0x2762009c0910c76))) (q (q (w 0x4c032811900f2 0x20ac03789590096 0xf8c146828b02b2 0x18c40f481fd0122) (w 0x4e315863b0c4e 0xd7c1cf89d5095d 0x4c32086370b62 0x189c318812103d2)) (q (w 0xf5431580e30c76 0x1a44104013808a 0xf8c032806f0322 0x11637c81fd00aa) (w 0x1e342d8839f0271 0x38c3b2804507aa 0x49400986f90c8a 0x4c4096827707aa))))) (q (q (q (q (w 0x9a009c03f0296 0x1f7c0ee86ad144a 0xf5403281050322 0x4b413b812f03d2) (w 0x25bc0a5803f0262 0x10e44f240278026 0x1e043c38223080a 0x8e423b84750a26)) (q (w 0x1d45388a7f0a7e 0x38c00981e9004e 0x1160478a70804f 0x13942e982350f92) (w 0x1c941d483fb102a 0xfc1ea825b004e 0x9e009814b0242 0x64435680890fbd))) (q (q (w 0x210c45987ef00ca 0x4b413b896f004e 0x4c01f814b0262 0x1561a488a0804f) (w 0x23ac28683fd0222 0x1d043bc86c10ec6 0x22cc1d483a70742 0x1cc03886ad03a2)) (q (w 0x1a601f83d500de 0x1f2c1d383a10b51 0x1a60348a7f0472 0x1c8c1d485b10e31) (w 0x135415240718e4a 0x1d043bc86c10f96 0x29fc3c982390b92 0x19403a830514e2)))) (q (q (q (w 0xf54071807100d2 0x11243794069807e 0x21240c9848f09d6 0x17242e580650be6) (w 0x210c57983fb0fde 0xf5401380690dea 0x4c4096827703d2 0x9e009803f0296)) (q (w 0x38c1d482390acd 0x1a639386f90f1e 0xfec039c3a90ec5 0x4c013806880f3) (w 0xc01f83d503d2 0x5041fa40038026 0x2ada001c03f0006 0x246c23986a303ba))) (q (q (w 0x4e03287d90d4a 0x1a8c21a87b70fa5 0x1aac12d801308ee 0x4e098812d04ee) (w 0x50441440278296 0xc34a803f004e 0x7444088064804f 0x5041568625102a)) (q (w 0x1734335858b0f46 0x8e41fd89310ba6 0x1a4401386a90752 0xf5400186ab0d2a) (w 0x4b413a4003807e 0x1a61fa80278262 0x95c001c03f0006 0xfec03a826e8103))))))) (q (q (q (q (q (q (w 0x15b40e6880500ca 0x38c53f821f00de 0x1fbc55280648123 0x504048862b1086) (w 0x7a4118803f07aa 0x2040c2818102f6 0x20601f83f50006 0x17342c587a31021)) (q (w 0x20541fd80650ba6 0x95c0c086a90752 0x1aac1ea81410c4a 0x20434883f50d2a) (w 0xe01f800300d2 0xc84040c38d15bd 0x8a048c03f0006 0x90c32141058752))) (q (q (w 0x4961d483a70742 0x50400180230ac5 0xea409287248047 0x49600181410046) (w 0x49432281050f1d 0x24412581410006 0xf40d540918006 0x1e32082c14b0006)) (q (w 0x7e41ea81050646 0xfc0488003049e 0xc03b807c820b 0x92c08280910296) (w 0x1de01f80690006 0x1aac12780130079 0x1dc01f80030d2a 0x8c4011866a8027)))) (q (q (q (w 0x1e8c51b84d1051e 0xfec2e585cd1092 0x4c35488a90752 0xc1ea81f90d4e) (w 0xfc03b86950d56 0xfc49f803f00d2 0x21841c484c48007 0x22343b4831911de)) (q (w 0x144c111815b02be 0x1b4c03a8a710a7e 0x18e418380e303d2 0x4c40a0812d04ee) (w 0x4e01f80030d3e 0xc34f83130e35 0x8c12b80128047 0x1940b888588027))) (q (q (w 0x4b4198822d04ee 0x52c31c80fb0262 0x20412783cd09c2 0x1a7c00986ed03ee) (w 0x4e01f80030e36 0x25c04c81410c71 0x28843b540238006 0x123c2598449104a)) (q (w 0x185429e84eb0bea 0x1a7c0aa866f0076 0x18e43b784a50e36 0x4c40a0812d0496) (w 0x7dc3b683f507aa 0x7a4009802303f2 0x1a401f80030ee2 0xe01f893f007e))))) (q (q (q (q (w 0x121a009c3db0b61 0x8e1ab844103ca 0xee45a89530c9d 0xf645a88e50ca5) (w 0x192201fc3db1511 0x138a034cb3101b2 0x6dc09f4077886a 0x174c2c587c9055a)) (q (w 0x6dc156407d87f6 0x76c0b281cc8103 0x5944af81cc8123 0x26621a81c0812f) (w 0x41638c80130e45 0x46c096804f0401 0x95c06041258536 0x2ec1308200825f))) (q (q (w 0x11b403541318006 0x2c062819b026a 0x13e02784ff0402 0x402035c39f025d) (w 0x12f410080b3016e 0x10412b890110aa 0x2ca4211832e8083 0xf7424a86a7096e)) (q (w 0xb44a1866b0d3a 0xd44170834505aa 0x14006807f147a 0x1841df83bd01fe) (w 0x494098811f0296 0x40c138826d0176 0x298c10040618006 0x13c1f882c3001e)))) (q (q (q (w 0x1fe234819a809f 0x4bc1df83bd009d 0x13e14d814104ee 0x13c059c0230295) (w 0x13e03580610006 0x1864a083dd1211 0xbfc3b6835f0521 0x18e403a8a7f0462)) (q (w 0x7a4001829b0282 0x2ca2035c6ed0e66 0x1041cf8ae5087a 0x20c4111815f0ed2) (w 0x15c29f82310a26 0x52c33f88811282 0x1d6437680e300d6 0x1940f4804f0d3e))) (q (q (w 0x1fc27f40418006 0xa6c013827310ae 0x117415f8968809f 0x10402780b280d7) (w 0x93c06040418006 0x5e454c8b2080ff 0x3ec11689ff02fe 0xc127806500fe)) (q (w 0x5e415740418082 0x21c443084e3112a 0x2d3203fc74f06ba 0x100424b84a30be6) (w 0x224c2d689650b02 0x1d3c03f823101fe 0x10cc03281e908ee 0x1fe03281410c6a)))))) (q (q (q (q (q (w 0x1d2c23b83650e9d 0x1d5c059c67b051e 0x1fc21987170e92 0x1fe020871700ca) (w 0x150421685150a01 0x62c008813d05be 0x9cc42b81030236 0x1d3c407827b04ea)) (q (w 0x75403a847710e2 0x1a6c39581410c6a 0x1d2c059874907b6 0x1943ab87490e2e) (w 0x104053807f0082 0x48c0a0867c8083 0x38c53f821f0232 0x1bac38c83a90472))) (q (q (w 0x29fa03fc69d0ec6 0x1e0431e823900ea 0x2ce19a87a4814f 0xea411c846913fa) (w 0xfc2060c6430c7e 0x11a41a384ff11b2 0x1de43608787012a 0x8e446682330e82)) (q (w 0x75403a879f027e 0x11dc23a80a70182 0x11a430c40a781c6 0x190431f83a90b62) (w 0x235424840c18c86 0x1e2c2fa846906be 0x4fc11c853d0f0e 0x3040ea80750f3e)))) (q (q (q (w 0xa6c0718475014e 0x1ac0b782f8814f 0x130c3628405107a 0x288427f812d07de) (w 0x11d437886f308d2 0x194053829b08ee 0xd2c2a3406b83d2 0x5740af835b0692)) (q (w 0x88c1cc839b07fe 0x1e4c28988310b92 0x1d40718a710a7e 0x1c9431786e30752) (w 0x194035871d0e26 0x233c1fd406b83d2 0x16243d1880509a2 0xea411c881d0b0a))) (q (q (w 0x1a5434886a90c4a 0xc0a0829b00d6 0x19402081e900fe 0xab411c868880d7) (w 0x157428b85811282 0x6dc0de82230ada 0x27f43c540a781c6 0xf3c1e8835f0606)) (q (w 0x11a41ee810b0183 0x1e1c344878110c6 0x29fc53882390a7a 0x7a423b8475014e) (w 0x169c23489fc814f 0xd7c18186f10de6 0xf4423b8475037a 0x16e42e9856f079e))))) (q (q (q (q (w 0x1f2443383fb0b92 0xf7408583fb0ba6 0x29c42186f70ce2 0xea403040a783d2) (w 0x1c9433a86e3018b 0x7441bb40a7814e 0x162c3d182ad09a6 0xf741fd85d30b9a)) (q (w 0x1aa433583a90472 0x52c05386950d22 0x104032807f00d6 0x1d7a035c1e90006) (w 0x224a03fc47508d2 0x7542c5855f0462 0x3fe03f8064814f 0x11d4092c4690f0d))) (q (q (w 0x4d6234863e8263 0x16442a682b914cd 0x281420785dd0bbe 0xd2c27e84a3099a) (w 0xffc1ea83d907ae 0x16dc2e9860f07f6 0x11d409a8075014e 0x4c409cc3a908ee)) (q (w 0xa6c261806501fe 0x11d42348720829f 0x11d423486a482ab 0x130c0aa814f02b3) (w 0x53e03281410536 0x1d740aec35713bd 0x11820b7c47700fe 0x5bc032419b861e)))) (q (q (q (w 0x6b61ee80a48357 0x1e1434287390d7a 0x4941d484690367 0x5760ae87808383) (w 0xb0c18784b30021 0xea40d9845f08c2 0x704261826b02ba 0x7dc0fc847708ea)) (q (w 0x52c00180650356 0xc03581f9029e 0xd5c3d2406b8082 0xea40d5c239029f) (w 0x1d8c375871900fe 0x14f443180c08367 0x1e1c4b883dd0216 0x1aa434481250f02))) (q (q (w 0xf7403e40c18dee 0x1bcc34280e30472 0x564234807d8752 0x1f435241c188ea) (w 0x6ae0d586f080fb 0x1b9437a81ad0ce1 0x6ac11c89850d5e 0xea40e0807d0f4a)) (q (w 0xd5c23b84750182 0x2614038407d80ca 0x1c7c39080e307ba 0x1a5433a86e302aa) (w 0x11dc23a81b300fa 0x114156407180ca 0x29e2022c58b0f92 0x183c1cd84d305aa)))))))) (q (q (q (w 0x57c3ae80450b6e 0x8e40918b3b02b6 0x1c6433e80e30752 0x11634e87630dd6) (w 0x10402780710295 0x13fa027c06b0006 0x1f6013829b01fe 0x109440d819708bd)) (q (w 0x8c444382291312 0x1d7c1ab87f3029e 0x11dc23a807f0eba 0x3fe0cb819a8183) (w 0xea403e80c10295 0x10403287630e32 0x1f6027806b0006 0x554098813902b1))) (q (q (w 0x504013829b09fe 0x4c403240c180ca 0x48c23b815c8247 0x32c4f6412380ca) (w 0xfec2e987c90276 0x1a1409cc3dd0216 0x11d40ac8469029f 0xf7410a415d80ca)) (q (w 0x5761d4815c82bf 0x53e0328475029d 0x27b407380e50ba9 0xea40a780ff0272) (w 0x1ff 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,138551015710807),(9,37783175050993312446734358),(13,2810231487194262751313483884042218877930364959),(16,12483739734),(17,2039953),(19,121508585685149),(21,828762948562706567),(22,14564114486),(23,1094477526137757831),(28,12886425686),(29,1116992773347090489),(30,1116998270905163831),(31,37783396443450693089165368),(32,1121501872882303129),(34,614076294640207576254852554799),(38,56524071293059637913526368),(39,58035339243536567719698519),(42,136129065361747252246513225262754831613958),(43,3209985700644520189978),(45,96768768655499),(46,7158165463547868733606),(48,29319808829440772280672285),(49,8966180598543021457582),(50,1425454),(52,819738700904062999),(53,58035339230025768837587031),(54,6493956555211487117447),(56,5132063706018512905932142004674647),(57,1116946039942357079),(59,136904701575352),(60,12987624773931600920663),(61,1121493071084306448),(62,58035339207496222070489175),(63,139104126451759),(64,1441187618644942863),(69,65590940765836210233139214),(71,3288653839),(72,100617059180686),(74,3200293065054567012813739536248985118822244366),(75,100617059221646),(76,1121529913650503874),(77,11745411214),(81,96768768458887),(82,19109802627395240610011181250073083938),(83,1072112598055007392770637832206),(84,8670987639222433071242),(85,282270278373146871828672757766),(89,8707777500041624166456),(95,116010960470195),(96,2821381859627374560933745838757356150215893079),(98,36573585121568230725640221),(99,136901480038553),(100,14228807826),(104,11677818966),(117,12215058583),(118,1099011912359174291),(126,15435776047),(127,2631742495046771496011573373914896380134613023),(130,599221012065588471227155480598),(131,123615100178952994481725446),(135,1585320400920379421),(140,648567827518971919),(145,1139547056844710008),(146,1139547061072363626),(148,1433735),(151,16711876761),(152,1139547061072363567),(153,121508719665298),(154,1139541007517171728),(155,1544751716363321358),(168,10994736874783114616842),(170,1139541010738053167),(171,170161124192848317613737095556240901537839),(172,139104126099486),(174,344405137415486569873940387469957740060759),(175,3579078226246335963158),(176,1751929944948400134),(177,1751956333227466758),(179,1135044008315723960),(183,139097952436271),(198,616531922075065051264999350302),(199,197919140266056),(211,11843602397581936394300),(227,1139544311153205436),(235,5111783761411434197890453756829727),(248,37783396492990289057349692),(249,11289920813158069854226),(250,11289920815357093109778),(255,139103993200816),(257,1089973376754573478),(263,25942769225122153660684405521167855167062856146970),(264,14020966716625669070901),(269,846779546028187787),(270,15704178735),(279,1288055334031802385),(286,1441187618846318617),(298,5030636791838048453355482888003600),(300,47282154250255),(304,139104933011672),(305,6368958896100940945220406138470442),(322,626472622208483092661764014127),(323,9335147005214604083374),(329,12550791307),(330,307039355139028688265558638620),(339,1139547611365777602),(355,1589900968979234908),(356,14794739153262386675778),(357,11745443979),(359,14564303000),(363,7711175920355039723542),(364,16980582430),(365,1468229558448218118),(369,100617126535307),(371,12618090910408166268950),(375,1058470170803429515),(376,100617059246230),(379,1094503917571219657),(382,136903225057464),(386,2398346971400487747601),(388,1486246156249423882),(389,15772262570),(392,128656552321162),(399,8523269561548874842287),(402,3247018808625449869326),(403,10201538649),(404,9335115465721481019580),(422,127008761110663),(426,116562259886225),(433,16711811248),(435,133605830836370),(437,16242073746),(438,931043344219167655751412547668),(441,33798608172834084806772845579824859166915435003938),(444,6752197464743073595478),(445,15570837649),(450,14832787602),(455,5276165169681594048537),(456,130869577573471987582623773),(457,73752592536779443454320793),(465,8458205549159870315165983231672346),(474,9335146981571814932537),(476,1139540461117472944),(480,96218408689806),(482,15503851696),(495,1288108114348269599),(502,1010265462141132823407404531729),(504,1139532215182966941),(505,100616521998366),(507,133603213631638),(508,511805285337479959051515661745160391819330),(513,197919140020271),(515,127558852468871),(516,16242229475),(517,16242262243),(518,15705358563),(523,86749614864629408065093692),(531,15570960559),(532,571996609764109550677930729494),(539,139103993389249),(541,136904701657289),(551,69293514628534381390676508779802746962),(553,100065759379479),(554,139103993389232),(555,37783396411922745173434393),(563,1639370194860736556),(572,1896143544348737592),(574,68725987057694),(575,69823841845915484492710030),(588,12618090910408166268998),(595,13872496542212319518776),(596,114910777696422),(597,133606435250206),(600,106115489980569),(601,12282175623),(602,14020088509751603503195),(607,8458366497383650357368226083987487),(609,1139547061408858300),(615,1089973376754573487),(619,15503999151),(621,37783396492985339442847800),(633,4464634531228745654297),(636,8458542304514273450104985848602655),(641,14351864145614343323654),(642,1139547611231772903),(643,127005405601927),(644,1747451634491162658),(645,282280554242613596177798807570),(646,1605823815418052891259584667974495270785466385),(648,1842027226665943074),(649,3449143),(650,3481903),(651,3514655),(652,3547451),(653,455617246170867498827846647839),(654,188022327369750),(655,2398346975798534291481),(658,3481873),(662,3449113),(663,3514649),(664,3547417),(665,16712106168),(666,1425511),(667,3416349),(668,127008761127095),(669,37783396492985339442855992),(673,15052993570294320398402),(674,869297544366366874),(676,32947139744644019104612386),(677,1805998429646979106),(678,14499591248083033849922),(679,73449401725068866288173190),(680,6457108103609828458526),(681,309514329630174494103362068497),(683,175934544551984),(684,34759975017706603835285526),(685,3350827),(686,3383607),(688,3186995),(692,9298280537013198717104),(695,3547447),(696,15503589521),(697,3383611),(698,3416379),(699,1585335794821455960),(703,124804368777350),(709,3547457),(710,1425515),(712,3187015),(713,2515266406971510306941989988876316),(714,127558852591793),(715,14942313105852063088706),(717,80273610948638),(720,1062978719843827886),(721,2711851),(722,113650833896797565388070937),(726,136904701657304),(728,34760196396652087829258262),(730,3514711),(732,3383643),(733,2842911),(735,3514715),(737,138553901154351),(738,1585333595798208599),(739,1035908187906162790),(744,1099011912292032595),(747,1116972981198831736),(748,1441218405574606903),(749,3481959),(753,27506309415048039130251290),(754,1393932703973667687801148488917259220215390225),(755,136905574121680),(757,1053968766440915078),(759,11585118278274758623261),(760,1950108670390165526),(761,3383667),(762,3416435),(763,3449203),(767,34759975017706601956188174),(769,134156727894228),(771,27808651550416138681237526),(772,37783396497493888617611320),(773,8633923006042299809963),(776,3394610782210705539086),(779,127558852821169),(783,6715317470896962609180),(788,96218677297287),(793,1040456322452422823),(806,1288077324264349710),(866,1094478076094660755),(874,2066283061724846432270),(875,9335174018565091754189),(876,136904768684225),(878,12987070842172886155325),(895,837749804301860922),(968,121510599205058),(969,3383583),(970,2629919),(971,176473696845846),(972,1288079525166702614),(973,1288165845353037846),(974,846779546229465235),(975,2398328957551734079502),(976,102816283074587),(977,3449209),(978,8707800018039761018936),(979,4464634540573453647920),(980,837722313356206107),(981,1094503917638443206),(982,127005405601962),(983,4464634536726975152184),(984,4464634536726706651192),(985,2892063),(986,3088695),(988,3579064711049407315990),(990,247613398103517356856889933858),(991,12282380438),(992,29319808829436924258410518),(993,129758144315587),(994,15839617219),(995,226513421869144),(996,3547423),(998,1058448728514674830),(999,103366643761299),(1001,4612122915975593320478),(1002,1094478076094898346),(1003,10551947485560669921311),(1005,873799495061995695),(1006,1288079525166702606),(1007,8965991420966902775942),(1008,1135043453593067613),(1009,1020159311048953521966351392824),(1010,1032515441575152628765896966170),(1011,15839584449),(1012,136904701427878),(1013,1288059732078305294),(1014,4611978784841981575194),(1016,4612208489316651565116),(1017,139103993397456),(1018,1044962122311065775),(1019,75263971064079190686351406),(1020,139103993348298),(1021,2398346971950243561486),(1023,106115557187614),(1024,1139513522008596634),(1025,80273610948694),(1026,3514721),(1027,2892097),(1028,176478126571600),(1029,1896046233139855382),(1030,157786428899408),(1031,75264155229776005848113212),(1033,190771777732688),(1034,3894532165484527174524028871630865),(1035,2580767),(1036,851266649558089786),(1037,80273610948698),(1038,11806461178466844139537),(1039,1099011913835569335),(1040,1134987379708313724),(1041,864771402066083904),(1042,80273610948704),(1043,34760011924705551143452694),(1046,2810167),(1047,1292563883072208918),(1048,3449175),(1049,2810143),(1050,3247018808625449877526),(1051,3383639),(1052,3088727),(1055,1116998272918667321),(1056,1040432131183337622),(1057,136351656386614),(1058,2892119),(1059,1589819052812451862),(1060,3416445),(1061,1116998272918749241),(1063,14315123807345938333762),(1064,3579060207452397428761),(1065,15503999111),(1066,1139547611231617208),(1067,103366643826827),(1069,1058448728581857446),(1070,1062978718233223343),(1071,106115490054319),(1072,136905574113464),(1073,3416411),(1074,2842967),(1075,1288079523287638030),(1076,1094503917571162290),(1077,1135044010932404326),(1078,12765664863547799822362),(1079,1139547611231748312),(1081,15503769775),(1082,1044962120432017583),(1084,1134992872366907451),(1085,8486340029205837258813),(1086,8929061886975671803965),(1087,15503745190),(1088,85768349671451),(1091,842274297670213779),(1092,14564270256),(1094,15704899680),(1095,16912711773),(1096,11585037196439035699226),(1097,1441187618644942865),(1098,138554908754137),(1099,138554170474672),(1100,138554170089648),(1101,4612208495362153349176),(1102,68725987057750),(1103,36573216069575573500059665),(1104,2028448957264014187361744988487686),(1105,247607957051759257103510880262),(1107,13872496542762679066649),(1108,1135043453391888414),(1109,9298280542513307263160),(1110,13651113095329869389874),(1111,4464580488031405129753),(1112,8633913992245169733770),(1115,1135013221453201564),(1116,116009685147786),(1117,14228791490),(1118,11585073224686030372890),(1121,139103993348266),(1122,1058448728581857422),(1123,139102985822269),(1124,139104597401820),(1125,864757652734271518),(1128,11745443982),(1129,11585073225236054728730),(1131,12953551031),(1132,129757875929289),(1133,1441220608355999797),(1135,1693481561116835896),(1136,13872888388917220016184),(1137,1396207697464320022),(1140,1933520),(1144,13872496542762007986201),(1145,113643639274792352479641625),(1146,684627416971264024),(1147,1094477526070509718),(1148,1094477526070542490),(1149,873796744135131270),(1150,3579082729848245289008),(1151,134156727894237),(1152,16712106200),(1153,6715398548333900587023),(1155,8966135548799832473746),(1158,1288077324264357913),(1159,11585118260681431556122),(1160,1094498968359362743),(1161,1040455770549117094),(1162,37781330205426611837419534),(1163,1292566082363932698),(1164,1441220604597829661),(1167,136904701509808),(1169,3579064714900986707990),(1170,1288061931101593622),(1171,3579060201952221806617),(1172,12765709902292852490266),(1173,3579082731499056414794),(1174,3579082731499056414746),(1175,1896081970556502072),(1176,4612122915974116999197),(1177,1099011914909311159),(1178,2620651999348723156388571114450831416106434590),(1180,1396214294534086678),(1181,2066283061724846440470),(1182,6825840306605026451516),(1184,10551947485560401289245),(1185,3247018808627060531226),(1187,3247018815222519611406),(1188,4612122915974116933661),(1190,73450914385104509913620614),(1191,15503999159),(1192,133606435250359),(1194,1058448728716075162),(1196,1288077325875011610),(1198,2515308503280075497729613917339700),(1199,100617193570454),(1200,10588976081698453446681),(1201,127008761045127),(1202,136905574113496),(1203,1139547611231781084),(1207,138555110088899),(1209,1441218405574606873),(1210,1825580289944514897476308764278790),(1212,16712040656),(1213,96768768655375),(1214,94907170881870340119027738),(1215,11437373169657520209951),(1216,193528073035864),(1217,15503999174),(1218,133606502392039),(1219,136905037242576),(1221,4464548965583463874585),(1222,133605831123122),(1224,1292583126337929242),(1227,828762947891437703),(1228,126456051449903),(1229,123615100291544634567647238),(1231,8634116660276386717862),(1232,1139539913106530491),(1234,238056951521336),(1235,136354877866031),(1236,299616249518986732073845473305),(1237,1292583676697788442),(1240,940939013525403965817992208413),(1241,157784281153592),(1242,1139544860908806301),(1243,12618009843415447429145),(1244,7158183480145401471146),(1245,136355146301543),(1246,117269494144196338226946082),(1247,13318999627365622546498),(1248,4464503924087350042638),(1249,12617969311018800898073),(1250,103674724075314193145274424),(1251,269902968788159846498022473772),(1252,269902968788159846498022473789),(1253,31738066351074601230237730),(1254,13651113095330674655303),(1255,15772434637),(1256,7626953570371634206016490371997718),(1257,10589367913558135283737),(1258,136903694680181),(1260,122407096840658888262115334),(1261,29319808829428677921341469),(1262,176478126538832),(1264,122105197422654854925770786),(1265,9150404799260976144438),(1267,941301804506161199),(1268,1121529913650503896),(1269,3579078226249758515226),(1271,133605831155925),(1272,1558361475721682970),(1273,1288056434617212954),(1274,15839338672),(1276,128104917229738),(1279,127005942538390),(1283,941305103041044527),(1285,3579082729848245289016),(1286,194068164870200),(1287,1058449279075868826),(1288,1585335794821431325),(1290,111829918476942290041921591),(1291,3579082725447916797974),(1292,1090000317876617386),(1293,1094503917571219669),(1294,226503757856816),(1296,1058449279075721355),(1298,96768768532615),(1299,136904701657254),(1300,1121523865128444088),(1302,1094477526137757862),(1303,139104597278925),(1304,8929061901822569136274),(1306,1121523865061171383),(1309,12953551032),(1310,1121515617918664857),(1311,3579064714901121007638),(1313,1441220604597854264),(1314,1441220604597854256),(1315,1089974476467519658),(1316,3579060207452397232153),(1317,842273746773524627),(1318,136904768684215),(1319,139104932946136),(1320,139103993200745),(1322,136905037054153),(1323,15570698321),(1324,4612208486566060326968),(1325,75264155229776005848113211),(1326,1288059732078313497),(1327,1094478076094898330),(1328,15570960569),(1329,1139547611231699156),(1330,2535548817783202240660741470543901),(1332,837770698042949747),(1333,139104865837273),(1335,93696068076206599713513494),(1336,1288077325875011598),(1341,12617969311018801094687),(1342,136905574211810),(1343,3209985700644520189966),(1344,136904768684240),(1346,1139539912905294018),(1350,824256600088977543),(1351,1135043461848514738),(1352,1094503917571063974),(1353,1094503917638443174),(1354,12416573610),(1355,138548934877277),(1356,139103993397424),(1357,9297978721614351261750),(1359,1058470170803527855),(1360,129205167136943),(1361,4612208486566060294173),(1366,15704317982),(1368,128655344214191),(1369,1139516821147680944),(1370,8966135545502237212850),(1371,136905037242544),(1372,16712040649),(1373,16711811257),(1374,139104597401788),(1375,139101174456504),(1376,127557577490608),(1377,16644243545),(1378,1053944579198673062),(1379,1089954680358510679),(1381,129208119345182),(1383,15637799054),(1384,138555177124016),(1385,127555698098265),(1386,128658095595687),(1387,58639839069350577686372486),(1389,96768768458791),(1392,1040432130981437511),(1394,1540364119910842390),(1395,1134973634403524694),(1396,1135040155125456982),(1397,85772310077578),(1398,1058473471016042667),(1400,1089939836951568413),(1402,136902151209135),(1403,103367400738063698075312153),(1404,8670843516337842946223),(1408,842274297670353043),(1410,103367622207080622914215958),(1412,11745444006),(1414,1040432681274720431),(1415,15237528568874922598422),(1418,127001244287006),(1419,1135044011537268920),(1420,1135044011537260728),(1421,1135044011537260737),(1422,11437499272096421175318),(1424,15705358383),(1425,85765866643483),(1426,1288115259294605326),(1427,139104932602040),(1428,1139547611231748280),(1429,126456320319546),(1430,16980582593),(1432,100065758928919),(1433,102264782405655),(1434,10551947470166701629457),(1437,11437373169657520111647),(1439,1441187618913443865),(1440,710595718614070529746301829142),(1441,2398328957001978265617),(1445,6899789433930282745942),(1447,15435743279),(1449,15705358422),(1450,8633913992245169700999),(1452,20771337617174625256993328191460687903),(1458,136904701657263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e61ab81e503fd 0x57407f84750d4a 0x3040a580650246 0x104035804f00fa) (w 0x6d4156404f8006 0x144c2c0806b9676 0x19fc4a0853f0f26 0x38c5a186390282)) (q (w 0x1f638d86ed1096 0x130c060c4691119 0x92c02640ff83f2 0x139c12d881901fe) (w 0x52c09c888c809b 0x1a7c3ac807d009a 0x1040328003009e 0xecc1db8054809b))) (q (q (w 0x4f41fd83fd022a 0x37c06d8793100a 0x20745a185810b12 0x7940d3404f80ea) (w 0x50433d828f1232 0x1ba441f804f0c6a 0x1c5c35a874d0e52 0x1563ab83db0eaa)) (q (w 0x128c57484051265 0x13ac14689c681ff 0x1d3c3a880ff09de 0x1d34394847708ea) (w 0xecc1db83490eae 0x174c30e83fb07fa 0x1d5c1ed8075014e 0x13bc1c8861c814f)))) (q (q (q (w 0x11d43a7875101fe 0x50433d828f08ee 0xf6c02a80a70c6a 0x1563aa87170eae) (w 0x134408a83b71141 0x1e4c3d184a3027a 0xf5c06f80db09fa 0x16042c283d507b2)) (q (w 0x20740278b430536 0x1ca431a814b00ea 0x1c5c3a586b50e9a 0x4e43a8404f8d36) (w 0x20fc02780a788ea 0x1a6c02a87550dd2 0x104026874b0e92 0x7e4013404f80ca))) (q (q (w 0x1d44234828509fe 0xa6c23b84750e9e 0x1d2434d80550296 0x194020804d0e96) (w 0x1a6c02a80a7009e 0x104026874b0e92 0x182c139402780ca 0x1364dd87808083)) (q (w 0x13e32283db0c6d 0x47a02ac47d0d55 0xf942a1405980b2 0x2d6432240a787d2) (w 0x6ec318863b0c5a 0x3fe23a80750232 0x48e14180e30609 0x1c0c37586370eca))))) (q (q (q (q (w 0x53e045812e8273 0x1e2404c82bd0f55 0x53c1ed886b0f06 0x3fc23a84770272) (w 0x14342a9415d80ca 0x190437a878d022e 0x138a0cdc1390e1a 0x38c21a8b430462)) (q (w 0x69e37087090c5a 0x69c08b89ab0fb9 0xdca045c4770116 0x2d0c18285f504fe) (w 0x1f7407181ed0a7a 0x1dec38886c30df2 0xd7c045804f07b6 0x132407f815d0336))) (q (q (w 0x19423a84770272 0x18e409187048117 0x22c091c7710dda 0x252045c02700ca) (w 0x261c5a183470466 0x1d740718a7103aa 0x1cb431b811900fe 0x11dc375875b0d6e)) (q (w 0x19042ba88bc82bb 0x1e6408b85050a7a 0x38c316863d0c7e 0x11dc48180750376) (w 0x20c4173419b88ea 0x141429f839f0e1a 0x1c2c0718a71034e 0x53a0d3c6e10e12)))) (q (q (q (w 0x25920a7c0650336 0x11bc590873b147a 0x53c1ea89671192 0x53e0328475096e) (w 0x8cc3f983470129 0x1e140ea8893086a 0x1afc39e87770efe 0x1e4c2c086410dea)) (q (w 0x88c0dc82688357 0x4ba0d6c0e303da 0x53c0d581ad005a 0x14f429f85750a26) (w 0x66c0d381170fba 0x19423b847502ba 0x2ae4194414f8072 0x30413d8769130e))) (q (q (w 0x18e4071830508ee 0x1940a787330dda 0x22e01380390116 0x1aac02a82830319) (w 0x1a7c349814f85b2 0x22e01380650116 0x1c0c3b28a5b0eb9 0x203a0aec06508ee)) (q (w 0x1c443398709051e 0x99c0d882aa8337 0x14f43c985750b02 0x1be40dd8b58834f) (w 0x256409e86ef0dca 0x66c43c8117034e 0x19423b847502ba 0x19fc14781d68337)))))) (q (q (q (q (q (w 0x223c0cd87710dda 0x261a0cdc03900ca 0x6ce1ab81ab88d2 0x261a0dcc7090e16) (w 0x11dc03f875d06ae 0x1a14282887c8383 0x144c140887b035a 0x14f429f81a70aea)) (q (w 0x45c23a84770fae 0x1bc40d986f283af 0x11d40dc81c103ae 0xe40cd806508ee) (w 0x63416c86aa8337 0x19ac349828107ba 0x5040cd869f0d3a 0x22e01380650116))) (q (q (w 0x18b438883a91029 0x1e3a0c6c6e10e1e 0x69c1418645103a 0x1e6408b87930b02) (w 0x1f4a0cdc0e30272 0x6e635486ab0752 0x18ac37c88430aa5 0x6340dc81390336)) (q (w 0x48c34f41398072 0x2d0a091c0390272 0x227c31641398472 0x63637086930e1e) (w 0x4e63b181390c6d 0x1e043c389850f15 0x4c623a84770262 0x6b4098823900d5)))) (q (q (q (w 0x144c29e8575022e 0x1f5c3c985810a7e 0x1e92035c0e30272 0x4e61ff8131868e) (w 0x20742c48159100a 0x1aa431283a90472 0xd2c3de406b80d6 0x9f413f83d907ae)) (q (w 0x172415583fb07fe 0x75459a87930b02 0x1bac348862b1086 0x1ac37786af0dca) (w 0x1a7c03e875880d7 0x194091818d00d6 0x1ae01380390116 0x1f638780c50ce5))) (q (q (w 0x1f5c0d3807110f1 0x194022807d022e 0x1f5c1408b40808b 0x1c1433f87591102) (w 0x19407180451096 0x1c60d389f2808b 0x1bac08b89db0502 0x1bb437088430ce2)) (q (w 0x11601c8065008a 0x1f61d482391415 0x1a4c34e828107ba 0x19ac354869f0d22) (w 0x1ac0a08039008a 0x1c8a022c0270116 0x6b438f87210132 0x15d4289847708ea))))) (q (q (q (q (w 0x45c3eb853d0a7e 0x1b8c38a87190d2a 0x1c84031872280d7 0x11d40aa81ad0e3e) (w 0x14fc2ba851308ee 0x45c3eb87270a7a 0x19438c88150d2a 0x1ac39283a90df6)) (q (w 0x18bc37d86e300ca 0x9c022871b0072 0x1c844f4872280c7 0x11d40d6839f0e3e) (w 0x14f42ba806108ee 0x4244ac853f0a26 0x1ae34a86e30e32 0xea4045c0610e31))) (q (q (w 0x1b8c33a806b0e4a 0x1bec03181410d2a 0xe403280450e36 0x3ec4ff4045804e) (w 0x11dc384843509c6 0x1f0c45d4063849e 0x1ae3f984bd066a 0x9c022806300c9)) (q (w 0x11dc21a875c80c7 0x45c0d387dc8133 0x11dc43582830132 0x273c15e8a3c8247) (w 0x1d743af818d8f56 0x1e220cdc47508ee 0x45c48a8783031a 0x13140f484970336)))) (q (q (q (w 0x137c07d83bd0456 0x93c07f812309c6 0x48e032847508ee 0x4d4430843500d5) (w 0x1dfa035c63d0c7e 0x6fc12e88ad086a 0x14f42a085f50a2a 0x80c3ee851b02b6)) (q (w 0x138442a80990946 0x26623b824f09c6 0x63623b816d0eb9 0x13fc51e84690e75) (w 0xfec1a383d50dae 0x1e4c13d85c907fe 0x8b40c687dd0a36 0x1d404c839f01f6))) (q (q (w 0x11d4091806b03aa 0xe4127806508ee 0x1ae0318045004e 0x57428d811700e1) (w 0x266032888f10f2 0xa0443d81b30d09 0x48c038851a8247 0x11d404c81c1022e)) (q (w 0x1ac0a0806508ee 0x18c022824f004e 0x1c658a86a280d7 0x194031806b029d) (w 0x1ae23b876880c7 0x146c0e88a07123e 0x1d6412787710506 0x218415389868133))))))) (q (q (q (q (q (q (w 0x1ccc23b80c10ed2 0x11412780650132 0x1a7c01380630e0a 0xea42f2406380c6) (w 0x219c0db89488133 0x26431681410ce6 0xf6c1fd85d30f92 0xea438386fd0d62)) (q (w 0x5b412582028133 0x2643888123850e 0x11dc23a87090e16 0xe4387870300ca) (w 0x2660318045004e 0xd241fd83d70f79 0x1e4c04a85c90696 0x1d9432283a90fba))) (q (q (w 0x1d143bd86c30f1e 0x256141827d04fe 0x18ec3228b590c6d 0x11d40ea81b10c62) (w 0x266c1d483ec829f 0x1d6c35b872d0eca 0x1f7409e87630c6e 0x16042c48793100a)) (q (w 0x2543fd82ab01c2 0x26c204ac0ff029e 0x1a242b985b91092 0x1de43b1878f02ae) (w 0xea42c085830e82 0x21e454b88fd0556 0x2c9459181a681ff 0x50443c80ff036e)))) (q (q (q (w 0x5b41014095812a 0x1d74091875e81ff 0x3fa091c47508ee 0x18fc31e814f850e) (w 0x1e040a7878682af 0x1ef20a7c47508ee 0x11a439c86bd0eea 0xf641eb834b09fe)) (q (w 0xea41fd83ff07aa 0x2cd43c985c9029e 0x9ec13e827f02ae 0x19423a84770a36) (w 0x4d41d48138829f 0x1e4c4028b350c86 0x8c415685810b12 0x4e60328475029e))) (q (q (w 0xea424287930f8d 0x6dc32181350fba 0x48c09c81d103aa 0x18c04c8095008a) (w 0x9c03284750072 0x4d621c87f28247 0x21f427f83d50149 0x1a1414383a908d2)) (q (w 0x21ec33b866d0d12 0x99a09cc27b0502 0x16043ee85730376 0x45c09c82ab034e) (w 0x19423a847702de 0x1fc4f38484829f 0x4e40d3415783a2 0x6dc5928157022e))))) (q (q (q (q (w 0x11d40918141029e 0x18c04c809508ee 0x25601380650072 0x1f740db81bb0fd9) (w 0x2661418117034e 0x3fc3c982311439 0x1c140328639166a 0x4e60c187f28247)) (q (w 0x1d640918357090a 0x11dc3b482870182 0x3060138065111a 0x3040e88a0703fd) (w 0x2643b88065111a 0x19404a87050eb2 0x133204ac045004e 0x3fa060c413081e))) (q (q (w 0x13fc251827b127a 0x1a9c05283d51192 0x56435186a50956 0x1a3434e847708ea) (w 0x6e435483a90d2e 0x114013803900ca 0x25434f809500c6 0x28f40c5830a80c7)) (q (w 0x10d40f484e304d2 0x1c5423b871f018e 0x45c23a8721049e 0x1c6459a853d0aea) (w 0x299439340958c5e 0xd5c21a81e90fe6 0x11d438f8721018e 0x2540a0867508ee)))) (q (q (q (w 0x19438986b30e3a 0x18c37d871b008a 0x4d43904045804e 0x11dc23a83470e3e) (w 0x1e4c39385c907fe 0x1c6c3178b350aa6 0x6ec4878726812b 0x146439187dd050e)) (q (w 0xd7c38f87210f92 0x24b423b84750ba6 0x50433a83dd07f6 0x19438c8117012a) (w 0x11439283a90df6 0x18c38d80270072 0x15fa013c0630d2a 0x7e4017836710ae))) (q (q (w 0x1d2407186ea808b 0x13bc18e89c880c7 0x6d4405409589d6 0x4745a540c78a7e) (w 0x4d60f285708247 0x20920a7c24b13fd 0xd9a0abc11d0236 0x23fa0aec22b01ca)) (q (w 0x5be27d84fd08b2 0x1e0a0c6c0e50b35 0x3c2e3419b87b6 0x187c34441a7801a) (w 0x126c05f849c835b 0x3415f80a8817f 0x42409e40a98586 0x1e2459687868367)))))) (q (q (q (q (q (w 0xf7440688668377 0x10e407c8188837f 0x59a07cc16d029e 0x295c0df414f8e56) (w 0x31434241898872 0x1d7c35286f30376 0x1a741ee866a818b 0x4cc07781008377)) (q (w 0x66446480050016 0x22ec20484610976 0x7fc2d08187066a 0x11a453584551532) (w 0x78c55982b10152 0x139c06280a984a2 0x2cb403284750286 0x2afc01040c5804e))) (q (q (w 0x3160138251018a 0x1dac382827b1121 0x2cb40548ab30562 0x256429e857503c6) (w 0x9440a186ed1102 0x194062874b0d3e 0x1d40c440a9804e 0x19ec3a486350e9e)) (q (w 0x50c14f80030ffe 0x51c12881e30562 0x2a4013806508ee 0x50c001829e818b) (w 0x1d2c0f181338562 0x9c12880a9018a 0x1d41a381be8153 0x1d7431e868303fe)))) (q (q (q (w 0x50c23b8b210d46 0x91c0f1806501f2 0x31601381470152 0x8b20c4c7b31649) (w 0x60c0bc8a3501f6 0x78c07c806a81f7 0x1b4c01380a9048e 0x6e434d40c5818a)) (q (w 0x66623b86a281f3 0x299420281e902b9 0x954316863d0c7e 0x1914318863b0c4e) (w 0xea42a9415d8c46 0x6e634586730d12 0x1e3c387828909f1 0xfec1af83a90f16))) (q (q (w 0x15d443185c9079e 0x42c433853d0f26 0x11dc0ae80750372 0x2ba404a415d88ea) (w 0xecc1db84bf1092 0x154c0df81e90a7a 0x1d45328289166a 0x1d3431a87010eaa)) (q (w 0x19ec3ab86b50e52 0x1e20aec47502ba 0x1c0c3a481190312 0x9ec3f2407982ba) (w 0x252022c1f9008a 0xdbc0228ae908ea 0x21242e483cf07f6 0x14f43c9834b10c6))))) (q (q (q (q (w 0x19ec085813d037e 0x1d543a687290eae 0x4ca022c74900ea 0x91c34d80f901f6) (w 0x3ee12380fa812b 0x91c07d8133029d 0x8a400d807881f7 0x223c123813302f2)) (q (w 0x6e07d8095028e 0x18d403c88870089 0x223c04a80fb0036 0x2a412381470286) (w 0x1c1200dc0c5004e 0x7a41d140038006 0x218c42485ef1362 0x18e2022c2890aea))) (q (q (w 0x11429e8147166a 0x2204447874b0006 0x1d643b881430cfe 0x314032801b0d3e) (w 0x2b0c49a4003804e 0x1a7435186a50d36 0x1a3434b81bb05b2 0x80a00dc47508ee)) (q (w 0xa1c0b684550302 0x2362013c4ff0536 0x1c8401383f106a6 0x11dc23a81550e3e) (w 0x3541d5815f0cea 0x1a5432987170e2a 0x9e0d780030e32 0x5b421e8b290405)))) (q (q (q (w 0x1a0c21b8684808b 0x1fc3f3875c80f3 0x3543a7407f88ee 0x57c06589ff0cc2) (w 0x6bc001807900fe 0x2b0c122847508ee 0x6e0d780030036 0x6e00d8249164d)) (q (w 0x6c122829d1475 0xb54216401b804e 0x1e659a8634804f 0xf6c3ab407f81f2) (w 0x1fc3c985c907f6 0x1d4316407f8e02 0xeec3c74095827e 0x243431040a98cd2))) (q (q (w 0x252062c117166a 0x100a04ac0c51666 0x153458283f90bbe 0x1dec3c7834b01aa) (w 0xf6c02786690e8a 0xffc1fd831b07ae 0x1e4c3d188310b92 0x1fc07c80950a7e)) (q (w 0xc56181af0006 0x1e434d404f835e 0xeac3e940798e02 0x1e404a86ab0c92) (w 0x19a41d5875680f3 0x18d4117869a80ff 0xd1c0f18362812b 0x1cbc0b340c587fe)))))))) (q (q (q (q (q (q (q (w 0x1fc1ed841681f7 0x1e43c985c9018a 0x1e60d7800301f6 0x5b421c87ab0405) (w 0x11dc23a875d0ebe 0x196c3a4832505aa 0x6bc0018ac30232 0x51403c80f9009e)) (q (w 0x91446b827b052e 0x3a4002806c809f 0x61c1168229016e 0x78c0a4837b02fe) (w 0x6bc001804f048a 0x1c844a8871e809f 0x354082847508ee 0x1a5432987270756))) (q (q (w 0x6bc001801b009e 0x6e00d804f0e2e 0x21544f784450785 0xa8c00d404f9652) (w 0x1e603a85fe80db 0x1022062c4690b41 0x45c3b240f981fe 0x65c23140fb8e22)) (q (w 0x78c21c8896820b 0x19cc08587028233 0x53e23b86608267 0x5b40aac1830855) (w 0xafc187801082bb 0x1a610c8068830f 0x15220c4c0b70f39 0x93402241b98822)))) (q (q (q (w 0x59e5968166808b 0x1ca20ddc0c107f1 0x6fe15a873d0932 0x1d7a086c10d13d5) (w 0x17d422741c188ea 0xb0424d41d790c6 0x1c041d4870483b7 0x5cc43f831e83cb)) (q (w 0x1e24239878283d7 0x8361f986a48403 0x8563c284730efd 0x8be3b883a90ead) (w 0x1a12119cb2b0e15 0x1d7a11ac68308e6 0x18fa121c75d08e6 0x91407f424780ea))) (q (q (w 0x956084826481ff 0x1c3a12ecb2100c9 0x1064497426d83ca 0x16c213ec53f04df) (w 0x7dc008428587ba 0x14644be428784ea 0xa462398720851f 0x1c7a151c4770da1)) (q (w 0xa8c3ae42918522 0xa960ee82e28547 0xa9e0ee81650391 0x802157c4770efd) (w 0x2ab435141f183e2 0x2ec05e84a08403 0xb8e0b88b5485c3 0x241a034c06908a5))))) (q (q (q (q (w 0xbe616182c1001e 0xf3a01ec03d0dc5 0x1e642dd82ff822e 0xc1e2208a4c860b) (w 0x14f4185c57509f1 0xc66417813a8627 0x249218ec46913e9 0xab218fc2811366)) (q (w 0x86c2a743218076 0xcb608d80108647 0xcbe3ea8a5f00be 0x1fa2198c11b0afd) (w 0xcb4191435182d2 0x474198421b8436 0x74413d89b8823b 0x1f52191c2ad0552))) (q (q (w 0x8b202fca5f00be 0x1e32196c165152a 0x110436c4331965a 0x110412988ab06bb) (w 0xb0c0ed4365965a 0x2cc4034869083b7 0xda6419839c80d3 0x174a12cc2590c69)) (q (w 0x2c074436f934a 0x2b44504373800a 0x27c45040ad86e2 0xfac551437786fe) (w 0xe264ee889286ff 0x334079809f0275 0x33623a8784813f 0x10ec0bd8a2905a5)))) (q (q (q (w 0x1e2a1c6c43d0856 0xf6c1e543318662 0xe560b887cc8723 0x421d0c2e70e31) (w 0x23c21d1c629010e 0xe9e58284a51072 0x10ba1d6c4a30ba1 0x6c38d43b382e6)) (q (w 0x138c17e83c28037 0x120c0ee81810006 0x11042f342fd8882 0xefe011814c876f) (w 0xe3a1e5ca3d025d 0x1e432e438f85aa 0xf601d803c879b 0x102a1e7c7c50e75))) (q (q (w 0x110443785ad149e 0xf8e2208a8087c3 0x3c00680090bd5 0xf9423487c487cb) (w 0xf3e23983ce87cb 0xf3e1e784690bd5 0xfa645d84bd1201 0xfb63b484730ed5)) (q (w 0xf8c1f083e507d1 0x11a43e2832887cb 0xfa612687da8653 0x270a191c1930645) (w 0x168c0a843f38762 0x68402983170612 0x9a413282ff07a6 0x17ec2fc85190b7e)))))) (q (q (q (q (q (w 0x2432029c1170926 0x162c3e482a90f42 0x9a6122885e8343 0x1212184c10b14b9) (w 0xff43a543f586ae 0x219c3a443f9868e 0x104e09a869b04b2 0x64c20bc1dd0f59)) (q (w 0x108c20986ce8847 0x7440ea807a8827 0xedc1cf898080f7 0x1eb2212c4b710de) (w 0x28620aac16902aa 0xd04231442b8912 0x10de0c988c28867 0x8421b84d716a5))) (q (q (w 0x10fe0c98b528877 0x225c19bc33708c5 0x11164fc81cb090e 0x1126010843f03be) (w 0x1116222843f0041 0x21243a584b50e91 0x117c2c18465089f 0x7445a982ad0326)) (q (w 0x112438b883f088a 0x10ec3ab80210992 0xcdc243444589ae 0x10fc4fc81cb15a2) (w 0x10ec01081dd066f 0x10fe222875509ae 0x12943aa83370041 0x135c21f81dd0eae)))) (q (q (q (w 0x102219bc7530876 0x8419b840b0846 0x74421887a6866f 0xf8221dc4850902) (w 0x11a427f84c30f22 0x102c20484390fe6 0x43e087874a87c3 0xaac33d8589100a)) (q (w 0xd1c1f0827b0536 0x102c39584390fe6 0x11540e887170812 0x10fe20580210812) (w 0x10fc59682990985 0x10fe205802108d2 0x102452384590fcd 0x104a222c0210816))) (q (q (w 0x2ba4276861d0f92 0x2c6c33d84650eaa 0x111413d82970fce 0x1d5c204840b0042) (w 0x2ba444d4413887e 0xaaa222c7570472 0x1ee30e858b00f6 0x1ec278889d0e95)) (q (w 0x105423284450eaa 0x9ec38b87570812 0x11160c08b1880f7 0xc9a224c755156e) (w 0xd6445d888f0726 0x16041ea85f3091a 0x10ec1548a59073e 0x8e457484c10a76))))) (q (q (q (q (w 0x9ec03d84490992 0x100436787530e56 0x1ee38b87570812 0xff41e3804712e9) (w 0x36c04a848d0126 0x17cc292880501be 0x161c2c48b430f26 0x207434d82590b02)) (q (w 0xc9c0a0863503aa 0x1ca435a874b0f62 0x1b3c3a9802104b6 0x1ba411c8401066e) (w 0x10fc57484130e2e 0xd1c3a5837f0cf6 0x1c5c37482390eae 0x11e21f8ae90826))) (q (q (w 0x11c21d8459148d 0x1c5c205823915d2 0xcdc21f841300f6 0x82023c0210dd2) (w 0x60455b4093948e 0x1ec205809308b2 0x2c6437483370826 0x102421f80470eaa)) (q (w 0x1ee23c8584808f 0x12943aa838d09b9 0x119423d84eb0946 0xd3c02387530e56) (w 0xcdc36784770e9e 0xff42e588490eae 0x1d5a049c74b068e 0x11742348093113a)))) (q (q (q (w 0x1d2c23a8751066a 0x24e02383370d9e 0x160a04ac1e3090d 0x2ba441f82ad089e) (w 0x36e38b87570eaa 0x25406d838d0b59 0x1d3c3a889cf0fe6 0x11940e8847708ea)) (q (w 0x1b3c3958481090e 0x11e0498047066e 0x1b3c049c4690439 0x2d3c21c8046812b) (w 0x1a6a023c3370d9e 0xffc2e987c90fd6 0x1bc32c874b1586 0x2cb40e68487068e))) (q (q (w 0xac40bd818504a2 0x1d44068829903c6 0x78c15881851532 0x36e01082990dd2) (w 0x200c051c0890145 0x3b40ee89b90322 0x110c56040ed8e56 0x77425d846f05a6)) (q (w 0x3b40ee83b90e56 0x3b601080470e56 0x8c43a58a0d0849 0x50638b84411652) (w 0x4f409f80df020d 0xb4c135898c81bf 0xf1422189f9081a 0xd1c08741d5890e))))))) (q (q (q (q (q (q (w 0x19ec023872b03aa 0x201401081dd0536 0x9ec41f82a90b12 0x232451780db0e2e) (w 0x36c13d80470282 0x13dc1fc8484821f 0x1624402810f07aa 0x11c0a0883f0552)) (q (w 0x77413d80db0e2e 0x120c03d82a8821f 0x12dc27a8755107e 0x9ec0ee810f0946) (w 0x36c38b804701da 0x13d445d843a80f7 0x2072076c4a30e56 0xd5431a874b1012))) (q (q (w 0x13fc21d83d5068e 0x20fc07680950e56 0x128c25b84bb0eaa 0x36c38b80470dd2) (w 0x13ea04ac07b0d9e 0x1962049c6cf0126 0xf543a580031316 0x232410e40ed84f6)) (q (w 0x1c5c04986cf01da 0x10943a540ed81b6 0x201407687550882 0x24c13d82a90b12) (w 0xed402380db0e2e 0x1ec06d8047012a 0x24e21c8b4e80f7 0x256223843916a5)))) (q (q (q (w 0x1d440c981dd13f1 0x840498065012a 0x1d440ee80d08127 0x1d3c2028616812b) (w 0x11dc04a8093008e 0xac204ac1dd0d9e 0x2ad2068c231052e 0x8743d5840505ea)) (q (w 0x121c241832b0e56 0xccc4a6846281b7 0x225c3d5840510a6 0x121c010872b01b6) (w 0x24c04a84770e9e 0x121a023c04700f6 0x225c0c981cb067a 0x1b3c04a807b0126))) (q (q (w 0x2852010c021008e 0x38c53d8b1d0996 0x17dc41885c10ade 0x1692023c35f0b7a) (w 0x1bca03dc5810c0a 0x2114173409388e6 0x228a04ac3ab07fe 0x3cc00a81a50426)) (q (w 0x4fc07a82ad013e 0x1e5c15440db8552 0x43e1af896081db 0x12641cd80630d39) (w 0x1c3c11c86fa8283 0x84e4168b1c83ab 0x2a141f2421d8736 0x1e2c51e807684b3))))) (q (q (q (q (w 0x8c411b82390cca 0xc3c17742f58e7e 0xc3e0a1868685df 0x7fa193c1450d0d) (w 0x5e43e641398272 0xde2199c1930396 0x2ec02c433781ce 0x2ee41b89b680b3)) (q (w 0xd56071836914e1 0x1b321bcc3cf0b8d 0x10542f58477153e 0x69a1bfc2bf0afe) (w 0x44113837f10fe 0x77401541a783ee 0xe3611281a706ff 0x11dc4e782590f05))) (q (q (w 0x2c840fc84090012 0x110458b4393834e 0x8941c984e7076b 0x1fa41c6806503f2) (w 0x69e0d38031044e 0x1c5a1c6c3ab0c41 0xe8639183938742 0x69c12e8191054d)) (q (w 0x89c0fc840b144e 0xc3454280768323 0x230c23484610812 0x340fc8191032e) (w 0x7e41da8225034e 0x15434f4191844a 0x7e412683b480ab 0x89e14c88d6834f)))) (q (q (q (w 0x223c44089a90e95 0x1a7c3b6876f0eb2 0x89c0fc806d0cba 0xa9c0018065052e) (w 0x89c0d388d704d6 0x89e44483c2834f 0x5b4032806d00d5 0x9140d3822902ca)) (q (w 0x594122805c834f 0x1f140ce425d83b2 0x91402d81c900ba 0x69c02dc1d902ca) (w 0x133c0ed805c833b 0x13d40ec8165048a 0x6740d38269061b 0x133c4b7805c833b))) (q (q (w 0x6740ec8165048a 0x6761a388e080bb 0x1a743a4864d0cb5 0xd7c1ed8304848b) (w 0xee61d48a10876b 0x3a202ec1a700b9 0xac116800f0286 0x16c12e830d053e)) (q (w 0x92413481d902ca 0x3fa015c1a700ba 0x11d43b5806b12a2 0x1b40d3802b00ca) (w 0x1aa2015c02b00ca 0x93406582a90f2e 0x16e51688f70462 0x218403b838b044d)))))) (q (q (q (q (q (w 0x1ae06c839a80bb 0x644116406d8756 0xcc01888f681ff 0x15fc16089108067) (w 0x194a0c4c1890022 0x1604154872511e2 0x64629f87930f46 0x8a20d3c3ad07e5)) (q (w 0x5ac12680ff81fe 0x17e02f81888493 0x9340c881a70e49 0x160415486530e2e) (w 0x4ec29f87931062 0x39c0c641898462 0x6460048378831b 0x272a0b3c25302cd))) (q (q (w 0xae405641a7881e 0x360068190815b 0x6464ba804b14e1 0xe6212ec43d0819) (w 0xea43d74269938a 0xde64658690861b 0x1a7c15488070b89 0x69414a43cf8d2a)) (q (w 0x23c59d41a5840e 0x81e0e8897a811f 0x152a14ac0a10a15 0xf6c32d43f98422) (w 0xffc1fe83ab00fe 0xa0c18987dc80ff 0x19a445386f88627 0x86a200c7710f1e)))) (q (q (q (w 0x4cc09e44138536 0x5e44af4425964a 0x81610280aa8877 0x1b821bcc3790d51) (w 0xe2c26341d583aa 0x110e11c8a42887f 0x267a224c2830a3d 0x1c6a227c40d15aa)) (q (w 0x40c4f844498892 0x117603d866888a7 0x18ca1d1c3a3039d 0x232439341c5838a) (w 0x1a8a22fc3d507b6 0x82230c6f101c6 0xd8a01cc0390056 0x11ac4bc436383ba))) (q (q (w 0x8440d4850888d7 0x1aa2236c2ab09e2 0x83a23cc6490482 0x11bc27f420f85d2) (w 0x13ca174c3f105a6 0x16413943f186be 0x2c8c099405984ee 0x9ce1d8807a8267)) (q (w 0x2852237c1e30789 0x17d42ba88d3118e 0x196c11b871888f7 0x12060b680fe88fb) (w 0x5b451681850859 0x12461998064891f 0x125635483b10c91 0x30c16d85910a4d))))) (q (q (q (q (w 0x3d41ba8209006e 0x14fc057852d01e6 0xde1d8813f1382 0x14fc00c852d01e9) (w 0x34c36a813f006e 0xfea01bc23b0762 0xaac15483fd041e 0x1e4c29b85810b92)) (q (w 0x118a057c2810a7a 0x8260c982c3057e 0x20dc2ae8a6f0731 0x2adc195891e85b7) (w 0x71e1f781c686eb 0xfbe37680570d3d 0x255224bc2ed06ed 0x93c4cb449b8fbe))) (q (q (w 0xd7c02382fe8943 0x286c17b82d2808f 0xbfe0b883c085ef 0x6a1e9c11707a5) (w 0x22404d44ab8056 0x12be015882302e2 0x12be25784ab00c9 0x5321cac0890729)) (q (w 0x12d601581f9151a 0x1d44352890d0cc5 0x12fe1d48396897b 0xb7c1a6848f0815) (w 0x1602247c0651642 0x8541218b53161e 0x8c411282ad06ce 0x74400380cb06fe)))) (q (q (q (w 0x73404b8ac3081a 0x102a04bc4b302e2 0x22404b834d096a 0x1c2578249091e) (w 0x6141164097800a 0x1a9c3dc876c844b 0xdfe21c8406869b 0x1db43a583cd0d3d)) (q (w 0xf3a1e6c6390eb2 0x16c0c4869b00aa 0x8c4015827b0536 0x23e43ea8103023e) (w 0x5ac3df80cb15da 0x1c0fc8367000a 0xe5401780030302 0x1400384af012e))) (q (q (w 0x1a8c03c866080b7 0x18f43ae874f0efe 0x16a03ccac308ee 0x92403c802f030a) (w 0xe54032800306fe 0x4ac08f405b812e 0xd1422d88f90faa 0xcc0418007000a)) (q (w 0x7e41b3840d06ae 0x16a019c05b000e 0x2bdc354407986ae 0x1d543c587630cce) (w 0xd7c1f98198812f 0x62441b807a8313 0x2b0c07e8b4f055e 0x1400384af029e))))))))) (q (q (q (q (q (q (q (q (w 0xcc0328079134e 0xbfc02d81350006 0xce124805b0106 0x5c401583c10299) (w 0xc0b884a10112 0x290c3ca879880b7 0x1aac07d890c80f3 0x2643ae407b8cd2)) (q (w 0x16c01583be8107 0x20e04186a280b7 0xfda04cc00505c5 0x7e448883670172) (w 0x6264ac866a81fb 0x29c20ccc3010859 0x162c3f1408f811e 0x290a124c5b7106e))) (q (q (w 0x77c46242e3900e 0x112c1fe876a85ff 0x42c24283d1068e 0x1724278823508ca) (w 0x14f43c988631092 0x8d2180c4e7111e 0x9ec3ff830110ce 0x614567885f00de)) (q (w 0x139c44b81430232 0xa5c0c2885e846b 0xfa180c4e7112e 0xc040a4403f8776) (w 0x2145674235846a 0x8d62738897046a 0x3c436a80d10291 0x344001866481a3)))) (q (q (q (w 0x7a401586f503c6 0x1b6c353864100ea 0x145c184876081a3 0xc06069821f0ada) (w 0x11dc0f3805d0efd 0x8c411d878b0db6 0x19940a286870602 0xac37a80d1028e)) (q (w 0x1db202ec6a703d2 0x1e343c5823b007e 0x1e143bf8469086a 0xfd4218847508ee) (w 0xac37a837b03ce 0x524068c7610cca 0x1d4a0a3c6db0006 0x1e342bb8301958e))) (q (q (w 0x17242a2812d1342 0x1fac23a87930f0a 0x51c353876d00ea 0x1d84332802b0dea) (w 0x17400180d10c82 0x184193405d8db6 0x1bd40018753158e 0x1d84353876d0056)) (q (w 0x18401b833081a3 0x1d4c56389270aa6 0xac37a80030cca 0x190403a8477022e) (w 0x1c343b0876d01a2 0x17636d86a700ba 0x3d407b809d0185 0x24640d382f3095a))))) (q (q (q (q (w 0x90401f84d10a52 0x1e343c5821107f2 0x7440e981ff123e 0x1d8436d87770d7e) (w 0x174c298858b082a 0x17343d185cb1092 0x27602e872307f6 0x119425184eb0f19)) (q (w 0x10d44c388610fe6 0xab411882410f16 0x172c2c58849013a 0x17439183fb0ba6) (w 0xf6c09c878c813b 0x1b6c0668761013a 0xc0436d8357055e 0x1fcc44a409d8cca))) (q (q (w 0x1e2c21a886100ee 0x17439182310482 0x11dc3bf84750f0a 0x1fcc22240cd8db6) (w 0x100a068c91f086a 0x1344269837d137e 0x20141fd80d10f16 0x224c2c285890f46)) (q (w 0xd241a58301019a 0x19943bb873d068e 0x274320805d0e46 0x11dc3bf84750f0a) (w 0xeec1c440cd8db6 0xf6c3b040f78482 0x1da096c78d07fa 0x224c11888610716)))) (q (q (q (w 0x96409685d30b16 0x1e2c06888bb069e 0x1e143bf80cd01ee 0x1b6c39f847508ee) (w 0x190402e87230cca 0x176001876d013a 0x88204ec1df0469 0x102c26b40cd8476)) (q (w 0x1d4a068c05d0326 0x15e428b80f792b2 0x1740e5818b04ce 0x1c343c682890212) (w 0x1bd2096c6a70d0e 0x1740e6812d02ca 0x77c0f0814a825b 0x77c391414780ba))) (q (q (w 0x4b60a3812c8297 0x1740e882ab0295 0x119c2ad85e8828f 0x124033844d02a2) (w 0x2bc409384f10346 0x14dc0d780850c82 0x14f42ba82671092 0x1740d982890212)) (q (w 0x1a9c3c6868700de 0x1aa024c70d025a 0xeec36e40678762 0x1e2c332876d114e) (w 0x217c37a825304a2 0x9ec14187230056 0x15d43d185c904ce 0x17429e853f0f26)))))) (q (q (q (q (q (w 0x1bc09e86a680d7 0x8e41ba878a8213 0x49e0f586f505ea 0x199207bc0f70d4d) (w 0x1ac0a186a714ba 0x1bd4273825b0092 0x112c0dc40498056 0xff427883150352)) (q (w 0x1d8449483db0422 0x16fc40285810c2a 0xa0c13385790ae6 0x1db402487230fda) (w 0x5fc54c40498d7e 0x1ac093821480d7 0xaa41188109039a 0x145c07b406b80ba))) (q (q (w 0x1d4a093c02b0dea 0x49c391412d8752 0x16040a3851700d6 0x1e3413385790ae6) (w 0x3dc37a406b8092 0x2b1410a80f782e6 0x1e2a093c05d03fe 0x4b61cf83e5025a)) (q (w 0xffa0a3c31d0651 0x3dc0e6412d825a 0x49c0a382150212 0x4b43b640f780ba) (w 0x5fc5624109868e 0x4240ff8127890e 0x17407b87930b92 0x77402e40f784f6)))) (q (q (q (w 0x96c03580f70213 0x1bd2024c0490f1a 0x8c402e82f5161a 0x64c068821480d7) (w 0x2a7c10a40d180ba 0x72c3d683410812 0x45c386805d01a2 0x105c21c8aec81a3)) (q (w 0x3443b040f789ae 0x10cc0e540d18212 0x64c024870c825b 0x42409680498316) (w 0x34402e8409042a 0x344024805c8297 0x4b419e81c48093 0x17402481cb0392))) (q (q (w 0xb940dd40498296 0x1ee42bb83d707b2 0x10c41d485c5106a 0x1cf448f84870f16) (w 0x2b1c1878722825b 0x285c1a6806b07ba 0x7a40968347069e 0x1e8c28985c90446)) (q (w 0x256418c853f0f26 0x56c0b986f501c6 0x1d4c024840b1226 0x34402e876d0ec2) (w 0x3da024c1090296 0x124353405d83ba 0x1ae0a381fe8093 0x1fd2068c1830b29))))) (q (q (q (q (w 0x2c3207bc173044a 0x7dc1d14109952a 0xac0c981730e2a 0x4da096c1930212) (w 0x4de38c83a1022e 0x1c5c0a3c3ab0e35 0x21a409b414b8056 0x32c09686fb0296)) (q (w 0x39432986950172 0x210408481951046 0x732084c06f0056 0x2c340b981090302) (w 0x1400384ae8213 0xe3c43a40058212 0x80c21d8185039a 0x140968173016e))) (q (q (w 0x28c41b984ae800b 0x1c5c0968173000a 0xac34a80f10056 0x160158717028e) (w 0x2de01581dd0d91 0x194c05b824b03d5 0x1601586c9000a 0x2a4c0c1818503d5)) (q (w 0xac364800502e6 0x102c0b98912800b 0x70c01586c9000a 0x1fda05bc02b0d92) (w 0x1420584150432 0xea441a41098056 0x1c6434a871b022e 0x32c08487250e2e)))) (q (q (q (w 0x2dc458800b1462 0xecc16a81730df6 0xac36480050816 0x2b5c0ae8a248017) (w 0x2c1358271044a 0x102c3fa81730e2a 0x2e01586c9000a 0x102c00585391619)) (q (w 0x2e01586c9000a 0x2c002840b02a9 0xe6a002c02b0d92 0x1c941d884d315c2) (w 0x14fc3d18831049a 0x3941188653027e 0x210458687170196 0x21c34a882303f6))) (q (q (w 0x1401586c90112 0x2e0ee81ea800b 0x1b240b980050135 0x60400540058056) (w 0x140378173039a 0x4ea002c02b0d92 0x2a4402440878322 0xf5c1ec884e816f)) (q (w 0x4b618580488213 0x6140bd84a9090d 0x4de0ef82990562 0x53c03241478006) (w 0x54609b85348297 0x79c1bd81850561 0x54431e41558532 0xdc192415182aa))))))) (q (q (q (q (q (q (w 0x11dc351878100ea 0x54404681490242 0x845968ac300ca 0x1940a781370056) (w 0x4dc0328999026e 0xd1c23740378056 0x4fc3c985c907fe 0xdc09b86911206)) (q (w 0x2cb4015802113c6 0x1a401586ed02aa 0x9c1cd408d8056 0x7a410f856d0b6a) (w 0x5ec0c284550082 0x840f182b10462 0x23401581370532 0x1a45968ac3006e))) (q (q (w 0xec43b140278056 0xe6c1ce835f0cb6 0x197406c8ae4806f 0x9e0a380268083) (w 0x122046c3d508f5 0x155c3e740bf817e 0x1e4c2c081df0e4a 0x72403781d1027a)) (q (w 0x404561413d839e 0x18454a817d073e 0x1dbc09e832d0dee 0x2c405a81030eaa) (w 0x1d8c08d86890d52 0x1bc09f86a8816b 0x4f607187548237 0x88c2b685170235)))) (q (q (q (w 0x1aa413c81e9027a 0x2242eb80b502b6 0x59437b82cb11a2 0x1e0205ac1931612) (w 0x1e1c1a1847310e6 0x4bc32940b5816a 0xe7c1d483ab0e4a 0x46c04586748237)) (q (w 0x22e38d87170dc6 0x194a08dc11b0e2d 0x57c06580d505e2 0x6c03287190236) (w 0x1c6c38b86750116 0xf7c0e6408b8d2a 0xfcc1d688f08237 0x7e40d085b70c1e))) (q (q (w 0x1274024413d8092 0x53e24f8048828f 0x1220a8c4050091 0x122420541558fbe) (w 0x60e25b804882bb 0xdaa0c8c4bb0091 0x7e402441958912 0x69e25c80488347)) (q (w 0x1220d9c1fd0091 0x122420441b983f6 0x7163d580488387 0x1220e5c98d0091) (w 0x27bc02441cf8c06 0x78653e804883a7 0x1220f3c6c50091 0xbc02441f9951e))))) (q (q (q (q (w 0x7ee3ea8048805f 0x1220fec96f0091 0x2ca40244203903e 0x8561b380488423) (w 0x6fa0b7c16f0091 0x13c02441bf8912 0x3e624480f8809f 0x122112c489099d)) (q (w 0x86c024423585c2 0x94e19780488437 0xd92133c2f90091 0x23e4024426b8912) (w 0x9e6531804884e3 0x1220edc1db0091 0x2a4c024428990de 0xabe52f80488533))) (q (q (w 0x2c5a165c48907c1 0xfdc02442e18912 0x17e02f804885eb 0x12217cc4130091) (w 0xc4c024426184c2 0x71e0e380488603 0xf3217bc2f70091 0x122404b43098912)) (q (w 0xc2e24d8048812f 0x102024c0fd0091 0x67c15540418912 0x2a6054877081fb) (w 0xfec0e8828f0ba5 0x1cc3ac419f91fa 0x1714422849880e7 0x2432147c3dd0752)))) (q (q (q (w 0x9c37c410f821e 0x7940308692861f 0x8433987030e0a 0xea408641e58432) (w 0x1294279410d86be 0xaa412f84928627 0x1724228858b0be6 0x24b4052892b0ba6)) (q (w 0xc561d4835f0b8a 0x1218ec9d51429 0xe3431c40058036 0x16c41ea82688037) (w 0x20141fd8040864b 0x1f843b743278b6a 0xcbe1048af8865b 0xcc6004800f01d1))) (q (q (w 0x166c0c6805b0929 0x1aac02a84568693 0x11e434982690697 0xd2402d80330d52) (w 0x32c1b980e90c92 0x1a6c015869506b2 0xd2605c83850d3e 0xd2400182a50319)) (q (w 0xe6441c84d2831b 0x1e6408b89908693 0x20c46485c2869b 0x19423b8b210e12) (w 0x20c048814c8107 0xac07480330052 0x3241c38385095e 0x23ec10a40838172)))))) (q (q (q (q (q (w 0x65404180e70afe 0x1c2a041c0b90582 0x2234561875f0f82 0xc441a283470b1a) (w 0x65416880b70132 0x15fc019805b0192 0x15fc01480e7085e 0x2e40658083085e)) (q (w 0xa014c8b9031a 0xa4041c373054a 0x1942c682468053 0xb0404180108123) (w 0xa605c80290062 0x2892018c22f0f1d 0x3bc075800303ba 0x2d0a014c0b90052))) (q (q (w 0x1bac31b871908fa 0x1bac1a686e08107 0x32629a85c68173 0xfb2066c0d90199) (w 0x5a456240e78232 0x77c1f680e71566 0x226409b8ab101cf 0x53a073c0e703be)) (q (w 0x1e4c08d40ef8946 0x9ec2ec858103ba 0x2cec0f4815b04ea 0x141c10d411b92fe) (w 0xaa4156827b03a2 0x46e08d855d0b02 0x3d209bc0e3063d 0x53618d80f3092e)))) (q (q (q (w 0x1942c6847700e1 0x1a4c3ff8af480e3 0x65613d85d8831b 0x2cfc486825f12fd) (w 0x4a417c4215846e 0x17d44da84a3091a 0x163437e87450cee 0xf541ed83dd0b5e)) (q (w 0x38c303851d069a 0x1a5c39687310e52 0xaec15982b7056a 0x8dc040421b8572) (w 0x2684389408180ca 0xfec040874507aa 0xc32a83ab0aee 0x1f5c03786fd0666))) (q (q (w 0x1ce415c82b506aa 0x1f242c5872d0436 0x147441b85c90b6e 0x206398872901c6) (w 0x17640e8827b00d5 0xf4a035c239055a 0x1a5a10dc2b9056e 0xadc1c840818102)) (q (w 0x11cc39c422f8572 0x9d641b8272848f 0x1b2a160c21b0d2d 0xad425f42d188ee) (w 0x163439c43118572 0xacc0ee83e8863f 0x16321a7c0810dca 0x10b439c833b0136))))) (q (q (q (q (w 0x253c21c816d02a2 0xc420b6c0810dca 0x253a19dc22f10ca 0x5b4530435582a2) (w 0x5b4005858c82db 0x20437283550e72 0x5842fe416d8872 0x176c302842106da)) (q (w 0xea418885b3106e 0xb1400082bb056a 0x11043a040018102 0x5b439a84310002) (w 0x74c0e7400189ce 0x60c542840d02c3 0x91c39a42898512 0x91c0ee8a98848f))) (q (q (w 0x6bc394816d0002 0xd3c3a040018e62 0x1d1439687310676 0x1cd416887290002) (w 0x93c03b400182da 0xe7c1d587410caa 0xad439483970622 0x1de04086e50572)) (q (w 0x1d020b6c28104a9 0x6fc188839f060e 0x4398872d0e52 0x1bf20dfc0810dca) (w 0x1cb411882c10646 0xac38982b30456 0x124c0f480810dca 0x16bc2c588630bea)))) (q (q (q (w 0xae415d81bf0b6e 0x1b2c23987390002 0x1d120dfc73508ee 0x209c1ed86fd086e) (w 0x32c3968729069a 0x11dc39c86cb037e 0xae415b82b508e6 0x70c39a87310d2e)) (q (w 0x20c403b41bf8002 0x1a5c10d82478b7a 0x1bf439681bf0e62 0x29241a381aa8437) (w 0x1cc415a80030caa 0x6ae0d781bf0d2e 0x40c127ca21050d 0xea433b85e30536))) (q (q (w 0xad40d58741051e 0x1cc415c82b3056e 0x20437280330e5a 0x6ae000821b0e52) (w 0x6ac3a28247045d 0xc7c0df87310e5a 0x16d403b41ab835e 0xaec0f484930bf2)) (q (w 0x6fc39880010572 0xab4103813e8003 0x1da103c58b0f92 0x32c11882070b6e) (w 0x1a5c0008841161a 0x5cc398802b0e26 0x6ac36580810dca 0x9c38d4001837e)))))))) (q (q (q (q (q (q (w 0x8d408f40778ee2 0x6ec0c187248103 0xd6c1ec845f0e4e 0xfec2bb82e50832) (w 0x20d41c987b90732 0x20c42e487170756 0xa4429f87930f46 0x1c7c38c81170f32)) (q (w 0xd0c216411f8002 0x26a0d5c1690872 0x934170409b82d2 0x4ac0fd4169887a) (w 0x65c0b580108257 0x65e48b813a82d7 0x88c59d804b0409 0x1f242b7895914e2))) (q (q (w 0xce41e241bf8002 0x110414c81c502f2 0x70636882a30382 0xa0c145828d0529) (w 0xaa4079821f0eca 0x162c298856f0512 0xffc16a85d306a2 0x11f41d5885101b2)) (q (w 0xcac3ac83cb0cb6 0xd8c24186eb068e 0x1c640e081dd07d2 0x1cbc35b81670882) (w 0x73a0e0c7490eb6 0x60c10883bd04ba 0x2b420e7c25704c2 0x73e00181cf03ba)))) (q (q (q (w 0x8440b282670ad1 0x95c56781cd0666 0xd8a0e6c003039e 0x77400181cd067a) (w 0x8b403441cd8006 0xb341e141cf8196 0x78c1ae888902ce 0x65a0fdc1cd03c7)) (q (w 0x9741084197822e 0xce41db404f809e 0x5ec0c28183085a 0x9e2027c1cd009e) (w 0x13c20641d383a6 0x76c542826103a6 0x7341308183059e 0x11dc4bf86a2809f))) (q (q (w 0x53c03281e9005a 0xf0c22c83830392 0x78417b88890906 0x8c401081cd059e) (w 0x76c0c0817b030a 0xe6a016c55d09b2 0xb5441b802100d2 0x734016840d085a)) (q (w 0x5840bd8185073e 0x60444c402d89b2 0xd1c1db4161809e 0x14d20bdc77107fe) (w 0x1da452187051542 0x7040bd85770e36 0xbdc11881fb009e 0xb42c085c902c2))))) (q (q (q (q (w 0xb3c1cf84d903b6 0xbec52a402d839a 0x13ac1e1846502c3 0x212429984a3034e) (w 0xe7c1ed85770b96 0x5ee0e081cd005a 0x19422081dd0ad1 0x1da4399818388ee)) (q (w 0x69c0b083c2830b 0x10f417b84df08e2 0x5ec399818502c3 0x734027802d059e) (w 0x1d1c167816082f7 0x734027802d02f6 0x1e0c3a3818282c3 0x13c016817b02c2))) (q (q (w 0x137c0d38226805b 0x3a421d822d02fe 0x16c0e6824d0372 0xcc42b440e9805a) (w 0x8a43df817f02f2 0xb4126804f01d2 0x3a6183802d839a 0x69c0b0c8bb07c5)) (q (w 0x13c01687471202 0xbf4163807e82f7 0x128c1ed83e3068e 0x3a40108901034e) (w 0x5ec0e6804f005a 0x1ccc0b0404f8382 0xb448081a7009e 0xf641eb895c805b)))) (q (q (q (w 0x5440fc404f8002 0x2a7c1a0833280ff 0xbac10b804e81d3 0xfec1ff84d301e6) (w 0x1dec3b880a90802 0x82054c4c901e2 0xab42c0855d1676 0x29c2078c1bd036e)) (q (w 0x38c078879f018e 0x24a422584bc818f 0x16e42e987c90206 0x8c410340f18b92) (w 0x2ccc34981730016 0x80a0b0c70b0b1a 0x128c0b082af08a6 0x13c4275827b0506))) (q (q (w 0x21242e485b90ba6 0xa4101417b8b96 0x9ec27780298946 0x212407882af05ea) (w 0xac002817b0b96 0x6c403240f187b6 0x7440d481eb04c6 0xa0c5218a450462)) (q (w 0x5ec20880f102c2 0xac00283db0432 0x3c62e985190b16 0x3c41fd802d1585) (w 0xeac1ff40f187b6 0x29340bf80fe82c3 0x1bc199417b849a 0x2784032417f94e2)))))) (q (q (q (q (q (w 0x11b20c1c2ad0646 0x1ecc2e241858506 0x6a63da84d0834f 0x5b6492881702d9) (w 0xfec2bb820b009d 0xb943d185c909a2 0x1ee402b853f0f26 0x6c607189591286)) (q (w 0x15dc10582eb009d 0x172426884d307f6 0x24ec29f87930f46 0x164a0dbc13b0f72) (w 0x416441c18002 0x73600085968393 0x150a0e9c001109d 0x428141db8002))) (q (q (w 0x7ae00089d883c3 0x6ea052c0010149 0x408341bb8002 0x29e00080a6820f) (w 0x2aa0fdc00112e9 0x41bb40ab8002 0x37e00080de840b 0x83a06dc00101b5)) (q (w 0x4057420f8002 0x21e0008086815f 0xc52084c0010211 0x40a642118002) (w 0x4ae09582708003 0x174c0a7856f1271 0x96c01c414d8946 0x48e09180388437)))) (q (q (q (w 0x1d2a002c02b0009 0xda44ac40418082 0x8ec000422381c6 0x7bc0f081d2844f) (w 0x8aa0e9c21f094e 0xbe0d1802f00be 0x21820f7c23913a1 0xb74169838b1576)) (q (w 0x247c06883e30e8e 0xe6c00c80868453 0x145c2da80f5013e 0x34c4bf856d0a5e) (w 0x27c00a81fa8033 0x812043c04b01ea 0xffc176801507b2 0x201407a80f307f6))) (q (q (w 0x24ec025856d0a5e 0x27e06986d5043e 0xffc00a81150001 0x3d409d87eb07f6) (w 0x34c2978517100a 0xf64245892c802b 0x7840e481f5022a 0x30c29385290ac2)) (q (w 0xbcc00b80a10702 0x28610580f501e6 0xf6417581d30155 0xfec1ff8115003a) (w 0x1e4c2e9813b0fd6 0x82c050852b0a62 0x15b445384d30442 0x34c04f80150c1a))))) (q (q (q (w 0xaf44c1401d8776 0x324050c0110afe 0x3401681fc8157 0x21b2061c0110142) (w 0x200c08b83db1026 0x20941a283471036 0xf6c1af86108193 0x1bc40d8803022e)) (q (w 0x64c37f88250192 0xaf400685eb1042 0x442cd80a1057e 0x152006c0c30156) (w 0x29a2050c3d509fe 0x28414d818102f2 0x1a741ee866b00aa 0xd1c4e940a18d3e))) (q (w 0x11412684808157 0xa5c197404582d2 0x3260de80648187 0x2b204cc0330131) (w 0x29ec1ff82e5003e 0x29fc02580e3043a 0x15b440285b500ae 0x25c1ed12fe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3122240456195116118808366857724225041658363910),(1,1425561),(2,15503646784),(5,127005942538415),(6,94018043199622),(9,37783175050993312446734358),(10,71281879755114352782148243267682295833),(12,122516275364204734410660073199990443573273),(13,684626314170916880),(14,164713282907300581937537245383196120678425),(16,1491030),(17,2039953),(19,16980123835),(20,842273745766621298),(21,1581239),(22,2039922),(23,846779546632380530),(24,138555109113945),(25,12550856839),(27,103372307846721725492936726),(28,1523798),(29,1116992773347090489),(30,1116998272919207993),(31,37783396443450693088903193),(32,12618257556789055389751),(34,136904701304947),(35,299616249518986732075724759071),(36,124257364795506),(37,1282428977981055136912677569802730132826505247),(38,136355147202680),(39,2515308503280075556285756197109812),(41,2332739577330310856679650824142879),(42,16912195614),(44,846779545692635279),(45,16711606407),(46,15772475567),(47,6936818045460558168178),(48,29319808829440772280672285),(49,100061598179351),(50,1425454),(51,12618117929805699014681),(52,12215058455),(53,11807055747080574738487),(54,12618009843414642122777),(56,11677876254),(57,136345482371159),(59,102812659482688),(60,37782289463144991978414102),(61,10552672619532743835735),(62,36573585126071831024336951),(63,9298276035065321767026),(64,1017899288095703154),(65,475423986818837257423935496214),(67,26127463994133958726140578879988668452342176333839),(69,12886179904),(70,8458391237142673787398800298926106),(71,93702302949587880501452831),(72,1053937979980242959),(73,128655075106870),(74,34760196392146288641253398),(75,12618689922695858905176),(76,128655142805639),(77,15503581326),(78,8633945524040234934363),(79,16617317566374688207582504735411003417),(80,8707687458837214502942),(81,11812593799),(82,2332739578539458082276755523690530),(83,15052993577442286829597),(84,4193019261424473302305102704197237504368386070),(85,10588976082248142430233),(86,2028471242300489109506482273075206),(87,5821299173575732107058574642094106),(89,8707777500041624166456),(90,1116995523670302840),(91,1058472919313989746),(92,56221765596258941899366422),(93,15237447501882203758617),(95,1099002566376079474),(96,206716307021912),(97,8670839012187721556125),(98,1139539913509126318),(99,55009334818699218707144735),(100,11677261839),(102,11437526309087280939033),(104,15503769777),(109,3568508561317665567577431767834423411974782986),(111,123623216840922668260892686),(115,128655813894240),(116,129207784399023),(117,12215058583),(118,2398346976348290105366),(119,115460667252850),(120,579425760603833660335813566555),(123,1040455771018879126),(124,1022419382344015987),(125,1135009369000501275),(126,1441187618913361963),(127,1121499123901980838),(130,1058470170803527819),(131,15089589791726120427526),(132,14315123814493904920648),(134,36574249231378683204689949),(135,36574249204354882658844697),(140,138554170466497),(141,21102593315809458855999824321962206650386023374879),(142,1022419930287661190),(143,569510450089573041767461363734),(145,86322065752150),(146,1139547061072363626),(147,1053956674497675439),(148,1433735),(149,842273747042017394),(150,1032479775902164654429017956383),(151,16711876761),(152,8707408186729768165432),(153,102265050619931),(154,1892497),(155,26296534919090934823247901),(156,16980467920),(158,3793263718511453111298992850067481),(160,12618392664777339625542),(163,134155586650226),(165,126455515381784),(166,106695451740485815003176982),(167,134154512908402),(168,129208120270962),(170,7158178972145177116786),(171,842259452384034912),(172,139104126099486),(174,15705333875),(175,3579078226246335963158),(176,1585320400987488281),(177,1751956333227466758),(179,16711696577),(181,71031550081333810429223058),(182,2398342469450127876118),(183,9335151508811345649778),(189,136903694704823),(191,86446866914429972905386015),(193,67132504740101878382090637650126340130),(194,7870515857365382719099762832269346),(195,129206240559238),(196,10552240219536180346906),(198,1121502421831860254),(199,197919140266056),(200,139104664330354),(202,1441255792728088631),(203,3357577669831192469526),(204,1040442028130091145),(205,9298194897145512566875),(206,13872744243490359746616),(207,3549773284930045095105665733976090),(208,1072112597870639041122626953241),(209,102816619585650),(210,307039355139028687716138369052),(211,1292599620019126359),(212,1400686012351053880),(213,15503581327),(214,9150404801458388541468),(216,164715609117155299606560010449384571658266),(217,102816350888050),(219,164715609117155299606559870837244756705302),(220,100617327632498),(221,7626493056676983223126425174900808),(223,8782565635006407006921443971874822),(224,307039356319764441765379637276),(225,15436898419),(226,1058473471284658290),(227,1139527816330846322),(229,124259109585010),(230,1824012830304206920),(231,101166211072023),(234,9150449853955188408377),(235,1032479775976032704315389599826),(237,1837523629186318408),(240,1751918947952836614),(241,16711688344),(242,837755300718526519),(243,846779544618819698),(245,14942272545964605792262),(247,7626953570371634206016490975977494),(248,5111746645576305762677665007599676),(249,11289920813158069854226),(252,1135043460707270770),(254,138555109695602),(255,139103993200816),(256,15705358366),(257,1098993770350174322),(259,130872677081342682534764566),(260,129205704024239),(262,128655142739998),(263,386577386038335467288713041540026365878298),(264,164715775311219592230689599646209231224866),(265,12654984380961251581974),(266,6491138682434297600114784385359897),(269,704571),(273,3210102802481504575514),(274,837770698043023475),(275,25577627984503713000143540547558546620623458746374),(276,9298280536464382591100),(281,128658297012282),(286,1441187618846318617),(289,15705358426),(290,157240364056590),(292,103670001262959567227592760),(295,581890458303198084178522620038),(297,58639839069354975934070898),(300,1139547610694648002),(307,107214867447922),(308,5131994359914411246737367526473750),(309,16711688307),(310,136351924822074),(311,15532703502249109282872),(313,15201053931985456078873),(314,12655403249813537955865),(318,10588976090494949449784),(322,34760196392146838866862102),(328,128658297061440),(329,12550791307),(338,12282355851),(339,12282355882),(357,1139535513315147891),(363,7711175920355039723542),(364,16980582430),(365,1022573837773095336522956595222),(368,1135044010865786995),(369,1589839392301080632),(371,12618090910408166268950),(372,9335007374382219100317),(375,129207784300683),(376,100617059246230),(378,102816619348082),(380,76471716269595242729095282),(383,1058452027854938254),(384,309519467786282299260091490318),(386,3394610782212584628246),(388,5608458779982406811695),(389,581890458266250536891381235826),(390,4464634536726975143992),(391,869297544634531894),(393,37783396492984790827851801),(396,2066283055127776673814),(398,7505108112779465355210474054443063),(400,11807033199947460124720),(401,96722736412686121257410616),(402,344385862230143264171385650378039024353302),(403,129662902481831927279706167),(404,1139539912368390332),(406,138555109081181),(409,129205167054990),(411,824242854582894678),(420,36573843362474465589395478),(421,76166791184672377660489753),(422,3357676757270472679446),(426,129208119910514),(433,16711811247),(439,194076486410296),(444,1116998272918429726),(457,12618437700773613142038),(467,309521584070549423609117614102),(473,1040455772025577647),(474,309519770017737215012013072406),(476,12987070844371909402653),(479,16711680152),(485,136902889455769),(497,16711876816),(498,16980582616),(502,15705358432),(503,6715047236227018670106),(504,36574286205931623916429337),(518,15705358563),(529,129208119943343),(530,1288131758478581774),(531,15570960559),(532,571996609764109550677930729494),(533,1058472369826644083),(539,1139539913509134511),(543,138555110105305),(545,11806479223652350386231),(548,475406757559489587491872391193),(551,1053967119858139311),(554,139103993389232),(558,1020138762372319218139260452929),(560,1035927976699158551),(565,136904969945293),(566,7870515857365382719099762832277538),(575,69823841845915484492710030),(584,129205166784558),(588,12618090910408166268998),(597,12281446447),(600,106115489980569),(601,12282175623),(619,15503999151),(621,37783396492985339442847800),(644,1747451634491162658),(648,1842027226665943074),(649,3449143),(651,3514655),(653,455617246170867498827846647839),(655,2398346975798534291481),(662,3449113),(663,3514649),(664,3547417),(666,1425511),(667,3416349),(680,6457108103609828458526),(684,34759975017706603835285526),(686,3383607),(688,3186995),(695,3547447),(698,3416379),(699,1585335794821455960),(709,3547457),(710,1425515),(722,113650833896797565388070937),(728,34760196396652087829258262),(738,1585333595798208599),(757,1053968766440915078),(760,1950108670390165526),(761,3383667),(762,3416435),(767,34759975017706601956188174),(772,37783396497493888617611320),(969,3383583),(970,2629919),(972,1288079525166702614),(973,1288165845353037846),(977,3449209),(978,8707800018039761018936),(980,837722313356206107),(983,4464634536726975152184),(984,4464634536726706651192),(988,3579064711049407315990),(996,3547423),(1003,10551947485560669921311),(1008,1135043453593067613),(1016,4612208489316651565116),(1017,139103993397456),(1020,139103993348298),(1024,1139513522008596634),(1025,80273610948694),(1026,3514721),(1048,3449175),(1050,3247018808625449877526),(1051,3383639),(1056,1040432131183337622),(1057,136351656386614),(1059,1589819052812451862),(1060,3416445),(1061,1116998272918749241),(1069,1058448728581857446),(1070,1062978718233223343),(1071,106115490054319),(1081,15503769775),(1088,85768349671451),(1094,15704899680),(1095,16912711773),(1099,138554170474672),(1100,138554170089648),(1107,13872496542762679066649),(1108,1135043453391888414),(1110,13651113095329869389874),(1111,4464580488031405129753),(1115,1135013221453201564),(1117,14228791490),(1128,11745443982),(1133,1441220608355999797),(1135,1693481561116835896),(1137,1396207697464320022),(1140,1933520),(1144,13872496542762007986201),(1145,113643639274792352479641625),(1146,684627416971264024),(1153,6715398548333900587023),(1158,1288077324264357913),(1169,3579064714900986707990),(1171,3579060201952221806617),(1173,3579082731499056414794),(1174,3579082731499056414746),(1176,4612122915974116999197),(1181,2066283061724846440470),(1184,10551947485560401289245),(1185,3247018808627060531226),(1187,3247018815222519611406),(1191,15503999159),(1194,1058448728716075162),(1196,1288077325875011610),(1201,127008761045127),(1209,1441218405574606873),(1221,4464548965583463874585),(1242,1139544860908806301),(1243,12618009843415447429145),(1246,117269494144196338226946082),(1250,103674724075314193145274424),(1254,13651113095330674655303),(1255,15772434637),(1257,10589367913558135283737),(1279,127005942538390),(1287,1058449279075868826),(1291,3579082725447916797974),(1311,3579064714901121007638),(1313,1441220604597854264),(1316,3579060207452397232153),(1317,842273746773524627),(1320,139103993200745),(1326,1288059732078313497),(1332,837770698042949747),(1336,1288077325875011598),(1341,12617969311018801094687),(1356,139103993397424),(1357,9297978721614351261750),(1359,1058470170803527855),(1368,128655344214191),(1374,139104597401788),(1377,16644243545),(1378,1053944579198673062),(1381,129208119345182),(1383,15637799054),(1385,127555698098265),(1389,96768768458791),(1395,1134973634403524694),(1397,85772310077578),(1408,842274297670353043),(1422,11437499272096421175318),(1424,15705358383),(1432,100065758928919),(1433,102264782405655),(1441,2398328957001978265617),(1449,15705358422),(1458,136904701657263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15e1fd814d0619 0x5c084841b02c5 0x3342e284d305da 0x15bc2e4860501ea) (w 0x248c2db88370a62 0x19e11d80d900ce 0x13f2066c56f043d 0x174c251858b032a)) (q (w 0x2b0a069c3ff0f62 0x195c5618167077e 0x840bd8038829b 0x534561839f0756) (w 0x76c11e851082c7 0xc143c983170b02 0x5a606a834d0f32 0x9fc2c080fd032d))) (q (q (w 0x1c6c3cc81690f26 0x1a7c06a87670d72 0x8c42fa831c81fb 0x1d2c3cc83ef0a7a) (w 0x1bb40f6869f022e 0x2b0c1cf80fd0056 0x1d641af83a5075e 0x1d2c0a6869f01aa)) (q (w 0xe7c0bd40fd82c6 0x58c07e87051586 0x22645a1849082d3 0x2b4c00d833d0302) (w 0xf94220802307c6 0x354561839f046e 0x1bb43a5814d0d3e 0x58c07e870502d2)))) (q (q (q (w 0x6c0b3871a8037 0xb40b187331586 0x1074029401b9586 0xc6c0e040238446) (w 0x3f6173876280a7 0xb2c127894f16a5 0xe4091872b0536 0x1d5c57386088247)) (q (w 0x57c091867a829b 0x1d2c01c869b0066 0x3dc2c641638e92 0x2af45a9815d0ea2) (w 0x262c3d7827b0946 0x32c091867b07ba 0x1d240a681630066 0xac38b82410072))) (q (q (w 0x22b207bc7550e96 0x20044da81e90946 0x40c1ea832d0d12 0x17d42d882850f36) (w 0x16bc06a87c9121a 0x1d8c04b86a90b6e 0x48e00d80f70ede 0x36a0a6c35f0649)) (q (w 0x58e2c587c90a62 0x5843dc85d30226 0xb541d9858c82cf 0x11a41cd815d0ebe) (w 0xd1c13987a5106e 0x1d6c34e870302ce 0x14120814d0d6e 0x47e08f86fa82d3))))) (q (q (q (q (w 0x11a409841798d2a 0x1a74381824302ce 0x9040a686b70eb6 0x4c6015816902f2) (w 0xe9c41b834708b9 0x90400d82e7012a 0x1c0c26d876482d3 0x5ee00d824102d2)) (q (w 0x5ec34a8005023d 0x47e015801b0262 0x28623480a108a9 0x2840ae820d085d) (w 0xf544e2839705aa 0x1a5434684150422 0x28634e835f0056 0x8043fc84690165))) (q (q (w 0xac34a80a10386 0x28426d86aa8143 0xac59986950482 0x3dc091811f01aa) (w 0xce406840a18036 0x2ce22a84690f4a 0x81c16a85b7006d 0x1d7c2c681730766)) (q (w 0xde00d80b302ba 0x90c3ae84370a69 0x53434e80370386 0x10da01bc01b0482) (w 0x1414880650386 0x3dc01580370956 0xde05081230036 0x14c412280871219)))) (q (q (q (w 0x23cc498860f0f92 0x5a435b869d0eca 0x1c9a068c01b0482 0xdc06887190026) (w 0x48c00d80f70056 0x154201bc0a104b6 0x1a94106858d1496 0x1fe208fc03304b6)) (q (w 0x2cc3d281c3066a 0x1543d740b388d2 0x90408f80b31152 0xdc06580d50d2a) (w 0x48c00d80f70056 0x58c2db40378142 0x43c1208399022a 0x1a7c38d835f01aa))) (q (q (w 0xdc35c87670eb2 0x6c07b802b0246 0x7a401e809e806f 0x40c3878801004e) (w 0x1a2419689590f32 0x16dc03085b10f92 0x1bdc04b86a901b2 0x6c3b187790d82)) (q (w 0x50204bc0370042 0x10a416a833904ea 0x1bac059815d0486 0x34204fc021029a) (w 0xec04f817b04b6 0x27e03480210036 0x45c1ed830f0dc1 0x1a44375810f0b62)))))) (q (q (q (q (q (w 0x1a4010823b007a 0x2e4358801c8143 0xd241e48117081e 0xd7c2d88285021e) (w 0x58418d804a8173 0x2c742b68805064e 0x1adc3ad86eb0e06 0x84c173404b8172)) (q (w 0x12c348869d0d26 0x1c74142801c8097 0x1a5438c86b30dc6 0x1b0c3bd801c8173) (w 0xa141d386f901a3 0x25640438a7081ef 0x1ebc3e4853107d6 0x1d9447984a50c1e))) (q (q (w 0x21e07b86b70dd6 0x1a4434e88a907e1 0x96c05c8027010e 0x1a404f80a10096) (w 0x25c01b80210036 0x1f2406d80768097 0x16dc38285810a56 0xc4c08b811505b6)) (q (w 0xfc4034823b0082 0x1dbc376835f021e 0x1ae43b387590d3e 0xdc010801b0096) (w 0x10614d8252806f 0x1442025c2e30aed 0x76c0f9826504fe 0xd6c1b0831b0ac2)))) (q (q (q (w 0xe6411e83fb0212 0x20c42c085c905ca 0x1e4c49387b90aea 0x1e6c08b853d0a7e) (w 0x1b043bc82190e1e 0x1d8c06a802b0e4a 0xa43f840778d52 0x1e3c3f082f504f6)) (q (w 0x1dc019804104a6 0x1aa406a815f0d12 0xa63b187430eaa 0x1434a80d502f1) (w 0x59a03bc0390056 0x1af43ba87990156 0x21e120858d00e2 0x21a005cab10015))) (q (q (w 0x1634038870b01aa 0x25e01c801b0016 0x2c2c6409f86aa 0x27e04f83550ebe) (w 0x9ec2e9858b12e5 0xd1c1a9832902c2 0x28612084690f4a 0x45c05cc2d713a5)) (q (w 0x8cc06a80f78f32 0x42601c80a10402 0x27c08480a10485 0x169204fc01b0072) (w 0x7142c587a30672 0x15dc21885d30b9a 0x1ea084c241007e 0x35408480fb0172))))) (q (q (q (q (w 0x1ee01c801b1596 0x15dc05cc419108d 0x3ee3848711007e 0xe407d80f70695) (w 0xd2c59940fb8482 0x25a087c03901aa 0x27c08780fb00f6 0x6c01b802900ee)) (q (w 0xe6c00f800080f7 0x20dc2968113048a 0x16144c580ed13a6 0x290c14183470b02) (w 0x1a74381876502ce 0x43c03d86b70eb6 0xe403b8241013e 0x601b801b0052))) (q (q (w 0x24b425183590405 0x1de1ee810b0f5e 0x1d5c13d83db1315 0x1dc33d804104a6) (w 0x1c5c3a4869b0482 0x1de02482c30056 0x17a03dc2410279 0xf7408f898b04f6)) (q (w 0xcc020866b0142 0x94c335405f80f6 0x1aac4c5893104f6 0x1ec34e805f00aa) (w 0x1dc02482c30482 0x64c14840498066 0x22c00280650256 0xac00080490956)))) (q (q (q (w 0x600d80370052 0x712002c1a30015 0x14fc16a87a311be 0x35408b8799106a) (w 0x1d2c024c69f0053 0xac38d876f0482 0x9f441a405f8eb2 0x1a7c06a81170f32)) (q (w 0x223203bc74b0ed2 0x1c1403b805f0016 0x1dbc12080370036 0x43ac802b0e36) (w 0x17c03d869e80bf 0x1c6c3b7874b006e 0x16da000c02b0002 0x544214405f819a))) (q (q (w 0x107c05b878080f7 0x250c18c82d502b6 0x25e3b186a9022e 0xc840ad81d11589) (w 0x5408b85890632 0x25c3c3858d0d52 0x1b0437b870f01b2 0xdc00d87630ef2)) (q (w 0x25e000803b0042 0x1a4c04fc1210039 0x1b84358870703ca 0x28407b86aa816f) (w 0x33601080b70096 0x1b42968025044d 0x16144c581130442 0xa0c4ac855d106e))))))) (q (q (q (q (q (q (w 0x1d944e982731486 0x1c0c0b380a1068e 0x1adc3ad869d0dd6 0x8404b8069019a) (w 0x336000803b0036 0x19c07dc2d510e5 0x1a443508201035e 0x25c05b80f7010e)) (q (w 0x33401d801b0042 0x21e0008069006e 0x97c29682271315 0x87c0368585004a) (w 0x20dc08982150442 0x274c13989590aba 0x1bac3818167068e 0x21c35b875b0d3a))) (q (q (w 0xec010801b00d2 0x2ea043c0970002 0xfec02b85c906b2 0xa7409284fe80af) (w 0x17241fd83d5065a 0x1e640af87930d12 0x3643548763088e 0x8437b87250e1e)) (q (w 0x178420c818e812f 0xd6c1ec81cd0376 0xb941cc83fb0aee 0x1ee43d188310b92) (w 0x45c29f8793124e 0x1bac37086910f32 0x1bc205dc23b0dde 0xa429f892704de)))) (q (q (q (w 0x1b843488799022e 0x302014c0bb0dd6 0x45c29f81b70f46 0xcf456740cd8f32) (w 0x22ba07bc1ff1532 0x19c085c419083e 0x2b2c03886a3035e 0x2ec05b80cd0d42)) (q (w 0x89a033c0210052 0x3d411083fb002e 0x44c298856f0b92 0x250c52485b7106e) (w 0x42c3ae401780da 0x1c0c00b82d500f6 0x19c35b875b0d3a 0x6c03480bb0052))) (q (q (w 0xbb402740298042 0x15dc06088f1042e 0x181407980f507f6 0x16dc41b85310b92) (w 0x13e06c806d1246 0xdc00d8029012d 0x250a014c0870002 0x163408b878101f6)) (q (w 0x1c3c3c386a908e6 0x19e01087630dee 0x1ee40ef87a30339 0x1e6408b858d0a7e) (w 0x1b8437186910de6 0x21cc10040978dd6 0x13c06682d500e2 0x8405d8097016e))))) (q (q (q (q (w 0x5c07d858c816f 0x1a74381875f0486 0x25c05b86b70eb6 0x6c03480670176) (w 0x21c0008021006e 0x6d403240178052 0x15b419083230442 0x1bdc35480150b12)) (q (w 0x1d0c3b187790d82 0x2e437840298076 0x1be4084803f0aee 0x19e01086eb0142) (w 0x14b440285770151 0x21e2c285890f46 0x57c3b986bb0039 0x76032807108ee))) (q (q (w 0x82419180a1010d 0x13c16a807b003a 0x3ba038c25b0042 0x183c4db88a706b2) (w 0x640f481a10b6e 0x1a7405087651262 0xa403380710d6e 0x8401b801b00d2)) (q (w 0x401d801704b6 0xa607480648033 0xc8411081d115b5 0x5405a85890ada) (w 0x1bdc3c386a90b1a 0x6c3b187790d82 0xba200ac0690076 0x5d416f80350332)))) (q (q (q (w 0xa6c17c81c70112 0x10c40e88896806b 0x1be4043803f0642 0x163433886f1006a) (w 0x1a44379815f08e6 0xec00d86e70dd6 0x540758069006e 0xfe00080170032)) (q (w 0x19e4e980350311 0x19c4ac815900c9 0xd1c1e389d30f4a 0xf741ea80d304d2) (w 0x13c16a84290586 0x34435540678042 0x8044e9895880e3 0x9a40338347078e))) (q (q (w 0xf6c1ee807101a6 0x8402b83d504b6 0x37c00f810680cf 0x274c1728a5d014e) (w 0xd41a3806d0cfa 0x1adc1ea80d3138a 0x2562043c72f0eb6 0x46c08187b90156)) (q (w 0x90c2c68087111e 0x19c397869d0ebe 0x3ac00a803f00ae 0x8401b801b00d2) (w 0x64000803b002e 0x1fc0828154802b 0x54403d82df067e 0xfe18786e28033)))))) (q (q (q (q (q (w 0xb540f4805f00d9 0x3640a8807b03f2 0x6f40df405f8476 0x29c40368065003e) (w 0x17243e4883702fe 0x1e3c35485770ba6 0x1bdc39280d9004e 0x240a033c25b0042)) (q (w 0xa5c0a28103141e 0x1f24338890d027e 0x1a434885d302be 0x6c371803f0aee) (w 0x5400b80010042 0x22c04f869480db 0x1fe11d86b30e3a 0x214185811d0291))) (q (q (w 0x3a403f82ff0112 0x6c00e82090526 0x8ec01080d904b6 0x8ec02782d500f6) (w 0x6c033806d01b2 0x5c0008021006e 0x2742c6401d802a 0xfe37186f3007e)) (q (w 0x9c2c6809d0f1d 0x1c2027c7250f0e 0xf6c1ee807f004e 0x364027823b00ae) (w 0xdc00d801d007e 0x5c12d80010042 0x30c0a4401d802a 0x19417f81df010a)))) (q (q (q (w 0x17c3ae803f88ee 0x1d8c01080370036 0x13e01380010dd6 0x9c02781190485) (w 0x5c00a801d0e32 0x1c140248076802b 0x1bb411d80210eb2 0x22ec0e38770802f)) (q (w 0x274c224867f04f6 0x1e6408b81370a3e 0x2234073871b0d3e 0x1d643998705002e) (w 0x84376823b01b2 0x5440638028802f 0x1e540bf401d8042 0x1da423b80650646))) (q (q (w 0x1ccc010869f003a 0xfc3b4401d8dda 0x7438d80270032 0x6c3b786ed0e66) (w 0xcf423f84288033 0xc644e982d502b6 0x19fc44089411286 0x1a7c06c823b0eb2)) (q (w 0x5d423f89d2803b 0x25644b1808905be 0x7408d810302ae 0xfb4073871b0d3e) (w 0x36400b8019111a 0x1ccc3b786ed0476 0x8401b801b002a 0xcc12740018002))))) (q (q (q (q (w 0x1e6408186510536 0xec2db87c90276 0x199c32b814d05ce 0x6c0af86470cb2) (w 0x29440dd40158002 0xe641fd835b07b2 0x20c42e482e5068e 0x1e4c41a87b90f46)) (q (w 0x139c3cc81170a7e 0x660198040802f 0x5bc10f84a30351 0x40c400827703d2) (w 0x64327803d036e 0x5400b86510536 0x196433386570cbe 0x196c0af86470ca6))) (q (q (w 0xea00ac0010036 0x60c13d8231005e 0x19440f081eb08da 0xe6c08a8111003e) (w 0x236c09d813f0f32 0x162c3e488371092 0x16c42e985c90b96 0x5433483db0aee)) (q (w 0x195c325865f0036 0x196c32986590cce 0x89406240158002 0x5ac215401d81f2) (w 0xcc0fb89ff030e 0x8c40e7822b003a 0x1a400080cb0cae 0x194c333801b0166)))) (q (q (q (w 0x26f4032401d8002 0x142413f851b02ca 0x68c328864b0cbe 0x5dc0b8814a8053) (w 0xa40f0804311ea 0x8fc0e7822b0372 0x32c333864b0462 0x192407080dd00d2)) (q (w 0xca2014c0010cb2 0xd1c1a983ff06de 0x7401484690f4a 0x432986670036) (w 0x2944e68498803b 0x20dc1ed835f094a 0xbe2bb85c90be6 0xa402582f50ca1))) (q (q (w 0x1a400e8669005e 0x6c32e80150196 0x111c33386590c96 0x432d86490ca6) (w 0x20c40f78398802b 0x14f200ec7a30a26 0x45c00b8047011a 0x196c32480690fae)) (q (w 0x193c33386590036 0x9c328865d0056 0xba00bc001002a 0x19a422386670c96) (w 0x196400d865d002e 0x322014c0010cb6 0x7c32881bf0666 0x4fc3cc839b00de)))))))) (q (q (q (q (q (q (q (w 0x174c2e487c9106e 0x192403480290aee 0x5c334865d0cb6 0x6c00a802b0c9e) (w 0x198200ac0010cb2 0x198c239858d09ae 0x5e000801502ba 0x432b80190015)) (q (w 0xd4328400b802a 0x193c01e80eb019a 0x6c0af86470016 0x197400b86670cae) (w 0x19842c686490cb6 0x400a866308e6 0x1a400288408017 0x1634330800b0196))) (q (q (w 0x400a866308e6 0x23c1904005802e 0x1984078864f007a 0x11cc2c587c90ade) (w 0x196c32485770ba6 0x5433186590036 0x1433480170ca6 0x16000865d0002)) (q (w 0x194415882310199 0x5c3338027053a 0x191c034858d03be 0x192400d865d00c2) (w 0x54331865b0cb2 0x4002802b0c9e 0x174c2f886508017 0x2c3348577013a)))) (q (q (q (w 0x196c32e864900d2 0x54331801b0b1a 0x6002802b0002 0x1638180130e21) (w 0x110459080c505c1 0x3e4112804500ca 0x2005c001049a 0x36a005c00b005a)) (q (w 0x14c411b890d022a 0x1ac4383858b0f92 0x15642db86e10df6 0x36a009c0d505ce) (w 0x44c29785170b02 0x2c7449d856d0aba 0x1bac381823703da 0x4c35b875b0e32))) (q (q (w 0x238c103401381aa 0x2c009802c802b 0x2e000801b0072 0x200a009c0450001) (w 0x1940c982ef1602 0x2d4c126874f08ee 0x59407f401780b6 0x16c200cc001049a)) (q (w 0x1da43ae82590336 0x2c8423b89cf0e6e 0x35400c801f80ca 0x70c000801b002e) (w 0x2d9200bc00b0026 0x2c000842302ba 0x1fcc23582288033 0x17fc1a383db0122))))) (q (q (q (q (w 0xc2404180950b62 0x640328435026a 0x2cc401080010036 0xd1c1b14019802e) (w 0x3a412183ed012a 0x2cc4010800b0002 0x7c00c81c3002e 0x400d80190386)) (q (w 0xb400b8b310042 0x69410f400b8002 0x15bc15482ad163a 0xa142db83db0b16) (w 0x1a411b89b70b62 0x1a7c1af80130d22 0x1a8434686950d3a 0x4e005801b0d36))) (q (q (w 0x2a7c0f081850d25 0xc0c028858b1092 0x174c2e580cf01ae 0x15dc2d8892b125a) (w 0x19416c86ab00aa 0x1a8c1af820108ee 0x1a6c350868d0d2a 0x4c0e1869d0d3e)) (q (w 0xb400580010036 0x14382400b8002 0x2c0f18000800b 0xd1c1b180648017) (w 0x188451f894700ea 0x6c022813500d2 0x2c32486590002 0x196432e865b06be)))) (q (q (q (w 0x2a7c32840138016 0x24ac4968303022e 0xf6c12c8668802f 0x1943318017139e) (w 0x195c000847708e6 0x196c1af86490cba 0x19840e1801b0cb2 0x4016800b0026)) (q (w 0x2e3d487588003 0xbc2009c58100d5 0x29a200bc001066e 0x1200cc0010496) (w 0x75437080e3029a 0x1c0c136870f0df6 0x7407e40058042 0x6e41883931062))) (q (q (w 0x1d9200ec15d09ad 0x1c642c2844300d6 0x38c2ac801b0ec6 0x174001401b8436) (w 0x4001801d0002 0x5e00b8020803b 0x118a00cc1650031 0x2400782bf001a)) (q (w 0x400c80028013 0x1fe419a81388033 0x1a4a00fc01d0386 0x38c1da4005800a) (w 0x210c1d480310d52 0x6c54d892c8053 0xbc3554033822e 0xa4019868d0d52)))))) (q (q (q (q (q (w 0x1baa014c44706be 0xa434e80730036 0x70c1778017000a 0x640008003003a) (w 0x7b40114005803e 0x70c07480188037 0x7e0008003003a 0xbbc00483cb0009)) (q (w 0xc00e81c3139e 0xd7c00d40058002 0x2c3b487050dda 0x6bc00287590d3e) (w 0x70c1778017088e 0x7c0008003003a 0x70c000800301d2 0xa4c2f54005803a))) (q (q (w 0xc04c82f101ca 0x1400e80190002 0x2e0ee81268013 0x80423080e30125) (w 0xea4097804c802f 0x141f68001073e 0x660048021003a 0x1bc1a38acf084d)) (q (w 0xd7c00c8947147e 0xfb41218201002e 0x400180090042 0x1c42002c005003a) (w 0x263b286f90fae 0x12c200cc1430001 0x77c0a180f7053e 0x6e0008003000a)))) (q (q (q (w 0x5c121818b032d 0xcf413d88d10466 0x6c128800b10be 0x1400e802b0042) (w 0x7c200bc0010006 0x9ec56780b50752 0x3a442f80e7112e 0x77c447826b04a2)) (q (w 0x70c01580210286 0x40018005004e 0x1aa200bc01d002e 0x1a74349866b021a) (w 0xac010826b0d3e 0x140a18017000a 0x75c017401b8002 0x22a41dc83a90b96))) (q (q (w 0x1aac02a835f0d52 0x1a740a1866b031a 0xac010869f0d1a 0x96c0008003002e) (w 0x16002801b004e 0x67c057806f0849 0x19c4421828107ba 0x400186ef0d5e)) (q (w 0xea406640178266 0x6e07181ad0d12 0x285c0a98779041d 0x1840b682390556) (w 0x6c09b828107ba 0x14f43c985370b02 0x1400b80e312b2 0x4da00bc1330072))))) (q (q (q (q (w 0x1bac33e87630472 0x212c09b867e8037 0xe400d80170dda 0x1b840f2870e802f) (w 0x3940064017802e 0xbc425982a5054e 0x4001800d8002 0xb404580170037)) (q (w 0x15bc00a4017800a 0x76141812c802b 0xc04141806f033d 0xc002878f065a) (w 0x2200fc1170002 0x174c2e587c9003a 0x6da004c039000a 0x1be43bd80e30472))) (q (q (w 0x69c3eb401d8aee 0x1c9c371872507b6 0x8e0d5809a8043 0x1f5c141812d0a79) (w 0xa600288430062 0x24014801d003d 0x8408b8039000a 0x8c00140098072)) (q (w 0x94056401d8002 0x29ec11083ff05ca 0x44c2ae88050736 0x16042c4824907ce) (w 0xa0c221807d01da 0xf1c2e2401f8472 0x542db85d314f6 0x75413680e30362)))) (q (q (q (w 0x1b8437d87070e1e 0x400180050e0a 0x64445d40218072 0x3dc227800b017e) (w 0x2e002826703ba 0x8400080030012 0x4c3b840098036 0x38c3eb80790f26)) (q (w 0x1bb4425876f07da 0xe401080090e36 0x14a004c01d0036 0xffc2e282e506e2) (w 0x16dc2e9839b14f6 0x1cc11c801f002a 0x1bac03187030ec6 0x1c6435b875b0eb2))) (q (q (w 0xe400080030012 0xb400d80170242 0x2c3554009800a 0xc00683790096) (w 0x1a4c34e86950002 0x1a7c01c86a90752 0x26002802d0012 0x50c0058251116d)) (q (w 0x2401580010006 0x2f427a814e8013 0xc2c0aa885d0542 0x2241a080590022) (w 0xb0c20681930666 0x7e2005c293000a 0x51c45d88e909ea 0x3c0d981e70396))))))) (q (q (q (w 0xa4c0ee80a30bd6 0x2c040800501d2 0x400180050526 0x14016801d0012) (w 0x22408e830a8017 0x36161840d0666 0x3407481290bd5 0x2400e800b0526)) (q (w 0x4e0008003000a 0x3c0d982f903f1 0xa4c0068013000e 0x740058005005a) (w 0x1e00080030012 0x5f40a7843f0201 0x216c57580bd0162 0x5540fc840d12aa))) (q (w 0x7640fe80a30022 0x74149802d04a2 0x1c00c8027000a 0x80030012) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h80 h84 h90 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1285 u81 81) u90 90),Z2488,Z3849⟩,⟨Z332,Z1503,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3953⟩,⟨Z615,(R u98 Z1841 98),Z3317,(R Z4054 u107 107)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u34 Z2137 34),Z3614,Z4156⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1366 u31 31) u59 59),(R Z2618 u59 59),Z3895⟩,⟨(R u1 Z414 1),(R (R Z1552 u86 86) u90 90),(R (R Z2964 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨Z671,(R u34 Z1922 34),Z3385,Z4074⟩,⟨(R u18 Z1081 18),Z2224,Z3661,(R u18 Z1081 18)⟩⟩,⟨⟨(R u84 Z184 84),Z1413,(R u120 (R u84 Z2691 84) 120),Z3915⟩,⟨(R Z483 u2 2),(R u98 (R u65 Z1694 65) 98),(R (R Z3013 u90 90) u114 114),Z4013⟩,⟨(R u80 Z814 80),(R u111 (R u103 Z1999 103) 111),Z3464,Z4099⟩,⟨Z1156,(R (R Z2270 u107 107) u112 112),Z3741,Z1156⟩⟩,⟨⟨(R u65 Z238 65),(R Z1468 u31 31),(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨Z530,(R Z1796 u107 107),(R (R Z3120 u123 123) u128 128),Z4034⟩,⟨(R Z938 u20 20),Z2077,Z3553,(R Z4130 u109 109)⟩,⟨(R u120 Z1218 120),Z2339,Z3799,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1296 18),(R (R Z2538 u81 81) u114 114),Z3860⟩,⟨(R u103 Z345 103),Z1510,Z2912,Z3959⟩,⟨Z621,(R Z1875 u39 39),Z3323,Z4059⟩,⟨(R u84 Z1021 84),(R u98 Z2154 98),Z3618,Z4161⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨(R u1 Z421 1),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2971,(R Z3979 u79 79)⟩,⟨(R u80 Z698 80),(R u98 Z1942 98),Z3417,(R Z4081 u107 107)⟩,⟨(R u18 Z1089 18),Z2229,Z3703,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1427,(R u55 Z2701 55),(R Z3919 u79 79)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),Z3071,Z4019⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z2026,Z3489,(R (R Z4114 u107 107) u109 109)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2285,Z3758,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z275,(R (R Z1473 u31 31) u61 61),(R u120 Z2781 120),Z3939⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1810 34),Z3196,(R Z4039 u107 107)⟩,⟨(R u84 Z950 84),Z2089,Z3574,(R Z4135 u112 112)⟩,⟨Z1235,Z2344,Z3817,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R Z374 u16 16),Z1519,(R (R Z2935 u59 59) u61 61),(R Z3964 u79 79)⟩,⟨Z631,(R Z1903 u109 109),Z3328,Z4064⟩,⟨Z1063,(R u98 Z2163 98),Z3633,Z1063⟩⟩,⟨⟨(R u65 Z129 65),Z1394,Z2647,Z3904⟩,⟨(R u65 Z437 65),(R (R Z1654 u95 95) u128 128),Z2989,Z3985⟩,⟨(R u80 Z713 80),(R u98 Z1950 98),Z3439,(R Z4085 u112 112)⟩,⟨(R u55 Z1133 55),Z2233,Z3719,(R u55 Z1133 55)⟩⟩,⟨⟨(R u1 Z212 1),(R u84 Z1437 84),(R u55 Z2712 55),Z3924⟩,⟨Z517,(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),(R Z4024 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z2041 103),Z3496,(R Z4119 u107 107)⟩,⟨Z1182,(R (R Z2300 u47 47) u61 61),Z3763,Z1182⟩⟩,⟨⟨Z302,Z1490,(R (R Z2804 u86 86) u114 114),Z3944⟩,⟨Z565,(R u34 Z1814 34),(R (R Z3201 u61 61) u64 64),Z4044⟩,⟨Z960,(R u34 Z2122 34),Z3582,(R Z4140 u112 112)⟩,⟨Z1256,Z2375,Z3830,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1341,(R u55 Z2600 55),Z3875⟩,⟨Z402,Z1530,Z2958,(R Z3968 u79 79)⟩,⟨Z643,(R u34 Z1911 34),Z3339,(R Z4069 u109 109)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2193 u47 47) u59 59),Z3641,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),Z1401,(R u120 (R u84 Z2680 84) 120),(R Z3909 u112 112)⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),Z2994,(R Z3999 u112 112)⟩,⟨(R (R Z746 u16 16) u47 47),(R u111 (R u103 Z1989 103) 111),Z3456,Z4093⟩,⟨(R u55 Z1142 55),Z2241,Z3733,(R u55 Z1142 55)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1443 u90 90),Z2733,(R Z3929 u107 107)⟩,⟨Z522,Z1766,Z3113,Z4029⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2064,Z3524,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u84 Z1213 84),Z2331,Z3774,(R u84 Z1213 84)⟩⟩,⟨⟨Z317,(R (R Z1499 u95 95) u125 125),(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3948⟩,⟨(R u80 Z596 80),(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),Z4049⟩,⟨(R u84 (R u82 Z997 82) 84),(R u34 Z2131 34),Z3595,Z4149⟩,⟨Z1274,(R (R Z2456 u47 47) u64 64),Z3840,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1286 u81 81) u90 90),Z2511,Z3854⟩,⟨(R u103 Z333 103),Z1504,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3955⟩,⟨Z618,Z1852,Z3318,(R Z4055 u109 109)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u98 Z2145 98),Z3615,Z4157⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1367 u31 31) u59 59),Z2623,Z3896⟩,⟨(R u1 Z415 1),Z1606,Z2965,(R Z3975 u79 79)⟩,⟨Z681,(R u34 Z1923 34),Z3392,Z4076⟩,⟨(R u18 Z1082 18),Z2226,Z3670,(R u18 Z1082 18)⟩⟩,⟨⟨Z194,(R Z1418 u20 20),(R u120 (R u84 Z2692 84) 120),Z3916⟩,⟨(R Z484 u2 2),(R u98 (R u65 Z1695 65) 98),(R (R Z3015 u90 90) u114 114),Z4015⟩,⟨(R u80 Z815 80),(R u111 (R u103 Z2002 103) 111),Z3465,Z4100⟩,⟨Z1158,(R (R Z2271 u107 107) u112 112),Z3745,Z1158⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1469 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨Z531,Z1799,(R (R Z3122 u123 123) u128 128),Z4035⟩,⟨(R Z940 u20 20),Z2080,Z3559,(R Z4131 u109 109)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2341,Z3806,(R u120 (R u84 Z1226 84) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),(R (R Z2539 u81 81) u114 114),Z3861⟩,⟨(R Z347 u79 79),Z1513,Z2922,Z3960⟩,⟨Z622,(R u103 Z1881 103),Z3324,Z4060⟩,⟨Z1023,(R u98 Z2157 98),Z3619,Z4165⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨(R u1 Z423 1),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2972,(R Z3980 u79 79)⟩,⟨(R u80 Z700 80),(R u98 Z1943 98),Z3432,(R Z4082 u107 107)⟩,⟨(R u18 Z1093 18),Z2230,Z3706,(R u18 Z1093 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u84 Z1428 84),(R u55 Z2703 55),Z3920⟩,⟨Z512,(R u98 Z1731 98),Z3087,Z4020⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),Z2029,Z3491,(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3759,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1478,(R u120 Z2782 120),(R Z3940 u79 79)⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 Z1811 34),(R (R Z3198 u61 61) u64 64),(R Z4040 u109 109)⟩,⟨(R u84 Z951 84),(R (R Z2112 u107 107) u109 109),Z3575,(R Z4136 u112 112)⟩,⟨Z1247,Z2345,Z3820,Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1305 18),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R Z377 u16 16),Z1520,(R (R Z2938 u59 59) u61 61),(R Z3965 u79 79)⟩,⟨Z632,Z1905,Z3333,Z4065⟩,⟨Z1064,Z2166,Z3635,Z1064⟩⟩,⟨⟨(R u65 Z130 65),Z1395,(R (R Z2670 u20 20) u56 56),Z3905⟩,⟨(R u65 Z440 65),Z1659,Z2990,Z3987⟩,⟨Z716,(R u103 Z1985 103),Z3445,(R Z4086 u112 112)⟩,⟨Z1135,Z2235,Z3721,Z1135⟩⟩,⟨⟨(R u1 Z213 1),(R u84 Z1438 84),(R u55 Z2713 55),Z3925⟩,⟨Z518,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3096 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u120 (R u103 Z2043 103) 120),Z3498,(R Z4121 u107 107)⟩,⟨Z1184,(R (R Z2302 u47 47) u61 61),Z3764,Z1184⟩⟩,⟨⟨Z305,(R (R Z1495 u95 95) u125 125),(R u63 (R u55 Z2817 55) 63),Z3945⟩,⟨(R Z588 u16 16),(R u34 Z1815 34),Z3220,Z4045⟩,⟨Z961,(R u34 Z2125 34),Z3589,Z4141⟩,⟨Z1259,(R (R Z2377 u109 109) u112 112),Z3833,Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1344,(R u55 Z2601 55),Z3878⟩,⟨Z406,Z1536,(R (R Z2959 u123 123) u125 125),(R (R Z3970 u79 79) u107 107)⟩,⟨Z650,(R u34 Z1916 34),Z3355,(R Z4070 u112 112)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2195 u47 47) u59 59),Z3642,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1404,Z2681,Z3910⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),Z2997,Z4005⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u103 Z1991 103),Z3460,Z4094⟩,⟨(R u55 Z1145 55),Z2242,Z3735,(R u55 Z1145 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1447,Z2745,(R Z3930 u109 109)⟩,⟨Z524,(R Z1769 u39 39),Z3117,Z4031⟩,⟨Z917,Z2065,Z3525,(R Z4125 u109 109)⟩,⟨(R u84 Z1214 84),Z2332,Z3789,(R u84 Z1214 84)⟩⟩,⟨⟨(R Z323 u39 39),Z1500,(R u120 Z2897 120),(R Z3950 u107 107)⟩,⟨(R u80 Z598 80),(R u98 Z1836 98),(R (R Z3225 u125 125) u128 128),Z4050⟩,⟨(R u84 (R u82 Z998 82) 84),(R u34 Z2132 34),Z3596,Z4151⟩,⟨Z1277,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3841,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),Z2525,Z3858⟩,⟨(R u103 Z336 103),Z1507,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3956⟩,⟨Z619,Z1861,Z3319,(R Z4056 u112 112)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u98 Z2148 98),Z3616,Z4159⟩⟩,⟨⟨(R u1 Z104 1),Z1370,Z2624,(R Z3897 u79 79)⟩,⟨(R u1 Z417 1),Z1617,Z2966,(R Z3976 u79 79)⟩,⟨(R Z694 u16 16),(R u98 Z1936 98),Z3395,Z4077⟩,⟨(R u18 Z1087 18),Z2227,Z3690,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z195 1),(R u84 Z1425 84),(R u84 Z2693 84),Z3917⟩,⟨Z486,(R u34 Z1716 34),(R (R Z3016 u90 90) u114 114),Z4017⟩,⟨(R u80 Z817 80),(R (R u103 Z2007 103) u119 119),Z3467,Z4101⟩,⟨Z1161,Z2281,Z3749,Z1161⟩⟩,⟨⟨Z244,(R (R Z1470 u31 31) u61 61),Z2753,Z3937⟩,⟨Z541,(R u34 Z1800 34),(R Z3123 u128 128),Z4036⟩,⟨(R u84 Z948 84),Z2086,Z3560,(R Z4132 u109 109)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2342,Z3813,(R u120 (R u84 Z1227 84) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z353,Z1515,(R (R Z2933 u59 59) u61 61),(R Z3961 u79 79)⟩,⟨Z628,Z1888,Z3325,Z4062⟩,⟨Z1038,(R u98 Z2160 98),Z3620,Z4166⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨(R u1 Z424 1),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2977,Z3981⟩,⟨(R u80 Z701 80),(R u98 Z1944 98),Z3434,(R Z4083 u109 109)⟩,⟨(R u18 Z1094 18),Z2231,Z3716,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u84 Z1429 84),(R u55 Z2704 55),Z3922⟩,⟨Z513,(R u98 Z1732 98),(R (R Z3092 u59 59) u64 64),Z4021⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R (R Z2034 u39 39) u56 56),Z3493,(R Z4116 u107 107)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2298 u47 47),Z3760,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1479,Z2787,Z3941⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 Z1812 34),(R (R Z3199 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨(R u84 Z952 84),(R (R Z2116 u107 107) u109 109),Z3578,(R Z4138 u112 112)⟩,⟨Z1248,Z2354,Z3823,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1306 18),Z2594,Z3873⟩,⟨(R Z378 u16 16),Z1525,Z2946,(R Z3966 u79 79)⟩,⟨Z633,(R u34 Z1906 34),Z3335,Z4066⟩,⟨Z1065,Z2174,Z3637,Z1065⟩⟩,⟨⟨Z139,Z1398,(R u120 Z2678 120),(R Z3907 u107 107)⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),Z2991,(R Z3995 u107 107)⟩,⟨Z722,(R u111 (R u103 Z1986 103) 111),Z3449,Z4091⟩,⟨(R u55 Z1136 55),Z2236,Z3722,(R u55 Z1136 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1439,(R u55 Z2716 55),Z3926⟩,⟨Z519,Z1746,(R Z3097 u64 64),Z4026⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z2044 103),Z3505,(R Z4122 u107 107)⟩,⟨Z1190,Z2329,Z3765,Z1190⟩⟩,⟨⟨Z308,(R (R Z1496 u95 95) u125 125),(R u63 (R u55 Z2821 55) 63),Z3946⟩,⟨(R Z590 u16 16),(R u98 Z1826 98),Z3221,Z4047⟩,⟨Z962,(R u34 Z2126 34),Z3591,Z4143⟩,⟨Z1260,(R (R Z2378 u109 109) u112 112),Z3835,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1363 u31 31) u59 59),(R u55 Z2606 55),Z3879⟩,⟨(R u1 Z408 1),Z1542,(R (R Z2960 u123 123) u125 125),(R (R Z3971 u79 79) u109 109)⟩,⟨Z652,(R u34 Z1917 34),Z3357,Z4071⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2196 u47 47) u59 59),Z3644,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z172,Z1406,(R u84 Z2682 84),Z3912⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1689 65) 98),Z3003,Z4007⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u111 (R u103 Z1993 103) 111),Z3462,Z4097⟩,⟨(R u55 Z1148 55),Z2265,Z3737,(R u55 Z1148 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1452,(R (R Z2747 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨Z525,(R u103 Z1778 103),(R (R Z3118 u123 123) u128 128),Z4032⟩,⟨Z934,Z2070,Z3540,(R Z4127 u109 109)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2333,Z3793,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨Z329,Z1501,(R u120 Z2901 120),(R Z3951 u109 109)⟩,⟨(R u80 Z604 80),(R u98 Z1837 98),(R (R Z3226 u125 125) u128 128),Z4051⟩,⟨(R u84 (R u82 Z999 82) 84),(R u34 Z2134 34),Z3602,Z4153⟩,⟨Z1280,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3842,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),(R (R Z2537 u81 81) u114 114),Z3859⟩,⟨(R u103 Z342 103),Z1509,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3958⟩,⟨Z620,Z1872,Z3321,Z4057⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u98 Z2151 98),Z3617,Z4160⟩⟩,⟨⟨(R u65 Z115 65),Z1381,Z2630,Z3898⟩,⟨(R u1 Z420 1),(R (R Z1628 u31 31) u64 64),Z2968,(R Z3978 u79 79)⟩,⟨(R Z695 u16 16),(R u98 Z1938 98),Z3412,Z4078⟩,⟨(R u18 Z1088 18),Z2228,Z3697,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z199 1),Z1426,Z2700,Z3918⟩,⟨Z498,(R u34 Z1719 34),(R (R Z3017 u90 90) u114 114),Z4018⟩,⟨(R u80 Z820 80),Z2011,Z3488,Z4102⟩,⟨(R Z1176 u95 95),Z2283,Z3756,(R Z1176 u95 95)⟩⟩,⟨⟨Z262,(R (R Z1471 u31 31) u61 61),(R Z2776 u56 56),Z3938⟩,⟨Z546,(R u34 Z1802 34),Z3177,Z4037⟩,⟨(R u84 Z949 84),Z2088,Z3572,(R Z4133 u112 112)⟩,⟨(R u120 Z1228 120),Z2343,Z3816,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1302 18),(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z363,Z1516,(R (R Z2934 u59 59) u61 61),(R Z3963 u79 79)⟩,⟨Z630,(R u103 Z1894 103),Z3327,Z4063⟩,⟨Z1046,(R u98 Z2161 98),Z3632,Z4167⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3903⟩,⟨(R u1 Z426 1),(R u80 Z1646 80),Z2978,Z3983⟩,⟨(R u80 Z710 80),(R u98 Z1948 98),Z3437,(R Z4084 u109 109)⟩,⟨Z1129,Z2232,Z3718,Z1129⟩⟩,⟨⟨(R u1 Z207 1),Z1430,Z2706,Z3923⟩,⟨Z516,(R u98 Z1735 98),(R (R Z3093 u59 59) u64 64),(R Z4023 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u120 (R u103 Z2040 103) 120),Z3495,(R Z4118 u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3762,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1481,(R u120 Z2793 120),Z3943⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1813 34),(R (R Z3200 u61 61) u64 64),Z4042⟩,⟨(R u84 Z953 84),(R u34 Z2119 34),Z3579,(R Z4139 u112 112)⟩,⟨Z1251,Z2374,Z3824,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1308 18),(R u55 Z2595 55),Z3874⟩,⟨(R Z379 u16 16),Z1529,Z2947,(R Z3967 u79 79)⟩,⟨Z634,(R u34 Z1910 34),Z3337,(R Z4068 u107 107)⟩,⟨Z1069,(R (R Z2191 u47 47) u59 59),Z3639,Z1069⟩⟩,⟨⟨Z159,Z1400,(R u120 Z2679 120),(R Z3908 u109 109)⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),Z2992,(R Z3997 u109 109)⟩,⟨(R (R Z745 u16 16) u31 31),(R u103 Z1988 103),Z3452,Z4092⟩,⟨(R u55 Z1139 55),Z2240,Z3724,(R u55 Z1139 55)⟩⟩,⟨⟨(R u65 Z227 65),(R u84 Z1440 84),(R Z2725 u61 61),Z3927⟩,⟨Z521,Z1754,Z3111,Z4028⟩,⟨(R u18 Z894 18),(R u120 (R u103 Z2047 103) 120),Z3521,(R Z4123 u107 107)⟩,⟨Z1196,Z2330,Z3767,Z1196⟩⟩,⟨⟨Z314,(R (R Z1497 u95 95) u125 125),(R u63 (R u55 Z2824 55) 63),Z3947⟩,⟨(R Z591 u16 16),(R u98 Z1827 98),Z3223,Z4048⟩,⟨Z963,(R u34 Z2128 34),Z3594,Z4147⟩,⟨Z1273,(R (R Z2379 u109 109) u112 112),Z3837,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1364 u31 31) u59 59),(R u55 Z2613 55),Z3881⟩,⟨(R u1 Z411 1),(R (R Z1551 u86 86) u90 90),(R (R Z2961 u123 123) u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1918 34),Z3384,Z4073⟩,⟨(R u18 Z1077 18),Z2223,Z3651,(R u18 Z1077 18)⟩⟩,⟨⟨(R u84 Z175 84),Z1407,(R u120 Z2690 120),Z3913⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1692 65) 98),(R Z3012 u114 114),Z4011⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u111 (R u103 Z1995 103) 111),Z3463,Z4098⟩,⟨(R Z1150 u31 31),Z2269,Z3739,(R Z1150 u31 31)⟩⟩,⟨⟨(R u65 Z237 65),Z1453,(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨Z529,(R u103 Z1791 103),(R (R Z3119 u123 123) u128 128),Z4033⟩,⟨Z935,Z2076,Z3543,(R Z4128 u109 109)⟩,⟨(R u120 Z1217 120),Z2335,Z3794,(R u120 Z1217 120)⟩⟩,⟨⟨(R u103 Z330 103),Z1502,(R u120 Z2904 120),(R Z3952 u112 112)⟩,⟨(R u80 Z610 80),(R u98 Z1839 98),(R (R Z3227 u125 125) u128 128),Z4052⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u34 Z2135 34),Z3613,Z4155⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3848,(R (R Z1282 u81 81) u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
