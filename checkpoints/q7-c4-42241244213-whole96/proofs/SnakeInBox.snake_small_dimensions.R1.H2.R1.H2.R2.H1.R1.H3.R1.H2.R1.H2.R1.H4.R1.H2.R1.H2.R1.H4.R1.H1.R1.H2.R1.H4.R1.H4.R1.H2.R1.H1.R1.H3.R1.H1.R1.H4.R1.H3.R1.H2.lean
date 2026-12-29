import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 12685107373) (lf 3490077) (lf 17314234378)) (node (lf 7969822190145161576596) (lf 6241787981) (lf 3441023) (lf 7969822190145161576596)) (node (lf 1482921) (lf 118761685926086) (lf 1687630) (lf 1482921)) (node (lf 32439284424723) (lf 1612345848116297766) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 3154370577) (lf 1515681) (lf 3522875) (lf 3154370577)) (node (lf 120409073885339) (lf 13960339654) (lf 86871619387416) (lf 120409073885339)) (node (lf 3825541159) (lf 1794139) (lf 3825541159) (lf 3825541159)) (node (lf 12148170901) (lf 129207851638955) (lf 12148170901) (lf 12148170901))) (node (node (lf 3422773267) (lf 14430052551) (lf 3359067) (lf 3422773267)) (node (lf 8117414157133615890572) (lf 12470512451469814947858) (lf 119857237147676) (lf 8117414157133615890572)) (node (lf 102266259734699) (lf 761933) (lf 102266259734699) (lf 102266259734699)) (node (lf 100617260679318) (lf 134156727894194) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10671562903) (lf 15638012041) (lf 3482023) (lf 10671562903)) (node (lf 2214846481) (lf 16443416787) (lf 1425454) (lf 2214846481)) (node (lf 97318524510375) (lf 1585318752055656528) (lf 97318524510375) (lf 97318524510375)) (node (lf 11584834534455804051482) (lf 3162371) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 1630359) (lf 851282596235411612) (lf 3178789) (lf 1630359)) (node (lf 50029725442067) (lf 15906480331) (lf 83572547584016) (lf 50029725442067)) (node (lf 30239724216359) (lf 1777753) (lf 1785946) (lf 30239724216359)) (node (lf 102816619602099) (lf 127558852821190) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 5301854219) (lf 178126521466952) (lf 3178821) (lf 5301854219)) (node (lf 119859250954395) (lf 5436465225) (lf 113259898847256) (lf 119859250954395)) (node (lf 15637815465) (lf 12765570287405265141786) (lf 15637815465) (lf 15637815465)) (node (lf 9002857885867424759956) (lf 129207784521898) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 99516339658901) (lf 15503909063) (lf 3375457) (lf 99516339658901)) (node (lf 2080595991) (lf 133605361361107) (lf 95668115193886) (lf 2080595991)) (node (lf 4094042157) (lf 121510666338508) (lf 4094042157) (lf 4094042157)) (node (lf 31339772715033) (lf 958579) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 14429659287) (lf 50033081278475) (lf 3375481) (lf 14429659287)) (node (lf 88521357631641) (lf 14564368533) (lf 119858981978166) (lf 88521357631641)) (node (lf 11812593830) (lf 1585317652275527712) (lf 11812593830) (lf 11812593830)) (node (lf 102816351084699) (lf 3260675) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 10268844169) (lf 4228309039) (lf 3522863) (lf 10268844169)) (node (lf 50029859659795) (lf 14027432077) (lf 100065222246416) (lf 50029859659795)) (node (lf 11745435815) (lf 5973401625) (lf 11745435815) (lf 11745435815)) (node (lf 102266796671155) (lf 1908841) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 114910844690577) (lf 14228750536) (lf 3342663) (lf 114910844690577)) (node (lf 121506840682651) (lf 114912791199944) (lf 128653061865496) (lf 121506840682651)) (node (lf 58827831877675) (lf 120410617757850) (lf 58827831877675) (lf 58827831877675)) (node (lf 11437260579666835947542) (lf 15906472108) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 1237015) (lf 5973352521) (lf 3539297) (lf 1237015)) (node (lf 87971601793174) (lf 133055538430163) (lf 117658348077086) (lf 87971601793174)) (node (lf 15906218155) (lf 778327) (lf 15906218155) (lf 15906218155)) (node (lf 12416639145) (lf 206715971371064) (lf 12416639145) (lf 12416639145))) (node (node (lf 118209782210711) (lf 129206509478091) (lf 3219847) (lf 118209782210711)) (node (lf 10805829785) (lf 48934106587159) (lf 117660227125306) (lf 10805829785)) (node (lf 11879702697) (lf 194621209362531) (lf 11879702697) (lf 11879702697)) (node (lf 102816283967642) (lf 3482023) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 352267) (lf 1548473) (lf 3522871) (lf 352267)) (node (lf 85231410240267290920763402) (lf 5436465227) (lf 119856431841296) (lf 85231410240267290920763402)) (node (lf 12282355879) (lf 729113) (lf 12282355879) (lf 12282355879)) (node (lf 4094107701) (lf 1925227) (lf 4094107701) (lf 4094107701))) (node (node (lf 936845490254913672) (lf 1468229558850879559) (lf 3277139) (lf 936845490254913672)) (node (lf 103914386137229) (lf 50033618214931) (lf 100066027552796) (lf 103914386137229)) (node (lf 10994736874783114616842) (lf 761947) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 101717107957911) (lf 1666395641519685682) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 47832447000599) (lf 15638012103) (lf 3457383) (lf 47832447000599)) (node (lf 1318945) (lf 6241820693) (lf 1294366) (lf 1318945)) (node (lf 15906349229) (lf 6376087631) (lf 15906349229) (lf 15906349229)) (node (lf 12416524441) (lf 208914994659388) (lf 12416524441) (lf 12416524441))) (node (node (lf 84628054252200188107210760) (lf 128656686547147) (lf 3506557) (lf 84628054252200188107210760)) (node (lf 10805813393) (lf 12617996332616565440534) (lf 117661569302606) (lf 10805813393)) (node (lf 11879653521) (lf 16242229475) (lf 11879653521) (lf 11879653521)) (node (lf 4094124061) (lf 3375385) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1237129) (lf 12685107357) (lf 3359007) (lf 1237129)) (node (lf 1269787) (lf 5436448781) (lf 3473791) (lf 1269787)) (node (lf 1482925) (lf 118761685926038) (lf 133054732320846) (lf 1482925)) (node (lf 63225878470707) (lf 1612345298024710182) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 5301854225) (lf 1450145) (lf 3277119) (lf 5301854225)) (node (lf 120409073901723) (lf 13893189830) (lf 95667712540696) (lf 120409073901723)) (node (lf 7046897705) (lf 12765570287955625001034) (lf 7046897705) (lf 7046897705)) (node (lf 16443154611) (lf 129758144512202) (lf 16443154611) (lf 16443154611))) (node (node (lf 5570256915) (lf 127008023109831) (lf 3391835) (lf 5570256915)) (node (lf 1302559) (lf 12470512453668838203410) (lf 126454307012636) (lf 1302559)) (node (lf 128654538801323) (lf 761885) (lf 128654538801323) (lf 128654538801323)) (node (lf 1515577) (lf 134156727763122) (lf 1515577) (lf 1515577))) (node (node (lf 100615985504407) (lf 1663051) (lf 3391859) (lf 100615985504407)) (node (lf 2214830105) (lf 14295916693) (lf 102266795671606) (lf 2214830105)) (node (lf 96768768688294) (lf 1585318752055656480) (lf 96768768688294) (lf 96768768688294)) (node (lf 11584834534455803985946) (lf 3187075) (lf 11584834534455803985946) (lf 11584834534455803985946)))) (node (node (node (lf 1630375) (lf 4228341815) (lf 3309861) (lf 1630375)) (node (lf 50029725442059) (lf 13758980237) (lf 85771570872336) (lf 50029725442059)) (node (lf 56628540153895) (lf 5973401685) (lf 1884262) (lf 56628540153895)) (node (lf 133602945179827) (lf 127558852821158) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 5301985311) (lf 1679561) (lf 3293509) (lf 5301985311)) (node (lf 119859250970779) (lf 5436465169) (lf 117657945423896) (lf 119859250970779)) (node (lf 15637749897) (lf 120960977617098) (lf 15637749897) (lf 15637749897)) (node (lf 1499191) (lf 7315742797) (lf 1499191) (lf 1499191))) (node (node (lf 117108525703317) (lf 5436416071) (lf 3440993) (lf 117108525703317)) (node (lf 86441664369572614550798358) (lf 133605361377491) (lf 100066161770526) (lf 86441664369572614550798358)) (node (lf 11879686315) (lf 121510666338460) (lf 11879686315) (lf 11879686315)) (node (lf 3825655849) (lf 16443408564) (lf 3825655849) (lf 3825655849))) (node (node (lf 118209782161559) (lf 12175256455500821782538) (lf 3424633) (lf 118209782161559)) (node (lf 88521357631633) (lf 16443482325) (lf 126456051843126) (lf 88521357631633)) (node (lf 11745444006) (lf 1859683) (lf 11745444006) (lf 11745444006)) (node (lf 103366643826858) (lf 3293443) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 92919001391241) (lf 4228309023) (lf 3309875) (lf 92919001391241)) (node (lf 32437673615371) (lf 15906611405) (lf 102264245534736) (lf 32437673615371)) (node (lf 127005338443943) (lf 5973401625) (lf 127005338443943) (lf 127005338443943)) (node (lf 133053122248883) (lf 7047274569) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 792721505079361672) (lf 1630279) (lf 3244363) (lf 792721505079361672)) (node (lf 121506572230805) (lf 1728595) (lf 1245208) (lf 121506572230805)) (node (lf 32438747488267) (lf 1810525) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437260579666835849238) (lf 1990771) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 17044108140563) (lf 5436416009) (lf 3309923) (lf 17044108140563)) (node (lf 10738720922) (lf 5973385299) (lf 119857371365406) (lf 10738720922)) (node (lf 12685025453) (lf 778319) (lf 12685025453) (lf 12685025453)) (node (lf 12416639129) (lf 206715166064696) (lf 12416639129) (lf 12416639129))) (node (node (lf 14429905047) (lf 129207314784459) (lf 3375485) (lf 14429905047)) (node (lf 10805829777) (lf 12617996333166656897094) (lf 119859250413626) (lf 10805829777)) (node (lf 97318524493969) (lf 194621209395299) (lf 97318524493969) (lf 97318524493969)) (node (lf 1548349) (lf 3514795) (lf 1548349) (lf 1548349)))) (node (node (node (lf 95118293082253) (lf 1548465) (lf 3359035) (lf 95118293082253)) (node (lf 85232590957988797898440714) (lf 5436465223) (lf 126453501706256) (lf 85232590957988797898440714)) (node (lf 127005875364007) (lf 119311441764505) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852204085) (lf 59930564976683) (lf 7852204085) (lf 7852204085))) (node (node (lf 7674638256168252833928) (lf 118211393167559) (lf 3359063) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 63227757748243) (lf 102265050841116) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 6241869853) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352135846) (lf 1666395090623021106) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 30238650327059) (lf 14564335817) (lf 3391851) (lf 30238650327059)) (node (lf 18144022470681) (lf 7852433429) (lf 100067235512366) (lf 18144022470681)) (node (lf 1433647) (lf 6376087583) (lf 1433647) (lf 1433647)) (node (lf 833265998702641304) (lf 208914457788476) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 119307280490633) (lf 128657491853515) (lf 3359103) (lf 119307280490633)) (node (lf 10805780625) (lf 119311441748167) (lf 119860592590926) (lf 10805780625)) (node (lf 1466419) (lf 16242262243) (lf 1466419) (lf 1466419)) (node (lf 4094074909) (lf 3490073) (lf 4094074909) (lf 4094074909))))) (node (node (node (node (lf 1630345) (lf 12685058205) (lf 3490079) (lf 1630345)) (node (lf 32437673631771) (lf 14027432139) (lf 3506559) (lf 32437673631771)) (node (lf 12081004712) (lf 118761685827734) (lf 1753174) (lf 12081004712)) (node (lf 63225610002451) (lf 128108608643271) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 5301985297) (lf 103366442483872) (lf 3350935) (lf 5301985297)) (node (lf 102265185861787) (lf 1712209) (lf 100065759117336) (lf 102265185861787)) (node (lf 11879653543) (lf 12765570287955625000986) (lf 11879653543) (lf 11879653543)) (node (lf 12685090997) (lf 129758144512170) (lf 12685090997) (lf 12685090997))) (node (node (lf 1220629) (lf 14430101703) (lf 3490139) (lf 1220629)) (node (lf 2214846491) (lf 120410953392339) (lf 128653330300956) (lf 2214846491)) (node (lf 128655344107691) (lf 121510733455517) (lf 128655344107691) (lf 128655344107691)) (node (lf 31339772813337) (lf 133605831098546) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 118208171548823) (lf 50033081294923) (lf 3424627) (lf 118208171548823)) (node (lf 2214830097) (lf 14832836821) (lf 113261912113206) (lf 2214830097)) (node (lf 96768768688294) (lf 1585318752055590944) (lf 96768768688294) (lf 96768768688294)) (node (lf 11584834533905444192282) (lf 3195139) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 108862792450184) (lf 4228341807) (lf 3211559) (lf 108862792450184)) (node (lf 50031738724379) (lf 14832771277) (lf 86871082516496) (lf 50031738724379)) (node (lf 56628540203047) (lf 5973401673) (lf 1917034) (lf 56628540203047)) (node (lf 133603213615283) (lf 127558852591782) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 5436088337) (lf 1745097) (lf 3342661) (lf 5436088337)) (node (lf 85837127663781805736280084) (lf 114912858316945) (lf 119856968712216) (lf 85837127663781805736280084)) (node (lf 1400875) (lf 120960977617050) (lf 1400875) (lf 1400875)) (node (lf 31339772796951) (lf 7315742765) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 116560313385109) (lf 5973286983) (lf 3490145) (lf 116560313385109)) (node (lf 88521357615255) (lf 119861130461395) (lf 102265185058846) (lf 88521357615255)) (node (lf 12684992683) (lf 121510666272924) (lf 12684992683) (lf 12684992683)) (node (lf 3825655833) (lf 7047159865) (lf 3825655833) (lf 3825655833))) (node (node (lf 12282224791) (lf 12175328513094859710474) (lf 3449251) (lf 12282224791)) (node (lf 10805829789) (lf 14832803989) (lf 1490998) (lf 10805829789)) (node (lf 1450033) (lf 63229100089443) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 3326211) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 106507) (lf 4228243487) (lf 3359031) (lf 106507)) (node (lf 50029859659787) (lf 14832738445) (lf 113259361976336) (lf 50029859659787)) (node (lf 12282306727) (lf 729173) (lf 12282306727) (lf 12282306727)) (node (lf 133053390684339) (lf 7047274537) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 936836693155217544) (lf 56630687948871) (lf 3342667) (lf 936836693155217544)) (node (lf 103914386186381) (lf 63228026200147) (lf 86871887822876) (lf 103914386186381)) (node (lf 58827831894059) (lf 6241869909) (lf 58827831894059) (lf 58827831894059)) (node (lf 11437260579116744491030) (lf 63228563054643) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 30238650343447) (lf 14027399367) (lf 3342691) (lf 30238650343447)) (node (lf 10738720918) (lf 6241820755) (lf 126454441230366) (lf 10738720918)) (node (lf 15906250925) (lf 778271) (lf 15906250925) (lf 15906250925)) (node (lf 101717107875993) (lf 208914994790492) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1253401) (lf 129207314800843) (lf 3391869) (lf 1253401)) (node (lf 88521223381137) (lf 12617996333166656897046) (lf 128655343566906) (lf 88521223381137)) (node (lf 11879702673) (lf 133606435250403) (lf 11879702673) (lf 11879702673)) (node (lf 4094124085) (lf 3547567) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 112710479126669) (lf 1548449) (lf 3391803) (lf 112710479126669)) (node (lf 102815008792731) (lf 114363102478534) (lf 1179664) (lf 102815008792731)) (node (lf 15503581351) (lf 119311441666201) (lf 15503581351) (lf 15503581351)) (node (lf 12416622771) (lf 1630362445917470762) (lf 12416622771) (lf 12416622771))) (node (node (lf 1543675923) (lf 127007486189767) (lf 3424599) (lf 1543675923)) (node (lf 8117414157133615939732) (lf 63228026183699) (lf 113260167282716) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 6241869853) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135830) (lf 133605898215603) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 47832446984211) (lf 15638077641) (lf 3457387) (lf 47832446984211)) (node (lf 2214846493) (lf 14564368595) (lf 102266258800686) (lf 2214846493)) (node (lf 3154468903) (lf 6376054815) (lf 3154468903) (lf 3154468903)) (node (lf 1531963) (lf 778303) (lf 1531963) (lf 1531963))) (node (node (lf 6789122479188201341064) (lf 1679437) (lf 3383707) (lf 6789122479188201341064)) (node (lf 160532187676712) (lf 119311441649815) (lf 126457662455886) (lf 160532187676712)) (node (lf 32439284441139) (lf 1892455) (lf 32439284441139) (lf 32439284441139)) (node (lf 4094009373) (lf 3522841) (lf 4094009373) (lf 4094009373))))) (node (node (node (node (lf 1368215) (lf 12684992669) (lf 3522847) (lf 1368215)) (node (lf 50029859676187) (lf 14832738507) (lf 3539327) (lf 50029859676187)) (node (lf 1368103) (lf 118211594469526) (lf 126458467762266) (lf 1368103)) (node (lf 11289920815357093109778) (lf 127008828350631) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 3154370571) (lf 630857) (lf 3547567) (lf 3154370571)) (node (lf 119857371906203) (lf 5436465229) (lf 102264782405656) (lf 119857371906203)) (node (lf 15637749927) (lf 12765570287955624935450) (lf 15637749927) (lf 15637749927)) (node (lf 16443187381) (lf 129758144315562) (lf 16443187381) (lf 16443187381))) (node (node (lf 29139004497941) (lf 15503843527) (lf 3318163) (lf 29139004497941)) (node (lf 2214846487) (lf 133605092925651) (lf 1277980) (lf 2214846487)) (node (lf 4094009387) (lf 121510733389981) (lf 4094009387) (lf 4094009387)) (node (lf 3825655861) (lf 2007157) (lf 3825655861) (lf 3825655861))) (node (node (lf 12282175639) (lf 58829979639883) (lf 3252619) (lf 12282175639)) (node (lf 2214797329) (lf 16443449557) (lf 117659958689846) (lf 2214797329)) (node (lf 11812593834) (lf 1585318751787155488) (lf 11812593834) (lf 11812593834)) (node (lf 103916399583387) (lf 3227907) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 22541666230281) (lf 4228341791) (lf 3309867) (lf 22541666230281)) (node (lf 32437673615379) (lf 15906513101) (lf 95667175669776) (lf 32437673615379)) (node (lf 1324114368627277863) (lf 729175) (lf 1982578) (lf 1324114368627277863)) (node (lf 133603213631667) (lf 127008761233574) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 114910844559501) (lf 1745101) (lf 3211591) (lf 114910844559501)) (node (lf 85837127663781805736280076) (lf 114912858284177) (lf 126454038577176) (lf 85837127663781805736280076)) (node (lf 32438747504683) (lf 120960977551514) (lf 32438747504683) (lf 32438747504683)) (node (lf 11437260579666835947558) (lf 130307900154029) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 116560313417877) (lf 7047028807) (lf 3514795) (lf 116560313417877)) (node (lf 87971601793174) (lf 133055269994707) (lf 113260301500446) (lf 87971601793174)) (node (lf 11611234445) (lf 778331) (lf 11611234445) (lf 11611234445)) (node (lf 12416639157) (lf 206715971502168) (lf 12416639157) (lf 12416639157))) (node (node (lf 14429708439) (lf 120410416455883) (lf 3187075) (lf 14429708439)) (node (lf 88521357598865) (lf 1761367) (lf 113262180548666) (lf 88521357598865)) (node (lf 11879702701) (lf 194620672491619) (lf 11879702701) (lf 11879702701)) (node (lf 103366643761306) (lf 3449251) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 221195) (lf 11732412989545260630046) (lf 3424567) (lf 221195)) (node (lf 50031738740763) (lf 1695823) (lf 117657408552976) (lf 50031738740763)) (node (lf 15503532199) (lf 729161) (lf 15503532199) (lf 15503532199)) (node (lf 3825639475) (lf 15638003880) (lf 3825639475) (lf 3825639475))) (node (node (lf 936845490254913676) (lf 1468220762757857351) (lf 3162451) (lf 936845490254913676)) (node (lf 121506572230797) (lf 63228026216531) (lf 95667980976156) (lf 121506572230797)) (node (lf 58827831861259) (lf 6241869901) (lf 58827831861259) (lf 58827831861259)) (node (lf 101717107957927) (lf 1666395641519816754) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 47830836387863) (lf 14564270279) (lf 3424615) (lf 47830836387863)) (node (lf 10671571094) (lf 7852433491) (lf 128653464518686) (lf 10671571094)) (node (lf 12684992653) (lf 6376087639) (lf 12684992653) (lf 12684992653)) (node (lf 12416622745) (lf 208914994790460) (lf 12416622745) (lf 12416622745))) (node (node (lf 84628054252200188107210772) (lf 119860593524939) (lf 3416479) (lf 84628054252200188107210772)) (node (lf 10805813401) (lf 12617996333166656798742) (lf 1523770) (lf 10805813401)) (node (lf 11879686289) (lf 15705358563) (lf 11879686289) (lf 11879686289)) (node (lf 4094124077) (lf 3383707) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 112161730035853) (lf 1515697) (lf 3506491) (lf 112161730035853)) (node (lf 120407194837147) (lf 13960339658) (lf 85772107743256) (lf 120407194837147)) (node (lf 15503646887) (lf 119311240331416) (lf 15503646887) (lf 15503646887)) (node (lf 12685058227) (lf 1630361895557480490) (lf 12685058227) (lf 12685058227))) (node (node (lf 1812111379) (lf 127008023060679) (lf 3490135) (lf 1812111379)) (node (lf 8117414157133615939724) (lf 12470404365078758055954) (lf 117658213859356) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 761941) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352037526) (lf 134156727894226) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 47832447049751) (lf 15638143177) (lf 3285391) (lf 47832447049751)) (node (lf 2214846489) (lf 14832804051) (lf 119858445107246) (lf 2214846489)) (node (lf 11142112670088899674150) (lf 6241853473) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11584834534455804051498) (lf 25636356158) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 7969714099905612644488) (lf 7315497035) (lf 3408255) (lf 7969714099905612644488)) (node (lf 1417385) (lf 118211661586583) (lf 128656685744206) (lf 1417385)) (node (lf 63225610018867) (lf 1612345848116297798) (lf 63225610018867) (lf 63225610018867)) (node (lf 12685107381) (lf 3244315) (lf 12685107381) (lf 12685107381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8c2288c2cb0601 0xa9414f425b84b6 0xa8c12a829e8a27 0x100e23e84028a2b) (w 0x12ca28bc319095d 0xab414f45198632 0x1476236846a8a37 0x8c228fc3750711)) (q (w 0x11b42254521863a 0x100c224446b88d6 0xfdc23d83de8a47 0x149623e846887ef) (w 0x11ee224847d08f5 0x14a61b3852787be 0x102a20dc47d0835 0x8a407e842b088e))) (q (q (w 0xf441fb84688857 0xfc61f884588a57 0x149420a44598706 0x149613a832a882b) (w 0xe5a296c2ff0545 0x914151452f824e 0x14ce165832a8a63 0xa8412dc28504b5)) (q (w 0xab415782308a6b 0x101e1fa84068a6f 0x57a29cc13f02d5 0xa94150453b821a) (w 0x142419d84c68a7b 0x150624283de8a7f 0xa822a1c40507e6 0xabc15045458466)))) (q (q (q (w 0x151e03080d4855f 0xa8a2a4c0690609 0x4741c645358a6a 0x153603880d68a97) (w 0x3520d3c1a70795 0x75c082454f8442 0x154e03280d48aa3 0x105a2aac44f0899)) (q (w 0x11f422043ef87de 0x107a220c449082f 0x11dc20e455787e6 0x155e2ab84448ab3) (w 0x1542240c48107bd 0xc6c290455b83b2 0x10f6236843c8a43 0x104221dc47d0875))) (q (q (w 0x10ec224441187ea 0x11d623b847488fb 0x8a21f9c3f30809 0x4fc1d344058852) (w 0x157603880d4874f 0x110a2afc11b02d1 0x8ec150444388ee 0x132410784dc8477)) (q (w 0x85410684cc89bb 0x46c1c644dd89ba 0x13e0d0804e8ac3 0x7aa242c44f0909) (w 0xec22b1c1ff0312 0x91c150428f851e 0x3fc08181da8acb 0x1196236846483b7))))) (q (q (q (q (w 0x3422b3c2450541 0x141a068c06501d2 0xda2074c4e9021a 0x11a41e9436988d6) (w 0x15a605180d287a7 0x10242b5c46f07c1 0xf422b6c0fd0002 0x11dc231456f8632)) (q (w 0xf8c1f0800088c7 0xf8e07680d287c3 0x5122b8c0090541 0x28c19641458296) (w 0xfd61fa84208ae7 0xda4210c1cd0add 0x14406b43698632 0xf561a183d48adf))) (q (q (w 0x5aa2bac2750545 0x15e60838577825a 0x11722bdc13f02cd 0x54c0b3445d88c2) (w 0x4940b34153829a 0x116e23b845a824b 0x10da230c3f503bd 0xcc221bc42908de)) (q (w 0x11b422b446f84ea 0x11b612182a288af 0x1c2bec00b060d 0x160617282308aff) (w 0x8c22c1c245060d 0xc4c1e8458585be 0x42b584288627 0x6042b644298452)))) (q (q (q (w 0x63c0e0456b82fa 0x162610081ee8b0f 0xd2e1a5822f0699 0x15221a6c2cb0605) (w 0xbac1df45498a42 0x162e164832d05d7 0xcb22c6c52306c5 0x14aa2c7c331050e)) (q (w 0x149c1b145918792 0x1656221847e8b27 0xce42cbc3df0646 0x9a42144599869e) (w 0x28c0f6426584ca 0x25c10780ca8b37 0x167e12183068b3b 0x5aa2d0c339064d))) (q (q (w 0x11fc1ef4125824a 0xc94220836288ff 0xfb421284348b47 0x352136c00104da) (w 0x10d603080ef81de 0x34a2d2c18f0781 0x27c06945a7813a 0x16a61548366813f)) (q (w 0x33a2d5c31906c5 0x3c406745ad81e6 0xf7c242843e819f 0x16722d7c2f7090b) (w 0xd0c2c945438a86 0x4540ea81be8b63 0x16ce19c859283ab 0x1f2216c42d0451)))))) (q (q (q (q (q (w 0x84c26d45b58022 0x120e24183de8b6f 0x16ba21fc44f087d 0x121a2d7c05f0426) (w 0x7961ef81e507ea 0x10622dcc0d901a5 0x6c42438419884e 0x2418145bb87be)) (q (w 0xa9414e45bd8602 0x35c07680a8853b 0x11e41ed40a981aa 0x11361b1844d089e) (w 0x6d223cc1f903c1 0x68c1e545bf8832 0x6f22e0c3bf078a 0x17022e1c1bb000e))) (q (q (w 0x11041b245c586ea 0xc1400581be8b8f 0x172e02f80ca8b93 0x1736225843d05e9) (w 0xe3a2e7c247071d 0x11fa297c3890a5e 0x78c20ec41d08ee 0x174604b832688ef)) (q (w 0x174e17b847d06c1 0xf7a195c2730655 0x11ac1e745d586b6 0x8a621b82288baf) (w 0x6c221bc44f0889 0x1b406a444580be 0x176e13b83a28bb3 0x782031c06301a9)))) (q (q (q (w 0x16dc264441d883a 0x16de17385bc8993 0xd92298c2750a61 0x11ee19c85d508f6) (w 0x16561ef85950649 0xc022eac20303d9 0xd6c2ce43018486 0x75603381d48b3b)) (q (w 0x172a2d0c34f0b41 0xd3c2d945cb8426 0x174e1a885d28b67 0x11ea1a7c34f0b45) (w 0xfac000447b86aa 0xfb61f6800087d7 0x21f2c3e50001 0xfa400043e787ce))) (q (q (w 0xfa620480fc8003 0x85a07ec40b01f9 0x121c1ef42178846 0xfee22783fa87bf) (w 0xff2200c44f0801 0x11c41f243fd884e 0xf9e23383e687cb 0xfaa000c45f0001)) (q (w 0x10941f643eb888e 0x10261ae85ca87db 0x11e2205c35d0b5d 0x5340a14423811a) (w 0x104a212c1f103da 0x20c069441387d6 0xbae16f82ea884f 0xb861e082e10789))))) (q (q (q (q (w 0x352223c11f037d 0xacc196444f80de 0xc1a22fc2f50106 0xfcc06544678492) (w 0xaf413244718a82 0xaf60a883b084cb 0x121e1d184798752 0xbda2d1c05905e9)) (q (w 0x121a2a2c43d0a8a 0xacc181448784ea 0x8a611482c08b5f 0xe8a160c2670b2d) (w 0xa2c01a459786ea 0x172e03984668517 0xd22eec2cb0b79 0x9641c545df852a))) (q (q (w 0x17341b14259871e 0x17860d385c28b9b 0x64a2f1c2490609 0x17960f881ef033e) (w 0x16ba2f3c23505e5 0x9e419745e980a2 0xd1c1a282308bd7 0xea414982bc868f)) (q (w 0x1bc2f142bd8746 0x17be03783048bdb 0x652293c52706c9 0x7060e081bf033a) (w 0x96a2f8c06d023e 0xebc0a0425b85ba 0x7aa1d7c3a30752 0xad413245f38326)))) (q (q (q (w 0x121415b85e684cb 0x63c09e81ea856b 0x121602a80ca827b 0x8c2223c067088d) (w 0x6c01945e7851a 0x17de0c785c28beb 0xa7a2fcc0c90649 0x89c11c45fb84ea)) (q (w 0x8e60a88140844f 0x17ea2d1c3110b45 0xe8c1d48151051e 0xa3e1e483d882a3) (w 0xe02235c46b06c5 0x144a085c3950216 0xe441c6439584ea 0x17f615285668a27))) (q (q (w 0x1612138c2710a35 0xb74168451b850e 0xe2412f852e85a3 0x175e2eb83668bff) (w 0x1132300c2b705e9 0x234192444d8686 0x18161ba852e8c07 0x4fc0b4811d06ed)) (q (w 0x182603780d68c0f 0x5a2305c3190b65 0x5d40b4460d800e 0xa8c156827a8c1f) (w 0xc1416e8534855b 0x1bc308c583048a 0x185601584e48c27 0x185e047809307d9))))))) (q (q (q (q (q (q (w 0x7c230cc0a30661 0x7ba0f8c1ef033e 0xb741df461b8142 0x5140b542e785ce) (w 0xa1413d414582d2 0x18760c681ea84f7 0xea41d2828904ed 0x165c1ba84788c3f)) (q (w 0x165e089816488f3 0x188610081ff0209 0x12d2311c23d0461 0xb942de462581ca) (w 0xbee17d85348c4f 0x1362314c0070609 0x88c0b4462b86aa 0x18be11181668c5b))) (q (q (w 0x179a318c2d10609 0x954198832f05be 0x64212ac2a3053e 0x179e1e283bf0346) (w 0x9ee151827b0541 0x96e150825b0609 0xf121ebc3ad07ad 0x68c1e246338596)) (q (w 0x15b20d1c2cb077e 0x6441e24635828e 0x6fa0c8c2cb0346 0x1c31641a38236) (w 0xea411c83a28c6f 0xe8e121838e8473 0x18aa1c1c2330705 0xd44282463981aa)))) (q (q (q (w 0x18f611f82308c77 0x18ac31c806f0c75 0x18ac06686108c73 0x18ae31586090c72) (w 0x6ba1dcc4630771 0x96c2cf46398306 0xbea12dc24308da 0xd4c28042dd85ba)) (q (w 0x241c742fb8c56 0x18ae10e81ec88db 0xa8a31fc06d01ad 0xebc24346418012) (w 0x121e03681be875f 0x18ea321c2df059d 0x7d40ef42fb85f6 0xeda0fac20b02fa))) (q (q (w 0xa241d4463b86da 0xac2464289874a 0x8424a43a9804a 0x132a1d4c3a9099e) (w 0xbd224ac2150422 0x21425e464580be 0xd8a323c4ef099e 0x11841ef46498686)) (q (w 0xcec2e3832688c3 0x5bc08245c787ba 0x1322326c1710c97 0xb840d34495892a) (w 0xaac2e344c98782 0x11ac1e8464f84ce 0x54e0a981ee88d7 0x7aa328c375071d))))) (q (q (q (q (w 0x4ec0a941a5834a 0x6760ce81a482a7 0x5a20d2c2ab0a01 0xc6424f46538232) (w 0x195e18c84ac8cab 0x113a32cc45506e1 0x2c318465b81e6 0x163c13c46318afe)) (q (w 0xf241b4465d8662 0x126401284fa86d3 0x19861e485028cbf 0x1382331c3dd08d5) (w 0x199e27686658422 0xcc01c8291003d 0xa461ee85cc803f 0x123e24782110921))) (q (q (w 0x5a2248c5470965 0x4740b546698222 0x13b410984d88cd7 0x187a337c4910cdb) (w 0x1c06a461f827e 0x14e2339c5390ce3 0x19cc2864539800e 0x1140d446738cce)) (q (w 0x198c1fe83c700ee 0xcec1b181cd08a2 0x131c1ee831101c6 0x125c071864e808b) (w 0x142402284f9097e 0x1c13d816b03d2 0x354028806f0012 0x169c33784ed043e)))) (q (q (q (w 0xe6406980a30106 0x19340ff81750ce6 0x153c11240458cce 0x59c0b481e7000e) (w 0x11633380d3008a 0x19b20d4c3110ba5 0x4740b44045808a 0x5cc088816283cf)) (q (w 0x58e13383268223 0x134a0b9c1350739 0x95c28f44978672 0xb841e5425f84be) (w 0x116424143c18782 0x5bc0b343cb86da 0x97612e839688b3 0x12aa105c20b09d9))) (q (q (w 0x13e22a7c30f0632 0x6fa2d3c4a90622 0x3c403145d38232 0x172603585c880c7) (w 0x193e10382050209 0x198e094812702d1 0x14fa06dc0db0909 0x412242c333065a)) (q (w 0xc7a337c17702f2 0x1742339c2e90092 0xd74322435b86b6 0xd5e1ab860086bb) (w 0x168a15ac3590569 0xd64160435186a2 0x168e199832c8583 0x113212ac27504a9)))))) (q (q (q (q (q (w 0xaac25e43dd87ba 0x73c082444d8916 0x9641cb45d183a2 0x194c10546018716) (w 0x1762106c20d09c2 0x82c0ee84dd0446 0x46424344dd841a 0x19161e483b6890f)) (q (w 0xec228ac2750a29 0x193233ac3a50512 0xe7a243c487039e 0x121c105467784ce) (w 0x83c26c84dd041a 0x40c0a185628417 0x83e03581bc841b 0x412243c18f0991))) (q (q (w 0xf2428744c98312 0x19e600582a089bb 0x13221dfc2cb077d 0xda33dc17702f2) (w 0x13240de4037854a 0x160233ec007022a 0x95e181830704ae 0x55633a81550749)) (q (w 0x165a2c0c2b30b45 0x6c22cbc13f02e2 0x8ec11845a38306 0x13f408684e48477) (w 0x82c10884e289fb 0x16162c285bc8cff 0x12ae02f80550955 0x1a0607280e30911)))) (q (q (q (w 0x139a31cc20b0c71 0x12ae25584a500ae 0xb2c2c782570659 0x57c00c863484af) (w 0x139e0e1822482bf 0x49220ec20b0839 0x86c0b34635827e 0x6fa10dc13f03d6)) (q (w 0x6040da467d8cfa 0x1a160aa81668d07 0x3f6090819b01f9 0x2f405d801d0691) (w 0x1a2610a84d88d0f 0x6de0f581b702c9 0xfda345c4870bed 0x4fc342468d85f6))) (q (q (w 0x1a4607985d88d1f 0x1a4e1a0833f0859 0x173a2d4c3170b51 0x198c3004695823a) (w 0x10c11446978716 0x1a6e0f982248d33 0x1a5a1cec45d0739 0xa942b24697823a)) (q (w 0x54613a81508d3b 0x192a10dc18f0435 0x86c1bc857b0b2e 0x1a3c31780450ac6) (w 0x2741f1421b827e 0xf7607183dc8ac7 0xf822cbc1190375 0x2c13d464b8126))))) (q (q (q (q (w 0xb32350c16b0d3f 0xc9a170c3c505c2 0x10a21cdc3db0736 0x5416d803d04a2) (w 0xd8c1b283d90506 0x11cc05780ad0196 0x106c20083f30aaa 0x2141a181e1083e)) (q (w 0x561aa820b03f2 0x13e201ec33b0c05 0x4240d740ad8056 0x3240da40af8396) (w 0xfa4047864a835f 0x7d40d781f70212 0xfd420c81e503be 0xf820fac20b07be))) (q (q (w 0xc5c1b0425180b6 0x82c09a84608507 0xc5e01383ea85b7 0xe7a19dc4ab09a1) (w 0xd561b6847f08b6 0x61a1ecc20b07ed 0xffc04d41878826 0x1040c3409b87ce)) (q (w 0x61e010849c8083 0x13ea0d2c1a50939 0xd8c1b383390556 0x100630a84ca87b7) (w 0x1282209c02b0a01 0x106e17784ab00b2 0x11c421b82f10649 0x1362178c5930a82)))) (q (q (q (w 0xce424c441f8056 0x131c043850888c3 0xbc604b82f089f3 0x1336277802b0999) (w 0x1072301c09709c5 0xffc04c441d8306 0xa0a04cc04307ce 0x99419242838552)) (q (w 0xbb403f4265864e 0x6340f6407f85ca 0x18560a5810487ff 0x192e27d802b09a5) (w 0x1a8e06e80e10915 0x123220fc41f0a01 0x1382312c6a30c4a 0x3c433fc0450cfe))) (q (q (w 0x61c26c46a3892a 0x37c06e849e8d4b 0x128407184b48d4f 0x8d428546a78d4e) (w 0x1aae18c84a88d53 0xc6424446ad8056 0xd8c1b286ab0556 0x127c073848a8d5f)) (q (w 0xc6425346818d02 0x1ace1a184bc8d63 0x1aca35ac343098d 0xce435746b78056) (w 0x1aee0bb81048d73 0xd8a35ec02b09f5 0x39c25046bf8a32 0x37c24446c181c2)))))))) (q (q (q (q (q (q (q (w 0x12b2246c6c1091a 0x118407386c38672 0x12cc07184c68d8b 0x2fc176804c8d8f) (w 0x16342ce42ed8176 0x5dc112458d8672 0x10f422f46c981f2 0x117e02b848108e2)) (q (w 0x17d22a2c5450901 0xa942a246cb82ee 0x163427d45458a52 0xccc22f458d89de) (w 0x117e18880df0b26 0x117a366c2010279 0x16cc35e445f8d12 0x117c2a2831101be))) (q (q (w 0x15c18880df0d12 0xcc41de82bc80af 0x15f40df445f865e 0x15f616580730a8b) (w 0x172a35ec0570a0a 0xb9c2e045cb8596 0xefc2db85c085cf 0x69a1dfc5cb06ee)) (q (w 0x6c1d445b78b6e 0xc7c1a382e90182 0x95c18380a50482 0xf0c08281b9069a) (w 0x88410c82cb0b6e 0x1d435e81cf0a0a 0x15c056401b80ae 0x6e00d81d10afa)))) (q (q (q (w 0x14141658531077d 0x192a00dc0570036 0x101c174c4cd0b3a 0xefe29f86bf08a2) (w 0x112420b85f90c95 0x15f629f83bf0d7e 0x1ae4230865707b5 0x1aac2c643db8d5e)) (q (w 0x1b222c6c0510056 0x16761d48207840e 0xe41d443bf877e 0xac618f822f0562) (w 0x1d42be859d0209 0x1441df459d81be 0x16741598545020a 0x2b403a85c30316))) (q (q (w 0xefe06f80570036 0x1341d480ab0d0d 0x1d415982c70afa 0x37c02b801b015a) (w 0xefc10c8221039e 0x1412082b0809b 0xf0c0dc83070606 0x88410f804d0b6e)) (q (w 0x15c0568075077e 0x163408a81be809b 0x37c03a804d03a2 0x974150401b8036) (w 0x15c0398504809b 0x141403986108157 0x6e00d8057015b 0x45636685d10bed))))) (q (q (q (q (w 0x6e6039811f0b0d 0x83428283c106ee 0x56c00d818f022a 0x1d4356401b80ae) (w 0x8362c88502822b 0x14a2158c275075d 0x19e40e043af8bfa 0x37c1d78412877f)) (q (w 0xebe02b86890a0a 0xc24182800b0381 0x15c28280ab075e 0xac10640ab8036) (w 0x81c35b41c18386 0x4142948593034a 0x70406f85c30312 0x2b400d80ab0d12))) (q (q (w 0x3e4112401b80ae 0x5e424280ad8406 0x84150849d05fe 0x164c23882a50106) (w 0x19f40e880510a52 0x3fc0e885050826 0x15c06f86890036 0x90c182401b8156)) (q (w 0x1cc122830480af 0xc2403a854f022a 0xfdc1e9401b8036 0x6e00d84d880eb) (w 0x2ae09e8377090d 0x131a08ac01b0965 0x14a200ac4f7002a 0x89201bc689006e)))) (q (q (q (w 0x111c08a413d8412 0x82618785048383 0xc0c04082e3009d 0x1512027c06b041e) (w 0x38424e406b80d6 0x164c1a1848a8103 0x1724282420d8042 0x412171c309061e)) (q (w 0xf062e183af8316 0x131a1e9c20703aa 0x55c01b848581ba 0xf4c1e08177044a) (w 0xde08a818701f6 0x40407f81790279 0x141418780368203 0x5641d283bd00d6))) (q (q (w 0xf040bb8225029a 0x3ec1e981010b86 0x170a01bc187022a 0x5040aa406b832a) (w 0x1ac081819f044a 0x3ec01b83790b86 0x61c0e0815b022a 0x4541e98186806f)) (q (w 0x1a24171820c80d7 0x4f60358625022a 0x1ac2e1817b0029 0x131416d84ba802b) (w 0x8940f9801501ba 0x170c0bd83c102ee 0x1ac09e80fb0202 0x18ea00ac115006e)))))) (q (q (q (q (q (w 0x1ae287850d09ba 0x170c0bd81018a16 0xdc344847f08c6 0x1aa00ac0150382) (w 0xde285847f08c6 0x12ca00ac01509b1 0x5600d801503a6 0x89200dc6b50b25)) (q (w 0x892035c20301ee 0x624082867b0402 0x3ec0e9813d8b86 0x14a4152803882af) (w 0xc3c02785048073 0x4c03580390612 0x61c07d815702f2 0x1a2400a811503a6))) (q (q (w 0x4f2027c0810073 0x13c0ea801501b2 0x136408a81d30072 0xe61a1844c802b) (w 0x692027c06d077d 0x12fa040c2a50542 0x108a08ac49f0622 0xf632b803d0aae)) (q (w 0x176209ec6810035 0x15120abc01501da 0x55c09e415980e2 0xacc0bd803c827b) (w 0x1c40ac81bd069a 0xc2432a86b10a9e 0xf60ab8015027a 0xf409ec20b09ed)))) (q (q (q (w 0xa9402781a4807b 0x12ca027c01506ce 0x153c027849d01ce 0x112400a80ed0aba) (w 0x6a01ec03d07ee 0x4f401e86810a32 0x164a00dc0150d22 0x18c00d403d8d8e)) (q (w 0x542ec8221002a 0x13e0d5841a8037 0x78a031c20b03c1 0x82c0ef41578416) (w 0x626105821682b3 0x16a206dc21301b5 0x82c0f2419586a6 0x7061058476833f))) (q (q (w 0x154a0d7c215035d 0x82c2d141d381e2 0x2be10880ae83ab 0x11120efc3530505) (w 0xd640b141e18426 0x78e1ac826482c7 0x63c0de80cd0c55 0x18fc00a40cd8442)) (q (w 0xb7c11785ea83cb 0x143a106c65d059e 0x153c284834f056e 0x20c07880d90a0a) (w 0x794051853f019a 0x176400a80ed0036 0x28c31840cd802a 0x1c40df854d00e2))))) (q (q (q (q (w 0x33400d80150442 0x54066807101aa 0x80408f80aa83cb 0x63c2c381bd0ba2) (w 0x6c066807103ca 0x39c2534015802a 0x80c30d401b8926 0x2ae18784f080e3)) (q (w 0x8da066c0230a01 0x185c1c0824f0862 0x13dc1b683cb0046 0x143c286850b093a) (w 0x39e238848108ae 0x47e0f9812d02b1 0x6ea00ac01509c1 0x4640b781710992))) (q (q (w 0x542e980150c1a 0x56609d81048233 0x87c0e88219036e 0x46600a8119039e) (w 0x122201bc13d006d 0x14a40dbc0df0d82 0x13dc2a780810416 0x1b426c80670012)) (q (w 0x19e08c801502ea 0x6fc0b08675006d 0xde408c801502de 0x14a2033c17b00ce) (w 0x127411980e10102 0x150421f830f05ee 0x73c03684d8839f 0x19c0de8051027a)))) (q (q (q (w 0x46400a81750a0a 0x58403981be80cf 0xde40bd803702aa 0x19d409e80e6806f) (w 0x13640db810702c2 0x6f410781bb00a2 0x19c177855d006e 0x5bc111811906f2)) (q (w 0xeba01bc01502ea 0x542cb817102de 0xde00a8653006e 0x2041c884dd0bad) (w 0x24246854f0ac2 0x4642f8844700e6 0x68c326818b02ea 0x5408d81bb0abe))) (q (q (w 0x194c00a4037806e 0x173201bc037043e 0xcc419782b30666 0x1b607a80ba80cf) (w 0x133a039c2630539 0x134c24b84d702c6 0x13e027833a8177 0xaf2073c41503a9)) (q (w 0x3d617585c10a36 0x1da08cc63d0a21 0x9142f74047808e 0x133c16084d68237) (w 0x25c192415589a6 0x8b41a4416185f6 0xa641ad416f8456 0xc9404183e28317))))))) (q (q (q (q (q (q (w 0x11fc22185bd0566 0x58426c82fb0416 0xd2c19985bd0566 0xbec105847f0886) (w 0x12a406f86be8347 0x14220dbc2fb099e 0x62c26c41a38346 0xd8423f84430a02)) (q (w 0xbec10585410aaa 0xc2418f81d30a12 0x68c172833302de 0x68e12085488317) (w 0xb042aa85ab0961 0x17820ddc2fb0a82 0x5620c7c5a5031e 0xbec2934159831a))) (q (q (w 0x58c00b8098837b 0xd9422484170646 0x26617d82670556 0x5660f7815903d9) (w 0x55405d83150d31 0xaa42c9847f0886 0x2ee17d81bd054e 0x3420dfc3150451)) (q (w 0x198c1cb40d1813a 0xbbc01580ba839f 0x9242a540bb8766 0x79608e838e83a3) (w 0xd41d442018492 0x8061b58200841f 0x92408e81cf0719 0x2ec01a848c839f)))) (q (q (q (w 0x178c14680690006 0xe199816f0b0a 0x1a418382b30b29 0x2dc00182e5063e) (w 0x9240b780830162 0xe17d83330a02 0xc1c1728069063d 0xef429740358b7a)) (q (w 0x1384101800303da 0x62c27b81b9092a 0x158c0b78249006a 0xd2c0b781cf09ee) (w 0x1822001c5090316 0x76403540b7813a 0x6dc06c81ba80d7 0x634326806b05da))) (q (q (w 0xc9404181ed02b2 0x11fc1fb84430892 0x80c1bb868b0cda 0x6bc272406b85f6) (w 0x7b40bd802b09fa 0x110c1f783250106 0x554270847f0902 0x158c035818f0cda)) (q (w 0x13dc1a482950406 0xacc1a5818b0666 0xc1bb82eb0b82 0xac26f400385f6) (w 0xe001850880d7 0x189a05dc18b09ed 0xa1c1d3415585be 0x5541a4418f8526))))) (q (q (q (q (w 0x6de05d8003031e 0x69c00282fd00f9 0x16f41e18035063e 0x2c405983250566) (w 0x80c19981ed0106 0x83a058c2fb02aa 0xd418f800501ee 0x158c07a83bd0b7a)) (q (w 0x2c414a828d02aa 0x1254270847f0886 0x5541a482fb0ac6 0xd2c05d800302de) (w 0xbec0db8015036e 0xd240c7806a802b 0xd2c2b184d302aa 0x62c27984fb0006))) (q (q (w 0xc542154003802a 0xd617d8594802b 0x32a035c2fb08d5 0xbec17940b185f6) (w 0x2ee17d83668167 0xc9a065c2fb06c5 0xbec19240f585f6 0x5be17d832282ab)) (q (w 0xd820c5c2fb06c9 0xbec17b418f85f6 0x6de17d82f8834f 0xca20dcc2fb05e9) (w 0xbec2c941bb85f6 0x83e17d8590839f 0x14aa109c2fb0b75 0xbec1ef421585f6)))) (q (q (q (w 0x86617d8480842f 0x150210fc2fb08fd 0xbec241422185f6 0x67e17d819e8453) (w 0xf62116c2fb08e1 0xbec294423785f6 0x36e17d80da8483 0x7d2127c2fb0735)) (q (w 0xbec1aa41f585f6 0xa0e17d82f084cb 0x1afa0e0c2fb0381 0xbec20e428785f6) (w 0xa5617d86488527 0x1d214ec2fb07b5 0xbec2d8407585f6 0xf617d803c859f))) (q (q (w 0x150a01bc2fb006d 0xbec03342db85f6 0xb7e21f81a680cf 0x13e255804f0995) (w 0x1272171c02b09c1 0xcdc0c540cd819a 0x10c21442e5854e 0xfc214404385aa)) (q (w 0xfc05842d585b2 0x63a01fc05300ee 0x14e18782210aaa 0x69a16cc55b0449) (w 0xbc06042eb8466 0xbb609a819e805f 0xd2177c3c90625 0x6742f942f1856e)))))) (q (q (q (q (q (w 0xbce15b8154833b 0x32a17ac3b9043d 0x80c0f742f78672 0xbe609d845883df) (w 0x188a17dc45d0451 0x14dc14f82a104de 0xbf60a181ea84df 0x10b2189c3390379)) (q (w 0x2ea185c30b061a 0x11f41ab430d8622 0x6f218fc3110176 0xb7c11043238686) (w 0xfa2192c23505bf 0x8820fdc1fb03fa 0xbec1cf41fd887e 0x142404b84f685f7))) (q (q (w 0xdc10e8044864f 0xca62df8216843b 0xb0a0cfc183033d 0xb0e0d381b705a6) (w 0xba142c2850515 0x37c257402f8062 0xc44244403189aa 0x73c2c081b88517)) (q (w 0x402169c219087a 0xa0a19dc21908ca 0x1640d342838672 0x2c31643498622) (w 0x6ac31b80448697 0x6ac1a58044869f 0xd4e09f862e8697 0x35c051834b04f6)))) (q (q (q (w 0x4f40d58045069e 0x6ae332850109b2 0x6ac1a5c03709d9 0xd3e01b866c8357) (w 0xa820d5c1ab0186 0xc3c06543558a6e 0xd6e18780ba86b3 0x3ec0bc81d90449)) (q (w 0xd8e108853a86c3 0xba20d1c22b0345 0x82c16d422b8186 0x266011809885b7) (w 0x132174c4090a09 0x91c2a581e70252 0x4a61658466809b 0xd962f682490bfd))) (q (q (w 0x19da0fbc1f707ad 0x4520ddc1bb076a 0x73a08ac2410646 0x1b0a01cc2410072) (w 0xc8e05d818b0622 0x134a1b3c3b10bb5 0x13a21c7c4a10c16 0x13ba1cdc4ad00aa)) (q (w 0xe9626784fb012e 0xe9e14385550441 0x2ca1d4c33909f5 0x7405f40b3846a) (w 0xcbc3218330875f 0xed635485008763 0x12ba0d4c0590351 0x2cc0dc84eb00b2))))) (q (q (q (q (w 0x2ec15486928167 0x442fa43b98196 0xf0609a81c0877f 0x1a0a1e5c60309d1) (w 0x4841c0405d80ba 0xc6c18141218246 0x18a412c4123858e 0x8fe1ba823f04be)) (q (w 0xd8a12fc30f0481 0x94c16a42c7826a 0xb560ff83fe84a7 0x14a18dc1ff0c39) (w 0x7f40db43638672 0xb9e17385bc836f 0xe5a1c0c00708d9 0x33a095c2610256))) (q (q (w 0x33e041806580ca 0x123a0b7c44102dd 0xd3c0d580f3004a 0x98627080370cfe) (w 0x38c18880590521 0x4f410d82608523 0x2a603780a88437 0x1934342831b06f1)) (q (w 0x171a1cbc13f0af6 0x22e0d582690116 0xfa42b781c5008d 0xf840fd83dd075a) (w 0x14340b180830112 0x14fc10d81ab0116 0xff4190834f01da 0xbdc224841708a2)))) (q (q (q (w 0xdc09e804501b2 0x114079849c808f 0x7161a78037027a 0x714155804709d9) (w 0x11e18c80370356 0x26624580990989 0x6242b781c900f1 0x58c04180890002)) (q (w 0x56c28680c30356 0x3cc04c808b001e 0x105c22883fd0416 0x6ac155818b0892) (w 0xc841a780ed0a7e 0xc6401b804501b2 0x82c04c81c5008e 0x36410d82610356))) (q (q (w 0x114076853f01e6 0xc841a78037027a 0x4f402280f10966 0x454007c34f006e) (w 0x22607980d2808f 0x151a045c30f0529 0x2842ea409981e2 0x62614d824082c7)) (q (w 0xe441e682eb0719 0x7260048574838b 0x69e11a830f034d 0x12b20fdc1cd0365) (w 0x1944287421b801e 0xcd419b840484c3 0x8ee29b823a84d3 0x143a14dc13503e9))))))))) (q (q (q (q (q (q (q (q (w 0x16427642eb8c66 0xf1428743358966 0xe462bf816a866f 0x67c0c1815d0651) (w 0xb2c28743298422 0x6360c6850e8597 0x143a1e1c3c30a1d 0xecc1bd437586ea)) (q (w 0xef61de850e86f7 0x143a0c9c3b30325 0xecc1bc42c98592 0xf162c5850e86f3) (w 0x143a1e6c5c50a1d 0x181428743d38a3e 0x6460c8850e87af 0x17921ecc4790a1d))) (q (q (w 0x177428743db8766 0xf7e1d984dc87bb 0x143a1f1c5e70a1d 0x95c287434d869a) (w 0xb86170850e84af 0x4021fbc45f0a1d 0xc28741018766 0xff6299850e8007)) (q (w 0x143a0acc1590a1d 0xecc33041198232 0x8361d9820c87ff 0xb420cec3b30339) (w 0xecc19d42d18766 0xec61d983b08677 0x143a11fc23f0a1d 0xc6c28742d585aa)))) (q (q (q (w 0x4a6094850e8637 0x143a091c1230a1d 0x55428442e785ce 0x5561438449082e) (w 0x15fa0ddc2670375 0x2c05185ef05a2 0xacc29f81548017 0x59c0f4800b066e)) (q (w 0x2dc0e980d90106 0x28c06a811d06ee 0x354111806f0c12 0x1bc06a862d00de) (w 0x2e03780d506a6 0x55a05bc00f09d1 0x23419e81f9049e 0x8a41b6839c811b))) (q (q (w 0x7e60c182ec82ab 0xd5a071c0e3059d 0x2e4019424f83fa 0xbc102866e8173) (w 0x8160bd83c2805f 0xca2168c3750d1d 0x81219ec0c7018a 0x6840c94205878e)) (q (w 0x2da05ec1ed017a 0x73410741a18422 0x83c0d682f486a7 0x12b415b824f0792) (w 0x47423641ad894a 0x35429c80d506f6 0x8920f3c1e70446 0x13820cec037033a))))) (q (q (q (q (w 0x7f40dc41e783ce 0x5be0b7818a83fb 0xa5c0d5830f03f9 0x83e28282b300a2) (w 0xa8c152826302dd 0x12620b7c0090ae2 0x125c0b742b781c2 0x1a4107416f89a6)) (q (w 0x6ac32b824085eb 0xa5c0d5847b052e 0xbd40b78567054a 0x16620b7c2b3041e) (w 0x37c256439d84c6 0xa5c0d5839d09a6 0xbfc0b782f50546 0xbfc2ba82b3041e))) (q (q (w 0x14b4107416f841e 0xe7635284e085eb 0x116c2868577073d 0xc64258439f843e) (w 0xecc1b685168767 0x1a4246839f0176 0xdec1d1868d0892 0xa8415282970356)) (q (w 0x1c13182ff073a 0x83c165816f05ea 0x83c16282ff06aa 0xbd617f827a858b) (w 0x58624981610931 0x83c162816f05e9 0x6ac2a781fc82df 0x14141598051052e)))) (q (q (q (w 0x5bc030816f00de 0x6b41a984ec80c3 0x1640fd416f8342 0x1dc12980788343) (w 0x18402b40778502 0x96411840578602 0x6b6122853480f3 0x7ee1ba82d10321)) (q (w 0x4120fec2cd0799 0x4fc31a815303e2 0x94e2278504841f 0x1412021c0430371) (w 0x6e611982430816 0x8fe124823f07ad 0x966282805104b5 0xf3a039c07301e9))) (q (q (w 0x9361c9837f049a 0x163c0f382d104f1 0xed415980a30c32 0x11c1a483510a12) (w 0x3b428281a50966 0x2c06c80f301e2 0x13b433380450422 0xa5c1a7820b09ee)) (q (w 0x84425240478356 0x6aa108c6a30946 0xd0c1b44025804a 0x84401284db096e) (w 0xa5c0d280ed01b2 0x19fc079848f0356 0xd3a012c037092a 0x113a108c0250016)))))) (q (q (q (q (q (w 0x84427b425b81b2 0xa5c106420b8416 0xd3c09e80a30356 0xd3c051820f0416) (w 0x1422012c025027a 0x2dc10d8059063e 0x3cc07881a5004a 0x141409e804501b2)) (q (w 0x6ac14b820b069e 0x14fc0d44025806e 0x166a05bc0b70436 0x28c32e821d077a) (w 0xe3411980b70353 0x69407680f10716 0x141407981ab052e 0x11401282d10016))) (q (q (w 0x1a5a105c11d006e 0x6a40f2420d870a 0xa5c168820b041a 0x11a012c0250356) (w 0x9419184490876 0xa5c0d280f101b2 0x141402280f30356 0x1972012c0370016)) (q (w 0xa4428382b30146 0x130c257800f0686 0x6ac14b823509d6 0x141402280ed01e2) (w 0x3e01280370016 0x6ac05d847d0165 0x28c32e82b30a9e 0x3c406c800f016e)))) (q (q (q (w 0x6ac14b81a501da 0x2c282804501e6 0x941cb8025006e 0xdc33380370cda) (w 0xaac145400f827a 0x9600781150072 0x902022c00f04bd 0x9441344047801e)) (q (w 0x9040e782a90052 0x3c2d940b3801e 0x1ec337803a816f 0x78c001403b8ce6) (w 0xec03680c10106 0x3742638203003a 0x63c152843509b2 0xc24284833903be))) (q (q (w 0x364290831d052e 0x136406884c6803b 0x7424e80e101ca 0x88421b8555016e) (w 0x7600783090a12 0x1a401dc6110a01 0x127406884d90046 0x1ee06e84d880db)) (q (w 0x37c03540c1898e 0x1ae1998309039a 0xb7a068c0df09b1 0x3f208ac00f0312) (w 0x17c0f081b507d6 0xf7c1e840fd801e 0xdb4286413d8412 0x59408f82248313))))) (q (q (q (q (w 0xf7c0e283ce823f 0x73a0b2c5050412 0x1b1c06541a9801e 0x4340d041ab8a7e) (w 0x3c10a41c5801e 0x100c22482f6839f 0x2c20f0c00f0162 0x3c0d840b1801e)) (q (w 0x6ce00781b28363 0x84a0dac00f0369 0x3c34641e3801e 0x82e007821683cb) (w 0x87a106c00f0431 0x3c110420f801e 0x84e00782288423 0x8b210ac00f0581))) (q (q (w 0x3c15a4217801e 0x6f600781bc8433 0x9920afc00f02bd 0x3c03a421b801e) (w 0x87600782ce80eb 0xd201ec00f0079 0x3c1784035801e 0x14e0078052843f)) (q (w 0xc9201fc00f007d 0x3c17d4221801e 0x8b600782d28453 0xa0a11ac00f05bd) (w 0x3c01c4241801e 0x97e007833a8073 0x172132c00f074d 0x3c1c7405d801e)))) (q (q (q (w 0xa0e007836284f3 0x6da071c00f01c5 0x3c18941b7801e 0x55600781548517) (w 0x682148c00f06a5 0x3c12741a1801e 0x13e429f8034801f 0xa342ef424f8a12)) (q (w 0x127407d828507fa 0x14041ee85210046 0xb2c18380050b06 0xf741848294800b) (w 0x12cc06d84030892 0x1601b84ed000a 0x2c420184490529 0x304184800500a2))) (q (q (w 0x20c26380a707ba 0x14640f040058186 0x1a4053c4b301be 0x16bc01a40db80a2) (w 0xce43088501003a 0x15405341e18a12 0x142406d81e10966 0xdc27680050142)) (q (w 0x14640d540058106 0x28c10885550ac6 0x13640e9800509b2 0x6b42804005800a) (w 0x760348123003a 0x80c07b83af00d9 0x9141598003049e 0x8c400e83050606))))))) (q (q (q (q (q (q (w 0x19403484d90246 0x78a001c0050346 0x29c27c85d502f6 0x12cc28481cd00aa) (w 0x136200ec03709da 0xc002801d0c12 0x10640bd81b08007 0x32c1e384510786)) (q (w 0x136406881cd00d6 0x1a403783330966 0x95c196830900a2 0x1400182cb07ba) (w 0x78a001c03709da 0x2a2002c1cf040a 0xa940de401d8016 0x1ae01483ec80cb))) (q (q (w 0x26a036c2cb0659 0x1da01fc017007e 0x2c406580bb012a 0x37c1fd83f30aaa) (w 0x734254407780aa 0x127407084d8812b 0xacc1a385248137 0x2ee20c820a814f)) (q (w 0x87a06dc083033d 0x31c062835706be 0x12cc1da834881bf 0x101418a81a88357) (w 0x2cc18a8404835b 0x342059c02904a2 0x183c27040d184b6 0xdc19e84ec8363)))) (q (q (q (w 0xdc0ed8206839f 0x78602684e083a7 0x15b2068c0d10965 0x15aa102c12f0266) (w 0x18c0e0812f0266 0x1332031c20b07ea 0x2e403e41c18652 0xd8400981d900d2)) (q (w 0x4e06c80d102f2 0x4c1df855101a1 0x193c06880d9044a 0x1a42da40b98026) (w 0x36435d81d70092 0x4e06880b90026 0x131a05cc2b3066d 0x26c26c80dd0026))) (q (q (w 0x38423081608027 0x13840b8866882c3 0x3442a9801283af 0x3ac227401381b2) (w 0xc1416e830681a3 0x159412382ac81d7 0x81e03080d483b3 0xd610b85e90069)) (q (w 0xd62118c23304f5 0xc3c0d442458666 0x96e30b8216849f 0x1382142c0830459) (w 0x24410b428d82d2 0xaae0c181b48553 0x1382156c2f909c1 0x54c270413b8276))))) (q (q (q (q (w 0xad634b84e082a7 0x92c00b82810085 0x8d410b81a9087e 0xf92021c0470422) (w 0x72c087840d0052 0x10640c181d5036a 0x17c15541d58416 0x92e18780b6846b)) (q (w 0x10a140c05f09d9 0x5ec05c4043861e 0xfb422a40b9836e 0x1382160c3730557) (w 0xa6407a42c582ce 0x65405940f5837a 0x8442aa82e509c6 0x3d619c80f48167))) (q (q (w 0xd640ef81bf0429 0xb9419c82f709ea 0x2aa048c0970122 0x14ba0dfc30900ae) (w 0x62a0efc1b9055e 0x103a0c5c2a70682 0xc2a09cc13907d6 0x85c22486170316)) (q (w 0xd7210ac11503ca 0xee214cc2b3061e 0x62c0ca842d062a 0xccc041806c854f) (w 0x85a157c1a9042e 0xb361878285850a 0x16c1f642cf80be 0xb3c28242d184b6)))) (q (q (q (w 0x10dc04b80f485a7 0x48c11d40f58422 0x126c02a8271095e 0x142a091c05109d6) (w 0xe541ad423b834e 0x2dc184803484e3 0x20c03340358672 0x31c11040678162)) (q (w 0x141418780130a0a 0x1cc02940c78026 0xaf615e832e80e7 0x23627f808d0979) (w 0xa9a16ec2f70a11 0x13ec0f2825b0892 0x1124048425b85b6 0x13bc11f81e5042e))) (q (q (w 0xb42048c25b09e6 0x79422482a70052 0x13ec1d28034847f 0x13ba12dc0c3047e) (w 0x24412d84f30166 0x85427d4091806e 0x454277421585b6 0x141402f82150156)) (q (w 0x3d427140918122 0x244055c4e909ca 0x23c0ea4091806e 0x85c11583a501eb) (w 0x75610883f30186 0x13ea10ac0970069 0x17c2828215047e 0x246048837d03aa)))))) (q (q (q (q (q (w 0xaa41f082690359 0x65417280290166 0x112404884f309de 0x2aa048c03703ca) (w 0xa9a048c091006e 0x16c0f2844900d6 0x85c01580f480d7 0xfb415340ab86fa)) (q (w 0x5a408381b5030a 0x8c270849302ea 0xac22483ef0052 0x1ac05581e5041a) (w 0xffc10083b68053 0x83423284ef0306 0xdbc09982aa80d7 0xffc14d81f5076e))) (q (q (w 0x2ae10684650306 0x16c282806b09c2 0xa4277837d00be 0x1034055810e80d7) (w 0x5c04781cb07ca 0x1ac10b81e3036a 0x13bc0c1820d07de 0x1412014c37d0052)) (q (w 0xa4028805f0252 0x7ec32e406b8122 0x452055c0370596 0x20c0558505061e) (w 0xa41718091042e 0xd1408c40ab80d6 0xabc036858f0612 0x191c16685050596)))) (q (q (q (w 0x2ac06182170106 0xd2c048802900d6 0xa8415280468053 0x15c121830900d7) (w 0x2ae02185048123 0x19a035c1b900d5 0x1a7402240678a46 0x3d604584b88167)) (q (w 0x2ce28280b30051 0x1d6083851300e9 0xa601480910165 0x4d411483ed0cb1) (w 0x9c418780668123 0x39c210406784ea 0x2ce25683c9039a 0x11d422185590119))) (q (q (w 0x8d408385ce811b 0x141410683ef06f6 0xdc01484ed0026 0x6fc00740e789ee) (w 0x81406d400f89e6 0xacc15d819b08de 0x8d41dd83b70212 0x8340f183ef08ca)) (q (w 0x15d206dc05f0306 0x36c27681bf0372 0xdac27680130a0a 0x138401480370562) (w 0x73c01440db81ce 0xdc276805f001e 0x36c01480130a0a 0x702007c04d09c2))))) (q (q (q (q (w 0x13b402f80c3018a 0xa40098505006e 0xdac322400f801e 0x41c08f81710c02) (w 0x11941fa81c3046a 0x83410581e307de 0x13b402f80d90306 0x13dc0098505006e)) (q (w 0x3e00784e10052 0xcc2fa80b505b1 0x73425940b58022 0x2d206dc54f000a) (w 0x159406d804b005e 0x9bc1648345065a 0x1414007805f01b2 0xdc01484ed0026))) (q (q (w 0x12e2428028805f 0xbc026818709c1 0x9fc185402f8096 0xdc415181730372) (w 0xfb4048845304c6 0xdf41768181062e 0x12e013820f08b6 0xf62026c097056d)) (q (w 0xae4131826d04fa 0x4c28281610b42 0x31402540b58732 0x13b400985050a1a) (w 0xdd418781de8097 0x8405a849881b7 0x12c062802701b6 0x13b42708211086e)))) (q (q (q (w 0xa40098505006e 0x12e0178297001e 0x6d411983870171 0x5d40b4810704f6) (w 0x20205ac20d07de 0x1264141830f0372 0x13b402f80e1016a 0xa40098505006e)) (q (w 0xbe017800f0096 0x12c01783750d29 0x3e2708413001e 0x6d40e18107023d) (w 0xfd410683ef03c6 0x5d404d402f8416 0x55c0e1869a8097 0x59c083812d0366))) (q (q (w 0xfbc02f80d902d2 0x141410583f5041a 0x20601b84ed0026 0xa4061804b018a) (w 0x78a007c4f7001e 0x60c14d40298386 0x12e286803709da 0xd2a05ac0e9035d)) (q (w 0x12c0c88505059e 0x3c01b837709c2 0x5b427381b28173 0x142c06dc2c7021a) (w 0xfbc06283c103e6 0x3641058411041a 0x9aa073c03709da 0x10bc04882c3044e)))))))) (q (q (q (q (q (q (q (w 0xf9406d84390866 0x6040f9800107ce 0xac17683c1004e 0x364276805f018a) (w 0x10fc1f784110172 0x1414108820d0416 0xddc01b83210322 0x1384025850d001e)) (q (w 0x90401a85048097 0x12c1e5809189d2 0xd428440b9806e 0xc9c204850501d3) (w 0x12c05c821107e6 0x13b402f80e68097 0x138402580130a0a 0x12e286800f006e))) (q (q (w 0xeec1db82d7057d 0x39e0c181008173 0x426007820d08ca 0xdc084819105a5) (w 0xc9c007834b06ee 0x2e41b6850a8213 0x67c09b80010872 0xdc19081910306)) (q (w 0x3a4282820d08ca 0x102410b850500b6 0xfcc28683770212 0x6007834b0422) (w 0x86a05cc00f0a15 0x3f4198813104c6 0xdb41dd83b70566 0x13b400985050306)))) (q (q (q (w 0x23c0498083006e 0x141414c83e2811f 0x10fc01b801309da 0xfbc232808f0422) (w 0x42868377041a 0x23e19380b9001e 0xfbc0cf85790469 0x5d424e40b9841a)) (q (w 0x23c040c0e10102 0xa9a000c04b0002 0xaf413a850105a2 0xde404980830002) (w 0x12e00782370892 0x23e01b84ed064e 0xccc1a381a304c9 0x10a049c06d098e))) (q (q (w 0xc9c049850500be 0x13b404780850106 0x51c09c4043806e 0xa4c0cf805b0032) (w 0x56c021821709da 0x6601b80010732 0xccc1fe83a10721 0xb2c1a683090352)) (q (w 0xa0428240858322 0x6410b8051010a 0x660008043006e 0xd4028861109f5) (w 0x17c282823f042e 0x24402182170032 0x6600c8043006e 0x10e01584fd0369))))) (q (q (q (q (w 0x18e40cc80af07d1 0x13f4013812f04a2 0x12c0158293033e 0x401b82b10086) (w 0x6410683ef09c2 0x10e0c1800f06f2 0x138401b80970169 0x60c007820d07de)) (q (w 0x66405782048097 0x67c02d815d0c72 0x10c02582170526 0x8341f784e10306) (w 0x95428040438032 0x12a2025c0830056 0xccc292832b0a42 0xd3416583090352))) (q (q (w 0x102402880550a0a 0xfcc025802b042e 0x4341c1404b8422 0xb04209812301d6) (w 0x14402d80270a0a 0xc9c01082170812 0xe6401b80430096 0x8441f984e10002)) (q (w 0x3c00c820d08ae 0x69c28040198696 0x17c108843f0a16 0xdc27680130a0a) (w 0x29405381b68043 0x95428a85750466 0x141402f80c30042 0x6401b84ed0026)))) (q (q (q (w 0x62010c001001e 0x5d40264043818a 0x73c27080b9005e 0x141402f80d90306) (w 0x64009802109da 0x8cc039402f806e 0x141c187840b0672 0x4c2828211086e)) (q (w 0x57a025c03709da 0x484031856b0292 0x6cc02e817d0582 0x9c025810d036a) (w 0x10c04084e10826 0xfbc22b8411005e 0x41cc820d0416 0x4c282805f001e))) (q (q (w 0x64010803709da 0x3e06480348003 0x13da00cc1970081 0x640d940018002) (w 0x2c400b810d036a 0x13ea00bc4070832 0x426c4019811a 0x9e33881448043)) (q (w 0x129c282853d0619 0x151c06a800900de 0x10621381f8805f 0xbe1088555005d) (w 0x1422021c53f00c9 0x72406a404b8496 0xbe020802e809b 0x81c1f140418a1a)))))) (q (q (q (q (q (w 0x138401b83770082 0x426c804d004e 0x9c01784e08083 0x16e0378128805f) (w 0x11a02ec5470a9d 0xbc02d805d0d3a 0x1364026850d0082 0x12c282402f8002)) (q (w 0x426c80a90083 0xbe01b84ed005e 0x14141ac809f0d69 0x8442aa8021089e) (w 0x8942a981da808f 0xa240a0814b029a 0xdc00e823904ee 0xbc023802106f2))) (q (q (w 0x142410c850a803b 0x15541ac83a9061e 0x11c00e85050422 0x41c0b2401d805e) (w 0x35402881e3036a 0x10fc20c8469089e 0x60c108820b03ca 0x7600e802109ee)) (q (w 0x1912026c30f05b9 0x39c27b405b8306 0x17600e820d08ca 0xdec000836509b1) (w 0x1aca02ec01d00ba 0x10aa031c359013e 0x6540c5833f03ee 0x4f40e581c707be)))) (q (q (q (w 0x13641ac804d00c6 0x427b805d0a0a 0x11a410885550a1a 0x7401781e508e6) (w 0x1760178500803b 0x69402880ef0669 0x84421f80450476 0x84017803704a6)) (q (w 0xe0406a404580ba 0x74022837500bb 0x3440d2401d8042 0x13bc27d80190516) (w 0x33c2d04019841e 0x142405b82670a32 0x155402685050032 0x410884d9086e))) (q (q (w 0x7401780470a1a 0x145a000c03709da 0x6a200cc30900ae 0x7608d83090d6a) (w 0x131c259854f01c5 0x8407680f1003a 0x1ad40de401d8002 0x3cc0d280ed005f)) (q (w 0x600e80010042 0x7601c80250b4d 0x12ca00cc0190a9d 0x5d42704025838a) (w 0x11609f84e08073 0x50a023c11d09c1 0x5ac270404d82b6 0x1960b884e080c7))))) (q (q (q (q (w 0x1382039c11309c1 0x181c2704081824a 0x23632684e0810b 0x1382047c11109c1) (w 0x19a427040918c3e 0x25e0ac84e08127 0x1382052c15b0849 0x56c17e40a783a2)) (q (w 0x2be33584e08153 0x1382058c6a109c1 0x2c27040b58d1e 0x9e01384e08017) (w 0xf8a05cc0130a09 0x6c09683a1033e 0x240d880630546 0x3540418547000e))) (q (q (w 0x36401b80d3040e 0x92003c0210002 0x2e410584190a8e 0x84003800101b2) (w 0x63c016849c800f 0x1c285401b8d8a 0x1441878220800f 0x140405c80d901aa)) (q (w 0x83421e81aa804b 0x94000402d8172 0x1e28580070042 0x406c8021004e) (w 0xf040f980da804b 0x34c06a808300a2 0x142c10584190822 0x1c286802509ee)))) (q (q (q (w 0x1e00080d90042 0x63a012c3110521 0x82013c54f0d8a 0x18e00080d9013e) (w 0x18c06c85470d8d 0xf2031c0210002 0x694029403d8a9e 0xdd419c80b280a7)) (q (w 0x35402e818f00a2 0x151c2a78565054a 0x84003801301b2 0x18c0f2844909ee) (w 0x6a04fc50d0002 0x3642a3854f03b2 0xe6401080070026 0x18c0f28449013e))) (q (q (w 0xdac02e401b8002 0x8400380d900b6 0x4106846509ee 0xacc0e68004800f) (w 0x153c259805906a2 0x2e4106843d086a 0x4c01340058026 0x1c00281a50a8e)) (q (w 0x794224802101b2 0xd2c00080630036 0x1611980748003 0x142a003c2750761) (w 0x141a4401b8312 0x82c20c81cd0342 0x6f2002c211087e 0xeb421540218a7e))))))) (q (q (q (q (q (q (w 0x1660ee8000804f 0x16e00083790169 0xc6c02ec0810209 0x16c0008045055a) (w 0x58c0bd810080b7 0x18e000820d08ca 0xeac1d6824d0029 0xf7c14a810b02fe)) (q (w 0x142c00d810102aa 0x143403184c709da 0xfc40f284690892 0x4b410684650426) (w 0x5403180c0802b 0x20431081ea802b 0x834232810102f6 0x1c400040638002))) (q (q (w 0xf5418a802680e3 0x65414a810b02fe 0x6c08083df0316 0x112427685010a16) (w 0x84c1f881e508e6 0x18a00dc20d08ca 0xb1200ac05b002a 0x6340004027811a)) (q (w 0x1d60ff800080c7 0x2022c0450001 0x28c00040818142 0x2860f48000813f) (w 0x204ec09d0001 0x7b400040a38406 0x30e09d80008167 0x2042c0850001)))) (q (q (q (w 0x24400040c58b12 0x33e0a980008123 0x2056c0ad0001 0x158c0004097812e) (w 0x296052800081a3 0x206ac5730001 0x7bc00040db8ad2 0x39e2ea800081c3)) (q (w 0x2054c0a90001 0xb5400040e987b6 0x3b618d800081d7 0x205ac0b50001) (w 0x7c400040ef82c6 0x3f60ce800081e7 0x205ec0bd0001 0x79c000400b8016))) (q (q (w 0x600180008203 0x5a001c059007d 0x33c02e401780b2 0x234049403f81e6) (w 0x20405180eb012e 0x3ac0eb810480b3 0x12d2046c0c300bb 0x141407a84090116)) (q (w 0x23404180a105d6 0x82c224840700b2 0x5402d837703ca 0x24e16582e68117) (w 0x54013c0ed004d 0x164060408b8116 0x5601b808b002a 0xa3a02cc69f0519))))) (q (q (q (q (w 0x11cc0f980a30a7e 0x5ec12f408b83ca 0x2d400a808b0166 0x3e414e408b86f2) (w 0x384263409781ee 0x4140328058816b 0x114061801501d6 0x23202cc03f0116)) (q (w 0x23c0d2408b8116 0x31429f8105037a 0x3cc02c801501c2 0x1ec05a40598116) (w 0x82202cc08b00b2 0x136428480b7006a 0xd602c8083002a 0x1364276800105d1))) (q (q (w 0x114118840a80f7 0x13b405c830f09b2 0x2c201ac015006a 0xd601a805b002a) (w 0x140412f81bb0a11 0x10dc02c80830a1a 0x54109845d0422 0x16e022812d006a)) (q (w 0x25c07e80390199 0x112400d84c70146 0x16c28684d903ca 0x5401a83790122) (w 0x82c203807a802b 0x5602c8083002a 0x142c26c80c70a01 0x5601b8035002a)))) (q (q (q (w 0x27c11680f10a9d 0x141406b80d300a2 0x16e400a800b013e 0x10200dc015013e) (w 0x5400d80358016 0x13b401284908037 0x6c00580d90a0a 0x23401f401b802a)) (q (w 0x6e00a801b013e 0x16e4012c015006a 0x151c01e4035802a 0x27429f800b0073) (w 0x9406c801b006a 0xa3200ac037002a 0x6e082807300ca 0x1141bd82b50029))) (q (q (w 0xfc061805d004b 0xfe0f08014806b 0x136410b80510019 0x11c05382490256) (w 0x3600a80350106 0x141404086b506b1 0xd400682110aaa 0x3600685050096)) (q (w 0x1262025c0810181 0x8c28681b10cee 0xb84023836b0a02 0x11740098015025a) (w 0x136402280a10426 0x3401a804b007e 0x2bc00a400d804a 0x30c00d400d801a)))))) (q (q (q (q (q (w 0x3a4013401b802a 0x404075401b8036 0x6e00680150036 0xe2011c06101ad) (w 0x21400582230a7e 0x27c04e80af056a 0xdc00680150036 0x142404385a08017)) (q (w 0x6f4152829f04c6 0x131c26c853f01ba 0x5440738211086e 0x64c052819306f2) (w 0x107c005400d8016 0x1412006c00d002b 0x6d4028805f0076 0x8341f7810d0056))) (q (q (w 0x2cc0bd84d90a16 0x13b4005800d00ea 0x1414308841e801b 0xfcc10b80510812) (w 0x2c00680830422 0x96200dc4d909da 0x82c20382170812 0x15c184806a804b)) (q (w 0x5401280c90156 0x6e27684d90036 0x6a012c02b0015 0x104c005401b806e) (w 0xae242801a804f 0x20400d8013000d 0x3fc12e8564806b 0xd41bd804d0712)))) (q (q (q (w 0x28c05e8347047a 0x2c015808100e2 0x9c01b801b01b2 0x340408484804f) (w 0x3600d8037004e 0x84421f80df0a11 0x136400d800d0172 0x64c081804c801b)) (q (w 0x3200dc0a501d2 0x5ba013c0d901a6 0x82015c5050a9e 0x6940174021834a) (w 0xbe006808901a2 0xbc04f809d0041 0x6f2010c00d0cb6 0x14fc0158435034a))) (q (q (w 0xbc04f809d0042 0x8601b800d0016 0x15c2017c00d0c26 0x34406b80070086) (w 0x6c0178021001a 0xbba003c0370016 0xbcc27484ad039a 0x112422584170a3a)) (q (w 0xdc282854f0196 0x27c04e80990a7e 0x3401780070106 0xaa00dc027000f) (w 0x39424c4021806e 0x10d405c821f0982 0x27429f80830042 0x1c00d8013013e))))) (q (q (q (q (w 0x1b2003c00b001a 0x95a006c3330102 0x36a00dc09f00de 0x3c1cd402181b2) (w 0x9e05d81c4801f 0xf4c130812704b9 0xae0038565048e 0x8741fc83f30005)) (q (w 0x84418c8077042e 0x12a404a805503ca 0x2c01b8401004a 0x64035400389b2) (w 0x12d2012c00306fa 0x38c0d484d1001a 0x942508279000a 0x1c001837d0032))) (q (q (w 0xa002c03709da 0xdc027850500ce 0x6405b8506801b 0x6400780168033) (w 0x1c00585310416 0x3e01b80050006 0x2c10580170031 0x13c0028003000e)) (q (w 0x36007800d006e 0x1414027854f0509 0x341bb80070126 0x12aa006c037000a) (w 0x3400c80170002 0xc003800b0416 0x1342001c037000a 0x128426a80270002)))) (q (q (q (w 0x14003800b0006 0x16b2000c03709da 0x14fc143400380a2 0x34400d81e50892) (w 0x8b2002c001000e 0x1414068801d0006 0x27c0118001013e 0x6a4199853f01aa)) (q (w 0x406880050a9e 0x9cc08b80788003 0x18c1fb8105078a 0x1c1ba80ef0102) (w 0xd9c11781fc8007 0x4c00383750006 0xdc276802d0002 0x4353848d03a6))) (q (q (w 0x5e401480ac8007 0x2a40bd8063020a 0x1c0058003000b 0xdc009804f09da) (w 0x1a9c24681d30146 0x9c25940038002 0x2e4005802b0062 0xc000803709da)) (q (w 0x1a9c05181d3000a 0x13b4003800b091a 0xdc0008013009e 0x4c29f803c8007) (w 0xc0108000800b 0x3440028000801b 0xca000c00d0006 0x4407d80c5029e)))))))))) (q (q (q (w 0x1362001c1770002 0x1c400f40058812 0xc082804d02f2 0x3ec003800b01d6) (w 0x12001c0010022 0x20c276820b080e 0x7a001c5050006 0x156c0828179015a)) (q (w 0x1600080fb0022 0x36a006c24f0a09 0x3e00a800101e2 0x5400bc4350001) (w 0x694145865e8033 0x66005800f0032 0x3c29f801700a5 0x5406880190172))) (q (w 0xddc034859e801f 0x1c16585310126 0x5e00780158002 0xb24004807f0a49) (w 0x17ec00885370aea 0x3c00080fb000e 0x5c01b80028013 0x1c0c10012))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,152),(1,120407127720081),(2,12081004689),(3,115),(4,15772377233),(5,46),(6,14362050592),(7,206),(9,1761313),(10,14698602703),(32,14631485472),(38,128654404575279),(49,12148170866),(56,14698234013),(64,14698127515),(76,1302681),(77,10604380193),(81,1548445),(84,1053945678844493871),(96,10604478497),(118,12148097138),(119,14698299549),(264,428),(290,193528878260256),(368,1017933376915914866),(432,103365435662481),(479,6494033124652764831889),(507,8670956114024571551858),(671,14631010397),(682,3514721),(685,12416549017),(776,14430101654),(778,98967926169768),(800,13893189783),(869,779210707002597512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x18c0268615077d 0x28c077807106c2 0x407d80070016 0x1842001c0090006) (w 0x26007800100d2 0x5e001853f001a 0x2a41d0864100f9 0x18c076804905c2)) (q (w 0x4436580050ab6 0x2400b80058146 0x3ec00780070016 0x304008c0030002) (w 0xc0088013000a 0x4003800b01f6 0xd0c0064003801e 0x160078015098e))) (q (q (w 0x14004c0090081 0x155412280be800b 0x2c0268211029e 0x20403880f70146) (w 0x400780150a0a 0x9d41fb400b800a 0x1c07780810016 0x160048005001e)) (q (w 0x26400280030135 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h48 h55 h56 h59 h60 h61 h62 h67 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u96 Z1528 96),Z3456,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z614,(R u34 Z1916 34),Z3883,Z614⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),(R (R Z4110 u56 56) u120 120),(R u82 Z907 82)⟩,⟨Z1247,(R (R Z2616 u55 55) u59 59),Z1247,Z1247⟩⟩,⟨⟨(R u7 Z308 7),(R u128 (R u96 Z1651 96) 128),Z3596,(R u7 Z308 7)⟩,⟨Z654,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3919,Z654⟩,⟨(R u18 Z972 18),Z2276,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1322 82),Z2745,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u67 Z1781 67),Z3733,(R u1 Z423 1)⟩,⟨Z723,(R Z2088 u33 33),Z3951,Z723⟩,⟨(R (R Z1070 u69 69) u81 81),(R u62 (R u48 Z2343 48) 62),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z543 67),(R u98 Z1841 98),Z3830,(R u67 Z543 67)⟩,⟨(R u48 Z786 48),(R u98 Z2151 98),(R (R Z4030 u56 56) u120 120),(R u48 Z786 48)⟩,⟨Z1156,(R (R u48 Z2456 48) u64 64),Z1156,Z1156⟩,⟨(R Z1470 u61 61),Z3317,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z1551 u126 126),Z3488,(R u67 (R u65 Z129 65) 67)⟩,⟨Z625,(R u98 Z1937 98),Z3895,Z625⟩,⟨Z922,Z2223,(R (R Z4129 u56 56) u120 120),Z922⟩,⟨Z1262,(R (R Z2641 u119 119) u123 123),Z1262,Z1262⟩⟩,⟨⟨(R u7 Z315 7),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3632,(R u7 Z315 7)⟩,⟨(R (R Z669 u69 69) u73 73),(R u48 Z2016 48),Z3928,(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z1009 82),(R Z2302 u61 61),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1337,(R (R Z2752 u119 119) u125 125),Z1337,Z1337⟩⟩,⟨⟨Z497,(R u67 Z1792 67),Z3758,Z497⟩,⟨(R u7 Z735 7),Z2096,Z3963,(R u7 Z735 7)⟩,⟨(R u18 Z1087 18),(R (R Z2376 u112 112) u126 126),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1402,(R u62 (R u60 Z2966 60) 62),Z1402,Z1402⟩⟩,⟨⟨(R u67 Z547 67),Z1867,Z3858,(R u67 Z547 67)⟩,⟨Z804,(R u98 Z2158 98),Z4040,Z804⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R u48 Z2461 48) u64 64),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1490,Z3323,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u63 Z1571 63),Z3543,(R u67 Z172 67)⟩,⟨Z631,(R u98 Z1944 98),Z3901,Z631⟩,⟨(R u67 Z949 67),(R u48 Z2230 48),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2647,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z399,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3651,Z399⟩,⟨Z701,(R (R Z2058 u112 112) u120 120),Z3935,Z701⟩,⟨Z1032,(R (R Z2328 u111 111) u125 125),Z1032,Z1032⟩,⟨(R Z1364 u59 59),(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z512,(R u34 Z1810 34),Z3764,Z512⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2115 u73 73) u97 97),Z3970,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u63 (R u48 Z2388 48) 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1425 96),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z557,Z1881,Z3868,Z557⟩,⟨(R u96 Z809 96),Z2174,Z4054,(R u96 Z809 96)⟩,⟨(R u96 Z1213 96),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3335,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u128 (R u96 Z1645 96) 128),Z3579,(R u7 (R u1 Z206 1) 7)⟩,⟨Z639,(R u7 Z1962 7),Z3908,Z639⟩,⟨(R u67 Z960 67),(R u60 (R u48 Z2242 48) 60),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u18 Z1299 18),Z2700,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1769 u3 3) u33 33),Z3703,(R Z404 u71 71)⟩,⟨Z714,Z2077,Z3944,Z714⟩,⟨(R Z1046 u17 17),(R u62 (R u48 Z2332 48) 62),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1370,(R (R Z2935 u59 59) u61 61),Z1370,Z1370⟩⟩,⟨⟨Z522,(R u98 Z1828 98),Z3789,Z522⟩,⟨Z777,(R u34 Z2135 34),(R (R Z3977 u56 56) u120 120),Z777⟩,⟨(R u82 Z1120 82),(R u63 Z2396 63),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u96 Z1437 96),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z590,(R (R Z1901 u69 69) u97 97),Z3878,Z590⟩,⟨(R u96 Z817 96),(R Z2196 u59 59),Z4103,(R u96 Z817 96)⟩,⟨(R u96 Z1225 96),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u62 Z1510 62),Z3432,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u96 Z1529 96),Z3460,(R u67 (R u65 Z116 65) 67)⟩,⟨Z618,(R u34 Z1918 34),Z3884,Z618⟩,⟨(R u82 Z910 82),(R (R Z2219 u111 111) u123 123),Z4111,(R u82 Z910 82)⟩,⟨Z1248,(R (R Z2620 u55 55) u59 59),Z1248,Z1248⟩⟩,⟨⟨(R u7 Z309 7),(R u128 (R u96 Z1652 96) 128),Z3610,(R u7 Z309 7)⟩,⟨Z660,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3922,Z660⟩,⟨(R u18 Z985 18),(R Z2297 u61 61),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1789,Z3735,(R u1 Z424 1)⟩,⟨Z724,(R Z2089 u33 33),Z3955,Z724⟩,⟨(R (R Z1072 u69 69) u81 81),(R u62 (R u48 Z2345 48) 62),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1394,(R (R Z2961 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨Z544,Z1852,Z3835,Z544⟩,⟨(R u48 Z790 48),(R u98 Z2152 98),Z4034,(R u48 Z790 48)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R u48 Z2458 48) u64 64),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨(R Z1471 u61 61),Z3318,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u63 Z1566 63),Z3495,(R u67 (R u65 Z130 65) 67)⟩,⟨Z627,(R u98 Z1938 98),Z3896,Z627⟩,⟨Z926,(R u48 Z2224 48),(R (R Z4154 u56 56) u120 120),Z926⟩,⟨Z1265,(R (R Z2642 u119 119) u123 123),Z1265,Z1265⟩⟩,⟨⟨(R u7 Z320 7),(R u98 Z1735 98),Z3639,(R u7 Z320 7)⟩,⟨(R (R Z670 u69 69) u73 73),(R u48 Z2020 48),Z3929,(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z1012 82),(R (R Z2323 u111 111) u125 125),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1341,(R u62 Z2761 62),Z1341,Z1341⟩⟩,⟨⟨Z498,(R u34 Z1800 34),Z3760,Z498⟩,⟨Z747,Z2102,Z3964,Z747⟩,⟨(R u82 Z1103 82),(R (R Z2378 u112 112) u126 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 Z1403 60),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨Z548,(R Z1874 u33 33),Z3860,Z548⟩,⟨Z805,(R u98 Z2160 98),Z4044,Z805⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2488,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3325,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z184,(R u63 Z1572 63),Z3560,Z184⟩,⟨Z632,(R u98 Z1948 98),Z3902,Z632⟩,⟨Z950,(R u60 Z2233 60),Z950,Z950⟩,⟨(R (R Z1285 u73 73) u81 81),(R u60 Z2655 60),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R Z400 u71 71),Z1746,Z3665,(R Z400 u71 71)⟩,⟨Z704,Z2064,(R (R Z3936 u56 56) u120 120),Z704⟩,⟨Z1037,Z2329,Z1037,Z1037⟩,⟨(R Z1366 u59 59),Z2912,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z513,(R u34 Z1812 34),Z3773,Z513⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z2119 34),Z3971,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u63 (R u48 Z2390 48) 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u96 Z1426 96),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u67 Z558 67),Z1886,Z3873,(R u67 Z558 67)⟩,⟨(R u96 Z811 96),(R Z2191 u59 59),Z4055,(R u96 Z811 96)⟩,⟨Z1214,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1214,Z1214⟩,⟨Z1500,Z3337,Z1500,Z1500⟩⟩⟩,⟨⟨⟨Z287,(R u128 (R u96 Z1647 96) 128),Z3589,Z287⟩,⟨Z643,(R u7 Z1965 7),Z3912,Z643⟩,⟨Z961,Z2253,Z961,Z961⟩,⟨(R u18 Z1303 18),Z2710,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z405,Z1777,Z3716,Z405⟩,⟨Z718,Z2080,Z3945,Z718⟩,⟨Z1051,(R u48 Z2333 48),Z1051,Z1051⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2938 u59 59) u61 61),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z524,(R u98 Z1836 98),Z3803,Z524⟩,⟨Z778,(R u34 Z2137 34),Z4017,Z778⟩,⟨Z1129,(R u63 Z2398 63),Z1129,Z1129⟩,⟨(R Z1444 u124 124),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨Z606,(R (R Z1903 u69 69) u97 97),Z3880,Z606⟩,⟨(R u96 Z820 96),Z2198,Z4104,(R u96 Z820 96)⟩,⟨Z1235,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1235,Z1235⟩,⟨(R u62 Z1519 62),Z3437,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u96 Z1538 96),Z3465,(R u67 (R u65 Z118 65) 67)⟩,⟨Z621,(R u98 Z1932 98),Z3885,Z621⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2221 u111 111) u123 123),(R (R Z4120 u56 56) u120 120),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1251,Z2623,Z1251,Z1251⟩⟩,⟨⟨(R u7 Z310 7),(R u96 (R Z1653 u95 95) 96),Z3613,(R u7 Z310 7)⟩,⟨(R (R Z665 u69 69) u73 73),Z2011,Z3923,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z997 82),(R Z2299 u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z459,(R u67 Z1790 67),Z3739,Z459⟩,⟨(R u7 Z726 7),Z2091,Z3956,(R u7 Z726 7)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2362,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1397,(R (R Z2964 u123 123) u125 125),Z1397,Z1397⟩⟩,⟨⟨Z545,Z1854,Z3837,Z545⟩,⟨(R u48 Z792 48),(R u98 Z2154 98),Z4038,(R u48 Z792 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R u48 Z2459 48) u64 64),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1473 u61 61),Z3319,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u71 71),(R u63 Z1568 63),Z3500,(R (R u67 Z139 67) u71 71)⟩,⟨Z628,(R u98 Z1942 98),Z3897,Z628⟩,⟨Z935,(R u48 Z2228 48),(R (R Z4158 u56 56) u120 120),Z935⟩,⟨Z1268,(R (R Z2645 u119 119) u123 123),Z1268,Z1268⟩⟩,⟨⟨(R u7 Z362 7),(R u98 Z1736 98),Z3641,(R u7 Z362 7)⟩,⟨Z694,Z2041,Z3930,Z694⟩,⟨Z1023,(R (R Z2325 u111 111) u125 125),Z1023,Z1023⟩,⟨Z1344,(R u62 Z2762 62),Z1344,Z1344⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u34 Z1801 34),Z3762,(R (R Z509 u66 66) u73 73)⟩,⟨Z751,(R (R Z2112 u73 73) u97 97),Z3965,Z751⟩,⟨(R u82 Z1107 82),(R (R Z2379 u112 112) u126 126),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u60 Z1404 60),(R u60 Z3091 60),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨(R u67 Z555 67),(R Z1875 u33 33),Z3861,(R u67 Z555 67)⟩,⟨(R u96 Z806 96),(R u98 Z2161 98),(R (R Z4046 u56 56) u120 120),(R u96 Z806 96)⟩,⟨Z1182,Z2499,Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),Z3327,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u63 Z1573 63),Z3572,(R u7 (R u1 Z195 1) 7)⟩,⟨Z633,(R u98 Z1949 98),Z3906,Z633⟩,⟨(R u67 Z951 67),(R u60 (R u48 Z2235 48) 60),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u60 Z2656 60),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R Z401 u71 71),Z1763,Z3670,(R Z401 u71 71)⟩,⟨Z705,Z2070,Z3940,Z705⟩,⟨Z1038,(R u48 Z2330 48),Z1038,Z1038⟩,⟨(R Z1367 u59 59),Z2932,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z518,(R u98 Z1826 98),Z3774,Z518⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z2122 34),Z3975,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u63 (R u48 Z2392 48) 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1428,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1428,Z1428⟩⟩,⟨⟨Z565,Z1892,Z3874,Z565⟩,⟨Z814,(R Z2193 u59 59),Z4060,Z814⟩,⟨(R u96 Z1216 96),Z2525,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u62 Z1507 62),Z3339,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨Z288,(R u128 (R u96 Z1648 96) 128),Z3591,Z288⟩,⟨Z647,(R (R Z2005 u111 111) u119 119),(R (R Z3914 u56 56) u120 120),Z647⟩,⟨(R u67 Z962 67),Z2258,(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z408 1),Z1778,Z3719,(R u1 Z408 1)⟩,⟨Z720,Z2083,Z3949,Z720⟩,⟨Z1058,(R u62 Z2339 62),Z1058,Z1058⟩,⟨(R (R Z1390 u95 95) u123 123),Z2958,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z528,(R u98 Z1837 98),Z3806,Z528⟩,⟨(R u48 Z781 48),(R u98 Z2145 98),Z4018,(R u48 Z781 48)⟩,⟨(R u7 Z1141 7),(R u63 Z2401 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1447,(R u63 Z3246 63),Z1447,Z1447⟩⟩,⟨⟨Z612,Z1905,Z3881,Z612⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2205,Z4108,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1236,Z2594,Z1236,Z1236⟩,⟨(R u62 Z1520 62),Z3439,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u96 Z1540 96),Z3467,(R u67 (R u65 Z128 65) 67)⟩,⟨Z622,(R u98 Z1936 98),Z3886,Z622⟩,⟨Z917,(R (R Z2222 u111 111) u123 123),Z4127,Z917⟩,⟨(R Z1260 u17 17),Z2636,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u7 Z314 7),(R u34 Z1719 34),Z3620,(R u7 Z314 7)⟩,⟨(R (R Z666 u69 69) u73 73),(R u48 Z2013 48),Z3924,(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z1000 82),(R Z2300 u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z471,(R u67 Z1791 67),Z3756,Z471⟩,⟨(R u7 Z729 7),Z2093,(R (R Z3957 u56 56) u120 120),(R u7 Z729 7)⟩,⟨(R u18 Z1081 18),Z2364,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u60 Z1398 60),Z2965,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩,⟨⟨(R u67 Z546 67),Z1866,Z3854,(R u67 Z546 67)⟩,⟨(R u48 Z795 48),(R u98 Z2157 98),Z4039,(R u48 Z795 48)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R u48 Z2460 48) u64 64),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1481,Z3321,Z1481,Z1481⟩⟩⟩,⟨⟨⟨Z158,(R u63 Z1569 63),Z3524,Z158⟩,⟨Z630,(R u98 Z1943 98),Z3900,Z630⟩,⟨(R (R Z940 u3 3) u17 17),(R u60 (R u48 Z2229 48) 60),(R (R Z4162 u56 56) u120 120),(R (R Z940 u3 3) u17 17)⟩,⟨Z1274,(R (R Z2646 u119 119) u123 123),Z1274,Z1274⟩⟩,⟨⟨Z395,(R u98 Z1739 98),Z3644,Z395⟩,⟨Z695,Z2044,Z3934,Z695⟩,⟨Z1025,(R (R Z2326 u111 111) u125 125),Z1025,Z1025⟩,⟨(R Z1363 u59 59),Z2789,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u34 Z1802 34),Z3763,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z771 u71 71) u95 95),(R (R Z2114 u73 73) u97 97),Z3969,(R (R Z771 u71 71) u95 95)⟩,⟨(R u82 Z1108 82),(R u63 (R u48 Z2385 48) 63),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u96 Z1421 96),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u67 Z556 67),Z1880,Z3866,(R u67 Z556 67)⟩,⟨Z808,Z2170,Z4053,Z808⟩,⟨(R u96 Z1210 96),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3333,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1574 u32 32),Z3575,(R u7 (R u1 Z205 1) 7)⟩,⟨Z634,Z1958,Z3907,Z634⟩,⟨(R u67 Z953 67),(R u60 (R u48 Z2240 48) 60),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R u18 Z1290 18),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1768 u3 3) u33 33),Z3697,(R Z403 u71 71)⟩,⟨Z706,Z2076,Z3943,Z706⟩,⟨Z1043,(R u48 Z2331 48),Z1043,Z1043⟩,⟨Z1369,(R (R Z2934 u59 59) u61 61),Z1369,Z1369⟩⟩,⟨⟨Z519,(R u98 Z1827 98),Z3787,Z519⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z2125 34),Z3976,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R u63 Z2394 63),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u96 Z1432 96),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z588,(R (R Z1900 u69 69) u97 97),Z3875,Z588⟩,⟨(R u96 Z815 96),(R Z2195 u59 59),(R (R Z4061 u56 56) u120 120),(R u96 Z815 96)⟩,⟨(R u96 Z1222 96),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u62 Z1509 62),Z3341,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u128 (R u96 Z1650 96) 128),Z3595,(R (R Z298 u66 66) u69 69)⟩,⟨Z648,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3918,Z648⟩,⟨(R u67 Z963 67),(R (R Z2275 u112 112) u124 124),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1780,Z3722,(R u1 Z411 1)⟩,⟨Z721,(R Z2086 u33 33),Z3950,Z721⟩,⟨Z1064,(R u62 (R u48 Z2341 48) 62),Z1064,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z531,(R u98 Z1839 98),Z3823,Z531⟩,⟨(R u48 Z784 48),(R u98 Z2148 98),Z4024,(R u48 Z784 48)⟩,⟨(R Z1151 u55 55),(R u48 Z2448 48),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R Z1469 u61 61),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z613,(R u34 Z1911 34),Z3882,Z613⟩,⟨(R u82 Z906 82),Z2211,Z4109,(R u82 Z906 82)⟩,⟨Z1239,(R (R Z2615 u55 55) u59 59),Z1239,Z1239⟩,⟨(R u96 Z1527 96),Z3445,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
