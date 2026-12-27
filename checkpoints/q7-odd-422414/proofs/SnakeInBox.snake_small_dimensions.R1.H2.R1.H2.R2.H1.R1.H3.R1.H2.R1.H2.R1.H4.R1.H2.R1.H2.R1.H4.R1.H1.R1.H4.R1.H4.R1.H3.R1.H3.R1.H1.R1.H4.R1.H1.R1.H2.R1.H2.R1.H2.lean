import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2563736 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 133056611369066) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 26941189316623) (lf 1008921229322158224) (lf 8121147495)) (node (lf 7674638256168252850316) (lf 4353710854812276670486) (lf 53332287234073) (lf 3211577)) (node (lf 119859250954395) (lf 516151) (lf 6376054863) (lf 133051108442136)) (node (lf 56628003282983) (lf 50033081294923) (lf 495455339820105770) (lf 15369420854))) (node (node (lf 109962438312073) (lf 3288719377) (lf 133055538430163) (lf 545000433883349048)) (node (lf 17044108140551) (lf 8120639541) (lf 136904298930329) (lf 3277145)) (node (lf 52229017165847) (lf 34088887451680) (lf 1013430876934635680) (lf 133051376877596)) (node (lf 2751782921) (lf 1679437) (lf 892973) (lf 13825065027))) (node (node (lf 11611119757) (lf 92487031319405306755432466) (lf 16443416725) (lf 974943)) (node (lf 48929945346057) (lf 33539064422427) (lf 120960977617050) (lf 3187075)) (node (lf 53328528793617) (lf 125358554317000) (lf 2007269) (lf 16643981342)) (node (lf 58827831877675) (lf 52232104534031) (lf 7449747505) (lf 136353267253326))) (node (node (lf 113261375783055) (lf 16443154611) (lf 119311441748119) (lf 3293449)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 121510733455517) (lf 136349106503696)) (node (lf 123156108116112) (lf 126458200129735) (lf 127008761233574) (lf 117659421818926)) (node (lf 1417261) (lf 6510223439) (lf 134156727763122) (lf 15033213024)))) (node (node (node (lf 4764852231) (lf 4058562945234340462606) (lf 63228026200147) (lf 7986896983)) (node (lf 1812127763) (lf 100617327796375) (lf 123709622509781) (lf 3227973)) (node (lf 121508719730843) (lf 4228341807) (lf 1843297) (lf 95667980976156)) (node (lf 88858040197222780681601030) (lf 12175328519691929477186) (lf 130307900334251) (lf 136351656640566))) (node (node (lf 1663117) (lf 97318524526737) (lf 6241820755) (lf 16712114393)) (node (lf 30238650327059) (lf 94300641405253634983526424) (lf 51133398278219) (lf 3162467)) (node (lf 3468267126628559306766) (lf 614467) (lf 106994141352965631956762658) (lf 12214255646)) (node (lf 11342766217) (lf 15906480331) (lf 130307430383788) (lf 15435874371))) (node (node (lf 1171471) (lf 133603213631667) (lf 48934106587159) (lf 778303)) (node (lf 101715094462613) (lf 279256166205571098) (lf 53332555817045) (lf 9663922192)) (node (lf 53328528777241) (lf 56630687948871) (lf 4353927054535982596166) (lf 13825064995)) (node (lf 10994736881380184383522) (lf 4058707078016750108686) (lf 65428794531939) (lf 15369683030))) (node (node (lf 79724190736521) (lf 12685058197) (lf 118761685926038) (lf 3178789)) (node (lf 1269787) (lf 4094124085) (lf 1008927827197329612) (lf 95667712540696)) (node (lf 417827) (lf 5973286921) (lf 7047274537) (lf 15369355310)) (node (lf 12684992683) (lf 6510223433) (lf 8121131123) (lf 133055940280416)))) (node (node (node (lf 2582715319200744800263) (lf 792729753094504590) (lf 102158438002440724053245970) (lf 7986667575)) (node (lf 46730922074131) (lf 100617260679318) (lf 136904298930391) (lf 3162439)) (node (lf 6936696433977169445004) (lf 4228243487) (lf 436900846807679008) (lf 113260167282716)) (node (lf 127005875314855) (lf 129207314784459) (lf 1062978719843958954) (lf 119859250413626))) (node (node (lf 1400987) (lf 97318457376912) (lf 14832804051) (lf 16712016057)) (node (lf 47832447049751) (lf 136901614297257) (lf 423388948615282762) (lf 3342691)) (node (lf 18144022470681) (lf 630857) (lf 133056343867619) (lf 14362001438)) (node (lf 15637815465) (lf 15906611405) (lf 909359) (lf 117661569302606))) (node (node (lf 43433863553039) (lf 1482805) (lf 47834326425623) (lf 3162371)) (node (lf 119307817394327) (lf 102816351084699) (lf 6241869901) (lf 9664225296)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 4353927053985891008550) (lf 15435874339)) (node (lf 12550774955) (lf 113813078204559) (lf 531488535422320690) (lf 136353804124246))) (node (node (lf 114908697059465) (lf 1499191) (lf 53332287348821) (lf 3326245)) (node (lf 50031738724379) (lf 499741) (lf 1008927826794610844) (lf 113259898847256)) (node (lf 1482921) (lf 13490512009) (lf 136904835915945) (lf 136351119769646)) (node (lf 15906250925) (lf 123709085573321) (lf 8121131061) (lf 15705350250)))) (node (node (node (lf 110511187435657) (lf 96218677297294) (lf 133605361361107) (lf 66528440393785)) (node (lf 116560313385109) (lf 3825655833) (lf 136903762043033) (lf 3342667)) (node (lf 8117414155484147122316) (lf 4094107681) (lf 15101304993) (lf 10469810204)) (node (lf 126456052383911) (lf 14698537163) (lf 1941613) (lf 126456320278586))) (node (node (lf 1207006484530167821) (lf 32439284424723) (lf 16443449557) (lf 7785513020)) (node (lf 14362542231) (lf 833265998702641304) (lf 121510733439179) (lf 3162487)) (node (lf 18144022437905) (lf 1745097) (lf 958565) (lf 1875998)) (node (lf 8560118009301034123400) (lf 1695823) (lf 7449927759) (lf 15369617486))) (node (node (lf 11745239183) (lf 7852236853) (lf 4353854988144777773078) (lf 3326211)) (node (lf 119309428007061) (lf 103366643761306) (lf 6510321693) (lf 123154966773776)) (node (lf 123705863938201) (lf 127008023060679) (lf 127008828350631) (lf 100067235512366)) (node (lf 129205167055019) (lf 114363102445710) (lf 134706483585203) (lf 126458467762266))) (node (node (lf 114910844690577) (lf 2287648496959042666518) (lf 53332287348761) (lf 3244331)) (node (lf 12550643867) (lf 103916332548252) (lf 6510338079) (lf 10201374744)) (node (lf 1876149) (lf 15638143177) (lf 1925227) (lf 117659958689846)) (node (lf 8707709976289488486540) (lf 123709085524113) (lf 134706483601589) (lf 16644874360))))) (node (node (node (node (node (lf 2617319431) (lf 136355146301546) (lf 2617319431) (lf 2617319431)) (lf 4058562945784431853606) (lf 1008921229187940496) (lf 8121147479)) (node (lf 7674638256168252850312) (lf 101717107957927) (lf 66526963769369) (lf 3350935)) (node (lf 51129237069837) (lf 516143) (lf 6376054815) (lf 136349643374616)) (node (lf 56628540203047) (lf 58829174317131) (lf 495455339819909162) (lf 126456051843126))) (node (node (lf 1171597) (lf 401453) (lf 133055538446547) (lf 545000433883217976)) (node (lf 30238650343447) (lf 3825541145) (lf 136903761928345) (lf 3342681)) (node (lf 52229017165839) (lf 34088887386144) (lf 1859683) (lf 136349911810076)) (node (lf 3825606697) (lf 5436448843) (lf 130307900154029) (lf 14362001475))) (node (node (lf 13758603405) (lf 102816619602099) (lf 9003002018649834406036) (lf 974911)) (node (lf 48932092846103) (lf 32439015923739) (lf 120960977551514) (lf 3219847)) (node (lf 6509830175) (lf 1630279) (lf 1892455) (lf 11677319203)) (node (lf 58827831894059) (lf 4058707078566841499718) (lf 7315726385) (lf 119861129461846))) (node (node (lf 1187857) (lf 12685090997) (lf 119311441649815) (lf 3326217)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 121510733389981) (lf 85772107743256)) (node (lf 123156108083344) (lf 1646665) (lf 1908841) (lf 119858445107246)) (node (lf 3288703019) (lf 53331750412305) (lf 1099011914909499570) (lf 15369764960)))) (node (node (node (lf 2617434119) (lf 97318524510375) (lf 63228026216531) (lf 7986896951)) (node (lf 3422740499) (lf 101167352135846) (lf 136903762043093) (lf 3260741)) (node (lf 121508719763613) (lf 4228341791) (lf 436900847076180048) (lf 100066027552796)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 130307900137643) (lf 12482797626))) (node (node (lf 1269903) (lf 97318524493969) (lf 6241853525) (lf 16712114361)) (node (lf 47830836371475) (lf 101717107974297) (lf 51133398278171) (lf 3195235)) (node (lf 3468267126628559273998) (lf 680003) (lf 106994141370980030466244642) (lf 12482723870)) (node (lf 15637749927) (lf 14832771277) (lf 909419) (lf 15704342595))) (node (node (lf 17043571204103) (lf 102266796671155) (lf 52232775721031) (lf 64878568783934)) (node (lf 119307280507029) (lf 279255615845777434) (lf 53332555817037) (lf 95667175669776)) (node (lf 2214830097) (lf 47834057990151) (lf 4353927054535982596134) (lf 14362001443)) (node (lf 102816082665643) (lf 114912858300615) (lf 65428660183091) (lf 126458199326806))) (node (node (lf 114908697059469) (lf 16443220149) (lf 118761685827734) (lf 3195173)) (node (lf 17044376608787) (lf 4094124061) (lf 1008927827197329564) (lf 100065759117336)) (node (lf 811043) (lf 14027399367) (lf 8121032777) (lf 126455514972206)) (node (lf 11611234445) (lf 6510223377) (lf 7852679253) (lf 136354475212896)))) (node (node (node (lf 9740205152083120300038) (lf 96768768688294) (lf 102158438020455122562727954) (lf 113038991888536552793096246)) (node (lf 99516339658901) (lf 1515577) (lf 123709622509721) (lf 3342663)) (node (lf 8117288054694580748428) (lf 4228358201) (lf 123709890961617) (lf 117658213859356)) (node (lf 127005875364007) (lf 14698520779) (lf 129758144315562) (lf 123157785346106))) (node (node (lf 1663131) (lf 97318323159184) (lf 16443416787) (lf 136904835801273)) (node (lf 84023517546404981246148614) (lf 136901614297241) (lf 423388948615282714) (lf 3285391)) (node (lf 18144022470673) (lf 696393) (lf 133056612303075) (lf 14630469662)) (node (lf 12416524425) (lf 14832738445) (lf 7449960551) (lf 119860592590926))) (node (node (lf 25840603750407) (lf 3825639475) (lf 65426781003799) (lf 3187075)) (node (lf 101715094462601) (lf 846779546229620890) (lf 6241869853) (lf 113259361976336)) (node (lf 6509830169) (lf 98531217821732469624815622) (lf 128108608643271) (lf 15704342563)) (node (lf 129205167038635) (lf 114363102478534) (lf 531487984525656114) (lf 123159932829786))) (node (node (lf 97317584773263) (lf 65424767508519) (lf 66526426882133) (lf 3162407)) (node (lf 32437673615379) (lf 103916399665309) (lf 6510338139) (lf 117657945423896)) (node (lf 1876137) (lf 14564335817) (lf 136904835670185) (lf 102266795671606)) (node (lf 12684992653) (lf 114912858284177) (lf 112434528969722038816768052) (lf 16241279077)))) (node (node (node (lf 110512261243017) (lf 1450033) (lf 133605361377491) (lf 66528440164409)) (node (lf 116560313417877) (lf 8120639543) (lf 123709622493337) (lf 3342675)) (node (lf 8117414157133615890572) (lf 4094042145) (lf 15101272273) (lf 15369207836)) (node (lf 126456052433063) (lf 15772278987) (lf 893035) (lf 128655343566906))) (node (node (lf 10537279629) (lf 63225878470707) (lf 14564368533) (lf 7785381948)) (node (lf 14362787991) (lf 1116994424628740264) (lf 121510733439131) (lf 3211639)) (node (lf 2214846489) (lf 1745101) (lf 1876195) (lf 15435874334)) (node (lf 1400875) (lf 44535523139599) (lf 7449927727) (lf 126457662455886))) (node (node (lf 13892722831) (lf 12416622771) (lf 4353854988144777674774) (lf 3350935)) (node (lf 119309428007049) (lf 846779546229620890) (lf 123709890978005) (lf 126453501706256)) (node (lf 123705863938193) (lf 127008023109831) (lf 127558852821190) (lf 102266258800686)) (node (lf 15772016811) (lf 113813011087502) (lf 133605898215603) (lf 128657491050586))) (node (node (lf 6493974569610265067656) (lf 4353710855362368127014) (lf 66526426882121) (lf 3326251)) (node (lf 14698127515) (lf 103916332482716) (lf 6376087639) (lf 15369175064)) (node (lf 125356406571176) (lf 15638012041) (lf 61030076801099) (lf 119858981978166)) (node (lf 1433647) (lf 1008921229322191048) (lf 1103514964915290292) (lf 128658296356966))))) (node (node (node (node (node (lf 1543626759) (lf 136355683172466) (lf 1543626759) (lf 1543626759)) (lf 4058562945784431853582) (lf 1728595) (lf 8121147447)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 103971162662587912732344344) (lf 3178821)) (node (lf 51131384569883) (lf 516127) (lf 6375989279) (lf 10469228572)) (node (lf 56628003266567) (lf 58829979639883) (lf 495454789460115498) (lf 128655075131446))) (node (node (lf 1269901) (lf 401449) (lf 1744981) (lf 545000433077911608)) (node (lf 47830836387863) (lf 8120639529) (lf 9150593986187708924056) (lf 3162463)) (node (lf 17044242358287) (lf 34088618950688) (lf 63229100089443) (lf 286750)) (node (lf 11879653543) (lf 14027432139) (lf 130307833233612) (lf 14630469699))) (node (node (lf 95118293082253) (lf 133602945179827) (lf 1761367) (lf 909407)) (node (lf 3246771085906328846344) (lf 279256166205636650) (lf 120410617757850) (lf 83572547584016)) (node (lf 18143888220177) (lf 47834058006599) (lf 65427854876711) (lf 12214255651)) (node (lf 10994520702001000833058) (lf 4058707078566841499662) (lf 7315529777) (lf 123159664394326))) (node (node (lf 2951695242168969052172) (lf 12416622741) (lf 118211661586583) (lf 3244301)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 123709890928797) (lf 10200793112)) (node (lf 319523) (lf 5436416071) (lf 8121032807) (lf 123156980039726)) (node (lf 4094009387) (lf 5436465169) (lf 133605831098546) (lf 126458870415456)))) (node (node (node (lf 4764917767) (lf 97318524477583) (lf 50033618214931) (lf 7986798679)) (node (lf 3422773267) (lf 101167352135830) (lf 119311441764505) (lf 3293509)) (node (lf 121508719730837) (lf 4228309039) (lf 436900847076180000) (lf 102265050841116)) (node (lf 100617059377319) (lf 129206509478091) (lf 129758144512202) (lf 113262180548666))) (node (node (lf 1400975) (lf 97318457409704) (lf 7852466261) (lf 136905641107641)) (node (lf 30238650327047) (lf 136901614297269) (lf 51133398212635) (lf 3228003)) (node (lf 3468267126078467915790) (lf 811075) (lf 133606435250403) (lf 548894)) (node (lf 12416589993) (lf 15906513101) (lf 909415) (lf 16241279043))) (node (node (lf 25840603766799) (lf 133053122248883) (lf 65426915254295) (lf 2040033)) (node (lf 88520954929289) (lf 103916399648939) (lf 6510321755) (lf 100065222246416)) (node (lf 6509830173) (lf 56630151012359) (lf 4058752127208773959718) (lf 14630469667)) (node (lf 11745468587) (lf 114912858300559) (lf 531488535422451794) (lf 128657222615126))) (node (node (lf 88520417992841) (lf 16443154581) (lf 118211594469526) (lf 3227941)) (node (lf 32437673631771) (lf 499765) (lf 1008927827197264028) (lf 102264782405656)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 8121032745) (lf 128654538260526)) (node (lf 15906218155) (lf 123709085573325) (lf 7852679221) (lf 15435874405)))) (node (node (node (lf 9740205152083657170950) (lf 96768768688270) (lf 120410953392339) (lf 2039929)) (node (lf 117108525703317) (lf 3825655861) (lf 136903762043081) (lf 3244363)) (node (lf 8117414157133615939732) (lf 4228259873) (lf 15101305049) (lf 119857237147676)) (node (lf 100067236446375) (lf 15772262603) (lf 1062978719843958954) (lf 12483076154))) (node (node (lf 1663147) (lf 1466419) (lf 14295916693) (lf 1121530463204868280)) (node (lf 118209782161559) (lf 136901614280857) (lf 423388948615217178) (lf 3309941)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 827491) (lf 15033171998)) (node (lf 15637881001) (lf 15906480269) (lf 7449960527) (lf 123159127523406))) (node (node (lf 43432789794823) (lf 4094107701) (lf 4353854988144777773126) (lf 3195139)) (node (lf 119307280507017) (lf 103366643826858) (lf 6510321749) (lf 117657408552976)) (node (lf 6509830161) (lf 118211393167559) (lf 128108608643239) (lf 16241279011)) (node (lf 15772000427) (lf 936862535504150670) (lf 134706483716307) (lf 14630559834))) (node (node (lf 114908697043081) (lf 65424767508503) (lf 53332287348809) (lf 3309863)) (node (lf 50029859659795) (lf 103916399599773) (lf 6510338135) (lf 119856968712216)) (node (lf 1482925) (lf 15638077641) (lf 1049465172316979368) (lf 12214362166)) (node (lf 15906349229) (lf 123709085573265) (lf 136905641320661) (lf 16242221170)))) (node (node (node (lf 109961364504713) (lf 3288719377) (lf 119861130461395) (lf 66528305946681)) (node (lf 1237015) (lf 66524279136281) (lf 136903762026649) (lf 3178841)) (node (lf 18144022454287) (lf 3825606689) (lf 15101272225) (lf 126454307012636)) (node (lf 1384489) (lf 15772377291) (lf 7315742797) (lf 133053390143546))) (node (node (lf 11611021453) (lf 63225878437907) (lf 16443482325) (lf 7248511036)) (node (lf 1253401) (lf 1116994424494424216) (lf 120960977617098) (lf 3252619)) (node (lf 53328528793625) (lf 1876173) (lf 1908965) (lf 15704342558)) (node (lf 32438747504683) (lf 61028331806735) (lf 7449731119) (lf 128656685744206))) (node (node (lf 113811198713999) (lf 12685058227) (lf 4353854987594686316566) (lf 3211529)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 123709890977997) (lf 128652524994576)) (node (lf 123705863905425) (lf 117661570236615) (lf 127558852821158) (lf 11677491246)) (node (lf 15772115115) (lf 1712209) (lf 134156727894226) (lf 133055537627226))) (node (node (lf 7674566190327676371080) (lf 4353710855362368126998) (lf 66526426882073) (lf 3162419)) (node (lf 120409073885339) (lf 103915929829532) (lf 6376087631) (lf 126454038577176)) (node (lf 1368103) (lf 8560262142083443769480) (lf 58830516477995) (lf 123157516910646)) (node (lf 26941189349415) (lf 941365585509941392) (lf 1117027413064843444) (lf 133056342933606))))) (node (node (node (node (lf 2617368583) (lf 4058562945784431820814) (lf 50033618231379) (lf 7986896999)) (node (lf 1812111379) (lf 101717107859607) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 103914386186389) (lf 4228341815) (lf 105784551419033653416149022) (lf 10469269532)) (node (lf 56628540137479) (lf 12175328513094859710530) (lf 130307900334283) (lf 133053121708086))) (node (node (lf 1400973) (lf 401425) (lf 5973385299) (lf 16712114409)) (node (lf 47832447000599) (lf 8120639513) (lf 1794139) (lf 3318163)) (node (lf 3468267126628559306774) (lf 581699) (lf 106993846205060452603936802) (lf 11677319198)) (node (lf 12416524455) (lf 14832738507) (lf 130307833233580) (lf 15033172035))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 65426915254355) (lf 909375)) (node (lf 84122774184073) (lf 279256166205636634) (lf 1810525) (lf 85771570872336)) (node (lf 2214830105) (lf 56630151028807) (lf 65427854647335) (lf 12482723875)) (node (lf 10994736874783114616866) (lf 4058707078566841466894) (lf 1990771) (lf 14362124374))) (node (node (lf 2951695242168969052168) (lf 16443187381) (lf 118761685926086) (lf 3162391)) (node (lf 7969822190145161560200) (lf 499771) (lf 123709890863261) (lf 10200834072)) (node (lf 352291) (lf 5973286983) (lf 7047274569) (lf 11677769774)) (node (lf 11879686315) (lf 6510223437) (lf 2007157) (lf 128657893703776)))) (node (node (node (lf 4765048839) (lf 96218744414351) (lf 63228026183699) (lf 7986798647)) (node (lf 5570256915) (lf 101167352037526) (lf 123709622509769) (lf 3342661)) (node (lf 121508719730829) (lf 4228309023) (lf 436900847076114464) (lf 10469531676)) (node (lf 127005338443943) (lf 13893214411) (lf 129758144512170) (lf 117660227125306))) (node (node (lf 1663119) (lf 97318457409680) (lf 14564368595) (lf 16712016089)) (node (lf 47830836371463) (lf 101717107875993) (lf 52232909905995) (lf 3309923)) (node (lf 1318945) (lf 630851) (lf 128658297356515) (lf 13825064990)) (node (lf 11879653513) (lf 14027432077) (lf 909391) (lf 16643981379))) (node (node (lf 43432789811215) (lf 133053390684339) (lf 52232641470487) (lf 2031840)) (node (lf 101715631349911) (lf 103916399648923) (lf 53332555816989) (lf 102264245534736)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 4353927054535982366758) (lf 15033172003)) (node (lf 129204361732267) (lf 114912858267791) (lf 531488535422451762) (lf 133055269191766))) (node (node (lf 97316511015049) (lf 9002857885867424759956) (lf 1777753) (lf 3309861)) (node (lf 50029859676187) (lf 499757) (lf 995415378645057692) (lf 10201096216)) (node (lf 1417385) (lf 15638012103) (lf 136904835915977) (lf 133052584837166)) (node (lf 12685025453) (lf 114912858316945) (lf 8121131093) (lf 15436914790)))) (node (node (node (lf 92919001391241) (lf 96768768655502) (lf 133605092925651) (lf 66528440393817)) (node (lf 117110136316053) (lf 3825655849) (lf 119311441666201) (lf 3293515)) (node (lf 8117414157133615939724) (lf 4094107697) (lf 15101305041) (lf 123155772080156)) (node (lf 126455515512999) (lf 129207314800843) (lf 129207784521898) (lf 15369453626))) (node (node (lf 909820593553129612) (lf 32439284441139) (lf 14832836821) (lf 7785513052)) (node (lf 12215058583) (lf 136901614182553) (lf 423388398255423514) (lf 3342709)) (node (lf 53328528793629) (lf 1679561) (lf 893029) (lf 827422)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 7449960495) (lf 13825253454))) (node (node (lf 43433863667727) (lf 7852204085) (lf 3468384250458863616022) (lf 3293443)) (node (lf 119307280490633) (lf 103366643826842) (lf 6510321741) (lf 119856431841296)) (node (lf 88521223381137) (lf 127007486189767) (lf 128108608413863) (lf 16643981347)) (node (lf 12550791339) (lf 114363102478478) (lf 134706483716275) (lf 15369715802))) (node (node (lf 114910844559497) (lf 65424633258023) (lf 66526963769431) (lf 3162411)) (node (lf 50031738740763) (lf 103916332548268) (lf 6510338127) (lf 123155503644696)) (node (lf 1876141) (lf 14027399305) (lf 1117020815994978472) (lf 113261912113206)) (node (lf 15906218125) (lf 123709085556881) (lf 136905641320629) (lf 16643981413)))) (node (node (node (lf 109962438246537) (lf 401455) (lf 133055269994707) (lf 545000433883349080)) (node (lf 17044108140563) (lf 3825639449) (lf 123709622395033) (lf 3211609)) (node (lf 52229017165851) (lf 34088887451696) (lf 15101206689) (lf 128653330300956)) (node (lf 3825541159) (lf 1053962173398221003) (lf 893005) (lf 136351925076026))) (node (node (lf 13758505101) (lf 92487031301390908245950482) (lf 14832803989) (lf 974959)) (node (lf 48930482233367) (lf 1531963) (lf 990912328639266970) (lf 3342711)) (node (lf 2214846481) (lf 1876181) (lf 1941733) (lf 16241279006)) (node (lf 58827026571307) (lf 43435743043599) (lf 7449976881) (lf 133054732320846))) (node (node (lf 13892968591) (lf 12148170901) (lf 119311441748167) (lf 3227913)) (node (lf 7969714099905612644488) (lf 1548349) (lf 123709890977949) (lf 133050571571216)) (node (lf 123156108116120) (lf 126457663258823) (lf 127558852591782) (lf 113261375242286)) (node (lf 1053944579064430763) (lf 5436465225) (lf 134156727894194) (lf 136354072559706))) (node (node (lf 7674638247921714299016) (lf 4353710855362368028694) (lf 53332287332377) (lf 3309875)) (node (lf 14698373275) (lf 516155) (lf 6376087583) (lf 128653061865496)) (node (lf 30239724216359) (lf 1663051) (lf 495455339820105802) (lf 12214640694)) (node (lf 26941189349391) (lf 1008921229322190992) (lf 8121147507) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d92403c41b08cd 0x1b2a404c6d90442 0xf0a405c227043e 0x13dc1e1480d8b5e) (w 0x1eea407c3e10b5e 0x1b6a408c5ad0b5e 0x16b42d8876b00ba 0x20561b983409027)) (q (w 0x205e1ed836b07ad 0x1daa40cc6010a91 0x81240dc5ad0b62 0x874192481d809a) (w 0x208607b8126903f 0x13cc0a18823860a 0x20963ef87410f3e 0xf5a413c02d07ad))) (q (q (w 0x20ae02e882987de 0xc92416c0e905ad 0xa6c310482f844e 0x20ce07b87929063) (w 0x164a41ac52d0ab5 0x125c1a04837805a 0x1594300861e9073 0xc0c18087588c3f)) (q (w 0x20f615383249077 0x20fe0a184f90a21 0x1b6a420c3050255 0xfac364484387d6) (w 0x211e0d3828c908b 0x9ea424c5ad0c95 0x12f2425c3010536 0xa9c310484d872e)))) (q (q (q (w 0x21460d58576909f 0x2052429c41b0979 0x215e1ec8855874a 0x21661aa838f0681) (w 0xd0242dc02f07b1 0xd0242ec3ef07e6 0xd0c22a485f876e 0xf6c40b836090c3)) (q (w 0x21960ec821890c7 0xb52433c1bb0405 0x87c19248698492 0x50c058882090d7) (w 0xd0c1ec486d89ea 0xc84172871490df 0x1c9c0ec872a90e3 0x21d604e828c90e7))) (q (q (w 0x5461f581510a21 0x21de17f83010ee5 0x21e630086030f95 0x21e43ff860d0fa1) (w 0x21f607b812890f7 0x180c3b0487f8286 0x18443c448818ee2 0x18143bc48838c06)) (q (w 0x7e2442c8830fa2 0x17c02d80230462 0x215c1ed4887805a 0x221e443817a90af) (w 0x222630086050f05 0x22243c4860f0ffd 0xf6c01584c29113 0xa2a446c3991117))))) (q (q (q (q (w 0x223e0c8855f036a 0x224627984f90e65 0x22443e984ff0e69 0x224e0e182049123) (w 0x22560a1813f0db1 0x225e18182ff0eb5 0x22663e1835b0fb1 0x19f244dc3f507b1)) (q (w 0x5b411f86690d82 0x11a421c85dc8cfb 0xb9c18f489d882e 0x99e13385fc913f) (w 0x18e2450c21f0405 0x11aa174c5f105d2 0x153a451c36b06e6 0x159431248a58aca))) (q (q (w 0x85401785928c4b 0x20b616f882c914f 0xc3c09e80a30255 0x22ae12d824a9153) (w 0x1572456c2e70641 0xc1419148af8326 0x22ce17f83229163 0x1e4245ac4fb0e65)) (q (w 0x1a3a45bc0f901f6 0x22e633883350cb6 0xf4a45dc3f10681 0x137445d48bd86b6) (w 0x20e624688389177 0x1ec245fc3ed0681 0x1cc2460c72f0a06 0x2304461c5050a02)))) (q (q (q (w 0x231611a82c69183 0x231e3e086050eed 0x232639486110e61 0x1f42465c1cd0429) (w 0xa42466c7790536 0x11dc3c448cf8326 0x1faa468c77d0ef2 0x1faa469c77d0536)) (q (w 0x5ea46ac7c50c06 0x1a1419a48d78f92 0x1e3c301879e91b3 0x1cc4301874091b7) (w 0x124c250888491bb 0x237e30287408943 0x16bc39748e18e52 0x5b432d867091c7))) (q (q (w 0x19c602f82188cb7 0xac10c48e583ae 0xb6416a828311cf 0xe6426148e98396) (w 0x23b6180872891d7 0x23be28184f50e69 0x14ec478c5410bbd 0x23d623283da91e7)) (q (w 0x23de16b803105a9 0x164a47cc1d90425 0x18143f548fb83b2 0x14b42c748fd8efa) (w 0x240627a850e91ff 0xf62481c52d0bc9 0x102c259490586aa 0x10fc086809a920f)))))) (q (q (q (q (q (w 0x140c3b0490984d2 0xbc1e9490b8e4e 0x140c3e4490d87b2 0x1414393490f8e72) (w 0x22d439849118ebe 0x140c27f87c2916b 0xe6425e48b5916a 0x24562d5873c9227)) (q (w 0x86248bc1930abd 0x246e01a89198326 0x17c1ec83d706c2 0x1ff420587d8923b) (w 0x1cbc2da873c923f 0x2396472872a9243 0x1c9a491c2f10e11 0x1f7a492c3050606))) (q (q (w 0x1f02493c74109fe 0x1f42494c7410a0a 0x1cc2495c7410a06 0x23be47787c509f2) (w 0x24b63f284f90e75 0x24be39f85250e79 0x1fa4498c5250fcd 0x26a499c92f09f2)) (q (w 0x13e43f1493584be 0x3bc3e949378e72 0x15042ee49398e2e 0x75c10a493b8a76) (w 0x81a49fc05f127b 0x181c3e749418622 0xe9420149438c1a 0x25161ec83db06e6)))) (q (q (q (w 0x251e2d885ab0ed9 0x252601985930a65 0x252e3b084770ee1 0x253638b84d30fa5) (w 0x253e0f481f50b25 0x254629f83ad0b51 0x254e19c833b0805 0xc824aac5e90c45)) (q (w 0x70c164495785e2 0x8ec163495985d6 0x9c016807a92b7 0x257e2cd858092bb) (w 0x25860b781750575 0x173a4b1c59b0c6d 0x166c2c149658476 0x25a617582c892cf))) (q (q (w 0x25ae12d826305ad 0x19424b6c2eb0c79 0x4334896f8d82 0x25ce0df897182da) (w 0x1d024bac5630c41 0x113c13e49778bd2 0x2227c6490ba2 0x18f2328c6530ca2)) (q (w 0x10c427846538b36 0x25ee10d832292f3 0xc924bec2df0641 0xa6c381497f8436) (w 0xa6c3ac49818532 0x1df427b87769307 0x261e2638636930b 0x1e4a298c53b0a61))))) (q (q (q (q (w 0xcc2cb498985ba 0xf6a4c6c0311317 0x166431e498f872e 0xbc2cb49918b26) (w 0x17a42274993805a 0x26560c18206889f 0x1cba4cbc29b0649 0x1cd24ccc4f709f2)) (q (w 0x26664cc87b50a0a 0x8624cdc891072e 0x76410a499d8376 0x268611d827a933f) (w 0x268e3be84f90e51 0x8124d2c23b0ba5 0x192432287651012 0x26a6051827c934f))) (q (q (w 0x26ae3b284f90e4d 0x26b63f384f90e79 0x26be0f481ef0429 0xc8a4d8c1a50429) (w 0x136c45d49b385be 0x26d61cb84c49177 0x18924dbc649105d 0x6ec2c149b98c82)) (q (w 0xd5424483409377 0x11aa4dec46d08d2 0x270624789bf86aa 0x65a4e1c41b0989) (w 0xd6c1ed4847908e 0x271e01583d6938b 0x12f24e4c4dd0681 0x159431049cb89ba)))) (q (q (q (w 0x273e21b8340939b 0x27461d588a308d2 0x8ca4e9c35507a5 0x19244b449d582ea) (w 0x1224247834092d3 0x27662f485cc93af 0x13024edc16f0579 0x10c41a049dd874e)) (q (w 0x25a60e1896893bf 0x8ba4f0c4db1391 0x152a117c23102de 0x8ec2e842318306) (w 0x279601984c093c7 0x27a620d89e7897a 0x12f24f5c3cb08cd 0x148c2bf49ed8066))) (q (q (w 0x22fe1f888be93df 0x27c632486451125 0xa424f9c1a7032d 0x25bc34249f5908e) (w 0x25c24b7c3350002 0x8c211bc2370472 0x9ac2fe42318aca 0x191432082308473)) (q (w 0x27e629185de93ef 0x81a4fdc2490521 0x92416e49fd8442 0x22e645c816c93ff) (w 0x28063af85010ec1 0x280e3b084fb0ec5 0x14ba502c4d30c79 0x13dc3b2452f8a76))))))) (q (q (q (q (q (q (w 0xdb41ae4a078ebe 0x13ac19d84ec9413 0x13b61f5851089d7 0x11a2505c03307b5) (w 0x10f42ee4a0d8836 0x284620c84c1141f 0xf4a509c2e51165 0x1d7c45f8a15872e)) (q (w 0x1da4296876b0692 0x260c13e4a178686 0x286e02686cc9433 0xecc03f4a1d8eb2) (w 0x8544054a1f8756 0x27742624a218436 0x140c052812693bb 0x289612485e49447))) (q (q (w 0xb1a513c5590a61 0x28ae1858a2985ce 0x25ba516c5ff0c95 0xdac2af43818702) (w 0x20ec3254a2f86ea 0x161416185d29463 0x119423184429467 0x16bc1f083c4946b)) (q (w 0x16ac2cd857e946f 0x28ee1b880209473 0x11342864a3d8366 0x290607b84b4947f) (w 0x101e206840712dd 0x290e24f849b0681 0x29161c280ef0969 0x21541a083ad0b21)))) (q (q (q (w 0x9ac16a459186e6 0x13c0944a4784c2 0xc2c07681269493 0x29361d584c29497) (w 0x293e36281330dc5 0x11b2528c0210109 0x133425a4a5386b6 0x26c64d8821894ab)) (q (w 0x192a4e3c033138d 0x295e18286090b62 0x37c07081b3003d 0x146c1fa851f012a) (w 0xf5c40b8709117e 0x12dc259837f09a6 0x49c02486e9013a 0x1da43b281291446))) (q (q (w 0xc14074840b14ae 0x196434186989447 0x192a34cc001070e 0x9242ef4a578c02) (w 0x296e027812a94b3 0x210252ec2df05b1 0x14ac2a44a5f809e 0x49a530c6a70d5e)) (q (w 0x1c9a531c30f0162 0xec01b4a65827a 0x29a60ee89fe94cf 0x1432535c8970c95) (w 0x6940cb4a6d899a 0xb7c08c870894df 0x29c631b863909a6 0x1432539c4cd0c6d))))) (q (q (q (q (w 0x208c3ad4a7589b2 0x179c5394a778e4e 0x1a3e347833494f3 0x15d253dc0e10dd1) (w 0xa1431a85a902de 0x17d424585e108d2 0x4f453b4a7d8676 0x29fe39384ff14ef)) (q (w 0xa2a540c61f0ed5 0x65c15e85970bae 0x2d42d4816f03aa 0x1da42fc843908d2) (w 0x1a6425b4a838676 0x1a6c20884b30996 0x27c00086590d06 0x12343748a7f0142))) (q (q (w 0x15e43a1875d08d2 0x3dc2798445084a 0x1ba2050c75b0e4e 0x28404e80b514fe) (w 0x159440c40a18772 0xd0c543c81b150b 0x1dac3b489d708ce 0x2a2e05a86e89513)) (q (w 0x92454480a10ec9 0x2a0c2ee85e10a46 0x171c3b48a7d0ee2 0x15d431a40a18676) (w 0x29f612588ab02e2 0x100c06780d300f5 0x271c01582b90c9a 0x7dc2ba82d90c6a)))) (q (q (q (w 0x16a40b781f103ea 0x11a42c48a7d048e 0x17d424585dd0bc2 0x166453940cf8676) (w 0x148c40c42b98bce 0x16a42b281ed0b2e 0x10e423383431036 0x29ce3b5833b0ed2)) (q (w 0x26a253eca870ed5 0x54c19049a9861e 0x26a43934a8385ce 0xa7411a876b0c1e) (w 0x17843ac848d0dd2 0xc3c50c4a8794e6 0x1d643b5860f0eb2 0x11a404e82350e4e))) (q (q (w 0x2a261ee850e9433 0x29cc2f08a871431 0x2843b480cf0ee2 0x16c20140a18ec6) (w 0xf4c1ed833b0c9a 0x133428540cf86c2 0x1b2c0a085109433 0x252c1ee872700b6)) (q (w 0x33c1b083d307b6 0x18e4189864a94e7 0x4aa189c5e70c42 0x1c9c058830f027e) (w 0x1d843ac86cb0092 0x2a361248a6a950f 0x166418985e1150e 0x1d941fa881b0aca)))))) (q (q (q (q (q (w 0xf4c067877114e6 0x280c1b0860d07b6 0x2863b580a10ec2 0x33e2dc84fd1461) (w 0x92453f43138c02 0x178437487710626 0x10e4246848b0eca 0x11b4233809d13ae)) (q (w 0xc4e3b5833b0ed2 0x33e3b5860d019d 0x13f43b585b914d5 0x33c124876b0c1a) (w 0x29ce3268764819f 0x33e2fa80cf0bc1 0x16e453fc5650a91 0x2a3e2918a7c950f))) (q (q (w 0x165c548c5230a91 0x1da42d4856503da 0x18343af85b90676 0x1d8406787710692) (w 0x2843af835f0626 0xb1a050c76b0ec6 0x1d6c44b80cf85d6 0x1c24074823501fe)) (q (w 0x12f421e85e101f6 0xd7a050c0a1098a 0x29c2189c4670736 0x1d8c538c0290066) (w 0x10f422085e70b32 0x2841ce85870bba 0x161e0a9850c8143 0x28aa549c2b30c69)))) (q (q (q (w 0xf742854a2b81ee 0x2a5e5428770952b 0x28c254cc3431031 0xd245434a9b951a) (w 0x2a7e0a18320953b 0x16a2550c2d50eb5 0x29c42cb4aa383da 0x1da419d85991546)) (q (w 0x177421e84410bce 0xd72538c0a10a5a 0x2a8e2cb855b0736 0x2842538ca710ec5) (w 0x177421e8a7113da 0x119a050c0a10a5a 0x179c31b49ed86be 0x28c2552c5dd14e3))) (q (q (w 0x1dac3ac860f1036 0xd0c2378466954f 0xf4a543ca870a16 0x5042874aa986c2) (w 0x16c39386cb07d6 0x2ab62798aab87ae 0x1c9c44b813d1041 0x11b424c809d0dd2)) (q (w 0x20863ad84f308ce 0x2082557c46f0a15 0x1804543482186be 0x13cc3b588210ee2) (w 0x29aa410c75f07c2 0x2ab441087610c1a 0x206c3b58aa70492 0x208629184cd09e6))))) (q (q (q (q (w 0x29ae3ac860f1461 0x2a944108a710bc1 0x13341d683a90b32 0x20863b480a10682) (w 0x165c291864d152d 0xd0c40d876b005a 0x28c2543c3d307ae 0x1dc43008a8d0c02)) (q (w 0x13f440d876b0c9a 0x20843b28a870ebe 0x1da41a083a9075a 0x65c1454a8d8142) (w 0x17f40b88a6b152f 0x2a342f0864d04ce 0xea4543875f09fa 0xd0440d876b075a))) (q (q (w 0x20843b287690142 0xa2c0b881969043 0x208425e876294d7 0x2841a083b10752) (w 0xf8428548218ed2 0x92a546c94b150f 0x15c42ae819103ba 0x165c130817b0bfa)) (q (w 0x208429685dd0bca 0x2841a083a90b46 0xb9c16240a18ed2 0x6ec552c2ff1043) (w 0x9242cb875b155b 0x2ac605082350bb6 0x2a82559c0f70965 0x18f4550c2df05ce)))) (q (q (q (w 0x2ac453c85df0b12 0x13cc2cc84cd154e 0x29e61af846a8b13 0x11522c4c5890ec9) (w 0x2a9e554875f0692 0x12c2558c249112d 0x13342584ab589e6 0x1014279858906fe)) (q (w 0x11522c4c7650142 0xc42cb4ab789ea 0xea41d884c30baa 0x1d8c3b484190682) (w 0x28c22eac0a10b12 0x1dac306881b09ea 0x1d8c3b2841b0ec2 0x175454980a10b12))) (q (q (w 0x158c23c86e908de 0x1a9c357852b0a92 0x11d423883350d1a 0x15e43ae8405156e) (w 0xd243b387430b8e 0xeb41d08aa90ebe 0xd0440d87650752 0x1d8430687690832)) (q (w 0x2842c487630836 0x252c55345d58ed6 0x13d41d483ad0baa 0x10643b083410c1a) (w 0x1d942c487630836 0x1dac05084050ed2 0x13fc32545898c9a 0x1ba22eac727124a)))))))) (q (q (q (q (q (q (q (w 0x24943254a9382ba 0x1d8a55bc81b154f 0x206c300841b0baa 0x1b043424ab98ed6) (w 0x1152342c3350d52 0x1a3255dc3490c02 0x11ec239833514c2 0x1d7c50083491576)) (q (w 0xeb455c87611552 0x1d0c3ae83a10752 0x10142bc85c70ece 0x159440d86010142) (w 0x1d0e3b585890ee2 0x225a530c37f0961 0x7b40fa8a3110d2 0x18043b485a90c96))) (q (q (w 0xd0420c84171406 0x2843b4881b0e86 0x16263b585890ee2 0x1d7a3a1c1ad051d) (w 0xeb445e84cd150e 0x106c1a087630752 0x16240508769082e 0x10cc20e4a318c82)) (q (w 0x7b41bf85969573 0xcec2d48abb8962 0x129c266841d157b 0x2afe32084050ed2) (w 0x2b062cb80310985 0x10641a083a90762 0x1d8a562c52d1587 0x1da45188ac5157e)))) (q (q (q (w 0x28c62c4852d0142 0x1c9a55fc6410a1d 0xf8455f8ac78286 0xea41d688bd0ebe) (w 0x1da43b084170682 0x2afe26685890142 0x9142b88abb02f5 0xacc55c85df0c6a)) (q (w 0x184423c87590dd2 0x129c2668abf088a 0x14b405084050ed2 0x2ae623786410b12) (w 0x162405087691589 0x1d8c55c8a309577 0x1572518ca731576 0x2aee2b88ab98322))) (q (q (w 0x2afe2fb82450bbd 0x2a6a344c6890669 0xeb445e875f0b5e 0x16241a0841d0752) (w 0x2843b484f3094e 0x133415c85df157a 0x1624296840509e6 0x29cc3b480a11462)) (q (w 0x28c656187628573 0x14b405087690572 0x185c31b42b98b12 0x7b42bb8aa28c2f) (w 0xd742ad4aa382de 0x156c4288560957b 0x129c20e80a090a3 0xb9c07b82c89587))))) (q (q (q (q (w 0x77444b875b0e4e 0xd041d485970376 0x14b40508769082e 0x2b0e2c48ac3158b) (w 0x2b0c19d8aa30b51 0x16243b4852d158a 0x2843b48a310572 0x165a050c5890a5a)) (q (w 0x2ad215cc39b104e 0x3a42594589899a 0xf8455789ec9463 0x2abe2798a189547) (w 0x2aba55ac1530a21 0xf7450c4aaf87c2 0x164c279802d07ae 0x29dc3744a19871a))) (q (q (w 0x13cc05a81dd0e4e 0x29de04e838d0b26 0x183c561c4f30c95 0x11a453b87591076) (w 0x1dac0508a1908de 0x2abc3af4a199036 0xd0450c89ed08de 0x281c5514a198ed2)) (q (w 0x131c1d589c70ebe 0x1d8c4ee8391097a 0x1da41a085091432 0x18b41464a1994e6) (w 0xb2e07b82ca8c5b 0xd0445f838d1551 0x2a8e40d864a94ef 0x1d8c4e5c3911395)))) (q (q (q (w 0x2b160d58574955f 0x13d43b5860d156d 0x178250cca190ec2 0x29ca564c5f7048a) (w 0x7743ad4a199432 0x1dc4300864b060e 0x1da41a0838d0b26 0x2d425243078142)) (q (w 0x1d6454c846708da 0x1dc42b284f3060e 0xe342c685230eca 0xc1e05087690682) (w 0xc1c3b1803113b9 0xd04050838d0b26 0x1a3419a43078ed2 0x1d8c1c884bc894b))) (q (q (w 0x11bc54384c7099a 0xc1c3af8a0713da 0x1da41a0876b0eca 0x17f2183ca191036) (w 0x1a362ee85e504c2 0x1752539ca7d0ee1 0x206c2eac7710c02 0xc1c5578a998ed6)) (q (w 0xc1e50c87690682 0x1d7c1c68a951551 0x13ec4a584cd150e 0xd2440c4a958ec2) (w 0x2a543b28a770ebe 0x1dc42b2881b0682 0x286434685230ed6 0x206618387610ed2)))))) (q (q (q (q (q (w 0x1d943af8a011519 0x131c1d584dd1552 0x20643b18391097a 0x28643b48341060e) (w 0x20660ee8592860f 0x286615381470641 0x143a53bc8270b25 0x225c1654a8d899a)) (q (w 0x7740dd875b0e4e 0x8d424583130b26 0x2abe558883a952b 0x129c501881b1535) (w 0x2a543b587610c1a 0xc1c2fa85e10142 0x2ac607f84c4952b 0x164c565c0310989))) (q (q (w 0x1782189c48b0626 0x18342fa8acd9536 0x206c189876109ea 0x2a543b1864d0eca) (w 0xc4e183876b0142 0x27b2221c0950885 0x281c5008a958912 0x2b3e01a858c940f)) (q (w 0x180455b4ad18b1e 0xc4e3b583130ee2 0x2ade4c182a71515 0x27b254ec6011539) (w 0x2b4e24484db109a 0x13d442684db0ec9 0x1c9a56ac7611406 0x2b4c56bc76309fe)))) (q (q (q (w 0xc4c4d58a0715aa 0x136c4264307860e 0x281e1ad84668627 0x2b3a569c343101d) (w 0xc1c567c8ff0a5a 0xa9c19043078142 0x2b6614c832495ab 0x1dac3b0860d1545)) (q (w 0x8256dc9251406 0x15042fd4add8352 0x99e2a082668bf7 0x20422fec5410bf9) (w 0x14f42ba48139026 0x15de29e85768aeb 0x16922d4c53f0b51 0x14fc2d345a58a7e))) (q (q (w 0x8e621e82388b4f 0xd4a0e3c167038d 0xca41c44353864e 0xe1e19483868713) (w 0x17ca0e4c1670391 0x5a412045f38a72 0x8fe0b4823e8483 0x104a0c4c1650311)) (q (w 0xcac20844138656 0x7160b381c48823 0xd420c5c1650315 0xc9c1a74351864e) (w 0x14a60b58528869f 0x14aa293c16b0a4d 0x13e4454452b82d6 0x2b7e27f88229153))))) (q (q (q (q (w 0x227a52ac4f314a9 0x13d451f489f85fe 0x21fe27c887e947f 0x21b233ec1690cf9) (w 0x180c227486d861e 0x1a661948698889f 0x9f24b9c16712e5 0x13d422d4ae1861e)) (q (w 0xe06194838089eb 0x2922571c4f70a21 0x13cc5364a498a0a 0x101e195840694db) (w 0x1522572c4f9024d 0x13cc2594ae78b5a 0x2bae308864a95d3 0x2541c2ff1505))) (q (q (w 0x196400046578cae 0x632a80008cb3 0x5b232ac66902d9 0x19b40b646698cd6) (w 0x5b6337816c8cd7 0xcd2336c6870669 0x1a9428343358d16 0x19be35d86128a0f)) (q (w 0x184a343c6bf0c25 0x1b0435446138d72 0x1a4636086908d17 0x19ca333c6c10ccd) (w 0x1b0433b46738d82 0x141e36085068cef 0x1aaa309c6c10c25 0x1b0c00046a58d86)))) (q (q (q (w 0x19a636186688003 0x1ab2336c6c30cd9 0x1af432f46a98d7a 0x19ae35e866a8cbf) (w 0xcd2344c6bd0d11 0x1a9c33043358d66 0x1a5e35386968cc3 0x129232bc6a70cad)) (q (w 0x1a0c33144a58d4e 0x19ee341867a8cc7 0x14a232cc6830cb1 0xcb42934529865a) (w 0x14ae196852a8a4f 0x149a294c5350a51 0x14d429545278a6a 0x14ce29d85328a57))) (q (q (w 0x212a11cc5410471 0x140c53146838c0a 0x1aae185887e8d4f 0x28da356c30912b1) (w 0x13fc52046b389ee 0x1aee01889488d73 0xd0420b841915b5 0x129235ec769060e)) (q (w 0x2a62239c47b08e6 0x29ca23dc7630c9a 0xe442c685230c9a 0xe443b0858d142e) (w 0xc1c050847b0836 0x2b3a23dc6bd0676 0x192a23dc47b0142 0xa1445546bd8b66))))))) (q (q (q (q (q (q (w 0x227455b86208d7f 0x1594300864b1406 0x17743b885e7155e 0x16cc297864d0bca) (w 0x1db43b483410ed6 0x2a6c2ef46c188f6 0x10cc3b08a030c1a 0x16cc29786c1082e)) (q (w 0xd0423d876d0ed6 0x136c4f346c18ed2 0x1da41a086c10832 0x1b0e1c284b08d83) (w 0x22ca416c82d0965 0x195c33f484b85ce 0x22761c783d690ff 0x16cc3b1864d0ba9))) (q (q (w 0x175623d876d0ed6 0x18041f68a01154d 0x25261c58aa89157 0x24944a48a010c95) (w 0x1dc420d86011156 0xcec2ea864d0d1a 0x16cc29787690d82 0x175623d876d0ed6)) (q (w 0x1792360c431141d 0x2b82455c5df0866 0xe1451c49598162 0x28de2da864a941f) (w 0x192a520c9470c95 0x28e43b64a639102 0x105c4f3876294e7 0x28063af8a0109fa)))) (q (q (q (w 0x2a6620c84171405 0x1394554c9230c79 0x22aa56dc59b098e 0x3dc5144a9b9536) (w 0x1d64512875b0e4e 0x22ac11a864b0c0a 0xe144928a730a46 0x1dc44a389e70ec6)) (q (w 0xd043af8adb0c9a 0x28a623d876d0ed2 0x1db4570c5231471 0x1d8c44083851536) (w 0x251c3268419082e 0x28a423d876d0ebe 0x2a82514c7690682 0x179c2c086390376))) (q (q (w 0x2abc2f285e10a46 0x2a6e3b6859b128e 0x192a550c2ef0cb5 0x251c50388811536) (w 0x22045664a9b8c9a 0x251c54d84890872 0x248c1914a9b8c9a 0x22045534aaf9016)) (q (w 0x28a454d8417159b 0x251c3b483410baa 0x2802514c47b0c9a 0x280a500c76d15b6) (w 0x2a6e21b84db140e 0x281a501c9131405 0x280454d8a030912 0x175423d8a291532))))) (q (q (q (q (w 0x2812500c7690682 0x134c5224a0385d6 0xd0c29188509453 0x29161ee83c30afe) (w 0x2a6626384e71551 0x56c374880b1079 0x2aa60978a9b82b2 0x281638489231409)) (q (w 0x291454c85211552 0xe1432687710b36 0x28042ea87690b6a 0x2916492847b0eda) (w 0xfb41d388bd14c5 0x1dc454d8a049533 0x166c54c8521025e 0x1d7c1f6864d128e))) (q (q (w 0x28042ea8925148a 0x262502c47b0eda 0x23da522c11704d2 0x148c5074a9984d6) (w 0x6ec4e382d895b7 0xb7c17385810eb6 0x12a4346863d0a46 0xf4c1a18455080a)) (q (w 0x1da41bf83850ebe 0x214420288608953 0x12a451c85230d1a 0x166c3b487611102) (w 0x2bb612488f68953 0x1d6a577c32105be 0x18143ac8aef115a 0x1dc4153813b1482)))) (q (q (q (w 0x12a424986e90e4e 0xcec2ea864d0a36 0x251c502846f1402 0x12a6492847b0eda) (w 0x17822eac6590d35 0xa9c3114a05880a 0x2bc6302864a95df 0xa2a4fcc23513f1)) (q (w 0x2c40954af38aaa 0x11ec4a38acc95eb 0xb9c07e875a959b 0x2bde4ab83210e12) (w 0xa9c57b813b0e4d 0x1a341bf89ee95ef 0x166c566841b097a 0x11ec3b68769128e))) (q (q (w 0x12a43b184dd0676 0x12f223dc64d1402 0x1374485841b0726 0x11ee500847b15ae) (w 0x18ea254c5250b99 0x103c1c04a019246 0x13942638a008703 0x1da41a0876f0bd2)) (q (w 0x1732207c77108f6 0x19342074a018a46 0x2b3607884b2881f 0x1c9c23e80a508b1) (w 0x241a57cc1590dd2 0x18ea57dc72701de 0x17a42698afd85e2 0x2a9a580c77115ff)))))) (q (q (q (q (q (w 0x1dbc2ff875f0b5e 0x2c163b88b0388f6 0x4524c1c9830649 0xa9c16f86e9012a) (w 0x4fc51183250646 0xfd436585090e4e 0x2c0438489250a42 0x148458283f51016)) (q (w 0x1dbc20787690682 0x2bea511c77108f6 0x288c57c870909a6 0x1dbc3b885ff0816) (w 0x7b42d44a2388f6 0x163457dc59715f3 0x281c1e585311603 0xa9c53d4b0588ce))) (q (q (w 0x1c9a53dc293156e 0x10d453d8325027e 0x1b2c4058925160a 0xd042908b0307ea) (w 0x288c3b0840f0ed2 0x192a511c77108f6 0x17fc3af8a7b8b5e 0x2bfc54d87089607)) (q (w 0x1dc4511812f124a 0x11aa511c47b0ede 0x17fc5534a9b813a 0x251c3b8847b0ede) (w 0x8d443a4a239446 0xa9c2ff895490eb 0x1ba4237877112ab 0x1da41a08a230936)))) (q (q (q (w 0x130a511c47b0ede 0x17a430f4aa7872e 0x2c0e581877095ff 0x29cc42885250ed5) (w 0x29ce1e5876d0a66 0x1da425e884d06fe 0x93c1454b058ede 0x5c40d480ff160f)) (q (w 0xc92584c0e7003e 0x260e4c18b090526 0x1b2c23d8727027e 0x103c29083f51016) (w 0x1ba43b48341086a 0xe5c5394b0988fa 0x29ce3b7876906fe 0x1ba2585c5ab0c95))) (q (q (w 0x1c9c4aa813f1306 0x10d453984c31612 0xfd4365880b160a 0x24943b483411606) (w 0x14843b8847b0ede 0x25565118763081e 0x29ea4c1c41513cd 0x1dbc539c7710bfe)) (q (w 0x2902582c47b1607 0x1d7c4e384c3072e 0x1d844aa851f160a 0x103c3b483411306) (w 0x11ec3b787710bfe 0x25564928a230ec6 0x126c3748af70981 0x1d8c4928955085e))))) (q (q (q (q (w 0x103c3b483411446 0xe641eb449b8ee2 0x2b5c4c1890a92ab 0x103c3b483410936) (w 0x16d41c283c2881f 0x16842cf88b88937 0x2bde51687709447 0xd42582c40b0b99)) (q (w 0x192a584c6590d26 0x3a42614b0d8c0e 0x2c061cb8b00961f 0x103a588c0e90d4d) (w 0x134c259440f8c9a 0xccc2084b1381de 0x2c5620286c28667 0x12c21a9c00906a5))) (q (q (w 0x17a431b4b17880a 0xd0c20284669633 0x119a58dc80f0962 0x148c2e74b1d8842) (w 0x2c8620284b2963f 0x156a591cac70a19 0x2b3c3b64b2586b2 0x185c3b585990b36)) (q (w 0x29cc3b78a7b0c02 0xd4c1e146178ee2 0x185c5914353878a 0x29ce296868c8c2f) (w 0x185a593c52d0b19 0xd642354617899a 0x2cae05a846a9653 0x130a596c88114f5)))) (q (q (q (w 0xe241e14b2f81f6 0x2cc61ce8b2e8713 0x1c2432585b50eda 0x185c263876309b2) (w 0x2cb44f4876f0bfe 0x185c3b18771098e 0x2cd6015807c9667 0x2cde4e180fb09e1)) (q (w 0x18ea59cc35908cd 0x2ccc5914b3b85ce 0xcdc19c8b369667 0xc1e20d8307073a) (w 0x270a59bc5e912c5 0x2d45064b3d81f6 0x18142ff87590ede 0x252c24186e914f6))) (q (q (w 0x185c3b18b3308de 0xe7426146178ee2 0x7742cb4b3381fe 0x7b419b85a8967f) (w 0x14b459385970142 0x2b025a0c39d0143 0xdbc2ae4b43873a 0xf842884b458ac2)) (q (w 0x17f41338a6a968f 0x2d2e13585fc9693 0x93616c825d0499 0xdfc4074b4d85ba) (w 0x2d4607c82d8969f 0x3a44624b5383ba 0x227a5aac4c10bc2 0x18825abc225054a))))))))) (q (q (q (q (q (q (q (q (w 0x187431d4b598b86 0x1c244918a188c3b 0x1c240a58aae9433 0x28645494aaf8d96) (w 0x89418f4a93955e 0x17c42f78a23054a 0x2a4a557c63d0c76 0x12e45394a939552)) (q (w 0x2c725adc7690142 0x1d625aec33906b2 0xc94302814f1516 0x1b2c4058ab70c96) (w 0x2a2e23d83f91146 0x2a2c549ca930a41 0x11ec24787710b5e 0x185c3b28b2d1606))) (q (q (w 0xd0c1ac8a8e9517 0x1da420d88070d1a 0x11ec24783390ee2 0x1ae4534875a951f) (w 0x2ade050837f0066 0x1c9c55b86c30ed9 0x1d641ac8467080a 0x29ec30086050ed6)) (q (w 0x123c3b88a8f0ec6 0x1d945968b0308f6 0x185e54584c70c2e 0x39a545c2490515) (w 0x123c5314a8f8136 0x2ade1c283c494c7 0x1c24581c4d90a1d 0x24061ee8900965b)))) (q (q (q (w 0xd025afc2930641 0x2be25b0c4e309c2 0x2be62c685970762 0x2d8e3358679038d) (w 0x15725b2c3e10a1d 0x96c1274b67832a 0x14425b4c291051e 0x12542354b6b88de)) (q (w 0x10bc42a4b6d86b2 0x1254245834090ab 0x2dc62b7855a96df 0x2cb2592c56f1649) (w 0xf843b1839d165e 0x1c9c3b281430eca 0x1354238850a96e7 0x156c1b68abc96eb))) (q (q (w 0x128c24e834096ef 0x10dc1d5881496f3 0x131c0a1850e902b 0x2dcc3b28b7b87c2) (w 0x107c25e4b738e4e 0x19c060812a96fb 0x2e061c98b2e96ff 0x2c941a08143165a)) (q (w 0x192c30487611306 0x16d43b7876907c2 0x11bc5714b2d8c2e 0x1db42998b2c95c7) (w 0x1db42da8b0c965b 0x1d8c3b78b2d0ed6 0x2dec5b987270eca 0x712596c7270eca))))) (q (q (q (q (w 0x185a33bc6550cee 0x143a596cb2d0c9a 0x2dee1f08b73958e 0x1d945968b83899a) (w 0x2e1613585fa965b 0x103a5c3c01701c9 0x28c25c4c3390676 0x19345964a31898e)) (q (w 0x10241c04b2d8c2e 0x102631685de8703 0x1daa183c30713d1 0xc1c3b0860d1682) (w 0x2cb43b28b830ec6 0x18b65c18764860f 0x2d061d883a90979 0x2a1e3b2846f150d))) (q (q (w 0x2b8a5c1c09d15c9 0x1c9c09e8ae387c2 0x14a209ec4990dd2 0x203451c83450d0a) (w 0x1a163178616868b 0x130c5c5c37f1471 0x1a145bb852301f6 0x18343b5876d0772)) (q (w 0x1364384813d0ec2 0x18b43b18a87098e 0x4f630b8765060e 0x1a164f484c716f5) (w 0x18f2543c3ab0681 0xdfc17384bd098e 0x148c1248a390eb6 0x2cb431385dd0bc2)))) (q (q (q (w 0x2ad25bbc6170b36 0x2ad615986e908f2 0x2c3a579caf30bbd 0xb9c31e82c7098e) (w 0x2bcc11a82490eb6 0xd141bf8ab50c4e 0x2ddc20c83410742 0x15bc1f0859b16ea)) (q (w 0x171c3ae87670ed2 0xd163b58b2d0c2e 0x185a579c24905ad 0x261c4f34ab5956a) (w 0x261e2f3876d0b36 0xb7c17388f70eb5 0x179c4c385d90c72 0xf842cd8ab50c6a))) (q (q (w 0x18343088759068a 0x185c59686850ec2 0x18b43b1813d0eda 0x4f653d8765060e) (w 0xc1e2fb82470bc1 0x2a5a1a2c41d0bb9 0x14b4592462d8492 0x1d6e0f8807e8d0b)) (q (w 0x1a2e295868b0ca9 0x4f630b864d0279 0x2c0457c833b16f9 0x261e1ad855a8c2f) (w 0x213255ac40b08a9 0xe2c5be4b0f885e 0x1d942378b22965b 0x2dde02d83da96eb)))))) (q (q (q (q (q (w 0xfa434485eb0b99 0xe1c34a86a90a4e 0x1d743b384b10746 0xf4c5328a88870f) (w 0x11ac05a83990dd2 0x1d843b5875906b6 0x1d7c30486070c16 0x10cc4264689827a)) (q (w 0x16c1eb4695887a 0x216e42d88bc8d53 0x1d945448a6586b6 0x1dac40d8b0c96f7) (w 0x4f43af8ac716f6 0x18d25bdc76f0eca 0xe1c2874b8d8526 0x102c304813d158e))) (q (q (w 0x179c5c643878af2 0x29042a18386971f 0xf745b943878c12 0x18241c38aa29723) (w 0x1d943b18b7b0ec2 0xe5c30b43878ede 0x1d7c1cb8aaa8c2f 0x29045638a89027a)) (q (w 0x1dbc3b283870d12 0x9ac16b438796ea 0x2a265b084c28d13 0x116422a800d06a1) (w 0xce41aa8b1c801b 0x2aae21b8b0e86a3 0x130a587c39b1389 0x2dee1cb8b75938e)))) (q (q (q (w 0x18ea5c9c3991179 0x10142364b958bd2 0x88c112865a972f 0x19f6129867c9733) (w 0x1d925cdc4610c69 0x1ad42f94b239646 0xe9c4e746b5894a 0x2e7e1ee890c973b)) (q (w 0x20d442883750571 0x2e861ad87690a5a 0x2825c8cb9114c9 0xdfc35440a18736) (w 0x129435785291472 0xf741f583e70d96 0x171c3ae876716e6 0x1d8423884750a86))) (q (q (w 0x1db409e875f1722 0x28609e875f0142 0x96612c842d0d69 0xf4a216c0ff14d1) (w 0xe6c1eb44a586de 0x1b2c3b6c05b0ecf 0x2b1c28783dd07d6 0x2e462fa85dc96e7)) (q (w 0x21641ec4ba3882e 0xfac365805b07ae 0x1da4563850f07ba 0x18f412c86368d97) (w 0x14bc5d186ca84b3 0x1dc4306876116e6 0x4f43af8aa30ed6 0x1d941c38b230142))))) (q (q (q (q (w 0x1d641ad8b2a8143 0x1b2e30086050ed6 0x1ba43658ba11481 0x11bc30a894b0906) (w 0x192a3b5c13d0ebe 0x252c24186e90d96 0x4f43af846f0c2a 0xe1c591876b1036)) (q (w 0x20a2050c0a10eca 0x117c1e94387871a 0x1dae1c683d28d97 0x2b7a414c38f1179) (w 0xd5448648598162 0x2b1e12e824a9297 0x174a4efc3a713bd 0x8d42ef4b23846a))) (q (q (w 0x2e065c0834096e7 0x1c2426380fb11d5 0x284266876309b2 0x28609e875f0eca) (w 0x21423b2c42f0841 0x2dc25d0c55b06f2 0x6940ca4b7186ae 0x2e9e1d68340974b)) (q (w 0x205a5d4c4191225 0x102c22c4bab8732 0x21862058860975b 0x251a5d7ca6107a5) (w 0x275c51688bd071a 0x4f43af8b89117e 0x28432687710ed2 0xf4c1c685329763)))) (q (q (q (w 0x171c430833710a2 0x2bbc37448618bfe 0x2ec43b088611486 0x2e2445f846f1502) (w 0x17fc3b4813d0ebe 0x28432687710bd2 0x2e2445f8bae90c3 0x1da409e875f0142)) (q (w 0x193457b4a818ec6 0x2a0257bc0a115df 0x102c57b881b06ae 0x139c20783510ec2) (w 0x171c4308521098e 0x4f43af8b89117e 0x21863b180a10ed2 0x2e24540c8bf1219))) (q (q (w 0x28409e875f0ed2 0x2bdc1ab8aa295ef 0x1dbc23d894b1102 0x1d7c5c488bf10c2) (w 0x2843268769027a 0x28432687711552 0x2844a38aee90c3 0x298e53180a09547)) (q (w 0x11ec5318aa90a41 0x2dec4a38aa30ede 0x19343b8886109be 0x1d7c0508b89117e) (w 0x18ea430c769027a 0x1c243b18a6389a6 0x1dc42f488611246 0x14c2491c0a10c9a))))))) (q (q (q (q (q (q (w 0xf4c57c840f06ae 0x29045bd839709ba 0x19343b885ff1246 0x2845c488bf0b8e) (w 0x103e3b4813d0ebe 0x2c042918a1714f9 0x2864374492396b6 0x1dbc23d8861093e)) (q (w 0x2843268771081e 0x22fc2778a92942f 0x1da409e875f1712 0x103c3b7847b066e) (w 0x2184050864d0ee2 0xd544034861942e 0x22fc4918b7a9433 0x1dc419b87691712))) (q (q (w 0x218450c87610c9a 0x1dbc050847b142e 0x290409e875f081e 0x285c4308a191102) (w 0x1dbc23d813d0ebe 0x286050864d081e 0xa2a09ec35508cd 0x3bc524440f846a)) (q (w 0x1da620584b08ebf 0x16023b8c5230a95 0x6c42bb48618376 0x17bc511488186f2) (w 0x14b442845ef8be2 0x17f40ba85a89247 0x288e0a18728942f 0x164a520c2e70ee5)))) (q (q (q (w 0xd6c4444a7d83b6 0x75c16c4a93910a 0x2aa6249846a9547 0x2d1a577c2a70f11) (w 0x26162848777130a 0x2bde27b8b6b08d1 0x165a5adc1d905b9 0x89c1914b6b8a5a)) (q (w 0x2ebe0ee82dc96f7 0xf5a5d8c0570409 0xbcc0bd4bb380be 0x87c1914bb585ea) (w 0x2ee60798658976f 0xd025ddc0f50cad 0x20aa5dec4e709ca 0x4d41914bbf871a))) (q (q (w 0xb6412e82dc9783 0x2f163c0817a9787 0x2f1e27382f10e15 0x1dda106c20d1749) (w 0x2e963c285b5121a 0x1772267c4cf15d1 0xf4a21cc439085e 0x1dda574cba50736)) (q (w 0x2ba65748ba58b5e 0x1df25e4c1db006d 0x11bc28d8729107e 0xb62574cae907ba) (w 0x14b421c4bcb83b2 0x2f3602f83da8873 0x213420f852d0b21 0x1e141ad81db1556))))) (q (q (q (q (w 0x20542d685ab0f06 0x17c574878107ae 0x2aae217841c8b23 0x11bc2968ab50f0d) (w 0x1de41a186450c7e 0x76c2cb8ae906b6 0x16b42d587830f0a 0x8622c8c5910ef6)) (q (w 0x1e12574c9b10332 0x16441cd8bcf8b56 0x16442d887588b23 0x2f462e38a268b23) (w 0x2e924e4c4371391 0x6bc51d45918b22 0x85a51dc07d0102 0x14b457d4bd380ba))) (q (q (w 0x17dc2ef4afb964e 0xe0c2c14bd5848e 0x2f5e0c782128707 0x1ab25d6c6091759) (w 0xe1425a4bd981e2 0x3bc27f812897b7 0x2f7e1ab834097bb 0x2244232802b0989)) (q (w 0x2f864cc83d111de 0xb6416f880b063d 0xa44149825b049e 0x26ac0c189a3051e) (w 0x16c015805f1386 0x5f44488649005a 0x26641ad892d07a2 0xc821e8cbe111de)))) (q (q (q (w 0xac1ed49a38c92 0x2f864cc88ef06b6 0x3ec39589690e09 0x130c4d680e901fe) (w 0x100c1d683ab0b1a 0x18c44888ef1146 0x25a62e385430a62 0xf5c02483d1040d)) (q (w 0x1914324896907a6 0x293420149699332 0x23bc45e8be11146 0x271a526c8911332) (w 0x2f8e25e84c513a2 0x2f8c20d89690e7d 0x24dc0318a4d125a 0x25a6448899911de))) (q (q (w 0xbac4c886531359 0x1c1407f80310e56 0x12f426284c716c2 0x23bc4488341082a) (w 0x22444cc8399126e 0x26464cc83ef07e6 0x2662526c1c30b01 0x22424c8c9910d52)) (q (w 0x5f41034be3898a 0x26641cc899097cb 0xac25f49919122 0xe641e983db102a) (w 0x22444cc893717cf 0x100a5f4c8ef08ce 0x2f8c4e38beb8756 0x26645f483551322)))))) (q (q (q (q (q (w 0x22444cc891311de 0x2f8e4cc88910732 0x2fb632089770b99 0x7042f685eb1171) (w 0x190432285810b9a 0x17b62b485670bd7 0x17321e8c3d10aa1 0xdd40aa89b7171e)) (q (w 0x22e6320834116de 0xeac448888d1331 0x1b2439a89371172 0x1cfc20a84051322) (w 0x22e647788910836 0x266451c837f07a5 0x24cc4d68bed1172 0x23bc448841b0e7e))) (q (q (w 0x239245ccbe3080a 0x26ac2f5855102fa 0xe3c1d0822712d2 0x2b9c1a085690ace) (w 0x22e41a1835508ca 0x105439f89330b36 0x26b45f184050836 0x23bc49b86410c8a)) (q (w 0x1cb439288911332 0x15a64c886c90e6e 0xd042f5c3ad0571 0x1634477893706aa) (w 0x285245cc99b1332 0x165c0f688b912a2 0x106c20a85310b1a 0x266c448899911de)))) (q (q (q (w 0x285440a846692d3 0x16644b64b8f909a 0xc407f85930e56 0x1c144cd84c5098e) (w 0x23bc5c7835516c2 0x24dc4488999109a 0x15a62a1856912d2 0xd6c49b8be7140d)) (q (w 0x26641cc889092db 0xec45b084f097c7 0x2e3c2c984c3082a 0x24dc51785610a66) (w 0x22445f089c3117a 0xd6c5f183db005a 0x26642b4873b11de 0xf6c02489fc971f))) (q (q (w 0x1b24322864906b6 0xf6c02f89ab1322 0x1cec477835b17c6 0x2e3c0be89990ad2) (w 0x26644b688ee8ad3 0xeac4e3496d9122 0xe2c4ee84bd1323 0x1e4a5c7c8911332)) (q (w 0x1c5c11a80ff019e 0x270c27085e101d2 0x19244cd884d0d2a 0xd545c783411122) (w 0x24dc477899917d2 0x244a067c56909f2 0xd04067852f0d82 0x25b44488937171e))))) (q (q (q (q (w 0x23bc4cc8be906aa 0x2e3e1738652819f 0x22444cc8913098e 0xe645588793135a) (w 0x15a427c89991122 0x266c565859697c3 0x33c298889117c2 0x222c44840cf92da)) (q (w 0x17b4573496d9332 0x1f843d386410b36 0x106c3f484050e9e 0x13e44778891019e) (w 0x1e4c49683a10ad2 0x26b449984c301fe 0xd6c49685311172 0x106c4cc896d0686))) (q (q (w 0x23bc06784150682 0x15a427c89371122 0x17b41aa888a8bdb 0xe6444888ef1332) (w 0x26222f6c8911332 0x174c0dd81c3046a 0x22e602d89989117 0x1014320888b134d)) (q (w 0x26b42f684bb0fd2 0x15a427c89691266 0x23bc44880cf0836 0x22e402489ab125a) (w 0xf5c1a183d09117 0x24b44b4893307a6 0x26643208645117a 0x17b425c88ef0836)))) (q (q (q (w 0x205a1e8c891019e 0xd044cc84b91116 0x24dc20a85ed0756 0x23bc44880cf07a2) (w 0x222c5f28a2e9117 0x13440486450c92 0xd041f986d91356 0x33c20a85ed0756)) (q (w 0xf4449b889111de 0x2f342b484f91332 0xf441d5834106aa 0x33c20a85ed0972) (w 0x24dc47789991122 0xf4614c8320819f 0x7bc2b4c25d05f9 0x130c2188a868bdb))) (q (q (w 0x222e1b58809898a 0x17942ee82610495 0x22e60188ae89123 0x21561ec885508d5) (w 0x11b4234836d06bd 0x24b620d85e491df 0x106c2ee82610bc9 0x24de0f289709267)) (q (w 0x106c499824b0bc9 0x25b60eb8b4c92d3 0xa3a4c4c2271095 0xeac25f49998326) (w 0x269e23284c49337 0xf5c1ad803515d1 0x6ac0ca49ab87b2 0x9fa4d6c55b0ac2)))))))) (q (q (q (q (q (q (q (w 0x16a2543c6410c92 0xd6c2b04acb8762 0x2a1e0c18a8695cf 0x222e1ed888b07ad) (w 0x28ba5f0c3590681 0xd6c4d64be382fa 0x69c127828c97cf 0x2fa65b4819702e2)) (q (w 0x2b625f6c21f1165 0x261c3f74ad9843e 0x27125f7c53b0a7a 0x21545294bf18732) (w 0x212a42ac35b138a 0x15d431a4bf38436 0x7b40fb803697eb 0x2fe60fa85a897ef))) (q (q (w 0x130a5fdc21f0409 0x2ff6558841f0862 0x160a5ffc17d0405 0x8ec2274c0186fe) (w 0x300e57c8ac0889f 0x80c162817d081d 0x3016218841e881f 0xf5a603c1830fc9)) (q (w 0x8741914c09874e 0x12a632084a89817 0x33a606c36f06c1 0xdb41b04c0f8c9a) (w 0x304e14d889e9823 0x173a41ec6491079 0xea42cb4c158a4a 0x15c3644c178b1e)))) (q (q (q (w 0x1343694c1980a2 0x1eca60dcc190e5e 0x4aa60ec7b514da 0x301c3be4c1f80ae) (w 0x30860518840980f 0x308e058861108b1 0x1f0a612c2f10e2d 0xb62613c77b0c22)) (q (w 0x2fe660b858f17f2 0x5ea5a7cb4f0b2d 0x1e5c0bd4c298fea 0x30b601582149857) (w 0x5ec0e58c2f85b2 0xc144764c318e72 0x30ce5ca873e91db 0x84c1418c2d05b9))) (q (q (w 0x2494618817b03d2 0xbfc39582af0556 0x23a261ac73911da 0x102c2e84c3783de) (w 0x30ee21884209873 0x23a617f88e90e55 0x5ea61ec92511da 0x7bc61e4c3f8e72)) (q (w 0xabc1558c35187e 0x134c3294c3591da 0x152a620c2f1187b 0x22ac1334c43925e) (w 0xc1461a42678bbe 0x31162668652986b 0xd721f1c3e30a1d 0x2c7c2c74c47968a))))) (q (q (q (q (w 0x14b42b04b1f8c86 0x312e296855c9893 0x84a626c26305a9 0x1072627c1ad034e) (w 0x26bc16c4c518862 0x96c6264c538396 0x1f7c24186f4989b 0x196c358852898ab)) (q (w 0x133426c871498af 0x316e2f487be98b3 0x188a62ec5e90dbd 0xbc4e14c5f88de) (w 0x318e329873c98c3 0x2a32632c1a7042d 0x7642cb4a8d87d6 0x28162f38a0498cf))) (q (q (w 0x13ba634c3010ef5 0x2532635c3370672 0x194c3f3494d98b2 0x31be2cd873c98db) (w 0x152a638c0b708d1 0x16410a4c738aca 0xd0263bc1d718eb 0x30c263cc3f707f2)) (q (w 0x7d40f8816f02ea 0xb740f78c2c9863 0x31f61248c7b85aa 0xe1b480030029) (w 0x561ff83370801 0x69c627802d042d 0x13f455b43ff835a 0x2ade49785ce8803)))) (q (q (q (w 0x130263fc40b0ba5 0x181c2a44c8181fa 0x6d41bc85768a93 0x133439946338c66) (w 0xde41b688349907 0x321e0c8824a990b 0xe6c593852d0bd5 0x1572644c39b15f6)) (q (w 0x4643824c8b8ae2 0x16a450181f703ea 0x15dc5b34c8d8b32 0x32460da828e991f) (w 0x1cd2649c39d0839 0x324c3464b4f969e 0x14b439c833906b2 0x30c41248b66992b))) (q (q (w 0x30fc2bb8c8d0e56 0xd0445586c10b1e 0x325e2968739182e 0x110464b816f0b51) (w 0xd7420b85dd0bf2 0xd041ce87330066 0xd42c78c17192a 0x17e6644852d0e72)) (q (w 0xa3264ac33b15f5 0x2d9c1228c9784ce 0x157264cc1710aee 0x177c12581911922) (w 0x119464c85fd187e 0x7741ae8c950d1a 0x7b4644873903b6 0x14b42fc8597164e)))))) (q (q (q (q (q (w 0x306c10d807e9923 0xf1a64ac2090406 0x1fc3648c1907ca 0x16f464a4c998b7a) (w 0x7740138727112e 0x6ec397899303b6 0xdc41b585f90b2e 0x32445a2817d1912)) (q (w 0xa3c12545f98a5a 0x3256318828e9923 0x1cbc1a1864d169d 0x322429685f903aa) (w 0x91455d8c3f169f 0x1caa64dc52d0bf2 0x305c0dd81dd1042 0x2d3c56885a911da))) (q (q (w 0x208629682351936 0x1c9c0d281a91931 0x76c0138c3f12a2 0x324a5a7c72f03da) (w 0x165c60b834106b2 0x208445585e50e72 0x303c5a74c938a5a 0x2c9c4c98c890686)) (q (w 0x30fc2b8855d006a 0x177c2fb8c9303aa 0x17e629685f91042 0x17dc2bb833715f5) (w 0x26b461f82450bbe 0x6ac01a81db03aa 0x17e441a852d0ac2 0x64c618824a9043)))) (q (q (q (w 0x306c4fe4b4f82ea 0x264c1cd807f0d92 0x17e42b0817d112e 0x16c429688210b2e) (w 0x9244d649fd8e4e 0x17f42ef8b4f13fa 0x15dc19c837506f6 0x17e441a85610356)) (q (w 0x16a40fb81f102ea 0x14b4410858f182e 0x1934561873493fb 0x1cc4394883b0c22) (w 0x177420c87331746 0x20d42b783410bea 0x14b44108c170bf2 0xcc6464c0f8e72))) (q (q (w 0x16c460782490e56 0x106421a87270e66 0x1b0445585dd169e 0x27f42b783410bea) (w 0x158441a87390b52 0x165c60b858f0bf2 0xf5a2fcc52d1042 0x1741eb4727872e)) (q (w 0x5d417d482187ea 0xdd42bb42f985f2 0xce419d83fc85f7 0x1bc423c87b093fb) (w 0x119c1b789ec969f 0x1c0423c87e8981f 0x323601682129913 0x229a4d5c05f1355))))) (q (q (q (q (w 0x323410b48a783b6 0x324e2fc873e991b 0x18042ff8c998e76 0x6c40d582169937) (w 0x327e1b8801e993b 0x225436481550e69 0x32861f08776912b 0xb1a651c3ad0b25)) (q (w 0x39a652c2eb01da 0x15c3bb4ca78126 0x224e2db88929953 0x2aaa4e4c48f1391) (w 0x10f45c24cab88c2 0x2b1629e8ac4995b 0x308a001c1a10005 0x13ec5d641a18a06))) (q (q (w 0x1aee29d86ba975b 0x28a2589c4ff1625 0x13fc43e4a2989fa 0x2ad63048ab490fb) (w 0x2d1a57ac50315e9 0x24ec3464b4789ee 0x1ad629c86b48d1b 0x2fea56cc30115b1)) (q (w 0xcdc4a44c238606 0x32be27d84b69293 0x17ba658c4f30a1d 0xc0c10245378a6e) (w 0x10062da84008bdf 0x192a659c30310d5 0xc242074cb58a0a 0xc2e185887c8613)))) (q (q (q (w 0xd42207c4fb1569 0xc3c57a487d892a 0x2bd627b8b64956b 0x308a526c5b71499) (w 0x13dc53d4b658b62 0x28de27e8a3689ef 0x1da235ec6070d79 0x182432544fb89f6)) (q (w 0x22ac2fe85de8ed3 0x2a162d68a8494f7 0x222a65bc35d1069 0x192453a4cb9872e) (w 0x3e00781889977 0x85265ec2f904dd 0x14fc5684cbf83b6 0xc46164cc18a76))) (q (q (w 0xf5c1bf8cae9987 0x15745a28576998b 0x33262ed8530998f 0x332e36c83e50f69) (w 0x14ca657c40b195d 0x305c2d44ccd848a 0x1fe40bd4ccf8b1e 0x311e623856099a3)) (q (w 0x1312669c39b10c5 0x1f3a66ac5330bb6 0x179c2f14cd78bd2 0x3366514877a8bc7) (w 0x99a66dc0b50519 0x6442974cdd8492 0x337e1248a8b14f6 0x1fd2670c4e713ad))))))) (q (q (q (q (q (q (w 0x5ea671c7f90bd2 0x90c0bd4ce58a76 0x33a621985fa99cf 0x19da60ac6431829) (w 0x6ec600467783ca 0x2c7e58f873e9803 0xb62675c5e90f11 0xdd42524ced8066)) (q (w 0x76461744a58aea 0x33c620d85dc99df 0x2bd2075c0eb0cb1 0x3f42614cf389b2) (w 0x19240a6850e99eb 0x31dc1148c3e99ef 0xa341478243031a 0x33ee178865299f3))) (q (q (w 0x253c01589510ecd 0xe6c2c982d505ba 0x23944924cfd83ba 0x1cac4768cfd0512) (w 0x64c4924cfd85fe 0x9241cd85970a62 0xa3c0ee82ff0e56 0x30d44768cfd051a)) (q (w 0x33da61ac2ff0e56 0x1cf461a872f07c2 0x30d639a86e519f6 0x2ac267bc5e10e7d) (w 0x2b2c2c94cfd873a 0xb6417a8ce699ff 0x90c1694d0185ba 0xb7c3294d0385e6)))) (q (q (q (w 0x14c401789189a0b 0x30c447d858f18fa 0x30c617f872b03b2 0x30fc67382ad0515) (w 0xac16c4c7d8e72 0x7bc0e582191a0f 0x72c10982ff0e56 0x342617f872b124a)) (q (w 0xbfc39581d71249 0x2e5e5cb85d29a17 0x11a4236836d139d 0x343616f82d4939f) (w 0xbfc395802b05b9 0xbfc39589250396 0x7bc4d782130506 0x1cac1318c3f0396))) (q (q (w 0x2492141c92505fe 0xb52474c28311d2 0x249417f872b03ae 0x344601589189a1f) (w 0xa0c4748ce71a1d 0xa0e17f872b0e72 0x6b40d38d0b0425 0xa0e4768283124a)) (q (w 0x1442474cab70e75 0x8641f08059112a 0xbfc32488e50e5e 0x11bc32689250e6a) (w 0x92412185fa91cb 0x30d40a48cba9a1f 0x3fc07c8705129a 0x1cd417f872b05ba))))) (q (q (q (q (w 0x1b2444a84ec986b 0x1cd461a828919f2 0x192447289250c9a 0x23b414182ff0e56) (w 0x3e468148e588de 0x310e1248c42986b 0x1cfc29988af11d1 0x189c63d82350492)) (q (w 0x30c417f872b0c86 0x310c39d462791da 0x158c0be819318f6 0x189c474c6351a12) (w 0xbfc39586470c86 0x23b41418c3111ca 0x189c2f388e88c4f 0x1cac32386431862))) (q (q (w 0x2394476828305fe 0x16a42c98c628c4f 0xb7c19b803309b2 0x23dc2ba82dd0e6a) (w 0x339c14186350c9a 0x30fc61a87050e72 0x291c17f872b11da 0x189c61f8c7d0326)) (q (w 0x239447682ff0e56 0x18e458f8c6e8c4f 0xb6419d82df0b52 0x18d401585e70bf6) (w 0x239410c82130362 0xbfc3958a8b02de 0x634141828b046a 0x2494313817111da)))) (q (q (q (w 0xbfc07c872a8c4f 0x30cc59085e091cb 0x134c63d8c3f148e 0xb7c31387410c92) (w 0x1ccc472870501d2 0xbfc39582dd01fe 0x23b41458925031a 0x164c39e42838506)) (q (w 0xbc31c85990b36 0x92439f897705be 0x1cac47682830c4e 0x305439e48e585fe) (w 0x239448c88650e76 0x92439f8977046a 0xbfc39588ed0506 0x30c455b48e58c4e))) (q (q (w 0x6340c98ce70e76 0x190c39c897711ca 0x92439f82350c4e 0xbfc39588ed0506) (w 0x1cac16a8283924a 0x7c42c748e585fe 0x88436448e9999e 0x1cac4c582d8963f)) (q (w 0x8d455b828305fe 0x190c2a1853111ca 0x23b414188690e7e 0x23b2472c2ff0e56) (w 0x134c59b498b9a22 0xb644c58924956f 0x331a472c8e50e76 0x2394395498b8362)))))) (q (q (q (q (q (w 0x1cfc4bb828305fe 0x23b4141862710d2 0xa2a141c2ff0e56 0x342c14146278326) (w 0xa3c0c88ce68507 0x281431d48e5851a 0x2e543a04a058966 0x30562d6873a9643)) (q (w 0x1cfc618c5f90e79 0x31346278ce49867 0xab41588ce49887 0x1a263448a58989b) (w 0x318e01880351385 0xf4a63ec64d0e05 0x119a65dc4670972 0x1ee40bd4cf98972))) (q (q (w 0x342617f82c89a07 0x342e2dd85b70ff5 0x1c52688c8970141 0x4a41858d1381da) (w 0x345e17f88929a2b 0x34660e185b70b05 0x346e3da83850fa5 0x1ae2689c0f71a25)) (q (w 0x6646464d1d870a 0x348630787fc9a3f 0x348e05880a30de5 0x153e0c1860f0a9d) (w 0x349611d860b04f9 0x268617f860b1341 0x3c607880f70e09 0x349e27e84ff0e5d)))) (q (q (q (w 0x1e3a694c0ef0e19 0x34ae376872b014a 0x348c37580a50ef1 0x34be17f82049a5b) (w 0x5ea698c7e302f5 0x1346974d338fde 0x1302697c5b70386 0x34d620d89dd139e)) (q (w 0xde61b78379100d 0x34de1b58373100d 0x201c2a98399181d 0xde41a08b9d0d82) (w 0x106c26089dd1386 0x34ee28283c89a73 0x192a69ec8bf138d 0x2c413f4d3f85fe))) (q (q (w 0x350e49b82029a83 0x164a6a2c2ff058d 0x332416e4d478062 0x2ac407f81dd0b2e) (w 0x152c2f389f89993 0x29624fcc6210d06 0x84a6a4ccdd0c56 0xc826a5cc4303de)) (q (w 0x353e14c8d4d8276 0x71e17f81c70589 0x2da1dac3b50b51 0x1ed26a8c2b5055a) (w 0x15c4a04d5380ae 0x11c2744d558b7a 0x21026abc1150222 0x102c4f14d59809a))))) (q (q (q (q (w 0x356e182828293c7 0x1f3a6aec3110505 0x192a6afc60b0c22 0x60c3fd4d61819e) (w 0x358e10388930f0a 0x35962de85b70f79 0x29326b3c1ad0459 0x6bc1164d698b36)) (q (w 0x1cea6b5c08100fa 0x17826b6c6fd0276 0x16e41e34d6f8492 0x5d44ed4d718692) (w 0xb84150831e93b7 0x7c404042e18c86 0x131c08b4d7383ee 0x35de024830a9aeb))) (q (q (w 0x192c1e088630f61 0xdfc5b283030092 0x29ea1e0c54310f2 0xf02535c26714d6) (w 0x18821e0c57d0af6 0x1ac432d857b8be2 0x18825b2c5c70a56 0x1d2c3e38b6519ae)) (q (w 0x1e3c1248a6a96cb 0x35e60a1873094d7 0x1a2e2f485f10d15 0xc8a6bdc39d0b2d) (w 0xbb45504d7d9af2 0x1b541fb89489543 0x22d4460813f1602 0x148c32583230e62)))) (q (q (q (w 0x150c32787cd10f6 0x23a46174d7f8b5a 0xb9c3c78d8183b2 0x2d4c3894d8385be) (w 0xb9c178878f1b0b 0x35fe3e68d7f05be 0x2d963e8887b16c9 0x361e45a86171181)) (q (w 0x21ec2918d898c96 0x1ac429585c70f9a 0x8945b282a11732 0x150c2d685650446) (w 0x35fc3e3874b0fa2 0x23a40fa8c2e96cb 0x35fe0ec858f199e 0x362e2f38a5919ad))) (q (q (w 0x1e3c6bf83030ec1 0x148c3e68b6505fe 0x9f4090873096cb 0x362c2ef8779046a) (w 0x1884192878f0bce 0x47c3984121913e 0x177c08fc235058e 0xb9c42586390bce)) (q (w 0x1a2469e88c0858f 0x2964124843314f6 0x2334163878f144a 0x1f443e4864b0242) (w 0x26ec10a4d3d8c9e 0x2304410805d06fe 0x89c36a859b1616 0x150c43d8d3d0436)))))))))) (q (w 0x166c3e885650b66 0x70c53549bb8c9e 0x192c0908583119a 0x26ec3b0821f0782) (w 0x16cc2a1887b0a46 0x1f442b285250f9e 0x90cb650b36 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170374),(1,1188999232510689289),(6,6612357715470792692375182931247176),(7,10847005300604660940839),(10,123159329751184),(80,95663820357678),(103,1835103),(117,123615100178952994481725446),(120,85768014356507),(143,529892439749839229974049415201),(144,9150548887511688200254),(158,972895731106570441),(168,436900846807228433),(182,14905419600110310195234),(196,10846928735012546469894),(197,10847144912192706764806),(208,396364601467789343),(226,1342104577880981547),(227,90068884541281916531621932),(228,1342130966965354539),(262,100067437764751),(279,11879694480),(280,36574359970396518425747503),(283,2028404386284037923462673126932486),(284,136355885326525),(287,11289920813158069854226),(288,11289920815357093109778),(294,8929066404873313271962),(300,2434171435411844410366175868420162),(307,1117026313418776754),(321,516126),(348,129207784571087),(355,4929185147266629178895266338005040),(357,3357586677030984171551),(368,545000979813539888),(372,66527701721141),(380,12685099164),(381,136355079921832),(387,1121529911972421813),(388,455617246871821255080178737194),(389,409860003831472142),(393,8670983144970466771151),(409,12470512451469747757074),(410,14794739153262386675778),(418,9003105606939157643476),(423,12027664488512367419398),(424,8929206035155875651785),(425,6612337908430164117279736798462024),(444,1094502817254269129),(448,2332724719933924086383570313297926),(449,4058770143805031686186),(451,1058459725644046478),(452,6693467548053696636604553487810630),(474,15906209933),(488,279256165937053721),(497,3579091739247462580241),(511,12416573609),(512,481935193277063182),(515,247615514129579597174357114886),(516,75264598406563314047271062),(519,517963990832963654),(520,12470512451469814947858),(521,12470512453668838203410),(534,1094503916765667511),(540,1094503917571219669),(545,73752592536779443454320793),(551,36574249222369283047620663),(569,122408203798455938494070850),(573,1094498417932353582),(589,3948026620171965292614),(592,1013429225385042039),(594,1049465170907709608),(596,4280162597888548659282),(615,436899197137166362),(629,123160135155868),(630,436900846807285777),(634,4353868498943659786262),(635,64877696245822),(637,517964540790104138),(643,117571578160276287869534238),(659,194620672491619),(660,194621209362531),(661,194621209395299),(663,15705358563),(664,16242229475),(665,16242262243),(667,36574323072387726801436706),(676,4243246590093725286470),(679,4058752127206894788655),(692,103915862720668),(698,128108541313192),(699,136355079848104),(701,545000433077649461),(707,436900847076179993),(708,53332421525578),(712,119309226336310),(722,15906717900),(723,15906717868),(724,15906472108),(746,1526756559844163590),(753,1094498968359288949),(757,1067482319471370445),(758,103915862761628),(759,495422350444281870),(761,13724918087124272185396),(764,133606435250206),(765,134706416484532),(766,136355885252788),(777,117572463712091412198244406),(779,8929282601847367581903),(782,544986138419888185),(783,66528238952536),(786,545000433010802744),(787,1040432681274720431),(790,73450729886136926427529384),(793,15638143161),(808,1751936541212688390),(809,7181402172),(810,14315123789751604543522),(811,1823994135250616326),(812,1842008533760098310),(813,15089887040847405711394),(815,3252489),(816,3318025),(817,3350793),(819,3186967),(820,14499591230488700059682),(821,14647165183078376472610),(822,14499591248083033849922),(823,118479158076802384079274038),(824,113811198918822),(825,3186983),(827,247606446115881703097323814946),(829,3350827),(830,282280554205729115229634494482),(833,66524144877606),(834,9187573052624927908041),(835,123314861355260900778098742),(836,73450582312183786861117594),(837,299616854498445912446888902690),(838,1117026313418997970),(839,15052993570294320398402),(840,3187015),(842,1103511116020621519),(843,3318091),(844,32039412254177977467813894),(850,3219811),(851,391843406298734618),(852,114363102478481),(853,436899195593678862),(854,481917598876016666),(857,53331616153614),(858,297140974714950986839901093940),(860,414381198463688735),(861,133056746512539),(862,517972787932676158),(863,102266997989527),(864,133605831188693),(865,3948026620722459328591),(869,8006855317922267128010),(915,1058466322915647630),(929,824256049930616982),(941,71636529436903901433528456),(943,27505977261037230997348369),(946,133055538471123),(947,129206576603278),(948,517974436596080702),(949,1058460275534569670),(950,129206576603281),(952,8375353294700285845542),(1027,1094495120471548102),(1028,8412701700842472407194),(1029,11678122033),(1030,423382350740144198),(1031,53331616153670),(1032,15436726383),(1033,126453434671120),(1034,125359158403281),(1035,113813011112078),(1036,129758144315579),(1037,15436464239),(1038,33247747651866065744683025),(1039,279253966376927249),(1040,1013423729169260689),(1041,3468397745861227175958),(1042,9150566947541339611158),(1043,114363102478507),(1044,1040449725382910157),(1045,932357836364963985),(1046,56523849531263103133171773),(1047,34088618819601),(1048,545000433883349047),(1049,8264979067335235330075),(1050,1094503917638443206),(1051,129758144315535),(1052,1026940026482163865),(1053,12215238719),(1054,544987784935637017),(1055,53332220182559),(1056,423355959239426062),(1057,1035907085978312785),(1058,79171347423262),(1059,8486326530506415726742),(1060,64878099021886),(1061,3959816224),(1062,1058466873409683663),(1063,545000433883349017),(1064,9150625517433353994438),(1065,1094495670428688586),(1066,8523422700980246069390),(1067,8412692695292820635790),(1068,3357699267022003896351),(1069,1040449725382910150),(1070,1026937277300465809),(1071,584376615431939793531317059724),(1072,770176016668516450),(1073,1035945575932575886),(1074,1058448728514674830),(1075,6309281903255759478822),(1076,1094478076094898346),(1077,34088618942496),(1078,3579078225698459410463),(1079,114363101986887),(1080,65892212958506342685278240),(1081,1058439924568932382),(1082,101167351095319),(1083,12483739711),(1084,126458199482487),(1085,136354878636151),(1086,9187568539678377894089),(1087,1382641371768307718),(1088,136355079987377),(1089,136351656632407),(1090,136353804632183),(1091,71335036004909221902876815),(1092,136354878374007),(1093,8412701699742960402574),(1094,120960977592518),(1095,1040440377856114857),(1096,1094498968359354550),(1097,3947882487389555646478),(1098,15033565217),(1099,12483674175),(1100,8043712770668483002454),(1101,1013423728900579470),(1102,114363102503054),(1103,3959881776),(1104,495430047025676326),(1105,118211527385238),(1106,4464643551073793523750),(1107,129758144102575),(1108,436879402505281550),(1109,133605831123122),(1110,34088820342816),(1111,1044962122311065775),(1112,32988570320927),(1113,32989308649504),(1114,14631485535),(1115,86322065391674),(1116,1035927981598662798),(1117,8412728729038447321295),(1118,1040449725382910154),(1119,1026944424327389391),(1120,14362984543),(1121,14362075215),(1122,806178422186795034),(1123,1117005969500332110),(1124,117659958960158),(1125,96768768712846),(1126,1117010367546572857),(1127,1040432131183337622),(1128,9150593984536427307062),(1129,1117015865104793657),(1130,1117015867252465760),(1131,963869287847886934),(1132,14315123807345938333762),(1133,1117010367815278650),(1134,136353804115998),(1135,136347428249630),(1136,136351656632350),(1137,13825335326),(1138,69823878640316744065187990),(1139,96218677297307),(1140,129207784317098),(1141,120960977592474),(1142,1491007),(1143,1035946125889749142),(1144,133606032556210),(1145,16309330098),(1146,7933050325029493072014),(1147,12617998514),(1148,1058448728581857446),(1149,1062978718233223343),(1150,1117015865104982112),(1151,1094504467595583658),(1152,941305654609109024),(1153,1094503917571162290),(1154,968388282987126926),(1155,4243174525901812195354),(1156,14832607381),(1157,117659421892654),(1158,13960339654),(1159,15369683039),(1160,113261375381550),(1161,120960977617103),(1162,15704383518),(1163,1044962120432017583),(1164,1040432130981970062),(1165,1040443126635159694),(1166,7896143326083057901743),(1167,8929260079443331440723),(1168,128656685785118),(1169,74962366992199753001402566),(1170,1425471),(1171,136354072559711),(1172,136353267253343),(1173,136353804124255),(1174,1094498968963571890),(1175,1089999759597133854),(1176,8634085096041432768608),(1177,1094498968963571893),(1178,116560246309013),(1179,2028404386888390116774549011972102),(1180,8265123215508995563547),(1181,16309330130),(1182,102816149790862),(1183,113812004274351),(1184,4058499894839288782862),(1185,133055269232743),(1186,8265118739953760731278),(1187,15704899695),(1188,8486488679886492393677),(1189,118211460325577),(1190,123159933321309),(1191,129206173802669),(1192,15906513068),(1193,123159598211216),(1194,120410483581070),(1195,34088618819613),(1196,4353823445353052389407),(1197,4243030393119402549274),(1198,792727553399988360),(1199,60480320978986),(1200,136351858475181),(1201,7785504860),(1202,4353954082180724908087),(1203,60480320782378),(1204,8966135553749580988598),(1205,102816753819802),(1206,1089973926376104090),(1207,247613398103517356855681761286),(1208,247607957051759260403119570950),(1209,2170465435547780508135207559380998),(1210,1049405241550602296),(1211,136347294523422),(1212,1008927826727501980),(1213,97310940299296),(1214,103908010033184),(1215,97310940266528),(1216,136349642858551),(1217,120960977658069),(1218,7600878266832736665632),(1219,1044962122311327951),(1220,3959685137),(1221,9150634526281875988646),(1222,15772434587),(1223,1058466322848465038),(1224,121509928083611),(1225,15772434575),(1226,33249260347934903160397838),(1227,544969643463671840),(1228,1040432681274695830),(1229,8080619775119255486618),(1230,96218408665131),(1231,1058448728581857422),(1232,517946396499173414),(1233,52230829309984),(1234,4353949569234174959671),(1235,8080642289268698595479),(1236,4353683833214512390169),(1237,968388282986971311),(1238,1040455772025569454),(1239,103915594293390),(1240,96218677321870),(1241,103908009967648),(1242,1058466323049865370),(1243,52230560677905),(1244,544992186136723512),(1245,5030639288876911762831380927135806),(1246,68917073721256414755258518),(1247,972895730905194646),(1248,1013428127551529110),(1249,1094495120404332698),(1250,1040449725315760270),(1251,13960339611),(1252,8412728729038447386839),(1253,1058469622188753101),(1254,545000433883340856),(1255,8412710711340798935190),(1256,8412710711340798976150),(1257,968388282987135177),(1258,99517681959056),(1259,1026944424662982860),(1260,545000433816191058),(1261,136351858401432),(1262,120410617782426),(1263,1026942225236975816),(1264,1026944424931451080),(1265,35667591841220652035432503),(1266,120960977617099),(1267,14765744338),(1268,133605428519127),(1269,7969961829225159319755),(1270,8486475169637500305608),(1271,1022377595801264202),(1272,3948031106177258872846),(1273,126456253759655),(1274,1035928531555958934),(1275,4464575990481776205871),(1276,4928925150844233405804474259660838),(1277,1094477526070509718),(1278,117112015798416),(1279,1094477526070542490),(1280,1022381994384711762),(1281,59379735289885),(1282,73448811005867911578877978),(1283,1040450275608510671),(1284,119311374598343),(1285,113812742299790),(1286,1094495120471548054),(1287,58830449500239),(1288,1094498968963555482),(1289,32438814507037),(1290,1058466322915647686),(1291,1117027413668823244),(1292,8966104026902922125513),(1293,6715263390866586460175),(1294,6715398548333900587023),(1295,8154384215269987958920),(1296,93468153200689),(1297,100062068129825),(1298,1094498968359362743),(1299,133056142303399),(1300,481935193209561117),(1301,50031738896415),(1302,544998784213172286),(1303,127007620407462),(1304,995380736109011026),(1305,2393609092689340831520927024373787),(1306,73752592532275843088703636),(1307,531483586009358398),(1308,7181451338),(1309,62871485144761566481203340),(1310,109413823348873),(1311,4390761989290101833751),(1312,102266795696182),(1313,1026944424662892697),(1314,544757696257672149703024877708),(1315,134702725243050),(1316,2914864804417272758289),(1317,3468253615829677219862),(1318,486447590205251631),(1319,5756068777307792465944),(1320,515043509127709532471063355532),(1321,1040449725517127830),(1322,53332421459994),(1323,544996034964340798),(1324,1099011914909311159),(1325,28412671625748202878320657),(1326,102815746965565),(1327,3468343687822224572433),(1328,914282407577477202),(1329,63777781809181),(1330,127008023118031),(1331,7453250304037310570638),(1332,1094503914618151066),(1334,53332421574688),(1335,126455716888743),(1336,16442556508),(1337,74962366992199753001500882),(1338,436900846807285789),(1339,1062978718636040394),(1340,8486475169637231820950),(1341,1117026313418735794),(1342,129758144315567),(1343,4464643551073793753158),(1344,1026944424327372998),(1345,53330273828889),(1346,66527366496326),(1347,3800457151938784780310),(1348,8412701696994047139994),(1349,1094477526137757862),(1350,436900847008612369),(1351,534854176828936409132123234440),(1352,8375353294700285845574),(1353,1117006520397512823),(1354,69521536631065378811396296),(1355,8486331036855090659496),(1356,134702725243058),(1357,118761685827607),(1358,544992186338041935),(1359,436883252742389791),(1360,1842027227269890082),(1361,103366643802266),(1362,3959832618),(1363,1058466873409659034),(1364,1013428126947156118),(1365,119861331804371),(1366,11476099122),(1367,299611716047077597278728847394),(1368,120410617757883),(1369,3468402267056396263455),(1370,391843406298734606),(1371,544998784011821085),(1372,1044962122311065769),(1373,1121523315976364201),(1374,8560329705974331457736),(1375,1121529913046130869),(1376,1058470172011749578),(1377,531485235679551550),(1378,128108541313191),(1379,103916332564659),(1380,1121529911972389045),(1381,15906611372),(1382,3468402267056396263453),(1383,133606502392039),(1384,15839617250),(1385,109407917170762),(1386,544969643799085081),(1387,119858445148206),(1388,30239724142617),(1389,124801751146575),(1390,109962371203209),(1391,409860003831472150),(1392,15234588746),(1393,119303521820704),(1394,3578947591070816616470),(1395,1040455773166624934),(1396,1035927981598785678),(1397,495447641896239159),(1398,133603280773303),(1399,1116992766971658265),(1400,544996034360098871),(1401,1094478076094898330),(1402,53332488609824),(1403,64987511112390551941013536),(1404,129207784677578),(1405,1094503917571113162),(1406,7785381917),(1407,66528171843672),(1408,1058470171944542412),(1409,436900846270414877),(1410,4353954082180725170263),(1411,8929061902373466046630),(1412,252563344724350999822212415494),(1413,64878367457342),(1414,517974437200117822),(1415,1058472920455176334),(1416,698105774689484831),(1417,50033282244637),(1418,7785007935948780691535),(1419,950311204596441162),(1420,66528171884636),(1421,534855080313180304322830393418),(1422,8929206035155875692742),(1423,79168125919262),(1424,1116955935680987166),(1425,806209212203679826),(1426,1121523315976626377),(1427,1094504467595583690),(1428,1040450275608436886),(1429,972895730301067417),(1430,73148129640483477639520461),(1431,120960977551517),(1432,129207382007965),(1433,129207382007995),(1434,7674566195825435836552),(1435,66528171876444),(1436,1040450275608510665),(1437,7785381947),(1438,1094495120404332701),(1439,129207784521915),(1440,130306826453197),(1441,129207784669403),(1442,127008761258150),(1443,53332220174368),(1444,74962440756647601322213550),(1445,136355885252797),(1446,1089973926376063130),(1447,7896134288640320413774),(1448,103366643761309),(1449,129205234262173),(1450,604188189532360959076615028795),(1451,8120655913),(1452,4464643554372730945585),(1453,1058448728716075162),(1454,8929264583050610270409),(1455,101708986810400),(1456,1026942225773822109),(1457,262473513392659557448776220706),(1459,8560329705972183711912),(1460,1089973376687325334),(1461,1094503917571096746),(1462,1121523315238314134),(1463,1121521666105204940),(1464,1121523315976560841),(1465,134156727894067),(1466,990912328505090250),(1467,113813011087505),(1468,1121521666105114777),(1469,34088887255057),(1470,8929215044004330766538),(1471,15620234283016632912183898308027228174),(1472,8412706209940329005213),(1473,5571353593511147724826),(1474,134706416484541),(1475,65288783422205408773849233),(1476,123709353738286),(1477,13623976034),(1478,1121530463204868153),(1479,7181402171),(1480,1121529913046376658),(1481,1040451924875935951),(1482,66528171753532),(1483,64987068390544330132832306),(1484,1842027226665984034),(1485,75264635327071961598066839),(1486,1026942225639629000),(1487,13893156945),(1488,9150625517433354133702),(1489,1121529913046393045),(1490,113261912383542),(1491,1067478470241165512),(1492,1094495670428672207),(1493,120410416423054),(1494,517963990832963606),(1495,129205167079578),(1496,33248374904215516744073247),(1497,114363102478511),(1498,1026924631440031901),(1499,34088887377952),(1500,123615100291544634567647238),(1501,122407096840658888262115334),(1502,1026944424931295389),(1503,1058459725644292241),(1504,279256165467283485),(1505,102816485294234),(1506,819754099772031030),(1507,8302030241399103266870),(1508,8670879537985821458572),(1509,1058449279075868826),(1510,113813011087535),(1511,128655075172406),(1512,124807925784691),(1513,932341891634348177),(1514,1121529913046163637),(1515,1040428282691272873),(1516,481935191867514909),(1517,3948026620722459303962),(1518,3357586662186302021646),(1519,8523422699330979070151),(1520,8523422700980582056135),(1521,127007620407335),(1522,6161707950666083065870),(1523,8523413693780991590574),(1524,8929260061856581927062),(1525,1008927826593251472),(1526,32989308641312),(1527,125908511481958),(1528,1040451924875927694),(1529,11878752288),(1530,75264635318065311360942248),(1531,1067464173972308110),(1532,1058470169796755610),(1533,495430047025676302),(1534,8929210537655118815386),(1535,6161707950666083065898),(1536,914324739983245419),(1537,129207784661194),(1538,133055739773139),(1539,8486511180284925698087),(1540,995409880751382670),(1541,279256165400182801),(1542,128108541427911),(1543,8597218685024632193230),(1544,126458401571015),(1545,66524413354032),(1546,15435948062),(1547,129207784546474),(1548,79170139185167),(1549,113259361722383),(1550,8265123242996249772064),(1551,28412671625756449282711574),(1552,3468235601431167705102),(1553,60476293988366),(1554,123155772080189),(1555,981902378725728346),(1556,1089970077414260850),(1557,837768498281513018),(1558,96768768688283),(1559,846779546095444138),(1560,133606165790750),(1561,127001244287006),(1562,842273747780321437),(1563,6899915550115629490349),(1564,4353954082180255375410),(1565,133055739805907),(1566,58829979484189),(1567,98967590600734),(1568,7181393949),(1569,8375664084311025746090),(1570,58830382391356),(1571,1040455773099507878),(1572,1094503917571063974),(1573,1094503917638443174),(1574,1121521114201645228),(1575,101716571013289),(1576,121510666354899),(1577,842269349196808334),(1578,9150566928848098377817),(1579,282281160255261575416230772770),(1580,119857237205085),(1581,1089984367642452046),(1582,1089950282781990928),(1583,977347647512674360),(1584,1094495120403939471),(1585,133605361377451),(1586,833262699832221838),(1587,1058470170803527855),(1588,119858981978175),(1589,121510666248348),(1590,1053965464550211644),(1591,15704367134),(1592,972895731106365592),(1593,4464643551073793753126),(1594,96768768688273),(1595,102816149790865),(1596,1026944424327389329),(1597,842270998598623402),(1598,123705259655192),(1599,4353949569234779168818),(1600,990912328639144093),(1601,119853277749278),(1602,1094503917571219657),(1603,8523233530552564129959),(1604,8929233021562488823895),(1605,1121523315976249510),(1606,11812593830),(1607,74961924229792541808378024),(1608,6863017556719449718934),(1609,129208119345182),(1610,1121524412602171542),(1611,9150679559526484951190),(1612,129200267509790),(1613,129200737411102),(1614,128104850071694),(1615,109412682432649),(1616,927841585306673206),(1617,1058460825156141226),(1618,279255615845687325),(1619,65288783476248604570755208),(1620,7600878243190485016591),(1621,119861331779735),(1622,134706416558269),(1623,517963990765748250),(1624,436899747497377824),(1625,3758481440),(1626,531485234471354399),(1627,73450914556265487358607560),(1628,8670996655768945770638),(1629,66801232180508277658476742),(1630,73751338014049648795418772),(1631,129204428857486),(1632,1925349),(1633,11812593819),(1634,62871780211568413543907354),(1635,1117019716348870822),(1636,1058472370967756987),(1637,1008919575893114961),(1638,1053967119656853683),(1639,129207784276138),(1640,1116991675178483832),(1641,1058472370632253582),(1642,8634098664021563957402),(1643,1089988765688963158),(1644,65893172265768714760347677),(1645,968375087236792473),(1646,9150679559526753444023),(1647,614091710363008705866069606569),(1648,8412728729038313152669),(1649,136355684065397),(1650,124806650757288),(1651,8412557571359201657000),(1652,134706416476340),(1653,1116992770998689846),(1654,111613048217770),(1655,1058449279075877039),(1656,1099011914909573335),(1657,53331615809565),(1658,990912328102273181),(1659,1098993769745629214),(1660,8154447287659701821638),(1661,7181402141),(1662,129207314825403),(1663,1058467422024335530),(1664,68915671624569631903293594),(1665,927840490828922958),(1666,12684451932),(1667,103366643761295),(1668,32989308600346),(1669,128658296397871),(1670,102816283967549),(1671,1103498469489172659),(1672,102266259095598),(1673,981870484633411611),(1674,539789008703657911865865134094),(1675,481917598943272974),(1676,486447588594638895),(1677,8265123242997524987979),(1678,3948017612972643278879),(1679,1035927981665935528),(1680,1089997561647743031),(1681,963853886832238615),(1682,4243030392569445408790),(1683,13825204315),(1684,6862891406993494630427),(1685,963872585039691799),(1686,963870386016215063),(1687,3947868970543292342289),(1688,1008905284121591904),(1689,1035926881885814886),(1690,8966144560948835467414),(1691,1094495120404390089),(1692,8966167083895043580058),(1693,4058639521273291726862),(1694,337600487870297367004769171055222584754224),(1695,64878568783931),(1696,35666521691354353029660703),(1697,10048938883754731715258243558865563937642545037318),(1698,32989308665882),(1699,129758144315547),(1700,1094498966815842487),(1701,68613513974664914764382374),(1702,279256166004154393),(1703,279256165937045529),(1704,136901614280855),(1705,8265069139324829949967),(1706,355810761995763743),(1707,4543799557155107736773363735101585),(1708,3468199572634148716561),(1709,63),(1710,516143),(1711,133055269232695),(1712,123153222058046),(1713,4746653354682745509547569660157966),(1714,128656685785135),(1715,101716705263788),(1716,58830449238063),(1717,62870562861605474578579596),(1718,126454038577185),(1719,1099011913835569335),(1720,3800452665383265624078),(1721,8744693534779314937998),(1722,6936696433977169379421),(1723,644064778452729887),(1724,117654254436385),(1725,129207784661162),(1726,7895643359994704265264),(1727,129207784399023),(1728,1058470169864003759),(1729,8670987645818763919421),(1730,8670933588330389618716),(1731,1090000317608280159),(1732,73148683074330880008634430),(1733,68312204856963839812345942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563736,get4 s2563736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc921e0cb990d6d 0x356c09046b79af2 0x29ae4a1864a8243 0x21225b2cd791095) (w 0x3636090864d019e 0x5bc66780351991 0x17d420e4d8f8c5a 0x1de452c8a251b1e)) (q (w 0x35fc6c6860f1286 0x1adc1498b650f1e 0x19343e285430a46 0x34fa6c7c7cd0242) (w 0x94c0e34d91819e 0x1ac433d8b991b27 0xc846c686070a56 0x360c6bf8d790f1e))) (q (q (w 0x363c10f82230ec2 0x148c3a587c70f9a 0x14ae090864d0f8a 0x1e3a6c7c64d1ac1) (w 0xc8c42582df15da 0x363430787791af2 0x1f3c090864d0f8a 0x1ad26c6c52b0a4a)) (q (w 0xc8426b84d504ae 0x36562cd86530c72 0x365e26b84d50d1d 0x135412b83c10be5) (w 0x36521e0c50f0c72 0x1e8c19083c107d2 0x35e42cd874b0f8e 0x1e3c0eb8c2e8783)))) (q (q (q (w 0x1d841e082df05ce 0x14946c6821b043e 0x1f1406786150a56 0x4866ad81210c9a) (w 0x333a295c5e716e5 0x76c66745f38376 0x2d5c150865b03c2 0x148c3a587c7113e)) (q (w 0x48429386b10f9a 0x2dce3c7864d0fa2 0xa8432d81bd0611 0x227c5ab8293119a) (w 0xb9c5b987610b62 0x1ac43a587c70f1e 0x19343e881210a4e 0x2dce0ee8cce837b))) (q (q (w 0xa94150865b03c2 0x1f34291874b0f8e 0x1f4409085270d62 0x7241014d8d8c9a) (w 0x196c0ce8cc702fa 0x363418f82ed05de 0xafc6bf87610b62 0x148c3a587c7037a)) (q (w 0x1ac433d87cd0f96 0x6f632681210a4e 0x92453d81dd148d 0x166456841c994b2) (w 0x2d965b287c49b1b 0x5d46674d95837a 0x8d4162824b0376 0x36543c74d998bbe))))) (q (q (q (q (w 0x8d40bf86829b2b 0x36120bfc5df0ef2 0x35e419182df05e2 0x17fc0e487ce9b0b) (w 0x36526cdc7d1110a 0x1f340de87c51b0a 0x365610f8760837b 0x364c1904d9d9afe)) (q (w 0x87c1118b991af2 0x1d2c3e3864d0f8a 0xba26c9c2e70cf6 0x2e6434582a116b2) (w 0x1d2c3e38b570446 0x1ac40de8d930fa2 0x3232174c1210a4e 0x36743c7468b8326))) (q (q (w 0x6f43e6852305d2 0x364e2e38b0685d3 0xa543bc866f0326 0x9446bc83210526) (w 0x1f1410f8b990ec2 0x1d2c3e386150c9a 0x1a2c3e5466f8f96 0x19bc4428d950242)) (q (w 0xba46ce878f05ce 0x1ac435281bd0436 0x48429187cd0a4e 0x19340678b0a837b) (w 0x17a42f88c5685d3 0x88c11286390cdf 0xb1c32546a58b36 0x148c163c63919ae)))) (q (q (q (w 0x1f442cd85ab05ce 0x1f426cac1bd05d2 0x1f1c6ca82e90d4a 0xb9c0de81210e96) (w 0x362c31c4d958f1e 0x1f44291831f119a 0x6f42cd8d9505d2 0x4843a587c70d4a)) (q (w 0x1a960de82e90fa2 0x335c337856d1a79 0x1f44291874b0f8e 0x48435282ef05d2) (w 0x36760de859b0b56 0x1a8c13f80bf0909 0x22bc32d817d0ef2 0x158c2b5856d0aba))) (q (q (w 0xc6431186210856 0x1f2c291874b0f8e 0x64c4c540bf8242 0x18da242c68b115e) (w 0x14242cd87d1017e 0x23341928d9d0c9e 0xba429187cb090a 0x6f435282ed05de)) (q (w 0x5fc33740bf8242 0x1f1c2f38cd71b16 0x5fe09085230e96 0x13441dc81230a0d) (w 0x5f43478abd040e 0x156c32d865506d6 0x15ac2b685210aba 0x1884237842b0ac6)))))) (q (q (q (q (q (w 0x148c09783190c46 0x16ac325864f0a12 0x1d840bf8637098e 0xba43e8859b017e) (w 0x365435282ed05de 0x1d2c09087cb037a 0x107a283c7a30f8e 0x32042e38115012a)) (q (w 0x1ac445a852901fa 0xa94379865b02b2 0x131c2838325054e 0x193c3a587c70c6e) (w 0x5fc2d5864b0b36 0xba43e880bf0ec2 0xb7c17682f10e26 0x1a941778121037a))) (q (q (w 0x1c0c540bf9b2a 0x33d20bfc203040a 0x160c45a837f09be 0x1d8461781bb0c96) (w 0x193c2d5859b043e 0xb7c178871305d2 0x2fc10d81bd1b2a 0x121444240bf8d4a)) (q (w 0x172412b8c568317 0x894190863904af 0x1f146bc8d7d0446 0x1d2c3e3818b0c9a) (w 0x2fc09087cb0a46 0xb9c283c1bd0b36 0x196434345638f1e 0x1c2e58277011a)))) (q (q (q (w 0x224c10182c50592 0x4843a587a30c2a 0x87c17380bf0c7e 0x18e2003c1bd0386) (w 0x15b618f856b8c32 0x1d8410f80070fa2 0x2fc3c782e70ac6 0x1de2003c1bd0b36)) (q (w 0x95c3e7829714b2 0x1d2c3e385e70b92 0xb6212bc1210a46 0x1f0c07e84c31802) (w 0x95c31b84c7099a 0xbc417787130d6e 0x19343e28d7d05be 0x6f42cd80bf0c7e))) (q (q (w 0x18c414541bd800e 0x2aec457819319ce 0x1ac4294860b0ef2 0xbb46178b990396) (w 0x6f410d850705be 0x1d2c3e487c70316 0x2fc09087cb0a46 0x87c0de4121800e)) (q (w 0x29ea090c1210ec2 0x1f3c52c82491532 0x4843e888850bfe 0x356c05f8523000e) (w 0x35e46c18322800f 0x160205fc64d0f8a 0x64c623805f133a 0x75c63d41218b56))))) (q (q (q (q (w 0xa2c0c688d7037b 0x250c5ea82491a92 0x1f2c425878f1616 0x2fc3e6859b0242) (w 0x193406787c51af2 0x335c31c4121800e 0x360c56885991a7a 0x1f2c2b285ad10f6)) (q (w 0x95e09087d1090a 0xdfc26384bd0f85 0x28e459b8405095e 0x1f3c66b864b0952) (w 0x1c12b87cd1376 0x12143e585ad10f6 0x1ada090c1210fa2 0xc8c1768677052e))) (q (q (w 0x1c3a587c70b02 0x166c2d58d7903f6 0x35e405f87cd1096 0x2fe3bc864d0f8a) (w 0x1e3c2f38d9919ad 0xa5e6c1831e84af 0x6ec16c80fd1169 0xbc4389864b0b02)) (q (w 0x1e3c18f84af85be 0x16ac2cd8507913e 0x221400382970f9a 0xdfc35c4297817e) (w 0x2fc46682968ac7 0x2a2c53540bf8242 0x9c4101817f02fa 0x1f0a090c6550ce6)))) (q (q (q (w 0xdfc07480fd14aa 0x19343e2859717f2 0x80c0cf8120852f 0x1d2c3e382970376) (w 0x1c4c149864d019e 0xbb417882ef0f1e 0x35e435b83231096 0x1d842d8864d0f8a)) (q (w 0x1f442d882c68243 0x7246c442c79b1a 0x16c416385c98f1e 0x1722163c1210ec2) (w 0x1d842d882c705ce 0x16642b642c78242 0x1e3c17387d115a2 0x2fc09082c71b36))) (q (q (w 0xb1e6be87c48243 0x5bc0be8867199d 0xb1a2e4cb670aba 0x16c46c742c78c9a) (w 0x74c46b45cb8ec2 0x1d842e482970ae2 0x183c6af87cb17aa 0xbc43c787130b96)) (q (w 0x1d842d882c705ce 0x2a9a0e9c7790f9a 0x230426f829781fa 0x1c4c32582c7916a) (w 0xc7c44f82f10f1e 0x221432787610b62 0x1f3409081d3119a 0x166c31c4121817e))))))) (q (q (q (q (q (q (w 0x35a43c78d8b095e 0x166c6c787d1000e 0x48405f87610b62 0xb6407c871283a7) (w 0x12be19182df05e2 0x166c00385810376 0x1f146bc884b0f1e 0x29ea2e4c5b10c9a)) (q (w 0x296412485cb948e 0x35a42c0878f0376 0x1f3c2cd85b1000e 0x74c2e487d10bfe) (w 0x74e09080bf0ec2 0x1c17488cd0a0d 0x166c05f87610b62 0x12ba311c1d30242))) (q (q (w 0x172444244af9af2 0x1d8409081d30c46 0x19cc0bf40bf817e 0x8c43e541218caa) (w 0x74e02f886482ff 0xa2c118c293063d 0x172666b85cf046a 0x64c311c1db0ce1)) (q (w 0x16bc3e587b10cef 0x1f3a343c7cd0b5a 0x1c29681930b92 0x47c14545c985ce) (w 0x5f4425831f0526 0x47e3e585650a96 0x1c173864b0b92 0x23022e4cd8f0fa2)))) (q (q (q (w 0x1a8e0c981d383a6 0x15942a5817d03a5 0x1c32586a30f96 0x17243c78d8f0fa2) (w 0x74e3b087cd0d0e 0x1f442e4c64d16c9 0x8ec2e78cd70d0f 0x1ec2351c7cf000e)) (q (w 0x1c4a352c5af0c46 0x133426c87c3052e 0x17436a4297898e 0x143c1ee83eb07b2) (w 0x35e43528a27052e 0x14b42d787b10c8a 0xa5e05f85ad0f96 0xb54352c2df063d))) (q (q (w 0x233466b85cf046a 0xa5c3e2864d0fa2 0x1c351878f03b2 0x1f2c29687cf0ef2) (w 0x1d843e680bf0b5a 0x259214bc0bf03a6 0x227a351c7cf19ae 0x192c067864d119a)) (q (w 0xbc416387128d6f 0x3584325831f058f 0x1e3c6b0864d119a 0x2fc0e982970d6e) (w 0x48c39841d38f9a 0xa4c145817d040e 0x173c11a884b063e 0x1f4400387cf19ae))))) (q (q (q (q (w 0x16c432580cf0c9a 0x14b408f412385ce 0x1f4400382e70246 0x16c432580cf0c9a) (w 0x48e67e88b4823f 0x48a14bc2c7019d 0x1f3c66b85cd080a 0x33c32687d1000e)) (q (w 0x8c454541238f1e 0x1f2c2b2854b02fa 0x1e3c14b81230a5a 0x33c32687d1023e) (w 0x47e2d880070c96 0x1a8c3c78297063d 0x33c32687d1000e 0x48c296817e8247))) (q (q (w 0x33c32687d1119a 0x1de42d880070c96 0x32ca08fc0bf023e 0x47c0e941238526) (w 0x14b43e5411f8f9a 0x1a1a0bfc60f1abe 0x1f320e9c7cf0bfe 0x1f4432687c51b0a)) (q (w 0x1f3c2ff81d30f1e 0x14b42e4887a83a7 0x23da118c7cd03a6 0x1e3c124832305be) (w 0x19343e28d790462 0x1de40e9852d10f6 0x1f3a0bfc7cd02fe 0x1f4443d85ff0a5a)))) (q (q (q (w 0x2fc0bf811e83a7 0x16ac0038506823f 0x17c460417f8b36 0x3fc45a42319232) (w 0x35a43c7824905ba 0x5fc46682310ec2 0x192c17485810376 0x14cc2d580070b36)) (q (w 0x2fc08f85790a5e 0x8c602483d882ff 0x18643e2864d0fa1 0xc8c44f86391af2) (w 0xa5e3c7859b05ce 0x221443482df0ad9 0x12bc3e242c78fa2 0x16040dd82c70c9a))) (q (q (w 0x14cc2d580070b36 0x47c0bf82970af2 0x17465f40bf817e 0x1b5410d85af0f62) (w 0x2fc10f8761044e 0x47c3268d90823f 0x76463a417f8f9a 0x86c0bf82978f1e)) (q (w 0x89c36a821f0ec2 0x1f320bfc7cd017e 0x1a8c3bc411f823e 0x1f42163c7d1000e) (w 0x361c69f42e98c42 0x141e12b8620895f 0x18e22b6c78f05ce 0x23342b685c304ae)))))) (q (q (q (q (q (w 0x2fc10f8761090a 0x95e3c782e70fa2 0x3e53f800f0a95 0x19ac11a8679038d) (w 0x71e2f385f10bbe 0x19543398565001d 0xba42b6c2a1001f 0x1d2c3e38271038e)) (q (w 0x87c1128223000e 0x47c25782e7017e 0x5fc3e885650f9a 0x71c4668506838f) (w 0x1f3412b87cb0aca 0x1e3c173817f0fa2 0x1f4408f800e838f 0x88c10f822502fe))) (q (q (w 0x1f1c3a58007017e 0x5fc3e885650af6 0x9c434587cb0ada 0x86c003874b0f8e) (w 0x87c3b082250446 0x5fc08f87d1017e 0x5f45e987b0801f 0x1c53f854b068e)) (q (w 0x230c1a742578aca 0x29fc2a58257030e 0x2e643498565000e 0x87c3b0821b0be2) (w 0x34fc3bc82270daa 0x1f34163852d0f96 0x47c3c7800f038e 0x1d2c05f817f0fa2)))) (q (q (q (w 0x1f2c2b286210f8e 0x3c46682c70a5a 0x1f443e6878f038e 0x2d6431c400f82fe) (w 0x64c29688cd19ae 0x61e3e8821f0ec2 0x5f40c38c730f95 0x764617821305be)) (q (w 0x86c003800f1afe 0x1f3405f821f0ec2 0x3e08f817f0fa2 0xd7208fc993197d) (w 0x85c5a2856100ba 0x16401d8bc882ff 0x1f0c38980fb073a 0x229a0c3c4cd09b2))) (q (q (w 0xb9c0c3863d0b32 0x1f3411386d50436 0x87c3b0864d0f8a 0x1d8410d8297017e) (w 0x2fc11386d5043e 0x74c24241878f9a 0x3c0c3888510f6 0x2fc10f87610f9a)) (q (w 0x61e2d58d3e801f 0x8520e3c05d1181 0x166c0c381c710c2 0x87c3b0821b000e) (w 0x16ac05f82270daa 0x31dc3c74007801e 0x1d8410d8007038f 0x2fc11386d5043e))))) (q (q (q (q (w 0x1f146bc88ac800f 0x1d840c581d38c9a 0x95e00380bf043e 0x1c12b81d310f5) (w 0x1de430583c083a7 0x185432681930f8a 0x1d8410d818b02fe 0x3c11386d5043e)) (q (w 0x2fc18b80070c82 0x62e02c88ca82ff 0x181c32683c10f89 0x5fc3e5887b10f2) (w 0x3c05f81d3062e 0xf020bfc0070c82 0x185432687c505ce 0x171c0038641017e))) (q (q (w 0x3c2bc817f0a66 0x74c345888483a7 0x1d8410d817f0a5e 0x3c2bc80bf043e) (w 0x1d8436a81c7000e 0x2fc10d821f044e 0x3e02f8214800f 0x2b4205fc52d188d)) (q (w 0xe74664417f8b52 0x18ec30c8320838f 0x1e6ad800683a7 0x95e4ed81d71885) (w 0xc8214bc18f1915 0xba617382c785fe 0x18ea1a7c63f12bd 0x4fc4c443c1898e)))) (q (q (q (w 0x1794455841c895f 0x15b610d82148a0f 0x85a2bdc29b05d1 0xfb44a445c38092) (w 0xcec26e8b2c8b93 0x18661758d448bcb 0x1a0a335c2eb1879 0xbfc652467382fa)) (q (w 0x13e627c88228cf3 0xf5a343c2ff12b5 0x212a351c81717d6 0x9dc16246b7843e) (w 0x148c52642778406 0xb9c17f82768de7 0x1d2e17f82c484ef 0x19543b0c0f30ca1))) (q (q (w 0x208e0c186828f8b 0x195a433c6731689 0x34b4398487980a6 0x232e16f86869187) (w 0x233626680f71409 0x165c4c980311115 0x3dc46288cc9293 0x1a7c24348c585fe)) (q (w 0x7c42c9466d8cda 0x23433e469f83ce 0xb1617f82c9058a 0x1f3a33ec2ff1619) (w 0x6d455c48cd8bfe 0x257e0ab811692b7 0xa2a4b2c4c715e9 0xc2a4c5c25d04c6)))))))) (q (q (q (q (q (q (q (w 0x634583499d80ae 0x289e02885ee9377 0x227a523c02f0d3d 0x17a43904a4d843e) (w 0x29fe180864a94d7 0x2a9e2d585ad0ff5 0x1c2a55cc29b0641 0x18244024b0d8536)) (q (w 0x21fc1204b2d8c06 0xbcc17a8bc48483 0x2d66536877a90ff 0x34025b2c1d716a1) (w 0xa4c4bf4bc981f2 0x1ad61f386b492ff 0x2f4e193832b08b9 0x5f410082170141))) (q (q (w 0x9025f5c21b0092 0x17ba046c169011a 0x17e460a4241843a 0x356c3254c01922a) (w 0x315e02f89b0982b 0x164a639c0270231 0xbc438845a38b46 0x2566308895898eb)) (q (w 0x12455a4c7b846a 0xfac1f086d29917 0x16f42dd87ba994b 0x34f62b8855e9993) (w 0x1df26b0c43d1a1d 0x18343c14d69956a 0x8a410a4d798c22 0x1ca26c1c1cb1afb)))) (q (q (q (w 0x2bbc3754ca99952 0x29c37249819302 0x1bd2053c4451a5a 0x63410b4aef94da) (w 0xadc0714d858456 0x112425940e3802e 0x26562dd89949b0f 0x49a435c29b10d5)) (q (w 0x289a6c3c50d1b0e 0xa6c3664a27843a 0xe742c94d898dc2 0x363651b873c9b17) (w 0x1b5a658c4cd1961 0x28dc38f4d8f899a 0x1e9451b87aa9b23 0x1ca455c87409b2b))) (q (q (w 0x361e07b8d869573 0x351261cc63f1871 0x30cc39d4d99846a 0x36760c88b069b37) (w 0x212c16481ff0615 0x19920ffc0f705ce 0xa4c14742c98cbe 0x81c192865f82fa)) (q (w 0x367e1c286dc8ccb 0x368638586050e45 0x368e3e180b10ef5 0x17ba6d2c19f0405) (w 0x6445454da78376 0x36ae0dd8d0c9b53 0x132c28783a30969 0x36b60e882d88747))))) (q (q (q (q (w 0x1dca6d7c2f10e45 0x11c0894db181ee 0x36d65bc80e69b67 0x1f726dbc033076d) (w 0x2540894db989f2 0xa3a6dec4e11b77 0x9cc6aa4dbf8352 0x370e2ff87be9b83)) (q (w 0x336a5c3c2af170d 0x7fa6e2c2ab048a 0xec03e41ff860a 0x21d643a8d449b8f) (w 0x15726e4c3dd0801 0x36dc08b4dcb834e 0x2f7609a8bdc9b6f 0x37360a681550d8d))) (q (q (w 0x233659688cd0fa1 0x32626e7cbff051d 0x12ca64cc60f0c16 0xc7a1c0c4b50702) (w 0xbcc61f4dd18536 0x166c3de4dd385ea 0x1c441798d029bab 0x2c3658687229baf)) (q (w 0x37663bb829b0f81 0x376e5e2829b19a1 0x1de26eec09501cd 0x35e66bc87cb0c1e) (w 0x250c3e586090ff9 0x1d04300873a9287 0x127404a80e09bbf 0x378e0a687109bc3)))) (q (q (q (w 0x371a6f2c23b18fd 0x6a40cb4de78032 0x37ae26687da9bd3 0x37b617b81f30225) (w 0x3545bc803f00f5 0x36fe6df80e49bdf 0x15cc1a04df1855e 0xb2e0e182ca9be7)) (q (w 0x5ea63fc52518fd 0x182c3944df583ce 0x1e0a6fcc73f1bef 0x1e1a6fdc60b0c0e) (w 0x192a690cdfb1a42 0x11dc27a4dfd9112 0x1f7c302877a89eb 0x38060ca8cc69bff))) (q (q (w 0x1caa066c0cd0371 0x1caa701c78d00ae 0x181c3fd48939126 0x381e11086d29c0b) (w 0x1e7a64ccc990e51 0x1c5a704c7730c0a 0x180c3e041338266 0x50c0a986e49c17)) (q (w 0x1bac30786fc9c1b 0x38463eb817a9c1f 0x2c9a241c4830f3d 0x1bb2709cb6b03da) (w 0x136438844838906 0x385e30188d69c2b 0x1ec270cc0130189 0x18343ec4e0b9c16)))))) (q (q (q (q (q (w 0x180c3e14e1b8f86 0x180c38947c38fbe 0x262c5834e1d8e46 0x38866ea863c9c3f) (w 0x44408b843f0131 0x38964c98cd29c47 0x2b920e4c52d0391 0x176c57c4e2781d2)) (q (w 0x164a714c4c3098a 0x133457a4e2b92a2 0x38be3008a369c5b 0x1e7a718c3a7006d) (w 0x1b3a719c7990c02 0x49c02686d701ee 0xfbc44e4e358256 0x16c4e2489d8682))) (q (q (w 0x17fc30087fc9c6f 0x38ee30388049c73 0x1b8271ec0fb097d 0x1c7271fc6df0bfe) (w 0x16c1ec4e418c3e 0x39161cd8b769c87 0x214417d8b9316b9 0xd6c5f789871742)) (q (w 0x5c46ce42fb8a86 0x38e471d87fe9727 0x38ee29e855a9b3b 0x1efa6e1cdc30f81) (w 0x11aa723c7bb0c0e 0x38144004e4986b6 0x39360e18d089c97 0x2822727c35b10ad)))) (q (q (q (w 0x8d433c4e5188c6 0x38421a89349ca7 0x24d605a8cdb08d2 0x1c5272ac0b517d1) (w 0x157272bca4b15be 0x1cc272cc1910362 0x18043f74e5b8c12 0x397e1f586c69cbb)) (q (w 0x398638e860d0e25 0x398e37684790f1d 0x169c2d283ad1ae5 0x3946df801e9ccb) (w 0x2041bb80209b7f 0x1014566437780f6 0x7de0fb83b4959b 0x62a1dac53d1a71))) (q (q (w 0x9c4053418b8452 0x14062808d70814f 0x350224dc4fd0935 0x90c3444d398c22) (w 0x35061808d4e8d13 0x207a546c4f31519 0x5ac3374d4f8606 0x345617f8d148cdf)) (q (w 0x265213bc63f04ed 0x16f45134995861a 0x356609f8d58944f 0x812435c30d10d5) (w 0xbfc6b14d718b7a 0x399e181831e9ac7 0x8da4cbc301132d 0x141460f423782d2))))) (q (q (q (q (w 0x337e0b88cde983f 0x2dfa68fc16f1a3d 0xa0c4494b7f8272 0x2d5617f8b549127) (w 0x231255cc2831571 0x14b42ee44f389e6 0x34e61878d38918b 0x2f6a692c2ff1a49)) (q (w 0x14e43374bdb89fa 0x278e30889e28cdf 0xb2a6f2c6111bc9 0x342c6b142cb85fe) (w 0x2a7e1828a9e9ac7 0x74a734c311183d 0x3446f741d38c86 0xe0627e83809bdf))) (q (q (w 0x1b7227ec02f17f9 0x7b40bd4e6b966e 0x1b5430186e083db 0x385e70b8cd09cdb) (w 0x1cca737c59b0fcd 0x2b7c3c94bd997b2 0x4e437a4e718fa6 0x1b1a739c7330dae)) (q (w 0x293c37241398272 0x293c0988138949f 0x4e61f285008263 0x1e8a73ac6530f35) (w 0x7d46674bd397a6 0x23e60c688f89cef 0x192a73cc193198d 0x4cc39a4e7b9022)))) (q (q (q (w 0x2cda099cdcd0db2 0x17c6694dcd898e 0x39fe02787be9cfb 0x363a54dc3431535) (w 0x13343ec4e8187d6 0x3a1654686ce9d07 0xbea4ddc1711375 0xbee4c38ae70356)) (q (w 0x224a743c0e91491 0x3a2660d873d163e 0x1cac39e8bd90e09 0x2076110881c97b3) (w 0xd02745c0571a2d 0x2747344b399672 0x3a3e360868c9d1b 0x1eea748c41b13ce))) (q (q (w 0x3e41694e938b6a 0x1c140a286c89d2b 0x1e62098c131149e 0x16b43f241458b5a) (w 0xd0c0be88a4949f 0x3c46898732914b 0x1b640288d709d2f 0x2186291886080a3)) (q (w 0xb5274cc3431509 0x5ea74dc28b0416 0x6346464e9d8396 0x3a86012811a9d3f) (w 0x38ae1cd8e2b0ecd 0x318274fce9f02f5 0x31866318215185a 0x32ca65fc059197d))))))) (q (q (q (q (q (q (w 0xec0af4ea3854e 0x1bb2752c08300fe 0x1a2453d4ea782a6 0x3aa61248a690a5e) (w 0x211e124884713f5 0x164c1eb81f112a1 0x76c1cd805f042a 0x257e01d895e9d57)) (q (w 0x334a756c0f91d51 0x3ec5444eaf80b6 0x3ace284864e9d63 0xf5275ac2890431) (w 0x369c16e4eb787e6 0x3ae607c87049b4f 0x186e325861b1965 0x11bc23b8469000d))) (q (q (w 0x35ee0ed8d7a9d77 0xc9275ec1570221 0x170632585110b82 0x3afe0a681430e09) (w 0x1cea760c1430e5d 0x3e475f4ec38286 0x3b1e00c807c9d8b 0x462764c9ff1b39)) (q (w 0xb8c32d4ecb84be 0x3b3e1cb88629d9b 0x29e2768c4410231 0x23bc2108339085e) (w 0x5a40b585d294f3 0x5ae01a882682d3 0x2b0a0e9c2e703a5 0x23a408f48279ab6)))) (q (q (q (w 0xd45fe411f83b6 0x2fcc10a48e985b2 0x74e0e98e329da7 0x1ef2749ce930ff5) (w 0x3a4e74985b30b72 0x3b5639d85b30e79 0x3b5e019802b10c5 0x172e52c80310b95)) (q (w 0x74e3008e8303a5 0x13a2741c84b0f21 0x50c39c4ed98d82 0x3b7617384f29db7) (w 0xe6402f89c310c5 0x1cf428187cc9dbf 0xe5c4048a149dc3 0x1ccc28287b29dc7))) (q (q (w 0xb9c6844d279a4e 0x191422585489dcb 0x1cfc49789770c3e 0x1526124888e8897) (w 0x223e3f78ce30c3d 0x3b9e39c85050f71 0x3ba639d85050f75 0x85c10c81ad1d39)) (q (w 0x1b9428286f09dd7 0x1f6427f873a9ddb 0x1ce427f87d69ddf 0x27c64f8872a9de3) (w 0x218c2818049043e 0x3bce5458399000e 0x99e159828504cd 0xa240b8864d14f5))))) (q (q (q (q (w 0x2e41338ef3032e 0x3b7a0cbc90b019e 0x3b840cb82679dae 0x2bf438641978a5e) (w 0x16c40589f09dbf 0x1c43185030092 0x99c42383991216 0xb720cbc1971dc2)) (q (w 0x65c460426783ae 0x27c644f872a832f 0x1c149821f0a06 0x16a40b7890b152e) (w 0xb426285db0b26 0x17c76b8a691c4a 0x65c2e483971d9e 0x1a320cbc8c1019e))) (q (q (w 0x193474845c98c9a 0x2cec76f490b819e 0x3ec67e85e10bce 0xe7425e84c71386) (w 0x65c20d890b0a5e 0x18d454289289677 0x148c59d85d7050a 0xd5477483790686)) (q (w 0xe7425e84db0682 0x272c4eb8469100e 0x24ec067890b0a5e 0xf4a0cbc1970836) (w 0x12242318379917e 0x1194540490b819e 0x3a0a4e5c0cf082e 0x2a0610f8bd909fe)))) (q (q (q (w 0x2cee37a84ff0dc9 0x2e8c4938565109d 0x272c2ee85c90bce 0x349c77780cf0c82) (w 0x22d405a8b3b1de2 0x11941bc45c9832e 0x249a1bcc0cf082e 0x3bbc067864d150a)) (q (w 0xde4233884f8686 0x148c297839b1216 0x22d47788d270b92 0x187c4934379832e) (w 0x172623784910bce 0x105c1a0838f0d95 0xde477880cf1382 0x46230fc197116a))) (q (q (w 0x5642d381f50132 0x4bc28c8a81076e 0x37c409846cb819e 0xec417c8a81110e) (w 0x16c365852109ce 0x211c56b82450046 0x2ecc4fa89c707ae 0x105c1a0838f0c3e)) (q (w 0xde477880cf1382 0x11a217cc197116a 0xbe42ee80cf0b92 0x22d41bc8eef0572) (w 0x105c4de42f9832e 0xf4a2e4c3ed117e 0x148c297839b109e 0xde477885c905f2)))))) (q (q (q (q (q (w 0x349c0678197116a 0x2bfc39f4197832e 0x140c39d42f98e76 0x159422543798f96) (w 0x2ff2225c92b0a06 0x136c20f461f81fe 0x3b5c06784c50986 0x23040cb88b50732)) (q (w 0x1f2e4f584bc8d97 0x2bfc17c84ff0fb9 0x1cf217cc46f1dde 0x8ca423c7db09fe) (w 0x208461688bf02ee 0x23d45f489b11766 0x105407f802b0062 0x65c06789130986))) (q (q (w 0x1fe2427c3990d96 0x221e3fa87f1166e 0x145c4e389a707a5 0x213c1cc86cb019e) (w 0x166c671863691eb 0x27041a087f10c9a 0x131c26e84db11ea 0x1b2c0cb80cf109e)) (q (w 0x23d628287be909f 0x242e51c892f0a4a 0x244e39e85050f79 0x12a247ac8f50e7d) (w 0x24be1bf84bd080a 0x23d448985e91216 0x65c067864d1252 0x24a2485c84f1dd2)))) (q (q (q (w 0x131c4d3cb370c9a 0x213c48988f51216 0x2b02427c197019e 0x213c0cb839d0a62) (w 0x14c4427839d15f2 0x123c1a8484f832e 0x249c0cb82f89217 0xb6472a42f9909e)) (q (w 0xc8c15382df1676 0x271c0b5812f1966 0x349c06786490a42 0x31724f5cad7043e) (w 0xa9c41e8621029e 0x37a41ec5650c82 0xabc4de801f086a 0x26f659d80b51b7e))) (q (q (w 0xfb445f851f107a 0x2b5c10f89eb07ea 0x349c4858ef11dde 0x229410c49eb819e) (w 0x1904322816b07b2 0x89c62e48a580be 0x1904153883d0c42 0x22fc28f89bd0aca)) (q (w 0x27ac45283f507da 0x349c4858ef105f2 0x249c06781970d96 0x1cfa17cc84f1dde) (w 0xbe2365c7dd09fe 0x65c36589271b9a 0x33c326884f108e 0xfb45fb85a885f3))))) (q (q (q (q (w 0xae44c9898d0b1a 0x213c69382f90736 0x65e0cb8531019e 0x2df217cc6450afd) (w 0x17ba41ec33b0752 0xbc431e484f8386 0x242e4e58466914b 0x26f61c980ff0985)) (q (w 0x22d44e5c39916e9 0x229438249eb9182 0x3b842cd80070a06 0x137c1a08357142a) (w 0x27ac26384dd09b6 0x230448788b5019e 0x38ec5d049eb832e 0x27ac53281969503))) (q (q (w 0x381c68b878c9583 0x306c4898e890a0a 0x117c299885095ff 0x14143954b758836) (w 0x3a8c7764b7d8f1a 0x2b044f5846b016a 0x169c56e875a9743 0x9457f83b702ba)) (q (w 0xe4c5b484c30056 0xd642328341137a 0x14cc24289111742 0x14744f3841b082a) (w 0x3b9c4f58197025e 0x147656080cf1252 0x14842478b7513cd 0x3b9c4f581970a3a)))) (q (q (q (w 0x276228ec0cf1582 0x263447a875b8a46 0x12f426184050836 0x2b044f58641073a) (w 0x147656089290a3a 0x23d44948b371225 0x2bfe5008af895bb 0x101425c85e915ba)) (q (w 0xd64403846711ea 0x137426d89d70682 0x3b9c494851d098e 0x27ac0cb80cf0c82) (w 0x1476067864d1582 0x349a4f5c9890f21 0x1b2228ecac10a3a 0xff2560c6d30a0a))) (q (q (w 0x2df44de820717c6 0x31e410f8c1b1a2e 0x279c24284151222 0x191432489130a66) (w 0x14743268ee7032e 0x244669388c1019e 0x130c2028a011319 0x17a4488839d097a)) (q (w 0x33c320864d1252 0x23044f488f51a4e 0x147406785171a4e 0x2b7620a88be9223) (w 0x1e3e3c785030e55 0x22fc4eb8415140d 0x2fbc067851d07da 0x249a5bac1970a86))))))))) (q (q (q (q (q (q (q (q (w 0x190432682fb0eb6 0x275c50384050d96 0x14741f6854317de 0x2dd40cb8911019e) (w 0x187c395475b9222 0x21441e5863905ce 0x65c77085330b36 0x244448788b507e2)) (q (w 0x140c39f85e90a3a 0x33c326892b000e 0x2e862028a0096eb 0x17a45ba884d1602) (w 0x1c49585030e7e 0x24441f686410c9a 0x1d6c45a80cf0a3a 0x281c45d8c3a8eb7))) (q (q (w 0x144c0cb854317de 0x22ea5bac51d019e 0x33c5ba88b5121e 0x1d6e3ad89110a3a) (w 0x22fc4eb8417140d 0xfb40cb854317de 0x1d6c067851d1222 0x22fc45d8ba8832f)) (q (w 0x1d6c0cb88b5121e 0x65e28e80cf1222 0x1dda28ec95b1725 0x14160cb87290a0a) (w 0xd6407f8aa31359 0x279c20a89bd0682 0x18e416f82e716fa 0x24a42f48ee7032e)))) (q (q (q (w 0x166c46080cf0c9a 0x2734774475b9226 0x1904299875b1223 0x24a414d88f50bd2) (w 0x1d6e28280cf0c9a 0x268a4dec64118bd 0xb9c4de8521025e 0x268e14d85e9019e)) (q (w 0x268c4decb3316f9 0x33c32689290eb6 0x26f24d1c50511ea 0x31e456082271826) (w 0x193449489e7082a 0x141477388c1019e 0x275a3adc75b1346 0x28c69249a38716))) (q (q (w 0x2b064e5875a937b 0x65c39485030ef1 0x2dd6281873e8ef3 0x14ec3fc82fb111d) (w 0x33c237849113ae 0x166c29282f8911f 0x1fc425487ee85f3 0x105445f87f519c6)) (q (w 0x14ec45f44a9880a 0xfb44268b01082a 0xbec25487ca96fb 0x223c5be85330c9a) (w 0x33c3ad8ac107da 0x335c2f48b748953 0xf2e1e5861e8f97 0x2142447c3990c3d))))) (q (q (q (q (w 0xf2c067890f07e2 0x1d6c2548ac10a66 0x1f3c49782f88797 0x3b8449587cb0896) (w 0xa6c22742f98952 0x1c3c785030e7e 0x1de417c83790796 0x1cfa17cc4a91256)) (q (w 0x148c00385030b9a 0xbe44268617080a 0x1d6c320892b0f96 0x140c36442f98952) (w 0x193417c43cb8daa 0x13fc3bd42f9819e 0x20c2225c1970e52 0xbec227ceef0aca))) (q (q (w 0x112c69388b50c82 0xbe436589270bd2 0xe6c45e44a98a66 0x1b56320844f09ff) (w 0x17a42258d27116a 0xbe425486cb124e 0x22d44eb80ce8953 0x2e84503475b9de2)) (q (w 0x1b2c45a864105f6 0x20c617c875b1a4e 0x113a428c29b0895 0x17a425483ed1062) (w 0x349c0678641124e 0xbe617c844b0d96 0x113e7778a870895 0xbe6067864d05f1)))) (q (q (q (w 0x272c46044a993d2 0x20c6067851b0952 0x255c1e5815b0e09 0x4bc0678649136e) (w 0xa6c00385030a42 0x24be3bc892b019e 0x52c3c78c810e09 0x106411389b7113e)) (q (w 0x24bc1fa88bf0796 0x20c400385030536 0x230448787791256 0xf2e17c80cf0952) (w 0x18e2053c0a71185 0xf2a254c1bb1a1a 0x2b821e5c0cf0c9a 0xd6c540878f86fe))) (q (q (w 0x26e47774831917a 0x124c59d829d1062 0x211c2258d2708de 0x22d4067864d124e) (w 0x26ac56b429d8796 0x4bc4288cb31063 0x1934493829d0a42 0x22d46938197019e)) (q (w 0x8d42f1429d8796 0x1904324827d0c42 0x193449385650536 0x2745038eef0a5e) (w 0x22fc2e489d7082e 0x349c067829d07da 0xf2c45a844b1de2 0x17c56b429d85f2)))))) (q (q (q (q (q (w 0x159422586450a9e 0x193449384ff1dde 0xd0c1eb80cf116a 0xf2c693829d07a6) (w 0xf2c693829d0736 0x193442889268a9f 0x2b5a2f1c3cb019e 0x281c2f1844f1d56)) (q (w 0x17243ad8417013a 0xa742a783ed117e 0xf2c45a8d271de2 0x24a214ec0cf05f2) (w 0x244a17cc64d0536 0xa7447a84c7134e 0xbe406743cb819e 0x12e457f42f98a0a))) (q (q (w 0x275c3208467080a 0x33c2f484dd1dce 0xd64488444f853a 0x193449485e9089e) (w 0x23d41a083cb05f2 0x136c26e86411dce 0x14ca17cc0cf053a 0x221a1e5c2fb09fe)) (q (w 0xd5429883411602 0x193428a8cbb0796 0x33c26d84dd098e 0x2a4217cc29d05f2) (w 0x1934494868d0aca 0x201c1a183591dd2 0x190432289d70682 0xa7406784dd09b6)))) (q (q (q (w 0xf2e17c841b1276 0x24ec4eb8a190681 0x137417c83cb0836 0xbe6067829d09b6) (w 0xbe406785170539 0x1c4c281870485f3 0xbe414e80cf09be 0xbe414d87788797)) (q (w 0x19044e68378889f 0x156a27fc2f90f96 0xd5c50a853312ea 0x19043e5844f09fe) (w 0x243c1a088c11176 0x33c14e84db09ba 0x1934495444f85f2 0x113e17c80cf089e))) (q (q (w 0x166c1e584c71149 0xf2e17c8ee1053a 0x148c1a18a8506f1 0xe5c5808a1515f6) (w 0x243c45d84dd0796 0x113c06788c1053a 0x33c32682f91256 0x131c59b884685f3)) (q (w 0xbe414e86cb124e 0x17a436a844a86f3 0x22d46938379124e 0x33c28b82f90d96) (w 0x19043104379853a 0x177c11a88228797 0xf2c4d585e715ae 0x3bbc29785650536))))) (q (q (q (q (w 0x112c693819714ca 0xbe445a8379124e 0xf2e14e80cf0a2e 0x1b0434689df15f1) (w 0x3bbc4fb8830889f 0x65c22785230a5a 0x249c2258ef1053a 0x349c1e58379116a)) (q (w 0x242c4e0419785f2 0x33c0cb848f06aa 0x349c45a83791de2 0x3a64777419785f2) (w 0x105c291852d08ce 0x144c1f888bf089e 0x249c1bc83cb032e 0x349c45a829d019e))) (q (q (w 0x33c32682f91de2 0x1b344c48772819f 0xa764c08324832f 0x1dca17ccbe1100d) (w 0xde63c2870b0d5a 0xf2e3868cfb0f35 0x119a225c1d715d1 0x26243ce44ff86d6)) (q (w 0xe7442945038dbe 0x144e0fb85928a0b 0x37c07282650135 0x153e30287848137) (w 0xe7a2e4c0cf0c95 0x194c3ed45e3874e 0x19060e18d708c43 0x191606784b30c41)))) (q (q (q (w 0x19263b989950f31 0x1c12365c0cf1cad 0x1b56399873d0cd6 0x27423484050c89) (w 0x1de64c083208eb7 0x1b1a3e5c0f117b5 0x1bea411c13f026a 0x1cba418c7810146)) (q (w 0x2aca423c7331b1a 0x18043dd4851819e 0x101442848878f82 0x1b0e06786c2914b) (w 0x1f9c68d86b90e69 0x230676087b4916b 0x3882461c1430fcd 0x22d43e948f585ce))) (q (q (w 0x243e0a187329217 0x1b52461c8c30e79 0x87c68b49119a3a 0x1ccc09a87149227) (w 0x24a609d86e2924f 0x192a495cda10c95 0x33c69f492f9bfe 0x269e067850c92eb)) (q (w 0x2c2a4dbc2e70c41 0x26e63e087770c0a 0x2bd22a7c54f1005 0x1b0427749cd8286) (w 0x27a6567852d0762 0x34524fbcda1146d 0x1cf438f8057026a 0x2b7a3e5c0cf0f96))))))) (q (q (q (q (q (q (w 0xce42744a878146 0x33c1f14a91866e 0x143430e8a9e87c7 0x243c3e9461d819e) (w 0x14b41d88ed8953f 0x36642f04ab3959e 0x2b5e6ef89749583 0x2b5a570cb1708d1)) (q (w 0x3a3a56bc40510a2 0x183c3bd4aff8a46 0x2cde49d8b38962f 0x119c27284e717c1) (w 0x280c2028da11276 0x131c2a7859b0d86 0x1b0c2028b369277 0x1b5439e84e509ce))) (q (q (w 0x23d236ac4c70e5e 0x244436e4a03898e 0x3dc17f88231492 0x139c4528b369223) (w 0x131c4888b3989ca 0x245c6e28a3a9223 0x24642bb8ce5004e 0x32340c580590456)) (q (w 0x12140c985170a32 0x131c63587cb1a22 0x244459c80cf057e 0x25d4501893b098e) (w 0x2b5c34646d58daa 0x131c36a852f0d82 0x1ef236ac4c7136e 0x25d43e5c5ab0b5e)))) (q (q (q (w 0x1f2c36a864e9223 0x245e2028a608dab 0x14b4360868d15f2 0x24ee06784c71022) (w 0x27a44f68acd0e39 0x25d430084c718d6 0x26de06786d51276 0x131c59b891715f5)) (q (w 0xbfc5574917819e 0xd8c3a887a90fda 0x131c48b87ef177a 0x18044db84e509ce) (w 0x245e36a893b12ea 0x11ac0ba828914f5 0x14b41ac85a9168a 0xb9c48b493b959e))) (q (q (w 0x229407b8ac0922f 0x18ec26382e70bce 0x245c3a082e7098e 0x33c4088d3e914b) (w 0x1f9476181d2922f 0x74e15f89170c02 0x74c3f58edd0e81 0x74e36a88a51566)) (q (w 0x1f6434b83470711 0x16842f88acf02da 0x18ec19883df0b32 0x131c5ab8aaf0c7a) (w 0x1f543d2857905fe 0xb9c3d985af0e9a 0x1b540e987df019e 0x2acc29f8bbc83a7))))) (q (q (q (q (w 0x2444567868513d2 0x74a198c91703a6 0x273439e43898c9a 0x242c47a83df8ca6) (w 0x131c1c48ab305ce 0x1eec30787768b43 0x1fec30787848be3 0x1ed476e872e8d2f)) (q (w 0xf7e1ef890a8dab 0x2bd2452c2b319b5 0x326439a88a51c1a 0xe9c2c685db10a2) (w 0x101421884e90762 0x74c26383df13da 0x1b5454885a10662 0x1cd20e9c2e70712))) (q (q (w 0x183c366433195ea 0x1686067850e87bf 0x1f4c1f084c7121e 0x74e0e987b30712) (w 0x1fc21c4c0cf1635 0x4d449446d58d86 0x229628a81d290a3 0x161c37848f58c9e)) (q (w 0x1f4a485c0cf0f6a 0x14322c3c6f50b0e 0x11bc45a89119c1a 0x131c2c380cf098e) (w 0x23d424c88a508de 0x34422c3c0cf03a6 0x212c10d821f114e 0xafc39a86f70276)))) (q (q (q (w 0x126421b84e90762 0x12642c38911019e 0x229423784c711ea 0x1eca0e9c0cf03a6) (w 0x2c5c3ec458787c2 0x229e06784b2914b 0x22d6397813f0da5 0x14ec0b9853d16cd)) (q (w 0x1c5c09a873491eb 0x2d7c4cc49179d7e 0x26de06781269253 0xb9416349cd813a) (w 0x280e1f0872e858f 0x1df251dce5d0ff1 0x37fc27b4a618c1e 0x2b361ac89ac955f))) (q (q (w 0x28dc3f84acf8a5a 0x2c542ee4ad78f72 0x33c29786970be2 0x29641248b488bbb) (w 0x2f1c4358dae962b 0x1b940a38704962f 0x3644388414790a2 0x23b442384b301de)) (q (w 0x259a259c0cf1112 0x31d4178871f070a 0x86c0508c2f0376 0x1de414e8b1705be) (w 0xa7606787cb11da 0x64c0de898b05f9 0x24945db484791ee 0x23dc16f884708f6)))))) (q (q (q (q (q (w 0x13bc635829d0492 0x13ac26381d30796 0x9242e58ea8908f 0x13bc423852f053a) (w 0x13ac26381d30796 0x1464275429d828e 0x33c3ad81268b97 0x49c077892a824f)) (q (w 0x49e06787cb1572 0x258c112866f1471 0x1c7c1778997070a 0x2f1c63a82f10e46) (w 0x13ac26388ed024e 0x11ac2ac8c968cdf 0x19bc12480b50522 0x19be27584930a86))) (q (q (w 0x10142598cdd1269 0x172c337852f13da 0xa7424984ef18d6 0x131c27581d30796) (w 0x4d467d873c8967 0x1c444fb871e8b97 0xd7a2e5c8ed0b96 0xa442358c970ab2)) (q (w 0x12cc2e58249016a 0x131c1e5829d0926 0xa762758c6b03a6 0xf2e3c68a0f0f35) (w 0x1f2c09382f11255 0x35bc2e580cf11da 0x1b0424485230796 0x131c14e8431087a)))) (q (q (q (w 0x3052093c4eb03a6 0x4d4395429d819e 0x172e2188a948967 0x74c337ce330539) (w 0x1d6e09389e91022 0x1d6a423cc1b17f5 0x13bc1d883a71032 0x31ac27589e90b96)) (q (w 0xc0c5db4127824e 0x206609a87328eb7 0x1c5417884c70c41 0x20643ad4851824e) (w 0xec41d388fb08f6 0x21444f485cb09de 0x49c3c8871505e2 0x49e2758c6b03a6))) (q (q (w 0x11ee06788891cf5 0x13be3888b130e5d 0x1b322e5c0571841 0x49a40cc6db0306) (w 0x3a72093c4eb0c9a 0x143c39a4851848e 0x50c395450f819e 0xf8e1f186c89257)) (q (w 0x214616c885105ad 0x2a2c05a825719b9 0x95e12481930522 0x2b82094c0cf0251) (w 0xc0c4974963819e 0x1874399492f819e 0x1f7c4978aed05be 0x1d8c3ed85b50f22))))) (q (q (q (q (w 0x1d8e49587928c3b 0x1fac3f28d5b1c5d 0x33c258492b8fce 0x102665584088963) (w 0x2cda497ca610fc9 0x27a627284e719c2 0x1b0c2028aff141d 0x27de263878d0f36)) (q (w 0x20b6067882d1c41 0x2986361854f0c95 0x1f2c26385db105a 0x219a54ac0cf080a) (w 0x1ddc4168bbd046a 0x20b626387b90f82 0x2d140c78bb516c9 0x20b436a8867977a))) (q (q (w 0x23b459b8405152a 0x139426382570a2a 0x26e43de482d89ce 0x20ec53089b9819e) (w 0x33c20287cb098e 0x6cc4ae884694c3 0x5ec0dd8cdf1ace 0xbd408580a105ba)) (q (w 0x2bb449280f905e6 0x14ec4f485db14c2 0x211e067882d0f96 0x211c4168acd1779) (w 0x131c41d89b90daa 0x211c3468405105a 0x8e457646d589ca 0x193c42386d514b2)))) (q (q (q (w 0x1b560e9812713ee 0x14a4358867b0389 0x166c1778a390b06 0x1e343cd83850ca6) (w 0x7160fd85430f96 0x2d942c1c2df1c41 0x19ee26385c7038a 0x39a416ca0f0fcd)) (q (w 0x3834423c2b7002e 0x33944168af5112a 0x2d9408682f50216 0x148c32684c7060e) (w 0x27de08482669373 0x19ea530c5db16ca 0x171c0e28a611372 0x329457b467b898e))) (q (q (w 0x2f5c05b8e0d0456 0xbd4166817b105a 0x18a42f0890b16ca 0x148c33d846f0932) (w 0x71453083070a76 0x19ee26385c70c9a 0x35bc0c9862b1515 0x171c0e28a610cf6)) (q (w 0x37542c0467b898e 0x34f2485c7cb0f7a 0xa5c0bd49b9831e 0xcf45b282f514c3) (w 0x19ec3608bd509d2 0x74c2e384c7038a 0x71609386d50c9a 0x19ee16c81bb1215)))))))) (q (q (q (q (q (q (q (w 0x175c31a82b718e1 0x7441838ce511ee 0x119c2a98aed16a2 0x74c09385230796) (w 0x54c56c4a958daa 0x2ae63da87770de2 0x388c097850d1059 0x33c237852301f2)) (q (w 0x33c1f083c6959b 0x2845668ab895c3 0x19342638aed1076 0x2dbc1d98499060e) (w 0xf2c54a80cf0a76 0x49c36a81c50a46 0x33c5184a9583a6 0x2a5420285db05ae))) (q (q (w 0x28c60e985230796 0x35ac10f8c1b0bdd 0xb741d581bb005a 0x31c421885db09d2) (w 0x2840e983cb0f96 0x2a5606785231076 0x5c10f8c1b1b4d 0xadc31a80e70bae)) (q (w 0x1f2c41d80a1152a 0x148c0e983cb0ae2 0x6441454a95819e 0x2a54566c249189a) (w 0x2a560e985230796 0x2ae441680cf1221 0x42454a846f0932 0x284085810d021e)))) (q (q (q (w 0xbcc6728acd1076 0x148c1e58a3105ea 0x131c0e981270c9a 0xf2e06781c50daa) (w 0x2bd475384990711 0x1e343cd8793070a 0x5ec0ce8aa08713 0x19ec29481d10d62)) (q (w 0x150c2e380f905b2 0x2f5432987490f6e 0x160e26385830f7a 0x74402881571ad5) (w 0xb6405b81bb005a 0x20ec050821f01f2 0x1f9c1c28963019e 0x17646e5863480a3))) (q (q (w 0xf8a2ecc57118e2 0x287c10f88951aaa 0x15740be81a50352 0xb40e8817b0ae2) (w 0x193426380f905b2 0xeac0288bd5067a 0x19341c485830766 0x20ec050833d098e)) (q (w 0x19341c48aed019e 0x194c36e4051898e 0x6ec0168a271ad6 0x1764423806087c7) (w 0x5ec1f182dd006e 0x33c41d80a117aa 0x5ea2ecc2f505be 0xbd45ea85d91576))))) (q (q (q (q (w 0x144084810d0216 0xecc1d5833d0b06 0x146263864d0712 0x1df439a85cb0ded) (w 0x4bc2868583819e 0x2ae45ea80f91c46 0x2bb4237883b0142 0x160a286c0cf0932)) (q (w 0x244439a86f70276 0x1934263850c8b07 0x160c050450d8766 0x388424c846f1076) (w 0x10245124583819e 0x143416f85830492 0x1b04274838900a2 0x1b5432681c50796))) (q (q (w 0x178c09381d3098e 0x16046d5862080a3 0x131c43385230bb6 0x1f5c4f487db0b36) (w 0x2bb46ff8b0a838b 0x7144928d05019e 0x2aba0e2c7db098e 0x243c30e43cb98d2)) (q (w 0x7143e983cb04ae 0x2bd20e2c791098e 0x95e32687d3121e 0x131c02887b3038a) (w 0x1463e5812703a6 0x1e6a0e2c0e90251 0xf2e263878d0d86 0xf2a204ca7f0eed)))) (q (q (q (w 0x1b04346840516ca 0x74c09380510a5e 0x1d4c29b88028a1b 0xd8c0ce863d0c76) (w 0x36545de817b146e 0x22244768ad71c42 0xbcc17a823914b2 0x14de29784c705be)) (q (w 0x160e4928b151bf9 0xf2c29b87cb0a1a 0x14bc360868d080a 0x33c09381d300a2) (w 0x3884561892a8a1b 0x42475488ed1112 0x1f2c2638b6505be 0x49c34684050796))) (q (q (w 0x14bc360850d03a6 0xf2c3e5858300a2 0x14bc360868d080a 0xf2e06781d300a2) (w 0x18043ed8d5b1615 0xf2c3ec80cf0fbe 0x131c1c443cb80a2 0x19341e543898c9a)) (q (w 0x1f2c2f884088a1b 0x29c42ee4409819e 0x14de4768a370b36 0x14dc3f3869709ed) (w 0x144286840911da 0x27dc5764409898e 0xf8c71044f78492 0x3e416f810b05ba)))))) (q (q (q (q (q (w 0x35243168aed02de 0x24940508249098e 0x1024067852f09ee 0x74c09383cb0712) (w 0x143427483b30756 0x146028852f0d82 0x1443d984c704ad 0x21dc57840518796)) (q (w 0x33c2d7879f0ee6 0x14b47198c1484af 0x1e342d78051023e 0x192a1c4c0cf03a6) (w 0x24ec02843b39c66 0x33845de82570766 0x16f43cb812709ce 0x225c0e9878d1a22))) (q (q (w 0xeca12bc0cf0712 0x1e3444b8d110b7a 0x74c0288ab3019e 0x30ba12bc38904ae) (w 0xe26190821b05be 0x176c638801b01cd 0xb746728c4309ee 0xbcc08682f517f2)) (q (w 0xd0428c8b650212 0x13942738cc113ae 0x6e02881d9024e 0x4261d883a711f5) (w 0xece218843713d9 0x2a44559810909d2 0x6e12b80510036 0x14b447a8acf089d)))) (q (q (q (w 0x1b6c09f873a8213 0x144084847a8797 0x27e200dc01b1076 0x72475641098536) (w 0x95c02881270036 0xcf419f84e88037 0x6e326801a824f 0x1e343c9876315e9)) (q (w 0x77400d81d3098e 0x13a41d883a70b26 0x6c5598a910766 0x15c094401b80a2) (w 0x7260678a5e80a3 0x52e382814b0d91 0x1ed20e9c3890649 0x50c3a042579bc6))) (q (q (w 0x288c3be43898fd6 0x102607c811087c7 0x52a21bc483168d 0xecc210414b9046) (w 0x1f02227c01b13da 0x182c402447b98b6 0x17fc3c444838c0a 0x200a27bc4830f0e)) (q (w 0x2d72286c7c10b6a 0x4aa29bcbbd19c2 0x33c22a412b819e 0x1446067851088ab) (w 0x542096c0cf0259 0x33c25a4151819e 0x142e067850a896b 0x117222dc0cf08b5))))) (q (q (q (q (w 0x33c22c445d819e 0x12de06784b688b3 0xf1222bc0cf08ad 0x33c1e343c5819e) (w 0xf0e06783c2878f 0x21021e4c0cf0791 0x33c2764583819e 0x172e0678a2c89db)) (q (w 0x2baa2ecc0cf1495 0x33c40645dd819e 0xd4e06783528bc7 0x19f230ec0cf1605) (w 0x33c0504621819e 0x36067800c8143 0x1af2316c0cf1615 0x33c3b4464b819e))) (q (q (w 0x19f60678d108cf7 0x28120c3c0cf030d 0x33c6c346b1819e 0x1b560678bea8d7b) (w 0x35621d1c0cf0745 0x33c52d4753819e 0x20360678b7e8ed3 0x2122416c0cf14ad)) (q (w 0x33c483483b819e 0x211e0678e349083 0x2f4a424c0cf14e9 0x33c2e04867819e) (w 0x33e067861a8b83 0x113a30dc0e9096d 0x854050487793c2 0x23d60768128912f)))) (q (q (q (w 0x29e69680a70e51 0x4aa483c2170141 0xdfc1e24911813a 0x24ae60f8d02924b) (w 0x30fa22dc34908b5 0x2b7c694493b8256 0x1340954963936e 0x27de1c588bc93d3)) (q (w 0x37e44fcc0a30b05 0x393c380804902a6 0x124424584990fd2 0x34846af84830fea) (w 0x2a8c3ce4a0584e2 0x15b41918adf05be 0xd4235809d0c86 0x14cc4d68033005e))) (q (q (w 0xd6c502839b0fba 0x15b61388d211abe 0x4bc09a81130e41 0x277c01480330ada) (w 0x10d4241887d0fea 0x2814503835b163a 0x1cfc6af82711a42 0x2dc529456d8732)) (q (w 0x281624584990842 0x2814235809d0ea5 0x16c3b78df90dbe 0x15b44e2835b179a) (w 0x357c24182711a42 0x8840be8940940b 0x37e42998ee3145e 0x281436f876f17ce))))))) (q (q (q (q (w 0x12471b8bcd0056 0xd6c2b688bd138a 0x34846af863f0fea 0xd0c1e3456d84e2) (w 0x28166e08cb29283 0x2a6c1e34a1f843e 0x1c840ab86de9447 0x190c1928957044e)) (q (w 0x190c3b44a27825e 0x55c30e8720945b 0x289c13a8a2d0dbe 0x19343f483e1025e) (w 0x1cfc2b687bf0906 0x1f7420a8b80944f 0x131c26c84cd0e42 0xf841ac87f50b42))) (q (q (w 0x1efc1388d211abe 0x1264234846b0ada 0xc82518c4831abe 0x3a543ce4a378c86) (w 0xb7c17882e70e42 0x1e7402084089497 0xb7c17882e70e42 0xadc064817b146e)) (q (w 0x120c3fa8293056a 0x1e72020ca31144e 0xb9c15ac72116ca 0x2a8a204c2df05e2) (w 0x28b436f4a3785e6 0x27451381110076 0x28c42b687bf1bf2 0xec0894a2d84e2)))) (q (q (q (w 0x15bc00f8b6114af 0x1f74516826b0c6a 0x1fd451b879d09f2 0x287c0508a31013a) (w 0x1efc1388df91a42 0x24c0b886430ada 0x12640208a27194e 0x190c71384831abe)) (q (w 0x9c4518809d1bf2 0x15b467987be8083 0x15b457a87be89f3 0x8a4115817a945b) (w 0x44c063807b14b7 0x22c252fc03b00b2 0x297c36f88b1844e 0x131c26687dd01f6))) (w 0x13e43908041145a 0x28c450f80a10812 0x15b43df86430fea 0x1061388df9144e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722170374),(1,1188999232510689289),(3,1753174),(6,807172572689278726433099333704),(7,113811266068650),(10,123159329751184),(13,1094496220117393614),(32,73145657326362654522400800),(40,2914864812663677116442),(70,34456821090472030252523526),(77,65289816399338940839149704),(80,11677450286),(83,117659959230487),(95,8966176092743230144678),(102,574459795310133834048288792727),(103,4464607510729150816288),(113,75263602025642968384438417),(117,123615100178952994481725446),(120,85768014356507),(132,601675433452665210669491478566),(143,15772434607),(144,1226679837741495606097674426274549346397913122),(145,12415524896),(147,125909115576538),(148,279240771163602958),(149,279240771163570190),(150,279240221072211982),(152,85772108693537),(153,123155772473377),(156,463918595676708878),(158,972895731106570441),(162,126456320352314),(163,10470228001),(165,10470162465),(168,53332219731985),(180,64878904229923),(181,13960339627),(182,14905419600110310195234),(191,129207784538284),(195,7919722555),(196,10846928735012546469894),(197,11745468561),(203,837769595913158688),(208,396364601467789343),(222,102816284008621),(226,698092029250625550),(227,129208053096635),(228,355801964828868625),(233,6899870506964811710496),(246,1067478468093370536),(251,1941645),(255,409860004838113311),(262,100067437764751),(279,11879694480),(280,114363102445583),(283,247607957310063223078939590662),(284,136355885326525),(287,11289920813158069854226),(288,495421800352718862),(294,8929066404873313271962),(299,1008919576698273825),(300,2434171435411844410366175868420162),(307,102816284008602),(315,4390590832160679518250),(321,516126),(331,1121523315976298665),(334,966766),(346,8929070904620286951452),(348,129207784571087),(354,2312442300960211771139970346336296),(355,32439351377949),(356,2203913),(357,3948013091778883608607),(368,545000979813539888),(372,3959881760),(380,601708682971479263127449272524),(381,9150675058678522634447),(387,1121529911972421813),(388,455617246871821255080178737194),(389,409860003831472142),(393,8670983144970466771151),(408,1008856899367731230),(409,12470512451469747757074),(410,14794739153262386675778),(418,9003105606939157643476),(423,65428123303978),(424,8929206035155875651785),(425,807170154837630486127003123784),(443,53198934889711963091353740),(444,70729023455992124386172954),(448,2332724720236450689190755142156294),(449,4058770143805031686186),(451,1058459725644046478),(452,136354475212833),(465,436899196801646618),(473,8486497687635838484680),(474,1094502817254269082),(480,14832009276),(481,495439944778072134),(482,495439944778072078),(483,495439944778039310),(484,495439394686681102),(485,126453501706273),(488,279256165937053721),(495,819734305005428752),(497,123157516566561),(511,12416573609),(512,481935193277063182),(515,247615514129579597174357114886),(519,517963990832963654),(520,12470512451469814947858),(521,12470512453668838203410),(534,1094503916765667511),(539,74960263689502903761322016),(540,1094503917571219669),(545,73752592536779443454320793),(549,1035930730847658126),(551,69521389070625237620080840),(554,531473140380483654),(555,396364601467912214),(556,531473140380483606),(557,4353895520541424082966),(558,531472590289027094),(569,122408203798455938494070850),(573,1117025762320228430),(577,136355683164215),(578,1117019716348993711),(589,481935193277063238),(592,1013429225385042039),(594,1049465170907709608),(596,842270994638667819),(599,3959676945),(600,50583642456138),(601,102258473967645),(602,50583642390554),(603,50033282596890),(615,436899197137166362),(629,123160135155868),(630,53332219789329),(631,927827291252867150),(633,8965554519018503102495),(634,4464643543925894201366),(635,136355683680375),(637,517964540790104138),(638,8929210537654111912079),(639,972895731106586825),(640,463918595744325646),(641,1089973374069653536),(642,1094503916833038551),(643,1094498968896454834),(645,53332488683600),(646,1117021364273741935),(647,1008856899434840094),(648,53332220182560),(649,129206173646989),(654,8929264587446643253417),(659,194620672491619),(660,194621209362531),(661,133605830336563),(663,15705358563),(664,16242229475),(665,16242262243),(667,599232802892935526924395667613),(676,8966158060200966676649),(679,1117021362663121002),(689,914281307998478367),(692,103915862720668),(693,545000983101931577),(694,1089984917264023607),(698,128108541313192),(699,136355079848104),(701,66524413354016),(705,17594266599438),(707,981897974974726225),(708,53332421525578),(712,119309226336310),(720,53332488618016),(721,1058458625931321514),(722,15906717900),(723,15906717868),(724,15906472108),(736,4353868498941981949984),(737,96768768655375),(740,7919747134),(741,66528171900990),(746,1526756559844163590),(748,265729972281516054),(750,60478978506807),(753,43985767317574),(754,8929237562002467578061),(757,1067482319471370445),(758,103915862761628),(759,495422350444281870),(760,1035941176207663182),(761,129207784276011),(764,133606435250206),(765,134706416484532),(766,136355885252788),(777,117572463712091412198244406),(779,8929282601847367581903),(780,32438948700186),(781,85218258731082),(782,53331682918429),(783,1089991520709853371),(784,63229301415995),(785,129206509232294),(786,545000433010802744),(787,1040432681274720431),(790,7919722558),(793,15638143161),(800,32341680539510592244146190),(802,8634058061797875220506),(804,69520097636323618739052558),(805,63229100089406),(808,1751936541212688390),(809,7181402172),(810,14315123789751604543522),(811,1823994135250616326),(812,1842008533760098310),(813,15089887040847405711394),(815,100615380738087),(816,3318025),(817,3350793),(818,453131393155247674991562719246),(819,3186967),(820,14499591230488700059682),(821,58829979475997),(822,2434136767347830231678982132613144),(823,1117019163908227130),(824,113811198918822),(825,91817341542450),(827,1058472919918108847),(828,32438948716573),(829,63229301284926),(830,12483674158),(833,66524144877606),(834,9187573052624927908041),(835,517946946456313882),(836,8966135536155247419546),(837,127005875372207),(838,1117026313418997970),(839,15052993570294320398402),(840,3187015),(842,1103511116020621519),(843,1053968768856678506),(844,32039412254177977467813894),(847,129206173704365),(849,8265136754352538648718),(850,103908010033200),(851,391843406298734618),(852,114363102478481),(853,436899195593678862),(854,481917598876016666),(856,8965919311140156309530),(857,53331616153614),(858,2434178864865358135572131433955380),(859,3959808032),(860,414381198463688735),(861,133056746512539),(862,240188176272914178472988114975),(863,102266997989527),(864,133605831188693),(865,481935743771099215),(869,8043483010116975058966),(874,34088149114895),(889,1022376496222134319),(915,1058466322915647630),(929,824256049930616982),(933,32989308665898),(937,25840603807761),(941,4026916896),(943,27505977261037230997348369),(944,117570471193471488694116358),(945,123157785034785),(946,133055538471123),(947,129206576603278),(948,2914864804417272725521),(949,1058460275534569670),(950,129206576603281),(952,8375353294700285845542),(956,9150404799259163983904),(967,15235375211),(993,1117012568717582426),(994,16616688732437931716369072554770653190),(997,15705161839),(1027,1094495120471548102),(1028,8412701700842472407194),(1029,11678122033),(1030,220377507796802436481744510990),(1031,53331616153670),(1032,15436726383),(1033,126453434671120),(1034,125359158403281),(1035,113813011112078),(1036,8486322008206566809616),(1037,15436464239),(1038,4058562945234340405265),(1039,279253966376927249),(1040,1013423729169260689),(1041,85771570913311),(1042,9150566947541339611158),(1043,64878568808539),(1044,1040449725382910157),(1045,932357836364963985),(1046,66527836299326),(1047,34088618819601),(1048,1031424380426772503),(1049,8264979067335235330075),(1050,1094503917638443206),(1051,129758144315535),(1052,1026940026482163865),(1053,7919689790),(1054,8929291605748087439565),(1055,53332220182559),(1056,517964540790104090),(1057,1035907085978312785),(1058,79171347423262),(1059,539798077491979422358560825366),(1060,53332219789341),(1061,3959816224),(1062,1058466873409683663),(1063,4058765613815044628494),(1064,73450656103665879947215002),(1065,1094495670428688586),(1066,8523422700980246069390),(1067,8412692695292820635790),(1068,3357699267022003896351),(1069,1040449725382910150),(1070,1026937277300465809),(1071,584376615431939793531317059724),(1072,1022411131040137323),(1073,1035945575932575886),(1074,1058448728514674830),(1075,117655663566870),(1076,1094478076094898346),(1077,66524144853024),(1078,3579078225698459410463),(1079,114363101986887),(1080,65892212958506342685278240),(1081,1058439924568932382),(1082,6789226010846232264727),(1083,569521335145023207765188395208),(1084,122406174417886809864421391),(1085,136354878636151),(1086,9187568539678377894089),(1087,6973711533059362496566),(1088,136355079987377),(1089,136351656632407),(1090,136353804632183),(1091,1117019165250478158),(1092,136354878374007),(1093,8412701699742960402574),(1094,120960977592518),(1095,1089991520709894331),(1096,1094498968359354550),(1097,6862670706971515273230),(1098,15033565217),(1099,792727002435534894),(1100,8043712770668483002454),(1101,1013423728900579470),(1102,8412670174545434517646),(1103,3959881776),(1104,495430047025676326),(1105,118211527385238),(1106,1035947773277429850),(1107,50583642456090),(1108,436879402505281550),(1109,133605831123122),(1110,34088820342816),(1111,1044962122311065775),(1112,32987496570897),(1113,32989308649504),(1114,113259361976353),(1115,86322065391674),(1116,1035927981598662798),(1117,8412728729038447321295),(1118,1040449725382910154),(1119,1026944424327389391),(1120,123159127375905),(1121,128657893703713),(1122,1099011915513651410),(1123,1117005969500332110),(1124,117659958960158),(1125,851243555451494426),(1126,136355683942519),(1127,1040432131183337622),(1128,9150593984536427307062),(1129,1117015865104793657),(1130,1117015867252465760),(1131,963869287847886934),(1132,14315123807345938333762),(1133,1117010367815278650),(1134,136353804115998),(1135,136347428249630),(1136,136351656632350),(1137,13825335326),(1138,69823878640316744065187990),(1139,96218677297307),(1140,8929210537654179291290),(1141,120960977592474),(1142,1491007),(1143,1035946125889749142),(1144,133606032556210),(1145,16309330098),(1146,2287661995112265916430),(1147,12617998514),(1148,8670811988390934077609),(1149,1062978718233223343),(1150,1117015865104982112),(1151,1094504467595583658),(1152,941305654609109024),(1153,1094503917571162290),(1154,968388282987126926),(1155,792724803412279342),(1156,14832607381),(1157,1053955569079664682),(1158,13960339654),(1159,119853277724705),(1160,680077630741143566),(1161,58827831894030),(1162,15704383518),(1163,15033663521),(1164,1040432130981970062),(1165,1040443126635159694),(1166,7896143326083057901743),(1167,8929260079443331440723),(1168,128656685785118),(1169,74962366992199753001402566),(1170,914291202865094670),(1171,119857237147681),(1172,69822218379288214858334240),(1173,4178622088756395472918935939309590),(1174,1094498968963571890),(1175,1035951071812313184),(1176,8634085096041432768608),(1177,1094498968963571893),(1178,65289927187904618030137497),(1179,2028404386888390116774549011972102),(1180,8265123215508995563547),(1181,54408008319258493353902094),(1182,102816149790862),(1183,113812004274351),(1184,896276804355612686),(1185,133056343752823),(1186,8265118739953760731278),(1187,15704899695),(1188,8670996659618042208458),(1189,118211460325577),(1190,123159933321309),(1191,129206173802669),(1192,15906513068),(1193,123159598211216),(1194,120410483581070),(1195,34088618819613),(1196,391843957598208031),(1197,1040455771153162409),(1198,792727553399988360),(1199,8117414155484147163281),(1200,136351858475181),(1201,56220806406092907102855190),(1202,121502545076256),(1203,60480320782378),(1204,8966135553749580988598),(1205,102816753819802),(1206,1089973926376104090),(1207,247613398103517356855681761286),(1208,247607957051759260403119570950),(1209,2170465435547780508135207559380998),(1210,7919747131),(1211,136347294523422),(1212,1008927826727501980),(1213,97310940299296),(1214,103908010033184),(1215,101716704346144),(1216,136351656902713),(1217,120960977658069),(1218,7600878266832736665632),(1219,1044962122311327951),(1220,3959685137),(1221,103916131229862),(1222,15772434587),(1223,1058466322848465038),(1224,121509928083611),(1225,15772434575),(1226,463901001410535438),(1227,66524144861216),(1228,1040432681274695830),(1229,8080619775119255486618),(1230,3357663238224448061471),(1231,1058448728581857422),(1232,517946396499173414),(1233,68917073739274662092333259),(1234,4353949569234174959671),(1235,53332488683552),(1236,4353683833214512390169),(1237,968388282986971311),(1238,1040455772025569454),(1239,103915594293390),(1240,96218677321870),(1241,103908009967648),(1242,1058466323049865370),(1243,279240771163602966),(1244,1121523314097250473),(1245,8929061902373466005673),(1246,4243016880121228550169),(1247,972895730905194646),(1248,1013428127551529110),(1249,1094495120404332698),(1250,1040449725315760270),(1251,13960339611),(1252,8412728729038447386839),(1253,120960977600719),(1254,680077630741143578),(1255,8412710711340798935190),(1256,8412710711340798976150),(1257,968388282987135177),(1258,99517681959056),(1259,1026944424662982860),(1260,545000433816191058),(1261,136351858401432),(1262,120410617782426),(1263,1026942225236975816),(1264,1026944424931451080),(1265,4280162589091381600311),(1266,120960977617099),(1267,14765744338),(1268,2287607951916737413137),(1269,981886979388211217),(1270,8486475169637500305608),(1271,1022377595801264202),(1272,102258339872798),(1273,126456253759655),(1274,1035928531555958934),(1275,8523382168583667310797),(1276,247715573772001294),(1277,1094477526070509718),(1278,117112015798416),(1279,1094477526070542490),(1280,1022381994384711762),(1281,113256207884318),(1282,35968457966823234995486751),(1283,1040450275608510671),(1284,119311374598343),(1285,113812742299790),(1286,1094495120471548054),(1287,58830449500239),(1288,1094498968963555482),(1289,32438814507037),(1290,1058466322915647686),(1291,1117027413668823244),(1292,8966104026902922125513),(1293,6715263390866586460175),(1294,6715398548333900587023),(1295,4390680904153159696415),(1296,93468153200689),(1297,65289926854581615318982670),(1298,1094498968359362743),(1300,481935193209561117),(1301,50031738896415),(1303,127007620407462),(1305,2393609092689340831520927024373787),(1306,73752592532275843088703636),(1307,842272647865933978),(1308,7181451338),(1309,136354878759031),(1310,109413823348873),(1311,4390761989290101833751),(1312,102266795696182),(1313,1026944424662892697),(1314,544757696257672149703024877708),(1315,129204495949967),(1316,2914864804417272758289),(1317,1089968977767972925),(1318,3959881775),(1319,126458870489184),(1320,515043509127709532471063355532),(1321,1040449725517127830),(1322,53332421459994),(1323,8117288054694580748433),(1324,1099011914909311159),(1325,1026919682966675601),(1326,102815746965565),(1328,75264155693717691873747116),(1329,63777781809181),(1330,127008023118031),(1331,7453250304037310570638),(1332,1094503914618151066),(1333,1089956879851757596),(1334,53332421574688),(1335,126455716888743),(1337,74962366992199753001500882),(1339,1062978718636040394),(1340,8929260079450915717270),(1341,1117026313418735794),(1342,129758144315567),(1344,1117019716349272262),(1345,53330273828889),(1346,66527366496326),(1347,3357573164031870754841),(1348,8412701696994047139994),(1349,1094477526137757862),(1350,53332421115921),(1351,534854176828936409132123234440),(1352,123160135155913),(1353,1117006520397512823),(1355,8486331036855090659496),(1356,134702725243058),(1358,544992186338041935),(1359,123159932780577),(1361,103366643802266),(1362,3959832618),(1363,15705358447),(1364,1013428126947156118),(1365,119861331804371),(1366,11476099122),(1368,120410617757883),(1370,391843406298734606),(1371,544998784011821085),(1373,1121523315976364201),(1374,8560329705974331457736),(1375,1121529913046130869),(1376,9003105598132460150810),(1378,128108541313191),(1379,103916332564659),(1380,1121529911972389045),(1381,15906611372),(1384,15839617250),(1385,109407917170762),(1386,544969643799085081),(1388,30239724142617),(1389,124801751146575),(1390,68917073739273562312286415),(1391,409860003831472150),(1392,495449290626875406),(1393,119303521820704),(1394,3578947591070816616470),(1395,1040455773166624934),(1396,1035927981598785678),(1398,133603280773303),(1399,8043465016612944609304),(1401,1094478076094898330),(1402,53332488609824),(1403,64987511112390551941013536),(1404,129207784677578),(1405,1094503917571113162),(1406,7785381917),(1408,1058470171944542412),(1410,4353954082180725170263),(1411,8929061902373466046630),(1412,252563344724350999822212415494),(1414,1116992773615460380),(1415,1058472920455176334),(1416,698105774689484831),(1417,50033282244637),(1420,66528171884636),(1422,8929206035155875692742),(1423,79168125919262),(1424,1116955935680987166),(1425,806209212203679826),(1426,1121523315976626377),(1427,1094504467595583690),(1428,1040450275608436886),(1429,972895730301067417),(1430,136355683164247),(1431,120960977551517),(1432,129207382007965),(1433,129207382007995),(1434,7674566195825435836552),(1438,1094495120404332701),(1439,129207784521915),(1440,130306826453197),(1441,129207784669403),(1442,127008761258150),(1443,53332220174368),(1445,136355885252797),(1446,1089973926376063130),(1447,7896134288640320413774),(1449,129205234262173),(1450,73753441105024531137265723),(1452,8043600124601765904416),(1453,1058448728716075162),(1454,8929264583050610270409),(1456,1026942225773822109),(1457,262473513392659557448776220706),(1458,103366643802269),(1459,8560329705972183711912),(1460,1089973376687325334),(1461,1094503917571096746),(1462,1121523315238314134),(1463,1121521666105204940),(1464,1121523315976560841),(1465,129207784399020),(1467,113813011087505),(1468,1121521666105114777),(1469,34088887255057),(1473,5571353593511147724826),(1474,134706416484541),(1475,65288746528717261354746001),(1476,123709353738286),(1477,13623976034),(1478,1121530463204868153),(1479,7181402171),(1480,1121529913046376658),(1481,8929264565456276480169),(1482,66528171753532),(1483,64987068390544330132832306),(1484,1842027226665984034),(1485,75264635327071961598066839),(1486,1026942225639629000),(1487,13893156945),(1489,1121529913046393045),(1490,113261912383542),(1491,1067478470241165512),(1493,120410416423054),(1494,517963990832963606),(1495,129205167079578),(1496,33248374904215516744073247),(1498,1026924631440031901),(1499,34088887377952),(1500,123615100291544634567647238),(1501,122407096840658888262115334),(1502,1026944424931295389),(1503,1058459725644292241),(1504,279256165467283485),(1505,102816485294234),(1506,819754099772031030),(1508,8412557571358597644445),(1509,1058449279075868826),(1510,113813011087535),(1511,128655075172406),(1512,124807925784691),(1514,1121529913046163637),(1515,1040428282691272873),(1516,8634058113479887675422),(1518,409861653031788558),(1519,8523422699330979070151),(1520,8523422700980582056135),(1522,6161707950666083065870),(1523,8523413693780991590574),(1524,8929260061856581927062),(1526,32989308641312),(1527,125908511481958),(1528,1040451924875927694),(1529,11878752288),(1530,75264635318065311360942248),(1532,1058470169796755610),(1535,6161707950666083065898),(1536,16308363294),(1537,129207784661194),(1538,133055739773139),(1539,8486511180284925698087),(1540,995409880751382670),(1541,279256165400182801),(1542,128108541427911),(1543,8597218685024632193230),(1544,126458401571015),(1547,129207784546474),(1548,79170139185167),(1549,113259361722383),(1550,8265123242996249772064),(1551,2914864812663677116438),(1553,60476293988366),(1554,123155772080189),(1555,981902378725728346),(1556,1089970077414260850),(1557,837768498281513018),(1558,96768768688283),(1560,133606165790750),(1561,127001244287006),(1562,842273747780321437),(1563,6899915550115629490349),(1564,4280162600086766542898),(1565,133055739805907),(1566,58829979484189),(1567,98967590600734),(1568,7181393949),(1569,8375664084311025746090),(1570,58830382391356),(1571,1040455773099507878),(1572,1094503917571063974),(1573,1094503917638443174),(1574,1121521114201645228),(1575,101716571013289),(1576,121510666354899),(1577,842269349196808334),(1578,9150566928848098377817),(1579,113811198918825),(1580,119857237205085),(1584,1094495120404119727),(1585,133605361377451),(1586,833262699832221838),(1587,1058470170803527855),(1589,121510666248348),(1590,1053965464550211644),(1591,15704367134),(1592,972895731106365592),(1593,8117414163180929892500),(1594,113260167282749),(1595,102816149790865),(1596,1026944424327389329),(1597,806192165813674015),(1598,123705259655192),(1599,35667554911710304935796786),(1600,990912328639144093),(1601,119853277749278),(1602,1094503917571219657),(1603,8523233530552564129959),(1604,8929233021562488823895),(1605,644062579161038879),(1606,11812593830),(1607,74961924229792541808378024),(1608,6863017556719449718934),(1609,129208119345182),(1610,1121524412602171542),(1611,9150679559526484951190),(1612,129204831051806),(1613,129200737411102),(1614,128104850071694),(1615,109412682432649),(1616,927841585306673206),(1617,1058460825156141226),(1618,113259362132049),(1619,65288783476248604570755208),(1620,927841582420713487),(1622,134706416558269),(1623,517963990765748250),(1624,53332421509152),(1625,3758481440),(1626,531485234471354399),(1627,73450914556265487358607560),(1628,8670996655768945770638),(1630,73751338014049648795418772),(1631,129204428857489),(1632,1925349),(1633,11812593819),(1634,62871780211568413543907354),(1635,1117019716348870822),(1636,126457662529583),(1637,1008919575893114961),(1638,1053967119656853683),(1639,129207784276138),(1640,1116991675178483832),(1641,1058472370632253582),(1642,8634098664021563957402),(1644,65893172265768714760347677),(1645,968375087236792473),(1646,9150679559526753444023),(1647,74962366987671961165291689),(1648,8412728729038313152669),(1650,124806650757288),(1651,8412557571359201657000),(1652,134706416476340),(1653,1116992770998689846),(1654,111613048217770),(1655,1058449279075877039),(1656,1099011914909573335),(1657,53331615809565),(1658,990912328102273181),(1659,1098993769745629214),(1660,8154447287659701821638),(1661,7181402141),(1662,129207314825403),(1663,1058467422024335530),(1664,68915671624569631903293594),(1665,927840490828922958),(1667,103366643761295),(1668,32989308600346),(1669,128658296397871),(1671,1103498469489172659),(1673,981870484633411611),(1675,481917598943272974),(1676,486447588594638895),(1679,1035927981665935533),(1680,133056343490679),(1681,963853886832238615),(1682,517946396499173398),(1685,963872585039691799),(1686,963870386016215063),(1687,3947868970543292342289),(1688,1008905284121591904),(1689,1035926881885814886),(1690,8966144560948835467414),(1691,1094495120404390089),(1692,391843957598109727),(1693,4058639521273291726862),(1696,32989040074777),(1697,10048938883754731715258243558865563937642545037318),(1698,32989308665882),(1699,129758144315547),(1700,1094498966815842487),(1701,68613513974664914764382374),(1702,279256166004154393),(1703,30789479956497),(1704,136901614280855),(1705,8265069139324829949967),(1707,4543799557155107736773363735101585),(1709,63),(1710,516143),(1712,1103503417291497651),(1713,70730646769417284110114830),(1714,128656685785135),(1716,67706560945655459191447566),(1717,62870562861605474578579596),(1718,126454038577185),(1720,2914864813214439653390),(1721,8744693534779314937998),(1722,6936696433977169379421),(1723,644064778452729887),(1724,126458199982199),(1725,129207784661167),(1726,788225053955334286),(1727,129207784399023),(1728,1058470169864003759),(1729,842269349196734606),(1730,824254950418817166),(1732,1116992772810154000),(1733,129758144454826),(1735,981863890114289680),(1737,6863017558368784269427),(1739,15052993577442286829634),(1741,62679277158430),(1742,136355684073591),(1743,8633724794875492786192),(1744,1116992773615968284),(1745,8043744286519219970071),(1746,33247747692399012482465833),(1748,8966158054153451397289),(1750,103366643785882),(1752,6863008500583537827867),(1753,66498483964537087903039633),(1754,616563055862937743138854437000),(1755,584374197137547170308611612812),(1756,599228869677587580748571074582),(1757,66498779112442267255906444),(1758,66196547657538609962229900),(1759,534850550051491076043279876240),(1760,35968457975834282608156703),(1761,1117025762320244814),(1762,1094492919233421465),(1763,7674566196924947480712),(1764,941311152100073486),(1767,455617248347785962607578832938),(1768,544969643799273520),(1769,851283145185796126),(1770,128656685768782),(1771,62266653421680964301078556),(1772,1117005969499996217),(1773,9150404814659709632569),(1774,65289853400915678606860424),(1775,136354877857822),(1776,75263491412736369298186390),(1778,4243192539750297198647),(1779,62871558931740610635374734),(1780,126455515504777),(1781,1053962166686457949),(1782,544750745893543643508466991252),(1783,616563056342517056409858875534),(1784,7969817691493806317718),(1785,9187528012779088347305),(1786,1026919682966642856),(1787,100063545024542),(1788,133053121749022),(1789,126456051982451),(1791,1117012566570098778),(1792,9150625516330889363624),(1793,927843781712404495),(1794,1053968764628787306),(1796,1116994974384054330),(1797,1117010369157455950),(1798,10201341985),(1799,1035927980054863896),(1800,981883686357368922),(1801,1094503917571096749),(1802,927827291655610446),(1803,9150548929847785488503),(1804,43866308891222801248818069028651270150),(1805,1035947775424913498),(1806,1117010365802012700),(1807,8929075414271926919334),(1809,56826155070416369027842188),(1811,5718927546100824137750),(1812,8966176086145354850458),(1813,1058459723429658766),(1814,53332421500960),(1816,8154384211972057055372),(1817,1117019163908300858),(1819,1040449725315760273),(1820,133056342990967),(1822,990912328639266973),(1823,1117025758159495184),(1824,8486204901976502370332),(1825,114363102445713),(1826,129206509420689),(1827,1089997567486255182),(1828,1040450275608486038),(1829,1089999768120123498),(1830,481918149437284378),(1832,119310837670039),(1833,98410250362909),(1836,1040455771018895529),(1837,117655731068958),(1839,702640713217220636),(1840,1035945572509343772),(1841,7896044216647773003834),(1842,1067481765285863566),(1843,32989107322927),(1844,355810211233259542),(1845,8633724811370583261200),(1846,1117010364996706320),(1847,128657893728352),(1848,67707889516557680544833558),(1849,981868291314892833),(1850,1053944573560586298),(1851,1067482319471222954),(1852,9150625516330956480680),(1854,1058472370632253615),(1855,8929151935872904601615),(1856,981863890114289745),(1858,6862837367098715881504),(1859,5718846481307531468817),(1861,3947959048583220944927),(1862,680086977596620831),(1865,128658297176175),(1867,119857236893723),(1869,56826413432934087280435375),(1871,8412539555311223431340),(1872,8117414157133615947924),(1874,67707520536671003989885064),(1877,15772278959),(1879,1058472370632253585),(1880,1026941125121343645),(1881,2031713),(1882,6752314571529672384654),(1883,7637861884154690543758),(1884,102814739316764),(1885,945838393240854617),(1886,56825306493165181198278796),(1887,10469777441),(1889,126450683093025),(1890,102814739865633),(1891,62871558931738411075223692),(1892,74961887160654662267519095),(1893,66497856869826268782346380),(1894,123616354679162591376637986),(1895,8671005662968670707854),(1896,74054823978158554413744268),(1897,788223402808139808),(1898,128658296397854),(1899,126458200187035),(1901,15368724513),(1906,3959767066),(1909,68915671633582329186009230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563736 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104204c64d0fd1 0x50c20440418906 0x120c13880411bf2 0x102626f85368083) (w 0x120434744f98fea 0x190c192453788fe 0x28b6174879c944f 0x28c605186430255)) (q (w 0x2346c1825102f5 0x26dc13c82370f3a 0x89436a8217031e 0x34843fa821b0446) (w 0x1b7c3218a1f0142 0x12405182990392 0x1fa47068a3100aa 0x10438084830c9a))) (q (q (w 0x15b43df87f30f5a 0xa6451382711bf2 0x120c32687e91c1a 0x26da020c0410e02) (w 0xa4c41741c981d2 0x9e634580a084a3 0x12409544838436 0xc8c3ad84828adb)) (q (w 0x1b5602485828907 0x73c299482f9232 0x28c61148213188e 0x1c8252fc21f0edd) (w 0x4fc40f4a7185e2 0x256c47c8532903f 0xa444ed8ce7035a 0x20ba47cc1931332)))) (q (q (q (w 0x28447c809d03ae 0x1fd438082a7103e 0x4fc6ce88050c86 0x1cfc02087870c9a) (w 0x75c0f78d06903f 0xaac1578c291dd6 0x1fd40c98999191a 0x36740208787016a)) (q (w 0x1dba417c64d119a 0x564538882f1816 0x38fc09f8643103e 0x1efa47cc73f0c9a) (w 0x1c841ad80ed1492 0x190c0ac80b51552 0x1934466813f1b3a 0x1e7439f80410f0e))) (q (q (w 0x276e0c98b6892b7 0x36744ed8d4f0edd 0x1c04153873f027e 0x38fc40280410f0e) (w 0x2fc43ee49db8c9a 0x4ac56f87bf0092 0x276c524c09d0ed2 0x190c47c879d12b6)) (q (w 0x233471f813f1b3a 0x1e7247cc73f0c9a 0x190c40f89db1492 0x233471f813f1b3a) (w 0x36fa40fc73f0c9a 0x124c554835904a2 0x4fc47c881f016a 0x23346ce86431c7e))))) (q (q (q (q (w 0x1cfc02087870c9a 0x86c10f827884a3 0x19346ce864304f3 0x45a40fc0410f0e) (w 0x24d401e84f901f2 0xa4c16f879d11ca 0x190c19283231096 0x9440ae80b50926)) (q (w 0x1e1c3268d9d119a 0x23e640f87f50082 0x36740c9882f16d1 0x23340208787016a) (w 0xbd45a9482f8c9a 0x2da46638ce70a66 0x4d43908be50522 0x20bc3b7805711f2))) (q (q (w 0x2e1c1ad87bf103e 0x57405a84931552 0x367431f86430fea 0x1043c3864d119a) (w 0x297a40fc2510e7e 0x1043c38d9d0326 0x1cfc09d8a270c9a 0x201440f8701054e)) (q (w 0x226c3df482f8c9a 0x26247cc04900ae 0x3a408981171316 0x12244eb80470252) (w 0x1fd40ad84f90a42 0x4ec1288d9d0c86 0x233440f87010e7e 0x20bc32680410f0e)))) (q (q (q (w 0x4ec321895689f3 0x193440282a70e7e 0x207c38084f90e42 0x190c511812a89f3) (w 0x12243df89578c7e 0x13e41ee8c7907ea 0x9443fa804909f3 0x207c380873f0276)) (q (w 0x13e24adc64d119a 0x1cfc09d82510fea 0x1934466881f0e02 0x23e41ad87be89f3) (w 0x76c299481f80ae 0x361448c8cc711f3 0x256c27c881f0142 0x1043c38643105e))) (q (q (w 0x1cfc32688cd1b3a 0x190c4db425184a2 0x94426687e889f3 0xfac0a085a1103f) (w 0x4aa417c2510fd2 0xe644cd41418282 0x254c20f8a2f0806 0x39fc4a1825112aa)) (q (w 0x2840c989190062 0x1f740a08049009a 0x1fa432186df105e 0x250c020878704a2) (w 0x246447c8c468283 0x1efc02b80a10326 0x250c02087870c86 0x3ec48b8ae4905f)))))) (q (q (q (q (q (w 0x190c3fa888b01d2 0xe6439f82510fd2 0xbcc17a8c2891f3 0x2540738111002e) (w 0x3bc39081570076 0xfcc572834101d2 0x1fa432187f507de 0xdfc258495b84a2)) (q (w 0x1af43ce895b07ae 0x23e43ee881f0286 0x1e1c15984470c86 0x322422681410082) (w 0x111412887e9165a 0x1fa20a0c46f0e7e 0x190c09582510286 0x1240a0882e888f))) (q (q (w 0x1114226873f088e 0x2c04480b28283 0x2ce09582070252 0x10d431a80e30ae9) (w 0x1efc1aa83410866 0x2cc02680570dbe 0x184c19a85430742 0x11ac34e86a10cce)) (q (w 0xacc05a848708d2 0x1eb43f987f5017a 0x1f3c237863f0c86 0x1043c381430282) (w 0x185412887e90e7e 0x5f4158828e8167 0x6ec0e8820302f6 0x2b146748634817b)))) (q (q (q (w 0x57c03d40e3851e 0xb6468081f303de 0x1f742678720866b 0xcd407480ff01f2) (w 0x38c1588a3d02f6 0x190c4fa8243017a 0x9443f481fb0c7e 0x1043c3804d0dbe)) (q (w 0x10143fa804910aa 0x1efc235835508d2 0x21545f4873f00ae 0x1efc02481fb0fea) (w 0x1043c3873f00ae 0x1fa40a1884a817b 0x15142c0433584a2 0x200471b859d0ffa))) (q (q (w 0x6ec0ee80350406 0x1d6a223c63f0c86 0x111e223848794ba 0x2ac454484651d6d) (w 0x3d439087dd0732 0x2364347865101d6 0x3a419a879d088e 0x1fd405e809d136e)) (q (w 0x190c3aa87ad0fe6 0x12412887e90286 0x1efc02686df00a6 0x2f63e7873f00ae) (w 0x2f409580c30649 0x11bc32180b30e02 0x1fa439f81430282 0x33c40240b384a2))))) (q (q (q (q (w 0x50c31f86430166 0x2ce12887e90e7e 0x19a05ec057078d 0x98467440c387d6) (w 0x160a075c28d08d2 0x50c0954335813a 0x133e1ee85a0888f 0x15b22a2c6431221)) (q (w 0x16741c145818c86 0x26dc02a8bb90d1e 0x120431f86430256 0x20246dc438388fe) (w 0xe0c3df816b102e 0x1d543d687f30fea 0xc40dd82510fd2 0x20243ee4383806a))) (q (q (w 0x5ac40b8ae501ee 0xd401886430fea 0x160410a81d70f3a 0x2d412887e91c1a) (w 0x1a2c04e89430e7e 0x20fa2cec0410f0e 0x16743df861387c2 0x76c3ce88010706)) (q (w 0x38342c0821503ae 0x2d438082510fd2 0x1e1c34589430e7e 0x8521c1c09d0082) (w 0xa3411a879d155a 0x24f402087870706 0x131c67d87208b3b 0x2fe426188011a02)))) (q (q (q (w 0x1043c387f514f2 0xbc28189430a62 0xb402c805f0056 0xa3c0c6868b0b3a) (w 0x50c02087870706 0xe0e39f82510fd2 0x20ac03b80791b69 0x2d1405c8233123a)) (q (w 0x93c29989c504be 0x75c0ed80351726 0x64c48c828b03ce 0xe0c02087870fea) (w 0x129431a450380be 0x93c1ed826108c6 0x8640eb80351376 0x1e72252c05f0516))) (q (q (w 0x86c16e8a4b1166 0x9443f4873f0286 0xa2471383830416 0x190c2818943094a) (w 0x1cfc0a180410f0e 0x129604e82510fd2 0x14cc0ed856d1231 0x190c4a18193188e)) (q (w 0x1cfc0a180410f0e 0x1e72281c2510fd2 0x24640eb859d9096 0x50c1c1821b0b02) (w 0x27412887e90e7e 0x1672333c0410f0e 0x17ec130c2611d36 0x303c19c8635170a))))))) (q (q (q (q (q (q (w 0x1e1c231835f08ca 0x50c1c1821b0082 0x140c12887e90e7e 0x17ee333809d094a) (w 0x10cc6748b8504c1 0x1043c3863508ce 0x1cfc0a183830436 0x1fa42fd809d0a06)) (q (w 0x3862130c4a504a2 0x28dc2ce4087810e 0x26dc08280e90e42 0x1b7c1148c290646) (w 0x111c0d8804f15ea 0x190c309846f04c2 0x1cfc0a183830436 0x12943df82510fd2))) (q (q (w 0x90c2ce4105813a 0x1cfc0a183830436 0x41414682510fd2 0x29c2130c0410f0e) (w 0x7bc146824f16ca 0x6341308c290646 0x1043c38105051e 0x50c32183830436)) (q (w 0x41612887e90e7e 0x1e72130c09f0cb1 0x9443f481cb1506 0xac41568c290526) (w 0x1043c382b30e02 0xa4c51641cb820a 0x1e1c159870102a6 0x41412887e90082)))) (q (q (q (w 0x111e07e8d008707 0x54c0e581d30705 0x41414982b30e02 0x1e1c12887e90c86) (w 0x6b44dd41058082 0x1cfc706858282a7 0x26640e5c09d016a 0x12446682510fd2)) (q (w 0x1e1c0828d9d1232 0x72c3c343838082 0x72e12887e90082 0x8a436f81550649) (w 0xa440d6825b1852 0x86c1c182930396 0x190c48c82130092 0x64c46682510fd2))) (q (q (w 0x1043c381051b3a 0x54c2998e788397 0x72c0eb81db191a 0x1e1c0828d9d0326) (w 0x27a439f41058082 0x4143b786430dbe 0x39640ee85328397 0x79c082822c8707)) (q (w 0x190c5d887be894b 0x1cfc082876f0c7e 0x388c07787208a07 0xf5c3ee807909f2) (w 0x9c01a85031116 0x1e1c3fa8943016a 0x86c0dd809d0082 0xb3416883830e7e))))) (q (q (q (q (w 0x5c40d68b070516 0x1043c381cb094a 0x190c39f856d013a 0x2742c041cb813a) (w 0x144424080b28707 0xfbc1a0821f084a 0x1c040b5881707ba 0x1fd44a180b5006a)) (q (w 0x9443f480410f0e 0x15c3df804d0dbe 0x109639f81050ede 0x1e72252c0351389) (w 0x1f7457280f712b6 0xacc6f7816b11f2 0x1fa432187f50172 0x233439f809d04a2))) (q (q (w 0x12960208787094a 0x109227cc3dd0a21 0x15c36f87bf094a 0x1cfc1c18545009a) (w 0x72e0e581050ede 0x72a1c1c10514bd 0x190c082876f17fe 0x72e1c1863f0376)) (q (w 0x1fa41c1c1430e7d 0x72e0e5842584a2 0x10a6214808f12dd 0x10a422b886f0f7d) (w 0x26dc095804900a6 0x307c3aa87ad0fe6 0x190c082876f013a 0x14441f383e9134e)))) (q (q (q (w 0x1fa4212873f0282 0x1f3c0a084f904a2 0x10a621282510fd2 0x1fa4240847f0165) (w 0x2ce082876f04a2 0x14c330808710f1 0xb8c16c879c810f 0xb7c074808702da)) (q (w 0xc8c4db82550546 0x1d543d687f3064a 0x274082876f0c86 0x2cc03181cb084a) (w 0x1e1c21480b50e02 0x14441f4873f0082 0x9443f4821f0166 0x10a405a8701084a))) (q (q (w 0x4143b780410f0e 0x109404e86430256 0x27a436f40878e7e 0x274212873f010e) (w 0x21e082876f0c86 0x224005819f126d 0x4ac0948207040a 0x215471c419f84aa)) (q (w 0x2ac04f87cf0552 0x195433486510d02 0x1d543d687f30fea 0x373a04fc0870082) (w 0x1e1c31f864303ca 0x21c082876f0082 0x94428887e88397 0xc940cf832283cb)))))) (q (q (q (q (q (w 0xaa626687dc833f 0x5043e7846f12ad 0x1cfc082876f00ae 0x50472487ce85c7) (w 0x190c06785108283 0x255415440cf8c7e 0x81c02482510fd2 0x269c149828f02fa)) (q (w 0x21c31f8643064a 0xf74082876f043e 0x1fa40f283e10f7e 0x796020878704a2) (w 0xb8a154cda50241 0x79412887e907c2 0xb8c0a087be85c7 0x50604381e508de))) (q (q (w 0x38c4fa824317d1 0x2cc38040e388d2 0x11ac1aa80e30566 0x21c020878708de) (w 0x3674082876f043e 0x38a059c1411286 0x1e1c23583550246 0x21c082876f0082)) (q (w 0x7960a089431b3a 0x1a3c00980910189 0x27c330851107d2 0x72c6a1865b02da) (w 0xa7c151828f02fa 0x1fcc19283230526 0x18fc32187550f5a 0xe8404380410f0e)))) (q (q (q (w 0x2cc380815100a6 0x1fa4082876f043e 0x1fd40f28b6f04a2 0x5044a180491b3a) (w 0x18fc32186650e7e 0x87c04380410f0e 0x38a009c1050ede 0x1264159846b06aa)) (q (w 0x41402087870026 0x5046ce8943010e 0x24607586348027 0x2441b78ac5051d) (w 0x36743b7812308d6 0x41404381411286 0x1442020c0410f0e 0x1efc1f0804108de))) (q (q (w 0xe0c12887e90026 0x1722009c2510fd2 0x4c2e440418b62 0x44c40a80e6810f) (w 0x2ce02b812c813f 0x3dc3ee40c58622 0x1b7c09f873e81c7 0x41602d8dc681d7)) (q (w 0x2ef400c8517025e 0x3ac39f81350e42 0x5061c187e90fea 0x1efc0a8c5af0b91) (w 0x5060098d5b0282 0xbc43908033022d 0x1f20e5c31f05be 0x7bc6b541e5805e))))) (q (q (q (q (w 0x35c03789990236 0x1cfa0f2c1e501aa 0x14840f28721026a 0xa6c3c38293025e) (w 0x1fa40a0864d100a 0x16b404341e58706 0x9440f287fc84a3 0x290c1db8d5b0396)) (q (w 0x1fd40a0812f0a42 0x290c01f83830fd2 0x1fd409781410a42 0x290a0e5c3830fd2) (w 0xe0c3f487f5007e 0xedc017808083cb 0x290c0e581e504a3 0x1fd40a0812f0a42))) (q (q (w 0x1e1a0e5c3830fd2 0x2cd408941e59ba2 0x14c206ac0cb01aa 0x333c0d881a50abe) (w 0x7d461480850b4e 0x45c504809301ae 0xac02d802d0226 0xa340f242e383ee)) (q (w 0x30a408d825d05be 0x35cc00b80db01ae 0x1c8406a82e300fa 0x7dc39f8d5b026a) (w 0x4bc29084930396 0x1fa40a0864d100a 0xc0c2e440d58706 0x16a40c5876f01b7)))) (q (q (q (w 0xec6dd41cb8026 0x4bc39f81350e42 0xb8e6ad862c83cb 0x1aec01885971002) (w 0x4c0e581e50066 0x1efc2d78c7907ee 0x1fd40a080d507ea 0x46a06ac3830fd2)) (q (w 0x72e2d481f703ea 0x796050821b1985 0xe8606a8315043e 0x109608980d70109) (w 0x10a62908a43008e 0x98c614806b18c9 0x45403a804501ce 0x146c63c80950226))) (q (q (w 0x1cfc09a87210852 0xc5410f80a10742 0x4bc3fa80d50436 0x3ac0a083830fd2) (w 0x1c0409d873e80d7 0x5c42bb406b80d6 0x3ae02b8d3a81ab 0x36a18ac2f10eb5)) (q (w 0xdb450a43838b62 0x11bc27c43a186e6 0x115e23789a68853 0x11fe6ae85b11039) (w 0x12061ab84cf07a5 0xf1a252c0591b05 0x291c10c44f987ca 0x75c1448ce70426)))))))) (q (q (q (q (q (q (q (w 0x151626986b08a07 0x16061ed834308b9 0x21022b0c1930ac1 0x51c4db459d89a6) (w 0x184e1c284b68bf7 0x1cd232dc3dd0935 0x198636c87e71a5e 0xda333c23b12b1)) (q (w 0xe644e3816b00be 0x1a0601a861e8cd3 0x77a34ec04f0789 0x13409446818d02) (w 0x19266b186488d43 0x1e42358cd0b0b91 0x2823aac79d09f6 0x211c05046b18d62))) (q (q (w 0x168449c89b68f5b 0x1b2c4b18790903b 0x1df46a086f68d97 0x74e0ec81d2903f) (w 0x20be3e5852d1021 0x242a420c1cf1af9 0x26da254cdd50952 0x11441e4445388a6)) (q (w 0xefc22e4451825a 0x17221dfc4b7025a 0x139c6d948f9910a 0x1f3430887849217) (w 0x24de13a8a268f9b 0x8b60b881750459 0x157a49cc3eb0b41 0x8640d880491282)))) (q (q (q (w 0x2f7a49ec18f17ae 0x21741eb83d90716 0xd041ab8a1492ab 0x30e00180c292af) (w 0x1e124acc5b70b91 0x7044b8495b9a2e 0x26dc0948d09000a 0x11d434741c185fe)) (q (w 0xd41ed496388e2 0x25c65ca878892df 0x11524cdc2e70c79 0xdb45ce4407880e) (w 0x32321b6c3d707b2 0x16411949db835a 0x75c513cc8d0432 0x28f66ad8bc0946f))) (q (q (w 0x239a523c135136d 0x6408248e78512 0x290c524c521177a 0xfd40bd80931216) (w 0x29761cc8c6a9497 0x2ea52fc2dd1979 0x38452f82891356 0x50427d892694bf)) (q (w 0x96c4d585e1000e 0xd410c8a5f0556 0xd0421e843f02f6 0xdb452e89e113be) (w 0x20841bf84c7074e 0x50652583f500ba 0x14841b6c38f1485 0x5061fa88210282))))) (q (q (q (q (w 0x1e7a27dca430a41 0x271c0a04a4b8536 0xfd44e3414187ea 0xdb61b6882094e3) (w 0x2c43aa8d13136d 0x29d648a85c88eab 0x227c3b94a7f9ab6 0x1c2f08a7f0eaa)) (q (w 0xaac12d8a931356 0x10fc52f829312d6 0x2ef44ef8341087a 0xa410c807d0032) (w 0x5041ec837f02d6 0x131c3268a711ab6 0x20841fa8521074e 0x8a410d836d02f6))) (q (q (w 0x1743b3822b00ba 0x29744f0414187ea 0xe2c521852109be 0x506410814107ea) (w 0x1c1438a86b90e19 0x1e44493887086db 0x3bc25a47559ab6 0xa4c3aa836d096b)) (q (w 0x12d4493475597b2 0x38404e86cb06da 0x7bc6768bd90eaa 0x10fc5c48d5b1ad6) (w 0x14845de8341098e 0xe6c03e8a430032 0xbc01a8029071e 0xe641bf814107ea)))) (q (q (q (w 0x5041fa86a88283 0xdb609a87228283 0x1e1c39f806b1569 0x1d5630880da896b) (w 0x1244ca4767800e 0x26ae305897490e3 0x2976102812b163d 0x4a52fc3730805)) (q (w 0x6542af4a718c0e 0x2a5642a87ce9507 0x25d254dc0410141 0x2c454a4aa18b6e) (w 0x165a54ac7f5013a 0x1172556c39b03b6 0xc3c1414aaf8162 0x25261cb8948861f))) (q (q (w 0x2192559c5af0789 0x2ae60ec8215034a 0x38424d4c2991351 0x1442561c2af0556) (w 0x87c4834acd88ee 0x25e426249078436 0x4fc45849798986 0x2b3e188812a9163)) (q (w 0x172256bc9430b91 0x356c095873b14e2 0x12404e82491022 0x2bae02c889500be) (w 0x164c687833b0b51 0x15c42998e510c6a 0x5bc57582971372 0xbc0eb82850492)))))) (q (q (q (q (q (w 0x7bc51b4aeb80be 0x2bac1448aa3191a 0x172251bc64d0056 0x306c52e4aeb9036) (w 0x1eec63f87b094bb 0x250c3d987bf0f7a 0x1bdc09d87348f63 0x24c43f24af19c1a)) (q (w 0x1cd473487b49263 0x2c0e23c86c495ff 0x328a583c6090025 0x2de405c4b0b874a) (w 0x3b446874b1596de 0x247c22c4b179ac2 0x250c3d8800708b6 0x247e58380068f63))) (q (q (w 0x3fc47484611561 0x320c198872e91d3 0x36a58dc7350663 0x1334596caf51c8e) (w 0x2c6c60f87b30f6a 0xc8a59ac5b11aba 0x320c39a4b379ab6 0x2cee16f875a9673)) (q (w 0x1c124e6cd5b1399 0x3e44e68b49862a 0x9c58b4b5181d2 0x2edc16f8c7505b2) (w 0x2d7e5a8848696af 0x9c58b8e691691 0x2d445ab8b5f059a 0x295a5a8cd5b013a)))) (q (q (q (w 0x4bc48b889501f2 0x75c51b821896af 0x15c459a4a378512 0xcec6808b150c6a) (w 0x34025afc09d067e 0x2cd629e8b350ae2 0x1cc0dc892b187d 0x2d404c811300da)) (q (w 0x157c2988bf90f62 0x2cd431a846f1ca2 0x28404e84c316be 0xb6417a80611ab6) (w 0x1ce4d3873480db 0x2cd431a846f0256 0x3402495cd5b013a 0x118431a853d1be6))) (q (q (w 0x138c558861f09c2 0x28403684c71256 0xac01780491ab6 0x57c528406d8046) (w 0x187c19b83ab016a 0x2c6a275c4eb12f2 0x13ac2618d5b0256 0x1b42f6856902de)) (q (w 0x90c124823516a2 0x19341448285013a 0xbc0248d5b0142 0xb6451b80610046) (w 0x343c31a406d8056 0x13ae14280950196 0x264220848b0c69 0xa1412184eb0172))))) (q (q (q (q (w 0xcec58e8ad689d7 0x6c41af808507f6 0x34042b98571036e 0x2d5c275853d0c5e) (w 0x2842d882490986 0x8c015802f1ab6 0x245c0978a3700c2 0x2e2030c64d00da)) (q (w 0x6dc54480e7089e 0x18bc68085730ae2 0x24ae16c89090a7a 0x13f601584fd0f61) (w 0x2fe427e80b515e1 0x11bc728855f0a62 0x184656892b0c6a 0xb64036812f122e))) (q (q (w 0x92411a802f0056 0x19341448285013a 0x1f8c5ce803680c3 0x245c7068b57021e) (w 0x2cb460f87b480db 0x1ce2d88d5b00e6 0x1ed4087c4cd0f65 0x131c2608b39183e)) (q (w 0x356c16c806d00e6 0x245c039406d88de 0x1b407f80f9129a 0x118424a848b0132) (w 0x11bc326809d016a 0x3fc4c687b080db 0x3b6c3f144fd8a62 0x131c5ce80731257)))) (q (q (q (w 0x2fe43d884c11562 0x1274251841f09fa 0x157c298806d0172 0x193404e846f1ca2) (w 0x2d5a036cd5b0142 0x35846878b510882 0x356c51b80a10c9a 0x6dc0d8807a80e7)) (q (w 0x225407c8d010076 0x107e29e812f122e 0x282220cca51995 0x107c6ad8a37090e) (w 0x2c6a251c64d00c2 0x128c07480ff136e 0x356c326809d083e 0x1b431a44a380c2))) (q (q (w 0x92411a80610946 0x28dc14482850486 0x6e449d406180e6 0x22541178c1b003a) (w 0x3072036cd5b0142 0x245a251cb1b1cd2 0x1b4251812f1aae 0x2d424a848b0132)) (q (w 0x157423788e90f62 0x356c050809d0c6a 0x1ec44a406d8a66 0x31642d044a3825e) (w 0x2c7405c8aff02ae 0xf7440483fb0676 0xb404e895d00fe 0x29741af8035004e))))))) (q (q (q (q (q (q (w 0x15c40db81b10946 0x14f4317817b0ae6 0x774013803500da 0xb416682d103a2) (w 0x16c403980610376 0x19346ad8a370142 0x2741218249046a 0x1f92030c289050a)) (q (w 0xe0c036ca710b42 0x226426687e480e7 0x356c03985c914e2 0x15ce59c85a089fb) (w 0x15c4606844509f9 0x5ec4a383db07ba 0x77401a816b1116 0x92401682d103a2))) (q (q (w 0x28432680610486 0x13f629e8d5b146e 0x2c1c0368ae7000d 0x1ec62e4806d8a66) (w 0x2c1c725835b000d 0x194c36e80db1c86 0xb6416f8c6d07d6 0x356c3d883dd138e)) (q (w 0x3fc07c894c8f63 0x251c3d884871133 0x1ec66ad80a10c9a 0x5ec01581f505b1) (w 0x14c42a9857107b6 0x1ec41cd8593167e 0x90c124853d09fa 0x13f651b80610512)))) (q (q (q (w 0x2d4c07489b71691 0x7746ad809d05b2 0x8bc06681128f63 0x16a402d84eb0762) (w 0x253c01b82fd02f6 0xd6c05c87b1059e 0x14fc0fb85310abe 0x7741cd8593167e)) (q (w 0xa2414282430492 0x356c51b80a100c2 0xec20140cd89fa 0x205c1eb80370086) (w 0x2d443e801c8807 0xa7411789430372 0x1934680840300b6 0x29c4421806c803b))) (q (q (w 0x31b401b805b053a 0x742b4894d03e6 0x251c3268061050a 0x334299855d146e) (w 0xb7c14484fd0492 0x33a45cd401d859e 0x1fc2036cab10c3e 0x6e63eb87e3188a)) (q (w 0xa14121806d003a 0x92406684fd0c9a 0x166c6f5401d85be 0x179c31d86391cde) (w 0xe3c0dc8b150c6a 0xa1416f801d0732 0x18406684fd0c9a 0xf7440e850e803b))))) (q (q (q (q (w 0x3fc07c89c71132 0x253403941b99ab6 0xf742318635162e 0x5ac1ed886300da) (w 0xb640168027006a 0x14cc2ae82850486 0x28406681b909fa 0x1843268d5b146e)) (q (w 0x1b6124809d0512 0x7603682cd0039 0x32b409388150c69 0x35ac275839916ae) (w 0xb3417a841f0806 0x4bc51b82850492 0xec030805b01f2 0x193400e8917112a))) (q (q (w 0x10fc34084e880db 0x7440b583ab016a 0x2d4c08b8e230222 0x3e401d806d05b2) (w 0x740978917112a 0x90c124864d146e 0xe6c299401d80c2 0x2fe2030cae7138a)) (q (w 0xf41bb406d931a 0x3360ec858e80e7 0x20ea093c1bb069d 0x20442e441b98c02) (w 0x8be742879083e7 0xb3e07784531625 0x212c16f8aed0e19 0x23221a7c21f0eb6)))) (q (q (q (w 0xbc416784450906 0xddc167873a86ef 0x462167cd5b0c1a 0xd1421a84310066) (w 0x1af21bbc52d118a 0xac46d44403899a 0x2c1c17a8aec883f 0x6f41a780a0887f)) (q (w 0x9241678d5b087e 0x111405d434f960e 0x217460484e8887f 0x1bac0ab8de1022e) (w 0xa4c12a816d0546 0x32cc3ad88790eee 0x12442880a115ea 0x26dc09580e901ea))) (q (q (w 0x129c54686cd008a 0x7840bb816f160e 0x1dd430187890e52 0x10fc17a877f0e8a) (w 0x13346ad82cf0e16 0x28fc308834f0efa 0x18441a7877d099a 0x7863268788808b)) (q (w 0x11212ac6110c06 0x18441a787890c9a 0x2f5453040458c06 0x133451f812a8547) (w 0x1ca430882550efa 0x49c3c242558c22 0x63c55c85230432 0x1243c08b070546)))))) (q (q (q (q (q (w 0x180c3c484451af2 0x2ac4db41278c22 0x4840b689731776 0x18fc19182ed05de) (w 0x1dfc3a287750c1a 0x2dca090c21f0c22 0x14c09087cd0a5a 0x2c1c0ce81270142)) (q (w 0x23da090c4451af2 0x4845e2887f048e 0x1844394870b04aa 0x25fc10b4121960e) (w 0x49e29781931516 0x39820cec2490a0d 0x49c2968b5b01f2 0x49e5838249088a))) (q (q (w 0x28412ac2df176d 0x2c1c12488f70547 0x1c12093c049024e 0xa3407c809d0256) (w 0x1c8a1a7cb070492 0x180c1a78c4d01f2 0x1114583819d024e 0x69c4b5817a824f)) (q (w 0x27fc0eb82a2869f 0x114090812715e6 0xb3c2538b071ab6 0x18441458772808b) (w 0x1245c583da8243 0x133457a812b0f1a 0x32542a98793013a 0x18443b986350c9a)))) (q (q (q (w 0x175c296879b0a46 0x1e64301879f160e 0x29b43c941278c1a 0x11bc301879f0c9a) (w 0x1cac09081270547 0x133473189a68243 0x49c3268792824f 0x18443b981210566)) (q (w 0x111402286030f3e 0x48c05041219ab6 0x18443b981210326 0x356c30680450f32) (w 0x133448083d8824f 0x4ac024864d0f26 0x1b3a21fc6030f3e 0x1e4c42b84ed00b6))) (q (q (w 0x175c31a864d093a 0x274695844d051a 0x18443b98445087e 0x1e5c301879f0e56) (w 0x283c3c6443f960e 0x14b43cd8523087e 0x49c3068799160e 0x356c09085550ab2)) (q (w 0x486022860d0f32 0x18d436785f51139 0x4ac1598049009a 0x1e4c536844d1cc6) (w 0x22bc05082a30c9a 0x18443b987970e56 0x1e7c5b88445160e 0x49e30687990c06))))) (q (q (q (q (w 0x1d1c3958e03033d 0xa8e10f87950f16 0x18fc45780a1024e 0x18443b9860d0f32) (w 0x11c423a86b4824f 0x133453685a10c6e 0x120c176864d0f26 0x1e6430887730c12)) (q (w 0x1e2c301879f0c1a 0xd042fa8376887f 0x163c1c681eb03d2 0x16642cd879b1c26) (w 0x15bc222843f0f2e 0x1e6409385711856 0x180c3cf8abf0c1a 0x2c1c25386110ee6))) (q (q (w 0x7ae0c98c46824f 0x49c0f582a30141 0x1dcc3cc870d0242 0x111431f8d5b008a) (w 0x116167860d0c22 0x1682090c30f0259 0x76c48c4127929a 0xc448c8ed6825b)) (q (w 0xf6c1d283d88547 0xc3e04e85d8859f 0x2b121bbc875136d 0x74147443f8aae) (w 0x11c601a888a88a7 0x13ae0b589c705b9 0x221c2b287711a91 0x13f63dd88110f82)))) (q (q (q (w 0x13f415681bd02f5 0x5f43dc824913e6 0x1a9457644fd834e 0x233c050821f0526) (w 0x13f46ad82870492 0x23fc29184a889fb 0x2bb40e881f514f6 0x12a62f3824902ea)) (q (w 0x9242548a991a05 0x356c45044a98322 0x30f43d9450f8b62 0x6ec16e855781fe) (w 0xb7c3de8dd70a1e 0xb742ab87108c3f 0xb7c30f81d105ea 0x296429687bd15da))) (q (q (w 0x2840c8817d0492 0x2eda2abcd5b0326 0x2bb416f82f504ae 0x12a432685f702f6) (w 0x64c0c880a10aae 0x1cba12bc7b91ab6 0x3a407c8711148e 0x2741248d5b05ba)) (q (w 0x4bc4ae88b48953 0x29bc10f83230aaf 0x12a40eb80a11bd2 0x13f41468d5b05be) (w 0x92447b82570492 0x155c3ad80a084af 0x340c0d681b313b6 0xb7c13184a903d2))))))))) (q (q (q (q (q (q (q (q (w 0x95c4fd8a8b11ee 0x29620d9c2491ab6 0x2e212bc62b189a 0x2a2c6a4852f138a) (w 0x15dc2ae83608953 0x12a415780b519ca 0xd41ed881704ae 0x2a2c0f481dd005a)) (q (w 0x18b212bcaed1316 0xd844118c3111ba 0x19341fa80b50953 0x205c1908917028e) (w 0x3e4019802b07b6 0x2a2c149825705ba 0x9242758aed05be 0xfd466d84a884af))) (q (q (w 0x12a648b81470c9a 0xc8c0f2c75b03c9 0x2bb416f82490952 0xac019881701f2) (w 0x13ac019802b07b6 0x12a612b82870492 0x218c29784651449 0x15040bd44eb87b6)) (q (w 0x6442ac85df0d12 0xb401a83db09d6 0x12a44ff8a6903d2 0x95e576824904ae) (w 0x7a41a78ce511e1 0x98c0d3824913fe 0x33940de89f283d3 0xac1ed8d490ab2)))) (q (q (q (w 0x69c13181e90066 0x2bb412b8291051a 0x69e6ad81b30492 0xa3414881e915e5) (w 0x114c14541b38492 0x7a64c18c78837b 0x7b212bc41b0171 0x16f405e41ed8a7e)) (q (w 0xa460ad890a817b 0x23d2075c5bd01d5 0x16bc27c434f85fe 0x12a61d8883c88a7) (w 0x27e20a0c15d0281 0x5bc03944eb8276 0x816188820480e7 0xeca27cc311108d))) (q (q (w 0x16bc57043b38672 0x155e17f864089fb 0x116a30fc16716c5 0xb44473445b8c1a) (w 0xa8e01582a285a3 0x32d231dc2ff0d79 0xbfc49446418b6a 0x67e182819e8d03)) (q (w 0x3aca182c3030cc9 0x16c441646658c2a 0x190630486408d13 0x1e22084c60f0211) (w 0x3fc13346a58d4e 0x1ad614d872884cf 0xf5a2e1c21b0b85 0x1f7a35ec817174e))))) (q (q (q (q (w 0x1dc639188031452 0x1c8c370875f0fbd 0x12c40748d748ebf 0xdbc21f47b1896e) (w 0x29c4498854a86df 0x1834398443f8fd2 0xe941cf454b8e76 0x1f360158072873f)) (q (w 0x22ca21fc43f0fc9 0xbc404481d843a 0x1afc2f048238056 0x1bd4051877a907b) (w 0x40675081009087 0x1e7a423cded0229 0x172243ac6ed054e 0x212c39548798c0a))) (q (q (w 0x1ecc07b878c910f 0x3dc309489d8e5e 0x87c60d82048c27 0x228657a8710840b) (w 0x1d0a1efc3df0db5 0xdf442f4743834a 0x9fc129808c86fb 0x38b4452485f8502)) (q (w 0x4bc08b8916918b 0x1ad635a874091cf 0x1a72474ca4b0ee5 0x1cd43da86d91996) (w 0x1f4c3da87e7070a 0x23c64a686528d3b 0x23d63b9860f0f31 0x3502480c9950e75)))) (q (q (q (w 0x8a465f490b85ce 0x24c611386c89253 0x1ad41924887910e 0x2a34497493b9ab6) (w 0x1cd24b5c8a507be 0xbc438649739aa6 0x40408a497f85ce 0x1f042dc87fe8203)) (q (w 0x130c60284c49307 0x16340f6859693b7 0x27ce1cc8eb083db 0x2cf24fcc60f0b91) (w 0x16a46a34a37873a 0x10f431a857502de 0x2d84296834112f2 0x15d61cb8af90a76))) (q (q (w 0x15d41d883ab14ed 0x76c5134575872e 0x1d2c0f1861e944f 0x1b94153874083c7) (w 0x8a41158c3e947f 0xbcc525cc77148f 0x297632688dc94a3 0x51a530c2830b91)) (q (w 0x5c45254a5194a2 0x29465288b649497 0x51a53bc8dd14c1 0x101467b4a5194a2) (w 0x2a6626986c3172a 0x91c2ef886105a9 0x18e42f389770e7e 0x238c39e8c6f0c9a)))))) (q (q (q (q (q (w 0x19344bb486185e2 0x91c6fc873f0b9e 0xb5429182350486 0x7ec4308873199e) (w 0x5045238229057e 0x23842e448618e72 0xa0c105864d1316 0x2a6407f87328417)) (q (w 0xb7439e864d0e82 0x50439788e30416 0x9ac12e82df0e72 0x326c530420b948e) (w 0x2184105864d0e82 0x245c63b814111c6 0x82e52887390e0a 0x82c5258dd316c9))) (q (q (w 0x1b240e182408417 0xa0c02f805b0142 0x17c05085b70092 0x22fc42d42418506) (w 0x21861ad8a070862 0x17e4439c64d1bbd 0x69c120872a8bf3 0x1cea120c73d0772)) (q (w 0x2384307849110c2 0x9062fc82410e52 0xfc440a89df140d 0x377c1ad89c507b2) (w 0x1ce412087390c9a 0x123c17c88728483 0x6c4f084dd09b6 0x90652e87390482)))) (q (q (q (w 0x2bf22fccc010b92 0x1c14263864d12ee 0x1cfc430c739177a 0x292e141883a90e7) (w 0x17e614185f910e5 0x1722439c5ab0f35 0x99406f4a519c96 0x3c4386426581ca)) (q (w 0x3c6689879101de 0x1cf252ec1c30f79 0x4fc3664a999c9a 0x2b8609f86d695af) (w 0x2f7257ecdb10ef5 0x39043914aff80ae 0xe1422884b6960f 0x1b92228c0571ab6))) (q (q (w 0x6a23ec74108fa 0x20340614b139386 0x19a061cd970cc6 0x30c49c466386d2) (w 0x13433187190e1e 0x13411082070442 0x18c72f870509da 0x123423440639aba)) (q (w 0x9dc2e440c3882e 0x131c49c46638386 0x2cb62e38b4c962f 0x11dc22c4b35805a) (w 0x60c2dd855088b3 0x2b5e56b87288aa3 0xd6c59ec39b1799 0x156c3178a809693))))) (q (q (q (q (w 0x10e464283408c5f 0x2d461ee8cb08873 0x29125a9c269022d 0x3dc25b4a458076) (w 0x874026819e96bf 0x2dc621780de96c7 0x6f25b9c2f10e39 0x2c143e34b758c62)) (q (w 0x14e429a87d50fe6 0x14e623b84548a6b 0x2baa3e3cae10e65 0x4ec3a047f383f6) (w 0x212c3c94ae18e06 0x2c1635b879895d7 0x1f625bec0070c1a 0x2dc25bfc73b03fe))) (q (q (w 0xe6c53e4b71886a 0x112e02f844a94fb 0x4bc49a82b31641 0x51c249870505e2) (w 0x2c8638284d3122e 0x2e0639c81350e35 0x62c05080bd09dd 0x249c0358b2102f6)) (q (w 0xfdc1a084150186 0x356c1ee83f507f2 0x52c5c38aa90686 0x24d41558469080a) (w 0x245c249812f016a 0x11a2277cb81028e 0x148405a89e11876 0x51c24984ef1702)))) (q (q (q (w 0x6a49ac917025e 0x27844ef89350d52 0x11a42908b810296 0x51c24984ef016a) (w 0x26a354c917025e 0x11a421886a906e2 0x2d455484930a42 0x51c48b812f09de)) (q (w 0xfc0b580368d53 0x24d602d89c7071e 0x504040802907ad 0x245c09783f500b6) (w 0x277e5c0814b028e 0x277c70e81510e21 0x245c3268d5b0d52 0x2c8670e85c88d53))) (q (q (w 0x1c425c0c62d0e3d 0x226457a4b8593be 0x193448b87170e22 0x2e2e1ad871c9713) (w 0x2e244e38899099d 0x2e2632689170e2e 0x239405081d1090d 0x2e2400e871b1332)) (q (w 0x7632689171ab6 0xb7c0c58b7b0d8d 0x2840c68aa319ce 0x7438e8a710706) (w 0x1c6c1248b89122e 0x766ad81bd0c9a 0x75c050891704a9 0x23dc6ad864d05ba))))))) (q (q (q (q (q (q (w 0x2b9475c4255803a 0x1c5c12a80e91d8a 0xa3404e8d5b0c9a 0x17144cd401d803a) (w 0x22ca12ac84b0b42 0x25fc6ad81e583ca 0x193448b801d0e1a 0x17165f98c8c890f)) (q (w 0x1b1a472c6b70141 0x1644724b7b9312 0x23c438f48e596f6 0x7dc01f859312f2) (w 0x245c472897f006e 0x7438684870c9a 0x29c40c3403f9ab6 0x1c7c38e852f157e))) (q (q (w 0x62c0ed817b0906 0x23944bf871b1b0a 0x74386864d122e 0x2fb405044879ab6) (w 0x245c4bf803f090e 0x356c00e870d0c9a 0x1c344bf8bec807f 0x121e3268917003a)) (q (w 0xd42438ed30141 0x193448b88e5007e 0x2dec6ad801d0e1a 0x193448b801d0e1a) (w 0x183c5c58006803b 0x390c38f862d0c22 0x1c5c1ee8e5f0eda 0x743858d5b0c9a)))) (q (q (q (w 0x356c1cd8b80807f 0x23963268916890f 0x47c5e685590c45 0x16c42d680a10e3a) (w 0xb8c38f84871ab6 0x282243cd5b0b92 0x2f3409986c700c6 0x356c32687171c6e)) (q (w 0x183c38e835b0c7e 0x1c2c2438611000e 0x23940934063803a 0x1c5c01f80630732) (w 0xccc1a9403f8c9a 0x23c32c86930d36 0x201a031ca550962 0x18a093c39316de))) (q (q (w 0x240938715129a 0x1c6c1e186b30686 0xf842d7870f0e0e 0x19341bf87210e2e) (w 0x1c307803f0e22 0x74385860b0c22 0x245c01f88a080c7 0x3162093c64d0e2e)) (q (w 0x18c09384c710a6 0x184430580070e42 0x74385864d0e2e 0x18e48b85a0803b) (w 0x4ce10d821f112d 0x49c62c839d1701 0x7432687171ab6 0x25fc0f2870c803b))))) (q (q (q (q (w 0x316426180ff122e 0x743268717098e 0x1c441f080631ab6 0x763268717007e) (w 0x2843868c770d8d 0x32cc174821b044e 0x239400e8293064a 0x87c733401d9ab6)) (q (w 0x9fc0568236807f 0x1c34382817d0d06 0x2843638c77191a 0x87c11382250446) (w 0x3684586831f0436 0x1c8c38787190e16 0x1aa42414063803a 0x1c8c0a886010e3a))) (q (q (w 0x2752031c063003a 0x356c031412782e2 0x796339821880c7 0x16bc00e8da10b91) (w 0x172c39042378606 0x74391897f15da 0x36a181c30305be 0xc0c11b4333819e)) (q (w 0x79211bc0630b5e 0x23dc16c82350056 0xb7c391897f03ae 0x8dc384801d0e16) (w 0x2d44cc41e580c6 0x29e422487128607 0x17fc2e889b7160e 0x1c8453586a91232)))) (q (q (q (w 0x3fc01582d1046a 0x2bb43828d5b01d2 0x25fc0eb8aa311ee 0xb7c11b870903ca) (w 0xee400e872300c6 0x7960a58b6280c7 0x1c7431185591559 0x16ac2d687090e3e)) (q (w 0x8de03187110b62 0x15642918a850e39 0x743918623155a 0xb461a180630e22) (w 0x74391882d0e39 0x1c1c38c81e486a7 0x16c438286c70e1e 0x356c02f805b0142))) (q (q (w 0x1c8a0f2c0630e22 0x2c82224c01d0d12 0x74224871d138a 0x38741688b808893) (w 0x8dc2248709003a 0x356c38881e507b6 0x18045c042d180c6 0xb441ad871d1d56)) (q (w 0xf6c11b84490e12 0x356c00e872303ca 0xd4a0f2c0630e22 0x121c38842378b56) (w 0x13bc36542d180c6 0x29944ff809d0e0a 0x368470e872110aa 0x1c7c11b82d10bfe)))))) (q (q (q (q (q (w 0xd401783990736 0x356c38881e50066 0x74391871b00c6 0x18e6ad8320803b) (w 0x7962ae81b5198d 0x8de1bd81b70aed 0x101418988bf12ad 0x179430b85230b9a)) (q (w 0x39dc2c742d18b8e 0xdee2df863c86a7 0x2244678823905b1 0x1b7211cc41b0982) (w 0x9d41744449844e 0x16fe1678340890f 0x1cea2f2cd7707b1 0x27b230bc60f026e))) (q (q (w 0x188e19c848b082e 0x142a27fc4ff13d9 0x2dbc1c88853098e 0x1eec1f087ef08de) (w 0x106c448852f0c1e 0x182c00982bf1112 0x142e1388611000e 0x27b419b8a3709e1)) (q (w 0x2244297850b0a0a 0x1844003841b057e 0x1f94305801304e2 0x26444da450b8c1e) (w 0x28642978341109a 0x19ce20d87ef1122 0x2d8438e86171091 0x12545b7838b10a6)))) (q (q (q (w 0xafc285867308de 0x184400387ef1112 0x1f94305801304e2 0x15d4426450b8c1e) (w 0x28342f0852f0d7e 0x122c2fa86231746 0x222415f850b0672 0x9c430880070836)) (q (w 0x2224326860b0026 0x3b0c3f2450b84e2 0x4c279873a8aeb 0x9c428588a50c16) (w 0x19343f2860f05ce 0x142e30782711112 0x185e1258ac71d95 0x16fe1ad8bef0b7d))) (q (q (w 0x18d2339ca07082e 0x9142834683907a 0x1e7c0c388028d27 0x26dc02587608d53) (w 0x3342025c2ff0256 0x3714249818b170e 0xe2457086e1016a 0x1ace3a0812f027e)) (q (w 0x1c841788a3d0e7d 0x1afe0ec82d901f2 0x1972043cd5b010d 0x4c02040018002) (w 0x109232ec76f1ab6 0x2494262442582ae 0x1b5455c41c5838a 0x1fd45ad8b4d0a06))))) (q (q (q (q (w 0x72432e81d7013a 0x1cfc04e806b1ab6 0x17242d588008393 0x724009cd5b0026) (w 0xa6c34587868393 0x356c42583210436 0x140e3ce82e70cba 0x356c02481290e7d)) (q (w 0x356c54a89b68e13 0x356c4bd47098e12 0x103405583be8e27 0x1036772879c877f) (w 0x14da12dc25b119d 0x74c516426184c2 0xa6c035865d1ab6 0x32e42d787be8a6f))) (q (q (w 0x267c3ce80f70fba 0x1fd435384b50092 0x1cfc043806b0cba 0x1b7a25ac7870026) (w 0x1ac6ad8769197e 0x19745a487bf0e7e 0x6ec20646df8026 0x1240928215133e)) (q (w 0x2cc2206c73f0cba 0x3dc39087dd16c2 0x2d6a38ac7f501da 0x1c543ce81d9049a) (w 0x11ac1ac840d0252 0x19746ad86df013a 0x1f3c009873f00d6 0x1264759424d896a)))) (q (q (q (w 0x1e1c39f88a90e02 0x103612684b50f9e 0x21c03583bd0a21 0x32e40718708877b) (w 0x1efa071c06b0fea 0x267c3ce80e3077a 0x934237840d0092 0x1e1c009873f0cba)) (q (w 0x1ff2071c65d0d16 0x330c04380e30b5a 0xbc415a40878cba 0x1ac38982df1096) (w 0x21e043865d0436 0x38e0d881a50abd 0x2012126c3ed0ed5 0x1fa4326806b0a06))) (q (q (w 0x14dc402406b810e 0x21c3f487870c9a 0xef60f78c42856b 0xad40c98d4b1331) (w 0x1ac6bf81d90392 0x86c35f41c98cba 0x197403581c919de 0x6e440240138026)) (q (w 0x21c3f48d5b0c9a 0xb52009c0130ffa 0x64c1098627077a 0x21e2d786f080d7) (w 0xe3445e882d0df9 0x124438186fb13ae 0xa720e4c6f11ab6 0x1bf430086ff0b66)))))))) (q (q (q (q (q (q (w 0x275c41484910e06 0x122437d86f1117e 0x1bf42d681c8856b 0x22fc15a838d117a) (w 0x122437d89d70de2 0x1bf46ad81b88393 0x4a0dcc4910e06 0x124438182b58b96)) (q (w 0x29ca1dec1c90b5e 0x1bec1de892308be 0x6e4244848f0922 0x106c5aa41b99ab6) (w 0x10361738e4c877b 0x227a25ac21f1d15 0x1814375856b04f2 0x1bb417386ff0b36))) (q (q (w 0x1bfc2da87030b92 0x339422f854884f3 0xbd41798a590bc2 0x1bac1248aed1696) (w 0x17242ff86050026 0x310437185b50e06 0x724248848904f2 0x9e60dc86ff1ab6)) (q (w 0x1a3222fc5ff0c59 0x214c20d837f13de 0x9e437a845f0026 0x12246ad85150b36) (w 0x1bfc2da84910e06 0x1bfa0e4c1c90372 0x1c0c30081b90c5a 0x356c0e486fd0922)))) (q (q (q (w 0x10f421885e08373 0x9e611a86268393 0x1bc2281c60b0b91 0x1bfc37e80a11692) (w 0x16ac2d685b10b5e 0x1c0c2ff89750a6f 0x1bb46ad80130c9a 0x3dc20b8ac08a93)) (q (w 0xef429086f518f2 0x194c31c85e7098e 0x1bec09785490b36 0x1b9409f86c505ce) (w 0x35121dec6ed0372 0x166407b86390a56 0x14b451b8ad10dea 0x1bb417383bd0dfe))) (q (q (w 0x193438186010dfa 0xa742a481470dca 0x1de21decd5b0a6e 0xef437682e70906) (w 0x31f21dec64d1ab6 0x356c29b85c90c02 0x17ea1dec3bd0dfa 0x6e450684df013a)) (q (w 0x31f2295c6e51ab6 0x69c37585c90c0a 0x14dc295801b0772 0x31f2295c3bd1ab6) (w 0x152600984c7172a 0x69c05b452b8a56 0x2ef400d83b91382 0x15ae1de86fb09be))))) (q (q (q (q (w 0x284638824904cd 0xd5404e86f1183e 0x201c20d8a0d13c2 0x1b8c0a380ef0dea) (w 0x356c1de86e50df6 0x14ac2a4856b0372 0xbc42b586e28a57 0x149450745498a56)) (q (w 0x5b45dd83808ad7 0x15c1038181030a 0x1bfc6bf86e9043e 0x14c437888110ad6) (w 0x4c20483510dfa 0x2ef437a83630a92 0xbbc17686e309be 0x1bbc373852b05e2))) (q (q (w 0x356c0dc86fb0df2 0x5b626383bd0dca 0x2840c0cadb0909 0x180402b86eb0dfa) (w 0xe143168ab30c0a 0xfd437881e90dea 0x5b43728d5b0df6 0x2820c2c64d0e06)) (q (w 0xc8c10d821f18ee 0x4bc0ad86e305e2 0xef40c281e98a42 0x6160dc816d1ab6) (w 0x86c10f8cbf0141 0x56c37182f10646 0x61437f8d5b025e 0x105c48184fe82b7)))) (q (q (q (w 0x14dc2e580130492 0xd4443c86ea86a3 0xfd463c87030a6e 0x61437f815b0a42) (w 0xef46ad81b90df6 0x7a20adc64d02da 0x356c1de815b07ba 0x2bca0adc1b902da)) (q (w 0x1bac15a81a71d0e 0x4fc3818227132e 0x89c09f832305be 0x19340ad86c50a6e) (w 0x56e6ad86e5077a 0x5b60278a230ed1 0x2e5434384ab0ba1 0x61630285e90476))) (q (q (w 0x80a0dccc490025 0x23620f4cd090636 0x1d2a101c4c90996 0x7f611d89a103fa) (w 0xbe215ac5991335 0xc6e27184e116de 0x4a1a8c92d0025 0x13c3e0438189e6)) (q (w 0x3dc05943bd8dc2 0x12ae20580068167 0x29c265c0a302b5 0x12ae25588a689e7) (w 0x4e2265c4cb1a45 0xcc5e64139809e 0xdb4352452b86b6 0x1d0407c82a30fa2)))))) (q (q (q (q (w 0x200a295c0e90a56 0x4c298864b18ce 0x356c019844b034e 0x14ae29587ff0772) (w 0xb6466881ef001d 0x14ae2958c571786 0x14de4ff89191b39 0x246427b8b6b0ee1)) (q (w 0x3fc015852b0f82 0x15263a0803301f2 0x1acc16f897b1985 0x22246ce887b10d2) (w 0x33422a4c6430a92 0x24443a18999186e 0x1b8409f80490486 0xb74121c74100b2))) (q (q (w 0x190c29b81930426 0xdb43af45378a92 0x7bc17a84a518c2 0xf9449e436d99a2) (w 0xdb45eb822b0dc2 0x221446f8bc305b2 0x1f0429b878909ee 0x152431f86430a56)) (q (w 0xdb4764888886db 0x356c2e4836d8a92 0x33421f2c52b1306 0x7645e18ab918a6) (w 0x3344017894e894b 0x12940ec8bc305b2 0x25b46ad82428a6f 0x2f5c0c781b11896)))) (w 0xf9416e84a50a6e 0x121c02b03b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1193490187418746886),(1,1188999232510689289),(3,1753174),(6,807172572689278726433099333704),(7,113811266068650),(9,1982578),(10,123159329751184),(13,1094496220117393614),(14,1277980),(31,4026990639),(32,7919353903),(34,535978389275099168),(37,963137300016918435932225585169),(40,2914864812663677116442),(48,8929264581400738447502),(49,4026990624),(53,69823841746828046554751146),(54,129207784399018),(57,6494033124652429222030),(67,113259899117592),(70,34456821090472030252523526),(72,616567288136468207895427080342),(77,65289816399338940839149704),(79,37887237359087562859652910133361606792),(80,11677450286),(83,117659959230487),(89,27505977261052075478081558),(94,360331405596942367),(95,8966176092743230144678),(97,1094492921246458006),(98,355810211166109718),(102,1062978719843836079),(103,4464648047525051621408),(106,136355079848117),(109,7919747119),(113,127006882013353),(117,355825057190502431),(120,981886983817388059),(128,66498963705999737239085204),(130,7674777867757506666632),(132,73446708149107700602953766),(135,981897974974750798),(143,15772434607),(144,247715023680618510),(145,12415524896),(147,12148154512),(148,279240771163602958),(149,279240771163570190),(150,1058472918307430542),(152,85772108693537),(153,93468018327601),(156,463918595676823569),(158,972895731106570441),(160,8412728721339046895761),(162,126456320352314),(163,10470228001),(165,10470162465),(168,7919493182),(169,8929061901823307538601),(173,123709487775768),(180,64878904229923),(181,13960339627),(182,4381532821854065399363366304342033),(191,129207784538284),(192,74961924036124008902254671),(194,4464630029826665177143),(195,7919722555),(196,10846928735012546469894),(197,11745468561),(203,837769595913158688),(206,8966135553199758074039),(207,2231312664358587945449511297736718),(208,396364601467789343),(211,133603213631566),(217,1094477526070411414),(220,1058472919313989746),(222,1121499123901980838),(224,1193225992035504769351963476334033625973735442),(226,4442367671264627556832459066957838),(227,129208053096635),(228,133605495578802),(229,8744747595017273712788),(233,8670811983985236181024),(240,123707272921142),(241,2150183024130998385228195511517224),(242,1117019716349010086),(244,272365549169915180202523369498),(245,8523413693231168676015),(246,1058470170803470504),(249,126457662586942),(251,1941645),(254,34758831188952601950822447),(255,409860004838113311),(257,117269494288334069109948482),(258,7600707137190970605599),(261,842269347316768798),(262,100067437764751),(278,12148154542),(279,8043618164839402651680),(280,114363102445583),(283,16644907145),(284,614091710068004932917155676314),(287,11289920813158069854226),(288,1094498419341189150),(289,9150643509288452087928),(294,1058469621383405766),(296,584374197137547163711541747852),(298,53332488445984),(299,1094495120135487639),(300,2434171435411844410366175868420162),(301,8523229028602338467990),(304,16617317561419301641822435184342130694),(306,7969808679346279465096),(307,120409074057391),(315,4390590832160679518250),(316,1040432681274695731),(321,516126),(328,8301958157414907936913),(331,1121523315976298665),(334,966766),(337,963884131993116827),(340,1226679837741495613525919272475096149085470754),(346,15905554491),(348,129207784571087),(354,2312442300960211771139970346336296),(355,32439351377949),(356,2203913),(357,3948013091778883608607),(359,113813212414094),(360,39050758177369015374541780868274225267),(368,545000979813539888),(369,966763),(372,3959881760),(380,601708682971479263127449272524),(381,9150675058678522634447),(385,8523364137141049614489),(386,55313890766013748052492302),(387,1121529911972421813),(388,455617246871821255080178737194),(389,409860003831472142),(391,680075981473701917),(393,8670983144970466771151),(394,3154378781),(397,616567590331083669901714055325),(408,8265123242996853375006),(409,4464607515128405286944),(410,83015275634702),(418,9003105606939157643476),(423,265729972281516046),(424,1017933926738837618),(425,129207784415402),(438,9150427329908932804727),(439,15637995687),(443,455617245100933824002987909146),(444,70729023455992124386172954),(445,61029069848625),(446,321265106610177820609422879338280969666696),(448,4206294548001438785567),(449,966703),(451,1058459725644046478),(452,136354475212833),(463,1053962173599563979),(464,1058466323519627465),(465,436899196801646618),(473,1035949424760234190),(474,1094502817254269082),(478,9150512881256066441231),(479,292181355543835264972883181587),(480,14832009276),(481,495439944778072134),(482,495439944778072078),(483,495439944778039310),(484,495439394686681102),(485,126453501706273),(488,279256165937053721),(495,1035927979517992976),(497,123157516566561),(511,12416573609),(512,481935193277063182),(513,29319808824923429026398239),(515,19608141404119561020420062722006466566),(516,73148535509391543813988509),(518,58827831894042),(519,517963990832963654),(520,12470512451469814947858),(521,12470512453668838203410),(527,9187573050422951600297),(530,4462667441651053929332178511077516),(532,119311038160928),(534,1094503916765667511),(539,74960263689502903761322016),(540,8966176092744169758924),(543,599233709661082649560940806182),(544,123159127916625),(545,73752592536779443454320793),(547,68916852234211894783967389),(548,128652524994609),(549,1035941726299537583),(551,69521389070625237620080840),(552,272379150766157629824814014490),(553,43435407056910),(554,531473140380483654),(555,119303521927200),(556,4464643543925894299670),(557,463919145969901590),(558,531472590289027094),(559,66528171876414),(568,8412701699740880027790),(569,122408203798455938494070850),(573,1117025762320228430),(574,1116976276444995614),(575,25841342078993),(576,69823103944628982751395872),(577,1040432123397767200),(578,1117019716348993711),(579,535960794941358103),(589,481935193277063238),(592,1013429225385042039),(593,8264934056631018258465),(596,1090001416650145997),(597,963833548350644250),(599,3959676945),(600,50583642456138),(601,102258473967645),(602,481928594797748255),(603,50033282596890),(613,1013393482733314071),(615,114905475416096),(629,30238650343438),(630,53332219789329),(631,968388831131959329),(633,8301854571868054609943),(634,4464643543925894201366),(635,136355683680375),(636,65893320006336896987029526),(637,68917073743773313178796185),(638,53331616120846),(639,8486475169637500330190),(640,463918595744325646),(641,63229301080119),(642,1094503916833038551),(643,1094498968896454834),(645,126451823632439),(646,1117021364273741935),(647,3154460710),(648,53332220182560),(649,129206173646989),(654,8929264587446643253417),(659,194620672491619),(660,194621209362531),(661,9150517408498885935224),(663,15705358563),(664,16242229475),(665,16242262243),(666,1089990970953351269),(668,4464643543925894299718),(674,8965919310588319866906),(677,126458199466014),(679,1117021362663121002),(680,4353895526037841174575),(683,3947959048583220944910),(688,1040455772025577647),(689,914281307998478367),(692,103915862720668),(694,644048833722179606),(697,8265123183072328810526),(698,126458870415393),(699,136355079848104),(701,66524413354016),(704,62569364289238862561689622),(705,17594266599438),(707,981897974974726225),(708,53332421525578),(712,119309226336310),(718,517963990765379610),(720,53332488618016),(721,1058458625931321514),(722,15906717900),(723,15906717868),(724,15906472108),(735,69823399137573463825432678),(736,4353868498941981949984),(737,96218407903247),(738,96218407985184),(740,7919747134),(741,66528171900990),(746,1526756559844163590),(748,265729972281516054),(750,60478978506807),(753,43985767317574),(754,62871780463769990797197343),(757,1067482319471370445),(758,103915862761628),(759,495422350444281870),(760,1035941176207663182),(761,129207784276011),(764,123709890822174),(766,136355885252788),(777,3948013104425213583391),(779,66497783087353573571510412),(780,32438948700186),(781,85218258731082),(782,53331682918429),(783,32040223802814887383883816),(784,63229301415995),(785,9187573049875075080398),(786,545000433010802744),(787,1040432681274720431),(790,7919722558),(791,127008761389254),(793,15638143161),(797,29319845736439718850330655),(800,4243233069947383431199),(802,8634058061797875220506),(804,70730646787499302584705038),(805,63229100089406),(808,1751936541212688390),(809,7181402172),(810,14315123789751604543522),(811,1823994135250616326),(812,1842008533760098310),(813,941311152100073542),(815,100615380738087),(816,70730425237371955458736175),(817,33249407921889692329836591),(818,991329),(819,4243142982560129671199),(820,986402681496395916),(821,58829979475997),(822,2434136767347830231678982132613144),(823,1117019163908227130),(824,113811198918822),(825,601708682528739386011101020262),(827,1058472919918108847),(828,32438948716573),(829,63229301284926),(830,12483674158),(832,69822218379288214724108320),(833,616567893005278442977163165847),(834,9187573052624927908041),(835,517946946456313882),(836,66527366201391),(837,127005875372207),(838,1117026313418997970),(839,15052993570294320398402),(840,3187015),(841,8966135553199758041269),(842,1103511116020621519),(843,1053968768856678506),(844,32039412254177977467813894),(846,70730425570698806728441952),(847,129206173704365),(848,2287607951916737445905),(849,8265136754352538648718),(851,391843406298734618),(852,1117021362931564662),(853,436899195593678862),(854,481917598876016666),(856,1053968768319799358),(858,136351656124446),(859,3959808032),(860,414381198463688735),(861,133056746512539),(862,8744783628215493673102),(864,133605831188693),(865,481935743771099215),(869,65893320060388338852683798),(874,78617229123606),(889,1022376496222134319),(905,11878760480),(915,1058466322915647630),(929,100617193595030),(937,25840603807761),(938,60478978449455),(941,4026916896),(944,117570471193471488694116358),(945,123157785034785),(946,133055538471123),(947,117655126597679),(949,1058460275534569670),(950,129206576603281),(967,15235375211),(982,539798078599153370196915511318),(984,56825417187133271686398026),(993,1117012568717582426),(994,16616688732437931716369072554770653190),(995,119856431841313),(997,15705161839),(998,6494033124652630605969),(1017,126451756548143),(1027,1094495120471548102),(1028,8412701700842472407194),(1029,11678122033),(1030,220377507796802436481744510990),(1031,53331616153670),(1032,15436726383),(1033,126453434671120),(1034,125359158403281),(1035,113813011112078),(1036,8486322008206566809616),(1037,15436464239),(1038,270248416389627921),(1039,8264961083723387207711),(1040,1013423729169260689),(1041,1026941125591105679),(1042,9150566947541339611158),(1043,64878568808539),(1045,932357836364963985),(1046,66527836299326),(1047,133605898174575),(1048,1031424380426772503),(1049,8264979067335235330075),(1050,1094503917638443206),(1051,129758144315535),(1052,1026940026482163865),(1053,7919689790),(1055,53332220182559),(1056,1058442131310518414),(1057,8043600154838469697559),(1058,79171347423262),(1059,66497783078335928956305556),(1060,53332219789341),(1061,3959816224),(1063,4058765613815044628494),(1064,73450656103665879947215002),(1065,1094495670428688586),(1066,8523422700980246069390),(1067,8412692695292820635790),(1068,3357699267022003896351),(1069,1040449725382910150),(1070,1026937277300465809),(1071,19608425295949151091703738587020443654),(1072,1013431425615945758),(1073,1035945575932575886),(1074,1058448728514674830),(1075,117655663566870),(1076,1094478076094898346),(1077,66524144853024),(1078,3579078225698459410463),(1079,114363101986887),(1080,644071375254192175),(1081,128655343607866),(1082,1116994972370288697),(1083,569521335145023207765188395208),(1085,136354878636151),(1086,9187568539678377894089),(1087,6973711533059362496566),(1088,136355079987377),(1089,136351656632407),(1090,136353804632183),(1091,102264245321758),(1092,136354878374007),(1093,8412701699742960402574),(1094,120960977592518),(1095,1089991520709894331),(1096,1094498968359354550),(1097,6862670706971515273230),(1098,15033565217),(1100,123157852938333),(1101,1013423728900579470),(1102,981897980947316763),(1103,3959881776),(1105,118211527385238),(1106,1035947773277429850),(1109,133605831123122),(1110,34088820342816),(1111,1044962122311065775),(1112,4026785809),(1113,32989308649504),(1114,113259361976353),(1115,86322065391674),(1116,1035927981598662798),(1117,8412728729038447321295),(1118,1040449725382910154),(1119,1026944424327389391),(1120,123159127375905),(1121,128657893703713),(1122,69521278227977874543599648),(1123,1117005969500332110),(1124,117659958960158),(1125,851243555451494426),(1126,136355683942519),(1127,1040432131183337622),(1128,9150593984536427307062),(1129,1117015865104793657),(1130,1117015867252465760),(1131,963869287847886934),(1132,14315123807345938333762),(1133,1117010367815278650),(1134,136353804115998),(1135,136347428249630),(1136,136351656632350),(1137,13825335326),(1138,16711385121),(1139,8265132240304329556001),(1140,1116994974383554617),(1141,120960977592474),(1142,1491007),(1143,1035946125889749142),(1145,16309330098),(1146,1035930181091385402),(1147,12617998514),(1148,1117010367546769470),(1149,1062978718233223343),(1150,1117015865104982112),(1151,1094504467595583658),(1152,8485749998277332549646),(1154,968388282987126926),(1155,91268995072049),(1156,14832607381),(1157,32439284260889),(1158,13960339654),(1159,119853277724705),(1161,58827831894030),(1162,15704383518),(1163,15033663521),(1164,1040432130981970062),(1165,1040443126635159694),(1166,7896143326083057901743),(1167,16242098295),(1168,128656685785118),(1169,74962366992199753001402566),(1171,119857237147681),(1172,129204361732241),(1173,15369764897),(1175,1035951071812313184),(1176,9664077854),(1177,1094498968963571893),(1178,114363102503057),(1179,535958595448340503),(1180,53332488224785),(1181,1116992766367498270),(1183,113812004274351),(1184,896276804355612686),(1185,133056343752823),(1186,8265118739953760731278),(1187,15704899695),(1188,1058471271926030543),(1189,118211460325577),(1190,123159933321309),(1192,15906513068),(1193,123159598211216),(1194,69823878784447326914224270),(1196,64878367195183),(1197,70728875328040705047519246),(1198,792727553399988360),(1199,8117414155484147163281),(1200,136351858475181),(1201,123314123386405015691821122),(1202,121502545076256),(1203,60480320782378),(1204,8966135553749580988598),(1205,69521499751070983414276128),(1206,1089973926376104090),(1207,113812742430862),(1208,9150404778920212135990),(1209,1008919572671488015),(1210,7919747131),(1211,136347294523422),(1212,8265127745504016564378),(1214,103908010033184),(1215,12483526717),(1216,136351656902713),(1218,7600878266832736665632),(1219,1044962122311327951),(1220,3959685137),(1221,103916131229862),(1222,15772434587),(1223,1058466322848465038),(1224,121509928083611),(1225,15772434575),(1226,463901001410535438),(1227,66524144861216),(1228,1040432681274695830),(1229,7248511035),(1230,3357663238224448061471),(1233,68917073739274662092333259),(1234,4353949569234174959671),(1235,53332488683552),(1236,531454995955179545),(1237,63229301055543),(1238,1040455772025569454),(1239,103915594293390),(1240,96218677321870),(1241,103908009967648),(1242,1058466323049865370),(1243,279240771163602966),(1244,1121523314097250473),(1245,8929061902373466005673),(1246,4243016880121228550169),(1247,972895730905194646),(1248,1013428127551529110),(1249,1094495120404332698),(1250,1040449725315760270),(1251,13960339611),(1252,8412728729038447386839),(1253,120960977600719),(1254,83015275634714),(1255,8412710711340798935190),(1256,8412710711340798976150),(1257,968388282987135177),(1259,1026944424662982860),(1260,545000433816191058),(1261,1089991520709853338),(1262,120410617782426),(1263,13892812833),(1264,1026944424931451080),(1265,4280162589091381600311),(1266,120960977617099),(1267,14765744338),(1268,2287607951916737413137),(1269,981886979388211217),(1270,8486475169637500305608),(1272,102258339872798),(1273,1026941125456887965),(1274,1035928531555958934),(1275,8523382168583667310797),(1276,60480052248631),(1277,1094477526070509718),(1278,117112015798416),(1279,1094477526070542490),(1280,1022381994384711762),(1281,113256207884318),(1282,35968457966823234995486751),(1283,1040450275608510671),(1284,119311374598343),(1285,113812742299790),(1286,1094495120471548054),(1288,1094498968963555482),(1289,32438814507037),(1290,1058466322915647686),(1291,1117027413668823244),(1292,8966104026902922125513),(1293,6715263390866586460175),(1294,6715398548333900587023),(1295,4390680904153159696415),(1296,93468153200689),(1298,1094498968359362743),(1299,1058442131243597990),(1300,481935193209561117),(1301,50031738896415),(1303,127007620407462),(1304,599232802376341099175820443793),(1305,2393609092689340831520927024373787),(1306,73752592532275843088703636),(1307,1094503916765896861),(1308,7181451338),(1309,136354878759031),(1311,136349642858526),(1312,102266795696182),(1313,1026944424662892697),(1314,544757696257672149703024877713),(1315,810745251450986526),(1316,4624946527939928314841410839978129),(1317,7919689758),(1318,3959881775),(1319,126458870489184),(1320,8929278100439447715902),(1321,1040449725517127830),(1322,53332421459994),(1323,8117288054694580748433),(1324,1099011914909311159),(1325,1026919682966675601),(1326,8634004010904221769771),(1327,1008925627570028688),(1328,7919747102),(1329,63777781809181),(1330,127008023118031),(1331,7453250304037310570638),(1332,1094503914618151066),(1334,53332421574688),(1335,126455716888743),(1337,74962366992199753001500882),(1338,128650779803678),(1339,136353804042270),(1340,8929260079450915717270),(1341,1117026313418735794),(1342,129758144356527),(1343,15704440862),(1344,1117019716349272262),(1345,8560329690579020923048),(1346,66527366496326),(1347,3357573164031870754841),(1348,8412701696994047139994),(1349,1094477526137757862),(1350,53332421115921),(1351,534854176828936409132123234440),(1352,123160135155913),(1353,1117006520397512823),(1355,8486331036855090659496),(1356,8633346474912459767834),(1357,11677909054),(1358,544992186338041935),(1359,123159932780577),(1360,64878367170607),(1362,3959832618),(1363,15705358447),(1364,1013428126947156118),(1365,119861331804371),(1366,129207784562863),(1367,4353823459647710224415),(1368,120410617757883),(1370,391843406298734606),(1371,544998784011821085),(1372,1058448728514699406),(1373,1121523315976364201),(1374,8560329705974331457736),(1375,1121529913046130869),(1377,8043613682685285965914),(1378,128108541313191),(1380,1121529911972389045),(1381,15906611372),(1382,544988887064903712),(1383,211686776753012750),(1384,15839617250),(1385,109407917170762),(1386,544969643799085081),(1387,100065222246433),(1388,30239724142617),(1390,68917073739273562312286415),(1391,409860003831472150),(1392,136349643374625),(1393,119303521820704),(1394,3578947591070816616470),(1395,1040455773166624934),(1396,1035927981598785678),(1397,1008908577555218464),(1398,133603280773303),(1399,8043465016612944609304),(1400,15033630753),(1401,1094478076094898330),(1402,53332488609824),(1403,64987511112390551941013536),(1404,129207784677578),(1405,1094503917571113162),(1406,8043618185727237677083),(1407,3357663239873715494941),(1408,1058470171944542412),(1409,5608458770086332391440),(1410,1035930175722086432),(1412,252563344724350999822212415494),(1413,129206643695786),(1415,1058472920455176334),(1416,698105774689484831),(1417,8966113033551817031834),(1418,1121521666105114775),(1419,121502544691217),(1420,66528171884636),(1421,1008926177123106846),(1422,8929206035155875692742),(1423,79168125919262),(1425,806209212203679826),(1426,1121523315976626377),(1427,1094504467595583690),(1428,1040450275608436886),(1429,972895730301067417),(1430,842273197286178931),(1431,120960977551517),(1432,129207382007965),(1433,129207382007995),(1434,842273196212346995),(1435,4026925088),(1436,123159932805150),(1437,12683960352),(1438,129206509420719),(1439,129207784521915),(1440,130306826453197),(1441,129207784669403),(1442,127008761258150),(1443,53332220174368),(1444,1058472920455176367),(1445,136355885252797),(1447,7896134288640320413774),(1448,114905475407904),(1449,66497598520821549844570252),(1450,73753441105024531137265723),(1451,1008927275360616481),(1452,8043600124601765904416),(1453,1058448728716075162),(1454,8929264583050610270409),(1455,409872651033993247),(1456,1026942225773822109),(1457,272377034223455931813167620113),(1458,103366643802269),(1459,8560329705972183711912),(1460,1089973376687325334),(1461,1094503917571096746),(1462,1121523315238314134),(1463,1121521666105204940),(1464,7859263322892843270280),(1465,126454307012669),(1466,1121524412870746278),(1467,113813011087505),(1468,1121521666105114777),(1470,8486466146489218752544),(1471,8486484114704213336096),(1473,5571353593511147724826),(1474,85767141728284),(1475,65288746528717261354746001),(1478,1121530463204868153),(1479,7181402171),(1480,1121529913046376658),(1482,66528171753532),(1483,64987068390544330132832306),(1484,1842027226665984034),(1487,13893156945),(1489,1121529913046393045),(1490,113261912383542),(1493,120410416423054),(1494,517963990832963606),(1495,129205167079578),(1498,1026924631440031901),(1500,123615100291544634567647238),(1501,122407096840658888262115334),(1502,1026944424931295389),(1503,1058459725644292241),(1505,102816485294234),(1506,819754099772031030),(1508,8412557571358597644445),(1509,1058449279075868826),(1510,113813011087535),(1511,128655075172406),(1512,124807925784691),(1514,1121529913046163637),(1515,1040428282691272873),(1520,8523422700980582056135),(1523,8523413693780991590574),(1524,8929260061856581927062),(1529,11878752288),(1530,75264635318065311360942248),(1532,1058470169796755610),(1536,16308363294),(1537,129207784661194),(1539,8486511180284925698087),(1544,126458401571015),(1547,129207784546474),(1548,79170139185167),(1549,113259361722383),(1551,2914864812663677116438),(1553,60476293988366),(1554,123155772080189),(1555,981902378725728346),(1558,96768768688283),(1561,127001244287006),(1562,842273747780321437),(1564,4280162600086766542898),(1567,98967590600734),(1568,7181393949),(1569,8375664084311025746090),(1570,58830382391356),(1571,1040455773099507878),(1573,1094503917638443174),(1575,101716571013289),(1576,121510666354899),(1577,842269349196808334),(1578,9150566928848098377817),(1579,113811198918825),(1584,1094495120404119727),(1585,133605361377451),(1589,121510666248348),(1590,1053965464550211644),(1591,15704367134),(1592,972895731106365592),(1593,8117414163180929892500),(1594,113260167282749),(1596,1026944424327389329),(1597,806192165813674015),(1600,990912328639144093),(1601,119853277749278),(1603,8523233530552564129959),(1605,644062579161038879),(1606,11812593830),(1607,74961924229792541808378024),(1608,6863017556719449718934),(1609,129208119345182),(1611,9150679559526484951190),(1612,129204831051806),(1613,129200737411102),(1614,128104850071694),(1615,109412682432649),(1616,927841585306673206),(1619,65288783476248604570755208),(1620,927841582420713487),(1623,517963990765748250),(1624,53332421509152),(1625,3758481440),(1626,531485234471354399),(1627,73450914556265487358607560),(1628,8670996655768945770638),(1632,1925349),(1633,11812593819),(1634,62871780211568413543907354),(1635,1117019716348870822),(1636,126457662529583),(1638,1053967119656853683),(1641,1058472370632253582),(1642,8634098664021563957402),(1644,65893172265768714760347677),(1645,968375087236792473),(1646,9150679559526753444023),(1647,74962366987671961165291689),(1648,8412728729038313152669),(1650,124806650757288),(1651,8412557571359201657000),(1653,1116992770998689846),(1654,111613048217770),(1655,1058449279075877039),(1656,1099011914909573335),(1657,53331615809565),(1658,990912328102273181),(1660,8154447287659701821638),(1661,7181402141),(1662,129207314825403),(1663,1058467422024335530),(1664,68915671624569631903293594),(1667,103366643761295),(1668,32989308600346),(1669,128658296397871),(1675,481917598943272974),(1676,486447588594638895),(1679,1035927981665935533),(1682,517946396499173398),(1686,963870386016215063),(1688,1008905284121591904),(1689,1035926881885814886),(1690,8966144560948835467414),(1691,1094495120404390089),(1692,391843957598109727),(1696,32989040074777),(1698,32989308665882),(1702,279256166004154393),(1704,136901614280855),(1709,63),(1714,128656685785135),(1716,67706560945655459191447566),(1717,62870562861605474578579596),(1718,126454038577185),(1720,2914864813214439653390),(1721,8744693534779314937998),(1723,644064778452729887),(1724,126458199982199),(1725,129207784661167),(1727,129207784399023),(1728,1058470169864003759),(1729,842269349196734606),(1730,824254950418817166),(1732,1116992772810154000),(1733,129758144454826),(1735,981863890114289680),(1737,6863017558368784269427),(1739,15052993577442286829634),(1741,62679277158430),(1742,136355684073591),(1743,8633724794875492786192),(1744,1116992773615968284),(1745,8043744286519219970071),(1750,103366643785882),(1755,584374197137547170308611612812),(1757,66498779112442267255906444),(1758,66196547657538609962229900),(1760,35968457975834282608156703),(1761,1117025762320244814),(1763,7674566196924947480712),(1764,941311152100073486),(1770,128656685768782),(1772,1117005969499996217),(1773,9150404814659709632569),(1774,65289853400915678606860424),(1775,136354877857822),(1776,75263491412736369298186390),(1778,4243192539750297198647),(1779,62871558931740610635374734),(1780,126455515504777),(1784,7969817691493806317718),(1786,1026919682966642856),(1787,100063545024542),(1789,126456051982451),(1791,1117012566570098778),(1792,9150625516330889363624),(1793,927843781712404495),(1794,1053968764628787306),(1796,1116994974384054330),(1797,1117010369157455950),(1799,1035927980054863896),(1801,1094503917571096749),(1802,927827291655610446),(1803,9150548929847785488503),(1805,1035947775424913498),(1807,8929075414271926919334),(1812,8966176086145354850458),(1813,1058459723429658766),(1814,53332421500960),(1816,8154384211972057055372),(1817,1117019163908300858),(1822,990912328639266973),(1825,114363102445713),(1826,129206509420689),(1827,1089997567486255182),(1828,1040450275608486038),(1830,481918149437284378),(1832,119310837670039),(1833,98410250362909),(1836,1040455771018895529),(1837,117655731068958),(1842,1067481765285863566),(1844,355810211233259542),(1845,8633724811370583261200),(1846,1117010364996706320),(1847,128657893728352),(1848,67707889516557680544833558),(1849,981868291314892833),(1850,1053944573560586298),(1852,9150625516330956480680),(1854,1058472370632253615),(1856,981863890114289745),(1858,6862837367098715881504),(1862,680086977596620831),(1865,128658297176175),(1867,119857236893723),(1871,8412539555311223431340),(1874,67707520536671003989885064),(1877,15772278959),(1879,1058472370632253585),(1881,2031713),(1882,6752314571529672384654),(1885,945838393240854617),(1886,56825306493165181198278796),(1887,10469777441),(1891,62871558931738411075223692),(1894,123616354679162591376637986),(1895,8671005662968670707854),(1898,128658296397854),(1899,126458200187035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563736 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf96370813f0e81 0x356c2e481d706d9 0x90e02f82430a1a 0x90424984ef0a41) (w 0x193409788dd11c2 0xdb609a801c8483 0x90648b81470482 0x8dc2bb81b501cd)) (q (w 0x3004120829c836b 0x914523423786da 0x1e6a120c6270d16 0xcc6dd44a58c5a) (w 0x1b6a286c02918f2 0x53c4c44537827e 0x152637286c90e56 0x15ae73989eb0dad))) (q (q (w 0x1746364813b0d89 0x17440a7813f0dc9 0x17462578790829f 0x27622fdc2e70d0d) (w 0x167c31b46438816 0x3d41df44d189a2 0x167e1798ce4877f 0x68c11d829503c5)) (q (w 0x197602c8a6683c7 0x38f2352c1370c39 0x1cea359c39916c2 0x1054359871d0d4a) (w 0xf5c40b83dd10ba 0x1fbc41087e510c6 0x1cea35fc39900b6 0x1a5429885e11ca6)))) (q (q (q (w 0xcec35687fb1602 0xe6420a8ab10f32 0x2841cc805b10c6 0x2b7425e46958d7e) (w 0x252a356c3991396 0x1ab635689e11176 0x4a35fc8ff0025 0x171c127441b8836)) (q (w 0x9161228012849f 0x4a123c2470025 0x177c00945f78bee 0x17862f080128bbf) (w 0x14ca296c52d0025 0x175c00945338b8e 0x176e2ed80128baf 0x4a210c5c70841))) (q (q (w 0x10640094417882e 0x108e2e384228833 0x4a124c2490025 0x171c35d45f58bea) (w 0x1b164e180128d77 0x4a298c5c70a61 0x284400946df944a 0x1a3634680128dc7)) (q (w 0x4a373ca690025 0x2b2400946e993f6 0x1bee53980128df3 0x4a380c5c71639) (w 0x1b040094709906a 0x1c5645580128d83 0x4a390cba30025 0x2c9c00946858d0a))))) (q (q (q (q (w 0x1d2e2e38b5c8e7f 0x4a3afc8070025 0xd14009476996aa 0x1dbe4918012868b) (w 0x21f23b8ca190025 0x25a400947798b8e 0x1e762e38be88f0f 0x2da23dfc9330025)) (q (w 0x2bec00947cf8b8e 0x1f765ea80128fa3 0x4a3f4c5c712d9 0x29ec00947f599ba) (w 0x1ff665b80128ff7 0x4a400ccf10025 0x21a4009480594b2 0x20a65458012900f))) (q (q (w 0x4a41accdf0025 0x22440094307860e 0x21366318012907b 0x4a434ca0d0025) (w 0x34dc00943b5876a 0x21f669a801290f3 0x4a448cabf0025 0x2dac00945078a0e)) (q (w 0x228664b8012912f 0x2332453cc010025 0x171c4a148a98b8e 0x233670980129157) (w 0xbea478c5c71b39 0x171c72342fb8b8e 0x240e2e38dc291ff 0x4a488c5c71c3d)))) (q (q (q (w 0x171c4dd49239c52 0x12a62e384a8924b 0x4a496c5c714f1 0x171c28e493398c2) (w 0x223e2e3888e8a3b 0x4a27bc5c709ed 0x214c009401b8036 0x24f6576801290a7)) (q (w 0x4a428c8510025 0x42400942f985f2 0x11ee2e3847a8213 0x54a4a1c9ff0025) (w 0x171c04841538b8e 0x252e2e38a308123 0x4a4a7cc4b0025 0x69c009495795e6))) (q (q (w 0x107e20f8012834f 0x4a2a2c5450025 0x171c3b241b38366 0x10fe2e3843e8ecb) (w 0x18212bc2570025 0x23cc00940618b8e 0x25a65c8801291e7 0x247a4b6c5c713b5)) (q (w 0x1414009491f8b8e 0x25ee58980128a0b 0x4a4c1c5c714a1 0x1a4c009499f946e) (w 0x10e621c80128d27 0x4a29ac5c70a69 0x19cc00946838d06 0x10b621680128ce7)))))) (q (q (q (q (q (w 0x4a061c0c30025 0x67400946238c46 0x8e611c8012833b 0x4a204c5c70811) (w 0x72400940bf817e 0xc6e18d80128393 0x4a11bc2370025 0x20bc00942418482)) (q (w 0x1f6c0e1850e8027 0x181c2e445c78f22 0x1e342da879a905f 0x26ee0188c729343) (w 0x191e32385b70141 0x1c7e38f864b0e39 0x270e3cd864b0f31 0x19f24e5c5ab0fb5))) (q (q (w 0x171e0be81930b8e 0x1df24eac5cb0f11 0x16442e549db934e 0x27be3c489eb9ab6) (w 0x1bac3be81491091 0x1c2c23784990922 0x21261f485108293 0x1a0a4c14913dd)) (q (w 0x16446ad81490cf6 0x7864f581e08293 0x131c0f084570ef9 0x1ca40f0877d0286) (w 0x27ae18a870a88af 0x27ee38581350e51 0x27fe4fd812f1b8d 0x3772506c03b13f5)))) (q (q (q (w 0x283e1f18c790a36 0x27ec097878113fe 0x4bc50789fa93ff 0x115c4bd4a0f8f02) (w 0xbc01580bb0226 0x39c06e803b00b6 0x115e4ff89fb025e 0x25ec16c8a411729)) (q (w 0x14843c484c7021a 0xbc01583e30c9a 0x4bc06580bb005a 0x27ec22b805b141e) (w 0x2a743c1410d93fe 0x1c1a2855f0a46 0x17f4440835d1512 0x78424f84930f12))) (q (q (w 0x21410683e30c9a 0x1e0401d802f0056 0x1ddc0498095141e 0x27fc4fd845700b6) (w 0x436097810d01ca 0x46c0d682631789 0x31e42738961010a 0x27ec09787810c9a)) (q (w 0x43406c83e30676 0x83652183e281b3 0x83206cc78101b2 0x27ec3c080d9008e) (w 0x83663c852081b3 0x46c13180f905ed 0x193427289610226 0xbda22bc9fb025e))))) (q (q (q (q (w 0x115c1f1449f83de 0x115e08680c9141a 0x25ec16f84c712e1 0x2ec75e81130c9a) (w 0x16c017802b07c6 0x283406489fb025e 0x31e41f140c9821a 0x1e0422b80c900fa)) (q (w 0x212064ca0d025e 0x193463c82bb035a 0x2834086878107c6 0x32406f809504ca) (w 0x3264fd80d9025e 0x2ef4290802b0849 0x1c4037806907c6 0x644fd812f0f02))) (q (q (w 0x98c15d40698192 0x164c654895a80df 0xc401987590266 0xfd41fb81cb1986) (w 0x27ec09788ed0102 0x178407d8aaa80e3 0x27bc249826b04ba 0x1dc0f78521178a)) (q (w 0x41c43f877300e2 0x4bc3268069002e 0x27ec0648019177a 0x35c10640698f02) (w 0x1c600c8bbd012a 0x2ef4023807509f5 0x1a408940758032 0x2ef403880750236)))) (q (q (q (w 0x644fd812f0f02 0x1a656b83e30192 0x1a4375813b0e51 0x3244c088ac8193) (w 0x1dcc06488ac81af 0x41e5b1875881b3 0x43644284f70035 0x16b408dcdfb0539)) (q (w 0x19344ea420d8f06 0xaee5d282659ab6 0x2b7c11e80050cad 0x35fc35787730616) (w 0x102c2e685230a4e 0xb44003877b1872 0x1d143268ceb1692 0x1ca406487810eea))) (q (q (w 0xaec31f820d0a86 0x16c43ac85ab179e 0x29c2c1420d84ca 0x99626f801a847b) (w 0x1d6402e80470101 0x212c35b86cd0436 0x1e0428d8a43095e 0xaee0ac87290192)) (q (w 0xb460ac83f51491 0xb441f1c4af0d99 0x1dcc39487810576 0x19343b98d5b01ae) (w 0x34240dd813281af 0x12415dc2e71096 0x1ca406480f70616 0x1302168c7731ab6))))))) (q (q (q (q (q (q (w 0x137c003841b01f6 0x88c3e24425841a 0x212c15d82a50542 0x1dfc024805501b2) (w 0x1ca406487750e8a 0x19343c487731ab6 0x195206bc0d70eee 0x212c15282a10446)) (q (w 0x4a4057876101b2 0x1dec21280d70256 0x1dd43a2877f05a2 0x1dcc6ad87290192) (w 0x2d9a06bc64d0f12 0xe4467a42bb9afe 0x2224532888485a3 0x35fc2968782884b))) (q (q (w 0x16c45e785ad0eb2 0x12be2968d7e88af 0x356c06489b316c9 0x1dfc083822701ae) (w 0x1ca406487750e8a 0x41e10680d708ae 0x67a212c3f50849 0x32410f877f0eea)) (q (w 0x109465444e78e8a 0x1b3422b872909ce 0x83406b864d020e 0xc8c0c78906884b) (w 0x356c06482df10fe 0x16406b8b6501ae 0x41c36684250eb2 0x115c6ad85c90f06)))) (q (q (q (w 0x356c416820d01ae 0x35c22b864d0f12 0x5343c940d7841a 0xa6c69241078e1a) (w 0x3e0e6800e829b 0x1722212ce970d0d 0x2f844d64457861a 0x13ee2d889aa89cf)) (q (w 0x1b8c3c08b6f0d19 0x146e20d89dd0a5e 0x1a322afc0c915e9 0x1ddc2af877d0c9a) (w 0xd04263851b0ee2 0x106c37184c113ba 0xbe467e87810a5e 0x1e1c20d89dd16de))) (q (q (w 0x3fc3c3451b8f02 0x146c42682388abf 0x130211cc55f0d82 0x106c3c3823901fe) (w 0x106c4f288528473 0x1e044e489da8a37 0x146c263846f0192 0x3a457287288abf)) (q (w 0x2784297877d136a 0x3243b88a071ab6 0x146c11c841b0f02 0x17f62af8869013a) (w 0x1dcc39485d90e15 0x2740648cfd133e 0x176620d855f10d2 0x2d8438582eb0781))))) (q (q (q (q (w 0x1d7c11c852f06b2 0xbae28d87810abe 0x178411a86790e51 0x106c3b982eb0bce) (w 0x14bc1ac8b610e16 0x1e042af875f0472 0x1d62175c5d90a36 0x21340178c1f0432)) (q (w 0xbac3948d5b1562 0x3242ec852f0ab2 0x2743af82390836 0x17f43bb855f10d2) (w 0xcdc3c089f28473 0x2dbc00341498292 0x17243c0860909ee 0x102c00642eb8b22))) (q (q (w 0xbae6ad82ea801b 0x26122afcbe71bf5 0x29b43bd82eb0292 0x7843be846f0192) (w 0xbae64e817a8293 0x1b622c8cb4f0f69 0x27418245d99606 0x1bae2d586fe8bfb)) (q (w 0x1fba3acc3850fbd 0x2b443f84771915e 0x1ee43cb80571a2e 0x385c2ff8987100a) (w 0x5cc29d81790ff2 0x14fc29e81770a82 0x22bc050864d043e 0x30fc6ad853d0a76)))) (q (q (q (w 0x1f160bc817702e6 0x1f163e2864d1475 0x1f1443fcd5b1075 0x5e40b981771a66) (w 0x22044578a9a9103 0x356c29e853b0f8a 0x5e43268dda8f8b 0x235a440c17702e6)) (q (w 0x5e424988ad9a72 0x11a246bc17702e6 0x8d446b85df0842 0x9fc13d809d1062) (w 0x356c19f85410a76 0x19343fc86051102 0x1e0445687c50f02 0x5e40b987c51102))) (q (q (w 0x181414e433f82ee 0x1e0432687f91063 0x15743f747c58f8a 0x1f1429e853b0b5a) (w 0xcfe39c833f02fa 0x1fbc45785b10141 0x157629e853b0b5a 0x320238dcb650e35)) (q (w 0x2c043f8473989be 0x14ec2d785ab0f72 0xcf63e2833f067a 0xcfe0bc824b11e5) (w 0x17022aecd5b0ab9 0x1e023e2c29b08ee 0x1dc630586070ee2 0x5cc69985ad0c41)))))) (q (q (q (q (q (w 0x22063cb817702f2 0x2a92456cd5b1535 0x14ec0bb87970be6 0x22b445787810476) (w 0x22043cb853d0a76 0x220631687f08be7 0x17222f9cd5b0be6 0x356c2f9833f0aba)) (q (w 0x14f429d87708abb 0x200462287d68be7 0x14ec699860d0f92 0xb9c19e87e30a82) (w 0x1e5c0bb817902e6 0x15742f98cc10fe2 0x5cc457833e82e7 0x157429e853b0be6))) (q (q (w 0x28449586b682e7 0xcf46ad879702e6 0x5de19e892a82e7 0x14f42a081230c69) (w 0x261c3dc817715c6 0x181c3fc87c90fde 0x14ec40285ff0c12 0xcf43f1853d0a82)) (q (w 0x38b43dc412382e6 0x20044c381770fae 0x184430787c90fde 0x28409187810c16) (w 0x356c29e85410a76 0x1c6a091c33d0fc6 0x1f5c62282df05e2 0x1e0430887c91002)))) (q (q (q (w 0x3342f987f1100a 0x14fc2a0853b0246 0x48e0b9833d0fc6 0x14fc29d80cd1101) (w 0x2a6c09181731ab6 0x1722066cd5b0246 0x2252091cd5b0a96 0x16ec417417380b6)) (q (w 0x5e60d3888682ef 0xee46ad80a102ee 0x17c39d86c902aa 0x30cc427872a867b) (w 0x87414e8e5b034e 0x25b4211421d8d92 0x12410e86471866 0x356c050802f0056))) (q (q (w 0x1c0458b84c2843b 0x554284802b12a6 0xbc45e86c906b6 0xcf41dc821d08c2) (w 0x1b240aa817900be 0x16ec09141558772 0x1cec6ad805f0142 0x69c447842282f3)) (q (w 0x334c53f421d8772 0x11620bcc1790a96 0xcf6398874111ba 0xcfe159824112a5) (w 0xcfc3a088dd09e9 0x247448c896f0686 0xce439a8731013a 0xcfe0bc8423083a))))) (q (q (q (q (w 0xacc173821f0611 0x28432381c3067a 0x17c19f43099866 0x2746ad84230612) (w 0x8743958179080a 0xa8c23843098e6a 0x5e402f89190612 0x160219ec0b9019a)) (q (w 0x22b402f8919006a 0x274202873102f2 0xf6c42e8154867f 0x10641cc8735121a) (w 0xcfc72d80b90612 0x20743644459819a 0x3afc6ad833d0142 0x27cc38282e50e6a))) (q (q (w 0xc240bc845906ae 0x33405c821d0e56 0xcf402d8954867b 0x2e40bc83090832) (w 0x1934066833f1cb6 0x28fa0bcc33f11ba 0x24c419283098c9a 0x356c48683f5029e)) (q (w 0xcf60bc80b508ca 0x1cec53283dd0ae5 0x2d457887350c0e 0xf6c1cd8a74867f) (w 0x11c602d84599ab6 0x1194238815508b1 0x105420b833f0e6a 0x390a19fc179067a)))) (q (q (q (w 0x152422cc0cd10ba 0xd401984211286 0x119419f80b50732 0x5541ed447182f2) (w 0x1194238833d0e6a 0x21741ea415582f2 0x11c40aa833d80b6 0x3340bc8465067e)) (q (w 0x22fc5788ace82ab 0x33402480b5013a 0x17c6ad80a107a6 0x44c0a5417982aa) (w 0x8c095833f825e 0x2ddc04e8d5b0056 0x10c421a804902aa 0x69a0bcc3db02f2))) (q (q (w 0xe642dd84f9105e 0xf561dc8d5b0db6 0x11c60d381bd11e1 0x19ca1eac75307a9) (w 0x13d62a18061145e 0x13d414482dd09f1 0xf541cc80350066 0x2d40bc83d9029e)) (q (w 0xf5604e815508c2 0x4640b18435117d 0x12c407884c70f62 0x14ee0668405096e) (w 0x172430381a70ad5 0x2d41dc8d5b0fb2 0x26bc448817a8a7b 0x14ec3cc86071c66)))))))) (q (q (q (q (q (q (q (w 0x3340a78adf053a 0xb4c4d782328a77 0x315c014853d0a76 0x864144852f07b2) (w 0xd40198919042a 0xf5405083990736 0x5e41bf80b51ab6 0x2464553809d02aa)) (q (w 0xf54050839b006a 0x5e401781791ab6 0xf5608986ca85a7 0x7e20bbc1770f31) (w 0xb741ea807912fa 0x3544158817b0b4a 0x2bc41428293013a 0x23c402041f9819a))) (q (q (w 0x105c21a843103f2 0xfd442e84f50142 0x5546ad83d90432 0x16c14380b508c2) (w 0xe6c1cc838f05a6 0x3340bc80330052 0x1e62020c179006a 0x181c23887d915be)) (q (w 0x86427a881b0b92 0x118404e83b91ab6 0x159421f41f9882e 0x18d475987eb0fca) (w 0xa160be8aa7158a 0x2b7c25884cd0f25 0xa2414282dd0b8e 0x1184202809d03f2)))) (q (q (q (w 0xfcc57884170866 0x5541ec83f510ba 0x16c020837f016a 0xd41cd839905a6) (w 0x10606681790066 0x22320bcc2310255 0x5cc1ed41f989be 0x8c61cc89df03f2)) (q (w 0x225401d8a0b0225 0xa1611b812f02e6 0xa1e0158023067d 0xb4e01480330225) (w 0x14841fa828707b5 0x4bc11b82d3050a 0x314420e8423086a 0x141a118c2311556))) (q (q (w 0x86429782858512 0xe6c02084231232 0xb4a143c02f006a 0x55c27c433f82b2) (w 0xa1c05086cb05a6 0x2e4118809d1ab6 0x107421a8c5102aa 0x13e2143c041043a)) (q (w 0x356c5e680a116ee 0xfce2b683da87ab 0x27410e828707a9 0xa1e0aa80410462) (w 0xfca19ec0cd0679 0x554118809d1ab6 0x10614383990082 0x12ec1cc86d51115))))) (q (q (q (q (w 0x41444a4231819a 0x27cc26f836b06e2 0x334118812f13be 0x3ec11b89b68463) (w 0x356c11884c301d2 0x182422e42318732 0x2740038231050f 0x11941a18155080a)) (q (w 0x55c52b42318082 0xf540d386ca87ab 0xee46ad89b701d2 0x11c61dc81a6887f) (w 0x12c61fa815d0a41 0x8d46a281430f25 0xb7c07485530a0e 0x4041ea82b30c6a))) (q (q (w 0x10fc09789df0712 0x1c21984350c06 0x107419c836108e2 0x2aac62884b10846) (w 0x1c202834308ba 0x4fc736845c8867 0x246221fc007080a 0x2840ac8113004e)) (q (w 0x13e436580e90092 0x87421f89b70256 0x10d46288d5b0c9a 0x24743d6421d883a) (w 0x225419c89531ab6 0xc8e4058322887f 0x10cc10e8471087d 0x1074211833906c2)))) (q (q (q (w 0xd0c0aa809d0462 0x10602084650172 0x1f620aac1831a71 0x10405d421d8b5a) (w 0x108e50b85de8463 0x1f543c8804b11b1 0x133426b87a50e9a 0x1684288842b1b1e)) (q (w 0x39c40788ae48097 0x356c1cd83f28857 0xe6c5a883d287e7 0x22541f987350e66) (w 0x39141188465013a 0x25421f9c23108ca 0x164c517819502de 0x2cf401688230a62))) (q (q (w 0x28544c783971292 0x1041f9841b019a 0x17220cac23108ca 0x356c5e689470abe) (w 0x106c29984650082 0xfce1cc81950462 0x10439489f90e75 0x10ce6ad81951daa)) (q (w 0x176c44a82dd110d 0xd40198375130e 0x21742a189c50b7e 0xb6a21fc0cd082e) (w 0x320c449865305be 0x2845f38b1f0bb6 0x124015805f005a 0x356c20b885d087e)))))) (q (q (q (q (q (w 0x65439e804107e6 0x10cc232885b0e6a 0x29fa16dc0cd0462 0x65402082db1bee) (w 0x10ce4b78ae885b7 0x66e3f48be70335 0xf540cd89170855 0x254c02d83db0066)) (q (w 0x2746ad80b7121a 0x65429982db0082 0x11943808431086a 0x66e1f9823108c2) (w 0x10ae09782d3122d 0x1ac402f896f0431 0x2b9c6fd84651ab6 0x65429982310336))) (q (q (w 0x206442f41958082 0x287402680530da2 0xafc6ad844b0142 0x10fe4f483de8337) (w 0x10fc4db819b0255 0x66e6ad844b0142 0x261c21fc5db05b9 0xf6c339803506ea)) (q (w 0x2f9a238c85b0a86 0x11c402f802d087e 0x10fc0158a0a887f 0x118404e84590336) (w 0x11940ca841705b6 0x5e20cdc0410462 0x2820bcc09d1ab6 0x4ac02484f90866)))) (q (q (q (w 0x12c73844339ab6 0x150c02f85bf06c6 0x105c1ee885d0866 0x5e442e87ad019a) (w 0xfcc04e8d5b0336 0x11940ca841705b6 0x12e06680410462 0xe3c0148ec70681)) (q (w 0x33442e805b067a 0x66e28588f482f3 0x12c09781791129 0x105c2328041016e) (w 0xa72025c231032a 0xa720cac4f7128e 0x20dc1ed42db9036 0x5bc541438f8736))) (q (q (w 0x6541c7895105b6 0x105c21a81b509ee 0x24341f888bf0a3e 0x8c423284610c9a) (w 0x33402080b70096 0x193417d8ae8832b 0xd445f84170a66 0x2cf402f8bcd07b2)) (q (w 0x8c4232804b032a 0x3142025c0cd0082 0x133c1eb41958972 0x118c24688568463) (w 0x12c09e42db819a 0xe3e0258466827b 0x6a1f9c0270a25 0x139c32444338842))))) (q (q (q (q (w 0x10fe06680a10a66 0x10e0218e31022d 0xd0222ccb590ef9 0x33441c4341819a) (w 0x118e06689d088c3 0x275a238c0cd117d 0x33442b44b9819a 0x139e0668a428977)) (q (w 0x5ea27ac0cd0df5 0x3345b7417b819a 0x144e066881489f3 0x2de229dc0cd16c1) (w 0x3343b7453d819a 0x150606688548a7f 0x222a2a4c0cd1011 0x33463c455d819a))) (q (q (w 0x15ae06688ba8abf 0x34022b9c0cd19cd 0x3344e74581819a 0x171e066887c8b4b) (w 0x268a2f9c0cd1511 0x3344284673819a 0xbe606682f88d63 0x3382365c0cd13c1)) (q (w 0x3345de46d1819a 0x27e066809e8df7 0x111a38dc0cd10ed 0x3345da4447819a) (w 0x50606681408edf 0x21723b8c0cd1be9 0x3344a44781819a 0x1eb60668bc88f2f)))) (q (q (q (w 0x208a3d8c0cd1d3d 0x33458a47b9819a 0x1af606686bc8f93 0x27ca1bec0cd06f9) (w 0x3344aa47d7819a 0x1fbe0668cb88fc7 0xc6a21cc0cd0871 0x334204431b819a)) (q (w 0x1436066850c8813 0x1ab2359c0cd0d65 0x33452d46ad819a 0x1c606680708fe3) (w 0x272203ac0cd00e9 0x33417547f9819a 0xbae0498110819b 0x109c04785d50825))) (q (q (w 0x1541a4845b08ba 0xb5a047c12b136e 0xb5e16f831918f6 0x28432385bb1b35) (w 0x82c44a42838506 0x4a408180388827 0x4001403980ca 0x19c0b2800b0112)) (q (w 0x2034103812b0252 0xe2000c22109da 0x168406080030592 0x6fc033812b09da) (w 0x4197820708fe 0x8840fd86470622 0xca451c40018092 0x2c44334003865a))))))) (q (q (q (q (q (q (w 0xcb44ec400b8f46 0x12c72440398656 0x3ac3964065940e 0x192033c329064e) (w 0x124275408989f2 0x2e005872c8183 0x40e195832d1349 0x6fe195832916bd)) (q (w 0x1e84194832701d5 0xcac19485888443 0x1a3436089e68593 0xc9c29c43118836) (w 0x2e0c231432f8656 0x6fe0df872c884f 0x1542081c1030f15 0x1ea4307832d064e))) (q (q (w 0x118e54287ae88b7 0x115a23fc64d0f4d 0x13b630584578b62 0x115c3ae45398eba) (w 0xd040ee8c1688af 0x1ebc3d186850e42 0x14b422b86050c22 0xc29c845b0f56)) (q (w 0x28e43d5445b8eba 0xca4193880e8a73 0x162640787a68aa3 0x1e2c2d8830d0cc5) (w 0xc363ae821f08b6 0x9dc1a081bb182d 0x1eac342852d0e42 0x18143d7821f061a)))) (q (q (q (w 0x1d74138819b0c16 0x9de22b845b0f16 0x9dc3d1861108ad 0xc36296879684ef) (w 0x2f9a22bc49100c9 0x21fc3d4445b8a5a 0xc9c32684628bab 0x1ea2231c7a9065a)) (q (w 0xe642ae46479076 0x1a162968aac8cc7 0x3a425b80ff0f49 0x2016195832916b6) (w 0x2014316c62d0f55 0xcb459182770602 0xcb42e948058656 0x201408148098656))) (q (q (w 0x93612684b88207 0x6fc3d287870015 0x40c257878b0a5a 0x18b413882770baa) (w 0x203c3d0400b8602 0x14b425787868207 0xca416487a50a72 0x1e8c3058271065a)) (q (w 0x2c30787a90c22 0x18143d7847f04ee 0x14b45a1400b8016 0x1e2c15a873e84ef) (w 0x9dc263842d073a 0x1eaa13bc00b0eea 0x284c38740038006 0x3fc07d82370f16))))) (q (q (q (q (w 0x118c13b8002856b 0x1dd42a881a684ef 0xc0613b87a70016 0x16ac3ae86770f55) (w 0x2c3ba85c90b62 0xbfc2a887a10c8e 0x9dc3d383010f16 0x1e84186800285ff)) (q (w 0x1e8c17f860d0f52 0xca413b858885ff 0xbfe17f8301864e 0x19a43ae821f0569) (w 0x3ec3968917084e 0x279c36280e9004a 0xc046ad87a10732 0x9dc3d382ff0836))) (q (q (w 0x69c326858884ef 0x2c3ba8329064e 0xbfe30d81b2856b 0xc9c301845d013a) (w 0x2c3ba832b0652 0x9dc3d282b50f5e 0xcac19482fe8603 0x9dc3d2800b0eea)) (q (w 0xb7c1538d4c85ff 0x2d449e86ef0e5a 0x356c18087a305fe 0xad43d7800b0eea) (w 0xad40df878a856b 0x202413bc2770f4a 0x26642d8875c856b 0x11e43d786ef0566)))) (q (q (q (w 0x219c22a832f013a 0x1dd419583270f46 0x175217fc63f0016 0xc063d482770c0e) (w 0x271445e83a10f71 0xe0c30487a300ca 0x1e941cb830104ee 0x1cb4110878b037e)) (q (w 0x19428988bc837f 0x9dc261888f0443 0x19c3d080ff072e 0x294a033c1bf0602) (w 0x1e920dfc0650eca 0x19e3d380670592 0x9dc1958327050d 0xe0338002850f))) (q (q (w 0x18243d1835b0205 0x15843d38329064e 0x1dd413b85790a66 0xc04001875d0016) (w 0x246404e856c80cf 0x161411a81bb119e 0xcb41948067056a 0x1dd439681431ab6)) (q (w 0x1d7418087a70016 0x2b9c17f40678006 0x14cc03385b50f42 0x64c3d382770af2) (w 0x1dd418080030eba 0x170c09540678016 0x15443d34103864a 0xa4c0e987ce856b)))))) (q (q (q (q (q (w 0x50c6ad82771332 0x1d740c987a70e5a 0x2c3ba83010006 0x182033c0670f56) (w 0xa1c09587a30092 0xad43d08067013a 0x9dc001875d0326 0x1dd439681431ab6)) (q (w 0xe18087a70016 0xd6c03284890975 0x1ebc2ff80388017 0xe00182770c9a) (w 0xe6296811f1359 0x193429f833909e9 0xce4326853e80c3 0x15bc144842280cf))) (q (q (w 0x19c20e834108d6 0x1afc60b843900c2 0xe438481b90a5a 0x19e19b87d080c3) (w 0xd40f688910aee 0x1c240d5852d00c2 0x13d201cc0390372 0xd041ac841d0c9a)) (q (w 0x18601c852d182e 0x5bc2bb839b0ff9 0x1afc20b81ab8b52 0x18419c8c17112e) (w 0x20f20dcc64d0a5a 0x331c2bb82890576 0x16a40d5816f08d2 0x305c21c88970d7e)))) (q (q (q (w 0x14b403087150672 0x1cfa030c1b90c9a 0x1f420d5c061006a 0x1840d5858b0676) (w 0x5c41228b668373 0x321c0f641d38a5a 0x74e296894f03a6 0x15dc0f281711921)) (q (w 0x9de29681d306de 0x1fec4508171191d 0x119408f81dd04ee 0x14b432684f506ba) (w 0x1840d5858b0072 0x162c03340398372 0xd02030c0610356 0x18401c852d0bd6))) (q (q (w 0x279a01cc1b90356 0x167c358406189e2 0x6ae26f852080cf 0x10540dcc55f0a41) (w 0xa1e20a834084ef 0x5ea15acebb168d 0x76455c8c531786 0xaee2e5874083b3)) (q (w 0xb2627484310b49 0xa4217fc571129d 0x2d946124301948a 0x253457a430d85be) (w 0xd0421c8b28864f 0x92c06a81d28653 0x1fec0b88e0081ab 0x305c1d481db01aa))))) (q (q (q (q (w 0x20f420b8329066e 0x105c23440d58a5a 0x352194c4390652 0xca429683a9167e) (w 0x6dc03f820481ab 0x1fec0bd81d31cb2 0x19f42d8852d1326 0x25fc3ad41b79926)) (q (w 0x9b447389bb03a7 0x6dc12285df1696 0x9c4bd867d01aa 0x77439f83ad0572) (w 0xc401a81db03aa 0xca460b81bb0676 0x5ea06ac0390a5a 0x6de2968abb1122))) (q (q (w 0x6a403f82051925 0x264c0bd82ff034a 0x74a0d2c5b10a5a 0x17dc2ef861711ca) (w 0x19f41d681b7034a 0x7742a0897b0b1a 0x9c1ca81db03aa 0x305c0dd898d1326)) (q (w 0x213406a852d0652 0x3562968329182e 0x7ec40d888901b5 0x6de04e8540834b) (w 0x11d407a80091611 0x2eb409589b708ba 0x4ae001840b0c12 0x2e520e9c61d0e15)))) (q (q (q (w 0x356c13e420592fe 0x9f63c0876c84db 0x119c02d84b914bd 0x2a0215cc3db07a6) (w 0x126417d42ff86b6 0xcc5fc432980ca 0xcae0ee88970a5a 0xb12036c1dd00d9)) (q (w 0x356c45983210346 0xb166ad864a8347 0x26f2190cc8b0fdd 0x2a9c14e432d8532) (w 0xf7410d8084865f 0xea66ad83d08743 0x17720f9cd5b03e5 0xe440d43d19ab6))) (q (q (w 0x148c4d643d3928e 0x124c23444238686 0x20c03a8080884f 0x1f2a03ac3f50282) (w 0x26da041c8110072 0x356c103442d9ab6 0x8266ad8208840f 0xc7a192cd5b0649)) (q (w 0x356c094431f9ab6 0x9fe6ad827e8253 0xa0213dcd5b04f5 0x356c57242819ab6) (w 0x11566ad8cb48863 0x195a231c00308e5 0xc32c44738006 0x11e600188d888eb))))))))) (q (q (q (q (q (q (q (q (w 0x194223fc0030d1d 0xc12c44af8006 0x2866ad80a084b3 0x2ee229cc0031775) (w 0x356c33d453f8006 0x15b66ad8d708aa3 0x1d822b7c0031b2d 0xc04645778006)) (q (w 0x16166ad882c811b 0x1a222c4cd5b0b81 0xc0cf458b9ab6 0xaa66ad82a8833f) (w 0x702241cd5b0905 0x356c35041c18006 0x167e001866c8b1b 0x258a2e0cd5b0c81))) (q (q (w 0x356c4ac45c38006 0x100e6ad84028b93 0x260a1bbcd5b06ed 0xc5b145cb9ab6) (w 0x4ce6ad81328bab 0x241a2eecd5b15a9 0x356c0e245eb9ab6 0x2ce6ad80b2838b)) (q (w 0x12920f4cd5b03d1 0x356c0a844a59ab6 0x1466ad805082a3 0x982101c0030405) (w 0x356c34a42618006 0x5b66ad816c8c2f 0x117a1dfcd5b077d 0x356c38f445f9ab6)))) (q (q (q (w 0x18b66ad87c48c37 0x20ba21fcd5b087d 0x356c47c46419ab6 0x192e6ad89c28c8f) (w 0x2bfa191cd5b0645 0x356c06c46519ab6 0x5de6ad817681b3 0xe0018d5b011d)) (q (w 0x140a047cd5b0205 0x356c15d41039ab6 0x140e6ad87f28577 0x282095cd5b0255) (w 0x3e44a146579cd2 0x112e22580a08cb3 0x31420cdc2710335 0x182c55044338866))) (q (q (w 0x190e30186428cdb 0xa72316c6030c59 0x16d4228467b8bfe 0x16d64708a7e88a3) (w 0x28233ec39b03d9 0x8dc4bf86898eb6 0xa8c1dc81a701f6 0x16ec2ea468f8836)) (q (w 0x1c64383871d0bab 0x1d1c2ea46958d8e 0xd3c36787950f32 0xa0c091434f8d2a) (w 0x48e0508237069e 0x4a459b82c10bdd 0x5cc3c08de68583 0x1f5c26f889515e2))))) (q (q (q (q (w 0x77a1a7c12f046e 0xdc334807f03ce 0x9f419e803b06e2 0x1fe1cc805b0f02) (w 0x168416083eb0d9d 0x12045be41df94c2 0x2bac1dc81a703be 0x2841dc81a7128e)) (q (w 0x248c4fa41df9016 0x12402f81df0fa2 0xee40d3807f0cc6 0xd3c26380410d8a) (w 0xe6426184c50832 0x106419b84f1066e 0x1061cc84c3098a 0x25fc2ae805b0645))) (q (q (w 0x1042a487d7123a 0xd3c36283b9034e 0xe6426184c50832 0x1fe1ab890c8083) (w 0x12402d805f0246 0x137c23886cb0cc6 0x130c36284190082 0xee40d38399098a)) (q (w 0x1040158baa8083 0x77e6a28e748247 0x104347899113cd 0x1a8c34f87cc867b) (w 0x169405a815f1c56 0xd04360852f19a6 0xe640158031067a 0x3ec4f381230d96)))) (q (q (q (w 0x77a0afc0410d1e 0x225c4bf84c701d2 0x10f42f082350062 0x57c1eb83ab0682) (w 0x279c09183990056 0x1a3c1dc81a701f6 0x22cc39540418082 0x163445986ce8247)) (q (w 0x25fc10f812301d2 0x181c4c486da8247 0x3aac553864b053a 0x10409180a11232) (w 0x185a091c02b0062 0x2a9c30d829d0c0e 0x246440b8eab0682 0x3a402083991056))) (q (q (w 0x2c120afc02b0062 0x18243038007138a 0x1041c1802b0732 0x48e091815f0142) (w 0x51c1fa81410101 0x48c09789170296 0x1d02012c02b004a 0x245c39e864d08be)) (q (w 0x16c02f83228247 0x8ca0a0c97f13be 0x504331415382a6 0x12c3ce4025804a) (w 0xe6402f855c8283 0xae20afc02501f6 0xe64359833706aa 0x25b4020814103bf)))))) (q (q (q (q (q (w 0x50607d80410732 0x3ec020839912d9 0x97412742b9804a 0x18cc0b1828d022e) (w 0x12c29989870652 0x8c2178b3108e2 0x88445e81df00b6 0x50415c89c500ca)) (q (w 0xe6401280fb02be 0x194c2e540258082 0x157401682d905be 0x8840e38aa7098e) (w 0xe642618041111e 0xa72012c02501fe 0x271445c404191e2 0x1574012805f0732))) (q (q (w 0x2cda0a0c05f0732 0x34b4216415f92fe 0x3fc48b815e82c7 0x57e661821b01f6) (w 0x52c53f8b7102c5 0x147c00f8883097a 0x208432686cb08e2 0x8642ac879702be)) (q (w 0xf5c40b8bcd1362 0xe6402f8863000e 0x2ec07d803101d2 0x1df20a0c141004a) (w 0x15720afc70b0d4a 0x5061cc805f0282 0x58e3be89390d99 0x4c20efc1730cc5)))) (q (q (q (w 0x77a098c12f0136 0xce41b881310356 0x16c1e783611822 0x198c01280bb025e) (w 0x16c0a581df03f2 0x15ac03f41318cc6 0xe64261807f8d96 0x4c6331813102e6)) (q (w 0x4c609886ad03bd 0x77e3948b1f1201 0x77c1b8809b0479 0x2ec28a8519121a) (w 0x1240a080a1004a 0x1b2c26f813100b6 0x23ac03f84db0ad6 0x1b2c2b589d30cc6))) (q (q (w 0xa7203fc39911d6 0x28429887971a16 0xe643628dfb0282 0xe642618221004a) (w 0x1e141f580008137 0x24e436440018d9a 0x16c645800083bf 0x26c00381310cc6)) (q (w 0x35a40a080a1004a 0x1fc09886630092 0x6012809b000e 0x446485c90e79) (w 0x26c01281410142 0x77e0ef87348003 0x77c003832102c5 0x26c26184c70002))))) (q (q (q (q (w 0x198c02d813100fe 0x2542000c399004a 0x214c0e4824b02ea 0x1c9c66985310d7a) (w 0x941cc87970b26 0x407f802b0062 0x26e50e812880ff 0x4c66fd87871af1)) (q (w 0x58e3c281870ee5 0x1e1c003842d0162 0x1fc297813101d2 0x61e012800101fe) (w 0x3fc07d80e906f1 0x28403f80250002 0xb143cc41c98282 0x26ac3cd41df8cda))) (q (q (w 0x342c0c381c903be 0x3fc03f81410142 0x25d439541878002 0x72629781311a16) (w 0x1fc29787871dad 0x7e6012800101fe 0x7e427d81df0f35 0x1fc0e481870192)) (q (w 0x3fc0a080a1004a 0xfd43c9407f8002 0x13438686cf026e 0x3fc07481211356) (w 0x28407d85b107ae 0x1c06480b10282 0xac1cc807f138a 0x8da026c0250002)))) (q (q (q (w 0x18620c3c00101f6 0x134382872b0476 0x3ec07480c9030e 0x136012800101fe) (w 0x1014189861d0e69 0x164c29186bd0ba6 0x19b411d873d0f2e 0xf7401881410142)) (q (w 0x2324394804d07ae 0xe6403f89c5004a 0x1cac07d87050056 0x30ca0c3c00101fe) (w 0x232439581871542 0x3fc0a080a1004a 0x4015807f138a 0x13458841878732))) (q (q (w 0xe644e28007030e 0x1fe03f80010056 0x1df204dc3f50135 0x1fc385809b0c3a) (w 0xf5c1ee804d030e 0x407480fb0056 0x61cc80250282 0x14c2012c41b0981)) (q (w 0x76c556805f1232 0x81c2a383c6809b 0x26e07d85f280ff 0x10c20a0c0e90251) (w 0x183414e418781d2 0x77e02481288393 0x27c20fcc87b0539 0x12d405042219262))))))) (q (q (q (q (q (q (w 0x93e471829c847b 0xa7212ec5b90539 0x22ac14e42b99aca 0xc862718b308627) (w 0x76c34f865d0465 0xc8e2a080068467 0x14b219ec7cb0539 0x22521a7c5231bca)) (q (w 0x14b441e43618a12 0x3241a7859686f3 0xd6c48c890f000e 0x2cf40ed80010736) (w 0x16c4050820b0e56 0xd8402d814306c2 0xd862d788c0869f 0x39a1a7c509069e))) (q (q (w 0x7b215bc2b70a7a 0xaac13743cf99ca 0xf840e2426f8126 0xb8a217c0570557) (w 0x16e432044818c16 0x131605d80e4896b 0x329c06e84930175 0x76c6c540dd8126)) (q (w 0x14262d787b289c7 0x16bc3884519899a 0x96e12d89988a3f 0x28229ec8ff0539) (w 0x87c0cf45478d16 0x157605080570a93 0x241b384af0405 0x3d425683c3078a)))) (q (q (q (w 0x3d602880a08013 0x1f921e1c17d040d 0x8a444a44ad8c82 0x16365ca83888ad7) (w 0x9fa2cbc0950681 0x179c31c45a58306 0x17260ad86f68b73 0x134e5ca84d30039)) (q (w 0x172e4978c070501 0x175627d8e030241 0x17be050805d1081 0x19230bc5b112e9) (w 0xd0216dc54105b6 0xe4c2f9461986b2 0x186e1ca869e8be7 0x11b2319c2e30fcd))) (q (q (w 0xa7231cc46b0eca 0x14bc346464b8336 0x11c5a982908cc7 0x8640d687708523) (w 0x12040644669842e 0x19b659789168903 0x1d8c345c5af12e9 0x1a3e00088c10d1b)) (q (w 0x15d406480b516d9 0x17fc303860b0712 0x407d897b0d1e 0x19b448b8af10a76) (w 0x45c049849e8cdb 0x33e4347c03b07aa 0x6403e807b06d6 0xe4c6de84610682))))) (q (q (q (q (w 0x2bc4097803b005e 0x19b407d8895122e 0x306c21f4393922e 0x2d468f8a210142) (w 0x228c24f82f70ab6 0xff408b837506d6 0xa4017855f0126 0x105419f83a5006a)) (q (w 0x124c29089e70986 0x4bc07d80250a66 0xe4c00084df1662 0x291421a89e6806b) (w 0xd40a7803b0226 0xe4c09784df01f6 0x131c13b84bc806b 0x1d040918b95073a))) (q (q (w 0x4bc326801d026a 0x51c249814b046e 0xe4c01a897f0247 0xf1c1d08206806b) (w 0x11bc03242778b7a 0x2040d78020867f 0x4ec395402180fa 0x44c16f80e90d0e)) (q (w 0x31c420b84350202 0x51c01a812f0192 0x2b8422f873c8727 0x72c35d85950276) (w 0x51c0978417086a 0x1caa1d0c0310066 0x28409d8a3f149a 0xe844f68919074b)))) (q (q (q (w 0x127c03943a18062 0x45c089826905ee 0x51c01d812f0742 0x1cc02c83a480e7) (w 0x1394326803b0726 0x157c1fc814702b6 0x1ef2039c3f70972 0x380c2004269817a)) (q (w 0x3a472688b70f1a 0xe4c134873c8727 0xd0c1af89190142 0x40416f80b508d6) (w 0xd4272812f012a 0x37c00b806e8727 0x1754395406f81c2 0x2a6439540df8d0e))) (q (q (w 0x22dc24d878c8743 0xd0c1d082691c9a 0x3a406f841708ce 0x98c06e40df8192) (w 0x62c66182f700ee 0x157c272809507aa 0x37406f80a081bb 0x164c1c9806f013a)) (q (w 0x72c16f802b0062 0x254286810107aa 0xd409784e50c9a 0x12e42af83f907ba) (w 0x1c32037c07307ee 0x13bc06484250966 0xd4037823712fe 0x126c01c86dc80df)))))) (q (q (q (q (q (w 0x11a41a1835f0842 0x27f424983dd1552 0x6ec51040739146 0x484684831f0092) (w 0x2743268d8905ce 0x4fc36780f700e6 0x22d40a780350f8e 0x882039c27100de)) (q (w 0x1cc06ec64d0d6a 0x1b72039c27100de 0x126c06fcc33027e 0xd0c1af84210072) (w 0x2d4451846b08d2 0x124c4fe80730192 0x1bc0a787c7116a 0xfea037c3dd006a))) (q (q (w 0x1ce06a84210676 0x2a7c1ee849b1186 0xd7c1a188c1006a 0x1bc57880b506d6) (w 0x9a624d88c28443 0x230401a865b153d 0x1f3a17bc06f0686 0x230c06a8ad10ab2)) (q (w 0x11a423083ad05ee 0x1bc57880b50442 0x352110c36b06be 0xe2424d88c3030a) (w 0x2bc41ee84991ca2 0xdac1af83431182 0xbde1d683fa830b 0x1a3c01680c70945)))) (q (q (q (w 0xfec1d58b0b07aa 0x2bc40978ad10d76 0xde444a89170076 0xd7c11082f708ca) (w 0x11a217bc06f06d6 0xdac1af82f700e6 0x88406482e7030a 0x1bc3b18035153e)) (q (w 0xd454f83dd04d2 0x1ce1a1806f1182 0x2bc40c2c4990c9d 0xd82134c06f0443) (w 0x105c23342f780de 0x329a1d0c1030727 0xe963f880771aa2 0xe140cc86bf1185))) (q (q (w 0x3a401884b70422 0x31c1fd8113075a 0xe9403d80170032 0x2304578812f00b2) (w 0x84644a89170076 0x30ca1d2c2f70539 0x2821d6cb390d86 0xe241d680b30422)) (q (w 0x10cc1d286050336 0x230401a8a9f0e02 0x1d8c5788b2b0192 0x119c202846b013a) (w 0xe84039806f04d2 0x9a459580c905ee 0x1be0378af100e6 0x181c03480b50185))))) (q (q (q (q (w 0x15d443f80698c1e 0xfbc3c0846100ca 0x1ce0378af1112a 0xb8c0dd85930db9) (w 0x1b6c07b80691a12 0x1943e3813f0d9e 0xb4c1f681cb0926 0xfc437d810105be)) (q (w 0x52c2388095025e 0x1cc03783f5029e 0x29f439e4069806a 0x377c2c582e30142) (w 0x194034873b0e82 0xfc437d81cb0926 0xfb40978471012a 0xfd40a7814b0c9a))) (q (q (w 0x2702034c07300de 0x148437d806f827a 0x22540a5849300e7 0xdb2059c12f029e) (w 0x148403785f90df6 0x28209ec069025e 0x16141c441cb80ba 0x230a108c13d0aea)) (q (w 0x2cc10885b30eda 0x4f609e857500d2 0x125c24689350681 0x4f609e80690166) (w 0x51c49a84b900e5 0x4bc059813d15e2 0xa4404c407380d2 0x11c010802b0226)))) (q (q (q (w 0x1484244848f0972 0x1a401a80410036 0x53c0a38811025e 0x44a04cc07315e2) (w 0x11c010802b148a 0x5fc0178d728167 0x4f62908ad115f2 0x1924108c0590141)) (q (w 0x12401d80850436 0xf2209ec13d1b8e 0x39aa134c4531b3e 0x9a613483bd009e) (w 0x47c1bf80eb0141 0x22d406e826915f2 0x24b405a813d0f8e 0x31ac380834306e2))) (q (q (w 0x1c6c1d98811066e 0x4bc2498521098e 0x2640398069006a 0x12d42ba40dd8a62) (w 0x37603980dd1182 0x15d41c4860104b9 0x28209ec0731182 0x86c3f88049132a)) (q (w 0x24c063808500fa 0x124c290425d8076 0x26406e801b027a 0x1a401a812f00e6) (w 0x127c015808080e7 0x26601d810107aa 0x4bc05a825d0191 0x1f4015868e81bb)))))))) (q (q (q (q (q (q (q (w 0x11aa09ec03b010a 0xac1af811301ba 0xec24c857502e6 0x2bc448b813d0032) (w 0x1a4039864d112a 0x8b404c40dd825e 0x11ac0cc80c70432 0x271c018835f1656)) (q (w 0x6406e80810d1e 0x126401a813d002e 0x225448b803b15e2 0x4bc03480730c9a) (w 0x10f40698bf481bb 0x4141a082c9002e 0x374548844f126a 0x126444a8917006a))) (q (q (w 0x4bc034864d15e2 0xdb42fc407380e6 0x148400d874b0812 0x1940348035025e) (w 0xdbc3e740d380e6 0x2d459582b30122 0x1a1c06ec0c90123 0x6c26387630b1a)) (q (w 0x34c039803500ca 0x1d8c1738a9f01ee 0x2482082c0d3006a 0x182c4134199869e) (w 0x6645ca838901ba 0x1d8c17381050e6a 0x19400d84c7153e 0x3760698073006a)))) (q (q (q (w 0x38408082630131 0x2d42348421012a 0x245c0348035025e 0x26606e80d3112a) (w 0x44c08080e91195 0x11a4063813c820b 0x1a409780950842 0x3740698895122e)) (q (w 0x2640648105006a 0xec3b18035025e 0x3740698895122e 0x41651a83928133) (w 0x4141a08e65076d 0x5ec135826301c2 0x225c00b801903de 0xac018807d0102))) (q (q (w 0x4bc089842b0202 0xec039803500d2 0x3740698895122e 0x155c46140358132) (w 0xbc01680a1112e 0x1f410d87f10092 0x1a409780c7010a 0x1cc03288c10ec6)) (q (w 0x24c04c88950076 0x2660698917006a 0x5c04281ad01c9 0x127c0fa8250818f) (w 0xd641a080c702f6 0x1a4097809908d6 0x37444a803b00e6 0x245c01a80950126))))) (q (q (q (q (w 0x7c46db407381a6 0x5c00c817b0682 0x239c015807d0102 0xd4049809500e6) (w 0x245c44a803b01ba 0xd6034812f01a6 0xd601a84930309 0x122424786d10165)) (q (w 0x51c0a780d30972 0x4bc034803515e2 0x21e40178dc6806b 0x94362853b0032) (w 0x245c578812f01fa 0x45a034c035112a 0x3e413e803b0036 0x2eba039c035025e))) (q (q (w 0x26601a891701f2 0x183c4ca831d04f5 0x28402485750306 0xec32e8037112e) (w 0x209a059c895122e 0xcac2e585750c1e 0x28445185bd013a 0xbc1a08ab900fa)) (q (w 0x26411a80b3072a 0xbcc460817b002e 0x4bc039827d05ea 0xec0348a9f15e2) (w 0x1b9c06481dd112a 0x1ce01a891701f2 0x6c17a839b19fd 0x1cc04a8b570222)))) (q (q (q (w 0x1a4578812f03ba 0x245c01d803501f2 0xd642ba4073912a 0x11841a0899506fa) (w 0x2141db821b0362 0x28432c80c9025e 0x2d5c04a80490cba 0xbd4179817b002e)) (q (w 0xdc0b9801b11ce 0x245c01d80f900d2 0x372444a8af1006a 0x1cc4618a9f0b4e) (w 0x239c17a88c10092 0x1a401b81730036 0xd444a803b01f2 0xbcc0884085922e))) (q (q (w 0x2ce432940938126 0x15b4473805705be 0x2543c088c10036 0x1f410d81ad013e) (w 0x2840bd801712ba 0x6ec0e881d7005a 0x24c03988c300d2 0x245c07c88950076)) (q (w 0x266097803515e2 0x6b43c08095013d 0x5c03e807b073e 0x5e41aa834080f7) (w 0x444021801b012a 0x1ec0bd82f5022e 0x24c04c8085005e 0x1a407c803b00e6)))))) (q (q (q (q (q (w 0x245c5788035025e 0x3e46d64069912a 0x1ce48b803505ea 0x245c07c8b2d00d1) (w 0x2d45c3407b806a 0x1cc0bd807b010b 0x8840978af1112a 0x2bc448b80f90126)) (q (w 0x120203dc12f006a 0x2bc40978373010a 0x1202042c069112a 0xeac47382cd19b6) (w 0x27c04a80850682 0x2574461807d035a 0x5c03d81dd005a 0x4bc07c809302f6))) (q (q (w 0x225448b8af1006a 0x225401d807300d2 0x10d42af4017922e 0x10ca034c5210226) (w 0x1bec26f84e500de 0x2542af406980d2 0x6a039c3d50a42 0x64037807d166a)) (q (w 0x2d403985170df6 0xec034873908d2 0x124c01a812f01f2 0x162c1e54019802e) (w 0x5ec62b80a107ca 0x44c17a82f3004e 0x11c40a78095022a 0x4bc37d852107ea)))) (q (q (q (w 0x4d443040278c9a 0x51c0a5801d0962 0x1940378027046e 0x53a013c017006a) (w 0x145425c81470602 0x4bc01384930912 0xfd40a54027802e 0xd401380f9138e)) (q (w 0x4fc35a4027802e 0x4fc37040699b12 0x32414e860511c2 0x19341b58b2b00df) (w 0x22d42d7814f0926 0x1ba039c027002e 0x9c45a85af0c9a 0x2d46f8406f802e))) (q (q (w 0x45c17a817b00de 0x1cc1a083af0126 0x9c097851713fa 0x53c249803501f2) (w 0x1024020406f802e 0x1bc0d585210036 0x53c45a84930b5e 0x5c3268027025e)) (q (w 0x14c40368c6e80df 0x131c1328b190812 0x45c16f831e80e7 0x82c050821f00e6) (w 0x56c570813b054e 0x3e403780190076 0x19340138035025e 0x134c4934019802e))))) (q (q (q (q (w 0x4d417887410246 0x193400c8237003a 0x16c42a44017802e 0x9e6bb82da8033) (w 0xd62c1804f0bb1 0xa72037cc530141 0x26e405040739152 0x1f617383a880f7)) (q (w 0x1ac2042c1d90141 0x25a2033c06705ea 0x100c02240938832 0x343488202812b) (w 0x269c288840f06ca 0x2660f580a0801b 0x1c2a04fc2e70905 0x154400340b39452))) (q (q (w 0x34e41987d2818f 0x3761d18699195d 0x416692831703c5 0x2cda088c51d1cf1) (w 0x414425411386f6 0x45635a8588820b 0x45e3f382c50fc9 0x170c05580af08e9)) (q (w 0x2be006812b0746 0x1f6c3c2886d0f35 0x1ccc2e886d68247 0x59c0b28208827b) (w 0x52e06b870a828f 0x5a43be8afd015d 0x34a057c6090816 0x2bc05886a70256)))) (q (q (q (w 0x102c304853502d2 0x292c39d40af800e 0x59e334899882cb 0x1df43f3861105c5) (w 0x5ce59c8b8e82d3 0xa720bcc2e30f09 0x7242ba41859af2 0x6b622685108333)) (q (w 0x1a0d8c2150141 0x87c10341d187a2 0x265418e8d3883b3 0x64c12d816683c7) (w 0x2740f5c04902cf 0x141a0f8c42d0252 0x19ec3cf420b846a 0x8862fd8788842b))) (q (q (w 0xb9c56f809d0d01 0x88607b8220845b 0x27405880d5000d 0x6da12ec42d04a3) (w 0xcfc00341b78092 0x1f042bd877684c7 0x6dc18542658f1a 0x28c38141b795be)) (q (w 0x9a63f5843108c2 0x7fc135c22d0141 0x1a4c46683ce83ff 0x246213dc52d0736) (w 0x1792148c05f12de 0xd6c14842c586b6 0x3dc11680f48523 0xb262d8833281eb))))))) (q (q (q (w 0x22b2166c1f10141 0x240c1c1422d845a 0xb3602882cc85a7 0x1e32179c10f04a9) (w 0xc0627b82f782a2 0x1ed218bc5fb0eed 0x142414e433f82a2 0x1e7c2ff8150869f)) (q (w 0xef418543658f1a 0xdbe0ff836486db 0xc5c1b784f702a1 0xc5e1b7830101ee) (w 0xc5c284867b0fbd 0xdbe33b80a0862f 0xc5c10a85b110e6 0xdce0ef8944842b))) (q (q (w 0x136088804d0a65 0x11bc23b8065000d 0x134050437b8b12 0x27c10a404d8b62) (w 0x23a42c48792842b 0x2bc032846f036e 0x13dc18b83b90a86 0x98c2c441b7842a)) (w 0x4c7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1794255),(1,19608425387565177549578421801301827606),(3,1753174),(4,149740858762784251280161513721583334842395),(5,1040455223410811022),(6,19608445667501923806216076131916431392),(7,113811266068653),(9,124808395112559),(10,123159329751184),(11,1761313),(12,3689560502618242146318),(13,995415378846400626),(14,1277980),(16,62871522038249713900306572),(18,990912328974418034),(19,571993285550291120612016652319),(26,4543636128514530348996124649709590),(28,1058472921126355058),(31,4026990639),(32,136354877825134),(33,61964384996721368115658894),(34,535978389275099168),(37,14161666199),(38,74961924144216452373569647),(40,355810211233259546),(48,8265127749902600339612),(49,4026990624),(50,127008090284239),(51,68613440133636077340803186),(52,1116992772810154017),(53,69823841746828046554751146),(54,15772434619),(55,842268248410013742),(56,68007981018575742270840969),(57,136353804083310),(58,68009715026031669142495374),(61,1121523314097201198),(62,32439284269081),(63,294662978610349518316584165390),(65,1013429776751149167),(66,1058448727105191982),(67,113259899117592),(68,1121523315238363340),(70,4206118886174890352646),(71,6457108054124959883286),(72,75263602232826695399972979),(73,1121520566727778418),(74,4390761988740346019871),(76,8523413693231168675886),(77,120410080870557),(79,127005874413600),(80,1425454),(83,117659959230487),(87,304929226564942226107159912208006857883679),(89,55011880658551818038984735),(94,360331405596942367),(95,8671010163818981802098),(96,78618772627481),(97,968391028141899890),(98,355810211166109718),(99,14362239086),(100,12214255649),(102,1049437680969285774),(103,4464648047525051621408),(105,8265123232001669980187),(106,1058472920454709362),(107,123707273224246),(108,102266795655222),(109,7919747119),(110,156547503022194906266844687028741608718342),(111,8634116637182481219617),(113,127006882013353),(117,355825057190502431),(120,981886983817388059),(122,69822218000946813294870559),(128,66498963705999737239085204),(129,7718420535),(130,284758249259471808259510501398),(131,1008908581581832225),(132,36574212396444478840692774),(134,9150580475938179825783),(135,981897974974750798),(136,74961924229784845294100595),(137,61029069848608),(138,74960115962427927358079006),(139,1053968771675218016),(141,126456051949678),(143,15772434607),(144,247715023680618510),(145,579421831705735474775572799519),(147,12148154512),(148,17594266632206),(149,19109721485375612037220243545558081558),(150,1058472918307430542),(152,8486520207831186456695),(153,11409670193),(156,463918595676823569),(158,119859250856026),(160,85214298890254),(162,126456320352314),(163,60476293931022),(164,119309226369078),(165,123707272380444),(166,544998780790300694),(167,10201727009),(168,966735),(169,56221802917644587175641203),(170,3800421123141765816351),(173,123709487775768),(175,8264961085921336672287),(177,1053944579600859190),(178,15436005406),(179,1040432130981806222),(180,1053965470321606743),(181,13960339627),(182,534855080792732592693710151697),(185,1008926170479550494),(187,1035930176594591791),(188,128655075229750),(189,12081004712),(191,129207784538284),(192,74961924036124008902254671),(194,126458199982190),(195,698111270704111638),(196,10846928735012546469894),(197,11745468561),(202,121510397894859),(203,837769595913158688),(204,1035951066980212769),(205,126456320417847),(206,8338910223695779127410),(207,272377033559373145159623761934),(208,396364601467789343),(209,282280554316432099319296114720),(210,136354878373935),(211,102816619053134),(213,8302021240248908120221),(214,4390761986540853002263),(216,96768432914478),(217,842273745968218226),(218,74961997971732838896312468),(219,5030609577711653627394051579052063),(220,8302025743848803926161),(222,1121499123901980838),(223,8523377664983972364403),(224,145657469609199642671983077534381105168402),(226,542281209871170356056636514318),(227,129208053096635),(228,7382818903),(229,113809185431598),(232,14362198071),(233,6715317457703829684256),(236,60476293955598),(239,78617229123610),(240,1013429225384730678),(241,255041944258718492997242314766),(242,1117019716349010086),(244,33247636966895274812514330),(245,1040432130981806095),(246,1058470170803470504),(248,8523220016995036815386),(249,15436726390),(251,1941645),(252,136354878636142),(254,34758831188952601950822447),(255,8523219970817360396319),(257,14315123814493904920648),(258,837755300718993500),(259,495422350444249102),(260,495421800352890894),(261,1017933376915390515),(262,123707272880182),(264,9731956782),(266,614088082995249547465892036639),(270,126458467835994),(272,74960115971445022419017759),(278,69822218122550600303640607),(279,8043618164839402651680),(280,7637861851712319094816),(281,71031845184198595260424346),(283,10469916705),(284,986406528108871734),(286,783685164336635935),(287,11289920813158069854226),(288,69822255308818908762226718),(289,1116995523670302840),(290,100617462112370),(291,102816485367922),(292,102816619585650),(294,8670983143871089336518),(295,13825392670),(296,8671010108833265868823),(298,53332488445984),(299,986404327072653426),(300,297140067799297413374777327688),(301,1040432131384664214),(302,71032914811562114064572442),(304,2028481147634191950832189986496518),(305,69823103566269438709137440),(306,9150512904349971759136),(307,120409074057391),(308,41210611666414574373664352944838139930),(309,69822218000935817306177567),(310,531455546046693398),(311,73751411796522344006262937),(315,3245544581513081584834207688212494),(316,1040432681274695731),(317,581901641973955774306785230962),(318,129206845038737),(319,531455546046595094),(320,531454995955236886),(321,95665162936350),(322,68312352552513622515048562),(323,986406530055766216),(328,1040449725315604655),(331,1121523315976298665),(334,966766),(337,963884131993116827),(340,149741191130541283453327168935843458269218),(341,542281209871246917250301812750),(346,7748308117429080940576),(347,75263159303789047847223432),(348,128656685842479),(349,136347160264734),(352,33247636971401622816284686),(354,571993285587427803139313762335),(355,32439351377949),(356,544988886594871328),(357,3948013091778883608607),(358,8523219964218478682138),(359,113813212414094),(360,8670960626971792859293),(361,1117005965003702319),(363,56522964056005322836549663),(365,1040449725315358862),(368,545000979813539888),(369,966763),(372,3959881760),(373,56826191963904516446953612),(377,8043708210992151748640),(379,113262180876346),(380,69823546729544850863652978),(381,9150625516333104226419),(383,9150625516333238509775),(384,9150512904349972062266),(385,8523364137141049614489),(386,55313890766013748052492302),(387,1121511768487010418),(388,123705259139102),(389,409860003831472142),(390,1008909132613025853),(391,680075981473701917),(392,1117016967100424306),(393,126458199433326),(394,3154378781),(395,614088082995339621107706888223),(397,75264155662188648540119154),(399,4026990640),(400,129207314784413),(401,1040445323443552342),(402,3758489632),(403,8265123215509063065632),(404,8523413693780991352947),(405,129208119943282),(406,517946396431867929),(407,15705358454),(408,8265123242996853375006),(409,4464607515128405286944),(410,83015275634702),(414,15705161846),(415,123159127703648),(416,14228750536),(418,9003029041347177382002),(423,119860592820314),(424,1017933926738837618),(425,129207784415402),(432,123159127646241),(434,1117005969768734778),(438,614080524478461544967837057055),(439,1058472919918108718),(441,554662729463408295196494127130),(443,55617339480852335115362330),(444,8671010161618616500338),(445,69823103579791783201538080),(448,4206294548001438785567),(449,966703),(451,1058459725644046478),(455,972895730905170071),(457,972895731307823218),(465,436899196801646618),(474,1049459124130234482),(479,4353841476795602558995),(480,14832009276),(481,752161614132011022),(482,495439944778072078),(488,7382687799),(489,1013429774603665519),(495,1035927979517992976),(497,819734300978495519),(505,15772237965),(511,12416573609),(512,481935193277063182),(515,19608141404119561020420062722006466566),(518,58827831894042),(519,517963990832963654),(520,12470512451469814947858),(521,1008909132612509726),(523,118211795902578),(524,120410819158130),(525,120410953375858),(527,9187518983037898793074),(528,119860996235379),(529,1040431581158465607),(531,1013428127752462486),(532,119311038160928),(534,17594266632214),(535,542281209871246917251308453919),(536,436866758121570326),(539,74960263689502903761322016),(540,1058472920589369458),(544,123159127916625),(545,73752592536779443454320793),(547,8080516178031825715357),(548,128652524994609),(549,1035941726299537454),(552,32342123373969347006685210),(554,64878568661023),(555,1121523315909517519),(556,8265123229802110042144),(557,71032915266509249380204658),(558,531472590289027094),(559,8121114731),(560,119311441690777),(561,14942407690241203429452),(569,222653386473478),(570,224852409729030),(572,1747451636638908488),(573,1117005965138223182),(574,1116976276444995614),(575,1837523629186318408),(577,127005874421792),(578,1117019716348993711),(579,535960794941358103),(592,1013429225385042039),(593,8264934056631018258465),(594,128655343665210),(596,1067473522573025395),(597,963833548350644250),(598,1035951067315945568),(599,213857293451270),(604,123709622509772),(605,977397681265098894),(610,65289890294415920855195784),(613,1013393482733314071),(615,114905475416096),(616,7785373773),(625,129758144454831),(627,123709622419609),(629,30238650343438),(630,7717969967),(633,8301854571868054609943),(634,9150643533480191475826),(635,136351656632435),(636,136903762043084),(637,63225878470703),(638,53331616120846),(639,8486475169637500330190),(640,463918595744325646),(641,15436005423),(642,1058466873409724530),(643,1017933376915914866),(644,119860592762970),(645,126451823632439),(647,3154460710),(648,53332220182560),(649,14832836817),(652,981897975914307677),(653,120960977657970),(654,8523413677836462268531),(655,113260167553052),(659,194620672491619),(660,194621209362531),(661,9150517408498885935224),(662,129208120270962),(663,15705358563),(664,15436898419),(665,15705333875),(667,1035907085977788447),(668,14942272545964605792262),(669,121510733349021),(670,1035941171711295566),(671,15089702383366206349318),(672,1040449725315334286),(674,6567554350629926445082),(675,127005875372078),(676,33249149599904920546566158),(677,126458199466014),(679,1117021362663121002),(680,7718420567),(686,52592331887335980929384479),(687,123709286916241),(688,1040455772025577647),(689,914281307998478367),(692,103915862720668),(693,1008903635055517729),(695,1837523630058872904),(697,842273747646120104),(698,126458870415393),(699,14351832620417824284678),(701,66524413354016),(704,6899906535768945041562),(705,17594266599438),(706,8121073767),(707,981897974974726225),(708,531478088249704480),(712,8265105228602035347534),(715,918844285683703957),(718,517963990765379610),(719,297135835857889432578000748568),(720,53332488618016),(721,1058458625931321514),(722,4353895502947090292758),(723,15906717868),(724,15906472108),(730,136355146809374),(732,16442556476),(735,69823399137573463825432678),(736,517972786858811423),(737,15052993577442018517068),(738,96218407985184),(739,986406526230118514),(740,118207701319704),(747,134705409581170),(749,124808731189362),(750,66524480274457),(751,134155586650226),(752,134154512908402),(753,43985767317574),(757,11141234737),(758,103915862761628),(759,1058459723496562734),(760,1035941176207663182),(761,986401031759044762),(762,136905641074802),(763,136905640812658),(765,63225878470682),(766,55312414747264123628871694),(777,3948013104425213583391),(779,7919329327),(780,1040449725651321031),(781,129206375030957),(782,53331682918429),(783,32040223802814887383883816),(784,63229301415995),(785,9187514494833447780466),(786,545000433010802744),(787,1040432681274720431),(790,544988887064698912),(791,127008761389254),(793,128657893802080),(796,981902929555538035),(797,29319845736439718850330655),(800,7718420583),(801,544998783407841367),(802,8634058061797875220506),(803,136353804632174),(805,126456320344119),(808,409870999954382877),(809,7181402172),(810,14315123789751604543522),(811,783669768019501078),(812,842273747042017394),(815,100615380738087),(816,70730425237371955458736175),(817,9150639029330808291442),(818,991329),(819,4243142982560129671199),(820,833264898855452814),(821,58829979475997),(823,1117019163908227130),(824,113811198918822),(825,8302021240799134081227),(827,1058472919918108847),(828,32438948716573),(830,1058470171139014824),(832,69822218379288214724108320),(833,616567892599378012461369319538),(834,1058472919918043250),(835,517946946456313882),(836,11677433888),(837,7919493179),(838,1008908579031867425),(843,1053968768856678506),(846,70730425570698806728441952),(847,129206173704365),(849,8265136754352538648718),(851,391843406298734618),(852,1117021362931564662),(853,436899195593678862),(858,136351656124446),(859,3959808032),(860,414381198463688735),(861,129757607059571),(865,481935743771099215),(866,986406529451376754),(869,123709890977992),(874,78617229123606),(879,1017928977057505394),(881,1017933926604423282),(884,842273746773524594),(885,128653061906456),(889,1022376496222134319),(892,1121511768218574962),(896,8043753311868605218931),(900,1058473471284658290),(905,11878760480),(906,124259109585010),(912,1121520566459342962),(929,100617193595030),(937,25840603807761),(938,60478978449455),(940,9150566911256583331915),(941,4026916896),(943,986407080079966322),(945,123157785034785),(947,117655126597679),(948,73752592550288586625744955),(949,1058460275534569670),(951,103916399558813),(952,98967926169768),(956,9187460451637516640371),(960,116562259992721),(963,8338914727845095194738),(967,15235375211),(982,842273747042107549),(984,824257699667894444),(991,1017933926738862194),(993,1117012568717582426),(995,119856431841313),(996,136903761952919),(997,15705161839),(999,837770147146154099),(1000,1058472919716937842),(1006,1121520564580032626),(1009,8523382166934332252302),(1012,842273197621723251),(1016,98967926202513),(1018,9150602976892477169778),(1020,1013431426891849943),(1024,1099002568590942322),(1027,846779546565165170),(1032,15436726383),(1033,126453434671120),(1037,15436464239),(1039,8264961083723387207711),(1042,9150566947541339611158),(1044,842274297670320242),(1048,8121073719),(1050,74962034734607802572284018),(1055,53332220182559),(1057,8043600154838469697559),(1058,79171347423262),(1059,66497783078335928956305556),(1060,53332220125216),(1061,3959816224),(1062,120410953048178),(1065,990912328974811250),(1068,3357699267022003896351),(1073,1035945575932575886),(1074,1058448728514674830),(1076,986407080079573106),(1077,66524144853024),(1079,114363101986887),(1080,644071375254192175),(1081,128655343607866),(1082,1116994972370288697),(1085,136354878636151),(1089,136351656632407),(1090,136353804632183),(1091,102264245321758),(1092,136354878374007),(1096,1121520564311597170),(1098,15033565217),(1100,123157852938333),(1101,1013423728900579470),(1102,981897980947316763),(1103,3959881776),(1106,1035947773277429850),(1107,7651319838),(1108,136353804116083),(1109,126458199466099),(1110,1425526),(1111,1044962122311065775),(1112,4026785809),(1113,32989308649504),(1114,113259361976353),(1118,1040449725382910154),(1120,123159127375905),(1121,128657893703713),(1122,69521278227977874543599648),(1123,1117005969500332110),(1124,117659958960158),(1127,1040432131183337622),(1128,9150593984536427307062),(1129,1117015865104793657),(1130,1117015867252465760),(1133,1117010367815278650),(1134,136353804115998),(1135,136347428249630),(1136,136351656632350),(1137,13825335326),(1138,16711385121),(1139,8265132240304329556001),(1140,1116994974383554617),(1143,1035946125889749142),(1144,136354877857907),(1146,1035930181091385402),(1147,12617998514),(1149,1062978718233223343),(1150,1117015865104982112),(1151,1035941171979771982),(1153,1117005965272440910),(1154,968388282987126926),(1156,14832607381),(1157,32439284260889),(1158,13960339654),(1160,6973707030560253460595),(1161,58827831894030),(1162,15704383518),(1163,15033663521),(1164,1040432130981970062),(1165,1040443126635159694),(1167,14362271859),(1170,6863017558368448749683),(1171,119857237147681),(1172,129204361732241),(1175,1035951071812313184),(1176,9664077854),(1177,986406527706718322),(1179,535958595448340503),(1181,1116992766367498270),(1182,103366643867762),(1183,113812004274351),(1184,896276804355612686),(1185,842273747041992818),(1187,15704899695),(1189,571992983282041853086264336499),(1190,123159933321309),(1191,1058473471284396146),(1192,15906513068),(1193,123159598211216),(1195,846779546565034098),(1199,8117414155484147163281),(1202,121502545076256),(1203,60480320782378),(1205,69521499751070983414276128),(1209,1008919572671488015),(1210,7919747131),(1211,136347294523422),(1212,8265127745504016564378),(1213,8154429267762761384050),(1215,12483526717),(1216,136351656902713),(1220,3959685137),(1221,103916131229862),(1222,15772434587),(1225,15772434575),(1227,66524144861216),(1228,1040432681274695830),(1229,7248511035),(1230,3357663238224448061471),(1231,1058466323385000050),(1232,1053955574985515066),(1235,53332488683552),(1236,531454995955179545),(1237,63229301055543),(1238,1040455772025569454),(1240,96218677321870),(1244,1121523314097250473),(1247,972895730905194646),(1250,1040449725315760270),(1251,13960339611),(1253,128657491091546),(1254,83015275634714),(1262,120410617782426),(1265,4280162589091381600311),(1267,14765744338),(1269,819740897712660512),(1275,8523382168583667310797),(1280,1022381994384711762),(1281,113256207884318),(1282,35968457966823234995486751),(1284,119311374598343),(1293,6715263390866586460175),(1295,4390680904153159696415),(1299,1058442131243597990),(1300,481935193209561117),(1301,50031738896415),(1305,2393609092689340831520927024373787),(1311,136349642858526),(1319,126458870489184),(1322,53332421459994),(1326,8634004010904221769771),(1328,7919747102),(1329,63777781809181),(1330,127008023118031),(1335,126455716888743),(1339,136353804042270),(1342,129758144356527),(1343,15704440862),(1347,3357573164031870754841),(1350,53332421115921),(1351,534854176828936409132123234440),(1353,1117006520397512823),(1355,8486331036855090659496),(1359,123159932780577),(1362,3959832618),(1363,15705358447),(1366,129207784562863),(1367,4353823459647710224415),(1368,120410617757883),(1370,391843406298734606),(1371,544998784011821085),(1373,1121523315976364201),(1374,8560329705974331457736),(1377,8043613682685285965914),(1381,15906611372),(1382,544988887064903712),(1385,109407917170762),(1388,30239724142617),(1391,409860003831472150),(1392,136349643374625),(1393,119303521820704),(1395,1040455773166624934),(1399,8043465016612944609304),(1400,15033630753),(1402,53332488609824),(1403,64987511112390551941013536),(1404,129207784677578),(1413,129206643695786),(1415,1058472920455176334),(1421,1008926177123106846),(1426,1121523315976626377),(1429,972895730301067417),(1431,120960977551517),(1432,129207382007965),(1433,129207382007995),(1435,4026925088),(1436,123159932805150),(1437,12683960352),(1438,129206509420719),(1440,130306826453197),(1441,129207784669403),(1442,127008761258150),(1443,53332220174368),(1445,136355885252797),(1453,1058448728716075162),(1458,103366643802269),(1465,126454307012669),(1466,1121524412870746278),(1471,8486484114704213336096),(1474,85767141728284),(1478,1121530463204868153),(1482,66528171753532),(1483,64987068390544330132832306),(1484,1842027226665984034),(1487,13893156945),(1490,113261912383542),(1503,1058459725644292241),(1505,102816485294234),(1509,1058449279075868826),(1510,113813011087535),(1511,128655075172406),(1512,124807925784691),(1515,1040428282691272873),(1529,11878752288),(1537,129207784661194),(1548,79170139185167),(1549,113259361722383),(1553,60476293988366),(1554,123155772080189),(1555,981902378725728346),(1558,96768768688283),(1561,127001244287006),(1562,842273747780321437),(1568,7181393949),(1569,8375664084311025746090),(1570,58830382391356),(1571,1040455773099507878),(1575,101716571013289),(1578,9150566928848098377817),(1590,1053965464550211644),(1592,972895731106365592),(1594,113260167282749),(1601,119853277749278),(1606,11812593830),(1609,129208119345182),(1612,129204831051806),(1613,129200737411102),(1615,109412682432649),(1616,927841585306673206),(1620,927841582420713487),(1623,517963990765748250),(1624,53332421509152),(1625,3758481440),(1633,11812593819),(1634,62871780211568413543907354),(1635,1117019716348870822),(1636,126457662529583),(1638,1053967119656853683),(1642,8634098664021563957402),(1644,65893172265768714760347677),(1645,968375087236792473),(1650,124806650757288),(1654,111613048217770),(1655,1058449279075877039),(1657,53331615809565),(1661,7181402141),(1662,129207314825403),(1667,103366643761295),(1668,32989308600346),(1669,128658296397871),(1675,481917598943272974),(1676,486447588594638895),(1682,517946396499173398),(1686,963870386016215063),(1688,1008905284121591904),(1689,1035926881885814886),(1692,391843957598109727),(1696,32989040074777),(1698,32989308665882),(1714,128656685785135),(1717,62870562861605474578579596),(1718,126454038577185),(1723,644064778452729887),(1724,126458199982199),(1725,129207784661167),(1728,1058470169864003759),(1729,842269349196734606),(1730,824254950418817166),(1737,6863017558368784269427),(1744,1116992773615968284),(1745,8043744286519219970071),(1760,35968457975834282608156703),(1770,128656685768782),(1772,1117005969499996217),(1775,136354877857822),(1776,75263491412736369298186390),(1780,126455515504777),(1787,100063545024542),(1789,126456051982451),(1791,1117012566570098778),(1793,927843781712404495),(1794,1053968764628787306),(1796,1116994974384054330),(1797,1117010369157455950),(1799,1035927980054863896),(1802,927827291655610446),(1805,1035947775424913498),(1813,1058459723429658766),(1814,53332421500960),(1832,119310837670039),(1833,98410250362909),(1837,117655731068958),(1844,355810211233259542),(1846,1117010364996706320),(1847,128657893728352),(1854,1058472370632253615),(1856,981863890114289745),(1858,6862837367098715881504),(1862,680086977596620831),(1865,128658297176175),(1874,67707520536671003989885064),(1877,15772278959),(1879,1058472370632253585),(1882,6752314571529672384654),(1894,123616354679162591376637986),(1895,8671005662968670707854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563736 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98a113c2270649 0x1f4c3bd862d0536 0x13dc18b81b70fbe 0x132c13641b7842a) (w 0x886110879e84c7 0x936032835b0499 0xd0c003840b155d 0xfd402e83d90016)) (q (w 0x21ac05082270d9e 0x88427b877311d2 0x9b618b8215036e 0x886110829b0419) (w 0x784249823b04c5 0x1a9c10641e180ca 0x13dc11081e1000e 0x85418b826d01ee))) (q (q (w 0x368c69241e1836e 0x89c36b805d0016 0x1dec14d886b0142 0x6dc0f087910fbe) (w 0x103a0dbc317042a 0x1abc23184730696 0x190c26883bf0a4e 0x1e343cf85e90b82)) (q (w 0x31a0f0c7950e8e 0x8860db8215802e 0x444291847b0b99 0x8842d885af0142) (w 0x5c45480070816 0x9e42e74227836e 0x4444a585231586 0x402131c8a90326)))) (q (q (q (w 0xa2c6c9891104be 0x40402b83c28203 0x28410f803f0526 0x17a45ca84c704c6) (w 0x249c3e386f505ce 0x14243d987910fbe 0x5c09d812f044e 0x11ec4f1403f836e)) (q (w 0x22a40f0829d0b5e 0x40a080c017000e 0xfc06481010a12 0x230a01fc1b70a86) (w 0x16c42d580a10cee 0x234c3334101842a 0x1c3b181010192 0xfc0db80170286))) (q (q (w 0x78602d80748203 0x13601f804d0441 0x17a42e6842308b9 0x1b3c376807500ba) (w 0x1a469242218f3e 0x17466242278192 0x13ec050822707ea 0x2c45c2822101ee)) (q (w 0x4bc205804d0192 0x4ec09a813f000e 0xee40db80171152 0x1542026c101007e) (w 0x17405082218b62 0x249c3e386f500ea 0x4ec01f8101009a 0x6dc0978017000e))))) (q (q (q (q (w 0x13602482da807f 0x124058800b000d 0x59a080c30b15be 0x6de4ce80a100b2) (w 0x233c0f285db0569 0x89e0c9879f1332 0x28411380b5086d 0x1e4c46d83e10592)) (q (w 0x282113c78d0f3e 0xe144ce83c503d6 0x97e0b380a083d7 0x200c06a81ad000d) (w 0xf8456f809d03d6 0x7ae31f87c10fd6 0x9aa131cadf044d 0x1a72135c3e10592))) (q (q (w 0x27406a826b036e 0x180c003863f04c6 0x19fa0dbc22703d6 0xb84045823f08e6) (w 0x59c050821f0596 0x1404e80d50f7a 0x1d241858adf0092 0x7ac3018007036e)) (q (w 0x3822045c271044e 0x104430941b795be 0x1ae426484750d36 0x2b40548803070a) (w 0x1d5c3c481b704a2 0x382446388fd1106 0x11bc569846a8153 0xe145a38adf013a)))) (q (q (q (w 0x2b7c04e80d50f0a 0x221470480a90c0a 0x22e04588fd118e 0x2d1a054c52d0909) (w 0x1b540b340ad98aa 0x2bda056c0ad016a 0x266446781e50bb6 0x2840c980ad013a)) (q (w 0x1f0c6ff85870592 0x22c3d987df0fa6 0x2d1c00485a08117 0x1e4c1f085af059a) (w 0x2607a87950e8e 0x22b2056c0a90141 0x22c004889d03e2 0x542004c08b069e))) (q (q (w 0x1f2a0dbc03f0116 0x22743bb829d04ba 0xfc004808b036e 0xa4c18188748013) (w 0x22e32b8193011e 0xffc2ed84270579 0x266412d88cf03ca 0x380c2a4408f8326)) (q (w 0x23c0f2c0a1036f 0x1d1c46d808b013a 0xfc00480830f2a 0x27c3c6408b81ea) (w 0x20c14e808b011f 0x1712045c03f0012 0x1ecc2ae87910326 0x20c045874d0faa)))))) (q (q (q (q (q (w 0x6e2045c03f0012 0x274250815d0186 0xdb45438adf0e06 0x1c2a07ac8850f12) (w 0x3d430280d70cd6 0x153c6ff810d1c12 0x20c01c808b053a 0xcca004c03f0012)) (q (w 0x22e0508083973e 0x1e4c46d835b0522 0x1a07ac63f0f3e 0x209404e80d5012a) (w 0x192086c03f0fd6 0x180c00381eb85fe 0x2401f852d021a 0x12bc4248202821b))) (q (q (w 0x1c226863b0156 0x27402480050a82 0x1d5c3f588250d56 0x1600480f50fee) (w 0xcc01481190e2d 0x22cc4e282df05ca 0x1e04185843b0092 0x87c06785130cc2)) (q (w 0xa4416280a107ba 0x14301800700ca 0x1600480f5021a 0x32ca07acd770015) (w 0xa4424980a110ea 0x1404f88db00ca 0x1240cf40058012 0x87c04587d30016)))) (q (q (q (w 0x1f0c1ad82910142 0x143a687d50fbe 0x22b2002c0090c7e 0x8b4252400b8152) (w 0x22e002803f0016 0x2c086c9cb0539 0x160458005007e 0x1742a082db016d)) (q (w 0x22e54983728017 0xfbc06782690f11 0x2c05082c507ba 0x221403288fd0116) (w 0x382407a8dff01ee 0x140048dff110a 0x14b455680088117 0x23442c440cf807e))) (q (q (w 0x33c45641198efa 0x22c25240cf8116 0x2c419141f1819e 0xc2c56f8049013a) (w 0x9c4c042038f12 0x9c2c48632804f 0x702013c06508de 0xfa4055847f1d9a)) (q (w 0x2b3456f83a30992 0x1dfc3a287850c76 0xa6c46982a1054a 0x216408c422781ee) (w 0x80c0138007044e 0x33c04580050012 0x2ac0e0402783e2 0x1e143858adf05ca))))) (q (q (q (q (w 0xa943bf874501ae 0x46607b829b0542 0x40406b82c70e15 0x80c07a80070232) (w 0x2406781f1004e 0x18b40034027800a 0xe429687d303d6 0x9c3bd810d0fbe)) (q (w 0xfc00480050116 0x3ac1a58538800b 0x121435780a108a2 0x166c2bf85230a52) (w 0x16bc01c879b070a 0x150c3a3878d0ec6 0x1401f8017000e 0x81c0be80be8013))) (q (q (w 0x2842d7821f00ae 0x5c01c80a91182 0x34640c080a0804f 0x180c40183850b36) (w 0x22e00b80071c16 0x34240dd80591231 0x33e07b80df05ce 0xec05c898b05d5)) (q (w 0x24640b387f10062 0x164075c193042e 0x22c17180ce81eb 0x1401f8009004e) (w 0x27432f889e8117 0x1ef402b80c5040e 0x22c050821f081a 0x2407b80270f96)))) (q (q (q (w 0x8f2004c005007e 0xe43ed802781ea 0x1ecc3c88a9f0f8e 0x8dc00b812f0012) (w 0x2302004c005007e 0x221401f803902a2 0x191a045c005002e 0x3d63e580cf802e)) (q (w 0x2600280090116 0x5c18c820b1a89 0x2d142cb81b48117 0x40621c852d129e) (w 0x28410f808b113d 0x14b4054876301a6 0x140a1803f0072 0x2a602e80ea8117))) (q (q (w 0x2354075c2e31185 0x22c0028143002e 0x12448980a0821b 0x2b8440180750152) (w 0x4bc3018e6d11b6 0x22c09f8017000e 0x2401f8237021a 0x7843764119800a)) (q (w 0xb8c36e41818d9e 0x78437f41b5827e 0xd5c01480208383 0x12444d807507ae) (w 0x28410f81c11a2e 0x6040da80a907ea 0x4bc045810d0232 0x4fc01f8237002e))))))) (q (q (q (q (q (q (w 0x8600480050276 0xe1c69c817d0201 0x234c05881210092 0xe4578889501a6) (w 0x50c01f8237025e 0x1c01080c90012 0x3aa014c005002e 0x1d2045c017110a)) (q (w 0x84067410180ba 0x40437f40cf800a 0x33c2d583d301be 0x2401080290116) (w 0x1411b812f0276 0x14ec5984005807e 0xb32004c46b06b2 0x13dc345402181d2))) (q (q (w 0xfe08880a08053 0x16bc3a38795036d 0x33e6bd80a08117 0xed206fc0570031) (w 0xd44144894f131a 0x1e7a080c52d01aa 0x137c102410d813e 0x842614119898e)) (q (w 0x11aa010c78d0232 0x1fe41ac801d061e 0x46600286cb09be 0xc401589191159) (w 0x8408c81818986 0x14327810d0bfe 0x120a010c005073a 0x60400284df12fe)))) (q (q (q (w 0x1432780211152 0x1e7a010c005073a 0x187a014c7c10052 0x342411182250542) (w 0x1443bf884b01b2 0x744bf80ed0d0e 0x99400285791662 0xa432783650232)) (q (w 0x2c40a640d98042 0x3640038301041a 0x8632780210052 0x136c57c819509e9) (w 0x193c0808b430a5a 0xa6010852d000a 0x54206cc41906f1 0xa42968787110a))) (q (q (w 0xa413280050042 0x1a32010c0050002 0x23040a1801711aa 0xa600280010042) (w 0x4d400e84df1661 0x8601480050042 0x3ec26085f3050d 0x43623287ce8053)) (q (w 0x1a0208cc9730031 0x1ca0a6c2e7061e 0x16ac401418185f6 0x2844268918832b) (w 0x106c0e280491c06 0x4620dac9a10f1a 0x1a08cc7e10e9e 0x181411c41b78b8e))))) (q (q (q (q (w 0x840b141c1910a 0x1d5c088855c82c7 0x14cc2ff89030fee 0x843e58021053a) (w 0x13743fc82f883c3 0x106c4f381f189b6 0x80c04f88da8407 0xa7400281e10c9e)) (q (w 0x7620f0c0210f96 0x29740f442039c06 0x80c0ec811d00ae 0x147466341d98f96) (w 0x44405081d902fa 0x4460f080210a66 0x236c73680271005 0x4fc14e86031c16))) (q (q (w 0x8dc0978017000e 0x840f081110f96 0xcf2013c0050002 0x9c010811189ee) (w 0x132c250886883b3 0x94074842d013a 0x193c442823903e2 0xa7400281d9004e)) (q (w 0x1f8a0ecc0210f96 0x19cc429405d80ba 0x9c27b816283c3 0x1e7c22f879a82c7) (w 0xa6c35441e98042 0x58c05881e91a4a 0x14cc27b82fb000e 0x58e01081d9004e)))) (q (q (q (w 0x58c11c8bcf0c8d 0x7a60028021004e 0x78603281f103c1 0x129414e857b0329) (w 0x7a40f08885032b 0x193c010800502c6 0x9c07a81d9004e 0x1600280010042)) (q (w 0x2ac06e40278082 0x15dc3ea86548157 0x440840dd81ee 0x58e10e829c81eb) (w 0x206c0ecceab1021 0x9e0028027154e 0x6da0f0c0050cdd 0x2b320dbc09d0162))) (q (q (w 0x24141a041e99942 0x222414e42038f02 0x81e1498376840b 0x82e57a84c70a09) (w 0x18a106c09d11dd 0x1c409e4207840e 0x124c0ac80e101ca 0x1994069407181e2)) (q (w 0xa9c37a80b500e2 0x3dc3ef80630526 0x784173820705ce 0x14102800503f2) (w 0x13841ce866280e3 0x17742e440e18e46 0x9405a80e10cca 0x3a420d85c70d8a)))))) (q (q (q (q (q (w 0x9c00280ed03f2 0x3860f082e700e2 0x14bc2f383c10a09 0x351411a83510bc2) (w 0x3840fc82e70836 0x1c4013800503c2 0x9c0028204804f 0x1c60028145004f)) (q (w 0x2dfa070c2e70701 0x26fc1a040ed8b76 0x39f4050413d88c2 0x2840ec8aa682b3) (w 0x1c4013800501da 0x9140c6817a80e3 0x1c2076c28d051e 0x9e002802701ea))) (q (q (w 0x1d2038c01703f1 0x14dc38e8d6d1026 0x204409a813f025e 0x14038802683b3) (w 0x293c2d681d880e3 0x9c002814300e2 0x9e0a3819e800b 0x1ed43be860b02a1)) (q (w 0x23e1f0808e80e3 0x1e420a3c09f0f25 0x51c047809f1962 0x1e3411d8a2a811f) (w 0x766650858707c2 0x76465881030ef5 0x766047807180e2 0x1bc20f0c3e10f19)))) (q (q (q (w 0x309c0a841f99a82 0x1aac1dd8a54840b 0x161c0f082f301ee 0x42116ccb1044f) (w 0x3741b3836900aa 0x350414a82730b3e 0x10b441f82e705d2 0x88c2d084d709aa)) (q (w 0x18540a88b37044a 0xb9c3ea874d000a 0x18a008c4450f22 0x9443ed82e304ea) (w 0x1e44173877b0022 0x89c11687b3040a 0xb8a008c08f03b2 0x2b7c12887e7090e))) (q (q (w 0x443c987d30efa 0x1f62008c1d9011e 0x211c078408f8c82 0x78465840dd81d2) (w 0x167c1b1835e81e3 0x14f2102c26108d6 0x4404780111c5a 0x23c07080f0811f)) (q (w 0x1fc40c587b0844f 0x164099884a8317 0xb9c45886d703b6 0x1ecc06f80a10f22) (w 0x153202cc74d0faa 0x6242f181a30afa 0x11e433a8567068e 0x89406f857708e6))))) (q (q (q (q (w 0x3ce0798b370446 0x4ce02a834d09f9 0x2745a3846f0409 0x135409980f3085a) (w 0x111417385a109ae 0x1ecc3c882710c2a 0x1f643a687d50b0e 0x16600280590fb6)) (q (w 0x89c02c8e1b0539 0x81a02cc011011e 0x164069879305ce 0x1e42038c07100b3) (w 0x386070808f81e2 0x3843d988a502a1 0x1c602c801100e2 0x1c4070c92f0539))) (q (q (w 0x289a02cc01100b2 0x26e41ce8c8d0d3e 0x282038c193021a 0xaac03880f18a92) (w 0x1c63a38795000a 0x124701812d0141 0x1c602c878d00e2 0x3c4079c9410ac1)) (q (w 0x12fa078c7470f2a 0x4340188af5098e 0x64c2b089191236 0x3c40248e030142) (w 0x7843c680710a66 0x6d2038c0c700b2 0x22c04c40f18202 0x95a045c78d0a5a)))) (q (q (q (w 0x176c31388cf0566 0x9ba04cc0f30556 0x25fc6238cd50bee 0x2e4018818b05be) (w 0x246c2f586cf166e 0x12402781671232 0x22c3c681930132 0x79400281e101e2)) (q (w 0x1643ca874700e2 0x1c657c84c28063 0x22e02b821f0581 0x282018c09f0061) (w 0xe740f64099829a 0x27e2968abb1122 0x1e62078c0fb0be5 0xa7c03140f38c82))) (q (q (w 0x15bc0488b990dfa 0x2460148363092a 0x242080c2b11249 0x2bd459b871d098e) (w 0x3cc00282e70c3a 0x181c3a887ed00b2 0xc4c14e803107c2 0x18843c640918062)) (q (w 0x24601880910f76 0x13fc3f883711d49 0x2d43e483410ebe 0x1be431185c713ba) (w 0x83421840f38836 0x1b3c07980e9021b 0x106c1558049009e 0x143cc860d000e)))))))) (q (q (q (q (q (q (q (w 0x106c37c818a809f 0x16420d81c50882 0x3ad2079c0050122 0x267c2978351109a) (w 0x13042e389dd09e2 0x4b6024841b0c46 0x3a4086c41b0219 0x24400280f3025a)) (q (w 0x160a079c0590062 0x170c2884133835a 0x2d1a02ac0550a7e 0x135c02a8431089a) (w 0x1d44099805595ea 0x1c30683e10fda 0x244018804f01e6 0x1a027c29d00b2))) (q (q (w 0x3a342e340f38392 0x4ca0a0c0570282 0x504003805707c2 0x24402780a1053a) (w 0xcd42e3404f80b2 0x2820a0c12901d2 0x1e34074812d0d6e 0x3cc0028141021a)) (q (w 0xc4048804f0f76 0x13e0a3803180b2 0x1e4c02786210fc9 0x186c565404f8062) (w 0x24cc27189e709e2 0x2002048c41b133e 0x2442978e6f0b72 0x1a243c982e70c46)))) (q (q (q (w 0x2460a3879305ce 0xacc07689290c65 0x28409c86f70db2 0xc06f809d014a) (w 0x1f9404880070c1a 0x1f843da804f028e 0x129c00280310e9e 0x4c414e400380b2)) (q (w 0x24a42d440318a62 0x25943bb404f89c6 0x3a44e680088123 0xe4404884c303a6) (w 0x32840b686cd009e 0x2629987770292 0x2c940af853b0051 0x328404580a10012))) (q (q (w 0xc02c87770ee6 0xc40638103000a 0x2772004c00300b2 0x1a0c2fa82f9030e) (w 0x21a43af809d0aa6 0xc63c380298836 0x1bb44ee80a3030d 0x106c018849909f2)) (q (w 0x2b8c01440318472 0x154c2dc86828053 0xb9c20d88690ebe 0x13c24c81f8809f) (w 0xc401482e71baa 0x16411c87870a5a 0xa600280090006 0x1dcc3a2877f00a9))))) (q (q (q (q (w 0x1ddc65080070266 0xa400383d1053a 0x8e40c240298006 0x156418879e8063) (w 0x11a423584150c31 0x210c18586ec8117 0x1942a084990092 0x27405880a3000e)) (q (w 0x19424585be8123 0x2442c140a58a86 0x37e2d787b48123 0x1e32078c33701e1) (w 0x2cf405040f38b5e 0x4b655680a0821b 0x2843e58013023d 0x4ce00b81d08027))) (q (q (w 0x5f414082c30411 0x1c41c88341168a 0x184405880e9023a 0x1f42038c017000e) (w 0x4dc388839d01e2 0x1c409080c512e6 0x1c29680a10162 0xd0c4d64071802e)) (q (w 0x36403880c881e3 0x161c07880bc80e3 0x28407b889d01a6 0x34e553864a817b) (w 0x366003800103d1 0xa0413f82530119 0x4f2046c18300a6 0xd041aa8461071e)))) (q (q (q (w 0x10b4046858281e3 0xe2c1d58852811b 0x38b43ec411d93ee 0x4e646f824e826f) (w 0x2bd209eca8d0d91 0x326414e41419906 0x536658877a828f 0x282052c7790149)) (q (w 0x1a14050411f823e 0x57e0c680a082a3 0x2820b3c1db0141 0x84c050416d839e) (w 0x62e10b80a08313 0x2820c6c2190141 0x64c05041a383ae 0x6b60fd881a8327))) (q (q (w 0x2820dac20f0141 0x63c050405f80be 0x71611580a0831f 0x2820e4c2290141) (w 0x24fc05041cd839a 0x74e0fd8946839f 0x2820ebc9b10141 0x2efc05041db91f6)) (q (w 0x7963f480a083c3 0x2820f4cbd70141 0x313c05041f9985a 0x81e43280a0840b) (w 0x282104cc8d0141 0x22bc050420d9232 0x84e0fd8a96841f 0x28210bc1fb1ad5)))))) (q (q (q (q (q (w 0x121405042199886 0x8966c280a08447 0x282113cd830141 0x3aac0504229979a) (w 0x8b60fd8a6e8457 0x28211ec1fb1bd1 0xa5c050423f96ca 0x95e6c080a084a7)) (q (w 0x28212dcbcb0141 0x2d6c050425d9986 0x98e67780a084c3 0x282132c2670141) (w 0x1ec405042678546 0x9ae31380a084d3 0x282136c6710141 0x29f4050426f944e))) (q (q (w 0x1ae03580a084e7 0x282121c2430141 0x90405042758a56 0x33606680a08483) (w 0x28213cc7f10141 0x7ec141400f801e 0xa0e20980a08503 0x282143c1fb08b5)) (q (w 0xc34050406780ce 0xa2e0fd83d28513 0x2820a9c1530141 0x138c050428d8cd2) (w 0xa562b580a0851f 0x1c2119c2330141 0x404050407183f6 0x2f60fd80bc8203)))) (q (q (q (w 0x2820fdc91b0141 0x2c05040ed81da 0xa4614880a08017 0x28202ec05d0141) (w 0x5c00340a18152 0xa5e2d681328153 0x311a14fc97713c5 0xa5c03142a199ca)) (q (w 0x1cec35a872b05ce 0x192a031c00504e2 0x13340894145828a 0x4173819b02c6) (w 0x5143258a4f1022 0x266c26388e682c7 0x163c1a9859903ee 0x2a9434381bb01d2))) (q (q (w 0x14c43b1823b05ce 0x58e031864d02c6 0xb9c07a83810439 0x5143258a4f114e) (w 0x193403140f582c6 0x1edc082406381ea 0x1cd423b811481eb 0xd6c08641158e82)) (q (w 0x237c08a8006821b 0x43413880630042 0x8409c410d80c6 0x4360868063022b) (w 0x434031824d0229 0x414f8732821b 0xa744718007022b 0x18c01088df0e56))))) (q (q (q (q (w 0x454054410d821a 0x237c395829d11c6 0x43608680630042 0x15608685b100a9) (w 0x15417381fd113d 0x1e7a02ac10d0536 0x8446f80550c2e 0x47a02ac10d00c6)) (q (w 0x154649410d8a5a 0x292010c0630042 0x9c40ec80910092 0x37a02ac02100c6) (w 0x18c02a849900ca 0x8ec4d486f70042 0x300a02ac60b0f26 0x1caa048c17f0722))) (q (q (w 0xa3a08ac7930012 0x4e62d481030b62 0x4520a2c7630229 0x8ec08a41639356) (w 0x3ca0cdc60b0ba6 0x130c074819b0bf6 0xec400b89f7080a 0xa3c25489511682)) (q (w 0xe44048852300c6 0x41c0b140918272 0x42d889ab0136 0x24409c8391066e) (w 0x1ccc6d181048123 0x9ca04dc2710faa 0x23c3c941058b52 0x44a083c9ab011f)))) (q (q (q (w 0x41c06f851905ce 0x414048808f811e 0x26ac079814481bf 0x41406f8361020a) (w 0x416117879281bf 0x19445e842900a9 0x216404d405580c6 0x221c02a809b800e)) (q (w 0x784082838d0af2 0x78444a809101be 0xd8410a40df81be 0x24406f808f020f) (w 0x512048c60b0706 0x221a06fc78d0b7a 0x2bc395405580aa 0x1e4408281e10112))) (q (q (w 0x84031854304e2 0x152082c0010772 0x2243b581cb079a 0x84031835b014a) (w 0x17bc44340558002 0x4142bc80910136 0x156276800100aa 0x179c69285551719)) (q (w 0x22c2e7809d0412 0xe74291869f0b46 0xcb40438499019e 0x182c0b6810311c6) (w 0x182c17b83830476 0x18c010809100aa 0x2c42d780f4810f 0x1c08188e30af2))))))) (q (q (q (q (q (q (w 0x15430582f7010e 0x154047860b0706 0x182c0a1824e80ab 0x21e02a860b067e) (w 0x225414a81cb0361 0x13b402a809102da 0x156010864d010e 0x1d9a043c06302a2)) (q (w 0x15404385b1050e 0xa2043c27100c6 0x33a045c79301e6 0x23e03180550a5a) (w 0x23c0088adf0a11 0x30cc043808b04a2 0x4603180550af2 0xa414e8a1f0f69))) (q (q (w 0x30cc04380110b62 0x4603180550af2 0x21e02a810d00c5 0x46010864d0021) (w 0x10740ba833b02fd 0x41bc85070496 0x1c405e408f8a5a 0x1d8c4608251018a)) (q (w 0x16c429685791866 0x15400b808f010e 0x1934008827100c6 0x182c19740118042) (w 0x144bb40218022 0x24544d486ea80ab 0x14cc3e5860b0652 0x216400089ca80c7)))) (q (q (q (w 0x8448a8063000e 0x40c439823b0f96 0x193400240218022 0x1c62d588c280c7) (w 0x21e03880631229 0x8600880210206 0x1bb2047c0110949 0x126424584bb0182)) (q (w 0x3824045806506b6 0x23c47a8611000e 0xb3c044408b84e2 0x22c395409186b6) (w 0x9c40478e090c9a 0x22e00888730266 0x4ca047c49900c9 0x440ca409b80e2))) (q (q (w 0x3ac05ec00511be 0x306008800511be 0x138424e84190885 0x33e02e80c58bea) (w 0x1bfa069c01101a5 0x1f2c047807d80fa 0x7472985e081eb 0x1f8c06785f50832)) (q (w 0x112442540cf8396 0xa742d587cb019e 0x8404580c101a6 0x9c409140cf8022) (w 0x1f2081c5ab0022 0x3d40038103019e 0x304069829d0b56 0x16ac61980110116))))) (q (q (q (q (w 0x1f614e80d30042 0x3a0445e85630dad 0x11bc28883dd07d6 0x224032811d0016) (w 0x18fc06980210052 0x3041388611000e 0x221a067c08b00fa 0x184400380d30016)) (q (w 0x214a005c07d04e2 0x131c59c87870f1e 0x30cc005872f15ea 0x1c0698021019e) (w 0x2e138807d0c22 0x23c03ec90b0ded 0x1f2067c0c10116 0x1643c3804f0932))) (q (q (w 0x1c2858735019e 0x39bc0b482e30b56 0x84138800b0fce 0x2e06080110116) (w 0x2e00586b70115 0x26a010c0c50fc5 0x2f2005c00b0022 0x4cc005c00b0c9a)) (q (w 0x2e008800b010e 0x952008c5310259 0x1dcc3be877b099a 0x23c4197404f8016) (w 0x1d02045c01100fb 0x229c04dc73b0b0a 0x1ca2045c08b000a 0x22c002800b06de)))) (q (q (q (w 0x34000877a817b 0x1df427b800711a2 0x14cc01f82fb0efe 0x150c1dc800b017a) (w 0xa4c120400d8116 0x2374566837b108a 0x1d0439a8291000e 0x14045800d0e52)) (q (w 0x28cc657400d8016 0x8ac19740bd8816 0x1f64266863c8183 0x1e64173859b0002) (w 0x30470286070fca 0x8e476740c18456 0x13e00580c1009e 0x5e40988c450ef5))) (q (q (w 0x1df4027852f0f0a 0x13e005877305ce 0x1ca402781cb07c5 0x3a12027c00b0ee6) (w 0x3c13440c584f2 0x1e4c0628790819f 0x2244067821b1096 0x304115852f0002)) (q (w 0x1dea027c04f001a 0x403283b9015e 0x13c0a485430e52 0x13c1b780af8016) (w 0x1e424e80e68183 0x1e04159809700ee 0x5ac05c877102a6 0x97c106818b039a)))))) (q (q (q (q (q (w 0x64c2998ae70202 0x13c05780c100be 0x14ec3b44077801a 0x178411a86790e16) (w 0x1e619c85f50832 0x17204bc00b032d 0x1c04a877b00f2 0xb9c04b81cb0122)) (q (w 0x5443be877302f2 0x2c006804f00ee 0xb8a02ec00b0e52 0x1e63cd8791008a) (w 0x32c06880dd0859 0x221c35185d70d06 0x5ec13c80cd04a6 0x2e4159826b048a))) (q (q (w 0x7ec04e804b039a 0xa4412f820d0316 0x13c02e81930002 0x3602f800d00ee) (w 0x12e006801702b1 0xdfc05e8399153d 0x15d40e5852510c6 0x2a43048017112a)) (q (w 0x5ec14a800e809f 0x72c112804f1122 0x230c045852f112a 0x3243b1804b154e) (w 0x245a007c00b001a 0x5c09788950142 0x34007800b0192 0x2c3948063001b)))) (q (q (q (w 0x12e6ef8164801f 0x34027c64d000a 0x24c40e5818a80bb 0x1cac1738b370436) (w 0x1740078193000a 0x2802007c00d0c9a 0x1ccc01f80550816 0x14056800111ba)) (q (w 0x2a400b800d0c9a 0x174005800f0192 0x21c0028a76807f 0x3c00b800d0c9a) (w 0x16ec14e400d807e 0x146ef800d0e76 0x1d0464d8382801f 0x20a01fc005001a))) (q (q (w 0xfb4486405586b6 0x19402a87350972 0x1d041c188dd06b6 0x3401f873d0b6e) (w 0x32007c005001e 0x5c46e803f8706 0x1dca007c005001e 0x3400580c90d6e)) (q (w 0x18e0bb800c80bb 0x18c03bc6b70019 0x1e54024802680c7 0x8c4041c00d043e) (w 0x43c884cd0736 0x340d6872b0f26 0x494055408780ee 0x1e4400c812b00a6))))) (q (q (q (q (w 0x1d1c3ca872b0f26 0x292045c00d0772 0x22c2d880070106 0x15e4007800d0e56) (w 0x1dc00080870a86 0x2aec448867c8107 0x17404380830a5a 0x20e007864d001e)) (q (w 0x3aba043c64d001d 0xfa045c895002e 0xfe04180a90c12 0xfc2968abb04f5) (w 0x3c02e808b0002 0x3c3268083002e 0x176320873a807f 0xfa41f38259134d))) (q (q (w 0x166c041c4cd0b42 0x1e6c3c987910117 0x1dc00786150f2a 0x18e01f80630002) (w 0x24204ac6b70e55 0x1e4003822f00b6 0xfc00787930002 0x18e043807700c6)) (q (w 0x103203bce5b0705 0x1d8c0068a9f01ee 0x4031803f1186 0x1cf2006c00f0c9a) (w 0x1cac01f800102e6 0x36007864d001a 0x1ca43be8ba50011 0x1cea004c00d0016)))) (q (q (q (w 0xb9c4ba86070906 0x34007c1150006 0xe74119403f8012 0x26428f854701f6) (w 0x238c40881ff0a12 0x24080803f01e6 0xc201fc00d0c9e 0x1df45d280590052)) (q (w 0xa6006800b0e52 0x1cac4ba820b0a95 0xcc4649800d0e5e 0xa400680030e6a) (w 0x27c2844031807e 0x3cc471881103fe 0xfc014864f0062 0x1adc06f4031801a))) (q (q (w 0x25201fc00d0062 0x16c401f80290006 0x22018c00d0062 0x3401887cb001e) (w 0xc43e580028013 0xe0048029001a 0x146c2a581930315 0x131c59c821b0422)) (q (w 0x262457a8b370d92 0x1cbc39a8a7f05ce 0x3401880030e56 0x252004c0090052) (w 0x6c2001c0090006 0xa1405f400982ce 0xa007c52d013e 0x1404a4029809e))))))))) (q (q (q (q (q (q (q (q (w 0x64c5f982088063 0x1400587290e56 0xc32680310052 0x1400b8a768007) (w 0xc002800d11c6 0x8f411684a2800b 0xa402482768053 0xd24097817d047a)) (q (w 0x2a2014c0a90aea 0x204400180318332 0xfe002864d001a 0xc002864d1129) (w 0xa841378ccc809f 0x9ac6238295038a 0x5c00681930a8e 0x2bc4159804f007e))) (q (q (w 0x1400580030192 0xc006810680b3 0xd4c27488e680c7 0xf40ea83951bc2) (w 0x5ec0f6800f131a 0x27c29681911122 0x5c097800d017e 0x2bc448b80630566)) (q (w 0xc064804f007e 0x230a005c0050016 0x5c62387630de6 0x230c2cd8059001a) (w 0x36001803f0016 0x70c006817d0a1d 0x1643b1800b1186 0xe002864d0006)))) (q (q (q (w 0x112c0014005857e 0x360e380028017 0xa007caa70235 0x91c001403d83ca) (w 0x13e0ee8002807f 0xa02cc0ff0005 0x3e4001406381fa 0x21e16a800280f3)) (q (w 0xa04ac2d90005 0x924001409785ba 0x27e0d180028133 0xa050c2f50005) (w 0x1b7c00140a5839e 0x2b647b80028157 0xa057c6e90005 0x76c00140bd9666))) (q (q (w 0x3065588002817f 0xa062c7dd0005 0x1bc00140cb840e 0x3363fa800280df) (w 0xa067c5730005 0x33f400140d18b02 0x376676800281a7 0xa06fc8070005)) (q (w 0x20d400140e79052 0x3d6183800281e7 0xa07bc2190005 0x89c00140f9986a) (w 0x3f611f800281f7 0xa07fc93d0005 0x95c00141019286 0x41612d80028207))))) (q (q (q (q (w 0xa083c2610005 0x1dbc0014113888e 0x46e1318002822b 0x112091c9570005) (w 0x1eb40014045800a 0x4ae0d38002824b 0xa096c2650005 0x6f40014131883e)) (q (w 0x5160d980028273 0xa0a8c8990005 0x2dd400141539a0e 0x58e0ce800282b3) (w 0xa035c06b0005 0x90c00141659786 0x5b613a800282d3 0xa0b9c2d10005))) (q (q (w 0xa0c001417585ae 0x19e033800282ef 0xa0bcc6590005 0xa240014085810a) (w 0x5fe195800282fb 0x232001c06d0005 0x75c0bd4005800a 0x1be0b2806f00db)) (q (w 0x200a007c00d001d 0x35e4197408d92ce 0x5ec1b882b68317 0xd04050810b0ebe) (w 0x2dc484806109f2 0x2542e3802513ba 0xc4404980590836 0x3c006852f0f7e)))) (q (q (q (w 0x3e006818b013e 0xcba030c0630039 0x264096410b801a 0x34007807d025b) (w 0xac40af81388317 0x23fc679871c82bf 0x57c089810b0c0e 0x3c0c5809f0002)) (q (w 0x4b40068aa7095a 0x345538031001e 0x3e650814c801b 0x2343e087591005) (w 0x23600581f28063 0x2c04688c50be1 0x50c0bb400b801a 0x293c070400b8016))) (q (q (w 0x99c04b400b8016 0x72c07d80cf013e 0x2dcc59b40e182be 0x27c05280f90436) (w 0x3ee0e580fa81f3 0x34cc07d8a8d0db5 0x57c30387d901f2 0x14c408f8aa7053a)) (q (w 0x5c070889481f3 0x34005864f01f2 0x5ec156813881c3 0x3e60af81cd036a) (w 0x14c408f80e1022d 0x181c09b88fe81c3 0x384749800d053a 0x1152085c531023e)))))) (q (q (q (q (q (w 0x5c46081771156 0x42c25641179d26 0x47c0708e93022e 0x5e419340e18a62) (w 0x1912085c12b02ce 0x5e407482df129a 0x101404f810101be 0x34085852f0156)) (q (w 0x1512085c00b01c2 0x5e400e80e905be 0x2640b3810701be 0x4040a886c2822f) (w 0x2ac6988405039a 0x45c29787e7018a 0x57c006810b0fa6 0x2c32780e10256))) (q (q (w 0x58c03c80668157 0x3840558017122e 0x34005864f02be 0x136c20c84c08017) (w 0x1c2c1788b36801b 0x2d2c2ef406781ae 0x368c077814a8157 0x1c2c18129156a)) (q (w 0x6bc0d48188818b 0x10b4058806681c3 0x2ae055808681df 0x8da046c8890119) (w 0x1934046410b80f2 0x44095408d8016 0x264a008c08d0772 0x23404281010a62)))) (q (q (q (w 0x10b46ef408582ce 0x3dc076809d053a 0x193411b825d03de 0x2634298807901be) (w 0x59c046800b1022 0x4604280e90022 0x2160e281c9019d 0x2aa03ec01100f9)) (q (w 0x23403e80990e2a 0x4604f80110a5e 0x1f609480490319 0x2e005864d0021) (w 0xa72008c09f012d 0x2540f780a50026 0x3362046c03d013e 0x153c46386050382))) (q (q (w 0x74052808d11c2 0x25408681ef0142 0x27c01e806f02d2 0x265c06b408d8016) (w 0x7a410d864f0ad2 0x4401f808d02f6 0xf40378169012a 0x1312046c00b013e)) (q (w 0x714071814f1412 0x7a410280e104da 0x8dc050817b031e 0x254046812f002e) (w 0x4404f803d007e 0x2cc3bd40118016 0x1ca4046c7850eee 0x25dc5318704814b))))) (q (q (q (q (w 0x24542a840ab8e66 0x9b45e883da8167 0x33e081815301ba 0x7e40f7802b1c55) (w 0x37e02c801081bb 0x386216809d172d 0x1c042368493016d 0x1aec2d4833b0842)) (q (w 0x1f45e881f903de 0x263405580e90c9e 0xb7c008809f00f2 0x124062407d81be) (w 0x3143898008818b 0xb7c055807d0c9e 0x26008807901be 0x24ec07780e1000d))) (q (q (w 0x8d40658bd10c9e 0x46c04381530436 0x13dc04f80e90012 0x26008898d0a46) (w 0x1a9c3c28ab70ef5 0x1c03c801d0166 0x3a4005816d05f6 0x24299809f0022)) (q (w 0x26004811101be 0x742ce8059124d 0x4405480e900f2 0x77c0d840098012) (w 0x43400880e90b6a 0x1f6005809f0012 0xac4e280ef000d 0x193c2da80e90066)))) (q (q (q (w 0x434008807d0436 0x37fa03ec00b0012 0x7414e854f1882 0x434008807900b2) (w 0x2403e80130016 0x2600480110216 0x4bc14e858311c5 0x193c4a88acb0a42)) (q (w 0x274728802f017e 0x7bc672874301c6 0x2140938049012a 0x59c035826d0312) (w 0x14cc06581690bfe 0x2c00481930446 0x64c29980cb0056 0x4600580090446))) (q (q (w 0x4404c809f00d5 0x2600580090446 0x463be8af50eed 0xcf4305808d1bed) (w 0x6fc19480b6803b 0x1cd409e873280d7 0x2f3c353891480fb 0x27c06e80ce810b)) (q (w 0x2140634087807a 0x21c299806b000e 0xf4074800b00b2 0x32c5e8863880d7) (w 0x10b404e81290092 0x12ac6d1408581d2 0x3a458d842d010a 0x74326894d023e))))))) (q (q (q (q (q (q (w 0xf4035805900f2 0x72c036401d8012 0x1e4472406b81f6 0x76004801d007a) (w 0xeda01ec045184d 0x18d450484f912f6 0x1ec2b882050bae 0x28408a85a704a6)) (q (w 0x54011802f012a 0x25c02f864d0422 0x2c92022c00b00de 0xe4c23383410bb6) (w 0xd0203dc4f90016 0x1ec2ac83590e42 0x1ee005897b076e 0x68405380350b21))) (q (q (w 0x18bc31880e514fe 0xd7455e801f0c22 0x101426383370022 0x335406084c312f2) (w 0x1844008401f800e 0x2ec00f894d067a 0x7d40c4807b000e 0x58417e85ed02de)) (q (w 0xbc0118015008a 0x24326805f0422 0x1bc04a8097021a 0x4600e800b013e) (w 0x3f200ac02b00d9 0xac048401f8142 0x10c40be881e8047 0x18a43158a8f014e)))) (q (q (q (w 0x254c2ac8c9f068a 0xcc4e3807d0452 0x584011826d00b2 0x1ac00a816f003e) (w 0x2c00e80090c9a 0x7e04f801101d2 0x1640a885a10d39 0x540fc81c90882)) (q (w 0x2c08680090c9a 0x7c009809f0022 0x1c41e84011803a 0x193400880a90192) (w 0x2c00e810d0012 0x4e01e80068023 0x56008809f02c9 0x2b40a882df0c89))) (q (q (w 0x101401f864d00b2 0x4400a80f501d2 0x2c00e810d0012 0x41406885ec8023) (w 0x5641074015820e 0x57c0c480150a66 0xab414680f90202 0x2c00481930272)) (q (w 0xab4146802b0022 0x440c980090272 0x37ec28180098016 0x4604882fa8017) (w 0x2200ac20104fd 0x13c2c9401d8706 0x884003401f873a 0xae73480088047))))) (q (q (q (q (w 0x62017c4ed0011 0x32a4004877f0e8a 0xce01787290012 0x240a480650045) (w 0x2e017800b0066 0x7c04a81f51595 0x7e05e8059009e 0x8e15881910271)) (q (w 0xbe02b85fd1cd1 0xce2d882d3043e 0xba001c5310005 0x492017c21f0b62) (w 0x31d417782a90376 0x9c42418cb305da 0x1edc01185430b62 0xbc004821f0e92))) (q (q (w 0x14f201ac0090016 0x16c40058035005e 0x2400580330012 0xd619a83048067) (w 0x44c65981bb0551 0x2ce417682ef0e0a 0x8c57a875b062a 0x1cd450182c90e82)) (q (w 0x1cdc39285b104e2 0xcc005821f0e5e 0xaec32685430012 0x17400480330b62) (w 0x8e00485b10066 0x224486802d1615 0xb6011835b0122 0xa7430480070006)))) (q (q (q (w 0x2410f80348007 0x124048891e8067 0x2c011829d0066 0x254267816a806b) (w 0x194c16f8b7300f2 0x381432687e5099a 0x181c00087d90006 0xe14e80350046)) (q (w 0xe00185b10011 0x1ca005c0330015 0xc0058049161e 0x14cc0c0400b8046) (w 0x10400180230016 0xe00485b10006 0x9343a080550e69 0xc2d88023005a))) (q (q (w 0xc00480770012 0x1cec2dd86408017 0x2e00180090016 0x44248805b00f9) (w 0xc03281eb0002 0x46011800b0a66 0x16dc00885510e61 0x2c00480030e7a)) (q (w 0x2c39e85b700ba 0x16c410a80090006 0x136467d40038012 0x4605b80d48017) (w 0x22011ccb30011 0xb6001812b005e 0xbe37882990eed 0x324c0048cb30056)))))) (q (q (q (q (q (w 0x2bc40018011014e 0x1b8c21c81b88023 0x53c03184df02e6 0xe4296812f046e) (w 0x2604011802b8006 0x8a008c0110c9a 0x328403f403395e2 0xa746e0892f0f06)) (q (w 0x2410f8cc900ae 0xa64394402f805e 0x44019802f0dca 0x1c2c328877a805f) (w 0x13cc69680d70472 0xce00180091cd2 0x1eec2f884f30009 0x2400180330eee))) (q (q (w 0x33240a38011005e 0x35b2002c0110012 0x35e432689810b4a 0x1400b80c9014e) (w 0x160048011005e 0x14b407f804f06a5 0x2cec07f40118006 0x240018af1005f)) (q (w 0x8a01ac0050067 0x1401a802d0612 0x16f402b8c22807b 0x5e40dd80090256) (w 0x11f4312403f8006 0x2b846b6803f147e 0x2a411b864d10f6 0x4401a803d002e)))) (q (q (q (w 0x160a002c003000a 0x1dea01ac6111952 0x1df411c8ca10802 0x15c0018a1f0f0a) (w 0x2201ec33d0012 0x106578803f95b2 0x1401e87770de2 0xd419e403d95e2)) (q (w 0x1401e8007014e 0x1ca201ecaf10012 0xf601e86e50082 0x10611c80d70149) (w 0x24002800315b2 0xcf201ec03d02b6 0x1c0538035000a 0x32201ac009007a))) (q (q (w 0x116054803d87a2 0x240028d65006a 0x1ca401f86e4806b 0x359401a87290266) (w 0x2201ac009000a 0xd202ac003005e 0x5c01740338066 0xbe01a80030012)) (q (w 0x16e00180b90289 0xc09580510011 0x1bfc22886f480a3 0x2a409d813500c2) (w 0xc095800900a2 0xd4017805b01d2 0x19340194035800a 0x3594017803514ee))))) (q (q (q (q (w 0x34a002c009000a 0xc0bf402f8836 0xd61e8877c8067 0x14600181f10049) (w 0xee409589810045 0x1bda02dc003000a 0x47422b84eb15de 0x24402480030112)) (q (w 0x4ac22c806508de 0x22408e84570772 0x176032846f0006 0x1743728ad90e51) (w 0x141dc812b0012 0x4002405d8006 0x18606b89ea80bf 0x17c035c0130039))) (q (q (w 0x141dc812b00ba 0x105c638405d8006 0x1b61c384f90406 0x13ac3a980490db6) (w 0x4ac70780090c1e 0x1b2037c0030772 0x1d4c2c186cd0092 0xc1dc812b0012)) (q (w 0x1240368a1a80e3 0xc1dc812b0012 0x74037807080db 0x1dfc036819e80df) (w 0xa7470780a30e8a 0x141dc812b00de 0x1740d68003043e 0x32641c1406d8012)))) (q (q (q (w 0x141dc812b00da 0x72036c0090006 0x20c3be406f9af2 0x2410f800300ce) (w 0x229401f877f0b36 0x4ac19786971c1e 0x1b400180050772 0x141dc812b00de)) (q (w 0x17c02e86150006 0x16dc323403f80b6 0x5c004802b0dfe 0xee40958af10c9a) (w 0xfc09d8003000a 0xac0aa8d6c8057 0x260406480a90012 0x4ac01f8af10c9a))) (q (q (w 0xae00180050772 0x221401582810539 0xfc00b8af10c9a 0x141dc812b0012) (w 0xc01740058006 0x8c7348dd88057 0x287c2f840238012 0x3c00481ad053a)) (q (w 0x3e58d80090232 0xbe00480330a05 0xe6c1f98187006d 0xde2c18049009e) (w 0x30c13e8a8d07bd 0x22940078037013a 0x140178d79125e 0x51c0198003003e)))))))) (q (q (q (q (q (q (w 0x3e0048033035a 0xbf2011c0b10045 0x13c0b8816f02f2 0x2415980ff0426) (w 0x440018099000a 0xee40168b1a805f 0x7c001800f0256 0x8c00fc64d001f)) (q (w 0xac003800100c2 0x22000c00f0012 0x401c8023834a 0x600f800f0006) (w 0x240008281028d 0xb404d40018006 0x4ac2de8011005e 0x600180090002))) (q (q (w 0xcc2ba85bb0089 0x5e2007c0090002 0x3a008c003009e 0x411b80110c9a) (w 0x140429b401f8006 0x157c38488b51832 0x6ac1ba836b07ba 0x3427383970682)) (q (w 0x137c0318321165e 0x3c054812f0012 0x411b80050022 0x3a40ba400d8006) (w 0x15c10f8121063e 0x2c43ff87bb0536 0x3401c80090152 0x44064800f003e)))) (q (q (q (w 0xae0008003046e 0x60c054805703c5 0xce2b28108805f 0xac0c1802f0f82) (w 0x7c00680090516 0x8dc00880c9001e 0x1b6a015c0010006 0xc01c80171d5e)) (q (w 0x21c403a402f827e 0x60c69c8069063a 0x24006802b005e 0x4400780a90192) (w 0xc0008237025e 0xca006c01f000a 0x324c39d87410306 0x32400f800d0502))) (q (q (w 0x2400082370022 0xc6c01240018006 0x22006c0630006 0x3854329400f885e) (w 0x3c008c7bd18ea 0x14001808f0836 0x74c0e8800903a6 0x23c3da400f8012)) (q (w 0x87c01a8a05000e 0x74c007801f8706 0x1d52007c0050012 0x34003800903a6) (w 0xe9c278400f801e 0x24c20d89e70182 0x342c29781850006 0x18da015c00f0012))))) (q (q (q (q (w 0x131c0788e691baa 0x200401289dd0bce 0x24c00480050836 0xe0a012c0030a5e) (w 0x18c0db80251af2 0x3c00180090056 0x8450d400f8002 0x1400180090092)) (q (w 0x39a43bb85830043 0x96004800b0e16 0x20fc6508021004d 0x2c3858025089a) (w 0x16dc3bf821f053a 0x8e400380090f0a 0x8e42db81850006 0x24007877d0f0a))) (q (q (w 0x42007c0010006 0x23c10f8383140a 0x36a008c009000a 0x74c00880138026) (w 0x31b2008c0010012 0x3c4a68011184a 0xb7c4af40118002 0x1ef454686530da6)) (q (w 0x281408780790f66 0x23c00d821f053a 0x240e98003000a 0x400481d30026) (w 0x240e98011003e 0x460078001000a 0x85c04081e70085 0x160c216804901d2)))) (q (q (q (w 0x11c00281570012 0x3c43c082df126e 0x13342f8871d0ca6 0x25ac502860f0016) (w 0x7434b892f114a 0xc0028721043e 0x44035852f0012 0x160a008c001001e)) (q (w 0xc0454013926e 0x1e143bd877f0c2a 0x400780110efa 0x340a0872e801f) (w 0x2c4648705011e 0x1cf439a800505c6 0x2982005c001001e 0x1ca4005873b0c1e))) (q (q (w 0xc004800f0502 0x231c02680128017 0xa744428a1f043e 0x240e9800b000a) (w 0x8e406c400d8002 0x2c3c4877d0006 0x21bc203400f801a 0x234400c804900a6)) (q (w 0xf9c5328007110a 0xccc1ee8ca107d2 0x1df43c4800f0ef6 0x2c00687450efe) (w 0x1e000800903a6 0x1f046ec8015132d 0x8a006ce690b06 0x16d2003c00b000e)))))) (q (q (q (q (w 0x2c003800f8002 0x4075400780aa 0x1c05480c90c22 0x4c415780f28017) (w 0x39a008c0050006 0x1415780110052 0x24005803b0256 0x225400182370002)) (q (w 0x45407f4015800e 0xc0058007046e 0x2e3268007802a 0x142009c21f0025) (w 0x221400e401580b2 0x560058007002a 0xc004800d0081 0x1002006c0070002))) (q (q (w 0x153c6ff88c700ae 0x157c061809d001a 0x240ae852107ba 0x19400d800b0002) (w 0x5400380050926 0x415c400d8006 0x1424980650012 0x4c06b4019800e)) (q (w 0x37fc4638a291b42 0x3460d80190a9e 0x14004849300ca 0x5400580070002) (w 0x240e9800b0c8e 0x2c011400d8002 0x1934007400b801a 0xf2005c0070016)))) (q (q (q (w 0x2c054800103a6 0x36016800b8012 0x3e03181150245 0x3c00e86030061) (w 0x8dc0bc80110376 0x16f41dc800d0152 0x2400080070c9a 0x6001800b0256)) (q (w 0x3400b887b0039 0x6003864d0002 0x2cac05785590199 0x1424980b519b6) (w 0xe32680030132 0x193400188dd0039 0x12c00080070016 0x3864d0002))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h56 h61 h62 h69 h79 h95 h96 h120 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2563736 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4159,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1135,(R Z2062 u120 120),(R u63 Z3023 63)⟩,⟨Z403,(R Z1367 u155 155),Z2241,Z3582⟩,⟨(R (R Z667 u73 73) u79 79),(R u63 (R u32 Z1560 32) 63),(R u63 Z2399 63),Z3937⟩,⟨Z924,Z1854,(R (R Z2722 u61 61) u181 181),Z4043⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u56 Z1192 56),(R (R Z2115 u73 73) u97 97),(R (R Z3093 u64 64) u188 188)⟩,⟨Z517,(R u32 Z1407 32),Z2268,Z3729⟩,⟨Z731,(R (R (R u32 Z1629 32) u64 64) u160 160),(R Z2483 u111 111),Z3958⟩,⟨(R u18 Z973 18),Z1905,(R u62 (R u56 Z2768 56) 62),Z4079⟩⟩,⟨⟨(R u69 Z281 69),Z1260,(R u98 Z2163 98),(R u63 Z3242 63)⟩,⟨Z574,Z1455,(R (R Z2325 u111 111) u125 125),Z3866⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),(R Z3979 u79 79)⟩,⟨Z1032,Z1973,(R u56 Z2869 56),Z4112⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R u82 Z1323 82),Z2200,Z3357⟩,⟨Z614,(R u32 Z1501 32),Z2362,Z3916⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z1796 u67 67) u97 97),(R (R Z2646 u119 119) u123 123),Z4023⟩,⟨Z1076,(R u56 Z2019 56),(R (R Z2961 u123 123) u125 125),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1155 u151 151),Z2070,(R u63 Z3030 63)⟩,⟨(R u1 Z417 1),Z1381,Z2250,Z3635⟩,⟨Z707,(R u63 Z1568 63),Z2435,Z3943⟩,⟨Z938,(R Z1877 u5 5),Z2733,Z4048⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1211,(R u34 Z2122 34),(R u128 Z3109 128)⟩,⟨Z524,Z1418,Z2281,Z3765⟩,⟨(R Z748 u143 143),(R u34 (R u1 Z1666 1) 34),Z2512,(R Z3964 u79 79)⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R (R Z2805 u120 120) u126 126),Z4091⟩⟩,⟨⟨Z300,Z1274,Z2174,(R u63 Z3246 63)⟩,⟨Z594,(R (R Z1471 u61 61) u157 157),Z2330,(R Z3897 u79 79)⟩,⟨Z790,Z1763,(R Z2615 u179 179),Z3993⟩,⟨(R Z1048 u5 5),(R Z1984 u167 167),Z2914,Z4117⟩⟩,⟨⟨Z380,(R u82 Z1331 82),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z618,(R u62 Z1507 62),(R Z2376 u126 126),Z3922⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),(R u56 Z2654 56),Z4027⟩,⟨(R u82 Z1107 82),(R u56 Z2028 56),(R u62 Z2966 62),Z4138⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z1176 u95 95),Z2088,(R u63 Z3037 63)⟩,⟨Z463,(R (R Z1393 u95 95) u123 123),Z2255,Z3642⟩,⟨Z718,(R u63 Z1573 63),(R (R Z2460 u64 64) u176 176),Z3949⟩,⟨Z952,Z1886,(R Z2749 u119 119),Z4055⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1233 u96 96) u120 120),(R u98 Z2148 98),(R u128 Z3115 128)⟩,⟨Z531,Z1429,(R (R Z2297 u61 61) u173 173),Z3774⟩,⟨Z778,(R u34 Z1719 34),(R (R Z2538 u81 81) u97 97),(R Z3970 u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R u63 (R u56 Z2815 56) 63),Z4103⟩⟩,⟨⟨Z310,Z1288,Z2185,Z3317⟩,⟨Z598,Z1490,(R u62 Z2337 62),Z3904⟩,⟨Z795,Z1769,(R Z2620 u179 179),Z4005⟩,⟨(R u69 Z1057 69),Z1997,(R (R Z2935 u61 61) u185 185),Z4122⟩⟩,⟨⟨Z386,Z1341,Z2224,Z3496⟩,⟨Z628,(R u62 (R u32 Z1516 32) 62),(R Z2381 u126 126),Z3928⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2682,Z4032⟩,⟨(R u82 Z1115 82),Z2042,(R u62 Z2978 62),Z4144⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1181 u95 95) u119 119),Z2096,Z3075⟩,⟨(R (R Z509 u66 66) u73 73),(R u32 Z1400 32),Z2259,Z3670⟩,⟨Z722,(R u32 Z1618 32),(R u128 Z2477 128),Z3953⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1893 69),Z2753,Z4059⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1247,(R u98 Z2157 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R Z1441 u96 96),Z2307,Z3850⟩,⟨Z782,(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),(R Z3974 u79 79)⟩,⟨Z1021,Z1958,(R u63 Z2823 63),Z4107⟩⟩,⟨⟨(R u69 Z329 69),(R u18 Z1306 18),(R Z2193 u171 171),Z3327⟩,⟨Z607,(R (R Z1497 u95 95) u125 125),(R u62 Z2345 62),Z3909⟩,⟨Z816,Z1780,Z2636,Z4017⟩,⟨Z1064,(R (R Z2009 u111 111) u119 119),Z2948,Z4127⟩⟩,⟨⟨Z399,(R Z1362 u155 155),Z2230,Z3521⟩,⟨(R u69 Z652 69),(R (R Z1549 u96 96) u126 126),(R u63 Z2392 63),Z3932⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),Z2700,Z4039⟩,⟨Z1126,Z2055,Z3001,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1151 u151 151),(R Z2063 u120 120),(R u63 Z3024 63)⟩,⟨Z404,Z1369,Z2242,Z3613⟩,⟨Z680,(R u63 (R u32 Z1562 32) 63),(R u63 Z2401 63),Z3938⟩,⟨Z935,Z1855,(R (R Z2724 u61 61) u181 181),Z4044⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),(R u56 (R u32 Z1197 32) 56),(R (R Z2116 u73 73) u97 97),(R (R Z3094 u64 64) u188 188)⟩,⟨Z518,(R u32 Z1411 32),Z2269,Z3732⟩,⟨Z733,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2488,Z3959⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z2789,Z4081⟩⟩,⟨⟨(R u69 Z282 69),Z1262,Z2166,(R u63 Z3243 63)⟩,⟨Z575,Z1464,(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨(R u32 Z787 32),Z1746,Z2594,Z3981⟩,⟨Z1038,(R Z1979 u167 167),(R u56 Z2872 56),Z4114⟩⟩,⟨⟨Z353,(R u82 Z1325 82),Z2205,Z3359⟩,⟨Z615,(R u32 Z1502 32),Z2364,Z3918⟩,⟨(R (R Z828 u79 79) u96 96),Z1799,Z2647,Z4024⟩,⟨(R u18 Z1077 18),Z2020,(R Z2962 u123 123),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1156,Z2076,(R u63 Z3031 63)⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),Z2252,Z3637⟩,⟨Z713,(R u63 Z1569 63),(R (R Z2456 u64 64) u176 176),Z3944⟩,⟨Z941,Z1880,Z2736,Z4051⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1214,(R u34 Z2128 34),(R u128 Z3110 128)⟩,⟨Z525,Z1423,Z2283,Z3767⟩,⟨(R Z749 u143 143),(R u34 (R u1 Z1668 1) 34),Z2513,(R Z3965 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R u63 (R u56 Z2808 56) 63),Z4093⟩⟩,⟨⟨Z305,(R (R Z1282 u73 73) u81 81),Z2175,(R (R (R u63 (R Z3247 u61 61) 63) u64 64) u191 191)⟩,⟨Z595,(R (R Z1473 u61 61) u157 157),Z2331,Z3900⟩,⟨(R u32 Z791 32),Z1764,(R Z2616 u179 179),Z3995⟩,⟨Z1051,Z1985,Z2927,Z4118⟩⟩,⟨⟨Z383,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z619,(R u62 Z1510 62),(R Z2378 u126 126),Z3923⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R u56 Z2664 56),Z4028⟩,⟨(R u82 Z1108 82),(R u56 Z2031 56),(R u62 Z2971 62),Z4139⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z1177 u95 95) u119 119),Z2089,Z3042⟩,⟨Z497,Z1394,Z2256,Z3651⟩,⟨Z719,(R u32 Z1607 32),Z2472,Z3950⟩,⟨Z961,(R u69 Z1887 69),(R (R Z2750 u119 119) u125 125),Z4056⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1234 u96 96) u120 120),(R u98 Z2151 98),Z3117⟩,⟨Z536,Z1430,(R (R Z2299 u61 61) u173 173),Z3823⟩,⟨Z779,(R u34 Z1720 34),(R (R Z2539 u81 81) u97 97),(R Z3971 u79 79)⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),(R u63 Z2817 63),Z4104⟩⟩,⟨⟨Z317,(R u18 Z1290 18),Z2186,Z3318⟩,⟨Z599,(R Z1494 u95 95),(R u62 Z2339 62),Z3906⟩,⟨(R u32 Z796 32),Z1770,Z2623,Z4007⟩,⟨Z1058,(R (R Z2005 u111 111) u119 119),(R (R Z2938 u61 61) u185 185),Z4124⟩⟩,⟨⟨Z387,Z1350,Z2226,Z3498⟩,⟨Z630,Z1532,(R u63 Z2385 63),Z3929⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),Z2693,Z4034⟩,⟨(R u82 Z1119 82),Z2044,Z2989,Z4147⟩⟩⟩,⟨⟨⟨Z187,Z1182,Z2102,Z3081⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1401 32),Z2262,Z3706⟩,⟨Z723,(R u32 Z1620 32),(R u128 Z2478 128),Z3954⟩,⟨(R (R Z969 u67 67) u81 81),(R u69 Z1894 69),(R u62 (R u56 Z2755 56) 62),Z4060⟩⟩,⟨⟨(R u69 Z275 69),Z1248,(R u98 Z2158 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R Z1442 u96 96),Z2309,Z3852⟩,⟨(R u32 Z783 32),(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),(R Z3975 u79 79)⟩,⟨Z1023,Z1962,(R u63 Z2824 63),Z4108⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1316 82),(R Z2195 u171 171),Z3328⟩,⟨Z611,(R Z1498 u125 125),Z2356,Z3912⟩,⟨Z818,Z1789,(R (R Z2641 u119 119) u123 123),Z4018⟩,⟨(R u69 Z1065 69),(R (R Z2010 u111 111) u119 119),Z2958,Z4128⟩⟩,⟨⟨Z400,(R Z1363 u155 155),Z2231,Z3525⟩,⟨(R u69 Z653 69),(R (R Z1550 u96 96) u126 126),(R u63 Z2394 63),Z3933⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1841 98),Z2712,Z4040⟩,⟨Z1129,(R Z2058 u120 120),(R Z3016 u126 126),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4165,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1153 u151 151),Z2064,(R u63 Z3025 63)⟩,⟨Z405,Z1370,Z2245,Z3632⟩,⟨Z681,(R u63 (R u32 Z1563 32) 63),(R u63 Z2402 63),(R Z3940 u79 79)⟩,⟨Z936,Z1866,(R (R Z2726 u61 61) u181 181),Z4045⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R u56 (R u32 Z1200 32) 56),Z2117,(R (R Z3096 u64 64) u188 188)⟩,⟨Z519,(R u32 Z1412 32),Z2275,Z3750⟩,⟨Z735,(R (R (R u32 Z1631 32) u64 64) u160 160),Z2499,(R Z3961 u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R (R Z2800 u120 120) u126 126),Z4083⟩⟩,⟨⟨Z287,Z1265,Z2170,(R u63 Z3244 63)⟩,⟨(R Z587 u140 140),(R (R Z1469 u61 61) u157 157),(R (R Z2328 u111 111) u125 125),Z3895⟩,⟨Z788,Z1751,Z2609,Z3983⟩,⟨(R Z1044 u5 5),(R Z1982 u167 167),(R u56 Z2875 56),Z4115⟩⟩,⟨⟨(R Z377 u136 136),(R u82 Z1328 82),Z2211,Z3375⟩,⟨Z616,(R u32 Z1503 32),Z2368,(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R u56 Z2652 56),Z4025⟩,⟨(R u18 Z1081 18),(R u56 Z2021 56),(R (R Z2964 u123 123) u125 125),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1161,Z2077,(R u63 Z3035 63)⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2253,Z3639⟩,⟨Z716,(R u63 Z1571 63),(R (R Z2458 u64 64) u176 176),Z3945⟩,⟨Z948,Z1881,(R (R Z2747 u119 119) u125 125),Z4053⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1230 u96 96) u120 120),(R u34 Z2131 34),Z3113⟩,⟨Z529,Z1424,Z2285,Z3769⟩,⟨(R Z750 u143 143),(R u34 (R u1 Z1669 1) 34),Z2525,(R Z3967 u79 79)⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R u63 (R u56 Z2811 56) 63),Z4097⟩⟩,⟨⟨Z308,(R (R Z1285 u73 73) u81 81),Z2180,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z596,Z1478,(R u62 Z2332 62),Z3901⟩,⟨(R u32 Z793 32),Z1765,(R Z2617 u179 179),Z3997⟩,⟨(R u69 Z1052 69),Z1988,(R (R Z2933 u61 61) u185 185),Z4119⟩⟩,⟨⟨Z384,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z621,(R u62 (R u32 Z1513 32) 62),(R Z2379 u126 126),Z3924⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R u56 Z2665 56),Z4029⟩,⟨(R u82 Z1109 82),Z2039,(R u62 Z2972 62),Z4141⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z1179 u95 95) u119 119),Z2091,Z3071⟩,⟨Z498,(R u32 Z1395 32),Z2257,Z3665⟩,⟨Z720,(R u32 Z1614 32),(R u128 Z2473 128),Z3951⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1888 69),(R Z2751 u125 125),Z4057⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1235,(R u98 Z2152 98),(R Z3121 u123 123)⟩,⟨Z548,Z1436,(R (R Z2300 u61 61) u173 173),Z3848⟩,⟨(R u32 Z780 32),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),(R Z3972 u79 79)⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R u63 Z2820 63),Z4105⟩⟩,⟨⟨Z318,(R u18 Z1299 18),(R Z2191 u171 171),Z3319⟩,⟨Z600,(R (R Z1495 u95 95) u125 125),(R u62 Z2341 62),Z3907⟩,⟨(R u32 Z797 32),Z1777,Z2624,Z4011⟩,⟨(R u69 Z1059 69),(R Z2006 u111 111),Z2946,Z4125⟩⟩,⟨⟨Z392,Z1351,Z2228,Z3505⟩,⟨Z631,Z1534,(R u63 Z2388 63),Z3930⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R Z2696 u120 120),Z4036⟩,⟨(R u82 Z1120 82),Z2046,Z2994,Z4148⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u32 Z1190 32),(R (R Z2112 u73 73) u97 97),Z3087⟩,⟨Z512,Z1404,Z2265,Z3725⟩,⟨Z726,(R u32 Z1623 32),(R u128 Z2480 128),Z3955⟩,⟨Z970,(R u69 Z1898 69),(R u56 Z2756 56),Z4062⟩⟩,⟨⟨(R u69 Z276 69),Z1254,(R u98 Z2160 98),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z565,(R Z1446 u96 96),(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨Z784,(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),(R Z3976 u79 79)⟩,⟨Z1025,Z1968,(R u63 Z2826 63),Z4109⟩⟩,⟨⟨Z336,(R u82 Z1319 82),(R Z2196 u171 171),Z3352⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),Z2357,Z3913⟩,⟨Z821,(R (R Z1794 u67 67) u97 97),(R (R Z2642 u119 119) u123 123),Z4020⟩,⟨(R u69 Z1069 69),Z2011,(R (R Z2959 u123 123) u125 125),Z4130⟩⟩,⟨⟨Z401,(R Z1364 u155 155),Z2233,Z3553⟩,⟨Z654,(R (R Z1552 u96 96) u126 126),(R u63 Z2396 63),Z3934⟩,⟨Z917,Z1850,Z2719,Z4041⟩,⟨Z1130,(R Z2060 u120 120),(R Z3017 u126 126),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1154 u151 151),Z2065,(R u63 Z3029 63)⟩,⟨(R u1 Z411 1),Z1375,Z2247,Z3633⟩,⟨Z703,(R u63 Z1566 63),Z2404,Z3941⟩,⟨Z937,(R Z1875 u5 5),Z2732,Z4047⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R u56 (R u32 Z1202 32) 56),(R u34 Z2119 34),(R u128 Z3108 128)⟩,⟨Z522,(R u32 Z1413 32),Z2276,Z3756⟩,⟨(R Z747 u143 143),(R u34 (R u1 Z1663 1) 34),Z2511,(R Z3963 u79 79)⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R (R Z2801 u120 120) u126 126),Z4085⟩⟩,⟨⟨Z288,Z1268,Z2173,(R u63 Z3245 63)⟩,⟨Z593,(R (R Z1470 u61 61) u157 157),Z2329,Z3896⟩,⟨(R u32 Z789 32),Z1752,Z2614,Z3985⟩,⟨(R Z1046 u5 5),(R Z1983 u167 167),Z2912,Z4116⟩⟩,⟨⟨(R Z378 u136 136),(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3422⟩,⟨Z617,(R u62 (R u32 Z1504 32) 62),Z2370,Z3920⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R u56 Z2653 56),Z4026⟩,⟨(R u82 Z1103 82),(R u56 Z2025 56),Z2965,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1167,Z2083,(R u63 Z3036 63)⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),Z2254,Z3641⟩,⟨Z717,(R u63 Z1572 63),(R (R Z2459 u64 64) u176 176),Z3947⟩,⟨Z950,(R u69 Z1882 69),(R (R Z2748 u119 119) u125 125),Z4054⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1232 u96 96) u120 120),(R u98 Z2145 98),(R u128 Z3114 128)⟩,⟨Z530,Z1428,Z2287,Z3773⟩,⟨Z777,(R u34 Z1715 34),(R (R Z2537 u81 81) u97 97),(R Z3969 u79 79)⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R u63 (R u56 Z2814 56) 63),Z4099⟩⟩,⟨⟨Z309,(R (R Z1286 u73 73) u81 81),Z2183,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128)⟩,⟨Z597,Z1479,Z2333,Z3902⟩,⟨(R u32 Z794 32),Z1768,(R Z2619 u179 179),Z3999⟩,⟨Z1053,Z1991,(R (R Z2934 u61 61) u185 185),Z4121⟩⟩,⟨⟨Z385,Z1337,Z2223,Z3495⟩,⟨Z622,(R u62 (R u32 Z1515 32) 62),(R Z2380 u126 126),Z3926⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2681,Z4031⟩,⟨(R u82 Z1113 82),Z2041,(R u62 Z2977 62),Z4142⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1180 u95 95) u119 119),Z2093,Z3074⟩,⟨Z501,(R u32 Z1399 32),Z2258,Z3668⟩,⟨Z721,(R u32 Z1617 32),(R u128 Z2475 128),Z3952⟩,⟨(R (R Z966 u67 67) u81 81),Z1892,(R (R Z2752 u119 119) u125 125),Z4058⟩⟩,⟨⟨(R u69 Z244 69),Z1236,(R u98 Z2154 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1440,(R (R Z2302 u61 61) u173 173),Z3849⟩,⟨Z781,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),(R Z3973 u79 79)⟩,⟨(R u82 Z1012 82),Z1955,(R u63 Z2821 63),Z4106⟩⟩,⟨⟨Z320,(R u18 Z1303 18),(R Z2192 u171 171),Z3325⟩,⟨Z606,(R (R Z1496 u95 95) u125 125),(R u62 Z2343 62),Z3908⟩,⟨Z814,Z1778,Z2630,Z4013⟩,⟨(R u69 Z1063 69),(R (R Z2008 u111 111) u119 119),Z2947,Z4126⟩⟩,⟨⟨Z398,Z1356,Z2229,Z3517⟩,⟨Z634,(R (R Z1548 u96 96) u126 126),(R u63 Z2390 63),Z3931⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),(R Z2699 u120 120),Z4038⟩,⟨(R u82 Z1121 82),Z2052,Z2995,Z4149⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u56 (R u32 Z1191 32) 56),(R (R Z2114 u73 73) u97 97),(R (R Z3092 u64 64) u188 188)⟩,⟨Z513,(R u32 Z1406 32),Z2267,Z3726⟩,⟨Z728,(R (R (R u32 Z1628 32) u64 64) u160 160),(R u128 Z2481 128),Z3956⟩,⟨(R u18 Z972 18),(R Z1899 u97 97),(R u62 (R u56 Z2767 56) 62),Z4063⟩⟩,⟨⟨(R u69 Z277 69),Z1259,(R u98 Z2161 98),(R u63 Z3241 63)⟩,⟨Z572,Z1447,(R Z2324 u111 111),Z3857⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),(R Z3978 u79 79)⟩,⟨Z1027,Z1971,(R u56 Z2863 56),Z4111⟩⟩,⟨⟨(R u69 Z342 69),(R u82 Z1322 82),Z2198,Z3353⟩,⟨Z613,Z1500,Z2359,Z3915⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z1795 u67 67) u97 97),(R (R Z2645 u119 119) u123 123),Z4022⟩,⟨(R Z1071 u81 81),(R u56 Z2017 56),(R (R Z2960 u123 123) u125 125),Z4131⟩⟩,⟨⟨Z402,(R Z1366 u155 155),Z2236,Z3560⟩,⟨(R u69 Z664 69),(R u63 (R u32 Z1557 32) 63),(R u63 Z2398 63),Z3935⟩,⟨Z922,Z1852,(R (R Z2721 u61 61) u181 181),Z4042⟩,⟨Z1132,(R Z2061 u120 120),(R u63 Z3019 63),Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
